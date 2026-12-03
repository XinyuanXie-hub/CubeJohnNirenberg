module

public import CubeJohnNirenberg.FiniteLower
public import CubeJohnNirenberg.GroupedStage
public import CubeJohnNirenberg.SplitLaw
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set Finset
variable {n : ℕ} {ι : Type*}

/-- Integration over the actual primary batches and their selected refinement
cubes for one common pair of cuts (with a parent-dependent schedule). -/
noncomputable def stageIntegral (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ)
    (s : Family n → List ℕ+) (φ : Family n → Cube n → ℝ) : ℝ :=
  ((primary M Q E F G k).map fun f =>
    ((kept (refined M (larger Q E F) f (s f))).map fun W =>
      volume.real W.carrier * φ f W).sum).sum

/-- Average over splits before summing. Thus the same cut index applies across
all primary parents and levels. -/
noncomputable def stageExpectation (I : Finset ι) (w : ι → ℝ)
    (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ)
    (s : ι → Family n → List ℕ+) (φ : ι → Family n → Cube n → ℝ) : ℝ :=
  ∑ i ∈ I, w i * stageIntegral M Q E F G k (s i) (φ i)

private theorem sum_get (l : List α) (f : α → ℝ) :
    ∑ j : Fin l.length, f l[j.val] = (l.map f).sum := by
  rw [← List.sum_ofFn]
  have hh := List.map_ofFn (f := fun j : Fin l.length => l[j.val]) (g := f)
  rw [List.ofFn_getElem] at hh
  exact congrArg List.sum hh.symm

/-- Flatten all three finite sums without discarding repeated list entries. -/
private theorem weighted_sum_indexed (I : Finset ι) (w : ι → ℝ)
    (fs : List (Family n)) (cs : ι → Family n → List (Cube n))
    (φ : ι → Family n → Cube n → ℝ) :
    (∑ x : (i : I) × (j : Fin fs.length) × Fin (cs i fs[j.val]).length,
      (w x.1 * volume.real ((cs x.1 fs[x.2.1.val])[x.2.2.val]).carrier) *
        φ x.1 fs[x.2.1.val] ((cs x.1 fs[x.2.1.val])[x.2.2.val])) =
      ∑ i ∈ I, w i * (fs.map fun f => ((cs i f).map fun W => volume.real W.carrier * φ i f W).sum).sum := by
  classical
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, mul_assoc, ← Finset.mul_sum]
  change (∑ i : I, w i * ∑ j : Fin fs.length, ∑ l : Fin (cs i fs[j.val]).length,
    volume.real ((cs i fs[j.val])[l.val]).carrier * φ i fs[j.val] ((cs i fs[j.val])[l.val])) = _
  trans ∑ i : I, w i * (fs.map fun f => ((cs i f).map fun W =>
    volume.real W.carrier * φ i f W).sum).sum
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    calc
      _ = ∑ j : Fin fs.length, ((cs i fs[j.val]).map fun W => volume.real W.carrier * φ i fs[j.val] W).sum := by
        apply Finset.sum_congr rfl
        intro j _
        exact sum_get _ (fun W => volume.real W.carrier * φ i fs[j.val] W)
      _ = _ := sum_get _ (fun f => ((cs i f).map fun W => volume.real W.carrier * φ i f W).sum)
  · exact Finset.sum_attach I (fun i => w i * (fs.map fun f => ((cs i f).map fun W => volume.real W.carrier * φ i f W).sum).sum)

private theorem listed_mass_le_kept (H B : Set (Fin n → ℝ)) (f : Family n) :
    cellMassSum H (listedChildren B f) ≤ cellMassSum H f.kept := by
  apply (List.filter_sublist.map (fun C : Cube n => volume.real (H ∩ C.carrier))).sum_le_sum
  intro a ha
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp ha
  exact measureReal_nonneg

/-- The primary listed mass over all levels is at most twice the mass of H. -/
theorem total_listed_mass (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) (M : ℝ)
    (parts : MeasurablePartition Q E F G) :
    ((primary M Q E F G k).map fun f => volume.real (listedSet (larger Q E F) f)).sum ≤
      2 * volume.real (smaller Q E F ∪ G) := by
  let A := smaller Q E F
  let B := larger Q E F
  let H := A ∪ G
  let fs := primary M Q E F G k
  have hAB : (A = E ∧ B = F) ∨ (A = F ∧ B = E) := by
    by_cases hh : density E Q ≤ density F Q <;> simp [A,B,smaller,larger,hh]
  have hc : H ∪ B = Q.carrier := by
    rcases hAB with h|h <;> simpa [H,h.1,h.2,union_assoc,union_comm,union_left_comm] using parts.cover
  have hd : Disjoint H B := by
    rcases hAB with h|h <;> rw [show H = A ∪ G from rfl, h.1, h.2, disjoint_union_left]
    · exact ⟨parts.disjoint_EF, parts.disjoint_FG.symm⟩
    · exact ⟨parts.disjoint_EF.symm, parts.disjoint_EG.symm⟩
  have hm : NullMeasurableSet B volume := by
    rcases hAB with h|h <;> rw [h.2]
    exacts [parts.measurable_F, parts.measurable_E]
  have sub (f : Family n) (hf : f ∈ fs) :
      volume.real (listedSet B f) ≤ 2 * cellMassSum H f.kept := by
    have hfc : f ∈ stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q] := hf
    have w := stoppedFamilies_within H (cutoff M/2) _ [Q] Q (by simp) f hfc
    exact (listedSet_volume_le B f).trans <|
      (listed_volume_charge f (fun C h => w.2 C (List.mem_filter.mp h).1) hc hd hm).trans <|
      mul_le_mul_of_nonneg_left (listed_mass_le_kept H B f) (by norm_num)
  have sumh := List.sum_le_sum sub
  have e : cellMassSum H (kept fs) = (fs.map fun f => cellMassSum H f.kept).sum :=
    sum_mapped_flatMap Family.kept _ fs
  rw [List.sum_map_mul_left, ← e] at sumh
  have hHQ : H ⊆ Q.carrier := hc ▸ subset_union_left
  have total := kept_mass_le H H (cutoff M/2) (cycleSchedule k) [Q]
  have ht : cellMassSum H (kept fs) ≤ volume.real H := by
    change cellMassSum H (kept (stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q])) ≤ volume.real H
    simpa only [cellMassSum, List.map_singleton, List.sum_singleton, inter_eq_left.mpr hHQ] using total
  exact sumh.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

/-- The entire parent contribution is bounded by λ|H| at each split. -/
theorem stage_parent_term {Q : Cube n} {M : ℝ} {E F G : Set (Fin n → ℝ)} {k : ℕ}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hroot : density (smaller Q E F ∪ G) Q < cutoff M/2) (s : Family n → List ℕ+) :
    stageIntegral M Q E F G k s (fun f W =>
      density (listedSet (larger Q E F) f) W * density (smaller Q E F ∪ G) f.parent) ≤
    cutoff M * volume.real (smaller Q E F ∪ G) := by
  let A := smaller Q E F
  let B := larger Q E F
  let H := A ∪ G
  let fs := primary M Q E F G k
  have hAB : (A = E ∧ B = F) ∨ (A = F ∧ B = E) := by
    by_cases hh : density E Q ≤ density F Q <;> simp [A,B,smaller,larger,hh]
  have hc : H ∪ B = Q.carrier := by
    rcases hAB with h|h <;> simpa [H, h.1, h.2, union_comm, union_assoc, union_left_comm] using parts.cover
  have hd : Disjoint H B := by
    rcases hAB with h|h <;> rw [show H = A ∪ G from rfl, h.1, h.2, disjoint_union_left]
    · exact ⟨parts.disjoint_EF, parts.disjoint_FG.symm⟩
    · exact ⟨parts.disjoint_EF.symm, parts.disjoint_EG.symm⟩
  have hm : NullMeasurableSet B volume := by
    rcases hAB with h|h <;> rw [h.2]
    exacts [parts.measurable_F, parts.measurable_E]
  have hcut : 0 < cutoff M := by unfold cutoff; positivity
  let step := fun f : Family n => ((kept (refined M B f (s f))).map fun W =>
      volume.real W.carrier * (density (listedSet B f) W * density H f.parent)).sum
  have bound (f : Family n) (hf : f ∈ fs) : step f ≤ cutoff M * cellMassSum H f.kept := by
    have hf' : f ∈ stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q] := hf
    let D := listedSet B f
    let cs := kept (refined M B f (s f))
    have hsub : D ⊆ f.parent.carrier := listedSet_subset_parent hf' B
    have low : density H f.parent ≤ cutoff M/2 :=
      (family_parent_below (A := H) (h := cutoff M/2) (by simpa using hroot) hf').le
    have within := stoppedFamilies_within H (cutoff M/2) _ [Q] Q (by simp) f hf'
    have listed := listed_volume_charge f (fun C hc => within.2 C (List.mem_filter.mp hc).1) hc hd hm
    have mass : cellMassSum D cs ≤ 2 * cellMassSum H f.kept := by
      have hh := kept_mass_le D D (cutoff M) (s f) [f.parent]
      have dtotal : cellMassSum D cs ≤ volume.real D := by
        change cellMassSum D (kept (stoppedFamilies D (cutoff M) (s f) [f.parent])) ≤ volume.real D
        simpa only [cellMassSum, List.map_singleton, List.sum_singleton, inter_eq_left.mpr hsub] using hh
      exact dtotal.trans ((listedSet_volume_le B f).trans
        (listed.trans (mul_le_mul_of_nonneg_left (listed_mass_le_kept H B f) (by norm_num))))
    have eq : step f = cellMassSum D cs * density H f.parent := by
      unfold cellMassSum
      rw [← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro W _
      change volume.real W.carrier * (density D W * density H f.parent) = _
      rw [← mul_assoc, mul_comm _ (density D W)]
      congr 1
      exact div_mul_cancel₀ _ W.volumeReal_carrier_pos.ne'
    rw [eq]
    calc _ ≤ (2*cellMassSum H f.kept) * (cutoff M/2) :=
             mul_le_mul mass low (density_nonneg _ _) (mul_nonneg (by norm_num) (cellMassSum_nonneg H f.kept))
         _ = _ := by ring
  have hall := List.sum_le_sum (l := fs) bound
  have het : cellMassSum H (kept fs) = (fs.map fun f => cellMassSum H f.kept).sum :=
    sum_mapped_flatMap Family.kept _ fs
  rw [List.sum_map_mul_left, ← het] at hall
  have total := kept_mass_le H H (cutoff M/2) (cycleSchedule k) [Q]
  have hHQ : H ⊆ Q.carrier := hc ▸ subset_union_left
  have final : cellMassSum H (kept fs) ≤ volume.real H := by
    change cellMassSum H (kept (stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q])) ≤ volume.real H
    simpa only [cellMassSum, List.map_singleton, List.sum_singleton, inter_eq_left.mpr hHQ] using total
  exact hall.trans (mul_le_mul_of_nonneg_left final hcut.le)

/-- The two geometric moment estimates close the upper bound after grouping.
The function groupAverage is the H-density of the grouped rectangle containing W.
The grouping identity is an equality of integrals, not an energy estimate. -/
theorem upper_of_stage_moments {Q : Cube n} {M : ℝ} {E F G : Set (Fin n → ℝ)} {k : ℕ}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hgap : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (hroot : density (smaller Q E F ∪ G) Q < cutoff M/2)
    (I : Finset ι) (w : ι → ℝ) (s : ι → Family n → List ℕ+)
    (groupAverage : ι → Family n → Cube n → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hnorm : ∑ i ∈ I, w i = 1)
    (grouped : (∑ i ∈ I, w i * stageMixedMass M Q E F G k (s i)) =
      stageExpectation I w M Q E F G k s (fun i f W =>
        density (listedSet (larger Q E F) f) W * groupAverage i f W))
    (second : stageExpectation I w M Q E F G k s (fun _ f W =>
      density (listedSet (larger Q E F) f) W ^ 2) ≤
      12 * (1 / (2^18 * (1+M))) ^ 2 * volume.real (smaller Q E F ∪ G))
    (energy : stageExpectation I w M Q E F G k s (fun i f W =>
      (groupAverage i f W - density (smaller Q E F ∪ G) f.parent)^2) ≤
      2^30 * volume.real (smaller Q E F ∪ G)) :
    (∑ i ∈ I, w i * stageMixedMass M Q E F G k (s i)) ≤ volume.real (smaller Q E F) / 2 := by
  classical
  let fs := primary M Q E F G k
  let cs := fun (i : ι) (f : Family n) => kept (refined M (larger Q E F) f (s i f))
  let X := (i : I) × (j : Fin fs.length) × Fin (cs i fs[j.val]).length
  let batch := fun x : X => fs[x.2.1.val]
  let cube := fun x : X => (cs x.1 (batch x))[x.2.2.val]
  let wt := fun x : X => w x.1 * volume.real (cube x).carrier
  let a := fun x : X => density (listedSet (larger Q E F) (batch x)) (cube x)
  let h := fun x : X => groupAverage x.1 (batch x) (cube x)
  let p := fun x : X => density (smaller Q E F ∪ G) (batch x).parent
  let H := volume.real (smaller Q E F ∪ G)
  let u : ℝ := 1/(2^18*(1+M))
  have unroll (φ : ι → Family n → Cube n → ℝ) :
      ∑ x : X, wt x * φ x.1 (batch x) (cube x) = stageExpectation I w M Q E F G k s φ :=
    weighted_sum_indexed I w fs cs φ
  have pbound : stageExpectation I w M Q E F G k s
      (fun _ f W => density (listedSet (larger Q E F) f) W * density (smaller Q E F ∪ G) f.parent)
      ≤ cutoff M * H := by
    unfold stageExpectation
    calc
      _ ≤ ∑ i ∈ I, w i * (cutoff M * H) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (stage_parent_term hM parts hroot (s i)) (hw i hi)
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]
  have primary : ∑ x : X, wt x * a x * p x ≤ u ^ 42 * H := by
    simp only [mul_assoc]
    have eq : u^42 = cutoff M := by simp only [u,cutoff,div_pow,one_pow]
    rw [eq, unroll (fun _ f W => density (listedSet (larger Q E F) f) W *
      density (smaller Q E F ∪ G) f.parent)]
    exact pbound
  have Dden : ∑ x : X, wt x * (a x)^2 ≤ 12 * u^2 * H := by
    rw [unroll (fun _ f W => density (listedSet (larger Q E F) f) W ^ 2)]
    exact second
  have Hden : ∑ x : X, wt x * (h x - p x)^2 ≤ 2^30 * H := by
    rw [unroll (fun i f W => (groupAverage i f W - density (smaller Q E F ∪ G) f.parent)^2)]
    exact energy
  have min_le_A : min (volume.real E) (volume.real F) ≤ volume.real (smaller Q E F) := by
    unfold smaller
    split_ifs
    exacts [min_le_left .., min_le_right ..]
  have hH : H ≤ (1+M)*volume.real (smaller Q E F) := by
    have hG := hgap.trans (mul_le_mul_of_nonneg_left min_le_A hM.le)
    linarith only [measureReal_union_le (μ := volume) (smaller Q E F) G,hG]
  have sumBound := Selection.finite_upper_bound (ι := X) Finset.univ wt a h p hM (u := u) rfl
    measureReal_nonneg hH (fun x _ => mul_nonneg (hw x.1 x.1.2) measureReal_nonneg)
    primary Dden Hden
  rw [grouped, ← unroll]
  simpa only [mul_assoc] using sumBound

/-- Common two-cut expectation from the prime-grid construction. -/
noncomputable def cutExpectation (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ)
    (φ : (ℕ × ℕ) → Family n → Cube n → ℝ) : ℝ :=
  stageExpectation (Schedule.splitIndices k) (Schedule.splitWeight k) M Q E F G k
    (fun t f => Schedule.splitSequence f.arity k t) φ

/-- With the actual shared cut law the sole geometric estimates needed for
termination are the selected-density second moment and grouped H energy. -/
theorem terminates_of_cut_moments {Q : Cube n} {M : ℝ} {E F G : Set (Fin n → ℝ)}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hpos : 0 < min (volume.real E) (volume.real F))
    (hgap : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (second : ∀ k : ℕ, 3 ≤ k → density (smaller Q E F ∪ G) Q < cutoff M/2 →
      cutExpectation M Q E F G k (fun _ f W => (density (listedSet (larger Q E F) f) W)^2) ≤
      12 * (1/(2^18*(1+M)))^2 * volume.real (smaller Q E F ∪ G))
    (energy : ∀ k : ℕ, 3 ≤ k → density (smaller Q E F ∪ G) Q < cutoff M/2 →
      cutExpectation M Q E F G k (fun t f W =>
          (groupAverage (smaller Q E F ∪ G) M (larger Q E F) f (Schedule.splitSequence f.arity k t) W
            - density (smaller Q E F ∪ G) f.parent)^2) ≤ 2^30 * volume.real (smaller Q E F ∪ G)) :
    ∃ (K : ℕ) (W : Cube n), run M Q E F G K = some W ∧ W.carrier ⊆ Q.carrier ∧
       1/(2^759*(1+M)^43) ≤ min (density E W) (density F W) := by
  apply terminates_of_mixed_upper hM parts hpos hgap
  intro k hk hroot _
  let seq := fun t (f : Family n) => Schedule.splitSequence f.arity k t
  let H := smaller Q E F ∪ G
  let B := larger Q E F
  let av := fun t f W => groupAverage H M B f (seq t f) W
  apply schedule_of_weighted_upper (Schedule.splitIndices k) (Schedule.splitWeight k) seq
      (fun i _ => Schedule.splitWeight_nonneg k i) (Schedule.sum_splitWeight k)
      (fun i hi f _ => Schedule.splitSequence_mem f.arity hi)
  apply upper_of_stage_moments hM parts hgap hroot _ _ seq av
      (fun i _ => Schedule.splitWeight_nonneg k i) (Schedule.sum_splitWeight k) _
      (second k hk hroot) (energy k hk hroot)
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun z => Schedule.splitWeight k t * z)
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  exact refined_mixed_mass_grouped (A := H) (h := cutoff M/2) (bs := cycleSchedule k)
    (parents := [Q]) hf M H B (seq t f)

end CubeJohnNirenberg.AlgorithmC
