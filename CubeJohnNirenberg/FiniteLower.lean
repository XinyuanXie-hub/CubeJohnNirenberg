module

public import CubeJohnNirenberg.RefinementLoss
public import CubeJohnNirenberg.StoppingDisjoint
public import CubeJohnNirenberg.ScheduleBounds
public import CubeJohnNirenberg.BoundedJump
public import CubeJohnNirenberg.DeepStage
public import CubeJohnNirenberg.RunCorrectness
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set
variable {n : ℕ}

/-- The contribution to the finite lower sum from one parent's refinement. -/
noncomputable def mixedMass (H D : Set (Fin n → ℝ)) (cs : List (Cube n)) : ℝ :=
  (cs.map fun W => volume.real (D ∩ W.carrier) * density H W).sum

private theorem density_mul_carrier (X : Set (Fin n → ℝ)) (C : Cube n) :
    density X C * volume.real C.carrier = volume.real (X ∩ C.carrier) :=
  div_mul_cancel₀ _ C.volumeReal_carrier_pos.ne'

private theorem threshold_charge {h σ : ℝ} (hh : 0 < h) (hσ : 0 ≤ σ)
    {C : Cube n} {D : Set (Fin n → ℝ)} (hD : h ≤ density D C) :
    σ * volume.real C.carrier ≤ σ / h * volume.real (D ∩ C.carrier) := by
  have hd := (le_div_iff₀ C.volumeReal_carrier_pos).mp hD
  calc
    _ = (σ / h) * (h * volume.real C.carrier) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (div_nonneg hσ hh.le)

/-- Cost of the mixed high/low error on a refinement cell, charged to D. -/
theorem failed_refined_mass {E F D H : Set (Fin n → ℝ)} {W : Cube n} {cut σ : ℝ}
    (hcut : 0 < cut) (hσ : 0 ≤ σ) (hD : cut ≤ density D W)
    (hpair : density E W * density F W ≤ σ) (hcomp : density H W + density F W = 1) :
    volume.real ((E ∩ D) ∩ W.carrier) ≤
      volume.real (D ∩ W.carrier) * density H W + (σ / cut) * volume.real (D ∩ W.carrier) := by
  have hd := (Selection.intersection_density_bound W E D H F hcomp).trans (add_le_add le_rfl hpair)
  have hm := mul_le_mul_of_nonneg_right hd W.volumeReal_carrier_pos.le
  rw [density_mul_carrier, add_mul, mul_right_comm, density_mul_carrier] at hm
  exact hm.trans (add_le_add le_rfl (threshold_charge hcut hσ hD))

/-- On primary children not in the list, failure makes the E mass small. -/
theorem failed_unlisted_mass {E F H : Set (Fin n → ℝ)} {C : Cube n} {cut σ : ℝ}
    (hcut : 0 < cut) (hσ : 0 ≤ σ) (hs : σ ≤ 1/2) (hF : 1/2 < density F C)
    (hC : cut/2 ≤ density H C) (hmiss : ¬σ ≤ min (density E C) (density F C)) :
    volume.real (E ∩ C.carrier) ≤ (2*σ/cut)*volume.real (H ∩ C.carrier) := by
  have he : density E C < σ := lt_of_not_ge fun hg => hmiss (le_min hg (hs.trans hF.le))
  have hvol := mul_le_mul_of_nonneg_right he.le C.volumeReal_carrier_pos.le
  rw [density_mul_carrier] at hvol
  have hcharge := threshold_charge (by positivity : 0 < cut/2) hσ hC
  rw [show σ / (cut/2) = 2*σ/cut by ring] at hcharge
  exact hvol.trans hcharge

/-- Sum the losses on a list of selected refinement cubes. -/
theorem refinement_mass_charge {E F D H : Set (Fin n → ℝ)} {cs : List (Cube n)}
    {cut σ : ℝ} (hcut : 0 < cut) (hσ : 0 ≤ σ)
    (hD : ∀ W ∈ cs, cut ≤ density D W)
    (hpair : ∀ W ∈ cs, density E W * density F W ≤ σ)
    (hcomp : ∀ W ∈ cs, density H W + density F W = 1) :
    cellMassSum (E ∩ D) cs ≤ mixedMass H D cs + (σ/cut)*cellMassSum D cs := by
  unfold cellMassSum mixedMass
  rw [← List.sum_map_mul_left, ← List.sum_map_add]
  exact List.sum_le_sum fun W hw => failed_refined_mass hcut hσ (hD W hw) (hpair W hw) (hcomp W hw)

private theorem unlisted_split (f : Family n) (F X : Set (Fin n → ℝ)) :
    cellMassSum X (listedChildren F f) +
      cellMassSum X (f.kept.filter fun C => !decide (density F C ≤ 1/2)) =
      cellMassSum X f.kept := by
  simpa [cellMassSum, listedChildren, Function.comp_def] using
    sum_split (fun C => decide (density F C ≤ 1/2)) (fun C => volume.real (X ∩ C.carrier)) f.kept

/-- Account for one parent under failure of the primary and refinement tests. -/
theorem lower_mass_one_family {M : ℝ} {E F H : Set (Fin n → ℝ)} {Q : Cube n}
    {f : Family n} {bs : List ℕ+}
    (hf : f ∈ stoppedFamilies H (cutoff M/2) bs [Q]) (s : List ℕ+)
    (h0 : density H Q < cutoff M/2) (har : ∀ b ∈ bs, b.val ≤ 7)
    (hc : H ∪ F = Q.carrier) (hd : Disjoint H F) (hm : NullMeasurableSet F volume)
    (hs : ∀ b ∈ s, 2 ≤ b.val) (hcut : 0 < cutoff M) (hsmall : cutoff M ≤ 1)
    (hσ : 0 ≤ requiredDensity M) (hhalf : requiredDensity M ≤ 1/2)
    (hnone : ∀ C ∈ f.kept, ¬Balanced M E F C)
    (hmiss : ∀ W ∈ kept (refined M F f s), density E W * density F W ≤ requiredDensity M) :
    cellMassSum E f.kept ≤ mixedMass H (listedSet F f) (kept (refined M F f s)) +
      (2*requiredDensity M/cutoff M + 28*n*(1/2 : ℝ)^s.length) * cellMassSum H f.kept := by
  let D := listedSet F f
  let cs := kept (refined M F f s)
  let L := listedChildren F f
  let U := f.kept.filter fun C => !decide (density F C ≤ 1/2)
  let a := requiredDensity M / cutoff M
  let b := 14 * (n : ℝ) * (1/2 : ℝ)^s.length
  have apos : 0 ≤ a := div_nonneg hσ hcut.le
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have hw := stoppedFamilies_within H (cutoff M/2) bs [Q] Q (by simp) f hf
  have hsub := listedSet_subset_parent hf F
  have pairL : L.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier) :=
    ((List.pairwise_flatMap.mp (kept_aedisjoint H (cutoff M/2) bs (parents := [Q]) (by simp))).1 f hf).filter _
  have hla : volume.real (E ∩ D) = cellMassSum E L := mass_union_of_pairwise E L pairL
  have lvol : (L.map fun C => volume.real C.carrier).sum ≤ 2 * cellMassSum H L :=
    listed_volume_charge f (fun C hC => hw.2 C (List.mem_filter.mp hC).1) hc hd hm
  have hR : ∀ W ∈ cs, W.carrier ⊆ Q.carrier := by
    intro W hW
    obtain ⟨g, hg, hgW⟩ := List.mem_flatMap.mp hW
    exact (stoppedFamilies_within D (cutoff M) s [f.parent] Q (by simpa using hw.1) g hg).2 W hgW
  have charge : cellMassSum (E ∩ D) cs ≤ mixedMass H D cs + a * cellMassSum D cs :=
    refinement_mass_charge hcut hσ (fun _ h => kept_above h) hmiss
      (fun W h => Selection.complementary_densities (hR W h) hc hd hm)
  have dmass : cellMassSum D cs ≤ (L.map fun C => volume.real C.carrier).sum := by
    have hz := kept_mass_le D D (cutoff M) s [f.parent]
    simpa [cellMassSum, inter_eq_left.mpr hsub, cs, refined, D] using
      hz.trans (by simpa [cellMassSum, inter_eq_left.mpr hsub, D, L] using listedSet_volume_le F f)
  have shape := refined_primary_loss E hf h0 har hc hd hm s hs hsmall
  rw [inter_eq_left.mpr ((inter_subset_right : E ∩ D ⊆ D).trans hsub), hla] at shape
  change _ ≤ cellMassSum (E ∩ D) cs + b * (L.map _).sum at shape
  have Lbound : cellMassSum E L ≤ mixedMass H D cs + (2*a + 2*b)*cellMassSum H L := by
    have ha := mul_le_mul_of_nonneg_left (dmass.trans lvol) apos
    have hb := mul_le_mul_of_nonneg_left lvol bpos
    linarith only [shape, charge, ha, hb]
  have Ubound : cellMassSum E U ≤ (2*a) * cellMassSum H U := by
    unfold cellMassSum
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro C hC
    have hC' := List.mem_filter.mp hC
    have hF : 1/2 < density F C := by simpa using hC'.2
    have htest : cutoff M/2 ≤ density H C := kept_above
      (List.mem_flatMap.mpr ⟨f, hf, hC'.1⟩)
    simpa only [a, mul_div_assoc] using failed_unlisted_mass hcut hσ hhalf hF htest (hnone C hC'.1)
  have hass : 2*requiredDensity M/cutoff M + 28*n*(1/2 : ℝ)^s.length = 2*a+2*b := by
    dsimp [a,b]; ring
  rw [hass, ← unlisted_split f F E, ← unlisted_split f F H]
  change cellMassSum E L + cellMassSum E U ≤ mixedMass H D cs +
        (2*a+2*b) * (cellMassSum H L + cellMassSum H U)
  linarith only [Lbound, Ubound, mul_nonneg bpos (cellMassSum_nonneg H U)]

/-- The mixed density sum at a fixed split. Each parent may have a different
schedule, according to the division prime that it has to avoid. -/
noncomputable def stageMixedMass (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ)
    (s : Family n → List ℕ+) : ℝ :=
  let A := smaller Q E F
  let B := larger Q E F
  ((primary M Q E F G k).map fun f =>
    mixedMass (A ∪ G) (listedSet B f) (kept (refined M B f (s f)))).sum

/-- The 5/8 lower bound for every schedule in the actual stage. The two
depth conditions ensure the primary capture and boundary-strip estimates. -/
theorem stage_mixed_mass_lower {Q : Cube n} {M : ℝ} {E F G : Set (Fin n → ℝ)} {k : ℕ}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hpos : 0 < min (volume.real E) (volume.real F))
    (hgap : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (s : Family n → List ℕ+) (hs : ∀ f ∈ primary M Q E F G k, s f ∈ refinementSequences f.arity k)
    (hroot : density (smaller Q E F ∪ G) Q < cutoff M/2)
    (capture : 15/16 * volume.real (smaller Q E F) ≤
      cellMassSum (smaller Q E F) (kept (primary M Q E F G k)))
    (hdeep : (28*n*(1/2:ℝ)^k) * (1+M) ≤ 1/16) (miss : ¬StageHit M Q E F G k) :
    5 * volume.real (smaller Q E F) / 8 ≤ stageMixedMass M Q E F G k s := by
  let A := smaller Q E F
  let B := larger Q E F
  let H := A ∪ G
  let fs := primary M Q E F G k
  let err := 2*requiredDensity M/cutoff M + 28*n*(1/2:ℝ)^k
  have hcut : 0 < cutoff M := by unfold cutoff; positivity
  have hσ : 0 < requiredDensity M := by unfold requiredDensity; positivity
  have herr : 0 ≤ err := by dsimp [err]; positivity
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
  have hAH : 0 < volume.real A := by
    rcases hAB with h|h <;> rw [h.1]
    exacts [hpos.trans_le (min_le_left ..), hpos.trans_le (min_le_right ..)]
  have hHmass : volume.real H ≤ (1+M)*volume.real A := by
    have ha : min (volume.real E) (volume.real F) ≤ volume.real A := by
      rcases hAB with h|h <;> rw [h.1]
      exacts [min_le_left .., min_le_right ..]
    have hG := hgap.trans (mul_le_mul_of_nonneg_left ha hM.le)
    linarith only [measureReal_union_le (μ := volume) A G,hG]
  have ord (C : Cube n) : Balanced M A B C ↔ Balanced M E F C := by
    rcases hAB with h|h <;> simp [Balanced,h.1,h.2,min_comm]
  have prodOr (C : Cube n) : density A C*density B C = density E C*density F C := by
    rcases hAB with h|h <;> simp [h.1,h.2,mul_comm]
  let terms := fun f : Family n => mixedMass H (listedSet B f) (kept (refined M B f (s f)))
  have loc (f : Family n) (hf : f ∈ fs) :
      cellMassSum A f.kept ≤ terms f + err*cellMassSum H f.kept := by
    have hfc : f ∈ stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q] := hf
    have hfprime := cycleSchedule_prime (family_geometry H (cutoff M/2) _ [Q] hfc).1
    have hsF := hs f hf
    have hno (C : Cube n) (hC : C ∈ f.kept) : ¬Balanced M A B C :=
      fun h => miss (Or.inl ⟨f, hf, C, hC, (ord C).mp h⟩)
    have hpair (W : Cube n) (hW : W ∈ kept (refined M B f (s f))) :
        density A W * density B W ≤ requiredDensity M := by
      obtain ⟨g, hg, hC⟩ := List.mem_flatMap.mp hW
      by_cases empty : listedChildren B f = []
      · have hempty : listedSet B f = ∅ := by ext x; simp [listedSet,empty]
        have him := kept_above (A := listedSet B f) (h := cutoff M) (bs := s f)
          (parents := [f.parent]) (C := W) (List.mem_flatMap.mpr ⟨g,hg,hC⟩)
        simp [hempty, density, hcut.not_ge] at him
      · rw [prodOr]
        exact (Selection.failed_refined_product miss hf empty hsF hg hC).le
    have bound := lower_mass_one_family hfc (s f) hroot (fun _ h => (cycleSchedule_bounds h).2)
      hc hd hm (fun _ h => (refinementSequence_bounds hfprime hsF h).1)
      hcut (cutoff_le_one hM) hσ.le (requiredDensity_le_half hM) hno hpair
    simpa only [refinementSequence_length hsF] using bound
  have sumLoc := List.sum_le_sum (l := fs) loc
  have het (X : Set (Fin n → ℝ)) :
      cellMassSum X (kept fs) = (fs.map fun f => cellMassSum X f.kept).sum :=
    sum_mapped_flatMap Family.kept _ fs
  rw [List.sum_map_add, List.sum_map_mul_left, ← het, ← het] at sumLoc
  have hsumTotal : cellMassSum H (kept fs) ≤ volume.real H := by
    have hHQ : H ⊆ Q.carrier := hc ▸ subset_union_left
    change cellMassSum H (kept (stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q])) ≤ volume.real H
    simpa only [cellMassSum, List.map_singleton, List.sum_singleton, inter_eq_left.mpr hHQ] using
      kept_mass_le H H (cutoff M/2) (cycleSchedule k) [Q]
  have lower : volume.real A - volume.real A / 16 - err * volume.real H ≤ stageMixedMass M Q E F G k s := by
    change volume.real A - volume.real A/16 - err*volume.real H ≤ (fs.map terms).sum
    linarith only [capture, sumLoc, mul_le_mul_of_nonneg_left hsumTotal herr]
  exact Selection.finite_lower_bound hAH hM hcut (Selection.density_scale M hM)
    measureReal_nonneg hHmass le_rfl hdeep lower

/-- At least one admissible schedule has mixed mass at most its weighted
average. This permits the same two random cuts to be used at all parents. -/
theorem schedule_of_weighted_upper {n k : ℕ} {Q : Cube n} {M : ℝ}
    {E F G : Set (Fin n → ℝ)} {ι : Type*} (I : Finset ι) (weight : ι → ℝ)
    (seq : ι → Family n → List ℕ+) {B : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ weight i) (hnorm : ∑ i ∈ I, weight i = 1)
    (hadm : ∀ i ∈ I, ∀ f ∈ primary M Q E F G k, seq i f ∈ refinementSequences f.arity k)
    (upper : ∑ i ∈ I, weight i * stageMixedMass M Q E F G k (seq i) ≤ B) :
    ∃ s : Family n → List ℕ+, (∀ f ∈ primary M Q E F G k, s f ∈ refinementSequences f.arity k) ∧
      stageMixedMass M Q E F G k s ≤ B := by
  have hI : I.Nonempty := by
    by_contra! hem
    rw [hem, Finset.sum_empty] at hnorm
    norm_num at hnorm
  obtain ⟨i,hi,hmin⟩ := I.exists_min_image (fun j => stageMixedMass M Q E F G k (seq j)) hI
  refine ⟨seq i, hadm i hi, ?_⟩
  apply le_trans _ upper
  calc
    stageMixedMass M Q E F G k (seq i) =
      (∑ j ∈ I, weight j) * stageMixedMass M Q E F G k (seq i) := by rw [hnorm,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hw j hj)

/-- The termination conclusion of Algorithm C follows from the geometric
upper estimate at a deep stage. All lower estimates refer to the same
concrete primary and secondary forests as the actual search. -/
theorem terminates_of_mixed_upper {Q : Cube n} {M : ℝ} {E F G : Set (Fin n → ℝ)}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hpos : 0 < min (volume.real E) (volume.real F))
    (hgap : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (upper : ∀ k : ℕ, 3 ≤ k → density (smaller Q E F ∪ G) Q < cutoff M/2 →
      ¬StageHit M Q E F G k →
      ∃ s : Family n → List ℕ+, (∀ f ∈ primary M Q E F G k, s f ∈ refinementSequences f.arity k) ∧
        stageMixedMass M Q E F G k s ≤ volume.real (smaller Q E F)/2) :
    ∃ (K : ℕ) (W : Cube n), run M Q E F G K = some W ∧ W.carrier ⊆ Q.carrier ∧
       1 / (2^759 * (1+M)^43) ≤ min (density E W) (density F W) := by
  obtain ⟨k₀,_,hdepth⟩ := exists_deep_stage hM parts hpos
  let k := max 3 k₀
  have hk := hdepth k (le_max_right _ _)
  cases hr : run M Q E F G k with
  | some W => exact ⟨k,W,hr,run_correct hM parts hgap hr⟩
  | none =>
    have hroot : density (smaller Q E F ∪ G) Q < cutoff M/2 := by
      by_contra! fail
      simp [run_eq_stages, hk.1.ne', fail] at hr
    have miss := not_stageHit_of_run_eq_none hk.1 le_rfl hr
    obtain ⟨s,hadm,hupper⟩ := upper k (le_max_left ..) hroot miss
    have lower := stage_mixed_mass_lower hM parts hpos hgap s hadm hroot hk.2.1 hk.2.2 miss
    have hA : 0 < volume.real (smaller Q E F) := by
      unfold smaller
      split_ifs
      exacts [(lt_min_iff.mp hpos).1, (lt_min_iff.mp hpos).2]
    linarith only [lower, hupper, hA]

end CubeJohnNirenberg.AlgorithmC
