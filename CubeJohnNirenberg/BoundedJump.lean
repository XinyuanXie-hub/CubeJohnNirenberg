module

public import CubeJohnNirenberg.StoppingMass
public import CubeJohnNirenberg.RunCorrectness
public import CubeJohnNirenberg.JohnNirenberg
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC

open MeasureTheory Set
variable {n : ℕ}

/-- The density in one child grows by at most the parent's volume divided by
the child's volume. -/
theorem child_density_le (A : Set (Fin n → ℝ)) {P C : Cube n} {b : ℕ+}
    (hc : C ∈ children P b) : density A C ≤ (b.val : ℝ) ^ n * density A P := by
  have hm : volume.real (A ∩ C.carrier) ≤ volume.real (A ∩ P.carrier) :=
    measureReal_mono (fun _ hx => ⟨hx.1, child_subset hc hx.2⟩)
    (P.volume_ne_top_of_subset inter_subset_right)
  have hb : (b.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.2).ne'
  have hv : volume.real P.carrier = (b.val : ℝ) ^ n * volume.real C.carrier := by
    rw [P.volumeReal_carrier, C.volumeReal_carrier, child_side hc, ← mul_pow]
    congr 1
    field_simp
  unfold density
  apply (div_le_div_of_nonneg_right hm C.volumeReal_carrier_pos.le).trans_eq
  rw [hv]
  field_simp [C.volumeReal_carrier_pos.ne', hb]

/-- The maximum density at the first crossing of a threshold, when each edge
is divided into at most seven pieces. -/
theorem kept_density_le_jump (A : Set (Fin n → ℝ)) {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {C : Cube n} (hb : ∀ b ∈ bs, b.val ≤ 7)
    (hp : ∀ P ∈ parents, density A P < h) (hc : C ∈ kept (stoppedFamilies A h bs parents)) :
    density A C ≤ (7 : ℝ) ^ n * h := by
  induction bs generalizing parents with
  | nil => simp [kept, stoppedFamilies] at hc
  | cons b bs ih =>
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hc
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨_, hdiv, rfl⟩ := List.mem_map.mp hf
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hdiv
      have hchild : C ∈ children P b := (by simpa using hc : C ∈ children P b ∧ _).1
      have hb' : (b.val : ℝ) ≤ 7 := by exact_mod_cast hb b List.mem_cons_self
      exact (child_density_le A hchild).trans (mul_le_mul
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hb' _) (hp P hP).le
        (density_nonneg _ _) (by positivity))
    · refine ih (fun p hmem => hb p (List.mem_cons_of_mem _ hmem)) ?_
        (List.mem_flatMap.mpr ⟨f, hf, hc⟩)
      intro P hP
      obtain ⟨_, hdiv, hbelow⟩ := List.mem_flatMap.mp hP
      obtain ⟨V, _, rfl⟩ := List.mem_map.mp hdiv
      exact lt_of_not_ge (by simpa using hbelow : P ∈ children V b ∧ ¬ h ≤ density A P).2

private theorem arity_le_seven {b : ℕ+} {k : ℕ} (h : b ∈ cycleSchedule k) : b.val ≤ 7 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  have hm := Nat.mod_lt i (by decide : 0 < 4)
  interval_cases h' : i % 4 <;> decide

theorem cutoff_le_one {M : ℝ} (hM : 0 < M) : cutoff M ≤ 1 := by
  apply (div_le_one (by positivity : 0 < ((2:ℝ)^18 * (1 + M))^42)).mpr
  apply one_le_pow₀
  have hden : (1:ℝ) ≤ 2^18 := by norm_num
  exact one_le_mul_of_one_le_of_one_le hden (by linarith)

theorem requiredDensity_le_half {M : ℝ} (hM : 0 < M) : requiredDensity M ≤ 1 / 2 := by
  rw [Selection.density_scale M hM]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [cutoff_le_one hM]

/-- Converting a lower bound on the total captured mass to a single cell
requires only the ratio of the capture threshold to the desired density. -/
private theorem exists_small_density {M : ℝ} {Q : Cube n} {A H : Set (Fin n → ℝ)}
    {bs : List ℕ+} (hM : 0 < M) (hA : 0 < volume.real A) (hHQ : H ⊆ Q.carrier)
    (hH : volume.real H ≤ (1 + M) * volume.real A)
    (hcapt : 15 / 16 * volume.real A ≤
      cellMassSum A (kept (stoppedFamilies H (cutoff M / 2) bs [Q]))) :
    ∃ C ∈ kept (stoppedFamilies H (cutoff M / 2) bs [Q]),
      requiredDensity M ≤ density A C := by
  let cs := kept (stoppedFamilies H (cutoff M / 2) bs [Q])
  by_contra! hnone
  have hscale : 0 < 4 * (1 + M) := by positivity
  have hcharge (C : Cube n) (hc : C ∈ cs) :
      (4 * (1 + M)) * volume.real (A ∩ C.carrier) ≤ volume.real (H ∩ C.carrier) := by
    have habove := kept_above hc
    have hlow := (hnone C hc).le
    rw [Selection.density_scale M hM] at hlow
    have hs : 4 * (1 + M) * density A C ≤ cutoff M / 2 := by
      have hle := (le_div_iff₀ (by positivity : (0:ℝ) < 8*(1+M))).mp hlow
      linarith
    have hcomp := hs.trans habove
    simp only [density, ← mul_div_assoc] at hcomp
    exact (div_le_div_iff_of_pos_right C.volumeReal_carrier_pos).mp hcomp
  have htotal : (4 * (1 + M)) * cellMassSum A cs ≤ cellMassSum H cs := by
    unfold cellMassSum
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum hcharge
  have hkept : cellMassSum H cs ≤ volume.real H := by
    simpa [cellMassSum, inter_eq_left.mpr hHQ] using
      kept_mass_le H H (cutoff M / 2) bs [Q]
  have hc : (4 * (1 + M)) * (15 / 16 * volume.real A) ≤ (1 + M) * volume.real A :=
    ((mul_le_mul_of_nonneg_left hcapt hscale.le).trans htotal).trans (hkept.trans hH)
  have hm : 0 < (1 + M) * volume.real A := mul_pos (by linarith) hA
  nlinarith

/-- With a bounded primary density jump, a captured cell of high small-set
density still has the required density of the other color. -/
theorem algorithmC_terminates_of_bounded_jump {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (hjump : (7 : ℝ)^n * (cutoff M / 2) ≤ 1 - requiredDensity M) :
    ∃ (K : ℕ) (W : Cube n), run M Q E F G K = some W ∧
      W.carrier ⊆ Q.carrier ∧ requiredDensity M ≤ min (density E W) (density F W) := by
  let A := smaller Q E F
  let B := larger Q E F
  let H := A ∪ G
  have hcover : H ∪ B = Q.carrier := by
    by_cases h : density E Q ≤ density F Q <;>
      simpa [H, A, B, smaller, larger, h, Set.union_assoc, Set.union_left_comm, Set.union_comm]
        using parts.cover
  have hdis : Disjoint H B := by
    by_cases h : density E Q ≤ density F Q
    · simpa [H, A, B, smaller, larger, h] using
        disjoint_union_left.mpr ⟨parts.disjoint_EF, parts.disjoint_FG.symm⟩
    · simpa [H, A, B, smaller, larger, h] using
        disjoint_union_left.mpr ⟨parts.disjoint_EF.symm, parts.disjoint_EG.symm⟩
  have hHQ : H ⊆ Q.carrier := hcover ▸ subset_union_left
  have hAQ : A ⊆ Q.carrier := (subset_union_left : A ⊆ H).trans hHQ
  have hAm : NullMeasurableSet A volume := by
    dsimp [A, smaller]; split <;> first | exact parts.measurable_E | exact parts.measurable_F
  have hBm : NullMeasurableSet B volume := by
    dsimp [B, larger]; split <;> first | exact parts.measurable_E | exact parts.measurable_F
  have hmin : min (volume.real E) (volume.real F) ≤ volume.real A := by
    dsimp [A, smaller]; split <;> first | exact min_le_left .. | exact min_le_right ..
  have hA := hEF.trans_le hmin
  have hH : volume.real H ≤ (1 + M) * volume.real A := by
    calc
      volume.real H ≤ volume.real A + volume.real G := measureReal_union_le _ _
      _ ≤ volume.real A + M * volume.real A :=
        add_le_add_right (hG.trans (mul_le_mul_of_nonneg_left hmin hM.le)) _
      _ = _ := by ring
  suffices ht : ∃ k, (run M Q E F G k).isSome by
    obtain ⟨k, W, hw⟩ := ht.imp fun k hk => Option.isSome_iff_exists.mp hk
    exact ⟨k, W, hw, run_correct hM parts hG hw⟩
  by_cases hroot : cutoff M / 2 ≤ density H Q
  · refine ⟨1, ?_⟩
    simp [run_eq_stages, H, A, hroot]
  obtain ⟨k, hk, hcapt⟩ := exists_primary_captured_mass hAm hAQ hA
    (subset_union_left : A ⊆ H) (show cutoff M / 2 ≤ 1 / 2 by linarith [cutoff_le_one hM])
  obtain ⟨C, hC, hCA⟩ := exists_small_density hM hA hHQ hH hcapt
  obtain ⟨fam, hf, hc⟩ := List.mem_flatMap.mp hC
  have hCQ := ((stoppedFamilies_within H (cutoff M/2) (cycleSchedule k) [Q] Q
    (by simp)) fam hf).2 C hc
  have hCH := kept_density_le_jump H (fun _ hb => arity_le_seven hb)
    (fun P (hp : P ∈ [Q]) => by simpa only [List.mem_singleton.mp hp] using lt_of_not_ge hroot) hC
  have hsum := Selection.complementary_densities hCQ hcover hdis hBm
  have hCB : requiredDensity M ≤ density B C := by linarith [hCH.trans hjump]
  have hbalance : Balanced M E F C := by
    have both := le_min hCA hCB
    by_cases h : density E Q ≤ density F Q <;>
      simpa [A, B, smaller, larger, h, Balanced, min_comm] using both
  have hit : StageHit M Q E F G k := Or.inl ⟨fam, hf, C, hc, hbalance⟩
  exact ⟨k, Option.isSome_iff_ne_none.mpr (run_ne_none_of_stageHit hk le_rfl hit)⟩

/-- In dimensions up to 269, even the largest primary split meets the jump
criterion for every positive gap parameter. -/
theorem bounded_jump_of_dimension_le {M : ℝ} (hM : 0 < M) (hn : n ≤ 269) :
    (7 : ℝ)^n * (cutoff M / 2) ≤ 1 - requiredDensity M := by
  have hpow : (7:ℝ)^n ≤ ((2:ℝ)^18 * (1 + M))^42 := by
    calc
      (7:ℝ)^n ≤ 7^269 := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ ((2:ℝ)^18)^42 := by
        rw [show (269 : ℕ) = 200 + 69 by decide, pow_add]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith)) _
  have hmul : (7:ℝ)^n * cutoff M ≤ 1 := by
    unfold cutoff
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr hpow
  have hσ := requiredDensity_le_half hM
  linarith

end CubeJohnNirenberg.AlgorithmC

namespace CubeJohnNirenberg

open MeasureTheory AlgorithmC
variable {n : ℕ}

/-- Finite termination with its returned cube and both density bounds. -/
theorem algorithmC_terminates_bounded_dimension (hn : n ≤ 269) {M : ℝ} {Q : Cube n}
    {E F G : Set (Fin n → ℝ)} (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ (K : ℕ) (W : Cube n), run M Q E F G K = some W ∧ W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) :=
  algorithmC_terminates_of_bounded_jump hM parts hEF hG (bounded_jump_of_dimension_le hM hn)

/-- The geometric conclusion in dimensions covered by the primary search. -/
theorem cube_selection_bounded_dimension (hn : n ≤ 269) {M : ℝ} {Q : Cube n}
    {E F G : Set (Fin n → ℝ)} (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) := by
  obtain ⟨_, W, _, hW, hb⟩ := algorithmC_terminates_bounded_dimension hn hM parts hEF hG
  exact ⟨W, hW, hb⟩

/-- The stated numerical John–Nirenberg inequality in the bounded-jump range. -/
theorem john_nirenberg_bounded_dimension (hn : n ≤ 269) (Q : Cube n)
    (f : (Fin n → ℝ) → ℝ) {N t : ℝ} (hf : HasBMOSeminorm f Q N) (hN : 0 < N) (ht : 0 < t) :
    density {x | t < |f x - (⨍ y in Q.carrier, f y)|} Q ≤
      2 * Real.exp (-t / (2 ^ 759 * 43 * Real.exp 1 * N)) :=
  john_nirenberg_of_selection Q (fun _ hm _ _ _ hp hef hg =>
    cube_selection_bounded_dimension hn hm hp hef hg) f hf hN ht

end CubeJohnNirenberg
