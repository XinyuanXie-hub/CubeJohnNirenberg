module

public import CubeJohnNirenberg.RectangleGeometry
public import CubeJohnNirenberg.PrimaryLevels
public import CubeJohnNirenberg.AdaptiveCoordinates
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping
open MeasureTheory Set Finset AlgorithmC AlgorithmC.Endpoint AlgorithmC.AdaptiveGrid
variable {n : ℕ}

noncomputable def fineCube (Q : Cube n) (D : ℕ) (a : Fin n → Point D) : Cube n :=
  regularCell Q ⟨denominator D, denominator_pos D⟩ (fun i ↦ (a i).val)

noncomputable def boxAxis (Q : Cube n) (D : ℕ) (R : Rect n) (j : Fin n) : Finset (Point D) :=
  univ.filter fun p => ((R j).lo-Q.lower j)/Q.side ≤ midpoint D p ∧
    midpoint D p < ((R j).hi-Q.lower j)/Q.side

noncomputable def boxPoints (Q : Cube n) (D : ℕ) (R : Rect n) : Finset (Fin n → Point D) :=
  Fintype.piFinset (boxAxis Q D R)

def GridEndpoints (Q : Cube n) (D : ℕ) (R : Rect n) : Prop :=
  ∀ j, OnGrid D (((R j).lo-Q.lower j)/Q.side) ∧ OnGrid D (((R j).hi-Q.lower j)/Q.side)

private theorem axis_dichotomy {Q : Cube n} {D : ℕ} {R : Rect n} (hR : GridEndpoints Q D R)
    (a : Fin n → Point D) (j : Fin n) :
    (a j ∈ boxAxis Q D R j ∧ (axis (fineCube Q D a) j).Within (R j)) ∨
    (a j ∉ boxAxis Q D R j ∧
      ((axis (fineCube Q D a) j).hi ≤ (R j).lo ∨ (R j).hi ≤ (axis (fineCube Q D a) j).lo)) := by
  obtain ⟨l, hl⟩ := (hR j).1
  obtain ⟨u, hu⟩ := (hR j).2
  let p : ℤ := (a j).val
  let step := Q.side / (denominator D : ℝ)
  have hd : (0:ℝ) < denominator D := Nat.cast_pos.mpr (denominator_pos D)
  have hs : 0 < step := div_pos Q.side_pos hd
  have real_index (c : ℝ) (v : ℤ) (hv : (c-Q.lower j)/Q.side = (v:ℝ)/denominator D) :
      c = Q.lower j + (v:ℝ)*step := by
    dsimp only [step]
    have hv' := (div_eq_div_iff Q.side_pos.ne' hd.ne').mp hv
    field_simp; nlinarith only [hv']
  have hlo := real_index _ l hl
  have hhi := real_index _ u hu
  have hmem : a j ∈ boxAxis Q D R j ↔ l ≤ p ∧ p < u := by
    simp only [boxAxis, Finset.mem_filter, Finset.mem_univ, true_and, hl, hu, AdaptiveGrid.midpoint,
      div_le_div_iff_of_pos_right hd, div_lt_div_iff_of_pos_right hd]
    change (l:ℝ) ≤ (p:ℝ)+1/2 ∧ (p:ℝ)+1/2 < u ↔ _
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor
      · by_contra! hr
        have hr' : (p:ℝ)+1 ≤ l := by exact_mod_cast (show p+1 ≤ l by omega)
        linarith
      · exact_mod_cast (show (p:ℝ)<u by linarith)
    · rintro ⟨h₁,h₂⟩
      have h₁' : (l:ℝ) ≤ p := by exact_mod_cast h₁
      have h₂' : (p:ℝ)+1 ≤ u := by exact_mod_cast (show p+1 ≤ u by omega)
      constructor <;> linarith
  have hleft : (axis (fineCube Q D a) j).lo = Q.lower j + (p:ℝ)*step := by rfl
  have hright : (axis (fineCube Q D a) j).hi = Q.lower j + ((p:ℝ)+1)*step := by
    change Q.lower j + (p:ℝ)*step + step = _; ring
  by_cases h : l ≤ p ∧ p < u
  · left; refine ⟨hmem.mpr h, ?_⟩
    unfold Interval.Within
    rw [hlo, hhi, hleft, hright]
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) hs.le) _,
      add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (show p+1 ≤ u by omega)) hs.le) _⟩
  · right; refine ⟨mt hmem.mp h, ?_⟩
    rw [hlo, hhi, hleft, hright]
    by_cases hp : p < l
    · left; exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (show p+1 ≤ l by omega)) hs.le) _
    · right; exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (show u ≤ p by omega)) hs.le) _

theorem fineCube_subset_of_mem {Q : Cube n} {D : ℕ} {R : Rect n} (hR : GridEndpoints Q D R)
    {a : Fin n → Point D} (ha : a ∈ boxPoints Q D R) : (fineCube Q D a).carrier ⊆ R.carrier := by
  intro x hx
  have h (i : Fin n) := ((axis_dichotomy hR a i).resolve_right
    (fun hn => hn.1 (Fintype.mem_piFinset.mp ha i))).2
  exact ⟨fun i ↦ (h i).1.trans (hx.1 i), fun i ↦ (hx.2 i).trans (h i).2⟩

theorem fineCube_null_of_not_mem {Q : Cube n} {D : ℕ} {R : Rect n} (hR : GridEndpoints Q D R)
    {a : Fin n → Point D} (ha : a ∉ boxPoints Q D R) :
    volume.real ((fineCube Q D a).carrier ∩ R.carrier) = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ∉ boxAxis Q D R i := by
    by_contra! h; exact ha (Fintype.mem_piFinset.mpr h)
  have hi' := ((axis_dichotomy hR a i).resolve_left fun h ↦ hi h.1).2
  let C := fineCube Q D a
  have hz : (R i).fraction (axis C i) = 0 := by
    have : min (R i).hi (axis C i).hi ≤ max (R i).lo (axis C i).lo := by
      rcases hi' with h | h
      · exact (min_le_right ..).trans (h.trans (le_max_left ..))
      · exact (min_le_left ..).trans (h.trans (le_max_right ..))
    simp [Interval.fraction, max_eq_right (sub_nonpos.mpr this)]
  have hd := density_cube_eq_product R C
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at hd
  exact (div_eq_zero_iff.mp hd).resolve_right R.volume_pos.ne'

/-- Mass in a real, grid-aligned box is exactly the sum over its finest-grid
midpoints. Shared closed faces have zero mass. -/
theorem box_mass (A : Set (Fin n → ℝ)) {Q : Cube n} {D : ℕ} {R : Rect n}
    (hRQ : R.carrier ⊆ Q.carrier) (hR : GridEndpoints Q D R) :
    ∑ a ∈ boxPoints Q D R, volume.real (A ∩ (fineCube Q D a).carrier) = volume.real (A ∩ R.carrier) := by
  classical
  let μ (a : Fin n → Point D) := volume.real ((A ∩ R.carrier) ∩ (fineCube Q D a).carrier)
  have inside {a : Fin n → Point D} (h : a ∈ boxPoints Q D R) :
      μ a = volume.real (A ∩ (fineCube Q D a).carrier) := by
    simp [μ, Set.inter_assoc, Set.inter_eq_right.mpr (fineCube_subset_of_mem hR h)]
  have outside (a : Fin n → Point D) (h : a ∉ boxPoints Q D R) : μ a = 0 := by
    have hsub : (A ∩ R.carrier) ∩ (fineCube Q D a).carrier ⊆ (fineCube Q D a).carrier ∩ R.carrier :=
      fun _ hx => ⟨hx.2, hx.1.2⟩
    exact measureReal_mono_null hsub (fineCube_null_of_not_mem hR h)
      ((fineCube Q D a).volume_ne_top_of_subset Set.inter_subset_left)
  calc
    _ = ∑ a ∈ boxPoints Q D R, μ a := Finset.sum_congr rfl (fun _ ha => (inside ha).symm)
    _ = ∑ a : Fin n → Point D, μ a :=
      Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => outside a ha)
    _ = _ := by
      have h := children_mass Q ⟨denominator D, denominator_pos D⟩ (A ∩ R.carrier)
      rw [AlgorithmC.children_sum Q ⟨denominator D, denominator_pos D⟩
        (fun C => volume.real ((A ∩ R.carrier) ∩ C.carrier))] at h
      rw [Set.inter_eq_left.mpr (Set.inter_subset_right.trans hRQ)] at h
      exact h

theorem fineCube_volume (Q : Cube n) (D : ℕ) (a : Fin n → Point D) :
    volume.real (fineCube Q D a).carrier = (Q.side / (denominator D:ℝ))^n :=
  (fineCube Q D a).volumeReal_carrier

theorem box_volume {Q : Cube n} {D : ℕ} {R : Rect n}
    (hRQ : R.carrier ⊆ Q.carrier) (hR : GridEndpoints Q D R) :
    volume.real R.carrier = (boxPoints Q D R).card * (Q.side / (denominator D:ℝ))^n := by
  simpa [fineCube_volume] using (box_mass Set.univ hRQ hR).symm

/-- Unweighted mean of the cell densities over the discrete product rectangle. -/
theorem box_density (A : Set (Fin n → ℝ)) {Q : Cube n} {D : ℕ} {R : Rect n}
    (hRQ : R.carrier ⊆ Q.carrier) (hR : GridEndpoints Q D R) :
    (∑ a ∈ boxPoints Q D R, density A (fineCube Q D a)) / (boxPoints Q D R).card = R.density A := by
  simp only [density, fineCube_volume, ← Finset.sum_div, box_mass A hRQ hR, Rect.density,
    box_volume hRQ hR, div_div, mul_comm ((Q.side/_ )^n)]


theorem disjoint_boxPoints {Q : Cube n} {D : ℕ} {R T : Rect n}
    (hR : GridEndpoints Q D R) (hT : GridEndpoints Q D T)
    (h : AEDisjoint volume R.carrier T.carrier) :
    Disjoint (boxPoints Q D R) (boxPoints Q D T) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have hsub : (fineCube Q D a).carrier ⊆ R.carrier ∩ T.carrier :=
    Set.subset_inter (fineCube_subset_of_mem hR ha) (fineCube_subset_of_mem hT hb)
  have hz := measure_mono_null hsub h.eq
  have hp := (fineCube Q D a).volumeReal_carrier_pos
  simp [Measure.real_def, hz] at hp

theorem boxAxis_mono {Q : Cube n} {D : ℕ} {R T : Rect n} {j : Fin n}
    (h : (R j).Within (T j)) : boxAxis Q D R j ⊆ boxAxis Q D T j := by
  intro p hp
  simp only [boxAxis,Finset.mem_filter, Finset.mem_univ,true_and] at hp ⊢
  exact ⟨(div_le_div_of_nonneg_right (sub_le_sub_right h.1 _) Q.side_pos.le).trans hp.1,
    hp.2.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right h.2 _) Q.side_pos.le)⟩

/-- The cyclic cell at depth i, in the same integer model as the sample cubes. -/
noncomputable abbrev coarseCube (Q : Cube n) (i : ℕ) (a : Fin n → Point i) : Cube n := fineCube Q i a

private theorem coarse_coordinates (Q : Cube n) (i : ℕ) (a : Fin n → Point i) (j : Fin n) :
    ((axis (coarseCube Q i a) j).lo-Q.lower j)/Q.side = ((a j).val:ℝ)/denominator i ∧
    ((axis (coarseCube Q i a) j).hi-Q.lower j)/Q.side = (((a j).val:ℝ)+1)/denominator i := by
  have hs := Q.side_pos.ne'
  have hd : (denominator i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_pos _).ne'
  change (_ + _ * (_ / (denominator i : ℝ)) - _) / _ = _ ∧
    (_ + _ * (_ / (denominator i : ℝ)) + _ / (denominator i : ℝ) - _) / _ = _
  constructor <;> field_simp <;> ring

theorem coarse_endpoints (Q : Cube n) {D i : ℕ} (hi : i ≤ D) (a : Fin n → Point i) :
    GridEndpoints Q D (axis (coarseCube Q i a)) := by
  intro j
  obtain ⟨hl,hu⟩ := coarse_coordinates Q i a j
  rw [hl, hu]
  exact ⟨onGrid_mono hi ⟨(a j).val, by simp⟩,
    onGrid_mono hi ⟨(a j).val+1, by simp⟩⟩

theorem mem_coarse_boxAxis (Q : Cube n) {D i : ℕ} (hi : i ≤ D) (a : Fin n → Point i)
    (j : Fin n) (p : Point D) :
    p ∈ boxAxis Q D (axis (coarseCube Q i a)) j ↔ address D i p = (a j).val := by
  obtain ⟨hl,hu⟩ := coarse_coordinates Q i a j
  simp only [boxAxis, Finset.mem_filter, Finset.mem_univ, true_and, hl, hu]
  have hm := midpoint_inside hi p
  have hd : (0:ℝ) ≤ denominator i := Nat.cast_nonneg _
  constructor
  · intro h
    rcases lt_trichotomy (address D i p) (a j).val with hlt|he|hgt
    · have sep : ((address D i p : ℝ)+1)/denominator i ≤ ((a j).val:ℝ)/denominator i :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show address D i p+1 ≤ (a j).val by omega)) hd
      exact False.elim (hm.2.not_ge (sep.trans h.1))
    · exact he
    · have sep : (((a j).val:ℝ)+1)/denominator i ≤ (address D i p:ℝ)/denominator i :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show (a j).val+1 ≤ address D i p by omega)) hd
      exact False.elim (h.2.not_ge (sep.trans hm.1.le))
  · intro h; rw [h] at hm; exact ⟨hm.1.le,hm.2⟩

theorem coarse_boxAxis_mem_level (Q : Cube n) {D i : ℕ} (hi : i ≤ D) (a : Fin n → Point i)
    (j : Fin n) : boxAxis Q D (axis (coarseCube Q i a)) j ∈ level D i := by
  let r : Fin (step D i) := ⟨0,step_pos hi⟩
  let u := finePoint hi (a j) r
  have hu : address D i u = (a j).val := address_finePoint hi (a j) r
  have he : boxAxis Q D (axis (coarseCube Q i a)) j = cell D i u := by
    ext p
    rw [mem_coarse_boxAxis Q hi, mem_cell, hu]
  rw [he]; exact cell_mem_level D i u


theorem exists_coarse_of_mem_cyclic {Q P : Cube n} {i : ℕ}
    (hP : P ∈ fullGrid Q (cycleSchedule i)) :
    ∃ a : Fin n → Point i, P = coarseCube Q i a := by
  have eq : (cycleSchedule i).prod = (⟨denominator i, denominator_pos i⟩ : ℕ+) :=
    Subtype.ext (denominator_eq i)
  rw [mem_fullGrid_iff, eq] at hP
  exact hP

theorem cyclic_endpoints {Q P : Cube n} {D i : ℕ} (hi : i ≤ D)
    (hP : P ∈ fullGrid Q (cycleSchedule i)) : GridEndpoints Q D (axis P) := by
  obtain ⟨a,rfl⟩ := exists_coarse_of_mem_cyclic hP
  exact coarse_endpoints Q hi a

theorem cyclic_boxAxis_mem_level {Q P : Cube n} {D i : ℕ} (hi : i ≤ D)
    (hP : P ∈ fullGrid Q (cycleSchedule i)) (j : Fin n) : boxAxis Q D (axis P) j ∈ level D i := by
  obtain ⟨a,rfl⟩ := exists_coarse_of_mem_cyclic hP
  exact coarse_boxAxis_mem_level Q hi a j

end CubeJohnNirenberg.Grouping
