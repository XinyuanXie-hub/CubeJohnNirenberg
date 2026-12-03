module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Exact overlap weights for old and new one-dimensional uniform grids. -/

@[expose] public section

namespace CubeJohnNirenberg.ProductEstimate

open MeasureTheory Finset

/-- An interval in a uniform grid, described by its integer address. -/
noncomputable def gridInterval (L s : ℝ) (m i : ℕ) : Set ℝ :=
  Set.Icc (L+(i:ℝ)*(s/m)) (L+((i:ℝ)+1)*(s/m))

private theorem fine_overlap {L h : ℝ} (hh : 0 ≤ h) (a b c d : ℕ) :
    volume.real (Set.Icc (L+(a:ℝ)*h) (L+(b:ℝ)*h) ∩
      Set.Icc (L+(c:ℝ)*h) (L+(d:ℝ)*h)) =
      ((min b d-max a c : ℕ):ℝ)*h := by
  let point (i : ℕ) := L+(i:ℝ)*h
  have hmono : Monotone point := fun i j hij =>
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hh) _
  change volume.real (Set.Icc (point a) (point b) ∩ Set.Icc (point c) (point d)) = _
  rw [Set.Icc_inter_Icc, ← hmono.map_max, ← hmono.map_min, Real.volume_real_Icc]
  by_cases hbc : max a c ≤ min b d
  · rw [max_eq_left (sub_nonneg.mpr (hmono hbc)), Nat.cast_sub hbc]
    dsimp [point]; ring
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hbc), Nat.cast_zero, zero_mul,
      max_eq_right (sub_nonpos.mpr (hmono (le_of_not_ge hbc)))]

private theorem quotient_eq_cell {j v h : ℕ} (hh : 0 < h) :
    j/h = v ↔ v*h ≤ j ∧ j < (v+1)*h := by
  rw [show j/h = v ↔ v ≤ j/h ∧ j/h < v+1 by omega, Nat.le_div_iff_mul_le hh, Nat.div_lt_iff_lt_mul hh]

/-- Count the subcells of an integer block that lie within one coarser cell. -/
private theorem overlap_count (start size cell : ℕ) {h : ℕ} (hh : 0 < h) :
    #{j : Fin size | (start+j.val)/h = cell} =
      min (start+size) ((cell+1)*h) - max start (cell*h) := by
  rw [← Nat.card_Ico, ← Finset.Ico_inter_Ico]
  apply card_bij (fun j _ => start+j.val)
  · intro j hj
    have hq := (quotient_eq_cell hh).mp (mem_filter.mp hj).2
    exact mem_inter.mpr ⟨mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩, mem_Ico.mpr hq⟩
  · intro j _ i _ h
    exact Fin.ext (by omega)
  · intro j hj
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp h₁
    refine ⟨⟨j-start,by omega⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp; omega⟩
    apply (quotient_eq_cell hh).mpr
    simpa only [Fin.val_mk, Nat.add_sub_of_le hl] using mem_Ico.mp h₂

/-- Inside an output interval of the p-split, dividing once more into b equal
pieces exactly realizes the contribution of each old cell; boundaries have zero
length. A is the number of earlier subdivisions and t is the coordinate address. -/
theorem interval_weight {A b p : ℕ} (hA : 0 < A) (hb : 0 < b) (hp : 0 < p)
    (L : ℝ) {s : ℝ} (hs : 0 < s) (t v i : ℕ) :
    volume.real (gridInterval L s (A*p) (t*p+v) ∩ gridInterval L s b i) / (s/(A*p:ℕ)) =
      (#{j : Fin b | ((t*p+v)*b+j.val)/(A*p) = i} : ℝ) / b := by
  let δ := s / ((A*p*b : ℕ):ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let u := (t*p+v)*b
  let z := i*(A*p)
  have he : gridInterval L s (A*p) (t*p+v) =
      Set.Icc (L+(u:ℝ)*δ) (L+((u+b:ℕ):ℝ)*δ) := by
    unfold gridInterval u δ
    congr 1 <;> push_cast <;> field_simp
  have he' : gridInterval L s b i =
      Set.Icc (L+(z:ℝ)*δ) (L+(((i+1)*(A*p):ℕ):ℝ)*δ) := by
    unfold gridInterval z δ
    congr 1 <;> push_cast <;> field_simp
  rw [he, he', fine_overlap hδ.le, overlap_count _ _ _ (Nat.mul_pos hA hp)]
  dsimp only [δ,u,z]
  push_cast
  field_simp

end CubeJohnNirenberg.ProductEstimate
