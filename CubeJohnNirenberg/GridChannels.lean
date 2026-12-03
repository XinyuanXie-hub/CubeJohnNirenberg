module

public import CubeJohnNirenberg.ProductEstimate
import Mathlib.Tactic

/-! Averaging over the common integer refinement of an old grid and a new grid. -/

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate

open Finset

/-- The new cell v has b equal pieces in the common b·p grid. The jth piece
belongs to old cell floor((v b+j)/p). -/
def oldIndex {b p : ℕ} (v : Fin p) (j : Fin b) : Fin b :=
  ⟨(v.val*b+j.val)/p, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt v.isLt)).mpr (by
    calc
      v.val*b+j.val < v.val*b+b := Nat.add_lt_add_left j.isLt _
      _ = (v.val+1)*b := by ring
      _ ≤ p*b := Nat.mul_le_mul_right _ v.isLt
      _ = b*p := Nat.mul_comm ..)⟩

/-- An output average for the uniform common grid. -/
noncomputable def gridAverage {b p : ℕ} (f : Fin b → ℝ) (v : Fin p) : ℝ :=
  (∑ j : Fin b, f (oldIndex v j)) / b

/-- The sign distinguishes the left and right whole old cells and the old
cell cut in half. -/
private def halfSign {b : ℕ} (i : Fin b) : ℝ :=
  if 2*i.val+1 < b then 1 else if 2*i.val+1 = b then 0 else -1

private theorem half_sign_bound {b : ℕ} (i : Fin b) : |halfSign i| ≤ 1 := by
  unfold halfSign
  split
  · norm_num
  · split <;> norm_num

private theorem half_sign_weights {b : ℕ} (hb : b ∈ ([3,5,7] : List ℕ)) (φ : ℝ → ℝ) :
    (∑ i : Fin b, (1/(b:ℝ))*φ (halfSign i)) =
      (((b:ℝ)-1)/b)/2 * (φ 1 + φ (-1)) + (1-((b:ℝ)-1)/b)*φ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_succ,halfSign] <;> ring

/-- When q=2 and the old arity is odd, the first two new cell averages
satisfy the required norm bound even when all old cuts are present. -/
theorem half_grid {b : ℕ} (hb : b ∈ ([3,5,7] : List ℕ))
    (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v : Fin 2, (gridAverage f v)^2)/2 ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) f)^2 := by
  have hθ : 0 ≤ ((b:ℝ)-1)/b ∧ ((b:ℝ)-1)/b ≤ 6/7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> norm_num
  have h := odd_grid (m := fun _ : Fin b => 1/(b:ℝ)) (f := f) (sign := halfSign)
    (fun i => by positivity) hf half_sign_bound hθ.1 hθ.2 (half_sign_weights hb)
  refine le_trans (le_of_eq ?_) h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_succ,gridAverage,oldIndex,halfSign] <;> ring


set_option maxHeartbeats 3500000 in
/-- The mean of the squared outputs on a coordinate with a single cut equals
the old squared norm minus the variance lost in the unique crossing cell. -/
private theorem prefix_variance {b p t : ℕ} (hb : b ∈ ([2,3,5,7] : List ℕ))
    (hp : p ∈ ([2,3,5,7] : List ℕ)) (ht : t < b) (a c : ℝ) :
    (∑ v : Fin p, (gridAverage (fun i : Fin b => if i.val<t then a else c) v)^2)/p =
      (t:ℝ)/b * a^2 + (1-(t:ℝ)/b)*c^2 -
      ((t*p%b : ℕ):ℝ)*((b:ℝ)-((t*p%b : ℕ):ℝ))/((p:ℝ)*(b:ℝ)^2)*(a-c)^2 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb hp
  rcases hb with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;>
    interval_cases t <;> norm_num [Fin.sum_univ_succ, gridAverage, oldIndex] <;> ring

private theorem prefix_moment {b t : ℕ} (hb : b ∈ ([2,3,5,7] : List ℕ))
    (ht : t < b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ))
      (fun i : Fin b => if i.val<t then a else c))^2 =
      ((t:ℝ)/b*a^(21/11:ℝ) + (1-(t:ℝ)/b)*c^(21/11:ℝ))^(22/21:ℝ) := by
  unfold momentNorm
  have hsum : 0 ≤ ∑ i : Fin b, (1/(b:ℝ)) * (if i.val<t then a else c)^(21/11:ℝ) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by split <;> assumption) _)
  rw [← Real.rpow_mul_natCast hsum]
  norm_num
  congr 1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    interval_cases t <;> norm_num [Fin.sum_univ_succ] <;> ring

/-- A coordinate containing a single cut after the t-th of b equal microcells
has the required averaging bound for each permissible new arity. -/
theorem prefix_grid {b p t : ℕ} (hb : b ∈ ([2,3,5,7] : List ℕ))
    (hp : p ∈ ([2,3,5,7] : List ℕ)) (hne : b ≠ p)
    (ht₀ : 0 < t) (ht : t < b) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ v : Fin p, (gridAverage (fun i : Fin b => if i.val<t then a else c) v)^2)/p ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ))
        (fun i : Fin b => if i.val<t then a else c))^2 := by
  have hb₀ : 0 < b := ht₀.trans ht
  have hr : 0 < t*p%b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb hp
    rcases hb with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl | rfl <;>
      first | contradiction | (interval_cases t <;> decide)
  have h := single_cut hb hp hne hr (Nat.mod_lt _ hb₀) ha hc
    (u := (t:ℝ)/b) (v := 1-(t:ℝ)/b) (by positivity)
    (by have hb' : 0 < (b:ℝ) := by exact_mod_cast hb₀
        have ht' : (t:ℝ) ≤ b := by exact_mod_cast ht.le
        exact sub_nonneg.mpr ((div_le_one hb').mpr ht'))
    (by ring)
  rw [prefix_variance hb hp ht, prefix_moment hb ht ha hc]
  simpa only [mul_assoc] using h

end CubeJohnNirenberg.ProductEstimate
