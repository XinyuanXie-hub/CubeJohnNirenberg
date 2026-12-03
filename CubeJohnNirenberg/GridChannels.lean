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

private def middle (b : ℕ) (hb : 0 < b) : Fin b :=
  ⟨b/2, Nat.div_lt_self hb (by decide)⟩

/-- The Dirichlet energy of the two halves, rescaled by 2b. A whole old
cell has edge weight two. The middle old cell has an edge of weight one
to each of the two output averages. -/
private theorem half_loss {b : ℕ} (hb : b ∈ ([3,5,7] : List ℕ)) (hb₀ : 0 < b)
    (f : Fin b → ℝ) :
    let c := middle b hb₀
    let l := gridAverage f (0 : Fin 2)
    let r := gridAverage f (1 : Fin 2)
    2*(b:ℝ)*((∑ i, (f i)^2)/b - (∑ v : Fin 2, (gridAverage f v)^2)/2) =
      2*(∑ i with i < c, (f i-l)^2) + (l-f c)^2 + (f c-r)^2 +
      2*(∑ i with c < i, (f i-r)^2) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    norm_num [middle,gridAverage,oldIndex,sum_filter,Fin.sum_univ_succ] <;> ring

/-- Two vertices in opposite halves can be joined through the middle
old cell. The four edge resistances, in units of b, are 1, 2, 2, 1. -/
private theorem half_diameter {b : ℕ} (c i j : Fin b) (f : Fin b → ℝ) (l r : ℝ) :
    (f i-f j)^2 ≤ 3*(2*(∑ k with k<c, (f k-l)^2) + (l-f c)^2 +
      (f c-r)^2 + 2*(∑ k with c<k, (f k-r)^2)) := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [show (f i-f j)^2=(f j-f i)^2 by ring] using this j i (by omega)
  let L := ∑ k with k<c, (f k-l)^2
  let R := ∑ k with c<k, (f k-r)^2
  change _ ≤ 3*(2*L+(l-f c)^2+(f c-r)^2+2*R)
  have hL : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have left (k : Fin b) (h : k<c) : (f k-l)^2 ≤ L :=
    single_le_sum (fun a _ => sq_nonneg (f a-l)) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have right (k : Fin b) (h : c<k) : (f k-r)^2 ≤ R :=
    single_le_sum (fun a _ => sq_nonneg (f a-r)) (mem_filter.mpr ⟨mem_univ _,h⟩)
  by_cases hj : j < c
  · nlinarith only [left i (hij.trans_lt hj), left j hj,hL,hR,sq_nonneg (f i+f j-2*l),
      sq_nonneg (l-f c),sq_nonneg (f c-r)]
  by_cases hi : c < i
  · nlinarith only [right i hi,right j (hi.trans_le hij),hL,hR,sq_nonneg (f i+f j-2*r),
      sq_nonneg (l-f c),sq_nonneg (f c-r)]
  have arm {a z v e : ℝ} (he : 0 ≤ e) (h : a=z ∨ (a-v)^2 ≤ e) :
      ∃ m, 2*(a-m)^2+(m-z)^2 ≤ 2*e+(v-z)^2 := by
    rcases h with rfl | h
    · exact ⟨a,by nlinarith [sq_nonneg (v-a)]⟩
    · exact ⟨v,by linarith⟩
  have h₁ : f i=f c ∨ (f i-l)^2 ≤ L := (le_of_not_gt hi).eq_or_lt.imp (congrArg f) (left i)
  have h₂ : f j=f c ∨ (f j-r)^2 ≤ R := (le_of_not_gt hj).eq_or_lt.imp (fun h => congrArg f h.symm) (right j)
  obtain ⟨u,hu⟩ := arm hL h₁
  obtain ⟨v,hv⟩ := arm hR h₂
  let x := f i-u
  let y := u-f c
  let z := f c-v
  let w := v-f j
  have path : (x+y+z+w)^2 ≤ 3*(2*x^2+y^2+z^2+2*w^2) := by
    nlinarith only [sq_nonneg (x-w),sq_nonneg (y-z),sq_nonneg (2*(x+w)-(y+z))]
  dsimp [x,y,z,w] at path
  nlinarith only [path,hu,hv]

/-- Averaging on the two halves loses at least the moment defect, even
when all old cuts are present. The worst path resistance is 6b ≤ 42. -/
theorem half_grid {b : ℕ} (hb : b ∈ ([3,5,7] : List ℕ))
    (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v : Fin 2, (gridAverage f v)^2)/2 ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) f)^2 := by
  have bsize : 0 < b ∧ b ≤ 7 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide
  let c := middle b bsize.1
  have hne : (univ : Finset (Fin b)).Nonempty := ⟨c,mem_univ _⟩
  obtain ⟨lo,_,hlo⟩ := exists_min_image univ f hne
  obtain ⟨hi,_,hhi⟩ := exists_max_image univ f hne
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr bsize.1
  have defect := finite_oscillation (fun _ : Fin b => 1/(b:ℝ)) f (fun _ => by positivity)
    (by simp [hb'.ne']) (hf lo) (hlo hi (mem_univ _)) (fun i => hlo i (mem_univ _))
    (fun i => hhi i (mem_univ _))
  have path := half_diameter c hi lo f (gridAverage f (0 : Fin 2)) (gridAverage f (1 : Fin 2))
  rw [← half_loss hb bsize.1 f] at path
  let loss := (∑ i, (f i)^2)/(b:ℝ) - (∑ v : Fin 2, (gridAverage f v)^2)/2
  change (f hi-f lo)^2 ≤ 3*(2*(b:ℝ)*loss) at path
  have hres : (f hi-f lo)^2 ≤ (6*(b:ℝ))*loss := by linarith
  have hpos : 0 ≤ loss := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hres) (by positivity)
  have hcap := mul_le_mul_of_nonneg_right (show 6*(b:ℝ) ≤ 44 by
    have : (b:ℝ) ≤ 7 := by exact_mod_cast bsize.2
    linarith) hpos
  unfold momentNorm
  rw [← Real.rpow_mul_natCast (sum_nonneg fun i _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hf i) _))]
  norm_num only [show (1/(21/11 : ℝ))*(2:ℕ) = 22/21 by norm_num]
  rw [← mul_sum,one_div_mul_eq_div] at defect
  dsimp [loss] at hcap hres
  linarith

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
