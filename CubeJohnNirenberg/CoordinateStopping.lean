module

public import CubeJohnNirenberg.ProductEstimate
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! First crossing of the marking level along the coordinates of a single round. -/

@[expose] public section

namespace CubeJohnNirenberg.ProductEstimate

open Finset

variable {n p : ℕ}

/-- Addresses that match x outside the coordinates still to be divided. -/
def cylinder (S : Finset (Fin n)) (x : Fin n → Fin p) : Finset (Fin n → Fin p) :=
  Fintype.piFinset fun i => if i ∈ S then univ else {x i}

theorem mem_cylinder {S : Finset (Fin n)} {x y : Fin n → Fin p} :
    y ∈ cylinder S x ↔ ∀ i ∉ S, y i = x i := by
  rw [cylinder,Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ S <;> simp [hi, h]

theorem card_cylinder (S : Finset (Fin n)) (x : Fin n → Fin p) :
    (cylinder S x).card = p^S.card := by
  simp [cylinder, Fintype.card_piFinset, apply_ite]

private theorem child_cylinder (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (x : Fin n → Fin p) (a : Fin p) :
    (cylinder (insert i S) x).filter (fun v => v i = a) = cylinder S (Function.update x i a) := by
  ext v
  simp only [mem_filter,mem_cylinder,mem_insert,not_or]
  constructor
  · rintro ⟨h,ha⟩ j hj
    by_cases ji : j=i
    · simpa [ji] using ha
    · simpa [Function.update_of_ne ji] using h j ⟨ji,hj⟩
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · simpa [Function.update_of_ne hj.1] using h j hj.2
    · simpa using h i hi

private theorem branch_sum (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S)
    (x : Fin n → Fin p) (f : (Fin n → Fin p) → ℝ) :
    (∑ a : Fin p, ∑ v ∈ cylinder S (Function.update x i a), f v) =
      ∑ v ∈ cylinder (insert i S) x, f v := by
  simpa only [child_cylinder S hi] using sum_fiberwise (cylinder (insert i S) x) (fun v => v i) f

/-- Once a coordinate has increased the density above twice the cutoff,
the moment bound for the whole rectangle controls just its kept descendants. -/
private theorem marked_node {X : Type*} (T : Finset X) (f : X → ℝ)
    {cutoff avg : ℝ} (hc : 0 < cutoff) (hc' : cutoff ≤ 1) (hf : ∀ v, 0 ≤ f v)
    (hmark : 2*cutoff ≤ avg) (hcap : avg ≤ 14*cutoff)
    (hmean : (T.card:ℝ)*avg = ∑ v ∈ T, f v)
    (hpair : ∑ v ∈ T, (f v)^2 ≤ (T.card:ℝ)*avg^(22/21:ℝ)) :
    (∑ v ∈ T, if cutoff ≤ f v then (f v)^2 else 0) ≤
      6*cutoff^(1/21:ℝ)*(∑ v ∈ T, if cutoff ≤ f v then f v else 0) := by
  let mass := ∑ v ∈ T, if cutoff ≤ f v then f v else 0
  have hmass : 0 ≤ mass := by apply sum_nonneg; intro v _; split <;> simp [hf v]
  have hcap' := Real.rpow_le_rpow (show 0 ≤ avg by linarith) hcap (by norm_num : 0 ≤ (1/21:ℝ))
  have hs : (∑ v ∈ T, f v) ≤ mass+(T.card:ℝ)*cutoff := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split <;> linarith
  have hhalf : (T.card:ℝ)*avg ≤ 2*mass := by
    have h₁ := mul_le_mul_of_nonneg_left hmark (by positivity : 0 ≤ (T.card:ℝ))
    linarith
  have hcoef := marked_coefficient hc hc'
  have hp : 0 ≤ (14*cutoff)^(1/21:ℝ) := Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ ∑ v ∈ T, (f v)^2 := sum_le_sum fun v _ => by split <;> simp [sq_nonneg]
    _ ≤ _ := hpair
    _ = avg^(1/21:ℝ)*((T.card:ℝ)*avg) := by
      rw [show (22/21:ℝ)=1/21+1 by norm_num,
        Real.rpow_add_of_nonneg (by linarith : 0 ≤ avg) (by norm_num) (by norm_num), Real.rpow_one]
      ring
    _ ≤ (14*cutoff)^(1/21:ℝ)*(2*mass) :=
      mul_le_mul hcap' hhalf (mul_nonneg (by positivity) (by linarith)) hp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (show 2*(14*cutoff)^(1/21:ℝ) ≤ 6*cutoff^(1/21:ℝ) by linarith) hmass
      linarith

/-- The first-mark argument for all coordinate paths in one round. The premise
on 'moment' is the geometric pair inequality with both sets equal to D. -/
theorem coordinate_stopping (f : (Fin n → Fin p) → ℝ) (avg : Finset (Fin n) → (Fin n → Fin p) → ℝ)
    {cutoff : ℝ} (hc : 0 < cutoff) (hc' : cutoff ≤ 1) (hp : 0 < p) (hp' : p ≤ 7)
    (hf : ∀ v, 0 ≤ f v)
    (mean : ∀ S x, ((cylinder S x).card:ℝ)*avg S x = ∑ v ∈ cylinder S x, f v)
    (moment : ∀ S x, (∑ v ∈ cylinder S x, (f v)^2) ≤
      ((cylinder S x).card:ℝ)*(avg S x)^(22/21:ℝ))
    (S : Finset (Fin n)) (x : Fin n → Fin p) (cap : avg S x ≤ 14*cutoff) :
    (∑ v ∈ cylinder S x, if cutoff ≤ f v then (f v)^2 else 0) ≤
      6*cutoff^(1/21:ℝ)*(∑ v ∈ cylinder S x, if cutoff ≤ f v then f v else 0) := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    by_cases h : 2*cutoff ≤ avg ∅ x
    · exact marked_node _ f hc hc' hf h cap (mean _ _) (moment _ _)
    have he : cylinder ∅ x = {x} := by
      ext v; simp [mem_cylinder,funext_iff]
    have hm := mean ∅ x
    simp [he] at hm
    rw [he]; simp only [sum_singleton]
    have hcf := marked_coefficient hc hc'
    have hlog := Real.rpow_nonneg (show 0 ≤ 14*cutoff by positivity) (1/21:ℝ)
    split
    · have hx : f x ≤ 6*cutoff^(1/21:ℝ) := by linarith
      nlinarith [mul_nonneg (hf x) (sub_nonneg.mpr hx)]
    · simp
  | insert i S hi ih =>
    by_cases h : 2*cutoff ≤ avg (insert i S) x
    · exact marked_node _ f hc hc' hf h cap (mean _ _) (moment _ _)
    have hb (a : Fin p) : avg S (Function.update x i a) ≤ 14*cutoff := by
      let y := Function.update x i a
      have hs : cylinder S y ⊆ cylinder (insert i S) x := by
        rw [← child_cylinder S hi]; exact filter_subset .. 
      have hsub := sum_le_sum_of_subset_of_nonneg hs (fun v _ _ => hf v)
      rw [← mean, ← mean, card_cylinder, card_cylinder, card_insert_of_notMem hi, pow_succ] at hsub
      push_cast at hsub
      have hpos : (0:ℝ) < (p:ℝ)^S.card := by positivity
      have h₁ : avg S y ≤ (p:ℝ)*avg (insert i S) x := by
        apply le_of_mul_le_mul_left (a := (p:ℝ)^S.card) _ hpos
        linarith
      have hstep := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show (0:ℝ) ≤ p by positivity)
      have hp7 : (p:ℝ) ≤ 7 := by exact_mod_cast hp'
      nlinarith [mul_le_mul_of_nonneg_right hp7 hc.le]
    have hsum := sum_le_sum (s := univ) (fun a _ => ih (Function.update x i a) (hb a))
    simpa only [← mul_sum,branch_sum S hi] using hsum

end CubeJohnNirenberg.ProductEstimate
