module

public import CubeJohnNirenberg.GridChannels
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate

open Finset

private theorem grid_constant {b p : ℕ} (hb : 0 < b) (hp : 0 < p)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ v : Fin p, (gridAverage (fun _ : Fin b => a) v)^2)/p ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) (fun _ => a))^2 := by
  have hb' : (b:ℝ) ≠ 0 := by positivity
  have hp' : (p:ℝ) ≠ 0 := by positivity
  simp [gridAverage, momentNorm, hb', hp', ← Real.rpow_mul ha]

theorem no_division {b : ℕ} (hb : 0 < b) (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v : Fin 1, (gridAverage f v)^2)/1 ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) f)^2 := by
  have h := Real.arith_mean_le_rpow_mean univ (fun _ : Fin b => 1/(b:ℝ)) f
    (fun i _ => by positivity) (by simp [ne_of_gt (Nat.cast_pos.mpr hb : 0 < (b:ℝ))])
    (fun i _ => hf i) (show (1:ℝ) ≤ 21/11 by norm_num)
  have hmean : ∑ i : Fin b, 1/(b:ℝ)*f i = gridAverage f (0 : Fin 1) := by
    simp only [gridAverage, oldIndex, Fin.val_zero, Nat.zero_mul, Nat.zero_add, Nat.div_one,
      Fin.eta, ← mul_sum]
    ring
  rw [hmean] at h
  simp only [Fintype.sum_unique, div_one]
  change (gridAverage f 0)^2 ≤ _
  apply pow_le_pow_left₀ _ h
  exact div_nonneg (sum_nonneg fun i _ => hf _) (by positivity)

theorem no_division_of_one {p b : ℕ} (hp : p = 1) (hb : 0 < b) (f : Fin b → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ v : Fin p, (gridAverage f v)^2)/(p:ℝ) ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) f)^2 := by
  subst p
  simpa only [Nat.cast_one] using no_division hb f hf

/-- In an A-grid interval subdivided into b equal microcells, the original
old-cell label is (tb+j)/A. If A≥b there is at most one transition. -/
theorem source_grid {b p A : ℕ} (t : ℕ) (hA : 0 < A)
    (hb : b ∈ ([2,3,5,7] : List ℕ)) (hp : p ∈ ([2,3,5,7] : List ℕ)) (hne : b ≠ p)
    (hmode : p = 2 ∨ b = 2 ∨ b ≤ A) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    let y (j : Fin b) := f ((t*b+j.val)/A)
    (∑ v : Fin p, (gridAverage y v)^2)/p ≤
      (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) y)^2 := by
  let y (j : Fin b) := f ((t*b+j.val)/A)
  change (∑ v : Fin p, (gridAverage y v)^2)/p ≤ (momentNorm (21/11) (fun _ : Fin b => 1/(b:ℝ)) y)^2
  have hb₀ : 0 < b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hp₀ : 0 < p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  rcases hmode with rfl | rfl | hsize
  · have hb' : b ∈ ([3,5,7] : List ℕ) := by simpa [hne] using hb
    simpa using half_grid hb' y (fun j => hf _)
  · have h := prefix_grid (b := 2) (p := p) (t := 1) hb hp hne (by decide) (by decide)
      (a := y 0) (c := y 1) (hf _) (hf _)
    have he : (fun i : Fin 2 => if i.val < 1 then y 0 else y 1) = y := by
      funext i; fin_cases i <;> rfl
    rwa [he] at h
  let base := t*b/A
  let rem := t*b%A
  let cut := A-rem
  have hrem : rem < A := Nat.mod_lt _ hA
  have hdiv : base*A + rem = t*b := by
    simpa only [base,rem,Nat.mul_comm A] using Nat.div_add_mod (t*b) A
  have hcut₀ : 0 < cut := Nat.sub_pos_of_lt hrem
  have he : y = fun j : Fin b => if j.val<cut then f base else f (base+1) := by
    funext j; unfold y
    split
    · next h =>
      apply congrArg f
      apply Nat.div_eq_of_lt_le
      · omega
      · dsimp [cut] at h
        rw [Nat.add_mul]; omega
    · next h =>
      apply congrArg f
      apply Nat.div_eq_of_lt_le
      · dsimp [cut] at h
        rw [Nat.add_mul]; omega
      · have hj := j.isLt
        simp only [Nat.add_mul, Nat.one_mul]; omega
  rw [he]
  by_cases hc : cut < b
  · exact prefix_grid hb hp hne hcut₀ hc (hf _) (hf _)
  · have hfun : (fun j : Fin b => if j.val<cut then f base else f (base+1)) = fun _ => f base := by
      funext j; exact ite_eq_left (by have := j.isLt; omega)
    rw [hfun]
    exact grid_constant hb₀ hp₀ (hf _)

end CubeJohnNirenberg.ProductEstimate
