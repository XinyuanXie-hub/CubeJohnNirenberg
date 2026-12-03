module

public import CubeJohnNirenberg.AdaptiveProjection
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix AlgorithmC.AdaptiveGrid
open scoped Classical

/-- Endpoint overlap on one-dimensional cyclic intervals bounds the squared
changes of the actual product averages in all dimensions. The term 1
accounts for the starting level of the deepest coordinate detail. -/
theorem adaptive_energy_of_overlap {I S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (D : ℕ) (splits : Finset S) (levels : Finset ℕ) (w : S → ℝ)
    (Γ : S → ℕ → Set ℝ) (f : (I → Point D) → ℝ)
    (lev : ∀ i ∈ levels, i ≤ D) (hw : ∀ s ∈ splits, 0 ≤ w s)
    (total : ∑ s ∈ splits, w s = 1) {C : ℝ} (hC : 0 ≤ C)
    (overlap : ∀ (k : Fin D) (x : Point D),
      (∑ s ∈ splits, w s * ∑ i ∈ levels,
        (if i < k ∧ hits (Γ s i) k (address D k x) then (1:ℝ) else 0)) ≤ C) :
    (∑ s ∈ splits, w s * ∑ i ∈ levels,
        ((productAverage D i (Γ s i) - productAverage D i ∅) *ᵥ f) ⬝ᵥ
        ((productAverage D i (Γ s i) - productAverage D i ∅) *ᵥ f)) ≤
      (C+1) * (f ⬝ᵥ f) := by
  classical
  let H (b : I → Index D) := productKernel (fun j ↦ block D (b j))
  let hit (s : S) (i : ℕ) (b : I → Index D) := differenceVisible i (Γ s i) b
  have hproj (b : I → Index D) : (H b).transpose = H b ∧ H b * H b = H b := by
    constructor
    · simp only [H,productKernel_transpose,fun j ↦ (block_projection D (b j)).1]
    · simp only [H,productKernel_mul,fun j ↦ (block_projection D (b j)).2]
  apply averaged_difference_energy splits levels w _ _ H f hit hw hproj
    (product_complete _ (block_complete D)) (fun s _ i _ ↦ productAverage_projection D i (Γ s i))
    (fun i _ ↦ productAverage_projection D i ∅) (fun s _ i hi ↦ productAverage_refines (lev i hi) (Γ s i))
    (fun s _ i hi b ↦ productDifference_block (lev i hi) _ b) (by linarith)
  intro b
  simp only [hit,differenceVisible,decide_eq_true_eq]
  apply deepest_coordinate_overlap splits levels w firstVisible (fun s i b ↦ visible D i (Γ s i) b) hw _ b
  intro v
  cases v with
  | none =>
    simpa [firstVisible] using (by linarith : (0:ℝ) ≤ C+1)
  | some p =>
    obtain ⟨k,P⟩ := p
    let x := representative P
    have per (s : S) : (∑ i ∈ levels,
        if i < firstVisible (some ⟨k,P⟩) ∧ visible D i (Γ s i) (some ⟨k,P⟩) = true then (1:ℝ) else 0) ≤
      (∑ i ∈ levels, if i < k.val ∧ hits (Γ s i) k (address D k x) then (1:ℝ) else 0) + 1 := by
      calc
        _ ≤ ∑ i ∈ levels, ((if i < k.val ∧ hits (Γ s i) k (address D k x) then (1:ℝ) else 0) +
            (if i = k.val then 1 else 0)) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases h : i < k.val
          · have imp : visible D i (Γ s i) (some ⟨k,P⟩) = true → hits (Γ s i) k (address D k x) := by
              intro hh
              exact hit_of_split h.le (of_decide_eq_true hh)
            by_cases a : visible D i (Γ s i) (some ⟨k,P⟩) = true
            · simp [h, h.ne, h.le, imp a, a, firstVisible]
            · simp [h,h.ne,a]; split <;> norm_num
          · by_cases h' : i = k.val
            · subst i; simp; split <;> norm_num
            · have z : ¬ i < k.val+1 := by omega
              simp [firstVisible,h,h',z]
        _ ≤ _ := by rw [Finset.sum_add_distrib]; simp; split <;> norm_num
    have hb := Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left (per s) (hw s hs)
    simp only [mul_add, mul_one, Finset.sum_add_distrib, total] at hb
    exact hb.trans (add_le_add_left (overlap k x) 1)

end CubeJohnNirenberg.GridEnergy
