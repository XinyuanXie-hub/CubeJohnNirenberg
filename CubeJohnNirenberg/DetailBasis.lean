module

public import CubeJohnNirenberg.ProjectionEnergy
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

abbrev DetailIndex (level : ℕ → Finset (Finset X)) (D : ℕ) :=
  Option ((k : Fin D) × {P // P ∈ level k})

/-- Depth zero denotes the root mean. A level-k martingale difference first
becomes visible in the full cyclic grid at depth k+1. -/
def firstVisible {level : ℕ → Finset (Finset X)} {D : ℕ} : DetailIndex level D → ℕ
  | none => 0
  | some ⟨k,_⟩ => k.val+1

noncomputable def detailBlock (level : ℕ → Finset (Finset X))
    (kid : ℕ → Finset X → Finset (Finset X)) {D : ℕ} : DetailIndex level D → Matrix X X ℝ
  | none => partitionAverage (level 0)
  | some ⟨k,P⟩ => detail (kid k P) P

omit [Fintype X] in
theorem detailBlock_complete (level : ℕ → Finset (Finset X))
    (kid : ℕ → Finset X → Finset (Finset X))
    (disj : ∀ k, (level k : Set (Finset X)).PairwiseDisjoint (kid k))
    (D : ℕ) (next : ∀ k < D, (level k).biUnion (kid k) = level (k+1))
    (fine : partitionAverage (level D) = 1) :
    ∑ b : DetailIndex level D, detailBlock level kid b = 1 := by
  classical
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hi (k : Fin D) : (∑ y : {P // P ∈ level k}, detail (kid k y.val) y.val) =
      ∑ P ∈ level k, detail (kid k P) P :=
    (level k).sum_coe_sort (fun P ↦ detail (kid k P) P)
  simp only [detailBlock, hi]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ P ∈ level k, detail (kid k P) P),
    resolution level kid disj D next, fine]

omit [Fintype X] in
theorem productKernel_one {I : Type*} [Fintype I] [DecidableEq I] :
    productKernel (fun _ : I ↦ (1 : Matrix X X ℝ)) = 1 := by
  classical
  ext x y
  simp only [productKernel, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype X] [DecidableEq X] in
theorem productKernel_transpose {I : Type*} [Fintype I] (A : I → Matrix X X ℝ) :
    (productKernel A).transpose = productKernel (fun i ↦ (A i).transpose) := rfl

omit [Fintype X] in
/-- Tensorizing the one-dimensional projectors gives a resolution of the
identity in every finite dimension. -/
theorem product_complete {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (H : B → Matrix X X ℝ) (complete : ∑ b, H b = 1) :
    (∑ b : I → B, productKernel (fun i ↦ H (b i))) = 1 := by
  rw [← productKernel_expand (fun _ : I ↦ H)]
  simpa only [complete] using (productKernel_one (I := I) (X := X))

/-- The deepest nonconstant coordinate controls survival of a product.
Summing over the other coordinates incurs no dimensional factor. -/
theorem deepest_coordinate_overlap {I B S : Type*} [Fintype I] [Nonempty I]
    (splits : Finset S) (levels : Finset ℕ) (weight : S → ℝ) (depth : B → ℕ)
    (survives : S → ℕ → B → Bool) {C : ℝ}
    (hw : ∀ s ∈ splits, 0 ≤ weight s)
    (bound : ∀ b, (∑ s ∈ splits, weight s * ∑ j ∈ levels,
      if j < depth b ∧ survives s j b then (1:ℝ) else 0) ≤ C)
    (b : I → B) :
    (∑ s ∈ splits, weight s * ∑ j ∈ levels,
      if (∃ i, j < depth (b i)) ∧ (∀ i, survives s j (b i) = true) then (1:ℝ) else 0) ≤ C := by
  classical
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i ↦ depth (b i)) Finset.univ_nonempty
  apply le_trans _ (bound (b m))
  apply Finset.sum_le_sum
  intro s hs
  apply mul_le_mul_of_nonneg_left _ (hw s hs)
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with h1 h2 h2 <;> try norm_num
  obtain ⟨⟨i,hi⟩,hall⟩ := h1
  exact (h2 ⟨hi.trans_le (hm i (Finset.mem_univ i)), hall m⟩).elim

end CubeJohnNirenberg.GridEnergy
