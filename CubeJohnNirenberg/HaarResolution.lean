module

public import CubeJohnNirenberg.HaarEnergy
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- At a cyclic node split by the adaptive grid, every adaptive atom meeting
an original child is already contained in that child. Its averaging operator
therefore fixes the Haar detail on this node. -/
theorem partitionAverage_fixes_detail (cells kids : Finset (Finset X)) (P : Finset X)
    (covered : ∀ x, ∃ A ∈ cells, x ∈ A)
    (unique : ∀ C ∈ cells, ∀ C' ∈ cells, ∀ x ∈ C, x ∈ C' → C = C')
    (sub : ∀ C ∈ kids, C ⊆ P) (coverP : ∀ x ∈ P, ∃ C ∈ kids, x ∈ C)
    (refines : ∀ C ∈ kids, ∀ A ∈ cells, A ⊆ C ∨ Disjoint A C) :
    partitionAverage cells * detail kids P = detail kids P := by
  have fixC (C : Finset X) (hC : C ∈ kids) :=
    partitionAverage_fixes cells C (fun x _ ↦ covered x) unique (refines C hC)
  have fixP : partitionAverage cells * cellAverage P = cellAverage P := by
    apply partitionAverage_fixes cells P (fun x _ ↦ covered x) unique
    intro A hA
    by_cases h : Disjoint A P
    · exact Or.inr h
    · obtain ⟨x,hx,hP⟩ := Finset.not_disjoint_iff.mp h
      obtain ⟨C,hC,hxC⟩ := coverP x hP
      exact Or.inl (((refines C hC A hA).resolve_right
        (fun hd ↦ Finset.disjoint_left.mp hd hx hxC)).trans (sub C hC))
  rw [detail, mul_sub, fixP]
  congr 1
  change partitionAverage cells * (∑ C ∈ kids, cellAverage C) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fixC

omit [Fintype X] in
/-- Splitting a level adds the sum of its mean-zero child details. -/
theorem sum_details (level : Finset (Finset X)) (kid : Finset X → Finset (Finset X))
    (disj : (level : Set (Finset X)).PairwiseDisjoint kid) :
    (∑ P ∈ level, detail (kid P) P) =
      partitionAverage (level.biUnion kid) - partitionAverage level := by
  simp only [detail, Finset.sum_sub_distrib, partitionAverage, Finset.sum_biUnion disj]

omit [Fintype X] in
/-- The root mean and all details down to a specified level give the
projection onto that entire level. -/
theorem resolution (level : ℕ → Finset (Finset X)) (kid : ℕ → Finset X → Finset (Finset X))
    (disj : ∀ k, (level k : Set (Finset X)).PairwiseDisjoint (kid k))
    (d : ℕ) (next : ∀ k < d, (level k).biUnion (kid k) = level (k+1)) :
    partitionAverage (level 0) +
      (∑ k ∈ Finset.range d, ∑ P ∈ level k, detail (kid k P) P) = partitionAverage (level d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (fun k hk ↦ next k (Nat.lt_succ_of_lt hk)),
      sum_details _ _ (disj d), next d (Nat.lt_succ_self d)]
    abel

theorem singleton_resolution :
    (∑ x : X, cellAverage ({x} : Finset X)) = 1 := by
  ext x y
  by_cases h : x = y <;> simp [Matrix.sum_apply, cellAverage, Matrix.one_apply, h]
  exact Ne.symm h

omit [DecidableEq X] in
/-- A rectangular projection preserves a tensor detail precisely when it
preserves every coordinate factor, and annihilates it as soon as one
coordinate projection annihilates its factor. -/
theorem product_survival {I : Type*} [Fintype I] [DecidableEq I]
    (A H : I → Matrix X X ℝ) (keep : I → Bool)
    (diag : ∀ i, A i * H i = if keep i then H i else 0) :
    productKernel A * productKernel H =
      if ∀ i, keep i = true then productKernel H else 0 := by
  classical
  rw [productKernel_mul]
  by_cases h : ∀ i, keep i = true
  · simp [h, diag]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    ext x y
    simp only [productKernel, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [diag, hi]

end CubeJohnNirenberg.GridEnergy
