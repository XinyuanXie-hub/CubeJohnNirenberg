module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Finite averaging on an atom and on a partition. The Haar detail at a
split is the difference of the averages on its children and its parent. -/
@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Extend the average on a cell by zero outside the cell. -/
noncomputable def cellAverage (A : Finset X) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ if x ∈ A ∧ y ∈ A then (A.card : ℝ)⁻¹ else 0

noncomputable def partitionAverage (cells : Finset (Finset X)) : Matrix X X ℝ :=
  ∑ A ∈ cells, cellAverage A

omit [Fintype X] in
theorem cellAverage_symm (A : Finset X) : (cellAverage A).transpose = cellAverage A := by
  ext x y
  simp [cellAverage, and_comm]

omit [Fintype X] in
theorem partitionAverage_symm (cells : Finset (Finset X)) :
    (partitionAverage cells).transpose = partitionAverage cells := by
  simp [partitionAverage, Matrix.transpose_sum, cellAverage_symm]

/-- Averaging two cells counts their overlap, including the empty-cell case. -/
theorem cellAverage_mul (A B : Finset X) (x y : X) :
    (cellAverage A * cellAverage B) x y =
    if x ∈ A ∧ y ∈ B then ((A ∩ B).card : ℝ) / (A.card * B.card) else 0 := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;>
    simp [Matrix.mul_apply, cellAverage, hx, hy, ite_mul, mul_ite,
      ← ite_and, ← Finset.mem_inter, div_eq_mul_inv]
  rw [Finset.inter_comm B A, mul_comm (A.card : ℝ)⁻¹]

theorem cellAverage_idem (A : Finset X) : cellAverage A * cellAverage A = cellAverage A := by
  ext x y
  rw [cellAverage_mul]
  by_cases hx : x ∈ A ∧ y ∈ A
  · have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x,hx.1⟩
    simp [cellAverage, hx]
  · simp [cellAverage, hx]

/-- On a cell consisting of whole partition atoms, further averaging fixes its mean. -/
theorem partitionAverage_fixes (cells : Finset (Finset X)) (B : Finset X)
    (cover : ∀ x ∈ B, ∃ A ∈ cells, x ∈ A)
    (unique : ∀ A ∈ cells, ∀ A' ∈ cells, ∀ x ∈ A, x ∈ A' → A = A')
    (align : ∀ A ∈ cells, A ⊆ B ∨ Disjoint A B) :
    partitionAverage cells * cellAverage B = cellAverage B := by
  classical
  ext x y
  simp only [partitionAverage, Finset.sum_mul, Matrix.sum_apply, cellAverage_mul]
  by_cases hx : x ∈ B
  · obtain ⟨A, hA, hxA⟩ := cover x hx
    rw [Finset.sum_eq_single_of_mem A hA]
    · have hAB : A ⊆ B := (align A hA).resolve_right (fun hd ↦ Finset.disjoint_left.mp hd hxA hx)
      have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x,hxA⟩
      simp [cellAverage, hx, hxA, inter_eq_left.mpr hAB, div_eq_mul_inv, mul_left_comm, hc.ne']
    · intro C hC ne
      have : x ∉ C := fun h ↦ ne (unique C hC A hA x h hxA)
      simp [this]
  · rw [Finset.sum_eq_zero]
    · simp [cellAverage, hx]
    · intro A hA
      rcases align A hA with h | h
      · simp [show x ∉ A from fun ha ↦ hx (h ha)]
      · simp [Finset.disjoint_iff_inter_eq_empty.mp h]

/-- If an adaptive atom contains the whole parent B, it annihilates its
mean-zero split into child averages. -/
theorem partitionAverage_kills_detail (cells kids : Finset (Finset X)) (B A : Finset X)
    (hA : A ∈ cells) (hBA : B ⊆ A)
    (unique : ∀ C ∈ cells, ∀ C' ∈ cells, ∀ x ∈ C, x ∈ C' → C = C')
    (kidSub : ∀ C ∈ kids, C ⊆ B)
    (cover : ∀ x ∈ B, ∃ C ∈ kids, x ∈ C)
    (kidUnique : ∀ C ∈ kids, ∀ C' ∈ kids, ∀ x ∈ C, x ∈ C' → C = C') :
    partitionAverage cells * (partitionAverage kids - cellAverage B) = 0 := by
  have coarsen (D : Finset X) (hD : D ⊆ A) (x y : X) :
      (partitionAverage cells * cellAverage D) x y =
      if x ∈ A ∧ y ∈ D then (A.card : ℝ)⁻¹ else 0 := by
    simp only [partitionAverage, Finset.sum_mul, Matrix.sum_apply, cellAverage_mul]
    rw [Finset.sum_eq_single_of_mem A hA]
    · by_cases h : x ∈ A ∧ y ∈ D
      · have hc : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨y,h.2⟩
        simp [h, inter_eq_right.mpr hD, div_eq_mul_inv, hc.ne']
      · simp [h]
    · intro C hC ne
      have hd : Disjoint C D := Finset.disjoint_left.mpr
        (fun x hx hy ↦ ne (unique C hC A hA x hx (hD hy)))
      simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
  ext x y
  rw [mul_sub]
  simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero, coarsen B hBA]
  change (partitionAverage cells * (∑ C ∈ kids, cellAverage C)) x y = _
  rw [Finset.mul_sum, Matrix.sum_apply]
  by_cases hy : y ∈ B
  · obtain ⟨C,hC,hyC⟩ := cover y hy
    rw [Finset.sum_eq_single_of_mem C hC, coarsen C ((kidSub C hC).trans hBA)]
    · simp [hy, hyC]
    · intro D hD hn
      rw [coarsen D ((kidSub D hD).trans hBA)]
      have : y ∉ D := fun h ↦ hn (kidUnique D hD C hC y h hyC)
      simp [this]
  · simp only [hy, and_false, ite_false]
    apply Finset.sum_eq_zero
    intro C hC
    rw [coarsen C ((kidSub C hC).trans hBA)]
    have : y ∉ C := fun h ↦ hy (kidSub C hC h)
    simp [this]

/-- A cell split contributes the child means minus the old mean. -/
noncomputable def detail (kids : Finset (Finset X)) (P : Finset X) : Matrix X X ℝ :=
  partitionAverage kids - cellAverage P

theorem partitionAverage_idem (cells : Finset (Finset X))
    (unique : ∀ C ∈ cells, ∀ C' ∈ cells, ∀ x ∈ C, x ∈ C' → C = C') :
    partitionAverage cells * partitionAverage cells = partitionAverage cells := by
  change partitionAverage cells * (∑ A ∈ cells, cellAverage A) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  apply partitionAverage_fixes cells A (fun x h ↦ ⟨A,hA,h⟩) unique
  intro B hB
  by_cases h : B = A
  · simp [h]
  · exact Or.inr (Finset.disjoint_left.mpr fun x hx hy ↦ h (unique B hB A hA x hx hy))

theorem detail_idem (kids : Finset (Finset X)) (P : Finset X)
    (cover : ∀ x ∈ P, ∃ C ∈ kids, x ∈ C)
    (unique : ∀ C ∈ kids, ∀ C' ∈ kids, ∀ x ∈ C, x ∈ C' → C = C')
    (sub : ∀ C ∈ kids, C ⊆ P) : detail kids P * detail kids P = detail kids P := by
  have fix := partitionAverage_fixes kids P cover unique (fun C h ↦ Or.inl (sub C h))
  have fix' := congrArg Matrix.transpose fix
  simp only [Matrix.transpose_mul, cellAverage_symm, partitionAverage_symm] at fix'
  simp only [detail, mul_sub, sub_mul, partitionAverage_idem kids unique, fix, fix',
    cellAverage_idem, sub_self, sub_zero]

section Product
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The averaging kernel of a rectangular grid is a product of coordinate kernels. -/
noncomputable def productKernel (A : I → Matrix X X ℝ) : Matrix (I → X) (I → X) ℝ :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)

omit [DecidableEq X] in
theorem productKernel_mul (A B : I → Matrix X X ℝ) :
    productKernel A * productKernel B = productKernel (fun i ↦ A i * B i) := by
  ext x y
  simp only [productKernel, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (i : I) (z : X) ↦ A i (x i) z * B i z (y i)).symm

omit [Fintype X] [DecidableEq X] in
theorem productKernel_expand {J : Type*} [Fintype J] (A : I → J → Matrix X X ℝ) :
    productKernel (fun i ↦ ∑ j, A i j) =
      ∑ indices : I → J, productKernel (fun i ↦ A i (indices i)) := by
  ext x y
  simp only [productKernel, Matrix.of_apply, Matrix.sum_apply]
  exact Fintype.prod_sum _

omit [Fintype X] in
theorem productKernel_cell (C : I → Finset X) :
    productKernel (fun i ↦ cellAverage (C i)) = cellAverage (Fintype.piFinset C) := by
  classical
  ext x y
  simp only [productKernel, cellAverage, Matrix.of_apply, Fintype.mem_piFinset,
    Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_inv_distrib]
  by_cases h : ∀ i, x i ∈ C i ∧ y i ∈ C i
  · simp [fun i ↦ (h i).1, fun i ↦ (h i).2]
  · have hh : ¬ ((∀ i, x i ∈ C i) ∧ ∀ i, y i ∈ C i) :=
        fun hc ↦ h (fun i ↦ ⟨hc.1 i, hc.2 i⟩)
    rw [ite_eq_right hh]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases hx : x i ∈ C i <;> simp [hx, hi]

end Product

omit [DecidableEq X] in
/-- Squared norm of the projection in terms of its quadratic form. -/
theorem projection_norm (A : Matrix X X ℝ) (x : X → ℝ)
    (symm : A.transpose = A) (idem : A * A = A) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ x) := by
  calc
    _ = (x ᵥ* A) ⬝ᵥ (A *ᵥ x) := by rw [← Matrix.mulVec_transpose, symm]
    _ = x ⬝ᵥ (A *ᵥ (A *ᵥ x)) := (Matrix.dotProduct_mulVec ..).symm
    _ = _ := by rw [Matrix.mulVec_mulVec, idem]

/-- Sum the mass of just the detail spaces preserved by an adaptive projection. -/
theorem surviving_energy {B : Type*} [Fintype B] (H : B → Matrix X X ℝ)
    (hcomplete : ∑ b, H b = 1) (A : Matrix X X ℝ) (x : X → ℝ)
    (hA : A.transpose = A) (hAA : A * A = A)
    (hit : B → Bool) (hdiag : ∀ b, A * H b = if hit b then H b else 0) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ b, if hit b then x ⬝ᵥ (H b *ᵥ x) else 0 := by
  have heq : A = ∑ b, if hit b then H b else 0 := by
    calc A = A * (∑ b, H b) := by rw [hcomplete, mul_one]
         _ = _ := by simp only [Finset.mul_sum, hdiag]
  rw [projection_norm A x hA hAA, heq, Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro b _
  cases hit b <;> simp

end CubeJohnNirenberg.GridEnergy
