module

public import CubeJohnNirenberg.HaarResolution
public import CubeJohnNirenberg.Selection
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The difference of two nested averaging projections is an orthogonal projection. -/
theorem difference_projection (A P : Matrix X X ℝ)
    (hA : A.transpose = A) (hP : P.transpose = P) (idemA : A*A=A) (idemP : P*P=P)
    (fix : A*P=P) :
    (A-P).transpose = A-P ∧ (A-P)*(A-P) = A-P := by
  have fix' := congrArg Matrix.transpose fix
  simp only [Matrix.transpose_mul,hP,hA] at fix'
  exact ⟨by simp [hA,hP], by simp [mul_sub,sub_mul,idemA,idemP,fix,fix']⟩

omit [DecidableEq X] in
/-- A symmetric idempotent contributes nonnegative square energy. -/
theorem coefficient_nonneg (H : Matrix X X ℝ) (x : X → ℝ)
    (hH : H.transpose = H) (hHH : H*H=H) : 0 ≤ x ⬝ᵥ (H *ᵥ x) := by
  rw [← projection_norm H x hH hHH]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The energies in a resolution of the identity add up to the full energy. -/
theorem coefficient_sum {B : Type*} [Fintype B] (H : B → Matrix X X ℝ)
    (complete : ∑ b, H b = 1) (x : X → ℝ) :
    (∑ b, x ⬝ᵥ (H b *ᵥ x)) = x ⬝ᵥ x := by
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, complete, Matrix.one_mulVec]

/-- Dimension-free square-function bound. The incidence hypothesis counts
only those levels where the fine projection preserves a detail that the
coarse projection kills. All statements concern actual projection matrices. -/
theorem averaged_difference_energy {S L B : Type*} [Fintype B]
    (splits : Finset S) (levels : Finset L) (weights : S → ℝ)
    (fine : S → L → Matrix X X ℝ) (coarse : L → Matrix X X ℝ)
    (H : B → Matrix X X ℝ) (x : X → ℝ) (keep : S → L → B → Bool)
    (hweight : ∀ s ∈ splits, 0 ≤ weights s)
    (hH : ∀ b, (H b).transpose = H b ∧ H b * H b = H b)
    (complete : ∑ b, H b = 1)
    (hF : ∀ s ∈ splits, ∀ i ∈ levels,
      (fine s i).transpose = fine s i ∧ fine s i * fine s i = fine s i)
    (hP : ∀ i ∈ levels, (coarse i).transpose = coarse i ∧ coarse i * coarse i = coarse i)
    (refines : ∀ s ∈ splits, ∀ i ∈ levels, fine s i * coarse i = coarse i)
    (diag : ∀ s ∈ splits, ∀ i ∈ levels, ∀ b,
      (fine s i - coarse i) * H b = if keep s i b then H b else 0)
    {C : ℝ} (hC : 0 ≤ C) (count : ∀ b,
      ∑ s ∈ splits, weights s * ∑ i ∈ levels, (if keep s i b then (1:ℝ) else 0) ≤ C) :
    (∑ s ∈ splits, weights s * ∑ i ∈ levels,
        ((fine s i-coarse i) *ᵥ x) ⬝ᵥ ((fine s i-coarse i) *ᵥ x)) ≤ C * (x ⬝ᵥ x) := by
  let c := fun b ↦ Real.sqrt (x ⬝ᵥ (H b *ᵥ x))
  have csq (b : B) : (c b)^2 = x ⬝ᵥ (H b *ᵥ x) :=
    Real.sq_sqrt (coefficient_nonneg (H b) x (hH b).1 (hH b).2)
  apply Selection.finite_diagonal_energy splits levels Finset.univ weights c _
    (fun s i b ↦ if keep s i b then 1 else 0) hweight hC
  · intro s hs i hi
    obtain ⟨hsym, hid⟩ := difference_projection _ _ (hF s hs i hi).1 (hP i hi).1
      (hF s hs i hi).2 (hP i hi).2 (refines s hs i hi)
    rw [surviving_energy H complete _ x hsym hid (keep s i) (diag s hs i hi)]
    exact Finset.sum_le_sum fun b _ ↦ by rw [csq]; cases keep s i b <;> simp
  · exact fun b _ ↦ count b
  · simpa only [csq] using (coefficient_sum H complete x).le

end CubeJohnNirenberg.GridEnergy
