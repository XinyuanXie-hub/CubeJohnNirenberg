module

public import CubeJohnNirenberg.HaarResolution
public import CubeJohnNirenberg.AdaptiveCoordinates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Average of f over a finite collection of equal-volume atoms. -/
noncomputable def discreteMean (S : Finset X) (f : X → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

theorem cellAverage_mulVec_at (S : Finset X) (f : X → ℝ) {x : X} (hx : x ∈ S) :
    (cellAverage S *ᵥ f) x = discreteMean S f := by
  classical
  simp only [Matrix.mulVec, dotProduct, cellAverage, Matrix.of_apply, hx, true_and,
    ite_mul, zero_mul, Finset.sum_ite_mem, univ_inter, ← Finset.mul_sum, discreteMean,
    div_eq_inv_mul]

omit [Fintype X] [DecidableEq X] in
theorem discreteMean_sq_le (S : Finset X) (g : X → ℝ) :
    (S.card : ℝ) * discreteMean S g ^ 2 ≤ ∑ x ∈ S, g x ^ 2 := by
  classical
  by_cases hS : S.Nonempty
  · have hp : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) g
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    calc
      _ = (∑ x ∈ S, g x)^2 / S.card := by unfold discreteMean; field_simp
      _ ≤ _ := (div_le_iff₀ hp).mpr (by linarith)
  · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [this]

/-- Local Jensen inequality. A preserves the rectangle average, while the
coarse projection P is constant on the rectangle, equal to the parent mean. -/
theorem local_rectangle_energy (R : Finset X) (A P : Matrix X X ℝ)
    (f : X → ℝ) (m : ℝ) (hA : cellAverage R * A = cellAverage R)
    (hP : ∀ x ∈ R, (P *ᵥ f) x = m) :
    (R.card : ℝ) * (discreteMean R f - m)^2 ≤ ∑ x ∈ R, (((A-P) *ᵥ f) x)^2 := by
  classical
  by_cases hs : R.Nonempty
  · obtain ⟨x, hx⟩ := hs
    have havg : discreteMean R (A *ᵥ f) = discreteMean R f := by
      rw [← cellAverage_mulVec_at R _ hx, Matrix.mulVec_mulVec, hA, cellAverage_mulVec_at R _ hx]
    have hm : discreteMean R (P *ᵥ f) = m := by
      have hsum := Finset.sum_congr rfl hP
      have hn : (R.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨x,hx⟩)
      simp [discreteMean, hsum, hn]
    have hdiff : discreteMean R ((A - P) *ᵥ f) = discreteMean R f - m := by
      rw [Matrix.sub_mulVec, ← havg, ← hm]
      simp only [discreteMean, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
    simpa only [hdiff] using discreteMean_sq_le R ((A - P) *ᵥ f)
  · have : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [this]

omit [Fintype X] in
private theorem partition_row (cells : Finset (Finset X)) {P : Finset X} (hP : P ∈ cells)
    (huniq : ∀ A ∈ cells, ∀ B ∈ cells, ∀ x ∈ A, x ∈ B → A = B) {x : X}
    (hx : x ∈ P) (y : X) : partitionAverage cells x y = cellAverage P x y := by
  classical
  simp only [partitionAverage, Matrix.sum_apply]
  apply Finset.sum_eq_single_of_mem P hP
  intro A hA hn
  have hbad : x ∉ A := fun ha => hn (huniq A hA P hP x ha hx)
  simp [cellAverage, hbad]

section Product
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coarse product partition equals averaging on its own rectangular
cell at every point of that cell. -/
theorem product_coarse_value (cells : I → Finset (Finset X)) (p : I → Finset X)
    (hp : ∀ j, p j ∈ cells j) (uniq : ∀ j, ∀ A ∈ cells j, ∀ B ∈ cells j,
      ∀ x ∈ A, x ∈ B → A = B) (f : (I → X) → ℝ) {x : I → X} (hx : x ∈ Fintype.piFinset p) :
    (productKernel (fun j => partitionAverage (cells j)) *ᵥ f) x =
      discreteMean (Fintype.piFinset p) f := by
  rw [← cellAverage_mulVec_at _ _ hx, ← productKernel_cell p]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  apply Finset.prod_congr rfl
  exact fun j _ => partition_row (cells j) (hp j) (uniq j) (Fintype.mem_piFinset.mp hx j) (y j)

/-- If each coordinate interval of R is a union of adaptive atoms, the
product adaptive projection preserves the full rectangle average. -/
theorem product_fixes_rectangle (cells : I → Finset (Finset X)) (r : I → Finset X)
    (cover : ∀ j, ∀ x ∈ r j, ∃ A ∈ cells j, x ∈ A)
    (uniq : ∀ j, ∀ A ∈ cells j, ∀ B ∈ cells j, ∀ x ∈ A, x ∈ B → A = B)
    (align : ∀ j, ∀ A ∈ cells j, A ⊆ r j ∨ Disjoint A (r j)) :
    cellAverage (Fintype.piFinset r) * productKernel (fun j => partitionAverage (cells j)) =
      cellAverage (Fintype.piFinset r) := by
  rw [← productKernel_cell r, productKernel_mul]
  congr 1
  funext j
  have h := congrArg Matrix.transpose (partitionAverage_fixes (cells j) (r j) (cover j) (uniq j) (align j))
  simpa only [Matrix.transpose_mul, cellAverage_symm, partitionAverage_symm] using h


/-- Local energy on a rectangle built from actual cyclic-parent cells and
coordinate intervals aligned to the adaptive terminal atoms. -/
theorem adaptive_rectangle_energy {D i : ℕ} (Γ : I → Set ℝ)
    (r p : I → Finset (AlgorithmC.AdaptiveGrid.Point D))
    (hp : ∀ j, p j ∈ AlgorithmC.AdaptiveGrid.level D i)
    (sub : ∀ j, r j ⊆ p j)
    (align : ∀ j, ∀ T ∈ AlgorithmC.AdaptiveGrid.terminal D i (Γ j), T ⊆ r j ∨ Disjoint T (r j))
    (f : (I → AlgorithmC.AdaptiveGrid.Point D) → ℝ) :
    ((Fintype.piFinset r).card : ℝ) *
      (discreteMean (Fintype.piFinset r) f - discreteMean (Fintype.piFinset p) f)^2 ≤
      ∑ x ∈ Fintype.piFinset r,
        (((productKernel (fun j => partitionAverage (AlgorithmC.AdaptiveGrid.terminal D i (Γ j))) -
            productKernel (fun _ : I => partitionAverage (AlgorithmC.AdaptiveGrid.level D i))) *ᵥ f) x)^2 := by
  apply local_rectangle_energy
  · apply product_fixes_rectangle
    · exact fun j x _ => AlgorithmC.AdaptiveGrid.terminal_covered D i (Γ j) x
    · exact fun _ _ hA _ hB _ hx hy => AlgorithmC.AdaptiveGrid.terminal_unique hA hB hx hy
    · exact align
  · intro x hx
    exact product_coarse_value _ p hp (fun _ _ hP _ hQ _ hx hy =>
      AlgorithmC.AdaptiveGrid.level_unique hP hQ hx hy) f
      (Fintype.mem_piFinset.mpr fun j => sub j (Fintype.mem_piFinset.mp hx j))

end Product

/-- Sum local Jensen bounds over disjoint rectangles without losing a
multiplicity factor. -/
theorem sum_disjoint_local_energy {T : Type*} (ts : Finset T) (region : T → Finset X)
    (cost : T → ℝ) (g : X → ℝ) (hdis : (ts : Set T).PairwiseDisjoint region)
    (hlocal : ∀ t ∈ ts, cost t ≤ ∑ x ∈ region t, (g x)^2) :
    ∑ t ∈ ts, cost t ≤ g ⬝ᵥ g := by
  classical
  calc
    _ ≤ ∑ t ∈ ts, ∑ x ∈ region t, (g x)^2 := Finset.sum_le_sum hlocal
    _ = ∑ x ∈ ts.biUnion region, (g x)^2 := (Finset.sum_biUnion hdis).symm
    _ ≤ ∑ x, (g x)^2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => sq_nonneg (g x))
    _ = _ := by simp only [dotProduct, pow_two]

end CubeJohnNirenberg.GridEnergy
