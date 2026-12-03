module

public import CubeJohnNirenberg.AdaptiveGrid
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC.AdaptiveGrid
open Endpoint

def step (D k : ℕ) := denominator D / denominator k

theorem step_mul {D k : ℕ} (hk : k ≤ D) : step D k * denominator k = denominator D :=
  Nat.div_mul_cancel (denominator_dvd hk)

theorem step_pos {D k : ℕ} (hk : k ≤ D) : 0 < step D k := by
  have h := step_mul hk
  by_contra! hz
  have : step D k = 0 := by omega
  simp [this] at h
  exact (denominator_pos D).ne' h.symm

theorem address_lt {D k : ℕ} (hk : k ≤ D) (x : Point D) : address D k x < denominator k := by
  apply (Nat.div_lt_iff_lt_mul (step_pos hk)).mpr
  rw [Nat.mul_comm, step_mul hk]
  exact x.isLt

/-- Coordinates of the fine-grid interval as a normalized subinterval of [0,1]. -/
noncomputable def midpoint (D : ℕ) (x : Point D) : ℝ :=
  ((x.val : ℝ) + 1/2) / denominator D

theorem midpoint_inside {D k : ℕ} (hk : k ≤ D) (x : Point D) :
    (address D k x : ℝ) / denominator k < midpoint D x ∧
      midpoint D x < ((address D k x : ℝ) + 1) / denominator k := by
  have hd : (0:ℝ) < denominator D := by exact_mod_cast denominator_pos D
  have hd' : (0:ℝ) < denominator k := by exact_mod_cast denominator_pos k
  have hs' : (0:ℝ) < step D k := by exact_mod_cast step_pos hk
  have hlo : (address D k x : ℝ) * step D k ≤ x.val :=
    by exact_mod_cast Nat.div_mul_le_self x.val (step D k)
  have hhi : (x.val : ℝ) + 1 ≤ step D k * (address D k x + 1 : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ x.val (step_pos hk)
  have eqn : (denominator D : ℝ) = step D k * (denominator k : ℝ) :=
    by exact_mod_cast (step_mul hk).symm
  unfold midpoint
  rw [eqn, ← div_div, div_lt_div_iff_of_pos_right hd', div_lt_div_iff_of_pos_right hd']
  exact ⟨(lt_div_iff₀ hs').mpr (by linarith), (div_lt_iff₀ hs').mpr (by nlinarith)⟩

/-- No marked endpoint can separate two final-grid representatives in an
adaptive terminal atom. Endpoint equality is consistent even at the last level. -/
theorem midpoint_lt_iff_of_mem_terminal {D i : ℕ} {Γ : Set ℝ} {x y : Point D}
    (hy : y ∈ terminalCell D i Γ x) {z : ℝ} (hz : z ∈ Γ) :
    midpoint D y < z ↔ midpoint D x < z := by
  let k := terminalDepth D i Γ x
  have hk : k ≤ D := terminalDepth_le D i Γ x
  by_cases hfinal : k = D
  · have hyx : y = x := by
      change y ∈ cell D k x at hy
      simpa only [hfinal, cell_final, Finset.mem_singleton] using hy
    simp [hyx]
  have havoid : ¬hits Γ k (address D k x) := terminal_avoids_marks (lt_of_le_of_ne hk hfinal)
  have haddr : address D k y = address D k x := mem_cell.mp hy
  have hxint := midpoint_inside hk x
  have hyint := midpoint_inside hk y
  rw [haddr] at hyint
  constructor
  · intro hl
    by_contra! hu
    exact havoid ⟨z, hz, hyint.1.trans hl, hu.trans_lt hxint.2⟩
  · intro hl
    by_contra! hu
    exact havoid ⟨z, hz, hxint.1.trans hl, hu.trans_lt hyint.2⟩

/-- An adaptive atom that meets a half-open interval with marked endpoints
is wholly contained in its discretization. -/
theorem terminal_refines_marked_interval {D i : ℕ} {Γ : Set ℝ}
    {l u : ℝ} (hl : l ∈ Γ) (hu : u ∈ Γ) (A : Finset (Point D))
    (hA : A ∈ terminal D i Γ) :
    A ⊆ Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u) ∨
      Disjoint A (Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u)) := by
  classical
  by_cases hd : Disjoint A (Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u))
  · exact Or.inr hd
  obtain ⟨x, hxA, hxI⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨w, rfl⟩ := mem_terminal.mp hA
  have heq := terminalCell_eq_of_mem hxA
  refine Or.inl ?_
  intro y hy
  rw [← heq] at hy
  have hxl := (Finset.mem_filter.mp hxI).2.1
  have hxu := (Finset.mem_filter.mp hxI).2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_of_not_gt fun h => (not_lt_of_ge hxl) ((midpoint_lt_iff_of_mem_terminal hy hl).mp h),
    (midpoint_lt_iff_of_mem_terminal hy hu).mpr hxu⟩


/-- Enumerate the final unit intervals in a prescribed coarse grid cell. -/
def finePoint {D k : ℕ} (hk : k ≤ D) (j : Fin (denominator k)) (r : Fin (step D k)) : Point D :=
  ⟨r.val + step D k * j.val, calc
    r.val + step D k * j.val < step D k * (j.val + 1) := by
      rw [Nat.mul_succ, Nat.add_comm]; exact Nat.add_lt_add_left r.isLt _
    _ ≤ step D k * denominator k := Nat.mul_le_mul_left _ j.isLt
    _ = denominator D := step_mul hk⟩

theorem address_finePoint {D k : ℕ} (hk : k ≤ D) (j : Fin (denominator k))
    (r : Fin (step D k)) : address D k (finePoint hk j r) = j.val := by
  change (_ + step D k * j.val) / step D k = _
  rw [Nat.add_mul_div_left _ _ (step_pos hk), Nat.div_eq_of_lt r.isLt, zero_add]

/-- The coarse fiber is in bijection with its consecutive fine offsets. -/
def fiberEquiv {D k : ℕ} (hk : k ≤ D) (x : Point D) :
    Fin (step D k) ≃ ↥(cell D k x) where
  toFun r := ⟨finePoint hk ⟨_, address_lt hk x⟩ r, mem_cell.mpr (address_finePoint hk _ _)⟩
  invFun y := ⟨y.1.val % step D k, Nat.mod_lt _ (step_pos hk)⟩
  left_inv r := by
    apply Fin.ext
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt r.isLt)
  right_inv y := by
    apply Subtype.ext
    apply Fin.ext
    change y.val.val % step D k + step D k * address D k x = y.val.val
    rw [← mem_cell.mp y.property]
    exact Nat.mod_add_div _ _

/-- Every coarse cell contains precisely den(D)/den(k) final units. -/
theorem cell_card {D k : ℕ} (hk : k ≤ D) (x : Point D) :
    (cell D k x).card = step D k := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (fiberEquiv hk x)).symm


/-- A cyclic grid point cannot lie strictly inside a cell of the same level. -/
theorem onGrid_not_interior {k : ℕ} {z : ℝ} (hz : OnGrid k z) (j : ℕ) :
    ¬ ((j : ℝ) / denominator k < z ∧ z < ((j : ℝ) + 1) / denominator k) := by
  obtain ⟨m, rfl⟩ := hz
  have hd : (0 : ℝ) < denominator k := by exact_mod_cast denominator_pos k
  simp only [div_lt_div_iff_of_pos_right hd]
  rintro ⟨h1, h2⟩
  have h1' : (j : ℤ) < m := by exact_mod_cast h1
  have h2' : m < (j : ℤ) + 1 := by exact_mod_cast h2
  omega

theorem lower_start {D i : ℕ} (hi : i ≤ D) (Γ : Set ℝ) (x : Point D) :
    i ≤ terminalDepth D i Γ x := by
  rcases terminalDepth_stops D i Γ x with h | h
  · exact hi.trans (le_of_eq h.symm)
  · exact h.1

/-- At the original level i, its own cyclic grid faces may serve as
rectangle edges without being included among the refinement endpoints. -/
theorem midpoint_lt_iff_of_mem_terminal_or_grid {D i : ℕ} (hi : i ≤ D) {Γ : Set ℝ}
    {x y : Point D} (hy : y ∈ terminalCell D i Γ x) {z : ℝ}
    (hz : z ∈ Γ ∨ OnGrid i z) : midpoint D y < z ↔ midpoint D x < z := by
  rcases hz with h | h
  · exact midpoint_lt_iff_of_mem_terminal hy h
  have hiCell : y ∈ cell D i x := cell_nested (lower_start hi Γ x) (terminalDepth_le _ _ _ _) x hy
  have haddr := mem_cell.mp hiCell
  have xl := midpoint_inside hi x
  have yl := midpoint_inside hi y
  rw [haddr] at yl
  have bad := onGrid_not_interior h (address D i x)
  constructor
  · intro hl
    by_contra! hh
    exact bad ⟨yl.1.trans hl, hh.trans_lt xl.2⟩
  · intro hl
    by_contra! hh
    exact bad ⟨xl.1.trans hl, hh.trans_lt yl.2⟩

theorem terminal_refines_interval {D i : ℕ} (hi : i ≤ D) {Γ : Set ℝ}
    {l u : ℝ} (hl : l ∈ Γ ∨ OnGrid i l) (hu : u ∈ Γ ∨ OnGrid i u)
    (A : Finset (Point D)) (hA : A ∈ terminal D i Γ) :
    A ⊆ Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u) ∨
      Disjoint A (Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u)) := by
  classical
  by_cases hd : Disjoint A (Finset.univ.filter (fun p => l ≤ midpoint D p ∧ midpoint D p < u))
  · exact Or.inr hd
  obtain ⟨x, hxA, hxI⟩ := Finset.not_disjoint_iff.mp hd
  obtain ⟨w, rfl⟩ := mem_terminal.mp hA
  refine Or.inl ?_
  intro y hy
  rw [← terminalCell_eq_of_mem hxA] at hy
  have hxL := (Finset.mem_filter.mp hxI).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt fun hyL =>
    (not_lt_of_ge hxL.1) ((midpoint_lt_iff_of_mem_terminal_or_grid hi hy hl).mp hyL),
    (midpoint_lt_iff_of_mem_terminal_or_grid hi hy hu).mpr hxL.2⟩

end CubeJohnNirenberg.AlgorithmC.AdaptiveGrid
