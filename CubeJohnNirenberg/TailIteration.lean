module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

public section

namespace CubeJohnNirenberg

/-- At the optimal mass ratio, its 43rd power is exactly e. -/
theorem optimal_ratio_pow :
    Real.exp (1 / 43) ^ 43 = Real.exp 1 := by
  rw [← Real.exp_nat_mul]
  norm_num

theorem optimal_density_step (N : ℝ) :
    (1 / ((2 : ℝ) ^ 759 * (1 + (Real.exp (1 / 43) - 1)) ^ 43)) *
      (N * ((2 : ℝ) ^ 759 * Real.exp 1)) = N := by
  rw [show 1 + (Real.exp (1 / 43) - 1) = Real.exp (1 / 43) by ring,
    optimal_ratio_pow]
  field_simp

private theorem exp_le_twice_exp_of_le {x y : ℝ} (h : x ≤ y + 1 / 2) :
    Real.exp x ≤ 2 * Real.exp y := by
  have hfac : 1 ≤ 2 * Real.exp (y - x) := by
    linarith [Real.add_one_le_exp (y - x)]
  rw [Real.exp_sub, ← mul_div_assoc] at hfac
  simpa using (le_div_iff₀ (Real.exp_pos x)).mp hfac

/-- Iterate the contraction at the lattice 2N + k d, then apply monotonicity
between lattice points. The seed at 2N is the Markov bound. -/
private theorem tail_iteration (p : ℝ → ℝ) (N d : ℝ) (hN : 0 < N)
    (hdN : 2 * N ≤ d) (hmono : AntitoneOn p (Set.Ici 0))
    (hle : ∀ t, 0 ≤ t → p t ≤ 1) (hseed : p (2 * N) ≤ 1 / 2)
    (hstep : ∀ v, 0 ≤ v → p v ≤ 1 / 2 →
      p (v + d) ≤ p v / Real.exp (1 / 43)) :
    ∀ t, 0 < t → p t ≤ 2 * Real.exp (-t / (43 * d)) := by
  have hd : 0 < d := by linarith
  have hden : 0 < 43 * d := by positivity
  have lattice (k : ℕ) : p (2 * N + k * d) ≤ Real.exp (-(k : ℝ) / 43) := by
    induction k with
    | zero =>
      simpa using hseed.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
    | succ k ih =>
      have hv : 0 ≤ 2 * N + k * d := by positivity
      have hm : p (2 * N + k * d) ≤ p (2 * N) :=
        hmono (show 0 ≤ 2 * N by positivity) hv (le_add_of_nonneg_right (by positivity))
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      refine (hstep _ hv (hm.trans hseed)).trans ?_
      refine (div_le_div_of_nonneg_right ih (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_sub]
      congr 1
      ring
  intro t ht
  by_cases hstart : 2 * N ≤ t
  · let k := ⌊(t - 2 * N) / d⌋₊
    have hk₁ : (k : ℝ) * d ≤ t - 2 * N :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hstart) hd.le))
    have hk₂ : t - 2 * N < ((k : ℝ) + 1) * d :=
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hp : p t ≤ p (2 * N + k * d) :=
      hmono (show 0 ≤ 2 * N + k * d by positivity) ht.le (by linarith)
    apply (hp.trans (lattice k)).trans
    apply exp_le_twice_exp_of_le
    have hxy : -(k : ℝ) / 43 - 1 / 2 ≤ -t / (43 * d) :=
      (le_div_iff₀ hden).mpr (by nlinarith)
    linarith
  · apply (hle t ht.le).trans
    rw [← Real.exp_zero]
    apply exp_le_twice_exp_of_le
    have hxy : -(1 / 2 : ℝ) ≤ -t / (43 * d) :=
      (le_div_iff₀ hden).mpr (by linarith)
    linarith

/-- The explicit John–Nirenberg rate obtained at r = exp(1/43). -/
theorem tail_iteration_explicit (p : ℝ → ℝ) (N : ℝ) (hN : 0 < N)
    (hmono : AntitoneOn p (Set.Ici 0)) (hle : ∀ t, 0 ≤ t → p t ≤ 1)
    (hseed : p (2 * N) ≤ 1 / 2)
    (hstep : ∀ v, 0 ≤ v → p v ≤ 1 / 2 →
      p (v + N * ((2 : ℝ) ^ 759 * Real.exp 1)) ≤ p v / Real.exp (1 / 43)) :
    ∀ t, 0 < t → p t ≤ 2 * Real.exp (-t / (2 ^ 759 * 43 * Real.exp 1 * N)) := by
  have hscale : (2 : ℝ) ≤ 2 ^ 759 * Real.exp 1 := calc
    (2 : ℝ) = 2 ^ 1 := by simp
    _ ≤ 2 ^ 759 := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ 2 ^ 759 * Real.exp 1 :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
  have hwidth : 2 * N ≤ N * (2 ^ 759 * Real.exp 1) := by
    simpa [mul_comm N 2] using mul_le_mul_of_nonneg_left hscale hN.le
  rw [show (2 : ℝ) ^ 759 * 43 * Real.exp 1 * N =
      43 * (N * (2 ^ 759 * Real.exp 1)) by ac_rfl]
  exact tail_iteration p N _ hN hwidth hmono hle hseed hstep

end CubeJohnNirenberg
