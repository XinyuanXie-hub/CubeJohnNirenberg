module

public import CubeJohnNirenberg.ProductEstimate
import Mathlib.Tactic

public section

namespace CubeJohnNirenberg.ProductEstimate

open Finset

/-- Each kept cube belongs to its first marked rectangle in the round, if there
is one. The pair estimate on each marked rectangle and the low densities on
the remaining cubes control the squared density of the entire stopped family. -/
theorem marked_energy {S W : Type*} [Fintype S] [Fintype W] [DecidableEq S]
    (group : W → Option S) (volume density : W → ℝ) (parentVolume parentDensity : S → ℝ)
    {cutoff D : ℝ} (hcut : 0 < cutoff) (hcut' : cutoff ≤ 1)
    (hv : ∀ w, 0 ≤ volume w) (hd : ∀ w, 0 ≤ density w)
    (hpv : ∀ s, 0 ≤ parentVolume s) (hpd : ∀ s, 0 ≤ parentDensity s)
    (hsmall : ∀ w, group w = none → density w ≤ 2 * cutoff)
    (hmark : ∀ s, parentDensity s ≤ 14 * cutoff)
    (hpair : ∀ s, ∑ w with group w = some s, volume w * (density w)^2 ≤
      parentVolume s * (parentDensity s)^(22/21 : ℝ))
    (hhalf : ∀ s, parentVolume s * parentDensity s ≤
      2 * ∑ w with group w = some s, volume w * density w)
    (htotal : ∑ w, volume w * density w ≤ D) :
    ∑ w, volume w * (density w)^2 ≤ 6 * cutoff^(1/21:ℝ) * D := by
  classical
  let C := 6 * cutoff^(1/21:ℝ)
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (Real.rpow_nonneg hcut.le _)
  have hcoef := marked_coefficient hcut hcut'
  have hpow : 0 ≤ (14*cutoff)^(1/21:ℝ) := Real.rpow_nonneg (by positivity) _
  have hlocal (label : Option S) : (∑ w with group w = label, volume w * (density w)^2) ≤
      C * ∑ w with group w = label, volume w * density w := by
    cases label with
    | none =>
      rw [mul_sum]
      apply sum_le_sum
      intro w hw
      have hl : density w ≤ C := (hsmall w (mem_filter.mp hw).2).trans (by dsimp [C]; linarith)
      nlinarith only [mul_nonneg (mul_nonneg (hv w) (hd w)) (sub_nonneg.mpr hl)]
    | some s =>
      let mass := ∑ w with group w = some s, volume w * density w
      have hmass : 0 ≤ mass := sum_nonneg fun w _ => mul_nonneg (hv w) (hd w)
      have hpow' := Real.rpow_le_rpow (hpd s) (hmark s) (show 0 ≤ (1/21:ℝ) by norm_num)
      calc
        _ ≤ _ := hpair s
        _ = (parentDensity s)^(1/21:ℝ) * (parentVolume s * parentDensity s) := by
          rw [show (22/21:ℝ) = 1/21+1 by norm_num,
            Real.rpow_add_of_nonneg (hpd s) (by norm_num) (by norm_num), Real.rpow_one]
          ring
        _ ≤ (14*cutoff)^(1/21:ℝ) * (2*mass) :=
          mul_le_mul hpow' (hhalf s) (mul_nonneg (hpv s) (hpd s)) hpow
        _ ≤ C * mass := by
          dsimp [C]
          have h := mul_le_mul_of_nonneg_right (show 2*(14*cutoff)^(1/21:ℝ) ≤ 6*cutoff^(1/21:ℝ) by linarith) hmass
          linarith
  have hsum := sum_le_sum (s := univ) (fun o _ => hlocal o)
  simp only [← mul_sum, sum_fiberwise] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left htotal hC)

end CubeJohnNirenberg.ProductEstimate
