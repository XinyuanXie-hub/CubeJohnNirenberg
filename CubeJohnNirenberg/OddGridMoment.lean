module
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

@[expose] public section

namespace CubeJohnNirenberg.ProductEstimate
open Set Real

private theorem symmetric_moment {s c d : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hd : |d| ≤ c) :
    ((c+d)^s+(c-d)^s)/2 ≤ c^s + s*(s-1)*c^(s-2)*d^2/2 := by
  let A := s * (s-1) * c^(s-2)
  let H (x : ℝ) := (A*x^2 - ((c+x)^s + (c-x)^s))/2
  let H' (x : ℝ) := (2*A*x - s*((c+x)^(s-1)-(c-x)^(s-1)))/2
  let H'' (x : ℝ) := A - s*(s-1)*(((c+x)^(s-2)+(c-x)^(s-2))/2)
  have hcurv : ConvexOn ℝ (Icc (-c) c) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := H') (f'' := H'')
    · dsimp [H]; fun_prop (disch := linarith)
    · intro x hx
      have hp := ((hasDerivAt_id x).const_add c).rpow_const (p := s) (Or.inr (by linarith))
      have hn := ((hasDerivAt_id x).const_sub c).rpow_const (p := s) (Or.inr (by linarith))
      convert! ((((hasDerivAt_pow 2 x).const_mul A).sub (hp.add hn)).div_const 2).hasDerivWithinAt using 1
      dsimp [H']; ring
    · intro x hx
      have hp := ((hasDerivAt_id x).const_add c).rpow_const (p := s-1) (Or.inr (by linarith))
      have hn := ((hasDerivAt_id x).const_sub c).rpow_const (p := s-1) (Or.inr (by linarith))
      convert! ((((hasDerivAt_id x).const_mul (2*A)).sub ((hp.sub hn).const_mul s)).div_const 2).hasDerivWithinAt using 1
      dsimp [H'']; ring_nf
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx₁,hx₂⟩ := hx
      have h := (Real.concaveOn_rpow (p := s-2) (by linarith) (by linarith)).2
        (show c+x ∈ Ici 0 by change 0 ≤ c+x; linarith)
        (show c-x ∈ Ici 0 by change 0 ≤ c-x; linarith)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num : (1/2:ℝ)+1/2=1)
      simp only [smul_eq_mul] at h
      rw [show 1/2*(c+x)+1/2*(c-x) = c by ring] at h
      have hspos : 0 ≤ s*(s-1) := mul_nonneg (by linarith) (by linarith)
      dsimp [H'',A]
      nlinarith [mul_nonneg hspos (sub_nonneg.mpr h)]
  obtain ⟨hl,hr⟩ := abs_le.mp hd
  have h := hcurv.2 (show d ∈ Icc (-c) c from ⟨hl,hr⟩)
    (show -d ∈ Icc (-c) c from ⟨by linarith, by linarith⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at h
  rw [show 1/2*d+1/2*(-d) = 0 by ring] at h
  norm_num [H, A, show c + -d = c-d by ring] at h
  linarith

private theorem power_tangent {c d s : ℝ} (hc : 0 ≤ c) (hs : 2 ≤ s) :
    c^s + (s/2)*c^(s-2)*d^2 ≤ (c^2+d^2)^(s/2) := by
  have hp : 1 ≤ s/2 := by linarith
  have hc₁ : c^s = (c^2)^(s/2) := by
    rw [← rpow_natCast_mul hc]
    congr 1; push_cast; ring
  obtain hd | hd := (sq_nonneg d).eq_or_lt
  · rw [← hd, mul_zero, add_zero, add_zero, hc₁]
  have h := (convexOn_rpow hp).le_slope_of_hasDerivAt
    (show c^2 ∈ Ici 0 from sq_nonneg c)
    (show c^2+d^2 ∈ Ici 0 from add_nonneg (sq_nonneg c) (sq_nonneg d))
    (by linarith) (hasDerivAt_rpow_const (Or.inr hp))
  rw [slope_def_field] at h
  simp only [add_sub_cancel_left] at h
  have hc₂ : (c^2)^(s/2-1) = c^(s-2) := by
    rw [← rpow_natCast_mul hc]
    congr 1; push_cast; ring
  rw [hc₂, le_div_iff₀ hd] at h
  rw [hc₁]
  linarith

/-- The adjoint of odd-grid averaging has entries c+d, c-d and c, with
weights θ/2, θ/2 and 1-θ. This is its two-output hypercontractive estimate. -/
theorem odd_grid_moment {c d θ : ℝ} (hc : 0 ≤ c) (hd : |d| ≤ c)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 6/7) :
    θ/2 * ((c+d)^(21/10:ℝ)+(c-d)^(21/10:ℝ)) + (1-θ)*c^(21/10:ℝ) ≤
      (c^2+d^2)^(21/20:ℝ) := by
  have h := symmetric_moment (s := 21/10) (by norm_num) (by norm_num) hd
  have h' := power_tangent (s := 21/10) (d := d) hc (by norm_num)
  norm_num at h h'
  have hh := mul_le_mul_of_nonneg_left h hθ
  have hnon := mul_nonneg (rpow_nonneg hc (1/10 : ℝ)) (sq_nonneg d)
  nlinarith [mul_nonneg (sub_nonneg.mpr hθ') hnon]

end CubeJohnNirenberg.ProductEstimate
