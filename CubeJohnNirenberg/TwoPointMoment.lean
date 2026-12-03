module
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate
open Set Real

private theorem negative_power_convex {q : ℝ} (hq : q ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ q) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi _)
    (f' := fun x => q * x ^ (q-1)) (f'' := fun x => q * (q-1) * x ^ (q-2))
  · intro x hx
    exact (continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hx))).continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_rpow_const (p := q) (Or.inl (ne_of_gt hx))).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    convert! ((hasDerivAt_rpow_const (p := q-1) (Or.inl (ne_of_gt hx))).const_mul q).hasDerivWithinAt using 1
    ring_nf
  · intro x hx
    rw [interior_Ioi] at hx
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hq (by linarith))
      (rpow_nonneg (le_of_lt hx) _)

private theorem curvature_weight {r a c u v : ℝ}
    (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 < a) (hc : 0 < c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    1 ≤ (u * a^r + v * c^r)^(2/r-1) * (u * a^(r-2) + v * c^(r-2)) := by
  have h := (negative_power_convex (show (r-2)/r ≤ 0 by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))).2
    (show a ^ r ∈ Ioi 0 from rpow_pos_of_pos ha _) (show c ^ r ∈ Ioi 0 from rpow_pos_of_pos hc _)
    hu hv huv
  simp only [smul_eq_mul, ← rpow_mul ha.le, ← rpow_mul hc.le] at h
  have hrr : r * ((r-2)/r) = r-2 := by field_simp
  rw [hrr] at h
  let A := u * a ^ r + v * c ^ r
  have hA : 0 < A := by
    by_cases h : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos h (rpow_pos_of_pos ha _))
        (mul_nonneg hv (rpow_nonneg hc.le _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu (rpow_nonneg ha.le _))
        (mul_pos (by linarith) (rpow_pos_of_pos hc _))
  calc
    1 = A^(2/r-1) * A^((r-2)/r) := by
      rw [← rpow_add hA, show 2/r-1+(r-2)/r = 0 by field_simp; ring, rpow_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (rpow_nonneg hA.le _)


/-- For exponents between one and two, the square of the two-point moment norm
has curvature at least `2 * (r-1)` along opposite translations. -/
private theorem pair_curvature {r m u v : ℝ} (hr : 1 < r) (hr' : r ≤ 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    ConvexOn ℝ (Icc (-m) m) (fun t : ℝ =>
      (u * (m + t)^r + v * (m-t)^r)^(2/r) - (r-1) * t^2) := by
  let A (t : ℝ) := u * (m+t)^r + v * (m-t)^r
  let D (t : ℝ) := u * (m+t)^(r-1) - v * (m-t)^(r-1)
  let E (t : ℝ) := u * (m+t)^(r-2) + v * (m-t)^(r-2)
  have hA' {x : ℝ} (hp : 0 < m+x) (hn : 0 < m-x) :
      HasDerivAt A (r * D x) x := by
    convert! ((((hasDerivAt_id x).const_add m).rpow_const (p := r) (.inl hp.ne')).const_mul u).add
      ((((hasDerivAt_id x).const_sub m).rpow_const (p := r) (.inl hn.ne')).const_mul v) using 1
    dsimp [D]; ring
  have hD' {x : ℝ} (hp : 0 < m+x) (hn : 0 < m-x) :
      HasDerivAt D ((r-1) * E x) x := by
    convert! ((((hasDerivAt_id x).const_add m).rpow_const (p := r-1) (.inl hp.ne')).const_mul u).sub
      ((((hasDerivAt_id x).const_sub m).rpow_const (p := r-1) (.inl hn.ne')).const_mul v) using 1
    dsimp [E]; ring_nf
  have hApos {x : ℝ} (hp : 0 < m+x) (hn : 0 < m-x) : 0 < A x := by
    by_cases h : 0 < u
    · exact add_pos_of_pos_of_nonneg (mul_pos h (rpow_pos_of_pos hp _))
        (mul_nonneg hv (rpow_nonneg hn.le _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu (rpow_nonneg hp.le _))
        (mul_pos (by linarith) (rpow_pos_of_pos hn _))
  let deriv₁ (x : ℝ) := 2 * (A x)^(2/r-1) * D x - 2 * (r-1) * x
  let deriv₂ (x : ℝ) := 2 * r * (2/r-1) * (A x)^(2/r-2) * (D x)^2 +
    2 * (r-1) * (A x)^(2/r-1) * E x - 2 * (r-1)
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := deriv₁) (f'' := deriv₂)
  · have hr0 : 0 ≤ r := by linarith
    have hs0 : 0 ≤ 2/r := by positivity
    fun_prop (disch := positivity)
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx₁,hx₂⟩ := hx
    have hp : 0 < m+x := by linarith
    have hn : 0 < m-x := by linarith
    convert! (((hA' hp hn).rpow_const (p := 2/r) (.inl (hApos hp hn).ne')).sub
      (((hasDerivAt_id x).pow 2).const_mul (r-1))).hasDerivWithinAt using 1
    dsimp [deriv₁]; field_simp
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx₁,hx₂⟩ := hx
    have hp : 0 < m+x := by linarith
    have hn : 0 < m-x := by linarith
    convert! (((((hA' hp hn).rpow_const (p := 2/r-1) (.inl (hApos hp hn).ne')).const_mul 2).mul
      (hD' hp hn)).sub ((hasDerivAt_id x).const_mul (2*(r-1)))).hasDerivWithinAt using 1
    dsimp [deriv₂]; ring_nf
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx₁,hx₂⟩ := hx
    have hp : 0 < m+x := by linarith
    have hn : 0 < m-x := by linarith
    have he := curvature_weight hr hr' hp hn hu hv huv
    change 1 ≤ (A x)^(2/r-1) * E x at he
    have hs : 0 ≤ 2/r-1 := sub_nonneg.mpr ((le_div_iff₀ (by linarith)).mpr (by linarith))
    have ht : 0 ≤ 2 * r * (2/r-1) * (A x)^(2/r-2) * (D x)^2 := by
      have := rpow_nonneg (hApos hp hn).le (2/r-2)
      positivity
    dsimp [deriv₂]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (sub_nonneg.mpr he)]


private theorem pair_tangent {r m d u v : ℝ} (hr : 1 < r) (hr' : r ≤ 2)
    (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ m)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    m^2 + 2*m*(u-v)*d + (r-1)*d^2 ≤ (u*(m+d)^r+v*(m-d)^r)^(2/r) := by
  let H (t : ℝ) := (u * (m+t)^r + v * (m-t)^r)^(2/r) - (r-1)*t^2
  have hA : u*m^r + v*m^r = m^r := by rw [← add_mul, huv, one_mul]
  have h0 : H 0 = m^2 := by
    simp only [H, add_zero, sub_zero, hA, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      ← rpow_mul hm.le]
    rw [show r*(2/r) = 2 by field_simp]
    norm_num
  have hmoment : (m^r)^(2/r-1) * m^(r-1) = m := by
    rw [← rpow_mul hm.le, ← rpow_add hm]
    rw [show r*(2/r-1)+(r-1)=1 by field_simp; ring, rpow_one]
  have hder : HasDerivAt H (2*m*(u-v)) 0 := by
    have h₁ := (((hasDerivAt_id (0 : ℝ)).const_add m).rpow_const
      (p := r) (Or.inr hr.le)).const_mul u
    have h₂ := (((hasDerivAt_id (0 : ℝ)).const_sub m).rpow_const
      (p := r) (Or.inr hr.le)).const_mul v
    have hp : 1 ≤ 2/r := (le_div_iff₀ (by linarith)).mpr (by linarith)
    convert! (((h₁.add h₂).rpow_const (p := 2/r) (Or.inr hp)).sub
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul (r-1))) using 1
    simp [hA]
    calc
      _ = 2 * ((m^r)^(2/r-1)*m^(r-1)) * (u-v) := by rw [hmoment]
      _ = _ := by field_simp; ring
  have hs := (pair_curvature hr hr' hu hv huv).le_slope_of_hasDerivAt
    (show 0 ∈ Icc (-m) m from ⟨by linarith, hm.le⟩)
    (show d ∈ Icc (-m) m from ⟨by linarith, hd'⟩) hd hder
  change 2*m*(u-v) ≤ slope H 0 d at hs
  rw [slope_def_field, sub_zero, h0, le_div_iff₀ hd] at hs
  dsimp [H] at hs
  linarith

/-- A two-point moment estimate, including zero inputs and endpoint weights. -/
theorem two_point {r a c u v : ℝ} (hr : 1 < r) (hr' : r ≤ 2) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1) :
    u*a^2+v*c^2-(u*a^r+v*c^r)^(2/r) ≤ (2-r)/4*(a-c)^2 := by
  wlog hca : c ≤ a
  · have h := this hr hr' hc ha hv hu (by linarith) (by linarith)
    rw [add_comm (v * c^2), add_comm (v*c^r)] at h
    nlinarith
  obtain heq | hlt := hca.eq_or_lt
  · subst c
    simp only [← add_mul, huv, one_mul, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      ← rpow_mul ha]
    rw [show r*(2/r) = 2 by field_simp]
    norm_num
  let m := (a+c)/2
  let d := (a-c)/2
  have h := pair_tangent hr hr' (show 0 < m by dsimp [m]; linarith)
    (show 0 < d by dsimp [d]; linarith) (show d ≤ m by dsimp [d,m]; linarith) hu hv huv
  rw [show m+d=a by dsimp [m,d]; ring, show m-d=c by dsimp [m,d]; ring] at h
  dsimp [m,d] at h
  rw [show v=1-u by linarith] at h ⊢
  nlinarith


/-- The two-point deficit controls any finite distribution on the same
interval. The endpoint distribution can be chosen to preserve the r-th moment. -/
theorem finite_oscillation {α : Type*} [Fintype α] (m f : α → ℝ) {a b : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hm1 : ∑ i, m i = 1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hlo : ∀ i, a ≤ f i) (hhi : ∀ i, f i ≤ b) :
    (∑ i, m i * (f i)^2) - (∑ i, m i * (f i)^(21/11:ℝ))^(22/21:ℝ) ≤ (b-a)^2/44 := by
  let r : ℝ := 21/11
  have hr : 0 ≤ r := by norm_num [r]
  have mix (i : α) : ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧
      u*a^r+v*b^r = (f i)^r :=
    Icc_subset_segment ⟨rpow_le_rpow ha (hlo i) hr, rpow_le_rpow (ha.trans (hlo i)) (hhi i) hr⟩
  choose u v hu hv huv heq using mix
  let U := ∑ i, m i * u i
  let V := ∑ i, m i * v i
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hu i)
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (hv i)
  have hUV : U+V = 1 := by
    dsimp [U,V]; simp only [← Finset.sum_add_distrib, ← mul_add, huv, mul_one, hm1]
  have avg (x y : ℝ) : ∑ i, m i * (u i * x + v i * y) = U*x + V*y := by
    dsimp [U,V]; simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]
  have moment : ∑ i, m i * (f i)^r = U*a^r + V*b^r := by
    simp_rw [← heq]; exact avg _ _
  have power (x : ℝ) (hx : 0 ≤ x) : (x^r)^(22/21:ℝ) = x^2 := by
    rw [← rpow_mul hx]; norm_num [r]
  have chord (i : α) : (f i)^2 ≤ u i*a^2 + v i*b^2 := by
    have h := (convexOn_rpow (by norm_num : 1 ≤ (22/21:ℝ))).2
      (show a^r ∈ Ici 0 from rpow_nonneg ha _) (show b^r ∈ Ici 0 from rpow_nonneg (ha.trans hab) _)
      (hu i) (hv i) (huv i)
    simpa only [smul_eq_mul, heq, power _ ha, power _ (ha.trans hab),
      power _ (ha.trans (hlo i))] using h
  have second : ∑ i, m i*(f i)^2 ≤ U*a^2+V*b^2 := by
    rw [← avg]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord i) (hm i)
  have deficit := two_point (r := r) (by norm_num [r]) (by norm_num [r])
    ha (ha.trans hab) hU hV hUV
  change (∑ i, m i * (f i)^2) - (∑ i, m i * (f i)^r)^(22/21:ℝ) ≤ _
  rw [moment]
  rw [show 2 / r = (22/21:ℝ) by norm_num [r]] at deficit
  norm_num [r] at deficit
  linarith [show (b-a)^2 = (a-b)^2 by ring]

end CubeJohnNirenberg.ProductEstimate
