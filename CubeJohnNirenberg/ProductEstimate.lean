module

public import CubeJohnNirenberg.TwoPointMoment
public import CubeJohnNirenberg.OddGridMoment
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-! Finite kernel estimates used to count pairs of points in a refinement rectangle. -/

@[expose] public section

namespace CubeJohnNirenberg.ProductEstimate

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Weighted finite `L^r` norm of a nonnegative input. -/
noncomputable def momentNorm (r : ℝ) (m f : α → ℝ) : ℝ :=
  (∑ a, m a * f a ^ r) ^ (1 / r)

/-- The pair weight records the chance of sampling two old cells in one new cell. -/
def PairBound (r : ℝ) (m : α → ℝ) (k : α → α → ℝ) : Prop :=
  ∀ (f g : α → ℝ), (∀ a, 0 ≤ f a) → (∀ a, 0 ≤ g a) →
    ∑ a, ∑ c, k a c * f a * g c ≤ momentNorm r m f * momentNorm r m g

private theorem momentNorm_nonneg {r : ℝ} {m f : α → ℝ}
    (hm : ∀ a, 0 ≤ m a) (hf : ∀ a, 0 ≤ f a) : 0 ≤ momentNorm r m f :=
  Real.rpow_nonneg (sum_nonneg fun a _ => mul_nonneg (hm a) (Real.rpow_nonneg (hf a) _)) _

private theorem momentNorm_sections {r : ℝ} (hr : r ≠ 0)
    {m : α → ℝ} {n : β → ℝ} (hn : ∀ b, 0 ≤ n b) {f : α × β → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    momentNorm r m (fun a => momentNorm r n (fun b => f (a, b))) =
      momentNorm r (fun x : α × β => m x.1 * n x.2) f := by
  unfold momentNorm
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hnonneg : 0 ≤ ∑ b, n b * f (a, b) ^ r :=
    sum_nonneg fun b _ => mul_nonneg (hn b) (Real.rpow_nonneg (hf _) _)
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hr, Real.rpow_one, mul_sum]
  simp only [mul_assoc]

/-- The one-coordinate pair inequality tensorizes, with the same exponent and constant.
The proof applies it first to sections and then to the norms of those sections. -/
theorem tensor {r : ℝ} (hr : r ≠ 0)
    {m : α → ℝ} {n : β → ℝ} {k : α → α → ℝ} {l : β → β → ℝ}
    (hn : ∀ b, 0 ≤ n b) (hk : ∀ a c, 0 ≤ k a c)
    (hα : PairBound r m k) (hβ : PairBound r n l) :
    PairBound r (fun x : α × β => m x.1 * n x.2)
      (fun x y => k x.1 y.1 * l x.2 y.2) := by
  intro f g hf hg
  let F (a : α) := momentNorm r n (fun b => f (a,b))
  let G (a : α) := momentNorm r n (fun b => g (a,b))
  calc
    _ = ∑ a, ∑ c, k a c * (∑ b, ∑ d, l b d * f (a,b) * g (c,d)) := by
      simp only [Fintype.sum_prod_type, mul_sum, mul_assoc]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ ≤ ∑ a, ∑ c, k a c * (F a * G c) := by
      exact sum_le_sum fun a _ => sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hβ _ _ (fun b => hf (a,b)) (fun d => hg (c,d))) (hk a c)
    _ ≤ momentNorm r m F * momentNorm r m G := by
      simpa only [mul_assoc] using hα F G
        (fun a => momentNorm_nonneg hn (fun b => hf (a,b)))
        (fun c => momentNorm_nonneg hn (fun d => hg (c,d)))
    _ = _ := by
      rw [show momentNorm r m F = _ from momentNorm_sections hr hn hf,
          show momentNorm r m G = _ from momentNorm_sections hr hn hg]

/-- Uniform numerical bound for the one interval crossed by an old grid cut. -/
theorem crossing_variance {b p j : ℕ}
    (hb : b ∈ ([2, 3, 5, 7] : List ℕ)) (hp : p ∈ ([2, 3, 5, 7] : List ℕ))
    (hne : b ≠ p) (hj : 0 < j) (hjb : j < b) :
    (1 : ℝ) / 44 ≤ (j : ℝ) * ((b : ℝ) - j) / ((p : ℝ) * (b : ℝ) ^ 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hp
  rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hp with rfl | rfl | rfl | rfl <;>
    first | contradiction | (interval_cases j <;> norm_num)

/-- If only one subinterval crosses an old cut, its loss of variance suffices
for the one-coordinate `L^(21/11)` to `L^2` bound. -/
theorem single_cut {b p j : ℕ} {a c u v : ℝ}
    (hb : b ∈ ([2, 3, 5, 7] : List ℕ)) (hp : p ∈ ([2, 3, 5, 7] : List ℕ))
    (hne : b ≠ p) (hj : 0 < j) (hjb : j < b)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * a^2 + v * c^2 - ((j : ℝ) * ((b : ℝ) - j) / ((p : ℝ) * (b : ℝ)^2)) * (a-c)^2 ≤
      (u * a^(21/11 : ℝ) + v * c^(21/11 : ℝ))^(22/21 : ℝ) := by
  have h := two_point (r := 21/11) (by norm_num) (by norm_num) ha hc hu hv huv
  norm_num at h
  have hcross := mul_le_mul_of_nonneg_right (crossing_variance hb hp hne hj hjb) (sq_nonneg (a-c))
  linarith

/-- The coefficient from the marked and unmarked cubes in a round. -/
theorem marked_coefficient {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    2 * (14 * u) ^ (1 / 21 : ℝ) + 2 * u ≤ 6 * u ^ (1 / 21 : ℝ) := by
  have h14 : (14 : ℝ) ^ (1 / 21 : ℝ) ≤ 2 := by
    calc
      _ ≤ ((2 : ℝ) ^ (21 : ℝ)) ^ (1 / 21 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hu'' : u ≤ u ^ (1 / 21 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hu hu' (show (1 / 21 : ℝ) ≤ 1 by norm_num)
  rw [Real.mul_rpow (by norm_num : 0 ≤ (14 : ℝ)) hu.le]
  nlinarith [mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hu.le (1 / 21 : ℝ))]


private theorem weighted_holder {m f g : α → ℝ} (hm : ∀ a, 0 ≤ m a)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) :
    ∑ a, m a * f a * g a ≤ momentNorm (21/11) m f * momentNorm (21/10) m g := by
  let F (a : α) := (m a)^(11/21:ℝ) * f a
  let G (a : α) := (m a)^(10/21:ℝ) * g a
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (show Real.HolderConjugate (21/11) (21/10) from Real.holderConjugate_iff.mpr
      ⟨by norm_num, by norm_num⟩)
    (show ∀ a ∈ univ, 0 ≤ F a from fun a _ => mul_nonneg (Real.rpow_nonneg (hm a) _) (hf a))
    (show ∀ a ∈ univ, 0 ≤ G a from fun a _ => mul_nonneg (Real.rpow_nonneg (hm a) _) (hg a))
  have hfg (a : α) : F a * G a = m a * f a * g a := by
    calc
      _ = ((m a)^(11/21:ℝ) * (m a)^(10/21:ℝ)) * f a * g a := by dsimp [F,G]; ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (hm a) (by norm_num) (by norm_num)]
        norm_num
  have hF (a : α) : (F a)^(21/11:ℝ) = m a * (f a)^(21/11:ℝ) := by
    dsimp [F]; rw [Real.mul_rpow (Real.rpow_nonneg (hm a) _) (hf a), ← Real.rpow_mul (hm a)]; norm_num
  have hG (a : α) : (G a)^(21/10:ℝ) = m a * (g a)^(21/10:ℝ) := by
    dsimp [G]; rw [Real.mul_rpow (Real.rpow_nonneg (hm a) _) (hg a), ← Real.rpow_mul (hm a)]; norm_num
  simpa only [momentNorm,hfg,hF,hG] using h

/-- The old grid has equal total weight on either side of the central cell.
The sign is 1 on the left, -1 on the right, and 0 on the central cell. The
averages over the two half-intervals are c+d and c-d. -/
theorem odd_grid {m f sign : α → ℝ} {θ : ℝ} (hm : ∀ a, 0 ≤ m a)
    (hf : ∀ a, 0 ≤ f a) (hsign : ∀ a, |sign a| ≤ 1) (hθ : 0 ≤ θ) (hθ' : θ ≤ 6/7)
    (hweights : ∀ φ : ℝ → ℝ, ∑ a, m a * φ (sign a) =
      θ/2 * (φ 1 + φ (-1)) + (1-θ)*φ 0) :
    let c := ∑ a, m a * f a
    let d := ∑ a, m a * f a * sign a
    c^2+d^2 ≤ (momentNorm (21/11) m f)^2 := by
  let c := ∑ a, m a * f a
  let d := ∑ a, m a * f a * sign a
  change c^2+d^2 ≤ _
  have hf' a : 0 ≤ m a * f a := mul_nonneg (hm a) (hf a)
  have hc : 0 ≤ c := sum_nonneg fun a _ => hf' a
  have hd : |d| ≤ c := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro a _
    rw [abs_mul, abs_of_nonneg (hf' a)]
    simpa using mul_le_mul_of_nonneg_left (hsign a) (hf' a)
  let adj (a : α) := c + d*sign a
  have hadj a : 0 ≤ adj a := by
    have h := (mul_le_mul_of_nonneg_left (hsign a) (abs_nonneg d)).trans (by simpa using hd)
    rw [← abs_mul, abs_le] at h
    dsimp [adj]; linarith [h.1]
  have h := weighted_holder hm hf hadj
  have hdual : ∑ a, m a * f a * adj a = c^2+d^2 := by
    simp only [adj,mul_add,mul_assoc]
    simp_rw [show ∀ a, m a * (f a * c) = m a * f a * c by intro a; ring,
      show ∀ a, m a * (f a * (d * sign a)) = m a * f a * sign a * d by intro a; ring]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    change c*c+d*d = _
    ring
  have hdist := hweights (fun j => (c+d*j)^(21/10:ℝ))
  simp only [mul_one, mul_neg_one, mul_zero, add_zero, ← sub_eq_add_neg] at hdist
  have hmoment := (odd_grid_moment hc hd hθ hθ')
  have htotal : 0 ≤ c^2+d^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm : momentNorm (21/10) m adj ≤ Real.sqrt (c^2+d^2) := by
    unfold momentNorm
    rw [show (1 / (21/10) : ℝ) = 10/21 by norm_num]
    calc
      _ ≤ ((c^2+d^2)^(21/20:ℝ))^(10/21:ℝ) :=
        Real.rpow_le_rpow (sum_nonneg fun a _ => mul_nonneg (hm a) (Real.rpow_nonneg (hadj a) _))
          (hdist.le.trans hmoment) (by norm_num)
      _ = _ := by rw [← Real.rpow_mul htotal, Real.sqrt_eq_rpow]; norm_num
  have hlen := (hdual ▸ h).trans (mul_le_mul_of_nonneg_left hnorm (momentNorm_nonneg hm hf))
  have hsqrt := Real.sq_sqrt htotal
  nlinarith [sq_nonneg (momentNorm (21/11) m f - Real.sqrt (c^2+d^2))]


private theorem reindex {r : ℝ} {m : α → ℝ} {k : α → α → ℝ} (h : PairBound r m k)
    (e : β ≃ α) : PairBound r (fun x => m (e x)) (fun x y => k (e x) (e y)) := by
  intro f g hf hg
  have h' := h (fun a => f (e.symm a)) (fun a => g (e.symm a))
    (fun a => hf _) (fun a => hg _)
  unfold momentNorm at *
  change ∑ x, ∑ y, k (e x) (e y) * f x * g y ≤ _
  simp_rw [← e.sum_comp (fun y => k _ y * f (e.symm _) * g (e.symm y)), e.symm_apply_apply] at h'
  simpa only [← e.sum_comp (fun a => m a * f (e.symm a)^r),
    ← e.sum_comp (fun a => m a * g (e.symm a)^r),
    ← e.sum_comp (fun a => ∑ b, k a (e b) * f (e.symm a) * g b),
    e.symm_apply_apply] using h'

/-- Products of any finite number of coordinate kernels have the same pair exponent. -/
theorem rectangle {n : ℕ} {r : ℝ} (hr : 0 < r) (m : Fin n → α → ℝ)
    (k : Fin n → α → α → ℝ) (hm : ∀ i a, 0 ≤ m i a) (hk : ∀ i a b, 0 ≤ k i a b)
    (h : ∀ i, PairBound r (m i) (k i)) :
    PairBound r (fun x : Fin n → α => ∏ i, m i (x i))
      (fun x y => ∏ i, k i (x i) (y i)) := by
  classical
  induction n with
  | zero =>
    intro f g hf hg
    simp only [Fin.prod_univ_zero, one_mul, Fintype.sum_unique, momentNorm]
    rw [← Real.rpow_mul (hf _), ← Real.rpow_mul (hg _), mul_one_div_cancel hr.ne', Real.rpow_one, Real.rpow_one]
  | succ n ih =>
    have ht := tensor hr.ne' (fun x : Fin n → α => prod_nonneg fun i _ => hm i.succ (x i))
      (hk 0) (h 0) (ih (fun i => m i.succ) (fun i => k i.succ)
        (fun i => hm i.succ) (fun i => hk i.succ) (fun i => h i.succ))
    have he := reindex ht (Fin.consEquiv (fun _ : Fin (n+1) => α)).symm
    simpa only [Fin.prod_univ_succ, Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail] using he


/-- Cauchy–Schwarz turns an `L^r → L²` averaging estimate into the pair
inequality for its kernel. The rows of U index the final intervals. -/
theorem kernel_of_averages {r : ℝ} {m : α → ℝ} (hm : ∀ a, 0 ≤ m a)
    (w : β → ℝ) (hw : ∀ v, 0 ≤ w v) (U : β → α → ℝ)
    (hnorm : ∀ f : α → ℝ, (∀ a, 0 ≤ f a) →
      ∑ v, w v * (∑ a, U v a * f a)^2 ≤ (momentNorm r m f)^2) :
    PairBound r m (fun a c => ∑ v, w v * U v a * U v c) := by
  intro f g hf hg
  let T (h : α → ℝ) (v : β) := Real.sqrt (w v) * ∑ a, U v a * h a
  have hs {h : α → ℝ} (hh : ∀ a, 0 ≤ h a) :
      Real.sqrt (∑ v, (T h v)^2) ≤ momentNorm r m h := by
    apply (Real.sqrt_le_left (momentNorm_nonneg hm hh)).mpr
    simpa only [T,mul_pow,Real.sq_sqrt (hw _)] using hnorm h hh
  calc
    _ = ∑ a, ∑ v, ∑ c, w v * U v a * U v c * f a * g c := by
      simp only [sum_mul]
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ v, ∑ a, ∑ c, w v * U v a * U v c * f a * g c := sum_comm
    _ = ∑ v, T f v * T g v := by
      apply sum_congr rfl
      intro v _
      dsimp [T]
      rw [show ∀ x y : ℝ, Real.sqrt (w v) * x * (Real.sqrt (w v) * y) = w v * (x*y)
        from fun x y => by nlinarith only [Real.sq_sqrt (hw v), congrArg (· * (x*y)) (Real.sq_sqrt (hw v))]]
      simp only [sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro c _
      ring
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans
      (mul_le_mul (hs hf) (hs hg) (Real.sqrt_nonneg _) (momentNorm_nonneg hm hf))

/-- On indicator functions the two moments reduce to the masses of the sets. -/
theorem sets {r : ℝ} (hr : 0 < r) {m : α → ℝ} (hm : ∀ a, 0 ≤ m a)
    {k : α → α → ℝ} (hk : PairBound r m k) (B C : Finset α) :
    ∑ a ∈ B, ∑ c ∈ C, k a c ≤ ((∑ a ∈ B, m a) * (∑ c ∈ C, m c))^(1/r) := by
  classical
  let f (S : Finset α) (a : α) : ℝ := if a ∈ S then 1 else 0
  have hf S a : 0 ≤ f S a := by dsimp [f]; split <;> norm_num
  have h := hk (f B) (f C) (hf _) (hf _)
  rw [Real.mul_rpow (sum_nonneg fun a _ => hm a) (sum_nonneg fun c _ => hm c)]
  have hsum (a : α) : (∑ c ∈ C, if a ∈ B then k a c else 0) =
      if a ∈ B then ∑ c ∈ C, k a c else 0 := by
    by_cases ha : a ∈ B <;> simp [ha]
  simpa only [momentNorm, f, mul_ite, mul_one, mul_zero, ite_pow, Real.one_rpow,
    Real.zero_rpow hr.ne', ite_mul, zero_mul, sum_ite_mem, univ_inter, hsum] using h

end CubeJohnNirenberg.ProductEstimate
