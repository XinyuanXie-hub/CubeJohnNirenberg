module

public import CubeJohnNirenberg.Selection
public import CubeJohnNirenberg.SchedulePacking
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.Selection

/-- Products from a prefix of the three-prime schedule. -/
@[expose] def primeProduct (p q r u v w : ℕ) := p ^ u * q ^ v * r ^ w

private theorem remove_common_powers {p q r u v w c d e : ℕ}
    (hc : c ≤ u) (hd : d ≤ v) (he : e ≤ w) :
    primeProduct p q r c d e * primeProduct p q r (u-c) (v-d) (w-e) =
      primeProduct p q r u v w := by
  unfold primeProduct
  calc
    _ = (p ^ c * p ^ (u-c)) * (q ^ d * q ^ (v-d)) * (r ^ e * r ^ (w-e)) := by ac_rfl
    _ = _ := by simp [← pow_add, Nat.add_sub_of_le hc, Nat.add_sub_of_le hd, Nat.add_sub_of_le he]

/-- Ratios of two distinct positive integers separated by at most 1 + 1/t
force both integers to be at least t. -/
private theorem ratio_lower {x y t : ℕ} (hne : x ≠ y)
    (hxy : t*x ≤ (t+1)*y) (hyx : t*y ≤ (t+1)*x) : t ≤ min x y := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hmul := Nat.mul_le_mul_left t h
    rw [Nat.mul_succ] at hmul
    rw [Nat.add_mul, Nat.one_mul] at hyx
    omega
  · have hmul := Nat.mul_le_mul_left t h
    rw [Nat.mul_succ] at hmul
    rw [Nat.add_mul, Nat.one_mul] at hxy
    omega

private theorem small_two_prime_product {p q a b s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p*q ≤ 2^6) (ha : 6*a < s) (hb : 6*b < s) : p^a*q^b < 2^s := by
  let m := max a b
  have es : 6*m < s := by dsimp [m]; omega
  calc
    p^a*q^b ≤ p^m*q^m := Nat.mul_le_mul
      (Nat.pow_le_pow_right hp (le_max_left ..))
      (Nat.pow_le_pow_right hq (le_max_right ..))
    _ = (p*q)^m := (mul_pow ..).symm
    _ ≤ (2^6)^m := Nat.pow_le_pow_left hpq _
    _ = 2^(6*m) := (pow_mul ..).symm
    _ < _ := Nat.pow_lt_pow_right (by decide) es

/-- Cancellation in two nearby prime products forces separation in one of
the first two exponent coordinates at shell s. The bound p*q ≤ 2^6 holds
for any two allowed division primes. -/
theorem nearby_products_separated {p q r u v w u' v' w' s : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpq : p*q ≤ 2^6)
    (hne : primeProduct p q r u v w ≠ primeProduct p q r u' v' w')
    (hxy : 2^s * primeProduct p q r u v w ≤
        (2^s+1) * primeProduct p q r u' v' w')
    (hyx : 2^s * primeProduct p q r u' v' w' ≤
        (2^s+1) * primeProduct p q r u v w) :
    6*u+s ≤ 6*u' ∨ 6*u'+s ≤ 6*u ∨ 6*v+s ≤ 6*v' ∨ 6*v'+s ≤ 6*v := by
  let c := min u u'
  let d := min v v'
  let e := min w w'
  let common := primeProduct p q r c d e
  let x := primeProduct p q r (u-c) (v-d) (w-e)
  let y := primeProduct p q r (u'-c) (v'-d) (w'-e)
  have ex : common * x = primeProduct p q r u v w :=
    remove_common_powers (min_le_left ..) (min_le_left ..) (min_le_left ..)
  have ey : common * y = primeProduct p q r u' v' w' :=
    remove_common_powers (min_le_right ..) (min_le_right ..) (min_le_right ..)
  have hcommon : 0 < common := by dsimp [common, primeProduct]; positivity
  have ne : x ≠ y := fun eq => hne (ex.symm.trans ((congrArg (common * ·) eq).trans ey))
  have lift (t z : ℕ) : common * (t * z) = t * (common * z) := by ac_rfl
  have xy : 2^s*x ≤ (2^s+1)*y := by
    apply le_of_mul_le_mul_left (a := common) _ hcommon
    simpa only [lift, ex, ey] using hxy
  have yx : 2^s*y ≤ (2^s+1)*x := by
    apply le_of_mul_le_mul_left (a := common) _ hcommon
    simpa only [lift, ex, ey] using hyx
  have lower := ratio_lower ne xy yx
  by_contra! bad
  have xu : 6 * (u-c) < s := by dsimp [c]; omega
  have xv : 6 * (v-d) < s := by dsimp [d]; omega
  have yu : 6 * (u'-c) < s := by dsimp [c]; omega
  have yv : 6 * (v'-d) < s := by dsimp [d]; omega
  rcases le_total w w' with hw | hw
  · have small : x < 2^s := by
      simpa [x, e, primeProduct, min_eq_left hw] using small_two_prime_product hp hq hpq xu xv
    exact small.not_ge (lower.trans (min_le_left ..))
  · have small : y < 2^s := by
      simpa [y, e, primeProduct, min_eq_right hw] using small_two_prime_product hp hq hpq yu yv
    exact small.not_ge (lower.trans (min_le_right ..))


/-- Distinct triples cannot represent the same denominator for the three
distinct primes of a parent. -/
theorem primeProduct_injective {p q r u v w u' v' w' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he : primeProduct p q r u v w = primeProduct p q r u' v' w') :
    u = u' ∧ v = v' ∧ w = w' := by
  have expansion (a b c : ℕ) :
      (primeProduct p q r a b c).factorization =
        Finsupp.single p a + Finsupp.single q b + Finsupp.single r c := by
    unfold primeProduct
    rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
      (pow_ne_zero _ hr.ne_zero), Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hq.ne_zero), hp.factorization_pow, hq.factorization_pow, hr.factorization_pow]
  have eq := congrArg Nat.factorization he
  rw [expansion, expansion] at eq
  have at_coord (j : ℕ) := congrArg (fun f : ℕ →₀ ℕ => f j) eq
  exact ⟨by simpa [hpq.symm, hpr.symm] using at_coord p,
    by simpa [hpq, hqr.symm] using at_coord q,
    by simpa [hpr, hqr] using at_coord r⟩

/-- For a fixed old cut and offset, two possible endpoints are at distances
d and d' from the old cut. They lie in the same interval of length l, and
their distances multiplied by their refinement denominators are equal. -/
theorem close_denominators {A B t : ℕ} {d d' l : ℝ} (hd : 0 < d) (hd' : 0 < d')
    (hwidth : |d - d'| ≤ l) (hs : (t : ℝ) * l ≤ d) (hs' : (t : ℝ) * l ≤ d')
    (hc : A * d = B * d') :
    t*A ≤ (t+1)*B ∧ t*B ≤ (t+1)*A := by
  have one_direction {x y : ℝ} {a b : ℕ} (hx : 0 < x) (hw : y - x ≤ l)
      (hsx : (t : ℝ) * l ≤ x) (he : a * x = b * y) : t*a ≤ (t+1)*b := by
    have hratio : (t : ℝ)*y ≤ ((t : ℝ)+1)*x := by
      nlinarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg t : (0 : ℝ) ≤ t), hsx]
    have hscaled := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    have hxratio : (t : ℝ)*a ≤ ((t : ℝ)+1)*b := by
      apply le_of_mul_le_mul_right (a := x) _ hx
      calc
        ((t : ℝ)*a)*x = (t : ℝ)*(a*x) := by ring
        _ = (t : ℝ)*(b*y) := by rw [he]
        _ ≤ _ := by nlinarith only [hscaled]
    exact_mod_cast hxratio
  obtain ⟨h1,h2⟩ := abs_sub_le_iff.mp hwidth
  exact ⟨one_direction hd h2 hs hc, one_direction hd' h1 hs' hc.symm⟩

/-- A near product in a later or earlier round has level below 4k₀. -/
theorem nearby_round_bound {k k₀ A A₀ t : ℕ} (h0 : 0 < k₀) (ht : 0 < t)
    (hmin : 2^k ≤ A) (hmax : A₀ ≤ 7^k₀) (hclose : t*A ≤ (t+1)*A₀) :
    k < 4*k₀ := by
  have tbound : t+1 ≤ t*2 := by omega
  have abound : A ≤ 2*A₀ := by
    apply le_of_mul_le_mul_left (a:=t) _ ht
    calc
      _ ≤ (t+1)*A₀ := hclose
      _ ≤ (t*2)*A₀ := Nat.mul_le_mul_right _ tbound
      _ = t*(2*A₀) := by ring
  have hc : 7 ^ k₀ < 8 ^ k₀ := Nat.pow_lt_pow_left (by decide) h0.ne'
  have powLt : 2^k < 2^(4*k₀) := by
    calc
      _ ≤ 2 * 7^k₀ := le_trans hmin (abound.trans (Nat.mul_le_mul_left _ hmax))
      _ < 2 * 8^k₀ := Nat.mul_lt_mul_of_pos_left hc (by decide)
      _ = 2^(3*k₀+1) := by rw [pow_succ, pow_mul]; norm_num; ac_rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact powLt.not_ge (Nat.pow_le_pow_right (by decide) h)

/-- All fixed-cut, fixed-offset contributions in a shell can be bounded using
the actual cut law at a possibly different prefix round for each exponent
pair. This allows the elementary packing estimate to be used before the
geometric shell and offset counts. -/
theorem shell_event_sum {P : Finset (ℕ × ℕ)} {s k₀ K : ℕ} (hs : 0 < s) (hk₀ : 0 < k₀)
    (hscale : s ≤ 12*k₀) (old : ℕ+) (hold : old ∈ AlgorithmC.primes)
    (round : ℕ × ℕ → ℕ) (hround : ∀ p ∈ P, k₀ ≤ round p ∧ round p ≤ K)
    (hbox : ∀ p ∈ P, p.1 ≤ 4*k₀ ∧ p.2 ≤ 4*k₀)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      6*p.1+s ≤ 6*q.1 ∨ 6*q.1+s ≤ 6*p.1 ∨ 6*p.2+s ≤ 6*q.2 ∨ 6*q.2+s ≤ 6*p.2) :
    (∑ p ∈ P, 16 * (MeasureTheory.volume.prod MeasureTheory.volume).real
      (AlgorithmC.Schedule.multiplicityEvent old K (round p) p.1 p.2)) ≤ 165888 / (s : ℝ)^2 := by
  apply exponent_shell_weight hs hk₀ hscale _ (exponent_pair_count P hs hbox hsep)
  intro p hp
  obtain ⟨lo, hi⟩ := hround p hp
  apply (AlgorithmC.Schedule.multiplicity_probability old hold hi p.1 p.2).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have : (k₀ : ℝ) ≤ round p := by exact_mod_cast lo
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2


abbrev Triple := ℕ × ℕ × ℕ

@[expose] def Triple.round (t : Triple) : ℕ := t.1 + t.2.1 + t.2.2

@[expose] def Triple.den (t : Triple) (p q r : ℕ) : ℕ :=
  primeProduct p q r t.1 t.2.1 t.2.2

theorem triple_power_bounds (t : Triple) {p q r : ℕ}
    (hp : 2 ≤ p ∧ p ≤ 7) (hq : 2 ≤ q ∧ q ≤ 7) (hr : 2 ≤ r ∧ r ≤ 7) :
    2^t.round ≤ t.den p q r ∧ t.den p q r ≤ 7^t.round := by
  unfold Triple.den Triple.round primeProduct
  simp only [pow_add]
  constructor <;> gcongr <;> omega

/-- Every finite collection of denominator triples in a shell interval has
small total cut probability. The minimum round is chosen inside the proof.
Different triples sharing the same first two exponents are ruled out by
factorization and the separation bound, even when their rounds differ. -/
theorem close_triple_event_sum (T : Finset Triple) (old : ℕ+) (hold : old ∈ AlgorithmC.primes)
    (K s p q r : ℕ) (hs : 0 < s)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (pmax : p ≤ 7) (qmax : q ≤ 7) (rmax : r ≤ 7)
    (hround : ∀ t ∈ T, 0 < t.round ∧ t.round ≤ K ∧ s ≤ 12*t.round)
    (hclose : ∀ x ∈ T, ∀ y ∈ T, 2^s * x.den p q r ≤ (2^s+1)*y.den p q r) :
    (∑ t ∈ T, 16 * (MeasureTheory.volume.prod MeasureTheory.volume).real
      (AlgorithmC.Schedule.multiplicityEvent old K t.round t.1 t.2.1)) ≤ 165888 / (s : ℝ)^2 := by
  classical
  by_cases hne : T.Nonempty
  · let rounds := T.image Triple.round
    have hn : rounds.Nonempty := hne.image _
    let k₀ := rounds.min' hn
    obtain ⟨t₀, ht₀, hr₀⟩ := Finset.mem_image.mp (rounds.min'_mem hn)
    change t₀.round = k₀ at hr₀
    have lo (t : Triple) (ht : t ∈ T) : k₀ ≤ t.round :=
      Finset.min'_le rounds t.round (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have parent_bounds := triple_power_bounds t₀ ⟨hp.two_le,pmax⟩ ⟨hq.two_le,qmax⟩ ⟨hr.two_le,rmax⟩
    have kpos : 0 < k₀ := hr₀ ▸ (hround t₀ ht₀).1
    have sBound : s ≤ 12*k₀ := hr₀ ▸ (hround t₀ ht₀).2.2
    have box (t : Triple) (ht : t ∈ T) : t.round < 4*k₀ := by
      apply nearby_round_bound (A₀ := t₀.den p q r) (t := 2^s) kpos (by positivity)
        (triple_power_bounds t ⟨hp.two_le,pmax⟩ ⟨hq.two_le,qmax⟩ ⟨hr.two_le,rmax⟩).1
        (hr₀ ▸ parent_bounds.2)
      exact hclose t ht t₀ ht₀
    let uv : Triple → ℕ × ℕ := fun t => (t.1, t.2.1)
    let P := T.image uv
    have separation (x : Triple) (hx : x ∈ T) (y : Triple) (hy : y ∈ T) (hxy : x ≠ y) :
        6*x.1+s ≤ 6*y.1 ∨ 6*y.1+s ≤ 6*x.1 ∨ 6*x.2.1+s ≤ 6*y.2.1 ∨ 6*y.2.1+s ≤ 6*x.2.1 := by
      apply nearby_products_separated hp.pos hq.pos hr.pos
        (le_trans (Nat.mul_le_mul pmax qmax) (by decide : 7*7 ≤ 2^6)) _ (hclose x hx y hy) (hclose y hy x hx)
      intro eq
      obtain ⟨a,b,c⟩ := primeProduct_injective hp hq hr hpq hpr hqr eq
      exact hxy (Prod.ext a (Prod.ext b c))
    have inj : Set.InjOn uv ↑T := by
      intro x hx y hy e
      change (x.1, x.2.1) = (y.1, y.2.1) at e
      obtain ⟨hu,hv⟩ := Prod.mk.inj e
      by_contra ne
      have := separation x hx y hy ne
      omega
    have card : T.card ≤ (24*k₀/s+1)^2 := by
      rw [← Finset.card_image_of_injOn inj]
      apply exponent_pair_count P hs
      · intro t ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
        have := box x hx
        dsimp [Triple.round, uv] at *
        omega
      · intro u hu v hv hn
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
        exact separation x hx y hy (fun e => hn (congrArg uv e))
    apply exponent_shell_weight hs kpos sBound _ card
    intro t ht
    apply (AlgorithmC.Schedule.multiplicity_probability old hold (hround t ht).2.1 t.1 t.2.1).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : (k₀ : ℝ) ≤ t.round := by exact_mod_cast lo t ht
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    positivity

end CubeJohnNirenberg.Selection
