module

public import CubeJohnNirenberg.RunCorrectness
import Mathlib.Tactic

/-! Finite estimates for the cube-selection proof. -/

public section

namespace CubeJohnNirenberg.Selection

open Finset MeasureTheory

/-- If the squared selected densities and the squared changes in the
parent densities satisfy their respective energy bounds, then their weighted
mixed term is small. The weights absorb both cell volume and split probability.
Completing a square uses only rational constants. -/
theorem mixed_density_sum {ι : Type*} (s : Finset ι) (w a d : ι → ℝ) {u H : ℝ}
    (hu : 0 < u) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∑ i ∈ s, w i * a i ^ 2 ≤ 12 * u ^ 2 * H)
    (hd : ∑ i ∈ s, w i * d i ^ 2 ≤ 2 ^ 30 * H) :
    ∑ i ∈ s, w i * a i * d i ≤ 114688 * u * H := by
  have pointwise (i : ι) (hi : i ∈ s) :
      (16384 * u) * (w i * a i * d i) ≤
        67108864 * (w i * a i ^ 2) + u ^ 2 * (w i * d i ^ 2) := by
    nlinarith only [mul_nonneg (hw i hi) (sq_nonneg (8192 * a i - u * d i))]
  apply le_of_mul_le_mul_left (a := 16384 * u) _ (by positivity)
  calc
    (16384 * u) * (∑ i ∈ s, w i * a i * d i)
      ≤ 67108864 * (∑ i ∈ s, w i * a i ^ 2) +
          u ^ 2 * (∑ i ∈ s, w i * d i ^ 2) := by
            simpa only [Finset.mul_sum, ← Finset.sum_add_distrib] using
              Finset.sum_le_sum pointwise
    _ ≤ 67108864 * (12 * u ^ 2 * H) + u ^ 2 * (2 ^ 30 * H) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left hd (sq_nonneg u))
    _ = (16384 * u) * (114688 * u * H) := by ring

/-- Combining the parent term, the adaptive-grid energy estimate and the
selected-density estimate gives the upper bound in the manuscript. Here
u is the forty-second root of the threshold λ. -/
theorem finite_upper_bound {ι : Type*} (s : Finset ι) (w a h p : ι → ℝ)
    {u M H e : ℝ} (hM : 0 < M) (hu : u = 1 / (2 ^ 18 * (1 + M)))
    (hH : 0 ≤ H) (hmass : H ≤ (1 + M) * e) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∑ i ∈ s, w i * a i * p i ≤ u ^ 42 * H)
    (ha : ∑ i ∈ s, w i * a i ^ 2 ≤ 12 * u ^ 2 * H)
    (hd : ∑ i ∈ s, w i * (h i - p i) ^ 2 ≤ 2 ^ 30 * H) :
    ∑ i ∈ s, w i * a i * h i ≤ e / 2 := by
  have upos : 0 < u := by rw [hu]; positivity
  have usmall : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    norm_num
    linarith
  have u42 : u ^ 42 ≤ u := pow_le_of_le_one upos.le usmall (by decide)
  have mix := mixed_density_sum s w a (fun i => h i - p i) upos hw ha hd
  have split : ∑ i ∈ s, w i * a i * h i =
      (∑ i ∈ s, w i * a i * p i) + ∑ i ∈ s, w i * a i * (h i - p i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by ring
  calc
    ∑ i ∈ s, w i * a i * h i ≤ u ^ 42 * H + 114688 * u * H :=
      split.trans_le (add_le_add hp mix)
    _ ≤ 131072 * u * H := by
      nlinarith only [mul_le_mul_of_nonneg_right u42 hH, mul_nonneg upos.le hH]
    _ ≤ 131072 * u * ((1 + M) * e) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = e / 2 := by rw [hu]; field_simp; ring

/-- The two error terms from the stopped cubes and from boundary strips leave
at least 5/8 of the smaller mass. -/
theorem finite_lower_bound {L e H M cutoff sigma err strip : ℝ}
    (he : 0 < e) (hM : 0 < M) (hcutoff : 0 < cutoff)
    (hsigma : sigma = cutoff / (8 * (1 + M)))
    (hH : 0 ≤ H) (hmass : H ≤ (1 + M) * e)
    (herr : err ≤ e / 16) (hstrip : strip * (1 + M) ≤ 1 / 16)
    (hl : e - err - (2 * sigma / cutoff + strip) * H ≤ L) :
    5 * e / 8 ≤ L := by
  have hden : 0 < 1 + M := by linarith
  have hcoef : 2 * sigma / cutoff = 1 / (4 * (1 + M)) := by
    rw [hsigma]
    field_simp
    ring
  have hstrip' : strip ≤ (1 / 16) / (1 + M) := (le_div_iff₀ hden).mpr hstrip
  have c : 2 * sigma / cutoff + strip ≤ (5 / 16) / (1 + M) := by
    rw [hcoef]
    have coeff : 1 / (4 * (1 + M)) = (1 / 4) / (1 + M) := by field_simp
    rw [coeff]
    calc
      _ ≤ (1 / 4) / (1 + M) + (1 / 16) / (1 + M) := add_le_add le_rfl hstrip'
      _ = _ := by ring
  have mloss : (2 * sigma / cutoff + strip) * H ≤ 5 * e / 16 := by
    calc
      _ ≤ (5 / 16) / (1 + M) * H := mul_le_mul_of_nonneg_right c hH
      _ ≤ (5 / 16) / (1 + M) * ((1 + M) * e) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = _ := by field_simp
  linarith


/-- A square of side s/6 contains at most one exponent pair when distinct
pairs are separated in the maximum-coordinate distance. Integer bin indices
avoid any issue at a half-open boundary. -/
theorem exponent_pair_count (P : Finset (ℕ × ℕ)) {s k : ℕ} (hs : 0 < s)
    (hbox : ∀ p ∈ P, p.1 ≤ 4 * k ∧ p.2 ≤ 4 * k)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      6 * p.1 + s ≤ 6 * q.1 ∨ 6 * q.1 + s ≤ 6 * p.1 ∨
      6 * p.2 + s ≤ 6 * q.2 ∨ 6 * q.2 + s ≤ 6 * p.2) :
    P.card ≤ (24 * k / s + 1) ^ 2 := by
  let bins := Finset.range (24 * k / s + 1)
  let bin : ℕ × ℕ → ℕ × ℕ := fun p => (6 * p.1 / s, 6 * p.2 / s)
  have close_bins {x y : ℕ} (h : 6 * x / s = 6 * y / s) : 6 * x < 6 * y + s := by
    have hx := Nat.mod_add_div (6 * x) s
    have hy := Nat.mod_add_div (6 * y) s
    have rx := Nat.mod_lt (6 * x) hs
    rw [h] at hx
    omega
  have hmap : Set.MapsTo bin ↑P ↑(bins ×ˢ bins) := by
    intro p hp
    obtain ⟨hx, hy⟩ := hbox p hp
    have co (a : ℕ) (ha : a ≤ 4 * k) : 6 * a / s ≤ 24 * k / s :=
      Nat.div_le_div_right (by omega)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (co _ hx)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (co _ hy))⟩
  have hinj : Set.InjOn bin ↑P := by
    intro p hp q hq hbin
    by_contra ne
    have bx : 6 * p.1 / s = 6 * q.1 / s := congrArg Prod.fst hbin
    have byy : 6 * p.2 / s = 6 * q.2 / s := congrArg Prod.snd hbin
    obtain h | h | h | h := hsep p hp q hq ne
    · exact (close_bins bx.symm).not_ge h
    · exact (close_bins bx).not_ge h
    · exact (close_bins byy.symm).not_ge h
    · exact (close_bins byy).not_ge h
  simpa [bins, pow_two] using Finset.card_le_card_of_injOn bin hmap hinj

/-- The weighted contribution for one fixed old cut and one offset in shell s.
The nearest possible refinement level is k. -/
theorem exponent_shell_weight {ι : Type*} {P : Finset ι} {s k : ℕ} (hs : 0 < s)
    (hk : 0 < k) (hscale : s ≤ 12 * k) (w : ι → ℝ)
    (hcnt : P.card ≤ (24 * k / s + 1) ^ 2)
    (hw : ∀ p ∈ P, w p ≤ 128 / (k : ℝ) ^ 2) :
    ∑ p ∈ P, w p ≤ 165888 / (s : ℝ) ^ 2 := by
  have hnat : (24 * k / s + 1) * s ≤ 36 * k := by
    have := Nat.div_mul_le_self (24 * k) s
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have sr : 0 < (s : ℝ) := by exact_mod_cast hs
  have kr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hreal : (↑(24 * k / s + 1) : ℝ) ≤ 36 * (k : ℝ) / s := by
    apply (le_div_iff₀ sr).mpr
    exact_mod_cast hnat
  have card : (P.card : ℝ) ≤ (36 * (k : ℝ) / s) ^ 2 := by
    calc
      _ ≤ (↑(24 * k / s + 1) : ℝ) ^ 2 := by exact_mod_cast hcnt
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hreal 2
  calc
    ∑ p ∈ P, w p ≤ ∑ _p ∈ P, 128 / (k : ℝ) ^ 2 := Finset.sum_le_sum hw
    _ = (P.card : ℝ) * (128 / (k : ℝ) ^ 2) := by simp
    _ ≤ (36 * (k : ℝ) / s) ^ 2 * (128 / (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ = 165888 / (s : ℝ) ^ 2 := by field_simp; ring


/-- The reciprocal-square shell tail is dominated termwise by a telescoping
difference of reciprocals. -/
theorem reciprocal_square_tail (m : ℕ) :
    (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 2) ^ 2) ≤ 1 - 1 / (m + 1 : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have step : 1 / ((m : ℝ) + 2) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
      field_simp
      nlinarith [show (0 : ℝ) ≤ m by positivity]
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have e : (m : ℝ) + 1 + 1 = m + 2 := by ring
    rw [e]
    linarith

/-- Summing all shells, including the near region of at most eight cuts,
fits within the uniform endpoint-overlap constant. -/
theorem endpoint_shell_total (m : ℕ) :
    8 + 16 * 96 * 165888 *
      (1 + ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 2) ^ 2) < 2 ^ 29 := by
  have := reciprocal_square_tail m
  have hp : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  linarith

/-- Parseval's formula for diagonal projections becomes a finite incidence
count. Each coefficient contributes its square once per surviving level;
this is then averaged over split choices. -/
theorem finite_diagonal_energy {S I B : Type*}
    (splits : Finset S) (levels : Finset I) (basisIndices : Finset B)
    (weight : S → ℝ) (coeff : B → ℝ) (energy : S → I → ℝ)
    (incidence : S → I → B → ℝ) {C H : ℝ}
    (hw : ∀ s ∈ splits, 0 ≤ weight s) (hC : 0 ≤ C)
    (hprojection : ∀ s ∈ splits, ∀ i ∈ levels, energy s i ≤
      ∑ b ∈ basisIndices, coeff b ^ 2 * incidence s i b)
    (hoverlap : ∀ b ∈ basisIndices,
      ∑ s ∈ splits, weight s * (∑ i ∈ levels, incidence s i b) ≤ C)
    (hparseval : ∑ b ∈ basisIndices, coeff b ^ 2 ≤ H) :
    ∑ s ∈ splits, weight s * (∑ i ∈ levels, energy s i) ≤ C * H := by
  calc
    _ ≤ ∑ s ∈ splits, weight s * (∑ i ∈ levels,
        ∑ b ∈ basisIndices, coeff b ^ 2 * incidence s i b) := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (hprojection s hs)) (hw s hs)
    _ = ∑ b ∈ basisIndices, coeff b ^ 2 *
        (∑ s ∈ splits, weight s * ∑ i ∈ levels, incidence s i b) := by
      conv_lhs => enter [2, s, 2]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      conv_lhs => enter [2, s]; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s hs => by ring
    _ ≤ ∑ b ∈ basisIndices, coeff b ^ 2 * C := by
      exact Finset.sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (hoverlap b hb) (sq_nonneg _)
    _ = C * (∑ b ∈ basisIndices, coeff b ^ 2) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ C * H := mul_le_mul_of_nonneg_left hparseval hC


open AlgorithmC

/-- The cutoff and guaranteed density used by the actual search satisfy the
normalization used in the lower estimate. -/
theorem density_scale (M : ℝ) (hM : 0 < M) :
    requiredDensity M = cutoff M / (8 * (1 + M)) := by
  have hp : 0 < 1 + M := by linarith
  unfold requiredDensity cutoff
  rw [mul_pow, show (43 : ℕ) = 42 + 1 by decide, pow_succ]
  field_simp
  ring

/-- On a subcube the densities of two complementary pieces of the ambient
cube sum to one. Null measurability of one of the pieces suffices. -/
theorem complementary_densities {n : ℕ} {Q W : Cube n} {H B : Set (Fin n → ℝ)}
    (hsub : W.carrier ⊆ Q.carrier) (hcover : H ∪ B = Q.carrier)
    (hd : Disjoint H B) (hm : NullMeasurableSet B volume) :
    density H W + density B W = 1 := by
  have cov : (H ∩ W.carrier) ∪ (B ∩ W.carrier) = W.carrier := by
    rw [← Set.union_inter_distrib_right, hcover, Set.inter_eq_right.mpr hsub]
  have disj : Disjoint (H ∩ W.carrier) (B ∩ W.carrier) :=
    hd.mono Set.inter_subset_left Set.inter_subset_left
  have union := measureReal_union₀ (hm.inter W.measurableSet_carrier.nullMeasurableSet)
    disj.aedisjoint (W.volume_ne_top_of_subset Set.inter_subset_right)
    (W.volume_ne_top_of_subset Set.inter_subset_right)
  rw [cov] at union
  unfold density
  rw [← add_div, ← union, div_self W.volumeReal_carrier_pos.ne']

/-- This is the local density inequality summed over the kept cubes in the
lower bound. It requires no measurability of the listed union D. -/
theorem intersection_density_bound {n : ℕ} (W : Cube n) (E D H B : Set (Fin n → ℝ))
    (hcomplement : density H W + density B W = 1) :
    density (E ∩ D) W ≤ density D W * density H W + density E W * density B W := by
  have he := density_mono W (Set.inter_subset_left : E ∩ D ⊆ E)
  have hd := density_mono W (Set.inter_subset_right : E ∩ D ⊆ D)
  calc
    _ = density (E ∩ D) W * (density H W + density B W) := by rw [hcomplement, mul_one]
    _ ≤ _ := by rw [mul_add]; exact add_le_add
                  (mul_le_mul_of_nonneg_right hd (density_nonneg _ _))
                  (mul_le_mul_of_nonneg_right he (density_nonneg _ _))

/-- Under failure the mixed E,F error on every actually tested, kept
refinement cube is smaller than the promised density. -/
theorem failed_refined_product {n k : ℕ} {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (miss : ¬StageHit M Q E F G k) {f g : Family n}
    (hf : f ∈ primary M Q E F G k) (hlisted : listedChildren (larger Q E F) f ≠ [])
    {schedule : List ℕ+} (hs : schedule ∈ refinementSequences f.arity k)
    (hg : g ∈ refined M (larger Q E F) f schedule) {W : Cube n} (hW : W ∈ g.kept) :
    density E W * density F W < requiredDensity M := by
  have hb : ¬Balanced M E F W := fun hw => miss (Or.inr ⟨f, hf, hlisted, schedule, hs, g, hg, W, hW, hw⟩)
  have hmin : min (density E W) (density F W) < requiredDensity M := lt_of_not_ge hb
  apply lt_of_le_of_lt _ hmin
  exact le_min
    (mul_le_of_le_one_right (density_nonneg _ _) (density_le_one _ _))
    (mul_le_of_le_one_left (density_nonneg _ _) (density_le_one _ _))

/-- A sufficient condition for a concrete stage to return a cube, expressed
in terms of its covering error and the two finite energy estimates. The
index set may simultaneously encode the split, parent and grouped rectangle. -/
theorem returns_of_finite_estimates {n k : ℕ} {M : ℝ} {Q : Cube n}
    {E F G : Set (Fin n → ℝ)} (hk : 0 < k) (hM : 0 < M)
    {ι : Type*} (s : Finset ι) (w a h p : ι → ℝ) {H e err strip : ℝ}
    (he : 0 < e) (hH : 0 ≤ H) (hmass : H ≤ (1 + M) * e)
    (hw : ∀ i ∈ s, 0 ≤ w i) (herr : err ≤ e / 16) (hstrip : strip * (1 + M) ≤ 1 / 16)
    (parent : ∑ i ∈ s, w i * a i * p i ≤ cutoff M * H)
    (selected : ∑ i ∈ s, w i * a i ^ 2 ≤ 12 * (1 / (2 ^ 18 * (1 + M))) ^ 2 * H)
    (oscillation : ∑ i ∈ s, w i * (h i - p i) ^ 2 ≤ 2 ^ 30 * H)
    (cover : ¬StageHit M Q E F G k →
      e - err - (2 * requiredDensity M / cutoff M + strip) * H ≤
        ∑ i ∈ s, w i * a i * h i) :
    ∃ W, run M Q E F G k = some W := by
  have hp : 0 < cutoff M := by unfold cutoff; positivity
  have parent' : ∑ i ∈ s, w i * a i * p i ≤ (1 / (2 ^ 18 * (1 + M))) ^ 42 * H := by
    simpa only [cutoff, div_pow, one_pow] using parent
  have upper := finite_upper_bound s w a h p hM rfl hH hmass hw parent' selected oscillation
  cases hr : run M Q E F G k with
  | some W => exact ⟨W, rfl⟩
  | none =>
    have miss := not_stageHit_of_run_eq_none hk (le_refl k) hr
    have lower := finite_lower_bound he hM hp (density_scale M hM) hH hmass herr hstrip (cover miss)
    linarith

end CubeJohnNirenberg.Selection
