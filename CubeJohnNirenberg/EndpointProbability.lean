module

public import CubeJohnNirenberg.PrimePacking
public import CubeJohnNirenberg.EndpointGeometry
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC.Endpoint

open MeasureTheory Selection Schedule

@[expose] def cutSquare : Set (ℝ × ℝ) := Set.Ioo (3/4 : ℝ) 1 ×ˢ Set.Ioo (3/4 : ℝ) 1

theorem cutSquare_finite : (volume.prod volume) cutSquare ≠ ⊤ := by
  rw [cutSquare, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Outer probability on the square, normalized to total mass one. -/
@[expose] noncomputable def cutMass (A : Set (ℝ × ℝ)) : ℝ :=
  16 * (volume.prod volume).real (A ∩ cutSquare)

theorem cutMass_mono : Monotone cutMass := by
  intro A B h
  unfold cutMass
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact measureReal_mono (Set.inter_subset_inter_left _ h)
    (ne_top_of_le_ne_top cutSquare_finite (measure_mono Set.inter_subset_right))

theorem cutMass_le_one (A : Set (ℝ × ℝ)) : cutMass A ≤ 1 := by
  have := cutMass_mono (Set.subset_univ A)
  calc
    cutMass A ≤ cutMass Set.univ := this
    _ = 1 := by norm_num [cutMass, cutSquare, measureReal_prod_prod, Measure.real_def, Real.volume_Ioo]

theorem cutMass_biUnion_le {ι : Type*} (T : Finset ι) (e : ι → Set (ℝ × ℝ)) :
    cutMass (⋃ t ∈ T, e t) ≤ ∑ t ∈ T, cutMass (e t) := by
  simpa only [cutMass, Set.iUnion_inter, Finset.mul_sum] using
    mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le
      (μ := volume.prod volume) T (fun t => e t ∩ cutSquare)) (by norm_num : (0:ℝ) ≤ 16)

theorem cutMass_multiplicity (old : ℕ+) (K k u v : ℕ) :
    cutMass (multiplicityEvent old K k u v) =
      16 * (volume.prod volume).real (multiplicityEvent old K k u v) := by
  have hsub : multiplicityEvent old K k u v ⊆ cutSquare := fun _ h => ⟨h.1,h.2.1⟩
  simp [cutMass, Set.inter_eq_left.mpr hsub]

/-- The three exponents of a concrete prefix. -/
@[expose] def prefixTriple (b : ℕ+) (steps : List ℕ+) : Triple :=
  let ps := primes.erase b
  (steps.count ps[0]!, steps.count ps[1]!, steps.count ps[2]!)

@[expose] def firstBase (b : ℕ+) := (primes.erase b)[0]!.val
@[expose] def secondBase (b : ℕ+) := (primes.erase b)[1]!.val
@[expose] def thirdBase (b : ℕ+) := (primes.erase b)[2]!.val

theorem bases_spec (b : ℕ+) (hb : b ∈ primes) :
    (firstBase b).Prime ∧ (secondBase b).Prime ∧ (thirdBase b).Prime ∧
      firstBase b ≠ secondBase b ∧ firstBase b ≠ thirdBase b ∧ secondBase b ≠ thirdBase b ∧
      firstBase b ≤ 7 ∧ secondBase b ≤ 7 ∧ thirdBase b ≤ 7 := by
  simp [primes] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> decide

private theorem three_counts (a b c : ℕ+) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (steps : List ℕ+) (hall : ∀ q ∈ steps, q = a ∨ q = b ∨ q = c) :
    steps.count a + steps.count b + steps.count c = steps.length ∧
    primeProduct a.val b.val c.val (steps.count a) (steps.count b) (steps.count c) =
      refinementDenom steps := by
  induction steps with
  | nil => simp [refinementDenom,primeProduct]
  | cons d ds ih =>
    obtain ⟨ih1,ih2⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    obtain e|e|e := hall d (List.mem_cons_self)
    all_goals subst d
    all_goals simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
      refinementDenom,primeProduct,pow_succ] at *
    all_goals constructor
    any_goals omega
    all_goals rw [← ih2]; ac_rfl

theorem prefixTriple_spec {b : ℕ+} (hb : b ∈ primes) (steps : List ℕ+)
    (hall : ∀ q ∈ steps, q ∈ primes ∧ q ≠ b) :
    (prefixTriple b steps).round = steps.length ∧
    (prefixTriple b steps).den (firstBase b) (secondBase b) (thirdBase b) = refinementDenom steps := by
  let ps := primes.erase b
  have hd : ps[0]! ≠ ps[1]! ∧ ps[0]! ≠ ps[2]! ∧ ps[1]! ≠ ps[2]! := by
    simp [primes] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> decide
  apply three_counts ps[0]! ps[1]! ps[2]! hd.1 hd.2.1 hd.2.2 steps
  intro q hq
  obtain ⟨hmem,hne⟩ := hall q hq
  simp [primes] at hb hmem
  rcases hb with rfl|rfl|rfl|rfl <;> rcases hmem with rfl|rfl|rfl|rfl <;> first | exact (hne rfl).elim | decide

/-- The possible finite triples for one old cut z and one fixed signed
offset, in one distance shell. Arity and mesh have already been absorbed
into the scalar c in the endpoint formula y = z+c/A. -/
noncomputable def offsetTriples (K s p q r : ℕ) (a l z c : ℝ) : Finset Triple := by
  classical
  exact ((Finset.range (K+1)) ×ˢ (Finset.range (K+1)) ×ˢ (Finset.range (K+1))).filter
    fun t => 0 < t.round ∧ t.round ≤ K ∧ s ≤ 12*t.round ∧
      z + c / t.den p q r ∈ Set.Icc a (a+l)

theorem mem_offsetTriples {K s p q r : ℕ} {a l z c : ℝ} {t : Triple}
    (hpos : 0 < t.round) (hround : t.round ≤ K) (hscale : s ≤ 12*t.round)
    (hpoint : z + c / t.den p q r ∈ Set.Icc a (a+l)) :
    t ∈ offsetTriples K s p q r a l z c := by
  apply Finset.mem_filter.mpr
  refine ⟨?_,hpos,hround,hscale,hpoint⟩
  simp only [Finset.mem_product, Finset.mem_range]
  dsimp [Triple.round] at hround
  omega

/-- Fixed-cut fixed-offset probability, with all candidate triples generated
from the actual geometric interval. -/
theorem fixed_offset_probability (K s : ℕ) (hs : 0 < s) (old : ℕ+) (hold : old ∈ primes)
    (a l z c : ℝ) (_hl : 0 < l) (hc : c ≠ 0) (hshell : (2:ℝ)^s * l ≤ intervalDistance a l z) :
    cutMass (⋃ t ∈ offsetTriples K s (firstBase old) (secondBase old) (thirdBase old) a l z c,
      multiplicityEvent old K t.round t.1 t.2.1) ≤ 165888 / (s : ℝ)^2 := by
  classical
  let p := firstBase old
  let q := secondBase old
  let r := thirdBase old
  let T := offsetTriples K s p q r a l z c
  obtain ⟨hp,hq,hr,hpq,hpr,hqr,pmax,qmax,rmax⟩ := bases_spec old hold
  have denpos (t : Triple) : 0 < t.den p q r := by
    have p0 : 0 < p := hp.pos
    have q0 : 0 < q := hq.pos
    have r0 : 0 < r := hr.pos
    dsimp [Triple.den, primeProduct]; positivity
  let point (t : Triple) := z + c / t.den p q r
  let dist (t : Triple) := |point t - z|
  have distEq (t : Triple) : dist t = |c| / (t.den p q r : ℝ) := by
    dsimp [dist,point]; rw [add_sub_cancel_left, abs_div, abs_of_nonneg (Nat.cast_nonneg (t.den p q r) : (0 : ℝ) ≤ t.den p q r)]
  have distPos (t : Triple) : 0 < dist t := by
    rw [distEq]; exact div_pos (abs_pos.mpr hc) (Nat.cast_pos.mpr (denpos t))
  have inCell (t : Triple) (ht : t ∈ T) : point t ∈ Set.Icc a (a+l) := (Finset.mem_filter.mp ht).2.2.2.2
  have gl (t : Triple) (ht : t ∈ T) : (2^s : ℕ) * l ≤ dist t := by
    push_cast
    exact hshell.trans (intervalDistance_le_abs (inCell t ht))
  have distDir (t : Triple) (ht : t ∈ T) (v : Triple) (hv : v ∈ T) : dist t - dist v ≤ l := by
    have h := abs_sub_abs_le_abs_sub (point t - z) (point v - z)
    have eq : point t - z - (point v - z) = point t - point v := by ring
    rw [eq] at h
    apply h.trans
    exact abs_sub_le_iff.mpr ⟨by linarith [(inCell t ht).2,(inCell v hv).1],
      by linarith [(inCell v hv).2,(inCell t ht).1]⟩
  have distDiff (t : Triple) (ht : t ∈ T) (v : Triple) (hv : v ∈ T) : |dist t - dist v| ≤ l :=
    abs_sub_le_iff.mpr ⟨distDir t ht v hv,distDir v hv t ht⟩
  have constant (t : Triple) : (t.den p q r : ℝ) * dist t = |c| := by
    rw [distEq]; field_simp [(denpos t).ne']
  have close (x : Triple) (hx : x ∈ T) (y : Triple) (hy : y ∈ T) :
      2^s*x.den p q r ≤ (2^s+1)*y.den p q r :=
    (close_denominators (distPos x) (distPos y) (distDiff x hx y hy) (gl x hx) (gl y hy)
      ((constant x).trans (constant y).symm)).1
  calc
    _ ≤ ∑ t ∈ T, cutMass (multiplicityEvent old K t.round t.1 t.2.1) :=
      cutMass_biUnion_le T _
    _ = _ := by simp_rw [cutMass_multiplicity]
    _ ≤ _ := close_triple_event_sum T old hold K s p q r hs hp hq hr hpq hpr hqr pmax qmax rmax
      (fun t ht => by obtain ⟨h1,h2,h3,_⟩ := (Finset.mem_filter.mp ht).2; exact ⟨h1,h2,h3⟩) close

end CubeJohnNirenberg.AlgorithmC.Endpoint
