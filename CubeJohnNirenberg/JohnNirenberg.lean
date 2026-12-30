module

public import CubeJohnNirenberg.TailEstimates
public import CubeJohnNirenberg.TailPartition
public import CubeJohnNirenberg.TailIteration
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg

open MeasureTheory Set

/-- A split into two separated level sets forces strict mean oscillation.
Choose a point of at most average oscillation in each of the two sets. -/
private theorem two_set_gap {X : Type*} [MeasureSpace X]
    {W A B : Set X} {g osc : X → ℝ} {lo hi σ : ℝ}
    (hσ : 0 < σ) (hW : 0 < volume.real W) (hfin : volume W ≠ ⊤)
    (hAW : A ⊆ W) (hBW : B ⊆ W) (hdis : Disjoint A B) (hB : NullMeasurableSet B volume)
    (hmA : σ ≤ volume.real A / volume.real W) (hmB : σ ≤ volume.real B / volume.real W)
    (hint : IntegrableOn osc W) (hnn : ∀ x, 0 ≤ osc x)
    (hgA : ∀ x ∈ A, hi < g x) (hgB : ∀ x ∈ B, g x ≤ lo)
    (hdiff : ∀ x y, g x - g y ≤ osc x + osc y) :
    σ * (hi - lo) < ⨍ x in W, osc x := by
  have Afin := measure_ne_top_of_subset hAW hfin
  have Bfin := measure_ne_top_of_subset hBW hfin
  have Am := (le_div_iff₀ hW).mp hmA
  have Bm := (le_div_iff₀ hW).mp hmB
  have Apos := lt_of_lt_of_le (mul_pos hσ hW) Am
  have Bpos := lt_of_lt_of_le (mul_pos hσ hW) Bm
  obtain ⟨x, hx, hxavg⟩ := exists_le_setAverage
    ((measureReal_ne_zero_iff Afin).mp Apos.ne') Afin (hint.mono_set hAW)
  obtain ⟨y, hy, hyavg⟩ := exists_le_setAverage
    ((measureReal_ne_zero_iff Bfin).mp Bpos.ne') Bfin (hint.mono_set hBW)
  have gap : hi - lo < (⨍ z in A, osc z) + (⨍ z in B, osc z) := by
    linarith [hgA x hx, hgB y hy, hdiff x y]
  have posA : 0 ≤ ⨍ z in A, osc z := (hnn x).trans hxavg
  have posB : 0 ≤ ⨍ z in B, osc z := (hnn y).trans hyavg
  have splitBound :
      volume.real A * (⨍ z in A, osc z) + volume.real B * (⨍ z in B, osc z) ≤
      volume.real W * (⨍ z in W, osc z) := by
    simp only [← smul_eq_mul, measure_smul_setAverage _ Afin,
      measure_smul_setAverage _ Bfin, measure_smul_setAverage _ hfin]
    rw [← setIntegral_union₀ hdis.aedisjoint hB (hint.mono_set hAW) (hint.mono_set hBW)]
    exact setIntegral_mono_set hint (Filter.Eventually.of_forall hnn)
      (Filter.Eventually.of_forall (Set.union_subset hAW hBW))
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left gap hσ)
  apply (le_of_mul_le_mul_left (a := volume.real W) · hW)
  calc
    volume.real W * (σ * ((⨍ z in A, osc z) + (⨍ z in B, osc z))) =
      (σ * volume.real W) * (⨍ z in A, osc z) + (σ * volume.real W) * (⨍ z in B, osc z) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right Am posA) (mul_le_mul_of_nonneg_right Bm posB)
    _ ≤ _ := splitBound

/-- Two separated tails, each of density σ on W, force σ(hi−lo)<N. -/
private theorem gap_lt_bmo_of_balanced {n : ℕ} {Q W : Cube n}
    {f : (Fin n → ℝ) → ℝ} {N hi lo σ : ℝ} (hf : HasBMOSeminorm f Q N)
    (hW : W.carrier ⊆ Q.carrier) (hσ : 0 < σ) (hlh : lo ≤ hi)
    (hbalance : σ ≤ min
      (density {x | hi < |f x - (⨍ y in Q.carrier, f y)|} W)
      (density {x | |f x - (⨍ y in Q.carrier, f y)| ≤ lo} W)) :
    σ * (hi - lo) < N := by
  let qmean := ⨍ y in Q.carrier, f y
  let wmean := ⨍ y in W.carrier, f y
  let g := fun x ↦ |f x - qmean|
  let osc := fun x ↦ |f x - wmean|
  let A := {x | hi < g x} ∩ W.carrier
  let B := {x | g x ≤ lo} ∩ W.carrier
  have hInt : IntegrableOn f W.carrier := hf.1.mono_set hW
  have hg : AEMeasurable g (volume.restrict W.carrier) :=
    (hInt.sub (integrableOn_const W.volume_carrier_ne_top)).abs.aemeasurable
  have hB : NullMeasurableSet B volume :=
    (nullMeasurableSet_restrict W.measurableSet_carrier.nullMeasurableSet).mp
      (nullMeasurableSet_le hg aemeasurable_const)
  have disj : Disjoint A B := Set.disjoint_left.mpr fun x ha hb =>
    (not_lt_of_ge ((show g x ≤ lo from hb.1).trans hlh)) ha.1
  have hdiff (x y) : g x - g y ≤ osc x + osc y := by
    calc
      _ ≤ |(f x - qmean) - (f y - qmean)| := abs_sub_abs_le_abs_sub _ _
      _ = |f x - f y| := congrArg abs (by ring)
      _ ≤ |f x - wmean| + |wmean - f y| := abs_sub_le _ _ _
      _ = _ := by rw [abs_sub_comm wmean (f y)]
  obtain ⟨hAden, hBden⟩ := le_min_iff.mp hbalance
  have hgap := two_set_gap (g := g) (osc := osc) (A := A) (B := B)
    hσ W.volumeReal_carrier_pos W.volume_carrier_ne_top
    Set.inter_subset_right Set.inter_subset_right disj hB hAden hBden
    (integrableOn_abs_sub_cubeAverage hInt) (fun x ↦ abs_nonneg _)
    (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1) hdiff
  exact hgap.trans_le (hf.2.1 ⟨W, hW, rfl⟩)

/-- Apply cube selection at the optimal gap ratio and iterate the resulting
level-set decay. Integrability is needed only on the original cube. -/
theorem john_nirenberg_of_selection {n : ℕ} (Q : Cube n)
    (hsel : ∀ M : ℝ, 0 < M → SelectionOnCube Q M) (f : (Fin n → ℝ) → ℝ)
    {N t : ℝ} (hf : HasBMOSeminorm f Q N) (hN : 0 < N) (ht : 0 < t) :
    density {x | t < |f x - (⨍ y in Q.carrier, f y)|} Q ≤
      2 * Real.exp (-t / (2 ^ 759 * 43 * Real.exp 1 * N)) := by
  apply tail_iteration_explicit (cubeMeanTail f Q) N hN
      ((cubeMeanTail_antitone f Q).antitoneOn _) (fun v _ ↦ cubeMeanTail_le_one f Q v)
      (cubeMeanTail_two_mul_le_half hf hN) _ t ht
  intro v _ hsmall
  let r : ℝ := Real.exp (1 / 43)
  have hr : 1 < r := by simp [r]
  let M := r - 1
  have hM : 0 < M := sub_pos.mpr hr
  have hrM : 1 + M = r := by dsimp [M]; ring
  let d := N * ((2 : ℝ) ^ 759 * Real.exp 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hlevels : v ≤ v + d := le_add_of_nonneg_right hd.le
  let g := fun x ↦ |f x - (⨍ y in Q.carrier, f y)|
  have hstart : density {x | v < g x} Q ≤ (1 + M) / ((1 + M) + 1) := by
    rw [hrM]
    apply hsmall.trans
    apply (le_div_iff₀ (by linarith : 0 < r + 1)).mpr
    linarith
  by_contra! hbad
  have hfail : density {x | v < g x} Q / (1 + M) < density {x | v + d < g x} Q := by
    rw [hrM]
    exact hbad
  obtain ⟨W, hW, hb⟩ := balancedLevelSets hM (hsel M hM) g
    (aemeasurable_abs_sub_cubeAverage hf.1) hlevels hstart hfail
  have hσ : 0 < 1 / ((2 : ℝ)^759 * (1 + M)^43) := by positivity
  have hgap := gap_lt_bmo_of_balanced hf hW hσ hlevels hb
  rw [add_sub_cancel_left] at hgap
  exact (lt_irrefl N) ((optimal_density_step N) ▸ hgap)

end CubeJohnNirenberg
