module

public import CubeJohnNirenberg.EndpointProbability
public import CubeJohnNirenberg.SplitLaw
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC.Endpoint
open Finset MeasureTheory Selection Schedule

noncomputable def nearCuts (ell : ℕ) (a : ℝ) (i : ℕ) : Finset ℝ := by
  classical
  exact (possibleCuts ell a).filter fun z =>
    OldCut i z ∧ intervalDistance a (mesh ell) z ≤ 2 * mesh ell

noncomputable def shellCuts (ell : ℕ) (a : ℝ) (i s : ℕ) : Finset ℝ := by
  classical
  let R := (2 : ℝ)^s * mesh ell
  exact (possibleCuts ell a).filter fun z =>
    OldCut i z ∧ R ≤ mesh i ∧ R ≤ intervalDistance a (mesh ell) z ∧
      intervalDistance a (mesh ell) z ≤ 2*R

private theorem birth_disjoint (levels : Finset ℕ) (cuts : ℕ → Finset ℝ)
    (hbirth : ∀ i ∈ levels, ∀ z ∈ cuts i, OldCut i z) :
    (levels : Set ℕ).PairwiseDisjoint cuts := by
  intro i hi j hj hne
  exact Finset.disjoint_left.mpr fun z hz h'z => hne (oldCut_unique (hbirth i hi z hz) (hbirth j hj z h'z))

theorem nearCuts_total (ell : ℕ) (a : ℝ) (levels : Finset ℕ) (hlevels : ∀ i ∈ levels, i < ell) :
    ∑ i ∈ levels, (nearCuts ell a i).card ≤ 8 := by
  classical
  rw [← Finset.card_biUnion (birth_disjoint levels _ (fun i _ z hz => (Finset.mem_filter.mp hz).2.1))]
  apply near_count _ (i:=ell) (a:=a)
  · intro z hz
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    exact onGrid_mono (hlevels i hi) ((Finset.mem_filter.mp hz).2.1 : OldCut i z).1
  · intro z hz
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    exact near_interval (Finset.mem_filter.mp hz).2.2

theorem shellCuts_total (ell s : ℕ) (a : ℝ) (levels : Finset ℕ) :
    ∑ i ∈ levels, (shellCuts ell a i s).card ≤ 16 := by
  classical
  let cuts (i : ℕ) := shellCuts ell a i s
  let R := (2 : ℝ)^s * mesh ell
  change (∑ i ∈ levels, (cuts i).card) ≤ 16
  rw [← Finset.card_biUnion (birth_disjoint levels cuts (fun i _ z hz => (Finset.mem_filter.mp hz).2.1))]
  let active := levels.filter fun i => (cuts i).Nonempty
  by_cases hact : active.Nonempty
  · obtain ⟨j,hR,grid⟩ := shell_common_grid active hact (R:=R) (by
      intro i hi
      obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hi).2
      exact (Finset.mem_filter.mp hz).2.2.1)
    refine shell_count _ (i:=j) (left:=a) (right:=a+mesh ell) (R:=R) ?_ hR ?_
    · intro z hz
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hz
      exact grid i (Finset.mem_filter.mpr ⟨hi,z,hm⟩) z (Finset.mem_filter.mp hm).2.1
    · intro z hz
      obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨_,_,hl,hh⟩ := (Finset.mem_filter.mp hm).2
      exact shell_interval (mul_pos (pow_pos (by norm_num : (0:ℝ)<2) s) (mesh_pos ell)) hl hh
  · have hempty : levels.biUnion cuts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp hz
      exact hact ⟨i, Finset.mem_filter.mpr ⟨hi,z,hm⟩⟩)
    rw [hempty]; decide

/-- Every distance beyond the near region belongs to a dyadic shell. -/
theorem choose_shell {l d : ℝ} (hl : 0 < l) (hd : 2*l < d) :
    ∃ s : ℕ, 0 < s ∧ (2:ℝ)^s*l ≤ d ∧ d ≤ 2*((2:ℝ)^s*l) := by
  let m := ⌊d/l⌋₊
  have ratio : (2:ℝ) ≤ d/l := (le_div_iff₀ hl).mpr hd.le
  have low : 2 ≤ m := Nat.le_floor ratio
  have hm : m ≠ 0 := by omega
  have hlog := (Nat.log2_eq_iff hm).mp (rfl : m.log2=m.log2)
  refine ⟨m.log2, ?_, ?_, ?_⟩
  · by_contra! h; have h0 : m.log2 = 0 := by omega
    rw [h0] at hlog
    norm_num at hlog
    omega
  · have hl1 : (2 : ℝ)^m.log2 ≤ m := by exact_mod_cast hlog.1
    exact (le_div_iff₀ hl).mp (hl1.trans (Nat.floor_le (by linarith)))
  · have hsucc : (m : ℝ)+1 ≤ 2 * (2:ℝ)^m.log2 := by
      rw [pow_succ] at hlog
      exact_mod_cast (show m+1 ≤ 2*2^m.log2 by omega)
    have upper : d/l ≤ 2*(2:ℝ)^m.log2 :=
      (Nat.lt_floor_add_one _).le.trans hsucc
    linarith only [(div_le_iff₀ hl).mp upper]

@[expose] def signedOffsets : Finset ℤ := (Finset.Icc (-48) 48).erase 0

theorem signedOffsets_card : signedOffsets.card = 96 := by decide

theorem offset_mem {c : ℤ} (hpos : 0 < |c|) (hlt : |c| < 49) : c ∈ signedOffsets := by
  simp only [signedOffsets, Finset.mem_erase, Finset.mem_Icc]
  obtain ⟨lo,hi⟩ := abs_lt.mp hlt
  exact ⟨abs_pos.mp hpos, by omega, by omega⟩


/-- Contribution with a prescribed cut, shell and signed offset. -/
noncomputable def offsetEvent (K ell i : ℕ) (a z : ℝ) (s : ℕ) (c : ℤ) : Set (ℝ × ℝ) :=
  let b := primes[i % 4]!
  let off := (c : ℝ) * mesh i / arity i
  ⋃ t ∈ offsetTriples K s (firstBase b) (secondBase b) (thirdBase b) a (mesh ell) z off,
    multiplicityEvent b K t.round t.1 t.2.1

/-- All represented non-near hits for a fixed origin level. -/
noncomputable def outerEvent (K ell i : ℕ) (a : ℝ) : Set (ℝ × ℝ) :=
  ⋃ j ∈ Finset.range (8*K), ⋃ z ∈ shellCuts ell a i (j+1),
    ⋃ c ∈ signedOffsets, offsetEvent K ell i a z (j+1) c

/-- The actual adaptive-grid event that a coordinate endpoint hits the
interior of the test cell. -/
noncomputable def hitEvent (K ell i : ℕ) (a : ℝ) : Set (ℝ × ℝ) :=
  {z | z ∈ Endpoint.cutSquare ∧ ∃ y ∈ Set.Ioo a (a+mesh ell),
    y ∈ groupedEndpoints i (cutSequence (primes[i%4]!) K (min z.1 z.2) (max z.1 z.2))}

theorem hit_subset_outer {K ell i : ℕ} {a : ℝ} (ha : OnGrid ell a) (hi : i < ell)
    (hn : ¬(nearCuts ell a i).Nonempty) : hitEvent K ell i a ⊆ outerEvent K ell i a := by
  classical
  intro cuts hc
  obtain ⟨square,y,hy,endpoint⟩ := hc
  let b := primes[i%4]!
  let seq := cutSequence b K (min cuts.1 cuts.2) (max cuts.1 cuts.2)
  have hs := cutSequence_mem b K (show min cuts.1 cuts.2 ≤ max cuts.1 cuts.2 from min_le_max)
  have hl : seq.length = K := by simp [seq,cutSequence]
  have hb : b ∈ primes := arity_mem _
  have introduced : Introduced i seq y := by
    rcases endpoint with hed|hnew
    · exact (no_grid_in_cell (onGrid_mono hi.le hed) ha hy.1 hy.2).elim
    · exact hnew
  obtain ⟨k,hk,z,hz,c,hcpos,hcmax,heq,grid,nearness⟩ := grouped_grid hs introduced
  change k ∈ Finset.Icc 1 seq.length at hk
  obtain ⟨kpos,hk⟩ := Finset.mem_Icc.mp hk
  have hkle : k ≤ K := hk.trans_eq hl
  have hcut := mem_possibleCuts hi hz ⟨hy.1.le,hy.2.le⟩ nearness
  have far : 2*mesh ell < intervalDistance a (mesh ell) z := by
    by_contra! h
    exact hn ⟨z,Finset.mem_filter.mpr ⟨hcut,hz,h⟩⟩
  obtain ⟨s,hspos,hsl,hsu⟩ := choose_shell (mesh_pos _) far
  have side : (2:ℝ)^s * mesh ell ≤ mesh i :=
    hsl.trans ((intervalDistance_le_abs (z:=z) ⟨hy.1.le,hy.2.le⟩).trans nearness)
  have scale := shell_scale side (leaf_before_hit ha grid hy.1 hy.2).le
  have hscut : z ∈ shellCuts ell a i s :=
    Finset.mem_filter.mpr ⟨hcut,hz,side,hsl,hsu⟩
  let steps := seq.take k
  let t := prefixTriple b steps
  have hin : ∀ q ∈ steps, q ∈ primes ∧ q ≠ b :=
    fun q h => schedule_other_primes hb hs (List.mem_of_mem_take h)
  obtain ⟨tr,td⟩ := prefixTriple_spec hb steps hin
  have roundEq : t.round = k := tr.trans (by simp only [steps,List.length_take,hl,min_eq_left hkle])
  have ypos : z + (c * mesh i / arity i) / t.den (firstBase b) (secondBase b) (thirdBase b) = y := by
    -- The old-cut offset formula has exactly this denominator after taking the prefix.
    change t.den (firstBase b) (secondBase b) (thirdBase b) = refinementDenom steps at td
    rw [td,div_div]; exact heq.symm
  have tmem : t ∈ offsetTriples K s (firstBase b) (secondBase b) (thirdBase b) a (mesh ell) z
      ((c:ℝ)*mesh i/arity i) := by
    apply mem_offsetTriples
    · rw [roundEq]; omega
    · rw [roundEq]; exact hkle
    · rw [roundEq]; omega
    · rw [ypos]; exact ⟨hy.1.le,hy.2.le⟩
  have event : cuts ∈ offsetEvent K ell i a z s c := by
    refine Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨tmem,?_⟩⟩
    rw [roundEq]
    exact ⟨square.1,square.2,rfl,rfl⟩
  have j_eq : s-1+1=s := by omega
  refine Set.mem_iUnion.mpr ⟨s-1,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
  rw [j_eq]
  exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hscut,
    Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨offset_mem hcpos hcmax,event⟩⟩⟩⟩

theorem bound_offsetEvent {K ell i : ℕ} {a z : ℝ} {s : ℕ} (hs : 0<s)
    (hz : z ∈ shellCuts ell a i s) {c : ℤ} (hc : c ∈ signedOffsets) :
    cutMass (offsetEvent K ell i a z s c) ≤ 165888 / (s : ℝ)^2 := by
  classical
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_erase.mp hc).1
  have bpos : 0 < (arity i : ℝ) := by have := arity_bounds i; exact_mod_cast (by omega : 0 < arity i)
  exact fixed_offset_probability K s hs _ (arity_mem i) a (mesh ell) z _ (mesh_pos _)
    (div_ne_zero (mul_ne_zero hc0 (mesh_pos i).ne') bpos.ne') (Finset.mem_filter.mp hz).2.2.2.1


theorem bound_outerEvent (K ell i : ℕ) (a : ℝ) :
    cutMass (outerEvent K ell i a) ≤
      ∑ j ∈ Finset.range (8*K), ((shellCuts ell a i (j+1)).card : ℝ) *
        (96 * (165888 / ((j:ℝ)+1)^2)) := by
  classical
  apply (cutMass_biUnion_le (Finset.range (8*K)) _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (cutMass_biUnion_le (shellCuts ell a i (j+1)) _).trans
  calc
    _ ≤ ∑ _z ∈ shellCuts ell a i (j+1), 96 * (165888 / ((j:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro z hz
      apply (cutMass_biUnion_le signedOffsets _).trans
      calc
        _ ≤ ∑ _c ∈ signedOffsets, 165888 / ((j:ℝ)+1)^2 := by
          apply Finset.sum_le_sum
          intro c hc
          simpa only [Nat.cast_succ] using
            (bound_offsetEvent (K:=K) (Nat.succ_pos j) hz hc)
        _ = _ := by simp [signedOffsets_card]
    _ = _ := by simp

theorem bound_hitEvent {K ell i : ℕ} {a : ℝ} (ha : OnGrid ell a) (hi : i < ell) :
    cutMass (hitEvent K ell i a) ≤ ((nearCuts ell a i).card : ℝ) +
      ∑ j ∈ Finset.range (8*K), ((shellCuts ell a i (j+1)).card : ℝ) *
        (96 * (165888 / ((j:ℝ)+1)^2)) := by
  classical
  by_cases near : (nearCuts ell a i).Nonempty
  · have card : (1:ℝ) ≤ (nearCuts ell a i).card := by exact_mod_cast Finset.card_pos.mpr near
    apply (cutMass_le_one _).trans
    exact card.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => by positivity))
  · rw [Finset.not_nonempty_iff_eq_empty.mp near,Finset.card_empty,Nat.cast_zero,zero_add]
    exact (cutMass_mono (hit_subset_outer ha hi near)).trans (bound_outerEvent ..)

theorem reciprocal_square_range (n : ℕ) :
    (∑ j ∈ Finset.range n, 1 / ((j:ℝ)+1)^2) ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Finset.sum_range_succ']
    have h := reciprocal_square_tail n
    have hp : 0 ≤ 1/((n:ℝ)+1) := by positivity
    have e (j : ℕ) : ((j+1:ℕ):ℝ)+1 = j+2 := by push_cast; ring
    simp_rw [e]
    norm_num
    simp only [one_div] at h hp
    linarith

/-- Expected number of earlier cyclic levels whose grouped endpoints enter
the test interval, using the continuous representation of the cut law. -/
theorem continuous_overlap (K ell : ℕ) {a : ℝ} (ha : OnGrid ell a) :
    (∑ i ∈ Finset.range (min K ell), cutMass (hitEvent K ell i a)) < 2^29 := by
  classical
  let levels := Finset.range (min K ell)
  let shells := Finset.range (8*K)
  have old (i : ℕ) (hi : i ∈ levels) : i < ell := (Finset.mem_range.mp hi).trans_le (min_le_right ..)
  have near : (∑ i ∈ levels, ((nearCuts ell a i).card : ℝ)) ≤ 8 := by
    exact_mod_cast nearCuts_total ell a levels old
  have far (j : ℕ) : (∑ i ∈ levels, ((shellCuts ell a i (j+1)).card : ℝ)) ≤ 16 := by
    exact_mod_cast shellCuts_total ell (j+1) a levels
  let cost (j : ℕ) : ℝ := 96 * (165888 / ((j:ℝ)+1)^2)
  have cf (j : ℕ) : 0 ≤ cost j := by dsimp [cost]; positivity
  calc
    _ ≤ ∑ i ∈ levels, (((nearCuts ell a i).card : ℝ) +
        ∑ j ∈ shells, ((shellCuts ell a i (j+1)).card : ℝ) * cost j) :=
          Finset.sum_le_sum fun i hi => bound_hitEvent ha (old i hi)
    _ = (∑ i ∈ levels, ((nearCuts ell a i).card : ℝ)) +
        ∑ j ∈ shells, (∑ i ∈ levels, ((shellCuts ell a i (j+1)).card : ℝ)) * cost j := by
      rw [Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ 8 + ∑ j ∈ shells, 16*cost j := add_le_add near
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (far j) (cf j))
    _ = 8 + (16*96*165888) * ∑ j ∈ shells, 1 / ((j:ℝ)+1)^2 := by
      rw [Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun j _ => by dsimp only [cost]; ring
    _ ≤ 8 + (16*96*165888)*2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (reciprocal_square_range _) (by norm_num))
    _ < (2:ℝ)^29 := by norm_num

/-- For the discrete split at stage K, an endpoint of origin level i appears
in the interior of the level-ell test interval with left endpoint a. -/
@[expose] def splitHits (K ell i : ℕ) (a : ℝ) (t : ℕ × ℕ) : Prop :=
  ∃ y ∈ Set.Ioo a (a+mesh ell), y ∈ groupedEndpoints i (splitSequence (primes[i%4]!) K t)

noncomputable instance (K ell i : ℕ) (a : ℝ) (t : ℕ × ℕ) : Decidable (splitHits K ell i a t) :=
  Classical.propDecidable _

theorem split_hit_weight (K ell i : ℕ) (a : ℝ) :
    ∑ t ∈ splitIndices K, (if splitHits K ell i a t then splitWeight K t else 0) =
      cutMass (hitEvent K ell i a) := by
  classical
  rw [← Finset.sum_filter, sum_splitWeight_event]
  unfold cutMass
  apply congrArg (fun S : Set (ℝ × ℝ) => 16 * (volume.prod volume).real S)
  ext z
  have table (hz : z ∈ Endpoint.cutSquare) :
      splitSequence (primes[i%4]!) K (rankPair K z) =
      cutSequence (primes[i%4]!) K (min z.1 z.2) (max z.1 z.2) :=
    splitSequence_eq_cutSequence _ ⟨hz,rfl⟩
  constructor
  · rintro ⟨hz,ht⟩
    have h := (Finset.mem_filter.mp ht).2
    change ∃ y ∈ _, y ∈ groupedEndpoints i (splitSequence _ _ _) at h
    rw [table hz] at h
    exact ⟨⟨hz,h⟩,hz⟩
  · rintro ⟨⟨hz,h⟩,_⟩
    rw [← table hz] at h
    exact ⟨hz, Finset.mem_filter.mpr ⟨rankPair_mem K z,h⟩⟩

/-- The uniform endpoint overlap for the finite family tested by Algorithm C,
with its actual split weights. Each cyclic level is counted only once. -/
theorem expected_endpoint_overlap (K ell : ℕ) {a : ℝ} (ha : OnGrid ell a) :
    ∑ t ∈ splitIndices K, splitWeight K t *
      (((Finset.range (min K ell)).filter (fun i => splitHits K ell i a t)).card : ℝ) < 2^29 := by
  classical
  let levels := Finset.range (min K ell)
  calc
    _ = ∑ t ∈ splitIndices K, ∑ i ∈ levels, if splitHits K ell i a t then splitWeight K t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : splitHits K ell i a t <;> simp [h]
    _ = ∑ i ∈ levels, cutMass (hitEvent K ell i a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => split_hit_weight K ell i a
    _ < _ := continuous_overlap K ell ha

end CubeJohnNirenberg.AlgorithmC.Endpoint
