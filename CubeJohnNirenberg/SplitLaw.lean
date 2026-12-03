module

public import CubeJohnNirenberg.SchedulePacking
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC.Schedule
open MeasureTheory Set Finset

/-- The two sorted cut ranks, inclusive of the two exterior gaps. -/
def splitIndices (K : ℕ) : Finset (ℕ × ℕ) :=
  ((range (K+1)) ×ˢ (range (K+1))).filter fun t => t.1 ≤ t.2

theorem mem_splitIndices {K : ℕ} {t : ℕ × ℕ} :
    t ∈ splitIndices K ↔ t.1 ≤ t.2 ∧ t.2 ≤ K := by
  simp [splitIndices]; omega

/-- The schedule for a pair of sorted gap indices, in original round order. -/
def splitSequence (b : ℕ+) (K : ℕ) (t : ℕ × ℕ) : List ℕ+ :=
  ((labels K).map (labels K).mergeSort.idxOf).map fun r =>
    (primes.erase b)[if r < t.1 then 0 else if r < t.2 then 1 else 2]!

theorem splitSequence_mem (b : ℕ+) {K : ℕ} {t : ℕ × ℕ} (ht : t ∈ splitIndices K) :
    splitSequence b K t ∈ refinementSequences b K := by
  obtain ⟨h₁,h₂⟩ := mem_splitIndices.mp ht
  unfold refinementSequences splitSequence
  rw [raw_labels_eq]
  apply List.mem_flatMap.mpr
  refine ⟨t.1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨t.2, ?_, rfl⟩⟩
  exact List.mem_range'.mpr ⟨t.2-t.1, by omega, by simp; omega⟩

def cutSquare : Set (ℝ × ℝ) := Ioo (3/4 : ℝ) 1 ×ˢ Ioo (3/4 : ℝ) 1

noncomputable def rankPair (K : ℕ) (z : ℝ × ℝ) : ℕ × ℕ :=
  (cutRank (labels K).mergeSort (min z.1 z.2), cutRank (labels K).mergeSort (max z.1 z.2))

theorem rankPair_mem (K : ℕ) (z : ℝ × ℝ) : rankPair K z ∈ splitIndices K := by
  apply mem_splitIndices.mpr
  refine ⟨cutRank_mono _ min_le_max, ?_⟩
  exact (List.countP_le_length.trans (show (labels K).mergeSort.length ≤ K by simp))

/-- Fiber of the two sorted gap indices inside the sampling square. -/
def rankCell (K : ℕ) (t : ℕ × ℕ) : Set (ℝ × ℝ) :=
  cutSquare ∩ {z | rankPair K z = t}

theorem measurable_rankPair (K : ℕ) : Measurable (rankPair K) := by
  have h := (cutRank_mono (labels K).mergeSort).measurable
  exact (h.comp (measurable_fst.min measurable_snd)).prodMk
     (h.comp (measurable_fst.max measurable_snd))

theorem measurable_rankCell (K : ℕ) (t : ℕ × ℕ) : MeasurableSet (rankCell K t) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).inter
    ((measurable_rankPair K) (measurableSet_singleton t))

theorem splitSequence_eq_cutSequence {K : ℕ} (b : ℕ+) {t : ℕ × ℕ} {z : ℝ × ℝ}
    (hz : z ∈ rankCell K t) :
    splitSequence b K t = cutSequence b K (min z.1 z.2) (max z.1 z.2) := by
  have h := hz.2
  change rankPair K z = t at h
  subst t
  simp only [splitSequence, cutSequence, List.map_map]
  apply List.map_congr_left
  intro q hq
  have hm : q ∈ (labels K).mergeSort := List.mem_mergeSort.mpr hq
  have ordered := List.pairwise_mergeSort' (· ≤ ·) (labels K)
  simp only [Function.comp_apply, rankPair, index_before_cut _ _ ordered hm]

noncomputable def splitWeight (K : ℕ) (t : ℕ × ℕ) : ℝ :=
  16 * (volume.prod volume).real (rankCell K t)

theorem splitWeight_nonneg (K : ℕ) (t : ℕ × ℕ) : 0 ≤ splitWeight K t :=
  mul_nonneg (by norm_num) measureReal_nonneg

theorem measure_cutSquare_ne_top : (volume.prod volume) cutSquare ≠ ⊤ := by
  rw [cutSquare, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Any event expressed as a set of rank pairs has its exact probability
under the finite law used by Algorithm C. -/
theorem sum_splitWeight_event (K : ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ t ∈ T, splitWeight K t =
      16 * (volume.prod volume).real (cutSquare ∩ {z | rankPair K z ∈ T}) := by
  classical
  have eq : cutSquare ∩ {z | rankPair K z ∈ T} = ⋃ t ∈ T, rankCell K t := by
    ext z
    simp only [rankCell, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, ht⟩; exact ⟨_, ht, hz, rfl⟩
    · rintro ⟨t, ht, hz, rfl⟩; exact ⟨hz, ht⟩
  have finite (t : ℕ × ℕ) (_ : t ∈ T) : (volume.prod volume) (rankCell K t) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_cutSquare_ne_top (measure_mono Set.inter_subset_left)
  rw [eq, measureReal_biUnion_finset (h:=finite), Finset.mul_sum]
  · rfl
  · intro t _ u _ htu
    exact Set.disjoint_left.mpr (fun _ ht hu => htu (ht.2.symm.trans hu.2))
  · exact fun t _ => measurable_rankCell K t

theorem sum_splitWeight (K : ℕ) : ∑ t ∈ splitIndices K, splitWeight K t = 1 := by
  rw [sum_splitWeight_event]
  have : cutSquare ∩ {z | rankPair K z ∈ splitIndices K} = cutSquare :=
    Set.inter_eq_left.mpr (fun z _ => rankPair_mem K z)
  rw [this, cutSquare, measureReal_prod_prod, measureReal_def, Real.volume_Ioo]
  norm_num

/-- Every positive-weight schedule starts with three copies of the smallest
permitted prime whenever the stage has at least three rounds. -/
theorem splitSequence_first_three (b : ℕ+) {K : ℕ} (hK : 3 ≤ K) {t : ℕ × ℕ}
    (ht : 0 < splitWeight K t) :
    (splitSequence b K t).take 3 = List.replicate 3 (primes.erase b)[0]! := by
  have hn : (rankCell K t).Nonempty := by
    by_contra! hh
    simp [splitWeight, hh] at ht
  obtain ⟨z, hz⟩ := hn
  rw [splitSequence_eq_cutSequence b hz]
  exact first_three b hK (lt_min (show (3:ℝ)/4 < z.1 from hz.1.1.1)
    (show (3:ℝ)/4 < z.2 from hz.1.2.1))

end CubeJohnNirenberg.AlgorithmC.Schedule
