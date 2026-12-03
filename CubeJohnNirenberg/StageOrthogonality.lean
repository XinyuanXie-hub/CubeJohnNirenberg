module

public import CubeJohnNirenberg.AdaptiveEnergy
public import CubeJohnNirenberg.BoxEnergy
public import CubeJohnNirenberg.PrimaryBoxes
public import CubeJohnNirenberg.WeightedStage
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Finset Matrix AdaptiveGrid Grouping GridEnergy Schedule
open scoped Classical
variable {n : ℕ}

noncomputable def stageEndpoints (K : ℕ) (t : ℕ × ℕ) (i : ℕ) : Set ℝ :=
  Endpoint.groupedEndpoints i (splitSequence (primaryArity i) K t)

noncomputable def atomVolume (Q : Cube n) (D : ℕ) : ℝ := (Q.side / (Endpoint.denominator D : ℝ))^n

noncomputable def fineValues (H : Set (Fin n → ℝ)) (Q : Cube n) (D : ℕ) (a : Fin n → Point D) :=
  fineDensity Q D H a

noncomputable def stageDifference (Q : Cube n) (H : Set (Fin n → ℝ))
    (K : ℕ) (t : ℕ × ℕ) (i : ℕ) : (Fin n → Point (5*K)) → ℝ :=
  (productAverage (5*K) i (stageEndpoints K t i) - productAverage (5*K) i ∅) *ᵥ fineValues H Q (5*K)

theorem atomVolume_pos (Q : Cube n) (D : ℕ) : 0 < atomVolume Q D :=
  pow_pos (div_pos Q.side_pos (Nat.cast_pos.mpr (Endpoint.denominator_pos D))) n

/-- The squared norm of the finest-grid indicator averages is at most |H|. -/
theorem fineValues_norm_le (Q : Cube n) (D : ℕ) (H : Set (Fin n → ℝ)) (hH : H ⊆ Q.carrier) :
    atomVolume Q D * ((fineValues H Q D) ⬝ᵥ (fineValues H Q D)) ≤ volume.real H := by
  have eqf : fineValues H Q D = fineDensity Q D H := by funext a; rfl
  simpa only [eqf,atomVolume,Set.inter_eq_left.mpr hH] using fineDensity_energy_le Q D H

/-- Aggregate the local physical-rectangle bounds over distinct original
parents at one level, and then over the original cyclic levels. -/
theorem stageIntegral_le_energy {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (K : ℕ) (t : ℕ × ℕ) (φ : Family n → Cube n → ℝ)
    (perParent : ∀ i < K, ∀ P ∈ primaryParents (smaller Q E F ∪ G) (cutoff M/2) Q i,
      let f := primaryFamily (smaller Q E F ∪ G) (cutoff M/2) i P
      let s := splitSequence f.arity K t
      ((kept (refined M (larger Q E F) f s)).map (fun W ↦ volume.real W.carrier * φ f W)).sum ≤
        atomVolume Q (5*K) * ∑ x ∈ boxPoints Q (5*K) (axis P),
          (stageDifference Q (smaller Q E F ∪ G) K t i x)^2) :
    stageIntegral M Q E F G K (fun f ↦ splitSequence f.arity K t) φ ≤
      atomVolume Q (5*K) * ∑ i ∈ Finset.range K,
        (stageDifference Q (smaller Q E F ∪ G) K t i) ⬝ᵥ (stageDifference Q (smaller Q E F ∪ G) K t i) := by
  classical
  let H := smaller Q E F ∪ G
  let v := atomVolume Q (5*K)
  let l (i : ℕ) := primaryParents H (cutoff M/2) Q i
  let family (i : ℕ) := primaryFamily H (cutoff M/2) i
  let cost (f : Family n) := ((kept (refined M (larger Q E F) f (splitSequence f.arity K t))).map
          fun W ↦ volume.real W.carrier * φ f W).sum
  let g (i : ℕ) := stageDifference Q H K t i
  have one (i : ℕ) (hi : i < K) :
      ((l i).map fun P ↦ cost (family i P)).sum ≤ v * (g i ⬝ᵥ g i) := by
    let boxes (P : Cube n) := boxPoints Q (5*K) (axis P)
    calc _ ≤ ((l i).map fun P ↦ v * ∑ x ∈ boxes P, (g i x)^2).sum :=
             List.sum_le_sum (perParent i hi)
         _ = v * ∑ P ∈ (l i).toFinset, ∑ x ∈ boxes P, (g i x)^2 := by
             rw [List.sum_map_mul_left, List.sum_toFinset _ (primaryParents_nodup H (cutoff M/2) Q i)]
         _ ≤ _ := by
             apply mul_le_mul_of_nonneg_left _ (atomVolume_pos Q (5*K)).le
             rw [← Finset.sum_biUnion (primary_box_disjoint Q i (5*K) (by omega))]
             exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
               (fun x _ _ ↦ sq_nonneg (g i x))).trans_eq (by simp [dotProduct,pow_two])
  unfold stageIntegral
  rw [primary_by_level, sum_mapped_flatMap]
  change ((List.range K).map (fun i ↦ (((l i).map (family i)).map cost).sum)).sum ≤ _
  simp only [List.map_map, Function.comp_def]
  calc _ ≤ ((List.range K).map (fun i ↦ v * (g i ⬝ᵥ g i))).sum :=
             List.sum_le_sum fun i hi ↦ one i (List.mem_range.mp hi)
       _ = _ := by
             rw [List.sum_map_mul_left, ← List.sum_toFinset _ List.nodup_range]
             have hr : (List.range K).toFinset = Finset.range K := by ext j; simp
             rw [hr]

/-- Combine the physical estimates for individual parents with the expected
endpoint count to obtain the grouped energy in the finite upper bound. -/
theorem stage_orthogonality_of_overlap {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (hn : 0 < n) (K : ℕ) (hH : smaller Q E F ∪ G ⊆ Q.carrier)
    (φ : (ℕ × ℕ) → Family n → Cube n → ℝ)
    (perParent : ∀ t ∈ splitIndices K, ∀ i < K,
      ∀ P ∈ primaryParents (smaller Q E F ∪ G) (cutoff M/2) Q i,
      let f := primaryFamily (smaller Q E F ∪ G) (cutoff M/2) i P
      let s := splitSequence f.arity K t
      ((kept (refined M (larger Q E F) f s)).map (fun W ↦ volume.real W.carrier * φ t f W)).sum ≤
        atomVolume Q (5*K) * ∑ x ∈ boxPoints Q (5*K) (axis P),
          (stageDifference Q (smaller Q E F ∪ G) K t i x)^2)
    (overlap : ∀ (l : Fin (5*K)) (x : Point (5*K)),
      ∑ t ∈ splitIndices K, splitWeight K t * ∑ i ∈ Finset.range K,
        (if i < l ∧ hits (stageEndpoints K t i) l (address (5*K) l x) then (1:ℝ) else 0) ≤ 2^29) :
    cutExpectation M Q E F G K φ ≤ (2^30:ℝ) * volume.real (smaller Q E F ∪ G) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let H := smaller Q E F ∪ G
  let D := 5*K
  let v := atomVolume Q D
  let x := fineValues H Q D
  let g := stageDifference Q H K
  have hv : 0 < v := atomVolume_pos Q D
  have hnorm := fineValues_norm_le Q D H hH
  have adaptive :
      ∑ t ∈ splitIndices K, splitWeight K t * ∑ i ∈ Finset.range K, g t i ⬝ᵥ g t i ≤
      ((2:ℝ)^29 + 1) * (x ⬝ᵥ x) := by
    apply adaptive_energy_of_overlap D (splitIndices K) (Finset.range K) (splitWeight K)
      (stageEndpoints K) x _ (fun t _ ↦ splitWeight_nonneg K t) (sum_splitWeight K) (by positivity) overlap
    intro i hi
    have := Finset.mem_range.mp hi
    dsimp [D]; omega
  change (∑ t ∈ splitIndices K, splitWeight K t * stageIntegral _ _ _ _ _ K _ (φ t)) ≤ _
  calc
    _ ≤ ∑ t ∈ splitIndices K, splitWeight K t * (v * ∑ i ∈ Finset.range K, g t i ⬝ᵥ g t i) :=
      Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
        (stageIntegral_le_energy K t (φ t) (perParent t ht)) (splitWeight_nonneg K t)
    _ = v * (∑ t ∈ splitIndices K, splitWeight K t * ∑ i ∈ Finset.range K, g t i ⬝ᵥ g t i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ ≤ v * (((2:ℝ)^29 + 1) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left adaptive hv.le
    _ = ((2:ℝ)^29 + 1) * (v * (x ⬝ᵥ x)) := by ring
    _ ≤ ((2:ℝ)^29 + 1) * volume.real H := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) measureReal_nonneg

end CubeJohnNirenberg.AlgorithmC
