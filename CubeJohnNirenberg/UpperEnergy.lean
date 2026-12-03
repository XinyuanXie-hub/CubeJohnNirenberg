module

public import CubeJohnNirenberg.StageOverlap
public import CubeJohnNirenberg.PerParentEnergy

public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Schedule
variable {n : ℕ} {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}

/-- The grouped H-energy for the actual two-cut distribution in Algorithm C.
Both the projection on each selected group and the number of appearances
of each Haar component are controlled on the common finite cyclic grid. -/
theorem stage_grouped_energy (hn : 0 < n) (parts : MeasurablePartition Q E F G) (K : ℕ) :
    cutExpectation M Q E F G K (fun t f W =>
      (groupAverage (smaller Q E F ∪ G) M (larger Q E F) f (splitSequence f.arity K t) W
        - density (smaller Q E F ∪ G) f.parent)^2) ≤
      2^30 * volume.real (smaller Q E F ∪ G) := by
  have inside : smaller Q E F ∪ G ⊆ Q.carrier := by
    rw [← parts.cover]
    apply Set.union_subset_union _ Set.Subset.rfl
    unfold smaller
    split
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  apply stage_orthogonality_of_overlap hn K inside _
  · intro t ht i hi P hP
    exact primary_parent_energy ht hi hP
  · exact stage_endpoint_overlap K

end CubeJohnNirenberg.AlgorithmC
