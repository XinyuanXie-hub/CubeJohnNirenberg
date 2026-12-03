module

public import CubeJohnNirenberg.StoppingMass
public import CubeJohnNirenberg.Boundary

public section

namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set
variable {n : ℕ}

/-- Starting with almost disjoint parents, all kept and unfinished leaves
through a fixed depth form a single almost disjoint list. -/
theorem kept_remainder_aedisjoint (A : Set (Fin n → ℝ)) (h : ℝ) (schedule : List ℕ+)
    {parents : List (Cube n)}
    (hp : parents.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    (kept (stoppedFamilies A h schedule parents) ++ remainder A h schedule parents).Pairwise
      (fun C D => AEDisjoint volume C.carrier D.carrier) := by
  apply pairwise_aedisjoint_of_mass_bound
  intro C _
  simp only [List.map_append, List.sum_append]
  rw [conserve_mass A h _ (fun P b => children_mass P b C.carrier)]
  exact sum_inter_carrier_le C.carrier C.volume_carrier_ne_top hp

theorem kept_aedisjoint (A : Set (Fin n → ℝ)) (h : ℝ) (schedule : List ℕ+)
    {parents : List (Cube n)}
    (hp : parents.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    (kept (stoppedFamilies A h schedule parents)).Pairwise
      (fun C D => AEDisjoint volume C.carrier D.carrier) :=
  List.pairwise_append.mp (kept_remainder_aedisjoint A h schedule hp) |>.1

end CubeJohnNirenberg.AlgorithmC
