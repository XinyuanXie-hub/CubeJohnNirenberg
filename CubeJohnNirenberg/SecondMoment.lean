module

public import CubeJohnNirenberg.RoundAggregation
public import CubeJohnNirenberg.RoundGrid

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set
variable {n : ℕ}

/-- The retained-cube density second moment for the algorithm's actual
primary cycle and joint cut distribution. -/
theorem cut_second_moment {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    {k : ℕ} (hk : 3 ≤ k) (hroot : density (smaller Q E F ∪ G) Q < cutoff M/2) :
    cutExpectation M Q E F G k (fun _ f W => (density (listedSet (larger Q E F) f) W)^2) ≤
      12 * (1/(2^18*(1+M)))^2 * volume.real (smaller Q E F ∪ G) := by
  apply cut_second_moment_of_round _ hM parts hk hroot
  intro P b A p t B hb hp hne mode cut hc hc'
  dsimp only
  intro hstart
  exact ProductEstimate.round_energy P b A p t B hb hp hne mode hc hc' hstart

end CubeJohnNirenberg.AlgorithmC
