module

public import CubeJohnNirenberg.SecondMoment
public import CubeJohnNirenberg.UpperEnergy
public import CubeJohnNirenberg.JohnNirenberg

/-! The cube-selection theorem extracts its witness from Algorithm C.
The John–Nirenberg proof invokes cube selection on two separated level sets. -/

public section
namespace CubeJohnNirenberg
open MeasureTheory
variable {n : ℕ} {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}

/-- Finite termination in the draft's Theorem 5. At some finite budget K
its first return is a subcube W satisfying the required density tests.
Projecting this certificate onto W proves the draft's Theorem 2. -/
theorem algorithmC_terminates (hn : 0 < n) (hM : 0 < M)
    (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ (K : ℕ) (W : Cube n), AlgorithmC.run M Q E F G K = some W ∧
      W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) := by
  exact AlgorithmC.terminates_of_cut_moments hM parts hEF hG
    (fun _ hk hroot ↦ AlgorithmC.cut_second_moment hM parts hk hroot)
    (fun k _ _ ↦ AlgorithmC.stage_grouped_energy hn parts k)

/-- Theorem 2 of the research draft. Three-set inequality for cubes. -/
theorem theorem4 (hn : 0 < n) (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) := by
  obtain ⟨_, W, _, hsub, hdensity⟩ := algorithmC_terminates hn hM parts hEF hG
  exact ⟨W, hsub, hdensity⟩

/-- Theorem 1. John–Nirenberg on a cube, with prefactor 2. -/
theorem theorem1 (hn : 0 < n) (Q : Cube n) (f : (Fin n → ℝ) → ℝ) {N t : ℝ}
    (hf : HasBMOSeminorm f Q N) (hN : 0 < N) (ht : 0 < t) :
    density {x | t < |f x - (⨍ y in Q.carrier, f y)|} Q ≤
      2 * Real.exp (-t / (2 ^ 759 * 43 * Real.exp 1 * N)) := by
  exact theorem1_of_selection Q (fun _ hM _ _ _ ↦ theorem4 hn hM) f hf hN ht

end CubeJohnNirenberg
