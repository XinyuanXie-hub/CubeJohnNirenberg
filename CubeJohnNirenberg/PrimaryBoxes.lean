module

public import CubeJohnNirenberg.FineBoxes
public import CubeJohnNirenberg.PrimaryLevels
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Finset Grouping Endpoint AdaptiveGrid
open scoped Classical
variable {n : ℕ}

private theorem primaryParent_mem_fullGrid {H : Set (Fin n → ℝ)} {h : ℝ} {Q P : Cube n} {i : ℕ}
    (hp : P ∈ primaryParents H h Q i) : P ∈ fullGrid Q (cycleSchedule i) :=
  (mem_fullGrid_iff _).mpr (primaryParent_address hp)

theorem primaryParent_endpoints {H : Set (Fin n → ℝ)} {h : ℝ} {Q P : Cube n} {i : ℕ}
    (hp : P ∈ primaryParents H h Q i) : GridEndpoints Q i (axis P) :=
  cyclic_endpoints le_rfl (primaryParent_mem_fullGrid hp)

theorem primaryParent_boxAxis {H : Set (Fin n → ℝ)} {h : ℝ} {Q P : Cube n} {i D : ℕ}
    (hp : P ∈ primaryParents H h Q i) (hi : i ≤ D) (j : Fin n) :
    boxAxis Q D (axis P) j ∈ level D i :=
  cyclic_boxAxis_mem_level hi (primaryParent_mem_fullGrid hp) j

theorem primary_box_disjoint {H : Set (Fin n → ℝ)} {h : ℝ} (Q : Cube n) (i D : ℕ) (hi : i ≤ D) :
    ((primaryParents H h Q i).toFinset : Set (Cube n)).PairwiseDisjoint
      (fun P ↦ boxPoints Q D (axis P)) := by
  classical
  intro P hp R hr ne
  have hp' := List.mem_toFinset.mp hp
  have hr' := List.mem_toFinset.mp hr
  have pair := primaryParents_pairwise H h Q i
  let : Std.Symm (fun C D : Cube n ↦ AEDisjoint volume C.carrier D.carrier) := ⟨fun _ _ h ↦ h.symm⟩
  have hdis : AEDisjoint volume P.carrier R.carrier := pair.set_pairwise hp' hr' ne
  exact disjoint_boxPoints (cyclic_endpoints hi (primaryParent_mem_fullGrid hp'))
    (cyclic_endpoints hi (primaryParent_mem_fullGrid hr')) hdis

end CubeJohnNirenberg.AlgorithmC
