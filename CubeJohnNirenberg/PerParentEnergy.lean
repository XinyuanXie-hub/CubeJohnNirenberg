module

public import CubeJohnNirenberg.BoxEnergy
public import CubeJohnNirenberg.GroupedCharges
public import CubeJohnNirenberg.GroupedEndpointTraversal
public import CubeJohnNirenberg.StageOrthogonality
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Grouping GridEnergy Schedule
variable {n : ℕ}

/-- The grouped density variance over the actual stopped cubes of one parent
is bounded by the projection energy on the fine cells of that parent. -/
theorem primary_parent_energy {M : ℝ} {Q : Cube n} {H B : Set (Fin n → ℝ)}
    {K : ℕ} {t : ℕ × ℕ} (ht : t ∈ splitIndices K) {i : ℕ} (hi : i < K)
    {P : Cube n} (hp : P ∈ primaryParents H (cutoff M/2) Q i) :
    let f := primaryFamily H (cutoff M/2) i P
    let s := splitSequence f.arity K t
    ((kept (refined M B f s)).map (fun W ↦ volume.real W.carrier *
      (groupAverage H M B f s W - density H f.parent)^2)).sum ≤
      atomVolume Q (5*K) * ∑ x ∈ boxPoints Q (5*K) (axis P), (stageDifference Q H K t i x)^2 := by
  classical
  let f := primaryFamily H (cutoff M/2) i P
  let s := splitSequence f.arity K t
  let rs := selectedRectangles M B f s
  let Γ := stageEndpoints K t i
  let cost (R : Rect n) := (R.density H - density H P)^2
  have hs : s ∈ refinementSequences (primaryArity i) K := splitSequence_mem _ ht
  have hD : i + 4*s.length ≤ 5*K := by rw [refinementSequence_length hs]; omega
  have hiD : i ≤ 5*K := by omega
  have hgeom (R : Rect n) (hr : R ∈ rs) :
      EndpointsIn Q Γ R ∧ GridEndpoints Q (5*K) R ∧ R.carrier ⊆ P.carrier := by
    obtain ⟨V, hv, rfl⟩ := mem_selectedRectangles_iff.mp hr
    exact groupRectangle_geometry hp hs hD hv
  have hsub : (listedChildren B f).Sublist (children f.parent f.arity) :=
    List.filter_sublist.trans (by simp [f, primaryFamily, List.filter_sublist])
  have hgrid : P ∈ fullGrid Q (cycleSchedule i) := by
    obtain ⟨R, hr, hR⟩ := remainder_in_fullGrid hp
    obtain rfl : R = Q := by simpa using hr
    exact hR
  have hdiff : projectedDifference Q (5*K) i (fun _ ↦ Γ) H = stageDifference Q H K t i := by
    simp only [projectedDifference, stageDifference, productAverage, empty_terminal hiD]
    rfl
  calc
    _ = ∑ R ∈ rs, volume.real R.carrier * cost R := selected_square_fibers M B f s hsub cost
    _ ≤ _ := by
      have h := parent_rectangles_energy rs Q P hiD Γ H hgrid
        (fun R hr ↦ (hgeom R hr).2.2) (fun R hr ↦ (hgeom R hr).2.1)
        (selectedRectangles_disjoint M B f s hsub) (fun R hr ↦ (hgeom R hr).1)
      rw [hdiff] at h
      exact h

end CubeJohnNirenberg.AlgorithmC
