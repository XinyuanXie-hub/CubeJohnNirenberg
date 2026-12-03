module

public import CubeJohnNirenberg.RectangleGrouping
public import CubeJohnNirenberg.FiniteLower
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set
variable {n : ℕ}

noncomputable def groupRectangle (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n)
    (s : List ℕ+) (V : Cube n) : Grouping.Rect n :=
  Grouping.selectedGroup (children f.parent f.arity) (listedChildren B f) (cutoff M) s f.parent V

noncomputable def groupAverage (H : Set (Fin n → ℝ)) (M : ℝ) (B : Set (Fin n → ℝ))
    (f : Family n) (s : List ℕ+) (V : Cube n) : ℝ :=
  Grouping.Rect.density H (groupRectangle M B f s V)

theorem refined_mixed_mass_grouped {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents)
    (M : ℝ) (H B : Set (Fin n → ℝ)) (s : List ℕ+) :
    mixedMass H (listedSet B f) (kept (refined M B f s)) =
      ((kept (refined M B f s)).map fun V =>
        volume.real V.carrier * (density (listedSet B f) V * groupAverage H M B f s V)).sum := by
  have hs : (listedChildren B f).Sublist (children f.parent f.arity) :=
    List.filter_sublist.trans (family_kept_sublist hf)
  exact Grouping.stopped_mixed_mass_grouped f.parent _ _ (fun _ hc => hs.subset hc)
    ((children_aedisjoint _ _).sublist hs) _ _ _

end CubeJohnNirenberg.AlgorithmC
