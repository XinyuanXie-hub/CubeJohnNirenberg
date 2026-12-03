module

public import Mathlib.MeasureTheory.Integral.IntervalAverage

@[expose] public section

namespace CubeJohnNirenberg

open MeasureTheory

/-- A closed, axis-parallel cube with positive side length. -/
structure Cube (n : ℕ) where
  lower : Fin n → ℝ
  side : ℝ
  side_pos : 0 < side

variable {n : ℕ}

def Cube.carrier (Q : Cube n) : Set (Fin n → ℝ) :=
  Set.Icc Q.lower (fun i => Q.lower i + Q.side)

/-- The fraction of W occupied by A. -/
noncomputable def density (A : Set (Fin n → ℝ)) (W : Cube n) : ℝ :=
  volume.real (A ∩ W.carrier) / volume.real W.carrier

/-- The BMO seminorm N on Q is the least upper bound of the mean oscillations
over all subcubes, including Q itself. -/
def HasBMOSeminorm (f : (Fin n → ℝ) → ℝ) (Q : Cube n) (N : ℝ) : Prop :=
  IntegrableOn f Q.carrier ∧
    IsLUB {a : ℝ | ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      a = ⨍ x in W.carrier, |f x - (⨍ y in W.carrier, f y)|} N

/-- E, F and G form a Lebesgue-measurable partition of Q.
Null measurability includes all subsets of Lebesgue-null sets. -/
structure MeasurablePartition (Q : Cube n) (E F G : Set (Fin n → ℝ)) : Prop where
  measurable_E : NullMeasurableSet E volume
  measurable_F : NullMeasurableSet F volume
  measurable_G : NullMeasurableSet G volume
  disjoint_EF : Disjoint E F
  disjoint_EG : Disjoint E G
  disjoint_FG : Disjoint F G
  cover : E ∪ F ∪ G = Q.carrier

end CubeJohnNirenberg
