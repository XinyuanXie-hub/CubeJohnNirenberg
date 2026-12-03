module

public import CubeJohnNirenberg.Basic

@[expose] public section
namespace CubeJohnNirenberg
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ}

theorem Cube.measurableSet_carrier (Q : Cube n) : MeasurableSet Q.carrier :=
  measurableSet_Icc

theorem Cube.volumeReal_carrier (Q : Cube n) : volume.real Q.carrier = Q.side ^ n := by
  rw [Measure.real_def, Cube.carrier, Real.volume_Icc_pi_toReal (fun i ↦ le_add_of_nonneg_right Q.side_pos.le)]
  simp

theorem Cube.volumeReal_carrier_pos (Q : Cube n) : 0 < volume.real Q.carrier :=
  Q.volumeReal_carrier.symm ▸ pow_pos Q.side_pos n

theorem Cube.volume_carrier_ne_top (Q : Cube n) : volume Q.carrier ≠ ∞ :=
  (ENNReal.toReal_pos_iff.mp Q.volumeReal_carrier_pos).2.ne

theorem Cube.volume_ne_top_of_subset {Q : Cube n} {A : Set (Fin n → ℝ)} (h : A ⊆ Q.carrier) :
    volume A ≠ ∞ := (lt_of_le_of_lt (measure_mono h) Q.volume_carrier_ne_top.lt_top).ne

theorem density_nonneg (A : Set (Fin n → ℝ)) (Q : Cube n) : 0 ≤ density A Q :=
  div_nonneg measureReal_nonneg Q.volumeReal_carrier_pos.le

theorem density_le_one (A : Set (Fin n → ℝ)) (Q : Cube n) : density A Q ≤ 1 := by
  apply (div_le_one Q.volumeReal_carrier_pos).mpr
  exact measureReal_mono inter_subset_right Q.volume_carrier_ne_top

theorem density_mono {A B : Set (Fin n → ℝ)} (Q : Cube n) (h : A ⊆ B) :
    density A Q ≤ density B Q :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_left _ h)
    (Q.volume_ne_top_of_subset inter_subset_right)) Q.volumeReal_carrier_pos.le

theorem density_eq_of_subset {A : Set (Fin n → ℝ)} {Q : Cube n} (h : A ⊆ Q.carrier) :
    density A Q = volume.real A / volume.real Q.carrier := by
  rw [density, inter_eq_left.mpr h]

theorem Cube.dist_le_side {Q : Cube n} {x y : Fin n → ℝ} (hx : x ∈ Q.carrier)
    (hy : y ∈ Q.carrier) : dist x y ≤ Q.side := by
  refine (dist_pi_le_iff Q.side_pos.le).2 fun i ↦ ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith only [hx.1 i, hx.2 i, hy.1 i, hy.2 i]

end CubeJohnNirenberg
