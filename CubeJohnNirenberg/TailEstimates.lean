module

public import CubeJohnNirenberg.CubeMeasure

@[expose] public section
namespace CubeJohnNirenberg
open MeasureTheory Set
variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {Q : Cube n} {N : ℝ}

/-- Distribution function of the oscillation from the mean on the original cube. -/
noncomputable def cubeMeanTail (f : (Fin n → ℝ) → ℝ) (Q : Cube n) (t : ℝ) : ℝ :=
  density {x | t < |f x - (⨍ y in Q.carrier, f y)|} Q

theorem cubeMeanTail_antitone (f : (Fin n → ℝ) → ℝ) (Q : Cube n) :
    Antitone (cubeMeanTail f Q) :=
  fun _ _ h ↦ density_mono Q (fun _ hx ↦ lt_of_le_of_lt h hx)

theorem cubeMeanTail_le_one (f : (Fin n → ℝ) → ℝ) (Q : Cube n) (t : ℝ) :
    cubeMeanTail f Q t ≤ 1 := density_le_one _ _

theorem integrableOn_abs_sub_cubeAverage (hf : IntegrableOn f Q.carrier) :
    IntegrableOn (fun x ↦ |f x - (⨍ y in Q.carrier, f y)|) Q.carrier :=
  (hf.sub (integrableOn_const Q.volume_carrier_ne_top)).abs

theorem aemeasurable_abs_sub_cubeAverage (hf : IntegrableOn f Q.carrier) :
    AEMeasurable (fun x ↦ |f x - (⨍ y in Q.carrier, f y)|) (volume.restrict Q.carrier) :=
  (integrableOn_abs_sub_cubeAverage hf).aemeasurable

/-- Markov's inequality on the full cube starts the tail iteration. -/
theorem cubeMeanTail_two_mul_le_half (hf : HasBMOSeminorm f Q N) (hN : 0 < N) :
    cubeMeanTail f Q (2 * N) ≤ 1 / 2 := by
  let g := fun x ↦ |f x - (⨍ y in Q.carrier, f y)|
  have hb : (⨍ x in Q.carrier, g x) ≤ N := hf.2.1 ⟨Q, Subset.rfl, rfl⟩
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hb
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := volume.restrict Q.carrier) (f := g) (.of_forall fun x ↦ abs_nonneg _)
    (integrableOn_abs_sub_cubeAverage hf.1) (2 * N)
  rw [measureReal_restrict_apply' Q.measurableSet_carrier] at hmark
  have hmono : volume.real ({x | 2*N < g x} ∩ Q.carrier) ≤
      volume.real ({x | 2*N ≤ g x} ∩ Q.carrier) :=
    measureReal_mono (inter_subset_inter_left _ (fun (x : Fin n → ℝ) (hx : 2*N < g x) ↦ show 2*N ≤ g x from hx.le))
      (Q.volume_ne_top_of_subset inter_subset_right)
  change volume.real ({x | 2*N < g x} ∩ Q.carrier) / volume.real Q.carrier ≤ _
  apply (div_le_iff₀ Q.volumeReal_carrier_pos).mpr
  have h := (mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2*N)).trans
    (hmark.trans ((div_le_iff₀ Q.volumeReal_carrier_pos).mp hb))
  have h' : N * (2 * volume.real ({x | 2*N < g x} ∩ Q.carrier)) ≤
      N * volume.real Q.carrier := by simpa only [mul_left_comm, mul_assoc] using h
  linarith [(mul_le_mul_iff_right₀ hN).mp h']

end CubeJohnNirenberg
