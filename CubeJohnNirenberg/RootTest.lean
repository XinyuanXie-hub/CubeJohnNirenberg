module

public import CubeJohnNirenberg.CubeMeasure

@[expose] public section
namespace CubeJohnNirenberg
open MeasureTheory Set
variable {n : ℕ} {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}

private theorem rootTest_ordered (hM : 0 < M) (hE : E ⊆ Q.carrier) (hg : G ⊆ Q.carrier)
    (hG : volume.real G ≤ M * volume.real E)
    (htest : 1 / (((2:ℝ)^18 * (1+M))^42) / 2 ≤ density (E ∪ G) Q) :
    1 / (2 ^ 759 * (1+M)^43) ≤ density E Q := by
  rw [density_eq_of_subset (union_subset hE hg)] at htest
  rw [density_eq_of_subset hE]
  have hs := (div_le_div_iff_of_pos_right Q.volumeReal_carrier_pos).mpr
    (le_trans (measureReal_union_le (μ := volume) E G) (add_le_add_right hG (volume.real E)))
  have hcut := htest.trans hs
  have hr : 0 < 1 + M := by linarith
  have heq : (volume.real E + M * volume.real E) / volume.real Q.carrier =
      (1+M) * (volume.real E / volume.real Q.carrier) := by ring
  rw [heq, mul_comm (1+M)] at hcut
  have hdiv := (div_le_iff₀ hr).mpr hcut
  apply le_trans _ hdiv
  rw [mul_pow, show (43:ℕ) = 42+1 by decide, pow_succ]
  field_simp [hr.ne']
  norm_num
  linarith [pow_pos hr 43]

theorem rootTest_balanced (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (hroot : 1 / (((2:ℝ)^18 * (1+M))^42) / 2 ≤
      density ((if density E Q ≤ density F Q then E else F) ∪ G) Q) :
    1 / (2^759 * (1+M)^43) ≤ min (density E Q) (density F Q) := by
  have hE : E ⊆ Q.carrier := parts.cover ▸ (subset_union_left.trans subset_union_left)
  have hF : F ⊆ Q.carrier := parts.cover ▸ (subset_union_right.trans subset_union_left)
  have hg : G ⊆ Q.carrier := parts.cover ▸ subset_union_right
  split_ifs at hroot with h
  · rw [min_eq_left h]
    exact rootTest_ordered hM hE hg (hG.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hM.le)) hroot
  · rw [min_eq_right (le_of_not_ge h)]
    exact rootTest_ordered hM hF hg (hG.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hM.le)) hroot

end CubeJohnNirenberg
