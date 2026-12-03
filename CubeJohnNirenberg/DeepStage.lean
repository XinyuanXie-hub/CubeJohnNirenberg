module

public import CubeJohnNirenberg.BoundedJump
public import CubeJohnNirenberg.ScheduleBounds
import Mathlib.Analysis.SpecificLimits.Basic

public section
namespace CubeJohnNirenberg.AlgorithmC

open Filter MeasureTheory Set
open scoped Topology

variable {n : ℕ}

/-- On sufficiently deep cyclic grids the primary search captures 15/16 of
the smaller set, while the geometric boundary-strip coefficient meets the
finite lower-bound requirement. Both inequalities hold at every later stage. -/
theorem exists_deep_stage {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F)) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ k ≥ K₀, 0 < k ∧
      15 / 16 * volume.real (smaller Q E F) ≤
        cellMassSum (smaller Q E F) (kept (primary M Q E F G k)) ∧
      (28 * n * (1/2 : ℝ)^k) * (1+M) ≤ 1/16 := by
  have hE : E ⊆ Q.carrier := parts.cover ▸ (subset_union_left.trans subset_union_left)
  have hF : F ⊆ Q.carrier := parts.cover ▸ (subset_union_right.trans subset_union_left)
  let A := smaller Q E F
  have hA : NullMeasurableSet A volume ∧ A ⊆ Q.carrier ∧ 0 < volume.real A := by
    dsimp only [A, smaller]
    split_ifs
    · exact ⟨parts.measurable_E, hE, (lt_min_iff.mp hEF).1⟩
    · exact ⟨parts.measurable_F, hF, (lt_min_iff.mp hEF).2⟩
  obtain ⟨δ, hδ, capture⟩ := primary_captured_mass hA.1 hA.2.1 hA.2.2
  have power := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have mesh : Tendsto (fun k : ℕ => Q.side * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa using power.const_mul Q.side
  have geom : Tendsto (fun k : ℕ => (28 * n * (1/2:ℝ)^k) * (1+M)) atTop (𝓝 0) := by
    simpa using (power.const_mul (28 * n : ℝ)).mul_const (1+M)
  obtain ⟨K₁, h₁⟩ := eventually_atTop.mp (mesh.eventually_lt_const hδ)
  obtain ⟨K₂, h₂⟩ := eventually_atTop.mp (geom.eventually_lt_const (by norm_num : (0:ℝ)<1/16))
  refine ⟨max 3 (max K₁ K₂), by omega, ?_⟩
  intro k hk
  have hkpos : 0 < k := by omega
  refine ⟨hkpos, ?_, (h₂ k (by omega)).le⟩
  change 15/16 * volume.real A ≤
    cellMassSum A (kept (stoppedFamilies (A ∪ G) (cutoff M/2) (cycleSchedule k) [Q]))
  apply capture (A ∪ G) (cutoff M/2) (cycleSchedule k) subset_union_left
    (div_le_div_of_nonneg_right (cutoff_le_one hM) (by norm_num))
  · simpa [cycleSchedule] using hkpos.ne'
  · intro C hC
    have hw := fullGrid_side_bound (fun b (hb : b ∈ cycleSchedule k) => (cycleSchedule_bounds hb).1) hC
    simp only [cycleSchedule, List.length_map, List.length_range] at hw
    exact hw.trans_lt (h₁ k (by omega))

end CubeJohnNirenberg.AlgorithmC
