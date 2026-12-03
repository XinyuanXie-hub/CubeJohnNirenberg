module

public import CubeJohnNirenberg.CubeMeasure
public import CubeJohnNirenberg.CubeSubdivision
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

@[expose] public section

namespace CubeJohnNirenberg

open MeasureTheory Set
open scoped ENNReal symmDiff

variable {n : ℕ}

namespace Selection

/-- The union of the carriers in a list of cells. -/
def gridUnion (cells : List (Cube n)) : Set (Fin n → ℝ) :=
  {x | ∃ C ∈ cells, x ∈ C.carrier}

theorem measurableSet_gridUnion (cells : List (Cube n)) : MeasurableSet (gridUnion cells) := by
  classical
  have h : gridUnion cells = ⋃ C ∈ cells.toFinset, C.carrier := by
    ext x
    simp [gridUnion]
  rw [h]
  exact cells.toFinset.measurableSet_biUnion (fun C _ => C.measurableSet_carrier)

/-- Inner and outer regularity for a completed-measurable set, with an
actual compact subset and open superset. -/
private theorem compact_open_sandwich {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K U, K ⊆ E ∧ E ⊆ U ∧ IsCompact K ∧ IsOpen U ∧ volume (U \ K) < ε := by
  obtain ⟨S, hSE, hS, hSae⟩ := hE.exists_measurable_subset_ae_eq
  obtain ⟨T, hET, hT, hTae⟩ := hE.exists_measurable_superset_ae_eq
  have hfinS : volume S ≠ ∞ := Cube.volume_ne_top_of_subset (hSE.trans hEQ)
  have hfinT : volume T ≠ ∞ := (measure_congr hTae) ▸ Cube.volume_ne_top_of_subset hEQ
  have hhalf := (ENNReal.half_pos hε).ne'
  obtain ⟨K, hKS, hK, hcore⟩ := hS.exists_isCompact_sdiff_lt hfinS hhalf
  obtain ⟨U, hTU, hU, _, hopen⟩ := hT.exists_isOpen_sdiff_lt hfinT hhalf
  refine ⟨K, U, hKS.trans hSE, hET.trans hTU, hK, hU, ?_⟩
  have hmK : volume (E \ K) = volume (S \ K) := measure_congr (hSae.symm.diff .rfl)
  have hmU : volume (U \ E) = volume (U \ T) := measure_congr (Filter.EventuallyEqSet.rfl.diff hTae.symm)
  calc
    volume (U \ K) ≤ volume ((E \ K) ∪ (U \ E)) := by
      apply measure_mono
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inl ⟨h, hx.2⟩
      · exact Or.inr ⟨hx.1, h⟩
    _ ≤ volume (E \ K) + volume (U \ E) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hmK.trans_lt hcore) (hmU.trans_lt hopen)
    _ = ε := ENNReal.add_halves ε

/-- Every sufficiently fine finite cube cover of Q contains a subfamily
approximating E in measure. Select precisely those cells meeting a compact
core of a measurable representative of E. -/
theorem fine_cube_cover_approximation {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ cells : List (Cube n),
      (∀ x ∈ Q.carrier, ∃ C ∈ cells, x ∈ C.carrier) →
      (∀ C ∈ cells, C.side < δ) →
      ∃ chosen : List (Cube n), chosen.Sublist cells ∧
        volume (E ∆ gridUnion chosen) < ε := by
  classical
  obtain ⟨K, U, hKE, hEU, hK, hU, hgap⟩ := compact_open_sandwich hE hEQ hε
  obtain ⟨δ, hδ, hthin⟩ := hK.exists_thickening_subset_open hU (hKE.trans hEU)
  refine ⟨δ, hδ, ?_⟩
  intro cells hcover hmesh
  let chosen := cells.filter fun C => decide ((C.carrier ∩ K).Nonempty)
  have hKU : K ⊆ gridUnion chosen := by
    intro x hx
    obtain ⟨C, hC, hxC⟩ := hcover x (hEQ (hKE hx))
    exact ⟨C, List.mem_filter.mpr ⟨hC, decide_eq_true ⟨x, hxC, hx⟩⟩, hxC⟩
  have hUU : gridUnion chosen ⊆ U := by
    rintro x ⟨C, hC, hxC⟩
    obtain ⟨hin, hhits⟩ := List.mem_filter.mp hC
    obtain ⟨y, hyC, hyK⟩ := of_decide_eq_true hhits
    exact hthin (Metric.mem_thickening_iff.mpr
      ⟨y, hyK, (Cube.dist_le_side hxC hyC).trans_lt (hmesh C hin)⟩)
  refine ⟨chosen, List.filter_sublist, ?_⟩
  apply lt_of_le_of_lt (measure_mono ?_) hgap
  intro x hx
  rcases hx with he | hc
  · exact ⟨hEU he.1, fun h => he.2 (hKU h)⟩
  · exact ⟨hUU hc.1, fun h => hc.2 (hKE h)⟩

/-- Approximation with the concrete relative tolerance used for cube selection. -/
theorem fine_cube_cover_sixteenth {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier) (hpos : 0 < volume.real E) :
    ∃ δ > 0, ∀ cells : List (Cube n),
      (∀ x ∈ Q.carrier, ∃ C ∈ cells, x ∈ C.carrier) →
      (∀ C ∈ cells, C.side < δ) →
      ∃ chosen : List (Cube n), chosen.Sublist cells ∧
        volume.real (E ∆ gridUnion chosen) ≤ volume.real E / 16 := by
  have ht : 0 < volume.real E / 16 := by positivity
  obtain ⟨δ, hδ, H⟩ := fine_cube_cover_approximation hE hEQ
    (ε := ENNReal.ofReal (volume.real E / 16)) (ENNReal.ofReal_pos.mpr ht).ne'
  refine ⟨δ, hδ, ?_⟩
  intro cells hcover hmesh
  obtain ⟨chosen, hch, herror⟩ := H cells hcover hmesh
  refine ⟨chosen, hch, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top herror.le
  rw [ENNReal.toReal_ofReal ht.le] at h
  exact h

/-- The finite cyclic grid contains a union approximating the smaller input
set to the relative error used in the lower bound. -/
theorem cyclic_grid_sixteenth {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier) (hpos : 0 < volume.real E) :
    ∃ (J : ℕ) (chosen : List (Cube n)),
      chosen.Sublist (AlgorithmC.fullGrid Q (AlgorithmC.cycleSchedule J)) ∧
        volume.real (E ∆ gridUnion chosen) ≤ volume.real E / 16 := by
  obtain ⟨δ, hδ, approx⟩ := fine_cube_cover_sixteenth hE hEQ hpos
  obtain ⟨J, hmesh⟩ := AlgorithmC.exists_cyclic_mesh_lt Q hδ
  exact ⟨J, approx _ (fun _ hx => AlgorithmC.fullGrid_cover _ hx) hmesh⟩

/-- The same small exceptional set pays for the E-mass of every fine
cell whose E-density is at most one half. This can be summed over the
terminal branches of a stopped tree without constructing grid unions. -/
theorem fine_cube_loss_set {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier) (hpos : 0 < volume.real E) :
    ∃ (δ : ℝ) (B : Set (Fin n → ℝ)), 0 < δ ∧ B ⊆ Q.carrier ∧ MeasurableSet B ∧
      volume.real B ≤ volume.real E / 16 ∧
      ∀ C : Cube n, C.carrier ⊆ Q.carrier → C.side < δ → density E C ≤ 1 / 2 →
        volume.real (E ∩ C.carrier) ≤ volume.real (B ∩ C.carrier) := by
  have ht : 0 < volume.real E / 16 := by positivity
  obtain ⟨K, U, hKE, hEU, hK, hU, hgap⟩ := compact_open_sandwich hE hEQ
    (ε := ENNReal.ofReal (volume.real E / 16)) (ENNReal.ofReal_pos.mpr ht).ne'
  obtain ⟨δ, hδ, hthin⟩ := hK.exists_thickening_subset_open hU (hKE.trans hEU)
  let B := (U \ K) ∩ Q.carrier
  refine ⟨δ, B, hδ, inter_subset_right,
    (hU.measurableSet.diff hK.measurableSet).inter Q.measurableSet_carrier, ?_, ?_⟩
  · have herr := (measure_mono (inter_subset_left : B ⊆ U \ K)).trans hgap.le
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    rw [ENNReal.toReal_ofReal ht.le] at h
    exact h
  intro C hCQ hside hden
  have hfin : volume (B ∩ C.carrier) ≠ ∞ := C.volume_ne_top_of_subset inter_subset_right
  by_cases hhit : (C.carrier ∩ K).Nonempty
  · obtain ⟨y, hyC, hyK⟩ := hhit
    have hCU : C.carrier ⊆ U := fun x hx => hthin (Metric.mem_thickening_iff.mpr
      ⟨y, hyK, (Cube.dist_le_side hx hyC).trans_lt hside⟩)
    have hpartition := measureReal_inter_add_sdiff₀ hE C.volume_carrier_ne_top
    rw [inter_comm C.carrier E] at hpartition
    have hsmall := (div_le_iff₀ C.volumeReal_carrier_pos).mp hden
    calc
      volume.real (E ∩ C.carrier) ≤ volume.real (C.carrier \ E) := by linarith
      _ ≤ volume.real (B ∩ C.carrier) := by
        apply measureReal_mono _ hfin
        intro x hx
        exact ⟨⟨⟨hCU hx.1, fun hk => hx.2 (hKE hk)⟩, hCQ hx.1⟩, hx.1⟩
  · apply measureReal_mono _ hfin
    intro x hx
    exact ⟨⟨⟨hEU hx.1, fun hk => hhit ⟨x, hx.2, hk⟩⟩, hCQ hx.2⟩, hx.2⟩

end Selection
end CubeJohnNirenberg
