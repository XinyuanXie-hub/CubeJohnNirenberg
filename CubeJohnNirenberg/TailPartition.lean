module

public import CubeJohnNirenberg.CubeMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace CubeJohnNirenberg

open MeasureTheory Set

variable {n : ℕ}

/-- The three-set conclusion, for a fixed ambient cube and gap constant. -/
@[expose] def SelectionOnCube (Q : Cube n) (M : ℝ) : Prop :=
  ∀ E F G : Set (Fin n → ℝ), MeasurablePartition Q E F G →
    0 < min (volume.real E) (volume.real F) →
    volume.real G ≤ M * min (volume.real E) (volume.real F) →
    ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W)

private theorem gap_masses {M q t e : ℝ}
    (hM : 0 < M) (hq : 0 < q) (ht : 0 ≤ t)
    (hp : t / q ≤ (1 + M) / ((1 + M) + 1))
    (hfail : t / q / (1 + M) < e / q) :
    0 < min e (q - t) ∧ t - e ≤ M * min e (q - t) := by
  have hr : 0 < 1 + M := by linarith
  have hsmall := (div_le_div_iff₀ hq (show 0 < 1 + M + 1 by linarith)).mp hp
  have hrate : t < e * (1 + M) := by
    apply (div_lt_iff₀ hr).mp
    apply (div_lt_div_iff_of_pos_right hq).mp
    rwa [div_right_comm]
  have he : 0 < e :=
    pos_of_mul_pos_left (lt_of_le_of_lt ht hrate) hr.le
  have hlo : t ≤ (1 + M) * (q - t) := by linarith
  have hf : 0 < q - t := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hr.le h
    linarith
  refine ⟨lt_min he hf, ?_⟩
  rw [mul_min_of_nonneg _ _ hM.le]
  refine le_min (by linarith) ?_
  apply (le_of_mul_le_mul_right _ hr)
  calc
    (t - e) * (1 + M) ≤ M * t := by nlinarith
    _ ≤ M * ((1 + M) * (q - t)) := mul_le_mul_of_nonneg_left hlo hM.le
    _ = M * (q - t) * (1 + M) := by ring

/-- A failure of the level-set decay forces a balanced cube for the upper
and lower level sets. Only measurability on the original cube is required. -/
theorem balancedLevelSets {Q : Cube n} {M : ℝ} (hM : 0 < M) (hsel : SelectionOnCube Q M)
    (g : (Fin n → ℝ) → ℝ) (hg : AEMeasurable g (volume.restrict Q.carrier))
    {lo hi : ℝ} (hlevels : lo ≤ hi)
    (hp : density {x | lo < g x} Q ≤ (1 + M) / ((1 + M) + 1))
    (hfail : density {x | lo < g x} Q / (1 + M) < density {x | hi < g x} Q) :
    ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤
        min (density {x | hi < g x} W) (density {x | g x ≤ lo} W) := by
  let T := {x | lo < g x} ∩ Q.carrier
  let E := {x | hi < g x} ∩ Q.carrier
  let F := Q.carrier \ T
  let G := T \ E
  have hQm := Q.measurableSet_carrier.nullMeasurableSet (μ := volume)
  have hm (v : ℝ) : NullMeasurableSet ({x | v < g x} ∩ Q.carrier) volume :=
    (nullMeasurableSet_restrict hQm).mp (nullMeasurableSet_lt aemeasurable_const hg)
  have hTm : NullMeasurableSet T volume := hm lo
  have hEm : NullMeasurableSet E volume := hm hi
  have hET : E ⊆ T := fun x hx => ⟨lt_of_le_of_lt hlevels hx.1, hx.2⟩
  have hTQ : T ⊆ Q.carrier := inter_subset_right
  have hFQ : F ⊆ Q.carrier := sdiff_subset
  have hGQ : G ⊆ Q.carrier := sdiff_subset.trans hTQ
  have hparts : MeasurablePartition Q E F G := by
    refine ⟨hEm, hQm.diff hTm, hTm.diff hEm, ?_, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr fun _ hE hF => hF.2 (hET hE)
    · exact disjoint_left.mpr fun _ hE hG => hG.2 hE
    · exact disjoint_left.mpr fun _ hF hG => hF.2 hG.1
    · ext x
      simp only [F, G, mem_union, mem_sdiff]
      constructor
      · rintro ((h | ⟨h, _⟩) | ⟨h, _⟩)
        exacts [(hET h).2, h, h.2]
      · intro h
        by_cases ht : x ∈ T
        · by_cases he : x ∈ E
          · exact Or.inl (Or.inl he)
          · exact Or.inr ⟨ht, he⟩
        · exact Or.inl (Or.inr ⟨h, ht⟩)
  have hfinite {A : Set (Fin n → ℝ)} (hA : A ⊆ Q.carrier) : volume A ≠ ⊤ :=
    measure_ne_top_of_subset hA Q.volume_carrier_ne_top
  have hvolF : volume.real F = volume.real Q.carrier - volume.real T := by
    have hu : F ∪ T = Q.carrier := sdiff_union_of_subset hTQ
    have hh := measureReal_union₀ hTm (show Disjoint F T from disjoint_sdiff_left).aedisjoint
      (hfinite hFQ) (hfinite hTQ)
    change volume.real (F ∪ T) = _ at hh
    rw [hu] at hh
    linarith
  have hvolG : volume.real G = volume.real T - volume.real E := by
    have hu : G ∪ E = T := sdiff_union_of_subset hET
    have hh := measureReal_union₀ hEm (show Disjoint G E from disjoint_sdiff_left).aedisjoint
      (hfinite hGQ) (hfinite (hET.trans hTQ))
    change volume.real (G ∪ E) = _ at hh
    rw [hu] at hh
    linarith
  obtain ⟨hpos, hgap⟩ := gap_masses hM Q.volumeReal_carrier_pos
    (measureReal_nonneg (μ := volume) (s := T)) hp hfail
  change 0 < min (volume.real E) (volume.real Q.carrier - volume.real T) at hpos
  change volume.real T - volume.real E ≤ M * min (volume.real E) _ at hgap
  rw [← hvolF] at hpos hgap
  rw [← hvolG] at hgap
  obtain ⟨W, hW, hb⟩ := hsel E F G hparts hpos hgap
  refine ⟨W, hW, ?_⟩
  have heq : E ∩ W.carrier = {x | hi < g x} ∩ W.carrier := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hW h.2⟩, h.2⟩⟩
  have hfq : F ∩ W.carrier = {x | g x ≤ lo} ∩ W.carrier := by
    ext x
    change (x ∈ Q.carrier ∧ ¬(lo < g x ∧ x ∈ Q.carrier)) ∧ x ∈ W.carrier ↔
      g x ≤ lo ∧ x ∈ W.carrier
    constructor
    · exact fun h => ⟨le_of_not_gt fun hx => h.1.2 ⟨hx, hW h.2⟩, h.2⟩
    · exact fun h => ⟨⟨hW h.2, fun hx => (not_lt_of_ge h.1) hx.1⟩, h.2⟩
  simpa only [density, heq, hfq] using hb

end CubeJohnNirenberg
