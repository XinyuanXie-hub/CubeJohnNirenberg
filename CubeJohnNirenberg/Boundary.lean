module

public import CubeJohnNirenberg.CubeSubdivision
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set
open scoped ENNReal
variable {n : ℕ}

private theorem sections_count (b k : ℕ) :
    ((List.replicate k (List.range b)).sections).length = b ^ k := by
  induction k with
  | zero => simp [List.sections]
  | succ k ih =>
    simp [List.replicate_succ, List.sections, List.length_flatMap,
      List.sum_replicate, ih, pow_succ]

theorem children_length (P : Cube n) (b : ℕ+) : (children P b).length = b.val ^ n := by
  simpa [children] using sections_count b.val n

private theorem children_volumes (P : Cube n) (b : ℕ+) :
    ((children P b).map fun C => volume.real C.carrier).sum = volume.real P.carrier := by
  rw [show (children P b).map (fun C => volume.real C.carrier) =
      (children P b).map (fun _ => (P.side / (b.val : ℝ))^n) from by
    apply List.map_congr_left
    intro C hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    rw [Cube.volumeReal_carrier]]
  change ((children P b).map (Function.const _ ((P.side / b.val)^n))).sum = _
  rw [List.map_const, List.sum_replicate, children_length, Cube.volumeReal_carrier]
  simp only [nsmul_eq_mul, Nat.cast_pow, div_pow]
  field_simp

private def unionOf : List (Cube n) → Set (Fin n → ℝ)
  | [] => ∅
  | C :: cs => C.carrier ∪ unionOf cs

private theorem mem_unionOf {x : Fin n → ℝ} {cs : List (Cube n)} :
    x ∈ unionOf cs ↔ ∃ C ∈ cs, x ∈ C.carrier := by
  induction cs with
  | nil => simp [unionOf]
  | cons C cs ih => simp [unionOf, ih, or_and_right, exists_or]

private theorem unionOf_measurable (cs : List (Cube n)) : MeasurableSet (unionOf cs) := by
  induction cs with
  | nil => exact MeasurableSet.empty
  | cons C cs ih => exact C.measurableSet_carrier.union ih

private noncomputable def massMeasure (cs : List (Cube n)) : Measure (Fin n → ℝ) :=
  (cs.map (fun C => volume.restrict C.carrier)).sum

private theorem massMeasure_cons (C : Cube n) (cs : List (Cube n)) :
    massMeasure (C :: cs) = volume.restrict C.carrier + massMeasure cs := rfl

private theorem massMeasure_finite (cs : List (Cube n)) : IsFiniteMeasure (massMeasure cs) := by
  induction cs with
  | nil => change IsFiniteMeasure (0 : Measure (Fin n → ℝ)); infer_instance
  | cons C cs ih =>
    rw [massMeasure_cons]
    let : IsFiniteMeasure (volume.restrict C.carrier) :=
      (isFiniteMeasure_restrict).mpr C.volume_carrier_ne_top
    let := ih
    infer_instance

private theorem massMeasure_real (cs : List (Cube n)) (A : Set (Fin n → ℝ)) :
    (massMeasure cs).real A = (cs.map fun C => volume.real (A ∩ C.carrier)).sum := by
  induction cs with
  | nil => simp [massMeasure]
  | cons C cs ih =>
    let := massMeasure_finite cs
    rw [massMeasure_cons, Measure.real_def, Measure.add_apply,
      Measure.restrict_apply' C.measurableSet_carrier, ENNReal.toReal_add
      (C.volume_ne_top_of_subset inter_subset_right) (measure_ne_top _ _)]
    exact congrArg (_ + ·) ih

private theorem restrict_union_le_mass (cs : List (Cube n)) :
    volume.restrict (unionOf cs) ≤ massMeasure cs := by
  induction cs with
  | nil => simp [unionOf, massMeasure]
  | cons C cs ih =>
    intro A
    rw [massMeasure_cons, Measure.add_apply, Measure.restrict_apply' (unionOf_measurable _),
      unionOf, inter_union_distrib_left, Measure.restrict_apply' C.measurableSet_carrier]
    apply (measure_union_le _ _).trans
    apply add_le_add_right
    simpa [Measure.restrict_apply' (unionOf_measurable cs)] using ih A

/-- The closed children give a measure decomposition of the parent. This also
applies to outer volume on arbitrary sets. -/
theorem children_measure (P : Cube n) (b : ℕ+) :
    volume.restrict P.carrier = ((children P b).map fun C => volume.restrict C.carrier).sum := by
  have cover : unionOf (children P b) = P.carrier := by
    ext x
    rw [mem_unionOf]
    exact ⟨fun ⟨C,hC,hx⟩ => child_subset hC hx, children_cover P b⟩
  let : IsFiniteMeasure (volume.restrict P.carrier) :=
    (isFiniteMeasure_restrict).mpr P.volume_carrier_ne_top
  let := massMeasure_finite (children P b)
  change volume.restrict P.carrier = massMeasure (children P b)
  apply Measure.eq_of_le_of_measure_univ_eq
  · simpa [cover] using restrict_union_le_mass (children P b)
  · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (volume.restrict P.carrier).real univ = (massMeasure _).real univ
    rw [massMeasure_real, Measure.real_def, Measure.restrict_apply_univ]
    simpa [Measure.real_def] using (children_volumes P b).symm

theorem children_mass (P : Cube n) (b : ℕ+) (A : Set (Fin n → ℝ)) :
    ((children P b).map fun C => volume.real (A ∩ C.carrier)).sum =
      volume.real (A ∩ P.carrier) := by
  rw [← massMeasure_real]
  change ((List.map (fun C => volume.restrict C.carrier) (children P b)).sum).real _ = _
  rw [← children_measure, Measure.real_def, Measure.restrict_apply' P.measurableSet_carrier]
  rfl

/-- A list of cubes with no excess mass inside any member has pairwise
almost disjoint carriers. This form also applies to stopped subfamilies. -/
theorem pairwise_aedisjoint_of_mass_bound (cs : List (Cube n))
    (h : ∀ C ∈ cs, (cs.map (fun D => volume.real (C.carrier ∩ D.carrier))).sum ≤
      volume.real C.carrier) :
    cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier) := by
  induction cs with
  | nil => simp
  | cons C cs ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro D hD
      have head := h C (by simp)
      simp only [List.map_cons, List.sum_cons, inter_self] at head
      have hm : volume.real (C.carrier ∩ D.carrier) ∈
          cs.map (fun X => volume.real (C.carrier ∩ X.carrier)) := List.mem_map.mpr ⟨_, hD, rfl⟩
      have hterm := List.single_le_sum (l := cs.map (fun X => volume.real (C.carrier ∩ X.carrier)))
        (by intro a ha; obtain ⟨X, _, rfl⟩ := List.mem_map.mp ha; exact measureReal_nonneg) _ hm
      exact (measureReal_eq_zero_iff (C.volume_ne_top_of_subset inter_subset_left)).mp
        (by linarith [show 0 ≤ volume.real (C.carrier ∩ D.carrier) from measureReal_nonneg])
    · apply ih
      intro D hD
      have htotal := h D (List.mem_cons_of_mem C hD)
      simp only [List.map_cons, List.sum_cons] at htotal
      linarith [show 0 ≤ volume.real (D.carrier ∩ C.carrier) from measureReal_nonneg]

theorem children_aedisjoint (P : Cube n) (b : ℕ+) :
    (children P b).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier) := by
  apply pairwise_aedisjoint_of_mass_bound
  intro C hC
  rw [children_mass, inter_eq_left.mpr (child_subset hC)]

private theorem aedisjoint_unionOf {C : Cube n} (cs : List (Cube n))
    (h : ∀ D ∈ cs, AEDisjoint volume C.carrier D.carrier) :
    AEDisjoint volume C.carrier (unionOf cs) := by
  induction cs with
  | nil => exact AEDisjoint.of_null_right (measure_empty)
  | cons D ds ih =>
    exact (h D (by simp)).union_right
      (ih (fun V hV => h V (List.mem_cons_of_mem D hV)))

private theorem restrict_unionOf {cs : List (Cube n)}
    (h : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    volume.restrict (unionOf cs) = massMeasure cs := by
  induction cs with
  | nil => simp [unionOf, massMeasure]
  | cons C cs ih =>
    have h' := List.pairwise_cons.mp h
    rw [unionOf, Measure.restrict_union₀ (aedisjoint_unionOf cs h'.1)
      (unionOf_measurable cs).nullMeasurableSet, ih h'.2, massMeasure_cons]

/-- Finite additivity over the carriers of almost disjoint closed cubes,
including when the intersecting test set is only outer measurable. -/
theorem mass_union_of_pairwise (X : Set (Fin n → ℝ)) (cs : List (Cube n))
    (h : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    volume.real (X ∩ {x | ∃ C ∈ cs, x ∈ C.carrier}) =
      (cs.map fun C => volume.real (X ∩ C.carrier)).sum := by
  have he : {x | ∃ C ∈ cs, x ∈ C.carrier} = unionOf cs :=
    Set.ext (fun _ => mem_unionOf.symm)
  rw [he, ← massMeasure_real, ← restrict_unionOf h, Measure.real_def,
    Measure.real_def, Measure.restrict_apply' (unionOf_measurable cs)]

/-- The sum of intersections with any almost disjoint list of cubes is
bounded by the available volume in the test set. -/
theorem sum_inter_carrier_le {cs : List (Cube n)} (A : Set (Fin n → ℝ))
    (hA : volume A ≠ ∞)
    (h : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    (cs.map fun D => volume.real (A ∩ D.carrier)).sum ≤ volume.real A := by
  rw [← massMeasure_real, ← restrict_unionOf h, Measure.real_def,
    Measure.restrict_apply' (unionOf_measurable cs)]
  exact measureReal_mono inter_subset_left hA

end CubeJohnNirenberg.AlgorithmC
