module

public import CubeJohnNirenberg.StageSearch
public import CubeJohnNirenberg.Boundary
public import CubeJohnNirenberg.CubeSubdivision
public import CubeJohnNirenberg.GridApproximation
public import CubeJohnNirenberg.BoundaryStrip
public import CubeJohnNirenberg.CubeMeasure
public import CubeJohnNirenberg.Selection
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC

open MeasureTheory Set
variable {n : ℕ}

/-- Cubes whose branches have crossed the stopping threshold, in search order. -/
def kept (families : List (Family n)) : List (Cube n) :=
  families.flatMap Family.kept

/-- Leaves still below threshold after the available rounds. Together with the
kept cubes they account for the entire initial mass. -/
noncomputable def remainder (A : Set (Fin n → ℝ)) (h : ℝ) :
    List ℕ+ → List (Cube n) → List (Cube n)
  | [], parents => parents
  | b :: bs, parents =>
    remainder A h bs (parents.flatMap fun P =>
      ((children P b).partition fun C => decide (h ≤ density A C)).2)

theorem sum_split {X : Type*} (p : X → Bool) (w : X → ℝ) (xs : List X) :
    (((xs.partition p).1).map w).sum + (((xs.partition p).2).map w).sum = (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp] at ih ⊢ <;> linarith

theorem sum_mapped_flatMap {X Y : Type*} (f : X → List Y) (w : Y → ℝ) (xs : List X) :
    ((xs.flatMap f).map w).sum = (xs.map fun x => ((f x).map w).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Stopping preserves every weight additive under subdivision. This accounts
for each branch exactly once without imposing measurability on the cut used
by the algorithm. -/
theorem conserve_mass (A : Set (Fin n → ℝ)) (h : ℝ) (w : Cube n → ℝ)
    (hw : ∀ (P : Cube n) (b : ℕ+), ((children P b).map w).sum = w P)
    (schedule : List ℕ+) (parents : List (Cube n)) :
    ((kept (stoppedFamilies A h schedule parents)).map w).sum +
    ((remainder A h schedule parents).map w).sum = (parents.map w).sum := by
  induction schedule generalizing parents with
  | nil => simp [kept, stoppedFamilies, remainder]
  | cons b bs ih =>
    let cut := fun P : Cube n => (children P b).partition fun C => decide (h ≤ density A C)
    let live := parents.flatMap fun P => (cut P).2
    have split : ((parents.flatMap fun P => (cut P).1).map w).sum +
        (live.map w).sum = (parents.map w).sum := by
      dsimp only [live]
      induction parents with
      | nil => simp
      | cons P ps ih' =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hp := (sum_split (fun C => decide (h ≤ density A C)) w (children P b)).trans (hw P b)
        change (((cut P).1).map w).sum + (((cut P).2).map w).sum = w P at hp
        linarith
    have htail := ih live
    simp only [stoppedFamilies, kept, List.flatMap_append, List.map_append,
      List.sum_append, remainder, List.flatMap_map, List.map_map, Function.comp_def]
    change ((parents.flatMap fun P => (cut P).1).map w).sum +
        ((kept (stoppedFamilies A h bs live)).map w).sum +
        ((remainder A h bs live).map w).sum = (parents.map w).sum
    linarith

/-- Total mass of A in a list, counting the cells with their multiplicities. -/
noncomputable def cellMassSum (A : Set (Fin n → ℝ)) (cs : List (Cube n)) : ℝ :=
  (cs.map fun C => volume.real (A ∩ C.carrier)).sum

theorem cellMassSum_nonneg (A : Set (Fin n → ℝ)) (cs : List (Cube n)) :
    0 ≤ cellMassSum A cs := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨C, _, rfl⟩ := List.mem_map.mp ha
  exact measureReal_nonneg

theorem conserve_set_mass (A X : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+) (ps : List (Cube n)) :
    cellMassSum X (kept (stoppedFamilies A h bs ps)) + cellMassSum X (remainder A h bs ps) =
      cellMassSum X ps :=
  conserve_mass A h _ (fun P b => children_mass P b X) bs ps

theorem remainder_mass_le (A X : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+) (ps : List (Cube n)) :
    cellMassSum X (remainder A h bs ps) ≤ cellMassSum X ps := by
  linarith [conserve_set_mass A X h bs ps,
    cellMassSum_nonneg X (kept (stoppedFamilies A h bs ps))]

theorem kept_mass_le (A X : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+) (ps : List (Cube n)) :
    cellMassSum X (kept (stoppedFamilies A h bs ps)) ≤ cellMassSum X ps := by
  linarith [conserve_set_mass A X h bs ps, cellMassSum_nonneg X (remainder A h bs ps)]

theorem remainder_in_fullGrid {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {C : Cube n} (hC : C ∈ remainder A h bs parents) :
    ∃ P ∈ parents, C ∈ fullGrid P bs := by
  induction bs generalizing parents with
  | nil => exact ⟨C, hC, by simp [fullGrid]⟩
  | cons b bs ih =>
    obtain ⟨V, hV, hvC⟩ := ih hC
    obtain ⟨P, hP, hV⟩ := List.mem_flatMap.mp hV
    exact ⟨P, hP, List.mem_flatMap.mpr ⟨V, (by simpa using hV : V ∈ children P b ∧ _).1, hvC⟩⟩

theorem remainder_below {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {C : Cube n} (hbs : bs ≠ []) (hC : C ∈ remainder A h bs parents) :
    density A C < h := by
  induction bs generalizing parents with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil =>
      obtain ⟨P, _, hc⟩ := List.mem_flatMap.mp hC
      simpa using (show ¬h ≤ density A C from (by simpa using hc : C ∈ children P b ∧ _).2)
    | cons d ds => exact ih (by simp) hC

theorem kept_above {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {C : Cube n} (hC : C ∈ kept (stoppedFamilies A h bs parents)) :
    h ≤ density A C := by
  induction bs generalizing parents with
  | nil => simp [kept, stoppedFamilies] at hC
  | cons b bs ih =>
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp hC
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨_, hd, rfl⟩ := List.mem_map.mp hf
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp hd
      exact (by simpa using hc : C ∈ children P b ∧ h ≤ density A C).2
    · exact ih (List.mem_flatMap.mpr ⟨f, hf, hc⟩)

/-- All sufficiently fine stopping searches capture at least 15/16 of E.
The scale is obtained from regularity of the original input set. -/
theorem primary_captured_mass {Q : Cube n} {E : Set (Fin n → ℝ)}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier) (hpos : 0 < volume.real E) :
    ∃ δ > 0, ∀ (H : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+),
      E ⊆ H → h ≤ 1 / 2 → bs ≠ [] → (∀ C ∈ fullGrid Q bs, C.side < δ) →
      15 / 16 * volume.real E ≤ cellMassSum E (kept (stoppedFamilies H h bs [Q])) := by
  obtain ⟨δ, B, hδ, hBQ, _, hB, hcell⟩ := Selection.fine_cube_loss_set hE hEQ hpos
  refine ⟨δ, hδ, ?_⟩
  intro H h bs hEH hh hbs hmesh
  have loss : cellMassSum E (remainder H h bs [Q]) ≤ cellMassSum B (remainder H h bs [Q]) := by
    apply List.sum_le_sum
    intro C hC
    obtain ⟨P, hP, hCfull⟩ := remainder_in_fullGrid hC
    obtain rfl : P = Q := by simpa using hP
    exact hcell C (fullGrid_cell_subset hCfull) (hmesh C hCfull)
      (((density_mono C hEH).trans (remainder_below hbs hC).le).trans hh)
  have remBound := remainder_mass_le H B h bs [Q]
  have tot := conserve_set_mass H E h bs [Q]
  simp only [cellMassSum, List.map_singleton, List.sum_singleton, inter_eq_left.mpr hEQ,
    inter_eq_left.mpr hBQ] at remBound tot loss ⊢
  linarith

/-- The cyclic mesh provides a finite nonempty search with the captured mass bound. -/
theorem exists_primary_captured_mass {Q : Cube n} {E H : Set (Fin n → ℝ)} {h : ℝ}
    (hE : NullMeasurableSet E volume) (hEQ : E ⊆ Q.carrier) (hpos : 0 < volume.real E)
    (hEH : E ⊆ H) (hh : h ≤ 1 / 2) :
    ∃ k : ℕ, 0 < k ∧ 15 / 16 * volume.real E ≤
      cellMassSum E (kept (stoppedFamilies H h (cycleSchedule k) [Q])) := by
  obtain ⟨δ, hδ, hm⟩ := primary_captured_mass hE hEQ hpos
  obtain ⟨k, hk⟩ := exists_cyclic_mesh_lt Q (lt_min hδ Q.side_pos)
  have kpos : 0 < k := by
    by_contra! hz
    obtain rfl : k = 0 := by omega
    have bad := hk Q (by simp [fullGrid, cycleSchedule])
    exact (not_lt_of_ge (min_le_right _ _)) bad
  refine ⟨k, kpos, hm H h _ hEH hh ?_ (fun C hc => (hk C hc).trans_le (min_le_left ..))⟩
  simpa [cycleSchedule] using kpos.ne'

end CubeJohnNirenberg.AlgorithmC
