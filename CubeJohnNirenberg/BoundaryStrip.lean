module

public import CubeJohnNirenberg.CubeSubdivision
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CubeJohnNirenberg

open MeasureTheory Set

variable {n : ℕ}

/-- The closed coordinate box at absolute distance at least h from each face. -/
def Cube.eroded (C : Cube n) (h : ℝ) : Set (Fin n → ℝ) :=
  Icc (fun i => C.lower i + h) (fun i => C.lower i + C.side - h)

theorem Cube.eroded_subset {C : Cube n} {h : ℝ} (hh : 0 ≤ h) :
    C.eroded h ⊆ C.carrier := by
  intro x hx
  exact ⟨fun i => (le_add_of_nonneg_right hh).trans (hx.1 i),
    fun i => (hx.2 i).trans (sub_le_self _ hh)⟩

/-- Every small cube through a point of the eroded region is contained in C,
regardless of the grid from which it came. -/
theorem Cube.subset_of_mem_eroded {V C : Cube n} {x : Fin n → ℝ} {h : ℝ}
    (hx : x ∈ C.eroded h) (hV : x ∈ V.carrier) (hv : V.side ≤ h) :
    V.carrier ⊆ C.carrier := by
  intro y hy
  constructor
  · intro i
    have h1 : C.lower i + h ≤ x i := hx.1 i
    have h2 : x i ≤ V.lower i + V.side := hV.2 i
    linarith only [h1, h2, hv, hy.1 i]
  · intro i
    have h1 : x i ≤ C.lower i + C.side - h := hx.2 i
    have h2 : V.lower i ≤ x i := hV.1 i
    have h3 : y i ≤ V.lower i + V.side := hy.2 i
    change y i ≤ C.lower i + C.side
    linarith

/-- The boundary strip of relative width δ has at most 2nδ times the
volume of the cube. The estimate also covers δ greater than one half. -/
theorem Cube.volumeReal_boundaryStrip_le (C : Cube n) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (C.carrier \ C.eroded (δ * C.side)) ≤
      2 * (n : ℝ) * δ * volume.real C.carrier := by
  by_cases hn : n = 0
  · subst n
    have eq : C.eroded (δ * C.side) = C.carrier := by
      ext x
      constructor <;> intro _ <;> exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    simp [eq]
  have he : C.eroded (δ * C.side) ⊆ C.carrier :=
    Cube.eroded_subset (mul_nonneg hδ C.side_pos.le)
  by_cases hsmall : 2 * δ ≤ 1
  · have hw : 0 ≤ 1 - 2 * δ := by linarith
    have hbox : (fun i => C.lower i + δ * C.side) ≤
        (fun i => C.lower i + C.side - δ * C.side) := by
      intro i
      nlinarith [mul_nonneg hw C.side_pos.le]
    have hvol : volume.real (C.eroded (δ * C.side)) = (C.side * (1 - 2 * δ)) ^ n := by
      rw [Cube.eroded, Measure.real_def, Real.volume_Icc_pi_toReal hbox]
      have hwidth (i : Fin n) : C.lower i + C.side - δ * C.side - (C.lower i + δ * C.side) =
          C.side * (1 - 2 * δ) := by ring
      simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [measureReal_sdiff he (show MeasurableSet (C.eroded _) from measurableSet_Icc)
      C.volume_carrier_ne_top, C.volumeReal_carrier, hvol, mul_pow]
    have hbern := one_add_mul_le_pow (a := -(2 * δ)) (by linarith) n
    rw [← sub_eq_add_neg] at hbern
    nlinarith only [mul_le_mul_of_nonneg_left hbern (pow_nonneg C.side_pos.le n)]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have fac : 1 ≤ 2 * (n : ℝ) * δ := by nlinarith [mul_le_mul_of_nonneg_right h1 hδ]
    exact (measureReal_mono sdiff_subset C.volume_carrier_ne_top).trans
      (le_mul_of_one_le_left measureReal_nonneg fac)


/-- The union of the relative boundary strips of the listed cells. -/
def shellUnion (cells : List (Cube n)) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ C ∈ cells, x ∈ C.carrier \ C.eroded (δ * C.side)}

private theorem shellUnion_cons (C : Cube n) (cs : List (Cube n)) (δ : ℝ) :
    shellUnion (C :: cs) δ = (C.carrier \ C.eroded (δ * C.side)) ∪ shellUnion cs δ := by
  ext x
  simp [shellUnion]

theorem measurableSet_shellUnion (cs : List (Cube n)) (δ : ℝ) :
    MeasurableSet (shellUnion cs δ) := by
  induction cs with
  | nil => simp [shellUnion]
  | cons C cs ih => exact shellUnion_cons C cs δ ▸
      ((C.measurableSet_carrier.diff (show MeasurableSet (C.eroded _) from measurableSet_Icc)).union ih)

/-- Union bound over all listed children, without requiring disjointness. -/
theorem volumeReal_shellUnion_le (cells : List (Cube n)) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (shellUnion cells δ) ≤
      2 * n * δ * (cells.map fun C => volume.real C.carrier).sum := by
  induction cells with
  | nil => simp [shellUnion]
  | cons C cs ih =>
    rw [shellUnion_cons, List.map_cons, List.sum_cons, mul_add]
    exact (measureReal_union_le _ _).trans (add_le_add (C.volumeReal_boundaryStrip_le hδ) ih)

/-- Any cell below a threshold no larger than one can meet the listed set
only in a boundary strip, as soon as its side is within the target mesh. -/
theorem unfinished_inter_subset_shellUnion (cells : List (Cube n)) {D : Set (Fin n → ℝ)}
    {V : Cube n} {δ h : ℝ} (hD : ∀ x, x ∈ D ↔ ∃ C ∈ cells, x ∈ C.carrier)
    (hsize : ∀ C ∈ cells, V.side ≤ δ * C.side) (hV : density D V < h) (hh : h ≤ 1) :
    D ∩ V.carrier ⊆ shellUnion cells δ := by
  intro x hx
  obtain ⟨C, hC, hxC⟩ := (hD x).mp hx.1
  refine ⟨C, hC, hxC, fun hcore => ?_⟩
  have hVC := Cube.subset_of_mem_eroded hcore hx.2 (hsize C hC)
  have hin : V.carrier ⊆ D := fun y hy => (hD y).mpr ⟨C, hC, hVC hy⟩
  have hd : density D V = 1 := by
    rw [density, Set.inter_eq_self_of_subset_right hin, div_self V.volumeReal_carrier_pos.ne']
  linarith

namespace AlgorithmC

theorem fullGrid_cell_subset {P W : Cube n} {bs : List ℕ+} (hw : W ∈ fullGrid P bs) :
    W.carrier ⊆ P.carrier := by
  induction bs generalizing P with
  | nil =>
    obtain rfl : W = P := by simpa [fullGrid] using hw
    exact Subset.rfl
  | cons b bs ih =>
    obtain ⟨C, hc, hw⟩ := List.mem_flatMap.mp hw
    exact (ih hw).trans (child_subset hc)

/-- A full-depth leaf is contained in a genuinely retained ancestor, or has
density below the stopping threshold itself. -/
theorem fullGrid_kept_or_below (A : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+)
    (parents : List (Cube n)) {P W : Cube n} (hpar : P ∈ parents)
    (hstart : density A P < h) (hw : W ∈ fullGrid P bs) :
    (∃ f ∈ stoppedFamilies A h bs parents, ∃ C ∈ f.kept, W.carrier ⊆ C.carrier) ∨
      density A W < h := by
  induction bs generalizing parents P with
  | nil =>
    obtain rfl : W = P := by simpa [fullGrid] using hw
    exact Or.inr hstart
  | cons b bs ih =>
    obtain ⟨C, hc, hw⟩ := List.mem_flatMap.mp hw
    let divided := parents.map fun P =>
      (P, (children P b).partition fun C => decide (h ≤ density A C))
    let current := divided.map fun (P, kept, _) => (⟨P, b, kept⟩ : Family n)
    let below := divided.flatMap fun (_, _, pending) => pending
    change (∃ f ∈ current ++ stoppedFamilies A h bs below, ∃ C ∈ f.kept, W.carrier ⊆ C.carrier) ∨ _
    have hdiv : (P, (children P b).partition fun C => decide (h ≤ density A C)) ∈ divided :=
      List.mem_map.mpr ⟨P, hpar, rfl⟩
    by_cases hg : h ≤ density A C
    · left
      let batch : Family n := ⟨P, b, ((children P b).partition fun C => decide (h ≤ density A C)).1⟩
      refine ⟨batch, List.mem_append_left _ (List.mem_map.mpr ⟨_, hdiv, rfl⟩),
        C, ?_, fullGrid_cell_subset hw⟩
      simp [batch, hc, hg]
    · have hc' : C ∈ below := List.mem_flatMap.mpr ⟨_, hdiv, by simpa [hg] using hc⟩
      rcases ih below hc' (lt_of_not_ge hg) hw with hh | hh
      · obtain ⟨f, hf, U, hU, hsub⟩ := hh
        exact Or.inl ⟨f, List.mem_append_right _ hf, U, hU, hsub⟩
      · exact Or.inr hh

/-- Every missed point of the listed set lies in one of the boundary strips. -/
theorem refined_misses_only_strip (P : Cube n) (cells : List (Cube n))
    (D : Set (Fin n → ℝ)) {h δ : ℝ} (bs : List ℕ+)
    (hD : ∀ x, x ∈ D ↔ ∃ C ∈ cells, x ∈ C.carrier) (hDP : D ⊆ P.carrier)
    (hstart : density D P < h) (hh : h ≤ 1) (hb : ∀ b ∈ bs, 2 ≤ b.val)
    (hmesh : ∀ C ∈ cells, P.side * (1/2 : ℝ)^bs.length ≤ δ * C.side) :
    D \ {x | ∃ f ∈ stoppedFamilies D h bs [P], ∃ C ∈ f.kept, x ∈ C.carrier}
      ⊆ shellUnion cells δ := by
  intro x hx
  obtain ⟨V, hv, hxV⟩ := fullGrid_cover bs (hDP hx.1)
  rcases fullGrid_kept_or_below D h bs [P] (List.mem_singleton_self P) hstart hv with hh' | hV
  · obtain ⟨f, hf, C, hc, hsub⟩ := hh'
    exact False.elim (hx.2 ⟨f, hf, C, hc, hsub hxV⟩)
  · exact unfinished_inter_subset_shellUnion cells hD
      (fun C hC => (fullGrid_side_bound hb hv).trans (hmesh C hC)) hV hh ⟨hx.1, hxV⟩

end AlgorithmC
end CubeJohnNirenberg
