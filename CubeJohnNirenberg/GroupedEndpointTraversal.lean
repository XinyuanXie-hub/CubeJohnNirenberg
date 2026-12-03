module

public import CubeJohnNirenberg.GroupedEndpoints
public import CubeJohnNirenberg.FineBoxes
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping
open MeasureTheory Set AlgorithmC AlgorithmC.Endpoint
variable {n : ℕ}

private theorem child_at_next {P C V : Cube n} {pre : List ℕ+} {q : ℕ+}
    (hC : C ∈ fullGrid P pre) (hV : V ∈ children C q) : V ∈ fullGrid P (pre++[q]) := by
  induction pre generalizing P with
  | nil =>
    obtain rfl : C = P := by simpa [fullGrid] using hC
    simpa [fullGrid] using hV
  | cons b bs ih =>
    obtain ⟨A,hA,hC⟩ := List.mem_flatMap.mp hC
    exact List.mem_flatMap.mpr ⟨A,hA,ih hC⟩

private theorem tagged_endpoints {Q P : Cube n} {b : ℕ+} {i : ℕ} {s : List ℕ+}
    (hb : b.val = arity i) (hx : ∀ j, OnGrid i (coord Q j (P.lower j)))
    (hw : P.side/Q.side = mesh i) (A : Set (Fin n → ℝ)) (h : ℝ)
    (pre rest : List ℕ+) (hs : s = pre ++ rest) (ps : List (Tile n))
    (hc : Coherent (children P b) ps)
    (hp : ∀ t ∈ ps, t.1 ∈ fullGrid P pre ∧
      EndpointsIn Q (groupedEndpoints i s) t.2 ∧ ∀ j, (t.2 j).Within (axis P j)) :
    ∀ t ∈ taggedKept (children P b) A h rest ps,
      EndpointsIn Q (groupedEndpoints i s) t.2 ∧ ∀ j, (t.2 j).Within (axis P j) := by
  induction rest generalizing ps pre with
  | nil => simp [taggedKept]
  | cons q rest ih =>
    let nx := nextTiles (children P b) q ps
    let test := fun t : Tile n => decide (h ≤ Rect.density A t.2)
    have hnext : ∀ t ∈ nx, t.1 ∈ fullGrid P (pre++[q]) ∧
        EndpointsIn Q (groupedEndpoints i s) t.2 ∧ ∀ j, (t.2 j).Within (axis P j) := by
      intro t ht
      obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp ht
      obtain ⟨hgrid,hep,hwithin⟩ := hp u hu
      refine ⟨child_at_next hgrid hV, groupStep_endpoints hs hb hx hw hgrid hV (hc u hu) hep, ?_⟩
      intro j
      by_cases hf : Frozen (children P b) j (u.2 j)
      · simpa only [groupStep,hf,↓reduceIte] using hwithin j
      · simpa only [groupStep,hf,↓reduceIte] using
          ((axis_within (child_subset hV) j).trans (hc u hu j).1).trans (hwithin j)
    have tail := ih (pre := pre++[q]) (by simpa [List.append_assoc] using hs)
      (ps:=nx.filter (not ∘ test)) (fun t ht => nextTiles_coherent hc q t (List.mem_filter.mp ht).1)
      (fun t ht => hnext t (List.mem_filter.mp ht).1)
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact (hnext _ (List.mem_filter.mp ht).1).2
    · exact tail t ht

/-- All endpoints of an actual selected group are marked by the normalized
grouped partition, and each coordinate lies inside its cyclic parent. -/
theorem selectedGroup_endpoints {Q P V : Cube n} {i : ℕ} (hP : P ∈ fullGrid Q (cycleSchedule i))
    {b : ℕ+} (hb : b.val = arity i) {cs : List (Cube n)} (hc : cs.Sublist (children P b))
    (h : ℝ) (s : List ℕ+)
    (hV : V ∈ kept (stoppedFamilies {x | ∃ C ∈ cs, x ∈ C.carrier} h s [P])) :
    let R := selectedGroup (children P b) cs h s P V
    EndpointsIn Q (groupedEndpoints i s) R ∧ ∀ j, (R j).Within (axis P j) := by
  classical
  let old := children P b
  let A : Set (Fin n → ℝ) := {x | ∃ C ∈ cs, x ∈ C.carrier}
  let ts := taggedKept old A h s [(P,axis P)]
  have hco : Coherent old [(P,axis P)] := by
    intro t ht; obtain rfl := List.mem_singleton.mp ht; exact compatible_self _ _
  have hpmap : ts.map Prod.fst = kept (stoppedFamilies A h s [P]) :=
    taggedKept_eq_stopped hc.subset ((children_aedisjoint P b).sublist hc) h s hco
  have hd : (ts.map Prod.fst).Pairwise (fun C W => AEDisjoint volume C.carrier W.carrier) := by
    rw [hpmap]
    exact kept_aedisjoint A h s (by simp)
  have hgrid := cyclic_endpoints (D:=i) (le_refl _) hP
  have hw : P.side / Q.side = mesh i := by
    obtain ⟨a,rfl⟩ := exists_coarse_of_mem_cyclic hP
    have hs := Q.side_pos.ne'
    have hd' := (Nat.cast_pos.mpr (denominator_pos i) : 0 < (denominator i:ℝ)).ne'
    change Q.side/(denominator i:ℝ)/Q.side = 1/(denominator i:ℝ)
    field_simp
  have htag : V ∈ ts.map Prod.fst := hpmap ▸ hV
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htag
  change EndpointsIn _ _ (groupOf ts t.1) ∧ ∀ j, (groupOf ts t.1 j).Within (axis P j)
  rw [groupOf_eq hd ht]
  apply tagged_endpoints hb (fun j => (hgrid j).1) hw A h [] s rfl [(P,axis P)] hco _ t ht
  intro u hu; obtain rfl := List.mem_singleton.mp hu
  exact ⟨by simp [fullGrid], fun j => ⟨Or.inl (hgrid j).1, Or.inl (hgrid j).2⟩,
    fun _ => ⟨le_rfl,le_rfl⟩⟩

/-- The complete grouped partition lies on the common final grid. -/
theorem groupedEndpoints_onGrid {i K D : ℕ} {s : List ℕ+}
    (hs : s ∈ refinementSequences (primes[i%4]!) K) (hD : i+4*s.length ≤ D) {y : ℝ}
    (hy : y ∈ groupedEndpoints i s) : OnGrid D y := by
  rcases hy with h|h
  · exact onGrid_mono (by omega) h
  · obtain ⟨k,hk,_,_,_,_,_,_,hg,_⟩ := grouped_grid hs h
    have := (Finset.mem_Icc.mp hk).2
    exact onGrid_mono (by omega) hg

end CubeJohnNirenberg.Grouping

namespace CubeJohnNirenberg.AlgorithmC
open Grouping Endpoint
variable {n : ℕ}

theorem groupRectangle_endpoints {M h : ℝ} {H B : Set (Fin n → ℝ)} {Q P V : Cube n}
    {i : ℕ} (hp : P ∈ primaryParents H h Q i) (s : List ℕ+)
    (hV : V ∈ kept (refined M B (primaryFamily H h i P) s)) :
    let R := groupRectangle M B (primaryFamily H h i P) s V
    EndpointsIn Q (groupedEndpoints i s) R ∧ ∀ j, (R j).Within (axis P j) := by
  have hP : P ∈ fullGrid Q (cycleSchedule i) :=
    (mem_fullGrid_iff _).mpr (primaryParent_address hp)
  have hc : (listedChildren B (primaryFamily H h i P)).Sublist (children P (primaryArity i)) := by
    apply List.filter_sublist.trans
    simp only [primaryFamily,List.partition_eq_filter_filter]
    exact List.filter_sublist
  exact selectedGroup_endpoints hP (b:=primaryArity i) rfl hc _ _ hV


/-- A common final cyclic grid resolves every coordinate of every selected
rectangle, including those whose terminal cube stopped before round K. -/
theorem groupRectangle_geometry {M h : ℝ} {H B : Set (Fin n → ℝ)} {Q P V : Cube n}
    {i K D : ℕ} (hp : P ∈ primaryParents H h Q i) {s : List ℕ+}
    (hs : s ∈ refinementSequences (primaryArity i) K) (hD : i+4*s.length ≤ D)
    (hV : V ∈ kept (refined M B (primaryFamily H h i P) s)) :
    let R := groupRectangle M B (primaryFamily H h i P) s V
    EndpointsIn Q (groupedEndpoints i s) R ∧ GridEndpoints Q D R ∧ R.carrier ⊆ P.carrier := by
  obtain ⟨he, hw⟩ := groupRectangle_endpoints hp s hV
  exact ⟨he, fun j => ⟨groupedEndpoints_onGrid hs hD (he j).1, groupedEndpoints_onGrid hs hD (he j).2⟩,
    fun x hx => ⟨fun j => (hw j).1.trans (hx.1 j), fun j => (hx.2 j).trans (hw j).2⟩⟩

end CubeJohnNirenberg.AlgorithmC
