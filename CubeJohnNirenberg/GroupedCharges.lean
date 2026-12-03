module

public import CubeJohnNirenberg.GroupedStage
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping
open MeasureTheory Set Finset AlgorithmC
variable {n : ℕ}

private theorem list_sum_zero {X : Type*} {xs : List X} {f : X → ℝ} (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  have heq := List.map_congr_left (l := xs) (f := f) (g := fun _ => (0:ℝ)) h
  rw [heq]
  simp

/-- Distinct selected rectangles have almost disjoint carriers, since each
is tiled by its own sublist of the almost disjoint stopped cubes. -/
theorem group_aedisjoint {old : List (Cube n)} {ts : List (Tile n)}
    (hc : Coherent old ts) (hcov : Covers ts)
    (hd : (ts.map Prod.fst).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    {R S : Rect n} (hr : R ∈ ts.map Prod.snd) (hs : S ∈ ts.map Prod.snd) (hne : R ≠ S) :
    AEDisjoint volume R.carrier S.carrier := by
  classical
  let : Std.Symm (fun C D : Cube n => AEDisjoint volume C.carrier D.carrier) :=
    ⟨fun _ _ h => h.symm⟩
  have htile {t u : Tile n} (ht : t ∈ ts) (hu : u ∈ ts) (htR : t.2 = R) (huS : u.2 = S) :
      volume.real (t.1.carrier ∩ u.1.carrier) = 0 := by
    have hne' : t.1 ≠ u.1 := by
      intro h
      have heq : t.2 = u.2 := (groupOf_eq hd ht).symm.trans
        ((congrArg (groupOf ts) h).trans (groupOf_eq hd hu))
      exact hne (htR.symm.trans (heq.trans huS))
    have hm := hd.forall (List.mem_map.mpr ⟨t,ht,rfl⟩) (List.mem_map.mpr ⟨u,hu,rfl⟩) hne'
    simp [Measure.real_def,hm.eq]
  have hout : volume.real (S.carrier ∩ R.carrier) = 0 := by
    rw [← fiber_mass hc hcov hd hr S.carrier]
    apply list_sum_zero
    intro t ht
    obtain ⟨ht,htR⟩ := List.mem_filter.mp ht
    rw [Set.inter_comm, ← fiber_mass hc hcov hd hs t.1.carrier]
    apply list_sum_zero
    intro u hu
    obtain ⟨hu,huS⟩ := List.mem_filter.mp hu
    exact htile ht hu (of_decide_eq_true htR) (of_decide_eq_true huS)
  have hfin : volume S.carrier ≠ ⊤ := (ENNReal.toReal_pos_iff.mp S.volume_pos).2.ne
  exact AEDisjoint.symm ((measureReal_eq_zero_iff (measure_ne_top_of_subset inter_subset_left hfin)).mp hout)

/-- Sum any rectangle-dependent cost with the physical weights of the
original selected cubes, charging each geometric rectangle once. -/
theorem collapse_group_weights [DecidableEq (Rect n)] {old : List (Cube n)} {ts : List (Tile n)}
    (hc : Coherent old ts) (hcov : Covers ts)
    (hd : (ts.map Prod.fst).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    (cost : Rect n → ℝ) :
    (ts.map fun t => volume.real t.1.carrier * cost t.2).sum =
      ∑ R ∈ (ts.map Prod.snd).toFinset, volume.real R.carrier * cost R := by
  classical
  rw [expand_fibers Prod.snd ts _ (ts.map Prod.snd).toFinset
    (fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))]
  apply Finset.sum_congr rfl
  intro R hR
  let xs := ts.filter fun t => decide (t.2 = R)
  have hv : (xs.map fun t => volume.real t.1.carrier).sum = volume.real R.carrier := by
    simpa only [Set.univ_inter] using fiber_mass hc hcov hd (List.mem_toFinset.mp hR) Set.univ
  change (xs.map _).sum = _
  rw [←hv, ←List.sum_map_mul_right]
  congr 1
  exact List.map_congr_left fun t ht => by
    rw [show t.2 = R from of_decide_eq_true (List.mem_filter.mp ht).2]

end CubeJohnNirenberg.Grouping

namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set Finset Grouping
variable {n : ℕ}

noncomputable def selectedRectangles (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+) :
    Finset (Rect n) := by
  classical
  exact ((kept (refined M B f s)).map (groupRectangle M B f s)).toFinset

theorem mem_selectedRectangles_iff {M : ℝ} {B : Set (Fin n → ℝ)} {f : Family n}
    {s : List ℕ+} {R : Rect n} :
    R ∈ selectedRectangles M B f s ↔
      ∃ V ∈ kept (refined M B f s), groupRectangle M B f s V = R := by
  classical
  simp [selectedRectangles]

private noncomputable def actualTags (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+) :=
  taggedKept (children f.parent f.arity) (listedSet B f) (cutoff M) s [(f.parent,axis f.parent)]

private theorem actual_geometry (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+)
    (hs : (listedChildren B f).Sublist (children f.parent f.arity)) :
    let ts := actualTags M B f s
    ts.map Prod.fst = kept (refined M B f s) ∧
    Coherent (children f.parent f.arity) ts ∧ Covers ts ∧
    (ts.map Prod.fst).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier) := by
  let old := children f.parent f.arity
  let init : List (Tile n) := [(f.parent, axis f.parent)]
  have hci : Coherent old init := by
    intro t ht; obtain rfl := List.mem_singleton.mp ht; exact compatible_self _ _
  have hci' : Covers init := by
    intro t ht x hx; obtain rfl := List.mem_singleton.mp ht
    exact ⟨_, List.mem_singleton_self _, rfl, hx⟩
  have hp := taggedKept_eq_stopped hs.subset ((children_aedisjoint _ _).sublist hs) (cutoff M) s hci
  have eq : (actualTags M B f s).map Prod.fst = kept (refined M B f s) := hp
  obtain ⟨hc,hcov⟩ := taggedKept_geometry old (listedSet B f) (cutoff M) s hci hci'
  exact ⟨eq,hc,hcov,eq ▸ kept_aedisjoint _ _ _ (by simp : [f.parent].Pairwise _)⟩

private theorem map_actual_groups (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+)
    (hs : (listedChildren B f).Sublist (children f.parent f.arity)) :
    (kept (refined M B f s)).map (groupRectangle M B f s) = (actualTags M B f s).map Prod.snd := by
  obtain ⟨hp,_,_,hd⟩ := actual_geometry M B f s hs
  rw [←hp,List.map_map]
  exact List.map_congr_left fun t ht => groupOf_eq hd ht

theorem selected_square_fibers (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+)
    (hs : (listedChildren B f).Sublist (children f.parent f.arity)) (cost : Rect n → ℝ) :
    ((kept (refined M B f s)).map fun V => volume.real V.carrier * cost (groupRectangle M B f s V)).sum =
      ∑ R ∈ selectedRectangles M B f s, volume.real R.carrier * cost R := by
  classical
  obtain ⟨hp,hc,hcov,hd⟩ := actual_geometry M B f s hs
  rw [selectedRectangles,map_actual_groups M B f s hs,←hp,List.map_map,←collapse_group_weights hc hcov hd cost]
  congr 1
  exact List.map_congr_left fun t ht => congrArg (fun R => volume.real t.1.carrier * cost R) (groupOf_eq hd ht)

theorem selectedRectangles_disjoint (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+)
    (hs : (listedChildren B f).Sublist (children f.parent f.arity)) :
    ∀ R ∈ selectedRectangles M B f s, ∀ S ∈ selectedRectangles M B f s, R ≠ S →
      AEDisjoint volume (Rect.carrier R) (Rect.carrier S) := by
  classical
  obtain ⟨_,hc,hcov,hd⟩ := actual_geometry M B f s hs
  rw [selectedRectangles,map_actual_groups M B f s hs]
  exact fun _ hr _ hu hne => group_aedisjoint hc hcov hd (List.mem_toFinset.mp hr)
    (List.mem_toFinset.mp hu) hne

end CubeJohnNirenberg.AlgorithmC
