module

public import CubeJohnNirenberg.RectangleGeometry
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping

open MeasureTheory Set Finset
variable {n : ℕ}

open AlgorithmC

abbrev Tile (n : ℕ) := Cube n × Rect n

def Coherent (old : List (Cube n)) (tiles : List (Tile n)) : Prop :=
  ∀ t ∈ tiles, Compatible old t.1 t.2

/-- Every recorded rectangle is covered by its own tiles. -/
def Covers (tiles : List (Tile n)) : Prop :=
  ∀ t ∈ tiles, ∀ x ∈ Rect.carrier t.2, ∃ u ∈ tiles, u.2 = t.2 ∧ x ∈ u.1.carrier

noncomputable def nextTiles (old : List (Cube n)) (b : ℕ+) (parents : List (Tile n)) :
    List (Tile n) :=
  parents.flatMap fun t => (children t.1 b).map fun V => (V, groupStep old t.2 V)

theorem nextTiles_coherent {old : List (Cube n)} {parents : List (Tile n)}
    (hp : Coherent old parents) (b : ℕ+) : Coherent old (nextTiles old b parents) := by
  intro t ht
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp ht
  exact groupStep_compatible (hp u hu) (child_subset hV)

private theorem step_subset {old : List (Cube n)} {R : Rect n} {P V : Cube n}
    (hp : Compatible old P R) (hVP : V.carrier ⊆ P.carrier) :
    Rect.carrier (groupStep old R V) ⊆ Rect.carrier R := by
  classical
  intro x hx
  have hs (i : Fin n) : (groupStep old R V i).Within (R i) := by
    by_cases h : Frozen old i (R i)
    · simp only [groupStep, h, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
    · simp only [groupStep, h, ↓reduceIte]; exact (axis_within hVP i).trans (hp i).1
  exact ⟨fun i => (hs i).1.trans (hx.1 i), fun i => (hx.2 i).trans (hs i).2⟩

private theorem axis_address_congr {P Q : Cube n} {b : ℕ+} {a v : Fin n → ℕ} {i : Fin n}
    (heq : axis P i = axis Q i) (ha : a i = v i) :
    axis (regularCell P b a) i = axis (regularCell Q b v) i := by
  have hlo : P.lower i = Q.lower i := congrArg Interval.lo heq
  have hhi : P.lower i + P.side = Q.lower i + Q.side := congrArg Interval.hi heq
  have hs : P.side = Q.side := by linarith
  simp [regularCell, axis, hlo, hs, ha]

/-- Coordinates in the mixed child address come from the target cell on
active axes and from a cell covering x on frozen axes. -/
private theorem child_in_group {old : List (Cube n)} {R : Rect n} {P Q V : Cube n} {b : ℕ+}
    (hp : Compatible old P R) (hq : Compatible old Q R)
    (hv : V ∈ children P b) {x : Fin n → ℝ}
    (hxR : x ∈ Rect.carrier (groupStep old R V)) (hxQ : x ∈ Q.carrier) :
    ∃ W ∈ children Q b, groupStep old R W = groupStep old R V ∧ x ∈ W.carrier := by
  classical
  obtain ⟨v, rfl⟩ := mem_children_iff.mp hv
  obtain ⟨X, hX, hxX⟩ := children_cover Q b hxQ
  obtain ⟨a, rfl⟩ := mem_children_iff.mp hX
  let z (i : Fin n) := if Frozen old i (R i) then a i else v i
  let W := regularCell Q b (fun i => (z i).val)
  let V := regularCell P b (fun i => (v i).val)
  let X := regularCell Q b (fun i => (a i).val)
  have hon (i : Fin n) (h : ¬Frozen old i (R i)) : axis W i = axis V i :=
    axis_address_congr (((hq i).2.resolve_right h).trans ((hp i).2.resolve_right h).symm)
      (by simp [z,h])
  have hoff (i : Fin n) (h : Frozen old i (R i)) : axis W i = axis X i :=
    axis_address_congr rfl (by simp [z,h])
  refine ⟨W, mem_children_iff.mpr ⟨z,rfl⟩, ?_, ?_⟩
  · funext i
    by_cases h : Frozen old i (R i) <;> simp only [groupStep, h, ↓reduceIte]
    exact hon i h
  · have hbounds (i : Fin n) : (axis W i).lo ≤ x i ∧ x i ≤ (axis W i).hi := by
      by_cases h : Frozen old i (R i)
      · rw [hoff i h]; exact ⟨hxX.1 i, hxX.2 i⟩
      · rw [hon i h]
        have hh : ((groupStep old R V i).lo ≤ x i ∧ x i ≤ (groupStep old R V i).hi) :=
          ⟨hxR.1 i, hxR.2 i⟩
        simpa only [groupStep, h, ↓reduceIte] using hh
    exact ⟨fun i => (hbounds i).1, fun i => (hbounds i).2⟩

theorem nextTiles_covers {old : List (Cube n)} {parents : List (Tile n)}
    (hp : Coherent old parents) (hcov : Covers parents) (b : ℕ+) :
    Covers (nextTiles old b parents) := by
  intro t ht x hx
  obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨V, hV, rfl⟩ := List.mem_map.mp ht
  have hxu := step_subset (hp u hu) (child_subset hV) hx
  obtain ⟨w, hw, hwu, hxw⟩ := hcov u hu x hxu
  have hcomp : Compatible old w.1 u.2 := hwu ▸ hp w hw
  obtain ⟨W, hW, heq, hxW⟩ := child_in_group (hp u hu) hcomp hV hx hxw
  exact ⟨(W, groupStep old w.2 W), List.mem_flatMap.mpr
    ⟨w, hw, List.mem_map.mpr ⟨W, hW, rfl⟩⟩, hwu ▸ heq, hxW⟩

private theorem covers_filter {xs : List (Tile n)} (hxs : Covers xs) (p : Rect n → Bool) :
    Covers (xs.filter fun t => p t.2) := by
  intro t ht x hx
  obtain ⟨ht, hpt⟩ := List.mem_filter.mp ht
  obtain ⟨u, hu, heq, hxu⟩ := hxs t ht x hx
  exact ⟨u, List.mem_filter.mpr ⟨hu, heq ▸ hpt⟩, heq, hxu⟩

private theorem covers_append {xs ys : List (Tile n)} (hx : Covers xs) (hy : Covers ys) :
    Covers (xs ++ ys) := by
  intro t ht x hxt
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨u,hu,he,hxu⟩ := hx t h x hxt
    exact ⟨u,List.mem_append_left _ hu,he,hxu⟩
  · obtain ⟨u,hu,he,hxu⟩ := hy t h x hxt
    exact ⟨u,List.mem_append_right _ hu,he,hxu⟩

noncomputable def taggedKept (old : List (Cube n)) (D : Set (Fin n → ℝ)) (h : ℝ) :
    List ℕ+ → List (Tile n) → List (Tile n)
  | [], _ => []
  | b :: bs, parents =>
    let next := nextTiles old b parents
    let hit := fun t : Tile n => decide (h ≤ Rect.density D t.2)
    next.filter hit ++ taggedKept old D h bs (next.filter (not ∘ hit))

theorem taggedKept_geometry (old : List (Cube n)) (D : Set (Fin n → ℝ)) (h : ℝ)
    (bs : List ℕ+) {parents : List (Tile n)} (hp : Coherent old parents) (hc : Covers parents) :
    Coherent old (taggedKept old D h bs parents) ∧ Covers (taggedKept old D h bs parents) := by
  induction bs generalizing parents with
  | nil => simp [taggedKept, Coherent, Covers]
  | cons b bs ih =>
    let next := nextTiles old b parents
    let hit := fun R : Rect n => decide (h ≤ Rect.density D R)
    have hn := nextTiles_coherent hp b
    have hn' := nextTiles_covers hp hc b
    have tail := ih (parents := next.filter fun t => !(hit t.2))
      (fun t ht => hn t (List.mem_filter.mp ht).1) (covers_filter hn' fun R => !(hit R))
    refine ⟨?_, covers_append (covers_filter hn' hit) tail.2⟩
    intro t ht
    rcases List.mem_append.mp ht with hh | hh
    · exact hn t (List.mem_filter.mp hh).1
    · exact tail.1 t hh

private theorem nextTiles_map (old : List (Cube n)) (b : ℕ+) (parents : List (Tile n)) :
    (nextTiles old b parents).map Prod.fst = (parents.map Prod.fst).flatMap (fun P => children P b) := by
  simp [nextTiles, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

private theorem kept_cons (D : Set (Fin n → ℝ)) (h : ℝ) (b : ℕ+) (bs : List ℕ+) (ps : List (Cube n)) :
    kept (stoppedFamilies D h (b :: bs) ps) =
      (ps.flatMap fun P => children P b).filter (fun C => decide (h ≤ density D C)) ++
      kept (stoppedFamilies D h bs
        ((ps.flatMap fun P => children P b).filter fun C => !(decide (h ≤ density D C)))) := by
  simp [kept, stoppedFamilies, List.flatMap_map, List.map_map, Function.comp_def, List.filter_flatMap]

/-- Using a single density test on each rectangle returns exactly the kept
cubes of the prescribed stopped search, in the same order. This induction
also couples every ancestor's threshold comparison before a return. -/
theorem taggedKept_eq_stopped {old cs : List (Cube n)}
    (hin : ∀ C ∈ cs, C ∈ old)
    (hdis : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    (h : ℝ) (bs : List ℕ+) {parents : List (Tile n)} (hp : Coherent old parents) :
    let D := {x | ∃ C ∈ cs, x ∈ C.carrier}
    (taggedKept old D h bs parents).map Prod.fst =
      kept (stoppedFamilies D h bs (parents.map Prod.fst)) := by
  let D : Set (Fin n → ℝ) := {x | ∃ C ∈ cs, x ∈ C.carrier}
  change (taggedKept old D h bs parents).map Prod.fst = _
  induction bs generalizing parents with
  | nil => simp [taggedKept,kept,stoppedFamilies]
  | cons b bs ih =>
    let next := nextTiles old b parents
    let hit := fun t : Tile n => decide (h ≤ Rect.density D t.2)
    let pred := fun C : Cube n => decide (h ≤ density D C)
    have hc := nextTiles_coherent hp b
    have heq (t : Tile n) (ht : t ∈ next) : hit t = pred t.1 := by
      exact congrArg (fun v : ℝ => decide (h ≤ v)) (compatible_density_union (hc t ht) hin hdis).symm
    have h₁ : (next.filter hit).map Prod.fst = (next.map Prod.fst).filter pred := by
      rw [List.filter_map]
      exact congrArg (List.map Prod.fst) (List.filter_congr heq)
    have h₂ : (next.filter (not ∘ hit)).map Prod.fst = (next.map Prod.fst).filter (not ∘ pred) := by
      rw [List.filter_map]
      exact congrArg (List.map Prod.fst) (List.filter_congr fun t ht => congrArg not (heq t ht))
    rw [taggedKept,List.map_append,kept_cons]
    change (next.filter hit).map Prod.fst ++ _ = _
    rw [h₁, ih (fun t ht => hc t (List.mem_filter.mp ht).1), h₂]
    simp only [next, nextTiles_map]
    rfl


/-- The unique rectangle recorded for a selected cube. The fallback only
applies to cubes outside the tagged list. -/
noncomputable def groupOf (ts : List (Tile n)) (V : Cube n) : Rect n := by
  classical
  exact if h : ∃ t ∈ ts, t.1 = V then h.choose.2 else axis V

theorem groupOf_eq {ts : List (Tile n)} (hd : (ts.map Prod.fst).Pairwise
    (fun C D => AEDisjoint volume C.carrier D.carrier)) {t : Tile n} (ht : t ∈ ts) :
    groupOf ts t.1 = t.2 := by
  classical
  have hnod : (ts.map Prod.fst).Nodup := hd.imp (fun {C D} h hCD => by
    subst D
    have hz : volume C.carrier = 0 := by simpa using h.eq
    exact C.volumeReal_carrier_pos.ne' (by simp [Measure.real_def, hz]))
  let h : ∃ u ∈ ts, u.1 = t.1 := ⟨t, ht, rfl⟩
  simp only [groupOf, dite_eq_left h]
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hnod h.choose_spec.1 ht h.choose_spec.2)

theorem compatible_subset {old : List (Cube n)} {V : Cube n} {R : Rect n}
    (h : Compatible old V R) : V.carrier ⊆ R.carrier := by
  intro x hx
  exact ⟨fun i => (h i).1.1.trans (hx.1 i), fun i => (hx.2 i).trans (h i).1.2⟩

/-- Additivity on all tiles with a given rectangle label, including all
closed faces exactly up to zero volume. -/
theorem fiber_mass [DecidableEq (Rect n)] {old : List (Cube n)} {ts : List (Tile n)}
    (hc : Coherent old ts) (hcov : Covers ts)
    (hd : (ts.map Prod.fst).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    {R : Rect n} (hr : R ∈ ts.map Prod.snd) (H : Set (Fin n → ℝ)) :
    ((ts.filter fun t => decide (t.2 = R)).map fun t => volume.real (H ∩ t.1.carrier)).sum =
      volume.real (H ∩ R.carrier) := by
  classical
  let xs := ts.filter fun t => decide (t.2 = R)
  let cs := xs.map Prod.fst
  have hsub : cs.Sublist (ts.map Prod.fst) := List.filter_sublist.map _
  have hgeom : R.carrier = {x | ∃ C ∈ cs, x ∈ C.carrier} := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨u,hu,he,hxu⟩ := hcov t ht x hx
      exact ⟨u.1, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu,decide_eq_true he⟩,rfl⟩, hxu⟩
    · rintro ⟨C,hC,hx⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hC
      obtain ⟨ht,he⟩ := List.mem_filter.mp ht
      exact of_decide_eq_true he ▸ compatible_subset (hc t ht) hx
  rw [hgeom, mass_union_of_pairwise H cs (hd.sublist hsub)]
  simp [cs, xs, Function.comp_def]

theorem expand_fibers {X Y : Type*} [DecidableEq Y] (key : X → Y)
    (zs : List X) (f : X → ℝ) (keys : Finset Y) (hkeys : ∀ z ∈ zs, key z ∈ keys) :
      (zs.map f).sum = ∑ y ∈ keys, ((zs.filter fun z => decide (key z = y)).map f).sum := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      have hz := hkeys z List.mem_cons_self
      have hh (y : Y) : (((z::zs).filter fun a => decide (key a = y)).map f).sum =
          (if key z = y then f z else 0) + ((zs.filter fun a => decide (key a = y)).map f).sum := by
        by_cases hy : key z = y <;> simp [hy]
      simp_rw [hh]
      rw [Finset.sum_add_distrib, ← ih (fun a ha => hkeys a (List.mem_cons_of_mem _ ha))]
      simp [hz]

/-- Compare two list sums by matching the sums over their label fibers.
Repeated labels and repeated weights are retained. -/
theorem sums_by_fibers {X Y : Type*} [DecidableEq Y] (xs : List X)
    (key : X → Y) (w v : X → ℝ)
    (hf : ∀ y ∈ xs.map key, ((xs.filter fun x => decide (key x = y)).map w).sum =
                          ((xs.filter fun x => decide (key x = y)).map v).sum) :
    (xs.map w).sum = (xs.map v).sum := by
  let keys := (xs.map key).toFinset
  have hkeys (z : X) (hz : z ∈ xs) : key z ∈ keys :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [expand_fibers key xs w keys hkeys, expand_fibers key xs v keys hkeys]
  exact Finset.sum_congr rfl fun y hy => hf y (List.mem_toFinset.mp hy)

private theorem mass_times_density (D H : Set (Fin n → ℝ)) (C : Cube n) :
    volume.real (D ∩ C.carrier) * density H C = density D C * volume.real (H ∩ C.carrier) := by
  unfold density
  ring

/-- Exact mixed-mass identity for a family of genuine grouped rectangles.
The H-density on each tile is replaced with that of its whole rectangle. -/
theorem mixed_mass_grouped {old cs : List (Cube n)} (hin : ∀ C ∈ cs, C ∈ old)
    (hdis : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    {ts : List (Tile n)} (hc : Coherent old ts) (hcov : Covers ts)
    (hd : (ts.map Prod.fst).Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    (H : Set (Fin n → ℝ)) :
    let D := {x | ∃ C ∈ cs, x ∈ C.carrier}
    (ts.map (fun t => volume.real (D ∩ t.1.carrier) * density H t.1)).sum =
      (ts.map (fun t => volume.real t.1.carrier * (density D t.1 *
        Rect.density H (groupOf ts t.1)))).sum := by
  classical
  intro D
  apply sums_by_fibers _ Prod.snd
  intro R hR
  let xs := ts.filter fun t => decide (t.2 = R)
  have heq (t : Tile n) (ht : t ∈ xs) : t.2 = R :=
    of_decide_eq_true (List.mem_filter.mp ht).2
  have hdD (t : Tile n) (ht : t ∈ xs) : density D t.1 = Rect.density D R :=
    heq t ht ▸ compatible_density_union (hc t (List.mem_filter.mp ht).1) hin hdis
  have hrG (t : Tile n) (ht : t ∈ xs) : groupOf ts t.1 = R :=
    (groupOf_eq hd (List.mem_filter.mp ht).1).trans (heq t ht)
  have hL : xs.map (fun t => volume.real (D ∩ t.1.carrier) * density H t.1) =
      xs.map (fun t => Rect.density D R * volume.real (H ∩ t.1.carrier)) :=
    List.map_congr_left fun t ht => by rw [mass_times_density, hdD t ht]
  have hRhs : xs.map (fun t => volume.real t.1.carrier *
        (density D t.1 * Rect.density H (groupOf ts t.1))) =
      xs.map (fun t => (Rect.density D R * Rect.density H R) * volume.real t.1.carrier) :=
    List.map_congr_left fun t ht => by rw [hdD t ht, hrG t ht]; ring
  have hm : (xs.map fun t => volume.real (H ∩ t.1.carrier)).sum = volume.real (H ∩ R.carrier) :=
    fiber_mass hc hcov hd hR H
  have hv : (xs.map fun t => volume.real t.1.carrier).sum = volume.real R.carrier := by
    simpa only [Set.univ_inter] using fiber_mass hc hcov hd hR univ
  change (xs.map _).sum = (xs.map _).sum
  rw [hL, hRhs, List.sum_map_mul_left, List.sum_map_mul_left, hm, hv]
  unfold Rect.density
  field_simp [R.volume_pos.ne']

noncomputable def selectedGroup (old cs : List (Cube n)) (h : ℝ) (bs : List ℕ+)
    (P V : Cube n) : Rect n :=
  groupOf (taggedKept old {x | ∃ C ∈ cs, x ∈ C.carrier} h bs [(P, axis P)]) V

/-- Concrete specialization to the stopped search on one actual primary
parent. Each H average on V may be replaced with its group's H average. -/
theorem stopped_mixed_mass_grouped (P : Cube n) (old cs : List (Cube n))
    (hin : ∀ C ∈ cs, C ∈ old) (hdis : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier))
    (h : ℝ) (bs : List ℕ+) (H : Set (Fin n → ℝ)) :
    let D := {x | ∃ C ∈ cs, x ∈ C.carrier}
    let cubes := kept (stoppedFamilies D h bs [P])
    (cubes.map (fun V => volume.real (D ∩ V.carrier) * density H V)).sum =
      (cubes.map (fun V => volume.real V.carrier * (density D V *
        Rect.density H (selectedGroup old cs h bs P V)))).sum := by
  classical
  intro D cubes
  let ts := taggedKept old D h bs [(P,axis P)]
  have hco : Coherent old [(P,axis P)] := by
    intro t ht; obtain rfl := List.mem_singleton.mp ht
    exact compatible_self old P
  have hcov : Covers [(P,axis P)] := by
    intro t ht x hx
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨_, List.mem_singleton_self _, rfl, hx⟩
  have hproj : ts.map Prod.fst = cubes := taggedKept_eq_stopped hin hdis h bs hco
  obtain ⟨hc,hc'⟩ := taggedKept_geometry _ _ _ bs hco hcov
  have hd : cubes.Pairwise (fun C W => AEDisjoint volume C.carrier W.carrier) :=
    kept_aedisjoint D h bs (by simp : [(P : Cube n)].Pairwise _)
  rw [← hproj]
  simpa only [List.map_map,Function.comp_def, ts, D, selectedGroup] using
    mixed_mass_grouped hin hdis hc hc' (hproj ▸ hd) H

end CubeJohnNirenberg.Grouping
