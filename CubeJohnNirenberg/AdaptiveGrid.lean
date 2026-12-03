module

public import CubeJohnNirenberg.EndpointGeometry
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC.AdaptiveGrid

open Endpoint

/-- A point of the model is one of the equal final coordinate intervals. -/
abbrev Point (D : ℕ) := Fin (denominator D)

def address (D k : ℕ) (x : Point D) : ℕ :=
  x.val / (denominator D / denominator k)

def cell (D k : ℕ) (x : Point D) : Finset (Point D) :=
  Finset.univ.filter fun y => address D k y = address D k x

def level (D k : ℕ) : Finset (Finset (Point D)) :=
  Finset.univ.image (cell D k)

/-- Children are addressed by their nonempty fine-grid fibers. -/
def kids (D k : ℕ) (P : Finset (Point D)) : Finset (Finset (Point D)) :=
  (level D (k+1)).filter fun C => C ⊆ P

@[simp] theorem mem_cell {D k : ℕ} {x y : Point D} :
    y ∈ cell D k x ↔ address D k y = address D k x := by simp [cell]

@[simp] theorem self_mem (D k : ℕ) (x : Point D) : x ∈ cell D k x := mem_cell.mpr rfl

@[simp] theorem cell_mem_level (D k : ℕ) (x : Point D) : cell D k x ∈ level D k :=
  Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

theorem cell_eq_of_mem {D k : ℕ} {x y : Point D} (h : y ∈ cell D k x) :
    cell D k y = cell D k x := by
  ext z
  simp only [mem_cell, mem_cell.mp h]

theorem level_mem {D k : ℕ} {P : Finset (Point D)} :
    P ∈ level D k ↔ ∃ x : Point D, P = cell D k x := by
  simp [level, eq_comm]

theorem level_covered (D k : ℕ) (x : Point D) : ∃ P ∈ level D k, x ∈ P :=
  ⟨_, cell_mem_level D k x, self_mem D k x⟩

theorem level_unique {D k : ℕ} {P Q : Finset (Point D)}
    (hP : P ∈ level D k) (hQ : Q ∈ level D k) {x : Point D} (hx : x ∈ P) (hy : x ∈ Q) :
    P = Q := by
  obtain ⟨u, rfl⟩ := level_mem.mp hP
  obtain ⟨v, rfl⟩ := level_mem.mp hQ
  exact (cell_eq_of_mem hx).symm.trans (cell_eq_of_mem hy)

theorem address_parent {D k l : ℕ} (hkl : k ≤ l) (hlD : l ≤ D) (x : Point D) :
    address D k x = address D l x / (denominator l / denominator k) := by
  unfold address
  rw [Nat.div_div_eq_div_mul]
  congr 1
  apply Nat.mul_right_cancel (m := denominator k) (denominator_pos k)
  rw [Nat.mul_assoc, Nat.div_mul_cancel (denominator_dvd hkl),
    Nat.div_mul_cancel (denominator_dvd hlD), Nat.div_mul_cancel (denominator_dvd (hkl.trans hlD))]

theorem cell_nested {D k l : ℕ} (hkl : k ≤ l) (hlD : l ≤ D) (x : Point D) :
    cell D l x ⊆ cell D k x := by
  intro y hy
  apply mem_cell.mpr
  rw [address_parent hkl hlD x, address_parent hkl hlD y, mem_cell.mp hy]

theorem cell_final (D : ℕ) (x : Point D) : cell D D x = {x} := by
  ext y
  simp [cell, address, Nat.div_self (denominator_pos D), Fin.ext_iff]

theorem cell_root (D : ℕ) (x : Point D) : cell D 0 x = Finset.univ := by
  ext y
  simp [cell, address, denominator_zero, Nat.div_eq_of_lt x.isLt]

theorem kids_sub {D k : ℕ} {P C : Finset (Point D)} (hC : C ∈ kids D k P) :
    C ⊆ P := (Finset.mem_filter.mp hC).2

theorem kids_cover {D k : ℕ} (hk : k < D) {P : Finset (Point D)} (hP : P ∈ level D k)
    (x : Point D) (hx : x ∈ P) : ∃ C ∈ kids D k P, x ∈ C := by
  obtain ⟨z, rfl⟩ := level_mem.mp hP
  refine ⟨cell D (k+1) x, Finset.mem_filter.mpr ⟨cell_mem_level _ _ _, ?_⟩, self_mem _ _ _⟩
  exact (cell_eq_of_mem hx) ▸ cell_nested (Nat.le_succ k) hk x

theorem kids_unique {D k : ℕ} {P C C' : Finset (Point D)} (hc : C ∈ kids D k P)
    (hc' : C' ∈ kids D k P) {x : Point D} (hx : x ∈ C) (hx' : x ∈ C') : C = C' :=
  level_unique (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc').1 hx hx'

/-- Each cell at the next level has exactly one parent. -/
theorem next_level (D k : ℕ) (hk : k < D) :
    (level D k).biUnion (kids D k) = level D (k+1) := by
  ext C
  constructor
  · intro h
    obtain ⟨P, _, hc⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hc).1
  · intro hc
    obtain ⟨x, rfl⟩ := level_mem.mp hc
    exact Finset.mem_biUnion.mpr ⟨_, cell_mem_level D k x,
      Finset.mem_filter.mpr ⟨cell_mem_level D (k+1) x, cell_nested (Nat.le_succ k) hk x⟩⟩

theorem kids_disjoint (D k : ℕ) :
    (level D k : Set (Finset (Point D))).PairwiseDisjoint (kids D k) := by
  intro P hP Q hQ hne
  apply Finset.disjoint_left.mpr
  intro C hc hc'
  obtain ⟨x, rfl⟩ := level_mem.mp (Finset.mem_filter.mp hc).1
  exact hne (level_unique hP hQ (kids_sub hc (self_mem _ _ _)) (kids_sub hc' (self_mem _ _ _)))

/-- A real endpoint lies strictly inside the normalized coarse interval. -/
def hits (Γ : Set ℝ) (k j : ℕ) : Prop :=
  ∃ z ∈ Γ, (j : ℝ) / denominator k < z ∧ z < ((j : ℝ) + 1) / denominator k

def canStop (D i : ℕ) (Γ : Set ℝ) (x : Point D) (k : ℕ) : Prop :=
  k = D ∨ i ≤ k ∧ ¬hits Γ k (address D k x)

theorem exists_stop (D i : ℕ) (Γ : Set ℝ) (x : Point D) :
    ∃ k, canStop D i Γ x k := ⟨D, Or.inl rfl⟩

noncomputable def terminalDepth (D i : ℕ) (Γ : Set ℝ) (x : Point D) : ℕ := by
  classical exact Nat.find (exists_stop D i Γ x)

theorem terminalDepth_stops (D i : ℕ) (Γ : Set ℝ) (x : Point D) :
    canStop D i Γ x (terminalDepth D i Γ x) := by
  classical exact Nat.find_spec (exists_stop D i Γ x)

theorem terminalDepth_le_of_stops {D i k : ℕ} {Γ : Set ℝ} {x : Point D}
    (h : canStop D i Γ x k) : terminalDepth D i Γ x ≤ k := by
  classical exact Nat.find_min' (exists_stop D i Γ x) h

theorem terminalDepth_le (D i : ℕ) (Γ : Set ℝ) (x : Point D) :
    terminalDepth D i Γ x ≤ D := terminalDepth_le_of_stops (Or.inl rfl)

theorem stop_congr {D i k : ℕ} {Γ : Set ℝ} {x y : Point D} (h : y ∈ cell D k x) :
    canStop D i Γ x k ↔ canStop D i Γ y k := by simp only [canStop, mem_cell.mp h]

noncomputable def terminalCell (D i : ℕ) (Γ : Set ℝ) (x : Point D) : Finset (Point D) :=
  cell D (terminalDepth D i Γ x) x

noncomputable def terminal (D i : ℕ) (Γ : Set ℝ) : Finset (Finset (Point D)) :=
  Finset.univ.image (terminalCell D i Γ)

theorem depth_eq_of_terminal_mem {D i : ℕ} {Γ : Set ℝ} {x y : Point D}
    (hy : y ∈ terminalCell D i Γ x) : terminalDepth D i Γ y = terminalDepth D i Γ x := by
  have hle : terminalDepth D i Γ y ≤ terminalDepth D i Γ x :=
    terminalDepth_le_of_stops ((stop_congr hy).mp (terminalDepth_stops _ _ _ _))
  refine le_antisymm hle (terminalDepth_le_of_stops ?_)
  exact (stop_congr (cell_nested hle (terminalDepth_le _ _ _ _) x hy)).mpr (terminalDepth_stops _ _ _ _)

theorem terminalCell_eq_of_mem {D i : ℕ} {Γ : Set ℝ} {x y : Point D}
    (hy : y ∈ terminalCell D i Γ x) : terminalCell D i Γ y = terminalCell D i Γ x := by
  simpa only [terminalCell, depth_eq_of_terminal_mem hy] using cell_eq_of_mem hy

theorem mem_terminal {D i : ℕ} {Γ : Set ℝ} {A : Finset (Point D)} :
    A ∈ terminal D i Γ ↔ ∃ x, A = terminalCell D i Γ x := by
  simp [terminal, eq_comm]

theorem terminal_covered (D i : ℕ) (Γ : Set ℝ) (x : Point D) :
    ∃ A ∈ terminal D i Γ, x ∈ A :=
  ⟨_, mem_terminal.mpr ⟨x, rfl⟩, self_mem D _ x⟩

theorem terminal_unique {D i : ℕ} {Γ : Set ℝ} {A B : Finset (Point D)}
    (ha : A ∈ terminal D i Γ) (hb : B ∈ terminal D i Γ) {x : Point D}
    (hx : x ∈ A) (hy : x ∈ B) : A = B := by
  obtain ⟨u, rfl⟩ := mem_terminal.mp ha
  obtain ⟨v, rfl⟩ := mem_terminal.mp hb
  exact (terminalCell_eq_of_mem hx).symm.trans (terminalCell_eq_of_mem hy)


/-- All levels strictly before the initial level are split. -/
theorem split_before_start {D i k : ℕ} {Γ : Set ℝ} {x : Point D}
    (hk : k < D) (hi : k < i) : k < terminalDepth D i Γ x := by
  rcases terminalDepth_stops D i Γ x with hd | hs
  · omega
  · omega

/-- At or below the initial level, the only cause of a split is an
endpoint in the strict interior of the node. -/
theorem hit_of_split {D i k : ℕ} {Γ : Set ℝ} {x : Point D}
    (hi : i ≤ k) (hk : k < terminalDepth D i Γ x) :
    hits Γ k (address D k x) := by
  by_contra h
  exact (not_le_of_gt hk) (terminalDepth_le_of_stops (Or.inr ⟨hi, h⟩))

theorem terminal_avoids_marks {D i : ℕ} {Γ : Set ℝ} {x : Point D}
    (h : terminalDepth D i Γ x < D) :
    ¬ hits Γ (terminalDepth D i Γ x) (address D (terminalDepth D i Γ x) x) :=
  ((terminalDepth_stops D i Γ x).resolve_left h.ne).2

/-- Along a prefix common to two points, their adaptive decisions agree. -/
theorem split_congr {D i k : ℕ} {Γ : Set ℝ} {x y : Point D}
    (hk : k ≤ D) (hy : y ∈ cell D k x) :
    k < terminalDepth D i Γ x ↔ k < terminalDepth D i Γ y := by
  have one {u v : Point D} (hv : v ∈ cell D k u)
      (hu : k < terminalDepth D i Γ u) : k < terminalDepth D i Γ v := by
    by_contra! h
    have share := cell_nested h hk u hv
    have stop := (stop_congr share).mpr (terminalDepth_stops D i Γ v)
    exact (not_le_of_gt hu) ((terminalDepth_le_of_stops stop).trans h)
  exact ⟨one hy, one (mem_cell.mpr (mem_cell.mp hy).symm)⟩

/-- The terminal partition coarsens this cyclic node whenever it was
stopped here or earlier. -/
theorem stopped_coarsens {D i k : ℕ} {Γ : Set ℝ} {x : Point D} (hk : k ≤ D)
    (hs : terminalDepth D i Γ x ≤ k) :
    ∃ A ∈ terminal D i Γ, cell D k x ⊆ A :=
  ⟨_, mem_terminal.mpr ⟨x, rfl⟩, cell_nested hs hk x⟩

/-- When the node splits, every terminal atom meeting one of its children
lies inside that child. -/
theorem split_refines {D i k : ℕ} {Γ : Set ℝ} {x : Point D}
    (hk : k < D) (hs : k < terminalDepth D i Γ x) {C : Finset (Point D)}
    (hc : C ∈ kids D k (cell D k x)) {A : Finset (Point D)}
    (ha : A ∈ terminal D i Γ) : A ⊆ C ∨ Disjoint A C := by
  classical
  by_cases hd : Disjoint A C
  · exact Or.inr hd
  obtain ⟨y, hyA, hyC⟩ := Finset.not_disjoint_iff.mp hd
  have hsplit := (split_congr hk.le (kids_sub hc hyC)).mp hs
  obtain ⟨u, rfl⟩ := mem_terminal.mp ha
  obtain ⟨v, hC⟩ := level_mem.mp (Finset.mem_filter.mp hc).1
  refine Or.inl ?_
  rw [← terminalCell_eq_of_mem hyA]
  have eqC : cell D (k+1) y = C := level_unique (cell_mem_level _ _ _)
    (Finset.mem_filter.mp hc).1 (self_mem _ _ _) hyC
  rw [← eqC]
  exact cell_nested hsplit (terminalDepth_le D i Γ y) y

/-- The coarsen-or-refine dichotomy used to diagonalize a Haar detail. -/
theorem node_dichotomy {D i k : ℕ} {Γ : Set ℝ} (hk : k < D)
    {P : Finset (Point D)} (hP : P ∈ level D k) :
    (∃ A ∈ terminal D i Γ, P ⊆ A) ∨
      (∀ C ∈ kids D k P, ∀ A ∈ terminal D i Γ, A ⊆ C ∨ Disjoint A C) := by
  obtain ⟨x, rfl⟩ := level_mem.mp hP
  by_cases h : k < terminalDepth D i Γ x
  · exact Or.inr fun _ hc _ ha => split_refines hk h hc ha
  · exact Or.inl (stopped_coarsens hk.le (le_of_not_gt h))

/-- All final fibers are singletons. -/
theorem final_level (D : ℕ) :
    level D D = Finset.univ.image (fun x : Point D => ({x} : Finset (Point D))) := by
  unfold level
  exact congrArg (fun f => Finset.univ.image f) (funext (cell_final D))

theorem root_level (D : ℕ) : level D 0 = {Finset.univ} := by
  have : Nonempty (Point D) := ⟨⟨0, denominator_pos D⟩⟩
  unfold level
  rw [show cell D 0 = (fun _ => Finset.univ) by funext x; exact cell_root D x]
  exact Finset.image_const Finset.univ_nonempty _

end CubeJohnNirenberg.AlgorithmC.AdaptiveGrid
