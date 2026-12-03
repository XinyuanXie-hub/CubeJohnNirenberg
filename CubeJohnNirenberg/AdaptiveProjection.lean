module

public import CubeJohnNirenberg.AdaptiveGrid
public import CubeJohnNirenberg.DetailBasis
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.GridEnergy
open Finset Matrix AlgorithmC.AdaptiveGrid

abbrev Index (D : ℕ) := DetailIndex (level D) D
noncomputable abbrev block (D : ℕ) (b : Index D) := detailBlock (level D) (kids D) b

theorem block_complete (D : ℕ) : ∑ b : Index D, block D b = 1 := by
  apply detailBlock_complete (level D) (kids D) (kids_disjoint D) D (next_level D)
  rw [final_level]
  simp only [partitionAverage, sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  exact singleton_resolution

theorem block_projection (D : ℕ) (b : Index D) :
    (block D b).transpose = block D b ∧ block D b * block D b = block D b := by
  cases b with
  | none => exact ⟨partitionAverage_symm _, partitionAverage_idem _ (fun _ ha _ hb _ hx hy ↦
      level_unique ha hb hx hy)⟩
  | some p =>
    obtain ⟨k,P⟩ := p
    refine ⟨by simp [block, detailBlock, detail, partitionAverage_symm, cellAverage_symm], ?_⟩
    exact detail_idem _ _ (kids_cover k.isLt P.property)
      (fun _ h _ h' _ hx hx' ↦ kids_unique h h' hx hx') (fun _ hc ↦ kids_sub hc)

noncomputable def representative {D k : ℕ} (P : {P // P ∈ level D k}) : Point D :=
  (level_mem.mp P.property).choose

theorem representative_cell {D k : ℕ} (P : {P // P ∈ level D k}) :
    P.val = cell D k (representative P) := (level_mem.mp P.property).choose_spec

/-- A detail is retained when its supporting interval was split. The root
mean is retained by every partition. -/
noncomputable def visible (D i : ℕ) (Γ : Set ℝ) : Index D → Bool
  | none => true
  | some ⟨k,P⟩ => decide (k.val < terminalDepth D i Γ (representative P))

theorem adaptive_block (D i : ℕ) (Γ : Set ℝ) (b : Index D) :
    partitionAverage (terminal D i Γ) * block D b =
      if visible D i Γ b then block D b else 0 := by
  have huniq : ∀ A ∈ terminal D i Γ, ∀ B ∈ terminal D i Γ, ∀ x ∈ A, x ∈ B → A=B :=
    fun _ ha _ hb _ hx hy ↦ terminal_unique ha hb hx hy
  cases b with
  | none =>
    simp only [block,detailBlock,visible,root_level,partitionAverage,Finset.sum_singleton,
      ite_true]
    change partitionAverage _ * cellAverage _ = _
    exact partitionAverage_fixes _ _ (fun x _ ↦ terminal_covered D i Γ x) huniq
      (fun _ _ ↦ Or.inl (Finset.subset_univ _))
  | some v =>
    obtain ⟨k,P⟩ := v
    simp only [visible, decide_eq_true_eq, block, detailBlock]
    by_cases h : k.val < terminalDepth D i Γ (representative P)
    · rw [ite_eq_left h]
      apply partitionAverage_fixes_detail _ _ _ (terminal_covered _ _ _) huniq
        (fun _ hc ↦ kids_sub hc) (kids_cover k.isLt P.property)
      intro C hc A ha
      rw [representative_cell P] at hc
      exact split_refines k.isLt h hc ha
    · rw [ite_eq_right h]
      obtain ⟨A,hA,hsub⟩ := stopped_coarsens k.isLt.le (le_of_not_gt h)
      rw [← representative_cell P] at hsub
      exact partitionAverage_kills_detail _ _ _ A hA hsub huniq (fun _ hc ↦ kids_sub hc)
        (kids_cover k.isLt P.property) (fun _ hc _ hc' _ hx hy ↦ kids_unique hc hc' hx hy)

theorem empty_depth {D i : ℕ} (hi : i ≤ D) (x : Point D) :
    terminalDepth D i ∅ x = i := by
  apply le_antisymm (terminalDepth_le_of_stops (Or.inr ⟨le_rfl, by simp [hits]⟩))
  rcases terminalDepth_stops D i ∅ x with he | hs
  · rw [he]; exact hi
  · exact hs.1

theorem empty_terminal {D i : ℕ} (hi : i ≤ D) : terminal D i ∅ = level D i := by
  have eq : terminalCell D i ∅ = cell D i := by funext x; simp [terminalCell, empty_depth hi]
  simp [terminal,level,eq]

theorem empty_visible {D i : ℕ} (hi : i ≤ D) (b : Index D) :
    visible D i ∅ b = decide (firstVisible b ≤ i) := by
  cases b with
  | none => simp [visible, firstVisible]
  | some p => obtain ⟨k,P⟩ := p; simp [visible,firstVisible,empty_depth hi]

theorem visible_before {D i : ℕ} (Γ : Set ℝ) (b : Index D) (h : firstVisible b ≤ i) :
    visible D i Γ b = true := by
  cases b with
  | none => rfl
  | some p =>
    obtain ⟨k,P⟩ := p
    exact decide_eq_true (split_before_start k.isLt (Nat.lt_of_succ_le h))

noncomputable def productAverage {I : Type*} [Fintype I] (D i : ℕ) (Γ : Set ℝ) :
    Matrix (I → Point D) (I → Point D) ℝ := productKernel (fun _ ↦ partitionAverage (terminal D i Γ))

theorem productAverage_projection {I : Type*} [Fintype I] [DecidableEq I] (D i : ℕ) (Γ : Set ℝ) :
    (productAverage (I := I) D i Γ).transpose = productAverage D i Γ ∧
    productAverage (I := I) D i Γ * productAverage D i Γ = productAverage D i Γ := by
  constructor
  · simp only [productAverage, productKernel_transpose, partitionAverage_symm]
  · rw [productAverage, productKernel_mul]
    simp only [partitionAverage_idem _ (fun _ ha _ hb _ hx hy ↦ terminal_unique ha hb hx hy)]

theorem productAverage_refines {I : Type*} [Fintype I] [DecidableEq I] {D i : ℕ}
    (hi : i ≤ D) (Γ : Set ℝ) :
    productAverage (I := I) D i Γ * productAverage D i ∅ = productAverage D i ∅ := by
  have respect (b : Index D) : partitionAverage (terminal D i Γ) *
        partitionAverage (terminal D i ∅) * block D b =
      partitionAverage (terminal D i ∅) * block D b := by
    rw [mul_assoc,adaptive_block D i ∅ b, empty_visible hi]
    by_cases h : firstVisible b ≤ i
    · simp [h,adaptive_block D i Γ b,visible_before Γ b h]
    · simp [h]
  have hmat : partitionAverage (terminal D i Γ) * partitionAverage (terminal D i ∅) =
      partitionAverage (terminal D i ∅) := by
    calc _ = (partitionAverage (terminal D i Γ) * partitionAverage (terminal D i ∅)) *
              (∑ b, block D b) := by rw [block_complete, mul_one]
         _ = partitionAverage (terminal D i ∅) * (∑ b, block D b) := by simp only [Finset.mul_sum, respect]
         _ = _ := by rw [block_complete,mul_one]
  simp only [productAverage, productKernel_mul,hmat]

noncomputable def differenceVisible {I : Type*} [Fintype I] {D : ℕ}
    (i : ℕ) (Γ : Set ℝ) (bs : I → Index D) : Bool := by
  classical exact decide ((∃ j, i < firstVisible (bs j)) ∧ ∀ j, visible D i Γ (bs j) = true)

theorem productDifference_block {I : Type*} [Fintype I] [DecidableEq I] {D i : ℕ}
    (hi : i ≤ D) (Γ : Set ℝ) (bs : I → Index D) :
    (productAverage (I := I) D i Γ - productAverage D i ∅) *
      productKernel (fun j ↦ block D (bs j)) =
      if differenceVisible i Γ bs then productKernel (fun j ↦ block D (bs j)) else 0 := by
  classical
  simp only [productAverage, sub_mul, product_survival _ _
    (fun j ↦ visible D i Γ (bs j)) (fun j ↦ adaptive_block D i Γ (bs j)),
    product_survival _ _ (fun j ↦ visible D i ∅ (bs j)) (fun j ↦ adaptive_block D i ∅ (bs j)),
    empty_visible hi, decide_eq_true_eq, differenceVisible]
  by_cases h : ∀ j, firstVisible (bs j) ≤ i
  · have hh : ¬∃ j, i < firstVisible (bs j) := fun ⟨j,hj⟩ ↦ (h j).not_gt hj
    simp [h, hh, fun j ↦ visible_before Γ (bs j) (h j)]
  · have he : ∃ j, i < firstVisible (bs j) := by simpa using h
    simp [h, he]

end CubeJohnNirenberg.GridEnergy
