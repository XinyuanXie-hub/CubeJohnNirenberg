module

public import CubeJohnNirenberg.RectangleEnergy
public import CubeJohnNirenberg.FineBoxes
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping

open Matrix MeasureTheory Set Finset AlgorithmC AlgorithmC.Endpoint AlgorithmC.AdaptiveGrid GridEnergy
variable {n : ℕ}

theorem boxAxis_subset_parent {Q P : Cube n} {D : ℕ} {R : Rect n}
    (hsub : R.carrier ⊆ P.carrier) (j : Fin n) :
    boxAxis Q D R j ⊆ boxAxis Q D (axis P) j := by
  let lower := fun a => (R a).lo
  let upper := fun a => (R a).hi
  have lo : lower ∈ R.carrier := ⟨le_rfl, fun a => (R a).proper.le⟩
  have hi : upper ∈ R.carrier := ⟨fun a => (R a).proper.le, le_rfl⟩
  have hlow : (axis P j).lo ≤ (R j).lo := (hsub lo).1 j
  have hhigh : (R j).hi ≤ (axis P j).hi := (hsub hi).2 j
  intro x hx
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (div_le_div_of_nonneg_right (sub_le_sub_right hlow _) Q.side_pos.le).trans h1,
    h2.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right hhigh _) Q.side_pos.le)⟩

noncomputable def fineDensity (Q : Cube n) (D : ℕ) (H : Set (Fin n → ℝ)) :
    (Fin n → Point D) → ℝ := fun a => density H (fineCube Q D a)

/-- Fine-grid coordinates of the difference between adaptive and coarse
averages of the same physical density. -/
noncomputable def projectedDifference (Q : Cube n) (D i : ℕ) (Γ : Fin n → Set ℝ)
    (H : Set (Fin n → ℝ)) : (Fin n → Point D) → ℝ :=
  (productKernel (fun j => partitionAverage (terminal D i (Γ j))) -
    productKernel (fun _ : Fin n => partitionAverage (level D i))) *ᵥ fineDensity Q D H

/-- The physical volume-weighted oscillation on a marked rectangle is bounded
by the local energy of the adaptive-minus-cyclic projection on its fine atoms. -/
theorem physical_box_energy (Q P : Cube n) (R : Rect n) {D i : ℕ} (hi : i ≤ D)
    (Γ : Fin n → Set ℝ) (H : Set (Fin n → ℝ)) (hRQ : R.carrier ⊆ P.carrier)
    (hPQ : P.carrier ⊆ Q.carrier) (hR : GridEndpoints Q D R)
    (hP : GridEndpoints Q D (axis P))
    (hlevel : ∀ j, boxAxis Q D (axis P) j ∈ level D i)
    (edges : ∀ j, ((((R j).lo - Q.lower j)/Q.side) ∈ Γ j ∨
      OnGrid i (((R j).lo - Q.lower j)/Q.side)) ∧
      ((((R j).hi - Q.lower j)/Q.side) ∈ Γ j ∨ OnGrid i (((R j).hi - Q.lower j)/Q.side))) :
    volume.real R.carrier * (R.density H - density H P)^2 ≤
      (Q.side / (denominator D : ℝ))^n *
        ∑ x ∈ boxPoints Q D R, (projectedDifference Q D i Γ H x)^2 := by
  have rmean : discreteMean (boxPoints Q D R) (fineDensity Q D H) = R.density H :=
    box_density H (hRQ.trans hPQ) hR
  have pmean : discreteMean (boxPoints Q D (axis P)) (fineDensity Q D H) = density H P :=
    box_density H hPQ hP
  have localBound := adaptive_rectangle_energy Γ (boxAxis Q D R) (boxAxis Q D (axis P)) hlevel
    (boxAxis_subset_parent hRQ)
    (fun j T hT => terminal_refines_interval hi (edges j).1 (edges j).2 T hT)
    (fineDensity Q D H)
  change ((boxPoints Q D R).card : ℝ) *
      (discreteMean (boxPoints Q D R) _ - discreteMean (boxPoints Q D (axis P)) _) ^ 2 ≤
    ∑ x ∈ boxPoints Q D R, (projectedDifference Q D i Γ H x)^2 at localBound
  rw [rmean, pmean] at localBound
  have hn : 0 ≤ (Q.side / (denominator D : ℝ))^n :=
    pow_nonneg (div_nonneg Q.side_pos.le (Nat.cast_nonneg _)) _
  rw [box_volume (hRQ.trans hPQ) hR]
  calc
    _ = (Q.side / (denominator D : ℝ))^n *
      ((boxPoints Q D R).card * (R.density H - density H P)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left localBound hn


/-- At one cyclic level, the disjoint physical rectangles together contribute
at most one copy of the global discrete projection energy times the volume
of a single final unit. -/
theorem cyclic_rectangles_energy {T : Type*} (ts : Finset T) (Q : Cube n)
    (P : T → Cube n) (R : T → Rect n) {D i : ℕ} (hi : i ≤ D)
    (Γ : Fin n → Set ℝ) (H : Set (Fin n → ℝ))
    (hP : ∀ t ∈ ts, P t ∈ fullGrid Q (cycleSchedule i))
    (hsub : ∀ t ∈ ts, (R t).carrier ⊆ (P t).carrier)
    (hR : ∀ t ∈ ts, GridEndpoints Q D (R t))
    (hd : ∀ t ∈ ts, ∀ s ∈ ts, t ≠ s → AEDisjoint volume (R t).carrier (R s).carrier)
    (edges : ∀ t ∈ ts, ∀ j, ((((R t j).lo - Q.lower j)/Q.side) ∈ Γ j ∨
      OnGrid i (((R t j).lo - Q.lower j)/Q.side)) ∧
      ((((R t j).hi - Q.lower j)/Q.side) ∈ Γ j ∨ OnGrid i (((R t j).hi - Q.lower j)/Q.side))) :
    (∑ t ∈ ts, volume.real (R t).carrier * ((R t).density H - density H (P t)) ^ 2) ≤
      (Q.side / (denominator D : ℝ))^n *
        ((projectedDifference Q D i Γ H) ⬝ᵥ (projectedDifference Q D i Γ H)) := by
  classical
  let unitVolume := (Q.side / (denominator D : ℝ))^n
  let g := projectedDifference Q D i Γ H
  let cost (t : T) := ∑ x ∈ boxPoints Q D (R t), (g x)^2
  have unit_nonneg : 0 ≤ unitVolume := pow_nonneg (div_nonneg Q.side_pos.le (Nat.cast_nonneg _)) _
  have localBound (t : T) (ht : t ∈ ts) :=
    physical_box_energy Q (P t) (R t) hi Γ H (hsub t ht) (fullGrid_cell_subset (hP t ht))
      (hR t ht) (cyclic_endpoints hi (hP t ht)) (cyclic_boxAxis_mem_level hi (hP t ht)) (edges t ht)
  calc
    _ ≤ ∑ t ∈ ts, unitVolume * cost t := Finset.sum_le_sum localBound
    _ = unitVolume * ∑ t ∈ ts, cost t := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_disjoint_local_energy ts (fun t => boxPoints Q D (R t)) cost g
       (fun t ht s hs hne => disjoint_boxPoints (hR t ht) (hR s hs) (hd t ht s hs hne))
       (fun _ _ => le_rfl)) unit_nonneg

/-- The energy of the vector of actual fine-grid densities is bounded by
the volume of the input set in the starting cube. -/
theorem fineDensity_energy_le (Q : Cube n) (D : ℕ) (H : Set (Fin n → ℝ)) :
    (Q.side / (denominator D : ℝ))^n * (fineDensity Q D H ⬝ᵥ fineDensity Q D H) ≤
      volume.real (H ∩ Q.carrier) := by
  classical
  let v := (Q.side / (denominator D : ℝ))^n
  let f := fineDensity Q D H
  have hv : 0 < v := pow_pos (div_pos Q.side_pos (Nat.cast_pos.mpr (denominator_pos D))) _
  have hm := (children_sum Q ⟨denominator D, denominator_pos D⟩
    (fun C => volume.real (H ∩ C.carrier))).symm.trans
      (children_mass Q ⟨denominator D, denominator_pos D⟩ H)
  have pointMass (a : Fin n → Point D) : v * f a = volume.real (H ∩ (fineCube Q D a).carrier) := by
    change v * (volume.real (H ∩ (fineCube Q D a).carrier) / volume.real (fineCube Q D a).carrier) = _
    rw [fineCube_volume]
    exact mul_div_cancel₀ _ hv.ne'
  calc
    _ = v * ∑ a, f a * f a := rfl
    _ ≤ v * ∑ a, f a := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_of_le_one_right (density_nonneg H _) (density_le_one H _)) hv.le
    _ = _ := by
      rw [Finset.mul_sum]
      simp_rw [pointMass]
      exact hm


/-- The localized form used for one primary parent. Its right side is
restricted to that parent's own finest-grid units. -/
theorem parent_rectangles_energy (rs : Finset (Rect n)) (Q P : Cube n) {D i : ℕ} (hi : i ≤ D)
    (Γ : Set ℝ) (H : Set (Fin n → ℝ)) (hP : P ∈ fullGrid Q (cycleSchedule i))
    (hsub : ∀ R ∈ rs, R.carrier ⊆ P.carrier)
    (hR : ∀ R ∈ rs, GridEndpoints Q D R)
    (hd : ∀ R ∈ rs, ∀ T ∈ rs, R ≠ T → AEDisjoint volume R.carrier T.carrier)
    (edges : ∀ R ∈ rs, ∀ j, (((R j).lo - Q.lower j)/Q.side) ∈ Γ ∧
      (((R j).hi - Q.lower j)/Q.side) ∈ Γ) :
    (∑ R ∈ rs, volume.real R.carrier * (R.density H - density H P)^2) ≤
      (Q.side / (denominator D : ℝ))^n *
        ∑ x ∈ boxPoints Q D (axis P), (projectedDifference Q D i (fun _ => Γ) H x)^2 := by
  classical
  let v := (Q.side / (denominator D : ℝ))^n
  let pts := boxPoints Q D
  let g := projectedDifference Q D i (fun _ => Γ) H
  have hn : 0 ≤ v := pow_nonneg (div_nonneg Q.side_pos.le (Nat.cast_nonneg _)) _
  have hpair : (rs : Set (Rect n)).PairwiseDisjoint pts :=
    fun R hR' T hT hne => disjoint_boxPoints (hR R hR') (hR T hT) (hd R hR' T hT hne)
  have inside : rs.biUnion pts ⊆ pts (axis P) := by
    intro x hx
    obtain ⟨R, hr, hx⟩ := Finset.mem_biUnion.mp hx
    exact Fintype.mem_piFinset.mpr fun j =>
      boxAxis_subset_parent (hsub R hr) j (Fintype.mem_piFinset.mp hx j)
  calc
    _ ≤ ∑ R ∈ rs, v * ∑ x ∈ pts R, (g x)^2 := by
      apply Finset.sum_le_sum
      intro R hr
      exact physical_box_energy Q P R hi (fun _ => Γ) H (hsub R hr) (fullGrid_cell_subset hP)
        (hR R hr) (cyclic_endpoints hi hP) (cyclic_boxAxis_mem_level hi hP)
        (fun j => ⟨Or.inl (edges R hr j).1, Or.inl (edges R hr j).2⟩)
    _ = v * ∑ x ∈ rs.biUnion pts, (g x)^2 := by rw [Finset.sum_biUnion hpair, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg inside (fun _ _ _ => sq_nonneg _)) hn

end CubeJohnNirenberg.Grouping
