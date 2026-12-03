module

public import CubeJohnNirenberg.GeometricChannel
public import CubeJohnNirenberg.GridIntegral
import Mathlib.Tactic

/-! Pair estimates for unions of old children on the actual geometric grids. -/

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate

open MeasureTheory Finset Grouping AlgorithmC

/-- The old colored set determined by a list of addresses in a subdivision. -/
def oldUnion {n : ℕ} (Q : Cube n) (b : ℕ+) (B : Finset (Fin n → Fin b.val)) :
    Set (Fin n → ℝ) :=
  ⋃ a ∈ B, (regularCell Q b (fun i => (a i).val)).carrier

private theorem density_oldUnion {n : ℕ} (Q : Cube n) (b : ℕ+)
    (B : Finset (Fin n → Fin b.val)) (R : Rect n) :
    Rect.density (oldUnion Q b B) R =
      ∑ a ∈ B, ∏ i, (R i).fraction (gridAxis (Q.lower i) Q.side Q.side_pos b (a i).val) := by
  classical
  let cell (a : Fin n → Fin b.val) := regularCell Q b (fun i => (a i).val)
  have hinj : Function.Injective cell := by
    intro a c h; funext i
    exact Fin.ext (congrFun (regularCell_injective Q b h) i)
  have hmem (a : Fin n → Fin b.val) : cell a ∈ children Q b := mem_children_iff.mpr ⟨a,rfl⟩
  have : Std.Symm (fun C D : Cube n => AEDisjoint volume C.carrier D.carrier) := ⟨fun _ _ h => h.symm⟩
  have hdis : (↑B : Set (Fin n → Fin b.val)).Pairwise
      (fun a c => AEDisjoint volume ((cell a).carrier ∩ R.carrier) ((cell c).carrier ∩ R.carrier)) := by
    intro a _ c _ hac
    have hd := (children_aedisjoint Q b).forall (hmem a) (hmem c) (hinj.ne hac)
    exact hd.mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : MeasurableSet R.carrier := measurableSet_Icc
  have hsum := measureReal_biUnion_finset₀ hdis
    (fun a _ => ((cell a).measurableSet_carrier.inter hmeas).nullMeasurableSet)
    (fun a _ => (cell a).volume_ne_top_of_subset Set.inter_subset_left)
  unfold Rect.density oldUnion
  simp only [Set.iUnion_inter] 
  rw [hsum, sum_div]
  apply sum_congr rfl
  intro a _
  change Rect.density (cell a).carrier R = _
  rw [density_cube_eq_product]
  simp only [cell, axis_of_regularCell]

private theorem expand_pairs {n : ℕ} {α : Type*} [Fintype α] {β : Fin n → Type*}
    [∀ i, Fintype (β i)] (B C : Finset (Fin n → α))
    (w : ∀ i, β i → ℝ) (U : ∀ i, β i → α → ℝ) :
    (∑ a ∈ B, ∑ c ∈ C, ∏ i, ∑ v, w i v * U i v (a i) * U i v (c i)) =
      ∑ v : ∀ i, β i, (∏ i, w i (v i)) *
        (∑ a ∈ B, ∏ i, U i (v i) (a i)) * (∑ c ∈ C, ∏ i, U i (v i) (c i)) := by
  classical
  simp only [Fintype.prod_sum, prod_mul_distrib]
  calc
    _ = ∑ a ∈ B, ∑ v : ∀ i, β i, ∑ c ∈ C,
        (∏ i, w i (v i)) * (∏ i, U i (v i) (a i)) * (∏ i, U i (v i) (c i)) := by
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ v : ∀ i, β i, ∑ a ∈ B, ∑ c ∈ C,
        (∏ i, w i (v i)) * (∏ i, U i (v i) (a i)) * (∏ i, U i (v i) (c i)) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v _
      simp only [← mul_sum, ← sum_mul]

/-- Coordinate-form description of an intermediate rectangle and its final
tiles. The slice of a completed coordinate has p=1. -/
noncomputable def gridRect {n : ℕ} (Q : Cube n) (A : Fin n → ℕ+) (t : Fin n → ℕ) : Rect n :=
  fun i => gridAxis (Q.lower i) Q.side Q.side_pos (A i) (t i)

/-- Counting pairs of points in two unions of old children when each coordinate
of the intermediate rectangle is completed to the end of the current round. -/
theorem geometric_pairs {n : ℕ} (Q : Cube n) (b : ℕ+) (A p : Fin n → ℕ+)
    (t : ∀ i, Fin (A i).val) (B C : Finset (Fin n → Fin b.val))
    (hb : b.val ∈ ([2,3,5,7] : List ℕ)) (hp : ∀ i, Permitted (A i) b (p i)) :
    let R := gridRect Q A (fun i => (t i).val)
    let V (v : ∀ i, Fin (p i).val) := gridRect Q (fun i => A i * p i)
      (fun i => (t i).val*(p i).val + (v i).val)
    (∑ v, (∏ i, 1/((p i).val:ℝ)) * Rect.density (oldUnion Q b B) (V v) *
      Rect.density (oldUnion Q b C) (V v)) ≤
      (Rect.density (oldUnion Q b B) R * Rect.density (oldUnion Q b C) R)^(11/21:ℝ) := by
  let m (i : Fin n) (a : Fin b.val) :=
    (gridAxis (Q.lower i) Q.side Q.side_pos (A i) (t i).val).fraction
      (gridAxis (Q.lower i) Q.side Q.side_pos b a.val)
  let w (i : Fin n) (_ : Fin (p i).val) := 1/((p i).val:ℝ)
  let U (i : Fin n) (v : Fin (p i).val) (a : Fin b.val) :=
    (gridAxis (Q.lower i) Q.side Q.side_pos (A i * p i) ((t i).val*(p i).val+v.val)).fraction
      (gridAxis (Q.lower i) Q.side Q.side_pos b a.val)
  let k (i : Fin n) (a c : Fin b.val) := ∑ v, w i v * U i v a * U i v c
  have hfrac (I J : Interval) : 0 ≤ I.fraction J :=
    div_nonneg (le_max_right ..) (sub_nonneg.mpr I.proper.le)
  have hm i a : 0 ≤ m i a := hfrac _ _
  have hk i a c : 0 ≤ k i a c :=
    sum_nonneg fun v _ => mul_nonneg (mul_nonneg (by dsimp [w]; positivity) (hfrac _ _)) (hfrac _ _)
  have h := sets (show 0 < (21/11:ℝ) by norm_num) (fun x => prod_nonneg fun i _ => hm i (x i))
    (rectangle (by norm_num : 0 < (21/11:ℝ)) m k hm hk (fun i =>
      interval_kernel _ _ Q.side_pos (A i) b (p i) (t i) hb (hp i))) B C
  dsimp only 
  simp_rw [density_oldUnion]
  change (∑ v : ∀ i, Fin (p i).val, (∏ i, w i (v i)) *
    (∑ a ∈ B, ∏ i, U i (v i) (a i)) * (∑ c ∈ C, ∏ i, U i (v i) (c i))) ≤ _
  rw [← expand_pairs]
  convert! h using 2
  norm_num


/-- Average density over all final tiles equals the density in the intermediate
rectangle. It is independent of how many coordinates are still to be divided. -/
theorem geometric_mean {n : ℕ} (Q : Cube n) (b : ℕ+) (A p : Fin n → ℕ+)
    (t : ∀ i, Fin (A i).val) (B : Finset (Fin n → Fin b.val)) :
    let R := gridRect Q A (fun i => (t i).val)
    let V (v : ∀ i, Fin (p i).val) := gridRect Q (fun i => A i * p i)
      (fun i => (t i).val*(p i).val + (v i).val)
    (∑ v, (∏ i, 1/((p i).val:ℝ)) * Rect.density (oldUnion Q b B) (V v)) =
      Rect.density (oldUnion Q b B) R := by
  dsimp only
  simp_rw [density_oldUnion]
  simp only [mul_sum, ← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  let row (i : Fin n) (v : Fin (p i).val) := (1/((p i).val:ℝ)) *
    (gridAxis (Q.lower i) Q.side Q.side_pos (A i * p i) ((t i).val*(p i).val+v.val)).fraction
      (gridAxis (Q.lower i) Q.side Q.side_pos b (a i).val)
  change (∑ x : ∀ i, Fin (p i).val, ∏ i, row i (x i)) = _
  rw [← Fintype.prod_sum row]
  apply prod_congr rfl
  intro i _
  exact geometric_weight_mean (Q.lower i) Q.side Q.side_pos (A i) b (p i) (t i) (a i)

end CubeJohnNirenberg.ProductEstimate
