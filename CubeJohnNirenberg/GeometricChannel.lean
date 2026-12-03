module

public import CubeJohnNirenberg.CoordinateBound
public import CubeJohnNirenberg.IntervalWeights
public import CubeJohnNirenberg.RectangleGeometry
import Mathlib.Tactic

/-! The one-coordinate pair estimates for the actual old and new interval grids. -/

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate

open MeasureTheory Finset Grouping

noncomputable def gridAxis (L s : ℝ) (hs : 0 < s) (m : ℕ+) (t : ℕ) : Interval where
  lo := L+(t:ℝ)*(s/m.val)
  hi := L+((t:ℝ)+1)*(s/m.val)
  proper := by have : 0 < s/(m.val:ℝ) := div_pos hs (Nat.cast_pos.mpr m.2); linarith

/-- The regular cell used in the Lean algorithm has exactly the corresponding grid interval. -/
theorem axis_of_regularCell {n : ℕ} (Q : Cube n) (m : ℕ+) (a : Fin n → ℕ) (i : Fin n) :
    axis (AlgorithmC.regularCell Q m a) i = gridAxis (Q.lower i) Q.side Q.side_pos m (a i) := by
  cases Q
  simp only [axis, AlgorithmC.regularCell, gridAxis, Interval.mk.injEq]
  exact ⟨trivial, by ring⟩

/-- Original cell containing a normalized microcell. -/
def owner {A b : ℕ} (t : Fin A) (j : Fin b) : Fin b :=
  ⟨(t.val*b+j.val)/A,
    (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt t.isLt)).mpr (by
      calc
        t.val*b+j.val < t.val*b+b := Nat.add_lt_add_left j.isLt _
        _ = (t.val+1)*b := by ring
        _ ≤ A*b := Nat.mul_le_mul_right _ t.isLt
        _ = b*A := mul_comm ..)⟩

private theorem owner_index {A b p : ℕ} (t : Fin A) (v : Fin p) (j : Fin b) :
    (owner t (oldIndex v j)).val = ((t.val*p+v.val)*b+j.val)/(A*p) := by
  change (t.val*b+(v.val*b+j.val)/p)/A = _
  rw [mul_comm A p, ← Nat.div_div_eq_div_mul]
  rw [show (t.val*p+v.val)*b+j.val = p*(t.val*b)+(v.val*b+j.val) by ring]
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt v.isLt)]

private theorem fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (k : α → β) (f : β → ℝ) (b : ℕ) :
    (∑ i, (#{j | k j = i}:ℝ)/b * f i) = (∑ j, f (k j))/b := by
  simp_rw [show ∀ i, (#{j | k j = i}:ℝ)/b * f i = ((#{j | k j = i}:ℝ)*f i)/b by
    intro i; ring]
  rw [← sum_div]
  congr 1
  have h := sum_fiberwise' univ k f
  simpa only [sum_const, nsmul_eq_mul] using h

/-- An entry of the actual averaging matrix equals its common-grid fiber weight. -/
theorem geometric_weight (L s : ℝ) (hs : 0 < s) (A b p : ℕ+)
    (t : Fin A.val) (v : Fin p.val) (i : Fin b.val) :
    (gridAxis L s hs (A*p) (t.val*p.val + v.val)).fraction (gridAxis L s hs b i.val) =
      ((#{j : Fin b.val | owner t (oldIndex v j) = i}:ℕ):ℝ)/b.val := by
  have heq : ({j : Fin b.val | owner t (oldIndex v j) = i} : Finset (Fin b.val)) =
      ({j : Fin b.val | ((t.val*p.val+v.val)*b.val+j.val)/(A.val*p.val) = i.val} : Finset (Fin b.val)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [← owner_index]; exact Fin.ext_iff
  rw [heq]
  have h := interval_weight A.2 b.2 p.2 L hs t.val v.val i.val
  rw [gridInterval,gridInterval,Set.Icc_inter_Icc,Real.volume_real_Icc] at h
  unfold Interval.fraction gridAxis
  simp only [PNat.mul_coe]
  convert! h using 2
  push_cast
  ring_nf
  ac_rfl

/-- Old-cell masses before the new split. -/
private theorem input_weight (L s : ℝ) (hs : 0 < s) (A b : ℕ+)
    (t : Fin A.val) (i : Fin b.val) :
    (gridAxis L s hs A t.val).fraction (gridAxis L s hs b i.val) =
      ((#{j : Fin b.val | owner t j = i}:ℕ):ℝ)/b.val := by
  simpa [oldIndex] using geometric_weight L s hs A b 1 t 0 i

/-- Each coordinate either has already been divided in this round or is to be
split by p. In the latter case use the first-round odd-grid estimate, the
old arity two, or the single-cut condition A≥b. -/
def Permitted (A b p : ℕ+) : Prop :=
  p.val = 1 ∨ (p.val ∈ ([2,3,5,7] : List ℕ) ∧ b.val ≠ p.val ∧
    (p.val = 2 ∨ b.val = 2 ∨ b.val ≤ A.val))

set_option backward.isDefEq.respectTransparency false in
/-- The exact one-coordinate kernel for a geometrically addressed refinement. -/
theorem interval_kernel (L s : ℝ) (hs : 0 < s) (A b p : ℕ+) (t : Fin A.val)
    (hb : b.val ∈ ([2,3,5,7] : List ℕ)) (hp : Permitted A b p) :
    let old (i : Fin b.val) := gridAxis L s hs b i.val
    let cell := gridAxis L s hs A t.val
    let out (v : Fin p.val) := gridAxis L s hs (A*p) (t.val*p.val+v.val)
    PairBound (21/11) (fun i => cell.fraction (old i))
      (fun i j => ∑ v, 1/(p.val:ℝ) * (out v).fraction (old i) * (out v).fraction (old j)) := by
  dsimp only
  apply kernel_of_averages (fun i => by rw [input_weight]; positivity)
    (fun _ : Fin p.val => 1/(p.val:ℝ)) (fun _ => by positivity)
  intro f hf
  let y (j : Fin b.val) := f (owner t j)
  have hy (v : Fin p.val) :
      (∑ i, (gridAxis L s hs (A*p) (t.val*p.val+v.val)).fraction (gridAxis L s hs b i.val) * f i) =
      gridAverage y v := by
    simp_rw [geometric_weight]
    exact fiber_sum (fun j => owner t (oldIndex v j)) f b.val
  have hm : momentNorm (21/11) (fun i : Fin b.val =>
      (gridAxis L s hs A t.val).fraction (gridAxis L s hs b i.val)) f =
    momentNorm (21/11) (fun _ : Fin b.val => 1/(b.val:ℝ)) y := by
    unfold momentNorm
    simp_rw [input_weight]
    rw [fiber_sum (owner t) (fun i => (f i)^(21/11:ℝ)), ← mul_sum]
    congr 1
    change _ = 1/(b.val:ℝ)*(∑ j, (f (owner t j))^(21/11:ℝ))
    ring
  simp_rw [hy]
  rw [hm, ← mul_sum, one_div_mul_eq_div]
  rcases hp with h | ⟨hp,hne,hmode⟩
  · exact no_division_of_one h b.2 y (fun i => hf _)
  · let F (a : ℕ) := f ⟨a%b.val,Nat.mod_lt _ b.2⟩
    have he (j : Fin b.val) : F ((t.val*b.val+j.val)/A.val) = y j := by
      unfold F y
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt (owner t j).isLt
    have he' : (fun j : Fin b.val => F ((t.val*b.val+j.val)/A.val)) = y := funext he
    rw [← he']
    exact source_grid t.val A.2 hb hp hne hmode F (fun a => hf _)


/-- Each old overlap is the uniform mean of the new overlaps. -/
theorem geometric_weight_mean (L s : ℝ) (hs : 0 < s) (A b p : ℕ+)
    (t : Fin A.val) (i : Fin b.val) :
    (∑ v : Fin p.val, (1/(p.val:ℝ)) *
      (gridAxis L s hs (A*p) (t.val*p.val+v.val)).fraction (gridAxis L s hs b i.val)) =
      (gridAxis L s hs A t.val).fraction (gridAxis L s hs b i.val) := by
  let e : Fin p.val × Fin b.val ≃ Fin b.val × Fin p.val :=
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm _ _))).trans finProdFinEquiv.symm
  have he (v : Fin p.val × Fin b.val) : (e v).1 = oldIndex v.1 v.2 := by
    apply Fin.ext
    change (v.2.val+b.val*v.1.val)/p.val = (v.1.val*b.val+v.2.val)/p.val
    ac_rfl
  let g (j : Fin b.val) : ℝ := if owner t j = i then 1 else 0
  have hre := e.sum_comp (fun x => g x.1)
  simp only [he,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hre
  simp_rw [geometric_weight]
  rw [input_weight]
  have hcard (v : Fin p.val) : ((#{j : Fin b.val | owner t (oldIndex v j) = i}:ℕ):ℝ) =
      ∑ j : Fin b.val, g (oldIndex v j) := by simp [g, sum_boole]
  simp_rw [hcard]
  have hcard' : ((#{j : Fin b.val | owner t j = i}:ℕ):ℝ) = ∑ j : Fin b.val, g j := by
    simp [g,sum_boole]
  rw [hcard', ← mul_sum, ← sum_div, hre, ← mul_sum]
  have hb : (b.val:ℝ) ≠ 0 := (Nat.cast_pos.mpr b.2).ne'
  have hp : (p.val:ℝ) ≠ 0 := (Nat.cast_pos.mpr p.2).ne'
  field_simp

end CubeJohnNirenberg.ProductEstimate
