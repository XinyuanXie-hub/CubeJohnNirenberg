module

public import CubeJohnNirenberg.CoordinateStopping
public import CubeJohnNirenberg.RectanglePairs
import Mathlib.Tactic

/-! Coordinate cylinders as geometric intermediate rectangles in a refinement round. -/

@[expose] public section
namespace CubeJohnNirenberg.ProductEstimate

open MeasureTheory Finset Grouping AlgorithmC

variable {n : ℕ}

private def remainingArity (p : ℕ+) (S : Finset (Fin n)) (i : Fin n) : ℕ+ :=
  if i ∈ S then p else 1

private def currentGrid (A p : ℕ+) (S : Finset (Fin n)) (i : Fin n) : ℕ+ :=
  if i ∈ S then A else A*p

private def digit {p : ℕ+} (S : Finset (Fin n)) (x : Fin n → Fin p.val)
    (v : ∀ i, Fin (remainingArity p S i).val) (i : Fin n) : Fin p.val :=
  ⟨if i ∈ S then (v i).val else (x i).val,by
    split
    · next h => simpa [remainingArity,h] using (v i).isLt
    · exact (x i).isLt⟩

private def mixedEquiv (p : ℕ+) (S : Finset (Fin n)) (x : Fin n → Fin p.val) :
    (∀ i, Fin (remainingArity p S i).val) ≃ ↥(cylinder S x) where
  toFun v := ⟨digit S x v,mem_cylinder.mpr fun i hi => Fin.ext (by simp [digit,hi])⟩
  invFun y i := ⟨if i ∈ S then (y.val i).val else 0,by
    by_cases h : i ∈ S <;> simp [remainingArity,h]⟩
  left_inv v := by
    funext i; apply Fin.ext
    by_cases h : i ∈ S
    · simp [h,digit]
    · have hh : (v i).val < 1 := by simpa [remainingArity,h] using (v i).isLt
      simp [h,show (v i).val=0 by omega]
  right_inv y := by
    apply Subtype.ext
    funext i; apply Fin.ext
    by_cases h : i ∈ S
    · simp [digit,h]
    · simpa only [digit,ite_eq_right h] using congrArg Fin.val ((mem_cylinder.mp y.property i h).symm)

private theorem sum_mixed {p : ℕ+} (S : Finset (Fin n)) (x : Fin n → Fin p.val)
    (f : (Fin n → Fin p.val) → ℝ) :
    (∑ v : ∀ i, Fin (remainingArity p S i).val, f (digit S x v)) =
      ∑ y ∈ cylinder S x, f y := by
  rw [sum_subtype (cylinder S x) (fun _ => Iff.rfl)]
  exact (mixedEquiv p S x).sum_comp (fun y => f y.val)

private theorem uniform_weight (p : ℕ+) (S : Finset (Fin n)) :
    (∏ i, 1/((remainingArity p S i).val:ℝ)) = 1 / (p.val:ℝ)^S.card := by
  rw [prod_div_distrib]
  simp [remainingArity,apply_ite]

private def currentAddr (A p : ℕ+) (S : Finset (Fin n)) (t : Fin n → Fin A.val)
    (x : Fin n → Fin p.val) (i : Fin n) : Fin (currentGrid A p S i).val :=
  ⟨if i ∈ S then (t i).val else (t i).val * p.val + (x i).val, by
    by_cases h : i ∈ S
    · simp [currentGrid,h]
    · simp only [h,ite_false,currentGrid,PNat.mul_coe]
      calc
        (t i).val*p.val+(x i).val < (t i).val*p.val+p.val := Nat.add_lt_add_left (x i).isLt _
        _ = ((t i).val+1)*p.val := (Nat.succ_mul ..).symm
        _ ≤ A.val*p.val := Nat.mul_le_mul_right _ (t i).isLt⟩

private noncomputable def roundCell (Q : Cube n) (A p : ℕ+) (t : Fin n → Fin A.val)
    (x : Fin n → Fin p.val) : Cube n :=
  regularCell Q (A*p) (fun i => (t i).val*p.val+(x i).val)

private theorem finished_rect (Q : Cube n) (A p : ℕ+) (t : Fin n → Fin A.val)
    (S : Finset (Fin n)) (x : Fin n → Fin p.val) (v : ∀ i, Fin (remainingArity p S i).val) :
    gridRect Q (fun i => currentGrid A p S i * remainingArity p S i)
      (fun i => (currentAddr A p S t x i).val * (remainingArity p S i).val + (v i).val) =
    axis (roundCell Q A p t (digit S x v)) := by
  funext i
  simp only [gridRect,roundCell,axis_of_regularCell]
  by_cases h : i ∈ S
  · simp [currentGrid,remainingArity,currentAddr,digit,h]
  · have hh : (v i).val < 1 := by simpa [remainingArity,h] using (v i).isLt
    simp [currentGrid,remainingArity,currentAddr,digit,h,show (v i).val=0 by omega]

private theorem density_axis (D : Set (Fin n → ℝ)) (Q : Cube n) :
    Rect.density D (axis Q) = density D Q := rfl

/-- The mass and moment hypotheses of the coordinate stopping argument hold
on every intermediate rectangle of the actual refinement. -/
private theorem cylinder_estimates (Q : Cube n) (b A p : ℕ+)
    (t : Fin n → Fin A.val) (B : Finset (Fin n → Fin b.val))
    (hb : b.val ∈ ([2,3,5,7] : List ℕ)) (hp : p.val ∈ ([2,3,5,7] : List ℕ)) (hne : b.val ≠ p.val)
    (mode : p.val=2 ∨ b.val=2 ∨ b.val≤A.val) (S : Finset (Fin n)) (x : Fin n → Fin p.val) :
    let D := oldUnion Q b B
    let avg := Rect.density D (gridRect Q (currentGrid A p S) (fun i => (currentAddr A p S t x i).val))
    let f (y : Fin n → Fin p.val) := density D (roundCell Q A p t y)
    ((cylinder S x).card:ℝ)*avg = ∑ y ∈ cylinder S x, f y ∧
      (∑ y ∈ cylinder S x, (f y)^2) ≤ ((cylinder S x).card:ℝ)*avg^(22/21:ℝ) := by
  let D := oldUnion Q b B
  let av := Rect.density D (gridRect Q (currentGrid A p S) (fun i => (currentAddr A p S t x i).val))
  let f (y : Fin n → Fin p.val) := density D (roundCell Q A p t y)
  have hmodes i : Permitted (currentGrid A p S i) b (remainingArity p S i) := by
    by_cases h : i ∈ S
    · simp only [currentGrid,remainingArity,ite_eq_left h]
      exact Or.inr ⟨hp,hne,mode⟩
    · simp [currentGrid,remainingArity,h,Permitted]
  have h₁ := geometric_mean Q b (currentGrid A p S) (remainingArity p S) (currentAddr A p S t x) B
  have h₂ := geometric_pairs Q b _ _ (currentAddr A p S t x) B B hb hmodes
  dsimp only at h₁ h₂
  simp_rw [finished_rect,density_axis,uniform_weight] at h₁ h₂
  change (∑ v, (1/(p.val:ℝ)^S.card)* f (digit S x v)) = av at h₁
  change (∑ v, (1/(p.val:ℝ)^S.card)*f (digit S x v)*f (digit S x v)) ≤ (av*av)^(11/21:ℝ) at h₂
  simp_rw [mul_assoc, ← sq] at h₂
  rw [← mul_sum,sum_mixed] at h₁
  rw [← mul_sum,sum_mixed S x (fun y => (f y)^2)] at h₂
  have hp₀ : (0:ℝ) < (p.val:ℝ)^S.card := pow_pos (Nat.cast_pos.mpr p.2) _
  have ha₀ : 0 ≤ av := div_nonneg measureReal_nonneg (Rect.volume_pos _).le
  rw [← Real.rpow_natCast_mul ha₀] at h₂
  norm_num at h₂
  dsimp only
  rw [card_cylinder]
  push_cast
  constructor
  · change _ * av = ∑ y ∈ cylinder S x, f y
    have he := (div_eq_iff hp₀.ne').mp (show (∑ y ∈ cylinder S x, f y) / (p.val:ℝ)^S.card = av by
      simpa only [one_div_mul_eq_div] using h₁)
    linarith
  · change (∑ y ∈ cylinder S x, (f y)^2) ≤ _ * av^(22/21:ℝ)
    have he := (div_le_iff₀ hp₀).mp (show (∑ y ∈ cylinder S x, (f y)^2)/(p.val:ℝ)^S.card ≤ av^(22/21:ℝ) by
      simpa only [div_eq_inv_mul] using h₂)
    linarith


private theorem sum_filtered {X : Type*} (xs : List X) (test : X → Prop)
    [DecidablePred test] (w : X → ℝ) :
    ((xs.filter fun x => decide (test x)).map w).sum =
      (xs.map fun x => if test x then w x else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => by_cases h : test x <;> simp [h,ih]

/-- Energy on all kept children of one actual refinement parent. The coordinate
stopping proof consumes the pair bound only until the first marking level. -/
theorem round_energy (Q : Cube n) (b A p : ℕ+) (t : Fin n → Fin A.val)
    (B : Finset (Fin n → Fin b.val)) (hb : b.val ∈ ([2,3,5,7] : List ℕ))
    (hp : p.val ∈ ([2,3,5,7] : List ℕ)) (hne : b.val ≠ p.val)
    (mode : p.val=2 ∨ b.val=2 ∨ b.val≤A.val)
    {cutoff : ℝ} (hc : 0 < cutoff) (hc' : cutoff ≤ 1)
    (hstart : density (oldUnion Q b B) (regularCell Q A (fun i => (t i).val)) < cutoff) :
    let D := oldUnion Q b B
    let P := regularCell Q A (fun i => (t i).val)
    let cs := (children P p).filter (fun W => decide (cutoff ≤ density D W))
    (cs.map (fun W => volume.real W.carrier * (density D W)^2)).sum ≤
      6*cutoff^(1/21:ℝ)*(cs.map (fun W => volume.real (D ∩ W.carrier))).sum := by
  classical
  let D := oldUnion Q b B
  let P := regularCell Q A (fun i => (t i).val)
  let f (y : Fin n → Fin p.val) := density D (roundCell Q A p t y)
  let avg (S : Finset (Fin n)) (x : Fin n → Fin p.val) :=
    Rect.density D (gridRect Q (currentGrid A p S) (fun i => (currentAddr A p S t x i).val))
  let x₀ (i : Fin n) : Fin p.val := ⟨0,p.2⟩
  have hstart' : avg univ x₀ < cutoff := by
    have er : gridRect Q (currentGrid A p univ) (fun i => (currentAddr A p univ t x₀ i).val) = axis P := by
      funext i
      simp [gridRect,P,axis_of_regularCell,currentGrid,currentAddr]
    unfold avg; rw [er, density_axis]; exact hstart
  have hp7 : p.val ≤ 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h <;> omega
  have hstop := coordinate_stopping f avg hc hc' p.2 hp7 (fun x => density_nonneg _ _)
    (fun S x => (cylinder_estimates Q b A p t B hb hp hne mode S x).1)
    (fun S x => (cylinder_estimates Q b A p t B hb hp hne mode S x).2)
    univ x₀ (by linarith)
  have heu : cylinder univ x₀ = univ := by ext; simp [mem_cylinder]
  rw [heu] at hstop
  let vol := (Q.side / ((A*p).val:ℝ))^n
  have hv : 0 ≤ vol := pow_nonneg (div_nonneg Q.side_pos.le (by positivity)) _
  have hv' (x : Fin n → Fin p.val) : volume.real (roundCell Q A p t x).carrier = vol := by
    rw [Cube.volumeReal_carrier]; rfl
  have hmass (x : Fin n → Fin p.val) :
      volume.real (D ∩ (roundCell Q A p t x).carrier) = vol * f x := by
    dsimp [f,density]
    rw [← hv' x]
    field_simp [(roundCell Q A p t x).volumeReal_carrier_pos.ne']
  dsimp only
  change (((children P p).filter (fun W => decide (cutoff ≤ density D W))).map
      (fun W => volume.real W.carrier * (density D W)^2)).sum ≤ _
  rw [sum_filtered, sum_filtered,children_sum,children_sum]
  change (∑ x : Fin n → Fin p.val, if cutoff ≤ density D (regularCell P p (fun i => (x i).val)) then
    volume.real (regularCell P p (fun i => (x i).val)).carrier * (density D (regularCell P p (fun i => (x i).val)))^2 else 0) ≤ _
  simp only [P,regularCell_comp]
  change (∑ x : Fin n → Fin p.val, if cutoff ≤ f x then volume.real (roundCell Q A p t x).carrier * (f x)^2 else 0) ≤
    6*cutoff^(1/21:ℝ) * ∑ x : Fin n → Fin p.val, if cutoff ≤ f x then volume.real (D ∩ (roundCell Q A p t x).carrier) else 0
  simp_rw [hv',hmass]
  simp only [← mul_ite_zero,← mul_sum]
  calc
    _ ≤ vol * (6*cutoff^(1/21:ℝ) * (∑ x : Fin n → Fin p.val, if cutoff ≤ f x then f x else 0)) :=
      mul_le_mul_of_nonneg_left hstop hv
    _ = _ := by ring

end CubeJohnNirenberg.ProductEstimate
