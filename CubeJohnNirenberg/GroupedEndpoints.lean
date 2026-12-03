module

public import CubeJohnNirenberg.GroupedStage
public import CubeJohnNirenberg.PrimaryLevels
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.Grouping
open MeasureTheory Set AlgorithmC AlgorithmC.Endpoint
variable {n : ℕ}

/-- Physical coordinate at integer address a in a b-fold subdivision of P. -/
private noncomputable def point (P : Cube n) (j : Fin n) (a b : ℕ) : ℝ :=
  P.lower j + (a : ℝ) / b * P.side

private theorem point_lt_iff (P : Cube n) (j : Fin n) {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    point P j a b < point P j c d ↔ a * d < c * b := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [point, add_lt_add_iff_left, mul_lt_mul_iff_left₀ P.side_pos,
    div_lt_div_iff₀ hb' hd']
  exact_mod_cast Iff.rfl

private theorem axis_regular_lo (P : Cube n) (b : ℕ+) (a : Fin n → ℕ) (j : Fin n) :
    (axis (regularCell P b a) j).lo = point P j (a j) b.val := by
  unfold axis regularCell point
  ring

private theorem axis_regular_hi (P : Cube n) (b : ℕ+) (a : Fin n → ℕ) (j : Fin n) :
    (axis (regularCell P b a) j).hi = point P j (a j + 1) b.val := by
  unfold axis regularCell point
  push_cast
  ring

private theorem point_expand (P : Cube n) (j : Fin n) (a b : ℕ) (q : ℕ+) :
    point P j (a * q.val) (b * q.val) = point P j a b := by
  have hq : (q.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr q.2).ne'
  simp [point, mul_div_mul_right, hq]

private theorem denom_prod (s : List ℕ+) : s.prod.val = refinementDenom s := by
  induction s with
  | nil => rfl
  | cons p s ih => simpa [PNat.mul_coe, refinementDenom] using congrArg (p.val * ·) ih

noncomputable def coord (Q : Cube n) (j : Fin n) (v : ℝ) : ℝ := (v - Q.lower j)/Q.side

def EndpointsIn (Q : Cube n) (Γ : Set ℝ) (R : Rect n) : Prop :=
  ∀ j, coord Q j (R j).lo ∈ Γ ∧ coord Q j (R j).hi ∈ Γ

private theorem norm_point (Q P : Cube n) (j : Fin n) (a b i : ℕ)
    (hw : P.side / Q.side = mesh i) :
    coord Q j (point P j a b) = coord Q j (P.lower j) + (a:ℝ)*mesh i/b := by
  rw [← hw]
  unfold coord point
  ring

private theorem index_of_unfrozen {P C : Cube n} {b m : ℕ+} {a : Fin n → Fin m.val}
    (hC : C = regularCell P m (fun i => (a i).val)) (j : Fin n)
    (h : ¬Frozen (children P b) j (axis C j)) :
    ∃ c : ℕ, 0 < c ∧ c < b.val ∧ b.val * (a j).val < m.val * c ∧
      m.val * c < b.val * ((a j).val + 1) := by
  classical
  rw [Frozen] at h
  push Not at h
  obtain ⟨old, hold, hcross⟩ := h
  obtain ⟨idx,rfl⟩ := mem_children_iff.mp hold
  rw [Interval.settled_iff_no_interior_endpoint] at hcross
  push Not at hcross
  rw [hC, axis_regular_lo, axis_regular_hi, axis_regular_lo, axis_regular_hi] at hcross
  have index {c : ℕ} (h₁ : point P j (a j).val m.val < point P j c b.val)
      (h₂ : point P j c b.val < point P j ((a j).val+1) m.val) :
      0 < c ∧ c < b.val ∧ b.val * (a j).val < m.val*c ∧ m.val*c < b.val*((a j).val+1) := by
    have l := (point_lt_iff P j m.2 b.2).mp h₁
    have r := (point_lt_iff P j b.2 m.2).mp h₂
    have cp : 0 < c := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at l
    have csm : c < b.val := by
      apply Nat.lt_of_mul_lt_mul_right (a := m.val)
      exact r.trans_le ((Nat.mul_le_mul_right b.val (a j).isLt).trans_eq (Nat.mul_comm ..))
    exact ⟨cp, csm, (Nat.mul_comm ..).trans_lt (l.trans_eq (Nat.mul_comm ..)),
      (Nat.mul_comm ..).trans_lt (r.trans_eq (Nat.mul_comm ..))⟩
  by_cases hlo : point P j ((a j).val) m.val < point P j ((idx j).val) b.val ∧
      point P j ((idx j).val) b.val < point P j ((a j).val+1) m.val
  · exact ⟨_, index hlo.1 hlo.2⟩
  · have hhi : point P j ((a j).val) m.val < point P j ((idx j).val+1) b.val ∧
        point P j ((idx j).val+1) b.val < point P j ((a j).val+1) m.val := by grind
    exact ⟨_, index hhi.1 hhi.2⟩

private theorem new_endpoint {Q P : Cube n} {i : ℕ} {s pre post : List ℕ+} {q : ℕ+}
    (hs : s = pre ++ q :: post) (j : Fin n) (hx : OnGrid i (coord Q j (P.lower j)))
    (hw : P.side/Q.side = mesh i) (t c v : ℕ)
    (hc : 0 < c) (hb : c < arity i)
    (h₁ : arity i*t < pre.prod.val*c) (h₂ : pre.prod.val*c < arity i*(t+1))
    (hv₁ : q.val*t < v) (hv₂ : v < q.val*(t+1)) :
    coord Q j (point P j v (pre.prod.val*q.val)) ∈ groupedEndpoints i s := by
  refine Or.inr ⟨pre,q,post,coord Q j (P.lower j),c,t,v,hs,hx,hc,hb,?_,?_,hv₁,hv₂,?_⟩
  · simpa [denom_prod] using h₁
  · simpa [denom_prod] using h₂
  · rw [norm_point Q P j _ _ i hw, denom_prod]
    simp [refinementDenom]

/-- A step in an active coordinate inherits endpoints on the existing group
or introduces an interior endpoint in a parent interval crossing an old cut. -/
theorem groupStep_endpoints {Q P C V : Cube n} {i : ℕ} {s pre post : List ℕ+} {q b : ℕ+}
    {R : Rect n} (hs : s = pre ++ q :: post) (hb : b.val = arity i)
    (hx : ∀ j, OnGrid i (coord Q j (P.lower j))) (hw : P.side/Q.side = mesh i)
    (hp : C ∈ fullGrid P pre) (hv : V ∈ children C q)
    (hco : Compatible (children P b) C R) (he : EndpointsIn Q (groupedEndpoints i s) R) :
    EndpointsIn Q (groupedEndpoints i s) (groupStep (children P b) R V) := by
  classical
  intro j
  by_cases hf : Frozen (children P b) j (R j)
  · simpa only [groupStep, hf, ↓reduceIte] using he j
  simp only [groupStep, hf, ↓reduceIte]
  have heq := (hco j).2.resolve_right hf
  have hfr : ¬Frozen (children P b) j (axis C j) := heq ▸ hf
  obtain ⟨a,ha⟩ := (mem_fullGrid_iff pre).mp hp
  obtain ⟨c,hcp,hcb,hl,hr⟩ := index_of_unfrozen ha j hfr
  rw [hb] at hcb hl hr
  have hprev := he j
  rw [← heq, ha, axis_regular_lo, axis_regular_hi] at hprev
  obtain ⟨v,hv'⟩ := mem_children_iff.mp hv
  rw [hv',ha, regularCell_comp, axis_regular_lo, axis_regular_hi]
  simp only [PNat.mul_coe]
  have endpoint (z : ℕ) (hzlo : (a j).val*q.val ≤ z) (hzhi : z ≤ ((a j).val+1)*q.val) :
      coord Q j (point P j z (pre.prod.val*q.val)) ∈ groupedEndpoints i s := by
    rcases hzlo.eq_or_lt with h | h
    · rw [← h,point_expand]; exact hprev.1
    rcases hzhi.eq_or_lt with h' | h'
    · rw [h',point_expand]; exact hprev.2
    exact new_endpoint hs j (hx j) hw (a j).val c z hcp hcb hl hr
      (by simpa [Nat.mul_comm] using h) (by simpa [Nat.mul_comm] using h')
  have hvb := (v j).isLt
  constructor
  · apply endpoint <;> first | omega | (rw [Nat.add_mul, Nat.one_mul]; omega)
  · apply endpoint <;> first | omega | (rw [Nat.add_mul, Nat.one_mul]; omega)

end CubeJohnNirenberg.Grouping
