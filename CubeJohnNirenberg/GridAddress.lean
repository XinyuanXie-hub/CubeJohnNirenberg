module

public import CubeJohnNirenberg.CubeSubdivision
import Mathlib.Data.List.Sections
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory
variable {n : ℕ}

/-- A cell of the regular grid in Q, addressed by integer coordinate offsets. -/
noncomputable def regularCell (Q : Cube n) (m : ℕ+) (a : Fin n → ℕ) : Cube n where
  lower i := Q.lower i + a i * (Q.side / (m.val : ℝ))
  side := Q.side / (m.val : ℝ)
  side_pos := div_pos Q.side_pos (Nat.cast_pos.mpr m.2)

theorem regularCell_comp (Q : Cube n) (m b : ℕ+) (a v : Fin n → ℕ) :
    regularCell (regularCell Q m a) b v =
      regularCell Q (m*b) (fun i ↦ a i * b.val + v i) := by
  have hm : (m.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr m.2).ne'
  have hb : (b.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.2).ne'
  unfold regularCell
  congr 1
  case e_lower =>
    funext i
    simp only [PNat.mul_coe, Nat.cast_add, Nat.cast_mul]
    field_simp
    ring
  case e_side =>
    simp [div_div]

theorem regularCell_one (Q : Cube n) : regularCell Q 1 (fun _ ↦ 0) = Q := by
  cases Q
  simp [regularCell]

theorem mem_children_iff {P W : Cube n} {b : ℕ+} :
    W ∈ children P b ↔ ∃ a : Fin n → Fin b.val, W = regularCell P b (fun i ↦ (a i).val) := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    have hlen : v.length = n := by simpa using List.mem_sections_length hv
    have hm (i : Fin n) : v[i.val]! < b.val := by
      have hi : i.val < v.length := hlen.symm ▸ i.isLt
      have h := (List.mem_sections.mp hv).get (i:=i.val) hi (by simp)
      simpa [List.get_eq_getElem, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h
    exact ⟨fun i ↦ ⟨v[i.val]!,hm i⟩, rfl⟩
  · rintro ⟨a, rfl⟩
    let v := List.ofFn fun i ↦ (a i).val
    apply List.mem_map.mpr
    refine ⟨v,List.mem_sections.mpr ?_, ?_⟩
    · apply List.forall₂_iff_get.2
      exact ⟨by simp [v], fun _ _ _ ↦ by simp [v,List.get_eq_getElem]⟩
    · simp [v, regularCell]

/-- The full grid for a mixed-radix schedule depends only on its product. -/
theorem mem_fullGrid_iff {Q W : Cube n} (bs : List ℕ+) :
    W ∈ fullGrid Q bs ↔
      ∃ a : Fin n → Fin bs.prod.val, W = regularCell Q bs.prod (fun i ↦ (a i).val) := by
  induction bs generalizing Q with
  | nil =>
    simp only [fullGrid, List.mem_singleton, List.prod_nil]
    constructor
    · rintro rfl; exact ⟨fun _ ↦ 0, (regularCell_one _).symm⟩
    · rintro ⟨a,rfl⟩
      have h : (fun i ↦ (a i).val) = fun _ ↦ 0 := by funext i; exact congrArg Fin.val (Fin.eq_zero (a i))
      rw [h,regularCell_one]
  | cons b bs ih =>
    simp only [List.prod_cons, fullGrid, List.mem_flatMap, ih, mem_children_iff]
    have hs : 0 < bs.prod.val := bs.prod.2
    constructor
    · rintro ⟨C,⟨a,rfl⟩,v,rfl⟩
      rw [regularCell_comp]
      refine ⟨fun i ↦ ⟨(a i).val * bs.prod.val + (v i).val, ?_⟩,rfl⟩
      calc (a i).val * bs.prod.val + (v i).val < (a i).val * bs.prod.val + bs.prod.val :=
             Nat.add_lt_add_left (v i).isLt _
           _ = ((a i).val+1) * bs.prod.val := (Nat.succ_mul ..).symm
           _ ≤ b.val * bs.prod.val := Nat.mul_le_mul_right _ (a i).isLt
    · rintro ⟨v,rfl⟩
      let a (i : Fin n) : Fin b.val := ⟨(v i).val / bs.prod.val,
        (Nat.div_lt_iff_lt_mul hs).mpr (v i).isLt⟩
      let c (i : Fin n) : Fin bs.prod.val := ⟨(v i).val % bs.prod.val,Nat.mod_lt _ hs⟩
      refine ⟨_,⟨a,rfl⟩,c,?_⟩
      rw [regularCell_comp]
      congr 1
      funext i
      exact (Nat.div_add_mod' (v i).val bs.prod.val).symm

end CubeJohnNirenberg.AlgorithmC
