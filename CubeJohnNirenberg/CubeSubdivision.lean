module

public import CubeJohnNirenberg.Subdivision
public import CubeJohnNirenberg.CubeMeasure
import Mathlib.Data.List.Sections

@[expose] public section
namespace CubeJohnNirenberg
open MeasureTheory Set
variable {n : ℕ}

namespace AlgorithmC

private theorem exists_cell_index {b : ℕ+} {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ (b.val : ℝ)) :
    ∃ j : Fin b.val, (j.val : ℝ) ≤ u ∧ u ≤ j.val + 1 := by
  by_cases h : u < (b.val : ℝ)
  · exact ⟨⟨⌊u⌋₊, (Nat.floor_lt hu).2 h⟩, Nat.floor_le hu, (Nat.lt_floor_add_one u).le⟩
  · have hu' : u = (b.val : ℝ) := le_antisymm hb (le_of_not_gt h)
    subst u
    refine ⟨⟨b.val-1, Nat.sub_lt b.2 (by decide)⟩, ?_, ?_⟩ <;>
      rw [Nat.cast_sub (show 1 ≤ b.val from b.2)] <;> norm_num

theorem children_cover (P : Cube n) (b : ℕ+) {x : Fin n → ℝ} (hx : x ∈ P.carrier) :
    ∃ C ∈ children P b, x ∈ C.carrier := by
  let w := P.side / (b.val : ℝ)
  have hb : 0 < (b.val : ℝ) := Nat.cast_pos.mpr b.2
  have hw : 0 < w := div_pos P.side_pos hb
  have hw' : (b.val : ℝ) * w = P.side := by dsimp [w]; field_simp
  have bounds (i : Fin n) : ∃ j : Fin b.val, (j.val : ℝ) ≤ (x i - P.lower i) / w ∧
      (x i - P.lower i) / w ≤ j.val + 1 := by
    apply exists_cell_index (div_nonneg (sub_nonneg.2 (hx.1 i)) hw.le)
    exact (div_le_iff₀ hw).2 (by rw [hw']; linarith only [hx.2 i])
  choose j hj using bounds
  let v := List.ofFn fun i ↦ (j i).val
  have hmem : v ∈ (List.replicate n (List.range b.val)).sections := by
    apply List.mem_sections.2
    refine List.forall₂_iff_get.2 ⟨by simp [v], ?_⟩
    intro k hk _
    simp [List.get_eq_getElem, v]
  have hv (i : Fin n) : v[i.val]! = (j i).val := by
    simp [v]
  unfold children
  refine ⟨_, List.mem_map.mpr ⟨v, hmem, rfl⟩, ?_⟩
  change (∀ i, P.lower i + (v[i.val]! : ℝ) * w ≤ x i) ∧
         (∀ i, x i ≤ P.lower i + (v[i.val]! : ℝ) * w + w)
  constructor <;> intro i <;> rw [hv]
  · linarith only [(le_div_iff₀ hw).1 (hj i).1]
  · linarith only [(div_le_iff₀ hw).1 (hj i).2]

/-- The full grid, including descendants of children that a stopping search would keep. -/
noncomputable def fullGrid (Q : Cube n) : List ℕ+ → List (Cube n)
  | [] => [Q]
  | b :: bs => (children Q b).flatMap fun C ↦ fullGrid C bs

theorem fullGrid_cover {Q : Cube n} (schedule : List ℕ+) {x : Fin n → ℝ} (hx : x ∈ Q.carrier) :
    ∃ C ∈ fullGrid Q schedule, x ∈ C.carrier := by
  induction schedule generalizing Q with
  | nil => exact ⟨Q, by simp [fullGrid], hx⟩
  | cons b bs ih =>
    obtain ⟨C, hC, hx⟩ := children_cover Q b hx
    obtain ⟨W, hW, hx⟩ := ih hx
    exact ⟨W, List.mem_flatMap.mpr ⟨C, hC, hW⟩, hx⟩

theorem child_side {Q C : Cube n} {b : ℕ+} (hC : C ∈ children Q b) :
    C.side = Q.side / (b.val : ℝ) := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hC
  rfl

theorem fullGrid_side_bound {Q C : Cube n} {bs : List ℕ+}
    (hb : ∀ b ∈ bs, 2 ≤ b.val) (hC : C ∈ fullGrid Q bs) :
    C.side ≤ Q.side * (1/2 : ℝ)^bs.length := by
  induction bs generalizing Q with
  | nil =>
    obtain rfl : C = Q := by simpa [fullGrid] using hC
    simp
  | cons b bs ih =>
    obtain ⟨P, hP, hC⟩ := List.mem_flatMap.mp hC
    have h := ih (Q := P) (fun p h ↦ hb p (List.mem_cons_of_mem _ h)) hC
    have hb' : (2:ℝ) ≤ b.val := by exact_mod_cast hb b List.mem_cons_self
    have hw : P.side ≤ Q.side / 2 := by
      rw [child_side hP]
      exact div_le_div_of_nonneg_left Q.side_pos.le (by norm_num) hb'
    calc C.side ≤ P.side * (1/2:ℝ)^bs.length := h
         _ ≤ (Q.side/2) * (1/2:ℝ)^bs.length := by gcongr
         _ = _ := by rw [List.length_cons, pow_succ]; ring

def cycleSchedule (k : ℕ) : List ℕ+ := (List.range k).map fun i ↦ primes[i%4]!

theorem exists_cyclic_mesh_lt (Q : Cube n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ C ∈ fullGrid Q (cycleSchedule k), C.side < δ := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ Q.side_pos) (by norm_num : (1/2:ℝ)<1)
  refine ⟨k, fun C hc ↦ ?_⟩
  have hb (b : ℕ+) (h : b ∈ cycleSchedule k) : 2 ≤ b.val := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    have hm := Nat.mod_lt i (by decide : 0 < 4)
    interval_cases h' : i % 4 <;> decide
  have hh := fullGrid_side_bound hb hc
  simp only [cycleSchedule, List.length_map, List.length_range] at hh
  exact hh.trans_lt (by linarith only [(lt_div_iff₀ Q.side_pos).1 hk])

end AlgorithmC
end CubeJohnNirenberg
