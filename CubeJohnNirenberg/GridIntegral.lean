module

public import CubeJohnNirenberg.GridAddress
public import CubeJohnNirenberg.Boundary
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Finset
variable {n : ℕ}

theorem regularCell_injective (Q : Cube n) (m : ℕ+) :
    Function.Injective (regularCell Q m) := by
  intro a b h
  funext i
  have hl := congrArg (fun C : Cube n ↦ C.lower i) h
  have hp : 0 < Q.side / (m.val : ℝ) := div_pos Q.side_pos (Nat.cast_pos.mpr m.2)
  change Q.lower i + (a i : ℝ) * _ = Q.lower i + (b i : ℝ) * _ at hl
  exact_mod_cast (mul_right_cancel₀ hp.ne' (add_left_cancel hl))

theorem children_nodup (Q : Cube n) (b : ℕ+) : (children Q b).Nodup := by
  apply (children_aedisjoint Q b).imp
  rintro C D hd rfl
  have h : volume (C.carrier ∩ C.carrier) = 0 := hd
  rw [Set.inter_self] at h
  have hp := C.volumeReal_carrier_pos
  simp [Measure.real_def,h] at hp

theorem children_sum (Q : Cube n) (b : ℕ+) (f : Cube n → ℝ) :
    ((children Q b).map f).sum =
      ∑ a : Fin n → Fin b.val, f (regularCell Q b (fun i ↦ (a i).val)) := by
  classical
  let C (a : Fin n → Fin b.val) := regularCell Q b (fun i ↦ (a i).val)
  have hC : Function.Injective C := by
    intro a c h
    have eq := regularCell_injective Q b h
    funext i
    exact Fin.ext (congrFun eq i)
  have perm : (children Q b).Perm (Finset.univ.toList.map C) := by
    refine (List.perm_ext_iff_of_nodup (children_nodup Q b)
      (List.Nodup.map hC Finset.univ.nodup_toList)).2 ?_
    intro W
    simp [mem_children_iff, C, eq_comm]
  rw [(perm.map f).sum_eq, List.map_map, Finset.sum_map_toList]
  rfl

/-- Volume on any coarse cell is the sum of the volumes in the finer
addressed cells. The set A may be arbitrary. -/
theorem regularCell_mass (A : Set (Fin n → ℝ)) (Q : Cube n) (m b : ℕ+) (a : Fin n → ℕ) :
    ∑ v : Fin n → Fin b.val,
      volume.real (A ∩ (regularCell Q (m*b) (fun i ↦ a i * b.val + (v i).val)).carrier) =
      volume.real (A ∩ (regularCell Q m a).carrier) := by
  have h := children_mass (regularCell Q m a) b A
  simpa only [children_sum, regularCell_comp] using h

/-- Density of A on a coarse cell equals the uniform mean of its densities
on the fine grid, even when the coarse cell belongs to a different schedule. -/
theorem regularCell_density (A : Set (Fin n → ℝ)) (Q : Cube n) (m b : ℕ+) (a : Fin n → ℕ) :
    ((∑ v : Fin n → Fin b.val,
      density A (regularCell Q (m*b) (fun i ↦ a i*b.val + (v i).val))) / (b.val : ℝ)^n) =
      density A (regularCell Q m a) := by
  let V : ℝ := (Q.side / (m.val : ℝ))^n
  have hV : 0 < V := pow_pos (div_pos Q.side_pos (Nat.cast_pos.mpr m.2)) n
  have hb : (b.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr b.2).ne'
  have hsmall (c : Fin n → ℕ) : volume.real (regularCell Q (m*b) c).carrier = V / (b.val : ℝ)^n := by
    rw [Cube.volumeReal_carrier]
    simp [regularCell, V, ← div_div, div_pow]
  simp only [density, hsmall, ← Finset.sum_div, regularCell_mass]
  rw [Cube.volumeReal_carrier]
  change _ / (V / (b.val : ℝ)^n) / (b.val : ℝ)^n = _ / V
  field_simp

end CubeJohnNirenberg.AlgorithmC
