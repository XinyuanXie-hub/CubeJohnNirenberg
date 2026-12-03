module

public import CubeJohnNirenberg.GridIntegral
public import CubeJohnNirenberg.StoppingDisjoint
public import CubeJohnNirenberg.EndpointGeometry
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set Finset
variable {n : ℕ}

theorem stoppedFamilies_append (H : Set (Fin n → ℝ)) (h : ℝ) (a b : List ℕ+)
    (ps : List (Cube n)) :
    stoppedFamilies H h (a++b) ps =
      stoppedFamilies H h a ps ++ stoppedFamilies H h b (remainder H h a ps) := by
  induction a generalizing ps with
  | nil => simp [stoppedFamilies,remainder]
  | cons k ks ih =>
    simp only [List.cons_append,stoppedFamilies,remainder,List.append_assoc]
    simp only [ih,List.flatMap_map]

def primaryArity (i : ℕ) : ℕ+ := primes[i%4]!

noncomputable def primaryFamily (H : Set (Fin n → ℝ)) (h : ℝ) (i : ℕ) (P : Cube n) :
    Family n :=
  ⟨P,primaryArity i,((children P (primaryArity i)).partition fun C ↦ decide (h ≤ density H C)).1⟩

noncomputable def primaryParents (H : Set (Fin n → ℝ)) (h : ℝ) (Q : Cube n) (i : ℕ) :=
  remainder H h (cycleSchedule i) [Q]

theorem primary_by_level (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) :
    primary M Q E F G k =
      (List.range k).flatMap fun j ↦
        (primaryParents (smaller Q E F ∪ G) (cutoff M/2) Q j).map
          (primaryFamily (smaller Q E F ∪ G) (cutoff M/2) j) := by
  change stoppedFamilies _ _ (cycleSchedule k) [Q] = _
  induction k with
  | zero => simp [cycleSchedule,stoppedFamilies]
  | succ k ih =>
    have eq : cycleSchedule (k+1) = cycleSchedule k ++ [primaryArity k] := by
      simp [cycleSchedule,List.range_succ,primaryArity]
    rw [eq,stoppedFamilies_append,ih,List.range_succ,List.flatMap_append]
    simp [stoppedFamilies, primaryFamily, primaryParents, Function.comp_def]

theorem primaryParent_address {H : Set (Fin n → ℝ)} {h : ℝ} {Q P : Cube n} {i : ℕ}
    (hp : P ∈ primaryParents H h Q i) :
    ∃ a : Fin n → Fin (cycleSchedule i).prod.val,
      P = regularCell Q (cycleSchedule i).prod (fun j ↦ (a j).val) := by
  obtain ⟨R,hr,hR⟩ := remainder_in_fullGrid hp
  obtain rfl : R = Q := by simpa using hr
  exact (mem_fullGrid_iff _).mp hR

theorem primaryParents_pairwise (H : Set (Fin n → ℝ)) (h : ℝ) (Q : Cube n) (i : ℕ) :
    (primaryParents H h Q i).Pairwise (fun C D ↦ AEDisjoint volume C.carrier D.carrier) :=
  (List.pairwise_append.mp (kept_remainder_aedisjoint H h (cycleSchedule i)
    (parents := [Q]) (by simp))).2.1

theorem primaryParents_nodup (H : Set (Fin n → ℝ)) (h : ℝ) (Q : Cube n) (i : ℕ) :
    (primaryParents H h Q i).Nodup := by
  apply (primaryParents_pairwise H h Q i).imp
  rintro P _ hd rfl
  have hz : volume (P.carrier ∩ P.carrier) = 0 := hd
  have hp := P.volumeReal_carrier_pos
  simp [Set.inter_self] at hz
  simp [Measure.real_def,hz] at hp

theorem denominator_eq (i : ℕ) : (cycleSchedule i).prod.val = Endpoint.denominator i := by
  change ((cycleSchedule i).prod).val = ((cycleSchedule i).map PNat.val).prod
  induction cycleSchedule i with
  | nil => rfl
  | cons p ps ih => simpa [PNat.mul_coe] using congrArg (p.val * ·) ih

end CubeJohnNirenberg.AlgorithmC
