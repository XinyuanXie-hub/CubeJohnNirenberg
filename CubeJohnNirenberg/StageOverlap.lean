module

public import CubeJohnNirenberg.EndpointCount
public import CubeJohnNirenberg.StageOrthogonality
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC
open Schedule AdaptiveGrid Finset
open scoped Classical

/-- The expected endpoint count on the precise Haar cell used at stage K. -/
theorem stage_endpoint_overlap (K : ℕ) (l : Fin (5*K)) (x : Point (5*K)) :
    ∑ t ∈ splitIndices K, splitWeight K t * ∑ i ∈ Finset.range K,
      (if i < l ∧ hits (stageEndpoints K t i) l (address (5*K) l x) then (1:ℝ) else 0) ≤ 2^29 := by
  classical
  let j := address (5*K) l x
  let a := (j : ℝ) / Endpoint.denominator l
  have ongrid : Endpoint.OnGrid l a := ⟨j, by simp [a]⟩
  have endpoint : a + Endpoint.mesh l = ((j : ℝ)+1) / Endpoint.denominator l := by
    simp only [a,Endpoint.mesh,add_div]
  have test (t : ℕ × ℕ) (i : ℕ) :
      hits (stageEndpoints K t i) l j ↔ Endpoint.splitHits K l i a t := by
    unfold hits Endpoint.splitHits
    simp only [Set.mem_Ioo,endpoint]
    constructor
    · rintro ⟨z,hz,hleft,hright⟩
      exact ⟨z,⟨hleft,hright⟩,hz⟩
    · rintro ⟨z,⟨hleft,hright⟩,hz⟩
      exact ⟨z,hz,hleft,hright⟩
  have count (t : ℕ × ℕ) :
      (∑ i ∈ Finset.range K, if i < l ∧ hits (stageEndpoints K t i) l j then (1:ℝ) else 0) =
      (((Finset.range (min K (l : ℕ))).filter (fun i => Endpoint.splitHits K l i a t)).card : ℝ) := by
    have eq : (Finset.range K).filter (fun (i : ℕ) => i < (l : ℕ) ∧ hits (stageEndpoints K t i) l j) =
        (Finset.range (min K (l:ℕ))).filter (fun i => Endpoint.splitHits K l i a t) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff,test]
      tauto
    rw [← eq,Finset.card_filter,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
  apply le_trans _ (Endpoint.expected_endpoint_overlap K l ongrid).le
  exact le_of_eq (Finset.sum_congr rfl fun t _ => congrArg (splitWeight K t * ·) (count t))

end CubeJohnNirenberg.AlgorithmC
