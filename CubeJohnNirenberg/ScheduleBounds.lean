module

public import CubeJohnNirenberg.SchedulePacking
public import CubeJohnNirenberg.CubeSubdivision
import Mathlib.Tactic.IntervalCases

public section
namespace CubeJohnNirenberg.AlgorithmC

theorem prime_bounds {p : ℕ+} (hp : p ∈ primes) : 2 ≤ p.val ∧ p.val ≤ 7 := by
  rcases (show p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 by simpa [primes] using hp)
    with rfl | rfl | rfl | rfl <;> decide

theorem cycleSchedule_prime {k : ℕ} {p : ℕ+} (hp : p ∈ cycleSchedule k) : p ∈ primes := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  have h := Nat.mod_lt i (by decide : 0 < 4)
  interval_cases h' : i % 4 <;> decide

theorem cycleSchedule_bounds {k : ℕ} {b : ℕ+} (hb : b ∈ cycleSchedule k) :
    2 ≤ b.val ∧ b.val ≤ 7 := prime_bounds (cycleSchedule_prime hb)

private theorem refinement_shape {b : ℕ+} {k : ℕ} {s : List ℕ+}
    (hs : s ∈ refinementSequences b k) :
    ∃ left right : ℕ,
      s = ((Schedule.labels k).map (Schedule.labels k).mergeSort.idxOf).map
        (fun r => (primes.erase b)[if r < left then 0 else if r < right then 1 else 2]!) := by
  obtain ⟨left, _, hl⟩ := List.mem_flatMap.mp hs
  obtain ⟨right, _, heq⟩ := List.mem_map.mp hl
  refine ⟨left, right, ?_⟩
  rw [← Schedule.raw_labels_eq k]
  exact heq.symm

theorem refinementSequence_length {b : ℕ+} {k : ℕ} {s : List ℕ+}
    (hs : s ∈ refinementSequences b k) : s.length = k := by
  obtain ⟨_, _, rfl⟩ := refinement_shape hs
  simp

/-- The old arity is excluded from all refinement entries. -/
theorem refinementSequence_allowed {b : ℕ+} {k : ℕ} {s : List ℕ+}
    (hb : b ∈ primes) (hs : s ∈ refinementSequences b k) {q : ℕ+} (hq : q ∈ s) :
    q ∈ primes.erase b := by
  obtain ⟨left, right, rfl⟩ := refinement_shape hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
  let i := if r < left then 0 else if r < right then 1 else 2
  have hlen : (primes.erase b).length = 3 := by rw [List.length_erase_of_mem hb]; decide
  have bound : i < (primes.erase b).length := by
    rw [hlen]
    dsimp only [i]
    split <;> first | decide | split <;> decide
  change (primes.erase b)[i]! ∈ primes.erase b
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem bound, Option.getD_some]
  exact List.getElem_mem bound

theorem refinementSequence_bounds {b : ℕ+} {k : ℕ} {s : List ℕ+}
    (hb : b ∈ primes) (hs : s ∈ refinementSequences b k) {q : ℕ+} (hq : q ∈ s) :
    2 ≤ q.val ∧ q.val ≤ 7 :=
  prime_bounds (List.mem_of_mem_erase (refinementSequence_allowed hb hs hq))

end CubeJohnNirenberg.AlgorithmC
