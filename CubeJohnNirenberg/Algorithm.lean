module

public import CubeJohnNirenberg.Basic

@[expose] public section

namespace CubeJohnNirenberg

namespace AlgorithmC

variable {n : ℕ}

def primes : List ℕ+ := [2, 3, 5, 7]

/-- Divide every edge into b equal parts, taking all n-tuples of offsets. -/
noncomputable def children (P : Cube n) (b : ℕ+) : List (Cube n) :=
  let width := P.side / (b.val : ℝ)
  let offsets := (List.replicate n (List.range b.val)).sections
  offsets.map fun v =>
    { lower := fun i => P.lower i + ((v[i.val]! : ℕ) : ℝ) * width
      side := width
      side_pos := div_pos P.side_pos (Nat.cast_pos.mpr b.2) }

/-- A parent remembers its original arity and the children kept there. -/
structure Family (n : ℕ) where
  parent : Cube n
  arity : ℕ+
  kept : List (Cube n)

/-- Keep children that reach density h and subdivide only the others. -/
noncomputable def stoppedFamilies (A : Set (Fin n → ℝ)) (h : ℝ) :
    List ℕ+ → List (Cube n) → List (Family n)
  | [], _ => []
  | b :: rest, parents =>
    let divided := parents.map fun P =>
      (P, (children P b).partition fun C => decide (h ≤ density A C))
    let families := divided.map fun (parent, kept, _) => (⟨parent, b, kept⟩ : Family n)
    let unfinished := divided.flatMap fun (_, _, below) => below
    families ++ stoppedFamilies A h rest unfinished

/-- Take the first k labels from the rows (1/2), (1/4, 3/4), (1/8, 3/8, …).
Two cuts in sorted order give three blocks. Assign the other three primes
to the blocks, then read the primes in the original round order. -/
def refinementSequences (b : ℕ+) (k : ℕ) : List (List ℕ+) :=
  let allowed := primes.erase b
  let labels := ((List.range (k.log2 + 1)).flatMap fun h =>
    (List.range (2 ^ h)).map fun m => ((2 * m + 1 : ℕ) : ℚ) / 2 ^ (h + 1)).take k
  let sorted := labels.mergeSort
  let ranks := labels.map sorted.idxOf
  (List.range (k + 1)).flatMap fun left =>
    (List.range' left (k + 1 - left)).map fun right =>
      ranks.map fun r =>
        let block := if r < left then 0 else if r < right then 1 else 2
        allowed[block]!

/-- Given a cube Q, a partition E, F, G, a parameter M, and a stage budget K,
return a balanced subcube or none. See §2.1 of the revised manuscript (p. 4). -/
noncomputable def run (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ))
    (K : ℕ) : Option (Cube n) := Id.run do
  if K = 0 then return none
  let (small, large) := if density E Q ≤ density F Q then (E, F) else (F, E)
  let H := small ∪ G
  let cutoff := 1 / ((2 : ℝ) ^ 18 * (1 + M)) ^ 42
  if cutoff / 2 ≤ density H Q then return some Q

  let firstBalanced (families : List (Family n)) := families.findSome? fun family =>
    family.kept.find? fun W =>
      decide (1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W))

  for k in List.range' 1 K do
    -- Search the 2,3,5,7 grid.
    let cycle := (List.range k).map fun i => primes[i % 4]!
    let families := stoppedFamilies H (cutoff / 2) cycle [Q]
    if let some W := firstBalanced families then return some W

    -- Refine each parent around its kept children with large-set density ≤ 1/2.
    for family in families do
      let listed := family.kept.filter fun C => decide (density large C ≤ 1 / 2)
      if listed.isEmpty then continue
      let D : Set (Fin n → ℝ) := {x | ∃ C ∈ listed, x ∈ C.carrier}
      for schedule in refinementSequences family.arity k do
        let refined := stoppedFamilies D cutoff schedule [family.parent]
        if let some W := firstBalanced refined then return some W
  return none

end AlgorithmC

end CubeJohnNirenberg
