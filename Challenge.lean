module

public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# The John–Nirenberg inequality on cubes

The draft's Theorem 2 follows from finite termination of Algorithm C. The termination
theorem records the cube returned and its two density bounds. Volume is
Lebesgue measure.
-/

@[expose] public section

namespace CubeJohnNirenberg

open MeasureTheory

/-- A closed, axis-parallel cube with positive side length. -/
structure Cube (n : ℕ) where
  lower : Fin n → ℝ
  side : ℝ
  side_pos : 0 < side

variable {n : ℕ}

def Cube.carrier (Q : Cube n) : Set (Fin n → ℝ) :=
  Set.Icc Q.lower (fun i => Q.lower i + Q.side)

/-- The fraction of W occupied by A. -/
noncomputable def density (A : Set (Fin n → ℝ)) (W : Cube n) : ℝ :=
  volume.real (A ∩ W.carrier) / volume.real W.carrier

/-- The BMO seminorm N on Q is the least upper bound of the mean oscillations
over all subcubes, including Q itself. -/
def HasBMOSeminorm (f : (Fin n → ℝ) → ℝ) (Q : Cube n) (N : ℝ) : Prop :=
  IntegrableOn f Q.carrier ∧
    IsLUB {a : ℝ | ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      a = ⨍ x in W.carrier, |f x - (⨍ y in W.carrier, f y)|} N

/-- Theorem 1. John–Nirenberg on a cube, with prefactor 2. -/
theorem theorem1 (hn : 0 < n) (Q : Cube n) (f : (Fin n → ℝ) → ℝ) {N t : ℝ}
    (hf : HasBMOSeminorm f Q N) (hN : 0 < N) (ht : 0 < t) :
    density {x | t < |f x - (⨍ y in Q.carrier, f y)|} Q ≤
      2 * Real.exp (-t / (2 ^ 759 * 43 * Real.exp 1 * N)) := by
  sorry

/-- E, F and G form a Lebesgue-measurable partition of Q.
Null measurability includes all subsets of Lebesgue-null sets. -/
structure MeasurablePartition (Q : Cube n) (E F G : Set (Fin n → ℝ)) : Prop where
  measurable_E : NullMeasurableSet E volume
  measurable_F : NullMeasurableSet F volume
  measurable_G : NullMeasurableSet G volume
  disjoint_EF : Disjoint E F
  disjoint_EG : Disjoint E G
  disjoint_FG : Disjoint F G
  cover : E ∪ F ∪ G = Q.carrier

variable {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}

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
return a balanced subcube or none. See §2.1 of the research draft (pp. 2–3). -/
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

/-- Finite termination in the draft's Theorem 5. At some finite budget K
its first return is a subcube W satisfying the required density tests.
Projecting this certificate onto W proves the draft's Theorem 2. -/
theorem algorithmC_terminates (hn : 0 < n) (hM : 0 < M)
    (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ (K : ℕ) (W : Cube n), AlgorithmC.run M Q E F G K = some W ∧
      W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) := by
  sorry

/-- Theorem 2 of the research draft. Three-set inequality for cubes. -/
theorem theorem4 (hn : 0 < n) (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hEF : 0 < min (volume.real E) (volume.real F))
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F)) :
    ∃ W : Cube n, W.carrier ⊆ Q.carrier ∧
      1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W) := by
  obtain ⟨_, W, _, hsub, hdensity⟩ := algorithmC_terminates hn hM parts hEF hG
  exact ⟨W, hsub, hdensity⟩

end CubeJohnNirenberg
