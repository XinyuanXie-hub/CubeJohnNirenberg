module

public import CubeJohnNirenberg.Algorithm

@[expose] public section

namespace CubeJohnNirenberg.AlgorithmC.LoopProof
variable {α β γ δ : Type}

private abbrev Ctrl (β : Type) := Option (Option β) × Unit
private def encode (o : Option β) : Ctrl β := (o.map some, ())
private def next (o : Option β) : ForInStep (Ctrl β) :=
  match o with
  | some b => .done (some (some b), ())
  | _      => .yield (none, ())
private theorem find_loop (xs : List α) (f : α → Option β)
    (action : α → Ctrl β → Id (ForInStep (Ctrl β)))
    (ok : ∀ x s, action x s = next (f x)) :
    forIn xs (none, ()) action = encode (xs.findSome? f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    cases hr : f x with
    | none => simpa [ok, hr, next, List.findSome?, Bind.bind, Pure.pure] using ih
    | some b => simp [ok, hr, next, encode, List.findSome?, Bind.bind, Pure.pure]

end CubeJohnNirenberg.AlgorithmC.LoopProof
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory
variable {n : ℕ}

noncomputable def searchThrough (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ))
    (K : ℕ) : Option (Cube n) :=
  if K = 0 then none else
  let (A, B) := if density E Q ≤ density F Q then (E, F) else (F, E)
  let H := A ∪ G
  let threshold := 1 / ((2 : ℝ) ^ 18 * (1 + M)) ^ 42
  let balanced := fun W : Cube n =>
    decide (1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W))
  -- C1. Return the root when its union density reaches the first threshold.
  if threshold / 2 ≤ density H Q then some Q else
  let stage := fun k : ℕ =>
    -- C2. Search the cyclic grid to depth k.
    let cycle := (List.range k).map fun j => primes[j % 4]!
    let families := stoppedFamilies H (threshold / 2) cycle [Q]
    let first := families.findSome? fun batch => batch.kept.find? balanced
    first.orElse fun _ => families.findSome? fun batch =>
      -- C3. D is the union of this parent's listed children.
      let listed := batch.kept.filter fun C => decide (density B C ≤ (1 / 2 : ℝ))
      let D : Set (Fin n → ℝ) := {x | ∃ C ∈ listed, x ∈ C.carrier}
      if listed.isEmpty then none else
      -- C4. Try every allowed sequence from the parent, stopping at density λ.
      (refinementSequences batch.arity k).findSome? fun divisions =>
        (stoppedFamilies D threshold divisions [batch.parent]).findSome?
          fun sub => sub.kept.find? balanced
  -- C5. Restart at the next depth only if the previous stage returned no cube.
  (List.range K).findSome? fun j => stage (j + 1)

theorem run_eq_searchThrough (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (K : ℕ) :
    run M Q E F G K = searchThrough M Q E F G K := by
  let cutoff := 1 / ((2 : ℝ) ^ 18 * (1 + M)) ^ 42
  let firstBalanced (families : List (Family n)) := families.findSome? fun family =>
    family.kept.find? fun W =>
      decide (1 / (2 ^ 759 * (1 + M) ^ 43) ≤ min (density E W) (density F W))
  let families (small : Set _) (k : ℕ) := stoppedFamilies (small ∪ G) (cutoff / 2)
    ((List.range k).map fun i => primes[i % 4]!) [Q]
  let listed (large : Set _) (family : Family n) :=
    family.kept.filter fun C => decide (density large C ≤ 1 / 2)
  unfold run searchThrough
  by_cases h0 : K = 0
  · simp [h0]
  simp only [h0, ↓reduceIte]
  generalize hpair : (if density E Q ≤ density F Q then (E, F) else (F, E)) = pair
  obtain ⟨small,large⟩ := pair
  dsimp only
  split
  · rfl
  let inner (k : ℕ) (g : Family n) := (refinementSequences g.arity k).findSome? fun schedule =>
    firstBalanced (stoppedFamilies {x | ∃ C ∈ listed large g, x ∈ C.carrier}
      cutoff schedule [g.parent])
  let middle (k : ℕ) (g : Family n) := if (listed large g).isEmpty then none else inner k g
  let outer (k : ℕ) := (firstBalanced (families small k)).orElse fun _ =>
    (families small k).findSome? (middle k)
  trans (List.range' 1 K).findSome? outer
  · simp only [Id.run, Bind.bind, Pure.pure]
    rw [LoopProof.find_loop (List.range' 1 K) outer _ ?h]
    · cases (List.range' 1 K).findSome? outer <;> rfl
    case h =>
      intro k _
      cases hk : firstBalanced (families small k) with
      | some b =>
        simp only [outer, hk, Option.orElse_some]
        dsimp only [families, firstBalanced, cutoff] at hk
        simp only [hk]
        rfl
      | none =>
        simp only [outer, hk, Option.orElse_none]
        dsimp only [families, firstBalanced, cutoff] at hk
        simp only [hk]
        rw [LoopProof.find_loop (families small k) (middle k) _ ?h]
        · cases (families small k).findSome? (middle k) <;> rfl
        case h =>
          intro g _
          by_cases hg : (listed large g).isEmpty
          · simp only [middle, hg, ↓reduceIte]
            dsimp only [listed] at hg
            simp only [hg, ↓reduceIte]
            rfl
          · simp only [middle, hg]
            dsimp only [listed] at hg
            simp only [hg]
            let candidate := fun schedule =>
              firstBalanced (stoppedFamilies {x | ∃ C ∈ listed large g, x ∈ C.carrier}
                cutoff schedule [g.parent])
            rw [LoopProof.find_loop (refinementSequences g.arity k) candidate _ ?h]
            · change _ = LoopProof.next ((refinementSequences g.arity k).findSome? candidate)
              cases (refinementSequences g.arity k).findSome? candidate <;> rfl
            case h =>
              intro d _
              cases hx : candidate d <;> dsimp only [candidate, listed, firstBalanced, cutoff] at hx <;> simp only [hx] <;> rfl
  · simp only [outer, middle, inner, families, firstBalanced, listed, cutoff,
      List.range'_eq_map_range, List.findSome?_map, Function.comp_def, Nat.add_comm 1]

end CubeJohnNirenberg.AlgorithmC
