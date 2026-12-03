module

public import CubeJohnNirenberg.Traversal
public import CubeJohnNirenberg.Subdivision

@[expose] public section

namespace CubeJohnNirenberg.AlgorithmC
variable {n : ℕ}

noncomputable def cutoff (M : ℝ) := 1 / ((2 : ℝ) ^ 18 * (1+M)) ^ 42
noncomputable def requiredDensity (M : ℝ) := 1 / ((2 : ℝ)^759 * (1+M)^43)

def Balanced (M : ℝ) (E F : Set (Fin n → ℝ)) (W : Cube n) : Prop :=
  requiredDensity M ≤ min (density E W) (density F W)

noncomputable instance (M : ℝ) (E F : Set (Fin n → ℝ)) (W : Cube n) :
    Decidable (Balanced M E F W) := inferInstanceAs (Decidable (_ ≤ _))

noncomputable def smaller (Q : Cube n) (E F : Set (Fin n → ℝ)) :=
  if density E Q ≤ density F Q then E else F
noncomputable def larger (Q : Cube n) (E F : Set (Fin n → ℝ)) :=
  if density E Q ≤ density F Q then F else E

noncomputable def primary (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) :=
  stoppedFamilies (smaller Q E F ∪ G) (cutoff M / 2)
    ((List.range k).map fun i => primes[i % 4]!) [Q]

noncomputable def listedChildren (B : Set (Fin n → ℝ)) (f : Family n) :=
  f.kept.filter fun C => decide (density B C ≤ 1/2)

def listedSet (B : Set (Fin n → ℝ)) (f : Family n) : Set (Fin n → ℝ) :=
  {x | ∃ C ∈ listedChildren B f, x ∈ C.carrier}

noncomputable def refined (M : ℝ) (B : Set (Fin n → ℝ)) (f : Family n) (s : List ℕ+) :=
  stoppedFamilies (listedSet B f) (cutoff M) s [f.parent]

noncomputable def fromKept (M : ℝ) (E F : Set (Fin n → ℝ)) (fs : List (Family n)) :=
  fs.findSome? fun f => f.kept.find? fun W => decide (Balanced M E F W)

noncomputable def stageResult (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) :=
  let fs := primary M Q E F G k
  let B := larger Q E F
  (fromKept M E F fs).orElse fun _ => fs.findSome? fun f =>
    if (listedChildren B f).isEmpty then none else
    (refinementSequences f.arity k).findSome? fun s => fromKept M E F (refined M B f s)

/-- A primary kept cube or an admissible secondary kept cube passes the balance test. -/
def StageHit (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) : Prop :=
  (∃ f ∈ primary M Q E F G k, ∃ W ∈ f.kept, Balanced M E F W) ∨
  (∃ f ∈ primary M Q E F G k, listedChildren (larger Q E F) f ≠ [] ∧
    ∃ s ∈ refinementSequences f.arity k,
      ∃ g ∈ refined M (larger Q E F) f s, ∃ W ∈ g.kept, Balanced M E F W)

theorem run_eq_stages (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (K : ℕ) :
    run M Q E F G K = if K = 0 then none else
      if cutoff M / 2 ≤ density (smaller Q E F ∪ G) Q then some Q else
      (List.range K).findSome? fun j => stageResult M Q E F G (j+1) := by
  have order : (if density E Q ≤ density F Q then (E, F) else (F, E)) =
      (smaller Q E F, larger Q E F) := by
    by_cases h : density E Q ≤ density F Q <;> simp [smaller, larger, h]
  unfold run
  by_cases hK : K = 0
  · simp [hK]
  simp only [hK, ↓reduceIte, order, cutoff, Id.run, Bind.bind, Pure.pure]
  split <;> rename_i hroot
  · exact (ite_eq_left hroot).symm
  erw [ite_eq_right hroot]
  let fs := primary M Q E F G
  let first := fromKept M E F
  let candidate (f : Family n) (s : List ℕ+) := first (refined M (larger Q E F) f s)
  let familyResult (k : ℕ) (f : Family n) :=
    if (listedChildren (larger Q E F) f).isEmpty then none
    else (refinementSequences f.arity k).findSome? (candidate f)
  trans (List.range' 1 K).findSome? (stageResult M Q E F G)
  · rw [LoopProof.find_loop (List.range' 1 K) (stageResult M Q E F G) _ ?stage]
    · cases (List.range' 1 K).findSome? (stageResult M Q E F G) <;> rfl
    case stage =>
      intro k _
      change _ = LoopProof.next ((first (fs k)).orElse fun _ => (fs k).findSome? (familyResult k))
      cases hw : first (fs k) <;>
        dsimp only [first, fs, primary, fromKept, Balanced, cutoff, requiredDensity] at hw <;> erw [hw]
      case some => rfl
      case none =>
        simp only [Option.orElse_none]
        erw [LoopProof.find_loop (fs k) (familyResult k) _ ?family]
        · cases (fs k).findSome? (familyResult k) <;> rfl
        case family =>
          intro f _
          by_cases he : (listedChildren (larger Q E F) f).isEmpty
          · simp only [familyResult, he, ↓reduceIte]
            dsimp only [listedChildren] at he
            simp only [he, ↓reduceIte]; rfl
          · simp only [familyResult, he]
            dsimp only [listedChildren] at he
            simp only [he]
            rw [LoopProof.find_loop (refinementSequences f.arity k) (candidate f) _ ?schedule]
            · cases (refinementSequences f.arity k).findSome? (candidate f) <;> rfl
            case schedule =>
              intro s _
              cases hs : candidate f s <;>
                dsimp only [candidate, first, refined, fromKept, listedSet, listedChildren,
                  Balanced, cutoff, requiredDensity] at hs <;> erw [hs] <;> rfl
  · simp only [List.range'_eq_map_range, List.findSome?_map, Function.comp_def, Nat.add_comm 1]

theorem fromKept_isSome (M : ℝ) (E F : Set (Fin n → ℝ)) (fs : List (Family n)) :
    (fromKept M E F fs).isSome ↔ ∃ f ∈ fs, ∃ W ∈ f.kept, Balanced M E F W := by
  simp [fromKept, List.findSome?_isSome_iff, List.isSome_find?]

theorem stageHit_iff (M : ℝ) (Q : Cube n) (E F G : Set (Fin n → ℝ)) (k : ℕ) :
    StageHit M Q E F G k ↔ (stageResult M Q E F G k).isSome := by
  unfold StageHit stageResult
  cases h : fromKept M E F (primary M Q E F G k) with
  | some w =>
    have hfirst := (fromKept_isSome M E F (primary M Q E F G k)).mp (by simp [h])
    simp [h, hfirst]
  | none =>
    have hfirst := (fromKept_isSome M E F (primary M Q E F G k)).not.mp (by simp [h])
    simp only [h, hfirst, false_or, Option.orElse_none, List.findSome?_isSome_iff]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    cases hl : listedChildren (larger Q E F) f with
    | nil => simp
    | cons u us => simp [List.findSome?_isSome_iff, fromKept_isSome]

theorem not_stageHit_of_run_eq_none {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K) (hr : run M Q E F G K = none) :
    ¬ StageHit M Q E F G k := by
  intro h
  rw [run_eq_stages] at hr
  have hK : K ≠ 0 := by omega
  simp only [hK, ↓reduceIte] at hr
  split at hr
  · contradiction
  · have hj : k - 1 ∈ List.range K := List.mem_range.mpr (by omega)
    have hn := List.findSome?_eq_none_iff.mp hr (k-1) hj
    have he : k - 1 + 1 = k := by omega
    simp only [he] at hn
    simpa [hn] using (stageHit_iff M Q E F G k).mp h

theorem run_ne_none_of_stageHit {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    {k K : ℕ} (hk : 0 < k) (hkK : k ≤ K) (hit : StageHit M Q E F G k) :
    run M Q E F G K ≠ none := fun hr => not_stageHit_of_run_eq_none hk hkK hr hit

end CubeJohnNirenberg.AlgorithmC
