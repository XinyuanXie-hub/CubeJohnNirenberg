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
  rw [run_eq_searchThrough]
  by_cases h : density E Q ≤ density F Q <;>
    simp only [searchThrough, stageResult, primary, smaller, larger, h, ↓reduceIte,
      fromKept, refined, listedSet, listedChildren, cutoff, Balanced, requiredDensity] <;> rfl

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
