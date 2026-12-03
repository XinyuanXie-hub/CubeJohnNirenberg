module

public import CubeJohnNirenberg.StageSearch
public import CubeJohnNirenberg.RootTest

public section

namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory
variable {n : ℕ} {M : ℝ} {Q W : Cube n} {E F G : Set (Fin n → ℝ)}

/-- A selected child satisfies the balance test and belongs to its stopping family. -/
theorem fromKept_sound {fs : List (Family n)} (hw : fromKept M E F fs = some W) :
    (∃ f ∈ fs, W ∈ f.kept) ∧ Balanced M E F W := by
  obtain ⟨f, hf, hh⟩ := List.exists_of_findSome?_eq_some hw
  have hb := List.find?_some (p := fun C => decide (Balanced M E F C)) hh
  exact ⟨⟨f, hf, List.mem_of_find?_eq_some hh⟩, of_decide_eq_true hb⟩

/-- A single stage returns only a balanced subcube, for every choice of sets. -/
theorem stageResult_correct {k : ℕ} (h : stageResult M Q E F G k = some W) :
    W.carrier ⊆ Q.carrier ∧ Balanced M E F W := by
  have hp : ∀ f ∈ primary M Q E F G k, f.parent.carrier ⊆ Q.carrier ∧
      ∀ C ∈ f.kept, C.carrier ⊆ Q.carrier :=
    stoppedFamilies_within _ _ _ [Q] Q (by simp)
  unfold stageResult at h
  dsimp only at h
  cases hfirst : fromKept M E F (primary M Q E F G k) with
  | some v =>
    rw [hfirst] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    subst v
    obtain ⟨⟨f, hf, hw⟩, hb⟩ := fromKept_sound hfirst
    exact ⟨(hp f hf).2 W hw, hb⟩
  | none =>
    rw [hfirst] at h
    simp only [Option.orElse_none] at h
    obtain ⟨f, hf, hs⟩ := List.exists_of_findSome?_eq_some h
    split at hs
    · contradiction
    · obtain ⟨s, _, hs⟩ := List.exists_of_findSome?_eq_some hs
      obtain ⟨⟨g, hg, hw⟩, hb⟩ := fromKept_sound hs
      have hfsub := (hp f hf).1
      have hgsub := stoppedFamilies_within (listedSet (larger Q E F) f) (cutoff M)
        s [f.parent] Q (by simpa using hfsub) g hg
      exact ⟨hgsub.2 W hw, hb⟩

/-- Partial correctness of the prescribed search, including its separate root test. -/
theorem run_correct {K : ℕ} (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    (hG : volume.real G ≤ M * min (volume.real E) (volume.real F))
    (h : run M Q E F G K = some W) :
    W.carrier ⊆ Q.carrier ∧
      1 / (2^759 * (1+M)^43) ≤ min (density E W) (density F W) := by
  rw [run_eq_stages] at h
  split at h
  · contradiction
  · split at h
    · rename_i hr
      obtain rfl := Option.some.inj h
      exact ⟨Set.Subset.rfl, rootTest_balanced hM parts hG hr⟩
    · obtain ⟨_, _, hw⟩ := List.exists_of_findSome?_eq_some h
      exact stageResult_correct hw

end CubeJohnNirenberg.AlgorithmC
