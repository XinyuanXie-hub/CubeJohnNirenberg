module

public import CubeJohnNirenberg.BoundaryStrip
public import CubeJohnNirenberg.StoppingMass
public import CubeJohnNirenberg.ScheduleBounds

public section
namespace CubeJohnNirenberg.AlgorithmC

open MeasureTheory Set

variable {n : ℕ}

private def coveredPart (A : Set (Fin n → ℝ)) (cells : List (Cube n)) :
    Set (Fin n → ℝ) :=
  {x | ∃ C ∈ cells, x ∈ A ∩ C.carrier}

private theorem coveredPart_mass_le (A : Set (Fin n → ℝ)) (cells : List (Cube n)) :
    volume.real (coveredPart A cells) ≤
      (cells.map fun W => volume.real (A ∩ W.carrier)).sum := by
  induction cells with
  | nil => simp [coveredPart]
  | cons C cs ih =>
    have heq : coveredPart A (C :: cs) = A ∩ C.carrier ∪ coveredPart A cs := by
      ext x
      simp [coveredPart]
    rw [heq, List.map_cons, List.sum_cons]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- In one complete refinement of a parent, the mass of E in the listed
children is covered by the kept cubes up to the explicit boundary-strip error. -/
theorem refinement_loss (P : Cube n) (cells : List (Cube n)) (D E : Set (Fin n → ℝ))
    {h δ : ℝ} (bs : List ℕ+) (hδ : 0 ≤ δ)
    (hD : ∀ x, x ∈ D ↔ ∃ C ∈ cells, x ∈ C.carrier) (hDP : D ⊆ P.carrier)
    (hstart : density D P < h) (hh : h ≤ 1) (hb : ∀ b ∈ bs, 2 ≤ b.val)
    (hmesh : ∀ C ∈ cells, P.side * (1/2 : ℝ)^bs.length ≤ δ * C.side) :
    volume.real ((E ∩ D) ∩ P.carrier) ≤
      ((kept (stoppedFamilies D h bs [P])).map fun W =>
        volume.real ((E ∩ D) ∩ W.carrier)).sum +
      2 * n * δ * (cells.map fun C => volume.real C.carrier).sum := by
  let fs := stoppedFamilies D h bs [P]
  let A := coveredPart (E ∩ D) (kept fs)
  let S := shellUnion cells δ
  have hcovered : (E ∩ D) ∩ P.carrier ⊆ A ∪ S := by
    intro x hx
    by_cases hxk : ∃ f ∈ fs, ∃ C ∈ f.kept, x ∈ C.carrier
    · obtain ⟨f, hf, C, hc, hxC⟩ := hxk
      exact Or.inl ⟨C, List.mem_flatMap.mpr ⟨f, hf, hc⟩, hx.1, hxC⟩
    · exact Or.inr (refined_misses_only_strip P cells D bs hD hDP hstart hh hb hmesh ⟨hx.1.2, hxk⟩)
  have hinside : A ∪ S ⊆ P.carrier := by
    intro x hx
    rcases hx with ⟨C, _, h⟩ | ⟨C, hc, h⟩
    · exact hDP h.1.2
    · exact hDP ((hD x).mpr ⟨C, hc, h.1⟩)
  exact (measureReal_mono hcovered (Cube.volume_ne_top_of_subset hinside)).trans <|
    (measureReal_union_le A S).trans <|
      add_le_add (coveredPart_mass_le (E ∩ D) (kept fs)) (volumeReal_shellUnion_le cells hδ)


/-- The original arity and retained list in each batch come from the same
parent subdivision. -/
theorem family_geometry (A : Set (Fin n → ℝ)) (h : ℝ) (bs : List ℕ+)
    (parents : List (Cube n)) {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents) :
    f.arity ∈ bs ∧ ∀ C ∈ f.kept, C ∈ children f.parent f.arity := by
  induction bs generalizing parents with
  | nil => simp [stoppedFamilies] at hf
  | cons b bs ih =>
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hh | hh
    · obtain ⟨_, h0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp h0
      exact ⟨by simp, fun C hC => (by simpa using hC : C ∈ children P b ∧ _).1⟩
    · obtain ⟨ha, hc⟩ := ih _ hh
      exact ⟨List.mem_cons_of_mem _ ha, hc⟩

theorem listedSet_volume_le (B : Set (Fin n → ℝ)) (f : Family n) :
    volume.real (listedSet B f) ≤ ((listedChildren B f).map fun C => volume.real C.carrier).sum := by
  have heq : listedSet B f = coveredPart univ (listedChildren B f) := by
    ext x
    simp [listedSet, coveredPart]
  rw [heq]
  simpa only [univ_inter] using coveredPart_mass_le univ (listedChildren B f)

/-- A low-density primary parent is a valid starting parent for refinement
once its listed children have been charged to the primary test set H. -/
theorem listedSet_density_lt (H B : Set (Fin n → ℝ)) (f : Family n) {h : ℝ}
    (hparent : density H f.parent < h/2)
    (hcharge : ((listedChildren B f).map fun C => volume.real C.carrier).sum ≤
      2 * volume.real (H ∩ f.parent.carrier)) (hsub : listedSet B f ⊆ f.parent.carrier) :
    density (listedSet B f) f.parent < h := by
  rw [density_eq_of_subset hsub]
  apply (div_lt_iff₀ f.parent.volumeReal_carrier_pos).mpr
  have h1 := (div_lt_iff₀ f.parent.volumeReal_carrier_pos).mp hparent
  linarith only [(listedSet_volume_le B f).trans hcharge, h1]

/-- The geometric error for an actual retained family is at most 14 n 2⁻ᴷ
times its listed volume when the primary division has arity at most seven. -/
theorem refined_family_loss (M : ℝ) (E B A : Set (Fin n → ℝ)) {h0 : ℝ}
    {primarySchedule : List ℕ+} {parents : List (Cube n)} {f : Family n}
    (hf : f ∈ stoppedFamilies A h0 primarySchedule parents)
    (ha : f.arity.val ≤ 7) (bs : List ℕ+) (hb : ∀ b ∈ bs, 2 ≤ b.val)
    (hstart : density (listedSet B f) f.parent < cutoff M) (hh : cutoff M ≤ 1) :
    volume.real ((E ∩ listedSet B f) ∩ f.parent.carrier) ≤
      ((kept (refined M B f bs)).map fun W =>
        volume.real ((E ∩ listedSet B f) ∩ W.carrier)).sum +
      14 * n * (1/2 : ℝ)^bs.length *
        ((listedChildren B f).map fun C => volume.real C.carrier).sum := by
  let d : ℝ := (1/2 : ℝ)^bs.length
  have hd : 0 ≤ d := pow_nonneg (by norm_num) _
  have hchild {C : Cube n} (hc : C ∈ listedChildren B f) : C ∈ children f.parent f.arity :=
    (family_geometry A h0 primarySchedule parents hf).2 C (List.mem_filter.mp hc).1
  have hsub : listedSet B f ⊆ f.parent.carrier := by
    rintro x ⟨C, hc, hx⟩
    exact child_subset (hchild hc) hx
  have hmesh (C : Cube n) (hc : C ∈ listedChildren B f) : f.parent.side * d ≤ (7 * d) * C.side := by
    have hsize := child_side (hchild hc)
    have hp : 0 < (f.arity.val : ℝ) := Nat.cast_pos.mpr f.arity.2
    have heq := (eq_div_iff hp.ne').mp hsize
    have hb7 : (f.arity.val : ℝ) ≤ 7 := by exact_mod_cast ha
    calc
      f.parent.side * d = (C.side * (f.arity.val : ℝ)) * d := by rw [heq]
      _ ≤ (C.side * 7) * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb7 C.side_pos.le) hd
      _ = 7 * d * C.side := by ring
  have main := refinement_loss f.parent (listedChildren B f) (listedSet B f) E bs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 7) hd) (fun _ => Iff.rfl) hsub hstart hh hb hmesh
  have coef : 2 * (n : ℝ) * (7 * d) = 14 * n * (1/2 : ℝ)^bs.length := by dsimp [d]; ring
  simpa only [refined, coef] using main


/-- Every parent in a stopping search was below the threshold at the start
of its generation. -/
theorem family_parent_below {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} (hstart : ∀ P ∈ parents, density A P < h)
    {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents) :
    density A f.parent < h := by
  induction bs generalizing parents with
  | nil => simp [stoppedFamilies] at hf
  | cons b bs ih =>
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hh | hh
    · obtain ⟨_, h0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨P, hp, rfl⟩ := List.mem_map.mp h0
      exact hstart P hp
    · apply ih _ hh
      intro C hC
      obtain ⟨_, h0, hc⟩ := List.mem_flatMap.mp hC
      obtain ⟨P, _, rfl⟩ := List.mem_map.mp h0
      exact lt_of_not_ge (by simpa using hc : C ∈ children P b ∧ ¬ h ≤ density A C).2

theorem family_kept_sublist {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents) :
    f.kept.Sublist (children f.parent f.arity) := by
  induction bs generalizing parents with
  | nil => simp [stoppedFamilies] at hf
  | cons b bs ih =>
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hh | hh
    · obtain ⟨_, h0, rfl⟩ := List.mem_map.mp hh
      obtain ⟨P, hp, rfl⟩ := List.mem_map.mp h0
      simp [List.filter_sublist]
    · exact ih hh

theorem listedSet_subset_parent {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents)
    (B : Set (Fin n → ℝ)) : listedSet B f ⊆ f.parent.carrier := by
  rintro x ⟨C, hc, hx⟩
  exact child_subset ((family_kept_sublist hf).subset (List.mem_filter.mp hc).1) hx

/-- The total volume of the listed cells is at most twice their H-mass. -/
theorem listed_volume_charge {Q : Cube n} {H B : Set (Fin n → ℝ)} (f : Family n)
    (hsub : ∀ C ∈ listedChildren B f, C.carrier ⊆ Q.carrier)
    (hc : H ∪ B = Q.carrier) (hd : Disjoint H B) (hm : NullMeasurableSet B volume) :
    ((listedChildren B f).map fun C => volume.real C.carrier).sum ≤
      2 * cellMassSum H (listedChildren B f) := by
  rw [cellMassSum, ← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro C hC
  have hB : density B C ≤ 1 / 2 := of_decide_eq_true (List.mem_filter.mp hC).2
  have hsum := Selection.complementary_densities (hsub C hC) hc hd hm
  have hhalf : 1 / 2 ≤ density H C := by linarith
  have := (le_div_iff₀ C.volumeReal_carrier_pos).mp hhalf
  linarith

/-- The old parent's primary threshold keeps its listed-set density below
the secondary threshold. -/
theorem listedSet_density_lt_of_primary {M : ℝ} {Q : Cube n}
    {H B : Set (Fin n → ℝ)} {primarySchedule : List ℕ+} {f : Family n}
    (hf : f ∈ stoppedFamilies H (cutoff M / 2) primarySchedule [Q])
    (hroot : density H Q < cutoff M / 2)
    (hc : H ∪ B = Q.carrier) (hd : Disjoint H B) (hm : NullMeasurableSet B volume) :
    density (listedSet B f) f.parent < cutoff M := by
  have within := stoppedFamilies_within H (cutoff M / 2) primarySchedule [Q] Q
    (by simp) f hf
  have hsub := listedSet_subset_parent hf B
  have hsum := listed_volume_charge f (fun C hC => within.2 C (List.mem_filter.mp hC).1) hc hd hm
  have hp : density H f.parent < cutoff M / 2 := family_parent_below (by simpa using hroot) hf
  have hlisted : (listedChildren B f).Sublist (children f.parent f.arity) :=
    List.filter_sublist.trans (family_kept_sublist hf)
  have haj := (children_aedisjoint f.parent f.arity).sublist hlisted
  have hadd : volume.real (H ∩ listedSet B f) = cellMassSum H (listedChildren B f) :=
    mass_union_of_pairwise H (listedChildren B f) haj
  have hmle : cellMassSum H (listedChildren B f) ≤ volume.real (H ∩ f.parent.carrier) := by
    rw [← hadd]
    exact measureReal_mono (inter_subset_inter_right _ hsub)
      (Cube.volume_ne_top_of_subset (Q := f.parent) inter_subset_right)
  exact listedSet_density_lt H B f hp
    (hsum.trans (mul_le_mul_of_nonneg_left hmle (by norm_num))) hsub

/-- The parent-specific version used in the finite lower bound. Its starting
density follows from the primary threshold and disjoint child mass accounting. -/
theorem refined_primary_loss {M : ℝ} (E : Set (Fin n → ℝ)) {Q : Cube n}
    {H B : Set (Fin n → ℝ)} {primarySchedule : List ℕ+} {f : Family n}
    (hf : f ∈ stoppedFamilies H (cutoff M / 2) primarySchedule [Q])
    (hroot : density H Q < cutoff M / 2)
    (har : ∀ b ∈ primarySchedule, b.val ≤ 7)
    (hc : H ∪ B = Q.carrier) (hd : Disjoint H B) (hm : NullMeasurableSet B volume)
    (bs : List ℕ+) (hb : ∀ b ∈ bs, 2 ≤ b.val) (hh : cutoff M ≤ 1) :
    volume.real ((E ∩ listedSet B f) ∩ f.parent.carrier) ≤
      ((kept (refined M B f bs)).map fun W =>
        volume.real ((E ∩ listedSet B f) ∩ W.carrier)).sum +
      14 * n * (1/2 : ℝ)^bs.length *
        ((listedChildren B f).map fun C => volume.real C.carrier).sum := by
  have start := listedSet_density_lt_of_primary hf hroot hc hd hm
  exact refined_family_loss M E B H hf (har _ (family_geometry _ _ _ _ hf).1) bs hb start hh


/-- The loss estimate for a schedule actually enumerated by the prime-cyclic
algorithm at stage k. No compatibility condition on its mesh is needed. -/
theorem refined_schedule_loss {M : ℝ} (E : Set (Fin n → ℝ)) {Q : Cube n}
    {H B : Set (Fin n → ℝ)} {k : ℕ} {f : Family n}
    (hf : f ∈ stoppedFamilies H (cutoff M / 2) (cycleSchedule k) [Q])
    (hroot : density H Q < cutoff M / 2)
    (hc : H ∪ B = Q.carrier) (hd : Disjoint H B) (hm : NullMeasurableSet B volume)
    {bs : List ℕ+} (hs : bs ∈ refinementSequences f.arity k) (hh : cutoff M ≤ 1) :
    volume.real ((E ∩ listedSet B f) ∩ f.parent.carrier) ≤
      ((kept (refined M B f bs)).map fun W =>
        volume.real ((E ∩ listedSet B f) ∩ W.carrier)).sum +
      14 * n * (1/2 : ℝ)^k *
        ((listedChildren B f).map fun C => volume.real C.carrier).sum := by
  have hfprime := cycleSchedule_prime (family_geometry _ _ _ _ hf).1
  simpa only [refinementSequence_length hs] using
    refined_primary_loss E hf hroot (fun _ hb => (cycleSchedule_bounds hb).2)
      hc hd hm bs (fun _ hb => (refinementSequence_bounds hfprime hs hb).1) hh

end CubeJohnNirenberg.AlgorithmC
