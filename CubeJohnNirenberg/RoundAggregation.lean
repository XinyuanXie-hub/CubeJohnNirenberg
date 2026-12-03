module

public import CubeJohnNirenberg.WeightedStage
public import CubeJohnNirenberg.GridAddress
import Mathlib.Tactic

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC
open MeasureTheory Set Finset
variable {n : ℕ}

/-- Recover the exact prefix address of a stopping parent, its current arity
and its retained children. Unfinished sibling branches do not affect this address. -/
theorem family_prefix {D : Set (Fin n → ℝ)} {cut : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {f : Family n} (hf : f ∈ stoppedFamilies D cut bs parents) :
    ∃ pre post : List ℕ+, bs = pre ++ f.arity :: post ∧
      (∃ Q ∈ parents, f.parent ∈ fullGrid Q pre) ∧
      f.kept = (children f.parent f.arity).filter fun V => decide (cut ≤ density D V) := by
  induction bs generalizing parents with
  | nil => simp [stoppedFamilies] at hf
  | cons b bs ih =>
    rw [stoppedFamilies] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨_, hv, rfl⟩ := List.mem_map.mp hf
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hv
      exact ⟨[],bs,rfl,⟨P,hP,by simp [fullGrid]⟩,by simp⟩
    · obtain ⟨pre,post,hshape,⟨C,hC,hpos⟩,hstop⟩ := ih hf
      obtain ⟨_, hp, hc⟩ := List.mem_flatMap.mp hC
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hp
      have hc' : C ∈ children P b := (show C ∈ children P b ∧ _ from by simpa using hc).1
      exact ⟨b::pre,post,congrArg (b :: ·) hshape,⟨P,hP,List.mem_flatMap.mpr ⟨C,hc',hpos⟩⟩,hstop⟩

private theorem prod_ge_two_pow (pre : List ℕ+) (hp : ∀ p ∈ pre, 2 ≤ p.val) :
    2^pre.length ≤ pre.prod.val := by
  induction pre with
  | nil => decide
  | cons p ps ih =>
    have ih' := ih (fun q h => hp q (List.mem_cons_of_mem p h))
    change 2 ^ (ps.length + 1) ≤ p.val * ps.prod.val
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul (hp p List.mem_cons_self) ih'

private theorem val_mem_primes {b : ℕ+} (hb : b ∈ primes) : b.val ∈ ([2,3,5,7] : List ℕ) := by
  rcases (show b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7 by simpa [primes] using hb)
    with rfl | rfl | rfl | rfl <;> decide

/-- At a positive-probability cut pair, every round is either an initial
binary round, belongs to the b=2 case, or has already reached mesh 1/b. -/
theorem positive_round_geometry {b p : ℕ+} {k : ℕ} {t : ℕ × ℕ} {pre post : List ℕ+}
    (hb : b ∈ primes) (hk : 3 ≤ k) (ht : t ∈ Schedule.splitIndices k)
    (hw : 0 < Schedule.splitWeight k t)
    (hs : Schedule.splitSequence b k t = pre ++ p :: post) :
    b.val ∈ ([2,3,5,7] : List ℕ) ∧ p.val ∈ ([2,3,5,7] : List ℕ) ∧ b.val ≠ p.val ∧
      (p.val = 2 ∨ b.val = 2 ∨ b.val ≤ pre.prod.val) := by
  have adm := Schedule.splitSequence_mem b ht
  have pmem : p ∈ Schedule.splitSequence b k t := by rw [hs]; simp
  have pa := refinementSequence_allowed hb adm pmem
  have hne : b ≠ p := by
    rintro rfl
    have nd : primes.Nodup := by decide
    exact nd.not_mem_erase pa
  refine ⟨val_mem_primes hb, val_mem_primes (List.mem_of_mem_erase pa), ?_, ?_⟩
  · exact fun h => hne (Subtype.ext h)
  by_cases hb2 : b = 2
  · exact Or.inr (Or.inl (congrArg Subtype.val hb2))
  by_cases early : pre.length < 3
  · have first := Schedule.splitSequence_first_three b hk hw
    rw [hs] at first
    have hp : p ∈ (pre ++ p::post).take 3 := by
      rw [List.take_append]
      apply List.mem_append_right
      have hk' : 3 - pre.length = (3 - pre.length - 1) + 1 := by omega
      rw [hk']
      simp
    rw [first] at hp
    have hhead : (primes.erase b)[0]! = 2 := by
      rcases (show b = 2 ∨ b = 3 ∨ b = 5 ∨ b = 7 by simpa [primes] using hb)
        with rfl | rfl | rfl | rfl <;> first | contradiction | decide
    have h := List.eq_of_mem_replicate hp
    exact Or.inl (congrArg Subtype.val (h.trans hhead))
  · right; right
    calc
      b.val ≤ 7 := (prime_bounds hb).2
      _ ≤ 2^pre.length := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ pre.length)
        omega
      _ ≤ _ := prod_ge_two_pow _ (fun q hq => (refinementSequence_bounds hb adm
        (by rw [hs]; exact List.mem_append_left _ hq)).1)

/-- The listed union is exactly a union of original positive-integer grid
children, with a finite set of n-dimensional addresses. -/
theorem listedSet_address_union {A : Set (Fin n → ℝ)} {h : ℝ} {bs : List ℕ+}
    {parents : List (Cube n)} {f : Family n} (hf : f ∈ stoppedFamilies A h bs parents)
    (F : Set (Fin n → ℝ)) :
    ∃ B : Finset (Fin n → Fin f.arity.val), listedSet F f =
      ⋃ a ∈ B, (regularCell f.parent f.arity (fun i => (a i).val)).carrier := by
  classical
  let C := fun a : Fin n → Fin f.arity.val => regularCell f.parent f.arity (fun i => (a i).val)
  let B := Finset.univ.filter fun a => C a ∈ listedChildren F f
  refine ⟨B, ?_⟩
  ext x
  constructor
  · rintro ⟨V,hV,hx⟩
    have cV := (family_kept_sublist hf).subset (List.mem_filter.mp hV).1
    obtain ⟨a, rfl⟩ := mem_children_iff.mp cV
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩,hx⟩⟩
  · intro hx
    obtain ⟨a, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨ha,hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨C a, (Finset.mem_filter.mp ha).2, hx⟩

/-- The single-round geometric inequality on a cell at a specified address.
Here the old set is an arbitrary union of children of the original parent. -/
def RoundEstimate (n : ℕ) : Prop :=
  ∀ (Q : Cube n) (b A p : ℕ+) (t : Fin n → Fin A.val) (B : Finset (Fin n → Fin b.val)),
    b.val ∈ ([2,3,5,7] : List ℕ) → p.val ∈ ([2,3,5,7] : List ℕ) → b.val ≠ p.val →
    (p.val = 2 ∨ b.val = 2 ∨ b.val ≤ A.val) → ∀ cut : ℝ, 0 < cut → cut ≤ 1 →
    let D := ⋃ a ∈ B, (regularCell Q b (fun i => (a i).val)).carrier
    let S := regularCell Q A fun i => (t i).val
    let cs := (children S p).filter fun V => decide (cut ≤ density D V)
    density D S < cut →
      (cs.map fun V => volume.real V.carrier * (density D V)^2).sum ≤
      6*cut^(1/21:ℝ)*(cs.map fun V => volume.real (D ∩ V.carrier)).sum

/-- Every retained refinement cube is counted in one round at one original
grid address. Sum the single-round inequality and charge its right side
to the disjoint retained mass. -/
theorem forest_second_moment {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)} {k : ℕ}
    (roundBound : RoundEstimate n) (hM : 0 < M) (hk : 3 ≤ k)
    {f : Family n} (hf : f ∈ primary M Q E F G k)
    {t : ℕ × ℕ} (ht : t ∈ Schedule.splitIndices k) (hw : 0 < Schedule.splitWeight k t)
    (hstart : density (listedSet (larger Q E F) f) f.parent < cutoff M) :
    let D := listedSet (larger Q E F) f
    let cubes := kept (refined M (larger Q E F) f (Schedule.splitSequence f.arity k t))
    (cubes.map fun W => volume.real W.carrier * (density D W)^2).sum ≤
      6*(cutoff M)^(1/21:ℝ)*volume.real D := by
  intro D cubes
  let Fbig := larger Q E F
  let H := smaller Q E F ∪ G
  let cut := cutoff M
  let coef := 6*cut^(1/21:ℝ)
  let s := Schedule.splitSequence f.arity k t
  let fs := refined M Fbig f s
  let integrand := fun W : Cube n => volume.real W.carrier * (density D W)^2
  have hfp : f ∈ stoppedFamilies H (cutoff M/2) (cycleSchedule k) [Q] := hf
  have hp := cycleSchedule_prime (family_geometry H _ _ _ hfp).1
  obtain ⟨B,hB⟩ := listedSet_address_union hfp Fbig
  have hD : D = ⋃ a ∈ B, (regularCell f.parent f.arity (fun i => (a i).val)).carrier := hB
  have hcut : 0 < cut := by dsimp [cut,cutoff]; positivity
  have coefpos : 0 ≤ coef := mul_nonneg (by norm_num) (Real.rpow_nonneg hcut.le _)
  have perRound (g : Family n) (hg : g ∈ fs) :
      (g.kept.map integrand).sum ≤ coef * cellMassSum D g.kept := by
    have hg' : g ∈ stoppedFamilies D cut s [f.parent] := hg
    obtain ⟨pre,post,heq,⟨P,hP,hgrid⟩,hkept⟩ := family_prefix hg'
    obtain rfl : P = f.parent := by simpa using hP
    obtain ⟨j,haddr⟩ := (mem_fullGrid_iff pre).mp hgrid
    obtain ⟨bp,pp,bne,mode⟩ := positive_round_geometry hp hk ht hw heq
    have hlow : density D g.parent < cut := family_parent_below (by simpa using hstart) hg'
    have hraw := roundBound f.parent f.arity pre.prod g.arity j B bp pp bne mode cut hcut (cutoff_le_one hM)
    dsimp only at hraw
    rw [← hD, ← haddr] at hraw
    simpa only [hkept,cellMassSum] using hraw hlow
  have sumBound := List.sum_le_sum perRound
  rw [List.sum_map_mul_left] at sumBound
  have lhs := sum_mapped_flatMap Family.kept integrand fs
  have rhs := sum_mapped_flatMap Family.kept (fun V => volume.real (D ∩ V.carrier)) fs
  change cellMassSum D (kept fs) = (fs.map fun g => cellMassSum D g.kept).sum at rhs
  rw [← lhs, ← rhs] at sumBound
  have hinside : D ⊆ f.parent.carrier := listedSet_subset_parent hfp Fbig
  have htotal : cellMassSum D (kept fs) ≤ volume.real D := by
    change cellMassSum D (kept (stoppedFamilies D cut s [f.parent])) ≤ volume.real D
    simpa only [cellMassSum,List.map_singleton,List.sum_singleton,inter_eq_left.mpr hinside] using
      kept_mass_le D D cut s [f.parent]
  exact sumBound.trans (mul_le_mul_of_nonneg_left htotal coefpos)


/-- Averaging all selected refinement cubes against the shared cut law
preserves the forest bound, with total listed mass at most twice that of H. -/
theorem cut_second_moment_of_round {M : ℝ} {Q : Cube n} {E F G : Set (Fin n → ℝ)}
    (roundBound : RoundEstimate n) (hM : 0 < M) (parts : MeasurablePartition Q E F G)
    {k : ℕ} (hk : 3 ≤ k) (hroot : density (smaller Q E F ∪ G) Q < cutoff M/2) :
    cutExpectation M Q E F G k (fun _ f W => (density (listedSet (larger Q E F) f) W)^2) ≤
      12 * (1/(2^18*(1+M)))^2 * volume.real (smaller Q E F ∪ G) := by
  let A := smaller Q E F
  let B := larger Q E F
  let H := A ∪ G
  let fs := primary M Q E F G k
  let coef := 6*(cutoff M)^(1/21:ℝ)
  let bound := coef * (2 * volume.real H)
  have hc0 : 0 < cutoff M := by unfold cutoff; positivity
  have hcoef : 0 ≤ coef := mul_nonneg (by norm_num) (Real.rpow_nonneg hc0.le _)
  have hAB : (A = E ∧ B = F) ∨ (A = F ∧ B = E) := by
    by_cases hh : density E Q ≤ density F Q <;> simp [A,B,smaller,larger,hh]
  have hc : H ∪ B = Q.carrier := by
    rcases hAB with h|h <;> simpa [H,h.1,h.2,union_assoc,union_comm,union_left_comm] using parts.cover
  have hd : Disjoint H B := by
    rcases hAB with h|h <;> rw [show H = A ∪ G from rfl, h.1, h.2, disjoint_union_left]
    · exact ⟨parts.disjoint_EF, parts.disjoint_FG.symm⟩
    · exact ⟨parts.disjoint_EF.symm, parts.disjoint_EG.symm⟩
  have hm : NullMeasurableSet B volume := by
    rcases hAB with h|h <;> rw [h.2]
    exacts [parts.measurable_F, parts.measurable_E]
  let I := fun t => stageIntegral M Q E F G k (fun f => Schedule.splitSequence f.arity k t)
      (fun f W => (density (listedSet B f) W)^2)
  have hstage (t) (ht : t ∈ Schedule.splitIndices k) (hw : 0 < Schedule.splitWeight k t) :
      I t ≤ bound := by
    have hforest (f) (hf : f ∈ fs) :
        ((kept (refined M B f (Schedule.splitSequence f.arity k t))).map fun W =>
           volume.real W.carrier * (density (listedSet B f) W)^2).sum ≤
        coef * volume.real (listedSet B f) :=
      forest_second_moment roundBound hM hk hf ht hw (listedSet_density_lt_of_primary hf hroot hc hd hm)
    have hsum := List.sum_le_sum hforest
    rw [List.sum_map_mul_left] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (total_listed_mass Q E F G k M parts) hcoef)
  have expEq : (cutoff M)^(1/21:ℝ) = (1/(2^18*(1+M)))^2 := by
    let u : ℝ := 1/(2^18*(1+M))
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have e : u^42 = cutoff M := by simp only [u,cutoff,div_pow,one_pow]
    rw [← e, ← Real.rpow_natCast_mul hu]
    norm_num [u]
  change (∑ t ∈ Schedule.splitIndices k, Schedule.splitWeight k t * I t) ≤ _
  calc
    _ ≤ ∑ t ∈ Schedule.splitIndices k, Schedule.splitWeight k t * bound := by
      apply Finset.sum_le_sum
      intro t ht
      rcases (Schedule.splitWeight_nonneg k t).eq_or_lt with hw | hw
      · rw [← hw, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hstage t ht hw) hw.le
    _ = bound := by rw [← Finset.sum_mul, Schedule.sum_splitWeight, one_mul]
    _ = _ := by dsimp only [bound,coef]; rw [expEq]; ring

end CubeJohnNirenberg.AlgorithmC
