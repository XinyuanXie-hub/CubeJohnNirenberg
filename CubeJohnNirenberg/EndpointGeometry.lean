module

public import CubeJohnNirenberg.CubeSubdivision
import Mathlib.Tactic
import Mathlib.Data.Int.Interval

@[expose] public section
namespace CubeJohnNirenberg.AlgorithmC.Endpoint

/-- All coordinates are normalized to a starting interval of length one. -/
def arity (i : ℕ) : ℕ := primes[i % 4]!.val
def denominator (i : ℕ) : ℕ := ((cycleSchedule i).map PNat.val).prod
noncomputable def mesh (i : ℕ) : ℝ := 1 / (denominator i : ℝ)
def OnGrid (i : ℕ) (x : ℝ) : Prop := ∃ j : ℤ, x = (j : ℝ) / denominator i
def OldCut (i : ℕ) (z : ℝ) : Prop := OnGrid (i+1) z ∧ ¬OnGrid i z

theorem denominator_zero : denominator 0 = 1 := rfl

theorem denominator_succ (i : ℕ) : denominator (i+1) = denominator i * arity i := by
  simp [denominator, arity, cycleSchedule, List.range_succ]

theorem arity_mem (i : ℕ) : primes[i % 4]! ∈ primes := by
  have h : i % 4 < primes.length := by exact Nat.mod_lt i (by decide)
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem arity_bounds (i : ℕ) : 2 ≤ arity i ∧ arity i ≤ 7 := by
  unfold arity primes
  have h := arity_mem i
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h <;> rw [h] <;> decide

theorem denominator_pos (i : ℕ) : 0 < denominator i := by
  induction i with
  | zero => decide
  | succ i ih => rw [denominator_succ]; exact Nat.mul_pos ih (by have := arity_bounds i; omega)

theorem arity_four (i : ℕ) :
    arity i * arity (i+1) * arity (i+2) * arity (i+3) = 210 := by
  simp only [arity]
  have ht : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (i+1)%4 = (i%4+1)%4 := by omega
  have h2 : (i+2)%4 = (i%4+2)%4 := by omega
  have h3 : (i+3)%4 = (i%4+3)%4 := by omega
  rw [h1,h2,h3]
  interval_cases h : i%4 <;> decide

theorem denominator_four_rounds (i k : ℕ) :
    denominator (i + 4*k) = denominator i * 210^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := i + 4*k
    change denominator (i+4*(k+1)) = _
    rw [show i+4*(k+1) = (((a+1)+1)+1)+1 by dsimp [a]; omega]
    simp only [denominator_succ, Nat.mul_assoc]
    have ha : denominator a = denominator i * 210 ^ k := ih
    rw [ha, pow_succ, ← Nat.mul_assoc, ← arity_four a]
    ac_rfl

theorem denominator_dvd {i j : ℕ} (hj : i ≤ j) : denominator i ∣ denominator j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d with
  | zero => simp
  | succ d ih =>
    exact dvd_trans ih (show denominator (i+d) ∣ denominator (i+d+1) by rw [denominator_succ]; exact dvd_mul_right _ _)

theorem onGrid_mono {i j : ℕ} (h : i ≤ j) {x : ℝ} (hx : OnGrid i x) : OnGrid j x := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨d, hd⟩ := denominator_dvd h
  refine ⟨v*d, ?_⟩
  have hi : (denominator i : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos i).ne'
  have hdd : d ≠ 0 := by intro he; rw [he, Nat.mul_zero] at hd; exact (denominator_pos j).ne' hd
  rw [hd]; push_cast; field_simp

theorem oldCut_unique {i j : ℕ} {x : ℝ} (hi : OldCut i x) (hj : OldCut j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2 (onGrid_mono h hi.1)).elim
  · exact h
  · exact (hi.2 (onGrid_mono h hj.1)).elim

/-- Every actual split schedule uses only the three primes different from b. -/
theorem schedule_other_primes {b : ℕ+} {k : ℕ} {s : List ℕ+} (hb : b ∈ primes)
    (hs : s ∈ refinementSequences b k) {p : ℕ+} (hp : p ∈ s) :
    p ∈ primes ∧ p ≠ b := by
  unfold refinementSequences at hs
  obtain ⟨left, _, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨right, _, rfl⟩ := List.mem_map.mp hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
  dsimp only
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hb
  split_ifs <;> rcases hb with rfl|rfl|rfl|rfl <;> decide

private theorem listed_divides (p : ℕ+) (hp : p ∈ primes) : p.val ∣ 210 := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> decide

private theorem listed_coprime {p q : ℕ+} (hp : p ∈ primes) (hq : q ∈ primes) (hne : p ≠ q) :
    Nat.Coprime p.val q.val := by
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> first | contradiction | decide

def refinementDenom (s : List ℕ+) : ℕ := (s.map PNat.val).prod

theorem refinementDenom_dvd {s : List ℕ+} (h : ∀ p ∈ s, p ∈ primes) :
    refinementDenom s ∣ 210 ^ s.length := by
  induction s with
  | nil => simp [refinementDenom]
  | cons p s ih =>
    simp only [refinementDenom, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_dvd_mul (listed_divides p (h p (by simp))) (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem refinementDenom_coprime {b : ℕ+} {s : List ℕ+} (hb : b ∈ primes)
    (h : ∀ p ∈ s, p ∈ primes ∧ p ≠ b) : Nat.Coprime b.val (refinementDenom s) := by
  induction s with
  | nil => simp [refinementDenom]
  | cons p s ih =>
    have hp := h p (by simp)
    simp only [refinementDenom, List.map_cons, List.prod_cons]
    exact (listed_coprime hb hp.1 (Ne.symm hp.2)).mul_right (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

/-- A refinement endpoint inside an old parent lies on the full cyclic grid
after four cyclic divisions per refinement round. -/
theorem refinement_onGrid {i : ℕ} {x : ℝ} (hx : OnGrid i x) (v : ℕ)
    {s : List ℕ+} (hs : ∀ p ∈ s, p ∈ primes) :
    OnGrid (i+4*s.length) (x + (v : ℝ) * mesh i / refinementDenom s) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨c, hc⟩ := refinementDenom_dvd hs
  refine ⟨m * ((210 : ℤ)^s.length) + v*c, ?_⟩
  have hd : (denominator i : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos i).ne'
  have ha : 0 < refinementDenom s := by
    unfold refinementDenom
    exact List.prod_pos (by intro q hq; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq; exact p.2)
  have hA : (refinementDenom s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hpow : (210:ℝ)^s.length = refinementDenom s * (c:ℝ) := by exact_mod_cast hc
  simp only [mesh, denominator_four_rounds, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => v * z) hpow]

/-- A mark y in the refinement of a coordinate cell containing an old
interior cut z differs from it by a nonzero signed offset of size <49.
The integer t labels the old refinement cell before its q-fold split. -/
theorem endpoint_offset {A b q t v j : ℕ} (hA : 0 < A) (hb : 0 < b)
    (hc : Nat.Coprime b A) (hj : 0 < j) (hjb : j < b)
    (hsmall : b*q ≤ 49) (hv₁ : q*t ≤ v) (hv₂ : v ≤ q*(t+1))
    (hz₁ : b*(q*t) < A*j) (hz₂ : A*j < b*(q*(t+1)))
    (x r : ℝ) :
    ∃ a : ℤ, 0 < |a| ∧ |a| < 49 ∧
      x + (v:ℝ)*r/A = (x + (j:ℝ)*r/b) + (a:ℝ)*r/(b*A) := by
  let a : ℤ := (b:ℤ)*v - (A:ℤ)*j
  have hne : a ≠ 0 := by
    intro ha
    have h : b*v = A*j := by exact_mod_cast (sub_eq_zero.mp ha : (b:ℤ)*v = (A:ℤ)*j)
    have hd : b ∣ A*j := h ▸ dvd_mul_right b v
    exact (Nat.not_dvd_of_pos_of_lt hj hjb) (hc.dvd_of_dvd_mul_left hd)
  refine ⟨a, abs_pos.mpr hne, ?_, ?_⟩
  · apply abs_lt.mpr
    have hL := Nat.mul_le_mul_left b hv₁
    have hU := Nat.mul_le_mul_left b hv₂
    dsimp [a]
    zify at hsmall hL hU hz₁ hz₂
    constructor <;> nlinarith
  · have hAr : (A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
    have hbr : (b:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    dsimp [a]; push_cast; field_simp; ring

theorem mesh_pos (i : ℕ) : 0 < mesh i := by
  unfold mesh
  exact one_div_pos.mpr (Nat.cast_pos.mpr (denominator_pos i))

theorem grid_index {i : ℕ} {x : ℝ} (hx : OnGrid i x) :
    (⌊x * denominator i⌋ : ℝ) * mesh i = x := by
  obtain ⟨m,rfl⟩ := hx
  have hd : (denominator i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_pos i).ne'
  rw [div_mul_cancel₀ _ hd, Int.floor_intCast]; unfold mesh; ring

theorem no_grid_in_cell {i : ℕ} {x a : ℝ} (hx : OnGrid i x) (ha : OnGrid i a)
    (h₁ : a < x) (h₂ : x < a+mesh i) : False := by
  have hax := grid_index ha
  have hxx := grid_index hx
  let j := ⌊x * denominator i⌋
  let k := ⌊a * denominator i⌋
  have hlt : k < j := by
    have h' : (k:ℝ) * mesh i < (j:ℝ) * mesh i := hax ▸ hxx ▸ h₁
    exact_mod_cast (lt_of_mul_lt_mul_right h' (mesh_pos i).le)
  have h' : (j:ℝ) * mesh i < ((k:ℝ)+1) * mesh i := by
    dsimp [j,k]; rw [add_mul, one_mul, hax, hxx]; exact h₂
  have hgt : j < k+1 := by exact_mod_cast (lt_of_mul_lt_mul_right h' (mesh_pos i).le)
  omega

theorem leaf_before_hit {i k ell : ℕ} {a x : ℝ} (ha : OnGrid ell a)
    (hx : OnGrid (i+4*k) x) (h₁ : a < x) (h₂ : x < a+mesh ell) : ell < i+4*k := by
  by_contra! h
  exact no_grid_in_cell (onGrid_mono h hx) ha h₁ h₂

/-- At most q+1 integer indices fit in a real interval of length q grid steps. -/
theorem count_grid_interval (S : Finset ℝ) {i q : ℕ} {a : ℝ}
    (hg : ∀ x ∈ S, OnGrid i x)
    (hb : ∀ x ∈ S, a ≤ x ∧ x ≤ a + q * mesh i) : S.card ≤ q+1 := by
  classical
  let J (x : ℝ) := ⌊x * denominator i⌋
  have coords {x : ℝ} (hx : x ∈ S) : (J x : ℝ) * mesh i = x := grid_index (hg x hx)
  by_cases hn : S.Nonempty
  · let A := S.min' hn
    have hA : A ∈ S := S.min'_mem hn
    let T := Finset.Icc (J A) (J A + q)
    have hinj : Set.InjOn J (S : Set ℝ) := by
      intro x hx y hy he
      rw [← coords hx, ← coords hy, he]
    have hm : Set.MapsTo J (S : Set ℝ) (T : Set ℤ) := by
      intro x hx
      apply Finset.mem_Icc.mpr
      constructor
      · have hl : (J A:ℝ)*mesh i ≤ (J x:ℝ)*mesh i := by
          rw [coords hA,coords hx]; exact S.min'_le _ hx
        exact_mod_cast (le_of_mul_le_mul_right hl (mesh_pos i))
      · have hu : (J x:ℝ)*mesh i ≤ ((J A:ℝ)+q)*mesh i := by
          rw [add_mul,coords hA,coords hx]
          linarith [(hb x hx).2,(hb A hA).1]
        exact_mod_cast (le_of_mul_le_mul_right hu (mesh_pos i))
    calc
      S.card ≤ T.card := Finset.card_le_card_of_injOn J hm hinj
      _ = q+1 := by simp [T, Int.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- The near shell around the test cell contains at most eight eligible grid points. -/
theorem near_count (S : Finset ℝ) {i : ℕ} {a : ℝ}
    (hg : ∀ z ∈ S, OnGrid i z)
    (hz : ∀ z ∈ S, a-2*mesh i ≤ z ∧ z ≤ a+mesh i+2*mesh i) : S.card ≤ 8 := by
  apply count_grid_interval S (i:=i) (q:=7) (a:=a-2*mesh i) hg
  intro z hm
  constructor
  · exact (hz z hm).1
  · have := mesh_pos i; norm_num; linarith [(hz z hm).2]

/-- Both pieces of an outer shell occupy intervals of length R. A common grid
of mesh at least R/7 can contain at most eight points in each piece. -/
theorem shell_count (S : Finset ℝ) {i : ℕ} {left right R : ℝ}
    (hg : ∀ z ∈ S, OnGrid i z) (hR : R ≤ 7*mesh i)
    (hz : ∀ z ∈ S, z ∈ Set.Icc (left-2*R) (left-R) ∨
                     z ∈ Set.Icc (right+R) (right+2*R)) : S.card ≤ 16 := by
  classical
  let L := S.filter fun z => z ∈ Set.Icc (left-2*R) (left-R)
  let U := S.filter fun z => z ∈ Set.Icc (right+R) (right+2*R)
  have covered : S ⊆ L ∪ U := by
    intro z hm
    rcases hz z hm with h|h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hm,h⟩))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hm,h⟩))
  have hL : L.card ≤ 8 := by
    apply count_grid_interval L (i:=i) (q:=7) (a:=left-2*R)
      (fun z h => hg z (Finset.mem_filter.mp h).1)
    intro z hm
    have h : z ∈ Set.Icc (left-2*R) (left-R) := (Finset.mem_filter.mp hm).2
    exact ⟨h.1, by norm_num; linarith [h.2]⟩
  have hU : U.card ≤ 8 := by
    apply count_grid_interval U (i:=i) (q:=7) (a:=right+R)
      (fun z h => hg z (Finset.mem_filter.mp h).1)
    intro z hm
    have h : z ∈ Set.Icc (right+R) (right+2*R) := (Finset.mem_filter.mp hm).2
    exact ⟨h.1, by norm_num; linarith [h.2]⟩
  exact (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans
    (show L.card+U.card ≤ 16 by omega))

/-- The first level at which the interior j/b cut of a full-grid cell occurs. -/
theorem oldCut_from_parent {i : ℕ} {x : ℝ} (hx : OnGrid i x) {j : ℕ}
    (hj : 0 < j) (hjb : j < arity i) :
    OldCut i (x + (j:ℝ) * mesh i / arity i) := by
  have hden : 0 < (denominator i : ℝ) := Nat.cast_pos.mpr (denominator_pos i)
  have hb : 0 < (arity i : ℝ) := by exact_mod_cast (show 0 < arity i by have := arity_bounds i; omega)
  constructor
  · obtain ⟨m,rfl⟩ := hx
    refine ⟨m * (arity i : ℤ) + j, ?_⟩
    rw [denominator_succ]; unfold mesh; push_cast; field_simp
  · intro hg
    apply no_grid_in_cell hg hx
    · have hj' : (0:ℝ)<j := Nat.cast_pos.mpr hj
      exact lt_add_of_pos_right _ (div_pos (mul_pos hj' (mesh_pos i)) hb)
    · apply add_lt_add_right
      apply (div_lt_iff₀ hb).mpr
      have hj' : (j:ℝ)<(arity i:ℝ) := by exact_mod_cast hjb
      nlinarith only [mul_lt_mul_of_pos_right hj' (mesh_pos i)]

/-- Across varying birth levels, all cuts in a shell of radius R live on
one common cyclic grid with spacing at least R/7. -/
theorem shell_common_grid (levels : Finset ℕ) (hn : levels.Nonempty) {R : ℝ}
    (hR : ∀ i ∈ levels, R ≤ mesh i) :
    ∃ j, R ≤ 7*mesh j ∧ ∀ i ∈ levels, ∀ z, OldCut i z → OnGrid j z := by
  let m := levels.max' hn
  have hmem : m ∈ levels := levels.max'_mem hn
  refine ⟨m+1, ?_, ?_⟩
  · apply (hR m hmem).trans
    have hb : 0 < (arity m : ℝ) := by exact_mod_cast (show 0 < arity m by have := arity_bounds m; omega)
    have hb' : (arity m:ℝ) ≤ 7 := by exact_mod_cast (arity_bounds m).2
    have hd : (0:ℝ) < denominator m := Nat.cast_pos.mpr (denominator_pos m)
    unfold mesh
    rw [denominator_succ, Nat.cast_mul]
    field_simp
    exact_mod_cast (arity_bounds m).2
  · intro i hi z hz
    exact onGrid_mono (Nat.succ_le_succ (levels.le_max' i hi)) hz.1

/-- A round-k endpoint of the grouped coordinate partition. The integer t is
the address of the refinement cell before its q-fold split. That cell is
split precisely when the interior contains an original j/b cut. -/
def Introduced (i : ℕ) (s : List ℕ+) (y : ℝ) : Prop :=
  ∃ (pre : List ℕ+) (q : ℕ+) (post : List ℕ+) (x : ℝ) (j t v : ℕ),
    s = pre ++ q :: post ∧ OnGrid i x ∧
    0 < j ∧ j < arity i ∧
    arity i * t < refinementDenom pre * j ∧
    refinementDenom pre * j < arity i * (t+1) ∧
    q.val*t < v ∧ v < q.val*(t+1) ∧
    y = x + (v:ℝ)*mesh i/refinementDenom (pre ++ [q])

/-- The coordinate endpoints used when refining cyclic level i. -/
def groupedEndpoints (i : ℕ) (s : List ℕ+) : Set ℝ :=
  {y | OnGrid i y ∨ Introduced i s y}

theorem grouped_grid {i K : ℕ} {s : List ℕ+}
    (hs : s ∈ refinementSequences (primes[i%4]!) K) {y : ℝ} (hy : Introduced i s y) :
    ∃ k ∈ Finset.Icc 1 s.length, ∃ z, OldCut i z ∧
       ∃ a : ℤ, 0 < |a| ∧ |a| < 49 ∧
         y = z + (a:ℝ)*mesh i / (arity i * refinementDenom (s.take k)) ∧
         OnGrid (i+4*k) y ∧ |y-z| ≤ mesh i := by
  obtain ⟨pre,q,post,x,j,t,v,rfl,hx,hj,hjb,hlo,hhi,hv₁,hv₂,rfl⟩ := hy
  let active := pre ++ [q]
  let b := primes[i%4]!
  have hpre : ∀ p ∈ active, p ∈ primes ∧ p ≠ b := by
    intro p hp
    apply schedule_other_primes (arity_mem i) hs
    simpa [active] using (List.mem_append_left post hp : p ∈ active ++ post)
  have hq := hpre q (by simp [active])
  have hmax : (q:ℕ) ≤ 7 := by
    have h := hq.1
    simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  have ha : 0 < refinementDenom active := by
    unfold refinementDenom
    exact List.prod_pos (by intro u hu; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu; exact p.2)
  have hap : refinementDenom active = refinementDenom pre * q.val := by simp [active, refinementDenom]
  have hlo' : arity i*(q.val*t) < refinementDenom active*j := by
    rw [hap]
    calc
      _ = q.val * (arity i * t) := by ac_rfl
      _ < q.val * (refinementDenom pre * j) := Nat.mul_lt_mul_of_pos_left hlo q.2
      _ = _ := by ac_rfl
  have hhi' : refinementDenom active*j < arity i*(q.val*(t+1)) := by
    rw [hap]
    calc
      _ = q.val * (refinementDenom pre * j) := by ac_rfl
      _ < q.val * (arity i * (t+1)) := Nat.mul_lt_mul_of_pos_left hhi q.2
      _ = _ := by ac_rfl
  obtain ⟨a,ha₁,ha₂,he⟩ := endpoint_offset ha (Nat.lt_of_lt_of_le (by decide : 0<2) (arity_bounds i).1)
    (refinementDenom_coprime (arity_mem i) hpre) hj hjb
    (Nat.mul_le_mul (arity_bounds i).2 hmax) hv₁.le hv₂.le hlo' hhi' x (mesh i)
  refine ⟨active.length, ?_, x+(j:ℝ)*mesh i/arity i, oldCut_from_parent hx hj hjb,
    a,ha₁,ha₂,?_,?_,⟩
  · simp [active]
  · have htake : (pre ++ q :: post).take active.length = active := by
      simpa [active, List.append_assoc] using (List.take_left (l₁:=active) (l₂:=post))
    rw [htake]; exact he
  · refine ⟨refinement_onGrid hx v (fun p hp => (hpre p hp).1), ?_⟩
    have hP : 0 < refinementDenom pre := by
      unfold refinementDenom
      exact List.prod_pos (by intro p hp; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp; exact u.2)
    have ht : t < refinementDenom pre := by
      have := hlo.trans (Nat.mul_lt_mul_of_pos_left hjb hP)
      rw [Nat.mul_comm _ (arity i)] at this
      exact Nat.lt_of_mul_lt_mul_left this
    have hvb : v ≤ refinementDenom active := by
      rw [hap, Nat.mul_comm]
      exact hv₂.le.trans (Nat.mul_le_mul_left _ ht)
    have hbr : (0:ℝ) < arity i := by exact_mod_cast hj.trans hjb
    have hAr : (0:ℝ) < refinementDenom active := by exact_mod_cast ha
    have y₀ : 0 ≤ (v:ℝ)*mesh i/refinementDenom active := by positivity [mesh_pos i]
    have z₀ : 0 ≤ (j:ℝ)*mesh i/arity i := by positivity [mesh_pos i]
    have y₁ : (v:ℝ)*mesh i/refinementDenom active ≤ mesh i := by
      apply (div_le_iff₀ hAr).mpr
      rw [mul_comm (mesh i)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hvb) (mesh_pos i).le
    have z₁ : (j:ℝ)*mesh i/arity i ≤ mesh i := by
      apply (div_le_iff₀ hbr).mpr
      rw [mul_comm (mesh i)]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjb.le) (mesh_pos i).le
    change |x+(v:ℝ)*mesh i/refinementDenom active - (x+(j:ℝ)*mesh i/arity i)| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩


theorem denominator_mono {i j : ℕ} (h : i ≤ j) : denominator i ≤ denominator j :=
  Nat.le_of_dvd (denominator_pos j) (denominator_dvd h)

theorem mesh_le_one (i : ℕ) : mesh i ≤ 1 := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr (denominator_pos i))).mpr
  simpa using (show (1:ℝ) ≤ denominator i by exact_mod_cast denominator_pos i)

/-- Each four cyclic divisions multiplies the denominator by exactly 210,
so a far shell reached in k rounds has dyadic index at most 8k. -/
theorem shell_scale {s i ell k : ℕ} (h : (2:ℝ)^s * mesh ell ≤ mesh i)
    (hh : ell ≤ i + 4*k) : s ≤ 8*k := by
  have hd : 0 < (denominator ell : ℝ) := Nat.cast_pos.mpr (denominator_pos _)
  have hi : 0 < (denominator i : ℝ) := Nat.cast_pos.mpr (denominator_pos _)
  have powR : (2:ℝ)^s * denominator i ≤ denominator ell := by
    unfold mesh at h
    rw [mul_one_div, div_le_div_iff₀ hd hi, one_mul] at h
    exact h
  have hden := denominator_mono hh
  rw [denominator_four_rounds] at hden
  have h' : 2^s * denominator i ≤ 210^k * denominator i := by
    rw [Nat.mul_comm (210^k)]; exact (show 2^s * denominator i ≤ denominator ell by exact_mod_cast powR).trans hden
  have hh' : (2:ℕ)^s ≤ 2^(8*k) := by
    rw [pow_mul]
    exact (Nat.le_of_mul_le_mul_right h' (denominator_pos i)).trans (Nat.pow_le_pow_left (by decide) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh'

/-- The test interval is [a,a+h]. Distance to it vanishes on the interval. -/
noncomputable def intervalDistance (a h z : ℝ) := max 0 (max (a-z) (z-(a+h)))

theorem intervalDistance_nonneg (a h z : ℝ) : 0 ≤ intervalDistance a h z := le_max_left _ _

theorem intervalDistance_le_abs {a h z y : ℝ} (hy : y ∈ Set.Icc a (a+h)) :
    intervalDistance a h z ≤ |y-z| := by
  apply max_le (abs_nonneg _)
  exact max_le (by linarith [hy.1, le_abs_self (y-z)]) (by linarith [hy.2, neg_le_abs (y-z)])

theorem near_interval {a h z : ℝ} (hz : intervalDistance a h z ≤ 2*h) :
    a-2*h ≤ z ∧ z ≤ a+h+2*h := by
  have hz' := (max_le_iff.mp (max_le_iff.mp hz).2)
  constructor <;> linarith [hz'.1, hz'.2]

theorem shell_interval {a h z R : ℝ} (hR : 0 < R)
    (hl : R ≤ intervalDistance a h z) (hu : intervalDistance a h z ≤ 2*R) :
    z ∈ Set.Icc (a-2*R) (a-R) ∨ z ∈ Set.Icc (a+h+R) (a+h+2*R) := by
  have qu := max_le_iff.mp (max_le_iff.mp hu).2
  rcases le_max_iff.mp hl with hl|hl
  · linarith
  · rcases le_max_iff.mp hl with hl|hl
    · left; constructor <;> linarith [qu.1]
    · right; constructor <;> linarith [qu.2]

/-- A finite list containing all old-cut candidates of any level older than
ell that might send an introduced endpoint into this test interval. -/
noncomputable def possibleCuts (ell : ℕ) (a : ℝ) : Finset ℝ :=
  (Finset.Icc ⌊(a-1)*denominator ell⌋ ⌈(a+mesh ell+1)*denominator ell⌉).image
    (fun t : ℤ => (t:ℝ)*mesh ell)

theorem mem_possibleCuts {ell i : ℕ} {a z y : ℝ} (hi : i < ell) (hz : OldCut i z)
    (hy : y ∈ Set.Icc a (a+mesh ell)) (hd : |y-z| ≤ mesh i) :
    z ∈ possibleCuts ell a := by
  classical
  have hg := grid_index (onGrid_mono hi hz.1)
  apply Finset.mem_image.mpr
  refine ⟨_, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hg⟩
  · apply Int.floor_le_floor
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith [hy.1, (abs_le.mp hd).2, mesh_le_one i]
  · exact (Int.floor_le_ceil _).trans (Int.ceil_le_ceil (mul_le_mul_of_nonneg_right
      (by linarith [hy.2, (abs_le.mp hd).1, mesh_le_one i]) (Nat.cast_nonneg _)))

end CubeJohnNirenberg.AlgorithmC.Endpoint
