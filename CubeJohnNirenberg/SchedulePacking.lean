module

public import CubeJohnNirenberg.Algorithm
import Mathlib.Tactic

public section
namespace CubeJohnNirenberg.AlgorithmC.Schedule

def indexedLabel (j : ℕ) : ℚ :=
  let w := 2 ^ Nat.log2 (j + 1)
  ((2 * (j + 1 - w) + 1 : ℕ) : ℚ) / (2 * (w : ℚ))

@[expose] def row (h : ℕ) : List ℚ :=
  (List.range (2 ^ h)).map fun m => ((2 * m + 1 : ℕ) : ℚ) / 2 ^ (h + 1)

private theorem row_agrees (h m : ℕ) (hm : m < 2 ^ h) :
    ((2 * m + 1 : ℕ) : ℚ) / 2 ^ (h + 1) = indexedLabel (2 ^ h - 1 + m) := by
  have hpos : 0 < (2 : ℕ) ^ h := by positivity
  have e : 2 ^ h - 1 + m + 1 = 2 ^ h + m := by omega
  have log_eq : (2 ^ h + m).log2 = h := by
    rw [Nat.log2_eq_iff (by omega)]
    rw [pow_succ]
    omega
  simp [indexedLabel, e, log_eq, pow_succ, mul_comm]

private theorem full_rows (h : ℕ) :
    (List.range h).flatMap row = (List.range (2 ^ h - 1)).map indexedLabel := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hp : 0 < (2 : ℕ) ^ h := by positivity
    have count : 2 ^ (h + 1) - 1 = (2 ^ h - 1) + 2 ^ h := by rw [pow_succ]; omega
    rw [List.range_succ, List.flatMap_append, ih, count, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    apply congrArg (List.append _)
    apply List.map_congr_left
    intro m hm
    exact row_agrees h m (List.mem_range.mp hm)

theorem label_identity (k : ℕ) :
    ((List.range (k.log2 + 1)).flatMap row).take k =
      (List.range k).map indexedLabel := by
  rw [full_rows, ← List.map_take, List.take_range, min_eq_left]
  by_cases hk : k = 0
  · omega
  · have bound := ((Nat.log2_eq_iff hk).mp (rfl : k.log2 = k.log2)).2
    omega


/-- The exact ordered list used inside the approved refinement schedule. -/
@[expose] def labels (k : ℕ) : List ℚ := ((List.range (k.log2 + 1)).flatMap row).take k

theorem raw_labels_eq (k : ℕ) : ((List.range (k.log2 + 1)).flatMap fun h =>
    (List.range (2 ^ h)).map fun m => ((2 * m + 1 : ℕ) : ℚ) / 2 ^ (h + 1)).take k =
      labels k := rfl

@[simp] theorem labels_length (k : ℕ) : (labels k).length = k := by
  simp [labels, label_identity]

theorem labels_prefix {k K : ℕ} (hk : k ≤ K) : labels k <+: labels K := by
  rw [labels, labels, label_identity, label_identity]
  have eq : K = k + (K - k) := by omega
  rw [eq, List.range_add, List.map_append]
  exact ⟨_, rfl⟩

/-- Completing h rows includes every interior multiple of 2⁻ʰ. -/
theorem dyadic_grid_mem_rows {h j : ℕ} (hj : 0 < j) (hj' : j < 2 ^ h) :
    (j : ℚ) / 2 ^ h ∈ (List.range h).flatMap row := by
  induction h generalizing j with
  | zero => simp at hj'; omega
  | succ h ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append]
    have top : j < 2 ^ h * 2 := by simpa [pow_succ] using hj'
    rcases Nat.mod_two_eq_zero_or_one j with even | odd
    · left
      have hp : 0 < j / 2 := by omega
      have hhalf : j / 2 < 2 ^ h := by omega
      have hj2 : j / 2 * 2 = j := by omega
      have eq : (j : ℚ) / 2 ^ (h + 1) = ((j / 2 : ℕ) : ℚ) / 2 ^ h := by
        have c : (j : ℚ) = (j / 2 : ℕ) * (2 : ℚ) := by exact_mod_cast hj2.symm
        rw [c, pow_succ]; field_simp
      rw [eq]
      exact ih hp hhalf
    · right
      have hh : j / 2 < 2 ^ h := by omega
      have heq : 2 * (j / 2) + 1 = j := by omega
      exact List.mem_map.mpr ⟨j / 2, List.mem_range.mpr hh, by rw [heq]⟩

theorem dyadic_grid_mem {h j k : ℕ} (hk : 2 ^ h ≤ k + 1) (hj : 0 < j)
    (hj' : j < 2 ^ h) : (j : ℚ) / 2 ^ h ∈ labels k := by
  have mem := dyadic_grid_mem_rows hj hj'
  rw [full_rows] at mem
  obtain ⟨m, hm, hm'⟩ := List.mem_map.mp mem
  rw [labels, label_identity]
  apply List.mem_map.mpr
  exact ⟨m, List.mem_range.mpr (by have := List.mem_range.mp hm; omega), hm'⟩

/-- Any gap between labels in the prefix has length at most 2/(k+1).
The endpoints x and y need not themselves be on the grid. -/
theorem gap_length {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1)
    (hgap : ∀ q ∈ labels k, ¬ (x < (q : ℝ) ∧ (q : ℝ) < y)) :
    y - x ≤ 2 / ((k : ℝ) + 1) := by
  let h := (k + 1).log2
  let q := 2 ^ h
  have hlog := (Nat.log2_eq_iff (n := k + 1) (by omega)).mp (rfl : (k+1).log2 = h)
  have hlo : q ≤ k + 1 := hlog.1
  have hhi : k + 1 < q * 2 := by simpa [q, pow_succ] using hlog.2
  have hq : 0 < q := by dsimp [q]; positivity
  have qr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr : (k : ℝ) + 1 ≤ (q : ℝ) * 2 := by exact_mod_cast hhi.le
  calc
    y - x ≤ 1 / (q : ℝ) := by
      by_contra! long
      let j := ⌊(q : ℝ) * x⌋₊ + 1
      have hjpos : 0 < j := Nat.succ_pos _
      have jbound : (j : ℝ) ≤ (q : ℝ) * x + 1 := by
        simp only [j, Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (mul_nonneg qr.le hx)) le_rfl
      have jleft : (q : ℝ) * x < (j : ℝ) := by
        simpa only [j, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((q : ℝ) * x)
      have gap : 1 < (y - x) * (q : ℝ) := (div_lt_iff₀ qr).mp long
      have jright : (j : ℝ) < (q : ℝ) * y := by nlinarith only [jbound, gap]
      have jtop : (j : ℝ) < (q : ℝ) := by
        calc
          _ < (q : ℝ) * y := jright
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hy qr.le
      have jlt : j < q := by exact_mod_cast jtop
      have node := dyadic_grid_mem hlo hjpos jlt
      have nolabel := hgap _ node
      push_cast at nolabel
      have eq : (q : ℝ) = (2 : ℝ) ^ h := by simp [q]
      rw [← eq] at nolabel
      exact nolabel ⟨(lt_div_iff₀ qr).mpr (by linarith only [jleft]),
        (div_lt_iff₀ qr).mpr (by linarith only [jright])⟩
    _ ≤ _ := (div_le_div_iff₀ qr (by positivity)).mpr (by linarith only [hr])


open MeasureTheory

/-- Number of labels to the left of a cut. -/
@[expose] noncomputable def cutRank (qs : List ℚ) (x : ℝ) :=
  qs.countP fun (q : ℚ) => decide ((q : ℝ) < x)

theorem cutRank_mono (qs : List ℚ) : Monotone (cutRank qs) := by
  intro x y h
  exact List.countP_mono_left fun a _ hp =>
    decide_eq_true (lt_of_lt_of_le (of_decide_eq_true hp) h)

theorem cutRank_strict_of_separator (qs : List ℚ) {x y : ℝ} {q : ℚ}
    (hq : q ∈ qs) (hx : x < q) (hy : (q : ℝ) < y) : cutRank qs x < cutRank qs y := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hq
  have hxy := (hx.trans hy).le
  have hp := cutRank_mono pre hxy
  have ha := cutRank_mono post hxy
  unfold cutRank at *
  simp [List.countP_append, not_lt.mpr hx.le, hy]
  omega

/-- One gap for cuts sampled from the interval (3/4,1). -/
def cutGap (k rank : ℕ) : Set ℝ :=
  {x | x ∈ Set.Ioo (3/4 : ℝ) 1 ∧ cutRank (labels k) x = rank}

/-- A prefix rank has probability at most 8/(k+1) under the uniform cut. -/
theorem single_cut_probability (k rank : ℕ) :
    4 * volume.real (cutGap k rank) ≤ 8 / ((k : ℝ) + 1) := by
  have distBound (x : ℝ) (hx : x ∈ cutGap k rank) (y : ℝ) (hy : y ∈ cutGap k rank) :
      y - x ≤ 2 / ((k : ℝ) + 1) := by
    apply gap_length (le_trans (by norm_num) hx.1.1.le) hy.1.2.le
    intro q hq hbetween
    have h := cutRank_strict_of_separator (labels k) hq hbetween.1 hbetween.2
    exact (hx.2.trans hy.2.symm).not_lt h
  have hd : Metric.ediam (cutGap k rank) ≤ ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr
      ⟨distBound y hy x hx, distBound x hx y hy⟩)
  have hvol := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((Real.volume_le_diam (cutGap k rank)).trans hd)
  rw [ENNReal.toReal_ofReal (by positivity)] at hvol
  change 4 * (volume (cutGap k rank)).toReal ≤ _
  convert mul_le_mul_of_nonneg_left hvol (by norm_num : (0:ℝ) ≤ 4) using 1; ring

/-- For two independent uniform cuts, the unordered pair of prefix gaps has
probability at most 128/(k+1)^2. The factor 16 normalizes product Lebesgue
measure on the square of side 1/4. -/
theorem double_cut_probability (k r s : ℕ) :
    16 * (volume.prod volume).real
      ((cutGap k r ×ˢ cutGap k s) ∪ (cutGap k s ×ˢ cutGap k r)) ≤
        128 / ((k : ℝ) + 1) ^ 2 := by
  have h := measureReal_union_le (μ := volume.prod volume)
    (cutGap k r ×ˢ cutGap k s) (cutGap k s ×ˢ cutGap k r)
  simp only [measureReal_prod_prod] at h
  have hr := single_cut_probability k r
  have hs := single_cut_probability k s
  have prod := mul_le_mul hr hs (by positivity : 0 ≤ 4 * volume.real (cutGap k s))
    (by positivity)
  have hw := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 16)
  have div : (8 / ((k : ℝ) + 1)) * (8 / ((k : ℝ) + 1)) * 2 =
      128 / ((k : ℝ) + 1) ^ 2 := by field_simp; ring
  rw [← div]
  linarith only [hw, show 16 * (volume.real (cutGap k r) * volume.real (cutGap k s) +
    volume.real (cutGap k s) * volume.real (cutGap k r)) ≤
    2 * ((8 / ((k : ℝ) + 1)) * (8 / ((k : ℝ) + 1))) by nlinarith only [prod]]


private theorem takeWhile_below_eq_filter (qs : List ℚ) (x : ℝ)
    (hs : qs.Pairwise (· ≤ ·)) :
    qs.takeWhile (fun (q : ℚ) => decide ((q : ℝ) < x)) =
      qs.filter (fun (q : ℚ) => decide ((q : ℝ) < x)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hrest, ht⟩ := List.pairwise_cons.mp hs
    by_cases hq : (q : ℝ) < x
    · simpa [hq] using congrArg (List.cons q) (ih ht)
    · have never (a : ℚ) (ha : a ∈ qs) : ¬(a : ℝ) < x := by
        have hle : (q : ℝ) ≤ a := by exact_mod_cast hrest a ha
        exact not_lt.mpr (le_trans (le_of_not_gt hq) hle)
      simp [hq, List.filter_eq_nil_iff]
      exact fun a ha => le_of_not_gt (never a ha)

theorem index_before_cut (qs : List ℚ) (x : ℝ) (hs : qs.Pairwise (· ≤ ·))
    {q : ℚ} (hq : q ∈ qs) : qs.idxOf q < cutRank qs x ↔ (q : ℝ) < x := by
  have pref := (qs.takeWhile_prefix (fun (q : ℚ) => decide ((q : ℝ) < x))).mem_iff_idxOf_lt_length q
  rw [takeWhile_below_eq_filter qs x hs] at pref
  rw [cutRank, List.countP_eq_length_filter, ← pref, List.mem_filter]
  simp [hq]

/-- The search sequence induced by cuts x ≤ y, in the original round order. -/
@[expose] noncomputable def cutSequence (b : ℕ+) (k : ℕ) (x y : ℝ) : List ℕ+ :=
  let allowed := primes.erase b
  (labels k).map fun (q : ℚ) =>
    let block := if (q : ℝ) < x then 0 else if (q : ℝ) < y then 1 else 2
    allowed[block]!

/-- Every pair of ordered cuts really gives one of the explicit schedules
tested by Algorithm C for that parent and stage. -/
theorem cutSequence_mem (b : ℕ+) (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    cutSequence b k x y ∈ refinementSequences b k := by
  let qs := labels k
  let sorted := qs.mergeSort
  let left := cutRank sorted x
  let right := cutRank sorted y
  have hrange : right ≤ k := by
    calc
      right ≤ sorted.length := List.countP_le_length
      _ = k := by simp [sorted, qs]
  have hlr : left ≤ right := cutRank_mono sorted hxy
  have ordered : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) qs
  unfold refinementSequences cutSequence
  change _ ∈ (List.range (k + 1)).flatMap (fun left =>
    (List.range' left (k + 1 - left)).map (fun right =>
      (qs.map sorted.idxOf).map (fun r =>
        (primes.erase b)[if r < left then 0 else if r < right then 1 else 2]!)))
  apply List.mem_flatMap.mpr
  refine ⟨left, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨right, ?_, ?_⟩⟩
  · exact List.mem_range'.mpr ⟨right - left, by omega, by simp; omega⟩
  · rw [List.map_map]
    apply List.map_congr_left
    intro q hq
    have hm : q ∈ sorted := List.mem_mergeSort.mpr hq
    have l := index_before_cut sorted x ordered hm
    have r := index_before_cut sorted y ordered hm
    simp only [Function.comp_apply, left, right, l, r]


theorem take_labels {k K : ℕ} (hk : k ≤ K) : (labels K).take k = labels k := by
  simp only [labels, label_identity, ← List.map_take, List.take_range, min_eq_left hk]

theorem cutSequence_take (b : ℕ+) {k K : ℕ} (hk : k ≤ K) (x y : ℝ) :
    (cutSequence b K x y).take k = cutSequence b k x y := by
  simp only [cutSequence, ← List.map_take, take_labels hk]

/-- The first three positive-weight rounds use the smallest permitted prime. -/
theorem first_three (b : ℕ+) {K : ℕ} (hK : 3 ≤ K) {x y : ℝ} (hx : 3/4 < x) :
    (cutSequence b K x y).take 3 = List.replicate 3 (primes.erase b)[0]! := by
  rw [cutSequence_take b hK, cutSequence]
  have labels3 : labels 3 = [(1/2:ℚ),1/4,3/4] := by
    rw [labels, label_identity]
    change [indexedLabel 0, indexedLabel 1, indexedLabel 2] = _
    norm_num [indexedLabel, show Nat.log2 1 = 0 by decide, show Nat.log2 2 = 1 by decide,
      show Nat.log2 3 = 1 by decide]
  rw [labels3]
  have hhalf : (1/2 : ℝ) < x := by linarith
  have hquarter : (1/4 : ℝ) < x := by linarith
  norm_num [hhalf, hquarter, hx, List.replicate_succ]

private theorem counts_by_cut (qs : List ℚ) (a b c : ℕ+) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {x y : ℝ} (hxy : x ≤ y) :
    let output := qs.map (fun (q : ℚ) => if (q : ℝ) < x then a else if (q : ℝ) < y then b else c)
    output.count a = cutRank qs x ∧ output.count a + output.count b = cutRank qs y := by
  induction qs with
  | nil => simp [cutRank]
  | cons q qs ih =>
    dsimp only at *
    obtain ⟨ih₁,ih₂⟩ := ih
    by_cases h1 : (q : ℝ) < x
    · have h2 := h1.trans_le hxy
      simp [h1, h2, hab, cutRank] at *
      omega
    · by_cases h2 : (q : ℝ) < y
      · simp [h1, h2, hab.symm, cutRank] at *
        omega
      · simp [h1, h2, hac.symm, hbc.symm, cutRank] at *
        omega

theorem cut_counts (b : ℕ+) (hb : b ∈ primes) (k : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    let allowed := primes.erase b
    let output := cutSequence b k x y
    output.count allowed[0]! = cutRank (labels k) x ∧
      output.count allowed[0]! + output.count allowed[1]! = cutRank (labels k) y := by
  let ps := primes.erase b
  have diff : ps[0]! ≠ ps[1]! ∧ ps[0]! ≠ ps[2]! ∧ ps[1]! ≠ ps[2]! := by
    simp [primes] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hc := counts_by_cut (labels k) ps[0]! ps[1]! ps[2]! diff.1 diff.2.1 diff.2.2 hxy
  have same : cutSequence b k x y = (labels k).map (fun (q : ℚ) =>
      if (q : ℝ) < x then ps[0]! else if (q : ℝ) < y then ps[1]! else ps[2]!) := by
    apply List.map_congr_left
    intro q _
    dsimp only
    split_ifs <;> rfl
  simpa only [same] using hc


/-- The joint event that the first k divisions use the first prime u times
and the second prime v times. The third multiplicity is then forced. -/
@[expose] def multiplicityEvent (b : ℕ+) (K k u v : ℕ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Ioo (3/4 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (3/4 : ℝ) 1 ∧
    let steps := (cutSequence b K (min z.1 z.2) (max z.1 z.2)).take k
    steps.count (primes.erase b)[0]! = u ∧ steps.count (primes.erase b)[1]! = v}

/-- The probability bound applies to actual prime multiplicities in every
prefix of the schedules generated by the two independent uniform cuts. -/
theorem multiplicity_probability (b : ℕ+) (hb : b ∈ primes) {K k : ℕ} (hk : k ≤ K)
    (u v : ℕ) : 16 * (volume.prod volume).real (multiplicityEvent b K k u v) ≤
      128 / ((k : ℝ) + 1) ^ 2 := by
  let R := cutGap k u
  let T := cutGap k (u + v)
  have sub : multiplicityEvent b K k u v ⊆ (R ×ˢ T) ∪ (T ×ˢ R) := by
    intro z hz
    obtain ⟨hx, hy, hcount⟩ := hz
    dsimp only at hcount
    rw [cutSequence_take b hk] at hcount
    have order : min z.1 z.2 ≤ max z.1 z.2 := min_le_max
    have counts := cut_counts b hb k order
    dsimp only at counts
    have left : cutRank (labels k) (min z.1 z.2) = u := counts.1.symm.trans hcount.1
    have right : cutRank (labels k) (max z.1 z.2) = u + v :=
      counts.2.symm.trans (congrArg₂ (· + ·) hcount.1 hcount.2)
    rcases le_total z.1 z.2 with h | h
    · left
      exact ⟨⟨hx, by simpa [min_eq_left h] using left⟩,
        ⟨hy, by simpa [max_eq_right h] using right⟩⟩
    · right
      exact ⟨⟨hx, by simpa [max_eq_left h] using right⟩,
        ⟨hy, by simpa [min_eq_right h] using left⟩⟩
  have finite : (volume.prod volume) ((R ×ˢ T) ∪ (T ×ˢ R)) ≠ ⊤ := by
    let I := Set.Ioo (3/4 : ℝ) 1
    have si : (R ×ˢ T) ∪ (T ×ˢ R) ⊆ I ×ˢ I := by
      intro z hz
      rcases hz with h | h <;> exact ⟨h.1.1, h.2.1⟩
    apply ne_top_of_le_ne_top (b := (volume.prod volume) (I ×ˢ I)) _ (measure_mono si)
    rw [Measure.prod_prod]
    have hI : volume I ≠ ⊤ := by rw [show I = _ from rfl, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top hI hI
  exact (mul_le_mul_of_nonneg_left (measureReal_mono sub finite)
    (by norm_num : (0:ℝ) ≤ 16)).trans (double_cut_probability k u (u+v))

end CubeJohnNirenberg.AlgorithmC.Schedule
