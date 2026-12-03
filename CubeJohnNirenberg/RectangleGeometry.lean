module

public import CubeJohnNirenberg.StoppingDisjoint
public import CubeJohnNirenberg.GridAddress
import Mathlib.Tactic

/-! Adaptive coordinate grouping of cubes used by the secondary search. -/

@[expose] public section
namespace CubeJohnNirenberg.Grouping

open MeasureTheory Set Finset
open scoped ENNReal
variable {n : ℕ}

structure Interval where
  lo : ℝ
  hi : ℝ
  proper : lo < hi

namespace Interval

def Within (I J : Interval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem Within.trans {I J K : Interval} (hIJ : I.Within J) (hJK : J.Within K) :
    I.Within K := ⟨hJK.1.trans hIJ.1, hIJ.2.trans hJK.2⟩

/-- The old interval has no endpoint in the interior of I. -/
def Settled (I J : Interval) : Prop :=
  I.Within J ∨ I.hi ≤ J.lo ∨ J.hi ≤ I.lo

theorem settled_iff_no_interior_endpoint (I J : Interval) :
    I.Settled J ↔
      ¬ (I.lo < J.lo ∧ J.lo < I.hi) ∧ ¬ (I.lo < J.hi ∧ J.hi < I.hi) := by
  unfold Settled Within
  have := I.proper
  have := J.proper
  grind

/-- Fraction of host I covered by old coordinate interval J. -/
noncomputable def fraction (I J : Interval) : ℝ :=
  max (min I.hi J.hi - max I.lo J.lo) 0 / (I.hi - I.lo)

theorem fraction_eq_one {I J : Interval} (h : I.Within J) : I.fraction J = 1 := by
  simp [fraction, min_eq_left h.2, max_eq_left h.1, max_eq_left (sub_nonneg.mpr I.proper.le),
    (sub_pos.mpr I.proper).ne']

private theorem fraction_eq_zero {I J : Interval} (h : I.hi ≤ J.lo ∨ J.hi ≤ I.lo) :
    I.fraction J = 0 := by
  have hd : min I.hi J.hi ≤ max I.lo J.lo := by
    rcases h with h | h
    · exact (min_le_left ..).trans (h.trans (le_max_right ..))
    · exact (min_le_right ..).trans (h.trans (le_max_left ..))
  simp [fraction, max_eq_right (sub_nonpos.mpr hd)]

theorem fraction_of_settled {I J T : Interval} (hI : I.Within J) (hJ : J.Settled T) :
    I.fraction T = J.fraction T := by
  rcases hJ with hin | hleft | hright
  · rw [fraction_eq_one (hI.trans hin), fraction_eq_one hin]
  · rw [fraction_eq_zero (Or.inl (hI.2.trans hleft)), fraction_eq_zero (Or.inl hleft)]
  · rw [fraction_eq_zero (Or.inr (hright.trans hI.1)), fraction_eq_zero (Or.inr hright)]

end Interval

abbrev Rect (n : ℕ) := Fin n → Interval

noncomputable def axis (C : Cube n) (i : Fin n) : Interval :=
  ⟨C.lower i, C.lower i + C.side, lt_add_of_pos_right _ C.side_pos⟩

def Rect.carrier (R : Rect n) : Set (Fin n → ℝ) :=
  Icc (fun i => (R i).lo) (fun i => (R i).hi)

noncomputable def Rect.density (A : Set (Fin n → ℝ)) (R : Rect n) : ℝ :=
  volume.real (A ∩ R.carrier) / volume.real R.carrier

theorem axis_carrier (C : Cube n) : Rect.carrier (axis C) = C.carrier := rfl

theorem axis_within {C P : Cube n} (hsub : C.carrier ⊆ P.carrier) (i : Fin n) :
    (axis C i).Within (axis P i) := by
  have hlo : C.lower ∈ C.carrier :=
    ⟨le_rfl, fun _ => le_add_of_nonneg_right C.side_pos.le⟩
  have hhi : (fun j => C.lower j + C.side) ∈ C.carrier :=
    ⟨fun _ => le_add_of_nonneg_right C.side_pos.le, le_rfl⟩
  exact ⟨(hsub hlo).1 i, (hsub hhi).2 i⟩

theorem Rect.volume_eq_product (R : Rect n) :
    volume.real R.carrier = ∏ i, ((R i).hi - (R i).lo) := by
  exact Real.volume_Icc_pi_toReal (fun i => (R i).proper.le)

theorem Rect.volume_pos (R : Rect n) : 0 < volume.real R.carrier := by
  rw [R.volume_eq_product]
  exact prod_pos fun i _ => sub_pos.mpr (R i).proper

/-- The exact old-cell density in a rectangle factors into interval overlap
fractions, including when an old boundary is a face of the rectangle. -/
theorem density_cube_eq_product (R : Rect n) (C : Cube n) :
    Rect.density C.carrier R = ∏ i, (R i).fraction (axis C i) := by
  have hset : C.carrier ∩ R.carrier =
      Icc (fun i => max (R i).lo (axis C i).lo) (fun i => min (R i).hi (axis C i).hi) := by
    ext x
    change ((_ ∧ _) ∧ (_ ∧ _)) ↔ (_ ∧ _)
    constructor
    · rintro ⟨⟨cl, cu⟩, rl, ru⟩
      exact ⟨fun i => max_le (rl i) (cl i), fun i => le_min (ru i) (cu i)⟩
    · rintro ⟨hl, hu⟩
      exact ⟨⟨fun i => (le_max_right ..).trans (hl i), fun i => (hu i).trans (min_le_right ..)⟩,
        ⟨fun i => (le_max_left ..).trans (hl i), fun i => (hu i).trans (min_le_left ..)⟩⟩
  rw [Rect.density, R.volume_eq_product, hset, Measure.real_def, Real.volume_Icc_pi,
    ENNReal.toReal_prod, ← Finset.prod_div_distrib]
  simp [Interval.fraction, ENNReal.toReal_ofReal']

/-- A coordinate interval can freeze exactly when none of the old grid
faces cuts its interior. For a full subdivision use old = children P b. -/
def Frozen (old : List (Cube n)) (i : Fin n) (I : Interval) : Prop :=
  ∀ C ∈ old, I.Settled (axis C i)

/-- Tile V lies in R. Each of its coordinate intervals either coincides
with the corresponding interval of R or is contained in a frozen interval. -/
def Compatible (old : List (Cube n)) (V : Cube n) (R : Rect n) : Prop :=
  ∀ i, (axis V i).Within (R i) ∧ (axis V i = R i ∨ Frozen old i (R i))

theorem compatible_self (old : List (Cube n)) (V : Cube n) : Compatible old V (axis V) :=
  fun _ => ⟨⟨le_rfl, le_rfl⟩, Or.inl rfl⟩

/-- Pass to the next uniform child in each active coordinate and retain
the current grouped interval in each frozen coordinate. -/
noncomputable def groupStep (old : List (Cube n)) (R : Rect n) (V : Cube n) : Rect n := by
  classical
  exact fun i => if Frozen old i (R i) then R i else axis V i

theorem groupStep_compatible {old : List (Cube n)} {V P : Cube n} {R : Rect n}
    (hP : Compatible old P R) (hsub : V.carrier ⊆ P.carrier) :
    Compatible old V (groupStep old R V) := by
  classical
  intro i
  by_cases h : Frozen old i (R i)
  · simp only [groupStep, h, ↓reduceIte]
    exact ⟨(axis_within hsub i).trans (hP i).1, Or.inr trivial⟩
  · simp only [groupStep, h, ↓reduceIte]
    exact ⟨⟨le_rfl, le_rfl⟩, Or.inl trivial⟩

theorem compatible_density_old {old : List (Cube n)} {V C : Cube n} {R : Rect n}
    (hV : Compatible old V R) (hC : C ∈ old) :
    density C.carrier V = Rect.density C.carrier R := by
  change Rect.density C.carrier (axis V) = _
  rw [density_cube_eq_product, density_cube_eq_product]
  apply prod_congr rfl
  intro i _
  obtain ⟨hsub, heq | hfrozen⟩ := hV i
  · rw [heq]
  · exact Interval.fraction_of_settled hsub (hfrozen C hC)

/-- Grouping preserves the density of any union of almost disjoint old cells. -/
theorem compatible_density_union {old cs : List (Cube n)} {V : Cube n} {R : Rect n}
    (hV : Compatible old V R) (hcs : ∀ C ∈ cs, C ∈ old)
    (hdis : cs.Pairwise (fun C D => AEDisjoint volume C.carrier D.carrier)) :
    density {x | ∃ C ∈ cs, x ∈ C.carrier} V = Rect.density {x | ∃ C ∈ cs, x ∈ C.carrier} R := by
  let D : Set (Fin n → ℝ) := {x | ∃ C ∈ cs, x ∈ C.carrier}
  have hmass (T : Set (Fin n → ℝ)) :
      volume.real (D ∩ T) = (cs.map fun C => volume.real (C.carrier ∩ T)).sum := by
    rw [inter_comm]
    simpa only [inter_comm T] using AlgorithmC.mass_union_of_pairwise T cs hdis
  change volume.real (D ∩ V.carrier) / volume.real V.carrier =
    volume.real (D ∩ R.carrier) / volume.real R.carrier
  rw [hmass, hmass]
  simp only [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro C hc
  simpa only [density, Rect.density, div_eq_mul_inv] using compatible_density_old hV (hcs C hc)


end CubeJohnNirenberg.Grouping
