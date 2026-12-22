module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Centered Uniform Cardinal B-Splines: Support, Regularity, Calculus, and Truncated Powers

Develops centered uniform cardinal B-splines `BSpline.cardinalBasis p` on $\mathbb{R}$ via
centered integer knots `BSpline.cardinalKnot p`, proving translation invariance, Cox--de Boor
recursion, support and positivity, partition of unity, reflection symmetry, continuity,
differentiability, box-kernel convolution recurrence, total unit mass, and Schoenberg's
truncated-power representation with exact half-integer values.

## Main declarations

* `BSpline.cardinalKnot`, `BSpline.cardinalBasis`,
  `BSpline.zBasis_cardinalKnot_eq_cardinalBasis_sub`
* `BSpline.cardinalBasis_zero_apply`, `BSpline.cardinalBasis_one_apply`,
  `BSpline.cardinalBasis_succ_apply`, `BSpline.mem_Ico_of_cardinalBasis_ne_zero`,
  `BSpline.cardinalBasis_pos_of_mem_Ioo`, `BSpline.activeCardinalIndices`,
  `BSpline.sum_cardinalBasis_active_eq_one`, `BSpline.tsum_cardinalBasis_eq_one`
* `BSpline.cardinalBasis_neg_of_one_le`, `BSpline.continuous_cardinalBasis_of_one_le`,
  `BSpline.hasDerivAt_cardinalBasis_succ`, `BSpline.cardinalBasis_succ_eq_integral`,
  `BSpline.integral_cardinalBasis_eq_one`, `BSpline.cardinalBasis_succ_eq_truncated_powers`

## References

* Dionisio F. Yáñez, *Numerical integration rules based on B-spline bases*, arXiv:2405.11469
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open MeasureTheory hiding integral_add integral_sub integral_const_mul integral_finsetSum
  integral_zero

namespace BSpline

/-! ### 1. Centered Uniform Knot Sequences and Cardinal B-Spline Basis -/

/-- Centered uniform knot sequence `k - (p - 1) / 2` of degree `p : ℕ`. -/
noncomputable def cardinalKnot (p : ℕ) (k : ℤ) : ℝ := (k : ℝ) - ((p : ℝ) - 1) / 2

theorem cardinalKnot_def (p : ℕ) : cardinalKnot p = fun k : ℤ ↦ (k : ℝ) - ((p : ℝ) - 1) / 2 := rfl

@[simp, grind =] theorem cardinalKnot_apply (p : ℕ) (k : ℤ) :
    cardinalKnot p k = (k : ℝ) - ((p : ℝ) - 1) / 2 := rfl

theorem cardinalKnot_add_int (p : ℕ) (k n : ℤ) :
    cardinalKnot p (k + n) = cardinalKnot p k + (n : ℝ) := by
  simp only [cardinalKnot_apply, Int.cast_add]; ring

theorem cardinalKnot_succ (p : ℕ) (k : ℤ) :
    cardinalKnot (p + 1) k = cardinalKnot p k - 1 / 2 := by
  simp only [cardinalKnot_apply, Nat.cast_add, Nat.cast_one]; ring

theorem cardinalKnot_mono (p : ℕ) : Monotone (cardinalKnot p) := fun _ _ hij ↦ by
  simp only [cardinalKnot_apply]; linarith [Int.cast_le (R := ℝ).mpr hij]

theorem cardinalKnot_strictMono (p : ℕ) : StrictMono (cardinalKnot p) := fun _ _ hij ↦ by
  simp only [cardinalKnot_apply]; linarith [Int.cast_lt (R := ℝ).mpr hij]

theorem isKnotVector_cardinalKnot (p : ℕ) : IsKnotVector (cardinalKnot p) := by
  refine ⟨cardinalKnot_mono p, Filter.tendsto_atBot_atBot.mpr fun r ↦ ?_,
    Filter.tendsto_atTop_atTop.mpr fun r ↦ ?_⟩
  · exact ⟨⌊r + ((p : ℝ) - 1) / 2⌋, fun i hi ↦ by
      simp only [cardinalKnot_apply]
      linarith [(Int.cast_le (R := ℝ).mpr hi).trans (Int.floor_le _)]⟩
  · exact ⟨⌈r + ((p : ℝ) - 1) / 2⌉, fun i hi ↦ by
      simp only [cardinalKnot_apply]
      linarith [(Int.le_ceil _).trans (Int.cast_le (R := ℝ).mpr hi)]⟩

/-- Centered cardinal B-spline `M_{p+1}(x)` of degree `p : ℕ` (order `p + 1`). -/
noncomputable def cardinalBasis (p : ℕ) (x : ℝ) : ℝ := zBasis (cardinalKnot p) p 0 x

theorem cardinalBasis_def (p : ℕ) : cardinalBasis p = fun x ↦ zBasis (cardinalKnot p) p 0 x := rfl

@[grind =] theorem cardinalBasis_apply (p : ℕ) (x : ℝ) :
    cardinalBasis p x = zBasis (cardinalKnot p) p 0 x := rfl

private lemma zBasis_shift_knot (t : ℤ → ℝ) (n : ℤ) (c : ℝ) (q : ℕ) (i : ℤ) (x : ℝ) :
    zBasis (fun k ↦ t (k + n) - c) q i (x - c) = zBasis t q (i + n) x := by
  induction q generalizing i with
  | zero =>
    rw [zBasis_zero, zBasis_zero, show i - 1 + n = i + n - 1 by omega]
    congr 1; simp only [eq_iff_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  | succ q ih =>
    rw [zBasis_succ, zBasis_succ, ih i, ih (i + 1), show i - 1 + n = i + n - 1 by omega,
      show i + (q : ℤ) + n = (i + n) + (q : ℤ) by omega,
      show i + (q : ℤ) + 1 + n = (i + n) + (q : ℤ) + 1 by omega,
      show i + 1 + n = (i + n) + 1 by omega]; congr 2 <;> ring_nf

/-- Exact translation invariance `zBasis (cardinalKnot p) p n x = cardinalBasis p (x - n)`. -/
theorem zBasis_cardinalKnot_eq_cardinalBasis_sub (p : ℕ) (n : ℤ) (x : ℝ) :
    zBasis (cardinalKnot p) p n x = cardinalBasis p (x - (n : ℝ)) := by
  have h := zBasis_shift_knot (cardinalKnot p) n (n : ℝ) p 0 x
  rw [zero_add] at h; rw [cardinalBasis_apply, ← h]
  exact zBasis_congr_knots p 0 (x - (n : ℝ)) fun k _ ↦ by rw [cardinalKnot_add_int]; ring

private lemma zBasis_cardinalKnot_succ_left (p : ℕ) (x : ℝ) :
    zBasis (cardinalKnot (p + 1)) p 0 x = cardinalBasis p (x + 1 / 2) := by
  have h := zBasis_shift_knot (cardinalKnot p) 0 (1 / 2) p 0 (x + 1 / 2)
  rw [add_zero, show x + 1 / 2 - 1 / 2 = x by ring] at h; rw [cardinalBasis_apply, ← h]
  exact zBasis_congr_knots p 0 x fun k _ ↦ by rw [add_zero, cardinalKnot_succ]

private lemma zBasis_cardinalKnot_succ_right (p : ℕ) (x : ℝ) :
    zBasis (cardinalKnot (p + 1)) p 1 x = cardinalBasis p (x - 1 / 2) := by
  have h := zBasis_shift_knot (cardinalKnot p) (-1) (-(1 / 2)) p 1 (x - 1 / 2)
  rw [add_neg_cancel, show x - 1 / 2 - -(1 / 2) = x by ring] at h; rw [cardinalBasis_apply, ← h]
  exact zBasis_congr_knots p 1 x fun k _ ↦ by rw [cardinalKnot_add_int, cardinalKnot_succ]; ring

theorem cardinalBasis_zero_apply (x : ℝ) :
    cardinalBasis 0 x = if -1 / 2 ≤ x ∧ x < 1 / 2 then 1 else 0 := by
  rw [cardinalBasis_apply, zBasis_zero]
  simp only [cardinalKnot_apply, Int.cast_zero, Nat.cast_zero]; norm_num

/-- Cox–de Boor recursion for centered cardinal B-splines at degree `p + 1`. -/
theorem cardinalBasis_succ_apply (p : ℕ) (x : ℝ) :
    cardinalBasis (p + 1) x =
      ((x + ((p : ℝ) + 2) / 2) / ((p : ℝ) + 1)) * cardinalBasis p (x + 1 / 2) +
        ((((p : ℝ) + 2) / 2 - x) / ((p : ℝ) + 1)) * cardinalBasis p (x - 1 / 2) := by
  rw [cardinalBasis_apply, zBasis_succ, zBasis_cardinalKnot_succ_left,
    show (0 : ℤ) + 1 = 1 from rfl, zBasis_cardinalKnot_succ_right]
  simp only [cardinalKnot_apply, zero_sub, zero_add, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_natCast, Int.cast_add, Nat.cast_add, Nat.cast_one]; ring_nf

theorem cardinalBasis_one_apply (x : ℝ) : cardinalBasis 1 x = max 0 (1 - |x|) := by
  rw [cardinalBasis_succ_apply, cardinalBasis_zero_apply, cardinalBasis_zero_apply]
  simp only [Nat.cast_zero, zero_add, div_one]
  rcases lt_or_ge x (-1) with h1 | h1
  · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith),
      abs_of_neg (by linarith), mul_zero, mul_zero, add_zero, max_eq_left (by linarith)]
  · rcases lt_or_ge x 0 with h2 | h2
    · rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_right (fun h ↦ by linarith),
        abs_of_neg h2, mul_one, mul_zero, add_zero, max_eq_right (by linarith)]; ring
    · rcases lt_or_ge x 1 with h3 | h3
      · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_left ⟨by linarith, by linarith⟩,
          abs_of_nonneg h2, mul_zero, zero_add, mul_one, max_eq_right (by linarith)]; ring
      · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith),
          abs_of_nonneg (by linarith), mul_zero, mul_zero, add_zero, max_eq_left (by linarith)]

theorem mem_Ico_of_cardinalBasis_ne_zero {p : ℕ} {x : ℝ} (hx : cardinalBasis p x ≠ 0) :
    x ∈ Set.Ico (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2) := by
  have h := mem_Ico_of_zBasis_ne_zero (cardinalKnot_mono p)
    (by simpa [cardinalBasis_apply] using hx)
  simp only [cardinalKnot_apply, zero_sub, zero_add, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem cardinalBasis_eq_zero_of_lt_left (p : ℕ) {x : ℝ} (hx : x < -(((p : ℝ) + 1) / 2)) :
    cardinalBasis p x = 0 := by
  by_contra hne; exact not_le_of_gt hx (mem_Ico_of_cardinalBasis_ne_zero hne).1

theorem cardinalBasis_eq_zero_of_right_le (p : ℕ) {x : ℝ} (hx : ((p : ℝ) + 1) / 2 ≤ x) :
    cardinalBasis p x = 0 := by
  by_contra hne; exact not_lt_of_ge hx (mem_Ico_of_cardinalBasis_ne_zero hne).2

theorem cardinalBasis_eq_zero_of_not_mem_Ico (p : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ico (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2)) :
    cardinalBasis p x = 0 := by by_contra hne; exact hx (mem_Ico_of_cardinalBasis_ne_zero hne)

theorem support_cardinalBasis_subset_Ico (p : ℕ) :
    Function.support (cardinalBasis p) ⊆ Set.Ico (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2) :=
  fun _ hx ↦ mem_Ico_of_cardinalBasis_ne_zero hx

theorem support_cardinalBasis_subset_Icc (p : ℕ) :
    Function.support (cardinalBasis p) ⊆ Set.Icc (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2) :=
  (support_cardinalBasis_subset_Ico p).trans Set.Ico_subset_Icc_self

theorem cardinalBasis_nonneg (p : ℕ) (x : ℝ) : 0 ≤ cardinalBasis p x :=
  zBasis_nonneg (cardinalKnot_mono p) p 0 x

theorem cardinalBasis_le_one (p : ℕ) (x : ℝ) : cardinalBasis p x ≤ 1 :=
  zBasis_le_one (cardinalKnot_mono p) p 0 x

/-- Strict positivity of `BSpline.cardinalBasis p` on its open support `(-(p+1)/2, (p+1)/2)`. -/
theorem cardinalBasis_pos_of_mem_Ioo (p : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-(((p : ℝ) + 1) / 2)) (((p : ℝ) + 1) / 2)) : 0 < cardinalBasis p x := by
  induction p generalizing x with
  | zero =>
    push_cast at hx
    rw [cardinalBasis_zero_apply, ite_eq_left ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    exact zero_lt_one
  | succ p ih =>
    cases p with
    | zero =>
      push_cast at hx; rw [cardinalBasis_one_apply, lt_max_iff]
      exact Or.inr (sub_pos.mpr (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    | succ q =>
      push_cast at hx; rw [cardinalBasis_succ_apply]
      have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hx1 : 0 < (x + (((q + 1 : ℕ) : ℝ) + 2) / 2) / (((q + 1 : ℕ) : ℝ) + 1) :=
        div_pos (by push_cast; linarith [hx.1]) (by positivity)
      have hx2 : 0 < ((((q + 1 : ℕ) : ℝ) + 2) / 2 - x) / (((q + 1 : ℕ) : ℝ) + 1) :=
        div_pos (by push_cast; linarith [hx.2]) (by positivity)
      rcases lt_or_ge x (((q + 1 : ℕ) : ℝ) / 2) with hlt | hge
      · have hm : x + 1 / 2 ∈ Set.Ioo (-((((q + 1 : ℕ) : ℝ) + 1) / 2))
            ((((q + 1 : ℕ) : ℝ) + 1) / 2) := by
          push_cast at hlt ⊢; exact ⟨by linarith [hx.1], by linarith⟩
        linarith [mul_pos hx1 (ih hm), mul_nonneg hx2.le (cardinalBasis_nonneg (q + 1) (x - 1 / 2))]
      · have hm : x - 1 / 2 ∈ Set.Ioo (-((((q + 1 : ℕ) : ℝ) + 1) / 2))
            ((((q + 1 : ℕ) : ℝ) + 1) / 2) := by
          push_cast at hge ⊢; exact ⟨by linarith, by linarith [hx.2]⟩
        linarith [mul_pos hx2 (ih hm), mul_nonneg hx1.le (cardinalBasis_nonneg (q + 1) (x + 1 / 2))]

/-- Finite set of active integer shift indices at `x : ℝ` for degree `p : ℕ`. -/
noncomputable def activeCardinalIndices (p : ℕ) (x : ℝ) : Finset ℤ :=
  Finset.Icc (⌊x + ((p : ℝ) + 1) / 2⌋ - (p : ℤ)) ⌊x + ((p : ℝ) + 1) / 2⌋

theorem activeCardinalIndices_def (p : ℕ) (x : ℝ) : activeCardinalIndices p x =
    Finset.Icc (⌊x + ((p : ℝ) + 1) / 2⌋ - (p : ℤ)) ⌊x + ((p : ℝ) + 1) / 2⌋ := rfl

theorem mem_Ico_cardinalKnot_floor (p : ℕ) (x : ℝ) :
    x ∈ Set.Ico (cardinalKnot p (⌊x + ((p : ℝ) + 1) / 2⌋ - 1))
      (cardinalKnot p ⌊x + ((p : ℝ) + 1) / 2⌋) := by
  simp only [Set.mem_Ico, cardinalKnot_apply, Int.cast_sub, Int.cast_one]
  exact ⟨by linarith [Int.floor_le (x + ((p : ℝ) + 1) / 2)],
    by linarith [Int.lt_floor_add_one (x + ((p : ℝ) + 1) / 2)]⟩

theorem mem_activeCardinalIndices_of_ne_zero {p : ℕ} {x : ℝ} {n : ℤ}
    (hn : cardinalBasis p (x - (n : ℝ)) ≠ 0) : n ∈ activeCardinalIndices p x := by
  rw [← zBasis_cardinalKnot_eq_cardinalBasis_sub] at hn
  exact mem_Icc_of_zBasis_ne_zero_of_mem_Ico (cardinalKnot_mono p)
    (mem_Ico_cardinalKnot_floor p x) hn

/-- **Partition of unity** over `BSpline.activeCardinalIndices p x`. -/
theorem sum_cardinalBasis_active_eq_one (p : ℕ) (x : ℝ) :
    ∑ n ∈ activeCardinalIndices p x, cardinalBasis p (x - (n : ℝ)) = 1 := by
  rw [activeCardinalIndices_def]; simp_rw [← zBasis_cardinalKnot_eq_cardinalBasis_sub]
  exact sum_zBasis_eq_one_of_mem_Ico (cardinalKnot_mono p) p _ (mem_Ico_cardinalKnot_floor p x)

theorem sum_cardinalBasis_eq_one_of_subset (p : ℕ) (x : ℝ) {s : Finset ℤ}
    (hs : activeCardinalIndices p x ⊆ s) : ∑ n ∈ s, cardinalBasis p (x - (n : ℝ)) = 1 := by
  rw [← sum_cardinalBasis_active_eq_one p x]; symm
  refine Finset.sum_subset hs fun n _ hnot ↦ ?_
  by_contra hne; exact hnot (mem_activeCardinalIndices_of_ne_zero hne)

theorem hasSum_cardinalBasis (p : ℕ) (x : ℝ) :
    HasSum (fun n : ℤ ↦ cardinalBasis p (x - (n : ℝ))) 1 :=
  (sum_cardinalBasis_active_eq_one p x) ▸ hasSum_sum_of_ne_finset_zero fun n hn ↦ by
    by_contra hne; exact hn (mem_activeCardinalIndices_of_ne_zero hne)

theorem tsum_cardinalBasis_eq_one (p : ℕ) (x : ℝ) :
    ∑' n : ℤ, cardinalBasis p (x - (n : ℝ)) = 1 := (hasSum_cardinalBasis p x).tsum_eq

/-! ### 2. Symmetry, Continuity, Derivatives, Convolution, and Truncated-Power Values -/

theorem cardinalBasis_zero_neg_of_ne {x : ℝ} (hm : x ≠ -1 / 2) (hp : x ≠ 1 / 2) :
    cardinalBasis 0 (-x) = cardinalBasis 0 x := by
  rw [cardinalBasis_zero_apply, cardinalBasis_zero_apply]; split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨by linarith [h1.2], lt_of_le_of_ne (by linarith [h1.1]) hp⟩ h2
  · exact absurd ⟨by linarith [h3.2], lt_of_le_of_ne (by linarith [h3.1])
      fun _ ↦ hm (by linarith)⟩ h1
  · rfl

theorem exists_cardinalBasis_zero_neg_ne : ∃ x : ℝ, cardinalBasis 0 (-x) ≠ cardinalBasis 0 x :=
  ⟨1 / 2, by rw [cardinalBasis_zero_apply, cardinalBasis_zero_apply]; norm_num⟩

/-- **Global reflection symmetry** for centered cardinal B-splines of degree `p ≥ 1`. -/
theorem cardinalBasis_neg_of_one_le {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    cardinalBasis p (-x) = cardinalBasis p x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0); clear hp
  induction q generalizing x with
  | zero => simp only [cardinalBasis_one_apply, abs_neg]
  | succ q ih =>
    conv_lhs => rw [cardinalBasis_succ_apply]
    conv_rhs => rw [cardinalBasis_succ_apply]
    rw [show -x + 1 / 2 = -(x - 1 / 2) by ring, show -x - 1 / 2 = -(x + 1 / 2) by ring,
      ih (x - 1 / 2), ih (x + 1 / 2)]; ring

theorem cardinalBasis_succ_neg (p : ℕ) (x : ℝ) :
    cardinalBasis (p + 1) (-x) = cardinalBasis (p + 1) x :=
  cardinalBasis_neg_of_one_le (Nat.succ_pos p) x

theorem cardinalBasis_eq_zero_endpoints {p : ℕ} (hp : 1 ≤ p) :
    cardinalBasis p (((p : ℝ) + 1) / 2) = 0 ∧ cardinalBasis p (-(((p : ℝ) + 1) / 2)) = 0 :=
  have hr := cardinalBasis_eq_zero_of_right_le p le_rfl
  ⟨hr, by rw [cardinalBasis_neg_of_one_le hp, hr]⟩

/-- Global continuity of `BSpline.cardinalBasis p` for every `1 ≤ p`. -/
theorem continuous_cardinalBasis_of_one_le {p : ℕ} (hp : 1 ≤ p) : Continuous (cardinalBasis p) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0); clear hp
  induction q with
  | zero =>
    rw [show cardinalBasis 1 = fun x ↦ max 0 (1 - |x|) from funext cardinalBasis_one_apply]
    exact continuous_const.max (continuous_const.sub continuous_abs)
  | succ q ih =>
    rw [show cardinalBasis (q + 1 + 1) = fun x ↦
        ((x + ((q + 1 : ℕ) + 2 : ℝ) / 2) / (((q + 1 : ℕ) : ℝ) + 1)) *
          cardinalBasis (q + 1) (x + 1 / 2) +
        ((((q + 1 : ℕ) + 2 : ℝ) / 2 - x) / (((q + 1 : ℕ) : ℝ) + 1)) *
          cardinalBasis (q + 1) (x - 1 / 2) from funext (cardinalBasis_succ_apply (q + 1))]
    exact (((continuous_id.add continuous_const).div_const _).mul
        (ih.comp (continuous_id.add continuous_const))).add
      (((continuous_const.sub continuous_id).div_const _).mul
        (ih.comp (continuous_id.sub continuous_const)))

theorem continuous_cardinalBasis_succ (p : ℕ) : Continuous (cardinalBasis (p + 1)) :=
  continuous_cardinalBasis_of_one_le (Nat.succ_pos p)

theorem measurable_cardinalBasis (p : ℕ) : Measurable (cardinalBasis p) := by
  cases p with
  | zero =>
    rw [show cardinalBasis 0 = fun x ↦ if x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) then 1 else 0 from
      funext cardinalBasis_zero_apply]
    exact measurable_const.ite measurableSet_Ico measurable_const
  | succ p => exact (continuous_cardinalBasis_succ p).measurable

theorem intervalIntegrable_cardinalBasis (p : ℕ) (a b : ℝ) :
    IntervalIntegrable (cardinalBasis p) volume a b :=
  (IntegrableOn.of_bound measure_Icc_lt_top
    ((measurable_cardinalBasis p).aestronglyMeasurable (μ := volume)).restrict 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cardinalBasis_nonneg p x)]
      exact cardinalBasis_le_one p x)).intervalIntegrable

private lemma zBasisDeriv_cardinalKnot_zero (p : ℕ) (x : ℝ) :
    zBasisDeriv (cardinalKnot (p + 1)) p 0 x =
      cardinalBasis p (x + 1 / 2) - cardinalBasis p (x - 1 / 2) := by
  rw [zBasisDeriv_apply, zBasis_cardinalKnot_succ_left, show (0 : ℤ) + 1 = 1 from rfl,
    zBasis_cardinalKnot_succ_right,
    show cardinalKnot (p + 1) (0 + (p : ℤ)) - cardinalKnot (p + 1) (0 - 1) = (p : ℝ) + 1 by
      simp only [cardinalKnot_apply]; push_cast; ring,
    show cardinalKnot (p + 1) (0 + (p : ℤ) + 1) - cardinalKnot (p + 1) 0 = (p : ℝ) + 1 by
      simp only [cardinalKnot_apply]; push_cast; ring,
    div_self (by positivity), one_mul, one_mul]

theorem hasDerivWithinAt_Ici_cardinalBasis_succ (p : ℕ) (x : ℝ) :
    HasDerivWithinAt (cardinalBasis (p + 1))
      (cardinalBasis p (x + 1 / 2) - cardinalBasis p (x - 1 / 2)) (Set.Ici x) x := by
  rw [cardinalBasis_def, ← zBasisDeriv_cardinalKnot_zero p x]
  exact hasDerivWithinAt_Ici_zBasis_succ (cardinalKnot_mono (p + 1)) p 0 x

/-- **Global differentiability** of `BSpline.cardinalBasis (p + 1)` for `1 ≤ p`. -/
theorem hasDerivAt_cardinalBasis_succ {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    HasDerivAt (cardinalBasis (p + 1))
      (cardinalBasis p (x + 1 / 2) - cardinalBasis p (x - 1 / 2)) x := by
  have hneg := (hasDerivWithinAt_Ici_cardinalBasis_succ p (-x)).comp x
    (hasDerivAt_neg x).hasDerivWithinAt
    (fun y hy ↦ Set.mem_Ici.mpr (neg_le_neg (Set.mem_Iic.mp hy)))
  change HasDerivWithinAt (fun y ↦ cardinalBasis (p + 1) (-y)) _ (Set.Iic x) x at hneg
  rw [show (fun y ↦ cardinalBasis (p + 1) (-y)) = cardinalBasis (p + 1) from
      funext (cardinalBasis_succ_neg p),
    show (cardinalBasis p (-x + 1 / 2) - cardinalBasis p (-x - 1 / 2)) * (-1) =
        cardinalBasis p (x + 1 / 2) - cardinalBasis p (x - 1 / 2) by
      rw [show -x + 1 / 2 = -(x - 1 / 2) by ring, show -x - 1 / 2 = -(x + 1 / 2) by ring,
        cardinalBasis_neg_of_one_le hp, cardinalBasis_neg_of_one_le hp]; ring] at hneg
  exact hasDerivWithinAt_univ.mp
    (Set.Iic_union_Ici (a := x) ▸ hneg.union (hasDerivWithinAt_Ici_cardinalBasis_succ p x))

theorem deriv_cardinalBasis_succ {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    deriv (cardinalBasis (p + 1)) x = cardinalBasis p (x + 1 / 2) - cardinalBasis p (x - 1 / 2) :=
  (hasDerivAt_cardinalBasis_succ hp x).deriv

theorem hasDerivAt_cardinalBasis_one_of_ne {x : ℝ} (hm : x ≠ -1) (hz : x ≠ 0) (hp : x ≠ 1) :
    HasDerivAt (cardinalBasis 1)
      (cardinalBasis 0 (x + 1 / 2) - cardinalBasis 0 (x - 1 / 2)) x := by
  rw [show cardinalBasis 1 = fun y ↦ max 0 (1 - |y|) from funext cardinalBasis_one_apply,
    cardinalBasis_zero_apply, cardinalBasis_zero_apply]
  rcases lt_or_gt_of_ne hm with h1 | h1
  · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h1] with y hy
      rw [abs_of_neg (by linarith [show y < -1 from hy]),
        max_eq_left (by linarith [show y < -1 from hy])]
    · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith), sub_self]
  · rcases lt_or_gt_of_ne hz with h2 | h2
    · refine (((hasDerivAt_id x).const_add 1).congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds h1 h2] with y hy
        change max 0 (1 - |y|) = 1 + id y
        rw [abs_of_neg hy.2, max_eq_right (by linarith [hy.1])]; dsimp; ring
      · rw [ite_eq_left ⟨by linarith, by linarith⟩, ite_eq_right (fun h ↦ by linarith), sub_zero]
    · rcases lt_or_gt_of_ne hp with h3 | h3
      · refine (((hasDerivAt_id x).const_sub 1).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioo_mem_nhds h2 h3] with y hy
          change max 0 (1 - |y|) = 1 - id y
          rw [abs_of_nonneg hy.1.le, max_eq_right (by linarith [hy.2])]; rfl
        · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_left ⟨by linarith, by linarith⟩, zero_sub]
      · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioi_mem_nhds h3] with y hy
          rw [abs_of_nonneg (by linarith [show 1 < y from hy]),
            max_eq_left (by linarith [show 1 < y from hy])]
        · rw [ite_eq_right (fun h ↦ by linarith), ite_eq_right (fun h ↦ by linarith), sub_self]

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp only [intervalIntegral.integral_of_le hab,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma cardinalBasis_one_eq_integral (x : ℝ) :
    cardinalBasis 1 x = ∫ t in (-1 / 2 : ℝ)..(1 / 2), cardinalBasis 0 (x - t) := by
  rw [cardinalBasis_one_apply]
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t ↦ cardinalBasis 0 (x - t)) volume u v :=
    fun u v ↦ by
      simpa using ((intervalIntegrable_cardinalBasis 0 (x - v) (x - u)).comp_sub_left x).symm
  rcases le_or_gt x (-1) with h1 | h1
  · rw [max_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith),
      intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.1, ht.2, hc.2])],
      intervalIntegral.integral_zero]
  · rcases le_or_gt x 0 with h2 | h2
    · rw [max_eq_right (by rw [abs_of_nonpos h2]; linarith), abs_of_nonpos h2,
        ← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) (x + 1 / 2))
          (hint (x + 1 / 2) (1 / 2)),
        show ∫ t in (-1 / 2 : ℝ)..(x + 1 / 2), cardinalBasis 0 (x - t) = x + 1 by
          rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
            rw [cardinalBasis_zero_apply, ite_eq_left ⟨by linarith [ht.2], by linarith [ht.1]⟩],
            intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring,
        show ∫ t in (x + 1 / 2)..(1 / 2 : ℝ), cardinalBasis 0 (x - t) = 0 by
          rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
            rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.1, hc.1])],
            intervalIntegral.integral_zero], add_zero]; ring
    · rcases le_or_gt x 1 with h3 | h3
      · rw [max_eq_right (by rw [abs_of_pos h2]; linarith), abs_of_pos h2,
          ← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) (x - 1 / 2))
            (hint (x - 1 / 2) (1 / 2)),
          show ∫ t in (-1 / 2 : ℝ)..(x - 1 / 2), cardinalBasis 0 (x - t) = 0 by
            rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
              rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.2, hc.2])],
              intervalIntegral.integral_zero],
          show ∫ t in (x - 1 / 2)..(1 / 2 : ℝ), cardinalBasis 0 (x - t) = 1 - x by
            rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
              rw [cardinalBasis_zero_apply, ite_eq_left ⟨by linarith [ht.2], by linarith [ht.1]⟩],
              intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring, zero_add]
      · rw [max_eq_left (by rw [abs_of_pos (by linarith)]; linarith),
          intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
            rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.1, ht.2, hc.1])],
          intervalIntegral.integral_zero]

/-- **Convolution recurrence**: `BSpline.cardinalBasis (p + 1)` equals the unit box-kernel
convolution of `BSpline.cardinalBasis p`. -/
theorem cardinalBasis_succ_eq_integral (p : ℕ) (x : ℝ) :
    cardinalBasis (p + 1) x = ∫ t in (-1 / 2 : ℝ)..(1 / 2), cardinalBasis p (x - t) := by
  cases p with
  | zero => exact cardinalBasis_one_eq_integral x
  | succ p =>
    let F : ℝ → ℝ := fun y ↦ ∫ t in (-1 / 2 : ℝ)..(1 / 2), cardinalBasis (p + 1) (y - t)
    have hc : Continuous (cardinalBasis (p + 1)) := continuous_cardinalBasis_succ p
    have hF_eq : ∀ y : ℝ, F y = (∫ s in (0 : ℝ)..(y + 1 / 2), cardinalBasis (p + 1) s) -
        ∫ s in (0 : ℝ)..(y - 1 / 2), cardinalBasis (p + 1) s := fun y ↦ by
      dsimp only [F]; rw [intervalIntegral.integral_comp_sub_left (cardinalBasis (p + 1)) y,
        show y - (1 / 2 : ℝ) = y - 1 / 2 from rfl, show y - (-1 / 2 : ℝ) = y + 1 / 2 by ring]
      exact (intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable 0 (y + 1 / 2)) (hc.intervalIntegrable 0 (y - 1 / 2))).symm
    have hderivF : ∀ y : ℝ, HasDerivAt F
        (cardinalBasis (p + 1) (y + 1 / 2) - cardinalBasis (p + 1) (y - 1 / 2)) y := fun y ↦ by
      have hG := fun u : ℝ ↦ (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
      simpa using (((hG (y + 1 / 2)).comp y ((hasDerivAt_id y).add_const (1 / 2))).sub
        ((hG (y - 1 / 2)).comp y ((hasDerivAt_id y).sub_const (1 / 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hF_eq)
    let H : ℝ → ℝ := fun y ↦ cardinalBasis (p + 2) y - F y
    have hderivH : ∀ y : ℝ, HasDerivAt H 0 y := fun y ↦ by
      have hd := (hasDerivAt_cardinalBasis_succ (Nat.succ_pos p) y).sub (hderivF y)
      rw [sub_self] at hd; exact hd
    have hlt : ∀ {a b : ℝ}, a < b → H a = H b := fun {a b} hab ↦ by
      obtain ⟨_, _, hc0⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hab
        (fun z _ ↦ (hderivH z).continuousAt.continuousWithinAt) (fun z _ ↦ hderivH z)
      exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hc0.symm).resolve_right
        (sub_ne_zero.mpr hab.ne'))).symm
    have hconst : ∀ a b : ℝ, H a = H b := fun a b ↦ by
      rcases lt_trichotomy a b with hab | rfl | hab
      · exact hlt hab
      · rfl
      · exact (hlt hab).symm
    let x₀ : ℝ := -((p : ℝ) + 4)
    have hH0 : H x₀ = 0 := by
      dsimp only [H, F]
      rw [cardinalBasis_eq_zero_of_lt_left (p + 2) (by dsimp [x₀]; push_cast; linarith),
        intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
          cardinalBasis_eq_zero_of_lt_left (p + 1)
            (by dsimp [x₀]; push_cast; linarith [ht.1, ht.2]),
        intervalIntegral.integral_zero, sub_zero]
    have hHx := hconst x x₀; rw [hH0] at hHx
    change cardinalBasis (p + 2) x = F x; exact sub_eq_zero.mp hHx

/-- Total unit mass `∫ x in a..b, cardinalBasis p x = 1` when `[-(p+1)/2, (p+1)/2] ⊆ [a, b]`. -/
theorem integral_cardinalBasis_eq_one_of_le (p : ℕ) {a b : ℝ}
    (ha : a ≤ -(((p : ℝ) + 1) / 2)) (hb : ((p : ℝ) + 1) / 2 ≤ b) :
    ∫ x in a..b, cardinalBasis p x = 1 := by
  induction p generalizing a b with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at ha hb
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_cardinalBasis 0 a (-1 / 2)).trans
          (intervalIntegrable_cardinalBasis 0 (-1 / 2) (1 / 2)))
        (intervalIntegrable_cardinalBasis 0 (1 / 2) b),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinalBasis 0 a (-1 / 2))
        (intervalIntegrable_cardinalBasis 0 (-1 / 2) (1 / 2)),
      show ∫ t in a..(-1 / 2 : ℝ), cardinalBasis 0 t = 0 by
        rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.2, hc.1])],
          intervalIntegral.integral_zero],
      show ∫ t in (-1 / 2 : ℝ)..(1 / 2), cardinalBasis 0 t = 1 by
        rw [intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
          rw [cardinalBasis_zero_apply, ite_eq_left ⟨ht.1.le, ht.2⟩],
          intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num,
      show ∫ t in (1 / 2 : ℝ)..b, cardinalBasis 0 t = 0 by
        rw [intervalIntegral_congr_Ioo (by linarith) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [cardinalBasis_zero_apply, ite_eq_right (fun hc ↦ by linarith [ht.1, hc.2])],
          intervalIntegral.integral_zero], zero_add, add_zero]
  | succ p ih =>
    push_cast at ha hb; have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hint_prod : MeasureTheory.IntegrableOn
        (Function.uncurry fun x t : ℝ ↦ cardinalBasis p (x - t))
        (Set.uIoc a b ×ˢ Set.uIoc (-1 / 2 : ℝ) (1 / 2)) := by
      rw [Set.uIoc_of_le (ha.trans (by linarith)), Set.uIoc_of_le (by norm_num)]
      refine MeasureTheory.IntegrableOn.of_bound (by
          rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top)
        ((measurable_cardinalBasis p |>.comp
          (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
        1 (Filter.Eventually.of_forall fun z ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_of_nonneg (cardinalBasis_nonneg p _)]
          exact cardinalBasis_le_one p _)
    rw [intervalIntegral.integral_congr fun x _ ↦ cardinalBasis_succ_eq_integral p x,
      MeasureTheory.intervalIntegral_intervalIntegral_swap hint_prod,
      intervalIntegral.integral_congr (fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht; dsimp only
        rw [intervalIntegral.integral_comp_sub_right (cardinalBasis p) t]
        exact ih (by linarith [ht.2]) (by linarith [ht.1]) :
        Set.EqOn (fun t ↦ ∫ x in a..b, cardinalBasis p (x - t)) (fun _ ↦ 1)
          (Set.uIcc (-1 / 2 : ℝ) (1 / 2))),
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num

theorem integral_cardinalBasis_eq_one (p : ℕ) :
    ∫ x in (-(((p : ℝ) + 1) / 2))..(((p : ℝ) + 1) / 2), cardinalBasis p x = 1 :=
  integral_cardinalBasis_eq_one_of_le p le_rfl le_rfl

private lemma integral_max_zero_sub_pow_succ (n : ℕ) (c : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), (max 0 (c - t)) ^ (n + 1) =
      ((n : ℝ) + 2)⁻¹ * ((max 0 (c + 1 / 2)) ^ (n + 2) - (max 0 (c - 1 / 2)) ^ (n + 2)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun t ↦ (max 0 (c - t)) ^ (n + 1)) volume u v :=
    fun u v ↦ (by fun_prop : Continuous fun t ↦ (max 0 (c - t)) ^ (n + 1)).intervalIntegrable u v
  rcases le_or_gt c (-1 / 2) with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_left (by linarith),
      intervalIntegral_congr_Ioo (by norm_num) (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
        rw [max_eq_left (by linarith [ht.1]), zero_pow (Nat.succ_ne_zero n)],
      intervalIntegral.integral_zero]; ring
  · rcases lt_or_ge c (1 / 2) with h2 | h2
    · rw [max_eq_right (by linarith), max_eq_left (by linarith),
        ← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) c) (hint c (1 / 2)),
        show ∫ t in (-1 / 2 : ℝ)..c, (max 0 (c - t)) ^ (n + 1) =
            (c + 1 / 2) ^ (n + 2) / ((n : ℝ) + 2) by
          rw [intervalIntegral_congr_Ioo h1.le (g := fun t ↦ (c - t) ^ (n + 1)) fun t ht ↦ by
              rw [max_eq_right (by linarith [ht.2])],
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (n + 1)) c, sub_self,
            show c - (-1 / 2 : ℝ) = c + 1 / 2 by ring, integral_pow,
            zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring,
        show ∫ t in c..(1 / 2 : ℝ), (max 0 (c - t)) ^ (n + 1) = 0 by
          rw [intervalIntegral_congr_Ioo h2.le (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
            rw [max_eq_left (by linarith [ht.1]), zero_pow (Nat.succ_ne_zero n)],
            intervalIntegral.integral_zero],
        zero_pow (Nat.succ_ne_zero _), sub_zero, add_zero]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith),
        intervalIntegral_congr_Ioo (by norm_num) (g := fun t ↦ (c - t) ^ (n + 1)) fun t ht ↦ by
          rw [max_eq_right (by linarith [ht.2])],
        intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (n + 1)) c,
        show c - (1 / 2 : ℝ) = c - 1 / 2 from rfl, show c - (-1 / 2 : ℝ) = c + 1 / 2 by ring,
        integral_pow]; push_cast; ring

/-- **Schoenberg truncated-power representation** of `BSpline.cardinalBasis (p + 1)`. -/
theorem cardinalBasis_succ_eq_truncated_powers (p : ℕ) (x : ℝ) :
    cardinalBasis (p + 1) x = ((p + 1 : ℕ).factorial : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (p + 3), (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) *
        (max 0 (x + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1) := by
  induction p generalizing x with
  | zero =>
    rw [cardinalBasis_one_apply, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rcases le_or_gt x (-1) with h1 | h1
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rcases le_or_gt x 0 with h2 | h2
      · rw [abs_of_nonpos h2, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_left h2, max_eq_left (by linarith)]; ring
      · rcases le_or_gt x 1 with h3 | h3
        · rw [abs_of_pos h2, max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right h2.le, max_eq_left (by linarith)]; ring
        · rw [abs_of_pos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  | succ p ih =>
    rw [cardinalBasis_succ_eq_integral]; simp_rw [ih, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (by fun_prop : Continuous fun t ↦
      (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) *
        (max 0 ((x - t) + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1)).intervalIntegrable _ _]
    let A : ℕ → ℝ := fun j ↦ (max 0 (x + ((p + 1 : ℕ) + 2 : ℝ) / 2 - (j : ℝ))) ^ (p + 2)
    have hterm : ∀ j : ℕ, ∫ t in (-1 / 2 : ℝ)..(1 / 2), (-1 : ℝ) ^ j *
        (((p + 2).choose j : ℕ) : ℝ) *
        (max 0 ((x - t) + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1) =
        ((p : ℝ) + 2)⁻¹ * ((-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * (A j - A (j + 1))) :=
      fun j ↦ by
        rw [intervalIntegral.integral_const_mul,
          show (fun t : ℝ ↦ (max 0 ((x - t) + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1)) =
            fun t ↦ (max 0 ((x + ((p : ℝ) + 2) / 2 - (j : ℝ)) - t)) ^ (p + 1) from
            funext fun t ↦ by congr 2; ring,
          integral_max_zero_sub_pow_succ p (x + ((p : ℝ) + 2) / 2 - (j : ℝ)),
          show A j = (max 0 (x + ((p : ℝ) + 2) / 2 - (j : ℝ) + 1 / 2)) ^ (p + 2) by
            dsimp [A]; push_cast; ring_nf,
          show A (j + 1) = (max 0 (x + ((p : ℝ) + 2) / 2 - (j : ℝ) - 1 / 2)) ^ (p + 2) by
            dsimp [A]; push_cast; ring_nf]; ring
    simp_rw [hterm, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    have hS2 : ∑ j ∈ Finset.range (p + 3),
          (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * A (j + 1) =
        (-1 : ℝ) ^ (p + 2) * A (p + 3) - ∑ j ∈ Finset.Ico 1 (p + 3),
          (-1 : ℝ) ^ j * (((p + 2).choose (j - 1) : ℕ) : ℝ) * A j := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
        show ∑ j ∈ Finset.range (p + 2),
            (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * A (j + 1) =
          -∑ j ∈ Finset.Ico 1 (p + 3),
            (-1 : ℝ) ^ j * (((p + 2).choose (j - 1) : ℕ) : ℝ) * A j by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos _,
              by have hlt := Finset.mem_range.mp hj; omega⟩) (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have h := (Finset.mem_Ico.mp hj).2; omega),
              by have h := (Finset.mem_Ico.mp hj).1; omega⟩)
            (fun j _ ↦ by rw [Nat.add_sub_cancel, pow_succ]; ring)]; ring
    have hcomb : ∑ j ∈ Finset.Ico 1 (p + 3), ((-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * A j +
          (-1 : ℝ) ^ j * (((p + 2).choose (j - 1) : ℕ) : ℝ) * A j) =
        ∑ j ∈ Finset.Ico 1 (p + 3), (-1 : ℝ) ^ j * (((p + 3).choose j : ℕ) : ℝ) * A j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 := (Finset.mem_Ico.mp hj).1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [Nat.succ_sub_one, ← add_mul, ← mul_add, ← Nat.cast_add,
        add_comm ((p + 2).choose (k + 1)), Nat.choose_succ_succ (p + 2) k]
    rw [show ∑ j ∈ Finset.range (p + 3), (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * A j =
        A 0 + ∑ j ∈ Finset.Ico 1 (p + 3), (-1 : ℝ) ^ j * (((p + 2).choose j : ℕ) : ℝ) * A j by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (p + 2))]; simp,
      hS2, show ∑ j ∈ Finset.range (p + 4), (-1 : ℝ) ^ j * (((p + 3).choose j : ℕ) : ℝ) * A j =
        A 0 + ∑ j ∈ Finset.Ico 1 (p + 3), (-1 : ℝ) ^ j * (((p + 3).choose j : ℕ) : ℝ) * A j +
          (-1 : ℝ) ^ (p + 3) * A (p + 3) by
        rw [Finset.sum_range_succ, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (p + 2)), Nat.choose_self]; simp,
      show (((p + 1 + 1 : ℕ).factorial : ℝ))⁻¹ =
          ((p + 1 : ℕ).factorial : ℝ)⁻¹ * ((p : ℝ) + 2)⁻¹ by
        rw [show (p + 1 + 1 : ℕ) = p + 2 from rfl, Nat.factorial_succ (p + 1)]
        push_cast; rw [mul_inv_rev]; ring,
      mul_assoc, ← hcomb, Finset.sum_add_distrib]
    congr 1; push_cast [pow_succ]; ring

private lemma cbh {p : ℕ} (x nx val : ℝ) (hnx : nx = -x)
    (h : ((p + 1 : ℕ).factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (p + 3), (-1 : ℝ) ^ j *
      (((p + 2).choose j : ℕ) : ℝ) * (max 0 (x + ((p : ℝ) + 2) / 2 - (j : ℝ))) ^ (p + 1) = val) :
    cardinalBasis (p + 1) x = val ∧ cardinalBasis (p + 1) nx = val :=
  have heq : cardinalBasis (p + 1) x = val := (cardinalBasis_succ_eq_truncated_powers p x).trans h
  ⟨heq, by rw [hnx, cardinalBasis_succ_neg p x, heq]⟩

theorem cardinalBasis_two_half :
    cardinalBasis 2 (1 / 2) = 1 / 2 ∧ cardinalBasis 2 (-1 / 2) = 1 / 2 :=
  cbh (p := 1) (1 / 2) (-1 / 2) (1 / 2) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)

theorem cardinalBasis_three_half :
    cardinalBasis 3 (1 / 2) = 23 / 48 ∧ cardinalBasis 3 (-1 / 2) = 23 / 48 ∧
      cardinalBasis 3 (3 / 2) = 1 / 48 ∧ cardinalBasis 3 (-3 / 2) = 1 / 48 :=
  have h1 := cbh (p := 2) (1 / 2) (-1 / 2) (23 / 48) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh (p := 2) (3 / 2) (-3 / 2) (1 / 48) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h1.2, h3.1, h3.2⟩

theorem cardinalBasis_four_half :
    cardinalBasis 4 (1 / 2) = 11 / 24 ∧ cardinalBasis 4 (-1 / 2) = 11 / 24 ∧
      cardinalBasis 4 (3 / 2) = 1 / 24 ∧ cardinalBasis 4 (-3 / 2) = 1 / 24 :=
  have h1 := cbh (p := 3) (1 / 2) (-1 / 2) (11 / 24) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh (p := 3) (3 / 2) (-3 / 2) (1 / 24) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h1.2, h3.1, h3.2⟩

theorem cardinalBasis_five_half :
    cardinalBasis 5 (1 / 2) = 841 / 1920 ∧ cardinalBasis 5 (-1 / 2) = 841 / 1920 ∧
      cardinalBasis 5 (3 / 2) = 79 / 1280 ∧ cardinalBasis 5 (-3 / 2) = 79 / 1280 ∧
      cardinalBasis 5 (5 / 2) = 1 / 3840 ∧ cardinalBasis 5 (-5 / 2) = 1 / 3840 :=
  have h1 := cbh (p := 4) (1 / 2) (-1 / 2) (841 / 1920) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h3 := cbh (p := 4) (3 / 2) (-3 / 2) (79 / 1280) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  have h5 := cbh (p := 4) (5 / 2) (-5 / 2) (1 / 3840) (by ring)
    (by simp [Finset.sum_range_succ, Nat.choose]; norm_num)
  ⟨h1.1, h1.2, h3.1, h3.2, h5.1, h5.2⟩

end BSpline
