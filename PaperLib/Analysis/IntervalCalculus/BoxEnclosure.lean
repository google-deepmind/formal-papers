module

public import PaperLib.Analysis.IntervalCalculus.Extension
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multivariate Interval Norms, Product Widths, and Box Enclosures

This module extends `PaperLib.Analysis.IntervalCalculus.Extension` with:
1. Interval absolute value `absInterval`, nonnegative interval power `rpowInterval`, and
   `absRpowInterval`, with set equality, inclusion monotonicity, and mean-value width bounds.
2. Interval linear algebra (`pureVec`, `pureMat`, `diagMat`, `matMul`, `matMulVec`, `matHadamard`),
   box width `boxWidth`, matrix width `matWidth`, row-sum and column-sum norms `matRowSumNorm`,
   `matColSumNorm`, `realMatRowSumNorm`, norm submultiplicativity, and sharp product-width bounds.
3. Multivariate box enclosures (`IsBoxIntervalEnclosure`), interval extensions
   (`IsBoxIntervalExtension`), Moore's Fundamental Theorem of Interval Analysis on boxes, and box
   Hölder continuity (`IsBoxHolder`, `IsBoxHolder₁`, `IsBoxMatHolder`) closed under arithmetic,
   powers, and composition.
4. Box vertices `boxVertex` and the convex-hull identity `convexHull ℝ (boxVertices K) = boxSet K`.

## Main declarations

* `NonemptyInterval.absInterval`, `NonemptyInterval.rpowInterval`,
  `NonemptyInterval.absRpowInterval`, `NonemptyInterval.length_absInterval_le`,
  `NonemptyInterval.length_absRpowInterval_le`.
* `NonemptyInterval.boxWidth`, `NonemptyInterval.matWidth`, `NonemptyInterval.matRowSumNorm`,
  `NonemptyInterval.matColSumNorm`, `NonemptyInterval.realMatRowSumNorm`,
  `NonemptyInterval.matMul`, `NonemptyInterval.matMulVec`, `NonemptyInterval.length_linComb`,
  `NonemptyInterval.matWidth_mul_le`, `NonemptyInterval.matRowSumNorm_mul_le`.
* `NonemptyInterval.IsBoxIntervalEnclosure`, `NonemptyInterval.IsBoxIntervalExtension`,
  `NonemptyInterval.isBoxIntervalEnclosure_of_extension_of_mono`, `NonemptyInterval.IsBoxHolder`.
* `NonemptyInterval.boxVertex`, `NonemptyInterval.boxVertices`,
  `NonemptyInterval.convexHull_boxVertices_eq_boxSet`.

## References

* Johannes Gründler, Moritz Maibaum, Philipp Petersen, *Certified and accurate computation of
  function space norms of deep neural networks*, arXiv:2603.06431 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Set
open scoped Matrix

namespace NonemptyInterval

/-! ### Interval Absolute Value and Powers -/

/-- The interval absolute value `{|x| : x ∈ X}` of a compact real interval `X`. -/
@[expose] noncomputable def absInterval (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  if _h0 : 0 ≤ X.fst then X
  else if _h1 : 0 ≤ X.snd then ⟨(0, max (-X.fst) X.snd), le_max_of_le_right _h1⟩
  else ⟨(-X.snd, -X.fst), neg_le_neg X.fst_le_snd⟩

lemma absInterval_def (X : NonemptyInterval ℝ) :
    absInterval X =
      if _h0 : 0 ≤ X.fst then X
      else if _h1 : 0 ≤ X.snd then ⟨(0, max (-X.fst) X.snd), le_max_of_le_right _h1⟩
      else ⟨(-X.snd, -X.fst), neg_le_neg X.fst_le_snd⟩ := rfl

lemma absInterval_of_nonneg {X : NonemptyInterval ℝ} (h : 0 ≤ X.fst) :
    absInterval X = X := by
  rw [absInterval_def]; split_ifs; rfl

lemma absInterval_of_neg_nonneg {X : NonemptyInterval ℝ} (h1 : X.fst < 0) (h2 : 0 ≤ X.snd) :
    absInterval X = ⟨(0, max (-X.fst) X.snd), le_max_of_le_right h2⟩ := by
  rw [absInterval_def]; split_ifs <;> first | exfalso; linarith | rfl

lemma absInterval_of_neg {X : NonemptyInterval ℝ} (h : X.snd < 0) :
    absInterval X = ⟨(-X.snd, -X.fst), neg_le_neg X.fst_le_snd⟩ := by
  rw [absInterval_def]; split_ifs <;> first | exfalso; linarith [X.fst_le_snd] | rfl

@[simp]
lemma absInterval_nonneg (X : NonemptyInterval ℝ) : 0 ≤ (absInterval X).fst := by
  by_cases h0 : 0 ≤ X.fst
  · simpa [absInterval_of_nonneg h0] using h0
  · by_cases h1 : 0 ≤ X.snd
    · simp [absInterval_of_neg_nonneg (not_le.mp h0) h1]
    · rw [absInterval_of_neg (not_le.mp h1)]
      change 0 ≤ -X.snd
      linarith [not_le.mp h1]

@[simp, grind =]
theorem snd_absInterval (X : NonemptyInterval ℝ) : (absInterval X).snd = ‖X‖ := by
  rw [norm_eq]
  by_cases h0 : 0 ≤ X.fst
  · have h2 : 0 ≤ X.snd := le_trans h0 X.fst_le_snd
    rw [absInterval_of_nonneg h0, abs_of_nonneg h0, abs_of_nonneg h2, max_eq_right X.fst_le_snd]
  · have h0lt : X.fst < 0 := not_le.mp h0
    by_cases h1 : 0 ≤ X.snd
    · rw [absInterval_of_neg_nonneg h0lt h1, abs_of_neg h0lt, abs_of_nonneg h1]
    · have h1lt : X.snd < 0 := not_le.mp h1
      rw [absInterval_of_neg h1lt, abs_of_neg h0lt, abs_of_neg h1lt]
      exact (max_eq_left (neg_le_neg X.fst_le_snd)).symm

theorem abs_mem_absInterval_of_mem {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X) :
    |x| ∈ absInterval X := by
  by_cases h0 : 0 ≤ X.fst
  · rw [absInterval_of_nonneg h0, abs_of_nonneg (le_trans h0 hx.1)]
    exact hx
  · have h0lt : X.fst < 0 := not_le.mp h0
    by_cases h1 : 0 ≤ X.snd
    · rw [absInterval_of_neg_nonneg h0lt h1]
      refine ⟨abs_nonneg x, abs_le.mpr ⟨?_, ?_⟩⟩
      · rw [neg_le, le_max_iff]; left; linarith [hx.1]
      · simp only [le_max_iff]; right; exact hx.2
    · have h1lt : X.snd < 0 := not_le.mp h1
      rw [absInterval_of_neg h1lt, abs_of_neg (lt_of_le_of_lt hx.2 h1lt)]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

@[simp, norm_cast]
theorem coe_absInterval (X : NonemptyInterval ℝ) :
    ((absInterval X : NonemptyInterval ℝ) : Set ℝ) = abs '' (X : Set ℝ) := by
  apply Set.Subset.antisymm
  · intro y hy
    by_cases h0 : 0 ≤ X.fst
    · rw [absInterval_of_nonneg h0] at hy
      exact ⟨y, hy, abs_of_nonneg (le_trans h0 hy.1)⟩
    · have h0lt : X.fst < 0 := not_le.mp h0
      by_cases h1 : 0 ≤ X.snd
      · rw [absInterval_of_neg_nonneg h0lt h1] at hy
        change 0 ≤ y ∧ y ≤ max (-X.fst) X.snd at hy
        rcases le_max_iff.mp hy.2 with hyf | hys
        · exact ⟨-y, ⟨by linarith, by linarith⟩, by simp [abs_of_nonneg hy.1]⟩
        · exact ⟨y, ⟨by linarith, hys⟩, abs_of_nonneg hy.1⟩
      · have h1lt : X.snd < 0 := not_le.mp h1
        rw [absInterval_of_neg h1lt] at hy
        change -X.snd ≤ y ∧ y ≤ -X.fst at hy
        have hy0 : 0 ≤ y := by linarith [not_le.mp h1]
        exact ⟨-y, ⟨by linarith, by linarith⟩, by simp [abs_of_nonneg hy0]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_mem_absInterval_of_mem hx

theorem mem_absInterval_iff {X : NonemptyInterval ℝ} {y : ℝ} :
    y ∈ absInterval X ↔ ∃ x ∈ X, |x| = y := by
  rw [← SetLike.mem_coe, coe_absInterval]; rfl

theorem absInterval_mono {X Y : NonemptyInterval ℝ} (h : X ≤ Y) :
    absInterval X ≤ absInterval Y := by
  rw [← coe_subset_coe, coe_absInterval, coe_absInterval]
  exact Set.image_mono (coe_subset_coe.mpr h)

@[simp, grind =]
theorem absInterval_pure (r : ℝ) : absInterval (pure r) = pure |r| := by
  apply SetLike.coe_injective
  rw [coe_absInterval, coe_pure, coe_pure, Set.image_singleton]

@[simp, grind =]
theorem norm_absInterval (X : NonemptyInterval ℝ) : ‖absInterval X‖ = ‖X‖ := by
  have hle : (absInterval X).fst ≤ ‖X‖ := by
    rw [← snd_absInterval X]
    exact (absInterval X).fst_le_snd
  rw [norm_eq, snd_absInterval, abs_of_nonneg (absInterval_nonneg X),
    abs_of_nonneg (norm_nonneg X), max_eq_right hle]

theorem length_absInterval_le (X : NonemptyInterval ℝ) : (absInterval X).length ≤ X.length := by
  by_cases h0 : 0 ≤ X.fst
  · rw [absInterval_of_nonneg h0]
  · have h0lt : X.fst < 0 := not_le.mp h0
    by_cases h1 : 0 ≤ X.snd
    · rw [absInterval_of_neg_nonneg h0lt h1]
      change max (-X.fst) X.snd - 0 ≤ X.snd - X.fst
      rw [sub_zero, max_le_iff]
      exact ⟨by linarith, by linarith⟩
    · rw [absInterval_of_neg (not_le.mp h1)]
      change (-X.fst) - (-X.snd) ≤ X.snd - X.fst
      linarith

/-- The interval power `X^p = [X.fst^p, X.snd^p]` for a nonnegative interval (`0 ≤ X.fst`)
and exponent `0 ≤ p`. -/
@[expose] noncomputable def rpowInterval (X : NonemptyInterval ℝ) (hX : 0 ≤ X.fst) (p : ℝ)
    (hp : 0 ≤ p) : NonemptyInterval ℝ :=
  ⟨(X.fst ^ p, X.snd ^ p), Real.rpow_le_rpow hX X.fst_le_snd hp⟩

@[simp, grind =]
lemma fst_rpowInterval (X : NonemptyInterval ℝ) (hX : 0 ≤ X.fst) (p : ℝ) (hp : 0 ≤ p) :
    (rpowInterval X hX p hp).fst = X.fst ^ p := rfl

@[simp, grind =]
lemma snd_rpowInterval (X : NonemptyInterval ℝ) (hX : 0 ≤ X.fst) (p : ℝ) (hp : 0 ≤ p) :
    (rpowInterval X hX p hp).snd = X.snd ^ p := rfl

/-- The interval power `|X|^p` applied to `absInterval X`, defined unconditionally on `X`. -/
@[expose] noncomputable def absRpowInterval (X : NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    NonemptyInterval ℝ :=
  rpowInterval (absInterval X) (absInterval_nonneg X) p hp

lemma absRpowInterval_def (X : NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    absRpowInterval X p hp = rpowInterval (absInterval X) (absInterval_nonneg X) p hp := rfl

@[simp, grind =]
lemma fst_absRpowInterval (X : NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    (absRpowInterval X p hp).fst = (absInterval X).fst ^ p := rfl

@[simp, grind =]
lemma snd_absRpowInterval (X : NonemptyInterval ℝ) (p : ℝ) (hp : 0 ≤ p) :
    (absRpowInterval X p hp).snd = ‖X‖ ^ p := by
  simp [absRpowInterval, snd_absInterval]

theorem absRpow_mem_absRpowInterval {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X)
    (p : ℝ) (hp : 0 ≤ p) : |x| ^ p ∈ absRpowInterval X p hp := by
  have hmem := abs_mem_absInterval_of_mem hx
  refine ⟨?_, ?_⟩
  · exact Real.rpow_le_rpow (absInterval_nonneg X) hmem.1 hp
  · rw [snd_absRpowInterval, ← snd_absInterval X]
    exact Real.rpow_le_rpow (abs_nonneg x) hmem.2 hp

theorem absRpowInterval_mono {X Y : NonemptyInterval ℝ} (h : X ≤ Y) (p : ℝ) (hp : 0 ≤ p) :
    absRpowInterval X p hp ≤ absRpowInterval Y p hp := by
  have hsub := absInterval_mono h
  refine ⟨Real.rpow_le_rpow (absInterval_nonneg Y) hsub.1 hp, ?_⟩
  rw [snd_absRpowInterval, snd_absRpowInterval, ← snd_absInterval X, ← snd_absInterval Y]
  exact Real.rpow_le_rpow ((absInterval_nonneg X).trans (absInterval X).fst_le_snd) hsub.2 hp

@[simp, grind =]
theorem absRpowInterval_pure (r p : ℝ) (hp : 0 ≤ p) :
    absRpowInterval (pure r) p hp = pure (|r| ^ p) := by
  ext <;> simp [absRpowInterval]

theorem length_rpowInterval_le {X : NonemptyInterval ℝ} (hX : 0 ≤ X.fst)
    {p : ℝ} (hp : 1 ≤ p) :
    (rpowInterval X hX p (by linarith)).length ≤ p * X.snd ^ (p - 1) * X.length := by
  change X.snd ^ p - X.fst ^ p ≤ p * X.snd ^ (p - 1) * (X.snd - X.fst)
  rcases eq_or_lt_of_le X.fst_le_snd with hEq | hLt
  · simp [hEq]
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc X.fst X.snd) := fun t _ ↦
      (Real.continuousAt_rpow_const t p (.inr (by linarith))).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo X.fst X.snd,
        HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hX ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hLt hcont
      fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt
    rw [(hderiv ξ hξ).deriv] at hslope
    have hξ0 : 0 ≤ ξ := le_trans hX hξ.1.le
    have hbound : p * ξ ^ (p - 1) ≤ p * X.snd ^ (p - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hξ0 hξ.2.le (by linarith)) (by linarith)
    have hlen : 0 < X.snd - X.fst := sub_pos.mpr hLt
    rw [eq_div_iff hlen.ne'] at hslope
    calc X.snd ^ p - X.fst ^ p
        = p * ξ ^ (p - 1) * (X.snd - X.fst) := hslope.symm
      _ ≤ p * X.snd ^ (p - 1) * (X.snd - X.fst) :=
          mul_le_mul_of_nonneg_right hbound hlen.le

theorem length_absRpowInterval_le (X : NonemptyInterval ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (absRpowInterval X p (by linarith)).length ≤ p * ‖X‖ ^ (p - 1) * X.length := by
  have h1 := length_rpowInterval_le (absInterval_nonneg X) hp
  rw [snd_absInterval] at h1
  have h2 := length_absInterval_le X
  have hc : 0 ≤ p * ‖X‖ ^ (p - 1) := mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg X) _)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

/-- Subadditivity of fractional real powers `t ↦ t ^ q` for `q ∈ (0, 1]` and `a, c ≥ 0`. -/
theorem rpow_add_le_rpow_add_rpow {a c q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (a + c) ^ q ≤ a ^ q + c ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hq0.ne']
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp [Real.zero_rpow hq0.ne']
  have hs : 0 < a + c := add_pos ha' hc'
  have ha_le : a / (a + c) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hc_le : c / (a + c) ≤ 1 := (div_le_one hs).mpr (by linarith)
  have h1 : a / (a + c) ≤ (a / (a + c)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hs) ha_le hq1
  have h2 : c / (a + c) ≤ (c / (a + c)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hc' hs) hc_le hq1
  have hsum : (1 : ℝ) ≤ (a / (a + c)) ^ q + (c / (a + c)) ^ q := by
    calc (1 : ℝ) = a / (a + c) + c / (a + c) := by field_simp
      _ ≤ (a / (a + c)) ^ q + (c / (a + c)) ^ q := add_le_add h1 h2
  rw [Real.div_rpow ha hs.le, Real.div_rpow hc hs.le, ← add_div] at hsum
  exact (one_le_div (Real.rpow_pos_of_pos hs q)).mp hsum

/-- Hölder continuity of `t ↦ t ^ q` on `[0, ∞)` for `q ∈ (0, 1]`. -/
theorem abs_rpow_sub_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : |a ^ q - b ^ q| ≤ |a - b| ^ q := by
  wlog hab : a ≤ b generalizing a b
  · simpa [abs_sub_comm] using this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hq0.le)),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
  have h := rpow_add_le_rpow_add_rpow ha (sub_nonneg.mpr hab) hq0 hq1
  rw [add_sub_cancel] at h
  linarith

/-! ### Interval Norms, Scalar Widths, and Matrix Width Inequalities -/

@[simp, grind =]
theorem length_smul (c : ℝ) (X : NonemptyInterval ℝ) : (c • X).length = |c| * X.length := by
  change (c • X).snd - (c • X).fst = |c| * (X.snd - X.fst)
  rcases le_total 0 c with hc | hc
  · rw [smul_of_nonneg hc, abs_of_nonneg hc]
    change c * X.snd - c * X.fst = c * (X.snd - X.fst); ring
  · rw [smul_of_nonpos hc, abs_of_nonpos hc]
    change c * X.fst - c * X.snd = -c * (X.snd - X.fst); ring

theorem length_linComb (a b : ℝ) (X Y : NonemptyInterval ℝ) :
    (a • X + b • Y).length = |a| * X.length + |b| * Y.length := by
  rw [length_add, length_smul, length_smul]

theorem length_mono {X Y : NonemptyInterval ℝ} (h : X ≤ Y) : X.length ≤ Y.length := by
  change X.snd - X.fst ≤ Y.snd - Y.fst
  linarith [h.1, h.2]

theorem norm_mono {X Y : NonemptyInterval ℝ} (h : X ≤ Y) : ‖X‖ ≤ ‖Y‖ := by
  rw [norm_eq]
  exact max_le (abs_mem_le_norm (coe_subset_coe.mpr h (left_mem_Icc.mpr X.fst_le_snd)))
    (abs_mem_le_norm (coe_subset_coe.mpr h (right_mem_Icc.mpr X.fst_le_snd)))

theorem norm_add_le (X Y : NonemptyInterval ℝ) : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := by
  rw [norm_eq]
  refine max_le ?_ ?_
  · calc |(X + Y).fst| = |X.fst + Y.fst| := rfl
      _ ≤ |X.fst| + |Y.fst| := abs_add_le _ _
      _ ≤ ‖X‖ + ‖Y‖ := add_le_add (abs_fst_le_norm X) (abs_fst_le_norm Y)
  · calc |(X + Y).snd| = |X.snd + Y.snd| := rfl
      _ ≤ |X.snd| + |Y.snd| := abs_add_le _ _
      _ ≤ ‖X‖ + ‖Y‖ := add_le_add (abs_snd_le_norm X) (abs_snd_le_norm Y)

theorem norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → NonemptyInterval ℝ) :
    ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem norm_mul_le (X Y : NonemptyInterval ℝ) : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hmem : ∀ z ∈ X * Y, |z| ≤ ‖X‖ * ‖Y‖ := by
    intro z hz
    rw [← SetLike.mem_coe, coe_mul] at hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    rw [abs_mul]
    exact mul_le_mul (abs_mem_le_norm hx) (abs_mem_le_norm hy) (abs_nonneg y) (norm_nonneg X)
  rw [norm_eq]
  exact max_le (hmem _ (left_mem_Icc.mpr (X * Y).fst_le_snd))
    (hmem _ (right_mem_Icc.mpr (X * Y).fst_le_snd))

theorem length_mul_le (X Y : NonemptyInterval ℝ) :
    (X * Y).length ≤ ‖X‖ * Y.length + ‖Y‖ * X.length := by
  have hfst : (X * Y).fst ∈ X * Y := left_mem_Icc.mpr (X * Y).fst_le_snd
  have hsnd : (X * Y).snd ∈ X * Y := right_mem_Icc.mpr (X * Y).fst_le_snd
  rw [← SetLike.mem_coe, coe_mul] at hfst hsnd
  rcases hfst with ⟨x₁, hx₁, y₁, hy₁, h1⟩
  rcases hsnd with ⟨x₂, hx₂, y₂, hy₂, h2⟩
  change (X * Y).snd - (X * Y).fst ≤ ‖X‖ * (Y.snd - Y.fst) + ‖Y‖ * (X.snd - X.fst)
  rw [← h2, ← h1]
  have hy_diff : |y₂ - y₁| ≤ Y.snd - Y.fst := by
    rw [abs_le]; constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
  have hx_diff : |x₂ - x₁| ≤ X.snd - X.fst := by
    rw [abs_le]; constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  calc x₂ * y₂ - x₁ * y₁
      ≤ |x₂ * y₂ - x₁ * y₁| := le_abs_self _
    _ = |x₂ * (y₂ - y₁) + (x₂ - x₁) * y₁| := by ring_nf
    _ ≤ |x₂| * |y₂ - y₁| + |x₂ - x₁| * |y₁| := by
        simpa [abs_mul] using abs_add_le (x₂ * (y₂ - y₁)) ((x₂ - x₁) * y₁)
    _ ≤ ‖X‖ * (Y.snd - Y.fst) + (X.snd - X.fst) * ‖Y‖ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul (abs_mem_le_norm hx₂) hy_diff (abs_nonneg _) (norm_nonneg X)
        · exact mul_le_mul hx_diff (abs_mem_le_norm hy₁) (abs_nonneg _) X.length_nonneg
    _ = ‖X‖ * (Y.snd - Y.fst) + ‖Y‖ * (X.snd - X.fst) := by ring

/-! ### Box Width, Interval Matrices, and Product Width Bounds -/

/-- The width `max_{i} w(X_i)` of a multivariate interval box `X : ι → NonemptyInterval ℝ`
(taking value `0` when `ι` is empty). -/
@[expose] noncomputable def boxWidth {ι : Type*} [Fintype ι] (X : ι → NonemptyInterval ℝ) : ℝ :=
  ((Finset.univ.sup fun i : ι ↦ (⟨(X i).length, (X i).length_nonneg⟩ : NNReal) : NNReal) : ℝ)

lemma boxWidth_def {ι : Type*} [Fintype ι] (X : ι → NonemptyInterval ℝ) :
    boxWidth X =
      ((Finset.univ.sup fun i : ι ↦ (⟨(X i).length, (X i).length_nonneg⟩ : NNReal) : NNReal) :
        ℝ) := rfl

@[simp]
theorem boxWidth_nonneg {ι : Type*} [Fintype ι] (X : ι → NonemptyInterval ℝ) :
    0 ≤ boxWidth X := NNReal.coe_nonneg _

theorem length_apply_le_boxWidth {ι : Type*} [Fintype ι] (X : ι → NonemptyInterval ℝ) (i : ι) :
    (X i).length ≤ boxWidth X := by
  rw [boxWidth_def]
  exact_mod_cast Finset.le_sup (f := fun j : ι ↦
    (⟨(X j).length, (X j).length_nonneg⟩ : NNReal)) (Finset.mem_univ i)

theorem boxWidth_le_iff {ι : Type*} [Fintype ι] {X : ι → NonemptyInterval ℝ} {c : ℝ}
    (hc : 0 ≤ c) : boxWidth X ≤ c ↔ ∀ i : ι, (X i).length ≤ c := by
  constructor
  · intro h i
    exact (length_apply_le_boxWidth X i).trans h
  · intro h
    rw [boxWidth_def]
    let g : ι → NNReal := fun i ↦ ⟨(X i).length, (X i).length_nonneg⟩
    have hsup : Finset.univ.sup g ≤ ⟨c, hc⟩ :=
      Finset.sup_le fun i _ ↦ NNReal.coe_le_coe.mp (h i)
    exact NNReal.coe_le_coe.mpr hsup

/-- Embedding of a real vector `v : ι → ℝ` into degenerate point intervals. -/
@[expose] def pureVec {ι : Type*} (v : ι → ℝ) : ι → NonemptyInterval ℝ := fun i ↦ pure (v i)

@[simp, grind =]
lemma pureVec_apply {ι : Type*} (v : ι → ℝ) (i : ι) : pureVec v i = pure (v i) := rfl

theorem pureVec_mem_boxSet {ι : Type*} {v : ι → ℝ} {X : ι → NonemptyInterval ℝ} :
    pureVec v ≤ X ↔ v ∈ {x : ι → ℝ | ∀ i, x i ∈ X i} := by
  simp only [Pi.le_def, pureVec_apply]
  exact ⟨fun h i ↦ ⟨(h i).1, (h i).2⟩, fun h i ↦ ⟨(h i).1, (h i).2⟩⟩

@[simp, grind =]
theorem boxWidth_pureVec {ι : Type*} [Fintype ι] (v : ι → ℝ) : boxWidth (pureVec v) = 0 :=
  le_antisymm ((boxWidth_le_iff le_rfl).mpr fun i ↦ by simp [length_pure]) (boxWidth_nonneg _)

theorem boxWidth_mono {ι : Type*} [Fintype ι] {X Y : ι → NonemptyInterval ℝ}
    (h : X ≤ Y) : boxWidth X ≤ boxWidth Y :=
  (boxWidth_le_iff (boxWidth_nonneg Y)).mpr fun i ↦
    (length_mono (h i)).trans (length_apply_le_boxWidth Y i)

theorem boxWidth_add_le {ι : Type*} [Fintype ι] (X Y : ι → NonemptyInterval ℝ) :
    boxWidth (X + Y) ≤ boxWidth X + boxWidth Y :=
  (boxWidth_le_iff (add_nonneg (boxWidth_nonneg X) (boxWidth_nonneg Y))).mpr fun i ↦ by
    rw [Pi.add_apply, length_add]
    exact add_le_add (length_apply_le_boxWidth X i) (length_apply_le_boxWidth Y i)

/-- Width `max_{i,j} w(A_{ij})` of an interval matrix `A : Matrix M N (NonemptyInterval ℝ)`. -/
@[expose] noncomputable def matWidth {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : ℝ :=
  boxWidth (fun p : M × N ↦ A p.1 p.2)

lemma matWidth_def {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) :
    matWidth A = boxWidth (fun p : M × N ↦ A p.1 p.2) := rfl

@[simp]
theorem matWidth_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : 0 ≤ matWidth A := boxWidth_nonneg _

theorem length_entry_le_matWidth {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) (i : M) (j : N) :
    (A i j).length ≤ matWidth A :=
  length_apply_le_boxWidth (fun p : M × N ↦ A p.1 p.2) (i, j)

theorem matWidth_le_iff {M N : Type*} [Fintype M] [Fintype N]
    {A : Matrix M N (NonemptyInterval ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    matWidth A ≤ c ↔ ∀ i j, (A i j).length ≤ c := by
  rw [matWidth_def, boxWidth_le_iff hc]
  exact ⟨fun h i j ↦ h (i, j), fun h p ↦ h p.1 p.2⟩

theorem matWidth_add_le {M N : Type*} [Fintype M] [Fintype N]
    (A B : Matrix M N (NonemptyInterval ℝ)) :
    matWidth (A + B) ≤ matWidth A + matWidth B :=
  (matWidth_le_iff (add_nonneg (matWidth_nonneg A) (matWidth_nonneg B))).mpr fun i j ↦ by
    rw [Matrix.add_apply, length_add]
    exact add_le_add (length_entry_le_matWidth A i j) (length_entry_le_matWidth B i j)

theorem matWidth_mono {M N : Type*} [Fintype M] [Fintype N]
    {A B : Matrix M N (NonemptyInterval ℝ)} (h : ∀ i j, A i j ≤ B i j) :
    matWidth A ≤ matWidth B :=
  boxWidth_mono fun p ↦ h p.1 p.2

/-- Embedding of a real matrix `W : Matrix M N ℝ` into degenerate interval matrices. -/
@[expose] def pureMat {M N : Type*} (W : Matrix M N ℝ) : Matrix M N (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ pure (W i j)

@[simp, grind =]
lemma pureMat_apply {M N : Type*} (W : Matrix M N ℝ) (i : M) (j : N) :
    pureMat W i j = pure (W i j) := rfl

@[simp, grind =]
theorem matWidth_pureMat {M N : Type*} [Fintype M] [Fintype N] (W : Matrix M N ℝ) :
    matWidth (pureMat W) = 0 :=
  le_antisymm ((matWidth_le_iff le_rfl).mpr fun _ _ ↦ by simp [length_pure]) (matWidth_nonneg _)

/-- Diagonal interval matrix formed from a vector `v : N → NonemptyInterval ℝ`. -/
@[expose] def diagMat {N : Type*} [DecidableEq N] (v : N → NonemptyInterval ℝ) :
    Matrix N N (NonemptyInterval ℝ) :=
  Matrix.diagonal v

@[simp, grind =]
lemma diagMat_apply {N : Type*} [DecidableEq N] (v : N → NonemptyInterval ℝ) (i j : N) :
    diagMat v i j = if i = j then v i else 0 :=
  Matrix.diagonal_apply v i j

theorem matWidth_diagMat_le {N : Type*} [DecidableEq N] [Fintype N]
    (v : N → NonemptyInterval ℝ) : matWidth (diagMat v) ≤ boxWidth v :=
  (matWidth_le_iff (boxWidth_nonneg v)).mpr fun i j ↦ by
    by_cases h : i = j
    · simp [diagMat_apply, h, length_apply_le_boxWidth]
    · simp [diagMat_apply, h, length_zero, boxWidth_nonneg]

theorem boxWidth_diagMat_le {N : Type*} [DecidableEq N] [Fintype N]
    (v : N → NonemptyInterval ℝ) : boxWidth v ≤ matWidth (diagMat v) :=
  (boxWidth_le_iff (matWidth_nonneg _)).mpr fun i ↦ by
    simpa [diagMat_apply] using length_entry_le_matWidth (diagMat v) i i

/-- Entrywise (Hadamard) product of two interval matrices. -/
@[expose] def matHadamard {M N : Type*} (A B : Matrix M N (NonemptyInterval ℝ)) :
    Matrix M N (NonemptyInterval ℝ) :=
  Matrix.of fun i j ↦ A i j * B i j

@[simp, grind =]
lemma matHadamard_apply {M N : Type*} (A B : Matrix M N (NonemptyInterval ℝ)) (i : M) (j : N) :
    matHadamard A B i j = A i j * B i j := rfl

/-- Interval matrix multiplication `(AB)_{ik} = ∑ j, A_{ij} * B_{jk}`. -/
@[expose] def matMul {M N O : Type*} [Fintype N] (A : Matrix M N (NonemptyInterval ℝ))
    (B : Matrix N O (NonemptyInterval ℝ)) : Matrix M O (NonemptyInterval ℝ) :=
  Matrix.of fun i k ↦ ∑ j : N, A i j * B j k

@[simp, grind =]
lemma matMul_apply {M N O : Type*} [Fintype N] (A : Matrix M N (NonemptyInterval ℝ))
    (B : Matrix N O (NonemptyInterval ℝ)) (i : M) (k : O) :
    matMul A B i k = ∑ j : N, A i j * B j k := rfl

/-- Interval matrix-vector product `(Av)_i = ∑ j, A_{ij} * v_j`. -/
@[expose] def matMulVec {M N : Type*} [Fintype N] (A : Matrix M N (NonemptyInterval ℝ))
    (v : N → NonemptyInterval ℝ) : M → NonemptyInterval ℝ :=
  fun i ↦ ∑ j : N, A i j * v j

@[simp, grind =]
lemma matMulVec_apply {M N : Type*} [Fintype N] (A : Matrix M N (NonemptyInterval ℝ))
    (v : N → NonemptyInterval ℝ) (i : M) :
    matMulVec A v i = ∑ j : N, A i j * v j := rfl

private theorem sum_mono_interval {ι : Type*} (s : Finset ι)
    {f g : ι → NonemptyInterval ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_mono_interval (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private theorem sum_mem_sum_interval {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} {F : ι → NonemptyInterval ℝ} (h : ∀ i ∈ s, f i ∈ F i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨le_rfl, le_rfl⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    exact ⟨add_le_add h1.1 h2.1, add_le_add h1.2 h2.2⟩

private theorem sum_pure {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, pure (f i) = pure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    ext <;> rfl

theorem matMul_mono {M N O : Type*} [Fintype N]
    {A₁ A₂ : Matrix M N (NonemptyInterval ℝ)} {B₁ B₂ : Matrix N O (NonemptyInterval ℝ)}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ j k, B₁ j k ≤ B₂ j k) :
    ∀ i k, matMul A₁ B₁ i k ≤ matMul A₂ B₂ i k := fun i k ↦
  sum_mono_interval Finset.univ fun j _ ↦ mul_mono_interval (hA i j) (hB j k)

theorem matMulVec_mono {M N : Type*} [Fintype N]
    {A₁ A₂ : Matrix M N (NonemptyInterval ℝ)} {v₁ v₂ : N → NonemptyInterval ℝ}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hv : v₁ ≤ v₂) :
    matMulVec A₁ v₁ ≤ matMulVec A₂ v₂ := fun i ↦
  sum_mono_interval Finset.univ fun j _ ↦ mul_mono_interval (hA i j) (hv j)

theorem diagMat_mono {N : Type*} [DecidableEq N] {v₁ v₂ : N → NonemptyInterval ℝ}
    (hv : v₁ ≤ v₂) : ∀ i j, diagMat v₁ i j ≤ diagMat v₂ i j := fun i j ↦ by
  by_cases h : i = j
  · subst h; simp [diagMat_apply, hv i]
  · simp [diagMat_apply, h]

theorem matHadamard_mono {M N : Type*} {A₁ A₂ B₁ B₂ : Matrix M N (NonemptyInterval ℝ)}
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    ∀ i j, matHadamard A₁ B₁ i j ≤ matHadamard A₂ B₂ i j := fun i j ↦
  mul_mono_interval (hA i j) (hB i j)

theorem mul_mem_matMul {M N O : Type*} [Fintype N] {R : Matrix M N ℝ} {S : Matrix N O ℝ}
    {A : Matrix M N (NonemptyInterval ℝ)} {B : Matrix N O (NonemptyInterval ℝ)}
    (hR : ∀ i j, R i j ∈ A i j) (hS : ∀ j k, S j k ∈ B j k) :
    ∀ i k, (R * S) i k ∈ matMul A B i k := fun i k ↦ by
  rw [Matrix.mul_apply, matMul_apply]
  exact sum_mem_sum_interval Finset.univ fun j _ ↦ mem_mul_of_mem (hR i j) (hS j k)

theorem mulVec_mem_matMulVec {M N : Type*} [Fintype N] {R : Matrix M N ℝ} {x : N → ℝ}
    {A : Matrix M N (NonemptyInterval ℝ)} {v : N → NonemptyInterval ℝ}
    (hR : ∀ i j, R i j ∈ A i j) (hx : ∀ j, x j ∈ v j) :
    ∀ i, R.mulVec x i ∈ matMulVec A v i := fun i ↦ by
  change (∑ j : N, R i j * x j) ∈ ∑ j : N, A i j * v j
  exact sum_mem_sum_interval Finset.univ fun j _ ↦ mem_mul_of_mem (hR i j) (hx j)

@[simp, grind =]
theorem matMul_pureMat {M N O : Type*} [Fintype N] (R : Matrix M N ℝ) (S : Matrix N O ℝ) :
    matMul (pureMat R) (pureMat S) = pureMat (R * S) := by
  ext i k <;> simp [matMul_apply, Matrix.mul_apply, mul_comm, sum_pure]

@[simp, grind =]
theorem matMulVec_pureMat_pureVec {M N : Type*} [Fintype N] (R : Matrix M N ℝ) (x : N → ℝ) :
    matMulVec (pureMat R) (pureVec x) = pureVec (R.mulVec x) := by
  ext i <;> simp [matMulVec_apply, Matrix.mulVec, dotProduct, mul_comm, sum_pure]

@[simp, grind =]
theorem diagMat_pureVec {N : Type*} [DecidableEq N] (v : N → ℝ) :
    diagMat (pureVec v) = pureMat (Matrix.diagonal v) := by
  ext i j <;> by_cases h : i = j <;> simp [diagMat_apply, h]

@[simp, grind =]
theorem matHadamard_pureMat {M N : Type*} (R S : Matrix M N ℝ) :
    matHadamard (pureMat R) (pureMat S) = pureMat (Matrix.of fun i j ↦ R i j * S i j) := by
  ext i j <;> simp [matHadamard_apply, mul_comm]

/-- Row-sum norm `max_i ∑_j mag(A_{ij})` of an interval matrix. -/
@[expose] noncomputable def matRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : ℝ :=
  ((Finset.univ.sup fun i : M ↦
    ∑ j : N, (⟨‖A i j‖, norm_nonneg _⟩ : NNReal) : NNReal) : ℝ)

lemma matRowSumNorm_def {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) :
    matRowSumNorm A =
      ((Finset.univ.sup fun i : M ↦
        ∑ j : N, (⟨‖A i j‖, norm_nonneg _⟩ : NNReal) : NNReal) : ℝ) := rfl

/-- Column-sum norm `‖Aᵀ‖` of an interval matrix. -/
@[expose] noncomputable def matColSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : ℝ :=
  matRowSumNorm Aᵀ

lemma matColSumNorm_def {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : matColSumNorm A = matRowSumNorm Aᵀ := rfl

/-- Maximum row-sum norm `‖B‖_{∞,∞} = max_i ∑_j |B_{ij}|` of a real matrix. -/
@[expose] noncomputable def realMatRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix M N ℝ) : ℝ :=
  ((Finset.univ.sup fun i : M ↦
    ∑ j : N, (⟨|B i j|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ)

lemma realMatRowSumNorm_def {M N : Type*} [Fintype M] [Fintype N] (B : Matrix M N ℝ) :
    realMatRowSumNorm B =
      ((Finset.univ.sup fun i : M ↦
        ∑ j : N, (⟨|B i j|, abs_nonneg _⟩ : NNReal) : NNReal) : ℝ) := rfl

@[simp]
theorem matRowSumNorm_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : 0 ≤ matRowSumNorm A := NNReal.coe_nonneg _

@[simp]
theorem matColSumNorm_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) : 0 ≤ matColSumNorm A := NNReal.coe_nonneg _

@[simp]
theorem realMatRowSumNorm_nonneg {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix M N ℝ) : 0 ≤ realMatRowSumNorm B := NNReal.coe_nonneg _

@[simp, grind =]
theorem matRowSumNorm_pureMat {M N : Type*} [Fintype M] [Fintype N] (B : Matrix M N ℝ) :
    matRowSumNorm (pureMat B) = realMatRowSumNorm B := by
  simp [matRowSumNorm_def, realMatRowSumNorm_def]

private lemma coe_sum_nnreal {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (((∑ i : ι, (⟨f i, hf i⟩ : NNReal)) : NNReal) : ℝ) = ∑ i : ι, f i := by
  let g : ι → NNReal := fun i ↦ ⟨f i, hf i⟩
  change ((∑ i : ι, g i : NNReal) : ℝ) = ∑ i : ι, f i
  rw [NNReal.coe_sum]
  rfl

private lemma sum_nnreal_le_iff {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (c : ℝ) (hc : 0 ≤ c) :
    (∑ i : ι, (⟨f i, hf i⟩ : NNReal)) ≤ ⟨c, hc⟩ ↔ ∑ i : ι, f i ≤ c := by
  let g : ι → NNReal := fun i ↦ ⟨f i, hf i⟩
  let c' : NNReal := ⟨c, hc⟩
  change ∑ i : ι, g i ≤ c' ↔ ∑ i : ι, f i ≤ c
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  rfl

theorem row_sum_le_matRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) (i : M) :
    ∑ j : N, ‖A i j‖ ≤ matRowSumNorm A := by
  rw [matRowSumNorm_def]
  let g : M → NNReal := fun i' ↦ ∑ j : N, (⟨‖A i' j‖, norm_nonneg _⟩ : NNReal)
  have h : ((g i : NNReal) : ℝ) ≤ ((Finset.univ.sup g : NNReal) : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := g) (Finset.mem_univ i))
  have heq := coe_sum_nnreal (fun j : N ↦ ‖A i j‖) (fun j ↦ norm_nonneg _)
  exact le_trans heq.symm.le h

theorem matRowSumNorm_le_iff {M N : Type*} [Fintype M] [Fintype N]
    {A : Matrix M N (NonemptyInterval ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    matRowSumNorm A ≤ c ↔ ∀ i : M, ∑ j : N, ‖A i j‖ ≤ c := by
  constructor
  · intro h i
    exact (row_sum_le_matRowSumNorm A i).trans h
  · intro h
    rw [matRowSumNorm_def]
    let g : M → NNReal := fun i ↦ ∑ j : N, (⟨‖A i j‖, norm_nonneg _⟩ : NNReal)
    have hsup : Finset.univ.sup g ≤ ⟨c, hc⟩ := Finset.sup_le fun i _ ↦
      (sum_nnreal_le_iff (fun j ↦ ‖A i j‖) (fun j ↦ norm_nonneg _) c hc).mpr (h i)
    exact NNReal.coe_le_coe.mpr hsup

theorem matRowSumNorm_mono {M N : Type*} [Fintype M] [Fintype N]
    {A B : Matrix M N (NonemptyInterval ℝ)} (h : ∀ i j, A i j ≤ B i j) :
    matRowSumNorm A ≤ matRowSumNorm B :=
  (matRowSumNorm_le_iff (matRowSumNorm_nonneg B)).mpr fun i ↦
    (Finset.sum_le_sum fun j _ ↦ norm_mono (h i j)).trans (row_sum_le_matRowSumNorm B i)

theorem realMatRowSumNorm_le_matRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    {B : Matrix M N ℝ} {A : Matrix M N (NonemptyInterval ℝ)}
    (h : ∀ i j, B i j ∈ A i j) : realMatRowSumNorm B ≤ matRowSumNorm A := by
  rw [realMatRowSumNorm_def]
  let g : M → NNReal := fun i ↦ ∑ j : N, (⟨|B i j|, abs_nonneg _⟩ : NNReal)
  have hsup : Finset.univ.sup g ≤ ⟨matRowSumNorm A, matRowSumNorm_nonneg A⟩ :=
    Finset.sup_le fun i _ ↦
      (sum_nnreal_le_iff (fun j ↦ |B i j|) (fun j ↦ abs_nonneg _) _
        (matRowSumNorm_nonneg A)).mpr
        ((Finset.sum_le_sum fun j _ ↦ abs_mem_le_norm (h i j)).trans (row_sum_le_matRowSumNorm A i))
  exact NNReal.coe_le_coe.mpr hsup

theorem matRowSumNorm_mul_le {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    (A : Matrix M N (NonemptyInterval ℝ)) (B : Matrix N O (NonemptyInterval ℝ)) :
    matRowSumNorm (matMul A B) ≤ matRowSumNorm A * matRowSumNorm B := by
  refine (matRowSumNorm_le_iff (mul_nonneg (matRowSumNorm_nonneg A)
    (matRowSumNorm_nonneg B))).mpr fun i ↦ ?_
  calc ∑ k : O, ‖matMul A B i k‖
      ≤ ∑ k : O, ∑ j : N, ‖A i j * B j k‖ :=
        Finset.sum_le_sum fun k _ ↦ norm_sum_le Finset.univ _
    _ ≤ ∑ k : O, ∑ j : N, ‖A i j‖ * ‖B j k‖ :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ norm_mul_le _ _
    _ = ∑ j : N, ‖A i j‖ * ∑ k : O, ‖B j k‖ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    _ ≤ ∑ j : N, ‖A i j‖ * matRowSumNorm B :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (row_sum_le_matRowSumNorm B j) (norm_nonneg _)
    _ = (∑ j : N, ‖A i j‖) * matRowSumNorm B := (Finset.sum_mul _ _ _).symm
    _ ≤ matRowSumNorm A * matRowSumNorm B :=
        mul_le_mul_of_nonneg_right (row_sum_le_matRowSumNorm A i) (matRowSumNorm_nonneg B)

theorem matColSumNorm_le_card_mul_matRowSumNorm {M N : Type*} [Fintype M] [Fintype N]
    (B : Matrix M N (NonemptyInterval ℝ)) :
    matColSumNorm B ≤ (Fintype.card M : ℝ) * matRowSumNorm B := by
  rw [matColSumNorm_def]
  refine (matRowSumNorm_le_iff (mul_nonneg (Nat.cast_nonneg _)
    (matRowSumNorm_nonneg B))).mpr fun j ↦ ?_
  calc ∑ i : M, ‖Bᵀ j i‖
      = ∑ i : M, ‖B i j‖ := rfl
    _ ≤ ∑ i : M, ∑ k : N, ‖B i k‖ := Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (B i k)) (Finset.mem_univ j)
    _ ≤ ∑ _i : M, matRowSumNorm B := Finset.sum_le_sum fun i _ ↦ row_sum_le_matRowSumNorm B i
    _ = (Fintype.card M : ℝ) * matRowSumNorm B := by simp [Finset.sum_const]

/-- Sharp matrix product width inequality using row-sum norm of `A` and column-sum norm of `B`. -/
theorem matWidth_mul_le {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    (A : Matrix M N (NonemptyInterval ℝ)) (B : Matrix N O (NonemptyInterval ℝ)) :
    matWidth (matMul A B) ≤ matRowSumNorm A * matWidth B + matColSumNorm B * matWidth A := by
  have hnonneg : 0 ≤ matRowSumNorm A * matWidth B + matColSumNorm B * matWidth A :=
    add_nonneg (mul_nonneg (matRowSumNorm_nonneg A) (matWidth_nonneg B))
      (mul_nonneg (matColSumNorm_nonneg B) (matWidth_nonneg A))
  refine (matWidth_le_iff hnonneg).mpr fun i k ↦ ?_
  calc (matMul A B i k).length
      = ∑ j : N, (A i j * B j k).length := by rw [matMul_apply, length_sum]
    _ ≤ ∑ j : N, (‖A i j‖ * (B j k).length + ‖B j k‖ * (A i j).length) :=
        Finset.sum_le_sum fun j _ ↦ length_mul_le _ _
    _ = (∑ j : N, ‖A i j‖ * (B j k).length) + ∑ j : N, ‖B j k‖ * (A i j).length :=
        Finset.sum_add_distrib
    _ ≤ (∑ j : N, ‖A i j‖ * matWidth B) + ∑ j : N, ‖B j k‖ * matWidth A :=
        add_le_add
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (length_entry_le_matWidth B j k) (norm_nonneg _))
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (length_entry_le_matWidth A i j) (norm_nonneg _))
    _ = (∑ j : N, ‖A i j‖) * matWidth B + (∑ j : N, ‖Bᵀ k j‖) * matWidth A := by
        rw [Finset.sum_mul, Finset.sum_mul]; rfl
    _ ≤ matRowSumNorm A * matWidth B + matColSumNorm B * matWidth A :=
        add_le_add
          (mul_le_mul_of_nonneg_right (row_sum_le_matRowSumNorm A i) (matWidth_nonneg B))
          (mul_le_mul_of_nonneg_right (row_sum_le_matRowSumNorm Bᵀ k) (matWidth_nonneg A))

theorem matWidth_mul_le_card {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    (A : Matrix M N (NonemptyInterval ℝ)) (B : Matrix N O (NonemptyInterval ℝ)) :
    matWidth (matMul A B) ≤
      matRowSumNorm A * matWidth B + (Fintype.card N : ℝ) * matRowSumNorm B * matWidth A :=
  (matWidth_mul_le A B).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (matColSumNorm_le_card_mul_matRowSumNorm B) (matWidth_nonneg A)))

theorem matWidth_pureMat_mul_le {M N O : Type*} [Fintype M] [Fintype N] [Fintype O]
    (W : Matrix M N ℝ) (B : Matrix N O (NonemptyInterval ℝ)) :
    matWidth (matMul (pureMat W) B) ≤ realMatRowSumNorm W * matWidth B := by
  have h := matWidth_mul_le (pureMat W) B
  rwa [matRowSumNorm_pureMat, matWidth_pureMat, mul_zero, add_zero] at h

theorem boxWidth_matMulVec_le {M N : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N (NonemptyInterval ℝ)) (v : N → NonemptyInterval ℝ) :
    boxWidth (matMulVec A v) ≤ matRowSumNorm A * boxWidth v + (∑ j : N, ‖v j‖) * matWidth A := by
  have hnonneg : 0 ≤ matRowSumNorm A * boxWidth v + (∑ j : N, ‖v j‖) * matWidth A :=
    add_nonneg (mul_nonneg (matRowSumNorm_nonneg A) (boxWidth_nonneg v))
      (mul_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg (v j)) (matWidth_nonneg A))
  refine (boxWidth_le_iff hnonneg).mpr fun i ↦ ?_
  calc (matMulVec A v i).length
      = ∑ j : N, (A i j * v j).length := by rw [matMulVec_apply, length_sum]
    _ ≤ ∑ j : N, (‖A i j‖ * (v j).length + ‖v j‖ * (A i j).length) :=
        Finset.sum_le_sum fun j _ ↦ length_mul_le _ _
    _ = (∑ j : N, ‖A i j‖ * (v j).length) + ∑ j : N, ‖v j‖ * (A i j).length :=
        Finset.sum_add_distrib
    _ ≤ (∑ j : N, ‖A i j‖ * boxWidth v) + ∑ j : N, ‖v j‖ * matWidth A :=
        add_le_add
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (length_apply_le_boxWidth v j) (norm_nonneg _))
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (length_entry_le_matWidth A i j) (norm_nonneg _))
    _ = (∑ j : N, ‖A i j‖) * boxWidth v + (∑ j : N, ‖v j‖) * matWidth A := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ matRowSumNorm A * boxWidth v + (∑ j : N, ‖v j‖) * matWidth A :=
        add_le_add (mul_le_mul_of_nonneg_right (row_sum_le_matRowSumNorm A i) (boxWidth_nonneg v))
          le_rfl

theorem boxWidth_pureMat_matMulVec_le {M N : Type*} [Fintype M] [Fintype N]
    (W : Matrix M N ℝ) (v : N → NonemptyInterval ℝ) :
    boxWidth (matMulVec (pureMat W) v) ≤ realMatRowSumNorm W * boxWidth v := by
  have h := boxWidth_matMulVec_le (pureMat W) v
  rwa [matRowSumNorm_pureMat, matWidth_pureMat, mul_zero, add_zero] at h

theorem matWidth_hadamard_le {M N : Type*} [Fintype M] [Fintype N]
    (A B : Matrix M N (NonemptyInterval ℝ)) :
    matWidth (matHadamard A B) ≤
      matRowSumNorm A * matWidth B + matRowSumNorm B * matWidth A := by
  have hnonneg : 0 ≤ matRowSumNorm A * matWidth B + matRowSumNorm B * matWidth A :=
    add_nonneg (mul_nonneg (matRowSumNorm_nonneg A) (matWidth_nonneg B))
      (mul_nonneg (matRowSumNorm_nonneg B) (matWidth_nonneg A))
  refine (matWidth_le_iff hnonneg).mpr fun i j ↦ ?_
  have hAi : ‖A i j‖ ≤ matRowSumNorm A :=
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (A i k)) (Finset.mem_univ j)).trans
      (row_sum_le_matRowSumNorm A i)
  have hBi : ‖B i j‖ ≤ matRowSumNorm B :=
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (B i k)) (Finset.mem_univ j)).trans
      (row_sum_le_matRowSumNorm B i)
  rw [matHadamard_apply]
  exact (length_mul_le (A i j) (B i j)).trans (add_le_add
    (mul_le_mul hAi (length_entry_le_matWidth B i j) (length_nonneg _) (matRowSumNorm_nonneg A))
    (mul_le_mul hBi (length_entry_le_matWidth A i j) (length_nonneg _) (matRowSumNorm_nonneg B)))

/-! ### Box Enclosures, Extensions, Moore's Theorem, and Box Hölder Continuity -/

/-- Inclusion monotonicity of an interval vector map on subboxes of `Ω`. -/
def IsBoxInclusionMonotonicOn {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) : Prop :=
  ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → F K' ≤ F K

lemma isBoxInclusionMonotonicOn_iff {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) :
    IsBoxInclusionMonotonicOn Ω F ↔
      ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → F K' ≤ F K := Iff.rfl

/-- Scalar inclusion monotonicity on subboxes of `Ω`. -/
def IsBoxInclusionMonotonicOn₁ {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → F K' ≤ F K

lemma isBoxInclusionMonotonicOn₁_iff {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    IsBoxInclusionMonotonicOn₁ Ω F ↔
      ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → F K' ≤ F K := Iff.rfl

/-- Interval enclosure of a vector map `φ` on subboxes of `Ω`. -/
def IsBoxIntervalEnclosure {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → (ι → ℝ))
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) : Prop :=
  IsBoxInclusionMonotonicOn Ω F ∧
    ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, ∀ j, φ x j ∈ F K j

lemma isBoxIntervalEnclosure_iff {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → (ι → ℝ))
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) :
    IsBoxIntervalEnclosure Ω φ F ↔
      IsBoxInclusionMonotonicOn Ω F ∧
        ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, ∀ j, φ x j ∈ F K j := Iff.rfl

/-- Interval enclosure of a scalar map `φ` on subboxes of `Ω`. -/
def IsBoxIntervalEnclosure₁ {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → ℝ) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  IsBoxInclusionMonotonicOn₁ Ω F ∧ ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, φ x ∈ F K

lemma isBoxIntervalEnclosure₁_iff {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → ℝ) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    IsBoxIntervalEnclosure₁ Ω φ F ↔
      IsBoxInclusionMonotonicOn₁ Ω F ∧ ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, φ x ∈ F K := Iff.rfl

/-- Interval enclosure of a matrix-valued map `φ` on subboxes of `Ω`. -/
def IsBoxMatEnclosure {d : ℕ} {M N : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → Matrix M N ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) : Prop :=
  (∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → ∀ i j, F K' i j ≤ F K i j) ∧
    ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, ∀ i j, φ x i j ∈ F K i j

lemma isBoxMatEnclosure_iff {d : ℕ} {M N : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → Matrix M N ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) :
    IsBoxMatEnclosure Ω φ F ↔
      (∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → ∀ i j, F K' i j ≤ F K i j) ∧
        ∀ K, K ≤ Ω → ∀ x ∈ boxSet K, ∀ i j, φ x i j ∈ F K i j := Iff.rfl

/-- Interval extension of a vector map `φ` agreeing on all singleton points of `Ω`. -/
def IsBoxIntervalExtension {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → (ι → ℝ))
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) : Prop :=
  ∀ x ∈ boxSet Ω, F (pureVec x) = pureVec (φ x)

lemma isBoxIntervalExtension_iff {d : ℕ} {ι : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → (ι → ℝ))
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) :
    IsBoxIntervalExtension Ω φ F ↔
      ∀ x ∈ boxSet Ω, F (pureVec x) = pureVec (φ x) := Iff.rfl

/-- Interval extension of a scalar map `φ` agreeing on all singleton points of `Ω`. -/
def IsBoxIntervalExtension₁ {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → ℝ) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  ∀ x ∈ boxSet Ω, F (pureVec x) = pure (φ x)

lemma isBoxIntervalExtension₁_iff {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → ℝ) (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) :
    IsBoxIntervalExtension₁ Ω φ F ↔
      ∀ x ∈ boxSet Ω, F (pureVec x) = pure (φ x) := Iff.rfl

/-- Interval extension of a matrix-valued map `φ` agreeing on all singleton points of `Ω`. -/
def IsBoxMatExtension {d : ℕ} {M N : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → Matrix M N ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) : Prop :=
  ∀ x ∈ boxSet Ω, F (pureVec x) = pureMat (φ x)

lemma isBoxMatExtension_iff {d : ℕ} {M N : Type*} (Ω : Fin d → NonemptyInterval ℝ)
    (φ : (Fin d → ℝ) → Matrix M N ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) :
    IsBoxMatExtension Ω φ F ↔
      ∀ x ∈ boxSet Ω, F (pureVec x) = pureMat (φ x) := Iff.rfl

/-- **Fundamental Theorem of Interval Analysis (Moore 1966)** for multivariate vector maps: every
inclusion-monotonic interval extension on `Ω` is an interval enclosure on `Ω`. -/
theorem isBoxIntervalEnclosure_of_extension_of_mono {d : ℕ} {ι : Type*}
    {Ω : Fin d → NonemptyInterval ℝ} {φ : (Fin d → ℝ) → (ι → ℝ)}
    {F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)}
    (hmono : IsBoxInclusionMonotonicOn Ω F) (hext : IsBoxIntervalExtension Ω φ F) :
    IsBoxIntervalEnclosure Ω φ F := by
  refine ⟨hmono, fun K hK x hx j ↦ ?_⟩
  have hpxK : pureVec x ≤ K := fun i ↦ ⟨(hx i).1, (hx i).2⟩
  have hpxΩ : pureVec x ≤ Ω := fun i ↦ (hpxK i).trans (hK i)
  have hxΩ : x ∈ boxSet Ω := boxSet_mono hK hx
  have hmem : φ x j ∈ F (pureVec x) j := by rw [hext x hxΩ]; exact mem_pure.mpr rfl
  exact coe_subset_coe.mpr (hmono (pureVec x) K hpxΩ hK hpxK j) hmem

/-- **Fundamental Theorem of Interval Analysis** for scalar-valued box maps. -/
theorem isBoxIntervalEnclosure₁_of_extension_of_mono {d : ℕ}
    {Ω : Fin d → NonemptyInterval ℝ} {φ : (Fin d → ℝ) → ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    (hmono : IsBoxInclusionMonotonicOn₁ Ω F) (hext : IsBoxIntervalExtension₁ Ω φ F) :
    IsBoxIntervalEnclosure₁ Ω φ F := by
  refine ⟨hmono, fun K hK x hx ↦ ?_⟩
  have hpxK : pureVec x ≤ K := fun i ↦ ⟨(hx i).1, (hx i).2⟩
  have hpxΩ : pureVec x ≤ Ω := fun i ↦ (hpxK i).trans (hK i)
  have hxΩ : x ∈ boxSet Ω := boxSet_mono hK hx
  have hmem : φ x ∈ F (pureVec x) := by rw [hext x hxΩ]; exact mem_pure.mpr rfl
  exact coe_subset_coe.mpr (hmono (pureVec x) K hpxΩ hK hpxK) hmem

/-- **Fundamental Theorem of Interval Analysis** for matrix-valued box maps. -/
theorem isBoxMatEnclosure_of_extension_of_mono {d : ℕ} {M N : Type*}
    {Ω : Fin d → NonemptyInterval ℝ} {φ : (Fin d → ℝ) → Matrix M N ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)}
    (hmono : ∀ K' K, K' ≤ Ω → K ≤ Ω → K' ≤ K → ∀ i j, F K' i j ≤ F K i j)
    (hext : IsBoxMatExtension Ω φ F) :
    IsBoxMatEnclosure Ω φ F := by
  refine ⟨hmono, fun K hK x hx i j ↦ ?_⟩
  have hpxK : pureVec x ≤ K := fun k ↦ ⟨(hx k).1, (hx k).2⟩
  have hpxΩ : pureVec x ≤ Ω := fun k ↦ (hpxK k).trans (hK k)
  have hxΩ : x ∈ boxSet Ω := boxSet_mono hK hx
  have hmem : φ x i j ∈ F (pureVec x) i j := by
    rw [hext x hxΩ, pureMat_apply]; exact mem_pure.mpr rfl
  exact coe_subset_coe.mpr (hmono (pureVec x) K hpxΩ hK hpxK i j) hmem

/-- Hölder continuity of an interval vector map on subboxes of `Ω`. -/
def IsBoxHolder {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) (C γ : ℝ) : Prop :=
  0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → boxWidth (F K) ≤ C * (boxWidth K) ^ γ

lemma isBoxHolder_iff {d : ℕ} {ι : Type*} [Fintype ι] (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → (ι → NonemptyInterval ℝ)) (C γ : ℝ) :
    IsBoxHolder Ω F C γ ↔
      0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → boxWidth (F K) ≤ C * (boxWidth K) ^ γ := Iff.rfl

/-- Hölder continuity of a scalar interval box map on subboxes of `Ω`. -/
def IsBoxHolder₁ {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) (C γ : ℝ) : Prop :=
  0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → (F K).length ≤ C * (boxWidth K) ^ γ

lemma isBoxHolder₁_iff {d : ℕ} (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ) (C γ : ℝ) :
    IsBoxHolder₁ Ω F C γ ↔
      0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → (F K).length ≤ C * (boxWidth K) ^ γ := Iff.rfl

/-- Hölder continuity of a matrix-valued interval box map on subboxes of `Ω`. -/
def IsBoxMatHolder {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) (C γ : ℝ) : Prop :=
  0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → matWidth (F K) ≤ C * (boxWidth K) ^ γ

lemma isBoxMatHolder_iff {d : ℕ} {M N : Type*} [Fintype M] [Fintype N]
    (Ω : Fin d → NonemptyInterval ℝ)
    (F : (Fin d → NonemptyInterval ℝ) → Matrix M N (NonemptyInterval ℝ)) (C γ : ℝ) :
    IsBoxMatHolder Ω F C γ ↔
      0 < C ∧ γ ∈ Ioc 0 1 ∧ ∀ K, K ≤ Ω → matWidth (F K) ≤ C * (boxWidth K) ^ γ := Iff.rfl

theorem IsBoxHolder₁.weaken_exp {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ γ' : ℝ}
    (hF : IsBoxHolder₁ Ω F C γ) (hγ'0 : 0 < γ') (hγ'le : γ' ≤ γ) :
    IsBoxHolder₁ Ω F (C * max (boxWidth Ω) 1 ^ (γ - γ')) γ' := by
  rcases hF with ⟨hC, ⟨_, hγ1⟩, hbound⟩
  have hmax : 0 < max (boxWidth Ω) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨mul_pos hC (Real.rpow_pos_of_pos hmax _), ⟨hγ'0, hγ'le.trans hγ1⟩, fun K hK ↦ ?_⟩
  have hKΩ : boxWidth K ≤ max (boxWidth Ω) 1 :=
    (boxWidth_mono hK).trans (le_max_left _ _)
  have hwK : (boxWidth K) ^ γ = (boxWidth K) ^ (γ - γ') * (boxWidth K) ^ γ' := by
    rcases eq_or_lt_of_le (boxWidth_nonneg K) with hw0 | hwpos
    · rw [← hw0, Real.zero_rpow (by linarith), Real.zero_rpow hγ'0.ne', mul_zero]
    · rw [← Real.rpow_add hwpos, sub_add_cancel]
  calc (F K).length ≤ C * (boxWidth K) ^ γ := hbound K hK
    _ = C * ((boxWidth K) ^ (γ - γ') * (boxWidth K) ^ γ') := by rw [hwK]
    _ ≤ C * (max (boxWidth Ω) 1 ^ (γ - γ') * (boxWidth K) ^ γ') := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (boxWidth_nonneg K) _)) hC.le
        exact Real.rpow_le_rpow (boxWidth_nonneg K) hKΩ (sub_nonneg.mpr hγ'le)
    _ = (C * max (boxWidth Ω) 1 ^ (γ - γ')) * (boxWidth K) ^ γ' := by ring

theorem IsBoxHolder₁.add {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F₁ F₂ : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C₁ C₂ γ₁ γ₂ : ℝ}
    (h1 : IsBoxHolder₁ Ω F₁ C₁ γ₁) (h2 : IsBoxHolder₁ Ω F₂ C₂ γ₂) :
    ∃ C > 0, IsBoxHolder₁ Ω (fun K ↦ F₁ K + F₂ K) C (min γ₁ γ₂) := by
  have hg0 : 0 < min γ₁ γ₂ := lt_min h1.2.1.1 h2.2.1.1
  have h1' := h1.weaken_exp hg0 (min_le_left _ _)
  have h2' := h2.weaken_exp hg0 (min_le_right _ _)
  refine ⟨_, add_pos h1'.1 h2'.1, add_pos h1'.1 h2'.1,
    ⟨hg0, (min_le_left _ _).trans h1.2.1.2⟩, fun K hK ↦ ?_⟩
  rw [length_add, add_mul]
  exact add_le_add (h1'.2.2 K hK) (h2'.2.2 K hK)

theorem IsBoxHolder₁.neg {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hF : IsBoxHolder₁ Ω F C γ) : IsBoxHolder₁ Ω (fun K ↦ -F K) C γ :=
  ⟨hF.1, hF.2.1, fun K hK ↦ by simpa [length_neg] using hF.2.2 K hK⟩

theorem IsBoxHolder₁.sub {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F₁ F₂ : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C₁ C₂ γ₁ γ₂ : ℝ}
    (h1 : IsBoxHolder₁ Ω F₁ C₁ γ₁) (h2 : IsBoxHolder₁ Ω F₂ C₂ γ₂) :
    ∃ C > 0, IsBoxHolder₁ Ω (fun K ↦ F₁ K - F₂ K) C (min γ₁ γ₂) := by
  obtain ⟨C, hCpos, hC⟩ := h1.add h2.neg
  refine ⟨C, hCpos, hC.1, hC.2.1, fun K hK ↦ ?_⟩
  simpa [length_sub, length_neg, length_add] using hC.2.2 K hK

theorem IsBoxHolder₁.mul {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F₁ F₂ : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C₁ C₂ γ₁ γ₂ : ℝ}
    (hm1 : IsBoxInclusionMonotonicOn₁ Ω F₁) (hm2 : IsBoxInclusionMonotonicOn₁ Ω F₂)
    (h1 : IsBoxHolder₁ Ω F₁ C₁ γ₁) (h2 : IsBoxHolder₁ Ω F₂ C₂ γ₂) :
    ∃ C > 0, IsBoxHolder₁ Ω (fun K ↦ F₁ K * F₂ K) C (min γ₁ γ₂) := by
  have hg0 : 0 < min γ₁ γ₂ := lt_min h1.2.1.1 h2.2.1.1
  have h1' := h1.weaken_exp hg0 (min_le_left _ _)
  have h2' := h2.weaken_exp hg0 (min_le_right _ _)
  set M₁ := ‖F₁ Ω‖ + 1
  set M₂ := ‖F₂ Ω‖ + 1
  have hM1 : 0 < M₁ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hM2 : 0 < M₂ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hmax : 0 < max (boxWidth Ω) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC1' : 0 < C₁ * max (boxWidth Ω) 1 ^ (γ₁ - min γ₁ γ₂) :=
    mul_pos h1.1 (Real.rpow_pos_of_pos hmax _)
  have hC2' : 0 < C₂ * max (boxWidth Ω) 1 ^ (γ₂ - min γ₁ γ₂) :=
    mul_pos h2.1 (Real.rpow_pos_of_pos hmax _)
  have hCpos : 0 < M₁ * (C₂ * max (boxWidth Ω) 1 ^ (γ₂ - min γ₁ γ₂)) +
      M₂ * (C₁ * max (boxWidth Ω) 1 ^ (γ₁ - min γ₁ γ₂)) :=
    add_pos (mul_pos hM1 hC2') (mul_pos hM2 hC1')
  refine ⟨_, hCpos, hCpos, ⟨hg0, (min_le_left _ _).trans h1.2.1.2⟩, fun K hK ↦ ?_⟩
  have hn1 : ‖F₁ K‖ ≤ M₁ := (norm_mono (hm1 K Ω hK le_rfl hK)).trans (by linarith)
  have hn2 : ‖F₂ K‖ ≤ M₂ := (norm_mono (hm2 K Ω hK le_rfl hK)).trans (by linarith)
  calc (F₁ K * F₂ K).length
      ≤ ‖F₁ K‖ * (F₂ K).length + ‖F₂ K‖ * (F₁ K).length := length_mul_le _ _
    _ ≤ M₁ * (C₂ * max (boxWidth Ω) 1 ^ (γ₂ - min γ₁ γ₂) * boxWidth K ^ min γ₁ γ₂) +
        M₂ * (C₁ * max (boxWidth Ω) 1 ^ (γ₁ - min γ₁ γ₂) * boxWidth K ^ min γ₁ γ₂) :=
        add_le_add (mul_le_mul hn1 (h2'.2.2 K hK) (length_nonneg _) hM1.le)
          (mul_le_mul hn2 (h1'.2.2 K hK) (length_nonneg _) hM2.le)
    _ = (M₁ * (C₂ * max (boxWidth Ω) 1 ^ (γ₂ - min γ₁ γ₂)) +
        M₂ * (C₁ * max (boxWidth Ω) 1 ^ (γ₁ - min γ₁ γ₂))) * boxWidth K ^ min γ₁ γ₂ := by ring

theorem IsBoxHolder₁.absRpowInterval {d : ℕ} {Ω : Fin d → NonemptyInterval ℝ}
    {F : (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ} {C γ : ℝ}
    (hm : IsBoxInclusionMonotonicOn₁ Ω F) (hF : IsBoxHolder₁ Ω F C γ)
    {p : ℝ} (hp : 1 ≤ p) :
    IsBoxHolder₁ Ω (fun K ↦ NonemptyInterval.absRpowInterval (F K) p (by linarith))
      (p * (‖F Ω‖ + 1) ^ (p - 1) * C) γ := by
  have hbase : 0 < ‖F Ω‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hpos : 0 < p * (‖F Ω‖ + 1) ^ (p - 1) * C :=
    mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hbase _)) hF.1
  refine ⟨hpos, hF.2.1, fun K hK ↦ ?_⟩
  have hn : ‖F K‖ ≤ ‖F Ω‖ + 1 :=
    (norm_mono (hm K Ω hK le_rfl hK)).trans (by linarith)
  have hpow : ‖F K‖ ^ (p - 1) ≤ (‖F Ω‖ + 1) ^ (p - 1) :=
    Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)
  calc (NonemptyInterval.absRpowInterval (F K) p (by linarith)).length
      ≤ p * ‖F K‖ ^ (p - 1) * (F K).length := length_absRpowInterval_le (F K) hp
    _ ≤ p * (‖F Ω‖ + 1) ^ (p - 1) * (C * boxWidth K ^ γ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow (by linarith)) (hF.2.2 K hK)
          (length_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg hbase.le _))
    _ = (p * (‖F Ω‖ + 1) ^ (p - 1) * C) * boxWidth K ^ γ := by ring

theorem IsBoxHolder₁.sum {d : ℕ} {α : Type*} (s : Finset α)
    {Ω : Fin d → NonemptyInterval ℝ}
    {F : α → (Fin d → NonemptyInterval ℝ) → NonemptyInterval ℝ}
    {C : α → ℝ} {γ : α → ℝ}
    (hs : s.Nonempty)
    (hF : ∀ a ∈ s, IsBoxHolder₁ Ω (F a) (C a) (γ a)) :
    ∃ C_sum > 0, IsBoxHolder₁ Ω (fun K ↦ ∑ a ∈ s, F a K) C_sum (s.inf' hs γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hsne : s.Nonempty
    · have haF := hF a (Finset.mem_insert_self a s)
      obtain ⟨Cs, hCspos, hCs⟩ := ih hsne fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
      have hadd := haF.add hCs
      rcases hadd with ⟨Ctot, hCtotpos, hCtot⟩
      have hmin : (γ a) ⊓ (s.inf' hsne γ) = min (γ a) (s.inf' hsne γ) :=
        le_antisymm (le_min inf_le_left inf_le_right) (le_inf (min_le_left _ _) (min_le_right _ _))
      have hinf : (insert a s).inf' hs γ = min (γ a) (s.inf' hsne γ) :=
        (Finset.inf'_insert (f := γ) hsne).trans hmin
      refine ⟨Ctot, hCtotpos, hCtot.1, ?_, fun K hK ↦ ?_⟩
      · rw [hinf]; exact hCtot.2.1
      · dsimp only
        rw [Finset.sum_insert ha, hinf]
        exact hCtot.2.2 K hK
    · rw [Finset.not_nonempty_iff_eq_empty] at hsne
      subst hsne
      have haF := hF a (Finset.mem_singleton_self a)
      refine ⟨C a, haF.1, haF.1, by simpa using haF.2.1, fun K hK ↦ ?_⟩
      simpa using haF.2.2 K hK

/-! ### Box Vertices and Convex Hull Identity -/

/-- The vertex of `K : Fin d → NonemptyInterval ℝ` selected by `b : Fin d → Bool`:
`(K i).fst` when `b i = false` and `(K i).snd` when `b i = true`. -/
@[expose] def boxVertex {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (b : Fin d → Bool) : Fin d → ℝ :=
  fun i ↦ if b i then (K i).snd else (K i).fst

lemma boxVertex_def {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (b : Fin d → Bool) :
    boxVertex K b = fun i ↦ if b i then (K i).snd else (K i).fst := rfl

@[simp, grind =]
lemma boxVertex_apply {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (b : Fin d → Bool) (i : Fin d) :
    boxVertex K b i = if b i then (K i).snd else (K i).fst := rfl

theorem boxVertex_mem_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) (b : Fin d → Bool) :
    boxVertex K b ∈ boxSet K := by
  intro i
  rw [boxVertex_apply]
  cases h : b i
  · exact ⟨le_rfl, (K i).fst_le_snd⟩
  · exact ⟨(K i).fst_le_snd, le_rfl⟩

/-- The set of all `2^d` vertices of the coordinate box `K`. -/
@[expose] def boxVertices {d : ℕ} (K : Fin d → NonemptyInterval ℝ) : Set (Fin d → ℝ) :=
  Set.range (boxVertex K)

lemma boxVertices_def {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    boxVertices K = Set.range (boxVertex K) := rfl

theorem boxVertices_subset_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    boxVertices K ⊆ boxSet K := by
  rintro x ⟨b, rfl⟩
  exact boxVertex_mem_boxSet K b

theorem convex_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) : Convex ℝ (boxSet K) :=
  fun _ hx _ hy _ _ ha hb hab i ↦
    convex_Icc (K i).fst (K i).snd (hx i) (hy i) ha hb hab

/-- Every coordinate box equals the convex hull of its `2^d` vertices. -/
theorem convexHull_boxVertices_eq_boxSet {d : ℕ} (K : Fin d → NonemptyInterval ℝ) :
    convexHull ℝ (boxVertices K) = boxSet K := by
  apply Set.Subset.antisymm
  · exact convexHull_min (boxVertices_subset_boxSet K) (convex_boxSet K)
  · intro x hx
    have hpi : ∀ i ∈ (Set.univ : Set (Fin d)),
        x i ∈ convexHull ℝ ({(K i).fst, (K i).snd} : Set ℝ) := by
      intro i _
      have hconv : convexHull ℝ ({(K i).fst, (K i).snd} : Set ℝ) = (K i : Set ℝ) :=
        (convexHull_pair (𝕜 := ℝ) (K i).fst (K i).snd).trans (segment_eq_Icc (K i).fst_le_snd)
      rw [hconv]
      exact hx i
    have hmem := mem_convexHull_pi (𝕜 := ℝ) hpi
    have hsub : ((Set.univ : Set (Fin d)).pi fun i ↦ ({(K i).fst, (K i).snd} : Set ℝ)) ⊆
        boxVertices K := by
      intro y hy
      classical
      let b : Fin d → Bool := fun i ↦ if y i = (K i).fst then false else true
      refine ⟨b, funext fun i ↦ ?_⟩
      have hyi := hy i (Set.mem_univ i)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hyi
      rcases hyi with hfst | hsnd
      · simp [b, hfst]
      · by_cases heq : y i = (K i).fst
        · simp [b, heq]
        · have hval : boxVertex K b i = (K i).snd := by simp [boxVertex_apply, b, heq]
          exact hval.trans hsnd.symm
    exact convexHull_mono hsub hmem

end NonemptyInterval
