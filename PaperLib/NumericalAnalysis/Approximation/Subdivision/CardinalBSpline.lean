module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Univariate Cardinal B-Splines, Two-Scale Refinability, and Polynomial Reproduction

This module develops the analytic, algebraic, and subdivision theory of univariate cardinal
B-splines $N_d$ of arbitrary degree $d \in \mathbb{N}$ on the uniform integer knot lattice
$\mathbb{Z}$:

1. **Recursive integral definition, centered box window, and binomial mask**:
   `PaperLib.BSpline.cardinal` defined by iterated unit-interval moving averages from
   $\chi_{[0, 1)}$, the even unit box window `PaperLib.BSpline.boxWindow`, and the binomial
   two-scale refinement mask `PaperLib.BSpline.cardinalMask`.
2. **Convolution recurrence, global integrability, regularity, and support**: identification of
   `PaperLib.BSpline.cardinal (d + 1)` as the real convolution
   `PaperLib.BSpline.cardinal d ⋆ PaperLib.BSpline.cardinal 0`, global $L^1(\mathbb{R})$
   integrability with unit integral $\int_{\mathbb{R}} N_d = 1$ for all $d \in \mathbb{N}$,
   continuity, derivative difference formula $N_{d+1}'(t) = N_d(t) - N_d(t - 1)$,
   $C^{d-1}(\mathbb{R})$ smoothness, and open interval support $(0, d + 1)$ for $d \ge 1$.
3. **Explicit low-degree formulas and Cox–de Boor bridge**: closed piecewise formulas for the hat
   spline $N_1$ (`PaperLib.BSpline.cardinal_one_eq`) and quadratic spline $N_2$
   (`PaperLib.BSpline.cardinal_two_eq`), and exact agreement with `BSpline.zBasis`
   (`PaperLib.BSpline.cardinal_eq_zBasis`) and `BSpline.basis`
   (`PaperLib.BSpline.cardinal_eq_basis`) on integer knots.
4. **Schoenberg–Curry truncated-power expansion, reflection symmetry, two-scale refinability, and
   polynomial reproduction**: alternating binomial truncated-power closed form
   (`PaperLib.BSpline.cardinal_eq_sum_truncPow`), symmetry $N_d(d + 1 - t) = N_d(t)$
   (`PaperLib.BSpline.cardinal_sub_symm`), finite and $\mathbb{Z}$-indexed two-scale refinement
   equations (`PaperLib.BSpline.cardinal_refinable`,
   `PaperLib.BSpline.cardinal_eq_tsum_cardinalMask`), constant reproduction
   $\sum_{i \in \mathbb{Z}} N_d(t - i) = 1$ (`PaperLib.BSpline.tsum_cardinal_sub_int`), linear
   reproduction $\sum_{i \in \mathbb{Z}} i\,N_d(t - i) = t - (d + 1)/2$ for $d \ge 1$
   (`PaperLib.BSpline.tsum_int_mul_cardinal_sub_int`), and the degree-$0$ sharpness
   counterexample (`PaperLib.BSpline.not_tsum_int_mul_cardinal_zero`).

## Main declarations

* `PaperLib.BSpline.cardinal`, `PaperLib.BSpline.boxWindow`,
  `PaperLib.BSpline.integral_boxWindow`, `PaperLib.BSpline.cardinalMask`,
  `PaperLib.BSpline.cardinalMask_of_nat`, `PaperLib.BSpline.cardinalMask_of_nat_div`,
  `PaperLib.BSpline.finite_support_cardinalMask`
* `PaperLib.BSpline.cardinal_one_eq`, `PaperLib.BSpline.cardinal_two_eq`
* `PaperLib.BSpline.cardinal_nonneg`, `PaperLib.BSpline.convolutionExistsAt_cardinal_zero`,
  `PaperLib.BSpline.convolutionExists_cardinal_zero`,
  `PaperLib.BSpline.convolution_cardinal_zero`, `PaperLib.BSpline.integrable_cardinal`,
  `PaperLib.BSpline.measurable_cardinal`, `PaperLib.BSpline.integral_cardinal`
* `PaperLib.BSpline.continuous_cardinal`, `PaperLib.BSpline.hasDerivAt_cardinal_succ`,
  `PaperLib.BSpline.deriv_cardinal_succ`, `PaperLib.BSpline.contDiff_cardinal`,
  `PaperLib.BSpline.cardinal_pos_iff`, `PaperLib.BSpline.cardinal_eq_zero_of_le_zero`,
  `PaperLib.BSpline.cardinal_eq_zero_of_ge`, `PaperLib.BSpline.support_cardinal`,
  `PaperLib.BSpline.support_cardinal_zero`
* `PaperLib.BSpline.cardinal_eq_zBasis`, `PaperLib.BSpline.cardinal_eq_basis`,
  `PaperLib.BSpline.basis_intCast_eq_cardinal_sub`, `PaperLib.BSpline.cardinal_le_one`
* `PaperLib.BSpline.cardinal_eq_sum_truncPow`, `PaperLib.BSpline.cardinal_sub_symm`,
  `PaperLib.BSpline.cardinal_refinable`, `PaperLib.BSpline.cardinal_eq_tsum_cardinalMask`
* `PaperLib.BSpline.tsum_cardinal_sub_int`, `PaperLib.BSpline.tsum_int_mul_cardinal_sub_int`,
  `PaperLib.BSpline.tsum_int_mul_cardinal_zero_three_fourths_ne`,
  `PaperLib.BSpline.not_tsum_int_mul_cardinal_zero`

## References

* I. J. Schoenberg, *Contributions to the problem of approximation of equidistant data by analytic
  functions. Part A. On the problem of smoothing or graduation. A first class of analytic
  approximation formulae*, Quart. Appl. Math. **4** (1946), 45--99.
* I. J. Schoenberg, *Cardinal Spline Interpolation*, SIAM, 1973.
* C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer, 1978.
* C. K. Chui and J. Z. Wang, *A Cardinal Spline Approach to Wavelets*, Proc. Amer. Math. Soc.
  **113** (1991), 785--793.
* A. S. Cavaretta, W. Dahmen, and C. A. Micchelli, *Stationary subdivision*, Mem. Amer. Math. Soc.
  **93** (1991), no. 453.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge Univ. Press, 2007.

All results are proved under standard Lean axioms.
* Sergio López-Ureña, *Activation functions enabling the addition of neurons and layers without
  altering outcomes*, arXiv:2410.12625 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.BSpline

open _root_.BSpline

/-! ### 1. Cardinal B-Splines, Centered Box Window, and Binomial Two-Scale Mask -/

/-- Univariate cardinal B-spline $N_d : \mathbb{R} \to \mathbb{R}$ of degree `d : ℕ` on the
integer knot lattice, defined recursively from $\chi_{[0, 1)}$ by unit-interval moving averages
$N_{d+1}(t) = \int_{t-1}^t N_d(s)\,ds$. -/
noncomputable def cardinal : ℕ → ℝ → ℝ
  | 0, t => if 0 ≤ t ∧ t < 1 then 1 else 0
  | d + 1, t => ∫ s in (t - 1)..t, cardinal d s

/-- Definitional formula for the degree-`0` cardinal B-spline. -/
theorem cardinal_zero_def : cardinal 0 = fun t ↦ if 0 ≤ t ∧ t < 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem cardinal_zero_apply (t : ℝ) : cardinal 0 t = if 0 ≤ t ∧ t < 1 then 1 else 0 := by rfl

/-- Definitional moving-average recurrence for `PaperLib.BSpline.cardinal (d + 1)`. -/
theorem cardinal_succ_def (d : ℕ) :
    cardinal (d + 1) = fun t ↦ ∫ s in (t - 1)..t, cardinal d s := by rfl

@[simp, grind =]
theorem cardinal_succ_apply (d : ℕ) (t : ℝ) :
    cardinal (d + 1) t = ∫ s in (t - 1)..t, cardinal d s := by rfl

private lemma cardinal_zero_eq_indicator :
    cardinal 0 = (Set.Ico (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) := by
  ext t
  simp [Set.indicator, Set.mem_Ico, cardinal_zero_apply]

/-- The support of the degree-`0` cardinal B-spline is the half-open unit interval `[0, 1)`. -/
@[simp]
theorem support_cardinal_zero : Function.support (cardinal 0) = Set.Ico (0 : ℝ) 1 := by
  ext t
  simp [Function.mem_support, cardinal_zero_apply]

/-- Centered unit box window $\chi_{(-1/2, 1/2)}(t)$, equal to `1` for `|t| < 1 / 2` and `0`
otherwise. -/
noncomputable def boxWindow (t : ℝ) : ℝ :=
  if |t| < 1 / 2 then 1 else 0

/-- Defining formula for `PaperLib.BSpline.boxWindow` at `t : ℝ`. -/
@[grind =]
theorem boxWindow_apply (t : ℝ) : boxWindow t = if |t| < 1 / 2 then 1 else 0 := by rfl

private lemma boxWindow_eq_indicator :
    boxWindow = (Set.Ioo (-1 / 2 : ℝ) (1 / 2)).indicator fun _ ↦ (1 : ℝ) := by
  ext t
  rw [boxWindow_apply, Set.indicator_apply]
  by_cases h1 : |t| < 1 / 2
  · have h2 : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
      ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : t ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := fun hm ↦
      h1 (abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩)
    rw [ite_eq_right h1, ite_eq_right h2]

/-- Even symmetry `boxWindow (-t) = boxWindow t` of the centered unit box window. -/
theorem boxWindow_even (t : ℝ) : boxWindow (-t) = boxWindow t := by
  simp [boxWindow_apply]

/-- Global nonnegativity of `PaperLib.BSpline.boxWindow`. -/
theorem boxWindow_nonneg (t : ℝ) : 0 ≤ boxWindow t := by
  rw [boxWindow_apply]
  split_ifs <;> norm_num

/-- Borel measurability of `PaperLib.BSpline.boxWindow`. -/
@[fun_prop]
theorem measurable_boxWindow : Measurable boxWindow := by
  rw [boxWindow_eq_indicator]
  exact measurable_const.indicator measurableSet_Ioo

/-- Global Lebesgue integrability of `PaperLib.BSpline.boxWindow` on `ℝ`. -/
@[fun_prop]
theorem integrable_boxWindow : MeasureTheory.Integrable boxWindow MeasureTheory.volume := by
  rw [boxWindow_eq_indicator, MeasureTheory.integrable_indicator_iff measurableSet_Ioo]
  exact MeasureTheory.integrableOn_const measure_Ioo_lt_top.ne

/-- Unit normalization $\int_{\mathbb{R}} \mathrm{boxWindow}(t)\,dt = 1$. -/
theorem integral_boxWindow : ∫ t : ℝ, boxWindow t = 1 := by
  rw [boxWindow_eq_indicator, MeasureTheory.integral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_const, Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
  norm_num

/-- Binomial two-scale refinement mask
$p_l^{[d]} = 2^{-d} \binom{d+1}{l}$ for `0 ≤ l ≤ d + 1` and `0` outside `{0, ..., d + 1}`. -/
noncomputable def cardinalMask (d : ℕ) (l : ℤ) : ℝ :=
  if 0 ≤ l ∧ l ≤ (d + 1 : ℤ) then (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l.toNat : ℝ) else 0

/-- Definitional formula for `PaperLib.BSpline.cardinalMask`. -/
theorem cardinalMask_def (d : ℕ) (l : ℤ) :
    cardinalMask d l =
      if 0 ≤ l ∧ l ≤ (d + 1 : ℤ) then (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l.toNat : ℝ)
      else 0 := by rfl

@[simp, grind =]
theorem cardinalMask_of_nat (d l : ℕ) (hl : l ≤ d + 1) :
    cardinalMask d (l : ℤ) = (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l : ℝ) := by
  have hcond : (0 : ℤ) ≤ (l : ℤ) ∧ (l : ℤ) ≤ (d + 1 : ℤ) := ⟨Int.natCast_nonneg l, by omega⟩
  rw [cardinalMask_def, ite_eq_left hcond, Int.toNat_natCast]

/-- Division form `((d + 1).choose l : ℝ) / 2 ^ d` of `PaperLib.BSpline.cardinalMask` on
`{0, ..., d + 1}`. -/
theorem cardinalMask_of_nat_div (d l : ℕ) (hl : l ≤ d + 1) :
    cardinalMask d (l : ℤ) = ((d + 1).choose l : ℝ) / (2 : ℝ) ^ d := by
  rw [cardinalMask_of_nat d l hl, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]

/-- Vanishing of `PaperLib.BSpline.cardinalMask d l` for negative indices `l < 0`. -/
theorem cardinalMask_eq_zero_of_lt_zero (d : ℕ) {l : ℤ} (hl : l < 0) : cardinalMask d l = 0 := by
  rw [cardinalMask_def, ite_eq_right]
  omega

/-- Vanishing of `PaperLib.BSpline.cardinalMask d l` for indices `l > d + 1`. -/
theorem cardinalMask_eq_zero_of_gt (d : ℕ) {l : ℤ} (hl : (d + 1 : ℤ) < l) :
    cardinalMask d l = 0 := by
  rw [cardinalMask_def, ite_eq_right]
  omega

/-- Finite support of the binomial two-scale mask `PaperLib.BSpline.cardinalMask d`. -/
theorem finite_support_cardinalMask (d : ℕ) : (Function.support (cardinalMask d)).Finite := by
  refine (Finset.Icc (0 : ℤ) (d + 1 : ℤ)).finite_toSet.subset fun l hl ↦ ?_
  rw [Function.mem_support] at hl
  rw [Finset.coe_Icc, Set.mem_Icc]
  by_contra hnot
  apply hl
  rw [cardinalMask_def, ite_eq_right hnot]

/-- Global nonnegativity of `PaperLib.BSpline.cardinalMask`. -/
theorem cardinalMask_nonneg (d : ℕ) (l : ℤ) : 0 ≤ cardinalMask d l := by
  rw [cardinalMask_def]
  split_ifs
  · positivity
  · exact le_rfl

/-! ### 2. Convolution Recurrence, Integrability, Regularity, and Support -/

/-- Global nonnegativity `0 ≤ cardinal d t` for all degrees `d : ℕ` and all `t : ℝ`. -/
theorem cardinal_nonneg (d : ℕ) (t : ℝ) : 0 ≤ cardinal d t := by
  induction d generalizing t with
  | zero =>
    rw [cardinal_zero_apply]
    split_ifs <;> norm_num
  | succ d ih =>
    rw [cardinal_succ_apply]
    exact intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ ih s

private lemma cardinal_mul_cardinal_zero_sub (d : ℕ) (t s : ℝ) :
    cardinal d s * cardinal 0 (t - s) = (Set.Ioc (t - 1) t).indicator (cardinal d) s := by
  rw [cardinal_zero_apply, Set.indicator_apply]
  by_cases hs : s ∈ Set.Ioc (t - 1) t
  · have hcond : 0 ≤ t - s ∧ t - s < 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [ite_eq_left hcond, ite_eq_left hs, mul_one]
  · have hcond : ¬ (0 ≤ t - s ∧ t - s < 1) := fun h ↦ hs ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [ite_eq_right hcond, ite_eq_right hs, mul_zero]

/-- **Convolution recurrence**: `PaperLib.BSpline.cardinal (d + 1)` is identically the real
convolution of `PaperLib.BSpline.cardinal d` with `PaperLib.BSpline.cardinal 0` with respect to
Lebesgue measure. -/
theorem convolution_cardinal_zero (d : ℕ) (t : ℝ) :
    MeasureTheory.convolution (cardinal d) (cardinal 0)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume t = cardinal (d + 1) t := by
  rw [MeasureTheory.convolution_mul]
  simp_rw [cardinal_mul_cardinal_zero_sub d t]
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t), cardinal_succ_apply]

/-- Global Lebesgue integrability of `PaperLib.BSpline.cardinal d` on `ℝ` for every `d : ℕ`. -/
@[fun_prop]
theorem integrable_cardinal (d : ℕ) :
    MeasureTheory.Integrable (cardinal d) MeasureTheory.volume := by
  have h0 : MeasureTheory.Integrable (cardinal 0) MeasureTheory.volume := by
    rw [cardinal_zero_eq_indicator, MeasureTheory.integrable_indicator_iff measurableSet_Ico]
    exact MeasureTheory.integrableOn_const measure_Ico_lt_top.ne
  induction d with
  | zero => exact h0
  | succ d ih =>
    have heq : cardinal (d + 1) = MeasureTheory.convolution (cardinal d) (cardinal 0)
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume :=
      funext fun t ↦ (convolution_cardinal_zero d t).symm
    rw [heq]
    exact ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) h0

/-- Interval integrability of `PaperLib.BSpline.cardinal d` on every `[a, b]` for all
`d : ℕ`. -/
theorem intervalIntegrable_cardinal (d : ℕ) (a b : ℝ) :
    IntervalIntegrable (cardinal d) MeasureTheory.volume a b :=
  (integrable_cardinal d).intervalIntegrable

/-- Pointwise existence of the convolution `cardinal d ⋆ cardinal 0` at every `t : ℝ` for all
`d : ℕ`. -/
theorem convolutionExistsAt_cardinal_zero (d : ℕ) (t : ℝ) :
    MeasureTheory.ConvolutionExistsAt (cardinal d) (cardinal 0) t
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume := by
  change MeasureTheory.Integrable (fun s ↦ cardinal d s * cardinal 0 (t - s)) MeasureTheory.volume
  simp_rw [cardinal_mul_cardinal_zero_sub d t]
  rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
  exact (integrable_cardinal d).integrableOn

/-- Global existence of the convolution `cardinal d ⋆ cardinal 0` on `ℝ` for all `d : ℕ`. -/
theorem convolutionExists_cardinal_zero (d : ℕ) :
    MeasureTheory.ConvolutionExists (cardinal d) (cardinal 0)
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume :=
  convolutionExistsAt_cardinal_zero d

/-- **Unit integral normalization**: $\int_{\mathbb{R}} N_d(t)\,dt = 1$ for every `d : ℕ`. -/
theorem integral_cardinal (d : ℕ) : ∫ t : ℝ, cardinal d t = 1 := by
  have h0_int : ∫ t : ℝ, cardinal 0 t = 1 := by
    rw [cardinal_zero_eq_indicator, MeasureTheory.integral_indicator measurableSet_Ico,
      MeasureTheory.setIntegral_const, Real.volume_real_Ico_of_le zero_le_one, smul_eq_mul]
    norm_num
  induction d with
  | zero => exact h0_int
  | succ d ih =>
    have heq : cardinal (d + 1) = MeasureTheory.convolution (cardinal d) (cardinal 0)
        (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume :=
      funext fun t ↦ (convolution_cardinal_zero d t).symm
    rw [heq, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_cardinal d) (integrable_cardinal 0), ih, h0_int]
    simp

private lemma cardinal_succ_eq_sub_primitive (d : ℕ) (t : ℝ) :
    cardinal (d + 1) t =
      (∫ s in (0 : ℝ)..t, cardinal d s) - (∫ s in (0 : ℝ)..(t - 1), cardinal d s) := by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cardinal d 0 (t - 1)) (intervalIntegrable_cardinal d (t - 1) t)
  rw [cardinal_succ_apply]
  linarith

/-- Continuity of `PaperLib.BSpline.cardinal d` on `ℝ` for every degree `1 ≤ d`. -/
@[fun_prop]
theorem continuous_cardinal {d : ℕ} (hd : 1 ≤ d) : Continuous (cardinal d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, cardinal k s) :=
    intervalIntegral.continuous_primitive (intervalIntegrable_cardinal k) 0
  rw [show cardinal (k + 1) =
      fun t ↦ (∫ s in (0 : ℝ)..t, cardinal k s) - (∫ s in (0 : ℝ)..(t - 1), cardinal k s)
    from funext (cardinal_succ_eq_sub_primitive k)]
  exact hprim.sub (hprim.comp (continuous_id.sub continuous_const))

/-- Borel measurability of `PaperLib.BSpline.cardinal d` on `ℝ` for every `d : ℕ`. -/
@[fun_prop]
theorem measurable_cardinal (d : ℕ) : Measurable (cardinal d) := by
  cases d with
  | zero =>
    rw [cardinal_zero_eq_indicator]
    exact measurable_const.indicator measurableSet_Ico
  | succ k =>
    exact (continuous_cardinal (Nat.succ_pos k)).measurable

/-- **Derivative difference formula**: for `1 ≤ d`, `PaperLib.BSpline.cardinal (d + 1)` is
differentiable everywhere on `ℝ` with derivative `cardinal d t - cardinal d (t - 1)`. -/
theorem hasDerivAt_cardinal_succ {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    HasDerivAt (cardinal (d + 1)) (cardinal d t - cardinal d (t - 1)) t := by
  have hcont : Continuous (cardinal d) := continuous_cardinal hd
  have hF_t := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hF_sub := ((hcont.integral_hasStrictDerivAt 0 (t - 1)).hasDerivAt).comp t
    ((hasDerivAt_id t).sub_const 1)
  rw [mul_one] at hF_sub
  exact (hF_t.sub hF_sub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ cardinal_succ_eq_sub_primitive d u)

/-- Pointwise `deriv` formula `deriv (cardinal (d + 1)) t = cardinal d t - cardinal d (t - 1)` for
`1 ≤ d`. -/
theorem deriv_cardinal_succ {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    deriv (cardinal (d + 1)) t = cardinal d t - cardinal d (t - 1) :=
  (hasDerivAt_cardinal_succ hd t).deriv

/-- **Smoothness of cardinal B-splines**: for `1 ≤ d`, `PaperLib.BSpline.cardinal d` is of class
$C^{d-1}$ on `ℝ`. -/
@[fun_prop]
theorem contDiff_cardinal {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ ((d - 1 : ℕ) : WithTop ℕ∞) (cardinal d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k with
  | zero =>
    rw [show (((0 + 1) - 1 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact continuous_cardinal le_rfl
  | succ k ih =>
    have hcast : (((k + 1 + 1) - 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ) : WithTop ℕ∞) + 1 := by
      rw [Nat.add_sub_cancel]
      exact_mod_cast Nat.cast_add_one (R := ℕ∞) k
    rw [hcast, contDiff_succ_iff_deriv]
    have ih' : ContDiff ℝ ((k : ℕ) : WithTop ℕ∞) (cardinal (k + 1)) := by
      simpa using ih
    refine ⟨fun t ↦ (hasDerivAt_cardinal_succ (Nat.succ_pos k) t).differentiableAt,
      fun htop ↦ absurd htop (WithTop.coe_ne_top (a := (k : ℕ∞))), ?_⟩
    rw [show deriv (cardinal (k + 1 + 1)) =
        fun t ↦ cardinal (k + 1) t - cardinal (k + 1) (t - 1)
      from funext (deriv_cardinal_succ (Nat.succ_pos k))]
    exact ih'.sub (ih'.comp (contDiff_id.sub contDiff_const))

/-- Vanishing of `PaperLib.BSpline.cardinal d t` for `t < 0` at every degree `d : ℕ`. -/
theorem cardinal_eq_zero_of_lt_zero (d : ℕ) {t : ℝ} (ht : t < 0) : cardinal d t = 0 := by
  induction d generalizing t with
  | zero =>
    rw [cardinal_zero_apply, ite_eq_right]
    intro h
    linarith [h.1]
  | succ d ih =>
    rw [cardinal_succ_apply, intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    exact ih (hs.2.trans ht)

/-- Vanishing of `PaperLib.BSpline.cardinal d t` for `t ≤ 0` whenever `1 ≤ d`. -/
theorem cardinal_eq_zero_of_le_zero {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ≤ 0) :
    cardinal d t = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [cardinal_succ_apply, intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  exact cardinal_eq_zero_of_lt_zero k (hs.2.trans_le ht)

private lemma cardinal_eq_zero_of_ge_all (d : ℕ) {t : ℝ} (ht : (d : ℝ) + 1 ≤ t) :
    cardinal d t = 0 := by
  induction d generalizing t with
  | zero =>
    rw [cardinal_zero_apply, ite_eq_right]
    intro h
    norm_num at ht
    linarith [h.2]
  | succ d ih =>
    rw [cardinal_succ_apply, intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t)]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    apply ih
    push_cast at ht
    linarith [hs.1]

/-- **Strict positivity on `(0, d + 1)`**: for `1 ≤ d`, `0 < cardinal d t` if and only if
`t ∈ Set.Ioo 0 (d + 1)`. -/
theorem cardinal_pos_iff {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    0 < cardinal d t ↔ t ∈ Set.Ioo (0 : ℝ) ((d : ℝ) + 1) := by
  constructor
  · intro hpos
    rw [Set.mem_Ioo]
    refine ⟨?_, ?_⟩
    · by_contra hle
      exact hpos.ne' (cardinal_eq_zero_of_le_zero hd (not_lt.mp hle))
    · by_contra hge
      exact hpos.ne' (cardinal_eq_zero_of_ge_all d (not_lt.mp hge))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
    clear hd
    induction k generalizing t with
    | zero =>
      intro ht
      rw [Set.mem_Ioo] at ht
      let a : ℝ := max (t - 1) 0
      let b : ℝ := min t 1
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, ht.1⟩, ⟨by norm_num at ht; linarith [ht.2], zero_lt_one⟩⟩
      have hta : t - 1 ≤ a := le_max_left _ _
      have hbt : b ≤ t := min_le_left _ _
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinal 0 (t - 1) a) (intervalIntegrable_cardinal 0 a b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinal 0 (t - 1) b) (intervalIntegrable_cardinal 0 b t)
      have h1 : 0 ≤ ∫ s in (t - 1)..a, cardinal 0 s :=
        intervalIntegral.integral_nonneg hta fun s _ ↦ cardinal_nonneg 0 s
      have h3 : 0 ≤ ∫ s in b..t, cardinal 0 s :=
        intervalIntegral.integral_nonneg hbt fun s _ ↦ cardinal_nonneg 0 s
      have h2 : 0 < ∫ s in a..b, cardinal 0 s := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (intervalIntegrable_cardinal 0 a b) (fun s hs ↦ ?_) hab
        rw [cardinal_zero_apply, ite_eq_left ⟨(le_max_right _ _).trans hs.1.le,
          hs.2.trans_le (min_le_right _ _)⟩]
        exact zero_lt_one
      rw [cardinal_succ_apply]
      linarith
    | succ k ih =>
      intro ht
      rw [Set.mem_Ioo] at ht
      let a : ℝ := max (t - 1) 0
      let b : ℝ := min t (((k + 1 : ℕ) : ℝ) + 1)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        refine ⟨⟨by linarith, ht.1⟩, ⟨?_, by positivity⟩⟩
        push_cast at ht ⊢
        linarith [ht.2]
      have hta : t - 1 ≤ a := le_max_left _ _
      have hbt : b ≤ t := min_le_left _ _
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinal (k + 1) (t - 1) a)
        (intervalIntegrable_cardinal (k + 1) a b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinal (k + 1) (t - 1) b)
        (intervalIntegrable_cardinal (k + 1) b t)
      have h1 : 0 ≤ ∫ s in (t - 1)..a, cardinal (k + 1) s :=
        intervalIntegral.integral_nonneg hta fun s _ ↦ cardinal_nonneg (k + 1) s
      have h3 : 0 ≤ ∫ s in b..t, cardinal (k + 1) s :=
        intervalIntegral.integral_nonneg hbt fun s _ ↦ cardinal_nonneg (k + 1) s
      have h2 : 0 < ∫ s in a..b, cardinal (k + 1) s := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (intervalIntegrable_cardinal (k + 1) a b) (fun s hs ↦ ?_) hab
        exact ih s ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
      rw [cardinal_succ_apply]
      linarith

/-- For `1 ≤ d`, the support of `PaperLib.BSpline.cardinal d` is the open interval
`(0, d + 1)`. -/
theorem support_cardinal {d : ℕ} (hd : 1 ≤ d) :
    Function.support (cardinal d) = Set.Ioo (0 : ℝ) ((d : ℝ) + 1) := by
  ext t
  rw [Function.mem_support, ← cardinal_pos_iff hd t]
  exact ⟨fun hne ↦ lt_of_le_of_ne (cardinal_nonneg d t) hne.symm, ne_of_gt⟩

/-- Vanishing of `PaperLib.BSpline.cardinal d t` for `(d : ℝ) + 1 ≤ t` whenever `1 ≤ d`. -/
theorem cardinal_eq_zero_of_ge {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : (d : ℝ) + 1 ≤ t) :
    cardinal d t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support (cardinal d) := hne
  rw [support_cardinal hd] at hmem
  linarith [hmem.2]

/-! ### 3. Explicit Low-Degree Formulas and Bridge to Cox–de Boor B-Splines -/

/-- **Degree-`1` hat spline formula**: $N_1(t) = \max(0, 1 - |t - 1|)$ for all `t : ℝ`. -/
theorem cardinal_one_eq (t : ℝ) : cardinal 1 t = max 0 (1 - |t - 1|) := by
  rw [cardinal_succ_apply, intervalIntegral.integral_of_le (by linarith : t - 1 ≤ t),
    cardinal_zero_eq_indicator, MeasureTheory.setIntegral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  let a : ℝ := max (t - 1) 0
  let b : ℝ := min t 1
  let S : Set ℝ := Set.Ioc (t - 1) t ∩ Set.Ico 0 1
  have hsub1 : Set.Ioo a b ⊆ S := fun s hs ↦
    ⟨⟨(le_max_left _ _).trans_lt hs.1, hs.2.le.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans hs.1.le, hs.2.trans_le (min_le_right _ _)⟩⟩
  have hsub2 : S ⊆ Set.Icc a b := fun s hs ↦
    ⟨max_le hs.1.1.le hs.2.1, le_min hs.1.2 hs.2.2.le⟩
  have hvol : MeasureTheory.volume.real S = max (b - a) 0 := by
    apply le_antisymm
    · exact (MeasureTheory.measureReal_mono hsub2 measure_Icc_lt_top.ne).trans_eq
        Real.volume_real_Icc
    · exact Real.volume_real_Ioo.symm.trans_le
        (MeasureTheory.measureReal_mono hsub1
          ((MeasureTheory.measure_mono hsub2).trans_lt measure_Icc_lt_top).ne)
  change MeasureTheory.volume.real S = max 0 (1 - |t - 1|)
  rw [hvol]
  change max (min t 1 - max (t - 1) 0) 0 = max 0 (1 - |t - 1|)
  rcases le_total t 0 with ht0 | _
  · have hmax_in : max (t - 1) 0 = 0 := max_eq_right (by linarith)
    rw [min_eq_left (ht0.trans zero_le_one), hmax_in, sub_zero, abs_of_nonpos (by linarith),
      max_eq_right ht0, max_eq_left (by linarith)]
  · rcases le_total t 1 with ht1 | ht1
    · have hmax_in : max (t - 1) 0 = 0 := max_eq_right (by linarith)
      rw [min_eq_left ht1, hmax_in, sub_zero, abs_of_nonpos (by linarith), max_comm]
      congr 1
      ring
    · have hmax_in : max (t - 1) 0 = t - 1 := max_eq_left (by linarith)
      rw [min_eq_right ht1, hmax_in, abs_of_nonneg (by linarith), max_comm]

private lemma zBasis_intCast_succ_index (d : ℕ) (i : ℤ) (t : ℝ) :
    zBasis (fun k : ℤ ↦ (k : ℝ)) d (i + 1) t =
      zBasis (fun k : ℤ ↦ (k : ℝ)) d i (t - 1) := by
  induction d generalizing i t with
  | zero =>
    simp only [zBasis_zero]
    have hcond : ((i + 1 - 1 : ℤ) : ℝ) ≤ t ∧ t < ((i + 1 : ℤ) : ℝ) ↔
        ((i - 1 : ℤ) : ℝ) ≤ t - 1 ∧ t - 1 < (i : ℝ) := by
      push_cast
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    simp_rw [hcond]
  | succ d ih =>
    rw [zBasis_succ, zBasis_succ, ih i t,
      show i + 1 + 1 = (i + 1) + 1 from rfl, ih (i + 1) t]
    push_cast
    congr 1 <;> congr 1 <;> ring

private lemma zBasisDeriv_intCast_one (d : ℕ) (t : ℝ) :
    zBasisDeriv (fun k : ℤ ↦ (k : ℝ)) d 1 t =
      zBasis (fun k : ℤ ↦ (k : ℝ)) d 1 t -
        zBasis (fun k : ℤ ↦ (k : ℝ)) d 1 (t - 1) := by
  rw [zBasisDeriv_apply, show (1 : ℤ) + 1 = 1 + 1 from rfl, zBasis_intCast_succ_index]
  have hd : ((d : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  have hden2 : (1 : ℝ) + (d : ℝ) + 1 - 1 = (d : ℝ) + 1 := by ring
  rw [show (1 : ℝ) + (d : ℝ) - 0 = (d : ℝ) + 1 by ring, hden2, div_self hd, one_mul, one_mul]

/-- **Bridge to `BSpline.zBasis`**: the degree-`d` cardinal B-spline agrees everywhere on `ℝ` with
the `ℤ`-indexed Cox–de Boor B-spline `BSpline.zBasis (fun i : ℤ ↦ (i : ℝ)) d 1`. -/
theorem cardinal_eq_zBasis (d : ℕ) (t : ℝ) :
    cardinal d t = zBasis (fun i : ℤ ↦ (i : ℝ)) d 1 t := by
  induction d generalizing t with
  | zero =>
    simp [cardinal_zero_apply, zBasis_zero]
  | succ d ih =>
    cases d with
    | zero =>
      rw [cardinal_one_eq, zBasis_succ, zBasis_intCast_succ_index, ← ih t, ← ih (t - 1),
        cardinal_zero_apply, cardinal_zero_apply]
      push_cast
      rcases lt_or_ge t 0 with ht0 | ht0
      · have hcond1 : ¬ (0 ≤ t ∧ t < 1) := fun h ↦ not_le_of_gt ht0 h.1
        have hcond2 : ¬ (0 ≤ t - 1 ∧ t - 1 < 1) := fun h ↦ by linarith [h.1]
        rw [ite_eq_right hcond1, ite_eq_right hcond2, abs_of_neg (by linarith),
          max_eq_left (by linarith)]
        ring
      · rcases lt_or_ge t 1 with ht1 | ht1
        · have hcond2 : ¬ (0 ≤ t - 1 ∧ t - 1 < 1) := fun h ↦ by linarith [h.1]
          rw [ite_eq_left ⟨ht0, ht1⟩, ite_eq_right hcond2, abs_of_nonpos (by linarith),
            max_eq_right (by linarith)]
          ring
        · rcases lt_or_ge t 2 with ht2 | ht2
          · have hcond1 : ¬ (0 ≤ t ∧ t < 1) := fun h ↦ not_lt_of_ge ht1 h.2
            rw [ite_eq_right hcond1, ite_eq_left ⟨by linarith, by linarith⟩,
              abs_of_nonneg (by linarith), max_eq_right (by linarith)]
            ring
          · have hcond1 : ¬ (0 ≤ t ∧ t < 1) := fun h ↦ by linarith [h.2]
            have hcond2 : ¬ (0 ≤ t - 1 ∧ t - 1 < 1) := fun h ↦ by linarith [h.2]
            rw [ite_eq_right hcond1, ite_eq_right hcond2, abs_of_nonneg (by linarith),
              max_eq_left (by linarith)]
            ring
    | succ k =>
      let κ : ℤ → ℝ := fun i : ℤ ↦ (i : ℝ)
      have hd1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hcont_z : Continuous (zBasis κ (k + 2) 1) := by
        have hfun : zBasis κ (k + 2) 1 = fun x ↦
            ((x - κ (1 - 1)) / (κ (1 + ((k + 1 : ℕ) : ℤ)) - κ (1 - 1))) * cardinal (k + 1) x +
              ((κ (1 + ((k + 1 : ℕ) : ℤ) + 1) - x) /
                (κ (1 + ((k + 1 : ℕ) : ℤ) + 1) - κ 1)) * cardinal (k + 1) (x - 1) := by
          ext x
          rw [zBasis_succ, ← ih x, show (1 : ℤ) + 1 = 1 + 1 from rfl,
            zBasis_intCast_succ_index, ← ih (x - 1)]
        rw [hfun]
        have hc := continuous_cardinal hd1
        exact (((continuous_id.sub continuous_const).div_const _).mul hc).add
          (((continuous_const.sub continuous_id).div_const _).mul
            (hc.comp (continuous_id.sub continuous_const)))
      let g : ℝ → ℝ := cardinal (k + 2) - zBasis κ (k + 2) 1
      have hg_cont : Continuous g := (continuous_cardinal (by omega)).sub hcont_z
      have hg_deriv : ∀ x : ℝ, HasDerivWithinAt g 0 (Set.Ioi x) x := fun x ↦ by
        have h1 : HasDerivWithinAt (cardinal (k + 2))
            (cardinal (k + 1) x - cardinal (k + 1) (x - 1)) (Set.Ioi x) x :=
          (hasDerivAt_cardinal_succ hd1 x).hasDerivWithinAt
        have h2 : HasDerivWithinAt (zBasis κ (k + 2) 1)
            (cardinal (k + 1) x - cardinal (k + 1) (x - 1)) (Set.Ioi x) x := by
          have hz := (hasDerivWithinAt_Ici_zBasis_succ isKnotVector_intCast.monotone
            (k + 1) 1 x).mono Set.Ioi_subset_Ici_self
          rwa [zBasisDeriv_intCast_one, ← ih x, ← ih (x - 1)] at hz
        have hsub := h1.sub h2
        rw [sub_self] at hsub
        exact hsub
      have hg_int := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        hg_cont.continuousOn (fun x _ ↦ hg_deriv x) IntervalIntegrable.zero (a := -1) (b := t)
      rw [intervalIntegral.integral_zero] at hg_int
      have hg_neg1 : g (-1) = 0 := by
        dsimp only [g, Pi.sub_apply]
        rw [cardinal_eq_zero_of_le_zero (by omega) (by norm_num),
          zBasis_eq_zero_of_lt_left isKnotVector_intCast.monotone (k + 2) 1 (by simp),
          sub_zero]
      have hgt : g t = 0 := by linarith
      exact sub_eq_zero.mp hgt

/-- **Bridge to `BSpline.basis`**: the degree-`d` cardinal B-spline agrees everywhere on `ℝ` with
the `ℕ`-indexed Cox–de Boor B-spline `BSpline.basis (fun i : ℕ ↦ (i : ℝ)) d 0`. -/
theorem cardinal_eq_basis (d : ℕ) (t : ℝ) :
    cardinal d t = basis (fun i : ℕ ↦ (i : ℝ)) d 0 t := by
  rw [cardinal_eq_zBasis]
  have h := zBasis_eq_basis_shift (fun i : ℤ ↦ (i : ℝ)) 1 d 0 t
  simpa using h

/-- **General shifted Cox–de Boor bridge**: for all `d i : ℕ` and `t : ℝ`, the `ℕ`-indexed
Cox–de Boor B-spline `BSpline.basis (fun j : ℕ ↦ (j : ℝ)) d i t` equals `cardinal d (t - i)`. -/
theorem basis_intCast_eq_cardinal_sub (d i : ℕ) (t : ℝ) :
    basis (fun j : ℕ ↦ (j : ℝ)) d i t = cardinal d (t - (i : ℝ)) := by
  have hz : zBasis (fun k : ℤ ↦ (k : ℝ)) d (1 + (i : ℤ)) t =
      basis (fun j : ℕ ↦ (j : ℝ)) d i t := by
    simpa using zBasis_eq_basis_shift (fun k : ℤ ↦ (k : ℝ)) 1 d i t
  rw [← hz]
  clear hz
  induction i generalizing t with
  | zero => simp [cardinal_eq_zBasis]
  | succ n ih =>
    rw [show (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (1 + (n : ℤ)) + 1 by push_cast; ring,
      zBasis_intCast_succ_index, ih (t - 1), Nat.cast_add, Nat.cast_one, sub_sub,
      add_comm (1 : ℝ) (n : ℝ)]

/-- Global upper bound `cardinal d t ≤ 1` for all `d : ℕ` and `t : ℝ`. -/
theorem cardinal_le_one (d : ℕ) (t : ℝ) : cardinal d t ≤ 1 := by
  rw [cardinal_eq_zBasis]
  exact zBasis_le_one isKnotVector_intCast.monotone d 1 t

/-- Cox–de Boor algebraic recurrence for `PaperLib.BSpline.cardinal (d + 1)`. -/
theorem cardinal_succ_eq_coxDeBoor (d : ℕ) (t : ℝ) :
    cardinal (d + 1) t =
      (t / ((d : ℝ) + 1)) * cardinal d t +
        (((d : ℝ) + 2 - t) / ((d : ℝ) + 1)) * cardinal d (t - 1) := by
  rw [cardinal_eq_zBasis, zBasis_succ, show (1 : ℤ) + 1 = 1 + 1 from rfl,
    zBasis_intCast_succ_index, ← cardinal_eq_zBasis d t, ← cardinal_eq_zBasis d (t - 1)]
  push_cast
  congr 1 <;> congr 1 <;> ring

/-- **Degree-`2` quadratic cardinal B-spline closed form** on the three knot spans `(0, 1]`,
`(1, 2]`, and `(2, 3]`. -/
theorem cardinal_two_eq (t : ℝ) :
    cardinal 2 t =
      if 0 < t ∧ t ≤ 1 then t ^ 2 / 2
      else if 1 < t ∧ t ≤ 2 then 3 / 4 - (t - 3 / 2) ^ 2
      else if 2 < t ∧ t ≤ 3 then (3 - t) ^ 2 / 2
      else 0 := by
  rw [cardinal_succ_eq_coxDeBoor 1 t, cardinal_one_eq t, cardinal_one_eq (t - 1),
    show t - 1 - 1 = t - 2 by ring]
  push_cast
  rcases le_or_gt t 0 with ht0 | ht0
  · have h1 : ¬ (0 < t ∧ t ≤ 1) := fun h ↦ not_lt_of_ge ht0 h.1
    have h2 : ¬ (1 < t ∧ t ≤ 2) := fun h ↦ by linarith [h.1]
    have h3 : ¬ (2 < t ∧ t ≤ 3) := fun h ↦ by linarith [h.1]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [ite_eq_left ⟨ht0, ht1⟩, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · have h1 : ¬ (0 < t ∧ t ≤ 1) := fun h ↦ not_le_of_gt ht1 h.2
      rcases le_or_gt t 2 with ht2 | ht2
      · rw [ite_eq_right h1, ite_eq_left ⟨ht1, ht2⟩, abs_of_nonneg (by linarith),
          abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have h2 : ¬ (1 < t ∧ t ≤ 2) := fun h ↦ not_le_of_gt ht2 h.2
        rcases le_or_gt t 3 with ht3 | ht3
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨ht2, ht3⟩,
            abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
            max_eq_left (by linarith), max_eq_right (by linarith)]
          ring
        · have h3 : ¬ (2 < t ∧ t ≤ 3) := fun h ↦ not_le_of_gt ht3 h.2
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
          ring

/-! ### 4. Truncated-Power Expansion, Symmetry, and Two-Scale Refinability -/

private lemma sum_range_choose_pair (n : ℕ) (b : ℕ → ℝ) :
    ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (b l + b (l + 1)) =
      ∑ l ∈ Finset.range (n + 2), ((n + 1).choose l : ℝ) * b l := by
  have hsplit :
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * (b l + b (l + 1)) =
        (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * b l) +
          (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * b (l + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ mul_add _ _ _
  rw [hsplit, Finset.sum_range_succ' (fun l ↦ ((n + 1).choose l : ℝ) * b l) (n + 1),
    Finset.sum_range_succ' (fun l ↦ (n.choose l : ℝ) * b l) n]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hpad : ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * b (k + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * b (k + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
  rw [hpad]
  have hcomb :
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * b (k + 1)) +
        (∑ l ∈ Finset.range (n + 1), (n.choose l : ℝ) * b (l + 1)) =
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * b (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  linarith

private lemma hasDerivAt_truncPow_succ {d : ℕ} (hd : 1 ≤ d) (c s : ℝ) (hne : s ≠ c) :
    HasDerivAt (fun u ↦ max (u - c) 0 ^ (d + 1) / ((d : ℝ) + 1)) (max (s - c) 0 ^ d) s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hzero : max (s - c) 0 ^ d = 0 := by
      rw [max_eq_right (by linarith), zero_pow (by omega)]
    rw [hzero]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with u hu
    rw [max_eq_right (by linarith [Set.mem_Iio.mp hu]), zero_pow (by positivity), zero_div]
  · have hmax : max (s - c) 0 = s - c := max_eq_left (by linarith)
    rw [hmax]
    have hd_pos : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hlin : HasDerivAt (fun u ↦ u - c) 1 s := (hasDerivAt_id s).sub_const c
    have hpow := (hlin.pow (d + 1)).div_const ((d : ℝ) + 1)
    have hpow' : HasDerivAt (fun u ↦ (u - c) ^ (d + 1) / ((d : ℝ) + 1)) ((s - c) ^ d) s := by
      convert hpow using 1
      rw [Nat.add_sub_cancel, mul_one]
      push_cast
      field_simp
    refine hpow'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with u hu
    rw [max_eq_left (by linarith [Set.mem_Ioi.mp hu])]

private lemma integral_truncPow {d : ℕ} (hd : 1 ≤ d) (c a b : ℝ) (hab : a ≤ b) :
    ∫ s in a..b, max (s - c) 0 ^ d =
      (max (b - c) 0 ^ (d + 1) - max (a - c) 0 ^ (d + 1)) / ((d : ℝ) + 1) := by
  let F : ℝ → ℝ := fun u ↦ max (u - c) 0 ^ (d + 1) / ((d : ℝ) + 1)
  have hF_cont : Continuous F :=
    ((((continuous_id.sub continuous_const).max continuous_const).pow (d + 1)).div_const _)
  have hf_cont : Continuous (fun s ↦ max (s - c) 0 ^ d) :=
    (((continuous_id.sub continuous_const).max continuous_const).pow d)
  have step : ∀ p q : ℝ, p ≤ q → c ∉ Set.Ioo p q →
      ∫ s in p..q, max (s - c) 0 ^ d = F q - F p := fun p q hpq hc ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq hF_cont.continuousOn
      (fun s hs ↦ hasDerivAt_truncPow_succ hd c s (fun heq ↦ hc (heq ▸ hs)))
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) p q)
  suffices ∫ s in a..b, max (s - c) 0 ^ d = F b - F a by
    rw [this]
    dsimp only [F]
    ring
  by_cases hc : c ∈ Set.Ioo a b
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) a c)
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) c b)
    rw [← hsplit, step a c hc.1.le (fun h ↦ lt_irrefl c h.2),
      step c b hc.2.le (fun h ↦ lt_irrefl c h.1)]
    ring
  · exact step a b hab hc

/-- **Schoenberg–Curry truncated-power closed form**: for `1 ≤ d` and `t : ℝ`,
$$N_d(t) = \sum_{l=0}^{d+1} \frac{(-1)^l}{d!} \binom{d+1}{l} \max(t - l, 0)^d.$$ -/
theorem cardinal_eq_sum_truncPow {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    cardinal d t =
      ∑ l ∈ Finset.range (d + 2),
        ((-1 : ℝ) ^ l / (d.factorial : ℝ)) * ((d + 1).choose l : ℝ) * max (t - (l : ℝ)) 0 ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing t with
  | zero =>
    rw [cardinal_one_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one, zero_add]
    norm_num
    rcases le_total t 0 with ht0 | ht0
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), max_eq_right ht0,
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_total t 1 with ht1 | ht1
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left ht0,
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rcases le_total t 2 with ht2 | ht2
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith),
            max_eq_left (zero_le_one.trans ht1), max_eq_left (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    rw [cardinal_succ_apply]
    simp_rw [ih]
    rw [intervalIntegral.integral_finsetSum fun l _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _]
    have hterms : ∀ l ∈ Finset.range (k + 1 + 2),
        (∫ s in (t - 1)..t,
          ((-1 : ℝ) ^ l / ((k + 1).factorial : ℝ)) * (((k + 1) + 1).choose l : ℝ) *
            max (s - (l : ℝ)) 0 ^ (k + 1)) =
          (1 / ((k + 1 + 1).factorial : ℝ)) *
            ((((k + 1) + 1).choose l : ℝ) *
              ((-1 : ℝ) ^ l * max (t - (l : ℝ)) 0 ^ (k + 1 + 1) +
                (-1 : ℝ) ^ (l + 1) * max (t - ((l + 1 : ℕ) : ℝ)) 0 ^ (k + 1 + 1))) := by
      intro l _
      rw [intervalIntegral.integral_const_mul,
        integral_truncPow hk1 (l : ℝ) (t - 1) t (by linarith),
        show t - 1 - (l : ℝ) = t - (((l + 1 : ℕ) : ℝ)) by push_cast; ring,
        Nat.factorial_succ (k + 1)]
      have hfac : (((k + 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
      ring
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum,
      sum_range_choose_pair (k + 1 + 1)
        (fun l ↦ (-1 : ℝ) ^ l * max (t - (l : ℝ)) 0 ^ (k + 1 + 1)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- **Reflection symmetry**: $N_d(d + 1 - t) = N_d(t)$ for all `1 ≤ d` and `t : ℝ`. -/
theorem cardinal_sub_symm {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    cardinal d ((d : ℝ) + 1 - t) = cardinal d t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing t with
  | zero =>
    rw [cardinal_one_eq, cardinal_one_eq]
    push_cast
    rw [show (1 : ℝ) + 1 - t - 1 = 1 - t by ring, abs_sub_comm]
  | succ k ih =>
    rw [cardinal_succ_apply, cardinal_succ_apply]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := t - 1) (b := t)
      (cardinal (k + 1)) (((k + 1 : ℕ) : ℝ) + 1)
    have hsub1 : ((k + 1 : ℕ) : ℝ) + 1 - t = (((k + 1 + 1 : ℕ) : ℝ) + 1 - t) - 1 := by
      push_cast; ring
    have hsub2 : ((k + 1 : ℕ) : ℝ) + 1 - (t - 1) = ((k + 1 + 1 : ℕ) : ℝ) + 1 - t := by
      push_cast; ring
    rw [← hsub1, ← hsub2, ← hcomp]
    exact intervalIntegral.integral_congr fun s _ ↦ ih s

/-- **Two-scale refinement equation (finite form)**: for every `d : ℕ` and `t : ℝ`,
$$N_d(t) = \sum_{l=0}^{d+1} 2^{-d} \binom{d+1}{l} N_d(2t - l).$$ -/
theorem cardinal_refinable (d : ℕ) (t : ℝ) :
    cardinal d t =
      ∑ l ∈ Finset.range (d + 2),
        (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l : ℝ) * cardinal d (2 * t - (l : ℝ)) := by
  induction d generalizing t with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.choose_self, Nat.cast_zero, Nat.cast_one, sub_zero, zero_add, cardinal_zero_apply]
    norm_num
    rcases lt_or_ge t 0 with ht0 | ht0
    · split_ifs <;> simp_all <;> linarith
    · rcases lt_or_ge t (1 / 2) with hth | hth
      · split_ifs <;> simp_all <;> linarith
      · rcases lt_or_ge t 1 with ht1 | ht1
        · split_ifs <;> simp_all <;> linarith
        · split_ifs <;> simp_all <;> linarith
  | succ d ih =>
    have hint_scaled : ∀ l : ℕ, IntervalIntegrable
        (fun s ↦ (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l : ℝ) * cardinal d (2 * s - (l : ℝ)))
        MeasureTheory.volume (t - 1) t := fun l ↦ by
      have hcomp : MeasureTheory.Integrable (fun s ↦ cardinal d (2 * s - (l : ℝ)))
          MeasureTheory.volume :=
        ((integrable_cardinal d).comp_sub_right (l : ℝ)).comp_mul_left' two_ne_zero
      exact (hcomp.const_mul _).intervalIntegrable
    have hcongr : (∫ s in (t - 1)..t, cardinal d s) =
        ∫ s in (t - 1)..t, ∑ l ∈ Finset.range (d + 2),
          (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l : ℝ) * cardinal d (2 * s - (l : ℝ)) :=
      intervalIntegral.integral_congr fun s _ ↦ ih s
    rw [cardinal_succ_apply, hcongr,
      intervalIntegral.integral_finsetSum fun l _ ↦ hint_scaled l]
    have hterms : ∀ l ∈ Finset.range (d + 2),
        (∫ s in (t - 1)..t,
          (2 : ℝ) ^ (-(d : ℤ)) * ((d + 1).choose l : ℝ) * cardinal d (2 * s - (l : ℝ))) =
          (2 : ℝ) ^ (-((d + 1 : ℕ) : ℤ)) *
            (((d + 1).choose l : ℝ) *
              (cardinal (d + 1) (2 * t - (l : ℝ)) +
                cardinal (d + 1) (2 * t - ((l + 1 : ℕ) : ℝ)))) := by
      intro l _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_sub (f := cardinal d) two_ne_zero (l : ℝ),
        smul_eq_mul]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_cardinal d (2 * (t - 1) - (l : ℝ)) (2 * t - (l : ℝ) - 1))
        (intervalIntegrable_cardinal d (2 * t - (l : ℝ) - 1) (2 * t - (l : ℝ)))
      have heq1 : 2 * (t - 1) - (l : ℝ) = (2 * t - ((l + 1 : ℕ) : ℝ)) - 1 := by push_cast; ring
      have heq2 : 2 * t - (l : ℝ) - 1 = 2 * t - ((l + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [← hadj, heq1, cardinal_succ_apply,
        show (∫ x in (2 * t - ((l + 1 : ℕ) : ℝ) - 1)..(2 * t - (l : ℝ) - 1), cardinal d x) =
          cardinal (d + 1) (2 * t - ((l + 1 : ℕ) : ℝ)) by rw [heq2, cardinal_succ_apply],
        show (-((d + 1 : ℕ) : ℤ)) = -(d : ℤ) - 1 by omega, zpow_sub₀ two_ne_zero, zpow_one]
      ring
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum,
      sum_range_choose_pair (d + 1) (fun l ↦ cardinal (d + 1) (2 * t - (l : ℝ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Summability of the `ℤ`-indexed two-scale refinement series at every `d : ℕ` and `t : ℝ`. -/
theorem summable_cardinalMask_mul_cardinal (d : ℕ) (t : ℝ) :
    Summable (fun l : ℤ ↦ cardinalMask d l * cardinal d (2 * t - (l : ℝ))) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) (d + 1 : ℤ)) fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hz : cardinalMask d l = 0 := by rw [cardinalMask_def, ite_eq_right hl]
  rw [hz, zero_mul]

/-- **Two-scale refinement equation (`ℤ`-series form)**: for every `d : ℕ` and `t : ℝ`,
$$N_d(t) = \sum_{l \in \mathbb{Z}} p_l^{[d]} N_d(2t - l).$$ -/
theorem cardinal_eq_tsum_cardinalMask (d : ℕ) (t : ℝ) :
    cardinal d t = ∑' l : ℤ, cardinalMask d l * cardinal d (2 * t - (l : ℝ)) := by
  let S : Finset ℤ := (Finset.range (d + 2)).map ⟨Nat.cast, Nat.cast_injective⟩
  have htsum : (∑' l : ℤ, cardinalMask d l * cardinal d (2 * t - (l : ℝ))) =
      ∑ l ∈ S, cardinalMask d l * cardinal d (2 * t - (l : ℝ)) := by
    refine tsum_eq_sum fun l hl ↦ ?_
    have hnot : ¬ (0 ≤ l ∧ l ≤ (d + 1 : ℤ)) := by
      rintro ⟨h0, hd1⟩
      apply hl
      rw [Finset.mem_map]
      exact ⟨l.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg h0⟩
    rw [cardinalMask_def, ite_eq_right hnot, zero_mul]
  rw [htsum, Finset.sum_map, cardinal_refinable d t]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Function.Embedding.coeFn_mk,
    cardinalMask_of_nat d l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)), Int.cast_natCast]

/-! ### 5. Constant and First-Degree Polynomial Reproduction -/

private lemma cardinal_sub_int_eq_zero_of_not_mem_Icc (d : ℕ) (a b : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc a b) {i : ℤ}
    (hi : i ∉ Finset.Icc (⌊a⌋ - (d : ℤ) - 1) ⌈b⌉) :
    cardinal d (s - (i : ℝ)) = 0 := by
  rw [Finset.mem_Icc] at hi
  push Not at hi
  by_cases hlow : ⌊a⌋ - (d : ℤ) - 1 ≤ i
  · have hgt : ⌈b⌉ < i := hi hlow
    have hle : (⌈b⌉ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
    have hb_le : b ≤ (⌈b⌉ : ℝ) := Int.le_ceil b
    exact cardinal_eq_zero_of_lt_zero d (by linarith [hs.2])
  · have hlt : i ≤ ⌊a⌋ - (d : ℤ) - 2 := by omega
    have hi_le : (i : ℝ) ≤ (⌊a⌋ : ℝ) - (d : ℝ) - 2 := by exact_mod_cast hlt
    have ha_le : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
    exact cardinal_eq_zero_of_ge_all d (by linarith [hs.1])

/-- Summability of `i ↦ c i * cardinal d (t - i)` over `ℤ` for any coefficient sequence
`c : ℤ → ℝ`, degree `d : ℕ`, and point `t : ℝ`. -/
theorem summable_mul_cardinal_sub_int (c : ℤ → ℝ) (d : ℕ) (t : ℝ) :
    Summable (fun i : ℤ ↦ c i * cardinal d (t - (i : ℝ))) := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (⌊t⌋ - (d : ℤ) - 1) ⌈t⌉) fun i hi ↦ ?_
  rw [cardinal_sub_int_eq_zero_of_not_mem_Icc d t t ⟨le_rfl, le_rfl⟩ hi, mul_zero]

/-- Summability of integer translates `i ↦ cardinal d (t - i)` over `ℤ`. -/
theorem summable_cardinal_sub_int (d : ℕ) (t : ℝ) :
    Summable (fun i : ℤ ↦ cardinal d (t - (i : ℝ))) := by
  simpa using summable_mul_cardinal_sub_int (fun _ ↦ 1) d t

/-- Summability of linear-weighted integer translates `i ↦ (i : ℝ) * cardinal d (t - i)` over
`ℤ`. -/
theorem summable_int_mul_cardinal_sub_int (d : ℕ) (t : ℝ) :
    Summable (fun i : ℤ ↦ (i : ℝ) * cardinal d (t - (i : ℝ))) :=
  summable_mul_cardinal_sub_int (fun i : ℤ ↦ (i : ℝ)) d t

private lemma tsum_mul_cardinal_succ_eq_integral (c : ℤ → ℝ) (d : ℕ) (t : ℝ) :
    (∑' i : ℤ, c i * cardinal (d + 1) (t - (i : ℝ))) =
      ∫ s in (t - 1)..t, (∑' i : ℤ, c i * cardinal d (s - (i : ℝ))) := by
  let S : Finset ℤ := Finset.Icc (⌊t - 1⌋ - ((d + 1 : ℕ) : ℤ) - 1) ⌈t⌉
  have hS_succ : (∑' i : ℤ, c i * cardinal (d + 1) (t - (i : ℝ))) =
      ∑ i ∈ S, c i * cardinal (d + 1) (t - (i : ℝ)) := by
    refine tsum_eq_sum fun i hi ↦ ?_
    rw [cardinal_sub_int_eq_zero_of_not_mem_Icc (d + 1) (t - 1) t ⟨by linarith, le_rfl⟩ hi,
      mul_zero]
  have hS_d : ∀ s ∈ Set.Icc (t - 1) t,
      (∑' i : ℤ, c i * cardinal d (s - (i : ℝ))) = ∑ i ∈ S, c i * cardinal d (s - (i : ℝ)) := by
    intro s hs
    refine tsum_eq_sum fun i hi ↦ ?_
    have hi' : i ∉ Finset.Icc (⌊t - 1⌋ - (d : ℤ) - 1) ⌈t⌉ := fun hmem ↦
      hi (Finset.Icc_subset_Icc (by omega) le_rfl hmem)
    rw [cardinal_sub_int_eq_zero_of_not_mem_Icc d (t - 1) t hs hi', mul_zero]
  rw [hS_succ]
  have hterm : ∀ i ∈ S, c i * cardinal (d + 1) (t - (i : ℝ)) =
      ∫ s in (t - 1)..t, c i * cardinal d (s - (i : ℝ)) := by
    intro i _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (cardinal d) (i : ℝ),
      show t - 1 - (i : ℝ) = (t - (i : ℝ)) - 1 by ring, cardinal_succ_apply]
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum (s := S) fun (i : ℤ) _ ↦
    (((integrable_cardinal d).comp_sub_right (i : ℝ)).const_mul (c i)).intervalIntegrable]
  symm
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le (by linarith : t - 1 ≤ t)] at hs
  exact hS_d s hs

/-- **Constant reproduction (partition of unity on `ℤ`)**: for every `d : ℕ` and `t : ℝ`,
$$\sum_{i \in \mathbb{Z}} N_d(t - i) = 1.$$ -/
theorem tsum_cardinal_sub_int (d : ℕ) (t : ℝ) :
    (∑' i : ℤ, cardinal d (t - (i : ℝ))) = 1 := by
  induction d generalizing t with
  | zero =>
    rw [tsum_eq_single ⌊t⌋]
    · rw [cardinal_zero_apply, ite_eq_left ⟨sub_nonneg.mpr (Int.floor_le t),
        sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩]
    · intro i hi
      rw [cardinal_zero_apply, ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hi
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (i : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hlt
        linarith [Int.floor_le t]
      · have hge : (⌊t⌋ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        linarith [Int.lt_floor_add_one t]
  | succ d ih =>
    have hstep := tsum_mul_cardinal_succ_eq_integral (fun _ ↦ 1) d t
    simp only [one_mul] at hstep
    rw [hstep]
    simp_rw [ih]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- **First-degree polynomial reproduction**: for every `1 ≤ d` and `t : ℝ`,
$$\sum_{i \in \mathbb{Z}} i\,N_d(t - i) = t - \frac{d + 1}{2}.$$ -/
theorem tsum_int_mul_cardinal_sub_int {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (∑' i : ℤ, (i : ℝ) * cardinal d (t - (i : ℝ))) = t - ((d : ℝ) + 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing t with
  | zero =>
    let m : ℤ := ⌊t⌋
    have hm_le : (m : ℝ) ≤ t := Int.floor_le t
    have ht_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
    have hpair : ({m - 1, m} : Finset ℤ) = insert (m - 1) {m} := rfl
    rw [tsum_eq_sum (s := {m - 1, m}) fun i hi ↦ ?_]
    · rw [hpair, Finset.sum_insert (by simp), Finset.sum_singleton,
        cardinal_one_eq (t - ((m - 1 : ℤ) : ℝ)), cardinal_one_eq (t - (m : ℝ))]
      push_cast
      rw [show t - ((m : ℝ) - 1) - 1 = t - (m : ℝ) by ring,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [Finset.mem_insert, Finset.mem_singleton] at hi
      push Not at hi
      have hz : cardinal 1 (t - (i : ℝ)) = 0 := by
        rcases lt_or_gt_of_ne hi.1 with hlt | hgt
        · have hle_int : i ≤ m - 2 := by omega
          have hle : (i : ℝ) ≤ (m : ℝ) - 2 := by exact_mod_cast hle_int
          exact cardinal_eq_zero_of_ge le_rfl (by push_cast; linarith)
        · have hge_int : m + 1 ≤ i := by omega
          have hge : (m : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hge_int
          exact cardinal_eq_zero_of_le_zero le_rfl (by linarith)
      rw [hz, mul_zero]
  | succ k ih =>
    rw [tsum_mul_cardinal_succ_eq_integral (fun i : ℤ ↦ (i : ℝ)) (k + 1) t]
    simp_rw [ih]
    let G : ℝ → ℝ := fun s ↦ s ^ 2 / 2 - ((((k + 1 : ℕ) : ℝ) + 1) / 2) * s
    have hG : ∀ s : ℝ, HasDerivAt G (s - (((k + 1 : ℕ) : ℝ) + 1) / 2) s := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
        simpa using ((hasDerivAt_pow 2 s).div_const 2)
      have h2 : HasDerivAt (fun x : ℝ ↦ ((((k + 1 : ℕ) : ℝ) + 1) / 2) * x)
          ((((k + 1 : ℕ) : ℝ) + 1) / 2) s := by
        simpa using (hasDerivAt_id s).const_mul ((((k + 1 : ℕ) : ℝ) + 1) / 2)
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG s)
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)]
    dsimp only [G]
    push_cast
    ring

/-- Explicit counterexample at `t = 3 / 4` showing failure of linear reproduction at degree `d = 0`.
-/
theorem tsum_int_mul_cardinal_zero_three_fourths_ne :
    (∑' i : ℤ, (i : ℝ) * cardinal 0 ((3 / 4 : ℝ) - (i : ℝ))) ≠ (3 / 4 : ℝ) - 1 / 2 := by
  have hzero : (fun i : ℤ ↦ (i : ℝ) * cardinal 0 ((3 / 4 : ℝ) - (i : ℝ))) = fun _ ↦ 0 := by
    ext i
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · have hle : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have hz : cardinal 0 ((3 / 4 : ℝ) - (i : ℝ)) = 0 := by
        rw [cardinal_zero_apply, ite_eq_right]
        intro hc
        linarith [hc.2]
      simp [hz]
    · simp
    · have hge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
      have hz : cardinal 0 ((3 / 4 : ℝ) - (i : ℝ)) = 0 :=
        cardinal_eq_zero_of_lt_zero 0 (by linarith)
      simp [hz]
  rw [hzero, tsum_zero]
  norm_num

/-- **Sharpness of `1 ≤ d` in linear reproduction**: at degree `d = 0`, the identity
`∑' i : ℤ, (i : ℝ) * cardinal 0 (t - i) = t - 1 / 2` fails (witnessed at `t = 3 / 4`, where the
left-hand side vanishes while the right-hand side equals `1 / 4`). -/
theorem not_tsum_int_mul_cardinal_zero :
    ¬ ∀ t : ℝ, (∑' i : ℤ, (i : ℝ) * cardinal 0 (t - (i : ℝ))) = t - 1 / 2 := fun h ↦
  tsum_int_mul_cardinal_zero_three_fourths_ne (h (3 / 4))

end PaperLib.BSpline
