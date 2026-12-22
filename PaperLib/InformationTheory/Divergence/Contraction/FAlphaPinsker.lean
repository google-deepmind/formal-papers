module

public import PaperLib.InformationTheory.Divergence.Contraction.FAlpha
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import PaperLib.InformationTheory.FDivergence.Basic
import PaperLib.InformationTheory.Renyi.Divergence
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Improved $f_\alpha$-Pinsker Inequalities and Generalized Inverse

This module develops the three-regime joint-range Pinsker lower bound
$D_{f_\alpha}(\mu \Vert \nu) \ge g_\alpha(\frac{1}{2}\,\mathrm{TV}(\mu, \nu))$ for power-type
$f_\alpha$-divergences of order $\alpha > 1$ on arbitrary measurable spaces, establishes strict
monotonicity of $g_\alpha$ and the range jump gap when $\alpha \ne 2$, defines the generalized
inverse $g_\alpha^{-1} : [0, \infty] \to [0, 1]$, proves the inversion inequality
$\frac{1}{2}\,\mathrm{TV}(\mu, \nu) \le g_\alpha^{-1}(D_{f_\alpha}(\mu \Vert \nu))$, and
provides binary attainment and strictness witnesses on `Bool`, all under standard Lean axioms.

## Main declarations

* `PaperLib.InformationTheory.fAlphaPinskerLowerReal`,
  `PaperLib.InformationTheory.fAlphaPinskerLower`: real-valued and extended-nonnegative
  three-regime $f_\alpha$-Pinsker lower bound $g_\alpha(t)$ with `_def`, boundary, regime,
  monotonicity (`strictMonoOn_fAlphaPinskerLowerReal`, `strictMonoOn_fAlphaPinskerLower`), and
  non-surjectivity (`not_surjOn_fAlphaPinskerLowerReal_of_ne_two`,
  `not_surjective_fAlphaPinskerLower_of_ne_two`).
* `PaperLib.InformationTheory.fAlphaPinskerLower_le_fAlphaDiv`,
  `PaperLib.InformationTheory.fAlphaPinskerLowerReal_le_fAlphaDiv_toReal`: joint-range
  $f_\alpha$-Pinsker inequality across arbitrary measurable spaces.
* `PaperLib.InformationTheory.fAlphaPinskerThreshOne`,
  `PaperLib.InformationTheory.fAlphaPinskerThreshTwo`,
  `PaperLib.InformationTheory.fAlphaPinskerInvReal`,
  `PaperLib.InformationTheory.fAlphaPinskerInv`,
  `PaperLib.InformationTheory.le_fAlphaPinskerInvReal_of_fAlphaPinskerLowerReal_le`,
  `PaperLib.InformationTheory.le_fAlphaPinskerInv_of_fAlphaPinskerLower_le`,
  `PaperLib.InformationTheory.tvDist_div_two_le_fAlphaPinskerInv`,
  `PaperLib.InformationTheory.tvDist_div_two_le_fAlphaPinskerInv_of_le`: generalized inverse
  $g_\alpha^{-1}$ and total-variation inversion bounds.
* `PaperLib.InformationTheory.exists_bool_fAlphaPinsker_attained_two`,
  `PaperLib.InformationTheory.exists_bool_fAlphaPinsker_attained_of_one_div_le`,
  `PaperLib.InformationTheory.exists_bool_fAlphaPinsker_subcritical_strict`: Bernoulli and Dirac
  attainment and strictness witnesses on `Bool`.

## References

* Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund, *Bounds on the privacy
  amplification of arbitrary channels via the contraction of $f_α$-divergence*, arXiv:2501.11473
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Three-regime $f_\alpha$-Pinsker lower bound, monotonicity, and range gap -/

section LowerBound

/-- Real-valued three-regime $f_\alpha$-Pinsker lower bound $g_\alpha(t)$ for $t < 1$ (returning
`0` for $t \le 0$). For $\alpha > 1$:
- $e^{2(\alpha - 1) t^2} - 1$ when $0 < t < 1/\alpha$ and $\alpha < 2$,
- $(4 t^2 + 1)^{\alpha - 1} - 1$ when $0 < t < 1/\alpha$ and $\alpha \ge 2$,
- $(1 - t)^{1 - \alpha} - 1$ when $t \ge 1/\alpha$. -/
noncomputable def fAlphaPinskerLowerReal (α t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t < 1 / α then
    if α < 2 then Real.exp (2 * (α - 1) * t ^ 2) - 1
    else (4 * t ^ 2 + 1) ^ (α - 1) - 1
  else (1 - t) ^ (1 - α) - 1

/-- Definitional unfolding of `fAlphaPinskerLowerReal`. -/
theorem fAlphaPinskerLowerReal_def (α t : ℝ) :
    fAlphaPinskerLowerReal α t =
      if t ≤ 0 then 0
      else if t < 1 / α then
        if α < 2 then Real.exp (2 * (α - 1) * t ^ 2) - 1
        else (4 * t ^ 2 + 1) ^ (α - 1) - 1
      else (1 - t) ^ (1 - α) - 1 := by
  rfl

/-- Evaluation of `fAlphaPinskerLowerReal` at nonpositive arguments. -/
theorem fAlphaPinskerLowerReal_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fAlphaPinskerLowerReal α t = 0 := by
  rw [fAlphaPinskerLowerReal_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Normalization of `fAlphaPinskerLowerReal` at `t = 0`. -/
@[simp, grind =]
theorem fAlphaPinskerLowerReal_zero (α : ℝ) : fAlphaPinskerLowerReal α 0 = 0 :=
  fAlphaPinskerLowerReal_of_nonpos α le_rfl

/-- Subcritical small-variation formula for `fAlphaPinskerLowerReal` (`0 ≤ t < 1 / α`,
`α < 2`). -/
theorem fAlphaPinskerLowerReal_of_lt_subcritical {α t : ℝ} (ht₀ : 0 ≤ t) (htα : t < 1 / α)
    (hα : α < 2) :
    fAlphaPinskerLowerReal α t = Real.exp (2 * (α - 1) * t ^ 2) - 1 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp
  · rw [fAlphaPinskerLowerReal_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_pos)),
      ite_eq_left_iff.mpr (fun h ↦ absurd htα h), ite_eq_left_iff.mpr (fun h ↦ absurd hα h)]

/-- Supercritical small-variation formula for `fAlphaPinskerLowerReal` (`0 ≤ t < 1 / α`,
`2 ≤ α`). -/
theorem fAlphaPinskerLowerReal_of_lt_supercritical {α t : ℝ} (ht₀ : 0 ≤ t) (htα : t < 1 / α)
    (hα : 2 ≤ α) :
    fAlphaPinskerLowerReal α t = (4 * t ^ 2 + 1) ^ (α - 1) - 1 := by
  rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
  · simp
  · rw [fAlphaPinskerLowerReal_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_pos)),
      ite_eq_left_iff.mpr (fun h ↦ absurd htα h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hα))]

/-- Large-variation formula for `fAlphaPinskerLowerReal` (`1 < α`, `1 / α ≤ t`). -/
theorem fAlphaPinskerLowerReal_of_le {α t : ℝ} (hα : 1 < α) (ht : 1 / α ≤ t) :
    fAlphaPinskerLowerReal α t = (1 - t) ^ (1 - α) - 1 := by
  have ht_pos : 0 < t := (div_pos one_pos (zero_lt_one.trans hα)).trans_le ht
  rw [fAlphaPinskerLowerReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht_pos)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht))]

/-- Nonnegativity of `fAlphaPinskerLowerReal α t` for `1 < α` and `t < 1`. -/
theorem fAlphaPinskerLowerReal_nonneg {α t : ℝ} (hα : 1 < α) (ht : t < 1) :
    0 ≤ fAlphaPinskerLowerReal α t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [fAlphaPinskerLowerReal_of_nonpos α ht0]
  · rcases lt_or_ge t (1 / α) with htα | htα
    · rcases lt_or_ge α 2 with hα2 | hα2
      · rw [fAlphaPinskerLowerReal_of_lt_subcritical ht0.le htα hα2]
        exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
      · rw [fAlphaPinskerLowerReal_of_lt_supercritical ht0.le htα hα2]
        exact sub_nonneg.mpr (Real.one_le_rpow (by linarith [sq_nonneg t]) (by linarith))
    · rw [fAlphaPinskerLowerReal_of_le hα htα]
      exact sub_nonneg.mpr
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.mpr ht) (by linarith) (by linarith))

/-- Extended-nonnegative three-regime $f_\alpha$-Pinsker lower bound $g_\alpha(t) \in [0, \infty]$,
equal to `⊤` for $t \ge 1$ and `ENNReal.ofReal (fAlphaPinskerLowerReal α t)` for $t < 1$. -/
noncomputable def fAlphaPinskerLower (α t : ℝ) : ℝ≥0∞ :=
  if 1 ≤ t then ⊤ else ENNReal.ofReal (fAlphaPinskerLowerReal α t)

/-- Definitional unfolding of `fAlphaPinskerLower`. -/
theorem fAlphaPinskerLower_def (α t : ℝ) :
    fAlphaPinskerLower α t =
      if 1 ≤ t then ⊤ else ENNReal.ofReal (fAlphaPinskerLowerReal α t) := by
  rfl

/-- At `t = 1`, `fAlphaPinskerLower` takes the value `⊤`. -/
@[simp, grind =]
theorem fAlphaPinskerLower_one (α : ℝ) : fAlphaPinskerLower α 1 = ⊤ := by
  rw [fAlphaPinskerLower_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- At `t = 0`, `fAlphaPinskerLower` vanishes. -/
@[simp, grind =]
theorem fAlphaPinskerLower_zero (α : ℝ) : fAlphaPinskerLower α 0 = 0 := by
  rw [fAlphaPinskerLower_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr zero_lt_one)),
    fAlphaPinskerLowerReal_zero, ENNReal.ofReal_zero]

/-- For `t ≤ 0`, `fAlphaPinskerLower` vanishes. -/
theorem fAlphaPinskerLower_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    fAlphaPinskerLower α t = 0 := by
  rw [fAlphaPinskerLower_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr (ht.trans_lt zero_lt_one))),
    fAlphaPinskerLowerReal_of_nonpos α ht, ENNReal.ofReal_zero]

/-- For `t < 1`, `fAlphaPinskerLower` equals `ENNReal.ofReal (fAlphaPinskerLowerReal α t)`. -/
theorem fAlphaPinskerLower_of_lt_one (α : ℝ) {t : ℝ} (ht : t < 1) :
    fAlphaPinskerLower α t = ENNReal.ofReal (fAlphaPinskerLowerReal α t) := by
  rw [fAlphaPinskerLower_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr ht))]

/-- For `1 ≤ t`, `fAlphaPinskerLower` equals `⊤`. -/
theorem fAlphaPinskerLower_of_one_le (α : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    fAlphaPinskerLower α t = ⊤ := by
  rw [fAlphaPinskerLower_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- For `t < 1`, `fAlphaPinskerLower α t` is finite. -/
theorem fAlphaPinskerLower_ne_top (α : ℝ) {t : ℝ} (ht : t < 1) :
    fAlphaPinskerLower α t ≠ ⊤ := by
  rw [fAlphaPinskerLower_of_lt_one α ht]
  exact ENNReal.ofReal_ne_top

private noncomputable def gapExpLogAux (r : ℝ) : ℝ :=
  Real.log (1 + 3 * r) - Real.log (1 + r) - 2 * r / (1 + r) ^ 2

private lemma gapExpLogAux_pos {r : ℝ} (hr : 0 < r) : 0 < gapExpLogAux r := by
  have hcont : ContinuousOn gapExpLogAux (Set.Ici 0) := fun x hx ↦ by
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have h1 : ContinuousAt (fun y : ℝ ↦ 1 + 3 * y) x :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have h2 : ContinuousAt (fun y : ℝ ↦ 1 + y) x :=
      continuousAt_const.add continuousAt_id
    have h3 : ContinuousAt (fun y : ℝ ↦ 2 * y) x :=
      continuousAt_const.mul continuousAt_id
    exact (((h1.log (by linarith)).sub (h2.log (by linarith))).sub
      (h3.div (h2.pow 2) (pow_ne_zero 2 (by linarith)))).continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), HasDerivWithinAt gapExpLogAux
      (8 * x ^ 2 / ((1 + 3 * x) * (1 + x) ^ 3)) (interior (Set.Ici (0 : ℝ))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have h1 : 1 + 3 * x ≠ 0 := by linarith
    have h2 : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + 3 * y)) (3 / (1 + 3 * x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + 3 * y) (0 + (0 * x + 3 * 1)) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_add
          ((hasDerivAt_const x (3 : ℝ)).fun_mul (hasDerivAt_id x))
      convert hlin.log h1 using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) (0 + 1) x :=
        (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
      convert hlin.log h2 using 1
      ring
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y / (1 + y) ^ 2)
        ((2 * (1 + x) ^ 2 - 2 * x * (2 * (1 + x))) / ((1 + x) ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y) (0 * x + 2 * 1) x :=
        (hasDerivAt_const x (2 : ℝ)).fun_mul (hasDerivAt_id x)
      have hden : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ 2)
          (↑2 * (1 + x) ^ (2 - 1) * (0 + 1)) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).fun_pow 2
      convert hnum.fun_div hden (pow_ne_zero 2 h2) using 1
      ring
    convert ((hd1.fun_sub hd2).fun_sub hd3).hasDerivWithinAt using 1
    · rfl
    · field_simp [h1, h2]
      ring
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hcont hderiv fun x hx ↦ by
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    positivity
  exact (by simp [gapExpLogAux] : gapExpLogAux 0 = 0) ▸
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr

private noncomputable def gapThreshLogAux (r : ℝ) : ℝ :=
  r * Real.log (r + 1) - r * Real.log r - (Real.log (1 + 3 * r) - Real.log (1 + r))

private lemma gapThreshLogAux_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt gapThreshLogAux (Real.log (1 + 1 / r) - 3 / (1 + 3 * r)) r := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have h1r : 1 + r ≠ 0 := by linarith
  have h13r : 1 + 3 * r ≠ 0 := by linarith
  have hd1 := (hasDerivAt_id r).fun_mul
    (((hasDerivAt_id r).fun_add (hasDerivAt_const r (1 : ℝ))).log hr1)
  have hd2 := (hasDerivAt_id r).fun_mul (Real.hasDerivAt_log hr.ne')
  have hd3 := ((hasDerivAt_const r (1 : ℝ)).fun_add
    ((hasDerivAt_const r (3 : ℝ)).fun_mul (hasDerivAt_id r))).log h13r
  have hd4 := ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id r)).log h1r
  convert (hd1.fun_sub hd2).fun_sub (hd3.fun_sub hd4) using 1
  · rfl
  · simp only [id_eq]
    rw [show Real.log (1 + 1 / r) = Real.log (r + 1) - Real.log r by
      rw [← Real.log_div hr1 hr.ne']; congr 1; field_simp [hr.ne']]
    field_simp [hr.ne', hr1, h1r, h13r]
    ring

private lemma gapThreshLogAux_deriv2_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + 1 / y) - 3 / (1 + 3 * y))
      ((3 * r - 1) / (r * (r + 1) * (1 + 3 * r) ^ 2)) r := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have h13r : 1 + 3 * r ≠ 0 := by linarith
  have h1inv : 1 + 1 / r ≠ 0 := by positivity
  have hinv := (hasDerivAt_const r (1 : ℝ)).fun_add
    ((hasDerivAt_const r (1 : ℝ)).fun_div (hasDerivAt_id r) hr.ne')
  have hlin := (hasDerivAt_const r (1 : ℝ)).fun_add
    ((hasDerivAt_const r (3 : ℝ)).fun_mul (hasDerivAt_id r))
  convert (hinv.log h1inv).fun_sub ((hasDerivAt_const r (3 : ℝ)).fun_div hlin h13r) using 1
  · rfl
  · simp only [id_eq]
    field_simp [hr.ne', hr1, h13r, h1inv]
    ring

private lemma gapThreshLogAux_pos_of_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < gapThreshLogAux r := by
  have hcont_all : ContinuousOn gapThreshLogAux (Set.Ici 0) := fun x hx ↦ by
    have hx0 : 0 ≤ x := mem_Ici.mp hx
    have h1 : ContinuousAt (fun y : ℝ ↦ y + 1) x := continuousAt_id.add continuousAt_const
    have h2 : ContinuousAt (fun y : ℝ ↦ 1 + 3 * y) x :=
      continuousAt_const.add (continuousAt_const.mul continuousAt_id)
    have h3 : ContinuousAt (fun y : ℝ ↦ 1 + y) x := continuousAt_const.add continuousAt_id
    exact (((continuousAt_id.mul (h1.log (by linarith))).sub
      Real.continuous_mul_log.continuousAt).sub
        ((h2.log (by linarith)).sub (h3.log (by linarith)))).continuousWithinAt
  rcases le_or_gt r (1 / 3) with hr_le | hr_gt
  · have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 3)) gapThreshLogAux := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos
        (f' := fun y : ℝ ↦ Real.log (1 + 1 / y) - 3 / (1 + 3 * y))
        (f'' := fun y : ℝ ↦ (3 * y - 1) / (y * (y + 1) * (1 + 3 * y) ^ 2))
        (convex_Icc (0 : ℝ) (1 / 3)) (hcont_all.mono Set.Icc_subset_Ici_self) ?_ ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (gapThreshLogAux_hasDerivAt hx.1).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (gapThreshLogAux_deriv2_hasDerivAt hx.1).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by have := hx.1; positivity)
    have hthird : 0 < gapThreshLogAux (1 / 3) := by
      have hval : gapThreshLogAux (1 / 3) = (1 / 3 : ℝ) * Real.log (32 / 27) := by
        dsimp [gapThreshLogAux]
        norm_num
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
          show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv,
          Real.log_div (by norm_num) (by norm_num),
          show (32 : ℝ) = 2 ^ 5 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
          Real.log_pow, Real.log_pow]
        ring
      rw [hval]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hcombo := hconc.2 (left_mem_Icc.mpr (by norm_num))
      (right_mem_Icc.mpr (by norm_num)) (by linarith : 0 ≤ 1 - 3 * r)
      (by linarith : 0 ≤ 3 * r) (by ring : 1 - 3 * r + 3 * r = 1)
    have h0 : gapThreshLogAux 0 = 0 := by simp [gapThreshLogAux]
    rw [show (1 - 3 * r) • (0 : ℝ) + (3 * r) • (1 / 3 : ℝ) = r by simp [smul_eq_mul]; ring,
      smul_eq_mul, smul_eq_mul, h0, mul_zero, zero_add] at hcombo
    exact lt_of_lt_of_le (mul_pos (by linarith) hthird) hcombo
  · have hderiv_mono : MonotoneOn (fun y : ℝ ↦ Real.log (1 + 1 / y) - 3 / (1 + 3 * y))
        (Set.Icc (1 / 3 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun y : ℝ ↦ (3 * y - 1) / (y * (y + 1) * (1 + 3 * y) ^ 2))
        (convex_Icc (1 / 3 : ℝ) 1) ?_ ?_ ?_
      · intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        have h1 : ContinuousAt (fun y : ℝ ↦ 1 + 1 / y) x :=
          continuousAt_const.add (continuousAt_const.div continuousAt_id hx0.ne')
        have h2 : ContinuousAt (fun y : ℝ ↦ 1 + 3 * y) x :=
          continuousAt_const.add (continuousAt_const.mul continuousAt_id)
        exact ((h1.log (by positivity)).sub
          (continuousAt_const.div h2 (by linarith))).continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (gapThreshLogAux_deriv2_hasDerivAt (by linarith [hx.1])).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        exact div_nonneg (by linarith [hx.1]) (by positivity)
    have hderiv_at_one : Real.log (1 + 1 / (1 : ℝ)) - 3 / (1 + 3 * 1) < 0 := by
      have hlog2 := Real.log_two_lt_d9
      norm_num at hlog2 ⊢
      linarith
    have hanti : StrictAntiOn gapThreshLogAux (Set.Icc (1 / 3 : ℝ) 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 3 : ℝ) 1)
        (hcont_all.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by norm_num))))
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(gapThreshLogAux_hasDerivAt hx0).deriv]
      exact (hderiv_mono ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2.le).trans_lt hderiv_at_one
    have h1 : gapThreshLogAux 1 = 0 := by
      dsimp [gapThreshLogAux]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    exact h1 ▸ hanti ⟨hr_gt.le, hr1.le⟩ (right_mem_Icc.mpr (by norm_num)) hr1

private lemma exp_small_lt_threshOne {α : ℝ} (hα : 1 < α) :
    Real.exp (2 * (α - 1) / α ^ 2) - 1 < 2 - 2 / α := by
  have hgap := gapExpLogAux_pos (sub_pos.mpr hα)
  have hpos_num : 0 < 3 * α - 2 := by linarith
  have hpos_den : 0 < α := zero_lt_one.trans hα
  dsimp [gapExpLogAux] at hgap
  rw [show 1 + 3 * (α - 1) = 3 * α - 2 by ring, show 1 + (α - 1) = α by ring] at hgap
  have hlog : 2 * (α - 1) / α ^ 2 < Real.log ((3 * α - 2) / α) := by
    rw [Real.log_div hpos_num.ne' hpos_den.ne']
    linarith
  have hexp : Real.exp (2 * (α - 1) / α ^ 2) < (3 * α - 2) / α :=
    (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hpos_num hpos_den))
  rw [show 2 - 2 / α = (3 * α - 2) / α - 1 by field_simp [hpos_den.ne']; ring]
  linarith

private lemma threshOne_lt_rpow_jump {α : ℝ} (hα : 1 < α) (hα2 : α < 2) :
    2 - 2 / α < (1 - 1 / α) ^ (1 - α) - 1 := by
  have hr0 : 0 < α - 1 := sub_pos.mpr hα
  have hgap := gapThreshLogAux_pos_of_mem_Ioo hr0 (by linarith)
  have hpos_num : 0 < 3 * α - 2 := by linarith
  have hpos_den : 0 < α := zero_lt_one.trans hα
  have hlog_eq : Real.log ((3 * α - 2) / α) < (α - 1) * Real.log (1 + 1 / (α - 1)) := by
    dsimp [gapThreshLogAux] at hgap
    rw [show (α - 1) + 1 = α by ring, show 1 + 3 * (α - 1) = 3 * α - 2 by ring,
      show 1 + (α - 1) = α by ring] at hgap
    rw [show (1 + 1 / (α - 1) : ℝ) = α / (α - 1) by field_simp [hr0.ne']; ring,
      Real.log_div hpos_den.ne' hr0.ne', Real.log_div hpos_num.ne' hpos_den.ne']
    linarith
  have hbase : 1 - 1 / α = (1 + 1 / (α - 1))⁻¹ := by
    field_simp [hpos_den.ne', hr0.ne']
    ring
  have hexp : (3 * α - 2) / α < (1 - 1 / α) ^ (1 - α) := by
    rw [hbase, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
      Real.rpow_def_of_pos (by positivity), mul_comm _ (α - 1),
      ← Real.exp_log (div_pos hpos_num hpos_den)]
    exact Real.exp_lt_exp.mpr hlog_eq
  rw [show 2 - 2 / α = (3 * α - 2) / α - 1 by field_simp [hpos_den.ne']; ring]
  linarith

private lemma threshTwo_le_rpow_jump {α : ℝ} (hα : 2 ≤ α) :
    (1 + 4 / α ^ 2) ^ (α - 1) - 1 ≤ (1 - 1 / α) ^ (1 - α) - 1 := by
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hbase : 1 + 4 / α ^ 2 ≤ (1 - 1 / α)⁻¹ := by
    rw [show (1 - 1 / α : ℝ)⁻¹ = α / (α - 1) by field_simp [hα_pos.ne', hα1.ne'],
      le_div_iff₀ hα1]
    have hdiff : α - (1 + 4 / α ^ 2) * (α - 1) = (α - 2) ^ 2 / α ^ 2 := by
      field_simp [hα_pos.ne']
      ring
    linarith [div_nonneg (sq_nonneg (α - 2)) (sq_nonneg α)]
  rw [show (1 - α : ℝ) = -(α - 1) by ring,
    Real.rpow_neg (sub_nonneg.mpr ((div_le_one hα_pos).mpr (by linarith))),
    ← Real.inv_rpow (sub_nonneg.mpr ((div_le_one hα_pos).mpr (by linarith)))]
  linarith [Real.rpow_le_rpow (by positivity) hbase hα1.le]

private lemma threshTwo_lt_rpow_jump {α : ℝ} (hα : 2 < α) :
    (1 + 4 / α ^ 2) ^ (α - 1) - 1 < (1 - 1 / α) ^ (1 - α) - 1 := by
  have hα_pos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hbase : 1 + 4 / α ^ 2 < (1 - 1 / α)⁻¹ := by
    rw [show (1 - 1 / α : ℝ)⁻¹ = α / (α - 1) by field_simp [hα_pos.ne', hα1.ne'],
      lt_div_iff₀ hα1]
    have hdiff : α - (1 + 4 / α ^ 2) * (α - 1) = (α - 2) ^ 2 / α ^ 2 := by
      field_simp [hα_pos.ne']
      ring
    linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hα)) (sq_pos_of_pos hα_pos)]
  rw [show (1 - α : ℝ) = -(α - 1) by ring,
    Real.rpow_neg (sub_nonneg.mpr ((div_le_one hα_pos).mpr (by linarith))),
    ← Real.inv_rpow (sub_nonneg.mpr ((div_le_one hα_pos).mpr (by linarith)))]
  linarith [Real.rpow_lt_rpow (by positivity) hbase hα1]

/-- **Strict monotonicity on `[0, 1)`**: for any `1 < α`, `fAlphaPinskerLowerReal α` is strictly
increasing on `Set.Ico 0 1`. -/
theorem strictMonoOn_fAlphaPinskerLowerReal {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fAlphaPinskerLowerReal α) (Set.Ico 0 1) := by
  intro s hs t ht hst
  rcases lt_or_ge s (1 / α) with hsα | hsα
  · rcases lt_or_ge t (1 / α) with htα | htα
    · rcases lt_or_ge α 2 with hα2 | hα2
      · rw [fAlphaPinskerLowerReal_of_lt_subcritical hs.1 hsα hα2,
          fAlphaPinskerLowerReal_of_lt_subcritical ht.1 htα hα2]
        have hsq : s ^ 2 < t ^ 2 := by nlinarith [hs.1]
        linarith [Real.exp_lt_exp.mpr
          (mul_lt_mul_of_pos_left hsq (by linarith : 0 < 2 * (α - 1)))]
      · rw [fAlphaPinskerLowerReal_of_lt_supercritical hs.1 hsα hα2,
          fAlphaPinskerLowerReal_of_lt_supercritical ht.1 htα hα2]
        have hsq : 4 * s ^ 2 + 1 < 4 * t ^ 2 + 1 := by nlinarith [hs.1]
        linarith [Real.rpow_lt_rpow (by positivity) hsq (by linarith : 0 < α - 1)]
    · rw [fAlphaPinskerLowerReal_of_le hα htα]
      have hle : 1 - t ≤ 1 - 1 / α := by linarith
      have hjump_t : (1 - 1 / α) ^ (1 - α) - 1 ≤ (1 - t) ^ (1 - α) - 1 := by
        linarith [Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) hle (by linarith : 1 - α ≤ 0)]
      rcases lt_or_ge α 2 with hα2 | hα2
      · rw [fAlphaPinskerLowerReal_of_lt_subcritical hs.1 hsα hα2]
        have hsq : s ^ 2 < (1 / α) ^ 2 := by nlinarith [hs.1]
        have hexp_s : Real.exp (2 * (α - 1) * s ^ 2) < Real.exp (2 * (α - 1) / α ^ 2) := by
          refine Real.exp_lt_exp.mpr ?_
          rw [show 2 * (α - 1) / α ^ 2 = 2 * (α - 1) * (1 / α) ^ 2 by ring]
          exact mul_lt_mul_of_pos_left hsq (by linarith)
        linarith [exp_small_lt_threshOne hα, threshOne_lt_rpow_jump hα hα2]
      · rw [fAlphaPinskerLowerReal_of_lt_supercritical hs.1 hsα hα2]
        have hsq : 4 * s ^ 2 + 1 < 1 + 4 / α ^ 2 := by
          rw [show (1 + 4 / α ^ 2 : ℝ) = 4 * (1 / α) ^ 2 + 1 by ring]
          nlinarith [hs.1]
        have hrpow_s := Real.rpow_lt_rpow (by positivity) hsq (by linarith : 0 < α - 1)
        linarith [threshTwo_le_rpow_jump hα2]
  · rw [fAlphaPinskerLowerReal_of_le hα hsα, fAlphaPinskerLowerReal_of_le hα (hsα.trans hst.le)]
    have hlt : 1 - t < 1 - s := by linarith
    linarith [Real.rpow_lt_rpow_of_neg (sub_pos.mpr ht.2) hlt (by linarith : 1 - α < 0)]

/-- **Strict monotonicity on `[0, 1]`**: for any `1 < α`, `fAlphaPinskerLower α` is strictly
increasing on `Set.Icc 0 1`. -/
theorem strictMonoOn_fAlphaPinskerLower {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (fAlphaPinskerLower α) (Set.Icc 0 1) := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · rw [fAlphaPinskerLower_of_lt_one α (hst.trans_le le_rfl), fAlphaPinskerLower_one]
    exact ENNReal.ofReal_lt_top
  · have hs1 : s < 1 := hst.trans ht1
    rw [fAlphaPinskerLower_of_lt_one α hs1, fAlphaPinskerLower_of_lt_one α ht1]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
      (fAlphaPinskerLowerReal_nonneg hα hs1)
      (strictMonoOn_fAlphaPinskerLowerReal hα ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst))).mpr
      (strictMonoOn_fAlphaPinskerLowerReal hα ⟨hs.1, hs1⟩ ⟨ht.1, ht1⟩ hst)

/-- **Range gap on `[0, 1)` for `α ≠ 2`**: for `1 < α` with `α ≠ 2`, there exists `y > 0` missed
by `fAlphaPinskerLowerReal α` on `Set.Ico 0 1`. -/
theorem not_surjOn_fAlphaPinskerLowerReal_of_ne_two {α : ℝ} (hα : 1 < α) (hα2 : α ≠ 2) :
    ∃ y : ℝ, 0 < y ∧ ∀ t ∈ Set.Ico (0 : ℝ) 1, fAlphaPinskerLowerReal α t ≠ y := by
  rcases hα2.lt_or_gt with hlt2 | hgt2
  · have hy_pos : 0 < 2 - 2 / α :=
      sub_pos.mpr (by rw [div_lt_iff₀ (zero_lt_one.trans hα)]; linarith)
    refine ⟨2 - 2 / α, hy_pos, fun t ht ↦ ?_⟩
    rcases lt_or_ge t (1 / α) with htα | htα
    · rw [fAlphaPinskerLowerReal_of_lt_subcritical ht.1 htα hlt2]
      have hsq : t ^ 2 < (1 / α) ^ 2 := by nlinarith [ht.1]
      have hexp : Real.exp (2 * (α - 1) * t ^ 2) < Real.exp (2 * (α - 1) / α ^ 2) := by
        refine Real.exp_lt_exp.mpr ?_
        rw [show 2 * (α - 1) / α ^ 2 = 2 * (α - 1) * (1 / α) ^ 2 by ring]
        exact mul_lt_mul_of_pos_left hsq (by linarith)
      exact (lt_trans (by linarith) (exp_small_lt_threshOne hα)).ne
    · rw [fAlphaPinskerLowerReal_of_le hα htα]
      have hrpow : (1 - 1 / α) ^ (1 - α) ≤ (1 - t) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by linarith) (by linarith)
      exact ((threshOne_lt_rpow_jump hα hlt2).trans_le (by linarith)).ne'
  · set a : ℝ := (1 + 4 / α ^ 2) ^ (α - 1) - 1
    set b : ℝ := (1 - 1 / α) ^ (1 - α) - 1
    have hab : a < b := threshTwo_lt_rpow_jump hgt2
    have ha_pos : 0 < a := by
      have h1 : 1 < 1 + 4 / α ^ 2 := lt_add_of_pos_right 1 (by positivity)
      linarith [Real.one_lt_rpow h1 (by linarith : 0 < α - 1)]
    refine ⟨(a + b) / 2, by linarith, fun t ht ↦ ?_⟩
    rcases lt_or_ge t (1 / α) with htα | htα
    · rw [fAlphaPinskerLowerReal_of_lt_supercritical ht.1 htα hgt2.le]
      have hsq : 4 * t ^ 2 + 1 < 1 + 4 / α ^ 2 := by
        rw [show (1 + 4 / α ^ 2 : ℝ) = 4 * (1 / α) ^ 2 + 1 by ring]
        nlinarith [ht.1]
      have hrpow := Real.rpow_lt_rpow (by positivity) hsq (by linarith : 0 < α - 1)
      exact (lt_trans (by dsimp [a]; linarith) (by linarith : a < (a + b) / 2)).ne
    · rw [fAlphaPinskerLowerReal_of_le hα htα]
      have hrpow : (1 - 1 / α) ^ (1 - α) ≤ (1 - t) ^ (1 - α) :=
        Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht.2) (by linarith) (by linarith)
      exact (lt_of_lt_of_le (by linarith : (a + b) / 2 < b) (by dsimp [b]; linarith)).ne'

/-- **Non-surjectivity for `α ≠ 2`**: when `1 < α` and `α ≠ 2`, `fAlphaPinskerLower α : ℝ → ℝ≥0∞`
fails to be surjective because of its jump discontinuity at `t = 1 / α`. -/
theorem not_surjective_fAlphaPinskerLower_of_ne_two {α : ℝ} (hα : 1 < α) (hα2 : α ≠ 2) :
    ¬ Function.Surjective (fAlphaPinskerLower α) := by
  obtain ⟨y, hy_pos, hy_miss⟩ := not_surjOn_fAlphaPinskerLowerReal_of_ne_two hα hα2
  intro hsurj
  obtain ⟨t, ht⟩ := hsurj (ENNReal.ofReal y)
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [fAlphaPinskerLower_of_nonpos α ht0] at ht
    exact (ENNReal.ofReal_pos.mpr hy_pos).ne ht
  · rcases lt_or_ge t 1 with ht1 | ht1
    · rw [fAlphaPinskerLower_of_lt_one α ht1] at ht
      have hnn := fAlphaPinskerLowerReal_nonneg hα ht1
      exact hy_miss t ⟨ht0.le, ht1⟩ ((ENNReal.ofReal_eq_ofReal_iff hnn hy_pos.le).mp ht)
    · rw [fAlphaPinskerLower_of_one_le α ht1] at ht
      exact ENNReal.ofReal_ne_top ht.symm

end LowerBound

/-! ### Joint-range $f_\alpha$-Pinsker inequality -/

section MainInequality

private lemma tvDist_div_two_eq_measureReal_sub {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    let A : Set X := {x | 1 ≤ (μ.rnDeriv ν x).toReal}
    MeasurableSet A ∧ tvDist μ ν / 2 = μ.real A - ν.real A := by
  set R : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  set A : Set X := {x | 1 ≤ R x}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const (μ.measurable_rnDeriv ν).ennreal_toReal
  have hR_int : Integrable R ν := Measure.integrable_toReal_rnDeriv
  have hR_univ : ∫ x, R x ∂ν = 1 := by
    have hof : ENNReal.ofReal (∫ x, R x ∂ν) = ∫⁻ x, ENNReal.ofReal (R x) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    have hae : (fun x ↦ ENNReal.ofReal (R x)) =ᵐ[ν] μ.rnDeriv ν :=
      (μ.rnDeriv_ne_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hμν, measure_univ,
      ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      zero_le_one).mp hof
  have hR_set : ∫ x in A, R x ∂ν = μ.real A := by
    have hof : ENNReal.ofReal (∫ x in A, R x ∂ν) = ∫⁻ x in A, ENNReal.ofReal (R x) ∂ν :=
      ofReal_integral_eq_lintegral_ofReal hR_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    have hae : (fun x ↦ ENNReal.ofReal (R x)) =ᵐ[ν.restrict A] μ.rnDeriv ν :=
      ae_restrict_of_ae <| (μ.rnDeriv_ne_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.setLIntegral_rnDeriv' hμν hA,
      ← ofReal_measureReal (measure_ne_top μ A)] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
      measureReal_nonneg).mp hof
  have hsub_int : ∫ x, (R x - 1) ∂ν = 0 := by
    rw [integral_sub hR_int (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hR_univ, sub_self]
  have hpt : (fun x ↦ |1 - R x| + (R x - 1)) = A.indicator (fun x ↦ 2 * (R x - 1)) := by
    ext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
    · rw [Set.indicator_of_notMem hx, abs_of_pos (sub_pos.mpr (not_le.mp hx))]
      ring
  have hint1 : Integrable (fun x ↦ |1 - R x|) ν := ((integrable_const 1).sub hR_int).abs
  have hint2 : Integrable (fun x ↦ R x - 1) ν := hR_int.sub (integrable_const 1)
  have hsum : ∫ x, (|1 - R x| + (R x - 1)) ∂ν = tvDist μ ν := by
    rw [integral_add hint1 hint2, ← tvDist_eq_integral_abs_rnDeriv_of_ac hμν, hsub_int, add_zero]
  have hind : ∫ x, A.indicator (fun x ↦ 2 * (R x - 1)) x ∂ν = 2 * (μ.real A - ν.real A) := by
    rw [integral_indicator hA, integral_const_mul,
      integral_sub hR_int.integrableOn (integrable_const 1).integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, hR_set]
  rw [hpt] at hsum
  exact ⟨hA, by linarith [hsum, hind]⟩

private lemma tvDist_div_two_lt_one_of_ac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    tvDist μ ν / 2 < 1 := by
  obtain ⟨_, htv⟩ := tvDist_div_two_eq_measureReal_sub hμν
  set A : Set X := {x | 1 ≤ (μ.rnDeriv ν x).toReal}
  have hμA_le : μ.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hνA_nn : 0 ≤ ν.real A := measureReal_nonneg
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hνA0 : ν.real A = 0 := by linarith
  have hν_null : ν A = 0 :=
    (ENNReal.toReal_eq_zero_iff (ν A)).mp hνA0 |>.resolve_right (measure_ne_top ν A)
  have hμA0 : μ.real A = 0 := by simp [Measure.real, hμν hν_null]
  linarith

private lemma bool_ac_of_pos {P Q : Measure Bool} [IsFiniteMeasure Q]
    (hQ_false : 0 < Q.real {false}) (hQ_true : 0 < Q.real {true}) :
    P ≪ Q := by
  refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun b ↦ ?_
  cases b
  · rw [← ofReal_measureReal (measure_ne_top Q {false})]
    exact (ENNReal.ofReal_pos.mpr hQ_false).ne'
  · rw [← ofReal_measureReal (measure_ne_top Q {true})]
    exact (ENNReal.ofReal_pos.mpr hQ_true).ne'

private lemma fAlphaDiv_bool_of_pos {α : ℝ} (hα : 1 < α) {P Q : Measure Bool}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ_false : 0 < Q.real {false}) (hQ_true : 0 < Q.real {true}) :
    fAlphaDiv α P Q = ENNReal.ofReal
      (P.real {false} ^ α / Q.real {false} ^ (α - 1) +
        P.real {true} ^ α / Q.real {true} ^ (α - 1) - 1) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hPQ : P ≪ Q := bool_ac_of_pos hQ_false hQ_true
  have hterm : ∀ b : Bool, 0 < Q.real {b} →
      P {b} ^ α * Q {b} ^ (1 - α) = ENNReal.ofReal (P.real {b} ^ α / Q.real {b} ^ (α - 1)) := by
    intro b hQb
    rw [← ofReal_measureReal (measure_ne_top P {b}), ← ofReal_measureReal (measure_ne_top Q {b}),
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le, ENNReal.ofReal_rpow_of_pos hQb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg α)]
    congr 1
    rw [show (1 - α : ℝ) = -(α - 1) by ring, Real.rpow_neg hQb.le, ← div_eq_mul_inv]
  have hQf_pos : 0 < Q {false} := by
    rw [← ofReal_measureReal (measure_ne_top Q {false})]
    exact ENNReal.ofReal_pos.mpr hQ_false
  have hQt_pos : 0 < Q {true} := by
    rw [← ofReal_measureReal (measure_ne_top Q {true})]
    exact ENNReal.ofReal_pos.mpr hQ_true
  have hfilt : Finset.univ.filter (fun b : Bool ↦ 0 < Q {b}) = Finset.univ := by
    ext b
    cases b <;> simp [hQf_pos, hQt_pos]
  have hH : hellingerIntegral α P Q = ENNReal.ofReal
      (P.real {false} ^ α / Q.real {false} ^ (α - 1) +
        P.real {true} ^ α / Q.real {true} ^ (α - 1)) := by
    rw [hellingerIntegral_fintype_of_ac hα₀ hPQ, hfilt, Fintype.sum_bool,
      hterm true hQ_true, hterm false hQ_false,
      ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg hQ_true.le _)) (div_nonneg (Real.rpow_nonneg measureReal_nonneg _)
        (Real.rpow_nonneg hQ_false.le _)), add_comm]
  rw [fAlphaDiv_eq_hellingerIntegral_sub_one hα P Q, hH, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ zero_le_one]

private noncomputable def binaryPsi (α p t : ℝ) : ℝ :=
  p ^ α / (p + t) ^ (α - 1) + (1 - p) ^ α / (1 - p - t) ^ (α - 1) - 1

private lemma hasDerivAt_rpow_div_add {α c x : ℝ} (hx : 0 < x) (hxc : 0 < x + c) :
    HasDerivAt (fun v : ℝ ↦ v ^ α / (v + c) ^ (α - 1))
      (x ^ (α - 1) * (x + α * c) / (x + c) ^ α) x := by
  have hd_num : HasDerivAt (fun v : ℝ ↦ v ^ α) (α * x ^ (α - 1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  have hd_den : HasDerivAt (fun v : ℝ ↦ (v + c) ^ (α - 1))
      ((α - 1) * (x + c) ^ (α - 2)) x := by
    have hlin : HasDerivAt (fun v : ℝ ↦ v + c) (1 + 0) x :=
      (hasDerivAt_id x).fun_add (hasDerivAt_const x c)
    convert hlin.rpow_const (p := α - 1) (Or.inl hxc.ne') using 1
    ring
  convert hd_num.fun_div hd_den (Real.rpow_pos_of_pos hxc _).ne' using 1
  have h1 : x ^ α = x * x ^ (α - 1) := by
    nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  have h2 : (x + c) ^ (α - 1) = (x + c) * (x + c) ^ (α - 2) := by
    nth_rw 1 [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hxc, Real.rpow_one]
  have h3 : (x + c) ^ α = (x + c) ^ 2 * (x + c) ^ (α - 2) := by
    nth_rw 1 [show α = 2 + (α - 2) by ring, Real.rpow_add hxc, Real.rpow_two]
  rw [h1, h2, h3]
  have hne : (x + c) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos hxc _).ne'
  field_simp [hne, hxc.ne']
  ring

private lemma binaryPsi_ge_of_one_div_le {α p t : ℝ} (hα : 1 < α) (ht_lo : 1 / α ≤ t)
    (ht_hi : t < 1) (hp₀ : 0 ≤ p) (hp_hi : p < 1 - t) :
    (1 - t) ^ (1 - α) - 1 ≤ binaryPsi α p t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have ht_pos : 0 < t := (div_pos one_pos hα₀).trans_le ht_lo
  have hcont : ContinuousOn (fun u : ℝ ↦ binaryPsi α u t) (Set.Ico 0 (1 - t)) := by
    intro u hu
    have hut : 0 < u + t := by linarith [hu.1]
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1ut : 0 < 1 - u - t := by linarith [hu.2]
    have h1num : ContinuousWithinAt (fun v : ℝ ↦ v ^ α) (Set.Ico 0 (1 - t)) u :=
      continuousWithinAt_id.rpow_const (Or.inr hα₀.le)
    have h1den : ContinuousAt (fun v : ℝ ↦ (v + t) ^ (α - 1)) u :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hut.ne')
    have h2num : ContinuousAt (fun v : ℝ ↦ (1 - v) ^ α) u :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1u.ne')
    have h2den : ContinuousAt (fun v : ℝ ↦ (1 - v - t) ^ (α - 1)) u :=
      ((continuousAt_const.sub continuousAt_id).sub continuousAt_const).rpow_const
        (Or.inl h1ut.ne')
    exact ((h1num.div h1den.continuousWithinAt (Real.rpow_pos_of_pos hut _).ne').add
      (h2num.continuousWithinAt.div h2den.continuousWithinAt
        (Real.rpow_pos_of_pos h1ut _).ne')).sub continuousWithinAt_const
  have hderiv : ∀ u ∈ interior (Set.Ico 0 (1 - t)), HasDerivWithinAt (fun v : ℝ ↦ binaryPsi α v t)
      (u ^ (α - 1) * (u + α * t) / (u + t) ^ α +
        (1 - u) ^ (α - 1) * (α * t + u - 1) / (1 - u - t) ^ α)
      (interior (Set.Ico 0 (1 - t))) u := by
    intro u hu
    rw [interior_Ico] at hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have h1ut : 0 < 1 - u - t := by linarith [hu.2]
    have hd1 := hasDerivAt_rpow_div_add (α := α) (c := t) hu.1 (by linarith [hu.1])
    have hd2_num : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ α) (-α * (1 - u) ^ (α - 1)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      convert hlin.rpow_const (p := α) (Or.inl h1u.ne') using 1
      ring
    have hd2_den : HasDerivAt (fun v : ℝ ↦ (1 - v - t) ^ (α - 1))
        (-(α - 1) * (1 - u - t) ^ (α - 2)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ 1 - v - t) ((0 - 1) - 0) u :=
        ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_sub (hasDerivAt_const u t)
      convert hlin.rpow_const (p := α - 1) (Or.inl h1ut.ne') using 1
      ring
    have hd2 : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ α / (1 - v - t) ^ (α - 1))
        ((1 - u) ^ (α - 1) * (α * t + u - 1) / (1 - u - t) ^ α) u := by
      convert hd2_num.fun_div hd2_den (Real.rpow_pos_of_pos h1ut _).ne' using 1
      have h1 : (1 - u) ^ α = (1 - u) * (1 - u) ^ (α - 1) := by
        nth_rw 1 [show α = 1 + (α - 1) by ring, Real.rpow_add h1u, Real.rpow_one]
      have h2 : (1 - u - t) ^ (α - 1) = (1 - u - t) * (1 - u - t) ^ (α - 2) := by
        nth_rw 1 [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add h1ut, Real.rpow_one]
      have h3 : (1 - u - t) ^ α = (1 - u - t) ^ 2 * (1 - u - t) ^ (α - 2) := by
        nth_rw 1 [show α = 2 + (α - 2) by ring, Real.rpow_add h1ut, Real.rpow_two]
      rw [h1, h2, h3]
      have hne : (1 - u - t) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos h1ut _).ne'
      field_simp [hne, h1ut.ne']
      ring
    exact ((hd1.fun_add hd2).sub_const 1).hasDerivWithinAt
  have hmono : MonotoneOn (fun u : ℝ ↦ binaryPsi α u t) (Set.Ico 0 (1 - t)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 (1 - t)) hcont hderiv fun u hu ↦ ?_
    rw [interior_Ico] at hu
    have hmul : 1 ≤ α * t := (div_le_iff₀' hα₀).mp ht_lo
    have h1 : 0 ≤ u ^ (α - 1) * (u + α * t) / (u + t) ^ α := by
      have hu0 := hu.1
      have : 0 < u + t := by linarith
      positivity
    have h2 : 0 ≤ (1 - u) ^ (α - 1) * (α * t + u - 1) / (1 - u - t) ^ α := by
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have h1ut : 0 < 1 - u - t := by linarith [hu.2]
      have hnum : 0 ≤ α * t + u - 1 := by linarith [hu.1]
      positivity
    exact add_nonneg h1 h2
  have h0 : binaryPsi α 0 t = (1 - t) ^ (1 - α) - 1 := by
    dsimp [binaryPsi]
    rw [Real.zero_rpow hα₀.ne', zero_div, zero_add, sub_zero, Real.one_rpow, one_div,
      ← Real.rpow_neg (sub_pos.mpr ht_hi).le, neg_sub]
  exact h0 ▸ hmono ⟨le_rfl, sub_pos.mpr ht_hi⟩ ⟨hp₀, hp_hi⟩ hp₀

private lemma binaryPsi_ge_of_two_le {α p t : ℝ} (hα : 2 ≤ α) (ht_pos : 0 < t)
    (hp₀ : 0 ≤ p) (hp_hi : p < 1 - t) :
    (4 * t ^ 2 + 1) ^ (α - 1) - 1 ≤ binaryPsi α p t := by
  have hα₀ : 0 < α := by linarith
  have hpt : 0 < p + t := by linarith
  have h1pt : 0 < 1 - p - t := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hrew1 : p ^ α / (p + t) ^ (α - 1) = p * (p / (p + t)) ^ (α - 1) := by
    rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
    · simp [Real.zero_rpow hα₀.ne']
    · rw [Real.div_rpow hp_pos.le hpt.le, ← mul_div_assoc,
        ← Real.rpow_one_add' hp_pos.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
  have hrew2 : (1 - p) ^ α / (1 - p - t) ^ (α - 1) =
      (1 - p) * ((1 - p) / (1 - p - t)) ^ (α - 1) := by
    rw [Real.div_rpow h1p.le h1pt.le, ← mul_div_assoc,
      ← Real.rpow_one_add' h1p.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
  have hjensen := (convexOn_rpow (by linarith : 1 ≤ α - 1)).2
    (mem_Ici.mpr (div_nonneg hp₀ hpt.le)) (mem_Ici.mpr (div_nonneg h1p.le h1pt.le))
    hp₀ h1p.le (add_sub_cancel p 1)
  simp only [smul_eq_mul] at hjensen
  have hmean : p * (p / (p + t)) + (1 - p) * ((1 - p) / (1 - p - t)) =
      1 + t ^ 2 / ((p + t) * (1 - p - t)) := by
    field_simp [hpt.ne', h1pt.ne']
    ring
  have hdiv : 4 * t ^ 2 ≤ t ^ 2 / ((p + t) * (1 - p - t)) := by
    rw [show 4 * t ^ 2 = t ^ 2 / (1 / 4) by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (mul_pos hpt h1pt)
      (by nlinarith [sq_nonneg (p + t - 1 / 2)])
  have hrpow : (4 * t ^ 2 + 1) ^ (α - 1) ≤
      (p * (p / (p + t)) + (1 - p) * ((1 - p) / (1 - p - t))) ^ (α - 1) := by
    rw [hmean]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  dsimp [binaryPsi]
  rw [hrew1, hrew2]
  linarith

/-- **Joint-range $f_\alpha$-Pinsker inequality**: for any measurable space `X`, any probability
measures `μ, ν` on `X`, and any order `1 < α`,
`fAlphaPinskerLower α (tvDist μ ν / 2) ≤ fAlphaDiv α μ ν`. -/
theorem fAlphaPinskerLower_le_fAlphaDiv {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    fAlphaPinskerLower α (tvDist μ ν / 2) ≤ fAlphaDiv α μ ν := by
  by_cases hμν : μ ≪ ν; swap
  · rw [fAlphaDiv_def, fDiv_of_not_ac _ hμν]
    exact le_top
  set t : ℝ := tvDist μ ν / 2
  have ht_nn : 0 ≤ t := div_nonneg tvDist_nonneg zero_le_two
  have ht_lt1 : t < 1 := tvDist_div_two_lt_one_of_ac hμν
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · rw [← ht0, fAlphaPinskerLower_zero]
    exact bot_le
  by_cases hsub : t < 1 / α ∧ α < 2
  · rcases hsub with ⟨htα, hα2⟩
    rw [fAlphaPinskerLower_of_lt_one α ht_lt1,
      fAlphaPinskerLowerReal_of_lt_subcritical ht_pos.le htα hα2]
    by_cases hfin : fAlphaDiv α μ ν = ⊤
    · rw [hfin]
      exact le_top
    have hpinsker : etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv
    have hmono : klDiv μ ν ≤ renyiDiv (ENNReal.ofReal α) μ ν := by
      rw [← renyiDiv_one μ ν]
      exact renyiDiv_mono (ENNReal.one_le_ofReal.mpr hα.le)
    have hrenyi := hpinsker.trans (mul_le_mul_of_nonneg_left hmono zero_le)
    rw [renyiDiv_ofReal_eq_of_one_lt hα μ ν hfin] at hrenyi
    have hetv : etvDist μ ν ^ 2 = 2 * ENNReal.ofReal (2 * t ^ 2) := by
      have htv : etvDist μ ν = ENNReal.ofReal (2 * t) := by
        dsimp [t]
        rw [show 2 * (tvDist μ ν / 2) = tvDist μ ν by ring, tvDist,
          ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
      rw [htv, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      ring
    rw [hetv] at hrenyi
    have hle_enn := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hrenyi
    have hlog_nn : 0 ≤ (α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1) :=
      mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hα).le)
        (Real.log_nonneg (by linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)]))
    have hreal := (ENNReal.ofReal_le_ofReal_iff hlog_nn).mp hle_enn
    have hmul : 2 * (α - 1) * t ^ 2 ≤ Real.log ((fAlphaDiv α μ ν).toReal + 1) := by
      have h := mul_le_mul_of_nonneg_left hreal (sub_pos.mpr hα).le
      have h2 : (α - 1) * ((α - 1)⁻¹ * Real.log ((fAlphaDiv α μ ν).toReal + 1)) =
          Real.log ((fAlphaDiv α μ ν).toReal + 1) := by
        rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hα).ne', one_mul]
      linarith
    have hexp_le : Real.exp (2 * (α - 1) * t ^ 2) - 1 ≤ (fAlphaDiv α μ ν).toReal := by
      have hpos : 0 < (fAlphaDiv α μ ν).toReal + 1 := by
        linarith [ENNReal.toReal_nonneg (a := fAlphaDiv α μ ν)]
      linarith [Real.exp_le_exp.mpr hmul, Real.exp_log hpos]
    exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq (ENNReal.ofReal_toReal hfin)
  · classical
    obtain ⟨hA_meas, htv_sub⟩ := tvDist_div_two_eq_measureReal_sub hμν
    change t = μ.real _ - ν.real _ at htv_sub
    set A : Set X := {x | 1 ≤ (μ.rnDeriv ν x).toReal}
    let g : X → Bool := fun x ↦ if x ∈ A then true else false
    have hg : Measurable g := Measurable.ite hA_meas measurable_const measurable_const
    let P₂ : Measure Bool := μ.map g
    let Q₂ : Measure Bool := ν.map g
    have hP₂_prob : IsProbabilityMeasure P₂ :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have hQ₂_prob : IsProbabilityMeasure Q₂ :=
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
    have hg_true : g ⁻¹' {true} = A := by ext x; simp [g]
    have hg_false : g ⁻¹' {false} = Aᶜ := by ext x; simp [g]
    have hP₂_true : P₂.real {true} = μ.real A := by
      simp [P₂, Measure.real, Measure.map_apply hg (measurableSet_singleton true), hg_true]
    have hP₂_false : P₂.real {false} = 1 - μ.real A := by
      simp only [P₂, Measure.real, Measure.map_apply hg (measurableSet_singleton false), hg_false]
      rw [measure_compl hA_meas (measure_ne_top μ A), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hQ₂_true : Q₂.real {true} = ν.real A := by
      simp [Q₂, Measure.real, Measure.map_apply hg (measurableSet_singleton true), hg_true]
    have hQ₂_false : Q₂.real {false} = 1 - ν.real A := by
      simp only [Q₂, Measure.real, Measure.map_apply hg (measurableSet_singleton false), hg_false]
      rw [measure_compl hA_meas (measure_ne_top ν A), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    set p : ℝ := P₂.real {false}
    have hp₀ : 0 ≤ p := measureReal_nonneg
    have hμA_eq : μ.real A = 1 - p := by linarith [hP₂_false]
    have hνA_eq : ν.real A = 1 - p - t := by linarith [hμA_eq, htv_sub]
    have hνA_pos : 0 < ν.real A := by
      by_contra hle
      have hν0 : ν.real A = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      have hν_null : ν A = 0 :=
        (ENNReal.toReal_eq_zero_iff (ν A)).mp hν0 |>.resolve_right (measure_ne_top ν A)
      have hμ0 : μ.real A = 0 := by simp [Measure.real, hμν hν_null]
      linarith [htv_sub]
    have hp_hi : p < 1 - t := by linarith [hνA_eq, hνA_pos]
    have hbool : fAlphaDiv α P₂ Q₂ = ENNReal.ofReal (binaryPsi α p t) := by
      rw [fAlphaDiv_bool_of_pos hα (by linarith [hQ₂_false, hνA_eq])
        (by linarith [hQ₂_true, hνA_pos]), hP₂_false, hP₂_true, hQ₂_false, hQ₂_true]
      congr 1
      dsimp [binaryPsi]
      rw [show 1 - μ.real A = p by linarith [hP₂_false],
        show μ.real A = 1 - p by linarith [hP₂_false],
        show 1 - ν.real A = p + t by linarith [hνA_eq],
        show ν.real A = 1 - p - t by linarith [hνA_eq]]
    have hdpi : fAlphaDiv α P₂ Q₂ ≤ fAlphaDiv α μ ν := by
      rw [fAlphaDiv_def, fAlphaDiv_def]
      exact fDiv_map_le (convexOn_fAlphaGen (zero_lt_one.trans hα))
        (fAlphaGen_one (zero_lt_one.trans hα)) μ ν hg
    have hreal_le : fAlphaPinskerLowerReal α t ≤ binaryPsi α p t := by
      rcases lt_or_ge t (1 / α) with htα | htα
      · have hα2 : 2 ≤ α := not_lt.mp fun hlt ↦ hsub ⟨htα, hlt⟩
        rw [fAlphaPinskerLowerReal_of_lt_supercritical ht_pos.le htα hα2]
        exact binaryPsi_ge_of_two_le hα2 ht_pos hp₀ hp_hi
      · rw [fAlphaPinskerLowerReal_of_le hα htα]
        exact binaryPsi_ge_of_one_div_le hα htα ht_lt1 hp₀ hp_hi
    rw [fAlphaPinskerLower_of_lt_one α ht_lt1]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans (hbool ▸ hdpi)

/-- Real-valued $f_\alpha$-Pinsker inequality when `fAlphaDiv α μ ν ≠ ⊤`. -/
theorem fAlphaPinskerLowerReal_le_fAlphaDiv_toReal {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 1 < α) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : fAlphaDiv α μ ν ≠ ⊤) :
    fAlphaPinskerLowerReal α (tvDist μ ν / 2) ≤ (fAlphaDiv α μ ν).toReal := by
  have hμν : μ ≪ ν := by
    by_contra hnot
    rw [fAlphaDiv_def, fDiv_of_not_ac _ hnot] at hfin
    exact hfin rfl
  have hbound := fAlphaPinskerLower_le_fAlphaDiv hα μ ν
  rw [fAlphaPinskerLower_of_lt_one α (tvDist_div_two_lt_one_of_ac hμν)] at hbound
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hbound

end MainInequality

/-! ### Generalized inverse and total-variation upper bounds -/

section GeneralizedInverse

/-- Subcritical threshold constant `h₁(α) = 2 - 2 / α` for the generalized inverse
`fAlphaPinskerInvReal` when `1 < α < 2`. -/
noncomputable def fAlphaPinskerThreshOne (α : ℝ) : ℝ :=
  2 - 2 / α

/-- Definitional unfolding of `fAlphaPinskerThreshOne`. -/
theorem fAlphaPinskerThreshOne_def (α : ℝ) :
    fAlphaPinskerThreshOne α = 2 - 2 / α := by
  rfl

/-- Supercritical threshold constant `h₂(α) = (1 + 4 / α ^ 2) ^ (α - 1) - 1` for the generalized
inverse `fAlphaPinskerInvReal` when `2 ≤ α`. -/
noncomputable def fAlphaPinskerThreshTwo (α : ℝ) : ℝ :=
  (1 + 4 / α ^ 2) ^ (α - 1) - 1

/-- Definitional unfolding of `fAlphaPinskerThreshTwo`. -/
theorem fAlphaPinskerThreshTwo_def (α : ℝ) :
    fAlphaPinskerThreshTwo α = (1 + 4 / α ^ 2) ^ (α - 1) - 1 := by
  rfl

/-- Real-valued generalized inverse $g_\alpha^{-1}(s)$ for finite divergence values
$s \in \mathbb{R}$ (returning `0` for $s \le 0$). -/
noncomputable def fAlphaPinskerInvReal (α s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if α < 2 then
    if s < fAlphaPinskerThreshOne α then Real.sqrt (Real.log (s + 1) / (2 * (α - 1)))
    else max (1 - (s + 1) ^ ((1 - α)⁻¹)) (1 / α)
  else
    if s < fAlphaPinskerThreshTwo α then (1 / 2 : ℝ) * Real.sqrt ((s + 1) ^ ((α - 1)⁻¹) - 1)
    else max (1 - (s + 1) ^ ((1 - α)⁻¹)) (1 / α)

/-- Definitional unfolding of `fAlphaPinskerInvReal`. -/
theorem fAlphaPinskerInvReal_def (α s : ℝ) :
    fAlphaPinskerInvReal α s =
      if s ≤ 0 then 0
      else if α < 2 then
        if s < fAlphaPinskerThreshOne α then Real.sqrt (Real.log (s + 1) / (2 * (α - 1)))
        else max (1 - (s + 1) ^ ((1 - α)⁻¹)) (1 / α)
      else
        if s < fAlphaPinskerThreshTwo α then (1 / 2 : ℝ) * Real.sqrt ((s + 1) ^ ((α - 1)⁻¹) - 1)
        else max (1 - (s + 1) ^ ((1 - α)⁻¹)) (1 / α) := by
  rfl

/-- For `s ≤ 0`, `fAlphaPinskerInvReal α s` vanishes. -/
theorem fAlphaPinskerInvReal_of_nonpos (α : ℝ) {s : ℝ} (hs : s ≤ 0) :
    fAlphaPinskerInvReal α s = 0 := by
  rw [fAlphaPinskerInvReal_def, ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Normalization of `fAlphaPinskerInvReal` at `s = 0`. -/
@[simp, grind =]
theorem fAlphaPinskerInvReal_zero (α : ℝ) : fAlphaPinskerInvReal α 0 = 0 :=
  fAlphaPinskerInvReal_of_nonpos α le_rfl

/-- Extended generalized inverse $g_\alpha^{-1} : [0, \infty] \to [0, 1]$, taking the value `1`
at `⊤` and `fAlphaPinskerInvReal α s.toReal` for finite `s`. -/
noncomputable def fAlphaPinskerInv (α : ℝ) (s : ℝ≥0∞) : ℝ :=
  if s = ⊤ then 1 else fAlphaPinskerInvReal α s.toReal

/-- Definitional unfolding of `fAlphaPinskerInv`. -/
theorem fAlphaPinskerInv_def (α : ℝ) (s : ℝ≥0∞) :
    fAlphaPinskerInv α s = if s = ⊤ then 1 else fAlphaPinskerInvReal α s.toReal := by
  rfl

/-- Normalization of `fAlphaPinskerInv` at `0`. -/
@[simp, grind =]
theorem fAlphaPinskerInv_zero (α : ℝ) : fAlphaPinskerInv α 0 = 0 := by
  rw [fAlphaPinskerInv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h ENNReal.zero_ne_top),
    ENNReal.toReal_zero, fAlphaPinskerInvReal_zero]

/-- Value of `fAlphaPinskerInv` at `⊤`. -/
@[simp, grind =]
theorem fAlphaPinskerInv_top (α : ℝ) : fAlphaPinskerInv α ⊤ = 1 := by
  rw [fAlphaPinskerInv_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Value of `fAlphaPinskerInv` at finite `s ≠ ⊤`. -/
theorem fAlphaPinskerInv_of_ne_top (α : ℝ) {s : ℝ≥0∞} (hs : s ≠ ⊤) :
    fAlphaPinskerInv α s = fAlphaPinskerInvReal α s.toReal := by
  rw [fAlphaPinskerInv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]

/-- Nonnegativity of `fAlphaPinskerInvReal α s` for `1 < α`. -/
theorem fAlphaPinskerInvReal_nonneg {α : ℝ} (hα : 1 < α) (s : ℝ) :
    0 ≤ fAlphaPinskerInvReal α s := by
  have : 0 < α := zero_lt_one.trans hα
  rw [fAlphaPinskerInvReal_def]
  split_ifs <;> positivity

/-- Upper bound `fAlphaPinskerInvReal α s ≤ 1` for `1 < α`. -/
theorem fAlphaPinskerInvReal_le_one {α : ℝ} (hα : 1 < α) (s : ℝ) :
    fAlphaPinskerInvReal α s ≤ 1 := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have h1α_le : 1 / α ≤ 1 := (div_le_one hα₀).mpr hα.le
  rw [fAlphaPinskerInvReal_def]
  split_ifs with hs0 hα2 hth1 hth2
  · exact zero_le_one
  · have hs_pos : 0 < s := lt_of_not_ge hs0
    have hlog_le : Real.log (s + 1) ≤ s := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < s + 1)
      linarith
    have hs_lt : s < 2 * (α - 1) / α := by
      rw [fAlphaPinskerThreshOne_def] at hth1
      have h : 2 - 2 / α = 2 * (α - 1) / α := by field_simp [hα₀.ne']
      linarith
    have hdiv_le : Real.log (s + 1) / (2 * (α - 1)) ≤ 1 := by
      have h2α : 0 < 2 * (α - 1) := by linarith
      rw [div_le_one h2α]
      have h2 : 2 * (α - 1) / α < 2 * (α - 1) := div_lt_self h2α hα
      linarith
    exact (Real.sqrt_le_sqrt hdiv_le).trans_eq Real.sqrt_one
  · exact max_le (sub_le_self 1 (Real.rpow_nonneg (by linarith) _)) h1α_le
  · have hs_pos : 0 < s := lt_of_not_ge hs0
    rw [fAlphaPinskerThreshTwo_def] at hth2
    have hrpow : (s + 1) ^ ((α - 1)⁻¹) ≤ 1 + 4 / α ^ 2 := by
      have h2 := Real.rpow_le_rpow (by linarith) (by linarith : s + 1 ≤ (1 + 4 / α ^ 2) ^ (α - 1))
        (inv_nonneg.mpr (sub_pos.mpr hα).le)
      rwa [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (sub_pos.mpr hα).ne',
        Real.rpow_one] at h2
    have hsqrt : Real.sqrt ((s + 1) ^ ((α - 1)⁻¹) - 1) ≤ 2 / α :=
      (Real.sqrt_le_sqrt (by rw [show (2 / α) ^ 2 = 4 / α ^ 2 by ring]; linarith)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hhalf : (1 / 2 : ℝ) * (2 / α) = 1 / α := by ring
    linarith [h1α_le, hhalf]
  · exact max_le (sub_le_self 1 (Real.rpow_nonneg (by linarith) _)) h1α_le

/-- Nonnegativity of `fAlphaPinskerInv α s` for `1 < α`. -/
theorem fAlphaPinskerInv_nonneg {α : ℝ} (hα : 1 < α) (s : ℝ≥0∞) :
    0 ≤ fAlphaPinskerInv α s := by
  by_cases hs : s = ⊤
  · rw [hs, fAlphaPinskerInv_top]
    exact zero_le_one
  · rw [fAlphaPinskerInv_of_ne_top α hs]
    exact fAlphaPinskerInvReal_nonneg hα s.toReal

/-- Upper bound `fAlphaPinskerInv α s ≤ 1` for `1 < α`. -/
theorem fAlphaPinskerInv_le_one {α : ℝ} (hα : 1 < α) (s : ℝ≥0∞) :
    fAlphaPinskerInv α s ≤ 1 := by
  by_cases hs : s = ⊤
  · rw [hs, fAlphaPinskerInv_top]
  · rw [fAlphaPinskerInv_of_ne_top α hs]
    exact fAlphaPinskerInvReal_le_one hα s.toReal

/-- **Real-valued generalized inversion**: for `1 < α`, `0 ≤ t < 1`, and `0 ≤ s`, if
`fAlphaPinskerLowerReal α t ≤ s` then `t ≤ fAlphaPinskerInvReal α s`. -/
theorem le_fAlphaPinskerInvReal_of_fAlphaPinskerLowerReal_le {α t s : ℝ} (hα : 1 < α)
    (ht₀ : 0 ≤ t) (ht₁ : t < 1) (hs : 0 ≤ s) (hle : fAlphaPinskerLowerReal α t ≤ s) :
    t ≤ fAlphaPinskerInvReal α s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le ht₀ with rfl | ht_pos
    · rw [fAlphaPinskerInvReal_zero]
    · have hgt : 0 < fAlphaPinskerLowerReal α t := by
        simpa [fAlphaPinskerLowerReal_zero] using
          strictMonoOn_fAlphaPinskerLowerReal hα (left_mem_Ico.mpr zero_lt_one) ⟨ht₀, ht₁⟩ ht_pos
      linarith
  have ht_large : ∀ {u : ℝ}, 1 / α ≤ u → u < 1 → fAlphaPinskerLowerReal α u ≤ s →
      u ≤ max (1 - (s + 1) ^ ((1 - α)⁻¹)) (1 / α) := by
    intro u huα hu1 hu_le
    rw [fAlphaPinskerLowerReal_of_le hα huα] at hu_le
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have hrev := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos h1u _)
      (by linarith : (1 - u) ^ (1 - α) ≤ s + 1) (inv_lt_zero.mpr (sub_neg.mpr hα)).le
    rw [← Real.rpow_mul h1u.le, mul_inv_cancel₀ (sub_ne_zero.mpr hα.ne'.symm),
      Real.rpow_one] at hrev
    exact le_max_of_le_left (by linarith)
  rw [fAlphaPinskerInvReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs_pos))]
  rcases lt_or_ge α 2 with hα2 | hα2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hα2 h)]
    by_cases hth : s < fAlphaPinskerThreshOne α
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hth h)]
      have htα : t < 1 / α := by
        by_contra hnot
        rw [fAlphaPinskerLowerReal_of_le hα (not_lt.mp hnot)] at hle
        have hrpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht₁)
          (by linarith : 1 - t ≤ 1 - 1 / α) (by linarith : 1 - α ≤ 0)
        rw [fAlphaPinskerThreshOne_def] at hth
        linarith [threshOne_lt_rpow_jump hα hα2]
      rw [fAlphaPinskerLowerReal_of_lt_subcritical ht₀ htα hα2] at hle
      have hlog : 2 * (α - 1) * t ^ 2 ≤ Real.log (s + 1) := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos _) (by linarith : Real.exp (2 * (α - 1) * t ^ 2) ≤ s + 1)
      have hsq : t ^ 2 ≤ Real.log (s + 1) / (2 * (α - 1)) :=
        (le_div_iff₀' (by linarith : 0 < 2 * (α - 1))).mpr hlog
      exact (Real.sqrt_sq ht₀).symm.trans_le (Real.sqrt_le_sqrt hsq)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hth)]
      rcases lt_or_ge t (1 / α) with htα | htα
      · exact le_max_of_le_right htα.le
      · exact ht_large htα ht₁ hle
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hα2))]
    by_cases hth : s < fAlphaPinskerThreshTwo α
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hth h)]
      have htα : t < 1 / α := by
        by_contra hnot
        rw [fAlphaPinskerLowerReal_of_le hα (not_lt.mp hnot)] at hle
        have hrpow := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht₁)
          (by linarith : 1 - t ≤ 1 - 1 / α) (by linarith : 1 - α ≤ 0)
        rw [fAlphaPinskerThreshTwo_def] at hth
        linarith [threshTwo_le_rpow_jump hα2]
      rw [fAlphaPinskerLowerReal_of_lt_supercritical ht₀ htα hα2] at hle
      have hrpow := Real.rpow_le_rpow (by positivity)
        (by linarith : (4 * t ^ 2 + 1) ^ (α - 1) ≤ s + 1) (inv_nonneg.mpr (sub_pos.mpr hα).le)
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ (sub_pos.mpr hα).ne',
        Real.rpow_one] at hrpow
      have hsqrt : 2 * t ≤ Real.sqrt ((s + 1) ^ ((α - 1)⁻¹) - 1) :=
        (Real.sqrt_sq (by linarith)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hth)]
      rcases lt_or_ge t (1 / α) with htα | htα
      · exact le_max_of_le_right htα.le
      · exact ht_large htα ht₁ hle

/-- **Extended generalized inversion**: for `1 < α`, `0 ≤ t ≤ 1`, and `s : ℝ≥0∞`, if
`fAlphaPinskerLower α t ≤ s` then `t ≤ fAlphaPinskerInv α s`. -/
theorem le_fAlphaPinskerInv_of_fAlphaPinskerLower_le {α t : ℝ} {s : ℝ≥0∞} (hα : 1 < α)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hle : fAlphaPinskerLower α t ≤ s) :
    t ≤ fAlphaPinskerInv α s := by
  by_cases hs : s = ⊤
  · rw [hs, fAlphaPinskerInv_top]
    exact ht₁
  have ht_lt1 : t < 1 := by
    by_contra hnot
    rw [fAlphaPinskerLower_of_one_le α (not_lt.mp hnot), top_le_iff] at hle
    exact hs hle
  rw [fAlphaPinskerLower_of_lt_one α ht_lt1] at hle
  rw [fAlphaPinskerInv_of_ne_top α hs]
  exact le_fAlphaPinskerInvReal_of_fAlphaPinskerLowerReal_le hα ht₀ ht_lt1 ENNReal.toReal_nonneg
    ((ENNReal.ofReal_le_iff_le_toReal hs).mp hle)

private lemma tvDist_div_two_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 ≤ 1 := by
  have h := tvDist_le_add (μ := μ) (ν := ν)
  rw [probReal_univ, probReal_univ] at h
  linarith

/-- **Total-variation inversion bound**: for any probability measures `μ, ν` and `1 < α`,
`tvDist μ ν / 2 ≤ fAlphaPinskerInv α (fAlphaDiv α μ ν)`. -/
theorem tvDist_div_two_le_fAlphaPinskerInv {X : Type*} [MeasurableSpace X] {α : ℝ} (hα : 1 < α)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 ≤ fAlphaPinskerInv α (fAlphaDiv α μ ν) :=
  le_fAlphaPinskerInv_of_fAlphaPinskerLower_le hα (div_nonneg tvDist_nonneg zero_le_two)
    (tvDist_div_two_le_one μ ν) (fAlphaPinskerLower_le_fAlphaDiv hα μ ν)

/-- **Total-variation bound from a divergence upper bound**: if `fAlphaDiv α μ ν ≤ s`, then
`tvDist μ ν / 2 ≤ fAlphaPinskerInv α s`. Note that this holds directly from
`fAlphaPinskerLower_le_fAlphaDiv` even in the subcritical regime `1 < α < 2` where
`fAlphaPinskerInv α` is not globally monotone across the jump threshold `h₁(α)`. -/
theorem tvDist_div_two_le_fAlphaPinskerInv_of_le {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα : 1 < α) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : ℝ≥0∞} (hs : fAlphaDiv α μ ν ≤ s) :
    tvDist μ ν / 2 ≤ fAlphaPinskerInv α s :=
  le_fAlphaPinskerInv_of_fAlphaPinskerLower_le hα (div_nonneg tvDist_nonneg zero_le_two)
    (tvDist_div_two_le_one μ ν) ((fAlphaPinskerLower_le_fAlphaDiv hα μ ν).trans hs)

end GeneralizedInverse

/-! ### Attainment and strictness witnesses on `Bool` -/

section Witnesses

private lemma tvDist_bernoulli_three_quarter_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    P.real {true} = 3 / 4 ∧ P.real {false} = 1 / 4 ∧
      Q.real {true} = 1 / 2 ∧ Q.real {false} = 1 / 2 ∧
      tvDist P Q / 2 = 1 / 4 := by
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have hPt : P.real {true} = 3 / 4 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)
  have hPf : P.real {false} = 1 / 4 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [p]
  have hQt : Q.real {true} = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
  have hQf : Q.real {false} = 1 / 2 := by
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false)
      (by simp) rfl]
    norm_num [q]
  have htv : tvDist P Q / 2 = 1 / 4 := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool, hPt, hPf, hQt, hQf]
    norm_num
  exact ⟨hPt, hPf, hQt, hQf, htv⟩

/-- **Quadratic attainment witness (`α = 2`)**: on `Bool`, `P = Bernoulli(3/4)` and
`Q = Bernoulli(1/2)` attain exact equality `fAlphaDiv 2 P Q = fAlphaPinskerLower 2 (tvDist P Q / 2)
= 1 / 4` and `fAlphaPinskerInv 2 (fAlphaDiv 2 P Q) = 1 / 4`. -/
theorem exists_bool_fAlphaPinsker_attained_two :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ tvDist P Q / 2 = 1 / 4 ∧
      fAlphaDiv 2 P Q = 1 / 4 ∧
      fAlphaPinskerLower 2 (tvDist P Q / 2) = 1 / 4 ∧
      fAlphaDiv 2 P Q = fAlphaPinskerLower 2 (tvDist P Q / 2) ∧
      fAlphaPinskerInv 2 (fAlphaDiv 2 P Q) = 1 / 4 := by
  let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hPt, hPf, hQt, hQf, htv⟩ := tvDist_bernoulli_three_quarter_half
  have hPQ : P ≪ Q := bool_ac_of_pos (by linarith) (by linarith)
  have hfDiv : fAlphaDiv 2 P Q = 1 / 4 := by
    rw [fAlphaDiv_bool_of_pos (by norm_num : (1 : ℝ) < 2) (by linarith) (by linarith),
      hPf, hPt, hQf, hQt]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hlow : fAlphaPinskerLower 2 (tvDist P Q / 2) = 1 / 4 := by
    rw [htv, fAlphaPinskerLower_of_lt_one 2 (by norm_num),
      fAlphaPinskerLowerReal_of_lt_supercritical (by norm_num) (by norm_num) le_rfl]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hinv : fAlphaPinskerInv 2 (fAlphaDiv 2 P Q) = 1 / 4 := by
    rw [hfDiv, fAlphaPinskerInv_of_ne_top 2 (by simp), fAlphaPinskerInvReal_def,
      show (1 / 4 : ℝ≥0∞).toReal = 1 / 4 by norm_num,
      ite_eq_right_iff.mpr (fun h ↦ by norm_num at h),
      ite_eq_right_iff.mpr (fun h ↦ by norm_num at h),
      ite_eq_left_iff.mpr fun h ↦ by rw [fAlphaPinskerThreshTwo_def] at h; norm_num at h]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨P, Q, inferInstance, inferInstance, hPQ, htv, hfDiv, hlow, hfDiv.trans hlow.symm, hinv⟩

/-- **Large-variation attainment witness (`1 / α ≤ t < 1`)**: for every `1 < α` and `1 / α ≤ t < 1`,
`P = Measure.dirac true` and `Q = (t, 1 - t)` on `Bool` attain exact equality
`fAlphaDiv α P Q = fAlphaPinskerLower α t` with `tvDist P Q / 2 = t`. -/
theorem exists_bool_fAlphaPinsker_attained_of_one_div_le {α t : ℝ} (hα : 1 < α)
    (ht_lo : 1 / α ≤ t) (ht_hi : t < 1) :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ tvDist P Q / 2 = t ∧
      fAlphaDiv α P Q = fAlphaPinskerLower α t := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have ht_pos : 0 < t := (div_pos one_pos hα₀).trans_le ht_lo
  let q : unitInterval := ⟨t, ht_pos.le, ht_hi.le⟩
  let P : Measure Bool := Measure.dirac true
  let Q : Measure Bool := bernoulliMeasure false true q
  have hPt : P.real {true} = 1 := by simp [P, Measure.real]
  have hPf : P.real {false} = 0 := by simp [P, Measure.real]
  have hQf : Q.real {false} = t :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton false) rfl (by simp)
  have hQt : Q.real {true} = 1 - t :=
    bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton true) (by simp) rfl
  have hPQ : P ≪ Q := bool_ac_of_pos (hQf ▸ ht_pos) (hQt ▸ sub_pos.mpr ht_hi)
  have htv : tvDist P Q / 2 = t := by
    rw [show P = Measure.dirac true from rfl, tvDist_dirac_left true, hQt]
    ring
  have hfDiv : fAlphaDiv α P Q = fAlphaPinskerLower α t := by
    rw [fAlphaDiv_bool_of_pos hα (hQf ▸ ht_pos) (hQt ▸ sub_pos.mpr ht_hi),
      hPf, hPt, hQf, hQt, Real.zero_rpow hα₀.ne', zero_div, zero_add, Real.one_rpow, one_div,
      ← Real.rpow_neg (sub_pos.mpr ht_hi).le, neg_sub,
      fAlphaPinskerLower_of_lt_one α ht_hi, fAlphaPinskerLowerReal_of_le hα ht_lo]
  exact ⟨P, Q, inferInstance, inferInstance, hPQ, htv, hfDiv⟩

/-- **Subcritical strictness witness (`α = 3 / 2`)**: on `Bool`, `P = Bernoulli(3/4)` and
`Q = Bernoulli(1/2)` satisfy `fAlphaPinskerLower (3 / 2) (tvDist P Q / 2) < fAlphaDiv (3 / 2) P Q`
and `fAlphaDiv (3 / 2) P Q < ⊤`. -/
theorem exists_bool_fAlphaPinsker_subcritical_strict :
    ∃ (P Q : Measure Bool), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Q ∧ tvDist P Q / 2 = 1 / 4 ∧
      fAlphaPinskerLower (3 / 2) (tvDist P Q / 2) < fAlphaDiv (3 / 2) P Q ∧
      fAlphaDiv (3 / 2) P Q < ⊤ := by
  let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩
  let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hPt, hPf, hQt, hQf, htv⟩ := tvDist_bernoulli_three_quarter_half
  have hPQ : P ≪ Q := bool_ac_of_pos (by linarith) (by linarith)
  have hfDiv : fAlphaDiv (3 / 2) P Q = ENNReal.ofReal
      ((1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) +
        (3 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) - 1) := by
    rw [fAlphaDiv_bool_of_pos (by norm_num : (1 : ℝ) < 3 / 2) (by linarith) (by linarith),
      hPf, hPt, hQf, hQt]
    norm_num
  have hlow : fAlphaPinskerLower (3 / 2) (tvDist P Q / 2) =
      ENNReal.ofReal (Real.exp (1 / 16) - 1) := by
    rw [htv, fAlphaPinskerLower_of_lt_one (3 / 2) (by norm_num),
      fAlphaPinskerLowerReal_of_lt_subcritical (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hstrict : Real.exp (1 / 16) - 1 <
      (1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) +
        (3 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) - 1 := by
    have hexp : Real.exp (1 / 16) < 16 / 15 := by
      have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 16)
        (by norm_num)
      linarith
    have hsqrt_half : (7 / 10 : ℝ) < Real.sqrt (1 / 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsqrt_three_half : (6 / 5 : ℝ) < Real.sqrt (3 / 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hterm1 : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) =
        (1 / 4 : ℝ) * Real.sqrt (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, mul_div_assoc, ← Real.div_rpow (by norm_num) (by norm_num),
        show (1 / 4 : ℝ) / (1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hterm2 : (3 / 4 : ℝ) ^ (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / 2 : ℝ) =
        (3 / 4 : ℝ) * Real.sqrt (3 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, mul_div_assoc, ← Real.div_rpow (by norm_num) (by norm_num),
        show (3 / 4 : ℝ) / (1 / 2 : ℝ) = 3 / 2 by norm_num,
        show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [hterm1, hterm2]
    linarith
  have hlt : fAlphaPinskerLower (3 / 2) (tvDist P Q / 2) < fAlphaDiv (3 / 2) P Q := by
    rw [hlow, hfDiv]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (sub_pos.mpr
      (Real.one_lt_exp_iff.mpr (by norm_num))) hstrict)).mpr hstrict
  exact ⟨P, Q, inferInstance, inferInstance, hPQ, htv, hlt, hfDiv ▸ ENNReal.ofReal_lt_top⟩

end Witnesses

end PaperLib.InformationTheory
