module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Probability.Martingale.Transform.Burkholder

/-!
# Regularized Burkholder Potential and Second-Order Hessian Bound

This module develops the $\varepsilon$-regularized Burkholder Bellman potential on real inner
product spaces, together with its exact first-order gradients and the second-order Taylor step
bound derived from Wang's Hessian identity, proved under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.regNorm`: the $\varepsilon$-regularized norm
  $\sqrt{\|x\|^2 + \varepsilon^2}$.
* `PaperLib.HarmonicAnalysis.burkholderAlpha`: the sharp normalization constant
  $\alpha_p = p (1 - 1 / p)^{p - 1}$.
* `PaperLib.HarmonicAnalysis.burkholderPotentialReg`: the regularized Burkholder potential
  $U_{p, \varepsilon}(x, y)$.
* `PaperLib.HarmonicAnalysis.burkholderGradRegX`, `PaperLib.HarmonicAnalysis.burkholderGradRegY`:
  the exact gradient vectors of $U_{p, \varepsilon}$ in the $x$ and $y$ variables.
* `PaperLib.HarmonicAnalysis.burkholderPotentialRegStepConst`: the explicit second-order Taylor
  remainder constant $C_{p, \varepsilon}$.

## Main results

* `PaperLib.HarmonicAnalysis.rpow_sub_le_burkholderPotentialReg`: pointwise lower bound
  $\|y\|^p - (p - 1)^p (\|x\| + \varepsilon)^p \le U_{p, \varepsilon}(x, y)$ for $p \ge 2$.
* `PaperLib.HarmonicAnalysis.burkholderPotentialReg_zero_right`: upper bound at $y = 0$.
* `PaperLib.HarmonicAnalysis.burkholderPotentialRegStepConst_nonneg`: nonnegativity of
  `burkholderPotentialRegStepConst p ε` for $p \ge 2$ and $\varepsilon \ge 0$.
* `PaperLib.HarmonicAnalysis.burkholderPotentialReg_step_le_const`: explicit-constant
  second-order Taylor upper bound for $U_{p, \varepsilon}(x + h, y + k)$ with remainder constant
  `burkholderPotentialRegStepConst p ε`.
* `PaperLib.HarmonicAnalysis.burkholderPotentialReg_step_le`: existential second-order Taylor
  upper bound for $U_{p, \varepsilon}(x + h, y + k)$ with the sharp quadratic term
  $(p - 1)(\|k\|^2 - \|h\|^2)$ and cubic remainder of order
  $(1 + \|x\| + \|y\| + \|h\| + \|k\|)^{\max(p - 3, 0)}(\|h\| + \|k\|)^3$.

## References

* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. 12 (1984), no. 3, 647–702.
* G. Wang, *Differential subordination and strong differential subordination for continuous-time
  martingales and related sharp inequalities*, Ann. Probab. 23 (1995), no. 2, 522–551.
* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.HarmonicAnalysis

section RegularizedNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The $\varepsilon$-regularized norm $\sqrt{\|x\|^2 + \varepsilon^2}$ on a normed group. -/
def regNorm (ε : ℝ) (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

/-- The regularized norm is always nonnegative. -/
theorem regNorm_nonneg (ε : ℝ) (x : E) : 0 ≤ regNorm ε x :=
  Real.sqrt_nonneg _

/-- For $\varepsilon > 0$, the regularized norm is strictly positive. -/
theorem regNorm_pos {ε : ℝ} (hε : 0 < ε) (x : E) : 0 < regNorm ε x :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the regularized norm. -/
theorem regNorm_sq (ε : ℝ) (x : E) : regNorm ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Regularized norm at zero equals $\varepsilon$ when $\varepsilon \ge 0$. -/
@[simp]
theorem regNorm_zero {ε : ℝ} (hε : 0 ≤ ε) : regNorm ε (0 : E) = ε := by
  simp [regNorm, Real.sqrt_sq hε]

/-- Symmetry of the regularized norm under negation. -/
@[simp]
theorem regNorm_neg (ε : ℝ) (x : E) : regNorm ε (-x) = regNorm ε x := by
  simp [regNorm]

/-- The norm is bounded above by the regularized norm. -/
theorem norm_le_regNorm (ε : ℝ) (x : E) : ‖x‖ ≤ regNorm ε x := by
  rw [regNorm]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ε])

/-- The regularized norm is bounded below by $\varepsilon$. -/
theorem le_regNorm_self (ε : ℝ) (x : E) : ε ≤ regNorm ε x := by
  rw [regNorm]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x‖])

/-- For $\varepsilon \ge 0$, the regularized norm is bounded above by $\|x\| + \varepsilon$. -/
theorem regNorm_le_norm_add {ε : ℝ} (hε : 0 ≤ ε) (x : E) : regNorm ε x ≤ ‖x‖ + ε := by
  rw [regNorm]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [norm_nonneg x]

/-- Continuity of the regularized norm. -/
@[fun_prop]
theorem continuous_regNorm (ε : ℝ) : Continuous (regNorm ε : E → ℝ) :=
  ((continuous_norm.pow 2).add continuous_const).sqrt

end RegularizedNorm

/-- Directional derivative of `regNorm` along a line $t \mapsto x + t h$ for $\varepsilon > 0$. -/
theorem hasDerivAt_regNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (x h : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ regNorm ε (x + τ • h))
      (inner ℝ (x + t • h) h / regNorm ε (x + t • h)) t := by
  have hpoly : (fun τ : ℝ ↦ ‖x + τ • h‖ ^ 2) =
      fun τ : ℝ ↦ ‖x‖ ^ 2 + 2 * inner ℝ x h * τ + ‖h‖ ^ 2 * τ ^ 2 := by
    ext τ
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd_sq : HasDerivAt (fun τ : ℝ ↦ ‖x + τ • h‖ ^ 2) (2 * inner ℝ (x + t • h) h) t := by
    rw [hpoly]
    refine (((hasDerivAt_const t (‖x‖ ^ 2)).add
      ((hasDerivAt_id t).const_mul (2 * inner ℝ x h))).add
      (((hasDerivAt_id t).pow 2).const_mul (‖h‖ ^ 2))).congr_deriv ?_
    rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial, id_eq]
    ring
  have hpos : 0 < ‖x + t • h‖ ^ 2 + ε ^ 2 := by positivity
  refine ((hd_sq.add_const (ε ^ 2)).sqrt hpos.ne').congr_deriv ?_
  rw [regNorm]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

section PotentialAndGradient

/-- Sharp Burkholder normalization constant $\alpha_p = p (1 - 1 / p)^{p - 1}$. -/
def burkholderAlpha (p : ℝ) : ℝ :=
  p * (1 - 1 / p) ^ (p - 1)

/-- For $p \ge 1$, `burkholderAlpha p` is nonnegative. -/
theorem burkholderAlpha_nonneg {p : ℝ} (hp : 1 ≤ p) : 0 ≤ burkholderAlpha p := by
  unfold burkholderAlpha
  have h1 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr (div_le_one_of_le₀ hp (by linarith))
  exact mul_nonneg (by linarith) (Real.rpow_nonneg h1 _)

/-- For $p > 1$, `burkholderAlpha p` is strictly positive. -/
theorem burkholderAlpha_pos {p : ℝ} (hp : 1 < p) : 0 < burkholderAlpha p := by
  unfold burkholderAlpha
  have h1 : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos h1 _)

/-- At $p = 2$, `burkholderAlpha 2 = 1`. -/
@[simp]
theorem burkholderAlpha_two : burkholderAlpha 2 = 1 := by
  unfold burkholderAlpha
  norm_num

/-- The $\varepsilon$-regularized Burkholder Bellman potential
$U_{p, \varepsilon}(x, y) = \alpha_p (\|y\|_\varepsilon - (p - 1)\|x\|_\varepsilon)
(\|x\|_\varepsilon + \|y\|_\varepsilon)^{p - 1}$. -/
def burkholderPotentialReg {E : Type*} [NormedAddCommGroup E] (p ε : ℝ) (x y : E) : ℝ :=
  burkholderAlpha p * (regNorm ε y - (p - 1) * regNorm ε x) *
    (regNorm ε x + regNorm ε y) ^ (p - 1)

/-- Continuity of `burkholderPotentialReg` in $(x, y)$ when $p \ge 1$. -/
@[fun_prop]
theorem continuous_burkholderPotentialReg {E : Type*} [NormedAddCommGroup E]
    {p ε : ℝ} (hp : 1 ≤ p) :
    Continuous (fun z : E × E ↦ burkholderPotentialReg p ε z.1 z.2) := by
  unfold burkholderPotentialReg
  have hr : Continuous (fun z : E × E ↦ regNorm ε z.1) :=
    (continuous_regNorm ε).comp continuous_fst
  have hs : Continuous (fun z : E × E ↦ regNorm ε z.2) :=
    (continuous_regNorm ε).comp continuous_snd
  refine (continuous_const.mul (hs.sub (continuous_const.mul hr))).mul ?_
  exact (hr.add hs).rpow_const (fun _ ↦ Or.inr (by linarith))

/-- Exact $x$-gradient vector of `burkholderPotentialReg p ε` at $(x, y)$. -/
def burkholderGradRegX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p ε : ℝ) (x y : E) : E :=
  (-burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 2)) • x

/-- Exact $y$-gradient vector of `burkholderPotentialReg p ε` at $(x, y)$. -/
def burkholderGradRegY {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p ε : ℝ) (x y : E) : E :=
  (burkholderAlpha p * p * (regNorm ε y - (p - 2) * regNorm ε x) *
    (regNorm ε x + regNorm ε y) ^ (p - 2) / regNorm ε y) • y

/-- Norm bound on the $x$-gradient `burkholderGradRegX`. -/
theorem norm_burkholderGradRegX_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ} (hp : 1 ≤ p) (ε : ℝ) (x y : E) :
    ‖burkholderGradRegX p ε x y‖ ≤
      burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
  unfold burkholderGradRegX
  have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg hp
  have hr : 0 ≤ regNorm ε x := regNorm_nonneg ε x
  have hs : 0 ≤ regNorm ε y := regNorm_nonneg ε y
  have hrs : 0 ≤ regNorm ε x + regNorm ε y := add_nonneg hr hs
  rcases hrs.eq_or_lt with h0 | hpos
  · have hrx : regNorm ε x = 0 := by linarith
    have hx : ‖x‖ = 0 := le_antisymm ((norm_le_regNorm ε x).trans_eq hrx) (norm_nonneg x)
    rw [norm_eq_zero.mp hx, smul_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hα (by linarith)) (by linarith))
      (Real.rpow_nonneg (add_nonneg (regNorm_nonneg ε 0) hs) _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (by linarith)) (by linarith))
      (Real.rpow_nonneg hrs _))]
  have hmul : ‖x‖ ≤ regNorm ε x + regNorm ε y :=
    (norm_le_regNorm ε x).trans (le_add_of_nonneg_right hs)
  have hcoeff : 0 ≤ burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hα (by linarith)) (by linarith))
      (Real.rpow_nonneg hrs _)
  calc
    -(-burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 2)) * ‖x‖
      = burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 2) * ‖x‖ := by ring
    _ ≤ burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 2) *
          (regNorm ε x + regNorm ε y) := mul_le_mul_of_nonneg_left hmul hcoeff
    _ = burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
        rw [mul_assoc, ← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]

/-- Norm bound on the $y$-gradient `burkholderGradRegY`. -/
theorem norm_burkholderGradRegY_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y : E) :
    ‖burkholderGradRegY p ε x y‖ ≤
      burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
  unfold burkholderGradRegY
  have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg (by linarith)
  have hr : 0 < regNorm ε x := regNorm_pos hε x
  have hs : 0 < regNorm ε y := regNorm_pos hε y
  have hrs : 0 < regNorm ε x + regNorm ε y := add_pos hr hs
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs]
  have hy_le : ‖y‖ / regNorm ε y ≤ 1 := (div_le_one hs).mpr (norm_le_regNorm ε y)
  have hcoef : |burkholderAlpha p * p * (regNorm ε y - (p - 2) * regNorm ε x) *
      (regNorm ε x + regNorm ε y) ^ (p - 2)| ≤
      burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg (by linarith : 0 ≤ p),
      abs_of_nonneg (Real.rpow_nonneg hrs.le _)]
    have habs : |regNorm ε y - (p - 2) * regNorm ε x| ≤
        (p - 1) * (regNorm ε x + regNorm ε y) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [hr.le, hs.le]
      · nlinarith [hr.le, hs.le]
    calc
      burkholderAlpha p * p * |regNorm ε y - (p - 2) * regNorm ε x| *
          (regNorm ε x + regNorm ε y) ^ (p - 2)
        ≤ burkholderAlpha p * p * ((p - 1) * (regNorm ε x + regNorm ε y)) *
            (regNorm ε x + regNorm ε y) ^ (p - 2) := by
          gcongr
      _ = burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
          rw [show burkholderAlpha p * p * ((p - 1) * (regNorm ε x + regNorm ε y)) *
              (regNorm ε x + regNorm ε y) ^ (p - 2) =
            burkholderAlpha p * p * (p - 1) *
              ((regNorm ε x + regNorm ε y) ^ (p - 2) * (regNorm ε x + regNorm ε y)) by ring]
          rw [← Real.rpow_add_one hrs.ne', show p - 2 + 1 = p - 1 by ring]
  calc
    |burkholderAlpha p * p * (regNorm ε y - (p - 2) * regNorm ε x) *
        (regNorm ε x + regNorm ε y) ^ (p - 2)| / regNorm ε y * ‖y‖
      = |burkholderAlpha p * p * (regNorm ε y - (p - 2) * regNorm ε x) *
          (regNorm ε x + regNorm ε y) ^ (p - 2)| * (‖y‖ / regNorm ε y) := by ring
    _ ≤ |burkholderAlpha p * p * (regNorm ε y - (p - 2) * regNorm ε x) *
          (regNorm ε x + regNorm ε y) ^ (p - 2)| * 1 := by gcongr
    _ ≤ burkholderAlpha p * p * (p - 1) * (regNorm ε x + regNorm ε y) ^ (p - 1) := by
        simpa using hcoef

end PotentialAndGradient

section MajorizationAndZero

variable {E : Type*} [NormedAddCommGroup E]

/-- Pointwise lower bound by the regularized Burkholder potential for $p \ge 2$ and
$\varepsilon > 0$: $\|y\|^p - (p - 1)^p (\|x\| + \varepsilon)^p \le U_{p, \varepsilon}(x, y)$. -/
theorem rpow_sub_le_burkholderPotentialReg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y : E) :
    ‖y‖ ^ p - (p - 1) ^ p * (‖x‖ + ε) ^ p ≤ burkholderPotentialReg p ε x y := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hr : 0 ≤ regNorm ε x := regNorm_nonneg ε x
  have hs : 0 ≤ regNorm ε y := regNorm_nonneg ε y
  have hburk := MeasureTheory.burkholder_rpow_sub_le hp1 hr hs
  rw [MeasureTheory.burkholderStar_eq_left hp] at hburk
  have hy_pow : ‖y‖ ^ p ≤ regNorm ε y ^ p :=
    Real.rpow_le_rpow (norm_nonneg y) (norm_le_regNorm ε y) hp0
  have hx_pow : regNorm ε x ^ p ≤ (‖x‖ + ε) ^ p :=
    Real.rpow_le_rpow hr (regNorm_le_norm_add hε.le x) hp0
  have hpm1_pow : 0 ≤ (p - 1) ^ p := Real.rpow_nonneg (by linarith) p
  unfold burkholderPotentialReg burkholderAlpha
  nlinarith [mul_le_mul_of_nonneg_left hx_pow hpm1_pow]

/-- Upper bound for the regularized Burkholder potential when $y = 0$. -/
theorem burkholderPotentialReg_zero_right {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x : E) :
    burkholderPotentialReg p ε x 0 ≤ burkholderAlpha p * ε * (regNorm ε x + ε) ^ (p - 1) := by
  unfold burkholderPotentialReg
  rw [regNorm_zero hε.le]
  have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg (by linarith)
  have hpow : 0 ≤ (regNorm ε x + ε) ^ (p - 1) :=
    Real.rpow_nonneg (add_nonneg (regNorm_nonneg ε x) hε.le) _
  have hsub : ε - (p - 1) * regNorm ε x ≤ ε := by
    linarith [mul_nonneg (by linarith : 0 ≤ p - 1) (regNorm_nonneg ε x)]
  nlinarith [mul_nonneg hα hpow]

end MajorizationAndZero

/-- Explicit second-order Taylor remainder constant for `burkholderPotentialReg`:
$\frac{1}{2} \alpha_p p (p - 1)(p - 2)
\max\bigl((1 + 2\varepsilon)^{p - 3}, (2\varepsilon)^{p - 3}\bigr)$. -/
def burkholderPotentialRegStepConst (p ε : ℝ) : ℝ :=
  (1 / 2) * burkholderAlpha p * p * (p - 1) * (p - 2) *
    max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3))

/-- For $p \ge 2$ and $\varepsilon \ge 0$, `burkholderPotentialRegStepConst p ε` is
nonnegative. -/
theorem burkholderPotentialRegStepConst_nonneg {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 ≤ ε) :
    0 ≤ burkholderPotentialRegStepConst p ε := by
  unfold burkholderPotentialRegStepConst
  have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg (by linarith)
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hα)
    (by linarith)) (by linarith)) (by linarith))
    (le_max_of_le_left (Real.rpow_nonneg (by positivity) _))

section SecondOrderStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma regNorm_deriv_sq_le {ε : ℝ} (hε : 0 < ε) (x h : E) (t : ℝ) :
    (inner ℝ (x + t • h) h / regNorm ε (x + t • h)) ^ 2 ≤ ‖h‖ ^ 2 := by
  have hr : 0 < regNorm ε (x + t • h) := regNorm_pos hε (x + t • h)
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr), regNorm_sq]
  have hsq : inner ℝ (x + t • h) h ^ 2 ≤ (‖x + t • h‖ * ‖h‖) ^ 2 := by
    rw [← sq_abs (inner ℝ (x + t • h) h)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (x + t • h) h) 2
  nlinarith [sq_nonneg ε, sq_nonneg ‖h‖]

private lemma abs_regNorm_deriv_le {ε : ℝ} (hε : 0 < ε) (x h : E) (t : ℝ) :
    |inner ℝ (x + t • h) h / regNorm ε (x + t • h)| ≤ ‖h‖ := by
  have hsq : |inner ℝ (x + t • h) h / regNorm ε (x + t • h)| ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [sq_abs]
    exact regNorm_deriv_sq_le hε x h t
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg h)).2

private lemma hasDerivAt_regNorm_deriv {ε : ℝ} (hε : 0 < ε) (x h : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ inner ℝ (x + τ • h) h / regNorm ε (x + τ • h))
      ((‖h‖ ^ 2 - (inner ℝ (x + t • h) h / regNorm ε (x + t • h)) ^ 2) /
        regNorm ε (x + t • h)) t := by
  have hnum : HasDerivAt (fun τ : ℝ ↦ inner ℝ (x + τ • h) h) (‖h‖ ^ 2) t := by
    have heq : (fun τ : ℝ ↦ inner ℝ (x + τ • h) h) = fun τ ↦ inner ℝ x h + τ * ‖h‖ ^ 2 := by
      ext τ
      rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp
    rw [heq]
    exact (((hasDerivAt_id t).mul_const (‖h‖ ^ 2)).const_add (inner ℝ x h)).congr_deriv (by ring)
  have hr : 0 < regNorm ε (x + t • h) := regNorm_pos hε (x + t • h)
  refine (hnum.div (hasDerivAt_regNorm hε x h t) hr.ne').congr_deriv ?_
  field_simp [hr.ne']

private noncomputable def potRegDeriv (p ε : ℝ) (x y h k : E) (t : ℝ) : ℝ :=
  let r := regNorm ε (x + t • h)
  let s := regNorm ε (y + t • k)
  let u := inner ℝ (x + t • h) h / r
  let v := inner ℝ (y + t • k) k / s
  burkholderAlpha p * p * (r + s) ^ (p - 2) * (-(p - 1) * r * u + (s - (p - 2) * r) * v)

private noncomputable def potRegDeriv2 (p ε : ℝ) (x y h k : E) (t : ℝ) : ℝ :=
  let r := regNorm ε (x + t • h)
  let s := regNorm ε (y + t • k)
  let u := inner ℝ (x + t • h) h / r
  let v := inner ℝ (y + t • k) k / s
  let u' := (‖h‖ ^ 2 - u ^ 2) / r
  let v' := (‖k‖ ^ 2 - v ^ 2) / s
  burkholderAlpha p * p *
    ((p - 2) * (r + s) ^ (p - 3) * (u + v) * (-(p - 1) * r * u + (s - (p - 2) * r) * v) +
      (r + s) ^ (p - 2) *
        ((-(p - 1) * u * u - (p - 1) * r * u') +
          ((v - (p - 2) * u) * v + (s - (p - 2) * r) * v')))

private lemma hasDerivAt_potRegLine (p : ℝ) {ε : ℝ} (hε : 0 < ε) (x y h k : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ burkholderPotentialReg p ε (x + τ • h) (y + τ • k))
      (potRegDeriv p ε x y h k t) t := by
  have hr := hasDerivAt_regNorm hε x h t
  have hs := hasDerivAt_regNorm hε y k t
  have hrs_pos := add_pos (regNorm_pos hε (x + t • h)) (regNorm_pos hε (y + t • k))
  have hpow : (regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 1) =
      (regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) *
        (regNorm ε (x + t • h) + regNorm ε (y + t • k)) := by
    rw [← Real.rpow_add_one hrs_pos.ne']
    ring_nf
  have hmain := ((hs.sub (hr.const_mul (p - 1))).const_mul (burkholderAlpha p)).mul
    ((hr.add hs).rpow_const (p := p - 1) (Or.inl hrs_pos.ne'))
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
  · simp [burkholderPotentialReg, mul_assoc]
  · simp only [potRegDeriv, Pi.add_apply, Pi.sub_apply, show p - 1 - 1 = p - 2 by ring, hpow]
    ring

private lemma potRegDeriv_zero {ε : ℝ} (hε : 0 < ε) (p : ℝ) (x y h k : E) :
    potRegDeriv p ε x y h k 0 =
      inner ℝ (burkholderGradRegX p ε x y) h + inner ℝ (burkholderGradRegY p ε x y) k := by
  have hr : regNorm ε x ≠ 0 := (regNorm_pos hε x).ne'
  have hs : regNorm ε y ≠ 0 := (regNorm_pos hε y).ne'
  simp only [potRegDeriv, burkholderGradRegX, burkholderGradRegY, zero_smul, add_zero,
    inner_smul_left, conj_trivial]
  field_simp [hr, hs]

/-- Directional derivative of `burkholderPotentialReg` at $t = 0$ in terms of the gradient vectors
`burkholderGradRegX` and `burkholderGradRegY`. -/
theorem hasDerivAt_burkholderPotentialReg_zero (p : ℝ) {ε : ℝ} (hε : 0 < ε) (x y h k : E) :
    HasDerivAt (fun τ : ℝ ↦ burkholderPotentialReg p ε (x + τ • h) (y + τ • k))
      (inner ℝ (burkholderGradRegX p ε x y) h + inner ℝ (burkholderGradRegY p ε x y) k)
      (0 : ℝ) := by
  rw [← potRegDeriv_zero hε p x y h k]
  exact hasDerivAt_potRegLine p hε x y h k 0

private lemma hasDerivAt_potRegDeriv (p : ℝ) {ε : ℝ} (hε : 0 < ε) (x y h k : E) (t : ℝ) :
    HasDerivAt (potRegDeriv p ε x y h k) (potRegDeriv2 p ε x y h k t) t := by
  have hr := hasDerivAt_regNorm hε x h t
  have hs := hasDerivAt_regNorm hε y k t
  have hu := hasDerivAt_regNorm_deriv hε x h t
  have hw := hasDerivAt_regNorm_deriv hε y k t
  have hrs_pos := add_pos (regNorm_pos hε (x + t • h)) (regNorm_pos hε (y + t • k))
  have hpow := (hr.add hs).rpow_const (p := p - 2) (Or.inl hrs_pos.ne')
  have hterm1 := (hr.const_mul (-(p - 1))).mul hu
  have hterm2 := (hs.sub (hr.const_mul (p - 2))).mul hw
  have hmain := (hpow.const_mul (burkholderAlpha p * p)).mul (hterm1.add hterm2)
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_) |>.congr_deriv ?_
  · simp [potRegDeriv, mul_assoc]
  · simp only [potRegDeriv2, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      show p - 2 - 1 = p - 3 by ring]
    ring

private lemma potRegDeriv2_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y h k : E) (t : ℝ) :
    potRegDeriv2 p ε x y h k t ≤
      burkholderAlpha p * p * (p - 1) *
        (regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) := by
  dsimp only [potRegDeriv2]
  set r := regNorm ε (x + t • h)
  set s := regNorm ε (y + t • k)
  set u := inner ℝ (x + t • h) h / r
  set v := inner ℝ (y + t • k) k / s
  have hr : 0 < r := regNorm_pos hε (x + t • h)
  have hs : 0 < s := regNorm_pos hε (y + t • k)
  have hrs : 0 < r + s := add_pos hr hs
  have hαp : 0 ≤ burkholderAlpha p * p :=
    mul_nonneg (burkholderAlpha_nonneg (by linarith)) (by linarith)
  have hv_le : v ^ 2 ≤ ‖k‖ ^ 2 := regNorm_deriv_sq_le hε y k t
  have hpow : (r + s) ^ (p - 2) = (r + s) ^ (p - 3) * (r + s) := by
    rw [← Real.rpow_add_one hrs.ne']
    ring_nf
  have hr_cancel : -(p - 1) * u * u - (p - 1) * r * ((‖h‖ ^ 2 - u ^ 2) / r) =
      -(p - 1) * u * u - (p - 1) * (‖h‖ ^ 2 - u ^ 2) := by
    field_simp [hr.ne']
  have hs_bound : (s - (p - 2) * r) * ((‖k‖ ^ 2 - v ^ 2) / s) ≤ ‖k‖ ^ 2 - v ^ 2 := by
    have hcoef : s - (p - 2) * r ≤ s := by
      linarith [mul_nonneg (show 0 ≤ p - 2 by linarith) hr.le]
    have hnn : 0 ≤ (‖k‖ ^ 2 - v ^ 2) / s := div_nonneg (sub_nonneg.mpr hv_le) hs.le
    calc
      (s - (p - 2) * r) * ((‖k‖ ^ 2 - v ^ 2) / s)
        ≤ s * ((‖k‖ ^ 2 - v ^ 2) / s) := mul_le_mul_of_nonneg_right hcoef hnn
      _ = ‖k‖ ^ 2 - v ^ 2 := by field_simp [hs.ne']
  have hquad_pos : 0 ≤ (p - 1) * (p - 2) * r * (r + s) ^ (p - 3) * (u + v) ^ 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le)
      (Real.rpow_nonneg hrs.le _)) (sq_nonneg _)
  have hquad_v : -(p - 1) * ‖h‖ ^ 2 + ‖k‖ ^ 2 + (p - 2) * v ^ 2 ≤
      (p - 1) * (‖k‖ ^ 2 - ‖h‖ ^ 2) := by
    nlinarith [show 0 ≤ p - 2 by linarith]
  have hinner : (p - 2) * (r + s) ^ (p - 3) * (u + v) *
        (-(p - 1) * r * u + (s - (p - 2) * r) * v) +
      (r + s) ^ (p - 2) *
        ((-(p - 1) * u * u - (p - 1) * r * ((‖h‖ ^ 2 - u ^ 2) / r)) +
          ((v - (p - 2) * u) * v + (s - (p - 2) * r) * ((‖k‖ ^ 2 - v ^ 2) / s))) ≤
      (r + s) ^ (p - 2) * ((p - 1) * (‖k‖ ^ 2 - ‖h‖ ^ 2)) := by
    have hstep1 := mul_le_mul_of_nonneg_left hs_bound (Real.rpow_nonneg hrs.le (p - 2))
    have hstep2 := mul_le_mul_of_nonneg_left hquad_v (Real.rpow_nonneg hrs.le (p - 2))
    rw [hr_cancel]
    rw [hpow] at hstep1 hstep2 ⊢
    linarith
  calc
    burkholderAlpha p * p *
        ((p - 2) * (r + s) ^ (p - 3) * (u + v) * (-(p - 1) * r * u + (s - (p - 2) * r) * v) +
          (r + s) ^ (p - 2) *
            ((-(p - 1) * u * u - (p - 1) * r * ((‖h‖ ^ 2 - u ^ 2) / r)) +
              ((v - (p - 2) * u) * v + (s - (p - 2) * r) * ((‖k‖ ^ 2 - v ^ 2) / s))))
      ≤ burkholderAlpha p * p * ((r + s) ^ (p - 2) * ((p - 1) * (‖k‖ ^ 2 - ‖h‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hinner hαp
    _ = burkholderAlpha p * p * (p - 1) * (r + s) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) := by ring

private lemma rpow_sub_two_diff_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (x y h k : E)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) -
        (regNorm ε x + regNorm ε y) ^ (p - 2)| ≤
      (p - 2) * max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
        (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) := by
  let σ : ℝ → ℝ := fun τ ↦ regNorm ε (x + τ • h) + regNorm ε (y + τ • k)
  let σ' : ℝ → ℝ := fun τ ↦
    inner ℝ (x + τ • h) h / regNorm ε (x + τ • h) +
      inner ℝ (y + τ • k) k / regNorm ε (y + τ • k)
  let ψ : ℝ → ℝ := fun τ ↦ σ τ ^ (p - 2)
  let ψ' : ℝ → ℝ := fun τ ↦ (p - 2) * σ τ ^ (p - 3) * σ' τ
  rw [show (regNorm ε x + regNorm ε y) ^ (p - 2) = ψ 0 by simp [ψ, σ],
    show (regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) = ψ t by rfl]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp only [sub_self, abs_zero]
    positivity
  have hσ_pos : ∀ τ, 0 < σ τ := fun τ ↦
    add_pos (regNorm_pos hε (x + τ • h)) (regNorm_pos hε (y + τ • k))
  have hψ_deriv : ∀ τ, HasDerivAt ψ (ψ' τ) τ := fun τ ↦ by
    have hσ_d : HasDerivAt σ (σ' τ) τ :=
      (hasDerivAt_regNorm hε x h τ).add (hasDerivAt_regNorm hε y k τ)
    refine (hσ_d.rpow_const (p := p - 2) (Or.inl (hσ_pos τ).ne')).congr_deriv ?_
    dsimp only [ψ']
    rw [show p - 2 - 1 = p - 3 by ring]
    ring
  obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht_pos
    (fun τ _ ↦ (hψ_deriv τ).continuousAt.continuousWithinAt) (fun τ _ ↦ hψ_deriv τ)
  have hdiff : ψ t - ψ 0 = ψ' ξ * t := by
    rw [sub_zero] at hmvt
    field_simp [ht_pos.ne'] at hmvt ⊢
    linarith
  have hσ'_bd : |σ' ξ| ≤ ‖h‖ + ‖k‖ :=
    (abs_add_le _ _).trans
      (add_le_add (abs_regNorm_deriv_le hε x h ξ) (abs_regNorm_deriv_le hε y k ξ))
  have hξ_Icc : 0 ≤ ξ ∧ ξ ≤ 1 := ⟨hξ.1.le, hξ.2.le.trans ht1⟩
  have hσ_lower : 2 * ε ≤ σ ξ := by
    have hx := le_regNorm_self ε (x + ξ • h)
    have hy := le_regNorm_self ε (y + ξ • k)
    dsimp only [σ]
    linarith
  have hσ_upper : σ ξ ≤ (1 + 2 * ε) * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) := by
    have h1 : regNorm ε (x + ξ • h) ≤ ‖x‖ + ‖h‖ + ε := by
      calc
        regNorm ε (x + ξ • h) ≤ ‖x + ξ • h‖ + ε := regNorm_le_norm_add hε.le _
        _ ≤ ‖x‖ + ‖ξ • h‖ + ε := by gcongr; exact norm_add_le _ _
        _ = ‖x‖ + |ξ| * ‖h‖ + ε := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ‖h‖ + ε := by
            gcongr; rw [abs_of_nonneg hξ_Icc.1]; exact hξ_Icc.2
        _ = ‖x‖ + ‖h‖ + ε := by ring
    have h2 : regNorm ε (y + ξ • k) ≤ ‖y‖ + ‖k‖ + ε := by
      calc
        regNorm ε (y + ξ • k) ≤ ‖y + ξ • k‖ + ε := regNorm_le_norm_add hε.le _
        _ ≤ ‖y‖ + ‖ξ • k‖ + ε := by gcongr; exact norm_add_le _ _
        _ = ‖y‖ + |ξ| * ‖k‖ + ε := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖y‖ + 1 * ‖k‖ + ε := by
            gcongr; rw [abs_of_nonneg hξ_Icc.1]; exact hξ_Icc.2
        _ = ‖y‖ + ‖k‖ + ε := by ring
    dsimp only [σ]
    nlinarith
  have hpow_bd : σ ξ ^ (p - 3) ≤
      max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
        (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 := by
    rcases le_total 3 p with hp3 | hp3
    · have hmax : max (p - 3) 0 = p - 3 := max_eq_left (by linarith)
      rw [hmax]
      calc
        σ ξ ^ (p - 3) ≤ ((1 + 2 * ε) * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖)) ^ (p - 3) :=
          Real.rpow_le_rpow (hσ_pos ξ).le hσ_upper (by linarith)
        _ = (1 + 2 * ε) ^ (p - 3) * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ (p - 3) :=
          Real.mul_rpow (by positivity) (by positivity)
        _ ≤ max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
              (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ (p - 3) := by
          gcongr
          exact le_max_left _ _
    · have hmax : max (p - 3) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, Real.rpow_zero, mul_one]
      have hle : σ ξ ^ (p - 3) ≤ (2 * ε) ^ (p - 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hσ_lower (by linarith)
      exact hle.trans (le_max_right _ _)
  rw [hdiff, abs_mul, abs_of_nonneg ht0]
  calc
    |ψ' ξ| * t ≤ |ψ' ξ| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
    _ = (p - 2) * σ ξ ^ (p - 3) * |σ' ξ| := by
        dsimp only [ψ']
        rw [mul_one, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p - 2),
          abs_of_nonneg (Real.rpow_nonneg (hσ_pos ξ).le _)]
    _ ≤ (p - 2) * (max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
          (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0) * (‖h‖ + ‖k‖) := by
        gcongr
    _ = (p - 2) * max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
          (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) := by ring

/-- **Explicit-constant second-order step bound for the regularized Burkholder potential**:
for $p \ge 2$, $\varepsilon > 0$, and $x, y, h, k \in E$,
$U_{p, \varepsilon}(x + h, y + k) \le U_{p, \varepsilon}(x, y) +
\langle \nabla_x U_{p, \varepsilon}(x, y), h \rangle +
\langle \nabla_y U_{p, \varepsilon}(x, y), k \rangle +
\frac{1}{2} \alpha_p p(p - 1)(\|x\|_\varepsilon + \|y\|_\varepsilon)^{p - 2}
(\|k\|^2 - \|h\|^2) + C_{p, \varepsilon}
(1 + \|x\| + \|y\| + \|h\| + \|k\|)^{\max(p - 3, 0)} (\|h\| + \|k\|)^3$,
where $C_{p, \varepsilon} =$ `burkholderPotentialRegStepConst p ε`. -/
theorem burkholderPotentialReg_step_le_const {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (x y h k : E) :
    burkholderPotentialReg p ε (x + h) (y + k) ≤
      burkholderPotentialReg p ε x y +
        inner ℝ (burkholderGradRegX p ε x y) h + inner ℝ (burkholderGradRegY p ε x y) k +
        (1 / 2) * burkholderAlpha p * p * (p - 1) *
          (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
        burkholderPotentialRegStepConst p ε *
          (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ (max (p - 3) 0) * (‖h‖ + ‖k‖) ^ 3 := by
  let C : ℝ := burkholderPotentialRegStepConst p ε
  have hα : 0 ≤ burkholderAlpha p := burkholderAlpha_nonneg (by linarith)
  let A : ℝ := burkholderAlpha p * p * (p - 1) *
    (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
    2 * C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3
  let g : ℝ → ℝ := fun t ↦ burkholderPotentialReg p ε (x + t • h) (y + t • k)
  let G : ℝ → ℝ := fun t ↦ g t - g 0 - potRegDeriv p ε x y h k 0 * t - (1 / 2) * A * t ^ 2
  let G' : ℝ → ℝ := fun t ↦ potRegDeriv p ε x y h k t - potRegDeriv p ε x y h k 0 - A * t
  have hG_deriv : ∀ t, HasDerivAt G (G' t) t := fun t ↦ by
    have hg := hasDerivAt_potRegLine p hε x y h k t
    have ht1 : HasDerivAt (fun τ : ℝ ↦ g τ - g 0 - potRegDeriv p ε x y h k 0 * τ)
        (potRegDeriv p ε x y h k t - potRegDeriv p ε x y h k 0) t := by
      refine ((hg.sub_const (g 0)).fun_sub
        ((hasDerivAt_id' t).const_mul (potRegDeriv p ε x y h k 0))).congr_deriv ?_
      ring
    have ht2 : HasDerivAt (fun τ : ℝ ↦ (1 / 2) * A * τ ^ 2) (A * t) t := by
      refine (((hasDerivAt_id' t).pow 2).const_mul ((1 / 2) * A)).congr_deriv ?_
      norm_num
      ring
    exact ht1.fun_sub ht2
  have hG'_deriv : ∀ t, HasDerivAt G' (potRegDeriv2 p ε x y h k t - A) t := fun t ↦ by
    have hd := (hasDerivAt_potRegDeriv p hε x y h k t).sub_const (potRegDeriv p ε x y h k 0)
    have ht := (hasDerivAt_id' t).const_mul A
    refine (hd.fun_sub ht).congr_deriv ?_
    ring
  have hG''_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, potRegDeriv2 p ε x y h k t - A ≤ 0 := fun t ht ↦ by
    have h1 := potRegDeriv2_le hp hε x y h k t
    have hdiff := rpow_sub_two_diff_le hp hε x y h k ht.1 ht.2
    have hnorm_sq : |‖k‖ ^ 2 - ‖h‖ ^ 2| ≤ (‖h‖ + ‖k‖) ^ 2 := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg h, norm_nonneg k]
    have hprod : ((regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) -
        (regNorm ε x + regNorm ε y) ^ (p - 2)) * (‖k‖ ^ 2 - ‖h‖ ^ 2) ≤
        (p - 2) * max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
          (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3 := by
      calc
        ((regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) -
            (regNorm ε x + regNorm ε y) ^ (p - 2)) * (‖k‖ ^ 2 - ‖h‖ ^ 2)
          ≤ |((regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) -
              (regNorm ε x + regNorm ε y) ^ (p - 2)) * (‖k‖ ^ 2 - ‖h‖ ^ 2)| := le_abs_self _
        _ = |(regNorm ε (x + t • h) + regNorm ε (y + t • k)) ^ (p - 2) -
              (regNorm ε x + regNorm ε y) ^ (p - 2)| * |‖k‖ ^ 2 - ‖h‖ ^ 2| := abs_mul _ _
        _ ≤ ((p - 2) * max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
              (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖)) *
              (‖h‖ + ‖k‖) ^ 2 := by
            gcongr
        _ = (p - 2) * max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
              (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3 := by ring
    have hcoef : 0 ≤ burkholderAlpha p * p * (p - 1) :=
      mul_nonneg (mul_nonneg hα (by linarith)) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hprod hcoef
    have hC_rhs : burkholderAlpha p * p * (p - 1) * ((p - 2) *
          max ((1 + 2 * ε) ^ (p - 3)) ((2 * ε) ^ (p - 3)) *
          (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3) =
        2 * C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ max (p - 3) 0 * (‖h‖ + ‖k‖) ^ 3 := by
      dsimp only [C, burkholderPotentialRegStepConst]; ring
    dsimp only [A]
    linarith
  have hG'_anti : AntitoneOn G' (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hG'_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hG'_deriv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    exact hG''_nonpos t ⟨ht.1.le, ht.2.le⟩
  have hG'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, G' t ≤ 0 := fun t ht ↦ by
    have hle := hG'_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
    linarith
  have hG_anti : AntitoneOn G (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hG_deriv t).hasDerivWithinAt) (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    exact hG'_nonpos t ⟨ht.1.le, ht.2.le⟩
  have hG1 : G 1 ≤ G 0 := hG_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hG0 : G 0 = 0 := by simp [G]
  have hg1 : g 1 = burkholderPotentialReg p ε (x + h) (y + k) := by simp [g]
  have hg0 : g 0 = burkholderPotentialReg p ε x y := by simp [g]
  have hd0 := potRegDeriv_zero hε p x y h k
  rw [hG0] at hG1
  dsimp only [G, A, C] at hG1
  rw [hg1, hg0, hd0] at hG1
  linarith

/-- **Second-order step bound for the regularized Burkholder potential**: for $p \ge 2$ and
$\varepsilon > 0$, there exists $C \ge 0$ depending only on $p$ and $\varepsilon$ such that
for all $x, y, h, k \in E$,
$U_{p, \varepsilon}(x + h, y + k) \le U_{p, \varepsilon}(x, y) +
\langle \nabla_x U_{p, \varepsilon}(x, y), h \rangle +
\langle \nabla_y U_{p, \varepsilon}(x, y), k \rangle +
\frac{1}{2} \alpha_p p(p - 1)(\|x\|_\varepsilon + \|y\|_\varepsilon)^{p - 2}
(\|k\|^2 - \|h\|^2) + C (1 + \|x\| + \|y\| + \|h\| + \|k\|)^{\max(p - 3, 0)} (\|h\| + \|k\|)^3$. -/
theorem burkholderPotentialReg_step_le {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y h k : E,
      burkholderPotentialReg p ε (x + h) (y + k) ≤
        burkholderPotentialReg p ε x y +
          inner ℝ (burkholderGradRegX p ε x y) h + inner ℝ (burkholderGradRegY p ε x y) k +
          (1 / 2) * burkholderAlpha p * p * (p - 1) *
            (regNorm ε x + regNorm ε y) ^ (p - 2) * (‖k‖ ^ 2 - ‖h‖ ^ 2) +
          C * (1 + ‖x‖ + ‖y‖ + ‖h‖ + ‖k‖) ^ (max (p - 3) 0) * (‖h‖ + ‖k‖) ^ 3 :=
  ⟨burkholderPotentialRegStepConst p ε, burkholderPotentialRegStepConst_nonneg hp hε.le,
    burkholderPotentialReg_step_le_const hp hε⟩

end SecondOrderStep

end PaperLib.HarmonicAnalysis
