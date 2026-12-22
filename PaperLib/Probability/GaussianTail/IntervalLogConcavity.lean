module

public import PaperLib.Probability.GaussianTail.LogConcavity

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Convex.Deriv

/-!
# Univariate Gaussian CDF and Bivariate Interval Mass Log-Concavity

This module establishes strict log-concavity of the standard Gaussian cumulative distribution
function $\Phi$ on $\mathbb{R}$ and of the bivariate Gaussian interval probability
$(x, y) \mapsto \Phi(x) - \Phi(y)$ on the open upper half-plane $\{p \mid p_2 < p_1\}$ (in both
$\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`):

1. **Univariate Gaussian CDF log-concavity**: defines `ProbabilityTheory.logGaussianCDF` as
   $\log \Phi(x)$, proves the reflection identity `logGaussianCDF x = logGaussianQ (-x)`, computes
   its first and second derivatives, verifies $-1 < (\log \Phi)''(x) < 0$ everywhere on
   $\mathbb{R}$, and exports strict concavity of $\log \Phi$ and strict convexity of $-\log \Phi$
   and $-\log Q$ (together with strict positivity of their second derivatives).
2. **Bivariate interval Gaussian mass log-concavity**: proves $C^\infty$ regularity and explicit
   Fréchet derivative and Hessian quadratic-form formulas for $P(x, y) = -\log(\Phi(x) - \Phi(y))$
   on $\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. Applying Cauchy's Mean Value
   Theorem to $\phi$ and $\Phi$ on $[y, x]$ yields $z \in (y, x)$ with $\phi(x) - \phi(y) =
   -z(\Phi(x) - \Phi(y))$, decomposing the Hessian numerator into a positive sum of squares and
   proving strict positive-definiteness of the Hessian. `Convex.strictConvexOn_of_hessian_pos`
   then yields strict convexity of $-\log(\Phi(x) - \Phi(y))$ and strict concavity of
   $\log(\Phi(x) - \Phi(y))$ on both $\mathbb{R} \times \mathbb{R}$ and
   `EuclideanSpace ℝ (Fin 2)`.
3. **Non-vacuity and sharpness witnesses**: supplies an explicit strict midpoint convexity witness
   at $(1, -1)$ and $(2, 0)$ together with counterexamples showing failure of convexity when the
   sign is flipped or when the domain is enlarged to $\{p \mid p_2 \le p_1\}$ or `Set.univ`.

## Main declarations

- `ProbabilityTheory.logGaussianCDF`, `ProbabilityTheory.logGaussianCDF_def`,
  `ProbabilityTheory.logGaussianCDF_zero`, `ProbabilityTheory.exp_logGaussianCDF`,
  `ProbabilityTheory.logGaussianCDF_eq_logGaussianQ_neg`,
  `ProbabilityTheory.hasDerivAt_logGaussianCDF`, `ProbabilityTheory.deriv_logGaussianCDF`,
  `ProbabilityTheory.hasDerivAt_deriv_logGaussianCDF`, `ProbabilityTheory.deriv_sq_logGaussianCDF`,
  `ProbabilityTheory.neg_one_lt_deriv_sq_logGaussianCDF`,
  `ProbabilityTheory.logGaussianCDF_secondDeriv_neg`,
  `ProbabilityTheory.strictConcaveOn_logGaussianCDF`,
  `ProbabilityTheory.strictConvexOn_neg_logGaussianCDF`,
  `ProbabilityTheory.strictConvexOn_neg_log_cdf_gaussianReal`,
  `ProbabilityTheory.strictConvexOn_neg_log_gaussianQ`,
  `ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_pos`,
  `ProbabilityTheory.fderiv_fderiv_neg_log_gaussianQ_pos`: univariate Gaussian CDF and tail
  log-concavity, second-derivative bounds, and strict convexity of $-\log \Phi$ and $-\log Q$.
- `ProbabilityTheory.contDiffOn_neg_log_cdf_gaussianReal_sub`,
  `ProbabilityTheory.hasFDerivAt_neg_log_cdf_gaussianReal_sub`,
  `ProbabilityTheory.fderiv_neg_log_cdf_gaussianReal_sub_apply`,
  `ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_sub_apply`,
  `ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_sub_pos`,
  `ProbabilityTheory.strictConvexOn_neg_log_cdf_gaussianReal_sub`,
  `ProbabilityTheory.strictConcaveOn_log_cdf_gaussianReal_sub`,
  `ProbabilityTheory.strictConcaveOn_log_measureReal_Ioc_gaussianReal`: regularity, Fréchet
  calculus, strict Hessian positive-definiteness, and strict log-concavity of interval Gaussian
  mass on $\{p : \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$.
- `ProbabilityTheory.contDiffOn_neg_log_cdf_gaussianReal_sub_euclidean`,
  `ProbabilityTheory.fderiv_fderiv_neg_log_cdf_gaussianReal_sub_euclidean_pos`,
  `ProbabilityTheory.strictConvexOn_neg_log_cdf_gaussianReal_sub_euclidean`,
  `ProbabilityTheory.strictConcaveOn_log_cdf_gaussianReal_sub_euclidean`: Euclidean space
  counterparts on $\{p : \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2) \mid p_1 < p_0\}$.
- `ProbabilityTheory.neg_log_cdf_gaussianReal_sub_midpoint_witness`,
  `ProbabilityTheory.not_convexOn_log_cdf_gaussianReal_sub`,
  `ProbabilityTheory.not_convexOn_neg_log_cdf_gaussianReal_sub_le`,
  `ProbabilityTheory.not_convexOn_neg_log_cdf_gaussianReal_sub_univ`,
  `ProbabilityTheory.not_convexOn_logGaussianCDF`: non-vacuity and sign/domain sharpness
  witnesses.

## References

* Evgeny Yu. Panov, *On the structure of entropy solutions to the Riemann problem for a
  degenerate nonlinear parabolic equation*, arXiv:2301.13292 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology NNReal

namespace ProbabilityTheory

/-! ### Univariate Gaussian CDF log-concavity -/

/-- Natural logarithm $\log \Phi(x)$ of the standard Gaussian cumulative distribution function
`cdf (gaussianReal 0 1) x`. -/
def logGaussianCDF (x : ℝ) : ℝ :=
  Real.log (cdf (gaussianReal 0 1) x)

/-- Defining formula for `ProbabilityTheory.logGaussianCDF`. -/
theorem logGaussianCDF_def (x : ℝ) :
    logGaussianCDF x = Real.log (cdf (gaussianReal 0 1) x) := by
  rfl

/-- At the origin, `ProbabilityTheory.logGaussianCDF` evaluates to $-\log 2$. -/
@[simp, grind =]
theorem logGaussianCDF_zero : logGaussianCDF 0 = -Real.log 2 := by
  rw [logGaussianCDF_def, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
    one_div, Real.log_inv]

/-- Exponentiating `ProbabilityTheory.logGaussianCDF x` recovers `cdf (gaussianReal 0 1) x` for
every $x \in \mathbb{R}$. -/
@[simp]
theorem exp_logGaussianCDF (x : ℝ) : Real.exp (logGaussianCDF x) = cdf (gaussianReal 0 1) x := by
  rw [logGaussianCDF_def, Real.exp_log (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x)]

/-- Reflection identity `logGaussianCDF x = logGaussianQ (-x)` relating the logarithmic Gaussian
CDF and the logarithmic Gaussian upper tail. -/
theorem logGaussianCDF_eq_logGaussianQ_neg (x : ℝ) :
    logGaussianCDF x = logGaussianQ (-x) := by
  rw [logGaussianCDF_def, logGaussianQ_def, gaussianQ_eq_cdf_neg, neg_neg]

/-- `ProbabilityTheory.logGaussianCDF` has derivative $\phi(x) / \Phi(x)$ at every
$x \in \mathbb{R}$. -/
theorem hasDerivAt_logGaussianCDF (x : ℝ) :
    HasDerivAt logGaussianCDF (gaussianPDFReal 0 1 x / cdf (gaussianReal 0 1) x) x := by
  rw [funext logGaussianCDF_def]
  exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).log
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne'

/-- Pointwise `deriv` formula for `ProbabilityTheory.logGaussianCDF`. -/
@[simp]
theorem deriv_logGaussianCDF (x : ℝ) :
    deriv logGaussianCDF x = gaussianPDFReal 0 1 x / cdf (gaussianReal 0 1) x :=
  (hasDerivAt_logGaussianCDF x).deriv

/-- `ProbabilityTheory.logGaussianCDF` is differentiable on $\mathbb{R}$. -/
theorem differentiable_logGaussianCDF : Differentiable ℝ logGaussianCDF :=
  fun x ↦ (hasDerivAt_logGaussianCDF x).differentiableAt

/-- `ProbabilityTheory.logGaussianCDF` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_logGaussianCDF : Continuous logGaussianCDF :=
  differentiable_logGaussianCDF.continuous

/-- Derivative formula for `deriv logGaussianCDF`: at every $x \in \mathbb{R}$,
$(\log \Phi)'$ has derivative $(-x \phi(x) \Phi(x) - \phi(x)^2) / \Phi(x)^2$. -/
theorem hasDerivAt_deriv_logGaussianCDF (x : ℝ) :
    HasDerivAt (deriv logGaussianCDF)
      ((-x * gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) x - gaussianPDFReal 0 1 x ^ 2) /
        cdf (gaussianReal 0 1) x ^ 2) x := by
  rw [funext deriv_logGaussianCDF]
  have hc_ne : cdf (gaussianReal 0 1) x ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x).ne'
  refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).fun_div
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x) hc_ne).congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

/-- Iterated second-derivative formula for `ProbabilityTheory.logGaussianCDF` on $\mathbb{R}$. -/
@[simp]
theorem deriv_sq_logGaussianCDF (x : ℝ) :
    deriv^[2] logGaussianCDF x =
      (-x * gaussianPDFReal 0 1 x * cdf (gaussianReal 0 1) x - gaussianPDFReal 0 1 x ^ 2) /
        cdf (gaussianReal 0 1) x ^ 2 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_logGaussianCDF x).deriv

/-- Reflection relation `deriv^[2] logGaussianCDF x = logGaussianQSecondDeriv (-x)` for every
$x \in \mathbb{R}$. -/
theorem deriv_sq_logGaussianCDF_eq_logGaussianQSecondDeriv_neg (x : ℝ) :
    deriv^[2] logGaussianCDF x = logGaussianQSecondDeriv (-x) := by
  rw [deriv_sq_logGaussianCDF, logGaussianQSecondDeriv_def, gaussianQ_eq_cdf_neg, neg_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg 1 x]
  ring

/-- Global strict lower bound $-1 < (\log \Phi)''(x)$ for every $x \in \mathbb{R}$. -/
theorem neg_one_lt_deriv_sq_logGaussianCDF (x : ℝ) :
    -1 < deriv^[2] logGaussianCDF x := by
  rw [deriv_sq_logGaussianCDF_eq_logGaussianQSecondDeriv_neg]
  exact neg_one_lt_logGaussianQSecondDeriv (-x)

/-- Global strict negativity $(\log \Phi)''(x) < 0$ for every $x \in \mathbb{R}$. -/
theorem logGaussianCDF_secondDeriv_neg (x : ℝ) :
    deriv^[2] logGaussianCDF x < 0 := by
  rw [deriv_sq_logGaussianCDF_eq_logGaussianQSecondDeriv_neg]
  exact logGaussianQSecondDeriv_neg (-x)

/-- The logarithmic standard Gaussian CDF `ProbabilityTheory.logGaussianCDF` is strictly concave on
$\mathbb{R}$. -/
theorem strictConcaveOn_logGaussianCDF : StrictConcaveOn ℝ Set.univ logGaussianCDF :=
  strictConcaveOn_univ_of_deriv2_neg continuous_logGaussianCDF logGaussianCDF_secondDeriv_neg

/-- The negated logarithmic standard Gaussian CDF `-logGaussianCDF` is strictly convex on
$\mathbb{R}$. -/
theorem strictConvexOn_neg_logGaussianCDF :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -logGaussianCDF x) :=
  strictConcaveOn_logGaussianCDF.neg

/-- Unwrapped strict convexity of $x \mapsto -\log \Phi(x)$ on $\mathbb{R}$. -/
theorem strictConvexOn_neg_log_cdf_gaussianReal :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) x)) := by
  simpa only [funext logGaussianCDF_def] using strictConvexOn_neg_logGaussianCDF

/-- Unwrapped strict convexity of $x \mapsto -\log Q(x)$ on $\mathbb{R}$. -/
theorem strictConvexOn_neg_log_gaussianQ :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -Real.log (gaussianQ x)) := by
  have h : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -logGaussianQ x) :=
    strictConcaveOn_logGaussianQ.neg
  simpa only [funext logGaussianQ_def] using h

/-- Unwrapped strict convexity of $x \mapsto -\log(1 - \Phi(x))$ on $\mathbb{R}$. -/
theorem strictConvexOn_neg_log_one_sub_cdf_gaussianReal :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ -Real.log (1 - cdf (gaussianReal 0 1) x)) := by
  simpa only [funext gaussianQ_eq_one_sub_cdf] using strictConvexOn_neg_log_gaussianQ

private lemma fderiv_fderiv_one_one_eq_deriv_deriv {g : ℝ → ℝ} {g'' : ℝ} {x : ℝ}
    (hd : HasDerivAt (deriv g) g'' x) :
    fderiv ℝ (fderiv ℝ g) x 1 1 = g'' := by
  have hf : fderiv ℝ g = fun t ↦ ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) (deriv g t) := by
    funext t
    refine ContinuousLinearMap.ext fun y ↦ ?_
    rw [fderiv_eq_smul_deriv, smul_eq_mul, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
  have hdf : HasDerivAt (fderiv ℝ g) (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) g'') x := by
    rw [hf]
    exact (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).hasFDerivAt.comp_hasDerivAt x hd
  rw [fderiv_apply_one_eq_deriv, hdf.deriv, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]

private lemma hasDerivAt_deriv_neg_log_cdf_gaussianReal (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) t)))
      (-deriv^[2] logGaussianCDF x) x := by
  have h1 : deriv (fun t : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) t)) =
      fun t ↦ -deriv logGaussianCDF t := by
    ext t
    have hfun : (fun u : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) u)) = fun u ↦ -logGaussianCDF u :=
      funext fun u ↦ by rw [logGaussianCDF_def]
    rw [hfun, (hasDerivAt_logGaussianCDF t).fun_neg.deriv, deriv_logGaussianCDF]
  rw [h1]
  simpa only [deriv_sq_logGaussianCDF] using (hasDerivAt_deriv_logGaussianCDF x).fun_neg

private lemma hasDerivAt_deriv_neg_log_gaussianQ (x : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ -Real.log (gaussianQ t)))
      (-logGaussianQSecondDeriv x) x := by
  have h1 : deriv (fun t : ℝ ↦ -Real.log (gaussianQ t)) = fun t ↦ -logGaussianQDeriv t := by
    ext t
    have hfun : (fun u : ℝ ↦ -Real.log (gaussianQ u)) = fun u ↦ -logGaussianQ u :=
      funext fun u ↦ by rw [logGaussianQ_def]
    rw [hfun, (hasDerivAt_logGaussianQ t).fun_neg.deriv]
  rw [h1]
  exact (hasDerivAt_logGaussianQDeriv x).fun_neg

/-- Strict positivity of `deriv (deriv (fun t ↦ -Real.log (cdf (gaussianReal 0 1) t))) x` for
every $x \in \mathbb{R}$. -/
theorem deriv_deriv_neg_log_cdf_gaussianReal_pos (x : ℝ) :
    0 < deriv (deriv (fun t : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) t))) x := by
  rw [(hasDerivAt_deriv_neg_log_cdf_gaussianReal x).deriv, neg_pos]
  exact logGaussianCDF_secondDeriv_neg x

/-- Strict positivity of `deriv (deriv (fun t ↦ -Real.log (gaussianQ t))) x` for every
$x \in \mathbb{R}$. -/
theorem deriv_deriv_neg_log_gaussianQ_pos (x : ℝ) :
    0 < deriv (deriv (fun t : ℝ ↦ -Real.log (gaussianQ t))) x := by
  rw [(hasDerivAt_deriv_neg_log_gaussianQ x).deriv, neg_pos]
  exact logGaussianQSecondDeriv_neg x

/-- Strict positivity of the second Fréchet derivative of $t \mapsto -\log \Phi(t)$ evaluated at
$(1, 1)$ for every $x \in \mathbb{R}$. -/
theorem fderiv_fderiv_neg_log_cdf_gaussianReal_pos (x : ℝ) :
    0 < fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ -Real.log (cdf (gaussianReal 0 1) t))) x 1 1 := by
  rw [fderiv_fderiv_one_one_eq_deriv_deriv (hasDerivAt_deriv_neg_log_cdf_gaussianReal x), neg_pos]
  exact logGaussianCDF_secondDeriv_neg x

/-- Strict positivity of the second Fréchet derivative of $t \mapsto -\log Q(t)$ evaluated at
$(1, 1)$ for every $x \in \mathbb{R}$. -/
theorem fderiv_fderiv_neg_log_gaussianQ_pos (x : ℝ) :
    0 < fderiv ℝ (fderiv ℝ (fun t : ℝ ↦ -Real.log (gaussianQ t))) x 1 1 := by
  rw [fderiv_fderiv_one_one_eq_deriv_deriv (hasDerivAt_deriv_neg_log_gaussianQ x), neg_pos]
  exact logGaussianQSecondDeriv_neg x

/-! ### Bivariate interval Gaussian mass log-concavity -/

private lemma isOpen_lt_snd_fst : IsOpen {p : ℝ × ℝ | p.2 < p.1} :=
  isOpen_lt continuous_snd continuous_fst

private lemma convex_lt_snd_fst : Convex ℝ {p : ℝ × ℝ | p.2 < p.1} := by
  intro p hp q hq a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa using hq
  · have h1 : a * p.2 < a * p.1 := mul_lt_mul_of_pos_left hp ha_pos
    have h2 : b * q.2 ≤ b * q.1 := mul_le_mul_of_nonneg_left hq.le hb
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul]
    linarith

private lemma cdf_sub_pos {p : ℝ × ℝ} (hp : p.2 < p.1) :
    0 < cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2 :=
  sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hp)

/-- Smoothness ($C^n$ for every $n \in \mathbb{N}_\infty$, in particular $C^2$ and $C^\infty$) of
$(x, y) \mapsto -\log(\Phi(x) - \Phi(y))$ on the open half-plane $\{p \in \mathbb{R} \times
\mathbb{R} \mid p_2 < p_1\}$. -/
@[fun_prop]
theorem contDiffOn_neg_log_cdf_gaussianReal_sub {n : ℕ∞} :
    ContDiffOn ℝ n
      (fun p : ℝ × ℝ ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2))
      {p : ℝ × ℝ | p.2 < p.1} := by
  have hcdf : ContDiff ℝ n (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero
  have hdiff : ContDiff ℝ n
      (fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) :=
    (hcdf.comp contDiff_fst).sub (hcdf.comp contDiff_snd)
  exact (hdiff.contDiffOn.log fun p hp ↦ (cdf_sub_pos hp).ne').neg

/-- Explicit Fréchet derivative of $p \mapsto -\log(\Phi(p_1) - \Phi(p_2))$ at every point
$p \in \mathbb{R} \times \mathbb{R}$ with $p_2 < p_1$. -/
theorem hasFDerivAt_neg_log_cdf_gaussianReal_sub {p : ℝ × ℝ} (hp : p.2 < p.1) :
    HasFDerivAt
      (fun q : ℝ × ℝ ↦ -Real.log (cdf (gaussianReal 0 1) q.1 - cdf (gaussianReal 0 1) q.2))
      ((-gaussianPDFReal 0 1 p.1 / (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (gaussianPDFReal 0 1 p.2 / (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ cdf (gaussianReal 0 1) q.1)
      (gaussianPDFReal 0 1 p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ cdf (gaussianReal 0 1) q.2)
      (gaussianPDFReal 0 1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero p.2).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  refine ((h1.sub h2).log (cdf_sub_pos hp).ne').neg.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [FunLike.coe_neg, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add,
    Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- Pointwise evaluation formula for the Fréchet derivative of
$q \mapsto -\log(\Phi(q_1) - \Phi(q_2))$ on $\{p \in \mathbb{R} \times \mathbb{R} \mid
p_2 < p_1\}$. -/
theorem fderiv_neg_log_cdf_gaussianReal_sub_apply {p : ℝ × ℝ} (hp : p.2 < p.1) (v : ℝ × ℝ) :
    fderiv ℝ
        (fun q : ℝ × ℝ ↦ -Real.log (cdf (gaussianReal 0 1) q.1 - cdf (gaussianReal 0 1) q.2))
        p v =
      -(gaussianPDFReal 0 1 p.1 * v.1 - gaussianPDFReal 0 1 p.2 * v.2) /
        (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) := by
  rw [(hasFDerivAt_neg_log_cdf_gaussianReal_sub hp).fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private lemma hasDerivAt_fderiv_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {η : E → ℝ} {U : Set E} (hU : IsOpen U) (hη : ContDiffOn ℝ 2 η U)
    {p v : E} (hp : p ∈ U) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ η (p + s • v) v) (fderiv ℝ (fderiv ℝ η) p v v) 0 := by
  have hderiv : HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) p) p :=
    (((hη.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hderiv0 : HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) p) (p + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hderiv
  simpa only [zero_smul, add_zero, Function.comp_def, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply] using
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (p + (0 : ℝ) • v) hderiv0).comp_hasDerivAt
      0 hline

/-- Exact Hessian quadratic-form formula for $q \mapsto -\log(\Phi(q_1) - \Phi(q_2))$ on
$\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem fderiv_fderiv_neg_log_cdf_gaussianReal_sub_apply {p : ℝ × ℝ} (hp : p.2 < p.1)
    (v : ℝ × ℝ) :
    fderiv ℝ
        (fderiv ℝ
          (fun q : ℝ × ℝ ↦
            -Real.log (cdf (gaussianReal 0 1) q.1 - cdf (gaussianReal 0 1) q.2)))
        p v v =
      ((p.1 * gaussianPDFReal 0 1 p.1 * v.1 ^ 2 - p.2 * gaussianPDFReal 0 1 p.2 * v.2 ^ 2) *
          (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) +
        (gaussianPDFReal 0 1 p.1 * v.1 - gaussianPDFReal 0 1 p.2 * v.2) ^ 2) /
        (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) ^ 2 := by
  let P : ℝ × ℝ → ℝ := fun q ↦
    -Real.log (cdf (gaussianReal 0 1) q.1 - cdf (gaussianReal 0 1) q.2)
  have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ P (p + s • v) v)
      (fderiv ℝ (fderiv ℝ P) p v v) 0 :=
    hasDerivAt_fderiv_comp_line isOpen_lt_snd_fst contDiffOn_neg_log_cdf_gaussianReal_sub hp
  have hev : (fun s : ℝ ↦ fderiv ℝ P (p + s • v) v) =ᶠ[𝓝 0]
      fun s : ℝ ↦
        -(gaussianPDFReal 0 1 (p.1 + s * v.1) * v.1 -
            gaussianPDFReal 0 1 (p.2 + s * v.2) * v.2) /
          (cdf (gaussianReal 0 1) (p.1 + s * v.1) - cdf (gaussianReal 0 1) (p.2 + s * v.2)) := by
    have hcont : Continuous (fun s : ℝ ↦ p + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(isOpen_lt_snd_fst.preimage hcont).mem_nhds
      (by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, zero_smul, add_zero] using hp)] with s hs
    exact fderiv_neg_log_cdf_gaussianReal_sub_apply hs v
  have hx1 : HasDerivAt (fun s : ℝ ↦ p.1 + s * v.1) v.1 (0 : ℝ) := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hx2 : HasDerivAt (fun s : ℝ ↦ p.2 + s * v.2) v.2 (0 : ℝ) := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
  have hφ1 : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (p.1 + s * v.1))
      ((-p.1 * gaussianPDFReal 0 1 p.1) * v.1) (0 : ℝ) := by
    simpa only [Function.comp_def, sub_zero, NNReal.coe_one, div_one, neg_mul, zero_mul,
      add_zero] using
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (p.1 + 0 * v.1)).comp (0 : ℝ) hx1
  have hφ2 : HasDerivAt (fun s : ℝ ↦ gaussianPDFReal 0 1 (p.2 + s * v.2))
      ((-p.2 * gaussianPDFReal 0 1 p.2) * v.2) (0 : ℝ) := by
    simpa only [Function.comp_def, sub_zero, NNReal.coe_one, div_one, neg_mul, zero_mul,
      add_zero] using
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (p.2 + 0 * v.2)).comp (0 : ℝ) hx2
  have hΦ1 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (p.1 + s * v.1))
      (gaussianPDFReal 0 1 p.1 * v.1) (0 : ℝ) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (p.1 + 0 * v.1)).comp
        (0 : ℝ) hx1
  have hΦ2 : HasDerivAt (fun s : ℝ ↦ cdf (gaussianReal 0 1) (p.2 + s * v.2))
      (gaussianPDFReal 0 1 p.2 * v.2) (0 : ℝ) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (p.2 + 0 * v.2)).comp
        (0 : ℝ) hx2
  have hnum : HasDerivAt
      (fun s : ℝ ↦
        -(gaussianPDFReal 0 1 (p.1 + s * v.1) * v.1 -
            gaussianPDFReal 0 1 (p.2 + s * v.2) * v.2))
      (p.1 * gaussianPDFReal 0 1 p.1 * v.1 ^ 2 - p.2 * gaussianPDFReal 0 1 p.2 * v.2 ^ 2) 0 := by
    refine (((hφ1.mul_const v.1).sub (hφ2.mul_const v.2)).neg).congr_deriv ?_
    ring
  have hden : HasDerivAt
      (fun s : ℝ ↦
        cdf (gaussianReal 0 1) (p.1 + s * v.1) - cdf (gaussianReal 0 1) (p.2 + s * v.2))
      (gaussianPDFReal 0 1 p.1 * v.1 - gaussianPDFReal 0 1 p.2 * v.2) 0 :=
    hΦ1.sub hΦ2
  have hd2 : HasDerivAt
      (fun s : ℝ ↦
        -(gaussianPDFReal 0 1 (p.1 + s * v.1) * v.1 -
            gaussianPDFReal 0 1 (p.2 + s * v.2) * v.2) /
          (cdf (gaussianReal 0 1) (p.1 + s * v.1) - cdf (gaussianReal 0 1) (p.2 + s * v.2)))
      (((p.1 * gaussianPDFReal 0 1 p.1 * v.1 ^ 2 - p.2 * gaussianPDFReal 0 1 p.2 * v.2 ^ 2) *
          (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) +
        (gaussianPDFReal 0 1 p.1 * v.1 - gaussianPDFReal 0 1 p.2 * v.2) ^ 2) /
        (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2) ^ 2) 0 := by
    have hden0 : cdf (gaussianReal 0 1) (p.1 + 0 * v.1) -
        cdf (gaussianReal 0 1) (p.2 + 0 * v.2) ≠ 0 := by
      simpa only [zero_mul, add_zero] using (cdf_sub_pos hp).ne'
    refine (hnum.div hden hden0).congr_deriv ?_
    simp only [zero_mul, add_zero]
    ring
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Strict positive-definiteness of the Hessian of $q \mapsto -\log(\Phi(q_1) - \Phi(q_2))$ on the
open half-plane $\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem fderiv_fderiv_neg_log_cdf_gaussianReal_sub_pos {p : ℝ × ℝ} (hp : p.2 < p.1)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ
      (fderiv ℝ
        (fun q : ℝ × ℝ ↦ -Real.log (cdf (gaussianReal 0 1) q.1 - cdf (gaussianReal 0 1) q.2)))
      p v v := by
  rw [fderiv_fderiv_neg_log_cdf_gaussianReal_sub_apply hp v]
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hΦ_cont : ContinuousOn Φ (Set.Icc p.2 p.1) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal (n := 1) 0 one_ne_zero).continuous.continuousOn
  have hφ_cont : ContinuousOn φ (Set.Icc p.2 p.1) :=
    (TauCeti.Probability.contDiff_gaussianPDFReal (n := 1) 0 1).continuous.continuousOn
  obtain ⟨z, hz, hz_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ (fun t ↦ -t * φ t) hp
    hφ_cont (fun t _ ↦ by
      simpa only [sub_zero, NNReal.coe_one, div_one, neg_mul] using
        TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t)
    Φ φ hΦ_cont (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
  have hφz_ne : φ z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
  have hcmvt : φ p.1 - φ p.2 = -z * (Φ p.1 - Φ p.2) := by
    have hmul : (φ p.1 - φ p.2) * φ z = -z * (Φ p.1 - Φ p.2) * φ z := by
      linear_combination -hz_eq
    exact mul_right_cancel₀ hφz_ne hmul
  have hquad :
      (p.1 * φ p.1 * v.1 ^ 2 - p.2 * φ p.2 * v.2 ^ 2) * (Φ p.1 - Φ p.2) +
        (φ p.1 * v.1 - φ p.2 * v.2) ^ 2 =
      φ p.1 * (Φ p.1 - Φ p.2) * (p.1 - z) * v.1 ^ 2 +
        φ p.2 * (Φ p.1 - Φ p.2) * (z - p.2) * v.2 ^ 2 +
        φ p.1 * φ p.2 * (v.1 - v.2) ^ 2 := by
    linear_combination (φ p.1 * v.1 ^ 2 - φ p.2 * v.2 ^ 2) * hcmvt
  have hΦ_pos : 0 < Φ p.1 - Φ p.2 := cdf_sub_pos hp
  have hφ1_pos : 0 < φ p.1 := gaussianPDFReal_pos 0 1 p.1 one_ne_zero
  have hφ2_pos : 0 < φ p.2 := gaussianPDFReal_pos 0 1 p.2 one_ne_zero
  have hz1 : 0 < p.1 - z := sub_pos.mpr hz.2
  have hz2 : 0 < z - p.2 := sub_pos.mpr hz.1
  have hnum_pos :
      0 < (p.1 * φ p.1 * v.1 ^ 2 - p.2 * φ p.2 * v.2 ^ 2) * (Φ p.1 - Φ p.2) +
        (φ p.1 * v.1 - φ p.2 * v.2) ^ 2 := by
    rw [hquad]
    have hv_nz : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Prod.ext h.1 h.2)
    have ht3 : 0 ≤ φ p.1 * φ p.2 * (v.1 - v.2) ^ 2 := by positivity
    rcases hv_nz with hv1 | hv2
    · have ht1 : 0 < φ p.1 * (Φ p.1 - Φ p.2) * (p.1 - z) * v.1 ^ 2 :=
        mul_pos (mul_pos (mul_pos hφ1_pos hΦ_pos) hz1) (sq_pos_of_ne_zero hv1)
      have ht2 : 0 ≤ φ p.2 * (Φ p.1 - Φ p.2) * (z - p.2) * v.2 ^ 2 := by positivity
      linarith
    · have ht1 : 0 ≤ φ p.1 * (Φ p.1 - Φ p.2) * (p.1 - z) * v.1 ^ 2 := by positivity
      have ht2 : 0 < φ p.2 * (Φ p.1 - Φ p.2) * (z - p.2) * v.2 ^ 2 :=
        mul_pos (mul_pos (mul_pos hφ2_pos hΦ_pos) hz2) (sq_pos_of_ne_zero hv2)
      linarith
  exact div_pos hnum_pos (sq_pos_of_pos hΦ_pos)

/-- Strict convexity of $(x, y) \mapsto -\log(\Phi(x) - \Phi(y))$ on the open half-plane
$\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem strictConvexOn_neg_log_cdf_gaussianReal_sub :
    StrictConvexOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) :=
  Convex.strictConvexOn_of_hessian_pos isOpen_lt_snd_fst convex_lt_snd_fst
    contDiffOn_neg_log_cdf_gaussianReal_sub fun _ hp _ hv ↦
      fderiv_fderiv_neg_log_cdf_gaussianReal_sub_pos hp hv

/-- Strict log-concavity of $(x, y) \mapsto \Phi(x) - \Phi(y)$ on the open half-plane
$\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem strictConcaveOn_log_cdf_gaussianReal_sub :
    StrictConcaveOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) := by
  have h : StrictConcaveOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ -(-Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2))) :=
    strictConvexOn_neg_log_cdf_gaussianReal_sub.neg
  simpa only [neg_neg] using h

/-- Strict log-concavity of the Gaussian interval probability
$p \mapsto \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}(Z \in (p_2, p_1])$ on
$\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem strictConcaveOn_log_measureReal_Ioc_gaussianReal :
    StrictConcaveOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ Real.log ((gaussianReal 0 1).real (Set.Ioc p.2 p.1))) := by
  refine strictConcaveOn_log_cdf_gaussianReal_sub.congr fun p hp ↦ ?_
  have h := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (le_of_lt hp) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one] at h
  rw [h]

private lemma fderiv_fderiv_comp_clm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ × ℝ) {P : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hP : ContDiffOn ℝ 2 P U) {p : E} (hp : L p ∈ U) (v : E) :
    fderiv ℝ (fderiv ℝ (fun x ↦ P (L x))) p v v = fderiv ℝ (fderiv ℝ P) (L p) (L v) (L v) := by
  have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hPL : ContDiffOn ℝ 2 (fun x ↦ P (L x)) (L ⁻¹' U) :=
    hP.comp L.contDiff.contDiffOn fun _ hx ↦ hx
  have hd1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun x ↦ P (L x)) (p + s • v) v)
      (fderiv ℝ (fderiv ℝ (fun x ↦ P (L x))) p v v) 0 :=
    hasDerivAt_fderiv_comp_line hU' hPL hp
  have hd2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ P (L p + s • L v) (L v))
      (fderiv ℝ (fderiv ℝ P) (L p) (L v) (L v)) 0 :=
    hasDerivAt_fderiv_comp_line hU hP hp
  have hP_diff : DifferentiableOn ℝ P U := hP.differentiableOn (by decide)
  have hcont : Continuous (fun s : ℝ ↦ p + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev : (fun s : ℝ ↦ fderiv ℝ (fun x ↦ P (L x)) (p + s • v) v) =ᶠ[𝓝 0]
      fun s : ℝ ↦ fderiv ℝ P (L p + s • L v) (L v) := by
    filter_upwards [(hU'.preimage hcont).mem_nhds
      (by simpa only [Set.mem_preimage, zero_smul, add_zero] using hp)] with s hs
    have hdiff_at : DifferentiableAt ℝ P (L (p + s • v)) :=
      (hP_diff _ hs).differentiableAt (hU.mem_nhds hs)
    have hcomp : HasFDerivAt (fun x ↦ P (L x)) ((fderiv ℝ P (L (p + s • v))).comp L) (p + s • v) :=
      hdiff_at.hasFDerivAt.comp (p + s • v) L.hasFDerivAt
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul]
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

private def euclideanFinTwoToProdCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

private lemma euclideanFinTwoToProdCLM_injective :
    Function.Injective euclideanFinTwoToProdCLM := by
  intro p q hpq
  have hp0 : p 0 = q 0 := congrArg Prod.fst hpq
  have hp1 : p 1 = q 1 := congrArg Prod.snd hpq
  ext i
  fin_cases i
  · exact hp0
  · exact hp1

/-- Smoothness ($C^n$ for every $n \in \mathbb{N}_\infty$) of
$p \mapsto -\log(\Phi(p_0) - \Phi(p_1))$ on `{p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}`. -/
@[fun_prop]
theorem contDiffOn_neg_log_cdf_gaussianReal_sub_euclidean {n : ℕ∞} :
    ContDiffOn ℝ n
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        -Real.log (cdf (gaussianReal 0 1) (p 0) - cdf (gaussianReal 0 1) (p 1)))
      {p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0} :=
  contDiffOn_neg_log_cdf_gaussianReal_sub.comp euclideanFinTwoToProdCLM.contDiff.contDiffOn
    fun _ hp ↦ hp

/-- Strict positive-definiteness of the Hessian of
$q \mapsto -\log(\Phi(q_0) - \Phi(q_1))$ on `{p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}`. -/
theorem fderiv_fderiv_neg_log_cdf_gaussianReal_sub_euclidean_pos
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 1 < p 0) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < fderiv ℝ
      (fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) ↦
          -Real.log (cdf (gaussianReal 0 1) (q 0) - cdf (gaussianReal 0 1) (q 1))))
      p v v := by
  have hfun :
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        -Real.log (cdf (gaussianReal 0 1) (q 0) - cdf (gaussianReal 0 1) (q 1))) =
      fun q ↦ -Real.log (cdf (gaussianReal 0 1) (euclideanFinTwoToProdCLM q).1 -
        cdf (gaussianReal 0 1) (euclideanFinTwoToProdCLM q).2) := rfl
  rw [hfun, fderiv_fderiv_comp_clm_eq euclideanFinTwoToProdCLM isOpen_lt_snd_fst
    contDiffOn_neg_log_cdf_gaussianReal_sub hp v]
  have hv' : euclideanFinTwoToProdCLM v ≠ 0 := by
    intro h0
    apply hv
    apply euclideanFinTwoToProdCLM_injective
    simpa only [map_zero] using h0
  exact fderiv_fderiv_neg_log_cdf_gaussianReal_sub_pos hp hv'

/-- Strict convexity of $p \mapsto -\log(\Phi(p_0) - \Phi(p_1))$ on
`{p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}`. -/
theorem strictConvexOn_neg_log_cdf_gaussianReal_sub_euclidean :
    StrictConvexOn ℝ {p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}
      (fun p ↦ -Real.log (cdf (gaussianReal 0 1) (p 0) - cdf (gaussianReal 0 1) (p 1))) :=
  Convex.strictConvexOn_of_hessian_pos
    (isOpen_lt_snd_fst.preimage euclideanFinTwoToProdCLM.continuous)
    (convex_lt_snd_fst.linear_preimage euclideanFinTwoToProdCLM.toLinearMap)
    contDiffOn_neg_log_cdf_gaussianReal_sub_euclidean
    fun _ hp _ hv ↦ fderiv_fderiv_neg_log_cdf_gaussianReal_sub_euclidean_pos hp hv

/-- Strict log-concavity of $p \mapsto \Phi(p_0) - \Phi(p_1)$ on
`{p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}`. -/
theorem strictConcaveOn_log_cdf_gaussianReal_sub_euclidean :
    StrictConcaveOn ℝ {p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}
      (fun p ↦ Real.log (cdf (gaussianReal 0 1) (p 0) - cdf (gaussianReal 0 1) (p 1))) := by
  have h : StrictConcaveOn ℝ {p : EuclideanSpace ℝ (Fin 2) | p 1 < p 0}
      (fun p ↦
        -(-Real.log (cdf (gaussianReal 0 1) (p 0) - cdf (gaussianReal 0 1) (p 1)))) :=
    strictConvexOn_neg_log_cdf_gaussianReal_sub_euclidean.neg
  simpa only [neg_neg] using h

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuous strict midpoint convexity witness for $(x, y) \mapsto -\log(\Phi(x) - \Phi(y))$
at the distinct interior points $(1, -1)$ and $(2, 0)$. -/
theorem neg_log_cdf_gaussianReal_sub_midpoint_witness :
    -Real.log (cdf (gaussianReal 0 1) (3 / 2) - cdf (gaussianReal 0 1) (-1 / 2)) <
      (1 / 2 : ℝ) * (-Real.log (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1))) +
        (1 / 2 : ℝ) * (-Real.log (cdf (gaussianReal 0 1) 2 - cdf (gaussianReal 0 1) 0)) := by
  have h := strictConvexOn_neg_log_cdf_gaussianReal_sub.2
    (x := ((1 : ℝ), (-1 : ℝ))) (y := ((2 : ℝ), (0 : ℝ)))
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by intro heq; have := congrArg Prod.fst heq; norm_num at this)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
      ((3 / 2 : ℝ), (-1 / 2 : ℝ)) := by
    ext <;> norm_num
  simpa only [hmid, smul_eq_mul] using h

/-- Sign sharpness: without the minus sign, $p \mapsto \log(\Phi(p_1) - \Phi(p_2))$ is not convex
on $\{p \in \mathbb{R} \times \mathbb{R} \mid p_2 < p_1\}$. -/
theorem not_convexOn_log_cdf_gaussianReal_sub :
    ¬ ConvexOn ℝ {p : ℝ × ℝ | p.2 < p.1}
      (fun p ↦ Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) := by
  intro hconv
  have h := hconv.2 (x := ((1 : ℝ), (-1 : ℝ))) (y := ((2 : ℝ), (0 : ℝ)))
    (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (-1 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
      ((3 / 2 : ℝ), (-1 / 2 : ℝ)) := by
    ext <;> norm_num
  rw [hmid] at h
  simp only [smul_eq_mul] at h
  linarith [neg_log_cdf_gaussianReal_sub_midpoint_witness]

/-- Domain sharpness: extending to the boundary diagonal $\{p \in \mathbb{R} \times \mathbb{R} \mid
p_2 \le p_1\}$ destroys convexity of $p \mapsto -\log(\Phi(p_1) - \Phi(p_2))$ (witnessed by
$(0, 0)$ and $(2, 0)$). -/
theorem not_convexOn_neg_log_cdf_gaussianReal_sub_le :
    ¬ ConvexOn ℝ {p : ℝ × ℝ | p.2 ≤ p.1}
      (fun p ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) := by
  intro hconv
  have h := hconv.2 (x := ((0 : ℝ), (0 : ℝ))) (y := ((2 : ℝ), (0 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
      ((1 : ℝ), (0 : ℝ)) := by
    ext <;> norm_num
  rw [hmid] at h
  simp only [sub_self, Real.log_zero, neg_zero, smul_eq_mul, mul_zero, zero_add] at h
  have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have h01 : 0 < cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one)
  have h1_lt : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 < 1 := by
    linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1]
  have h12 : cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0 <
      cdf (gaussianReal 0 1) 2 - cdf (gaussianReal 0 1) 0 :=
    sub_lt_sub_right
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero one_lt_two) _
  have hsq : (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0) ^ 2 <
      cdf (gaussianReal 0 1) 2 - cdf (gaussianReal 0 1) 0 := by
    nlinarith
  have hlog : Real.log ((cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) 0) ^ 2) <
      Real.log (cdf (gaussianReal 0 1) 2 - cdf (gaussianReal 0 1) 0) :=
    Real.log_lt_log (sq_pos_of_pos h01) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- Global domain sharpness: $p \mapsto -\log(\Phi(p_1) - \Phi(p_2))$ is not convex on
`Set.univ`. -/
theorem not_convexOn_neg_log_cdf_gaussianReal_sub_univ :
    ¬ ConvexOn ℝ Set.univ
      (fun p : ℝ × ℝ ↦ -Real.log (cdf (gaussianReal 0 1) p.1 - cdf (gaussianReal 0 1) p.2)) := by
  intro hconv
  refine not_convexOn_neg_log_cdf_gaussianReal_sub_le (hconv.subset (Set.subset_univ _) ?_)
  refine show Convex ℝ {p : ℝ × ℝ | p.2 ≤ p.1} from fun p hp q hq a b ha hb _ ↦ ?_
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  nlinarith

/-- Univariate sign sharpness: `ProbabilityTheory.logGaussianCDF` is not convex on `Set.univ`. -/
theorem not_convexOn_logGaussianCDF : ¬ ConvexOn ℝ Set.univ logGaussianCDF := by
  intro hconv
  have h1 := strictConcaveOn_logGaussianCDF.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (-1 : ℝ) ≠ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have h2 := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  linarith

end ProbabilityTheory

end
