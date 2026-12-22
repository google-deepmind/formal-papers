module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PaperLib.NumberTheory.ZetaValue.ShintaniConeKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.Monoid

/-!
# Analytic Continuation and Evaluation at $s = -1$ of the 2D Shintani Cone Zeta Function

For positive real numbers $\alpha, \beta > 0$, this module constructs the degree-4
Mellin-regularized expression `PaperLib.NumberTheory.shintaniConeZeta α β`, proves that it is
complex analytic on the punctured half-plane
$\{s \in \mathbb{C} : -3/2 < \mathrm{Re}(s),\; s \notin \{1, 1/2, -1/2\}\}$, and evaluates it at
$s = -1$ in closed rational form.

Agreement of `PaperLib.NumberTheory.shintaniConeZeta α β s` with the double Dirichlet series
$$Z(s; \alpha, \beta) = \sum_{p = 1}^{\infty} \sum_{q = 0}^{\infty}
  \bigl((p + q\alpha)(p + q\beta)\bigr)^{-s}$$
for $\mathrm{Re}(s) > 1$ (showing that it is indeed the analytic continuation of this series) is
established in `PaperLib.NumberTheory.ZetaValue.ShintaniConeSeries`.

## Main definitions

- `PaperLib.NumberTheory.shintaniHalf`: regularized half-sector Mellin amplitude
  $H_{\alpha,\beta}(s)$ using degree-4 Taylor subtraction at $t = 0$ (the $k = 3$ remainder
  integral is omitted because `coneCoeff α β 3` is affine in $x$, so `coneCoeffRem α β 3`
  vanishes identically).
- `PaperLib.NumberTheory.shintaniConeZeta`: explicit Mellin-regularized representation of
  $Z(s; \alpha, \beta)$ on $\mathrm{Re}(s) > -3/2$.
- `PaperLib.NumberTheory.shintaniNegOne`: rational $s = -1$ Shintani cone special value attached to
  binary quadratic form coefficients $(A, B, C)$.

## Main results

- `PaperLib.NumberTheory.shintaniHalf_def`: definitional unfolding of
  `PaperLib.NumberTheory.shintaniHalf`.
- `PaperLib.NumberTheory.shintaniConeZeta_def`: definitional unfolding of
  `PaperLib.NumberTheory.shintaniConeZeta`.
- `PaperLib.NumberTheory.isPreconnected_shintaniDomain`: path-connectedness (and hence
  preconnectedness) of the punctured half-plane
  `{s : ℂ | -3 / 2 < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -1 / 2}`.
- `PaperLib.NumberTheory.analyticOnNhd_shintaniConeZeta`: complex analyticity of
  `PaperLib.NumberTheory.shintaniConeZeta α β` on
  `{s : ℂ | -3 / 2 < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -1 / 2}`.
- `PaperLib.NumberTheory.shintaniConeZeta_neg_one`: closed evaluation
  $Z(-1; \alpha, \beta) = \frac{(\alpha+\beta)^3 - 6(\alpha+\beta)\alpha\beta}{1440}
  + \frac{(\alpha+\beta)^3 - 6(\alpha+\beta)\alpha\beta}{1440 \alpha^2 \beta^2}
  + \frac{\alpha+\beta}{144}$.
- `PaperLib.NumberTheory.shintaniConeZeta_neg_one_of_sum_mul`: parameterized evaluation of
  $A \cdot Z(-1; \alpha, \beta)$ in terms of `PaperLib.NumberTheory.shintaniNegOne A B C`.
- `PaperLib.NumberTheory.tsum_eq_sum_double_tsum_of_ennreal`: `ENNReal`-to-`ℝ` transfer for a
  Dirichlet series decomposed into a finite weighted sum of Shintani double series.
- `PaperLib.NumberTheory.eq_sum_shintaniConeZeta_on_domain` and
  `PaperLib.NumberTheory.eq_sum_shintaniConeZeta_neg_one`: analytic-continuation identity-theorem
  bridge on the punctured Shintani domain and its $s = -1$ specialization.

## References

- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI `10.15083/00039702`, zbMATH `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### 1. Regularized Mellin Amplitude and Continued Shintani Cone Zeta Function -/

/-- Regularized half-sector Mellin amplitude $H_{\alpha,\beta}(s)$ in the decomposition
$Z(s; \alpha, \beta) = (H_{\alpha,\beta}(s) + H_{\beta,\alpha}(s)) / \Gamma(s + 2)^2$.
The $k = 3$ remainder integral is omitted because `coneCoeff α β 3` is affine in $x$, so
`coneCoeffRem α β 3` vanishes identically. -/
@[expose] noncomputable def shintaniHalf (α β : ℝ) (s : ℂ) : ℂ :=
  (coneCoeffZero α 0 : ℂ) * s * (s + 1) ^ 2 / (2 * s - 2) +
  (coneCoeffZero α 1 : ℂ) * s * (s + 1) ^ 2 / (2 * s - 1) +
  (coneCoeffZero α 2 : ℂ) * (s + 1) ^ 2 / 2 +
  (coneCoeffZero α 3 : ℂ) * s * (s + 1) ^ 2 / (2 * s + 1) +
  (coneCoeffZero α 4 : ℂ) * s * (s + 1) / 2 +
  (coneCoeffDerivZero α β 0 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s - 2) +
  (coneCoeffDerivZero α β 1 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s - 1) +
  (coneCoeffDerivZero α β 2 1 : ℂ) * s * (s + 1) / 2 +
  (coneCoeffDerivZero α β 3 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s + 1) +
  (coneCoeffDerivZero α β 4 1 : ℂ) * s ^ 2 / 2 +
  s ^ 2 * (s + 1) ^ 2 / (2 * s - 2) *
    (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 0 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
  s ^ 2 * (s + 1) ^ 2 / (2 * s - 1) *
    (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 1 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
  s * (s + 1) ^ 2 / 2 *
    (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 2 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
  s ^ 2 * (s + 1) / 2 *
    (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 4 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
  s * (s + 1) ^ 2 *
    ((∫ t in Ioo (0 : ℝ) 1, (coneRemZero α 5 t : ℂ) * (t : ℂ) ^ (2 * s - 3)) +
     (∫ t in Ioi (1 : ℝ), (coneKernelZero α t : ℂ) * (t : ℂ) ^ (2 * s - 3))) +
  s ^ 2 * (s + 1) *
    ((∫ t in Ioo (0 : ℝ) 1, (coneRemDerivZero α β 5 1 t : ℂ) * (t : ℂ) ^ (2 * s - 3)) +
     (∫ t in Ioi (1 : ℝ), (coneKernelDerivZero α β 1 t : ℂ) * (t : ℂ) ^ (2 * s - 3))) +
  s ^ 2 * (s + 1) ^ 2 *
    ((∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (coneRemBoth α β 5 2 p.1 p.2 : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)) +
     (∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        (coneKernelRemX α β 2 p.1 p.2 : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)))

/-- Explicit degree-4 Mellin-regularized representation of the two-dimensional Shintani cone
zeta function on the half-plane $\mathrm{Re}(s) > -3/2$. Equality with the double Dirichlet
series $\sum_{p \ge 1, q \ge 0} ((p + q\alpha)(p + q\beta))^{-s}$ for $\mathrm{Re}(s) > 1$ is
proved in `PaperLib.NumberTheory.ZetaValue.ShintaniConeSeries`. -/
@[expose] noncomputable def shintaniConeZeta (α β : ℝ) (s : ℂ) : ℂ :=
  (shintaniHalf α β s + shintaniHalf β α s) / Complex.Gamma (s + 2) ^ 2

/-- Definitional unfolding of `PaperLib.NumberTheory.shintaniHalf`. -/
theorem shintaniHalf_def (α β : ℝ) (s : ℂ) :
    shintaniHalf α β s =
      (coneCoeffZero α 0 : ℂ) * s * (s + 1) ^ 2 / (2 * s - 2) +
      (coneCoeffZero α 1 : ℂ) * s * (s + 1) ^ 2 / (2 * s - 1) +
      (coneCoeffZero α 2 : ℂ) * (s + 1) ^ 2 / 2 +
      (coneCoeffZero α 3 : ℂ) * s * (s + 1) ^ 2 / (2 * s + 1) +
      (coneCoeffZero α 4 : ℂ) * s * (s + 1) / 2 +
      (coneCoeffDerivZero α β 0 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s - 2) +
      (coneCoeffDerivZero α β 1 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s - 1) +
      (coneCoeffDerivZero α β 2 1 : ℂ) * s * (s + 1) / 2 +
      (coneCoeffDerivZero α β 3 1 : ℂ) * s ^ 2 * (s + 1) / (2 * s + 1) +
      (coneCoeffDerivZero α β 4 1 : ℂ) * s ^ 2 / 2 +
      s ^ 2 * (s + 1) ^ 2 / (2 * s - 2) *
        (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 0 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
      s ^ 2 * (s + 1) ^ 2 / (2 * s - 1) *
        (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 1 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
      s * (s + 1) ^ 2 / 2 *
        (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 2 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
      s ^ 2 * (s + 1) / 2 *
        (∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β 4 2 x : ℂ) * (x : ℂ) ^ (s - 1)) +
      s * (s + 1) ^ 2 *
        ((∫ t in Ioo (0 : ℝ) 1, (coneRemZero α 5 t : ℂ) * (t : ℂ) ^ (2 * s - 3)) +
         (∫ t in Ioi (1 : ℝ), (coneKernelZero α t : ℂ) * (t : ℂ) ^ (2 * s - 3))) +
      s ^ 2 * (s + 1) *
        ((∫ t in Ioo (0 : ℝ) 1, (coneRemDerivZero α β 5 1 t : ℂ) * (t : ℂ) ^ (2 * s - 3)) +
         (∫ t in Ioi (1 : ℝ), (coneKernelDerivZero α β 1 t : ℂ) * (t : ℂ) ^ (2 * s - 3))) +
      s ^ 2 * (s + 1) ^ 2 *
        ((∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
            (coneRemBoth α β 5 2 p.1 p.2 : ℂ) *
              (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)) +
         (∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
            (coneKernelRemX α β 2 p.1 p.2 : ℂ) *
              (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1))) :=
  rfl

/-- Definitional unfolding of `PaperLib.NumberTheory.shintaniConeZeta`. -/
theorem shintaniConeZeta_def (α β : ℝ) (s : ℂ) :
    shintaniConeZeta α β s =
      (shintaniHalf α β s + shintaniHalf β α s) / Complex.Gamma (s + 2) ^ 2 :=
  rfl

/-! ### 2. Closed Evaluation at $s = -1$ -/

private lemma shintaniHalf_neg_one (α β : ℝ) :
    shintaniHalf α β (-1) = (coneCoeffDerivZero α β 4 1 : ℂ) / 2 := by
  unfold shintaniHalf
  simp

/-- **Closed evaluation of the 2D Shintani cone zeta function at $s = -1$**: for all
$\alpha, \beta > 0$,
$$Z(-1; \alpha, \beta) = \frac{(\alpha+\beta)^3 - 6(\alpha+\beta)\alpha\beta}{1440}
+ \frac{(\alpha+\beta)^3 - 6(\alpha+\beta)\alpha\beta}{1440 \alpha^2 \beta^2}
+ \frac{\alpha+\beta}{144}.$$ -/
theorem shintaniConeZeta_neg_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    shintaniConeZeta α β (-1) =
      (((α + β) ^ 3 - 6 * (α + β) * α * β) / 1440 +
        ((α + β) ^ 3 - 6 * (α + β) * α * β) / (1440 * α ^ 2 * β ^ 2) +
        (α + β) / 144 : ℝ) := by
  rw [shintaniConeZeta_def, shintaniHalf_neg_one, shintaniHalf_neg_one,
    show (-1 : ℂ) + 2 = 1 by norm_num, Complex.Gamma_one, one_pow, div_one]
  norm_cast
  rw [coneCoeffDerivZero_one_four hα β, coneCoeffDerivZero_one_four hβ α]
  have hα0 : α ≠ 0 := hα.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp
  ring

/-! ### 3. Complex Analyticity on the Punctured Half-Plane $\mathrm{Re}(s) > -3/2$ -/

private lemma abs_log_le_rpow_neg {x δ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hδ : 0 < δ) :
    |Real.log x| ≤ x ^ (-δ) / δ := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  rw [abs_of_nonpos hlog]
  have h1 : Real.log (x ^ (-δ)) ≤ x ^ (-δ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)).trans (by linarith)
  rw [Real.log_rpow hx0] at h1
  rw [le_div_iff₀ hδ]
  linarith

private lemma abs_log_le_self {t : ℝ} (ht : 1 ≤ t) : |Real.log t| ≤ t := by
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  rw [abs_of_nonneg hlog]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

/-- Uniform exponential absorption bound $t^A e^{-t} \le K e^{-t/2}$ for $t \ge 1$. -/
theorem rpow_mul_exp_neg_le (A : ℝ) (_hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, 1 ≤ t → t ^ A * Real.exp (-t) ≤ K * Real.exp (-(1 / 2) * t) := by
  let m : ℕ := ⌈A⌉₊
  have hm : A ≤ (m : ℝ) := Nat.le_ceil A
  refine ⟨(2 : ℝ) ^ m * (m.factorial : ℝ), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpow : t ^ A ≤ t ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht hm
  have hexp := (exp_sub_sum_nonneg_and_le (m + 1) (t / 2) (by linarith)).1
  have hterm : (t / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (t / 2) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle : (t / 2) ^ m / (m.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (t / 2) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (t / 2) ^ k / (k.factorial : ℝ))
        (fun k _ ↦ by positivity) hmem
    linarith
  have htm : t ^ m ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (t / 2) := by
    have hdiv : (t / 2) ^ m / (m.factorial : ℝ) =
        t ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [div_pow, div_div]
    rw [hdiv, div_le_iff₀ (by positivity)] at hterm
    linarith
  calc t ^ A * Real.exp (-t) ≤ t ^ m * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ) * Real.exp (t / 2)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right htm (Real.exp_pos _).le
    _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (Real.exp (t / 2) * Real.exp (-t)) := by ring
    _ = ((2 : ℝ) ^ m * (m.factorial : ℝ)) * Real.exp (-(1 / 2) * t) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma hasDerivAt_cpow_linear {x : ℝ} (hx : 0 < x) (a b s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (a * z + b))
      ((x : ℂ) ^ (a * s + b) * (a * (Real.log x : ℂ))) s := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hlin : HasDerivAt (fun z : ℂ ↦ a * z + b) a s := by
    simpa [id] using ((hasDerivAt_id s).const_mul a).add_const b
  have hcp := (HasDerivAt.const_cpow (c := (x : ℂ)) hlin (Or.inl hx0))
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  rw [hlog] at hcp
  exact hcp.congr_deriv (by ring)

/-- Continuity of `coneCoeffRem α β k M` on $(0, 1)$. -/
theorem continuousOn_coneCoeffRem {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k M : ℕ) :
    ContinuousOn (coneCoeffRem α β k M) (Ioo (0 : ℝ) 1) := by
  have hcoeff : ContinuousOn (coneCoeff α β k) (Ioo (0 : ℝ) 1) :=
    (contDiffOn_coneCoeff hα hβ k).continuousOn.mono Ioo_subset_Icc_self
  exact hcoeff.sub (continuousOn_finsetSum _ fun _ _ ↦
    continuousOn_const.mul (continuousOn_id.pow _))

/-- Continuity of `coneKernel α β` on $(0, \infty) \times [0, 1]$. -/
theorem continuousOn_coneKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
  (contDiffOn_coneKernel hα hβ).continuousOn.mono (prod_mono (subset_univ _) Subset.rfl)

/-- Continuity of `coneKernelZero α` on $(0, \infty)$. -/
theorem continuousOn_coneKernelZero (α : ℝ) :
    ContinuousOn (coneKernelZero α) (Ioi (0 : ℝ)) :=
  (contDiff_coneKernelZero α).continuous.continuousOn

/-- Continuity of `coneKernelDerivZero α β m` on $(0, \infty)$. -/
theorem continuousOn_coneKernelDerivZero {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    ContinuousOn (coneKernelDerivZero α β m) (Ioi (0 : ℝ)) :=
  (contDiff_coneKernelDerivZero hα β m).continuous.continuousOn

/-- Continuity of `coneRemZero α N` on $(0, \infty)$. -/
theorem continuousOn_coneRemZero (α : ℝ) (N : ℕ) :
    ContinuousOn (coneRemZero α N) (Ioi (0 : ℝ)) :=
  (continuousOn_coneKernelZero α).sub
    (continuousOn_finsetSum _ fun _ _ ↦ continuousOn_const.mul (continuousOn_id.pow _))

/-- Continuity of `coneRemDerivZero α β N m` on $(0, \infty)$. -/
theorem continuousOn_coneRemDerivZero {α : ℝ} (hα : 0 < α) (β : ℝ) (N m : ℕ) :
    ContinuousOn (coneRemDerivZero α β N m) (Ioi (0 : ℝ)) :=
  (continuousOn_coneKernelDerivZero hα β m).sub
    (continuousOn_finsetSum _ fun _ _ ↦ continuousOn_const.mul (continuousOn_id.pow _))

/-- Continuity of `coneKernelRemX α β M` on $(0, \infty) \times (0, 1)$. -/
theorem continuousOn_coneKernelRemX {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (M : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coneKernelRemX α β M p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl Ioo_subset_Icc_self
  have h1 := (continuousOn_coneKernel hα hβ).mono hsub
  refine h1.sub (continuousOn_finsetSum _ fun m _ ↦ ?_)
  exact (((continuousOn_coneKernelDerivZero hα β m).comp
    (continuousOn_fst (s := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
    (fun _ hp ↦ hp.1)).div_const _).mul (continuousOn_snd.pow m)

/-- Continuity of `coneRemBoth α β N M` on $(0, \infty) \times (0, 1)$. -/
theorem continuousOn_coneRemBoth {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N M : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ coneRemBoth α β N M p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
  refine (continuousOn_coneKernelRemX hα hβ M).sub (continuousOn_finsetSum _ fun k _ ↦ ?_)
  exact ((continuousOn_coneCoeffRem hα hβ k M).comp
    (continuousOn_snd (s := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
    (fun _ hp ↦ hp.2)).mul (continuousOn_fst.pow _)

private lemma differentiableAt_mellin_Ioo {f : ℝ → ℝ} {C p a b : ℝ} {s₀ : ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)))
    (hC : 0 ≤ C) (ha : 0 < a)
    (hbd : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ C * x ^ p)
    (hs₀ : -1 < a * s₀.re + b + p) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦
        ∫ x in Ioo (0 : ℝ) 1, (f x : ℂ) * (x : ℂ) ^ ((a : ℂ) * s + (b : ℂ))) s₀ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let gap := a * s₀.re + b + p + 1
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε := gap / (4 * a)
  let δ := gap / 4
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  let F : ℂ → ℝ → ℂ := fun s x ↦ (f x : ℂ) * (x : ℂ) ^ ((a : ℂ) * s + (b : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    (f x : ℂ) * ((x : ℂ) ^ ((a : ℂ) * s + (b : ℂ)) * ((a : ℂ) * (Real.log x : ℂ)))
  let expB := a * (s₀.re - ε) + b + p - δ
  have hexpB : -1 < expB := by
    dsimp only [expB, ε, δ, gap]
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
    linarith
  let bound : ℝ → ℝ := fun x ↦ (C * (a / δ)) * x ^ expB
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := by
    intro s
    have hcp : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ ((a : ℂ) * s + (b : ℂ))) (Ioo 0 1) :=
      fun x hx ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [hx.1]))).continuousWithinAt
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      (hcp.aestronglyMeasurable measurableSet_Ioo)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hlog : ContinuousOn (fun x : ℝ ↦ ((a : ℂ) * (Real.log x : ℂ))) (Ioo 0 1) :=
      continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun x hx ↦ hx.1.ne'))
    have hcp : ContinuousOn
        (fun x : ℝ ↦ (x : ℂ) ^ ((a : ℂ) * s₀ + (b : ℂ))) (Ioo 0 1) :=
      fun x hx ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [hx.1]))).continuousWithinAt
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      ((hcp.mul hlog).aestronglyMeasurable measurableSet_Ioo)
  have hF_int : Integrable (F s₀) μ := by
    have hdom : IntegrableOn (fun x : ℝ ↦ C * x ^ (a * s₀.re + b + p)) (Ioo 0 1) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hs₀).const_mul C
    refine hdom.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
    have hre : ((a : ℂ) * s₀ + (b : ℂ)).re = a * s₀.re + b := by simp
    rw [hre]
    calc |f x| * x ^ (a * s₀.re + b) ≤ (C * x ^ p) * x ^ (a * s₀.re + b) :=
          mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg hx.1.le _)
      _ = C * x ^ (a * s₀.re + b + p) := by
          rw [mul_assoc, ← Real.rpow_add hx.1]; ring_nf
  have hbound_int : Integrable bound μ :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexpB).const_mul _
  have h_bound : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ ε, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx s hs
    have hsre : s₀.re - ε ≤ s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).1]
    have hre : ((a : ℂ) * s + (b : ℂ)).re = a * s.re + b := by simp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1, hre]
    have hxpow : x ^ (a * s.re + b) ≤ x ^ (a * (s₀.re - ε) + b) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by nlinarith)
    have hlog := abs_log_le_rpow_neg hx.1 hx.2.le hδ
    calc |f x| * (x ^ (a * s.re + b) * (a * |Real.log x|))
        ≤ (C * x ^ p) * (x ^ (a * (s₀.re - ε) + b) * (a * (x ^ (-δ) / δ))) := by
          refine mul_le_mul (hbd x hx) (mul_le_mul hxpow
            (mul_le_mul_of_nonneg_left hlog ha.le) (by positivity)
            (Real.rpow_nonneg hx.1.le _))
            (mul_nonneg (Real.rpow_nonneg hx.1.le _) (by positivity))
            (mul_nonneg hC (Real.rpow_nonneg hx.1.le _))
      _ = (C * (a / δ)) * (x ^ p * x ^ (a * (s₀.re - ε) + b) * x ^ (-δ)) := by ring
      _ = bound x := by
          dsimp only [bound, expB]
          rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
          congr 2; ring
  have h_diff : ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (F · x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx s _
    exact (hasDerivAt_cpow_linear hx.1 a b s).const_mul (f x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma differentiableAt_mellin_Ioi {f : ℝ → ℝ} {C : ℝ} {s₀ : ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))))
    (hC : 0 ≤ C)
    (hbd : ∀ t ∈ Ioi (1 : ℝ), |f t| ≤ C * t ^ 6 * Real.exp (-t)) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), (f t : ℂ) * (t : ℂ) ^ (2 * s - 3)) s₀ := by
  let μ := volume.restrict (Ioi (1 : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t ↦ (f t : ℂ) * (t : ℂ) ^ (2 * s - 3)
  let F' : ℂ → ℝ → ℂ := fun s t ↦
    (f t : ℂ) * ((t : ℂ) ^ (2 * s - 3) * (2 * (Real.log t : ℂ)))
  let A := 7 + max (0 : ℝ) (2 * (s₀.re + 1) - 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨K, hK, hKbd⟩ := rpow_mul_exp_neg_le A hA
  let bound : ℝ → ℝ := fun t ↦ (2 * C * K) * Real.exp (-(1 / 2) * t)
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := by
    intro s
    have hcp : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * s - 3)) (Ioi 1) :=
      fun t ht ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      (hcp.aestronglyMeasurable measurableSet_Ioi)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hlog : ContinuousOn (fun t : ℝ ↦ (2 * (Real.log t : ℂ))) (Ioi 1) :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht ↦ (lt_trans zero_lt_one ht).ne'))
    have hcp : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (2 * s₀ - 3)) (Ioi 1) :=
      fun t ht ↦ (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by simp [lt_trans zero_lt_one ht]))).continuousWithinAt
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      ((hcp.mul hlog).aestronglyMeasurable measurableSet_Ioi)
  have hbound_int : Integrable bound μ :=
    (exp_neg_integrableOn_Ioi (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hF_int : Integrable (F s₀) μ := by
    refine hbound_int.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (2 * s₀ - 3).re = 2 * s₀.re - 3 := by simp
    rw [hre]
    have hexp : 6 + (2 * s₀.re - 3) ≤ A := by
      dsimp [A]; linarith [le_max_right (0 : ℝ) (2 * (s₀.re + 1) - 3)]
    have hpow : t ^ (6 : ℝ) * t ^ (2 * s₀.re - 3) ≤ t ^ A := by
      rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_le ht.le hexp
    calc |f t| * t ^ (2 * s₀.re - 3) ≤ (C * t ^ 6 * Real.exp (-t)) * t ^ (2 * s₀.re - 3) :=
          mul_le_mul_of_nonneg_right (hbd t ht) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ (6 : ℝ) * t ^ (2 * s₀.re - 3)) * Real.exp (-t) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ C * t ^ A * Real.exp (-t) := by gcongr
      _ = C * (t ^ A * Real.exp (-t)) := by ring
      _ ≤ C * (K * Real.exp (-(1 / 2) * t)) := mul_le_mul_of_nonneg_left (hKbd t ht.le) hC
      _ ≤ bound t := by
          dsimp only [bound]
          have : 0 ≤ C * K * Real.exp (-(1 / 2) * t) := by positivity
          linarith
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ 1, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hsre : s.re ≤ s₀.re + 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).2]
    have hre : (2 * s - 3).re = 2 * s.re - 3 := by simp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, hre]
    have hexp : 6 + (2 * s.re - 3) + 1 ≤ A := by
      dsimp [A]; linarith [le_max_right (0 : ℝ) (2 * (s₀.re + 1) - 3)]
    have hpow : t ^ (6 : ℝ) * t ^ (2 * s.re - 3) * t ^ (1 : ℝ) ≤ t ^ A := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_le ht.le hexp
    calc |f t| * (t ^ (2 * s.re - 3) * (2 * |Real.log t|))
        ≤ (C * t ^ 6 * Real.exp (-t)) * (t ^ (2 * s.re - 3) * (2 * t)) := by
          refine mul_le_mul (hbd t ht)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_log_le_self ht.le) zero_le_two)
              (Real.rpow_nonneg ht0.le _))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (by positivity))
            (by positivity)
      _ = 2 * C * (t ^ (6 : ℝ) * t ^ (2 * s.re - 3) * t ^ (1 : ℝ)) * Real.exp (-t) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
          ring
      _ ≤ 2 * C * t ^ A * Real.exp (-t) := by gcongr
      _ = 2 * C * (t ^ A * Real.exp (-t)) := by ring
      _ ≤ 2 * C * (K * Real.exp (-(1 / 2) * t)) :=
          mul_le_mul_of_nonneg_left (hKbd t ht.le) (by positivity)
      _ = bound t := by dsimp only [bound]; ring
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have hd := hasDerivAt_cpow_linear (lt_trans zero_lt_one ht) 2 (-3) s
    have hrew : (fun z : ℂ ↦ (t : ℂ) ^ (2 * z + -3)) =
        fun z : ℂ ↦ (t : ℂ) ^ (2 * z - 3) := by
      ext z; ring_nf
    rw [hrew, show 2 * s + -3 = 2 * s - 3 by ring] at hd
    exact hd.const_mul (f t : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma differentiableAt_mellin_prod_Ioo {f : ℝ × ℝ → ℝ} {C : ℝ} {s₀ : ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)))
    (hC : 0 ≤ C)
    (hbd : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, |f p| ≤ C * p.1 ^ 5 * p.2 ^ 2)
    (hs₀ : -(3 / 2 : ℝ) < s₀.re) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)) s₀ := by
  let S := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  have hμ : μ = (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Measure.prod_restrict (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)).symm
  let gap := s₀.re + 3 / 2
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε := gap / 6
  let δ := gap / 6
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  let α₁ := 2 * (s₀.re - ε) + 2 - δ
  let α₂ := (s₀.re - ε) + 1 - δ
  have hα₁ : -1 < α₁ := by dsimp [α₁, ε, δ, gap]; linarith
  have hα₂ : -1 < α₂ := by dsimp [α₂, ε, δ, gap]; linarith
  let F : ℂ → ℝ × ℝ → ℂ :=
    fun s p ↦ (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)
  let F' : ℂ → ℝ × ℝ → ℂ := fun s p ↦
    (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1) *
      (2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ))
  let bound : ℝ × ℝ → ℝ := fun p ↦ (3 * C / δ) * (p.1 ^ α₁ * p.2 ^ α₂)
  have hcp1 : ∀ s : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (2 * s - 3)) S :=
    fun s p hp ↦
    (ContinuousAt.cpow (continuous_ofReal.comp continuous_fst).continuousAt continuousAt_const
      (Or.inl (by simp [hp.1.1]))).continuousWithinAt
  have hcp2 : ∀ s : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (s - 1)) S :=
    fun s p hp ↦
    (ContinuousAt.cpow (continuous_ofReal.comp continuous_snd).continuousAt continuousAt_const
      (Or.inl (by simp [hp.2.1]))).continuousWithinAt
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s ↦
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      ((hcp1 s).aestronglyMeasurable hS_meas)).mul ((hcp2 s).aestronglyMeasurable hS_meas)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * (Real.log p.1 : ℂ)) S :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuousOn_fst fun p hp ↦ hp.1.1.ne'))
    have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.log p.2 : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuousOn_snd fun p hp ↦ hp.2.1.ne')
    exact (hF_meas s₀).mul ((hlog1.add hlog2).aestronglyMeasurable hS_meas)
  have hbound_int : Integrable bound μ := by
    rw [hμ]
    exact (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα₁).mul_prod
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα₂)).const_mul _
  have hF_int : Integrable (F s₀) μ := by
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦ C * (p.1 ^ (2 * s₀.re + 2) * p.2 ^ (s₀.re + 1))) μ := by
      rw [hμ]
      exact (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).mul_prod
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))).const_mul C
    refine hdom.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hp.1.1, Complex.norm_cpow_eq_rpow_re_of_pos hp.2.1]
    have hr1 : (2 * s₀ - 3).re = 2 * s₀.re - 3 := by simp
    have hr2 : (s₀ - 1).re = s₀.re - 1 := by simp
    rw [hr1, hr2]
    calc |f p| * p.1 ^ (2 * s₀.re - 3) * p.2 ^ (s₀.re - 1)
        ≤ (C * p.1 ^ 5 * p.2 ^ 2) * p.1 ^ (2 * s₀.re - 3) * p.2 ^ (s₀.re - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbd p hp) (Real.rpow_nonneg hp.1.1.le _))
            (Real.rpow_nonneg hp.2.1.le _)
      _ = C * ((p.1 ^ (5 : ℝ) * p.1 ^ (2 * s₀.re - 3)) *
            (p.2 ^ (2 : ℝ) * p.2 ^ (s₀.re - 1))) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = C * (p.1 ^ (2 * s₀.re + 2) * p.2 ^ (s₀.re + 1)) := by
          rw [← Real.rpow_add hp.1.1, ← Real.rpow_add hp.2.1]; congr 3 <;> ring
  have h_bound : ∀ᵐ p ∂μ, ∀ s ∈ Metric.ball s₀ ε, ‖F' s p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem hS_meas] with p hp s hs
    have hsre : s₀.re - ε ≤ s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).1]
    have hr1 : (2 * s - 3).re = 2 * s.re - 3 := by simp
    have hr2 : (s - 1).re = s.re - 1 := by simp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hp.1.1, Complex.norm_cpow_eq_rpow_re_of_pos hp.2.1,
      hr1, hr2]
    have hlog : ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖ ≤
        (3 / δ) * (p.1 ^ (-δ) * p.2 ^ (-δ)) := by
      have h1 : 1 ≤ p.1 ^ (-δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp.1.1 hp.1.2.le
        (by linarith)
      have h2 : 1 ≤ p.2 ^ (-δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp.2.1 hp.2.2.le
        (by linarith)
      have hl1 := abs_log_le_rpow_neg hp.1.1 hp.1.2.le hδ
      have hl2 := abs_log_le_rpow_neg hp.2.1 hp.2.2.le hδ
      calc ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖
          ≤ ‖2 * (Real.log p.1 : ℂ)‖ + ‖(Real.log p.2 : ℂ)‖ := norm_add_le _ _
        _ = 2 * |Real.log p.1| + |Real.log p.2| := by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * (p.1 ^ (-δ) / δ) + p.2 ^ (-δ) / δ := by linarith
        _ ≤ 2 * (p.1 ^ (-δ) * p.2 ^ (-δ) / δ) + p.1 ^ (-δ) * p.2 ^ (-δ) / δ := by
            have ha' : p.1 ^ (-δ) ≤ p.1 ^ (-δ) * p.2 ^ (-δ) :=
              le_mul_of_one_le_right (by positivity) h2
            have hb' : p.2 ^ (-δ) ≤ p.1 ^ (-δ) * p.2 ^ (-δ) :=
              le_mul_of_one_le_left (by positivity) h1
            have : p.1 ^ (-δ) / δ ≤ p.1 ^ (-δ) * p.2 ^ (-δ) / δ :=
              div_le_div_of_nonneg_right ha' hδ.le
            have : p.2 ^ (-δ) / δ ≤ p.1 ^ (-δ) * p.2 ^ (-δ) / δ :=
              div_le_div_of_nonneg_right hb' hδ.le
            linarith
        _ = (3 / δ) * (p.1 ^ (-δ) * p.2 ^ (-δ)) := by ring
    have hp1 : p.1 ^ (2 * s.re - 3) ≤ p.1 ^ (2 * (s₀.re - ε) - 3) :=
      Real.rpow_le_rpow_of_exponent_ge hp.1.1 hp.1.2.le (by linarith)
    have hp2 : p.2 ^ (s.re - 1) ≤ p.2 ^ (s₀.re - ε - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hp.2.1 hp.2.2.le (by linarith)
    have hprod_nn : 0 ≤ C * p.1 ^ 5 * p.2 ^ 2 :=
      mul_nonneg (mul_nonneg hC (pow_nonneg hp.1.1.le 5)) (pow_nonneg hp.2.1.le 2)
    have hr1_nn : 0 ≤ p.1 ^ (2 * (s₀.re - ε) - 3) := Real.rpow_nonneg hp.1.1.le _
    have hr2_nn : 0 ≤ p.2 ^ (s₀.re - ε - 1) := Real.rpow_nonneg hp.2.1.le _
    calc |f p| * p.1 ^ (2 * s.re - 3) * p.2 ^ (s.re - 1) *
          ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖
        ≤ (C * p.1 ^ 5 * p.2 ^ 2) * p.1 ^ (2 * (s₀.re - ε) - 3) * p.2 ^ (s₀.re - ε - 1) *
          ((3 / δ) * (p.1 ^ (-δ) * p.2 ^ (-δ))) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (hbd p hp) hp1
            (Real.rpow_nonneg hp.1.1.le _) hprod_nn) hp2
            (Real.rpow_nonneg hp.2.1.le _) (mul_nonneg hprod_nn hr1_nn))
            hlog (norm_nonneg _) (mul_nonneg (mul_nonneg hprod_nn hr1_nn) hr2_nn)
      _ = (3 * C / δ) * ((p.1 ^ (5 : ℝ) * p.1 ^ (2 * (s₀.re - ε) - 3) * p.1 ^ (-δ)) *
          (p.2 ^ (2 : ℝ) * p.2 ^ (s₀.re - ε - 1) * p.2 ^ (-δ))) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = bound p := by
          dsimp only [bound, α₁, α₂]
          rw [← Real.rpow_add hp.1.1, ← Real.rpow_add hp.1.1,
            ← Real.rpow_add hp.2.1, ← Real.rpow_add hp.2.1]
          congr 3 <;> ring
  have h_diff : ∀ᵐ p ∂μ, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (F · p) (F' s p) s := by
    filter_upwards [ae_restrict_mem hS_meas] with p hp s _
    have hd1 : HasDerivAt (fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z - 3))
        ((p.1 : ℂ) ^ (2 * s - 3) * (2 * (Real.log p.1 : ℂ))) s := by
      have h := hasDerivAt_cpow_linear hp.1.1 2 (-3) s
      have hrew : (fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z + -3)) =
          fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z - 3) := by
        ext z; ring_nf
      rw [hrew, show 2 * s + -3 = 2 * s - 3 by ring] at h
      exact h
    have hd2 : HasDerivAt (fun z : ℂ ↦ (p.2 : ℂ) ^ (z - 1))
        ((p.2 : ℂ) ^ (s - 1) * (Real.log p.2 : ℂ)) s := by
      have h := hasDerivAt_cpow_linear hp.2.1 1 (-1) s
      have hrew : (fun z : ℂ ↦ (p.2 : ℂ) ^ (1 * z + -1)) =
          fun z : ℂ ↦ (p.2 : ℂ) ^ (z - 1) := by
        ext z; ring_nf
      rw [hrew, show 1 * s + -1 = s - 1 by ring, one_mul] at h
      exact h
    have hmul := ((hd1.const_mul (f p : ℂ)).fun_mul hd2)
    exact hmul.congr_deriv (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma differentiableAt_mellin_prod_Ioi {f : ℝ × ℝ → ℝ} {C : ℝ} {s₀ : ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1)))
    (hC : 0 ≤ C)
    (hbd : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |f p| ≤ C * p.1 ^ 6 * Real.exp (-p.1) * p.2 ^ 2)
    (hs₀ : -(3 / 2 : ℝ) < s₀.re) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)) s₀ := by
  let S := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  have hμ : μ = (volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Measure.prod_restrict (Ioi (1 : ℝ)) (Ioo (0 : ℝ) 1)).symm
  let gap := s₀.re + 3 / 2
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let ε := min 1 (gap / 4)
  let δ := gap / 4
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  let α₂ := (s₀.re - ε) + 1 - δ
  have hα₂ : -1 < α₂ := by
    have : ε ≤ gap / 4 := min_le_right _ _
    dsimp [α₂, δ, gap] at *; linarith
  let A := 7 + max (0 : ℝ) (2 * (s₀.re + ε) - 3)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨K, hK, hKbd⟩ := rpow_mul_exp_neg_le A hA
  let F : ℂ → ℝ × ℝ → ℂ :=
    fun s p ↦ (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1)
  let F' : ℂ → ℝ × ℝ → ℂ := fun s p ↦
    (f p : ℂ) * (p.1 : ℂ) ^ (2 * s - 3) * (p.2 : ℂ) ^ (s - 1) *
      (2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ))
  let bound : ℝ × ℝ → ℝ :=
    fun p ↦ (C * K * (2 + 1 / δ)) * (Real.exp (-(1 / 2) * p.1) * p.2 ^ α₂)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hcp1 : ∀ s : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (2 * s - 3)) S :=
    fun s p hp ↦
    (ContinuousAt.cpow (continuous_ofReal.comp continuous_fst).continuousAt continuousAt_const
      (Or.inl (by simp [lt_trans zero_lt_one hp.1]))).continuousWithinAt
  have hcp2 : ∀ s : ℂ, ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (s - 1)) S :=
    fun s p hp ↦
    (ContinuousAt.cpow (continuous_ofReal.comp continuous_snd).continuousAt continuousAt_const
      (Or.inl (by simp [hp.2.1]))).continuousWithinAt
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s ↦
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf_meas).mul
      ((hcp1 s).aestronglyMeasurable hS_meas)).mul ((hcp2 s).aestronglyMeasurable hS_meas)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ := by
    have hlog1 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * (Real.log p.1 : ℂ)) S :=
      continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuousOn_fst fun p hp ↦ (lt_trans zero_lt_one hp.1).ne'))
    have hlog2 : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.log p.2 : ℂ)) S :=
      Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuousOn_snd fun p hp ↦ hp.2.1.ne')
    exact (hF_meas s₀).mul ((hlog1.add hlog2).aestronglyMeasurable hS_meas)
  have hbound_int : Integrable bound μ := by
    rw [hμ]
    exact ((exp_neg_integrableOn_Ioi (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hα₂)).const_mul _
  have hF_int : Integrable (F s₀) μ := by
    refine hbound_int.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    have ht0 : 0 < p.1 := lt_trans zero_lt_one hp.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos hp.2.1]
    have hr1 : (2 * s₀ - 3).re = 2 * s₀.re - 3 := by simp
    have hr2 : (s₀ - 1).re = s₀.re - 1 := by simp
    rw [hr1, hr2]
    have hexp1 : 6 + (2 * s₀.re - 3) ≤ A := by
      dsimp [A]; linarith [le_max_right (0 : ℝ) (2 * (s₀.re + ε) - 3)]
    have hp1 : p.1 ^ (6 : ℝ) * p.1 ^ (2 * s₀.re - 3) ≤ p.1 ^ A := by
      rw [← Real.rpow_add ht0]; exact Real.rpow_le_rpow_of_exponent_le hp.1.le hexp1
    have hp2 : p.2 ^ (2 : ℝ) * p.2 ^ (s₀.re - 1) ≤ p.2 ^ α₂ := by
      rw [← Real.rpow_add hp.2.1]
      exact Real.rpow_le_rpow_of_exponent_ge hp.2.1 hp.2.2.le (by dsimp [α₂]; linarith)
    have hnn_p2 : 0 ≤ p.2 ^ (2 : ℝ) * p.2 ^ (s₀.re - 1) :=
      mul_nonneg (Real.rpow_nonneg hp.2.1.le _) (Real.rpow_nonneg hp.2.1.le _)
    have hnn_a2 : 0 ≤ p.2 ^ α₂ := Real.rpow_nonneg hp.2.1.le _
    calc |f p| * p.1 ^ (2 * s₀.re - 3) * p.2 ^ (s₀.re - 1)
        ≤ (C * p.1 ^ 6 * Real.exp (-p.1) * p.2 ^ 2) *
            p.1 ^ (2 * s₀.re - 3) * p.2 ^ (s₀.re - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbd p hp) (Real.rpow_nonneg ht0.le _))
            (Real.rpow_nonneg hp.2.1.le _)
      _ = C * ((p.1 ^ (6 : ℝ) * p.1 ^ (2 * s₀.re - 3)) * Real.exp (-p.1)) *
          (p.2 ^ (2 : ℝ) * p.2 ^ (s₀.re - 1)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      _ ≤ C * (p.1 ^ A * Real.exp (-p.1)) * p.2 ^ α₂ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp1 (Real.exp_pos _).le) hC)
            hp2 hnn_p2 (mul_nonneg hC (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le))
      _ ≤ C * (K * Real.exp (-(1 / 2) * p.1)) * p.2 ^ α₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hKbd p.1 hp.1.le) hC) hnn_a2
      _ ≤ bound p := by
          dsimp only [bound]
          have h1 : 1 ≤ 2 + 1 / δ := by
            have : (0 : ℝ) ≤ 1 / δ := by positivity
            linarith
          have hnn : 0 ≤ C * K * (Real.exp (-(1 / 2) * p.1) * p.2 ^ α₂) :=
            mul_nonneg (mul_nonneg hC hK) (mul_nonneg (Real.exp_pos _).le hnn_a2)
          calc C * (K * Real.exp (-(1 / 2) * p.1)) * p.2 ^ α₂
              = 1 * (C * K * (Real.exp (-(1 / 2) * p.1) * p.2 ^ α₂)) := by ring
            _ ≤ (2 + 1 / δ) * (C * K * (Real.exp (-(1 / 2) * p.1) * p.2 ^ α₂)) :=
                mul_le_mul_of_nonneg_right h1 hnn
            _ = _ := by ring
  have h_bound : ∀ᵐ p ∂μ, ∀ s ∈ Metric.ball s₀ ε, ‖F' s p‖ ≤ bound p := by
    filter_upwards [ae_restrict_mem hS_meas] with p hp s hs
    have ht0 : 0 < p.1 := lt_trans zero_lt_one hp.1
    have hsre1 : s₀.re - ε ≤ s.re := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).1]
    have hsre2 : s.re ≤ s₀.re + ε := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using hs
      linarith [(abs_le.mp (h1.trans h2.le)).2]
    have hr1 : (2 * s - 3).re = 2 * s.re - 3 := by simp
    have hr2 : (s - 1).re = s.re - 1 := by simp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos hp.2.1,
      hr1, hr2]
    have hlog : ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖ ≤
        (2 + 1 / δ) * (p.1 * p.2 ^ (-δ)) := by
      have h1 : 1 ≤ p.2 ^ (-δ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp.2.1 hp.2.2.le
        (by linarith)
      have hl1 := abs_log_le_self hp.1.le
      have hl2 := abs_log_le_rpow_neg hp.2.1 hp.2.2.le hδ
      calc ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖
          ≤ ‖2 * (Real.log p.1 : ℂ)‖ + ‖(Real.log p.2 : ℂ)‖ := norm_add_le _ _
        _ = 2 * |Real.log p.1| + |Real.log p.2| := by
            rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ 2 * p.1 + p.2 ^ (-δ) / δ := by linarith
        _ ≤ 2 * (p.1 * p.2 ^ (-δ)) + (1 / δ) * (p.1 * p.2 ^ (-δ)) := by
            have ha' : p.1 ≤ p.1 * p.2 ^ (-δ) := le_mul_of_one_le_right ht0.le h1
            have hb' : p.2 ^ (-δ) ≤ p.1 * p.2 ^ (-δ) :=
              le_mul_of_one_le_left (by positivity) hp.1.le
            have : p.2 ^ (-δ) / δ ≤ (1 / δ) * (p.1 * p.2 ^ (-δ)) := by
              rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hb' hδ.le
            linarith
        _ = (2 + 1 / δ) * (p.1 * p.2 ^ (-δ)) := by ring
    have hexp1 : 6 + (2 * s.re - 3) + 1 ≤ A := by
      dsimp [A]; linarith [le_max_right (0 : ℝ) (2 * (s₀.re + ε) - 3)]
    have hp1 : p.1 ^ (6 : ℝ) * p.1 ^ (2 * s.re - 3) * p.1 ^ (1 : ℝ) ≤ p.1 ^ A := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      exact Real.rpow_le_rpow_of_exponent_le hp.1.le hexp1
    have hp2 : p.2 ^ (2 : ℝ) * p.2 ^ (s.re - 1) * p.2 ^ (-δ) ≤ p.2 ^ α₂ := by
      rw [← Real.rpow_add hp.2.1, ← Real.rpow_add hp.2.1]
      exact Real.rpow_le_rpow_of_exponent_ge hp.2.1 hp.2.2.le (by dsimp [α₂]; linarith)
    have hnn_p2 : 0 ≤ p.2 ^ (2 : ℝ) * p.2 ^ (s.re - 1) * p.2 ^ (-δ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.2.1.le _) (Real.rpow_nonneg hp.2.1.le _))
        (Real.rpow_nonneg hp.2.1.le _)
    have hnn_a2 : 0 ≤ p.2 ^ α₂ := Real.rpow_nonneg hp.2.1.le _
    have hnn_c : 0 ≤ C * (2 + 1 / δ) := by positivity
    calc |f p| * p.1 ^ (2 * s.re - 3) * p.2 ^ (s.re - 1) *
          ‖2 * (Real.log p.1 : ℂ) + (Real.log p.2 : ℂ)‖
        ≤ (C * p.1 ^ 6 * Real.exp (-p.1) * p.2 ^ 2) * p.1 ^ (2 * s.re - 3) * p.2 ^ (s.re - 1) *
          ((2 + 1 / δ) * (p.1 * p.2 ^ (-δ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hbd p hp) (Real.rpow_nonneg ht0.le _))
              (Real.rpow_nonneg hp.2.1.le _))
            hlog (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _))
              (Real.rpow_nonneg hp.2.1.le _))
      _ = C * (2 + 1 / δ) *
          ((p.1 ^ (6 : ℝ) * p.1 ^ (2 * s.re - 3) * p.1 ^ (1 : ℝ)) * Real.exp (-p.1)) *
          (p.2 ^ (2 : ℝ) * p.2 ^ (s.re - 1) * p.2 ^ (-δ)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]; ring
      _ ≤ C * (2 + 1 / δ) * (p.1 ^ A * Real.exp (-p.1)) * p.2 ^ α₂ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp1 (Real.exp_pos _).le) hnn_c)
            hp2 hnn_p2 (mul_nonneg hnn_c (mul_nonneg (Real.rpow_nonneg ht0.le _)
              (Real.exp_pos _).le))
      _ ≤ C * (2 + 1 / δ) * (K * Real.exp (-(1 / 2) * p.1)) * p.2 ^ α₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hKbd p.1 hp.1.le) hnn_c) hnn_a2
      _ = bound p := by dsimp only [bound]; ring
  have h_diff : ∀ᵐ p ∂μ, ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (F · p) (F' s p) s := by
    filter_upwards [ae_restrict_mem hS_meas] with p hp s _
    have hd1 : HasDerivAt (fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z - 3))
        ((p.1 : ℂ) ^ (2 * s - 3) * (2 * (Real.log p.1 : ℂ))) s := by
      have h := hasDerivAt_cpow_linear (lt_trans zero_lt_one hp.1) 2 (-3) s
      have hrew : (fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z + -3)) =
          fun z : ℂ ↦ (p.1 : ℂ) ^ (2 * z - 3) := by
        ext z; ring_nf
      rw [hrew, show 2 * s + -3 = 2 * s - 3 by ring] at h
      exact h
    have hd2 : HasDerivAt (fun z : ℂ ↦ (p.2 : ℂ) ^ (z - 1))
        ((p.2 : ℂ) ^ (s - 1) * (Real.log p.2 : ℂ)) s := by
      have h := hasDerivAt_cpow_linear hp.2.1 1 (-1) s
      have hrew : (fun z : ℂ ↦ (p.2 : ℂ) ^ (1 * z + -1)) =
          fun z : ℂ ↦ (p.2 : ℂ) ^ (z - 1) := by
        ext z; ring_nf
      rw [hrew, show 1 * s + -1 = s - 1 by ring, one_mul] at h
      exact h
    exact ((hd1.const_mul (f p : ℂ)).fun_mul hd2).congr_deriv (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

private lemma differentiableAt_shintaniHalf {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {s : ℂ}
    (hs_re : -(3 / 2 : ℝ) < s.re) (hs1 : s ≠ 1) (hs2 : s ≠ 1 / 2) (hs3 : s ≠ -(1 / 2)) :
    DifferentiableAt ℂ (shintaniHalf α β) s := by
  have hd_s : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have hne1 : 2 * s - 2 ≠ 0 := fun h ↦ hs1 (by linear_combination h / 2)
  have hne2 : 2 * s - 1 ≠ 0 := fun h ↦ hs2 (by linear_combination h / 2)
  have hne3 : 2 * s + 1 ≠ 0 := fun h ↦ hs3 (by linear_combination h / 2)
  have hd_coeff : ∀ k : ℕ, DifferentiableAt ℂ
      (fun z : ℂ ↦
        ∫ x in Ioo (0 : ℝ) 1, (coneCoeffRem α β k 2 x : ℂ) * (x : ℂ) ^ (z - 1)) s := by
    intro k
    obtain ⟨Ck, hCk, hk⟩ := abs_coneCoeffRem_le hα hβ k 2
    have h := differentiableAt_mellin_Ioo (a := 1) (b := -1) (p := 2) (s₀ := s)
      ((continuousOn_coneCoeffRem hα hβ k 2).aestronglyMeasurable measurableSet_Ioo) hCk one_pos
      (fun x hx ↦ by simpa [Real.rpow_two] using hk x (Ioo_subset_Icc_self hx)) (by linarith)
    simpa [one_mul, sub_eq_add_neg] using h
  obtain ⟨Cr, hCr, hr⟩ := abs_coneRem_bounds hα hβ 5 2
  obtain ⟨Ce, hCe, he⟩ := abs_coneKernel_expDecay hα hβ 2
  have hd_rem0 : DifferentiableAt ℂ
      (fun z : ℂ ↦
        ∫ t in Ioo (0 : ℝ) 1, (coneRemZero α 5 t : ℂ) * (t : ℂ) ^ (2 * z - 3)) s := by
    have h := differentiableAt_mellin_Ioo (a := 2) (b := -3) (p := 5) (s₀ := s)
      (((continuousOn_coneRemZero α 5).mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo) hCr two_pos
      (fun t ht ↦ by
        have h1 := (hr t (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, zero_le_one⟩).1
        rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      (by linarith)
    simpa [sub_eq_add_neg] using h
  have hd_rem1 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1,
        (coneRemDerivZero α β 5 1 t : ℂ) * (t : ℂ) ^ (2 * z - 3)) s := by
    have h := differentiableAt_mellin_Ioo (a := 2) (b := -3) (p := 5) (s₀ := s)
      (((continuousOn_coneRemDerivZero hα β 5 1).mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo) hCr two_pos
      (fun t ht ↦ by
        have h1 := (hr t (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, zero_le_one⟩).2.1 1 (by decide)
        rwa [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
      (by linarith)
    simpa [sub_eq_add_neg] using h
  have hd_ker0 : DifferentiableAt ℂ
      (fun z : ℂ ↦
        ∫ t in Ioi (1 : ℝ), (coneKernelZero α t : ℂ) * (t : ℂ) ^ (2 * z - 3)) s :=
    differentiableAt_mellin_Ioi
      (((continuousOn_coneKernelZero α).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) hCe fun t ht ↦
      (he t ht.le 0 ⟨le_rfl, zero_le_one⟩).1.trans (by
        have hpow : t ^ (2 + 2) ≤ t ^ 6 := pow_le_pow_right₀ ht.le (by decide)
        gcongr)
  have hd_ker1 : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ t in Ioi (1 : ℝ),
        (coneKernelDerivZero α β 1 t : ℂ) * (t : ℂ) ^ (2 * z - 3)) s :=
    differentiableAt_mellin_Ioi
      (((continuousOn_coneKernelDerivZero hα β 1).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi) hCe fun t ht ↦
      ((he t ht.le 0 ⟨le_rfl, zero_le_one⟩).2.1 1 (by decide)).trans (by
        have hpow : t ^ (2 + 2) ≤ t ^ 6 := pow_le_pow_right₀ ht.le (by decide)
        gcongr)
  have hd_both : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        (coneRemBoth α β 5 2 p.1 p.2 : ℂ) * (p.1 : ℂ) ^ (2 * z - 3) * (p.2 : ℂ) ^ (z - 1)) s :=
    differentiableAt_mellin_prod_Ioo
      (((continuousOn_coneRemBoth hα hβ 5 2).mono
        (prod_mono Ioo_subset_Ioi_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo))
      hCr (fun p hp ↦
        (hr p.1 (Ioo_subset_Icc_self hp.1) p.2 (Ioo_subset_Icc_self hp.2)).2.2) hs_re
  have hd_remX : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        (coneKernelRemX α β 2 p.1 p.2 : ℂ) *
          (p.1 : ℂ) ^ (2 * z - 3) * (p.2 : ℂ) ^ (z - 1)) s :=
    differentiableAt_mellin_prod_Ioi
      (((continuousOn_coneKernelRemX hα hβ 2).mono
        (prod_mono (Ioi_subset_Ioi zero_le_one) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo))
      hCe (fun p hp ↦
        (he p.1 hp.1.le p.2 (Ioo_subset_Icc_self hp.2)).2.2.trans (by
          have hpow : p.1 ^ (2 + 2) ≤ p.1 ^ 6 := pow_le_pow_right₀ hp.1.le (by decide)
          gcongr)) hs_re
  unfold shintaniHalf
  have hd_p1 : DifferentiableAt ℂ (fun z : ℂ ↦ z + 1) s := hd_s.add (differentiableAt_const _)
  have hd_s2 : DifferentiableAt ℂ (fun z : ℂ ↦ z ^ 2) s := hd_s.pow 2
  have hd_p12 : DifferentiableAt ℂ (fun z : ℂ ↦ (z + 1) ^ 2) s := hd_p1.pow 2
  have hd_2m2 : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z - 2) s :=
    (hd_s.const_mul 2).sub (differentiableAt_const _)
  have hd_2m1 : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z - 1) s :=
    (hd_s.const_mul 2).sub (differentiableAt_const _)
  have hd_2p1 : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z + 1) s :=
    (hd_s.const_mul 2).add (differentiableAt_const _)
  let hd_c : ∀ c : ℂ, DifferentiableAt ℂ (fun _ : ℂ ↦ c) s := differentiableAt_const
  refine DifferentiableAt.add ?_ ((hd_s2.mul hd_p12).mul (hd_both.add hd_remX))
  refine DifferentiableAt.add ?_ ((hd_s2.mul hd_p1).mul (hd_rem1.add hd_ker1))
  refine DifferentiableAt.add ?_ ((hd_s.mul hd_p12).mul (hd_rem0.add hd_ker0))
  refine DifferentiableAt.add ?_ (((hd_s2.mul hd_p1).div_const 2).mul (hd_coeff 4))
  refine DifferentiableAt.add ?_ (((hd_s.mul hd_p12).div_const 2).mul (hd_coeff 2))
  refine DifferentiableAt.add ?_ ((((hd_s2.mul hd_p12).div hd_2m1 hne2)).mul (hd_coeff 1))
  refine DifferentiableAt.add ?_ ((((hd_s2.mul hd_p12).div hd_2m2 hne1)).mul (hd_coeff 0))
  refine DifferentiableAt.add ?_ (((hd_c _).mul hd_s2).div_const 2)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s2).mul hd_p1).div hd_2p1 hne3)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s).mul hd_p1).div_const 2)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s2).mul hd_p1).div hd_2m1 hne2)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s2).mul hd_p1).div hd_2m2 hne1)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s).mul hd_p1).div_const 2)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s).mul hd_p12).div hd_2p1 hne3)
  refine DifferentiableAt.add ?_ (((hd_c _).mul hd_p12).div_const 2)
  refine DifferentiableAt.add ?_ ((((hd_c _).mul hd_s).mul hd_p12).div hd_2m1 hne2)
  exact ((((hd_c _).mul hd_s).mul hd_p12).div hd_2m2 hne1)

/-- **Analyticity of the 2D Shintani cone zeta function**: for all $\alpha, \beta > 0$,
`PaperLib.NumberTheory.shintaniConeZeta α β` is complex analytic on the open punctured half-plane
$\{s \in \mathbb{C} : -3/2 < \mathrm{Re}(s),\; s \ne 1,\; s \ne 1/2,\; s \ne -1/2\}$. -/
theorem analyticOnNhd_shintaniConeZeta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AnalyticOnNhd ℂ (shintaniConeZeta α β)
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)} := by
  let Ω : Set ℂ :=
    {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {s : ℂ | -(3 / 2 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen ({(1 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)}ᶜ) :=
      isClosed_singleton.union (isClosed_singleton.union isClosed_singleton) |>.isOpen_compl
    convert h1.inter h2 using 1
    ext s; simp [Ω, not_or]
  rw [Complex.analyticOnNhd_iff_differentiableOn hΩ_open]
  intro s hs
  have hnum : DifferentiableAt ℂ (fun z ↦ shintaniHalf α β z + shintaniHalf β α z) s :=
    (differentiableAt_shintaniHalf hα hβ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2).add
      (differentiableAt_shintaniHalf hβ hα hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)
  have hre_pos : 0 < (s + 2).re := by simp; linarith [hs.1]
  have hgam_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 2) ^ 2) s :=
    ((Complex.differentiableAt_Gamma (s + 2) fun m ↦ by
      intro hm
      have h := congr_arg Complex.re hm
      simp at h
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hs.1]).comp s
      (differentiableAt_id.add (differentiableAt_const 2))).pow 2
  have hgam_ne : Complex.Gamma (s + 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos hre_pos)
  exact (hnum.div hgam_diff hgam_ne).differentiableWithinAt

/-- **Connectedness of the Shintani analytic-continuation domain**: the punctured half-plane
$\{s \in \mathbb{C} : -3/2 < \mathrm{Re}(s),\; s \ne 1,\; s \ne 1/2,\; s \ne -1/2\}$ is
preconnected (indeed path-connected via piecewise axis-aligned segments to $2$). -/
theorem isPreconnected_shintaniDomain :
    IsPreconnected
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)} := by
  let Ω : Set ℂ := {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)}
  have hseg : ∀ a b : ℂ, segment ℝ a b ⊆ Ω → JoinedIn Ω a b := fun a b hsub ↦
    ((convex_segment a b).isPathConnected ⟨a, left_mem_segment ℝ a b⟩).joinedIn
      a (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) |>.mono hsub
  have h2 : (2 : ℂ) ∈ Ω := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hjoin_vert_2 : ∀ y : ℝ, JoinedIn Ω (2 : ℂ) ⟨2, y⟩ := fun y ↦
    hseg 2 ⟨2, y⟩ fun w hw ↦ by
      rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
      have hre : (a • (2 : ℂ) + b • (⟨2, y⟩ : ℂ)).re = 2 := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        linarith
      refine ⟨by linarith, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        · have := congrArg Complex.re h
          rw [hre] at this
          norm_num at this
  have hto2 : ∀ z ∈ Ω, JoinedIn Ω (2 : ℂ) z := fun z hz ↦ by
    by_cases him : z.im = 0
    · let z1 : ℂ := ⟨z.re, 1⟩
      have hz1 : JoinedIn Ω z1 z := hseg z1 z fun w hw ↦ by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hre : (a • z1 + b • z).re = z.re := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, z1]
          linear_combination hab * z.re
        refine ⟨by rw [hre]; exact hz.1, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · apply hz.2.1; apply Complex.ext
          · have := congrArg Complex.re h; rw [hre] at this; simpa using this
          · simp [him]
        · apply hz.2.2.1; apply Complex.ext
          · have := congrArg Complex.re h; rw [hre] at this; simpa using this
          · simp [him]
        · apply hz.2.2.2; apply Complex.ext
          · have := congrArg Complex.re h; rw [hre] at this; simpa using this
          · simp [him]
      have h21 : JoinedIn Ω ⟨2, 1⟩ z1 := hseg ⟨2, 1⟩ z1 fun w hw ↦ by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hre : (a • (⟨2, 1⟩ : ℂ) + b • z1).re = 2 * a + z.re * b := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, z1]; ring
        have him1 : (a • (⟨2, 1⟩ : ℂ) + b • z1).im = 1 := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, z1]; linarith
        refine ⟨by rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hz.1],
          fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          · have := congrArg Complex.im h
            rw [him1] at this
            norm_num at this
      exact ((hjoin_vert_2 1).trans h21).trans hz1
    · have h2z : JoinedIn Ω ⟨2, z.im⟩ z := hseg ⟨2, z.im⟩ z fun w hw ↦ by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        have hre : (a • (⟨2, z.im⟩ : ℂ) + b • z).re = 2 * a + z.re * b := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]; ring
        have himw : (a • (⟨2, z.im⟩ : ℂ) + b • z).im = z.im := by
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im]; linear_combination hab * z.im
        refine ⟨by rw [hre]; rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith [hz.1],
          fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
          · have := congrArg Complex.im h
            rw [himw] at this
            norm_num at this
            exact him this
      exact (hjoin_vert_2 z.im).trans h2z
  exact (IsPathConnected.isConnected ⟨2, h2, hto2⟩).isPreconnected


/-! ### 4. Quadratic-Form Evaluation at $s = -1$ and Shintani Cone Continuation Bridge -/

/-- Rational $s = -1$ Shintani cone special value attached to a binary quadratic form
$A x^2 + B x y + C y^2$ (`A, C ≠ 0`):
$$\frac{B^3 - 6 A B C}{1440\,A^2} + \frac{B^3 - 6 A B C}{1440\,C^2} + \frac{B}{144}.$$ -/
def shintaniNegOne (A B C : ℚ) : ℚ :=
  (B ^ 3 - 6 * A * B * C) / (1440 * A ^ 2) +
    (B ^ 3 - 6 * A * B * C) / (1440 * C ^ 2) + B / 144

/-- Definitional unfolding of `PaperLib.NumberTheory.shintaniNegOne`. -/
theorem shintaniNegOne_def (A B C : ℚ) :
    shintaniNegOne A B C =
      (B ^ 3 - 6 * A * B * C) / (1440 * A ^ 2) +
        (B ^ 3 - 6 * A * B * C) / (1440 * C ^ 2) + B / 144 := by
  rfl

/-- Parameterized evaluation of $A \cdot Z(-1; \alpha, \beta)$ when the cone slopes
$\alpha, \beta > 0$ satisfy $\alpha + \beta = B / A$ and $\alpha \beta = C / A$ for rational
coefficients $A, B, C \in \mathbb{Q}$ with $A, C \ne 0$. -/
theorem shintaniConeZeta_neg_one_of_sum_mul {α β : ℝ} {A B C : ℚ}
    (hα : 0 < α) (hβ : 0 < β) (hA : A ≠ 0) (hC : C ≠ 0)
    (hsum : α + β = (B : ℝ) / (A : ℝ)) (hprod : α * β = (C : ℝ) / (A : ℝ)) :
    (A : ℂ) * shintaniConeZeta α β (-1) = (shintaniNegOne A B C : ℂ) := by
  rw [shintaniConeZeta_neg_one hα hβ]
  have hAR : (A : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hA
  have hCR : (C : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hC
  have hreal :
      (A : ℝ) * (((α + β) ^ 3 - 6 * (α + β) * α * β) / 1440 +
        ((α + β) ^ 3 - 6 * (α + β) * α * β) / (1440 * α ^ 2 * β ^ 2) +
        (α + β) / 144) =
      ((shintaniNegOne A B C : ℚ) : ℝ) := by
    have hsq : 1440 * α ^ 2 * β ^ 2 = 1440 * (α * β) ^ 2 := by ring
    have h6 : 6 * (α + β) * α * β = 6 * (α + β) * (α * β) := by ring
    rw [h6, hsq, hsum, hprod, shintaniNegOne_def]
    push_cast
    field_simp [hAR, hCR]
  have hC_eq := congrArg (Complex.ofReal : ℝ → ℂ) hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using hC_eq

/-- Openness of the punctured Shintani analytic-continuation domain
$\{s \in \mathbb{C} : -3/2 < \mathrm{Re}(s),\; s \notin \{1, 1/2, -1/2\}\}$. -/
theorem isOpen_shintaniDomain :
    IsOpen {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)} := by
  have h1 : IsOpen {s : ℂ | -(3 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen ({(1 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)}ᶜ) :=
    (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).isOpen_compl
  convert h1.inter h2 using 1
  ext s
  simp [not_or]

/-- Converts an `ENNReal` identity between a summable nonnegative series and a finite weighted sum
of nonnegative double series over `ℕ × ℕ` into the corresponding real equality. -/
theorem tsum_eq_sum_double_tsum_of_ennreal {ι : Type*} (S : Finset ι)
    {lhsTerm : ℕ → ℝ} (hlhs_nn : ∀ n, 0 ≤ lhsTerm n) (hlhs_sum : Summable lhsTerm)
    {c : ι → ℝ} (hc_pos : ∀ i ∈ S, 0 < c i)
    {term : ι → ℕ → ℕ → ℝ} (hterm_nn : ∀ i ∈ S, ∀ p q, 0 ≤ term i p q)
    (henn_eq : (∑' n : ℕ, ENNReal.ofReal (lhsTerm n)) =
      ∑ i ∈ S, ENNReal.ofReal (c i) * ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q)) :
    (∑' n : ℕ, lhsTerm n) = ∑ i ∈ S, c i * ∑' p : ℕ, ∑' q : ℕ, term i p q := by
  have hlhs_enn :
      ENNReal.ofReal (∑' n : ℕ, lhsTerm n) = ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) :=
    ENNReal.ofReal_tsum_of_nonneg hlhs_nn hlhs_sum
  have hrhs_ne_top :
      ∑ i ∈ S, ENNReal.ofReal (c i) *
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ := by
    rw [← henn_eq, ← hlhs_enn]
    exact ENNReal.ofReal_ne_top
  have hrhs_enn :
      ENNReal.ofReal (∑ i ∈ S, c i * ∑' p : ℕ, ∑' q : ℕ, term i p q) =
      ∑ i ∈ S, ENNReal.ofReal (c i) *
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) := by
    have hi_ne_top : ∀ i ∈ S,
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ := fun i hi htop ↦ by
      have hmul_ne := ne_top_of_le_ne_top hrhs_ne_top
        (Finset.single_le_sum (fun _ _ ↦ zero_le) hi)
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc_pos i hi)).ne'] at hmul_ne
      exact hmul_ne rfl
    rw [ENNReal.ofReal_sum_of_nonneg (s := S) (fun i hi ↦
      mul_nonneg (hc_pos i hi).le (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn i hi p q))]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ENNReal.ofReal_mul (hc_pos i hi).le]
    congr 1
    have hq_enn : ∀ p : ℕ,
        ENNReal.ofReal (∑' q : ℕ, term i p q) = ∑' q : ℕ, ENNReal.ofReal (term i p q) :=
      fun p ↦ by
        have hp_ne : ∑' q : ℕ, ENNReal.ofReal (term i p q) ≠ ⊤ :=
          ne_top_of_le_ne_top (hi_ne_top i hi)
            (le_tsum (fun p' ↦ ∑' q : ℕ, ENNReal.ofReal (term i p' q)) p)
        have hsum_q : Summable (term i p) :=
          (ENNReal.summable_toReal hp_ne).congr fun q ↦ ENNReal.toReal_ofReal (hterm_nn i hi p q)
        exact ENNReal.ofReal_tsum_of_nonneg (hterm_nn i hi p) hsum_q
    have hp_ne2 : ∑' p : ℕ, ENNReal.ofReal (∑' q : ℕ, term i p q) ≠ ⊤ := by
      simpa only [hq_enn] using hi_ne_top i hi
    have hsum_p : Summable fun p : ℕ ↦ ∑' q : ℕ, term i p q :=
      (ENNReal.summable_toReal hp_ne2).congr fun p ↦
        ENNReal.toReal_ofReal (tsum_nonneg fun q ↦ hterm_nn i hi p q)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p ↦ tsum_nonneg fun q ↦ hterm_nn i hi p q) hsum_p]
    exact tsum_congr hq_enn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hlhs_nn) (Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hc_pos i hi).le
      (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn i hi p q))).mp
    (hlhs_enn.trans (henn_eq.trans hrhs_enn.symm))

/-- **Shintani analytic-continuation bridge**: if `ζ : ℂ → ℂ` is analytic on the punctured Shintani
domain $\Omega = \{s : \mathrm{Re}(s) > -3/2,\; s \notin \{1, 1/2, -1/2\}\}$ and agrees with
$\sum_{i \in S} a_i^{-s} Z(s; \alpha_i, \beta_i)$ ($a_i, \alpha_i, \beta_i > 0$) on the real
half-line $\sigma > 1$, then equality holds throughout $\Omega$. -/
theorem eq_sum_shintaniConeZeta_on_domain {ι : Type*} (S : Finset ι)
    {a α β : ι → ℝ} (ha : ∀ i ∈ S, 0 < a i) (hα : ∀ i ∈ S, 0 < α i) (hβ : ∀ i ∈ S, 0 < β i)
    {ζ : ℂ → ℂ}
    (hζ_an : AnalyticOnNhd ℂ ζ
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)})
    (hreal : ∀ σ : ℝ, 1 < σ →
      ζ (σ : ℂ) = ∑ i ∈ S, ((a i : ℝ) : ℂ) ^ (-(σ : ℂ)) * shintaniConeZeta (α i) (β i) σ) :
    ∀ s : ℂ, -(3 / 2 : ℝ) < s.re → s ≠ 1 → s ≠ 1 / 2 → s ≠ -(1 / 2) →
      ζ s = ∑ i ∈ S, ((a i : ℝ) : ℂ) ^ (-s) * shintaniConeZeta (α i) (β i) s := by
  let Ω : Set ℂ := {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)}
  let F : ℂ → ℂ := fun s ↦
    ∑ i ∈ S, ((a i : ℝ) : ℂ) ^ (-s) * shintaniConeZeta (α i) (β i) s
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    refine Finset.analyticOnNhd_fun_sum S fun i hi ↦ ?_
    have haC : ((a i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i hi).ne'
    have hpow_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ ((a i : ℝ) : ℂ) ^ (-s)) Ω := by
      have heq : (fun s : ℂ ↦ ((a i : ℝ) : ℂ) ^ (-s)) =
          fun s : ℂ ↦ Complex.exp (Complex.log ((a i : ℝ) : ℂ) * (-s)) := by
        ext s
        exact Complex.cpow_def_of_ne_zero haC (-s)
      rw [heq]
      intro s _
      exact (analyticAt_const.mul analyticAt_id.neg).cexp
    exact hpow_an.mul (analyticOnNhd_shintaniConeZeta (hα i hi) (hβ i hi))
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ, ζ z = F z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let σ : ℝ := 2 + ε / 2
    have hmem : (σ : ℂ) ∈ U := hball ⟨by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (σ : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) := by push_cast [σ]; ring
      rw [hsub, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
      linarith, fun h ↦ by
      have := congrArg Complex.re h
      simp [σ] at this
      linarith⟩
    exact ⟨(σ : ℂ), hmem, hreal σ (by dsimp only [σ]; linarith)⟩
  have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hζ_an hF_an
    isPreconnected_shintaniDomain
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hfreq
  intro s hs1 hs2 hs3 hs4
  exact heqOn ⟨hs1, hs2, hs3, hs4⟩

/-- Specialization of `PaperLib.NumberTheory.eq_sum_shintaniConeZeta_on_domain` to $s = -1$ for
any function `ζ` differentiable on the punctured Shintani domain. -/
theorem eq_sum_shintaniConeZeta_neg_one {ι : Type*} (S : Finset ι)
    {a α β : ι → ℝ} (ha : ∀ i ∈ S, 0 < a i) (hα : ∀ i ∈ S, 0 < α i) (hβ : ∀ i ∈ S, 0 < β i)
    {ζ : ℂ → ℂ}
    (hζ_diff : DifferentiableOn ℂ ζ
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)})
    (hreal : ∀ σ : ℝ, 1 < σ →
      ζ (σ : ℂ) = ∑ i ∈ S, ((a i : ℝ) : ℂ) ^ (-(σ : ℂ)) * shintaniConeZeta (α i) (β i) σ) :
    ζ (-1) = ∑ i ∈ S, ((a i : ℝ) : ℂ) * shintaniConeZeta (α i) (β i) (-1) := by
  have hζ_an : AnalyticOnNhd ℂ ζ
      {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)} :=
    (Complex.analyticOnNhd_iff_differentiableOn isOpen_shintaniDomain).mpr hζ_diff
  have h := eq_sum_shintaniConeZeta_on_domain S ha hα hβ hζ_an hreal (-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [neg_neg, Complex.cpow_one] using h

end PaperLib.NumberTheory
