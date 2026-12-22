module

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Probability.GaussianTail.SzarekWerner
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Standard Gaussian Isoperimetric Profile, Bobkov's Inequality, and Bakry–Ledoux Inequality

This module defines the standard Gaussian isoperimetric profile $I(p) = \varphi(\Phi^{-1}(p))$ on
$(0, 1)$ (extended by $0$ outside), proves its closed-form formula, symmetry, ODE
$I(p)\,I''(p) = -1$, two-sided logarithmic bounds, global continuity, concavity, and Lipschitz
bounds, and proves Bobkov's two-point inequality and maximality theorem as well as the
one-dimensional Bakry–Ledoux functional Gaussian isoperimetric inequality under standard Lean
axioms.

## Main definitions

- `ProbabilityTheory.gaussianIsoperimetricProfile`: standard Gaussian isoperimetric profile
  $I(p) = \varphi(\Phi^{-1}(p))$ on $(0, 1)$ and $0$ outside $(0, 1)$.

## Main results

- `ProbabilityTheory.gaussianIsoperimetricProfile_eq_exp_erfInv`,
  `ProbabilityTheory.gaussianIsoperimetricProfile_one_sub`,
  `ProbabilityTheory.gaussianQ_neg_stdNormalQuantile`: closed-form formula, symmetry, and tail
  bridge.
- `ProbabilityTheory.hasDerivAt_gaussianIsoperimetricProfile`,
  `ProbabilityTheory.mul_iteratedDeriv_two_gaussianIsoperimetricProfile`,
  `ProbabilityTheory.continuous_gaussianIsoperimetricProfile`,
  `ProbabilityTheory.concaveOn_gaussianIsoperimetricProfile`,
  `ProbabilityTheory.abs_gaussianIsoperimetricProfile_sub_le`: ODE $I(p)\,I''(p) = -1$, continuity,
  concavity on $[0, 1]$, and compact-subinterval Lipschitz bounds.
- `ProbabilityTheory.half_mul_min_sqrt_log_le_gaussianIsoperimetricProfile`,
  `ProbabilityTheory.gaussianIsoperimetricProfile_le_two_sqrt_two_mul_min_sqrt_log`: two-sided
  logarithmic bounds on $[0, 1]$.
- `ProbabilityTheory.gaussianIsoperimetricProfile_midpoint_le`,
  `ProbabilityTheory.le_gaussianIsoperimetricProfile_of_two_point`: Bobkov's two-point inequality
  and maximality theorem.
- `ProbabilityTheory.gaussianIsoperimetricProfile_integral_gaussianReal_le`: one-dimensional
  Bakry–Ledoux functional Gaussian isoperimetric inequality.

## References

- C. Borell (1975), "The Brunn-Minkowski inequality in Gauss space", *Inventiones Mathematicae*
  30, 207–216.
- D. Bakry and M. Ledoux (1996), "Lévy-Gromov's isoperimetric inequality for an infinite
  dimensional diffusion generator", *Inventiones Mathematicae* 123, 259–281.
- S. G. Bobkov (1997), "An isoperimetric inequality on the discrete cube, and an elementary proof
  of the isoperimetric inequality in Gauss space", *The Annals of Probability* 25(1), 206–214.
- M. Ledoux (1998), "A short proof of the Gaussian isoperimetric inequality", in *High Dimensional
  Probability*, Birkhäuser, 229–232; and M. Ledoux (2005), *The Concentration of Measure
  Phenomenon*, American Mathematical Society.
- V. I. Bogachev (1998), *Gaussian Measures*, Mathematical Surveys and Monographs 62, American
  Mathematical Society.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma sq_le_sq_of_abs_le {a b : ℝ} (h : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
  sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg a) h 2

/-! ### Section 1: Standard Gaussian Isoperimetric Profile and Differential Identity -/

section Profile

/-- The standard Gaussian isoperimetric profile $I \colon \mathbb{R} \to \mathbb{R}$, equal to
$\varphi(\Phi^{-1}(p))$ for $p \in (0, 1)$ and $0$ outside $(0, 1)$. -/
def gaussianIsoperimetricProfile (p : ℝ) : ℝ :=
  if p ∈ Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) else 0

/-- Definitional unfolding of `gaussianIsoperimetricProfile`. -/
theorem gaussianIsoperimetricProfile_def (p : ℝ) : gaussianIsoperimetricProfile p =
    if p ∈ Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) else 0 := by rfl

/-- Value of `gaussianIsoperimetricProfile` on $(0, 1)$. -/
@[simp, grind =]
theorem gaussianIsoperimetricProfile_of_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianIsoperimetricProfile p = gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) := by
  rw [gaussianIsoperimetricProfile]; split_ifs; rfl

/-- Vanishing of `gaussianIsoperimetricProfile` outside $(0, 1)$. -/
@[simp, grind =]
theorem gaussianIsoperimetricProfile_of_notMem_Ioo {p : ℝ} (hp : p ∉ Ioo (0 : ℝ) 1) :
    gaussianIsoperimetricProfile p = 0 := by
  rw [gaussianIsoperimetricProfile]; simp [hp]

/-- Vanishing of `gaussianIsoperimetricProfile` on $(-\infty, 0]$. -/
@[grind =]
theorem gaussianIsoperimetricProfile_of_le_zero {p : ℝ} (hp : p ≤ 0) :
    gaussianIsoperimetricProfile p = 0 :=
  gaussianIsoperimetricProfile_of_notMem_Ioo fun h ↦ not_lt_of_ge hp h.1

/-- Vanishing of `gaussianIsoperimetricProfile` on $[1, \infty)$. -/
@[grind =]
theorem gaussianIsoperimetricProfile_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    gaussianIsoperimetricProfile p = 0 :=
  gaussianIsoperimetricProfile_of_notMem_Ioo fun h ↦ not_lt_of_ge hp h.2

/-- Value of `gaussianIsoperimetricProfile` at $0$. -/
@[grind =]
theorem gaussianIsoperimetricProfile_zero : gaussianIsoperimetricProfile 0 = 0 :=
  gaussianIsoperimetricProfile_of_le_zero le_rfl

/-- Value of `gaussianIsoperimetricProfile` at $1$. -/
@[grind =]
theorem gaussianIsoperimetricProfile_one : gaussianIsoperimetricProfile 1 = 0 :=
  gaussianIsoperimetricProfile_of_one_le le_rfl

/-- Closed-form expression $I(p) = (2\pi)^{-1/2} \exp(-\mathrm{erfInv}(2p - 1)^2)$ on $(0, 1)$. -/
theorem gaussianIsoperimetricProfile_eq_exp_erfInv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianIsoperimetricProfile p = (√(2 * π))⁻¹ * Real.exp (-Real.erfInv (2 * p - 1) ^ 2) := by
  rw [gaussianIsoperimetricProfile_of_mem_Ioo hp,
    TauCeti.Probability.quantile_gaussianReal_zero_one hp, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]; congr 2; rw [mul_pow, sq_sqrt zero_le_two]; ring

/-- Value of `gaussianIsoperimetricProfile` at the midpoint $2^{-1}$. -/
@[simp, grind =]
theorem gaussianIsoperimetricProfile_half : gaussianIsoperimetricProfile 2⁻¹ = (√(2 * π))⁻¹ := by
  rw [gaussianIsoperimetricProfile_eq_exp_erfInv ⟨by norm_num, by norm_num⟩]
  norm_num [Real.erfInv_zero]

/-- Value of `gaussianIsoperimetricProfile` at $2^{-1}$. -/
theorem gaussianIsoperimetricProfile_inv_two :
    gaussianIsoperimetricProfile 2⁻¹ = (√(2 * π))⁻¹ :=
  gaussianIsoperimetricProfile_half

/-- Nonnegativity of `gaussianIsoperimetricProfile` on all of $\mathbb{R}$. -/
theorem gaussianIsoperimetricProfile_nonneg (p : ℝ) : 0 ≤ gaussianIsoperimetricProfile p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [gaussianIsoperimetricProfile_of_mem_Ioo hp]; exact gaussianPDFReal_nonneg 0 1 _
  · simp [hp]

/-- Strict positivity of `gaussianIsoperimetricProfile p` holds iff $p \in (0, 1)$. -/
@[simp, grind =]
theorem gaussianIsoperimetricProfile_pos_iff {p : ℝ} :
    0 < gaussianIsoperimetricProfile p ↔ p ∈ Ioo (0 : ℝ) 1 := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1 <;> simp [hp, gaussianPDFReal_pos 0 1 _ one_ne_zero]

/-- Global upper bound $I(p) \le (2\pi)^{-1/2}$. -/
theorem gaussianIsoperimetricProfile_le_inv_sqrt_two_pi (p : ℝ) :
    gaussianIsoperimetricProfile p ≤ (√(2 * π))⁻¹ := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [gaussianIsoperimetricProfile_eq_exp_erfInv hp]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.erfInv (2 * p - 1))]))
  · rw [gaussianIsoperimetricProfile_of_notMem_Ioo hp]; positivity

/-- Global upper bound $I(p) \le (2\pi)^{-1/2} = I(1 / 2)$ for every $p \in \mathbb{R}$. -/
theorem gaussianIsoperimetricProfile_le_half_value (p : ℝ) :
    gaussianIsoperimetricProfile p ≤ (√(2 * π))⁻¹ :=
  gaussianIsoperimetricProfile_le_inv_sqrt_two_pi p

/-- Reflection symmetry $I(1 - p) = I(p)$ for all $p \in \mathbb{R}$. -/
theorem gaussianIsoperimetricProfile_one_sub (p : ℝ) :
    gaussianIsoperimetricProfile (1 - p) = gaussianIsoperimetricProfile p := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [gaussianIsoperimetricProfile_eq_exp_erfInv ⟨sub_pos.mpr hp.2, by linarith [hp.1]⟩,
      gaussianIsoperimetricProfile_eq_exp_erfInv hp,
      show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, Real.erfInv_neg, neg_sq]
  · simp [hp, show 1 - p ∉ Ioo (0 : ℝ) 1 from fun h ↦ hp ⟨by linarith [h.2], by linarith [h.1]⟩]

private lemma cdf_gaussianReal_mem_Ioo (t : ℝ) : cdf (gaussianReal 0 1) t ∈ Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t⟩

/-- Standard Gaussian CDF evaluated at its quantile on $(0, 1)$ recovers $p$. -/
@[simp, grind =]
theorem cdf_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p) = p := by
  linarith [gaussianQ_quantile_gaussianReal hp,
    gaussianQ_eq_one_sub_cdf ((gaussianReal 0 1).quantile p)]

/-- Standard Gaussian quantile evaluated at $\Phi(t)$ recovers $t$. -/
@[simp, grind =]
theorem quantile_cdf_gaussianReal_zero_one (t : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) t) = t :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective
    (cdf_quantile_gaussianReal_zero_one (cdf_gaussianReal_mem_Ioo t))

/-- Evaluating $I$ at $\Phi(t)$ gives $\varphi(t)$. -/
@[simp, grind =]
theorem gaussianIsoperimetricProfile_cdf (t : ℝ) :
    gaussianIsoperimetricProfile (cdf (gaussianReal 0 1) t) = gaussianPDFReal 0 1 t := by
  rw [gaussianIsoperimetricProfile_of_mem_Ioo (cdf_gaussianReal_mem_Ioo t),
    quantile_cdf_gaussianReal_zero_one]

/-- On $(0, 1)$, the upper Gaussian tail at $-\Phi^{-1}(p)$ equals $p$. -/
theorem gaussianQ_neg_stdNormalQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianQ (-stdNormalQuantile p) = p := by
  rw [stdNormalQuantile_eq_quantile]; exact gaussianQ_neg_quantile_gaussianReal hp

/-- Strict monotonicity of the standard Gaussian quantile on $(0, 1)$. -/
theorem strictMonoOn_quantile_gaussianReal_zero_one :
    StrictMonoOn ((gaussianReal 0 1).quantile) (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ha,
    TauCeti.Probability.quantile_gaussianReal_zero_one hb]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr two_pos)
  exact Real.strictMonoOn_erfInv ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

/-- Derivative of the standard Gaussian quantile: $(\Phi^{-1})'(p) = I(p)^{-1}$ on $(0, 1)$. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt ((gaussianReal 0 1).quantile) (gaussianIsoperimetricProfile p)⁻¹ p := by
  have hy : 2 * p - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have heq : (gaussianReal 0 1).quantile =ᶠ[𝓝 p] fun q ↦ √2 * Real.erfInv (2 * q - 1) := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
    exact TauCeti.Probability.quantile_gaussianReal_zero_one hq
  have hlin : HasDerivAt (fun q : ℝ ↦ 2 * q - 1) 2 p := by
    simpa using ((hasDerivAt_id' p).const_mul 2).sub_const 1
  refine ((((Real.hasDerivAt_erfInv hy).comp p hlin).const_mul √2).congr_of_eventuallyEq
    heq).congr_deriv ?_
  rw [gaussianIsoperimetricProfile_eq_exp_erfInv hp, mul_inv, inv_inv, Real.exp_neg, inv_inv,
    Real.sqrt_mul zero_le_two]
  ring

/-- First derivative of the Gaussian isoperimetric profile:
$I'(p) = -\Phi^{-1}(p)$ for $p \in (0, 1)$. -/
theorem hasDerivAt_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt gaussianIsoperimetricProfile (-((gaussianReal 0 1).quantile p)) p := by
  have hcomp := ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1
    ((gaussianReal 0 1).quantile p)).comp p
    (hasDerivAt_quantile_gaussianReal_zero_one hp)).congr_deriv <| by
      simp only [sub_zero, NNReal.coe_one, div_one]
      rw [gaussianIsoperimetricProfile_of_mem_Ioo hp, mul_assoc,
        mul_inv_cancel₀ (gaussianPDFReal_pos 0 1 _ one_ne_zero).ne', mul_one]
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using gaussianIsoperimetricProfile_of_mem_Ioo hq

/-- Pointwise first derivative formula $I'(p) = -\Phi^{-1}(p)$ for $p \in (0, 1)$. -/
theorem deriv_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    deriv gaussianIsoperimetricProfile p = -((gaussianReal 0 1).quantile p) :=
  (hasDerivAt_gaussianIsoperimetricProfile hp).deriv

/-- Second derivative identity $I''(p) = -I(p)^{-1}$, encoding $I(p) I''(p) = -1$ on $(0, 1)$. -/
theorem hasDerivAt_neg_quantile_gaussianReal_zero_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun q ↦ -((gaussianReal 0 1).quantile q))
      (-(gaussianIsoperimetricProfile p)⁻¹) p :=
  (hasDerivAt_quantile_gaussianReal_zero_one hp).fun_neg

/-- On $(0, 1)$, `deriv gaussianIsoperimetricProfile` has derivative $-(I(p))^{-1}$ at $p$. -/
theorem hasDerivAt_deriv_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv gaussianIsoperimetricProfile) (-(gaussianIsoperimetricProfile p)⁻¹) p := by
  refine (hasDerivAt_neg_quantile_gaussianReal_zero_one hp).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq using deriv_gaussianIsoperimetricProfile hq

/-- Differential identity $I(p)\,I''(p) = -1$ for every $p \in (0, 1)$. -/
theorem mul_iteratedDeriv_two_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianIsoperimetricProfile p * deriv (deriv gaussianIsoperimetricProfile) p = -1 := by
  rw [(hasDerivAt_deriv_gaussianIsoperimetricProfile hp).deriv, mul_neg,
    mul_inv_cancel₀ (gaussianIsoperimetricProfile_pos_iff.mpr hp).ne']

end Profile

/-! ### Section 2: Explicit Two-Sided Logarithmic Bounds, Continuity, and Concavity -/

section LogBoundsAndConcavity

private lemma sqrt_two_pi_mul_exp_mul_gaussianPDFReal (t : ℝ) :
    √(2 * π) * Real.exp (t ^ 2 / 2) * gaussianPDFReal 0 1 t = 1 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_comm (√_), mul_assoc,
    ← mul_assoc _ (√_)⁻¹, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma log_bounds_of_mem_Ioc {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    (1 / 2) * p * √(Real.log (1 / p)) ≤ gaussianIsoperimetricProfile p ∧
      gaussianIsoperimetricProfile p ≤ 2 * √2 * p * √(Real.log (1 / p)) := by
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, by linarith⟩
  set t := -((gaussianReal 0 1).quantile p)
  have hQt : gaussianQ t = p := gaussianQ_neg_quantile_gaussianReal hp_mem
  have ht : 0 ≤ t := by
    have hle := strictMonoOn_quantile_gaussianReal_zero_one.monotoneOn hp_mem
      ⟨by norm_num, by norm_num⟩ hp_half
    rw [quantile_gaussianReal_zero_one_half] at hle; linarith
  have hIp : gaussianIsoperimetricProfile p = gaussianPDFReal 0 1 t := by
    rw [gaussianIsoperimetricProfile_of_mem_Ioo hp_mem,
      show (gaussianReal 0 1).quantile p = -t by dsimp only [t]; ring,
      TauCeti.Probability.gaussianPDFReal_zero_neg]
  have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
  have hs_le : (√(t ^ 2 + 4) + t) / 2 ≤ t + 1 := by
    linarith [Real.sqrt_le_iff.mpr ⟨by linarith, (by nlinarith : t ^ 2 + 4 ≤ (t + 2) ^ 2)⟩]
  refine ⟨?_, ?_⟩
  · have hbirn : gaussianPDFReal 0 1 t / (t + 1) < p :=
      ((div_le_div_iff₀ (by linarith) (by positivity)).mpr (by nlinarith)).trans_lt
        (hQt ▸ two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ t)
    have hinv_p : 1 / p ≤ Real.exp ((t + 1) ^ 2) := by
      have h1 : 1 / p < (t + 1) / gaussianPDFReal 0 1 t :=
        (div_lt_div_iff₀ hp0 hφ_pos).mpr (by linarith [(div_lt_iff₀ (by linarith)).mp hbirn])
      have h2 : (t + 1) / gaussianPDFReal 0 1 t = √(2 * π) * (t + 1) * Real.exp (t ^ 2 / 2) := by
        rw [div_eq_iff hφ_pos.ne']
        linear_combination -(t + 1) * sqrt_two_pi_mul_exp_mul_gaussianPDFReal t
      have hs2p_e : √(2 * π) ≤ Real.exp 1 := ((Real.sqrt_lt' (Real.exp_pos 1)).mpr
        (by nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9])).le
      have hprod := mul_le_mul_of_nonneg_right (mul_le_mul hs2p_e
        (by linarith [Real.add_one_le_exp t] : t + 1 ≤ Real.exp t) (by linarith)
        (Real.exp_pos 1).le) (Real.exp_pos (t ^ 2 / 2)).le
      refine h1.le.trans (h2 ▸ hprod.trans ?_)
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hlog_le : √(Real.log (1 / p)) ≤ t + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, (Real.log_le_iff_le_exp (by positivity)).mpr hinv_p⟩
    have hmit : p / gaussianPDFReal 0 1 t ≤ 2 / (t + 1) := by
      have hm := millsRatio_le_mitrinovic ht; rw [millsRatio_def, hQt] at hm
      have h8pi : 1 ≤ √(t ^ 2 + 8 / π) := Real.le_sqrt_of_sq_le
        (by nlinarith [(lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four] : 2 * π < 8)])
      exact hm.trans (div_le_div_of_nonneg_left zero_le_two (by linarith) (by linarith))
    rw [hIp]; linarith [(div_le_div_iff₀ hφ_pos (by linarith : 0 < t + 1)).mp hmit,
      mul_le_mul_of_nonneg_left hlog_le hp0.le]
  · have hφ_le : gaussianPDFReal 0 1 t ≤ p * (t + 1) := by
      have hb := two_div_sqrt_add_lt_millsRatio t; rw [millsRatio_def, hQt] at hb
      nlinarith [(div_lt_div_iff₀ (by positivity) hφ_pos).mp hb]
    have hchern : Real.exp (t ^ 2 / 2) ≤ 1 / p := by
      have hc := hQt ▸ gaussianQ_le_half_mul_exp_neg_sq_div_two ht; rw [le_div_iff₀ hp0]
      have hexp : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero]
      nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (t ^ 2 / 2)).le,
        Real.exp_pos (t ^ 2 / 2)]
    have ht_le : t ≤ √(2 * Real.log (1 / p)) := Real.le_sqrt_of_sq_le <| by
      linarith [Real.log_exp (t ^ 2 / 2) ▸ Real.log_le_log (Real.exp_pos (t ^ 2 / 2)) hchern]
    have hone_le : 1 ≤ √(2 * Real.log (1 / p)) := by
      have hlogp : Real.log 2 ≤ Real.log (1 / p) :=
        Real.log_le_log two_pos ((le_div_iff₀ hp0).mpr (by linarith))
      exact Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9])
    have ht1_le : t + 1 ≤ 2 * √2 * √(Real.log (1 / p)) := by
      rw [mul_assoc, ← Real.sqrt_mul zero_le_two]; linarith
    rw [hIp]; linarith [mul_le_mul_of_nonneg_left ht1_le hp0.le]

private lemma log_bounds_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (1 / 2) * min p (1 - p) * √(Real.log (1 / min p (1 - p))) ≤
        gaussianIsoperimetricProfile p ∧ gaussianIsoperimetricProfile p ≤
        2 * √2 * min p (1 - p) * √(Real.log (1 / min p (1 - p))) := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0; · simp
  rcases eq_or_lt_of_le hp.2 with rfl | hp1; · simp
  rcases le_total p (1 / 2) with hp_half | hp_half
  · rw [min_eq_left (by linarith)]; exact log_bounds_of_mem_Ioc hp0 hp_half
  · rw [min_eq_right (by linarith), ← gaussianIsoperimetricProfile_one_sub]
    exact log_bounds_of_mem_Ioc (by linarith) (by linarith)

/-- Global lower bound $\frac{1}{2} m \sqrt{\log(1 / m)} \le I(p)$ on $[0, 1]$,
$m = \min(p, 1 - p)$. -/
theorem half_mul_min_sqrt_log_le_gaussianIsoperimetricProfile {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (1 / 2) * min p (1 - p) * √(Real.log (1 / min p (1 - p))) ≤
      gaussianIsoperimetricProfile p :=
  (log_bounds_of_mem_Icc hp).1

/-- Global upper bound $I(p) \le 2\sqrt{2} m \sqrt{\log(1 / m)}$ on $[0, 1]$,
$m = \min(p, 1 - p)$. -/
theorem gaussianIsoperimetricProfile_le_two_sqrt_two_mul_min_sqrt_log {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : gaussianIsoperimetricProfile p ≤
      2 * √2 * min p (1 - p) * √(Real.log (1 / min p (1 - p))) :=
  (log_bounds_of_mem_Icc hp).2

private lemma continuousAt_gaussianIsoperimetricProfile_zero :
    ContinuousAt gaussianIsoperimetricProfile 0 := by
  rw [ContinuousAt, gaussianIsoperimetricProfile_zero]
  have hmaj_zero : Tendsto (fun p : ℝ ↦ 2 * √2 * √(max p 0)) (𝓝 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun p : ℝ ↦ 2 * √2 * √(max p 0)).continuousAt
      (x := 0)).tendsto
  refine squeeze_zero' (Eventually.of_forall gaussianIsoperimetricProfile_nonneg) ?_ hmaj_zero
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with p hp_lt
  rcases le_or_gt p 0 with hp0 | hp0
  · rw [gaussianIsoperimetricProfile_of_le_zero hp0]; positivity
  · rw [max_eq_left hp0.le]
    have hsqrt_le : √(Real.log (1 / p)) ≤ √(1 / p) := Real.sqrt_le_sqrt
      ((Real.log_le_iff_le_exp (by positivity)).mpr
        ((lt_add_one (1 / p)).le.trans (Real.add_one_le_exp (1 / p))))
    have hp_sqrt : p * √(1 / p) = √p := (pow_left_inj₀ (by positivity) (by positivity)
      two_ne_zero).mp <| by rw [mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hp0.le]; field_simp
    exact (log_bounds_of_mem_Ioc hp0 hp_lt.le).2.trans
      ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by rw [mul_assoc, hp_sqrt]))

/-- Global continuity of the Gaussian isoperimetric profile $I$ on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianIsoperimetricProfile : Continuous gaussianIsoperimetricProfile := by
  rw [continuous_iff_continuousAt]; intro p
  rcases lt_trichotomy p 0 with hp0 | rfl | hp0
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) p).congr ?_
    filter_upwards [Iio_mem_nhds hp0] with q hq using
      (gaussianIsoperimetricProfile_of_le_zero hq.le).symm
  · exact continuousAt_gaussianIsoperimetricProfile_zero
  · rcases lt_trichotomy p 1 with hp1 | rfl | hp1
    · exact (hasDerivAt_gaussianIsoperimetricProfile ⟨hp0, hp1⟩).continuousAt
    · have h0 : ContinuousAt gaussianIsoperimetricProfile ((1 : ℝ) - 1) :=
        sub_self (1 : ℝ) ▸ continuousAt_gaussianIsoperimetricProfile_zero
      exact (h0.comp (continuous_const.sub continuous_id').continuousAt).congr
        (Eventually.of_forall gaussianIsoperimetricProfile_one_sub)
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) p).congr ?_
      filter_upwards [Ioi_mem_nhds hp1] with q hq using
        (gaussianIsoperimetricProfile_of_one_le hq.le).symm

/-- Concavity of the Gaussian isoperimetric profile $I$ on $[0, 1]$. -/
theorem concaveOn_gaussianIsoperimetricProfile :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) gaussianIsoperimetricProfile := by
  refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1)
    continuous_gaussianIsoperimetricProfile.continuousOn ?_).concaveOn
  rw [interior_Icc]; intro a ha b hb hab
  rw [deriv_gaussianIsoperimetricProfile ha, deriv_gaussianIsoperimetricProfile hb]
  exact neg_lt_neg (strictMonoOn_quantile_gaussianReal_zero_one ha hb hab)

/-- Minimum of $I$ on any closed subinterval $[a, b] \subseteq [0, 1]$ is attained at an endpoint:
$\min(I(a), I(b)) \le I(q)$ for all $q \in [a, b]$. -/
theorem min_le_gaussianIsoperimetricProfile_of_mem_Icc {a b q : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hq : q ∈ Icc a b) :
    min (gaussianIsoperimetricProfile a) (gaussianIsoperimetricProfile b) ≤
      gaussianIsoperimetricProfile q := by
  rcases eq_or_lt_of_le (hq.1.trans hq.2) with rfl | hab
  · obtain rfl : q = a := le_antisymm hq.2 hq.1; simp
  · set t := (q - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hq.1) (sub_pos.mpr hab).le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one (sub_pos.mpr hab)).mpr (by linarith [hq.2]))
    have hcomb : (1 - t) * a + t * b = q := by dsimp [t]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hconc := concaveOn_gaussianIsoperimetricProfile.2
      ⟨ha, hq.1.trans (hq.2.trans hb)⟩ ⟨ha.trans (hq.1.trans hq.2), hb⟩ ht1 ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hconc
    nlinarith [min_le_left (gaussianIsoperimetricProfile a) (gaussianIsoperimetricProfile b),
      min_le_right (gaussianIsoperimetricProfile a) (gaussianIsoperimetricProfile b)]

/-- Lipschitz continuity of `gaussianIsoperimetricProfile` on every closed subinterval
$[a, b] \subseteq (0, 1)$, with Lipschitz constant $\max(|\Phi^{-1}(a)|, |\Phi^{-1}(b)|)$. -/
theorem abs_gaussianIsoperimetricProfile_sub_le {a b x y : ℝ}
    (ha : 0 < a) (hb : b < 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |gaussianIsoperimetricProfile x - gaussianIsoperimetricProfile y| ≤
      max |(gaussianReal 0 1).quantile a| |(gaussianReal 0 1).quantile b| * |x - y| := by
  set L := max |(gaussianReal 0 1).quantile a| |(gaussianReal 0 1).quantile b|
  have hml := le_max_left |(gaussianReal 0 1).quantile a| |(gaussianReal 0 1).quantile b|
  have hmr := le_max_right |(gaussianReal 0 1).quantile a| |(gaussianReal 0 1).quantile b|
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, (hx.1.trans hx.2).trans_lt hb⟩
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le (hx.1.trans hx.2), hb⟩
  have hderiv : ∀ z ∈ Icc a b,
      HasDerivAt gaussianIsoperimetricProfile (-((gaussianReal 0 1).quantile z)) z ∧
        ‖-((gaussianReal 0 1).quantile z)‖ ≤ L := fun z hz ↦ by
    have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
    refine ⟨hasDerivAt_gaussianIsoperimetricProfile hz01, ?_⟩
    rw [Real.norm_eq_abs, abs_neg]
    have hqa := strictMonoOn_quantile_gaussianReal_zero_one.monotoneOn ha01 hz01 hz.1
    have hqb := strictMonoOn_quantile_gaussianReal_zero_one.monotoneOn hz01 hb01 hz.2
    exact abs_le.mpr ⟨by linarith [neg_abs_le ((gaussianReal 0 1).quantile a)],
      by linarith [le_abs_self ((gaussianReal 0 1).quantile b)]⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hderiv z hz).1.hasDerivWithinAt) (fun z hz ↦ (hderiv z hz).2)
    (convex_Icc a b) hy hx

end LogBoundsAndConcavity

/-! ### Section 3: Bobkov's Two-Point Inequality and Maximality Theorem -/

section BobkovTwoPoint

private lemma hasDerivAt_sqrt_sq_add_sq {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hne : f x ^ 2 + x ^ 2 ≠ 0) : HasDerivAt (fun t ↦ √(f t ^ 2 + t ^ 2))
      ((x + f x * f') / √(f x ^ 2 + x ^ 2)) x := by
  have hpos : 0 < √(f x ^ 2 + x ^ 2) := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
  have hf2 : HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x :=
    (funext fun t ↦ sq (f t)) ▸ (hf.fun_mul hf).congr_deriv (by ring)
  refine (((hf2.fun_add (hasDerivAt_pow 2 x)).congr_deriv (by ring :
    2 * f x * f' + 2 * x ^ (2 - 1) = 2 * (x + f x * f'))).sqrt hne).congr_deriv ?_
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.ne') hpos.ne']; ring

private lemma tendsto_inv_nat_add (k : ℝ) : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop)

private lemma sub_mul_gaussianPDFReal_pos_of_lt {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    0 < (cdf (gaussianReal 0 1) t₂ - cdf (gaussianReal 0 1) t₁) -
      (t₂ * gaussianPDFReal 0 1 t₂ - t₁ * gaussianPDFReal 0 1 t₁) := by
  have hcont_φ := (TauCeti.Probability.contDiff_gaussianPDFReal 0 1 (n := 0)).continuous
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ cdf (gaussianReal 0 1) u - u * gaussianPDFReal 0 1 u)
      (s ^ 2 * gaussianPDFReal 0 1 s) s := fun s ↦
    (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s).fun_sub
      ((hasDerivAt_id' s).fun_mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 s))))
      |>.congr_deriv (by simp only [sub_zero, NNReal.coe_one, div_one]; ring)
  have hsub : (cdf (gaussianReal 0 1) t₂ - cdf (gaussianReal 0 1) t₁) -
      (t₂ * gaussianPDFReal 0 1 t₂ - t₁ * gaussianPDFReal 0 1 t₁) =
        ∫ s in t₁..t₂, s ^ 2 * gaussianPDFReal 0 1 s := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (((continuous_pow 2).mul hcont_φ).intervalIntegrable t₁ t₂)]; ring
  rw [hsub]
  refine intervalIntegral.integral_pos ht ((continuous_pow 2).mul hcont_φ).continuousOn
    (fun s _ ↦ mul_nonneg (sq_nonneg s) (gaussianPDFReal_nonneg 0 1 s)) ?_
  rcases eq_or_ne t₁ 0 with rfl | ht₁
  · exact ⟨t₂, ⟨ht.le, le_rfl⟩, mul_pos (sq_pos_of_pos ht) (gaussianPDFReal_pos 0 1 t₂ one_ne_zero)⟩
  · exact ⟨t₁, ⟨le_rfl, ht.le⟩, mul_pos (sq_pos_of_ne_zero ht₁)
      (gaussianPDFReal_pos 0 1 t₁ one_ne_zero)⟩

private lemma strictConvexOn_exp_sq_div_two :
    StrictConvexOn ℝ univ (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (u ^ 2 / 2)) (s * Real.exp (s ^ 2 / 2)) s :=
    fun s ↦ (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).exp.congr_deriv (by ring)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun u ↦ u * Real.exp (u ^ 2 / 2))
      ((1 + s ^ 2) * Real.exp (s ^ 2 / 2)) s := fun s ↦
    ((hasDerivAt_id' s).fun_mul (hd s)).congr_deriv (by ring)
  have hmono : StrictMono (fun u ↦ u * Real.exp (u ^ 2 / 2)) :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hd2 s).deriv]; positivity
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ (by fun_prop) fun a _ b _ hab ↦ ?_
  rw [(hd a).deriv, (hd b).deriv]; exact hmono hab

private lemma two_mul_sub_lt_integral_exp_neg_mul_exp_sum {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    2 * (t₂ - t₁) < (∫ s in t₁..t₂, Real.exp (-s ^ 2 / 2)) *
      (Real.exp (t₁ ^ 2 / 2) + Real.exp (t₂ ^ 2 / 2)) := by
  have hcont_neg : Continuous (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) := by fun_prop
  have hcont_pos : Continuous (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) := by fun_prop
  set Jm := ∫ s in t₁..t₂, Real.exp (-s ^ 2 / 2)
  set Jp := ∫ s in t₁..t₂, Real.exp (s ^ 2 / 2)
  have hJm_pos : 0 < Jm := intervalIntegral.intervalIntegral_pos_of_pos
    (hcont_neg.intervalIntegrable t₁ t₂) (fun _ ↦ Real.exp_pos _) ht
  have hcs : (t₂ - t₁) ^ 2 ≤ Jm * Jp := by
    have hpt : ∀ s, 2 * (Jm * (t₂ - t₁)) ≤
        Jm ^ 2 * Real.exp (s ^ 2 / 2) + (t₂ - t₁) ^ 2 * Real.exp (-s ^ 2 / 2) := fun s ↦ by
      have hexp : (Jm * Real.exp (s ^ 2 / 4) - (t₂ - t₁) * Real.exp (-s ^ 2 / 4)) ^ 2 =
          Jm ^ 2 * Real.exp (s ^ 2 / 2) + (t₂ - t₁) ^ 2 * Real.exp (-s ^ 2 / 2) -
            2 * (Jm * (t₂ - t₁)) := by
        rw [sub_sq, mul_pow, mul_pow, sq (Real.exp _), sq (Real.exp _), ← Real.exp_add,
          ← Real.exp_add, show s ^ 2 / 4 + s ^ 2 / 4 = s ^ 2 / 2 by ring,
          show -s ^ 2 / 4 + -s ^ 2 / 4 = -s ^ 2 / 2 by ring]
        have h1 : Real.exp (s ^ 2 / 4) * Real.exp (-s ^ 2 / 4) = 1 := by
          rw [← Real.exp_add, show s ^ 2 / 4 + -s ^ 2 / 4 = 0 by ring, Real.exp_zero]
        linear_combination -(2 * Jm * (t₂ - t₁)) * h1
      linarith [sq_nonneg (Jm * Real.exp (s ^ 2 / 4) - (t₂ - t₁) * Real.exp (-s ^ 2 / 4))]
    have hint := intervalIntegral.integral_mono_on ht.le (intervalIntegrable_const (μ := volume))
      (((hcont_pos.const_mul (Jm ^ 2)).add (hcont_neg.const_mul ((t₂ - t₁) ^ 2))).intervalIntegrable
        t₁ t₂) (fun s _ ↦ hpt s)
    dsimp only [Pi.add_apply] at hint
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add ((hcont_pos.const_mul (Jm ^ 2)).intervalIntegrable t₁ t₂)
        ((hcont_neg.const_mul ((t₂ - t₁) ^ 2)).intervalIntegrable t₁ t₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    by_contra hlt; push Not at hlt; nlinarith
  have htrap : Jp < (t₂ - t₁) * (Real.exp (t₁ ^ 2 / 2) + Real.exp (t₂ ^ 2 / 2)) / 2 := by
    have hlen : 0 < t₂ - t₁ := sub_pos.mpr ht
    let L : ℝ → ℝ := fun s ↦ (t₂ - s) / (t₂ - t₁) * Real.exp (t₁ ^ 2 / 2) +
      (s - t₁) / (t₂ - t₁) * Real.exp (t₂ ^ 2 / 2)
    have hL_cont : Continuous L := by dsimp only [L]; fun_prop
    have hlt_int : Jp < ∫ s in t₁..t₂, L s :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
        hcont_pos.continuousOn hL_cont.continuousOn (fun s hs ↦ by
          have hc := strictConvexOn_exp_sq_div_two.convexOn.2 (mem_univ t₁) (mem_univ t₂)
            (div_nonneg (sub_nonneg.mpr hs.2) hlen.le)
            (div_nonneg (sub_nonneg.mpr hs.1.le) hlen.le) (by field_simp; ring)
          simpa only [smul_eq_mul, L, show (t₂ - s) / (t₂ - t₁) * t₁ +
            (s - t₁) / (t₂ - t₁) * t₂ = s by field_simp; ring] using hc)
        ⟨(t₁ + t₂) / 2, ⟨by linarith, by linarith⟩, by
          have hc := strictConvexOn_exp_sq_div_two.2 (mem_univ t₁) (mem_univ t₂) ht.ne
            (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
          simpa only [smul_eq_mul, L,
            show (1 / 2 : ℝ) * t₁ + (1 / 2) * t₂ = (t₁ + t₂) / 2 by ring,
            show (t₂ - (t₁ + t₂) / 2) / (t₂ - t₁) = 1 / 2 by field_simp; ring,
            show ((t₁ + t₂) / 2 - t₁) / (t₂ - t₁) = 1 / 2 by field_simp; ring] using hc⟩
    set c₁ := Real.exp (t₁ ^ 2 / 2) / (t₂ - t₁); set c₂ := Real.exp (t₂ ^ 2 / 2) / (t₂ - t₁)
    have hd : ∀ s : ℝ, HasDerivAt
        (fun u ↦ (c₂ - c₁) * (u ^ 2 / 2) + (c₁ * t₂ - c₂ * t₁) * u) (L s) s := fun s ↦
      ((((hasDerivAt_pow 2 s).div_const 2).const_mul (c₂ - c₁)).fun_add
        ((hasDerivAt_id' s).const_mul (c₁ * t₂ - c₂ * t₁))).congr_deriv
        (by dsimp only [L, c₁, c₂]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hL_cont.intervalIntegrable t₁ t₂)] at hlt_int
    exact hlt_int.trans_eq (by have := hlen.ne'; dsimp only [c₁, c₂]; field_simp; ring)
  nlinarith [lt_of_le_of_lt hcs (mul_lt_mul_of_pos_left htrap hJm_pos), sub_pos.mpr ht]

private lemma gaussianIsoperimetricProfile_midpoint_le_of_mem_Ioo_ge_half {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y)
    (hp_half : 1 / 2 ≤ (x + y) / 2) :
    gaussianIsoperimetricProfile ((x + y) / 2) ≤
      (1 / 2) * √(gaussianIsoperimetricProfile x ^ 2 + ((x - y) / 2) ^ 2) +
        (1 / 2) * √(gaussianIsoperimetricProfile y ^ 2 + ((x - y) / 2) ^ 2) := by
  set p := (x + y) / 2; set a₀ := (y - x) / 2
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; linarith
  let g : ℝ → ℝ := fun a ↦
    (1 / 2) * √(gaussianIsoperimetricProfile (p + a) ^ 2 + a ^ 2) +
      (1 / 2) * √(gaussianIsoperimetricProfile (p - a) ^ 2 + a ^ 2)
  have hp_mem : ∀ a ∈ Icc 0 a₀, p + a ∈ Ioo (0 : ℝ) 1 ∧ p - a ∈ Ioo (0 : ℝ) 1 := fun a ha ↦ by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [p, a₀] at ha ⊢ <;>
      linarith [hx.1, hx.2, hy.1, hy.2, ha.1, ha.2]
  have hg_deriv : ∀ a ∈ Icc 0 a₀, HasDerivAt g
      (((a - (gaussianReal 0 1).quantile (p + a) * gaussianIsoperimetricProfile (p + a)) /
          √(gaussianIsoperimetricProfile (p + a) ^ 2 + a ^ 2) +
        (a + (gaussianReal 0 1).quantile (p - a) * gaussianIsoperimetricProfile (p - a)) /
          √(gaussianIsoperimetricProfile (p - a) ^ 2 + a ^ 2)) / 2) a := fun a ha ↦ by
    obtain ⟨hpa, hma⟩ := hp_mem a ha
    have hIp_pos := gaussianIsoperimetricProfile_pos_iff.mpr hpa
    have hIm_pos := gaussianIsoperimetricProfile_pos_iff.mpr hma
    have hd_pa : HasDerivAt (fun u ↦ gaussianIsoperimetricProfile (p + u))
        (-((gaussianReal 0 1).quantile (p + a))) a :=
      ((hasDerivAt_gaussianIsoperimetricProfile hpa).comp a
        ((hasDerivAt_id' a).const_add p)).congr_deriv (by ring)
    have hd_ma : HasDerivAt (fun u ↦ gaussianIsoperimetricProfile (p - u))
        ((gaussianReal 0 1).quantile (p - a)) a :=
      ((hasDerivAt_gaussianIsoperimetricProfile hma).comp a
        ((hasDerivAt_const a p).fun_sub (hasDerivAt_id' a))).congr_deriv (by ring)
    exact (((hasDerivAt_sqrt_sq_add_sq hd_pa (by positivity)).const_mul (1 / 2)).fun_add
      ((hasDerivAt_sqrt_sq_add_sq hd_ma (by positivity)).const_mul (1 / 2))).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Icc 0 a₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a₀)
      (fun a ha ↦ (hg_deriv a ha).continuousAt.continuousWithinAt)
      (by rw [interior_Icc]; exact fun a ha ↦
        (hg_deriv a ⟨ha.1.le, ha.2.le⟩).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Icc]; intro a ha; have ha_cc : a ∈ Icc 0 a₀ := ⟨ha.1.le, ha.2.le⟩
    rw [(hg_deriv a ha_cc).deriv]; obtain ⟨hpa, hma⟩ := hp_mem a ha_cc
    set tm := (gaussianReal 0 1).quantile (p - a); set tp := (gaussianReal 0 1).quantile (p + a)
    have htm_lt_tp := strictMonoOn_quantile_gaussianReal_zero_one hma hpa (by linarith [ha.1])
    rw [gaussianIsoperimetricProfile_of_mem_Ioo hpa, gaussianIsoperimetricProfile_of_mem_Ioo hma]
    have hΦ_tp : cdf (gaussianReal 0 1) tp = p + a := cdf_quantile_gaussianReal_zero_one hpa
    have hΦ_tm : cdf (gaussianReal 0 1) tm = p - a := cdf_quantile_gaussianReal_zero_one hma
    have hsum_nonneg : 0 ≤ tm + tp := by
      have hΦ_le : cdf (gaussianReal 0 1) (-tm) ≤ cdf (gaussianReal 0 1) tp := by
        rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hΦ_tm, hΦ_tp]; linarith
      linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp hΦ_le]
    have hφp_pos : 0 < gaussianPDFReal 0 1 tp := gaussianPDFReal_pos 0 1 tp one_ne_zero
    have hφm_pos : 0 < gaussianPDFReal 0 1 tm := gaussianPDFReal_pos 0 1 tm one_ne_zero
    set Np := a - tp * gaussianPDFReal 0 1 tp; set Nm := a + tm * gaussianPDFReal 0 1 tm
    set Dp := √(gaussianPDFReal 0 1 tp ^ 2 + a ^ 2); set Dm := √(gaussianPDFReal 0 1 tm ^ 2 + a ^ 2)
    have hDp_pos : 0 < Dp := Real.sqrt_pos.mpr (by positivity)
    have hDm_pos : 0 < Dm := Real.sqrt_pos.mpr (by positivity)
    have hA : 0 < Np + Nm := by
      have hpos := sub_mul_gaussianPDFReal_pos_of_lt htm_lt_tp
      rw [hΦ_tp, hΦ_tm] at hpos; dsimp only [Np, Nm]; linarith
    have hB : 0 < Nm := by
      rcases le_or_gt 0 tm with htm0 | htm0; · dsimp only [Nm]; nlinarith [ha.1]
      · set u := -tm
        have hpos_u := sub_mul_gaussianPDFReal_pos_of_lt (neg_pos.mpr htm0 : 0 < u)
        rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, zero_mul, sub_zero] at hpos_u
        have hΦ_mono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
          (by dsimp only [u]; linarith : u ≤ tp)
        have hΦ_neg : cdf (gaussianReal 0 1) tm = 1 - cdf (gaussianReal 0 1) u := by
          simpa only [u, neg_neg] using TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-tm)
        have htm_u : tm * gaussianPDFReal 0 1 tm = -u * gaussianPDFReal 0 1 u := by
          dsimp only [u]; rw [TauCeti.Probability.gaussianPDFReal_zero_neg 1 tm]; ring
        dsimp only [Nm]; linarith [hΦ_tp, hΦ_tm]
    have hC : 0 < Nm * gaussianPDFReal 0 1 tp + Np * gaussianPDFReal 0 1 tm := by
      have hint : (∫ s in tm..tp, gaussianPDFReal 0 1 s) = 2 * a := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero s)
          ((TauCeti.Probability.contDiff_gaussianPDFReal 0 1
            (n := 0)).continuous.intervalIntegrable tm tp), hΦ_tp, hΦ_tm]; ring
      rw [show (gaussianPDFReal 0 1) = fun s ↦ (√(2 * π))⁻¹ * Real.exp (-s ^ 2 / 2) by
        ext s; rw [TauCeti.Probability.gaussianPDFReal_zero_one,
          show -(s ^ 2 / 2) = -s ^ 2 / 2 by ring], intervalIntegral.integral_const_mul] at hint
      set Jm := ∫ s in tm..tp, Real.exp (-s ^ 2 / 2)
      have hJm_eq : 2 * a * √(2 * π) = Jm := by
        rw [← hint]; dsimp only [Jm]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
      have hident : (Nm * gaussianPDFReal 0 1 tp + Np * gaussianPDFReal 0 1 tm) *
          (2 * √(2 * π) ^ 2 * Real.exp (tm ^ 2 / 2) * Real.exp (tp ^ 2 / 2)) =
          Jm * (Real.exp (tm ^ 2 / 2) + Real.exp (tp ^ 2 / 2)) - 2 * (tp - tm) := by
        dsimp only [Nm, Np] at hJm_eq ⊢
        linear_combination (Real.exp (tm ^ 2 / 2) + Real.exp (tp ^ 2 / 2)) * hJm_eq +
          (2 * a * √(2 * π) * Real.exp (tm ^ 2 / 2) - 2 * (tp - tm) * √(2 * π) *
            Real.exp (tm ^ 2 / 2) * gaussianPDFReal 0 1 tm) *
            sqrt_two_pi_mul_exp_mul_gaussianPDFReal tp +
          (2 * a * √(2 * π) * Real.exp (tp ^ 2 / 2) - 2 * (tp - tm)) *
            sqrt_two_pi_mul_exp_mul_gaussianPDFReal tm
      have hprod_pos : 0 < (Nm * gaussianPDFReal 0 1 tp + Np * gaussianPDFReal 0 1 tm) *
          (2 * √(2 * π) ^ 2 * Real.exp (tm ^ 2 / 2) * Real.exp (tp ^ 2 / 2)) := by
        rw [hident]; linarith [two_mul_sub_lt_integral_exp_neg_mul_exp_sum htm_lt_tp]
      nlinarith [mul_pos (mul_pos (by positivity : 0 < 2 * √(2 * π) ^ 2)
        (Real.exp_pos (tm ^ 2 / 2))) (Real.exp_pos (tp ^ 2 / 2))]
    have hsum_pos : 0 < Np / Dp + Nm / Dm := by
      rcases le_or_gt 0 Np with hNp | hNp; · positivity
      · set P := -Np with hP; have hP_pos := neg_pos.mpr hNp
        have hsq1 : P ^ 2 * a ^ 2 < Nm ^ 2 * a ^ 2 := mul_lt_mul_of_pos_right
          (pow_lt_pow_left₀ (by linarith) hP_pos.le two_ne_zero) (sq_pos_of_pos ha.1)
        have hsq2 : (P * gaussianPDFReal 0 1 tm) ^ 2 < (Nm * gaussianPDFReal 0 1 tp) ^ 2 :=
          pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
        have hPDm_sq : (P * Dm) ^ 2 < (Nm * Dp) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]; linarith
        have hdiv : P / Dp < Nm / Dm := (div_lt_div_iff₀ hDp_pos hDm_pos).mpr
          (by nlinarith [mul_pos hP_pos hDm_pos, mul_pos hB hDp_pos])
        rw [hP] at hdiv; linarith [neg_div Dp Np]
    linarith
  have hg_le : g 0 ≤ g a₀ := hg_mono ⟨le_rfl, ha₀_pos.le⟩ ⟨ha₀_pos.le, le_rfl⟩ ha₀_pos.le
  dsimp only [g] at hg_le
  rw [add_zero, sub_zero, zero_pow two_ne_zero, add_zero,
    Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg p),
    show p + a₀ = y by dsimp only [p, a₀]; ring, show p - a₀ = x by dsimp only [p, a₀]; ring,
    show a₀ ^ 2 = ((x - y) / 2) ^ 2 by dsimp only [a₀]; ring] at hg_le; linarith

/-- **Bobkov's two-point inequality**: for all $x, y \in [0, 1]$,
$I\!\left(\frac{x + y}{2}\right) \le \frac{1}{2}\sqrt{I(x)^2 + \left(\frac{x - y}{2}\right)^2} +
\frac{1}{2}\sqrt{I(y)^2 + \left(\frac{x - y}{2}\right)^2}$. -/
theorem gaussianIsoperimetricProfile_midpoint_le {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : gaussianIsoperimetricProfile ((x + y) / 2) ≤
      (1 / 2) * √(gaussianIsoperimetricProfile x ^ 2 + ((x - y) / 2) ^ 2) +
        (1 / 2) * √(gaussianIsoperimetricProfile y ^ 2 + ((x - y) / 2) ^ 2) := by
  let rhs : ℝ → ℝ → ℝ := fun u v ↦
    (1 / 2) * √(gaussianIsoperimetricProfile u ^ 2 + ((u - v) / 2) ^ 2) +
      (1 / 2) * √(gaussianIsoperimetricProfile v ^ 2 + ((u - v) / 2) ^ 2)
  let seq : ℝ → ℕ → ℝ := fun z n ↦ (1 - ((n : ℝ) + 2)⁻¹) * z + (1 / 2) * ((n : ℝ) + 2)⁻¹
  have htend : ∀ z : ℝ, Tendsto (seq z) atTop (𝓝 z) := fun z ↦ by
    have h0 := tendsto_inv_nat_add 2
    simpa using (((tendsto_const_nhds (x :=
      (1 : ℝ))).sub h0).mul_const z).add (h0.const_mul (1 / 2))
  have hlhs_c : Continuous (fun q : ℝ × ℝ ↦ gaussianIsoperimetricProfile ((q.1 + q.2) / 2)) := by
    fun_prop
  have hrhs_c : Continuous (fun q : ℝ × ℝ ↦ rhs q.1 q.2) := by dsimp only [rhs]; fun_prop
  have hge : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → 1 / 2 ≤ (u + v) / 2 →
      gaussianIsoperimetricProfile ((u + v) / 2) ≤ rhs u v := fun u hu v hv huv hhalf ↦ by
    have hpair := (htend u).prodMk_nhds (htend v)
    refine le_of_tendsto_of_tendsto (hlhs_c.continuousAt.tendsto.comp hpair)
      (hrhs_c.continuousAt.tendsto.comp hpair) (Eventually.of_forall fun n ↦ ?_)
    set ε : ℝ := ((n : ℝ) + 2)⁻¹; have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hε_le : ε ≤ 1 / 2 := by
      dsimp only [ε]; rw [← one_div]
      exact div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
    exact gaussianIsoperimetricProfile_midpoint_le_of_mem_Ioo_ge_half
      ⟨by dsimp only [seq]; nlinarith [hu.1], by dsimp only [seq]; nlinarith [hu.2]⟩
      ⟨by dsimp only [seq]; nlinarith [hv.1], by dsimp only [seq]; nlinarith [hv.2]⟩
      (by dsimp only [seq]; nlinarith) (by dsimp only [seq]; nlinarith)
  have hlt : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v →
      gaussianIsoperimetricProfile ((u + v) / 2) ≤ rhs u v := fun u hu v hv huv ↦ by
    rcases le_or_gt (1 / 2) ((u + v) / 2) with hhalf | hhalf; · exact hge u hu v hv huv hhalf
    · have h := hge (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
        (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (by linarith) (by linarith)
      dsimp only [rhs] at h ⊢
      rw [show ((1 - v) + (1 - u)) / 2 = 1 - (u + v) / 2 by ring,
        gaussianIsoperimetricProfile_one_sub, gaussianIsoperimetricProfile_one_sub,
        gaussianIsoperimetricProfile_one_sub,
        show ((1 - v) - (1 - u)) / 2 = (u - v) / 2 by ring] at h; linarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hlt x hx y hy hxy
  · rw [show (x + x) / 2 = x by ring, sub_self, zero_div, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg x)]; linarith
  · have h := hlt y hy x hx hyx; dsimp only [rhs] at h
    rw [show (y + x) / 2 = (x + y) / 2 by ring,
      show ((y - x) / 2) ^ 2 = ((x - y) / 2) ^ 2 by ring] at h; linarith

/-- **Bobkov's maximality theorem**: if $Q : \mathbb{R} \to \mathbb{R}$ is continuous and
nonnegative on $[0, 1]$, vanishes at $0$ and $1$, and satisfies Bobkov's two-point inequality on
$[0, 1]$, then $Q(x) \le I(x)$ for every $x \in [0, 1]$. -/
theorem le_gaussianIsoperimetricProfile_of_two_point {Q : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Icc (0 : ℝ) 1)) (hQ_nonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Q x)
    (hQ0 : Q 0 = 0) (hQ1 : Q 1 = 0)
    (hQ_two : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Q ((x + y) / 2) ≤
      (1 / 2) * √(Q x ^ 2 + ((x - y) / 2) ^ 2) +
        (1 / 2) * √(Q y ^ 2 + ((x - y) / 2) ^ 2))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Q x ≤ gaussianIsoperimetricProfile x := by
  have hdil : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
      Q x ≤ (1 - 3 * δ)⁻¹ * gaussianIsoperimetricProfile ((1 - 2 * δ) * x + δ) := fun δ hδ ↦ by
    set a := 1 - 2 * δ; set lam := (1 - 3 * δ)⁻¹
    have ha_pos : 0 < a := by dsimp only [a]; linarith [hδ.2]
    have h3δ_pos : 0 < 1 - 3 * δ := by linarith [hδ.2]
    have hlam_pos : 0 < lam := inv_pos.mpr h3δ_pos
    have hlam_a : 1 < lam * a := by
      dsimp only [lam, a]; rw [inv_mul_eq_div, one_lt_div h3δ_pos]; linarith [hδ.1]
    let u : ℝ → ℝ := fun p ↦ a * p + δ
    have hu_mem : ∀ p ∈ Icc (0 : ℝ) 1, u p ∈ Ioo (0 : ℝ) 1 := fun p hp ↦
      ⟨by dsimp only [u, a]; nlinarith [hp.1, hδ.1, hδ.2],
       by dsimp only [u, a]; nlinarith [hp.2, hδ.1, hδ.2]⟩
    let ψ : ℝ → ℝ := fun p ↦ lam * gaussianIsoperimetricProfile (u p)
    have hψ_pos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < ψ p := fun p hp ↦
      mul_pos hlam_pos (gaussianIsoperimetricProfile_pos_iff.mpr (hu_mem p hp))
    have hψ_cont : Continuous ψ := by dsimp only [ψ, u]; fun_prop
    have hquot_cont : ContinuousOn (fun p ↦ Q p / ψ p) (Icc (0 : ℝ) 1) :=
      hQ_cont.div hψ_cont.continuousOn fun p hp ↦ (hψ_pos p hp).ne'
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hquot_cont
    set M := Q p₀ / ψ p₀
    have hM_le_one : M ≤ 1 := by
      by_contra hM_gt; push Not at hM_gt
      set c := M * lam; have hc_pos : 0 < c := mul_pos (zero_lt_one.trans hM_gt) hlam_pos
      have hca_gt : 1 < c * a := by dsimp only [c]; rw [mul_assoc]; nlinarith
      have hc_inv_sq : c⁻¹ ^ 2 < a ^ 2 := pow_lt_pow_left₀
        (by rw [inv_eq_one_div, div_lt_iff₀ hc_pos]; linarith) (by positivity) two_ne_zero
      have hQ_le_cI : ∀ p ∈ Icc (0 : ℝ) 1,
          Q p ≤ c * gaussianIsoperimetricProfile (u p) := fun p hp ↦ by
        have hmul := (div_le_iff₀ (hψ_pos p hp)).mp (hp₀_max hp)
        dsimp only [ψ, c] at hmul ⊢; linarith
      set u₀ := u p₀; have hu₀ := hu_mem p₀ hp₀_mem
      set I₀ := gaussianIsoperimetricProfile u₀
      have hI₀_pos : 0 < I₀ := gaussianIsoperimetricProfile_pos_iff.mpr hu₀
      have hQp₀_eq : Q p₀ = c * I₀ := by
        have h := (div_mul_cancel₀ (Q p₀) (hψ_pos p₀ hp₀_mem).ne').symm
        dsimp only [ψ, c, M, I₀, u₀] at h ⊢; linarith
      have hp₀_ne0 : p₀ ≠ 0 := by rintro rfl; linarith [hQ0, mul_pos hc_pos hI₀_pos]
      have hp₀_ne1 : p₀ ≠ 1 := by rintro rfl; linarith [hQ1, mul_pos hc_pos hI₀_pos]
      set r := min p₀ (1 - p₀)
      have hr_pos := lt_min (lt_of_le_of_ne hp₀_mem.1 hp₀_ne0.symm)
        (sub_pos.mpr (lt_of_le_of_ne hp₀_mem.2 hp₀_ne1))
      set γ := (a ^ 2 + c⁻¹ ^ 2) / (2 * I₀) with hγ
      have hγ_pos : 0 < γ := by rw [hγ]; positivity
      have hL_lt : 1 / (c ^ 2 * γ) < I₀ := (div_lt_iff₀ (by positivity)).mpr <| by
        have := hc_pos.ne'; have := hI₀_pos.ne'
        rw [show I₀ * (c ^ 2 * γ) = ((c * a) ^ 2 + 1) / 2 by rw [hγ]; field_simp]; nlinarith
      have hU_gt : I₀ < a ^ 2 / γ := (lt_div_iff₀ hγ_pos).mpr <| by
        have := hI₀_pos.ne'
        rw [show I₀ * γ = (a ^ 2 + c⁻¹ ^ 2) / 2 by rw [hγ]; field_simp]; linarith
      obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
        (continuous_gaussianIsoperimetricProfile.continuousAt.eventually
          (Ioo_mem_nhds hL_lt hU_gt))
      set ρ := min (ε / 2) (min (u₀ / 2) ((1 - u₀) / 2))
      have hρ_pos := lt_min (half_pos hε_pos)
        (lt_min (half_pos hu₀.1) (half_pos (sub_pos.mpr hu₀.2)))
      set h₁ := min (r / 2) (ρ / a); have hh₁_pos :=
        lt_min (half_pos hr_pos) (div_pos hρ_pos ha_pos)
      have hh₁_le_r : h₁ ≤ r := (min_le_left _ _).trans (by linarith)
      set d := a * h₁; have hd_pos := mul_pos ha_pos hh₁_pos
      have hd_le_ρ : d ≤ ρ := (mul_le_mul_of_nonneg_left (min_le_right _ _) ha_pos.le).trans_eq
        (mul_div_cancel₀ ρ ha_pos.ne')
      have hD_sub : ∀ v ∈ Icc (u₀ - d) (u₀ + d),
          v ∈ Ioo (0 : ℝ) 1 ∧ 1 / (c ^ 2 * γ) < gaussianIsoperimetricProfile v ∧
            gaussianIsoperimetricProfile v < a ^ 2 / γ := fun v hv ↦ by
        have hρ1 : ρ ≤ ε / 2 := min_le_left _ _
        have hρ2 : ρ ≤ u₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hρ3 : ρ ≤ (1 - u₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hdist : dist v u₀ < ε := by
          rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
        exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hε hdist⟩
      let W : ℝ → ℝ := fun v ↦ gaussianIsoperimetricProfile v + (γ / (2 * a ^ 2)) * (v - u₀) ^ 2
      let W₁ : ℝ → ℝ := fun v ↦ -((gaussianReal 0 1).quantile v) + (γ / a ^ 2) * (v - u₀)
      have hW_deriv : ∀ v ∈ Ioo (u₀ - d) (u₀ + d), HasDerivAt W (W₁ v) v := fun v hv ↦
        (((hasDerivAt_gaussianIsoperimetricProfile (hD_sub v ⟨hv.1.le, hv.2.le⟩).1).fun_add
          ((((hasDerivAt_id' v).sub_const u₀).pow 2).const_mul (γ / (2 * a ^ 2))))).congr_deriv <|
          by dsimp only [W₁]; simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
             have := ha_pos.ne'; field_simp
      have hW₁_anti : StrictAntiOn W₁ (Ioo (u₀ - d) (u₀ + d)) := by
        have hq_cont : ContinuousOn (fun v ↦ -((gaussianReal 0 1).quantile v))
            (Ioo (u₀ - d) (u₀ + d)) := fun v hv ↦
          (hasDerivAt_neg_quantile_gaussianReal_zero_one
            (hD_sub v ⟨hv.1.le, hv.2.le⟩).1).continuousAt.continuousWithinAt
        refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hq_cont.add (by fun_prop)) ?_
        rw [isOpen_Ioo.interior_eq]; intro v hv
        obtain ⟨hv_oo, _, hv_ub⟩ := hD_sub v ⟨hv.1.le, hv.2.le⟩
        have hIv_pos := gaussianIsoperimetricProfile_pos_iff.mpr hv_oo
        have hdW₁ : HasDerivAt W₁ (-(gaussianIsoperimetricProfile v)⁻¹ + γ / a ^ 2) v :=
          ((hasDerivAt_neg_quantile_gaussianReal_zero_one hv_oo).fun_add
            (((hasDerivAt_id' v).sub_const u₀).const_mul (γ / a ^ 2))).congr_deriv (by ring)
        rw [hdW₁.deriv]
        have hlt_inv : γ / a ^ 2 < (gaussianIsoperimetricProfile v)⁻¹ := by
          rw [inv_eq_one_div, div_lt_div_iff₀ (sq_pos_of_pos ha_pos) hIv_pos]
          linarith [(lt_div_iff₀ hγ_pos).mp hv_ub]
        linarith
      have hW_conc : StrictConcaveOn ℝ (Icc (u₀ - d) (u₀ + d)) W := by
        refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
          (by dsimp only [W]; fun_prop) ?_
        rw [interior_Icc]; intro v₁ hv₁ v₂ hv₂ hv₁₂
        rw [(hW_deriv v₁ hv₁).deriv, (hW_deriv v₂ hv₂).deriv]; exact hW₁_anti hv₁ hv₂ hv₁₂
      have hmid := hW_conc.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by ring)
      simp only [smul_eq_mul, show 1 / 2 * (u₀ - d) + (1 / 2) * (u₀ + d) = u₀ by ring] at hmid
      set Ip := gaussianIsoperimetricProfile (u₀ + d); set Im :=
        gaussianIsoperimetricProfile (u₀ - d)
      have hconc_lt : Ip + Im + γ * h₁ ^ 2 < 2 * I₀ := by
        dsimp only [W, I₀] at hmid
        have hsq_eq : (γ / (2 * a ^ 2)) * d ^ 2 = (γ / 2) * h₁ ^ 2 := by
          dsimp only [d]; have := ha_pos.ne'; field_simp
        rw [show (u₀ - d - u₀) ^ 2 = d ^ 2 by ring, show (u₀ + d - u₀) ^ 2 = d ^ 2 by ring,
          show (u₀ - u₀) ^ 2 = 0 by ring, mul_zero, add_zero, hsq_eq] at hmid
        change (1 / 2) * (Im + (γ / 2) * h₁ ^ 2) + (1 / 2) * (Ip + (γ / 2) * h₁ ^ 2) < I₀ at hmid
        linarith only [hmid]
      have hsqrt_I : ∀ v ∈ Icc (u₀ - d) (u₀ + d),
          √((c * gaussianIsoperimetricProfile v) ^ 2 + h₁ ^ 2) ≤
            c * gaussianIsoperimetricProfile v + c * γ * h₁ ^ 2 / 2 := fun v hv ↦ by
        obtain ⟨hv_oo, hv_lb, _⟩ := hD_sub v hv; set Iv := gaussianIsoperimetricProfile v
        have hIv_pos := gaussianIsoperimetricProfile_pos_iff.mpr hv_oo
        have hgt1 : 1 < Iv * (c ^ 2 * γ) := (div_lt_iff₀ (by positivity)).mp hv_lb
        have hsq : (c * Iv) ^ 2 + h₁ ^ 2 ≤ (c * Iv + c * γ * h₁ ^ 2 / 2) ^ 2 := by
          have hm : h₁ ^ 2 ≤ c ^ 2 * γ * Iv * h₁ ^ 2 := by nlinarith [sq_nonneg h₁]
          nlinarith [sq_nonneg (c * γ * h₁ ^ 2 / 2)]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hp_cc : p₀ + h₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp₀_mem.1, hh₁_pos],
        by linarith [hh₁_le_r, min_le_right p₀ (1 - p₀)]⟩
      have hm_cc : p₀ - h₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hh₁_le_r, min_le_left p₀ (1 - p₀)],
        by linarith [hp₀_mem.2, hh₁_pos]⟩
      have htwo := hQ_two (p₀ + h₁) hp_cc (p₀ - h₁) hm_cc
      rw [show ((p₀ + h₁) + (p₀ - h₁)) / 2 = p₀ by ring,
        show ((p₀ + h₁) - (p₀ - h₁)) / 2 = h₁ by ring, hQp₀_eq] at htwo
      have hs_bd : ∀ q ∈ Icc (0 : ℝ) 1, u q ∈ Icc (u₀ - d) (u₀ + d) → √(Q q ^ 2 + h₁ ^ 2) ≤
          c * gaussianIsoperimetricProfile (u q) + c * γ * h₁ ^ 2 / 2 := fun q hq huq ↦
        (Real.sqrt_le_sqrt (by
          nlinarith only [hQ_le_cI q hq, hQ_nonneg q hq])).trans (hsqrt_I (u q) huq)
      have hu_p : u (p₀ + h₁) = u₀ + d := by dsimp only [u, u₀, d]; ring
      have hu_m : u (p₀ - h₁) = u₀ - d := by dsimp only [u, u₀, d]; ring
      have hs1 := hs_bd (p₀ + h₁) hp_cc (hu_p ▸ ⟨by linarith only [hd_pos], le_rfl⟩)
      have hs2 := hs_bd (p₀ - h₁) hm_cc (hu_m ▸ ⟨le_rfl, by linarith only [hd_pos]⟩)
      rw [hu_p] at hs1; rw [hu_m] at hs2
      have htwo_le : c * I₀ ≤ (c / 2) * (Ip + Im + γ * h₁ ^ 2) := by
        dsimp only [Ip, Im] at *; linarith only [htwo, hs1, hs2]
      linarith only [htwo_le, mul_lt_mul_of_pos_left hconc_lt (half_pos hc_pos)]
    simpa only [one_mul, ψ, u, lam, a] using
      (div_le_iff₀ (hψ_pos x hx)).mp ((hp₀_max hx).trans hM_le_one)
  let δseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 5)⁻¹
  have hδ_mem : ∀ n : ℕ, δseq n ∈ Ioo (0 : ℝ) (1 / 4) := fun n ↦ by
    dsimp only [δseq]; rw [← one_div]
    exact ⟨by positivity, (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩
  have hδ_tend : Tendsto δseq atTop (𝓝 0) := tendsto_inv_nat_add 5
  have hrhs_tend : Tendsto (fun n ↦
      (1 - 3 * δseq n)⁻¹ * gaussianIsoperimetricProfile ((1 - 2 * δseq n) * x + δseq n))
      atTop (𝓝 ((1 - 3 * 0)⁻¹ * gaussianIsoperimetricProfile ((1 - 2 * 0) * x + 0))) :=
    ((tendsto_const_nhds.sub (hδ_tend.const_mul 3)).inv₀ (by norm_num)).mul
      (continuous_gaussianIsoperimetricProfile.continuousAt.tendsto.comp
        (((tendsto_const_nhds.sub (hδ_tend.const_mul 2)).mul_const x).add hδ_tend))
  simp only [mul_zero, sub_zero, inv_one, one_mul, add_zero] at hrhs_tend
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ hdil (δseq n) (hδ_mem n))

/-- Strict midpoint witness at $(x, y) = (0, 1)$: Bobkov's two-point inequality is strict since
$I(1 / 2) = (2\pi)^{-1/2} < 1 / 2$. -/
theorem gaussianIsoperimetricProfile_midpoint_lt_zero_one :
    gaussianIsoperimetricProfile (((0 : ℝ) + 1) / 2) <
      (1 / 2) * √(gaussianIsoperimetricProfile 0 ^ 2 + (((0 : ℝ) - 1) / 2) ^ 2) +
        (1 / 2) * √(gaussianIsoperimetricProfile 1 ^ 2 + (((0 : ℝ) - 1) / 2) ^ 2) := by
  rw [zero_add, one_div, gaussianIsoperimetricProfile_half, gaussianIsoperimetricProfile_zero,
    gaussianIsoperimetricProfile_one, zero_pow two_ne_zero, zero_add,
    show (((0 : ℝ) - 1) / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num),
    show (2⁻¹ : ℝ) * (1 / 2) + 2⁻¹ * (1 / 2) = 1 / 2 by ring, one_div]
  exact inv_strictAnti₀ two_pos ((Real.lt_sqrt zero_le_two).mpr (by linarith [Real.pi_gt_three]))

/-- Boundary-condition necessity witness for `le_gaussianIsoperimetricProfile_of_two_point`: the
constant function $Q = 1$ is continuous and nonnegative on $[0, 1]$ and satisfies Bobkov's
two-point inequality everywhere on $[0, 1]$, yet $Q(1 / 2) = 1 > I(1 / 2)$. -/
theorem exists_not_le_gaussianIsoperimetricProfile_without_boundary :
    ∃ Q : ℝ → ℝ, ContinuousOn Q (Icc (0 : ℝ) 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Q x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, Q ((x + y) / 2) ≤
        (1 / 2) * √(Q x ^ 2 + ((x - y) / 2) ^ 2) +
          (1 / 2) * √(Q y ^ 2 + ((x - y) / 2) ^ 2)) ∧
      ¬ Q (1 / 2) ≤ gaussianIsoperimetricProfile (1 / 2) := by
  refine ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ zero_le_one, fun x _ y _ ↦ ?_, ?_⟩
  · linarith [Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ((x - y) / 2)] :
      1 ^ 2 ≤ 1 ^ 2 + ((x - y) / 2) ^ 2)]
  · rw [one_div, gaussianIsoperimetricProfile_half]
    linarith [inv_strictAnti₀ two_pos ((Real.lt_sqrt zero_le_two).mpr
      (by linarith [Real.pi_gt_three] : (2 : ℝ) ^ 2 < 2 * π))]

end BobkovTwoPoint

/-! ### Section 4: One-Dimensional Bakry–Ledoux Functional Inequality -/

section OneDimBakryLedoux

private def blRot (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h (Real.cos θ * x + Real.sin θ * y) ∂gaussianReal 0 1

private def blEnergyIntegrand (u p : ℝ) : ℝ :=
  √(gaussianIsoperimetricProfile u ^ 2 + p ^ 2)

private def blSteinFlux (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  let u := blRot θ h x
  let p := Real.cos θ * blRot θ (deriv h) x
  let r := Real.cos θ ^ 2 * blRot θ (deriv (deriv h)) x
  (gaussianIsoperimetricProfile u * (-((gaussianReal 0 1).quantile u)) * p + p * r) /
    blEnergyIntegrand u p

private def blSteinFluxDeriv (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  let u := blRot θ h x
  let p := Real.cos θ * blRot θ (deriv h) x
  let r := Real.cos θ ^ 2 * blRot θ (deriv (deriv h)) x
  let s3 := Real.cos θ ^ 3 * blRot θ (deriv (deriv (deriv h))) x
  let qf := -((gaussianReal 0 1).quantile u)
  let If := gaussianIsoperimetricProfile u
  let Kf := blEnergyIntegrand u p
  (((qf ^ 2 - 1) * p ^ 2 + If * qf * r + r ^ 2 + p * s3) * Kf ^ 2 - (If * qf * p + p * r) ^ 2) /
    Kf ^ 3

private def blEnergyThetaDeriv (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  let u := blRot θ h x
  let d1 := blRot θ (deriv h) x
  let d2 := blRot θ (deriv (deriv h)) x
  let d3 := blRot θ (deriv (deriv (deriv h))) x
  (gaussianIsoperimetricProfile u * (-((gaussianReal 0 1).quantile u)) *
      (-Real.sin θ * x * d1 + Real.sin θ * Real.cos θ * d2) +
    (Real.cos θ * d1) * (-Real.sin θ * d1 +
      Real.cos θ * (-Real.sin θ * x * d2 + Real.sin θ * Real.cos θ * d3))) /
    blEnergyIntegrand u (Real.cos θ * d1)

private lemma contDiff3_derivs {h : ℝ → ℝ} (hh : ContDiff ℝ 3 h) :
    ContDiff ℝ 2 h ∧ ContDiff ℝ 1 h ∧ ContDiff ℝ 2 (deriv h) ∧ ContDiff ℝ 1 (deriv h) ∧
      ContDiff ℝ 1 (deriv (deriv h)) ∧ Continuous (deriv (deriv (deriv h))) :=
  have hdh2 : ContDiff ℝ 2 (deriv h) := by simpa using hh.deriv' (n := 2)
  have hddh1 : ContDiff ℝ 1 (deriv (deriv h)) := by simpa using hdh2.deriv' (n := 1)
  ⟨hh.of_le (by norm_num), hh.of_le (by norm_num), hdh2, hdh2.of_le one_le_two,
    hddh1, hddh1.continuous_deriv le_rfl⟩

private lemma abs_le_one_of_Icc_bounds {h : ℝ → ℝ} {η : ℝ} (hη0 : 0 < η)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η) (z : ℝ) : |h z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hbounds z).1], by linarith [(hbounds z).2]⟩

private lemma integrable_blRot_arg {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ h (Real.cos θ * x + Real.sin θ * y)) (gaussianReal 0 1) :=
  Integrable.of_bound (hh.comp (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma continuous_blRot {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ : ℝ) : Continuous (blRot θ h) :=
  MeasureTheory.continuous_of_dominated
    (fun x ↦ (hh.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM _)
    (integrable_const M) (.of_forall fun y ↦ hh.comp (by fun_prop))

private lemma abs_blRot_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    |blRot θ h x| ≤ M := by
  simpa [blRot, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun y ↦ h (Real.cos θ * x + Real.sin θ * y))
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma blRot_mem_Icc {h : ℝ → ℝ} {η : ℝ} (hh : Continuous h)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η) (θ x : ℝ) : blRot θ h x ∈ Icc η (1 - η) := by
  have hM : ∀ z, |h z| ≤ max |η| |1 - η| := fun z ↦ abs_le.mpr
    ⟨by linarith [(hbounds z).1, neg_abs_le η, le_max_left |η| |1 - η|],
     by linarith [(hbounds z).2, le_abs_self (1 - η), le_max_right |η| |1 - η|]⟩
  have hi := integrable_blRot_arg hh hM θ x
  exact ⟨(by simp : η = ∫ _y, η ∂gaussianReal 0 1).trans_le
      (integral_mono (integrable_const η) hi fun _ ↦ (hbounds _).1),
    (integral_mono hi (integrable_const (1 - η)) fun _ ↦ (hbounds _).2).trans_eq (by simp)⟩

private lemma blRot_mem_Ioo {h : ℝ → ℝ} {η : ℝ} (hh : Continuous h) (hη0 : 0 < η)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η) (θ x : ℝ) : blRot θ h x ∈ Ioo (0 : ℝ) 1 :=
  let hu := blRot_mem_Icc hh hbounds θ x
  ⟨hη0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩

private lemma abs_cos_pow_blRot_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) (k : ℕ) :
    |Real.cos θ ^ k * blRot θ h x| ≤ M := by
  rw [abs_mul, abs_pow]
  exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
    (abs_blRot_le hM θ x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)

private lemma hasDerivAt_blRot_x {h : ℝ → ℝ} {M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ x : ℝ) :
    HasDerivAt (blRot θ h) (Real.cos θ * blRot θ (deriv h) x) x := by
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun w y ↦ h (Real.cos θ * w + Real.sin θ * y))
    (F' := fun w y ↦ deriv h (Real.cos θ * w + Real.sin θ * y) * Real.cos θ)
    (x₀ := x) (bound := fun _ ↦ M₁) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_blRot_arg hh.continuous hM θ x)
    ((((hh.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const).aestronglyMeasurable)
    (.of_forall fun y w _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hM₁ _) (Real.abs_cos_le_one θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hM₁ 0))).trans_eq (mul_one M₁))
    (integrable_const M₁)
    (.of_forall fun y w _ ↦ (hh.differentiable one_ne_zero _).hasDerivAt.comp w
      ((((hasDerivAt_id' w).const_mul (Real.cos θ)).add_const
        (Real.sin θ * y)).congr_deriv (mul_one _)))).2
  refine hdiff.congr_deriv ?_
  simp_rw [mul_comm (deriv h _) (Real.cos θ)]; rw [integral_const_mul, blRot]

private lemma hasDerivAt_blRot_theta {h : ℝ → ℝ} {M M₁ M₂ : ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (θ x : ℝ) :
    HasDerivAt (fun t ↦ blRot t h x)
      (-Real.sin θ * x * blRot θ (deriv h) x +
        Real.sin θ * Real.cos θ * blRot θ (deriv (deriv h)) x) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y ↦ h (Real.cos t * x + Real.sin t * y))
    (F' := fun t y ↦ deriv h (Real.cos t * x + Real.sin t * y) *
      (-Real.sin t * x + Real.cos t * y))
    (x₀ := θ) (bound := fun y ↦ M₁ * (|x| + |y|)) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_blRot_arg hh.continuous hM θ x)
    ((((hh1.continuous_deriv le_rfl).comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun y t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |-Real.sin t * x + Real.cos t * y| ≤ |x| + |y| := by
        have h1 := (abs_add_le (-Real.sin t * x) (Real.cos t * y)).trans_eq (by
          rw [abs_mul, abs_neg, abs_mul])
        linarith [mul_le_of_le_one_left (abs_nonneg x) (Real.abs_sin_le_one t),
          mul_le_of_le_one_left (abs_nonneg y) (Real.abs_cos_le_one t)]
      exact mul_le_mul (hM₁ _) hw (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0)))
    (((integrable_const |x|).add (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul
      M₁)
    (.of_forall fun y t _ ↦ (hh1.differentiable one_ne_zero _).hasDerivAt.comp t
      (((Real.hasDerivAt_cos t).mul_const x).add ((Real.hasDerivAt_sin t).mul_const y)))).2
  refine hdiff.congr_deriv ?_
  have hint1 : Integrable (fun y ↦ (-Real.sin θ * x) * deriv h (Real.cos θ * x + Real.sin θ * y))
      (gaussianReal 0 1) := (integrable_blRot_arg (hh1.continuous_deriv le_rfl) hM₁ θ x).const_mul _
  have hint2 : Integrable (fun y ↦ Real.cos θ * (y * deriv h (Real.cos θ * x + Real.sin θ * y)))
      (gaussianReal 0 1) :=
    (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul (Real.cos θ)
  have hsplit : (fun y ↦ deriv h (Real.cos θ * x + Real.sin θ * y) *
      (-Real.sin θ * x + Real.cos θ * y)) =
      fun y ↦ (-Real.sin θ * x) * deriv h (Real.cos θ * x + Real.sin θ * y) +
        Real.cos θ * (y * deriv h (Real.cos θ * x + Real.sin θ * y)) := funext fun _ ↦ by ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_mul_comp_affine_gaussianReal hhd1 hM₁ hM₂]
  simp only [blRot]; ring

private lemma blEnergyIntegrand_ge {η u : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (hu : u ∈ Icc η (1 - η)) (p : ℝ) : gaussianIsoperimetricProfile η ≤ blEnergyIntegrand u p := by
  have hmin : gaussianIsoperimetricProfile η ≤ gaussianIsoperimetricProfile u := by
    have hm := min_le_gaussianIsoperimetricProfile_of_mem_Icc h0.le (by linarith) hu
    rwa [gaussianIsoperimetricProfile_one_sub η, min_self] at hm
  calc gaussianIsoperimetricProfile η = √(gaussianIsoperimetricProfile η ^ 2) :=
        (Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg η)).symm
    _ ≤ √(gaussianIsoperimetricProfile u ^ 2 + p ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [gaussianIsoperimetricProfile_nonneg η, sq_nonneg p])

private lemma blEnergyIntegrand_pos {η u : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (hu : u ∈ Icc η (1 - η)) (p : ℝ) : 0 < blEnergyIntegrand u p :=
  (gaussianIsoperimetricProfile_pos_iff.mpr ⟨h0, by linarith⟩).trans_le
    (blEnergyIntegrand_ge h0 h1 hu p)

private lemma blEnergyIntegrand_le {u p M : ℝ} (hM : |p| ≤ M) :
    blEnergyIntegrand u p ≤ (√(2 * π))⁻¹ + M := by
  have hI2 : gaussianIsoperimetricProfile u ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
    sq_le_sq_of_abs_le (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _)]
                           exact gaussianIsoperimetricProfile_le_inv_sqrt_two_pi _)
  have hpi_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
  have hM_nn : 0 ≤ M := (abs_nonneg p).trans hM
  exact (Real.sqrt_le_sqrt (by nlinarith [hpi_nn, hM_nn, sq_le_sq_of_abs_le hM])).trans_eq
    (Real.sqrt_sq (by positivity))

private lemma hasDerivAt_blEnergy_chain {f g : ℝ → ℝ} {t u u' p p' : ℝ}
    (hu01 : u ∈ Ioo (0 : ℝ) 1) (hf : HasDerivAt f u' t) (hg : HasDerivAt g p' t)
    (hfu : f t = u) (hgp : g t = p) :
    HasDerivAt (fun s ↦ blEnergyIntegrand (f s) (g s))
      ((gaussianIsoperimetricProfile u * (-((gaussianReal 0 1).quantile u)) * u' + p * p') /
        blEnergyIntegrand u p) t := by
  subst hfu; subst hgp
  have hsum_pos : 0 < gaussianIsoperimetricProfile (f t) ^ 2 + g t ^ 2 := by
    have := gaussianIsoperimetricProfile_pos_iff.mpr hu01; positivity
  have hId := (hasDerivAt_gaussianIsoperimetricProfile hu01).comp t hf
  have hsq : HasDerivAt (fun s ↦ gaussianIsoperimetricProfile (f s) ^ 2 + g s ^ 2)
      (2 * gaussianIsoperimetricProfile (f t) * (-((gaussianReal 0 1).quantile (f t)) * u') +
        2 * g t * p') t := by simpa [pow_one] using (hId.fun_pow 2).fun_add (hg.fun_pow 2)
  refine ((Real.hasDerivAt_sqrt hsum_pos.ne').comp t hsq).congr_deriv ?_
  dsimp [blEnergyIntegrand]; field_simp [(Real.sqrt_pos.mpr hsum_pos).ne']

private lemma abs_neg_quantile_le_max_of_mem_Icc {η u : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2)
    (hu : u ∈ Icc η (1 - η)) :
    |-(gaussianReal 0 1).quantile u| ≤
      max |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)| := by
  rw [abs_neg]
  have hη : η ∈ Ioo (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have h1η : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have huo : u ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩
  have hlo := strictMonoOn_quantile_gaussianReal_zero_one.monotoneOn hη huo hu.1
  have hhi := strictMonoOn_quantile_gaussianReal_zero_one.monotoneOn huo h1η hu.2
  have hml := le_max_left |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
  have hmr := le_max_right |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
  exact abs_le.mpr ⟨by linarith [neg_abs_le ((gaussianReal 0 1).quantile η)],
    by linarith [le_abs_self ((gaussianReal 0 1).quantile (1 - η))]⟩

private lemma blRot_cont {h : ℝ → ℝ} {η M₁ M₂ M₃ : ℝ} (hh : ContDiff ℝ 3 h) (hη0 : 0 < η)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (hM₃ : ∀ z, |deriv (deriv (deriv h)) z| ≤ M₃)
    (θ : ℝ) :
    Continuous (fun x ↦ blEnergyIntegrand (blRot θ h x) (Real.cos θ * blRot θ (deriv h) x)) ∧
      Continuous (fun x ↦ gaussianIsoperimetricProfile (blRot θ h x)) ∧
      Continuous (blRot θ (deriv h)) ∧
      Continuous (blRot θ (deriv (deriv h))) ∧
      Continuous (blRot θ (deriv (deriv (deriv h)))) ∧
      Continuous (fun x ↦ -((gaussianReal 0 1).quantile (blRot θ h x))) := by
  obtain ⟨_, hh1, _, hdh1, _, hc3⟩ := contDiff3_derivs hh
  have hu_c := continuous_blRot hh.continuous (abs_le_one_of_Icc_bounds hη0 hbounds) θ
  have hd1_c := continuous_blRot (hh1.continuous_deriv le_rfl) hM₁ θ
  have hI_c := continuous_gaussianIsoperimetricProfile.comp hu_c
  have hq_c : Continuous (fun x ↦ -((gaussianReal 0 1).quantile (blRot θ h x))) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((hasDerivAt_quantile_gaussianReal_zero_one
        (blRot_mem_Ioo hh.continuous hη0 hbounds θ x)).continuousAt.comp hu_c.continuousAt).neg
  exact ⟨Real.continuous_sqrt.comp ((hI_c.pow 2).add ((continuous_const.mul hd1_c).pow 2)),
    hI_c, hd1_c, continuous_blRot (hdh1.continuous_deriv le_rfl) hM₂ θ,
    continuous_blRot hc3 hM₃ θ, hq_c⟩

private lemma abs_I_mul_q_mul_add_mul_le {u q a b c Q A B C : ℝ}
    (hq : |q| ≤ Q) (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    |gaussianIsoperimetricProfile u * q * b + a * c| ≤ (√(2 * π))⁻¹ * Q * B + A * C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (gaussianIsoperimetricProfile u * q), abs_mul (gaussianIsoperimetricProfile u),
    abs_mul a, abs_of_nonneg (gaussianIsoperimetricProfile_nonneg u)]
  exact add_le_add (mul_le_mul (mul_le_mul (gaussianIsoperimetricProfile_le_inv_sqrt_two_pi u) hq
    (abs_nonneg _) (by positivity)) hb (abs_nonneg _)
    (mul_nonneg (by positivity) ((abs_nonneg _).trans hq)))
    (mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha))

private lemma abs_neg_sin_mul_add_sin_cos_le {g₁ g₂ : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : ∀ z, |g₁ z| ≤ C₁) (hC₂ : ∀ z, |g₂ z| ≤ C₂) (θ x : ℝ) :
    |-Real.sin θ * x * blRot θ g₁ x + Real.sin θ * Real.cos θ * blRot θ g₂ x| ≤
      C₁ * |x| + C₂ := by
  have ha := (abs_add_le (-Real.sin θ * x * blRot θ g₁ x)
    (Real.sin θ * Real.cos θ * blRot θ g₂ x)).trans_eq (by
    rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul])
  have hb1 : |Real.sin θ| * |x| * |blRot θ g₁ x| ≤ 1 * |x| * C₁ := by
    gcongr; exacts [Real.abs_sin_le_one θ, abs_blRot_le hC₁ θ x]
  have hb2 : |Real.sin θ| * |Real.cos θ| * |blRot θ g₂ x| ≤ 1 * 1 * C₂ := by
    gcongr; exacts [Real.abs_sin_le_one θ, Real.abs_cos_le_one θ, abs_blRot_le hC₂ θ x]
  linarith

private lemma blSteinFlux_ibp {h : ℝ → ℝ} {η M₁ M₂ M₃ : ℝ}
    (hh : ContDiff ℝ 3 h) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂)
    (hM₃ : ∀ z, |deriv (deriv (deriv h)) z| ≤ M₃) (θ : ℝ) :
    Integrable (fun x ↦ x * blSteinFlux θ h x) (gaussianReal 0 1) ∧
      Integrable (blSteinFluxDeriv θ h) (gaussianReal 0 1) ∧
      (∫ x, x * blSteinFlux θ h x ∂gaussianReal 0 1) =
        ∫ x, blSteinFluxDeriv θ h x ∂gaussianReal 0 1 := by
  obtain ⟨_, hh1, _, hdh1, hddh1, _⟩ := contDiff3_derivs hh
  have hM0 := abs_le_one_of_Icc_bounds hη0 hbounds
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hM3_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  set m₀ := gaussianIsoperimetricProfile η
  have hm₀_pos : 0 < m₀ := gaussianIsoperimetricProfile_pos_iff.mpr ⟨hη0, by linarith⟩
  set Q := max |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
  have hQ_nn : 0 ≤ Q := le_max_of_le_left (abs_nonneg _)
  let u := blRot θ h; let p := fun x ↦ Real.cos θ * blRot θ (deriv h) x
  let r := fun x ↦ Real.cos θ ^ 2 * blRot θ (deriv (deriv h)) x
  let s3 := fun x ↦ Real.cos θ ^ 3 * blRot θ (deriv (deriv (deriv h))) x
  let qf := fun x ↦ -((gaussianReal 0 1).quantile (u x))
  let If := fun x ↦ gaussianIsoperimetricProfile (u x)
  let Kf := fun x ↦ blEnergyIntegrand (u x) (p x)
  have hu_mem : ∀ x, u x ∈ Icc η (1 - η) := fun x ↦ blRot_mem_Icc hh.continuous hbounds θ x
  have hu_oo : ∀ x, u x ∈ Ioo (0 : ℝ) 1 := fun x ↦ blRot_mem_Ioo hh.continuous hη0 hbounds θ x
  have hq_bdd : ∀ x, |qf x| ≤ Q := fun x ↦ abs_neg_quantile_le_max_of_mem_Icc hη0 hη1 (hu_mem x)
  have hp_bdd : ∀ x, |p x| ≤ M₁ := fun x ↦ by simpa [p] using abs_cos_pow_blRot_le hM₁ θ x 1
  have hr_bdd : ∀ x, |r x| ≤ M₂ := fun x ↦ abs_cos_pow_blRot_le hM₂ θ x 2
  have hs3_bdd : ∀ x, |s3 x| ≤ M₃ := fun x ↦ abs_cos_pow_blRot_le hM₃ θ x 3
  have hG_deriv : ∀ x, HasDerivAt (blSteinFlux θ h) (blSteinFluxDeriv θ h x) x := fun x ↦ by
    have hI_pos := gaussianIsoperimetricProfile_pos_iff.mpr (hu_oo x)
    have hK_pos := blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)
    have hu_x := hasDerivAt_blRot_x hh1 hM0 hM₁ θ x
    have hp_x : HasDerivAt p (r x) x :=
      ((hasDerivAt_blRot_x hdh1 hM₁ hM₂ θ x).const_mul (Real.cos θ)).congr_deriv
        (by dsimp [r]; ring)
    have hr_x : HasDerivAt r (s3 x) x :=
      ((hasDerivAt_blRot_x hddh1 hM₂ hM₃ θ x).const_mul (Real.cos θ ^ 2)).congr_deriv
        (by dsimp [s3]; ring)
    have hI_d := (hasDerivAt_gaussianIsoperimetricProfile (hu_oo x)).comp x hu_x
    have hq_d := (hasDerivAt_neg_quantile_gaussianReal_zero_one (hu_oo x)).comp x hu_x
    have hK_d := hasDerivAt_blEnergy_chain (hu_oo x) hu_x hp_x rfl rfl
    refine ((((hI_d.fun_mul hq_d).fun_mul hp_x).fun_add
      (hp_x.fun_mul hr_x)).fun_div hK_d hK_pos.ne').congr_deriv ?_
    dsimp only [Function.comp_def, blSteinFluxDeriv, Kf, If, qf, u, p, r, s3] at hI_pos hK_pos ⊢
    field_simp [hI_pos.ne', hK_pos.ne']; ring
  have hnum_le : ∀ x, |If x * qf x * p x + p x * r x| ≤ (√(2 * π))⁻¹ * Q * M₁ + M₁ * M₂ :=
    fun x ↦ abs_I_mul_q_mul_add_mul_le (hq_bdd x) (hp_bdd x) (hp_bdd x) (hr_bdd x)
  have hint_xG : Integrable (fun x ↦ x * blSteinFlux θ h x) (gaussianReal 0 1) := by
    let Cg := ((√(2 * π))⁻¹ * Q * M₁ + M₁ * M₂) / m₀
    have hc := continuous_id.mul (Differentiable.continuous fun x ↦ (hG_deriv x).differentiableAt)
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul Cg).mono'
      hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm Cg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg x)
    dsimp [blSteinFlux, Cg]; rw [abs_div, abs_of_pos (blEnergyIntegrand_pos hη0 hη1 (hu_mem x) _)]
    exact div_le_div₀ (by positivity) (hnum_le x) hm₀_pos
      (blEnergyIntegrand_ge hη0 hη1 (hu_mem x) _)
  have hderiv_eq : deriv (blSteinFlux θ h) = blSteinFluxDeriv θ h :=
    funext fun x ↦ (hG_deriv x).deriv
  have hint_G' : Integrable (deriv (blSteinFlux θ h)) (gaussianReal 0 1) := by
    rw [hderiv_eq]
    obtain ⟨hK_c, hI_c, hd1_c, hd2_c, hd3_c, hq_c⟩ := blRot_cont hh hη0 hbounds hM₁ hM₂ hM₃ θ
    have hG'_c : Continuous (blSteinFluxDeriv θ h) := by
      unfold blSteinFluxDeriv
      exact Continuous.div (by fun_prop) (hK_c.pow 3)
        fun x ↦ pow_ne_zero 3 (blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)).ne'
    set Km := (√(2 * π))⁻¹ + M₁; set Nm := (√(2 * π))⁻¹ * Q * M₁ + M₁ * M₂
    set Am := (Q ^ 2 + 1) * M₁ ^ 2 + (√(2 * π))⁻¹ * Q * M₂ + M₂ ^ 2 + M₁ * M₃
    refine Integrable.of_bound hG'_c.aestronglyMeasurable ((Am * Km ^ 2 + Nm ^ 2) / m₀ ^ 3)
      (.of_forall fun x ↦ ?_)
    have hK_lo := blEnergyIntegrand_ge hη0 hη1 (hu_mem x) (p x)
    have hK_pos := hm₀_pos.trans_le hK_lo
    rw [Real.norm_eq_abs]; dsimp [blSteinFluxDeriv]; rw [abs_div, abs_of_pos (pow_pos hK_pos 3)]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hm₀_pos 3) (pow_le_pow_left₀ hm₀_pos.le hK_lo 3)
    have hqf2 : |qf x ^ 2 - 1| ≤ Q ^ 2 + 1 := (abs_sub _ _).trans <| by
      rw [abs_of_nonneg (sq_nonneg (qf x)), abs_one]
      exact add_le_add (sq_le_sq_of_abs_le (hq_bdd x)) le_rfl
    have h1 : |(qf x ^ 2 - 1) * p x ^ 2| ≤ (Q ^ 2 + 1) * M₁ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (p x))]
      exact mul_le_mul hqf2 (sq_le_sq_of_abs_le (hp_bdd x)) (sq_nonneg _) (by positivity)
    have h23 := abs_I_mul_q_mul_add_mul_le (u := u x) (hq_bdd x) (hp_bdd x) (hr_bdd x) (hs3_bdd x)
    have ha : |(qf x ^ 2 - 1) * p x ^ 2 + If x * qf x * r x + r x ^ 2 + p x * s3 x| ≤ Am := by
      have habs := (abs_add_le ((qf x ^ 2 - 1) * p x ^ 2 + (If x * qf x * r x + p x * s3 x))
        (r x ^ 2)).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [show (qf x ^ 2 - 1) * p x ^ 2 + (If x * qf x * r x + p x * s3 x) + r x ^ 2 =
        (qf x ^ 2 - 1) * p x ^ 2 + If x * qf x * r x + r x ^ 2 + p x * s3 x by ring,
        abs_of_nonneg (sq_nonneg (r x))] at habs
      dsimp [Am]; linarith [sq_le_sq_of_abs_le (hr_bdd x)]
    have haK : |((qf x ^ 2 - 1) * p x ^ 2 + If x * qf x * r x + r x ^ 2 + p x * s3 x) *
        Kf x ^ 2| ≤ Am * Km ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Kf x))]
      exact mul_le_mul ha (pow_le_pow_left₀ hK_pos.le (blEnergyIntegrand_le (hp_bdd x)) 2)
        (sq_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (add_le_add haK
      ((abs_of_nonneg (sq_nonneg _)).trans_le (sq_le_sq_of_abs_le (hnum_le x))))
  refine ⟨hint_xG, by rwa [← hderiv_eq], ?_⟩
  simpa [hderiv_eq] using TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (blSteinFlux θ h) (fun x ↦ (hG_deriv x).differentiableAt) hint_xG hint_G'

private lemma integral_blRot_theta_deriv_nonpos {h : ℝ → ℝ} {η M₁ M₂ M₃ : ℝ}
    (hh : ContDiff ℝ 3 h) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂)
    (hM₃ : ∀ z, |deriv (deriv (deriv h)) z| ≤ M₃)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    ∫ x, blEnergyThetaDeriv θ h x ∂gaussianReal 0 1 ≤ 0 := by
  obtain ⟨hint_xG, hint_G', hibp⟩ := blSteinFlux_ibp hh hη0 hη1 hbounds hM₁ hM₂ hM₃ θ
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hM3_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  set m₀ := gaussianIsoperimetricProfile η
  have hm₀_pos : 0 < m₀ := gaussianIsoperimetricProfile_pos_iff.mpr ⟨hη0, by linarith⟩
  set Q := max |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
  have hQ_nn : 0 ≤ Q := le_max_of_le_left (abs_nonneg _)
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have htan : 0 ≤ Real.tan θ := Real.tan_eq_sin_div_cos θ ▸ div_nonneg
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])).le hcos.le
  let u := blRot θ h; let p := fun x ↦ Real.cos θ * blRot θ (deriv h) x
  let r := fun x ↦ Real.cos θ ^ 2 * blRot θ (deriv (deriv h)) x
  let s3 := fun x ↦ Real.cos θ ^ 3 * blRot θ (deriv (deriv (deriv h))) x
  let qf := fun x ↦ -((gaussianReal 0 1).quantile (u x))
  let If := fun x ↦ gaussianIsoperimetricProfile (u x)
  let Kf := fun x ↦ blEnergyIntegrand (u x) (p x)
  have hu_mem : ∀ x, u x ∈ Icc η (1 - η) := fun x ↦ blRot_mem_Icc hh.continuous hbounds θ x
  let rem : ℝ → ℝ := fun x ↦ (If x * qf x * r x + p x * s3 x - p x ^ 2) / Kf x
  have hint_rem : Integrable rem (gaussianReal 0 1) := by
    obtain ⟨hK_c, hI_c, hd1_c, hd2_c, hd3_c, hq_c⟩ := blRot_cont hh hη0 hbounds hM₁ hM₂ hM₃ θ
    refine Integrable.of_bound (Continuous.div (by fun_prop) hK_c fun x ↦
        (blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)).ne').aestronglyMeasurable
      (((√(2 * π))⁻¹ * Q * M₂ + M₁ * M₃ + M₁ ^ 2) / m₀) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [rem]
    rw [abs_div, abs_of_pos (blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x))]
    refine div_le_div₀ (by positivity) ?_ hm₀_pos (blEnergyIntegrand_ge hη0 hη1 (hu_mem x) (p x))
    exact (abs_sub _ _).trans (add_le_add
      (abs_I_mul_q_mul_add_mul_le (abs_neg_quantile_le_max_of_mem_Icc hη0 hη1 (hu_mem x))
        (by simpa [p] using abs_cos_pow_blRot_le hM₁ θ x 1) (abs_cos_pow_blRot_le hM₂ θ x 2)
        (abs_cos_pow_blRot_le hM₃ θ x 3))
      ((abs_of_nonneg (sq_nonneg _)).trans_le (sq_le_sq_of_abs_le
        (by simpa [p] using abs_cos_pow_blRot_le hM₁ θ x 1))))
  have hdE_eq : ∀ x, blEnergyThetaDeriv θ h x = Real.tan θ * (rem x - x * blSteinFlux θ h x) :=
    fun x ↦ by
      have hK_pos := blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)
      dsimp [rem, blEnergyThetaDeriv, blSteinFlux, Kf, If, qf, u, p, r, s3]
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos.ne', hK_pos.ne']; ring
  have hpt_ident : ∀ x, rem x - blSteinFluxDeriv θ h x =
      -((p x ^ 2 * qf x - If x * r x) ^ 2 / Kf x ^ 3) := fun x ↦ by
    have hK_pos := blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)
    have hK2 : Kf x ^ 2 = If x ^ 2 + p x ^ 2 := Real.sq_sqrt (by positivity)
    dsimp [rem, blSteinFluxDeriv, Kf, If, qf, u, p, r, s3]; field_simp [hK_pos.ne']; rw [hK2]; ring
  calc ∫ x, blEnergyThetaDeriv θ h x ∂gaussianReal 0 1
      = Real.tan θ * ∫ x, (rem x - x * blSteinFlux θ h x) ∂gaussianReal 0 1 := by
        rw [integral_congr_ae (.of_forall hdE_eq), integral_const_mul]
    _ = Real.tan θ * ∫ x, -((p x ^ 2 * qf x - If x * r x) ^ 2 / Kf x ^ 3) ∂gaussianReal 0 1 := by
        rw [integral_sub hint_rem hint_xG, hibp, ← integral_sub hint_rem hint_G']
        congr 1; exact integral_congr_ae (.of_forall hpt_ident)
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htan (integral_nonpos fun x ↦ neg_nonpos.mpr
        (div_nonneg (sq_nonneg _)
          (pow_nonneg (blEnergyIntegrand_pos hη0 hη1 (hu_mem x) (p x)).le 3)))

private lemma abs_blEnergy_theta_deriv_le {h : ℝ → ℝ} {η M₁ M₂ M₃ : ℝ}
    (hh : Continuous h) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂)
    (hM₃ : ∀ z, |deriv (deriv (deriv h)) z| ≤ M₃) (θ x : ℝ) :
    let Q := max |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
    let m₀ := gaussianIsoperimetricProfile η
    |blEnergyThetaDeriv θ h x| ≤
      ((((√(2 * π))⁻¹ * Q * (M₁ + M₂)) + M₁ * (M₁ + M₂ + M₃)) / m₀) * (1 + |x|) := by
  intro Q m₀
  have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hM3_nn : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃ 0)
  have hm₀_pos : 0 < m₀ := gaussianIsoperimetricProfile_pos_iff.mpr ⟨hη0, by linarith⟩
  have hQ_nn : 0 ≤ Q := le_max_of_le_left (abs_nonneg _)
  have hu_mem := blRot_mem_Icc hh hbounds θ x
  have h2 : |-Real.sin θ * blRot θ (deriv h) x +
      Real.cos θ * (-Real.sin θ * x * blRot θ (deriv (deriv h)) x +
        Real.sin θ * Real.cos θ * blRot θ (deriv (deriv (deriv h))) x)| ≤
      M₁ + (M₂ * |x| + M₃) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_mul]
    exact add_le_add
      ((mul_le_mul (Real.abs_sin_le_one θ) (abs_blRot_le hM₁ θ x) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M₁))
      ((mul_le_mul (Real.abs_cos_le_one θ) (abs_neg_sin_mul_add_sin_cos_le hM₂ hM₃ θ x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  dsimp only [blEnergyThetaDeriv]
  rw [abs_div, abs_of_pos (blEnergyIntegrand_pos hη0 hη1 hu_mem _)]
  refine (div_le_div₀ (by positivity)
    (?_ : _ ≤ (((√(2 * π))⁻¹ * Q * (M₁ + M₂)) + M₁ * (M₁ + M₂ + M₃)) * (1 + |x|)) hm₀_pos
    (blEnergyIntegrand_ge hη0 hη1 hu_mem _)).trans_eq (by ring)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _)]
  have hmul1 := mul_le_mul
    (mul_le_mul (gaussianIsoperimetricProfile_le_inv_sqrt_two_pi (blRot θ h x))
      (abs_neg_quantile_le_max_of_mem_Icc hη0 hη1 hu_mem) (abs_nonneg _) (by positivity))
    ((abs_neg_sin_mul_add_sin_cos_le hM₁ hM₂ θ x).trans
      (by nlinarith [abs_nonneg x, hM1_nn, hM2_nn] : M₁ * |x| + M₂ ≤ (M₁ + M₂) * (1 + |x|)))
    (abs_nonneg _) (by positivity)
  have hmul2 := mul_le_mul (by simpa using abs_cos_pow_blRot_le hM₁ θ x 1)
    (h2.trans (by nlinarith [abs_nonneg x, hM1_nn, hM2_nn, hM3_nn] :
      M₁ + (M₂ * |x| + M₃) ≤ (M₁ + M₂ + M₃) * (1 + |x|)))
    (abs_nonneg _) hM1_nn
  dsimp only [Q] at ⊢; linarith

/-- **One-Dimensional Bakry–Ledoux Functional Gaussian Isoperimetric Inequality**: for every $C^3$
function $h \colon \mathbb{R} \to [\eta, 1 - \eta]$ ($0 < \eta < 1 / 2$) with uniformly bounded
first, second, and third derivatives,
$I\bigl(\int h\,d\gamma_1\bigr) \le \int \sqrt{I(h(x))^2 + h'(x)^2}\,d\gamma_1(x)$. -/
theorem gaussianIsoperimetricProfile_integral_gaussianReal_le {h : ℝ → ℝ} {η M₁ M₂ M₃ : ℝ}
    (hh : ContDiff ℝ 3 h) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hbounds : ∀ z, η ≤ h z ∧ h z ≤ 1 - η) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (hM₃ : ∀ z, |deriv (deriv (deriv h)) z| ≤ M₃) :
    gaussianIsoperimetricProfile (∫ x, h x ∂gaussianReal 0 1) ≤
      ∫ x, √(gaussianIsoperimetricProfile (h x) ^ 2 + deriv h x ^ 2) ∂gaussianReal 0 1 := by
  obtain ⟨hh2, _, hdh2, _, _, _⟩ := contDiff3_derivs hh
  have hM0 := abs_le_one_of_Icc_bounds hη0 hbounds
  set m₀ := gaussianIsoperimetricProfile η
  set Q := max |(gaussianReal 0 1).quantile η| |(gaussianReal 0 1).quantile (1 - η)|
  let u : ℝ → ℝ → ℝ := fun θ x ↦ blRot θ h x
  let p : ℝ → ℝ → ℝ := fun θ x ↦ Real.cos θ * blRot θ (deriv h) x
  let Λ : ℝ → ℝ := fun θ ↦ ∫ x, blEnergyIntegrand (u θ x) (p θ x) ∂gaussianReal 0 1
  have hdE_pt : ∀ θ x,
      HasDerivAt (fun t ↦ blEnergyIntegrand (u t x) (p t x)) (blEnergyThetaDeriv θ h x) θ :=
    fun θ x ↦ hasDerivAt_blEnergy_chain (blRot_mem_Ioo hh.continuous hη0 hbounds θ x)
      (hasDerivAt_blRot_theta hh2 hM0 hM₁ hM₂ θ x)
      (((Real.hasDerivAt_cos θ).fun_mul
        (hasDerivAt_blRot_theta hdh2 hM₁ hM₂ hM₃ θ x)).congr_deriv (by ring)) rfl rfl
  let Bcoef := (((√(2 * π))⁻¹ * Q * (M₁ + M₂)) + M₁ * (M₁ + M₂ + M₃)) / m₀
  have hΛ_deriv : ∀ θ, HasDerivAt Λ (∫ x, blEnergyThetaDeriv θ h x ∂gaussianReal 0 1) θ :=
    fun θ ↦ by
      obtain ⟨hK_c, hI_c, hd1_c, hd2_c, hd3_c, hq_c⟩ := blRot_cont hh hη0 hbounds hM₁ hM₂ hM₃ θ
      have hcont_dE : Continuous (blEnergyThetaDeriv θ h) := by
        unfold blEnergyThetaDeriv
        exact Continuous.div (by fun_prop) hK_c
          fun x ↦ (blEnergyIntegrand_pos hη0 hη1 (blRot_mem_Icc hh.continuous hbounds θ x)
            (p θ x)).ne'
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
        (F := fun t x ↦ blEnergyIntegrand (u t x) (p t x))
        (F' := fun t x ↦ blEnergyThetaDeriv t h x) (x₀ := θ) (bound := fun x ↦ Bcoef * (1 + |x|))
        (s := univ) univ_mem
        (.of_forall fun t ↦ (blRot_cont hh hη0 hbounds hM₁ hM₂ hM₃ t).1.aestronglyMeasurable)
        (Integrable.of_bound hK_c.aestronglyMeasurable ((√(2 * π))⁻¹ + M₁) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]; dsimp only [blEnergyIntegrand]
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact blEnergyIntegrand_le (by simpa [p] using abs_cos_pow_blRot_le hM₁ θ x 1)))
        hcont_dE.aestronglyMeasurable
        (.of_forall fun x t _ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_blEnergy_theta_deriv_le hh.continuous hη0 hη1 hbounds hM₁ hM₂ hM₃ t x)
        (((integrable_const 1).add
          (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).const_mul Bcoef)
        (.of_forall fun x t _ ↦ hdE_pt t x)).2
  have hanti : AntitoneOn Λ (Icc 0 (π / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
      (fun θ _ ↦ (hΛ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hΛ_deriv θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        rw [interior_Icc] at hθ; rw [(hΛ_deriv θ).deriv]
        exact integral_blRot_theta_deriv_nonpos hh hη0 hη1 hbounds hM₁ hM₂ hM₃ hθ)
  have hle : Λ (π / 2) ≤ Λ 0 :=
    hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hΛ_pi2 : Λ (π / 2) = gaussianIsoperimetricProfile (∫ x, h x ∂gaussianReal 0 1) := by
    dsimp [Λ, blEnergyIntegrand, u, p, blRot]
    simp only [Real.cos_pi_div_two, zero_mul, zero_add, Real.sin_pi_div_two, one_mul,
      zero_pow two_ne_zero, add_zero]
    simp_rw [Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _)]; simp
  have hΛ_0 : Λ 0 = ∫ x, √(gaussianIsoperimetricProfile (h x) ^ 2 + deriv h x ^ 2)
      ∂gaussianReal 0 1 := by dsimp [Λ, blEnergyIntegrand, u, p, blRot]; simp
  rwa [hΛ_pi2, hΛ_0] at hle

end OneDimBakryLedoux

end ProbabilityTheory

end
