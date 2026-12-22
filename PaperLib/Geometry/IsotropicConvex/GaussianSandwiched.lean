module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Gaussian-Sandwiched Log-Concave Functions and Unconditional Base Cases

This module develops the analytical properties, unconditional low-dimensional and zero-radius
quadrature algorithms, and hypothesis-sharpness counterexample for positive log-concave functions
uniformly sandwiched around the standard Gaussian density on finite-dimensional real inner product
spaces, all proved under standard Lean axioms.

1. **Gaussian-sandwiched log-concave functions (`MeasureTheory.IsGaussianSandwichedLogConcave`)**:
   pointwise two-sided Gaussian envelope inequalities, radius monotonicity, isometric invariance,
   continuity, Bochner integrability, two-sided Gaussian integral bounds, and the zero-radius
   standard Gaussian witness.
2. **Unconditional base cases**: exact single-query integration in dimension $m = 0$
   (`MeasureTheory.lovasz_vempala_logConcave_integration_zero`), zero-query exact evaluation at
   radius $R = 0$ in arbitrary dimension
   (`MeasureTheory.lovasz_vempala_logConcave_integration_radius_zero`), and polynomial-cost
   non-adaptive midpoint quadrature in dimension $m = 1$ for arbitrary $R \ge 0$ and
   $0 < \varepsilon \le 1$ (`MeasureTheory.lovasz_vempala_logConcave_integration_dim_one`).
3. **Hypothesis-sharpness counterexample**: impossibility of randomized bounded-query integration
   within relative error $1/2$ across all positive integrable log-concave functions on
   $\mathbb{R}^1$ when the uniform Gaussian-envelope bound is omitted
   (`MeasureTheory.not_exists_logConcave_integration_without_gaussianEnvelope`).

## Main declarations

- `MeasureTheory.IsGaussianSandwichedLogConcave`,
  `MeasureTheory.isGaussianSandwichedLogConcave_def`,
  `MeasureTheory.isGaussianSandwichedLogConcave_iff`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.pos`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.nonneg`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.concaveOn_log`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.abs_log_add_norm_sq_div_two_le`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.nonneg_radius`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.exp_neg_le`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.le_exp`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.mono`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.comp_linearIsometryEquiv`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.continuous_log`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.continuous`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.integrable`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.integral_ge`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.integral_le`,
  `MeasureTheory.IsGaussianSandwichedLogConcave.integral_pos`,
  `MeasureTheory.isGaussianSandwichedLogConcave_zero_stdGaussian`.
- `MeasureTheory.lovasz_vempala_logConcave_integration_zero`,
  `MeasureTheory.lovasz_vempala_logConcave_integration_radius_zero`,
  `MeasureTheory.lovasz_vempala_logConcave_integration_dim_one`.
- `MeasureTheory.not_exists_logConcave_integration_without_gaussianEnvelope`.

## References

* Alexander Barvinok, *Computing the theta function*, arXiv:2208.05405 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Gaussian-Sandwiched Log-Concave Functions -/

section BasicAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function $g : E \to \mathbb{R}$ on a real normed space is *Gaussian-sandwiched log-concave*
at envelope radius $R \in \mathbb{R}$ if $g$ is strictly positive everywhere, $\ln g$ is concave on
$E$, and $|\ln g(t) + \lVert t \rVert^2 / 2| \le R$ for all $t \in E$. -/
def IsGaussianSandwichedLogConcave (R : ℝ) (g : E → ℝ) : Prop :=
  (∀ t, 0 < g t) ∧
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) ∧
    ∀ t, |Real.log (g t) + ‖t‖ ^ 2 / 2| ≤ R

/-- Unapplied definitional characterization of `MeasureTheory.IsGaussianSandwichedLogConcave`. -/
theorem isGaussianSandwichedLogConcave_def (R : ℝ) (g : E → ℝ) :
    IsGaussianSandwichedLogConcave R g =
      ((∀ t, 0 < g t) ∧
        ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) ∧
        ∀ t, |Real.log (g t) + ‖t‖ ^ 2 / 2| ≤ R) := by
  rfl

@[simp, grind =]
theorem isGaussianSandwichedLogConcave_iff {R : ℝ} {g : E → ℝ} :
    IsGaussianSandwichedLogConcave R g ↔
      (∀ t, 0 < g t) ∧
        ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) ∧
        ∀ t, |Real.log (g t) + ‖t‖ ^ 2 / 2| ≤ R := by
  rfl

/-- Pointwise strict positivity of a Gaussian-sandwiched log-concave function. -/
theorem IsGaussianSandwichedLogConcave.pos {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (t : E) : 0 < g t :=
  (isGaussianSandwichedLogConcave_iff.mp hg).1 t

/-- Pointwise nonnegativity of a Gaussian-sandwiched log-concave function. -/
theorem IsGaussianSandwichedLogConcave.nonneg {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (t : E) : 0 ≤ g t :=
  (hg.pos t).le

/-- Global concavity of $t \mapsto \ln g(t)$ for `IsGaussianSandwichedLogConcave R g`. -/
theorem IsGaussianSandwichedLogConcave.concaveOn_log {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) :
    ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) :=
  (isGaussianSandwichedLogConcave_iff.mp hg).2.1

/-- Quadratic log-envelope bound $|\ln g(t) + \lVert t \rVert^2 / 2| \le R$. -/
theorem IsGaussianSandwichedLogConcave.abs_log_add_norm_sq_div_two_le {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (t : E) :
    |Real.log (g t) + ‖t‖ ^ 2 / 2| ≤ R :=
  (isGaussianSandwichedLogConcave_iff.mp hg).2.2 t

/-- Any envelope radius $R$ admitting a Gaussian-sandwiched log-concave function is nonnegative. -/
theorem IsGaussianSandwichedLogConcave.nonneg_radius {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) : 0 ≤ R :=
  (abs_nonneg _).trans (hg.abs_log_add_norm_sq_div_two_le 0)

/-- Pointwise lower Gaussian envelope $\exp(-R - \lVert t \rVert^2 / 2) \le g(t)$. -/
theorem IsGaussianSandwichedLogConcave.exp_neg_le {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (t : E) :
    Real.exp (-R - ‖t‖ ^ 2 / 2) ≤ g t := by
  have hlow : -R ≤ Real.log (g t) + ‖t‖ ^ 2 / 2 :=
    (abs_le.mp (hg.abs_log_add_norm_sq_div_two_le t)).1
  have hlog : -R - ‖t‖ ^ 2 / 2 ≤ Real.log (g t) := by linarith
  calc Real.exp (-R - ‖t‖ ^ 2 / 2)
      ≤ Real.exp (Real.log (g t)) := Real.exp_le_exp.mpr hlog
    _ = g t := Real.exp_log (hg.pos t)

/-- Pointwise upper Gaussian envelope $g(t) \le \exp(R - \lVert t \rVert^2 / 2)$. -/
theorem IsGaussianSandwichedLogConcave.le_exp {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (t : E) :
    g t ≤ Real.exp (R - ‖t‖ ^ 2 / 2) := by
  have hhigh : Real.log (g t) + ‖t‖ ^ 2 / 2 ≤ R :=
    (abs_le.mp (hg.abs_log_add_norm_sq_div_two_le t)).2
  have hlog : Real.log (g t) ≤ R - ‖t‖ ^ 2 / 2 := by linarith
  calc g t
      = Real.exp (Real.log (g t)) := (Real.exp_log (hg.pos t)).symm
    _ ≤ Real.exp (R - ‖t‖ ^ 2 / 2) := Real.exp_le_exp.mpr hlog

/-- Monotonicity of `IsGaussianSandwichedLogConcave` in the envelope radius $R$. -/
theorem IsGaussianSandwichedLogConcave.mono {R R' : ℝ} {g : E → ℝ} (hRR' : R ≤ R')
    (hg : IsGaussianSandwichedLogConcave R g) : IsGaussianSandwichedLogConcave R' g :=
  isGaussianSandwichedLogConcave_iff.mpr
    ⟨hg.pos, hg.concaveOn_log, fun t ↦ (hg.abs_log_add_norm_sq_div_two_le t).trans hRR'⟩

/-- Invariance of `IsGaussianSandwichedLogConcave` under precomposition by a linear isometric
equivalence. -/
theorem IsGaussianSandwichedLogConcave.comp_linearIsometryEquiv {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) (e : F ≃ₗᵢ[ℝ] E) :
    IsGaussianSandwichedLogConcave R (g ∘ e) := by
  rw [isGaussianSandwichedLogConcave_iff]
  refine ⟨fun t ↦ hg.pos (e t), ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun t ↦ ?_⟩
  · have hmap : e (a • x + b • y) = a • e x + b • e y := by
      simp [map_add, map_smul]
    simpa [Function.comp_def, hmap] using hg.concaveOn_log.2 trivial trivial ha hb hab
  · simpa [Function.comp_def, e.norm_map] using hg.abs_log_add_norm_sq_div_two_le (e t)

/-- The unnormalized standard Gaussian $t \mapsto \exp(-\lVert t \rVert^2 / 2)$ satisfies
`IsGaussianSandwichedLogConcave 0` on any real normed space. -/
theorem isGaussianSandwichedLogConcave_zero_stdGaussian :
    IsGaussianSandwichedLogConcave 0 (fun t : E ↦ Real.exp (-‖t‖ ^ 2 / 2)) := by
  rw [isGaussianSandwichedLogConcave_iff]
  refine ⟨fun t ↦ Real.exp_pos _, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, fun t ↦ ?_⟩
  · simp only [Real.log_exp, smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖
          ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = |a| * ‖x‖ + |b| * ‖y‖ := by simp [norm_smul]
        _ = a * ‖x‖ + b * ‖y‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hdiff :
          (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 =
            a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      nlinarith
    linarith
  · simp only [Real.log_exp]
    have hzero : -‖t‖ ^ 2 / 2 + ‖t‖ ^ 2 / 2 = 0 := by ring
    rw [hzero, abs_zero]

end BasicAPI

section ContinuityAndIntegral

variable {E : Type*} [NormedAddCommGroup E]

/-- On a finite-dimensional real normed space, $t \mapsto \ln g(t)$ is continuous whenever $g$
satisfies `IsGaussianSandwichedLogConcave R g`. -/
theorem IsGaussianSandwichedLogConcave.continuous_log [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} {g : E → ℝ} (hg : IsGaussianSandwichedLogConcave R g) :
    Continuous (fun t ↦ Real.log (g t)) :=
  continuousOn_univ.mp (hg.concaveOn_log.continuousOn isOpen_univ)

/-- On a finite-dimensional real normed space, any function satisfying
`IsGaussianSandwichedLogConcave R g` is continuous. -/
theorem IsGaussianSandwichedLogConcave.continuous [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} {g : E → ℝ} (hg : IsGaussianSandwichedLogConcave R g) :
    Continuous g := by
  have heq : g = fun t ↦ Real.exp (Real.log (g t)) := by
    ext t
    exact (Real.exp_log (hg.pos t)).symm
  rw [heq]
  exact Real.continuous_exp.comp hg.continuous_log

section InnerProduct

variable [InnerProductSpace ℝ E]

private theorem exp_neg_norm_sq_div_two_eq_mul_heatKernel (x : E) :
    Real.exp (-‖x‖ ^ 2 / 2) =
      (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (1 / 2) x := by
  rw [TauCeti.heatKernel_apply]
  have h4 : (4 : ℝ) * Real.pi * (1 / 2) = 2 * Real.pi := by ring
  have h2 : -‖x‖ ^ 2 / (4 * (1 / 2 : ℝ)) = -‖x‖ ^ 2 / 2 := by ring
  rw [h4, h2, ← mul_assoc]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hexp :
      (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hpi]
    have hzero : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero]
  rw [hexp, one_mul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_exp_neg_norm_sq_div_two :
    Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) volume := by
  have heq :
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) =
        fun x : E ↦
          (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (1 / 2) x := by
    ext x
    exact exp_neg_norm_sq_div_two_eq_mul_heatKernel x
  rw [heq]
  exact (TauCeti.integrable_heatKernel (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private theorem integral_exp_neg_norm_sq_div_two :
    (∫ x : E, Real.exp (-‖x‖ ^ 2 / 2)) = (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have heq :
      (fun x : E ↦ Real.exp (-‖x‖ ^ 2 / 2)) =
        fun x : E ↦
          (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * TauCeti.heatKernel (1 / 2) x := by
    ext x
    exact exp_neg_norm_sq_div_two_eq_mul_heatKernel x
  rw [heq, integral_const_mul, TauCeti.integral_heatKernel (by norm_num : (0 : ℝ) < 1 / 2), mul_one]

/-- Every Gaussian-sandwiched log-concave function on a finite-dimensional Borel real inner product
space is Bochner integrable with respect to Lebesgue measure. -/
theorem IsGaussianSandwichedLogConcave.integrable {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) : Integrable g volume := by
  refine (integrable_exp_neg_norm_sq_div_two.const_mul (Real.exp R)).mono'
    hg.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (hg.nonneg t)]
  calc g t
      ≤ Real.exp (R - ‖t‖ ^ 2 / 2) := hg.le_exp t
    _ = Real.exp R * Real.exp (-‖t‖ ^ 2 / 2) := by
      rw [← Real.exp_add]
      ring_nf

/-- Gaussian lower bound $(2\pi)^{(\dim_{\mathbb{R}} E)/2} e^{-R} \le \int_E g$ for
`IsGaussianSandwichedLogConcave R g`. -/
theorem IsGaussianSandwichedLogConcave.integral_ge {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) :
    (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-R) ≤ ∫ t, g t := by
  have hlow : ∀ t : E, Real.exp (-R) * Real.exp (-‖t‖ ^ 2 / 2) ≤ g t := fun t ↦ by
    calc Real.exp (-R) * Real.exp (-‖t‖ ^ 2 / 2)
        = Real.exp (-R - ‖t‖ ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ g t := hg.exp_neg_le t
  have hint :=
    integral_mono (integrable_exp_neg_norm_sq_div_two.const_mul (Real.exp (-R)))
      (IsGaussianSandwichedLogConcave.integrable hg) hlow
  rw [integral_const_mul, integral_exp_neg_norm_sq_div_two, mul_comm] at hint
  exact hint

/-- Gaussian upper bound $\int_E g \le (2\pi)^{(\dim_{\mathbb{R}} E)/2} e^R$ for
`IsGaussianSandwichedLogConcave R g`. -/
theorem IsGaussianSandwichedLogConcave.integral_le {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) :
    (∫ t, g t) ≤ (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp R := by
  have hhigh : ∀ t : E, g t ≤ Real.exp R * Real.exp (-‖t‖ ^ 2 / 2) := fun t ↦ by
    calc g t
        ≤ Real.exp (R - ‖t‖ ^ 2 / 2) := hg.le_exp t
      _ = Real.exp R * Real.exp (-‖t‖ ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
  have hint :=
    integral_mono (IsGaussianSandwichedLogConcave.integrable hg)
      (integrable_exp_neg_norm_sq_div_two.const_mul (Real.exp R)) hhigh
  rw [integral_const_mul, integral_exp_neg_norm_sq_div_two, mul_comm] at hint
  exact hint

/-- Strict positivity $0 < \int_E g$ of the integral of any Gaussian-sandwiched log-concave
function. -/
theorem IsGaussianSandwichedLogConcave.integral_pos {R : ℝ} {g : E → ℝ}
    (hg : IsGaussianSandwichedLogConcave R g) : 0 < ∫ t, g t := by
  have hpos : 0 < (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) * Real.exp (-R) := by
    positivity
  exact hpos.trans_le (IsGaussianSandwichedLogConcave.integral_ge hg)

end InnerProduct

end ContinuityAndIntegral

/-! ### 2. Unconditional Base Cases Under Standard Lean Axioms -/

section BaseCases

/-- In dimension $m = 0$, a single deterministic evaluation at the origin computes $\int g$
exactly with zero error (hence achieving probability $1 \ge 3/4$ for every $\varepsilon > 0$). -/
theorem lovasz_vempala_logConcave_integration_zero (R ε : ℝ) (_hR : 0 ≤ R) (hε : 0 < ε)
    (_hε1 : ε ≤ 1) :
    ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ),
      (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin 0) → ℝ, T.cost h ≤ 1) ∧
      ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ,
        IsGaussianSandwichedLogConcave R g →
        M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} = 1 := by
  let T₀ : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ :=
    QueryComplexity.DTree.node 0 QueryComplexity.DTree.leaf
  refine ⟨PMF.pure T₀, ?_, ?_⟩
  · intro T hT h
    rw [(PMF.mem_support_pure_iff T₀ T).mp hT]
    simp [T₀]
  · intro g hg
    have hvol : (∫ _ : EuclideanSpace ℝ (Fin 0), (1 : ℝ)) = 1 := by
      have h1 := integral_exp_neg_norm_sq_div_two (E := EuclideanSpace ℝ (Fin 0))
      have heq : (fun x : EuclideanSpace ℝ (Fin 0) ↦ Real.exp (-‖x‖ ^ 2 / 2)) = fun _ ↦ 1 := by
        ext x
        rw [Subsingleton.elim x 0]
        simp
      rw [heq] at h1
      simpa using h1
    have hint_eq : (∫ t : EuclideanSpace ℝ (Fin 0), g t) = g 0 := by
      have heq : g = fun _ : EuclideanSpace ℝ (Fin 0) ↦ g 0 := by
        ext t
        rw [Subsingleton.elim t 0]
      conv_lhs => rw [heq]
      have hmul : (fun _ : EuclideanSpace ℝ (Fin 0) ↦ g 0) = fun t ↦ g 0 * (1 : ℝ) := by
        ext
        ring
      rw [hmul, integral_const_mul, hvol, mul_one]
    have hmem : T₀ ∈ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 0)) ℝ ℝ |
        |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
      simp only [Set.mem_ofPred_eq, T₀, QueryComplexity.DTree.eval_node,
        QueryComplexity.DTree.eval_leaf, hint_eq, sub_self, abs_zero]
      exact mul_nonneg hε.le (hg.nonneg 0)
    rw [PMF.toOuterMeasure_pure_apply]
    exact ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim

/-- At envelope radius $R = 0$ in arbitrary dimension $m$, every function satisfying
`IsGaussianSandwichedLogConcave 0 g` has integral $(2\pi)^{m/2}$, so a constant zero-query leaf
decision tree achieves zero error with probability $1$. -/
theorem lovasz_vempala_logConcave_integration_radius_zero (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ),
      (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin m) → ℝ, T.cost h = 0) ∧
      ∀ g : EuclideanSpace ℝ (Fin m) → ℝ,
        IsGaussianSandwichedLogConcave 0 g →
        M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} = 1 := by
  let val : ℝ := (2 * Real.pi) ^ ((m : ℝ) / 2)
  let T₀ : QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ :=
    QueryComplexity.DTree.leaf val
  refine ⟨PMF.pure T₀, ?_, ?_⟩
  · intro T hT h
    rw [(PMF.mem_support_pure_iff T₀ T).mp hT]
    rfl
  · intro g hg
    have hge := IsGaussianSandwichedLogConcave.integral_ge hg
    have hle := IsGaussianSandwichedLogConcave.integral_le hg
    simp only [finrank_euclideanSpace_fin, neg_zero, Real.exp_zero, mul_one] at hge hle
    have hint_eq : (∫ t, g t) = val := le_antisymm hle hge
    have hmem : T₀ ∈ {T : QueryComplexity.DTree (EuclideanSpace ℝ (Fin m)) ℝ ℝ |
        |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} := by
      simp only [Set.mem_ofPred_eq, T₀, QueryComplexity.DTree.eval_leaf, hint_eq, sub_self,
        abs_zero]
      exact mul_nonneg hε.le (by positivity)
    rw [PMF.toOuterMeasure_pure_apply]
    exact ite_eq_left_iff.mpr fun hn ↦ (hn hmem).elim

private def realToFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  invFun x := x 0
  map_add' r s := by
    ext i
    simp
  map_smul' c r := by
    ext i
    simp
  left_inv r := rfl
  right_inv x := by
    ext i
    fin_cases i
    rfl
  norm_map' r := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private def seqLinearTree {I : Type*} (w : ℝ) : List I → ℝ → QueryComplexity.DTree I ℝ ℝ
  | [], acc => .leaf acc
  | pt :: pts, acc => .node pt fun val ↦ seqLinearTree w pts (acc + w * val)

private theorem eval_seqLinearTree {I : Type*} (w : ℝ) (pts : List I) (acc : ℝ) (h : I → ℝ) :
    (seqLinearTree w pts acc).eval h = acc + (pts.map fun pt ↦ w * h pt).sum := by
  induction pts generalizing acc with
  | nil => simp [seqLinearTree]
  | cons pt pts ih =>
    simp only [seqLinearTree, QueryComplexity.DTree.eval_node, ih, List.map_cons, List.sum_cons]
    ring

private theorem cost_seqLinearTree {I : Type*} (w : ℝ) (pts : List I) (acc : ℝ) (h : I → ℝ) :
    (seqLinearTree w pts acc).cost h = pts.length := by
  induction pts generalizing acc with
  | nil => rfl
  | cons pt pts ih =>
    simp only [seqLinearTree, QueryComplexity.DTree.cost_node, ih, List.length_cons]
    omega

private theorem abs_exp_sub_one_le_two_mul_abs {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  have hu1 : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hu2 : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hlow1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hlow2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hprod : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u
        ≤ Real.exp (-u) * Real.exp u := mul_le_mul_of_nonneg_right hlow2 hexp_pos.le
      _ = Real.exp (-u + u) := (Real.exp_add (-u) u).symm
      _ = 1 := by simp
  have hexp_le_two : Real.exp u ≤ 2 := by nlinarith
  have hupper : Real.exp u - 1 ≤ 2 * |u| := by
    have hstep : Real.exp u - 1 ≤ u * Real.exp u := by linarith
    have hub : u * Real.exp u ≤ |u| * 2 := by
      calc u * Real.exp u
          ≤ |u| * Real.exp u := mul_le_mul_of_nonneg_right (le_abs_self u) hexp_pos.le
        _ ≤ |u| * 2 := mul_le_mul_of_nonneg_left hexp_le_two (abs_nonneg u)
    linarith
  have hlower : -(2 * |u|) ≤ Real.exp u - 1 := by
    have hneg : -|u| ≤ u := neg_abs_le u
    linarith [abs_nonneg u]
  exact abs_le.mpr ⟨hlower, hupper⟩

private theorem concaveOn_lipschitz_on_Icc {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hbound : ∀ z : ℝ, |φ z + z ^ 2 / 2| ≤ R)
    {x y : ℝ} (hx : x ∈ Set.Icc (-L) L) (hy : y ∈ Set.Icc (-L) L) :
    |φ x - φ y| ≤ (2 * R + (L + 1) ^ 2) * |x - y| := by
  have hupper_all : ∀ z : ℝ, φ z ≤ R := fun z ↦ by
    have hz := (abs_le.mp (hbound z)).2
    nlinarith [sq_nonneg z]
  have hlower_pos : -R - (L + 1) ^ 2 ≤ φ (L + 1) := by
    have hz := (abs_le.mp (hbound (L + 1))).1
    nlinarith [sq_nonneg (L + 1)]
  have hlower_neg : -R - (L + 1) ^ 2 ≤ φ (-(L + 1)) := by
    have hz := (abs_le.mp (hbound (-(L + 1)))).1
    nlinarith [sq_nonneg (L + 1)]
  have hstep : ∀ u v : ℝ, u ∈ Set.Icc (-L) L → v ∈ Set.Icc (-L) L → u ≤ v →
      |φ u - φ v| ≤ (2 * R + (L + 1) ^ 2) * (v - u) := by
    intro u v hu hv huv
    have hd1 : 1 ≤ L + 1 - u := by linarith [hu.2]
    have hd1_pos : 0 < L + 1 - u := by linarith
    let t₁ : ℝ := (v - u) / (L + 1 - u)
    have ht₁_nn : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr huv) hd1_pos.le
    have ht₁_le : t₁ ≤ 1 := (div_le_one hd1_pos).mpr (by linarith [hv.2])
    have hcomb1 : (1 - t₁) • u + t₁ • (L + 1) = v := by
      simp only [smul_eq_mul, t₁]
      field_simp [hd1_pos.ne']
      ring
    have hc1 := hφ.2 (mem_univ u) (mem_univ (L + 1)) (sub_nonneg.mpr ht₁_le) ht₁_nn (by ring)
    rw [hcomb1] at hc1
    simp only [smul_eq_mul] at hc1
    have ht₁_bound : t₁ ≤ v - u := by
      rw [div_le_iff₀ hd1_pos]
      nlinarith [sub_nonneg.mpr huv]
    have hdiff1 : φ u - φ v ≤ (2 * R + (L + 1) ^ 2) * (v - u) := by
      have h1 : φ u - φ v ≤ t₁ * (φ u - φ (L + 1)) := by linarith
      have h2 : φ u - φ (L + 1) ≤ 2 * R + (L + 1) ^ 2 := by
        linarith [hupper_all u, hlower_pos]
      have hK_nn : 0 ≤ 2 * R + (L + 1) ^ 2 := by positivity
      calc φ u - φ v
          ≤ t₁ * (φ u - φ (L + 1)) := h1
        _ ≤ t₁ * (2 * R + (L + 1) ^ 2) := mul_le_mul_of_nonneg_left h2 ht₁_nn
        _ ≤ (v - u) * (2 * R + (L + 1) ^ 2) := mul_le_mul_of_nonneg_right ht₁_bound hK_nn
        _ = (2 * R + (L + 1) ^ 2) * (v - u) := mul_comm _ _
    have hd2 : 1 ≤ v + L + 1 := by linarith [hu.1, huv]
    have hd2_pos : 0 < v + L + 1 := by linarith
    let t₂ : ℝ := (v - u) / (v + L + 1)
    have ht₂_nn : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr huv) hd2_pos.le
    have ht₂_le : t₂ ≤ 1 := (div_le_one hd2_pos).mpr (by linarith [hu.1])
    have hcomb2 : t₂ • (-(L + 1)) + (1 - t₂) • v = u := by
      simp only [smul_eq_mul, t₂]
      field_simp [hd2_pos.ne']
      ring
    have hc2 := hφ.2 (mem_univ (-(L + 1))) (mem_univ v) ht₂_nn (sub_nonneg.mpr ht₂_le) (by ring)
    rw [hcomb2] at hc2
    simp only [smul_eq_mul] at hc2
    have ht₂_bound : t₂ ≤ v - u := by
      rw [div_le_iff₀ hd2_pos]
      nlinarith [sub_nonneg.mpr huv]
    have hdiff2 : φ v - φ u ≤ (2 * R + (L + 1) ^ 2) * (v - u) := by
      have h1 : φ v - φ u ≤ t₂ * (φ v - φ (-(L + 1))) := by linarith
      have h2 : φ v - φ (-(L + 1)) ≤ 2 * R + (L + 1) ^ 2 := by
        linarith [hupper_all v, hlower_neg]
      have hK_nn : 0 ≤ 2 * R + (L + 1) ^ 2 := by positivity
      calc φ v - φ u
          ≤ t₂ * (φ v - φ (-(L + 1))) := h1
        _ ≤ t₂ * (2 * R + (L + 1) ^ 2) := mul_le_mul_of_nonneg_left h2 ht₂_nn
        _ ≤ (v - u) * (2 * R + (L + 1) ^ 2) := mul_le_mul_of_nonneg_right ht₂_bound hK_nn
        _ = (2 * R + (L + 1) ^ 2) * (v - u) := mul_comm _ _
    exact abs_le.mpr ⟨by linarith, hdiff1⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep x y hx hy hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    simpa [abs_sub_comm] using hstep y x hy hx hyx

/-- Unconditional one-dimensional integration under standard Lean axioms: there exist universal
constants $C > 0$ and $d \in \mathbb{N}$ such that for every $R \ge 0$ and $0 < \varepsilon \le 1$,
deterministic uniform midpoint quadrature on a truncated interval $[-L, L]$ uses at most
$C (R + \varepsilon^{-1} + 1)^d$ evaluation queries and approximates $\int_{\mathbb{R}^1} g$ within
relative error $\varepsilon$ (hence with probability $1$) for every
`IsGaussianSandwichedLogConcave R g`. -/
theorem lovasz_vempala_logConcave_integration_dim_one :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (R ε : ℝ), 0 ≤ R → 0 < ε → ε ≤ 1 →
        ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ),
          (∀ T ∈ M.support, ∀ h : EuclideanSpace ℝ (Fin 1) → ℝ,
            (T.cost h : ℝ) ≤ C * (R + ε⁻¹ + 1) ^ d) ∧
          ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
            IsGaussianSandwichedLogConcave R g →
            M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ ε * ∫ t, g t} = 1 := by
  refine ⟨834, 4, by norm_num, ?_⟩
  intro R ε hR hε hε1
  have hε_inv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hε_inv_ge : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  let S : ℝ := R + ε⁻¹ + 1
  have hS_ge : 2 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  let L : ℝ := 4 * S
  have hL_pos : 0 < L := by positivity
  let K : ℝ := 2 * R + (L + 1) ^ 2
  have hK_pos : 0 < K := by positivity
  let N : ℕ := Nat.ceil (8 * L * K * ε⁻¹) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_pos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let Δ : ℝ := 2 * L / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (by positivity) hN_pos_real
  let a : ℕ → ℝ := fun j ↦ -L + (j : ℝ) * Δ
  let xMid : ℕ → ℝ := fun j ↦ a j + Δ / 2
  let pts : List (EuclideanSpace ℝ (Fin 1)) :=
    (List.range N).map (fun j ↦ realToFinOneEquiv (xMid j))
  let T₀ : QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ := seqLinearTree Δ pts 0
  refine ⟨PMF.pure T₀, ?_, ?_⟩
  · intro T hT h
    rw [(PMF.mem_support_pure_iff T₀ T).mp hT, cost_seqLinearTree]
    simp only [pts, List.length_map, List.length_range]
    have hK_le : K ≤ 26 * S ^ 2 := by
      dsimp only [K, L, S]
      nlinarith
    have hprod_le : 8 * L * K * ε⁻¹ ≤ 832 * S ^ 4 := by
      have h1 : 8 * L = 32 * S := by dsimp only [L]; ring
      have h2 : ε⁻¹ ≤ S := by dsimp only [S]; linarith
      calc 8 * L * K * ε⁻¹
          = (32 * S) * K * ε⁻¹ := by rw [h1]
        _ ≤ (32 * S) * (26 * S ^ 2) * S := by
          gcongr
        _ = 832 * S ^ 4 := by ring
    have hceil_lt : (Nat.ceil (8 * L * K * ε⁻¹) : ℝ) < 8 * L * K * ε⁻¹ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hN_le : (N : ℝ) ≤ 832 * S ^ 4 + 2 := by
      dsimp only [N]
      push_cast
      linarith
    have hS4_ge : 1 ≤ S ^ 4 := one_le_pow₀ (by linarith)
    linarith
  · intro g hg
    let f : ℝ → ℝ := g ∘ realToFinOneEquiv
    have hf_lc : IsGaussianSandwichedLogConcave R f :=
      hg.comp_linearIsometryEquiv realToFinOneEquiv
    have hmp : MeasurePreserving realToFinOneEquiv volume volume :=
      realToFinOneEquiv.measurePreserving
    have hint_eq : (∫ t, g t) = ∫ x, f x := by
      have hemb := realToFinOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      exact (hmp.integral_comp hemb g).symm
    have hf_int : Integrable f volume := IsGaussianSandwichedLogConcave.integrable hf_lc
    have hf_int_ge : Real.sqrt (2 * Real.pi) * Real.exp (-R) ≤ ∫ x, f x := by
      have hge := IsGaussianSandwichedLogConcave.integral_ge hf_lc
      rw [Module.finrank_self, Nat.cast_one, ← Real.sqrt_eq_rpow] at hge
      exact hge
    -- Step 1: Gaussian tail outside (-L, L]
    have htail : ∫ x in (Set.Ioc (-L) L)ᶜ, f x ≤ (ε / 4) * ∫ x, f x := by
      have hg4_int : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume := by
        have hb : (0 : ℝ) < 1 / 4 := by norm_num
        exact integrable_exp_neg_mul_sq hb
      have hg4_val : (∫ x : ℝ, Real.exp (-(1 / 4 : ℝ) * x ^ 2)) = 2 * Real.sqrt Real.pi := by
        rw [integral_gaussian (1 / 4 : ℝ)]
        have hdiv : Real.pi / (1 / 4 : ℝ) = 4 * Real.pi := by ring
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      have hpt : ∀ x ∈ (Set.Ioc (-L) L)ᶜ,
          f x ≤ (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        intro x hx
        have hxL : L ≤ |x| := by
          simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hx1 | hx2
          · exact le_abs.mpr (Or.inr (by linarith))
          · exact le_abs.mpr (Or.inl hx2.le)
        have hx_sq : L ^ 2 ≤ x ^ 2 := by
          have := pow_le_pow_left₀ hL_pos.le hxL 2
          rwa [sq_abs] at this
        have hL_sq : 2 * R + 8 * ε⁻¹ ≤ L ^ 2 / 4 := by
          dsimp only [L, S]
          nlinarith
        have hexp_arg : R - x ^ 2 / 2 ≤ -8 * ε⁻¹ + (-R) + (-(1 / 4 : ℝ) * x ^ 2) := by
          nlinarith
        have hexp8 : Real.exp (-8 * ε⁻¹) ≤ ε / 8 := by
          have h1 : 8 * ε⁻¹ ≤ Real.exp (8 * ε⁻¹) := by
            linarith [Real.add_one_le_exp (8 * ε⁻¹)]
          rw [show (-8 : ℝ) * ε⁻¹ = -(8 * ε⁻¹) by ring, Real.exp_neg]
          have h2 : (Real.exp (8 * ε⁻¹))⁻¹ ≤ (8 * ε⁻¹)⁻¹ :=
            inv_anti₀ (by positivity) h1
          have h3 : (8 * ε⁻¹)⁻¹ = ε / 8 := by field_simp
          linarith
        calc f x
            ≤ Real.exp (R - x ^ 2 / 2) := by
              simpa [Real.norm_eq_abs, sq_abs] using hf_lc.le_exp x
          _ ≤ Real.exp (-8 * ε⁻¹ + (-R) + (-(1 / 4 : ℝ) * x ^ 2)) :=
            Real.exp_le_exp.mpr hexp_arg
          _ = Real.exp (-8 * ε⁻¹) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [Real.exp_add, Real.exp_add]
          _ ≤ (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            gcongr
      have hset_le :
          ∫ x in (Set.Ioc (-L) L)ᶜ, f x ≤
            ∫ x : ℝ, (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        calc ∫ x in (Set.Ioc (-L) L)ᶜ, f x
            ≤ ∫ x in (Set.Ioc (-L) L)ᶜ,
                (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
              setIntegral_mono_on hf_int.integrableOn
                (hg4_int.const_mul _).integrableOn measurableSet_Ioc.compl hpt
          _ ≤ ∫ x : ℝ, (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) :=
              setIntegral_le_integral (hg4_int.const_mul _)
                (Filter.Eventually.of_forall fun x ↦ by positivity)
      have hrhs :
          (∫ x : ℝ, (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) =
            (ε / 4) * Real.sqrt Real.pi * Real.exp (-R) := by
        have hmul :
            (fun x : ℝ ↦ (ε / 8) * Real.exp (-R) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) =
              fun x : ℝ ↦ ((ε / 8) * Real.exp (-R)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          ext x; ring
        rw [hmul, integral_const_mul, hg4_val]
        ring
      have hsqrt_le : Real.sqrt Real.pi ≤ Real.sqrt (2 * Real.pi) :=
        Real.sqrt_le_sqrt (by linarith [Real.pi_pos])
      calc ∫ x in (Set.Ioc (-L) L)ᶜ, f x
          ≤ (ε / 4) * Real.sqrt Real.pi * Real.exp (-R) := hset_le.trans_eq hrhs
        _ ≤ (ε / 4) * Real.sqrt (2 * Real.pi) * Real.exp (-R) := by gcongr
        _ = (ε / 4) * (Real.sqrt (2 * Real.pi) * Real.exp (-R)) := by ring
        _ ≤ (ε / 4) * ∫ x, f x := by gcongr
    -- Step 2: Midpoint quadrature on [-L, L]
    have hN_ge : 8 * L * K * ε⁻¹ ≤ (N : ℝ) := by
      dsimp only [N]
      calc 8 * L * K * ε⁻¹
          ≤ (Nat.ceil (8 * L * K * ε⁻¹) : ℝ) := Nat.le_ceil _
        _ ≤ (Nat.ceil (8 * L * K * ε⁻¹) : ℝ) + 1 := by linarith
        _ = ((Nat.ceil (8 * L * K * ε⁻¹) + 1 : ℕ) : ℝ) := by push_cast; ring
    have hKL_div_N : K * (L / (N : ℝ)) ≤ ε / 8 := by
      rw [mul_div_assoc', div_le_iff₀ hN_pos_real]
      have h1 : 8 * L * K * ε⁻¹ * (ε / 8) = K * L := by
        field_simp [hε.ne']
      nlinarith [mul_le_mul_of_nonneg_right hN_ge (by positivity : 0 ≤ ε / 8)]
    have hcell : ∀ j < N,
        |Δ * f (xMid j) - ∫ x in a j..a (j + 1), f x| ≤
          (ε / 4) * ∫ x in a j..a (j + 1), f x := by
      intro j hj
      have haj_le : a j ≤ a (j + 1) := by
        dsimp only [a]
        push_cast
        linarith
      have ha0 : -L ≤ a j := by
        dsimp only [a]
        have : 0 ≤ (j : ℝ) * Δ := by positivity
        linarith
      have haN : a (j + 1) ≤ L := by
        dsimp only [a, Δ]
        have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hj)
        have hmul : ((j + 1 : ℕ) : ℝ) * (2 * L / (N : ℝ)) ≤ 2 * L := by
          rw [mul_div_assoc', div_le_iff₀ hN_pos_real]
          nlinarith
        linarith
      have hmid_mem : xMid j ∈ Set.Icc (-L) L := by
        refine ⟨?_, ?_⟩ <;> dsimp only [xMid, a] at * <;> push_cast at * <;> linarith
      have hpt_cell : ∀ x ∈ Set.Icc (a j) (a (j + 1)),
          |f (xMid j) - f x| ≤ (ε / 4) * f x := by
        intro x hx
        have hx_mem : x ∈ Set.Icc (-L) L := ⟨ha0.trans hx.1, hx.2.trans haN⟩
        have hx_dist : |xMid j - x| ≤ L / (N : ℝ) := by
          have hd : Δ / 2 = L / (N : ℝ) := by dsimp only [Δ]; ring
          rw [← hd]
          refine abs_le.mpr ⟨?_, ?_⟩ <;>
            dsimp only [xMid, a] at * <;> push_cast at * <;> linarith [hx.1, hx.2]
        have hlog_diff :
            |Real.log (f (xMid j)) - Real.log (f x)| ≤ ε / 8 := by
          calc |Real.log (f (xMid j)) - Real.log (f x)|
              ≤ K * |xMid j - x| :=
                concaveOn_lipschitz_on_Icc hf_lc.concaveOn_log hL_pos.le hR
                  (fun z ↦ by
                    simpa [Real.norm_eq_abs, sq_abs] using
                      hf_lc.abs_log_add_norm_sq_div_two_le z)
                  hmid_mem hx_mem
            _ ≤ K * (L / (N : ℝ)) := mul_le_mul_of_nonneg_left hx_dist hK_pos.le
            _ ≤ ε / 8 := hKL_div_N
        let u : ℝ := Real.log (f (xMid j)) - Real.log (f x)
        have hu_half : |u| ≤ 1 / 2 := hlog_diff.trans (by linarith)
        have hexp_u : |Real.exp u - 1| ≤ ε / 4 :=
          (abs_exp_sub_one_le_two_mul_abs hu_half).trans (by linarith)
        have hratio : f (xMid j) - f x = f x * (Real.exp u - 1) := by
          have h1 : f (xMid j) = f x * Real.exp u := by
            dsimp only [u]
            rw [Real.exp_sub, Real.exp_log (hf_lc.pos (xMid j)), Real.exp_log (hf_lc.pos x)]
            field_simp [(hf_lc.pos x).ne']
          linarith
        rw [hratio, abs_mul, abs_of_pos (hf_lc.pos x), mul_comm]
        exact mul_le_mul_of_nonneg_right hexp_u (hf_lc.nonneg x)
      have hconst_int :
          (∫ _ in a j..a (j + 1), f (xMid j)) = Δ * f (xMid j) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hlen : a (j + 1) - a j = Δ := by dsimp only [a]; push_cast; ring
        rw [hlen]
      have hf_iiv : IntervalIntegrable f volume (a j) (a (j + 1)) :=
        hf_int.intervalIntegrable
      have hsub_eq :
          Δ * f (xMid j) - ∫ x in a j..a (j + 1), f x =
            ∫ x in a j..a (j + 1), (f (xMid j) - f x) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hf_iiv, hconst_int]
      rw [hsub_eq]
      calc |∫ x in a j..a (j + 1), (f (xMid j) - f x)|
          ≤ ∫ x in a j..a (j + 1), |f (xMid j) - f x| :=
            intervalIntegral.abs_integral_le_integral_abs haj_le
        _ ≤ ∫ x in a j..a (j + 1), (ε / 4) * f x := by
            refine intervalIntegral.integral_mono_on haj_le
              (intervalIntegrable_const.sub hf_iiv).abs (hf_iiv.const_mul _) ?_
            intro x hx
            exact hpt_cell x hx
        _ = (ε / 4) * ∫ x in a j..a (j + 1), f x := intervalIntegral.integral_const_mul _ _
    have hsum_adj :
        (∑ j ∈ Finset.range N, ∫ x in a j..a (j + 1), f x) = ∫ x in (-L)..L, f x := by
      have hadj :=
        intervalIntegral.sum_integral_adjacent_intervals
          (a := a) (f := f) (μ := volume) (n := N) (fun j _ ↦ hf_int.intervalIntegrable)
      have ha0 : a 0 = -L := by simp [a]
      have haN : a N = L := by
        dsimp only [a, Δ]
        field_simp [hN_pos_real.ne']
        ring
      rwa [ha0, haN] at hadj
    have hquad_box :
        |(∑ j ∈ Finset.range N, Δ * f (xMid j)) - ∫ x in (-L)..L, f x| ≤
          (ε / 4) * ∫ x in (-L)..L, f x := by
      rw [← hsum_adj, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range N, (Δ * f (xMid j) - ∫ x in a j..a (j + 1), f x)|
          ≤ ∑ j ∈ Finset.range N, |Δ * f (xMid j) - ∫ x in a j..a (j + 1), f x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range N, (ε / 4) * ∫ x in a j..a (j + 1), f x :=
            Finset.sum_le_sum fun j hj ↦ hcell j (Finset.mem_range.mp hj)
        _ = (ε / 4) * ∑ j ∈ Finset.range N, ∫ x in a j..a (j + 1), f x :=
            (Finset.mul_sum _ _ _).symm
    have hbox_eq_Ioc : (∫ x in (-L)..L, f x) = ∫ x in Set.Ioc (-L) L, f x :=
      intervalIntegral.integral_of_le (by linarith)
    have hsplit_int :
        (∫ x, f x) = (∫ x in Set.Ioc (-L) L, f x) + ∫ x in (Set.Ioc (-L) L)ᶜ, f x :=
      (integral_add_compl measurableSet_Ioc hf_int).symm
    have hbox_le_total : (∫ x in (-L)..L, f x) ≤ ∫ x, f x := by
      rw [hbox_eq_Ioc, hsplit_int]
      have hcompl_nn : 0 ≤ ∫ x in (Set.Ioc (-L) L)ᶜ, f x :=
        setIntegral_nonneg measurableSet_Ioc.compl fun x _ ↦ hf_lc.nonneg x
      linarith
    have hbox_diff :
        |(∫ x in (-L)..L, f x) - ∫ x, f x| ≤ (ε / 4) * ∫ x, f x := by
      conv_lhs => rw [hbox_eq_Ioc, hsplit_int]
      have hsub :
          (∫ x in Set.Ioc (-L) L, f x) -
              ((∫ x in Set.Ioc (-L) L, f x) + ∫ x in (Set.Ioc (-L) L)ᶜ, f x) =
            -(∫ x in (Set.Ioc (-L) L)ᶜ, f x) := by ring
      rw [hsub, abs_neg,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc.compl fun x _ ↦ hf_lc.nonneg x)]
      exact htail
    have heval_eq :
        T₀.eval g = ∑ j ∈ Finset.range N, Δ * f (xMid j) := by
      rw [eval_seqLinearTree]
      simp only [pts, zero_add, List.map_map, Function.comp_def]
      have hsum_range : ∀ k : ℕ,
          (List.map (fun j ↦ Δ * f (xMid j)) (List.range k)).sum =
            ∑ j ∈ Finset.range k, Δ * f (xMid j) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]
      exact hsum_range N
    have htotal_err : |T₀.eval g - ∫ t, g t| ≤ ε * ∫ t, g t := by
      rw [heval_eq, hint_eq]
      have htri :
          |(∑ j ∈ Finset.range N, Δ * f (xMid j)) - ∫ x, f x| ≤
            |(∑ j ∈ Finset.range N, Δ * f (xMid j)) - ∫ x in (-L)..L, f x| +
              |(∫ x in (-L)..L, f x) - ∫ x, f x| := by
        simpa using abs_add_le
          ((∑ j ∈ Finset.range N, Δ * f (xMid j)) - ∫ x in (-L)..L, f x)
          ((∫ x in (-L)..L, f x) - ∫ x, f x)
      have hf_int_nn : 0 ≤ ∫ x, f x := integral_nonneg hf_lc.nonneg
      nlinarith
    rw [PMF.toOuterMeasure_pure_apply]
    exact ite_eq_left_iff.mpr fun hn ↦ (hn htotal_err).elim

end BaseCases

/-! ### 3. Hypothesis-Sharpness Counterexample Under Standard Lean Axioms -/

section Sharpness

private def visitedQueries {I A O : Type*} :
    QueryComplexity.DTree I A O → (I → A) → List I
  | .leaf _, _ => []
  | .node i k, h => i :: visitedQueries (k (h i)) h

private theorem eval_eq_of_eq_on_visitedQueries {I A O : Type*}
    (T : QueryComplexity.DTree I A O) {h₁ h₂ : I → A}
    (heq : ∀ i ∈ visitedQueries T h₁, h₁ i = h₂ i) :
    T.eval h₁ = T.eval h₂ := by
  induction T with
  | leaf o => rfl
  | node i k ih =>
    simp only [QueryComplexity.DTree.eval_node]
    have hi : h₁ i = h₂ i := heq i (List.mem_cons_self ..)
    have hrec : (k (h₁ i)).eval h₁ = (k (h₁ i)).eval h₂ :=
      ih (h₁ i) fun j hj ↦ heq j (List.mem_cons_of_mem i hj)
    rw [hrec, hi]

private theorem shifted_tent_logConcave (a : ℝ) :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Real.exp (a - |t 0 - a|)
    (∀ t, 0 < g t) ∧
      ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) ∧
      Integrable g volume ∧
      (∫ t, g t) = 2 * Real.exp a := by
  intro g
  refine ⟨fun t ↦ Real.exp_pos _, ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩, ?_, ?_⟩
  · simp only [g, Real.log_exp, smul_eq_mul]
    have hlin : (u • x + v • y) 0 - a = u * (x 0 - a) + v * (y 0 - a) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc u * x 0 + v * y 0 - a
          = u * x 0 + v * y 0 - (u + v) * a := by rw [huv, one_mul]
        _ = u * (x 0 - a) + v * (y 0 - a) := by ring
    have habs : |(u • x + v • y) 0 - a| ≤ u * |x 0 - a| + v * |y 0 - a| := by
      rw [hlin]
      calc |u * (x 0 - a) + v * (y 0 - a)|
          ≤ |u * (x 0 - a)| + |v * (y 0 - a)| := abs_add_le _ _
        _ = |u| * |x 0 - a| + |v| * |y 0 - a| := by simp [abs_mul]
        _ = u * |x 0 - a| + v * |y 0 - a| := by rw [abs_of_nonneg hu, abs_of_nonneg hv]
    have hsum_a : a = u * a + v * a := by
      calc a = (u + v) * a := by rw [huv, one_mul]
        _ = u * a + v * a := by ring
    linarith
  · have hmp : MeasurePreserving realToFinOneEquiv volume volume :=
      realToFinOneEquiv.measurePreserving
    have hemb : MeasurableEmbedding (realToFinOneEquiv.toHomeomorph.toMeasurableEquiv) :=
      realToFinOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hmp.integrable_comp_emb hemb]
    have heq : (g ∘ realToFinOneEquiv) = fun x : ℝ ↦ Real.exp a * Real.exp (-(1 * |x - a|)) := by
      ext x
      simp only [Function.comp_def, g, realToFinOneEquiv, one_mul, ← Real.exp_add]
      rfl
    rw [heq]
    exact ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).comp_sub_right a).const_mul _
  · have hmp : MeasurePreserving realToFinOneEquiv volume volume :=
      realToFinOneEquiv.measurePreserving
    have hemb : MeasurableEmbedding (realToFinOneEquiv.toHomeomorph.toMeasurableEquiv) :=
      realToFinOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hmp.integral_comp hemb g]
    have heq : (fun x : ℝ ↦ g (realToFinOneEquiv x)) =
        fun x : ℝ ↦ Real.exp a * Real.exp (-(1 * |x - a|)) := by
      ext x
      simp only [g, realToFinOneEquiv, one_mul, ← Real.exp_add]
      rfl
    rw [heq, integral_const_mul,
      integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 * |u|))) a,
      TauCeti.integral_exp_neg_mul_abs zero_lt_one]
    ring

/-- **Sharpness of the Gaussian-envelope hypothesis**: without a uniform Gaussian-envelope bound,
no randomized decision-tree algorithm (even with unbounded finite path cost) can approximate
$\int_{\mathbb{R}^1} g$ within relative error $1/2$ with probability at least $3/4$ across all
strictly positive, integrable, log-concave functions $g : \mathbb{R}^1 \to \mathbb{R}$. -/
theorem not_exists_logConcave_integration_without_gaussianEnvelope :
    ¬ ∃ M : PMF (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ),
      ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
        (∀ t, 0 < g t) →
        ConcaveOn ℝ Set.univ (fun t ↦ Real.log (g t)) →
        Integrable g volume →
        (3 / 4 : ℝ≥0∞) ≤
          M.toOuterMeasure {T | |T.eval g - ∫ t, g t| ≤ (1 / 2) * ∫ t, g t} := by
  rintro ⟨M, hM⟩
  have hsum : HasSum M 1 := M.hasSum_coe_one
  have h78 : (7 / 8 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have hev : ∀ᶠ F : Finset (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ) in atTop,
      (7 / 8 : ℝ≥0∞) < ∑ T ∈ F, M T :=
    hsum.eventually (lt_mem_nhds h78)
  rcases hev.exists with ⟨F, hF⟩
  let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Real.exp (t 0)
  let pts : List (EuclideanSpace ℝ (Fin 1)) :=
    F.toList.flatMap fun T ↦ visitedQueries T h₀
  let Bmax : ℝ := (pts.map fun u ↦ |u 0|).sum
  have hB_bound : ∀ T ∈ F, ∀ u ∈ visitedQueries T h₀, u 0 ≤ Bmax := by
    intro T hT u hu
    have hmem : u ∈ pts :=
      List.mem_flatMap.mpr ⟨T, Finset.mem_toList.mpr hT, hu⟩
    have hmem_abs : |u 0| ∈ pts.map (fun w ↦ |w 0|) := List.mem_map_of_mem hmem
    have hle_sum : |u 0| ≤ Bmax :=
      List.single_le_sum (fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨w, _, rfl⟩
        exact abs_nonneg _) _ hmem_abs
    exact (le_abs_self (u 0)).trans hle_sum
  let a₁ : ℝ := Bmax + 1
  let a₂ : ℝ := Bmax + 4
  let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Real.exp (a₁ - |t 0 - a₁|)
  let g₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Real.exp (a₂ - |t 0 - a₂|)
  obtain ⟨hg₁_pos, hg₁_conc, hg₁_int, hg₁_val⟩ := shifted_tent_logConcave a₁
  obtain ⟨hg₂_pos, hg₂_conc, hg₂_int, hg₂_val⟩ := shifted_tent_logConcave a₂
  let A₁ : Set (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ) :=
    {T | |T.eval g₁ - ∫ t, g₁ t| ≤ (1 / 2) * ∫ t, g₁ t}
  let A₂ : Set (QueryComplexity.DTree (EuclideanSpace ℝ (Fin 1)) ℝ ℝ) :=
    {T | |T.eval g₂ - ∫ t, g₂ t| ≤ (1 / 2) * ∫ t, g₂ t}
  have hP₁ : (3 / 4 : ℝ≥0∞) ≤ M.toOuterMeasure A₁ := hM g₁ hg₁_pos hg₁_conc hg₁_int
  have hP₂ : (3 / 4 : ℝ≥0∞) ≤ M.toOuterMeasure A₂ := hM g₂ hg₂_pos hg₂_conc hg₂_int
  have hdisj_on_F : ∀ T ∈ F, ¬ (T ∈ A₁ ∧ T ∈ A₂) := by
    intro T hT ⟨hT₁, hT₂⟩
    have hev₁ : T.eval h₀ = T.eval g₁ := by
      refine eval_eq_of_eq_on_visitedQueries T fun u hu ↦ ?_
      have huB : u 0 ≤ Bmax := hB_bound T hT u hu
      have hu_lt : u 0 - a₁ ≤ 0 := by dsimp only [a₁]; linarith
      simp only [h₀, g₁, abs_of_nonpos hu_lt]
      ring_nf
    have hev₂ : T.eval h₀ = T.eval g₂ := by
      refine eval_eq_of_eq_on_visitedQueries T fun u hu ↦ ?_
      have huB : u 0 ≤ Bmax := hB_bound T hT u hu
      have hu_lt : u 0 - a₂ ≤ 0 := by dsimp only [a₂]; linarith
      simp only [h₀, g₂, abs_of_nonpos hu_lt]
      ring_nf
    simp only [A₁, A₂, Set.mem_ofPred_eq, ← hev₁, ← hev₂] at hT₁ hT₂
    rw [hg₁_val] at hT₁
    rw [hg₂_val] at hT₂
    have hv_upper : T.eval h₀ ≤ 3 * Real.exp a₁ := by linarith [(abs_le.mp hT₁).2]
    have hv_lower : Real.exp a₂ ≤ T.eval h₀ := by linarith [(abs_le.mp hT₂).1]
    have hexp3 : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    have hexp_gap : 4 * Real.exp a₁ ≤ Real.exp a₂ := by
      have ha_eq : a₂ = 3 + a₁ := by dsimp only [a₁, a₂]; ring
      rw [ha_eq, Real.exp_add 3 a₁]
      exact mul_le_mul_of_nonneg_right hexp3 (Real.exp_pos a₁).le
    linarith [Real.exp_pos a₁]
  have hpt : ∀ T,
      A₁.indicator M T + A₂.indicator M T + 2 * (F : Set _).indicator M T ≤ 3 * M T := by
    intro T
    by_cases hTF : T ∈ F
    · have hindF : (F : Set _).indicator M T = M T := Set.indicator_of_mem hTF M
      rw [hindF]
      by_cases hT1 : T ∈ A₁
      · have hT2 : T ∉ A₂ := fun h2 ↦ hdisj_on_F T hTF ⟨hT1, h2⟩
        rw [Set.indicator_of_mem hT1, Set.indicator_of_notMem hT2, add_zero]
        have h13 : (1 : ℝ≥0∞) + 2 = 3 := by norm_num
        exact le_of_eq <| by
          calc M T + 2 * M T = (1 + 2) * M T := by ring
            _ = 3 * M T := by rw [h13]
      · rw [Set.indicator_of_notMem hT1, zero_add]
        have hle : A₂.indicator M T ≤ M T := Set.indicator_le_self A₂ M T
        calc A₂.indicator M T + 2 * M T
            ≤ M T + 2 * M T := add_le_add_left hle _
          _ = (1 + 2) * M T := by ring
          _ = 3 * M T := by norm_num
    · have hindF : (F : Set _).indicator M T = 0 := Set.indicator_of_notMem hTF M
      rw [hindF, mul_zero, add_zero]
      have h1 : A₁.indicator M T ≤ M T := Set.indicator_le_self A₁ M T
      have h2 : A₂.indicator M T ≤ M T := Set.indicator_le_self A₂ M T
      calc A₁.indicator M T + A₂.indicator M T
          ≤ M T + M T := add_le_add h1 h2
        _ = 2 * M T := (two_mul (M T)).symm
        _ ≤ 3 * M T := mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have htsum_le :
      M.toOuterMeasure A₁ + M.toOuterMeasure A₂ + 2 * (∑ T ∈ F, M T) ≤ 3 := by
    have hF_eq : (∑ T ∈ F, M T) = ∑' T, (F : Set _).indicator M T := by
      rw [← PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, hF_eq, ← ENNReal.tsum_mul_left,
      ← (CompleteLattice.summable (f := A₁.indicator M)).tsum_add CompleteLattice.summable,
      ← (CompleteLattice.summable (f := fun T ↦ A₁.indicator M T + A₂.indicator M T)).tsum_add
        CompleteLattice.summable]
    calc (∑' T, (A₁.indicator M T + A₂.indicator M T + 2 * (F : Set _).indicator M T))
        ≤ ∑' T, 3 * M T := tsum_le_tsum hpt
      _ = 3 * ∑' T, M T := ENNReal.tsum_mul_left
      _ = 3 := by rw [M.tsum_coe, mul_one]
  have hlow_sum :
      (13 / 4 : ℝ≥0∞) ≤ M.toOuterMeasure A₁ + M.toOuterMeasure A₂ + 2 * (∑ T ∈ F, M T) := by
    have h13 : (3 / 4 : ℝ≥0∞) + 3 / 4 + 2 * (7 / 8) = 13 / 4 := by
      rw [← ENNReal.coe_ofNat 3, ← ENNReal.coe_ofNat 4, ← ENNReal.coe_ofNat 2,
        ← ENNReal.coe_ofNat 7, ← ENNReal.coe_ofNat 8, ← ENNReal.coe_ofNat 13,
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_div (by norm_num),
        ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_mul, ← ENNReal.coe_add,
        ← ENNReal.coe_add]
      congr 1
      norm_num
    rw [← h13]
    gcongr
  have h13_le_3 : (13 / 4 : ℝ≥0∞) ≤ 3 := hlow_sum.trans htsum_le
  have hfalse : ¬ ((13 / 4 : ℝ≥0∞) ≤ 3) := by
    rw [ENNReal.div_le_iff_le_mul (by norm_num) (by norm_num)]
    norm_num
  exact hfalse h13_le_3

end Sharpness

end MeasureTheory

end
