module

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Tilted

import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Probability.Moments.Tilted.Basic
import TauCeti.Probability.Moments.Tilted.SampleMean

/-!
# Natural Exponential Families, Bregman Divergence, and Kullback–Leibler Curvature

This module develops the information-geometric and quadratic-mean regularity theory of natural
exponential families $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ associated to a real statistic
$X : \Omega \to \mathbb{R}$ and a nonzero base measure $\mu$ on $\Omega$:

- **Bregman representation of Kullback–Leibler divergence**: on the open natural parameter domain
  `interior (ProbabilityTheory.integrableExpSet X μ)`, the tilted laws are mutually absolutely
  continuous probability measures, their Kullback–Leibler divergence is finite and equals the
  Bregman divergence of the cumulant-generating function `ProbabilityTheory.cgf X μ`, and the
  symmetrized Jeffreys divergence equals $(\theta_2 - \theta_1)(\psi'(\theta_2) - \psi'(\theta_1))$.
- **Quadratic-mean regularity, Fisher information, and Cramér–Rao efficiency**: at every interior
  parameter $\theta_0$, the family $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ admits parametric
  score `tiltedScore X μ hθ₀` representing $X - \psi'(\theta_0) \in L^2_0(P_{\theta_0})$, its Fisher
  information equals $\mathrm{Var}_{P_{\theta_0}}(X) = \psi''(\theta_0) < \infty$, and $X$ attains
  exact Cramér–Rao equality as an estimator of the mean parameter $\eta(\theta) = \psi'(\theta)$.
- **Infinitesimal Kullback–Leibler curvature**: both the forward and reverse normalized
  Kullback–Leibler divergences $2 h^{-2} D_{\mathrm{KL}}(P_{\theta_0} \Vert P_{\theta_0 + h})$ and
  $2 h^{-2} D_{\mathrm{KL}}(P_{\theta_0 + h} \Vert P_{\theta_0})$ converge to $I_P(\theta_0)$ as
  $h \to 0$ ($h \neq 0$), in both $\mathbb{R}$ and $\mathbb{R}_{\ge 0}^\infty$.
- **Separation witnesses**: explicit `Bool` natural exponential families separating the logistic
  Bernoulli model with `0 < fisherInfo < ∞` from the constant-statistic model with `fisherInfo = 0`.

## Main declarations

- `InformationTheory.klDiv_tilted_mul`, `InformationTheory.toReal_klDiv_tilted_mul`: Bregman
  representation of Kullback–Leibler divergence between exponentially tilted measures.
- `InformationTheory.klDiv_add_symm_tilted_mul`,
  `InformationTheory.toReal_klDiv_add_symm_tilted_mul`: symmetrized Jeffreys divergence identity.
- `InformationTheory.tiltedScore`, `InformationTheory.hasScoreAt_tilted_mul`: centered sufficient
  statistic score and quadratic-mean differentiability of
  $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$.
- `InformationTheory.fisherInfo_tilted_mul_eq_ofReal_variance`,
  `InformationTheory.fisherInfo_tilted_mul_eq_ofReal_iteratedDeriv_two_cgf`,
  `InformationTheory.sq_deriv_deriv_cgf_eq_variance_mul_toReal_fisherInfo`: Fisher information
  variance/cumulant identities and Cramér–Rao efficiency of $X$ for the mean parameter.
- `InformationTheory.tendsto_two_mul_toReal_klDiv_tilted_mul_div_sq`,
  `InformationTheory.tendsto_two_mul_toReal_klDiv_tilted_mul_rev_div_sq`,
  `InformationTheory.tendsto_two_mul_klDiv_tilted_mul_div_sq`,
  `InformationTheory.tendsto_two_mul_klDiv_tilted_mul_rev_div_sq`: forward and reverse second-order
  Kullback–Leibler curvature limits.

## References

* Anthony C. Davison, Nancy Reid, *The Tangent Exponential Model*, arXiv:2106.10496 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace InformationTheory

section BregmanKL

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma tilted_tilted_mul {θ₁ : ℝ} (hθ₁ : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ)
    (δ : ℝ) :
    (μ.tilted (θ₁ * X ·)).tilted (δ * X ·) = μ.tilted ((θ₁ + δ) * X ·) := by
  rw [tilted_tilted hθ₁]
  congr with ω
  simp [add_mul]

private lemma integrable_exp_sub_tilted_mul {θ₁ θ₂ : ℝ}
    (hθ₁ : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ)
    (hθ₂ : Integrable (fun ω ↦ Real.exp (θ₂ * X ω)) μ) :
    Integrable (fun ω ↦ Real.exp ((θ₂ - θ₁) * X ω)) (μ.tilted (θ₁ * X ·)) := by
  rw [integrable_tilted_iff hθ₁]
  refine hθ₂.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ← Real.exp_add]
  congr 1
  ring

/-- For a nonzero measure $\mu$ and $\theta$ in the interior of the exponential-integrability domain
of $X$, the tilted measure $\mu.\mathrm{tilted}(\theta X)$ is a probability measure. -/
theorem isProbabilityMeasure_tilted_mul [NeZero μ] {θ : ℝ}
    (hθ : θ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    IsProbabilityMeasure (μ.tilted (θ * X ·)) :=
  isProbabilityMeasure_tilted (interior_subset hθ)

/-- For any $\theta_1 \in \mathbb{R}$ and any $\theta_2$ in the exponential-integrability domain of
$X$ under $\mu$, $\mu.\mathrm{tilted}(\theta_1 X)$ is absolutely continuous with respect to
$\mu.\mathrm{tilted}(\theta_2 X)$. -/
theorem tilted_mul_absolutelyContinuous (θ₁ : ℝ) {θ₂ : ℝ}
    (hθ₂ : θ₂ ∈ ProbabilityTheory.integrableExpSet X μ) :
    μ.tilted (θ₁ * X ·) ≪ μ.tilted (θ₂ * X ·) :=
  (tilted_absolutelyContinuous μ (θ₁ * X ·)).trans (absolutelyContinuous_tilted hθ₂)

/-- Any two exponentially tilted measures at interior natural parameters $\theta_1, \theta_2$ are
mutually absolutely continuous. -/
theorem tilted_mul_absolutelyContinuous_and_symm {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    μ.tilted (θ₁ * X ·) ≪ μ.tilted (θ₂ * X ·) ∧ μ.tilted (θ₂ * X ·) ≪ μ.tilted (θ₁ * X ·) :=
  ⟨tilted_mul_absolutelyContinuous θ₁ (interior_subset hθ₂),
    tilted_mul_absolutelyContinuous θ₂ (interior_subset hθ₁)⟩

private lemma klDiv_tilted_mul_aux [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : Integrable (fun ω ↦ Real.exp (θ₂ * X ω)) μ) :
    let P₁ := μ.tilted (θ₁ * X ·)
    let P₂ := μ.tilted (θ₂ * X ·)
    P₁ ≪ P₂ ∧ Integrable (llr P₁ P₂) P₁ ∧
      ∫ ω, llr P₁ P₂ ω ∂P₁ =
        ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ -
          (θ₂ - θ₁) * deriv (ProbabilityTheory.cgf X μ) θ₁ := by
  dsimp only
  set P₁ := μ.tilted (θ₁ * X ·)
  set P₂ := μ.tilted (θ₂ * X ·)
  have hθ₁_int : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ := interior_subset hθ₁
  have hP₁_prob : IsProbabilityMeasure P₁ := isProbabilityMeasure_tilted hθ₁_int
  have hP₁₂_eq : P₁.tilted ((θ₂ - θ₁) * X ·) = P₂ := by
    rw [tilted_tilted_mul hθ₁_int (θ₂ - θ₁), add_sub_cancel]
  have hX_int : Integrable (fun ω ↦ (θ₂ - θ₁) * X ω) P₁ :=
    ((ProbabilityTheory.memLp_tilted_mul hθ₁ 1).integrable le_rfl).const_mul (θ₂ - θ₁)
  have hexp_P₁ : Integrable (fun ω ↦ Real.exp ((θ₂ - θ₁) * X ω)) P₁ :=
    integrable_exp_sub_tilted_mul hθ₁_int hθ₂
  have hllr_self : Integrable (llr P₁ P₁) P₁ :=
    (integrable_congr (llr_self P₁)).mpr (integrable_zero _ _ P₁)
  have hllr_int : Integrable (llr P₁ P₂) P₁ := by
    rw [← hP₁₂_eq]
    exact integrable_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hllr_self hexp_P₁
  have hlog_eq : Real.log (∫ ω, Real.exp ((θ₂ - θ₁) * X ω) ∂P₁) =
      ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ := by
    change ProbabilityTheory.cgf X P₁ (θ₂ - θ₁) = _
    have hsum_int : Integrable (fun ω ↦ Real.exp ((θ₁ + (θ₂ - θ₁)) * X ω)) μ := by
      simpa only [add_sub_cancel] using hθ₂
    rw [TauCeti.cgf_tilted_mul hθ₁_int hsum_int, add_sub_cancel]
  have hint_eq : ∫ ω, llr P₁ P₂ ω ∂P₁ =
      ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ -
        (θ₂ - θ₁) * deriv (ProbabilityTheory.cgf X μ) θ₁ := by
    rw [← hP₁₂_eq,
      integral_llr_tilted_right Measure.AbsolutelyContinuous.rfl hX_int hexp_P₁ hllr_self,
      integral_congr_ae (llr_self P₁), integral_const_mul,
      ProbabilityTheory.integral_tilted_mul_self hθ₁, hlog_eq]
    simp only [Pi.zero_apply, integral_zero]
    ring
  exact ⟨tilted_mul_absolutelyContinuous θ₁ hθ₂, hllr_int, hint_eq⟩

/-- **Bregman representation of Kullback–Leibler divergence** (`ℝ≥0∞` form): for a nonzero measure
$\mu$ and $\theta_1, \theta_2$ in the interior of the exponential-integrability domain of $X$,
$D_{\mathrm{KL}}(\mu.\mathrm{tilted}(\theta_1 X) \Vert \mu.\mathrm{tilted}(\theta_2 X)) =
\mathrm{ofReal}(\psi(\theta_2) - \psi(\theta_1) - (\theta_2 - \theta_1)\psi'(\theta_1))$. -/
theorem klDiv_tilted_mul [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) =
      ENNReal.ofReal (ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ -
        (θ₂ - θ₁) * deriv (ProbabilityTheory.cgf X μ) θ₁) := by
  have hP₁ : IsProbabilityMeasure (μ.tilted (θ₁ * X ·)) := isProbabilityMeasure_tilted_mul hθ₁
  have hP₂ : IsProbabilityMeasure (μ.tilted (θ₂ * X ·)) := isProbabilityMeasure_tilted_mul hθ₂
  obtain ⟨hac, hint, heq⟩ := klDiv_tilted_mul_aux hθ₁ (interior_subset hθ₂)
  rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right, heq]

/-- For a nonzero measure $\mu$ and interior parameters $\theta_1, \theta_2$, the Kullback–Leibler
divergence between $\mu.\mathrm{tilted}(\theta_1 X)$ and $\mu.\mathrm{tilted}(\theta_2 X)$ is
not $\infty$. -/
theorem klDiv_tilted_mul_ne_top [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) ≠ ∞ := by
  rw [klDiv_tilted_mul hθ₁ hθ₂]
  exact ENNReal.ofReal_ne_top

/-- For a nonzero measure $\mu$ and interior parameters $\theta_1, \theta_2$, the Kullback–Leibler
divergence between $\mu.\mathrm{tilted}(\theta_1 X)$ and $\mu.\mathrm{tilted}(\theta_2 X)$ is
strictly less than $\infty$. -/
theorem klDiv_tilted_mul_lt_top [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) < ∞ :=
  (klDiv_tilted_mul_ne_top hθ₁ hθ₂).lt_top

/-- **Bregman representation of Kullback–Leibler divergence** (`ℝ` form): for a nonzero measure
$\mu$ and $\theta_1, \theta_2$ in the interior of the exponential-integrability domain of $X$,
$(D_{\mathrm{KL}}(P_{\theta_1} \Vert P_{\theta_2})).\mathrm{toReal}
= \psi(\theta_2) - \psi(\theta_1) - (\theta_2 - \theta_1)\psi'(\theta_1)$. -/
theorem toReal_klDiv_tilted_mul [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·))).toReal =
      ProbabilityTheory.cgf X μ θ₂ - ProbabilityTheory.cgf X μ θ₁ -
        (θ₂ - θ₁) * deriv (ProbabilityTheory.cgf X μ) θ₁ := by
  have hP₁ : IsProbabilityMeasure (μ.tilted (θ₁ * X ·)) := isProbabilityMeasure_tilted_mul hθ₁
  have hP₂ : IsProbabilityMeasure (μ.tilted (θ₂ * X ·)) := isProbabilityMeasure_tilted_mul hθ₂
  obtain ⟨hac, hint, heq⟩ := klDiv_tilted_mul_aux hθ₁ (interior_subset hθ₂)
  rw [toReal_klDiv hac hint, probReal_univ, probReal_univ, add_sub_cancel_right, heq]

/-- **Symmetrized Jeffreys divergence identity** (`ℝ` form) for natural exponential families:
$D_{\mathrm{KL}}(P_{\theta_1} \Vert P_{\theta_2}) + D_{\mathrm{KL}}(P_{\theta_2} \Vert P_{\theta_1})
= (\theta_2 - \theta_1)(\psi'(\theta_2) - \psi'(\theta_1))$. -/
theorem toReal_klDiv_add_symm_tilted_mul [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·))).toReal +
        (klDiv (μ.tilted (θ₂ * X ·)) (μ.tilted (θ₁ * X ·))).toReal =
      (θ₂ - θ₁) * (deriv (ProbabilityTheory.cgf X μ) θ₂ -
        deriv (ProbabilityTheory.cgf X μ) θ₁) := by
  rw [toReal_klDiv_tilted_mul hθ₁ hθ₂, toReal_klDiv_tilted_mul hθ₂ hθ₁]
  ring

/-- **Symmetrized Jeffreys divergence identity** (`ℝ≥0∞` form) for natural exponential families. -/
theorem klDiv_add_symm_tilted_mul [NeZero μ] {θ₁ θ₂ : ℝ}
    (hθ₁ : θ₁ ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (hθ₂ : θ₂ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    klDiv (μ.tilted (θ₁ * X ·)) (μ.tilted (θ₂ * X ·)) +
        klDiv (μ.tilted (θ₂ * X ·)) (μ.tilted (θ₁ * X ·)) =
      ENNReal.ofReal ((θ₂ - θ₁) * (deriv (ProbabilityTheory.cgf X μ) θ₂ -
        deriv (ProbabilityTheory.cgf X μ) θ₁)) := by
  rw [← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top hθ₁ hθ₂),
    ← ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top hθ₂ hθ₁),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    toReal_klDiv_add_symm_tilted_mul hθ₁ hθ₂]

end BregmanKL

section ScoreAndFisher

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Centered sufficient statistic score $\omega \mapsto X(\omega) - \psi'(\theta_0)$ in
$L^2(\mu.\mathrm{tilted}(\theta_0 X))$ for a natural exponential family at an interior parameter
$\theta_0 \in \mathrm{int}(\Theta)$. -/
noncomputable def tiltedScore (X : Ω → ℝ) (μ : Measure Ω) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Lp ℝ 2 (μ.tilted (θ₀ * X ·)) :=
  ((ProbabilityTheory.memLp_tilted_mul hθ₀ 2).sub
    (memLp_const (deriv (ProbabilityTheory.cgf X μ) θ₀))).toLp
    (fun ω ↦ X ω - deriv (ProbabilityTheory.cgf X μ) θ₀)

/-- Definitional unfolding of `tiltedScore`. -/
lemma tiltedScore_def (X : Ω → ℝ) (μ : Measure Ω) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    tiltedScore X μ hθ₀ =
      ((ProbabilityTheory.memLp_tilted_mul hθ₀ 2).sub
        (memLp_const (deriv (ProbabilityTheory.cgf X μ) θ₀))).toLp
        (fun ω ↦ X ω - deriv (ProbabilityTheory.cgf X μ) θ₀) := by
  rfl

/-- Almost-everywhere evaluation of `tiltedScore X μ hθ₀` as
$\omega \mapsto X(\omega) - \psi'(\theta_0)$. -/
theorem tiltedScore_ae_eq {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (tiltedScore X μ hθ₀ : Ω → ℝ) =ᵐ[μ.tilted (θ₀ * X ·)]
      fun ω ↦ X ω - deriv (ProbabilityTheory.cgf X μ) θ₀ :=
  MemLp.coeFn_toLp _

/-- The centered sufficient statistic score `tiltedScore X μ hθ₀` has expectation zero under
$\mu.\mathrm{tilted}(\theta_0 X)$. -/
@[simp, grind =]
theorem integral_tiltedScore {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    ∫ ω, tiltedScore X μ hθ₀ ω ∂(μ.tilted (θ₀ * X ·)) = 0 := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  · have : IsProbabilityMeasure (μ.tilted (θ₀ * X ·)) := isProbabilityMeasure_tilted_mul hθ₀
    rw [integral_congr_ae (tiltedScore_ae_eq hθ₀),
      integral_sub ((ProbabilityTheory.memLp_tilted_mul hθ₀ 1).integrable le_rfl)
        (integrable_const _),
      ProbabilityTheory.integral_tilted_mul_self hθ₀, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]

/-- The centered sufficient statistic score `tiltedScore X μ hθ₀` belongs to the zero-mean subspace
`MeasureTheory.zeroMeanL2 (μ.tilted (θ₀ * X ·))`. -/
theorem tiltedScore_mem_zeroMeanL2 {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    tiltedScore X μ hθ₀ ∈ MeasureTheory.zeroMeanL2 (μ.tilted (θ₀ * X ·)) :=
  MeasureTheory.mem_zeroMeanL2_iff.mpr (integral_tiltedScore hθ₀)

private lemma exp_sub_one_sub_le (z : ℝ) :
    Real.exp z - 1 - z ≤ z ^ 2 * Real.exp |z| := by
  rcases le_total z 0 with hz | hz
  · let f : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t - 1 - t) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have hd' : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by convert hd using 1; ring
      exact (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub hd'
    have hf_mono : Monotone f := monotone_of_deriv_nonneg
      (fun t ↦ (hf_deriv t).differentiableAt)
      (fun t ↦ by rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp t])
    have hfz : f z ≤ f 0 := hf_mono hz
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at hfz
    have h1 : Real.exp z - 1 - z ≤ z ^ 2 / 2 := by dsimp [f] at hfz; linarith
    have hexp1 : (1 : ℝ) ≤ Real.exp |z| := Real.one_le_exp (abs_nonneg z)
    nlinarith [sq_nonneg z]
  · let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 - Real.exp (-t) - t * Real.exp (-t))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.exp (-t))) t := fun t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_id t).pow 2).div_const 2
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by convert hd using 1; ring
      have hd_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (hasDerivAt_neg t).exp using 1
        ring
      have hd_mul : HasDerivAt (fun s : ℝ ↦ s * Real.exp (-s))
          (1 * Real.exp (-t) + t * (-Real.exp (-t))) t :=
        (hasDerivAt_id t).mul hd_neg
      convert hd1.sub (((hasDerivAt_const t (1 : ℝ)).sub hd_neg).sub hd_mul) using 1
      ring
    have hg_mono : Monotone g := monotone_of_deriv_nonneg
      (fun t ↦ (hg_deriv t).differentiableAt) fun t ↦ by
        rw [(hg_deriv t).deriv]
        rcases le_total 0 t with ht | ht
        · exact mul_nonneg ht (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
        · exact mul_nonneg_of_nonpos_of_nonpos ht
            (sub_nonpos.mpr (Real.one_le_exp (neg_nonneg.mpr ht)))
    have hgz : g 0 ≤ g z := hg_mono hz
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hgz
    have h1 : 1 - Real.exp (-z) - z * Real.exp (-z) ≤ z ^ 2 / 2 := by
      dsimp [g] at hgz; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos z).le
    have h_lhs : Real.exp z * (1 - Real.exp (-z) - z * Real.exp (-z)) = Real.exp z - 1 - z := by
      have hexp_cancel : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp z * (1 - Real.exp (-z) - z * Real.exp (-z))
          = Real.exp z - Real.exp z * Real.exp (-z) - z * (Real.exp z * Real.exp (-z)) := by ring
        _ = Real.exp z - 1 - z := by rw [hexp_cancel, mul_one]
    rw [h_lhs] at hmul
    rw [abs_of_nonneg hz]
    nlinarith [sq_nonneg z, Real.exp_pos z]

private lemma pow_four_le_const_mul_exp {δ u : ℝ} (hδ : 0 < δ) (hu : 0 ≤ u) :
    u ^ 4 ≤ (4 / δ) ^ 4 * Real.exp (δ * u) := by
  have h1 : u ≤ (4 / δ) * Real.exp ((δ / 4) * u) := by
    have hle : (δ / 4) * u ≤ Real.exp ((δ / 4) * u) := by
      linarith [Real.add_one_le_exp ((δ / 4) * u)]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 / δ)
    have hcancel : (4 / δ) * ((δ / 4) * u) = u := by field_simp [hδ.ne']
    rwa [hcancel] at hmul
  calc u ^ 4
      ≤ ((4 / δ) * Real.exp ((δ / 4) * u)) ^ 4 := pow_le_pow_left₀ hu h1 4
    _ = (4 / δ) ^ 4 * (Real.exp ((δ / 4) * u)) ^ 4 := mul_pow _ _ 4
    _ = (4 / δ) ^ 4 * Real.exp (δ * u) := by
      rw [← Real.exp_natCast_mul]
      congr 2
      push_cast
      field_simp [hδ.ne']

private lemma exp_dqm_pointwise_bound {δ h b x c : ℝ} (hδ : 0 < δ) (hh0 : h ≠ 0)
    (hhδ : |h| ≤ δ / 2) (hb : |b / h| ≤ 1 / 2) :
    h⁻¹ ^ 2 * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) ^ 2 ≤
      h ^ 2 * (2 * (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1))) *
        (Real.exp (δ * x) + Real.exp (-δ * x)) + 2 * (b / h) ^ 2 := by
  set w := (x - c) / 2 + b / h
  have hz_eq : (h / 2) * (x - c) + b = h * w := by dsimp [w]; field_simp [hh0]
  have h_decomp : h⁻¹ * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) =
      (Real.exp (h * w) - 1 - h * w) / h + b / h := by
    rw [hz_eq, show (h / 2) * (x - c) = h * w - b by linarith [hz_eq]]
    field_simp [hh0]
    ring
  have h_lhs_eq : h⁻¹ ^ 2 * (Real.exp ((h / 2) * (x - c) + b) - 1 - (h / 2) * (x - c)) ^ 2 =
      ((Real.exp (h * w) - 1 - h * w) / h + b / h) ^ 2 := by
    rw [← mul_pow, h_decomp]
  rw [h_lhs_eq]
  have h_young : ((Real.exp (h * w) - 1 - h * w) / h + b / h) ^ 2 ≤
      2 * ((Real.exp (h * w) - 1 - h * w) / h) ^ 2 + 2 * (b / h) ^ 2 := by
    nlinarith [sq_nonneg ((Real.exp (h * w) - 1 - h * w) / h - b / h)]
  have h_pos_h : 0 < |h| := abs_pos.mpr hh0
  have h_rem_abs : |(Real.exp (h * w) - 1 - h * w) / h| ≤
      |h| * |w| ^ 2 * Real.exp (|h| * |w|) := by
    rw [abs_div, abs_of_nonneg (by linarith [Real.add_one_le_exp (h * w)]),
      div_le_iff₀ h_pos_h]
    calc Real.exp (h * w) - 1 - h * w
        ≤ (h * w) ^ 2 * Real.exp |h * w| := exp_sub_one_sub_le (h * w)
      _ = |h| * |w| ^ 2 * Real.exp (|h| * |w|) * |h| := by
        rw [abs_mul, mul_pow, ← sq_abs h, ← sq_abs w]
        ring
  have h_rem_sq : ((Real.exp (h * w) - 1 - h * w) / h) ^ 2 ≤
      h ^ 2 * (|w| ^ 4 * Real.exp (2 * |h| * |w|)) := by
    rw [← sq_abs ((Real.exp (h * w) - 1 - h * w) / h)]
    calc |(Real.exp (h * w) - 1 - h * w) / h| ^ 2
        ≤ (|h| * |w| ^ 2 * Real.exp (|h| * |w|)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_rem_abs 2
      _ = h ^ 2 * (|w| ^ 4 * Real.exp (2 * |h| * |w|)) := by
        rw [mul_pow, mul_pow, sq_abs, ← pow_mul, ← Real.exp_natCast_mul]
        ring_nf
  have hw_exp_le : |w| ^ 4 * Real.exp (2 * |h| * |w|) ≤
      (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := by
    have h4 := pow_four_le_const_mul_exp hδ (abs_nonneg w)
    have hexp_le : Real.exp (2 * |h| * |w|) ≤ Real.exp (δ * |w|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg w))
    calc |w| ^ 4 * Real.exp (2 * |h| * |w|)
        ≤ ((4 / δ) ^ 4 * Real.exp (δ * |w|)) * Real.exp (δ * |w|) :=
          mul_le_mul h4 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  have h2w : 2 * |w| ≤ |x| + (|c| + 1) := by
    have htri1 : |w| ≤ |x - c| / 2 + |b / h| := by
      simpa only [abs_div, Nat.abs_ofNat] using abs_add_le ((x - c) / 2) (b / h)
    have htri2 : |x - c| ≤ |x| + |c| := abs_sub _ _
    linarith
  have hexp_w : Real.exp (2 * δ * |w|) ≤
      Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
    have hlin : 2 * δ * |w| ≤ δ * (|c| + 1) + δ * |x| := by nlinarith
    have habs_exp : Real.exp (δ * |x|) ≤ Real.exp (δ * x) + Real.exp (-δ * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.exp_pos (-δ * x)]
      · rw [abs_of_nonpos hx, mul_neg, neg_mul]
        linarith [Real.exp_pos (δ * x)]
    calc Real.exp (2 * δ * |w|)
        ≤ Real.exp (δ * (|c| + 1) + δ * |x|) := Real.exp_le_exp.mpr hlin
      _ = Real.exp (δ * (|c| + 1)) * Real.exp (δ * |x|) := Real.exp_add _ _
      _ ≤ Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) :=
          mul_le_mul_of_nonneg_left habs_exp (Real.exp_pos _).le
  have h_prod : |w| ^ 4 * Real.exp (2 * |h| * |w|) ≤
      (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
    calc |w| ^ 4 * Real.exp (2 * |h| * |w|)
        ≤ (4 / δ) ^ 4 * Real.exp (2 * δ * |w|) := hw_exp_le
      _ ≤ (4 / δ) ^ 4 * (Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x))) :=
          mul_le_mul_of_nonneg_left hexp_w (by positivity)
      _ = (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1)) * (Real.exp (δ * x) + Real.exp (-δ * x)) := by
          ring
  have h_final := mul_le_mul_of_nonneg_left (h_rem_sq.trans
    (mul_le_mul_of_nonneg_left h_prod (sq_nonneg h))) zero_le_two
  linarith

/-- **Quadratic-mean differentiability of natural exponential families**: for a nonzero measure
$\mu$ and $\theta_0$ in the interior of the exponential-integrability domain of $X$, the family
$\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ admits parametric score `tiltedScore X μ hθ₀` at
$\theta_0$. -/
theorem hasScoreAt_tilted_mul [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    HasScoreAt (fun θ ↦ μ.tilted (θ * X ·)) θ₀ (tiltedScore X μ hθ₀) := by
  let P₀ := μ.tilted (θ₀ * X ·)
  have hθ₀_int : Integrable (fun ω ↦ Real.exp (θ₀ * X ω)) μ := interior_subset hθ₀
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_tilted hθ₀_int
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmem_of_abs : ∀ t : ℝ, |t| ≤ 2 * δ →
      θ₀ + t ∈ interior (ProbabilityTheory.integrableExpSet X μ) := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    dsimp [δ] at ht
    linarith
  have h_nhds_int : ∀ᶠ h in 𝓝 (0 : ℝ),
      θ₀ + h ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hmem_of_abs h (by linarith)
  refine ⟨hP₀, h_nhds_int.mono fun h hh ↦ isProbabilityMeasure_tilted_mul hh, ?_⟩
  set ψ := ProbabilityTheory.cgf X μ
  set c := deriv ψ θ₀
  let b : ℝ → ℝ := fun h ↦ -(ψ (θ₀ + h) - ψ θ₀ - h * c) / 2
  have hb_lim : Tendsto (fun h : ℝ ↦ b h / h) (𝓝[≠] 0) (𝓝 0) := by
    have hpsi_d : HasDerivAt ψ c θ₀ :=
      (ProbabilityTheory.analyticAt_cgf hθ₀).differentiableAt.hasDerivAt
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (ψ (θ₀ + h) - ψ θ₀)) (𝓝[≠] 0) (𝓝 c) := by
      simpa only [smul_eq_mul] using hpsi_d.tendsto_slope_zero
    have hsub : Tendsto (fun h : ℝ ↦ -(h⁻¹ * (ψ (θ₀ + h) - ψ θ₀) - c) / 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self, neg_zero, zero_div] using
        ((hsl.sub (tendsto_const_nhds (x := c))).neg).div_const 2
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := hh
    dsimp [b]
    field_simp [hh0]
  have h_exp_pos : Integrable (fun ω ↦ Real.exp (δ * X ω)) P₀ := by
    simpa only [add_sub_cancel_left] using integrable_exp_sub_tilted_mul hθ₀_int
      (interior_subset (hmem_of_abs δ (by rw [abs_of_pos hδ]; linarith)))
  have h_exp_neg : Integrable (fun ω ↦ Real.exp (-δ * X ω)) P₀ := by
    simpa only [add_sub_cancel_left] using integrable_exp_sub_tilted_mul hθ₀_int
      (interior_subset (hmem_of_abs (-δ) (by rw [abs_neg, abs_of_pos hδ]; linarith)))
  let G : Ω → ℝ := fun ω ↦ Real.exp (δ * X ω) + Real.exp (-δ * X ω)
  have hG_int : Integrable G P₀ := h_exp_pos.add h_exp_neg
  let K : ℝ := 2 * (4 / δ) ^ 4 * Real.exp (δ * (|c| + 1))
  have hupper_lim : Tendsto
      (fun h : ℝ ↦ h ^ 2 * K * (∫ ω, G ω ∂P₀) + 2 * (b h / h) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hh2 : Tendsto (fun h : ℝ ↦ h ^ 2 * K * (∫ ω, G ω ∂P₀)) (𝓝[≠] 0) (𝓝 0) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow two_ne_zero, zero_mul] using
        ((hid.pow 2).mul_const K).mul_const (∫ ω, G ω ∂P₀)
    have hb2 : Tendsto (fun h : ℝ ↦ 2 * (b h / h) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using (hb_lim.pow 2).const_mul 2
    simpa only [add_zero] using hh2.add hb2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  have hh_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ δ / 2 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.le
  have hb_small : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |b h / h| ≤ 1 / 2 := by
    have hball_half : Metric.ball (0 : ℝ) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [hb_lim.eventually hball_half] with h hh
    change dist (b h / h) 0 < 1 / 2 at hh
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    exact hh.le
  filter_upwards [hh_small, hb_small, self_mem_nhdsWithin] with h hhδ hbh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  have hh_mem : θ₀ + h ∈ interior (ProbabilityTheory.integrableExpSet X μ) :=
    hmem_of_abs h (by linarith)
  have hPh_prob : IsProbabilityMeasure (μ.tilted ((θ₀ + h) * X ·)) :=
    isProbabilityMeasure_tilted_mul hh_mem
  have hPh_eq : μ.tilted ((θ₀ + h) * X ·) = P₀.tilted (h * X ·) :=
    (tilted_tilted_mul hθ₀_int h).symm
  have hPh_ac : μ.tilted ((θ₀ + h) * X ·) ≪ P₀ := by
    rw [hPh_eq]
    exact tilted_absolutelyContinuous P₀ (h * X ·)
  have hX_meas : AEMeasurable (fun ω ↦ h * X ω) P₀ :=
    (ProbabilityTheory.memLp_tilted_mul hθ₀ 1).aemeasurable.const_mul h
  have hmgf_P₀ : ∫ z, Real.exp (h * X z) ∂P₀ = Real.exp (ψ (θ₀ + h) - ψ θ₀) := by
    have hexp_h : Integrable (fun ω ↦ Real.exp (h * X ω)) P₀ := by
      simpa only [add_sub_cancel_left] using
        integrable_exp_sub_tilted_mul hθ₀_int (interior_subset hh_mem)
    calc ∫ z, Real.exp (h * X z) ∂P₀
        = ProbabilityTheory.mgf X P₀ h := rfl
      _ = Real.exp (ProbabilityTheory.cgf X P₀ h) := (ProbabilityTheory.exp_cgf hexp_h).symm
      _ = Real.exp (ψ (θ₀ + h) - ψ θ₀) := by
          rw [TauCeti.cgf_tilted_mul hθ₀_int (interior_subset hh_mem)]
  let f_dqm : Ω → ℝ := fun ω ↦
    (√(((μ.tilted ((θ₀ + h) * X ·)).rnDeriv P₀ ω).toReal) - √((P₀.rnDeriv P₀ ω).toReal) -
      (h / 2) * tiltedScore X μ hθ₀ ω * √((P₀.rnDeriv P₀ ω).toReal)) ^ 2
  have h_pt_ae : ∀ᵐ ω ∂P₀, h⁻¹ ^ 2 * f_dqm ω ≤ h ^ 2 * K * G ω + 2 * (b h / h) ^ 2 := by
    have hrn_h : (μ.tilted ((θ₀ + h) * X ·)).rnDeriv P₀ =ᵐ[P₀]
        fun ω ↦ ENNReal.ofReal (Real.exp (h * X ω) / ∫ z, Real.exp (h * X z) ∂P₀) := by
      rw [hPh_eq]
      exact rnDeriv_tilted_left_self hX_meas
    filter_upwards [hrn_h, Measure.rnDeriv_self P₀, tiltedScore_ae_eq hθ₀] with ω hrn1 hrn0 huω
    dsimp only [f_dqm, G, K]
    rw [hrn1, hrn0, hmgf_P₀, huω, ENNReal.toReal_one, Real.sqrt_one, mul_one,
      ENNReal.toReal_ofReal (by positivity), ← Real.exp_sub]
    have hsqrt_exp : √(Real.exp (h * X ω - (ψ (θ₀ + h) - ψ θ₀))) =
        Real.exp ((h / 2) * (X ω - c) + b h) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      congr 1
      dsimp [b]
      ring
    rw [hsqrt_exp]
    exact exp_dqm_pointwise_bound hδ hh0 hhδ hbh
  have h_dom : Integrable (fun ω ↦ h ^ 2 * K * G ω + 2 * (b h / h) ^ 2) P₀ :=
    (hG_int.const_mul (h ^ 2 * K)).add (integrable_const _)
  have h_scaled_int : Integrable (fun ω ↦ h⁻¹ ^ 2 * f_dqm ω) P₀ := by
    have hm1 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv (μ.tilted ((θ₀ + h) * X ·)) P₀).ennreal_toReal
    have hm0 := Real.continuous_sqrt.measurable.comp
      (Measure.measurable_rnDeriv P₀ P₀).ennreal_toReal
    have h_meas : AEStronglyMeasurable (fun ω ↦ h⁻¹ ^ 2 * f_dqm ω) P₀ :=
      (measurable_const.mul (((hm1.sub hm0).sub
        ((measurable_const.mul (tiltedScore X μ hθ₀).val.measurable).mul hm0)).pow_const 2)
        ).aestronglyMeasurable
    exact h_dom.mono' h_meas (h_pt_ae.mono fun ω hω ↦
      (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_le hω)
  have hint_le := integral_mono_ae h_scaled_int h_dom h_pt_ae
  rw [integral_const_mul,
    ← MeasureTheory.dqmRemainderSq_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl hPh_ac h
      (tiltedScore X μ hθ₀),
    integral_add (hG_int.const_mul (h ^ 2 * K)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
  exact hint_le

/-- At every interior parameter $\theta_0$ of a nonzero base measure $\mu$, the Fisher information
of $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ is not $\infty$. -/
theorem fisherInfo_tilted_mul_ne_top [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ ≠ ∞ :=
  (hasScoreAt_tilted_mul hθ₀).fisherInfo_ne_top

/-- At every interior parameter $\theta_0$ of a nonzero base measure $\mu$, the Fisher information
of $\theta \mapsto \mu.\mathrm{tilted}(\theta X)$ is strictly less than $\infty$. -/
theorem fisherInfo_tilted_mul_lt_top [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ < ∞ :=
  (hasScoreAt_tilted_mul hθ₀).fisherInfo_lt_top

/-- **Fisher information equals variance** (`ℝ` form): at an interior parameter $\theta_0$,
$(I_P(\theta_0)).\mathrm{toReal} = \mathrm{Var}_{P_{\theta_0}}(X)$. -/
theorem toReal_fisherInfo_tilted_mul_eq_variance [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
      ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) := by
  rw [(hasScoreAt_tilted_mul hθ₀).toReal_fisherInfo_eq_integral_sq,
    ProbabilityTheory.variance_eq_integral (ProbabilityTheory.memLp_tilted_mul hθ₀ 1).aemeasurable,
    ProbabilityTheory.integral_tilted_mul_self hθ₀]
  refine integral_congr_ae ?_
  filter_upwards [tiltedScore_ae_eq hθ₀] with ω hω
  simp [hω]

/-- **Fisher information equals second cumulant derivative** (`ℝ` form): at an interior parameter
$\theta_0$, $(I_P(\theta_0)).\mathrm{toReal} = \psi''(\theta_0)$. -/
theorem toReal_fisherInfo_tilted_mul_eq_iteratedDeriv_two_cgf [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
      iteratedDeriv 2 (ProbabilityTheory.cgf X μ) θ₀ :=
  (toReal_fisherInfo_tilted_mul_eq_variance hθ₀).trans (ProbabilityTheory.variance_tilted_mul hθ₀)

/-- **Fisher information equals variance** (`ℝ≥0∞` form): at an interior parameter $\theta_0$,
$I_P(\theta_0) = \mathrm{ofReal}(\mathrm{Var}_{P_{\theta_0}}(X))$. -/
theorem fisherInfo_tilted_mul_eq_ofReal_variance [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ =
      ENNReal.ofReal (ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·))) := by
  rw [← ENNReal.ofReal_toReal (fisherInfo_tilted_mul_ne_top hθ₀),
    toReal_fisherInfo_tilted_mul_eq_variance hθ₀]

/-- **Fisher information equals second cumulant derivative** (`ℝ≥0∞` form): at an interior parameter
$\theta_0$, $I_P(\theta_0) = \mathrm{ofReal}(\psi''(\theta_0))$. -/
theorem fisherInfo_tilted_mul_eq_ofReal_iteratedDeriv_two_cgf [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀ =
      ENNReal.ofReal (iteratedDeriv 2 (ProbabilityTheory.cgf X μ) θ₀) := by
  rw [fisherInfo_tilted_mul_eq_ofReal_variance hθ₀, ProbabilityTheory.variance_tilted_mul hθ₀]

/-- Differentiability of the mean-value map
$\theta \mapsto \int X\,\mathrm{d}(\mu.\mathrm{tilted}(\theta X))$ at an interior parameter
$\theta_0$, with derivative $\mathrm{Var}_{P_{\theta_0}}(X)$. -/
theorem hasDerivAt_integral_tilted_mul_self {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    HasDerivAt (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·)))
      (ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·))) θ₀ := by
  have h2 : ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) =
      deriv (deriv (ProbabilityTheory.cgf X μ)) θ₀ := by
    rw [ProbabilityTheory.variance_tilted_mul hθ₀, iteratedDeriv_succ, iteratedDeriv_one]
  have hd_cgf : HasDerivAt (deriv (ProbabilityTheory.cgf X μ))
      (ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·))) θ₀ := by
    rw [h2]
    exact (ProbabilityTheory.analyticOnNhd_cgf.deriv θ₀ hθ₀).differentiableAt.hasDerivAt
  refine hd_cgf.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hθ₀] with θ hθ
  exact ProbabilityTheory.integral_tilted_mul_self hθ

/-- **Cramér–Rao efficiency of the canonical statistic** (cumulant-derivative form): for a nonzero
measure $\mu$ and $\theta_0 \in \mathrm{int}(\Theta)$,
$(\psi''(\theta_0))^2 = \mathrm{Var}_{P_{\theta_0}}(X)\,(I_P(\theta_0)).\mathrm{toReal}$. -/
theorem sq_deriv_deriv_cgf_eq_variance_mul_toReal_fisherInfo [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (deriv (deriv (ProbabilityTheory.cgf X μ)) θ₀) ^ 2 =
      ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) *
        (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal := by
  have h2 : ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) =
      deriv (deriv (ProbabilityTheory.cgf X μ)) θ₀ := by
    rw [ProbabilityTheory.variance_tilted_mul hθ₀, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← h2, toReal_fisherInfo_tilted_mul_eq_variance hθ₀, sq]

/-- **Cramér–Rao efficiency of the canonical statistic** (mean-parameter expectation form): as an
estimator of $\eta(\theta) = \int X\,\mathrm{d}(\mu.\mathrm{tilted}(\theta X))$, the statistic $X$
attains exact Cramér–Rao equality
$(\eta'(\theta_0))^2 = \mathrm{Var}_{P_{\theta_0}}(X)\,I_P(\theta_0)$ at every
$\theta_0 \in \mathrm{int}(\Theta)$. -/
theorem sq_deriv_integral_tilted_mul_eq_variance_mul_toReal_fisherInfo [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    (deriv (fun θ ↦ ∫ ω, X ω ∂(μ.tilted (θ * X ·))) θ₀) ^ 2 =
      ProbabilityTheory.variance X (μ.tilted (θ₀ * X ·)) *
        (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal := by
  rw [(hasDerivAt_integral_tilted_mul_self hθ₀).deriv,
    toReal_fisherInfo_tilted_mul_eq_variance hθ₀, sq]

end ScoreAndFisher

section KLCurvature

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma eventually_add_mem_interior_integrableExpSet {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), θ₀ + h ∈ interior (ProbabilityTheory.integrableExpSet X μ) := by
  have hc : Tendsto (fun h : ℝ ↦ θ₀ + h) (𝓝 0) (𝓝 θ₀) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ₀ + h).tendsto 0
  exact hc.eventually (isOpen_interior.mem_nhds hθ₀)

private lemma tendsto_bregman_cgf_div_sq {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Tendsto (fun h : ℝ ↦
      2 * (ProbabilityTheory.cgf X μ (θ₀ + h) - ProbabilityTheory.cgf X μ θ₀ -
        h * deriv (ProbabilityTheory.cgf X μ) θ₀) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 (ProbabilityTheory.cgf X μ) θ₀)) := by
  let s := interior (ProbabilityTheory.integrableExpSet X μ)
  let ψ := ProbabilityTheory.cgf X μ
  have hs_open : IsOpen s := isOpen_interior
  have hs_conv : Convex ℝ s := ProbabilityTheory.convex_integrableExpSet.interior
  have hcont : ContDiffOn ℝ 2 ψ s :=
    ProbabilityTheory.analyticOn_cgf.contDiffOn hs_open.uniqueDiffOn
  have htaylor_s := taylor_tendsto (n := 2) hs_conv hθ₀ hcont
  rw [nhdsWithin_eq_nhds.mpr (hs_open.mem_nhds hθ₀)] at htaylor_s
  have hc : Tendsto (fun h : ℝ ↦ θ₀ + h) (𝓝 0) (𝓝 θ₀) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun h : ℝ ↦ θ₀ + h).tendsto 0
  have hshift : Tendsto (fun h : ℝ ↦ θ₀ + h) (𝓝[≠] 0) (𝓝 θ₀) := hc.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (fun h : ℝ ↦
      ((θ₀ + h - θ₀) ^ 2)⁻¹ • (ψ (θ₀ + h) - taylorWithinEval ψ 2 s θ₀ (θ₀ + h)))
      (𝓝[≠] 0) (𝓝 0) := htaylor_s.comp hshift
  have hpoly : ∀ h : ℝ, taylorWithinEval ψ 2 s θ₀ (θ₀ + h) =
      ψ θ₀ + h * deriv ψ θ₀ + (h ^ 2 / 2) * iteratedDeriv 2 ψ θ₀ := fun h ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
      Nat.factorial_one, pow_one, add_sub_cancel_left, smul_eq_mul,
      Nat.factorial_two, Nat.cast_ofNat, iteratedDerivWithin_of_isOpen hs_open hθ₀,
      iteratedDeriv_zero, iteratedDeriv_one]
    ring
  have h2_lim : Tendsto (fun h : ℝ ↦
      2 * (((θ₀ + h - θ₀) ^ 2)⁻¹ • (ψ (θ₀ + h) - taylorWithinEval ψ 2 s θ₀ (θ₀ + h))) +
        iteratedDeriv 2 ψ θ₀)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ θ₀)) := by
    simpa only [mul_zero, zero_add] using (hcomp.const_mul 2).add_const (iteratedDeriv 2 ψ θ₀)
  refine h2_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  rw [hpoly h, add_sub_cancel_left, smul_eq_mul]
  field_simp [hh0]
  ring

/-- **Forward Kullback–Leibler curvature identity** (`ℝ` form): for a nonzero measure $\mu$ and
$\theta_0 \in \mathrm{int}(\Theta)$, $2 h^{-2}\,(D_{\mathrm{KL}}(P_{\theta_0} \Vert
P_{\theta_0 + h})).\mathrm{toReal} \to (I_P(\theta_0)).\mathrm{toReal}$ as $h \to 0$
($h \neq 0$). -/
theorem tendsto_two_mul_toReal_klDiv_tilted_mul_div_sq [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Tendsto (fun h : ℝ ↦
      2 * (klDiv (μ.tilted (θ₀ * X ·)) (μ.tilted ((θ₀ + h) * X ·))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal) := by
  rw [toReal_fisherInfo_tilted_mul_eq_iteratedDeriv_two_cgf hθ₀]
  refine (tendsto_bregman_cgf_div_sq hθ₀).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_add_mem_interior_integrableExpSet hθ₀)] with h hh
  rw [toReal_klDiv_tilted_mul hθ₀ hh, add_sub_cancel_left]

/-- **Reverse Kullback–Leibler curvature identity** (`ℝ` form): for a nonzero measure $\mu$ and
$\theta_0 \in \mathrm{int}(\Theta)$, $2 h^{-2}\,(D_{\mathrm{KL}}(P_{\theta_0 + h} \Vert
P_{\theta_0})).\mathrm{toReal} \to (I_P(\theta_0)).\mathrm{toReal}$ as $h \to 0$ ($h \neq 0$). -/
theorem tendsto_two_mul_toReal_klDiv_tilted_mul_rev_div_sq [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Tendsto (fun h : ℝ ↦
      2 * (klDiv (μ.tilted ((θ₀ + h) * X ·)) (μ.tilted (θ₀ * X ·))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal) := by
  let ψ := ProbabilityTheory.cgf X μ
  have hd : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ θ₀) θ₀ := by
    have h2 : iteratedDeriv 2 ψ θ₀ = deriv (deriv ψ) θ₀ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact (ProbabilityTheory.analyticOnNhd_cgf.deriv θ₀ hθ₀).differentiableAt.hasDerivAt
  have hsl0 : Tendsto (fun h : ℝ ↦ h⁻¹ * (deriv ψ (θ₀ + h) - deriv ψ θ₀))
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ θ₀)) := by
    simpa only [smul_eq_mul] using hd.tendsto_slope_zero
  have hsl : Tendsto (fun h : ℝ ↦ 2 * (h⁻¹ * (deriv ψ (θ₀ + h) - deriv ψ θ₀)))
      (𝓝[≠] 0) (𝓝 (2 * (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal)) := by
    rw [toReal_fisherInfo_tilted_mul_eq_iteratedDeriv_two_cgf hθ₀]
    exact hsl0.const_mul 2
  have hdiff := hsl.sub (tendsto_two_mul_toReal_klDiv_tilted_mul_div_sq hθ₀)
  have htarget : 2 * (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal -
      (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal =
      (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀).toReal := by ring
  rw [htarget] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_add_mem_interior_integrableExpSet hθ₀),
    self_mem_nhdsWithin] with h hh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  have hsym := toReal_klDiv_add_symm_tilted_mul hθ₀ hh
  rw [add_sub_cancel_left] at hsym
  have hrev : (klDiv (μ.tilted ((θ₀ + h) * X ·)) (μ.tilted (θ₀ * X ·))).toReal =
      h * (deriv ψ (θ₀ + h) - deriv ψ θ₀) -
        (klDiv (μ.tilted (θ₀ * X ·)) (μ.tilted ((θ₀ + h) * X ·))).toReal := by
    dsimp [ψ]; linarith
  rw [hrev]
  field_simp [hh0]

/-- **Forward Kullback–Leibler curvature identity** (`ℝ≥0∞` form): for a nonzero measure $\mu$ and
$\theta_0 \in \mathrm{int}(\Theta)$,
$\lim_{h \to 0,\, h \neq 0} \frac{2\,D_{\mathrm{KL}}(P_{\theta_0} \Vert P_{\theta_0 + h})}{h^2}
= I_P(\theta_0)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_two_mul_klDiv_tilted_mul_div_sq [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Tendsto (fun h : ℝ ↦
      ENNReal.ofReal 2 * klDiv (μ.tilted (θ₀ * X ·)) (μ.tilted ((θ₀ + h) * X ·)) /
        ENNReal.ofReal (h ^ 2))
      (𝓝[≠] 0) (𝓝 (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀)) := by
  have hreal := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_two_mul_toReal_klDiv_tilted_mul_div_sq hθ₀)
  rw [ENNReal.ofReal_toReal (fisherInfo_tilted_mul_ne_top hθ₀)] at hreal
  refine hreal.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_add_mem_interior_integrableExpSet hθ₀),
    self_mem_nhdsWithin] with h hh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  dsimp only [Function.comp_def]
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero hh0), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top hθ₀ hh)]

/-- **Reverse Kullback–Leibler curvature identity** (`ℝ≥0∞` form): for a nonzero measure $\mu$ and
$\theta_0 \in \mathrm{int}(\Theta)$,
$\lim_{h \to 0,\, h \neq 0} \frac{2\,D_{\mathrm{KL}}(P_{\theta_0 + h} \Vert P_{\theta_0})}{h^2}
= I_P(\theta_0)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem tendsto_two_mul_klDiv_tilted_mul_rev_div_sq [NeZero μ] {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet X μ)) :
    Tendsto (fun h : ℝ ↦
      ENNReal.ofReal 2 * klDiv (μ.tilted ((θ₀ + h) * X ·)) (μ.tilted (θ₀ * X ·)) /
        ENNReal.ofReal (h ^ 2))
      (𝓝[≠] 0) (𝓝 (fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) θ₀)) := by
  have hreal := (ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_two_mul_toReal_klDiv_tilted_mul_rev_div_sq hθ₀)
  rw [ENNReal.ofReal_toReal (fisherInfo_tilted_mul_ne_top hθ₀)] at hreal
  refine hreal.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_add_mem_interior_integrableExpSet hθ₀),
    self_mem_nhdsWithin] with h hh hh_ne
  have hh0 : h ≠ 0 := hh_ne
  dsimp only [Function.comp_def]
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero hh0), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_toReal (klDiv_tilted_mul_ne_top hh hθ₀)]

end KLCurvature

section Witnesses

/-- `[Nontrivial]` logistic Bernoulli exponential-family witness on `Bool`: with counting base
measure $\mu = \delta_{\mathrm{true}} + \delta_{\mathrm{false}}$ and nonconstant statistic
$X(b) = \mathbf{1}_{b = \mathrm{true}}$, the natural parameter domain is all of $\mathbb{R}$,
the score at $\theta_0 = 0$ is nonzero, Fisher information satisfies $0 < I_P(0) < \infty$, and
$0 < D_{\mathrm{KL}}(P_0 \Vert P_1) < \infty$. -/
theorem exists_pos_lt_top_fisherInfo_tilted_mul_bool :
    ∃ (μ : Measure Bool) (_ : SigmaFinite μ) (_ : NeZero μ) (X : Bool → ℝ)
      (h0 : 0 ∈ interior (ProbabilityTheory.integrableExpSet X μ)),
      ProbabilityTheory.integrableExpSet X μ = Set.univ ∧
        tiltedScore X μ h0 ≠ 0 ∧
        0 < fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) 0 ∧
        fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) 0 < ∞ ∧
        0 < klDiv (μ.tilted (0 * X ·)) (μ.tilted (1 * X ·)) ∧
        klDiv (μ.tilted (0 * X ·)) (μ.tilted (1 * X ·)) < ∞ := by
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  have huniv : ProbabilityTheory.integrableExpSet X (Measure.count : Measure Bool) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X
      (Measure.count : Measure Bool)) := by
    rw [huniv, interior_univ]; trivial
  have h1 : (1 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X
      (Measure.count : Measure Bool)) := by
    rw [huniv, interior_univ]; trivial
  let P₀ := (Measure.count : Measure Bool).tilted (0 * X ·)
  have hP₀_prob : IsProbabilityMeasure P₀ := isProbabilityMeasure_tilted_mul h0
  have hX_aem : AEMeasurable X P₀ := (ProbabilityTheory.memLp_tilted_mul h0 1).aemeasurable
  have hvar : ProbabilityTheory.variance X P₀ = 1 / 4 := by
    rw [ProbabilityTheory.variance_eq_integral hX_aem]
    have hmean : ∫ b, X b ∂P₀ = 1 / 2 := by
      rw [ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
        Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
        Fintype.sum_bool]
      norm_num [X]
    rw [hmean, ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
      Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
      Fintype.sum_bool]
    norm_num [X]
  have hfi : fisherInfo (fun θ ↦ (Measure.count : Measure Bool).tilted (θ * X ·)) 0 =
      ENNReal.ofReal (1 / 4) := by
    rw [fisherInfo_tilted_mul_eq_ofReal_variance h0, hvar]
  have hscore_ne : tiltedScore X (Measure.count : Measure Bool) h0 ≠ 0 := fun hzero ↦ by
    have hfi0 := fisherInfo_eq_zero_iff.mpr (hzero ▸ hasScoreAt_tilted_mul h0)
    rw [hfi] at hfi0
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)).ne' hfi0
  have hkl_pos : 0 < klDiv ((Measure.count : Measure Bool).tilted (0 * X ·))
      ((Measure.count : Measure Bool).tilted (1 * X ·)) := by
    have hP₁_prob : IsProbabilityMeasure ((Measure.count : Measure Bool).tilted (1 * X ·)) :=
      isProbabilityMeasure_tilted_mul h1
    refine pos_iff_ne_zero.mpr fun hkl0 ↦ ?_
    have heq := klDiv_eq_zero_iff.mp hkl0
    have h_app : ((Measure.count : Measure Bool).tilted (0 * X ·) {true}).toReal =
        ((Measure.count : Measure Bool).tilted (1 * X ·) {true}).toReal :=
      congrArg (fun ν : Measure Bool ↦ (ν {true}).toReal) heq
    rw [ProbabilityTheory.tilted_mul_apply_eq_ofReal_integral_mgf' (MeasurableSet.singleton true),
      ProbabilityTheory.tilted_mul_apply_eq_ofReal_integral_mgf' (MeasurableSet.singleton true)]
      at h_app
    have h0_true : ∫ a in ({true} : Set Bool), Real.exp (0 * X a) /
        ProbabilityTheory.mgf X Measure.count 0 ∂Measure.count = 1 / 2 := by
      rw [integral_singleton, ProbabilityTheory.mgf_zero', Measure.count_real_univ,
        Nat.card_eq_fintype_card, Fintype.card_bool, count_real_singleton]
      norm_num [X]
    have h1_true : ∫ a in ({true} : Set Bool), Real.exp (1 * X a) /
        ProbabilityTheory.mgf X Measure.count 1 ∂Measure.count =
        Real.exp 1 / (Real.exp 1 + 1) := by
      rw [integral_singleton, count_real_singleton]
      have hmgf1 : ProbabilityTheory.mgf X (Measure.count : Measure Bool) 1 = Real.exp 1 + 1 := by
        change ∫ b, Real.exp (1 * X b) ∂(Measure.count : Measure Bool) = _
        rw [integral_count, Fintype.sum_bool]
        simp [X]
      rw [hmgf1]
      simp [X]
    rw [h0_true, h1_true, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity)] at h_app
    have hexp_gt : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos_den : (0 : ℝ) < Real.exp 1 + 1 := by positivity
    have hcross : (1 : ℝ) * (Real.exp 1 + 1) = 2 * Real.exp 1 := by
      field_simp [hpos_den.ne'] at h_app
      linarith
    linarith
  exact ⟨(Measure.count : Measure Bool), inferInstance, inferInstance, X, h0, huniv, hscore_ne,
    hfi ▸ ENNReal.ofReal_pos.mpr (by norm_num), fisherInfo_tilted_mul_lt_top h0,
    hkl_pos, klDiv_tilted_mul_lt_top h0 h1⟩

/-- `[Nontrivial]` degenerate exponential-family witness on `Bool`: for the constant statistic
$X = 0$ under $\mu = \delta_{\mathrm{true}} + \delta_{\mathrm{false}}$, `tiltedScore` vanishes and
`fisherInfo` equals $0$. -/
theorem exists_eq_zero_fisherInfo_tilted_mul_bool :
    ∃ (μ : Measure Bool) (_ : SigmaFinite μ) (_ : NeZero μ) (X : Bool → ℝ)
      (h0 : 0 ∈ interior (ProbabilityTheory.integrableExpSet X μ)),
      ProbabilityTheory.integrableExpSet X μ = Set.univ ∧
        tiltedScore X μ h0 = 0 ∧
        fisherInfo (fun θ ↦ μ.tilted (θ * X ·)) 0 = 0 := by
  let X : Bool → ℝ := 0
  have huniv : ProbabilityTheory.integrableExpSet X (Measure.count : Measure Bool) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
  have h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X
      (Measure.count : Measure Bool)) := by
    rw [huniv, interior_univ]; trivial
  have hscore0 : tiltedScore X (Measure.count : Measure Bool) h0 = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [tiltedScore_ae_eq h0, Lp.coeFn_zero ℝ 2 _] with b hb h0b
    have hcgf_const : ProbabilityTheory.cgf X (Measure.count : Measure Bool) =
        fun _ ↦ Real.log ((Measure.count : Measure Bool).real Set.univ) := by
      ext t
      exact ProbabilityTheory.cgf_zero_fun
    rw [hb, h0b, hcgf_const, deriv_const]
    simp only [X, Pi.zero_apply, sub_zero]
  have hfi0 : fisherInfo (fun θ ↦ (Measure.count : Measure Bool).tilted (θ * X ·)) 0 = 0 :=
    fisherInfo_eq_zero_iff.mpr (hscore0 ▸ hasScoreAt_tilted_mul h0)
  exact ⟨Measure.count, inferInstance, inferInstance, X, h0, huniv, hscore0, hfi0⟩

end Witnesses

end InformationTheory
