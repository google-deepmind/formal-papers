module

public import PaperLib.Probability.Distributions.MultivariateStable.Covariation
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Structural Properties, Independence, and Norm Bounds for Covariation

This module develops structural properties of covariation under standard Lean axioms for
multivariate symmetric $\alpha$-stable ($S\alpha S$) random vectors with stability index
$\alpha \in (1, 2]$. It proves left linearity, right signed-power homogeneity, the Gaussian
covariance reduction at $\alpha = 2$, spectral independence criteria, additivity in the second
argument under independence, counterexamples showing zero covariation does not imply independence
and covariation is non-symmetric, and the seminorm and Hölder inequalities for the covariation
norm.

## Main results

- `PaperLib.ProbabilityTheory.covariation_zero_left`,
  `PaperLib.ProbabilityTheory.covariation_smul_left`,
  `PaperLib.ProbabilityTheory.covariation_neg_left`,
  `PaperLib.ProbabilityTheory.covariation_add_left`,
  `PaperLib.ProbabilityTheory.covariation_sub_left`,
  `PaperLib.ProbabilityTheory.covariation_sum_left`,
  `PaperLib.ProbabilityTheory.covariation_smul_right`: algebraic properties of covariation.
- `PaperLib.ProbabilityTheory.two_mul_covariation_eq_covariance`: Gaussian reduction
  $2 \mathrm{CV}(X, Y) = \mathrm{Cov}(X, Y)$ at $\alpha = 2$.
- `PaperLib.ProbabilityTheory.indepFun_inner_iff_spectralScaleExponent`,
  `PaperLib.ProbabilityTheory.indepFun_inner_iff_covariation_eq_zero`,
  `PaperLib.ProbabilityTheory.indepFun_inner_iff_ae_inner_mul_eq_zero`: spectral and covariation
  characterizations of independence for linear projections.
- `PaperLib.ProbabilityTheory.covariation_add_right_of_two`,
  `PaperLib.ProbabilityTheory.covariation_add_right_of_indepFun`,
  `PaperLib.ProbabilityTheory.covariation_eq_zero_of_indepFun`: right additivity under
  independence and vanishing under independence.
- `PaperLib.ProbabilityTheory.exists_covariation_eq_zero_not_indepFun`,
  `PaperLib.ProbabilityTheory.exists_covariation_ne_swap`: counterexamples for non-sufficiency of
  zero covariation and asymmetry of covariation.
- `PaperLib.ProbabilityTheory.covariation_self`,
  `PaperLib.ProbabilityTheory.covariationNorm_nonneg`,
  `PaperLib.ProbabilityTheory.covariationNorm_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.covariationNorm_smul`,
  `PaperLib.ProbabilityTheory.covariationNorm_add_le`,
  `PaperLib.ProbabilityTheory.abs_covariation_le`: self-covariation, covariation norm seminorm
  axioms, and Hölder inequality.

## References

- G. Samorodnitsky and M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall/CRC,
  2017. DOI: 10.1201/9780203738818.
- G. Miller, *Properties of Certain Symmetric Stable Distributions*, J. Multivariate Anal. 8
  (1978), 346–360. DOI: 10.1016/0047-259x(78)90058-1.
- S. J. Press, *Multivariate Stable Distributions*, J. Multivariate Anal. 2 (1972), 444–462.
  DOI: 10.1016/0047-259x(72)90038-3.
* Prashant Giri, Aleksandra Grzesiek, Wojciech Żuławiński, S. Sundar, Agnieszka Wyłomańska, *The
  modified Yule-Walker method for multidimensional infinite-variance periodic autoregressive
  model of order 1*, arXiv:2308.11293 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory
/-! ### Structural Properties, Independence, Gaussian Reduction, and Norm Bounds -/

section Properties

private lemma measurable_real_sign : Measurable Real.sign := by
  simpa [signedPower_zero_right] using measurable_signedPower 0

private lemma integrable_mul_real_sign {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : AEStronglyMeasurable Y P) :
    Integrable (fun ω ↦ X ω * Real.sign (Y ω)) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω * Real.sign (Y ω)) P :=
    hX.aestronglyMeasurable.mul
      (measurable_real_sign.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  refine hX.abs.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  have hs : |Real.sign (Y ω)| ≤ 1 := by
    rcases Real.sign_apply_eq (Y ω) with h | h | h <;> simp [h]
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hs

private lemma integrable_abs_inner_rpow_of_finite {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)) [IsFiniteMeasure Γ]
    (θ : EuclideanSpace ℝ ι) :
    Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ := by
  have hmeas : AEStronglyMeasurable
      (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ |⟪θ, s.val⟫| ^ α) Γ :=
    (((continuous_const.inner continuous_subtypeVal).abs).rpow_const
      (fun _ ↦ Or.inr hα)).aestronglyMeasurable
  refine (integrable_const (‖θ‖ ^ α)).mono' hmeas (ae_of_all Γ fun s ↦ ?_)
  have hs1 : ‖s.val‖ = 1 := mem_sphere_zero_iff_norm.mp s.property
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [hs1] using abs_real_inner_le_norm θ s.val) hα

/-- Covariation vanishes when the first argument is `0`. -/
@[simp]
theorem covariation_zero_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) :
    covariation P 0 Y = 0 := by rw [covariation_def]; simp

/-- Homogeneity of `covariation` with respect to scalar multiplication in the first argument. -/
theorem covariation_smul_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℝ)
    (X Y : Ω → ℝ) :
    covariation P (fun ω ↦ c * X ω) Y = c * covariation P X Y := by
  rw [covariation_def, covariation_def]
  simp_rw [mul_assoc, integral_const_mul]; ring

/-- Negating the first argument negates `covariation`. -/
@[simp]
theorem covariation_neg_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ) :
    covariation P (fun ω ↦ -X ω) Y = -covariation P X Y := by
  simpa using covariation_smul_left P (-1) X Y

/-- Additivity of `covariation` in the first argument for integrable `X₁, X₂` and
`P`-a.e. strongly measurable `Y`. -/
theorem covariation_add_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : Integrable X₂ P)
    (hY : AEStronglyMeasurable Y P) :
    covariation P (fun ω ↦ X₁ ω + X₂ ω) Y = covariation P X₁ Y + covariation P X₂ Y := by
  rw [covariation_def, covariation_def, covariation_def]
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_real_sign hX₁ hY) (integrable_mul_real_sign hX₂ hY)]
  ring

/-- Subtractivity of `covariation` in the first argument. -/
theorem covariation_sub_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y : Ω → ℝ} (hX₁ : Integrable X₁ P) (hX₂ : Integrable X₂ P)
    (hY : AEStronglyMeasurable Y P) :
    covariation P (fun ω ↦ X₁ ω - X₂ ω) Y = covariation P X₁ Y - covariation P X₂ Y := by
  rw [show (fun ω ↦ X₁ ω - X₂ ω) = fun ω ↦ X₁ ω + (-X₂) ω from rfl,
    covariation_add_left hX₁ hX₂.neg hY, sub_eq_add_neg]
  congr 1
  exact covariation_neg_left P X₂ Y

/-- Finite sum additivity of `covariation` in the first argument. -/
theorem covariation_sum_left {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset κ)
    {X : κ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) P)
    (hY : AEStronglyMeasurable Y P) :
    covariation P (fun ω ↦ ∑ i ∈ s, X i ω) Y = ∑ i ∈ s, covariation P (X i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact covariation_zero_left P Y
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hXt : ∀ i ∈ t, Integrable (X i) P := fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    rw [covariation_add_left (hX a (Finset.mem_insert_self a t)) (integrable_finsetSum t hXt) hY,
      ih hXt]

/-- Signed-power homogeneity in the second argument for multivariate `SαS` projections (`1 < α`).
-/
theorem covariation_smul_right {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) (c : ℝ) :
    covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ c * ⟪v, Z ω⟫) =
      signedPower c (α - 1) * covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫) := by
  have hcv : (fun ω ↦ c * ⟪v, Z ω⟫) = fun ω ↦ ⟪c • v, Z ω⟫ :=
    funext fun ω ↦ by rw [inner_smul_left, RCLike.conj_to_real]
  rw [hcv, covariation_eq_spectralCovariation h hα u (c • v), spectralCovariation_smul_right,
    covariation_eq_spectralCovariation h hα u v]

private lemma IsMultivariateSAS.memLp_two_and_variance_of_two {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P 2 Γ Z) (w : EuclideanSpace ℝ ι) :
    MemLp (fun ω ↦ ⟪w, Z ω⟫) 2 P ∧
      Var[fun ω ↦ ⟪w, Z ω⟫; P] = 2 * spectralScaleExponent 2 Γ w := by
  let _ := h.isProbabilityMeasure
  let s : ℝ≥0 := ((spectralScaleExponent 2 Γ w) ^ (2 : ℝ)⁻¹).toNNReal
  have hlaw : HasLaw (fun ω ↦ ⟪w, Z ω⟫) (gaussianReal 0 (2 * s ^ 2)) P := by
    have h0 := h.hasLaw_inner w
    rwa [TauCeti.Probability.stableMeasure_two (by simp)] at h0
  refine ⟨hlaw.memLp (memLp_id_gaussianReal 2), ?_⟩
  rw [hlaw.variance_eq, variance_id_gaussianReal]
  have hs_coe : (s : ℝ) = (spectralScaleExponent 2 Γ w) ^ (2 : ℝ)⁻¹ :=
    Real.coe_toNNReal _ (Real.rpow_nonneg (spectralScaleExponent_nonneg 2 Γ w) _)
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, hs_coe]
  rw [← Real.rpow_natCast (_ ^ (2 : ℝ)⁻¹) 2,
    ← Real.rpow_mul (spectralScaleExponent_nonneg 2 Γ w)]
  norm_num

/-- **Gaussian covariance identity** (`α = 2`): twice the covariation of two linear projections
equals their classical covariance. -/
theorem two_mul_covariation_eq_covariance {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P 2 Γ Z) (u v : EuclideanSpace ℝ ι) :
    2 * covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫) =
      cov[fun ω ↦ ⟪u, Z ω⟫, fun ω ↦ ⟪v, Z ω⟫; P] := by
  let _ := h.isProbabilityMeasure
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  let X : Ω → ℝ := fun ω ↦ ⟪u, Z ω⟫
  let Y : Ω → ℝ := fun ω ↦ ⟪v, Z ω⟫
  obtain ⟨hX2, _⟩ := h.memLp_two_and_variance_of_two u
  obtain ⟨hY2, _⟩ := h.memLp_two_and_variance_of_two v
  have hVadd := (h.memLp_two_and_variance_of_two (u + v)).2
  have hVsub := (h.memLp_two_and_variance_of_two (u - v)).2
  have hXY_add : (fun ω ↦ ⟪u + v, Z ω⟫) = X + Y :=
    funext fun ω ↦ by dsimp [X, Y]; rw [inner_add_left]
  have hXY_sub : (fun ω ↦ ⟪u - v, Z ω⟫) = X - Y :=
    funext fun ω ↦ by dsimp [X, Y]; rw [inner_sub_left]
  rw [hXY_add, variance_add hX2 hY2] at hVadd
  rw [hXY_sub, variance_sub hX2 hY2] at hVsub
  have hdiff : spectralScaleExponent 2 Γ (u + v) - spectralScaleExponent 2 Γ (u - v) =
      4 * spectralCovariation 2 Γ u v := by
    rw [spectralScaleExponent_def, spectralScaleExponent_def,
      ← integral_sub (integrable_abs_inner_rpow_of_finite zero_le_two Γ (u + v))
        (integrable_abs_inner_rpow_of_finite zero_le_two Γ (u - v)),
      spectralCovariation_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all Γ fun s ↦ ?_)
    dsimp only
    rw [inner_add_left, inner_sub_left, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, signedPower_one_right]
    ring
  rw [covariation_eq_spectralCovariation h one_lt_two u v]
  linarith

/-- Joint characteristic-function criterion for independence of two linear projections of a
multivariate `SαS` random vector. -/
theorem indepFun_inner_iff_spectralScaleExponent {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (u₂ u₃ : EuclideanSpace ℝ ι) :
    IndepFun (fun ω ↦ ⟪u₂, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) P ↔
      ∀ t₂ t₃ : ℝ, spectralScaleExponent α Γ (t₂ • u₂ + t₃ • u₃) =
        |t₂| ^ α * spectralScaleExponent α Γ u₂ + |t₃| ^ α * spectralScaleExponent α Γ u₃ := by
  let _ := h.isProbabilityMeasure
  let X₂ : Ω → ℝ := fun ω ↦ ⟪u₂, Z ω⟫
  let X₃ : Ω → ℝ := fun ω ↦ ⟪u₃, Z ω⟫
  have m₂ : AEMeasurable X₂ P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  have m₃ : AEMeasurable X₃ P :=
    (continuous_const.inner continuous_id).measurable.comp_aemeasurable h.aemeasurable
  rw [indepFun_iff_charFun_prod m₂ m₃]
  have hLHS : ∀ t : WithLp 2 (ℝ × ℝ),
      charFun (P.map (fun ω ↦ WithLp.toLp 2 (X₂ ω, X₃ ω))) t =
        ((Real.exp (-spectralScaleExponent α Γ (t.ofLp.1 • u₂ + t.ofLp.2 • u₃)) : ℝ) : ℂ) := by
    intro t
    have m₂₃ : AEMeasurable (fun ω ↦ WithLp.toLp 2 (X₂ ω, X₃ ω)) P :=
      (WithLp.measurable_toLp 2 (ℝ × ℝ)).comp_aemeasurable (m₂.prodMk m₃)
    rw [charFun_apply, integral_map m₂₃ (by fun_prop),
      ← h.charFun_eq (t.ofLp.1 • u₂ + t.ofLp.2 • u₃),
      charFun_apply, integral_map h.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only [X₂, X₃]
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, inner_add_right, inner_smul_right,
      real_inner_comm (Z ω) u₂, real_inner_comm (Z ω) u₃]
  have hRHS : ∀ t : WithLp 2 (ℝ × ℝ),
      charFun (P.map X₂) t.ofLp.1 * charFun (P.map X₃) t.ofLp.2 =
        ((Real.exp (-(|t.ofLp.1| ^ α * spectralScaleExponent α Γ u₂ +
          |t.ofLp.2| ^ α * spectralScaleExponent α Γ u₃)) : ℝ) : ℂ) := by
    intro t
    rw [h.charFun_inner u₂ t.ofLp.1, h.charFun_inner u₃ t.ofLp.2, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2; ring
  constructor
  · intro hindep t₂ t₃
    have ht := hindep (WithLp.toLp 2 (t₂, t₃))
    rw [hLHS, hRHS, Complex.ofReal_inj, Real.exp_eq_exp] at ht
    simpa using neg_inj.mp ht
  · intro hadd t
    rw [hLHS, hRHS, hadd t.ofLp.1 t.ofLp.2]

/-- In the Gaussian case `α = 2`, two linear projections are independent if and only if their
covariation is `0`. -/
theorem indepFun_inner_iff_covariation_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P 2 Γ Z) (u₂ u₃ : EuclideanSpace ℝ ι) :
    IndepFun (fun ω ↦ ⟪u₂, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) P ↔
      covariation P (fun ω ↦ ⟪u₂, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) = 0 := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  rw [indepFun_inner_iff_spectralScaleExponent h, covariation_eq_spectralCovariation h one_lt_two]
  have hexp : ∀ t₂ t₃ : ℝ, spectralScaleExponent 2 Γ (t₂ • u₂ + t₃ • u₃) =
      |t₂| ^ (2 : ℝ) * spectralScaleExponent 2 Γ u₂ +
        |t₃| ^ (2 : ℝ) * spectralScaleExponent 2 Γ u₃ +
        2 * t₂ * t₃ * spectralCovariation 2 Γ u₂ u₃ := by
    intro t₂ t₃
    have ht2 : |t₂| ^ (2 : ℝ) = t₂ ^ 2 := by rw [Real.rpow_two, sq_abs]
    have ht3 : |t₃| ^ (2 : ℝ) = t₃ ^ 2 := by rw [Real.rpow_two, sq_abs]
    have hi₁ := (integrable_abs_inner_rpow_of_finite zero_le_two Γ u₂).const_mul (t₂ ^ 2)
    have hi₂ := (integrable_abs_inner_rpow_of_finite zero_le_two Γ u₃).const_mul (t₃ ^ 2)
    have hi₁₂ := hi₁.add hi₂
    rw [Pi.add_def] at hi₁₂
    have hi₃ := (integrable_spectralCovariation one_le_two Γ u₂ u₃).const_mul (2 * t₂ * t₃)
    rw [ht2, ht3, spectralScaleExponent_def, spectralScaleExponent_def, spectralScaleExponent_def,
      spectralCovariation_def, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hi₁ hi₂, ← integral_add hi₁₂ hi₃]
    refine integral_congr_ae (ae_of_all Γ fun s ↦ ?_)
    dsimp only
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, Real.rpow_two, Real.rpow_two, Real.rpow_two, sq_abs, sq_abs, sq_abs,
      show (2 : ℝ) - 1 = 1 by norm_num, signedPower_one_right]
    ring
  constructor
  · intro hall
    have h1 := hall 1 1
    rw [hexp 1 1] at h1
    linarith
  · intro h0 t₂ t₃
    rw [hexp t₂ t₃, h0, mul_zero, add_zero]

/-- **Spectral independence characterization** (`1 < α < 2`): two linear projections
`ω ↦ ⟪u₂, Z ω⟫` and `ω ↦ ⟪u₃, Z ω⟫` are independent if and only if
`⟪u₂, s.1⟫ * ⟪u₃, s.1⟫ = 0` for `Γ`-almost every `s` on the unit sphere. -/
theorem indepFun_inner_iff_ae_inner_mul_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z)
    (hα1 : 1 < α) (hα2 : α < 2) (u₂ u₃ : EuclideanSpace ℝ ι) :
    IndepFun (fun ω ↦ ⟪u₂, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) P ↔
      (∀ᵐ s ∂Γ, ⟪u₂, s.val⟫ * ⟪u₃, s.val⟫ = 0) := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  rw [indepFun_inner_iff_spectralScaleExponent h]
  have hα0 : 0 < α := zero_lt_one.trans hα1
  constructor
  · intro hadd
    let a : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun s ↦ ⟪u₂, s.val⟫
    let b : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun s ↦ ⟪u₃, s.val⟫
    let f : ℕ → Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ := fun n s ↦
      (|a s + ((n : ℝ) + 1)⁻¹ * b s| ^ α + |a s - ((n : ℝ) + 1)⁻¹ * b s| ^ α -
        2 * |a s| ^ α) / ((n : ℝ) + 1)⁻¹ ^ α
    have hint_f : ∀ n : ℕ, ∫ s, f n s ∂Γ = 2 * ∫ s, |b s| ^ α ∂Γ := fun n ↦ by
      let t : ℝ := ((n : ℝ) + 1)⁻¹
      have ht : 0 < t := inv_pos.mpr (by positivity)
      have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
      have hp := hadd 1 t
      have hm := hadd 1 (-t)
      simp only [one_smul, neg_smul, abs_one, Real.one_rpow, one_mul, abs_neg] at hp hm
      rw [← sub_eq_add_neg, abs_of_pos ht] at hm
      rw [abs_of_pos ht] at hp
      have h1 := integrable_abs_inner_rpow_of_finite hα0.le Γ (u₂ + t • u₃)
      have h2 := integrable_abs_inner_rpow_of_finite hα0.le Γ (u₂ - t • u₃)
      have h12_int :
          Integrable (fun s ↦ |⟪u₂ + t • u₃, s.val⟫| ^ α + |⟪u₂ - t • u₃, s.val⟫| ^ α) Γ :=
        h1.add h2
      have h3 := (integrable_abs_inner_rpow_of_finite hα0.le Γ u₂).const_mul 2
      have hf_eq : (fun s ↦ f n s) = fun s ↦
          (|⟪u₂ + t • u₃, s.val⟫| ^ α + |⟪u₂ - t • u₃, s.val⟫| ^ α - 2 * |⟪u₂, s.val⟫| ^ α) /
            t ^ α := funext fun s ↦ by
        dsimp [f, a, b, t]
        rw [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rw [hf_eq, integral_div, integral_sub h12_int h3, integral_add h1 h2, integral_const_mul,
        ← spectralScaleExponent_def, ← spectralScaleExponent_def, ← spectralScaleExponent_def,
        hp, hm, ← spectralScaleExponent_def]
      field_simp [htα.ne']; ring
    have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) Γ := fun n ↦
      (((((continuous_const.inner continuous_subtypeVal).add (continuous_const.mul
        (continuous_const.inner continuous_subtypeVal))).abs.rpow_const
          (fun _ ↦ Or.inr hα0.le)).add
        (((continuous_const.inner continuous_subtypeVal).sub (continuous_const.mul
          (continuous_const.inner continuous_subtypeVal))).abs.rpow_const
            (fun _ ↦ Or.inr hα0.le))).sub
        (continuous_const.mul ((continuous_const.inner continuous_subtypeVal).abs.rpow_const
          (fun _ ↦ Or.inr hα0.le)))).div_const _ |>.aestronglyMeasurable
    have hdom_int : Integrable (fun s ↦ 2 * 3 ^ α * |b s| ^ α) Γ :=
      (integrable_abs_inner_rpow_of_finite hα0.le Γ u₃).const_mul _
    have hf_bound : ∀ n : ℕ, ∀ᵐ s ∂Γ, ‖f n s‖ ≤ 2 * 3 ^ α * |b s| ^ α := fun n ↦
      ae_of_all Γ fun s ↦ by
        let t : ℝ := ((n : ℝ) + 1)⁻¹
        have ht : 0 < t := inv_pos.mpr (by positivity)
        have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
        have hnn : 0 ≤ f n s := div_nonneg
          (abs_add_add_abs_sub_sub_two_abs_nonneg hα1.le (a s) (t * b s)) htα.le
        rw [Real.norm_of_nonneg hnn, div_le_iff₀ htα]
        have hle := abs_add_add_abs_sub_sub_two_abs_le hα1 hα2 (a s) (t * b s)
        have htb : |t * b s| ^ α = |b s| ^ α * t ^ α := by
          rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _), mul_comm]
        rw [htb] at hle
        calc |a s + t * b s| ^ α + |a s - t * b s| ^ α - 2 * |a s| ^ α
            ≤ 2 * 3 ^ α * (|b s| ^ α * t ^ α) := hle
          _ = 2 * 3 ^ α * |b s| ^ α * t ^ α := by ring
    let S₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) := {s | a s = 0}
    let limF : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → ℝ :=
      S₀.indicator fun s ↦ 2 * |b s| ^ α
    have hf_lim : ∀ᵐ s ∂Γ, Tendsto (fun n ↦ f n s) atTop (𝓝 (limF s)) := ae_of_all Γ fun s ↦ by
      by_cases hs : a s = 0
      · have hS : s ∈ S₀ := hs
        have hconst : ∀ n : ℕ, f n s = limF s := fun n ↦ by
          have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          dsimp [f, limF]; rw [Set.indicator_of_mem hS, hs, zero_add, zero_sub, abs_zero,
            Real.zero_rpow hα0.ne', mul_zero, sub_zero, abs_neg, abs_mul, abs_of_pos ht,
            Real.mul_rpow ht.le (abs_nonneg _)]
          field_simp [(Real.rpow_pos_of_pos ht α).ne']; ring
        simp_rw [hconst]; exact tendsto_const_nhds
      · have hS : s ∉ S₀ := hs
        have hlim0 : limF s = 0 := Set.indicator_of_notMem hS _
        rw [hlim0]
        rcases eq_or_ne (b s) 0 with hbs | _
        · have h0 : ∀ n : ℕ, f n s = 0 := fun n ↦ by
            dsimp [f]; rw [hbs, mul_zero, add_zero, sub_zero]; ring
          simp_rw [h0]; exact tendsto_const_nhds
        have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hpow_tend : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ (2 - α)) atTop (𝓝 0) := by
          have hcont := (Real.continuousAt_rpow_const 0 (2 - α)
            (Or.inr (sub_pos.mpr hα2).le)).tendsto.comp hinv_tend
          simpa [Function.comp_def, Real.zero_rpow (sub_pos.mpr hα2).ne'] using hcont
        have hev : ∀ᶠ n : ℕ in atTop,
            2 * |((n : ℝ) + 1)⁻¹ * b s| < |a s| := by
          have hmul_tend : Tendsto (fun n : ℕ ↦ 2 * (((n : ℝ) + 1)⁻¹ * |b s|)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (hinv_tend.mul tendsto_const_nhds)
          refine (hmul_tend.eventually (gt_mem_nhds (abs_pos.mpr hs))).mono fun n hn ↦ ?_
          have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          rwa [abs_mul, abs_of_pos ht]
        have hev_le : ∀ᶠ n : ℕ in atTop, ‖f n s‖ ≤
            (α * (α - 1) * 2 ^ (2 - α) * |a s| ^ (α - 2) * |b s| ^ 2) *
              (((n : ℝ) + 1)⁻¹) ^ (2 - α) := hev.mono fun n hn ↦ by
          let t : ℝ := ((n : ℝ) + 1)⁻¹
          have ht : 0 < t := inv_pos.mpr (by positivity)
          have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
          have hnn : 0 ≤ f n s := div_nonneg
            (abs_add_add_abs_sub_sub_two_abs_nonneg hα1.le (a s) (t * b s)) htα.le
          rw [Real.norm_of_nonneg hnn, div_le_iff₀ htα]
          have hq := abs_add_add_abs_sub_sub_two_abs_le_of_two_mul_lt hα1 hα2 hn
          rw [abs_mul, abs_of_pos ht, mul_pow] at hq
          have ht2 : t ^ (2 : ℕ) = t ^ (2 - α) * t ^ α := by
            rw [← Real.rpow_natCast t 2, Nat.cast_ofNat, ← Real.rpow_add ht, sub_add_cancel]
          rw [ht2] at hq
          calc |a s + t * b s| ^ α + |a s - t * b s| ^ α - 2 * |a s| ^ α
              ≤ α * (α - 1) * 2 ^ (2 - α) * |a s| ^ (α - 2) * (t ^ (2 - α) * t ^ α * |b s| ^ 2) :=
                by simpa [mul_assoc] using hq
            _ = α * (α - 1) * 2 ^ (2 - α) * |a s| ^ (α - 2) * |b s| ^ 2 * t ^ (2 - α) *
                  t ^ α := by ring
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_le
          (by simpa using tendsto_const_nhds.mul hpow_tend))
    have hlim_tend := tendsto_integral_of_dominated_convergence _ hf_meas hdom_int
      (fun n ↦ hf_bound n) hf_lim
    have hlim_eq : ∫ s, limF s ∂Γ = 2 * ∫ s, |b s| ^ α ∂Γ :=
      tendsto_nhds_unique hlim_tend (by simp_rw [hint_f]; exact tendsto_const_nhds)
    have hlim_int : Integrable limF Γ := by
      have hmS : MeasurableSet S₀ :=
        measurableSet_eq_fun (continuous_const.inner continuous_subtypeVal).measurable
          measurable_const
      exact ((integrable_abs_inner_rpow_of_finite hα0.le Γ u₃).const_mul 2).indicator hmS
    have hfull_int : Integrable (fun s ↦ 2 * |b s| ^ α) Γ :=
      (integrable_abs_inner_rpow_of_finite hα0.le Γ u₃).const_mul 2
    have hdiff_zero : ∫ s, (2 * |b s| ^ α - limF s) ∂Γ = 0 := by
      rw [integral_sub hfull_int hlim_int, hlim_eq, integral_const_mul, sub_self]
    have hdiff_nn : 0 ≤ᵐ[Γ] fun s ↦ 2 * |b s| ^ α - limF s := ae_of_all Γ fun s ↦ by
      by_cases hs : s ∈ S₀
      · simp [limF, Set.indicator_of_mem hs]
      · simp [limF, Set.indicator_of_notMem hs, Real.rpow_nonneg (abs_nonneg _)]
    have hae_diff := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (hfull_int.sub hlim_int)).mp
      hdiff_zero
    filter_upwards [hae_diff] with s hs
    by_cases ha0 : a s = 0
    · exact mul_eq_zero_of_left ha0 _
    · have hS : s ∉ S₀ := ha0
      simp only [limF, Set.indicator_of_notMem hS, sub_zero, Pi.zero_apply] at hs
      have hb0 : |b s| ^ α = 0 := by linarith
      exact mul_eq_zero_of_right _
        (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hα0.ne').mp hb0))
  · intro hae t₂ t₃
    have h2 := (integrable_abs_inner_rpow_of_finite hα0.le Γ u₂).const_mul (|t₂| ^ α)
    have h3 := (integrable_abs_inner_rpow_of_finite hα0.le Γ u₃).const_mul (|t₃| ^ α)
    rw [spectralScaleExponent_def, spectralScaleExponent_def, spectralScaleExponent_def,
      ← integral_const_mul, ← integral_const_mul, ← integral_add h2 h3]
    refine integral_congr_ae (hae.mono fun s hs ↦ ?_)
    dsimp only
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    rcases mul_eq_zero.mp hs with h0 | h0
    · simp [h0, Real.zero_rpow hα0.ne', abs_mul, Real.mul_rpow (abs_nonneg t₃) (abs_nonneg _)]
    · simp [h0, Real.zero_rpow hα0.ne', abs_mul, Real.mul_rpow (abs_nonneg t₂) (abs_nonneg _)]

/-- In the Gaussian case `α = 2`, covariation is additive in the second argument unconditionally.
-/
theorem covariation_add_right_of_two {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P 2 Γ Z)
    (u₁ u₂ u₃ : EuclideanSpace ℝ ι) :
    covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₂, Z ω⟫ + ⟪u₃, Z ω⟫) =
      covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₂, Z ω⟫) +
        covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) := by
  let _ := h.isProbabilityMeasure
  have hsum : (fun ω ↦ ⟪u₂, Z ω⟫ + ⟪u₃, Z ω⟫) = fun ω ↦ ⟪u₂ + u₃, Z ω⟫ :=
    funext fun ω ↦ (inner_add_left u₂ u₃ (Z ω)).symm
  have h1 := (h.memLp_two_and_variance_of_two u₁).1
  have h2 := (h.memLp_two_and_variance_of_two u₂).1
  have h3 := (h.memLp_two_and_variance_of_two u₃).1
  have hcov : cov[fun ω ↦ ⟪u₁, Z ω⟫, fun ω ↦ ⟪u₂, Z ω⟫ + ⟪u₃, Z ω⟫; P] =
      cov[fun ω ↦ ⟪u₁, Z ω⟫, fun ω ↦ ⟪u₂, Z ω⟫; P] +
        cov[fun ω ↦ ⟪u₁, Z ω⟫, fun ω ↦ ⟪u₃, Z ω⟫; P] := covariance_add_right h1 h2 h3
  have e1 := two_mul_covariation_eq_covariance h u₁ (u₂ + u₃)
  have e2 := two_mul_covariation_eq_covariance h u₁ u₂
  have e3 := two_mul_covariation_eq_covariance h u₁ u₃
  rw [hsum] at hcov ⊢; linarith

/-- **Additivity in the second argument under independence**: when `1 < α` and the projections
`ω ↦ ⟪u₂, Z ω⟫` and `ω ↦ ⟪u₃, Z ω⟫` are independent, covariation is additive in the second
argument. -/
theorem covariation_add_right_of_indepFun {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u₁ u₂ u₃ : EuclideanSpace ℝ ι)
    (hindep : IndepFun (fun ω ↦ ⟪u₂, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) P) :
    covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₂, Z ω⟫ + ⟪u₃, Z ω⟫) =
      covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₂, Z ω⟫) +
        covariation P (fun ω ↦ ⟪u₁, Z ω⟫) (fun ω ↦ ⟪u₃, Z ω⟫) := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  rcases h.alpha_le_two.eq_or_lt with rfl | hα2
  · exact covariation_add_right_of_two h u₁ u₂ u₃
  have hae := (indepFun_inner_iff_ae_inner_mul_eq_zero h hα hα2 u₂ u₃).mp hindep
  have hsum : (fun ω ↦ ⟪u₂, Z ω⟫ + ⟪u₃, Z ω⟫) = fun ω ↦ ⟪u₂ + u₃, Z ω⟫ :=
    funext fun ω ↦ (inner_add_left u₂ u₃ (Z ω)).symm
  rw [hsum, covariation_eq_spectralCovariation h hα u₁ (u₂ + u₃),
    covariation_eq_spectralCovariation h hα u₁ u₂,
    covariation_eq_spectralCovariation h hα u₁ u₃,
    spectralCovariation_def, spectralCovariation_def, spectralCovariation_def,
    ← integral_add (integrable_spectralCovariation hα.le Γ u₁ u₂)
      (integrable_spectralCovariation hα.le Γ u₁ u₃)]
  refine integral_congr_ae (hae.mono fun s hs ↦ ?_)
  dsimp only
  rw [inner_add_left]
  rcases mul_eq_zero.mp hs with h0 | h0
  · simp [h0, signedPower_zero_left]
  · simp [h0, signedPower_zero_left]

/-- If `X` and `Y` are independent, `X` is integrable with mean `0`, and `Y` is a.e. strongly
measurable, then `covariation P X Y = 0`. -/
theorem covariation_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : AEStronglyMeasurable Y P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hXY : IndepFun X Y P) :
    covariation P X Y = 0 := by
  have hsign := hXY.comp measurable_id measurable_real_sign
  have hprod := hsign.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable
    (measurable_real_sign.comp_aemeasurable hY.aemeasurable).aestronglyMeasurable
  rw [covariation_def, show (fun ω ↦ X ω * Real.sign (Y ω)) =
    fun ω ↦ (id ∘ X) ω * (Real.sign ∘ Y) ω from rfl, hprod]
  simp [hX0]

/-- For every `α ∈ (1, 2)`, there exist a 2D `SαS` random vector whose coordinate projections have
`covariation = 0` while failing to be independent. -/
theorem exists_covariation_eq_zero_not_indepFun {α : ℝ} (hα : α ∈ Set.Ioo 1 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (Z : Ω → EuclideanSpace ℝ (Fin 2)),
      IsMultivariateSAS P α Γ Z ∧
        covariation P (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) = 0 ∧
        ¬ IndepFun (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) P := by
  classical
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 + s ^ 2 = 1 := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, -s]
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [Fin.sum_univ_two, v₀] using hs2
    nlinarith [norm_nonneg v₀]
  have hv₁ : v₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simpa [Fin.sum_univ_two, v₁] using hs2
    nlinarith [norm_nonneg v₁]
  let d : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ![⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩]
  let w : Fin 2 → ℝ≥0 := fun _ ↦ 1
  let Γ := symmDiracSpectralMeasure w d
  let P := symmDiracStableProductMeasure α w
  let Z := symmDiracStableVector d
  have hSAS : IsMultivariateSAS P α Γ Z :=
    isMultivariateSAS_symmDirac (zero_lt_one.trans hα.1) hα.2.le w d
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hZ₀ : (fun ω ↦ Z ω 0) = fun ω ↦ ⟪e₀, Z ω⟫ :=
    funext fun ω ↦ by simp [e₀, EuclideanSpace.inner_single_left]
  have hZ₁ : (fun ω ↦ Z ω 1) = fun ω ↦ ⟪e₁, Z ω⟫ :=
    funext fun ω ↦ by simp [e₁, EuclideanSpace.inner_single_left]
  have hcov : covariation P (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) = 0 := by
    rw [hZ₀, hZ₁, covariation_eq_spectralCovariation hSAS hα.1 e₀ e₁, spectralCovariation_def,
      integral_symmDiracSpectralMeasure, Fin.sum_univ_two]
    simp only [d, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitSphereNeg_coe, inner_neg_right, signedPower_neg_left, e₀, e₁,
      EuclideanSpace.inner_single_left, NNReal.coe_one, one_smul, v₀, v₁, Fin.isValue]
    simp [signedPower_neg_left]
  refine ⟨Fin 2 → ℝ, inferInstance, P, Γ, Z, hSAS, hcov, ?_⟩
  intro hindep
  rw [hZ₀, hZ₁, indepFun_inner_iff_ae_inner_mul_eq_zero hSAS hα.1 hα.2 e₀ e₁] at hindep
  have hmeas0 :
      MeasurableSet ({⟨v₀, hv₀⟩} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    measurableSet_singleton _
  have hzero : Γ {⟨v₀, hv₀⟩} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hindep)
    rw [mem_singleton_iff] at hx; subst hx
    simp only [mem_ofPred_eq, e₀, e₁, EuclideanSpace.inner_single_left, v₀,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      s, mul_eq_zero, inv_eq_zero, Real.sqrt_eq_zero']
    norm_num
  have hpos : (1 : ℝ≥0∞) ≤ Γ {⟨v₀, hv₀⟩} := by
    simp only [Γ, symmDiracSpectralMeasure_def, Fin.sum_univ_two, w,
      FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas0]
    rw [show d 0 = ⟨v₀, hv₀⟩ from rfl, Set.indicator_of_mem (mem_singleton _)]
    simp only [ENNReal.coe_one, Pi.one_apply, one_mul]
    exact le_self_add.trans le_self_add
  exact absurd (hpos.trans_eq hzero) (by norm_num)

/-- For every `α ∈ (1, 2)`, there exists a 2D `SαS` random vector whose coordinate covariations are
asymmetric (`[Z₀, Z₁] ≠ [Z₁, Z₀]`). -/
theorem exists_covariation_ne_swap {α : ℝ} (hα : α ∈ Set.Ioo 1 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
      (Z : Ω → EuclideanSpace ℝ (Fin 2)),
      IsMultivariateSAS P α Γ Z ∧
        covariation P (fun ω ↦ Z ω 0) (fun ω ↦ Z ω 1) ≠
          covariation P (fun ω ↦ Z ω 1) (fun ω ↦ Z ω 0) := by
  classical
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  have hv₀ : v₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two, v₀]; norm_num
    nlinarith [norm_nonneg v₀]
  let d : Unit → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun _ ↦ ⟨v₀, hv₀⟩
  let w : Unit → ℝ≥0 := fun _ ↦ 1
  let Γ := symmDiracSpectralMeasure w d
  let P := symmDiracStableProductMeasure α w
  let Z := symmDiracStableVector d
  have hSAS : IsMultivariateSAS P α Γ Z :=
    isMultivariateSAS_symmDirac (zero_lt_one.trans hα.1) hα.2.le w d
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hZ₀ : (fun ω ↦ Z ω 0) = fun ω ↦ ⟪e₀, Z ω⟫ :=
    funext fun ω ↦ by simp [e₀, EuclideanSpace.inner_single_left]
  have hZ₁ : (fun ω ↦ Z ω 1) = fun ω ↦ ⟪e₁, Z ω⟫ :=
    funext fun ω ↦ by simp [e₁, EuclideanSpace.inner_single_left]
  refine ⟨Unit → ℝ, inferInstance, P, Γ, Z, hSAS, ?_⟩
  rw [hZ₀, hZ₁, covariation_eq_spectralCovariation hSAS hα.1 e₀ e₁,
    covariation_eq_spectralCovariation hSAS hα.1 e₁ e₀, spectralCovariation_def,
    spectralCovariation_def, integral_symmDiracSpectralMeasure, integral_symmDiracSpectralMeasure]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, w, NNReal.coe_one,
    d, unitSphereNeg_coe, inner_neg_right, signedPower_neg_left, e₀, e₁,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul, v₀, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [signedPower_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
    signedPower_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
  intro heq
  have h2 : (3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (α - 1) = (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ (α - 1) := by
    linarith
  have h35 : (0 : ℝ) < 3 / 5 := by norm_num
  have h35_pow : (0 : ℝ) < (3 / 5 : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos h35 _
  have hratio : (4 / 3 : ℝ) ^ (α - 1) = (4 / 3 : ℝ) ^ (1 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (4 / 5) / (3 / 5) by norm_num,
      Real.div_rpow (by norm_num) h35.le, Real.rpow_one]
    field_simp [h35.ne', h35_pow.ne']
    linarith [h2]
  have hinj :=
    (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 4 / 3)).injective hratio
  linarith [hα.2]

/-- Self-covariation equals `stableScalePow P X`. -/
theorem covariation_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX_ne : ∫ ω, |X ω| ∂P ≠ 0) :
    covariation P X X = stableScalePow P X := by
  have hsign_eq : (fun ω ↦ X ω * Real.sign (X ω)) = fun ω ↦ |X ω| :=
    funext fun ω ↦ by simpa [signedPower_zero_right] using mul_signedPower_sub_one one_pos (X ω)
  rw [covariation_def, hsign_eq, mul_div_cancel_left₀ _ hX_ne]

/-- For a multivariate `SαS` projection (`1 < α`), `covariationNorm` is nonnegative. -/
theorem covariationNorm_nonneg {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u : EuclideanSpace ℝ ι) :
    0 ≤ covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) := by
  rw [covariationNorm_eq_spectralScaleExponent h hα u]
  exact Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ u) _

/-- Definiteness of `covariationNorm`: for `1 < α`, `covariationNorm α P ⟪u, Z⟫ = 0` iff
`⟪u, Z⟫ = 0` `P`-almost everywhere. -/
theorem covariationNorm_eq_zero_iff {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u : EuclideanSpace ℝ ι) :
    covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) = 0 ↔ ∀ᵐ ω ∂P, ⟪u, Z ω⟫ = 0 := by
  let _ := h.isProbabilityMeasure
  rw [covariationNorm_eq_spectralScaleExponent h hα u,
    Real.rpow_eq_zero (spectralScaleExponent_nonneg α Γ u) (inv_ne_zero h.alpha_pos.ne')]
  constructor
  · intro hv0
    have hlaw : HasLaw (fun ω ↦ ⟪u, Z ω⟫) (Measure.dirac 0) P := by
      have h0 := h.hasLaw_inner u
      have hs0 : ((spectralScaleExponent α Γ u) ^ α⁻¹).toNNReal = 0 := by
        rw [hv0, Real.zero_rpow (inv_ne_zero h.alpha_pos.ne'), Real.toNNReal_of_nonpos le_rfl]
      rwa [hs0, TauCeti.Probability.stableMeasure_zero_scale h.alpha_mem_Ioc (by simp)] at h0
    exact hlaw.ae_eq_of_dirac
  · intro hae
    have hcf := h.charFun_inner u 1
    have hmap : P.map (fun ω ↦ ⟪u, Z ω⟫) = Measure.dirac 0 := by
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    rw [hmap, charFun_dirac] at hcf
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, abs_one,
      Real.one_rpow, one_mul] at hcf
    have hre := congrArg Complex.re hcf
    simp only [Complex.one_re, Complex.ofReal_re] at hre
    symm at hre
    rw [Real.exp_eq_one_iff] at hre
    linarith

/-- Positive homogeneity of `covariationNorm` under scalar multiplication. -/
theorem covariationNorm_smul {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (c : ℝ) (u : EuclideanSpace ℝ ι) :
    covariationNorm α P (fun ω ↦ c * ⟪u, Z ω⟫) =
      |c| * covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) := by
  have hcu : (fun ω ↦ c * ⟪u, Z ω⟫) = fun ω ↦ ⟪c • u, Z ω⟫ :=
    funext fun ω ↦ by rw [inner_smul_left, RCLike.conj_to_real]
  rw [hcu, covariationNorm_eq_spectralScaleExponent h hα (c • u),
    covariationNorm_eq_spectralScaleExponent h hα u, spectralScaleExponent_smul,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) α) (spectralScaleExponent_nonneg α Γ u),
    ← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ h.alpha_pos.ne', Real.rpow_one]

/-- Triangle inequality for `covariationNorm` on linear projections (`1 < α`). -/
theorem covariationNorm_add_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) :
    covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫ + ⟪v, Z ω⟫) ≤
      covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) + covariationNorm α P (fun ω ↦ ⟪v, Z ω⟫) := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  have huv : (fun ω ↦ ⟪u, Z ω⟫ + ⟪v, Z ω⟫) = fun ω ↦ ⟪u + v, Z ω⟫ :=
    funext fun ω ↦ (inner_add_left u v (Z ω)).symm
  rw [huv, covariationNorm_eq_spectralScaleExponent h hα (u + v),
    covariationNorm_eq_spectralScaleExponent h hα u,
    covariationNorm_eq_spectralScaleExponent h hα v]
  exact spectralScaleExponent_rpow_inv_add_le hα.le u v

/-- **Hölder / covariation inequality**: for any multivariate `SαS` vector with `1 < α` and
directions `u, v`, `|covariation P ⟪u, Z⟫ ⟪v, Z⟫| ≤ covariationNorm α P ⟪u, Z⟫ *
covariationNorm α P ⟪v, Z⟫ ^ (α - 1)`. -/
theorem abs_covariation_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {Γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1)}
    {Z : Ω → EuclideanSpace ℝ ι} (h : IsMultivariateSAS P α Γ Z) (hα : 1 < α)
    (u v : EuclideanSpace ℝ ι) :
    |covariation P (fun ω ↦ ⟪u, Z ω⟫) (fun ω ↦ ⟪v, Z ω⟫)| ≤
      covariationNorm α P (fun ω ↦ ⟪u, Z ω⟫) *
        covariationNorm α P (fun ω ↦ ⟪v, Z ω⟫) ^ (α - 1) := by
  let _ := h.isSymmetricSpectralMeasure.isFiniteMeasure
  rw [covariation_eq_spectralCovariation h hα u v,
    covariationNorm_eq_spectralScaleExponent h hα u,
    covariationNorm_eq_spectralScaleExponent h hα v,
    ← Real.rpow_mul (spectralScaleExponent_nonneg α Γ v)]
  let A := (spectralScaleExponent α Γ u) ^ α⁻¹
  let B := (spectralScaleExponent α Γ v) ^ (α⁻¹ * (α - 1))
  change |spectralCovariation α Γ u v| ≤ A * B
  rcases (spectralScaleExponent_nonneg α Γ u).eq_or_lt with hu0 | hu_pos
  · have hu0' : spectralScaleExponent α Γ u = 0 := hu0.symm
    rw [spectralScaleExponent_def] at hu0'
    have hae := (integral_eq_zero_iff_of_nonneg (fun s ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_inner_rpow_of_finite h.alpha_pos.le Γ u)).mp hu0'
    have hsc0 : spectralCovariation α Γ u v = 0 := by
      rw [spectralCovariation_def]
      refine integral_eq_zero_of_ae (hae.mono fun s hs ↦ ?_)
      simp [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) h.alpha_pos.ne').mp hs)]
    rw [hsc0, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ u) _)
      (Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ v) _)
  rcases (spectralScaleExponent_nonneg α Γ v).eq_or_lt with hv0 | hv_pos
  · have hv0' : spectralScaleExponent α Γ v = 0 := hv0.symm
    rw [spectralScaleExponent_def] at hv0'
    have hae := (integral_eq_zero_iff_of_nonneg (fun s ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integrable_abs_inner_rpow_of_finite h.alpha_pos.le Γ v)).mp hv0'
    have hsc0 : spectralCovariation α Γ u v = 0 := by
      rw [spectralCovariation_def]
      refine integral_eq_zero_of_ae (hae.mono fun s hs ↦ ?_)
      simp [abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) h.alpha_pos.ne').mp hs)]
    rw [hsc0, abs_zero]
    exact mul_nonneg (Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ u) _)
      (Real.rpow_nonneg (spectralScaleExponent_nonneg α Γ v) _)
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hu_pos _
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hv_pos _
  let q : ℝ := α / (α - 1)
  have hpq : α.HolderConjugate q := Real.holderConjugate_iff.mpr
    ⟨hα, by dsimp [q]; field_simp [(sub_pos.mpr hα).ne']; ring⟩
  have hAα : A ^ α = spectralScaleExponent α Γ u := by
    dsimp [A]; rw [← Real.rpow_mul hu_pos.le, inv_mul_cancel₀ h.alpha_pos.ne', Real.rpow_one]
  have hBq : B ^ q = spectralScaleExponent α Γ v := by
    dsimp [B, q]
    rw [← Real.rpow_mul hv_pos.le,
      show α⁻¹ * (α - 1) * (α / (α - 1)) = 1 by field_simp [h.alpha_pos.ne', (sub_pos.mpr hα).ne'],
      Real.rpow_one]
  have h_le : ∀ s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      |⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1)| / (A * B) ≤
        |⟪u, s.val⟫| ^ α / (α * spectralScaleExponent α Γ u) +
          |⟪v, s.val⟫| ^ α / (q * spectralScaleExponent α Γ v) := fun s ↦ by
    have hY := Real.young_inequality (|⟪u, s.val⟫| / A) (|⟪v, s.val⟫| ^ (α - 1) / B) hpq
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hA_pos.le),
      abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hB_pos.le)] at hY
    rw [abs_mul, abs_signedPower_of_pos (sub_pos.mpr hα)]
    have hlhs : |⟪u, s.val⟫| * |⟪v, s.val⟫| ^ (α - 1) / (A * B) =
        (|⟪u, s.val⟫| / A) * (|⟪v, s.val⟫| ^ (α - 1) / B) := by ring
    have hr1 : (|⟪u, s.val⟫| / A) ^ α / α = |⟪u, s.val⟫| ^ α /
        (α * spectralScaleExponent α Γ u) := by
      rw [Real.div_rpow (abs_nonneg _) hA_pos.le, hAα]; ring
    have hr2 : (|⟪v, s.val⟫| ^ (α - 1) / B) ^ q / q =
        |⟪v, s.val⟫| ^ α / (q * spectralScaleExponent α Γ v) := by
      rw [Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hB_pos.le, hBq,
        ← Real.rpow_mul (abs_nonneg _),
        show (α - 1) * q = α by dsimp [q]; field_simp [(sub_pos.mpr hα).ne']]
      ring
    rw [hr1, hr2] at hY
    rwa [hlhs]
  have hint_lhs : Integrable (fun s : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      |⟪u, s.val⟫ * signedPower ⟪v, s.val⟫ (α - 1)| / (A * B)) Γ :=
    ((integrable_spectralCovariation hα.le Γ u v).abs).div_const _
  have hint_r1 := (integrable_abs_inner_rpow_of_finite h.alpha_pos.le Γ u).div_const
    (α * spectralScaleExponent α Γ u)
  have hint_r2 := (integrable_abs_inner_rpow_of_finite h.alpha_pos.le Γ v).div_const
    (q * spectralScaleExponent α Γ v)
  have hint_mono := integral_mono hint_lhs (hint_r1.add hint_r2) h_le
  simp_rw [Pi.add_apply] at hint_mono
  rw [integral_div, integral_add hint_r1 hint_r2, integral_div, integral_div,
    ← spectralScaleExponent_def, ← spectralScaleExponent_def,
    div_mul_cancel_right₀ hu_pos.ne', div_mul_cancel_right₀ hv_pos.ne',
    hpq.inv_add_inv_eq_one, div_le_one (mul_pos hA_pos hB_pos)] at hint_mono
  rw [spectralCovariation_def]
  exact (abs_integral_le_integral_abs).trans hint_mono

end Properties

end PaperLib.ProbabilityTheory

