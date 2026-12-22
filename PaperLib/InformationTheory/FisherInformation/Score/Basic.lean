module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Squared Hellinger Distance, Parametric Scores, and Fisher Information

Intrinsic squared Hellinger distance (`sqHellingerDist`), one-parameter differentiability in
quadratic mean (`HasScoreAt`), extended-real Fisher information (`fisherInfo`), smooth
reparametrization chain rules, and second-order Hellinger curvature.

## Main declarations

- `InformationTheory.sqHellingerDist`, `InformationTheory.sqHellingerDist_eq_integral_of_ac`,
  `InformationTheory.sqHellingerDist_eq_half_add_sub_integral`,
  `InformationTheory.sqHellingerDist_le_one`, `InformationTheory.sqHellingerDist_eq_zero_iff`
- `InformationTheory.HasScoreAt`, `InformationTheory.hasScoreAt_iff_hasDQMScoreAt`,
  `InformationTheory.HasScoreAt.unique`, `InformationTheory.HasScoreAt.integral_eq_zero`,
  `InformationTheory.HasScoreAt.comp_hasDerivAt`
- `InformationTheory.fisherInfo`, `InformationTheory.HasScoreAt.fisherInfo_eq`,
  `InformationTheory.HasScoreAt.toReal_fisherInfo_eq_variance`,
  `InformationTheory.HasScoreAt.fisherInfo_eq_evariance`,
  `InformationTheory.HasScoreAt.fisherInfo_comp_hasDerivAt`
- `InformationTheory.HasScoreAt.tendsto_sqHellingerDist_div_sq`,
  `InformationTheory.HasScoreAt.tendsto_sqHellingerDist_div_sq_fisherInfo`,
  `InformationTheory.HasScoreAt.tendsto_sqHellingerDist`

## References

* Anthony C. Davison, Nancy Reid, *The Tangent Exponential Model*, arXiv:2106.10496 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace InformationTheory

section SqHellingerDist
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Intrinsic squared Hellinger distance $H^2(P, Q)$ between measures $P$ and $Q$. -/
noncomputable def sqHellingerDist (P Q : Measure Ω) : ℝ := (1 / 2) *
    ∫ x, (√((P.rnDeriv (P + Q) x).toReal) - √((Q.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q)

/-- Definitional unfolding of `sqHellingerDist`. -/
lemma sqHellingerDist_def (P Q : Measure Ω) : sqHellingerDist P Q = (1 / 2) *
      ∫ x, (√((P.rnDeriv (P + Q) x).toReal) - √((Q.rnDeriv (P + Q) x).toReal)) ^ 2 ∂(P + Q) := by
  rfl

/-- The squared Hellinger distance between any two measures is nonnegative. -/
theorem sqHellingerDist_nonneg (P Q : Measure Ω) : 0 ≤ sqHellingerDist P Q :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- The squared Hellinger distance from any measure to itself vanishes. -/
@[simp] theorem sqHellingerDist_self (P : Measure Ω) : sqHellingerDist P P = 0 := by
  rw [sqHellingerDist_def]; simp

/-- Symmetry of the squared Hellinger distance: $H^2(P, Q) = H^2(Q, P)$. -/
theorem sqHellingerDist_comm (P Q : Measure Ω) : sqHellingerDist P Q = sqHellingerDist Q P := by
  rw [sqHellingerDist_def, sqHellingerDist_def, add_comm P Q]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- Relation between `sqHellingerDist` and `MeasureTheory.dqmRemainderSq` at step $0$. -/
theorem sqHellingerDist_eq_half_dqmRemainderSq_zero (P Q : Measure Ω) :
    sqHellingerDist P Q = (1 / 2) * MeasureTheory.dqmRemainderSq P Q 0 0 := by
  rw [sqHellingerDist_def, MeasureTheory.dqmRemainderSq_def]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- For finite measures $P$ and $Q$, the squared Hellinger integrand is integrable under $P + Q$. -/
theorem integrable_sqHellingerIntegrand (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    Integrable (fun x ↦ (√((P.rnDeriv (P + Q) x).toReal) -
      √((Q.rnDeriv (P + Q) x).toReal)) ^ 2) (P + Q) :=
  (MeasureTheory.integrable_dqmIntegrand P Q 0 0).congr (ae_of_all _ fun _ ↦ by dsimp only; ring)

/-- Reference-measure invariance of `sqHellingerDist` under any dominating $\sigma$-finite $\nu$. -/
theorem sqHellingerDist_eq_integral_of_ac {P Q : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {ν : Measure Ω} [SigmaFinite ν] (hP : P ≪ ν) (hQ : Q ≪ ν) : sqHellingerDist P Q =
      (1 / 2) * ∫ x, (√((P.rnDeriv ν x).toReal) - √((Q.rnDeriv ν x).toReal)) ^ 2 ∂ν := by
  rw [sqHellingerDist_eq_half_dqmRemainderSq_zero,
    MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP hQ 0 0]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- Hellinger affinity decomposition for finite measures $P$ and $Q$. -/
theorem sqHellingerDist_eq_half_add_sub_integral (P Q : Measure Ω)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sqHellingerDist P Q = (1 / 2) * (P.real Set.univ + Q.real Set.univ) -
      ∫ x, √((P.rnDeriv (P + Q) x).toReal * (Q.rnDeriv (P + Q) x).toReal) ∂(P + Q) := by
  let μ := P + Q
  have hP_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top P Set.univ))
  have hQ_int : Integrable (fun x ↦ (Q.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q Set.univ))
  have hPQ_int : Integrable (fun x ↦ (P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal) μ :=
    hP_int.add hQ_int
  have h_aff_int : Integrable (fun x ↦ √((P.rnDeriv μ x).toReal * (Q.rnDeriv μ x).toReal)) μ := by
    refine (hPQ_int.const_mul (1 / 2)).mono'
      ((Real.continuous_sqrt.measurable.comp ((Measure.measurable_rnDeriv P μ).ennreal_toReal.mul
        (Measure.measurable_rnDeriv Q μ).ennreal_toReal)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul ENNReal.toReal_nonneg]
    nlinarith [sq_nonneg (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := P.rnDeriv μ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q.rnDeriv μ x))]
  rw [sqHellingerDist_def, ← integral_const_mul]
  have h_pt : ∀ x : Ω, (1 / 2 : ℝ) * (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 =
        (1 / 2) * ((P.rnDeriv μ x).toReal + (Q.rnDeriv μ x).toReal) -
          √((P.rnDeriv μ x).toReal * (Q.rnDeriv μ x).toReal) := fun x ↦ by
    rw [Real.sqrt_mul ENNReal.toReal_nonneg]
    linarith [show (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 =
      √((P.rnDeriv μ x).toReal) ^ 2 + √((Q.rnDeriv μ x).toReal) ^ 2 -
        2 * (√((P.rnDeriv μ x).toReal) * √((Q.rnDeriv μ x).toReal)) by ring,
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := P.rnDeriv μ x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := Q.rnDeriv μ x))]
  change ∫ x, (1 / 2 : ℝ) * (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ =
    (1 / 2) * (P.real Set.univ + Q.real Set.univ) -
      ∫ x, √((P.rnDeriv μ x).toReal * (Q.rnDeriv μ x).toReal) ∂μ
  simp_rw [h_pt]
  rw [integral_sub (hPQ_int.const_mul (1 / 2)) h_aff_int, integral_const_mul,
    integral_add hP_int hQ_int,
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right Q),
    Measure.integral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' P)]

/-- Total-mass upper bound on `sqHellingerDist P Q` for finite measures $P$ and $Q$. -/
theorem sqHellingerDist_le_half_add (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    sqHellingerDist P Q ≤ (1 / 2) * (P.real Set.univ + Q.real Set.univ) := by
  rw [sqHellingerDist_eq_half_add_sub_integral]
  have hnn : 0 ≤ ∫ x, √((P.rnDeriv (P + Q) x).toReal * (Q.rnDeriv (P + Q) x).toReal) ∂(P + Q) :=
    integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  linarith

/-- For probability measures $P$ and $Q$, `sqHellingerDist P Q ≤ 1`. -/
theorem sqHellingerDist_le_one (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : sqHellingerDist P Q ≤ 1 := by
  have h := sqHellingerDist_le_half_add P Q; rw [probReal_univ, probReal_univ] at h; linarith

/-- For finite measures $P$ and $Q$, `sqHellingerDist P Q = 0` if and only if $P = Q$. -/
@[simp] theorem sqHellingerDist_eq_zero_iff {P Q : Measure Ω}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : sqHellingerDist P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun hPQ ↦ hPQ ▸ sqHellingerDist_self P⟩
  let μ := P + Q; rw [sqHellingerDist_def, mul_eq_zero] at h0
  have hae_zero : (fun x ↦ (√((P.rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (integrable_sqHellingerIntegrand P Q)).mp (h0.resolve_left (by norm_num))
  have hrn_eq : P.rnDeriv μ =ᵐ[μ] Q.rnDeriv μ := by
    filter_upwards [hae_zero, Measure.rnDeriv_lt_top P μ, Measure.rnDeriv_lt_top Q μ] with
      x hx hP_top hQ_top
    refine (ENNReal.toReal_eq_toReal_iff' hP_top.ne hQ_top.ne).mp ?_
    rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := P.rnDeriv μ x)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx), Real.sq_sqrt ENNReal.toReal_nonneg]
  calc P = μ.withDensity (P.rnDeriv μ) :=
        (Measure.withDensity_rnDeriv_eq P μ (Measure.AbsolutelyContinuous.rfl.add_right Q)).symm
    _ = μ.withDensity (Q.rnDeriv μ) := withDensity_congr_ae hrn_eq
    _ = Q := Measure.withDensity_rnDeriv_eq Q μ (Measure.AbsolutelyContinuous.rfl.add_right' P)

end SqHellingerDist

section ParametricScoreAndFisherInfo
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Parametric differentiability in quadratic mean of $P : \mathbb{R} \to \mathcal{M}(\Omega)$ at
$\theta \in \mathbb{R}$ with score $u \in L^2(P_\theta)$. -/
@[expose] def HasScoreAt (P : ℝ → Measure Ω) (θ : ℝ) (u : Lp ℝ 2 (P θ)) : Prop :=
  IsProbabilityMeasure (P θ) ∧ (∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (θ + h))) ∧
    Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u) (𝓝[≠] 0) (𝓝 0)

/-- Definitional unfolding of `HasScoreAt`. -/
lemma hasScoreAt_def (P : ℝ → Measure Ω) (θ : ℝ) (u : Lp ℝ 2 (P θ)) :
    HasScoreAt P θ u = (IsProbabilityMeasure (P θ) ∧
      (∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (θ + h))) ∧
      Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u)
        (𝓝[≠] 0) (𝓝 0)) := rfl

/-- Characterization of `HasScoreAt P θ u` by local probability-measure conditions and
quadratic-mean remainder convergence. -/
@[simp, grind =] theorem hasScoreAt_iff {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)} :
    HasScoreAt P θ u ↔ IsProbabilityMeasure (P θ) ∧
      (∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (θ + h))) ∧
      Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h u)
        (𝓝[≠] 0) (𝓝 0) := Iff.rfl

/-- Equivalence between `HasScoreAt P θ u` and `MeasureTheory.HasDQMScoreAt` along
$h \mapsto P_{\theta + h}$ when $P_\theta$ is a probability measure. -/
theorem hasScoreAt_iff_hasDQMScoreAt {P : ℝ → Measure Ω} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] {u : Lp ℝ 2 (P θ)} :
    HasScoreAt P θ u ↔ MeasureTheory.HasDQMScoreAt (fun h ↦ P (θ + h)) (P θ) u := by
  rw [hasScoreAt_iff, MeasureTheory.hasDQMScoreAt_iff]
  exact ⟨fun ⟨_, hprob, hlim⟩ ↦ ⟨by simp, hprob, hlim⟩,
    fun ⟨_, hprob, hlim⟩ ↦ ⟨inferInstance, hprob, hlim⟩⟩

/-- If $P$ admits a parametric score at $\theta$, then $P_\theta$ is a probability measure. -/
theorem HasScoreAt.isProbabilityMeasure {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : IsProbabilityMeasure (P θ) := h.1

/-- If $P$ admits a parametric score at $\theta$, $P_{\theta + t}$ is a probability measure near
$0$. -/
theorem HasScoreAt.eventually_isProbabilityMeasure {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    ∀ᶠ t in 𝓝 0, IsProbabilityMeasure (P (θ + t)) := h.2.1

/-- If $P$ admits a parametric score at $\theta$, $P_s$ is a probability measure for all $s$ in a
neighborhood of $\theta$. -/
theorem HasScoreAt.eventually_nhds_isProbabilityMeasure {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    ∀ᶠ s in 𝓝 θ, IsProbabilityMeasure (P s) := by
  have hsub : Tendsto (fun s : ℝ ↦ s - θ) (𝓝 θ) (𝓝 0) := by
    simpa only [sub_self] using (by fun_prop : Continuous fun s : ℝ ↦ s - θ).tendsto θ
  filter_upwards [hsub.eventually h.eventually_isProbabilityMeasure] with s hs
  simpa only [add_sub_cancel] using hs

/-- Normalized quadratic-mean remainder limit under `HasScoreAt`. -/
theorem HasScoreAt.tendsto_dqmRemainderSq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) :
    Tendsto (fun t ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t)) t u)
      (𝓝[≠] 0) (𝓝 0) := h.2.2

/-- Any constant probability-measure family admits parametric score $0$ everywhere. -/
theorem HasScoreAt.const (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : ℝ) :
    HasScoreAt (fun _ ↦ P₀) θ 0 :=
  hasScoreAt_iff_hasDQMScoreAt.mpr (MeasureTheory.HasDQMScoreAt.const P₀)

/-- Uniqueness of parametric scores in $L^2(P_\theta)$. -/
theorem HasScoreAt.unique {P : ℝ → Measure Ω} {θ : ℝ} {u₁ u₂ : Lp ℝ 2 (P θ)}
    (h₁ : HasScoreAt P θ u₁) (h₂ : HasScoreAt P θ u₂) : u₁ = u₂ := by
  have : IsProbabilityMeasure (P θ) := h₁.isProbabilityMeasure
  exact (hasScoreAt_iff_hasDQMScoreAt.mp h₁).unique (hasScoreAt_iff_hasDQMScoreAt.mp h₂)

/-- Every parametric score at $\theta$ has expectation zero under $P_\theta$. -/
theorem HasScoreAt.integral_eq_zero {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : ∫ x, u x ∂(P θ) = 0 := by
  have : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure
  exact (hasScoreAt_iff_hasDQMScoreAt.mp h).integral_eq_zero

/-- Every parametric score at $\theta$ belongs to `MeasureTheory.zeroMeanL2 (P θ)`. -/
theorem HasScoreAt.mem_zeroMeanL2 {P : ℝ → Measure Ω} {θ : ℝ} [IsFiniteMeasure (P θ)]
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) : u ∈ MeasureTheory.zeroMeanL2 (P θ) :=
  MeasureTheory.mem_zeroMeanL2_iff.mpr h.integral_eq_zero

private lemma dqmRemainderSq_congr_base_ae {P₁ P₂ Q₁ Q₂ : Measure Ω} {t : ℝ}
    {u₁ : Lp ℝ 2 P₁} {u₂ : Lp ℝ 2 P₂} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hu : (u₁ : Ω → ℝ) =ᵐ[P₁] u₂) :
    MeasureTheory.dqmRemainderSq P₁ Q₁ t u₁ = MeasureTheory.dqmRemainderSq P₂ Q₂ t u₂ := by
  cases hP; cases hQ; rw [Lp.ext_iff.mpr hu]

private lemma cast_lp_ae_and_norm {μ₁ μ₂ : Measure Ω} (h : μ₁ = μ₂) (u : Lp ℝ 2 μ₁) :
    ((u : Ω → ℝ) =ᵐ[μ₁] (h ▸ u : Lp ℝ 2 μ₂)) ∧ (((h ▸ u : Lp ℝ 2 μ₂) : Ω → ℝ) =ᵐ[μ₂] u) ∧
      ‖u‖ = ‖(h ▸ u : Lp ℝ 2 μ₂)‖ := by
  cases h; exact ⟨EventuallyEq.rfl, EventuallyEq.rfl, rfl⟩

/-- Local congruence of `HasScoreAt` under equality on $\mathcal{N}(\theta)$ and a.e.-equal
scores. -/
theorem HasScoreAt.congr_nhds {P₁ P₂ : ℝ → Measure Ω} {θ : ℝ}
    {u₁ : Lp ℝ 2 (P₁ θ)} {u₂ : Lp ℝ 2 (P₂ θ)} (h₁ : HasScoreAt P₁ θ u₁)
    (hP : P₁ =ᶠ[𝓝 θ] P₂) (hu : (u₁ : Ω → ℝ) =ᵐ[P₁ θ] u₂) : HasScoreAt P₂ θ u₂ := by
  have hθ : P₁ θ = P₂ θ := hP.self_of_nhds
  have hshift : Tendsto (fun t : ℝ ↦ θ + t) (𝓝 0) (𝓝 θ) := by
    simpa only [add_zero] using (by fun_prop : Continuous fun t : ℝ ↦ θ + t).tendsto 0
  have hP_shift : ∀ᶠ t in 𝓝 (0 : ℝ), P₁ (θ + t) = P₂ (θ + t) := hshift.eventually hP
  refine ⟨hθ ▸ h₁.isProbabilityMeasure, ?_, h₁.tendsto_dqmRemainderSq.congr' ?_⟩
  · filter_upwards [h₁.eventually_isProbabilityMeasure, hP_shift] with _ ht hPt; exact hPt ▸ ht
  · filter_upwards [nhdsWithin_le_nhds hP_shift] with _ hPt
    exact dqmRemainderSq_congr_base_ae hθ hPt hu ▸ rfl

/-- Equivalence of `HasScoreAt` for two families agreeing on $\mathcal{N}(\theta)$. -/
theorem hasScoreAt_congr_nhds {P₁ P₂ : ℝ → Measure Ω} {θ : ℝ}
    (hP : P₁ =ᶠ[𝓝 θ] P₂) (hθ : P₁ θ = P₂ θ) (u : Lp ℝ 2 (P₁ θ)) :
    HasScoreAt P₁ θ u ↔ HasScoreAt P₂ θ (hθ ▸ u) :=
  ⟨fun h ↦ h.congr_nhds hP (cast_lp_ae_and_norm hθ u).1,
    fun h ↦ h.congr_nhds hP.symm (cast_lp_ae_and_norm hθ u).2.1⟩

/-- Reparametrization chain rule for parametric scores along $\varphi$. -/
theorem HasScoreAt.comp_hasDerivAt {P : ℝ → Measure Ω} {φ : ℝ → ℝ} {φ' η : ℝ}
    {u : Lp ℝ 2 (P (φ η))} (hP : HasScoreAt P (φ η) u) (hφ : HasDerivAt φ φ' η) :
    HasScoreAt (fun t ↦ P (φ t)) η (φ' • u) := by
  have hP₀ : IsProbabilityMeasure (P (φ η)) := hP.isProbabilityMeasure
  let Δ : ℝ → ℝ := fun k ↦ φ (η + k) - φ η
  have hΔ_eq : ∀ k : ℝ, φ (η + k) = φ η + Δ k := fun k ↦ by dsimp [Δ]; ring
  have hΔ_tendsto : Tendsto Δ (𝓝 0) (𝓝 0) := by
    have hshift : Tendsto (fun k : ℝ ↦ η + k) (𝓝 0) (𝓝 η) := by
      simpa only [add_zero] using (by fun_prop : Continuous fun k : ℝ ↦ η + k).tendsto 0
    simpa only [Δ, Function.comp_def, sub_self] using
      (hφ.continuousAt.tendsto.comp hshift).sub (tendsto_const_nhds (x := φ η))
  have hprob_comp : ∀ᶠ k in 𝓝 0, IsProbabilityMeasure (P (φ (η + k))) := by
    filter_upwards [hΔ_tendsto.eventually hP.eventually_isProbabilityMeasure] with k hk
    rwa [hΔ_eq k]
  refine ⟨hP₀, hprob_comp, ?_⟩
  have hslope : Tendsto (fun k : ℝ ↦ k⁻¹ * Δ k) (𝓝[≠] 0) (𝓝 φ') := by
    simpa only [Δ, smul_eq_mul] using hφ.tendsto_slope_zero
  let G : ℝ → ℝ := fun δ ↦ δ⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P (φ η)) (P (φ η + δ)) δ u
  have hG_comp : Tendsto (fun k ↦ G (Δ k)) (𝓝[≠] 0) (𝓝 0) := by
    have hG0 : G 0 = 0 := by simp [G]
    have hG_cont : ContinuousAt G 0 :=
      continuousAt_iff_punctured_nhds.mpr (hG0.symm ▸ hP.tendsto_dqmRemainderSq)
    exact (hG0 ▸ hG_cont.tendsto).comp (hΔ_tendsto.mono_left nhdsWithin_le_nhds)
  have hupper_lim : Tendsto (fun k : ℝ ↦ 2 * ((k⁻¹ * Δ k) ^ 2 * G (Δ k)) +
        (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ 2 * ((k⁻¹ * Δ k) ^ 2 * G (Δ k))) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [mul_zero] using ((hslope.pow 2).mul hG_comp).const_mul 2
    have hsub : Tendsto (fun k : ℝ ↦ k⁻¹ * Δ k - φ') (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using hslope.sub (tendsto_const_nhds (x := φ'))
    have h2 : Tendsto (fun k : ℝ ↦ (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using
        ((hsub.pow 2).const_mul (1 / 2)).mul_const (‖u‖ ^ 2)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (Eventually.of_forall fun _ ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  filter_upwards [nhdsWithin_le_nhds hprob_comp, self_mem_nhdsWithin] with k hk_prob hk_ne
  have hk0 : k ≠ 0 := hk_ne
  have : IsProbabilityMeasure (P (φ η + Δ k)) := by rwa [← hΔ_eq k]
  let P₀ := P (φ η); let Q := P (φ η + Δ k); let μ := P₀ + Q
  have hPμ : P₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  let f_lhs : Ω → ℝ := fun x ↦
    (√((Q.rnDeriv μ x).toReal) - √((P₀.rnDeriv μ x).toReal) -
      (k / 2) * (φ' • u) x * √((P₀.rnDeriv μ x).toReal)) ^ 2
  let f_rem : Ω → ℝ := fun x ↦
    (√((Q.rnDeriv μ x).toReal) - √((P₀.rnDeriv μ x).toReal) -
      (Δ k / 2) * u x * √((P₀.rnDeriv μ x).toReal)) ^ 2
  let f_lin : Ω → ℝ := fun x ↦ ((Δ k - k * φ') ^ 2 / 4) * ((P₀.rnDeriv μ x).toReal * u x ^ 2)
  have hpt : ∀ᵐ x ∂μ, f_lhs x ≤ 2 * f_rem x + 2 * f_lin x := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_smul φ' u)] with x hx
    dsimp only [f_lhs, f_rem, f_lin]
    by_cases h0 : P₀.rnDeriv μ x = 0
    · simp only [h0, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, zero_mul]
      nlinarith [sq_nonneg (√((Q.rnDeriv μ x).toReal))]
    · have hx' : (φ' • u) x = φ' * u x := hx h0
      rw [hx']
      set sq := √((Q.rnDeriv μ x).toReal); set sp := √((P₀.rnDeriv μ x).toReal)
      set a := sq - sp - (Δ k / 2) * u x * sp; set b := ((Δ k - k * φ') / 2) * u x * sp
      have hsp2 : sp ^ 2 = (P₀.rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
      rw [show sq - sp - (k / 2) * (φ' * u x) * sp = a + b by dsimp [a, b]; ring,
        show ((Δ k - k * φ') ^ 2 / 4) * ((P₀.rnDeriv μ x).toReal * u x ^ 2) = b ^ 2 by
          dsimp [b]; rw [← hsp2]; ring]
      nlinarith [sq_nonneg (a - b)]
  have hint_rem : Integrable f_rem μ := MeasureTheory.integrable_dqmIntegrand P₀ Q (Δ k) u
  have hint_lin : Integrable f_lin μ :=
    ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp u).integrable_sq).const_mul _
  have hint_le : ∫ x, f_lhs x ∂μ ≤ ∫ x, (2 * f_rem x + 2 * f_lin x) ∂μ :=
    integral_mono_ae (MeasureTheory.integrable_dqmIntegrand P₀ Q k (φ' • u))
      ((hint_rem.const_mul 2).add (hint_lin.const_mul 2)) hpt
  rw [integral_add (hint_rem.const_mul 2) (hint_lin.const_mul 2), integral_const_mul,
    integral_const_mul] at hint_le
  change MeasureTheory.dqmRemainderSq P₀ Q k (φ' • u) ≤
    2 * MeasureTheory.dqmRemainderSq P₀ Q (Δ k) u + 2 * ∫ x, f_lin x ∂μ at hint_le
  have hlin_int : ∫ x, f_lin x ∂μ = ((Δ k - k * φ') ^ 2 / 4) * ‖u‖ ^ 2 := by
    dsimp only [f_lin]
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hPμ, ← Lp.integral_norm_sq_eq_norm_sq u]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  rw [hlin_int] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg k⁻¹)
  have hterm1 : k⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ Q (Δ k) u =
      (k⁻¹ * Δ k) ^ 2 * G (Δ k) := by
    by_cases hΔ0 : Δ k = 0 <;> dsimp only [G, P₀, Q] <;> [simp [hΔ0]; field_simp [hk0, hΔ0]]
  have hterm2 : k⁻¹ ^ 2 * (2 * (((Δ k - k * φ') ^ 2 / 4) * ‖u‖ ^ 2)) =
      (1 / 2) * (k⁻¹ * Δ k - φ') ^ 2 * ‖u‖ ^ 2 := by field_simp [hk0]; ring
  rw [hΔ_eq k]
  change k⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ Q k (φ' • u) ≤ _; linarith

/-- Extended-real parametric Fisher information $I_P(\theta) \in [0, \infty]$. -/
noncomputable def fisherInfo (P : ℝ → Measure Ω) (θ : ℝ) : ℝ≥0∞ := by
  classical
  exact if h : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u then ENNReal.ofReal (‖h.choose‖ ^ 2) else ∞

/-- Definitional unfolding of `fisherInfo`. -/
lemma fisherInfo_def (P : ℝ → Measure Ω) (θ : ℝ) : fisherInfo P θ = (by classical
      exact if h : ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u then
        ENNReal.ofReal (‖h.choose‖ ^ 2) else ∞) := by rfl

/-- Evaluation of `fisherInfo` when $P$ admits parametric score $u$ at $\theta$. -/
theorem HasScoreAt.fisherInfo_eq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ = ENNReal.ofReal (‖u‖ ^ 2) := by
  classical
  have hex : ∃ v : Lp ℝ 2 (P θ), HasScoreAt P θ v := ⟨u, h⟩
  rw [fisherInfo_def, dite_eq_left_of_eq_true (eq_true hex), hex.choose_spec.unique h]

/-- If $P$ admits a parametric score at $\theta$, then `fisherInfo P θ ≠ ∞`. -/
theorem HasScoreAt.fisherInfo_ne_top {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ ≠ ∞ := h.fisherInfo_eq ▸ ENNReal.ofReal_ne_top

/-- If $P$ admits a parametric score at $\theta$, then `fisherInfo P θ < ∞`. -/
theorem HasScoreAt.fisherInfo_lt_top {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ < ∞ := lt_top_iff_ne_top.mpr h.fisherInfo_ne_top

/-- If $P$ admits parametric score $u$ at $\theta$, `(fisherInfo P θ).toReal = ‖u‖ ^ 2`. -/
theorem HasScoreAt.toReal_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : (fisherInfo P θ).toReal = ‖u‖ ^ 2 := by
  rw [h.fisherInfo_eq, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Second-moment formula for `(fisherInfo P θ).toReal` under `HasScoreAt`. -/
theorem HasScoreAt.toReal_fisherInfo_eq_integral_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    (fisherInfo P θ).toReal = ∫ x, u x ^ 2 ∂(P θ) := by
  rw [h.toReal_fisherInfo, ← Lp.integral_norm_sq_eq_norm_sq u]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Zero-mean variance formula: `(fisherInfo P θ).toReal = ProbabilityTheory.variance u (P θ)`. -/
theorem HasScoreAt.toReal_fisherInfo_eq_variance {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    (fisherInfo P θ).toReal = ProbabilityTheory.variance u (P θ) := by
  rw [h.toReal_fisherInfo_eq_integral_sq,
    ProbabilityTheory.variance_of_integral_eq_zero (Lp.memLp u).aemeasurable h.integral_eq_zero]

/-- Extended-real variance formula: `fisherInfo P θ = ProbabilityTheory.evariance u (P θ)`. -/
theorem HasScoreAt.fisherInfo_eq_evariance {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (h : HasScoreAt P θ u) : fisherInfo P θ = ProbabilityTheory.evariance u (P θ) := by
  have : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure
  rw [h.fisherInfo_eq, ← h.toReal_fisherInfo, h.toReal_fisherInfo_eq_variance,
    ProbabilityTheory.ofReal_variance (Lp.memLp u)]

/-- When $P$ admits no parametric score at $\theta$, `fisherInfo P θ = ∞`. -/
theorem fisherInfo_of_not_exists_hasScoreAt {P : ℝ → Measure Ω} {θ : ℝ}
    (h : ¬ ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u) : fisherInfo P θ = ∞ := by
  classical
  rw [fisherInfo_def, dite_eq_right_of_eq_false (eq_false h)]

/-- `fisherInfo P θ ≠ ∞` if and only if $P$ admits a parametric score at $\theta$. -/
theorem fisherInfo_ne_top_iff {P : ℝ → Measure Ω} {θ : ℝ} :
    fisherInfo P θ ≠ ∞ ↔ ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u :=
  ⟨fun hne ↦ by by_contra hnot; exact hne (fisherInfo_of_not_exists_hasScoreAt hnot),
    fun ⟨_, hu⟩ ↦ hu.fisherInfo_ne_top⟩

/-- `fisherInfo P θ < ∞` if and only if $P$ admits a parametric score at $\theta$. -/
theorem fisherInfo_lt_top_iff {P : ℝ → Measure Ω} {θ : ℝ} :
    fisherInfo P θ < ∞ ↔ ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u :=
  lt_top_iff_ne_top.trans fisherInfo_ne_top_iff

/-- `fisherInfo P θ = ∞` if and only if $P$ admits no parametric score at $\theta$. -/
theorem fisherInfo_eq_top_iff {P : ℝ → Measure Ω} {θ : ℝ} :
    fisherInfo P θ = ∞ ↔ ¬ ∃ u : Lp ℝ 2 (P θ), HasScoreAt P θ u :=
  ⟨fun htop ⟨_, hu⟩ ↦ hu.fisherInfo_ne_top htop, fisherInfo_of_not_exists_hasScoreAt⟩

/-- `fisherInfo P θ = 0` if and only if $P$ admits parametric score $0$ at $\theta$. -/
@[simp] theorem fisherInfo_eq_zero_iff {P : ℝ → Measure Ω} {θ : ℝ} :
    fisherInfo P θ = 0 ↔ HasScoreAt P θ 0 := by
  refine ⟨fun h0 ↦ ?_,
    fun h0 ↦ by rw [h0.fisherInfo_eq, norm_zero, sq, mul_zero, ENNReal.ofReal_zero]⟩
  obtain ⟨u, hu⟩ := fisherInfo_ne_top_iff.mp (h0 ▸ ENNReal.zero_ne_top)
  rw [hu.fisherInfo_eq, ENNReal.ofReal_eq_zero] at h0
  rwa [norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))] at hu

/-- Any constant family of probability measures has zero Fisher information everywhere. -/
@[simp] theorem fisherInfo_const (P₀ : Measure Ω) [IsProbabilityMeasure P₀] (θ : ℝ) :
    fisherInfo (fun _ ↦ P₀) θ = 0 := fisherInfo_eq_zero_iff.mpr (HasScoreAt.const P₀ θ)

/-- Local invariance of `fisherInfo` under equality on a neighborhood of $\theta$. -/
theorem fisherInfo_congr_nhds {P₁ P₂ : ℝ → Measure Ω} {θ : ℝ}
    (hP : P₁ =ᶠ[𝓝 θ] P₂) : fisherInfo P₁ θ = fisherInfo P₂ θ := by
  have hθ : P₁ θ = P₂ θ := hP.self_of_nhds
  by_cases hex₁ : ∃ u₁ : Lp ℝ 2 (P₁ θ), HasScoreAt P₁ θ u₁
  · obtain ⟨u₁, hu₁⟩ := hex₁
    rw [hu₁.fisherInfo_eq, ((hasScoreAt_congr_nhds hP hθ u₁).mp hu₁).fisherInfo_eq,
      (cast_lp_ae_and_norm hθ u₁).2.2]
  · rw [fisherInfo_of_not_exists_hasScoreAt hex₁, fisherInfo_of_not_exists_hasScoreAt]
    exact fun ⟨u₂, hu₂⟩ ↦ hex₁ ⟨hθ.symm ▸ u₂, (hasScoreAt_congr_nhds hP.symm hθ.symm u₂).mp hu₂⟩

/-- Reparametrization chain rule: $I_{P \circ \varphi}(\eta) = (\varphi')^2 I_P(\varphi(\eta))$. -/
theorem HasScoreAt.fisherInfo_comp_hasDerivAt {P : ℝ → Measure Ω} {φ : ℝ → ℝ}
    {φ' η : ℝ} {u : Lp ℝ 2 (P (φ η))} (hP : HasScoreAt P (φ η) u) (hφ : HasDerivAt φ φ' η) :
    fisherInfo (fun t ↦ P (φ t)) η = ENNReal.ofReal (φ' ^ 2) * fisherInfo P (φ η) := by
  rw [(hP.comp_hasDerivAt hφ).fisherInfo_eq, hP.fisherInfo_eq, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ENNReal.ofReal_mul (sq_nonneg φ')]

end ParametricScoreAndFisherInfo

section HellingerCurvature
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_sq_add_sub_sq_le {b r ε : ℝ} (hε : 0 < ε) :
    |(b + r) ^ 2 - b ^ 2| ≤ ε * b ^ 2 + (1 + ε⁻¹) * r ^ 2 := by
  rw [abs_le]
  have h1 : 0 ≤ ε * (ε * b ^ 2 + (1 + ε⁻¹) * r ^ 2 - ((b + r) ^ 2 - b ^ 2)) := by
    calc ε * (ε * b ^ 2 + (1 + ε⁻¹) * r ^ 2 - ((b + r) ^ 2 - b ^ 2))
        = (ε * b - r) ^ 2 := by field_simp [hε.ne']; ring
      _ ≥ 0 := sq_nonneg _
  have h2 : 0 ≤ ε * (((b + r) ^ 2 - b ^ 2) - -(ε * b ^ 2 + (1 + ε⁻¹) * r ^ 2)) := by
    calc ε * (((b + r) ^ 2 - b ^ 2) - -(ε * b ^ 2 + (1 + ε⁻¹) * r ^ 2))
        = (ε * b + r) ^ 2 + 2 * ε * r ^ 2 := by field_simp [hε.ne']; ring
      _ ≥ 0 := by positivity
  exact ⟨by linarith [nonneg_of_mul_nonneg_right h2 hε],
    by linarith [nonneg_of_mul_nonneg_right h1 hε]⟩

/-- Infinitesimal Hellinger curvature identity:
$\lim_{h \to 0,\, h \neq 0} h^{-2} H^2(P_\theta, P_{\theta + h}) = \frac{1}{8}\|u\|^2$. -/
theorem HasScoreAt.tendsto_sqHellingerDist_div_sq {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    Tendsto (fun t ↦ t⁻¹ ^ 2 * sqHellingerDist (P θ) (P (θ + t)))
      (𝓝[≠] 0) (𝓝 ((1 / 8) * ‖u‖ ^ 2)) := by
  have hP₀ : IsProbabilityMeasure (P θ) := h.isProbabilityMeasure
  set M := (1 / 8 : ℝ) * ‖u‖ ^ 2
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * (M + 1))
  have hε : 0 < ε := by positivity
  have hM1 : 0 < M + 1 := by positivity
  have hεM : ε * M < δ / 2 := by
    calc ε * M = (δ / 2) * (M / (M + 1)) := by dsimp [ε]; field_simp [hM1.ne']
      _ < (δ / 2) * 1 := by gcongr; exact (div_lt_one hM1).mpr (by linarith)
      _ = δ / 2 := mul_one _
  have hlim_scaled : Tendsto (fun t ↦ (1 / 2) * (1 + ε⁻¹) *
      (t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + t)) t u))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero] using h.tendsto_dqmRemainderSq.const_mul ((1 / 2) * (1 + ε⁻¹))
  filter_upwards [nhdsWithin_le_nhds h.eventually_isProbabilityMeasure, self_mem_nhdsWithin,
    hlim_scaled.eventually (gt_mem_nhds (by positivity : 0 < δ / 2))] with t ht_prob ht_ne ht_D
  have : IsProbabilityMeasure (P (θ + t)) := ht_prob; have ht0 : t ≠ 0 := ht_ne
  let Q := P (θ + t); let μ := P θ + Q
  have hPμ : P θ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have h_hell_int := integrable_sqHellingerIntegrand (P θ) Q
  have h_rem_int := MeasureTheory.integrable_dqmIntegrand (P θ) Q t u
  have hb_int : Integrable (fun x ↦ (t ^ 2 / 4) * (((P θ).rnDeriv μ x).toReal * u x ^ 2)) μ :=
    ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp u).integrable_sq).const_mul (t ^ 2 / 4)
  have hb_eq : ∫ x, (t ^ 2 / 4) * (((P θ).rnDeriv μ x).toReal * u x ^ 2) ∂μ = 2 * t ^ 2 * M := by
    dsimp only [M]
    rw [integral_const_mul, integral_toReal_rnDeriv_mul hPμ, ← Lp.integral_norm_sq_eq_norm_sq u]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hint : |∫ x, (√(((P θ).rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ -
        2 * t ^ 2 * M| ≤
      ε * (2 * t ^ 2 * M) + (1 + ε⁻¹) * MeasureTheory.dqmRemainderSq (P θ) Q t u := by
    rw [← hb_eq, ← integral_sub h_hell_int hb_int]
    refine abs_integral_le_integral_abs.trans ?_
    rw [MeasureTheory.dqmRemainderSq_def, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hb_int.const_mul ε) (h_rem_int.const_mul (1 + ε⁻¹))]
    refine integral_mono (h_hell_int.sub hb_int).abs
      ((hb_int.const_mul ε).add (h_rem_int.const_mul (1 + ε⁻¹))) fun x ↦ ?_
    dsimp only
    set sp := √(((P θ).rnDeriv μ x).toReal); set sq := √((Q.rnDeriv μ x).toReal)
    set b := (t / 2) * u x * sp; set r := sq - sp - b
    have hsp2 : sp ^ 2 = ((P θ).rnDeriv μ x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    rw [show (sp - sq) ^ 2 = (b + r) ^ 2 by dsimp [r]; ring,
      show (t ^ 2 / 4) * (((P θ).rnDeriv μ x).toReal * u x ^ 2) = b ^ 2 by
        dsimp [b]; rw [← hsp2]; ring]
    exact abs_sq_add_sub_sq_le hε
  have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (1 / 2 : ℝ) * t⁻¹ ^ 2)
  rw [Real.dist_eq, sqHellingerDist_def]
  have h_lhs : (1 / 2 : ℝ) * t⁻¹ ^ 2 *
      |∫ x, (√(((P θ).rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ - 2 * t ^ 2 * M| =
      |t⁻¹ ^ 2 * ((1 / 2) * ∫ x,
        (√(((P θ).rnDeriv μ x).toReal) - √((Q.rnDeriv μ x).toReal)) ^ 2 ∂μ) - M| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * t⁻¹ ^ 2), ← abs_mul]
    congr 1; field_simp [ht0]
  have h_rhs : (1 / 2 : ℝ) * t⁻¹ ^ 2 *
      (ε * (2 * t ^ 2 * M) + (1 + ε⁻¹) * MeasureTheory.dqmRemainderSq (P θ) Q t u) =
      ε * M + (1 / 2) * (1 + ε⁻¹) *
        (t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) Q t u) := by field_simp [ht0]
  linarith

/-- Infinitesimal Hellinger curvature in terms of `(fisherInfo P θ).toReal`. -/
theorem HasScoreAt.tendsto_sqHellingerDist_div_sq_fisherInfo {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    Tendsto (fun t ↦ t⁻¹ ^ 2 * sqHellingerDist (P θ) (P (θ + t)))
      (𝓝[≠] 0) (𝓝 ((1 / 8) * (fisherInfo P θ).toReal)) :=
  h.toReal_fisherInfo ▸ h.tendsto_sqHellingerDist_div_sq

/-- Continuity in Hellinger distance at regular parameters. -/
theorem HasScoreAt.tendsto_sqHellingerDist {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (h : HasScoreAt P θ u) :
    Tendsto (fun t ↦ sqHellingerDist (P θ) (P (θ + t))) (𝓝 0) (𝓝 0) := by
  suffices ContinuousAt (fun t ↦ sqHellingerDist (P θ) (P (θ + t))) 0 by
    simpa using this.tendsto
  rw [continuousAt_iff_punctured_nhds]; simp only [add_zero, sqHellingerDist_self]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using hid.pow 2
  have hprod : Tendsto (fun t ↦ t ^ 2 * (t⁻¹ ^ 2 * sqHellingerDist (P θ) (P (θ + t))))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht2.mul h.tendsto_sqHellingerDist_div_sq
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht; field_simp [ht0]

end HellingerCurvature

end InformationTheory
