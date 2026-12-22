module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Optimal Sub-Gaussian Variance Proxy and Strictly Sub-Gaussian Random Variables

This module defines the optimal sub-Gaussian variance proxy `ProbabilityTheory.optimalVarianceProxy`
of a real-valued random variable on a measure space and the strict sub-Gaussianity predicate
`ProbabilityTheory.IsStrictlySubgaussian` characterizing equality between the optimal variance proxy
and the variance.

## Main declarations

- `ProbabilityTheory.optimalVarianceProxy`, `ProbabilityTheory.optimalVarianceProxy_def`:
  extended nonnegative infimum of variance proxies `c : ℝ≥0` for which `X - ∫ y, X y ∂μ` has a
  `c`-sub-Gaussian moment-generating function.
- `ProbabilityTheory.optimalVarianceProxy_lt_top_iff_exists`,
  `ProbabilityTheory.optimalVarianceProxy_eq_top_iff`: finiteness characterization.
- `ProbabilityTheory.hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le`,
  `ProbabilityTheory.optimalVarianceProxy_eq_of_isLeast`: infimum attainment (closedness of the set
  of valid variance proxies) and least-element characterization.
- `ProbabilityTheory.variance_le_optimalVarianceProxy`,
  `ProbabilityTheory.optimalVarianceProxy_eq_zero_iff`: lower bound by the variance and
  characterization of vanishing optimal variance proxy.
- `ProbabilityTheory.optimalVarianceProxy_congr_ae`,
  `ProbabilityTheory.optimalVarianceProxy_add_const`,
  `ProbabilityTheory.optimalVarianceProxy_const_add`,
  `ProbabilityTheory.optimalVarianceProxy_sub_const`,
  `ProbabilityTheory.optimalVarianceProxy_neg`,
  `ProbabilityTheory.optimalVarianceProxy_const_mul`,
  `ProbabilityTheory.optimalVarianceProxy_mul_const`,
  `ProbabilityTheory.optimalVarianceProxy_id_map`,
  `ProbabilityTheory.optimalVarianceProxy_of_hasLaw`,
  `ProbabilityTheory.optimalVarianceProxy_add_le_of_indepFun`,
  `ProbabilityTheory.optimalVarianceProxy_le_of_mem_Icc`:
  a.e. congruence, affine scaling/translation invariance, pushforward/law invariance, independent
  subadditivity, and Hoeffding's bounded-range upper bound.
- `ProbabilityTheory.IsStrictlySubgaussian`, `ProbabilityTheory.isStrictlySubgaussian_def`,
  `ProbabilityTheory.isStrictlySubgaussian_iff`,
  `ProbabilityTheory.isStrictlySubgaussian_iff_hasSubgaussianMGF_variance`,
  `ProbabilityTheory.IsStrictlySubgaussian.hasSubgaussianMGF`,
  `ProbabilityTheory.IsStrictlySubgaussian.lt_top`,
  `ProbabilityTheory.isStrictlySubgaussian_const_mul_add`,
  `ProbabilityTheory.isStrictlySubgaussian_of_hasLaw`,
  `ProbabilityTheory.IsStrictlySubgaussian.add_of_indepFun`,
  `ProbabilityTheory.isStrictlySubgaussian_sum_of_iIndepFun`:
  strict sub-Gaussianity, MGF attainment at the variance, affine/law invariance, and closure under
  independent sums.
- `ProbabilityTheory.optimalVarianceProxy_id_gaussianReal`,
  `ProbabilityTheory.isStrictlySubgaussian_id_gaussianReal`,
  `ProbabilityTheory.isStrictlySubgaussian_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.optimalVarianceProxy_id_expMeasure`,
  `ProbabilityTheory.not_isStrictlySubgaussian_id_expMeasure`,
  `ProbabilityTheory.not_isStrictlySubgaussian_of_hasLaw_expMeasure`,
  `ProbabilityTheory.isStrictlySubgaussian_rademacher_witness`,
  `ProbabilityTheory.exists_subgaussian_not_isStrictlySubgaussian`:
  canonical Gaussian, exponential, Rademacher, and asymmetric Bernoulli separation witnesses.

## References

* Mathias Barreto, Olivier Marchal, Julyan Arbel, *Optimal sub-Gaussian variance proxy for
  truncated Gaussian and exponential random variables*, arXiv:2403.08628 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Optimal Sub-Gaussian Variance Proxy -/

section OptimalVarianceProxy

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω} {c : ℝ≥0}

/-- The **optimal sub-Gaussian variance proxy** of a real-valued random variable `X` with respect
to a measure `μ`, defined in `ℝ≥0∞` as the infimum of all variance proxies `c : ℝ≥0` for which the
centered variable `ω ↦ X ω - ∫ y, X y ∂μ` satisfies `HasSubgaussianMGF · c μ`. It takes the value
`⊤` when `X` is not sub-Gaussian. -/
noncomputable def optimalVarianceProxy (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ), (c : ℝ≥0∞)

/-- Definitional unfolding of `optimalVarianceProxy`. -/
theorem optimalVarianceProxy_def (X : Ω → ℝ) (μ : Measure Ω) :
    optimalVarianceProxy X μ =
      ⨅ (c : ℝ≥0) (_ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ), (c : ℝ≥0∞) :=
  rfl

/-- The optimal variance proxy is finite if and only if the centered variable `X - ∫ y, X y ∂μ`
has a sub-Gaussian moment-generating function for some finite proxy `c : ℝ≥0`. -/
theorem optimalVarianceProxy_lt_top_iff_exists :
    optimalVarianceProxy X μ < ⊤ ↔
      ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ := by
  constructor
  · intro hlt
    by_contra! hne
    have htop : optimalVarianceProxy X μ = ⊤ := by
      simp [optimalVarianceProxy_def, hne]
    exact hlt.ne htop
  · rintro ⟨c, hc⟩
    exact (iInf₂_le c hc).trans_lt ENNReal.coe_lt_top

/-- The optimal variance proxy equals `⊤` if and only if no `c : ℝ≥0` is a valid sub-Gaussian
variance proxy for `X - ∫ y, X y ∂μ`. -/
theorem optimalVarianceProxy_eq_top_iff :
    optimalVarianceProxy X μ = ⊤ ↔
      ∀ c : ℝ≥0, ¬ HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ := by
  have hiff := optimalVarianceProxy_lt_top_iff_exists (X := X) (μ := μ)
  rw [lt_top_iff_ne_top] at hiff
  constructor
  · intro htop c hc
    exact (hiff.mpr ⟨c, hc⟩) htop
  · intro hforall
    by_contra hne
    obtain ⟨c, hc⟩ := hiff.mp hne
    exact hforall c hc

/-- **Attainment of the optimal variance proxy**: the centered variable `X - ∫ y, X y ∂μ` has a
`c`-sub-Gaussian MGF if and only if `optimalVarianceProxy X μ ≤ c`. In particular, whenever
`optimalVarianceProxy X μ < ⊤`, the infimum is attained. -/
theorem hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ ↔
      optimalVarianceProxy X μ ≤ (c : ℝ≥0∞) := by
  constructor
  · intro hc
    exact iInf₂_le c hc
  · intro hle
    obtain ⟨c₀, hc₀⟩ := optimalVarianceProxy_lt_top_iff_exists.mp (hle.trans_lt ENNReal.coe_lt_top)
    refine ⟨hc₀.integrable_exp_mul, fun t ↦ ?_⟩
    have hbound : ∀ n : ℕ, mgf (fun ω ↦ X ω - ∫ y, X y ∂μ) μ t ≤
        Real.exp (((c : ℝ) + ((n : ℝ) + 1)⁻¹) * t ^ 2 / 2) := by
      intro n
      let ε : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
      have hlt : optimalVarianceProxy X μ < ((c + ε : ℝ≥0) : ℝ≥0∞) :=
        hle.trans_lt <| ENNReal.coe_lt_coe.mpr <| lt_add_of_pos_right c <| by
          change (0 : ℝ) < ((n : ℝ) + 1)⁻¹
          positivity
      rw [optimalVarianceProxy_def, iInf_lt_iff] at hlt
      obtain ⟨c', hc'lt⟩ := hlt
      rw [iInf_lt_iff] at hc'lt
      obtain ⟨hc', hc'lt⟩ := hc'lt
      have hc'lt' : c' < c + ε := ENNReal.coe_lt_coe.mp hc'lt
      have hc'le : (c' : ℝ) ≤ (c : ℝ) + ((n : ℝ) + 1)⁻¹ :=
        NNReal.coe_le_coe.mpr hc'lt'.le
      refine (hc'.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc'le (sq_nonneg t)) zero_le_two
    have htend : Tendsto (fun n : ℕ ↦ Real.exp (((c : ℝ) + ((n : ℝ) + 1)⁻¹) * t ^ 2 / 2))
        atTop (𝓝 (Real.exp ((c : ℝ) * t ^ 2 / 2))) := by
      have hlim : Tendsto (fun n : ℕ ↦ ((c : ℝ) + ((n : ℝ) + 1)⁻¹) * t ^ 2 / 2)
          atTop (𝓝 ((c : ℝ) * t ^ 2 / 2)) := by
        have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using ((tendsto_const_nhds.add ht0).mul_const (t ^ 2)).div_const 2
      exact Real.continuous_exp.continuousAt.tendsto.comp hlim
    exact ge_of_tendsto htend (Eventually.of_forall hbound)

/-- If `X - ∫ y, X y ∂μ` is `c`-sub-Gaussian, then `optimalVarianceProxy X μ ≤ c`. -/
theorem HasSubgaussianMGF.optimalVarianceProxy_le
    (h : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ) :
    optimalVarianceProxy X μ ≤ (c : ℝ≥0∞) :=
  hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le.mp h

/-- If `X` has mean zero and is `c`-sub-Gaussian, then `optimalVarianceProxy X μ ≤ c`. -/
theorem HasSubgaussianMGF.optimalVarianceProxy_le_of_integral_eq_zero
    (h : HasSubgaussianMGF X c μ) (h0 : ∫ y, X y ∂μ = 0) :
    optimalVarianceProxy X μ ≤ (c : ℝ≥0∞) := by
  apply HasSubgaussianMGF.optimalVarianceProxy_le
  simpa [h0] using h

/-- If `optimalVarianceProxy X μ ≤ c`, then `X - ∫ y, X y ∂μ` has a `c`-sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_of_optimalVarianceProxy_le
    (h : optimalVarianceProxy X μ ≤ (c : ℝ≥0∞)) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ :=
  hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le.mpr h

/-- Least-element characterization of `optimalVarianceProxy`: if `c₀` is a valid variance proxy
for `X - ∫ y, X y ∂μ` and lies below every valid variance proxy, then `optimalVarianceProxy X μ =
c₀`. -/
theorem optimalVarianceProxy_eq_of_isLeast {c₀ : ℝ≥0}
    (h0 : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c₀ μ)
    (hmin : ∀ c : ℝ≥0, HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ → c₀ ≤ c) :
    optimalVarianceProxy X μ = (c₀ : ℝ≥0∞) :=
  le_antisymm h0.optimalVarianceProxy_le
    (le_iInf₂ fun c hc ↦ ENNReal.coe_le_coe.mpr (hmin c hc))

@[simp]
theorem optimalVarianceProxy_zero_measure :
    optimalVarianceProxy X (0 : Measure Ω) = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le.mp ?_
  rw [HasSubgaussianMGF_iff_kernel]
  exact ⟨by simp, by simp⟩

@[simp]
theorem optimalVarianceProxy_zero [IsZeroOrProbabilityMeasure μ] :
    optimalVarianceProxy (0 : Ω → ℝ) μ = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le.mp
    (by rcases isZeroOrProbabilityMeasure_iff.mp ‹_› with h | h <;> simp [h])

@[simp]
theorem optimalVarianceProxy_const [IsProbabilityMeasure μ] (a : ℝ) :
    optimalVarianceProxy (fun _ : Ω ↦ a) μ = 0 := by
  rw [← nonpos_iff_eq_zero]
  refine hasSubgaussianMGF_sub_integral_iff_optimalVarianceProxy_le.mp ?_
  simp

/-- Almost everywhere equal random variables have the same optimal variance proxy. -/
theorem optimalVarianceProxy_congr_ae (h : X =ᵐ[μ] Y) :
    optimalVarianceProxy X μ = optimalVarianceProxy Y μ := by
  have hint : ∫ y, X y ∂μ = ∫ y, Y y ∂μ := integral_congr_ae h
  have hsub : (fun ω ↦ X ω - ∫ y, X y ∂μ) =ᵐ[μ] fun ω ↦ Y ω - ∫ y, Y y ∂μ := by
    filter_upwards [h] with ω hω
    simp [hω, hint]
  simp only [optimalVarianceProxy_def]
  congr 1 with c
  have heq : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ =
      HasSubgaussianMGF (fun ω ↦ Y ω - ∫ y, Y y ∂μ) c μ :=
    propext ⟨fun hc ↦ hc.congr hsub, fun hc ↦ hc.congr hsub.symm⟩
  simp [heq]

/-- If `optimalVarianceProxy X μ < ⊤` on a probability space, then `X` belongs to `Lᵖ(μ)` for every
finite `p : ℝ≥0`. -/
theorem memLp_of_optimalVarianceProxy_lt_top [IsProbabilityMeasure μ]
    (h : optimalVarianceProxy X μ < ⊤) (p : ℝ≥0) :
    MemLp X p μ := by
  obtain ⟨c, hc⟩ := optimalVarianceProxy_lt_top_iff_exists.mp h
  have hsub : MemLp (fun ω ↦ X ω - ∫ y, X y ∂μ) p μ := hc.memLp p
  have hadd := hsub.add (memLp_const (∫ y, X y ∂μ))
  have hfun : ((fun ω ↦ X ω - ∫ y, X y ∂μ) + fun _ ↦ ∫ y, X y ∂μ) = X := by
    ext ω
    simp
  rwa [hfun] at hadd

/-- If `optimalVarianceProxy X μ < ⊤` on a probability space, then `X` is `μ`-integrable. -/
theorem integrable_of_optimalVarianceProxy_lt_top [IsProbabilityMeasure μ]
    (h : optimalVarianceProxy X μ < ⊤) :
    Integrable X μ :=
  memLp_one_iff_integrable.mp (memLp_of_optimalVarianceProxy_lt_top h 1)

/-- If `optimalVarianceProxy X μ < ⊤`, then `X` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_optimalVarianceProxy_lt_top
    (h : optimalVarianceProxy X μ < ⊤) :
    AEStronglyMeasurable X μ := by
  obtain ⟨c, hc⟩ := optimalVarianceProxy_lt_top_iff_exists.mp h
  have hsub := hc.aestronglyMeasurable
  have hadd := hsub.add (aestronglyMeasurable_const (b := ∫ y, X y ∂μ))
  have hfun : ((fun ω ↦ X ω - ∫ y, X y ∂μ) + fun _ ↦ ∫ y, X y ∂μ) = X := by
    ext ω
    simp
  rwa [hfun] at hadd

/-- On a probability space, the variance of a random variable is bounded above by its optimal
sub-Gaussian variance proxy: `ENNReal.ofReal (Var[X; μ]) ≤ optimalVarianceProxy X μ`. -/
theorem variance_le_optimalVarianceProxy [IsProbabilityMeasure μ] :
    ENNReal.ofReal (Var[X; μ]) ≤ optimalVarianceProxy X μ := by
  by_cases htop : optimalVarianceProxy X μ = ⊤
  · simp [htop]
  have hlt : optimalVarianceProxy X μ < ⊤ := lt_top_iff_ne_top.mpr htop
  have hXmeas : AEStronglyMeasurable X μ :=
    aestronglyMeasurable_of_optimalVarianceProxy_lt_top hlt
  lift optimalVarianceProxy X μ to ℝ≥0 using htop with c hc
  have hsg : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ :=
    hasSubgaussianMGF_of_optimalVarianceProxy_le hc.symm.le
  have hvar : Var[X; μ] ≤ (c : ℝ) := by
    rw [← variance_sub_const hXmeas (∫ y, X y ∂μ)]
    exact hsg.variance_le
  exact ENNReal.ofReal_le_of_le_toReal (by simpa using hvar)

/-- On a probability space, `optimalVarianceProxy X μ = 0` if and only if `X` is almost surely equal
to its expectation (equivalently, almost surely constant). -/
theorem optimalVarianceProxy_eq_zero_iff_ae_eq_integral [IsProbabilityMeasure μ] :
    optimalVarianceProxy X μ = 0 ↔ X =ᵐ[μ] fun _ ↦ ∫ y, X y ∂μ := by
  constructor
  · intro h0
    have hsg : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) 0 μ :=
      hasSubgaussianMGF_of_optimalVarianceProxy_le (by simp [h0])
    filter_upwards [hsg.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
    exact sub_eq_zero.mp hω
  · intro hae
    have hcongr : optimalVarianceProxy X μ = optimalVarianceProxy (fun _ ↦ ∫ y, X y ∂μ) μ :=
      optimalVarianceProxy_congr_ae hae
    rw [hcongr, optimalVarianceProxy_const]

/-- On a probability space, `optimalVarianceProxy X μ = 0` if and only if `X` is almost surely
constant. -/
theorem optimalVarianceProxy_eq_zero_iff [IsProbabilityMeasure μ] :
    optimalVarianceProxy X μ = 0 ↔ ∃ a : ℝ, X =ᵐ[μ] fun _ ↦ a := by
  constructor
  · intro h0
    exact ⟨∫ y, X y ∂μ, optimalVarianceProxy_eq_zero_iff_ae_eq_integral.mp h0⟩
  · rintro ⟨a, ha⟩
    rw [optimalVarianceProxy_congr_ae ha, optimalVarianceProxy_const]

private lemma hasSubgaussianMGF_add_const_iff [IsProbabilityMeasure μ] (a : ℝ) :
    HasSubgaussianMGF (fun ω ↦ (X ω + a) - ∫ y, (X y + a) ∂μ) c μ ↔
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ := by
  constructor
  · intro h
    have hXint : Integrable X μ := by
      have h1 : Integrable (fun ω ↦ (X ω + a) - ∫ y, (X y + a) ∂μ) μ := h.integrable
      have h2 := h1.add (integrable_const ((∫ y, (X y + a) ∂μ) - a))
      have hfun : ((fun ω ↦ (X ω + a) - ∫ y, (X y + a) ∂μ) +
          fun _ ↦ (∫ y, (X y + a) ∂μ) - a) = X := by
        ext ω
        simp only [Pi.add_apply]
        ring
      rwa [hfun] at h2
    have hint : ∫ y, (X y + a) ∂μ = (∫ y, X y ∂μ) + a := by
      simp [integral_add hXint (integrable_const a)]
    simpa [hint] using h
  · intro h
    have hXint : Integrable X μ := by
      have h1 : Integrable (fun ω ↦ X ω - ∫ y, X y ∂μ) μ := h.integrable
      have h2 := h1.add (integrable_const (∫ y, X y ∂μ))
      have hfun : ((fun ω ↦ X ω - ∫ y, X y ∂μ) + fun _ ↦ ∫ y, X y ∂μ) = X := by
        ext ω
        simp
      rwa [hfun] at h2
    have hint : ∫ y, (X y + a) ∂μ = (∫ y, X y ∂μ) + a := by
      simp [integral_add hXint (integrable_const a)]
    simpa [hint] using h

/-- Translation invariance of `optimalVarianceProxy` on a probability space. -/
@[simp]
theorem optimalVarianceProxy_add_const [IsProbabilityMeasure μ] (a : ℝ) :
    optimalVarianceProxy (fun ω ↦ X ω + a) μ = optimalVarianceProxy X μ := by
  simp only [optimalVarianceProxy_def]
  congr 1 with c
  simp [hasSubgaussianMGF_add_const_iff a]

/-- Left translation invariance of `optimalVarianceProxy` on a probability space. -/
@[simp]
theorem optimalVarianceProxy_const_add [IsProbabilityMeasure μ] (a : ℝ) :
    optimalVarianceProxy (fun ω ↦ a + X ω) μ = optimalVarianceProxy X μ := by
  simp [add_comm a]

/-- Right subtraction invariance of `optimalVarianceProxy` on a probability space. -/
@[simp]
theorem optimalVarianceProxy_sub_const [IsProbabilityMeasure μ] (a : ℝ) :
    optimalVarianceProxy (fun ω ↦ X ω - a) μ = optimalVarianceProxy X μ := by
  simp [sub_eq_add_neg]

/-- Negation invariance of `optimalVarianceProxy` on any measure space. -/
@[simp]
theorem optimalVarianceProxy_neg :
    optimalVarianceProxy (-X) μ = optimalVarianceProxy X μ := by
  have hint : ∫ y, -X y ∂μ = -∫ y, X y ∂μ := integral_neg X
  have hsub : (fun ω ↦ (-X) ω - ∫ y, (-X) y ∂μ) = -fun ω ↦ X ω - ∫ y, X y ∂μ := by
    ext ω
    change -X ω - ∫ y, -X y ∂μ = -(X ω - ∫ y, X y ∂μ)
    rw [hint]
    ring
  have heq : ∀ c : ℝ≥0,
      HasSubgaussianMGF (fun ω ↦ (-X) ω - ∫ y, (-X) y ∂μ) c μ ↔
        HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ := by
    intro c
    rw [hsub]
    refine ⟨fun h ↦ ?_, fun h ↦ h.neg⟩
    simpa using h.neg
  simp only [optimalVarianceProxy_def]
  congr 1 with c
  simp only [heq c]

/-- Quadratic homogeneity of `optimalVarianceProxy` under scalar multiplication on a probability
space:
`optimalVarianceProxy (fun ω ↦ b * X ω) μ = ENNReal.ofReal (b ^ 2) * optimalVarianceProxy X μ`. -/
theorem optimalVarianceProxy_const_mul [IsProbabilityMeasure μ] (b : ℝ) :
    optimalVarianceProxy (fun ω ↦ b * X ω) μ =
      ENNReal.ofReal (b ^ 2) * optimalVarianceProxy X μ := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [optimalVarianceProxy_const]
  have hint : ∫ y, b * X y ∂μ = b * ∫ y, X y ∂μ := integral_const_mul b X
  have hsub : (fun ω ↦ b * X ω - ∫ y, b * X y ∂μ) = fun ω ↦ b * (X ω - ∫ y, X y ∂μ) := by
    ext ω
    rw [hint]
    ring
  have hb2pos : 0 < ENNReal.ofReal (b ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hb)
  by_cases htop : optimalVarianceProxy X μ = ⊤
  · rw [htop, ENNReal.mul_top hb2pos.ne']
    rw [optimalVarianceProxy_eq_top_iff] at htop ⊢
    intro c hc
    rw [hsub] at hc
    have hinv : HasSubgaussianMGF (fun ω ↦ b⁻¹ * (b * (X ω - ∫ y, X y ∂μ)))
        (⟨(b⁻¹) ^ 2, sq_nonneg b⁻¹⟩ * c) μ := hc.const_mul b⁻¹
    have hsimp : (fun ω ↦ b⁻¹ * (b * (X ω - ∫ y, X y ∂μ))) = fun ω ↦ X ω - ∫ y, X y ∂μ := by
      ext ω
      field_simp [hb]
    rw [hsimp] at hinv
    exact htop _ hinv
  · lift optimalVarianceProxy X μ to ℝ≥0 using htop with c₀ hc₀
    have hsg₀ : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c₀ μ :=
      hasSubgaussianMGF_of_optimalVarianceProxy_le hc₀.symm.le
    let b₂ : ℝ≥0 := ⟨b ^ 2, sq_nonneg b⟩
    have hb₂ : ENNReal.ofReal (b ^ 2) = (b₂ : ℝ≥0∞) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg b)]
      rfl
    rw [hb₂, ← ENNReal.coe_mul]
    refine optimalVarianceProxy_eq_of_isLeast (c₀ := b₂ * c₀) ?_ ?_
    · rw [hsub]
      exact hsg₀.const_mul b
    · intro c hc
      rw [hsub] at hc
      have hinv : HasSubgaussianMGF (fun ω ↦ b⁻¹ * (b * (X ω - ∫ y, X y ∂μ)))
          (⟨(b⁻¹) ^ 2, sq_nonneg b⁻¹⟩ * c) μ := hc.const_mul b⁻¹
      have hsimp : (fun ω ↦ b⁻¹ * (b * (X ω - ∫ y, X y ∂μ))) = fun ω ↦ X ω - ∫ y, X y ∂μ := by
        ext ω
        field_simp [hb]
      rw [hsimp] at hinv
      have hle : (c₀ : ℝ≥0∞) ≤ (⟨(b⁻¹) ^ 2, sq_nonneg b⁻¹⟩ * c : ℝ≥0) := by
        rw [hc₀]
        exact hinv.optimalVarianceProxy_le
      have hle' : (c₀ : ℝ) ≤ (b⁻¹) ^ 2 * (c : ℝ) := by
        exact_mod_cast (ENNReal.coe_le_coe.mp hle)
      have hmul : b ^ 2 * (c₀ : ℝ) ≤ (c : ℝ) := by
        calc b ^ 2 * (c₀ : ℝ) ≤ b ^ 2 * ((b⁻¹) ^ 2 * (c : ℝ)) :=
              mul_le_mul_of_nonneg_left hle' (sq_nonneg b)
          _ = (c : ℝ) := by field_simp [hb]
      exact_mod_cast hmul

/-- Right scalar multiplication formula for `optimalVarianceProxy` on a probability space. -/
theorem optimalVarianceProxy_mul_const [IsProbabilityMeasure μ] (b : ℝ) :
    optimalVarianceProxy (fun ω ↦ X ω * b) μ =
      optimalVarianceProxy X μ * ENNReal.ofReal (b ^ 2) := by
  simp_rw [mul_comm _ b, optimalVarianceProxy_const_mul, mul_comm]

/-- Pushforward invariance of `optimalVarianceProxy`: for any `μ`-a.e. measurable `X : Ω → ℝ`,
`optimalVarianceProxy X μ = optimalVarianceProxy id (μ.map X)`. -/
theorem optimalVarianceProxy_id_map (hX : AEMeasurable X μ) :
    optimalVarianceProxy X μ = optimalVarianceProxy id (μ.map X) := by
  have hint : ∫ y, y ∂(μ.map X) = ∫ ω, X ω ∂μ := by
    simpa using integral_map hX aestronglyMeasurable_id
  have heq : ∀ c : ℝ≥0,
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) c μ ↔
        HasSubgaussianMGF (fun x : ℝ ↦ x - ∫ y, y ∂(μ.map X)) c (μ.map X) := by
    intro c
    rw [hint]
    constructor
    · intro h
      refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
      · rw [integrable_map_measure (by fun_prop) hX]
        exact h.integrable_exp_mul t
      · rw [mgf_map hX (by fun_prop)]
        exact h.mgf_le t
    · intro h
      have hcomp := h.of_map hX
      simpa [Function.comp_def] using hcomp
  simp only [optimalVarianceProxy_def]
  congr 1 with c
  simp [heq c]

/-- Law invariance of `optimalVarianceProxy`: if `X` has law `ν` under `P`, then
`optimalVarianceProxy X P = optimalVarianceProxy id ν`. -/
theorem optimalVarianceProxy_of_hasLaw {P : Measure Ω} {ν : Measure ℝ} (hX : HasLaw X ν P) :
    optimalVarianceProxy X P = optimalVarianceProxy id ν := by
  rw [optimalVarianceProxy_id_map hX.aemeasurable, hX.map_eq]

/-- Identically distributed random variables have the same optimal variance proxy. -/
theorem optimalVarianceProxy_congr_identDistrib {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} {Y : Ω' → ℝ} (hXY : IdentDistrib X Y μ μ') :
    optimalVarianceProxy X μ = optimalVarianceProxy Y μ' := by
  rw [optimalVarianceProxy_id_map hXY.aemeasurable_fst,
    optimalVarianceProxy_id_map hXY.aemeasurable_snd, hXY.map_eq]

/-- Subadditivity of `optimalVarianceProxy` for independent random variables on a probability
space. -/
theorem optimalVarianceProxy_add_le_of_indepFun [IsProbabilityMeasure μ]
    (hindep : X ⟂ᵢ[μ] Y) :
    optimalVarianceProxy (fun ω ↦ X ω + Y ω) μ ≤
      optimalVarianceProxy X μ + optimalVarianceProxy Y μ := by
  by_cases hXtop : optimalVarianceProxy X μ = ⊤
  · simp [hXtop]
  by_cases hYtop : optimalVarianceProxy Y μ = ⊤
  · simp [hYtop]
  have hXint : Integrable X μ :=
    integrable_of_optimalVarianceProxy_lt_top (lt_top_iff_ne_top.mpr hXtop)
  have hYint : Integrable Y μ :=
    integrable_of_optimalVarianceProxy_lt_top (lt_top_iff_ne_top.mpr hYtop)
  lift optimalVarianceProxy X μ to ℝ≥0 using hXtop with cX hcX
  lift optimalVarianceProxy Y μ to ℝ≥0 using hYtop with cY hcY
  have hsgX : HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) cX μ :=
    hasSubgaussianMGF_of_optimalVarianceProxy_le hcX.symm.le
  have hsgY : HasSubgaussianMGF (fun ω ↦ Y ω - ∫ y, Y y ∂μ) cY μ :=
    hasSubgaussianMGF_of_optimalVarianceProxy_le hcY.symm.le
  have hint : ∫ y, (X y + Y y) ∂μ = (∫ y, X y ∂μ) + (∫ y, Y y ∂μ) := integral_add hXint hYint
  have hindep' : (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟂ᵢ[μ] (fun ω ↦ Y ω - ∫ y, Y y ∂μ) :=
    IndepFun.comp (φ := fun x : ℝ ↦ x - ∫ y, X y ∂μ) (ψ := fun y : ℝ ↦ y - ∫ z, Y z ∂μ)
      hindep (by fun_prop) (by fun_prop)
  have hsum : HasSubgaussianMGF (fun ω ↦ (X ω + Y ω) - ∫ y, (X y + Y y) ∂μ) (cX + cY) μ := by
    have hadd := hsgX.add_of_indepFun hsgY hindep'
    convert hadd using 2 with ω
    rw [hint]
    ring
  simpa [← ENNReal.coe_add] using hsum.optimalVarianceProxy_le

/-- Hoeffding's upper bound: if `X` takes values in `[a, b]` almost surely on a probability space
and is `μ`-a.e. measurable, then `optimalVarianceProxy X μ ≤ ENNReal.ofReal (((b - a) / 2) ^ 2)`. -/
theorem optimalVarianceProxy_le_of_mem_Icc [IsProbabilityMeasure μ] {a b : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    optimalVarianceProxy X μ ≤ ENNReal.ofReal (((b - a) / 2) ^ 2) := by
  have hsg := (hasSubgaussianMGF_of_mem_Icc hm hb).optimalVarianceProxy_le
  refine hsg.trans_eq ?_
  rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
  congr 1
  ext
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, NNReal.coe_mk,
    Real.norm_eq_abs, div_pow, sq_abs]

end OptimalVarianceProxy

/-! ### 2. Strictly Sub-Gaussian Random Variables -/

section StrictlySubgaussian

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {μ : Measure Ω}

/-- A real-valued random variable `X` on `(Ω, μ)` is **strictly sub-Gaussian** if its optimal
sub-Gaussian variance proxy equals its variance:
`optimalVarianceProxy X μ = ENNReal.ofReal (Var[X; μ])`. -/
def IsStrictlySubgaussian (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  optimalVarianceProxy X μ = ENNReal.ofReal (Var[X; μ])

/-- Definitional unfolding of `IsStrictlySubgaussian`. -/
theorem isStrictlySubgaussian_def (X : Ω → ℝ) (μ : Measure Ω) :
    IsStrictlySubgaussian X μ ↔ optimalVarianceProxy X μ = ENNReal.ofReal (Var[X; μ]) :=
  Iff.rfl

/-- Equality characterization of `IsStrictlySubgaussian`. -/
theorem IsStrictlySubgaussian.eq (h : IsStrictlySubgaussian X μ) :
    optimalVarianceProxy X μ = ENNReal.ofReal (Var[X; μ]) :=
  h

/-- Every strictly sub-Gaussian random variable has finite optimal variance proxy. -/
theorem IsStrictlySubgaussian.lt_top (h : IsStrictlySubgaussian X μ) :
    optimalVarianceProxy X μ < ⊤ := by
  rw [h.eq]
  exact ENNReal.ofReal_lt_top

/-- On a probability space, a random variable is strictly sub-Gaussian if and only if its optimal
variance proxy is bounded above by its variance (the reverse inequality always holds). -/
theorem isStrictlySubgaussian_iff [IsProbabilityMeasure μ] :
    IsStrictlySubgaussian X μ ↔ optimalVarianceProxy X μ ≤ ENNReal.ofReal (Var[X; μ]) :=
  ⟨fun h ↦ h.eq.le, fun h ↦ le_antisymm h variance_le_optimalVarianceProxy⟩

/-- A strictly sub-Gaussian random variable achieves `HasSubgaussianMGF` with variance proxy equal
to its variance `⟨Var[X; μ], variance_nonneg X μ⟩`. -/
theorem IsStrictlySubgaussian.hasSubgaussianMGF (h : IsStrictlySubgaussian X μ) :
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟨Var[X; μ], variance_nonneg X μ⟩ μ := by
  apply hasSubgaussianMGF_of_optimalVarianceProxy_le
  rw [h.eq, ENNReal.ofReal_eq_coe_nnreal (variance_nonneg X μ)]
  rfl

/-- On a probability space, `X` is strictly sub-Gaussian if and only if the centered variable
`X - ∫ y, X y ∂μ` has a sub-Gaussian MGF with variance proxy equal to `Var[X; μ]`. -/
theorem isStrictlySubgaussian_iff_hasSubgaussianMGF_variance [IsProbabilityMeasure μ] :
    IsStrictlySubgaussian X μ ↔
      HasSubgaussianMGF (fun ω ↦ X ω - ∫ y, X y ∂μ) ⟨Var[X; μ], variance_nonneg X μ⟩ μ := by
  constructor
  · exact IsStrictlySubgaussian.hasSubgaussianMGF
  · intro hsg
    rw [isStrictlySubgaussian_iff]
    refine hsg.optimalVarianceProxy_le.trans_eq ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (variance_nonneg X μ)]
    rfl

/-- On a probability space, if `∫ y, X y ∂μ = 0`, then `X` is strictly sub-Gaussian if and only if
`X` has a sub-Gaussian MGF with variance proxy `Var[X; μ]`. -/
theorem isStrictlySubgaussian_iff_hasSubgaussianMGF_variance_of_integral_eq_zero
    [IsProbabilityMeasure μ] (h0 : ∫ y, X y ∂μ = 0) :
    IsStrictlySubgaussian X μ ↔
      HasSubgaussianMGF X ⟨Var[X; μ], variance_nonneg X μ⟩ μ := by
  simpa [h0] using isStrictlySubgaussian_iff_hasSubgaussianMGF_variance (X := X) (μ := μ)

/-- Every strictly sub-Gaussian random variable on a probability space belongs to `Lᵖ(μ)` for every
finite `p : ℝ≥0`. -/
theorem IsStrictlySubgaussian.memLp [IsProbabilityMeasure μ]
    (h : IsStrictlySubgaussian X μ) (p : ℝ≥0) :
    MemLp X p μ :=
  memLp_of_optimalVarianceProxy_lt_top h.lt_top p

/-- Every strictly sub-Gaussian random variable on a probability space is `μ`-integrable. -/
theorem IsStrictlySubgaussian.integrable [IsProbabilityMeasure μ]
    (h : IsStrictlySubgaussian X μ) :
    Integrable X μ :=
  integrable_of_optimalVarianceProxy_lt_top h.lt_top

/-- Every strictly sub-Gaussian random variable is `μ`-a.e. strongly measurable. -/
theorem IsStrictlySubgaussian.aestronglyMeasurable (h : IsStrictlySubgaussian X μ) :
    AEStronglyMeasurable X μ :=
  aestronglyMeasurable_of_optimalVarianceProxy_lt_top h.lt_top

@[simp]
theorem isStrictlySubgaussian_zero_measure :
    IsStrictlySubgaussian X (0 : Measure Ω) := by
  simp [IsStrictlySubgaussian]

@[simp]
theorem isStrictlySubgaussian_zero [IsZeroOrProbabilityMeasure μ] :
    IsStrictlySubgaussian (0 : Ω → ℝ) μ := by
  simp [IsStrictlySubgaussian]

@[simp]
theorem isStrictlySubgaussian_const [IsProbabilityMeasure μ] (a : ℝ) :
    IsStrictlySubgaussian (fun _ : Ω ↦ a) μ := by
  have hvar : Var[fun _ : Ω ↦ a; μ] = 0 := by
    have h0 : (fun _ : Ω ↦ a) = fun ω ↦ (0 : Ω → ℝ) ω + a := by ext; simp
    rw [h0, variance_add_const aestronglyMeasurable_zero a, variance_zero]
  simp [IsStrictlySubgaussian, hvar]

/-- Strict sub-Gaussianity is preserved under `μ`-a.e. equality. -/
theorem IsStrictlySubgaussian.congr_ae (h : IsStrictlySubgaussian X μ) (hXY : X =ᵐ[μ] Y) :
    IsStrictlySubgaussian Y μ := by
  rw [isStrictlySubgaussian_def, ← optimalVarianceProxy_congr_ae hXY, ← variance_congr hXY]
  exact h

/-- `IsStrictlySubgaussian` is invariant under `μ`-a.e. equality. -/
theorem isStrictlySubgaussian_congr_ae (hXY : X =ᵐ[μ] Y) :
    IsStrictlySubgaussian X μ ↔ IsStrictlySubgaussian Y μ :=
  ⟨fun h ↦ h.congr_ae hXY, fun h ↦ h.congr_ae hXY.symm⟩

/-- Right translation invariance of `IsStrictlySubgaussian` on a probability space. -/
@[simp]
theorem isStrictlySubgaussian_add_const_iff [IsProbabilityMeasure μ] (a : ℝ) :
    IsStrictlySubgaussian (fun ω ↦ X ω + a) μ ↔ IsStrictlySubgaussian X μ := by
  constructor
  · intro h
    have hXmeas : AEStronglyMeasurable X μ := by
      have hm : AEStronglyMeasurable (fun ω ↦ (X ω + a) - a) μ :=
        h.aestronglyMeasurable.sub aestronglyMeasurable_const
      simpa using hm
    simpa [IsStrictlySubgaussian, variance_add_const hXmeas a] using h
  · intro h
    simpa [IsStrictlySubgaussian, variance_add_const h.aestronglyMeasurable a] using h

/-- Left translation invariance of `IsStrictlySubgaussian` on a probability space. -/
@[simp]
theorem isStrictlySubgaussian_const_add_iff [IsProbabilityMeasure μ] (a : ℝ) :
    IsStrictlySubgaussian (fun ω ↦ a + X ω) μ ↔ IsStrictlySubgaussian X μ := by
  simp [add_comm a]

/-- Negation invariance of `IsStrictlySubgaussian` on any measure space. -/
@[simp]
theorem isStrictlySubgaussian_neg_iff :
    IsStrictlySubgaussian (-X) μ ↔ IsStrictlySubgaussian X μ := by
  simp [IsStrictlySubgaussian, variance_neg]

/-- Forward scaling closure of `IsStrictlySubgaussian` on a probability space (valid for all `b`,
including `b = 0`). -/
theorem IsStrictlySubgaussian.const_mul [IsProbabilityMeasure μ]
    (h : IsStrictlySubgaussian X μ) (b : ℝ) :
    IsStrictlySubgaussian (fun ω ↦ b * X ω) μ := by
  rw [isStrictlySubgaussian_def, optimalVarianceProxy_const_mul, h.eq, variance_const_mul,
    ENNReal.ofReal_mul (sq_nonneg b)]

/-- Forward affine closure of `IsStrictlySubgaussian` on a probability space (valid for all
`b, a : ℝ`). -/
theorem IsStrictlySubgaussian.const_mul_add [IsProbabilityMeasure μ]
    (h : IsStrictlySubgaussian X μ) (b a : ℝ) :
    IsStrictlySubgaussian (fun ω ↦ b * X ω + a) μ :=
  (isStrictlySubgaussian_add_const_iff a).mpr (h.const_mul b)

/-- Equivalence of `IsStrictlySubgaussian` under nondegenerate affine transformations on a
probability space. -/
theorem isStrictlySubgaussian_const_mul_add [IsProbabilityMeasure μ] {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    IsStrictlySubgaussian (fun ω ↦ b * X ω + a) μ ↔ IsStrictlySubgaussian X μ := by
  constructor
  · intro h
    have hmul : IsStrictlySubgaussian (fun ω ↦ b * X ω) μ :=
      (isStrictlySubgaussian_add_const_iff a).mp h
    have hinv := hmul.const_mul b⁻¹
    have hsimp : (fun ω ↦ b⁻¹ * (b * X ω)) = X := by
      ext ω
      field_simp [hb]
    simpa [hsimp] using hinv
  · exact fun h ↦ h.const_mul_add b a

/-- Pushforward invariance of `IsStrictlySubgaussian`: for any `μ`-a.e. measurable `X : Ω → ℝ`,
`X` is strictly sub-Gaussian under `μ` if and only if `id` is strictly sub-Gaussian under
`μ.map X`. -/
theorem isStrictlySubgaussian_id_map_iff (hX : AEMeasurable X μ) :
    IsStrictlySubgaussian X μ ↔ IsStrictlySubgaussian id (μ.map X) := by
  rw [isStrictlySubgaussian_def, isStrictlySubgaussian_def, optimalVarianceProxy_id_map hX,
    variance_id_map hX]

/-- Law invariance of `IsStrictlySubgaussian`: if `X` has law `ν` under `P` and `id` is strictly
sub-Gaussian under `ν`, then `X` is strictly sub-Gaussian under `P`. -/
theorem isStrictlySubgaussian_of_hasLaw {ν : Measure ℝ} {P : Measure Ω}
    (hX : HasLaw X ν P) (hν : IsStrictlySubgaussian id ν) :
    IsStrictlySubgaussian X P :=
  (isStrictlySubgaussian_id_map_iff hX.aemeasurable).mpr (hX.map_eq ▸ hν)

/-- Equivalence form of law invariance for `IsStrictlySubgaussian`. -/
theorem isStrictlySubgaussian_iff_of_hasLaw {ν : Measure ℝ} {P : Measure Ω}
    (hX : HasLaw X ν P) :
    IsStrictlySubgaussian X P ↔ IsStrictlySubgaussian id ν := by
  rw [isStrictlySubgaussian_id_map_iff hX.aemeasurable, hX.map_eq]

/-- Strict sub-Gaussianity is closed under sums of independent random variables on a probability
space. -/
theorem IsStrictlySubgaussian.add_of_indepFun [IsProbabilityMeasure μ]
    (hX : IsStrictlySubgaussian X μ) (hY : IsStrictlySubgaussian Y μ) (hindep : X ⟂ᵢ[μ] Y) :
    IsStrictlySubgaussian (fun ω ↦ X ω + Y ω) μ := by
  rw [isStrictlySubgaussian_iff]
  have hvar : Var[fun ω ↦ X ω + Y ω; μ] = Var[X; μ] + Var[Y; μ] :=
    hindep.variance_fun_add (hX.memLp 2) (hY.memLp 2)
  calc optimalVarianceProxy (fun ω ↦ X ω + Y ω) μ
      ≤ optimalVarianceProxy X μ + optimalVarianceProxy Y μ :=
        optimalVarianceProxy_add_le_of_indepFun hindep
    _ = ENNReal.ofReal (Var[X; μ]) + ENNReal.ofReal (Var[Y; μ]) := by rw [hX.eq, hY.eq]
    _ = ENNReal.ofReal (Var[fun ω ↦ X ω + Y ω; μ]) := by
        rw [hvar, ENNReal.ofReal_add (variance_nonneg _ _) (variance_nonneg _ _)]

/-- Strict sub-Gaussianity is closed under finite sums of mutually independent random variables
on a probability space. -/
theorem isStrictlySubgaussian_sum_of_iIndepFun [IsProbabilityMeasure μ]
    {ι : Type*} {Z : ι → Ω → ℝ} (hindep : iIndepFun Z μ) {s : Finset ι}
    (hs : ∀ i ∈ s, IsStrictlySubgaussian (Z i) μ) :
    IsStrictlySubgaussian (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
  rw [isStrictlySubgaussian_iff_hasSubgaussianMGF_variance]
  let m : ι → ℝ := fun i ↦ ∫ y, Z i y ∂μ
  let Zc : ι → Ω → ℝ := fun i ω ↦ Z i ω - m i
  have hindep' : iIndepFun Zc μ :=
    hindep.comp (fun i x ↦ x - m i) (fun _ ↦ by fun_prop)
  have hsg : ∀ i ∈ s, HasSubgaussianMGF (Zc i) ⟨Var[Z i; μ], variance_nonneg _ _⟩ μ :=
    fun i hi ↦ (hs i hi).hasSubgaussianMGF
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hindep' hsg
  have hint_sum : ∫ y, (∑ i ∈ s, Z i y) ∂μ = ∑ i ∈ s, m i :=
    integral_finsetSum s fun i hi ↦ (hs i hi).integrable
  have hfun : (fun ω ↦ (∑ i ∈ s, Z i ω) - ∫ y, (∑ i ∈ s, Z i y) ∂μ) =
      fun ω ↦ ∑ i ∈ s, Zc i ω := by
    ext ω
    rw [hint_sum]
    simp [Zc, Finset.sum_sub_distrib]
  have hmemLp : ∀ i ∈ s, MemLp (Z i) 2 μ := fun i hi ↦ (hs i hi).memLp 2
  have hpair : Set.Pairwise (↑s : Set ι) fun i j ↦ Z i ⟂ᵢ[μ] Z j :=
    fun i _ j _ hij ↦ hindep.indepFun hij
  have hfun_sum : (∑ i ∈ s, Z i) = fun ω ↦ ∑ i ∈ s, Z i ω := by
    ext ω
    simp
  have hvar : Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] = ∑ i ∈ s, Var[Z i; μ] := by
    rw [← hfun_sum]
    exact IndepFun.variance_sum hmemLp hpair
  have hc : (∑ i ∈ s, (⟨Var[Z i; μ], variance_nonneg (Z i) μ⟩ : ℝ≥0)) =
      ⟨Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ], variance_nonneg _ _⟩ := by
    apply NNReal.coe_inj.mp
    calc ((∑ i ∈ s, (⟨Var[Z i; μ], variance_nonneg (Z i) μ⟩ : ℝ≥0) : ℝ≥0) : ℝ)
        = ∑ i ∈ s, ((⟨Var[Z i; μ], variance_nonneg (Z i) μ⟩ : ℝ≥0) : ℝ) :=
          NNReal.coe_sum s _
      _ = ∑ i ∈ s, Var[Z i; μ] := rfl
      _ = Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] := hvar.symm
      _ = ((⟨Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ], variance_nonneg _ _⟩ : ℝ≥0) : ℝ) := rfl
  rw [hfun, ← hc]
  exact hsum_sg

end StrictlySubgaussian

/-! ### 3. Canonical Gaussian, Exponential, Rademacher, and Bernoulli Witnesses -/

section CanonicalWitnesses

/-- The optimal sub-Gaussian variance proxy of a real Gaussian distribution `gaussianReal m v`
equals its variance parameter `v`. -/
@[simp]
theorem optimalVarianceProxy_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    optimalVarianceProxy id (gaussianReal m v) = (v : ℝ≥0∞) := by
  refine optimalVarianceProxy_eq_of_isLeast (c₀ := v) ?_ ?_
  · refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hexp : (fun x : ℝ ↦ Real.exp (t * (id x - ∫ y, id y ∂gaussianReal m v))) =
          fun x : ℝ ↦ Real.exp (-(t * m)) * Real.exp (t * x) := by
        ext x
        simp only [id_eq]
        rw [integral_id_gaussianReal, ← Real.exp_add]
        ring_nf
      rw [hexp]
      exact (integrable_exp_mul_gaussianReal t).const_mul _
    · simp only [id_eq]
      rw [integral_id_gaussianReal]
      have hmgf : mgf (fun x : ℝ ↦ x - m) (gaussianReal m v) t =
          mgf (fun x : ℝ ↦ x) (gaussianReal m v) t * Real.exp (t * (-m)) := by
        simpa [sub_eq_add_neg] using
          mgf_add_const (X := fun x : ℝ ↦ x) (μ := gaussianReal m v) (t := t) (-m)
      rw [hmgf, mgf_fun_id_gaussianReal, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      apply le_of_eq
      ring
  · intro c hc
    have hvar : Var[fun x : ℝ ↦ id x - ∫ y, id y ∂gaussianReal m v; gaussianReal m v] ≤
        (c : ℝ) :=
      hc.variance_le
    change Var[fun ω : ℝ ↦ id ω - ∫ y, id y ∂gaussianReal m v; gaussianReal m v] ≤ (c : ℝ) at hvar
    rw [variance_sub_const aestronglyMeasurable_id _, variance_id_gaussianReal] at hvar
    exact_mod_cast hvar

/-- Every real Gaussian distribution `gaussianReal m v` is strictly sub-Gaussian. -/
theorem isStrictlySubgaussian_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsStrictlySubgaussian id (gaussianReal m v) := by
  rw [isStrictlySubgaussian_def, optimalVarianceProxy_id_gaussianReal, variance_id_gaussianReal,
    ENNReal.ofReal_coe_nnreal]

/-- Any real random variable with a Gaussian law is strictly sub-Gaussian. -/
theorem isStrictlySubgaussian_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    IsStrictlySubgaussian X P :=
  isStrictlySubgaussian_of_hasLaw hX (isStrictlySubgaussian_id_gaussianReal m v)

/-- The exponential distribution with positive rate `r > 0` has infinite optimal sub-Gaussian
variance proxy (`⊤`). -/
@[simp]
theorem optimalVarianceProxy_id_expMeasure {r : ℝ} (hr : 0 < r) :
    optimalVarianceProxy id (expMeasure r) = ⊤ := by
  rw [optimalVarianceProxy_eq_top_iff]
  intro c hc
  have hint := hc.integrable_exp_mul r
  have hexp : (fun x : ℝ ↦ Real.exp (r * (id x - ∫ y, id y ∂expMeasure r))) =
      fun x : ℝ ↦ Real.exp (-(r * r⁻¹)) * Real.exp (r * x) := by
    ext x
    simp only [id_eq]
    rw [TauCeti.Probability.integral_id_expMeasure hr, ← Real.exp_add]
    ring_nf
  rw [hexp, integrable_const_mul_iff (Real.exp_ne_zero _).isUnit] at hint
  have hlt : r < r := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mp hint
  exact lt_irrefl r hlt

/-- No positive-rate exponential distribution is strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ¬ IsStrictlySubgaussian id (expMeasure r) := by
  intro h
  have hlt := h.lt_top
  rw [optimalVarianceProxy_id_expMeasure hr] at hlt
  exact lt_irrefl ⊤ hlt

/-- No random variable with a positive-rate exponential law is strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_of_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) P) :
    ¬ IsStrictlySubgaussian X P := by
  rw [isStrictlySubgaussian_iff_of_hasLaw hX]
  exact not_isStrictlySubgaussian_id_expMeasure hr

/-- Symmetric Rademacher law on `ℝ`: equal mass `1/2` at `-1` and `1`. -/
private noncomputable def rademacherMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))

private instance : IsProbabilityMeasure rademacherMeasure := by
  constructor
  rw [rademacherMeasure]
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * (f (-1) + f 1) := by
  have hi1 : Integrable f (Measure.dirac (-1 : ℝ)) := integrable_dirac (by simp)
  have hi2 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  rw [rademacherMeasure, integral_smul_measure, integral_add_measure hi1 hi2, integral_dirac,
    integral_dirac]
  simp [one_div]

/-- Witness of a bounded non-Gaussian strictly sub-Gaussian distribution: the symmetric
Rademacher law on `{-1, 1}` has optimal variance proxy `1` and variance `1`. -/
theorem isStrictlySubgaussian_rademacher_witness :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsStrictlySubgaussian id μ ∧
      optimalVarianceProxy id μ = 1 ∧ Var[id; μ] = 1 := by
  have hm : ∫ x, x ∂rademacherMeasure = 0 := by
    rw [integral_rademacherMeasure]
    ring
  have hvar : Var[id; rademacherMeasure] = 1 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, hm, sub_zero]
    rw [integral_rademacherMeasure]
    norm_num
  have hbd : ∀ᵐ x ∂rademacherMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    simp [rademacherMeasure]
  have hle1 : optimalVarianceProxy id rademacherMeasure ≤ 1 := by
    simpa using optimalVarianceProxy_le_of_mem_Icc aemeasurable_id hbd
  have hge1 : 1 ≤ optimalVarianceProxy id rademacherMeasure := by
    simpa [hvar] using (variance_le_optimalVarianceProxy (X := id) (μ := rademacherMeasure))
  refine ⟨rademacherMeasure, inferInstance, ?_, le_antisymm hle1 hge1, hvar⟩
  rw [isStrictlySubgaussian_iff, hvar, ENNReal.ofReal_one]
  exact hle1

/-- Asymmetric Bernoulli(1/4) law on `ℝ`: mass `1/4` at `1` and `3/4` at `0`. -/
private noncomputable def bernoulliQuarterMeasure : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) + (3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)

private instance : IsProbabilityMeasure bernoulliQuarterMeasure := by
  constructor
  have h : (4 : ℝ≥0∞)⁻¹ + 3 / 4 = 1 := by
    rw [show (4 : ℝ≥0∞)⁻¹ = 1 / 4 by simp, ← ENNReal.add_div,
      show (1 : ℝ≥0∞) + 3 = 4 by norm_num, ENNReal.div_self (by norm_num) ENNReal.ofNat_ne_top]
  simpa [bernoulliQuarterMeasure] using h

private lemma integral_bernoulliQuarterMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂bernoulliQuarterMeasure = (1 / 4 : ℝ) * f 1 + (3 / 4 : ℝ) * f 0 := by
  have hi1 : Integrable f ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi2 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
  rw [bernoulliQuarterMeasure, integral_add_measure hi1 hi2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_div, smul_eq_mul]
  ring

private lemma bernoulliQuarterMeasure_not_strict :
    ¬ IsStrictlySubgaussian id bernoulliQuarterMeasure := by
  have hm : ∫ x, x ∂bernoulliQuarterMeasure = 1 / 4 := by
    rw [integral_bernoulliQuarterMeasure]
    norm_num
  have hvar : Var[id; bernoulliQuarterMeasure] = 3 / 16 := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, hm]
    rw [integral_bernoulliQuarterMeasure]
    norm_num
  intro hstrict
  have hmgf := hstrict.hasSubgaussianMGF.mgf_le 4
  rw [mgf] at hmgf
  have hmgf_val :
      ∫ x : ℝ, Real.exp (4 * (id x - ∫ y, id y ∂bernoulliQuarterMeasure))
          ∂bernoulliQuarterMeasure =
        (1 / 4 : ℝ) * Real.exp 3 + (3 / 4 : ℝ) * Real.exp (-1) := by
    simp only [id_eq, hm]
    rw [integral_bernoulliQuarterMeasure]
    ring_nf
  have hvar_coe : ((⟨Var[id; bernoulliQuarterMeasure],
      variance_nonneg id bernoulliQuarterMeasure⟩ : ℝ≥0) : ℝ) = 3 / 16 := hvar
  rw [hmgf_val] at hmgf
  change (1 / 4 : ℝ) * Real.exp 3 + (3 / 4 : ℝ) * Real.exp (-1) ≤
      Real.exp (Var[id; bernoulliQuarterMeasure] * 4 ^ 2 / 2) at hmgf
  rw [hvar] at hmgf
  have hexp3_gt : (16 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    have heq : (Real.exp 1) ^ 3 = Real.exp 3 := by
      rw [← exp_natCast_mul]
      norm_num
    linarith [show (16 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have hexp32_gt : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : Real.exp (3 / 2) ^ 2 = Real.exp 3 := by
      rw [← exp_natCast_mul]
      norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  have heq : (3 / 16 : ℝ) * 4 ^ 2 / 2 = 3 / 2 := by norm_num
  have hsq : Real.exp 3 = Real.exp (3 / 2) ^ 2 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [heq, hsq] at hmgf
  have hexp_neg : 0 < (3 / 4 : ℝ) * Real.exp (-1) := by positivity
  nlinarith [Real.exp_pos (3 / 2)]

/-- Separation witness for a bounded sub-Gaussian random variable that is not strictly
sub-Gaussian: the asymmetric Bernoulli(1/4) law satisfies
`ENNReal.ofReal (Var[id; μ]) < optimalVarianceProxy id μ < ⊤`. -/
theorem exists_subgaussian_not_isStrictlySubgaussian :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ENNReal.ofReal (Var[id; μ]) < optimalVarianceProxy id μ ∧
      optimalVarianceProxy id μ < ⊤ ∧
      ¬ IsStrictlySubgaussian id μ := by
  have hbd : ∀ᵐ x ∂bernoulliQuarterMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    simp [bernoulliQuarterMeasure]
  refine ⟨bernoulliQuarterMeasure, inferInstance, ?_, ?_, bernoulliQuarterMeasure_not_strict⟩
  · exact lt_of_le_of_ne variance_le_optimalVarianceProxy fun heq ↦
      bernoulliQuarterMeasure_not_strict
        (isStrictlySubgaussian_def id bernoulliQuarterMeasure |>.mpr heq.symm)
  · exact (optimalVarianceProxy_le_of_mem_Icc aemeasurable_id hbd).trans_lt ENNReal.ofReal_lt_top

end CanonicalWitnesses

end ProbabilityTheory
