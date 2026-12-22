/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Total Variation Privacy Amplification for Measure Mixtures

This module establishes convexity-based logarithmic-exponential inequalities and total-variation
privacy amplification bounds for probability mixtures (`Measure.bind`) of pure
$(\alpha, 0)$-indistinguishable kernels. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

1. **Logarithmic-exponential convexity inequalities**: for $\delta \in [0, 1]$ and
   $\alpha \in \mathbb{R}$, $\delta \alpha \le \ln(1 + \delta (e^\alpha - 1))$, with strict
   inequality whenever $\delta \in (0, 1)$ and $\alpha \neq 0$, together with the unit-interval
   monotonicity bounds $0 \le \ln(1 + \delta (e^\alpha - 1)) \le \alpha$ for $\alpha \ge 0$.
2. **Total variation privacy amplification**: if probability measures $\mu, \nu$ on $S$ satisfy
   $d_{\mathrm{TV}}(\mu, \nu) \le \Delta$ and a measurable probability kernel
   $K : S \to \mathrm{Measure}\,\Theta$ satisfies $K(s) \approx_{\alpha, 0} K(s')$ for all
   $s, s' \in S$ ($\alpha \ge 0$), then
   $\mu \gg\!\!= K \approx_{\ln(1 + \Delta (e^\alpha - 1)), 0} \nu \gg\!\!= K$, via the
   Hahn--Jordan bound `ProbabilityTheory.abs_integral_sub_integral_le_two_mul_probTvDist`, together
   with `AEMeasurable`, `ProbabilityTheory.finTvDist` (`PMF` and `IsProbDist`), `PMF.bind`, and
   `InformationTheory.IsDifferentiallyPrivate` mechanism specializations.
3. **Boundary cases and sharpness on `Bool`**: exact equality at $\Delta = 0$, recovery of
   $(\alpha, 0)$-indistinguishability at $\Delta = 1$, and an explicit two-point sharpness theorem
   on `Bool` showing that $\ln(1 + \delta (e^\alpha - 1))$ cannot be improved for any
   $\delta \in (0, 1)$ and $\alpha > 0$ (and in particular strictly improves on $\delta \alpha$).

## Main results

- `PaperLib.InformationTheory.mul_le_log_one_add_mul_exp_sub_one`,
  `PaperLib.InformationTheory.mul_lt_log_one_add_mul_exp_sub_one`,
  `PaperLib.InformationTheory.log_one_add_mul_exp_sub_one_nonneg`,
  `PaperLib.InformationTheory.log_one_add_mul_exp_sub_one_le`,
  `PaperLib.InformationTheory.log_one_add_mul_exp_sub_one_lt`:
  convexity and monotonicity bounds for $\ln(1 + \delta (e^\alpha - 1))$.
- `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_le`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_le_of_aemeasurable`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_finTvDist_le`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_isProbDist_finTvDist_le`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.pmfBind_of_finTvDist_le`,
  `PaperLib.InformationTheory.isDifferentiallyPrivate_bind_of_probTvDist_le`:
  total variation privacy amplification for probability mixtures, `PMF`s, and differentially
  private mechanisms.
- `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_zero`,
  `PaperLib.InformationTheory.IsApproxIndistinguishable.bind_of_probTvDist_one`,
  `PaperLib.InformationTheory.isApproxIndistinguishable_bind_tv_bool_sharp`,
  `PaperLib.InformationTheory.isApproxIndistinguishable_bind_tv_bool`:
  boundary cases at total variation $0$ and $1$ and exact sharpness theorems on `Bool`.

## References

* B. Balle, G. Barthe, and M. Gaboardi, *Privacy Amplification by Subsampling: Tight Analyses via
  Couplings and Divergences* (2018), Advances in Neural Information Processing Systems (NeurIPS),
  doi:10.48550/arxiv.1807.01647, arXiv:1807.01647.
* J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax Optimal Procedures for Locally Private
  Estimation* (2017), Journal of the American Statistical Association,
  doi:10.1080/01621459.2017.1389735.
* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*][polyanskiy_wu_2025]
  (2025), Cambridge University Press, Cambridge, doi:10.1017/9781108966351,
  ISBN 978-1-108-83290-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Yifan Luo, Meng Zhang, Jin Xu, Junting Chen, Jianwei Huang, *Correlated-Sequence Differential
  Privacy*, arXiv:2511.18025 (2025) (source licensed under CC BY 4.0).

## Tags

differential privacy, total variation distance, privacy amplification, probability mixtures
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### Logarithmic-exponential convexity inequalities -/

section ConvexityBounds

/-- Convexity lower bound: for $\delta \in [0, 1]$ and $\alpha \in \mathbb{R}$,
$\delta \alpha \le \ln(1 + \delta (e^\alpha - 1))$. -/
theorem mul_le_log_one_add_mul_exp_sub_one {δ α : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    δ * α ≤ Real.log (1 + δ * (Real.exp α - 1)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ α)
    (sub_nonneg.mpr hδ₁) hδ₀ (sub_add_cancel 1 δ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hle : Real.exp (δ * α) ≤ 1 + δ * (Real.exp α - 1) := by linarith
  calc
    δ * α = Real.log (Real.exp (δ * α)) := (Real.log_exp (δ * α)).symm
    _ ≤ Real.log (1 + δ * (Real.exp α - 1)) := Real.log_le_log (Real.exp_pos (δ * α)) hle

/-- Strict convexity lower bound: for $\delta \in (0, 1)$ and $\alpha \neq 0$,
$\delta \alpha < \ln(1 + \delta (e^\alpha - 1))$. -/
theorem mul_lt_log_one_add_mul_exp_sub_one {δ α : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hα : α ≠ 0) :
    δ * α < Real.log (1 + δ * (Real.exp α - 1)) := by
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ α) hα.symm
    (sub_pos.mpr hδ₁) hδ₀ (sub_add_cancel 1 δ)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlt : Real.exp (δ * α) < 1 + δ * (Real.exp α - 1) := by linarith
  calc
    δ * α = Real.log (Real.exp (δ * α)) := (Real.log_exp (δ * α)).symm
    _ < Real.log (1 + δ * (Real.exp α - 1)) := Real.log_lt_log (Real.exp_pos (δ * α)) hlt

/-- Nonnegativity of $\ln(1 + \delta (e^\alpha - 1))$ for $\delta \ge 0$ and $\alpha \ge 0$. -/
lemma log_one_add_mul_exp_sub_one_nonneg {δ α : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α) :
    0 ≤ Real.log (1 + δ * (Real.exp α - 1)) := by
  have hge : 1 ≤ 1 + δ * (Real.exp α - 1) := by
    nlinarith [Real.one_le_exp hα]
  exact Real.log_nonneg hge

/-- Upper bound $\ln(1 + \delta (e^\alpha - 1)) \le \alpha$ for $\delta \in [0, 1]$ and
$\alpha \ge 0$. -/
lemma log_one_add_mul_exp_sub_one_le {δ α : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hα : 0 ≤ α) :
    Real.log (1 + δ * (Real.exp α - 1)) ≤ α := by
  have hexp : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  have hpos : 0 < 1 + δ * (Real.exp α - 1) := by nlinarith
  have hle : 1 + δ * (Real.exp α - 1) ≤ Real.exp α := by nlinarith
  calc
    Real.log (1 + δ * (Real.exp α - 1)) ≤ Real.log (Real.exp α) := Real.log_le_log hpos hle
    _ = α := Real.log_exp α

/-- Strict upper bound $\ln(1 + \delta (e^\alpha - 1)) < \alpha$ for $\delta \in [0, 1)$ and
$\alpha > 0$. -/
lemma log_one_add_mul_exp_sub_one_lt {δ α : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hα : 0 < α) :
    Real.log (1 + δ * (Real.exp α - 1)) < α := by
  have hexp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  have hpos : 0 < 1 + δ * (Real.exp α - 1) := by nlinarith
  have hlt : 1 + δ * (Real.exp α - 1) < Real.exp α := by nlinarith
  calc
    Real.log (1 + δ * (Real.exp α - 1)) < Real.log (Real.exp α) := Real.log_lt_log hpos hlt
    _ = α := Real.log_exp α

end ConvexityBounds

/-! ### Total variation privacy amplification for probability mixtures -/

section TotalVariationAmplification

private lemma bind_measureReal_eq_integral {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]
    {μ : Measure S} [IsProbabilityMeasure μ] {K : S → Measure Θ}
    (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s))
    {E : Set Θ} (hE : MeasurableSet E) :
    (μ.bind K).real E = ∫ s, (K s).real E ∂μ := by
  let g : S → ℝ := fun s ↦ (K s).real E
  have hg_m : Measurable g := ((Measure.measurable_coe hE).comp hKm).ennreal_toReal
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all μ fun s ↦ ?_)
    have hKs : IsProbabilityMeasure (K s) := hKprob s
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  have hof : ENNReal.ofReal (∫ s, g s ∂μ) = (μ.bind K) E := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all μ fun _ ↦ measureReal_nonneg),
      Measure.bind_apply hE hKm.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    have hKs : IsProbabilityMeasure (K s) := hKprob s
    rw [ofReal_measureReal]
  rw [measureReal_def, ← hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma bind_real_le_of_probTvDist {S Θ : Type*} [MeasurableSpace S] [MeasurableSpace Θ]
    (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : S → Measure Θ} (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s))
    {α : ℝ} (hα : 0 ≤ α) (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s'))
    {E : Set Θ} (hE : MeasurableSet E) :
    (μ.bind K).real E ≤ (1 + probTvDist μ ν * (Real.exp α - 1)) * (ν.bind K).real E := by
  -- Step 1: Integrability and range bounds for g(s) = (K s).real E.
  let g : S → ℝ := fun s ↦ (K s).real E
  have hg_m : Measurable g := ((Measure.measurable_coe hE).comp hKm).ennreal_toReal
  have hg_nn : ∀ s, 0 ≤ g s := fun _ ↦ measureReal_nonneg
  have hg_le_one : ∀ s, g s ≤ 1 := fun s ↦ by
    have hKs : IsProbabilityMeasure (K s) := hKprob s
    exact (measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ
  have hg_int_μ : Integrable g μ :=
    Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all μ fun s ↦ by
      rw [Real.norm_of_nonneg (hg_nn s)]
      exact hg_le_one s)
  have hg_int_ν : Integrable g ν :=
    Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all ν fun s ↦ by
      rw [Real.norm_of_nonneg (hg_nn s)]
      exact hg_le_one s)
  -- Step 2: Bound the oscillation of g around its infimum m via pure (α, 0)-indistinguishability.
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hne_range : (Set.range g).Nonempty := ⟨g s₀, s₀, rfl⟩
  have hbdd : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨s, rfl⟩; exact hg_nn s⟩
  let m : ℝ := sInf (Set.range g)
  have hm_nn : 0 ≤ m := le_csInf hne_range (by rintro _ ⟨s, rfl⟩; exact hg_nn s)
  have hm_le : ∀ s, m ≤ g s := fun s ↦ csInf_le hbdd (Set.mem_range_self s)
  have hle_exp_m : ∀ s, g s ≤ Real.exp α * m := fun s ↦ by
    have hinv : (Real.exp α)⁻¹ * g s ≤ m := by
      refine le_csInf hne_range ?_
      rintro _ ⟨s', rfl⟩
      have hss' : g s ≤ Real.exp α * g s' := by
        simpa using ((hK s s').approxIndistinguishableReal hE).1
      calc
        (Real.exp α)⁻¹ * g s ≤ (Real.exp α)⁻¹ * (Real.exp α * g s') :=
          mul_le_mul_of_nonneg_left hss' (inv_nonneg.mpr (Real.exp_nonneg α))
        _ = g s' := by rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero α), one_mul]
    calc
      g s = Real.exp α * ((Real.exp α)⁻¹ * g s) := by
        rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero α), one_mul]
      _ ≤ Real.exp α * m := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg α)
  -- Step 3: Apply the Hahn-Jordan total-variation integral bound to `g - (m + c)`.
  let c : ℝ := (Real.exp α - 1) * m / 2
  have hexp_sub : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  have hc : 0 ≤ c := by positivity
  let h : S → ℝ := fun s ↦ g s - (m + c)
  have hh_m : Measurable h := hg_m.sub measurable_const
  have hh_abs : ∀ s, |h s| ≤ c := fun s ↦ by
    have h1 := hm_le s
    have h2 := hle_exp_m s
    dsimp only [h, c]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htv_int := abs_integral_sub_integral_le_two_mul_probTvDist μ ν hh_m hc
    (ae_of_all μ hh_abs) (ae_of_all ν hh_abs)
  have hint_eq : ∀ (ρ : Measure S) [IsProbabilityMeasure ρ], Integrable g ρ →
      ∫ s, h s ∂ρ = (∫ s, g s ∂ρ) - (m + c) := fun ρ _ hρ_int ↦ by
    simp only [h]
    rw [integral_sub hρ_int (integrable_const (m + c)), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  rw [hint_eq μ hg_int_μ, hint_eq ν hg_int_ν] at htv_int
  have hdiff : ∫ s, g s ∂μ - ∫ s, g s ∂ν ≤ probTvDist μ ν * (Real.exp α - 1) * m := by
    have hsub : (∫ s, g s ∂μ - (m + c)) - (∫ s, g s ∂ν - (m + c)) =
        ∫ s, g s ∂μ - ∫ s, g s ∂ν := by ring
    have hle_abs : ∫ s, g s ∂μ - ∫ s, g s ∂ν ≤ |∫ s, g s ∂μ - ∫ s, g s ∂ν| := le_abs_self _
    calc
      ∫ s, g s ∂μ - ∫ s, g s ∂ν ≤ |∫ s, g s ∂μ - ∫ s, g s ∂ν| := hle_abs
      _ = |(∫ s, g s ∂μ - (m + c)) - (∫ s, g s ∂ν - (m + c))| := by rw [hsub]
      _ ≤ 2 * c * probTvDist μ ν := htv_int
      _ = probTvDist μ ν * (Real.exp α - 1) * m := by simp only [c]; ring
  have hm_le_int : m ≤ ∫ s, g s ∂ν := by
    have hm_int : ∫ _ : S, m ∂ν = m := by simp [probReal_univ]
    calc
      m = ∫ _ : S, m ∂ν := hm_int.symm
      _ ≤ ∫ s, g s ∂ν := integral_mono (integrable_const m) hg_int_ν hm_le
  have hmul_le :
      probTvDist μ ν * (Real.exp α - 1) * m ≤
        probTvDist μ ν * (Real.exp α - 1) * ∫ s, g s ∂ν :=
    mul_le_mul_of_nonneg_left hm_le_int (mul_nonneg (probTvDist_nonneg μ ν) hexp_sub)
  rw [bind_measureReal_eq_integral hKm hKprob hE, bind_measureReal_eq_integral hKm hKprob hE]
  calc
    ∫ s, g s ∂μ ≤ ∫ s, g s ∂ν + probTvDist μ ν * (Real.exp α - 1) * m := by linarith
    _ ≤ ∫ s, g s ∂ν + probTvDist μ ν * (Real.exp α - 1) * ∫ s, g s ∂ν := by linarith
    _ = (1 + probTvDist μ ν * (Real.exp α - 1)) * ∫ s, g s ∂ν := by ring

/-- **Total variation privacy amplification**: if probability measures $\mu, \nu$ on $S$ satisfy
$d_{\mathrm{TV}}(\mu, \nu) \le \Delta$ and $K : S \to \mathrm{Measure}\,\Theta$ is a measurable
probability kernel whose outputs are pairwise $(\alpha, 0)$-indistinguishable ($\alpha \ge 0$),
then $\mu \gg\!\!= K$ and $\nu \gg\!\!= K$ are
$(\ln(1 + \Delta (e^\alpha - 1)), 0)$-indistinguishable. -/
theorem IsApproxIndistinguishable.bind_of_probTvDist_le {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : S → Measure Θ}
    (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s)) {α Δ : ℝ}
    (hα : 0 ≤ α) (hΔ : probTvDist μ ν ≤ Δ)
    (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp α - 1))) 0 (μ.bind K) (ν.bind K) := by
  have hμK : IsProbabilityMeasure (μ.bind K) :=
    isProbabilityMeasure_bind hKm.aemeasurable (ae_of_all μ hKprob)
  have hνK : IsProbabilityMeasure (ν.bind K) :=
    isProbabilityMeasure_bind hKm.aemeasurable (ae_of_all ν hKprob)
  have hexp_sub : 0 ≤ Real.exp α - 1 := sub_nonneg.mpr (Real.one_le_exp hα)
  have hΔ_nn : 0 ≤ Δ := (probTvDist_nonneg μ ν).trans hΔ
  have hpos : 0 < 1 + Δ * (Real.exp α - 1) := by nlinarith
  have hmono_coeff :
      1 + probTvDist μ ν * (Real.exp α - 1) ≤ 1 + Δ * (Real.exp α - 1) := by nlinarith
  rw [isApproxIndistinguishable_iff_forall]
  intro E hE
  rw [approxIndistinguishableReal_iff, Real.exp_log hpos, add_zero, add_zero]
  have h1 := bind_real_le_of_probTvDist μ ν hKm hKprob hα hK hE
  have h2 := bind_real_le_of_probTvDist ν μ hKm hKprob hα hK hE
  rw [probTvDist_comm] at h2
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hmono_coeff (measureReal_nonneg (μ := ν.bind K))),
    h2.trans (mul_le_mul_of_nonneg_right hmono_coeff (measureReal_nonneg (μ := μ.bind K)))⟩

/-- Exact total-variation privacy amplification: for probability measures $\mu, \nu$ on $S$ and a
measurable probability kernel $K : S \to \mathrm{Measure}\,\Theta$ with pairwise
$(\alpha, 0)$-indistinguishable outputs ($\alpha \ge 0$), $\mu \gg\!\!= K$ and $\nu \gg\!\!= K$
are $(\ln(1 + d_{\mathrm{TV}}(\mu, \nu)(e^\alpha - 1)), 0)$-indistinguishable. -/
theorem IsApproxIndistinguishable.bind_of_probTvDist {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : S → Measure Θ}
    (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s)) {α : ℝ}
    (hα : 0 ≤ α) (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable (Real.log (1 + probTvDist μ ν * (Real.exp α - 1))) 0
      (μ.bind K) (ν.bind K) :=
  IsApproxIndistinguishable.bind_of_probTvDist_le hKm hKprob hα le_rfl hK

/-- Almost-everywhere measurable extension of total variation privacy amplification: it suffices
that $K$ be a.e.-measurable with respect to both $\mu$ and $\nu$. -/
theorem IsApproxIndistinguishable.bind_of_probTvDist_le_of_aemeasurable {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : S → Measure Θ}
    (hKμ : AEMeasurable K μ) (hKν : AEMeasurable K ν)
    (hKprob : ∀ s, IsProbabilityMeasure (K s)) {α Δ : ℝ}
    (hα : 0 ≤ α) (hΔ : probTvDist μ ν ≤ Δ)
    (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp α - 1))) 0 (μ.bind K) (ν.bind K) := by
  classical
  have hKμν : AEMeasurable K (μ + ν) := hKμ.add_measure hKν
  let K' : S → Measure Θ := hKμν.mk K
  obtain ⟨N, hN_sub, hNm, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hKμν.ae_eq_mk)
  have hNμ : μ N = 0 := nonpos_iff_eq_zero.mp ((Measure.le_add_right le_rfl N).trans_eq hN_zero)
  have hNν : ν N = 0 := nonpos_iff_eq_zero.mp ((Measure.le_add_left le_rfl N).trans_eq hN_zero)
  obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure μ
  let K'' : S → Measure Θ := fun s ↦ if s ∈ N then K s₀ else K' s
  have hK''m : Measurable K'' := Measurable.ite hNm measurable_const hKμν.measurable_mk
  have hK''_eq : ∀ s, ∃ t, K'' s = K t := fun s ↦ by
    by_cases hs : s ∈ N
    · exact ⟨s₀, by simp [K'', hs]⟩
    · have hEq : K s = K' s := by
        by_contra hne
        exact hs (hN_sub hne)
      exact ⟨s, by simp [K'', hs, hEq]⟩
  have hK''prob : ∀ s, IsProbabilityMeasure (K'' s) := fun s ↦ by
    obtain ⟨t, ht⟩ := hK''_eq s
    rw [ht]
    exact hKprob t
  have hK''_ind : ∀ s s', IsApproxIndistinguishable α 0 (K'' s) (K'' s') := fun s s' ↦ by
    obtain ⟨t, ht⟩ := hK''_eq s
    obtain ⟨t', ht'⟩ := hK''_eq s'
    rw [ht, ht']
    exact hK t t'
  have h_ae (ρ : Measure S) (hρN : ρ N = 0) : K =ᵐ[ρ] K'' := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) hρN
    by_contra hsN
    have hEq : K s = K' s := by
      by_contra hne
      exact hsN (hN_sub hne)
    exact hs (by simp [K'', hsN, hEq])
  rw [Measure.bind_congr_right (h_ae μ hNμ), Measure.bind_congr_right (h_ae ν hNν)]
  exact IsApproxIndistinguishable.bind_of_probTvDist_le hK''m hK''prob hα hΔ hK''_ind

/-- Discrete `PMF` bridge for total variation privacy amplification: if $P, Q$ are probability mass
functions on a finite measurable space $S$ with measurable singletons and
$d_{\mathrm{TV}}(P, Q) \le \Delta$, then mixing a pairwise $(\alpha, 0)$-indistinguishable
probability kernel $K$ gives
$P \gg\!\!= K \approx_{\ln(1 + \Delta (e^\alpha - 1)), 0} Q \gg\!\!= K$. -/
theorem IsApproxIndistinguishable.bind_of_finTvDist_le {S Θ : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Θ]
    {P Q : PMF S} {K : S → Measure Θ} (hKprob : ∀ s, IsProbabilityMeasure (K s))
    {α Δ : ℝ} (hα : 0 ≤ α) (hΔ : finTvDist P.toProbDist Q.toProbDist ≤ Δ)
    (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp α - 1))) 0
      (P.toMeasure.bind K) (Q.toMeasure.bind K) := by
  have hTV : probTvDist P.toMeasure Q.toMeasure ≤ Δ := by
    rwa [probTvDist_def, ← finTvDist_toProbDist_eq_half_tvDist]
  exact IsApproxIndistinguishable.bind_of_probTvDist_le
    (measurable_of_countable K) hKprob hα hTV hK

/-- Real probability-distribution (`ProbabilityTheory.IsProbDist`) specialization of total
variation privacy amplification. -/
theorem IsApproxIndistinguishable.bind_of_isProbDist_finTvDist_le {S Θ : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Θ]
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) {K : S → Measure Θ}
    (hKprob : ∀ s, IsProbabilityMeasure (K s)) {α Δ : ℝ} (hα : 0 ≤ α)
    (hΔ : finTvDist p q ≤ Δ) (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp α - 1))) 0
      (hp.toPMF.toMeasure.bind K) (hq.toPMF.toMeasure.bind K) := by
  have hΔ' : finTvDist hp.toPMF.toProbDist hq.toPMF.toProbDist ≤ Δ := by
    simpa [hp.toProbDist_toPMF, hq.toProbDist_toPMF] using hΔ
  exact IsApproxIndistinguishable.bind_of_finTvDist_le hKprob hα hΔ' hK

/-- `PMF.bind` specialization of total variation privacy amplification on a finite measurable space
with measurable singletons. -/
theorem IsApproxIndistinguishable.pmfBind_of_finTvDist_le {S Θ : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Θ]
    {P Q : PMF S} {K : S → PMF Θ} {α Δ : ℝ} (hα : 0 ≤ α)
    (hΔ : finTvDist P.toProbDist Q.toProbDist ≤ Δ)
    (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s).toMeasure (K s').toMeasure) :
    IsApproxIndistinguishable (Real.log (1 + Δ * (Real.exp α - 1))) 0
      (P.bind K).toMeasure (Q.bind K).toMeasure := by
  have hbind (R : PMF S) :
      (R.bind K).toMeasure = R.toMeasure.bind (fun s ↦ (K s).toMeasure) := by
    ext E hE
    rw [PMF.toMeasure_bind_apply R K E hE,
      Measure.bind_apply hE (measurable_of_countable _).aemeasurable, lintegral_countable']
    refine tsum_congr fun s ↦ ?_
    rw [PMF.toMeasure_apply_singleton R s (measurableSet_singleton s), mul_comm]
  rw [hbind P, hbind Q]
  exact IsApproxIndistinguishable.bind_of_finTvDist_le
    (fun s ↦ inferInstance) hα hΔ hK

/-- Mechanism-level total variation privacy amplification: if $P : (\mathrm{Fin}\,n \to Z) \to
\mathrm{Measure}\,S$ produces probability measures with $d_{\mathrm{TV}}(P(x), P(x')) \le \Delta$
on adjacent datasets and $K : S \to \mathrm{Measure}\,\Theta$ is a measurable probability kernel
whose outputs are pairwise $(\alpha, 0)$-indistinguishable ($\alpha \ge 0$), then
$x \mapsto P(x) \gg\!\!= K$ is $(\ln(1 + \Delta (e^\alpha - 1)), 0)$-differentially private. -/
theorem isDifferentiallyPrivate_bind_of_probTvDist_le {Z S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {n : ℕ}
    {P : (Fin n → Z) → Measure S} (hPprob : ∀ x, IsProbabilityMeasure (P x))
    {K : S → Measure Θ} (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s))
    {α Δ : ℝ} (hα : 0 ≤ α)
    (hPTV : ∀ x x' : Fin n → Z, AdjacentDatasets x x' → probTvDist (P x) (P x') ≤ Δ)
    (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsDifferentiallyPrivate (fun x ↦ (P x).bind K) (Real.log (1 + Δ * (Real.exp α - 1))) 0 := by
  rw [isDifferentiallyPrivate_iff]
  intro x x' hAdj
  have hPx : IsProbabilityMeasure (P x) := hPprob x
  have hPx' : IsProbabilityMeasure (P x') := hPprob x'
  exact IsApproxIndistinguishable.bind_of_probTvDist_le hKm hKprob hα (hPTV x x' hAdj) hK

end TotalVariationAmplification

/-! ### Boundary cases and sharpness theorems on `Bool` -/

section BoundaryAndSharpness

/-- Boundary case at total variation $0$: if $d_{\mathrm{TV}}(\mu, \nu) = 0$, then
$\mu \gg\!\!= K$ and $\nu \gg\!\!= K$ are $(0, 0)$-indistinguishable (and in fact equal). -/
theorem IsApproxIndistinguishable.bind_of_probTvDist_zero {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : S → Measure Θ}
    (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s))
    (hΔ : probTvDist μ ν = 0) :
    IsApproxIndistinguishable 0 0 (μ.bind K) (ν.bind K) := by
  have hνK : IsProbabilityMeasure (ν.bind K) :=
    isProbabilityMeasure_bind hKm.aemeasurable (ae_of_all ν hKprob)
  have htv : MeasureTheory.tvDist μ ν = 0 := by
    rw [probTvDist_def] at hΔ
    linarith
  have hEq : μ = ν := (MeasureTheory.tvDist_eq_zero_iff).mp htv
  rw [hEq]
  exact isApproxIndistinguishable_zero_zero_refl (ν.bind K)

/-- Boundary case at total variation $1$: since $d_{\mathrm{TV}}(\mu, \nu) \le 1$ for any two
probability measures $\mu, \nu$, total variation privacy amplification at $\Delta = 1$ recovers
$(\alpha, 0)$-indistinguishability of $\mu \gg\!\!= K$ and $\nu \gg\!\!= K$. -/
theorem IsApproxIndistinguishable.bind_of_probTvDist_one {S Θ : Type*}
    [MeasurableSpace S] [MeasurableSpace Θ] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {K : S → Measure Θ}
    (hKm : Measurable K) (hKprob : ∀ s, IsProbabilityMeasure (K s)) {α : ℝ}
    (hα : 0 ≤ α) (hK : ∀ s s', IsApproxIndistinguishable α 0 (K s) (K s')) :
    IsApproxIndistinguishable α 0 (μ.bind K) (ν.bind K) := by
  have h := IsApproxIndistinguishable.bind_of_probTvDist_le
    hKm hKprob hα (probTvDist_le_one μ ν) hK
  simpa [Real.log_exp] using h

private noncomputable def boolMix (a b : ℝ) : Measure Bool :=
  ENNReal.ofReal a • Measure.dirac true + ENNReal.ofReal b • Measure.dirac false

private lemma isProbabilityMeasure_boolMix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsProbabilityMeasure (boolMix a b) := by
  refine ⟨?_⟩
  simp only [boolMix, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma boolMix_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : Set Bool)
    [Decidable (true ∈ E)] [Decidable (false ∈ E)] :
    (boolMix a b).real E = (if true ∈ E then a else 0) + (if false ∈ E then b else 0) := by
  rw [measureReal_def, boolMix, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' true MeasurableSet.of_discrete,
    Measure.dirac_apply' false MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul]
  by_cases h0 : true ∈ E <;> by_cases h1 : false ∈ E <;>
    simp [h0, h1, ENNReal.toReal_add, ha, hb]

/-- Exact sharpness theorem on `Bool`: for every $\alpha > 0$ and $\delta \in (0, 1)$, there exist
probability measures $\mu, \nu$ on `Bool` with $d_{\mathrm{TV}}(\mu, \nu) = \delta$ and a
measurable probability kernel $K : \mathrm{Bool} \to \mathrm{Measure}\,\mathrm{Bool}$ with
pairwise $(\alpha, 0)$-indistinguishable outputs such that $\mu \gg\!\!= K$ and $\nu \gg\!\!= K$
are $(\ln(1 + \delta (e^\alpha - 1)), 0)$-indistinguishable, yet fail $(\varepsilon, 0)$-
indistinguishability for every $\varepsilon < \ln(1 + \delta (e^\alpha - 1))$. -/
lemma isApproxIndistinguishable_bind_tv_bool_sharp {α δ : ℝ}
    (hα : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ (μ ν : Measure Bool) (K : Bool → Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measurable K ∧ (∀ b, IsProbabilityMeasure (K b)) ∧
      probTvDist μ ν = δ ∧
      (∀ b b', IsApproxIndistinguishable α 0 (K b) (K b')) ∧
      IsApproxIndistinguishable (Real.log (1 + δ * (Real.exp α - 1))) 0
        (μ.bind K) (ν.bind K) ∧
      ∀ ε < Real.log (1 + δ * (Real.exp α - 1)),
        ¬ IsApproxIndistinguishable ε 0 (μ.bind K) (ν.bind K) := by
  classical
  let p : ℝ := 1 / (Real.exp α + 1)
  let q : ℝ := Real.exp α / (Real.exp α + 1)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hpq_sum : p + q = 1 := by
    simp only [p, q]
    field_simp
    ring
  have hqp_sum : q + p = 1 := by linarith
  have hq_eq : q = Real.exp α * p := by
    simp only [p, q]
    ring
  let μ : Measure Bool := boolMix δ (1 - δ)
  let ν : Measure Bool := Measure.dirac false
  let K : Bool → Measure Bool := fun b ↦ if b then boolMix q p else boolMix p q
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_boolMix hδ₀.le (sub_nonneg.mpr hδ₁.le) (by ring)
  have hν : IsProbabilityMeasure ν := inferInstance
  have hKm : Measurable K := measurable_of_countable K
  have hKprob : ∀ b, IsProbabilityMeasure (K b) := fun b ↦ by
    cases b
    · simpa [K] using isProbabilityMeasure_boolMix hp_pos.le hq_pos.le hpq_sum
    · simpa [K] using isProbabilityMeasure_boolMix hq_pos.le hp_pos.le hqp_sum
  have hTV : probTvDist μ ν = δ := by
    rw [probTvDist_comm, probTvDist_dirac_left]
    have hμ_false : μ.real {false} = 1 - δ := by
      rw [boolMix_real hδ₀.le (sub_nonneg.mpr hδ₁.le) {false}]
      simp
    rw [hμ_false]
    ring
  have hK_true_false : IsApproxIndistinguishable α 0 (boolMix q p) (boolMix p q) := by
    have hqp_prob : IsProbabilityMeasure (boolMix q p) :=
      isProbabilityMeasure_boolMix hq_pos.le hp_pos.le hqp_sum
    have hpq_prob : IsProbabilityMeasure (boolMix p q) :=
      isProbabilityMeasure_boolMix hp_pos.le hq_pos.le hpq_sum
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, add_zero, add_zero,
      boolMix_real hq_pos.le hp_pos.le E, boolMix_real hp_pos.le hq_pos.le E]
    have hexp_ge : 1 ≤ Real.exp α := Real.one_le_exp hα.le
    have hp_le_eq : p ≤ Real.exp α * q := by nlinarith
    have h1_le_exp : q + p ≤ Real.exp α * (p + q) := by nlinarith
    by_cases h0 : true ∈ E <;> by_cases h1 : false ∈ E
    · simp only [h0, h1, ↓reduceIte]
      exact ⟨h1_le_exp, by linarith⟩
    · simp only [h0, h1, ↓reduceIte, add_zero]
      exact ⟨le_of_eq hq_eq, hp_le_eq⟩
    · simp only [h0, h1, ↓reduceIte, zero_add]
      exact ⟨hp_le_eq, le_of_eq hq_eq⟩
    · simp [h0, h1]
  have hK : ∀ b b', IsApproxIndistinguishable α 0 (K b) (K b') := fun b b' ↦ by
    cases b <;> cases b'
    · exact isApproxIndistinguishable_refl (K false) hα.le le_rfl
    · simpa [K] using hK_true_false.symm
    · simpa [K] using hK_true_false
    · exact isApproxIndistinguishable_refl (K true) hα.le le_rfl
  have hBind :=
    IsApproxIndistinguishable.bind_of_probTvDist_le hKm hKprob hα.le hTV.le hK
  have hν_true : (ν.bind K).real {true} = p := by
    rw [bind_measureReal_eq_integral hKm hKprob (MeasurableSet.singleton true)]
    simp only [ν, integral_dirac, K, Bool.false_eq_true, ↓reduceIte]
    rw [boolMix_real hp_pos.le hq_pos.le {true}]
    simp
  have hμ_true : (μ.bind K).real {true} = (1 + δ * (Real.exp α - 1)) * p := by
    rw [bind_measureReal_eq_integral hKm hKprob (MeasurableSet.singleton true)]
    have hK_true_eval : (K true).real {true} = q := by
      simp only [K, ↓reduceIte]
      rw [boolMix_real hq_pos.le hp_pos.le {true}]
      simp
    have hK_false_eval : (K false).real {true} = p := by
      simp only [K, Bool.false_eq_true, ↓reduceIte]
      rw [boolMix_real hp_pos.le hq_pos.le {true}]
      simp
    have hfin1 : IsFiniteMeasure (ENNReal.ofReal δ • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (ENNReal.ofReal (1 - δ) • Measure.dirac false) := ⟨by simp⟩
    have hint1 : Integrable (fun b ↦ (K b).real {true})
        (ENNReal.ofReal δ • Measure.dirac true) := Integrable.of_finite
    have hint2 : Integrable (fun b ↦ (K b).real {true})
        (ENNReal.ofReal (1 - δ) • Measure.dirac false) := Integrable.of_finite
    simp only [μ, boolMix]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hδ₀.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le),
      hK_true_eval, hK_false_eval, hq_eq]
    ring
  refine ⟨μ, ν, K, hμ, hν, hKm, hKprob, hTV, hK, hBind, ?_⟩
  intro ε hε hEps
  have hle := ((hEps.approxIndistinguishableReal (MeasurableSet.singleton true)).1)
  rw [hμ_true, hν_true, add_zero] at hle
  have hle_exp : 1 + δ * (Real.exp α - 1) ≤ Real.exp ε :=
    (mul_le_mul_iff_left₀ hp_pos).mp hle
  have hpos_arg : 0 < 1 + δ * (Real.exp α - 1) := by
    have : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
    nlinarith
  have hlt_exp : Real.exp ε < 1 + δ * (Real.exp α - 1) := by
    calc
      Real.exp ε < Real.exp (Real.log (1 + δ * (Real.exp α - 1))) := Real.exp_lt_exp.mpr hε
      _ = 1 + δ * (Real.exp α - 1) := Real.exp_log hpos_arg
  linarith

/-- Non-linear sharpness theorem on `Bool`: for every $\alpha > 0$ and $\delta \in (0, 1)$, there
exist probability measures $\mu, \nu$ on `Bool` with $d_{\mathrm{TV}}(\mu, \nu) = \delta$ and a
measurable probability kernel $K : \mathrm{Bool} \to \mathrm{Measure}\,\mathrm{Bool}$ with
pairwise $(\alpha, 0)$-indistinguishable outputs such that $\mu \gg\!\!= K$ and $\nu \gg\!\!= K$
are $(\ln(1 + \delta (e^\alpha - 1)), 0)$-indistinguishable, yet strictly fail
$(\delta \alpha, 0)$-indistinguishability. -/
lemma isApproxIndistinguishable_bind_tv_bool {α δ : ℝ}
    (hα : 0 < α) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ (μ ν : Measure Bool) (K : Bool → Measure Bool),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measurable K ∧ (∀ b, IsProbabilityMeasure (K b)) ∧
      probTvDist μ ν = δ ∧
      (∀ b b', IsApproxIndistinguishable α 0 (K b) (K b')) ∧
      IsApproxIndistinguishable (Real.log (1 + δ * (Real.exp α - 1))) 0
        (μ.bind K) (ν.bind K) ∧
      ¬ IsApproxIndistinguishable (δ * α) 0 (μ.bind K) (ν.bind K) := by
  obtain ⟨μ, ν, K, hμ, hν, hKm, hKprob, hTV, hK, hBind, hSharp⟩ :=
    isApproxIndistinguishable_bind_tv_bool_sharp hα hδ₀ hδ₁
  exact ⟨μ, ν, K, hμ, hν, hKm, hKprob, hTV, hK, hBind,
    hSharp (δ * α) (mul_lt_log_one_add_mul_exp_sub_one hδ₀ hδ₁ hα.ne')⟩

end BoundaryAndSharpness

end PaperLib.InformationTheory
