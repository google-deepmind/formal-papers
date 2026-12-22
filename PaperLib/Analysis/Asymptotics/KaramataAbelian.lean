module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Karamata's Abelian Theorem for Laplace–Stieltjes Transforms

This module proves the Abelian direction of Karamata's Tauberian theorem for Laplace–Stieltjes
transforms of non-negative random variables with regularly varying right tails of index
$-\alpha \in (-1, 0)$ (Bingham–Goldie–Teugels, *Regular Variation*, Theorem 8.1.6, `(b) → (a)`).

## Main declarations

- `Asymptotics.one_sub_laplace_eq_integral_tail`: Fubini–Tonelli tail-integral representation
  $1 - \mathbb{E}[\mathrm{e}^{-s X}] = \int_0^\infty \mathrm{e}^{-u} \mathbb{P}(X > u / s)\,du$
  for a non-negative real random variable $X$ and $s > 0$.
- `Asymptotics.tendsto_one_sub_laplace_of_isEquivalent_rpow_mul`: if $\alpha \in (0, 1)$, $L$ is
  Borel measurable and slowly varying at $+\infty$, and $\mathbb{P}(X > x) \sim x^{-\alpha} L(x)$
  as $x \to +\infty$, then $1 - \mathbb{E}[\mathrm{e}^{-s X}] \sim \Gamma(1 - \alpha) s^\alpha
  L(s^{-1})$ as $s \to 0^+$.
- `Asymptotics.tendsto_one_sub_laplace_of_rpow_mul_log`: logarithmic specialization for
  $\mathbb{P}(X > x) \sim c x^{-\alpha} \log x$ ($c > 0$, $\alpha \in (0, 1)$).
- `Asymptotics.exists_isEquivalent_one_sub_laplace_rpow`: non-vacuity witness on the Pareto
  distribution with shape $\alpha = 1 / 2$ and scale $1$.

## References

* Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Margherita Lalli, *Inhomogeneous random
  graphs with infinite-mean fitness variables*, arXiv:2212.08462 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := by
  have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := 1) (a := 0)
    zero_lt_one zero_lt_one le_rfl
  simpa only [sub_self, Real.rpow_zero, one_mul] using h1

private lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi a) := by
  rcases le_or_gt 0 a with ha | ha
  · exact integrableOn_exp_neg_Ioi_zero.mono_set (Ioi_subset_Ioi ha)
  · have hu : Ioc a 0 ∪ Ioi 0 = Ioi a := Ioc_union_Ioi_eq_Ioi ha.le
    rw [← hu]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a 0)).union
      integrableOn_exp_neg_Ioi_zero

private lemma integral_Ioo_exp_neg {a : ℝ} (ha : 0 ≤ a) :
    ∫ u in Ioo (0 : ℝ) a, Real.exp (-u) = 1 - Real.exp (-a) := by
  have hint0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi_zero
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint0.mono_set Ioc_subset_Ioi_self) (hint0.mono_set (Ioi_subset_Ioi ha))
  rw [Ioc_union_Ioi_eq_Ioi ha, integral_exp_neg_Ioi_zero, integral_exp_neg_Ioi a] at hu
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
  linarith

private lemma integrable_exp_neg_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) {s : ℝ} (hs : 0 < s) :
    Integrable (fun ω ↦ Real.exp (-(s * X ω))) μ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((Real.measurable_exp.comp (measurable_const.mul hX_meas).neg).aestronglyMeasurable) ?_
  filter_upwards [hX_nonneg] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  nlinarith

/-- Fubini–Tonelli tail-integral representation for the Laplace–Stieltjes transform of a
non-negative random variable $X$: for every $s > 0$,
$$1 - \mathbb{E}[\mathrm{e}^{-s X}] = \int_0^\infty \mathrm{e}^{-u} \mathbb{P}(X > u / s)\,du.$$ -/
theorem one_sub_laplace_eq_integral_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω) {s : ℝ} (hs : 0 < s) :
    1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * μ.real {ω | u / s < X ω} := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let E : Set (Ω × ℝ) := {p | p.2 < s * X p.1}
  let f : Ω × ℝ → ℝ := E.indicator (fun p ↦ Real.exp (-p.2))
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_snd (measurable_const.mul (hX_meas.comp measurable_fst))
  have hf_meas : Measurable f := (Real.measurable_exp.comp measurable_snd.neg).indicator hE_meas
  have hdom_int : Integrable (fun p : Ω × ℝ ↦ (1 : ℝ) * Real.exp (-p.2)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).mul_prod integrableOn_exp_neg_Ioi_zero
  have hf_int : Integrable f (μ.prod ν) := by
    refine hdom_int.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) p)]
    exact indicator_le_self' (fun _ _ ↦ Real.exp_nonneg _) p
  have h1 : ∫ p, f p ∂μ.prod ν = 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ := by
    have hae : (fun ω ↦ ∫ u, f (ω, u) ∂ν) =ᵐ[μ] (fun ω ↦ 1 - Real.exp (-(s * X ω))) := by
      filter_upwards [hX_nonneg] with ω hω
      have hind : (fun u ↦ f (ω, u)) = (Iio (s * X ω)).indicator (fun u ↦ Real.exp (-u)) := by
        ext u
        by_cases hu : u < s * X ω <;>
          simp only [f, E, mem_ofPred_eq, mem_Iio, indicator_apply, hu, ite_true, ite_false]
      rw [hind, setIntegral_indicator (measurableSet_Iio (a := s * X ω)), Ioi_inter_Iio]
      exact integral_Ioo_exp_neg (mul_nonneg hs.le hω)
    calc ∫ p, f p ∂μ.prod ν
        = ∫ ω, ∫ u, f (ω, u) ∂ν ∂μ := integral_prod f hf_int
      _ = ∫ ω, (1 - Real.exp (-(s * X ω))) ∂μ := integral_congr_ae hae
      _ = 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ := by
        rw [integral_sub (integrable_const (1 : ℝ))
          (integrable_exp_neg_mul hX_meas hX_nonneg hs), integral_const, probReal_univ, one_smul]
  have h2 : ∫ p, f p ∂μ.prod ν =
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * μ.real {ω | u / s < X ω} := by
    rw [integral_prod_symm f hf_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hind : (fun ω ↦ f (ω, u)) = {ω | u / s < X ω}.indicator (fun _ ↦ Real.exp (-u)) := by
      ext ω
      simp [f, E, indicator, div_lt_iff₀ hs, mul_comm]
    have hset_meas : MeasurableSet {ω | u / s < X ω} :=
      measurableSet_lt (measurable_const : Measurable fun _ : Ω ↦ u / s) hX_meas
    rw [hind, integral_indicator_const _ hset_meas, smul_eq_mul, mul_comm]
  exact h1.symm.trans h2

private lemma integrableOn_rpow_mul_exp_neg_of_gt_neg_one {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun u : ℝ ↦ u ^ γ * Real.exp (-u)) (Ioi 0) := by
  have h1 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := γ + 1) (c := 1) (a := 0)
    (by linarith) zero_lt_one le_rfl
  simpa only [add_sub_cancel_right, one_mul] using h1

private lemma integral_exp_neg_mul_rpow_neg {α : ℝ} (hα1 : α < 1) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-α) = Real.Gamma (1 - α) := by
  have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (-α) =
      ∫ u in Ioi (0 : ℝ), u ^ ((1 - α) - 1) * Real.exp (-(1 * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [one_mul, mul_comm, show (1 - α) - 1 = -α by ring]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by linarith) zero_lt_one,
    Real.one_rpow, one_mul]

/-- Karamata's Abelian theorem for Laplace–Stieltjes transforms: if $X \ge 0$ a.s.,
$\alpha \in (0, 1)$, $L$ is Borel measurable and slowly varying at $+\infty$, and
$\mathbb{P}(X > x) \sim x^{-\alpha} L(x)$ as $x \to +\infty$, then
$$1 - \mathbb{E}[\mathrm{e}^{-s X}] \sim \Gamma(1 - \alpha) s^\alpha L(s^{-1})
  \qquad (s \to 0^+).$$ -/
theorem tendsto_one_sub_laplace_of_isEquivalent_rpow_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hL_meas : Measurable L)
    (htail : (fun x : ℝ ↦ μ.real {ω | x < X ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-α) * L x)) :
    (fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) ~[𝓝[>] 0]
      (fun s : ℝ ↦ Real.Gamma (1 - α) * s ^ α * L s⁻¹) := by
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hL_inv_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < L s⁻¹ := tendsto_inv_nhdsGT_zero.eventually hL.1
  have hrhs_ne : ∀ᶠ s : ℝ in 𝓝[>] 0, Real.Gamma (1 - α) * s ^ α * L s⁻¹ ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin, hL_inv_pos] with s (hs : 0 < s) hLs
    exact mul_ne_zero (mul_ne_zero hG_pos.ne' (Real.rpow_pos_of_pos hs α).ne') hLs.ne'
  rw [isEquivalent_iff_tendsto_one hrhs_ne]
  suffices hlim : Tendsto (fun s : ℝ ↦ (1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) / (s ^ α * L s⁻¹))
      (𝓝[>] 0) (𝓝 (Real.Gamma (1 - α))) by
    have hdiv := hlim.div_const (Real.Gamma (1 - α))
    rw [div_self hG_pos.ne'] at hdiv
    refine hdiv.congr fun s ↦ ?_
    dsimp only [Pi.div_apply]
    rw [div_div, mul_comm (s ^ α * L s⁻¹) (Real.Gamma (1 - α)), ← mul_assoc]
  let δ : ℝ := min (α / 2) ((1 - α) / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hα0) (half_pos (by linarith))
  have hδα : δ < α := (min_le_left _ _).trans_lt (half_lt_self hα0)
  have hδ1α : δ < 1 - α := (min_le_right _ _).trans_lt (half_lt_self (by linarith))
  obtain ⟨T₁, hT₁_pos, hL_pos_T₁, hpot⟩ :=
    hL.exists_potter_bound hL_meas (by norm_num : (1 : ℝ) < 2) hδ0
  have htail_pos : ∀ᶠ x : ℝ in atTop, 0 < x ^ (-α) * L x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.1] with x hx hLx
    exact mul_pos (Real.rpow_pos_of_pos hx _) hLx
  have htail_ratio : Tendsto (fun x : ℝ ↦ μ.real {ω | x < X ω} / (x ^ (-α) * L x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (htail_pos.mono fun _ hx ↦ hx.ne')).mp htail
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp (htail_ratio.eventually (gt_mem_nhds one_lt_two))
  let T : ℝ := max 1 (max T₁ T₂)
  have h1T : 1 ≤ T := le_max_left _ _
  have hT₁T : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂T : T₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := zero_lt_one.trans_le h1T
  have hLT_pos : 0 < L T := hL_pos_T₁ T hT₁T
  let F : ℝ → ℝ → ℝ := fun s u ↦ Real.exp (-u) * (μ.real {ω | u / s < X ω} / (s ^ α * L s⁻¹))
  let C₂ : ℝ := 2 * T ^ (-δ) / L T * T ^ (α + δ)
  let C : ℝ := max 4 C₂
  let bound : ℝ → ℝ := fun u ↦ C * (u ^ (-α - δ) * Real.exp (-u) + u ^ (-α + δ) * Real.exp (-u))
  have h_small_mem : Ioo (0 : ℝ) T⁻¹ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (inv_pos.mpr hT_pos)
  have h_small_prop : ∀ s ∈ Ioo (0 : ℝ) T⁻¹, 0 < s ∧ T ≤ s⁻¹ ∧ 0 < L s⁻¹ := by
    intro s hs
    have hsT : T ≤ s⁻¹ := (le_inv_comm₀ hT_pos hs.1).mpr hs.2.le
    exact ⟨hs.1, hsT, hL_pos_T₁ s⁻¹ (hT₁T.trans hsT)⟩
  have h_int_eq : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) / (s ^ α * L s⁻¹) = ∫ u in Ioi (0 : ℝ), F s u := by
    filter_upwards [h_small_mem] with s hs
    obtain ⟨hs0, _, _⟩ := h_small_prop s hs
    rw [one_sub_laplace_eq_integral_tail hX_meas hX_nonneg hs0, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [F]
    rw [mul_div_assoc]
  have hF_meas : ∀ᶠ s in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    filter_upwards [h_small_mem] with s hs
    obtain ⟨hs0, _, _⟩ := h_small_prop s hs
    have hanti : Antitone (fun u : ℝ ↦ μ.real {ω | u / s < X ω}) := fun u₁ u₂ hu ↦ by
      refine measureReal_mono fun ω (hω : u₂ / s < X ω) ↦ ?_
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hu hs0.le) hω
    exact ((Real.measurable_exp.comp measurable_neg).mul
      (hanti.measurable.div_const _)).aestronglyMeasurable
  have hF_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F s u‖ ≤ bound u := by
    filter_upwards [h_small_mem] with s hs
    obtain ⟨hs0, hsT, hLs_pos⟩ := h_small_prop s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hF_nonneg : 0 ≤ F s u :=
      mul_nonneg (Real.exp_nonneg _)
        (div_nonneg measureReal_nonneg (mul_pos (Real.rpow_pos_of_pos hs0 α) hLs_pos).le)
    rw [Real.norm_of_nonneg hF_nonneg]
    have hu_neg_δ_nonneg : 0 ≤ u ^ (-α - δ) * Real.exp (-u) :=
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
    have hu_pos_δ_nonneg : 0 ≤ u ^ (-α + δ) * Real.exp (-u) :=
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_nonneg _)
    rcases le_or_gt T (u / s) with hxT | hxT
    · set x : ℝ := u / s
      have hx0 : 0 < x := hT_pos.trans_le hxT
      have hLx_pos : 0 < L x := hL_pos_T₁ x (hT₁T.trans hxT)
      have hx_pow_pos : 0 < x ^ (-α) * L x := mul_pos (Real.rpow_pos_of_pos hx0 _) hLx_pos
      have htail_x : μ.real {ω | x < X ω} ≤ 2 * (x ^ (-α) * L x) :=
        (div_le_iff₀ hx_pow_pos).mp (hT₂ x (hT₂T.trans hxT)).le
      have hx_div_sinv : x / s⁻¹ = u := by
        dsimp only [x]
        rw [div_eq_mul_inv, inv_inv, div_mul_cancel₀ u hs0.ne']
      have hpot_x : L x / L s⁻¹ ≤ 2 * (u ^ δ + u ^ (-δ)) := by
        have hp := hpot s⁻¹ (hT₁T.trans hsT) x (hT₁T.trans hxT)
        rw [hx_div_sinv] at hp
        exact hp.trans (mul_le_mul_of_nonneg_left
          (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hu.le _))
            (le_add_of_nonneg_left (Real.rpow_nonneg hu.le _))) zero_le_two)
      have hx_pow_div : x ^ (-α) / s ^ α = u ^ (-α) := by
        dsimp only [x]
        rw [Real.div_rpow hu.le hs0.le, Real.rpow_neg hs0.le, div_inv_eq_mul,
          mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hs0 α).ne']
      have hstep1 : F s u ≤
          4 * (u ^ (-α - δ) * Real.exp (-u) + u ^ (-α + δ) * Real.exp (-u)) := by
        have h1 : μ.real {ω | x < X ω} / (s ^ α * L s⁻¹) ≤
            2 * (x ^ (-α) / s ^ α) * (L x / L s⁻¹) := by
          calc μ.real {ω | x < X ω} / (s ^ α * L s⁻¹)
              ≤ (2 * (x ^ (-α) * L x)) / (s ^ α * L s⁻¹) :=
                div_le_div_of_nonneg_right htail_x
                  (mul_pos (Real.rpow_pos_of_pos hs0 α) hLs_pos).le
            _ = 2 * (x ^ (-α) / s ^ α) * (L x / L s⁻¹) := by ring
        have h2 : 2 * (x ^ (-α) / s ^ α) * (L x / L s⁻¹) ≤
            2 * u ^ (-α) * (2 * (u ^ δ + u ^ (-δ))) := by
          rw [hx_pow_div]
          exact mul_le_mul_of_nonneg_left hpot_x
            (mul_nonneg zero_le_two (Real.rpow_nonneg hu.le _))
        have h3 : 2 * u ^ (-α) * (2 * (u ^ δ + u ^ (-δ))) =
            4 * (u ^ (-α - δ) + u ^ (-α + δ)) := by
          have ha1 : u ^ (-α) * u ^ δ = u ^ (-α + δ) := (Real.rpow_add hu _ _).symm
          have ha2 : u ^ (-α) * u ^ (-δ) = u ^ (-α - δ) := by
            rw [← Real.rpow_add hu, ← sub_eq_add_neg]
          calc 2 * u ^ (-α) * (2 * (u ^ δ + u ^ (-δ)))
              = 4 * (u ^ (-α) * u ^ (-δ) + u ^ (-α) * u ^ δ) := by ring
            _ = 4 * (u ^ (-α - δ) + u ^ (-α + δ)) := by rw [ha1, ha2]
        calc F s u
            = Real.exp (-u) * (μ.real {ω | x < X ω} / (s ^ α * L s⁻¹)) := rfl
          _ ≤ Real.exp (-u) * (4 * (u ^ (-α - δ) + u ^ (-α + δ))) :=
              mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (Real.exp_nonneg _)
          _ = 4 * (u ^ (-α - δ) * Real.exp (-u) + u ^ (-α + δ) * Real.exp (-u)) := by ring
      exact hstep1.trans (mul_le_mul_of_nonneg_right (le_max_left 4 C₂)
        (add_nonneg hu_neg_δ_nonneg hu_pos_δ_nonneg))
    · have hu_le : u ≤ s * T := by linarith [(div_lt_iff₀ hs0).mp hxT]
      have hsT_pos : 0 < s * T := mul_pos hs0 hT_pos
      have hsT_le_one : s * T ≤ 1 := by
        calc s * T ≤ T⁻¹ * T := mul_le_mul_of_nonneg_right hs.2.le hT_pos.le
          _ = 1 := inv_mul_cancel₀ hT_pos.ne'
      have hpot_T : L T / L s⁻¹ ≤ 2 * (s ^ (-δ) * T ^ (-δ)) := by
        have hp := hpot s⁻¹ (hT₁T.trans hsT) T hT₁T
        have hT_div : T / s⁻¹ = s * T := by rw [div_eq_mul_inv, inv_inv, mul_comm]
        rw [hT_div, max_rpow_eq_of_le_one hsT_pos hsT_le_one hδ0,
          Real.mul_rpow hs0.le hT_pos.le] at hp
        exact hp
      have hLs_inv : (L s⁻¹)⁻¹ ≤ 2 * T ^ (-δ) / L T * s ^ (-δ) := by
        have h1 : L T * (L s⁻¹)⁻¹ ≤ 2 * T ^ (-δ) * s ^ (-δ) := by
          rw [div_eq_mul_inv] at hpot_T
          linarith
        have h2 := (le_div_iff₀' hLT_pos).mpr h1
        calc (L s⁻¹)⁻¹ ≤ 2 * T ^ (-δ) * s ^ (-δ) / L T := h2
          _ = 2 * T ^ (-δ) / L T * s ^ (-δ) := by ring
      have hs_pow_le : s ^ (-α - δ) ≤ T ^ (α + δ) * u ^ (-α - δ) := by
        have hr := Real.rpow_le_rpow_of_nonpos hu hu_le (by linarith : -α - δ ≤ 0)
        rw [Real.mul_rpow hs0.le hT_pos.le,
          show -α - δ = -(α + δ) by ring, Real.rpow_neg hT_pos.le] at hr
        rw [show -α - δ = -(α + δ) by ring]
        have hTpow_pos : 0 < T ^ (α + δ) := Real.rpow_pos_of_pos hT_pos _
        calc s ^ (-(α + δ))
            = T ^ (α + δ) * (s ^ (-(α + δ)) * (T ^ (α + δ))⁻¹) := by
              field_simp [hTpow_pos.ne']
          _ ≤ T ^ (α + δ) * u ^ (-(α + δ)) :=
              mul_le_mul_of_nonneg_left hr hTpow_pos.le
      have hC₂_nonneg : 0 ≤ 2 * T ^ (-δ) / L T :=
        div_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hT_pos.le _)) hLT_pos.le
      have hprob_le : μ.real {ω | u / s < X ω} ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      have hstep2 : F s u ≤ C₂ * (u ^ (-α - δ) * Real.exp (-u)) := by
        have h1 : μ.real {ω | u / s < X ω} / (s ^ α * L s⁻¹) ≤
            1 * (s ^ (-α) * (2 * T ^ (-δ) / L T * s ^ (-δ))) := by
          rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hs0.le]
          exact mul_le_mul hprob_le
            (mul_le_mul_of_nonneg_left hLs_inv (Real.rpow_nonneg hs0.le _))
            (mul_nonneg (Real.rpow_nonneg hs0.le _) (inv_nonneg.mpr hLs_pos.le)) zero_le_one
        have h2 : 1 * (s ^ (-α) * (2 * T ^ (-δ) / L T * s ^ (-δ))) =
            2 * T ^ (-δ) / L T * s ^ (-α - δ) := by
          have ha : s ^ (-α) * s ^ (-δ) = s ^ (-α - δ) := by
            rw [← Real.rpow_add hs0, ← sub_eq_add_neg]
          calc 1 * (s ^ (-α) * (2 * T ^ (-δ) / L T * s ^ (-δ)))
              = 2 * T ^ (-δ) / L T * (s ^ (-α) * s ^ (-δ)) := by ring
            _ = 2 * T ^ (-δ) / L T * s ^ (-α - δ) := by rw [ha]
        have h3 : 2 * T ^ (-δ) / L T * s ^ (-α - δ) ≤ C₂ * u ^ (-α - δ) := by
          dsimp only [C₂]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hs_pow_le hC₂_nonneg
        calc F s u
            = Real.exp (-u) * (μ.real {ω | u / s < X ω} / (s ^ α * L s⁻¹)) := rfl
          _ ≤ Real.exp (-u) * (C₂ * u ^ (-α - δ)) :=
              mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) (Real.exp_nonneg _)
          _ = C₂ * (u ^ (-α - δ) * Real.exp (-u)) := by ring
      calc F s u
          ≤ C₂ * (u ^ (-α - δ) * Real.exp (-u)) := hstep2
        _ ≤ C * (u ^ (-α - δ) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_right (le_max_right 4 C₂) hu_neg_δ_nonneg
        _ ≤ bound u :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu_pos_δ_nonneg)
              (zero_le_four.trans (le_max_left 4 C₂))
  have h_bound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    ((integrableOn_rpow_mul_exp_neg_of_gt_neg_one (by linarith : -1 < -α - δ)).add
      (integrableOn_rpow_mul_exp_neg_of_gt_neg_one (by linarith : -1 < -α + δ))).const_mul C
  have h_ptwise : ∀ᵐ u ∂volume.restrict (Ioi 0),
      Tendsto (fun s ↦ F s u) (𝓝[>] 0) (𝓝 (Real.exp (-u) * u ^ (-α))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have h_us_top : Tendsto (fun s : ℝ ↦ u / s) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
    have h1 : Tendsto (fun s : ℝ ↦ μ.real {ω | u / s < X ω} / ((u / s) ^ (-α) * L (u / s)))
        (𝓝[>] 0) (𝓝 1) := htail_ratio.comp h_us_top
    have h2 : Tendsto (fun s : ℝ ↦ L (u / s) / L s⁻¹) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, div_eq_mul_inv] using
        (hL.tendsto_div hu).comp tendsto_inv_nhdsGT_zero
    have hprod := ((tendsto_const_nhds (x := Real.exp (-u) * u ^ (-α))).mul h1).mul h2
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [h_small_mem, h_us_top.eventually_ge_atTop T] with s hs husT
    obtain ⟨hs0, _, hLs_pos⟩ := h_small_prop s hs
    have hLus_pos : 0 < L (u / s) := hL_pos_T₁ (u / s) (hT₁T.trans husT)
    dsimp only [F]
    rw [Real.div_rpow hu.le hs0.le, Real.rpow_neg hs0.le]
    field_simp [(Real.rpow_pos_of_pos hu (-α)).ne', (Real.rpow_pos_of_pos hs0 α).ne',
      hLus_pos.ne', hLs_pos.ne']
  rw [← integral_exp_neg_mul_rpow_neg hα1]
  exact (tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound
    h_bound_int h_ptwise).congr' (h_int_eq.mono fun _ h ↦ h.symm)

/-- Logarithmic specialization of Karamata's Abelian theorem: if $X \ge 0$ a.s.,
$\alpha \in (0, 1)$, $c > 0$, and $\mathbb{P}(X > x) \sim c x^{-\alpha} \log x$ as
$x \to +\infty$, then
$$1 - \mathbb{E}[\mathrm{e}^{-s X}] \sim \Gamma(1 - \alpha) c s^\alpha \log(s^{-1})
  \qquad (s \to 0^+).$$ -/
theorem tendsto_one_sub_laplace_of_rpow_mul_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_meas : Measurable X) (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (htail : (fun x : ℝ ↦ μ.real {ω | x < X ω}) ~[atTop]
      (fun x : ℝ ↦ c * x ^ (-α) * Real.log x)) :
    (fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) ~[𝓝[>] 0]
      (fun s : ℝ ↦ Real.Gamma (1 - α) * c * s ^ α * Real.log s⁻¹) := by
  have hmain := tendsto_one_sub_laplace_of_isEquivalent_rpow_mul hX_meas hX_nonneg hα0 hα1
    (isSlowlyVarying_log.const_mul hc) (measurable_const.mul Real.measurable_log)
    (htail.congr_right (Eventually.of_forall fun x ↦ by dsimp only; ring))
  exact hmain.congr_right (Eventually.of_forall fun s ↦ by dsimp only; ring)

/-- Non-vacuity witness on the Pareto distribution with scale $1$ and shape $\alpha = 1 / 2$. -/
theorem exists_isEquivalent_one_sub_laplace_rpow :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (X : ℝ → ℝ),
      Measurable X ∧ (∀ᵐ ω ∂μ, 0 ≤ X ω) ∧
      ((fun x : ℝ ↦ μ.real {ω | x < X ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)))) ∧
      ((fun s : ℝ ↦ 1 - ∫ ω, Real.exp (-(s * X ω)) ∂μ) ~[𝓝[>] 0]
        (fun s : ℝ ↦ Real.Gamma (1 - (1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ))) := by
  let μ : Measure ℝ := ProbabilityTheory.paretoMeasure 1 (1 / 2)
  have hprob : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ x :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 2)).mono fun _ hx ↦ zero_le_one.trans hx
  have htail : (fun x : ℝ ↦ μ.real {ω | x < id ω}) ~[atTop] (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hcompl : μ.real (Iic x) + μ.real (Iic x)ᶜ = 1 :=
      probReal_add_probReal_compl measurableSet_Iic
    have hset : (Iic x)ᶜ = {ω : ℝ | x < id ω} := by
      ext ω
      simp
    have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2) x
    rw [ProbabilityTheory.cdf_eq_real, ite_eq_right (not_lt.mpr hx)] at hcdf
    rw [← hset, show μ.real (Iic x)ᶜ = 1 - μ.real (Iic x) by linarith, hcdf, sub_sub_cancel,
      one_div, Real.inv_rpow (zero_le_one.trans hx), Real.rpow_neg (zero_le_one.trans hx)]
  refine ⟨μ, hprob, id, measurable_id, hnonneg, htail, ?_⟩
  have hmain := tendsto_one_sub_laplace_of_isEquivalent_rpow_mul (μ := μ) (X := id)
    measurable_id hnonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (isSlowlyVarying_const zero_lt_one) measurable_const
    (htail.congr_right (Eventually.of_forall fun _ ↦ (mul_one _).symm))
  simpa only [mul_one] using hmain

end Asymptotics
