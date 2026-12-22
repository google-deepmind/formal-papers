module

public import PaperLib.Statistics.HighDimensional.MEstimator.MoreauSaddle
public import PaperLib.Statistics.HighDimensional.MEstimator.NonlinearSystem.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Optimal Dual Multiplier `saddleBeta` for High-Dimensional M-Estimator Systems

Analyzes the squared proximal residual expectation
`mEstimatorResSqInt ρ F α β = 𝔼[((α Z + W) - prox_{(α/β) ρ}(α Z + W))²]`
for normalized convex `1`-Lipschitz losses `ρ` uniquely minimized at `0`, establishing:
- strict antitonicity and continuity in `β > 0`,
- continuity in `α > 0`,
- boundary limits (`> α² γ` as `β → 0⁺`, `< α² γ` for `β > 1 / √γ`),
- existence, uniqueness, global optimality for `mEstimatorSaddle ρ F γ α`, and continuity of
  `mEstimatorSaddleBeta ρ F γ α`.

## Main declarations

* `ProbabilityTheory.mEstimatorResSqInt`, `ProbabilityTheory.mEstimatorResSqInt_def`.
* `ProbabilityTheory.mEstimatorSaddleBeta`, `ProbabilityTheory.mEstimatorSaddleBeta_def`.
* `ProbabilityTheory.mEstimatorSaddleBeta_spec`,
  `ProbabilityTheory.continuousOn_mEstimatorSaddleBeta`.

## Formalization notes

None.

## References

* Pierre C. Bellec, Takuya Koriyama, *Error estimation and adaptive tuning for unregularized
  robust M-estimator*, arXiv:2312.13257 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Squared proximal residual expectation
`R(α, β) = 𝔼[((α Z + W) - prox_{(α/β) ρ}(α Z + W))²]` under `(Z, W) ~ N(0, 1) ⊗ F`. -/
def mEstimatorResSqInt (ρ : ℝ → ℝ) (F : Measure ℝ) (α β : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ,
    ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2
      ∂((gaussianReal 0 1).prod F)

/-- Definitional unfolding of `mEstimatorResSqInt`. -/
theorem mEstimatorResSqInt_def (ρ : ℝ → ℝ) (F : Measure ℝ) (α β : ℝ) :
    mEstimatorResSqInt ρ F α β =
      ∫ p : ℝ × ℝ,
        ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) ^ 2
          ∂((gaussianReal 0 1).prod F) := by rfl

/-- Unique positive dual maximizer `β*(α) = sup {β > 0 : α² γ ≤ R(α, β)}` of the saddle potential
`β ↦ mEstimatorSaddle ρ F γ α β`. -/
def mEstimatorSaddleBeta (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α : ℝ) : ℝ :=
  sSup {β : ℝ | 0 < β ∧ α ^ 2 * γ ≤ mEstimatorResSqInt ρ F α β}

/-- Definitional unfolding of `mEstimatorSaddleBeta`. -/
theorem mEstimatorSaddleBeta_def (ρ : ℝ → ℝ) (F : Measure ℝ) (γ α : ℝ) :
    mEstimatorSaddleBeta ρ F γ α =
      sSup {β : ℝ | 0 < β ∧ α ^ 2 * γ ≤ mEstimatorResSqInt ρ F α β} := by rfl

private lemma pos_measure_halfspace (F : Measure ℝ) [IsProbabilityMeasure F] {α : ℝ} (hα : 0 < α)
    (X₀ : ℝ) :
    0 < ((gaussianReal 0 1).prod F) {p : ℝ × ℝ | X₀ < α * p.1 + p.2} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | X₀ < α * p.1 + p.2}
  have hm : MeasurableSet S :=
    measurableSet_lt measurable_const ((measurable_const.mul measurable_fst).add measurable_snd)
  rw [Measure.prod_apply_symm hm]
  have hpos : ∀ w : ℝ, 0 < gaussianReal 0 1 (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)) := fun w ↦ by
    have hsub : Real.toEReal ⁻¹' Ioo (((X₀ - w) / α : ℝ) : EReal)
        ((((X₀ - w) / α + 1 : ℝ)) : EReal) ⊆
        Prod.mk w ⁻¹' (Prod.swap ⁻¹' S) := by
      intro z hz
      rw [EReal.preimage_coe_Ioo] at hz
      change X₀ < α * z + w
      have := (div_lt_iff₀ hα).1 hz.1
      linarith
    exact (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
      (EReal.coe_lt_coe_iff.2 (by linarith))).trans_le (measure_mono hsub)
  have hne : ∫⁻ w, gaussianReal 0 1 (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)) ∂F ≠ 0 := by
    intro h0
    have hae := (lintegral_eq_zero_iff
      (measurable_measure_prodMk_left (hm.preimage measurable_swap))).1 h0
    have hnull : F {w | ¬ gaussianReal 0 1 (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)) = 0} = 0 :=
      ae_iff.1 hae
    have huniv : {w | ¬ gaussianReal 0 1 (Prod.mk w ⁻¹' (Prod.swap ⁻¹' S)) = 0} = univ := by
      ext w; simp [(hpos w).ne']
    rw [huniv, measure_univ] at hnull
    exact one_ne_zero hnull
  exact pos_iff_ne_zero.2 hne

private lemma rSqInt_strictAntiOn {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (mEstimatorResSqInt ρ F α) (Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  have hβ₁' : 0 < β₁ := hβ₁
  have hβ₂' : 0 < β₂ := hβ₂
  set κ₁ := α / β₂; set κ₂ := α / β₁
  have hκ₁ : 0 < κ₁ := div_pos hα hβ₂'
  have hκ₂ : 0 < κ₂ := div_pos hα hβ₁'
  have hκlt : κ₁ < κ₂ := div_lt_div_of_pos_left hα hβ₁' h12
  have hbdd_r : BddAbove (range fun u : ℝ ↦ derivWithin ρ (Ioi u) u) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨u, rfl⟩
    have hmem : derivWithin ρ (Ioi u) u ∈ {s : ℝ | ∀ v : ℝ, ρ v ≥ ρ u + s * (v - u)} := by
      rw [scalar_subdifferential_eq_Icc hconv u]
      exact ⟨hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp), le_rfl⟩
    exact (abs_le.1 (abs_le_of_mem_scalar_subdifferential zero_le_one hLip hmem)).2
  set Mplus := sSup (range fun u : ℝ ↦ derivWithin ρ (Ioi u) u)
  have hMplus_pos : 0 < Mplus := by
    have hsl : ρ 1 - ρ 0 ≤ derivWithin ρ (Ioi 1) 1 := by
      have h1 := hconv.slope_le_leftDeriv_of_mem_interior (mem_univ 0)
        (by simp : (1 : ℝ) ∈ interior univ) zero_lt_one
      have h2 := hconv.leftDeriv_le_rightDeriv_of_mem_interior (by simp : (1 : ℝ) ∈ interior univ)
      rw [slope_def_field, sub_zero, div_one] at h1
      exact h1.trans h2
    exact (sub_pos.2 (hmin 1 one_ne_zero)).trans_le (hsl.trans (le_csSup hbdd_r ⟨1, rfl⟩))
  have hlt_M : (κ₁ / κ₂) * Mplus < Mplus := by
    have hrat : κ₁ / κ₂ < 1 := (div_lt_one hκ₂).2 hκlt
    nlinarith
  obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ := exists_lt_of_lt_csSup (range_nonempty _) hlt_M
  set u₁ := u₀ + 1
  have hs₁ : derivWithin ρ (Ioi u₀) u₀ ≤ derivWithin ρ (Iio u₁) u₁ := by
    have h1 := hconv.rightDeriv_le_slope_of_mem_interior (by simp : u₀ ∈ interior univ)
      (mem_univ u₁) (by linarith)
    have h2 := hconv.slope_le_leftDeriv_of_mem_interior (mem_univ u₀)
      (by simp : u₁ ∈ interior univ) (by linarith)
    exact h1.trans h2
  set X₀ := u₁ + κ₂
  have hdiff_nn : ∀ p : ℝ × ℝ, 0 ≤
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α * p.1 + p.2)) ^ 2 -
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α * p.1 + p.2)) ^ 2 := fun p ↦
    sub_nonneg.2 (sq_sub_scalarProx_mono hκ₁ hκlt.le hconv _)
  have hstrict : ∀ p : ℝ × ℝ, X₀ < α * p.1 + p.2 →
      0 < ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α * p.1 + p.2)) ^ 2 -
          ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α * p.1 + p.2)) ^ 2 := by
    intro p hp
    set x := α * p.1 + p.2
    set p₁ := scalarProx (fun u ↦ κ₁ * ρ u) x
    set p₂ := scalarProx (fun u ↦ κ₂ * ρ u) x
    have hp₂_gt : u₁ < p₂ := by
      have hbd := abs_sub_scalarProx_mul_le hκ₂.le zero_le_one hconv hLip x
      rw [mul_one] at hbd
      linarith [(abs_le.1 hbd).2]
    have hsub₂ : (x - p₂) / κ₂ ∈ {s : ℝ | ∀ v : ℝ, ρ v ≥ ρ p₂ + s * (v - p₂)} := fun v ↦ by
      have hsub0 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₂.le) x v
      simp only [smul_eq_mul] at hsub0
      have h0 := div_le_div_of_nonneg_right hsub0 hκ₂.le
      have ha : (κ₂ * ρ p₂ + (x - p₂) * (v - p₂)) / κ₂ = ρ p₂ + (x - p₂) / κ₂ * (v - p₂) := by
        field_simp [hκ₂.ne']
      have hb : κ₂ * ρ v / κ₂ = ρ v := mul_div_cancel_left₀ _ hκ₂.ne'
      linarith
    rw [scalar_subdifferential_eq_Icc hconv p₂] at hsub₂
    have hmono_l : derivWithin ρ (Iio u₁) u₁ ≤ derivWithin ρ (Iio p₂) p₂ :=
      hconv.monotoneOn_leftDeriv (by simp) (by simp) hp₂_gt.le
    have hr₂_gt : κ₁ * Mplus < x - p₂ := by
      have hge : (κ₁ / κ₂) * Mplus < (x - p₂) / κ₂ :=
        hu₀.trans_le (hs₁.trans (hmono_l.trans hsub₂.1))
      have hge1 := mul_lt_mul_of_pos_right hge hκ₂
      rwa [mul_right_comm, div_mul_cancel₀ _ hκ₂.ne', div_mul_cancel₀ _ hκ₂.ne'] at hge1
    have hsub₁ : (x - p₁) / κ₁ ∈ {s : ℝ | ∀ v : ℝ, ρ v ≥ ρ p₁ + s * (v - p₁)} := fun v ↦ by
      have hsub0 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₁.le) x v
      simp only [smul_eq_mul] at hsub0
      have h0 := div_le_div_of_nonneg_right hsub0 hκ₁.le
      have ha : (κ₁ * ρ p₁ + (x - p₁) * (v - p₁)) / κ₁ = ρ p₁ + (x - p₁) / κ₁ * (v - p₁) := by
        field_simp [hκ₁.ne']
      have hb : κ₁ * ρ v / κ₁ = ρ v := mul_div_cancel_left₀ _ hκ₁.ne'
      linarith
    rw [scalar_subdifferential_eq_Icc hconv p₁] at hsub₁
    have hr₁_le : x - p₁ ≤ κ₁ * Mplus := by
      have hle : (x - p₁) / κ₁ ≤ Mplus := hsub₁.2.trans (le_csSup hbdd_r ⟨p₁, rfl⟩)
      exact (div_le_iff₀ hκ₁).1 hle |>.trans_eq (mul_comm _ _)
    have hr₁_nn : 0 ≤ x - p₁ := by
      have h0 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₁.le) x 0
      simp only [smul_eq_mul] at h0
      have hx_pos : 0 < x := by
        have hu1_gt : 0 < x - p₂ := (mul_pos hκ₁ hMplus_pos).trans hr₂_gt
        rcases le_or_gt 0 p₂ with h2 | h2
        · linarith
        · exfalso
          have hsub0 := sub_scalarProx_mem_subdifferential (hconv.smul hκ₂.le) x 0
          simp only [smul_eq_mul] at hsub0
          have h0lt : ρ 0 < ρ p₂ := hmin p₂ h2.ne
          nlinarith
      by_contra hneg; push Not at hneg
      have hp1_gt : x < p₁ := by linarith
      have hp1_pos : 0 < p₁ := hx_pos.trans hp1_gt
      have h0lt : ρ 0 < ρ p₁ := hmin p₁ hp1_pos.ne'
      nlinarith
    nlinarith [mul_pos hκ₁ hMplus_pos]
  have hi1 := integrable_sq_sub_scalarProx zero_le_one hκ₁.le hconv hLip F α
  have hi2 := integrable_sq_sub_scalarProx zero_le_one hκ₂.le hconv hLip F α
  have hsupp : {p : ℝ × ℝ | X₀ < α * p.1 + p.2} ⊆ Function.support (fun p : ℝ × ℝ ↦
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α * p.1 + p.2)) ^ 2 -
      ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α * p.1 + p.2)) ^ 2) :=
    fun p hp ↦ (hstrict p hp).ne'
  have hpos_int : 0 < ∫ p : ℝ × ℝ,
      (((α * p.1 + p.2) - scalarProx (fun u ↦ κ₂ * ρ u) (α * p.1 + p.2)) ^ 2 -
       ((α * p.1 + p.2) - scalarProx (fun u ↦ κ₁ * ρ u) (α * p.1 + p.2)) ^ 2)
      ∂((gaussianReal 0 1).prod F) := by
    have hmeas_pos := (pos_measure_halfspace F hα X₀).trans_le (measure_mono hsupp)
    simpa using (setIntegral_pos_iff_support_of_nonneg_ae (s := univ)
      (ae_of_all _ hdiff_nn) (hi2.sub hi1).integrableOn).2 (by rwa [inter_univ])
  rw [integral_sub hi2 hi1] at hpos_int
  change mEstimatorResSqInt ρ F α β₂ < mEstimatorResSqInt ρ F α β₁
  rw [mEstimatorResSqInt_def, mEstimatorResSqInt_def]
  linarith

private lemma rSqInt_continuousOn_beta {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (F : Measure ℝ) [IsFiniteMeasure F] {α : ℝ} (hα : 0 < α) :
    ContinuousOn (mEstimatorResSqInt ρ F α) (Ioi 0) := by
  intro β hβ
  have hβ_pos : 0 < β := hβ
  have hcont_at : ContinuousAt (mEstimatorResSqInt ρ F α) β := by
    refine continuousAt_of_dominated
      (bound := fun _ ↦ (α / (β / 2)) ^ 2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds β (half_pos hβ_pos)] with β' hβ'
      have hβ'_pos : 0 < β' := by
        rw [Metric.mem_ball, Real.dist_eq] at hβ'; linarith [(abs_lt.1 hβ').1]
      exact (((lipschitzWith_id_sub_scalarProx
        (by simpa [smul_eq_mul] using hconv.smul (div_pos hα hβ'_pos).le)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)).pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds β (half_pos hβ_pos)] with β' hβ'
      have hβ'_ge : β / 2 < β' := by
        rw [Metric.mem_ball, Real.dist_eq] at hβ'; linarith [(abs_lt.1 hβ').1]
      have hβ'_pos : 0 < β' := by linarith
      refine ae_of_all _ fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _)]
      have hr := abs_sub_scalarProx_mul_le (div_pos hα hβ'_pos).le zero_le_one hconv hLip
        (α * p.1 + p.2)
      rw [mul_one] at hr
      exact pow_le_pow_left₀ (abs_nonneg _) (hr.trans (div_le_div_of_nonneg_left hα.le
        (half_pos hβ_pos) hβ'_ge.le)) 2
    · refine ae_of_all _ fun p ↦ ?_
      have hcont_r : ContinuousAt (fun β' : ℝ ↦
          (α * p.1 + p.2) - scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2)) β := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (β / 2) (ε * β ^ 2 / (2 * α + 1)), by positivity, fun β' hβ' ↦ ?_⟩
        rw [Real.dist_eq] at hβ' ⊢
        have ht1 : |β' - β| < β / 2 := lt_of_lt_of_le hβ' (min_le_left _ _)
        have ht2 : |β' - β| < ε * β ^ 2 / (2 * α + 1) := lt_of_lt_of_le hβ' (min_le_right _ _)
        have hβ'_ge : β / 2 < β' := by linarith [(abs_lt.1 ht1).1]
        have hβ'_pos : 0 < β' := by linarith
        have hsub : ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2)) -
            ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2)) =
            scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2) -
            scalarProx (fun u ↦ (α / β') * ρ u) (α * p.1 + p.2) := by ring
        rw [hsub]
        have hlip := abs_scalarProx_sub_scalarProx_le zero_le_one (div_pos hα hβ_pos)
          (div_pos hα hβ'_pos) hconv hLip (α * p.1 + p.2)
        rw [mul_one] at hlip
        have hdiff : |α / β - α / β'| = α * |β' - β| / (β * β') := by
          rw [show α / β - α / β' = α * (β' - β) / (β * β') by
              field_simp [hβ_pos.ne', hβ'_pos.ne'],
            abs_div, abs_mul, abs_of_pos hα, abs_of_pos (mul_pos hβ_pos hβ'_pos)]
        rw [hdiff] at hlip
        have hden : β ^ 2 / 2 ≤ β * β' := by nlinarith
        have hle1 : α * |β' - β| / (β * β') ≤ (2 * α + 1) / β ^ 2 * |β' - β| := by
          have h1 : α * |β' - β| / (β * β') ≤ α * |β' - β| / (β ^ 2 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have h2 : α * |β' - β| / (β ^ 2 / 2) = 2 * α / β ^ 2 * |β' - β| := by
            field_simp [hβ_pos.ne']
          have h3 : 2 * α / β ^ 2 * |β' - β| ≤ (2 * α + 1) / β ^ 2 * |β' - β| := by
            gcongr; linarith
          exact h1.trans (h2.le.trans h3)
        have hlt_eps : (2 * α + 1) / β ^ 2 * |β' - β| < ε := by
          have h1 := mul_lt_mul_of_pos_left ht2 (by positivity : 0 < (2 * α + 1) / β ^ 2)
          have h2 : (2 * α + 1) / β ^ 2 * (ε * β ^ 2 / (2 * α + 1)) = ε := by
            field_simp [hβ_pos.ne', (show (0 : ℝ) < 2 * α + 1 by positivity).ne']
          linarith
        exact hlip.trans_lt (hle1.trans_lt hlt_eps)
      exact hcont_r.pow 2
  exact hcont_at.continuousWithinAt

private lemma rSqInt_continuousOn_alpha {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (F : Measure ℝ) [IsFiniteMeasure F] {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun α ↦ mEstimatorResSqInt ρ F α β) (Ioi 0) := by
  intro α hα
  have hα_pos : 0 < α := hα
  have hcont_at : ContinuousAt (fun α' ↦ mEstimatorResSqInt ρ F α' β) α := by
    refine continuousAt_of_dominated
      (bound := fun _ ↦ (2 * α / β) ^ 2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds α (half_pos hα_pos)] with α' hα'
      have hα'_pos : 0 < α' := by
        rw [Metric.mem_ball, Real.dist_eq] at hα'; linarith [(abs_lt.1 hα').1]
      exact (((lipschitzWith_id_sub_scalarProx
        (by simpa [smul_eq_mul] using hconv.smul (div_pos hα'_pos hβ).le)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)).pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds α (half_pos hα_pos)] with α' hα'
      have hα'_pos : 0 < α' := by
        rw [Metric.mem_ball, Real.dist_eq] at hα'; linarith [(abs_lt.1 hα').1]
      have hα'_le : α' ≤ 2 * α := by
        rw [Metric.mem_ball, Real.dist_eq] at hα'; linarith [(abs_lt.1 hα').2]
      refine ae_of_all _ fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (_ - _)]
      have hr := abs_sub_scalarProx_mul_le (div_pos hα'_pos hβ).le zero_le_one hconv hLip
        (α' * p.1 + p.2)
      rw [mul_one] at hr
      exact pow_le_pow_left₀ (abs_nonneg _)
        (hr.trans (div_le_div_of_nonneg_right hα'_le hβ.le)) 2
    · refine ae_of_all _ fun p ↦ ?_
      have hcont_r : ContinuousAt (fun α' : ℝ ↦
          (α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)) α := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨min (α / 2) (ε / (|p.1| + 1 / β + 1)), by positivity, fun α' hα' ↦ ?_⟩
        rw [Real.dist_eq] at hα' ⊢
        have ht1 : |α' - α| < α / 2 := lt_of_lt_of_le hα' (min_le_left _ _)
        have ht2 : |α' - α| < ε / (|p.1| + 1 / β + 1) := lt_of_lt_of_le hα' (min_le_right _ _)
        have hα'_pos : 0 < α' := by linarith [(abs_lt.1 ht1).1]
        have h1 : |((α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)) -
            ((α * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α * p.1 + p.2))| ≤
            |α' - α| * |p.1| := by
          have h0 := (lipschitzWith_id_sub_scalarProx
            (by simpa [smul_eq_mul] using hconv.smul (div_pos hα'_pos hβ).le)).dist_le_mul
            (α' * p.1 + p.2) (α * p.1 + p.2)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h0
          rwa [show (α' * p.1 + p.2) - (α * p.1 + p.2) = (α' - α) * p.1 by ring, abs_mul] at h0
        have h2 : |scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2) -
            scalarProx (fun u ↦ (α' / β) * ρ u) (α * p.1 + p.2)| ≤ |α' - α| * (1 / β) := by
          have h0 := abs_scalarProx_sub_scalarProx_le zero_le_one (div_pos hα_pos hβ)
            (div_pos hα'_pos hβ) hconv hLip (α * p.1 + p.2)
          rw [mul_one, show α / β - α' / β = -((α' - α) / β) by ring, abs_neg, abs_div,
            abs_of_pos hβ] at h0
          exact h0.trans_eq (by ring)
        have htri : |((α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)) -
            ((α * p.1 + p.2) - scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2))| ≤
            |α' - α| * (|p.1| + 1 / β + 1) := by
          calc _ = |(((α' * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α' * p.1 + p.2)) -
                ((α * p.1 + p.2) - scalarProx (fun u ↦ (α' / β) * ρ u) (α * p.1 + p.2))) +
                (scalarProx (fun u ↦ (α / β) * ρ u) (α * p.1 + p.2) -
                scalarProx (fun u ↦ (α' / β) * ρ u) (α * p.1 + p.2))| := by congr 1; ring
            _ ≤ _ := abs_add_le _ _
            _ ≤ |α' - α| * |p.1| + |α' - α| * (1 / β) := add_le_add h1 h2
            _ ≤ |α' - α| * (|p.1| + 1 / β + 1) := by nlinarith [abs_nonneg (α' - α)]
        exact htri.trans_lt ((lt_div_iff₀ (by positivity : 0 < |p.1| + 1 / β + 1)).1 ht2)
      exact hcont_r.pow 2
  exact hcont_at.continuousWithinAt

private lemma rSqInt_le_div_sq {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ) (hLip : LipschitzWith 1 ρ)
    (F : Measure ℝ) [IsProbabilityMeasure F] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    mEstimatorResSqInt ρ F α β ≤ (α / β) ^ 2 := by
  have hi := integrable_sq_sub_scalarProx zero_le_one (div_pos hα hβ).le hconv hLip F α
  have hmono := integral_mono hi (integrable_const ((α / β) ^ 2)) fun p ↦ by
    have hr := abs_sub_scalarProx_mul_le (div_pos hα hβ).le zero_le_one hconv hLip (α * p.1 + p.2)
    rw [mul_one] at hr
    rw [← sq_abs (_ - _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hr 2
  simpa [mEstimatorResSqInt_def] using hmono

private lemma tendsto_scalarProx_zero_atTop {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x) (x : ℝ) :
    Tendsto (fun κ : ℝ ↦ scalarProx (fun u ↦ κ * ρ u) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m := min (ρ ε - ρ 0) (ρ (-ε) - ρ 0)
  have hm : 0 < m :=
    lt_min (sub_pos.2 (hmin ε hε.ne')) (sub_pos.2 (hmin (-ε) (neg_ne_zero.2 hε.ne')))
  refine ⟨x ^ 2 / (2 * m) + 1, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  rw [Real.dist_eq, sub_zero]
  set p := scalarProx (fun u ↦ κ * ρ u) x
  have hle := scalarProx_le (hconv.smul hκ_pos.le) x 0
  simp only [smul_eq_mul, sub_zero] at hle
  have hρ_le : κ * (ρ p - ρ 0) ≤ x ^ 2 / 2 := by nlinarith [sq_nonneg (x - p)]
  by_contra habs
  push Not at habs
  have hρ_ge : m ≤ ρ p - ρ 0 := by
    rcases le_or_gt 0 p with hp0 | hp0
    · have hp_ge : ε ≤ p := by rwa [abs_of_nonneg hp0] at habs
      have hmono : ρ ε ≤ ρ p := by
        rcases eq_or_lt_of_le hp_ge with heq | hlt
        · rw [heq]
        · have hsl := hconv.secant_mono (mem_univ 0) (mem_univ ε) (mem_univ p)
            hε.ne' (hε.trans hlt).ne' hlt.le
          simp only [sub_zero] at hsl
          have h0 : 0 < (ρ ε - ρ 0) / ε := div_pos (sub_pos.2 (hmin ε hε.ne')) hε
          have hpos : 0 < (ρ p - ρ 0) / p := h0.trans_le hsl
          have hmul := (div_le_div_iff₀ hε (hε.trans hlt)).1 hsl
          nlinarith [sub_pos.2 (hmin ε hε.ne')]
      exact (min_le_left _ _).trans (by linarith)
    · have hp_le : p ≤ -ε := by rw [abs_of_neg hp0] at habs; linarith
      have hmono : ρ (-ε) ≤ ρ p := by
        rcases eq_or_lt_of_le hp_le with heq | hlt
        · rw [heq]
        · have hsl := hconv.secant_mono (mem_univ 0) (mem_univ p) (mem_univ (-ε))
            (by linarith) (by linarith) hlt.le
          have h1 : (ρ p - ρ 0) / p ≤ (ρ (-ε) - ρ 0) / (-ε) := by simpa only [sub_zero] using hsl
          have h2 : p * ((ρ (-ε) - ρ 0) / (-ε)) ≤ ρ p - ρ 0 := by
            have h := mul_le_mul_of_nonpos_left h1 hp0.le
            rwa [mul_div_cancel₀ _ hp0.ne] at h
          have h3 : (ρ p - ρ 0) * (-ε) ≤ p * (ρ (-ε) - ρ 0) := by
            have h := mul_le_mul_of_nonpos_right h2 (by linarith : -ε ≤ 0)
            rwa [mul_assoc, div_mul_cancel₀ _ (by linarith : -ε ≠ 0)] at h
          nlinarith [sub_pos.2 (hmin (-ε) (neg_ne_zero.2 hε.ne'))]
      exact (min_le_right _ _).trans (by linarith)
  have h1 : x ^ 2 / 2 < κ * m := by
    have hlt := mul_lt_mul_of_pos_right (show x ^ 2 / (2 * m) < κ by linarith) hm
    have ha : x ^ 2 / (2 * m) * m = x ^ 2 / 2 := by field_simp [hm.ne']
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hρ_ge hκ_pos.le]

private lemma exists_beta_rSqInt_gt {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ α : ℝ} (hγ1 : γ < 1) (hα : 0 < α) :
    ∃ β > (0 : ℝ), α ^ 2 * γ < mEstimatorResSqInt ρ F α β := by
  have hmin0 : ∀ u : ℝ, ρ 0 ≤ ρ u := fun u ↦ by
    rcases eq_or_ne u 0 with rfl | hne
    · exact le_rfl
    · exact (hmin u hne).le
  have hgap : 0 < (1 - γ) / 2 := by linarith
  obtain ⟨M, hM_pos, hFM⟩ := nonempty_absQuantile_set F hgap
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.2| < M}
  have hS_meas : MeasurableSet S := measurableSet_lt (continuous_abs.comp continuous_snd).measurable
    measurable_const
  let μ := (gaussianReal 0 1).prod F
  have hF_lt : (1 + γ) / 2 ≤ F.real {w : ℝ | |w| < M} := by
    have hcompl : {w : ℝ | |w| < M}ᶜ = {w : ℝ | M ≤ |w|} := by ext w; simp
    have hprob := probReal_add_probReal_compl (μ := F) (s := {w : ℝ | |w| < M})
      (measurableSet_lt continuous_abs.measurable measurable_const)
    rw [hcompl] at hprob
    simp only [Measure.real] at hprob ⊢
    linarith
  let f : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    S.indicator (fun p ↦ ((α * p.1 + p.2) -
      scalarProx (fun u ↦ (α * (n + 1 : ℝ)) * ρ u) (α * p.1 + p.2)) ^ 2) p
  let g : ℝ × ℝ → ℝ := S.indicator (fun p ↦ (α * p.1 + p.2) ^ 2)
  let bnd : ℝ × ℝ → ℝ := fun p ↦ 2 * α ^ 2 * p.1 ^ 2 + 2 * M ^ 2
  have hsq_g : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hbnd_int : Integrable bnd μ :=
    ((hsq_g.comp_fst F).const_mul (2 * α ^ 2)).add (integrable_const _)
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) μ := fun n ↦ by
    have hκn : 0 ≤ α * (n + 1 : ℝ) := by positivity
    have hc : Continuous (fun p : ℝ × ℝ ↦ ((α * p.1 + p.2) -
        scalarProx (fun u ↦ (α * (n + 1 : ℝ)) * ρ u) (α * p.1 + p.2)) ^ 2) :=
      ((lipschitzWith_id_sub_scalarProx
        (by simpa [smul_eq_mul] using hconv.smul hκn)).continuous.comp
        ((continuous_const.mul continuous_fst).add continuous_snd)).pow 2
    exact (hc.measurable.indicator hS_meas).aestronglyMeasurable
  have hf_bd : ∀ n : ℕ, ∀ᵐ p ∂μ, ‖f n p‖ ≤ bnd p := fun n ↦ ae_of_all _ fun p ↦ by
    dsimp only [f, bnd]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := sq_sub_scalarProx_le_sq (by positivity : 0 ≤ α * (n + 1 : ℝ)) hconv hmin0
        (α * p.1 + p.2)
      have h2 : |p.2| < M := hp
      have h3 : p.2 ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
      have h4 : (α * p.1 + p.2) ^ 2 ≤ 2 * α ^ 2 * p.1 ^ 2 + 2 * p.2 ^ 2 := by
        nlinarith [sq_nonneg (α * p.1 - p.2)]
      linarith
    · rw [indicator_of_notMem hp, norm_zero]; positivity
  have htend : Tendsto (fun n : ℕ ↦ ∫ p, f n p ∂μ) atTop (𝓝 (∫ p, g p ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence bnd hf_meas hbnd_int hf_bd ?_
    refine ae_of_all _ fun p ↦ ?_
    dsimp only [f, g]
    by_cases hp : p ∈ S
    · simp only [indicator_of_mem hp]
      have hκ_top : Tendsto (fun n : ℕ ↦ α * (n + 1 : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hα
      have hp_zero := (tendsto_scalarProx_zero_atTop hconv hmin (α * p.1 + p.2)).comp hκ_top
      have hsub := (tendsto_const_nhds (x := α * p.1 + p.2)).sub hp_zero
      simpa only [Function.comp_apply, sub_zero] using hsub.pow 2
    · simp only [indicator_of_notMem hp]; exact tendsto_const_nhds
  have hg_ge : α ^ 2 * ((1 + γ) / 2) ≤ ∫ p, g p ∂μ := by
    have hg_int : Integrable g μ := hbnd_int.mono'
      ((((continuous_const.mul continuous_fst).add continuous_snd).pow 2).measurable.indicator
        hS_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ by
        dsimp only [g, bnd]
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h3 : p.2 ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hp) 2
          nlinarith [sq_nonneg (α * p.1 - p.2)]
        · rw [indicator_of_notMem hp, norm_zero]; positivity)
    rw [MeasureTheory.integral_prod_symm _ hg_int]
    have hslice (w : ℝ) : ({w' : ℝ | |w'| < M}.indicator (fun _ ↦ α ^ 2) w) ≤
        ∫ z : ℝ, g (z, w) ∂(gaussianReal 0 1) := by
      by_cases hw : |w| < M
      · rw [indicator_of_mem hw]
        have heq : (fun z : ℝ ↦ g (z, w)) = fun z ↦ α ^ 2 * z ^ 2 + (2 * α * w * z + w ^ 2) := by
          funext z; dsimp only [g]; rw [indicator_of_mem (show (z, w) ∈ S from hw)]; ring
        rw [heq]
        have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
          (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
            measurable_id.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
        have hint2 : Integrable (fun z : ℝ ↦ 2 * α * w * z + w ^ 2) (gaussianReal 0 1) :=
          (hid.const_mul (2 * α * w)).add (integrable_const (w ^ 2))
        rw [integral_add (hsq_g.const_mul (α ^ 2)) hint2,
          integral_add (hid.const_mul (2 * α * w)) (integrable_const (w ^ 2)),
          integral_const_mul, integral_const_mul,
          TauCeti.Probability.integral_sq_gaussianReal 0 1,
          integral_id_gaussianReal, integral_const]
        simp only [zero_pow two_ne_zero, NNReal.coe_one, zero_add, mul_one, mul_zero, add_zero,
          probReal_univ, one_smul]
        nlinarith [sq_nonneg w]
      · rw [indicator_of_notMem hw]
        have heq : (fun z : ℝ ↦ g (z, w)) = fun _ ↦ 0 := by
          funext z; dsimp only [g]; exact indicator_of_notMem (show (z, w) ∉ S from hw) _
        rw [heq, integral_zero]
    have hmono := integral_mono ((integrable_const (α ^ 2)).indicator
        (measurableSet_lt continuous_abs.measurable measurable_const))
      hg_int.integral_prod_right hslice
    rw [integral_indicator_const _ (measurableSet_lt continuous_abs.measurable measurable_const),
      smul_eq_mul, mul_comm] at hmono
    exact (mul_le_mul_of_nonneg_left hF_lt (sq_nonneg α)).trans hmono
  have hlt_lim : α ^ 2 * γ < ∫ p, g p ∂μ := by nlinarith [sq_pos_of_pos hα]
  obtain ⟨n, hn⟩ := (htend.eventually (Ioi_mem_nhds hlt_lim)).exists
  refine ⟨1 / (n + 1 : ℝ), by positivity, ?_⟩
  have hdiv : α / (1 / (n + 1 : ℝ)) = α * (n + 1 : ℝ) := by field_simp
  have hle_full : ∫ p, f n p ∂μ ≤ mEstimatorResSqInt ρ F α (1 / (n + 1 : ℝ)) := by
    have hi := integrable_sq_sub_scalarProx zero_le_one (by positivity : 0 ≤ α / (1 / (n + 1 : ℝ)))
      hconv hLip F α
    rw [mEstimatorResSqInt_def]
    refine integral_mono (hbnd_int.mono' (hf_meas n) (hf_bd n)) hi fun p ↦ ?_
    dsimp only [f]
    rw [hdiv]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]; exact sq_nonneg _
  exact hn.trans_le hle_full

/-- Existence, uniqueness, upper bound `≤ 1 / √γ`, and global saddle optimality of
`mEstimatorSaddleBeta ρ F γ α`. -/
theorem mEstimatorSaddleBeta_spec {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ α : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hα : 0 < α) :
    let βs := mEstimatorSaddleBeta ρ F γ α
    0 < βs ∧ βs ≤ 1 / √γ ∧ mEstimatorResSqInt ρ F α βs = α ^ 2 * γ ∧
      (∀ β : ℝ, 0 < β → mEstimatorResSqInt ρ F α β = α ^ 2 * γ → β = βs) ∧
      (∀ β : ℝ, 0 < β → mEstimatorSaddle ρ F γ α β ≤ mEstimatorSaddle ρ F γ α βs) := by
  obtain ⟨β_lo, hβ_lo_pos, hlo⟩ := exists_beta_rSqInt_gt hconv hLip hmin F hγ1 hα
  set β_hi := 2 / √γ
  have hβ_hi_pos : 0 < β_hi := by positivity
  have hhi : mEstimatorResSqInt ρ F α β_hi < α ^ 2 * γ := by
    have h1 := rSqInt_le_div_sq hconv hLip F hα hβ_hi_pos
    have h2 : (α / β_hi) ^ 2 = α ^ 2 * γ / 4 := by
      dsimp only [β_hi]
      rw [div_div_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hγ0.le]; ring
    nlinarith [sq_pos_of_pos hα]
  have hlo_lt_hi : β_lo < β_hi := by
    by_contra hge; push Not at hge
    have hanti := rSqInt_strictAntiOn hconv hLip hmin F hα
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · linarith [hanti hβ_hi_pos hβ_lo_pos hlt]
  have hcont := (rSqInt_continuousOn_beta hconv hLip F hα).mono
    (fun β (hβ : β ∈ Icc β_lo β_hi) ↦ (hβ_lo_pos.trans_le hβ.1 : 0 < β))
  obtain ⟨β₀, hβ₀_mem, hβ₀_eq⟩ := intermediate_value_Icc' hlo_lt_hi.le hcont ⟨hhi.le, hlo.le⟩
  have hβ₀_pos : 0 < β₀ := hβ_lo_pos.trans_le hβ₀_mem.1
  have hanti := rSqInt_strictAntiOn hconv hLip hmin F hα
  have hset_eq : {β : ℝ | 0 < β ∧ α ^ 2 * γ ≤ mEstimatorResSqInt ρ F α β} = Ioc 0 β₀ := by
    ext β; simp only [mem_ofPred_eq, mem_Ioc]; constructor
    · rintro ⟨hβ, hle⟩
      refine ⟨hβ, ?_⟩
      by_contra hgt; push Not at hgt
      linarith [hanti hβ₀_pos hβ hgt]
    · rintro ⟨hβ, hle⟩
      refine ⟨hβ, ?_⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hβ₀_eq.ge
      · exact (hβ₀_eq ▸ hanti hβ hβ₀_pos hlt).le
  have hβs_eq : mEstimatorSaddleBeta ρ F γ α = β₀ := by
    rw [mEstimatorSaddleBeta_def, hset_eq, csSup_Ioc hβ₀_pos]
  have hβ₀_le : β₀ ≤ 1 / √γ := by
    by_contra hgt; push Not at hgt
    have h1 := rSqInt_le_div_sq hconv hLip F hα hβ₀_pos
    have h2 : α / β₀ < α * √γ := by
      rw [div_lt_iff₀ hβ₀_pos]
      have := mul_lt_mul_of_pos_left hgt (mul_pos hα (Real.sqrt_pos.2 hγ0))
      have ha : α * √γ * (1 / √γ) = α := by field_simp [(Real.sqrt_pos.2 hγ0).ne']
      linarith
    have h3 : (α / β₀) ^ 2 < α ^ 2 * γ := by
      have := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hγ0.le] at this
    linarith
  have huniq : ∀ β : ℝ, 0 < β → mEstimatorResSqInt ρ F α β = α ^ 2 * γ → β = β₀ := by
    intro β hβ heq
    rcases lt_trichotomy β β₀ with hlt | rfl | hgt
    · linarith [hanti hβ hβ₀_pos hlt]
    · rfl
    · linarith [hanti hβ₀_pos hβ hgt]
  have hmax : ∀ β : ℝ, 0 < β → mEstimatorSaddle ρ F γ α β ≤ mEstimatorSaddle ρ F γ α β₀ := by
    intro β hβ
    have hcc := concaveOn_mEstimatorSaddle_beta (γ := γ) zero_le_one hα hconv hLip F
    have hd := hasDerivAt_mEstimatorSaddle_beta (γ := γ) zero_le_one hα hβ₀_pos hconv hLip F
    have hd0 : HasDerivAt (fun β' ↦ mEstimatorSaddle ρ F γ α β') 0 β₀ := by
      have hz : (mEstimatorResSqInt ρ F α β₀ - α ^ 2 * γ) / (2 * α) = 0 := by
        rw [hβ₀_eq, sub_self, zero_div]
      rw [← mEstimatorResSqInt_def] at hd
      exact hz ▸ hd
    have hconv_neg : ConvexOn ℝ (Ioi 0) (fun β' ↦ -mEstimatorSaddle ρ F γ α β') := hcc.neg
    have hd0_neg : HasDerivAt (fun β' ↦ -mEstimatorSaddle ρ F γ α β') 0 β₀ := by
      simpa only [neg_zero] using hd0.fun_neg
    rcases lt_trichotomy β β₀ with hlt | rfl | hgt
    · have hsl := hconv_neg.slope_le_of_hasDerivAt hβ hβ₀_pos hlt hd0_neg
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at hsl
      linarith
    · exact le_rfl
    · have hsl := hconv_neg.deriv_le_slope hβ₀_pos hβ hgt hd0_neg.differentiableAt
      rw [hd0_neg.deriv, slope_def_field, le_div_iff₀ (sub_pos.2 hgt)] at hsl
      linarith
  rw [hβs_eq]
  exact ⟨hβ₀_pos, hβ₀_le, hβ₀_eq, huniq, hmax⟩

/-- Continuity of `α ↦ mEstimatorSaddleBeta ρ F γ α` on `(0, ∞)`. -/
theorem continuousOn_mEstimatorSaddleBeta {ρ : ℝ → ℝ} (hconv : ConvexOn ℝ univ ρ)
    (hLip : LipschitzWith 1 ρ) (hmin : ∀ x : ℝ, x ≠ 0 → ρ 0 < ρ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ContinuousOn (mEstimatorSaddleBeta ρ F γ) (Ioi 0) := by
  intro α hα
  have hα_pos : 0 < α := hα
  obtain ⟨hβ_pos, -, hβ_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα_pos
  set β₀ := mEstimatorSaddleBeta ρ F γ α
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set δ := min (ε / 2) (β₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hβ_pos)
  have hlo_pos : 0 < β₀ - δ := by linarith [min_le_right (ε / 2) (β₀ / 2)]
  have hhi_pos : 0 < β₀ + δ := by linarith
  have hanti := rSqInt_strictAntiOn hconv hLip hmin F hα_pos
  have h1 : α ^ 2 * γ < mEstimatorResSqInt ρ F α (β₀ - δ) :=
    hβ_eq ▸ hanti hlo_pos hβ_pos (by linarith)
  have h2 : mEstimatorResSqInt ρ F α (β₀ + δ) < α ^ 2 * γ :=
    hβ_eq ▸ hanti hβ_pos hhi_pos (by linarith)
  have hc1 : ContinuousWithinAt (fun α' ↦ mEstimatorResSqInt ρ F α' (β₀ - δ) - α' ^ 2 * γ)
      (Ioi 0) α :=
    (rSqInt_continuousOn_alpha hconv hLip F hlo_pos α hα).sub
      (((continuous_pow 2).mul continuous_const).continuousWithinAt)
  have hc2 : ContinuousWithinAt (fun α' ↦ α' ^ 2 * γ - mEstimatorResSqInt ρ F α' (β₀ + δ))
      (Ioi 0) α :=
    (((continuous_pow 2).mul continuous_const).continuousWithinAt).sub
      (rSqInt_continuousOn_alpha hconv hLip F hhi_pos α hα)
  have hev1 := hc1.eventually (Ioi_mem_nhds (sub_pos.2 h1))
  have hev2 := hc2.eventually (Ioi_mem_nhds (sub_pos.2 h2))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hev1.and hev2)
  refine ⟨η, hη, fun α' hα' hdist ↦ ?_⟩
  have hα'_pos : 0 < α' := hα'
  obtain ⟨hg1, hg2⟩ := hball ⟨hdist, hα'⟩
  have hg1' : α' ^ 2 * γ < mEstimatorResSqInt ρ F α' (β₀ - δ) := sub_pos.1 hg1
  have hg2' : mEstimatorResSqInt ρ F α' (β₀ + δ) < α' ^ 2 * γ := sub_pos.1 hg2
  obtain ⟨hβ'_pos, -, hβ'_eq, -, -⟩ := mEstimatorSaddleBeta_spec hconv hLip hmin F hγ0 hγ1 hα'_pos
  have hanti' := rSqInt_strictAntiOn hconv hLip hmin F hα'_pos
  have hgt : β₀ - δ < mEstimatorSaddleBeta ρ F γ α' := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hβ'_eq; linarith
    · linarith [hanti' hβ'_pos hlo_pos hlt]
  have hlt : mEstimatorSaddleBeta ρ F γ α' < β₀ + δ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hβ'_eq; linarith
    · linarith [hanti' hhi_pos hβ'_pos hlt]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (β₀ / 2)]

end ProbabilityTheory

end

end
