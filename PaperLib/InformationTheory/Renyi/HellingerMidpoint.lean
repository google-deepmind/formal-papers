/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Divergence

/-!
# Hellinger Midpoint Measure and Order-1/2 Rényi–Kullback–Leibler Identity

This module defines the normalized geometric-mean (Hellinger midpoint) probability measure
$\gamma(\mu, \nu)$ between two measures $\mu, \nu$ on a measurable space $(X, \mathcal{X})$ and
proves the exact variational decomposition
$$D_{1/2}(\mu \Vert \nu) = D_{\mathrm{KL}}(\gamma(\mu, \nu) \Vert \mu)
  + D_{\mathrm{KL}}(\gamma(\mu, \nu) \Vert \nu)$$
for all non-singular probability measures $\mu, \nu$ (`¬ μ ⟂ₘ ν`).

## Main declarations

* `InformationTheory.hellingerMidpoint`: normalized geometric-mean measure
  $H_{1/2}(\mu \Vert \nu)^{-1} (d\mu/d(\mu+\nu))^{1/2} (d\nu/d(\mu+\nu))^{1/2} (\mu+\nu)$, with
  `_def` lemma.
* `InformationTheory.hellingerMidpoint_comm`, `InformationTheory.hellingerMidpoint_self`,
  `InformationTheory.hellingerMidpoint_absolutelyContinuous_left`,
  `InformationTheory.hellingerMidpoint_absolutelyContinuous_right`: symmetry, idempotence, and
  marginal absolute continuity.
* `InformationTheory.isProbabilityMeasure_hellingerMidpoint`,
  `InformationTheory.isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular`,
  `InformationTheory.hellingerMidpoint_withDensity_eq`: probability normalization and density
  representation relative to a common dominating measure.
* `InformationTheory.klDiv_hellingerMidpoint_left_ne_top`,
  `InformationTheory.klDiv_hellingerMidpoint_right_ne_top`,
  `InformationTheory.renyiDiv_half_eq_add_klDiv`,
  `InformationTheory.toReal_renyiDiv_half_eq_add_klDiv`: finiteness of the marginal KL divergences
  and exact order-$\frac{1}{2}$ Rényi–KL decomposition in `ℝ≥0∞` and `ℝ`.
* `InformationTheory.exists_bool_hellingerMidpoint_klDiv_pos_lt_top`: non-vacuity witness on `Bool`.

## References

* Zhuoer Shen, *A statistical theory for blind denoising: minimax estimation of the noise level
  from a single sample*, arXiv:2609.33008 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section HellingerMidpoint

variable {X : Type*} [MeasurableSpace X]

/-- The **Hellinger midpoint measure** between measures $\mu$ and $\nu$, obtained by normalizing
the geometric-mean density $(d\mu / d(\mu+\nu))^{1/2} (d\nu / d(\mu+\nu))^{1/2} \, d(\mu+\nu)$ by
the Hellinger affinity $H_{1/2}(\mu \Vert \nu)$. -/
noncomputable def hellingerMidpoint (μ ν : Measure X) : Measure X :=
  (ehellingerAffinity μ ν)⁻¹ •
    (μ + ν).withDensity
      (fun x ↦ μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ))

/-- Definitional unfolding of `hellingerMidpoint` for measures $\mu, \nu$. -/
theorem hellingerMidpoint_def (μ ν : Measure X) :
    hellingerMidpoint μ ν =
      (ehellingerAffinity μ ν)⁻¹ •
        (μ + ν).withDensity
          (fun x ↦ μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ)) :=
  (rfl)

/-- Symmetry of the Hellinger midpoint measure for $\sigma$-finite measures $\mu, \nu$. -/
theorem hellingerMidpoint_comm (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] :
    hellingerMidpoint μ ν = hellingerMidpoint ν μ := by
  rw [hellingerMidpoint_def, hellingerMidpoint_def, ehellingerAffinity_comm, add_comm μ ν]
  congr 2
  ext x
  rw [mul_comm]

private lemma rpow_half_mul_rpow_half (a : ℝ≥0∞) :
    a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ∞ with rfl | hatop
  · simp
  rw [← ENNReal.rpow_add _ _ ha0 hatop]
  norm_num

private lemma ennreal_mul_right_cancel {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (h : a * c = b * c) : a = b := by
  calc
    a = a * (c * c⁻¹) := by rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]
    _ = (a * c) * c⁻¹ := by rw [mul_assoc]
    _ = (b * c) * c⁻¹ := by rw [h]
    _ = b := by rw [mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, mul_one]

private lemma ehellingerAffinity_pos_of_not_mutuallySingular {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] (h : ¬ μ ⟂ₘ ν) :
    0 < ehellingerAffinity μ ν := by
  rw [pos_iff_ne_zero, ehellingerAffinity_def, ne_eq,
    hellingerIntegral_eq_zero_iff (by norm_num) (by norm_num)]
  exact h

private lemma ehellingerAffinity_ne_top {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ehellingerAffinity μ ν ≠ ∞ := by
  rw [ehellingerAffinity_def]
  exact ((hellingerIntegral_le_one (μ := μ) (ν := ν) (by norm_num)).trans_lt
    ENNReal.one_lt_top).ne

private lemma rnDeriv_withDensity_add_mul_add {ρ : Measure X} [SigmaFinite ρ]
    {f g : X → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf_top : ∀ x, f x ≠ ∞) (hg_top : ∀ x, g x ≠ ∞) :
    (fun x ↦ (ρ.withDensity f).rnDeriv (ρ.withDensity f + ρ.withDensity g) x * (f x + g x))
      =ᵐ[ρ] f := by
  have : SigmaFinite (ρ.withDensity f) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ hf_top)
  have : SigmaFinite (ρ.withDensity g) :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ hg_top)
  have h1 := Measure.rnDeriv_mul_rnDeriv
    (μ := ρ.withDensity f) (ν := ρ.withDensity f + ρ.withDensity g) (κ := ρ)
    (Measure.AbsolutelyContinuous.rfl.add_right (ρ.withDensity g))
  have h2 : (ρ.withDensity f + ρ.withDensity g).rnDeriv ρ =ᵐ[ρ] f + g := by
    rw [← withDensity_add_left hf g]
    exact Measure.rnDeriv_withDensity ρ (hf.add hg)
  have h3 := Measure.rnDeriv_withDensity ρ hf
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [← Pi.add_apply (f := f) (g := g) x, ← hx2, ← Pi.mul_apply, hx1, hx3]

/-- For any probability measure $\mu$, the Hellinger midpoint of $\mu$ with itself equals $\mu$. -/
@[simp, grind =]
theorem hellingerMidpoint_self (μ : Measure X) [IsProbabilityMeasure μ] :
    hellingerMidpoint μ μ = μ := by
  rw [hellingerMidpoint_def, ehellingerAffinity_self, measure_univ, inv_one, one_smul]
  have hpow : (fun x ↦ μ.rnDeriv (μ + μ) x ^ (1 / 2 : ℝ) * μ.rnDeriv (μ + μ) x ^ (1 / 2 : ℝ)) =
      μ.rnDeriv (μ + μ) := funext fun x ↦ rpow_half_mul_rpow_half (μ.rnDeriv (μ + μ) x)
  rw [hpow]
  exact Measure.withDensity_rnDeriv_eq μ (μ + μ) (Measure.AbsolutelyContinuous.rfl.add_right μ)

/-- Absolute continuity of the Hellinger midpoint measure with respect to its left marginal for
$\sigma$-finite measures $\mu, \nu$. -/
theorem hellingerMidpoint_absolutelyContinuous_left {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] :
    hellingerMidpoint μ ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
  rw [hellingerMidpoint_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  have hset : ∫⁻ x in s, μ.rnDeriv (μ + ν) x ∂(μ + ν) = 0 := by
    rw [Measure.setLIntegral_rnDeriv' (Measure.AbsolutelyContinuous.rfl.add_right ν) hs, hμs]
  have hae := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv μ (μ + ν))).1 hset
  have hzero : ∫⁻ x in s, μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) *
      ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) ∂(μ + ν) = 0 :=
    (lintegral_congr_ae (g := 0) (hae.mono fun x hx ↦ by simp [hx])).trans lintegral_zero
  rw [hzero, mul_zero]

/-- Absolute continuity of the Hellinger midpoint measure with respect to its right marginal for
$\sigma$-finite measures $\mu, \nu$. -/
theorem hellingerMidpoint_absolutelyContinuous_right {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν] :
    hellingerMidpoint μ ν ≪ ν := by
  rw [hellingerMidpoint_comm]
  exact hellingerMidpoint_absolutelyContinuous_left

/-- For $\sigma$-finite measures $\mu, \nu$ with strictly positive finite Hellinger affinity
$0 < H_{1/2}(\mu \Vert \nu) < \infty$, the Hellinger midpoint `hellingerMidpoint μ ν` is a
probability measure. -/
theorem isProbabilityMeasure_hellingerMidpoint {μ ν : Measure X}
    [SigmaFinite μ] [SigmaFinite ν]
    (hpos : 0 < ehellingerAffinity μ ν) (htop : ehellingerAffinity μ ν ≠ ∞) :
    IsProbabilityMeasure (hellingerMidpoint μ ν) := by
  refine ⟨?_⟩
  rw [hellingerMidpoint_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have haff : ehellingerAffinity μ ν =
      ∫⁻ x, μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) ∂(μ + ν) := by
    rw [ehellingerAffinity_def, hellingerIntegral_eq_lintegral_rnDeriv_mul
      (Measure.AbsolutelyContinuous.rfl.add_right' μ) (by norm_num) (by norm_num)]
    norm_num
  rw [← haff, ENNReal.inv_mul_cancel hpos.ne' htop]

/-- For non-singular probability measures $\mu, \nu$, the Hellinger midpoint
`hellingerMidpoint μ ν` is a probability measure. -/
theorem isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    IsProbabilityMeasure (hellingerMidpoint μ ν) :=
  isProbabilityMeasure_hellingerMidpoint (ehellingerAffinity_pos_of_not_mutuallySingular h)
    ehellingerAffinity_ne_top

/-- Density representation of `hellingerMidpoint` for measures given by nonnegative real densities
$p, q$ with respect to a common $\sigma$-finite reference measure $\rho$. -/
theorem hellingerMidpoint_withDensity_eq {ρ : Measure X} [SigmaFinite ρ]
    {p q : X → ℝ} (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hint : Integrable (fun x ↦ Real.sqrt (p x * q x)) ρ)
    (hpos : 0 < ∫ x, Real.sqrt (p x * q x) ∂ρ) :
    hellingerMidpoint (ρ.withDensity fun x ↦ ENNReal.ofReal (p x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (q x)) =
      ρ.withDensity fun x ↦
        ENNReal.ofReal (Real.sqrt (p x * q x) / ∫ z, Real.sqrt (p z * q z) ∂ρ) := by
  let f : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (p x)
  let g : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (q x)
  let μ : Measure X := ρ.withDensity f
  let ν : Measure X := ρ.withDensity g
  have hμ_sf : SigmaFinite μ :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hν_sf : SigmaFinite ν :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hu_mul := rnDeriv_withDensity_add_mul_add (ρ := ρ) (f := f) (g := g)
    hp_meas.ennreal_ofReal hq_meas.ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)
  have hv_mul : (fun x ↦ ν.rnDeriv (μ + ν) x * (f x + g x)) =ᵐ[ρ] g := by
    have hv := rnDeriv_withDensity_add_mul_add (ρ := ρ) (f := g) (g := f)
      hq_meas.ennreal_ofReal hp_meas.ennreal_ofReal
      (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top)
    filter_upwards [hv] with x hx
    simpa [μ, ν, add_comm] using hx
  have hprod_ae : (fun x ↦ (f x + g x) *
      (μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ))) =ᵐ[ρ]
      fun x ↦ ENNReal.ofReal (Real.sqrt (p x * q x)) := by
    filter_upwards [hu_mul, hv_mul] with x hxu hxv
    have hsqrt_eq : f x ^ (1 / 2 : ℝ) * g x ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (p x * q x)) := by
      dsimp [f, g]
      rw [ENNReal.ofReal_rpow_of_nonneg (hp_nn x) (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (hq_nn x) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_mul (hp_nn x)]
    rcases eq_or_ne (f x + g x) 0 with hfg0 | _
    · simp [← hsqrt_eq, (add_eq_zero.1 hfg0).1, (add_eq_zero.1 hfg0).2]
    · have hu' := congrArg (· ^ (1 / 2 : ℝ)) hxu
      have hv' := congrArg (· ^ (1 / 2 : ℝ)) hxv
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hu' hv'
      rw [← hsqrt_eq, ← hu', ← hv']
      conv_lhs => rw [← rpow_half_mul_rpow_half (f x + g x)]
      ring
  have hwd_eq : (μ + ν).withDensity
      (fun x ↦ μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ)) =
      ρ.withDensity fun x ↦ ENNReal.ofReal (Real.sqrt (p x * q x)) := by
    conv_lhs => arg 1; rw [← withDensity_add_left hp_meas.ennreal_ofReal g]
    rw [← withDensity_mul ρ (hp_meas.ennreal_ofReal.add hq_meas.ennreal_ofReal) (by fun_prop)]
    exact withDensity_congr_ae hprod_ae
  have haff_eq : ehellingerAffinity μ ν = ENNReal.ofReal (∫ z, Real.sqrt (p z * q z) ∂ρ) := by
    rw [ehellingerAffinity_def, hellingerIntegral_eq_lintegral_rnDeriv_mul
      (Measure.AbsolutelyContinuous.rfl.add_right' μ) (by norm_num) (by norm_num)]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, hwd_eq, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
  rw [hellingerMidpoint_def, hwd_eq, haff_eq, ← ENNReal.ofReal_inv_of_pos hpos,
    ← withDensity_smul _ (by fun_prop)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), mul_comm, div_eq_mul_inv]

private lemma hellingerMidpoint_rnDeriv_rho_ae {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    (hellingerMidpoint μ ν).rnDeriv (μ + ν) =ᵐ[μ + ν]
      fun x ↦ (ehellingerAffinity μ ν)⁻¹ *
        (μ.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ) * ν.rnDeriv (μ + ν) x ^ (1 / 2 : ℝ)) := by
  have hinv_top : (ehellingerAffinity μ ν)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ehellingerAffinity_pos_of_not_mutuallySingular h).ne'
  rw [hellingerMidpoint_def, ← withDensity_smul' _ _ hinv_top]
  exact Measure.rnDeriv_withDensity (μ + ν) (by fun_prop)

/-- Finiteness of the Kullback–Leibler divergence from the Hellinger midpoint to the left
marginal for non-singular probability measures $\mu, \nu$. -/
theorem klDiv_hellingerMidpoint_left_ne_top {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    klDiv (hellingerMidpoint μ ν) μ ≠ ∞ := by
  let γ := hellingerMidpoint μ ν
  let ρ := μ + ν
  let A := ehellingerAffinity μ ν
  have hprob : IsProbabilityMeasure γ :=
    isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular h
  have hγμ : γ ≪ μ := hellingerMidpoint_absolutelyContinuous_left
  have hinv_top : A⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ehellingerAffinity_pos_of_not_mutuallySingular h).ne'
  have hsq_half (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by rw [sq, rpow_half_mul_rpow_half]
  have hae_le : ∀ᵐ x ∂ρ, μ.rnDeriv ρ x * γ.rnDeriv μ x ^ (2 : ℝ) ≤
      (A⁻¹) ^ 2 * ν.rnDeriv ρ x := by
    filter_upwards [Measure.rnDeriv_mul_rnDeriv hγμ, hellingerMidpoint_rnDeriv_rho_ae h,
      Measure.rnDeriv_ne_top μ ρ] with x hx_ch hx_rn hμ_top
    rcases eq_or_ne (μ.rnDeriv ρ x) 0 with hμ0 | hμ0
    · simp [hμ0]
    · have hprod : γ.rnDeriv μ x * μ.rnDeriv ρ x =
          A⁻¹ * (μ.rnDeriv ρ x ^ (1 / 2 : ℝ) * ν.rnDeriv ρ x ^ (1 / 2 : ℝ)) :=
        hx_ch.trans hx_rn
      have hsq := congrArg (· ^ 2) hprod
      rw [mul_pow, mul_pow, mul_pow, hsq_half, hsq_half, ← ENNReal.rpow_two (γ.rnDeriv μ x)]
        at hsq
      have hsq' : (μ.rnDeriv ρ x * γ.rnDeriv μ x ^ (2 : ℝ)) * μ.rnDeriv ρ x =
          ((A⁻¹) ^ 2 * ν.rnDeriv ρ x) * μ.rnDeriv ρ x := by
        calc
          (μ.rnDeriv ρ x * γ.rnDeriv μ x ^ (2 : ℝ)) * μ.rnDeriv ρ x
            = γ.rnDeriv μ x ^ (2 : ℝ) * μ.rnDeriv ρ x ^ 2 := by ring
          _ = A⁻¹ ^ 2 * (μ.rnDeriv ρ x * ν.rnDeriv ρ x) := hsq
          _ = ((A⁻¹) ^ 2 * ν.rnDeriv ρ x) * μ.rnDeriv ρ x := by ring
      exact (ennreal_mul_right_cancel hμ0 hμ_top hsq').le
  have h2_lt_top : hellingerIntegral 2 γ μ < ∞ := by
    rw [hellingerIntegral_of_one_lt_of_ac one_lt_two hγμ]
    calc
      ∫⁻ x, γ.rnDeriv μ x ^ (2 : ℝ) ∂μ
        = ∫⁻ x, γ.rnDeriv μ x ^ (2 : ℝ) ∂(ρ.withDensity (μ.rnDeriv ρ)) := by
            rw [Measure.withDensity_rnDeriv_eq μ ρ (Measure.AbsolutelyContinuous.rfl.add_right ν)]
      _ = ∫⁻ x, μ.rnDeriv ρ x * γ.rnDeriv μ x ^ (2 : ℝ) ∂ρ :=
            lintegral_withDensity_eq_lintegral_mul ρ (Measure.measurable_rnDeriv μ ρ)
              ((Measure.measurable_rnDeriv γ μ).pow_const 2)
      _ ≤ ∫⁻ x, (A⁻¹) ^ 2 * ν.rnDeriv ρ x ∂ρ := lintegral_mono_ae hae_le
      _ = (A⁻¹) ^ 2 := by
            rw [lintegral_const_mul _ (Measure.measurable_rnDeriv ν ρ),
              Measure.lintegral_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ),
              measure_univ, mul_one]
      _ < ∞ := ENNReal.pow_lt_top hinv_top.lt_top
  rw [hellingerIntegral_two_eq_chiSqDiv_add_one] at h2_lt_top
  have hchi_ne_top : chiSqDiv γ μ ≠ ∞ := fun htop ↦ by simp [htop] at h2_lt_top
  exact ne_top_of_le_ne_top hchi_ne_top (klDiv_le_chiSqDiv γ μ)

/-- Finiteness of the Kullback–Leibler divergence from the Hellinger midpoint to the right
marginal for non-singular probability measures $\mu, \nu$. -/
theorem klDiv_hellingerMidpoint_right_ne_top {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    klDiv (hellingerMidpoint μ ν) ν ≠ ∞ := by
  rw [hellingerMidpoint_comm]
  exact klDiv_hellingerMidpoint_left_ne_top fun hsym ↦ h hsym.symm

/-- **Order-one-half Rényi–Kullback–Leibler midpoint identity**: for non-singular probability
measures $\mu, \nu$, $D_{1/2}(\mu \Vert \nu) = D_{\mathrm{KL}}(\gamma \Vert \mu) +
D_{\mathrm{KL}}(\gamma \Vert \nu)$, where $\gamma = \mathrm{hellingerMidpoint}\,\mu\,\nu$. -/
theorem renyiDiv_half_eq_add_klDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    renyiDiv (1 / 2) μ ν = klDiv (hellingerMidpoint μ ν) μ + klDiv (hellingerMidpoint μ ν) ν := by
  let γ := hellingerMidpoint μ ν
  let ρ := μ + ν
  let A := ehellingerAffinity μ ν
  have hprob : IsProbabilityMeasure γ :=
    isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular h
  have hγμ : γ ≪ μ := hellingerMidpoint_absolutelyContinuous_left
  have hγν : γ ≪ ν := hellingerMidpoint_absolutelyContinuous_right
  have hμρ : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hγρ : γ ≪ ρ := hγμ.trans hμρ
  have hpos : 0 < A := ehellingerAffinity_pos_of_not_mutuallySingular h
  have htop : A ≠ ∞ := ehellingerAffinity_ne_top
  have hklμ : klDiv γ μ ≠ ∞ := klDiv_hellingerMidpoint_left_ne_top h
  have hklν : klDiv γ ν ≠ ∞ := klDiv_hellingerMidpoint_right_ne_top h
  have hintμ : Integrable (llr γ μ) γ := (klDiv_ne_top_iff.1 hklμ).2
  have hintν : Integrable (llr γ ν) γ := (klDiv_ne_top_iff.1 hklν).2
  have hllr_sum : (fun x ↦ llr γ μ x + llr γ ν x) =ᵐ[γ]
      fun _ ↦ -2 * Real.log A.toReal := by
    filter_upwards [hγρ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ρ) hγμ),
      hγρ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ρ) hγν),
      hγρ.ae_le (hellingerMidpoint_rnDeriv_rho_ae h),
      hγμ.ae_le (Measure.rnDeriv_pos hμρ), hγν.ae_le (Measure.rnDeriv_pos hνρ),
      hγρ.ae_le (Measure.rnDeriv_ne_top μ ρ), hγρ.ae_le (Measure.rnDeriv_ne_top ν ρ),
      Measure.rnDeriv_pos hγμ, Measure.rnDeriv_pos hγν,
      hγμ.ae_le (Measure.rnDeriv_ne_top γ μ), hγν.ae_le (Measure.rnDeriv_ne_top γ ν)]
      with x hchμ hchν hγrn hμp hνp hμt hνt hγμp hγνp hγμt hγνt
    change γ.rnDeriv μ x * μ.rnDeriv ρ x = γ.rnDeriv ρ x at hchμ
    change γ.rnDeriv ν x * ν.rnDeriv ρ x = γ.rnDeriv ρ x at hchν
    have hmul_eq : (γ.rnDeriv μ x * γ.rnDeriv ν x) * (μ.rnDeriv ρ x * ν.rnDeriv ρ x) =
        (A⁻¹) ^ 2 * (μ.rnDeriv ρ x * ν.rnDeriv ρ x) := by
      calc
        (γ.rnDeriv μ x * γ.rnDeriv ν x) * (μ.rnDeriv ρ x * ν.rnDeriv ρ x)
          = (γ.rnDeriv μ x * μ.rnDeriv ρ x) * (γ.rnDeriv ν x * ν.rnDeriv ρ x) := by ring
        _ = γ.rnDeriv ρ x * γ.rnDeriv ρ x := by rw [hchμ, hchν]
        _ = (A⁻¹) ^ 2 * ((μ.rnDeriv ρ x ^ (1 / 2 : ℝ) * μ.rnDeriv ρ x ^ (1 / 2 : ℝ)) *
              (ν.rnDeriv ρ x ^ (1 / 2 : ℝ) * ν.rnDeriv ρ x ^ (1 / 2 : ℝ))) := by
              rw [hγrn]; ring
        _ = (A⁻¹) ^ 2 * (μ.rnDeriv ρ x * ν.rnDeriv ρ x) := by
              rw [rpow_half_mul_rpow_half, rpow_half_mul_rpow_half]
    have hrn_prod : γ.rnDeriv μ x * γ.rnDeriv ν x = (A⁻¹) ^ 2 :=
      ennreal_mul_right_cancel (mul_ne_zero hμp.ne' hνp.ne') (ENNReal.mul_ne_top hμt hνt) hmul_eq
    have hrn_real : (γ.rnDeriv μ x).toReal * (γ.rnDeriv ν x).toReal = (A.toReal⁻¹) ^ 2 := by
      rw [← ENNReal.toReal_mul, hrn_prod, ENNReal.toReal_pow, ENNReal.toReal_inv]
    have h1 : 0 < (γ.rnDeriv μ x).toReal := ENNReal.toReal_pos hγμp.ne' hγμt
    have h2 : 0 < (γ.rnDeriv ν x).toReal := ENNReal.toReal_pos hγνp.ne' hγνt
    rw [llr, llr, ← Real.log_mul h1.ne' h2.ne', hrn_real, Real.log_pow, Nat.cast_ofNat,
      Real.log_inv]
    ring
  have hreal_sum : (klDiv γ μ).toReal + (klDiv γ ν).toReal = -2 * Real.log A.toReal := by
    rw [toReal_klDiv_of_measure_eq hγμ (by simp), toReal_klDiv_of_measure_eq hγν (by simp),
      ← integral_add hintμ hintν, integral_congr_ae hllr_sum, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [← ENNReal.ofReal_toReal hklμ, ← ENNReal.ofReal_toReal hklν,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hreal_sum,
    renyiDiv_half, ENNReal.log_pos_real hpos.ne' htop, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- Real-valued order-one-half Rényi–Kullback–Leibler midpoint identity: for non-singular
probability measures $\mu, \nu$,
`toReal (renyiDiv (1 / 2) μ ν) = toReal (klDiv γ μ) + toReal (klDiv γ ν)`. -/
theorem toReal_renyiDiv_half_eq_add_klDiv {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    (renyiDiv (1 / 2) μ ν).toReal =
      (klDiv (hellingerMidpoint μ ν) μ).toReal + (klDiv (hellingerMidpoint μ ν) ν).toReal := by
  rw [renyiDiv_half_eq_add_klDiv h,
    ENNReal.toReal_add (klDiv_hellingerMidpoint_left_ne_top h)
      (klDiv_hellingerMidpoint_right_ne_top h)]

/-- Witness on `Bool`: distinct strictly positive probability measures $\mu, \nu$ with
non-degenerate probability midpoint $\gamma = \mathrm{hellingerMidpoint}\,\mu\,\nu$, strictly
positive finite Kullback–Leibler divergences from $\gamma$ to $\mu$ and $\nu$, and strictly
positive finite order-$\frac{1}{2}$ Rényi divergence $D_{1/2}(\mu \Vert \nu) =
D_{\mathrm{KL}}(\gamma \Vert \mu) + D_{\mathrm{KL}}(\gamma \Vert \nu)$. -/
theorem exists_bool_hellingerMidpoint_klDiv_pos_lt_top :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : Bool, 0 < μ {x} ∧ 0 < ν {x}) ∧ μ ≠ ν ∧ ¬ μ ⟂ₘ ν ∧
      IsProbabilityMeasure (hellingerMidpoint μ ν) ∧
      0 < klDiv (hellingerMidpoint μ ν) μ ∧ klDiv (hellingerMidpoint μ ν) μ < ∞ ∧
      0 < klDiv (hellingerMidpoint μ ν) ν ∧ klDiv (hellingerMidpoint μ ν) ν < ∞ ∧
      0 < renyiDiv (1 / 2) μ ν ∧ renyiDiv (1 / 2) μ ν < ∞ ∧
      renyiDiv (1 / 2) μ ν = klDiv (hellingerMidpoint μ ν) μ + klDiv (hellingerMidpoint μ ν) ν := by
  let p1 : ℝ≥0∞ := ENNReal.ofReal (1 / 5)
  let p2 : ℝ≥0∞ := ENNReal.ofReal (4 / 5)
  let μ : Measure Bool := p1 • Measure.dirac true + p2 • Measure.dirac false
  let ν : Measure Bool := p2 • Measure.dirac true + p1 • Measure.dirac false
  have hp_sum : p1 + p2 = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact hp_sum⟩
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [add_comm]
    exact hp_sum⟩
  have hμt : μ {true} = p1 := by simp [μ]
  have hμf : μ {false} = p2 := by simp [μ]
  have hνt : ν {true} = p2 := by simp [ν]
  have hνf : ν {false} = p1 := by simp [ν]
  have hp1_pos : 0 < p1 := ENNReal.ofReal_pos.2 (by norm_num)
  have hp2_pos : 0 < p2 := ENNReal.ofReal_pos.2 (by norm_num)
  have hpos_all : ∀ x : Bool, 0 < μ {x} ∧ 0 < ν {x} := by
    rintro (_ | _)
    · exact ⟨hμf ▸ hp2_pos, hνf ▸ hp1_pos⟩
    · exact ⟨hμt ▸ hp1_pos, hνt ▸ hp2_pos⟩
  have hp_ne : p1 ≠ p2 := fun h ↦ by
    have hr := congrArg ENNReal.toReal h
    norm_num [p1, p2] at hr
  have hne : μ ≠ ν := fun h ↦ hp_ne (by simpa [hμt, hνt] using congrArg (fun m ↦ m {true}) h)
  have hnsing : ¬ μ ⟂ₘ ν := by
    rintro ⟨s, _, hμs, hνsc⟩
    by_cases ht : true ∈ s
    · exact hp1_pos.ne' (hμt ▸ measure_mono_null (Set.singleton_subset_iff.2 ht) hμs)
    · exact hp2_pos.ne'
        (hνt ▸ measure_mono_null (Set.singleton_subset_iff.2 (show true ∈ sᶜ from ht)) hνsc)
  have hγ_prob : IsProbabilityMeasure (hellingerMidpoint μ ν) :=
    isProbabilityMeasure_hellingerMidpoint_of_not_mutuallySingular hnsing
  have hγ_sym : hellingerMidpoint μ ν {true} = hellingerMidpoint μ ν {false} := by
    have hsum_eq : ∀ b : Bool, (μ + ν) {b} = 1 := by
      rintro (_ | _) <;> simp [hμt, hμf, hνt, hνf, add_comm, hp_sum]
    have hγ_eval : ∀ b : Bool, hellingerMidpoint μ ν {b} =
        (ehellingerAffinity μ ν)⁻¹ * (μ {b} ^ (1 / 2 : ℝ) * ν {b} ^ (1 / 2 : ℝ)) := fun b ↦ by
      rw [hellingerMidpoint_def, smul_apply, smul_eq_mul,
        withDensity_apply _ (MeasurableSet.singleton b), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, hsum_eq b, one_smul,
        Measure.rnDeriv_eq_measure_singleton_div (by simp [hsum_eq b]) (by simp [hsum_eq b]),
        Measure.rnDeriv_eq_measure_singleton_div (by simp [hsum_eq b]) (by simp [hsum_eq b]),
        hsum_eq b, div_one, div_one]
    rw [hγ_eval true, hγ_eval false, hμt, hνt, hμf, hνf, mul_comm (p1 ^ (1 / 2 : ℝ))]
  have hγ_ne_μ : hellingerMidpoint μ ν ≠ μ := fun h ↦ hp_ne <| by
    simpa [hμt, hμf] using ((congrArg (fun m ↦ m {true}) h).symm.trans hγ_sym).trans
      (congrArg (fun m ↦ m {false}) h)
  have hγ_ne_ν : hellingerMidpoint μ ν ≠ ν := fun h ↦ hp_ne.symm <| by
    simpa [hνt, hνf] using ((congrArg (fun m ↦ m {true}) h).symm.trans hγ_sym).trans
      (congrArg (fun m ↦ m {false}) h)
  have hid := renyiDiv_half_eq_add_klDiv hnsing
  have hkl1 := klDiv_hellingerMidpoint_left_ne_top hnsing
  have hkl2 := klDiv_hellingerMidpoint_right_ne_top hnsing
  exact ⟨μ, ν, hμ, hν, hpos_all, hne, hnsing, hγ_prob,
    pos_iff_ne_zero.2 (mt klDiv_eq_zero_iff.1 hγ_ne_μ), hkl1.lt_top,
    pos_iff_ne_zero.2 (mt klDiv_eq_zero_iff.1 hγ_ne_ν), hkl2.lt_top,
    pos_iff_ne_zero.2 (mt (renyiDiv_eq_zero_iff (by norm_num)).1 hne),
    hid ▸ ENNReal.add_lt_top.2 ⟨hkl1.lt_top, hkl2.lt_top⟩, hid⟩

end HellingerMidpoint

end InformationTheory
