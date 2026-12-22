/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicGradient

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Metric `p`-Laplace Frozen-Coefficient Comparison Estimate

Density extension, energy minimality, and unified super- and subquadratic `L^p` gradient comparison
estimate between a weak solution `u` of `-div(ρ(x) A_{G(x)}(∇u)) = f(x)` on `B_r(z)` and its
frozen `G(z)`-`p`-harmonic replacement `h`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Density Extension, Energy Minimality, and Unified `L^p` Comparison Estimate -/

section ComparisonEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Elementary power-sum bound `(a + b)^r ≤ 2^r * (a^r + b^r)` for `a, b ≥ 0` and `r > 0`. -/
private lemma add_rpow_le_two_rpow_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hmax : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  have h1 := Real.rpow_le_rpow (add_nonneg ha hb) hmax hr.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
  have h2 : max a b ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two r))

/-- Helper invoking `MemLp.integrable_mul` with an explicit `HolderTriple` instance. -/
private lemma integrable_mul_of_holderTriple {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q p : ℝ≥0∞} [ENNReal.HolderTriple q p 1] {f g : α → ℝ}
    (hf : MemLp f q ν) (hg : MemLp g p ν) : Integrable (fun x ↦ f x * g x) ν :=
  hf.integrable_mul hg

/-- Hölder integrability of a product of functions in conjugate `L^q` and `L^p`. -/
private lemma integrable_mul_holder {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q p : ℝ} (hconj : Real.HolderConjugate q p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) ν) (hg : MemLp g (ENNReal.ofReal p) ν) :
    Integrable (fun x ↦ f x * g x) ν := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    ⟨by
      rw [← ENNReal.ofReal_inv_of_pos hconj.pos, ← ENNReal.ofReal_inv_of_pos hconj.symm.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hconj.pos.le) (inv_nonneg.mpr hconj.symm.pos.le),
        hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  exact @integrable_mul_of_holderTriple α _ ν (ENNReal.ofReal q) (ENNReal.ofReal p) htriple
    f g hf hg

/-- `toReal` of `eLpNorm` equals `(∫ ‖f‖^q)^(1/q)` for `0 < q < ∞`. -/
private lemma toReal_eLpNorm_eq_integral_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {q : ℝ} (hq : 0 < q) {f : α → F}
    (hf : AEStronglyMeasurable f ν) :
    (eLpNorm f (ENNReal.ofReal q) ν).toReal = (∫ x, ‖f x‖ ^ q ∂ν) ^ (1 / q) := by
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hf.norm)]
  congr 1
  refine congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

/-- Norm of an `Lp` element equals `(∫ ‖f‖^p)^(1/p)` for `0 < p < ∞`. -/
private lemma lp_norm_eq_integral_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {p : ℝ} (hp : 0 < p)
    (f : Lp F (ENNReal.ofReal p) ν) :
    (∫ x, ‖f x‖ ^ p ∂ν) ^ (1 / p) = ‖f‖ := by
  rw [← toReal_eLpNorm_eq_integral_rpow hp (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- `MemLp` in conjugate exponent `q = p / (p - 1)` from `‖g x‖ ≤ C * ‖v x‖^(p-1)`. -/
private lemma memLp_conj_of_norm_le_rpow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) {g : α → G} {v : α → F}
    (hg : AEStronglyMeasurable g ν) (hv : MemLp v (ENNReal.ofReal p) ν)
    (hbd : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * ‖v x‖ ^ (p - 1)) :
    MemLp g (ENNReal.ofReal (p / (p - 1))) ν := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hvp_int : Integrable (fun x ↦ ‖v x‖ ^ p) ν := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hgq_int : Integrable (fun x ↦ ‖g x‖ ^ (p / (p - 1))) ν := by
    refine (hvp_int.const_mul (C ^ (p / (p - 1)))).mono'
      ((Real.continuous_rpow_const hq0.le).comp_aestronglyMeasurable hg.norm) ?_
    filter_upwards [hbd] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖g x‖ ^ (p / (p - 1))
        ≤ (C * ‖v x‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) hx hq0.le
      _ = C ^ (p / (p - 1)) * (‖v x‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C ^ (p / (p - 1)) * ‖v x‖ ^ p := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p hp1.ne']
  exact (integrable_norm_rpow_iff hg (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top).mp
    (by simpa only [ENNReal.toReal_ofReal hq0.le] using hgq_int)

/-- Continuity of `w ↦ ∫ ⟪g x, w x⟫` on `Lp F p ν` for `g ∈ L^q(ν)`. -/
private lemma continuous_integral_inner_lp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] {g : α → F}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) ν) :
    Continuous (fun w : Lp F (ENNReal.ofReal p) ν ↦ ∫ x, ⟪g x, w x⟫_ℝ ∂ν) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hconj : Real.HolderConjugate (p / (p - 1)) p :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp1]; linarith,
      by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hint : ∀ w : Lp F (ENNReal.ofReal p) ν,
      Integrable (fun x ↦ ⟪g x, w x⟫_ℝ) ν := fun w ↦
    (integrable_mul_holder hconj hg.norm (Lp.memLp w).norm).mono'
      (hg.aestronglyMeasurable.inner (Lp.aestronglyMeasurable w))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  set C : ℝ := (eLpNorm g (ENNReal.ofReal (p / (p - 1))) ν).toReal
  have hlip : ∀ w₁ w₂ : Lp F (ENNReal.ofReal p) ν,
      ‖(∫ x, ⟪g x, w₁ x⟫_ℝ ∂ν) - ∫ x, ⟪g x, w₂ x⟫_ℝ ∂ν‖ ≤
        C * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rw [← integral_sub (hint w₁) (hint w₂)]
    have hsub : (fun x ↦ ⟪g x, w₁ x⟫_ℝ - ⟪g x, w₂ x⟫_ℝ) =ᵐ[ν]
        fun x ↦ ⟪g x, (w₁ - w₂) x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub w₁ w₂] with x hx
      rw [hx, Pi.sub_apply, inner_sub_right]
    rw [integral_congr_ae hsub]
    have h1 : ‖∫ x, ⟪g x, (w₁ - w₂) x⟫_ℝ ∂ν‖ ≤
        ∫ x, ‖g x‖ * ‖(w₁ - w₂) x‖ ∂ν :=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint (w₁ - w₂)).norm
        (integrable_mul_holder hconj hg.norm (Lp.memLp (w₁ - w₂)).norm)
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))
    have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hg.norm (Lp.memLp (w₁ - w₂)).norm
    rw [(toReal_eLpNorm_eq_integral_rpow hq0 hg.aestronglyMeasurable).symm,
      lp_norm_eq_integral_rpow hp0 (w₁ - w₂)] at h2
    exact h1.trans h2
  refine Metric.continuous_iff.mpr fun w ε hε ↦
    ⟨ε / (C + 1), by positivity, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv ⊢
  calc ‖(∫ x, ⟪g x, v x⟫_ℝ ∂ν) - ∫ x, ⟪g x, w x⟫_ℝ ∂ν‖
      ≤ C * ‖v - w‖ := hlip v w
    _ ≤ (C + 1) * ‖v - w‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Extend a weak divergence-form PDE from `𝓓(Ω, ℝ)` to all `v ∈ W^{1,p}_0(Ω)` when
the flux lies in `L^{p/(p-1)}(Ω)` and the forcing `f` is bounded on finite-measure `Ω`. -/
theorem integral_eq_of_mem_w1p0Submodule_bounded {p M_f : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {Ω : Opens E} (hΩ_fin : mu (Ω : Set E) ≠ ∞)
    {g : E → E} {f : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω))
    (hf_meas : AEStronglyMeasurable f (mu.restrict Ω))
    (hf_bd : ∀ᵐ x ∂mu.restrict Ω, |f x| ≤ M_f)
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in Ω, f x * φ x ∂mu)
    {v : W1p mu Ω (ENNReal.ofReal p)} (hv : v ∈ w1p0Submodule mu Ω (ENNReal.ofReal p)) :
    ∫ x in Ω, ⟪g x, W1p.gradient v x⟫_ℝ ∂mu =
      ∫ x in Ω, f x * W1p.value v x ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Ω : Set E)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ_fin.lt_top⟩
  have hf_lp : MemLp f (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω) :=
    MemLp.of_bound hf_meas M_f (hf_bd.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  have hcont_l : Continuous (fun w : W1p mu Ω (ENNReal.ofReal p) ↦
      ∫ x in Ω, ⟪g x, W1p.gradient w x⟫_ℝ ∂mu) :=
    (continuous_integral_inner_lp hp hg).comp
      (W1p.gradient (mu := mu) (Omega := Ω)).continuous
  have hcont_r : Continuous (fun w : W1p mu Ω (ENNReal.ofReal p) ↦
      ∫ x in Ω, f x * W1p.value w x ∂mu) := by
    have h := (continuous_integral_inner_lp hp hf_lp).comp
      (W1p.value (mu := mu) (Omega := Ω)).continuous
    refine h.congr fun w ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  refine w1p0Submodule_subset_of_isClosed (isClosed_eq hcont_l hcont_r) (fun φ ↦ ?_) hv
  change ∫ x in Ω, ⟪g x, W1p.gradient
      (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x⟫_ℝ ∂mu =
    ∫ x in Ω, f x * W1p.value (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x ∂mu
  have h1 : (fun x ↦ ⟪g x, W1p.gradient
        (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x⟫_ℝ)
      =ᵐ[mu.restrict Ω] fun x ↦ ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (ENNReal.ofReal p) φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
  have h2 : (fun x ↦ f x * W1p.value (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x)
      =ᵐ[mu.restrict Ω] fun x ↦ f x * φ x := by
    filter_upwards [testFunctionLp_apply_ae (mu := mu) (ENNReal.ofReal p) φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact hsol φ

/-- Energy minimality for a `T₀`-`p`-harmonic replacement `h` with `h - u ∈ W^{1,p}_0(Ω)`:
`∫_Ω ‖R (∇h)‖^p ≤ ∫_Ω ‖R (∇u)‖^p`, where `R² = T₀` is symmetric. -/
theorem integral_norm_sqrt_grad_le_of_metricPHarmonic {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {Ω : Opens E} {T₀ : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T₀ ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    {u h : W1p mu Ω (ENNReal.ofReal p)}
    (hbdry : h - u ∈ w1p0Submodule mu Ω (ENNReal.ofReal p))
    (hh : ∀ φ : W1p0 mu Ω (ENNReal.ofReal p),
      ∫ x in Ω, ⟪metricPLaplaceVec p T₀ (W1p.gradient h x),
        W1p.gradient (φ : W1p mu Ω (ENNReal.ofReal p)) x⟫_ℝ ∂mu = 0) :
    ∫ x in Ω, ‖R (W1p.gradient h x)‖ ^ p ∂mu ≤
      ∫ x in Ω, ‖R (W1p.gradient u x)‖ ^ p ∂mu := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hconj : Real.HolderConjugate (p / (p - 1)) p :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp1]; linarith,
      by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hRh_lp : MemLp (fun x ↦ R (W1p.gradient h x)) (ENNReal.ofReal p) (mu.restrict Ω) :=
    (R : E →L[ℝ] E).comp_memLp' (Lp.memLp (W1p.gradient h))
  have hRu_lp : MemLp (fun x ↦ R (W1p.gradient u x)) (ENNReal.ofReal p) (mu.restrict Ω) :=
    (R : E →L[ℝ] E).comp_memLp' (Lp.memLp (W1p.gradient u))
  have hRhp_int : IntegrableOn (fun x ↦ ‖R (W1p.gradient h x)‖ ^ p) Ω mu := by
    change Integrable (fun x ↦ ‖R (W1p.gradient h x)‖ ^ p) (mu.restrict Ω)
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hRh_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hRup_int : IntegrableOn (fun x ↦ ‖R (W1p.gradient u x)‖ ^ p) Ω mu := by
    change Integrable (fun x ↦ ‖R (W1p.gradient u x)‖ ^ p) (mu.restrict Ω)
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hRu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hRh_q : MemLp (fun x ↦ ‖R (W1p.gradient h x)‖ ^ (p - 1))
      (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω) :=
    memLp_conj_of_norm_le_rpow hp zero_le_one
      ((Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable
        hRh_lp.aestronglyMeasurable.norm) hRh_lp
      (Eventually.of_forall fun x ↦ by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have hint_hu : IntegrableOn (fun x ↦ ⟪pLaplaceVec p (R (W1p.gradient h x)),
      R (W1p.gradient u x)⟫_ℝ) Ω mu := by
    refine (integrable_mul_holder hconj hRh_q hRu_lp.norm).mono'
      (((continuous_pLaplaceVec hp).comp_aestronglyMeasurable
        hRh_lp.aestronglyMeasurable).inner hRu_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_inner_pLaplaceVec_le hp _ _
  have htest0 := hh ⟨h - u, hbdry⟩
  have hae_sub : (fun x ↦ ⟪metricPLaplaceVec p T₀ (W1p.gradient h x),
        W1p.gradient (h - u) x⟫_ℝ) =ᵐ[mu.restrict Ω]
      fun x ↦ ‖R (W1p.gradient h x)‖ ^ p -
        ⟪pLaplaceVec p (R (W1p.gradient h x)), R (W1p.gradient u x)⟫_ℝ := by
    filter_upwards [W1p.gradient_sub_ae h u] with x hx
    rw [hx, Pi.sub_apply, hR_flux, map_sub, inner_sub_right, inner_pLaplaceVec_self hp]
  rw [integral_congr_ae hae_sub, integral_sub hRhp_int hint_hu, sub_eq_zero] at htest0
  set Ih := ∫ x in Ω, ‖R (W1p.gradient h x)‖ ^ p ∂mu
  set Iu := ∫ x in Ω, ‖R (W1p.gradient u x)‖ ^ p ∂mu
  have hIh_nn : 0 ≤ Ih := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rcases eq_or_lt_of_le hIh_nn with hIh0 | hIh_pos
  · linarith
  · have hstep1 : Ih ≤
        ∫ x in Ω, ‖R (W1p.gradient h x)‖ ^ (p - 1) * ‖R (W1p.gradient u x)‖ ∂mu := by
      rw [htest0]
      exact integral_mono_ae hint_hu (integrable_mul_holder hconj hRh_q hRu_lp.norm)
        (Eventually.of_forall fun x ↦ inner_pLaplaceVec_le hp _ _)
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (R (W1p.gradient h x))) (p - 1))
      (Eventually.of_forall fun x ↦ norm_nonneg (R (W1p.gradient u x)))
      hRh_q hRu_lp.norm
    have hpow_q : (fun x ↦ (‖R (W1p.gradient h x)‖ ^ (p - 1)) ^ (p / (p - 1))) =
        fun x ↦ ‖R (W1p.gradient h x)‖ ^ p := by
      ext x; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p hp1.ne']
    rw [hpow_q] at hhold
    have hstep2 : Ih ≤ Ih ^ (1 / (p / (p - 1))) * Iu ^ (1 / p) := hstep1.trans hhold
    have hdiv : Ih ^ (1 / p) ≤ Iu ^ (1 / p) := by
      have hsplit : Ih = Ih ^ (1 / (p / (p - 1))) * Ih ^ (1 / p) := by
        rw [← Real.rpow_add hIh_pos]
        have heq : 1 / (p / (p - 1)) + 1 / p = 1 := by field_simp [hp0.ne', hp1.ne']; ring
        rw [heq, Real.rpow_one]
      conv_lhs at hstep2 => rw [hsplit]
      exact le_of_mul_le_mul_left hstep2 (Real.rpow_pos_of_pos hIh_pos _)
    have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hIh_nn _) hdiv hp0.le
    rwa [← Real.rpow_mul hIh_nn, ← Real.rpow_mul hIu_nn, one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at hfin

/-- Algebraic reduction in the superquadratic comparison regime (`2 ≤ p`). -/
private lemma comparison_superquadratic_algebra {p c_sup C_A C_B r D_int U_int V : ℝ}
    (hp2 : 2 ≤ p) (hcsup : 0 < c_sup) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hD_pos : 0 < D_int) (hU_nn : 0 ≤ U_int) (hV_nn : 0 ≤ V)
    (hI : c_sup * D_int ≤
      (C_A * r * (U_int ^ (1 / p)) ^ (p - 1) + C_B * r * V ^ ((p - 1) / p)) * D_int ^ (1 / p)) :
    D_int ≤
      ((2 : ℝ) ^ (p / (p - 1)) *
          max ((C_A / c_sup) ^ (p / (p - 1))) ((C_B / c_sup) ^ (p / (p - 1))) + 1) *
        (r ^ min (p / 2) 1 * U_int + r * V) := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  set U := U_int ^ (1 / p)
  set D := D_int ^ (1 / p)
  have hU0 : 0 ≤ U := Real.rpow_nonneg hU_nn _
  have hD0 : 0 < D := Real.rpow_pos_of_pos hD_pos _
  have hD_pow : D_int = D ^ (p - 1) * D := by
    dsimp only [D]
    rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos,
      show 1 / p * (p - 1) + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
  have hDp1 : D ^ (p - 1) ≤
      (C_A / c_sup) * r * U ^ (p - 1) + (C_B / c_sup) * r * V ^ ((p - 1) / p) := by
    have h2 : c_sup * D ^ (p - 1) ≤ C_A * r * U ^ (p - 1) + C_B * r * V ^ ((p - 1) / p) := by
      rw [hD_pow] at hI
      exact le_of_mul_le_mul_right (by
        have ha : c_sup * (D ^ (p - 1) * D) = (c_sup * D ^ (p - 1)) * D := by ring
        linarith) hD0
    have h3 := (le_div_iff₀' hcsup).mpr h2
    have heq : (C_A * r * U ^ (p - 1) + C_B * r * V ^ ((p - 1) / p)) / c_sup =
        (C_A / c_sup) * r * U ^ (p - 1) + (C_B / c_sup) * r * V ^ ((p - 1) / p) := by
      field_simp [hcsup.ne']
    linarith
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hD0.le _) hDp1 hq0.le
  have hlhs : (D ^ (p - 1)) ^ q = D_int := by
    dsimp only [D, q]
    rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hD_pos.le,
      show 1 / p * (p - 1) * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
  rw [hlhs] at hraise
  have hsplit := add_rpow_le_two_rpow_add
    (by positivity : 0 ≤ (C_A / c_sup) * r * U ^ (p - 1))
    (by positivity : 0 ≤ (C_B / c_sup) * r * V ^ ((p - 1) / p)) hq0
  have htA : ((C_A / c_sup) * r * U ^ (p - 1)) ^ q = (C_A / c_sup) ^ q * r ^ q * U_int := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hU0 _),
      Real.mul_rpow (by positivity) hr0.le]
    dsimp only [U, q]
    rw [← Real.rpow_mul hU_nn, ← Real.rpow_mul hU_nn,
      show 1 / p * (p - 1) * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
  have htB : ((C_B / c_sup) * r * V ^ ((p - 1) / p)) ^ q = (C_B / c_sup) ^ q * r ^ q * V := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hV_nn _),
      Real.mul_rpow (by positivity) hr0.le, ← Real.rpow_mul hV_nn]
    dsimp only [q]
    rw [show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
  have hrq_min : r ^ q ≤ r ^ min (p / 2) 1 :=
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ((min_le_right _ _).trans hq1.le)
  have hrq_one : r ^ q ≤ r := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hq1.le
  set M_sup := max ((C_A / c_sup) ^ q) ((C_B / c_sup) ^ q)
  calc D_int
      ≤ (2 : ℝ) ^ q * ((C_A / c_sup) ^ q * r ^ q * U_int + (C_B / c_sup) ^ q * r ^ q * V) := by
        rw [← htA, ← htB]; exact hraise.trans hsplit
    _ ≤ (2 : ℝ) ^ q * (M_sup * r ^ min (p / 2) 1 * U_int + M_sup * r * V) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = ((2 : ℝ) ^ q * M_sup) * (r ^ min (p / 2) 1 * U_int + r * V) := by ring
    _ ≤ ((2 : ℝ) ^ q * M_sup + 1) * (r ^ min (p / 2) 1 * U_int + r * V) := by gcongr; linarith

/-- Algebraic reduction in the subquadratic comparison regime (`1 < p < 2`). -/
private lemma comparison_subquadratic_algebra {p c_sub K_sub C_A C_B r D_int U_int V I : ℝ}
    (hp : 1 < p) (hp2 : p < 2) (hcsub : 0 < c_sub) (hK_nn : 0 ≤ K_sub)
    (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hD_pos : 0 < D_int) (hU_nn : 0 ≤ U_int) (hV_nn : 0 ≤ V) (hI_nn : 0 ≤ I)
    (hI_up : I ≤
      (C_A * r * (U_int ^ (1 / p)) ^ (p - 1) + C_B * r * V ^ ((p - 1) / p)) * D_int ^ (1 / p))
    (hcD : c_sub * D_int ≤ I ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2)) :
    D_int ≤ ((K_sub ^ (2 - p) / c_sub ^ 2) * (2 : ℝ) ^ p * (C_A ^ p + C_B ^ p) + 1) *
      (r ^ min (p / 2) 1 * U_int + r * V) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2mp : 0 < 2 - p := sub_pos.mpr hp2
  set U := U_int ^ (1 / p)
  set D := D_int ^ (1 / p)
  have hU0 : 0 ≤ U := Real.rpow_nonneg hU_nn _
  have hD0 : 0 < D := Real.rpow_pos_of_pos hD_pos _
  set E_rhs := C_A * r * U ^ (p - 1) + C_B * r * V ^ ((p - 1) / p)
  have hE_nn : 0 ≤ E_rhs := by positivity
  have hstep1 : c_sub * D_int ≤ (E_rhs * D) ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2) :=
    hcD.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hI_nn hI_up (half_pos hp0).le) (by positivity))
  rw [Real.mul_rpow hE_nn hD0.le] at hstep1
  have hD_half : D_int = D ^ (p / 2) * D ^ (p / 2) := by
    dsimp only [D]
    rw [← Real.rpow_mul hD_pos.le, ← Real.rpow_add hD_pos,
      show 1 / p * (p / 2) + 1 / p * (p / 2) = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
  have hcancel : c_sub * D ^ (p / 2) ≤ E_rhs ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2) := by
    rw [hD_half] at hstep1
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hD0 (p / 2))
    have ha : c_sub * (D ^ (p / 2) * D ^ (p / 2)) = (c_sub * D ^ (p / 2)) * D ^ (p / 2) := by ring
    have hb : E_rhs ^ (p / 2) * D ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2) =
        (E_rhs ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2)) * D ^ (p / 2) := by ring
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hcancel 2
  have hD_sq : (D ^ (p / 2)) ^ 2 = D_int := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; dsimp only [D]
    rw [← Real.rpow_mul hD_pos.le,
      show 1 / p * (p / 2 * ((2 : ℕ) : ℝ)) = 1 by push_cast; field_simp [hp0.ne'],
      Real.rpow_one]
  have hE_sq : (E_rhs ^ (p / 2)) ^ 2 = E_rhs ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE_nn,
      show p / 2 * ((2 : ℕ) : ℝ) = p by push_cast; ring]
  have hKU_sq : ((K_sub * U_int) ^ ((2 - p) / 2)) ^ 2 = K_sub ^ (2 - p) * U_int ^ (2 - p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (2 - p) / 2 * ((2 : ℕ) : ℝ) = 2 - p by push_cast; ring, Real.mul_rpow hK_nn hU_nn]
  rw [mul_pow, mul_pow, hD_sq, hE_sq, hKU_sq] at hsq
  have hD_le_sq : D_int ≤ (K_sub ^ (2 - p) / c_sub ^ 2) * (E_rhs ^ p * U_int ^ (2 - p)) := by
    have h1 := (le_div_iff₀' (sq_pos_of_pos hcsub)).mpr hsq
    have heq : E_rhs ^ p * (K_sub ^ (2 - p) * U_int ^ (2 - p)) / c_sub ^ 2 =
        (K_sub ^ (2 - p) / c_sub ^ 2) * (E_rhs ^ p * U_int ^ (2 - p)) := by ring
    linarith
  have hEp_split := add_rpow_le_two_rpow_add
    (by positivity : 0 ≤ C_A * r * U ^ (p - 1))
    (by positivity : 0 ≤ C_B * r * V ^ ((p - 1) / p)) hp0
  have hA_term : (C_A * r * U ^ (p - 1)) ^ p * U_int ^ (2 - p) ≤
      C_A ^ p * (r ^ min (p / 2) 1 * U_int) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hU0 _),
      Real.mul_rpow hCA hr0.le]
    dsimp only [U]
    rw [← Real.rpow_mul hU_nn, ← Real.rpow_mul hU_nn,
      show 1 / p * (p - 1) * p = p - 1 by field_simp [hp0.ne']]
    have hU_comb : U_int ^ (p - 1) * U_int ^ (2 - p) = U_int := by
      rcases eq_or_lt_of_le hU_nn with hU0' | hU_pos
      · rw [← hU0', Real.zero_rpow hp1.ne', zero_mul]
      · rw [← Real.rpow_add hU_pos, show (p - 1) + (2 - p) = 1 by ring, Real.rpow_one]
    have hrp_le : r ^ p ≤ r ^ min (p / 2) 1 :=
      Real.rpow_le_rpow_of_exponent_ge hr0 hr1 ((min_le_left _ _).trans (by linarith))
    calc C_A ^ p * r ^ p * U_int ^ (p - 1) * U_int ^ (2 - p)
        = C_A ^ p * (r ^ p * (U_int ^ (p - 1) * U_int ^ (2 - p))) := by ring
      _ = C_A ^ p * (r ^ p * U_int) := by rw [hU_comb]
      _ ≤ C_A ^ p * (r ^ min (p / 2) 1 * U_int) := by gcongr
  have hB_term : (C_B * r * V ^ ((p - 1) / p)) ^ p * U_int ^ (2 - p) ≤
      C_B ^ p * (r ^ min (p / 2) 1 * U_int + r * V) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hV_nn _),
      Real.mul_rpow hCB hr0.le, ← Real.rpow_mul hV_nn,
      show (p - 1) / p * p = p - 1 by field_simp [hp0.ne']]
    have hconjY : Real.HolderConjugate (1 / (2 - p)) (1 / (p - 1)) :=
      Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div h2mp]; linarith,
        by rw [one_div, inv_inv, one_div, inv_inv]; ring⟩
    have hY := Real.young_inequality_of_nonneg
      (a := (r ^ (p / 2) * U_int) ^ (2 - p))
      (b := (r ^ (p ^ 2 / (2 * (p - 1))) * V) ^ (p - 1))
      (by positivity) (by positivity) hconjY
    have hY_lhs : (r ^ (p / 2) * U_int) ^ (2 - p) *
          (r ^ (p ^ 2 / (2 * (p - 1))) * V) ^ (p - 1) =
        r ^ p * V ^ (p - 1) * U_int ^ (2 - p) := by
      rw [Real.mul_rpow (by positivity) hU_nn, Real.mul_rpow (by positivity) hV_nn,
        ← Real.rpow_mul hr0.le, ← Real.rpow_mul hr0.le]
      have hr_comb : r ^ (p / 2 * (2 - p)) * r ^ (p ^ 2 / (2 * (p - 1)) * (p - 1)) = r ^ p := by
        rw [← Real.rpow_add hr0]; congr 1; field_simp [hp1.ne']; ring
      calc r ^ (p / 2 * (2 - p)) * U_int ^ (2 - p) *
            (r ^ (p ^ 2 / (2 * (p - 1)) * (p - 1)) * V ^ (p - 1))
          = (r ^ (p / 2 * (2 - p)) * r ^ (p ^ 2 / (2 * (p - 1)) * (p - 1))) *
              V ^ (p - 1) * U_int ^ (2 - p) := by ring
        _ = r ^ p * V ^ (p - 1) * U_int ^ (2 - p) := by rw [hr_comb]
    have hY_rhs1 : ((r ^ (p / 2) * U_int) ^ (2 - p)) ^ (1 / (2 - p)) / (1 / (2 - p)) ≤
        r ^ min (p / 2) 1 * U_int := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel h2mp.ne', Real.rpow_one,
        div_div_eq_mul_div, div_one, min_eq_left (by linarith)]
      exact mul_le_of_le_one_right (by positivity) (by linarith)
    have hY_rhs2 : ((r ^ (p ^ 2 / (2 * (p - 1))) * V) ^ (p - 1)) ^
          (1 / (p - 1)) / (1 / (p - 1)) ≤ r * V := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp1.ne', Real.rpow_one,
        div_div_eq_mul_div, div_one]
      have hexp_ge1 : 1 ≤ p ^ 2 / (2 * (p - 1)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (p - 1)]
      have hr_le : r ^ (p ^ 2 / (2 * (p - 1))) ≤ r := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hexp_ge1
      calc r ^ (p ^ 2 / (2 * (p - 1))) * V * (p - 1)
          ≤ r ^ (p ^ 2 / (2 * (p - 1))) * V * 1 := by gcongr; linarith
        _ = r ^ (p ^ 2 / (2 * (p - 1))) * V := mul_one _
        _ ≤ r * V := by gcongr
    calc C_B ^ p * r ^ p * V ^ (p - 1) * U_int ^ (2 - p)
        = C_B ^ p * (r ^ p * V ^ (p - 1) * U_int ^ (2 - p)) := by ring
      _ ≤ C_B ^ p * (r ^ min (p / 2) 1 * U_int + r * V) := by
          gcongr; linarith [hY, hY_lhs, hY_rhs1, hY_rhs2]
  have hE_comb : E_rhs ^ p * U_int ^ (2 - p) ≤
      (2 : ℝ) ^ p * (C_A ^ p + C_B ^ p) * (r ^ min (p / 2) 1 * U_int + r * V) := by
    have h1 := mul_le_mul_of_nonneg_right hEp_split (Real.rpow_nonneg hU_nn (2 - p))
    calc E_rhs ^ p * U_int ^ (2 - p)
        ≤ (2 : ℝ) ^ p * ((C_A * r * U ^ (p - 1)) ^ p * U_int ^ (2 - p) +
            (C_B * r * V ^ ((p - 1) / p)) ^ p * U_int ^ (2 - p)) := by linarith
      _ ≤ (2 : ℝ) ^ p * (C_A ^ p * (r ^ min (p / 2) 1 * U_int) +
            C_B ^ p * (r ^ min (p / 2) 1 * U_int + r * V)) := by gcongr
      _ ≤ (2 : ℝ) ^ p * (C_A ^ p * (r ^ min (p / 2) 1 * U_int + r * V) +
            C_B ^ p * (r ^ min (p / 2) 1 * U_int + r * V)) := by
          gcongr; linarith [mul_nonneg hr0.le hV_nn]
      _ = (2 : ℝ) ^ p * (C_A ^ p + C_B ^ p) * (r ^ min (p / 2) 1 * U_int + r * V) := by ring
  calc D_int
      ≤ (K_sub ^ (2 - p) / c_sub ^ 2) *
          ((2 : ℝ) ^ p * (C_A ^ p + C_B ^ p) * (r ^ min (p / 2) 1 * U_int + r * V)) :=
        hD_le_sq.trans (mul_le_mul_of_nonneg_left hE_comb (by positivity))
    _ = ((K_sub ^ (2 - p) / c_sub ^ 2) * (2 : ℝ) ^ p * (C_A ^ p + C_B ^ p)) *
          (r ^ min (p / 2) 1 * U_int + r * V) := by ring
    _ ≤ ((K_sub ^ (2 - p) / c_sub ^ 2) * (2 : ℝ) ^ p * (C_A ^ p + C_B ^ p) + 1) *
          (r ^ min (p / 2) 1 * U_int + r * V) := by gcongr; linarith

/-- Subquadratic integral Hölder + energy-minimality lower bound on the monotonicity integral. -/
private lemma comparison_subquadratic_integral
    {p m_G M_G : ℝ} (hp : 1 < p) (hp2 : p < 2) (hmG : 0 < m_G) (hMG : m_G ≤ M_G)
    [Fact (1 ≤ ENNReal.ofReal p)] {z : E} {r : ℝ} {T : E →L[ℝ] E} (R : E ≃L[ℝ] E)
    (hR_bnd : ∀ ξ, √m_G * ‖ξ‖ ≤ ‖R ξ‖ ∧ ‖R ξ‖ ≤ √M_G * ‖ξ‖)
    (hR_flux : ∀ ξ η,
      ⟪metricPLaplaceVec p T ξ, η⟫_ℝ = ⟪pLaplaceVec p (R ξ), R η⟫_ℝ)
    {u h : W1p mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hbdry : h - u ∈ w1p0Submodule mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
    (hh_harm : ∀ φ : W1p0 mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball z r, ⟪metricPLaplaceVec p T (W1p.gradient h x),
        W1p.gradient (φ : W1p mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
          x⟫_ℝ ∂mu = 0)
    (hD_int_int : IntegrableOn
      (fun x ↦ ‖W1p.gradient u x - W1p.gradient h x‖ ^ p) (ball z r) mu)
    (hI_int : IntegrableOn (fun x ↦
      ⟪metricPLaplaceVec p T (W1p.gradient u x) - metricPLaplaceVec p T (W1p.gradient h x),
        W1p.gradient u x - W1p.gradient h x⟫_ℝ) (ball z r) mu) :
    ((p - 1) * m_G ^ (p / 2)) *
        (∫ x in ball z r, ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ∂mu) ≤
      (∫ x in ball z r,
        ⟪metricPLaplaceVec p T (W1p.gradient u x) - metricPLaplaceVec p T (W1p.gradient h x),
          W1p.gradient u x - W1p.gradient h x⟫_ℝ ∂mu) ^ (p / 2) *
        (((2 : ℝ) ^ (p + 1) * M_G ^ (p / 2)) *
          ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu) ^ ((2 - p) / 2) := by
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h2mp : 0 < 2 - p := sub_pos.mpr hp2
  have hsqrt_m : √m_G ^ p = m_G ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmG.le, one_div_mul_eq_div]
  have hsqrt_M : √M_G ^ p = M_G ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hmG.le.trans hMG), one_div_mul_eq_div]
  have hconj2 : Real.HolderConjugate (2 / p) (2 / (2 - p)) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp0]; linarith,
      by field_simp [hp0.ne', h2mp.ne']; ring⟩
  have hRh_lp : MemLp (fun x ↦ R (W1p.gradient h x)) (ENNReal.ofReal p) (mu.restrict B) :=
    (R : E →L[ℝ] E).comp_memLp' (Lp.memLp (W1p.gradient h))
  have hRu_lp : MemLp (fun x ↦ R (W1p.gradient u x)) (ENNReal.ofReal p) (mu.restrict B) :=
    (R : E →L[ℝ] E).comp_memLp' (Lp.memLp (W1p.gradient u))
  set g_mon : E → ℝ := fun x ↦
    ⟪metricPLaplaceVec p T (W1p.gradient u x) - metricPLaplaceVec p T (W1p.gradient h x),
      W1p.gradient u x - W1p.gradient h x⟫_ℝ
  set S_sum : E → ℝ := fun x ↦ ‖R (W1p.gradient u x)‖ + ‖R (W1p.gradient h x)‖
  have hg_nn : ∀ x, 0 ≤ g_mon x := fun x ↦ by
    dsimp only [g_mon]; rw [inner_sub_left, hR_flux, hR_flux, ← inner_sub_left, map_sub]
    exact inner_pLaplaceVec_sub_nonneg hp _ _
  have hS_nn : ∀ x, 0 ≤ S_sum x := fun x ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hS_lp_p : MemLp S_sum (ENNReal.ofReal p) (mu.restrict B) := hRu_lp.norm.add hRh_lp.norm
  have hS_int_p : IntegrableOn (fun x ↦ S_sum x ^ p) (ball z r) mu := by
    change Integrable (fun x ↦ S_sum x ^ p) (mu.restrict B)
    have h1 := hS_lp_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    exact h1.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hS_nn x)])
  have hg_lp : MemLp (fun x ↦ g_mon x ^ (p / 2)) (ENNReal.ofReal (2 / p)) (mu.restrict B) :=
    (integrable_norm_rpow_iff
      ((Real.continuous_rpow_const (half_pos hp0).le).comp_aestronglyMeasurable
        hI_int.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr (div_pos two_pos hp0)).ne' ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (div_pos two_pos hp0).le]
      exact hI_int.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg_nn x) _),
          ← Real.rpow_mul (hg_nn x), show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'],
          Real.rpow_one]))
  have hS_lp : MemLp (fun x ↦ S_sum x ^ (p * (2 - p) / 2))
      (ENNReal.ofReal (2 / (2 - p))) (mu.restrict B) :=
    (integrable_norm_rpow_iff
      ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
        hS_lp_p.aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr (div_pos two_pos h2mp)).ne' ENNReal.ofReal_ne_top).mp (by
      rw [ENNReal.toReal_ofReal (div_pos two_pos h2mp).le]
      exact hS_int_p.congr (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hS_nn x) _),
          ← Real.rpow_mul (hS_nn x),
          show p * (2 - p) / 2 * (2 / (2 - p)) = p by field_simp [h2mp.ne']]))
  have hsub_pt : ∀ x,
      ((p - 1) * m_G ^ (p / 2)) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ≤
      g_mon x ^ (p / 2) * S_sum x ^ (p * (2 - p) / 2) := fun x ↦ by
    have h1 := subquadratic_mul_norm_sub_rpow_le_rpow_inner_pLaplaceVec_sub hp hp2.le
      (R (W1p.gradient u x)) (R (W1p.gradient h x))
    have h2 : m_G ^ (p / 2) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ≤
        ‖R (W1p.gradient u x) - R (W1p.gradient h x)‖ ^ p := by
      rw [← map_sub, ← hsqrt_m, ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (hR_bnd _).1 hp0.le
    have hg_eq : ⟪pLaplaceVec p (R (W1p.gradient u x)) - pLaplaceVec p (R (W1p.gradient h x)),
        R (W1p.gradient u x) - R (W1p.gradient h x)⟫_ℝ = g_mon x := by
      symm; dsimp only [g_mon]; rw [inner_sub_left, hR_flux, hR_flux, ← inner_sub_left, map_sub]
    rw [hg_eq] at h1
    exact ((show ((p - 1) * m_G ^ (p / 2)) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p =
      (p - 1) * (m_G ^ (p / 2) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p) by ring).le.trans
      (mul_le_mul_of_nonneg_left h2 hp1.le)).trans h1
  have hcD_int : ((p - 1) * m_G ^ (p / 2)) *
      (∫ x in ball z r, ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ∂mu) ≤
      (∫ x in ball z r, g_mon x ∂mu) ^ (p / 2) *
        (∫ x in ball z r, S_sum x ^ p ∂mu) ^ ((2 - p) / 2) := by
    have hmono := integral_mono_ae (hD_int_int.const_mul _)
      (integrable_mul_holder hconj2 hg_lp hS_lp) (Eventually.of_forall hsub_pt)
    rw [integral_const_mul] at hmono
    have hhold : ∫ x in ball z r, g_mon x ^ (p / 2) * S_sum x ^ (p * (2 - p) / 2) ∂mu ≤
        (∫ x in ball z r, (g_mon x ^ (p / 2)) ^ (2 / p) ∂mu) ^ (1 / (2 / p)) *
          (∫ x in ball z r, (S_sum x ^ (p * (2 - p) / 2)) ^ (2 / (2 - p)) ∂mu) ^
            (1 / (2 / (2 - p))) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hconj2
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hg_nn x) _)
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hS_nn x) _) hg_lp hS_lp
    have hpow1 : (fun x ↦ (g_mon x ^ (p / 2)) ^ (2 / p)) = g_mon := by
      ext x; rw [← Real.rpow_mul (hg_nn x),
        show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one]
    have hpow2 : (fun x ↦ (S_sum x ^ (p * (2 - p) / 2)) ^ (2 / (2 - p))) =
        fun x ↦ S_sum x ^ p := by
      ext x; rw [← Real.rpow_mul (hS_nn x),
        show p * (2 - p) / 2 * (2 / (2 - p)) = p by field_simp [h2mp.ne']]
    rw [hpow1, hpow2, one_div_div, one_div_div] at hhold; exact hmono.trans hhold
  have hS_bound : ∫ x in ball z r, S_sum x ^ p ∂mu ≤
      ((2 : ℝ) ^ (p + 1) * M_G ^ (p / 2)) *
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu := by
    have hRhp_int : IntegrableOn (fun x ↦ ‖R (W1p.gradient h x)‖ ^ p) (ball z r) mu := by
      change Integrable _ (mu.restrict B); simpa only [ENNReal.toReal_ofReal hp0.le] using
        hRh_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hRup_int : IntegrableOn (fun x ↦ ‖R (W1p.gradient u x)‖ ^ p) (ball z r) mu := by
      change Integrable _ (mu.restrict B); simpa only [ENNReal.toReal_ofReal hp0.le] using
        hRu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hmin : ∫ x in ball z r, ‖R (W1p.gradient h x)‖ ^ p ∂mu ≤
        ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ∂mu :=
      integral_norm_sqrt_grad_le_of_metricPHarmonic hp R hR_flux hbdry hh_harm
    have hRu_le : ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ∂mu ≤
        M_G ^ (p / 2) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu := by
      rw [← integral_const_mul]
      have hu_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ p) (ball z r) mu := by
        change Integrable _ (mu.restrict B); simpa only [ENNReal.toReal_ofReal hp0.le] using
          (Lp.memLp (W1p.gradient u)).integrable_norm_rpow
            (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      refine integral_mono_ae hRup_int (hu_int.const_mul _) (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← hsqrt_M, ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hR_bnd _).2 hp0.le
    have hmono := integral_mono_ae hS_int_p ((hRup_int.add hRhp_int).const_mul ((2 : ℝ) ^ p))
      (Eventually.of_forall fun x ↦ add_rpow_le_two_rpow_add (norm_nonneg _) (norm_nonneg _) hp0)
    simp only [Pi.add_apply] at hmono
    rw [integral_const_mul, integral_add hRup_int hRhp_int] at hmono
    have h2p1 : (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ (p + 1) := by
      rw [← Real.rpow_add_one two_ne_zero p]
    calc ∫ x in ball z r, S_sum x ^ p ∂mu
        ≤ (2 : ℝ) ^ p * ((∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ∂mu) +
            ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ∂mu) :=
          hmono.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmin) (by positivity))
      _ = (2 : ℝ) ^ (p + 1) * ∫ x in ball z r, ‖R (W1p.gradient u x)‖ ^ p ∂mu := by
          rw [← h2p1]; ring
      _ ≤ (2 : ℝ) ^ (p + 1) *
            (M_G ^ (p / 2) * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu) := by
          gcongr
      _ = ((2 : ℝ) ^ (p + 1) * M_G ^ (p / 2)) *
            ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu := by
          ring
  exact hcD_int.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hS_nn x) p)
      hS_bound (by positivity)) (Real.rpow_nonneg (integral_nonneg hg_nn) _))

/-- Unified `L^p` gradient comparison estimate (`1 < p < ∞`) between a weak solution `u` of
`-div(ρ(x) A_{G(x)}(∇u)) = f(x)` on `ball z r` (`0 < r ≤ 1`) and its frozen `G(z)`-`p`-harmonic
replacement `h` (`h - u ∈ W^{1,p}_0(ball z r)`). -/
theorem exists_comparison_grad_sub_rpow_le
    {p m_ρ M_ρ L_ρ m_G M_G L_G M_f : ℝ}
    (hp : 1 < p) (hmρ : 0 < m_ρ) (hMρ : m_ρ ≤ M_ρ) (hLρ : 0 ≤ L_ρ)
    (hmG : 0 < m_G) (hMG : m_G ≤ M_G) (hLG : 0 ≤ L_G) (hMf : 0 ≤ M_f) :
    ∃ C_cmp : ℝ, 0 < C_cmp ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] {z : E} {r : ℝ}, 0 < r → r ≤ 1 →
        ∀ {ρ : E → ℝ} {G : E → (E →L[ℝ] E)} {f : E → ℝ},
        AEStronglyMeasurable ρ (mu.restrict (ball z r)) →
        AEStronglyMeasurable G (mu.restrict (ball z r)) →
        AEStronglyMeasurable f (mu.restrict (ball z r)) →
        (∀ x ∈ ball z r, m_ρ ≤ ρ x ∧ ρ x ≤ M_ρ) →
        (∀ x ∈ ball z r, |ρ x - ρ z| ≤ L_ρ * r) →
        (∀ x ∈ ball z r, (G x).toLinearMap.IsSymmetric) →
        (∀ x ∈ ball z r, ∀ ξ,
          m_G * ‖ξ‖ ^ 2 ≤ ⟪G x ξ, ξ⟫_ℝ ∧
            ⟪G x ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) →
        (∀ x ∈ ball z r, ‖G x - G z‖ ≤ L_G * r) →
        (∀ᵐ x ∂mu.restrict (ball z r), |f x| ≤ M_f) →
        ∀ {u h : W1p mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p)},
        h - u ∈ w1p0Submodule mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p) →
        ‖W1p.value (u - h)‖ ≤ 2 * r * ‖W1p.gradient (u - h)‖ →
        (∀ φ : 𝓓(⟨ball z r, isOpen_ball⟩, ℝ),
          ∫ x in ball z r, ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
            ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in ball z r, f x * φ x ∂mu) →
        (∀ φ : W1p0 mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p),
          ∫ x in ball z r, ⟪metricPLaplaceVec p (G z) (W1p.gradient h x),
            W1p.gradient (φ : W1p mu ⟨ball z r, isOpen_ball⟩ (ENNReal.ofReal p))
              x⟫_ℝ ∂mu = 0) →
        ∫ x in ball z r, ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ∂mu ≤
          C_cmp * (r ^ min (p / 2) 1 * ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu +
            r * mu.real (ball z r)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hMρ_nn : 0 ≤ M_ρ := hmρ.le.trans hMρ
  have hMG_pos : 0 < M_G := hmG.trans_le hMG
  obtain ⟨C_lip, hClip, hpert⟩ := norm_smul_metricPLaplaceVec_sub_le (E := E) hp hmG hMG hMρ_nn
  set C_A : ℝ := C_lip * (L_ρ + L_G) / m_ρ
  set C_B : ℝ := 2 * M_f / m_ρ
  have hCA_nn : 0 ≤ C_A := by positivity
  have hCB_nn : 0 ≤ C_B := by positivity
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  have hq1 : 1 < q := by dsimp only [q]; rw [one_lt_div hp1]; linarith
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨hq1, by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  -- Constants covering both superquadratic (p ≥ 2) and subquadratic (1 < p < 2) regimes.
  set c_sup : ℝ := (2 : ℝ) ^ (1 - p) * m_G ^ (p / 2)
  have hcsup_pos : 0 < c_sup := by positivity
  set C_sup : ℝ := (2 : ℝ) ^ q * max ((C_A / c_sup) ^ q) ((C_B / c_sup) ^ q) + 1
  set c_sub : ℝ := (p - 1) * m_G ^ (p / 2)
  have hcsub_pos : 0 < c_sub := by positivity
  set K_sub : ℝ := (2 : ℝ) ^ (p + 1) * M_G ^ (p / 2)
  set C_sub_fac : ℝ := (K_sub ^ (2 - p) / c_sub ^ 2) * (2 : ℝ) ^ p
  set C_sub : ℝ := C_sub_fac * (C_A ^ p + C_B ^ p) + 1
  set C_cmp : ℝ := max C_sup C_sub
  have hCcmp_pos : 0 < C_cmp := lt_of_lt_of_le (by positivity : 0 < C_sup) (le_max_left _ _)
  refine ⟨C_cmp, hCcmp_pos, fun _ {z r} hr0 hr1 {ρ G f} hρ_meas hG_meas hf_meas
    hρ_bnd hρ_lip hG_sym hG_ell hG_lip hf_bd {u h} hbdry hpoinc hu_sol hh_harm ↦ ?_⟩
  let B : Opens E := ⟨ball z r, isOpen_ball⟩
  have hB_fin : mu (ball z r) ≠ ∞ := measure_ball_lt_top.ne
  have hz_mem : z ∈ ball z r := mem_ball_self hr0
  have hρz_lo : m_ρ ≤ ρ z := (hρ_bnd z hz_mem).1
  have hρz_pos : 0 < ρ z := hmρ.trans_le hρz_lo
  obtain ⟨R, _, _, _, hR_bnd, hR_vec, hR_flux⟩ :=
    exists_symm_sqrt_equiv hmG (hG_sym z hz_mem)
      (fun ξ ↦ (hG_ell z hz_mem ξ).1) (fun ξ ↦ (hG_ell z hz_mem ξ).2)
  have hflux_meas : AEStronglyMeasurable
      (fun x ↦ ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x)) (mu.restrict B) :=
    hρ_meas.smul
      (aestronglyMeasurable_metricPLaplaceVec hG_meas (Lp.aestronglyMeasurable (W1p.gradient u)))
  have hflux_lp : MemLp (fun x ↦ ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x))
      (ENNReal.ofReal q) (mu.restrict B) := by
    refine memLp_conj_of_norm_le_rpow hp (mul_nonneg hMρ_nn (by positivity : 0 ≤ M_G ^ (p / 2)))
      hflux_meas (Lp.memLp (W1p.gradient u)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hmρ.le.trans (hρ_bnd x hx).1)]
    calc ρ x * ‖metricPLaplaceVec p (G x) (W1p.gradient u x)‖
        ≤ M_ρ * (M_G ^ (p / 2) * ‖W1p.gradient u x‖ ^ (p - 1)) :=
          mul_le_mul (hρ_bnd x hx).2
            (norm_metricPLaplaceVec_le hp hmG hMG_pos.le (hG_sym x hx)
              (fun ξ ↦ (hG_ell x hx ξ).1) (fun ξ ↦ (hG_ell x hx ξ).2) _)
            (norm_nonneg _) hMρ_nn
      _ = M_ρ * M_G ^ (p / 2) * ‖W1p.gradient u x‖ ^ (p - 1) := by ring
  have hcont_Gz : Continuous (fun ξ : E ↦ metricPLaplaceVec p (G z) ξ) := by
    have heq : (fun ξ : E ↦ metricPLaplaceVec p (G z) ξ) =
        fun ξ ↦ R (pLaplaceVec p (R ξ)) :=
      funext (hR_vec hp)
    rw [heq]
    exact R.continuous.comp ((continuous_pLaplaceVec hp).comp R.continuous)
  have hflux0_meas : AEStronglyMeasurable
      (fun x ↦ metricPLaplaceVec p (G z) (W1p.gradient u x)) (mu.restrict B) :=
    hcont_Gz.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient u))
  have hflux0_lp : MemLp (fun x ↦ metricPLaplaceVec p (G z) (W1p.gradient u x))
      (ENNReal.ofReal q) (mu.restrict B) :=
    memLp_conj_of_norm_le_rpow hp (by positivity) hflux0_meas (Lp.memLp (W1p.gradient u))
      (Eventually.of_forall fun x ↦
        norm_metricPLaplaceVec_le hp hmG hMG_pos.le (hG_sym z hz_mem)
          (fun ξ ↦ (hG_ell z hz_mem ξ).1) (fun ξ ↦ (hG_ell z hz_mem ξ).2) _)
  have hfluxh_meas : AEStronglyMeasurable
      (fun x ↦ metricPLaplaceVec p (G z) (W1p.gradient h x)) (mu.restrict B) :=
    hcont_Gz.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient h))
  have hfluxh_lp : MemLp (fun x ↦ metricPLaplaceVec p (G z) (W1p.gradient h x))
      (ENNReal.ofReal q) (mu.restrict B) :=
    memLp_conj_of_norm_le_rpow hp (by positivity) hfluxh_meas (Lp.memLp (W1p.gradient h))
      (Eventually.of_forall fun x ↦
        norm_metricPLaplaceVec_le hp hmG hMG_pos.le (hG_sym z hz_mem)
          (fun ξ ↦ (hG_ell z hz_mem ξ).1) (fun ξ ↦ (hG_ell z hz_mem ξ).2) _)
  -- Test both equations against `v := u - h ∈ W^{1,p}_0(B)`.
  have hv_mem : u - h ∈ w1p0Submodule mu B (ENNReal.ofReal p) := by
    have : u - h = -(h - u) := by abel
    rw [this]; exact Submodule.neg_mem _ hbdry
  have hu_v : ∫ x in ball z r,
      ⟪ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
        W1p.gradient (u - h) x⟫_ℝ ∂mu =
      ∫ x in ball z r, f x * W1p.value (u - h) x ∂mu :=
    integral_eq_of_mem_w1p0Submodule_bounded hp hB_fin hflux_lp hf_meas hf_bd hu_sol hv_mem
  have hh_v := hh_harm ⟨u - h, hv_mem⟩
  have hgv : (W1p.gradient (u - h) : E → E) =ᵐ[mu.restrict B]
      fun x ↦ W1p.gradient u x - W1p.gradient h x :=
    W1p.gradient_sub_ae u h
  have hint_pair : ∀ {g : E → E}, MemLp g (ENNReal.ofReal q) (mu.restrict B) →
      IntegrableOn (fun x ↦ ⟪g x, W1p.gradient (u - h) x⟫_ℝ) (ball z r) mu := fun {g} hg ↦
    (integrable_mul_holder hconj hg.norm (Lp.memLp (W1p.gradient (u - h))).norm).mono'
      (hg.aestronglyMeasurable.inner (Lp.aestronglyMeasurable (W1p.gradient (u - h))))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  -- Monotonicity integral `I`.
  set I := ∫ x in ball z r,
    ⟪metricPLaplaceVec p (G z) (W1p.gradient u x) - metricPLaplaceVec p (G z) (W1p.gradient h x),
      W1p.gradient u x - W1p.gradient h x⟫_ℝ ∂mu
  set U_int := ∫ x in ball z r, ‖W1p.gradient u x‖ ^ p ∂mu
  set D_int := ∫ x in ball z r, ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ∂mu
  set U := U_int ^ (1 / p)
  set D := D_int ^ (1 / p)
  have hU_nn : 0 ≤ U_int := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hD_nn : 0 ≤ D_int := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hU0 : 0 ≤ U := Real.rpow_nonneg hU_nn _
  have hD0 : 0 ≤ D := Real.rpow_nonneg hD_nn _
  have hD_norm : ‖W1p.gradient (u - h)‖ = D := by
    have heq : ∫ x in ball z r, ‖W1p.gradient (u - h) x‖ ^ p ∂mu = D_int :=
      integral_congr_ae (hgv.mono fun x hx ↦ by dsimp only; rw [hx])
    dsimp only [D]; rw [← heq]
    exact (lp_norm_eq_integral_rpow hp0 (W1p.gradient (u - h))).symm
  -- Algebraic identity for `ρ z * I`.
  have hI_eq : ρ z * I =
      (∫ x in ball z r, ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
          ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
        W1p.gradient (u - h) x⟫_ℝ ∂mu) +
      ∫ x in ball z r, f x * W1p.value (u - h) x ∂mu := by
    have hI_v : I = ∫ x in ball z r,
        ⟪metricPLaplaceVec p (G z) (W1p.gradient u x), W1p.gradient (u - h) x⟫_ℝ ∂mu := by
      have hae : (fun x ↦ ⟪metricPLaplaceVec p (G z) (W1p.gradient u x) -
            metricPLaplaceVec p (G z) (W1p.gradient h x),
          W1p.gradient u x - W1p.gradient h x⟫_ℝ) =ᵐ[mu.restrict B]
          fun x ↦ ⟪metricPLaplaceVec p (G z) (W1p.gradient u x), W1p.gradient (u - h) x⟫_ℝ -
            ⟪metricPLaplaceVec p (G z) (W1p.gradient h x), W1p.gradient (u - h) x⟫_ℝ := by
        filter_upwards [hgv] with x hx
        rw [← hx, inner_sub_left]
      rw [show I = _ from integral_congr_ae hae,
        integral_sub (hint_pair hflux0_lp) (hint_pair hfluxh_lp)]
      change _ - ∫ x in ball z r, ⟪metricPLaplaceVec p (G z) (W1p.gradient h x),
        W1p.gradient ((⟨u - h, hv_mem⟩ : W1p0 mu B (ENNReal.ofReal p)) :
          W1p mu B (ENNReal.ofReal p)) x⟫_ℝ ∂mu = _
      rw [hh_v, sub_zero]
    rw [hI_v, ← integral_const_mul, ← hu_v]
    have hsmul_int : IntegrableOn
        (fun x ↦ ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x),
          W1p.gradient (u - h) x⟫_ℝ) (ball z r) mu := by
      change Integrable _ (mu.restrict (ball z r))
      simpa only [real_inner_smul_left] using (hint_pair hflux0_lp).const_mul (ρ z)
    have hdiff_int : IntegrableOn (fun x ↦
        ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
          ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
        W1p.gradient (u - h) x⟫_ℝ) (ball z r) mu := by
      refine (hsmul_int.sub (hint_pair hflux_lp)).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.sub_apply]; rw [inner_sub_left]
    rw [← integral_add hdiff_int (hint_pair hflux_lp)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [inner_sub_left, real_inner_smul_left]; ring
  -- Bound the perturbation term.
  have hterm1 : ∫ x in ball z r, ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
        ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
      W1p.gradient (u - h) x⟫_ℝ ∂mu ≤
      C_lip * (L_ρ + L_G) * r * U ^ (p - 1) * D := by
    have hdiff_lp : MemLp (fun x ↦ ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
          ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x))
        (ENNReal.ofReal q) (mu.restrict B) :=
      (hflux0_lp.const_smul (ρ z)).sub hflux_lp
    have hgu_q : MemLp (fun x ↦ ‖W1p.gradient u x‖ ^ (p - 1))
        (ENNReal.ofReal q) (mu.restrict B) :=
      memLp_conj_of_norm_le_rpow hp zero_le_one
        ((Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (W1p.gradient u)).norm) (Lp.memLp (W1p.gradient u))
        (Eventually.of_forall fun x ↦ by
          rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
    have hpt : ∀ᵐ x ∂mu.restrict B,
        ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
            ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
          W1p.gradient (u - h) x⟫_ℝ ≤
        C_lip * (L_ρ + L_G) * r *
          (‖W1p.gradient u x‖ ^ (p - 1) * ‖W1p.gradient (u - h) x‖) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hp_bound := hpert
        (by rw [abs_of_nonneg (hmρ.le.trans hρz_lo)]; exact (hρ_bnd z hz_mem).2)
        (by rw [abs_of_nonneg (hmρ.le.trans (hρ_bnd x hx).1)]; exact (hρ_bnd x hx).2)
        (hG_sym z hz_mem) (hG_sym x hx)
        (fun ξ ↦ (hG_ell z hz_mem ξ).1) (fun ξ ↦ (hG_ell z hz_mem ξ).2)
        (fun ξ ↦ (hG_ell x hx ξ).1) (fun ξ ↦ (hG_ell x hx ξ).2)
        (W1p.gradient u x)
      have hlip_sum : |ρ z - ρ x| + ‖G z - G x‖ ≤ (L_ρ + L_G) * r := by
        rw [abs_sub_comm, norm_sub_rev]
        linarith [hρ_lip x hx, hG_lip x hx]
      calc ⟪ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
              ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x),
            W1p.gradient (u - h) x⟫_ℝ
          ≤ ‖ρ z • metricPLaplaceVec p (G z) (W1p.gradient u x) -
              ρ x • metricPLaplaceVec p (G x) (W1p.gradient u x)‖ *
            ‖W1p.gradient (u - h) x‖ := real_inner_le_norm _ _
        _ ≤ (C_lip * (|ρ z - ρ x| + ‖G z - G x‖) * ‖W1p.gradient u x‖ ^ (p - 1)) *
            ‖W1p.gradient (u - h) x‖ := mul_le_mul_of_nonneg_right hp_bound (norm_nonneg _)
        _ ≤ (C_lip * ((L_ρ + L_G) * r) * ‖W1p.gradient u x‖ ^ (p - 1)) *
            ‖W1p.gradient (u - h) x‖ := by gcongr
        _ = C_lip * (L_ρ + L_G) * r *
            (‖W1p.gradient u x‖ ^ (p - 1) * ‖W1p.gradient (u - h) x‖) := by
            ring
    have hmul_int := integrable_mul_holder hconj hgu_q (Lp.memLp (W1p.gradient (u - h))).norm
    have hstep1 := integral_mono_ae (hint_pair hdiff_lp)
      (hmul_int.const_mul (C_lip * (L_ρ + L_G) * r)) hpt
    rw [integral_const_mul] at hstep1
    have hhold :
        ∫ x in ball z r, ‖W1p.gradient u x‖ ^ (p - 1) * ‖W1p.gradient (u - h) x‖ ∂mu ≤
        (∫ x in ball z r, (‖W1p.gradient u x‖ ^ (p - 1)) ^ q ∂mu) ^ (1 / q) *
          (∫ x in ball z r, ‖W1p.gradient (u - h) x‖ ^ p ∂mu) ^ (1 / p) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg (W1p.gradient u x)) (p - 1))
        (Eventually.of_forall fun x ↦ norm_nonneg (W1p.gradient (u - h) x))
        hgu_q (Lp.memLp (W1p.gradient (u - h))).norm
    have hpow_q : (fun x ↦ (‖W1p.gradient u x‖ ^ (p - 1)) ^ q) =
        fun x ↦ ‖W1p.gradient u x‖ ^ p := by
      ext x; dsimp only [q]; rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ p hp1.ne']
    have hpow_d : ∫ x in ball z r, ‖W1p.gradient (u - h) x‖ ^ p ∂mu = D_int :=
      integral_congr_ae (hgv.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hpow_q, hpow_d] at hhold
    have hUq : U_int ^ (1 / q) = U ^ (p - 1) := by
      dsimp only [U, q]; rw [← Real.rpow_mul hU_nn]; congr 1; field_simp [hp0.ne', hp1.ne']
    rw [hUq] at hhold
    exact hstep1.trans ((mul_le_mul_of_nonneg_left hhold (by positivity)).trans_eq (by ring))
  -- Bound the forcing term using Hölder + Poincaré.
  have hterm2 : ∫ x in ball z r, f x * W1p.value (u - h) x ∂mu ≤
      2 * M_f * r * (mu.real (ball z r)) ^ ((p - 1) / p) * D := by
    have : IsFiniteMeasure (mu.restrict (ball z r)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
    have hf_lp : MemLp f (ENNReal.ofReal q) (mu.restrict (ball z r)) :=
      MemLp.of_bound hf_meas M_f (hf_bd.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
    have hval_lp : MemLp (fun x ↦ ‖W1p.value (u - h) x‖) (ENNReal.ofReal p)
        (mu.restrict (ball z r)) := (Lp.memLp (W1p.value (u - h))).norm
    have hval_int : IntegrableOn (fun x ↦ ‖W1p.value (u - h) x‖) (ball z r) mu := by
      change Integrable _ (mu.restrict (ball z r))
      simpa only [one_mul] using integrable_mul_holder hconj
        (memLp_const (1 : ℝ)) hval_lp
    have hpt : ∀ᵐ x ∂mu.restrict (ball z r),
        f x * W1p.value (u - h) x ≤ M_f * ‖W1p.value (u - h) x‖ := by
      filter_upwards [hf_bd] with x hx
      calc f x * W1p.value (u - h) x
          ≤ |f x * W1p.value (u - h) x| := le_abs_self _
        _ = |f x| * ‖W1p.value (u - h) x‖ := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ M_f * ‖W1p.value (u - h) x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hstep1 := integral_mono_ae
      (integrable_mul_holder hconj hf_lp (Lp.memLp (W1p.value (u - h))))
      (hval_int.const_mul M_f) hpt
    rw [integral_const_mul] at hstep1
    have hhold : ∫ x in ball z r, (1 : ℝ) * ‖W1p.value (u - h) x‖ ∂mu ≤
        (∫ _ in ball z r, (1 : ℝ) ^ q ∂mu) ^ (1 / q) *
          (∫ x in ball z r, ‖W1p.value (u - h) x‖ ^ p ∂mu) ^ (1 / p) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hconj
        (Eventually.of_forall fun (_ : E) ↦ zero_le_one)
        (Eventually.of_forall fun x ↦ norm_nonneg (W1p.value (u - h) x))
        (memLp_const (1 : ℝ)) hval_lp
    simp only [one_mul, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one] at hhold
    have hq_exp : 1 / q = (p - 1) / p := by dsimp only [q]; field_simp [hp0.ne', hp1.ne']
    have hval_norm : (∫ x in ball z r, ‖W1p.value (u - h) x‖ ^ p ∂mu) ^ (1 / p) =
        ‖W1p.value (u - h)‖ :=
      lp_norm_eq_integral_rpow hp0 (W1p.value (u - h))
    rw [hq_exp, hval_norm] at hhold
    calc ∫ x in ball z r, f x * W1p.value (u - h) x ∂mu
        ≤ M_f * ((mu.real (ball z r)) ^ ((p - 1) / p) * ‖W1p.value (u - h)‖) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hhold hMf)
      _ ≤ M_f * ((mu.real (ball z r)) ^ ((p - 1) / p) * (2 * r * D)) := by
          gcongr; rwa [← hD_norm]
      _ = 2 * M_f * r * (mu.real (ball z r)) ^ ((p - 1) / p) * D := by ring
  -- Combine into upper bound on `I`.
  have hI_upper : I ≤ (C_A * r * U ^ (p - 1) +
      C_B * r * (mu.real (ball z r)) ^ ((p - 1) / p)) * D := by
    have hmul : ρ z * I ≤ m_ρ * ((C_A * r * U ^ (p - 1) +
        C_B * r * (mu.real (ball z r)) ^ ((p - 1) / p)) * D) := by
      rw [hI_eq]
      have hsum : C_lip * (L_ρ + L_G) * r * U ^ (p - 1) * D +
            2 * M_f * r * (mu.real (ball z r)) ^ ((p - 1) / p) * D =
          m_ρ * ((C_A * r * U ^ (p - 1) +
            C_B * r * (mu.real (ball z r)) ^ ((p - 1) / p)) * D) := by
        dsimp only [C_A, C_B]; field_simp [hmρ.ne']
      linarith [hterm1, hterm2]
    have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ by
      rw [inner_sub_left, hR_flux hp, hR_flux hp, ← inner_sub_left, map_sub]
      exact inner_pLaplaceVec_sub_nonneg hp _ _
    have hmI : m_ρ * I ≤ ρ z * I := mul_le_mul_of_nonneg_right hρz_lo hI_nn
    exact le_of_mul_le_mul_left (hmI.trans hmul) hmρ
  -- Trivial case `D = 0`.
  rcases eq_or_lt_of_le hD0 with hD_eq0 | hD_pos
  · have hDint0 : D_int = 0 := by
      have h1 := congrArg (· ^ p) hD_eq0.symm
      dsimp only [D] at h1
      rwa [← Real.rpow_mul hD_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
        Real.zero_rpow hp0.ne'] at h1
    rw [hDint0]
    exact mul_nonneg hCcmp_pos.le (add_nonneg (mul_nonneg (by positivity) hU_nn)
      (mul_nonneg hr0.le measureReal_nonneg))
  -- Split into `2 ≤ p` and `1 < p < 2`.
  have hI_int : IntegrableOn (fun x ↦
      ⟪metricPLaplaceVec p (G z) (W1p.gradient u x) -
          metricPLaplaceVec p (G z) (W1p.gradient h x),
        W1p.gradient u x - W1p.gradient h x⟫_ℝ) (ball z r) mu := by
    refine ((hint_pair hflux0_lp).sub (hint_pair hfluxh_lp)).congr ?_
    filter_upwards [hgv] with x hx
    dsimp only [Pi.sub_apply]
    rw [← hx, inner_sub_left]
  have hD_int_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x - W1p.gradient h x‖ ^ p)
      (ball z r) mu := by
    have h1 : Integrable (fun x ↦ ‖W1p.gradient (u - h) x‖ ^ p) (mu.restrict B) := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        (Lp.memLp (W1p.gradient (u - h))).integrable_norm_rpow
          (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact h1.congr (hgv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hDint_pos : 0 < D_int := by
    by_contra hle; push Not at hle
    have h0 : D_int = 0 := le_antisymm hle hD_nn
    have : D = 0 := by dsimp only [D]; rw [h0, Real.zero_rpow (div_pos one_pos hp0).ne']
    linarith
  have hsqrt_m : (√m_G) ^ p = m_G ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmG.le, one_div_mul_eq_div]
  rcases le_or_gt 2 p with hp2 | hp2
  · have hlow_pt : ∀ x, c_sup * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ≤
        ⟪metricPLaplaceVec p (G z) (W1p.gradient u x) -
            metricPLaplaceVec p (G z) (W1p.gradient h x),
          W1p.gradient u x - W1p.gradient h x⟫_ℝ := fun x ↦ by
      rw [inner_sub_left, hR_flux hp, hR_flux hp, ← inner_sub_left, map_sub]
      have h1 := two_rpow_mul_norm_sub_rpow_le_inner_pLaplaceVec_sub hp2
        (R (W1p.gradient u x)) (R (W1p.gradient h x))
      have h2 : m_G ^ (p / 2) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p ≤
          ‖R (W1p.gradient u x) - R (W1p.gradient h x)‖ ^ p := by
        rw [← map_sub, ← hsqrt_m, ← Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) (hR_bnd _).1 hp0.le
      exact ((show c_sup * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p =
        (2 : ℝ) ^ (1 - p) * (m_G ^ (p / 2) * ‖W1p.gradient u x - W1p.gradient h x‖ ^ p) by
        dsimp only [c_sup]; ring).le.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans h1
    have hcD_le : c_sup * D_int ≤ I := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hD_int_int.const_mul c_sup) hI_int (Eventually.of_forall hlow_pt)
    have hsup := comparison_superquadratic_algebra hp2 hcsup_pos hCA_nn hCB_nn hr0 hr1
      hDint_pos hU_nn measureReal_nonneg (hcD_le.trans hI_upper)
    exact hsup.trans (mul_le_mul_of_nonneg_right (le_max_left C_sup C_sub) (by positivity))
  · have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ by
      rw [inner_sub_left, hR_flux hp, hR_flux hp, ← inner_sub_left, map_sub]
      exact inner_pLaplaceVec_sub_nonneg hp _ _
    have hcD_K : c_sub * D_int ≤ I ^ (p / 2) * (K_sub * U_int) ^ ((2 - p) / 2) :=
      comparison_subquadratic_integral hp hp2 hmG hMG R hR_bnd (hR_flux hp) hbdry hh_harm
        hD_int_int hI_int
    have hsub := comparison_subquadratic_algebra hp hp2 hcsub_pos (by positivity) hCA_nn hCB_nn
      hr0 hr1 hDint_pos hU_nn measureReal_nonneg hI_nn hI_upper hcD_K
    exact hsub.trans (mul_le_mul_of_nonneg_right (le_max_right C_sup C_sub) (by positivity))

end ComparisonEnergy
end TauCeti.PDE
end
