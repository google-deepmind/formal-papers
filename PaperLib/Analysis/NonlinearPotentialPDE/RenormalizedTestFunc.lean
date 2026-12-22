/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Solution
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.LevelSet

/-!
# Test-Function Calculus and Uniform Scale-Invariant Ball Sobolev Inequality

Under standard Lean axioms, foundational toolkit for Kilpeläinen--Malý / Phuc--Verbitsky potential
estimates:

1. **Ball volume scaling & smooth radial cutoffs**: exact scaling of Lebesgue volume on balls and
   quantitative smooth radial cutoffs supported strictly inside `Metric.ball x₀ R`.
2. **Closure of `HasWeakDirichletGrad`**: inclusion of `C_c^1(Ω)`, linearity, bounded-derivative
   `C^1` composition (`Φ 0 = 0`), bounded `C^1` multiplication, localized composition without
   `Φ 0 = 0`, bridge to `TauCeti.W1p`, and a.e. vanishing of weak gradients on level sets.
3. **Uniform scale-invariant ball Sobolev inequality** for all `1 < p ≤ N` simultaneously via
   `TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt` with gain
   `sobolevGain N p = 2 N / (2 N - p) > 1`.

## Main declarations

* Ball geometry and cutoffs: `volume_ball_eq_ofReal_pow`, `volume_real_ball_eq_pow`,
  `exists_smooth_radial_cutoff`, `gradient_pow_apply`.
* `HasWeakDirichletGrad` calculus and `W^{1,p}` bridge: `hasWeakDirichletGrad_of_approx`,
  `hasWeakDirichletGrad_of_contDiff`, `HasWeakDirichletGrad.smul`, `HasWeakDirichletGrad.add`,
  `HasWeakDirichletGrad.comp_contDiff`, `HasWeakDirichletGrad.mul_contDiff`,
  `HasWeakDirichletGrad.mul_comp_contDiff_of_tsupport`, `HasWeakDirichletGrad.exists_w1p`,
  `HasWeakDirichletGrad.gradient_ae_eq_zero_on_level_set`.
* Uniform scale-invariant ball Sobolev inequality: `sobolevGain`, `sobolevGain_def`,
  `one_lt_sobolevGain`, `sobolevGain_le_two`, `exists_sobolev_ball_const`,
  `sobolev_ball_of_subset`, `sobolev_ball_mul_cutoff`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Ball Volume Scaling and Smooth Radial Cutoffs -/

section BallGeometry

variable {N : ℕ}

/-- Exact radial scaling of Lebesgue measure on Euclidean balls in `ℝ^N`. -/
theorem volume_ball_eq_ofReal_pow (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x₀ r) =
      ENNReal.ofReal (r ^ N) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow hr.le]

/-- Exact radial scaling of real Lebesgue measure on Euclidean balls in `ℝ^N`. -/
theorem volume_real_ball_eq_pow (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x₀ r) =
      r ^ N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  rw [measureReal_def, volume_ball_eq_ofReal_pow x₀ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le N), ← measureReal_def]

/-- Positivity of the unit-ball volume in `ℝ^N`. -/
private theorem volume_unitBall_pos :
    0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  Metric.measure_ball_pos volume 0 one_pos

/-- Positivity of the real unit-ball volume in `ℝ^N`. -/
private theorem volume_real_unitBall_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ENNReal.toReal_pos volume_unitBall_pos.ne' measure_ball_lt_top.ne

/-- Quantitative smooth radial cutoff supported strictly inside `Metric.ball x₀ R` and equal to `1`
on `Metric.closedBall x₀ r`, with `‖∇η‖ ≤ c / (R - r)`. -/
theorem exists_smooth_radial_cutoff (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ η : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ Metric.closedBall x₀ r, η x = 1) ∧
        tsupport η ⊆ Metric.ball x₀ R ∧
        ∀ x, ‖gradient η x‖ ≤ c / (R - r) := by
  obtain ⟨c₀, hc₀, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_ball (E := EuclideanSpace ℝ (Fin N))
  refine ⟨c₀ + 1, by positivity, fun x₀ r R hr hrR ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_cpt, hη_rng, hη_one, hη_tsupp, hη_grad⟩ := hcut x₀ hr hrR
  exact ⟨η, hη_cd, hη_cpt, fun x ↦ hη_rng (mem_range_self x), fun x hx ↦ hη_one hx, hη_tsupp,
    fun x ↦ (hη_grad x).trans (by gcongr; linarith)⟩

/-- Gradient formula for a natural power `η ^ m` of a `C¹` scalar function. -/
theorem gradient_pow_apply {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η)
    (m : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun y ↦ η y ^ m) x = ((m : ℝ) * η x ^ (m - 1)) • gradient η x := by
  have hd : DifferentiableAt ℝ η x := hη.differentiable one_ne_zero x
  have hfd : HasFDerivAt (fun y ↦ η y ^ m) (((m : ℝ) * η x ^ (m - 1)) • fderiv ℝ η x) x := by
    simpa [nsmul_eq_mul] using hd.hasFDerivAt.pow m
  rw [gradient, gradient, hfd.fderiv, map_smul]

end BallGeometry

/-! ### 2. Closure Properties of `HasWeakDirichletGrad` and `W1p` Bridge -/

section WeakDirichletGrad

variable {N : ℕ} {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

private lemma contDiff_one_ibp {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (v : EuclideanSpace ℝ (Fin N)) :
    ∫ x, φ x * (fderiv ℝ ψ x) v ∂volume = -∫ x, ⟪gradient φ x, v⟫_ℝ * ψ x ∂volume := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x ↦ hφ.differentiable one_ne_zero x
  have hψd : ∀ x, DifferentiableAt ℝ ψ x := fun x ↦ hψ.differentiable one_ne_zero x
  have h1 : Integrable (fun x ↦ B (fderiv ℝ φ x v) (ψ x)) volume := by
    have hc : Continuous (fun x ↦ fderiv ℝ φ x v * ψ x) :=
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hψ.continuous
    simpa [B] using hc.integrable_of_hasCompactSupport hψc.mul_left
  have h2 : Integrable (fun x ↦ B (φ x) (fderiv ℝ ψ x v)) volume := by
    have hc : Continuous (fun x ↦ φ x * fderiv ℝ ψ x v) :=
      hφ.continuous.mul ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    simpa [B] using hc.integrable_of_hasCompactSupport hφc.mul_right
  have h3 : Integrable (fun x ↦ B (φ x) (ψ x)) volume := by
    have hc : Continuous (fun x ↦ φ x * ψ x) := hφ.continuous.mul hψ.continuous
    simpa [B] using hc.integrable_of_hasCompactSupport hφc.mul_right
  have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (B := B) (f := φ) (g := ψ) (v := v) h1 h2 h3
    (fun x _ ↦ hφd x) (fun x _ ↦ hψd x)
  simpa [B, InnerProductSpace.toDual_symm_apply, gradient, real_inner_comm] using hibp

private lemma tendsto_setIntegral_mul_of_tendsto_eLpNorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {hp : 1 ≤ p}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → F} {f : EuclideanSpace ℝ (Fin N) → F}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg_cont : Continuous g) (hg_cpt : HasCompactSupport g)
    (hfSeq : ∀ j, MemLp (fSeq j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict Ω))
    (htend : Tendsto (fun j ↦ eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x in Ω, g x • fSeq j x ∂volume) atTop
      (𝓝 (∫ x in Ω, g x • f x ∂volume)) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set K : Set (EuclideanSpace ℝ (Fin N)) := tsupport g
  have hKm : MeasurableSet K := (isClosed_tsupport g).measurableSet
  have hKfin : volume (K ∩ Ω) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt hg_cpt.isCompact.measure_lt_top
  obtain ⟨M, hM⟩ := hg_cpt.exists_bound_of_continuous hg_cont
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hMg : ∀ x, |g x| ≤ M₀ := fun x ↦ (hM x).trans (le_max_left M 0)
  have hint_Ω : ∀ {h : EuclideanSpace ℝ (Fin N) → F},
      MemLp h (ENNReal.ofReal p) (volume.restrict Ω) →
      IntegrableOn (fun x ↦ g x • h x) Ω volume := fun {h} hh ↦ by
    have : IsFiniteMeasure (volume.restrict (K ∩ Ω)) := ⟨by simpa using hKfin⟩
    have hh1 : IntegrableOn h (K ∩ Ω) volume :=
      (hh.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable hp1
    have hdom : IntegrableOn (fun x ↦ g x • h x) (K ∩ Ω) volume :=
      (hh1.norm.const_mul M₀).mono'
        (hg_cont.aestronglyMeasurable.restrict.smul
          (hh.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono inter_subset_right le_rfl)))
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hMg x) (norm_nonneg _))
    have heq : (fun x ↦ g x • h x) = K.indicator (fun x ↦ g x • h x) := by
      ext x; by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    rw [IntegrableOn, heq, integrable_indicator_iff hKm]
    rwa [IntegrableOn, Measure.restrict_restrict hKm]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ≥0∞ := ENNReal.ofReal M₀ * volume (K ∩ Ω) ^ (1 - p⁻¹)
  have hC_ne : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)) hKfin.ne)
  have hprod : Tendsto (fun j ↦ C * eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul htend (Or.inr hC_ne)
  obtain ⟨N₀, hN₀⟩ := (ENNReal.tendsto_atTop_zero.mp hprod) (ENNReal.ofReal (ε / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨N₀, fun j hj ↦ ?_⟩
  rw [dist_eq_norm, ← integral_sub (hint_Ω (hfSeq j)) (hint_Ω hf)]
  have hsub_m : AEStronglyMeasurable (fun x ↦ fSeq j x - f x) (volume.restrict (K ∩ Ω)) :=
    ((hfSeq j).aestronglyMeasurable.sub hf.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  have hnorm_le : ‖∫ x in Ω, g x • fSeq j x - g x • f x ∂volume‖ₑ ≤
      C * eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p) (volume.restrict Ω) := by
    calc ‖∫ x in Ω, g x • fSeq j x - g x • f x ∂volume‖ₑ
        ≤ ∫⁻ x in Ω, ‖g x • fSeq j x - g x • f x‖ₑ ∂volume := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x in K ∩ Ω, ‖g x • (fSeq j x - f x)‖ₑ ∂volume := by
          rw [← Measure.restrict_restrict hKm, ← lintegral_indicator hKm]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ K
          · rw [indicator_of_mem hx, smul_sub]
          · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul,
              sub_self, eNorm_zero]
      _ ≤ ∫⁻ x in K ∩ Ω, ENNReal.ofReal M₀ * ‖fSeq j x - f x‖ₑ ∂volume :=
          lintegral_mono fun x ↦ by
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
            gcongr; exact hMg x
      _ = ENNReal.ofReal M₀ * eLpNorm (fun x ↦ fSeq j x - f x) 1 (volume.restrict (K ∩ Ω)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_eNorm hsub_m]
      _ ≤ ENNReal.ofReal M₀ * (eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
            (volume.restrict (K ∩ Ω)) * volume (K ∩ Ω) ^ (1 - p⁻¹)) := by
          gcongr
          have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal p)
            (μ := volume.restrict (K ∩ Ω)) hp1 hsub_m
          simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp0.le] using hhol
      _ ≤ C * eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p) (volume.restrict Ω) := by
          have hmono : eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
              (volume.restrict (K ∩ Ω)) ≤
              eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p) (volume.restrict Ω) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
          calc ENNReal.ofReal M₀ * (eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
                  (volume.restrict (K ∩ Ω)) * volume (K ∩ Ω) ^ (1 - p⁻¹))
              = C * eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p)
                  (volume.restrict (K ∩ Ω)) := by dsimp only [C]; ring
            _ ≤ C * eLpNorm (fun x ↦ fSeq j x - f x) (ENNReal.ofReal p) (volume.restrict Ω) :=
                mul_le_mul' le_rfl hmono
  have hle_real : ‖∫ x in Ω, g x • fSeq j x - g x • f x ∂volume‖ ≤ ε / 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hε).le, ofReal_norm]
    exact hnorm_le.trans (hN₀ j hj)
  linarith

/-- Master constructor for `HasWeakDirichletGrad` with indicator gradient `Ω.indicator gw`:
passing `L^p(Ω)` convergence of `C_c^1(Ω)` approximations automatically establishes global
integration by parts against every `C_c^1(ℝ^N)` test function. -/
theorem hasWeakDirichletGrad_of_approx (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw_compl : ∀ x ∈ Ωᶜ, w x = 0)
    (hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω))
    (φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hSeq : ∀ j, ContDiff ℝ 1 (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω)
    (hφw : Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hφg : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hqe : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
      IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (w x))) :
    HasWeakDirichletGrad p Ω w (Ω.indicator gw) := by
  have hind_ae : Ω.indicator gw =ᵐ[volume.restrict Ω] gw :=
    indicator_ae_eq_restrict hΩm.nullMeasurableSet
  have hgw_ind_lp : MemLp (Ω.indicator gw) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hgw_lp.ae_eq hind_ae.symm
  have hφg_ind : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - Ω.indicator gw x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
    hφg.congr fun j ↦ eLpNorm_congr_ae (hind_ae.symm.mono fun x hx ↦ by simp [hx])
  refine hasWeakDirichletGrad_iff.mpr
    ⟨hw_compl, hw_lp, hgw_ind_lp, fun ψ hψ hψc v ↦ ?_, φSeq, hSeq, hφw, hφg_ind, hqe⟩
  have hφ_lp : ∀ j, MemLp (φSeq j) (ENNReal.ofReal p) (volume.restrict Ω) := fun j ↦
    ((hSeq j).1.continuous.memLp_of_hasCompactSupport (hSeq j).2.1).restrict Ω
  have hgφ_lp : ∀ j, MemLp (gradient (φSeq j)) (ENNReal.ofReal p) (volume.restrict Ω) := fun j ↦ by
    have hcont : Continuous (gradient (φSeq j)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp ((hSeq j).1.continuous_fderiv one_ne_zero)
    exact (hcont.memLp_of_hasCompactSupport
      (((hSeq j).2.1.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  have hL := tendsto_setIntegral_mul_of_tendsto_eLpNorm (hp := hp)
    (g := fun x ↦ (fderiv ℝ ψ x) v)
    ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hψc.fderiv_apply ℝ v)
    hφ_lp hw_lp hφw
  have hR := tendsto_setIntegral_mul_of_tendsto_eLpNorm (hp := hp)
    (g := ψ) hψ.continuous hψc hgφ_lp hgw_lp hφg
  have hR_inner : Tendsto (fun j ↦ -∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume) atTop
      (𝓝 (-∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume)) := by
    have h1 : Tendsto (fun j ↦ (innerSL ℝ v) (∫ x in Ω, ψ x • gradient (φSeq j) x ∂volume))
        atTop (𝓝 ((innerSL ℝ v) (∫ x in Ω, ψ x • gw x ∂volume))) :=
      ((innerSL ℝ v).continuous.tendsto _).comp hR
    have h2 : ∀ j, (innerSL ℝ v) (∫ x in Ω, ψ x • gradient (φSeq j) x ∂volume) =
        ∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume := fun j ↦ by
      have hint : IntegrableOn (fun x ↦ ψ x • gradient (φSeq j) x) Ω volume :=
        (hψ.continuous.smul ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hSeq j).1.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
            hψc.smul_right |>.integrableOn
      rw [← (innerSL ℝ v).integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [innerSL_apply_apply, mul_comm]
    have h3 : (innerSL ℝ v) (∫ x in Ω, ψ x • gw x ∂volume) =
        ∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume := by
      have hKfin : volume (tsupport ψ ∩ Ω) < ⊤ :=
        (measure_mono inter_subset_left).trans_lt hψc.isCompact.measure_lt_top
      have : IsFiniteMeasure (volume.restrict (tsupport ψ ∩ Ω)) := ⟨by simpa using hKfin⟩
      obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
      have hint : IntegrableOn (fun x ↦ ψ x • gw x) Ω volume := by
        have hgw1 : IntegrableOn gw (tsupport ψ ∩ Ω) volume :=
          (hgw_lp.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)).integrable
            (ENNReal.one_le_ofReal.mpr hp)
        have hdom : IntegrableOn (fun x ↦ ψ x • gw x) (tsupport ψ ∩ Ω) volume :=
          (hgw1.norm.const_mul (max M 0)).mono'
            (hψ.continuous.aestronglyMeasurable.restrict.smul
              (hgw_lp.aestronglyMeasurable.mono_measure
                (Measure.restrict_mono inter_subset_right le_rfl)))
            (Eventually.of_forall fun x ↦ by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (norm_nonneg _))
        have heq : (fun x ↦ ψ x • gw x) = (tsupport ψ).indicator (fun x ↦ ψ x • gw x) := by
          ext x; by_cases hx : x ∈ tsupport ψ
          · rw [indicator_of_mem hx]
          · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
        rw [IntegrableOn, heq, integrable_indicator_iff (isClosed_tsupport ψ).measurableSet]
        rwa [IntegrableOn, Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet]
      rw [← (innerSL ℝ v).integral_comp_comm hint]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp [innerSL_apply_apply, real_inner_comm, mul_comm]
    simp_rw [h2, h3] at h1
    exact h1.neg
  have hseq_eq : ∀ j, ∫ x in Ω, (fderiv ℝ ψ x) v • φSeq j x ∂volume =
      -∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume := fun j ↦ by
    have hL_eq : ∫ x in Ω, (fderiv ℝ ψ x) v • φSeq j x ∂volume =
        ∫ x, φSeq j x * (fderiv ℝ ψ x) v ∂volume := by
      rw [← integral_indicator hΩm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · simp [indicator_of_mem hx, mul_comm]
      · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
          fun h ↦ hx ((hSeq j).2.2 h)]
    have hR_eq : ∫ x in Ω, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume =
        ∫ x, ⟪gradient (φSeq j) x, v⟫_ℝ * ψ x ∂volume := by
      rw [← integral_indicator hΩm]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Ω
      · simp [indicator_of_mem hx]
      · have h0 : gradient (φSeq j) x = 0 := by
          have hfd : fderiv ℝ (φSeq j) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hSeq j).2.2 (tsupport_fderiv_subset ℝ h))
          simp [gradient, hfd]
        simp [indicator_of_notMem hx, h0]
    rw [hL_eq, hR_eq]
    exact contDiff_one_ibp (hSeq j).1 (hSeq j).2.1 hψ hψc v
  have heq_Ω : ∫ x in Ω, (fderiv ℝ ψ x) v • w x ∂volume =
      -∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume :=
    tendsto_nhds_unique (hL.congr hseq_eq) hR_inner
  have hL_glob : ∫ x, w x * (fderiv ℝ ψ x) v ∂volume =
      ∫ x in Ω, (fderiv ℝ ψ x) v • w x ∂volume := by
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx, mul_comm]
    · simp [indicator_of_notMem hx, hw_compl x hx]
  have hR_glob : ∫ x, ⟪Ω.indicator gw x, v⟫_ℝ * ψ x ∂volume =
      ∫ x in Ω, ⟪gw x, v⟫_ℝ * ψ x ∂volume := by
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  rw [hL_glob, hR_glob, heq_Ω]

/-- Every `C_c^1(Ω)` function has `HasWeakDirichletGrad p Ω φ (gradient φ)`. -/
theorem hasWeakDirichletGrad_of_contDiff {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    HasWeakDirichletGrad p Ω φ (gradient φ) := by
  have hcompl : ∀ x ∈ Ωᶜ, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφΩ h)
  have hmem_φ : MemLp φ (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict Ω
  have hmem_g : MemLp (gradient φ) (ENNReal.ofReal p) (volume.restrict Ω) := by
    have hcont : Continuous (gradient φ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
    exact (hcont.memLp_of_hasCompactSupport ((hφc.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  exact hasWeakDirichletGrad_iff.mpr
    ⟨hcompl, hmem_φ, hmem_g, fun ψ hψ hψc v ↦ contDiff_one_ibp hφ hφc hψ hψc v,
      fun _ ↦ φ, fun _ ↦ ⟨hφ, hφc, hφΩ⟩, by simp, by simp,
      fun _ _ _ ↦ Eventually.of_forall fun _ ↦ tendsto_const_nhds⟩

/-- Scalar multiplication preserves `HasWeakDirichletGrad` (with indicator gradient). -/
theorem HasWeakDirichletGrad.smul (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (c : ℝ) :
    HasWeakDirichletGrad p Ω (fun x ↦ c * w x) (Ω.indicator fun x ↦ c • gw x) := by
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hcompl, hlpw, hlpg, _, φSeq, hSeq, hφw, hφg, hqe⟩
  refine hasWeakDirichletGrad_of_approx hp hΩm (fun x hx ↦ by simp [hcompl x hx])
    (hlpw.const_mul c) (hlpg.const_smul c) (fun j x ↦ c * φSeq j x)
    (fun j ↦ ⟨contDiff_const.mul (hSeq j).1, (hSeq j).2.1.mul_left,
      (tsupport_mul_subset_right (f := fun _ ↦ c) (g := φSeq j)).trans (hSeq j).2.2⟩)
    ?_ ?_ (fun ν hνf hνd ↦ (hqe ν hνf hνd).mono fun _ hx ↦ hx.const_mul c)
  · have hrew : (fun j ↦ eLpNorm (fun x ↦ c * φSeq j x - c * w x) (ENNReal.ofReal p)
        (volume.restrict Ω)) = fun j ↦ ‖c‖ₑ * eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
          (volume.restrict Ω) := by
      ext j
      have : (fun x ↦ c * φSeq j x - c * w x) = c • (fun x ↦ φSeq j x - w x) := by
        ext x; simp [mul_sub]
      rw [this, eLpNorm_const_smul]
    rw [hrew]; simpa using ENNReal.Tendsto.const_mul hφw (Or.inr eNorm_ne_top)
  · have hrew : (fun j ↦ eLpNorm (fun x ↦ gradient (fun y ↦ c * φSeq j y) x - c • gw x)
        (ENNReal.ofReal p) (volume.restrict Ω)) =
      fun j ↦ ‖c‖ₑ * eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
        (volume.restrict Ω) := by
      ext j
      have hgrad : (fun x ↦ gradient (fun y ↦ c * φSeq j y) x - c • gw x) =
          c • (fun x ↦ gradient (φSeq j) x - gw x) := by
        ext x
        have hfd : fderiv ℝ (fun y ↦ c * φSeq j y) x = c • fderiv ℝ (φSeq j) x :=
          (((hSeq j).1.differentiable one_ne_zero x).hasFDerivAt.const_mul c).fderiv
        simp only [Pi.smul_apply, gradient, hfd, map_smul, smul_sub]
      rw [hgrad, eLpNorm_const_smul]
    rw [hrew]; simpa using ENNReal.Tendsto.const_mul hφg (Or.inr eNorm_ne_top)

/-- Addition preserves `HasWeakDirichletGrad` (with indicator gradient) for `1 ≤ p`. -/
theorem HasWeakDirichletGrad.add (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw₁ gw₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw₁ : HasWeakDirichletGrad p Ω w₁ gw₁) (hw₂ : HasWeakDirichletGrad p Ω w₂ gw₂) :
    HasWeakDirichletGrad p Ω (fun x ↦ w₁ x + w₂ x) (Ω.indicator fun x ↦ gw₁ x + gw₂ x) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  rcases hasWeakDirichletGrad_iff.mp hw₁ with ⟨hc₁, hw₁lp, hg₁lp, _, φ₁, hS₁, hφ₁w, hφ₁g, hqe₁⟩
  rcases hasWeakDirichletGrad_iff.mp hw₂ with ⟨hc₂, hw₂lp, hg₂lp, _, φ₂, hS₂, hφ₂w, hφ₂g, hqe₂⟩
  refine hasWeakDirichletGrad_of_approx hp hΩm (fun x hx ↦ by simp [hc₁ x hx, hc₂ x hx])
    (hw₁lp.add hw₂lp) (hg₁lp.add hg₂lp) (fun j x ↦ φ₁ j x + φ₂ j x)
    (fun j ↦ ⟨(hS₁ j).1.add (hS₂ j).1, (hS₁ j).2.1.add (hS₂ j).2.1,
      (tsupport_add (f := φ₁ j) (g := φ₂ j)).trans (union_subset (hS₁ j).2.2 (hS₂ j).2.2)⟩)
    ?_ ?_ (fun ν hνf hνd ↦ ((hqe₁ ν hνf hνd).and (hqe₂ ν hνf hνd)).mono
      fun _ ⟨hx₁, hx₂⟩ ↦ hx₁.add hx₂)
  · have hle : ∀ j, eLpNorm (fun x ↦ (φ₁ j x + φ₂ j x) - (w₁ x + w₂ x)) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤
      eLpNorm (fun x ↦ φ₁ j x - w₁ x) (ENNReal.ofReal p) (volume.restrict Ω) +
      eLpNorm (fun x ↦ φ₂ j x - w₂ x) (ENNReal.ofReal p) (volume.restrict Ω) := fun j ↦ by
      have hrew : (fun x ↦ (φ₁ j x + φ₂ j x) - (w₁ x + w₂ x)) =
          (fun x ↦ φ₁ j x - w₁ x) + (fun x ↦ φ₂ j x - w₂ x) := by ext x; simp; ring
      rw [hrew]
      exact eLpNorm_add_le hp1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hφ₁w.add hφ₂w) (fun _ ↦ zero_le) hle
  · have hle : ∀ j, eLpNorm (fun x ↦ gradient (fun y ↦ φ₁ j y + φ₂ j y) x - (gw₁ x + gw₂ x))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
      eLpNorm (fun x ↦ gradient (φ₁ j) x - gw₁ x) (ENNReal.ofReal p) (volume.restrict Ω) +
      eLpNorm (fun x ↦ gradient (φ₂ j) x - gw₂ x) (ENNReal.ofReal p) (volume.restrict Ω) :=
        fun j ↦ by
      have hrew : (fun x ↦ gradient (fun y ↦ φ₁ j y + φ₂ j y) x - (gw₁ x + gw₂ x)) =
          (fun x ↦ gradient (φ₁ j) x - gw₁ x) + (fun x ↦ gradient (φ₂ j) x - gw₂ x) := by
        ext x
        have hfd : fderiv ℝ (fun y ↦ φ₁ j y + φ₂ j y) x =
            fderiv ℝ (φ₁ j) x + fderiv ℝ (φ₂ j) x :=
          fderiv_add ((hS₁ j).1.differentiable one_ne_zero x)
            ((hS₂ j).1.differentiable one_ne_zero x)
        simp only [Pi.add_apply, gradient, hfd, map_add]
        abel_nf
      rw [hrew]
      exact eLpNorm_add_le hp1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hφ₁g.add hφ₂g) (fun _ ↦ zero_le) hle

/-- Composition with a `C¹` function `Φ : ℝ → ℝ` satisfying `Φ 0 = 0` and `|Φ'| ≤ L` preserves
`HasWeakDirichletGrad` (`1 ≤ p`, measurable `Ω`). -/
theorem HasWeakDirichletGrad.comp_contDiff (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : Φ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hΦ' : ∀ t, |deriv Φ t| ≤ L) :
    HasWeakDirichletGrad p Ω (fun x ↦ Φ (w x)) (Ω.indicator fun x ↦ deriv Φ (w x) • gw x) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hΦ_lip : ∀ a b : ℝ, |Φ a - Φ b| ≤ L * |a - b| := fun a b ↦ by
    have hlip := Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := univ)
      (fun x _ ↦ hΦ.differentiable one_ne_zero x) (C := Real.toNNReal L)
      (fun x _ ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal L hL, coe_nnNorm, Real.norm_eq_abs]
        exact hΦ' x) convex_univ
    have hd := hlip.dist_le_mul a (mem_univ a) b (mem_univ b)
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hd
  have hΦ_bound : ∀ t : ℝ, |Φ t| ≤ L * |t| := fun t ↦ by
    simpa [hΦ0] using hΦ_lip t 0
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hw_compl, hw_lp, hgw_lp, _, φSeq, hSeq, hφw, hφg, hqe⟩
  have hΦw_lp : MemLp (fun x ↦ Φ (w x)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hw_lp.norm.const_mul L).mono'
      (hΦ.continuous.comp_aestronglyMeasurable hw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hΦ_bound (w x))
  have hdΦgw_lp : MemLp (fun x ↦ deriv Φ (w x) • gw x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hgw_lp.norm.const_mul L).mono'
      (((hΦ.continuous_deriv le_rfl).comp_aestronglyMeasurable
        hw_lp.aestronglyMeasurable).smul hgw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hΦ' (w x)) (norm_nonneg _))
  have hmeas_tend : TendstoInMeasure (volume.restrict Ω) φSeq atTop w :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp0).ne' hφw
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  set ψSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x ↦ Φ (φSeq (ns k) x)
  have hψSeq_ok : ∀ k, ContDiff ℝ 1 (ψSeq k) ∧ HasCompactSupport (ψSeq k) ∧
      tsupport (ψSeq k) ⊆ Ω := fun k ↦ by
    have hcd : ContDiff ℝ 1 (ψSeq k) := hΦ.comp (hSeq (ns k)).1
    have hsupp : Function.support (ψSeq k) ⊆ Function.support (φSeq (ns k)) := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, ψSeq] at hx ⊢
      exact fun h0 ↦ hx (by rw [h0, hΦ0])
    exact ⟨hcd, (hSeq (ns k)).2.1.mono' (hsupp.trans subset_closure),
      (closure_mono hsupp).trans (hSeq (ns k)).2.2⟩
  have hψ_w : Tendsto (fun k ↦ eLpNorm (fun x ↦ ψSeq k x - Φ (w x)) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have hle : ∀ k, eLpNorm (fun x ↦ ψSeq k x - Φ (w x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal L * eLpNorm (fun x ↦ φSeq (ns k) x - w x) (ENNReal.ofReal p)
          (volume.restrict Ω) := fun k ↦ by
      have hm : AEStronglyMeasurable (fun x ↦ ψSeq k x - Φ (w x)) (volume.restrict Ω) :=
        ((hψSeq_ok k).1.continuous.aestronglyMeasurable.restrict).sub hΦw_lp.aestronglyMeasurable
      have h1 : ∀ x, ‖ψSeq k x - Φ (w x)‖ ≤ ‖(L • (fun y ↦ φSeq (ns k) y - w y)) x‖ := fun x ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
        exact hΦ_lip (φSeq (ns k) x) (w x)
      calc eLpNorm (fun x ↦ ψSeq k x - Φ (w x)) (ENNReal.ofReal p) (volume.restrict Ω)
          ≤ eLpNorm (L • (fun y ↦ φSeq (ns k) y - w y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
            eLpNorm_mono hm h1
        _ = ENNReal.ofReal L * eLpNorm (fun x ↦ φSeq (ns k) x - w x) (ENNReal.ofReal p)
            (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hL]
    have hlim : Tendsto (fun k ↦ ENNReal.ofReal L * eLpNorm (fun x ↦ φSeq (ns k) x - w x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        ENNReal.Tendsto.const_mul (hφw.comp hns_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle
  have hψ_g : Tendsto (fun k ↦ eLpNorm (fun x ↦ gradient (ψSeq k) x - deriv Φ (w x) • gw x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
    have hgrad_eq : ∀ k x, gradient (ψSeq k) x =
        deriv Φ (φSeq (ns k) x) • gradient (φSeq (ns k)) x := fun k x ↦ by
      have hfd : fderiv ℝ (ψSeq k) x =
          deriv Φ (φSeq (ns k) x) • fderiv ℝ (φSeq (ns k)) x :=
        ((hΦ.differentiable one_ne_zero _).hasDerivAt.comp_hasFDerivAt x
          ((hSeq (ns k)).1.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [gradient, hfd, map_smul, ← gradient]
    have hterm1 : Tendsto (fun k ↦ eLpNorm (fun x ↦ deriv Φ (φSeq (ns k) x) •
        (gradient (φSeq (ns k)) x - gw x)) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have hle : ∀ k, eLpNorm (fun x ↦ deriv Φ (φSeq (ns k) x) •
          (gradient (φSeq (ns k)) x - gw x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
          ENNReal.ofReal L * eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - gw x)
            (ENNReal.ofReal p) (volume.restrict Ω) := fun k ↦ by
        have hm : AEStronglyMeasurable (fun x ↦ deriv Φ (φSeq (ns k) x) •
            (gradient (φSeq (ns k)) x - gw x)) (volume.restrict Ω) :=
          (((hΦ.continuous_deriv le_rfl).comp
            (hSeq (ns k)).1.continuous).aestronglyMeasurable.restrict).smul
              ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
                ((hSeq (ns k)).1.continuous_fderiv one_ne_zero)).aestronglyMeasurable.restrict).sub
                  hgw_lp.aestronglyMeasurable)
        calc _ ≤ eLpNorm (L • (fun y ↦ gradient (φSeq (ns k)) y - gw y)) (ENNReal.ofReal p)
              (volume.restrict Ω) := eLpNorm_mono hm fun x ↦ by
                simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
                exact mul_le_mul_of_nonneg_right (hΦ' _) (norm_nonneg _)
          _ = ENNReal.ofReal L * eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - gw x)
              (ENNReal.ofReal p) (volume.restrict Ω) := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hL]
      have hlim : Tendsto (fun k ↦ ENNReal.ofReal L *
          eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - gw x)
          (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
        simpa [mul_zero] using
          ENNReal.Tendsto.const_mul (hφg.comp hns_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle
    have hterm2 : Tendsto (fun k ↦ eLpNorm (fun x ↦ (deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) •
        gw x) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
      have hm_t2 : ∀ k, AEStronglyMeasurable (fun x ↦ (deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) •
          gw x) (volume.restrict Ω) := fun k ↦
        ((((hΦ.continuous_deriv le_rfl).comp
          (hSeq (ns k)).1.continuous).aestronglyMeasurable.restrict).sub
            ((hΦ.continuous_deriv le_rfl).comp_aestronglyMeasurable
              hw_lp.aestronglyMeasurable)).smul hgw_lp.aestronglyMeasurable
      have hdom_lt : ∫⁻ x in Ω, (ENNReal.ofReal (2 * L) * ‖gw x‖ₑ) ^ p ∂volume ≠ ⊤ := by
        have h2L : (ENNReal.ofReal (2 * L)) ^ p ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
        have hgw_fin : ∫⁻ x in Ω, ‖gw x‖ₑ ^ p ∂volume < ⊤ := by
          have := hgw_lp.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top hgw_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at this
          have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le this.ne
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
        have hrew : (fun x ↦ (ENNReal.ofReal (2 * L) * ‖gw x‖ₑ) ^ p) =
            fun x ↦ ENNReal.ofReal (2 * L) ^ p * ‖gw x‖ₑ ^ p := by
          ext x; exact ENNReal.mul_rpow_of_nonneg _ _ hp0.le
        rw [hrew, lintegral_const_mul' _ _ h2L]
        exact ENNReal.mul_ne_top h2L hgw_fin.ne
      have hlint : Tendsto (fun k ↦ ∫⁻ x in Ω,
          ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ ^ p ∂volume) atTop (𝓝 0) := by
        simpa using tendsto_lintegral_of_dominated_convergence'
          (F := fun k x ↦ ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ ^ p)
          (f := fun _ ↦ (0 : ℝ≥0∞))
          (bound := fun x ↦ (ENNReal.ofReal (2 * L) * ‖gw x‖ₑ) ^ p)
          (fun k ↦ (hm_t2 k).eNorm.pow_const p)
          (fun k ↦ Eventually.of_forall fun x ↦ by
            dsimp only
            gcongr
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs]
            gcongr
            exact (abs_sub _ _).trans (by linarith [hΦ' (φSeq (ns k) x), hΦ' (w x)]))
          hdom_lt
          (hns_ae.mono fun x hx ↦ by
            have h1 : Tendsto (fun k ↦ deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) atTop (𝓝 0) := by
              simpa [sub_self] using
                (((hΦ.continuous_deriv le_rfl).tendsto (w x)).comp hx).sub
                  (tendsto_const_nhds (x := deriv Φ (w x)))
            have h2 : Tendsto (fun k ↦ ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ)
                atTop (𝓝 0) := by
              simpa using (h1.smul (tendsto_const_nhds (x := gw x))).eNorm
            have h3 : Tendsto (fun k ↦
                ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ ^ p) atTop
                (𝓝 ((0 : ℝ≥0∞) ^ p)) :=
              (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp h2
            simpa [ENNReal.zero_rpow_of_pos hp0] using h3)
      have hrew : (fun k ↦ eLpNorm (fun x ↦ (deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x)
          (ENNReal.ofReal p) (volume.restrict Ω)) =
          fun k ↦ (∫⁻ x in Ω,
            ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        ext k
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top (hm_t2 k), ENNReal.toReal_ofReal hp0.le]
      rw [hrew]
      have hpow : Tendsto (fun k ↦ (∫⁻ x in Ω,
          ‖(deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x‖ₑ ^ p ∂volume) ^ (1 / p)) atTop
          (𝓝 ((0 : ℝ≥0∞) ^ (1 / p))) :=
        (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hlint
      rwa [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] at hpow
    have hle : ∀ k, eLpNorm (fun x ↦ gradient (ψSeq k) x - deriv Φ (w x) • gw x)
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        eLpNorm (fun x ↦ deriv Φ (φSeq (ns k) x) • (gradient (φSeq (ns k)) x - gw x))
          (ENNReal.ofReal p) (volume.restrict Ω) +
        eLpNorm (fun x ↦ (deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x)
          (ENNReal.ofReal p) (volume.restrict Ω) := fun k ↦ by
      have hsplit : (fun x ↦ gradient (ψSeq k) x - deriv Φ (w x) • gw x) =
          (fun x ↦ deriv Φ (φSeq (ns k) x) • (gradient (φSeq (ns k)) x - gw x)) +
          (fun x ↦ (deriv Φ (φSeq (ns k) x) - deriv Φ (w x)) • gw x) := by
        ext x; simp only [Pi.add_apply, hgrad_eq k x, smul_sub, sub_smul]; abel_nf
      rw [hsplit]
      exact eLpNorm_add_le hp1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) hle
  refine hasWeakDirichletGrad_of_approx hp hΩm (fun x hx ↦ by simp [hw_compl x hx, hΦ0])
    hΦw_lp hdΦgw_lp ψSeq hψSeq_ok hψ_w hψ_g fun ν hνf hνd ↦ ?_
  filter_upwards [hqe ν hνf hνd] with x hx
  exact (hΦ.continuous.tendsto (w x)).comp (hx.comp hns_mono.tendsto_atTop)

private lemma mul_contDiff_approx (hp : 1 ≤ p)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw_lp : MemLp w (ENNReal.ofReal p) (volume.restrict Ω))
    (hgw_lp : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω))
    {φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hSeq : ∀ j, ContDiff ℝ 1 (φSeq j))
    (hφw : Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hφg : Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hη0 : ∀ x, |η x| ≤ M₀) (hη1 : ∀ x, ‖gradient η x‖ ≤ M₁) :
    MemLp (fun x ↦ η x * w x) (ENNReal.ofReal p) (volume.restrict Ω) ∧
    MemLp (fun x ↦ η x • gw x + w x • gradient η x) (ENNReal.ofReal p) (volume.restrict Ω) ∧
    Tendsto (fun j ↦ eLpNorm (fun x ↦ η x * φSeq j x - η x * w x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (fun y ↦ η y * φSeq j y) x -
      (η x • gw x + w x • gradient η x)) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  have hηw_lp : MemLp (fun x ↦ η x * w x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hw_lp.norm.const_mul M₀).mono'
      (hη.continuous.aestronglyMeasurable.restrict.mul hw_lp.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hη0 x) (abs_nonneg _))
  have hηg_lp : MemLp (fun x ↦ η x • gw x + w x • gradient η x) (ENNReal.ofReal p)
      (volume.restrict Ω) := by
    have h1 : MemLp (fun x ↦ η x • gw x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hgw_lp.norm.const_mul M₀).mono'
        (hη.continuous.aestronglyMeasurable.restrict.smul hgw_lp.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hη0 x) (norm_nonneg _))
    have h2 : MemLp (fun x ↦ w x • gradient η x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      (hw_lp.norm.const_mul M₁).mono'
        (hw_lp.aestronglyMeasurable.smul hgη_cont.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hη1 x) (abs_nonneg _))
    exact h1.add h2
  refine ⟨hηw_lp, hηg_lp, ?_, ?_⟩
  · have hle : ∀ j, eLpNorm (fun x ↦ η x * φSeq j x - η x * w x) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
          (volume.restrict Ω) := fun j ↦ by
      have hm : AEStronglyMeasurable (fun x ↦ η x * φSeq j x - η x * w x) (volume.restrict Ω) :=
        ((hη.continuous.mul (hSeq j).continuous).aestronglyMeasurable.restrict).sub
          hηw_lp.aestronglyMeasurable
      calc _ ≤ eLpNorm (M₀ • (fun y ↦ φSeq j y - w y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
            eLpNorm_mono hm fun x ↦ by
              simp only [Pi.smul_apply, ← mul_sub, Real.norm_eq_abs, abs_mul, norm_smul,
                abs_of_nonneg hM₀]
              exact mul_le_mul_of_nonneg_right (hη0 x) (abs_nonneg _)
        _ = _ := by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM₀]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using ENNReal.Tendsto.const_mul hφw (Or.inr ENNReal.ofReal_ne_top))
      (fun _ ↦ zero_le) hle
  · have hgrad_mul : ∀ j x, gradient (fun y ↦ η y * φSeq j y) x =
        η x • gradient (φSeq j) x + φSeq j x • gradient η x := fun j x ↦ by
      have hfd : fderiv ℝ (fun y ↦ η y * φSeq j y) x =
          η x • fderiv ℝ (φSeq j) x + φSeq j x • fderiv ℝ η x :=
        ((hη.differentiable one_ne_zero x).hasFDerivAt.mul
          ((hSeq j).differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [gradient, hfd, map_add, map_smul, map_smul, ← gradient, ← gradient]
    have hle : ∀ j, eLpNorm (fun x ↦ gradient (fun y ↦ η y * φSeq j y) x -
        (η x • gw x + w x • gradient η x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal M₀ * eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
          (volume.restrict Ω) +
        ENNReal.ofReal M₁ * eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
          (volume.restrict Ω) := fun j ↦ by
      have hsplit : (fun x ↦ gradient (fun y ↦ η y * φSeq j y) x -
            (η x • gw x + w x • gradient η x)) =
          (fun x ↦ η x • (gradient (φSeq j) x - gw x)) +
          (fun x ↦ (φSeq j x - w x) • gradient η x) := by
        ext x; simp only [Pi.add_apply, hgrad_mul j x, smul_sub, sub_smul]; abel_nf
      rw [hsplit]
      have hm1 : AEStronglyMeasurable (fun x ↦ η x • (gradient (φSeq j) x - gw x))
          (volume.restrict Ω) :=
        hη.continuous.aestronglyMeasurable.restrict.smul
          ((((InnerProductSpace.toDual ℝ _).symm.continuous.comp
            ((hSeq j).continuous_fderiv one_ne_zero)).aestronglyMeasurable.restrict).sub
              hgw_lp.aestronglyMeasurable)
      have hm2 : AEStronglyMeasurable (fun x ↦ (φSeq j x - w x) • gradient η x)
          (volume.restrict Ω) :=
        (((hSeq j).continuous.aestronglyMeasurable.restrict).sub hw_lp.aestronglyMeasurable).smul
          hgη_cont.aestronglyMeasurable.restrict
      refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
      · calc _ ≤ eLpNorm (M₀ • (fun y ↦ gradient (φSeq j) y - gw y)) (ENNReal.ofReal p)
              (volume.restrict Ω) := eLpNorm_mono hm1 fun x ↦ by
                simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₀]
                exact mul_le_mul_of_nonneg_right (hη0 x) (norm_nonneg _)
          _ = _ := by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM₀]
      · calc _ ≤ eLpNorm (M₁ • (fun y ↦ φSeq j y - w y)) (ENNReal.ofReal p)
              (volume.restrict Ω) := eLpNorm_mono hm2 fun x ↦ by
                simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₁]
                rw [mul_comm |φSeq j x - w x|]
                exact mul_le_mul_of_nonneg_right (hη1 x) (abs_nonneg _)
          _ = _ := by rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM₁]
    have hsum : Tendsto (fun j ↦ ENNReal.ofReal M₀ * eLpNorm (fun x ↦ gradient (φSeq j) x - gw x)
        (ENNReal.ofReal p) (volume.restrict Ω) +
        ENNReal.ofReal M₁ * eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
          (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul hφg (Or.inr ENNReal.ofReal_ne_top)).add
          (ENNReal.Tendsto.const_mul hφw (Or.inr ENNReal.ofReal_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le) hle

/-- Multiplication by a globally bounded `C¹` function with bounded gradient preserves
`HasWeakDirichletGrad` (even when `tsupport η` is NOT contained in `Ω`). -/
theorem HasWeakDirichletGrad.mul_contDiff (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hη0 : ∀ x, |η x| ≤ M₀) (hη1 : ∀ x, ‖gradient η x‖ ≤ M₁) :
    HasWeakDirichletGrad p Ω (fun x ↦ η x * w x)
      (Ω.indicator fun x ↦ η x • gw x + w x • gradient η x) := by
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hw_compl, hw_lp, hgw_lp, _, φSeq, hSeq, hφw, hφg, hqe⟩
  obtain ⟨hηw_lp, hηg_lp, htw, htg⟩ := mul_contDiff_approx hp hw_lp hgw_lp (fun j ↦ (hSeq j).1)
    hφw hφg hη hM₀ hM₁ hη0 hη1
  exact hasWeakDirichletGrad_of_approx hp hΩm (fun x hx ↦ by simp [hw_compl x hx])
    hηw_lp hηg_lp (fun j x ↦ η x * φSeq j x)
    (fun j ↦ ⟨hη.mul (hSeq j).1, (hSeq j).2.1.mul_left,
      (tsupport_mul_subset_right (f := η) (g := φSeq j)).trans (hSeq j).2.2⟩)
    htw htg (fun ν hνf hνd ↦ (hqe ν hνf hνd).mono fun x hx ↦ hx.const_mul (η x))

/-- Localized `C¹` composition `x ↦ η x * Φ (w x)` without requiring `Φ 0 = 0`, provided
`η ∈ C_c^1(Ω)` and `|Φ'| ≤ L`. -/
theorem HasWeakDirichletGrad.mul_comp_contDiff_of_tsupport (hp : 1 ≤ p) (hΩm : MeasurableSet Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηΩ : tsupport η ⊆ Ω)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {L : ℝ} (hL : 0 ≤ L) (hΦ' : ∀ t, |deriv Φ t| ≤ L) :
    HasWeakDirichletGrad p Ω (fun x ↦ η x * Φ (w x))
      (Ω.indicator fun x ↦ η x • (deriv Φ (w x) • gw x) + Φ (w x) • gradient η x) := by
  obtain ⟨M₀, hM₀_le⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  obtain ⟨M₁, hM₁_le⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
  set Ψ : ℝ → ℝ := fun t ↦ Φ t - Φ 0
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.sub contDiff_const
  have hΨ0 : Ψ 0 = 0 := sub_self _
  have hΨ'_eq : ∀ t, deriv Ψ t = deriv Φ t := fun t ↦ by
    have := ((hΦ.differentiable one_ne_zero t).hasDerivAt.sub_const (Φ 0)).deriv
    exact this
  have h1 := hw.comp_contDiff hp hΩm hΨ hΨ0 hL (fun t ↦ by rw [hΨ'_eq t]; exact hΦ' t)
  have h2 := h1.mul_contDiff hp hΩm hη (le_max_right M₀ 0) (le_max_right M₁ 0)
    (fun x ↦ (hM₀_le x).trans (le_max_left M₀ 0))
    (fun x ↦ (hM₁_le x).trans (le_max_left M₁ 0))
  have h3 := (hasWeakDirichletGrad_of_contDiff (p := p) hη hηc hηΩ).smul hp hΩm (Φ 0)
  have h4 := h2.add hp hΩm h3
  have hval : (fun x ↦ η x * Ψ (w x) + Φ 0 * η x) = fun x ↦ η x * Φ (w x) := by
    ext x; dsimp only [Ψ]; ring
  have hgrad : (Ω.indicator fun x ↦
        (Ω.indicator fun x ↦ η x • Ω.indicator (fun x ↦ deriv Ψ (w x) • gw x) x +
          Ψ (w x) • gradient η x) x +
        (Ω.indicator fun x ↦ Φ 0 • gradient η x) x) =
      (Ω.indicator fun x ↦ η x • (deriv Φ (w x) • gw x) + Φ (w x) • gradient η x) := by
    ext x
    by_cases hx : x ∈ Ω
    · simp only [indicator_of_mem hx, hΨ'_eq, Ψ]
      rw [sub_smul, add_assoc, sub_add_cancel]
    · simp [indicator_of_notMem hx]
  rwa [hval, hgrad] at h4

/-- Bridge from `HasWeakDirichletGrad p Ω w gw` to `TauCeti.W1p volume U (ENNReal.ofReal p)` on
any open subset `U ⊆ Ω`. -/
theorem HasWeakDirichletGrad.exists_w1p (hp : 1 ≤ p)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw)
    (U : Opens (EuclideanSpace ℝ (Fin N))) (hUΩ : (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ Ω) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ∃ W : TauCeti.W1p volume U (ENNReal.ofReal p),
      TauCeti.W1p.value W =ᵐ[volume.restrict (U : Set _)] w ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (U : Set _)] gw := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨_, hw_lp, hgw_lp, hibp, _⟩
  have hwU : MemLp w (ENNReal.ofReal p) (volume.restrict (U : Set _)) :=
    hw_lp.mono_measure (Measure.restrict_mono hUΩ le_rfl)
  have hgwU : MemLp gw (ENNReal.ofReal p) (volume.restrict (U : Set _)) :=
    hgw_lp.mono_measure (Measure.restrict_mono hUΩ le_rfl)
  set D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun x ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (gw x)
  have hDU : MemLp D (ENNReal.ofReal p) (volume.restrict (U : Set _)) :=
    hgwU.of_le ((InnerProductSpace.toDual ℝ _).continuous.comp_aestronglyMeasurable
      hgwU.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp [D])
  have hweak : TauCeti.HasWeakFDerivOn volume U w D := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, locallyIntegrableOn_of_locallyIntegrable_restrict
      (hwU.locallyIntegrable hp1), ?_, fun φ ↦ ?_⟩
    · have hDv : MemLp (fun x ↦ D x v) (ENNReal.ofReal p) (volume.restrict (U : Set _)) :=
        (hgwU.norm.const_mul ‖v‖).mono'
          (hgwU.aestronglyMeasurable.inner aestronglyMeasurable_const)
          (Eventually.of_forall fun x ↦ by
            simp only [D, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm (gw x) v).trans (by rw [mul_comm]))
      exact locallyIntegrableOn_of_locallyIntegrable_restrict (hDv.locallyIntegrable hp1)
    · have hld : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x v =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x v := fun x ↦
        ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v).lineDeriv
      have h1 := hibp (φ : EuclideanSpace ℝ (Fin N) → ℝ) (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport v
      simpa only [hld, smul_eq_mul, mul_comm, D, InnerProductSpace.toDual_apply_apply] using h1
  obtain ⟨W, hWv, hWg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hwU hDU hweak
  refine ⟨W, hWv, hWg.mono fun x hx ↦ ?_⟩
  simpa [D] using hx

/-- The weak gradient of any `HasWeakDirichletGrad p Ω w gw` vanishes a.e. on every real level
set `{w = c}` (`1 ≤ p`, open `Ω`). -/
theorem HasWeakDirichletGrad.gradient_ae_eq_zero_on_level_set (hp : 1 ≤ p) (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) (c : ℝ) :
    ∀ᵐ x ∂(volume.restrict Ω), w x = c → gw x = 0 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let U : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Ω, hΩ⟩
  obtain ⟨W, hWv, hWg⟩ := hw.exists_w1p hp U subset_rfl
  filter_upwards [hWv, hWg,
    TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofReal_ne_top W c] with x hv hg hlev hwc
  rw [← hg]
  exact hlev (hv.trans hwc)

end WeakDirichletGrad

/-! ### 3. Uniform Scale-Invariant Ball Sobolev Inequality (`1 < p ≤ N`) -/

section BallSobolev

/-- Unified Sobolev integrability gain `κ(N, p) = 2 N / (2 N - p) ∈ (1, 2]` valid simultaneously
for all `1 < p ≤ N` (both subcritical `p < N` and borderline `p = N`). -/
def sobolevGain (N : ℕ) (p : ℝ) : ℝ := (2 * (N : ℝ)) / (2 * (N : ℝ) - p)

/-- Definitional unfolding of `sobolevGain`. -/
theorem sobolevGain_def (N : ℕ) (p : ℝ) :
    sobolevGain N p = (2 * (N : ℝ)) / (2 * (N : ℝ) - p) := by
  rfl

/-- For `N ≠ 0` and `1 < p ≤ N`, the unified Sobolev gain `sobolevGain N p` is strictly greater
than `1`. -/
theorem one_lt_sobolevGain {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    1 < sobolevGain N p := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hden : 0 < 2 * (N : ℝ) - p := by linarith
  rw [sobolevGain, one_lt_div hden]; linarith

/-- For `N ≠ 0` and `p ≤ N`, the unified Sobolev gain `sobolevGain N p` is at most `2`. -/
theorem sobolevGain_le_two {N : ℕ} [NeZero N] {p : ℝ} (hpN : p ≤ (N : ℝ)) :
    sobolevGain N p ≤ 2 := by
  have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hden : 0 < 2 * (N : ℝ) - p := by linarith
  rw [sobolevGain, div_le_iff₀ hden]; linarith

/-- Base ball Sobolev inequality for any `w, gw` approximated in `L^p(Ω)` by `C_c^1(Ω)` functions
whose topological supports lie inside `Metric.ball x₀ r` (even when `Metric.ball x₀ r ⊄ Ω`). -/
theorem exists_sobolev_ball_const (N : ℕ) [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet Ω →
        ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
          ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
            {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
        (∀ x ∈ Ωᶜ, w x = 0) →
        MemLp w (ENNReal.ofReal p) (volume.restrict Ω) →
        MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) →
        (∃ φSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
          (∀ j, ContDiff ℝ 1 (φSeq j) ∧ HasCompactSupport (φSeq j) ∧
            tsupport (φSeq j) ⊆ Ω ∧ tsupport (φSeq j) ⊆ Metric.ball x₀ r) ∧
          Tendsto (fun j ↦ eLpNorm (fun x ↦ φSeq j x - w x) (ENNReal.ofReal p)
            (volume.restrict Ω)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (φSeq j) x - gw x) (ENNReal.ofReal p)
            (volume.restrict Ω)) atTop (𝓝 0)) →
        (⨍⁻ x in Metric.ball x₀ r, ‖w x‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
            (1 / (sobolevGain N p * p)) ≤
          ENNReal.ofReal (C * r) *
            (⨍⁻ x in Metric.ball x₀ r, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hκ1 : 1 < sobolevGain N p := one_lt_sobolevGain hp1 hpN
  have hκ0 : 0 < sobolevGain N p := zero_lt_one.trans hκ1
  set q : ℝ := sobolevGain N p * p
  have hq0 : 0 < q := mul_pos hκ0 hp0
  have hpq : p ≤ q := le_mul_of_one_le_left hp0.le hκ1.le
  set δ : ℝ := (2 * (N : ℝ))⁻¹
  have hδ_eq : p⁻¹ - q⁻¹ = δ := by
    have hden : 2 * (N : ℝ) - p ≠ 0 := by linarith
    dsimp only [q, sobolevGain, δ]
    field_simp
    ring
  have hδn : δ < (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    dsimp only [δ]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hN_pos⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, hN_pos⟩) h
      simp at h0⟩⟩
  set volU : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hvolU_pos : 0 < volU := volume_real_unitBall_pos
  set C₀ : ℝ := (N : ℝ)⁻¹ * volU ^ (-(N : ℝ)⁻¹) *
      ((1 - δ) / ((N : ℝ)⁻¹ - δ)) ^ (1 - δ)
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 < (N : ℝ)⁻¹ - δ := by
      simpa [finrank_euclideanSpace_fin] using sub_pos.mpr hδn
    have h2 : 0 < 1 - δ := by
      dsimp only [δ]
      have : (2 * (N : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by linarith)
      linarith
    dsimp only [C₀]
    positivity
  set C : ℝ := C₀ * volU ^ ((N : ℝ)⁻¹)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {Ω} hΩm {x₀} {r} hr {w} {gw} hw_compl hw_lp hgw_lp happrox ↦ ?_⟩
  rcases happrox with ⟨φSeq, hSeq, hφw, hφg⟩
  set B := Metric.ball x₀ r
  have hBm : MeasurableSet B := measurableSet_ball
  have hBpos : volume B ≠ 0 := (Metric.measure_ball_pos volume x₀ hr).ne'
  have hBtop : volume B ≠ ⊤ := measure_ball_lt_top.ne
  let pNN : ℝ≥0 := ⟨p, hp0.le⟩
  let qNN : ℝ≥0 := ⟨q, hq0.le⟩
  have hpNN0 : (pNN : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hp0.ne')
  have hqNN0 : (qNN : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hq0.ne')
  have hstep : ∀ j, eLpNorm (φSeq j) (qNN : ℝ≥0∞) (volume.restrict B) ≤
      ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
        eLpNorm (gradient (φSeq j)) (pNN : ℝ≥0∞) (volume.restrict B) := fun j ↦ by
    have hsob := TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := volume)
      (hSeq j).1 (hSeq j).2.1 (hSeq j).2.2.2 (p := pNN) (q := qNN)
      (by exact_mod_cast hp1.le) (by exact_mod_cast hpq) hδ_eq hδn
    simp only [finrank_euclideanSpace_fin] at hsob
    have hL_eq : eLpNorm (φSeq j) (qNN : ℝ≥0∞) (volume.restrict B) =
        eLpNorm (φSeq j) (qNN : ℝ≥0∞) volume := by
      have hsub : Function.support (φSeq j) ⊆ B := (subset_tsupport _).trans (hSeq j).2.2.2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqNN0 ENNReal.coe_ne_top
          (hSeq j).1.continuous.aestronglyMeasurable.restrict,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hqNN0 ENNReal.coe_ne_top
          (hSeq j).1.continuous.aestronglyMeasurable]
      congr 1
      rw [setLIntegral_eq_of_support_subset]
      intro x hx
      refine hsub fun h0 ↦ hx ?_
      dsimp only
      rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by rw [ENNReal.coe_toReal]; exact hq0)]
    have hR_eq : eLpNorm (fderiv ℝ (φSeq j)) (pNN : ℝ≥0∞) volume =
        eLpNorm (gradient (φSeq j)) (pNN : ℝ≥0∞) (volume.restrict B) := by
      have hsub : Function.support (fderiv ℝ (φSeq j)) ⊆ B :=
        (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans (hSeq j).2.2.2)
      have hfm : AEStronglyMeasurable (fderiv ℝ (φSeq j)) volume :=
        ((hSeq j).1.continuous_fderiv one_ne_zero).aestronglyMeasurable
      have hgm : AEStronglyMeasurable (gradient (φSeq j)) (volume.restrict B) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hSeq j).1.continuous_fderiv one_ne_zero)).aestronglyMeasurable.restrict
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpNN0 ENNReal.coe_ne_top hfm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hpNN0 ENNReal.coe_ne_top hgm]
      congr 1
      calc ∫⁻ x, ‖fderiv ℝ (φSeq j) x‖ₑ ^ (pNN : ℝ≥0∞).toReal ∂volume
          = ∫⁻ x in B, ‖fderiv ℝ (φSeq j) x‖ₑ ^ (pNN : ℝ≥0∞).toReal ∂volume := by
              symm
              apply setLIntegral_eq_of_support_subset
              intro x hx
              refine hsub fun h0 ↦ hx ?_
              dsimp only
              rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos (by rw [ENNReal.coe_toReal]; exact hp0)]
        _ = ∫⁻ x in B, ‖gradient (φSeq j) x‖ₑ ^ (pNN : ℝ≥0∞).toReal ∂volume :=
              setLIntegral_congr_fun hBm fun x _ ↦ by
                rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]
    rw [hL_eq, ← hR_eq]
    exact hsob
  have hmeas_tend : TendstoInMeasure (volume.restrict Ω) φSeq atTop w :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr hp0).ne' hφw
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tend.exists_seq_tendsto_ae
  have hns_ae_glob : ∀ᵐ x ∂volume, Tendsto (fun k ↦ φSeq (ns k) x) atTop (𝓝 (w x)) := by
    have hnull : volume ({x | ¬ Tendsto (fun k ↦ φSeq (ns k) x) atTop (𝓝 (w x))} ∩ Ω) = 0 :=
      Measure.restrict_apply' hΩm ▸ ae_iff.mp hns_ae
    refine ae_iff.mpr (measure_mono_null (t := {x | ¬ Tendsto (fun k ↦ φSeq (ns k) x) atTop
      (𝓝 (w x))} ∩ Ω) (fun x hx ↦ ⟨hx, by_contra fun hxΩ ↦ hx ?_⟩) hnull)
    have h0 : ∀ k, φSeq (ns k) x = 0 := fun k ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ ((hSeq (ns k)).2.2.1 h)
    simp [h0, hw_compl x hxΩ]
  have hind_m_glob : AEStronglyMeasurable (Ω.indicator gw) volume :=
    (aestronglyMeasurable_indicator_iff hΩm).mpr hgw_lp.aestronglyMeasurable
  have hind_m : AEStronglyMeasurable (Ω.indicator gw) (volume.restrict B) :=
    hind_m_glob.mono_measure Measure.restrict_le_self
  have hφg_B : Tendsto (fun k ↦ eLpNorm (gradient (φSeq (ns k))) (pNN : ℝ≥0∞) (volume.restrict B))
      atTop (𝓝 (eLpNorm (Ω.indicator gw) (pNN : ℝ≥0∞) (volume.restrict B))) := by
    have hp_coe : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
      rw [ENNReal.ofReal_eq_coe_nnreal hp0.le]; rfl
    rw [hp_coe]
    have hdiff : Tendsto (fun k ↦ eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x)
        (ENNReal.ofReal p) (volume.restrict B)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hφg.comp hns_mono.tendsto_atTop) (fun _ ↦ zero_le) fun k ↦ ?_
      have hsupp : Function.support (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) ⊆ Ω := by
        intro x hx; by_contra hxΩ
        apply hx
        have hfd : fderiv ℝ (φSeq (ns k)) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦
            hxΩ ((hSeq (ns k)).2.2.1 (tsupport_fderiv_subset ℝ h))
        simp [gradient, hfd, indicator_of_notMem hxΩ]
      have hgm : AEStronglyMeasurable (gradient (φSeq (ns k))) volume :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((hSeq (ns k)).1.continuous_fderiv one_ne_zero)).aestronglyMeasurable
      have hdm : AEStronglyMeasurable
          (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) volume :=
        hgm.sub hind_m_glob
      have heq_Ω : eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) (ENNReal.ofReal p)
          (volume.restrict B) ≤
          eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) (ENNReal.ofReal p)
            (volume.restrict Ω) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top hdm.restrict,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
            ENNReal.ofReal_ne_top hdm.restrict, ENNReal.toReal_ofReal hp0.le]
        refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp0.le)
        calc ∫⁻ x in B, ‖gradient (φSeq (ns k)) x - Ω.indicator gw x‖ₑ ^ p ∂volume
            ≤ ∫⁻ x, ‖gradient (φSeq (ns k)) x - Ω.indicator gw x‖ₑ ^ p ∂volume :=
                setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in Ω, ‖gradient (φSeq (ns k)) x - Ω.indicator gw x‖ₑ ^ p ∂volume := by
                symm; apply setLIntegral_eq_of_support_subset
                intro x hx; refine hsupp fun h0 ↦ hx ?_
                simp [h0, ENNReal.zero_rpow_of_pos hp0]
      exact heq_Ω.trans_eq (eLpNorm_congr_ae
        ((indicator_ae_eq_restrict (f := gw) hΩm.nullMeasurableSet).mono fun x hx ↦ by simp [hx]))
    have hp1' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp1.le
    have hup : ∀ k, eLpNorm (gradient (φSeq (ns k))) (ENNReal.ofReal p) (volume.restrict B) ≤
        eLpNorm (Ω.indicator gw) (ENNReal.ofReal p) (volume.restrict B) +
        eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) (ENNReal.ofReal p)
          (volume.restrict B) := fun k ↦ by
      have hrew : gradient (φSeq (ns k)) =
          Ω.indicator gw + fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x := by
        ext x; simp
      conv_lhs => rw [hrew]
      exact eLpNorm_add_le hp1'
    have hlo : ∀ k, eLpNorm (Ω.indicator gw) (ENNReal.ofReal p) (volume.restrict B) ≤
        eLpNorm (gradient (φSeq (ns k))) (ENNReal.ofReal p) (volume.restrict B) +
        eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) (ENNReal.ofReal p)
          (volume.restrict B) := fun k ↦ by
      have hrew : Ω.indicator gw =
          gradient (φSeq (ns k)) + -(fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x) := by
        ext x; simp
      conv_lhs => rw [hrew]
      simpa [eLpNorm_neg] using
        (eLpNorm_add_le (f := gradient (φSeq (ns k)))
          (g := -(fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x)) hp1')
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · set δ₀ := eLpNorm (Ω.indicator gw) (ENNReal.ofReal p) (volume.restrict B) - a
      have hδ₀ : 0 < δ₀ := tsub_pos_of_lt ha
      filter_upwards [(tendsto_order.mp hdiff).2 δ₀ hδ₀] with k hk
      by_contra hle'
      push Not at hle'
      have := (hlo k).trans_lt (ENNReal.add_lt_add_of_le_of_lt
        (hle'.trans_lt (ha.trans_le le_top)).ne hle' hk)
      rw [add_tsub_cancel_of_le ha.le] at this
      exact lt_irrefl _ this
    · have hsum_tend : Tendsto (fun k ↦ eLpNorm (Ω.indicator gw) (ENNReal.ofReal p)
          (volume.restrict B) + eLpNorm (fun x ↦ gradient (φSeq (ns k)) x - Ω.indicator gw x)
          (ENNReal.ofReal p) (volume.restrict B)) atTop
          (𝓝 (eLpNorm (Ω.indicator gw) (ENNReal.ofReal p) (volume.restrict B))) := by
        simpa using tendsto_const_nhds.add hdiff
      filter_upwards [(tendsto_order.mp hsum_tend).2 b hb] with k hk
      exact (hup k).trans_lt hk
  have hfatou : (∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume) ^ (1 / q) ≤
      ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
        (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    have hlim_rhs : Tendsto (fun k ↦ ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
        eLpNorm (gradient (φSeq (ns k))) (pNN : ℝ≥0∞) (volume.restrict B)) atTop
        (𝓝 (ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
          eLpNorm (Ω.indicator gw) (pNN : ℝ≥0∞) (volume.restrict B))) :=
      ENNReal.Tendsto.const_mul hφg_B (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by
          have := sub_pos.mpr hδn; rw [finrank_euclideanSpace_fin] at this; exact this.le) hBtop)))
    have hliminf_le : liminf (fun k ↦ eLpNorm (φSeq (ns k)) (qNN : ℝ≥0∞) (volume.restrict B))
        atTop ≤ ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
          eLpNorm (Ω.indicator gw) (pNN : ℝ≥0∞) (volume.restrict B) := by
      rw [← hlim_rhs.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun k ↦ hstep (ns k))
    have hL_fatou : (∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume) ^ (1 / q) ≤
        liminf (fun k ↦ eLpNorm (φSeq (ns k)) (qNN : ℝ≥0∞) (volume.restrict B)) atTop := by
      have h1 : ∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume ≤
          liminf (fun k ↦ ∫⁻ x in B, ‖φSeq (ns k) x‖ₑ ^ q ∂volume) atTop := by
        calc ∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume
            = ∫⁻ x in B, liminf (fun k ↦ ‖φSeq (ns k) x‖ₑ ^ q) atTop ∂volume := by
                refine lintegral_congr_ae ((ae_restrict_of_ae hns_ae_glob).mono fun x hx ↦ ?_)
                exact (((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp
                  hx.eNorm).liminf_eq.symm
          _ ≤ liminf (fun k ↦ ∫⁻ x in B, ‖φSeq (ns k) x‖ₑ ^ q ∂volume) atTop :=
                lintegral_liminf_le' fun k ↦
                  ((hSeq (ns k)).1.continuous.aestronglyMeasurable.restrict.eNorm).pow_const q
      have h2 := ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq0).le
      have hmono : Monotone (fun t : ℝ≥0∞ ↦ t ^ (1 / q)) :=
        fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (one_div_pos.mpr hq0).le
      have hcomm : (liminf (fun k ↦ ∫⁻ x in B, ‖φSeq (ns k) x‖ₑ ^ q ∂volume) atTop) ^ (1 / q) =
          liminf (fun k ↦ (∫⁻ x in B, ‖φSeq (ns k) x‖ₑ ^ q ∂volume) ^ (1 / q)) atTop :=
        hmono.map_liminf_of_continuousAt
          (fun k ↦ ∫⁻ x in B, ‖φSeq (ns k) x‖ₑ ^ q ∂volume)
          (ENNReal.continuous_rpow_const (y := 1 / q)).continuousAt
      rw [hcomm] at h2
      refine h2.trans_eq (congrArg (fun f ↦ liminf f atTop) (funext fun k ↦ ?_))
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqNN0 ENNReal.coe_ne_top
        (hSeq (ns k)).1.continuous.aestronglyMeasurable.restrict]
      rfl
    have hR_eq : eLpNorm (Ω.indicator gw) (pNN : ℝ≥0∞) (volume.restrict B) =
        (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpNN0 ENNReal.coe_ne_top hind_m]
      rfl
    exact hL_fatou.trans (hliminf_le.trans_eq (by rw [hR_eq]))
  have havgL : (⨍⁻ x in B, ‖w x‖ₑ ^ q ∂volume) ^ (1 / q) =
      volume B ^ (-q⁻¹) * (∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume) ^ (1 / q) := by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, one_div]
  have havgR : (⨍⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) =
      volume B ^ (-p⁻¹) * (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
    rw [setLAverage_eq, div_eq_mul_inv, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, one_div]
  have hvol_pow : volume B ^ ((N : ℝ)⁻¹) = ENNReal.ofReal (r * volU ^ ((N : ℝ)⁻¹)) := by
    rw [volume_ball_eq_ofReal_pow x₀ hr, ← ofReal_measureReal measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le N)]
    change ENNReal.ofReal (r ^ N * volU) ^ (N : ℝ)⁻¹ = _
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr N) hvolU_pos),
      Real.mul_rpow (pow_nonneg hr.le N) hvolU_pos.le,
      ← Real.rpow_natCast r N, ← Real.rpow_mul hr.le, mul_inv_cancel₀ (by positivity),
      Real.rpow_one]
  rw [havgL, havgR]
  calc volume B ^ (-q⁻¹) * (∫⁻ x in B, ‖w x‖ₑ ^ q ∂volume) ^ (1 / q)
      ≤ volume B ^ (-q⁻¹) * (ENNReal.ofReal C₀ * volume B ^ ((N : ℝ)⁻¹ - δ) *
          (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p)) :=
        mul_le_mul' le_rfl hfatou
    _ = ENNReal.ofReal C₀ * (volume B ^ (-q⁻¹) * volume B ^ ((N : ℝ)⁻¹ - δ)) *
          (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by ring
    _ = ENNReal.ofReal C₀ * (volume B ^ ((N : ℝ)⁻¹) * volume B ^ (-p⁻¹)) *
          (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        congr 2
        rw [← ENNReal.rpow_add _ _ hBpos hBtop, ← ENNReal.rpow_add _ _ hBpos hBtop]
        congr 1; linarith
    _ = ENNReal.ofReal (C * r) * (volume B ^ (-p⁻¹) *
          (∫⁻ x in B, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p)) := by
        rw [hvol_pow, ← mul_assoc, ← ENNReal.ofReal_mul hC₀_pos.le]
        have hconst : C₀ * (r * volU ^ ((N : ℝ)⁻¹)) = C * r := by dsimp only [C]; ring
        rw [hconst]; ring

/-- Scale-invariant ball Sobolev inequality for `w` supported inside `Ω ⊆ Metric.ball x₀ r`. -/
theorem sobolev_ball_of_subset {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet Ω →
        ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
          Ω ⊆ Metric.ball x₀ r →
          ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
            {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
            HasWeakDirichletGrad p Ω w gw →
            (⨍⁻ x in Metric.ball x₀ r, ‖w x‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
                (1 / (sobolevGain N p * p)) ≤
              ENNReal.ofReal (C * r) *
                (⨍⁻ x in Metric.ball x₀ r, ‖Ω.indicator gw x‖ₑ ^ p ∂volume) ^ (1 / p) := by
  obtain ⟨C, hC, hsob⟩ := exists_sobolev_ball_const N hp1 hpN
  refine ⟨C, hC, fun {Ω} hΩm {x₀} {r} hr hΩB {w} {gw} hw ↦ ?_⟩
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hw_compl, hw_lp, hgw_lp, _, φSeq, hSeq, hφw, hφg, _⟩
  exact hsob hΩm hr hw_compl hw_lp hgw_lp
    ⟨φSeq, fun j ↦ ⟨(hSeq j).1, (hSeq j).2.1, (hSeq j).2.2, (hSeq j).2.2.trans hΩB⟩, hφw, hφg⟩

/-- Scale-invariant ball Sobolev inequality for a localized product `η * w` with
`tsupport η ⊆ Metric.ball x₀ r` (WITHOUT requiring `Metric.ball x₀ r ⊆ Ω`). -/
theorem sobolev_ball_mul_cutoff {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p) (hpN : p ≤ (N : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))}, MeasurableSet Ω →
        ∀ {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}, 0 < r →
          ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}
            {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
            HasWeakDirichletGrad p Ω w gw →
            ∀ {η : EuclideanSpace ℝ (Fin N) → ℝ},
              ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Metric.ball x₀ r →
              (⨍⁻ x in Metric.ball x₀ r, ‖η x * w x‖ₑ ^ (sobolevGain N p * p) ∂volume) ^
                  (1 / (sobolevGain N p * p)) ≤
                ENNReal.ofReal (C * r) *
                  (⨍⁻ x in Metric.ball x₀ r,
                    ‖Ω.indicator (fun x ↦ η x • gw x + w x • gradient η x) x‖ₑ ^ p ∂volume) ^
                      (1 / p) := by
  obtain ⟨C, hC, hsob⟩ := exists_sobolev_ball_const N hp1 hpN
  refine ⟨C, hC, fun {Ω} hΩm {x₀} {r} hr {w} {gw} hw {η} hη hηc hηB ↦ ?_⟩
  obtain ⟨M₀, hM₀_le⟩ := hηc.exists_bound_of_continuous hη.continuous
  have hgη_cont : Continuous (gradient η) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hη.continuous_fderiv one_ne_zero)
  obtain ⟨M₁, hM₁_le⟩ := ((hηc.fderiv ℝ).comp_left (map_zero _)).exists_bound_of_continuous hgη_cont
  rcases hasWeakDirichletGrad_iff.mp hw with ⟨hw_compl, hw_lp, hgw_lp, _, φSeq, hSeq, hφw, hφg, _⟩
  obtain ⟨hηw_lp, hηg_lp, htw, htg⟩ := mul_contDiff_approx hp1.le hw_lp hgw_lp (fun j ↦ (hSeq j).1)
    hφw hφg hη (le_max_right M₀ 0) (le_max_right M₁ 0)
    (fun x ↦ (hM₀_le x).trans (le_max_left M₀ 0))
    (fun x ↦ (hM₁_le x).trans (le_max_left M₁ 0))
  exact hsob hΩm hr (fun x hx ↦ by simp [hw_compl x hx]) hηw_lp hηg_lp
    ⟨fun j x ↦ η x * φSeq j x, fun j ↦ ⟨hη.mul (hSeq j).1, (hSeq j).2.1.mul_left,
      (tsupport_mul_subset_right (f := η) (g := φSeq j)).trans (hSeq j).2.2,
      (tsupport_mul_subset_left (f := η) (g := φSeq j)).trans hηB⟩, htw, htg⟩

end BallSobolev

end TauCeti.PDE
