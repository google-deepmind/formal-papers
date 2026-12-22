/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.AnisotropicMorrey.Basic

import PaperLib.Analysis.Sobolev.AnisotropicMorrey.HeatKernel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# Anisotropic $W^{(2,1)}_q(\mathbb{R}^2) \hookrightarrow C_0 \cap L^\infty$ Embedding and Stability

Mollification of distributional $W^{(2,1)}_q(\mathbb{R}^2)$ triples, continuous $C_0(\mathbb{R}^2)
\cap L^\infty(\mathbb{R}^2)$ representatives with local $L^q(B_2)$ Morrey bounds for $q > 3/2$,
global $L^\infty$ stability, uniform convergence, and uniform decay at infinity.

## Main declarations

* `TauCeti.exists_continuous_ae_eq_of_memAnisoW21`: $C_0 \cap L^\infty$ representative and local
  $L^q(B_2)$ bound for $3/2 < q$.
* `TauCeti.exists_anisoMorrey_sup_diff_le`: global $L^\infty$ difference estimate between
  continuous representatives.
* `TauCeti.tendstoUniformly_of_memAnisoW21`: uniform convergence on $\mathbb{R}^2$ under
  $W^{(2,1)}_q$ convergence.
* `TauCeti.exists_uniform_cocompact_bound_of_memAnisoW21`: uniform decay at infinity for
  $W^{(2,1)}_q$-convergent sequences.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

private lemma contDiff_dir {f : E₂ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (v : E₂) : ContDiff ℝ n (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

section Mollification

private lemma memAnisoW21_locallyIntegrable {q : ℝ} (hq : 1 ≤ q) {f : E₂ → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) : LocallyIntegrable f volume :=
  hf.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq)

private lemma lsmul_flip_eq :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
  ext; simp

private lemma convolution_normedBump_contDiff {q : ℝ} (hq : 1 ≤ q)
    (ρ : ContDiffBump (0 : E₂)) {f : E₂ → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    ContDiff ℝ 2 (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (ρ.contDiff_normed (n := (2 : ℕ∞))) (memAnisoW21_locallyIntegrable hq hf)

private lemma convolution_normedBump_memLp {q : ℝ} (hq : 1 ≤ q) (ρ : ContDiffBump (0 : E₂))
    {f : E₂ → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f)
      (ENNReal.ofReal q) volume :=
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  (memLp_iff_eLpNorm_of_ne_zero hq0).2 <|
    (eLpNorm_normed_convolution_le ENNReal.ofReal_ne_top ρ hf).trans_lt hf.eLpNorm_lt_top

private lemma fderiv_convolution_normedBump_y {q : ℝ} (hq : 1 ≤ q)
    (ρ : ContDiffBump (0 : E₂)) {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) (z : E₂) :
    fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) z e₁ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uy) z := by
  let g := ρ.normed volume
  have hgu : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  have hguy : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uy) =
      uy ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  rw [hgu, ρ.hasCompactSupport_normed.fderiv_convolution_right_apply _
      (memAnisoW21_locallyIntegrable hq h.memLp) (ρ.contDiff_normed (n := (1 : ℕ∞))) z e₁,
    hguy, convolution_def, convolution_def]
  let φ : E₂ → ℝ := fun w ↦ g (z - w)
  have hg_inf : ContDiff ℝ ∞ g := contDiff_infty.2 fun n ↦ ρ.contDiff_normed (n := n)
  have hφ : ContDiff ℝ ∞ φ := hg_inf.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ :=
    ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
  have hd (w : E₂) : fderiv ℝ φ w e₁ = - fderiv ℝ g (z - w) e₁ := by
    have hc := (hg_inf.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
    simpa [φ, Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L e₁) hc.fderiv
  calc ∫ w, u w * fderiv ℝ g (z - w) e₁
      = - ∫ w, u w * fderiv ℝ φ w e₁ := by
          rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun w ↦ by
            dsimp only; rw [hd w]; ring)
    _ = ∫ w, uy w * φ w := by rw [h.integral_mul_y hφ hφc, neg_neg]
    _ = ∫ w, (ContinuousLinearMap.lsmul ℝ ℝ (uy w)) (g (z - w)) := by simp [φ]

private lemma fderiv_fderiv_convolution_normedBump_xx {q : ℝ} (hq : 1 ≤ q)
    (ρ : ContDiffBump (0 : E₂)) {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) (z : E₂) :
    fderiv ℝ (fun w ↦ fderiv ℝ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) w e₀)
        z e₀ =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uxx) z := by
  let g := ρ.normed volume
  have hgu : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  have hgxx : (g ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uxx) =
      uxx ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by rw [← convolution_flip, lsmul_flip_eq]
  rw [hgu, ρ.hasCompactSupport_normed.fderiv_fderiv_convolution_right_apply _
      (memAnisoW21_locallyIntegrable hq h.memLp) (ρ.contDiff_normed (n := (2 : ℕ∞))) z e₀ e₀,
    hgxx, convolution_def, convolution_def]
  let φ : E₂ → ℝ := fun w ↦ g (z - w)
  have hg_inf : ContDiff ℝ ∞ g := contDiff_infty.2 fun n ↦ ρ.contDiff_normed (n := n)
  have hφ : ContDiff ℝ ∞ φ := hg_inf.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ :=
    ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft z)
  have hd1 (w : E₂) : fderiv ℝ φ w e₀ = - fderiv ℝ g (z - w) e₀ := by
    have hc := (hg_inf.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
    simpa [φ, Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L e₀) hc.fderiv
  have hd2 (w : E₂) : fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) w e₀ =
      fderiv ℝ (fun s ↦ fderiv ℝ g s e₀) (z - w) e₀ := by
    have hfun : (fun t ↦ fderiv ℝ φ t e₀) = -(fun t ↦ fderiv ℝ g (z - t) e₀) := funext hd1
    have hg1 := contDiff_dir (n := (∞ : WithTop ℕ∞)) hg_inf e₀
    have hc := (hg1.differentiable (by simp) (z - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const z w).sub (hasFDerivAt_id w))
    rw [hfun, fderiv_neg, neg_apply]
    simpa [Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ - L e₀) hc.fderiv
  calc ∫ w, u w * fderiv ℝ (fun s ↦ fderiv ℝ g s e₀) (z - w) e₀
      = ∫ w, u w * fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) w e₀ :=
          integral_congr_ae (ae_of_all _ fun w ↦ by dsimp only; rw [hd2 w])
    _ = ∫ w, uxx w * φ w := h.integral_mul_xx hφ hφc
    _ = ∫ w, (ContinuousLinearMap.lsmul ℝ ℝ (uxx w)) (g (z - w)) := by simp [φ]

end Mollification

section EmbeddingAndStability

private lemma tendsto_lpNorm_compl_closedBall {q : ℝ} (hq : 0 < q) {f : E₂ → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    Tendsto (fun R : ℝ ↦ lpNorm f (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) R)ᶜ))
      atTop (𝓝 0) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq
  have hp_top : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hint : Integrable (fun z ↦ ‖f z‖ ^ q) volume := by
    simpa [htoReal] using hf.integrable_norm_rpow hp0 hp_top
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ z in (closedBall (0 : E₂) R)ᶜ, ‖f z‖ ^ q) atTop (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_closedBall.compl]
    rw [show (0 : ℝ) = ∫ _ : E₂, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖ ^ q)
      (Eventually.of_forall fun R ↦ hint.1.indicator measurableSet_closedBall.compl)
      (Eventually.of_forall fun R ↦ ae_of_all _ fun z ↦ ?_) hint (ae_of_all _ fun z ↦ ?_)
    · by_cases hz : z ∈ (closedBall (0 : E₂) R)ᶜ
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hz, norm_zero]; positivity
    · refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨‖z‖ + 1, fun R hR ↦ ?_⟩)
      dsimp only; rw [indicator_of_notMem]; simp; linarith
  have h_eq (R : ℝ) : lpNorm f (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) R)ᶜ) =
      (∫ z in (closedBall (0 : E₂) R)ᶜ, ‖f z‖ ^ q) ^ (1 / q) := by
    have hloc := hf.mono_measure (Measure.restrict_le_self (μ := volume) (s := (closedBall 0 R)ᶜ))
    simpa [htoReal] using lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hloc.aestronglyMeasurable
  simp_rw [h_eq]
  simpa [Real.zero_rpow (inv_ne_zero hq.ne')] using
    hlim_int.rpow_const (Or.inr (inv_nonneg.2 hq.le))

private lemma lpNorm_mono_measure' {f : E₂ → ℝ} {p : ℝ≥0∞} {ν μ : Measure E₂}
    (hf : MemLp f p μ) (hν : ν ≤ μ) : lpNorm f p ν ≤ lpNorm f p μ :=
  ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hν)

private lemma lpNorm_ball_le_sub_add' {q : ℝ} (hq : 1 ≤ q) {g₁ g : E₂ → ℝ} (z : E₂)
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) volume) (hg : MemLp g (ENNReal.ofReal q) volume) :
    lpNorm g₁ (ENNReal.ofReal q) (volume.restrict (ball z 2)) ≤
      lpNorm (g₁ - g) (ENNReal.ofReal q) volume +
        lpNorm g (ENNReal.ofReal q) (volume.restrict (ball z 2)) := by
  have hp_le : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have h1 := lpNorm_le_lpNorm_add_lpNorm_sub' (f := g₁) (μ := volume.restrict (ball z 2))
    (hg.mono_measure (Measure.restrict_le_self (μ := volume) (s := ball z 2))) hp_le
  have h2 := lpNorm_mono_measure' (hg₁.sub hg)
    (Measure.restrict_le_self (μ := volume) (s := ball z 2))
  linarith

private lemma lpNorm_sub_ball_le {q : ℝ} (hq : 1 ≤ q) {f₁ f₂ f : E₂ → ℝ} (z : E₂)
    (hf₁ : MemLp f₁ (ENNReal.ofReal q) volume) (hf₂ : MemLp f₂ (ENNReal.ofReal q) volume)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    lpNorm (f₁ - f₂) (ENNReal.ofReal q) (volume.restrict (ball z 2)) ≤
      lpNorm (f₁ - f) (ENNReal.ofReal q) volume + lpNorm (f₂ - f) (ENNReal.ofReal q) volume :=
  have hp_le : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  (lpNorm_mono_measure' (hf₁.sub hf₂) Measure.restrict_le_self).trans
    ((lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hf₁ hf hp_le).trans_eq (by rw [lpNorm_sub_comm f f₂]))

/-- **Anisotropic $W^{(2,1)}_q \hookrightarrow C_0 \cap L^\infty$ Morrey–Sobolev Embedding**:
for `3/2 < q`, there exists a constant `C > 0` depending only on `q` such that every triple
`MemAnisoW21 q u uxx uy` admits a continuous representative `u_tilde : C(E₂, ℝ)` equal to `u`
almost everywhere, satisfying the local `L^q(B_2(z))` pointwise bound at every `z`, and decaying
to `0` at infinity. -/
theorem exists_continuous_ae_eq_of_memAnisoW21 {q : ℝ} (hq : 3 / 2 < q) :
    ∃ C > 0, ∀ {u uxx uy : E₂ → ℝ}, MemAnisoW21 q u uxx uy →
      ∃ u_tilde : C(E₂, ℝ), u_tilde =ᵐ[volume] u ∧
        (∀ z : E₂, |u_tilde z| ≤ C *
          (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
           lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
           lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2)))) ∧
        Tendsto u_tilde (cocompact E₂) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_contDiff_two_aniso hq
  refine ⟨C, hC0, fun {u uxx uy} h ↦ ?_⟩
  have hq1 : 1 ≤ q := by linarith
  have hp_le : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1
  have hp0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hp_top : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨hp_le⟩
  let φ : ℕ → ContDiffBump (0 : E₂) := fun n ↦ ContDiffBump.shrinking one_pos n
  let u_n : ℕ → E₂ → ℝ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let uxx_n : ℕ → E₂ → ℝ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uxx
  let uy_n : ℕ → E₂ → ℝ := fun n ↦
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uy
  have hcd (n : ℕ) : ContDiff ℝ 2 (u_n n) := convolution_normedBump_contDiff hq1 (φ n) h.memLp
  have hmem_u (n : ℕ) : MemLp (u_n n) (ENNReal.ofReal q) volume :=
    convolution_normedBump_memLp hq1 (φ n) h.memLp
  have hmem_xx (n : ℕ) : MemLp (uxx_n n) (ENNReal.ofReal q) volume :=
    convolution_normedBump_memLp hq1 (φ n) h.memLp_xx
  have hmem_y (n : ℕ) : MemLp (uy_n n) (ENNReal.ofReal q) volume :=
    convolution_normedBump_memLp hq1 (φ n) h.memLp_y
  have hxx_eq (n : ℕ) (z : E₂) :
      fderiv ℝ (fun w ↦ fderiv ℝ (u_n n) w e₀) z e₀ = uxx_n n z :=
    fderiv_fderiv_convolution_normedBump_xx hq1 (φ n) h z
  have hy_eq (n : ℕ) (z : E₂) : fderiv ℝ (u_n n) z e₁ = uy_n n z :=
    fderiv_convolution_normedBump_y hq1 (φ n) h z
  have h_eLp_conv {f : E₂ → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume) :
      Tendsto (fun n ↦ lpNorm ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f - f)
        (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have h1 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) (p := ENNReal.ofReal q)
      hp_top (ContDiffBump.tendsto_rOut_shrinking one_pos) hf
    simpa only [lpNorm, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have hu_lim := h_eLp_conv h.memLp
  have hxx_lim := h_eLp_conv h.memLp_xx
  have hy_lim := h_eLp_conv h.memLp_y
  let err : ℕ → ℝ := fun n ↦
    lpNorm (u_n n - u) (ENNReal.ofReal q) volume +
    lpNorm (uxx_n n - uxx) (ENNReal.ofReal q) volume +
    lpNorm (uy_n n - uy) (ENNReal.ofReal q) volume
  have herr_nonneg (n : ℕ) : 0 ≤ err n :=
    add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (hu_lim.add hxx_lim).add hy_lim
  have h_diff_ball (n m : ℕ) (z : E₂) : |u_n n z - u_n m z| ≤ C * (err n + err m) := by
    have hsub := hC ((hcd n).sub (hcd m)) z
    have hdxx : (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ (fun x ↦ u_n n x - u_n m x) t e₀) w e₀) =
        fun w ↦ uxx_n n w - uxx_n m w := by
      ext w
      have hd1 : (fun t ↦ fderiv ℝ (fun x ↦ u_n n x - u_n m x) t e₀) =
          (fun t ↦ fderiv ℝ (u_n n) t e₀) - (fun t ↦ fderiv ℝ (u_n m) t e₀) := by
        ext t
        rw [show (fun x ↦ u_n n x - u_n m x) = u_n n - u_n m from rfl,
          fderiv_sub ((hcd n).differentiable (by norm_num) t)
            ((hcd m).differentiable (by norm_num) t), sub_apply, Pi.sub_apply]
      rw [hd1, fderiv_sub ((contDiff_dir (n := 1) (hcd n) e₀).differentiable one_ne_zero w)
        ((contDiff_dir (n := 1) (hcd m) e₀).differentiable one_ne_zero w),
        sub_apply, hxx_eq n w, hxx_eq m w]
    have hdy : (fun w ↦ fderiv ℝ (fun x ↦ u_n n x - u_n m x) w e₁) =
        fun w ↦ uy_n n w - uy_n m w := by
      ext w
      rw [show (fun x ↦ u_n n x - u_n m x) = u_n n - u_n m from rfl,
        fderiv_sub ((hcd n).differentiable (by norm_num) w)
          ((hcd m).differentiable (by norm_num) w), sub_apply, hy_eq n w, hy_eq m w]
    rw [hdxx, hdy] at hsub
    refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    have htu := lpNorm_sub_ball_le hq1 z (hmem_u n) (hmem_u m) h.memLp
    have htx := lpNorm_sub_ball_le hq1 z (hmem_xx n) (hmem_xx m) h.memLp_xx
    have hty := lpNorm_sub_ball_le hq1 z (hmem_y n) (hmem_y m) h.memLp_y
    exact (add_le_add (add_le_add htu htx) hty).trans_eq (by dsimp only [err]; ring)
  have hcauchy (z : E₂) : CauchySeq (fun n ↦ u_n n z) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 herr_lim (ε / (2 * C)) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hn' := hN n hn
    have hm' := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nonneg n)] at hn'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (herr_nonneg m)] at hm'
    rw [Real.dist_eq]
    calc |u_n n z - u_n m z| ≤ C * (err n + err m) := h_diff_ball n m z
      _ < C * (ε / (2 * C) + ε / (2 * C)) := by gcongr
      _ = ε := by field_simp; ring
  choose f hf_pt using fun z ↦ cauchySeq_tendsto_of_complete (hcauchy z)
  have hf_unif : TendstoUniformly u_n f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have herrC : Tendsto (fun n ↦ C * err n) atTop (𝓝 0) := by simpa using herr_lim.const_mul C
    filter_upwards [herrC.eventually (gt_mem_nhds (half_pos hε))] with n hn z
    have h_le : |u_n n z - f z| ≤ C * err n := by
      simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hf_pt z)).abs
        (tendsto_const_nhds.add herrC) fun m ↦ (h_diff_ball n m z).trans_eq (by ring)
    rw [dist_comm, Real.dist_eq]
    exact h_le.trans_lt (hn.trans (half_lt_self hε))
  have hf_cont : Continuous f :=
    hf_unif.continuous (Eventually.of_forall fun n ↦ (hcd n).continuous).frequently
  have h_local (z : E₂) : |f z| ≤ C *
      (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
       lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
       lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2))) := by
    have h_n (n : ℕ) : |u_n n z| ≤ C * (err n +
        (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
         lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
         lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2)))) := by
      have h1 := hC (hcd n) z
      rw [show (fun w ↦ fderiv ℝ (fun t ↦ fderiv ℝ (u_n n) t e₀) w e₀) = uxx_n n from
        funext (hxx_eq n), show (fun w ↦ fderiv ℝ (u_n n) w e₁) = uy_n n from funext (hy_eq n)]
        at h1
      have hsu := lpNorm_ball_le_sub_add' hq1 z (hmem_u n) h.memLp
      have hsx := lpNorm_ball_le_sub_add' hq1 z (hmem_xx n) h.memLp_xx
      have hsy := lpNorm_ball_le_sub_add' hq1 z (hmem_y n) h.memLp_y
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
      dsimp only [err]; linarith
    have h_rhs : Tendsto (fun n ↦ C * (err n +
        (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
         lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
         lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2))))) atTop
        (𝓝 (C * (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
          lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
          lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2))))) := by
      simpa using (herr_lim.add_const _).const_mul C
    exact le_of_tendsto_of_tendsto' (hf_pt z).abs h_rhs h_n
  refine ⟨⟨f, hf_cont⟩, ?_, h_local, ?_⟩
  · have h_in_meas : TendstoInMeasure volume u_n atTop u :=
      tendstoInMeasure_of_tendsto_eLpNorm hp0
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub (mu := volume) (p := ENNReal.ofReal q)
          hp_top (ContDiffBump.tendsto_rOut_shrinking one_pos) h.memLp)
    obtain ⟨ns, hns_mono, hns_ae⟩ := h_in_meas.exists_seq_tendsto_ae
    filter_upwards [hns_ae] with z hz
    exact tendsto_nhds_unique ((hf_pt z).comp hns_mono.tendsto_atTop) hz
  · rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
    intro ε hε
    have hRu := (tendsto_lpNorm_compl_closedBall (by linarith) h.memLp).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (3 * C)))
    have hRx := (tendsto_lpNorm_compl_closedBall (by linarith) h.memLp_xx).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (3 * C)))
    have hRy := (tendsto_lpNorm_compl_closedBall (by linarith) h.memLp_y).eventually
      (gt_mem_nhds (by positivity : 0 < ε / (3 * C)))
    obtain ⟨R, hR⟩ := (hRu.and (hRx.and hRy)).exists_forall_of_atTop
    rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : E₂)).eventually_iff]
    refine ⟨max R 0 + 2, trivial, fun z hz ↦ ?_⟩
    have hball_sub : ball z 2 ⊆ (closedBall (0 : E₂) (max R 0))ᶜ := fun w hw ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      have hzw : ‖z - w‖ < 2 := by simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hw
      have hnorm : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by simpa using norm_add_le w (z - w)
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      linarith
    have hR0 := hR (max R 0) (le_max_left _ _)
    have hm {g : E₂ → ℝ} (hg : MemLp g (ENNReal.ofReal q) volume) :
        lpNorm g (ENNReal.ofReal q) (volume.restrict (ball z 2)) ≤
          lpNorm g (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) (max R 0))ᶜ) :=
      lpNorm_mono_measure' (hg.mono_measure Measure.restrict_le_self)
        (Measure.restrict_mono hball_sub le_rfl)
    rw [Real.dist_eq, sub_zero]
    calc |f z| ≤ C * (lpNorm u (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
            lpNorm uxx (ENNReal.ofReal q) (volume.restrict (ball z 2)) +
            lpNorm uy (ENNReal.ofReal q) (volume.restrict (ball z 2))) := h_local z
      _ ≤ C * (lpNorm u (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) (max R 0))ᶜ) +
            lpNorm uxx (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) (max R 0))ᶜ) +
            lpNorm uy (ENNReal.ofReal q) (volume.restrict (closedBall (0 : E₂) (max R 0))ᶜ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hm h.memLp) (hm h.memLp_xx))
            (hm h.memLp_y)) hC0.le
      _ < C * (ε / (3 * C) + ε / (3 * C) + ε / (3 * C)) := by
          gcongr
          · exact hR0.1
          · exact hR0.2.1
          · exact hR0.2.2
      _ = ε := by field_simp; ring

/-- Global $L^\infty$ difference estimate between continuous representatives of two
$W^{(2,1)}_q(\mathbb{R}^2)$ functions for $3/2 < q$. -/
theorem exists_anisoMorrey_sup_diff_le {q : ℝ} (hq : 3 / 2 < q) :
    ∃ C > 0, ∀ {u₁ uxx₁ uy₁ u₂ uxx₂ uy₂ : E₂ → ℝ} {u_tilde₁ u_tilde₂ : C(E₂, ℝ)},
      MemAnisoW21 q u₁ uxx₁ uy₁ → MemAnisoW21 q u₂ uxx₂ uy₂ →
      u_tilde₁ =ᵐ[volume] u₁ → u_tilde₂ =ᵐ[volume] u₂ →
      ∀ z : E₂, |u_tilde₁ z - u_tilde₂ z| ≤ C *
        (lpNorm (u₁ - u₂) (ENNReal.ofReal q) volume +
         lpNorm (uxx₁ - uxx₂) (ENNReal.ofReal q) volume +
         lpNorm (uy₁ - uy₂) (ENNReal.ofReal q) volume) := by
  obtain ⟨C, hC0, hC⟩ := exists_continuous_ae_eq_of_memAnisoW21 hq
  refine ⟨C, hC0, fun {u₁ uxx₁ uy₁ u₂ uxx₂ uy₂ u_tilde₁ u_tilde₂} h₁ h₂ he₁ he₂ z ↦ ?_⟩
  have hsub := h₁.sub (by linarith) h₂
  obtain ⟨w, hw_ae, hw_bnd, _⟩ := hC hsub
  have hweq : (w : E₂ → ℝ) = fun x ↦ u_tilde₁ x - u_tilde₂ x :=
    (w.continuous.ae_eq_iff_eq volume (u_tilde₁.continuous.sub u_tilde₂.continuous)).1
      (hw_ae.trans (he₁.symm.sub he₂.symm))
  have h1 := hw_bnd z
  rw [hweq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (lpNorm_mono_measure' hsub.memLp Measure.restrict_le_self)
    (lpNorm_mono_measure' hsub.memLp_xx Measure.restrict_le_self))
    (lpNorm_mono_measure' hsub.memLp_y Measure.restrict_le_self)) hC0.le)

/-- Uniform convergence on $\mathbb{R}^2$ of continuous representatives under $W^{(2,1)}_q$
convergence for $3/2 < q$. -/
theorem tendstoUniformly_of_memAnisoW21 {q : ℝ} (hq : 3 / 2 < q)
    {uₙ uxxₙ uyₙ : ℕ → E₂ → ℝ} {u uxx uy : E₂ → ℝ} {u_tildeₙ : ℕ → C(E₂, ℝ)} {u_tilde : C(E₂, ℝ)}
    (hₙ : ∀ n, MemAnisoW21 q (uₙ n) (uxxₙ n) (uyₙ n)) (h : MemAnisoW21 q u uxx uy)
    (heₙ : ∀ n, u_tildeₙ n =ᵐ[volume] uₙ n) (he : u_tilde =ᵐ[volume] u)
    (hu : Tendsto (fun n ↦ lpNorm (uₙ n - u) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (hxx : Tendsto (fun n ↦ lpNorm (uxxₙ n - uxx) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ lpNorm (uyₙ n - uy) (ENNReal.ofReal q) volume) atTop (𝓝 0)) :
    TendstoUniformly (fun n ↦ (u_tildeₙ n : E₂ → ℝ)) u_tilde atTop := by
  obtain ⟨C, hC0, hC⟩ := exists_anisoMorrey_sup_diff_le hq
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n ↦ C * (lpNorm (uₙ n - u) (ENNReal.ofReal q) volume +
      lpNorm (uxxₙ n - uxx) (ENNReal.ofReal q) volume +
      lpNorm (uyₙ n - uy) (ENNReal.ofReal q) volume)) atTop (𝓝 0) := by
    simpa using ((hu.add hxx).add hy).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z
  rw [dist_comm, Real.dist_eq]
  exact (hC (hₙ n) h (heₙ n) he z).trans_lt hn

/-- Uniform decay at infinity for a $W^{(2,1)}_q$-convergent sequence of continuous
representatives when $3/2 < q$. -/
theorem exists_uniform_cocompact_bound_of_memAnisoW21 {q : ℝ} (hq : 3 / 2 < q)
    {uₙ uxxₙ uyₙ : ℕ → E₂ → ℝ} {u uxx uy : E₂ → ℝ} {u_tildeₙ : ℕ → C(E₂, ℝ)} {u_tilde : C(E₂, ℝ)}
    (hₙ : ∀ n, MemAnisoW21 q (uₙ n) (uxxₙ n) (uyₙ n)) (h : MemAnisoW21 q u uxx uy)
    (heₙ : ∀ n, u_tildeₙ n =ᵐ[volume] uₙ n) (he : u_tilde =ᵐ[volume] u)
    (hu : Tendsto (fun n ↦ lpNorm (uₙ n - u) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (hxx : Tendsto (fun n ↦ lpNorm (uxxₙ n - uxx) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ lpNorm (uyₙ n - uy) (ENNReal.ofReal q) volume) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R > 0, ∀ n (z : E₂), R ≤ ‖z‖ → |u_tildeₙ n z| < ε := by
  obtain ⟨C, hC0, hC⟩ := exists_continuous_ae_eq_of_memAnisoW21 hq
  have hdec (w : C(E₂, ℝ)) {a ax ay : E₂ → ℝ} (ha : MemAnisoW21 q a ax ay)
      (hwa : w =ᵐ[volume] a) : Tendsto w (cocompact E₂) (𝓝 0) := by
    obtain ⟨w₀, hw₀_ae, _, hw₀_lim⟩ := hC ha
    have heq : (w : E₂ → ℝ) = w₀ :=
      (w.continuous.ae_eq_iff_eq volume w₀.continuous).1 (hwa.trans hw₀_ae.symm)
    simpa [heq] using hw₀_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1
    (tendstoUniformly_of_memAnisoW21 hq hₙ h heₙ he hu hxx hy) (ε / 2) (half_pos hε))
  have h_each {η : ℝ} (hη : 0 < η) (w : C(E₂, ℝ)) {a ax ay : E₂ → ℝ}
      (ha : MemAnisoW21 q a ax ay) (hwa : w =ᵐ[volume] a) :
      ∃ R > 0, ∀ z : E₂, R ≤ ‖z‖ → |w z| < η := by
    have ht := (Metric.tendsto_nhds.1
      ((Metric.cobounded_eq_cocompact (α := E₂)).symm ▸ hdec w ha hwa)) η hη
    rcases (Metric.hasBasis_cobounded_compl_closedBall (0 : E₂)).eventually_iff.1 ht with
      ⟨R, -, hR⟩
    refine ⟨max R 0 + 1, by positivity, fun z hz ↦ ?_⟩
    have hz' : z ∈ (closedBall (0 : E₂) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith [le_max_left R 0]
    simpa [Real.dist_eq] using hR hz'
  obtain ⟨R₀, hR₀, hR₀b⟩ := h_each (half_pos hε) u_tilde h he
  choose R_fn hR_fn_pos hR_fnb using fun k : ℕ ↦ h_each hε (u_tildeₙ k) (hₙ k) (heₙ k)
  let R_fin := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ R_fn
  refine ⟨max R₀ R_fin, lt_of_lt_of_le hR₀ (le_max_left _ _), fun n z hz ↦ ?_⟩
  by_cases hn : n < N
  · exact hR_fnb n z
      (((Finset.le_sup' R_fn (Finset.mem_range.2 (Nat.lt_succ_of_lt hn))).trans
        (le_max_right _ _)).trans hz)
  · have h1 : |u_tilde z - u_tildeₙ n z| < ε / 2 := by
      simpa [Real.dist_eq] using hN n (not_lt.1 hn) z
    have h2 : |u_tilde z| < ε / 2 := hR₀b z ((le_max_left _ _).trans hz)
    calc |u_tildeₙ n z| = |u_tilde z - (u_tilde z - u_tildeₙ n z)| := by ring_nf
      _ ≤ |u_tilde z| + |u_tilde z - u_tildeₙ n z| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

end EmbeddingAndStability

end TauCeti
