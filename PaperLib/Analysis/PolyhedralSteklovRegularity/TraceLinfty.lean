/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SupercriticalTrace
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Boundary Trace and Interior `L^\infty` Bounds for Steklov Eigenfunctions

This module proves that every Steklov eigenfunction `u \in H^1(\Omega)` on a bounded connected
Lipschitz domain `\Omega \subset \mathbb{R} \times E` (`\dim E \ge 1`) has essentially bounded
frontier trace `W1p.frontierTrace u \in L^\infty(\partial\Omega)` and essentially bounded interior
value `W1p.value u \in L^\infty(\Omega)`, via trace-truncation commutation and De Giorgi
boundary level-set iteration.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib (frontierSurfaceMeasure)

namespace TauCeti

section TraceTruncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Squared `L²` norm equals the Bochner integral of the pointwise squared norm. -/
private lemma integral_norm_sq_eq_norm_sq_lp
    {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : Lp F 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ (real_inner_self_eq_norm_sq _).symm)

private lemma sq_add_le_two_mul_sq_add (r s : ℝ) : (r + s) ^ 2 ≤ 2 * r ^ 2 + 2 * s ^ 2 := by
  nlinarith [sq_nonneg (r - s)]

/-- Value convergence of `W1p.contDiffComp` along `a i → u` in `W1p volume Ω 2`. -/
private lemma tendsto_value_contDiffComp
    {Ω : Opens (WithLp 2 (ℝ × E))} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    {a : ℕ → W1p volume Ω 2} {u : W1p volume Ω 2}
    (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun i ↦ W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i))) atTop
      (𝓝 (W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u))) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM
  have hval_lim : Tendsto (fun i ↦ W1p.value (a i)) atTop (𝓝 (W1p.value u)) :=
    (W1p.value.continuous.tendsto u).comp ha
  rw [tendsto_iff_norm_sub_tendsto_zero] at hval_lim ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using hval_lim.const_mul (M : ℝ))
  have hsq : ‖W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i)) -
      W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)‖ ^ 2 ≤
      ((M : ℝ) * ‖W1p.value (a i) - W1p.value u‖) ^ 2 := by
    rw [← integral_norm_sq_eq_norm_sq_lp, mul_pow, ← integral_norm_sq_eq_norm_sq_lp,
      ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq)
      (((Lp.memLp _).norm.integrable_sq).const_mul _) ?_
    filter_upwards [Lp.coeFn_sub
        (W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i)))
        (W1p.value (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)),
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 (a i),
      W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u,
      Lp.coeFn_sub (W1p.value (a i)) (W1p.value u)] with x hsub h1 h2 hsub'
    rw [hsub, Pi.sub_apply, h1, h2, hsub', Pi.sub_apply]
    have hd : ‖F (W1p.value (a i) x) - F (W1p.value u x)‖ ≤
        (M : ℝ) * ‖W1p.value (a i) x - W1p.value u x‖ := by
      simpa only [dist_eq_norm] using hlip.dist_le_mul (W1p.value (a i) x) (W1p.value u x)
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hd
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Dominated convergence step for the `(F'(a_i) - F'(u)) • ∇u` remainder term. -/
private lemma tendsto_gradient_contDiffComp_dct
    {Ω : Opens (WithLp 2 (ℝ × E))} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    {a : ℕ → W1p volume Ω 2} {u : W1p volume Ω 2}
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      Tendsto (fun i ↦ W1p.value (a i) x) atTop (𝓝 (W1p.value u x))) :
    Tendsto
      (fun i ↦ ∫ x, ‖(deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)) •
        W1p.gradient u x‖ ^ 2 ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
      atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  have hcont_dF : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hdom : Integrable (fun x ↦ (2 * (M : ℝ)) ^ 2 * ‖W1p.gradient u x‖ ^ 2) μ :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul _
  have hlim0 : ∫ _ : WithLp 2 (ℝ × E), (0 : ℝ) ∂μ = 0 := integral_zero _ _
  rw [← hlim0]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ (2 * (M : ℝ)) ^ 2 * ‖W1p.gradient u x‖ ^ 2)
    (fun i ↦ (((hcont_dF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
      (hcont_dF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).smul
      (Lp.aestronglyMeasurable _)).norm.pow 2)
    hdom
    (fun i ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
      gcongr
      have h1 : ‖deriv F (W1p.value (a i) x)‖ ≤ (M : ℝ) := hM _
      have h2 : ‖deriv F (W1p.value u x)‖ ≤ (M : ℝ) := hM _
      calc ‖deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)‖
          ≤ ‖deriv F (W1p.value (a i) x)‖ + ‖deriv F (W1p.value u x)‖ := norm_sub_le _ _
        _ ≤ 2 * (M : ℝ) := by rw [two_mul]; exact add_le_add h1 h2)
    (hae.mono fun x hx ↦ by
      have hd : Tendsto (fun i ↦ deriv F (W1p.value (a i) x) - deriv F (W1p.value u x))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          ((hcont_dF.tendsto _).comp hx).sub
            (tendsto_const_nhds (x := deriv F (W1p.value u x)))
      simpa only [zero_smul, norm_zero, zero_pow two_ne_zero] using
        ((hd.smul (tendsto_const_nhds (x := W1p.gradient u x))).norm.pow 2))

/-- Gradient convergence of `W1p.contDiffComp` along `a i → u` with a.e. value convergence. -/
private lemma tendsto_gradient_contDiffComp_of_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    {a : ℕ → W1p volume Ω 2} {u : W1p volume Ω 2}
    (ha : Tendsto a atTop (𝓝 u))
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      Tendsto (fun i ↦ W1p.value (a i) x) atTop (𝓝 (W1p.value u x))) :
    Tendsto (fun i ↦ W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i))) atTop
      (𝓝 (W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u))) := by
  let μ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  have hcont_dF : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hgrad_lim : Tendsto (fun i ↦ W1p.gradient (a i)) atTop (𝓝 (W1p.gradient u)) :=
    (W1p.gradient.continuous.tendsto u).comp ha
  rw [tendsto_iff_norm_sub_tendsto_zero] at hgrad_lim ⊢
  have hterm2_lim := tendsto_gradient_contDiffComp_dct hF hM hae
  have hsq_lim : Tendsto (fun i ↦ ‖W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0
      (a i)) - W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)‖ ^ 2)
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun i ↦ 2 * (M : ℝ) ^ 2 * ‖W1p.gradient (a i) - W1p.gradient u‖ ^ 2 +
        2 * ∫ x, ‖(deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)) •
          W1p.gradient u x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using ((hgrad_lim.pow 2).const_mul (2 * (M : ℝ) ^ 2)).add (hterm2_lim.const_mul 2)
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hrhs
    rw [← integral_norm_sq_eq_norm_sq_lp, ← integral_norm_sq_eq_norm_sq_lp,
      ← integral_const_mul, ← integral_const_mul]
    have hi1 : Integrable
        (fun x ↦ 2 * (M : ℝ) ^ 2 * ‖(W1p.gradient (a i) - W1p.gradient u) x‖ ^ 2)
        μ := ((Lp.memLp _).norm.integrable_sq).const_mul _
    have hi2 : Integrable (fun x ↦ 2 * ‖(deriv F (W1p.value (a i) x) -
        deriv F (W1p.value u x)) • W1p.gradient u x‖ ^ 2) μ := by
      refine (((Lp.memLp (W1p.gradient u)).norm.integrable_sq).const_mul
        (2 * (2 * (M : ℝ)) ^ 2)).mono'
        ((((((hcont_dF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
          (hcont_dF.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).smul
          (Lp.aestronglyMeasurable _)).norm.pow 2).const_mul 2))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow, ← mul_assoc]
      have h1 : ‖deriv F (W1p.value (a i) x)‖ ≤ (M : ℝ) := hM _
      have h2 : ‖deriv F (W1p.value u x)‖ ≤ (M : ℝ) := hM _
      have htri : ‖deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)‖ ≤ 2 * (M : ℝ) :=
        (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add h1 h2)
      have hsq' : ‖deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)‖ ^ 2 ≤
          (2 * (M : ℝ)) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq' zero_le_two) (sq_nonneg _)
    rw [← integral_add hi1 hi2]
    refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) (hi1.add hi2) ?_
    filter_upwards [Lp.coeFn_sub
        (W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i)))
        (W1p.gradient (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 (a i),
      W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 u,
      Lp.coeFn_sub (W1p.gradient (a i)) (W1p.gradient u)] with x hsub h1 h2 hsub'
    rw [hsub, Pi.sub_apply, h1, h2, hsub', Pi.sub_apply]
    have hdecomp : deriv F (W1p.value (a i) x) • W1p.gradient (a i) x -
        deriv F (W1p.value u x) • W1p.gradient u x =
        deriv F (W1p.value (a i) x) • (W1p.gradient (a i) x - W1p.gradient u x) +
        (deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)) • W1p.gradient u x := by
      rw [smul_sub, sub_smul]; abel
    rw [hdecomp]
    have htri : ‖deriv F (W1p.value (a i) x) • (W1p.gradient (a i) x - W1p.gradient u x) +
        (deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)) • W1p.gradient u x‖ ^ 2 ≤
        2 * ‖deriv F (W1p.value (a i) x) • (W1p.gradient (a i) x - W1p.gradient u x)‖ ^ 2 +
        2 * ‖(deriv F (W1p.value (a i) x) - deriv F (W1p.value u x)) •
          W1p.gradient u x‖ ^ 2 :=
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le _ _)).trans
        (sq_add_le_two_mul_sq_add _ _)
    refine htri.trans (add_le_add ?_ le_rfl)
    rw [norm_smul, mul_pow, ← mul_assoc]
    have hM1 : ‖deriv F (W1p.value (a i) x)‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) M.coe_nonneg).2 (hM _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM1 zero_le_two) (sq_nonneg _)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Convergence of `W1p.contDiffComp` along a sequence `a i → u` in `W1p volume Ω 2` whose values
converge a.e. on `Ω`. -/
private lemma tendsto_contDiffComp_of_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {F : ℝ → ℝ} {M : ℝ≥0}
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    {a : ℕ → W1p volume Ω 2} {u : W1p volume Ω 2}
    (ha : Tendsto a atTop (𝓝 u))
    (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
      Tendsto (fun i ↦ W1p.value (a i) x) atTop (𝓝 (W1p.value u x))) :
    Tendsto (fun i ↦ W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a i)) atTop
      (𝓝 (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)) := by
  rw [W1p.tendsto_iff_value_gradient]
  exact ⟨tendsto_value_contDiffComp hF hM hF0 ha,
    tendsto_gradient_contDiffComp_of_ae hF hM hF0 ha hae⟩

/-- The frontier trace commutes with `W1p.contDiffComp` for `C¹` globally Lipschitz `F` with
`F 0 = 0`. -/
private lemma frontierTrace_contDiffComp_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {F : ℝ → ℝ} {M : ℝ≥0} (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0)
    (u : W1p volume Ω 2) :
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ F ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ) x) := by
  let X := WithLp 2 (ℝ × E)
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let σ := frontierSurfaceMeasure (Ω : Set X)
  obtain ⟨a, ha_mem, ha_lim⟩ := mem_closure_iff_seq_limit.mp
    ((W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ hb) u)
  choose φ hφ using ha_mem
  have hval_lim : Tendsto (fun n ↦ W1p.value (a n)) atTop (𝓝 (W1p.value u)) :=
    (W1p.value.continuous.tendsto u).comp ha_lim
  obtain ⟨ns₁, hns₁, hval_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have hT_lim₁ : Tendsto (fun i ↦ T (a (ns₁ i))) atTop (𝓝 (T u)) :=
    (T.continuous.tendsto u).comp (ha_lim.comp hns₁.tendsto_atTop)
  obtain ⟨ns₂, hns₂, hT_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_lim₁).exists_seq_tendsto_ae
  let idx : ℕ → ℕ := fun k ↦ ns₁ (ns₂ k)
  have hidx_lim : Tendsto (fun k ↦ a (idx k)) atTop (𝓝 u) :=
    ha_lim.comp (hns₁.tendsto_atTop.comp hns₂.tendsto_atTop)
  have hidx_val_ae : ∀ᵐ x ∂volume.restrict (Ω : Set X),
      Tendsto (fun k ↦ W1p.value (a (idx k)) x) atTop (𝓝 (W1p.value u x)) :=
    hval_ae.mono fun x hx ↦ hx.comp hns₂.tendsto_atTop
  have hcomp_lim : Tendsto (fun k ↦ W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a (idx k)))
      atTop (𝓝 (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u)) :=
    tendsto_contDiffComp_of_ae hF hM hF0 hidx_lim hidx_val_ae
  have hTcomp_lim : Tendsto
      (fun k ↦ T (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a (idx k)))) atTop
      (𝓝 (T (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u))) :=
    (T.continuous.tendsto _).comp hcomp_lim
  obtain ⟨ms, hms, hTcomp_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hTcomp_lim).exists_seq_tendsto_ae
  have htr_a (j : ℕ) : (T (a (idx (ms j))) : X → ℝ) =ᵐ[σ] φ (idx (ms j)) := by
    rw [← hφ (idx (ms j))]
    exact W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (φ (idx (ms j))).continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae le_top _)
  have htr_comp (j : ℕ) :
      (T (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a (idx (ms j)))) : X → ℝ) =ᵐ[σ]
        fun x ↦ F (φ (idx (ms j)) x) := by
    have hvj : (W1p.value (a (idx (ms j))) : X → ℝ) =ᵐ[volume.restrict (Ω : Set X)]
        φ (idx (ms j)) := by
      rw [← hφ (idx (ms j))]
      exact W1p.value_restrictL_ofTestFunctionₗ_ae le_top _
    refine W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (hF.continuous.comp (φ (idx (ms j))).continuous).continuousOn ?_
    filter_upwards [W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top hF hM hF0 (a (idx (ms j))),
      hvj] with x h1 h2
    rw [h1, h2]
  have hall_a : ∀ᵐ x ∂σ, ∀ j, (T (a (idx (ms j))) : X → ℝ) x = φ (idx (ms j)) x :=
    ae_all_iff.2 htr_a
  have hall_comp : ∀ᵐ x ∂σ, ∀ j,
      (T (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 (a (idx (ms j)))) : X → ℝ) x =
        F (φ (idx (ms j)) x) := ae_all_iff.2 htr_comp
  filter_upwards [hT_ae, hTcomp_ae, hall_a, hall_comp] with x hxT hxC ha_eq hc_eq
  have h1 : Tendsto (fun j ↦ F (φ (idx (ms j)) x)) atTop
      (𝓝 ((T (W1p.contDiffComp ENNReal.ofNat_ne_top hF hM hF0 u) : X → ℝ) x)) :=
    hxC.congr fun j ↦ hc_eq j
  have h2 : Tendsto (fun j ↦ F (φ (idx (ms j)) x)) atTop (𝓝 (F ((T u : X → ℝ) x))) :=
    ((hF.continuous.tendsto _).comp (hxT.comp hms.tendsto_atTop)).congr fun j ↦
      congrArg F (ha_eq j)
  exact tendsto_nhds_unique h1 h2

/-- Elementary `C^1` quadratic-spline regularization of `t ↦ max t 0` with parameter `δ > 0`. -/
private def smoothPosPart (δ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < δ then t ^ 2 / (2 * δ) else t - δ / 2

private lemma hasDerivAt_smoothPosPart {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPosPart δ) (max 0 (min (t / δ) 1)) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothPosPart δ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s (hs : s < 0) ↦ by
        simp [smoothPosPart, hs.le]
    have hval : max 0 (min (t / δ) 1) = 0 := by
      have : t / δ < 0 := div_neg_of_neg_of_pos ht0 hδ
      rw [min_eq_left (by linarith), max_eq_left this.le]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : max 0 (min ((0 : ℝ) / δ) 1) = 0 := by simp
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
        ‖s⁻¹ • (smoothPosPart δ (0 + s) - smoothPosPart δ 0)‖ ≤ |s| / (2 * δ) := by
      refine Filter.eventually_of_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) fun s hs ↦ ?_
      have hs_abs : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      simp only [zero_add, smoothPosPart, le_refl, ↓reduceIte, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hs0 : s ≤ 0
      · simp only [hs0, ↓reduceIte, abs_zero, mul_zero]; positivity
      · push Not at hs0
        have hs_lt : s < δ := by rwa [abs_of_pos hs0] at hs_abs
        simp only [hs0.not_ge, hs_lt, ↓reduceIte,
          abs_of_pos (by positivity : 0 < s ^ 2 / (2 * δ)), abs_of_pos hs0]
        field_simp; rfl
    have hlim : Tendsto (fun s : ℝ ↦ |s| / (2 * δ)) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.div_const (2 * δ)).tendsto (0 : ℝ)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbd hlim
  · rcases lt_trichotomy t δ with htδ | hteq | htδ
    · have hev : smoothPosPart δ =ᶠ[𝓝 t] fun s ↦ s ^ 2 / (2 * δ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht0 htδ) fun s hs ↦ by
          simp [smoothPosPart, hs.1.not_ge, hs.2]
      have hval : max 0 (min (t / δ) 1) = t / δ := by
        have h0 : 0 ≤ t / δ := div_nonneg ht0.le hδ.le
        have h1 : t / δ ≤ 1 := (div_le_one hδ).2 htδ.le
        rw [min_eq_left h1, max_eq_right h0]
      rw [hval]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * δ)) (t / δ) t := by
        convert (hasDerivAt_pow 2 t).div_const (2 * δ) using 1
        field_simp; ring
      exact hd.congr_of_eventuallyEq hev
    · subst hteq
      have hval : max 0 (min (t / t) 1) = 1 := by simp [div_self hδ.ne']
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      have hbd : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
          ‖s⁻¹ • (smoothPosPart t (t + s) - smoothPosPart t t) - 1‖ ≤ |s| / (2 * t) := by
        refine Filter.eventually_of_mem
          (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)) self_mem_nhdsWithin)
          fun s ⟨hs, hs0⟩ ↦ ?_
        have hs_abs : |s| < t := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        have hδval : smoothPosPart t t = t / 2 := by
          simp only [smoothPosPart, hδ.not_ge, lt_self_iff_false, ↓reduceIte]; ring
        rw [hδval]
        rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 hs0) with hsn | hsp
        · have hpos : 0 < t + s := by linarith [neg_abs_le s]
          have hlt : t + s < t := by linarith
          simp only [smoothPosPart, hpos.not_ge, hlt, ↓reduceIte, smul_eq_mul]
          have hcalc : s⁻¹ * ((t + s) ^ 2 / (2 * t) - t / 2) - 1 = s / (2 * t) := by
            have : s ≠ 0 := hsn.ne
            field_simp; ring
          rw [hcalc, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
        · have hpos : 0 < t + s := by linarith
          have hge : ¬ (t + s < t) := by linarith
          simp only [smoothPosPart, hpos.not_ge, hge, ↓reduceIte, smul_eq_mul]
          have hcalc : s⁻¹ * (t + s - t / 2 - t / 2) - 1 = 0 := by
            have : s ≠ 0 := hsp.ne'
            field_simp; ring
          rw [hcalc, norm_zero]; positivity
      have hlim : Tendsto (fun s : ℝ ↦ |s| / (2 * t)) (𝓝[≠] 0) (𝓝 0) := by
        have := (continuous_abs.div_const (2 * t)).tendsto (0 : ℝ)
        simpa using this.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hbd) hlim
    · have hev : smoothPosPart δ =ᶠ[𝓝 t] fun s ↦ s - δ / 2 :=
        Filter.eventually_of_mem (Ioi_mem_nhds htδ) fun s (hs : δ < s) ↦ by
          have h0 : ¬ (s ≤ 0) := by linarith
          simp [smoothPosPart, h0, hs.not_gt]
      have hval : max 0 (min (t / δ) 1) = 1 := by
        have h1 : 1 ≤ t / δ := (one_le_div hδ).2 htδ.le
        rw [min_eq_right h1, max_eq_right zero_le_one]
      rw [hval]
      exact ((hasDerivAt_id t).sub_const (δ / 2)).congr_of_eventuallyEq hev

private lemma smoothPosPart_props {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ 1 (smoothPosPart δ) ∧
      (∀ t, ‖deriv (smoothPosPart δ) t‖₊ ≤ 1) ∧
      (∀ t, |smoothPosPart δ t - max t 0| ≤ δ / 2) := by
  have hderiv (t : ℝ) : deriv (smoothPosPart δ) t = max 0 (min (t / δ) 1) :=
    (hasDerivAt_smoothPosPart hδ t).deriv
  have hcont : Continuous (deriv (smoothPosPart δ)) := by
    have : deriv (smoothPosPart δ) = fun t ↦ max 0 (min (t / δ) 1) := funext hderiv
    rw [this]
    exact continuous_const.max ((continuous_id.div_const δ).min continuous_const)
  refine ⟨contDiff_one_iff_deriv.2
      ⟨fun t ↦ (hasDerivAt_smoothPosPart hδ t).differentiableAt, hcont⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, hderiv,
      Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  · dsimp only [smoothPosPart]
    by_cases ht0 : t ≤ 0
    · simp only [ht0, ↓reduceIte, max_eq_right ht0, sub_zero, abs_zero]; linarith
    · push Not at ht0
      simp only [ht0.not_ge, ↓reduceIte, max_eq_left ht0.le]
      by_cases htδ : t < δ
      · simp only [htδ, ↓reduceIte, abs_le]
        constructor
        · have hsq : 0 ≤ (δ - t) ^ 2 := sq_nonneg _
          have : t ^ 2 / (2 * δ) - t + δ / 2 = (δ - t) ^ 2 / (2 * δ) := by field_simp; ring
          have hnn : 0 ≤ (δ - t) ^ 2 / (2 * δ) := by positivity
          linarith
        · have : t ^ 2 / (2 * δ) - t = t * (t - 2 * δ) / (2 * δ) := by field_simp
          have hnp : t * (t - 2 * δ) / (2 * δ) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht0.le (by linarith))
              (by positivity)
          linarith
      · simp only [htδ, ↓reduceIte]
        have : t - δ / 2 - t = -(δ / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hδ)]

/-- **The frontier trace commutes with nonnegative truncations**: for every `k ≥ 0` and
`u ∈ H^1(Ω)`, `γ_Ω((u - k)⁺) = (γ_Ω u - k)⁺` almost everywhere on `∂Ω`. -/
theorem frontierTrace_posPartAbove_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω 2) :
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ max ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ) x - k) 0 := by
  let X := WithLp 2 (ℝ × E)
  let μ := volume.restrict (Ω : Set X)
  let σ := frontierSurfaceMeasure (Ω : Set X)
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by positivity
  let F : ℕ → ℝ → ℝ := fun n t ↦ smoothPosPart (δ n) (t - k)
  have hF_cd (n : ℕ) : ContDiff ℝ 1 (F n) :=
    (smoothPosPart_props (hδ n)).1.comp (contDiff_id.sub contDiff_const)
  have hF_deriv (n : ℕ) (t : ℝ) : deriv (F n) t = deriv (smoothPosPart (δ n)) (t - k) := by
    have hd := (hasDerivAt_smoothPosPart (hδ n) (t - k)).comp t ((hasDerivAt_id t).sub_const k)
    rw [mul_one] at hd
    change deriv (smoothPosPart (δ n) ∘ fun x ↦ id x - k) t = _
    rw [hd.deriv, (hasDerivAt_smoothPosPart (hδ n) (t - k)).deriv]
  have hF_M (n : ℕ) (t : ℝ) : ‖deriv (F n) t‖₊ ≤ (1 : ℝ≥0) := by
    rw [hF_deriv n t]; exact (smoothPosPart_props (hδ n)).2.1 (t - k)
  have hF0 (n : ℕ) : F n 0 = 0 := by
    simp only [F, zero_sub, smoothPosPart, neg_nonpos.2 hk, ↓reduceIte]
  let vn : ℕ → W1p volume Ω 2 := fun n ↦
    W1p.contDiffComp ENNReal.ofNat_ne_top (hF_cd n) (hF_M n) (hF0 n) u
  have hvn_lim : Tendsto vn atTop (𝓝 (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)) := by
    rw [W1p.tendsto_iff_value_gradient]
    refine ⟨?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto
          (fun n ↦ ‖W1p.value (vn n) -
            W1p.value (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)‖ ^ 2) atTop (𝓝 0) := by
        have hvol_fin : volume (Ω : Set X) < ⊤ := hb.measure_lt_top
        have hlim0 : Tendsto (fun n ↦ (δ n / 2) ^ 2 * (volume (Ω : Set X)).toReal) atTop (𝓝 0) := by
          have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using ((hδ0.div_const 2).pow 2).mul_const _
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hlim0
        rw [← integral_norm_sq_eq_norm_sq_lp]
        have hc_int : Integrable (fun _ : X ↦ (δ n / 2) ^ 2) μ := by
          have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hvol_fin.ne
          exact integrable_const _
        calc ∫ x, ‖(W1p.value (vn n) -
                W1p.value (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)) x‖ ^ 2 ∂μ
            ≤ ∫ _ : X, (δ n / 2) ^ 2 ∂μ := by
              refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) hc_int ?_
              filter_upwards [Lp.coeFn_sub (W1p.value (vn n))
                  (W1p.value (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)),
                W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (hF_cd n) (hF_M n) (hF0 n) u,
                W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk u] with x hsub h1 h2
              rw [hsub, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
              exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
                ((smoothPosPart_props (hδ n)).2.2 (W1p.value u x - k))
          _ = (δ n / 2) ^ 2 * (volume (Ω : Set X)).toReal := by
              rw [integral_const, smul_eq_mul, mul_comm]
              simp [μ, Measure.real]
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto
          (fun n ↦ ‖W1p.gradient (vn n) -
            W1p.gradient (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)‖ ^ 2) atTop (𝓝 0) := by
        have hrew (n : ℕ) :
            ‖W1p.gradient (vn n) - W1p.gradient (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)‖ ^ 2 =
            ∫ x, ‖deriv (F n) (W1p.value u x) • W1p.gradient u x -
              {y | k < W1p.value u y}.indicator (W1p.gradient u) x‖ ^ 2 ∂μ := by
          rw [← integral_norm_sq_eq_norm_sq_lp]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (W1p.gradient (vn n))
              (W1p.gradient (W1p.posPartAbove ENNReal.ofNat_ne_top hk u)),
            W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top (hF_cd n) (hF_M n) (hF0 n) u,
            W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk u] with x hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, h2]
        simp_rw [hrew]
        have hdom : Integrable (fun x ↦ 4 * ‖W1p.gradient u x‖ ^ 2) μ :=
          (Lp.memLp (W1p.gradient u)).norm.integrable_sq.const_mul 4
        have hlim0 : ∫ _ : X, (0 : ℝ) ∂μ = 0 := integral_zero _ _
        rw [← hlim0]
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ 4 * ‖W1p.gradient u x‖ ^ 2)
          (fun n ↦ by
            have h1 : AEStronglyMeasurable (fun x ↦ deriv (F n) (W1p.value u x) • W1p.gradient u x)
                μ :=
              ((contDiff_one_iff_deriv.mp (hF_cd n)).2.comp_aestronglyMeasurable
                (Lp.aestronglyMeasurable _)).smul (Lp.aestronglyMeasurable _)
            have h2 : AEStronglyMeasurable
                (fun x ↦ {y | k < W1p.value u y}.indicator (W1p.gradient u) x) μ :=
              (Lp.aestronglyMeasurable _).congr
                (W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk u)
            exact ((h1.sub h2).norm.pow 2))
          hdom
          (fun n ↦ Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hd1 : ‖deriv (F n) (W1p.value u x)‖ ≤ 1 := by
              have := hF_M n (W1p.value u x); exact_mod_cast this
            have ha : ‖deriv (F n) (W1p.value u x) • W1p.gradient u x‖ ≤ ‖W1p.gradient u x‖ := by
              rw [norm_smul]
              exact (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _)).trans_eq (one_mul _)
            have hb' : ‖{y | k < W1p.value u y}.indicator (W1p.gradient u) x‖ ≤
                ‖W1p.gradient u x‖ := by
              by_cases hx : k < W1p.value u x
              · rw [Set.indicator_of_mem (show x ∈ {y | k < W1p.value u y} from hx)]
              · rw [Set.indicator_of_notMem (show x ∉ {y | k < W1p.value u y} from hx), norm_zero]
                exact norm_nonneg _
            have htri : ‖deriv (F n) (W1p.value u x) • W1p.gradient u x -
                {y | k < W1p.value u y}.indicator (W1p.gradient u) x‖ ≤ 2 * ‖W1p.gradient u x‖ :=
              (norm_sub_le _ _).trans (by linarith)
            have hsq' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
            linarith)
          (Eventually.of_forall fun x ↦ ?_)
        have hev : ∀ᶠ n in atTop,
            ‖deriv (F n) (W1p.value u x) • W1p.gradient u x -
              {y | k < W1p.value u y}.indicator (W1p.gradient u) x‖ ^ 2 = 0 := by
          by_cases hx : k < W1p.value u x
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (W1p.value u x - k))
            refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
            have hgt : 1 ≤ (W1p.value u x - k) / δ n := by
              have h1 : 1 / (W1p.value u x - k) < (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
                linarith
              have hpos : 0 < W1p.value u x - k := sub_pos.2 hx
              have h2 := (div_lt_iff₀ hpos).1 h1
              dsimp only [δ]
              rw [div_div_eq_mul_div, div_one]
              linarith
            have hd1 : deriv (F n) (W1p.value u x) = 1 := by
              rw [hF_deriv, (hasDerivAt_smoothPosPart (hδ n) _).deriv,
                min_eq_right hgt, max_eq_right zero_le_one]
            rw [hd1, one_smul, Set.indicator_of_mem (show x ∈ {y | k < W1p.value u y} from hx),
              sub_self, norm_zero, zero_pow two_ne_zero]
          · refine Eventually.of_forall fun n ↦ ?_
            have hle : (W1p.value u x - k) / δ n ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (hδ n).le
            have hd0 : deriv (F n) (W1p.value u x) = 0 := by
              rw [hF_deriv, (hasDerivAt_smoothPosPart (hδ n) _).deriv,
                min_eq_left (hle.trans zero_le_one), max_eq_left hle]
            rw [hd0, zero_smul,
              Set.indicator_of_notMem (show x ∉ {y | k < W1p.value u y} from hx),
              sub_self, norm_zero, zero_pow two_ne_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have hTvn_lim : Tendsto (fun n ↦ T (vn n)) atTop
      (𝓝 (T (W1p.posPartAbove ENNReal.ofNat_ne_top hk u))) := (T.continuous.tendsto _).comp hvn_lim
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hTvn_lim).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂σ, ∀ i, (T (vn (ns i)) : X → ℝ) x = F (ns i) ((T u : X → ℝ) x) :=
    ae_all_iff.2 fun i ↦ frontierTrace_contDiffComp_ae hΩ hb (hF_cd (ns i)) (hF_M (ns i))
      (hF0 (ns i)) u
  filter_upwards [hns_ae, hall] with x hx heq
  have h1 : Tendsto (fun i ↦ F (ns i) ((T u : X → ℝ) x)) atTop
      (𝓝 ((T (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) : X → ℝ) x)) :=
    hx.congr fun i ↦ heq i
  have h2 : Tendsto (fun i ↦ F (ns i) ((T u : X → ℝ) x)) atTop
      (𝓝 (max ((T u : X → ℝ) x - k) 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hδ0 : Tendsto (fun i ↦ δ (ns i) / 2) atTop (𝓝 0) := by
      simpa only [δ, zero_div, Function.comp_def] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          hns.tendsto_atTop).div_const (2 : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hδ0
    rw [Real.norm_eq_abs]
    exact (smoothPosPart_props (hδ (ns i))).2.2 ((T u : X → ℝ) x - k)
  exact tendsto_nhds_unique h1 h2

end TraceTruncation

section DeGiorgiSteklovLinfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **De Giorgi fast geometric decay lemma**: if `0 ≤ Y j` satisfies
`Y (j + 1) ≤ A * B ^ j * (Y j) ^ (1 + δ)` with `A > 0`, `B > 1`, `δ > 0`, and
`A * (Y 0) ^ δ ≤ (B ^ (1 / δ))⁻¹`, then `Y j → 0`. -/
private lemma deGiorgi_geom_decay {Y : ℕ → ℝ} {A B δ : ℝ}
    (hY : ∀ j, 0 ≤ Y j) (hA : 0 < A) (hB : 1 < B) (hδ : 0 < δ)
    (hrec : ∀ j, Y (j + 1) ≤ A * B ^ j * (Y j) ^ (1 + δ))
    (hinit : A * (Y 0) ^ δ ≤ (B ^ (1 / δ))⁻¹) :
    Tendsto Y atTop (𝓝 0) := by
  let η : ℝ := (B ^ (1 / δ))⁻¹
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hη_pos : 0 < η := inv_pos.2 (Real.rpow_pos_of_pos hB0 _)
  have hη_lt1 : η < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hB (one_div_pos.2 hδ))
  have hη_pow : η ^ δ = B⁻¹ := by
    dsimp only [η]
    rw [Real.inv_rpow (Real.rpow_pos_of_pos hB0 _).le, ← Real.rpow_mul hB0.le,
      one_div_mul_cancel hδ.ne', Real.rpow_one]
  have hind : ∀ j : ℕ, Y j ≤ Y 0 * η ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (Y j) ^ (1 + δ) ≤ (Y 0 * η ^ j) ^ (1 + δ) :=
        Real.rpow_le_rpow (hY j) ih (by linarith)
      have hsplit : (Y 0 * η ^ j) ^ (1 + δ) = (Y 0) ^ δ * Y 0 * ((η ^ δ) ^ j * η ^ j) := by
        rw [Real.mul_rpow (hY 0) (pow_nonneg hη_pos.le j)]
        have hY0 : (Y 0) ^ (1 + δ) = (Y 0) ^ δ * Y 0 := by
          rcases eq_or_lt_of_le (hY 0) with h0 | hpos
          · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
          · rw [Real.rpow_add hpos, Real.rpow_one, mul_comm]
        have hηj : (η ^ j) ^ (1 + δ) = (η ^ δ) ^ j * η ^ j := by
          rw [Real.rpow_add (pow_pos hη_pos j), Real.rpow_one, mul_comm]
          congr 1
          rw [← Real.rpow_natCast η j, ← Real.rpow_mul hη_pos.le, mul_comm (j : ℝ) δ,
            Real.rpow_mul hη_pos.le, Real.rpow_natCast]
        rw [hY0, hηj]
      have hcancel : B ^ j * (η ^ δ) ^ j = 1 := by
        rw [hη_pow, ← mul_pow, mul_inv_cancel₀ hB0.ne', one_pow]
      calc Y (j + 1) ≤ A * B ^ j * (Y j) ^ (1 + δ) := hrec j
        _ ≤ A * B ^ j * (Y 0 * η ^ j) ^ (1 + δ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (A * (Y 0) ^ δ) * Y 0 * (B ^ j * (η ^ δ) ^ j) * η ^ j := by rw [hsplit]; ring
        _ = (A * (Y 0) ^ δ) * (Y 0 * η ^ j) := by rw [hcancel, mul_one]; ring
        _ ≤ η * (Y 0 * η ^ j) :=
            mul_le_mul_of_nonneg_right hinit (mul_nonneg (hY 0) (pow_nonneg hη_pos.le j))
        _ = Y 0 * η ^ (j + 1) := by rw [pow_succ]; ring
  refine squeeze_zero hY hind ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le hη_lt1).const_mul (Y 0)

/-- Monotonicity of `L²` norms of positive-part truncations at increasing thresholds. -/
private lemma lp_posPart_norm_sq_mono
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g₁ g₂ : Lp ℝ 2 μ} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂)
    (h₁ : (g₁ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - k₁) 0)
    (h₂ : (g₂ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - k₂) 0) :
    ‖g₂‖ ^ 2 ≤ ‖g₁‖ ^ 2 := by
  rw [← integral_norm_sq_eq_norm_sq_lp, ← integral_norm_sq_eq_norm_sq_lp]
  refine integral_mono_ae ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq) ?_
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂, Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (le_max_right _ _)]
  exact (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).2 (max_le_max_right 0 (by linarith))

/-- De Giorgi pairing bound between `f` and its `(j+1)`-th positive-part truncation. -/
private lemma lp_posPart_inner_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g₁ g₂ : Lp ℝ 2 μ} {M : ℝ} (hM : 0 < M) (j : ℕ)
    (h₁ : (g₁ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - M * (1 - (1 / 2 : ℝ) ^ j)) 0)
    (h₂ : (g₂ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - M * (1 - (1 / 2 : ℝ) ^ (j + 1))) 0) :
    ⟪f, g₂⟫_ℝ ≤ (2 : ℝ) ^ (j + 2) * ‖g₁‖ ^ 2 := by
  set k₁ : ℝ := M * (1 - (1 / 2 : ℝ) ^ j)
  set k₂ : ℝ := M * (1 - (1 / 2 : ℝ) ^ (j + 1))
  have hk₂_nn : 0 ≤ k₂ := mul_nonneg hM.le (sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num)))
  have hk_le : k₁ ≤ k₂ := by
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
    dsimp only [k₁, k₂]; nlinarith
  have hgap : k₂ - k₁ = M * (1 / 2 : ℝ) ^ (j + 1) := by dsimp only [k₁, k₂]; rw [pow_succ]; ring
  have hk₂_lt : k₂ < M := by
    dsimp only [k₂]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j + 1)]
  rw [L2.inner_def, ← integral_norm_sq_eq_norm_sq_lp, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _)
    (((Lp.memLp _).norm.integrable_sq).const_mul _) ?_
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, Real.norm_of_nonneg (le_max_right _ _)]
  set t : ℝ := (f : X → ℝ) x
  by_cases ht : t ≤ k₂
  · rw [max_eq_right (sub_nonpos.2 ht), zero_mul]; positivity
  · push Not at ht
    have ht₁ : k₁ < t := hk_le.trans_lt ht
    rw [max_eq_left (sub_nonneg.2 ht.le), max_eq_left (sub_nonneg.2 ht₁.le)]
    have hM_le : M ≤ (2 : ℝ) ^ (j + 1) * (t - k₁) := by
      have hsub : M * (1 / 2 : ℝ) ^ (j + 1) < t - k₁ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub.le (pow_nonneg zero_le_two (j + 1))
      have hcancel : (2 : ℝ) ^ (j + 1) * (M * (1 / 2 : ℝ) ^ (j + 1)) = M := by
        rw [mul_comm M, ← mul_assoc, ← mul_pow]; norm_num
      linarith
    have ht_le : t ≤ (2 : ℝ) ^ (j + 2) * (t - k₁) := by
      have h3 : (1 : ℝ) + (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + 2) := by
        rw [pow_succ (2 : ℝ) (j + 1)]
        linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j + 1)]
      nlinarith [sub_pos.2 ht₁]
    have h1 : (t - k₂) * t ≤ (t - k₁) * ((2 : ℝ) ^ (j + 2) * (t - k₁)) :=
      mul_le_mul (by linarith) ht_le (by linarith) (sub_nonneg.2 ht₁.le)
    linarith

/-- Generic Hölder + Chebyshev De Giorgi step on an `L²` function with an `L^q` (`q > 2`) bound. -/
private lemma lp_deGiorgi_step_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g₁ g₂ : Lp ℝ 2 μ} {q M R : ℝ} (hq : 2 < q) (hM : 0 < M) (hR : 0 ≤ R) (j : ℕ)
    (h₁ : (g₁ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - M * (1 - (1 / 2 : ℝ) ^ j)) 0)
    (h₂ : (g₂ : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - M * (1 - (1 / 2 : ℝ) ^ (j + 1))) 0)
    (hLq : ∫⁻ x, ENNReal.ofReal (|(g₂ : X → ℝ) x| ^ q) ∂μ ≤ ENNReal.ofReal R) :
    ‖g₂‖ ^ 2 ≤ R ^ (2 / q) * ((4 : ℝ) ^ ((q - 2) / q) * ((4 : ℝ) ^ ((q - 2) / q)) ^ j *
      M ^ (-2 * ((q - 2) / q)) * (‖g₁‖ ^ 2) ^ ((q - 2) / q)) := by
  let g : X → ℝ := f
  let k₁ : ℝ := M * (1 - (1 / 2 : ℝ) ^ j)
  let k₂ : ℝ := M * (1 - (1 / 2 : ℝ) ^ (j + 1))
  let p₁ : ℝ := q / 2
  let p₂ : ℝ := q / (q - 2)
  let δ : ℝ := (q - 2) / q
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  have hp₁₂ : p₁.HolderConjugate p₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨by dsimp only [p₁]; linarith, ?_⟩
    dsimp only [p₁, p₂]; field_simp; ring
  have h1p₁ : 1 / p₁ = 2 / q := by dsimp only [p₁]; field_simp
  have h1p₂ : 1 / p₂ = δ := by dsimp only [p₂, δ]; field_simp
  let Aset : Set X := {x | k₂ < g x}
  have hA_meas : NullMeasurableSet Aset μ :=
    (Lp.aestronglyMeasurable f).aemeasurable.nullMeasurable (measurableSet_Ioi (a := k₂))
  have hY₂_eq : ENNReal.ofReal (‖g₂‖ ^ 2) =
      ∫⁻ x, ENNReal.ofReal (max (g x - k₂) 0 ^ 2) *
        Aset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
    have h1 : ‖g₂‖ ^ 2 = ∫ x, max (g x - k₂) 0 ^ 2 ∂μ := by
      rw [← integral_norm_sq_eq_norm_sq_lp]
      refine integral_congr_ae (h₂.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Real.norm_of_nonneg (le_max_right _ _)]
    have hint : Integrable (fun x ↦ max (g x - k₂) 0 ^ 2) μ := by
      refine ((Lp.memLp g₂).norm.integrable_sq).congr ?_
      filter_upwards [h₂] with x hx
      rw [hx, Real.norm_of_nonneg (le_max_right _ _)]
    rw [h1, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Aset
    · simp [indicator_of_mem hx]
    · have hle : g x ≤ k₂ := not_lt.1 hx
      simp [indicator_of_notMem hx, max_eq_right (sub_nonpos.2 hle)]
  have hf_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (max (g x - k₂) 0 ^ 2)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((continuous_id.sub continuous_const).max continuous_const).pow 2
        ).comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).aemeasurable
  have hg_aem : AEMeasurable (Aset.indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    aemeasurable_const.indicator₀ hA_meas
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp₁₂ hf_aem hg_aem
  have hF1 : (∫⁻ x, ENNReal.ofReal (max (g x - k₂) 0 ^ 2) ^ p₁ ∂μ) ^ (1 / p₁) ≤
      ENNReal.ofReal (R ^ (2 / q)) := by
    have hp₁_nn : 0 ≤ p₁ := by dsimp only [p₁]; linarith
    have hpow_congr :
        ∫⁻ x, ENNReal.ofReal (max (g x - k₂) 0 ^ 2) ^ p₁ ∂μ =
        ∫⁻ x, ENNReal.ofReal (|(g₂ : X → ℝ) x| ^ q) ∂μ := by
      refine lintegral_congr_ae (h₂.symm.mono fun x hx ↦ ?_)
      dsimp only at hx ⊢
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp₁_nn,
        ← Real.rpow_natCast (max (g x - k₂) 0) 2,
        ← Real.rpow_mul (le_max_right _ _), ← hx, abs_of_nonneg (le_max_right _ _)]
      congr 2; dsimp only [p₁]; push_cast; ring
    rw [hpow_congr, h1p₁]
    refine (ENNReal.rpow_le_rpow hLq (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hR (by positivity)]
  have hF2 : (∫⁻ x, Aset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ p₂ ∂μ) ^ (1 / p₂) ≤
      ENNReal.ofReal ((4 : ℝ) ^ δ * ((4 : ℝ) ^ δ) ^ j * M ^ (-2 * δ) * (‖g₁‖ ^ 2) ^ δ) := by
    have hind_pow (x : X) :
        Aset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ p₂ = Aset.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      by_cases hx : x ∈ Aset
      · simp [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp₁₂.symm.pos]
    simp_rw [hind_pow]
    rw [lintegral_indicator₀ hA_meas, setLIntegral_one, h1p₂]
    have hcheb : μ Aset ≤ ENNReal.ofReal (((4 : ℝ) ^ (j + 1) / M ^ 2) * ‖g₁‖ ^ 2) := by
      have hgap : k₂ - k₁ = M * (1 / 2 : ℝ) ^ (j + 1) := by dsimp only [k₁, k₂]; rw [pow_succ]; ring
      have hc_pos : 0 < (M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2 := by positivity
      have h1 : ENNReal.ofReal ((M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2) * μ Aset ≤
          ENNReal.ofReal (‖g₁‖ ^ 2) := by
        have hY1 : ENNReal.ofReal (‖g₁‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (max (g x - k₁) 0 ^ 2) ∂μ := by
          have h1' : ‖g₁‖ ^ 2 = ∫ x, max (g x - k₁) 0 ^ 2 ∂μ := by
            rw [← integral_norm_sq_eq_norm_sq_lp]
            refine integral_congr_ae (h₁.mono fun x hx ↦ ?_)
            dsimp only
            rw [hx, Real.norm_of_nonneg (le_max_right _ _)]
          have hint' : Integrable (fun x ↦ max (g x - k₁) 0 ^ 2) μ := by
            refine ((Lp.memLp g₁).norm.integrable_sq).congr ?_
            filter_upwards [h₁] with x hx
            rw [hx, Real.norm_of_nonneg (le_max_right _ _)]
          rw [h1', ofReal_integral_eq_lintegral_ofReal hint'
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        rw [hY1, ← setLIntegral_const, ← lintegral_indicator₀ hA_meas]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ Aset
        · rw [indicator_of_mem hx]
          refine ENNReal.ofReal_le_ofReal ?_
          have hgt : M * (1 / 2 : ℝ) ^ (j + 1) ≤ max (g x - k₁) 0 := by
            have : k₂ < g x := hx
            exact (by linarith : M * (1 / 2 : ℝ) ^ (j + 1) ≤ g x - k₁).trans (le_max_left _ _)
          exact (sq_le_sq₀ (by positivity) (le_max_right _ _)).2 hgt
        · rw [indicator_of_notMem hx]; exact zero_le
      have hinv : ((M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2)⁻¹ = (4 : ℝ) ^ (j + 1) / M ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
        norm_num; field_simp
        rw [← mul_pow]; norm_num
      calc μ Aset = (ENNReal.ofReal ((M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2))⁻¹ *
            (ENNReal.ofReal ((M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2) * μ Aset) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal ((M * (1 / 2 : ℝ) ^ (j + 1)) ^ 2))⁻¹ * ENNReal.ofReal (‖g₁‖ ^ 2) :=
            mul_le_mul_right h1 _
        _ = ENNReal.ofReal (((4 : ℝ) ^ (j + 1) / M ^ 2) * ‖g₁‖ ^ 2) := by
            rw [← ENNReal.ofReal_inv_of_pos hc_pos, hinv,
              ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.rpow_le_rpow hcheb hδ_pos.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.div_rpow (by positivity) (sq_nonneg M),
      ← Real.rpow_natCast (4 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le,
      div_eq_mul_inv, ← Real.rpow_neg hM.le]
    have h4_eq : (4 : ℝ) ^ ((j + 1 : ℕ) * δ) = (4 : ℝ) ^ δ * ((4 : ℝ) ^ δ) ^ j := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.rpow_add (by norm_num),
        mul_comm (j : ℝ) δ, Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_comm]
    have hM_eq : M ^ (-((2 : ℕ) * δ)) = M ^ (-2 * δ) := by push_cast; ring_nf
    rw [h4_eq, hM_eq]
  have hprod := hY₂_eq.trans_le (hholder.trans (mul_le_mul' hF1 hF2))
  rwa [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hprod

/-- Energy estimate on the De Giorgi boundary level sets `k_j = M (1 - 2^{-j})`:
`c_rob * ‖w (j + 1)‖^2 ≤ (σ + 1) * 2^(j + 2) * Y j`. -/
private lemma deGiorgi_steklov_energy_step
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {c_rob : ℝ} (hc_rob : ∀ v : W1p volume Ω 2,
      c_rob * ‖v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 +
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ^ 2)
    {σ : ℝ} (hσ : 0 ≤ σ) {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u)
    {M : ℝ} (hM : 0 < M) (j : ℕ)
    (hk1 : 0 ≤ M * (1 - (1 / 2 : ℝ) ^ j))
    (hk2 : 0 ≤ M * (1 - (1 / 2 : ℝ) ^ (j + 1))) :
    c_rob * ‖W1p.posPartAbove ENNReal.ofNat_ne_top hk2 u‖ ^ 2 ≤
      (σ + 1) * (2 : ℝ) ^ (j + 2) *
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
          (W1p.posPartAbove ENNReal.ofNat_ne_top hk1 u)‖ ^ 2 := by
  let w₁ := W1p.posPartAbove ENNReal.ofNat_ne_top hk1 u
  let w₂ := W1p.posPartAbove ENNReal.ofNat_ne_top hk2 u
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hgrad_eq : ‖W1p.gradient w₂‖ ^ 2 = ⟪W1p.gradient u, W1p.gradient w₂⟫_ℝ := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hk2 u] with x hx
    rw [hx]
    by_cases hx' : M * (1 - (1 / 2 : ℝ) ^ (j + 1)) < W1p.value u x
    · rw [Set.indicator_of_mem (show x ∈ {y | M * (1 - (1 / 2 : ℝ) ^ (j + 1)) < W1p.value u y}
        from hx'), real_inner_self_eq_norm_sq]
    · rw [Set.indicator_of_notMem (show x ∉ {y | M * (1 - (1 / 2 : ℝ) ^ (j + 1)) < W1p.value u y}
        from hx'), norm_zero, zero_pow two_ne_zero, inner_zero_right]
  have htr₁ := frontierTrace_posPartAbove_ae hΩ hb hk1 u
  have htr₂ := frontierTrace_posPartAbove_ae hΩ hb hk2 u
  have hk_le : M * (1 - (1 / 2 : ℝ) ^ j) ≤ M * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
    nlinarith
  have hY_mono : ‖T w₂‖ ^ 2 ≤ ‖T w₁‖ ^ 2 := lp_posPart_norm_sq_mono hk_le htr₁ htr₂
  have hpair_le : ⟪T u, T w₂⟫_ℝ ≤ (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 :=
    lp_posPart_inner_le hM j htr₁ htr₂
  have hgrad_le : ‖W1p.gradient w₂‖ ^ 2 ≤ σ * (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 := by
    have heig : ⟪W1p.gradient u, W1p.gradient w₂⟫_ℝ = σ * ⟪T u, T w₂⟫_ℝ :=
      ((isSteklovEigenfunction_iff hΩ hb σ u).1 hu).2 w₂
    rw [hgrad_eq, heig, mul_assoc]
    exact mul_le_mul_of_nonneg_left hpair_le hσ
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hY_le : ‖T w₂‖ ^ 2 ≤ (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 :=
    hY_mono.trans (le_mul_of_one_le_left (sq_nonneg _) h1le)
  calc c_rob * ‖w₂‖ ^ 2
      ≤ ‖W1p.gradient w₂‖ ^ 2 + ‖T w₂‖ ^ 2 := hc_rob w₂
    _ ≤ σ * (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 + (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 :=
        add_le_add hgrad_le hY_le
    _ = (σ + 1) * (2 : ℝ) ^ (j + 2) * ‖T w₁‖ ^ 2 := by ring

/-- If the `L²` norms of positive-part truncations `max (f - k j) 0` (with `k j ≤ M`) tend to `0`,
then `f ≤ M` almost everywhere. -/
private lemma ae_le_of_tendsto_posPart_norm_sq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Lp ℝ 2 μ} {g : ℕ → Lp ℝ 2 μ} {gM : Lp ℝ 2 μ} {k : ℕ → ℝ} {M : ℝ}
    (hk_le : ∀ j, k j ≤ M)
    (hg : ∀ j, (g j : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - k j) 0)
    (hgM : (gM : X → ℝ) =ᵐ[μ] fun x ↦ max ((f : X → ℝ) x - M) 0)
    (hlim : Tendsto (fun j ↦ ‖g j‖ ^ 2) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, (f : X → ℝ) x ≤ M := by
  have hint_le (j : ℕ) : ‖gM‖ ^ 2 ≤ ‖g j‖ ^ 2 :=
    lp_posPart_norm_sq_mono (hk_le j) (hg j) hgM
  have hnorm0 : ‖gM‖ ^ 2 = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hint_le)) (sq_nonneg _)
  have hgM0 : gM = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
  filter_upwards [hgM, (Lp.ext_iff.1 hgM0).trans (Lp.coeFn_zero ℝ 2 μ)] with x h1 h2
  have hm0 : max ((f : X → ℝ) x - M) 0 = 0 := h1.symm.trans h2
  linarith [le_max_left ((f : X → ℝ) x - M) 0]

/-- One-sided essential upper bound on `W1p.frontierTrace u` for a Steklov eigenfunction `u`. -/
private lemma exists_ae_frontierTrace_le_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᵐ x ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u : WithLp 2 (ℝ × E) → ℝ) x ≤ M := by
  let X := WithLp 2 (ℝ × E)
  let σ_m := frontierSurfaceMeasure (Ω : Set X)
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hσ : 0 ≤ σ := nonneg_of_isSteklovEigenvalue ((isSteklovEigenvalue_def hΩ hb σ).mpr ⟨u, hu⟩)
  obtain ⟨c_rob, hc_rob_pos, hc_rob⟩ :=
    isCoercive_robinSteklovFormL hΩ hb hconn hne one_pos
  have hc_rob' (v : W1p volume Ω 2) : c_rob * ‖v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 + ‖T v‖ ^ 2 := by
    have h := hc_rob v
    rw [robinSteklovFormL_self_eq, one_mul] at h
    linarith [show c_rob * ‖v‖ * ‖v‖ = c_rob * ‖v‖ ^ 2 by ring]
  let q : ℝ := 2 + 1 / (2 * (finrank ℝ X : ℝ))
  have hd_pos : (0 : ℝ) < (finrank ℝ X : ℝ) := Nat.cast_pos.2 Module.finrank_pos
  have hq_gt2 : 2 < q := by
    have hpos : (0 : ℝ) < 1 / (2 * (finrank ℝ X : ℝ)) := by positivity
    dsimp only [q]; linarith
  have hq_sub : (2 : ℝ≥0∞)⁻¹ <
      (ENNReal.ofReal (2 * (q - 1)))⁻¹ + (finrank ℝ X : ℝ≥0∞)⁻¹ := by
    have hs_pos : 0 < 2 * (q - 1) := by linarith
    have h2_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp
    have hs_eq : (ENNReal.ofReal (2 * (q - 1)))⁻¹ = ENNReal.ofReal (1 / (2 * (q - 1))) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hs_pos]
    have hd_eq : (finrank ℝ X : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (finrank ℝ X : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hd_pos, ENNReal.ofReal_natCast]
    rw [h2_eq, hs_eq, hd_eq,
      ← ENNReal.ofReal_add (div_nonneg zero_le_one hs_pos.le) (div_nonneg zero_le_one hd_pos.le),
      ENNReal.ofReal_lt_ofReal_iff
        (add_pos (div_pos zero_lt_one hs_pos) (div_pos zero_lt_one hd_pos))]
    have hq_eq : 2 * (q - 1) = 2 + 1 / (finrank ℝ X : ℝ) := by dsimp only [q]; field_simp; ring
    rw [hq_eq]
    have hdenom : (0 : ℝ) < 2 * (2 + 1 / (finrank ℝ X : ℝ)) * (finrank ℝ X : ℝ) := by positivity
    have hnum : (0 : ℝ) < 3 + 2 / (finrank ℝ X : ℝ) := by positivity
    have hdiff : 1 / (2 + 1 / (finrank ℝ X : ℝ)) + 1 / (finrank ℝ X : ℝ) - 1 / 2 =
        (3 + 2 / (finrank ℝ X : ℝ)) /
          (2 * (2 + 1 / (finrank ℝ X : ℝ)) * (finrank ℝ X : ℝ)) := by
      field_simp; ring
    linarith [div_pos hnum hdenom]
  obtain ⟨Kq, hKq_pos, hKq⟩ :=
    PaperLib.exists_supercritical_frontierTrace_lintegral_bound hΩ hb hq_gt2 hq_sub
  let δ : ℝ := (q - 2) / q
  have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
  let B : ℝ := 2 * (4 : ℝ) ^ δ
  have hB_gt1 : 1 < B := by
    have h4 : (1 : ℝ) < (4 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ_pos
    dsimp only [B]; linarith
  let C_base : ℝ := 4 * (4 : ℝ) ^ δ * Kq ^ (2 / q) * c_rob⁻¹ * (σ + 1)
  have hC_base_pos : 0 < C_base := by positivity
  let Y0 : ℝ := ‖T (W1p.posPartAbove ENNReal.ofNat_ne_top (le_refl 0) u)‖ ^ 2
  let M : ℝ := max 1 ((C_base * Y0 ^ δ * B ^ (1 / δ)) ^ (1 / (2 * δ)))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let k : ℕ → ℝ := fun m ↦ M * (1 - (1 / 2 : ℝ) ^ m)
  have hk (m : ℕ) : 0 ≤ k m := mul_nonneg hM_pos.le (sub_nonneg.2
    (pow_le_one₀ (by norm_num) (by norm_num)))
  let w : ℕ → W1p volume Ω 2 := fun m ↦ W1p.posPartAbove ENNReal.ofNat_ne_top (hk m) u
  let Y : ℕ → ℝ := fun m ↦ ‖T (w m)‖ ^ 2
  have hY0_eq : Y 0 = Y0 := by
    have hw0 : w 0 = W1p.posPartAbove ENNReal.ofNat_ne_top (le_refl 0) u := by
      refine W1p.ext_value (Lp.ext ?_)
      have h0 : k 0 = 0 := by dsimp only [k]; norm_num
      filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top (hk 0) u,
        W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top (le_refl 0) u] with x h1 h2
      rw [h1, h2, h0]
    dsimp only [Y, Y0]
    rw [hw0]
  have hrec (j : ℕ) : Y (j + 1) ≤ (C_base * M ^ (-2 * δ)) * B ^ j * (Y j) ^ (1 + δ) := by
    have htr_j := frontierTrace_posPartAbove_ae hΩ hb (hk j) u
    have htr_j1 := frontierTrace_posPartAbove_ae hΩ hb (hk (j + 1)) u
    have hstep := lp_deGiorgi_step_bound hq_gt2 hM_pos (by positivity) j htr_j htr_j1
      (hKq (w (j + 1)))
    have hw_sq : ‖w (j + 1)‖ ^ 2 ≤ c_rob⁻¹ * (σ + 1) * (2 : ℝ) ^ (j + 2) * Y j := by
      have hen := deGiorgi_steklov_energy_step hΩ hb hc_rob' hσ hu hM_pos j (hk j) (hk (j + 1))
      have hmul := mul_le_mul_of_nonneg_left hen (inv_nonneg.2 hc_rob_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hc_rob_pos.ne', one_mul] at hmul
      linarith
    have hR_le : (Kq * ‖w (j + 1)‖ ^ q) ^ (2 / q) ≤
        Kq ^ (2 / q) * (c_rob⁻¹ * (σ + 1) * (2 : ℝ) ^ (j + 2) * Y j) := by
      rw [Real.mul_rpow hKq_pos.le (Real.rpow_nonneg (norm_nonneg _) q),
        ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 (by linarith : q ≠ 0), Real.rpow_two]
      exact mul_le_mul_of_nonneg_left hw_sq (by positivity)
    have hstep' : Y (j + 1) ≤ (Kq * ‖w (j + 1)‖ ^ q) ^ (2 / q) *
        ((4 : ℝ) ^ δ * ((4 : ℝ) ^ δ) ^ j * M ^ (-2 * δ) * (Y j) ^ δ) := hstep
    have hbound := hstep'.trans (mul_le_mul_of_nonneg_right hR_le (by positivity))
    refine hbound.trans_eq ?_
    have hYj_pow : (Y j) ^ (1 + δ) = Y j * (Y j) ^ δ := by
      rcases eq_or_lt_of_le (sq_nonneg ‖T (w j)‖) with h0 | hpos
      · have h0' : Y j = 0 := h0.symm
        rw [h0', zero_mul, Real.zero_rpow (by linarith)]
      · rw [Real.rpow_add hpos, Real.rpow_one]
    have h2_eq : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
    have hB_eq : B ^ j = (2 : ℝ) ^ j * ((4 : ℝ) ^ δ) ^ j := mul_pow 2 ((4 : ℝ) ^ δ) j
    rw [hYj_pow, h2_eq, hB_eq]
    dsimp only [C_base]
    ring
  have hinit : (C_base * M ^ (-2 * δ)) * (Y 0) ^ δ ≤ (B ^ (1 / δ))⁻¹ := by
    rw [hY0_eq]
    have hM_ge : (C_base * Y0 ^ δ * B ^ (1 / δ)) ^ (1 / (2 * δ)) ≤ M := le_max_right _ _
    have hM_pow : C_base * Y0 ^ δ * B ^ (1 / δ) ≤ M ^ (2 * δ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hM_ge (by positivity : 0 ≤ 2 * δ)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : 2 * δ ≠ 0),
        Real.rpow_one] at h1
    have hneg : M ^ (-2 * δ) = (M ^ (2 * δ))⁻¹ := by
      rw [show (-2 : ℝ) * δ = -(2 * δ) by ring, Real.rpow_neg hM_pos.le]
    rw [hneg]
    have hBpow_pos : 0 < B ^ (1 / δ) := Real.rpow_pos_of_pos (zero_lt_one.trans hB_gt1) _
    have hMpow_pos : 0 < M ^ (2 * δ) := Real.rpow_pos_of_pos hM_pos _
    rw [mul_comm C_base, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hMpow_pos]
    have h2 := mul_le_mul_of_nonneg_right hM_pow (inv_nonneg.2 hBpow_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hBpow_pos.ne', mul_one] at h2
    linarith
  have hY_lim : Tendsto Y atTop (𝓝 0) :=
    deGiorgi_geom_decay (fun j ↦ sq_nonneg _) (by positivity) hB_gt1 hδ_pos hrec hinit
  refine ⟨M, hM_pos, ae_le_of_tendsto_posPart_norm_sq_zero (f := T u) (g := fun j ↦ T (w j))
    (gM := T (W1p.posPartAbove ENNReal.ofNat_ne_top hM_pos.le u))
    (fun j ↦ by dsimp only [k]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j])
    (fun j ↦ frontierTrace_posPartAbove_ae hΩ hb (hk j) u)
    (frontierTrace_posPartAbove_ae hΩ hb hM_pos.le u) hY_lim⟩

/-- **Boundary trace `L^\infty` bound for Steklov eigenfunctions**: on a bounded connected Lipschitz
domain `\Omega \subset \mathbb{R} \times E`, every Steklov eigenfunction `u` has essentially
bounded frontier trace on `\partial\Omega`. -/
theorem exists_ae_abs_frontierTrace_le_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u) :
    ∃ M : ℝ, 0 < M ∧
      ∀ᵐ x ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))),
        |(W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) x| ≤ M := by
  have hneg : IsSteklovEigenfunction hΩ hb σ (-u) := by
    rw [isSteklovEigenfunction_iff] at hu ⊢
    refine ⟨neg_ne_zero.2 hu.1, fun v ↦ ?_⟩
    rw [map_neg, inner_neg_left, map_neg, inner_neg_left, mul_neg, hu.2 v]
  obtain ⟨M₁, hM₁, h1⟩ := exists_ae_frontierTrace_le_of_isSteklovEigenfunction hΩ hb hconn hne hu
  obtain ⟨M₂, hM₂, h2⟩ := exists_ae_frontierTrace_le_of_isSteklovEigenfunction hΩ hb hconn hne hneg
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), ?_⟩
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hTneg : (T (-u) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)]
      fun x ↦ -((T u : WithLp 2 (ℝ × E) → ℝ) x) := by
    rw [map_neg]; exact Lp.coeFn_neg (T u)
  filter_upwards [h1, h2, hTneg] with x hx1 hx2 hxn
  rw [hxn] at hx2
  rw [abs_le]
  exact ⟨by linarith [le_max_right M₁ M₂], hx1.trans (le_max_left M₁ M₂)⟩

/-- One-sided interior maximum principle for a Steklov eigenfunction with trace bounded above
by `M`. -/
private lemma ae_value_le_of_ae_frontierTrace_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ M : ℝ} (hM : 0 ≤ M) {v : W1p volume Ω 2} (hv : IsSteklovEigenfunction hΩ hb σ v)
    (htr_le : ∀ᵐ x ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))),
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v :
        WithLp 2 (ℝ × E) → ℝ) x ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), W1p.value v x ≤ M := by
  obtain ⟨c_rob, hc_rob_pos, hc_rob⟩ := isCoercive_robinSteklovFormL hΩ hb hconn hne one_pos
  let X := WithLp 2 (ℝ × E)
  let σ_m := frontierSurfaceMeasure (Ω : Set X)
  let w := W1p.posPartAbove ENNReal.ofNat_ne_top hM v
  let T := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have htr_w : (T w : X → ℝ) =ᵐ[σ_m] fun x ↦ max ((T v : X → ℝ) x - M) 0 :=
    frontierTrace_posPartAbove_ae hΩ hb hM v
  have htr_le' : ∀ᵐ x ∂σ_m, (T v : X → ℝ) x ≤ M := htr_le
  have hTw0 : T w = 0 := by
    refine Lp.ext ?_
    filter_upwards [htr_w, htr_le', Lp.coeFn_zero ℝ 2 σ_m] with x hx hle h0
    rw [hx, h0, Pi.zero_apply, max_eq_right (sub_nonpos.2 hle)]
  have hgrad0 : ‖W1p.gradient w‖ ^ 2 = 0 := by
    have heq : ‖W1p.gradient w‖ ^ 2 = ⟪W1p.gradient v, W1p.gradient w⟫_ℝ := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hM v] with x hx
      rw [hx]
      by_cases hx' : M < W1p.value v x
      · rw [Set.indicator_of_mem (show x ∈ {y | M < W1p.value v y} from hx'),
          real_inner_self_eq_norm_sq]
      · rw [Set.indicator_of_notMem (show x ∉ {y | M < W1p.value v y} from hx'),
          norm_zero, zero_pow two_ne_zero, inner_zero_right]
    have heig : ⟪W1p.gradient v, W1p.gradient w⟫_ℝ = σ * ⟪T v, T w⟫_ℝ :=
      ((isSteklovEigenfunction_iff hΩ hb σ v).1 hv).2 w
    rw [heq, heig, hTw0, inner_zero_right, mul_zero]
  have hw0 : w = 0 := by
    have h := hc_rob w
    rw [robinSteklovFormL_self_eq, hgrad0] at h
    have hTn0 : ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w‖ = 0 := by
      change ‖T w‖ = 0
      rw [hTw0, norm_zero]
    rw [hTn0, zero_pow two_ne_zero, mul_zero, add_zero] at h
    by_contra hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    linarith [mul_pos (mul_pos hc_rob_pos hpos) hpos]
  have hval0 : W1p.value w = 0 := by
    rw [hw0, map_zero]
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hM v,
    (Lp.ext_iff.1 hval0).trans (Lp.coeFn_zero ℝ 2 _)] with x h1 h2
  have hm0 : max (W1p.value v x - M) 0 = 0 := h1.symm.trans h2
  linarith [le_max_left (W1p.value v x - M) 0]

/-- **Interior `L^\infty` bound for Steklov eigenfunctions**: on a bounded connected Lipschitz
domain `\Omega \subset \mathbb{R} \times E`, every Steklov eigenfunction `u` satisfies
`|W1p.value u| \le M` a.e. on `\Omega` with the same `M` bounding its frontier trace. -/
theorem exists_ae_abs_value_le_of_isSteklovEigenfunction
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hb σ u) :
    ∃ M : ℝ, 0 < M ∧
      (∀ᵐ x ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))),
        |(W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) x| ≤ M) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), |W1p.value u x| ≤ M) := by
  obtain ⟨M, hM, hbd⟩ := exists_ae_abs_frontierTrace_le_of_isSteklovEigenfunction hΩ hb hconn hne hu
  have hneg : IsSteklovEigenfunction hΩ hb σ (-u) := by
    rw [isSteklovEigenfunction_iff] at hu ⊢
    refine ⟨neg_ne_zero.2 hu.1, fun v ↦ ?_⟩
    rw [map_neg, inner_neg_left, map_neg, inner_neg_left, mul_neg, hu.2 v]
  have hpos_bd := ae_value_le_of_ae_frontierTrace_le hΩ hb hconn hne hM.le hu
    (hbd.mono fun x hx ↦ (le_abs_self _).trans hx)
  have hneg_tr : ∀ᵐ x ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))),
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (-u) :
        WithLp 2 (ℝ × E) → ℝ) x ≤ M := by
    have hTneg : (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (-u) :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set _)]
        fun x ↦ -((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
          WithLp 2 (ℝ × E) → ℝ) x) := by
      rw [map_neg]; exact Lp.coeFn_neg _
    filter_upwards [hbd, hTneg] with x hx hxn
    rw [hxn]; linarith [neg_le_abs ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
      WithLp 2 (ℝ × E) → ℝ) x)]
  have hneg_bd := ae_value_le_of_ae_frontierTrace_le hΩ hb hconn hne hM.le hneg hneg_tr
  have hval_neg : (W1p.value (-u) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ -(W1p.value u x) := by
    rw [map_neg]; exact Lp.coeFn_neg _
  refine ⟨M, hM, hbd, ?_⟩
  filter_upwards [hpos_bd, hneg_bd, hval_neg] with x hp hn hvn
  rw [hvn] at hn
  exact abs_le.2 ⟨by linarith, hp⟩

end DeGiorgiSteklovLinfty

end TauCeti
