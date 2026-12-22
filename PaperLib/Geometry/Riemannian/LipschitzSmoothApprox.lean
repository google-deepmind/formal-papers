/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldHolder
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import PaperLib.Analysis.Convolution.HolderMollifier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Greene–Wu Smooth Approximation, Riemannian $C^1$ Normed Spaces, and Prescribed Finite Zero Loci

This module develops global smooth approximation and $C^1$ functional analysis on compact smooth
Riemannian manifolds without boundary, together with smooth realization of finite zero sets and
Lipschitz embeddings of chart-based $C^{s,\alpha}$ Banach spaces:

1. **Greene–Wu smooth approximation of Lipschitz functions**: every $L$-Lipschitz function on a
   compact smooth Riemannian manifold without boundary is uniformly approximated within
   $\varepsilon$ by a smooth function whose Riemannian differential norm is everywhere at most
   $L + \varepsilon$.
2. **Intrinsic Riemannian $C^1$ normed space**: `RiemannianC1Space I M` equips $C^1(M, \mathbb{R})$
   with the intrinsic norm $\|u\| = \sup_{x \in M} |u(x)| + \sup_{x \in M} \|du_x\|$, together with
   its normed vector space structure, Greene–Wu smooth density, and contractive continuous linear
   embedding into `TauCeti.HolderSpace 1 M ℝ`.
3. **Smooth functions with prescribed finite zero locus**: on any finite-dimensional Hausdorff
   smooth manifold without boundary, every finite subset $O$ is the exact zero set of a nonnegative
   smooth function.
4. **Lipschitz embedding of `ManifoldCkHolder`**: for $s \ge 1$, every chart-regular $C^{s,\alpha}$
   function embeds continuously linearly into `RiemannianC1Space I M` and
   `TauCeti.HolderSpace 1 M ℝ`.
5. **Non-vacuity witnesses**: explicit realization on the compact round unit circle equipped with
   its induced Riemannian distance.

## Main declarations

* `TauCeti.Manifold.norm_mfderiv_eq_norm_mvfderiv`,
  `TauCeti.Manifold.norm_mfderiv_eq_norm_mgradient`,
  `TauCeti.Manifold.continuous_norm_mfderiv`: identification of the Riemannian operator norm of
  `mfderiv I 𝓘(ℝ, ℝ) f x` with `‖mvfderiv I f x‖` and `‖mgradient I f x‖`, and its continuity.
* `TauCeti.Manifold.exists_contMDiff_approx_of_lipschitzWith`: Greene–Wu smooth approximation of
  Lipschitz functions on compact smooth Riemannian manifolds without boundary.
* `TauCeti.Manifold.RiemannianC1Space`: intrinsic Riemannian $C^1$ normed space with `FunLike`,
  `NormedAddCommGroup`, `NormedSpace ℝ`, `ofSmooth`, `exists_ofSmooth_approx_of_lipschitzWith`,
  `lipschitzWith_derivSup`, `lipschitzWith`, and `toHolderSpaceOneCLM`.
* `TauCeti.Manifold.exists_contMDiff_nonneg_zero_iff_eq`,
  `TauCeti.Manifold.exists_contMDiff_nonneg_zero_iff_mem_finset`: nonnegative smooth functions
  vanishing precisely on a prescribed singleton or finite set.
* `TauCeti.Manifold.ManifoldCkHolder.toRiemannianC1CLM`,
  `TauCeti.Manifold.ManifoldCkHolder.toHolderSpaceOneCLM`,
  `TauCeti.Manifold.ManifoldCkHolder.lipschitzWith`: continuous linear embeddings of
  `ManifoldCkHolder s A α` ($s \ge 1$) into `RiemannianC1Space` and `HolderSpace 1`.
* `TauCeti.Manifold.exists_nontrivial_greeneWu_and_c1Space_witness`,
  `TauCeti.Manifold.exists_nontrivial_greeneWu_sharpness_witness`: non-vacuity and gradient-bound
  sharpness witnesses on the compact round unit circle.

## References

* Wen Huang, Zeng Lian, Xiao Ma, Leiye Xu, Yiwei Zhang, *Ergodic optimization theory for a class
  of typical maps*, arXiv:1904.01915 (2019) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Filter Manifold MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace TauCeti.Manifold

/-! ### Section 1: Derivative Norm Bridges and Lipschitz Mollification Helpers -/

section DerivativeBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The operator norm of `mfderiv I 𝓘(ℝ, ℝ) f x` equals the operator norm of `mvfderiv I f x`. -/
theorem norm_mfderiv_eq_norm_mvfderiv (f : M → ℝ) (x : M) :
    ‖mfderiv I 𝓘(ℝ, ℝ) f x‖ = ‖mvfderiv I f x‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [norm_tangentSpace_vectorSpace, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    exact le_opNorm (mvfderiv I f x) v
  · refine opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    have hv : ‖mvfderiv I f x v‖ = ‖mfderiv I 𝓘(ℝ, ℝ) f x v‖ := by
      rw [norm_tangentSpace_vectorSpace, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
    rw [hv]
    exact le_opNorm (mfderiv I 𝓘(ℝ, ℝ) f x) v

/-- On a finite-dimensional Riemannian manifold, the operator norm of `mfderiv I 𝓘(ℝ, ℝ) f x`
equals the Riemannian norm of `mgradient I f x`. -/
theorem norm_mfderiv_eq_norm_mgradient [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (f : M → ℝ) (x : M) :
    ‖mfderiv I 𝓘(ℝ, ℝ) f x‖ = ‖mgradient I f x‖ := by
  rw [norm_mfderiv_eq_norm_mvfderiv, norm_mgradient_eq_norm_mvfderiv]

/-- For a continuous Riemannian metric on a finite-dimensional `C¹` manifold, the operator norm
`x ↦ ‖mfderiv I 𝓘(ℝ, ℝ) f x‖` of a `C¹` real-valued function is continuous. -/
theorem continuous_norm_mfderiv [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    Continuous fun x ↦ ‖mfderiv I 𝓘(ℝ, ℝ) f x‖ := by
  have heq : (fun x ↦ ‖mfderiv I 𝓘(ℝ, ℝ) f x‖) = fun x ↦ ‖mgradient I f x‖ :=
    funext (norm_mfderiv_eq_norm_mgradient f)
  rw [heq]
  exact continuous_norm_mgradient hf

private lemma norm_mvfderiv_partition_sum_le {n : ℕ}
    (χ : SmoothPartitionOfUnity (Fin n) I M) {U : Fin n → Set M}
    (hχ_sub : χ.IsSubordinate U) {f : Fin n → M → ℝ}
    (hf_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z ↦ χ i z * f i z))
    (hf_diff : ∀ i, ∀ x ∈ U i, MDifferentiableAt I 𝓘(ℝ, ℝ) (f i) x)
    {u : M → ℝ} {M₁ M₂ : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ i, ∀ x ∈ U i, ‖mvfderiv I (f i) x‖ ≤ M₁)
    (hM₂ : ∀ i, ∀ x ∈ U i, |f i x - u x| ≤ M₂) (x : M) :
    ‖mvfderiv I (fun z ↦ ∑ i, χ i z * f i z) x‖ ≤
      M₁ + M₂ * ∑ i, ‖mvfderiv I (χ i) x‖ := by
  classical
  have hχ_sum : ∀ z : M, ∑ i, χ i z = 1 := fun z ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact χ.sum_eq_one (mem_univ z)
  have hsum_dχ : ∑ i, mvfderiv I (χ i) x = 0 := by
    have h1 : (fun z : M ↦ ∑ i, χ i z) = fun _ ↦ (1 : ℝ) := funext hχ_sum
    have h2 := TauCeti.mvfderiv_fun_sum (I := I) (x := x) (u := Finset.univ)
      (f := fun i : Fin n ↦ (χ i : M → ℝ))
      (fun i _ ↦ ((χ i).contMDiff.mdifferentiable (by simp)) x)
    rw [← h2, h1, mvfderiv_const]
  let T₁ : Fin n → TangentSpace I x →L[ℝ] ℝ := fun i ↦
    if x ∈ U i then χ i x • mvfderiv I (f i) x else 0
  let T₂ : Fin n → TangentSpace I x →L[ℝ] ℝ := fun i ↦
    if x ∈ U i then (f i x - u x) • mvfderiv I (χ i) x else 0
  have hpiece : ∀ i, mvfderiv I (fun z ↦ χ i z * f i z) x =
      T₁ i + T₂ i + u x • mvfderiv I (χ i) x := fun i ↦ by
    by_cases hx : x ∈ U i
    · have hmul : mvfderiv I (fun z ↦ χ i z * f i z) x =
          χ i x • mvfderiv I (f i) x + f i x • mvfderiv I (χ i) x :=
        mvfderiv_mul (((χ i).contMDiff.mdifferentiable (by simp)) x) (hf_diff i x hx)
      rw [hmul]; simp only [T₁, T₂, hx, ↓reduceIte]; rw [add_assoc, ← add_smul, sub_add_cancel]
    · have hχ0 : (χ i : M → ℝ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hχ_sub i h)
      have hf0 : (fun z ↦ χ i z * f i z) =ᶠ[𝓝 x] 0 := hχ0.mono fun z hz ↦ by simp [hz]
      rw [hf0.mvfderiv_eq, hχ0.mvfderiv_eq, mvfderiv_zero]; simp [T₁, T₂, hx]
  rw [TauCeti.mvfderiv_fun_sum fun i _ ↦ ((hf_smooth i).mdifferentiable (by simp)) x]
  simp_rw [hpiece]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, hsum_dχ, smul_zero,
    add_zero]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ i, T₁ i‖ ≤ ∑ i, ‖T₁ i‖ := norm_sum_le _ _
      _ ≤ ∑ i, χ i x * M₁ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hx : x ∈ U i
          · simp only [T₁, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (χ.nonneg i x)]
            exact mul_le_mul_of_nonneg_left (hM₁ i x hx) (χ.nonneg i x)
          · simp only [T₁, hx, ↓reduceIte, norm_zero]
            exact mul_nonneg (χ.nonneg i x) hM₁0
      _ = M₁ := by rw [← Finset.sum_mul, hχ_sum x, one_mul]
  · calc ‖∑ i, T₂ i‖ ≤ ∑ i, ‖T₂ i‖ := norm_sum_le _ _
      _ ≤ ∑ i, M₂ * ‖mvfderiv I (χ i) x‖ := Finset.sum_le_sum fun i _ ↦ by
          by_cases hx : x ∈ U i
          · simp only [T₂, hx, ↓reduceIte, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hM₂ i x hx) (norm_nonneg _)
          · simp only [T₂, hx, ↓reduceIte, norm_zero]
            exact mul_nonneg hM₂0 (norm_nonneg _)
      _ = M₂ * ∑ i, ‖mvfderiv I (χ i) x‖ := (Finset.mul_sum _ _ _).symm

end DerivativeBridges

section MollificationHelpers

private lemma exists_smooth_lipschitz_mollifier {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K : ℝ≥0} {g : V → ℝ} (hg : LipschitzWith K g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : V → ℝ, ContDiff ℝ ∞ h ∧ (∀ w : V, |h w - g w| ≤ (K : ℝ) * δ) ∧
      (∀ w : V, ‖fderiv ℝ h w‖ ≤ (K : ℝ)) := by
  let instMeas : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have hg_loc : LocallyIntegrable g volume := hg.continuous.locallyIntegrable
  have hφ_cont : Continuous (normalizedRadialBump : V → ℝ) :=
    (contDiff_normalizedRadialBump (n := 0)).continuous
  have hφ_supp : ∀ y : V, 1 ≤ ‖y‖ → normalizedRadialBump y = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hlip : LipschitzWith K (radialMollification normalizedRadialBump δ g) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, radialMollification_apply, radialMollification_apply,
      ← integral_sub
        (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp hg_loc x₁)
        (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont hφ_supp hg_loc x₂),
      ← Real.norm_eq_abs]
    have h_int : Integrable (fun y : V ↦ ((K : ℝ) * dist x₁ x₂) *
        rescaledMollifier normalizedRadialBump δ y) volume :=
      (integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul _
    calc ‖∫ y : V, (g (x₁ - y) * rescaledMollifier normalizedRadialBump δ y -
            g (x₂ - y) * rescaledMollifier normalizedRadialBump δ y)‖
        ≤ ∫ y : V, ‖g (x₁ - y) * rescaledMollifier normalizedRadialBump δ y -
            g (x₂ - y) * rescaledMollifier normalizedRadialBump δ y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : V, ((K : ℝ) * dist x₁ x₂) * rescaledMollifier normalizedRadialBump δ y := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) h_int
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← sub_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y)]
          have hdist : |g (x₁ - y) - g (x₂ - y)| ≤ (K : ℝ) * dist x₁ x₂ := by
            simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
              hg.dist_le_mul (x₁ - y) (x₂ - y)
          exact mul_le_mul_of_nonneg_right hdist
            (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y)
      _ = (K : ℝ) * dist x₁ x₂ := by
          rw [integral_const_mul, integral_rescaledMollifier hδ, integral_normalizedRadialBump,
            mul_one]
  exact ⟨radialMollification normalizedRadialBump δ g,
    contDiff_radialMollification hδ hφ_supp contDiff_normalizedRadialBump hg_loc,
    fun _ ↦ abs_radialMollification_sub_le_of_lipschitzWith hδ normalizedRadialBump_nonneg
      hφ_supp integral_normalizedRadialBump hg,
    fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hlip⟩

private lemma lipschitzWith_of_norm_mfderiv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) 1 u) {K : ℝ≥0}
    (hK : ∀ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖ ≤ (K : ℝ)) :
    LipschitzWith K u := by
  intro x y
  have hmv : ∀ z (v : TangentSpace I z), ‖mvfderiv I u z v‖ₑ ≤ K * ‖v‖ₑ := fun z v ↦ by
    have h1 : ‖mvfderiv I u z v‖ ≤ (K : ℝ) * ‖v‖ :=
      (le_opNorm (mvfderiv I u z) v).trans <| mul_le_mul_of_nonneg_right
        ((norm_mfderiv_eq_norm_mvfderiv u z).symm.trans_le (hK z)) (norm_nonneg v)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal h1
  rcases eq_or_ne K 0 with rfl | hK0
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [ENNReal.coe_zero, zero_mul, zero_add]
    by_cases hε_top : ε = ⊤
    · simp [hε_top]
    lift ε to ℝ≥0 using hε_top
    let δ : ℝ≥0 := ε / (nnDist x y + 1)
    have hδ0 : δ ≠ 0 := (div_pos (ENNReal.coe_pos.mp hε) (by positivity)).ne'
    have hle := edist_le_mul_riemannianEDist (I := I) hu hδ0 (fun z v ↦
      (hmv z v).trans (by gcongr; exact bot_le)) x y
    rw [← IsRiemannianManifold.out (I := I) x y, eDist_nnDist (x := x) (y := y)] at hle
    refine hle.trans ?_
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    calc δ * nnDist x y ≤ δ * (nnDist x y + 1) := by gcongr; exact le_self_add
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · rw [IsRiemannianManifold.out (I := I) x y]
    exact edist_le_mul_riemannianEDist (I := I) hu hK0 hmv x y

private lemma exists_local_mollified_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) {r_nn : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    {L : ℝ≥0} {u : M → ℝ} (hu : LipschitzWith L u) {δ : ℝ} (hδ : 0 < δ)
    (hΦ_lip : LipschitzOnWith r_nn
      (fun w ↦ (extChartAt I p).symm
        ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ p w))
      (ball ((trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ p
        (extChartAt I p p)) ρ)) :
    let e := trivializationAt E (fun x : M ↦ TangentSpace I x) p
    let ψ : M → TangentSpace I p := fun x ↦ e.symmL ℝ p (extChartAt I p x)
    let K : ℝ≥0 := L * r_nn
    ∃ g : TangentSpace I p → ℝ, ContDiff ℝ ∞ g ∧
      (∀ y ∈ (chartAt H p).source ∩ ψ ⁻¹' ball (ψ p) ρ, |g (ψ y) - u y| ≤ (K : ℝ) * δ) ∧
      (∀ w : TangentSpace I p, ‖fderiv ℝ g w‖ ≤ (K : ℝ)) := by
  intro e ψ K
  let Φ : TangentSpace I p → M := fun w ↦ (extChartAt I p).symm (e.continuousLinearMapAt ℝ p w)
  let g_ext : TangentSpace I p → ℝ :=
    Metric.holderSupEnvelope K 1 (ball (ψ p) ρ) (u ∘ Φ)
  have hg_lip : LipschitzWith K g_ext := by
    have hH := Metric.holderWith_holderSupEnvelope ⟨ψ p, mem_ball_self hρ⟩
      le_rfl (hu.comp_lipschitzOnWith hΦ_lip).holderOnWith
    exact fun w₁ w₂ ↦ by simpa only [NNReal.coe_one, ENNReal.rpow_one] using hH w₁ w₂
  have hg_eq : ∀ w ∈ ball (ψ p) ρ, g_ext w = u (Φ w) := fun w hw ↦
    Metric.holderSupEnvelope_eq_of_mem zero_lt_one le_rfl
      (hu.comp_lipschitzOnWith hΦ_lip).holderOnWith hw
  have : FiniteDimensional ℝ (TangentSpace I p) :=
    Module.Finite.equiv (e.continuousLinearEquivAt ℝ p
      (FiberBundle.mem_baseSet_trivializationAt' _)).symm.toLinearEquiv
  obtain ⟨g, hg_smooth, hg_err, hg_deriv⟩ := exists_smooth_lipschitz_mollifier hg_lip hδ
  refine ⟨g, hg_smooth, fun y hy ↦ ?_, hg_deriv⟩
  have hΦψ : Φ (ψ y) = y := by
    dsimp only [Φ, ψ]
    rw [e.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' _),
      (extChartAt I p).left_inv (by simpa [extChartAt_source] using hy.1)]
  have hu_eq : u y = g_ext (ψ y) := by rw [hg_eq (ψ y) hy.2, hΦψ]
  rw [hu_eq]
  exact hg_err (ψ y)

private lemma norm_mvfderiv_local_mollified_comp_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) {r : ℝ}
    {K : ℝ≥0} {g : TangentSpace I p → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_deriv : ∀ w, ‖fderiv ℝ g w‖ ≤ (K : ℝ))
    {y : M} (hy_src : y ∈ (chartAt H p).source)
    (hcomp_lt :
      ‖(trivializationAt E (fun x : M ↦ TangentSpace I x) p).symmL ℝ p ∘L
        (trivializationAt E (fun x : M ↦ TangentSpace I x) p).continuousLinearMapAt ℝ y‖ < r) :
    let e := trivializationAt E (fun x : M ↦ TangentSpace I x) p
    let ψ : M → TangentSpace I p := fun x ↦ e.symmL ℝ p (extChartAt I p x)
    ‖mvfderiv I (g ∘ ψ) y‖ ≤ (K : ℝ) * r := by
  intro e ψ
  have hψ_diff : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) ∞ ψ y :=
    (e.symmL ℝ p).contMDiff.contMDiffAt.comp y
      ((contMDiffOn_extChartAt (I := I) (x := p)).contMDiffAt
        ((chartAt H p).open_source.mem_nhds hy_src))
  have hchain : mvfderiv I (g ∘ ψ) y =
      (fderiv ℝ g (ψ y)) ∘L (e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ y) := by
    ext w
    rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt (hg_smooth.differentiable (by simp) _)
        (hψ_diff.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    congr 1
    change mvfderiv I (e.symmL ℝ p ∘ extChartAt I p) y w = _
    rw [ContinuousLinearMap.mvfderiv_comp_apply _ (mdifferentiableAt_extChartAt hy_src),
      mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hy_src]
    rfl
  rw [hchain]
  calc ‖fderiv ℝ g (ψ y) ∘L (e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ y)‖
      ≤ ‖fderiv ℝ g (ψ y)‖ * ‖e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ y‖ := opNorm_comp_le _ _
    _ ≤ (K : ℝ) * r := mul_le_mul (hg_deriv _) hcomp_lt.le (norm_nonneg _) K.coe_nonneg

end MollificationHelpers

/-! ### Section 2: Greene–Wu Smooth Approximation of Lipschitz Functions -/

section GreeneWu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma exists_local_nearly_isometric_chart (p : M) {r : ℝ} (hr : 1 < r) :
    let e := trivializationAt E (fun x : M ↦ TangentSpace I x) p
    let ψ : M → TangentSpace I p := fun x ↦ e.symmL ℝ p (extChartAt I p x)
    let Φ : TangentSpace I p → M := fun w ↦ (extChartAt I p).symm (e.continuousLinearMapAt ℝ p w)
    ∃ ρ > 0,
      (∀ w ∈ ball (ψ p) ρ,
        e.continuousLinearMapAt ℝ p w ∈ (extChartAt I p).target ∧
        Φ w ∈ (chartAt H p).source ∧
        ψ (Φ w) = w ∧
        ‖e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ (Φ w)‖ < r ∧
        ‖e.symmL ℝ (Φ w) ∘L e.continuousLinearMapAt ℝ p‖ < r) ∧
      LipschitzOnWith ⟨r, zero_le_one.trans hr.le⟩ Φ (ball (ψ p) ρ) := by
  intro e ψ Φ
  have hp_base : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hΦ_p : Φ (ψ p) = p := by
    dsimp only [Φ, ψ]
    rw [e.continuousLinearMapAt_symmL hp_base, (extChartAt I p).left_inv (mem_extChartAt_source p)]
  have hΦ_cont : ContinuousAt Φ (ψ p) := by
    have h1' : ContinuousAt (extChartAt I p).symm (e.continuousLinearMapAt ℝ p (ψ p)) := by
      rw [show e.continuousLinearMapAt ℝ p (ψ p) = extChartAt I p p from
        e.continuousLinearMapAt_symmL hp_base _]
      exact continuousAt_extChartAt_symm p
    exact h1'.comp (e.continuousLinearMapAt ℝ p).continuous.continuousAt
  have hΦ_tendsto : Tendsto Φ (𝓝 (ψ p)) (𝓝 p) := by simpa only [hΦ_p] using hΦ_cont.tendsto
  have htarget_mem : (e.continuousLinearMapAt ℝ p) ⁻¹' (extChartAt I p).target ∈ 𝓝 (ψ p) := by
    refine ((isOpen_extChartAt_target p).preimage
      (e.continuousLinearMapAt ℝ p).continuous).mem_nhds ?_
    change e.continuousLinearMapAt ℝ p (e.symmL ℝ p (extChartAt I p p)) ∈ (extChartAt I p).target
    rw [e.continuousLinearMapAt_symmL hp_base]
    exact mem_extChartAt_target p
  have hall : ∀ᶠ w in 𝓝 (ψ p),
      e.continuousLinearMapAt ℝ p w ∈ (extChartAt I p).target ∧
      Φ w ∈ (chartAt H p).source ∧
      ‖e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ (Φ w)‖ < r ∧
      ‖e.symmL ℝ (Φ w) ∘L e.continuousLinearMapAt ℝ p‖ < r := by
    filter_upwards [htarget_mem, hΦ_tendsto.eventually (chart_source_mem_nhds H p),
      hΦ_tendsto.eventually (eventually_norm_symmL_trivializationAt_self_comp_lt E
        (fun x : M ↦ TangentSpace I x) p hr),
      hΦ_tendsto.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt E
        (fun x : M ↦ TangentSpace I x) p hr)] with w hw1 hw2 hw3 hw4
    exact ⟨hw1, hw2, hw3, hw4⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  have hprop : ∀ w ∈ ball (ψ p) ρ,
      e.continuousLinearMapAt ℝ p w ∈ (extChartAt I p).target ∧
      Φ w ∈ (chartAt H p).source ∧ ψ (Φ w) = w ∧
      ‖e.symmL ℝ p ∘L e.continuousLinearMapAt ℝ (Φ w)‖ < r ∧
      ‖e.symmL ℝ (Φ w) ∘L e.continuousLinearMapAt ℝ p‖ < r := fun w hw ↦ by
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hball w hw
    exact ⟨hw1, hw2, by
      dsimp only [ψ, Φ]
      rw [(extChartAt I p).right_inv hw1]
      exact e.symmL_continuousLinearMapAt hp_base w,
      hw3, hw4⟩
  let r_nn : ℝ≥0 := ⟨r, zero_le_one.trans hr.le⟩
  refine ⟨ρ, hρ, hprop, fun a ha b hb ↦ ?_⟩
  have hseg : segment ℝ a b ⊆ ball (ψ p) ρ := (convex_ball (ψ p) ρ).segment_subset ha hb
  have hΦ_diff : ∀ w ∈ segment ℝ a b, ContMDiffAt 𝓘(ℝ, TangentSpace I p) I 1 Φ w := fun w hw ↦ by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I p).symm (e.continuousLinearMapAt ℝ p w) :=
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by simp)).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (hprop w (hseg hw)).1)
    exact hsymm.comp w (e.continuousLinearMapAt ℝ p).contMDiff.contMDiffAt
  have hΦ_deriv : ∀ w ∈ segment ℝ a b,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I Φ w (b - a)‖ ≤ r * ‖b - a‖ := fun w hw ↦ by
    obtain ⟨hwt, hwsrc, -, -, hnorm⟩ := hprop w (hseg hw)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm
        (e.continuousLinearMapAt ℝ p w) :=
      (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by simp)).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hwt)).mdifferentiableAt one_ne_zero
    have hcomp : mfderiv 𝓘(ℝ, TangentSpace I p) I Φ w (b - a) =
        (e.symmL ℝ (Φ w) ∘L e.continuousLinearMapAt ℝ p) (b - a) := by
      change mfderiv 𝓘(ℝ, TangentSpace I p) I
        ((extChartAt I p).symm ∘ e.continuousLinearMapAt ℝ p) w (b - a) = _
      rw [mfderiv_comp w hsymm_md (e.continuousLinearMapAt ℝ p).mdifferentiableAt]
      change mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (e.continuousLinearMapAt ℝ p w)
          (mfderiv 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, E) (e.continuousLinearMapAt ℝ p) w (b - a)) =
        (e.symmL ℝ (Φ w)) (e.continuousLinearMapAt ℝ p (b - a))
      rw [ContinuousLinearMap.mfderiv_eq, TangentBundle.symmL_trivializationAt hwsrc,
        I.range_eq_univ, mfderivWithin_univ, (extChartAt I p).right_inv hwt]
      rfl
    rw [hcomp]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))
  calc edist (Φ a) (Φ b) ≤ ENNReal.ofReal (r * ‖b - a‖) :=
        IsRiemannianManifold.edist_le_of_norm_mfderiv_le hΦ_diff hΦ_deriv
    _ = (r_nn : ℝ≥0∞) * edist a b := by
        have hrr : ENNReal.ofReal r = (r_nn : ℝ≥0∞) := by
          rw [show r = (r_nn : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
        rw [ENNReal.ofReal_mul (zero_le_one.trans hr.le), hrr, edist_dist, dist_eq_norm,
          norm_sub_rev]

variable [FiniteDimensional ℝ E] [CompactSpace M]

private lemma exists_finite_nearly_isometric_pou {r : ℝ} (hr : 1 < r) :
    let e := fun p : M ↦ trivializationAt E (fun x : M ↦ TangentSpace I x) p
    let ψ : ∀ p : M, M → TangentSpace I p := fun p x ↦ (e p).symmL ℝ p (extChartAt I p x)
    let Φ : ∀ p : M, TangentSpace I p → M :=
      fun p w ↦ (extChartAt I p).symm ((e p).continuousLinearMapAt ℝ p w)
    ∃ (n : ℕ) (c : Fin n → M) (ρ : M → ℝ) (U : M → Set M)
      (χ : SmoothPartitionOfUnity (Fin n) I M) (Cχ : ℝ),
      (∀ p, 0 < ρ p) ∧
      (∀ p, ∀ w ∈ ball (ψ p p) (ρ p),
        (e p).continuousLinearMapAt ℝ p w ∈ (extChartAt I p).target ∧
        Φ p w ∈ (chartAt H p).source ∧ ψ p (Φ p w) = w ∧
        ‖(e p).symmL ℝ p ∘L (e p).continuousLinearMapAt ℝ (Φ p w)‖ < r ∧
        ‖(e p).symmL ℝ (Φ p w) ∘L (e p).continuousLinearMapAt ℝ p‖ < r) ∧
      (∀ p, LipschitzOnWith ⟨r, zero_le_one.trans hr.le⟩ (Φ p) (ball (ψ p p) (ρ p))) ∧
      (∀ p, U p = (chartAt H p).source ∩ ψ p ⁻¹' ball (ψ p p) (ρ p)) ∧
      (∀ p, IsOpen (U p)) ∧
      χ.IsSubordinate (fun i ↦ U (c i)) ∧
      0 ≤ Cχ ∧
      (∀ x : M, ∑ i : Fin n, ‖mvfderiv I (χ i) x‖ ≤ Cχ) := by
  classical
  intro e ψ Φ
  choose ρ hρ_pos hρ_prop hΦ_lip using
    fun p : M ↦ exists_local_nearly_isometric_chart (I := I) p hr
  let U : M → Set M := fun p ↦ (chartAt H p).source ∩ ψ p ⁻¹' ball (ψ p p) (ρ p)
  have hU_open : ∀ p : M, IsOpen (U p) := fun p ↦ by
    have hpre : ψ p ⁻¹' ball (ψ p p) (ρ p) =
        extChartAt I p ⁻¹' (((e p).symmL ℝ p) ⁻¹' ball (ψ p p) (ρ p)) := rfl
    rw [show U p = (extChartAt I p).source ∩
        extChartAt I p ⁻¹' (((e p).symmL ℝ p) ⁻¹' ball (ψ p p) (ρ p)) by
      rw [extChartAt_source, ← hpre]]
    exact isOpen_extChartAt_preimage' p (isOpen_ball.preimage ((e p).symmL ℝ p).continuous)
  obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover U hU_open fun p _ ↦
    mem_iUnion.mpr ⟨p, mem_chart_source H p, mem_ball_self (hρ_pos p)⟩
  let idx : Fin t.card ≃ {p // p ∈ t} := t.equivFin.symm
  let c : Fin t.card → M := fun i ↦ (idx i).val
  have hcov_fin : (univ : Set M) ⊆ ⋃ i : Fin t.card, U (c i) := fun x hx ↦ by
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp (htcov hx)
    exact mem_iUnion.mpr ⟨idx.symm ⟨p, hpt⟩, by simpa [c] using hxp⟩
  obtain ⟨χ, hχ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : Fin t.card ↦ U (c i)) (fun i ↦ hU_open (c i)) hcov_fin
  have hgrad_cont : Continuous (fun x : M ↦ ∑ i : Fin t.card, ‖mvfderiv I (χ i) x‖) :=
    continuous_finsetSum _ fun i _ ↦ by
      have heq : (fun x : M ↦ ‖mvfderiv I (χ i) x‖) = fun x : M ↦ ‖mfderiv I 𝓘(ℝ, ℝ) (χ i) x‖ :=
        funext fun x ↦ (norm_mfderiv_eq_norm_mvfderiv (χ i) x).symm
      rw [heq]; exact continuous_norm_mfderiv ((χ i).contMDiff.of_le (by simp))
  obtain ⟨C₀, hC₀⟩ := (isCompact_univ.image hgrad_cont).bddAbove
  let Cχ : ℝ := max 0 C₀
  have hCχ_bd : ∀ x : M, ∑ i : Fin t.card, ‖mvfderiv I (χ i) x‖ ≤ Cχ := fun x ↦
    (hC₀ ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)
  exact ⟨t.card, c, ρ, U, χ, Cχ, hρ_pos, hρ_prop, hΦ_lip, fun _ ↦ rfl, hU_open, hχ_sub,
    le_max_left _ _, hCχ_bd⟩

private lemma exists_greeneWu_approx_pos {L : ℝ≥0} (hL0 : L ≠ 0) {u : M → ℝ}
    (hu : LipschitzWith L u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, |v x - u x| < ε) ∧
      (∀ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) v x‖ ≤ (L : ℝ) + ε) := by
  classical
  have hLpos : 0 < (L : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL0)
  let η : ℝ := min 1 (ε / (6 * (L : ℝ)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  let r : ℝ := 1 + η
  have hr : 1 < r := by linarith
  let r_nn : ℝ≥0 := ⟨r, by linarith⟩
  have hr2L : r ^ 2 * (L : ℝ) ≤ (L : ℝ) + ε / 2 := by
    have hη_le : η ≤ ε / (6 * (L : ℝ)) := min_le_right _ _
    have hη_mul : 3 * η * (L : ℝ) ≤ ε / 2 :=
      (by gcongr : 3 * η * (L : ℝ) ≤ 3 * (ε / (6 * (L : ℝ))) * (L : ℝ)).trans_eq
        (by field_simp [hLpos.ne']; ring)
    have hsq : r ^ 2 ≤ 1 + 3 * η := by
      have hη_le1 : η ≤ 1 := min_le_left _ _
      dsimp only [r]; nlinarith
    calc r ^ 2 * (L : ℝ) ≤ (1 + 3 * η) * (L : ℝ) := by gcongr
      _ = (L : ℝ) + 3 * η * (L : ℝ) := by ring
      _ ≤ (L : ℝ) + ε / 2 := by linarith
  let e := fun p : M ↦ trivializationAt E (fun x : M ↦ TangentSpace I x) p
  let ψ : ∀ p : M, M → TangentSpace I p := fun p x ↦ (e p).symmL ℝ p (extChartAt I p x)
  let Φ : ∀ p : M, TangentSpace I p → M :=
    fun p w ↦ (extChartAt I p).symm ((e p).continuousLinearMapAt ℝ p w)
  obtain ⟨n, c, ρ, U, χ, Cχ, hρ_pos, hρ_prop, hΦ_lip, hU_eq, -, hχ_sub, hCχ_nn, hCχ_bd⟩ :=
    exists_finite_nearly_isometric_pou (I := I) (M := M) hr
  have hχ_sum : ∀ x : M, ∑ i : Fin n, χ i x = 1 := fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact χ.sum_eq_one (mem_univ x)
  let K : ℝ≥0 := L * r_nn
  have hK_pos : 0 < (K : ℝ) := mul_pos hLpos (by positivity)
  let δ : ℝ := min (ε / (2 * (K : ℝ))) (ε / (2 * (K : ℝ) * (Cχ + 1)))
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity))
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  have hKδ_lt : (K : ℝ) * δ < ε := by
    calc (K : ℝ) * δ ≤ (K : ℝ) * (ε / (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  have hKδC_le : (K : ℝ) * δ * Cχ ≤ ε / 2 := by
    calc (K : ℝ) * δ * Cχ ≤ (K : ℝ) * (ε / (2 * (K : ℝ) * (Cχ + 1))) * (Cχ + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = ε / 2 := by field_simp [hK_pos.ne', (show 0 < Cχ + 1 by linarith).ne']
  choose g_mol hg_mol_smooth hg_mol_err hg_mol_deriv using fun i : Fin n ↦
    exists_local_mollified_approx (I := I) (c i) (r_nn := r_nn) (hρ_pos (c i)) hu hδ_pos
      (hΦ_lip (c i))
  let f_piece : Fin n → M → ℝ := fun i x ↦ χ i x * g_mol i (ψ (c i) x)
  have hψ_smooth : ∀ i : Fin n, ∀ x ∈ U (c i),
      ContMDiffAt I 𝓘(ℝ, TangentSpace I (c i)) ∞ (ψ (c i)) x := fun i x hx ↦
    ((e (c i)).symmL ℝ (c i)).contMDiff.contMDiffAt.comp x
      ((contMDiffOn_extChartAt (I := I) (x := c i)).contMDiffAt
        ((chartAt H (c i)).open_source.mem_nhds (hU_eq (c i) ▸ hx).1))
  have hf_smooth : ∀ i : Fin n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f_piece i) := fun i x ↦ by
    by_cases hx : x ∈ U (c i)
    · exact ((χ i).contMDiff x).mul ((hg_mol_smooth i).contMDiff.contMDiffAt.comp x
        (hψ_smooth i x hx))
    · have h0 : f_piece i =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
          fun h ↦ hx (hχ_sub i h)] with z hz
        simp [f_piece, image_eq_zero_of_notMem_tsupport hz]
      exact contMDiffAt_const.congr_of_eventuallyEq h0
  let v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ ∑ i : Fin n, f_piece i x, ContMDiff.sum fun i _ ↦ hf_smooth i⟩
  refine ⟨v, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hdiff : v x - u x = ∑ i : Fin n, χ i x * (g_mol i (ψ (c i) x) - u x) := by
      calc v x - u x = (∑ i, χ i x * g_mol i (ψ (c i) x)) - (∑ i, χ i x) * u x := by
            rw [hχ_sum x, one_mul]; rfl
        _ = ∑ i, χ i x * (g_mol i (ψ (c i) x) - u x) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm
    rw [hdiff]
    calc |∑ i, χ i x * (g_mol i (ψ (c i) x) - u x)|
        ≤ ∑ i, |χ i x * (g_mol i (ψ (c i) x) - u x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, χ i x * ((K : ℝ) * δ) := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (χ.nonneg i x)]
          by_cases hχ0 : χ i x = 0
          · simp [hχ0]
          · have hxU : x ∈ U (c i) := hχ_sub i (subset_tsupport _ hχ0)
            rw [hU_eq] at hxU
            exact mul_le_mul_of_nonneg_left (hg_mol_err i x hxU) (χ.nonneg i x)
      _ = (K : ℝ) * δ := by rw [← Finset.sum_mul, hχ_sum x, one_mul]
      _ < ε := hKδ_lt
  · rw [norm_mfderiv_eq_norm_mvfderiv]
    have hbd := norm_mvfderiv_partition_sum_le (I := I) χ hχ_sub
      (f := fun i ↦ g_mol i ∘ ψ (c i)) hf_smooth
      (fun i y hy ↦ (((hg_mol_smooth i).contMDiff.contMDiffAt.comp y
        (hψ_smooth i y hy)).mdifferentiableAt (by simp)))
      (u := u) (M₁ := r ^ 2 * (L : ℝ)) (M₂ := (K : ℝ) * δ)
      (by positivity) (by positivity)
      (fun i y hy ↦ by
        rw [hU_eq] at hy
        have hΦψ : Φ (c i) (ψ (c i) y) = y := by
          dsimp only [Φ, ψ]
          rw [(e (c i)).continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' _),
            (extChartAt I (c i)).left_inv (by simpa [extChartAt_source] using hy.1)]
        have hcomp_lt :
            ‖(e (c i)).symmL ℝ (c i) ∘L (e (c i)).continuousLinearMapAt ℝ y‖ < r := by
          have h : ‖(e (c i)).symmL ℝ (c i) ∘L
              (e (c i)).continuousLinearMapAt ℝ (Φ (c i) (ψ (c i) y))‖ < r :=
            (hρ_prop (c i) (ψ (c i) y) hy.2).2.2.2.1
          rwa [hΦψ] at h
        have hle := norm_mvfderiv_local_mollified_comp_le (I := I) (c i) (hg_mol_smooth i)
          (hg_mol_deriv i) hy.1 hcomp_lt
        refine hle.trans_eq ?_
        rw [NNReal.coe_mul]
        change (L : ℝ) * r * r = r ^ 2 * (L : ℝ); ring)
      (fun i y hy ↦ by
        rw [hU_eq] at hy
        exact hg_mol_err i y hy) x
    calc ‖mvfderiv I v x‖ ≤ r ^ 2 * (L : ℝ) + (K : ℝ) * δ * ∑ i, ‖mvfderiv I (χ i) x‖ := hbd
      _ ≤ r ^ 2 * (L : ℝ) + (K : ℝ) * δ * Cχ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCχ_bd x) (mul_nonneg hK_pos.le hδ_pos.le))
      _ ≤ ((L : ℝ) + ε / 2) + ε / 2 := add_le_add hr2L hKδC_le
      _ = (L : ℝ) + ε := by ring

/-- **Greene–Wu smooth approximation of Lipschitz functions on compact Riemannian manifolds.**
For every $L$-Lipschitz function $u : M \to \mathbb{R}$ on a compact smooth Riemannian manifold
without boundary and every $\varepsilon > 0$, there exists a smooth function
$v \in C^\infty(M, \mathbb{R})$ satisfying $|v(x) - u(x)| < \varepsilon$ and
$\|dv_x\| \le L + \varepsilon$ at every point $x \in M$. -/
theorem exists_contMDiff_approx_of_lipschitzWith
    {L : ℝ≥0} {u : M → ℝ} (hu : LipschitzWith L u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, |v x - u x| < ε) ∧
      (∀ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) v x‖ ≤ (L : ℝ) + ε) := by
  by_cases hM : IsEmpty M
  · exact ⟨⟨fun _ ↦ 0, contMDiff_const⟩, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩
  rw [not_isEmpty_iff] at hM
  rcases eq_or_ne L 0 with rfl | hL0
  · obtain ⟨x₀⟩ := hM
    let v0 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ u x₀, contMDiff_const⟩
    refine ⟨v0, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h0 := hu.dist_le_mul x₀ x
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at h0
      simpa [v0, h0] using hε
    · rw [norm_mfderiv_eq_norm_mvfderiv]
      change ‖mvfderiv I (fun _ : M ↦ u x₀) x‖ ≤ (0 : ℝ≥0) + ε
      rw [mvfderiv_const, norm_zero, NNReal.coe_zero, zero_add]
      exact hε.le
  · exact exists_greeneWu_approx_pos hL0 hu hε

end GreeneWu

/-! ### Section 3: Intrinsic Riemannian $C^1$ Normed Space -/

section RiemannianC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The space of real-valued $C^1$ functions on a manifold `M`, equipped below (when `M` is a
compact finite-dimensional Riemannian manifold) with the intrinsic Riemannian $C^1$ norm
`‖u‖ = (⨆ x : M, |u x|) + (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖)`. -/
structure RiemannianC1Space (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] where
  /-- The underlying real-valued function on `M`. -/
  toFun : M → ℝ
  /-- Continuous differentiability of the underlying function. -/
  contMDiff' : ContMDiff I 𝓘(ℝ, ℝ) 1 toFun

namespace RiemannianC1Space

section Basic

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Function-like coercion for `RiemannianC1Space`. -/
instance instFunLike : FunLike (RiemannianC1Space I M) M ℝ where
  coe u := u.toFun
  coe_injective u v h := by cases u; cases v; congr

/-- Definitional evaluation formula for `RiemannianC1Space`. -/
theorem coe_mk (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    ((⟨f, hf⟩ : RiemannianC1Space I M) : M → ℝ) = f := by rfl

/-- Two elements of `RiemannianC1Space I M` are equal if they agree pointwise. -/
@[ext]
theorem ext {u v : RiemannianC1Space I M} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Every element of `RiemannianC1Space I M` is $C^1$. -/
theorem contMDiff (u : RiemannianC1Space I M) : ContMDiff I 𝓘(ℝ, ℝ) 1 (u : M → ℝ) :=
  u.contMDiff'

/-- Every element of `RiemannianC1Space I M` is continuous. -/
theorem continuous (u : RiemannianC1Space I M) : Continuous (u : M → ℝ) :=
  u.contMDiff.continuous

/-- Every element of `RiemannianC1Space I M` is manifold-differentiable. -/
theorem mdifferentiable (u : RiemannianC1Space I M) : MDifferentiable I 𝓘(ℝ, ℝ) (u : M → ℝ) :=
  u.contMDiff.mdifferentiable one_ne_zero

/-- Embed a smooth function `v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯` into `RiemannianC1Space I M`. -/
def ofSmooth (v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : RiemannianC1Space I M :=
  ⟨v, v.contMDiff.of_le (by simp)⟩

/-- Definitional formula for `RiemannianC1Space.ofSmooth`. -/
theorem ofSmooth_def (v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ofSmooth v = ⟨v, v.contMDiff.of_le (by simp)⟩ := by rw [ofSmooth]

/-- Pointwise evaluation of `RiemannianC1Space.ofSmooth`. -/
@[simp, grind =]
theorem ofSmooth_apply (v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    ofSmooth v x = v x := by rw [ofSmooth_def]; rfl

/-- Zero element of `RiemannianC1Space I M`. -/
instance instZero : Zero (RiemannianC1Space I M) := ⟨⟨0, contMDiff_const⟩⟩

/-- Pointwise addition on `RiemannianC1Space I M`. -/
instance instAdd : Add (RiemannianC1Space I M) :=
  ⟨fun u v ↦ ⟨fun x ↦ u x + v x, u.contMDiff.add v.contMDiff⟩⟩

/-- Pointwise negation on `RiemannianC1Space I M`. -/
instance instNeg : Neg (RiemannianC1Space I M) :=
  ⟨fun u ↦ ⟨fun x ↦ -u x, u.contMDiff.neg⟩⟩

/-- Pointwise subtraction on `RiemannianC1Space I M`. -/
instance instSub : Sub (RiemannianC1Space I M) :=
  ⟨fun u v ↦ ⟨fun x ↦ u x - v x, u.contMDiff.sub v.contMDiff⟩⟩

/-- Real scalar multiplication on `RiemannianC1Space I M`. -/
instance instSMulReal : SMul ℝ (RiemannianC1Space I M) :=
  ⟨fun c u ↦ ⟨fun x ↦ c * u x, contMDiff_const.mul u.contMDiff⟩⟩

/-- Natural-number scalar multiplication on `RiemannianC1Space I M`. -/
instance instSMulNat : SMul ℕ (RiemannianC1Space I M) :=
  ⟨fun n u ↦ ⟨fun x ↦ (n : ℝ) * u x, contMDiff_const.mul u.contMDiff⟩⟩

/-- Integer scalar multiplication on `RiemannianC1Space I M`. -/
instance instSMulInt : SMul ℤ (RiemannianC1Space I M) :=
  ⟨fun n u ↦ ⟨fun x ↦ (n : ℝ) * u x, contMDiff_const.mul u.contMDiff⟩⟩

@[simp, grind =] theorem zero_apply (x : M) : (0 : RiemannianC1Space I M) x = 0 := by rfl

@[simp, grind =] theorem add_apply (u v : RiemannianC1Space I M) (x : M) :
    (u + v) x = u x + v x := by rfl

@[simp, grind =] theorem neg_apply (u : RiemannianC1Space I M) (x : M) : (-u) x = -u x := by rfl

@[simp, grind =] theorem sub_apply (u v : RiemannianC1Space I M) (x : M) :
    (u - v) x = u x - v x := by rfl

@[simp, grind =] theorem smul_apply (c : ℝ) (u : RiemannianC1Space I M) (x : M) :
    (c • u) x = c * u x := by rfl

/-- Additive commutative group structure on `RiemannianC1Space I M`. -/
instance instAddCommGroup : AddCommGroup (RiemannianC1Space I M) :=
  Function.Injective.addCommGroup (DFunLike.coe : RiemannianC1Space I M → M → ℝ)
    DFunLike.coe_injective (funext zero_apply) (fun _ _ ↦ funext (add_apply _ _))
    (fun _ ↦ funext (neg_apply _)) (fun _ _ ↦ funext (sub_apply _ _))
    (fun u n ↦ funext fun x ↦ by change (n : ℝ) * u x = n • u x; rw [nsmul_eq_mul])
    (fun u n ↦ funext fun x ↦ by change (n : ℝ) * u x = n • u x; rw [zsmul_eq_mul])

/-- Real vector space structure on `RiemannianC1Space I M`. -/
instance instModule : Module ℝ (RiemannianC1Space I M) :=
  Function.Injective.module ℝ
    ({ toFun := (DFunLike.coe : RiemannianC1Space I M → M → ℝ)
       map_zero' := funext zero_apply
       map_add' := fun _ _ ↦ funext (add_apply _ _) } : RiemannianC1Space I M →+ (M → ℝ))
    DFunLike.coe_injective (fun _ _ ↦ funext (smul_apply _ _))

end Basic

section NormDef

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Intrinsic Riemannian $C^1$ norm
`‖u‖ = (⨆ x : M, |u x|) + (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖)`. -/
instance instNorm : Norm (RiemannianC1Space I M) where
  norm u := (⨆ x : M, |u x|) + (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖)

/-- Exact formula for the intrinsic Riemannian $C^1$ norm. -/
theorem norm_eq (u : RiemannianC1Space I M) :
    ‖u‖ = (⨆ x : M, |u x|) + (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖) := by rfl

/-- The uniform supremum term is bounded by the $C^1$ norm. -/
theorem iSup_abs_le_norm (u : RiemannianC1Space I M) : (⨆ x : M, |u x|) ≤ ‖u‖ :=
  le_add_of_nonneg_right (Real.iSup_nonneg fun _ ↦ norm_nonneg _)

/-- The differential supremum term is bounded by the $C^1$ norm. -/
theorem iSup_norm_mfderiv_le_norm (u : RiemannianC1Space I M) :
    (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖) ≤ ‖u‖ :=
  le_add_of_nonneg_left (Real.iSup_nonneg fun _ ↦ abs_nonneg _)

/-- Upper bound on the $C^1$ norm from separate uniform value and derivative bounds. -/
theorem norm_le_of_forall {u : RiemannianC1Space I M} {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h0 : ∀ x : M, |u x| ≤ C₀) (h1 : ∀ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖ ≤ C₁) :
    ‖u‖ ≤ C₀ + C₁ :=
  add_le_add (Real.iSup_le h0 hC₀) (Real.iSup_le h1 hC₁)

end NormDef

section ContinuityHelpers

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuity of the Riemannian differential norm for `u : RiemannianC1Space I M`. -/
theorem continuous_norm_mfderiv (u : RiemannianC1Space I M) :
    Continuous fun x : M ↦ ‖mfderiv I 𝓘(ℝ, ℝ) u x‖ :=
  TauCeti.Manifold.continuous_norm_mfderiv u.contMDiff

end ContinuityHelpers

section CompactBounds

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M]

private lemma bddAbove_abs (u : RiemannianC1Space I M) :
    BddAbove (range fun x : M ↦ |u x|) :=
  (isCompact_univ.image u.continuous.abs).bddAbove.mono (by simp)

/-- Pointwise value bound `|u x| ≤ ‖u‖`. -/
theorem abs_apply_le_norm [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : RiemannianC1Space I M) (x : M) : |u x| ≤ ‖u‖ :=
  (le_ciSup u.bddAbove_abs x).trans u.iSup_abs_le_norm

end CompactBounds

section Normed

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma bddAbove_norm_mfderiv (u : RiemannianC1Space I M) :
    BddAbove (range fun x : M ↦ ‖mfderiv I 𝓘(ℝ, ℝ) u x‖) :=
  (isCompact_univ.image u.continuous_norm_mfderiv).bddAbove.mono (by simp)

/-- Pointwise differential norm bound `‖mfderiv I 𝓘(ℝ, ℝ) u x‖ ≤ ‖u‖`. -/
theorem norm_mfderiv_le_norm (u : RiemannianC1Space I M) (x : M) :
    ‖mfderiv I 𝓘(ℝ, ℝ) u x‖ ≤ ‖u‖ :=
  (le_ciSup u.bddAbove_norm_mfderiv x).trans u.iSup_norm_mfderiv_le_norm

/-- Normed additive commutative group structure on `RiemannianC1Space I M`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (RiemannianC1Space I M) :=
  let core : NormedSpace.Core ℝ (RiemannianC1Space I M) :=
    { norm_nonneg := fun u ↦ add_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
        (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      norm_smul := fun c u ↦ by
        rw [norm_eq, norm_eq, Real.norm_eq_abs, mul_add,
          Real.mul_iSup_of_nonneg (abs_nonneg c), Real.mul_iSup_of_nonneg (abs_nonneg c)]
        congr 1
        · exact iSup_congr fun x ↦ by rw [smul_apply, abs_mul]
        · refine iSup_congr fun x ↦ ?_
          rw [norm_mfderiv_eq_norm_mvfderiv, norm_mfderiv_eq_norm_mvfderiv]
          have hsmul : (⇑(c • u) : M → ℝ) = c • (u : M → ℝ) := funext (smul_apply c u)
          rw [hsmul, TauCeti.mvfderiv_const_smul_field, norm_smul, Real.norm_eq_abs]
      norm_triangle := fun u v ↦ by
        rw [norm_eq, norm_eq, norm_eq]
        have h1 : (⨆ x : M, |(u + v) x|) ≤ (⨆ x : M, |u x|) + (⨆ x : M, |v x|) :=
          Real.iSup_le (fun x ↦ (abs_add_le (u x) (v x)).trans
            (add_le_add (le_ciSup u.bddAbove_abs x) (le_ciSup v.bddAbove_abs x)))
            (add_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
              (Real.iSup_nonneg fun _ ↦ abs_nonneg _))
        have h2 : (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) (u + v) x‖) ≤
            (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖) + (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) v x‖) := by
          refine Real.iSup_le (fun x ↦ ?_)
            (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
              (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
          rw [norm_mfderiv_eq_norm_mvfderiv]
          have hadd : (⇑(u + v) : M → ℝ) = (u : M → ℝ) + (v : M → ℝ) := funext (add_apply u v)
          rw [hadd, mvfderiv_add (u.mdifferentiable x) (v.mdifferentiable x)]
          refine (norm_add_le _ _).trans ?_
          rw [← norm_mfderiv_eq_norm_mvfderiv, ← norm_mfderiv_eq_norm_mvfderiv]
          exact add_le_add (le_ciSup u.bddAbove_norm_mfderiv x)
            (le_ciSup v.bddAbove_norm_mfderiv x)
        linarith
      norm_eq_zero_iff := fun u ↦ by
        constructor
        · intro hu
          apply ext; intro x; rw [zero_apply]
          exact abs_eq_zero.mp (le_antisymm (hu ▸ u.abs_apply_le_norm x) (abs_nonneg _))
        · rintro rfl
          rw [norm_eq]
          have h1 : (⨆ x : M, |(0 : RiemannianC1Space I M) x|) = 0 :=
            le_antisymm (Real.iSup_le (fun _ ↦ by simp) le_rfl)
              (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
          have h2 : (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) (0 : RiemannianC1Space I M) x‖) = 0 := by
            refine le_antisymm (Real.iSup_le (fun x ↦ ?_) le_rfl)
              (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
            rw [norm_mfderiv_eq_norm_mvfderiv]
            have h0 : ((0 : RiemannianC1Space I M) : M → ℝ) = 0 := funext zero_apply
            rw [h0, mvfderiv_zero, norm_zero]
          rw [h1, h2, add_zero] }
  NormedAddCommGroup.ofCore core

/-- Real normed space structure on `RiemannianC1Space I M`. -/
instance instNormedSpace : NormedSpace ℝ (RiemannianC1Space I M) :=
  { toModule := inferInstance
    norm_smul_le := fun c u ↦ by
      refine le_of_eq ?_
      rw [norm_eq, norm_eq, Real.norm_eq_abs, mul_add,
        Real.mul_iSup_of_nonneg (abs_nonneg c), Real.mul_iSup_of_nonneg (abs_nonneg c)]
      congr 1
      · exact iSup_congr fun x ↦ by rw [smul_apply, abs_mul]
      · refine iSup_congr fun x ↦ ?_
        rw [norm_mfderiv_eq_norm_mvfderiv, norm_mfderiv_eq_norm_mvfderiv]
        have hsmul : (⇑(c • u) : M → ℝ) = c • (u : M → ℝ) := funext (smul_apply c u)
        rw [hsmul, TauCeti.mvfderiv_const_smul_field, norm_smul, Real.norm_eq_abs] }

end Normed

section MetricRiemannian

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every $C^1$ function on a compact Riemannian manifold is globally Lipschitz with constant
equal to the supremum of its Riemannian differential norm. -/
theorem lipschitzWith_derivSup (u : RiemannianC1Space I M) :
    LipschitzWith ⟨⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖,
      Real.iSup_nonneg fun _ ↦ norm_nonneg _⟩ (u : M → ℝ) :=
  lipschitzWith_of_norm_mfderiv_le u.contMDiff fun x ↦ le_ciSup u.bddAbove_norm_mfderiv x

/-- Every $C^1$ function on a compact Riemannian manifold is globally Lipschitz with constant
`‖u‖₊`. -/
theorem lipschitzWith (u : RiemannianC1Space I M) : LipschitzWith ‖u‖₊ (u : M → ℝ) :=
  u.lipschitzWith_derivSup.weaken <| NNReal.coe_le_coe.mp <| by
    change (⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖) ≤ ‖u‖
    exact u.iSup_norm_mfderiv_le_norm

/-- The contractive continuous linear embedding `RiemannianC1Space I M →L[ℝ] HolderSpace 1 M ℝ`. -/
def toHolderSpaceOneCLM : RiemannianC1Space I M →L[ℝ] TauCeti.HolderSpace 1 M ℝ :=
  let toFun_map : RiemannianC1Space I M → TauCeti.HolderSpace 1 M ℝ := fun u ↦
    TauCeti.HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨(u : M → ℝ), u.continuous⟩)
      (by
        have hcoe : (BoundedContinuousFunction.mkOfCompact
            ⟨(u : M → ℝ), u.continuous⟩ : M → ℝ) = u :=
          funext fun x ↦ BoundedContinuousFunction.mkOfCompact_apply _ x
        rw [hcoe]
        exact u.lipschitzWith.holderWith.memHolder)
  let L : RiemannianC1Space I M →ₗ[ℝ] TauCeti.HolderSpace 1 M ℝ :=
    { toFun := toFun_map
      map_add' := fun u v ↦ TauCeti.HolderSpace.ext fun x ↦ by
        simp [toFun_map, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.mkOfCompact_apply]
      map_smul' := fun c u ↦ TauCeti.HolderSpace.ext fun x ↦ by
        simp [toFun_map, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
          BoundedContinuousFunction.mkOfCompact_apply] }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul, norm_eq]
    have hcoe : (L u : M → ℝ) = u := funext fun x ↦ by
      simp [L, toFun_map, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
        BoundedContinuousFunction.mkOfCompact_apply]
    let K : ℝ≥0 := ⟨⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖, Real.iSup_nonneg fun _ ↦ norm_nonneg _⟩
    exact TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (Y := ℝ) (K := K)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun x ↦ by
        rw [congrFun hcoe x, Real.norm_eq_abs]
        exact le_ciSup u.bddAbove_abs x)
      (by
        rw [hcoe]
        exact u.lipschitzWith_derivSup.holderWith)

/-- Pointwise evaluation of `RiemannianC1Space.toHolderSpaceOneCLM`. -/
@[simp, grind =]
theorem toHolderSpaceOneCLM_apply (u : RiemannianC1Space I M) (x : M) :
    toHolderSpaceOneCLM u x = u x := by
  simp [toHolderSpaceOneCLM, TauCeti.HolderSpace.ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.mkOfCompact_apply]

/-- The canonical embedding `RiemannianC1Space I M →L[ℝ] HolderSpace 1 M ℝ` has operator norm
at most `1`. -/
theorem norm_toHolderSpaceOneCLM_le :
    ‖(toHolderSpaceOneCLM (I := I) (M := M))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_eq]
    have hcoe : (toHolderSpaceOneCLM u : M → ℝ) = u := funext (toHolderSpaceOneCLM_apply u)
    let K : ℝ≥0 := ⟨⨆ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) u x‖, Real.iSup_nonneg fun _ ↦ norm_nonneg _⟩
    exact TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith (Y := ℝ) (K := K)
      (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun x ↦ by rw [toHolderSpaceOneCLM_apply, Real.norm_eq_abs]; exact le_ciSup u.bddAbove_abs x)
      (by rw [hcoe]; exact u.lipschitzWith_derivSup.holderWith)

end MetricRiemannian

section GreeneWuDensity

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Greene–Wu smooth approximation stated directly in `RiemannianC1Space I M`: every $L$-Lipschitz
function on a compact smooth Riemannian manifold without boundary is uniformly approximated within
$\varepsilon$ by a smooth element `v : RiemannianC1Space I M` with `‖dv_x‖ ≤ L + ε` everywhere. -/
theorem exists_ofSmooth_approx_of_lipschitzWith
    {L : ℝ≥0} {u : M → ℝ} (hu : LipschitzWith L u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : RiemannianC1Space I M,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (v : M → ℝ) ∧
      (∀ x : M, |v x - u x| < ε) ∧
      (∀ x : M, ‖mfderiv I 𝓘(ℝ, ℝ) v x‖ ≤ (L : ℝ) + ε) := by
  obtain ⟨v, hv0, hv1⟩ := exists_contMDiff_approx_of_lipschitzWith (I := I) hu hε
  have hcoe : (ofSmooth v : M → ℝ) = v := funext (ofSmooth_apply v)
  exact ⟨ofSmooth v, hcoe ▸ v.contMDiff, fun x ↦ by simpa only [ofSmooth_apply] using hv0 x,
    fun x ↦ hcoe ▸ hv1 x⟩

end GreeneWuDensity

end RiemannianC1Space

end RiemannianC1

/-! ### Section 4: Smooth Function with Prescribed Finite Zero Locus -/

section FiniteZeroLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On any finite-dimensional Hausdorff smooth manifold without boundary, for every point `p : M`
there exists a nonnegative smooth function vanishing precisely at `p`. -/
theorem exists_contMDiff_nonneg_zero_iff_eq (p : M) :
    ∃ w : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, 0 ≤ w x) ∧ (∀ x : M, w x = 0 ↔ x = p) := by
  classical
  let e := (Module.finBasis ℝ E).euclideanEquivL
  let φ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ e (extChartAt I p x)
  let y₀ := φ p
  have hopen : IsOpen (e.symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage e.symm.continuous
  have hmem : y₀ ∈ e.symm ⁻¹' (extChartAt I p).target := by
    change e.symm (e (extChartAt I p p)) ∈ (extChartAt I p).target
    rw [e.symm_apply_apply]
    exact mem_extChartAt_target p
  obtain ⟨ρ, hρ, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hmem)
  let b : ContDiffBump y₀ := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ b y * ‖y - y₀‖ ^ 2 + (1 - b y)
  have hg_smooth : ContDiff ℝ ∞ g :=
    (b.contDiff.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).add
      (contDiff_const.sub b.contDiff)
  let w_fun : M → ℝ := fun x ↦ if x ∈ (chartAt H p).source then g (φ x) else 1
  let K : Set M := (extChartAt I p).symm '' (e.symm '' closedBall y₀ ρ)
  have hK_closed : IsClosed K :=
    (((isCompact_closedBall y₀ ρ).image e.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono fun _ ⟨_, hy, h⟩ ↦ h ▸ hcl hy)).isClosed
  have hw_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ w_fun := fun x ↦ by
    by_cases hx : x ∈ (chartAt H p).source
    · have hφ_at : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ φ x :=
        e.contDiff.contMDiff.contMDiffAt.comp x
          ((contMDiffOn_extChartAt (I := I) (x := p)).contMDiffAt
            ((chartAt H p).open_source.mem_nhds hx))
      have heq : w_fun =ᶠ[𝓝 x] fun z ↦ g (φ z) := by
        filter_upwards [(chartAt H p).open_source.mem_nhds hx] with z hz; simp [w_fun, hz]
      exact (hg_smooth.contMDiff.contMDiffAt.comp x hφ_at).congr_of_eventuallyEq heq
    · have hxK : x ∉ K := by
        rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact hx (by simpa [extChartAt_source] using (extChartAt I p).map_target (hcl hy))
      have h1 : w_fun =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hxK] with z hz
        by_cases hzs : z ∈ (chartAt H p).source
        · have hnotcb : φ z ∉ closedBall y₀ ρ := fun hcb ↦ hz <| by
            refine ⟨e.symm (φ z), ⟨φ z, hcb, rfl⟩, ?_⟩
            dsimp only [φ]
            rw [e.symm_apply_apply,
              (extChartAt I p).left_inv (by simpa [extChartAt_source] using hzs)]
          have hb0 : b (φ z) = 0 := b.zero_of_le_dist (not_le.mp (by simpa using hnotcb)).le
          simp [w_fun, hzs, g, hb0]
        · simp [w_fun, hzs]
      exact contMDiffAt_const.congr_of_eventuallyEq h1
  refine ⟨⟨w_fun, hw_smooth⟩, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [ContMDiffMap.coeFn_mk, w_fun]
    split_ifs
    · dsimp only [g]
      linarith [mul_nonneg (b.nonneg (x := φ x)) (sq_nonneg ‖φ x - y₀‖),
        sub_nonneg.mpr (b.le_one (x := φ x))]
    · exact zero_le_one
  · dsimp only [ContMDiffMap.coeFn_mk, w_fun]
    constructor
    · intro hx0
      by_cases hxs : x ∈ (chartAt H p).source
      · simp only [hxs, ↓reduceIte, g] at hx0
        have hb1 : b (φ x) = 1 := by
          linarith [mul_nonneg (b.nonneg (x := φ x)) (sq_nonneg ‖φ x - y₀‖),
            sub_nonneg.mpr (b.le_one (x := φ x))]
        have hnsq : ‖φ x - y₀‖ ^ 2 = 0 := by nlinarith
        have hφeq : φ x = φ p := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))
        exact (extChartAt I p).injOn (by simpa [extChartAt_source] using hxs)
          (mem_extChartAt_source p) (e.injective hφeq)
      · simp only [hxs, ↓reduceIte, one_ne_zero] at hx0
    · intro hxp
      subst hxp
      have hp_src : x ∈ (chartAt H x).source := mem_chart_source H x
      simp only [hp_src, ↓reduceIte, g, y₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add]
      rw [b.one_of_mem_closedBall (mem_closedBall_self (half_pos hρ).le), sub_self]

/-- On any finite-dimensional Hausdorff smooth manifold without boundary, for every finite subset
`O : Finset M` there exists a nonnegative smooth function vanishing precisely on `O`. -/
theorem exists_contMDiff_nonneg_zero_iff_mem_finset (O : Finset M) :
    ∃ w : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, 0 ≤ w x) ∧ (∀ x : M, w x = 0 ↔ x ∈ O) := by
  choose f hf_nn hf_zero using fun p : M ↦ exists_contMDiff_nonneg_zero_iff_eq (I := I) p
  have hw_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M ↦ ∏ p ∈ O, f p x) := by
    classical
    induction O using Finset.induction_on with
    | empty => simpa using contMDiff_const (c := (1 : ℝ))
    | insert a s ha ih =>
      have heq : (fun x : M ↦ ∏ p ∈ insert a s, f p x) =
          fun x : M ↦ f a x * ∏ p ∈ s, f p x := funext fun x ↦ Finset.prod_insert ha
      rw [heq]; exact (f a).contMDiff.mul ih
  refine ⟨⟨fun x ↦ ∏ p ∈ O, f p x, hw_smooth⟩, fun x ↦ Finset.prod_nonneg fun p _ ↦ hf_nn p x,
    fun x ↦ ?_⟩
  change (∏ p ∈ O, f p x) = 0 ↔ x ∈ O
  rw [Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨p, hpO, hfp⟩ ↦ (hf_zero p x).mp hfp ▸ hpO,
    fun hxO ↦ ⟨x, hxO, (hf_zero x x).mpr rfl⟩⟩

end FiniteZeroLocus

/-! ### Section 5: Lipschitz Embedding of `ManifoldCkHolder s A α` for `s ≥ 1` -/

namespace ManifoldCkHolder

section ChartDerivHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma norm_fderiv_chart_le {s : ℕ} (hs : 1 ≤ s) {A : ManifoldAtlas I M} {α : ℝ≥0}
    (u : ManifoldCkHolder s A α) (j : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ‖fderiv ℝ (u.chart j : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) y‖ ≤ ‖u‖ := by
  let idx1 : Fin (s + 1) := ⟨1, Nat.lt_succ_of_le hs⟩
  calc ‖fderiv ℝ (u.chart j : _ → ℝ) y‖
      = ‖iteratedFDeriv ℝ 1 (u.chart j : _ → ℝ) y‖ := (norm_iteratedFDeriv_one _).symm
    _ = ‖(u.chart j).iteratedFDeriv idx1 y‖ := by
        rw [← CkHolderSpace.iteratedFDeriv_eq (u.chart j) idx1 y]
    _ ≤ ‖(u.chart j).iteratedFDeriv idx1‖ :=
        ((u.chart j).iteratedFDeriv idx1).norm_coe_le_norm y
    _ ≤ ∑ i : Fin (s + 1), ‖(u.chart j).iteratedFDeriv i‖ :=
        Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ idx1)
    _ ≤ ‖u.chart j‖ := by
        rw [CkHolderSpace.norm_eq]; exact le_add_of_nonneg_right (NNReal.coe_nonneg _)
    _ ≤ ‖u‖ := u.norm_chart_le j

end ChartDerivHelper

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma exists_chartCoord_mvfderiv_bound (A : ManifoldAtlas I M) (j : Fin A.count) :
    ∃ B ≥ 0, ∀ x ∈ A.chartOpen j, ‖mvfderiv I (A.chartCoord j) x‖ ≤ B := by
  let d := Module.finrank ℝ E
  let b : ContDiffBump (A.chartOrigin j) :=
    ⟨A.radius j, 2 * A.radius j, A.radius_pos j, by linarith [A.radius_pos j]⟩
  let pk : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun k ↦ EuclideanSpace.proj k
  let h : Fin d → M → ℝ := fun k ↦
    A.pushforward j fun y : EuclideanSpace ℝ (Fin d) ↦ b y * pk k y
  have hh_smooth : ∀ k : Fin d, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h k) := fun k ↦ by
    refine A.pushforward_contMDiff le_rfl j (A.isCompact_chartClosedBall2 j)
      (A.chartClosedBall2_subset_chartBall3 j) (b.contDiff.mul (pk k).contDiff) fun y hy ↦ ?_
    rw [A.mem_chartClosedBall2] at hy
    rw [b.zero_of_le_dist (not_le.mp hy).le, zero_mul]
  have hsum_cont : Continuous (fun x : M ↦ ∑ k : Fin d, ‖mvfderiv I (h k) x‖) :=
    continuous_finsetSum _ fun k _ ↦ by
      have heq : (fun x : M ↦ ‖mvfderiv I (h k) x‖) = fun x : M ↦ ‖mfderiv I 𝓘(ℝ, ℝ) (h k) x‖ :=
        funext fun x ↦ (norm_mfderiv_eq_norm_mvfderiv (h k) x).symm
      rw [heq]; exact continuous_norm_mfderiv ((hh_smooth k).of_le (by simp))
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ.image hsum_cont).bddAbove
  refine ⟨max 0 B₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx3 : x ∈ A.chartOpen3 j :=
    (A.chartOpen_subset_chartOpen2 j).trans (A.chartOpen2_subset_chartOpen3 j) hx
  have hcoord_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (A.chartCoord j) x :=
    ((A.contMDiffOn_chartCoord j).contMDiffAt
      ((A.isOpen_chartOpen3 j).mem_nhds hx3)).mdifferentiableAt (by simp)
  refine opNorm_le_bound _ (le_max_left _ _) fun v ↦ ?_
  have hw_le : ‖mvfderiv I (A.chartCoord j) x v‖ ≤
      ∑ k : Fin d, |(mvfderiv I (A.chartCoord j) x v).ofLp k| := by
    let w := mvfderiv I (A.chartCoord j) x v
    have hsum : w = ∑ k : Fin d, w.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    calc ‖w‖ = ‖∑ k : Fin d, w.ofLp k • EuclideanSpace.single k (1 : ℝ)‖ := congrArg norm hsum
      _ ≤ ∑ k : Fin d, ‖w.ofLp k • EuclideanSpace.single k (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, |w.ofLp k| := Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs,
            show ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 by simp, mul_one]
  have hcoord_k : ∀ k : Fin d, (mvfderiv I (A.chartCoord j) x v).ofLp k = mvfderiv I (h k) x v :=
    fun k ↦ by
      have heq : h k =ᶠ[𝓝 x] fun z ↦ pk k (A.chartCoord j z) := by
        filter_upwards [(A.isOpen_chartOpen j).mem_nhds hx] with z hz
        have hz3 : z ∈ A.chartOpen3 j :=
          (A.chartOpen_subset_chartOpen2 j).trans (A.chartOpen2_subset_chartOpen3 j) hz
        have hzb : A.chartCoord j z ∈ closedBall (A.chartOrigin j) b.rIn :=
          mem_closedBall.mpr ((A.mem_chartBall j).mp (A.chartCoord_mem_chartBall j hz)).le
        dsimp only [h]
        rw [A.pushforward_of_mem j _ hz3, b.one_of_mem_closedBall hzb, one_mul]
      rw [heq.mvfderiv_eq]
      exact ((pk k).mvfderiv_comp_apply hcoord_md v).symm
  calc ‖mvfderiv I (A.chartCoord j) x v‖
      ≤ ∑ k : Fin d, |mvfderiv I (h k) x v| := by simp_rw [← hcoord_k]; exact hw_le
    _ ≤ ∑ k : Fin d, ‖mvfderiv I (h k) x‖ * ‖v‖ := Finset.sum_le_sum fun k _ ↦ by
        simpa only [Real.norm_eq_abs] using le_opNorm (mvfderiv I (h k) x) v
    _ = (∑ k : Fin d, ‖mvfderiv I (h k) x‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ max 0 B₀ * ‖v‖ := mul_le_mul_of_nonneg_right
        ((hB₀ ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)) (norm_nonneg v)

/-- Continuous linear embedding `ManifoldCkHolder s A α →L[ℝ] RiemannianC1Space I M` for `s ≥ 1`. -/
def toRiemannianC1CLM {s : ℕ} (hs : 1 ≤ s) (A : ManifoldAtlas I M) (α : ℝ≥0) :
    ManifoldCkHolder s A α →L[ℝ] RiemannianC1Space I M := by
  have hB : ∀ j : Fin A.count, ∃ B ≥ 0, ∀ x ∈ A.chartOpen j, ‖mvfderiv I (A.chartCoord j) x‖ ≤ B :=
    fun j ↦ exists_chartCoord_mvfderiv_bound A j
  let B : Fin A.count → ℝ := fun j ↦ (hB j).choose
  have hB_nn : ∀ j, 0 ≤ B j := fun j ↦ (hB j).choose_spec.1
  have hB_le : ∀ j, ∀ x ∈ A.chartOpen j, ‖mvfderiv I (A.chartCoord j) x‖ ≤ B j :=
    fun j ↦ (hB j).choose_spec.2
  let C : ℝ := (A.count : ℝ) + ∑ j : Fin A.count, B j
  refine LinearMap.mkContinuous
    { toFun := fun (u : ManifoldCkHolder s A α) ↦
        ⟨(u : M → ℝ), u.contMDiff.of_le (by exact_mod_cast hs)⟩
      map_add' := fun u v ↦ RiemannianC1Space.ext fun x ↦ u.add_apply v x
      map_smul' := fun c u ↦ RiemannianC1Space.ext fun x ↦ u.smul_apply c x }
    C fun u ↦ ?_
  have hC0 : 0 ≤ (A.count : ℝ) * ‖u‖ := mul_nonneg (Nat.cast_nonneg _) (norm_nonneg u)
  have hC1 : 0 ≤ (∑ j : Fin A.count, B j) * ‖u‖ :=
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ hB_nn j) (norm_nonneg u)
  refine (RiemannianC1Space.norm_le_of_forall
    (u := ⟨(u : M → ℝ), u.contMDiff.of_le (by exact_mod_cast hs)⟩) hC0 hC1
    (fun x ↦ u.norm_apply_le x) fun x ↦ ?_).trans_eq (by dsimp only [C]; ring)
  change ‖mfderiv I 𝓘(ℝ, ℝ) (u : M → ℝ) x‖ ≤ (∑ j : Fin A.count, B j) * ‖u‖
  rw [norm_mfderiv_eq_norm_mvfderiv]
  have hfun : (u : M → ℝ) = fun z ↦ ∑ j : Fin A.count, A.pushforward j (u.chart j) z := by
    have hloc : (fun j ↦ (u.chart j : _ → ℝ)) = A.loc (u : M → ℝ) :=
      funext fun j ↦ funext fun y ↦ u.chart_eq_loc j y
    funext z
    rw [← A.reassemble_apply, hloc, A.reassemble_loc]
  have hpf_smooth : ∀ j : Fin A.count, ContMDiff I 𝓘(ℝ, ℝ) 1 (A.pushforward j (u.chart j)) :=
    fun j ↦
      (A.pushforward_contMDiff (by simp) j (A.isCompact_chartSupport j)
        ((A.chartSupport_subset_chartBall j).trans
          ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
        (u.chart j).contDiff (fun y hy ↦ u.chart_eq_zero_of_notMem j hy)).of_le
        (by exact_mod_cast hs)
  rw [hfun, TauCeti.mvfderiv_fun_sum fun j _ ↦ ((hpf_smooth j).mdifferentiable one_ne_zero) x]
  calc ‖∑ j, mvfderiv I (A.pushforward j (u.chart j)) x‖
      ≤ ∑ j, ‖mvfderiv I (A.pushforward j (u.chart j)) x‖ := norm_sum_le _ _
    _ ≤ ∑ j, B j * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
        by_cases hx : x ∈ A.chartOpen j
        · have hx3 : x ∈ A.chartOpen3 j :=
            (A.chartOpen_subset_chartOpen2 j).trans (A.chartOpen2_subset_chartOpen3 j) hx
          have heq : A.pushforward j (u.chart j) =ᶠ[𝓝 x]
              ((u.chart j : _ → ℝ) ∘ A.chartCoord j) := by
            filter_upwards [(A.isOpen_chartOpen3 j).mem_nhds hx3] with z hz
            exact A.pushforward_of_mem j _ hz
          rw [heq.mvfderiv_eq]
          have hcoord_md : MDifferentiableAt I
              𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (A.chartCoord j) x :=
            ((A.contMDiffOn_chartCoord j).contMDiffAt
              ((A.isOpen_chartOpen3 j).mem_nhds hx3)).mdifferentiableAt (by simp)
          have hchart_diff : DifferentiableAt ℝ (u.chart j : _ → ℝ) (A.chartCoord j x) :=
            ((u.chart j).contDiff.of_le (by exact_mod_cast hs)).differentiable one_ne_zero _
          refine opNorm_le_bound _ (mul_nonneg (hB_nn j) (norm_nonneg u)) fun v ↦ ?_
          rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hchart_diff hcoord_md v]
          calc ‖fderiv ℝ (u.chart j : _ → ℝ) (A.chartCoord j x)
                  (mvfderiv I (A.chartCoord j) x v)‖
              ≤ ‖fderiv ℝ (u.chart j : _ → ℝ) (A.chartCoord j x)‖ *
                  ‖mvfderiv I (A.chartCoord j) x v‖ := le_opNorm _ _
            _ ≤ ‖u‖ * (B j * ‖v‖) := mul_le_mul (norm_fderiv_chart_le hs u j _)
                ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB_le j x hx)
                  (norm_nonneg v))) (norm_nonneg _) (norm_nonneg u)
            _ = B j * ‖u‖ * ‖v‖ := by ring
        · have hS_comp : IsCompact (chartInvMap (I := I) (A.center j) '' A.chartSupport j) :=
            (A.isCompact_chartSupport j).image_of_continuousOn
              (continuousOn_chartInvMap (A.center j) ((A.mapsTo_chartBall3 j).mono_left
                ((A.chartSupport_subset_chartBall j).trans
                  ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))))
          have hnot : x ∉ chartInvMap (I := I) (A.center j) '' A.chartSupport j := fun hmem ↦
            hx <| by
            have hsub : chartInvMap (I := I) (A.center j) '' A.chartSupport j ⊆ A.chartOpen j := by
              rw [A.chartInv_image_eq_inter j ((A.chartSupport_subset_chartBall j).trans
                ((A.chartBall_subset_chartBall2 j).trans
                  ((A.chartBall2_subset_chartBall3 j).trans
                    (A.chartBall3_subset_chartClosedBall3 j)))), A.chartOpen_eq_inter]
              exact inter_subset_inter_right _ (preimage_mono (A.chartSupport_subset_chartBall j))
            exact hsub hmem
          have h0 : A.pushforward j (u.chart j) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hS_comp.isClosed.isOpen_compl.mem_nhds hnot] with z hz
            by_cases hz3 : z ∈ A.chartOpen3 j
            · rw [A.pushforward_of_mem j _ hz3]
              exact u.chart_eq_zero_of_notMem j fun hmem ↦
                hz ⟨A.chartCoord j z, hmem, A.chartInv_chartCoord j hz3⟩
            · exact A.pushforward_of_notMem j _ hz3
          rw [h0.mvfderiv_eq, mvfderiv_zero, norm_zero]
          exact mul_nonneg (hB_nn j) (norm_nonneg u)
    _ = (∑ j, B j) * ‖u‖ := (Finset.sum_mul _ _ _).symm

/-- Pointwise evaluation of `ManifoldCkHolder.toRiemannianC1CLM`. -/
@[simp, grind =]
theorem toRiemannianC1CLM_apply {s : ℕ} (hs : 1 ≤ s) (A : ManifoldAtlas I M) (α : ℝ≥0)
    (u : ManifoldCkHolder s A α) (x : M) :
    toRiemannianC1CLM hs A α u x = u x := by
  rw [toRiemannianC1CLM]; rfl

end Embedding

section MetricEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Continuous linear embedding `ManifoldCkHolder s A α →L[ℝ] HolderSpace 1 M ℝ` for `s ≥ 1`
on a compact smooth Riemannian manifold. -/
def toHolderSpaceOneCLM {s : ℕ} (hs : 1 ≤ s) (A : ManifoldAtlas I M) (α : ℝ≥0) :
    ManifoldCkHolder s A α →L[ℝ] TauCeti.HolderSpace 1 M ℝ :=
  RiemannianC1Space.toHolderSpaceOneCLM.comp (toRiemannianC1CLM hs A α)

/-- Pointwise evaluation of `ManifoldCkHolder.toHolderSpaceOneCLM`. -/
@[simp, grind =]
theorem toHolderSpaceOneCLM_apply {s : ℕ} (hs : 1 ≤ s) (A : ManifoldAtlas I M) (α : ℝ≥0)
    (u : ManifoldCkHolder s A α) (x : M) :
    toHolderSpaceOneCLM hs A α u x = u x := by
  rw [toHolderSpaceOneCLM, ContinuousLinearMap.comp_apply,
    RiemannianC1Space.toHolderSpaceOneCLM_apply, toRiemannianC1CLM_apply]

/-- Every element of `ManifoldCkHolder s A α` with `s ≥ 1` is globally Lipschitz on a compact
smooth Riemannian manifold. -/
theorem lipschitzWith {s : ℕ} (hs : 1 ≤ s) {A : ManifoldAtlas I M} {α : ℝ≥0}
    (u : ManifoldCkHolder s A α) :
    LipschitzWith ‖toRiemannianC1CLM hs A α u‖₊ (u : M → ℝ) := by
  have hcoe : (toRiemannianC1CLM hs A α u : M → ℝ) = u :=
    funext (toRiemannianC1CLM_apply hs A α u)
  rw [← hcoe]
  exact (toRiemannianC1CLM hs A α u).lipschitzWith

end MetricEmbedding

end ManifoldCkHolder

/-! ### Section 6: Non-Vacuity Witness on the Compact Round Unit Circle -/

section Witness

/-- Non-vacuity witness on the compact round unit circle $S^1 \subset \mathbb{R}^2$ endowed with
its induced Riemannian distance: there exists a nontrivial compact smooth Riemannian manifold
where `RiemannianC1Space` is nontrivial, Greene–Wu smooth approximation approximates the
$1$-Lipschitz distance-to-a-point function with arbitrarily sharp differential bound, and there
exists a nonnegative smooth function vanishing precisely at a prescribed point while strictly
positive at its antipode. -/
theorem exists_nontrivial_greeneWu_and_c1Space_witness :
    ∃ (M₀ : Type) (instMetric : MetricSpace M₀)
      (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₀)
      (instManifold : IsManifold (𝓡 1) ∞ M₀),
      CompactSpace M₀ ∧
      ∃ (instRB : RiemannianBundle (fun x : M₀ ↦ TangentSpace (𝓡 1) x)),
        (have : IsManifold (𝓡 1) ∞ M₀ := instManifold
         IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
           (fun x : M₀ ↦ TangentSpace (𝓡 1) x)) ∧
        @IsRiemannianManifold (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanSpace ℝ (Fin 1)) _
          (𝓡 1) M₀ instMetric.toUniformSpace.toTopologicalSpace
          instMetric.toPseudoEMetricSpace instChart instRB ∧
        Nontrivial (RiemannianC1Space (𝓡 1) M₀) ∧
        ∃ p₀ q₀ : M₀, p₀ ≠ q₀ ∧
          (∀ ε > 0, ∃ v : C^∞⟮𝓡 1, M₀; 𝓘(ℝ, ℝ), ℝ⟯,
            (∀ x : M₀, |v x - dist x p₀| < ε) ∧
            (∀ x : M₀, ‖mfderiv (𝓡 1) 𝓘(ℝ, ℝ) v x‖ ≤ 1 + ε)) ∧
          (∃ w : C^∞⟮𝓡 1, M₀; 𝓘(ℝ, ℝ), ℝ⟯,
            (∀ x : M₀, 0 ≤ w x) ∧ w p₀ = 0 ∧ 0 < w q₀) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  let g := TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
  let M₀ := TauCeti.WithMetric g
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Subtype.preconnectedSpace
      (TauCeti.isConnected_sphere_of_one_le (E := EuclideanSpace ℝ (Fin 2)) (n := 1)
        le_rfl).isPreconnected
  have : PreconnectedSpace M₀ := ⟨by
    have hsurj : (TauCeti.WithMetric.homeomorph g).symm '' (univ : Set _) = univ :=
      (TauCeti.WithMetric.homeomorph g).symm.surjective.range_eq ▸ image_univ
    rw [← hsurj]
    exact isPreconnected_univ.image _
      (TauCeti.WithMetric.homeomorph g).symm.continuous.continuousOn⟩
  have : T2Space M₀ := (TauCeti.WithMetric.homeomorph g).isEmbedding.t2Space
  let instMetric : MetricSpace M₀ := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 1) M₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let pS : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨e₀, by simp [he₀_norm]⟩
  let qS : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨-e₀, by simp [he₀_norm]⟩
  let p₀ : M₀ := TauCeti.WithMetric.toWithMetric g pS
  let q₀ : M₀ := TauCeti.WithMetric.toWithMetric g qS
  have hpq : p₀ ≠ q₀ := fun h ↦ by
    have hS : pS = qS := TauCeti.WithMetric.toWithMetric_injective g h
    have h0 : (pS : EuclideanSpace ℝ (Fin 2)).ofLp 0 = (qS : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
      congrArg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ z.val.ofLp 0) hS
    simp [pS, qS, e₀] at h0
    linarith
  have hnt : Nontrivial (RiemannianC1Space (𝓡 1) M₀) := by
    refine ⟨⟨0, ⟨fun _ ↦ 1, contMDiff_const⟩, fun h ↦ ?_⟩⟩
    have h01 := DFunLike.congr_fun h p₀
    change (0 : ℝ) = 1 at h01
    norm_num at h01
  refine ⟨M₀, instMetric, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt, p₀, q₀, hpq, fun ε hε ↦ ?_, ?_⟩
  · simpa only [NNReal.coe_one] using
      exists_contMDiff_approx_of_lipschitzWith (I := 𝓡 1) (LipschitzWith.dist_left p₀) hε
  · obtain ⟨w, hw_nn, hw_zero⟩ :=
      exists_contMDiff_nonneg_zero_iff_mem_finset (I := 𝓡 1) ({p₀} : Finset M₀)
    refine ⟨w, hw_nn, (hw_zero p₀).mpr (Finset.mem_singleton_self p₀), ?_⟩
    exact lt_of_le_of_ne (hw_nn q₀) fun h0 ↦
      hpq ((Finset.mem_singleton.mp ((hw_zero q₀).mp h0.symm)).symm)

/-- Sharpness (negative) witness for Greene–Wu smooth approximation on the compact round unit
circle $S^1 \subset \mathbb{R}^2$: although $x \mapsto d(x, p_0)$ is $1$-Lipschitz, for every
$L' < 1$ there is no uniform $C^1$ approximation of $x \mapsto d(x, p_0)$ with Riemannian
differential norm bounded everywhere by $L'$. -/
theorem exists_nontrivial_greeneWu_sharpness_witness :
    ∃ (M₀ : Type) (instMetric : MetricSpace M₀)
      (instChart : ChartedSpace (EuclideanSpace ℝ (Fin 1)) M₀)
      (instManifold : IsManifold (𝓡 1) ∞ M₀),
      CompactSpace M₀ ∧
      ∃ (instRB : RiemannianBundle (fun x : M₀ ↦ TangentSpace (𝓡 1) x)),
        (have : IsManifold (𝓡 1) ∞ M₀ := instManifold
         IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
           (fun x : M₀ ↦ TangentSpace (𝓡 1) x)) ∧
        @IsRiemannianManifold (EuclideanSpace ℝ (Fin 1)) _ _ (EuclideanSpace ℝ (Fin 1)) _
          (𝓡 1) M₀ instMetric.toUniformSpace.toTopologicalSpace
          instMetric.toPseudoEMetricSpace instChart instRB ∧
        ∃ p₀ : M₀, Nontrivial M₀ ∧ LipschitzWith 1 (fun x : M₀ ↦ dist x p₀) ∧
          ∀ L' : ℝ, L' < 1 → ¬ (∀ ε > 0, ∃ v : RiemannianC1Space (𝓡 1) M₀,
            (∀ x : M₀, |v x - dist x p₀| < ε) ∧
            (∀ x : M₀, ‖mfderiv (𝓡 1) 𝓘(ℝ, ℝ) v x‖ ≤ L')) := by
  obtain ⟨M₀, _, _, _, _, _, _, _, _, p₀, q₀, hpq, -, -⟩ :=
    exists_nontrivial_greeneWu_and_c1Space_witness
  refine ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, p₀, ⟨⟨p₀, q₀, hpq⟩⟩, LipschitzWith.dist_left p₀,
    fun L' hL' happrox ↦ ?_⟩
  have hd_pos : 0 < dist q₀ p₀ := dist_pos.mpr hpq.symm
  have hmax : max L' 0 < 1 := max_lt hL' zero_lt_one
  have hε_pos : 0 < (1 - max L' 0) * dist q₀ p₀ / 4 := by nlinarith
  obtain ⟨v, hv_err, hv_grad⟩ := happrox _ hε_pos
  have hsup_le : (⨆ x : M₀, ‖mfderiv (𝓡 1) 𝓘(ℝ, ℝ) v x‖) ≤ max L' 0 :=
    Real.iSup_le (fun x ↦ (hv_grad x).trans (le_max_left _ _)) (le_max_right _ _)
  have hlip : |v q₀ - v p₀| ≤ max L' 0 * dist q₀ p₀ := by
    have h1 := v.lipschitzWith_derivSup.dist_le_mul q₀ p₀
    rw [Real.dist_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hsup_le dist_nonneg)
  have hq := abs_lt.mp (hv_err q₀)
  have hp := abs_lt.mp (hv_err p₀)
  rw [dist_self, sub_zero] at hp
  have hlow : dist q₀ p₀ - 2 * ((1 - max L' 0) * dist q₀ p₀ / 4) < |v q₀ - v p₀| := by
    have hsub : dist q₀ p₀ - 2 * ((1 - max L' 0) * dist q₀ p₀ / 4) < v q₀ - v p₀ := by linarith
    exact hsub.trans_le (le_abs_self _)
  nlinarith

end Witness

end TauCeti.Manifold
