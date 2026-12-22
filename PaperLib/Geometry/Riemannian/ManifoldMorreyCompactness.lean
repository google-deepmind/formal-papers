/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import PaperLib.Geometry.Riemannian.FlatTorus
public import PaperLib.Geometry.Riemannian.ManifoldSobolevMorrey
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.ManifoldSobolevSpace
import PaperLib.Geometry.Riemannian.LipschitzSmoothApprox
import PaperLib.Geometry.Riemannian.SphereSobolev.Compactness
import PaperLib.Geometry.Riemannian.SphereSobolev.Space
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Manifold Morrey–Hölder Embeddings, Weak Compactness, and Lipschitz Characterization

This module develops global Morrey–Hölder embeddings, simultaneous `C¹` approximation, Rellich–
Morrey uniform compactness, weak compactness of scalar gradient norms with pointwise domination,
and the Lipschitz characterization of `W^{1,p}` functions on compact connected boundaryless
Riemannian manifolds `(M, g)` of finite dimension `n = finrank ℝ E` modeled on an arbitrary real
normed space `E` with `[I.Boundaryless]`, built on `TauCeti.Manifold.HasWeakMGradientLp`:

1. **Global Morrey–Hölder embedding, continuous representatives, and `C¹` approximation
   (`0 < n < p`)**: gradient-only `(1 - n / p)`-Hölder continuity on continuous `W^{1,p}` functions,
   existence of continuous representatives for all `W^{1,p}` functions, and simultaneous uniform,
   `W^{1,p}`, and Hölder approximation by `C¹` functions.
2. **Weak compactness (`1 < p`) and Rellich–Morrey uniform compactness (`0 < n < p`)**:
   general-model Rellich–Kondrachov compactness, uniform convergence of bounded continuous
   `W^{1,p}` sequences when `p > n`, and weak `L^η` convergence of scalar gradient norms
   `‖gSeq (φ j)‖ ⇀ Φ` with pointwise almost-everywhere domination `‖g x‖ ≤ Φ x` (`1 < η`).
3. **Lipschitz characterization (`1 < p`)**: continuous `W^{1,p}` functions with `‖g x‖ ≤ L` a.e.
   are `L`-Lipschitz for `riemannianEDist`, and conversely on smooth compact connected boundaryless
   manifolds every `L`-Lipschitz function belongs to `W^{1,p}(M)` with `‖g x‖ ≤ L` a.e.
4. **Non-degenerate witness**: explicit verification on the flat `3`-torus `UnitAddTorus (Fin 3)`.

## Main declarations

* `RiemannianManifold.exists_morrey_holder_const_of_hasWeakMGradientLp`,
  `RiemannianManifold.exists_continuous_ae_eq_of_hasWeakMGradientLp`,
  `RiemannianManifold.exists_contMDiff_one_approx_uniform_and_energy`
* `RiemannianManifold.exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp_general`,
  `RiemannianManifold.exists_subseq_tendstoUniformly_of_hasWeakMGradientLp`,
  `RiemannianManifold.exists_subseq_weak_gradNorm_of_hasWeakMGradientLp`
* `RiemannianManifold.lipschitz_of_hasWeakMGradientLp_bound`,
  `RiemannianManifold.hasWeakMGradientLp_of_lipschitz`
* `RiemannianManifold.exists_flatTorusThree_morreyCompactness_witness`

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Bundle Filter Manifold MeasureTheory Metric Module Set RiemannianManifold
  TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Manifold NNReal Real

namespace RiemannianManifold

/-! ### 1. Private measure and inner-model Morrey helpers -/

section Helpers

private lemma integral_mul_indicator_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) {A : Set X} (hA : MeasurableSet A) :
    ∫ x, f x * A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = ∫ x in A, f x ∂μ := by
  rw [← integral_indicator hA]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])

private lemma lp_norm_le_of_integral_le {X F' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F'] {η C : ℝ} (hη : 0 < η) [Fact (1 ≤ ENNReal.ofReal η)]
    (f : Lp F' (ENNReal.ofReal η) μ) (hf : ∫ x, ‖f x‖ ^ η ∂μ ≤ C) :
    ‖f‖ ≤ (max C 0) ^ (1 / η) := by
  have h1 : ‖f‖ ^ η ≤ max C 0 := by
    rw [lp_norm_rpow_eq_integral hη]; exact hf.trans (le_max_left _ _)
  rw [← Real.rpow_rpow_inv (norm_nonneg f) hη.ne', ← one_div]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg f) η) h1 (by positivity)

private lemma isSeqCompact_toWeakSpace_lp_closedBall {X F' : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [CompleteSpace F']
    {pE : ℝ≥0∞} (hp1 : 1 < pE) (hp_top : pE ≠ ⊤) [Fact (1 ≤ pE)] (B : ℝ) :
    IsSeqCompact (toWeakSpace ℝ (Lp F' pE μ) '' closedBall 0 B) :=
  TauCeti.isSeqCompact_toWeakSpace_of_isCompact <| TauCeti.isCompact_toWeakSpace_closedBall
    (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := F') (μ := μ) (p := pE) hp1 hp_top) 0 B

private lemma ae_nonpos_of_forall_setIntegral_nonpos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (hset : ∀ A : Set X, MeasurableSet A → ∫ x in A, f x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, f x ≤ 0 := by
  let fm := hf.aestronglyMeasurable.mk f
  have hfae : f =ᵐ[μ] fm := hf.aestronglyMeasurable.ae_eq_mk
  let A : Set X := {x | 0 < fm x}
  have hA : MeasurableSet A :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (measurableSet_Ioi (a := (0 : ℝ)))
  have hle0 : ∫ x in A, fm x ∂μ ≤ 0 := by
    rw [integral_congr_ae (hfae.symm.filter_mono (ae_mono Measure.restrict_le_self))]
    exact hset A hA
  have hnn : ∀ᵐ x ∂μ.restrict A, 0 ≤ fm x := (ae_restrict_mem hA).mono fun _ hx ↦ le_of_lt hx
  have haeA := (integral_eq_zero_iff_of_nonneg_ae hnn (hf.congr hfae).integrableOn).mp
    (le_antisymm hle0 (integral_nonneg_of_ae hnn))
  have hA0 : μ A = 0 := by
    have hfalse : ∀ᵐ x ∂μ.restrict A, False := by
      filter_upwards [ae_restrict_mem hA, haeA] with x hx1 hx2; exact (ne_of_gt hx1) hx2
    rw [MeasureTheory.ae_iff] at hfalse; simpa [Measure.restrict_apply_univ] using hfalse
  filter_upwards [hfae, compl_mem_ae_iff.mpr hA0] with x hx hnotA
  rw [hx]; exact not_lt.mp hnotA

private lemma exists_ball_cover_min_vol {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {r : ℝ} (hr : 0 < r) :
    ∃ (s : Finset X) (v_min : ℝ), 0 < v_min ∧ (∀ x : X, ∃ c ∈ s, x ∈ ball c r) ∧
      (∀ c ∈ s, v_min ≤ μ.real (ball c r)) := by
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun c : X ↦ ball c r)
    (fun _ ↦ isOpen_ball) (fun c _ ↦ mem_iUnion.mpr ⟨c, mem_ball_self hr⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨c, hcs, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀)); exact ⟨c, hcs⟩
  refine ⟨s, s.inf' hs_ne fun c ↦ μ.real (ball c r),
    (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (μ := μ) _ isOpen_ball ⟨c, mem_ball_self hr⟩)
      (measure_ne_top μ _),
    fun x ↦ let ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x)); ⟨c, hcs, hxc⟩,
    fun c hcs ↦ Finset.inf'_le _ hcs⟩

section InnerModelHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma exists_morrey_holder_const_inner [ConnectedSpace M] [T2Space M]
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g → Continuous u → ∀ x y : M,
        |u x - u y| ≤
          C * (riemannianEDist I x y).toReal ^ ((p - (finrank ℝ E : ℝ)) / p) *
            (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := by
  classical
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let _ := fact_one_le_ofReal hp1
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hn_lt_pE : (finrank ℝ E : ℝ≥0∞) < pE := by
    rw [← ENNReal.ofReal_natCast]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  let α : ℝ := (p - (finrank ℝ E : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  have hα_eq : (((1 : ℝ≥0∞) - (finrank ℝ E : ℝ≥0∞) / pE).toNNReal : ℝ) = α := by
    have hdiv_le : (finrank ℝ E : ℝ≥0∞) / pE ≤ 1 :=
      (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hp0).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa using hn_lt_pE.le)
    change ((1 : ℝ≥0∞) - (finrank ℝ E : ℝ≥0∞) / pE).toReal = α
    rw [ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp0.le]
    dsimp only [α]; field_simp [hp0.ne']
  obtain ⟨C_mor, hC_mor, hmor⟩ :=
    TauCeti.W1p.exists_dist_preciseRepresentative_le (mu := μ) hn_lt_pE
  have hloc : ∀ c : M, ∃ (δ : ℝ) (Cc : ℝ), 0 < δ ∧ 0 < Cc ∧
      ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
        HasWeakMGradientLp I p u g → Continuous u → ∀ x ∈ ball c δ, ∀ y ∈ ball c δ,
          |u x - u y| ≤ Cc * dist x y ^ α *
            (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := fun c ↦ by
    let φ := extChartAt I c
    let e := trivializationAt E (fun x : M ↦ TangentSpace I x) c
    have _ : e.IsLinear ℝ := inferInstance
    have hc_base : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
    obtain ⟨r, Mg, hr, hMg, hrt, T, hTw⟩ := exists_chartPullback_grad_le (I := I) (M := M) hp1 c
    have hmem : φ.source ∩ φ ⁻¹' ball (φ c) (r / 10) ∈ 𝓝 c :=
      (isOpen_extChartAt_preimage' c isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source c, mem_ball_self (by positivity)⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp <| Filter.inter_mem hmem <|
      eventually_norm_symmL_trivializationAt_self_comp_lt E
        (fun x : M ↦ TangentSpace I x) c (show (1 : ℝ) < 2 by norm_num)
    have hdist_le := norm_clm_extChartAt_sub_le (I := I) c (e.symmL ℝ c) (K := 2) (ρ := ρ)
      (by norm_num)
      (fun z hz ↦ (hball z (mem_ball.mpr <| by
        rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I])).1.1)
      fun z hz ↦ by
        have hz_b := hball z (mem_ball.mpr <| by
          rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I])
        rw [(TangentBundle.continuousLinearMapAt_trivializationAt
          ((extChartAt_source I c) ▸ hz_b.1.1)).symm]
        exact hz_b.2.le
    let Kc : ℝ := 2 * (‖e.continuousLinearMapAt ℝ c‖ + 1)
    have hKc : 0 < Kc := by positivity
    refine ⟨ρ / 3, C_mor * Mg * Kc ^ α, by positivity, by positivity,
      fun {u} {g} hW hu x hx y hy ↦ ?_⟩
    obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp1 hW
    obtain ⟨hUv, hgrad_bd⟩ := hTw u g w hwv hwg
    have hx_in := (hball x (ball_subset_ball (by linarith) hx)).1
    have hy_in := (hball y (ball_subset_ball (by linarith) hy)).1
    let Ω : Opens E := ⟨ball (φ c) (r / 2), isOpen_ball⟩
    have hΩ_t : (Ω : Set E) ⊆ φ.target := (ball_subset_ball (by linarith)).trans hrt
    have _ : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hval_int : IntegrableOn (TauCeti.W1p.value (T w)) (Ω : Set E) μ :=
      (Lp.memLp (TauCeti.W1p.value (T w))).integrable
        (by simpa [pE] using ENNReal.ofReal_le_ofReal hp1.le)
    have hprec := TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
      hval_int.locallyIntegrableOn hUv
      (hu.continuousOn.comp ((continuousOn_extChartAt_symm c).mono hΩ_t) (mapsTo_univ _ _))
    have hcb : closedBall (φ x) (2 * dist (φ x) (φ y)) ⊆ (Ω : Set E) := fun z hz ↦ by
      have : dist (φ x) (φ y) < r / 5 := by
        linarith [dist_triangle (φ x) (φ c) (φ y), dist_comm (φ c) (φ y),
          mem_ball.mp hx_in.2, mem_ball.mp hy_in.2]
      change dist z (φ c) < r / 2
      linarith [dist_triangle z (φ x) (φ c), mem_closedBall.mp hz, mem_ball.mp hx_in.2]
    have h1 := hmor (T w) hcb
    rw [hprec (ball_subset_ball (by linarith) hx_in.2),
      hprec (ball_subset_ball (by linarith) hy_in.2)] at h1; dsimp only at h1
    rw [φ.left_inv hx_in.1, φ.left_inv hy_in.1, Real.dist_eq, hα_eq] at h1
    have hmono : (eLpNorm (TauCeti.W1p.gradient (T w)) pE
          (μ.restrict (ball (φ x) (2 * dist (φ x) (φ y))))).toReal ≤
        (eLpNorm (TauCeti.W1p.gradient (T w)) pE (μ.restrict (Ω : Set E))).toReal :=
      (TauCeti.W1p.toReal_eLpNorm_gradient_le_norm (T w)
        (ball_subset_closedBall.trans hcb)).trans_eq (Lp.norm_def _)
    have hE_nn : 0 ≤ (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
    have hd_le : dist (φ x) (φ y) ≤ Kc * dist x y := by
      have h3 := hdist_le x y
        ((TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x c).symm ▸ mem_ball.mp hx)
        ((TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I y c).symm ▸ mem_ball.mp hy)
      rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I] at h3
      have hinv : e.continuousLinearMapAt ℝ c (e.symmL ℝ c (φ y - φ x)) = φ y - φ x :=
        e.continuousLinearMapAt_symmL hc_base (φ y - φ x)
      rw [dist_comm, dist_eq_norm, ← hinv]
      have hop : ‖e.continuousLinearMapAt ℝ c (e.symmL ℝ c (φ y - φ x))‖ ≤
          (‖e.continuousLinearMapAt ℝ c‖ + 1) * ‖e.symmL ℝ c (φ y - φ x)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by nlinarith [norm_nonneg (e.symmL ℝ c (φ y - φ x))])
      exact (hop.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq
        (by dsimp only [Kc]; ring)
    have hpow : dist (φ x) (φ y) ^ α ≤ Kc ^ α * dist x y ^ α :=
      (Real.rpow_le_rpow dist_nonneg hd_le hα_pos.le).trans_eq
        (Real.mul_rpow hKc.le dist_nonneg)
    calc |u x - u y| ≤ C_mor * (Mg * (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p)) *
          (Kc ^ α * dist x y ^ α) := h1.trans (by gcongr; exact hmono.trans hgrad_bd)
      _ = C_mor * Mg * Kc ^ α * dist x y ^ α *
          (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := by ring
  choose δ Cc hδ hCc hloc_bd using hloc
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun c : M ↦ ball c (δ c / 2))
    (fun _ ↦ isOpen_ball) (fun c _ ↦ mem_iUnion.mpr ⟨c, mem_ball_self (half_pos (hδ c))⟩)
  have hs_ne : s.Nonempty := let ⟨x₀⟩ := (inferInstance : Nonempty M)
    let ⟨c, hcs, _⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x₀)); ⟨c, hcs⟩
  let δ₀ : ℝ := s.inf' hs_ne fun c ↦ δ c / 2
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ ↦ half_pos (hδ c)
  let C_loc : ℝ := s.sup' hs_ne Cc
  have hC_loc_pos : 0 < C_loc :=
    lt_of_lt_of_le (hCc hs_ne.choose) (Finset.le_sup' Cc hs_ne.choose_spec)
  have hclose : ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x}, HasWeakMGradientLp I p u g →
      Continuous u → ∀ x y : M, dist x y < δ₀ → |u x - u y| ≤ C_loc * dist x y ^ α *
        (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := fun {u} {g} hW hu x y hxy ↦ by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
    have hE_nn : 0 ≤ (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
    have hCc_le : Cc c ≤ C_loc := Finset.le_sup' Cc hcs
    exact (hloc_bd c hW hu x (ball_subset_ball (by linarith [hδ c]) hxc) y (mem_ball.mpr <| by
      linarith [dist_triangle y x c, dist_comm y x, mem_ball.mp hxc,
        hxy.trans_le (Finset.inf'_le (fun a ↦ δ a / 2) hcs)])).trans (by gcongr)
  obtain ⟨C_P, hC_P, hPoinc⟩ := exists_poincare_const_hasWeakMGradientLp (I := I) (M := M) hp1
  obtain ⟨s2, v_min, hv_min, hs2_cov, hv_le⟩ :=
    exists_ball_cover_min_vol (TauCeti.riemannianVolume I M) (half_pos hδ₀_pos)
  let K_osc : ℝ := C_loc * δ₀ ^ α + (2 * C_P / v_min) ^ (1 / p)
  have hK_osc : 0 < K_osc := by positivity
  let C_glob : ℝ := max C_loc (2 * K_osc / δ₀ ^ α)
  refine ⟨C_glob, lt_of_lt_of_le hC_loc_pos (le_max_left _ _), fun {u} {g} hW hu x y ↦ ?_⟩
  rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
  let dV := TauCeti.riemannianVolume I M; let E_p : ℝ := (∫ z, ‖g z‖ ^ p ∂dV) ^ (1 / p)
  have hE_nn : 0 ≤ E_p :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  by_cases hxy : dist x y < δ₀
  · exact (hclose hW hu x y hxy).trans (by have : C_loc ≤ C_glob := le_max_left _ _; gcongr)
  · push Not at hxy
    by_cases hEg0 : ∫ z, ‖g z‖ ^ p ∂dV = 0
    · obtain ⟨c₀, hc₀⟩ := exists_ae_eq_const_of_hasWeakMGradientLp_integral_eq_zero hp1 hW hEg0
      have hu_eq : ∀ z : M, u z = c₀ := fun z ↦ by
        by_contra hne
        exact (Measure.IsOpenPosMeasure.open_pos (μ := TauCeti.riemannianVolume I M)
          _ (isOpen_ne_fun hu continuous_const) ⟨z, hne⟩) hc₀
      rw [hu_eq x, hu_eq y, sub_self, abs_zero]; positivity
    · have hEg_pos : 0 < ∫ z, ‖g z‖ ^ p ∂dV :=
        lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Ne.symm hEg0)
      have hEp_pow : E_p ^ p = ∫ z, ‖g z‖ ^ p ∂dV := by
        dsimp only [E_p]; rw [one_div, Real.rpow_inv_rpow hEg_pos.le hp0.ne']
      have hpt_mean : ∀ z : M, |u z - ⨍ w, u w ∂dV| ≤ K_osc * E_p := fun z ↦ by
        obtain ⟨c, hcs, hzc⟩ := hs2_cov z; let B := ball c (δ₀ / 2)
        have hmean_B : ∃ w ∈ B, |u w - ⨍ y, u y ∂dV| ≤ (2 * C_P / v_min) ^ (1 / p) * E_p := by
          by_contra hnot; push Not at hnot
          have hint : Integrable (fun w ↦ |u w - ⨍ y, u y ∂dV| ^ p) dV :=
            ((hu.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hp0.le)
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hle1 : ∫ _w in B, ((2 * C_P / v_min) ^ (1 / p) * E_p) ^ p ∂dV ≤
              ∫ w in B, |u w - ⨍ y, u y ∂dV| ^ p ∂dV :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top dV _)) hint.integrableOn
              isOpen_ball.measurableSet fun w hw ↦
                Real.rpow_le_rpow (by positivity) (hnot w hw).le hp0.le
          have hcalc : ∫ _w in B, ((2 * C_P / v_min) ^ (1 / p) * E_p) ^ p ∂dV =
              dV.real B * ((2 * C_P / v_min) * ∫ w, ‖g w‖ ^ p ∂dV) := by
            rw [setIntegral_const, smul_eq_mul, Real.mul_rpow (by positivity) hE_nn,
              one_div, Real.rpow_inv_rpow (by positivity) hp0.ne', hEp_pow]
          have hge : 2 * C_P * ∫ w, ‖g w‖ ^ p ∂dV ≤
              dV.real B * ((2 * C_P / v_min) * ∫ w, ‖g w‖ ^ p ∂dV) :=
            (le_mul_of_one_le_left (show 0 ≤ 2 * C_P * ∫ w, ‖g w‖ ^ p ∂dV by positivity)
              ((one_le_div hv_min).mpr (hv_le c hcs))).trans_eq (by ring)
          have hle_tot : ∫ w in B, |u w - ⨍ y, u y ∂dV| ^ p ∂dV ≤
              ∫ w, |u w - ⨍ y, u y ∂dV| ^ p ∂dV :=
            setIntegral_le_integral hint
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
          nlinarith [hPoinc hW]
        obtain ⟨w, hwB, hw_bd⟩ := hmean_B
        have hzw : dist z w < δ₀ := by
          linarith [dist_triangle z c w, dist_comm c w, mem_ball.mp hzc, mem_ball.mp hwB]
        have h1 : |u z - u w| ≤ C_loc * δ₀ ^ α * E_p := (hclose hW hu z w hzw).trans (by gcongr)
        dsimp only [K_osc]; linarith [abs_sub_le (u z) (u w) (⨍ y, u y ∂dV)]
      have hdiff : |u x - u y| ≤ 2 * K_osc * E_p := by
        have htri := abs_sub_le (u x) (⨍ w, u w ∂dV) (u y)
        rw [abs_sub_comm (⨍ w, u w ∂dV) (u y)] at htri; linarith [hpt_mean x, hpt_mean y]
      have hpow : 1 ≤ (dist x y / δ₀) ^ α :=
        Real.one_rpow α ▸ Real.rpow_le_rpow zero_le_one ((one_le_div hδ₀_pos).mpr hxy) hα_pos.le
      have hC2 : 2 * K_osc / δ₀ ^ α ≤ C_glob := le_max_right _ _
      calc |u x - u y| ≤ 2 * K_osc * E_p * (dist x y / δ₀) ^ α :=
            hdiff.trans (le_mul_of_one_le_right (by positivity) hpow)
        _ = 2 * K_osc / δ₀ ^ α * dist x y ^ α * E_p := by
            rw [Real.div_rpow dist_nonneg hδ₀_pos.le]; ring
        _ ≤ C_glob * dist x y ^ α * E_p := by gcongr

private lemma exists_continuous_ae_eq_inner
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g) :
    ∃ u' : M → ℝ, Continuous u' ∧ u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      HasWeakMGradientLp I p u' g := by
  classical
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E).addHaar
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  let _ := fact_one_le_ofReal hp1
  let dV := TauCeti.riemannianVolume I M
  have hn_lt_pE : (finrank ℝ E : ℝ≥0∞) < ENNReal.ofReal p :=
    ENNReal.ofReal_natCast _ ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1)).mpr hp
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp1 hW
  have hloc : ∀ c : M, ∃ (V : Set M) (vc : M → ℝ),
      IsOpen V ∧ c ∈ V ∧ ContinuousOn vc V ∧ vc =ᵐ[dV.restrict V] u := fun c ↦ by
    let φ := extChartAt I c
    obtain ⟨_, _, r, hr, hrt, hball⟩ :=
      exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
    let Ω : Opens E := ⟨ball (φ c) (r / 2), isOpen_ball⟩
    have hcl : closure (Ω : Set E) ⊆ closedBall (φ c) (r / 2) :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    have hΩ_sub : closure (Ω : Set E) ⊆ φ.target :=
      hcl.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrt)
    obtain ⟨T, _, hTw⟩ := exists_chartPullback_clm (I := I) (M := M) (μ := μ) hp1 c Ω
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl) hΩ_sub
    obtain ⟨hUv, _⟩ := hTw u g w hwv hwg
    obtain ⟨chartFwd, hV_open, hcV, hfwd, hmeas, hmap⟩ := exists_chartFwd_map_le (I := I) c
      (half_pos hr) (subset_closure.trans hΩ_sub)
      fun y hy ↦ (hball y (ball_subset_ball (by linarith) hy)).2.2.le
    refine ⟨φ.source ∩ φ ⁻¹' ball (φ c) (r / 2),
      fun x ↦ TauCeti.MeasureTheory.preciseRepresentative μ (TauCeti.W1p.value (T w)) (φ x),
      hV_open, hcV, (TauCeti.W1p.continuousOn_preciseRepresentative hn_lt_pE (T w)).comp
        ((continuousOn_extChartAt c).mono inter_subset_left) (fun _ hx ↦ hx.2), ?_⟩
    filter_upwards [(QuasiMeasurePreserving.of_map_le_smul hmeas.aemeasurable hmap).ae
        ((TauCeti.W1p.ae_eq_preciseRepresentative (T w)).symm.trans hUv),
      ae_restrict_mem hV_open.measurableSet] with x hx hxV
    change TauCeti.MeasureTheory.preciseRepresentative μ (TauCeti.W1p.value (T w))
      (chartFwd x) = u (φ.symm (chartFwd x)) at hx
    rwa [hfwd x hxV, φ.left_inv hxV.1] at hx
  choose V vc hV_open hcV hvc_cont hvc_ae using hloc
  have hagree : ∀ c₁ c₂ : M, ∀ x ∈ V c₁ ∩ V c₂, vc c₁ x = vc c₂ x := fun c₁ c₂ x hx ↦ by
    have hae : vc c₁ =ᵐ[dV.restrict (V c₁ ∩ V c₂)] vc c₂ :=
      ((hvc_ae c₁).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        ((hvc_ae c₂).symm.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))
    have hopen : IsOpen (V c₁ ∩ V c₂) := (hV_open c₁).inter (hV_open c₂)
    by_contra hne
    let W : Set M := (V c₁ ∩ V c₂) ∩ (fun z ↦ vc c₁ z - vc c₂ z) ⁻¹' {0}ᶜ
    have hW_zero : dV W = 0 := by
      have h1 : dV.restrict (V c₁ ∩ V c₂) {z | vc c₁ z ≠ vc c₂ z} = 0 := hae
      rw [Measure.restrict_apply' hopen.measurableSet, inter_comm] at h1
      convert h1 using 2; ext z; simp [W, sub_ne_zero]
    exact (Measure.IsOpenPosMeasure.open_pos (μ := TauCeti.riemannianVolume I M) W
      (((hvc_cont c₁).mono inter_subset_left).sub ((hvc_cont c₂).mono inter_subset_right)
        |>.isOpen_inter_preimage hopen isOpen_compl_singleton)
      ⟨x, hx, sub_ne_zero.mpr hne⟩) hW_zero
  let u' : M → ℝ := fun x ↦ vc x x
  have hu'_eq : ∀ c : M, EqOn u' (vc c) (V c) := fun c x hx ↦ hagree x c x ⟨hcV x, hx⟩
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun c _ ↦ mem_iUnion.mpr ⟨c, hcV c⟩)
  have hu'_ae : u' =ᵐ[dV] u := by
    refine measure_mono_null (t := ⋃ c ∈ (s : Set M), V c ∩ {x | u' x ≠ u x})
      (fun x hx ↦ let ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
        mem_iUnion₂.mpr ⟨c, hcs, hxc, hx⟩)
      ((measure_biUnion_null_iff s.countable_toSet).mpr fun c _ ↦ ?_)
    have h2 : dV.restrict (V c) {x | u' x ≠ u x} = 0 :=
      EventuallyEq.trans ((ae_restrict_mem (hV_open c).measurableSet).mono fun x hx ↦
        hu'_eq c hx) (hvc_ae c)
    rwa [Measure.restrict_apply' (hV_open c).measurableSet, Set.inter_comm] at h2
  exact ⟨u', continuous_iff_continuousAt.mpr fun c ↦
      ((hvc_cont c).congr (hu'_eq c)).continuousAt ((hV_open c).mem_nhds (hcV c)),
    hu'_ae, hasWeakMGradientLp_congr_ae hp1 hW hu'_ae.symm EventuallyEq.rfl⟩

end InnerModelHelpers

end Helpers

/-! ### 2. Global Morrey–Hölder embedding, continuous representatives, and `C¹` approximation -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global Morrey–Hölder embedding on compact connected boundaryless Riemannian manifolds
(`0 < n < p`)**: there exists `C > 0` depending only on `(M, g, p)` such that every continuous
`(u, g)` with `HasWeakMGradientLp I p u g` satisfies
`|u x - u y| ≤ C * (riemannianEDist I x y).toReal ^ ((p - n) / p) * (∫ ‖g‖^p dV)^(1/p)`. -/
theorem exists_morrey_holder_const_of_hasWeakMGradientLp [T2Space M]
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ} {g : (x : M) → TangentSpace I x},
      HasWeakMGradientLp I p u g → Continuous u → ∀ x y : M,
        |u x - u y| ≤
          C * (riemannianEDist I x y).toReal ^ ((p - (finrank ℝ E : ℝ)) / p) *
            (∫ z, ‖g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1, _, hΦs_inner, _, hmps, hedist, -, hT2⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have _ : T2Space N := hT2 inferInstance
  have hfin : finrank ℝ F = finrank ℝ E := finrank_euclideanSpace_fin
  obtain ⟨C, hC, hmor⟩ := exists_morrey_holder_const_inner (I := 𝓘(ℝ, F)) (M := N)
    (hfin.symm ▸ hn) (hfin.symm ▸ hp)
  refine ⟨C, hC, fun {u} {g} hW hu x y ↦ ?_⟩
  have h1 := hmor (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1
    hΦs_inner hmps hW) (hu.comp Φ.symm.continuous) (Φ x) (Φ y)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply, hfin] at h1
  rwa [hedist x y, integral_norm_pushTangent_rpow Φ hΦ_c1 hΦs_c1 hΦs_inner hmps g p] at h1

/-- **Continuous representative of `W^{1,p}` functions above dimension (`0 < n < p`)**: every
`(u, g)` satisfying `HasWeakMGradientLp I p u g` admits a continuous representative `u'` agreeing
almost everywhere with `u` and sharing the weak gradient `g`. -/
theorem exists_continuous_ae_eq_of_hasWeakMGradientLp
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g) :
    ∃ u' : M → ℝ, Continuous u' ∧ u' =ᵐ[TauCeti.riemannianVolume I M] u ∧
      HasWeakMGradientLp I p u' g := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1,
      hΦ_inner, hΦs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hfin : finrank ℝ F = finrank ℝ E := finrank_euclideanSpace_fin
  obtain ⟨v, hv_cont, hv_ae, hv_W⟩ := exists_continuous_ae_eq_inner (I := 𝓘(ℝ, F)) (M := N)
    (hfin.symm ▸ hn) (hfin.symm ▸ hp)
    (hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner hmps hW)
  have hback := hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦ_inner
    hmp hv_W
  rw [pushTangent_symm_pushTangent Φ hΦ_c1 hΦs_c1 g] at hback
  refine ⟨v ∘ Φ, hv_cont.comp Φ.continuous, ?_, hback⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae hv_ae] with x hx
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hx

/-- **Simultaneous uniform, `W^{1,p}`, and Hölder approximation by `C¹` functions (`0 < n < p`)**:
for every continuous `(u, g)` with `HasWeakMGradientLp I p u g` and every `ε > 0`, there exists
`φ ∈ C¹(M, ℝ)` satisfying `|φ x - u x| < ε` everywhere, `(∫ ‖∇φ - g‖^p dV)^(1/p) < ε`, and
`|(φ x - u x) - (φ y - u y)| ≤ ε * (riemannianEDist I x y).toReal ^ ((p - n) / p)` for all
`x, y : M`. -/
theorem exists_contMDiff_one_approx_uniform_and_energy [T2Space M]
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p)
    {u : M → ℝ} {g : (x : M) → TangentSpace I x}
    (hW : HasWeakMGradientLp I p u g) (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ ∧
      (∀ x : M, |φ x - u x| < ε) ∧
      (∫ z, ‖mgradient I φ z - g z‖ ^ p ∂(TauCeti.riemannianVolume I M)) ^ (1 / p) < ε ∧
      (∀ x y : M, |(φ x - u x) - (φ y - u y)| ≤
        ε * (riemannianEDist I x y).toReal ^ ((p - (finrank ℝ E : ℝ)) / p)) := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let _ := fact_one_le_ofReal hp1
  let dV := TauCeti.riemannianVolume I M
  let α : ℝ := (p - (finrank ℝ E : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  obtain ⟨C_M, hC_M, hmor⟩ := exists_morrey_holder_const_of_hasWeakMGradientLp (I := I) (M := M)
    hn hp
  obtain ⟨_, _, uSeq, huSeq, _, _, hconv_u, hconv_g⟩ := (hasWeakMGradientLp_iff ..).mp hW
  have _ : Nonempty M := inferInstanceAs (Nonempty M)
  have hvol_pos : 0 < dV.real Set.univ := ENNReal.toReal_pos
    (Measure.IsOpenPosMeasure.open_pos (μ := TauCeti.riemannianVolume I M) Set.univ isOpen_univ
      Set.univ_nonempty) (measure_ne_top dV Set.univ)
  obtain ⟨D0, hD0⟩ := (isCompact_univ.prod isCompact_univ |>.image
    (continuous_dist : Continuous fun q : M × M ↦ dist q.1 q.2)).bddAbove
  let D : ℝ := max D0 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdist_le_D : ∀ x y : M, (riemannianEDist I x y).toReal ≤ D := fun x y ↦ by
    rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
    exact (hD0 ⟨(x, y), ⟨mem_univ x, mem_univ y⟩, rfl⟩).trans (le_max_left _ _)
  have hEp_g : Tendsto (fun k ↦ (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p))
      atTop (𝓝 0) := by
    simpa only [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      hconv_g.rpow_const (p := 1 / p) (Or.inr (by positivity))
  have hEp_u : Tendsto (fun k ↦ (∫ z, |uSeq k z - u z| ^ p ∂dV) ^ (1 / p)) atTop (𝓝 0) := by
    simpa only [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      hconv_u.rpow_const (p := 1 / p) (Or.inr (by positivity))
  let δ_g : ℝ := min ε (min (ε / C_M) (ε / (2 * C_M * D ^ α)))
  let δ_u : ℝ := ε / (2 * (dV.real Set.univ) ^ (-(1 / p)))
  obtain ⟨k, hkg, hku⟩ := ((hEp_g.eventually (gt_mem_nhds (show 0 < δ_g by positivity))).and
    (hEp_u.eventually (gt_mem_nhds (show 0 < δ_u by positivity)))).exists
  have hW_diff : HasWeakMGradientLp I p (fun z ↦ uSeq k z - u z)
      (fun z ↦ mgradient I (uSeq k) z - g z) :=
    hasWeakMGradientLp_sub_general hp1 (hasWeakMGradientLp_of_contMDiff hp0 (huSeq k)) hW
  have hmor_k := hmor hW_diff ((huSeq k).continuous.sub hu)
  have hhol_k : ∀ x y : M, |(uSeq k x - u x) - (uSeq k y - u y)| ≤
      ε * (riemannianEDist I x y).toReal ^ α := fun x y ↦ by
    have h1 := (le_div_iff₀ hC_M).mp (hkg.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc |(uSeq k x - u x) - (uSeq k y - u y)|
        ≤ (C_M * (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p)) *
            (riemannianEDist I x y).toReal ^ α := by linarith [hmor_k x y]
      _ ≤ ε * (riemannianEDist I x y).toReal ^ α := by gcongr; linarith
  have hunif_k : ∀ x : M, |uSeq k x - u x| < ε := fun x ↦ by
    have hmem_diff : MemLp (fun z ↦ uSeq k z - u z) (ENNReal.ofReal p) dV :=
      ((hasWeakMGradientLp_iff ..).mp hW_diff).1
    have hint_diff : Integrable (fun z ↦ uSeq k z - u z) dV :=
      hmem_diff.integrable (by simpa using ENNReal.ofReal_le_ofReal hp1.le)
    let Lpdiff : Lp ℝ (ENNReal.ofReal p) dV := hmem_diff.toLp _
    have havg_le : |⨍ y, (uSeq k y - u y) ∂dV| ≤
        (dV.real Set.univ) ^ (-(1 / p)) * (∫ z, |uSeq k z - u z| ^ p ∂dV) ^ (1 / p) := by
      rw [average_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
      have hbd := Lp.integral_norm_le_mul_norm Lpdiff
      have heq1 : ∫ z, ‖Lpdiff z‖ ∂dV = ∫ z, |uSeq k z - u z| ∂dV :=
        integral_congr_ae (hmem_diff.coeFn_toLp.mono fun _ hz ↦ by
          dsimp only [Lpdiff]; rw [hz, Real.norm_eq_abs])
      have hpeq : ‖Lpdiff‖ = (∫ z, |uSeq k z - u z| ^ p ∂dV) ^ (1 / p) := by
        have h1 := lp_norm_rpow_eq_integral hp0 Lpdiff
        have h2 : ∫ z, ‖Lpdiff z‖ ^ p ∂dV = ∫ z, |uSeq k z - u z| ^ p ∂dV :=
          integral_congr_ae (hmem_diff.coeFn_toLp.mono fun _ hz ↦ by
            dsimp only [Lpdiff]; rw [hz, Real.norm_eq_abs])
        rw [h2] at h1; rw [← Real.rpow_rpow_inv (norm_nonneg Lpdiff) hp0.ne', h1, one_div]
      rw [ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, ← measureReal_def,
        heq1, hpeq] at hbd
      have hpow_eq : (dV.real Set.univ)⁻¹ * (dV.real Set.univ) ^ (1 - 1 / p) =
          (dV.real Set.univ) ^ (-(1 / p)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hvol_pos]; congr 1; ring
      exact (mul_le_mul_of_nonneg_left (((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))).trans hbd)
        (by positivity)).trans_eq (by rw [← mul_assoc, hpow_eq])
    have hosc_le : |(uSeq k x - u x) - ⨍ y, (uSeq k y - u y) ∂dV| ≤
        C_M * D ^ α * (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p) := by
      have hsub_avg : (uSeq k x - u x) - ⨍ y, (uSeq k y - u y) ∂dV =
          ⨍ y, ((uSeq k x - u x) - (uSeq k y - u y)) ∂dV := by
        rw [average_eq, average_eq, integral_sub (integrable_const _) hint_diff, integral_const,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc,
          inv_mul_cancel₀ hvol_pos.ne', one_mul]
      rw [hsub_avg, average_eq, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
      have hle_pt : ∀ y : M, |(uSeq k x - u x) - (uSeq k y - u y)| ≤
          C_M * D ^ α * (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p) := fun y ↦ by
        have h2 := Real.rpow_le_rpow ENNReal.toReal_nonneg (hdist_le_D x y) hα_pos.le
        have hE_nn : 0 ≤ (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p) :=
          Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
        exact (hmor_k x y).trans (by gcongr)
      exact (mul_le_mul_of_nonneg_left (((norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))).trans
        (integral_mono_of_nonneg (μ := dV) (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const
            (C_M * D ^ α * (∫ z, ‖mgradient I (uSeq k) z - g z‖ ^ p ∂dV) ^ (1 / p)))
          (Eventually.of_forall hle_pt))) (by positivity)).trans_eq
        (by rw [integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul])
    have htri := abs_sub_le (uSeq k x - u x) (⨍ y, (uSeq k y - u y) ∂dV) 0
    have h1 := (lt_div_iff₀ (show 0 < 2 * C_M * D ^ α by positivity)).mp
      (hkg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (lt_div_iff₀ (show 0 < 2 * (dV.real Set.univ) ^ (-(1 / p)) by positivity)).mp hku
    simp only [sub_zero] at htri; linarith
  exact ⟨uSeq k, huSeq k, hunif_k, hkg.trans_le (min_le_left _ _), hhol_k⟩

/-! ### 3. Weak compactness, Rellich–Morrey uniform compactness, and weak gradient-norm limits -/

/-- **General-model Rellich–Kondrachov compactness and weak lower semicontinuity of `p`-Dirichlet
energy (`1 < p`)**: removes the `[InnerProductSpace ℝ E]` assumption via the Euclidean inner-model
isometry reduction. -/
theorem exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp_general
    {p : ℝ} (hp : 1 < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    (hW : ∀ k, HasWeakMGradientLp I p (uSeq k) (gSeq k)) {C : ℝ}
    (hC_u : ∀ k, ∫ x, |uSeq k x| ^ p ∂(TauCeti.riemannianVolume I M) ≤ C)
    (hC_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ p ∂(TauCeti.riemannianVolume I M) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : M → ℝ) (g : (x : M) → TangentSpace I x),
      StrictMono φ ∧ HasWeakMGradientLp I p u g ∧
      Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ p ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 0) ∧
      ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) ≤
        liminf (fun j ↦ ENNReal.ofReal
          (∫ x, ‖gSeq (φ j) x‖ ^ p ∂(TauCeti.riemannianVolume I M))) atTop := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1,
      hΦ_inner, hΦs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hemb_s := Φ.symm.measurableEmbedding
  have hW' : ∀ k, HasWeakMGradientLp 𝓘(ℝ, F) p (uSeq k ∘ Φ.symm)
      (pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ (gSeq k)) := fun k ↦
    hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner hmps (hW k)
  have hC_u' : ∀ k, ∫ y, |(uSeq k ∘ Φ.symm) y| ^ p ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) ≤ C :=
    fun k ↦ (hmps.integral_comp hemb_s (fun x ↦ |uSeq k x| ^ p)).trans_le (hC_u k)
  have hC_g' : ∀ k, ∫ y, ‖pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ (gSeq k) y‖ ^ p
      ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) ≤ C := fun k ↦ by
    rw [integral_norm_pushTangent_rpow Φ hΦ_c1 hΦs_c1 hΦs_inner hmps]; exact hC_g k
  obtain ⟨φ, u', g', hφ, hWlim', hconv', hlsc'⟩ :=
    exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp hp hW' hC_u' hC_g'
  let u : M → ℝ := u' ∘ Φ
  let g : (x : M) → TangentSpace I x := pushTangent (I₁ := 𝓘(ℝ, F)) (I₂ := I) Φ.symm g'
  have hconv : Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ p
      ∂(TauCeti.riemannianVolume I M)) atTop (𝓝 0) :=
    hconv'.congr fun j ↦ by
      have heq : (fun y ↦ |(uSeq (φ j) ∘ Φ.symm) y - u' y| ^ p) =
          (fun x ↦ |uSeq (φ j) x - u x| ^ p) ∘ Φ.symm := funext fun y ↦ by
        dsimp only [u, Function.comp_apply]; rw [Φ.apply_symm_apply]
      rw [heq]; exact hmps.integral_comp hemb_s (fun x ↦ |uSeq (φ j) x - u x| ^ p)
  have hg_eq : ∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M) =
      ∫ y, ‖g' y‖ ^ p ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) :=
    integral_norm_pushTangent_rpow (I₁ := 𝓘(ℝ, F)) (I₂ := I) Φ.symm hΦs_c1 hΦ_c1 hΦ_inner hmp g' p
  have hlsc : ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) ≤
      liminf (fun j ↦ ENNReal.ofReal
        (∫ x, ‖gSeq (φ j) x‖ ^ p ∂(TauCeti.riemannianVolume I M))) atTop := by
    rw [hg_eq]
    exact hlsc'.trans_eq <| congrArg (fun f ↦ liminf f atTop) (funext fun j ↦ congrArg
      ENNReal.ofReal (integral_norm_pushTangent_rpow (I₁ := I) (I₂ := 𝓘(ℝ, F))
        Φ hΦ_c1 hΦs_c1 hΦs_inner hmps (gSeq (φ j)) p))
  exact ⟨φ, u, g, hφ, hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1
    hΦ_inner hmp hWlim', hconv, hlsc⟩

/-- **Rellich–Morrey uniform compactness (`0 < n < p`)**: every sequence of continuous `W^{1,p}`
functions with uniformly bounded `L^p` norms and `p`-Dirichlet energies admits a subsequence
converging uniformly to a continuous `W^{1,p}` limit `(u, g)` with lower semicontinuous
`p`-Dirichlet energy. -/
theorem exists_subseq_tendstoUniformly_of_hasWeakMGradientLp [T2Space M]
    {p : ℝ} (hn : 0 < finrank ℝ E) (hp : (finrank ℝ E : ℝ) < p)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    (hcont : ∀ k, Continuous (uSeq k))
    (hW : ∀ k, HasWeakMGradientLp I p (uSeq k) (gSeq k)) {C : ℝ}
    (hC_u : ∀ k, ∫ x, |uSeq k x| ^ p ∂(TauCeti.riemannianVolume I M) ≤ C)
    (hC_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ p ∂(TauCeti.riemannianVolume I M) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : M → ℝ) (g : (x : M) → TangentSpace I x),
      StrictMono φ ∧ Continuous u ∧ HasWeakMGradientLp I p u g ∧
      TendstoUniformly (fun j ↦ uSeq (φ j)) u atTop ∧
      ENNReal.ofReal (∫ x, ‖g x‖ ^ p ∂(TauCeti.riemannianVolume I M)) ≤
        liminf (fun j ↦ ENNReal.ofReal
          (∫ x, ‖gSeq (φ j) x‖ ^ p ∂(TauCeti.riemannianVolume I M))) atTop := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let dV := TauCeti.riemannianVolume I M
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn) hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let α : ℝ := (p - (finrank ℝ E : ℝ)) / p
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hp) hp0
  obtain ⟨φ, u₀, g, hφ, hW₀, hconv₀, hlsc⟩ :=
    exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp_general hp1 hW hC_u hC_g
  obtain ⟨u, hu_cont, hu_ae, hWu⟩ := exists_continuous_ae_eq_of_hasWeakMGradientLp hn hp hW₀
  have hconv : Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ p ∂dV) atTop (𝓝 0) :=
    hconv₀.congr fun j ↦ integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  obtain ⟨C_M, hC_M, hmor⟩ := exists_morrey_holder_const_of_hasWeakMGradientLp (I := I) (M := M)
    hn hp
  let M_g : ℝ := (max C 0) ^ (1 / p) + 1
  have hM_g : 0 < M_g := by positivity
  have hholder_seq : ∀ j x y, |uSeq (φ j) x - uSeq (φ j) y| ≤ C_M * M_g * dist x y ^ α :=
    fun j x y ↦ by
      have h1 := hmor (hW (φ j)) (hcont (φ j)) x y
      rw [← TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y] at h1
      have hbd : (∫ z, ‖gSeq (φ j) z‖ ^ p ∂dV) ^ (1 / p) ≤ M_g :=
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          ((hC_g (φ j)).trans (le_max_left _ _)) (by positivity)).trans (by linarith)
      calc |uSeq (φ j) x - uSeq (φ j) y| ≤ C_M * dist x y ^ α * M_g := h1.trans (by gcongr)
        _ = C_M * M_g * dist x y ^ α := by ring
  refine ⟨φ, u, g, hφ, hu_cont, hWu, Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_, hlsc⟩
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu_cont) (ε / 3) (by positivity)
  let δ₂ : ℝ := (ε / (3 * C_M * M_g)) ^ (1 / α)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨s, v_min, hv_min, hs_cov, hv_le⟩ :=
    exists_ball_cover_min_vol (TauCeti.riemannianVolume I M) (half_pos hδ)
  filter_upwards [hconv.eventually (gt_mem_nhds (show 0 < v_min * (ε / 3) ^ p by positivity))]
    with j hj x
  rw [Real.dist_eq, abs_sub_comm]
  by_contra hge; push Not at hge
  obtain ⟨c, hcs, hxc⟩ := hs_cov x
  have hlow : ∀ y ∈ ball c (min δ₁ δ₂ / 2), (ε / 3) ^ p ≤ |uSeq (φ j) y - u y| ^ p := fun y hy ↦ by
    have hxy : dist x y < min δ₁ δ₂ := by
      linarith [dist_triangle x c y, dist_comm c y, mem_ball.mp hxc, mem_ball.mp hy]
    have hdu : |u x - u y| < ε / 3 := by
      simpa only [Real.dist_eq] using huc (hxy.trans_le (min_le_left _ _))
    have hdseq : |uSeq (φ j) x - uSeq (φ j) y| ≤ ε / 3 := by
      have h2 : δ₂ ^ α = ε / (3 * C_M * M_g) := by
        dsimp only [δ₂]; rw [one_div, Real.rpow_inv_rpow (by positivity) hα_pos.ne']
      calc |uSeq (φ j) x - uSeq (φ j) y| ≤ C_M * M_g * δ₂ ^ α :=
            (hholder_seq j x y).trans (by gcongr; exact hxy.le.trans (min_le_right _ _))
        _ = ε / 3 := by rw [h2]; field_simp [hC_M.ne', hM_g.ne']
    have h1 := abs_sub_le (uSeq (φ j) x) (uSeq (φ j) y) (u x)
    have h2 := abs_sub_le (uSeq (φ j) y) (u y) (u x)
    rw [abs_sub_comm (u y) (u x)] at h2
    exact Real.rpow_le_rpow (by positivity) (by linarith) hp0.le
  have hint_j : Integrable (fun y ↦ |uSeq (φ j) y - u y| ^ p) dV :=
    (((hcont (φ j)).sub hu_cont).abs.rpow_const fun _ ↦ Or.inr hp0.le)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcontra : v_min * (ε / 3) ^ p ≤ ∫ y, |uSeq (φ j) y - u y| ^ p ∂dV := by
    calc v_min * (ε / 3) ^ p ≤ ∫ _y in ball c (min δ₁ δ₂ / 2), (ε / 3) ^ p ∂dV := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hv_le c hcs) (by positivity)
      _ ≤ ∫ y, |uSeq (φ j) y - u y| ^ p ∂dV :=
          (setIntegral_mono_on (integrableOn_const (measure_ne_top dV _))
            hint_j.integrableOn isOpen_ball.measurableSet hlow).trans
            (setIntegral_le_integral hint_j (Eventually.of_forall fun _ ↦
              Real.rpow_nonneg (abs_nonneg _) p))
  linarith

private lemma exists_subseq_weak_gradNorm_inner
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace H' N] [IsManifold I' 1 N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace I' x)]
    {η : ℝ} (hη : 1 < η)
    {uSeq : ℕ → N → ℝ} {gSeq : ℕ → (x : N) → TangentSpace I' x}
    (hW : ∀ k, HasWeakMGradientLp I' η (uSeq k) (gSeq k)) {C : ℝ}
    (hC_u : ∀ k, ∫ x, |uSeq k x| ^ η ∂(TauCeti.riemannianVolume I' N) ≤ C)
    (hC_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ η ∂(TauCeti.riemannianVolume I' N) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : N → ℝ) (g : (x : N) → TangentSpace I' x) (Φ : N → ℝ),
      StrictMono φ ∧ HasWeakMGradientLp I' η u g ∧
      Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ η ∂(TauCeti.riemannianVolume I' N))
        atTop (𝓝 0) ∧
      MemLp Φ (ENNReal.ofReal η) (TauCeti.riemannianVolume I' N) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume I' N), 0 ≤ Φ x) ∧
      (∀ ψ : N → ℝ, MemLp ψ (ENNReal.ofReal (η / (η - 1))) (TauCeti.riemannianVolume I' N) →
        Tendsto (fun j ↦ ∫ x, ‖gSeq (φ j) x‖ * ψ x ∂(TauCeti.riemannianVolume I' N))
          atTop (𝓝 (∫ x, Φ x * ψ x ∂(TauCeti.riemannianVolume I' N)))) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume I' N), ‖g x‖ ≤ Φ x) := by
  let _ := fact_one_le_ofReal hη
  let dV := TauCeti.riemannianVolume I' N
  let pE : ℝ≥0∞ := ENNReal.ofReal η
  let qR : ℝ := η / (η - 1)
  let qE : ℝ≥0∞ := ENNReal.ofReal qR
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hη_sub : 0 < η - 1 := sub_pos.mpr hη
  have hqR0 : 0 < qR := div_pos hη0 hη_sub
  let _ := fact_one_le_ofReal (show 1 < qR by dsimp only [qR]; rw [one_lt_div hη_sub]; linarith)
  have h1ltpE : (1 : ℝ≥0∞) < pE := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hη0).mpr hη
  have h1lepE : (1 : ℝ≥0∞) ≤ pE := h1ltpE.le
  have hconjE : pE.HolderConjugate qE := ENNReal.holderConjugate_iff.mpr <| by
    dsimp only [pE, qE]
    rw [← ENNReal.ofReal_inv_of_pos hη0, ← ENNReal.ofReal_inv_of_pos hqR0,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hη0.le) (inv_nonneg.mpr hqR0.le)]
    have hsum : η⁻¹ + qR⁻¹ = 1 := by dsimp only [qR]; field_simp [hη0.ne', hη_sub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  have _ : qE.HolderConjugate pE := hconjE.symm
  obtain ⟨φ₁, u, g, hφ₁, hWlim, hconv₁, -⟩ :=
    exists_subseq_strongLp_and_liminf_energy_of_hasWeakMGradientLp hη hW hC_u hC_g
  choose wSeq hwv hwg using fun k ↦
    exists_mem_w1pSub_of_hasWeakMGradientLp (I := I') (M := N) hη (hW k)
  let B : ℝ := 2 * (max C 0) ^ (1 / η) + 1
  have hwSeq_bd : ∀ k, ‖wSeq k‖ ≤ B := fun k ↦ by
    have hval := lp_norm_le_of_integral_le hη0 (w1pValL (I := I') (M := N) (wSeq k).val) <|
      (integral_congr_ae ((hwv k).mono fun _ hx ↦ by rw [hx, Real.norm_eq_abs])).trans_le (hC_u k)
    have hgrad := lp_norm_le_of_integral_le hη0 (w1pGradL (I := I') (M := N) (wSeq k).val) <|
      (integral_congr_ae ((hwg k).mono fun _ hx ↦ by
        rw [hx, LinearIsometryEquiv.norm_map])).trans_le (hC_g k)
    exact (norm_le_norm_w1pValL_add_norm_w1pGradL (wSeq k).val).trans (by dsimp only [B]; linarith)
  obtain ⟨_, ⟨w_lim, _, rfl⟩, ψ₁, hψ₁, hw_weak⟩ :=
    (isSeqCompact_toWeakSpace_lp_closedBall (F' := TauCeti.Sobolev1Jet E') (μ := dV)
      h1ltpE ENNReal.ofReal_ne_top B)
      (x := fun j ↦ toWeakSpace ℝ (W1pAmbientJet (I := I') (M := N) η) (wSeq (φ₁ j)).val)
      (fun j ↦ ⟨(wSeq (φ₁ j)).val, mem_closedBall_zero_iff.mpr (hwSeq_bd (φ₁ j)), rfl⟩)
  let fSeq (k : ℕ) : Lp ℝ pE dV := (((hasWeakMGradientLp_iff ..).mp (hW k)).2.1).toLp _
  have hfSeq_bd : ∀ k, ‖fSeq k‖ ≤ B := fun k ↦ by
    have h1 := lp_norm_le_of_integral_le hη0 (fSeq k) <|
      (integral_congr_ae ((((hasWeakMGradientLp_iff ..).mp (hW k)).2.1).coeFn_toLp.mono
        fun x hx ↦ by
          change ‖(fSeq k) x‖ ^ η = ‖gSeq k x‖ ^ η
          dsimp only [fSeq]; rw [hx, Real.norm_of_nonneg (norm_nonneg _)])).trans_le (hC_g k)
    dsimp only [B]; linarith [Real.rpow_nonneg (le_max_right C 0) (1 / η)]
  obtain ⟨_, ⟨Φ_Lp, _, rfl⟩, ψ₂, hψ₂, hf_weak⟩ :=
    (isSeqCompact_toWeakSpace_lp_closedBall (F' := ℝ) (μ := dV) h1ltpE ENNReal.ofReal_ne_top B)
      (x := fun j ↦ toWeakSpace ℝ (Lp ℝ pE dV) (fSeq (φ₁ (ψ₁ j))))
      (fun j ↦ ⟨fSeq (φ₁ (ψ₁ j)), mem_closedBall_zero_iff.mpr (hfSeq_bd (φ₁ (ψ₁ j))), rfl⟩)
  let φ : ℕ → ℕ := φ₁ ∘ ψ₁ ∘ ψ₂
  have hφ : StrictMono φ := hφ₁.comp (hψ₁.comp hψ₂)
  have hw_weak' : Tendsto (fun j ↦ toWeakSpace ℝ (W1pAmbientJet (I := I') (M := N) η)
      (wSeq (φ j)).val) atTop (𝓝 (toWeakSpace ℝ _ w_lim)) := hw_weak.comp hψ₂.tendsto_atTop
  have hw_mem : w_lim ∈ w1pSub (I := I') (M := N) η := by
    have hclosed : IsClosed (toWeakSpace ℝ (W1pAmbientJet (I := I') (M := N) η) ''
        (w1pSub (I := I') (M := N) η : Set (W1pAmbientJet (I := I') (M := N) η))) := by
      rw [← (isClosed_w1pSub (I := I') (M := N) η).closure_eq,
        (w1pSub (I := I') (M := N) η).convex.toWeakSpace_closure ℝ]
      exact isClosed_closure
    exact ((toWeakSpace ℝ _).injective.mem_set_image).mp <|
      hclosed.mem_of_tendsto hw_weak' (Eventually.of_forall fun j ↦
        mem_image_of_mem _ (wSeq (φ j)).property)
  have hconv : Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ η ∂dV) atTop (𝓝 0) :=
    hconv₁.comp (hψ₁.comp hψ₂).tendsto_atTop
  obtain ⟨w_u, hwuv, -⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hη hWlim
  have hval_eq : w1pValL (I := I') (M := N) w_lim = w1pValL (I := I') (M := N) w_u.val := by
    have hval_strong : Tendsto (fun j ↦ w1pValL (I := I') (M := N) (wSeq (φ j)).val)
        atTop (𝓝 (w1pValL (I := I') (M := N) w_u.val)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_zero_of_rpow_tendsto_zero hη0 (fun _ ↦ norm_nonneg _) <| hconv.congr fun j ↦ ?_
      rw [lp_norm_rpow_eq_integral hη0]
      exact integral_congr_ae <| by
        filter_upwards [Lp.coeFn_sub (w1pValL (I := I') (M := N) (wSeq (φ j)).val)
          (w1pValL (I := I') (M := N) w_u.val), hwv (φ j), hwuv] with x hs h1 h2
        rw [hs, Pi.sub_apply, h1, h2, Real.norm_eq_abs]
    by_contra hne
    obtain ⟨ℓ, _, hℓ_apply⟩ := exists_dual_vector'' ℝ
      (w1pValL (I := I') (M := N) w_lim - w1pValL (I := I') (M := N) w_u.val)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hℓ_apply
    have h1 : Tendsto (fun j ↦ ℓ (w1pValL (I := I') (M := N) (wSeq (φ j)).val))
        atTop (𝓝 (ℓ (w1pValL (I := I') (M := N) w_lim))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak'
        (ℓ.comp (w1pValL (I := I') (M := N) (p := η)))
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by
      rw [← hℓ_apply, map_sub, tendsto_nhds_unique h1 ((ℓ.continuous.tendsto _).comp hval_strong),
        sub_self])))
  have hgrad_ae : w1pGradL (I := I') (M := N) w_lim =ᵐ[dV]
      fun x ↦ w1pFrame (I := I') (M := N) x (g x) := by
    let g_lim : (x : N) → TangentSpace I' x :=
      fun x ↦ (w1pFrame (I := I') (M := N) x).symm (w1pGradL (I := I') (M := N) w_lim x)
    have hW_lim2 : HasWeakMGradientLp I' η u g_lim :=
      hasWeakMGradientLp_of_mem_w1pSub hη ⟨w_lim, hw_mem⟩ (hval_eq ▸ hwuv)
        (Eventually.of_forall fun x ↦ by simp [g_lim])
    filter_upwards [hW_lim2.ae_eq_gradient hη hWlim] with x hx
    simpa [g_lim] using congrArg (w1pFrame (I := I') (M := N) x) hx
  have hweak_pair : ∀ ψ : N → ℝ, MemLp ψ qE dV →
      Tendsto (fun j ↦ ∫ x, ‖gSeq (φ j) x‖ * ψ x ∂dV) atTop
        (𝓝 (∫ x, (Φ_Lp : N → ℝ) x * ψ x ∂dV)) := fun ψ hψ ↦ by
    let Λ : StrongDual ℝ (Lp ℝ pE dV) := Lp.toDual ℝ dV qE pE (hψ.toLp ψ)
    refine ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hf_weak Λ).congr
      fun j ↦ ?_).trans ?_
    · rw [show Λ (fSeq (φ₁ (ψ₁ (ψ₂ j)))) = ∫ x, (hψ.toLp ψ) x * (fSeq (φ j)) x ∂dV from
        Lp.toDual_apply (hψ.toLp ψ) (fSeq (φ j))]
      exact integral_congr_ae <| by
        filter_upwards [hψ.coeFn_toLp,
          (((hasWeakMGradientLp_iff ..).mp (hW (φ j))).2.1).coeFn_toLp] with x h1x h2x
        dsimp only [fSeq] at h2x ⊢; rw [h1x, h2x, mul_comm]
    · rw [show Λ Φ_Lp = ∫ x, (hψ.toLp ψ) x * (Φ_Lp : N → ℝ) x ∂dV from
        Lp.toDual_apply (hψ.toLp ψ) Φ_Lp,
        integral_congr_ae (hψ.coeFn_toLp.mono fun x hx ↦ by rw [hx, mul_comm])]
  have hdom : ∀ᵐ x ∂dV, ‖g x‖ ≤ (Φ_Lp : N → ℝ) x := by
    have hg_int : Integrable (fun x ↦ ‖g x‖) dV :=
      (((hasWeakMGradientLp_iff ..).mp hWlim).2.1).integrable h1lepE
    have hΦ_int : Integrable (Φ_Lp : N → ℝ) dV := (Lp.memLp Φ_Lp).integrable h1lepE
    refine (ae_nonpos_of_forall_setIntegral_nonpos (hg_int.sub hΦ_int) fun A hA ↦ ?_).mono
      fun _ hx ↦ sub_nonpos.mp hx
    let gl := w1pGradL (I := I') (M := N) w_lim
    let e_vec : N → E' := A.indicator fun x ↦ ‖gl x‖⁻¹ • gl x
    have he_norm : ∀ x, ‖e_vec x‖ ≤ 1 := fun x ↦ by
      dsimp only [e_vec]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        by_cases hz : ‖gl x‖ = 0 <;> simp [hz]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact zero_le_one
    have he_meas : AEStronglyMeasurable e_vec dV :=
      ((Lp.aestronglyMeasurable gl).norm.aemeasurable.inv.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable gl)).indicator hA
    have hint_inner : ∀ h : Lp E' pE dV, Integrable (fun x ↦ inner ℝ (h x) (e_vec x)) dV :=
      fun h ↦ (((Lp.memLp h).integrable h1lepE).norm).mono'
        (AEStronglyMeasurable.inner (Lp.aestronglyMeasurable h) he_meas) <|
        Eventually.of_forall fun x ↦ (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (he_norm x) (norm_nonneg _)).trans_eq (mul_one _))
    let L_lin : Lp E' pE dV →ₗ[ℝ] ℝ :=
      { toFun := fun h ↦ ∫ x, inner ℝ (h x) (e_vec x) ∂dV
        map_add' := fun h₁ h₂ ↦ by
          rw [← integral_add (hint_inner h₁) (hint_inner h₂)]
          exact integral_congr_ae ((Lp.coeFn_add h₁ h₂).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.add_apply, inner_add_left])
        map_smul' := fun c h ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          exact integral_congr_ae ((Lp.coeFn_smul c h).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left]) }
    let L_A : StrongDual ℝ (Lp E' pE dV) :=
      L_lin.mkContinuous ((dV.real Set.univ) ^ (1 - 1 / η)) fun h ↦ by
        have hbd := Lp.integral_norm_le_mul_norm h
        rw [ENNReal.toReal_ofReal hη0.le, ← ENNReal.toReal_rpow, ← measureReal_def] at hbd
        exact ((norm_integral_le_integral_norm _).trans <|
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((Lp.memLp h).integrable h1lepE).norm) (Eventually.of_forall fun x ↦
              (abs_real_inner_le_norm _ _).trans
                ((mul_le_mul_of_nonneg_left (he_norm x) (norm_nonneg _)).trans_eq
                  (mul_one _)))).trans hbd
    have hL_tend := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak'
      (L_A.comp (w1pGradL (I := I') (M := N) (p := η)))
    have hL_lim : L_A gl = ∫ x in A, ‖g x‖ ∂dV := by
      change ∫ x, inner ℝ (gl x) (e_vec x) ∂dV = ∫ x in A, ‖g x‖ ∂dV
      rw [← integral_indicator hA]
      refine integral_congr_ae (hgrad_ae.mono fun x hx ↦ ?_)
      have hgn : ‖gl x‖ = ‖g x‖ := by rw [show gl x = w1pFrame (I := I') (M := N) x (g x) from hx,
        LinearIsometryEquiv.norm_map]
      by_cases hmem : x ∈ A
      · rw [Set.indicator_of_mem hmem]
        dsimp only [e_vec]; rw [Set.indicator_of_mem hmem, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq]
        by_cases hz : ‖gl x‖ = 0
        · simp [hz, hgn.symm.trans hz]
        · rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul, hgn]
      · rw [Set.indicator_of_notMem hmem]; dsimp only [e_vec]
        rw [Set.indicator_of_notMem hmem, inner_zero_right]
    have hL_le_j : ∀ j, L_A (w1pGradL (I := I') (M := N) (wSeq (φ j)).val) ≤
        ∫ x, ‖gSeq (φ j) x‖ * A.indicator (fun _ ↦ (1 : ℝ)) x ∂dV := fun j ↦ by
      change ∫ x, inner ℝ (w1pGradL (I := I') (M := N) (wSeq (φ j)).val x) (e_vec x) ∂dV ≤ _
      have hint_rhs :
          Integrable (fun x ↦ ‖gSeq (φ j) x‖ * A.indicator (fun _ ↦ (1 : ℝ)) x) dV :=
        ((((hasWeakMGradientLp_iff ..).mp (hW (φ j))).2.1).integrable h1lepE).indicator hA |>.congr
          (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])
      refine integral_mono_ae (hint_inner _) hint_rhs ?_
      filter_upwards [hwg (φ j)] with x hx
      by_cases hmem : x ∈ A
      · rw [Set.indicator_of_mem hmem, mul_one]
        exact (real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left (he_norm x) (norm_nonneg _)).trans_eq <| by
            rw [mul_one, hx, LinearIsometryEquiv.norm_map]
      · dsimp only [e_vec]; rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem,
          inner_zero_right, mul_zero]
    have hR_tend := hweak_pair (A.indicator (fun _ : N ↦ (1 : ℝ)))
      ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet)
    rw [integral_mul_indicator_one _ hA] at hR_tend
    have hset := le_of_tendsto_of_tendsto (hL_lim ▸ hL_tend) hR_tend
      (Eventually.of_forall hL_le_j)
    have hsub_eq : ∫ x in A, ((fun x ↦ ‖g x‖) - (Φ_Lp : N → ℝ)) x ∂dV =
        ∫ x in A, ‖g x‖ ∂dV - ∫ x in A, (Φ_Lp : N → ℝ) x ∂dV :=
      integral_sub hg_int.integrableOn hΦ_int.integrableOn
    linarith
  exact ⟨φ, u, g, (Φ_Lp : N → ℝ), hφ, hWlim, hconv, Lp.memLp Φ_Lp,
    hdom.mono fun x hx ↦ (norm_nonneg (g x)).trans hx, hweak_pair, hdom⟩

/-- **Weak compactness of scalar gradient norms with pointwise domination (`1 < η`)**: given a
sequence `(uSeq k, gSeq k)` bounded in `W^{1,η}(M)`, there exist a strictly increasing `φ`, a
limit `(u, g)` in `W^{1,η}(M)` with `∫ |uSeq (φ j) - u|^η dV → 0`, and a nonnegative
`Φ ∈ L^η(M)` such that `‖gSeq (φ j)‖ ⇀ Φ` weakly in `L^η(M)` and `‖g x‖ ≤ Φ x` almost
everywhere. -/
theorem exists_subseq_weak_gradNorm_of_hasWeakMGradientLp
    {η : ℝ} (hη : 1 < η)
    {uSeq : ℕ → M → ℝ} {gSeq : ℕ → (x : M) → TangentSpace I x}
    (hW : ∀ k, HasWeakMGradientLp I η (uSeq k) (gSeq k)) {C : ℝ}
    (hC_u : ∀ k, ∫ x, |uSeq k x| ^ η ∂(TauCeti.riemannianVolume I M) ≤ C)
    (hC_g : ∀ k, ∫ x, ‖gSeq k x‖ ^ η ∂(TauCeti.riemannianVolume I M) ≤ C) :
    ∃ (φ : ℕ → ℕ) (u : M → ℝ) (g : (x : M) → TangentSpace I x) (Φ : M → ℝ),
      StrictMono φ ∧ HasWeakMGradientLp I η u g ∧
      Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ η ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 0) ∧
      MemLp Φ (ENNReal.ofReal η) (TauCeti.riemannianVolume I M) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume I M), 0 ≤ Φ x) ∧
      (∀ ψ : M → ℝ, MemLp ψ (ENNReal.ofReal (η / (η - 1))) (TauCeti.riemannianVolume I M) →
        Tendsto (fun j ↦ ∫ x, ‖gSeq (φ j) x‖ * ψ x ∂(TauCeti.riemannianVolume I M))
          atTop (𝓝 (∫ x, Φ x * ψ x ∂(TauCeti.riemannianVolume I M)))) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖g x‖ ≤ Φ x) := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Ψ, hΨ_c1, hΨs_c1,
      hΨ_inner, hΨs_inner, hmp, hmps, -, -, -⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have hemb_s := Ψ.symm.measurableEmbedding
  obtain ⟨φ, u', g', Φ', hφ, hWlim', hconv', hΦ'_lp, hΦ'_nn, hweak', hdom'⟩ :=
    exists_subseq_weak_gradNorm_inner (I' := 𝓘(ℝ, F)) (N := N) hη
      (fun k ↦ hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Ψ hΨ_c1 hΨs_c1
        hΨs_inner hmps (hW k))
      (fun k ↦ (hmps.integral_comp hemb_s (fun x ↦ |uSeq k x| ^ η)).trans_le (hC_u k))
      (fun k ↦ by
        rw [integral_norm_pushTangent_rpow Ψ hΨ_c1 hΨs_c1 hΨs_inner hmps]; exact hC_g k)
  let u : M → ℝ := u' ∘ Ψ
  let g : (x : M) → TangentSpace I x := pushTangent (I₁ := 𝓘(ℝ, F)) (I₂ := I) Ψ.symm g'
  let Φ : M → ℝ := Φ' ∘ Ψ
  have hconv : Tendsto (fun j ↦ ∫ x, |uSeq (φ j) x - u x| ^ η
      ∂(TauCeti.riemannianVolume I M)) atTop (𝓝 0) :=
    hconv'.congr fun j ↦ by
      have heq : (fun y ↦ |(uSeq (φ j) ∘ Ψ.symm) y - u' y| ^ η) =
          (fun x ↦ |uSeq (φ j) x - u x| ^ η) ∘ Ψ.symm := funext fun y ↦ by
        dsimp only [u, Function.comp_apply]; rw [Ψ.apply_symm_apply]
      rw [heq]; exact hmps.integral_comp hemb_s (fun x ↦ |uSeq (φ j) x - u x| ^ η)
  have hweak : ∀ ψ : M → ℝ,
      MemLp ψ (ENNReal.ofReal (η / (η - 1))) (TauCeti.riemannianVolume I M) →
      Tendsto (fun j ↦ ∫ x, ‖gSeq (φ j) x‖ * ψ x ∂(TauCeti.riemannianVolume I M))
        atTop (𝓝 (∫ x, Φ x * ψ x ∂(TauCeti.riemannianVolume I M))) := fun ψ hψ ↦ by
    have hlim_eq : ∫ y, Φ' y * (ψ ∘ Ψ.symm) y ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N) =
        ∫ x, Φ x * ψ x ∂(TauCeti.riemannianVolume I M) := by
      have h1 : (fun y ↦ Φ' y * (ψ ∘ Ψ.symm) y) = (fun x ↦ Φ x * ψ x) ∘ Ψ.symm :=
        funext fun y ↦ by dsimp only [Φ, Function.comp_apply]; rw [Ψ.apply_symm_apply]
      rw [h1]; exact hmps.integral_comp hemb_s (fun x ↦ Φ x * ψ x)
    rw [← hlim_eq]
    exact (hweak' (ψ ∘ Ψ.symm) (hψ.comp_measurePreserving hmps)).congr fun j ↦ by
      have heq : (fun y ↦ ‖pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Ψ (gSeq (φ j)) y‖ *
            (ψ ∘ Ψ.symm) y) = (fun x ↦ ‖gSeq (φ j) x‖ * ψ x) ∘ Ψ.symm := funext fun y ↦ by
        simp only [Function.comp_apply, norm_pushTangent Ψ hΨ_c1 hΨs_c1 hΨs_inner]
      rw [heq]; exact hmps.integral_comp hemb_s (fun x ↦ ‖gSeq (φ j) x‖ * ψ x)
  have hdom : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖g x‖ ≤ Φ x := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hdom'] with x hx
    change ‖g' (Ψ x)‖ ≤ Φ' (Ψ x) at hx
    rwa [norm_pushTangent (I₁ := 𝓘(ℝ, F)) (I₂ := I) Ψ.symm hΨs_c1 hΨ_c1 hΨ_inner g' x]
  exact ⟨φ, u, g, Φ, hφ, hasWeakMGradientLp_pullTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Ψ hΨ_c1 hΨs_c1
    hΨ_inner hmp hWlim', hconv, hΦ'_lp.comp_measurePreserving hmp,
    hmp.quasiMeasurePreserving.ae hΦ'_nn, hweak, hdom⟩

/-! ### 4. Lipschitz characterization of `W^{1,p}` functions -/

private lemma lipschitz_of_hasWeakMGradientLp_bound_inner
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N] [T2Space N]
    [ChartedSpace H' N] [IsManifold I' 1 N] [MeasurableSpace N] [BorelSpace N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace I' x)]
    {p : ℝ} (hp : 1 < p) {u : N → ℝ} (hu : Continuous u)
    {g : (x : N) → TangentSpace I' x} (hW : HasWeakMGradientLp I' p u g)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume I' N), ‖g x‖ ≤ L) :
    ∀ x y : N, |u x - u y| ≤ L * (riemannianEDist I' x y).toReal := by
  classical
  let _ : MetricSpace N := TauCeti.MetricSpace.ofRiemannianMetric I' N
  let _ : MeasurableSpace E' := TauCeti.extChartAtMeasurableSpaceE
  have _ : BorelSpace E' := TauCeti.extChartAtBorelSpaceE
  let μ := (Module.finBasis ℝ E').addHaar
  let _ := fact_one_le_ofReal hp
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  obtain ⟨w, hwv, hwg⟩ := exists_mem_w1pSub_of_hasWeakMGradientLp hp hW
  have hfor_r : ∀ r : ℝ, 1 < r →
      ∀ x y : N, |u x - u y| ≤ (L * r ^ 2) * (riemannianEDist I' x y).toReal := fun r hr ↦ by
    refine lipschitz_of_local_riemannianEDist_bound (by positivity) fun c ↦ ?_
    let φ := extChartAt I' c
    let e := trivializationAt E' (fun x : N ↦ TangentSpace I' x) c
    have hc_base : c ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' c
    obtain ⟨_, _, r_vol, hr_vol, hrt_vol, hball_vol⟩ :=
      exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I') (M := N) c
    have hsymm_tend : Tendsto φ.symm (𝓝 (φ c)) (𝓝 c) := by
      have h := continuousAt_extChartAt_symm (I := I') c; rwa [ContinuousAt, extChartAt_to_inv] at h
    have hall : ∀ᶠ y in 𝓝 (φ c),
        y ∈ ball (φ c) r_vol ∧ φ.symm y ∈ (chartAt H' c).source ∧
        ‖e.symmL ℝ c ∘L e.continuousLinearMapAt ℝ (φ.symm y)‖ < r ∧
        ‖e.symmL ℝ (φ.symm y) ∘L e.continuousLinearMapAt ℝ c‖ < r := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_vol),
        hsymm_tend.eventually (chart_source_mem_nhds H' c),
        hsymm_tend.eventually (eventually_norm_symmL_trivializationAt_self_comp_lt E'
          (fun x : N ↦ TangentSpace I' x) c hr),
        hsymm_tend.eventually (eventually_norm_symmL_trivializationAt_comp_self_lt E'
          (fun x : N ↦ TangentSpace I' x) c hr)] with y h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.mp hall
    let ρ : ℝ := ρ₀ / 2
    have hρ : 0 < ρ := half_pos hρ₀
    let Ω : Opens E' := ⟨ball (φ c) ρ, isOpen_ball⟩
    have hΩ_sub : closure (Ω : Set E') ⊆ φ.target := fun y hy ↦
      hrt_vol (hball₀ y (closedBall_subset_ball (half_lt_self hρ₀)
        (closure_minimal ball_subset_closedBall isClosed_closedBall hy))).1
    have hΩ_cpt : IsCompact (closure (Ω : Set E')) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have hΩ_t : (Ω : Set E') ⊆ φ.target := subset_closure.trans hΩ_sub
    obtain ⟨T, _, hTw⟩ := exists_chartPullback_clm (I := I') (M := N) (μ := μ) hp c Ω hΩ_cpt hΩ_sub
    obtain ⟨hUv, hUg⟩ := hTw u g w hwv hwg
    obtain ⟨fInv, hfInv_eq, hfInv_meas, hmap_le⟩ := exists_map_restrict_chartInv_le (I := I') c Ω
      hΩ_t (half_pos (TauCeti.chartVolumeDensity_pos c hc_base)) fun y hy ↦
        (hball_vol y (hball₀ y (ball_subset_ball (by dsimp only [ρ]; linarith) hy)).1).2.1.le
    have hg_Ω : ∀ᵐ y ∂μ.restrict (Ω : Set E'), ‖g (φ.symm y)‖ ≤ L := by
      filter_upwards [(QuasiMeasurePreserving.of_map_le_smul hfInv_meas.aemeasurable hmap_le).ae hg,
        ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
      change ‖g (fInv y)‖ ≤ L at hy; rwa [hfInv_eq y hyΩ] at hy
    have hchart_lip : ∀ y₁ ∈ ball (φ c) (ρ / 2), ∀ y₂ ∈ ball (φ c) (ρ / 2),
        |u (φ.symm y₂) - u (φ.symm y₁)| ≤ L * r * ‖e.symmL ℝ c (y₂ - y₁)‖ := fun y₁ hy₁ y₂ hy₂ ↦ by
      let h : E' := y₂ - y₁
      let v : E' → ℝ := TauCeti.W1p.value (T w)
      let G : E' → E' := TauCeti.W1p.gradient (T w)
      have hv_lp : MemLp v pE (μ.restrict (Ω : Set E')) := Lp.memLp _
      have hG_lp : MemLp (fun y ↦ innerSL ℝ (G y)) pE (μ.restrict (Ω : Set E')) :=
        (InnerProductSpace.toDual ℝ E').toContinuousLinearMap.comp_memLp
          (TauCeti.W1p.gradient (T w))
      have hp1_le : (1 : ℝ≥0∞) ≤ pE := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
      have hinner_bd : ∀ᵐ y ∂μ.restrict (Ω : Set E'),
          |inner ℝ (G y) h| ≤ L * r * ‖e.symmL ℝ c h‖ := by
        filter_upwards [hUg, hg_Ω, ae_restrict_mem Ω.isOpen.measurableSet] with y hyG hyg hyΩ
        have hy0 : y ∈ ball (φ c) ρ₀ := ball_subset_ball (by dsimp only [ρ]; linarith) hyΩ
        dsimp only [G]; rw [hyG, inner_chartGradientRep]
        have hmf : mfderiv 𝓘(ℝ, E') I' φ.symm y h =
            (e.symmL ℝ (φ.symm y) ∘L e.continuousLinearMapAt ℝ c) (e.symmL ℝ c h) := by
          have h1 : mfderiv 𝓘(ℝ, E') I' φ.symm y = e.symmL ℝ (φ.symm y) := by
            rw [TangentBundle.symmL_trivializationAt (hball₀ y hy0).2.1, I'.range_eq_univ,
              mfderivWithin_univ, φ.right_inv (hΩ_t hyΩ)]
          rw [h1, ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hc_base]; rfl
        calc |inner ℝ (g (φ.symm y)) (mfderiv 𝓘(ℝ, E') I' φ.symm y h)|
            ≤ L * (r * ‖e.symmL ℝ c h‖) := (abs_real_inner_le_norm _ _).trans <|
              mul_le_mul hyg (hmf ▸ (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hball₀ y hy0).2.2.2.le (norm_nonneg _)))
                (norm_nonneg _) hL
          _ = L * r * ‖e.symmL ℝ c h‖ := by ring
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hcont_at : ∀ y ∈ ball (φ c) (ρ / 2), ContinuousAt (fun z ↦ u (φ.symm z)) y := fun y hy ↦
        hu.continuousAt.comp (((continuousOn_extChartAt_symm c).mono hΩ_t).continuousAt
          (Ω.isOpen.mem_nhds (ball_subset_ball (by linarith) hy)))
      obtain ⟨δ₁, hδ₁, hε₁⟩ := Metric.continuousAt_iff.mp (hcont_at y₁ hy₁) (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hε₂⟩ := Metric.continuousAt_iff.mp (hcont_at y₂ hy₂) (ε / 2) (half_pos hε)
      let δ : ℝ := min (ρ / 4) (min δ₁ δ₂)
      have hδ : 0 < δ := by positivity
      have hδ_lt : δ < ρ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      let b : ContDiffBump (0 : E') := ⟨δ / 2, δ, half_pos hδ, by linarith⟩
      let vδ : E' → ℝ := ((Ω : Set E').indicator v) ⋆[
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip, μ] (b.normed μ)
      let Lflip := (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] (E' →L[ℝ] ℝ) →L[ℝ] E' →L[ℝ] ℝ).flip
      have hmol_bd : |vδ y₂ - vδ y₁| ≤ L * r * ‖e.symmL ℝ c h‖ := by
        let f : ℝ → ℝ := fun t ↦ vδ (y₁ + t • h)
        have hloc_G : LocallyIntegrable ((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y))) μ :=
          ((memLp_indicator_iff_restrict (f := fun y ↦ innerSL ℝ (G y))
            Ω.isOpen.measurableSet.nullMeasurableSet).mpr hG_lp).locallyIntegrable hp1_le
        have hae_ind : ∀ᵐ w ∂μ,
            |(Ω : Set E').indicator (fun y ↦ inner ℝ (G y) h) w| ≤ L * r * ‖e.symmL ℝ c h‖ := by
          filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hinner_bd] with w hw
          by_cases hwΩ : w ∈ (Ω : Set E')
          · rw [Set.indicator_of_mem hwΩ]; exact hw hwΩ
          · rw [Set.indicator_of_notMem hwΩ, abs_zero]; positivity
        have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
            ∃ f' : ℝ, HasDerivAt f f' t ∧ |f'| ≤ L * r * ‖e.symmL ℝ c h‖ := fun t ht ↦ by
          let yt : E' := y₁ + t • h
          have hyt_ball : yt ∈ ball (φ c) (ρ / 2) :=
            (convex_ball (φ c) (ρ / 2)).segment_subset hy₁ hy₂
              (segment_eq_image' ℝ y₁ y₂ ▸ ⟨t, ht, rfl⟩)
          have hcb : closedBall yt b.rOut ⊆ (Ω : Set E') := fun z hz ↦ by
            change dist z (φ c) < ρ
            linarith [dist_triangle z yt (φ c), (mem_closedBall.mp hz).trans_lt hδ_lt,
              mem_ball.mp hyt_ball]
          have hfd : HasFDerivAt vδ
              ((((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y))) ⋆[Lflip, μ] b.normed μ) yt) yt :=
            (TauCeti.W1p.hasWeakFDerivOn (T w)).hasFDerivAt_indicator_convolution_normed
              hv_lp hG_lp hp1_le hp1_le b yt hcb
          have hcomp : HasDerivAt f
              (((((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y))) ⋆[Lflip, μ] b.normed μ) yt) h)
              t := by
            change HasDerivAt (vδ ∘ fun s : ℝ ↦ y₁ + s • h) _ t
            exact hfd.comp_hasDerivAt t
              ((((hasDerivAt_id' t).smul_const h).const_add y₁).congr_deriv (one_smul ℝ h))
          refine ⟨_, hcomp, ?_⟩
          have hG_ext_int : Integrable (fun z ↦ (b.normed μ z) •
              ((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y)) (yt - z))) μ := by
            simpa only [Lflip, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]
              using (b.hasCompactSupport_normed.convolutionExists_right (L := Lflip) hloc_G
                b.continuous_normed yt).integrable_swap
          have happ : ((((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y))) ⋆[Lflip, μ]
                b.normed μ) yt) h =
              ∫ z, (b.normed μ z) * ((Ω : Set E').indicator (fun y ↦ inner ℝ (G y) h) (yt - z))
                ∂μ := by
            rw [MeasureTheory.convolution_eq_swap]
            change (∫ z, (b.normed μ z) • ((Ω : Set E').indicator (fun y ↦ innerSL ℝ (G y))
              (yt - z)) ∂μ) h = _
            rw [ContinuousLinearMap.integral_apply hG_ext_int h]
            exact integral_congr_ae (Eventually.of_forall fun z ↦ by
              by_cases hz : yt - z ∈ (Ω : Set E') <;> simp [hz, smul_eq_mul])
          rw [happ]
          calc |∫ z, (b.normed μ z) *
                  ((Ω : Set E').indicator (fun y ↦ inner ℝ (G y) h) (yt - z)) ∂μ|
              ≤ ∫ z, (b.normed μ z) * (L * r * ‖e.symmL ℝ c h‖) ∂μ :=
                ((norm_integral_le_integral_norm _).trans_eq
                  (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))).trans <|
                  integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                    (b.integrable_normed.mul_const _)
                    (((Measure.measurePreserving_sub_left μ yt).quasiMeasurePreserving.ae
                      hae_ind).mono fun z hz ↦ by
                        dsimp only; rw [abs_mul, abs_of_nonneg (b.nonneg_normed z)]
                        exact mul_le_mul_of_nonneg_left hz (b.nonneg_normed z))
            _ = L * r * ‖e.symmL ℝ c h‖ := by rw [integral_mul_const, b.integral_normed, one_mul]
        choose f' hf' hbd' using hf_deriv
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1)
          (f := f) (f' := fun t ↦ if ht : t ∈ Icc (0 : ℝ) 1 then f' t ht else 0)
          (C := L * r * ‖e.symmL ℝ c h‖)
          (fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact (hf' t ht).hasDerivWithinAt)
          (fun t ht ↦ by simp only [ht, ↓reduceDIte, Real.norm_eq_abs]; exact hbd' t ht)
          (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        simpa only [f, one_smul, zero_smul, add_zero, h, add_sub_cancel, Real.norm_eq_abs,
          sub_zero, abs_one, mul_one] using hmv
      have hae_v : (Ω : Set E').indicator v =ᵐ[μ] (Ω : Set E').indicator (fun z ↦ u (φ.symm z)) :=
        ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hUv).mono fun w hw ↦ by
          by_cases hwΩ : w ∈ (Ω : Set E')
          · simp only [Set.indicator_of_mem hwΩ]; exact hw hwΩ
          · simp only [Set.indicator_of_notMem hwΩ]
      have hmeas_ind : Measurable ((Ω : Set E').indicator (fun w ↦ u (φ.symm w))) := by
        have hpw : (Ω : Set E').indicator (fun w ↦ u (φ.symm w)) =
            (Ω : Set E').piecewise (fun w ↦ u (φ.symm w)) (fun _ ↦ 0) := by
          ext w; by_cases hw : w ∈ (Ω : Set E') <;> simp [hw]
        rw [hpw]
        exact ContinuousOn.measurable_piecewise
          (hu.continuousOn.comp ((continuousOn_extChartAt_symm c).mono hΩ_t) (mapsTo_univ _ _))
          continuousOn_const Ω.isOpen.measurableSet
      have happrox : ∀ y ∈ ball (φ c) (ρ / 2),
          (∀ w, dist w y < δ → |u (φ.symm w) - u (φ.symm y)| < ε / 2) →
          |vδ y - u (φ.symm y)| ≤ ε / 2 := fun y hy hclose ↦ by
        have hsupp_in : ∀ z ∈ Function.support (b.normed μ),
            dist (y - z) y < δ ∧ y - z ∈ (Ω : Set E') := fun z hz ↦ by
          have hyz : dist (y - z) y < δ := by
            rw [b.support_normed_eq, mem_ball_zero_iff] at hz; simpa [dist_eq_norm] using hz
          refine ⟨hyz, ?_⟩; change dist (y - z) (φ c) < ρ
          linarith [dist_triangle (y - z) y (φ c), hyz.trans hδ_lt, mem_ball.mp hy]
        have hint1 : Integrable (fun z ↦ (b.normed μ z) *
            ((Ω : Set E').indicator (fun w ↦ u (φ.symm w)) (y - z))) μ := by
          refine (b.integrable_normed.mul_const (|u (φ.symm y)| + ε / 2)).mono'
            (b.continuous_normed.aestronglyMeasurable.mul
              (hmeas_ind.aestronglyMeasurable.comp_measurePreserving
                (Measure.measurePreserving_sub_left μ y))) (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ Function.support (b.normed μ)
          · obtain ⟨hyz_d, hyz_Ω⟩ := hsupp_in z hz
            rw [Set.indicator_of_mem hyz_Ω, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (b.nonneg_normed z)]
            exact mul_le_mul_of_nonneg_left
              (by linarith [abs_sub_abs_le_abs_sub (u (φ.symm (y - z))) (u (φ.symm y)),
                hclose _ hyz_d]) (b.nonneg_normed z)
          · rw [Function.notMem_support.mp hz, zero_mul, norm_zero, zero_mul]
        have hdiff_eq : vδ y - u (φ.symm y) =
            ∫ z, (b.normed μ z) * (((Ω : Set E').indicator (fun w ↦ u (φ.symm w)) (y - z)) -
              u (φ.symm y)) ∂μ := by
          have h1 : vδ y = ∫ z, (b.normed μ z) *
              ((Ω : Set E').indicator (fun w ↦ u (φ.symm w)) (y - z)) ∂μ := by
            simp only [vδ, MeasureTheory.convolution_eq_swap,
              ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            exact integral_congr_ae
              (((Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae hae_v).mono
                fun z hz ↦ by dsimp only; rw [hz])
          have h2 : u (φ.symm y) = ∫ z, (b.normed μ z) * u (φ.symm y) ∂μ := by
            rw [integral_mul_const, b.integral_normed, one_mul]
          rw [h1]; nth_rw 1 [h2]
          rw [← integral_sub hint1 (b.integrable_normed.mul_const _)]
          exact integral_congr_ae (Eventually.of_forall fun z ↦ (mul_sub ..).symm)
        rw [hdiff_eq]
        calc |∫ z, (b.normed μ z) * (((Ω : Set E').indicator (fun w ↦ u (φ.symm w)) (y - z)) -
                u (φ.symm y)) ∂μ|
            ≤ ∫ z, (b.normed μ z) * (ε / 2) ∂μ :=
              ((norm_integral_le_integral_norm _).trans_eq
                (integral_congr_ae (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _))).trans <|
                integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
                  (b.integrable_normed.mul_const _) (Eventually.of_forall fun z ↦ by
                    dsimp only
                    by_cases hz : z ∈ Function.support (b.normed μ)
                    · obtain ⟨hyz_d, hyz_Ω⟩ := hsupp_in z hz
                      rw [Set.indicator_of_mem hyz_Ω, abs_mul, abs_of_nonneg (b.nonneg_normed z)]
                      exact mul_le_mul_of_nonneg_left (hclose _ hyz_d).le (b.nonneg_normed z)
                    · rw [Function.notMem_support.mp hz, zero_mul, abs_zero, zero_mul])
          _ = ε / 2 := by rw [integral_mul_const, b.integral_normed, one_mul]
      have ha1 := happrox y₁ hy₁ fun w hw ↦ by
        simpa only [Real.dist_eq] using
          hε₁ (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have ha2 := happrox y₂ hy₂ fun w hw ↦ by
        simpa only [Real.dist_eq] using
          hε₂ (hw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      have htri1 := abs_sub_le (u (φ.symm y₂)) (vδ y₂) (u (φ.symm y₁))
      have htri2 := abs_sub_le (vδ y₂) (vδ y₁) (u (φ.symm y₁))
      rw [abs_sub_comm (u (φ.symm y₂)) (vδ y₂)] at htri1; linarith
    have hmem : φ.source ∩ φ ⁻¹' ball (φ c) (ρ / 2) ∈ 𝓝 c :=
      (isOpen_extChartAt_preimage' c isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source c, mem_ball_self (half_pos hρ)⟩
    obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp hmem
    have hstep2 := norm_clm_extChartAt_sub_le (I := I') c (e.symmL ℝ c) (K := r) (ρ := ρ₁)
      (by linarith)
      (fun z hz ↦ (hball₁ z (mem_ball.mpr <| by
        rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I'])).1)
      fun z hz ↦ by
        have hz_in := hball₁ z (mem_ball.mpr <| by
          rwa [TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I'])
        rw [(TangentBundle.continuousLinearMapAt_trivializationAt
          ((extChartAt_source I' c) ▸ hz_in.1)).symm]
        have h3 := (hball₀ (φ z) (ball_subset_ball (by dsimp only [ρ]; linarith) hz_in.2)).2.2.1
        rw [φ.left_inv hz_in.1] at h3; exact h3.le
    refine ⟨ball c (ρ₁ / 3), isOpen_ball, mem_ball_self (by positivity), fun a ha b hb ↦ ?_⟩
    rw [abs_sub_comm]
    have ha_in := hball₁ a (ball_subset_ball (by linarith) ha)
    have hb_in := hball₁ b (ball_subset_ball (by linarith) hb)
    have h1 := hchart_lip (φ a) ha_in.2 (φ b) hb_in.2
    rw [φ.left_inv ha_in.1, φ.left_inv hb_in.1] at h1
    have h2 := hstep2 a b
      ((TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I' a c).symm ▸ mem_ball.mp ha)
      ((TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I' b c).symm ▸ mem_ball.mp hb)
    calc |u b - u a| ≤ L * r * ‖e.symmL ℝ c (φ b - φ a)‖ := h1
      _ ≤ L * r * (r * (riemannianEDist I' a b).toReal) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L * r ^ 2 * (riemannianEDist I' a b).toReal := by ring
  intro x y; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let d : ℝ := (riemannianEDist I' x y).toReal
  have hLd_nn : 0 ≤ L * d := mul_nonneg hL ENNReal.toReal_nonneg
  let t : ℝ := min 1 (ε / (3 * (L * d + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have h1 : |u x - u y| ≤ L * (1 + t) ^ 2 * d := hfor_r (1 + t) (by linarith) x y
  have hr2 : (1 + t) ^ 2 ≤ 1 + 3 * t := by nlinarith [min_le_left 1 (ε / (3 * (L * d + 1)))]
  have h3t : 3 * (L * d + 1) * t ≤ ε := by
    have h := min_le_right 1 (ε / (3 * (L * d + 1)))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  change |u x - u y| ≤ L * d + ε; nlinarith

/-- **Lipschitz continuity from a uniform weak-gradient bound (`1 < p`)**: if `u` is continuous,
`HasWeakMGradientLp I p u g`, and `‖g x‖ ≤ L` almost everywhere (`0 ≤ L`), then `u` is
`L`-Lipschitz with respect to `riemannianEDist I`. -/
theorem lipschitz_of_hasWeakMGradientLp_bound [T2Space M]
    {p : ℝ} (hp : 1 < p) {u : M → ℝ} (hu : Continuous u)
    {g : (x : M) → TangentSpace I x} (hW : HasWeakMGradientLp I p u g)
    {L : ℝ} (hL : 0 ≤ L) (hg : ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖g x‖ ≤ L) :
    ∀ x y : M, |u x - u y| ≤ L * (riemannianEDist I x y).toReal := by
  let F := EuclideanSpace ℝ (Fin (finrank ℝ E))
  obtain ⟨N, _, _, _, _, _, _, _, _, _, Φ, hΦ_c1, hΦs_c1, _, hΦs_inner, _, hmps, hedist, -, hT2⟩ :=
    exists_euclideanModel_isometry (I := I) (M := M)
  have _ : T2Space N := hT2 inferInstance
  have hW' := hasWeakMGradientLp_pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ hΦ_c1 hΦs_c1 hΦs_inner
    hmps hW
  have hg' : ∀ᵐ y ∂(TauCeti.riemannianVolume 𝓘(ℝ, F) N),
      ‖pushTangent (I₁ := I) (I₂ := 𝓘(ℝ, F)) Φ g y‖ ≤ L :=
    (hmps.quasiMeasurePreserving.ae hg).mono fun y hy ↦ by
      rwa [norm_pushTangent Φ hΦ_c1 hΦs_c1 hΦs_inner]
  intro x y
  have h1 := lipschitz_of_hasWeakMGradientLp_bound_inner hp (hu.comp Φ.symm.continuous) hW' hL hg'
    (Φ x) (Φ y)
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h1
  rwa [hedist x y] at h1
end MainTheorems
section SmoothLipschitz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
/-- **Rademacher-type Sobolev membership for Lipschitz functions on smooth compact connected
boundaryless Riemannian manifolds (`1 < p`)**: every `L`-Lipschitz function for `riemannianEDist`
belongs to `W^{1,p}(M)` with a weak gradient `g` satisfying `‖g x‖ ≤ L` almost everywhere. -/
theorem hasWeakMGradientLp_of_lipschitz [T2Space M]
    {p : ℝ} (hp : 1 < p) {u : M → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ x y : M, |u x - u y| ≤ L * (riemannianEDist I x y).toReal) :
    ∃ g : (x : M) → TangentSpace I x,
      HasWeakMGradientLp I p u g ∧
      ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖g x‖ ≤ L := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hu_lip : LipschitzWith ⟨L, hL⟩ u := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
    exact hu x y
  have hex_seq : ∀ k : ℕ, ∃ v : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, |v x - u x| < 1 / ((k : ℝ) + 1)) ∧
      (∀ x : M, ‖mgradient I v x‖ ≤ L + 1 / ((k : ℝ) + 1)) := fun k ↦ by
    obtain ⟨v, hv_u, hv_d⟩ := exists_contMDiff_approx_of_lipschitzWith (I := I) hu_lip
      (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨v, hv_u, fun x ↦ (norm_mfderiv_eq_norm_mgradient (I := I) v x) ▸ hv_d x⟩
  choose vSeq hv_u hv_g using hex_seq
  have hW_seq : ∀ k, HasWeakMGradientLp I p (vSeq k) (mgradient I (vSeq k)) := fun k ↦
    hasWeakMGradientLp_of_contMDiff hp0 ((vSeq k).contMDiff.of_le (by simp))
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ.image hu_lip.continuous.abs).bddAbove
  let C : ℝ := max ((max M₀ 0 + 1) ^ p * dV.real Set.univ) ((L + 1) ^ p * dV.real Set.univ)
  have hC_u : ∀ k, ∫ x, |vSeq k x| ^ p ∂dV ≤ C := fun k ↦
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      (integrable_const ((max M₀ 0 + 1) ^ p)) (Eventually.of_forall fun x ↦ by
        have h1 : |u x| ≤ max M₀ 0 := (hM₀ ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)
        have h2 : |vSeq k x - u x| ≤ 1 :=
          (hv_u k x).le.trans (div_le_one_of_le₀ (by linarith) (by positivity))
        exact Real.rpow_le_rpow (abs_nonneg _)
          (by linarith [abs_sub_abs_le_abs_sub (vSeq k x) (u x)]) hp0.le)).trans
      (by rw [integral_const, smul_eq_mul, mul_comm]; exact le_max_left _ _)
  have hC_g : ∀ k, ∫ x, ‖mgradient I (vSeq k) x‖ ^ p ∂dV ≤ C := fun k ↦
    (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (integrable_const ((L + 1) ^ p)) (Eventually.of_forall fun x ↦ by
        have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        exact Real.rpow_le_rpow (norm_nonneg _) ((hv_g k x).trans (by linarith)) hp0.le)).trans
      (by rw [integral_const, smul_eq_mul, mul_comm]; exact le_max_right _ _)
  obtain ⟨φ, u_lim, g, Φ, hφ, hWlim, hconv_u, hΦ_lp, _, hweak_Φ, hdom⟩ :=
    exists_subseq_weak_gradNorm_of_hasWeakMGradientLp hp hW_seq hC_u hC_g
  have hu_ae : u_lim =ᵐ[dV] u := by
    obtain ⟨ψ, hψ, hae⟩ := exists_subseq_tendsto_ae_zero_of_tendsto_integral
      (fun j x ↦ Real.rpow_nonneg (abs_nonneg (vSeq (φ j) x - u_lim x)) p)
      (fun j ↦ by
        have hmem : MemLp (fun x ↦ vSeq (φ j) x - u_lim x) (ENNReal.ofReal p) dV :=
          (((hasWeakMGradientLp_iff ..).mp (hW_seq (φ j))).1).sub
            (((hasWeakMGradientLp_iff ..).mp hWlim).1)
        simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
          hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top)
      hconv_u
    filter_upwards [hae] with x hx
    exact tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_zero_of_rpow_tendsto_zero hp0 (fun _ ↦ norm_nonneg _) (by simpa [Real.norm_eq_abs]))
      (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ by rw [Real.norm_eq_abs]; exact (hv_u (φ (ψ j)) x).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop))
  have hΦ_le : ∀ᵐ x ∂dV, Φ x ≤ L := by
    have hΦ_int : Integrable Φ dV :=
      hΦ_lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp.le)
    refine (ae_nonpos_of_forall_setIntegral_nonpos (hΦ_int.sub (integrable_const L)) fun A hA ↦
      ?_).mono fun _ hx ↦ sub_nonpos.mp hx
    have hweakA := hweak_Φ (A.indicator (fun _ : M ↦ (1 : ℝ)))
      ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet)
    rw [integral_mul_indicator_one _ hA] at hweakA
    have hle_j : ∀ j, ∫ x, ‖mgradient I (vSeq (φ j)) x‖ *
        A.indicator (fun _ ↦ (1 : ℝ)) x ∂dV ≤ (L + 1 / ((φ j : ℝ) + 1)) * dV.real A := fun j ↦ by
      rw [integral_mul_indicator_one _ hA]
      exact (setIntegral_mono_on (((continuous_norm_mgradient ((vSeq (φ j)).contMDiff.of_le
        (by simp))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn)
        (integrableOn_const (measure_ne_top dV _)) hA (fun x _ ↦ hv_g (φ j) x)).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, mul_comm])
    have ht_rhs : Tendsto (fun j ↦ (L + 1 / ((φ j : ℝ) + 1)) * dV.real A)
        atTop (𝓝 (L * dV.real A)) := by
      simpa only [Function.comp_apply, add_zero] using ((tendsto_const_nhds (x := L)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)).mul_const (dV.real A)
    have hint_ΦA := le_of_tendsto_of_tendsto hweakA ht_rhs (Eventually.of_forall hle_j)
    have hsub_eq : ∫ x in A, (Φ x - L) ∂dV = ∫ x in A, Φ x ∂dV - ∫ _x in A, L ∂dV :=
      integral_sub hΦ_int.integrableOn (integrableOn_const (measure_ne_top dV _))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hsub_eq
    change ∫ x in A, (Φ x - L) ∂dV ≤ 0; linarith
  exact ⟨g, hasWeakMGradientLp_congr_ae_general hp hWlim hu_ae EventuallyEq.rfl,
    (hdom.and hΦ_le).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩
end SmoothLipschitz
/-! ### 5. Concrete non-degenerate witness on the flat `3`-torus -/
section FlatTorusWitness
open scoped FlatTorus
/-- **Non-degenerate witness on the flat `3`-torus `UnitAddTorus (Fin 3)`**: exhibits a smooth
nonconstant function `u` satisfying the global `W^{1,4}` Morrey–Hölder bound (`p = 4 > 3`) and
the sharp Riemannian Lipschitz bound from `lipschitz_of_hasWeakMGradientLp_bound`. -/
theorem exists_flatTorusThree_morreyCompactness_witness :
    let I₃ := ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)
    let dV₃ := TauCeti.riemannianVolume I₃ (UnitAddTorus (Fin 3))
    ∃ (C : ℝ) (u : UnitAddTorus (Fin 3) → ℝ),
      0 < C ∧ ContMDiff I₃ 𝓘(ℝ) ∞ u ∧ (∃ x y : UnitAddTorus (Fin 3), u x ≠ u y) ∧
      HasWeakMGradientLp I₃ 4 u (mgradient I₃ u) ∧
      (∀ x y : UnitAddTorus (Fin 3),
        |u x - u y| ≤ C * (riemannianEDist I₃ x y).toReal ^ ((4 - (3 : ℝ)) / 4) *
          (∫ z, ‖mgradient I₃ u z‖ ^ (4 : ℝ) ∂dV₃) ^ (1 / (4 : ℝ))) ∧
      (∃ L : ℝ, 0 ≤ L ∧ (∀ᵐ x ∂dV₃, ‖mgradient I₃ u x‖ ≤ L) ∧
        ∀ x y : UnitAddTorus (Fin 3), |u x - u y| ≤ L * (riemannianEDist I₃ x y).toReal) := by
  intro I₃ dV₃; have hfin : finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  obtain ⟨C, hC, hmor⟩ := exists_morrey_holder_const_of_hasWeakMGradientLp
    (I := I₃) (M := UnitAddTorus (Fin 3)) (by omega) (by rw [hfin]; norm_num : _ < (4 : ℝ))
  obtain ⟨_, _, _, u, hu_smooth, hlap_ne⟩ := UnitAddTorus.exists_flatTorus_witness_succ 2
  have hu_c1 : ContMDiff I₃ 𝓘(ℝ) 1 u := hu_smooth.of_le (by simp)
  have hW : HasWeakMGradientLp I₃ 4 u (mgradient I₃ u) :=
    hasWeakMGradientLp_of_contMDiff (by norm_num) hu_c1
  have hnc : ∃ x y : UnitAddTorus (Fin 3), u x ≠ u y := by
    by_contra hconst; push Not at hconst
    have hfun : u = fun _ ↦ u 0 := funext fun x ↦ hconst x 0
    refine hlap_ne (hfun ▸ ?_)
    rw [show (0 : UnitAddTorus (Fin 3)) = UnitAddTorus.ofEuclidean 3 0 from
      (UnitAddTorus.ofEuclidean_zero (n := 3)).symm,
      UnitAddTorus.laplaceBeltrami_ofEuclidean contMDiff_const.contMDiffAt,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
        (EuclideanSpace.basisFun (Fin 3) ℝ)]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [Function.comp_def, iteratedFDeriv_const_of_ne]
  obtain ⟨L0, hL0⟩ := (isCompact_univ.image (continuous_norm_mgradient hu_c1)).bddAbove
  have hg_bd : ∀ᵐ x ∂dV₃, ‖mgradient I₃ u x‖ ≤ max L0 0 :=
    Eventually.of_forall fun x ↦ (hL0 ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)
  exact ⟨C, u, hC, hu_smooth, hnc, hW,
    fun x y ↦ by simpa only [hfin, Nat.cast_ofNat] using hmor hW hu_c1.continuous x y,
    max L0 0, le_max_right _ _, hg_bd, lipschitz_of_hasWeakMGradientLp_bound
      (I := I₃) (M := UnitAddTorus (Fin 3)) (p := 4) (by norm_num) hu_c1.continuous hW
      (le_max_right _ _) hg_bd⟩
end FlatTorusWitness
end RiemannianManifold
