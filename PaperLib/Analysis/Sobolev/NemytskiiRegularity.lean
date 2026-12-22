module

public import PaperLib.Analysis.Sobolev.NemytskiiOperator

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Uniform.Function
import Mathlib.Analysis.Convex.Uniform.Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.L1Space.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Regularity Inheritance and Chain Rule for Locally Lipschitz Nemytskii Operators

This module extends the `C^1` Sobolev superposition theory of
`PaperLib.Analysis.Sobolev.NemytskiiOperator` to locally Lipschitz nonlinearities
`g : EuclideanSpace ℝ (Fin r) → ℝ` acting on `L^∞`-bounded tuples in `TauCeti.W1p mu Omega p`
(`1 ≤ p < ∞`).

## Main declarations

* `W1p.NemytskiiRegularity.hasWeakFDerivOn_comp_of_locallyLipschitz_ae_diff`: weak Fréchet
  derivative chain rule for a locally Lipschitz function `g` that is Fréchet differentiable at
  `featureVector u x` for `mu`-almost every `x ∈ Omega`.
* `W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz_ae_diff`: construction of `g ∘ u` in
  `W1p mu Omega p` (`1 ≤ p < ∞`) with explicit weak gradient and gradient norm bound when `g` is
  locally Lipschitz and differentiable almost everywhere along `featureVector u`.
* `W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz`: Sobolev regularity inheritance in
  `W1p mu Omega p` for all `1 ≤ p < ∞` and `mu Omega ≠ ⊤` under an arbitrary locally Lipschitz
  nonlinearity `g` (including piecewise linear activations such as ReLU and leaky ReLU without
  differentiability assumptions along the image of `u`).

## References

* M. Marcus and V. J. Mizel, *Absolute continuity on tracks and mappings of Sobolev spaces*,
  Arch. Ration. Mech. Anal. 45 (1972), 294–320.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., American Mathematical Society, 2017,
  Section 12.4.
* Jingye Li, Alex Bespalov, Jinglai Li, *Nemytskii neural operator: a nonlinear model reduction
  method for parametrized partial differential equations*, arXiv:2511.07684 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BigOperators ContDiff Convolution ENNReal NNReal TauCeti Topology

namespace W1p.NemytskiiRegularity

open W1p.NemytskiiOperator

section MollificationConvergence

private lemma locallyLipschitz_lipschitzOnWith_closedBall {Z : Type*} [NormedAddCommGroup Z]
    [ProperSpace Z] {g : Z → ℝ} (hg : LocallyLipschitz g) (R : ℝ) :
    ∃ M : ℝ≥0, LipschitzOnWith M g (closedBall (0 : Z) R) := by
  by_cases hR : R < 0
  · refine ⟨0, ?_⟩
    intro x hx
    exfalso
    linarith [mem_closedBall.mp hx, dist_nonneg (x := x) (y := (0 : Z))]
  · push Not at hR
    have hcomp : IsCompact (closedBall (0 : Z) R) := isCompact_closedBall 0 R
    have hcov : ∀ z ∈ closedBall (0 : Z) R,
        ∃ (K : ℝ≥0) (U : Set Z), IsOpen U ∧ z ∈ U ∧ LipschitzOnWith K g U := by
      intro z _
      obtain ⟨K, s, hs, hlip⟩ := hg z
      obtain ⟨U, hUs, hVo, hzU⟩ := _root_.mem_nhds_iff.mp hs
      exact ⟨K, U, hVo, hzU, hlip.mono hUs⟩
    choose K U hUo hzU hUlip using hcov
    obtain ⟨t, ht_sub⟩ := hcomp.elim_finite_subcover
      (fun z : closedBall (0 : Z) R => U z.val z.property)
      (fun z => hUo z.val z.property)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzU z hz⟩)
    obtain ⟨δ, hδ_pos, hδ_le⟩ := lebesgue_number_lemma_of_metric hcomp
      (fun z : t => hUo z.val.val z.val.property)
      (fun z hz => by
        obtain ⟨w, hw_t, hw_mem⟩ := mem_iUnion₂.mp (ht_sub hz)
        exact mem_iUnion.mpr ⟨⟨w, hw_t⟩, hw_mem⟩)
    have hcont_on : ContinuousOn g (closedBall (0 : Z) R) := by
      intro z hz
      exact ((hUlip z hz).continuousOn.continuousWithinAt (hzU z hz)).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds
          (_root_.mem_nhds_iff.mpr ⟨U z hz, Subset.rfl, hUo z hz, hzU z hz⟩))
    obtain ⟨B, hB⟩ :=
      isBounded_iff_forall_norm_le.mp (hcomp.image_of_continuousOn hcont_on).isBounded
    let B₀ : ℝ := max B 0
    have hB₀ : ∀ x ∈ closedBall (0 : Z) R, |g x| ≤ B₀ := fun x hx =>
      (hB (g x) (mem_image_of_mem g hx)).trans (le_max_left B 0)
    let M : ℝ≥0 := max (t.sup fun z => K z.val z.property) (Real.toNNReal (2 * B₀ / δ))
    refine ⟨M, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    by_cases hxy : dist x y < δ
    · obtain ⟨z, hsub⟩ := hδ_le x hx
      have hxU : x ∈ U z.val.val z.val.property := hsub (mem_ball_self hδ_pos)
      have hyU : y ∈ U z.val.val z.val.property :=
        hsub (mem_ball.mpr (by simpa [dist_comm] using hxy))
      have h1 : dist (g x) (g y) ≤ (K z.val.val z.val.property : ℝ) * dist x y :=
        (hUlip z.val.val z.val.property).dist_le_mul x hxU y hyU
      have hK_le : (K z.val.val z.val.property : ℝ) ≤ (M : ℝ) :=
        NNReal.coe_le_coe.mpr
          ((Finset.le_sup (f := fun w : closedBall (0 : Z) R => K w.val w.property)
              z.property).trans (le_max_left _ _))
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le dist_nonneg)
    · push Not at hxy
      have hdist_le : dist (g x) (g y) ≤ 2 * B₀ := by
        rw [Real.dist_eq]
        calc
          |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
          _ ≤ B₀ + B₀ := add_le_add (hB₀ x hx) (hB₀ y hy)
          _ = 2 * B₀ := (two_mul B₀).symm
      have hM_ge : 2 * B₀ / δ ≤ (M : ℝ) := by
        have hpos : 0 ≤ 2 * B₀ / δ := div_nonneg (by positivity) hδ_pos.le
        calc
          2 * B₀ / δ = ((Real.toNNReal (2 * B₀ / δ) : ℝ≥0) : ℝ) :=
            (Real.coe_toNNReal _ hpos).symm
          _ ≤ (M : ℝ) := NNReal.coe_le_coe.mpr (le_max_right _ _)
      calc
        dist (g x) (g y) ≤ 2 * B₀ := hdist_le
        _ = (2 * B₀ / δ) * δ := (div_mul_cancel₀ _ hδ_pos.ne').symm
        _ ≤ (M : ℝ) * dist x y :=
          mul_le_mul hM_ge hxy hδ_pos.le M.coe_nonneg

private lemma norm_fderiv_normed_convolution_le {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Z} [μ.IsAddHaarMeasure] {ψ : Z → ℝ} {M : ℝ≥0}
    (hψ : LipschitzWith M ψ) (ρ : ContDiffBump (0 : Z)) (z : Z) :
    ‖fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z‖₊ ≤ M := by
  rw [← NNReal.coe_le_coe]
  refine ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun v => ?_
  exact hψ.norm_fderiv_normed_convolution_apply_le ρ z v

private lemma opNorm_clm_real_le_sum_basis {r : ℕ}
    (L : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ i : Fin r, |L (EuclideanSpace.single i 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun w => ?_
  have hw : w = ∑ i : Fin r, (w i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  calc
    ‖L w‖ = ‖L (∑ i : Fin r, (w i) • EuclideanSpace.single i (1 : ℝ))‖ := by
      conv_lhs => rw [hw]
    _ = ‖∑ i : Fin r, (w i) * L (EuclideanSpace.single i (1 : ℝ))‖ := by
      rw [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    _ ≤ ∑ i : Fin r, ‖(w i) * L (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin r, |L (EuclideanSpace.single i (1 : ℝ))| * ‖w‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (abs_nonneg _)
    _ = (∑ i : Fin r, |L (EuclideanSpace.single i (1 : ℝ))|) * ‖w‖ :=
      (Finset.sum_mul _ _ _).symm

private lemma fderiv_normed_convolution_eq_integral {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [μ.IsAddHaarMeasure] (ρ : ContDiffBump (0 : Z)) {g : Z → ℝ}
    (hg : Continuous g) (z v : Z) :
    fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) z v =
      ∫ t : Z, fderiv ℝ (ρ.normed μ) t v * g (z - t) ∂μ := by
  have hfderiv := (((ρ.hasCompactSupport_normed (μ := μ)).hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (((ρ.contDiff_normed (n := ⊤)).of_le (by simp)))
    (hg.locallyIntegrable (μ := μ)) z).fderiv)
  have hint :=
    ((((ρ.hasCompactSupport_normed (μ := μ)).fderiv ℝ).convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL Z)
      (contDiff_one_iff_fderiv.mp (((ρ.contDiff_normed (n := ⊤)).of_le (by simp)))).2
      (hg.locallyIntegrable (μ := μ)) z))
  rw [hfderiv]
  exact ContinuousLinearMap.integral_apply hint v

private lemma integrable_fderiv_normed_mul_of_continuous {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [μ.IsAddHaarMeasure] (ρ : ContDiffBump (0 : Z)) {g : Z → ℝ}
    (hg : Continuous g) (z v : Z) :
    Integrable (fun t : Z => fderiv ℝ (ρ.normed μ) t v * g (z - t)) μ := by
  have hsupp : HasCompactSupport (fun t : Z => fderiv ℝ (ρ.normed μ) t v * g (z - t)) :=
    ((((ρ.hasCompactSupport_normed (μ := μ)).fderiv ℝ).comp_left
      (map_zero (ContinuousLinearMap.apply ℝ ℝ v))).mul_right)
  have hcont1 : Continuous (fun t : Z => fderiv ℝ (ρ.normed μ) t v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (contDiff_one_iff_fderiv.mp (((ρ.contDiff_normed (n := ⊤)).of_le (by simp)))).2
  have hcont2 : Continuous (fun t : Z => g (z - t)) := by
    fun_prop
  exact (hcont1.mul hcont2).integrable_of_hasCompactSupport hsupp

private lemma fderiv_normed_convolution_sub_clm {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure Z} [μ.IsAddHaarMeasure] {ψ : Z → ℝ} {M : ℝ≥0}
    (hψ : LipschitzWith M ψ) (L : Z →L[ℝ] ℝ) (z v : Z) (ρ : ContDiffBump (0 : Z)) :
    fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z v - L v =
      fderiv ℝ (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
        fun y : Z => (ψ y - L y) - (ψ z - L z)) z v := by
  have hL_lip : LipschitzWith ‖L‖₊ L := L.lipschitzWith
  have hconst_lip : LipschitzWith 0 (fun _ : Z => ψ z - L z) := LipschitzWith.const _
  have hconv_L :
      ∫ t : Z, fderiv ℝ (ρ.normed μ) t v * L (z - t) ∂μ = L v := by
    rw [← fderiv_normed_convolution_eq_integral μ ρ hL_lip.continuous z v,
      hL_lip.fderiv_normed_convolution_apply ρ z v]
    have hline : (fun y : Z => lineDeriv ℝ L y v) = fun _ => L v := by
      ext y
      rw [(L.differentiableAt (x := y)).lineDeriv_eq_fderiv, L.fderiv]
    rw [hline]
    exact ρ.normed_convolution_eq_right (g := fun _ : Z => L v) fun _ _ => rfl
  have hconv_c :
      ∫ t : Z, fderiv ℝ (ρ.normed μ) t v * (ψ z - L z) ∂μ = 0 := by
    rw [← fderiv_normed_convolution_eq_integral μ ρ
      (continuous_const (y := ψ z - L z)) z v,
      hconst_lip.fderiv_normed_convolution_apply ρ z v]
    have hline0 : (fun y : Z => lineDeriv ℝ (fun _ : Z => ψ z - L z) y v) = fun _ => 0 := by
      ext y
      rw [(differentiableAt_const (ψ z - L z)).lineDeriv_eq_fderiv, fderiv_const_apply]
      simp
    rw [hline0]
    exact ρ.normed_convolution_eq_right (g := fun _ : Z => (0 : ℝ)) fun _ _ => rfl
  have hrem_cont : Continuous (fun y : Z => (ψ y - L y) - (ψ z - L z)) := by
    have := hψ.continuous
    have := L.continuous
    fun_prop
  rw [fderiv_normed_convolution_eq_integral μ ρ hψ.continuous z v,
    fderiv_normed_convolution_eq_integral μ ρ hrem_cont z v,
    ← hconv_L, ← sub_zero (_ - _), ← hconv_c]
  have hint1 := integrable_fderiv_normed_mul_of_continuous μ ρ hψ.continuous z v
  have hint2 := integrable_fderiv_normed_mul_of_continuous μ ρ hL_lip.continuous z v
  have hint12 : Integrable
      (fun t : Z => fderiv ℝ (ρ.normed μ) t v * ψ (z - t) - fderiv ℝ (ρ.normed μ) t v * L (z - t))
      μ := hint1.sub hint2
  have hint3 := integrable_fderiv_normed_mul_of_continuous μ ρ
    (continuous_const (y := ψ z - L z)) z v
  rw [← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  ring

private lemma tendsto_fderiv_normed_convolution_of_differentiableAt {r : ℕ}
    {ψ : EuclideanSpace ℝ (Fin r) → ℝ} {M : ℝ≥0} (hψ : LipschitzWith M ψ)
    {z : EuclideanSpace ℝ (Fin r)} (hz : DifferentiableAt ℝ ψ z) :
    Tendsto (fun n : ℕ =>
        fderiv ℝ ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin r)))
          zero_lt_one n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ) z)
      atTop (𝓝 (fderiv ℝ ψ z)) := by
  let Z := EuclideanSpace ℝ (Fin r)
  let φ : ℕ → ContDiffBump (0 : Z) := ContDiffBump.shrinking zero_lt_one
  let μ : Measure Z := volume
  have hcoord : ∀ i : Fin r, Tendsto (fun n : ℕ =>
      fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z
        (EuclideanSpace.single i 1))
      atTop (𝓝 (fderiv ℝ ψ z (EuclideanSpace.single i 1))) := by
    intro i
    set v : Z := EuclideanSpace.single i 1
    set L : Z →L[ℝ] ℝ := fderiv ℝ ψ z
    let h : Z → ℝ := fun y => ψ y - L y
    have hh_lip : LipschitzWith (M + ‖L‖₊) h := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      dsimp [h]
      rw [Real.dist_eq, add_mul]
      calc
        |(ψ x - L x) - (ψ y - L y)| = |(ψ x - ψ y) - L (x - y)| := by
          rw [ContinuousLinearMap.map_sub L x y]
          ring_nf
        _ ≤ |ψ x - ψ y| + |L (x - y)| := abs_sub _ _
        _ ≤ (M : ℝ) * dist x y + ‖L‖ * dist x y := by
          gcongr
          · rw [← Real.dist_eq]
            exact hψ.dist_le_mul x y
          · rw [← Real.norm_eq_abs, dist_eq_norm]
            exact ContinuousLinearMap.le_opNorm L (x - y)
    have hh_diff : HasFDerivAt h (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ) z := by
      have hd : HasFDerivAt (fun y => ψ y - fderiv ℝ ψ z y)
          (fderiv ℝ ψ z - fderiv ℝ ψ z) z :=
        hz.hasFDerivAt.fun_sub ((fderiv ℝ ψ z).hasFDerivAt (x := z))
      simpa [h, L] using hd
    rw [← tendsto_sub_nhds_zero_iff]
    change Tendsto (fun n : ℕ =>
      fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z v - L v) atTop (𝓝 0)
    simp_rw [fun n => fderiv_normed_convolution_sub_clm (μ := μ) hψ L z v (φ n)]
    have hformula : ∀ n : ℕ,
        fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          fun y => (ψ y - L y) - (ψ z - L z)) z v =
          ((n : ℝ) + 1) * ∫ s : Z,
            (fderiv ℝ ((φ 0).normed μ) s v) * (h (z - ((n : ℝ) + 1)⁻¹ • s) - h z) ∂μ := by
      intro n
      have hrem_cont : Continuous (fun y : Z => (ψ y - L y) - (ψ z - L z)) := by
        have := hψ.continuous
        have := L.continuous
        fun_prop
      rw [fderiv_normed_convolution_eq_integral μ (φ n) hrem_cont z v]
      set S : ℝ := (n : ℝ) + 1
      have hS : 0 < S := by positivity
      set d := Module.finrank ℝ Z
      have hI : ∫ t : Z, (φ n) t ∂μ = (S ^ d)⁻¹ * ∫ s : Z, (φ 0) s ∂μ := by
        simp_rw [φ, ContDiffBump.shrinking_apply_eq zero_lt_one n]
        rw [Measure.integral_comp_smul_of_nonneg μ _ S, smul_eq_mul]
        exact hS.le
      have hI0 : ∫ s : Z, (φ 0) s ∂μ ≠ 0 := (ContDiffBump.integral_pos (φ 0)).ne'
      have hSd : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
      have hnormed_eq : (φ n).normed μ =
          fun t : Z => (S ^ d) * ((φ 0).normed μ (S • t)) := by
        ext t
        rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI]
        simp only [φ, ContDiffBump.shrinking_apply_eq zero_lt_one n]
        field_simp
        rfl
      have hfderiv_normed : ∀ t : Z,
          fderiv ℝ ((φ n).normed μ) t v =
            S ^ (d + 1) * fderiv ℝ ((φ 0).normed μ) (S • t) v := by
        intro t
        have h1 : HasFDerivAt (fun y : Z => (S ^ d) * ((φ 0).normed μ (S • y)))
            ((S ^ d) • ((fderiv ℝ ((φ 0).normed μ) (S • t)).comp
              (S • ContinuousLinearMap.id ℝ Z))) t := by
          have hd0 : HasFDerivAt ((φ 0).normed μ)
              (fderiv ℝ ((φ 0).normed μ) (S • t)) (S • t) :=
            (((φ 0).contDiff_normed (n := ⊤)).differentiable (by simp) (S • t)).hasFDerivAt
          have hsm : HasFDerivAt (fun y : Z => S • y) (S • ContinuousLinearMap.id ℝ Z) t :=
            (hasFDerivAt_id t).const_smul S
          exact (hd0.comp t hsm).const_mul (S ^ d)
        rw [hnormed_eq, h1.fderiv]
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, map_smul, pow_succ]
        ring
      have hsub_smul : (fun t : Z =>
          (fderiv ℝ ((φ n).normed μ) t v) * ((ψ (z - t) - L (z - t)) - (ψ z - L z))) =
          fun t : Z =>
            S ^ d * (S * ((fderiv ℝ ((φ 0).normed μ) (S • t) v) *
              (h (z - S⁻¹ • (S • t)) - h z))) := by
        ext t
        dsimp [h]
        rw [hfderiv_normed t, inv_smul_smul₀ hS.ne', pow_succ]
        ring
      simp_rw [hsub_smul]
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg μ
        (fun s : Z => S * ((fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z))) S,
        smul_eq_mul, integral_const_mul, mul_inv_cancel_left₀ hSd]
      exact hS.le
    simp_rw [hformula]
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := ∫ s : Z, ‖fderiv ℝ ((φ 0).normed μ) s v‖ ∂μ
    have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
    have hC_int : Integrable (fun s : Z => ‖fderiv ℝ ((φ 0).normed μ) s v‖) μ := by
      have hsupp : HasCompactSupport (fun s : Z => fderiv ℝ ((φ 0).normed μ) s v) := by
        refine (((φ 0).hasCompactSupport_normed (μ := μ)).fderiv ℝ).mono ?_
        intro s hs
        by_contra h0
        simp only [Function.mem_support, ne_eq, not_not] at h0
        simp [h0] at hs
      have hcont : Continuous (fun s : Z => fderiv ℝ ((φ 0).normed μ) s v) :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
          (contDiff_one_iff_fderiv.mp (((φ 0).contDiff_normed (n := ⊤)).of_le (by simp))).2
      exact (hcont.integrable_of_hasCompactSupport hsupp).norm
    have hdiff_bound := Metric.tendsto_nhds_nhds.mp
      hh_diff.isLittleO.norm_norm.tendsto_div_nhds_zero (ε / (C + 1)) (by positivity)
    obtain ⟨δ, hδ, hδ_bound⟩ := hdiff_bound
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    set S : ℝ := (n : ℝ) + 1
    have hS : 0 < S := by positivity
    have hS_gt : 1 / δ < S := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hSinv_lt : S⁻¹ < δ := by
      rw [inv_lt_comm₀ hS hδ]
      exact (one_div δ).symm ▸ hS_gt
    have hpt : ∀ s : Z,
        ‖S * ((fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z))‖ ≤
          (ε / (C + 1)) * ‖fderiv ℝ ((φ 0).normed μ) s v‖ := by
      intro s
      by_cases hs : s ∈ closedBall (0 : Z) 1
      · have hs_norm : ‖s‖ ≤ 1 := by simpa [dist_zero_right] using hs
        have hw_norm : ‖-(S⁻¹ • s)‖ < δ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le)]
          calc
            S⁻¹ * ‖s‖ ≤ S⁻¹ * 1 := mul_le_mul_of_nonneg_left hs_norm (inv_nonneg.mpr hS.le)
            _ = S⁻¹ := mul_one _
            _ < δ := hSinv_lt
        have hh_est : |h (z - S⁻¹ • s) - h z| ≤ (ε / (C + 1)) * (S⁻¹ * ‖s‖) := by
          by_cases hw0 : -(S⁻¹ • s) = 0
          · have hs0 : s = 0 := by
              have : S⁻¹ • s = 0 := neg_eq_zero.mp hw0
              exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero hS.ne')
            simp [hs0]
          · have hdist_z : dist (z - S⁻¹ • s) z < δ := by
              rw [dist_eq_norm, sub_sub_cancel_left]
              exact hw_norm
            have h1 := hδ_bound hdist_z
            have hpos_norm : 0 < ‖(z - S⁻¹ • s) - z‖ := by
              rw [sub_sub_cancel_left]
              exact norm_pos_iff.mpr hw0
            rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_div,
              abs_abs, abs_of_nonneg (norm_nonneg _),
              div_lt_iff₀ hpos_norm] at h1
            rw [sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hS.le)] at h1
            simpa [sub_zero] using h1.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hS, abs_mul]
        calc
          S * (|fderiv ℝ ((φ 0).normed μ) s v| * |h (z - S⁻¹ • s) - h z|)
            ≤ S * (|fderiv ℝ ((φ 0).normed μ) s v| * ((ε / (C + 1)) * (S⁻¹ * ‖s‖))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hh_est (abs_nonneg _)) hS.le
          _ ≤ S * (|fderiv ℝ ((φ 0).normed μ) s v| * ((ε / (C + 1)) * (S⁻¹ * 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hs_norm (inv_nonneg.mpr hS.le))
                    (by positivity))
                  (abs_nonneg _))
                hS.le
          _ = (ε / (C + 1)) * ‖fderiv ℝ ((φ 0).normed μ) s v‖ := by
              rw [Real.norm_eq_abs]
              field_simp
      · have hev_zero : ((φ 0).normed μ) =ᶠ[𝓝 s] 0 := by
          refine Filter.eventuallyEq_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hs) ?_
          intro y hy
          by_contra hne
          have hmem : y ∈ tsupport ((φ 0).normed μ) :=
            subset_tsupport _ (Function.mem_support.mpr (by simpa using hne))
          rw [(φ 0).tsupport_normed_eq, ContDiffBump.rOut_shrinking] at hmem
          norm_num at hmem
          exact hy (mem_closedBall_zero_iff.mpr hmem)
        rw [hev_zero.fderiv_eq, fderiv_zero]
        simp
    have hint_meas : AEStronglyMeasurable
        (fun s : Z => S * ((fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z))) μ := by
      have hcont_f : Continuous (fun s : Z =>
          S * ((fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z))) := by
        have h1 : Continuous (fun s : Z => fderiv ℝ ((φ 0).normed μ) s v) :=
          (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
            (contDiff_one_iff_fderiv.mp (((φ 0).contDiff_normed (n := ⊤)).of_le (by simp))).2
        have h2 : Continuous (fun s : Z => h (z - S⁻¹ • s) - h z) := by
          have := hh_lip.continuous
          fun_prop
        exact continuous_const.mul (h1.mul h2)
      exact hcont_f.aestronglyMeasurable
    have hint_int : Integrable
        (fun s : Z => S * ((fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z))) μ :=
      (hC_int.const_mul (ε / (C + 1))).mono' hint_meas (Filter.Eventually.of_forall hpt)
    have hnorm_le : |S * ∫ s : Z,
        (fderiv ℝ ((φ 0).normed μ) s v) * (h (z - S⁻¹ • s) - h z) ∂μ| ≤
        (ε / (C + 1)) * C := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono hint_int.norm (hC_int.const_mul (ε / (C + 1))) hpt).trans ?_
      rw [integral_const_mul]
    have hlt : (ε / (C + 1)) * C < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    exact hnorm_le.trans_lt hlt
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, fun n _ => ?_⟩
    rw [dist_eq_norm]
    have : fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z -
        fderiv ℝ ψ z = 0 := by
      ext w
      have hw0 : w = 0 := Subsingleton.elim w 0
      simp [hw0]
    rw [this, norm_zero]
    exact hε
  · have hcoord_eps : ∀ i : Fin r, ∃ N_i : ℕ, ∀ n ≥ N_i,
        |fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z
            (EuclideanSpace.single i 1) -
          fderiv ℝ ψ z (EuclideanSpace.single i 1)| < ε / r := by
      intro i
      exact Metric.tendsto_atTop.mp (hcoord i) (ε / r) (by positivity)
    choose N_i hN_i using hcoord_eps
    refine ⟨Finset.univ.sup N_i, fun n hn => ?_⟩
    rw [dist_eq_norm]
    calc
      ‖fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z - fderiv ℝ ψ z‖
        ≤ ∑ i : Fin r, |(fderiv ℝ ((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ψ) z -
            fderiv ℝ ψ z) (EuclideanSpace.single i 1)| := opNorm_clm_real_le_sum_basis _
      _ < ∑ _i : Fin r, (ε / r) := by
        have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
        rw [sub_apply]
        exact hN_i i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
        field_simp

private lemma fderiv_eq_of_eqOn_closedBall {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {g g_tilde : Z → ℝ} {R : ℝ}
    (hg_tilde_eq : ∀ z ∈ closedBall (0 : Z) R, g z = g_tilde z)
    {z : Z} (hz : ‖z‖ < R) :
    fderiv ℝ g z = fderiv ℝ g_tilde z := by
  have hev : g =ᶠ[𝓝 z] g_tilde := by
    refine Filter.eventuallyEq_of_mem
      ((Metric.isOpen_ball (x := (0 : Z)) (ε := R)).mem_nhds (mem_ball_zero_iff.mpr hz)) ?_
    intro y hy
    exact hg_tilde_eq y (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hy).le)
  exact hev.fderiv_eq

private lemma differentiableAt_of_eqOn_closedBall {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {g g_tilde : Z → ℝ} {R : ℝ}
    (hg_tilde_eq : ∀ z ∈ closedBall (0 : Z) R, g z = g_tilde z)
    {z : Z} (hz : ‖z‖ < R) (hdiff : DifferentiableAt ℝ g z) :
    DifferentiableAt ℝ g_tilde z := by
  have hev : g =ᶠ[𝓝 z] g_tilde := by
    refine Filter.eventuallyEq_of_mem
      ((Metric.isOpen_ball (x := (0 : Z)) (ε := R)).mem_nhds (mem_ball_zero_iff.mpr hz)) ?_
    intro y hy
    exact hg_tilde_eq y (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hy).le)
  exact hev.differentiableAt_iff.mp hdiff

end MollificationConvergence

section LocallyLipschitzSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] in
private lemma memLp_fderiv_comp_of_locallyLipschitz_ae_diff {r : ℕ}
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : LocallyLipschitz g)
    (u : Fin r → W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖featureVector u x‖ < R) :
    MemLp (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) p
      (mu.restrict Omega) := by
  let Z := EuclideanSpace ℝ (Fin r)
  obtain ⟨M, hM_lip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hg R
  obtain ⟨g_tilde, hg_tilde_lip, hg_tilde_eq⟩ := hM_lip.extend_real
  have hfderiv_eq_ae :
      (fun x => (fderiv ℝ g_tilde (featureVector u x)).comp (featureFDeriv u x))
      =ᵐ[mu.restrict Omega]
      fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x) := by
    filter_upwards [hbound] with x hx
    rw [fderiv_eq_of_eqOn_closedBall hg_tilde_eq hx]
  have hmeas_tilde : AEStronglyMeasurable
      (fun x => (fderiv ℝ g_tilde (featureVector u x)).comp (featureFDeriv u x))
      (mu.restrict Omega) := by
    have hcomp_cont : Continuous (fun q : (Z →L[ℝ] ℝ) × (E →L[ℝ] Z) => q.1.comp q.2) :=
      (ContinuousLinearMap.compL ℝ E Z ℝ).isBoundedBilinearMap.continuous
    have hfderiv_meas : AEStronglyMeasurable (fun x => fderiv ℝ g_tilde (featureVector u x))
        (mu.restrict Omega) :=
      ((measurable_fderiv ℝ g_tilde).comp_aemeasurable
        (aestronglyMeasurable_featureVector u).aemeasurable).aestronglyMeasurable
    exact hcomp_cont.comp_aestronglyMeasurable
      (hfderiv_meas.prodMk (aestronglyMeasurable_featureFDeriv u))
  have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖) p
      (mu.restrict Omega) :=
    (memLp_finset_sum_real Finset.univ _ fun i _ =>
      (Lp.memLp (W1p.gradient (u i))).norm).const_mul (M : ℝ)
  refine hsum.mono' (hmeas_tilde.congr hfderiv_eq_ae) ?_
  filter_upwards [hbound] with x hx
  have hnorm_fderiv : ‖fderiv ℝ g (featureVector u x)‖ ≤ (M : ℝ) := by
    rw [fderiv_eq_of_eqOn_closedBall hg_tilde_eq hx]
    exact norm_fderiv_le_of_lipschitz ℝ hg_tilde_lip
  calc
    ‖(fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖
      ≤ ‖fderiv ℝ g (featureVector u x)‖ * ‖featureFDeriv u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
      mul_le_mul hnorm_fderiv (norm_featureFDeriv_le_sum u x) (norm_nonneg _) M.coe_nonneg

/-- **Weak chain rule for locally Lipschitz Nemytskii operators (`1 ≤ p < ∞`).**
If `u : Fin r → W1p mu Omega p` is `L^∞`-bounded (`‖featureVector u x‖ < R` almost everywhere on
`Omega`), `g : EuclideanSpace ℝ (Fin r) → ℝ` is locally Lipschitz, and `g` is Fréchet
differentiable at `featureVector u x` for `mu`-almost every `x ∈ Omega`, then
`x ↦ g (featureVector u x)` has weak Fréchet derivative
`x ↦ (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)` on `Omega`. -/
theorem hasWeakFDerivOn_comp_of_locallyLipschitz_ae_diff {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : LocallyLipschitz g)
    (u : Fin r → W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖featureVector u x‖ < R)
    (hdiff : ∀ᵐ x ∂mu.restrict Omega, DifferentiableAt ℝ g (featureVector u x)) :
    HasWeakFDerivOn mu Omega (fun x => g (featureVector u x))
      fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x) := by
  let Z := EuclideanSpace ℝ (Fin r)
  obtain ⟨M, hM_lip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hg R
  obtain ⟨g_tilde, hg_tilde_lip, hg_tilde_eq⟩ := hM_lip.extend_real
  let φ : ℕ → ContDiffBump (0 : Z) := ContDiffBump.shrinking zero_lt_one
  let gk : ℕ → Z → ℝ := fun n =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_tilde
  have hgk_smooth : ∀ n : ℕ, ContDiff ℝ 1 (gk n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hg_tilde_lip.continuous.locallyIntegrable
  have hgk_fderiv_bound : ∀ (n : ℕ) (z : Z), ‖fderiv ℝ (gk n) z‖₊ ≤ M := fun n z =>
    norm_fderiv_normed_convolution_le hg_tilde_lip (φ n) z
  have hunif : TendstoUniformly gk g_tilde atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hg_tilde_lip.uniformContinuous
  have hg_eq_ae : (fun x => g_tilde (featureVector u x)) =ᵐ[mu.restrict Omega]
      fun x => g (featureVector u x) := by
    filter_upwards [hbound] with x hx
    exact (hg_tilde_eq (mem_closedBall_zero_iff.mpr hx.le)).symm
  have hfderiv_eq_ae :
      (fun x => (fderiv ℝ g_tilde (featureVector u x)).comp (featureFDeriv u x))
      =ᵐ[mu.restrict Omega]
      fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x) := by
    filter_upwards [hbound] with x hx
    rw [fderiv_eq_of_eqOn_closedBall hg_tilde_eq hx]
  have hloc_val : LocallyIntegrableOn (fun x => g (featureVector u x)) (Omega : Set E) mu := by
    refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
    have hmem : MemLp (fun x => g_tilde (featureVector u x) - g_tilde 0) p (mu.restrict Omega) := by
      have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x|) p
          (mu.restrict Omega) :=
        (memLp_finset_sum_real Finset.univ _ fun i _ =>
          (Lp.memLp (W1p.value (u i))).norm).const_mul (M : ℝ)
      refine hsum.mono'
        ((hg_tilde_lip.continuous.comp_aestronglyMeasurable
          (aestronglyMeasurable_featureVector u)).sub aestronglyMeasurable_const) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      calc
        dist (g_tilde (featureVector u x)) (g_tilde 0)
          ≤ (M : ℝ) * dist (featureVector u x) 0 := hg_tilde_lip.dist_le_mul _ _
        _ = (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
        _ ≤ (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x| :=
          mul_le_mul_of_nonneg_left (norm_featureVector_le_sum u x) M.coe_nonneg
    have hadd := (hmem.locallyIntegrable Fact.out).add (locallyIntegrable_const (g_tilde 0))
    have hloc_tilde : LocallyIntegrable (fun x => g_tilde (featureVector u x))
        (mu.restrict Omega) := by
      have heq : (fun x => g_tilde (featureVector u x)) =
          (fun x => g_tilde (featureVector u x) - g_tilde 0) + fun _ : E => g_tilde 0 := by
        ext x
        simp
      rwa [heq]
    intro x
    obtain ⟨s, hs, hint⟩ := hloc_tilde x
    exact ⟨s, hs, MeasureTheory.Integrable.congr hint (ae_restrict_of_ae hg_eq_ae)⟩
  have hmem_deriv : MemLp (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) p
      (mu.restrict Omega) :=
    memLp_fderiv_comp_of_locallyLipschitz_ae_diff hg u hbound
  have hloc_deriv : ∀ v : E, LocallyIntegrableOn
      (fun x => ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) v)
      (Omega : Set E) mu := by
    intro v
    refine locallyIntegrableOn_of_locallyIntegrable_restrict ?_
    have hmem_v : MemLp
        (fun x => ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) v) p
        (mu.restrict Omega) := by
      refine (hmem_deriv.norm.const_mul ‖v‖).mono'
        ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable
          hmem_deriv.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [mul_comm]
      exact ContinuousLinearMap.le_opNorm _ v
    exact hmem_v.locallyIntegrable Fact.out
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVO => ?_
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hweak_seq : ∀ n : ℕ, HasWeakFDerivOn mu V
      (fun x => gk n (featureVector u x))
      (fun x => (fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x)) := fun n =>
    (hasWeakFDerivOn_comp_of_contDiff hp (hgk_smooth n) (hgk_fderiv_bound n) u).mono hVΩ
  have hconv_val : Tendsto (fun n => ∫⁻ x in (V : Set E),
      ‖gk n (featureVector u x) - g (featureVector u x)‖ₑ ∂mu) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases hμV : mu (V : Set E) = 0
    · refine ⟨0, fun n _ => ?_⟩
      have hres : mu.restrict (V : Set E) = 0 := Measure.restrict_eq_zero.mpr hμV
      simp [hres]
    · obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧
          ENNReal.ofReal δ * mu (V : Set E) ≤ ε := by
        have hμV_lt : mu (V : Set E) < (∞ : ℝ≥0∞) :=
          (measure_mono subset_closure).trans_lt hVc.measure_lt_top
        have hdiv_pos : (0 : ℝ≥0∞) < ε / mu (V : Set E) :=
          ENNReal.div_pos_iff.mpr ⟨hε.ne', hμV_lt.ne⟩
        obtain ⟨δ, hδ_gt, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdiv_pos
        refine ⟨δ, ?_, ?_⟩
        · refine lt_of_le_of_ne hδ_gt ?_
          intro h0
          rw [← h0, ENNReal.ofReal_zero] at hδ_lt
          exact lt_irrefl 0 hδ_lt.1
        · calc
            ENNReal.ofReal δ * mu (V : Set E)
              ≤ (ε / mu (V : Set E)) * mu (V : Set E) :=
                mul_le_mul_of_nonneg_right hδ_lt.2.le zero_le
            _ = ε := ENNReal.div_mul_cancel hμV hμV_lt.ne
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendstoUniformly_iff.mp hunif δ hδ_pos)
      refine ⟨N, fun n hn => ?_⟩
      have hle_ae : (fun x => ‖gk n (featureVector u x) - g (featureVector u x)‖ₑ)
          ≤ᵐ[mu.restrict (V : Set E)] fun _ => ENNReal.ofReal δ := by
        have hg_V := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hg_eq_ae
        filter_upwards [hg_V] with x hx
        rw [← hx, ← eDist_eq_eNorm_sub, edist_dist]
        exact ENNReal.ofReal_le_ofReal
          (le_of_lt (by simpa [dist_comm] using hN n hn (featureVector u x)))
      calc
        ∫⁻ x in (V : Set E), ‖gk n (featureVector u x) - g (featureVector u x)‖ₑ ∂mu
          ≤ ∫⁻ _ in (V : Set E), ENNReal.ofReal δ ∂mu := lintegral_mono_ae hle_ae
        _ = ENNReal.ofReal δ * mu (V : Set E) := by simp
        _ ≤ ε := hδ_le
  have hconv_grad : Tendsto (fun n => ∫⁻ x in (V : Set E),
      ‖(fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x) -
        (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖ₑ ∂mu) atTop (𝓝 0) := by
    let F : ℕ → E → ℝ := fun n x =>
      ‖(fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x) -
        (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖
    let bound : E → ℝ := fun x => (2 * (M : ℝ)) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖
    have hbound_int : Integrable bound (mu.restrict (V : Set E)) := by
      have hmem_V : MemLp bound p (mu.restrict (V : Set E)) :=
        ((memLp_finset_sum_real Finset.univ _ fun i _ =>
          (Lp.memLp (W1p.gradient (u i))).norm).const_mul (2 * (M : ℝ))).mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)
      exact hmem_V.integrable Fact.out
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (mu.restrict (V : Set E)) := by
      intro n
      have h1 : AEStronglyMeasurable
          (fun x => (fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x))
          (mu.restrict (V : Set E)) := by
        have hcomp_cont : Continuous (fun q : (Z →L[ℝ] ℝ) × (E →L[ℝ] Z) => q.1.comp q.2) :=
          (ContinuousLinearMap.compL ℝ E Z ℝ).isBoundedBilinearMap.continuous
        have hfderiv_meas : AEStronglyMeasurable (fun x => fderiv ℝ (gk n) (featureVector u x))
            (mu.restrict (V : Set E)) :=
          ((measurable_fderiv ℝ (gk n)).comp_aemeasurable
            ((aestronglyMeasurable_featureVector u).mono_measure
              (Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ)
                le_rfl)).aemeasurable).aestronglyMeasurable
        exact hcomp_cont.comp_aestronglyMeasurable
          (hfderiv_meas.prodMk ((aestronglyMeasurable_featureFDeriv u).mono_measure
            (Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)))
      have h2 : AEStronglyMeasurable
          (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))
          (mu.restrict (V : Set E)) :=
        hmem_deriv.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (SetLike.coe_subset_coe.2 hVΩ) le_rfl)
      exact (h1.sub h2).norm
    have hF_dom : ∀ n : ℕ, ∀ᵐ x ∂mu.restrict (V : Set E), ‖F n x‖ ≤ bound x := by
      intro n
      have hb_V := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hbound
      filter_upwards [hb_V] with x hx
      have hnorm_fderiv : ‖fderiv ℝ g (featureVector u x)‖ ≤ (M : ℝ) := by
        rw [fderiv_eq_of_eqOn_closedBall hg_tilde_eq hx]
        exact norm_fderiv_le_of_lipschitz ℝ hg_tilde_lip
      have hnorm_gk : ‖fderiv ℝ (gk n) (featureVector u x)‖ ≤ (M : ℝ) :=
        hgk_fderiv_bound n _
      dsimp [F, bound]
      rw [abs_of_nonneg (norm_nonneg _), ← ContinuousLinearMap.sub_comp]
      calc
        ‖(fderiv ℝ (gk n) (featureVector u x) - fderiv ℝ g (featureVector u x)).comp
            (featureFDeriv u x)‖
          ≤ ‖fderiv ℝ (gk n) (featureVector u x) - fderiv ℝ g (featureVector u x)‖ *
              ‖featureFDeriv u x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖fderiv ℝ (gk n) (featureVector u x)‖ + ‖fderiv ℝ g (featureVector u x)‖) *
              ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
            mul_le_mul (norm_sub_le _ _) (norm_featureFDeriv_le_sum u x) (norm_nonneg _)
              (by positivity)
        _ ≤ ((M : ℝ) + (M : ℝ)) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hnorm_gk hnorm_fderiv)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        _ = (2 * (M : ℝ)) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ := by ring
    have hF_lim : ∀ᵐ x ∂mu.restrict (V : Set E), Tendsto (fun n => F n x) atTop (𝓝 0) := by
      have hb_V := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hbound
      have hd_V := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hVΩ) hdiff
      filter_upwards [hb_V, hd_V] with x hx hdx
      have hdiff_tilde : DifferentiableAt ℝ g_tilde (featureVector u x) :=
        differentiableAt_of_eqOn_closedBall hg_tilde_eq hx hdx
      have hconv_fderiv : Tendsto (fun n => fderiv ℝ (gk n) (featureVector u x)) atTop
          (𝓝 (fderiv ℝ g (featureVector u x))) := by
        rw [fderiv_eq_of_eqOn_closedBall hg_tilde_eq hx]
        exact tendsto_fderiv_normed_convolution_of_differentiableAt hg_tilde_lip hdiff_tilde
      have hcomp_cont : Continuous (fun L : Z →L[ℝ] ℝ => L.comp (featureFDeriv u x)) :=
        ((ContinuousLinearMap.compL ℝ E Z ℝ).flip (featureFDeriv u x)).continuous
      have hconv_comp : Tendsto
          (fun n => (fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x))
          atTop (𝓝 ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))) :=
        (hcomp_cont.tendsto _).comp hconv_fderiv
      simpa [F] using tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr hconv_comp)
    have hint_tend : Tendsto (fun n => ∫ x in (V : Set E), F n x ∂mu) atTop
        (𝓝 (∫ _ in (V : Set E), (0 : ℝ) ∂mu)) :=
      tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_dom hF_lim
    simp only [integral_zero] at hint_tend
    have heq_lint : (fun n => ∫⁻ x in (V : Set E),
        ‖(fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x) -
          (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)‖ₑ ∂mu) =
        fun n => ENNReal.ofReal (∫ x in (V : Set E), F n x ∂mu) := by
      ext n
      have hint_n : Integrable (F n) (mu.restrict (V : Set E)) :=
        hbound_int.mono' (hF_meas n) (hF_dom n)
      rw [ofReal_integral_eq_lintegral_ofReal hint_n
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      refine lintegral_congr fun x => ?_
      dsimp [F]
      rw [ofReal_norm]
    rw [heq_lint]
    simpa using ENNReal.tendsto_ofReal hint_tend
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (hloc_val.mono_set (SetLike.coe_subset_coe.2 hVΩ))
    (fun v => (hloc_deriv v).mono_set (SetLike.coe_subset_coe.2 hVΩ)) hweak_seq hconv_val hconv_grad

/-- **Sobolev construction and gradient bound for locally Lipschitz Nemytskii operators with
almost-everywhere differentiability (`1 ≤ p < ∞`).** When `u : Fin r → W1p mu Omega p` satisfies
`‖featureVector u x‖ < R` almost everywhere on `Omega`, `g : EuclideanSpace ℝ (Fin r) → ℝ` is
locally Lipschitz, `DifferentiableAt ℝ g (featureVector u x)` holds almost everywhere on `Omega`,
and either `mu Omega ≠ ⊤` or `g 0 = 0`, the composition `x ↦ g (featureVector u x)` defines an
element of `W1p mu Omega p` with weak gradient given by the chain rule. -/
theorem exists_comp_of_locallyLipschitz_ae_diff {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : LocallyLipschitz g)
    (u : Fin r → W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖featureVector u x‖ < R)
    (hdiff : ∀ᵐ x ∂mu.restrict Omega, DifferentiableAt ℝ g (featureVector u x))
    (hfin : mu (Omega : Set E) ≠ ⊤ ∨ g 0 = 0) :
    ∃ w : W1p mu Omega p,
      (W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x)) ∧
      (W1p.gradient w =ᵐ[mu.restrict Omega]
        fun x => (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))) := by
  obtain ⟨M, hM_lip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hg R
  obtain ⟨g_tilde, hg_tilde_lip, hg_tilde_eq⟩ := hM_lip.extend_real
  have hg_eq_ae : (fun x => g_tilde (featureVector u x)) =ᵐ[mu.restrict Omega]
      fun x => g (featureVector u x) := by
    filter_upwards [hbound] with x hx
    exact (hg_tilde_eq (mem_closedBall_zero_iff.mpr hx.le)).symm
  have hmem_sub : MemLp (fun x => g (featureVector u x) - g 0) p (mu.restrict Omega) := by
    have hsum : MemLp (fun x => (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x|) p
        (mu.restrict Omega) :=
      (memLp_finset_sum_real Finset.univ _ fun i _ =>
        (Lp.memLp (W1p.value (u i))).norm).const_mul (M : ℝ)
    have hmeas_g : AEStronglyMeasurable (fun x => g (featureVector u x)) (mu.restrict Omega) :=
      (hg_tilde_lip.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_featureVector u)).congr hg_eq_ae
    refine hsum.mono' (hmeas_g.sub aestronglyMeasurable_const) ?_
    filter_upwards [hbound] with x hx
    have hx_eq : g (featureVector u x) = g_tilde (featureVector u x) :=
      hg_tilde_eq (mem_closedBall_zero_iff.mpr hx.le)
    have h0_eq : g 0 = g_tilde 0 :=
      hg_tilde_eq (mem_closedBall_zero_iff.mpr
        (by rw [norm_zero]; linarith [norm_nonneg (featureVector u x)]))
    rw [Real.norm_eq_abs, ← Real.dist_eq, hx_eq, h0_eq]
    calc
      dist (g_tilde (featureVector u x)) (g_tilde 0)
        ≤ (M : ℝ) * dist (featureVector u x) 0 := hg_tilde_lip.dist_le_mul _ _
      _ = (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
      _ ≤ (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x| :=
        mul_le_mul_of_nonneg_left (norm_featureVector_le_sum u x) M.coe_nonneg
  have hmem_val : MemLp (fun x => g (featureVector u x)) p (mu.restrict Omega) := by
    rcases hfin with hmeas_fin | hg0
    · have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hmeas_fin
      have hadd := hmem_sub.add (memLp_const (g 0))
      have heq : (fun x => g (featureVector u x)) =
          (fun x => g (featureVector u x) - g 0) + fun _ : E => g 0 := by
        ext x
        simp
      rwa [heq]
    · simpa [hg0] using hmem_sub
  let G_fn : E → E := fun x =>
    (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x))
  have hmem_deriv : MemLp (fun x => (fderiv ℝ g (featureVector u x)).comp (featureFDeriv u x)) p
      (mu.restrict Omega) :=
    memLp_fderiv_comp_of_locallyLipschitz_ae_diff hg u hbound
  have hmem_grad : MemLp G_fn p (mu.restrict Omega) := by
    refine hmem_deriv.norm.mono'
      ((InnerProductSpace.toDual ℝ E).symm.continuous.comp_aestronglyMeasurable
        hmem_deriv.aestronglyMeasurable) ?_
    filter_upwards with x
    dsimp [G_fn]
    rw [LinearIsometryEquiv.norm_map]
  let w : W1p mu Omega p := W1p.mk (hmem_val.toLp _) (hmem_grad.toLp _)
    (((hasWeakFDerivOn_comp_of_locallyLipschitz_ae_diff hp hg u hbound hdiff).congr_ae
      (MemLp.coeFn_toLp _).symm).congr_ae_deriv (by
      filter_upwards [MemLp.coeFn_toLp hmem_grad] with x hx
      ext v
      simp [G_fn, hx, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]))
  refine ⟨w, ?_, ?_⟩
  · rw [W1p.value_mk]
    exact MemLp.coeFn_toLp hmem_val
  · rw [W1p.gradient_mk]
    exact MemLp.coeFn_toLp hmem_grad

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma memLp_top_of_continuous_hasCompactSupport
    {mu : Measure E} {Omega : Opens E} (hfin : mu (Omega : Set E) ≠ ⊤)
    {f : E → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp f ⊤ (mu.restrict Omega) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨C, hC⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine memLp_top_of_bound hf_cont.aestronglyMeasurable (max C 0)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C 0)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right C 0

private lemma exists_comp_of_locallyLipschitz_one
    {mu : Measure E} [mu.IsAddHaarMeasure]
    {Omega : Opens E} (hfin : mu (Omega : Set E) ≠ ⊤)
    {r : ℕ} (M : ℝ≥0) (gk : ℕ → EuclideanSpace ℝ (Fin r) → ℝ)
    (hgk_fderiv_bound : ∀ (n : ℕ) (z : EuclideanSpace ℝ (Fin r)), ‖fderiv ℝ (gk n) z‖₊ ≤ M)
    (u : Fin r → W1p mu Omega 1) (wk : ℕ → W1p mu Omega 1)
    (hwk_grad : ∀ n : ℕ, W1p.gradient (wk n) =ᵐ[mu.restrict Omega]
      fun x => (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x)))
    (v_lim : Lp ℝ 1 (mu.restrict Omega))
    (hval_lp_tend : Tendsto (fun n => W1p.value (wk n)) atTop (𝓝 v_lim)) :
    ∃ w : W1p mu Omega 1, W1p.value w = v_lim := by
  let ν : Measure E := mu.restrict Omega
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let gCoord : ℕ → Fin d → Lp ℝ 1 ν :=
    fun n j => (innerSL ℝ (b j)).compLp (W1p.gradient (wk n))
  let H : E → ℝ := fun x => (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖
  have hH_mem : MemLp H 1 ν :=
    (memLp_finset_sum_real Finset.univ _ fun i _ =>
      (Lp.memLp (W1p.gradient (u i))).norm).const_mul (M : ℝ)
  have hgCoord_dom : ∀ (n : ℕ) (j : Fin d), ∀ᵐ x ∂ν, ‖gCoord n j x‖ ≤ H x := by
    intro n j
    filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ (b j)) (W1p.gradient (wk n)),
      hwk_grad n] with x hx1 hx2
    rw [hx1, innerSL_apply_apply, Real.norm_eq_abs]
    calc
      |inner ℝ (b j) (W1p.gradient (wk n) x)|
        ≤ ‖b j‖ * ‖W1p.gradient (wk n) x‖ := abs_real_inner_le_norm _ _
      _ = ‖W1p.gradient (wk n) x‖ := by rw [b.orthonormal.norm_eq_one j, one_mul]
      _ = ‖(InnerProductSpace.toDual ℝ E).symm
            ((fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x))‖ := by rw [hx2]
      _ = ‖(fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x)‖ :=
            LinearIsometryEquiv.norm_map _ _
      _ ≤ ‖fderiv ℝ (gk n) (featureVector u x)‖ * ‖featureFDeriv u x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i) x‖ :=
            mul_le_mul (hgk_fderiv_bound n _) (norm_featureFDeriv_le_sum u x)
              (norm_nonneg _) M.coe_nonneg
  have hcoord_subseq : ∀ (j : Fin d) (ψ : ℕ → ℕ),
      ∃ (g_lim : Lp ℝ 1 ν) (η : ℕ → ℕ), StrictMono η ∧
        Tendsto (fun k => toWeakSpace ℝ (Lp ℝ 1 ν) (gCoord (ψ (η k)) j))
          atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 ν) g_lim)) := by
    intro j ψ
    let A : Set (Lp ℝ 1 ν) := Set.range (fun n : ℕ => gCoord n j)
    have hA_bdd : IsBounded A := by
      refine isBounded_iff_forall_norm_le.mpr ⟨(eLpNorm H 1 ν).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Lp.norm_def]
      refine ENNReal.toReal_mono hH_mem.eLpNorm_ne_top
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [hgCoord_dom n j] with x hx
      have hH_nn : 0 ≤ H x := mul_nonneg M.coe_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [Real.norm_of_nonneg hH_nn]
      exact hx
    have hA_ui : UnifIntegrable (fun f : A => (f : E → ℝ)) 1 ν := by
      refine (unifIntegrable_const le_rfl ENNReal.one_ne_top hH_mem).ae_mono
        (fun f => Lp.aestronglyMeasurable f.val) ?_
      rintro ⟨_, n, rfl⟩
      filter_upwards [hgCoord_dom n j] with x hx
      have hH_nn : 0 ≤ H x := mul_nonneg M.coe_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hH_nn]
      exact ENNReal.ofReal_le_ofReal hx
    have hA_comp : IsCompact (closure (toWeakSpace ℝ (Lp ℝ 1 ν) '' A)) :=
      MeasureTheory.Lp.isCompact_closure_toWeakSpace_iff_isBounded_and_unifIntegrable.mpr
        ⟨hA_bdd, hA_ui⟩
    exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hA_comp
      (fun k => ⟨ψ k, rfl⟩)
  have hdiag : ∀ m : ℕ, m ≤ d →
      ∃ (φ : ℕ → ℕ) (G_coord : Fin d → Lp ℝ 1 ν), StrictMono φ ∧
        ∀ j : Fin d, j.val < m →
          Tendsto (fun k => toWeakSpace ℝ (Lp ℝ 1 ν) (gCoord (φ k) j))
            atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 ν) (G_coord j))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨id, fun _ => 0, strictMono_id, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨φ_prev, G_prev, hφ_prev, hlim_prev⟩ := ih (Nat.le_of_succ_le hm)
      let j₀ : Fin d := ⟨m, hm⟩
      obtain ⟨g_lim, η, hη, hlim_j₀⟩ := hcoord_subseq j₀ φ_prev
      refine ⟨φ_prev ∘ η, Function.update G_prev j₀ g_lim, hφ_prev.comp hη, ?_⟩
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · have hj_ne : j ≠ j₀ := Fin.ne_of_val_ne (ne_of_lt hj_lt)
        rw [Function.update_of_ne hj_ne]
        exact (hlim_prev j hj_lt).comp hη.tendsto_atTop
      · have hj_eq : j = j₀ := Fin.ext rfl
        rw [hj_eq, Function.update_self]
        exact hlim_j₀
  obtain ⟨φ, G_coord, hφ, hlim_coord⟩ := hdiag d le_rfl
  let G_fn : E → E := fun x => ∑ j : Fin d, (G_coord j x) • b j
  have hG_mem : MemLp G_fn 1 ν := by
    have hsum_mem : ∀ s : Finset (Fin d),
        MemLp (fun x => ∑ j ∈ s, (G_coord j x) • b j) 1 ν := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert a s ha ih =>
        have h1 : MemLp (fun x => (G_coord a x) • b a) 1 ν := by
          have hL : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b a)).compLp (G_coord a)
              =ᵐ[ν] fun x => (G_coord a x) • b a := by
            filter_upwards [ContinuousLinearMap.coeFn_compLp
              (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b a)) (G_coord a)] with x hx
            simpa using hx
          exact (Lp.memLp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (b a)).compLp
            (G_coord a))).ae_eq hL
        have heq : (fun x => ∑ j ∈ insert a s, (G_coord j x) • b j) =
            (fun x => (G_coord a x) • b a) + fun x => ∑ j ∈ s, (G_coord j x) • b j := by
          ext x
          simp [Finset.sum_insert ha]
        rw [heq]
        exact h1.add ih
    exact hsum_mem Finset.univ
  let G : Lp E 1 ν := hG_mem.toLp G_fn
  have hweak : HasWeakFDerivOn mu Omega v_lim (fun x => innerSL ℝ (G x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hv_int : Integrable v_lim (mu.restrict Omega) :=
      memLp_one_iff_integrable.mp (Lp.memLp v_lim)
    have hv_loc : LocallyIntegrableOn v_lim Omega mu :=
      IntegrableOn.locallyIntegrableOn hv_int
    have hinner_loc : LocallyIntegrableOn (fun x => inner ℝ (G x) v) Omega mu := by
      have hcomp_ae : ((innerSL ℝ v : E →L[ℝ] ℝ).compLp G : E → ℝ) =ᵐ[ν]
          fun x => inner ℝ (G x) v := by
        filter_upwards [ContinuousLinearMap.coeFn_compLp (innerSL ℝ v) G] with x hx
        rw [hx, innerSL_apply_apply, real_inner_comm]
      have hmem : MemLp (fun x => inner ℝ (G x) v) 1 (mu.restrict Omega) :=
        (Lp.memLp ((innerSL ℝ v : E →L[ℝ] ℝ).compLp G)).ae_eq hcomp_ae
      exact IntegrableOn.locallyIntegrableOn (memLp_one_iff_integrable.mp hmem)
    refine ⟨inferInstance, hv_loc, hinner_loc, fun ψ => ?_⟩
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) ψ v,
      ← TauCeti.setIntegral_smul_eq_integral_smul (μ := mu) ψ]
    simp only [smul_eq_mul, innerSL_apply_apply]
    have hderiv_eq : (fun x => lineDeriv ℝ (ψ : E → ℝ) x v) =
        fun x => fderiv ℝ (ψ : E → ℝ) x v := by
      ext x
      exact (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hderiv_cont : Continuous (fun x => lineDeriv ℝ (ψ : E → ℝ) x v) := by
      rw [hderiv_eq]
      exact (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hderiv_supp : HasCompactSupport (fun x => lineDeriv ℝ (ψ : E → ℝ) x v) := by
      refine HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact ?_
      intro x hx
      by_contra hx_not
      have hzero : HasFDerivAt (ψ : E → ℝ) (0 : E →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq ?_
        refine Eventually.mono (IsOpen.mem_nhds (isClosed_tsupport _).isOpen_compl hx_not) ?_
        intro y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h0 : lineDeriv ℝ (ψ : E → ℝ) x v = 0 := by
        rw [congr_fun hderiv_eq x, hzero.fderiv]
        rfl
      exact hx h0
    have hξ_mem : MemLp (fun x => lineDeriv ℝ (ψ : E → ℝ) x v) ⊤ ν :=
      memLp_top_of_continuous_hasCompactSupport hfin hderiv_cont hderiv_supp
    let ξ_lp : Lp ℝ ∞ ν := hξ_mem.toLp (fun x => lineDeriv ℝ (ψ : E → ℝ) x v)
    have hlhs_tend : Tendsto
        (fun k => ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v * W1p.value (wk (φ k)) x ∂ν)
        atTop (𝓝 (∫ x, lineDeriv ℝ (ψ : E → ℝ) x v * v_lim x ∂ν)) := by
      have hdual_tend : Tendsto
          (fun k => MeasureTheory.Lp.toDual ℝ ν ∞ 1 ξ_lp (W1p.value (wk (φ k))))
          atTop (𝓝 (MeasureTheory.Lp.toDual ℝ ν ∞ 1 ξ_lp v_lim)) :=
        (MeasureTheory.Lp.toDual ℝ ν ∞ 1 ξ_lp).continuous.tendsto v_lim |>.comp
          (hval_lp_tend.comp hφ.tendsto_atTop)
      have hfn1 : (fun k => MeasureTheory.Lp.toDual ℝ ν ∞ 1 ξ_lp (W1p.value (wk (φ k)))) =
          fun k => ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v * W1p.value (wk (φ k)) x ∂ν := by
        ext k
        rw [MeasureTheory.Lp.toDual_apply]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hξ_mem] with x hx
        rw [hx]
      have hfn2 : MeasureTheory.Lp.toDual ℝ ν ∞ 1 ξ_lp v_lim =
          ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v * v_lim x ∂ν := by
        rw [MeasureTheory.Lp.toDual_apply]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hξ_mem] with x hx
        rw [hx]
      rw [hfn1, hfn2] at hdual_tend
      exact hdual_tend
    have hint_finset : ∀ (s : Finset (Fin d)) (F : Fin d → E → ℝ),
        (∀ j ∈ s, Integrable (F j) ν) → Integrable (fun x => ∑ j ∈ s, F j x) ν := by
      intro s F
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a s ha ih =>
        intro hF
        have h1 := hF a (Finset.mem_insert_self a s)
        have h2 := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
        have heq : (fun x => ∑ j ∈ insert a s, F j x) = F a + fun x => ∑ j ∈ s, F j x := by
          ext x
          simp [Finset.sum_insert ha]
        rw [heq]
        exact h1.add h2
    have hint_sum : ∀ (s : Finset (Fin d)) (F : Fin d → E → ℝ),
        (∀ j ∈ s, Integrable (F j) ν) →
        (∑ j ∈ s, ∫ x, F j x ∂ν) = ∫ x, ∑ j ∈ s, F j x ∂ν := by
      intro s F
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | @insert a s ha ih =>
        intro hF
        rw [Finset.sum_insert ha, ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]
        have hadd : Integrable (fun x => ∑ j ∈ s, F j x) ν :=
          hint_finset s F fun j hj => hF j (Finset.mem_insert_of_mem hj)
        rw [← integral_add (hF a (Finset.mem_insert_self a s)) hadd]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [Finset.sum_insert ha]
    have hrhs_tend : Tendsto
        (fun k => -∫ x, (ψ : E → ℝ) x * inner ℝ (W1p.gradient (wk (φ k)) x) v ∂ν)
        atTop (𝓝 (-∫ x, (ψ : E → ℝ) x * inner ℝ (G x) v ∂ν)) := by
      refine Tendsto.neg ?_
      have hcoord_tend : ∀ j : Fin d, Tendsto
          (fun k => ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x ∂ν)
          atTop (𝓝 (∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x ∂ν)) := by
        intro j
        let η : E → ℝ := fun x => (ψ : E → ℝ) x * inner ℝ (b j) v
        have hη_cont : Continuous η := ψ.continuous.mul continuous_const
        have hη_supp : HasCompactSupport η := ψ.hasCompactSupport.mul_right
        have hη_mem : MemLp η ⊤ ν :=
          memLp_top_of_continuous_hasCompactSupport hfin hη_cont hη_supp
        let Λ : StrongDual ℝ (Lp ℝ 1 ν) :=
          MeasureTheory.Lp.toDual ℝ ν ∞ 1 (hη_mem.toLp η)
        have hweak_eval : Tendsto (fun k => Λ (gCoord (φ k) j)) atTop (𝓝 (Λ (G_coord j))) :=
          ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (Lp ℝ 1 ν)) Λ).tendsto
            (toWeakSpace ℝ (Lp ℝ 1 ν) (G_coord j))).comp (hlim_coord j j.isLt)
        have hfn1 : (fun k => Λ (gCoord (φ k) j)) =
            fun k => ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x ∂ν := by
          ext k
          rw [MeasureTheory.Lp.toDual_apply]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hη_mem] with x hx
          rw [hx]
        have hfn2 : Λ (G_coord j) =
            ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x ∂ν := by
          rw [MeasureTheory.Lp.toDual_apply]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hη_mem] with x hx
          rw [hx]
        rw [hfn1, hfn2] at hweak_eval
        exact hweak_eval
      have hsum_tend : Tendsto
          (fun k => ∑ j : Fin d,
            ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x ∂ν)
          atTop (𝓝 (∑ j : Fin d,
            ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x ∂ν)) := by
        have hsum_s : ∀ s : Finset (Fin d), Tendsto
            (fun k => ∑ j ∈ s,
              ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x ∂ν)
            atTop (𝓝 (∑ j ∈ s,
              ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x ∂ν)) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp
          | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hcoord_tend a).add ih
        exact hsum_s Finset.univ
      have hfn1 : (fun k => ∑ j : Fin d,
            ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x ∂ν) =
          fun k => ∫ x, (ψ : E → ℝ) x * inner ℝ (W1p.gradient (wk (φ k)) x) v ∂ν := by
        ext k
        have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            Integrable (fun x => ((ψ : E → ℝ) x * inner ℝ (b j) v) * gCoord (φ k) j x) ν := by
          intro j _
          have hη_mem : MemLp (fun x => (ψ : E → ℝ) x * inner ℝ (b j) v) ⊤ ν :=
            memLp_top_of_continuous_hasCompactSupport hfin
              (ψ.continuous.mul continuous_const) ψ.hasCompactSupport.mul_right
          exact hη_mem.integrable_mul (Lp.memLp (gCoord (φ k) j))
        rw [hint_sum Finset.univ _ hint_j]
        refine integral_congr_ae ?_
        have hae_all : ∀ᵐ x ∂ν, ∀ j : Fin d,
            gCoord (φ k) j x = inner ℝ (b j) (W1p.gradient (wk (φ k)) x) :=
          ae_all_iff.mpr fun j =>
            ContinuousLinearMap.coeFn_compLp (innerSL ℝ (b j)) (W1p.gradient (wk (φ k)))
        filter_upwards [hae_all] with x hx
        have hexpand : inner ℝ (W1p.gradient (wk (φ k)) x) v =
            ∑ j : Fin d, inner ℝ (b j) (W1p.gradient (wk (φ k)) x) * inner ℝ (b j) v := by
          conv_lhs => rw [← b.sum_repr' (W1p.gradient (wk (φ k)) x)]
          simp only [sum_inner, real_inner_smul_left]
        rw [hexpand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx j]
        ring
      have hfn2 : (∑ j : Fin d,
            ∫ x, ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x ∂ν) =
          ∫ x, (ψ : E → ℝ) x * inner ℝ (G x) v ∂ν := by
        have hint_j : ∀ j ∈ (Finset.univ : Finset (Fin d)),
            Integrable (fun x => ((ψ : E → ℝ) x * inner ℝ (b j) v) * G_coord j x) ν := by
          intro j _
          have hη_mem : MemLp (fun x => (ψ : E → ℝ) x * inner ℝ (b j) v) ⊤ ν :=
            memLp_top_of_continuous_hasCompactSupport hfin
              (ψ.continuous.mul continuous_const) ψ.hasCompactSupport.mul_right
          exact hη_mem.integrable_mul (Lp.memLp (G_coord j))
        rw [hint_sum Finset.univ _ hint_j]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hG_mem] with x hx
        have hexpand : inner ℝ (G x) v =
            ∑ j : Fin d, G_coord j x * inner ℝ (b j) v := by
          rw [hx]
          simp only [G_fn, sum_inner, real_inner_smul_left]
        rw [hexpand, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hfn1, hfn2] at hsum_tend
      exact hsum_tend
    have heq_k : ∀ k : ℕ,
        (∫ x, lineDeriv ℝ (ψ : E → ℝ) x v * W1p.value (wk (φ k)) x ∂ν) =
          -∫ x, (ψ : E → ℝ) x * inner ℝ (W1p.gradient (wk (φ k)) x) v ∂ν := by
      intro k
      have hwk_line := (W1p.hasWeakFDerivOn (wk (φ k))).hasWeakLineDerivOn v
      have hint_eq := hwk_line.integral_lineDeriv_smul_eq_neg_integral_smul ψ
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := mu) ψ v,
        ← TauCeti.setIntegral_smul_eq_integral_smul (μ := mu) ψ] at hint_eq
      simpa [ν, smul_eq_mul, innerSL_apply_apply, real_inner_comm] using hint_eq
    exact tendsto_nhds_unique (hlhs_tend.congr fun k => heq_k k) hrhs_tend
  exact ⟨W1p.mk v_lim G hweak, W1p.value_mk v_lim G hweak⟩

/-- **Sobolev and `L^∞` regularity inheritance for general locally Lipschitz Nemytskii operators
(`1 ≤ p < ∞`, `mu Omega ≠ ⊤`).** If `u : Fin r → W1p mu Omega p` is `L^∞`-bounded on `Omega`
(`‖featureVector u x‖ ≤ R` almost everywhere) and `g : EuclideanSpace ℝ (Fin r) → ℝ` is any
locally Lipschitz function (including piecewise linear activations such as ReLU or leaky ReLU),
then `x ↦ g (featureVector u x)` defines an element `w ∈ W1p mu Omega p` whose value also lies in
`L^∞(Omega)` (`MemLp (W1p.value w) ⊤ (mu.restrict Omega)`). -/
theorem exists_comp_of_locallyLipschitz {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    (hfin : mu (Omega : Set E) ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : LocallyLipschitz g)
    (u : Fin r → W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖featureVector u x‖ ≤ R) :
    ∃ w : W1p mu Omega p,
      (W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x)) ∧
      MemLp (W1p.value w) ⊤ (mu.restrict Omega) := by
  let Z := EuclideanSpace ℝ (Fin r)
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) := isFiniteMeasure_restrict.2 hfin
  obtain ⟨M, hM_lip⟩ := locallyLipschitz_lipschitzOnWith_closedBall hg R
  obtain ⟨g_tilde, hg_tilde_lip, hg_tilde_eq⟩ := hM_lip.extend_real
  let φ : ℕ → ContDiffBump (0 : Z) := ContDiffBump.shrinking zero_lt_one
  let gk : ℕ → Z → ℝ := fun n =>
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_tilde
  have hgk_smooth : ∀ n : ℕ, ContDiff ℝ 1 (gk n) := fun n =>
    (φ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ n).contDiff_normed hg_tilde_lip.continuous.locallyIntegrable
  have hgk_fderiv_bound : ∀ (n : ℕ) (z : Z), ‖fderiv ℝ (gk n) z‖₊ ≤ M := fun n z =>
    norm_fderiv_normed_convolution_le hg_tilde_lip (φ n) z
  have hunif : TendstoUniformly gk g_tilde atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) hg_tilde_lip.uniformContinuous
  have happrox : ∀ n : ℕ, ∃ wn : W1p mu Omega p,
      (W1p.value wn =ᵐ[mu.restrict Omega] fun x => gk n (featureVector u x)) ∧
      (W1p.gradient wn =ᵐ[mu.restrict Omega]
        fun x => (InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ (gk n) (featureVector u x)).comp (featureFDeriv u x))) ∧
      ‖W1p.gradient wn‖ ≤ (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i)‖ := fun n =>
    exists_comp_of_contDiff_of_lipschitzWith hp (hgk_smooth n) (hgk_fderiv_bound n) u (Or.inl hfin)
  choose wk hwk_val hwk_grad hwk_gnorm using happrox
  have hg_eq_ae : (fun x => g_tilde (featureVector u x)) =ᵐ[mu.restrict Omega]
      fun x => g (featureVector u x) := by
    filter_upwards [hbound] with x hx
    exact (hg_tilde_eq (mem_closedBall_zero_iff.mpr hx)).symm
  have hmeas_g : AEStronglyMeasurable (fun x => g (featureVector u x)) (mu.restrict Omega) :=
    (hg_tilde_lip.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_featureVector u)).congr hg_eq_ae
  have hmem_val : MemLp (fun x => g (featureVector u x)) p (mu.restrict Omega) := by
    have hsum : MemLp (fun x => |g_tilde 0| + (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x|) p
        (mu.restrict Omega) :=
      (memLp_const |g_tilde 0|).add ((memLp_finset_sum_real Finset.univ _ fun i _ =>
        (Lp.memLp (W1p.value (u i))).norm).const_mul (M : ℝ))
    refine hsum.mono' hmeas_g ?_
    filter_upwards [hbound] with x hx
    have hx_eq : g (featureVector u x) = g_tilde (featureVector u x) :=
      hg_tilde_eq (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs, hx_eq]
    calc
      |g_tilde (featureVector u x)|
        ≤ |g_tilde (featureVector u x) - g_tilde 0| + |g_tilde 0| := by
          simpa using abs_sub_le (g_tilde (featureVector u x)) (g_tilde 0) 0
      _ = |g_tilde 0| + dist (g_tilde (featureVector u x)) (g_tilde 0) := by
        rw [Real.dist_eq, add_comm]
      _ ≤ |g_tilde 0| + (M : ℝ) * dist (featureVector u x) 0 := by
        gcongr
        exact hg_tilde_lip.dist_le_mul _ _
      _ = |g_tilde 0| + (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
      _ ≤ |g_tilde 0| + (M : ℝ) * ∑ i : Fin r, |W1p.value (u i) x| := by
        gcongr
        exact norm_featureVector_le_sum u x
  have hmem_top : MemLp (fun x => g (featureVector u x)) ⊤ (mu.restrict Omega) := by
    refine memLp_top_of_bound hmeas_g (|g_tilde 0| + (M : ℝ) * R) ?_
    filter_upwards [hbound] with x hx
    have hx_eq : g (featureVector u x) = g_tilde (featureVector u x) :=
      hg_tilde_eq (mem_closedBall_zero_iff.mpr hx)
    rw [Real.norm_eq_abs, hx_eq]
    calc
      |g_tilde (featureVector u x)|
        ≤ |g_tilde (featureVector u x) - g_tilde 0| + |g_tilde 0| := by
          simpa using abs_sub_le (g_tilde (featureVector u x)) (g_tilde 0) 0
      _ = |g_tilde 0| + dist (g_tilde (featureVector u x)) (g_tilde 0) := by
        rw [Real.dist_eq, add_comm]
      _ ≤ |g_tilde 0| + (M : ℝ) * dist (featureVector u x) 0 := by
        gcongr
        exact hg_tilde_lip.dist_le_mul _ _
      _ = |g_tilde 0| + (M : ℝ) * ‖featureVector u x‖ := by rw [dist_zero_right]
      _ ≤ |g_tilde 0| + (M : ℝ) * R := by gcongr
  let v_lim : Lp ℝ p (mu.restrict Omega) := hmem_val.toLp (fun x => g (featureVector u x))
  have hval_lp_tend : Tendsto (fun n => W1p.value (wk n)) atTop (𝓝 v_lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧
        (eLpNorm (fun _ : E => δ) p (mu.restrict Omega)).toReal < ε := by
      let C1 : ℝ := (eLpNorm (fun _ : E => (1 : ℝ)) p (mu.restrict Omega)).toReal
      have hC1_nonneg : 0 ≤ C1 := ENNReal.toReal_nonneg
      refine ⟨ε / (C1 + 1), by positivity, ?_⟩
      have hconst_eq : (fun _ : E => ε / (C1 + 1)) =
          (ε / (C1 + 1)) • fun _ : E => (1 : ℝ) := by
        ext x
        simp
      rw [hconst_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (by positivity), ENNReal.toReal_ofReal (by positivity)]
      change (ε / (C1 + 1)) * C1 < ε
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendstoUniformly_iff.mp hunif δ hδ_pos)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Lp.norm_def]
    have hae_sub : (fun x => (W1p.value (wk n) - v_lim) x)
        =ᵐ[mu.restrict Omega] fun x => gk n (featureVector u x) - g (featureVector u x) := by
      filter_upwards [Lp.coeFn_sub (W1p.value (wk n)) v_lim, hwk_val n,
        MemLp.coeFn_toLp hmem_val] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, hx2, hx3]
    rw [eLpNorm_congr_ae hae_sub]
    have hmeas_sub : AEStronglyMeasurable
        (fun x => gk n (featureVector u x) - g (featureVector u x)) (mu.restrict Omega) :=
      ((hgk_smooth n).continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_featureVector u)).sub hmeas_g
    have hle_ae : ∀ᵐ x ∂mu.restrict Omega,
        ‖gk n (featureVector u x) - g (featureVector u x)‖ ≤ ‖(fun _ : E => δ) x‖ := by
      filter_upwards [hg_eq_ae] with x hx
      rw [← hx, Real.norm_eq_abs, ← Real.dist_eq, Real.norm_of_nonneg hδ_pos.le]
      exact le_of_lt (by simpa [dist_comm] using hN n hn (featureVector u x))
    have help_le : eLpNorm (fun x => gk n (featureVector u x) - g (featureVector u x)) p
        (mu.restrict Omega) ≤ eLpNorm (fun _ : E => δ) p (mu.restrict Omega) :=
      eLpNorm_mono_ae hmeas_sub hle_ae
    have hfin_δ : eLpNorm (fun _ : E => δ) p (mu.restrict Omega) ≠ (∞ : ℝ≥0∞) :=
      (memLp_const δ).eLpNorm_ne_top
    exact (ENNReal.toReal_mono hfin_δ help_le).trans_lt hδ_lt
  by_cases hp1 : 1 < p
  · have hwk_bdd : IsBounded (range wk) := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hval_lp_tend 1 zero_lt_one
      let B_init : ℝ := ∑ k ∈ Finset.range N₀, ‖W1p.value (wk k)‖
      let C_v : ℝ := max (‖v_lim‖ + 1) B_init
      let C_g : ℝ := (M : ℝ) * ∑ i : Fin r, ‖W1p.gradient (u i)‖
      refine isBounded_iff_forall_norm_le.mpr ⟨C_v + C_g, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hv_le : ‖W1p.value (wk n)‖ ≤ C_v := by
        by_cases hn : N₀ ≤ n
        · have hd : ‖W1p.value (wk n) - v_lim‖ < 1 := by
            simpa [dist_eq_norm] using hN₀ n hn
          calc
            ‖W1p.value (wk n)‖ = ‖(W1p.value (wk n) - v_lim) + v_lim‖ := by
              rw [sub_add_cancel]
            _ ≤ ‖W1p.value (wk n) - v_lim‖ + ‖v_lim‖ := norm_add_le _ _
            _ ≤ 1 + ‖v_lim‖ := by linarith
            _ = ‖v_lim‖ + 1 := add_comm _ _
            _ ≤ C_v := le_max_left _ _
        · push Not at hn
          calc
            ‖W1p.value (wk n)‖ ≤ B_init :=
              Finset.single_le_sum (f := fun k => ‖W1p.value (wk k)‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
            _ ≤ C_v := le_max_right _ _
      calc
        ‖wk n‖ ≤ ‖W1p.value (wk n)‖ + ‖W1p.gradient (wk n)‖ :=
          W1p.norm_le_norm_value_add_norm_gradient (wk n)
        _ ≤ C_v + C_g := add_le_add hv_le (hwk_gnorm n)
    have huc_jet : UniformConvexSpace (Sobolev1JetLp mu Omega p) :=
      MeasureTheory.Lp.uniformConvexSpace hp1 hp
    have huc_w : UniformConvexSpace (W1p mu Omega p) := Submodule.uniformConvexSpace _
    have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p mu Omega p)) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp : IsCompact (closure (toWeakSpace ℝ (W1p mu Omega p) '' range wk)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hsurj hwk_bdd
    obtain ⟨w, φ_sub, hφ_sub, hweak_lim⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := W1p mu Omega p)
        hcomp (fun n => mem_range_self n)
    have hval_eq : W1p.value w = v_lim := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← RCLike.ofReal_eq_zero (K := ℝ)]
      obtain ⟨f, _, hf_eq⟩ := exists_dual_vector'' ℝ (W1p.value w - v_lim)
      rw [← hf_eq, map_sub, sub_eq_zero]
      have h1 : Tendsto (fun k => f (W1p.value (wk (φ_sub k)))) atTop
          (𝓝 (f (W1p.value w))) :=
        ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ (W1p mu Omega p))
          (f.comp W1p.value)).tendsto (toWeakSpace ℝ (W1p mu Omega p) w)).comp hweak_lim
      have h2 : Tendsto (fun k => f (W1p.value (wk (φ_sub k)))) atTop (𝓝 (f v_lim)) :=
        (f.continuous.tendsto v_lim).comp (hval_lp_tend.comp hφ_sub.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hw_ae : W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x) := by
      rw [hval_eq]
      exact MemLp.coeFn_toLp hmem_val
    exact ⟨w, hw_ae, hmem_top.ae_eq hw_ae.symm⟩
  · have hp_one : p = 1 := le_antisymm (not_lt.mp hp1) Fact.out
    rcases hp_one with rfl
    obtain ⟨w, hw_val⟩ := exists_comp_of_locallyLipschitz_one hfin M gk hgk_fderiv_bound
      u wk hwk_grad v_lim hval_lp_tend
    have hw_ae : W1p.value w =ᵐ[mu.restrict Omega] fun x => g (featureVector u x) := by
      rw [hw_val]
      exact MemLp.coeFn_toLp hmem_val
    exact ⟨w, hw_ae, hmem_top.ae_eq hw_ae.symm⟩

end LocallyLipschitzSobolev

end W1p.NemytskiiRegularity

