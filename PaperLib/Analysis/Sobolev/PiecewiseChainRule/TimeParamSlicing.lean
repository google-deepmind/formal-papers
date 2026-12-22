/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.PiecewiseChainRule.LipschitzSobolev
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Space-Parameter Slicing and Weak-Gradient Commutation

Parameter-slicing regularity criteria and Fubini weak-gradient commutation for parameter-dependent
families of Lipschitz and continuously differentiable functions on open and compact subsets of
real normed and finite-dimensional real inner product spaces. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Analysis.Sobolev.timeSpaceCyl`, `PaperLib.Analysis.Sobolev.isBounded_timeSpaceCyl`,
  `PaperLib.Analysis.Sobolev.timeProjL`, `PaperLib.Analysis.Sobolev.spaceProjL`,
  `PaperLib.Analysis.Sobolev.spaceInrL`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_uncurry_withLp`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_timeSpaceCyl`: cylinder `(a, b) × Ω`, coordinate
  maps, and joint Lipschitz lift.
* `PaperLib.Analysis.Sobolev.sliceContinuousMap`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_continuousMap_of_pointwise`,
  `PaperLib.Analysis.Sobolev.norm_sub_smul_le_of_hasDerivWithinAt_continuousMap`,
  `PaperLib.Analysis.Sobolev.hasDerivWithinAt_continuousMap_of_pointwise`,
  `PaperLib.Analysis.Sobolev.contDiffOn_one_continuousMap_of_pointwise`:
  `C¹([a, b], C(X, F))` regularity criterion from pointwise derivatives.
* `PaperLib.Analysis.Sobolev.norm_sub_le_of_hasDerivAt_Ioo`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_sub_of_hasDerivAt_Ioo`,
  `PaperLib.Analysis.Sobolev.norm_value_sub_gradient_sub_top_le_of_hasDerivAt`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_top_of_hasDerivAt`,
  `PaperLib.Analysis.Sobolev.lipschitzOnWith_ofLipschitzOnWith_projIcc`:
  `Lip([a, b], W^{1,∞}(Ω, μ))` regularity criterion.
* `PaperLib.Analysis.Sobolev.ae_fderiv_slice_eq_comp_spaceInrL`,
  `PaperLib.Analysis.Sobolev.absolutelyContinuousOnInterval_paramIntegral`,
  `PaperLib.Analysis.Sobolev.hasWeakFDerivOn_of_hasDerivAt_slice`,
  `PaperLib.Analysis.Sobolev.ae_gradient_ofLipschitzOnWith_eq_of_timeSpaceCyl`,
  `PaperLib.Analysis.Sobolev.gradient_ofLipschitzOnWith_ae_eq_add_intervalIntegral`,
  `PaperLib.Analysis.Sobolev.ae_add_intervalIntegral_eq_spaceFDeriv_timeSpaceCyl`:
  slice Fréchet derivative chain rule and Fubini weak-gradient commutation for arbitrary
  weakly differentiable initial slices.

## References

* L. Ambrosio, *Transport equation and Cauchy problem for BV vector fields*, Invent. Math. 158
  (2004), 227–260, doi:10.1007/s00222-004-0367-2.
* L. Ambrosio and G. Dal Maso, *A general chain rule for distributional derivatives*, Proc. Amer.
  Math. Soc. 108 (1990), 691–702, doi:10.1090/s0002-9939-1990-0969514-3.
* V. I. Burenkov, *Sobolev Spaces on Domains*, Springer, 1998, doi:10.1007/978-3-663-11374-4.
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., AMS, 2017, doi:10.1090/gsm/181.
* L. Tartar, *An Introduction to Sobolev Spaces and Interpolation Spaces*, Springer, 2007,
  doi:10.1007/978-3-540-71483-5.
* W. P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989,
  doi:10.1007/978-1-4612-1015-3.
* Charles Pierre, Guy Vallet, *A mathematical model of marine mucilage, the case of the liga on
  the Basque coast*, arXiv:2301.03476 (2023) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### 1. Space-parameter cylinder and coordinate projections -/

/-- Open space-parameter cylinder `(a, b) × Ω` inside the `ℓ²` product `WithLp 2 (ℝ × E)`. -/
@[expose] public def timeSpaceCyl {E : Type*} [NormedAddCommGroup E] (a b : ℝ) (Ω : Opens E) :
    Opens (WithLp 2 (ℝ × E)) :=
  ⟨{p | (WithLp.ofLp p).1 ∈ Ioo a b ∧ (WithLp.ofLp p).2 ∈ Ω},
    (isOpen_Ioo.prod Ω.isOpen).preimage (WithLp.prod_continuous_ofLp 2 ℝ E)⟩

@[simp] public theorem timeSpaceCyl_coe {E : Type*} [NormedAddCommGroup E] (a b : ℝ)
    (Ω : Opens E) :
    (timeSpaceCyl a b Ω : Set (WithLp 2 (ℝ × E))) =
      {p | (WithLp.ofLp p).1 ∈ Ioo a b ∧ (WithLp.ofLp p).2 ∈ Ω} := rfl

@[simp] public theorem mem_timeSpaceCyl_iff {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {Ω : Opens E} {p : WithLp 2 (ℝ × E)} :
    p ∈ timeSpaceCyl a b Ω ↔ (WithLp.ofLp p).1 ∈ Ioo a b ∧ (WithLp.ofLp p).2 ∈ Ω := Iff.rfl

/-- If `Ω` is bounded in `E`, then `timeSpaceCyl a b Ω` is bounded in `WithLp 2 (ℝ × E)`. -/
public theorem isBounded_timeSpaceCyl {E : Type*} [NormedAddCommGroup E] (a b : ℝ) {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) :
    Bornology.IsBounded (timeSpaceCyl a b Ω : Set (WithLp 2 (ℝ × E))) := by
  obtain ⟨R₁, hR₁⟩ := (Metric.isBounded_Ioo a b).subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hΩ.subset_closedBall 0
  refine isBounded_iff_forall_norm_le.mpr ⟨max R₁ 0 + max R₂ 0, fun p hp ↦ ?_⟩
  have hp1 : ‖p.fst‖ ≤ max R₁ 0 := (mem_closedBall_zero_iff.mp (hR₁ hp.1)).trans (le_max_left _ _)
  have hp2 : ‖p.snd‖ ≤ max R₂ 0 := (mem_closedBall_zero_iff.mp (hR₂ hp.2)).trans (le_max_left _ _)
  have hsq : ‖p‖ ^ 2 ≤ (max R₁ 0 + max R₂ 0) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [norm_nonneg p.fst, norm_nonneg p.snd, le_max_right R₁ 0, le_max_right R₂ 0]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (le_max_right R₁ 0) (le_max_right R₂ 0))).2

/-- Continuous linear parameter projection `p ↦ (WithLp.ofLp p).1` on `WithLp 2 (ℝ × E)`. -/
@[expose] public def timeProjL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ E

@[simp] public theorem timeProjL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : WithLp 2 (ℝ × E)) : timeProjL E p = (WithLp.ofLp p).1 := rfl

/-- The operator norm of `PaperLib.Analysis.Sobolev.timeProjL E` is at most `1`. -/
public theorem norm_timeProjL_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖timeProjL E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
  simpa only [one_mul, timeProjL, WithLp.fstL_apply] using WithLp.norm_fst_le ℝ p

/-- Continuous linear spatial projection `p ↦ (WithLp.ofLp p).2` on `WithLp 2 (ℝ × E)`. -/
@[expose] public def spaceProjL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    WithLp 2 (ℝ × E) →L[ℝ] E :=
  WithLp.sndL 2 ℝ ℝ E

@[simp] public theorem spaceProjL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : WithLp 2 (ℝ × E)) : spaceProjL E p = (WithLp.ofLp p).2 := rfl

/-- The operator norm of `PaperLib.Analysis.Sobolev.spaceProjL E` is at most `1`. -/
public theorem norm_spaceProjL_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖spaceProjL E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
  simpa only [one_mul, spaceProjL, WithLp.sndL_apply] using WithLp.norm_snd_le ℝ p

/-- Continuous linear spatial injection `x ↦ WithLp.toLp 2 (0, x)` into `WithLp 2 (ℝ × E)`. -/
@[expose] public def spaceInrL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] WithLp 2 (ℝ × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ ℝ E)

@[simp] public theorem spaceInrL_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : spaceInrL E x = WithLp.toLp 2 ((0 : ℝ), x) := rfl

/-- The operator norm of `PaperLib.Analysis.Sobolev.spaceInrL E` is at most `1`. -/
public theorem norm_spaceInrL_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖spaceInrL E‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : ℝ), x))
  rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, sq (0 : ℝ), mul_zero, zero_add] at hsq
  rw [one_mul, spaceInrL_apply, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

/-- Joint Lipschitz lift to `WithLp 2 (ℝ × E)` on a product set `sT × sE`. -/
public theorem lipschitzOnWith_uncurry_withLp {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] {Kt Kx : ℝ≥0} {sT : Set ℝ} {sE : Set E} {u : ℝ → E → F}
    (hlip : ∀ t ∈ sT, ∀ s ∈ sT, ∀ x ∈ sE, ∀ y ∈ sE,
      dist (u t x) (u s y) ≤ Kt * dist t s + Kx * dist x y) :
    LipschitzOnWith (Kt + Kx) (fun p : WithLp 2 (ℝ × E) ↦ u (WithLp.ofLp p).1 (WithLp.ofLp p).2)
      {p : WithLp 2 (ℝ × E) | (WithLp.ofLp p).1 ∈ sT ∧ (WithLp.ofLp p).2 ∈ sE} := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  have hd1 : dist (WithLp.ofLp p).1 (WithLp.ofLp q).1 ≤ dist p q := by
    rw [dist_eq_norm, dist_eq_norm]; exact WithLp.norm_fst_le ℝ (p - q)
  have hd2 : dist (WithLp.ofLp p).2 (WithLp.ofLp q).2 ≤ dist p q := by
    rw [dist_eq_norm, dist_eq_norm]; exact WithLp.norm_snd_le ℝ (p - q)
  calc dist (u (WithLp.ofLp p).1 (WithLp.ofLp p).2) (u (WithLp.ofLp q).1 (WithLp.ofLp q).2)
      ≤ Kt * dist (WithLp.ofLp p).1 (WithLp.ofLp q).1 +
          Kx * dist (WithLp.ofLp p).2 (WithLp.ofLp q).2 := hlip _ hp.1 _ hq.1 _ hp.2 _ hq.2
    _ ≤ Kt * dist p q + Kx * dist p q := by gcongr
    _ = ↑(Kt + Kx) * dist p q := by push_cast; ring

/-- Joint Lipschitz lift to `timeSpaceCyl a b Ω` from separate parameter-and-space bounds. -/
public theorem lipschitzOnWith_timeSpaceCyl {E F : Type*} [NormedAddCommGroup E]
    [PseudoMetricSpace F] {a b : ℝ} {Ω : Opens E} {sE : Set E} (hΩs : (Ω : Set E) ⊆ sE)
    {Kt Kx : ℝ≥0} {u : ℝ → E → F}
    (hlip : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x ∈ sE, ∀ y ∈ sE,
      dist (u t x) (u s y) ≤ Kt * dist t s + Kx * dist x y) :
    LipschitzOnWith (Kt + Kx) (fun p : WithLp 2 (ℝ × E) ↦ u (WithLp.ofLp p).1 (WithLp.ofLp p).2)
      (timeSpaceCyl a b Ω) :=
  (lipschitzOnWith_uncurry_withLp hlip).mono fun _ hp ↦ ⟨Ioo_subset_Icc_self hp.1, hΩs hp.2⟩

/-! ### 2. `C¹([a, b], C(X, F))` regularity criterion on compact spaces -/

/-- Packages `u : ℝ → X → F` with continuous spatial slices into `ℝ → C(X, F)`. -/
@[expose] public def sliceContinuousMap {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    (u : ℝ → X → F) (hu : ∀ t, Continuous (u t)) (t : ℝ) : C(X, F) := ⟨u t, hu t⟩

@[simp] public theorem sliceContinuousMap_apply {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] (u : ℝ → X → F) (hu : ∀ t, Continuous (u t)) (t : ℝ) (x : X) :
    sliceContinuousMap u hu t x = u t x := rfl

/-- Uniform pointwise Lipschitz control in `t ∈ s` over `x : X` gives `LipschitzOnWith` in
`C(X, F)`. -/
public theorem lipschitzOnWith_continuousMap_of_pointwise {X F : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup F] {Lv : ℝ≥0} {s : Set ℝ} {V : ℝ → C(X, F)}
    (hlip : ∀ t₁ ∈ s, ∀ t₂ ∈ s, ∀ x : X, dist (V t₁ x) (V t₂ x) ≤ Lv * dist t₁ t₂) :
    LipschitzOnWith Lv V s := by
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [dist_eq_norm, ContinuousMap.norm_le (V t₁ - V t₂) (mul_nonneg Lv.coe_nonneg dist_nonneg)]
  exact fun x ↦ by simpa only [sub_apply, ← dist_eq_norm] using hlip t₁ ht₁ t₂ ht₂ x

section ContinuousMapC1

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform quadratic remainder bound `‖U s - U t - (s - t) • V t‖ ≤ Lv * ‖s - t‖ ^ 2` in
`C(X, F)` from pointwise `HasDerivWithinAt` on `[a, b]` with `Lv`-Lipschitz derivative slices. -/
public theorem norm_sub_smul_le_of_hasDerivWithinAt_continuousMap {a b : ℝ} {Lv : ℝ≥0}
    {U V : ℝ → C(X, F)}
    (hderiv : ∀ t ∈ Icc a b, ∀ x : X, HasDerivWithinAt (fun s ↦ U s x) (V t x) (Icc a b) t)
    (hv_lip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x : X, dist (V t₁ x) (V t₂ x) ≤ Lv * dist t₁ t₂)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖U s - U t - (s - t) • V t‖ ≤ Lv * ‖s - t‖ ^ 2 := by
  rw [ContinuousMap.norm_le (U s - U t - (s - t) • V t) (mul_nonneg Lv.coe_nonneg (sq_nonneg _))]
  intro x
  have hsub : uIcc s t ⊆ Icc a b := ordConnected_Icc.uIcc_subset hs ht
  let f : ℝ → F := fun r ↦ U r x - (r - t) • V t x
  have hfd : ∀ τ ∈ uIcc s t, HasDerivWithinAt f (V τ x - V t x) (uIcc s t) τ := fun τ hτ ↦ by
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ (r - t) • V t x) (V t x) (uIcc s t) τ := by
      simpa only [one_smul] using
        (((hasDerivAt_id' τ).sub_const t).smul_const (V t x)).hasDerivWithinAt
    exact ((hderiv τ (hsub hτ) x).mono hsub).sub hlin
  have hb : ∀ τ ∈ uIcc s t, ‖V τ x - V t x‖ ≤ Lv * ‖s - t‖ := fun τ hτ ↦ by
    rw [← dist_eq_norm]
    have hτt : dist τ t ≤ ‖s - t‖ := by
      rw [Real.dist_eq, Real.norm_eq_abs]
      rcases mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    exact (hv_lip τ (hsub hτ) t ht x).trans (mul_le_mul_of_nonneg_left hτt Lv.coe_nonneg)
  have hmvt := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hfd hb
    right_mem_uIcc left_mem_uIcc
  have hfeq : f s - f t = (U s - U t - (s - t) • V t) x := by
    simp only [f, sub_self, zero_smul, sub_zero, sub_apply, smul_apply]
    abel
  rw [← hfeq]
  exact hmvt.trans_eq (by rw [mul_assoc, ← sq])

/-- Pointwise parameter differentiability on `[a, b]` with uniformly Lipschitz derivative slices
implies Banach-valued differentiability `HasDerivWithinAt U (V t) (Icc a b) t` in `C(X, F)`. -/
public theorem hasDerivWithinAt_continuousMap_of_pointwise {a b : ℝ} {Lv : ℝ≥0}
    {U V : ℝ → C(X, F)}
    (hderiv : ∀ t ∈ Icc a b, ∀ x : X, HasDerivWithinAt (fun s ↦ U s x) (V t x) (Icc a b) t)
    (hv_lip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x : X, dist (V t₁ x) (V t₂ x) ≤ Lv * dist t₁ t₂)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt U (V t) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ ↦ ‖s - t‖ ^ 2) ?_ ?_
  · refine Asymptotics.isBigO_iff.mpr ⟨Lv, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [Real.norm_eq_abs, sq_abs, abs_pow] using
      norm_sub_smul_le_of_hasDerivWithinAt_continuousMap hderiv hv_lip hs ht
  · refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hc)] with s hs
    have hst : ‖s - t‖ ≤ c := le_of_lt (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hs)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hst (norm_nonneg (s - t))

/-- **`C¹([a, b], C(X, F))` regularity criterion.** Pointwise differentiability on `[a, b]`
(`a < b`) with uniformly Lipschitz derivative slices gives `ContDiffOn ℝ 1 U (Icc a b)`. -/
public theorem contDiffOn_one_continuousMap_of_pointwise {a b : ℝ} (hab : a < b) {Lv : ℝ≥0}
    {U V : ℝ → C(X, F)}
    (hderiv : ∀ t ∈ Icc a b, ∀ x : X, HasDerivWithinAt (fun s ↦ U s x) (V t x) (Icc a b) t)
    (hv_lip : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ∀ x : X, dist (V t₁ x) (V t₂ x) ≤ Lv * dist t₁ t₂) :
    ContDiffOn ℝ 1 U (Icc a b) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc hab)]
  refine ⟨by simp, fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V t), ?_, fun t ht ↦
    (hasDerivWithinAt_continuousMap_of_pointwise hderiv hv_lip ht).hasFDerivWithinAt⟩
  rw [contDiffOn_zero]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ C(X, F)
    (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
    (lipschitzOnWith_continuousMap_of_pointwise hv_lip).continuousOn

end ContinuousMapC1

/-! ### 3. Pointwise and Lipschitz difference bounds from parameter derivatives -/

/-- Mean-value pointwise bound `‖u t x - u s x‖ ≤ Mv * dist t s` for `s, t ∈ [a, b]`. -/
public theorem norm_sub_le_of_hasDerivAt_Ioo {E : Type*} {a b : ℝ} {Mv : ℝ≥0} {sE : Set E}
    {u v : ℝ → E → ℝ} (hu_cont : ∀ x ∈ sE, ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ sE, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv_bound : ∀ t ∈ Ioo a b, ∀ x ∈ sE, ‖v t x‖ ≤ Mv)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {x : E} (hx : x ∈ sE) :
    ‖u t x - u s x‖ ≤ Mv * dist t s := by
  have haux : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p < q →
      ‖u q x - u p x‖ ≤ Mv * dist q p := fun {p q} hp hq hpq ↦ by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ u τ x) (fun τ ↦ v τ x) hpq
      ((hu_cont x hx).mono (Icc_subset_Icc hp.1 hq.2))
      (fun τ hτ ↦ hderiv τ ⟨hp.1.trans_lt hτ.1, hτ.2.trans_le hq.2⟩ x hx)
    have hqp : 0 < q - p := sub_pos.mpr hpq
    rw [((eq_div_iff hqp.ne').mp hslope).symm, norm_mul, Real.norm_of_nonneg hqp.le,
      Real.dist_eq, abs_of_pos hqp]
    exact mul_le_mul_of_nonneg_right
      (hv_bound c ⟨hp.1.trans_lt hc.1, hc.2.trans_le hq.2⟩ x hx) hqp.le
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact haux hs ht hst
  · simp
  · rw [norm_sub_rev, dist_comm]; exact haux ht hs hts

/-- Mean-value spatial Lipschitz bound for `x ↦ u t x - u s x` with constant
`Lv * Real.toNNReal (dist t s)` when each `v τ` (`τ ∈ (a, b)`) is `Lv`-Lipschitz on `sE`. -/
public theorem lipschitzOnWith_sub_of_hasDerivAt_Ioo {E : Type*} [PseudoMetricSpace E] {a b : ℝ}
    {Lv : ℝ≥0} {sE : Set E} {u v : ℝ → E → ℝ}
    (hu_cont : ∀ x ∈ sE, ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ sE, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv_lip : ∀ t ∈ Ioo a b, LipschitzOnWith Lv (v t) sE)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    LipschitzOnWith (Lv * Real.toNNReal (dist t s)) (fun x ↦ u t x - u s x) sE := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hb := norm_sub_le_of_hasDerivAt_Ioo (sE := univ)
    (u := fun τ (_ : Unit) ↦ u τ x - u τ y) (v := fun τ _ ↦ v τ x - v τ y)
    (Mv := Lv * Real.toNNReal (dist x y)) (fun _ _ ↦ (hu_cont x hx).sub (hu_cont y hy))
    (fun τ hτ _ _ ↦ (hderiv τ hτ x hx).sub (hderiv τ hτ y hy))
    (fun τ hτ _ _ ↦ by
      simpa only [← dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ dist_nonneg] using
        (hv_lip τ hτ).dist_le_mul x hx y hy) hs ht (mem_univ ())
  rw [dist_eq_norm,
    show u t x - u s x - (u t y - u s y) = (u t x - u t y) - (u s x - u s y) by ring]
  exact hb.trans_eq (by simp only [NNReal.coe_mul, Real.coe_toNNReal _ dist_nonneg]; ring)

/-! ### 4. Slice chain rule, AC parameter integrals, and Fubini weak-derivative commutation -/

section SliceAndAC

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- For a Lipschitz map `vCyl` on `timeSpaceCyl a b Ω` representing `(t, x) ↦ v t x`, for a.e.
`t ∈ (a, b)` and `x ∈ Ω`, `fderiv ℝ (v t) x = (fderiv ℝ vCyl p).comp (spaceInrL E)`. -/
public theorem ae_fderiv_slice_eq_comp_spaceInrL {a b : ℝ} {Ω : Opens E} {Kv : ℝ≥0}
    {v : ℝ → E → ℝ}
    (hvCyl_lip : LipschitzOnWith Kv
      (fun p : WithLp 2 (ℝ × E) ↦ v (WithLp.ofLp p).1 (WithLp.ofLp p).2) (timeSpaceCyl a b Ω)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      fderiv ℝ (v t) x = (fderiv ℝ (fun p : WithLp 2 (ℝ × E) ↦
        v (WithLp.ofLp p).1 (WithLp.ofLp p).2) (WithLp.toLp 2 (t, x))).comp (spaceInrL E) := by
  let vCyl : WithLp 2 (ℝ × E) → ℝ := fun p ↦ v (WithLp.ofLp p).1 (WithLp.ofLp p).2
  have hv_loc : LocallyLipschitzOn (timeSpaceCyl a b Ω : Set (WithLp 2 (ℝ × E))) vCyl :=
    fun _ _ ↦ ⟨Kv, timeSpaceCyl a b Ω, self_mem_nhdsWithin, hvCyl_lip⟩
  have hdiff_prod := (WithLp.volume_preserving_toLp ℝ E).quasiMeasurePreserving.ae
    (hv_loc.ae_differentiableAt_of_mem (timeSpaceCyl a b Ω).isOpen)
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hdiff_prod),
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx_mem
  have hinj_eq : (fun y : E ↦ WithLp.toLp 2 ((t, 0) : ℝ × E) + spaceInrL E y) =
      fun y : E ↦ WithLp.toLp 2 (t, y) := by
    ext y : 1; apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).injective; ext <;> simp
  have hslice : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (t, y)) (spaceInrL E) x :=
    hinj_eq ▸ (spaceInrL E).hasFDerivAt.const_add (WithLp.toLp 2 ((t, 0) : ℝ × E))
  exact ((hx ⟨ht_mem, hx_mem⟩).hasFDerivAt.comp x hslice).fderiv

/-- Bochner absolute continuity and a.e. parameter derivative of `t ↦ ∫ s in a..t, g s` on
`[a, b]` for bounded measurable `g : ℝ → F`. -/
public theorem absolutelyContinuousOnInterval_paramIntegral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {a b : ℝ} (hab : a ≤ b)
    {Cg : ℝ≥0} {g : ℝ → F} (hg_meas : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hg_bound : ∀ t ∈ Icc a b, ‖g t‖ ≤ Cg) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, g s) a b ∧ (∫ s in a..a, g s) = 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (fun s ↦ ∫ τ in a..s, g τ) (g t) t := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 (Metric.isBounded_Icc a b).measure_lt_top.ne
  have hg_int : IntegrableOn g (Icc a b) := by
    refine (memLp_top_of_bound hg_meas Cg ?_).integrable le_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hg_bound t ht
  obtain ⟨hac, hder⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ ∫ s in a..t, g s) hab hg_int).mpr (fun _ _ ↦ by simp)
  exact ⟨hac, intervalIntegral.integral_same, hder⟩

/-- **Fubini weak-derivative commutation.** Given an initial slice `u a` with weak Fréchet
derivative `Du₀` on bounded open `Ω`, joint continuity of `u` and `v` on `[a, b] × Ω`,
`∂_t u = v` on `(a, b) × Ω`, and bounded jointly measurable slice weak gradients `g s`, each slice
`u t` (`t ∈ [a, b]`) has weak Fréchet derivative `x ↦ Du₀ x + innerSL ℝ (∫ s in a..t, g s x)`. -/
public theorem hasWeakFDerivOn_of_hasDerivAt_slice {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ} {Cg : ℝ≥0}
    {u v : ℝ → E → ℝ} {Du₀ : E → E →L[ℝ] ℝ} {g : ℝ → E → E}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (Ω : Set E)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ (Ω : Set E)))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hinit : HasWeakFDerivOn μ Ω (u a) Du₀)
    (hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Icc a b)).prod (μ.restrict Ω)))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set E), ‖g t x‖ ≤ Cg)
    (hg_weak : ∀ᵐ s ∂volume.restrict (Ioo a b),
      HasWeakFDerivOn μ Ω (v s) (fun x ↦ innerSL ℝ (g s x))) {t : ℝ} (ht : t ∈ Icc a b) :
    HasWeakFDerivOn μ Ω (u t) (fun x ↦ Du₀ x + innerSL ℝ (∫ s in a..t, g s x)) := by
  have : IsFiniteMeasure (μ.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioc a t)) :=
    isFiniteMeasure_restrict.2 (Metric.isBounded_Ioc a t).measure_lt_top.ne
  have hIoc_sub : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae_prod_mem : ∀ᵐ p : ℝ × E ∂(volume.restrict (Ioc a t)).prod (μ.restrict Ω),
      p.1 ∈ Ioc a t ∧ p.2 ∈ (Ω : Set E) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod Ω.isOpen.measurableSet)
  have hg_sub_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Ioc a t)).prod (μ.restrict Ω)) :=
    hg_meas.mono_measure (Measure.prod_mono (Measure.restrict_mono hIoc_sub le_rfl) le_rfl)
  have hg_prod_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a t)).prod (μ.restrict Ω)) := by
    refine (memLp_top_of_bound hg_sub_meas Cg ?_).integrable le_top
    filter_upwards [hae_prod_mem] with p hp using hg_bound p.1 (hIoc_sub hp.1) p.2 hp.2
  have hΦ_int : IntegrableOn (fun x ↦ ∫ s in a..t, g s x) Ω μ := by
    simp only [IntegrableOn, intervalIntegral.integral_of_le ht.1]
    exact hg_prod_int.integral_prod_right
  have hu_slice_loc : LocallyIntegrableOn (u t) Ω μ :=
    (hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩).locallyIntegrableOn Ω.isOpen.measurableSet
  have hu_ftc : ∀ x ∈ (Ω : Set E), u t x = u a x + ∫ s in Ioc a t, v s x := fun x hx ↦ by
    have hux : ContinuousOn (fun s ↦ u s x) (Icc a t) := hu_cont.comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩
    have hvx : ContinuousOn (fun s ↦ v s x) (Icc a t) := hv_cont.comp
      (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hux
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩ x hx) (hvx.intervalIntegrable_of_Icc ht.1)
    rw [← intervalIntegral.integral_of_le ht.1, hftc]; ring
  rw [hasWeakFDerivOn_iff]; intro e; rw [hasWeakLineDerivOn_iff_testFunction]
  have hinit_e := hinit.hasWeakLineDerivOn e
  have hΦe_int : IntegrableOn (fun x ↦ innerSL ℝ (∫ s in a..t, g s x) e) Ω μ :=
    ((innerSL ℝ).flip e).integrable_comp hΦ_int
  have hderiv_loc : LocallyIntegrableOn
      (fun x ↦ (Du₀ x + innerSL ℝ (∫ s in a..t, g s x)) e) Ω μ :=
    hinit_e.locallyIntegrableOn_deriv.add hΦe_int.locallyIntegrableOn
  refine ⟨inferInstance, hu_slice_loc, hderiv_loc, fun φ ↦ ?_⟩
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x e) := by
    rw [show (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x e) = fun x ↦ fderiv ℝ (φ : E → ℝ) x e from
      funext fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    exact (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨Mld, hMld⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hld_cont.continuousOn
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨Mv_K, hMv_K⟩ := (isCompact_Icc.prod φ.hasCompactSupport).exists_bound_of_continuousOn
    (hv_cont.mono (Set.prod_mono (Icc_subset_Icc_right ht.2) φ.tsupport_subset))
  have hld_zero : ∀ x, x ∉ tsupport (φ : E → ℝ) → lineDeriv ℝ (φ : E → ℝ) x e = 0 := fun x hx ↦
    ((notMem_tsupport_iff_eventuallyEq.mp hx).lineDeriv_eq (𝕜 := ℝ) (v := e)).trans (by simp)
  have hprod1_int : Integrable (fun p : ℝ × E ↦ lineDeriv ℝ (φ : E → ℝ) p.2 e * v p.1 p.2)
      ((volume.restrict (Ioc a t)).prod (μ.restrict Ω)) := by
    refine (memLp_top_of_bound ?_ (max (Mld * Mv_K) 0) ?_).integrable le_top
    · rw [Measure.prod_restrict]
      exact ((hld_cont.comp continuous_snd).continuousOn.mul
        (hv_cont.mono (Set.prod_mono hIoc_sub Subset.rfl))).aestronglyMeasurable
        (measurableSet_Ioc.prod Ω.isOpen.measurableSet)
    · filter_upwards [hae_prod_mem] with p hp
      by_cases hsupp : p.2 ∈ tsupport (φ : E → ℝ)
      · rw [norm_mul]
        exact (mul_le_mul (hMld p.2 hsupp) (hMv_K p ⟨Ioc_subset_Icc_self hp.1, hsupp⟩)
          (norm_nonneg _) ((norm_nonneg _).trans (hMld p.2 hsupp))).trans (le_max_left _ _)
      · simp [hld_zero p.2 hsupp]
  have hmeas2 : AEStronglyMeasurable
      (fun p : ℝ × E ↦ (φ : E → ℝ) p.2 * innerSL ℝ (g p.1 p.2) e)
      ((volume.restrict (Ioc a t)).prod (μ.restrict Ω)) :=
    (φ.continuous.comp continuous_snd).aestronglyMeasurable.mul
      (((innerSL ℝ).flip e).continuous.comp_aestronglyMeasurable hg_sub_meas)
  have hprod2_int : Integrable (fun p : ℝ × E ↦ (φ : E → ℝ) p.2 * innerSL ℝ (g p.1 p.2) e)
      ((volume.restrict (Ioc a t)).prod (μ.restrict Ω)) := by
    refine (memLp_top_of_bound hmeas2 (max (Mφ * (Cg * ‖e‖)) 0) ?_).integrable le_top
    filter_upwards [hae_prod_mem] with p hp; rw [norm_mul]
    have hg_le : ‖innerSL ℝ (g p.1 p.2) e‖ ≤ Cg * ‖e‖ := by
      simpa only [innerSL_apply_apply] using (norm_inner_le_norm (g p.1 p.2) e).trans
        (mul_le_mul_of_nonneg_right (hg_bound p.1 (hIoc_sub hp.1) p.2 hp.2) (norm_nonneg e))
    exact (mul_le_mul (hMφ p.2) hg_le (norm_nonneg _)
      ((norm_nonneg _).trans (hMφ p.2))).trans (le_max_left _ _)
  have hinit_ibp : ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x e * u a x ∂μ =
      -∫ x, (φ : E → ℝ) x • Du₀ x e ∂μ := by
    simpa only [smul_eq_mul] using
      (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := μ) (w := u a) φ e).trans
        (hinit_e.integral_lineDeriv_smul_eq_neg_integral_smul φ)
  have hslice_ibp : ∀ᵐ s ∂volume.restrict (Ioc a t),
      ∫ x in (Ω : Set E), lineDeriv ℝ (φ : E → ℝ) x e * v s x ∂μ =
        -∫ x in (Ω : Set E), (φ : E → ℝ) x * innerSL ℝ (g s x) e ∂μ := by
    have hae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc a t),
        HasWeakFDerivOn μ Ω (v s) (fun x ↦ innerSL ℝ (g s x)) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hg_weak,
        (by simp [ae_iff, measure_singleton] : ∀ᵐ s : ℝ, s ≠ t)] with s hs hst hs_Ioc
      exact hs ⟨hs_Ioc.1, (hs_Ioc.2.lt_of_ne hst).trans_le ht.2⟩
    filter_upwards [hae_Ioc] with s hs
    simpa only [smul_eq_mul] using (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := μ) (w := v s) φ e).trans (((hs.hasWeakLineDerivOn e)
        |>.integral_lineDeriv_smul_eq_neg_integral_smul φ).trans (congrArg Neg.neg
          (setIntegral_smul_eq_integral_smul (μ := μ)
            (w := fun x ↦ innerSL ℝ (g s x) e) φ).symm))
  have hlhs : ∫ x, lineDeriv ℝ (φ : E → ℝ) x e • u t x ∂μ =
      (-∫ x, (φ : E → ℝ) x • Du₀ x e ∂μ) +
        ∫ x in (Ω : Set E), (∫ s in Ioc a t, lineDeriv ℝ (φ : E → ℝ) x e * v s x) ∂μ := by
    have hua_int : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x e * u a x) (μ.restrict Ω) := by
      simpa only [smul_eq_mul] using
        (integrable_lineDeriv_smul_of_locallyIntegrableOn hinit_e.locallyIntegrableOn φ e).restrict
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
        rw [smul_eq_mul, hu_ftc x hx, mul_add, ← integral_const_mul],
      integral_add hua_int hprod1_int.integral_prod_right, hinit_ibp]
  have hsecond :
      ∫ x in (Ω : Set E), (∫ s in Ioc a t, lineDeriv ℝ (φ : E → ℝ) x e * v s x) ∂μ =
        -∫ x, (φ : E → ℝ) x • innerSL ℝ (∫ s in a..t, g s x) e ∂μ := by
    rw [← MeasureTheory.integral_prod_symm _ hprod1_int,
      MeasureTheory.integral_prod _ hprod1_int, integral_congr_ae hslice_ibp, integral_neg,
      ← MeasureTheory.integral_prod _ hprod2_int, MeasureTheory.integral_prod_symm _ hprod2_int]
    congr 1; rw [← setIntegral_smul_eq_integral_smul]; refine integral_congr_ae ?_
    filter_upwards [hg_prod_int.prod_left_ae] with x hgx
    dsimp only [Function.uncurry] at hgx
    rw [smul_eq_mul, intervalIntegral.integral_of_le ht.1, integral_const_mul]
    exact congrArg ((φ : E → ℝ) x * ·)
      (ContinuousLinearMap.integral_comp_comm ((innerSL ℝ).flip e) hgx)
  have hsmul_int : ∀ {w : E → ℝ}, LocallyIntegrableOn w Ω μ →
      Integrable (fun x ↦ (φ : E → ℝ) x • w x) μ := fun {w} hw ↦ by
    have hK : IntegrableOn (fun x ↦ (φ : E → ℝ) x • w x) (tsupport (φ : E → ℝ)) μ :=
      (hw.integrableOn_compact_subset φ.tsupport_subset φ.hasCompactSupport).bdd_smul Mφ
        φ.continuous.aestronglyMeasurable (Eventually.of_forall hMφ)
    have hind : (tsupport (φ : E → ℝ)).indicator (fun x ↦ (φ : E → ℝ) x • w x) =
        fun x ↦ (φ : E → ℝ) x • w x := funext fun x ↦ by
      by_cases hx : x ∈ tsupport (φ : E → ℝ)
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    exact hind ▸ (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr hK
  have hInt1 := hsmul_int hinit_e.locallyIntegrableOn_deriv
  have hInt2 := hsmul_int hΦe_int.locallyIntegrableOn
  rw [hlhs, hsecond, ← neg_add, ← integral_add hInt1 hInt2]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [add_apply, smul_add])

end SliceAndAC

/-! ### 5. `W^{1,∞}` Lipschitz curves and Fubini weak-gradient commutation in `W^{1,p}` -/

section SobolevCurves

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma lp_norm_top_le_of_ae_bound {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : Lp F ⊤ μ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hf)).trans_eq (ENNReal.toReal_ofReal hC)

/-- Separate `L^∞` value and weak-gradient increment bounds in `W^{1,∞}(Ω, μ)` for a curve `U`
representing `u t` almost everywhere on `Ω` along `[a, b]`. -/
public theorem norm_value_sub_gradient_sub_top_le_of_hasDerivAt {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ}
    {Mv Lv : ℝ≥0} {u v : ℝ → E → ℝ} {U : ℝ → W1p μ Ω ⊤}
    (hU : ∀ t ∈ Icc a b, W1p.value (U t) =ᵐ[μ.restrict Ω] u t)
    (hu_cont : ∀ x ∈ (Ω : Set E), ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv_bound : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), ‖v t x‖ ≤ Mv)
    (hv_lip : ∀ t ∈ Ioo a b, LipschitzOnWith Lv (v t) Ω)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖W1p.value (U t - U s)‖ ≤ Mv * dist t s ∧ ‖W1p.gradient (U t - U s)‖ ≤ Lv * dist t s := by
  have hval_diff : W1p.value (U t - U s) =ᵐ[μ.restrict Ω] fun x ↦ u t x - u s x := by
    filter_upwards [W1p.value_sub_ae (U t) (U s), hU t ht, hU s hs] with x hsub hxt hxs
    simpa only [Pi.sub_apply, hxt, hxs] using hsub
  have hval_norm : ‖W1p.value (U t - U s)‖ ≤ Mv * dist t s := by
    refine lp_norm_top_le_of_ae_bound (mul_nonneg Mv.coe_nonneg dist_nonneg) ?_
    filter_upwards [hval_diff, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact hx ▸ norm_sub_le_of_hasDerivAt_Ioo hu_cont hderiv hv_bound hs ht hxΩ
  have hdiff_lip := lipschitzOnWith_sub_of_hasDerivAt_Ioo hu_cont hderiv hv_lip hs ht
  have hU_eq : U t - U s = W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ hdiff_lip :=
    W1p.ofLipschitzOnWith_eq_of_value_ae_eq hΩ hdiff_lip hval_diff
  refine ⟨hval_norm, hU_eq ▸ (W1p.norm_gradient_ofLipschitzOnWith_top_le hΩ hdiff_lip).trans_eq ?_⟩
  rw [NNReal.coe_mul, Real.coe_toNNReal _ dist_nonneg]

/-- **`Lip([a, b], W^{1,∞}(Ω, μ))` regularity criterion.** Any curve `U : ℝ → W^{1,∞}(Ω, μ)`
representing `u t` a.e. on `Ω` along `[a, b]` is `(Mv + Lv)`-Lipschitz on `[a, b]`. -/
public theorem lipschitzOnWith_top_of_hasDerivAt {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ} {Mv Lv : ℝ≥0} {u v : ℝ → E → ℝ}
    {U : ℝ → W1p μ Ω ⊤} (hU : ∀ t ∈ Icc a b, W1p.value (U t) =ᵐ[μ.restrict Ω] u t)
    (hu_cont : ∀ x ∈ (Ω : Set E), ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv_bound : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), ‖v t x‖ ≤ Mv)
    (hv_lip : ∀ t ∈ Ioo a b, LipschitzOnWith Lv (v t) Ω) :
    LipschitzOnWith (Mv + Lv) U (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
  obtain ⟨hval, hgrad⟩ :=
    norm_value_sub_gradient_sub_top_le_of_hasDerivAt hΩ hU hu_cont hderiv hv_bound hv_lip hs ht
  calc dist (U t) (U s) = ‖U t - U s‖ := dist_eq_norm _ _
    _ ≤ ‖W1p.value (U t - U s)‖ + ‖W1p.gradient (U t - U s)‖ :=
      W1p.norm_le_norm_value_add_norm_gradient _
    _ ≤ Mv * dist t s + Lv * dist t s := add_le_add hval hgrad
    _ = ↑(Mv + Lv) * dist t s := by push_cast; ring

/-- `projIcc`-clamped version of `lipschitzOnWith_top_of_hasDerivAt` for `W1p.ofLipschitzOnWith`. -/
public theorem lipschitzOnWith_ofLipschitzOnWith_projIcc {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ} (hab : a ≤ b)
    {Ku Mv Lv : ℝ≥0} {u v : ℝ → E → ℝ} (hu_lip : ∀ t ∈ Icc a b, LipschitzOnWith Ku (u t) Ω)
    (hu_cont : ∀ x ∈ (Ω : Set E), ContinuousOn (fun t ↦ u t x) (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv_bound : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set E), ‖v t x‖ ≤ Mv)
    (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith Lv (v t) Ω) :
    LipschitzOnWith (Mv + Lv) (fun t ↦ W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ
      (hu_lip (projIcc a b hab t) (projIcc a b hab t).property)) (Icc a b) := by
  refine lipschitzOnWith_top_of_hasDerivAt hΩ (fun t ht ↦ ?_) hu_cont hderiv
    (fun t ht ↦ hv_bound t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hv_lip t (Ioo_subset_Icc_self ht))
  simpa only [projIcc_of_mem hab ht] using
    W1p.value_ofLipschitzOnWith_ae (μ := μ) (Ω := Ω) (p := ⊤) hΩ (hu_lip t ht)

/-- Bridges an a.e. spatial Fréchet derivative formula on `timeSpaceCyl a b Ω` (`μ = volume`) to
the slice weak-gradient hypothesis along `t ∈ (a, b)`. -/
public theorem ae_gradient_ofLipschitzOnWith_eq_of_timeSpaceCyl {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ} {Kv Kv' : ℝ≥0}
    {v : ℝ → E → ℝ} {g : ℝ → E → E} (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith Kv (v t) Ω)
    (hvCyl_lip : LipschitzOnWith Kv'
      (fun q : WithLp 2 (ℝ × E) ↦ v (WithLp.ofLp q).1 (WithLp.ofLp q).2) (timeSpaceCyl a b Ω))
    (hg_cyl : ∀ᵐ q ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (timeSpaceCyl a b Ω),
      g (WithLp.ofLp q).1 (WithLp.ofLp q).2 = (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (fun r : WithLp 2 (ℝ × E) ↦ v (WithLp.ofLp r).1 (WithLp.ofLp r).2) q).comp
          (spaceInrL E))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ht : t ∈ Icc a b,
      W1p.gradient (W1p.ofLipschitzOnWith (μ := volume) (Ω := Ω) (p := p) hΩ (hv_lip t ht))
        =ᵐ[(volume : Measure E).restrict Ω] g t := by
  have hg_iter := Measure.ae_ae_of_ae_prod ((WithLp.volume_preserving_toLp ℝ E)
    |>.quasiMeasurePreserving.ae ((ae_restrict_iff'
      (timeSpaceCyl a b Ω).isOpen.measurableSet).mp hg_cyl))
  filter_upwards [ae_fderiv_slice_eq_comp_spaceInrL hvCyl_lip,
    ae_restrict_of_ae hg_iter, ae_restrict_mem measurableSet_Ioo] with t hfd hgt ht_Ioo ht
  filter_upwards [W1p.gradient_ofLipschitzOnWith_ae (μ := volume) (Ω := Ω) (p := p) hΩ
    (hv_lip t ht), hfd, ae_restrict_of_ae hgt, ae_restrict_mem Ω.isOpen.measurableSet]
    with x hgrad hx_fd hx_g hx_Ω
  exact hgrad.trans (hx_fd ▸ (hx_g ⟨ht_Ioo, hx_Ω⟩).symm)

/-- **Fubini weak-gradient commutation in `W^{1,p}(Ω, μ)` (`1 ≤ p ≤ ∞`).** Under `∂_t u = v` on
`(a, b) × Ω` and `∇(v s) =ᵐ g s`, each `u t` (`t ∈ [a, b]`) has weak gradient
`x ↦ ∇(u a)(x) + ∫ s in a..t, g s x`. -/
public theorem gradient_ofLipschitzOnWith_ae_eq_add_intervalIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {a b : ℝ} {Ku Kv Cg : ℝ≥0} {u v : ℝ → E → ℝ} {g : ℝ → E → E}
    (hu_lip : ∀ t ∈ Icc a b, LipschitzOnWith Ku (u t) Ω)
    (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith Kv (v t) Ω)
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (Ω : Set E)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ (Ω : Set E)))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Icc a b)).prod (μ.restrict Ω)))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set E), ‖g t x‖ ≤ Cg)
    (hg_weak : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ hs : s ∈ Icc a b,
      W1p.gradient (W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ (hv_lip s hs))
        =ᵐ[μ.restrict Ω] g s) {t : ℝ} (ht : t ∈ Icc a b) :
    W1p.gradient (W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ (hu_lip t ht))
      =ᵐ[μ.restrict Ω] fun x ↦
        W1p.gradient (W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
          (hu_lip a ⟨le_rfl, ht.1.trans ht.2⟩)) x + ∫ s in a..t, g s x := by
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  let Ua := W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ (hu_lip a ha)
  have hinit : HasWeakFDerivOn μ Ω (u a) (fun x ↦ innerSL ℝ (W1p.gradient Ua x)) :=
    (W1p.hasWeakFDerivOn Ua).congr_ae (W1p.value_ofLipschitzOnWith_ae hΩ (hu_lip a ha))
  have hg_weak_fderiv : ∀ᵐ s ∂volume.restrict (Ioo a b),
      HasWeakFDerivOn μ Ω (v s) (fun x ↦ innerSL ℝ (g s x)) := by
    filter_upwards [hg_weak, ae_restrict_mem measurableSet_Ioo] with s hs hs_Ioo
    have hs_Icc : s ∈ Icc a b := Ioo_subset_Icc_self hs_Ioo
    refine ((W1p.hasWeakFDerivOn (W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ
      (hv_lip s hs_Icc))).congr_ae (W1p.value_ofLipschitzOnWith_ae hΩ
        (hv_lip s hs_Icc))).congr_ae_deriv ?_
    filter_upwards [hs hs_Icc] with x hx; rw [hx]
  have hu_weak := hasWeakFDerivOn_of_hasDerivAt_slice hΩ hu_cont hv_cont
    hderiv hinit hg_meas hg_bound hg_weak_fderiv ht
  have hUt_weak := (W1p.hasWeakFDerivOn (W1p.ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
    (hu_lip t ht))).congr_ae (W1p.value_ofLipschitzOnWith_ae hΩ (hu_lip t ht))
  filter_upwards [hUt_weak.ae_eq hu_weak] with x hx
  exact (InnerProductSpace.toDual ℝ E).injective (hx.trans (map_add (innerSL ℝ) _ _).symm)

/-- **Cylinder identification (`μ = volume`).** On `timeSpaceCyl a b Ω`,
`p ↦ (toDual ℝ E).symm (fderiv ℝ (u a) p.2) + ∫ s in a..p.1, g s p.2` equals
`(toDual ℝ E).symm ((fderiv ℝ uCyl p).comp (spaceInrL E))` almost everywhere. -/
public theorem ae_add_intervalIntegral_eq_spaceFDeriv_timeSpaceCyl
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) {a b : ℝ} {Ku Kv Ku' Cg : ℝ≥0}
    {u v : ℝ → E → ℝ} {g : ℝ → E → E}
    (hu_lip : ∀ t ∈ Icc a b, LipschitzOnWith Ku (u t) Ω)
    (hv_lip : ∀ t ∈ Icc a b, LipschitzOnWith Kv (v t) Ω)
    (huCyl_lip : LipschitzOnWith Ku'
      (fun p : WithLp 2 (ℝ × E) ↦ u (WithLp.ofLp p).1 (WithLp.ofLp p).2) (timeSpaceCyl a b Ω))
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ (Ω : Set E)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ (Ω : Set E)))
    (hderiv : ∀ t ∈ Ioo a b, ∀ x ∈ (Ω : Set E), HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hg_meas : AEStronglyMeasurable (Function.uncurry g)
      ((volume.restrict (Icc a b)).prod ((volume : Measure E).restrict Ω)))
    (hg_bound : ∀ t ∈ Icc a b, ∀ x ∈ (Ω : Set E), ‖g t x‖ ≤ Cg)
    (hg_weak : ∀ᵐ s ∂volume.restrict (Ioo a b), ∀ hs : s ∈ Icc a b,
      W1p.gradient (W1p.ofLipschitzOnWith (μ := volume) (Ω := Ω) (p := ⊤) hΩ (hv_lip s hs))
        =ᵐ[(volume : Measure E).restrict Ω] g s) :
    (fun p : WithLp 2 (ℝ × E) ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u a) (WithLp.ofLp p).2) +
        ∫ s in a..(WithLp.ofLp p).1, g s (WithLp.ofLp p).2)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (timeSpaceCyl a b Ω)]
    fun p : WithLp 2 (ℝ × E) ↦ (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ (fun q : WithLp 2 (ℝ × E) ↦ u (WithLp.ofLp q).1 (WithLp.ofLp q).2) p).comp
        (spaceInrL E)) := by
  by_cases hab : a < b
  · have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    let uCyl : WithLp 2 (ℝ × E) → ℝ := fun q ↦ u (WithLp.ofLp q).1 (WithLp.ofLp q).2
    let Ψ : ℝ × E → E := fun q ↦
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ uCyl (WithLp.toLp 2 q)).comp (spaceInrL E))
    let g₀ : ℝ × E → E := hg_meas.mk (Function.uncurry g)
    let hInd : ℝ → (ℝ × E) → E :=
      fun s q ↦ ({r : ℝ | a < r ∧ r ≤ q.1}).indicator (fun r ↦ g₀ (r, q.2)) s
    have hhInd_sm : StronglyMeasurable (Function.uncurry hInd) :=
      (hg_meas.stronglyMeasurable_mk.comp_measurable
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).indicator
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
    let Φ₀ : ℝ × E → E := fun q ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u a) q.2) + ∫ s : ℝ, hInd s q
    have hΦ₀_meas : Measurable Φ₀ :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ (u a)).comp measurable_snd)).add
        hhInd_sm.integral_prod_left.measurable
    have hΨ_meas : Measurable Ψ := ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
      ((ContinuousLinearMap.compL ℝ E (WithLp 2 (ℝ × E)) ℝ).flip (spaceInrL E)).continuous
        |>.measurable.comp ((measurable_fderiv ℝ uCyl).comp
          (WithLp.prod_continuous_toLp 2 ℝ E).measurable))
    have hmk_swap : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        ∀ᵐ s ∂volume.restrict (Icc a b), g s x = g₀ (s, x) := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg_meas.ae_eq_mk)
    have hΦ_eq_Φ₀ : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
        ∀ t ∈ Icc a b,
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u a) x) + (∫ s in a..t, g s x) =
            Φ₀ (t, x) := by
      filter_upwards [hmk_swap] with x hx t ht
      dsimp only [Φ₀]
      congr 1
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hx),
        ← integral_indicator measurableSet_Ioc]; rfl
    have hΦ₀_eq_Ψ_iter : ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ᵐ x ∂(volume : Measure E).restrict Ω, Φ₀ (t, x) = Ψ (t, x) := by
      filter_upwards [ae_fderiv_slice_eq_comp_spaceInrL huCyl_lip,
        ae_restrict_mem measurableSet_Ioo] with t hfd ht_Ioo
      have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self ht_Ioo
      filter_upwards [hΦ_eq_Φ₀,
        gradient_ofLipschitzOnWith_ae_eq_add_intervalIntegral (p := ⊤) hΩ hu_lip hv_lip
          hu_cont hv_cont hderiv hg_meas hg_bound hg_weak ht_Icc,
        W1p.gradient_ofLipschitzOnWith_ae (μ := volume) (Ω := Ω) (p := ⊤) hΩ (hu_lip t ht_Icc),
        W1p.gradient_ofLipschitzOnWith_ae (μ := volume) (Ω := Ω) (p := ⊤) hΩ (hu_lip a ha),
        hfd] with x hxΦ hxg_int hxg_fd hxa_fd hxfd
      rw [← hxΦ t ht_Icc, ← hxa_fd, ← hxg_int, hxg_fd, hxfd]
    have hΦ₀_eq_Ψ_prod :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hΦ₀_meas hΨ_meas)).mpr hΦ₀_eq_Ψ_iter
    have hΦ_eq_Φ₀_prod : ∀ᵐ q ∂(volume.restrict (Ioo a b)).prod ((volume : Measure E).restrict Ω),
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u a) q.2) + (∫ s in a..q.1, g s q.2) =
          Φ₀ q := by
      have hmem : ∀ᵐ q : ℝ × E ∂(volume.restrict (Ioo a b)).prod ((volume : Measure E).restrict Ω),
          q.1 ∈ Ioo a b := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod Ω.isOpen.measurableSet)]
          with q hq using hq.1
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hΦ_eq_Φ₀, hmem] with q hq hq1
      exact hq q.1 (Ioo_subset_Icc_self hq1)
    have hprod_eq : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure E),
        q ∈ Ioo a b ×ˢ (Ω : Set E) →
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (u a) q.2) + (∫ s in a..q.1, g s q.2) =
            Ψ q := by
      rw [← ae_restrict_iff' (measurableSet_Ioo.prod Ω.isOpen.measurableSet),
        ← Measure.prod_restrict]
      filter_upwards [hΦ_eq_Φ₀_prod, hΦ₀_eq_Ψ_prod] with q h1 h2 using h1.trans h2
    rw [EventuallyEq, ae_restrict_iff' (timeSpaceCyl a b Ω).isOpen.measurableSet]
    filter_upwards [(WithLp.volume_preserving_ofLp ℝ E).quasiMeasurePreserving.ae hprod_eq]
      with p hp hpQ
    simpa only [Ψ, WithLp.toLp_ofLp] using hp hpQ
  · have hemp : (timeSpaceCyl a b Ω : Set (WithLp 2 (ℝ × E))) = ∅ := by
      ext p; simp only [timeSpaceCyl_coe, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hp _ ↦ hab (hp.1.trans hp.2)
    rw [hemp, Measure.restrict_empty]
    simp [EventuallyEq, ae_zero]

end SobolevCurves

-- Non-vacuity check: non-constant initial slice `u(t, x) = (1 + t) * x` on `(0, 1) ⊆ ℝ`.
example {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasWeakFDerivOn (volume : Measure ℝ) ⟨Ioo 0 1, isOpen_Ioo⟩
      (fun x : ℝ ↦ (1 + t) * x)
      (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ + innerSL ℝ (∫ _s in (0 : ℝ)..t, (1 : ℝ))) := by
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  have hlip_id : LipschitzOnWith 1 (fun x : ℝ ↦ x) Ω :=
    LipschitzWith.id.lipschitzOnWith (s := (Ω : Set ℝ))
  have hfd_id : ∀ x : ℝ, fderiv ℝ (fun y : ℝ ↦ y) x = ContinuousLinearMap.id ℝ ℝ :=
    fun x ↦ (hasFDerivAt_id x).fderiv
  have hinit : HasWeakFDerivOn (volume : Measure ℝ) Ω (fun x : ℝ ↦ (1 + (0 : ℝ)) * x)
      (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) := by
    have hlip : LipschitzOnWith 1 (fun x : ℝ ↦ (1 + (0 : ℝ)) * x) Ω := by
      simpa only [add_zero, one_mul] using hlip_id
    refine (hlip.hasWeakFDerivOn_fderiv (μ := volume)).1.congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by
      simpa only [add_zero, one_mul] using hfd_id x
  have hg_weak : ∀ᵐ _s ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasWeakFDerivOn (volume : Measure ℝ) Ω (fun x : ℝ ↦ x)
        (fun _ : ℝ ↦ innerSL ℝ (1 : ℝ)) := by
    refine Eventually.of_forall fun _ ↦ ?_
    refine (hlip_id.hasWeakFDerivOn_fderiv (μ := volume)).1.congr_ae_deriv ?_
    exact Eventually.of_forall fun x ↦ by
      rw [hfd_id x]
      ext; simp
  exact hasWeakFDerivOn_of_hasDerivAt_slice (Ω := Ω) (Cg := 1)
    (u := fun s x : ℝ ↦ (1 + s) * x) (v := fun _ x : ℝ ↦ x) (g := fun _ _ : ℝ ↦ (1 : ℝ))
    (Metric.isBounded_Ioo 0 1)
    ((continuous_const.add continuous_fst).mul continuous_snd).continuousOn
    continuous_snd.continuousOn
    (fun s _ x _ ↦ by
      simpa only [one_mul] using ((hasDerivAt_id' s).const_add 1).mul_const x)
    hinit aestronglyMeasurable_const (fun _ _ _ _ ↦ by simp) hg_weak ht

end PaperLib.Analysis.Sobolev

end
