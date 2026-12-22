/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainResolvent

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# `C¹` Embedding into `DomainH10` and Superlevel Comparison

This module lifts compactly supported `C¹` functions on an open subset `Ω : Opens M` of a smooth
boundaryless Riemannian manifold `(M, g)` into the Dirichlet Sobolev space `DomainH10 I Ω`
(`exists_domainH10_of_contMDiff_one`), and proves the superlevel comparison theorem
`ae_le_mul_one_sub_dirichletResolventL2_one` for `C²` subsolutions of `Δ u ≥ λ u` on `{u > 0}`,
under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

section Helpers

/-- Fatou-based helper: if `f k → g` a.e. and `∫ (f k)² → 0`, then `g = 0` a.e. -/
private lemma ae_eq_zero_of_tendsto_integral_sq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_meas : ∀ k, AEMeasurable (f k) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)))
    (hint : ∀ k, Integrable (fun x ↦ f k x ^ 2) μ)
    (hzero : Tendsto (fun k ↦ ∫ x, f k x ^ 2 ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, g x = 0 := by
  have hg_meas : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae atTop hf_meas hlim
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ = 0 := by
    refine le_antisymm ?_ bot_le
    have h1 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ =
        ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (f k x ^ 2)) atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlim] with x hx
      exact ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).continuousAt.tendsto.comp
        hx).liminf_eq.symm
    rw [h1]
    refine (lintegral_liminf_le' fun k ↦ ((hf_meas k).pow_const 2).ennreal_ofReal).trans ?_
    have h2 : (fun k ↦ ∫⁻ x, ENNReal.ofReal (f k x ^ 2) ∂μ) =
        fun k ↦ ENNReal.ofReal (∫ x, f k x ^ 2 ∂μ) := funext fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hint k)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    rw [h2]
    have hlim0 : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, f k x ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hzero
    exact le_of_eq hlim0.liminf_eq
  filter_upwards [(lintegral_eq_zero_iff' ((hg_meas.pow_const 2).ennreal_ofReal)).mp hlint_eq]
    with x hx
  exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (sq_nonneg _))

/-- If nonnegative functions `a n` and `b` satisfy `|a n x - b x| ≤ d n x` with
`∫ (d n)² → 0`, then `∫ (a n)² → ∫ b²`. -/
private lemma tendsto_integral_sq_of_tendsto_diff_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a d : ℕ → α → ℝ} {b : α → ℝ}
    (ha_nn : ∀ n x, 0 ≤ a n x) (hb_nn : ∀ x, 0 ≤ b x) (hd_nn : ∀ n x, 0 ≤ d n x)
    (hdiff : ∀ n x, |a n x - b x| ≤ d n x)
    (hIa : ∀ n, Integrable (fun x ↦ a n x ^ 2) μ)
    (hIb : Integrable (fun x ↦ b x ^ 2) μ)
    (hId : ∀ n, Integrable (fun x ↦ d n x ^ 2) μ)
    (hIcross : ∀ n, Integrable (fun x ↦ 2 * d n x * b x) μ)
    (hlim : Tendsto (fun n ↦ ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, a n x ^ 2 ∂μ) atTop (𝓝 (∫ x, b x ^ 2 ∂μ)) := by
  have hlim_sqrt : Tendsto (fun n ↦ Real.sqrt (∫ x, d n x ^ 2 ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let Cb := ∫ x, b x ^ 2 ∂μ
  have hCb : 0 ≤ Cb := integral_nonneg fun _ ↦ sq_nonneg _
  have htop : Tendsto (fun n ↦ (2 * Real.sqrt Cb + 1) *
      Real.sqrt (∫ x, d n x ^ 2 ∂μ) + 2 * ∫ x, d n x ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using (hlim_sqrt.const_mul (2 * Real.sqrt Cb + 1)).add (hlim.const_mul 2)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htop) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hIa n) hIb]
  have hle_abs : |∫ x, (a n x ^ 2 - b x ^ 2) ∂μ| ≤
      ∫ x, (d n x ^ 2 + 2 * d n x * b x) ∂μ := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono ((hIa n).sub hIb).abs ((hId n).add (hIcross n)) fun x ↦ ?_)
    have hfac : |a n x ^ 2 - b x ^ 2| = |a n x - b x| * (a n x + b x) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (ha_nn n x) (hb_nn x)), mul_comm]
    have hsum : a n x + b x ≤ d n x + 2 * b x := by
      have h1 := (le_abs_self (a n x - b x)).trans (hdiff n x)
      linarith
    rw [hfac]
    nlinarith [hdiff n x, ha_nn n x, hb_nn x, hd_nn n x]
  have hcross_le : ∫ x, 2 * d n x * b x ∂μ ≤
      (2 * Real.sqrt Cb + 1) * Real.sqrt (∫ x, d n x ^ 2 ∂μ) + ∫ x, d n x ^ 2 ∂μ := by
    set r := Real.sqrt (∫ x, d n x ^ 2 ∂μ)
    by_cases hr : r = 0
    · have h0 : ∫ x, d n x ^ 2 ∂μ = 0 := by
        have := congrArg (· ^ 2) hr
        rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), zero_pow two_ne_zero] at this
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hId n)).mp h0
      have hzero : ∫ x, 2 * d n x * b x ∂μ = 0 := by
        rw [← integral_zero (α := α) (G := ℝ) (μ := μ)]
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        simp [sq_eq_zero_iff.mp hx]
      rw [hzero, hr, h0]; simp
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      let c := Real.sqrt Cb + 1 / 2
      have hc : 0 < c := by positivity
      have hle1 : ∫ x, 2 * d n x * b x ∂μ ≤
          (c / r) * ∫ x, d n x ^ 2 ∂μ + (r / c) * ∫ x, b x ^ 2 ∂μ := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hId n).const_mul (c / r)) (hIb.const_mul (r / c))]
        refine integral_mono (hIcross n)
          (((hId n).const_mul (c / r)).add (hIb.const_mul (r / c))) fun x ↦ ?_
        have hsq : 0 ≤ (Real.sqrt (c / r) * d n x - Real.sqrt (r / c) * b x) ^ 2 := sq_nonneg _
        have hs1 : Real.sqrt (c / r) ^ 2 = c / r := Real.sq_sqrt (by positivity)
        have hs2 : Real.sqrt (r / c) ^ 2 = r / c := Real.sq_sqrt (by positivity)
        have hsprod : Real.sqrt (c / r) * Real.sqrt (r / c) = 1 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : (c / r) * (r / c) = 1 := by field_simp [hr_pos.ne', hc.ne']
          rw [this, Real.sqrt_one]
        have hexp : (Real.sqrt (c / r) * d n x - Real.sqrt (r / c) * b x) ^ 2 =
            (c / r) * d n x ^ 2 + (r / c) * b x ^ 2 - 2 * d n x * b x := by
          calc (Real.sqrt (c / r) * d n x - Real.sqrt (r / c) * b x) ^ 2
              = Real.sqrt (c / r) ^ 2 * d n x ^ 2 + Real.sqrt (r / c) ^ 2 * b x ^ 2 -
                  2 * (Real.sqrt (c / r) * Real.sqrt (r / c)) * d n x * b x := by ring
            _ = (c / r) * d n x ^ 2 + (r / c) * b x ^ 2 - 2 * d n x * b x := by
                  rw [hs1, hs2, hsprod, mul_one]
        linarith
      have hrsq : ∫ x, d n x ^ 2 ∂μ = r ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
      have h1 : (c / r) * ∫ x, d n x ^ 2 ∂μ = c * r := by
        rw [hrsq]; field_simp [hr_pos.ne']
      have h2 : (r / c) * Cb ≤ Real.sqrt Cb * r := by
        calc (r / c) * Cb = r * (Real.sqrt Cb * Real.sqrt Cb) / c := by
              rw [Real.mul_self_sqrt hCb]; ring
          _ ≤ r * (Real.sqrt Cb * c) / c := by
              gcongr
              dsimp [c]; linarith
          _ = Real.sqrt Cb * r := by field_simp [hc.ne']
      have hnn : 0 ≤ ∫ x, d n x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      dsimp [c] at h1
      linarith
  rw [integral_add (hId n) (hIcross n)] at hle_abs
  have hN' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
  linarith

private lemma bddAbove_range_of_hasCompactSupport {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hcs : HasCompactSupport f) (hc : Continuous f) : BddAbove (range f) := by
  obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ tsupport f
  · exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC x hx)).trans
      (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx]; exact le_max_right _ _

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun n ↦ ∑ i ∈ insert a t, f i n) = fun n ↦ f a n + ∑ i ∈ t, f i n :=
      funext fun n ↦ Finset.sum_insert ha
    rw [h1]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sq_add_le_two_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma mgradient_eq_zero_of_eventuallyEq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hev : f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ)) : mgradient I f x = 0 :=
  mgradient_eq_zero_iff.mpr (hev.mvfderiv_eq.trans (mvfderiv_const (I := I) (0 : ℝ)))

end Helpers

/-! ### Section 1: `C¹` Embedding into `DomainH10` -/

section SuperlevelComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [I.Boundaryless] in
private lemma integrable_mul_smoothCompact' {Ω : Opens M} (u v : DomainSmoothCompact I Ω) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ u x * v x) (riemannianVolume I M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (u.continuous.mul v.continuous).integrable_of_hasCompactSupport
    u.hasCompactSupport.mul_right

omit [T2Space M] [I.Boundaryless] in
private lemma integrable_inner_grad_smoothCompact' {Ω : Opens M} (u v : DomainSmoothCompact I Ω) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ ⟪mgradient I (u : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
      (riemannianVolume I M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
    (v.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
    (u.hasCompactSupport.inner_mgradient (I := I) (mgradient I (v : M → ℝ)))

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hasCompactSupport_norm_sq_mgradient {f : M → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ‖mgradient I f x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hfc.inner_mgradient (I := I) (mgradient I f)

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hasCompactSupport_norm_mgradient {f : M → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ ‖mgradient I f x‖) :=
  (hasCompactSupport_norm_sq_mgradient I hfc).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ hx ↦ subset_closure fun h0 ↦ hx (sq_eq_zero_iff.mp h0))
      (isClosed_tsupport _))

omit [T2Space M] [I.Boundaryless] in
private lemma integrable_norm_sq_mgradient {f : M → ℝ}
    (hf : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); ContMDiff I 𝓘(ℝ) 1 f)
    (hfc : HasCompactSupport f) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2) (riemannianVolume I M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (continuous_norm_sq_mgradient hf).integrable_of_hasCompactSupport
    (hasCompactSupport_norm_sq_mgradient I hfc)

omit [T2Space M] [I.Boundaryless] in
private lemma integrable_sq_of_continuous_hasCompactSupport {f : M → ℝ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ f x ^ 2) (riemannianVolume I M) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (hfc.pow 2).integrable_of_hasCompactSupport
    (hfs.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_sub_apply {f g : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable I 𝓘(ℝ) g) (x : M) :
    mgradient I (f - g) x = mgradient I f x - mgradient I g x := by
  rw [sub_eq_add_neg, mgradient_add hf hg.neg, Pi.add_apply, mgradient_neg, sub_eq_add_neg]

omit [T2Space M] [I.Boundaryless] in
private lemma exists_subseq_ae_tendsto_of_tendsto_domainH10' {Ω : Opens M}
    {v : ℕ → DomainSmoothCompact I Ω}
    {w : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); DomainH10 I Ω}
    (hv : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k)) atTop (𝓝 w)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      Tendsto (fun i ↦ v (ns i) x) atTop (𝓝 (DomainH10.toLpRestrict I Ω w x)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hLp := (DomainH10.toLpRestrict I Ω).continuous.continuousAt.tendsto.comp hv
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ∀ i,
      DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (v (ns i))) x = v (ns i) x :=
    ae_all_iff.mpr fun i ↦ DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (v (ns i))
  refine ⟨ns, hmono, ?_⟩
  filter_upwards [hns, hcoe] with x hx hxeq
  exact hx.congr hxeq

/-- Single-chart `H¹` approximation of a compactly supported `C¹` function inside an open chart
neighborhood where the Riemannian gradient is bounded by the coordinate derivative. -/
private lemma exists_seq_smoothCompact_approx_chart {Ω : Opens M} (p : M) (V : Set M)
    (hV_open : IsOpen V) (hV_sub : V ⊆ (extChartAt I p).source)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hgrad_le : ∀ y ∈ V, ∀ h : M → ℝ,
      DifferentiableAt ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y) →
      ‖mgradient I h y‖ ≤ C * ‖fderiv ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y)‖)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    (hfV : tsupport f ⊆ V ∩ (Ω : Set M)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∃ u : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) := by
  classical
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  set φ := extChartAt I p
  let w : E → ℝ := fun y ↦ if y ∈ φ.target then f (φ.symm y) else 0
  have hKf_sub_src : tsupport f ⊆ φ.source := fun x hx ↦ hV_sub (hfV hx).1
  have hKf_comp : IsCompact (φ '' tsupport f) :=
    hfc.isCompact.image_of_continuousOn ((continuousOn_extChartAt (I := I) p).mono hKf_sub_src)
  have hKf_sub_tgt : φ '' tsupport f ⊆ φ.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact φ.map_source (hKf_sub_src hx)
  have hw_zero_off : ∀ y, y ∉ φ '' tsupport f → w y = 0 := fun y hy ↦ by
    dsimp [w]
    split_ifs with hyt
    · refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ⟨φ.symm y, hmem, φ.right_inv hyt⟩
    · rfl
  have htsupp_w : tsupport w ⊆ φ '' tsupport f :=
    closure_minimal (fun y hy ↦ by by_contra h; exact hy (hw_zero_off y h)) hKf_comp.isClosed
  have hw_supp : HasCompactSupport w :=
    hKf_comp.of_isClosed_subset (isClosed_tsupport w) htsupp_w
  have hw_c1 : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyt : y ∈ φ.target
    · have hev : w =ᶠ[𝓝 y] (f ∘ φ.symm) :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target (I := I) p).mem_nhds hyt) fun z hz ↦ by
          have hz' : z ∈ φ.target := hz
          simp only [w, hz', ↓reduceIte, Function.comp_apply]
      have hsymm_c1 : ContMDiffAt 𝓘(ℝ, E) I 1 φ.symm y :=
        (contMDiffOn_extChartAt_symm (I := I) p).contMDiffAt
          ((isOpen_extChartAt_target (I := I) p).mem_nhds hyt)
      have hcomp := (hf.contMDiffAt (x := φ.symm y)).comp y hsymm_c1
      exact (contMDiffAt_iff_contDiffAt.mp hcomp).congr_of_eventuallyEq hev
    · have hyn : y ∉ φ '' tsupport f := fun h ↦ hyt (hKf_sub_tgt h)
      have hev : w =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hKf_comp.isClosed.isOpen_compl.mem_nhds hyn)
          fun z hz ↦ hw_zero_off z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let U : Set E := φ.target ∩ φ.symm ⁻¹' (V ∩ (Ω : Set M))
  have hU_open : IsOpen U :=
    (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) p) (hV_open.inter Ω.isOpen)
  have hwU : tsupport w ⊆ U := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := htsupp_w hy
    have hxs := hKf_sub_src hx
    exact ⟨φ.map_source hxs, by rw [mem_preimage, φ.left_inv hxs]; exact hfV hx⟩
  obtain ⟨g, K, hK_comp, hKU, hg, hlim⟩ :=
    hw_c1.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hw_supp hU_open hwU
  have htrans : ∀ n : ℕ, ∃ u : DomainSmoothCompact I Ω,
      tsupport (u : M → ℝ) ⊆ φ.symm '' K ∧
      ∀ y ∈ φ.target, u (φ.symm y) = g n y := fun n ↦ by
    have hgn_supp : HasCompactSupport (g n) :=
      hK_comp.of_isClosed_subset (isClosed_tsupport _) (hg n).2
    have hgn_tgt : tsupport (g n) ⊆ φ.target := (hg n).2.trans (hKU.trans inter_subset_left)
    obtain ⟨u, hu_sm, hu_cs, hu_ts, hu_eq⟩ :=
      exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := p) (hg n).1 hgn_supp hgn_tgt
    have hu_subK : tsupport u ⊆ φ.symm '' K := hu_ts.trans (image_mono (hg n).2)
    have hu_subΩ : tsupport u ⊆ (Ω : Set M) := fun x hx ↦ by
      obtain ⟨y, hyK, rfl⟩ := hu_subK hx
      exact (hKU hyK).2.2
    let uMap : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨u, hu_sm⟩
    refine ⟨DomainSmoothCompact.mk uMap hu_cs hu_subΩ, ?_, ?_⟩
    · rw [DomainSmoothCompact.coe_mk]
      exact hu_subK
    · intro y hy
      rw [congrFun (DomainSmoothCompact.coe_mk uMap hu_cs hu_subΩ) (φ.symm y)]
      exact hu_eq y hy
  choose u hu_ts hu_eq using htrans
  let L : Set M := φ.symm '' K ∪ tsupport f
  have hL_comp : IsCompact L :=
    (hK_comp.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) p).mono (hKU.trans inter_subset_left))).union
      hfc.isCompact
  have hL_subV : L ⊆ V := by
    rintro x (⟨y, hyK, rfl⟩ | hxf)
    · exact (hKU hyK).2.1
    · exact (hfV hxf).1
  have hμL : riemannianVolume I M L < ⊤ := hL_comp.measure_lt_top
  have hlim0 : Tendsto (fun n ↦ ⨆ y : E, ‖g n y - w y‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hlim 0 (by simp)) (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    have hbd : ∀ y : E, ‖g n y - w y‖ ≤ ε / 2 := fun y ↦ by
      have h1 := (hN n hn y).le
      rw [dist_eq_norm, norm_sub_rev] at h1
      have h2 : ‖g n y - w y‖ = ‖iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y‖ := by
        rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := (0 : Fin 0 → E)) (f := g n),
          ← iteratedFDeriv_zero_apply (𝕜 := ℝ) (m := (0 : Fin 0 → E)) (f := w), ← sub_apply]
        have hle1 : ‖(iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y) 0‖ ≤
            ‖iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y‖ := by
          simpa using ContinuousMultilinearMap.le_opNorm
            (iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y) 0
        have hle2 : ‖iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y‖ ≤
            ‖(iteratedFDeriv ℝ 0 (g n) y - iteratedFDeriv ℝ 0 w y) 0‖ :=
          ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
            have hm : m = 0 := Subsingleton.elim m 0
            simp [hm]
        exact le_antisymm hle1 hle2
      rwa [h2]
    exact (ciSup_le hbd).trans_lt (half_lt_self hε)
  have hlim1 : Tendsto (fun n ↦ ⨆ y : E, ‖fderiv ℝ (g n - w) y‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp (hlim 1 le_rfl) (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
    have hbd : ∀ y : E, ‖fderiv ℝ (g n - w) y‖ ≤ ε / 2 := fun y ↦ by
      have h1 := (hN n hn y).le
      rw [dist_eq_norm, norm_sub_rev] at h1
      have h2 : ‖fderiv ℝ (g n - w) y‖ ≤
          ‖iteratedFDeriv ℝ 1 (g n) y - iteratedFDeriv ℝ 1 w y‖ := by
        rw [show fderiv ℝ (g n - w) y = fderiv ℝ (g n) y - fderiv ℝ w y from
          fderiv_sub (((hg n).1.differentiable (by simp)).differentiableAt)
            ((hw_c1.differentiable one_ne_zero).differentiableAt)]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have happ : (fderiv ℝ (g n) y - fderiv ℝ w y) v =
            (iteratedFDeriv ℝ 1 (g n) y - iteratedFDeriv ℝ 1 w y) (fun _ ↦ v) := by
          simp [iteratedFDeriv_one_apply]
        rw [happ]
        simpa using ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 1 (g n) y - iteratedFDeriv ℝ 1 w y) (fun _ ↦ v)
      exact h2.trans h1
    exact (ciSup_le hbd).trans_lt (half_lt_self hε)
  have hgn_cs : ∀ n, HasCompactSupport (g n) := fun n ↦
    hK_comp.of_isClosed_subset (isClosed_tsupport _) (hg n).2
  refine ⟨u, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using (hlim0.pow 2).mul_const (riemannianVolume I M L).toReal)
    have hint1 : Integrable (fun x ↦ (u n x - f x) ^ 2) (riemannianVolume I M) :=
      integrable_sq_of_continuous_hasCompactSupport I
        ((u n).continuous.sub hf.continuous) ((u n).hasCompactSupport.sub hfc)
    have hzero_off : ∀ x ∉ L, (u n x - f x) ^ 2 = 0 := fun x hx ↦ by
      have h1 : u n x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl (hu_ts n h))
      have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)
      simp [h1, h2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off]
    have hbdd : BddAbove (range fun y : E ↦ ‖g n y - w y‖) :=
      bddAbove_range_of_hasCompactSupport ((hgn_cs n).sub hw_supp).norm
        ((hg n).1.continuous.sub hw_c1.continuous).norm
    have hle : ∫ x in L, (u n x - f x) ^ 2 ∂riemannianVolume I M ≤
        ∫ _ in L, (⨆ y : E, ‖g n y - w y‖) ^ 2 ∂riemannianVolume I M := by
      refine setIntegral_mono_on hint1.integrableOn (integrableOn_const hμL.ne)
        hL_comp.measurableSet fun x hxL ↦ ?_
      have hxs : x ∈ φ.source := hV_sub (hL_subV hxL)
      have hyt : φ x ∈ φ.target := φ.map_source hxs
      have hux : u n x = g n (φ x) := by simpa [φ.left_inv hxs] using hu_eq n (φ x) hyt
      have hfx : f x = w (φ x) := by simp [w, hyt, φ.left_inv hxs]
      rw [hux, hfx, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd (φ x)) 2
    simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using hle
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using ((hlim1.pow 2).const_mul (C ^ 2)).mul_const (riemannianVolume I M L).toReal)
    have hint1 : Integrable (fun x ↦ ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2)
        (riemannianVolume I M) :=
      integrable_norm_sq_mgradient I (((u n).contMDiff.of_le (by simp)).sub hf)
        ((u n).hasCompactSupport.sub hfc)
    have hzero_off : ∀ x ∉ L, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 = 0 := fun x hx ↦ by
      have hev : ((u n : M → ℝ) - f) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (hL_comp.isClosed.isOpen_compl.mem_nhds hx) fun z hz ↦ by
          have h1 : u n z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (Or.inl (hu_ts n h))
          have h2 : f z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (Or.inr h)
          simp [h1, h2]
      simp [mgradient_eq_zero_of_eventuallyEq_zero I hev]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off]
    have hbdd : BddAbove (range fun y : E ↦ ‖fderiv ℝ (g n - w) y‖) :=
      bddAbove_range_of_hasCompactSupport (((hgn_cs n).sub hw_supp).fderiv ℝ).norm
        ((((hg n).1.of_le (by simp)).sub hw_c1).continuous_fderiv one_ne_zero).norm
    have hle : ∫ x in L, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M ≤
        ∫ _ in L, C ^ 2 * (⨆ y : E, ‖fderiv ℝ (g n - w) y‖) ^ 2 ∂riemannianVolume I M := by
      refine setIntegral_mono_on hint1.integrableOn (integrableOn_const hμL.ne)
        hL_comp.measurableSet fun x hxL ↦ ?_
      have hxV : x ∈ V := hL_subV hxL
      have hxs : x ∈ φ.source := hV_sub hxV
      have hyt : φ x ∈ φ.target := φ.map_source hxs
      have hev : (((u n : M → ℝ) - f) ∘ φ.symm) =ᶠ[𝓝 (φ x)] (g n - w) :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target (I := I) p).mem_nhds hyt)
          fun y hy ↦ by
            have hy' : y ∈ φ.target := hy
            simp only [Function.comp_apply, Pi.sub_apply, hu_eq n y hy', w, hy', ↓reduceIte]
      have hdiff : DifferentiableAt ℝ (g n - w) (φ x) :=
        (((hg n).1.differentiable (by simp)).sub
          (hw_c1.differentiable one_ne_zero)).differentiableAt
      have hdiff' : DifferentiableAt ℝ (((u n : M → ℝ) - f) ∘ φ.symm) (φ x) :=
        hdiff.congr_of_eventuallyEq hev
      have hgrad := hgrad_le x hxV ((u n : M → ℝ) - f) hdiff'
      rw [hev.fderiv_eq] at hgrad
      have hle1 : ‖mgradient I ((u n : M → ℝ) - f) x‖ ≤ C * ⨆ y : E, ‖fderiv ℝ (g n - w) y‖ :=
        hgrad.trans (mul_le_mul_of_nonneg_left (le_ciSup hbdd (φ x)) hC0)
      calc ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2
          ≤ (C * ⨆ y : E, ‖fderiv ℝ (g n - w) y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle1 2
        _ = C ^ 2 * (⨆ y : E, ‖fderiv ℝ (g n - w) y‖) ^ 2 := mul_pow _ _ _
    simpa [setIntegral_const, smul_eq_mul, mul_comm, Measure.real] using hle

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] in
/-- Local metric bound: around each point `p`, `‖∇ h‖` is controlled on a chart neighborhood `V`
by a constant times the coordinate Fréchet derivative norm. -/
private lemma exists_open_grad_bound (p : M) :
    ∃ (V : Set M) (C : ℝ),
      IsOpen V ∧ p ∈ V ∧ V ⊆ (extChartAt I p).source ∧ 0 ≤ C ∧
      ∀ y ∈ V, ∀ h : M → ℝ,
        DifferentiableAt ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y) →
        ‖mgradient I h y‖ ≤ C * ‖fderiv ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y)‖ := by
  have hev := eventually_norm_mgradient_le_mul_norm_fderiv_comp_extChartAt_symm (I := I) p
    (r := 2) one_lt_two
  have hev' := hev.and
    ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source (I := I) p))
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := eventually_nhds_iff.mp hev'
  let e := trivializationAt E (TangentSpace I) p
  refine ⟨V, 2 * ‖e.continuousLinearMapAt ℝ p‖, hV_open, hpV, fun y hy ↦ (hV_sub y hy).2,
    by positivity, fun y hy h hd ↦ ?_⟩
  have h1 := (hV_sub y hy).1 h hd
  have h2 : ‖(fderiv ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y)).comp
      (e.continuousLinearMapAt ℝ p)‖ ≤
      ‖fderiv ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p y)‖ *
        ‖e.continuousLinearMapAt ℝ p‖ := ContinuousLinearMap.opNorm_comp_le _ _
  linarith only [h1, h2]

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_finset_sum {ι : Type*} (s : Finset ι) {g : ι → M → ℝ}
    (hg : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      ∀ i ∈ s, ContMDiff I 𝓘(ℝ) 1 (g i)) (x : M) :
    mgradient I (∑ i ∈ s, g i) x = ∑ i ∈ s, mgradient I (g i) x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hda : MDifferentiable I 𝓘(ℝ) (g a) :=
      (hg a (Finset.mem_cons_self a t)).mdifferentiable one_ne_zero
    have hdt : MDifferentiable I 𝓘(ℝ) (∑ i ∈ t, g i) := by
      have heq : (∑ i ∈ t, g i) = fun y ↦ ∑ i ∈ t, g i y := by ext y; simp
      rw [heq]
      exact (ContMDiff.sum fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)).mdifferentiable one_ne_zero
    rw [mgradient_add hda hdt, Pi.add_apply, ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

/-- Global `H¹` smooth approximation of a compactly supported `C¹` function `f` with
`tsupport f ⊆ Ω`. -/
private lemma exists_seq_smoothCompact_approx {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    (hfΩ : tsupport f ⊆ (Ω : Set M)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∃ u : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose V C hV_open hpV hV_sub hC0 hgrad_le using fun p : M ↦ exists_open_grad_bound I p
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hV_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hpV x⟩
  have hfin := ρ.toPartitionOfUnity.locallyFinite_tsupport.finite_nonempty_inter_compact hfc
  set s := hfin.toFinset
  have hsum_f : ∀ x, f x = ∑ i ∈ s, ρ i x * f x := fun x ↦ by
    by_cases hx : f x = 0
    · simp [hx]
    · have hs : ρ.finsupport x ⊆ s := fun i hi ↦
        hfin.mem_toFinset.mpr ⟨x, subset_tsupport (ρ i) (by
          simpa [SmoothPartitionOfUnity.mem_finsupport, Function.mem_support] using hi),
          subset_tsupport f hx⟩
      rw [← Finset.sum_mul, ρ.sum_finsupport' x (mem_univ x) hs, one_mul]
  have hchart : ∀ i : M, ∃ u : ℕ → DomainSmoothCompact I Ω,
      Tendsto (fun n ↦ ∫ x, (u n x - ρ i x * f x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - fun y ↦ ρ i y * f y) x‖ ^ 2
        ∂riemannianVolume I M) atTop (𝓝 0) := fun i ↦
    exists_seq_smoothCompact_approx_chart I i (V i) (hV_open i) (hV_sub i) (C i) (hC0 i)
      (hgrad_le i) (((ρ i).contMDiff.of_le (by simp)).mul hf)
      (hfc.mul_left) (fun x hx ↦
        ⟨hρ i (tsupport_mul_subset_left (f := fun y ↦ ρ i y) (g := f) hx),
          hfΩ (tsupport_mul_subset_right (f := fun y ↦ ρ i y) (g := f) hx)⟩)
  choose ui hui0 hui1 using hchart
  let u : ℕ → DomainSmoothCompact I Ω := fun n ↦ ∑ i ∈ s, ui i n
  have hu_apply : ∀ n x, u n x = ∑ i ∈ s, ui i n x := fun n x ↦ by
    change (∑ i ∈ s, ui i n) x = ∑ i ∈ s, ui i n x
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih => simp [Finset.sum_cons, ih]
  let K : ℝ := (s.card : ℝ)
  refine ⟨u, ?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ K * ∑ i ∈ s, ∫ x, (ui i n x - ρ i x * f x) ^ 2 ∂riemannianVolume I M)
        atTop (𝓝 0) by
          simpa using (tendsto_finset_sum_zero s fun i _ ↦ hui0 i).const_mul K)
    have hintL : Integrable (fun x ↦ (u n x - f x) ^ 2) (riemannianVolume I M) :=
      integrable_sq_of_continuous_hasCompactSupport I
        ((u n).continuous.sub hf.continuous) ((u n).hasCompactSupport.sub hfc)
    have hintR : ∀ i ∈ s, Integrable (fun x ↦ (ui i n x - ρ i x * f x) ^ 2)
        (riemannianVolume I M) := fun i _ ↦
      integrable_sq_of_continuous_hasCompactSupport I
        ((ui i n).continuous.sub ((ρ i).contMDiff.continuous.mul hf.continuous))
        ((ui i n).hasCompactSupport.sub hfc.mul_left)
    rw [← integral_finsetSum s hintR, ← integral_const_mul]
    refine integral_mono hintL ((integrable_finsetSum s hintR).const_mul K) fun x ↦ ?_
    conv_lhs => rw [hu_apply, hsum_f x, ← Finset.sum_sub_distrib]
    exact sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ ui i n x - ρ i x * f x)
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ K * ∑ i ∈ s,
        ∫ x, ‖mgradient I ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) x‖ ^ 2
          ∂riemannianVolume I M) atTop (𝓝 0) by
          simpa using (tendsto_finset_sum_zero s fun i _ ↦ hui1 i).const_mul K)
    have hintL : Integrable (fun x ↦ ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2)
        (riemannianVolume I M) :=
      integrable_norm_sq_mgradient I (((u n).contMDiff.of_le (by simp)).sub hf)
        ((u n).hasCompactSupport.sub hfc)
    have hintR : ∀ i ∈ s, Integrable (fun x ↦
        ‖mgradient I ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) x‖ ^ 2)
        (riemannianVolume I M) := fun i _ ↦
      integrable_norm_sq_mgradient I
        (((ui i n).contMDiff.of_le (by simp)).sub (((ρ i).contMDiff.of_le (by simp)).mul hf))
        ((ui i n).hasCompactSupport.sub hfc.mul_left)
    rw [← integral_finsetSum s hintR, ← integral_const_mul]
    refine integral_mono hintL ((integrable_finsetSum s hintR).const_mul K) fun x ↦ ?_
    have hfun : ((u n : M → ℝ) - f) =
        ∑ i ∈ s, ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) := by
      ext y
      simp only [Pi.sub_apply, Finset.sum_apply, hu_apply]
      conv_lhs => rw [hsum_f y]
      rw [← Finset.sum_sub_distrib]
    have hgrad_sum : mgradient I ((u n : M → ℝ) - f) x =
        ∑ i ∈ s, mgradient I ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) x := by
      rw [hfun]
      exact mgradient_finset_sum I s (fun i _ ↦
        ((ui i n).contMDiff.of_le (by simp)).sub (((ρ i).contMDiff.of_le (by simp)).mul hf)) x
    rw [hgrad_sum]
    have h1 : ‖∑ i ∈ s, mgradient I ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) x‖ ≤
        ∑ i ∈ s, ‖mgradient I ((ui i n : M → ℝ) - fun y ↦ ρ i y * f y) x‖ := norm_sum_le _ _
    dsimp only [K]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_sum_le_card_mul_sum_sq

omit [T2Space M] [I.Boundaryless] in
/-- Helper: an `H¹`-approximating sequence in `DomainSmoothCompact I Ω` is Cauchy in
`DomainH10 I Ω`. -/
private lemma cauchySeq_ofSmoothCompact_of_tendsto_approx {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    {u : ℕ → DomainSmoothCompact I Ω}
    (hL2_lim : Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0))
    (hH1_lim : Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M)
      atTop (𝓝 0)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    CauchySeq (fun n ↦ DomainH10.ofSmoothCompact (u n)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum_lim : Tendsto (fun n ↦
      (∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) +
        ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M) atTop (𝓝 0) := by
    simpa using hL2_lim.add hH1_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_lim) (ε ^ 2 / 4) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  have h1 : ∫ x, (u m - u n) x * (u m - u n) x ∂riemannianVolume I M ≤
      2 * ∫ x, (u m x - f x) ^ 2 ∂riemannianVolume I M +
        2 * ∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M := by
    have hi : ∀ k, Integrable (fun x ↦ (u k x - f x) ^ 2) (riemannianVolume I M) := fun k ↦
      integrable_sq_of_continuous_hasCompactSupport I
        ((u k).continuous.sub hf.continuous) ((u k).hasCompactSupport.sub hfc)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi m).const_mul 2) ((hi n).const_mul 2)]
    refine integral_mono (integrable_mul_smoothCompact' I (u m - u n) (u m - u n))
      (((hi m).const_mul 2).add ((hi n).const_mul 2)) fun x ↦ ?_
    have hsub : (u m - u n) x = (u m x - f x) - (u n x - f x) := by simp
    rw [hsub]
    have h2 := sq_add_le_two_sq (u m x - f x) (-(u n x - f x))
    linarith only [h2]
  have h2 : ∫ x, ⟪mgradient I ((u m - u n : DomainSmoothCompact I Ω) : M → ℝ) x,
        mgradient I ((u m - u n : DomainSmoothCompact I Ω) : M → ℝ) x⟫_ℝ ∂riemannianVolume I M ≤
      2 * ∫ x, ‖mgradient I ((u m : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M +
        2 * ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M := by
    have hi : ∀ k, Integrable (fun x ↦ ‖mgradient I ((u k : M → ℝ) - f) x‖ ^ 2)
        (riemannianVolume I M) := fun k ↦
      integrable_norm_sq_mgradient I (((u k).contMDiff.of_le (by simp)).sub hf)
        ((u k).hasCompactSupport.sub hfc)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi m).const_mul 2) ((hi n).const_mul 2)]
    refine integral_mono (integrable_inner_grad_smoothCompact' I (u m - u n) (u m - u n))
      (((hi m).const_mul 2).add ((hi n).const_mul 2)) fun x ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    have hgd : mgradient I ((u m - u n : DomainSmoothCompact I Ω) : M → ℝ) x =
        mgradient I ((u m : M → ℝ) - f) x - mgradient I ((u n : M → ℝ) - f) x := by
      have hfun : ((u m - u n : DomainSmoothCompact I Ω) : M → ℝ) =
          ((u m : M → ℝ) - f) - ((u n : M → ℝ) - f) := by
        ext y
        have hy : (u m - u n) y = u m y - u n y := by simp
        change (u m - u n) y = (u m y - f y) - (u n y - f y)
        rw [hy]; ring
      have hm1 : MDifferentiable I 𝓘(ℝ) ((u m : M → ℝ) - f) :=
        (((u m).contMDiff.of_le (by simp)).sub hf).mdifferentiable one_ne_zero
      have hn1 : MDifferentiable I 𝓘(ℝ) ((u n : M → ℝ) - f) :=
        (((u n).contMDiff.of_le (by simp)).sub hf).mdifferentiable one_ne_zero
      rw [hfun, mgradient_sub_apply I hm1 hn1]
    rw [hgd]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (sq_add_le_two_sq _ _)
  have hsq_le : ‖DomainH10.ofSmoothCompact (u m - u n)‖ ^ 2 ≤
      2 * ((∫ x, (u m x - f x) ^ 2 ∂riemannianVolume I M) +
            ∫ x, ‖mgradient I ((u m : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M) +
        2 * ((∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) +
            ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M) := by
    rw [DomainH10.norm_ofSmoothCompact_sq]
    linarith only [h1, h2]
  have hm_lt : (∫ x, (u m x - f x) ^ 2 ∂riemannianVolume I M) +
      ∫ x, ‖mgradient I ((u m : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M < ε ^ 2 / 4 := by
    have h := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))] at h
    exact h
  have hn_lt : (∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) +
      ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M < ε ^ 2 / 4 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))] at h
    exact h
  have hlt_sq : ‖DomainH10.ofSmoothCompact (u m - u n)‖ ^ 2 < ε ^ 2 := by
    linarith only [hsq_le, hm_lt, hn_lt]
  nlinarith [norm_nonneg (DomainH10.ofSmoothCompact (u m - u n)), hε]

omit [T2Space M] [I.Boundaryless] in
/-- Helper: passing to the limit in the Dirichlet pairing along an `H¹`-approximating sequence. -/
private lemma dirichletForm_eq_of_tendsto_approx {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    {u : ℕ → DomainSmoothCompact I Ω}
    {w : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); DomainH10 I Ω}
    (hw : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      Tendsto (fun n ↦ DomainH10.ofSmoothCompact (u n)) atTop (𝓝 w))
    (hH1_lim : Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M)
      atTop (𝓝 0)) (v : DomainSmoothCompact I Ω) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    DomainH10.dirichletForm (DomainH10.ofSmoothCompact v) w =
      ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I f x⟫_ℝ ∂riemannianVolume I M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hlimL : Tendsto (fun n ↦ DomainH10.dirichletForm (DomainH10.ofSmoothCompact v)
      (DomainH10.ofSmoothCompact (u n))) atTop
      (𝓝 (DomainH10.dirichletForm (DomainH10.ofSmoothCompact v) w)) :=
    (DomainH10.dirichletForm (DomainH10.ofSmoothCompact v)).continuous.continuousAt.tendsto.comp hw
  have hlimR : Tendsto (fun n ↦ DomainH10.dirichletForm (DomainH10.ofSmoothCompact v)
      (DomainH10.ofSmoothCompact (u n))) atTop
      (𝓝 (∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I f x⟫_ℝ ∂riemannianVolume I M)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Cv : ℝ := ∫ x, ‖mgradient I (v : M → ℝ) x‖ ^ 2 ∂riemannianVolume I M
    have hCv : 0 ≤ Cv := integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hH1_lim) (ε ^ 2 / (4 * (Cv + 1))) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [DomainH10.dirichletForm_ofSmoothCompact, Real.dist_eq]
    have hint1 := integrable_inner_grad_smoothCompact' I v (u n)
    have hint2 : Integrable (fun x ↦ ⟪mgradient I (v : M → ℝ) x, mgradient I f x⟫_ℝ)
        (riemannianVolume I M) :=
      (continuous_inner_mgradient (v.contMDiff.of_le (by simp)) hf
        ).integrable_of_hasCompactSupport (v.hasCompactSupport.inner_mgradient (I := I) _)
    rw [← integral_sub hint1 hint2]
    have hdiff_eq : (fun x ↦ ⟪mgradient I (v : M → ℝ) x, mgradient I (u n : M → ℝ) x⟫_ℝ -
          ⟪mgradient I (v : M → ℝ) x, mgradient I f x⟫_ℝ) =
        fun x ↦ ⟪mgradient I (v : M → ℝ) x, mgradient I ((u n : M → ℝ) - f) x⟫_ℝ := by
      ext x
      rw [← inner_sub_right]
      congr 1
      have hun1 : MDifferentiable I 𝓘(ℝ) (u n : M → ℝ) :=
        ((u n).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
      exact (mgradient_sub_apply I hun1 (hf.mdifferentiable one_ne_zero) x).symm
    rw [hdiff_eq]
    have hcs_int : Integrable (fun x ↦ ‖mgradient I (v : M → ℝ) x‖ *
        ‖mgradient I ((u n : M → ℝ) - f) x‖) (riemannianVolume I M) :=
      ((continuous_norm_mgradient (v.contMDiff.of_le (by simp))).mul
        (continuous_norm_mgradient (((u n).contMDiff.of_le (by simp)).sub hf))
        ).integrable_of_hasCompactSupport (hasCompactSupport_norm_mgradient I
          v.hasCompactSupport).mul_right
    have h1 : |∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I ((u n : M → ℝ) - f) x⟫_ℝ
          ∂riemannianVolume I M| ≤
        ∫ x, ‖mgradient I (v : M → ℝ) x‖ * ‖mgradient I ((u n : M → ℝ) - f) x‖
          ∂riemannianVolume I M := by
      refine (abs_integral_le_integral_abs).trans (integral_mono (hint1.sub hint2 |>.congr
        (Eventually.of_forall fun x ↦ congrFun hdiff_eq x)).abs hcs_int fun x ↦ ?_)
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (mgradient I (v : M → ℝ) x)
        (mgradient I ((u n : M → ℝ) - f) x)
    let t : ℝ := ε / (2 * (Cv + 1))
    have ht : 0 < t := by positivity
    have hI_v : Integrable (fun x ↦ ‖mgradient I (v : M → ℝ) x‖ ^ 2) (riemannianVolume I M) := by
      simpa only [real_inner_self_eq_norm_sq] using integrable_inner_grad_smoothCompact' I v v
    have hI_d : Integrable (fun x ↦ ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2)
        (riemannianVolume I M) :=
      integrable_norm_sq_mgradient I (((u n).contMDiff.of_le (by simp)).sub hf)
        ((u n).hasCompactSupport.sub hfc)
    have h2 : ∫ x, ‖mgradient I (v : M → ℝ) x‖ * ‖mgradient I ((u n : M → ℝ) - f) x‖
          ∂riemannianVolume I M ≤
        t * Cv + (1 / (4 * t)) * ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2
          ∂riemannianVolume I M := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hI_v.const_mul t) (hI_d.const_mul (1 / (4 * t)))]
      refine integral_mono hcs_int ((hI_v.const_mul t).add (hI_d.const_mul (1 / (4 * t))))
        fun x ↦ ?_
      have hsq : 0 ≤ (Real.sqrt t * ‖mgradient I (v : M → ℝ) x‖ -
          (1 / (2 * Real.sqrt t)) * ‖mgradient I ((u n : M → ℝ) - f) x‖) ^ 2 := sq_nonneg _
      have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hkey : t * ‖mgradient I (v : M → ℝ) x‖ ^ 2 +
          1 / (4 * t) * ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 -
          ‖mgradient I (v : M → ℝ) x‖ * ‖mgradient I ((u n : M → ℝ) - f) x‖ =
          (Real.sqrt t * ‖mgradient I (v : M → ℝ) x‖ -
            (1 / (2 * Real.sqrt t)) * ‖mgradient I ((u n : M → ℝ) - f) x‖) ^ 2 := by
        field_simp [hst0, ht.ne']; rw [hst]; ring
      linarith only [hsq, hkey]
    have hn_lt : ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M <
        ε ^ 2 / (4 * (Cv + 1)) := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact h
    have hterm1 : t * Cv < ε / 2 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hterm2 : (1 / (4 * t)) * ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2
        ∂riemannianVolume I M < ε / 2 := by
      have h14 : 1 / (4 * t) = (Cv + 1) / (2 * ε) := by dsimp [t]; field_simp; ring
      rw [h14]
      calc (Cv + 1) / (2 * ε) * ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2
            ∂riemannianVolume I M
          < (Cv + 1) / (2 * ε) * (ε ^ 2 / (4 * (Cv + 1))) :=
            mul_lt_mul_of_pos_left hn_lt (by positivity)
        _ = ε / 8 := by field_simp; ring
        _ < ε / 2 := by linarith only [hε]
    linarith only [h1, h2, hterm1, hterm2]
  exact tendsto_nhds_unique hlimL hlimR

omit [T2Space M] [I.Boundaryless] in
/-- Helper: passing to the limit in the squared `H¹` norm along an approximating sequence. -/
private lemma norm_sq_eq_of_tendsto_approx {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    {u : ℕ → DomainSmoothCompact I Ω}
    {w : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); DomainH10 I Ω}
    (hw : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      Tendsto (fun n ↦ DomainH10.ofSmoothCompact (u n)) atTop (𝓝 w))
    (hL2_lim : Tendsto (fun n ↦ ∫ x, (u n x - f x) ^ 2 ∂riemannianVolume I M) atTop (𝓝 0))
    (hH1_lim : Tendsto (fun n ↦ ∫ x, ‖mgradient I ((u n : M → ℝ) - f) x‖ ^ 2 ∂riemannianVolume I M)
      atTop (𝓝 0)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ‖w‖ ^ 2 = (∫ x, f x ^ 2 ∂riemannianVolume I M) +
      ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hlimL : Tendsto (fun n ↦ ‖DomainH10.ofSmoothCompact (u n)‖ ^ 2) atTop (𝓝 (‖w‖ ^ 2)) :=
    (hw.norm).pow 2
  have hI_f : Integrable (fun x ↦ |f x| ^ 2) (riemannianVolume I M) := by
    simpa only [sq_abs] using
      integrable_sq_of_continuous_hasCompactSupport I hf.continuous hfc
  have hI_gf : Integrable (fun x ↦ ‖mgradient I f x‖ ^ 2) (riemannianVolume I M) :=
    integrable_norm_sq_mgradient I hf hfc
  have hlim1 : Tendsto (fun n ↦ ∫ x, u n x * u n x ∂riemannianVolume I M) atTop
      (𝓝 (∫ x, f x ^ 2 ∂riemannianVolume I M)) := by
    have h1 := tendsto_integral_sq_of_tendsto_diff_sq (μ := riemannianVolume I M)
      (a := fun n x ↦ |u n x|) (b := fun x ↦ |f x|) (d := fun n x ↦ |u n x - f x|)
      (fun _ _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
      (fun _ _ ↦ abs_abs_sub_abs_le_abs_sub _ _)
      (fun n ↦ by
        simp only [sq_abs]
        simpa only [sq] using integrable_mul_smoothCompact' I (u n) (u n))
      hI_f
      (fun n ↦ by
        simpa only [sq_abs, Pi.sub_apply] using
          integrable_sq_of_continuous_hasCompactSupport I
            ((u n).continuous.sub hf.continuous) ((u n).hasCompactSupport.sub hfc))
      (fun n ↦
        (((continuous_const.mul ((u n).continuous.sub hf.continuous).abs).mul
          hf.continuous.abs)).integrable_of_hasCompactSupport (hfc.abs.mul_left))
      (by simpa only [sq_abs] using hL2_lim)
    simp only [sq_abs] at h1
    simpa only [sq] using h1
  have hlim2 : Tendsto (fun n ↦ ∫ x, ⟪mgradient I (u n : M → ℝ) x, mgradient I (u n : M → ℝ) x⟫_ℝ
      ∂riemannianVolume I M) atTop (𝓝 (∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M)) := by
    have h1 := tendsto_integral_sq_of_tendsto_diff_sq (μ := riemannianVolume I M)
      (a := fun n x ↦ ‖mgradient I (u n : M → ℝ) x‖)
      (b := fun x ↦ ‖mgradient I f x‖)
      (d := fun n x ↦ ‖mgradient I ((u n : M → ℝ) - f) x‖)
      (fun _ _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      (fun n x ↦ by
        have hgd : mgradient I (u n : M → ℝ) x =
            mgradient I ((u n : M → ℝ) - f) x + mgradient I f x := by
          have hfun : (u n : M → ℝ) = ((u n : M → ℝ) - f) + f := by ext y; simp
          have hsub1 : MDifferentiable I 𝓘(ℝ) ((u n : M → ℝ) - f) :=
            (((u n).contMDiff.of_le (by simp)).sub hf).mdifferentiable one_ne_zero
          conv_lhs => rw [hfun]
          rw [mgradient_add hsub1 (hf.mdifferentiable one_ne_zero), Pi.add_apply]
        rw [hgd]
        exact (abs_norm_sub_norm_le _ _).trans (by simp))
      (fun n ↦ by
        simpa only [real_inner_self_eq_norm_sq] using
          integrable_inner_grad_smoothCompact' I (u n) (u n))
      hI_gf
      (fun n ↦ integrable_norm_sq_mgradient I
        (((u n).contMDiff.of_le (by simp)).sub hf) ((u n).hasCompactSupport.sub hfc))
      (fun n ↦
        ((continuous_const.mul (continuous_norm_mgradient
          (((u n).contMDiff.of_le (by simp)).sub hf))).mul
          (continuous_norm_mgradient hf)).integrable_of_hasCompactSupport
          (hasCompactSupport_norm_mgradient I hfc).mul_left)
      hH1_lim
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hlimR : Tendsto (fun n ↦ ‖DomainH10.ofSmoothCompact (u n)‖ ^ 2) atTop
      (𝓝 ((∫ x, f x ^ 2 ∂riemannianVolume I M) +
        ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M)) := by
    simpa only [DomainH10.norm_ofSmoothCompact_sq] using hlim1.add hlim2
  exact tendsto_nhds_unique hlimL hlimR

/-- Every compactly supported `C¹` function `f` with `tsupport f ⊆ Ω` represents an element
`w : DomainH10 I Ω` with the expected `L²` restriction, Dirichlet pairings, and `H¹` norm. -/
theorem exists_domainH10_of_contMDiff_one {Ω : Opens M} {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hfc : HasCompactSupport f)
    (hfΩ : tsupport f ⊆ (Ω : Set M)) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∃ w : DomainH10 I Ω,
      DomainH10.toLpRestrict I Ω w =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] f ∧
      (∀ v : DomainSmoothCompact I Ω,
        DomainH10.dirichletForm (DomainH10.ofSmoothCompact v) w =
          ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I f x⟫_ℝ ∂riemannianVolume I M) ∧
      ‖w‖ ^ 2 = (∫ x, f x ^ 2 ∂riemannianVolume I M) +
        ∫ x, ‖mgradient I f x‖ ^ 2 ∂riemannianVolume I M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨u, hL2_lim, hH1_lim⟩ := exists_seq_smoothCompact_approx I hf hfc hfΩ
  have hCauchy := cauchySeq_ofSmoothCompact_of_tendsto_approx I hf hfc hL2_lim hH1_lim
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨w, ?_,
    dirichletForm_eq_of_tendsto_approx I hf hfc hw hH1_lim,
    norm_sq_eq_of_tendsto_approx I hf hfc hw hL2_lim hH1_lim⟩
  obtain ⟨ns, hmono, hns⟩ := exists_subseq_ae_tendsto_of_tendsto_domainH10' I hw
  have hsub_zero := ae_eq_zero_of_tendsto_integral_sq_zero
    (μ := (riemannianVolume I M).restrict (Ω : Set M))
    (f := fun i x ↦ u (ns i) x - f x)
    (g := fun x ↦ DomainH10.toLpRestrict I Ω w x - f x)
    (fun i ↦ ((u (ns i)).continuous.sub hf.continuous).measurable.aemeasurable)
    (by filter_upwards [hns] with x hx; exact hx.sub tendsto_const_nhds)
    (fun i ↦ (integrable_sq_of_continuous_hasCompactSupport I
      ((u (ns i)).continuous.sub hf.continuous)
        ((u (ns i)).hasCompactSupport.sub hfc)).integrableOn)
    (by
      have heq : ∀ i, ∫ x in (Ω : Set M), (u (ns i) x - f x) ^ 2 ∂riemannianVolume I M =
          ∫ x, (u (ns i) x - f x) ^ 2 ∂riemannianVolume I M := fun i ↦
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h1 := (u (ns i)).eq_zero_of_notMem hx
          have h2 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx (hfΩ h)
          simp [h1, h2]
      simpa only [Function.comp_def, heq] using hL2_lim.comp hmono.tendsto_atTop)
  filter_upwards [hsub_zero] with x hx
  exact sub_eq_zero.mp hx

/-! ### Section 2: Superlevel Comparison for `C²` Subsolutions -/

omit [T2Space M] [SecondCountableTopology M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Regularity, support, and gradient identities for the smoothed superlevel ramp
`z = smoothRamp ε (u - A + A λ v - 2 A λ δ)`. -/
private lemma superlevel_ramp_props (Ω : Opens M) {A lam δ ε : ℝ}
    (hA : 0 < A) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_le : ∀ x, u x ≤ A)
    (v : DomainSmoothCompact I Ω) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    let g : M → ℝ := fun x ↦ u x - A + A * lam * v x - 2 * A * lam * δ
    let z : M → ℝ := fun x ↦ smoothRamp ε (g x)
    ContMDiff I 𝓘(ℝ) 1 z ∧ tsupport z ⊆ tsupport (v : M → ℝ) ∧
      (∀ x, mgradient I g x = mgradient I u x + (A * lam) • mgradient I (v : M → ℝ) x) ∧
      (∀ x, mgradient I z x = Real.smoothTransition (g x / ε) • mgradient I g x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let g : M → ℝ := fun x ↦ u x - A + A * lam * v x - 2 * A * lam * δ
  let z : M → ℝ := fun x ↦ smoothRamp ε (g x)
  have hg_c2 : ContMDiff I 𝓘(ℝ) 2 g :=
    (((hu.sub contMDiff_const).add (contMDiff_const.mul (v.contMDiff.of_le (by simp)))).sub
      contMDiff_const)
  refine ⟨((contDiff_smoothRamp ε).contMDiff.of_le (by simp)).comp (hg_c2.of_le (by norm_num)),
    closure_minimal (fun x hx ↦ by
      by_contra hxv
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hxv
      have hpos : 0 ≤ 2 * A * lam * δ := by positivity
      have hgneg : g x ≤ 0 := by have := hu_le x; dsimp [g]; rw [hv0]; linarith
      exact hx (smoothRamp_eq_zero_of_nonpos hε hgneg)) (isClosed_tsupport _),
    fun x ↦ by
      have hfun : g = (u + (A * lam) • (v : M → ℝ)) + fun _ ↦ -(A + 2 * A * lam * δ) := by
        ext y; simp [g]; ring
      have hu1 := (hu.of_le (by norm_num)).mdifferentiable one_ne_zero
      have hv1 := (v.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
      change mgradient I g x = _
      rw [hfun, mgradient_add (hu1.add (hv1.const_smul (A * lam))) mdifferentiable_const,
        mgradient_const, Pi.add_apply, mgradient_add hu1 (hv1.const_smul (A * lam)),
        Pi.add_apply, mgradient_smul, Pi.smul_apply]
      simp,
    fun x ↦ mgradient_comp_hasDerivAt (hasDerivAt_smoothRamp ε (g x))
      ((hg_c2.of_le (by norm_num)).mdifferentiable one_ne_zero x)⟩

omit [T2Space M] [I.Boundaryless] in
/-- Helper 1 for superlevel comparison: uniform `H¹₀(Ω)` norm bound on the lifted ramp
`z = smoothRamp ε (u - A + A λ v - 2 A λ δ)`. -/
private lemma superlevel_zH_norm_bound
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {A lam δ ε Mu Mg Cv : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    (hMu0 : 0 ≤ Mu) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_le : ∀ x, u x ≤ A)
    (hCu : ∀ x ∈ closure (Ω : Set M), |u x| ≤ Mu)
    (hCg : ∀ x ∈ closure (Ω : Set M), ‖mgradient I u x‖ ≤ Mg)
    (v : DomainSmoothCompact I Ω)
    (hv_norm : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      ‖DomainH10.ofSmoothCompact v‖ ≤ Cv)
    (zH : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); DomainH10 I Ω)
    (hzH_norm : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      let z : M → ℝ := fun x ↦ smoothRamp ε (u x - A + A * lam * v x - 2 * A * lam * δ)
      ‖zH‖ ^ 2 = (∫ x, z x ^ 2 ∂riemannianVolume I M) +
        ∫ x, ‖mgradient I z x‖ ^ 2 ∂riemannianVolume I M) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ‖zH‖ ≤ Real.sqrt (2 * ((Mu + A + 2 * A * lam * δ) ^ 2 + Mg ^ 2) *
        (riemannianVolume I M (closure (Ω : Set M))).toReal +
      2 * (A * lam) ^ 2 * Cv ^ 2) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let μ := riemannianVolume I M
  let g : M → ℝ := fun x ↦ u x - A + A * lam * v x - 2 * A * lam * δ
  let z : M → ℝ := fun x ↦ smoothRamp ε (g x)
  let M0 := Mu + A + 2 * A * lam * δ
  have hM0 : 0 ≤ M0 := by positivity
  obtain ⟨hz_c1, htsupp_z, hgrad_g, hgrad_z⟩ := superlevel_ramp_props I Ω hA hlam hδ hε hu hu_le v
  have hz_cs : HasCompactSupport z :=
    v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsupp_z
  have hz_subΩ : tsupport z ⊆ (Ω : Set M) := htsupp_z.trans v.tsupport_subset
  have hμcl : μ (closure (Ω : Set M)) < ⊤ := hΩ.measure_lt_top
  have hz_off : ∀ x ∉ closure (Ω : Set M), z x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (subset_closure (hz_subΩ h))
  have hgz_off : ∀ x ∉ closure (Ω : Set M), mgradient I z x = 0 := fun x hx ↦ by
    have hv0 : v x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (subset_closure (v.tsupport_subset h))
    have hpos : 0 ≤ 2 * A * lam * δ := by positivity
    have hgneg : g x ≤ 0 := by have := hu_le x; dsimp [g]; rw [hv0]; linarith
    rw [hgrad_z x,
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hgneg hε.le),
      zero_smul]
  have hI1 : Integrable (fun x ↦ z x ^ 2) μ :=
    integrable_sq_of_continuous_hasCompactSupport I hz_c1.continuous hz_cs
  have hI2 : Integrable (fun x ↦ ‖mgradient I z x‖ ^ 2) μ :=
    integrable_norm_sq_mgradient I hz_c1 hz_cs
  have hsq1 : ∫ x, z x ^ 2 ∂μ ≤
      2 * M0 ^ 2 * (μ (closure (Ω : Set M))).toReal +
        2 * (A * lam) ^ 2 * ∫ x, v x * v x ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure (Ω : Set M))
      fun x hx ↦ by simp [hz_off x hx]]
    have hR_int : IntegrableOn (fun x ↦ 2 * M0 ^ 2 + 2 * (A * lam) ^ 2 * (v x * v x))
        (closure (Ω : Set M)) μ :=
      (integrableOn_const hμcl.ne).add
        ((integrable_mul_smoothCompact' I v v).const_mul (2 * (A * lam) ^ 2)).integrableOn
    have hle := setIntegral_mono_on hI1.integrableOn hR_int isClosed_closure.measurableSet
      fun x hx ↦ by
        have hux : |u x| ≤ Mu := hCu x hx
        have hz0 := smoothRamp_nonneg hε (g x)
        have hpos : 0 ≤ 2 * A * lam * δ := by positivity
        have hzle : z x ≤ M0 + A * lam * |v x| := by
          refine (smoothRamp_le_max hε (g x)).trans (max_le ?_ (by positivity))
          have h1 := le_abs_self (u x)
          have h2 := mul_le_mul_of_nonneg_left (le_abs_self (v x)) (mul_nonneg hA.le hlam.le)
          dsimp [g, M0]; linarith only [hux, h1, h2, hpos, hA]
        have hsq := (pow_le_pow_left₀ hz0 hzle 2).trans (sq_add_le_two_sq M0 (A * lam * |v x|))
        have hvv : (A * lam * |v x|) ^ 2 = (A * lam) ^ 2 * (v x * v x) := by
          rw [mul_pow, sq_abs]; ring
        linarith only [hsq, hvv]
    refine hle.trans ?_
    rw [integral_add (integrableOn_const hμcl.ne)
      ((integrable_mul_smoothCompact' I v v).const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul]
    have hsub_int : ∫ x in closure (Ω : Set M), v x * v x ∂μ = ∫ x, v x * v x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport
          fun h ↦ hx (subset_closure (v.tsupport_subset h))
        simp [hv0]
    rw [hsub_int]; simp [Measure.real, mul_comm]
  have hsq2 : ∫ x, ‖mgradient I z x‖ ^ 2 ∂μ ≤
      2 * Mg ^ 2 * (μ (closure (Ω : Set M))).toReal +
        2 * (A * lam) ^ 2 * ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure (Ω : Set M))
      fun x hx ↦ by simp [hgz_off x hx]]
    have hR_int : IntegrableOn (fun x ↦ 2 * Mg ^ 2 + 2 * (A * lam) ^ 2 *
        ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ)
        (closure (Ω : Set M)) μ :=
      (integrableOn_const hμcl.ne).add
        ((integrable_inner_grad_smoothCompact' I v v).const_mul _).integrableOn
    have hle := setIntegral_mono_on hI2.integrableOn hR_int isClosed_closure.measurableSet
      fun x hx ↦ by
        have hgu : ‖mgradient I u x‖ ≤ Mg := hCg x hx
        have h1 : ‖mgradient I z x‖ ≤ Mg + A * lam * ‖mgradient I (v : M → ℝ) x‖ := by
          rw [hgrad_z x, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.smoothTransition.nonneg _)]
          have h2 := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one (g x / ε))
            (norm_nonneg (mgradient I g x))
          rw [one_mul] at h2
          refine h2.trans ?_
          rw [hgrad_g x]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le hlam.le)]
          linarith only [hgu]
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
          (sq_add_le_two_sq Mg (A * lam * ‖mgradient I (v : M → ℝ) x‖))
        rw [mul_pow] at hsq
        rw [real_inner_self_eq_norm_sq]
        linarith only [hsq]
    refine hle.trans ?_
    rw [integral_add (integrableOn_const hμcl.ne)
      ((integrable_inner_grad_smoothCompact' I v v).const_mul _).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul]
    have hsub_int : ∫ x in closure (Ω : Set M),
        ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ =
        ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hev : (v : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦
            image_eq_zero_of_notMem_tsupport fun h ↦ hy (subset_closure (v.tsupport_subset h))
        simp [mgradient_eq_zero_of_eventuallyEq_zero I hev]
    rw [hsub_int]; simp [Measure.real, mul_comm]
  have htot : ‖zH‖ ^ 2 ≤ 2 * (M0 ^ 2 + Mg ^ 2) * (μ (closure (Ω : Set M))).toReal +
      2 * (A * lam) ^ 2 * Cv ^ 2 := by
    rw [hzH_norm]
    have hvn : ‖DomainH10.ofSmoothCompact v‖ ^ 2 ≤ Cv ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    rw [DomainH10.norm_ofSmoothCompact_sq] at hvn
    have hvn' : 2 * (A * lam) ^ 2 *
        ((∫ x, v x * v x ∂μ) +
          ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ) ≤
        2 * (A * lam) ^ 2 * Cv ^ 2 :=
      mul_le_mul_of_nonneg_left hvn (by positivity)
    have hsum_c : 2 * M0 ^ 2 * (μ (closure (Ω : Set M))).toReal +
        2 * Mg ^ 2 * (μ (closure (Ω : Set M))).toReal =
        2 * (M0 ^ 2 + Mg ^ 2) * (μ (closure (Ω : Set M))).toReal := by ring
    have hsum_v : 2 * (A * lam) ^ 2 * (∫ x, v x * v x ∂μ) +
        2 * (A * lam) ^ 2 * ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ =
        2 * (A * lam) ^ 2 * ((∫ x, v x * v x ∂μ) +
          ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I (v : M → ℝ) x⟫_ℝ ∂μ) := by ring
    linarith only [hsq1, hsq2, hvn', hsum_c, hsum_v]
  exact Real.le_sqrt_of_sq_le htot

/-- Helper 2 for superlevel comparison: core variational inequality
`λ ∫ z² ≤ A λ B_λ(v - w, zH)`. -/
private lemma superlevel_core_ineq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {A lam δ ε : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_le : ∀ x, u x ≤ A)
    (hsub : ∀ x, 0 < u x → lam * u x ≤ laplaceBeltrami I u x)
    (v : DomainSmoothCompact I Ω) (hv_le : ∀ x, v x ≤ 1 / lam + δ)
    (zH : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp); DomainH10 I Ω)
    (hzH_ae : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      DomainH10.toLpRestrict I Ω zH =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
        fun x ↦ smoothRamp ε (u x - A + A * lam * v x - 2 * A * lam * δ))
    (hzH_dir : let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      DomainH10.dirichletForm (DomainH10.ofSmoothCompact v) zH =
        ∫ x, ⟪mgradient I (v : M → ℝ) x,
          mgradient I (fun y ↦ smoothRamp ε (u y - A + A * lam * v y - 2 * A * lam * δ)) x⟫_ℝ
          ∂riemannianVolume I M) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    lam * ∫ x, smoothRamp ε (u x - A + A * lam * v x - 2 * A * lam * δ) ^ 2
        ∂riemannianVolume I M ≤
      A * lam * dirichletResolventForm I Ω lam
        (DomainH10.ofSmoothCompact v - dirichletResolventH10 I Ω hlam (oneLpOpens I Ω hΩ)) zH := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let μ := riemannianVolume I M
  let f1 := oneLpOpens I Ω hΩ
  let w := dirichletResolventH10 I Ω hlam f1
  let g : M → ℝ := fun x ↦ u x - A + A * lam * v x - 2 * A * lam * δ
  let z : M → ℝ := fun x ↦ smoothRamp ε (g x)
  obtain ⟨hz_c1, htsupp_z, hgrad_g, hgrad_z⟩ := superlevel_ramp_props I Ω hA hlam hδ hε hu hu_le v
  have hz_cs : HasCompactSupport z :=
    v.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsupp_z
  have hz_subΩ : tsupport z ⊆ (Ω : Set M) := htsupp_z.trans v.tsupport_subset
  have hgrad_nn : 0 ≤ ∫ x, ⟪mgradient I g x, mgradient I z x⟫_ℝ ∂μ :=
    integral_nonneg fun x ↦ by
      rw [hgrad_z x, inner_smul_right]
      exact mul_nonneg (Real.smoothTransition.nonneg _) real_inner_self_nonneg
  have hI_zsq : Integrable (fun x ↦ z x ^ 2) μ :=
    (hz_c1.continuous.pow 2).integrable_of_hasCompactSupport
      (hz_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hI_uz : Integrable (fun x ↦ u x * z x) μ :=
    (hu.continuous.mul hz_c1.continuous).integrable_of_hasCompactSupport hz_cs.mul_left
  have hI_z : Integrable z μ := hz_c1.continuous.integrable_of_hasCompactSupport hz_cs
  have hI_vz : Integrable (fun x ↦ v x * z x) μ :=
    (v.continuous.mul hz_c1.continuous).integrable_of_hasCompactSupport hz_cs.mul_left
  have hI_rhs : Integrable (fun x ↦ (u x - A + A * lam * v x) * z x) μ := by
    have heq : (fun x ↦ (u x - A + A * lam * v x) * z x) =
        fun x ↦ (u x * z x - A * z x) + (A * lam) * (v x * z x) := by ext x; ring
    rw [heq]
    exact (hI_uz.sub (hI_z.const_mul A)).add (hI_vz.const_mul (A * lam))
  have hM_le : ∫ x, z x ^ 2 ∂μ ≤ ∫ x, (u x - A + A * lam * v x) * z x ∂μ := by
    refine integral_mono hI_zsq hI_rhs fun x ↦ ?_
    have h1 := smoothRamp_sq_le_mul_add hε (show 0 ≤ 2 * A * lam * δ by positivity) (g x)
    rwa [show g x + 2 * A * lam * δ = u x - A + A * lam * v x by dsimp [g]; ring] at h1
  have hI_guz : Integrable (fun x ↦ ⟪mgradient I u x, mgradient I z x⟫_ℝ) μ := by
    have hcs : HasCompactSupport (fun x ↦ ⟪mgradient I u x, mgradient I z x⟫_ℝ) := by
      have heq : (fun x ↦ ⟪mgradient I u x, mgradient I z x⟫_ℝ) =
          fun x ↦ ⟪mgradient I z x, mgradient I u x⟫_ℝ := funext fun x ↦ real_inner_comm _ _
      rw [heq]
      exact hz_cs.inner_mgradient (I := I) (mgradient I u)
    exact (continuous_inner_mgradient (hu.of_le (by norm_num)) hz_c1
      ).integrable_of_hasCompactSupport hcs
  have hI_gvz : Integrable (fun x ↦ ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ) μ :=
    (continuous_inner_mgradient (v.contMDiff.of_le (by simp)) hz_c1
      ).integrable_of_hasCompactSupport (v.hasCompactSupport.inner_mgradient (I := I) _)
  have hgrad_split : ∫ x, ⟪mgradient I g x, mgradient I z x⟫_ℝ ∂μ =
      (∫ x, ⟪mgradient I u x, mgradient I z x⟫_ℝ ∂μ) +
        A * lam * ∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ ∂μ := by
    have heq : (fun x ↦ ⟪mgradient I g x, mgradient I z x⟫_ℝ) =
        fun x ↦ ⟪mgradient I u x, mgradient I z x⟫_ℝ +
          (A * lam) * ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ := by
      ext x; rw [hgrad_g x, inner_add_left, inner_smul_left, conj_trivial]
    rw [heq, integral_add hI_guz (hI_gvz.const_mul (A * lam)), integral_const_mul]
  have hgreen : ∫ x, ⟪mgradient I u x, mgradient I z x⟫_ℝ ∂μ =
      -∫ x, z x * laplaceBeltrami I u x ∂μ := by
    have h1 := integral_mul_laplaceBeltrami (I := I) hz_c1 hz_cs hu
    have hcomm : ∫ x, ⟪mgradient I z x, mgradient I u x⟫_ℝ ∂μ =
        ∫ x, ⟪mgradient I u x, mgradient I z x⟫_ℝ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    linarith
  have hI_lap : Integrable (fun x ↦ z x * laplaceBeltrami I u x) μ :=
    (hz_c1.continuous.mul (continuous_laplaceBeltrami hu)).integrable_of_hasCompactSupport
      hz_cs.mul_right
  have hsub_nonpos : (∫ x, ⟪mgradient I u x, mgradient I z x⟫_ℝ ∂μ) +
      lam * ∫ x, u x * z x ∂μ ≤ 0 := by
    rw [hgreen, ← integral_const_mul, ← sub_eq_neg_add,
      ← integral_sub (hI_uz.const_mul lam) hI_lap]
    refine integral_nonpos fun x ↦ ?_
    change lam * (u x * z x) - z x * laplaceBeltrami I u x ≤ 0
    by_cases hgpos : 0 < g x
    · have hu_pos : 0 < u x := by
        have h1 := hv_le x
        dsimp [g] at hgpos
        have h2 : lam * v x ≤ 1 + lam * δ := by
          have := mul_le_mul_of_nonneg_left h1 hlam.le
          rwa [mul_add, mul_one_div_cancel hlam.ne'] at this
        have h3 : A * (lam * v x) ≤ A * (1 + lam * δ) := mul_le_mul_of_nonneg_left h2 hA.le
        have h4 : 0 < A * lam * δ := mul_pos (mul_pos hA hlam) hδ
        linarith
      have hle := hsub x hu_pos
      have hz0 : 0 ≤ z x := smoothRamp_nonneg hε (g x)
      nlinarith
    · push Not at hgpos
      have hz0 : z x = 0 := smoothRamp_eq_zero_of_nonpos hε hgpos
      simp [hz0]
  have hmass_vz : DomainH10.massForm (DomainH10.ofSmoothCompact v) zH = ∫ x, v x * z x ∂μ := by
    rw [DomainH10.massForm_apply, ← DomainH10.inner_toLpRestrict, L2.inner_def]
    have h1 : ∫ x in (Ω : Set M), inner ℝ
        (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact v) x)
        (DomainH10.toLpRestrict I Ω zH x) ∂μ =
        ∫ x in (Ω : Set M), v x * z x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq v, hzH_ae] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [v.eq_zero_of_notMem hx]
  have hB_w : dirichletResolventForm I Ω lam w zH = ∫ x, z x ∂μ := by
    rw [dirichletResolventForm_apply,
      dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω hlam f1 zH, L2.inner_def]
    have h1 : ∫ x in (Ω : Set M), inner ℝ (f1 x) (DomainH10.toLpRestrict I Ω zH x) ∂μ =
        ∫ x in (Ω : Set M), z x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [oneLpOpens_ae_eq I Ω hΩ, hzH_ae] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_one]
    rw [h1]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (hz_subΩ h)
  have hB_diff : dirichletResolventForm I Ω lam (DomainH10.ofSmoothCompact v - w) zH =
      (∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ ∂μ) +
        lam * (∫ x, v x * z x ∂μ) - ∫ x, z x ∂μ := by
    rw [map_sub, sub_apply, dirichletResolventForm_apply, hzH_dir, hmass_vz, hB_w]
  have hM_split : ∫ x, (u x - A + A * lam * v x) * z x ∂μ =
      (∫ x, u x * z x ∂μ) - A * (∫ x, z x ∂μ) + (A * lam) * (∫ x, v x * z x ∂μ) := by
    have hI_Az : Integrable (fun x ↦ A * z x) μ := hI_z.const_mul A
    have hI_sub : Integrable (fun x ↦ u x * z x - A * z x) μ := hI_uz.sub hI_Az
    have hI_mul : Integrable (fun x ↦ (A * lam) * (v x * z x)) μ := hI_vz.const_mul (A * lam)
    calc ∫ x, (u x - A + A * lam * v x) * z x ∂μ
        = ∫ x, ((u x * z x - A * z x) + (A * lam) * (v x * z x)) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
      _ = (∫ x, (u x * z x - A * z x) ∂μ) + ∫ x, (A * lam) * (v x * z x) ∂μ :=
          integral_add hI_sub hI_mul
      _ = (∫ x, u x * z x ∂μ) - A * (∫ x, z x ∂μ) + (A * lam) * (∫ x, v x * z x ∂μ) := by
          rw [integral_sub hI_uz hI_Az, integral_const_mul, integral_const_mul]
  change lam * ∫ x, z x ^ 2 ∂μ ≤
    A * lam * dirichletResolventForm I Ω lam (DomainH10.ofSmoothCompact v - w) zH
  rw [hB_diff]
  have h1 : lam * ∫ x, z x ^ 2 ∂μ ≤ lam * ∫ x, (u x - A + A * lam * v x) * z x ∂μ :=
    mul_le_mul_of_nonneg_left hM_le hlam.le
  rw [hM_split] at h1
  have halg1 : lam * ((∫ x, u x * z x ∂μ) - A * (∫ x, z x ∂μ) +
        (A * lam) * (∫ x, v x * z x ∂μ)) =
      lam * (∫ x, u x * z x ∂μ) - A * lam * (∫ x, z x ∂μ) +
        A * lam * (lam * (∫ x, v x * z x ∂μ)) := by ring
  have halg2 : A * lam * ((∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ ∂μ) +
        lam * (∫ x, v x * z x ∂μ) - ∫ x, z x ∂μ) =
      A * lam * (∫ x, ⟪mgradient I (v : M → ℝ) x, mgradient I z x⟫_ℝ ∂μ) +
        A * lam * (lam * (∫ x, v x * z x ∂μ)) - A * lam * (∫ x, z x ∂μ) := by ring
  linarith only [h1, halg1, halg2, hgrad_nn, hgrad_split, hsub_nonpos]

/-- Helper 3 for superlevel comparison: for fixed `δ, ε > 0`,
`u - A + A λ R_λ^Ω 1 - 2 A λ δ ≤ ε` a.e. on `Ω`. -/
private lemma superlevel_step
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {A lam δ ε : ℝ} (hA : 0 < A) (hlam : 0 < lam) (hδ : 0 < δ) (hε : 0 < ε)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_le : ∀ x, u x ≤ A)
    (hsub : ∀ x, 0 < u x → lam * u x ≤ laplaceBeltrami I u x) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      u x - A + A * lam *
          DomainH10.toLpRestrict I Ω (dirichletResolventH10 I Ω hlam (oneLpOpens I Ω hΩ)) x -
        2 * A * lam * δ ≤ ε := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  let f1 := oneLpOpens I Ω hΩ
  let w := dirichletResolventH10 I Ω hlam f1
  have hf1_le : ∀ᵐ x ∂μΩ, f1 x ≤ lam * (1 / lam) := by
    filter_upwards [oneLpOpens_ae_eq I Ω hΩ] with x hx
    rw [hx, mul_one_div_cancel hlam.ne']
  obtain ⟨Cu, hCu⟩ := hΩ.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨Cg, hCg⟩ := hΩ.exists_bound_of_continuousOn
    (continuous_norm_mgradient (hu.of_le (by norm_num))).continuousOn
  let Mu := max Cu 0
  let Mg := max Cg 0
  have hMu0 : 0 ≤ Mu := le_max_right _ _
  have hCu' : ∀ x ∈ closure (Ω : Set M), |u x| ≤ Mu := fun x hx ↦
    (show |u x| ≤ Cu by simpa [Real.norm_eq_abs] using hCu x hx).trans (le_max_left _ _)
  have hCg' : ∀ x ∈ closure (Ω : Set M), ‖mgradient I u x‖ ≤ Mg := fun x hx ↦
    (show ‖mgradient I u x‖ ≤ Cg by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hCg x hx).trans
      (le_max_left _ _)
  obtain ⟨v, hv, hv_le⟩ := exists_seq_domainSmoothCompact_tendsto_dirichletResolventH10_le I Ω
    hlam (c := 1 / lam) (by positivity) hf1_le hδ
  let g : ℕ → M → ℝ := fun k x ↦ u x - A + A * lam * v k x - 2 * A * lam * δ
  let z : ℕ → M → ℝ := fun k x ↦ smoothRamp ε (g k x)
  have hprops := fun k ↦ superlevel_ramp_props I Ω hA hlam hδ hε hu hu_le (v k)
  have hz_c1 : ∀ k, ContMDiff I 𝓘(ℝ) 1 (z k) := fun k ↦ (hprops k).1
  have hz_cs : ∀ k, HasCompactSupport (z k) := fun k ↦
    (v k).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hprops k).2.1
  have hz_subΩ : ∀ k, tsupport (z k) ⊆ (Ω : Set M) := fun k ↦
    (hprops k).2.1.trans (v k).tsupport_subset
  have hlift : ∀ k, ∃ zH : DomainH10 I Ω,
      DomainH10.toLpRestrict I Ω zH =ᵐ[μΩ] z k ∧
      (∀ φ : DomainSmoothCompact I Ω,
        DomainH10.dirichletForm (DomainH10.ofSmoothCompact φ) zH =
          ∫ x, ⟪mgradient I (φ : M → ℝ) x, mgradient I (z k) x⟫_ℝ ∂μ) ∧
      ‖zH‖ ^ 2 = (∫ x, z k x ^ 2 ∂μ) + ∫ x, ‖mgradient I (z k) x‖ ^ 2 ∂μ := fun k ↦
    exists_domainH10_of_contMDiff_one I (hz_c1 k) (hz_cs k) (hz_subΩ k)
  choose zH hzH_ae hzH_dir hzH_norm using hlift
  obtain ⟨Cv0, hCv0⟩ := (isBounded_range_of_tendsto _ hv).subset_closedBall 0
  let Cv := max Cv0 0
  have hCv : ∀ k, ‖DomainH10.ofSmoothCompact (v k)‖ ≤ Cv := fun k ↦
    (show ‖DomainH10.ofSmoothCompact (v k)‖ ≤ Cv0 by
      simpa [Metric.mem_closedBall, dist_zero_right] using hCv0 (mem_range_self k)).trans
      (le_max_left _ _)
  let B : ℝ := Real.sqrt (2 * ((Mu + A + 2 * A * lam * δ) ^ 2 + Mg ^ 2) *
      (μ (closure (Ω : Set M))).toReal + 2 * (A * lam) ^ 2 * Cv ^ 2)
  have hzH_le : ∀ k, ‖zH k‖ ≤ B := fun k ↦
    superlevel_zH_norm_bound I Ω hΩ hA hlam hδ hε hMu0 hu hu_le hCu' hCg'
      (v k) (hCv k) (zH k) (hzH_norm k)
  have hsq_le : ∀ k, lam * ∫ x, z k x ^ 2 ∂μ ≤
      A * lam * dirichletResolventForm I Ω lam (DomainH10.ofSmoothCompact (v k) - w) (zH k) :=
    fun k ↦ superlevel_core_ineq I Ω hΩ hA hlam hδ hε hu hu_le hsub (v k) (hv_le k)
      (zH k) (hzH_ae k) (hzH_dir k (v k))
  have hInt_zero : Tendsto (fun k ↦ ∫ x, z k x ^ 2 ∂μΩ) atTop (𝓝 0) := by
    simp_rw [show ∀ k, ∫ x, z k x ^ 2 ∂μΩ = ∫ x, z k x ^ 2 ∂μ from fun k ↦
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hz_subΩ k h)]]
    have hv_sub : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (v k) - w) atTop (𝓝 0) := by
      simpa only [w, sub_self] using hv.sub (tendsto_const_nhds (x := w))
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa using (hv_sub.norm.const_mul (A * (1 + |lam - 1|) * B)))
    have h1 := hsq_le k
    have h2 : dirichletResolventForm I Ω lam (DomainH10.ofSmoothCompact (v k) - w) (zH k) ≤
        (1 + |lam - 1|) * ‖DomainH10.ofSmoothCompact (v k) - w‖ * B :=
      ((le_abs_self _).trans (abs_dirichletResolventForm_le I Ω lam _ _)).trans
        (mul_le_mul_of_nonneg_left (hzH_le k) (by positivity))
    have h3 : lam * ∫ x, z k x ^ 2 ∂μ ≤
        lam * (A * (1 + |lam - 1|) * B * ‖DomainH10.ofSmoothCompact (v k) - w‖) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le hlam.le)]
    exact le_of_mul_le_mul_left h3 hlam
  obtain ⟨ns, hns_mono, hns_ae⟩ := exists_subseq_ae_tendsto_of_tendsto_domainH10' I hv
  have hz_lim : ∀ᵐ x ∂μΩ, Tendsto (fun i ↦ z (ns i) x) atTop
      (𝓝 (smoothRamp ε (u x - A + A * lam * DomainH10.toLpRestrict I Ω w x -
        2 * A * lam * δ))) := by
    filter_upwards [hns_ae] with x hx
    have hg_lim : Tendsto (fun i ↦ g (ns i) x) atTop
        (𝓝 (u x - A + A * lam * DomainH10.toLpRestrict I Ω w x - 2 * A * lam * δ)) :=
      ((tendsto_const_nhds.add (hx.const_mul (A * lam))).sub tendsto_const_nhds)
    exact (contDiff_smoothRamp ε).continuous.continuousAt.tendsto.comp hg_lim
  have hz_zero := ae_eq_zero_of_tendsto_integral_sq_zero
    (fun i ↦ (hz_c1 (ns i)).continuous.measurable.aemeasurable) hz_lim
    (fun i ↦ (((hz_c1 (ns i)).continuous.pow 2).integrable_of_hasCompactSupport
      ((hz_cs (ns i)).comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))).integrableOn)
    (hInt_zero.comp hns_mono.tendsto_atTop)
  filter_upwards [hz_zero] with x hx
  have h1 := max_sub_le_smoothRamp hε
    (u x - A + A * lam * DomainH10.toLpRestrict I Ω w x - 2 * A * lam * δ)
  have h2 := le_max_left
    (u x - A + A * lam * DomainH10.toLpRestrict I Ω w x - 2 * A * lam * δ) 0
  linarith

/-- **Superlevel comparison lemma**: if `Ω` is precompact, `A > 0`, `λ > 0`, `u ∈ C²(M)` satisfies
`u ≤ A` everywhere and `Δ u ≥ λ u` on `{u > 0}`, then
`u ≤ A (1 - λ R_λ^Ω 1)` almost everywhere on `Ω`. -/
theorem ae_le_mul_one_sub_dirichletResolventL2_one
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {A lam : ℝ} (hA : 0 < A) (hlam : 0 < lam)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_le : ∀ x, u x ≤ A)
    (hsub : ∀ x, 0 < u x → lam * u x ≤ laplaceBeltrami I u x) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      u x ≤ A * (1 - lam * dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let μΩ := (riemannianVolume I M).restrict (Ω : Set M)
  let w := dirichletResolventH10 I Ω hlam (oneLpOpens I Ω hΩ)
  have hall : ∀ᵐ x ∂μΩ, ∀ m n : ℕ,
      u x - A + A * lam * DomainH10.toLpRestrict I Ω w x -
        2 * A * lam * ((1 : ℝ) / (m + 1)) ≤ (1 : ℝ) / (n + 1) :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦
      superlevel_step I Ω hΩ hA hlam (δ := (1 : ℝ) / (m + 1)) (ε := (1 : ℝ) / (n + 1))
        (by positivity) (by positivity) hu hu_le hsub
  dsimp only
  rw [dirichletResolventL2_apply]
  filter_upwards [hall] with x hx
  have hle_m : ∀ m : ℕ, u x - A + A * lam * DomainH10.toLpRestrict I Ω w x ≤
      2 * A * lam * ((1 : ℝ) / (m + 1)) := fun m ↦ by
    have h0 := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (hx m)
    linarith
  have hlim : Tendsto (fun m : ℕ ↦ 2 * A * lam * ((1 : ℝ) / (m + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * A * lam)
  have h0 := ge_of_tendsto' hlim hle_m
  linarith

end SuperlevelComparison

end PaperLib.RiemannianGeometry
