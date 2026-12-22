/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import PaperLib.Analysis.Sobolev.GeometricRigidity.BallKorn
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl

import PaperLib.Analysis.Sobolev.GeometricRigidity.MatrixCofactor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Interior $L^2$ Geometric Rigidity for Weakly Harmonic $W^{1,2}$ Maps

This module establishes the weak-harmonicity criterion for $W^{1,2}$ vector fields and quantitative
interior $L^2$ geometric rigidity on the concentric ball $B(0, 1/8) \subset B(0, 1)$ for weakly
harmonic $W^{1,2}$ maps (the harmonic step of Friesecke–James–Müller's geometric rigidity theorem),
all under standard Lean axioms.

## Main declarations

* `PaperLib.GeometricRigidity.weaklyHarmonicOn_of_memVectorW12_integral_mul_lineDeriv_eq_zero`:
  a $W^{1,2}$ vector field whose Jacobian is orthogonal to every test-function gradient is weakly
  harmonic.
* `PaperLib.GeometricRigidity.exists_harmonic_interior_rigidity_unitBall`: for $n \ge 1$, there
  exists a dimensional constant $C > 0$ such that every weakly harmonic
  $(w, Dw) \in W^{1,2}(B(0, 1), \mathbb{R}^n)$ admits a rotation $R \in \mathrm{SO}(n)$ satisfying
  $\int_{B(0, 1/8)} \lVert Dw - R \rVert^2 \le
    C \int_{B(0, 1)} \mathrm{dist}(Dw, \mathrm{SO}(n))^2$.
-/

public section

open Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set TauCeti TopologicalSpace
  Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius
  NNReal TestFunction

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Weakly Harmonic Criterion for $W^{1,2}$ Vector Fields -/

private theorem innerSL_row_eq_proj_comp {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (EuclideanSpace.proj i).comp L =
      innerSL ℝ (WithLp.toLp 2 fun j : Fin n ↦ fderivMatrix L i j) := by
  ext v
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, fderivMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [EuclideanSpace.proj, smul_eq_mul]

private theorem inner_gradient_eq_sum_mul_lineDeriv {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(U, ℝ))
    (v : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, v⟫_ℝ =
      ∑ j : Fin n, v j *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    (φ.contDiff.of_le (by simp)).differentiable one_ne_zero x
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  have hgrad : (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) j =
      ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [hgrad, gradient, InnerProductSpace.toDual_symm_apply, hdiff.lineDeriv_eq_fderiv]

/-- A vector field `(w, Dw) ∈ W^{1,2}(U, ℝⁿ)` whose weak gradient is orthogonal in `L²(U)` to the
gradient of every test function `φ ∈ 𝓓(U, ℝ)` in each coordinate is weakly harmonic on `U`. -/
theorem weaklyHarmonicOn_of_memVectorW12_integral_mul_lineDeriv_eq_zero {n : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dw : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hw : MemVectorW12 U w Dw)
    (hharm : ∀ (i : Fin n) (φ : 𝓓(U, ℝ)),
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ∑ j : Fin n,
          fderivMatrix (Dw x) i j *
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) = 0) :
    TauCeti.WeaklyHarmonicOn volume U w := by
  rw [TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hw.hasWeakFDerivOn.locallyIntegrableOn, fun φ ↦ ?_⟩
  have hint : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • w x) volume :=
    φ.integrable_laplacian_smul le_top hw.hasWeakFDerivOn.locallyIntegrableOn
  refine PiLp.ext fun i ↦ ?_
  rw [PiLp.zero_apply]
  change (EuclideanSpace.proj i) (∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • w x) = 0
  rw [← (EuclideanSpace.proj i).integral_comp_comm hint]
  have hproj_fn :
      (fun x ↦ (EuclideanSpace.proj i) (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • w x)) =
        fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • w x i := by
    ext x; simp
  rw [hproj_fn]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ fderivMatrix (Dw x) i j
  have hwf : HasWeakFDerivOn volume U (fun x ↦ w x i) (fun x ↦ innerSL ℝ (g x)) := by
    have h1 := hw.hasWeakFDerivOn.clm_comp (EuclideanSpace.proj i)
    have hfun : (fun x ↦ (EuclideanSpace.proj i).comp (Dw x)) = fun x ↦ innerSL ℝ (g x) := by
      ext x v
      exact DFunLike.congr_fun (innerSL_row_eq_proj_comp (Dw x) i) v
    have hval : (fun x ↦ (EuclideanSpace.proj i) (w x)) = fun x ↦ w x i := funext fun _ ↦ rfl
    simpa only [hfun, hval] using h1
  rw [hwf.integral_laplacian_smul_eq_neg_integral_inner φ]
  have hcomm : (fun x ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x, g x⟫_ℝ) =
      fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    ext x; exact real_inner_comm _ _
  rw [hcomm, ← TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ g
    φ.tsupport_subset]
  have hsum : (fun x ↦ ⟪g x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) =
      fun x ↦ ∑ j : Fin n,
        fderivMatrix (Dw x) i j *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    ext x
    rw [real_inner_comm, inner_gradient_eq_sum_mul_lineDeriv φ (g x) x]
  rw [hsum, hharm i φ, neg_zero]

/-! ### 2. Elementary Measure, Cauchy–Schwarz, and Derivative Helpers -/

private theorem frobenius_norm_sq_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem setIntegral_le_sqrt_measure_mul_sqrt_integral_sq {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {S : Set E} (hS_fin : μ S < ⊤) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f (μ.restrict S)) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_sq : IntegrableOn (fun x ↦ f x ^ 2) S μ) :
    IntegrableOn f S μ ∧
      ∫ x in S, f x ∂μ ≤ √((μ S).toReal) * √(∫ x in S, f x ^ 2 ∂μ) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS_fin.ne
  have hf_int : IntegrableOn f S μ := by
    refine (hf_sq.add (integrableOn_const hS_fin.ne (C := (1 : ℝ)))).mono' hf_meas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf_nn x)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - 1)]
  refine ⟨hf_int, ?_⟩
  set I := ∫ x in S, f x ^ 2 ∂μ
  set V := (μ S).toReal
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg (f x)
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  by_cases hI0 : I = 0
  · have hae_sq : (fun x ↦ f x ^ 2) =ᵐ[μ.restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (f x)) hf_sq).mp hI0
    have hae : f =ᵐ[μ.restrict S] 0 := by
      filter_upwards [hae_sq] with x hx
      exact sq_eq_zero_iff.mp hx
    rw [hI0, Real.sqrt_zero, mul_zero, integral_congr_ae hae]
    simp
  · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
    by_cases hV0 : V = 0
    · have hμ0 : μ S = 0 := by
        by_contra hne
        exact absurd hV0 (ENNReal.toReal_pos hne hS_fin.ne).ne'
      rw [hV0, Real.sqrt_zero, zero_mul, Measure.restrict_eq_zero.mpr hμ0, integral_zero_measure]
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      set α : ℝ := √V / √I
      have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr hV_pos) (Real.sqrt_pos.mpr hI_pos)
      have hpt : ∀ x, 2 * α * f x ≤ α ^ 2 * f x ^ 2 + 1 := fun x ↦ by
        nlinarith [sq_nonneg (α * f x - 1)]
      have hint_le : ∫ x in S, (2 * α * f x) ∂μ ≤ ∫ x in S, (α ^ 2 * f x ^ 2 + 1) ∂μ :=
        integral_mono (hf_int.const_mul (2 * α))
          ((hf_sq.const_mul (α ^ 2)).add (integrableOn_const hS_fin.ne)) hpt
      rw [integral_const_mul, integral_add (hf_sq.const_mul (α ^ 2))
          (integrableOn_const hS_fin.ne), integral_const_mul, setIntegral_const, smul_eq_mul,
          Measure.real_def, mul_one] at hint_le
      have hα_sq : α ^ 2 * I = V := by
        dsimp only [α]
        rw [div_pow, Real.sq_sqrt hV_nn, Real.sq_sqrt hI_nn, div_mul_cancel₀ _ hI_pos.ne']
      have h2 : 2 * α * ∫ x in S, f x ∂μ ≤ 2 * V := by linarith
      have h3 : α * ∫ x in S, f x ∂μ ≤ V := by linarith
      calc ∫ x in S, f x ∂μ = α⁻¹ * (α * ∫ x in S, f x ∂μ) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
        _ ≤ α⁻¹ * V := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hα_pos.le)
        _ = √V * √I := by
            dsimp only [α]
            rw [inv_div, div_mul_eq_mul_div,
              show √I * V = √I * (√V * √V) by rw [Real.mul_self_sqrt hV_nn]]
            field_simp [(Real.sqrt_pos.mpr hV_pos).ne']

private theorem exists_mem_ball_le_div_measure_of_continuousOn {n : ℕ} {r E : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : ContinuousOn g (Metric.ball 0 r))
    (hg_int : IntegrableOn g (Metric.ball 0 r) volume)
    (hE : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, g x ≤ E) :
    ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      g x₀ ≤ E / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 r
  set V : ℝ := (volume B).toReal
  have hfin : volume B < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' hfin.ne
  by_contra h
  push Not at h
  let hfun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g x - E / V
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := mem_ball_self hr
  have h0_pos : 0 < hfun 0 := sub_pos.mpr (h 0 h0_mem)
  have hcont0 : ContinuousAt hfun 0 :=
    (hg_cont.continuousAt (Metric.isOpen_ball.mem_nhds h0_mem)).sub continuousAt_const
  have hlt : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), hfun 0 / 2 < hfun x :=
    hcont0.eventually (Ioi_mem_nhds (half_lt_self h0_pos))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlt.and (Metric.isOpen_ball.mem_nhds h0_mem))
  have hδ_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ B := fun x hx ↦ (hδ_ball x hx).2
  have hδ_vol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hδ_pos).ne' measure_ball_lt_top.ne
  have hhfun_int : IntegrableOn hfun B volume := hg_int.sub (integrableOn_const hfin.ne)
  have h1 : 0 < (hfun 0 / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)).toReal :=
    mul_pos (half_pos h0_pos) hδ_vol_pos
  have h2 : (hfun 0 / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)).toReal ≤
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, hfun x := by
    rw [show (hfun 0 / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ)).toReal =
        ∫ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, (hfun 0 / 2) by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hhfun_int.mono_set hδ_sub) Metric.isOpen_ball.measurableSet fun x hx ↦ (hδ_ball x hx).1.le
  have h3 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) δ, hfun x ≤ ∫ x in B, hfun x := by
    refine setIntegral_mono_set hhfun_int ?_
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hδ_sub, measure_empty]))
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact sub_nonneg.mpr (h x hx).le
  have h4 : ∫ x in B, hfun x ≤ 0 := by
    dsimp only [hfun]
    rw [integral_sub hg_int (integrableOn_const hfin.ne), setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_div_cancel₀ _ hV_pos.ne']
    linarith
  linarith

private theorem norm_fderiv_eq_norm_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-! ### 3. Smooth Cutoff and Hessian $L^2$ Estimate for Harmonic Maps -/

private theorem exists_bump_testFunction_unitBall (n : ℕ) :
    ∃ (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (M : ℝ),
      0 ≤ M ∧
      (∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 1) ∧
      (∀ x, |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ M) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have htsupp : tsupport (b : EuclideanSpace ℝ (Fin n) → ℝ) ⊆
      (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [b.tsupport_eq, coe_ballOpens]
    exact Metric.closedBall_subset_ball (by norm_num)
  let φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, htsupp⟩
  have hcont : Continuous (fun x ↦ |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x|) :=
    continuous_abs.comp ((φ.contDiff.of_le (by simp)).continuous_laplacian)
  have hcomp : IsCompact (tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ))) :=
    φ.hasCompactSupport.laplacian
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨φ, max C 0, le_max_right C 0, fun x ↦ b.nonneg,
    fun x hx ↦ b.one_of_mem_closedBall hx, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ))
  · have h1 := hC x hx
    rw [Real.norm_of_nonneg (abs_nonneg _)] at h1
    exact h1.trans (le_max_left C 0)
  · have h0 : Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport hx
    rw [h0, abs_zero]
    exact le_max_right C 0

private theorem laplacian_sq_of_harmonicOnNhd {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HarmonicOnNhd f (Metric.ball 0 1)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) :
    Δ (fun y ↦ f y ^ 2) x = 2 * ‖∇ f x‖ ^ 2 := by
  have hfx : HarmonicAt f x := hf x hx
  have hc2 : ContDiffAt ℝ 2 f x := hfx.1
  have hΔ0 : Δ f x = 0 := hfx.2.self_of_nhds
  have hsq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [hsq, hc2.laplacian_fun_mul hc2, hΔ0, real_inner_self_eq_norm_sq]
  ring

private theorem integral_laplacian_mul_sq_eq_two_mul_integral_norm_gradient_sq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : HarmonicOnNhd f (Metric.ball 0 1))
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * f x ^ 2 =
      2 * ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖∇ f x‖ ^ 2 := by
  have hc2 : ContDiffOn ℝ 2 (fun y ↦ f y ^ 2)
      (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_ballOpens]
    exact hf.contDiffOn.pow 2
  have hibp := hc2.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hpt : (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * Δ (fun y ↦ f y ^ 2) x) =
      fun x ↦ 2 * ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖∇ f x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [laplacian_sq_of_harmonicOnNhd hf hx]; ring
    · have hφ0 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        φ.zero_on_compl (by rwa [coe_ballOpens])
      simp [hφ0]
  simp only [smul_eq_mul] at hibp
  rw [hibp, hpt, integral_const_mul]

private theorem integral_finset_sum_and_integrable {E ι : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    obtain ⟨h2, h3⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ t, f i x) μ := h1.add h2
    refine ⟨by simpa only [Finset.sum_insert ha] using hadd, ?_⟩
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, h3]

private theorem harmonicOnNhd_fderivMatrix_entry {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1)) (i j : Fin n) :
    HarmonicOnNhd (fun x ↦ fderivMatrix (fderiv ℝ u x) i j) (Metric.ball 0 1) := by
  have h1 : HarmonicOnNhd
      (fun x ↦ fderiv ℝ ((EuclideanSpace.proj i) ∘ u) x (EuclideanSpace.single j (1 : ℝ)))
      (Metric.ball 0 1) :=
    (hu.comp_CLM (EuclideanSpace.proj i)).fderiv_apply (EuclideanSpace.single j (1 : ℝ))
  intro x hx
  refine (harmonicAt_congr_nhds ?_).mp (h1 x hx)
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  have hdiff : DifferentiableAt ℝ u y :=
    (hu.contDiffOn.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hfd : fderiv ℝ ((EuclideanSpace.proj i) ∘ u) y =
      (EuclideanSpace.proj i).comp (fderiv ℝ u y) :=
    ((EuclideanSpace.proj i).hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, fderivMatrix_apply]
  rfl

private theorem continuousOn_fderivMatrix_fderiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1)) :
    ContinuousOn (fun x ↦ fderivMatrix (fderiv ℝ u x)) (Metric.ball 0 1) := by
  have heq : (fun x ↦ fderivMatrix (fderiv ℝ u x)) = fderivMatrixCLE (n := n) ∘ fderiv ℝ u :=
    funext fun x ↦ (fderivMatrixCLE_apply (fderiv ℝ u x)).symm
  rw [heq]
  exact (fderivMatrixCLE (n := n)).continuous.comp_continuousOn
    (hu.contDiffOn.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num))

private theorem hessian_L2_bound_on_quarterBall {n : ℕ}
    (φ : 𝓓(ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) {M_Δ : ℝ} (hM_nn : 0 ≤ M_Δ)
    (hφ_nn : ∀ x, 0 ≤ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (hφ_one : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 1)
    (hΔ_le : ∀ x, |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| ≤ M_Δ)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1))
    (hdist_int : IntegrableOn
      (fun x ↦ (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    (hE_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 ≤ 1) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ fderivMatrix (fderiv ℝ u z) i j) x‖ ^ 2 ≤
        (M_Δ / 2 * (1 + 2 * √(n : ℝ) *
          √((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal))) *
          √(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2) := by
  let F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderivMatrix (fderiv ℝ u x)
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  let B₄ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (1 / 4)
  set E : ℝ := ∫ x in B₁, (F x).distSpecialOrthogonal ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hF_harm (i j : Fin n) : HarmonicOnNhd (fun x ↦ F x i j) B₁ :=
    harmonicOnNhd_fderivMatrix_entry hu i j
  have hF_cont : ContinuousOn F B₁ := continuousOn_fderivMatrix_fderiv hu
  have hF_loc (i j : Fin n) :
      LocallyIntegrableOn (fun x ↦ F x i j ^ 2)
        (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) volume := by
    rw [coe_ballOpens]
    exact ((hF_harm i j).continuousOn.pow 2).locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hG_loc (i j : Fin n) :
      LocallyIntegrableOn (fun x ↦ ‖∇ (fun z ↦ F z i j) x‖ ^ 2)
        (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) volume := by
    rw [coe_ballOpens]
    have hcont : ContinuousOn (fun x ↦ ‖∇ (fun z ↦ F z i j) x‖ ^ 2) B₁ :=
      ((hF_harm i j).gradient.continuousOn.norm).pow 2
    exact hcont.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hint_lhs (i j : Fin n) :
      Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        ‖∇ (fun z ↦ F z i j) x‖ ^ 2) volume :=
    φ.integrable_smul (hG_loc i j)
  have hint_rhs (i j : Fin n) :
      Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x i j ^ 2) volume :=
    φ.integrable_laplacian_smul le_top (hF_loc i j)
  have hsum_lhs_inner (i : Fin n) :=
    integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hint_lhs i j
  have hsum_lhs :=
    integral_finset_sum_and_integrable Finset.univ fun i _ ↦ (hsum_lhs_inner i).1
  have hsum_rhs_inner (i : Fin n) :=
    integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hint_rhs i j
  have hsum_rhs :=
    integral_finset_sum_and_integrable Finset.univ fun i _ ↦ (hsum_rhs_inner i).1
  have hΔ_zero : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    have h1 : HarmonicOnNhd (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
        (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) :=
      harmonicOnNhd_const (1 : ℝ)
    simpa only [smul_eq_mul, mul_one] using h1.integral_laplacian_smul_eq_zero (μ := volume) φ
  have hΔ_int : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) volume := by
    have h := φ.integrable_laplacian_smul (μ := volume) le_top
      (u := fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (locallyIntegrableOn_const (1 : ℝ))
    simpa only [smul_eq_mul, mul_one] using h
  have hident :
      2 * ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2) =
        ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)) := by
    have hlhs_eq :
        (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2)) =
          fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖∇ (fun z ↦ F z i j) x‖ ^ 2 := by
      ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    have hrhs_eq :
        (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖F x‖ ^ 2) =
          fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
            Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * F x i j ^ 2 := by
      ext x; rw [frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    have hrhs_sub :
        (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ))) =
          fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖F x‖ ^ 2 -
            (n : ℝ) * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      ext x; ring
    have hint_norm : Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) →
      ℝ) x * ‖F x‖ ^ 2) volume := by
      rw [hrhs_eq]; exact hsum_rhs.1
    rw [hrhs_sub, integral_sub hint_norm (hΔ_int.const_mul (n : ℝ)), integral_const_mul, hΔ_zero,
      mul_zero, sub_zero, hlhs_eq, hrhs_eq, hsum_lhs.2, hsum_rhs.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hsum_lhs_inner i).2, (hsum_rhs_inner i).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_laplacian_mul_sq_eq_two_mul_integral_norm_gradient_sq (hF_harm i j) φ).symm
  have hlower :
      ∫ x in B₄, ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2 ≤
        ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2) := by
    have hcongr :
        ∫ x in B₄, ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2 =
          ∫ x in B₄, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2) := by
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      rw [hφ_one x (Metric.ball_subset_closedBall hx), one_mul]
    rw [hcongr]
    have hint_tot : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2)) volume := by
      have heq : (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2)) =
          fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ‖∇ (fun z ↦ F z i j) x‖ ^ 2 := by
        ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
      rw [heq]; exact hsum_lhs.1
    refine setIntegral_le_integral hint_tot (Filter.Eventually.of_forall fun x ↦ ?_)
    exact mul_nonneg (hφ_nn x) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hd_meas : AEStronglyMeasurable (fun x ↦ (F x).distSpecialOrthogonal) (volume.restrict B₁) :=
    (Matrix.continuous_distSpecialOrthogonal.comp_continuousOn hF_cont).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  obtain ⟨hd_int, hd_cs⟩ := setIntegral_le_sqrt_measure_mul_sqrt_integral_sq
    measure_ball_lt_top hd_meas (fun x ↦ Matrix.distSpecialOrthogonal_nonneg (F x)) hdist_int
  have hdev_int : IntegrableOn (fun x ↦ |‖F x‖ ^ 2 - (n : ℝ)|) B₁ volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ |‖F x‖ ^ 2 - (n : ℝ)|) (volume.restrict B₁) :=
      ((continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const)).comp_continuousOn
        hF_cont).aestronglyMeasurable Metric.isOpen_ball.measurableSet
    refine (hdist_int.add (hd_int.const_mul (2 * √(n : ℝ)))).mono' hmeas
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    simp only [Pi.add_apply]
    have h1 := abs_norm_sq_sub_dim_le (F x)
    linarith
  have hupper :
      ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)) ≤
        M_Δ * ∫ x in B₁, |‖F x‖ ^ 2 - (n : ℝ)| := by
    have hset : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)) =
        ∫ x in B₁, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hts : tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ B₁ :=
        (TauCeti.tsupport_laplacian_subset (φ : EuclideanSpace ℝ (Fin n) → ℝ)).trans
          (by simpa only [coe_ballOpens] using φ.tsupport_subset)
      have hx' : x ∉ tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := fun hmem ↦ hx (hts hmem)
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
    rw [hset, ← integral_const_mul]
    have hl_int : IntegrableOn
        (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ))) B₁ volume := by
      have hmeas : AEStronglyMeasurable
          (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)))
          (volume.restrict B₁) := by
        have hΔ_cont : Continuous (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
          (φ.contDiff.of_le (by simp)).continuous_laplacian
        exact (hΔ_cont.continuousOn.mul
          ((continuous_norm.pow 2).sub continuous_const |>.comp_continuousOn
            hF_cont)).aestronglyMeasurable Metric.isOpen_ball.measurableSet
      refine (hdev_int.const_mul M_Δ).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hΔ_le x) (abs_nonneg _)
    refine integral_mono hl_int (hdev_int.const_mul M_Δ) fun x ↦ ?_
    calc Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ))
        ≤ |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ))| := le_abs_self _
      _ = |Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x| * |‖F x‖ ^ 2 - (n : ℝ)| := abs_mul _ _
      _ ≤ M_Δ * |‖F x‖ ^ 2 - (n : ℝ)| := mul_le_mul_of_nonneg_right (hΔ_le x) (abs_nonneg _)
  have hdev_bound :
      ∫ x in B₁, |‖F x‖ ^ 2 - (n : ℝ)| ≤
        (1 + 2 * √(n : ℝ) * √((volume B₁).toReal)) * √E := by
    have h1 : ∫ x in B₁, |‖F x‖ ^ 2 - (n : ℝ)| ≤
        ∫ x in B₁, ((F x).distSpecialOrthogonal ^ 2 +
          2 * √(n : ℝ) * (F x).distSpecialOrthogonal) :=
      integral_mono hdev_int (hdist_int.add (hd_int.const_mul (2 * √(n : ℝ)))) fun x ↦ by
        linarith [abs_norm_sq_sub_dim_le (F x)]
    rw [integral_add hdist_int (hd_int.const_mul (2 * √(n : ℝ))), integral_const_mul] at h1
    have hE_le_sqrt : E ≤ √E := by
      have hsq : √E ≤ 1 := Real.sqrt_le_one.mpr hE_le
      nlinarith [Real.mul_self_sqrt hE_nn, Real.sqrt_nonneg E]
    have h2 : 2 * √(n : ℝ) * ∫ x in B₁, (F x).distSpecialOrthogonal ≤
        2 * √(n : ℝ) * (√((volume B₁).toReal) * √E) :=
      mul_le_mul_of_nonneg_left hd_cs (by positivity)
    linarith
  have hcomb : 2 * ∫ x in B₄, ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2 ≤
      M_Δ * ((1 + 2 * √(n : ℝ) * √((volume B₁).toReal)) * √E) := by
    calc 2 * ∫ x in B₄, ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2
        ≤ 2 * ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
            (∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ F z i j) x‖ ^ 2) := by linarith
      _ = ∫ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * (‖F x‖ ^ 2 - (n : ℝ)) := hident
      _ ≤ M_Δ * ∫ x in B₁, |‖F x‖ ^ 2 - (n : ℝ)| := hupper
      _ ≤ M_Δ * ((1 + 2 * √(n : ℝ) * √((volume B₁).toReal)) * √E) :=
          mul_le_mul_of_nonneg_left hdev_bound hM_nn
  linarith

/-! ### 4. Interior Oscillation, $L^2$-Closest Rotation, and Korn Absorption -/

private theorem exists_oscillation_rotation_approx_on_ball {n : ℕ}
    {C_har : ℝ≥0}
    (hhar : ∀ {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      HarmonicOnNhd g (Metric.ball 0 (1 / 4)) →
      IntegrableOn g (Metric.ball 0 (1 / 4)) volume →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
        ‖g x‖ ≤ C_har * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖)
    {C₃ : ℝ} (hC₃_nn : 0 ≤ C₃)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1))
    (hdist_int : IntegrableOn
      (fun x ↦ (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    (hE_le : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 ≤ 1)
    (hhess : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
      ∑ i : Fin n, ∑ j : Fin n, ‖∇ (fun z ↦ fderivMatrix (fderiv ℝ u z) i j) x‖ ^ 2 ≤
        C₃ * √(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)) :
    let V₄ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))).toReal
    let V₃ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16))).toReal
    let C₅ := (n : ℝ) * (3 / 8) * (C_har * √(V₄ * C₃)) + 1 / √V₃
    ∃ R₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
        ‖fderivMatrix (fderiv ℝ u x) - R₁‖ ≤
          C₅ * √(√(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)) := by
  intro V₄ V₃ C₅
  let F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderivMatrix (fderiv ℝ u x)
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (F x).distSpecialOrthogonal ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hV₄_nn : 0 ≤ V₄ := ENNReal.toReal_nonneg
  have hV₃_pos : 0 < V₃ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hF_harm (i j : Fin n) : HarmonicOnNhd (fun z ↦ F z i j) (Metric.ball 0 1) :=
    harmonicOnNhd_fderivMatrix_entry hu i j
  have hG_bound (i j : Fin n) (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16)) :
      ‖fderiv ℝ (fun z ↦ F z i j) x‖ ≤ (C_har * √(V₄ * C₃)) * √(√E) := by
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := ∇ (fun z ↦ F z i j)
    have hg_harm_big : HarmonicOnNhd g (Metric.ball 0 1) := (hF_harm i j).gradient
    have hg_harm : HarmonicOnNhd g (Metric.ball 0 (1 / 4)) :=
      hg_harm_big.mono (Metric.ball_subset_ball (by norm_num))
    have hg_cont_cl : ContinuousOn g (Metric.closedBall 0 (1 / 4)) :=
      hg_harm_big.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
    have hg_int : IntegrableOn g (Metric.ball 0 (1 / 4)) volume :=
      (hg_cont_cl.integrableOn_compact (isCompact_closedBall 0 (1 / 4))).mono_set
        Metric.ball_subset_closedBall
    have hg_sq_int : IntegrableOn (fun z ↦ ‖g z‖ ^ 2) (Metric.ball 0 (1 / 4)) volume :=
      ((hg_cont_cl.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 (1 / 4))).mono_set
        Metric.ball_subset_closedBall
    have hsum_int : IntegrableOn
        (fun z ↦ ∑ a : Fin n, ∑ b : Fin n, ‖∇ (fun w ↦ F w a b) z‖ ^ 2)
        (Metric.ball 0 (1 / 4)) volume := by
      refine (integral_finset_sum_and_integrable Finset.univ fun a _ ↦ ?_).1
      refine (integral_finset_sum_and_integrable Finset.univ fun b _ ↦ ?_).1
      have hcont : ContinuousOn (fun z ↦ ‖∇ (fun w ↦ F w a b) z‖ ^ 2)
          (Metric.closedBall 0 (1 / 4)) :=
        (((hF_harm a b).gradient.continuousOn.mono
          (Metric.closedBall_subset_ball (by norm_num))).norm).pow 2
      exact (hcont.integrableOn_compact (isCompact_closedBall 0 (1 / 4))).mono_set
        Metric.ball_subset_closedBall
    have hsingle : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖ ^ 2 ≤
        C₃ * √E := by
      have hle : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖ ^ 2 ≤
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4),
            ∑ a : Fin n, ∑ b : Fin n, ‖∇ (fun w ↦ F w a b) z‖ ^ 2 := by
        refine integral_mono hg_sq_int hsum_int fun z ↦ ?_
        have h1 : ‖g z‖ ^ 2 ≤ ∑ b : Fin n, ‖∇ (fun w ↦ F w i b) z‖ ^ 2 :=
          Finset.single_le_sum (f := fun b ↦ ‖∇ (fun w ↦ F w i b) z‖ ^ 2)
            (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ b : Fin n, ‖∇ (fun w ↦ F w i b) z‖ ^ 2) ≤
            ∑ a : Fin n, ∑ b : Fin n, ‖∇ (fun w ↦ F w a b) z‖ ^ 2 :=
          Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n, ‖∇ (fun w ↦ F w a b) z‖ ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg _) (Finset.mem_univ i)
        exact h1.trans h2
      exact hle.trans hhess
    obtain ⟨_, hcs⟩ := setIntegral_le_sqrt_measure_mul_sqrt_integral_sq
      measure_ball_lt_top hg_int.aestronglyMeasurable.norm (fun _ ↦ norm_nonneg _) hg_sq_int
    have hpt := hhar hg_harm hg_int x (Metric.ball_subset_closedBall hx)
    rw [norm_fderiv_eq_norm_gradient]
    calc ‖g x‖ ≤ C_har * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖ := hpt
      _ ≤ C_har * (√V₄ * √(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs C_har.coe_nonneg
      _ ≤ C_har * (√V₄ * √(C₃ * √E)) := by gcongr
      _ = (C_har * √(V₄ * C₃)) * √(√E) := by
          rw [Real.sqrt_mul hC₃_nn, Real.sqrt_mul hV₄_nn]; ring
  have hosc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
        ‖F x - F y‖ ≤ ((n : ℝ) * (3 / 8) * (C_har * √(V₄ * C₃))) * √(√E) := by
    intro x hx y hy
    set M := (C_har * √(V₄ * C₃)) * √(√E)
    have hM_nn : 0 ≤ M := by positivity
    have hdist_xy : ‖x - y‖ ≤ 3 / 8 := by
      have hx' : ‖x‖ < 3 / 16 := mem_ball_zero_iff.mp hx
      have hy' : ‖y‖ < 3 / 16 := mem_ball_zero_iff.mp hy
      linarith [norm_sub_le x y]
    have hentry (i j : Fin n) : |F x i j - F y i j| ≤ (3 / 8) * M := by
      have hdiff : DifferentiableOn ℝ (fun z ↦ F z i j)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16)) :=
        ((hF_harm i j).contDiffOn.mono (Metric.ball_subset_ball (by norm_num))).differentiableOn
          (by norm_num)
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
        (fun z hz ↦ hG_bound i j z hz) (convex_ball 0 (3 / 16)) hy hx
      rw [Real.norm_eq_abs] at hmvt
      calc |F x i j - F y i j| ≤ M * ‖x - y‖ := hmvt
        _ ≤ M * (3 / 8) := mul_le_mul_of_nonneg_left hdist_xy hM_nn
        _ = (3 / 8) * M := mul_comm _ _
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq]
    calc ∑ i : Fin n, ∑ j : Fin n, (F x - F y) i j ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((3 / 8) * M) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.sub_apply, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
      _ = ((n : ℝ) * (3 / 8) * (C_har * √(V₄ * C₃)) * √(√E)) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M]
          ring
  have hF_cont : ContinuousOn F (Metric.ball 0 1) := continuousOn_fderivMatrix_fderiv hu
  have hd_cont : ContinuousOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2)
      (Metric.ball 0 (3 / 16)) :=
    ((Matrix.continuous_distSpecialOrthogonal.pow 2).comp_continuousOn hF_cont).mono
      (Metric.ball_subset_ball (by norm_num))
  have hd_int3 : IntegrableOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2)
      (Metric.ball 0 (3 / 16)) volume :=
    hdist_int.mono_set (Metric.ball_subset_ball (by norm_num))
  have hE3 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
      (F x).distSpecialOrthogonal ^ 2 ≤ E :=
    setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball (by norm_num : (3 / 16 : ℝ) ≤ 1)),
          measure_empty]))
  obtain ⟨x₀, hx₀, hx₀_le⟩ :=
    exists_mem_ball_le_div_measure_of_continuousOn (by norm_num : (0 : ℝ) < 3 / 16)
      hd_cont hd_int3 hE3
  obtain ⟨R₁, hR₁, hFR₁⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq (F x₀)
  refine ⟨R₁, hR₁, fun x hx ↦ ?_⟩
  have hsqrt_le : √E ≤ √(√E) := by
    have h1 : √E ≤ 1 := Real.sqrt_le_one.mpr hE_le
    have h2 : √(√E) ≤ 1 := Real.sqrt_le_one.mpr h1
    nlinarith [Real.mul_self_sqrt (Real.sqrt_nonneg E), Real.sqrt_nonneg (√E)]
  have hFx₀ : ‖F x₀ - R₁‖ ≤ (1 / √V₃) * √(√E) := by
    rw [hFR₁]
    calc (F x₀).distSpecialOrthogonal
        = √((F x₀).distSpecialOrthogonal ^ 2) :=
          (Real.sqrt_sq (Matrix.distSpecialOrthogonal_nonneg _)).symm
      _ ≤ √(E / V₃) := Real.sqrt_le_sqrt hx₀_le
      _ = √E / √V₃ := Real.sqrt_div hE_nn V₃
      _ = (1 / √V₃) * √E := by ring
      _ ≤ (1 / √V₃) * √(√E) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have htri : ‖F x - R₁‖ ≤ ‖F x - F x₀‖ + ‖F x₀ - R₁‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (F x - F x₀) (F x₀ - R₁)
  calc ‖F x - R₁‖ ≤ ‖F x - F x₀‖ + ‖F x₀ - R₁‖ := htri
    _ ≤ ((n : ℝ) * (3 / 8) * (C_har * √(V₄ * C₃))) * √(√E) + (1 / √V₃) * √(√E) :=
        add_le_add (hosc x hx x₀ hx₀) hFx₀
    _ = C₅ * √(√E) := by dsimp only [C₅]; ring

private theorem fderivMatrix_rot_sub_id {n : ℕ} (R₀ : Matrix (Fin n) (Fin n) ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix (((Matrix.toEuclideanLin R₀ᵀ).toContinuousLinearMap).comp L -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) =
      R₀ᵀ * fderivMatrix L - 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [fderivMatrix_sub, fderivMatrix_id, Matrix.sub_apply, Matrix.sub_apply]
  congr 1
  rw [fderivMatrix_apply, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  change (R₀ᵀ *ᵥ (L (EuclideanSpace.single j (1 : ℝ))).ofLp) i = (R₀ᵀ * fderivMatrix L) i j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, fderivMatrix_apply]

private theorem memVectorW12_rot_sub_id {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1)) (R₀ : Matrix (Fin n) (Fin n) ℝ) :
    MemVectorW12 (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))
      (fun x ↦ Matrix.toEuclideanLin R₀ᵀ (u x) - x)
      (fun x ↦ ((Matrix.toEuclideanLin R₀ᵀ).toContinuousLinearMap).comp (fderiv ℝ u x) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) := by
  let L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin R₀ᵀ).toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ L₀ (u x) - x
  let Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ L₀.comp (fderiv ℝ u x) - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hv_c2 : ContDiffOn ℝ 2 v (Metric.ball 0 1) :=
    (L₀.contDiff.comp_contDiffOn hu.contDiffOn).sub contDiffOn_id
  have hv_c1 : ContDiffOn ℝ 1 v (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 8) : Set _) := by
    rw [coe_ballOpens]
    exact (hv_c2.mono (Metric.ball_subset_ball (by norm_num))).of_le (by norm_num)
  have hfderiv_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
      fderiv ℝ v x = Dv x := fun x hx ↦ by
    have hu_diff : DifferentiableAt ℝ u x :=
      hu.contDiffOn.differentiableOn (by norm_num) |>.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by norm_num) hx))
    exact ((L₀.hasFDerivAt.comp x hu_diff.hasFDerivAt).sub (hasFDerivAt_id x)).fderiv
  have hwf : HasWeakFDerivOn volume (ballOpens 0 (1 / 8)) v Dv := by
    refine hv_c1.hasWeakFDerivOn_fderiv.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem
      (ballOpens (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)).isOpen.measurableSet] with x hx
    exact hfderiv_eq x (by simpa only [coe_ballOpens] using hx)
  have hv_cont_cl : ContinuousOn v (Metric.closedBall 0 (1 / 8)) :=
    hv_c2.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨Mv, hMv⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)).exists_bound_of_continuousOn
      hv_cont_cl
  have hDv_cont_cl : ContinuousOn Dv (Metric.closedBall 0 (1 / 8)) := by
    have hfd_cont : ContinuousOn (fderiv ℝ u) (Metric.closedBall 0 (1 / 8)) :=
      (hu.contDiffOn.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).mono
        (Metric.closedBall_subset_ball (by norm_num))
    exact ((ContinuousLinearMap.compL ℝ _ _ _ L₀).continuous.comp_continuousOn hfd_cont).sub
      continuousOn_const
  obtain ⟨Md, hMd⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)).exists_bound_of_continuousOn
      hDv_cont_cl
  have : Fact (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) < ⊤) :=
    ⟨measure_ball_lt_top⟩
  rw [memVectorW12_iff]
  refine ⟨hwf, ?_, ?_⟩
  · rw [coe_ballOpens]
    refine MemLp.of_bound
      ((hv_cont_cl.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) Mv ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hMv x (Metric.ball_subset_closedBall hx)
  · rw [coe_ballOpens]
    have hDv_lp : MemLp Dv 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))) := by
      refine MemLp.of_bound
        ((hDv_cont_cl.mono Metric.ball_subset_closedBall).aestronglyMeasurable
          Metric.isOpen_ball.measurableSet) Md ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hMd x (Metric.ball_subset_closedBall hx)
    have hcomp := (fderivMatrixCLE (n := n)).toContinuousLinearMap.comp_memLp' hDv_lp
    exact hcomp.ae_eq (Filter.Eventually.of_forall fun x ↦ fderivMatrixCLE_apply (Dv x))

private theorem small_energy_rigidity_unitBall {n : ℕ} {C_K C₅ : ℝ}
    (hCK : 0 < C_K) (hC₅_nn : 0 ≤ C₅)
    (hKorn : ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Dv : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
      MemVectorW12 (ballOpens 0 (1 / 8)) v Dv →
      (∀ i j : Fin n,
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          (fderivMatrix (Dv x) i j - fderivMatrix (Dv x) j i) = 0) →
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8), ‖fderivMatrix (Dv x)‖ ^ 2 ≤
        C_K ^ 2 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖(1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u (Metric.ball 0 1))
    (hF_lp : MemLp (fun x ↦ fderivMatrix (fderiv ℝ u x)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))))
    (hdist_int : IntegrableOn
      (fun x ↦ (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    {R₁ : Matrix (Fin n) (Fin n) ℝ} (hR₁ : R₁ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR₁_bound : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
      ‖fderivMatrix (fderiv ℝ u x) - R₁‖ ≤
        C₅ * √(√(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)))
    (hE_small : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 ≤
        (min 1 (1 / (16 * C_K ^ 2 * (3 * C₅) ^ 2 + 1))) ^ 2) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
        ‖fderivMatrix (fderiv ℝ u x) - R‖ ^ 2 ≤
          4 * C_K ^ 2 * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 := by
  let F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ fderivMatrix (fderiv ℝ u x)
  let B₈ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (1 / 8)
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (F x).distSpecialOrthogonal ^ 2
  set C₆ : ℝ := 3 * C₅
  set ε₀ : ℝ := min 1 (1 / (16 * C_K ^ 2 * C₆ ^ 2 + 1))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  have hsqrtE_le : √E ≤ ε₀ := by
    calc √E ≤ √(ε₀ ^ 2) := Real.sqrt_le_sqrt hE_small
      _ = ε₀ := Real.sqrt_sq hε₀_pos.le
  have hF_cont_cl : ContinuousOn F (Metric.closedBall 0 (1 / 8)) :=
    (continuousOn_fderivMatrix_fderiv hu).mono (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨R₀, hR₀, hR₀_min, hR₀_skew⟩ :=
    exists_minimizer_specialOrthogonalGroup_setIntegral measure_ball_lt_top hF_lp
  have hV₈_pos : 0 < (volume B₈).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hint_R0 : IntegrableOn (fun x ↦ ‖F x - R₀‖ ^ 2) B₈ volume :=
    ((hF_cont_cl.sub continuousOn_const).norm.pow 2 |>.integrableOn_compact
      (isCompact_closedBall 0 (1 / 8))).mono_set Metric.ball_subset_closedBall
  have hint_R1 : IntegrableOn (fun x ↦ ‖F x - R₁‖ ^ 2) B₈ volume :=
    ((hF_cont_cl.sub continuousOn_const).norm.pow 2 |>.integrableOn_compact
      (isCompact_closedBall 0 (1 / 8))).mono_set Metric.ball_subset_closedBall
  have hR0R1_norm : ‖R₀ - R₁‖ ≤ 2 * C₅ * √(√E) := by
    have hpt : ∀ x ∈ B₈, ‖R₀ - R₁‖ ^ 2 ≤ 2 * ‖F x - R₀‖ ^ 2 + 2 * ‖F x - R₁‖ ^ 2 := fun x _ ↦ by
      have htri : ‖R₀ - R₁‖ ≤ ‖F x - R₀‖ + ‖F x - R₁‖ := by
        calc ‖R₀ - R₁‖ = ‖(R₀ - F x) + (F x - R₁)‖ := by abel_nf
          _ ≤ ‖R₀ - F x‖ + ‖F x - R₁‖ := norm_add_le _ _
          _ = ‖F x - R₀‖ + ‖F x - R₁‖ := by rw [norm_sub_rev R₀ (F x)]
      nlinarith [sq_nonneg (‖F x - R₀‖ - ‖F x - R₁‖), norm_nonneg (R₀ - R₁)]
    have hint1 : (volume B₈).toReal * ‖R₀ - R₁‖ ^ 2 ≤
        2 * (∫ x in B₈, ‖F x - R₀‖ ^ 2) + 2 * (∫ x in B₈, ‖F x - R₁‖ ^ 2) := by
      have hle := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        ((hint_R0.const_mul 2).add (hint_R1.const_mul 2)) Metric.isOpen_ball.measurableSet hpt
      simp only [Pi.add_apply] at hle
      rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        integral_add (hint_R0.const_mul 2) (hint_R1.const_mul 2),
        integral_const_mul, integral_const_mul] at hle
      exact hle
    have hint2 : ∫ x in B₈, ‖F x - R₁‖ ^ 2 ≤ (volume B₈).toReal * (C₅ * √(√E)) ^ 2 := by
      rw [show (volume B₈).toReal * (C₅ * √(√E)) ^ 2 = ∫ _x in B₈, (C₅ * √(√E)) ^ 2 by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]]
      refine setIntegral_mono_on hint_R1 (integrableOn_const measure_ball_lt_top.ne)
        Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hR₁_bound x (Metric.ball_subset_ball (by norm_num) hx)) 2
    have hsq : ‖R₀ - R₁‖ ^ 2 ≤ (2 * C₅ * √(√E)) ^ 2 := by
      have hmin : ∫ x in B₈, ‖F x - R₀‖ ^ 2 ≤ ∫ x in B₈, ‖F x - R₁‖ ^ 2 := hR₀_min R₁ hR₁
      have hsq_eq : (2 * C₅ * √(√E)) ^ 2 = 4 * (C₅ * √(√E)) ^ 2 := by ring
      have h4 : (volume B₈).toReal * ‖R₀ - R₁‖ ^ 2 ≤
          (volume B₈).toReal * (2 * C₅ * √(√E)) ^ 2 := by rw [hsq_eq]; linarith
      exact le_of_mul_le_mul_left h4 hV₈_pos
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  let H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ R₀ᵀ * F x - 1
  have hR₀T_mem : R₀ᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    Matrix.transpose_mem_specialOrthogonalGroup hR₀
  have hR₀T_orth : R₀ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀T_mem).1
  have hR₀T_mul : R₀ᵀ * R₀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
  have hH_norm_eq (x : EuclideanSpace ℝ (Fin n)) : ‖H x‖ = ‖F x - R₀‖ := by
    have hfac : H x = R₀ᵀ * (F x - R₀) := by
      dsimp only [H]; rw [Matrix.mul_sub, hR₀T_mul]
    rw [hfac, Matrix.frobenius_norm_mul_left_of_mem_orthogonalGroup (F x - R₀) hR₀T_orth]
  have hH_bound (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ B₈) : ‖H x‖ ≤ C₆ * √(√E) := by
    rw [hH_norm_eq]
    have htri : ‖F x - R₀‖ ≤ ‖F x - R₁‖ + ‖R₀ - R₁‖ := by
      calc ‖F x - R₀‖ = ‖(F x - R₁) + (R₁ - R₀)‖ := by abel_nf
        _ ≤ ‖F x - R₁‖ + ‖R₁ - R₀‖ := norm_add_le _ _
        _ = ‖F x - R₁‖ + ‖R₀ - R₁‖ := by rw [norm_sub_rev R₁ R₀]
    have h1 := hR₁_bound x (Metric.ball_subset_ball (by norm_num) hx)
    dsimp only [C₆]; linarith
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Matrix.toEuclideanLin R₀ᵀ (u x) - x
  let Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x ↦ ((Matrix.toEuclideanLin R₀ᵀ).toContinuousLinearMap).comp (fderiv ℝ u x) -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hDv_eq (x : EuclideanSpace ℝ (Fin n)) : fderivMatrix (Dv x) = H x :=
    fderivMatrix_rot_sub_id R₀ (fderiv ℝ u x)
  have hKorn_app : ∫ x in B₈, ‖H x‖ ^ 2 ≤
      C_K ^ 2 * ∫ x in B₈, ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2 := by
    have h1 := hKorn v Dv (memVectorW12_rot_sub_id hu R₀) (fun i j ↦ by
      simpa only [hDv_eq] using hR₀_skew i j)
    simpa only [hDv_eq] using h1
  have hsymm_int : IntegrableOn (fun x ↦ ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2) B₈ volume := by
    have hH_cont : ContinuousOn H (Metric.closedBall 0 (1 / 8)) := by
      have hmul : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ R₀ᵀ * A) := by
        have hmul_eq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ R₀ᵀ * A) =
            fun A ↦ Matrix.of fun i j ↦ ∑ k : Fin n, R₀ᵀ i k * A k j := by
          ext A i j; exact Matrix.mul_apply
        rw [hmul_eq]; fun_prop
      exact (hmul.comp_continuousOn hF_cont_cl).sub continuousOn_const
    have htr : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ) := by
      have htr_eq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Aᵀ) =
          fun A ↦ Matrix.of fun i j ↦ A j i := by
        ext A i j; rfl
      rw [htr_eq]; fun_prop
    have hcont : ContinuousOn (fun x ↦ ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2)
        (Metric.closedBall 0 (1 / 8)) :=
      (((hH_cont.add (htr.comp_continuousOn hH_cont)).const_smul (1 / 2 : ℝ)).norm).pow 2
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 (1 / 8))).mono_set
      Metric.ball_subset_closedBall
  have hdist_int8 : IntegrableOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2) B₈ volume :=
    hdist_int.mono_set (Metric.ball_subset_ball (by norm_num))
  have hH_sq_int : IntegrableOn (fun x ↦ ‖H x‖ ^ 2) B₈ volume := by
    simpa only [hH_norm_eq] using hint_R0
  have hsymm_le : ∫ x in B₈, ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2 ≤
      2 * (∫ x in B₈, (F x).distSpecialOrthogonal ^ 2) +
        (8 * C₆ ^ 2 * √E) * (∫ x in B₈, ‖H x‖ ^ 2) := by
    have hpt : ∀ x ∈ B₈, ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2 ≤
        2 * (F x).distSpecialOrthogonal ^ 2 + (8 * C₆ ^ 2 * √E) * ‖H x‖ ^ 2 := fun x hx ↦ by
      have hd_eq : (1 + H x).distSpecialOrthogonal = (F x).distSpecialOrthogonal := by
        have h1H : 1 + H x = R₀ᵀ * F x := by dsimp only [H]; abel
        rw [h1H, Matrix.distSpecialOrthogonal_mul_left (F x) hR₀T_mem]
      have hlin := norm_symmPart_le_distSpecialOrthogonal_add_sq (H x)
      rw [hd_eq] at hlin
      have hsq1 : ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2 ≤
          2 * (F x).distSpecialOrthogonal ^ 2 + 8 * ‖H x‖ ^ 4 := by
        have h2 : ‖(1 / 2 : ℝ) • (H x + (H x)ᵀ)‖ ^ 2 ≤
            ((F x).distSpecialOrthogonal + 2 * ‖H x‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlin 2
        nlinarith [sq_nonneg ((F x).distSpecialOrthogonal - 2 * ‖H x‖ ^ 2)]
      have hH_sq_le : ‖H x‖ ^ 2 ≤ C₆ ^ 2 * √E := by
        calc ‖H x‖ ^ 2 ≤ (C₆ * √(√E)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hH_bound x hx) 2
          _ = C₆ ^ 2 * √E := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg E)]
      have hH4 : ‖H x‖ ^ 4 ≤ (C₆ ^ 2 * √E) * ‖H x‖ ^ 2 := by
        calc ‖H x‖ ^ 4 = ‖H x‖ ^ 2 * ‖H x‖ ^ 2 := by ring
          _ ≤ (C₆ ^ 2 * √E) * ‖H x‖ ^ 2 := mul_le_mul_of_nonneg_right hH_sq_le (sq_nonneg _)
      linarith
    have hmono := setIntegral_mono_on hsymm_int
      ((hdist_int8.const_mul 2).add (hH_sq_int.const_mul (8 * C₆ ^ 2 * √E)))
      Metric.isOpen_ball.measurableSet hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hdist_int8.const_mul 2) (hH_sq_int.const_mul (8 * C₆ ^ 2 * √E)),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hE8_le : ∫ x in B₈, (F x).distSpecialOrthogonal ^ 2 ≤ E :=
    setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)),
          measure_empty]))
  have hcoef : 8 * C_K ^ 2 * C₆ ^ 2 * √E ≤ 1 / 2 := by
    have hε_le : ε₀ ≤ 1 / (16 * C_K ^ 2 * C₆ ^ 2 + 1) := min_le_right _ _
    have hden_pos : 0 < 16 * C_K ^ 2 * C₆ ^ 2 + 1 := by positivity
    have h1 : 8 * C_K ^ 2 * C₆ ^ 2 * √E ≤
        8 * C_K ^ 2 * C₆ ^ 2 * (1 / (16 * C_K ^ 2 * C₆ ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left (hsqrtE_le.trans hε_le) (by positivity)
    have h2 : 8 * C_K ^ 2 * C₆ ^ 2 * (1 / (16 * C_K ^ 2 * C₆ ^ 2 + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact h1.trans h2
  have hH_int_nn : 0 ≤ ∫ x in B₈, ‖H x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hfinal : ∫ x in B₈, ‖H x‖ ^ 2 ≤ 4 * C_K ^ 2 * E := by
    have h1 : ∫ x in B₈, ‖H x‖ ^ 2 ≤
        2 * C_K ^ 2 * E + (8 * C_K ^ 2 * C₆ ^ 2 * √E) * (∫ x in B₈, ‖H x‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsymm_le (sq_nonneg C_K)
      have h2 := hKorn_app.trans hmul
      rw [mul_add] at h2
      have h3 : C_K ^ 2 * (2 * ∫ x in B₈, (F x).distSpecialOrthogonal ^ 2) ≤ 2 * C_K ^ 2 * E := by
        nlinarith [sq_nonneg C_K]
      have h4 : C_K ^ 2 * ((8 * C₆ ^ 2 * √E) * (∫ x in B₈, ‖H x‖ ^ 2)) =
          (8 * C_K ^ 2 * C₆ ^ 2 * √E) * (∫ x in B₈, ‖H x‖ ^ 2) := by ring
      linarith
    have h2 : (8 * C_K ^ 2 * C₆ ^ 2 * √E) * (∫ x in B₈, ‖H x‖ ^ 2) ≤
        (1 / 2) * (∫ x in B₈, ‖H x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef hH_int_nn
    linarith
  refine ⟨R₀, hR₀, ?_⟩
  simpa only [hH_norm_eq] using hfinal

private theorem large_energy_rigidity_unitBall {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {F : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hnorm_int : IntegrableOn (fun x ↦ ‖F x - 1‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) volume)
    (hdist_int : IntegrableOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume)
    (hE_large : ε₀ ^ 2 < ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (F x).distSpecialOrthogonal ^ 2) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8), ‖F x - 1‖ ^ 2 ≤
      (2 + 8 * (n : ℝ) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))).toReal / ε₀ ^ 2) *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (F x).distSpecialOrthogonal ^ 2 := by
  let B₈ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (1 / 8)
  set E : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
    (F x).distSpecialOrthogonal ^ 2
  set V₈ : ℝ := (volume B₈).toReal
  have hdist_int8 : IntegrableOn (fun x ↦ (F x).distSpecialOrthogonal ^ 2) B₈ volume :=
    hdist_int.mono_set (Metric.ball_subset_ball (by norm_num))
  have hpt : ∀ x, ‖F x - 1‖ ^ 2 ≤ 2 * (F x).distSpecialOrthogonal ^ 2 + 8 * (n : ℝ) := fun x ↦ by
    have h1 := norm_sub_one_le_distSpecialOrthogonal_add (F x)
    have h2 : ‖F x - 1‖ ^ 2 ≤ ((F x).distSpecialOrthogonal + 2 * √(n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (2 * √(n : ℝ)) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    nlinarith [sq_nonneg ((F x).distSpecialOrthogonal - 2 * √(n : ℝ))]
  have hle1 : ∫ x in B₈, ‖F x - 1‖ ^ 2 ≤
      2 * (∫ x in B₈, (F x).distSpecialOrthogonal ^ 2) + 8 * (n : ℝ) * V₈ := by
    have hmono := integral_mono hnorm_int
      ((hdist_int8.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add (hdist_int8.const_mul 2) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    have hmul_comm : (volume B₈).toReal * (8 * (n : ℝ)) = 8 * (n : ℝ) * V₈ := mul_comm _ _
    exact hmono.trans_eq (by rw [hmul_comm])
  have hE8_le : ∫ x in B₈, (F x).distSpecialOrthogonal ^ 2 ≤ E :=
    setIntegral_mono_set hdist_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (MeasureTheory.ae_subset.mpr (by
        rw [Set.sdiff_eq_empty.mpr (Metric.ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1)),
          measure_empty]))
  have hV₈_nn : 0 ≤ V₈ := ENNReal.toReal_nonneg
  have hconst_le : 8 * (n : ℝ) * V₈ ≤ (8 * (n : ℝ) * V₈ / ε₀ ^ 2) * E := by
    have h1 : 1 ≤ E / ε₀ ^ 2 := (one_le_div (sq_pos_of_pos hε₀)).mpr hE_large.le
    calc 8 * (n : ℝ) * V₈ = (8 * (n : ℝ) * V₈) * 1 := (mul_one _).symm
      _ ≤ (8 * (n : ℝ) * V₈) * (E / ε₀ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (8 * (n : ℝ) * V₈ / ε₀ ^ 2) * E := by ring
  have hgoal : ∫ x in B₈, ‖F x - 1‖ ^ 2 ≤ (2 + 8 * (n : ℝ) * V₈ / ε₀ ^ 2) * E := by linarith
  exact hgoal

/-! ### 5. Main Interior Harmonic Rigidity Theorem -/

/-- **Interior $L^2$ geometric rigidity for weakly harmonic $W^{1,2}$ maps**: for every dimension
`n ≥ 1`, there exists a constant `C > 0` depending only on `n` such that every weakly harmonic
`(w, Dw) ∈ W^{1,2}(B(0, 1), ℝⁿ)` admits a rotation `R ∈ SO(n)` satisfying
`∫_{B(0, 1/8)} ‖Dw - R‖² ≤ C * ∫_{B(0, 1)} dist(Dw, SO(n))²`. -/
theorem exists_harmonic_interior_rigidity_unitBall {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dw : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens 0 1) w Dw →
        TauCeti.WeaklyHarmonicOn volume (ballOpens 0 1) w →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
            ‖fderivMatrix (Dw x) - R‖ ^ 2 ≤
              C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
                (fderivMatrix (Dw x)).distSpecialOrthogonal ^ 2 := by
  obtain ⟨C_K, hCK_pos, hKorn⟩ :=
    exists_korn_ball_of_integral_skew_eq_zero (by omega : 0 < n)
      (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨φ, M_Δ, hM_nn, hφ_nn, hφ_one, hΔ_le⟩ := exists_bump_testFunction_unitBall n
  obtain ⟨C_har, hhar_full⟩ :=
    TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (E := EuclideanSpace ℝ (Fin n)) (F := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (0 : EuclideanSpace ℝ (Fin n)) (r := 3 / 16) (R := 1 / 4) (by norm_num)
  have hhar : ∀ {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)},
      HarmonicOnNhd g (Metric.ball 0 (1 / 4)) →
      IntegrableOn g (Metric.ball 0 (1 / 4)) volume →
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 16),
        ‖g x‖ ≤ C_har * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4), ‖g z‖ :=
    fun hg hint x hx ↦ (hhar_full hg hint x hx).1
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  let V₄ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))).toReal
  let V₃ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 16))).toReal
  let V₈ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))).toReal
  let C₃ : ℝ := M_Δ / 2 * (1 + 2 * √(n : ℝ) * √V₁)
  let C₅ : ℝ := (n : ℝ) * (3 / 8) * (C_har * √(V₄ * C₃)) + 1 / √V₃
  let ε₀ : ℝ := min 1 (1 / (16 * C_K ^ 2 * (3 * C₅) ^ 2 + 1))
  let C : ℝ := max (4 * C_K ^ 2) (2 + 8 * (n : ℝ) * V₈ / ε₀ ^ 2)
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hC₅_nn : 0 ≤ C₅ := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 4 * C_K ^ 2) (le_max_left _ _)
  have hbdd1 : Bornology.IsBounded
      (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_ballOpens]; exact Metric.isBounded_ball
  refine ⟨C, hC_pos, fun w Dw hw hharm ↦ ?_⟩
  obtain ⟨u, hu_harm, hwu_ae⟩ := hharm.exists_harmonicOnNhd_ae_eq
  rw [coe_ballOpens] at hu_harm hwu_ae
  have hu_c1 : ContDiffOn ℝ 1 u
      (ballOpens (0 : EuclideanSpace ℝ (Fin n)) 1 : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [coe_ballOpens]
    exact hu_harm.contDiffOn.of_le (by norm_num)
  have hu_wf : HasWeakFDerivOn volume (ballOpens 0 1) u (fderiv ℝ u) :=
    hu_c1.hasWeakFDerivOn_fderiv
  have hDw_ae : Dw =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
      fderiv ℝ u := by
    have h := (hw.hasWeakFDerivOn.congr_ae (by simpa only [coe_ballOpens] using hwu_ae)).ae_eq
      hu_wf
    simpa only [coe_ballOpens] using h
  have hF_ae1 : (fun x ↦ fderivMatrix (Dw x)) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
      fun x ↦ fderivMatrix (fderiv ℝ u x) := by
    filter_upwards [hDw_ae] with x hx; rw [hx]
  have hF_ae8 : (fun x ↦ fderivMatrix (Dw x)) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))]
      fun x ↦ fderivMatrix (fderiv ℝ u x) :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hF_ae1
  have hdist_int_Dw : IntegrableOn
      (fun x ↦ (fderivMatrix (Dw x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
    simpa only [coe_ballOpens] using hw.integrableOn_distSpecialOrthogonal_sq hbdd1
  have hdist_int_u : IntegrableOn
      (fun x ↦ (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume :=
    hdist_int_Dw.congr_fun_ae (by filter_upwards [hF_ae1] with x hx; rw [hx])
  have hE_eq :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (fderivMatrix (Dw x)).distSpecialOrthogonal ^ 2 =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 :=
    integral_congr_ae (by filter_upwards [hF_ae1] with x hx; rw [hx])
  have hE_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hE_eq]
  by_cases hsmall :
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 ≤ ε₀ ^ 2
  · have hE_le1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (fderivMatrix (fderiv ℝ u x)).distSpecialOrthogonal ^ 2 ≤ 1 := by
      have hε1 : ε₀ ≤ 1 := min_le_left _ _
      exact hsmall.trans (by nlinarith [hε₀_pos.le])
    have hhess := hessian_L2_bound_on_quarterBall φ hM_nn hφ_nn hφ_one hΔ_le hu_harm
      hdist_int_u hE_le1
    obtain ⟨R₁, hR₁, hR₁_bound⟩ := exists_oscillation_rotation_approx_on_ball hhar hC₃_nn
      hu_harm hdist_int_u hE_le1 hhess
    have hF_lp8 : MemLp (fun x ↦ fderivMatrix (fderiv ℝ u x)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8))) :=
      (hw.memLp_fderivMatrix.mono_measure (Measure.restrict_mono
        (by rw [coe_ballOpens]; exact Metric.ball_subset_ball (by norm_num)) le_rfl)).ae_eq hF_ae8
    obtain ⟨R₀, hR₀, hbound⟩ := small_energy_rigidity_unitBall hCK_pos hC₅_nn hKorn hu_harm
      hF_lp8 hdist_int_u hR₁ hR₁_bound hsmall
    refine ⟨R₀, hR₀, ?_⟩
    have hlhs : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖fderivMatrix (Dw x) - R₀‖ ^ 2 =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖fderivMatrix (fderiv ℝ u x) - R₀‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hF_ae8] with x hx; rw [hx])
    rw [hlhs]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn)
  · push Not at hsmall
    have hnorm_int_Dw1 : IntegrableOn (fun x ↦ ‖fderivMatrix (Dw x) - 1‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) volume := by
      simpa only [coe_ballOpens] using hw.integrableOn_norm_sub_sq hbdd1 1
    have hnorm_int_Dw : IntegrableOn (fun x ↦ ‖fderivMatrix (Dw x) - 1‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) volume :=
      hnorm_int_Dw1.mono_set (Metric.ball_subset_ball (by norm_num))
    have hnorm_int_u : IntegrableOn (fun x ↦ ‖fderivMatrix (fderiv ℝ u x) - 1‖ ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8)) volume :=
      hnorm_int_Dw.congr_fun_ae (by filter_upwards [hF_ae8] with x hx; rw [hx])
    have hbound := large_energy_rigidity_unitBall hε₀_pos hnorm_int_u hdist_int_u hsmall
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hlhs : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖fderivMatrix (Dw x) - 1‖ ^ 2 =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8),
          ‖fderivMatrix (fderiv ℝ u x) - 1‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [hF_ae8] with x hx; rw [hx])
    rw [hlhs]
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE_nn)

end PaperLib.GeometricRigidity
