/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.NeedleVariation
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.MeasureTheory.Measure.StieltjesTimeChange
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Nonlinear Fixed-Horizon and Free-Horizon Pontryagin Maximum Principle

Fixed-horizon and free-horizon autonomous nonlinear Pontryagin Maximum Principle (Vinter,
*Optimal Control*, Theorem 8.7.1) for $C^1$ Mayer optimal control problems governed by regular
autonomous controlled ODEs on finite-dimensional real inner product spaces, with general closed
endpoint constraints and Mordukhovich limiting-normal transversality.

## Main declarations

* `Dynamics.pontryagin_maximum_principle_fixedHorizon`: Fixed-horizon nonlinear Pontryagin
  Maximum Principle via Ekeland's variational principle, needle-variation sensitivity, and
  Mordukhovich limiting-normal transversality.
* `Dynamics.pontryagin_maximum_principle_freeHorizon`: Free-horizon autonomous nonlinear
  Pontryagin Maximum Principle via time-dilation reduction and Revuz–Yor Stieltjes time change,
  yielding a.e. vanishing Hamiltonian, pointwise nonpositive Hamiltonian, and pointwise attainment
  of zero on compact control spaces.
* `Dynamics.pontryagin_maximum_principle_fixedHorizon_witness`: Concrete non-vacuity witness on
  $\mathbb{R}$ with control set $[-1, 1]$ minimizing $\varphi(x) = -x$ for $x' = u$, $x(0) = 0$
  on $[0, 1]$.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Dynamics

/-! ### Smooth penalty differentiation and Ekeland variational step -/

section FixedHorizonHelpers

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2) (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (by rw [max_eq_left ht.le, mul_zero]; exact hasDerivAt_const t 0 :
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max 0 t) t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [max_eq_left (le_of_lt hs), sq, zero_mul]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [max_self, sq, mul_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (le_max_left 0 s) (le_max_left 0 s))]
    have hmax : max (0 : ℝ) s ≤ |s| := max_le (abs_nonneg s) (le_abs_self s)
    nlinarith [le_max_left (0 : ℝ) s, abs_nonneg s]
  · refine ((hasDerivAt_pow 2 t).congr_deriv (by
        rw [max_eq_right ht.le]; norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [max_eq_right (le_of_lt hs)]

private lemma tendsto_inv_mul_sub_of_hasFDerivAt
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : G → ℝ} {D : G →L[ℝ] ℝ} {q₀ : G} {q : ℝ → G} {C : ℝ}
    (hF : HasFDerivAt F D q₀)
    (hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t - q₀‖ ≤ C * t) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (F (q t) - F q₀) - t⁻¹ * D (q t - q₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbigO : (fun t : ℝ ↦ q t - q₀) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hbd] with t ht hq
    rw [Real.norm_of_nonneg (le_of_lt ht)]; exact hq
  have hqt : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
      (by simpa only [id_eq, mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul C)
  have hlo : (fun t : ℝ ↦ F (q t) - F q₀ - D (q t - q₀)) =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t) :=
    (hF.isLittleO.comp_tendsto hqt).trans_isBigO hbigO
  refine hlo.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma hasFDerivAt_penaltyBound {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (c₀ : ℝ) (z : WithLp 2 (E × E)) (q₀ : E × E)
    (hr : 0 < Real.sqrt ((max 0 (φ q₀.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q₀ - z‖ ^ 2)) :
    let r : ℝ := Real.sqrt ((max 0 (φ q₀.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q₀ - z‖ ^ 2)
    let lam : ℝ := max 0 (φ q₀.2 - c₀) / r
    let ν : WithLp 2 (E × E) := r⁻¹ • (WithLp.toLp 2 q₀ - z)
    let p_b : E := -(lam • gradient φ q₀.2 + (WithLp.ofLp ν).2)
    HasFDerivAt
      (fun q : E × E ↦ Real.sqrt ((max 0 (φ q.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q - z‖ ^ 2))
      ((innerSL ℝ (WithLp.ofLp ν).1).comp (.fst ℝ E E) - (innerSL ℝ p_b).comp (.snd ℝ E E))
      q₀ := by
  intro r lam ν p_b
  have hφ_fd : HasFDerivAt (fun q : E × E ↦ φ q.2 - c₀)
      ((innerSL ℝ (gradient φ q₀.2)).comp (.snd ℝ E E)) q₀ :=
    (((hφ.differentiable one_ne_zero q₀.2).hasGradientAt.hasFDerivAt).comp q₀
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q₀))).sub_const c₀
  have hg₁ := (hasDerivAt_max_zero_sq (φ q₀.2 - c₀)).comp_hasFDerivAt q₀ hφ_fd
  let e : (E × E) ≃L[ℝ] WithLp 2 (E × E) := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  have he_sub : HasFDerivAt (fun q : E × E ↦ WithLp.toLp 2 q - z) (e : (E × E) →L[ℝ] _) q₀ :=
    e.hasFDerivAt.sub_const z
  have hg₂ : HasFDerivAt (fun q : E × E ↦ ‖WithLp.toLp 2 q - z‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (WithLp.toLp 2 q₀ - z)).comp (e : (E × E) →L[ℝ] _))) q₀ := by
    have hin := he_sub.inner ℝ he_sub
    have heq : (fun q : E × E ↦ ‖WithLp.toLp 2 q - z‖ ^ 2) =
        fun q ↦ inner ℝ (WithLp.toLp 2 q - z) (WithLp.toLp 2 q - z) := by
      ext q; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    refine hin.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
    ring
  have hrad_pos : 0 < (max 0 (φ q₀.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q₀ - z‖ ^ 2 := by
    by_contra hle; push Not at hle; exact hr.ne' (Real.sqrt_eq_zero_of_nonpos hle)
  refine ((Real.hasDerivAt_sqrt hrad_pos.ne').comp_hasFDerivAt q₀ (hg₁.add hg₂)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_)
  have hν_inner : inner ℝ (WithLp.toLp 2 q₀ - z) (WithLp.toLp 2 (v₁, v₂)) =
      r * (inner ℝ (WithLp.ofLp ν).1 v₁ + inner ℝ (WithLp.ofLp ν).2 v₂) := by
    have h1 : inner ℝ ν (WithLp.toLp 2 (v₁, v₂)) =
        inner ℝ (WithLp.ofLp ν).1 v₁ + inner ℝ (WithLp.ofLp ν).2 v₂ := by
      rw [WithLp.prod_inner_apply]
    rw [← h1]; dsimp only [ν]
    rw [inner_smul_left, RCLike.conj_to_real, mul_inv_cancel_left₀ hr.ne']
  have hsqrt_eq : Real.sqrt ((max 0 (φ q₀.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q₀ - z‖ ^ 2) = r := rfl
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul,
    hsqrt_eq, ContinuousLinearEquiv.coe_coe, e, WithLp.prodContinuousLinearEquiv_symm_apply,
    hν_inner]
  dsimp only [p_b, lam]
  rw [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp [hr0]; ring

private lemma initial_variation_bound_of_ekeland {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L a b δ : ℝ} (hab : a ≤ b) (hf : IsRegularControlField f M L)
    (hδ : 0 < δ) {y p_b : E} {u : EkelandControl a b U} {p : ℝ → E} {ν₁ : E} {F : E × E → ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab y u s).adjoint (p s))
    (hF_deriv : HasFDerivAt F
      ((innerSL ℝ ν₁).comp (.fst ℝ E E) - (innerSL ℝ p_b).comp (.snd ℝ E E))
      (y, controlTraj hf hab y u b))
    (hEk : ∀ y' : E,
      F (y, controlTraj hf hab y u b) ≤ F (y', controlTraj hf hab y' u b) + δ * dist y' y) :
    ‖ν₁ - p a‖ ≤ δ := by
  set x := controlTraj hf hab y u
  have hdir : ∀ δy : E, -δ * ‖δy‖ ≤ inner ℝ (ν₁ - p a) δy := by
    intro δy
    let q : ℝ → E × E := fun t ↦ (y + t • δy, controlTraj hf hab (y + t • δy) u b)
    let C₁ : ℝ := max ‖δy‖ (‖δy‖ * Real.exp (L * (b - a)))
    have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t - (y, x b)‖ ≤ C₁ * t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      have h1 : ‖(y + t • δy) - y‖ = t * ‖δy‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      have h2 := norm_controlTraj_sub_le hf hab (y + t • δy) y u u b (right_mem_Icc.mpr hab)
      rw [dist_self, mul_zero, add_zero, h1] at h2
      rw [Prod.norm_def]
      exact max_le
        (by change ‖(y + t • δy) - y‖ ≤ C₁ * t
            rw [h1]; nlinarith [le_max_left ‖δy‖ (‖δy‖ * Real.exp (L * (b - a)))])
        (h2.trans (by nlinarith [le_max_right ‖δy‖ (‖δy‖ * Real.exp (L * (b - a)))]))
    have hrem := tendsto_inv_mul_sub_of_hasFDerivAt hF_deriv hbd
    have hlin : Tendsto (fun t : ℝ ↦
        t⁻¹ * (((innerSL ℝ ν₁).comp (.fst ℝ E E) - (innerSL ℝ p_b).comp (.snd ℝ E E))
          (q t - (y, x b))))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (ν₁ - p a) δy)) := by
      have hinit := tendsto_inner_initial_variation hf hab y δy p_b u hp_cont hp_sol
      have hlim := tendsto_const_nhds (x := inner ℝ ν₁ δy) |>.sub hinit
      rw [← inner_sub_left] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change inner ℝ ν₁ δy - t⁻¹ * inner ℝ p_b (controlTraj hf hab (y + t • δy) u b - x b) =
        t⁻¹ * (inner ℝ ν₁ ((y + t • δy) - y) -
          inner ℝ p_b (controlTraj hf hab (y + t • δy) u b - x b))
      rw [add_sub_cancel_left, inner_smul_right, mul_sub, inv_mul_cancel_left₀ (ne_of_gt ht)]
    have hF_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (q t) - F (y, x b)))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (ν₁ - p a) δy)) := by
      simpa only [zero_add, sub_add_cancel] using hrem.add hlin
    refine ge_of_tendsto hF_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdist : dist (y + t • δy) y = t * ‖δy‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    have h1 : -δ * (t * ‖δy‖) ≤ F (q t) - F (y, x b) := by
      have h := hEk (y + t • δy); rw [hdist] at h; linarith
    exact (le_of_eq (by field_simp [ne_of_gt ht])).trans
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt ht)))
  have hneg := hdir (-(ν₁ - p a))
  rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at hneg
  by_cases hv : ‖ν₁ - p a‖ = 0
  · rw [hv]; exact hδ.le
  · have hv_pos : 0 < ‖ν₁ - p a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    nlinarith

private lemma needle_variation_bound_of_ekeland {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L a b δ : ℝ} (hab : a ≤ b) (hf : IsRegularControlField f M L)
    (hδ : 0 < δ) {y p_b : E} {u : EkelandControl a b U} {p : ℝ → E} {ν₁ : E} {F : E × E → ℝ}
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p_b + ∫ s in t..b, (controlJacobian hf hab y u s).adjoint (p s))
    (hF_deriv : HasFDerivAt F
      ((innerSL ℝ ν₁).comp (.fst ℝ E E) - (innerSL ℝ p_b).comp (.snd ℝ E E))
      (y, controlTraj hf hab y u b))
    (hEk : ∀ u' : EkelandControl a b U,
      F (y, controlTraj hf hab y u b) ≤ F (y, controlTraj hf hab y u' b) + δ * dist u' u) :
    ∀ᵐ τ ∂volume.restrict (Icc a b), ∀ v : U,
      inner ℝ (p τ)
        (f (controlTraj hf hab y u τ, v) - f (controlTraj hf hab y u τ, u.rep τ)) ≤ δ := by
  set x := controlTraj hf hab y u
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_forall_tendsto_inner_needle_variation hf hab y p_b u hp_cont hp_sol]
    with τ hτ v
  let q : ℝ → E × E := fun t ↦ (y, controlTraj hf hab y (u.needle τ t v) b)
  let C₂ : ℝ := 2 * M * Real.exp (L * (b - a))
  have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖q t - (y, x b)‖ ≤ C₂ * t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h2 := norm_controlTraj_sub_le hf hab y y (u.needle τ t v) u b (right_mem_Icc.mpr hab)
    rw [sub_self, norm_zero, zero_add] at h2
    have hdn : dist (u.needle τ t v) u ≤ t :=
      (u.dist_needle_le τ t v).trans_eq (max_eq_left (le_of_lt ht))
    rw [Prod.norm_def, Prod.mk_sub_mk, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
    exact h2.trans (by
      calc 2 * M * dist (u.needle τ t v) u * Real.exp (L * (b - a))
        _ ≤ 2 * M * t * Real.exp (L * (b - a)) := by gcongr; linarith [hf.nonneg_bound]
        _ = C₂ * t := by dsimp only [C₂]; ring)
  have hrem := tendsto_inv_mul_sub_of_hasFDerivAt hF_deriv hbd
  have hlin : Tendsto (fun t : ℝ ↦
      t⁻¹ * (((innerSL ℝ ν₁).comp (.fst ℝ E E) - (innerSL ℝ p_b).comp (.snd ℝ E E))
        (q t - (y, x b))))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(inner ℝ (p τ) (f (x τ, v) - f (x τ, u.rep τ))))) := by
    refine (hτ v).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    change -(t⁻¹ * inner ℝ p_b (controlTraj hf hab y (u.needle τ t v) b - x b)) =
      t⁻¹ * (inner ℝ ν₁ (y - y) - inner ℝ p_b (controlTraj hf hab y (u.needle τ t v) b - x b))
    rw [sub_self, inner_zero_right, zero_sub, mul_neg]
  have hF_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (F (q t) - F (y, x b)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(inner ℝ (p τ) (f (x τ, v) - f (x τ, u.rep τ))))) := by
    simpa only [zero_add, sub_add_cancel] using hrem.add hlin
  have hge : -δ ≤ -(inner ℝ (p τ) (f (x τ, v) - f (x τ, u.rep τ))) := by
    refine ge_of_tendsto hF_tend ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hdn : dist (u.needle τ t v) u ≤ t :=
      (u.dist_needle_le τ t v).trans_eq (max_eq_left (le_of_lt ht))
    have h1 : -(δ * t) ≤ F (q t) - F (y, x b) := by
      linarith [hEk (u.needle τ t v), mul_le_mul_of_nonneg_left hdn hδ.le]
    exact (le_of_eq (by field_simp [ne_of_gt ht])).trans
      (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt ht)))
  linarith

private lemma ekeland_step_multipliers {U : Type*} [TopologicalSpace U] [PseudoMetrizableSpace U]
    {f : E × U → E} {M L a b : ℝ} (hab : a < b) (hf : IsRegularControlField f M L)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {C : Set (WithLp 2 (E × E))} (hC : IsClosed C)
    (x₀ : E) (u_bar : EkelandControl a b U)
    (h_feas : WithLp.toLp 2 (controlTraj hf hab.le x₀ u_bar a,
      controlTraj hf hab.le x₀ u_bar b) ∈ C)
    (h_opt : ∀ (y₀ : E) (u : EkelandControl a b U),
      WithLp.toLp 2 (y₀, controlTraj hf hab.le y₀ u b) ∈ C →
        φ (controlTraj hf hab.le x₀ u_bar b) ≤ φ (controlTraj hf hab.le y₀ u b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (y : E) (u : EkelandControl a b U) (z : WithLp 2 (E × E)) (lam : ℝ)
      (ν : WithLp 2 (E × E)) (p : ℝ → E),
      dist y x₀ ≤ δ ∧ dist u u_bar ≤ δ ∧ z ∈ C ∧
      ‖WithLp.toLp 2 (y, controlTraj hf hab.le y u b) - z‖ ≤ δ ^ 2 ∧
      0 ≤ lam ∧ lam ^ 2 + ‖ν‖ ^ 2 = 1 ∧
      ν ∈ VariationalAnalysis.innerFrechetNormalCone C z ∧
      AbsolutelyContinuousOnInterval p a b ∧
      p b = -(lam • gradient φ (controlTraj hf hab.le y u b) + (WithLp.ofLp ν).2) ∧
      (∀ t ∈ Icc a b,
        p t = p b + ∫ s in t..b, (controlJacobian hf hab.le y u s).adjoint (p s)) ∧
      ‖(WithLp.ofLp ν).1 - p a‖ ≤ δ ∧
      ∀ᵐ τ ∂volume.restrict (Icc a b), ∀ v : U,
        inner ℝ (p τ)
          (f (controlTraj hf hab.le y u τ, v) - f (controlTraj hf hab.le y u τ, u.rep τ)) ≤ δ := by
  let x_bar := controlTraj hf hab.le x₀ u_bar
  let ε : ℝ := δ ^ 2
  have hε : 0 < ε := sq_pos_of_pos hδ
  have hC_ne : C.Nonempty := ⟨_, h_feas⟩
  let toW : E × EkelandControl a b U → WithLp 2 (E × E) :=
    fun q ↦ WithLp.toLp 2 (q.1, controlTraj hf hab.le q.1 q.2 b)
  let c₀ : ℝ := φ (x_bar b) - ε
  let J : E × EkelandControl a b U → ℝ := fun q ↦
    Real.sqrt ((max 0 (φ (controlTraj hf hab.le q.1 q.2 b) - c₀)) ^ 2 +
      (Metric.infDist (toW q) C) ^ 2)
  have hJ_cont : Continuous J := by
    have htraj := continuous_controlTraj_eval hf hab.le (right_mem_Icc.mpr hab.le)
    have htoW : Continuous toW :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.comp (continuous_fst.prodMk htraj)
    exact Real.continuous_sqrt.comp
      (((continuous_const.max ((hφ.continuous.comp htraj).sub continuous_const)).pow 2).add
        ((Metric.continuous_infDist_pt C).comp htoW |>.pow 2))
  have hJ_pos : ∀ q, 0 < J q := fun q ↦ by
    refine Real.sqrt_pos.mpr ?_
    by_cases hd : Metric.infDist (toW q) C = 0
    · have hge := h_opt q.1 q.2 ((hC.mem_iff_infDist_zero hC_ne).mpr hd)
      have hpos : 0 < max 0 (φ (controlTraj hf hab.le q.1 q.2 b) - c₀) :=
        lt_max_of_lt_right (by dsimp only [c₀]; linarith)
      positivity
    · have hd_pos : 0 < Metric.infDist (toW q) C :=
        lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd)
      positivity
  have hJ_bar : J (x₀, u_bar) = ε := by
    have hmem : toW (x₀, u_bar) ∈ C := by simpa only [toW, x_bar, controlTraj_initial] using h_feas
    have hdiff : φ (controlTraj hf hab.le x₀ u_bar b) - c₀ = ε := by dsimp only [c₀, x_bar]; ring
    simp only [J, hdiff, max_eq_right hε.le, Metric.infDist_zero_of_mem hmem,
      sq, mul_zero, add_zero, Real.sqrt_mul_self hε.le]
  have hJ_bdd : BddBelow (range J) := ⟨0, by rintro _ ⟨q, rfl⟩; exact Real.sqrt_nonneg _⟩
  obtain ⟨⟨y, u⟩, hEk_le, hEk_min⟩ :=
    hJ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hJ_bdd hδ (x₀, u_bar)
  have hEk_all : ∀ q, J (y, u) ≤ J q + δ * dist q (y, u) := fun q ↦ by
    by_cases hq : q = (y, u)
    · rw [hq, dist_self, mul_zero, add_zero]
    · exact (hEk_min q hq).le
  have hJ_le_ε : J (y, u) ≤ ε := by
    linarith [hEk_le, hJ_bar, mul_nonneg hδ.le (dist_nonneg (x := (y, u)) (y := (x₀, u_bar)))]
  have hdist_le_δ : dist (y, u) (x₀, u_bar) ≤ δ := by nlinarith [hEk_le, hJ_bar, (hJ_pos (y, u)).le]
  let x := controlTraj hf hab.le y u
  let w : WithLp 2 (E × E) := WithLp.toLp 2 (y, x b)
  obtain ⟨z, hzC, hzw, hfrechet⟩ :=
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hC hC_ne w
  let F : E × E → ℝ := fun q ↦ Real.sqrt ((max 0 (φ q.2 - c₀)) ^ 2 + ‖WithLp.toLp 2 q - z‖ ^ 2)
  have hF_eq : F (y, x b) = J (y, u) := by dsimp only [F, J, toW, x]; rw [hzw]
  have hJ_le_F : ∀ q : E × EkelandControl a b U,
      J q ≤ F (q.1, controlTraj hf hab.le q.1 q.2 b) := fun q ↦
    Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ Metric.infDist_nonneg
      (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hzC) 2))
  let r : ℝ := F (y, x b)
  have hr : 0 < r := by dsimp only [r]; rw [hF_eq]; exact hJ_pos (y, u)
  have hzw_le : ‖w - z‖ ≤ ε := by
    rw [hzw]
    have hsq : (Metric.infDist w C) ^ 2 ≤ r ^ 2 := by
      dsimp only [r]; rw [hF_eq]; dsimp only [J, toW, x, w]
      rw [Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg (max 0 (φ (controlTraj hf hab.le y u b) - c₀))]
    nlinarith [Metric.infDist_nonneg (x := w) (s := C), hF_eq, hJ_le_ε]
  let lam : ℝ := max 0 (φ (x b) - c₀) / r
  let ν : WithLp 2 (E × E) := r⁻¹ • (w - z)
  have hsphere : lam ^ 2 + ‖ν‖ ^ 2 = 1 := by
    have hr_sq : (max 0 (φ (x b) - c₀)) ^ 2 + ‖w - z‖ ^ 2 = r ^ 2 := by
      dsimp only [r, F, w]; rw [Real.sq_sqrt (by positivity)]
    dsimp only [lam, ν]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    field_simp [hr.ne']; linarith [hr_sq]
  let p_b : E := -(lam • gradient φ (x b) + (WithLp.ofLp ν).2)
  obtain ⟨p, hp_ac, hpb_eq, hp_sol, _, _⟩ := existsUnique_controlAdjoint hf hab.le y u p_b
  have hp_cont : ContinuousOn p (Icc a b) := hp_ac.continuousOn.mono (by rw [uIcc_of_le hab.le])
  have hF_deriv := hasFDerivAt_penaltyBound hφ c₀ z (y, x b) hr
  have hpa_bound := initial_variation_bound_of_ekeland hab.le hf hδ hp_cont hp_sol hF_deriv
    fun y' ↦ by
      have h := (hEk_all (y', u)).trans (add_le_add (hJ_le_F (y', u)) le_rfl)
      rwa [← hF_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
  have hneedle_ae := needle_variation_bound_of_ekeland hab.le hf hδ hp_cont hp_sol hF_deriv
    fun u' ↦ by
      have h := (hEk_all (y, u')).trans (add_le_add (hJ_le_F (y, u')) le_rfl)
      rwa [← hF_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at h
  exact ⟨y, u, z, lam, ν, p, (le_max_left _ _).trans hdist_le_δ,
    (le_max_right _ _).trans hdist_le_δ, hzC, hzw_le, div_nonneg (le_max_left _ _) hr.le, hsphere,
    VariationalAnalysis.smul_mem_innerFrechetNormalCone (inv_nonneg.mpr hr.le) hfrechet, hp_ac,
    hpb_eq, fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht, hpa_bound, hneedle_ae⟩

private lemma ae_eventually_eq_of_dist_le_pow {U : Type*} [TopologicalSpace U] {a b : ℝ}
    {u : ℕ → EkelandControl a b U} {u_bar : EkelandControl a b U}
    (hdist : ∀ n, dist (u n) u_bar ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᶠ n in atTop, (u n).rep t = u_bar.rep t := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let A : ℕ → Set ℝ := fun n ↦ {t | (u n).rep t ≠ u_bar.rep t}
  have hfin : ∀ s : Set ℝ, μ s ≠ ⊤ := fun s ↦
    ((measure_mono (subset_univ s)).trans_lt
      (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)).ne
  have hμA : ∀ n, μ (A n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    rw [← ENNReal.ofReal_toReal (hfin (A n))]
    exact (ENNReal.ofReal_le_ofReal (hdist n)).trans_eq (by
      rw [ENNReal.ofReal_pow (by positivity), one_div,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat])
  have hsum : ∑' n, μ (A n) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.mpr (by norm_num))
      (tsum_le_tsum hμA)
  rw [ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) (MeasureTheory.measure_limsup_atTop_eq_zero hsum)
  rw [mem_ofPred_eq, eventually_atTop] at ht; push Not at ht
  simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro m; obtain ⟨n, hn, hne⟩ := ht m; exact ⟨n, hn, hne⟩

private lemma tendsto_adjoint_of_tendsto_control {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L a b : ℝ} (hab : a ≤ b) (hf : IsRegularControlField f M L)
    {y : ℕ → E} {x₀ : E} {u : ℕ → EkelandControl a b U} {u_bar : EkelandControl a b U}
    {p_seq : ℕ → ℝ → E} {p : ℝ → E}
    (hy : Tendsto y atTop (𝓝 x₀)) (hu : Tendsto u atTop (𝓝 u_bar))
    (hae_u : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᶠ n in atTop, (u n).rep t = u_bar.rep t)
    (hp_seq_cont : ∀ n, ContinuousOn (p_seq n) (Icc a b))
    (hp_seq_sol : ∀ n, ∀ t ∈ Icc a b, p_seq n t = p_seq n b +
      ∫ s in t..b, (controlJacobian hf hab (y n) (u n) s).adjoint (p_seq n s))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_sol : ∀ t ∈ Icc a b,
      p t = p b + ∫ s in t..b, (controlJacobian hf hab x₀ u_bar s).adjoint (p s))
    (hpb : Tendsto (fun n ↦ p_seq n b) atTop (𝓝 (p b))) :
    ∀ t ∈ Icc a b, Tendsto (fun n ↦ p_seq n t) atTop (𝓝 (p t)) := by
  let A_bar := controlJacobian hf hab x₀ u_bar
  let A_seq : ℕ → ℝ → E →L[ℝ] E := fun n ↦ controlJacobian hf hab (y n) (u n)
  let g : ℕ → ℝ → ℝ := fun n s ↦ ‖(A_seq n s).adjoint (p s) - (A_bar s).adjoint (p s)‖
  obtain ⟨Kp, hKp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  let K : ℝ := max Kp 0
  have hp_bd : ∀ s ∈ Icc a b, ‖p s‖ ≤ K := fun s hs ↦ (hKp s hs).trans (le_max_left Kp 0)
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Icc a b)) := fun n ↦ by
    have hcar1 := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hf hab (y n) (u n))
      (integrableOn_norm_controlJacobian hf hab (y n) (u n)) (integrableOn_zero (μ := volume))
    have hcar2 := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hf hab x₀ u_bar)
      (integrableOn_norm_controlJacobian hf hab x₀ u_bar) (integrableOn_zero (μ := volume))
    have h1 : AEStronglyMeasurable (fun s ↦ (A_seq n s).adjoint (p s))
        (volume.restrict (Icc a b)) :=
      (hcar1.integrableOn_comp hp_cont).aestronglyMeasurable.neg.congr
        (Eventually.of_forall fun s ↦ by simp [A_seq])
    have h2 : AEStronglyMeasurable (fun s ↦ (A_bar s).adjoint (p s))
        (volume.restrict (Icc a b)) :=
      (hcar2.integrableOn_comp hp_cont).aestronglyMeasurable.neg.congr
        (Eventually.of_forall fun s ↦ by simp [A_bar])
    exact (h1.sub h2).norm
  have hg_dom : ∀ n, ∀ᵐ s ∂volume.restrict (Icc a b), ‖g n s‖ ≤ 2 * L * K := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 : ‖(A_seq n s).adjoint (p s)‖ ≤ L * K :=
      ((A_seq n s).adjoint.le_opNorm (p s)).trans (mul_le_mul
        (by rw [LinearIsometryEquiv.norm_map]; exact norm_controlJacobian_le hf hab (y n) (u n) s)
        (hp_bd s hs) (norm_nonneg _) hf.nonneg_lip)
    have h2 : ‖(A_bar s).adjoint (p s)‖ ≤ L * K :=
      ((A_bar s).adjoint.le_opNorm (p s)).trans (mul_le_mul
        (by rw [LinearIsometryEquiv.norm_map]; exact norm_controlJacobian_le hf hab x₀ u_bar s)
        (hp_bd s hs) (norm_nonneg _) hf.nonneg_lip)
    linarith [norm_sub_le ((A_seq n s).adjoint (p s)) ((A_bar s).adjoint (p s))]
  have hg_ae : ∀ᵐ s ∂volume.restrict (Icc a b), Tendsto (fun n ↦ g n s) atTop (𝓝 0) := by
    filter_upwards [hae_u, ae_restrict_mem measurableSet_Icc] with s hs_u hs
    have hx_tend : Tendsto (fun n ↦ controlTraj hf hab (y n) (u n) s) atTop
        (𝓝 (controlTraj hf hab x₀ u_bar s)) :=
      ((continuous_controlTraj_eval hf hab hs).tendsto (x₀, u_bar)).comp (hy.prodMk_nhds hu)
    have hA_tend : Tendsto (fun n ↦ A_seq n s) atTop (𝓝 (A_bar s)) := by
      refine ((hf.continuous_fderiv.tendsto (controlTraj hf hab x₀ u_bar s, u_bar.rep s)).comp
        (hx_tend.prodMk_nhds tendsto_const_nhds)).congr' ?_
      filter_upwards [hs_u] with n hn
      simp only [Function.comp_def, A_seq, controlJacobian_def, hn]
    exact tendsto_iff_norm_sub_tendsto_zero.mp
      ((((ContinuousLinearMap.apply ℝ E (p s)).continuous.comp
        ContinuousLinearMap.adjoint.continuous).tendsto (A_bar s)).comp hA_tend)
  have hint_zero : Tendsto (fun n ↦ ∫ s in Icc a b, g n s) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * L * K) hg_meas
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) hg_dom hg_ae
  have hbound : ∀ n, ∀ t ∈ Icc a b,
      ‖p_seq n t - p t‖ ≤ (‖p_seq n b - p b‖ + ∫ s in Icc a b, g n s) * Real.exp (L * (b - a)) := by
    intro n t ht
    have hcar_n := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hf hab (y n) (u n))
      (integrableOn_norm_controlJacobian hf hab (y n) (u n)) (integrableOn_zero (μ := volume))
    have hcar_bar := ODE.isCaratheodoryLipschitzOn_neg_adjoint hab
      (aestronglyMeasurable_controlJacobian hf hab x₀ u_bar)
      (integrableOn_norm_controlJacobian hf hab x₀ u_bar) (integrableOn_zero (μ := volume))
    have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral
      (f₁ := fun s q ↦ -(A_seq n s).adjoint q - 0) (f₂ := fun s q ↦ -(A_bar s).adjoint q - 0)
      hcar_n (hp_seq_cont n) hp_cont (hcar_bar.integrableOn_comp hp_cont)
      (fun r hr ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_seq_sol n r hr)
      (fun r hr ↦ by
        simp only [sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]
        exact hp_sol r hr) t ht
    have hg_int : IntegrableOn (g n) (Icc a b) :=
      (integrableOn_const (C := 2 * L * K) (hs := measure_Icc_lt_top.ne)).mono'
        (hg_meas n) (hg_dom n)
    have hsub_int : (∫ s in t..b, ‖-(A_seq n s).adjoint (p s) - 0 -
        (-(A_bar s).adjoint (p s) - 0)‖) ≤ ∫ s in Icc a b, g n s := by
      have heq : (fun s ↦ ‖-(A_seq n s).adjoint (p s) - 0 - (-(A_bar s).adjoint (p s) - 0)‖) =
          g n := by ext s; simp only [g, sub_zero, neg_sub_neg, norm_sub_rev]
      rw [heq, intervalIntegral.integral_of_le ht.2]
      exact setIntegral_mono_set hg_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun s hs ↦ ⟨ht.1.trans hs.1.le, hs.2⟩)
    have hexp_le : Real.exp (∫ s in t..b, ‖A_seq n s‖) ≤ Real.exp (L * (b - a)) := by
      refine Real.exp_le_exp.mpr ?_
      have hint_L : (∫ s in t..b, ‖A_seq n s‖) ≤ ∫ _ in t..b, L :=
        intervalIntegral.integral_mono_on ht.2
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
            ((integrableOn_norm_controlJacobian hf hab (y n) (u n)).mono_set
              (Icc_subset_Icc_left ht.1)))
          intervalIntegrable_const (fun s _ ↦ norm_controlJacobian_le hf hab (y n) (u n) s)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_L
      exact hint_L.trans (by nlinarith [hf.nonneg_lip, ht.1])
    exact hgr.trans (mul_le_mul (add_le_add le_rfl hsub_int) hexp_le (Real.exp_nonneg _)
      (add_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)))
  intro t ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n t ht) ?_
  simpa only [add_zero, zero_mul] using
    ((tendsto_iff_norm_sub_tendsto_zero.mp hpb).add hint_zero).mul_const (Real.exp (L * (b - a)))

end FixedHorizonHelpers

/-! ### Fixed-Horizon Nonlinear Pontryagin Maximum Principle -/

section FixedHorizonPMP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Type*} [TopologicalSpace U] [PseudoMetrizableSpace U]

/-- **Fixed-Horizon Nonlinear Pontryagin Maximum Principle.**
For a regular autonomous $C^1$ controlled vector field `f : E × U → E` on a pseudometrizable
control space `U`, $C^1$ terminal cost `φ : E → ℝ`, closed endpoint constraint set
`C ⊆ WithLp 2 (E × E)`, and optimal pair `(x₀, u_bar)` on `[a, b]` (`a < b`), there exist a cost
multiplier `lam ≥ 0` and an absolutely continuous backward adjoint `p : ℝ → E` satisfying
nontriviality `lam + ‖p b‖ ≠ 0`, the backward adjoint integral equation, Mordukhovich
limiting-normal transversality at `(x_bar a, x_bar b)`, and a.e. Hamiltonian maximization on
`[a, b]`. -/
theorem pontryagin_maximum_principle_fixedHorizon
    {f : E × U → E} {M L a b : ℝ} (hab : a < b) (hf : IsRegularControlField f M L)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {C : Set (WithLp 2 (E × E))} (hC : IsClosed C)
    (x₀ : E) (u_bar : EkelandControl a b U)
    (h_feas : WithLp.toLp 2 (controlTraj hf hab.le x₀ u_bar a,
      controlTraj hf hab.le x₀ u_bar b) ∈ C)
    (h_opt : ∀ (y₀ : E) (u : EkelandControl a b U),
      WithLp.toLp 2 (y₀, controlTraj hf hab.le y₀ u b) ∈ C →
        φ (controlTraj hf hab.le x₀ u_bar b) ≤ φ (controlTraj hf hab.le y₀ u b)) :
    ∃ (lam : ℝ) (p : ℝ → E),
      0 ≤ lam ∧ lam + ‖p b‖ ≠ 0 ∧ AbsolutelyContinuousOnInterval p a b ∧
      (∀ t ∈ Icc a b,
        p t = p b + ∫ s in t..b, (controlJacobian hf hab.le x₀ u_bar s).adjoint (p s)) ∧
      WithLp.toLp 2 (p a, -(p b) - lam • gradient φ (controlTraj hf hab.le x₀ u_bar b)) ∈
        VariationalAnalysis.innerLimitingNormalCone C
          (WithLp.toLp 2 (controlTraj hf hab.le x₀ u_bar a,
            controlTraj hf hab.le x₀ u_bar b)) ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
        inner ℝ (p t) (f (controlTraj hf hab.le x₀ u_bar t, v)) ≤
          inner ℝ (p t) (f (controlTraj hf hab.le x₀ u_bar t, u_bar.rep t)) := by
  let x_bar := controlTraj hf hab.le x₀ u_bar
  let δ : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  choose y_s u_s z_s lam_s ν_s p_s hy_d hu_d hz_C hzw_d hlam_nn hsphere_s hν_cone
    hp_ac_s hpb_s hp_sol_s hpa_d hneedle_s using
    fun k : ℕ ↦ ekeland_step_multipliers hab hf hφ hC x₀ u_bar h_feas h_opt
      (show 0 < δ k by dsimp only [δ]; positivity)
  have hmem_ball : ∀ k : ℕ, (lam_s k, ν_s k) ∈
      Metric.closedBall (0 : ℝ × WithLp 2 (E × E)) 1 := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      abs_of_nonneg (hlam_nn k)]
    have hsq := hsphere_s k
    exact max_le (by nlinarith [hlam_nn k, sq_nonneg ‖ν_s k‖])
      (by nlinarith [norm_nonneg (ν_s k), sq_nonneg (lam_s k)])
  obtain ⟨⟨lam, ν⟩, _, σ, hσ_mono, hσ_tend⟩ :=
    (isCompact_closedBall (0 : ℝ × WithLp 2 (E × E)) 1).tendsto_subseq hmem_ball
  have hpow2 : StrictMono (fun n : ℕ ↦ 2 ^ n) :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  let κ : ℕ → ℕ := fun n ↦ σ (2 ^ n)
  have hδ_pow : ∀ n, δ (κ n) ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [δ]; rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : ((2 ^ n : ℕ) : ℝ) ≤ (κ n : ℝ) := by exact_mod_cast hσ_mono.id_le (2 ^ n)
    push_cast at h1; linarith
  have hδ_tend : Tendsto (fun n ↦ δ (κ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ by dsimp only [δ]; positivity) hδ_pow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hlam_tend : Tendsto (fun n ↦ lam_s (κ n)) atTop (𝓝 lam) :=
    ((continuous_fst.tendsto (lam, ν)).comp hσ_tend).comp hpow2.tendsto_atTop
  have hν_tend : Tendsto (fun n ↦ ν_s (κ n)) atTop (𝓝 ν) :=
    ((continuous_snd.tendsto (lam, ν)).comp hσ_tend).comp hpow2.tendsto_atTop
  have hlam_nonneg : 0 ≤ lam := ge_of_tendsto' hlam_tend fun n ↦ hlam_nn (κ n)
  have hsphere : lam ^ 2 + ‖ν‖ ^ 2 = 1 :=
    tendsto_nhds_unique ((hlam_tend.pow 2).add (hν_tend.norm.pow 2))
      (tendsto_const_nhds.congr fun n ↦ (hsphere_s (κ n)).symm)
  have hy_tend : Tendsto (fun n ↦ y_s (κ n)) atTop (𝓝 x₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hy_d (κ n)) hδ_tend)
  have hu_tend : Tendsto (fun n ↦ u_s (κ n)) atTop (𝓝 u_bar) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hu_d (κ n)) hδ_tend)
  have hae_u : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ᶠ n in atTop, (u_s (κ n)).rep t = u_bar.rep t :=
    ae_eventually_eq_of_dist_le_pow fun n ↦ (hu_d (κ n)).trans (hδ_pow n)
  have hxb_tend : Tendsto (fun n ↦ controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) b) atTop
      (𝓝 (x_bar b)) :=
    ((continuous_controlTraj_eval hf hab.le (right_mem_Icc.mpr hab.le)).tendsto (x₀, u_bar)).comp
      (hy_tend.prodMk_nhds hu_tend)
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let p_b : E := -(lam • gradient φ (x_bar b) + (WithLp.ofLp ν).2)
  obtain ⟨p, hp_ac, hpb_eq, hp_sol, _, _⟩ := existsUnique_controlAdjoint hf hab.le x₀ u_bar p_b
  have hp_cont : ContinuousOn p (Icc a b) := hp_ac.continuousOn.mono (by rw [uIcc_of_le hab.le])
  have hpb_tend : Tendsto (fun n ↦ p_s (κ n) b) atTop (𝓝 (p b)) := by
    rw [hpb_eq]
    have hν2 : Tendsto (fun n ↦ (WithLp.ofLp (ν_s (κ n))).2) atTop (𝓝 (WithLp.ofLp ν).2) :=
      ((continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous).tendsto ν).comp
        hν_tend
    exact (((hlam_tend.smul ((hgrad_cont.tendsto (x_bar b)).comp hxb_tend)).add hν2).neg).congr
      fun n ↦ (hpb_s (κ n)).symm
  have hp_tend : ∀ t ∈ Icc a b, Tendsto (fun n ↦ p_s (κ n) t) atTop (𝓝 (p t)) :=
    tendsto_adjoint_of_tendsto_control hab.le hf hy_tend hu_tend hae_u
      (fun n ↦ (hp_ac_s (κ n)).continuousOn.mono (by rw [uIcc_of_le hab.le]))
      (fun n ↦ hp_sol_s (κ n)) hp_cont (fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht) hpb_tend
  have hν_eq : ν = WithLp.toLp 2 (p a, -(p b) - lam • gradient φ (x_bar b)) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ E E).injective; ext
    · have hν1 : Tendsto (fun n ↦ (WithLp.ofLp (ν_s (κ n))).1) atTop (𝓝 (WithLp.ofLp ν).1) :=
        ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E E).continuous).tendsto ν).comp
          hν_tend
      have hdiff_zero : Tendsto (fun n ↦ (WithLp.ofLp (ν_s (κ n))).1 - p_s (κ n) a) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ hpa_d (κ n)) hδ_tend)
      exact sub_eq_zero.mp (tendsto_nhds_unique (hν1.sub (hp_tend a (left_mem_Icc.mpr hab.le)))
        hdiff_zero)
    · change (WithLp.ofLp ν).2 = -(p b) - lam • gradient φ (x_bar b)
      rw [hpb_eq]; dsimp only [p_b]; abel
  have htrans : WithLp.toLp 2 (p a, -(p b) - lam • gradient φ (x_bar b)) ∈
      VariationalAnalysis.innerLimitingNormalCone C (WithLp.toLp 2 (x_bar a, x_bar b)) := by
    have hw_tend : Tendsto (fun n ↦ WithLp.toLp 2
        (y_s (κ n), controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) b)) atTop
        (𝓝 (WithLp.toLp 2 (x_bar a, x_bar b))) := by
      rw [show x_bar a = x₀ from controlTraj_initial hf hab.le x₀ u_bar]
      exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.tendsto
        (x₀, x_bar b)).comp (hy_tend.prodMk_nhds hxb_tend)
    have hdiff_zero : Tendsto (fun n ↦ WithLp.toLp 2
        (y_s (κ n), controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) b) - z_s (κ n)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ hzw_d (κ n)) (by simpa only [zero_pow two_ne_zero] using hδ_tend.pow 2))
    rw [← hν_eq, VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
    exact ⟨fun n ↦ z_s (κ n), fun n ↦ ν_s (κ n), fun n ↦ hz_C (κ n),
      by simpa only [sub_zero, sub_sub_cancel] using hw_tend.sub hdiff_zero, hν_tend,
      fun n ↦ hν_cone (κ n)⟩
  have hnontriv : lam + ‖p b‖ ≠ 0 := by
    intro h0
    have hlam0 : lam = 0 := by linarith [norm_nonneg (p b)]
    have hpb0 : p b = 0 := norm_eq_zero.mp (by linarith)
    have hpa0 : p a = 0 :=
      ODE.eqOn_zero_of_backwardAdjoint_terminal_zero hab.le
        (aestronglyMeasurable_controlJacobian hf hab.le x₀ u_bar)
        (integrableOn_norm_controlJacobian hf hab.le x₀ u_bar) hp_cont
        (fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht) hpb0 a (left_mem_Icc.mpr hab.le)
    have hν0 : ν = 0 := by rw [hν_eq, hpa0, hpb0, hlam0]; simp
    rw [hlam0, hν0] at hsphere; norm_num at hsphere
  have hmax : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
      inner ℝ (p t) (f (x_bar t, v)) ≤ inner ℝ (p t) (f (x_bar t, u_bar.rep t)) := by
    filter_upwards [ae_all_iff.mpr fun n ↦ hneedle_s (κ n), hae_u,
      ae_restrict_mem measurableSet_Icc] with t ht_ineq ht_u ht v
    have hxt : Tendsto (fun n ↦ controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) t) atTop
        (𝓝 (x_bar t)) :=
      ((continuous_controlTraj_eval hf hab.le ht).tendsto (x₀, u_bar)).comp
        (hy_tend.prodMk_nhds hu_tend)
    have hfv : Tendsto (fun n ↦ f (controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) t, v)) atTop
        (𝓝 (f (x_bar t, v))) :=
      (hf.continuous.tendsto (x_bar t, v)).comp (hxt.prodMk_nhds tendsto_const_nhds)
    have hfu : Tendsto (fun n ↦ f (controlTraj hf hab.le (y_s (κ n)) (u_s (κ n)) t,
        (u_s (κ n)).rep t)) atTop (𝓝 (f (x_bar t, u_bar.rep t))) := by
      refine ((hf.continuous.tendsto (x_bar t, u_bar.rep t)).comp
        (hxt.prodMk_nhds tendsto_const_nhds)).congr' ?_
      filter_upwards [ht_u] with n hn; simp only [Function.comp_def, hn]
    have hle : inner ℝ (p t) (f (x_bar t, v) - f (x_bar t, u_bar.rep t)) ≤ 0 :=
      le_of_tendsto_of_tendsto' ((hp_tend t ht).inner (hfv.sub hfu)) hδ_tend fun n ↦ ht_ineq n v
    rw [inner_sub_right] at hle; linarith
  exact ⟨lam, p, hlam_nonneg, hnontriv, hp_ac, fun t ht ↦ by rw [hpb_eq]; exact hp_sol t ht,
    htrans, hmax⟩

end FixedHorizonPMP

/-! ### Time-dilation reduction and Free-Horizon Nonlinear Pontryagin Maximum Principle -/

section FreeHorizonHelpers

private lemma isRegularControlField_dilate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Type*} [TopologicalSpace U]
    {f : E × U → E} {M L : ℝ} (hf : IsRegularControlField f M L) :
    IsRegularControlField
      (fun q : E × (U × Icc (1 / 2 : ℝ) (3 / 2)) ↦ (q.2.2 : ℝ) • f (q.1, q.2.1))
      ((3 / 2) * M) ((3 / 2) * L) := by
  have hfderiv : ∀ (x : E) (vw : U × Icc (1 / 2 : ℝ) (3 / 2)),
      fderiv ℝ (fun y ↦ (vw.2 : ℝ) • f (y, vw.1)) x =
        (vw.2 : ℝ) • fderiv ℝ (fun y ↦ f (y, vw.1)) x := fun x vw ↦
    (((hf.differentiable_state vw.1 x).hasFDerivAt).const_smul (vw.2 : ℝ)).fderiv
  refine ⟨by linarith [hf.nonneg_bound], by linarith [hf.nonneg_lip],
    (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).smul
      (hf.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))),
    fun vw ↦ by dsimp only; exact contDiff_const.smul (hf.contDiff_state vw.1), ?_, ?_, ?_⟩
  · have heq : (fun q : E × (U × Icc (1 / 2 : ℝ) (3 / 2)) ↦
        fderiv ℝ (fun y ↦ (q.2.2 : ℝ) • f (y, q.2.1)) q.1) =
        fun q ↦ (q.2.2 : ℝ) • fderiv ℝ (fun y ↦ f (y, q.2.1)) q.1 := by
      ext q : 1; exact hfderiv q.1 q.2
    rw [heq]
    exact (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).smul
      (hf.continuous_fderiv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
  · intro x vw
    rw [norm_smul, Real.norm_of_nonneg (by linarith [vw.2.property.1])]
    exact mul_le_mul vw.2.property.2 (hf.norm_le x vw.1) (norm_nonneg _) (by norm_num)
  · intro x vw
    rw [hfderiv x vw, norm_smul, Real.norm_of_nonneg (by linarith [vw.2.property.1])]
    exact mul_le_mul vw.2.property.2 (hf.norm_fderiv_le x vw.1) (norm_nonneg _) (by norm_num)

private lemma timeChange_controlTraj_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Type*} [TopologicalSpace U] {f : E × U → E} {M L S_bar : ℝ}
    (hS_bar : 0 < S_bar) (hf : IsRegularControlField f M L)
    (y₀ : E) (u' : EkelandControl 0 S_bar (U × Icc (1 / 2 : ℝ) (3 / 2))) :
    ∃ (S : ℝ) (hS : 0 < S) (u_new : EkelandControl 0 S U),
      controlTraj hf hS.le y₀ u_new S =
        controlTraj (isRegularControlField_dilate hf) hS_bar.le y₀ u' S_bar := by
  let hf' := isRegularControlField_dilate hf
  let v : ℝ → U := fun s ↦ (u'.rep s).1
  let w : ℝ → ℝ := fun s ↦ ((u'.rep s).2 : ℝ)
  have hv_meas : StronglyMeasurable v :=
    continuous_fst.comp_stronglyMeasurable u'.stronglyMeasurable_rep
  have hw_meas : StronglyMeasurable w :=
    (continuous_subtypeVal.comp continuous_snd).comp_stronglyMeasurable u'.stronglyMeasurable_rep
  have hw_lo : ∀ s, (1 / 2 : ℝ) ≤ w s := fun s ↦ (u'.rep s).2.property.1
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by linarith [hw_lo s]
  have hw_int : IntegrableOn w (Icc 0 S_bar) :=
    (integrableOn_const (C := (3 / 2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      hw_meas.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hw_nn s)]; exact (u'.rep s).2.property.2)
  let τ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, w r
  let S : ℝ := τ S_bar
  have hτ_inc : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc 0 S_bar → s₂ ∈ Icc 0 S_bar → s₁ ≤ s₂ →
      (1 / 2 : ℝ) * (s₂ - s₁) ≤ τ s₂ - τ s₁ := fun hs₁ hs₂ h12 ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁.1).mpr
        (hw_int.mono_set (Icc_subset_Icc_right hs₁.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2)))
    have hle := intervalIntegral.integral_mono_on h12 intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
        (hw_int.mono_set (Icc_subset_Icc hs₁.1 hs₂.2))) (fun r _ ↦ hw_lo r)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; dsimp only [τ]; linarith
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hS : 0 < S := by
    have h := hτ_inc (left_mem_Icc.mpr hS_bar.le) (right_mem_Icc.mpr hS_bar.le) hS_bar.le
    rw [hτ0, sub_zero, sub_zero] at h; linarith
  have hτ_strict : StrictMonoOn τ (Icc 0 S_bar) := fun _ hs₁ _ hs₂ h12 ↦ by
    linarith [hτ_inc hs₁ hs₂ h12.le]
  have hτ_cont : ContinuousOn τ (Icc 0 S_bar) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hS_bar.le ▸ hw_int)
    rwa [uIcc_of_le hS_bar.le] at h
  have hτ_st : IsCompactStieltjesOn τ S_bar S :=
    ⟨hS_bar, hS, hτ_strict.monotoneOn, hτ0, rfl, fun s hs ↦
      (hτ_cont s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio S_bar, isOpen_Iio, hs.2, fun _ hx ↦ ⟨hs.1.le.trans hx.2, hx.1.le⟩⟩)⟩
  let σ : ℝ → ℝ := rightInvIcc τ S_bar S
  have hτ_clampedR : ∀ s ∈ Icc 0 S_bar, clampedRightLim τ S_bar S s = τ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact clampedRightLim_of_ge τ hS_bar.le le_rfl
    · rw [clampedRightLim_of_mem_Ico τ S_bar S ⟨hs.1, hs_lt⟩]
      exact ((hτ_cont s hs).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio S_bar, isOpen_Iio, hs_lt,
          fun _ hx ↦ ⟨hs.1.trans hx.2, hx.1.le⟩⟩)).rightLim_eq
  have hmeas_eq : hτ_st.measure =
      (volume.restrict (Icc 0 S_bar)).withDensity (fun s ↦ ENNReal.ofReal (w s)) := by
    let ν : Measure ℝ := (volume.restrict (Icc 0 S_bar)).withDensity (fun s ↦ ENNReal.ofReal (w s))
    have : IsFiniteMeasure hτ_st.measure := hτ_st.isFiniteMeasure
    have : IsFiniteMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn)]
      exact ENNReal.ofReal_lt_top⟩
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [hτ_st.measure_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    by_cases hs0 : s < 0
    · rw [clampedRightLim_of_neg τ S_bar S hs0, ENNReal.ofReal_zero]
      have hemp : Iic s ∩ Icc 0 S_bar = ∅ := by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]; grind
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
    · push Not at hs0
      by_cases hsS : s ≤ S_bar
      · rw [hτ_clampedR s ⟨hs0, hsS⟩]
        have hinter : Iic s ∩ Icc 0 S_bar = Icc 0 s := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
        rw [hinter, ← ofReal_integral_eq_lintegral_ofReal
          (hw_int.mono_set (Icc_subset_Icc_right hsS)) (Eventually.of_forall hw_nn),
          ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hs0]
      · push Not at hsS
        rw [clampedRightLim_of_ge τ hS_bar.le hsS.le]
        have hinter : Iic s ∩ Icc 0 S_bar = Icc 0 S_bar := by
          ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc]; grind
        rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall hw_nn),
          ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hS_bar.le]
  let u_new : EkelandControl 0 S U :=
    EkelandControl.mk (fun r ↦ v (σ r))
      (hv_meas.comp_measurable hτ_st.measurable_rightInvIcc).aestronglyMeasurable
  let x' := controlTraj hf' hS_bar.le y₀ u'
  let y : ℝ → E := fun r ↦ x' (σ r)
  have hy_cont : ContinuousOn y (Icc 0 S) :=
    (continuousOn_controlTraj hf' hS_bar.le y₀ u').comp
      (hτ_st.continuousOn_rightInvIcc_Icc_iff_strictMonoOn.mpr hτ_strict)
      fun r _ ↦ hτ_st.rightInvIcc_mem_Icc r
  have hy_sol : ∀ r ∈ Icc 0 S, y r = y₀ + ∫ t in (0 : ℝ)..r, f (y t, u_new.rep t) := by
    intro r hr
    let s : ℝ := σ r
    have hs : s ∈ Icc 0 S_bar := hτ_st.rightInvIcc_mem_Icc r
    have hτs : τ s = r := hτ_st.apply_rightInvIcc_eq_of_continuousWithinAt hr (hτ_cont s hs)
    have hF_meas : AEStronglyMeasurable (fun q ↦ f (x' q, v q))
        (hτ_st.measure.restrict (Icc 0 s)) := by
      have hsm : AEStronglyMeasurable (fun q ↦ f (x' q, v q)) (volume.restrict (Icc 0 s)) :=
        hf.continuous.comp_aestronglyMeasurable
          (((continuousOn_controlTraj hf' hS_bar.le y₀ u').mono
            (Icc_subset_Icc_right hs.2)).aestronglyMeasurable measurableSet_Icc |>.prodMk
              hv_meas.aestronglyMeasurable)
      rw [hmeas_eq, restrict_withDensity measurableSet_Icc,
        Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hs.2)]
      exact hsm.mono_ac (withDensity_absolutelyContinuous _ _)
    have htc := hτ_st.setIntegral_Icc_subinterval_rightInvIcc_eq (F := fun q ↦ f (x' q, v q))
      (s₁ := 0) (s₂ := s) le_rfl hs.2 hF_meas
    rw [clampedLeftLim_of_nonpos τ S_bar S le_rfl, hτ_clampedR s hs, hτs] at htc
    have hdens : (∫ q in Icc 0 s, f (x' q, v q) ∂hτ_st.measure) =
        ∫ q in Icc 0 s, w q • f (x' q, v q) := by
      rw [hmeas_eq, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        (f := fun q ↦ ENNReal.ofReal (w q))
        (ENNReal.measurable_ofReal.comp hw_meas.measurable).aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc,
        Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hs.2)]
      exact setIntegral_congr_fun measurableSet_Icc fun q _ ↦ by
        rw [ENNReal.toReal_ofReal (hw_nn q)]
    have hu_ae : (∫ t in (0 : ℝ)..r, f (y t, u_new.rep t)) =
        ∫ t in (0 : ℝ)..r, f (x' (σ t), v (σ t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (EkelandControl.rep_mk_ae (a := 0) (b := S) (fun t ↦ v (σ t)) _)] with t ht htr
      rw [uIoc_of_le hr.1] at htr; rw [ht ⟨htr.1.le, htr.2.trans hr.2⟩]
    rw [hu_ae, intervalIntegral.integral_of_le hr.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← htc, hdens, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hs.1]
    exact controlTraj_eq_add_intervalIntegral hf' hS_bar.le y₀ u' s hs
  refine ⟨S, hS, u_new, ?_⟩
  rw [← eqOn_controlTraj_of_eq_add_intervalIntegral hf hS.le hy_cont hy_sol
    (right_mem_Icc.mpr hS.le)]
  dsimp only [y, σ]; rw [rightInvIcc_of_ge τ hS le_rfl]

private lemma exists_seq_tendsto_of_ae_restrict_Icc {a b : ℝ} (hab : a < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Icc a b), P t) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ Icc a b ∧ P (s n)) ∧ Tendsto s atTop (𝓝 t) := by
  have hex : ∀ n : ℕ, ∃ r ∈ Icc a b, P r ∧ |r - t| < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    let δ : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    let J : Set ℝ := Icc a b ∩ Ioo (t - δ) (t + δ)
    have hJ_pos : 0 < volume J := by
      rcases lt_or_eq_of_le ht.2 with htb | htb
      · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo t (min (t + δ) b)) fun r hr ↦
          ⟨⟨ht.1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩,
            by linarith [hr.1], hr.2.trans_le (min_le_left _ _)⟩)
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.mpr (lt_min (by linarith) htb)
      · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (max (b - δ) a) b) fun r hr ↦
          ⟨⟨(le_max_right _ _).trans hr.1.le, hr.2.le⟩,
            by linarith [le_max_left (b - δ) a, hr.1], by linarith [hr.2]⟩)
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.mpr (max_lt (by linarith) hab)
    have hnull : volume (J ∩ {r | ¬ P r}) = 0 := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hP
      refine measure_mono_null (fun r hr ↦ ?_) hP
      exact ⟨hr.2, hr.1.1⟩
    have hne : (J ∩ {r | P r}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine hJ_pos.ne' (measure_mono_null (fun r hr ↦ ?_) hnull)
      exact ⟨hr, fun hPr ↦ (Set.eq_empty_iff_forall_notMem.mp hemp r) ⟨hr, hPr⟩⟩
    obtain ⟨r, ⟨hr_Icc, hr_Ioo⟩, hPr⟩ := hne
    exact ⟨r, hr_Icc, hPr, abs_sub_lt_iff.mpr ⟨by linarith [hr_Ioo.2], by linarith [hr_Ioo.1]⟩⟩
  choose s hs_Icc hs_P hs_dist using hex
  refine ⟨s, fun n ↦ ⟨hs_Icc n, hs_P n⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (Real.norm_eq_abs _).le.trans (hs_dist n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

end FreeHorizonHelpers

/-! ### Free-Horizon Autonomous Nonlinear Pontryagin Maximum Principle -/

section FreeHorizonPMP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Type*} [TopologicalSpace U] [PseudoMetrizableSpace U] [CompactSpace U]

/-- **Free-Horizon Autonomous Nonlinear Pontryagin Maximum Principle.**
For a regular autonomous $C^1$ controlled vector field `f : E × U → E` on a compact
pseudometrizable control space `U`, $C^1$ terminal cost `φ : E → ℝ`, closed endpoint constraint
set `C ⊆ WithLp 2 (E × E)`, and free-horizon optimal triple `(S_bar, x₀, u_bar)` with
`0 < S_bar`, there exist a cost multiplier `lam ≥ 0` and an absolutely continuous backward adjoint
`p : ℝ → E` on `[0, S_bar]` satisfying nontriviality `lam + ‖p S_bar‖ ≠ 0`, the backward adjoint
integral equation, Mordukhovich limiting-normal transversality, a.e. vanishing Hamiltonian
`⟪p t, f (x_bar t, u_bar.rep t)⟫ = 0`, everywhere nonpositive Hamiltonian
`∀ t ∈ [0, S_bar], ∀ v : U, ⟪p t, f (x_bar t, v)⟫ ≤ 0`, and pointwise zero attainment
`∀ t ∈ [0, S_bar], ∃ v : U, ⟪p t, f (x_bar t, v)⟫ = 0`. -/
theorem pontryagin_maximum_principle_freeHorizon
    {f : E × U → E} {M L S_bar : ℝ} (hS_bar : 0 < S_bar) (hf : IsRegularControlField f M L)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) {C : Set (WithLp 2 (E × E))} (hC : IsClosed C)
    (x₀ : E) (u_bar : EkelandControl 0 S_bar U)
    (h_feas : WithLp.toLp 2 (controlTraj hf hS_bar.le x₀ u_bar 0,
      controlTraj hf hS_bar.le x₀ u_bar S_bar) ∈ C)
    (h_opt : ∀ (S : ℝ) (hS : 0 < S) (y₀ : E) (u : EkelandControl 0 S U),
      WithLp.toLp 2 (y₀, controlTraj hf hS.le y₀ u S) ∈ C →
        φ (controlTraj hf hS_bar.le x₀ u_bar S_bar) ≤ φ (controlTraj hf hS.le y₀ u S)) :
    ∃ (lam : ℝ) (p : ℝ → E),
      0 ≤ lam ∧ lam + ‖p S_bar‖ ≠ 0 ∧ AbsolutelyContinuousOnInterval p 0 S_bar ∧
      (∀ t ∈ Icc 0 S_bar,
        p t = p S_bar + ∫ s in t..S_bar, (controlJacobian hf hS_bar.le x₀ u_bar s).adjoint (p s)) ∧
      WithLp.toLp 2 (p 0, -(p S_bar) - lam • gradient φ (controlTraj hf hS_bar.le x₀ u_bar S_bar)) ∈
        VariationalAnalysis.innerLimitingNormalCone C
          (WithLp.toLp 2 (controlTraj hf hS_bar.le x₀ u_bar 0,
            controlTraj hf hS_bar.le x₀ u_bar S_bar)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 S_bar),
        inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, u_bar.rep t)) = 0) ∧
      (∀ t ∈ Icc 0 S_bar, ∀ v : U,
        inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) ≤ 0) ∧
      (∀ t ∈ Icc 0 S_bar, ∃ v : U,
        inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) = 0) := by
  let W := Icc (1 / 2 : ℝ) (3 / 2)
  let hf' := isRegularControlField_dilate hf
  let w₁ : W := ⟨1, by norm_num, by norm_num⟩
  let u_bar' : EkelandControl 0 S_bar (U × W) :=
    EkelandControl.mk (fun t ↦ (u_bar.rep t, w₁))
      (u_bar.aestronglyMeasurable_rep.prodMk aestronglyMeasurable_const)
  have hu_bar'_ae : u_bar'.rep =ᵐ[volume.restrict (Icc 0 S_bar)] fun t ↦ (u_bar.rep t, w₁) :=
    EkelandControl.rep_mk_ae _ _
  have hx_eq : EqOn (controlTraj hf hS_bar.le x₀ u_bar)
      (controlTraj hf' hS_bar.le x₀ u_bar') (Icc 0 S_bar) := by
    refine eqOn_controlTraj_of_eq_add_intervalIntegral hf' hS_bar.le
      (continuousOn_controlTraj hf hS_bar.le x₀ u_bar) fun t ht ↦ ?_
    rw [controlTraj_eq_add_intervalIntegral hf hS_bar.le x₀ u_bar t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar'_ae] with s hs hst
    rw [uIoc_of_le ht.1] at hst; rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]; simp [w₁]
  have hx0_eq := (hx_eq (left_mem_Icc.mpr hS_bar.le)).symm
  have hxS_eq := (hx_eq (right_mem_Icc.mpr hS_bar.le)).symm
  obtain ⟨lam, p, hlam_nn, hnontriv, hp_ac, hp_sol', htrans', hmax'⟩ :=
    pontryagin_maximum_principle_fixedHorizon hS_bar hf' hφ hC x₀ u_bar'
      (by rwa [hx0_eq, hxS_eq])
      (fun y₀ u' hmem ↦ by
        obtain ⟨S, hS, u_new, htraj_eq⟩ := timeChange_controlTraj_eq hS_bar hf y₀ u'
        rw [hxS_eq, ← htraj_eq]; exact h_opt S hS y₀ u_new (by rwa [htraj_eq]))
  have hp_sol : ∀ t ∈ Icc 0 S_bar,
      p t = p S_bar + ∫ s in t..S_bar, (controlJacobian hf hS_bar.le x₀ u_bar s).adjoint (p s) := by
    intro t ht; rw [hp_sol' t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_bar'_ae] with s hs hst
    rw [uIoc_of_le ht.2] at hst
    have hs_Icc : s ∈ Icc 0 S_bar := ⟨ht.1.trans hst.1.le, hst.2⟩
    simp only [controlJacobian_def, hs hs_Icc, ← hx_eq hs_Icc, w₁, one_smul]
  have hH_ae : ∀ᵐ t ∂volume.restrict (Icc 0 S_bar),
      inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, u_bar.rep t)) = 0 ∧
      ∀ v : U, inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) ≤ 0 := by
    filter_upwards [hmax', hu_bar'_ae, ae_restrict_mem measurableSet_Icc] with t hmax_t hu_t ht
    have hpt : ∀ (v : U) (w : W),
        (w : ℝ) * inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) ≤
          inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, u_bar.rep t)) := fun v w ↦ by
      have h1 := hmax_t (v, w); rw [← hx_eq ht, hu_t] at h1
      simpa only [w₁, one_smul, inner_smul_right] using h1
    have hhi := hpt (u_bar.rep t) ⟨3 / 2, by norm_num, by norm_num⟩
    have hlo := hpt (u_bar.rep t) ⟨1 / 2, by norm_num, by norm_num⟩
    have hzero : inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, u_bar.rep t)) = 0 := by
      linarith
    exact ⟨hzero, fun v ↦ by simpa only [w₁, one_mul, hzero] using hpt v w₁⟩
  have hp_cont : ContinuousOn p (Icc 0 S_bar) :=
    hp_ac.continuousOn.mono (by rw [uIcc_of_le hS_bar.le])
  have hx_cont := continuousOn_controlTraj hf hS_bar.le x₀ u_bar
  have hH_le : ∀ t ∈ Icc 0 S_bar, ∀ v : U,
      inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) ≤ 0 := fun t ht v ↦ by
    obtain ⟨s, hs, hs_tend⟩ := exists_seq_tendsto_of_ae_restrict_Icc hS_bar hH_ae ht
    have hcont : ContinuousOn (fun r ↦ inner ℝ (p r)
        (f (controlTraj hf hS_bar.le x₀ u_bar r, v))) (Icc 0 S_bar) :=
      hp_cont.inner (hf.continuous.comp_continuousOn (hx_cont.prodMk continuousOn_const))
    exact le_of_tendsto' ((hcont t ht).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
        (Eventually.of_forall fun n ↦ (hs n).1))) fun n ↦ (hs n).2.2 v
  have hH_att : ∀ t ∈ Icc 0 S_bar, ∃ v : U,
      inner ℝ (p t) (f (controlTraj hf hS_bar.le x₀ u_bar t, v)) = 0 := fun t ht ↦ by
    obtain ⟨s, hs, hs_tend⟩ := exists_seq_tendsto_of_ae_restrict_Icc hS_bar hH_ae ht
    obtain ⟨v, _, φ_sub, hφ_mono, hv_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (u_bar.rep (s n)))
    have hs_sub := hs_tend.comp hφ_mono.tendsto_atTop
    have hwithin : Tendsto (fun n ↦ s (φ_sub n)) atTop (𝓝[Icc 0 S_bar] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_sub
        (Eventually.of_forall fun n ↦ (hs (φ_sub n)).1)
    refine ⟨v, tendsto_nhds_unique (((hp_cont t ht).tendsto.comp hwithin).inner
      ((hf.continuous.tendsto (controlTraj hf hS_bar.le x₀ u_bar t, v)).comp
        (((hx_cont t ht).tendsto.comp hwithin).prodMk_nhds hv_tend)))
      (tendsto_const_nhds.congr fun n ↦ (hs (φ_sub n)).2.1.symm)⟩
  exact ⟨lam, p, hlam_nn, hnontriv, hp_ac, hp_sol, by rwa [hx0_eq, hxS_eq] at htrans',
    hH_ae.mono fun _ h ↦ h.1, hH_le, hH_att⟩

end FreeHorizonPMP

/-! ### Non-vacuity witness -/

section Witnesses

private lemma isRegularControlField_integrator :
    IsRegularControlField (fun q : ℝ × Icc (-1 : ℝ) 1 ↦ (q.2 : ℝ)) 1 0 := by
  have hfd : ∀ (x : ℝ) (u : Icc (-1 : ℝ) 1), fderiv ℝ (fun _ : ℝ ↦ (u : ℝ)) x = 0 :=
    fun x u ↦ fderiv_const_apply (u : ℝ)
  refine ⟨zero_le_one, le_rfl, continuous_subtypeVal.comp continuous_snd,
    fun _ ↦ by dsimp only; exact contDiff_const, ?_, ?_, ?_⟩
  · have heq : (fun q : ℝ × Icc (-1 : ℝ) 1 ↦ fderiv ℝ (fun _ : ℝ ↦ (q.2 : ℝ)) q.1) = 0 := by
      ext q : 1; exact hfd q.1 q.2
    rw [heq]; exact continuous_const
  · intro _ u; rw [Real.norm_eq_abs, abs_le]; exact u.property
  · intro x u; rw [hfd x u, norm_zero]

/-- **Concrete non-vacuity witness for `Dynamics.pontryagin_maximum_principle_fixedHorizon`:**
on `E = ℝ`, `U = [-1, 1]`, `[0, 1]`, minimizing `φ(x) = -x` for `x' = u` with fixed initial state
`x(0) = 0` and free terminal state (`C = {0} × ℝ`) is attained by the constant control `u ≡ 1`,
and the Pontryagin Maximum Principle yields a strictly positive cost multiplier `lam > 0` and
constant adjoint `p(t) = lam` on `[0, 1]`. -/
theorem pontryagin_maximum_principle_fixedHorizon_witness :
    let u_bar : EkelandControl (0 : ℝ) 1 (Icc (-1 : ℝ) 1) :=
      EkelandControl.const 0 1 ⟨1, by norm_num, by norm_num⟩
    ∃ (lam : ℝ) (p : ℝ → ℝ),
      0 < lam ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t = lam) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ v : Icc (-1 : ℝ) 1,
        inner ℝ (p t) (v : ℝ) ≤ inner ℝ (p t) (u_bar.rep t : ℝ) := by
  let hf := isRegularControlField_integrator
  let φ : ℝ → ℝ := fun x ↦ -x
  have hφ : ContDiff ℝ 1 φ := contDiff_id.neg
  let C : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' (({0} : Set ℝ) ×ˢ (univ : Set ℝ))
  have hC : IsClosed C :=
    (isClosed_singleton.prod isClosed_univ).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
  let u₁ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  let u_bar : EkelandControl (0 : ℝ) 1 (Icc (-1 : ℝ) 1) := EkelandControl.const 0 1 u₁
  have hx_bar_1 : controlTraj hf zero_le_one 0 u_bar 1 = 1 := by
    rw [controlTraj_eq_add_intervalIntegral_of_ae_eq hf zero_le_one 0 u_bar
      (EkelandControl.rep_const_ae (a := 0) (b := 1) u₁).symm 1 (right_mem_Icc.mpr zero_le_one)]
    simp [u₁]
  have h_feas : WithLp.toLp 2 (controlTraj hf zero_le_one 0 u_bar 0,
      controlTraj hf zero_le_one 0 u_bar 1) ∈ C := by simp [C, controlTraj_initial]
  have h_opt : ∀ (y₀ : ℝ) (u : EkelandControl 0 1 (Icc (-1 : ℝ) 1)),
      WithLp.toLp 2 (y₀, controlTraj hf zero_le_one y₀ u 1) ∈ C →
        φ (controlTraj hf zero_le_one 0 u_bar 1) ≤ φ (controlTraj hf zero_le_one y₀ u 1) := by
    intro y₀ u hmem
    have hy₀ : y₀ = 0 := by simpa [C] using hmem
    subst hy₀; rw [hx_bar_1]; dsimp only [φ]
    rw [controlTraj_eq_add_intervalIntegral hf zero_le_one 0 u 1 (right_mem_Icc.mpr zero_le_one),
      zero_add]
    have hint : IntervalIntegrable (fun s ↦ (u.rep s : ℝ)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          (continuous_subtypeVal.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
          (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs, abs_le]; exact (u.rep s).property))
    have hle := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
      (fun s _ ↦ (u.rep s).property.2)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    linarith
  obtain ⟨lam, p, hlam_nn, hnontriv, _, hp_sol, htrans, hmax⟩ :=
    pontryagin_maximum_principle_fixedHorizon zero_lt_one hf hφ hC 0 u_bar h_feas h_opt
  have hgrad : gradient φ (controlTraj hf zero_le_one 0 u_bar 1) = -1 := by
    have hd : HasDerivAt φ (-1) (controlTraj hf zero_le_one 0 u_bar 1) := (hasDerivAt_id _).neg
    rw [gradient_eq_deriv', hd.deriv]
  have hpb_eq : p 1 = lam := by
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff] at htrans
    have h2 := htrans.2
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff] at h2
    change -(p 1) - lam • gradient φ (controlTraj hf zero_le_one 0 u_bar 1) = 0 at h2
    rw [hgrad, smul_eq_mul] at h2; linarith
  have hp_const : ∀ t ∈ Icc (0 : ℝ) 1, p t = lam := fun t ht ↦ by
    rw [hp_sol t ht, hpb_eq]
    have h0 : (∫ s in t..(1 : ℝ),
        (controlJacobian hf zero_le_one 0 u_bar s).adjoint (p s)) = 0 := by
      simp [controlJacobian_def]
    rw [h0, add_zero]
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn fun h0 ↦ hnontriv
    (by rw [← h0, hpb_eq, ← h0, norm_zero, add_zero])
  exact ⟨lam, p, hlam_pos, hp_const, hmax⟩

end Witnesses

end Dynamics
