/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.ODE.Gronwall

/-!
# Polyak–Łojasiewicz Quadratic Growth, Bounded-Range Rigidity, and Danskin Envelope Smoothness

Continuous-time gradient-flow analysis of smooth Polyak–Łojasiewicz (`TauCeti.IsPolyakLojasiewicz`)
potentials on real Hilbert spaces, establishing global attainment, quadratic growth toward the
optimal solution set, bounded-range rigidity, and global `C^{1,1}` smoothness of parametric
nonconvex supremum envelopes `x ↦ sSup (Set.range (f x))` without requiring uniqueness of inner
maximizers.

## Main declarations

* **Minimization Polyak–Łojasiewicz attainment and quadratic growth**:
  `Optimization.sub_le_exp_mul_flowOfLipschitz_of_isPolyakLojasiewicz`,
  `Optimization.tendsto_flowOfLipschitz_of_isPolyakLojasiewicz`,
  `Optimization.exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz`,
  `Optimization.sInf_range_eq_of_isPolyakLojasiewicz`,
  `Optimization.half_mul_infDist_sq_le_sub_of_isPolyakLojasiewicz`,
  `Optimization.half_mul_infDist_isMinOn_sq_le_sub_of_isPolyakLojasiewicz`.
* **Maximization Polyak–Łojasiewicz duals**:
  `Optimization.exists_isMax_and_quadratic_growth_of_max_pl`,
  `Optimization.sSup_range_eq_of_max_pl`,
  `Optimization.exists_isMax_and_quadratic_growth_of_max_pl_sSup`,
  `Optimization.half_mul_infDist_sq_le_sub_of_max_pl`,
  `Optimization.half_mul_norm_sub_sq_le_sub_of_forall_isMaxOn_le`,
  `Optimization.infDist_eq_and_quadratic_growth_of_isMax_nearest`,
  `Optimization.exists_isMax_nearest_of_max_pl`.
* **Bounded-range Polyak–Łojasiewicz rigidity**:
  `Optimization.eq_const_of_isPolyakLojasiewicz_of_bddAbove`,
  `Optimization.eq_const_of_max_pl_of_bddBelow`, `Optimization.eq_sSup_of_max_pl_of_bddBelow`.
* **Parametric nonconvex Polyak–Łojasiewicz Danskin envelope smoothness**:
  `Optimization.exists_isMaxOn_univ_of_pl`, `Optimization.exists_isMaxOn_norm_sub_le_of_pl`,
  `Optimization.hasFDerivAt_sSup_range_of_pl`, `Optimization.gx_eq_of_isMaxOn_of_pl`,
  `Optimization.hasLipschitzGrad_sSup_range_of_pl_selection`,
  `Optimization.hasGradientAt_sSup_range_of_pl`, `Optimization.gradient_sSup_range_eq_of_pl`,
  `Optimization.hasLipschitzGrad_sSup_range_of_pl`.
* **Non-vacuity and sharpness witnesses**:
  `Optimization.plDanskinNonconcave_fin2_witness`, `Optimization.plDanskinSharpness_fin2_witness`.

## References

* Thinh T. Doan, *Convergence Rates of Two-Time-Scale Gradient Descent-Ascent Dynamics for
  Solving Nonconvex Min-Max Problems*, arXiv:2112.09579 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Optimization

section PrivateHelpers

private lemma le_of_sq_le_sq_real {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by nlinarith

private lemma lipschitzWith_of_hasLipschitzGrad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) : LipschitzWith (Real.toNNReal L) dg :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal L hsmooth.nonneg] using hsmooth.lipschitz x y

private lemma hasDerivAt_gap_neg_flow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} (gStar : ℝ) {g : H → ℝ} {dg : H → H}
    {K : ℝ≥0} (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hv : LipschitzWith K (-dg))
    (x : H) (t : ℝ) :
    HasDerivAt (fun s ↦ g (TauCeti.flowOfLipschitz (-dg) hv s x) - gStar)
      (-‖dg (TauCeti.flowOfLipschitz (-dg) hv t x)‖ ^ 2) t := by
  set u : ℝ → H := fun s ↦ TauCeti.flowOfLipschitz (-dg) hv s x
  have hu : HasDerivAt u (-dg (u t)) t := TauCeti.hasDerivAt_flowOfLipschitz hv x t
  refine (((hsmooth.hasFDerivAt (u t)).comp_hasDerivAt t hu).sub_const gStar).congr_deriv ?_
  rw [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

private lemma isPolyakLojasiewicz_neg_of_max_pl {H : Type*} [SeminormedAddCommGroup H]
    {μ gStar : ℝ} {g : H → ℝ} {dg : H → H} (hμ : 0 < μ)
    (hle : ∀ y : H, g y ≤ gStar) (hpl : ∀ y : H, 2 * μ * (gStar - g y) ≤ ‖dg y‖ ^ 2) :
    TauCeti.IsPolyakLojasiewicz μ (-gStar) (-g) (-dg) :=
  ⟨hμ, fun y ↦ ⟨neg_le_neg (hle y), by
    simpa only [Pi.neg_apply, norm_neg, sub_neg_eq_add, add_comm (-g y) gStar,
      ← sub_eq_add_neg] using hpl y⟩⟩

end PrivateHelpers

/-! ### 1. Minimization Polyak–Łojasiewicz attainment and quadratic growth -/

section MinPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {L μ gStar : ℝ} {g : H → ℝ} {dg : H → H}

/-- **Exponential gap decay along gradient descent flow** under `TauCeti.IsPolyakLojasiewicz`:
`g (u t) - gStar ≤ exp (-2 * μ * t) * (g x - gStar)` for all `0 ≤ t`. -/
theorem sub_le_exp_mul_flowOfLipschitz_of_isPolyakLojasiewicz {K : ℝ≥0}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (hv : LipschitzWith K (-dg)) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    g (TauCeti.flowOfLipschitz (-dg) hv t x) - gStar ≤ Real.exp (-2 * μ * t) * (g x - gStar) := by
  let φ : ℝ → ℝ := fun s ↦ g (TauCeti.flowOfLipschitz (-dg) hv s x) - gStar
  have hφ_deriv := hasDerivAt_gap_neg_flow gStar hsmooth hv x
  have hcont : ContinuousOn φ (Ici 0) :=
    (continuous_iff_continuousAt.2 fun s ↦ (hφ_deriv s).continuousAt).continuousOn
  have hle : ∀ s ∈ Ici (0 : ℝ),
      -‖dg (TauCeti.flowOfLipschitz (-dg) hv s x)‖ ^ 2 ≤ -(2 * μ) * φ s :=
    fun s _ ↦ by linarith [hpl.two_mul_sub_le_norm_sq (TauCeti.flowOfLipschitz (-dg) hv s x)]
  have hgron := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont
    (fun s _ ↦ (hφ_deriv s).hasDerivWithinAt) hle ht
  have hφ0 : φ 0 = g x - gStar := by simp [φ]
  rwa [hφ0, sub_zero, mul_comm, show -(2 * μ * t) = -2 * μ * t by ring] at hgron

/-- **Gradient-flow convergence, attainment, and quadratic growth** under smooth PŁ: the orbit
`t ↦ TauCeti.flowOfLipschitz (-dg) hv t x` converges as `t → ∞` to a global minimizer `xStar` with
`g xStar = gStar` and `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ g x - gStar`. -/
theorem tendsto_flowOfLipschitz_of_isPolyakLojasiewicz {K : ℝ≥0}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (hv : LipschitzWith K (-dg)) (x : H) :
    ∃ xStar : H, Tendsto (fun t ↦ TauCeti.flowOfLipschitz (-dg) hv t x) atTop (𝓝 xStar) ∧
      g xStar = gStar ∧ (∀ z : H, g xStar ≤ g z) ∧ (μ / 2) * ‖x - xStar‖ ^ 2 ≤ g x - gStar := by
  set u : ℝ → H := fun t ↦ TauCeti.flowOfLipschitz (-dg) hv t x
  have hu0 : u 0 = x := Flow.map_zero_apply _ x
  rcases (hpl.le_apply x).eq_or_lt with hgx_eq | hgx_gt
  · have hmin_x : IsMinOn g univ x := fun z _ ↦ by
      change g x ≤ g z; rw [← hgx_eq]; exact hpl.le_apply z
    have hdg_x : (-dg) x = 0 := by simp [hsmooth.grad_eq_zero_of_isMin hmin_x]
    have hconst : ∀ t : ℝ, u t = x := (TauCeti.forall_flowOfLipschitz_eq_self_iff hv x).2 hdg_x
    refine ⟨x, ?_, hgx_eq.symm, fun z ↦ by rw [← hgx_eq]; exact hpl.le_apply z, by simp [← hgx_eq]⟩
    simpa only [funext hconst] using tendsto_const_nhds
  · set φ : ℝ → ℝ := fun t ↦ g (u t) - gStar
    have hφ0_pos : 0 < φ 0 := by simp only [φ, hu0]; linarith
    have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ by
      rcases (hpl.sub_nonneg (u t)).eq_or_lt with h0 | hpos
      · exfalso
        have hmin_t : IsMinOn g univ (u t) := fun z _ ↦ by
          change g (u t) ≤ g z; linarith [hpl.le_apply z]
        have hdg_t : (-dg) (u t) = 0 := by simp [hsmooth.grad_eq_zero_of_isMin hmin_t]
        have hut_eq_x : u t = x :=
          TauCeti.flowOfLipschitz_eq_self_of_vectorField_flow_eq_zero hv hdg_t t
        linarith [show φ t = φ 0 by simp [φ, hut_eq_x, hu0]]
      · exact hpos
    set ψ : ℝ → ℝ := fun t ↦ Real.sqrt (φ t)
    have hψ_pos : ∀ t : ℝ, 0 < ψ t := fun t ↦ Real.sqrt_pos.2 (hφ_pos t)
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((-‖dg (u t)‖ ^ 2) / (2 * ψ t)) t :=
      fun t ↦ HasDerivAt.sqrt (hasDerivAt_gap_neg_flow gStar hsmooth hv x t) (hφ_pos t).ne'
    have hψ_exp : ∀ t : ℝ, 0 ≤ t → ψ t ≤ Real.exp (-μ * t) * ψ 0 := fun t ht ↦ by
      have hdec : φ t ≤ Real.exp (-2 * μ * t) * φ 0 := by
        simpa only [φ, u, hu0] using
          sub_le_exp_mul_flowOfLipschitz_of_isPolyakLojasiewicz hsmooth hpl hv x ht
      have hsq : Real.sqrt (Real.exp (-2 * μ * t) * φ 0) = Real.exp (-μ * t) * ψ 0 := by
        rw [Real.sqrt_mul (Real.exp_pos _).le, show -2 * μ * t = (-μ * t) + (-μ * t) by ring,
          Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
      rw [← hsq]; exact Real.sqrt_le_sqrt hdec
    have hkl : ∀ t : ℝ, ‖-dg (u t)‖ ≤ Real.sqrt (2 / μ) * (-((-‖dg (u t)‖ ^ 2) / (2 * ψ t))) := by
      intro t; rw [norm_neg]
      have hsqrt_le : Real.sqrt (2 * μ) * ψ t ≤ ‖dg (u t)‖ := by
        calc Real.sqrt (2 * μ) * ψ t = Real.sqrt (2 * μ * φ t) :=
              (Real.sqrt_mul (by linarith [hpl.pos]) (φ t)).symm
          _ ≤ Real.sqrt (‖dg (u t)‖ ^ 2) := Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq (u t))
          _ = ‖dg (u t)‖ := Real.sqrt_sq (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg (dg (u t)))
      have hdiv : Real.sqrt (2 * μ) / 2 * ‖dg (u t)‖ ≤ ‖dg (u t)‖ ^ 2 / (2 * ψ t) := by
        rw [le_div_iff₀ (mul_pos two_pos (hψ_pos t))]
        linarith [show Real.sqrt (2 * μ) / 2 * ‖dg (u t)‖ * (2 * ψ t) =
          Real.sqrt (2 * μ) * ψ t * ‖dg (u t)‖ by ring]
      have hcoef : Real.sqrt (2 / μ) * (Real.sqrt (2 * μ) / 2) = 1 := by
        have hμ_pos := hpl.pos
        have hprod : Real.sqrt (2 / μ) * Real.sqrt (2 * μ) = 2 := by
          rw [← Real.sqrt_mul (by positivity),
            show (2 / μ) * (2 * μ) = (2 : ℝ) ^ 2 by field_simp, Real.sqrt_sq two_pos.le]
        linarith
      have hmul2 := mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg (2 / μ))
      rw [← mul_assoc, hcoef, one_mul] at hmul2
      exact hmul2.trans_eq (by ring)
    have hdist_seg : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
        ‖u t₂ - u t₁‖ ≤ Real.sqrt (2 / μ) * (ψ t₁ - ψ t₂) := fun {t₁ t₂} ht₁₂ ↦ by
      have hf_cont : ContinuousOn (fun t ↦ u t - u t₁) (Icc t₁ t₂) :=
        ((TauCeti.isIntegralCurve_flowOfLipschitz hv x).continuous.sub
          continuous_const).continuousOn
      have hf_deriv : ∀ t ∈ Ico t₁ t₂, HasDerivWithinAt (fun t ↦ u t - u t₁) (-dg (u t))
          (Ici t) t :=
        fun t _ ↦ ((TauCeti.hasDerivAt_flowOfLipschitz hv x t).sub_const (u t₁)).hasDerivWithinAt
      have hB_deriv : ∀ t : ℝ, HasDerivAt (fun t ↦ Real.sqrt (2 / μ) * (ψ t₁ - ψ t))
          (Real.sqrt (2 / μ) * (-((-‖dg (u t)‖ ^ 2) / (2 * ψ t)))) t :=
        fun t ↦ (((hasDerivAt_const t (ψ t₁)).sub (hψ_deriv t)).const_mul
          (Real.sqrt (2 / μ))).congr_deriv (by ring)
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_deriv
        (by simp) hB_deriv (fun t _ ↦ hkl t) ⟨ht₁₂, le_rfl⟩
    have hcauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff']; intro ε hε
      have hexp_zero : Tendsto (fun t : ℝ ↦ Real.sqrt (2 / μ) * (Real.exp (-μ * t) * ψ 0))
          atTop (𝓝 0) := by
        have hneg := Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hpl.pos)
        simpa using ((Real.tendsto_exp_atBot.comp hneg).mul_const (ψ 0)).const_mul
          (Real.sqrt (2 / μ))
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hexp_zero.eventually (gt_mem_nhds hε))
      refine ⟨max 0 T, fun t ht ↦ ?_⟩; rw [dist_eq_norm]
      exact ((hdist_seg ht).trans (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (hψ_pos t).le).trans (hψ_exp _ (le_max_left 0 T)))
        (Real.sqrt_nonneg _))).trans_lt (hT _ (le_max_right 0 T))
    obtain ⟨xStar, hut_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hg_tend_gStar : Tendsto (fun t ↦ g (u t)) atTop (𝓝 gStar) := by
      have hneg := Filter.tendsto_id.const_mul_atTop_of_neg (by linarith [hpl.pos] : -2 * μ < 0)
      have hup : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t) * (g x - gStar)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (g x - gStar)
      have hgap_zero : Tendsto φ atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun t ↦ hpl.sub_nonneg (u t))
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
            sub_le_exp_mul_flowOfLipschitz_of_isPolyakLojasiewicz hsmooth hpl hv x ht) hup
      simpa [φ] using hgap_zero.add_const gStar
    have hgxStar : g xStar = gStar :=
      tendsto_nhds_unique ((hsmooth.continuous.tendsto xStar).comp hut_lim) hg_tend_gStar
    have hnorm_le : ‖xStar - x‖ ≤ Real.sqrt (2 / μ) * ψ 0 :=
      le_of_tendsto (hut_lim.sub_const x).norm <| (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        rw [← hu0]; exact (hdist_seg ht).trans
          (mul_le_mul_of_nonneg_left (sub_le_self _ (hψ_pos t).le) (Real.sqrt_nonneg _))
    have hqg : (μ / 2) * ‖x - xStar‖ ^ 2 ≤ g x - gStar := by
      have hμ_pos := hpl.pos
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [norm_sub_rev xStar x, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hφ0_pos.le]
        at hsq
      refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ μ / 2)).trans_eq ?_
      simp only [φ, hu0]; field_simp [hμ_pos.ne']
    exact ⟨xStar, hut_lim, hgxStar, fun z ↦ by rw [hgxStar]; exact hpl.le_apply z, hqg⟩

/-- **Global minimizer attainment and quadratic growth** for smooth PŁ functions. -/
theorem exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (x : H) : ∃ xStar : H, g xStar = gStar ∧ (∀ z : H, g xStar ≤ g z) ∧
      (μ / 2) * ‖x - xStar‖ ^ 2 ≤ g x - gStar := by
  obtain ⟨xStar, _, hxStar, hmin, hqg⟩ := tendsto_flowOfLipschitz_of_isPolyakLojasiewicz hsmooth
    hpl (lipschitzWith_of_hasLipschitzGrad hsmooth.neg) x
  exact ⟨xStar, hxStar, hmin, hqg⟩

/-- Under `HasLipschitzGrad L g dg` and `IsPolyakLojasiewicz μ gStar g dg`,
`sInf (Set.range g) = gStar`. -/
private theorem sInf_range_eq_of_isPolyakLojasiewicz
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg) :
    sInf (Set.range g) = gStar := by
  obtain ⟨xStar, hxStar, _, _⟩ := exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz hsmooth
    hpl 0
  exact IsLeast.csInf_eq ⟨⟨xStar, hxStar⟩, by rintro _ ⟨z, rfl⟩; exact hpl.le_apply z⟩

/-- **Quadratic growth toward `{z | g z = gStar}`** under smooth Polyak–Łojasiewicz. -/
theorem half_mul_infDist_sq_le_sub_of_isPolyakLojasiewicz
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (x : H) : (μ / 2) * Metric.infDist x {z : H | g z = gStar} ^ 2 ≤ g x - gStar := by
  obtain ⟨xStar, hxStar, _, hqg⟩ :=
    exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz hsmooth hpl x
  have hdist : Metric.infDist x {z : H | g z = gStar} ≤ ‖x - xStar‖ :=
    (Metric.infDist_le_dist_of_mem hxStar).trans_eq (dist_eq_norm x xStar)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hdist 2)
    (half_pos hpl.pos).le).trans hqg

/-- **Quadratic growth toward `{z | IsMinOn g Set.univ z}`** under smooth Polyak–Łojasiewicz. -/
theorem half_mul_infDist_isMinOn_sq_le_sub_of_isPolyakLojasiewicz
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (x : H) : (μ / 2) * Metric.infDist x {z : H | IsMinOn g Set.univ z} ^ 2 ≤ g x - gStar := by
  obtain ⟨x₀, hx₀, _, _⟩ := exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz hsmooth hpl 0
  have hset : {z : H | IsMinOn g Set.univ z} = {z : H | g z = gStar} := by
    ext z; simp only [Set.mem_ofPred_eq]; refine ⟨fun h ↦ ?_, fun hz w _ ↦ ?_⟩
    · have hle : g z ≤ g x₀ := h (mem_univ x₀); linarith [hpl.le_apply z]
    · change g z ≤ g w; rw [hz]; exact hpl.le_apply w
  rw [hset]; exact half_mul_infDist_sq_le_sub_of_isPolyakLojasiewicz hsmooth hpl x

end MinPL

/-! ### 2. Maximization Polyak–Łojasiewicz duals -/

section MaxPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Maximization Polyak–Łojasiewicz attainment and quadratic growth** on a real Hilbert space. -/
theorem exists_isMax_and_quadratic_growth_of_max_pl {L μ gStar : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hle : ∀ y : H, g y ≤ gStar)
    (hpl : ∀ y : H, 2 * μ * (gStar - g y) ≤ ‖dg y‖ ^ 2) (y : H) :
    ∃ yStar : H, g yStar = gStar ∧ IsMaxOn g Set.univ yStar ∧
      (μ / 2) * ‖y - yStar‖ ^ 2 ≤ gStar - g y := by
  obtain ⟨yStar, hyStar, hmin, hqg⟩ := exists_isMin_and_quadratic_growth_of_isPolyakLojasiewicz
    hsmooth.neg (isPolyakLojasiewicz_neg_of_max_pl hμ hle hpl) y
  refine ⟨yStar, by simpa using neg_inj.1 hyStar, fun z _ ↦ ?_,
    by simp only [Pi.neg_apply] at hqg; linarith⟩
  change g z ≤ g yStar; have hz := hmin z; simp only [Pi.neg_apply] at hz; linarith

/-- Under the maximization Polyak–Łojasiewicz hypotheses, `sSup (Set.range g) = gStar`. -/
theorem sSup_range_eq_of_max_pl {L μ gStar : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hle : ∀ y : H, g y ≤ gStar)
    (hpl : ∀ y : H, 2 * μ * (gStar - g y) ≤ ‖dg y‖ ^ 2) : sSup (Set.range g) = gStar := by
  obtain ⟨yStar, hyStar, _, _⟩ := exists_isMax_and_quadratic_growth_of_max_pl hsmooth hμ hle hpl 0
  exact IsGreatest.csSup_eq ⟨⟨yStar, hyStar⟩, by rintro _ ⟨z, rfl⟩; exact hle z⟩

/-- **Maximization Polyak–Łojasiewicz attainment and quadratic growth (`sSup` form)**. -/
theorem exists_isMax_and_quadratic_growth_of_max_pl_sSup {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2) (y : H) :
    ∃ yStar : H, g yStar = sSup (Set.range g) ∧ IsMaxOn g Set.univ yStar ∧
      (μ / 2) * ‖y - yStar‖ ^ 2 ≤ sSup (Set.range g) - g y :=
  exists_isMax_and_quadratic_growth_of_max_pl hsmooth hμ
    (fun z ↦ le_csSup hbdd (mem_range_self z)) hpl y

/-- **Quadratic growth toward `{z | IsMaxOn g Set.univ z}`** under maximization PŁ. -/
theorem half_mul_infDist_sq_le_sub_of_max_pl {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2) (y : H) :
    (μ / 2) * Metric.infDist y {z : H | IsMaxOn g Set.univ z} ^ 2 ≤ sSup (Set.range g) - g y := by
  obtain ⟨yStar, _, hmax, hqg⟩ :=
    exists_isMax_and_quadratic_growth_of_max_pl_sSup hsmooth hμ hbdd hpl y
  have hdist := (Metric.infDist_le_dist_of_mem (s := {z | IsMaxOn g univ z}) hmax).trans_eq
    (dist_eq_norm y yStar)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Metric.infDist_nonneg hdist 2)
    (half_pos hμ).le).trans hqg

/-- **Quadratic growth for any point no farther than global maximizers**. -/
theorem half_mul_norm_sub_sq_le_sub_of_forall_isMaxOn_le {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2)
    {y yProj : H} (hnear : ∀ z : H, IsMaxOn g Set.univ z → ‖y - yProj‖ ≤ ‖y - z‖) :
    (μ / 2) * ‖y - yProj‖ ^ 2 ≤ sSup (Set.range g) - g y := by
  obtain ⟨yStar, _, hmax, hqg⟩ :=
    exists_isMax_and_quadratic_growth_of_max_pl_sSup hsmooth hμ hbdd hpl y
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnear yStar hmax) 2)
    (half_pos hμ).le).trans hqg

/-- **Nearest-maximizer metric projection identity and quadratic growth**. -/
theorem infDist_eq_and_quadratic_growth_of_isMax_nearest {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2)
    {y yProj : H} (hnear : ∀ z : H, IsMaxOn g Set.univ z → ‖y - yProj‖ ≤ ‖y - z‖)
    (hmax : IsMaxOn g Set.univ yProj) :
    Metric.infDist y {z : H | IsMaxOn g Set.univ z} = ‖y - yProj‖ ∧
      (μ / 2) * ‖y - yProj‖ ^ 2 ≤ sSup (Set.range g) - g y := by
  have hmem : yProj ∈ {z : H | IsMaxOn g Set.univ z} := hmax
  refine ⟨le_antisymm ((Metric.infDist_le_dist_of_mem hmem).trans_eq (dist_eq_norm y yProj)) ?_,
    half_mul_norm_sub_sq_le_sub_of_forall_isMaxOn_le hsmooth hμ hbdd hpl hnear⟩
  exact (Metric.le_infDist ⟨yProj, hmem⟩).2 fun z hz ↦ by rw [dist_eq_norm]; exact hnear z hz

end MaxPL

section ProperMaxPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]

/-- **Existence of a nearest global maximizer on a proper real Hilbert space**, together with
metric-distance attainment and quadratic growth. -/
theorem exists_isMax_nearest_of_max_pl {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2) (y : H) :
    ∃ yProj : H, IsMaxOn g Set.univ yProj ∧
      (∀ z : H, IsMaxOn g Set.univ z → ‖y - yProj‖ ≤ ‖y - z‖) ∧
      Metric.infDist y {z : H | IsMaxOn g Set.univ z} = ‖y - yProj‖ ∧
      (μ / 2) * ‖y - yProj‖ ^ 2 ≤ sSup (Set.range g) - g y := by
  obtain ⟨y₀, hy₀, hmax₀, _⟩ :=
    exists_isMax_and_quadratic_growth_of_max_pl_sSup hsmooth hμ hbdd hpl y
  have hset : {z : H | IsMaxOn g Set.univ z} = {z : H | g z = sSup (Set.range g)} := by
    ext z; simp only [Set.mem_ofPred_eq]; refine ⟨fun h ↦ ?_, fun hz w _ ↦ ?_⟩
    · have hle : g y₀ ≤ g z := h (mem_univ y₀); linarith [le_csSup hbdd (mem_range_self z)]
    · change g w ≤ g z; rw [hz]; exact le_csSup hbdd (mem_range_self w)
  have hclosed : IsClosed {z : H | IsMaxOn g Set.univ z} := by
    rw [hset]; exact isClosed_eq hsmooth.continuous continuous_const
  obtain ⟨yProj, hyProj_max, hyProj_dist⟩ :=
    hclosed.exists_infDist_eq_dist (⟨y₀, hmax₀⟩ : ({z : H | IsMaxOn g Set.univ z}).Nonempty) y
  have hnear : ∀ z : H, IsMaxOn g Set.univ z → ‖y - yProj‖ ≤ ‖y - z‖ := fun z hz ↦ by
    have hz_mem : z ∈ {w : H | IsMaxOn g Set.univ w} := hz
    rw [← dist_eq_norm, ← hyProj_dist, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hz_mem
  obtain ⟨hd_eq, hqg⟩ :=
    infDist_eq_and_quadratic_growth_of_isMax_nearest hsmooth hμ hbdd hpl hnear hyProj_max
  exact ⟨yProj, hyProj_max, hnear, hd_eq, hqg⟩

end ProperMaxPL

/-! ### 3. Bounded-range Polyak–Łojasiewicz rigidity -/

section Rigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Bounded-range Polyak–Łojasiewicz rigidity (minimization)**: if `g` is `L`-smooth, satisfies
`IsPolyakLojasiewicz μ gStar g dg`, and is bounded above on `H`, then `g ≡ gStar` and `dg ≡ 0`. -/
theorem eq_const_of_isPolyakLojasiewicz_of_bddAbove {L μ gStar : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hpl : TauCeti.IsPolyakLojasiewicz μ gStar g dg)
    (hbdd : BddAbove (Set.range g)) (x : H) : g x = gStar ∧ dg x = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hconst : ∀ z : H, g z = gStar := fun z ↦ by
    have hv := lipschitzWith_of_hasLipschitzGrad hsmooth
    set v : ℝ → H := fun t ↦ TauCeti.flowOfLipschitz dg hv t z
    let W : ℝ → ℝ := fun t ↦ Real.exp (-2 * μ * t) * (g (v t) - gStar)
    have hW_deriv : ∀ t : ℝ, HasDerivAt W
        (Real.exp (-2 * μ * t) * (‖dg (v t)‖ ^ 2 - 2 * μ * (g (v t) - gStar))) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * μ * s))
          ((-2 * μ) * Real.exp (-2 * μ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * μ)).exp
      have hv_d : HasDerivAt v (dg (v t)) t := TauCeti.hasDerivAt_flowOfLipschitz hv z t
      have hg_d : HasDerivAt (fun s ↦ g (v s) - gStar) (‖dg (v t)‖ ^ 2) t := by
        refine (((hsmooth.hasFDerivAt (v t)).comp_hasDerivAt t hv_d).sub_const gStar).congr_deriv ?_
        rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
      exact (hexp.mul hg_d).congr_deriv (by ring)
    have hmono : Monotone W := monotone_of_deriv_nonneg
      (fun t ↦ (hW_deriv t).differentiableAt) fun t ↦ by
        rw [(hW_deriv t).deriv]
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hpl.two_mul_sub_le_norm_sq (v t)))
    have hW_le : ∀ t : ℝ, 0 ≤ t → g z - gStar ≤ Real.exp (-2 * μ * t) * (M - gStar) := fun t ht ↦ by
      have h0t : W 0 ≤ W t := hmono ht
      have hW0 : W 0 = g z - gStar := by simp [W, v]
      rw [hW0] at h0t
      exact h0t.trans (mul_le_mul_of_nonneg_left
        (by linarith [hM (mem_range_self (v t))]) (Real.exp_pos _).le)
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * μ * t) * (M - gStar)) atTop (𝓝 0) := by
      have hneg := Filter.tendsto_id.const_mul_atTop_of_neg (by linarith [hpl.pos] : -2 * μ < 0)
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (M - gStar)
    linarith [hpl.le_apply z,
      ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hW_le t ht)]
  have hmin : IsMinOn g Set.univ x := fun z _ ↦ by change g x ≤ g z; rw [hconst x, hconst z]
  exact ⟨hconst x, hsmooth.grad_eq_zero_of_isMin hmin⟩

/-- **Bounded-range Polyak–Łojasiewicz rigidity (maximization dual)** when `g` is bounded below. -/
theorem eq_const_of_max_pl_of_bddBelow {L μ gStar : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hle : ∀ y : H, g y ≤ gStar)
    (hpl : ∀ y : H, 2 * μ * (gStar - g y) ≤ ‖dg y‖ ^ 2)
    (hbdd : BddBelow (Set.range g)) (y : H) : g y = gStar ∧ dg y = 0 := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd_neg : BddAbove (Set.range (-g)) :=
    ⟨-m, by rintro _ ⟨z, rfl⟩; exact neg_le_neg (hm (mem_range_self z))⟩
  obtain ⟨hgy, hdgy⟩ := eq_const_of_isPolyakLojasiewicz_of_bddAbove hsmooth.neg
    (isPolyakLojasiewicz_neg_of_max_pl hμ hle hpl) hbdd_neg y
  exact ⟨by simpa using neg_inj.1 hgy, by simpa using neg_eq_zero.1 hdgy⟩

/-- `sSup` specialization of `eq_const_of_max_pl_of_bddBelow` for two-sided bounded `g`. -/
theorem eq_sSup_of_max_pl_of_bddBelow {L μ : ℝ} {g : H → ℝ} {dg : H → H}
    (hsmooth : TauCeti.HasLipschitzGrad L g dg) (hμ : 0 < μ) (hbdd_above : BddAbove (Set.range g))
    (hpl : ∀ y : H, 2 * μ * (sSup (Set.range g) - g y) ≤ ‖dg y‖ ^ 2)
    (hbdd_below : BddBelow (Set.range g)) (y : H) : g y = sSup (Set.range g) ∧ dg y = 0 :=
  eq_const_of_max_pl_of_bddBelow hsmooth hμ
    (fun z ↦ le_csSup hbdd_above (mem_range_self z)) hpl hbdd_below y

end Rigidity

/-! ### 4. Parametric nonconvex Polyak–Łojasiewicz Danskin envelope theorem -/

section ParametricPLAttainment

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- **Inner maximizer attainment** for a parametric family `f : E₁ → E₂ → ℝ` whose slices `f x`
are `Ly`-smooth, bounded above, and `μy`-Polyak–Łojasiewicz (`0 < μy`). -/
theorem exists_isMaxOn_univ_of_pl {Ly μy : ℝ} {f : E₁ → E₂ → ℝ} {gy : E₁ → E₂ → E₂}
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x)) (hμy : 0 < μy)
    (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    (x : E₁) : ∃ yStar : E₂, IsMaxOn (f x) Set.univ yStar ∧ f x yStar = sSup (Set.range (f x)) := by
  obtain ⟨yStar, hyStar, hmax, _⟩ :=
    exists_isMax_and_quadratic_growth_of_max_pl_sSup (hFy x) hμy (hbdd x) (hpl x) 0
  exact ⟨yStar, hmax, hyStar⟩

/-- **Lipschitz maximizer transport across parameters**: if `y₁` maximizes `f x₁` globally and
`gy` is `Lxy`-Lipschitz in `x` (`0 ≤ Lxy`), there exists a global maximizer `y₂` of `f x₂`
satisfying `‖y₁ - y₂‖ ≤ (Lxy / μy) * ‖x₁ - x₂‖`. -/
theorem exists_isMaxOn_norm_sub_le_of_pl [NormedAddCommGroup E₁]
    {Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ} {gy : E₁ → E₂ → E₂}
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    {x₁ x₂ : E₁} {y₁ : E₂} (hy₁ : IsMaxOn (f x₁) Set.univ y₁) :
    ∃ y₂ : E₂, IsMaxOn (f x₂) Set.univ y₂ ∧ ‖y₁ - y₂‖ ≤ (Lxy / μy) * ‖x₁ - x₂‖ := by
  have hmin₁ : IsMinOn (-(f x₁)) Set.univ y₁ := fun y _ ↦ neg_le_neg (hy₁ (mem_univ y))
  have hgy₁_zero : gy x₁ y₁ = 0 := neg_eq_zero.1 ((hFy x₁).neg.grad_eq_zero_of_isMin hmin₁)
  have hgy₂_le : ‖gy x₂ y₁‖ ≤ Lxy * ‖x₁ - x₂‖ := by
    calc ‖gy x₂ y₁‖ = ‖gy x₂ y₁ - gy x₁ y₁‖ := by rw [hgy₁_zero, sub_zero]
      _ ≤ Lxy * ‖x₂ - x₁‖ := hGyx x₂ x₁ y₁
      _ = Lxy * ‖x₁ - x₂‖ := by rw [norm_sub_rev]
  obtain ⟨y₂, _, hmax₂, hqg₂⟩ :=
    exists_isMax_and_quadratic_growth_of_max_pl_sSup (hFy x₂) hμy (hbdd x₂) (hpl x₂) y₁
  have hsq : (μy * ‖y₁ - y₂‖) ^ 2 ≤ (Lxy * ‖x₁ - x₂‖) ^ 2 := by
    calc (μy * ‖y₁ - y₂‖) ^ 2 = 2 * μy * ((μy / 2) * ‖y₁ - y₂‖ ^ 2) := by ring
      _ ≤ 2 * μy * (sSup (Set.range (f x₂)) - f x₂ y₁) :=
          mul_le_mul_of_nonneg_left hqg₂ (by positivity)
      _ ≤ ‖gy x₂ y₁‖ ^ 2 := hpl x₂ y₁
      _ ≤ (Lxy * ‖x₁ - x₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgy₂_le 2
  have hle : μy * ‖y₁ - y₂‖ ≤ Lxy * ‖x₁ - x₂‖ :=
    le_of_sq_le_sq_real hsq (mul_nonneg hLxy (norm_nonneg _))
  exact ⟨y₂, hmax₂, by rwa [div_mul_eq_mul_div, le_div_iff₀' hμy]⟩

end ParametricPLAttainment

section ParametricPLDanskinInnerProduct

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}

/-- **Parametric nonconvex Polyak–Łojasiewicz Danskin theorem (`HasFDerivAt` form)**: without
assuming `[CompleteSpace E₁]` or uniqueness of inner maximizers, `x' ↦ sSup (Set.range (f x'))` has
Fréchet derivative `innerSL ℝ (gx x yStar)` at `x` for every maximizer `yStar` of `f x`. -/
theorem hasFDerivAt_sSup_range_of_pl
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    {x : E₁} {yStar : E₂} (hyStar : IsMaxOn (f x) Set.univ yStar) :
    HasFDerivAt (fun x' ↦ sSup (Set.range (f x'))) (innerSL ℝ (gx x yStar)) x := by
  let Φ : E₁ → ℝ := fun x' ↦ sSup (Set.range (f x'))
  have hΦ_eq : ∀ {w : E₁} {u : E₂}, IsMaxOn (f w) Set.univ u → Φ w = f w u := fun {w u} hu ↦ by
    simpa only [Φ, image_univ] using sSup_image_eq_of_isMaxOn (mem_univ u) hu
  set C : ℝ := Lx / 2 + Lxy ^ 2 / μy
  have hC_nn : 0 ≤ C := add_nonneg (div_nonneg (hFx yStar).nonneg zero_le_two)
    (div_nonneg (sq_nonneg Lxy) hμy.le)
  have hquad : ∀ x' : E₁, |Φ x' - Φ x - ⟪gx x yStar, x' - x⟫_ℝ| ≤ C * ‖x' - x‖ ^ 2 := by
    intro x'
    have hΦx : Φ x = f x yStar := hΦ_eq hyStar
    have hlow : -((Lx / 2) * ‖x' - x‖ ^ 2) ≤ Φ x' - Φ x - ⟪gx x yStar, x' - x⟫_ℝ := by
      linarith [(abs_le.1 ((hFx yStar).abs_sub_sub_inner_le x x')).1,
        le_csSup (hbdd x') (mem_range_self yStar)]
    obtain ⟨y', hy'_max, hy'_dist⟩ :=
      exists_isMaxOn_norm_sub_le_of_pl hFy hGyx hLxy hμy hbdd hpl (x₂ := x') hyStar
    have hΦx' : Φ x' = f x' y' := hΦ_eq hy'_max
    have hup : Φ x' - Φ x - ⟪gx x yStar, x' - x⟫_ℝ ≤ C * ‖x' - x‖ ^ 2 := by
      have hf_le : f x y' ≤ Φ x := le_csSup (hbdd x) (mem_range_self y')
      have hsm := (hFx y').apply_le_add_inner_add_div_norm_sq x x'
      have hdiff_in : ⟪gx x y', x' - x⟫_ℝ - ⟪gx x yStar, x' - x⟫_ℝ ≤
          (Lxy ^ 2 / μy) * ‖x' - x‖ ^ 2 := by
        rw [← inner_sub_left]
        calc ⟪gx x y' - gx x yStar, x' - x⟫_ℝ
            ≤ ‖gx x y' - gx x yStar‖ * ‖x' - x‖ := real_inner_le_norm _ _
          _ ≤ (Lxy * ‖y' - yStar‖) * ‖x' - x‖ :=
              mul_le_mul_of_nonneg_right (hGxy x y' yStar) (norm_nonneg _)
          _ ≤ (Lxy * ((Lxy / μy) * ‖x - x'‖)) * ‖x' - x‖ := by
              rw [norm_sub_rev y' yStar]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hy'_dist hLxy) (norm_nonneg _)
          _ = (Lxy ^ 2 / μy) * ‖x' - x‖ ^ 2 := by rw [norm_sub_rev x x']; ring
      dsimp only [C]; linarith
    refine abs_le.2 ⟨?_, hup⟩
    have hnn : 0 ≤ (Lxy ^ 2 / μy) * ‖x' - x‖ ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg Lxy) hμy.le) (sq_nonneg _)
    dsimp only [C]; linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by linarith : 0 < C + 1))] with x' hx'
  rw [Metric.mem_ball, dist_eq_norm] at hx'
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  calc |Φ x' - Φ x - ⟪gx x yStar, x' - x⟫_ℝ| ≤ C * ‖x' - x‖ ^ 2 := hquad x'
    _ ≤ (C + 1) * ‖x' - x‖ * ‖x' - x‖ := by
        simpa only [sq, mul_assoc] using
          mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (sq_nonneg ‖x' - x‖)
    _ ≤ ε * ‖x' - x‖ :=
        mul_le_mul_of_nonneg_right ((lt_div_iff₀' (by linarith)).1 hx').le (norm_nonneg _)

/-- **Selection invariance of `gx x` across all global maximizers** of `f x`. -/
theorem gx_eq_of_isMaxOn_of_pl
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    {x : E₁} {y₁ y₂ : E₂} (hy₁ : IsMaxOn (f x) Set.univ y₁) (hy₂ : IsMaxOn (f x) Set.univ y₂) :
    gx x y₁ = gx x y₂ := by
  have hd₁ := hasFDerivAt_sSup_range_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl hy₁
  have hd₂ := hasFDerivAt_sSup_range_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl hy₂
  have hdiff := DFunLike.congr_fun (hd₁.unique hd₂) (gx x y₁ - gx x y₂)
  simp only [innerSL_apply_apply] at hdiff
  have h0 : ⟪gx x y₁ - gx x y₂, gx x y₁ - gx x y₂⟫_ℝ = 0 := by rw [inner_sub_left, hdiff, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **Global `(Lx + Lxy ^ 2 / μy)`-smoothness of the PŁ supremum envelope** for any selection. -/
theorem hasLipschitzGrad_sSup_range_of_pl_selection {yStar : E₁ → E₂}
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    (hyStar : ∀ x : E₁, IsMaxOn (f x) Set.univ (yStar x)) :
    TauCeti.HasLipschitzGrad (Lx + Lxy ^ 2 / μy)
      (fun x ↦ sSup (Set.range (f x))) (fun x ↦ gx x (yStar x)) := by
  refine ⟨add_nonneg (hFx 0).nonneg (div_nonneg (sq_nonneg Lxy) hμy.le),
    fun x ↦ hasFDerivAt_sSup_range_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl (hyStar x),
    fun x₁ x₂ ↦ ?_⟩
  obtain ⟨y₂, hy₂_max, hy₂_dist⟩ :=
    exists_isMaxOn_norm_sub_le_of_pl hFy hGyx hLxy hμy hbdd hpl (x₂ := x₂) (hyStar x₁)
  dsimp only
  rw [gx_eq_of_isMaxOn_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl (hyStar x₂) hy₂_max]
  calc ‖gx x₁ (yStar x₁) - gx x₂ y₂‖
      ≤ ‖gx x₁ (yStar x₁) - gx x₂ (yStar x₁)‖ + ‖gx x₂ (yStar x₁) - gx x₂ y₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ‖yStar x₁ - y₂‖ :=
        add_le_add ((hFx (yStar x₁)).lipschitz x₁ x₂) (hGxy x₂ (yStar x₁) y₂)
    _ ≤ Lx * ‖x₁ - x₂‖ + Lxy * ((Lxy / μy) * ‖x₁ - x₂‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hy₂_dist hLxy)
    _ = (Lx + Lxy ^ 2 / μy) * ‖x₁ - x₂‖ := by ring

end ParametricPLDanskinInnerProduct

section ParametricPLDanskinHilbert

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  {Lx Ly Lxy μy : ℝ} {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}

/-- **Parametric nonconvex Polyak–Łojasiewicz Danskin theorem (`HasGradientAt` form)**. -/
theorem hasGradientAt_sSup_range_of_pl
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    {x : E₁} {yStar : E₂} (hyStar : IsMaxOn (f x) Set.univ yStar) :
    HasGradientAt (fun x' ↦ sSup (Set.range (f x'))) (gx x yStar) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_sSup_range_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl hyStar)

/-- **Envelope `gradient` formula** `gradient (fun x' ↦ sSup (Set.range (f x'))) x = gx x yStar`. -/
theorem gradient_sSup_range_eq_of_pl
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2)
    {x : E₁} {yStar : E₂} (hyStar : IsMaxOn (f x) Set.univ yStar) :
    gradient (fun x' ↦ sSup (Set.range (f x'))) x = gx x yStar :=
  (hasGradientAt_sSup_range_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl hyStar).gradient

/-- **Global `(Lx + Lxy ^ 2 / μy)`-smoothness of `x ↦ sSup (Set.range (f x))`**. -/
theorem hasLipschitzGrad_sSup_range_of_pl
    (hFx : ∀ y : E₂, TauCeti.HasLipschitzGrad Lx (fun x ↦ f x y) (fun x ↦ gx x y))
    (hGxy : ∀ (x : E₁) (y₁ y₂ : E₂), ‖gx x y₁ - gx x y₂‖ ≤ Lxy * ‖y₁ - y₂‖)
    (hFy : ∀ x : E₁, TauCeti.HasLipschitzGrad Ly (f x) (gy x))
    (hGyx : ∀ (x₁ x₂ : E₁) (y : E₂), ‖gy x₁ y - gy x₂ y‖ ≤ Lxy * ‖x₁ - x₂‖)
    (hLxy : 0 ≤ Lxy) (hμy : 0 < μy) (hbdd : ∀ x : E₁, BddAbove (Set.range (f x)))
    (hpl : ∀ (x : E₁) (y : E₂), 2 * μy * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2) :
    TauCeti.HasLipschitzGrad (Lx + Lxy ^ 2 / μy)
      (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) := by
  choose yStar hyStar _ using exists_isMaxOn_univ_of_pl hFy hμy hbdd hpl
  have hsel := hasLipschitzGrad_sSup_range_of_pl_selection hFx hGxy hFy hGyx hLxy hμy hbdd hpl
    hyStar
  have hgrad_eq : (fun x ↦ gx x (yStar x)) = gradient (fun x' ↦ sSup (Set.range (f x'))) :=
    funext fun x ↦
      (gradient_sSup_range_eq_of_pl hFx hGxy hFy hGyx hLxy hμy hbdd hpl (hyStar x)).symm
  rwa [hgrad_eq] at hsel

end ParametricPLDanskinHilbert

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma abs_plNonconvexWitness_deriv_sub_le (t₁ t₂ : ℝ) :
    |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))| ≤ 8 * |t₁ - t₂| := by
  have h1 : |2 * (t₁ - t₂)| = 2 * |t₁ - t₂| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| ≤ 6 * |t₁ - t₂| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    have hsin := Real.abs_sin_sub_sin_le (2 * t₁) (2 * t₂)
    rw [show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
    linarith
  calc |(2 * t₁ + 3 * Real.sin (2 * t₁)) - (2 * t₂ + 3 * Real.sin (2 * t₂))|
      = |2 * (t₁ - t₂) + 3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := by ring_nf
    _ ≤ |2 * (t₁ - t₂)| + |3 * (Real.sin (2 * t₁) - Real.sin (2 * t₂))| := abs_add_le _ _
    _ ≤ 8 * |t₁ - t₂| := by linarith

private lemma fin2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; exact (Fin.forall_fin_two (p := fun j ↦ u j = v j)).2 ⟨h0, h1⟩ i

private lemma fin2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma fin2_inner (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma hasFDerivAt_half_norm_sq_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z : E) :
    HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ z) z := by
  have h := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt z
  have hfn : (fun w : E ↦ ‖w‖ ^ 2 / 2) = fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by ext w; ring
  rwa [hfn] at h

private lemma hasLipschitzGrad_fin2_plDiff :
    TauCeti.HasLipschitzGrad 8
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.plNonconvexWitness (v 0) + v 1 ^ 2)
      (fun v : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![2 * v 0 + 3 * Real.sin (2 * v 0), 2 * v 1]) := by
  refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (innerSL ℝ e₀) v := by
      rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, u⟫_ℝ) = fun u ↦ u 0 by
        ext u; rw [fin2_inner]; change 1 * u 0 + 0 * u 1 = u 0; ring]
      exact (innerSL ℝ e₀).hasFDerivAt
    have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) (innerSL ℝ e₁) v := by
      rw [← show (fun u : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₁, u⟫_ℝ) = fun u ↦ u 1 by
        ext u; rw [fin2_inner]; change 0 * u 0 + 1 * u 1 = u 1; ring]
      exact (innerSL ℝ e₁).hasFDerivAt
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * v 1) (v 1) := by
      have h := HasDerivAt.mul (hasDerivAt_id' (v 1)) (hasDerivAt_id' (v 1))
      have hfn : ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) = fun s : ℝ ↦ s ^ 2 := by ext s; simp [sq]
      rwa [hfn, show 1 * v 1 + v 1 * 1 = 2 * v 1 by ring] at h
    refine (((TauCeti.hasDerivAt_plNonconvexWitness (v 0)).comp_hasFDerivAt v hp0).add
      (hsq.comp_hasFDerivAt v hp1)).congr_fderiv ?_
    ext u; rw [add_apply, smul_apply, smul_apply, innerSL_apply_apply, innerSL_apply_apply,
      innerSL_apply_apply, fin2_inner e₀ u, fin2_inner e₁ u, fin2_inner _ u]
    change (2 * v 0 + 3 * Real.sin (2 * v 0)) * (1 * u 0 + 0 * u 1) +
        2 * v 1 * (0 * u 0 + 1 * u 1) = (2 * v 0 + 3 * Real.sin (2 * v 0)) * u 0 + 2 * v 1 * u 1
    ring
  · refine le_of_sq_le_sq_real ?_ (mul_nonneg (by norm_num) (norm_nonneg _))
    rw [mul_pow, fin2_norm_sq, fin2_norm_sq]
    have h0_le := pow_le_pow_left₀ (abs_nonneg _)
      (abs_plNonconvexWitness_deriv_sub_le (v₁ 0) (v₂ 0)) 2
    rw [sq_abs, mul_pow, sq_abs, show v₁ 0 - v₂ 0 = (v₁ - v₂) 0 from rfl] at h0_le
    have h1_le : (2 * v₁ 1 - 2 * v₂ 1) ^ 2 ≤ 8 ^ 2 * (v₁ - v₂) 1 ^ 2 := by
      change (2 * v₁ 1 - 2 * v₂ 1) ^ 2 ≤ 8 ^ 2 * (v₁ 1 - v₂ 1) ^ 2
      have hsq1 : (2 * v₁ 1 - 2 * v₂ 1) ^ 2 = 4 * (v₁ 1 - v₂ 1) ^ 2 := by ring
      linarith [sq_nonneg (v₁ 1 - v₂ 1)]
    change ((2 * v₁ 0 + 3 * Real.sin (2 * v₁ 0)) - (2 * v₂ 0 + 3 * Real.sin (2 * v₂ 0))) ^ 2 +
        (2 * v₁ 1 - 2 * v₂ 1) ^ 2 ≤ 8 ^ 2 * ((v₁ - v₂) 0 ^ 2 + (v₁ - v₂) 1 ^ 2)
    linarith

/-- **Coupled nonconcave Polyak–Łojasiewicz Danskin witness on `EuclideanSpace ℝ (Fin 2)`**. -/
theorem plDanskinNonconcave_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let dpl : ℝ → ℝ := fun t ↦ 2 * t + 3 * Real.sin (2 * t)
    let f : E → E → ℝ := fun x y ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - TauCeti.plNonconvexWitness (y 0 - x 0) - (y 1 - x 1) ^ 2
    let gy : E → E → E := fun x y ↦ WithLp.toLp 2 ![-dpl (y 0 - x 0), -2 * (y 1 - x 1)]
    let gx : E → E → E := fun x y ↦ x - gy x y
    (∀ x : E, ¬ ConcaveOn ℝ Set.univ (f x)) ∧
      (∀ y : E, TauCeti.HasLipschitzGrad 9 (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
      (∀ (x : E) (y₁ y₂ : E), ‖gx x y₁ - gx x y₂‖ ≤ 8 * ‖y₁ - y₂‖) ∧
      (∀ x : E, TauCeti.HasLipschitzGrad 8 (f x) (gy x)) ∧
      (∀ (x₁ x₂ : E) (y : E), ‖gy x₁ y - gy x₂ y‖ ≤ 8 * ‖x₁ - x₂‖) ∧
      (∀ x : E, BddAbove (Set.range (f x))) ∧
      (∀ (x y : E), 2 * (1 / 32 : ℝ) * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2) ∧
      (∀ x : E, sSup (Set.range (f x)) = (1 / 2 : ℝ) * ‖x‖ ^ 2 ∧
        gradient (fun x' ↦ sSup (Set.range (f x'))) x = x) ∧
      TauCeti.HasLipschitzGrad (9 + 8 ^ 2 / (1 / 32 : ℝ))
        (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) := by
  intro E dpl f gy gx
  let gDiff : E → ℝ := fun v ↦ TauCeti.plNonconvexWitness (v 0) + v 1 ^ 2
  let dgDiff : E → E := fun v ↦ WithLp.toLp 2 ![dpl (v 0), 2 * v 1]
  have hf_eq : ∀ x y : E, f x y = (1 / 2 : ℝ) * ‖x‖ ^ 2 - gDiff (y - x) := fun x y ↦ by
    change _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 - (TauCeti.plNonconvexWitness (y 0 - x 0) + (y 1 - x 1) ^ 2)
    ring
  have hgy_eq : ∀ x y : E, gy x y = -dgDiff (y - x) := fun x y ↦
    fin2_ext rfl (by change -2 * (y 1 - x 1) = -(2 * (y 1 - x 1)); ring)
  have hnonconc : ∀ x : E, ¬ ConcaveOn ℝ Set.univ (f x) := fun x hconc ↦ by
    refine TauCeti.not_convexOn_plNonconvexWitness ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    let v₁ : E := x + WithLp.toLp 2 ![t₁, 0]; let v₂ : E := x + WithLp.toLp 2 ![t₂, 0]
    have hineq := hconc.2 (mem_univ v₁) (mem_univ v₂) ha hb hab
    have hv0 : (a • v₁ + b • v₂) 0 - x 0 = a * t₁ + b * t₂ := by
      change a * (x 0 + t₁) + b * (x 0 + t₂) - x 0 = a * t₁ + b * t₂
      linarith [show (a + b) * x 0 = x 0 by rw [hab, one_mul]]
    have hv1 : (a • v₁ + b • v₂) 1 - x 1 = 0 := by
      change a * (x 1 + 0) + b * (x 1 + 0) - x 1 = 0
      linarith [show (a + b) * x 1 = x 1 by rw [hab, one_mul]]
    dsimp only [f] at hineq
    rw [hv0, hv1, show v₁ 0 - x 0 = t₁ by change (x 0 + t₁) - x 0 = t₁; ring,
      show v₁ 1 - x 1 = 0 by change (x 1 + 0) - x 1 = 0; ring,
      show v₂ 0 - x 0 = t₂ by change (x 0 + t₂) - x 0 = t₂; ring,
      show v₂ 1 - x 1 = 0 by change (x 1 + 0) - x 1 = 0; ring] at hineq
    have hcx : (a + b) * ((1 / 2 : ℝ) * ‖x‖ ^ 2) = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rw [hab, one_mul]
    simp only [smul_eq_mul] at hineq ⊢; linarith
  have hgy_lip_y : ∀ (x y₁ y₂ : E), ‖gy x y₁ - gy x y₂‖ ≤ 8 * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    rw [hgy_eq x y₁, hgy_eq x y₂, neg_sub_neg, norm_sub_rev]
    simpa [sub_sub_sub_cancel_right] using hasLipschitzGrad_fin2_plDiff.lipschitz (y₁ - x) (y₂ - x)
  have hgy_lip_x : ∀ (x₁ x₂ y : E), ‖gy x₁ y - gy x₂ y‖ ≤ 8 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    rw [hgy_eq x₁ y, hgy_eq x₂ y, neg_sub_neg, norm_sub_rev]
    have h := hasLipschitzGrad_fin2_plDiff.lipschitz (y - x₁) (y - x₂)
    rwa [show (y - x₁) - (y - x₂) = -(x₁ - x₂) by abel, norm_neg] at h
  have hgx_lip_y : ∀ (x y₁ y₂ : E), ‖gx x y₁ - gx x y₂‖ ≤ 8 * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    rw [show gx x y₁ - gx x y₂ = -(gy x y₁ - gy x y₂) by dsimp only [gx]; abel, norm_neg]
    exact hgy_lip_y x y₁ y₂
  have hFy : ∀ x : E, TauCeti.HasLipschitzGrad 8 (f x) (gy x) := by
    refine fun x ↦ ⟨by norm_num, fun y ↦ ?_, hgy_lip_y x⟩
    rw [show f x = fun v ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - gDiff (v - x) from funext (hf_eq x), hgy_eq x y]
    have hd := (hasLipschitzGrad_fin2_plDiff.hasFDerivAt (y - x)).comp y
      ((hasFDerivAt_id y).sub_const x)
    refine ((hasFDerivAt_const _ y).sub hd).congr_fderiv (by ext u; simp [dgDiff, dpl,
      innerSL_apply_apply])
  have hFx : ∀ y : E, TauCeti.HasLipschitzGrad 9 (fun x ↦ f x y) (fun x ↦ gx x y) := by
    refine fun y ↦ ⟨by norm_num, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
    · rw [show (fun z ↦ f z y) = fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - gDiff (y - z) from
        funext fun z ↦ hf_eq z y]
      have hd := (hasLipschitzGrad_fin2_plDiff.hasFDerivAt (y - x)).comp x
        ((hasFDerivAt_id x).const_sub y)
      refine ((hasFDerivAt_half_norm_sq_hilbert x).sub hd).congr_fderiv
        (by ext u; simp [gx, hgy_eq x y, dgDiff, dpl, innerSL_apply_apply])
    · rw [show gx x₁ y - gx x₂ y = (x₁ - x₂) - (gy x₁ y - gy x₂ y) by dsimp only [gx]; abel]
      calc ‖(x₁ - x₂) - (gy x₁ y - gy x₂ y)‖ ≤ ‖x₁ - x₂‖ + ‖gy x₁ y - gy x₂ y‖ := norm_sub_le _ _
        _ ≤ ‖x₁ - x₂‖ + 8 * ‖x₁ - x₂‖ := add_le_add le_rfl (hgy_lip_x x₁ x₂ y)
        _ = 9 * ‖x₁ - x₂‖ := by ring
  have hmax_self : ∀ x : E, IsMaxOn (f x) Set.univ x := fun x y _ ↦ by
    change f x y ≤ f x x; dsimp only [f]
    simp only [sub_self, TauCeti.plNonconvexWitness_zero, zero_pow two_ne_zero, sub_zero]
    linarith [TauCeti.plNonconvexWitness_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
  have hsup_eq : ∀ x : E, sSup (Set.range (f x)) = (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [show sSup (Set.range (f x)) = f x x by
      simpa only [image_univ] using sSup_image_eq_of_isMaxOn (mem_univ x) (hmax_self x)]
    simp [f]
  have hbdd : ∀ x : E, BddAbove (Set.range (f x)) := fun x ↦
    ⟨(1 / 2 : ℝ) * ‖x‖ ^ 2, by rintro _ ⟨y, rfl⟩; simpa [f] using hmax_self x (mem_univ y)⟩
  have hpl : ∀ (x y : E), 2 * (1 / 32 : ℝ) * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2 := by
    intro x y; rw [hsup_eq x, fin2_norm_sq (gy x y)]
    have hpl0 := TauCeti.isPolyakLojasiewicz_plNonconvexWitness.two_mul_sub_le_norm_sq (y 0 - x 0)
    rw [sub_zero, Real.norm_eq_abs, sq_abs] at hpl0
    have hgy0 : (gy x y 0) ^ 2 = dpl (y 0 - x 0) ^ 2 := by change (-dpl _) ^ 2 = _; ring
    have hgy1 : 2 * (1 / 32 : ℝ) * (y 1 - x 1) ^ 2 ≤ (gy x y 1) ^ 2 := by
      change 2 * (1 / 32 : ℝ) * (y 1 - x 1) ^ 2 ≤ (-2 * (y 1 - x 1)) ^ 2
      linarith [sq_nonneg (y 1 - x 1)]
    rw [hgy0]; dsimp only [f, dpl] at hpl0 ⊢; linarith
  have hsmooth_env := hasLipschitzGrad_sSup_range_of_pl hFx hgx_lip_y hFy hgy_lip_x
    (by norm_num) (by norm_num) hbdd hpl
  refine ⟨hnonconc, hFx, hgx_lip_y, hFy, hgy_lip_x, hbdd, hpl, fun x ↦ ⟨hsup_eq x, ?_⟩, hsmooth_env⟩
  rw [gradient_sSup_range_eq_of_pl hFx hgx_lip_y hFy hgy_lip_x (by norm_num) (by norm_num)
    hbdd hpl (hmax_self x)]
  exact fin2_ext
    (by change x 0 - -(2 * (x 0 - x 0) + 3 * Real.sin (2 * (x 0 - x 0))) = x 0; simp)
    (by change x 1 - -2 * (x 1 - x 1) = x 1; ring)

/-- **Quadratic sharpness witness on `EuclideanSpace ℝ (Fin 2)`** proving exactness of
`1 + 4 ^ 2 / 1 = 17` and refuting `4 + 4 / 1`. -/
theorem plDanskinSharpness_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → E → ℝ := fun x y ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ - (1 / 2 : ℝ) * ‖y‖ ^ 2
    let gx : E → E → E := fun x y ↦ x + (4 : ℝ) • y
    let gy : E → E → E := fun x y ↦ (4 : ℝ) • x - y
    (∀ y : E, TauCeti.HasLipschitzGrad 4 (fun x ↦ f x y) (fun x ↦ gx x y)) ∧
      (∀ (x : E) (y₁ y₂ : E), ‖gx x y₁ - gx x y₂‖ ≤ 4 * ‖y₁ - y₂‖) ∧
      (∀ x : E, TauCeti.HasLipschitzGrad 4 (f x) (gy x)) ∧
      (∀ (x₁ x₂ : E) (y : E), ‖gy x₁ y - gy x₂ y‖ ≤ 4 * ‖x₁ - x₂‖) ∧
      (∀ x : E, BddAbove (Set.range (f x))) ∧
      (∀ (x y : E), 2 * (1 : ℝ) * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad (1 + 4 ^ 2 / (1 : ℝ))
        (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) ∧
      TauCeti.HasLipschitzGrad (4 + 4 ^ 2 / (1 : ℝ))
        (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) ∧
      (∀ L : ℝ, L < 1 + 4 ^ 2 / (1 : ℝ) →
        ¬ TauCeti.HasLipschitzGrad L
          (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x'))))) ∧
      ¬ TauCeti.HasLipschitzGrad (4 + 4 / (1 : ℝ))
        (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) := by
  intro E f gx gy
  have hFx1 : ∀ y : E, TauCeti.HasLipschitzGrad 1 (fun x ↦ f x y) (fun x ↦ gx x y) := by
    refine fun y ↦ ⟨zero_le_one, fun x ↦ ?_, fun x₁ x₂ ↦ by simp [gx]⟩
    have hlin : HasFDerivAt (fun w : E ↦ 4 * ⟪w, y⟫_ℝ) (innerSL ℝ ((4 : ℝ) • y)) x := by
      rw [show (fun w : E ↦ 4 * ⟪w, y⟫_ℝ) = fun w : E ↦ ⟪(4 : ℝ) • y, w⟫_ℝ by
        ext w; rw [real_inner_smul_left, real_inner_comm]]
      exact (innerSL ℝ ((4 : ℝ) • y)).hasFDerivAt
    refine (((hasFDerivAt_half_norm_sq_hilbert x).add hlin).sub_const
      ((1 / 2 : ℝ) * ‖y‖ ^ 2)).congr_fderiv (by ext u; simp [gx, innerSL_apply_apply])
  have hFy1 : ∀ x : E, TauCeti.HasLipschitzGrad 1 (f x) (gy x) := by
    refine fun x ↦ ⟨zero_le_one, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · have hlin : HasFDerivAt (fun w : E ↦ 4 * ⟪x, w⟫_ℝ) (innerSL ℝ ((4 : ℝ) • x)) y := by
        rw [show (fun w : E ↦ 4 * ⟪x, w⟫_ℝ) = fun w : E ↦ ⟪(4 : ℝ) • x, w⟫_ℝ by
          ext w; rw [real_inner_smul_left]]
        exact (innerSL ℝ ((4 : ℝ) • x)).hasFDerivAt
      refine (((hlin.const_add ((1 / 2 : ℝ) * ‖x‖ ^ 2)).sub
        (hasFDerivAt_half_norm_sq_hilbert y))).congr_fderiv
          (by ext u; simp [gy, innerSL_apply_apply])
    · rw [show gy x y₁ - gy x y₂ = -(y₁ - y₂) by dsimp only [gy]; abel, norm_neg, one_mul]
  have hGxy : ∀ (x : E) (y₁ y₂ : E), ‖gx x y₁ - gx x y₂‖ ≤ 4 * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    rw [show gx x y₁ - gx x y₂ = (4 : ℝ) • (y₁ - y₂) by dsimp only [gx]; rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hGyx : ∀ (x₁ x₂ : E) (y : E), ‖gy x₁ y - gy x₂ y‖ ≤ 4 * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    rw [show gy x₁ y - gy x₂ y = (4 : ℝ) • (x₁ - x₂) by dsimp only [gy]; rw [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hcomp_sq : ∀ x y : E,
      f x y = (17 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖y - (4 : ℝ) • x‖ ^ 2 := fun x y ↦ by
    have hexp := norm_sub_sq_real y ((4 : ℝ) • x)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      real_inner_comm x y] at hexp
    dsimp only [f]; linarith
  have hmax : ∀ x : E, IsMaxOn (f x) Set.univ ((4 : ℝ) • x) := fun x y _ ↦ by
    change f x y ≤ f x ((4 : ℝ) • x)
    rw [hcomp_sq x y, hcomp_sq x ((4 : ℝ) • x), sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, sub_zero]
    linarith [sq_nonneg ‖y - (4 : ℝ) • x‖]
  have hsup_eq : ∀ x : E, sSup (Set.range (f x)) = (17 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by
    rw [show sSup (Set.range (f x)) = f x ((4 : ℝ) • x) by
      simpa only [image_univ] using sSup_image_eq_of_isMaxOn (mem_univ _) (hmax x), hcomp_sq]
    simp
  have hbdd : ∀ x : E, BddAbove (Set.range (f x)) := fun x ↦
    ⟨(17 / 2 : ℝ) * ‖x‖ ^ 2, by
      rintro _ ⟨y, rfl⟩; rw [hcomp_sq x y]; linarith [sq_nonneg ‖y - (4 : ℝ) • x‖]⟩
  have hpl : ∀ (x y : E), 2 * (1 : ℝ) * (sSup (Set.range (f x)) - f x y) ≤ ‖gy x y‖ ^ 2 := by
    intro x y; rw [hsup_eq x, hcomp_sq x y, norm_sub_rev ((4 : ℝ) • x) y]; linarith
  have h17 := hasLipschitzGrad_sSup_range_of_pl hFx1 hGxy hFy1 hGyx (by norm_num) one_pos hbdd hpl
  have hFx4 := fun y : E ↦ (hFx1 y).mono (by norm_num : (1 : ℝ) ≤ 4)
  have hFy4 := fun x : E ↦ (hFy1 x).mono (by norm_num : (1 : ℝ) ≤ 4)
  have h20 := hasLipschitzGrad_sSup_range_of_pl hFx4 hGxy hFy4 hGyx (by norm_num) one_pos hbdd hpl
  have hnot_lt : ∀ L : ℝ, L < 1 + 4 ^ 2 / (1 : ℝ) → ¬ TauCeti.HasLipschitzGrad L
      (fun x ↦ sSup (Set.range (f x))) (gradient (fun x' ↦ sSup (Set.range (f x')))) := by
    intro L hL hlip
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    have hsq : ‖e₀‖ ^ 2 = 1 ^ 2 := by
      rw [fin2_norm_sq]; change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2; norm_num
    have he₀_norm : ‖e₀‖ = 1 := le_antisymm (le_of_sq_le_sq_real hsq.le zero_le_one)
      (le_of_sq_le_sq_real hsq.symm.le (norm_nonneg e₀))
    have hgrad_e₀ : gradient (fun x' ↦ sSup (Set.range (f x'))) e₀ = (17 : ℝ) • e₀ := by
      rw [gradient_sSup_range_eq_of_pl hFx1 hGxy hFy1 hGyx (by norm_num) one_pos hbdd hpl (hmax e₀)]
      exact fin2_ext (by change (1 : ℝ) + 4 * (4 * 1) = 17 * 1; norm_num)
        (by change (0 : ℝ) + 4 * (4 * 0) = 17 * 0; norm_num)
    have hgrad_0 : gradient (fun x' ↦ sSup (Set.range (f x'))) 0 = 0 := by
      rw [gradient_sSup_range_eq_of_pl hFx1 hGxy hFy1 hGyx (by norm_num) one_pos hbdd hpl (hmax 0)]
      simp [gx]
    have hbd := hlip.lipschitz e₀ 0
    rw [hgrad_e₀, hgrad_0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num),
      he₀_norm, mul_one, mul_one] at hbd
    linarith
  exact ⟨hFx4, hGxy, hFy4, hGyx, hbdd, hpl, h17, h20, hnot_lt, hnot_lt _ (by norm_num)⟩

end Witnesses

end Optimization

end
