module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm
public import PaperLib.Analysis.CoronaCauchyBeltrami.MRSmoothReg
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Complex.Beltrami.Holder
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Holder.Rescaling

/-!
# Smooth Compactly Supported Beltrami Global Diffeomorphisms

Building on the global `C¹` Beltrami solutions from `SmoothRegularity`, this module establishes
local Stoïlow factorization for `C¹` Beltrami solutions and proves that the canonical solution
`f z = z + T h z` is a global `C¹`-diffeomorphism `ℂ ≃ₜ ℂ` with strictly positive complex Jacobian
everywhere.

## Main results

- `Complex.exists_smoothCompactBeltrami_homeomorph`: constructs a continuous compactly supported
  source `h ∈ Lᵖ(ℂ)` and a global `C¹`-diffeomorphism `f : ℂ ≃ₜ ℂ` with
  `f z = z + T h z`, `∂_{\bar z} f = h = μ ∂_z f`, `0 < J_f z` everywhere, holomorphicity off
  `closedBall 0 R`, and `f z - z → 0` along `cobounded ℂ`.
-/

public section

namespace Complex

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace Bornology
open scoped ENNReal NNReal ComplexConjugate

/-! ### Part 1: Local Stoïlow factorization for `C¹` Beltrami solutions -/

/-- Multiplicativity of the complex Jacobian under composition of real-differentiable maps. -/
private theorem complexJacobian_comp {g f : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    complexJacobian (g ∘ f) z = complexJacobian g (f z) * complexJacobian f z := by
  rw [← mr_det_fderiv_eq_cJac, ← mr_det_fderiv_eq_cJac,
    ← mr_det_fderiv_eq_cJac, fderiv_comp z hg hf,
    ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
  exact LinearMap.det_comp (fderiv ℝ g (f z)).toLinearMap (fderiv ℝ f z).toLinearMap

/-- Hyperbolic disc bound: for `‖c‖ < 1` and `‖a‖ < 1`, `‖(a - c) / (1 - conj c * a)‖ < 1`. -/
private theorem norm_mobius_sub_lt_one {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ < 1) :
    ‖(a - c) / (1 - conj c * a)‖ < 1 := by
  have hca : ‖conj c * a‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖c‖ * ‖a‖ < 1 * 1 := mul_lt_mul'' hc ha (norm_nonneg c) (norm_nonneg a)
      _ = 1 := one_mul 1
  have hden_pos : 0 < ‖1 - conj c * a‖ := by
    have : 1 - ‖conj c * a‖ ≤ ‖1 - conj c * a‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (conj c * a)
    linarith
  rw [norm_div, div_lt_one hden_pos]
  have hsq : Complex.normSq (a - c) < Complex.normSq (1 - conj c * a) := by
    have hdiff : Complex.normSq (1 - conj c * a) - Complex.normSq (a - c) =
        (1 - Complex.normSq c) * (1 - Complex.normSq a) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hc2 : Complex.normSq c < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg c]
    have ha2 : Complex.normSq a < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    linarith [mul_pos (sub_pos.2 hc2) (sub_pos.2 ha2)]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  nlinarith [norm_nonneg (a - c), norm_nonneg (1 - conj c * a)]

/-- **Local Stoïlow factorization** for a `C¹` solution `f` of `∂_{\bar z} f = μ ∂_z f` with
`C¹` coefficient `μ` (`‖μ‖ ≤ k < 1`): near every `z₀ ∈ ℂ`, `f = F ∘ e` where `e` is a local
`C¹`-diffeomorphism with positive Jacobian and `F` is holomorphic on `e.target`. -/
private theorem exists_local_stoilow_factorization {k : ℝ} (hk1 : k < 1)
    {f μ : ℂ → ℂ} (hf_cd : ContDiff ℝ 1 f) (hμ_cd : ContDiff ℝ 1 μ)
    (hμ_b : ∀ z, ‖μ z‖ ≤ k)
    (hbelt : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) (z₀ : ℂ) :
    ∃ (e : OpenPartialHomeomorph ℂ ℂ) (F : ℂ → ℂ),
      z₀ ∈ e.source ∧
      DifferentiableOn ℂ F e.target ∧
      (∀ z ∈ e.source, f z = F (e z)) ∧
      (∀ z ∈ e.source, DifferentiableAt ℝ e z ∧ 0 < complexJacobian e z ∧
        complexJacobian f z = ‖deriv F (e z)‖ ^ 2 * complexJacobian e z) := by
  set c : ℂ := μ z₀
  have hc_lt : ‖c‖ < 1 := (hμ_b z₀).trans_lt hk1
  have hcsq_lt : Complex.normSq c < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg c]
  have hcsq_ne : Complex.normSq c ≠ 1 := hcsq_lt.ne
  let L : ℂ ≃L[ℝ] ℂ := TauCeti.Beltrami.linearEquiv c hcsq_ne
  -- Change coordinates `z = z₀ + L.symm ζ` so the new coefficient `μ̃` vanishes at `0`.
  let φ : ℂ → ℂ := fun ζ ↦ z₀ + L.symm ζ
  let ftilde : ℂ → ℂ := f ∘ φ
  let μtilde : ℂ → ℂ := fun ζ ↦ (μ (φ ζ) - c) / (1 - conj c * μ (φ ζ))
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.add L.symm.contDiff
  have hft_cd : ContDiff ℝ 1 ftilde := hf_cd.comp hφ_cd
  have hden_ne : ∀ ζ : ℂ, 1 - conj c * μ (φ ζ) ≠ 0 := fun ζ ↦ by
    have hmul : ‖conj c * μ (φ ζ)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖c‖ * ‖μ (φ ζ)‖ < 1 * 1 :=
            mul_lt_mul'' hc_lt ((hμ_b _).trans_lt hk1) (norm_nonneg c) (norm_nonneg _)
        _ = 1 := one_mul 1
    intro h0
    have heq : conj c * μ (φ ζ) = 1 := (sub_eq_zero.1 h0).symm
    rw [heq, norm_one] at hmul
    exact lt_irrefl 1 hmul
  have hμt_cd : ContDiff ℝ 1 μtilde := by
    have hnum : ContDiff ℝ 1 (fun ζ ↦ μ (φ ζ) - c) := (hμ_cd.comp hφ_cd).sub contDiff_const
    have hden : ContDiff ℝ 1 (fun ζ ↦ 1 - conj c * μ (φ ζ)) :=
      contDiff_const.sub (contDiff_const.mul (hμ_cd.comp hφ_cd))
    have heq : μtilde = fun ζ ↦ (μ (φ ζ) - c) * (1 - conj c * μ (φ ζ))⁻¹ := by
      funext ζ; exact div_eq_mul_inv _ _
    rw [heq]
    exact hnum.mul (hden.inv hden_ne)
  have hμt_zero : μtilde 0 = 0 := by
    simp [μtilde, φ, c]
  have hμt_lt : ∀ ζ : ℂ, ‖μtilde ζ‖ < 1 := fun ζ ↦
    norm_mobius_sub_lt_one ((hμ_b _).trans_lt hk1) hc_lt
  -- Compute Wirtinger derivatives of `φ` and deduce the Beltrami equation for `ftilde`.
  have hφ_wirt : ∀ ζ : ℂ,
      planarWirtingerDeriv φ ζ = ((1 - Complex.normSq c)⁻¹ : ℝ) ∧
      planarWirtingerDerivBar φ ζ = -(((1 - Complex.normSq c)⁻¹ : ℝ) * c) := fun ζ ↦ by
    have hL_eq : L.symm.toContinuousLinearMap =
        mrWirtCLM ((1 - Complex.normSq c)⁻¹ : ℝ)
          (-(((1 - Complex.normSq c)⁻¹ : ℝ) * c)) := by
      ext v
      dsimp only [L]
      simp only [mr_wirtCLM_apply, ContinuousLinearEquiv.coe_coe,
        TauCeti.Beltrami.linearEquiv_symm_apply, Complex.real_smul]
      ring
    have hfd : HasFDerivAt φ (mrWirtCLM ((1 - Complex.normSq c)⁻¹ : ℝ)
        (-(((1 - Complex.normSq c)⁻¹ : ℝ) * c))) ζ :=
      hL_eq ▸ (L.symm.hasFDerivAt (x := ζ)).const_add z₀
    exact beurling_wirtingerDeriv_of_hasFDerivAt hfd
  have hft_belt : ∀ ζ : ℂ,
      planarWirtingerDerivBar ftilde ζ = μtilde ζ * planarWirtingerDeriv ftilde ζ := fun ζ ↦ by
    have hdf : DifferentiableAt ℝ f (φ ζ) := hf_cd.differentiable one_ne_zero (φ ζ)
    have hdφ : DifferentiableAt ℝ φ ζ := hφ_cd.differentiable one_ne_zero ζ
    have ⟨hdzφ, hdbarφ⟩ := hφ_wirt ζ
    rw [planarWirtingerDerivBar_comp hdf hdφ, planarWirtingerDeriv_comp hdf hdφ,
      hdzφ, hdbarφ, hbelt (φ ζ)]
    set s : ℂ := (((1 - Complex.normSq c)⁻¹ : ℝ) : ℂ)
    have hs_conj : conj s = s := Complex.conj_ofReal _
    have hneg_conj : conj (-(s * c)) = -(s * conj c) := by
      rw [map_neg, map_mul, hs_conj]
    rw [hs_conj, hneg_conj]
    simp only [μtilde]
    rw [div_mul_eq_mul_div, eq_div_iff (hden_ne ζ)]
    ring
  -- Show `μtilde` is `1/2`-Hölder on `ball 0 1` (since it is `C¹`).
  have hμt_hol : ∃ C : ℝ≥0, HolderOnWith C (1 / 2 : ℝ≥0) μtilde (ball 0 1) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hμt_cd.continuous_fderiv one_ne_zero).continuousOn
    have hMnn : 0 ≤ max M 0 := le_max_right _ _
    set Lc : ℝ≥0 := ⟨max M 0, hMnn⟩
    have hlip : LipschitzOnWith Lc μtilde (ball 0 1) :=
      (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun x _ ↦ hμt_cd.differentiable one_ne_zero x)
        (fun x hx ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (hM x (ball_subset_closedBall hx)).trans (le_max_left M 0))
    refine ⟨2 * Lc, fun x hx y hy ↦ ?_⟩
    rw [edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdist_le : dist x y ≤ 2 := by
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ ≤ 1 + 1 := by
          rw [dist_comm 0 y]
          exact add_le_add (mem_ball.1 hx).le (mem_ball.1 hy).le
        _ = 2 := by norm_num
    have h1 := hlip.dist_le_mul x hx y hy
    have hsqrt : dist x y ≤ 2 * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      have hd_nn : 0 ≤ dist x y := dist_nonneg
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = (1 : ℝ) / 2 := by norm_num
      rw [hhalf, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt (dist x y) ≤ 2 := by
        calc Real.sqrt (dist x y) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq zero_le_two
      have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (dist x y))
      rwa [Real.mul_self_sqrt hd_nn] at this
    calc dist (μtilde x) (μtilde y) ≤ (Lc : ℝ) * dist x y := h1
      _ ≤ (Lc : ℝ) * (2 * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt Lc.coe_nonneg
      _ = ((2 * Lc : ℝ≥0) : ℝ) * dist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by push_cast; ring
  obtain ⟨Cμ, hCμ⟩ := hμt_hol
  -- Apply `exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv` + `exists_pos_cutoff_rescale`.
  have hα0 : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨δ, hδ_pos, _, hsolve⟩ :=
    TauCeti.exists_conjWirtingerDeriv_eq_mul_wirtingerDeriv hα0 hα1 (0 : ℂ) 1
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ_supp : tsupport (χ : ℂ → ℝ) ⊆ closedBall (0 : ℂ) 1 := by
    rw [χ.tsupport_eq]
  obtain ⟨ε, hε_pos, ν, hν_mem, hν_eq, hν_lt⟩ :=
    TauCeti.exists_pos_cutoff_rescale_mem_supportedHolderSubmodule hα0 hα1.le one_pos hCμ
      hμt_zero χ.contDiff χ.hasCompactSupport hχ_supp hδ_pos
  obtain ⟨hsrc, _, _, hψ_cd, _, hψ_belt, _, _, hψ_inv⟩ := hsolve ν hν_mem hν_lt
  set ψ : ℂ → ℂ := fun w ↦ w + (Real.pi : ℂ)⁻¹ • ∫ z, (w - z)⁻¹ • hsrc z
  obtain ⟨Lψ, hLψ⟩ := hψ_inv 0 (mem_closedBall_self zero_le_one)
  -- Rescale `ψ₁(ζ) = ψ(ε⁻¹ • ζ)` so it solves `∂̄ ψ₁ = μtilde ∂ ψ₁` on `ball 0 (ε / 2)`.
  let ψ₁ : ℂ → ℂ := fun ζ ↦ ψ (ε⁻¹ • ζ)
  have hψ₁_cd_ball : ContDiffOn ℝ 1 ψ₁ (ball 0 (2 * ε)) := by
    have hscale : ContDiffOn ℝ 1 (fun ζ : ℂ ↦ ε⁻¹ • ζ) (ball 0 (2 * ε)) :=
      ((contDiff_const (c := ε⁻¹)).smul contDiff_id).contDiffOn
    refine hψ_cd.comp hscale fun ζ hζ ↦ ?_
    rw [mem_ball, dist_zero_right] at hζ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε_pos)]
    have : ε⁻¹ * ‖ζ‖ < ε⁻¹ * (2 * ε) := mul_lt_mul_of_pos_left hζ (inv_pos.2 hε_pos)
    have h2 : ε⁻¹ * (2 * ε) = 2 := by field_simp [hε_pos.ne']
    linarith
  have hψ₁_cd0 : ContDiffAt ℝ 1 ψ₁ 0 :=
    hψ₁_cd_ball.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  let Sinv : ℂ ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.ofContinuousLinearMap
      ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      ((ε : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      (by simp [smul_smul, mul_inv_cancel₀ hε_pos.ne'])
      (by simp [smul_smul, inv_mul_cancel₀ hε_pos.ne'])).trans Lψ
  have hψ₁_fd0 : HasFDerivAt ψ₁ (Sinv : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt (fun ζ : ℂ ↦ ε⁻¹ • ζ)
        ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_smul ε⁻¹
    have h2 : HasFDerivAt ψ (Lψ : ℂ →L[ℝ] ℂ) (ε⁻¹ • (0 : ℂ)) := by
      simpa using hLψ.hasFDerivAt
    have hS_eq : Lψ.toContinuousLinearMap.comp ((ε⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) =
        Sinv.toContinuousLinearMap := by
      ext v; rfl
    exact hS_eq ▸ h2.comp 0 h1
  have hψ₁_belt : ∀ ζ ∈ ball (0 : ℂ) (ε / 2),
      planarWirtingerDerivBar ψ₁ ζ = μtilde ζ * planarWirtingerDeriv ψ₁ ζ := by
    intro ζ hζ
    have hζ_mem : ε⁻¹ • ζ ∈ ball (0 : ℂ) (1 + 1) := by
      rw [mem_ball, dist_zero_right] at hζ ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hε_pos)]
      have : ε⁻¹ * ‖ζ‖ < ε⁻¹ * (ε / 2) := mul_lt_mul_of_pos_left hζ (inv_pos.2 hε_pos)
      have h2 : ε⁻¹ * (ε / 2) = 1 / 2 := by field_simp [hε_pos.ne']
      linarith
    have hζ_cb : ε⁻¹ • ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
      rw [mem_ball, dist_zero_right] at hζ
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hε_pos)]
      have : ε⁻¹ * ‖ζ‖ < ε⁻¹ * (ε / 2) := mul_lt_mul_of_pos_left hζ (inv_pos.2 hε_pos)
      have h2 : ε⁻¹ * (ε / 2) = 1 / 2 := by field_simp [hε_pos.ne']
      linarith
    have hν_val : ν (ε⁻¹ • ζ) = μtilde ζ := by
      rw [hν_eq (ε⁻¹ • ζ), χ.one_of_mem_closedBall hζ_cb, one_smul,
        smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]
    have hdψ : DifferentiableAt ℝ ψ (ε⁻¹ • ζ) :=
      (hψ_cd.contDiffAt (isOpen_ball.mem_nhds hζ_mem)).differentiableAt one_ne_zero
    have hdsc : DifferentiableAt ℝ (fun z : ℂ ↦ ε⁻¹ • z) ζ :=
      (differentiable_id.const_smul ε⁻¹) ζ
    have hsc_c : HasDerivAt (fun z : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) * z) ((ε⁻¹ : ℝ) : ℂ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul ((ε⁻¹ : ℝ) : ℂ)
    have hsc_eq : (fun z : ℂ ↦ ε⁻¹ • z) = fun z : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) * z :=
      funext fun z ↦ Complex.real_smul
    have hdz_sc : planarWirtingerDeriv (fun z : ℂ ↦ ε⁻¹ • z) ζ = ((ε⁻¹ : ℝ) : ℂ) := by
      rw [hsc_eq]; exact planarWirtingerDeriv_of_hasDerivAt hsc_c
    have hdbar_sc : planarWirtingerDerivBar (fun z : ℂ ↦ ε⁻¹ • z) ζ = 0 := by
      rw [hsc_eq]; exact planarWirtingerDerivBar_of_hasDerivAt hsc_c
    change planarWirtingerDerivBar (ψ ∘ fun z : ℂ ↦ ε⁻¹ • z) ζ =
      μtilde ζ * planarWirtingerDeriv (ψ ∘ fun z : ℂ ↦ ε⁻¹ • z) ζ
    rw [planarWirtingerDerivBar_comp hdψ hdsc, planarWirtingerDeriv_comp hdψ hdsc,
      hdz_sc, hdbar_sc, map_zero, Complex.conj_ofReal, mul_zero, zero_add, mul_zero, add_zero]
    have hb := hψ_belt (ε⁻¹ • ζ) hζ_mem
    rw [← planarWirtingerDerivBar_apply, ← planarWirtingerDeriv_apply, hν_val] at hb
    rw [hb]; ring
  -- Local inverse `e₁` of `ψ₁` at `0`, restricted to an open ball `W` around `ψ₁ 0`.
  let e₁ : OpenPartialHomeomorph ℂ ℂ := hψ₁_cd0.toOpenPartialHomeomorph ψ₁ hψ₁_fd0 one_ne_zero
  have he₁_coe : (e₁ : ℂ → ℂ) = ψ₁ := hψ₁_cd0.toOpenPartialHomeomorph_coe hψ₁_fd0 one_ne_zero
  have h0_src : (0 : ℂ) ∈ e₁.source :=
    hψ₁_cd0.mem_toOpenPartialHomeomorph_source hψ₁_fd0 one_ne_zero
  have hw0_tgt : ψ₁ 0 ∈ e₁.target :=
    hψ₁_cd0.image_mem_toOpenPartialHomeomorph_target hψ₁_fd0 one_ne_zero
  have hinv_cd : ContDiffAt ℝ 1 e₁.symm (ψ₁ 0) :=
    hψ₁_cd0.to_localInverse hψ₁_fd0 one_ne_zero
  have hinv_ev : ∀ᶠ w in 𝓝 (ψ₁ 0),
      w ∈ e₁.target ∧ ContDiffAt ℝ 1 e₁.symm w ∧ e₁.symm w ∈ ball (0 : ℂ) (ε / 2) := by
    have h1 : ∀ᶠ w in 𝓝 (ψ₁ 0), w ∈ e₁.target := e₁.open_target.mem_nhds hw0_tgt
    have h2 : ∀ᶠ w in 𝓝 (ψ₁ 0), ContDiffAt ℝ 1 e₁.symm w := hinv_cd.eventually (by simp)
    have h3 : ∀ᶠ w in 𝓝 (ψ₁ 0), e₁.symm w ∈ ball (0 : ℂ) (ε / 2) := by
      have hc := e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hw0_tgt)
      have hval : e₁.symm (ψ₁ 0) = 0 := by
        rw [← he₁_coe]; exact e₁.left_inv h0_src
      exact hc.preimage_mem_nhds
        (by rw [hval]; exact isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    exact h1.and (h2.and h3)
  obtain ⟨rW, hrW_pos, hrW⟩ := Metric.eventually_nhds_iff.1 hinv_ev
  set W : Set ℂ := ball (ψ₁ 0) rW
  have hW_sub : W ⊆ e₁.target := fun w hw ↦ (hrW hw).1
  have hW_cd : ∀ w ∈ W, ContDiffAt ℝ 1 e₁.symm w := fun w hw ↦ (hrW hw).2.1
  have hW_ball : ∀ w ∈ W, e₁.symm w ∈ ball (0 : ℂ) (ε / 2) := fun w hw ↦ (hrW hw).2.2
  -- Define `F := ftilde ∘ e₁.symm`; verify `F` is holomorphic on `W` and `0 < J_{ψ₁}`.
  let F : ℂ → ℂ := ftilde ∘ e₁.symm
  have hψ₁_dz_ne_and_F : ∀ w ∈ W,
      DifferentiableAt ℂ F w ∧ planarWirtingerDeriv ψ₁ (e₁.symm w) ≠ 0 := by
    intro w hw
    set ζ := e₁.symm w
    have hζ_ball : ζ ∈ ball (0 : ℂ) (ε / 2) := hW_ball w hw
    have hζ_2ε : ζ ∈ ball (0 : ℂ) (2 * ε) :=
      ball_subset_ball (by linarith) hζ_ball
    have hd_symm : DifferentiableAt ℝ e₁.symm w := (hW_cd w hw).differentiableAt one_ne_zero
    have hd_ψ₁ : DifferentiableAt ℝ ψ₁ ζ :=
      (hψ₁_cd_ball.contDiffAt (isOpen_ball.mem_nhds hζ_2ε)).differentiableAt one_ne_zero
    have hcomp_id : (ψ₁ ∘ e₁.symm) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      change ψ₁ (e₁.symm y) = y
      rw [← he₁_coe]
      exact e₁.right_inv (hW_sub hy)
    have hdz1 : planarWirtingerDeriv (ψ₁ ∘ e₁.symm) w = 1 := by
      rw [hcomp_id.planarWirtingerDeriv]
      exact planarWirtingerDeriv_id w
    have hdbar0 : planarWirtingerDerivBar (ψ₁ ∘ e₁.symm) w = 0 := by
      rw [hcomp_id.planarWirtingerDerivBar]
      exact planarWirtingerDerivBar_id w
    rw [planarWirtingerDeriv_comp hd_ψ₁ hd_symm, hψ₁_belt ζ hζ_ball] at hdz1
    rw [planarWirtingerDerivBar_comp hd_ψ₁ hd_symm, hψ₁_belt ζ hζ_ball] at hdbar0
    have hdz_ne : planarWirtingerDeriv ψ₁ ζ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, mul_zero, zero_mul, add_zero] at hdz1
      exact zero_ne_one hdz1
    have hrel : planarWirtingerDerivBar e₁.symm w +
        μtilde ζ * conj (planarWirtingerDeriv e₁.symm w) = 0 := by
      have hfac : planarWirtingerDeriv ψ₁ ζ *
          (planarWirtingerDerivBar e₁.symm w +
            μtilde ζ * conj (planarWirtingerDeriv e₁.symm w)) = 0 := by
        linear_combination hdbar0
      exact (mul_eq_zero.1 hfac).resolve_left hdz_ne
    have hd_ft : DifferentiableAt ℝ ftilde ζ := hft_cd.differentiable one_ne_zero ζ
    have hF_bar : planarWirtingerDerivBar F w = 0 := by
      rw [planarWirtingerDerivBar_comp hd_ft hd_symm, hft_belt ζ]
      calc planarWirtingerDeriv ftilde ζ * planarWirtingerDerivBar e₁.symm w +
            μtilde ζ * planarWirtingerDeriv ftilde ζ * conj (planarWirtingerDeriv e₁.symm w)
          = planarWirtingerDeriv ftilde ζ *
              (planarWirtingerDerivBar e₁.symm w +
                μtilde ζ * conj (planarWirtingerDeriv e₁.symm w)) := by ring
        _ = 0 := by rw [hrel, mul_zero]
    exact ⟨(differentiableAt_iff_planarWirtingerDerivBar_eq_zero (hd_ft.comp w hd_symm)).2 hF_bar,
      hdz_ne⟩
  -- Build the composite `OpenPartialHomeomorph` `e : z ↦ ψ₁ (L (z - z₀))` with target `W`.
  let A : ℂ ≃ₜ ℂ := (Homeomorph.subRight z₀).trans L.toHomeomorph
  have hA_apply : ∀ z : ℂ, A z = L (z - z₀) := fun _ ↦ rfl
  have hA_symm : ∀ ζ : ℂ, A.symm ζ = φ ζ := fun ζ ↦ by
    simp [A, φ, add_comm]
  let e₁W : OpenPartialHomeomorph ℂ ℂ := e₁.restrOpen (e₁.source ∩ e₁ ⁻¹' W)
    (e₁.continuousOn.isOpen_inter_preimage e₁.open_source isOpen_ball)
  let e : OpenPartialHomeomorph ℂ ℂ := A.toOpenPartialHomeomorph.trans e₁W
  have he_src_iff : ∀ z : ℂ, z ∈ e.source ↔ A z ∈ e₁.source ∧ ψ₁ (A z) ∈ W := fun z ↦ by
    change z ∈ univ ∩ A ⁻¹' (e₁.source ∩ (e₁.source ∩ e₁ ⁻¹' W)) ↔ _
    rw [he₁_coe]
    simp only [mem_inter_iff, mem_univ, true_and, mem_preimage]
    tauto
  have he_tgt_eq : e.target = W := by
    ext w
    change w ∈ (e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ e₁ ⁻¹' W)) ∩ e₁W.symm ⁻¹' univ ↔ w ∈ W
    constructor
    · rintro ⟨⟨hw1, _, hwW⟩, _⟩
      change e₁ (e₁.symm w) ∈ W at hwW
      rwa [e₁.right_inv hw1] at hwW
    · intro hw
      refine ⟨⟨hW_sub hw, e₁.map_target (hW_sub hw), ?_⟩, mem_univ _⟩
      change e₁ (e₁.symm w) ∈ W
      rwa [e₁.right_inv (hW_sub hw)]
  have he_apply : ∀ z : ℂ, e z = ψ₁ (L (z - z₀)) := fun z ↦ by
    change e₁ (A z) = ψ₁ (L (z - z₀))
    rw [he₁_coe, hA_apply]
  refine ⟨e, F, ?_, ?_, ?_, ?_⟩
  · rw [he_src_iff]
    refine ⟨by simpa [hA_apply] using h0_src, ?_⟩
    simpa [hA_apply, W] using mem_ball_self (x := ψ₁ 0) hrW_pos
  · rw [he_tgt_eq]
    exact fun w hw ↦ (hψ₁_dz_ne_and_F w hw).1.differentiableWithinAt
  · intro z hz
    have ⟨hz1, _⟩ := (he_src_iff z).1 hz
    rw [he_apply z]
    change f z = f (φ (e₁.symm (ψ₁ (L (z - z₀)))))
    rw [← he₁_coe, ← hA_apply, e₁.left_inv hz1, ← hA_symm, A.symm_apply_apply]
  · intro z hz
    have ⟨hz1, hzW⟩ := (he_src_iff z).1 hz
    have hζ_eq : e₁.symm (e z) = A z := by
      rw [he_apply z, ← he₁_coe, ← hA_apply, e₁.left_inv hz1]
    have hζ_ball : A z ∈ ball (0 : ℂ) (ε / 2) := by
      rw [← hζ_eq]
      exact hW_ball (e z) (by rwa [he_apply])
    have hd_A : DifferentiableAt ℝ A z := by
      have heq : (A : ℂ → ℂ) = fun x ↦ L (x - z₀) := funext hA_apply
      rw [heq]
      exact L.differentiableAt.comp z ((differentiableAt_id).sub (differentiableAt_const z₀))
    have hd_ψ₁ : DifferentiableAt ℝ ψ₁ (A z) :=
      (hψ₁_cd_ball.contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hζ_ball))).differentiableAt
        one_ne_zero
    have he_eq : (e : ℂ → ℂ) = ψ₁ ∘ A := funext he_apply
    have hd_e : DifferentiableAt ℝ e z := by
      rw [he_eq]; exact hd_ψ₁.comp z hd_A
    have hdz_ne : planarWirtingerDeriv ψ₁ (A z) ≠ 0 := by
      rw [← hζ_eq]
      exact (hψ₁_dz_ne_and_F (e z) (by rwa [he_apply])).2
    have hJ_ψ₁ : 0 < complexJacobian ψ₁ (A z) := by
      rw [complexJacobian_apply, hψ₁_belt (A z) hζ_ball, norm_mul, mul_pow]
      have h1 : 0 < 1 - ‖μtilde (A z)‖ ^ 2 := by
        nlinarith [hμt_lt (A z), norm_nonneg (μtilde (A z))]
      have h2 : 0 < ‖planarWirtingerDeriv ψ₁ (A z)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hdz_ne)
      nlinarith
    have hJ_A : 0 < complexJacobian A z := by
      have hfd_A : HasFDerivAt A (L : ℂ →L[ℝ] ℂ) z := by
        have heq : (A : ℂ → ℂ) = (L : ℂ → ℂ) ∘ fun x : ℂ ↦ id x - z₀ := funext hA_apply
        rw [heq]
        have hcomp := (L.hasFDerivAt (x := z - z₀)).comp z ((hasFDerivAt_id z).sub_const z₀)
        rwa [ContinuousLinearMap.comp_id] at hcomp
      rw [← mr_det_fderiv_eq_cJac, hfd_A.fderiv,
        TauCeti.Beltrami.linearEquiv_toContinuousLinearMap,
        ContinuousLinearMap.det, TauCeti.Beltrami.det_linearMap]
      linarith
    have hJ_e : 0 < complexJacobian e z := by
      rw [he_eq, complexJacobian_comp hd_ψ₁ hd_A]
      exact mul_pos hJ_ψ₁ hJ_A
    have hF_diff : DifferentiableAt ℂ F (e z) :=
      (hψ₁_dz_ne_and_F (e z) (by rwa [he_apply])).1
    have hfe_ev : f =ᶠ[𝓝 z] F ∘ e := by
      filter_upwards [e.open_source.mem_nhds hz] with x hx
      have ⟨hx1, _⟩ := (he_src_iff x).1 hx
      change f x = f (φ (e₁.symm (e x)))
      rw [he_apply x, ← he₁_coe, ← hA_apply, e₁.left_inv hx1, ← hA_symm, A.symm_apply_apply]
    have hJ_f : complexJacobian f z = ‖deriv F (e z)‖ ^ 2 * complexJacobian e z := by
      rw [complexJacobian_apply, hfe_ev.planarWirtingerDeriv, hfe_ev.planarWirtingerDerivBar,
        ← complexJacobian_apply,
        complexJacobian_comp (hF_diff.restrictScalars ℝ) hd_e,
        complexJacobian_of_differentiableAt hF_diff]
    exact ⟨hd_e, hJ_e, hJ_f⟩

/-! ### Part 2: Global `C¹`-diffeomorphism from local Stoïlow factorization and asymptotic decay -/

/-- The complement of a finite set in `ℂ` is preconnected. -/
private theorem isPreconnected_compl_finite {B : Set ℂ} (hB : B.Finite) :
    IsPreconnected Bᶜ := by
  intro U V hU hV hsub ⟨x, hxB, hxU⟩ ⟨y, hyB, hyV⟩
  by_cases hxy : x = y
  · exact ⟨x, hxB, hxU, hxy ▸ hyV⟩
  -- For each `t : ℝ`, consider the broken segment `x → m t → y`.
  let m : ℝ → ℂ := fun t ↦ (2 : ℂ)⁻¹ * (x + y) + (t : ℂ) * Complex.I * (y - x)
  have hbad_fin : {t : ℝ | ∃ b ∈ B, b ∈ segment ℝ x (m t) ∨ b ∈ segment ℝ (m t) y}.Finite := by
    have hsub_u : {t : ℝ | ∃ b ∈ B, b ∈ segment ℝ x (m t) ∨ b ∈ segment ℝ (m t) y} ⊆
        ⋃ b ∈ B, ({t : ℝ | b ∈ segment ℝ x (m t)} ∪ {t : ℝ | b ∈ segment ℝ (m t) y}) := by
      intro t ⟨b, hb, hmem⟩
      exact mem_biUnion hb hmem
    refine Set.Finite.subset (hB.biUnion fun b hb ↦ ?_) hsub_u
    refine Set.Finite.union ?_ ?_
    · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rw [mem_ofPred_eq, segment_eq_image] at ht₁ ht₂
      rcases ht₁ with ⟨s₁, hs₁, h1⟩
      rcases ht₂ with ⟨s₂, hs₂, h2⟩
      have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁.1 (by
        rintro rfl; simp only [sub_zero, one_smul, zero_smul, add_zero] at h1
        exact hxB (h1 ▸ hb))
      have hdiff : (s₁ : ℂ) * ((2 : ℂ)⁻¹ + (t₁ : ℂ) * Complex.I) =
          (s₂ : ℂ) * ((2 : ℂ)⁻¹ + (t₂ : ℂ) * Complex.I) := by
        have heq : s₁ • (m t₁ - x) = s₂ • (m t₂ - x) := by
          have h1' : b - x = s₁ • (m t₁ - x) := by
            rw [← h1]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          have h2' : b - x = s₂ • (m t₂ - x) := by
            rw [← h2]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          exact h1'.symm.trans h2'
        have hm : ∀ t : ℝ, m t - x = ((2 : ℂ)⁻¹ + (t : ℂ) * Complex.I) * (y - x) := fun t ↦ by
          simp only [m]; ring
        rw [hm t₁, hm t₂, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← mul_assoc] at heq
        exact mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hxy)) heq
      have hre := congrArg Complex.re hdiff
      have him := congrArg Complex.im hdiff
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.inv_re,
        Complex.re_ofNat, Complex.normSq_ofNat, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.inv_im,
        Complex.im_ofNat, neg_zero, zero_div, Complex.mul_im, zero_mul, sub_zero,
        zero_add] at hre him
      have hs_eq : s₁ = s₂ := by linarith
      rw [hs_eq] at him
      have hs₂_ne : s₂ ≠ 0 := (hs_eq ▸ hs₁_pos).ne'
      exact mul_left_cancel₀ hs₂_ne him
    · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
      rw [mem_ofPred_eq, segment_eq_image] at ht₁ ht₂
      rcases ht₁ with ⟨s₁, hs₁, h1⟩
      rcases ht₂ with ⟨s₂, hs₂, h2⟩
      have hs₁_lt : s₁ < 1 := lt_of_le_of_ne hs₁.2 (by
        rintro rfl; simp only [sub_self, zero_smul, one_smul, zero_add] at h1
        exact hyB (h1 ▸ hb))
      have hdiff : ((1 - s₁ : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ + (t₁ : ℂ) * Complex.I) =
          ((1 - s₂ : ℝ) : ℂ) * (-(2 : ℂ)⁻¹ + (t₂ : ℂ) * Complex.I) := by
        have heq : (1 - s₁) • (m t₁ - y) = (1 - s₂) • (m t₂ - y) := by
          have h1' : b - y = (1 - s₁) • (m t₁ - y) := by
            rw [← h1]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          have h2' : b - y = (1 - s₂) • (m t₂ - y) := by
            rw [← h2]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
          exact h1'.symm.trans h2'
        have hm : ∀ t : ℝ, m t - y = (-(2 : ℂ)⁻¹ + (t : ℂ) * Complex.I) * (y - x) := fun t ↦ by
          simp only [m]; ring
        rw [hm t₁, hm t₂, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← mul_assoc] at heq
        exact mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm hxy)) heq
      have hre := congrArg Complex.re hdiff
      have him := congrArg Complex.im hdiff
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.add_re, Complex.neg_re, Complex.inv_re,
        Complex.re_ofNat, Complex.normSq_ofNat, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.neg_im, Complex.inv_im,
        Complex.im_ofNat, neg_zero, zero_div, Complex.mul_im, zero_mul, sub_zero,
        zero_add] at hre him
      have hs_eq : 1 - s₁ = 1 - s₂ := by linarith
      rw [hs_eq] at him
      have hs₂_ne : 1 - s₂ ≠ 0 := by linarith
      exact mul_left_cancel₀ hs₂_ne him
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  have ht_sub : segment ℝ x (m t) ∪ segment ℝ (m t) y ⊆ Bᶜ := by
    intro z hz hzB
    exact ht.2 ⟨z, hzB, hz⟩
  have hP_conn : IsPreconnected (segment ℝ x (m t) ∪ segment ℝ (m t) y) :=
    (convex_segment x (m t)).isPreconnected.union (m t)
      (right_mem_segment ℝ x (m t)) (left_mem_segment ℝ (m t) y)
      (convex_segment (m t) y).isPreconnected
  obtain ⟨z, hzP, hzUV⟩ := hP_conn U V hU hV (ht_sub.trans hsub)
    ⟨x, Or.inl (left_mem_segment ℝ x (m t)), hxU⟩
    ⟨y, Or.inr (right_mem_segment ℝ (m t) y), hyV⟩
  exact ⟨z, ht_sub hzP, hzUV⟩

/-- A global `C¹` Beltrami solution with `C¹` coefficient `‖μ‖ ≤ k < 1`, holomorphic off a ball,
and satisfying `f z - z → 0` at infinity is a global `C¹`-diffeomorphism `ℂ ≃ₜ ℂ` with strictly
positive complex Jacobian everywhere. -/
private theorem homeomorph_and_jacobian_pos_of_smoothBeltrami {k R : ℝ} (hk1 : k < 1)
    {f μ : ℂ → ℂ} (hf_cd : ContDiff ℝ 1 f) (hμ_cd : ContDiff ℝ 1 μ)
    (hμ_b : ∀ z, ‖μ z‖ ≤ k)
    (hbelt : ∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z)
    (hf_hol : DifferentiableOn ℂ f (closedBall 0 R)ᶜ)
    (hf_asymp : Tendsto (fun z ↦ f z - z) (cobounded ℂ) (𝓝 0)) :
    ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = f z) ∧ ∀ z, 0 < complexJacobian f z := by
  -- Step 1: Properness and closed-map property of `f`.
  have hnorm_top : Tendsto (fun z : ℂ ↦ ‖f z‖) (cobounded ℂ) atTop := by
    have h1 : ∀ᶠ z in cobounded ℂ, ‖f z - z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hf_asymp.eventually (closedBall_mem_nhds (0 : ℂ) zero_lt_one)
    refine tendsto_atTop_mono' _ ?_
      ((tendsto_norm_cobounded_atTop (E := ℂ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [h1] with z hz
    have htri : ‖z‖ - ‖f z - z‖ ≤ ‖f z‖ := by
      have := norm_sub_norm_le z (z - f z)
      rw [sub_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  have hf_proper : IsProperMap f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hf_cd.continuous, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact hnorm_top
  have hf_closed : IsClosedMap f := hf_proper.isClosedMap
  -- Step 2: Large-radius positive Jacobian, injectivity, and a singleton-fiber reference point.
  have hg_hol : DifferentiableOn ℂ (fun z ↦ f z - z) (closedBall 0 R)ᶜ :=
    hf_hol.sub differentiableOn_id
  have hsmall : ∀ᶠ z in cobounded ℂ, ‖f z - z‖ < 1 / 4 := by
    simpa [Metric.mem_ball, dist_zero_right] using
      hf_asymp.eventually (ball_mem_nhds (0 : ℂ) (by norm_num))
  obtain ⟨M₁, -, hM₁⟩ :=
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hsmall
  set M₀ : ℝ := max (max R 0 + 2) (max M₁ 0 + 2)
  have hM₀_gtR : R + 2 ≤ M₀ := by
    have : R ≤ max R 0 := le_max_left _ _
    have : max R 0 + 2 ≤ M₀ := le_max_left _ _
    linarith
  have hM₀_gtM₁ : M₁ + 2 ≤ M₀ := by
    have : M₁ ≤ max M₁ 0 := le_max_left _ _
    have : max M₁ 0 + 2 ≤ M₀ := le_max_right _ _
    linarith
  have hM₀_ge2 : 2 ≤ M₀ := by
    have : 0 ≤ max R 0 := le_max_right _ _
    have : max R 0 + 2 ≤ M₀ := le_max_left _ _
    linarith
  have hg_lt : ∀ z : ℂ, M₀ - 1 ≤ ‖z‖ → ‖f z - z‖ < 1 / 4 := fun z hz ↦
    hM₁ (by rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith)
  have hg_deriv_le : ∀ z : ℂ, M₀ ≤ ‖z‖ → ‖deriv (fun w ↦ f w - w) z‖ ≤ 1 / 4 := by
    intro z hz
    have hsub : closedBall z 1 ⊆ (closedBall (0 : ℂ) R)ᶜ := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      have : ‖z‖ - ‖w - z‖ ≤ ‖w‖ := by
        have h := norm_sub_norm_le z (z - w)
        rw [sub_sub_cancel, norm_sub_rev z w] at h
        exact h
      linarith
    have hdiff : DiffContOnCl ℂ (fun w ↦ f w - w) (ball z 1) :=
      ⟨hg_hol.mono (ball_subset_closedBall.trans hsub),
        hg_hol.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩
    have hsph : ∀ w ∈ sphere z 1, ‖f w - w‖ ≤ 1 / 4 := fun w hw ↦ by
      rw [mem_sphere, dist_eq_norm] at hw
      have hwn : M₀ - 1 ≤ ‖w‖ := by
        have := norm_sub_norm_le z (z - w)
        rw [sub_sub_cancel, norm_sub_rev, hw] at this
        linarith
      exact (hg_lt w hwn).le
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff hsph
  have hJ_large : ∀ z : ℂ, M₀ ≤ ‖z‖ → 0 < complexJacobian f z := by
    intro z hz
    have hz_compl : z ∈ (closedBall (0 : ℂ) R)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith
    have hdf : DifferentiableAt ℂ f z :=
      hf_hol.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hz_compl)
    have hdg : deriv (fun w ↦ f w - w) z = deriv f z - 1 :=
      (hdf.hasDerivAt.sub (hasDerivAt_id z)).deriv
    have hnorm_df : 3 / 4 ≤ ‖deriv f z‖ := by
      have h1 := hg_deriv_le z hz
      rw [hdg] at h1
      have h2 := norm_sub_norm_le (1 : ℂ) (deriv f z)
      rw [norm_one, norm_sub_rev] at h2
      linarith
    rw [complexJacobian_of_differentiableAt hdf]
    nlinarith
  have hinj_large : Set.InjOn f {z : ℂ | 2 * M₀ ≤ ‖z‖} := by
    intro z₁ hz₁ z₂ hz₂ hfeq
    change 2 * M₀ ≤ ‖z₁‖ at hz₁
    change 2 * M₀ ≤ ‖z₂‖ at hz₂
    have hclose : ‖z₁ - z₂‖ < 1 / 2 := by
      have h1 : ‖f z₁ - z₁‖ < 1 / 4 := hg_lt z₁ (by linarith)
      have h2 : ‖f z₂ - z₂‖ < 1 / 4 := hg_lt z₂ (by linarith)
      have heq : z₁ - z₂ = (f z₂ - z₂) - (f z₁ - z₁) := by rw [hfeq]; ring
      rw [heq]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    have hlip : LipschitzOnWith (1 / 4 : ℝ≥0) (fun w ↦ f w - w) (ball z₁ 1) := by
      refine (convex_ball z₁ 1).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun w hw ↦ (hg_hol.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (by
          rw [mem_ball, dist_eq_norm] at hw
          rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
          have := norm_sub_norm_le z₁ (z₁ - w)
          rw [sub_sub_cancel, norm_sub_rev] at this
          linarith))).restrictScalars ℝ)
        fun w hw ↦ ?_
      rw [mem_ball, dist_eq_norm] at hw
      have hwn : M₀ ≤ ‖w‖ := by
        have := norm_sub_norm_le z₁ (z₁ - w)
        rw [sub_sub_cancel, norm_sub_rev] at this
        linarith
      have hdw : DifferentiableAt ℂ (fun x ↦ f x - x) w :=
        hg_hol.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (by
          rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]; linarith))
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have hfnorm : ‖fderiv ℝ (fun x ↦ f x - x) w‖ = ‖deriv (fun x ↦ f x - x) w‖ := by
        have happ : ∀ v : ℂ, fderiv ℝ (fun x ↦ f x - x) w v = v * deriv (fun x ↦ f x - x) w := by
          intro v
          rw [(hdw.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
          simp
        refine le_antisymm
          (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
            rw [happ, norm_mul, mul_comm]) ?_
        have h1 := (fderiv ℝ (fun x ↦ f x - x) w).le_opNorm (1 : ℂ)
        simpa [happ] using h1
      rw [hfnorm]
      simpa using hg_deriv_le w hwn
    have hz₂_ball : z₂ ∈ ball z₁ 1 := by
      rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith
    have hmvt := hlip.dist_le_mul z₁ (mem_ball_self one_pos) z₂ hz₂_ball
    have hdiff : dist (f z₁ - z₁) (f z₂ - z₂) = ‖z₁ - z₂‖ := by
      rw [hfeq, dist_eq_norm]
      have : f z₂ - z₁ - (f z₂ - z₂) = -(z₁ - z₂) := by ring
      rw [this, norm_neg]
    rw [hdiff, dist_eq_norm] at hmvt
    have hnorm0 : ‖z₁ - z₂‖ = 0 := by
      have : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
      rw [this] at hmvt
      linarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) (2 * M₀)).exists_bound_of_continuousOn
    hf_cd.continuous.continuousOn
  set Rref : ℝ := max (2 * M₀) (max B₀ 0) + 2
  set zRef : ℂ := (Rref : ℂ)
  set yRef : ℂ := f zRef
  have hzRef_norm : ‖zRef‖ = Rref := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      have : 0 ≤ max B₀ 0 := le_max_right _ _
      have : max B₀ 0 ≤ max (2 * M₀) (max B₀ 0) := le_max_right _ _
      linarith)]
  have hfib_ref : f ⁻¹' {yRef} = {zRef} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hfz
      have hz_large : 2 * M₀ ≤ ‖z‖ := by
        by_contra hlt
        push Not at hlt
        have hleB : ‖f z‖ ≤ B₀ := hB₀ z (by rw [mem_closedBall, dist_zero_right]; exact hlt.le)
        have href_big : B₀ + 1 < ‖yRef‖ := by
          have hlt4 := hg_lt zRef (by
            rw [hzRef_norm]
            have : 2 * M₀ ≤ max (2 * M₀) (max B₀ 0) := le_max_left _ _
            linarith)
          have htri := norm_sub_norm_le zRef (zRef - f zRef)
          rw [sub_sub_cancel, norm_sub_rev, hzRef_norm] at htri
          have : B₀ ≤ max B₀ 0 := le_max_left _ _
          have : max B₀ 0 ≤ max (2 * M₀) (max B₀ 0) := le_max_right _ _
          linarith
        rw [hfz] at hleB
        linarith
      exact hinj_large hz_large (by
        change 2 * M₀ ≤ ‖zRef‖
        rw [hzRef_norm]
        have : 2 * M₀ ≤ max (2 * M₀) (max B₀ 0) := le_max_left _ _
        linarith) hfz
    · rintro rfl; rfl
  -- Step 3: The locally constant locus `S` is clopen and misses `zRef`, so `S = ∅`.
  let S : Set ℂ := {z : ℂ | ∀ᶠ x in 𝓝 z, f x = f z}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := _root_.mem_nhds_iff.1 hz
    refine Filter.mem_of_superset (hU_open.mem_nhds hzU) fun x hx ↦ ?_
    filter_upwards [hU_open.mem_nhds hx] with y hy
    rw [hU_sub hy, hU_sub hx]
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z₀ hz₀
    obtain ⟨e, F, hz₀e, hF_diff, hfF, _⟩ :=
      exists_local_stoilow_factorization hk1 hf_cd hμ_cd hμ_b hbelt z₀
    have hw₀ : e z₀ ∈ e.target := e.map_source hz₀e
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 e.open_target (e z₀) hw₀
    have hU_open : IsOpen (e.source ∩ e ⁻¹' ball (e z₀) r) :=
      e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
    have hz₀U : z₀ ∈ e.source ∩ e ⁻¹' ball (e z₀) r := ⟨hz₀e, mem_ball_self hr_pos⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hz₀U) fun z₁ hz₁ hz₁S ↦ hz₀ ?_
    have hF_an : AnalyticOnNhd ℂ F (ball (e z₀) r) :=
      (hF_diff.mono hr_sub).analyticOnNhd isOpen_ball
    have hF_ev : F =ᶠ[𝓝 (e z₁)] fun _ ↦ f z₁ := by
      have hc := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hz₁.1))
      have hsrc_nhds : ∀ᶠ w in 𝓝 (e z₁), e.symm w ∈ e.source :=
        hc.preimage_mem_nhds (by
          rw [e.left_inv hz₁.1]; exact e.open_source.mem_nhds hz₁.1)
      have hconst_nhds : ∀ᶠ w in 𝓝 (e z₁), f (e.symm w) = f z₁ :=
        hc.tendsto.eventually (by rw [e.left_inv hz₁.1]; exact hz₁S)
      filter_upwards [e.open_target.mem_nhds (e.map_source hz₁.1), hsrc_nhds, hconst_nhds]
        with w hw hws hwc
      have h1 := hfF (e.symm w) hws
      rw [e.right_inv hw] at h1
      exact h1.symm.trans hwc
    have hF_const : Set.EqOn F (fun _ ↦ f z₁) (ball (e z₀) r) :=
      hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (e z₀) r).isPreconnected hz₁.2 hF_ev
    filter_upwards [hU_open.mem_nhds hz₀U] with x hx
    rw [hfF x hx.1, hfF z₀ hz₀e, hF_const hx.2, hF_const (mem_ball_self hr_pos)]
  have hzRef_notS : zRef ∉ S := by
    intro hS
    have hfd0 : fderiv ℝ f zRef = 0 := by
      have hev : f =ᶠ[𝓝 zRef] fun _ ↦ f zRef := hS
      rw [hev.fderiv_eq, fderiv_const_apply]
    have hJ0 : complexJacobian f zRef = 0 := by
      rw [complexJacobian_apply, planarWirtingerDeriv_eq_fderiv,
        planarWirtingerDerivBar_eq_fderiv, hfd0]
      simp
    have hJpos : 0 < complexJacobian f zRef := hJ_large zRef (by
      rw [hzRef_norm]
      have : 2 * M₀ ≤ max (2 * M₀) (max B₀ 0) := le_max_left _ _
      linarith)
    linarith
  have hS_empty : S = ∅ := by
    rcases isClopen_iff.1 ⟨hS_closed, hS_open⟩ with h0 | huniv
    · exact h0
    · exfalso; exact hzRef_notS (by rw [huniv]; trivial)
  -- Step 4: Every fiber is finite, and `C = {z | J_f z = 0}` and `B = f '' C` are finite.
  have hJ_nonneg : ∀ z : ℂ, 0 ≤ complexJacobian f z := fun z ↦ by
    rw [complexJacobian_apply, hbelt z, norm_mul, mul_pow]
    have : ‖μ z‖ ^ 2 ≤ 1 := by
      have h1 := (hμ_b z).trans_lt hk1
      nlinarith [norm_nonneg (μ z)]
    nlinarith [sq_nonneg ‖planarWirtingerDeriv f z‖]
  have hlocal_iso : ∀ z₀ : ℂ,
      (∀ᶠ z in 𝓝[≠] z₀, f z ≠ f z₀) ∧ (∀ᶠ z in 𝓝[≠] z₀, complexJacobian f z ≠ 0) := by
    intro z₀
    obtain ⟨e, F, hz₀e, hF_diff, hfF, he_prop⟩ :=
      exists_local_stoilow_factorization hk1 hf_cd hμ_cd hμ_b hbelt z₀
    have hw₀ : e z₀ ∈ e.target := e.map_source hz₀e
    have hF_an : AnalyticAt ℂ F (e z₀) := hF_diff.analyticAt (e.open_target.mem_nhds hw₀)
    have hF_ne : ∀ᶠ w in 𝓝[≠] (e z₀), F w ≠ F (e z₀) := by
      rcases (hF_an.sub analyticAt_const).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso
        have hzS : z₀ ∈ S := by
          have hc := e.continuousOn.continuousAt (e.open_source.mem_nhds hz₀e)
          filter_upwards [e.open_source.mem_nhds hz₀e, hc.preimage_mem_nhds h0] with x hx hFx
          rw [hfF x hx, hfF z₀ hz₀e]
          exact sub_eq_zero.1 hFx
        rw [hS_empty] at hzS; exact hzS
      · exact hne.mono fun w hw ↦ sub_ne_zero.1 hw
    have hF_deriv_ne : ∀ᶠ w in 𝓝[≠] (e z₀), deriv F w ≠ 0 := by
      rcases hF_an.deriv.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso
        obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 (h0.and hF_an.eventually_analyticAt)
        have hball : ∀ᶠ w in 𝓝[≠] (e z₀), w ∈ ball (e z₀) r :=
          nhdsWithin_le_nhds (ball_mem_nhds (e z₀) hr_pos)
        obtain ⟨w, hw1, hw2⟩ := (hball.and hF_ne).exists
        exact hw2 (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (e z₀) r).isPreconnected
          (fun w hw ↦ (hr (mem_ball.1 hw)).2.differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hr (mem_ball.1 hw)).1) hw1 (mem_ball_self hr_pos))
      · exact hne
    have hmap_punct : Tendsto e (𝓝[≠] z₀) (𝓝[≠] (e z₀)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(e.continuousOn.continuousAt (e.open_source.mem_nhds hz₀e)).mono_left
          nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hz₀e), self_mem_nhdsWithin]
        with x hx hne heq
      exact hne (e.injOn hx hz₀e heq)
    constructor
    · filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hz₀e),
        hmap_punct.eventually hF_ne] with x hx hFx
      rwa [hfF x hx, hfF z₀ hz₀e]
    · filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hz₀e),
        hmap_punct.eventually hF_deriv_ne] with x hx hFd
      have ⟨_, hJe, hJf⟩ := he_prop x hx
      rw [hJf]
      exact (mul_pos (sq_pos_of_pos (norm_pos_iff.2 hFd)) hJe).ne'
  have hcomp_iso_fin : ∀ {s : Set ℂ}, IsCompact s →
      (∀ z ∈ s, ∀ᶠ x in 𝓝[≠] z, x ∉ s) → s.Finite := by
    intro s hs hiso
    have hex : ∀ z : s, ∃ U : Set ℂ, IsOpen U ∧ (z : ℂ) ∈ U ∧ ∀ x ∈ U, x ∈ s → x = z := by
      intro ⟨z, hz⟩
      obtain ⟨U, hU_sub, hU_open, hzU⟩ :=
        _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hiso z hz))
      exact ⟨U, hU_open, hzU, fun x hxU hxs ↦ by
        by_contra hne; exact hU_sub hxU hne hxs⟩
    choose U hU_open hzU hU_uniq using hex
    obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU_open fun z hz ↦
      mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    refine (t.image (fun z : s ↦ (z : ℂ))).finite_toSet.subset fun x hx ↦ ?_
    obtain ⟨z, hzt, hxU⟩ := mem_iUnion₂.1 (ht hx)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨z, hzt, (hU_uniq z x hxU hx).symm⟩)
  have hfib_fin : ∀ y : ℂ, (f ⁻¹' {y}).Finite := fun y ↦
    hcomp_iso_fin (hf_proper.isCompact_preimage isCompact_singleton) fun z hz ↦
      (hlocal_iso z).1.mono fun x hx hxy ↦ hx (hxy.trans hz.symm)
  let C : Set ℂ := {z : ℂ | complexJacobian f z = 0}
  have hC_sub : C ⊆ closedBall 0 M₀ := fun z hz ↦ by
    by_contra hnot
    rw [mem_closedBall, dist_zero_right, not_le] at hnot
    exact (hJ_large z hnot.le).ne' hz
  have hJ_cont : Continuous (complexJacobian f) := by
    have hfd_cont := hf_cd.continuous_fderiv one_ne_zero
    have hdz : Continuous (planarWirtingerDeriv f) := by
      have heq : planarWirtingerDeriv f = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) :=
        funext fun z ↦ planarWirtingerDeriv_eq_fderiv f z
      rw [heq]
      exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).sub
        (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
    have hdbar : Continuous (planarWirtingerDerivBar f) := by
      have heq : planarWirtingerDerivBar f = fun z ↦ (2 : ℂ)⁻¹ *
          (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) :=
        funext fun z ↦ planarWirtingerDerivBar_eq_fderiv f z
      rw [heq]
      exact continuous_const.mul ((hfd_cont.clm_apply continuous_const).add
        (continuous_const.mul (hfd_cont.clm_apply continuous_const)))
    exact (hdz.norm.pow 2).sub (hdbar.norm.pow 2)
  have hC_fin : C.Finite := by
    have hC_closed : IsClosed C := isClosed_eq hJ_cont continuous_const
    have hC_comp : IsCompact C :=
      (isCompact_closedBall (0 : ℂ) M₀).of_isClosed_subset hC_closed hC_sub
    exact hcomp_iso_fin hC_comp fun z _ ↦ (hlocal_iso z).2
  let B : Set ℂ := f '' C
  have hB_fin : B.Finite := hC_fin.image f
  have hyRef_notB : yRef ∉ B := by
    rintro ⟨z, hzC, hfz⟩
    have hz_eq : z = zRef := by
      have : z ∈ f ⁻¹' {yRef} := hfz
      rw [hfib_ref] at this
      exact this
    subst hz_eq
    have hJpos := hJ_large zRef (by
      rw [hzRef_norm]
      have : 2 * M₀ ≤ max (2 * M₀) (max B₀ 0) := le_max_left _ _
      linarith)
    exact hJpos.ne' hzC
  -- Step 5: At any regular point (`z ∉ C`), `f` is a local homeomorphism.
  have hlocal_homeo : ∀ z : ℂ, z ∉ C → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ Set.InjOn f U ∧
      ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := by
    intro z hzC
    have hdet_ne : (fderiv ℝ f z).toLinearMap.det ≠ 0 := by
      change (fderiv ℝ f z).det ≠ 0
      rw [mr_det_fderiv_eq_cJac]
      exact hzC
    have hbij : Function.Bijective (fderiv ℝ f z).toLinearMap :=
      (Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet_ne))
    let Lz : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    have hfdz : HasFDerivAt f (Lz : ℂ →L[ℝ] ℂ) z :=
      (hf_cd.differentiable one_ne_zero z).hasFDerivAt
    let ez : OpenPartialHomeomorph ℂ ℂ :=
      (hf_cd.contDiffAt).toOpenPartialHomeomorph f hfdz one_ne_zero
    have hez_coe : (ez : ℂ → ℂ) = f :=
      (hf_cd.contDiffAt).toOpenPartialHomeomorph_coe hfdz one_ne_zero
    refine ⟨ez.source, ez.open_source,
      (hf_cd.contDiffAt).mem_toOpenPartialHomeomorph_source hfdz one_ne_zero, ?_, ?_⟩
    · rw [← hez_coe]; exact ez.injOn
    · intro V hVU hVopen
      rw [← hez_coe]
      exact ez.isOpen_image_of_subset_source hVopen hVU
  -- Step 6: On `Bᶜ`, `y ↦ (f ⁻¹' {y}).ncard` is locally constant, hence constantly `1`.
  have hncard_loc : ∀ y₀ ∈ Bᶜ, ∃ V : Set ℂ, IsOpen V ∧ y₀ ∈ V ∧
      ∀ y ∈ V, (f ⁻¹' {y}).ncard = (f ⁻¹' {y₀}).ncard := by
    intro y₀ hy₀B
    set F₀ : Set ℂ := f ⁻¹' {y₀}
    have hF₀_fin : F₀.Finite := hfib_fin y₀
    have hreg : ∀ z ∈ F₀, z ∉ C := fun z hz hzC ↦ hy₀B ⟨z, hzC, hz⟩
    -- Choose pairwise disjoint open neighborhoods `U z` on which `f` is an open injection.
    have hex_U : ∀ z : ℂ, ∃ U : Set ℂ,
        z ∈ F₀ → (IsOpen U ∧ z ∈ U ∧ Set.InjOn f U ∧ IsOpen (f '' U) ∧
          ∀ z' ∈ F₀, z' ≠ z → z' ∉ U ∧ ∀ x ∈ U, dist x z < dist z z' / 2) := by
      intro z
      by_cases hz : z ∈ F₀
      · obtain ⟨U₀, hU₀_open, hzU₀, hU₀_inj, hU₀_im⟩ := hlocal_homeo z (hreg z hz)
        obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hU₀_open z hzU₀
        let D : Finset ℝ :=
          (hF₀_fin.toFinset.erase z).image (fun z' ↦ dist z z' / 2)
        set r : ℝ := if hD : D.Nonempty then min r₀ (D.min' hD) else r₀
        have hr_pos : 0 < r := by
          dsimp only [r]
          split_ifs with hD
          · refine lt_min hr₀_pos ?_
            obtain ⟨z', hz', hmin⟩ := Finset.mem_image.1 (Finset.min'_mem D hD)
            rw [← hmin]
            exact half_pos (dist_pos.2 (Finset.ne_of_mem_erase hz').symm)
          · exact hr₀_pos
        have hr_le : r ≤ r₀ := by
          dsimp only [r]
          split_ifs with hD
          · exact min_le_left _ _
          · exact le_rfl
        have hball_sub : ball z r ⊆ U₀ := (ball_subset_ball hr_le).trans hr₀_sub
        refine ⟨ball z r, fun _ ↦ ⟨isOpen_ball, mem_ball_self hr_pos,
          hU₀_inj.mono hball_sub, hU₀_im (ball z r) hball_sub isOpen_ball, fun z' hz' hne ↦ ?_⟩⟩
        have hmemD : dist z z' / 2 ∈ D :=
          Finset.mem_image.2 ⟨z', Finset.mem_erase.2 ⟨hne, hF₀_fin.mem_toFinset.2 hz'⟩, rfl⟩
        have hr_le_d : r ≤ dist z z' / 2 := by
          dsimp only [r]
          split_ifs with hD
          · exact (min_le_right _ _).trans (Finset.min'_le D _ hmemD)
          · exact absurd ⟨_, hmemD⟩ hD
        refine ⟨?_, fun x hx ↦ (mem_ball.1 hx).trans_le hr_le_d⟩
        rw [mem_ball, dist_comm, not_lt]
        have : 0 < dist z z' := dist_pos.2 hne.symm
        linarith
      · exact ⟨∅, fun h ↦ absurd h hz⟩
    choose U hU using hex_U
    have hdisj : ∀ z₁ ∈ F₀, ∀ z₂ ∈ F₀, z₁ ≠ z₂ → Disjoint (U z₁) (U z₂) := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 := ((hU z₁ hz₁).2.2.2.2 z₂ hz₂ hne.symm).2 x hx₁
      have h2 := ((hU z₂ hz₂).2.2.2.2 z₁ hz₁ hne).2 x hx₂
      have htri := dist_triangle z₁ x z₂
      rw [dist_comm z₁ x] at htri
      rw [dist_comm z₂ z₁] at h2
      linarith
    let K : Set ℂ := (⋃ z ∈ F₀, U z)ᶜ
    have hK_closed : IsClosed K :=
      (isOpen_biUnion fun z hz ↦ (hU z hz).1).isClosed_compl
    have hfK_closed : IsClosed (f '' K) := hf_closed K hK_closed
    let V : Set ℂ := (⋂ z ∈ F₀, f '' U z) ∩ (f '' K)ᶜ
    have hV_open : IsOpen V :=
      (hF₀_fin.isOpen_biInter fun z hz ↦ (hU z hz).2.2.2.1).inter hfK_closed.isOpen_compl
    have hy₀V : y₀ ∈ V := by
      refine ⟨mem_iInter₂.2 fun z hz ↦ ⟨z, (hU z hz).2.1, hz⟩, ?_⟩
      rintro ⟨x, hxK, hfx⟩
      exact hxK (mem_biUnion hfx (hU x hfx).2.1)
    refine ⟨V, hV_open, hy₀V, fun y hyV ↦ ?_⟩
    have hfin_y : (f ⁻¹' {y}).Finite := hfib_fin y
    -- Show `f ⁻¹' {y}` is in bijection with `F₀`.
    have hex_uniq : ∀ z ∈ F₀, ∃! x ∈ U z, f x = y := by
      intro z hz
      obtain ⟨x, hxU, hfx⟩ := mem_iInter₂.1 hyV.1 z hz
      exact ⟨x, ⟨hxU, hfx⟩, fun x' ⟨hx'U, hfx'⟩ ↦ (hU z hz).2.2.1 hx'U hxU (hfx'.trans hfx.symm)⟩
    have hmaps : ∀ x ∈ f ⁻¹' {y}, ∃ z ∈ F₀, x ∈ U z := by
      intro x hx
      have hx_notK : x ∉ K := fun hxK ↦ hyV.2 ⟨x, hxK, hx⟩
      rw [mem_compl_iff, not_not, mem_iUnion₂] at hx_notK
      obtain ⟨z, hz, hxU⟩ := hx_notK
      exact ⟨z, hz, hxU⟩
    choose g hg using fun z : F₀ ↦ (hex_uniq z.val z.property).exists
    have hg_bij : Function.Bijective (fun z : F₀ ↦ (⟨g z, (hg z).2⟩ : f ⁻¹' {y})) := by
      constructor
      · intro z₁ z₂ hgez
        have heq : g z₁ = g z₂ := congrArg Subtype.val hgez
        by_contra hne
        have hne' : z₁.val ≠ z₂.val := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.1 (hdisj z₁.val z₁.property z₂.val z₂.property hne') (hg z₁).1
            (heq ▸ (hg z₂).1)
      · rintro ⟨x, hx⟩
        obtain ⟨z, hzF₀, hxU⟩ := hmaps x hx
        refine ⟨⟨z, hzF₀⟩, Subtype.ext ?_⟩
        exact ((hex_uniq z hzF₀).unique (hg ⟨z, hzF₀⟩) ⟨hxU, hx⟩)
    have hcard : (f ⁻¹' {y}).encard = F₀.encard :=
      Set.encard_congr (Equiv.ofBijective _ hg_bij).symm
    rw [Set.ncard_def, Set.ncard_def, hcard]
  have hncard_one : ∀ y ∈ Bᶜ, (f ⁻¹' {y}).ncard = 1 := by
    let P : Set ℂ := {y ∈ Bᶜ | (f ⁻¹' {y}).ncard = 1}
    let Q : Set ℂ := {y ∈ Bᶜ | (f ⁻¹' {y}).ncard ≠ 1}
    have hP_open : IsOpen P := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hyB, hy1⟩
      obtain ⟨V, hV_open, hyV, hV_eq⟩ := hncard_loc y hyB
      refine Filter.mem_of_superset
        ((hV_open.inter hB_fin.isClosed.isOpen_compl).mem_nhds ⟨hyV, hyB⟩)
        fun w ⟨hwV, hwB⟩ ↦ ⟨hwB, (hV_eq w hwV).trans hy1⟩
    have hQ_open : IsOpen Q := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hyB, hyne⟩
      obtain ⟨V, hV_open, hyV, hV_eq⟩ := hncard_loc y hyB
      refine Filter.mem_of_superset
        ((hV_open.inter hB_fin.isClosed.isOpen_compl).mem_nhds ⟨hyV, hyB⟩)
        fun w ⟨hwV, hwB⟩ ↦ ⟨hwB, by rw [hV_eq w hwV]; exact hyne⟩
    have hconn := isPreconnected_compl_finite hB_fin
    have hsub : Bᶜ ⊆ P ∪ Q := fun y hy ↦ by
      by_cases h1 : (f ⁻¹' {y}).ncard = 1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, h1⟩
    have hdisj : Disjoint P Q := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
    intro y hy
    by_contra hne
    obtain ⟨w, _, hwP, hwQ⟩ := hconn P Q hP_open hQ_open hsub
      ⟨yRef, hyRef_notB, hyRef_notB, by rw [hfib_ref, Set.ncard_singleton]⟩
      ⟨y, hy, hy, hne⟩
    exact Set.disjoint_left.1 hdisj hwP hwQ
  -- Step 7: Rule out critical points using `TauCeti.not_injOn_of_deriv_eq_zero`.
  have hC_empty : C = ∅ := by
    by_contra hne
    obtain ⟨z₀, hz₀C⟩ := Set.ne_empty_iff_nonempty.1 hne
    obtain ⟨e, F, hz₀e, hF_diff, hfF, he_prop⟩ :=
      exists_local_stoilow_factorization hk1 hf_cd hμ_cd hμ_b hbelt z₀
    have ⟨_, hJe₀, hJf₀⟩ := he_prop z₀ hz₀e
    have hderiv0 : deriv F (e z₀) = 0 := by
      have h0 : ‖deriv F (e z₀)‖ ^ 2 * complexJacobian e z₀ = 0 := hJf₀.symm.trans hz₀C
      have hsq : ‖deriv F (e z₀)‖ ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_right hJe₀.ne'
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    have hpreB_fin : (f ⁻¹' B).Finite := by
      have : f ⁻¹' B = ⋃ y ∈ B, f ⁻¹' {y} := by
        ext x; simp
      rw [this]
      exact hB_fin.biUnion fun y _ ↦ hfib_fin y
    have hbad_fin : (e '' (e.source ∩ f ⁻¹' B) \ {e z₀}).Finite :=
      ((hpreB_fin.subset inter_subset_right).image e).subset sdiff_subset
    have hU_nhds : e.target \ (e '' (e.source ∩ f ⁻¹' B) \ {e z₀}) ∈ 𝓝 (e z₀) := by
      refine (e.open_target.sdiff hbad_fin.isClosed).mem_nhds ⟨e.map_source hz₀e, ?_⟩
      intro h; exact h.2 rfl
    have hF_an : AnalyticAt ℂ F (e z₀) :=
      hF_diff.analyticAt (e.open_target.mem_nhds (e.map_source hz₀e))
    have hnot_inj := TauCeti.not_injOn_of_deriv_eq_zero hF_an hderiv0 hU_nhds
    rw [Set.InjOn] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, ha, b, hb, hFab, hab⟩ := hnot_inj
    have ha_ne : a ≠ e z₀ := by
      rintro rfl
      have hb_ne : b ≠ e z₀ := hab.symm
      have hb_notB : F b ∉ B := by
        intro hFB
        have hzB : e.symm b ∈ e.source ∩ f ⁻¹' B := by
          refine ⟨e.map_target hb.1, ?_⟩
          have h1 := hfF (e.symm b) (e.map_target hb.1)
          rw [e.right_inv hb.1] at h1
          rw [mem_preimage, h1]
          exact hFB
        exact hb.2 ⟨⟨e.symm b, hzB, e.right_inv hb.1⟩, hb_ne⟩
      have hFz₀B : F (e z₀) ∈ B := by
        rw [← hfF z₀ hz₀e]
        exact ⟨z₀, hz₀C, rfl⟩
      rw [← hFab] at hb_notB
      exact hb_notB hFz₀B
    have ha_notB : F a ∉ B := by
      intro hFB
      have hzB : e.symm a ∈ e.source ∩ f ⁻¹' B := by
        refine ⟨e.map_target ha.1, ?_⟩
        have h1 := hfF (e.symm a) (e.map_target ha.1)
        rw [e.right_inv ha.1] at h1
        rw [mem_preimage, h1]
        exact hFB
      exact ha.2 ⟨⟨e.symm a, hzB, e.right_inv ha.1⟩, ha_ne⟩
    set z₁ := e.symm a
    set z₂ := e.symm b
    have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hab (by
      have := congrArg e h
      rwa [e.right_inv ha.1, e.right_inv hb.1] at this)
    have hfz₁ : f z₁ = F a := by
      have := hfF z₁ (e.map_target ha.1)
      rwa [e.right_inv ha.1] at this
    have hfz₂ : f z₂ = F a := by
      have := hfF z₂ (e.map_target hb.1)
      rw [e.right_inv hb.1] at this
      exact this.trans hFab.symm
    have htwo : 2 ≤ (f ⁻¹' {F a}).ncard := by
      have hsub : ({z₁, z₂} : Set ℂ) ⊆ f ⁻¹' {F a} := by
        rintro x (rfl | rfl)
        · exact hfz₁
        · exact hfz₂
      have hcard2 : ({z₁, z₂} : Set ℂ).ncard = 2 := Set.ncard_pair hz₁₂
      rw [← hcard2]
      exact Set.ncard_le_ncard hsub (hfib_fin (F a))
    have hone := hncard_one (F a) ha_notB
    omega
  -- Step 8: `B = ∅`, so `f` is a continuous closed bijection, hence a homeomorphism `ℂ ≃ₜ ℂ`.
  have hB_empty : B = ∅ := by simp [B, hC_empty]
  have hbij : Function.Bijective f := by
    have hcard1 : ∀ y : ℂ, (f ⁻¹' {y}).ncard = 1 := fun y ↦
      hncard_one y (by simp [hB_empty])
    constructor
    · intro z₁ z₂ hfeq
      have h1 := hcard1 (f z₁)
      have hsub : ({z₁, z₂} : Set ℂ) ⊆ f ⁻¹' {f z₁} := by
        rintro x (rfl | rfl)
        · rfl
        · exact hfeq.symm
      by_contra hne
      have htwo : 2 ≤ (f ⁻¹' {f z₁}).ncard := by
        rw [← Set.ncard_pair hne]
        exact Set.ncard_le_ncard hsub (hfib_fin (f z₁))
      omega
    · intro y
      have h1 := hcard1 y
      have hne : (f ⁻¹' {y}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      exact hne
  let eqv : ℂ ≃ ℂ := Equiv.ofBijective f hbij
  have hinv_cont : Continuous eqv.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : eqv.symm ⁻¹' s = f '' s := by
      ext y
      constructor
      · intro hy
        exact ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        change eqv.symm (eqv x) ∈ s
        rwa [eqv.symm_apply_apply]
    rw [hpre]
    exact hf_closed s hs
  refine ⟨⟨eqv, hf_cd.continuous, hinv_cont⟩, fun _ ↦ rfl, fun z ↦ ?_⟩
  have hne : complexJacobian f z ≠ 0 := fun h0 ↦ by
    have : z ∈ C := h0
    rw [hC_empty] at this
    exact this
  exact lt_of_le_of_ne (hJ_nonneg z) hne.symm

/-! ### Main Exported Theorem -/

/-- **Smooth compactly supported Beltrami homeomorphism theorem**: for `p > 2` with
`k * ‖B‖_{Lᵖ} < 1` and any `C¹` Beltrami coefficient `μ` supported in `closedBall 0 R` with
`‖μ z‖ ≤ k < 1`, there exist a continuous compactly supported source `h` (representing an `Lᵖ`
fixed point `hLp` of `h = μ (1 + B h)`) and a global `C¹`-diffeomorphism `f : ℂ ≃ₜ ℂ` with
`f z = z + T h z`, `∂_{\bar z} f = h = μ ∂_z f`, `0 < J_f z` everywhere, holomorphicity off
`closedBall 0 R`, and `f z - z → 0` at infinity. -/
theorem exists_smoothCompactBeltrami_homeomorph
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp2 : (2 : ℝ≥0) < p)
    {k R : ℝ} (hk : 0 ≤ k) (hk1 : k < 1) {μ : ℂ → ℂ} (hμ_cd : ContDiff ℝ 1 μ)
    (hμ_b : ∀ z, ‖μ z‖ ≤ k) (hμ_supp : Function.support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (hLp : Lp ℂ (p : ℝ≥0∞) (volume : Measure ℂ)) (h : ℂ → ℂ) (f : ℂ ≃ₜ ℂ),
      Continuous h ∧
      Function.support h ⊆ closedBall 0 R ∧
      (hLp : ℂ → ℂ) =ᵐ[volume] h ∧
      (hLp : ℂ → ℂ) =ᵐ[volume]
        (fun z ↦ μ z * (1 + TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
          (by exact_mod_cast (by norm_num : (1 : ℝ≥0) < 2).trans hp2) ENNReal.coe_ne_top hLp z)) ∧
      (∀ z, f z = z + TauCeti.cauchyTransform h z) ∧
      ContDiff ℝ 1 f ∧
      (∀ z, planarWirtingerDerivBar f z = h z) ∧
      (∀ z, planarWirtingerDerivBar f z = μ z * planarWirtingerDeriv f z) ∧
      (∀ z, 0 < complexJacobian f z) ∧
      DifferentiableOn ℂ f (closedBall 0 R)ᶜ ∧
      Tendsto (fun z ↦ f z - z) (cobounded ℂ) (𝓝 0) := by
  obtain ⟨hLp, h, hh_cont, hh_supp, hh_ae, hh_eq, hf_cd, hf_bar, hf_belt, hf_hol, hT_tend⟩ :=
    exists_smoothCompactBeltrami_contDiff hp2 hk hμ_cd hμ_b hμ_supp hcontr
  have hf_asymp : Tendsto (fun z ↦ (z + TauCeti.cauchyTransform h z) - z) (cobounded ℂ) (𝓝 0) := by
    simpa only [add_sub_cancel_left] using hT_tend
  obtain ⟨f, hf_eq, hf_J⟩ :=
    homeomorph_and_jacobian_pos_of_smoothBeltrami hk1 hf_cd hμ_cd hμ_b hf_belt hf_hol hf_asymp
  have hf_fun : (f : ℂ → ℂ) = fun z ↦ z + TauCeti.cauchyTransform h z := funext hf_eq
  refine ⟨hLp, h, f, hh_cont, hh_supp, hh_ae, hh_eq, hf_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hf_fun]
  · intro z; rw [hf_fun]; exact hf_bar z
  · intro z; rw [hf_fun]; exact hf_belt z
  · intro z; rw [hf_fun]; exact hf_J z
  · rwa [hf_fun]
  · simp_rw [hf_eq]; exact hf_asymp

end

end Complex
