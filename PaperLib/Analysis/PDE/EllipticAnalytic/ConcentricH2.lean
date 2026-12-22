/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Multivariate Cauchy–Taylor Criterion and Concentric-Ball $H^2$ Estimates

This module establishes the foundational analytic and elliptic $L^2$ estimates needed for the
Morrey–Nirenberg proof of interior real analyticity:

1. **Multivariate Cauchy–Taylor theorem and Cauchy derivative bounds**: uniform Gevrey-1 bounds
   `‖iteratedFDeriv ℝ k g x‖ ≤ M * A ^ k * k!` on a ball imply `AnalyticAt ℝ g x₀`, and conversely
   `AnalyticAt ℝ f x₀` yields local Cauchy bounds via `HasFPowerSeriesOnBall.changeOrigin`.
2. **Concentric-ball $L^2$ Hessian estimate for the Laplacian**: for compactly supported smooth
   functions, integrating by parts twice gives `∫ ∑_{i,j} (∂_i ∂_j w)² = ∫ (Δ w)²`; combining this
   with a Caccioppoli gradient estimate and quantitative radial cutoffs yields scale-invariant
   concentric-ball $H^2$ bounds.

## Main declarations

* `TauCeti.PDE.analyticAt_of_norm_iteratedFDeriv_le_factorial`: multivariate Cauchy–Taylor criterion
  from local Gevrey-1 bounds.
* `TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt`: local Cauchy bounds for
  real-analytic maps.
* `TauCeti.PDE.integral_sum_hessian_sq_eq_integral_laplacian_sq`: Calderón–Zygmund $L^2$ Hessian
  identity for compactly supported smooth functions.
* `TauCeti.PDE.exists_setIntegral_hessian_sq_le_laplacian`: scale-invariant concentric-ball $H^2$
  estimate for the Laplacian.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

namespace TauCeti.PDE

/-! ### Section 1: Multivariate Cauchy–Taylor Criterion and Cauchy Derivative Bounds -/

section CauchyTaylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Multivariate Cauchy–Taylor theorem.** If `g : E → F` is smooth on an open ball `ball x₀ r₀`
and its iterated Fréchet derivatives satisfy the Gevrey-1 bound
`‖iteratedFDeriv ℝ k g x‖ ≤ M * A ^ k * k!` uniformly on `ball x₀ r₀`, then `g` is real-analytic
at `x₀`. -/
theorem analyticAt_of_norm_iteratedFDeriv_le_factorial [CompleteSpace F] {g : E → F} {x₀ : E}
    {r₀ M A : ℝ} (hr₀ : 0 < r₀) (hM : 0 ≤ M) (hA : 0 < A) (hg : ContDiffOn ℝ ∞ g (ball x₀ r₀))
    (hbound : ∀ k : ℕ, ∀ x ∈ ball x₀ r₀,
      ‖iteratedFDeriv ℝ k g x‖ ≤ M * A ^ k * (k.factorial : ℝ)) :
    AnalyticAt ℝ g x₀ := by
  let p : FormalMultilinearSeries ℝ E F := fun k ↦ (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g x₀
  let R : ℝ := min r₀ (1 / (2 * A))
  have hR_pos : 0 < R := lt_min hr₀ (by positivity)
  have hAR_le : A * R ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le).trans_eq (by field_simp)
  have hp_norm : ∀ k : ℕ, ‖p k‖ ≤ M * A ^ k := fun k ↦ by
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    rw [show ‖p k‖ = (k.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k g x₀‖ by simp [p, norm_smul]]
    exact (mul_le_mul_of_nonneg_left (hbound k x₀ (mem_ball_self hr₀)) (by positivity)).trans_eq
      (by field_simp)
  refine ⟨p, ENNReal.ofReal R, ?_, ENNReal.ofReal_pos.mpr hR_pos, fun {y} hy ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound p M fun k ↦ ?_
    simp only [Real.coe_toNNReal R hR_pos.le]
    calc ‖p k‖ * R ^ k ≤ M * A ^ k * R ^ k := by gcongr; exact hp_norm k
      _ = M * (A * R) ^ k := by rw [mul_pow]; ring
      _ ≤ M * (1 / 2 : ℝ) ^ k := by gcongr
      _ ≤ M * 1 := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = M := mul_one M
  · have hy_norm : ‖y‖ < R := by
      rw [mem_eball_zero_iff, eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff hR_pos] at hy
      simpa using hy
    have hAy_lt : A * ‖y‖ < 1 / 2 := (mul_lt_mul_of_pos_left hy_norm hA).trans_le hAR_le
    have h_summable : Summable (fun k ↦ ‖p k (fun _ ↦ y)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M)
      calc ‖p k (fun _ ↦ y)‖ ≤ ‖p k‖ * ∏ _i : Fin k, ‖y‖ := (p k).le_opNorm _
        _ = ‖p k‖ * ‖y‖ ^ k := by simp
        _ ≤ M * (A * ‖y‖) ^ k := by
            rw [mul_pow, ← mul_assoc]; gcongr; exact hp_norm k
        _ ≤ M * (1 / 2 : ℝ) ^ k := by gcongr
    have h_rem : ∀ m : ℕ, ‖g (x₀ + y) - ∑ k ∈ Finset.range (m + 1), p k (fun _ ↦ y)‖ ≤
        M * (A * ‖y‖) ^ (m + 1) := fun m ↦ by
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • y ∈ ball x₀ r₀ := fun t ht ↦ by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)).trans_eq (one_mul _)).trans_lt
          (hy_norm.trans_le (min_le_left _ _))
      have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := m) fun t ht ↦
        (hg.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).of_le (by simp)
      have hsub : g (x₀ + y) - ∑ k ∈ Finset.range (m + 1), p k (fun _ ↦ y) =
          (m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (x₀ + t • y) (fun _ ↦ y) := by
        rw [htaylor]; simp only [p, smul_apply, add_sub_cancel_left]
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
      have hint_bound : ‖∫ t in (0 : ℝ)..1,
            (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (x₀ + t • y) (fun _ ↦ y)‖ ≤
          ∫ t in (0 : ℝ)..1, (1 - t) ^ m *
            (M * A ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖y‖ ^ (m + 1)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ fun t ht ↦ ?_)
          (((continuous_const.sub continuous_id).pow m |>.mul continuous_const).intervalIntegrable
            0 1)
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht01.2) m)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr ht01.2) m)
        calc ‖iteratedFDeriv ℝ (m + 1) g (x₀ + t • y) (fun _ ↦ y)‖
            ≤ ‖iteratedFDeriv ℝ (m + 1) g (x₀ + t • y)‖ * ‖y‖ ^ (m + 1) := by
              simpa using (iteratedFDeriv ℝ (m + 1) g (x₀ + t • y)).le_opNorm (fun _ ↦ y)
          _ ≤ M * A ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖y‖ ^ (m + 1) := by
              gcongr; exact hbound (m + 1) (x₀ + t • y) (hseg t ht01)
      have hint_val : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ m) 1]; simp [integral_pow]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)]
      calc (m.factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
              (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) g (x₀ + t • y) (fun _ ↦ y)‖
          ≤ (m.factorial : ℝ)⁻¹ * ((∫ t in (0 : ℝ)..1, (1 - t) ^ m) *
              (M * A ^ (m + 1) * ((m + 1).factorial : ℝ) * ‖y‖ ^ (m + 1))) := by
            rw [← intervalIntegral.integral_mul_const]; gcongr
        _ = M * (A * ‖y‖) ^ (m + 1) := by
            rw [hint_val, Nat.factorial_succ, Nat.cast_mul, mul_pow]
            have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
            field_simp [hfac.ne', hm1]
    have htend : Tendsto (fun m ↦ ∑ k ∈ Finset.range (m + 1), p k (fun _ ↦ y))
        atTop (𝓝 (g (x₀ + y))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun m ↦ M * (A * ‖y‖) ^ (m + 1)) (fun _ ↦ norm_nonneg _)
        (fun m ↦ by rw [norm_sub_rev]; exact h_rem m) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (hAy_lt.trans (by norm_num))).comp (tendsto_add_atTop_nat 1)).const_mul M
    exact (hasSum_iff_tendsto_nat_of_summable_norm h_summable).mpr
      ((tendsto_add_atTop_iff_nat 1).mp htend)

/-- **Local Cauchy derivative bounds for real-analytic maps.** If `f : E → F` is real-analytic at
`x₀`, then there exist `r₀ > 0`, `C ≥ 0`, and `B ≥ 1` such that
`‖iteratedFDeriv ℝ k f x‖ ≤ C * B ^ k * k!` for all `k : ℕ` and all `x ∈ ball x₀ r₀`. -/
theorem exists_norm_iteratedFDeriv_le_factorial_of_analyticAt [CompleteSpace F] {f : E → F}
    {x₀ : E} (hf : AnalyticAt ℝ f x₀) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∃ B ≥ 1, ∀ k : ℕ, ∀ x ∈ ball x₀ r₀,
      ‖iteratedFDeriv ℝ k f x‖ ≤ C * B ^ k * (k.factorial : ℝ) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hρ_pos' : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := p.norm_mul_pow_le_of_lt_radius (hρ_lt.trans_le hp.r_le)
  refine ⟨(ρ : ℝ) / 4, by positivity, 2 * C₀, by positivity, max 1 (2 / (ρ : ℝ)), le_max_left _ _,
    fun k x hx ↦ ?_⟩
  let y : E := x - x₀
  have hy_lt : ‖y‖ < (ρ : ℝ) / 4 := by simpa [y, mem_ball, dist_eq_norm] using hx
  have hy_lt_r : (‖y‖₊ : ℝ≥0∞) < r :=
    (show (‖y‖₊ : ℝ≥0∞) ≤ (ρ : ℝ≥0∞) by exact_mod_cast (show ‖y‖ ≤ (ρ : ℝ) by linarith)).trans_lt
      hρ_lt
  have hchg : HasFPowerSeriesOnBall f (p.changeOrigin y) x (r - ‖y‖₊) := by
    simpa [y, add_sub_cancel] using hp.changeOrigin hy_lt_r
  have h_it_le : ‖iteratedFDeriv ℝ k f x‖ ≤ (k.factorial : ℝ) * ‖p.changeOrigin y k‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [hchg.iteratedFDeriv_eq_sum_of_completeSpace]
    calc ‖∑ σ : Equiv.Perm (Fin k), p.changeOrigin y k (fun i ↦ v (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin k), ‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v (σ i)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ (p.changeOrigin y k).le_opNorm _)
      _ = (k.factorial : ℝ) * ‖p.changeOrigin y k‖ * ∏ i : Fin k, ‖v i‖ := by
          simp_rw [Equiv.prod_comp _ (fun i ↦ ‖v i‖)]
          simp [Fintype.card_perm, Fintype.card_fin, mul_assoc]
  have hsum_sig := p.changeOriginSeries_summable_aux₂ (hy_lt_r.trans_le hp.r_le) k
  have hnn' : ‖p.changeOrigin y k‖₊ ≤
      ∑' l : ℕ, ((k + l).choose l : ℝ≥0) * ‖p (k + l)‖₊ * ‖y‖₊ ^ l := by
    refine (p.nnNorm_changeOrigin_le k (hy_lt_r.trans_le hp.r_le)).trans_eq ?_
    rw [hsum_sig.tsum_sigma' (fun l ↦ (NNReal.summable_sigma.mp hsum_sig).1 l)]
    refine tsum_congr fun l ↦ ?_
    rw [tsum_fintype]
    change ∑ _b : { s : Finset (Fin (k + l)) // s.card = l }, ‖p (k + l)‖₊ * ‖y‖₊ ^ l = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    congr 2
    rw [Fintype.card_subtype, show Finset.univ.filter (fun s : Finset (Fin (k + l)) ↦ s.card = l)
        = Finset.powersetCard l (Finset.univ : Finset (Fin (k + l))) by
          ext s; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ l : ℕ,
      (((k + l).choose l : ℝ) * ‖p (k + l)‖ * ‖y‖ ^ l) ≤
        C₀ * (2 / (ρ : ℝ)) ^ k * (1 / 2 : ℝ) ^ l := fun l ↦ by
    have hchoose : ((k + l).choose l : ℝ) ≤ (2 : ℝ) ^ (k + l) := by
      exact_mod_cast Nat.choose_le_two_pow (k + l) l
    have hp_kl : ‖p (k + l)‖ ≤ C₀ / (ρ : ℝ) ^ (k + l) :=
      (le_div_iff₀ (pow_pos hρ_pos' (k + l))).mpr (hC₀ (k + l))
    calc ((k + l).choose l : ℝ) * ‖p (k + l)‖ * ‖y‖ ^ l
        ≤ (2 : ℝ) ^ (k + l) * (C₀ / (ρ : ℝ) ^ (k + l)) * ((ρ : ℝ) / 4) ^ l := by
          gcongr
      _ = C₀ * (2 / (ρ : ℝ)) ^ k * (1 / 2 : ℝ) ^ l := by
          rw [pow_add, pow_add, div_pow, div_pow, div_pow, one_pow,
            show (4 : ℝ) ^ l = (2 : ℝ) ^ l * (2 : ℝ) ^ l by rw [← mul_pow]; norm_num]
          field_simp [(pow_pos hρ_pos' k).ne', (pow_pos hρ_pos' l).ne']
  have hsum_rhs : Summable (fun l : ℕ ↦ C₀ * (2 / (ρ : ℝ)) ^ k * (1 / 2 : ℝ) ^ l) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have h_chg : ‖p.changeOrigin y k‖ ≤ 2 * C₀ * (2 / (ρ : ℝ)) ^ k := by
    have h_coe : ‖p.changeOrigin y k‖ ≤
        ∑' l : ℕ, ((k + l).choose l : ℝ) * ‖p (k + l)‖ * ‖y‖ ^ l := by
      have h1 : (‖p.changeOrigin y k‖₊ : ℝ) ≤
          ((∑' l : ℕ, ((k + l).choose l : ℝ≥0) * ‖p (k + l)‖₊ * ‖y‖₊ ^ l : ℝ≥0) : ℝ) := by
        exact_mod_cast hnn'
      simpa [NNReal.coe_tsum] using h1
    have hsum_lhs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum_rhs
    calc ‖p.changeOrigin y k‖
        ≤ ∑' l : ℕ, C₀ * (2 / (ρ : ℝ)) ^ k * (1 / 2 : ℝ) ^ l :=
          h_coe.trans (hsum_lhs.tsum_le_tsum hterm hsum_rhs)
      _ = 2 * C₀ * (2 / (ρ : ℝ)) ^ k := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  calc ‖iteratedFDeriv ℝ k f x‖ ≤ (k.factorial : ℝ) * (2 * C₀ * (2 / (ρ : ℝ)) ^ k) :=
        h_it_le.trans (by gcongr)
    _ ≤ 2 * C₀ * (max 1 (2 / (ρ : ℝ))) ^ k * (k.factorial : ℝ) := by
        rw [show (k.factorial : ℝ) * (2 * C₀ * (2 / (ρ : ℝ)) ^ k) =
          2 * C₀ * (2 / (ρ : ℝ)) ^ k * (k.factorial : ℝ) by ring]
        gcongr; exact le_max_right _ _

end CauchyTaylor

/-! ### Section 2: Concentric-Ball $L^2$ Hessian and Caccioppoli Estimates -/

section ConcentricH2

/-- Second directional derivatives of a `C²` function commute at every point. -/
private theorem fderiv_fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ w y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ w y u) x v := by
  have hw1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hw1 (differentiableAt_const v),
    fderiv_clm_apply hw1 (differentiableAt_const u)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hw.isSymmSndFDerivAt (by simp)).eq u v

/-- A continuous compactly supported real function has compactly supported square. -/
private lemma hasCompactSupport_sq {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ (f x) ^ 2) :=
  hf.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)

/-- **Calderón–Zygmund $L^2$ Hessian identity.** For every smooth compactly supported scalar
function `w` on `ℝⁿ`, the $L^2$ norm of its full Hessian equals the $L^2$ norm of its Laplacian:
`∫ ∑_{i,j} (∂_i ∂_j w)² = ∫ (Δ w)²`. -/
theorem integral_sum_hessian_sq_eq_integral_laplacian_sq {n : ℕ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    ∫ x, ∑ i : Fin n, ∑ j : Fin n,
      (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2 =
      ∫ x, (Δ w x) ^ 2 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i
  let d1 : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ fderiv ℝ w x (e j)
  let d2 : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦ fderiv ℝ (d1 j) x (e i)
  have hd1_cd : ∀ j, ContDiff ℝ ∞ (d1 j) := fun j ↦
    (hw.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd1_cs : ∀ j, HasCompactSupport (d1 j) := fun j ↦ hsupp.fderiv_apply (𝕜 := ℝ) (e j)
  have hd2_cd : ∀ i j, ContDiff ℝ ∞ (d2 i j) := fun i j ↦
    ((hd1_cd j).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd2_cs : ∀ i j, HasCompactSupport (d2 i j) := fun i j ↦
    (hd1_cs j).fderiv_apply (𝕜 := ℝ) (e i)
  have hpair : ∀ i j : Fin n, ∫ x, (d2 i j x) ^ 2 = ∫ x, d2 i i x * d2 j j x := fun i j ↦ by
    have hibp : ∀ (p q r : Fin n), ∫ x, d2 p q x * fderiv ℝ (d1 j) x (e r) =
        -∫ x, fderiv ℝ (d2 p q) x (e r) * d1 j x := fun p q r ↦
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        ((((hd2_cd p q).continuous_fderiv (by simp)).clm_apply continuous_const |>.mul
          (hd1_cd j).continuous).integrable_of_hasCompactSupport (hd1_cs j).mul_left)
        (((hd2_cd p q).continuous.mul (hd2_cd r j).continuous).integrable_of_hasCompactSupport
          (hd2_cs r j).mul_left)
        (((hd2_cd p q).continuous.mul (hd1_cd j).continuous).integrable_of_hasCompactSupport
          (hd1_cs j).mul_left)
        (fun x _ ↦ (hd2_cd p q).differentiable (by simp) x)
        (fun x _ ↦ (hd1_cd j).differentiable (by simp) x)
    have h_symm3 : ∀ x, fderiv ℝ (d2 i j) x (e i) = fderiv ℝ (d2 i i) x (e j) := fun x ↦ by
      rw [show d2 i j = d2 j i from
        funext fun y ↦ fderiv_fderiv_apply_comm (hw.of_le (by simp)).contDiffAt (e i) (e j)]
      exact fderiv_fderiv_apply_comm ((hd1_cd i).of_le (by simp)).contDiffAt (e i) (e j)
    calc ∫ x, (d2 i j x) ^ 2
        = ∫ x, d2 i j x * fderiv ℝ (d1 j) x (e i) := by simp only [sq, d2]
      _ = -∫ x, fderiv ℝ (d2 i j) x (e i) * d1 j x := hibp i j i
      _ = -∫ x, fderiv ℝ (d2 i i) x (e j) * d1 j x := by simp_rw [h_symm3]
      _ = ∫ x, d2 i i x * d2 j j x := (hibp i i j).symm
  have hint_sq : ∀ i j : Fin n, Integrable (fun x ↦ (d2 i j x) ^ 2) := fun i j ↦
    ((hd2_cd i j).continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hd2_cs i j))
  have hint_prod : ∀ i j : Fin n, Integrable (fun x ↦ d2 i i x * d2 j j x) := fun i j ↦
    ((hd2_cd i i).continuous.mul (hd2_cd j j).continuous).integrable_of_hasCompactSupport
      (hd2_cs j j).mul_left
  calc ∫ x, ∑ i : Fin n, ∑ j : Fin n, (d2 i j x) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ∫ x, (d2 i j x) ^ 2 := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_sq i j]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_sq i j
    _ = ∑ i : Fin n, ∑ j : Fin n, ∫ x, d2 i i x * d2 j j x :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpair i j
    _ = ∫ x, ∑ i : Fin n, ∑ j : Fin n, d2 i i x * d2 j j x := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_prod i j]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum _ fun j _ ↦ hint_prod i j).symm
    _ = ∫ x, (Δ w x) ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hΔ := laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
          ((hw.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
        dsimp only
        rw [hΔ, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-- Caccioppoli gradient estimate for a smooth function `v` and compactly supported cutoff `χ`. -/
private theorem integral_mul_norm_gradient_sq_le_caccioppoli {n : ℕ}
    {v χ : EuclideanSpace ℝ (Fin n) → ℝ} {ρ G : ℝ} (hρ : 0 < ρ)
    (hv : ContDiff ℝ ∞ v) (hχ : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_range : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχ_grad : ∀ x, ‖∇ χ x‖ ≤ G / ρ) :
    ∫ x, (χ x) ^ 2 * ‖∇ v x‖ ^ 2 ≤
      ρ ^ 2 * (∫ x, (χ x) ^ 2 * (Δ v x) ^ 2) +
        (1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 * ∫ x in tsupport χ, (v x) ^ 2 := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (χ x) ^ 2 * v x
  have hχ2_cs : HasCompactSupport (fun x ↦ (χ x) ^ 2) := hasCompactSupport_sq hχ_cs
  have hφ_cd : ContDiff ℝ 1 φ := ((hχ.pow 2).mul hv).of_le (by simp)
  have hφ_cs : HasCompactSupport φ := hχ2_cs.mul_right
  have hgreen : ∫ x, ⟪∇ v x, ∇ φ x⟫_ℝ = -∫ x, φ x * Δ v x :=
    integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ hv.contDiffAt.of_le (by simp)) hφ_cd hφ_cs
  have h_inner_eq : ∀ x, ⟪∇ v x, ∇ φ x⟫_ℝ =
      (χ x) ^ 2 * ‖∇ v x‖ ^ 2 + 2 * χ x * v x * ⟪∇ v x, ∇ χ x⟫_ℝ := fun x ↦ by
    have hd_χ := (hχ.differentiable (by simp) x).hasFDerivAt
    have hd_χ2 : HasFDerivAt (fun y ↦ (χ y) ^ 2) ((2 * χ x) • fderiv ℝ χ x) x := by
      convert hd_χ.mul hd_χ using 1
      · funext y; simp [sq]
      · rw [two_mul, add_smul]
    have hd_φ := hd_χ2.mul (hv.differentiable (by simp) x).hasFDerivAt
    have hgrad : ∇ φ x = (χ x) ^ 2 • ∇ v x + (2 * χ x * v x) • ∇ χ x := by
      have hfd : fderiv ℝ φ x =
          (χ x) ^ 2 • fderiv ℝ v x + v x • (2 * χ x) • fderiv ℝ χ x := hd_φ.fderiv
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ x) =
        (χ x) ^ 2 • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ v x) +
          (2 * χ x * v x) • (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ χ x)
      rw [hfd, map_add, map_smul, map_smul, map_smul, smul_smul]; congr 2; ring
    rw [hgrad, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hv_g := (hv.gradient_right (m := 0) (by simp)).continuous
  have hχ_g := (hχ.gradient_right (m := 0) (by simp)).continuous
  have hΔ_c := (hv.of_le (by simp)).continuous_laplacian
  have hI1 : Integrable (fun x ↦ (χ x) ^ 2 * ‖∇ v x‖ ^ 2) :=
    ((hχ.continuous.pow 2).mul (hv_g.norm.pow 2)).integrable_of_hasCompactSupport hχ2_cs.mul_right
  have hI2 : Integrable (fun x ↦ 2 * χ x * v x * ⟪∇ v x, ∇ χ x⟫_ℝ) :=
    (((continuous_const.mul hχ.continuous).mul hv.continuous).mul
      (hv_g.inner hχ_g)).integrable_of_hasCompactSupport (((hχ_cs.mul_left).mul_right).mul_right)
  have hI3 : Integrable (fun x ↦ φ x * Δ v x) :=
    (hφ_cd.continuous.mul hΔ_c).integrable_of_hasCompactSupport hφ_cs.mul_right
  have hI4 : Integrable (fun x ↦ (χ x) ^ 2 * (Δ v x) ^ 2) :=
    ((hχ.continuous.pow 2).mul (hΔ_c.pow 2)).integrable_of_hasCompactSupport hχ2_cs.mul_right
  have hI5 : Integrable (fun x ↦ (tsupport χ).indicator (fun y ↦ (v y) ^ 2) x) :=
    ((hv.continuous.pow 2).continuousOn.integrableOn_compact hχ_cs).integrable_indicator
      (isClosed_tsupport χ).measurableSet
  have h_young : ∀ x, (1 / 2 : ℝ) * ((χ x) ^ 2 * ‖∇ v x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (ρ ^ 2 * ((χ x) ^ 2 * (Δ v x) ^ 2)) +
      (1 / 2 : ℝ) * ((1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 *
        (tsupport χ).indicator (fun y ↦ (v y) ^ 2) x) +
      (⟪∇ v x, ∇ φ x⟫_ℝ + φ x * Δ v x) := fun x ↦ by
    rw [h_inner_eq x]
    by_cases hx : x ∈ tsupport χ
    · rw [indicator_of_mem hx]
      have hχ2 : (χ x) ^ 2 ≤ 1 := by nlinarith [(hχ_range x).1, (hχ_range x).2]
      have hcs : |⟪∇ v x, ∇ χ x⟫_ℝ| ≤ ‖∇ v x‖ * ‖∇ χ x‖ := abs_real_inner_le_norm _ _
      have h1 : -2 * χ x * v x * ⟪∇ v x, ∇ χ x⟫_ℝ ≤
          (1 / 2 : ℝ) * ((χ x) ^ 2 * ‖∇ v x‖ ^ 2) + 2 * (v x) ^ 2 * (G ^ 2 * ρ⁻¹ ^ 2) := by
        have hgsq : ‖∇ χ x‖ ^ 2 ≤ G ^ 2 * ρ⁻¹ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hχ_grad x) 2).trans_eq
            (by rw [div_eq_mul_inv, mul_pow])
        have hba : -(2 * χ x * v x * ⟪∇ v x, ∇ χ x⟫_ℝ) ≤
            2 * (|χ x| * ‖∇ v x‖) * (|v x| * ‖∇ χ x‖) :=
          (neg_le_abs _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
            calc 2 * |χ x| * |v x| * |⟪∇ v x, ∇ χ x⟫_ℝ|
                ≤ 2 * |χ x| * |v x| * (‖∇ v x‖ * ‖∇ χ x‖) := by gcongr
              _ = 2 * (|χ x| * ‖∇ v x‖) * (|v x| * ‖∇ χ x‖) := by ring)
        nlinarith [sq_nonneg ((|χ x| * ‖∇ v x‖) - 2 * (|v x| * ‖∇ χ x‖)),
          sq_abs (χ x), sq_abs (v x), sq_nonneg (v x)]
      have h2 : -(φ x * Δ v x) ≤
          (1 / 2 : ℝ) * (ρ ^ 2 * ((χ x) ^ 2 * (Δ v x) ^ 2)) +
            (1 / 2 : ℝ) * (ρ⁻¹ ^ 2 * (v x) ^ 2) := by
        have hφx : φ x * Δ v x = (ρ * (χ x * Δ v x)) * (ρ⁻¹ * (χ x * v x)) := by
          simp only [φ]
          calc (χ x) ^ 2 * v x * Δ v x = (ρ * ρ⁻¹) * ((χ x) ^ 2 * v x * Δ v x) := by
                rw [mul_inv_cancel₀ hρ.ne', one_mul]
            _ = (ρ * (χ x * Δ v x)) * (ρ⁻¹ * (χ x * v x)) := by ring
        have hle_v : ρ⁻¹ ^ 2 * ((χ x) ^ 2 * (v x) ^ 2) ≤ ρ⁻¹ ^ 2 * (v x) ^ 2 :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hχ2) (by positivity)
        nlinarith [sq_nonneg (ρ * (χ x * Δ v x) + ρ⁻¹ * (χ x * v x)), hφx, hle_v]
      linarith
    · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgradχ0 : ∇ χ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx <|
        ((tsupport_comp_subset (map_zero _) _).trans (tsupport_fderiv_subset ℝ)) h
      simp [φ, hχ0, hgradχ0, indicator_of_notMem hx]
  have hI_in : Integrable (fun x ↦ ⟪∇ v x, ∇ φ x⟫_ℝ) := by
    simp only [h_inner_eq]; exact hI1.add hI2
  have hI_t1 : Integrable (fun x ↦ (1 / 2 : ℝ) * (ρ ^ 2 * ((χ x) ^ 2 * (Δ v x) ^ 2))) :=
    (hI4.const_mul _).const_mul _
  have hI_t2 : Integrable (fun x ↦ (1 / 2 : ℝ) * ((1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 *
      (tsupport χ).indicator (fun y ↦ (v y) ^ 2) x)) := (hI5.const_mul _).const_mul _
  have hI_t12 : Integrable (fun x ↦
      (1 / 2 : ℝ) * (ρ ^ 2 * ((χ x) ^ 2 * (Δ v x) ^ 2)) +
      (1 / 2 : ℝ) * ((1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 *
        (tsupport χ).indicator (fun y ↦ (v y) ^ 2) x)) := hI_t1.add hI_t2
  have hI_t3 : Integrable (fun x ↦ ⟪∇ v x, ∇ φ x⟫_ℝ + φ x * Δ v x) := hI_in.add hI3
  have hI_123 : Integrable (fun x ↦
      ((1 / 2 : ℝ) * (ρ ^ 2 * ((χ x) ^ 2 * (Δ v x) ^ 2)) +
        (1 / 2 : ℝ) * ((1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 *
          (tsupport χ).indicator (fun y ↦ (v y) ^ 2) x)) +
      (⟪∇ v x, ∇ φ x⟫_ℝ + φ x * Δ v x)) := hI_t12.add hI_t3
  have hint := integral_mono (hI1.const_mul (1 / 2 : ℝ)) hI_123 h_young
  rw [integral_add hI_t12 hI_t3, integral_add hI_in hI3, hgreen, neg_add_cancel, add_zero,
    integral_add hI_t1 hI_t2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_indicator (isClosed_tsupport χ).measurableSet] at hint
  linarith

/-- Product-rule $L^2$ bound for `Δ (χ₂ * v)` in terms of `χ₂ Δ v`, `χ₁ ∇ v`, and `v` on
`tsupport χ₂`, assuming `χ₁ = 1` on `tsupport χ₂`. -/
private lemma integral_laplacian_mul_sq_le {n : ℕ} {v χ₁ χ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ρ G D2 : ℝ} (hρ : 0 < ρ)
    (hv : ContDiff ℝ ∞ v) (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ₂ : ContDiff ℝ ∞ χ₂) (hχ₂_cs : HasCompactSupport χ₂)
    (hχ₁_one : ∀ x ∈ tsupport χ₂, χ₁ x = 1)
    (hχ₂_grad : ∀ x, ‖∇ χ₂ x‖ ≤ G / ρ) (hχ₂_Δ : ∀ x, |Δ χ₂ x| ≤ D2 / ρ ^ 2) :
    ∫ x, (Δ (fun y ↦ χ₂ y * v y) x) ^ 2 ≤
      3 * (∫ x, (χ₂ x) ^ 2 * (Δ v x) ^ 2) +
      12 * (G ^ 2 * ρ⁻¹ ^ 2) * (∫ x, (χ₁ x) ^ 2 * ‖∇ v x‖ ^ 2) +
      3 * (D2 ^ 2 * ρ⁻¹ ^ 4) * ∫ x in tsupport χ₂, (v x) ^ 2 := by
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ₂ y * v y
  have hΔw_pt : ∀ x, (Δ w x) ^ 2 ≤
      3 * ((χ₂ x) ^ 2 * (Δ v x) ^ 2) +
      12 * (G ^ 2 * ρ⁻¹ ^ 2) * ((χ₁ x) ^ 2 * ‖∇ v x‖ ^ 2) +
      3 * (D2 ^ 2 * ρ⁻¹ ^ 4) * (tsupport χ₂).indicator (fun y ↦ (v y) ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ tsupport χ₂
    · rw [indicator_of_mem hx, hχ₁_one x hx, one_pow, one_mul]
      have hΔw_eq : Δ w x = χ₂ x * Δ v x + 2 * ⟪∇ χ₂ x, ∇ v x⟫_ℝ + Δ χ₂ x * v x := by
        linarith [((hχ₂.contDiffAt (x := x)).of_le (by simp)).laplacian_fun_mul
          ((hv.contDiffAt (x := x)).of_le (by simp))]
      have hcs : (⟪∇ χ₂ x, ∇ v x⟫_ℝ) ^ 2 ≤ (G ^ 2 * ρ⁻¹ ^ 2) * ‖∇ v x‖ ^ 2 := by
        have h1 : (⟪∇ χ₂ x, ∇ v x⟫_ℝ) ^ 2 ≤ ‖∇ χ₂ x‖ ^ 2 * ‖∇ v x‖ ^ 2 := by
          rw [← sq_abs, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        have h2 : ‖∇ χ₂ x‖ ^ 2 ≤ G ^ 2 * ρ⁻¹ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hχ₂_grad x) 2).trans_eq
            (by rw [div_eq_mul_inv, mul_pow])
        nlinarith [sq_nonneg ‖∇ v x‖]
      have hΔ2_sq : (Δ χ₂ x) ^ 2 ≤ D2 ^ 2 * ρ⁻¹ ^ 4 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hχ₂_Δ x) 2).trans_eq
          (by rw [div_eq_mul_inv, mul_pow, ← inv_pow]; ring)
      rw [hΔw_eq]
      nlinarith [sq_nonneg (χ₂ x * Δ v x - 2 * ⟪∇ χ₂ x, ∇ v x⟫_ℝ),
        sq_nonneg (2 * ⟪∇ χ₂ x, ∇ v x⟫_ℝ - Δ χ₂ x * v x),
        sq_nonneg (Δ χ₂ x * v x - χ₂ x * Δ v x), sq_nonneg (v x)]
    · have hw0 : Δ w x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hx <|
        ((tsupport_laplacian_subset w).trans (tsupport_mul_subset_left (f := χ₂) (g := v))) h
      rw [hw0, zero_pow two_ne_zero, indicator_of_notMem hx]; positivity
  have hInt_Δw : Integrable (fun x ↦ (Δ w x) ^ 2) :=
    (((hχ₂.mul hv).of_le (by simp)).continuous_laplacian.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hχ₂_cs.mul_right.laplacian)
  have hInt_t1 : Integrable (fun x ↦ 3 * ((χ₂ x) ^ 2 * (Δ v x) ^ 2)) :=
    (((hχ₂.continuous.pow 2).mul
      ((hv.of_le (by simp)).continuous_laplacian.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hχ₂_cs).mul_right).const_mul 3
  have hInt_t2 : Integrable (fun x ↦ 12 * (G ^ 2 * ρ⁻¹ ^ 2) * ((χ₁ x) ^ 2 * ‖∇ v x‖ ^ 2)) :=
    (((hχ₁.continuous.pow 2).mul ((hv.gradient_right (m := 0)
      (by simp)).continuous.norm.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hχ₁_cs).mul_right).const_mul _
  have hInt_t12 : Integrable (fun x ↦ 3 * ((χ₂ x) ^ 2 * (Δ v x) ^ 2) +
      12 * (G ^ 2 * ρ⁻¹ ^ 2) * ((χ₁ x) ^ 2 * ‖∇ v x‖ ^ 2)) := hInt_t1.add hInt_t2
  have hInt_t3 : Integrable (fun x ↦ 3 * (D2 ^ 2 * ρ⁻¹ ^ 4) *
      (tsupport χ₂).indicator (fun y ↦ (v y) ^ 2) x) :=
    (((hv.continuous.pow 2).continuousOn.integrableOn_compact hχ₂_cs).integrable_indicator
      (isClosed_tsupport χ₂).measurableSet).const_mul _
  have hInt_t123 : Integrable (fun x ↦ (3 * ((χ₂ x) ^ 2 * (Δ v x) ^ 2) +
      12 * (G ^ 2 * ρ⁻¹ ^ 2) * ((χ₁ x) ^ 2 * ‖∇ v x‖ ^ 2)) +
      3 * (D2 ^ 2 * ρ⁻¹ ^ 4) * (tsupport χ₂).indicator (fun y ↦ (v y) ^ 2) x) :=
    hInt_t12.add hInt_t3
  have h1 := integral_mono hInt_Δw hInt_t123 hΔw_pt
  rw [integral_add hInt_t12 hInt_t3, integral_add hInt_t1 hInt_t2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator (isClosed_tsupport χ₂).measurableSet] at h1
  exact h1

/-- **Scale-invariant concentric-ball $H^2$ estimate for the Laplacian.** There is a constant
`C ≥ 0` depending only on the dimension `n` such that every smooth function `v` on an open set `U`
containing `closedBall x₀ (R + ρ)` (`R > 0`, `ρ > 0`) satisfies
`∫_{B(x₀, R)} ∑_{i,j} (∂_i ∂_j v)² ≤ C * (∫_{B(x₀, R + ρ)} (Δ v)² + ρ⁻⁴ ∫_{B(x₀, R + ρ)} v²)`. -/
theorem exists_setIntegral_hessian_sq_le_laplacian (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R ρ : ℝ}, 0 < R → 0 < ρ →
      ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U → closedBall x₀ (R + ρ) ⊆ U →
      ∀ {v : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ ∞ v U →
        ∫ x in ball x₀ R, ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2 ≤
          C * ((∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
            ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let G : ℝ := 4 * c
  let D2 : ℝ := 16 * (n : ℝ) * c
  let C : ℝ := max (3 + 12 * G ^ 2) (12 * G ^ 2 * (1 + 4 * G ^ 2) + 3 * D2 ^ 2)
  refine ⟨C, by positivity, fun x₀ {R ρ} hR hρ {U} hU hsub {v} hv ↦ ?_⟩
  obtain ⟨χ₂, hχ₂_cd, hχ₂_rng, hχ₂_one, hχ₂_ts, hχ₂_grad, hχ₂_hess⟩ :=
    hcut x₀ hR.le (show R < R + ρ / 4 by linarith)
  obtain ⟨χ₁, hχ₁_cd, hχ₁_rng, hχ₁_one, hχ₁_ts, hχ₁_grad, -⟩ :=
    hcut x₀ (by linarith : 0 ≤ R + ρ / 2) (show R + ρ / 2 < R + 3 * ρ / 4 by linarith)
  obtain ⟨χ₀, hχ₀_cd, -, hχ₀_one, hχ₀_ts, -, -⟩ :=
    hcut x₀ (by linarith : 0 ≤ R + 7 * ρ / 8) (show R + 7 * ρ / 8 < R + 15 * ρ / 16 by linarith)
  have hχ₀_in : tsupport χ₀ ⊆ ball x₀ (R + ρ) := hχ₀_ts.trans (closedBall_subset_ball (by linarith))
  have hχ₁_in : tsupport χ₁ ⊆ ball x₀ (R + 7 * ρ / 8) :=
    hχ₁_ts.trans (closedBall_subset_ball (by linarith))
  have hχ₂_in : tsupport χ₂ ⊆ ball x₀ (R + ρ / 2) :=
    hχ₂_ts.trans (closedBall_subset_ball (by linarith))
  have hχ₁_cs : HasCompactSupport χ₁ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport χ₁) hχ₁_ts
  have hχ₂_cs : HasCompactSupport χ₂ :=
    (isCompact_closedBall x₀ _).of_isClosed_subset (isClosed_tsupport χ₂) hχ₂_ts
  let vExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ₀ x * v x
  have hvExt_cd : ContDiff ℝ ∞ vExt :=
    (hv.mono (ball_subset_closedBall.trans hsub)).contDiff_smul_of_tsupport_subset
      isOpen_ball hχ₀_cd.contDiffOn hχ₀_in
  have hvExt_eq : EqOn vExt v (ball x₀ (R + 7 * ρ / 8)) := fun x hx ↦ by
    simp only [vExt, hχ₀_one (ball_subset_closedBall hx), Pi.one_apply, one_mul]
  have hvExt_ev : ∀ x ∈ ball x₀ (R + 7 * ρ / 8), vExt =ᶠ[𝓝 x] v := fun x hx ↦
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball x₀ (R + 7 * ρ / 8), isOpen_ball.mem_nhds hx, hvExt_eq⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ₂ x * vExt x
  have hw_cd : ContDiff ℝ ∞ w := hχ₂_cd.mul hvExt_cd
  have hw_cs : HasCompactSupport w := hχ₂_cs.mul_right
  have hw_ev : ∀ x ∈ ball x₀ R, w =ᶠ[𝓝 x] v := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx,
      hvExt_ev x (ball_subset_ball (by linarith) hx)] with y hy hvy
    simp only [w, hχ₂_one (ball_subset_closedBall hy), Pi.one_apply, one_mul, hvy]
  have hχ₁_g : ∀ x, ‖∇ χ₁ x‖ ≤ G / ρ := fun x ↦
    (hχ₁_grad x).trans_eq (by
      rw [show R + 3 * ρ / 4 - (R + ρ / 2) = ρ / 4 by ring]; simp only [G]; ring)
  have hχ₂_g : ∀ x, ‖∇ χ₂ x‖ ≤ G / ρ := fun x ↦
    (hχ₂_grad x).trans_eq (by rw [show R + ρ / 4 - R = ρ / 4 by ring]; simp only [G]; ring)
  have hχ₂_Δ : ∀ x, |Δ χ₂ x| ≤ D2 / ρ ^ 2 := fun x ↦ by
    have h1 := norm_laplacian_le χ₂ x
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at h1
    let L := (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).toContinuousLinearEquiv.toContinuousLinearMap
    have h2 : ‖fderiv ℝ (fderiv ℝ χ₂) x‖ ≤ ‖fderiv ℝ (∇ χ₂) x‖ := by
      have hfd : HasFDerivAt (fderiv ℝ χ₂) (L.comp (fderiv ℝ (∇ χ₂) x)) x :=
        (L.hasFDerivAt.comp x (((hχ₂_cd.gradient_right (m := 1)
          (by simp)).differentiable one_ne_zero x).hasFDerivAt)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ toDual_gradient.symm)
      rw [hfd.fderiv]
      have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun v ↦ by simp [L]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    calc |Δ χ₂ x| ≤ (n : ℝ) * ‖fderiv ℝ (∇ χ₂) x‖ := h1.trans (by gcongr)
      _ ≤ (n : ℝ) * (c / (R + ρ / 4 - R) ^ 2) := by gcongr; exact hχ₂_hess x
      _ = D2 / ρ ^ 2 := by rw [show R + ρ / 4 - R = ρ / 4 by ring]; simp only [D2]; ring
  have hcacc := integral_mul_norm_gradient_sq_le_caccioppoli hρ hvExt_cd hχ₁_cd
    hχ₁_cs (fun x ↦ hχ₁_rng (mem_range_self x)) hχ₁_g
  have h_ball_le_w : ∫ x in ball x₀ R, ∑ i : Fin n, ∑ j : Fin n,
        (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2 ≤
      ∫ x, (Δ w x) ^ 2 := by
    rw [← integral_sum_hessian_sq_eq_integral_laplacian_sq hw_cd hw_cs]
    have hcongr : EqOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2)
        (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2) (ball x₀ R) := fun x hx ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        have hev1 : (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j)) =ᶠ[𝓝 x]
            (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin n) ℝ j)) := by
          filter_upwards [isOpen_ball.mem_nhds hx] with y hy
          rw [(hw_ev y hy).fderiv_eq]
        rw [hev1.fderiv_eq]
    rw [setIntegral_congr_fun measurableSet_ball hcongr]
    refine setIntegral_le_integral (integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ ?_)
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcd1 := (hw_cd.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.basisFun (Fin n) ℝ j))
    have hcd2 := (hcd1.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_const (c := EuclideanSpace.basisFun (Fin n) ℝ i))
    exact (hcd2.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq ((hw_cs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _))
  have h_int_Δw := integral_laplacian_mul_sq_le hρ
    hvExt_cd hχ₁_cd hχ₁_cs hχ₂_cd hχ₂_cs
    (fun x hx ↦ hχ₁_one (ball_subset_closedBall (hχ₂_in hx))) hχ₂_g hχ₂_Δ
  have hv_Δ_int : IntegrableOn (fun x ↦ (Δ v x) ^ 2) (ball x₀ (R + ρ)) :=
    ((((hv.of_le (by simp)).continuousOn_laplacian hU).pow 2).mono hsub).integrableOn_compact
      (isCompact_closedBall x₀ (R + ρ)) |>.mono_set ball_subset_closedBall
  have hv_sq_int : IntegrableOn (fun x ↦ (v x) ^ 2) (ball x₀ (R + ρ)) :=
    ((hv.continuousOn.pow 2).mono hsub).integrableOn_compact
      (isCompact_closedBall x₀ (R + ρ)) |>.mono_set ball_subset_closedBall
  have h_int_Δ_le : ∀ {χ : EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      tsupport χ ⊆ ball x₀ (R + 7 * ρ / 8) →
      ∫ x, (χ x) ^ 2 * (Δ vExt x) ^ 2 ≤ ∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2 := by
    intro χ hχ hχc hχr hχs
    have hχb : tsupport χ ⊆ ball x₀ (R + ρ) := hχs.trans (ball_subset_ball (by linarith))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (f := χ) hx, zero_pow two_ne_zero, zero_mul]]
    have hI_lhs : IntegrableOn (fun x ↦ (χ x) ^ 2 * (Δ vExt x) ^ 2) (tsupport χ) :=
      ((hχ.continuous.pow 2).mul
        ((hvExt_cd.of_le (by simp)).continuous_laplacian.pow 2)).continuousOn.integrableOn_compact
        hχc
    refine (setIntegral_mono_on hI_lhs (hv_Δ_int.mono_set hχb) (isClosed_tsupport χ).measurableSet
      fun x hx ↦ ?_).trans
      (setIntegral_mono_set hv_Δ_int (ae_of_all _ fun _ ↦ sq_nonneg _) hχb.eventuallySubset)
    rw [(laplacian_congr_nhds (hvExt_ev x (hχs hx))).eq_of_nhds]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hχr x).1, (hχr x).2])
  have h_int_v_le : ∀ {χ : EuclideanSpace ℝ (Fin n) → ℝ},
      tsupport χ ⊆ ball x₀ (R + 7 * ρ / 8) →
      ∫ x in tsupport χ, (vExt x) ^ 2 ≤ ∫ x in ball x₀ (R + ρ), (v x) ^ 2 := by
    intro χ hχs
    have hχb : tsupport χ ⊆ ball x₀ (R + ρ) := hχs.trans (ball_subset_ball (by linarith))
    have hEq : ∫ x in tsupport χ, (vExt x) ^ 2 = ∫ x in tsupport χ, (v x) ^ 2 :=
      setIntegral_congr_fun (isClosed_tsupport χ).measurableSet fun x hx ↦
        congrArg (· ^ 2) (hvExt_eq (hχs hx))
    rw [hEq]
    exact setIntegral_mono_set hv_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _) hχb.eventuallySubset
  have hΔ2_le := h_int_Δ_le hχ₂_cd hχ₂_cs (fun x ↦ hχ₂_rng (mem_range_self x))
    (hχ₂_in.trans (ball_subset_ball (by linarith)))
  have hΔ1_le := h_int_Δ_le hχ₁_cd hχ₁_cs (fun x ↦ hχ₁_rng (mem_range_self x)) hχ₁_in
  have hv2_le := h_int_v_le (hχ₂_in.trans (ball_subset_ball (by linarith)))
  have hv1_le := h_int_v_le hχ₁_in
  have h12 : 12 * (G ^ 2 * ρ⁻¹ ^ 2) * (∫ x, (χ₁ x) ^ 2 * ‖∇ vExt x‖ ^ 2) ≤
      12 * G ^ 2 * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
        12 * G ^ 2 * (1 + 4 * G ^ 2) * (ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by
    have hcacc' : ∫ x, (χ₁ x) ^ 2 * ‖∇ vExt x‖ ^ 2 ≤
        ρ ^ 2 * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
          (1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2 :=
      hcacc.trans (add_le_add (mul_le_mul_of_nonneg_left hΔ1_le (by positivity))
        (mul_le_mul_of_nonneg_left hv1_le (by positivity)))
    have h1 := mul_le_mul_of_nonneg_left hcacc' (by positivity : 0 ≤ 12 * (G ^ 2 * ρ⁻¹ ^ 2))
    refine h1.trans_eq ?_
    have hρc : ρ⁻¹ ^ 2 * ρ ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
    calc 12 * (G ^ 2 * ρ⁻¹ ^ 2) *
          (ρ ^ 2 * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
            (1 + 4 * G ^ 2) * ρ⁻¹ ^ 2 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2)
        = 12 * G ^ 2 * (ρ⁻¹ ^ 2 * ρ ^ 2) * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
            12 * G ^ 2 * (1 + 4 * G ^ 2) *
              (ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by ring
      _ = _ := by rw [hρc, mul_one]
  have h3_le : 3 * (D2 ^ 2 * ρ⁻¹ ^ 4) * (∫ x in tsupport χ₂, (vExt x) ^ 2) ≤
      3 * D2 ^ 2 * (ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hv2_le (by positivity : 0 ≤ 3 * (D2 ^ 2 * ρ⁻¹ ^ 4))
    linarith
  have h_nonneg_Δ : 0 ≤ ∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have h_nonneg_v : 0 ≤ ∫ x in ball x₀ (R + ρ), (v x) ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hC1 : 3 + 12 * G ^ 2 ≤ C := le_max_left _ _
  have hC2 : 12 * G ^ 2 * (1 + 4 * G ^ 2) + 3 * D2 ^ 2 ≤ C := le_max_right _ _
  calc ∫ x in ball x₀ R, ∑ i : Fin n, ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.basisFun (Fin n) ℝ j)) x
            (EuclideanSpace.basisFun (Fin n) ℝ i)) ^ 2
      ≤ (3 + 12 * G ^ 2) * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
          (12 * G ^ 2 * (1 + 4 * G ^ 2) + 3 * D2 ^ 2) *
            (ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by
        linarith [h_ball_le_w, h_int_Δw, h12, h3_le, hΔ2_le]
    _ ≤ C * (∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
          C * (ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by gcongr
    _ = C * ((∫ x in ball x₀ (R + ρ), (Δ v x) ^ 2) +
          ρ⁻¹ ^ 4 * ∫ x in ball x₀ (R + ρ), (v x) ^ 2) := by ring

end ConcentricH2

end TauCeti.PDE
