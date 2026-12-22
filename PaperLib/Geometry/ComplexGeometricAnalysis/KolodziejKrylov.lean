/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejRankOne
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean

/-!
# Euclidean Complex Evans–Krylov `C^{2,α}` Interior Estimate

This module completes the Euclidean complex Evans–Krylov interior `C^{2,α}` a priori estimate
for the complex Monge–Ampère equation `log (det (leviMatrix u z)).re = G z` on balls in `ℂ^n`:

* `complexEvansKrylov_osc_step`: one-step oscillation decay of the finite family of pure
  directional second derivatives `w ν y = Re (leviForm u y (γ ν) (γ ν))` via Krylov–Safonov
  superlevel power decay (`TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`)
  and concavity of `log det`.
* `holderOnWith_of_osc_decay`: geometric oscillation iteration to `C^α` Hölder regularity.
* `TauCeti.complexEvansKrylov_holderOnWith_iteratedFDeriv_two`: full `C^{2,α}` interior
  estimate via constant-coefficient Laplacian Schauder regularity (given a `C²` bound).
* `TauCeti.complexEvansKrylov_holderOnWith_iteratedFDeriv_two_of_c0`: `C⁰`-only `C^{2,α}`
  interior estimate via scaled interior Schauder regularity (requiring only a `C⁰` bound `M₀`).
-/

public section
noncomputable section

open Metric Set MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff NNReal ENNReal Topology Matrix ComplexOrder RealInnerProductSpace
  InnerProductSpace Laplacian

namespace TauCeti

section ComplexEvansKrylov

/-- Single-direction Krylov–Safonov measure bound on the dyadic cube `Q` for `M_R - w (Φ x)`. -/
private lemma krylovSafonov_badSet_le {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {lam Lam C_ks ε ε₀ B₂ R R' σ t M_R M_rho : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hC_ks : 0 < C_ks) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hB₂ : 0 ≤ B₂) (hR'_pos : 0 < R') (hR'_le : R' ≤ R / 2) (hσ_pos : 0 < σ)
    (hM_mono : M_rho ≤ M_R) (hσ_ge : 4 * Lam * B₂ / ε₀ * R ^ 2 ≤ σ)
    (ht_pos : 0 < t) (ht_ge : (2 * (N : ℝ) * C_ks) ^ (ε⁻¹) ≤ t)
    {k : ℤ} {midx : Fin n × Fin 2 → ℤ} {c : EuclideanSpace ℝ (Fin n × Fin 2)}
    (hc_def : c = WithLp.toLp 2 fun i ↦ ((midx i : ℝ) + 2⁻¹) * 2 ^ k)
    (hR'_def : 4 * 2 ^ k * √(Fintype.card (Fin n × Fin 2) : ℝ) ≤ R')
    {z : EuclideanSpace ℂ (Fin n)} {u G : EuclideanSpace ℂ (Fin n) → ℝ}
    {γ : EuclideanSpace ℂ (Fin n)}
    (hu : ContDiffOn ℝ 4 u (ball z R)) (hG : ContDiffOn ℝ 2 G (ball z R))
    (hbounds : ∀ y ∈ ball z R, ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (heq : ∀ y ∈ ball z R, Real.log (leviMatrix u y).det.re = G y)
    (hG_levi : ∀ y ∈ ball z R, -(leviForm G y γ γ).re ≤ B₂)
    (hle_M : ∀ y ∈ ball z R, (leviForm u y γ γ).re ≤ M_R)
    (hex_rho : ∃ y ∈ ball z (R / 16), M_rho - σ < (leviForm u y γ γ).re)
    (hcB_sub : closedBall c R' ⊆ ball ((realCoordEquiv n).symm z) R)
    (hrho_sub : ball ((realCoordEquiv n).symm z) (R / 16) ⊆
      ball c (2 * 2 ^ k * √(Fintype.card (Fin n × Fin 2) : ℝ)))
    (ha_ell : PDE.UniformlyEllipticOn (ball c R')
      (fun x ↦ realEllipticMatrix (leviMatrix u (realCoordEquiv n x))⁻¹)
      (4 * Lam)⁻¹ (4 * lam)⁻¹)
    (hball_vol_le : volume (ball c R') ≤
      ENNReal.ofReal ((2 * R') ^ Fintype.card (Fin n × Fin 2)))
    (hKS : ∀ ⦃lam' Lam' R' : ℝ⦄ ⦃k : ℤ⦄ ⦃m : Fin n × Fin 2 → ℤ⦄
      ⦃c : EuclideanSpace ℝ (Fin n × Fin 2)⦄
      ⦃a : EuclideanSpace ℝ (Fin n × Fin 2) → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ⦄
      ⦃v f : EuclideanSpace ℝ (Fin n × Fin 2) → ℝ⦄,
      c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
      4 * 2 ^ k * √(Fintype.card (Fin n × Fin 2) : ℝ) ≤ R' →
      PDE.UniformlyEllipticOn (ball c R') a lam' Lam' →
      Lam' ≤ (Lam / lam) * lam' →
      ContinuousOn v (closedBall c R') → ContDiffOn ℝ 2 v (ball c R') →
      (∀ x ∈ closedBall c R', 0 ≤ v x) →
      (∀ x ∈ ball c R',
        ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
      ENNReal.ofReal R' *
        eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin n × Fin 2)) (volume.restrict (ball c R')) ≤
        ENNReal.ofReal (ε₀ * lam') →
      (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n × Fin 2) : ℝ)), v x ≤ 1) →
      ∀ ⦃t : ℝ⦄, 0 < t →
        volume ({x | t ≤ v x} ∩ WithLp.ofLp ⁻¹' dyadicCube k m) ≤
          ENNReal.ofReal (C_ks * t ^ (-ε)) *
            volume (WithLp.ofLp ⁻¹' dyadicCube k m : Set (EuclideanSpace ℝ (Fin n × Fin 2)))) :
    let Φ := realCoordEquiv n
    let s := M_R - M_rho + σ
    volume ({x : EuclideanSpace ℝ (Fin n × Fin 2) | t * s ≤ M_R - (leviForm u (Φ x) γ γ).re} ∩
        (WithLp.ofLp ⁻¹' dyadicCube k midx : Set (EuclideanSpace ℝ (Fin n × Fin 2)))) ≤
      ENNReal.ofReal ((2 * (N : ℝ))⁻¹) *
        volume (WithLp.ofLp ⁻¹' dyadicCube k midx : Set (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  intro Φ s
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  set d : ℕ := Fintype.card (Fin n × Fin 2)
  have hd_pos : 0 < d := by dsimp [d]; simp; omega
  set x₀ := Φ.symm z
  have hΦ_ball : ∀ {x}, x ∈ ball x₀ R → Φ x ∈ ball z R := fun {x} hx ↦ by
    rw [mem_ball] at hx ⊢; rwa [← Φ.dist_map, Φ.apply_symm_apply] at hx
  let w : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ (leviForm u y γ γ).re
  let v : EuclideanSpace ℝ (Fin n × Fin 2) → ℝ := fun x ↦ (M_R - w (Φ x)) / s
  have hset : {x | t * s ≤ M_R - w (Φ x)} = {x | t ≤ v x} := by
    ext x; simp only [mem_ofPred_eq, v, le_div_iff₀ hs_pos]
  change volume ({x | t * s ≤ M_R - w (Φ x)} ∩ _) ≤ _
  rw [hset]
  have hw_cd : ContDiffOn ℝ 2 (w ∘ Φ) (ball x₀ R) := by
    have hw_on : ContDiffOn ℝ 2 w (ball z R) := fun y hy ↦ by
      have hu4 : ContDiffAt ℝ 4 u y := hu.contDiffAt (isOpen_ball.mem_nhds hy)
      have hfd2 : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ u)) y :=
        (hu4.fderiv_right (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).fderiv_right
          (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
      have h1 : ContDiffAt ℝ 2 (fun y' ↦ fderiv ℝ (fderiv ℝ u) y' γ γ) y :=
        (hfd2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      have h2 : ContDiffAt ℝ 2
          (fun y' ↦ fderiv ℝ (fderiv ℝ u) y' (Complex.I • γ) (Complex.I • γ)) y :=
        (hfd2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
      have heq_w : w = fun y' ↦ (fderiv ℝ (fderiv ℝ u) y' γ γ +
          fderiv ℝ (fderiv ℝ u) y' (Complex.I • γ) (Complex.I • γ)) / 4 := by
        ext y'; dsimp only [w]; exact re_leviForm_apply u y' γ γ
      rw [heq_w]
      exact ((h1.add h2).div_const 4).contDiffWithinAt
    exact hw_on.comp Φ.contDiff.contDiffOn (fun x hx ↦ hΦ_ball hx)
  have hv_cd : ContDiffOn ℝ 2 v (ball x₀ R) := (contDiffOn_const.sub hw_cd).div_const s
  have hv_nonneg : ∀ x ∈ closedBall c R', 0 ≤ v x := fun x hx ↦
    div_nonneg (sub_nonneg.mpr (hle_M _ (hΦ_ball (hcB_sub hx)))) hs_pos.le
  have hv_super : ∀ x ∈ ball c R',
      ∑ i, ∑ j, realEllipticMatrix (leviMatrix u (Φ x))⁻¹ i j *
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      B₂ / s := fun x hx ↦ by
    have hx0 : x ∈ ball x₀ R := hcB_sub (ball_subset_closedBall hx)
    have hy : Φ x ∈ ball z R := hΦ_ball hx0
    obtain ⟨ρ', hρ', hsub'⟩ := Metric.isOpen_iff.mp isOpen_ball (Φ x) hy
    have hpd_on : ∀ y' ∈ ball (Φ x) ρ', (leviMatrix u y').PosDef := fun y' hy' ↦
      (posDef_and_inv_bounds_of_loewner hlam
        (isHermitian_leviMatrix
          ((hu.contDiffAt (isOpen_ball.mem_nhds (hsub' hy'))).of_le (by norm_num)))
        (fun v' ↦ (hbounds y' (hsub' hy') v').1)
        (fun v' ↦ (hbounds y' (hsub' hy') v').2)).1
    have hsub_u := re_leviForm_le_sum_realEllipticMatrix_fderiv_fderiv hρ'
      (hu.mono hsub') (hG.mono hsub') hpd_on (fun y' hy' ↦ heq y' (hsub' hy')) γ
    dsimp only at hsub_u
    rw [Φ.symm_apply_apply] at hsub_u
    have hfv : fderiv ℝ (fderiv ℝ v) x = (-(s⁻¹) : ℝ) • fderiv ℝ (fderiv ℝ (w ∘ Φ)) x := by
      have hveq : v = fun y ↦ (M_R / s) + (-(s⁻¹)) • (w ∘ Φ) y := by
        ext y; simp only [v, Function.comp_apply, sub_div, smul_eq_mul]; ring
      have h1 : fderiv ℝ v =ᶠ[𝓝 x] fun y ↦ (-(s⁻¹) : ℝ) • fderiv ℝ (w ∘ Φ) y := by
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy'
        have hdiff : DifferentiableAt ℝ (w ∘ Φ) y :=
          (hw_cd.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by norm_num)
        rw [hveq, fderiv_const_add, fderiv_fun_const_smul hdiff]
      have hdiff2 : DifferentiableAt ℝ (fderiv ℝ (w ∘ Φ)) x :=
        ((hw_cd.contDiffAt (isOpen_ball.mem_nhds hx0)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      rw [h1.fderiv_eq, fderiv_fun_const_smul hdiff2]
    have hsum_v : ∑ i, ∑ j, realEllipticMatrix (leviMatrix u (Φ x))⁻¹ i j *
        fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(s⁻¹) * ∑ i, ∑ j, realEllipticMatrix (leviMatrix u (Φ x))⁻¹ i j *
          fderiv ℝ (fderiv ℝ (w ∘ Φ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      simp only [hfv, smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_v]
    have hneg : -(s⁻¹) * ∑ i, ∑ j, realEllipticMatrix (leviMatrix u (Φ x))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (w ∘ Φ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
        -(s⁻¹) * (leviForm G (Φ x) γ γ).re :=
      mul_le_mul_of_nonpos_left hsub_u (neg_nonpos.mpr (inv_nonneg.mpr hs_pos.le))
    have hG_b := hG_levi (Φ x) hy
    calc _ ≤ s⁻¹ * (-(leviForm G (Φ x) γ γ).re) := by linarith
      _ ≤ s⁻¹ * B₂ := mul_le_mul_of_nonneg_left hG_b (inv_nonneg.mpr hs_pos.le)
      _ = B₂ / s := by ring
  have hf_lp : ENNReal.ofReal R' *
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin n × Fin 2) ↦ (B₂ / s)⁺)
      (Fintype.card (Fin n × Fin 2)) (volume.restrict (ball c R')) ≤
      ENNReal.ofReal (ε₀ * (4 * Lam)⁻¹) := by
    have hb_nn : 0 ≤ B₂ / s := div_nonneg hB₂ hs_pos.le
    have hd_ne0 : ((Fintype.card (Fin n × Fin 2) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr hd_pos.ne'
    have hpos_part : (B₂ / s)⁺ = B₂ / s := max_eq_left hb_nn
    simp_rw [hpos_part]
    rw [eLpNorm_const' (B₂ / s) hd_ne0 (ENNReal.natCast_ne_top _),
      Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hb_nn]
    have hpow_le : (volume (ball c R')) ^ (1 / (d : ℝ)) ≤ ENNReal.ofReal (2 * R') := by
      calc (volume (ball c R')) ^ (1 / (d : ℝ))
          ≤ (ENNReal.ofReal ((2 * R') ^ d)) ^ (1 / (d : ℝ)) :=
            ENNReal.rpow_le_rpow hball_vol_le (by positivity)
        _ = ENNReal.ofReal (((2 * R') ^ d) ^ (1 / (d : ℝ))) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
        _ = ENNReal.ofReal (2 * R') := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_one_div_cancel (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
    have hmul_le : ENNReal.ofReal R' *
        (ENNReal.ofReal (B₂ / s) * (volume (ball c R')) ^ (1 / (d : ℝ))) ≤
        ENNReal.ofReal (R' * (B₂ / s) * (2 * R')) := by
      calc ENNReal.ofReal R' * (ENNReal.ofReal (B₂ / s) * (volume (ball c R')) ^ (1 / (d : ℝ)))
          ≤ ENNReal.ofReal R' * (ENNReal.ofReal (B₂ / s) * ENNReal.ofReal (2 * R')) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hpow_le)
        _ = ENNReal.ofReal (R' * (B₂ / s) * (2 * R')) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hR'_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    refine hmul_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs_ge : 4 * Lam * B₂ / ε₀ * R ^ 2 ≤ s := by dsimp only [s]; linarith
    have hR'sq : 2 * R' ^ 2 ≤ R ^ 2 := by nlinarith
    calc R' * (B₂ / s) * (2 * R') = (2 * R' ^ 2) * B₂ / s := by ring
      _ ≤ R ^ 2 * B₂ / s :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR'sq hB₂) hs_pos.le
      _ ≤ ε₀ * (4 * Lam)⁻¹ := by
          rw [div_le_iff₀ hs_pos]
          have h4 : R ^ 2 * B₂ = ε₀ * (4 * Lam)⁻¹ * (4 * Lam * B₂ / ε₀ * R ^ 2) := by
            field_simp [hLam.ne', hε₀.ne']
          rw [h4]
          exact mul_le_mul_of_nonneg_left hs_ge (by positivity)
  have hex_le1 : ∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n × Fin 2))), v x ≤ 1 := by
    obtain ⟨y, hy, hylt⟩ := hex_rho
    refine ⟨Φ.symm y, hrho_sub ?_, ?_⟩
    · rw [mem_ball] at hy ⊢; simpa only [x₀, Φ.symm.dist_map] using hy
    · dsimp only [v, w]; rw [Φ.apply_symm_apply, div_le_one hs_pos]; dsimp only [s]; linarith
  have hks_ν := hKS (lam' := (4 * Lam)⁻¹) (Lam' := (4 * lam)⁻¹) (R' := R') (k := k) (m := midx)
    (c := c) (a := fun x ↦ realEllipticMatrix (leviMatrix u (Φ x))⁻¹) (v := v) (f := fun _ ↦ B₂ / s)
    hc_def hR'_def ha_ell (by field_simp [hlam.ne', hLam.ne']; exact le_rfl)
    (hv_cd.continuousOn.mono hcB_sub) (hv_cd.mono (ball_subset_closedBall.trans hcB_sub))
    hv_nonneg hv_super hf_lp hex_le1 ht_pos
  refine hks_ν.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have ht_pow : 2 * (N : ℝ) * C_ks ≤ t ^ ε := by
    calc 2 * (N : ℝ) * C_ks = ((2 * (N : ℝ) * C_ks) ^ (ε⁻¹)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ t ^ ε := Real.rpow_le_rpow (by positivity) ht_ge hε.le
  rw [Real.rpow_neg ht_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos ht_pos ε),
    le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  linarith

/-- **One-step oscillation decay** for the finite family of pure directional second derivatives
`w ν y = Re (leviForm u y (γ ν) (γ ν))` using Krylov–Safonov superlevel power decay and the
concavity of `log det`. -/
private lemma complexEvansKrylov_osc_step {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {lam Lam c₁ c₂ C_ks ε ε₀ B₁ B₂ R : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hC_ks : 0 < C_ks) (hε : 0 < ε) (hε₀ : 0 < ε₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hR : 0 < R)
    {γ : Fin N → EuclideanSpace ℂ (Fin n)} (hγ_norm : ∀ ν, ‖γ ν‖ = 1)
    (hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
      (∀ v : EuclideanSpace ℂ (Fin n),
        (Lam / lam)⁻¹ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ∧
        (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ ‖v‖ ^ 2) →
      ∃ β : Fin N → ℝ, (∀ ν, c₁ ≤ β ν ∧ β ν ≤ c₂) ∧
        A = ∑ ν : Fin N, (β ν : ℂ) • Matrix.vecMulVec (WithLp.ofLp (γ ν))
          (star (WithLp.ofLp (γ ν))))
    (hKS : ∀ ⦃lam' Lam' R' : ℝ⦄ ⦃k : ℤ⦄ ⦃m : Fin n × Fin 2 → ℤ⦄
      ⦃c : EuclideanSpace ℝ (Fin n × Fin 2)⦄
      ⦃a : EuclideanSpace ℝ (Fin n × Fin 2) → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ⦄
      ⦃v f : EuclideanSpace ℝ (Fin n × Fin 2) → ℝ⦄,
      c = WithLp.toLp 2 (fun i ↦ ((m i : ℝ) + 2⁻¹) * 2 ^ k) →
      4 * 2 ^ k * √(Fintype.card (Fin n × Fin 2)) ≤ R' →
      PDE.UniformlyEllipticOn (ball c R') a lam' Lam' → Lam' ≤ (Lam / lam) * lam' →
      ContinuousOn v (closedBall c R') → ContDiffOn ℝ 2 v (ball c R') →
      (∀ x ∈ closedBall c R', 0 ≤ v x) →
      (∀ x ∈ ball c R', ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
      ENNReal.ofReal R' * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin n × Fin 2))
        (volume.restrict (ball c R')) ≤ ENNReal.ofReal (ε₀ * lam') →
      (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin n × Fin 2))), v x ≤ 1) →
      ∀ ⦃t : ℝ⦄, 0 < t → volume ({x | t ≤ v x} ∩ WithLp.ofLp ⁻¹' dyadicCube k m) ≤
        ENNReal.ofReal (C_ks * t ^ (-ε)) *
          volume (WithLp.ofLp ⁻¹' dyadicCube k m : Set (EuclideanSpace ℝ (Fin n × Fin 2))))
    {z : EuclideanSpace ℂ (Fin n)} {u G : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 4 u (ball z R)) (hG : ContDiffOn ℝ 2 G (ball z R))
    (hbounds : ∀ y ∈ ball z R, ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (heq : ∀ y ∈ ball z R, Real.log (leviMatrix u y).det.re = G y)
    (hG_lip : ∀ x ∈ ball z R, ∀ y ∈ ball z R, G x - G y ≤ B₁ * dist x y)
    (hG_levi : ∀ y ∈ ball z R, ∀ ν, -(leviForm G y (γ ν) (γ ν)).re ≤ B₂) :
    let w : Fin N → EuclideanSpace ℂ (Fin n) → ℝ := fun ν y ↦ (leviForm u y (γ ν) (γ ν)).re
    let Ω : ℝ → ℝ := fun s ↦ ∑ ν : Fin N, (sSup (w ν '' ball z s) - sInf (w ν '' ball z s))
    let t : ℝ := max 1 ((2 * (N : ℝ) * C_ks) ^ (ε⁻¹))
    Ω (R / 16) ≤ ((N : ℝ) * c₂ * t / (c₁ + (N : ℝ) * c₂ * t)) * Ω R +
      ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) *
        ((N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) * R ^ 2 + 2 * lam * B₁ * R) := by
  classical
  intro w Ω t
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let M : Fin N → ℝ → ℝ := fun ν s ↦ sSup (w ν '' ball z s)
  let m : Fin N → ℝ → ℝ := fun ν s ↦ sInf (w ν '' ball z s)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hden_pos : 0 < c₁ + (N : ℝ) * c₂ * t := by positivity
  -- Bounds on `w ν` over `ball z R` and `ball z (R / 16)`.
  have hw_mem_Icc (ν : Fin N) {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball z R) :
      lam ≤ w ν y ∧ w ν y ≤ Lam := by
    have h1 := hbounds y hy (γ ν)
    rw [hγ_norm ν, one_pow, mul_one, mul_one] at h1
    have h2 : w ν y = (star (WithLp.ofLp (γ ν)) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp (γ ν))).re := by
      dsimp only [w]; rw [leviForm_eq_dotProduct_leviMatrix u y (γ ν) (γ ν)]
    rwa [h2]
  have hBddA (ν : Fin N) {s : ℝ} (hs : s ≤ R) : BddAbove (w ν '' ball z s) :=
    ⟨Lam, by rintro _ ⟨y, hy, rfl⟩; exact (hw_mem_Icc ν (ball_subset_ball hs hy)).2⟩
  have hBddB (ν : Fin N) {s : ℝ} (hs : s ≤ R) : BddBelow (w ν '' ball z s) :=
    ⟨lam, by rintro _ ⟨y, hy, rfl⟩; exact (hw_mem_Icc ν (ball_subset_ball hs hy)).1⟩
  have hne_R : (ball z R).Nonempty := ⟨z, mem_ball_self hR⟩
  have hne_rho : (ball z (R / 16)).Nonempty := ⟨z, mem_ball_self (by positivity)⟩
  have hle_M (ν : Fin N) {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball z R) : w ν y ≤ M ν R :=
    le_csSup (hBddA ν le_rfl) ⟨y, hy, rfl⟩
  have hM_mono (ν : Fin N) : M ν (R / 16) ≤ M ν R :=
    csSup_le_csSup (hBddA ν le_rfl) (hne_rho.image _) (image_mono (ball_subset_ball (by linarith)))
  have hm_mono (ν : Fin N) : m ν R ≤ m ν (R / 16) :=
    csInf_le_csInf (hBddB ν le_rfl) (hne_rho.image _) (image_mono (ball_subset_ball (by linarith)))
  -- Dyadic cube geometry in real coordinates `EuclideanSpace ℝ (Fin n × Fin 2)`.
  let Φ := realCoordEquiv n
  let x₀ := Φ.symm z
  let d : ℕ := Fintype.card (Fin n × Fin 2)
  have hd_pos : 0 < d := by simp [d, hn]
  have hsqd_pos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  let k : ℤ := Int.floor (Real.logb 2 (R / (8 * √(d : ℝ))))
  have hk_le : (2 : ℝ) ^ k ≤ R / (8 * √(d : ℝ)) := by
    rw [← Real.rpow_intCast]
    calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (R / (8 * √(d : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Int.floor_le _)
      _ = R / (8 * √(d : ℝ)) := Real.rpow_logb zero_lt_two (by norm_num) (by positivity)
  have hk_gt : R / (8 * √(d : ℝ)) < 2 * (2 : ℝ) ^ k := by
    have hlt : Real.logb 2 (R / (8 * √(d : ℝ))) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    calc R / (8 * √(d : ℝ)) = (2 : ℝ) ^ Real.logb 2 (R / (8 * √(d : ℝ))) :=
          (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      _ < (2 : ℝ) ^ ((k : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt
      _ = 2 * (2 : ℝ) ^ k := by
          rw [Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_intCast, mul_comm]
  let midx : Fin n × Fin 2 → ℤ := dyadicIndex k (WithLp.ofLp x₀)
  let c : EuclideanSpace ℝ (Fin n × Fin 2) := WithLp.toLp 2 fun i ↦ ((midx i : ℝ) + 2⁻¹) * 2 ^ k
  let R' : ℝ := 4 * 2 ^ k * √(d : ℝ)
  have hR'_pos : 0 < R' := by positivity
  have hR'_le : R' ≤ R / 2 := by
    have h1 : 2 ^ k * √(d : ℝ) ≤ R / 8 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * √(d : ℝ))).mp hk_le
      linarith
    dsimp only [R']; linarith
  have hdist_x₀c : dist x₀ c < 2 ^ k * √(d : ℝ) := by
    let _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
    simpa only [x₀, c, WithLp.toLp_ofLp] using
      dist_toLp_lt_of_mem_dyadicCube (mem_dyadicCube_dyadicIndex k (WithLp.ofLp x₀))
        (centre_mem_dyadicCube k midx)
  have hcB_sub : closedBall c R' ⊆ ball x₀ R := fun x hx ↦ by
    rw [mem_ball]; rw [mem_closedBall] at hx
    calc dist x x₀ ≤ dist x c + dist c x₀ := dist_triangle x c x₀
      _ = dist x c + dist x₀ c := by rw [dist_comm c x₀]
      _ < 4 * 2 ^ k * √(d : ℝ) + 2 ^ k * √(d : ℝ) := add_lt_add_of_le_of_lt hx hdist_x₀c
      _ = (5 / 4) * R' := by dsimp only [R']; ring
      _ < R := by linarith
  have hQ_sub_cB : (WithLp.ofLp ⁻¹' dyadicCube k midx : Set (EuclideanSpace ℝ (Fin n × Fin 2))) ⊆
      ball c R' := fun x hx ↦ by
    let _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
    have hd1 : dist x c < 2 ^ k * √(d : ℝ) := by
      simpa only [c, WithLp.toLp_ofLp] using
        dist_toLp_lt_of_mem_dyadicCube hx (centre_mem_dyadicCube k midx)
    rw [mem_ball]
    exact hd1.trans_le
      (by dsimp only [R']; linarith [show (0 : ℝ) < 2 ^ k * √(d : ℝ) by positivity])
  have hrho_sub : ball x₀ (R / 16) ⊆ ball c (2 * 2 ^ k * √(d : ℝ)) := fun x hx ↦ by
    rw [mem_ball] at hx ⊢
    have h1 : R / 16 < 2 ^ k * √(d : ℝ) := by
      have := mul_lt_mul_of_pos_right hk_gt hsqd_pos
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at this
      nlinarith
    calc dist x c ≤ dist x x₀ + dist x₀ c := dist_triangle x x₀ c
      _ < 2 ^ k * √(d : ℝ) + 2 ^ k * √(d : ℝ) := add_lt_add (hx.trans h1) hdist_x₀c
      _ = 2 * 2 ^ k * √(d : ℝ) := by ring
  -- Ellipticity of `a x = realEllipticMatrix (leviMatrix u (Φ x))⁻¹` on `ball c R'`.
  let a : EuclideanSpace ℝ (Fin n × Fin 2) → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
    fun x ↦ realEllipticMatrix (leviMatrix u (Φ x))⁻¹
  have hΦ_ball : ∀ {x}, x ∈ ball x₀ R → Φ x ∈ ball z R := fun {x} hx ↦ by
    rw [mem_ball] at hx ⊢; rwa [← Φ.dist_map, Φ.apply_symm_apply] at hx
  have ha_ell : PDE.UniformlyEllipticOn (ball c R') a (4 * Lam)⁻¹ (4 * lam)⁻¹ := by
    rw [PDE.uniformlyEllipticOn_iff]
    refine ⟨by positivity, inv_anti₀ (by positivity) (by linarith), fun x hx ↦ ?_⟩
    have hy : Φ x ∈ ball z R := hΦ_ball (hcB_sub (ball_subset_closedBall hx))
    have hH :=
      isHermitian_leviMatrix ((hu.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))
    obtain ⟨-, -, -, hinv_q, hinv_b⟩ := posDef_and_inv_bounds_of_loewner hlam hH
      (fun v ↦ (hbounds (Φ x) hy v).1) (fun v ↦ (hbounds (Φ x) hy v).2)
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · rw [realEllipticMatrix_toQuadraticForm]
      have h1 := (hinv_q (Φ ξ)).1
      rw [Φ.norm_map] at h1
      calc (4 * Lam)⁻¹ * ‖ξ‖ ^ 2 = (Lam⁻¹ * ‖ξ‖ ^ 2) / 4 := by ring
        _ ≤ _ := by linarith
    · rw [realEllipticMatrix_dotProduct_mulVec]
      have h1 := hinv_b (Φ η) (Φ ξ)
      rw [Φ.norm_map, Φ.norm_map] at h1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      calc _ ≤ (lam⁻¹ * ‖η‖ * ‖ξ‖) / 4 := by linarith
        _ = (4 * lam)⁻¹ * ‖η‖ * ‖ξ‖ := by ring
  -- Measure volume bounds for `Q` and `ball c R'`.
  set Q : Set (EuclideanSpace ℝ (Fin n × Fin 2)) := WithLp.ofLp ⁻¹' dyadicCube k midx
  have hQ_pos : 0 < volume Q :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume c (by positivity : (0 : ℝ) < 2 ^ k / 2))
      (measure_mono fun x hx ↦ toLp_preimage_ball_subset_dyadicCube k midx (by simpa [c] using hx))
  have hQ_lt_top : volume Q < ⊤ :=
    (measure_mono hQ_sub_cB).trans_lt measure_ball_lt_top
  have hball_vol_le : volume (ball c R') ≤ ENNReal.ofReal ((2 * R') ^ d) := by
    let box : Set (Fin n × Fin 2 → ℝ) := Set.pi Set.univ fun i ↦ Icc (c.ofLp i - R') (c.ofLp i + R')
    have hsub : ball c R' ⊆ WithLp.ofLp ⁻¹' box := fun x hx i _ ↦ by
      have h1 : |x.ofLp i - c.ofLp i| ≤ dist x c := by
        simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - c) i
      have h2 := (h1.trans_lt (mem_ball.mp hx)).le
      rw [abs_le] at h2; exact ⟨by linarith, by linarith⟩
    calc volume (ball c R') ≤ volume (WithLp.ofLp ⁻¹' box) := measure_mono hsub
      _ = volume box := (PiLp.volume_preserving_ofLp (Fin n × Fin 2)).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
      _ = ∏ _ : Fin n × Fin 2, ENNReal.ofReal (2 * R') := by
          change Measure.pi (fun _ : Fin n × Fin 2 ↦ (volume : Measure ℝ))
            (Set.univ.pi fun i ↦ Icc (c.ofLp i - R') (c.ofLp i + R')) = _
          rw [Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal ((2 * R') ^ d) := by
          rw [Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (by positivity)]
  -- For any `δ > 0`, Krylov–Safonov gives a simultaneous good point `x* ∈ Q`.
  have hstep_δ (δ : ℝ) (hδ : 0 < δ) :
      Ω (R / 16) ≤ ((N : ℝ) * c₂ * t / (c₁ + (N : ℝ) * c₂ * t)) * Ω R +
        ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) *
          ((N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀ * R ^ 2 + δ) + 2 * lam * B₁ * R) := by
    let σ : ℝ := 4 * Lam * B₂ / ε₀ * R ^ 2 + δ
    have hσ_pos : 0 < σ := by positivity
    let s : Fin N → ℝ := fun ν ↦ (M ν R - M ν (R / 16)) + σ
    have hs_pos (ν : Fin N) : 0 < s ν := by linarith [hM_mono ν]
    have hbad_le (ν : Fin N) :
        volume ({x | t * s ν ≤ M ν R - w ν (Φ x)} ∩ Q) ≤
          ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q := by
      have hex_rho : ∃ y ∈ ball z (R / 16), M ν (R / 16) - σ < w ν y := by
        obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ :=
          exists_lt_of_lt_csSup (hne_rho.image _) (by linarith : M ν (R / 16) - σ < M ν (R / 16))
        exact ⟨y, hy, hylt⟩
      exact krylovSafonov_badSet_le hn hN hlam hlamLam hC_ks hε hε₀ hB₂ hR'_pos hR'_le hσ_pos
        (hM_mono ν) (by dsimp only [σ]; linarith) ht_pos (le_max_right _ _) rfl le_rfl hu hG
        hbounds heq (fun y hy ↦ hG_levi y hy ν) (fun y hy ↦ hle_M ν hy) hex_rho hcB_sub hrho_sub
        ha_ell hball_vol_le hKS
    -- Sum bad-set measures: strictly `< volume Q`, so there exists `x* ∈ Q` good for all `ν`.
    have hgood : ∃ x ∈ Q, ∀ ν : Fin N, M ν R - w ν (Φ x) < t * s ν := by
      by_contra hnone; push Not at hnone
      have hcov : Q ⊆ ⋃ ν : Fin N, {x | t * s ν ≤ M ν R - w ν (Φ x)} ∩ Q := fun x hx ↦ by
        obtain ⟨ν, hν⟩ := hnone x hx
        exact mem_iUnion.mpr ⟨ν, hν, hx⟩
      have hvol_le : volume Q ≤ ENNReal.ofReal (2⁻¹ : ℝ) * volume Q := by
        calc volume Q ≤ volume (⋃ ν : Fin N, {x | t * s ν ≤ M ν R - w ν (Φ x)} ∩ Q) :=
              measure_mono hcov
          _ ≤ ∑ ν : Fin N, volume ({x | t * s ν ≤ M ν R - w ν (Φ x)} ∩ Q) :=
              measure_iUnion_fintype_le _ _
          _ ≤ ∑ _ν : Fin N, ENNReal.ofReal ((2 * (N : ℝ))⁻¹) * volume Q :=
              Finset.sum_le_sum fun ν _ ↦ hbad_le ν
          _ = ENNReal.ofReal (2⁻¹ : ℝ) * volume Q := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
              congr 2; field_simp [hNR.ne']
      have hhalf : ENNReal.ofReal (2⁻¹ : ℝ) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
      have hlt : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q < 1 * volume Q := by
        simpa only [mul_comm (volume Q)] using
          ENNReal.mul_lt_mul_right hQ_pos.ne' hQ_lt_top.ne hhalf
      rw [one_mul] at hlt; exact not_lt_of_ge hvol_le hlt
    obtain ⟨x_star, hx_star_Q, hx_star_good⟩ := hgood
    set y_star := Φ x_star
    have hy_star : y_star ∈ ball z R :=
      hΦ_ball (hcB_sub (ball_subset_closedBall (hQ_sub_cB hx_star_Q)))
    -- Decompose `lam • (leviMatrix u y_star)⁻¹` into rank-1 directions `γ ν`.
    have hH_star := isHermitian_leviMatrix
      ((hu.contDiffAt (isOpen_ball.mem_nhds hy_star)).of_le (by norm_num))
    obtain ⟨hpd_star, -, hinv_h_star, hinv_q_star, -⟩ :=
      posDef_and_inv_bounds_of_loewner hlam hH_star
      (fun v' ↦ (hbounds y_star hy_star v').1) (fun v' ↦ (hbounds y_star hy_star v').2)
    set L_star : Matrix (Fin n) (Fin n) ℂ := (lam : ℂ) • (leviMatrix u y_star)⁻¹
    have hL_herm : L_star.IsHermitian := by
      simp [L_star, Matrix.IsHermitian, Matrix.conjTranspose_smul, hinv_h_star.eq]
    have hL_bounds (v' : EuclideanSpace ℂ (Fin n)) :
        (Lam / lam)⁻¹ * ‖v'‖ ^ 2 ≤ (star (WithLp.ofLp v') ⬝ᵥ (L_star *ᵥ WithLp.ofLp v')).re ∧
        (star (WithLp.ofLp v') ⬝ᵥ (L_star *ᵥ WithLp.ofLp v')).re ≤ ‖v'‖ ^ 2 := by
      have hq : (star (WithLp.ofLp v') ⬝ᵥ (L_star *ᵥ WithLp.ofLp v')).re =
          lam * (star (WithLp.ofLp v') ⬝ᵥ ((leviMatrix u y_star)⁻¹ *ᵥ WithLp.ofLp v')).re := by
        simp [L_star, Matrix.smul_mulVec, dotProduct_smul]
      rw [hq]
      refine ⟨?_, ?_⟩
      · calc (Lam / lam)⁻¹ * ‖v'‖ ^ 2 = lam * (Lam⁻¹ * ‖v'‖ ^ 2) := by
              field_simp [hlam.ne', hLam.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (hinv_q_star v').1 hlam.le
      · calc lam * _ ≤ lam * (lam⁻¹ * ‖v'‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hinv_q_star v').2 hlam.le
          _ = ‖v'‖ ^ 2 := by field_simp [hlam.ne']
    obtain ⟨β, hβ_b, hL_decomp⟩ := hdecomp L_star hL_herm hL_bounds
    -- Concavity inequality for any `y ∈ ball z (R / 16)`.
    have hconc (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ ball z (R / 16)) :
        c₁ * ∑ ν : Fin N, (M ν R - w ν y) ≤
          c₂ * ∑ ν : Fin N, (M ν R - w ν y_star) + 2 * lam * B₁ * R := by
      have hyR : y ∈ ball z R := ball_subset_ball (by linarith) hy
      have hHy := isHermitian_leviMatrix
        ((hu.contDiffAt (isOpen_ball.mem_nhds hyR)).of_le (by norm_num))
      obtain ⟨hpd_y, -, -, -, -⟩ := posDef_and_inv_bounds_of_loewner hlam hHy
        (fun v' ↦ (hbounds y hyR v').1) (fun v' ↦ (hbounds y hyR v').2)
      have hlog := log_det_sub_log_det_le_trace_inv_mul_sub hpd_star hpd_y
      rw [heq y hyR, heq y_star hy_star] at hlog
      have htr_eq : lam *
          (Matrix.trace ((leviMatrix u y_star)⁻¹ * (leviMatrix u y_star - leviMatrix u y))).re =
          ∑ ν : Fin N, β ν * (w ν y_star - w ν y) := by
        have h1 : (lam : ℂ) *
            Matrix.trace ((leviMatrix u y_star)⁻¹ * (leviMatrix u y_star - leviMatrix u y)) =
            Matrix.trace (L_star * (leviMatrix u y_star - leviMatrix u y)) := by
          simp [L_star]
        have h2 : Matrix.trace (L_star * (leviMatrix u y_star - leviMatrix u y)) =
            ∑ ν : Fin N, (β ν : ℂ) * (star (WithLp.ofLp (γ ν)) ⬝ᵥ
              ((leviMatrix u y_star - leviMatrix u y) *ᵥ WithLp.ofLp (γ ν))) := by
          rw [hL_decomp, Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        calc lam *
            (Matrix.trace ((leviMatrix u y_star)⁻¹ * (leviMatrix u y_star - leviMatrix u y))).re
            = ((lam : ℂ) * Matrix.trace
                ((leviMatrix u y_star)⁻¹ * (leviMatrix u y_star - leviMatrix u y))).re := by simp
          _ = (∑ ν : Fin N, (β ν : ℂ) * (star (WithLp.ofLp (γ ν)) ⬝ᵥ
                ((leviMatrix u y_star - leviMatrix u y) *ᵥ WithLp.ofLp (γ ν)))).re := by rw [h1, h2]
          _ = ∑ ν : Fin N, β ν * (w ν y_star - w ν y) := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun ν _ ↦ ?_
              simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
              congr 1; dsimp only [w]
              rw [leviForm_eq_dotProduct_leviMatrix u y_star, leviForm_eq_dotProduct_leviMatrix u y]
      have htr_neg :
          Matrix.trace ((leviMatrix u y_star)⁻¹ * (leviMatrix u y_star - leviMatrix u y)) =
          -Matrix.trace ((leviMatrix u y_star)⁻¹ * (leviMatrix u y - leviMatrix u y_star)) := by
        rw [← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]
      have hG_diff : G y_star - G y ≤ 2 * B₁ * R := by
        have hd : dist y_star y ≤ 2 * R := by
          calc dist y_star y ≤ dist y_star z + dist z y := dist_triangle _ _ _
            _ = dist y_star z + dist y z := by rw [dist_comm z y]
            _ ≤ R + R := add_le_add (mem_ball.mp hy_star).le (mem_ball.mp hyR).le
            _ = 2 * R := by ring
        calc G y_star - G y ≤ B₁ * dist y_star y := hG_lip y_star hy_star y hyR
          _ ≤ B₁ * (2 * R) := mul_le_mul_of_nonneg_left hd hB₁
          _ = 2 * B₁ * R := by ring
      have hβ_sum : ∑ ν : Fin N, β ν * (M ν R - w ν y) ≤
          ∑ ν : Fin N, β ν * (M ν R - w ν y_star) + 2 * lam * B₁ * R := by
        have h1 : ∑ ν : Fin N, β ν * (w ν y_star - w ν y) ≤ lam * (G y_star - G y) := by
          rw [← htr_eq, htr_neg, Complex.neg_re]; nlinarith
        have h2 : ∑ ν : Fin N, β ν * (M ν R - w ν y) - ∑ ν : Fin N, β ν * (M ν R - w ν y_star) =
            ∑ ν : Fin N, β ν * (w ν y_star - w ν y) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
        nlinarith [mul_le_mul_of_nonneg_left hG_diff hlam.le]
      have hlo_sum : c₁ * ∑ ν : Fin N, (M ν R - w ν y) ≤ ∑ ν : Fin N, β ν * (M ν R - w ν y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ν _ ↦
          mul_le_mul_of_nonneg_right (hβ_b ν).1 (sub_nonneg.mpr (hle_M ν hyR))
      have hhi_sum : ∑ ν : Fin N, β ν * (M ν R - w ν y_star) ≤
          c₂ * ∑ ν : Fin N, (M ν R - w ν y_star) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun ν _ ↦
          mul_le_mul_of_nonneg_right (hβ_b ν).2 (sub_nonneg.mpr (hle_M ν hy_star))
      linarith
    -- Bound `M μ R - m μ (R / 16)` for every `μ`, then sum over `μ`.
    set D : ℝ := ∑ ν : Fin N, (M ν R - M ν (R / 16))
    set E : ℝ := (N : ℝ) * c₂ * t * σ + 2 * lam * B₁ * R
    have hstar_sum :
        c₂ * ∑ ν : Fin N, (M ν R - w ν y_star) + 2 * lam * B₁ * R ≤ c₂ * t * D + E := by
      have h1 : ∑ ν : Fin N, (M ν R - w ν y_star) ≤ ∑ ν : Fin N, (t * s ν) :=
        Finset.sum_le_sum fun ν _ ↦ (hx_star_good ν).le
      have h2 : ∑ ν : Fin N, (t * s ν) = t * D + (N : ℝ) * t * σ := by
        simp only [s, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]; ring
      nlinarith
    have hμ_bound (μ : Fin N) : c₁ * (M μ R - m μ (R / 16)) ≤ c₂ * t * D + E := by
      have hle_y (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ ball z (R / 16)) :
          M μ R - (c₂ * t * D + E) / c₁ ≤ w μ y := by
        have h1 : c₁ * (M μ R - w μ y) ≤ c₁ * ∑ ν : Fin N, (M ν R - w ν y) :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (fun ν _ ↦ sub_nonneg.mpr (hle_M ν (ball_subset_ball (by linarith) hy)))
            (Finset.mem_univ μ))
            hc₁.le
        have h2 : c₁ * (M μ R - w μ y) ≤ c₂ * t * D + E := h1.trans ((hconc y hy).trans hstar_sum)
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc₁]; linarith
      have hinf : M μ R - (c₂ * t * D + E) / c₁ ≤ m μ (R / 16) :=
        le_csInf (hne_rho.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hle_y y hy)
      have := mul_le_mul_of_nonneg_left hinf hc₁.le
      rw [mul_sub, mul_div_cancel₀ _ hc₁.ne'] at this; linarith
    have hsum_μ : c₁ * (Ω (R / 16) + D) ≤ (N : ℝ) * c₂ * t * D + (N : ℝ) * E := by
      have h1 : ∑ μ : Fin N, (c₁ * (M μ R - m μ (R / 16))) ≤ ∑ _μ : Fin N, (c₂ * t * D + E) :=
        Finset.sum_le_sum fun μ _ ↦ hμ_bound μ
      have h2 : ∑ μ : Fin N, (M μ R - m μ (R / 16)) = Ω (R / 16) + D := by
        dsimp only [Ω, D]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      rw [← Finset.mul_sum, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h1
      linarith
    have hD_le : D ≤ Ω R - Ω (R / 16) := by
      have h1 : Ω (R / 16) + D ≤ Ω R := by
        dsimp only [Ω, D]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ν _ ↦ by linarith [hm_mono ν]
      linarith
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun ν _ ↦ sub_nonneg.mpr (hM_mono ν)
    have hc1D : 0 ≤ c₁ * D := mul_nonneg hc₁.le hD_nn
    have hND : (N : ℝ) * c₂ * t * D ≤ (N : ℝ) * c₂ * t * (Ω R - Ω (R / 16)) :=
      mul_le_mul_of_nonneg_left hD_le (by positivity)
    have hcomb : (c₁ + (N : ℝ) * c₂ * t) * Ω (R / 16) ≤ (N : ℝ) * c₂ * t * Ω R + (N : ℝ) * E := by
      linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hden_pos]
    nlinarith
  -- Send `δ → 0⁺`.
  refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
  set Kδ : ℝ := ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) * ((N : ℝ) * c₂ * t)
  have hKδ_pos : 0 < Kδ := by positivity
  have h := hstep_δ (ε₁ / Kδ) (div_pos hε₁ hKδ_pos)
  have hmul : ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) * ((N : ℝ) * c₂ * t * (ε₁ / Kδ)) = ε₁ := by
    dsimp only [Kδ]; rw [← mul_assoc, mul_div_cancel₀ _ hKδ_pos.ne']
  linarith [h, hmul]

/-- **Geometric oscillation iteration to Hölder continuity**: if a finite family of bounded
functions satisfies `Ω(z, R / 16) ≤ τ * Ω(z, R) + A * R` uniformly over balls `ball z R`
with `z ∈ closedBall z₀ R₀` and `0 < R ≤ R₀`, then every component is `α`-Hölder on
`closedBall z₀ R₀` for an exponent `α ∈ (0, 1)` depending only on `τ`. -/
private lemma holderOnWith_of_osc_decay {E : Type*} [PseudoMetricSpace E] {N : ℕ}
    {f : Fin N → E → ℝ} {z₀ : E} {R₀ τ A Ω_max : ℝ}
    (hR₀ : 0 < R₀) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hA : 0 ≤ A) (hΩm : 0 ≤ Ω_max)
    (hbdd : ∀ z ∈ closedBall z₀ R₀, ∀ R, 0 < R → R ≤ R₀ → ∀ ν,
      BddAbove (f ν '' ball z R) ∧ BddBelow (f ν '' ball z R))
    (hglobal : ∀ ν, ∀ x ∈ closedBall z₀ R₀, ∀ y ∈ closedBall z₀ R₀, dist (f ν x) (f ν y) ≤ Ω_max)
    (hmax : ∀ z ∈ closedBall z₀ R₀,
      ∑ ν : Fin N, (sSup (f ν '' ball z R₀) - sInf (f ν '' ball z R₀)) ≤ Ω_max)
    (hstep : ∀ z ∈ closedBall z₀ R₀, ∀ R, 0 < R → R ≤ R₀ →
      ∑ ν : Fin N, (sSup (f ν '' ball z (R / 16)) - sInf (f ν '' ball z (R / 16))) ≤
        τ * ∑ ν : Fin N, (sSup (f ν '' ball z R) - sInf (f ν '' ball z R)) + A * R) :
    let τ₁ : ℝ := (1 + max τ (2⁻¹ : ℝ)) / 2
    let α : ℝ≥0 := ⟨-Real.log τ₁ / Real.log 16,
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos
        (by dsimp [τ₁]; linarith [le_max_right τ (2⁻¹ : ℝ)])
        (by dsimp [τ₁]; linarith [max_lt hτ1 (by norm_num : (2⁻¹ : ℝ) < 1)])))
        (Real.log_nonneg (by norm_num))⟩
    ∀ ν : Fin N, HolderOnWith
      ((16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * (Ω_max + A * R₀ / (τ₁ - τ))).toNNReal
      α (f ν) (closedBall z₀ R₀) := by
  intro τ₁ α ν
  have hτ₁_lo : (3 / 4 : ℝ) ≤ τ₁ := by dsimp [τ₁]; linarith [le_max_right τ (2⁻¹ : ℝ)]
  have hτ₁_pos : 0 < τ₁ := by linarith
  have hτ₁_lt1 : τ₁ < 1 := by dsimp [τ₁]; linarith [max_lt hτ1 (by norm_num : (2⁻¹ : ℝ) < 1)]
  have hτ₁_gt : τ < τ₁ := by
    dsimp [τ₁]; linarith [le_max_left τ (2⁻¹ : ℝ), max_lt hτ1 (by norm_num : (2⁻¹ : ℝ) < 1)]
  have h16_pow : (16 : ℝ) ^ (-(α : ℝ)) = τ₁ := by
    have hlog16 : Real.log (16 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    change (16 : ℝ) ^ (-(-Real.log τ₁ / Real.log 16)) = τ₁
    rw [neg_div, neg_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16),
      mul_div_cancel₀ _ hlog16, Real.exp_log hτ₁_pos]
  set K_it : ℝ := A * R₀ / (τ₁ - τ)
  have hK_nn : 0 ≤ K_it := div_nonneg (mul_nonneg hA hR₀.le) (sub_pos.mpr hτ₁_gt).le
  set C_hol : ℝ := (16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * (Ω_max + K_it)
  have hC_nn : 0 ≤ C_hol := by positivity
  have hiter (z : E) (hz : z ∈ closedBall z₀ R₀) (m : ℕ) :
      ∑ μ : Fin N, (sSup (f μ '' ball z (R₀ / (16 : ℝ) ^ m)) -
          sInf (f μ '' ball z (R₀ / (16 : ℝ) ^ m))) ≤ τ₁ ^ m * (Ω_max + K_it) := by
    induction m with
    | zero =>
      simp only [pow_zero, div_one, one_mul]; exact (hmax z hz).trans (by linarith)
    | succ m ih =>
      have hRm_pos : 0 < R₀ / (16 : ℝ) ^ m := by positivity
      have hRm_le : R₀ / (16 : ℝ) ^ m ≤ R₀ :=
        div_le_self hR₀.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
      rw [show R₀ / (16 : ℝ) ^ (m + 1) = (R₀ / (16 : ℝ) ^ m) / 16 by rw [pow_succ, div_div]]
      have h1 := hstep z hz (R₀ / (16 : ℝ) ^ m) hRm_pos hRm_le
      have h16_le : ((16 : ℝ)⁻¹) ^ m ≤ τ₁ ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
      have hterm : A * (R₀ / (16 : ℝ) ^ m) ≤ A * R₀ * τ₁ ^ m := by
        calc A * (R₀ / (16 : ℝ) ^ m) = A * R₀ * ((16 : ℝ)⁻¹) ^ m := by rw [inv_pow]; ring
          _ ≤ A * R₀ * τ₁ ^ m := mul_le_mul_of_nonneg_left h16_le (mul_nonneg hA hR₀.le)
      have hKeq : τ * K_it + A * R₀ = τ₁ * K_it := by
        have hsub : τ₁ - τ ≠ 0 := (sub_pos.mpr hτ₁_gt).ne'
        calc τ * K_it + A * R₀
            = τ * (A * R₀ / (τ₁ - τ)) + A * R₀ * ((τ₁ - τ) / (τ₁ - τ)) := by
              rw [div_self hsub, mul_one]
          _ = τ₁ * (A * R₀ / (τ₁ - τ)) := by ring
      calc _ ≤ τ * ∑ μ : Fin N, (sSup (f μ '' ball z (R₀ / (16 : ℝ) ^ m)) -
              sInf (f μ '' ball z (R₀ / (16 : ℝ) ^ m))) + A * (R₀ / (16 : ℝ) ^ m) := h1
        _ ≤ τ * (τ₁ ^ m * (Ω_max + K_it)) + A * R₀ * τ₁ ^ m :=
            add_le_add (mul_le_mul_of_nonneg_left ih hτ0.le) hterm
        _ = τ₁ ^ m * (τ * Ω_max + (τ * K_it + A * R₀)) := by ring
        _ ≤ τ₁ ^ m * (τ₁ * Ω_max + τ₁ * K_it) := by
            rw [hKeq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg hτ₁_pos.le m)
        _ = τ₁ ^ (m + 1) * (Ω_max + K_it) := by rw [pow_succ]; ring
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hC_nn]
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
  · have hxy : dist x y = 0 := hd0.symm
    have hdiff_le (m : ℕ) : dist (f ν x) (f ν y) ≤ τ₁ ^ m * (Ω_max + K_it) := by
      have hRm_pos : 0 < R₀ / (16 : ℝ) ^ m := by positivity
      have hRm_le : R₀ / (16 : ℝ) ^ m ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
      have hbx := hbdd x hx (R₀ / (16 : ℝ) ^ m) hRm_pos hRm_le
      have hx_in : x ∈ ball x (R₀ / (16 : ℝ) ^ m) := mem_ball_self hRm_pos
      have hy_in : y ∈ ball x (R₀ / (16 : ℝ) ^ m) := by rw [mem_ball, dist_comm, hxy]; exact hRm_pos
      have hosc : dist (f ν x) (f ν y) ≤ sSup (f ν '' ball x (R₀ / (16 : ℝ) ^ m)) -
          sInf (f ν '' ball x (R₀ / (16 : ℝ) ^ m)) := by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [le_csSup (hbx ν).1 ⟨y, hy_in, rfl⟩, csInf_le (hbx ν).2 ⟨x, hx_in, rfl⟩],
          by linarith [le_csSup (hbx ν).1 ⟨x, hx_in, rfl⟩, csInf_le (hbx ν).2 ⟨y, hy_in, rfl⟩]⟩
      refine hosc.trans
        ((Finset.single_le_sum (fun μ _ ↦ ?_) (Finset.mem_univ ν)).trans (hiter x hx m))
      exact sub_nonneg.mpr
        ((csInf_le (hbx μ).2 ⟨x, hx_in, rfl⟩).trans (le_csSup (hbx μ).1 ⟨x, hx_in, rfl⟩))
    have htend : Filter.Tendsto (fun m : ℕ ↦ τ₁ ^ m * (Ω_max + K_it)) Filter.atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hτ₁_pos.le hτ₁_lt1).mul_const (Ω_max + K_it)
    have hle0 : dist (f ν x) (f ν y) ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hdiff_le)
    exact hle0.trans (by positivity)
  · by_cases hlt : dist x y < R₀
    · set m : ℕ := Nat.floor (Real.logb 16 (R₀ / dist x y))
      have hratio_gt1 : 1 < R₀ / dist x y := (one_lt_div hd_pos).mpr hlt
      have hlog_nn : 0 ≤ Real.logb 16 (R₀ / dist x y) :=
        Real.logb_nonneg (by norm_num) hratio_gt1.le
      have hm_le : (16 : ℝ) ^ m ≤ R₀ / dist x y := by
        rw [← Real.rpow_natCast]
        calc (16 : ℝ) ^ (m : ℝ) ≤ (16 : ℝ) ^ Real.logb 16 (R₀ / dist x y) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog_nn)
          _ = R₀ / dist x y := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have hm_gt : R₀ / dist x y < (16 : ℝ) ^ (m + 1) := by
        have h1 : Real.logb 16 (R₀ / dist x y) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
        calc R₀ / dist x y = (16 : ℝ) ^ Real.logb 16 (R₀ / dist x y) :=
              (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
          _ < (16 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
          _ = (16 : ℝ) ^ (m + 1) := by norm_cast
      have hy_in_prev : ∀ m' : ℕ, dist x y < R₀ / (16 : ℝ) ^ m' →
          dist (f ν x) (f ν y) ≤ τ₁ ^ m' * (Ω_max + K_it) := fun m' hdy ↦ by
        have hRm_pos : 0 < R₀ / (16 : ℝ) ^ m' := by positivity
        have hRm_le : R₀ / (16 : ℝ) ^ m' ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
        have hbx := hbdd x hx (R₀ / (16 : ℝ) ^ m') hRm_pos hRm_le
        have hx_in : x ∈ ball x (R₀ / (16 : ℝ) ^ m') := mem_ball_self hRm_pos
        have hy_in : y ∈ ball x (R₀ / (16 : ℝ) ^ m') := by rw [mem_ball, dist_comm]; exact hdy
        have hosc : dist (f ν x) (f ν y) ≤ sSup (f ν '' ball x (R₀ / (16 : ℝ) ^ m')) -
            sInf (f ν '' ball x (R₀ / (16 : ℝ) ^ m')) := by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [le_csSup (hbx ν).1 ⟨y, hy_in, rfl⟩,
              csInf_le (hbx ν).2 ⟨x, hx_in, rfl⟩],
            by linarith [le_csSup (hbx ν).1 ⟨x, hx_in, rfl⟩, csInf_le (hbx ν).2 ⟨y, hy_in, rfl⟩]⟩
        refine hosc.trans
          ((Finset.single_le_sum (fun μ _ ↦ ?_) (Finset.mem_univ ν)).trans (hiter x hx m'))
        exact sub_nonneg.mpr
          ((csInf_le (hbx μ).2 ⟨x, hx_in, rfl⟩).trans (le_csSup (hbx μ).1 ⟨x, hx_in, rfl⟩))
      have hpow_α (k : ℕ) : τ₁ ^ k = ((16 : ℝ) ^ k) ^ (-(α : ℝ)) := by
        rw [← h16_pow, ← Real.rpow_natCast ((16 : ℝ) ^ (-(α : ℝ))) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_natCast]
      rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
      · have hdy : dist x y < R₀ / (16 : ℝ) ^ m := by
          rw [lt_div_iff₀ (by positivity), mul_comm]; exact (lt_div_iff₀ hd_pos).mp hm_lt
        refine (hy_in_prev m hdy).trans ?_
        have h2 : τ₁ ^ m ≤ (16 : ℝ) ^ (α : ℝ) * (R₀ / dist x y) ^ (-(α : ℝ)) := by
          rw [hpow_α m]
          have hstep1 : ((16 : ℝ) ^ (m + 1)) ^ (-(α : ℝ)) ≤ (R₀ / dist x y) ^ (-(α : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt.le (neg_nonpos.mpr α.val_nonneg)
          have hstep2 : ((16 : ℝ) ^ (m + 1)) ^ (-(α : ℝ)) =
              (16 : ℝ) ^ (-(α : ℝ)) * ((16 : ℝ) ^ m) ^ (-(α : ℝ)) := by
            rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
          have h16_cancel : (16 : ℝ) ^ (α : ℝ) * (16 : ℝ) ^ (-(α : ℝ)) = 1 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16), add_neg_cancel, Real.rpow_zero]
          calc ((16 : ℝ) ^ m) ^ (-(α : ℝ)) =
                (16 : ℝ) ^ (α : ℝ) * ((16 : ℝ) ^ (-(α : ℝ)) * ((16 : ℝ) ^ m) ^ (-(α : ℝ))) := by
                  rw [← mul_assoc, h16_cancel, one_mul]
            _ = (16 : ℝ) ^ (α : ℝ) * ((16 : ℝ) ^ (m + 1)) ^ (-(α : ℝ)) := by rw [← hstep2]
            _ ≤ (16 : ℝ) ^ (α : ℝ) * (R₀ / dist x y) ^ (-(α : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep1 (by positivity)
        have hdiv_rpow : (R₀ / dist x y) ^ (-(α : ℝ)) = R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
          rw [Real.div_rpow hR₀.le hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, neg_neg]
        rw [hdiv_rpow] at h2
        calc τ₁ ^ m * (Ω_max + K_it) ≤
              ((16 : ℝ) ^ (α : ℝ) * (R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ))) * (Ω_max + K_it) :=
            mul_le_mul_of_nonneg_right h2 (add_nonneg hΩm hK_nn)
          _ = C_hol * dist x y ^ (α : ℝ) := by dsimp only [C_hol]; ring
      · have hm_pos : 1 ≤ m := by
          by_contra h0; push Not at h0
          rw [Nat.lt_one_iff.mp h0, pow_zero] at hm_eq; linarith [hratio_gt1]
        have hdy : dist x y < R₀ / (16 : ℝ) ^ (m - 1) := by
          rw [lt_div_iff₀ (by positivity), mul_comm, ← lt_div_iff₀ hd_pos, ← hm_eq]
          exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 16) (Nat.sub_lt hm_pos zero_lt_one)
        refine (hy_in_prev (m - 1) hdy).trans ?_
        have h2 : τ₁ ^ (m - 1) = (16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
          rw [hpow_α (m - 1)]
          have hpow_m : (16 : ℝ) ^ m = 16 * (16 : ℝ) ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
          have h1 : ((16 : ℝ) ^ (m - 1)) ^ (-(α : ℝ)) =
              (16 : ℝ) ^ (α : ℝ) * ((16 : ℝ) ^ m) ^ (-(α : ℝ)) := by
            rw [hpow_m, Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 16), add_neg_cancel, Real.rpow_zero, one_mul]
          rw [h1, hm_eq, Real.div_rpow hR₀.le hd_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hd_pos.le, neg_neg, mul_assoc]
        rw [h2]; dsimp only [C_hol]; ring_nf; exact le_rfl
    · push Not at hlt
      have h16_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ (α : ℝ) := Real.one_le_rpow (by norm_num) α.val_nonneg
      have hratio_ge1 : (1 : ℝ) ≤ R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [Real.rpow_neg hR₀.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hR₀ _)]
        exact Real.rpow_le_rpow hR₀.le hlt α.val_nonneg
      have hfac_ge1 : (1 : ℝ) ≤ (16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le h16_ge1 hratio_ge1
      calc dist (f ν x) (f ν y) ≤ Ω_max := hglobal ν x hx y hy
        _ ≤ Ω_max + K_it := by linarith
        _ = 1 * (Ω_max + K_it) := (one_mul _).symm
        _ ≤ ((16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) * (Ω_max + K_it) :=
            mul_le_mul_of_nonneg_right hfac_ge1 (add_nonneg hΩm hK_nn)
        _ = C_hol * dist x y ^ (α : ℝ) := by dsimp only [C_hol]; ring

/-- `L²` norm bound on `iteratedFDeriv ℝ 2 v` over `ball x₀ (r / 2)` from a pointwise bound `C₂`
on `ball x₀ r` in dimension `2 * n`. -/
private lemma eLpNorm_two_iteratedFDeriv_le
    {n : ℕ} (hn : 0 < n) {r C₂ : ℝ} (hr : 0 < r) (hC₂ : 0 ≤ C₂)
    {x₀ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))}
    {v : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) → ℝ}
    (hv : ContDiffOn ℝ 2 v (ball x₀ r))
    (hD2 : ∀ x ∈ ball x₀ (r / 2), ‖iteratedFDeriv ℝ 2 v x‖ ≤ C₂) :
    (eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (ball x₀ (r / 2)))).toReal ≤ C₂ * r ^ n := by
  have hdim_eq : (2 * n - 1) + 1 = 2 * n := Nat.sub_add_cancel (by omega)
  have hvol_le : volume (ball x₀ (r / 2)) ≤ ENNReal.ofReal (r ^ (2 * n)) := by
    let box : Set (Fin ((2 * n - 1) + 1) → ℝ) :=
      Set.pi Set.univ fun i ↦ Icc (x₀.ofLp i - r / 2) (x₀.ofLp i + r / 2)
    have hsub : ball x₀ (r / 2) ⊆ WithLp.ofLp ⁻¹' box := fun x hx i _ ↦ by
      have h1 : |x.ofLp i - x₀.ofLp i| ≤ dist x x₀ := by
        simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - x₀) i
      have h2 := (h1.trans_lt (mem_ball.mp hx)).le
      rw [abs_le] at h2; exact ⟨by linarith, by linarith⟩
    calc volume (ball x₀ (r / 2)) ≤ volume (WithLp.ofLp ⁻¹' box) := measure_mono hsub
      _ = volume box := (PiLp.volume_preserving_ofLp _).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
      _ = ∏ _ : Fin ((2 * n - 1) + 1), ENNReal.ofReal r := by
          change Measure.pi (fun _ : Fin ((2 * n - 1) + 1) ↦ (volume : Measure ℝ))
            (Set.univ.pi fun i ↦ Icc (x₀.ofLp i - r / 2) (x₀.ofLp i + r / 2)) = _
          rw [Measure.pi_pi]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (r ^ (2 * n)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdim_eq,
            ← ENNReal.ofReal_pow hr.le]
  have hae : ∀ᵐ x ∂(volume.restrict (ball x₀ (r / 2))), ‖iteratedFDeriv ℝ 2 v x‖ ≤ C₂ := by
    filter_upwards [self_mem_ae_restrict isOpen_ball.measurableSet] with x hx
    exact hD2 x hx
  have hcont : ContinuousOn (iteratedFDeriv ℝ 2 v) (ball x₀ (r / 2)) := fun x hx ↦
    ((hv.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by linarith) hx))).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ 2 v)
      (volume.restrict (ball x₀ (r / 2))) :=
    hcont.aestronglyMeasurable isOpen_ball.measurableSet
  have hlp : eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (ball x₀ (r / 2))) ≤
      ENNReal.ofReal C₂ * (volume (ball x₀ (r / 2))) ^ (2 : ℝ)⁻¹ := by
    calc eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (ball x₀ (r / 2)))
        ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) ↦ C₂) 2
            (volume.restrict (ball x₀ (r / 2))) :=
          eLpNorm_mono_ae_real hmeas hae
      _ = ENNReal.ofReal C₂ * (volume (ball x₀ (r / 2))) ^ (2 : ℝ)⁻¹ := by
          rw [eLpNorm_const' C₂ (by norm_num) (by norm_num), Measure.restrict_apply_univ,
            Real.eNorm_eq_ofReal hC₂, show (1 / (2 : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ by norm_num]
  have hpow : (volume (ball x₀ (r / 2))) ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (r ^ n) := by
    calc (volume (ball x₀ (r / 2))) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (r ^ (2 * n))) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hvol_le (by positivity)
      _ = ENNReal.ofReal ((r ^ (2 * n)) ^ (2 : ℝ)⁻¹) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (r ^ n) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
          push_cast; rw [show (2 : ℝ) * (n : ℝ) * 2⁻¹ = (n : ℝ) by ring, Real.rpow_natCast]
  have hlp2 : eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (ball x₀ (r / 2))) ≤
      ENNReal.ofReal (C₂ * r ^ n) := by
    calc _ ≤ ENNReal.ofReal C₂ * (volume (ball x₀ (r / 2))) ^ (2 : ℝ)⁻¹ := hlp
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (r ^ n) := mul_le_mul' le_rfl hpow
      _ = ENNReal.ofReal (C₂ * r ^ n) := (ENNReal.ofReal_mul hC₂).symm
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlp2

/-- Index equivalence `Fin ((2 * n - 1) + 1) ≃ Fin n × Fin 2` for `0 < n`. -/
private def realCoordIdxEquiv {n : ℕ} (hn : 0 < n) : Fin ((2 * n - 1) + 1) ≃ Fin n × Fin 2 :=
  Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod]; omega)

/-- Real linear isometry between `ℝ^{2n}` (indexed by `Fin ((2 * n - 1) + 1)`) and `ℂ^n`. -/
private def realCoordEquivFin {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometryEquiv.trans
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ (realCoordIdxEquiv hn).symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ realCoordIdxEquiv hn)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext p; simp
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (realCoordIdxEquiv hn).symm _ _ fun _ ↦ rfl }
    (realCoordEquiv n)

/-- Pullback of `Δ` by `realCoordEquivFin` equals `4 * ∑ j, Re (leviForm u _ eⱼ eⱼ)`. -/
private lemma laplacian_comp_realCoordEquivFin {n : ℕ} (hn : 0 < n)
    (u : EuclideanSpace ℂ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) :
    Δ (u ∘ realCoordEquivFin hn) x = 4 * ∑ j : Fin n,
      (leviForm u (realCoordEquivFin hn x)
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re := by
  let Ψ := realCoordEquivFin hn
  have h1 := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ Ψ)
    (EuclideanSpace.basisFun (Fin ((2 * n - 1) + 1)) ℝ)) x
  rw [h1]
  have hcomp_i (i : Fin ((2 * n - 1) + 1)) :
      iteratedFDeriv ℝ 2 (u ∘ Ψ) x
        ![EuclideanSpace.basisFun _ ℝ i, EuclideanSpace.basisFun _ ℝ i] =
        fderiv ℝ (fderiv ℝ u) (Ψ x) (Ψ (EuclideanSpace.basisFun _ ℝ i))
          (Ψ (EuclideanSpace.basisFun _ ℝ i)) := by
    have hcomp := Ψ.toContinuousLinearEquiv.iteratedFDeriv_comp_right u x 2
    change iteratedFDeriv ℝ 2 (u ∘ Ψ.toContinuousLinearEquiv) x
      ![EuclideanSpace.basisFun _ ℝ i, EuclideanSpace.basisFun _ ℝ i] = _
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
    rfl
  simp_rw [hcomp_i]
  have hbasis_e (i : Fin ((2 * n - 1) + 1)) :
      Ψ (EuclideanSpace.basisFun _ ℝ i) =
        realCoordEquiv n (EuclideanSpace.single (realCoordIdxEquiv hn i) (1 : ℝ)) := by
    change realCoordEquiv n _ = _
    congr 1; ext p
    change (EuclideanSpace.basisFun _ ℝ i).ofLp ((realCoordIdxEquiv hn).symm p) = _
    rw [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, PiLp.ofLp_single,
      Pi.single_apply, Pi.single_apply]
    simp only [(realCoordIdxEquiv hn).symm_apply_eq]
  simp_rw [hbasis_e]
  rw [Fintype.sum_equiv (realCoordIdxEquiv hn) _ (fun p ↦ fderiv ℝ (fderiv ℝ u) (Ψ x)
      (realCoordEquiv n (EuclideanSpace.single p 1))
      (realCoordEquiv n (EuclideanSpace.single p 1)))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two, realCoordEquiv_single_zero, realCoordEquiv_single_one, re_leviForm_apply]
  ring

/-- Step 2 of complex Evans–Krylov: Hölder continuity of `Δ (u ∘ Ψ)` from Hölder continuity of
the pure coordinate Levi derivatives on `closedBall z₀ (r / 2)`. -/
private lemma holderOnWith_laplacian_comp_isometry
    {n : ℕ} {α : ℝ≥0} {r K_w : ℝ} (hKw_nn : 0 ≤ K_w)
    (Ψ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n))
    {z₀ : EuclideanSpace ℂ (Fin n)} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hlap : ∀ x, Δ (u ∘ Ψ) x = 4 * ∑ j : Fin n,
      (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
    (hw_coord : ∀ j : Fin n, HolderOnWith K_w.toNNReal α
      (fun y ↦ (leviForm u y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
      (closedBall z₀ (r / 2))) :
    HolderOnWith (4 * (n : ℝ) * K_w).toNNReal α (Δ (u ∘ Ψ)) (ball (Ψ.symm z₀) (r / 2)) := by
  set x₀ := Ψ.symm z₀
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [hlap x, hlap y]
  have hxc : Ψ x ∈ closedBall z₀ (r / 2) := by
    rw [mem_closedBall]; have hx' := (mem_ball.mp hx).le
    rwa [← Ψ.dist_map, Ψ.apply_symm_apply] at hx'
  have hyc : Ψ y ∈ closedBall z₀ (r / 2) := by
    rw [mem_closedBall]; have hy' := (mem_ball.mp hy).le
    rwa [← Ψ.dist_map, Ψ.apply_symm_apply] at hy'
  have hsum_dist : dist
      (4 * ∑ j : Fin n,
        (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
      (4 * ∑ j : Fin n,
        (leviForm u (Ψ y) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re) ≤
      4 * ∑ j : Fin n, dist
        (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re
        (leviForm u (Ψ y) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      ← Finset.sum_sub_distrib]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ (Real.dist_eq _ _).symm))
      (by norm_num)
  have hterm : ∑ j : Fin n, dist
      (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re
      (leviForm u (Ψ y) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re ≤
      (n : ℝ) * (K_w * dist x y ^ (α : ℝ)) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hd := (hw_coord j).dist_le hxc hyc
    rwa [Ψ.dist_map, Real.coe_toNNReal _ hKw_nn] at hd
  rw [Real.coe_toNNReal _ (by positivity)]
  calc _ ≤ 4 * ∑ j : Fin n, dist
          (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re
          (leviForm u (Ψ y) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re :=
        hsum_dist
    _ ≤ 4 * ((n : ℝ) * (K_w * dist x y ^ (α : ℝ))) :=
        mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ = 4 * (n : ℝ) * K_w * dist x y ^ (α : ℝ) := by ring

/-- Precomposition with a real linear isometry equivalence does not increase the norm of
`iteratedFDeriv ℝ 2`. -/
private lemma norm_iteratedFDeriv_comp_isometry_le
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : G ≃ₗᵢ[ℝ] E) (u : E → ℝ) (x : G) :
    ‖iteratedFDeriv ℝ 2 (u ∘ Ψ) x‖ ≤ ‖iteratedFDeriv ℝ 2 u (Ψ x)‖ := by
  have hnorm : ‖Ψ.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        Ψ.norm_map, one_mul]
  have h1 := Ψ.toContinuousLinearEquiv.norm_iteratedFDeriv_comp_right_le u x 2
  have hcoe : (u ∘ Ψ.toContinuousLinearEquiv) = u ∘ Ψ :=
    congrArg (u ∘ ·) (LinearIsometryEquiv.coe_toContinuousLinearEquiv Ψ)
  rw [hcoe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h1
  have hpow : ‖Ψ.toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hnorm
  calc ‖iteratedFDeriv ℝ 2 (u ∘ Ψ) x‖
      ≤ ‖Ψ.toContinuousLinearEquiv.toContinuousLinearMap‖ ^ 2 * ‖iteratedFDeriv ℝ 2 u (Ψ x)‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ 2 u (Ψ x)‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ 2 u (Ψ x)‖ := one_mul _

/-- Transferring a `HolderOnWith` bound on `iteratedFDeriv ℝ 2 (u ∘ Ψ)` along a real linear
isometry equivalence `Ψ : G ≃ₗᵢ[ℝ] E`. -/
private lemma holderOnWith_iteratedFDeriv_of_isometry
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : G ≃ₗᵢ[ℝ] E) {u : E → ℝ} {z₀ : E} {r : ℝ} {C α : ℝ≥0}
    (h : HolderOnWith C α (iteratedFDeriv ℝ 2 (u ∘ Ψ)) (closedBall (Ψ.symm z₀) r)) :
    HolderOnWith C α (iteratedFDeriv ℝ 2 u) (closedBall z₀ r) := by
  have hΨ_norm : ‖(Ψ.toContinuousLinearEquiv.symm : E →L[ℝ] G)‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖Ψ.symm v‖ ≤ 1 * ‖v‖; rw [Ψ.symm.norm_map, one_mul]
  have hpre : (Ψ.toContinuousLinearEquiv : G → E) ⁻¹' closedBall z₀ r =
      closedBall (Ψ.symm z₀) r := by
    ext x; simp only [mem_preimage, mem_closedBall,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ← Ψ.dist_map, Ψ.apply_symm_apply]
  have hcoe : (u ∘ Ψ.toContinuousLinearEquiv) = u ∘ Ψ :=
    congrArg (u ∘ ·) (LinearIsometryEquiv.coe_toContinuousLinearEquiv Ψ)
  have hu_hol := Ψ.toContinuousLinearEquiv.holderOnWith_iteratedFDeriv_of_comp_right
    (s := closedBall z₀ r) (f := u) (i := 2) (by rw [hpre, hcoe]; exact h)
  refine hu_hol.mono_const ?_
  calc C * ‖(Ψ.toContinuousLinearEquiv.symm : E →L[ℝ] G)‖₊ ^ 2 *
        ‖(Ψ.toContinuousLinearEquiv.symm : E →L[ℝ] G)‖₊ ^ (α : ℝ)
      ≤ C * 1 ^ 2 * 1 ^ (α : ℝ) := by gcongr
    _ = C := by simp

/-- **Step 2–3 of complex Evans–Krylov**: given an abstract real isometry `Ψ : ℝ^{2n} ≃ₗᵢ[ℝ] ℂ^n`
pulling back `Δ` to `4 * ∑ j, Re (leviForm u _ eⱼ eⱼ)`, if each coordinate pure Levi derivative is
`K_w`-`α`-Hölder on `closedBall z₀ (r / 2)` and `‖iteratedFDeriv ℝ 2 u y‖ ≤ C₂` on `ball z₀ r`,
then `iteratedFDeriv ℝ 2 u` is `α`-Hölder on `closedBall z₀ (r / 4)`. -/
private lemma holderOnWith_iteratedFDeriv_two_of_pureLevi
    {n : ℕ} (hn : 0 < n) {α : ℝ≥0} {C_sch r K_w C₂ : ℝ}
    (hC_sch : 0 ≤ C_sch) (hr : 0 < r) (hKw_nn : 0 ≤ K_w) (hC₂ : 0 ≤ C₂)
    (Ψ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n))
    (hSchauder : ∀ {U S : Set (EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)))}
      {v : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) → ℝ} {K : ℝ≥0} {R : ℝ},
      IsOpen U → ContDiffOn ℝ 2 v U → Bornology.IsBounded S → 0 < R →
      cthickening R S ⊆ U → HolderOnWith K α (Δ v) (thickening R S) →
      HolderOnWith
        (C_sch * ((K : ℝ) + R ^ (-((((2 * n - 1 : ℕ) : ℝ) + 1) / 2 + (α : ℝ))) *
          (eLpNorm (iteratedFDeriv ℝ 2 v) 2 (volume.restrict (thickening R S))).toReal)).toNNReal
        α (iteratedFDeriv ℝ 2 v) S)
    {z₀ : EuclideanSpace ℂ (Fin n)} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hlap : ∀ x, Δ (u ∘ Ψ) x = 4 * ∑ j : Fin n,
      (leviForm u (Ψ x) (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
    (hu : ContDiffOn ℝ 2 u (ball z₀ r))
    (hD2 : ∀ y ∈ ball z₀ r, ‖iteratedFDeriv ℝ 2 u y‖ ≤ C₂)
    (hw_coord : ∀ j : Fin n, HolderOnWith K_w.toNNReal α
      (fun y ↦ (leviForm u y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
      (closedBall z₀ (r / 2))) :
    HolderOnWith
      (C_sch * (((4 * (n : ℝ) * K_w).toNNReal : ℝ) +
        (r / 4) ^ (-((((2 * n - 1 : ℕ) : ℝ) + 1) / 2 + (α : ℝ))) * (C₂ * r ^ n))).toNNReal
      α (iteratedFDeriv ℝ 2 u) (closedBall z₀ (r / 4)) := by
  set x₀ := Ψ.symm z₀
  set K_lap : ℝ≥0 := (4 * (n : ℝ) * K_w).toNNReal
  set C_final : ℝ≥0 := (C_sch * ((K_lap : ℝ) +
    (r / 4) ^ (-((((2 * n - 1 : ℕ) : ℝ) + 1) / 2 + (α : ℝ))) * (C₂ * r ^ n))).toNNReal
  have hΨ_ball {s : ℝ} {x : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))} (hx : x ∈ ball x₀ s) :
      Ψ x ∈ ball z₀ s := by
    rw [mem_ball] at hx ⊢
    rwa [← Ψ.dist_map, Ψ.apply_symm_apply] at hx
  have hthick : thickening (r / 4) (closedBall x₀ (r / 4)) = ball x₀ (r / 2) := by
    rw [thickening_closedBall (by positivity) (by positivity)]; congr 1; ring
  have hcthick : cthickening (r / 4) (closedBall x₀ (r / 4)) = closedBall x₀ (r / 2) := by
    rw [cthickening_closedBall (by positivity) (by positivity)]; congr 1; ring
  have hlap_hol : HolderOnWith K_lap α (Δ (u ∘ Ψ))
      (thickening (r / 4) (closedBall x₀ (r / 4))) := by
    rw [hthick]; exact holderOnWith_laplacian_comp_isometry hKw_nn Ψ hlap hw_coord
  have huΨ_cd : ContDiffOn ℝ 2 (u ∘ Ψ) (ball x₀ r) :=
    hu.comp Ψ.contDiff.contDiffOn (fun x hx ↦ hΨ_ball hx)
  have hL2_le : (eLpNorm (iteratedFDeriv ℝ 2 (u ∘ Ψ)) 2
      (volume.restrict (thickening (r / 4) (closedBall x₀ (r / 4))))).toReal ≤ C₂ * r ^ n := by
    rw [hthick]
    refine eLpNorm_two_iteratedFDeriv_le hn hr hC₂ huΨ_cd fun x hx ↦
      (norm_iteratedFDeriv_comp_isometry_le Ψ u x).trans
        (hD2 (Ψ x) (hΨ_ball (ball_subset_ball (by linarith) hx)))
  have hsch := hSchauder isOpen_ball huΨ_cd isBounded_closedBall (by positivity : 0 < r / 4)
    (by rw [hcthick]; exact closedBall_subset_ball (by linarith)) hlap_hol
  have hsch_mono : HolderOnWith C_final α (iteratedFDeriv ℝ 2 (u ∘ Ψ))
      (closedBall x₀ (r / 4)) := by
    refine hsch.mono_const (Real.toNNReal_le_toNNReal ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL2_le (Real.rpow_nonneg (by positivity) _)))
      hC_sch
  exact holderOnWith_iteratedFDeriv_of_isometry Ψ hsch_mono

/-- **Step 1 of complex Evans–Krylov**: coordinate pure Levi derivatives
`y ↦ Re (leviForm u y eⱼ eⱼ)` are `α`-Hölder on `closedBall z₀ (r / 2)` with a constant `K_w ≥ 0`
depending only on `n, lam, Lam, r, B₁, B₂` (independent of any `C⁰` or `C²` norm of `u`). -/
private lemma complexEvansKrylov_pureLevi_holder
    {n : ℕ} (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ {r B₁ B₂ : ℝ}, 0 < r → 0 ≤ B₁ → 0 ≤ B₂ →
        ∃ K_w : ℝ, 0 ≤ K_w ∧
          ∀ {z₀ : EuclideanSpace ℂ (Fin n)} {u G : EuclideanSpace ℂ (Fin n) → ℝ},
            ContDiffOn ℝ 4 u (ball z₀ r) → ContDiffOn ℝ 2 G (ball z₀ r) →
            (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n),
              lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
              (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) →
            (∀ y ∈ ball z₀ r, Real.log (leviMatrix u y).det.re = G y) →
            (∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, G x - G y ≤ B₁ * dist x y) →
            (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
              -(leviForm G y v v).re ≤ B₂) →
            ∀ j : Fin n, HolderOnWith K_w.toNNReal α
              (fun y ↦ (leviForm u y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)).re)
              (closedBall z₀ (r / 2)) := by
  classical
  have hLam : 0 < Lam := hlam.trans_le hlamLam
  have hκ : 1 ≤ Lam / lam := (one_le_div hlam).mpr hlamLam
  obtain ⟨N, γ, c₁, c₂, hN, hc₁, hc₁₂, hγ_norm, hγ_std, hdecomp⟩ :=
    exists_finite_rankOne_decomp hn hκ
  let _ : Nonempty (Fin n × Fin 2) := ⟨(⟨0, hn⟩, 0)⟩
  obtain ⟨C_ks, ε, ε₀, hC_ks, hε, hε₀, hKS⟩ :=
    PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := Fin n × Fin 2)
      (κ := Lam / lam) (by positivity)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set t : ℝ := max 1 ((2 * (N : ℝ) * C_ks) ^ (ε⁻¹))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set τ : ℝ := (N : ℝ) * c₂ * t / (c₁ + (N : ℝ) * c₂ * t)
  have hden : 0 < c₁ + (N : ℝ) * c₂ * t := by positivity
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := (div_lt_one hden).mpr (by linarith)
  set τ₁ : ℝ := (1 + max τ (2⁻¹ : ℝ)) / 2
  have hτ₁_lo : (3 / 4 : ℝ) ≤ τ₁ := by dsimp [τ₁]; linarith [le_max_right τ (2⁻¹ : ℝ)]
  have hτ₁_pos : 0 < τ₁ := by linarith
  have hτ₁_lt1 : τ₁ < 1 := by dsimp [τ₁]; linarith [max_lt hτ1 (by norm_num : (2⁻¹ : ℝ) < 1)]
  have hτ₁_gt : τ < τ₁ := by
    dsimp [τ₁]; linarith [le_max_left τ (2⁻¹ : ℝ), max_lt hτ1 (by norm_num : (2⁻¹ : ℝ) < 1)]
  have hlog16 : 0 < Real.log (16 : ℝ) := Real.log_pos (by norm_num)
  let α : ℝ≥0 := ⟨-Real.log τ₁ / Real.log 16,
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hτ₁_pos.le hτ₁_lt1.le)) hlog16.le⟩
  have hα_pos : 0 < α := by
    rw [← NNReal.coe_lt_coe]; change 0 < -Real.log τ₁ / Real.log 16
    exact div_pos (neg_pos.mpr (Real.log_neg hτ₁_pos hτ₁_lt1)) hlog16
  have hα_lt1 : α < 1 := by
    rw [← NNReal.coe_lt_coe]; change -Real.log τ₁ / Real.log 16 < 1
    rw [div_lt_one hlog16, neg_lt]
    calc -Real.log 16 = Real.log (16⁻¹ : ℝ) := (Real.log_inv 16).symm
      _ < Real.log τ₁ := Real.log_lt_log (by norm_num) (by linarith)
  refine ⟨α, hα_pos, hα_lt1, fun {r B₁ B₂} hr hB₁ hB₂ ↦ ?_⟩
  set R₀ : ℝ := r / 2
  have hR₀ : 0 < R₀ := half_pos hr
  set Ω_max : ℝ := (N : ℝ) * (Lam - lam)
  have hΩm : 0 ≤ Ω_max := mul_nonneg hNR.le (sub_nonneg.mpr hlamLam)
  set A : ℝ := ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) *
    ((N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) * R₀ + 2 * lam * B₁)
  have hA : 0 ≤ A := by positivity
  set K_w : ℝ := (16 : ℝ) ^ (α : ℝ) * R₀ ^ (-(α : ℝ)) * (Ω_max + A * R₀ / (τ₁ - τ))
  have hKw_nn : 0 ≤ K_w := by positivity
  refine ⟨K_w, hKw_nn, fun {z₀ u G} hu hG hbounds heq hG_lip hG_levi ↦ ?_⟩
  let w : Fin N → EuclideanSpace ℂ (Fin n) → ℝ := fun ν y ↦ (leviForm u y (γ ν) (γ ν)).re
  have hw_Icc (ν : Fin N) {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball z₀ r) :
      lam ≤ w ν y ∧ w ν y ≤ Lam := by
    have h1 := hbounds y hy (γ ν); rw [hγ_norm ν, one_pow, mul_one, mul_one] at h1
    have h2 : w ν y = (star (WithLp.ofLp (γ ν)) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp (γ ν))).re := by
      dsimp only [w]; rw [leviForm_eq_dotProduct_leviMatrix u y (γ ν) (γ ν)]
    rwa [h2]
  have hball_sub {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ closedBall z₀ R₀)
      {R : ℝ} (hR : R ≤ R₀) : ball z R ⊆ ball z₀ r := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; rw [mem_closedBall] at hz
    calc dist y z₀ ≤ dist y z + dist z z₀ := dist_triangle y z z₀
      _ < R + R₀ := add_lt_add_of_lt_of_le hy hz
      _ ≤ r := by dsimp only [R₀] at hR ⊢; linarith
  have hw_hol (ν : Fin N) : HolderOnWith K_w.toNNReal α (w ν) (closedBall z₀ R₀) := by
    refine holderOnWith_of_osc_decay (f := w) (z₀ := z₀) (R₀ := R₀) (τ := τ) (A := A)
      (Ω_max := Ω_max) hR₀ hτ0 hτ1 hA hΩm
      (fun z hz R _ hR μ ↦ ⟨⟨Lam,
          by rintro _ ⟨y, hy, rfl⟩; exact (hw_Icc μ (hball_sub hz hR hy)).2⟩,
        ⟨lam, by rintro _ ⟨y, hy, rfl⟩; exact (hw_Icc μ (hball_sub hz hR hy)).1⟩⟩)
      (fun μ x hx y hy ↦ by
        have hx' := hw_Icc μ (closedBall_subset_ball (by dsimp only [R₀]; linarith) hx)
        have hy' := hw_Icc μ (closedBall_subset_ball (by dsimp only [R₀]; linarith) hy)
        have h1 : dist (w μ x) (w μ y) ≤ Lam - lam := by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith
        have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact h1.trans (by dsimp only [Ω_max]; nlinarith))
      (fun z hz ↦ by
        have hne : (ball z R₀).Nonempty := ⟨z, mem_ball_self hR₀⟩
        refine (Finset.sum_le_sum fun μ _ ↦ ?_).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hsup : sSup (w μ '' ball z R₀) ≤ Lam :=
          csSup_le (hne.image _)
            (by rintro _ ⟨y, hy, rfl⟩; exact (hw_Icc μ (hball_sub hz le_rfl hy)).2)
        have hinf : lam ≤ sInf (w μ '' ball z R₀) :=
          le_csInf (hne.image _)
            (by rintro _ ⟨y, hy, rfl⟩; exact (hw_Icc μ (hball_sub hz le_rfl hy)).1)
        linarith)
      (fun z hz R hRpos hRle ↦ by
        have hsub := hball_sub hz hRle
        have hstep := complexEvansKrylov_osc_step hn hN hlam hlamLam hc₁ hc₁₂ hC_ks hε hε₀ hB₁ hB₂
          hRpos hγ_norm hdecomp hKS (hu.mono hsub) (hG.mono hsub)
          (fun y hy ↦ hbounds y (hsub hy)) (fun y hy ↦ heq y (hsub hy))
          (fun x hx y hy ↦ hG_lip x (hsub hx) y (hsub hy))
          (fun y hy μ ↦ hG_levi y (hsub hy) (γ μ) (hγ_norm μ))
        dsimp only at hstep
        refine hstep.trans ?_
        have hRsq : R ^ 2 ≤ R₀ * R := by nlinarith
        have hA_ge : ((N : ℝ) / (c₁ + (N : ℝ) * c₂ * t)) *
            ((N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) * R ^ 2 + 2 * lam * B₁ * R) ≤ A * R := by
          dsimp only [A]
          have h1 : (N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) * R ^ 2 + 2 * lam * B₁ * R ≤
              ((N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) * R₀ + 2 * lam * B₁) * R := by
            nlinarith [show 0 ≤ (N : ℝ) * c₂ * t * (4 * Lam * B₂ / ε₀) by positivity]
          have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hNR.le hden.le)
          linarith
        linarith) ν
  choose νOf hνOf using hγ_std
  intro j
  simpa only [w, hνOf j] using hw_hol (νOf j)

/-- **Euclidean Complex Evans–Krylov `C^{2,α}` interior a priori estimate**:
for any complex dimension `n ≥ 1` and ellipticity constants `0 < lam ≤ Lam`, there exists a Hölder
exponent `α ∈ (0, 1)` depending only on `n`, `lam`, and `Lam`, and for every radius `r > 0` and
data bounds `B₁, B₂, C₂ ≥ 0`, there exists a constant `C : ℝ≥0` (depending only on
`n, lam, Lam, r, B₁, B₂, C₂`) such that any `C⁴` solution `u` of the complex Monge–Ampère
equation `log (det (leviMatrix u y)).re = G y` on `ball z₀ r` satisfying uniform ellipticity
`lam * ‖v‖² ≤ Re (v* (leviMatrix u y) v) ≤ Lam * ‖v‖²`, `‖iteratedFDeriv ℝ 2 u y‖ ≤ C₂`,
and `G` of class `C²` with `G x - G y ≤ B₁ * dist x y` and `-(leviForm G y v v).re ≤ B₂` for
unit `v`, has `α`-Hölder second derivative `iteratedFDeriv ℝ 2 u` on `closedBall z₀ (r / 4)`
with Hölder constant `C`. -/
theorem complexEvansKrylov_holderOnWith_iteratedFDeriv_two
    {n : ℕ} (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ {r B₁ B₂ C₂ : ℝ}, 0 < r → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ C₂ →
        ∃ C : ℝ≥0, ∀ {z₀ : EuclideanSpace ℂ (Fin n)} {u G : EuclideanSpace ℂ (Fin n) → ℝ},
          ContDiffOn ℝ 4 u (ball z₀ r) → ContDiffOn ℝ 2 G (ball z₀ r) →
          (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n),
            lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
            (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) →
          (∀ y ∈ ball z₀ r, Real.log (leviMatrix u y).det.re = G y) →
          (∀ y ∈ ball z₀ r, ‖iteratedFDeriv ℝ 2 u y‖ ≤ C₂) →
          (∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, G x - G y ≤ B₁ * dist x y) →
          (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 → -(leviForm G y v v).re ≤ B₂) →
          HolderOnWith C α (iteratedFDeriv ℝ 2 u) (closedBall z₀ (r / 4)) := by
  obtain ⟨α, hα_pos, hα_lt1, hPure⟩ := complexEvansKrylov_pureLevi_holder hn hlam hlamLam
  obtain ⟨C_sch, hC_sch, hSchauder⟩ :=
    PDE.exists_holderOnWith_iteratedFDeriv_two_of_laplacian (n := 2 * n - 1) hα_pos hα_lt1
  refine ⟨α, hα_pos, hα_lt1, fun {r B₁ B₂ C₂} hr hB₁ hB₂ hC₂ ↦ ?_⟩
  obtain ⟨K_w, hKw_nn, hKw⟩ := hPure hr hB₁ hB₂
  refine ⟨(C_sch * (((4 * (n : ℝ) * K_w).toNNReal : ℝ) +
    (r / 4) ^ (-((((2 * n - 1 : ℕ) : ℝ) + 1) / 2 + (α : ℝ))) * (C₂ * r ^ n))).toNNReal,
    fun {z₀ u G} hu hG hbounds heq hD2 hG_lip hG_levi ↦ ?_⟩
  exact holderOnWith_iteratedFDeriv_two_of_pureLevi hn hC_sch hr hKw_nn hC₂
    (realCoordEquivFin hn) (fun hU hv hS hR hc hΔ ↦ hSchauder hU hv hS hR hc hΔ)
    (laplacian_comp_realCoordEquivFin hn u) (hu.of_le (by norm_num)) hD2
    (hKw hu hG hbounds heq hG_lip hG_levi)

/-- **`C⁰`-only Euclidean Complex Evans–Krylov `C^{2,α}` interior a priori estimate**:
same as `complexEvansKrylov_holderOnWith_iteratedFDeriv_two`, except requiring only a `C⁰` bound
`|u y| ≤ M₀` on `ball z₀ r` instead of a `C²` bound `‖iteratedFDeriv ℝ 2 u y‖ ≤ C₂`. -/
theorem complexEvansKrylov_holderOnWith_iteratedFDeriv_two_of_c0
    {n : ℕ} (hn : 0 < n) {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      ∀ {r B₁ B₂ M₀ : ℝ}, 0 < r → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ M₀ →
        ∃ C : ℝ≥0, ∀ {z₀ : EuclideanSpace ℂ (Fin n)} {u G : EuclideanSpace ℂ (Fin n) → ℝ},
          ContDiffOn ℝ 4 u (ball z₀ r) → ContDiffOn ℝ 2 G (ball z₀ r) →
          (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n),
            lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
            (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) →
          (∀ y ∈ ball z₀ r, Real.log (leviMatrix u y).det.re = G y) →
          (∀ y ∈ ball z₀ r, |u y| ≤ M₀) →
          (∀ x ∈ ball z₀ r, ∀ y ∈ ball z₀ r, G x - G y ≤ B₁ * dist x y) →
          (∀ y ∈ ball z₀ r, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 → -(leviForm G y v v).re ≤ B₂) →
          HolderOnWith C α (iteratedFDeriv ℝ 2 u) (closedBall z₀ (r / 4)) := by
  obtain ⟨α, hα_pos, hα_lt1, hPure⟩ := complexEvansKrylov_pureLevi_holder hn hlam hlamLam
  obtain ⟨C_sc, -, hScaled⟩ :=
    open PDE in
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
      (n := 2 * n - 1) hα_pos hα_lt1 1 1 0
  refine ⟨α, hα_pos, hα_lt1, fun {r B₁ B₂ M₀} hr hB₁ hB₂ hM₀ ↦ ?_⟩
  obtain ⟨K_w, hKw_nn, hKw⟩ := hPure hr hB₁ hB₂
  let K_lap : ℝ≥0 := (4 * (n : ℝ) * K_w).toNNReal
  refine ⟨(C_sc * ((r / 4) ^ (-(2 + (α : ℝ))) * M₀.toNNReal + K_lap)).toNNReal,
    fun {z₀ u G} hu hG hbounds heq hM₀_u hG_lip hG_levi ↦ ?_⟩
  let Ψ := realCoordEquivFin hn
  set x₀ := Ψ.symm z₀
  have hΨ_ball {s : ℝ} {x : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))} (hx : x ∈ ball x₀ s) :
      Ψ x ∈ ball z₀ s := by
    rw [mem_ball] at hx ⊢
    rwa [← Ψ.dist_map, Ψ.apply_symm_apply] at hx
  have huΨ_c4 : ContDiffOn ℝ 4 (u ∘ Ψ) (ball x₀ r) :=
    hu.comp Ψ.contDiff.contDiffOn fun x hx ↦ hΨ_ball hx
  have h2r4 : 2 * (r / 4) = r / 2 := by ring
  let a : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) →
      Matrix (Fin ((2 * n - 1) + 1)) (Fin ((2 * n - 1) + 1)) ℝ := fun _ ↦ 1
  have ha_ell : PDE.UniformlyEllipticOn (ball x₀ (2 * (r / 4))) a 1 1 :=
    PDE.uniformlyEllipticOn_const_one_one _
  have ha_hol (i j : Fin ((2 * n - 1) + 1)) :
      HolderOnWith 0 α (fun x ↦ a x i j) (ball x₀ (2 * (r / 4))) :=
    HolderOnWith.of_dist_le fun x _ y _ ↦ by simp [a]
  have hOp_eq : (fun x ↦ ∑ i : Fin ((2 * n - 1) + 1), ∑ j : Fin ((2 * n - 1) + 1),
        a x i j • fderiv ℝ (fderiv ℝ (u ∘ Ψ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (u ∘ Ψ) x (0 : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) +
        (0 : ℝ) * (u ∘ Ψ) x) = Δ (u ∘ Ψ) := by
    funext x
    rw [map_zero, zero_mul, add_zero, add_zero,
      congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ Ψ)
        (EuclideanSpace.basisFun (Fin ((2 * n - 1) + 1)) ℝ)) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [a, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    rfl
  have hlap_hol : HolderOnWith K_lap α (Δ (u ∘ Ψ)) (ball x₀ (2 * (r / 4))) := by
    rw [h2r4]
    exact holderOnWith_laplacian_comp_isometry hKw_nn Ψ (laplacian_comp_realCoordEquivFin hn u)
      (hKw hu hG hbounds heq hG_lip hG_levi)
  have hsch := hScaled (a := a) (b := fun _ ↦ 0) (c := fun _ ↦ 0) (x₀ := x₀) (r := r / 4)
    (Ka := 0) (Kb := 0) (Mb := 0) (Kc := 0) (Mc := 0) (Mu := M₀.toNNReal) (K := K_lap)
    (u := u ∘ Ψ) (by positivity) ha_ell ha_hol (by simp)
    (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp) (by simp)
    (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (by simp) (by simp)
    ((huΨ_c4.of_le (by norm_num)).mono (ball_subset_ball (by linarith)))
    (fun x hx ↦ by
      rw [Real.coe_toNNReal _ hM₀]
      exact hM₀_u (Ψ x) (hΨ_ball (ball_subset_ball (by linarith) hx)))
    (by rwa [hOp_eq])
  exact holderOnWith_iteratedFDeriv_of_isometry Ψ hsch

end ComplexEvansKrylov

end TauCeti
