/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay

/-!
# Krylov Boundary Harnack and `C^{1,γ₁}` Regularity

This module proves Krylov's zero-integral boundary `C^{1,γ₁}` oscillation and Hölder estimate
for solutions `w` of uniformly elliptic non-divergence inequalities `|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ w| ≤ K` on
a Euclidean half-ball `B_R⁺ = ball z₀ R ∩ {y | 0 < y i₀}` vanishing on the flat boundary
`{y | y i₀ = 0}`, building on the annulus barrier and dyadic covering lemmas in `BoundaryBarrier`.

## Main results

* `TauCeti.PDE.exists_krylov_boundary_point_c1gamma`: single-point normal slope `L` with
  `|w y / y i₀ - L| ≤ C_bh * (dist y z₀ / R) ^ γ₁ * (C₀ + K * R)` and derivative identification.
* `TauCeti.PDE.exists_krylov_boundary_c1gamma`: flat-boundary `C^{0,γ₁}` Hölder regularity of the
  normal derivative trace `a_bnd` on `ball z_c (R / 2) ∩ {z | z i₀ = 0}`.
-/

public section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

section OscillationStep

/-- Pure real ratio lower bound for Barrier 1 on `closedBall c_Q R₁ \ ball c_Q ρ₁`. -/
private lemma barrier1_ratio_ge {β r n_r ρ₁ R₁ dx : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hn : 0 < n_r) (hρ₁_pos : 0 < ρ₁)
    (hρ₁_lo : r / (256 * n_r) < ρ₁) (hρ₁_le : ρ₁ ≤ r / 128) (hρ₁_lt_R₁ : ρ₁ < R₁)
    (hR₁ : R₁ = 3 * r / 16) (hdx_nn : 0 ≤ dx) (hdx_lt : dx < 13 * r / 128) :
    ((170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β)) /
        (2 / (256 * n_r) ^ 2) ^ (-β) ≤
      ((dx ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) /
        ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) := by
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have h1 : dx ^ 2 + ρ₁ ^ 2 ≤ (170 / 16384 : ℝ) * r ^ 2 := by
    have hsq1 : dx ^ 2 ≤ (13 * r / 128) ^ 2 := pow_le_pow_left₀ hdx_nn hdx_lt.le 2
    have hsq2 : ρ₁ ^ 2 ≤ (r / 128) ^ 2 := pow_le_pow_left₀ hρ₁_pos.le hρ₁_le 2
    have heq : (13 * r / 128) ^ 2 + (r / 128) ^ 2 = (170 / 16384 : ℝ) * r ^ 2 := by ring
    linarith only [hsq1, hsq2, heq]
  have h2 : (576 / 16384 : ℝ) * r ^ 2 ≤ R₁ ^ 2 + ρ₁ ^ 2 := by
    have heq : R₁ ^ 2 = (576 / 16384 : ℝ) * r ^ 2 := by rw [hR₁]; ring
    linarith only [heq, sq_nonneg ρ₁]
  have h3 : (2 / (256 * n_r) ^ 2) * r ^ 2 < 2 * ρ₁ ^ 2 := by
    have hsq : (r / (256 * n_r)) ^ 2 < ρ₁ ^ 2 :=
      pow_lt_pow_left₀ hρ₁_lo (by positivity) (by norm_num)
    have heq : (2 / (256 * n_r) ^ 2) * r ^ 2 = 2 * (r / (256 * n_r)) ^ 2 := by ring
    linarith only [hsq, heq]
  have hnum1 : ((170 / 16384 : ℝ) * r ^ 2) ^ (-β) ≤ (dx ^ 2 + ρ₁ ^ 2) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hβ.le)
  have hnum2 : (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β) ≤ ((576 / 16384 : ℝ) * r ^ 2) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.2 hβ.le)
  have hden_lt : (2 * ρ₁ ^ 2) ^ (-β) < ((2 / (256 * n_r) ^ 2) * r ^ 2) ^ (-β) :=
    Real.rpow_lt_rpow_of_neg (by positivity) h3 (neg_lt_zero.2 hβ)
  have hden_pos : 0 < (2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β) := by
    have hsq : ρ₁ ^ 2 < R₁ ^ 2 := pow_lt_pow_left₀ hρ₁_lt_R₁ hρ₁_pos.le (by norm_num)
    have hlt : 2 * ρ₁ ^ 2 < R₁ ^ 2 + ρ₁ ^ 2 := by linarith only [hsq]
    have hpow := Real.rpow_lt_rpow_of_neg (by positivity) hlt (neg_lt_zero.2 hβ)
    linarith only [hpow]
  have hden_le : (2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β) ≤
      (2 / (256 * n_r) ^ 2) ^ (-β) * (r ^ 2) ^ (-β) := by
    rw [Real.mul_rpow (by positivity) hr2_pos.le] at hden_lt
    have hnn : 0 ≤ (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β) := Real.rpow_nonneg (by positivity) _
    linarith only [hden_lt, hnn]
  have hnum_ge : ((170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β)) * (r ^ 2) ^ (-β) ≤
      (dx ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β) := by
    rw [Real.mul_rpow (by norm_num) hr2_pos.le] at hnum1 hnum2
    rw [sub_mul]
    linarith only [hnum1, hnum2]
  have hnum_pos : 0 < (170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β) :=
    sub_pos.2 (Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_lt_zero.2 hβ))
  have hrf_pos : 0 < (r ^ 2) ^ (-β) := Real.rpow_pos_of_pos hr2_pos _
  calc ((170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β)) / (2 / (256 * n_r) ^ 2) ^ (-β)
      = (((170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β)) * (r ^ 2) ^ (-β)) /
          ((2 / (256 * n_r) ^ 2) ^ (-β) * (r ^ 2) ^ (-β)) :=
            (mul_div_mul_right _ _ hrf_pos.ne').symm
    _ ≤ (((170 / 16384 : ℝ) ^ (-β) - (576 / 16384 : ℝ) ^ (-β)) * (r ^ 2) ^ (-β)) /
          ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) :=
            div_le_div_of_nonneg_left (mul_nonneg hnum_pos.le hrf_pos.le) hden_pos hden_le
    _ ≤ ((dx ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) /
          ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) :=
            div_le_div_of_nonneg_right hnum_ge hden_pos.le

/-- Pure real ratio lower bound for Barrier 2 on `closedBall p (r / 4) \ ball p (r / 32)`. -/
private lemma barrier2_ratio_ge {β r y_val : ℝ}
    (hβ : 0 < β) (hr : 0 < r) (hy_pos : 0 < y_val) (hy_lt : y_val < r / 32) :
    ((β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) / (2 / 1024 : ℝ) ^ (-β)) * (y_val / r) ≤
      (((r / 4 - y_val) ^ 2 + (r / 32) ^ 2) ^ (-β) -
        ((r / 4) ^ 2 + (r / 32) ^ 2) ^ (-β)) /
        ((2 * (r / 32) ^ 2) ^ (-β) - ((r / 4) ^ 2 + (r / 32) ^ 2) ^ (-β)) := by
  set aval : ℝ := (r / 4 - y_val) ^ 2 + (r / 32) ^ 2
  set bval : ℝ := (r / 4) ^ 2 + (r / 32) ^ 2
  have ha_pos : 0 < aval := by positivity
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hba_eq : bval - aval = y_val * (r / 2 - y_val) := by dsimp [aval, bval]; ring
  have hba_ge : (r / 4) * y_val ≤ bval - aval := by
    rw [hba_eq]
    have h1 : r / 4 ≤ r / 2 - y_val := by linarith only [hr, hy_lt]
    calc (r / 4) * y_val = y_val * (r / 4) := by ring
      _ ≤ y_val * (r / 2 - y_val) := mul_le_mul_of_nonneg_left h1 hy_pos.le
  have hab : aval ≤ bval := by
    have hnn : 0 ≤ (r / 4) * y_val := by positivity
    linarith only [hba_ge, hnn]
  have hmvt := rpow_neg_sub_ge_deriv hβ ha_pos hab
  have hbval_eq : bval = (65 / 1024 : ℝ) * r ^ 2 := by dsimp [bval]; ring
  have h2ρ2_eq : 2 * (r / 32) ^ 2 = (2 / 1024 : ℝ) * r ^ 2 := by ring
  have hden2_pos : 0 < (2 * (r / 32) ^ 2) ^ (-β) - bval ^ (-β) := by
    have hlt : 2 * (r / 32) ^ 2 < bval := by
      rw [h2ρ2_eq, hbval_eq]
      exact mul_lt_mul_of_pos_right (by norm_num) hr2_pos
    have hpow := Real.rpow_lt_rpow_of_neg (by positivity) hlt (neg_lt_zero.2 hβ)
    linarith only [hpow]
  have hden2_le : (2 * (r / 32) ^ 2) ^ (-β) - bval ^ (-β) ≤
      (2 / 1024 : ℝ) ^ (-β) * (r ^ 2) ^ (-β) := by
    have h1 : (2 * (r / 32) ^ 2) ^ (-β) = (2 / 1024 : ℝ) ^ (-β) * (r ^ 2) ^ (-β) := by
      rw [h2ρ2_eq, Real.mul_rpow (by norm_num) hr2_pos.le]
    have hnn : 0 ≤ bval ^ (-β) := Real.rpow_nonneg (by positivity) _
    linarith only [h1, hnn]
  have hnum2_ge : (β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) * (r ^ 2) ^ (-β) * (y_val / r) ≤
      aval ^ (-β) - bval ^ (-β) := by
    have h1 : bval ^ (-β - 1) = (65 / 1024 : ℝ) ^ (-β - 1) * ((r ^ 2) ^ (-β) * (r ^ 2)⁻¹) := by
      rw [hbval_eq, Real.mul_rpow (by norm_num) hr2_pos.le,
        show (-β - 1 : ℝ) = -β + (-1) by ring, Real.rpow_add hr2_pos, Real.rpow_neg_one]
    calc (β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) * (r ^ 2) ^ (-β) * (y_val / r)
        = β * ((65 / 1024 : ℝ) ^ (-β - 1) * ((r ^ 2) ^ (-β) * (r ^ 2)⁻¹)) *
            ((r / 4) * y_val) := by
              field_simp [hr.ne']
      _ = β * bval ^ (-β - 1) * ((r / 4) * y_val) := by rw [← h1]
      _ ≤ β * bval ^ (-β - 1) * (bval - aval) :=
            mul_le_mul_of_nonneg_left hba_ge
              (mul_nonneg hβ.le (Real.rpow_nonneg (by positivity) _))
      _ ≤ aval ^ (-β) - bval ^ (-β) := hmvt
  have hrf_pos : 0 < (r ^ 2) ^ (-β) := Real.rpow_pos_of_pos hr2_pos _
  have hnum_nn : 0 ≤ (β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) * (r ^ 2) ^ (-β) * (y_val / r) := by
    have : 0 < (65 / 1024 : ℝ) ^ (-β - 1) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hd2_ne : ((2 / 1024 : ℝ) ^ (-β)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  calc ((β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) / (2 / 1024 : ℝ) ^ (-β)) * (y_val / r)
      = ((β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) * (r ^ 2) ^ (-β) * (y_val / r)) /
          ((2 / 1024 : ℝ) ^ (-β) * (r ^ 2) ^ (-β)) := by field_simp [hrf_pos.ne', hd2_ne]
    _ ≤ ((β / 4) * (65 / 1024 : ℝ) ^ (-β - 1) * (r ^ 2) ^ (-β) * (y_val / r)) /
          ((2 * (r / 32) ^ 2) ^ (-β) - bval ^ (-β)) :=
            div_le_div_of_nonneg_left hnum_nn hden2_pos hden2_le
    _ ≤ (aval ^ (-β) - bval ^ (-β)) / ((2 * (r / 32) ^ 2) ^ (-β) - bval ^ (-β)) :=
            div_le_div_of_nonneg_right hnum2_ge hden2_pos.le

private noncomputable abbrev bhTb (C ε : ℝ) : ℝ := max 1 ((4 * C) ^ (ε⁻¹))

private noncomputable abbrev bhBeta (m : ℕ) (lam Lam : ℝ) : ℝ :=
  max 1 (((m + 1 : ℕ) : ℝ) * Lam / lam)

private noncomputable abbrev bhCbar1 (m : ℕ) (lam Lam : ℝ) : ℝ :=
  ((170 / 16384 : ℝ) ^ (-bhBeta m lam Lam) - (576 / 16384 : ℝ) ^ (-bhBeta m lam Lam)) /
    (2 / (256 * ((m + 1 : ℕ) : ℝ)) ^ 2) ^ (-bhBeta m lam Lam)

private noncomputable abbrev bhCbar2 (m : ℕ) (lam Lam : ℝ) : ℝ :=
  (bhBeta m lam Lam / 4) * (65 / 1024 : ℝ) ^ (-bhBeta m lam Lam - 1) /
    (2 / 1024 : ℝ) ^ (-bhBeta m lam Lam)

private noncomputable abbrev bhDelta (m : ℕ) (lam Lam C ε : ℝ) : ℝ :=
  min (1 / 2) (7 * bhCbar1 m lam Lam * bhCbar2 m lam Lam / (128 * bhTb C ε))

private noncomputable abbrev bhCstep (m : ℕ) (lam Lam C ε ε₀ : ℝ) : ℝ :=
  1 / (4 * lam) + bhTb C ε / (56 * ε₀ * lam) +
    9 * bhTb C ε / (28 * bhCbar1 m lam Lam * lam)

private lemma bhCbar1_pos (m : ℕ) (lam Lam : ℝ) : 0 < bhCbar1 m lam Lam := by
  have hβ : 0 < bhBeta m lam Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hn : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have hnum : (576 / 16384 : ℝ) ^ (-bhBeta m lam Lam) <
      (170 / 16384 : ℝ) ^ (-bhBeta m lam Lam) :=
    Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) (neg_lt_zero.2 hβ)
  have hden : 0 < (2 / (256 * ((m + 1 : ℕ) : ℝ)) ^ 2) ^ (-bhBeta m lam Lam) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact div_pos (sub_pos.2 hnum) hden

private lemma bhCbar2_pos (m : ℕ) (lam Lam : ℝ) : 0 < bhCbar2 m lam Lam := by
  have hβ : 0 < bhBeta m lam Lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : 0 < (65 / 1024 : ℝ) ^ (-bhBeta m lam Lam - 1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (2 / 1024 : ℝ) ^ (-bhBeta m lam Lam) :=
    Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Single-step lower propagation lemma: given a nonnegative supersolution `q` on
`closedHalfBall z₀ i₀ r` (`z₀ i₀ = 0`) with `L q ≤ K` and `{q ≥ h}` occupying at least half of
`ball c_r (r / 32)` where `c_r = z₀ + (r / 4) • e₀` and `h = (7 / 64) * d * r` (`d > 0`),
Barrier 1 + `PowerDecay` + Barrier 2 produce the linear-in-`y i₀` lower bound
`(δ_bh * d - C_step * K * r) * y i₀ ≤ q y` on `halfBall z₀ i₀ (r / 32)`. -/
private lemma boundary_harnack_lower_step {m : ℕ} {lam Lam C ε ε₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC : 0 < C) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hPower :
      ∀ ⦃lam' Lam' R' : ℝ⦄ ⦃k : ℤ⦄ ⦃jm : Fin (m + 1) → ℤ⦄ ⦃c : EuclideanSpace ℝ (Fin (m + 1))⦄
        ⦃a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ⦄
        ⦃u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ⦄,
        c = WithLp.toLp 2 (fun i ↦ ((jm i : ℝ) + 2⁻¹) * 2 ^ k) →
        4 * 2 ^ k * √(Fintype.card (Fin (m + 1))) ≤ R' →
        UniformlyEllipticOn (ball c R') a lam' Lam' → Lam' ≤ (Lam / lam) * lam' →
        ContinuousOn u (closedBall c R') → ContDiffOn ℝ 2 u (ball c R') →
        (∀ x ∈ closedBall c R', 0 ≤ u x) →
        (∀ x ∈ ball c R', ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
        ENNReal.ofReal R' * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin (m + 1)))
          (volume.restrict (ball c R')) ≤ ENNReal.ofReal (ε₀ * lam') →
        (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin (m + 1)))), u x ≤ 1) →
        ∀ ⦃t : ℝ⦄, 0 < t → volume ({x | t ≤ u x} ∩ WithLp.ofLp ⁻¹' dyadicCube k jm) ≤
          ENNReal.ofReal (C * t ^ (-ε)) *
            volume (WithLp.ofLp ⁻¹' dyadicCube k jm : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (i₀ : Fin (m + 1)) {z₀ : EuclideanSpace ℝ (Fin (m + 1))} (hz₀ : z₀ i₀ = 0)
    {r K d : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (ha : UniformlyEllipticOn (halfBall z₀ i₀ r) a lam Lam)
    (hq_cont : ContinuousOn q (closedHalfBall z₀ i₀ r))
    (hq_cd : ContDiffOn ℝ 2 q (halfBall z₀ i₀ r))
    (hq_nn : ∀ x ∈ closedHalfBall z₀ i₀ r, 0 ≤ q x)
    (hq_pde : ∀ x ∈ halfBall z₀ i₀ r,
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ q) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K)
    (hmeas : ENNReal.ofReal (1 / 2 : ℝ) *
        volume (ball (z₀ + (r / 4) • EuclideanSpace.single i₀ 1) (r / 32)) ≤
      volume ({y | (7 / 64 : ℝ) * d * r ≤ q y} ∩
        ball (z₀ + (r / 4) • EuclideanSpace.single i₀ 1) (r / 32))) :
    ∀ y ∈ halfBall z₀ i₀ (r / 32),
      (bhDelta m lam Lam C ε * d - bhCstep m lam Lam C ε ε₀ * K * r) * y i₀ ≤ q y := by
  intro y hy
  let n_r : ℝ := ((m + 1 : ℕ) : ℝ)
  let T_b : ℝ := bhTb C ε
  let β : ℝ := bhBeta m lam Lam
  let c_bar1 : ℝ := bhCbar1 m lam Lam
  let c_bar2 : ℝ := bhCbar2 m lam Lam
  let δ_bh : ℝ := bhDelta m lam Lam C ε
  let C_step : ℝ := bhCstep m lam Lam C ε ε₀
  change (δ_bh * d - C_step * K * r) * y i₀ ≤ q y
  have hn_pos : 0 < n_r := Nat.cast_pos.2 (Nat.succ_pos m)
  have hn_ge1 : (1 : ℝ) ≤ n_r := by dsimp [n_r]; exact_mod_cast Nat.succ_pos m
  have hsn_pos : 0 < √n_r := Real.sqrt_pos.2 hn_pos
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hTb_ge1 : 1 ≤ T_b := le_max_left _ _
  have hTb_pos : 0 < T_b := lt_of_lt_of_le zero_lt_one hTb_ge1
  have hβ_ge1 : 1 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  have hc1_pos : 0 < c_bar1 := bhCbar1_pos m lam Lam
  have hc1_le1 : c_bar1 ≤ 1 := by
    have h1 : 2 / (256 * n_r) ^ 2 ≤ 170 / 16384 := by
      have hsq : (256 : ℝ) ^ 2 ≤ (256 * n_r) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have hle : 2 / (256 * n_r) ^ 2 ≤ 2 / (256 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      linarith [show (2 : ℝ) / (256 : ℝ) ^ 2 ≤ 170 / 16384 by norm_num]
    have h2 : (170 / 16384 : ℝ) ^ (-β) ≤ (2 / (256 * n_r) ^ 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.2 hβ_pos.le)
    have h3 : 0 ≤ (576 / 16384 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
    have hden : 0 < (2 / (256 * n_r) ^ 2) ^ (-β) := Real.rpow_pos_of_pos (by positivity) _
    dsimp [c_bar1]; rw [div_le_one hden]; linarith only [h2, h3]
  have hc2_pos : 0 < c_bar2 := by
    have h1 : 0 < (65 / 1024 : ℝ) ^ (-β - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (2 / 1024 : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp [c_bar2]; positivity
  have hδ_pos : 0 < δ_bh := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ_bh ≤ 1 / 2 := min_le_left _ _
  have hδ_le_prod : δ_bh ≤ 7 * c_bar1 * c_bar2 / (128 * T_b) := min_le_right _ _
  -- Threshold checks: if `d` is small compared to `K * r`, the RHS lower bound is ≤ 0 ≤ q y.
  let C_th0 : ℝ := T_b / (56 * ε₀ * lam)
  let C_th1 : ℝ := 9 * T_b / (28 * c_bar1 * lam)
  by_cases hsmall : d ≤ (C_th0 + C_th1) * K * r
  · have hq_y : 0 ≤ q y := hq_nn y (halfBall_subset_closedHalfBall
      (halfBall_subset_halfBall (by linarith only [hr]) hy))
    have hneg : δ_bh * d - C_step * K * r ≤ 0 := by
      have hC_ge : C_th0 + C_th1 ≤ C_step := by
        dsimp [C_step, C_th0, C_th1]
        have hpos : (0 : ℝ) < 1 / (4 * lam) := by positivity
        linarith only [hpos]
      have h1 : δ_bh * d ≤ d := by
        calc δ_bh * d ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right hδ_le_half hd.le
          _ ≤ d := by linarith only [hd]
      have h2 : (C_th0 + C_th1) * K * r ≤ C_step * K * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hK) hr.le
      linarith only [hsmall, h1, h2]
    exact (mul_nonpos_of_nonpos_of_nonneg hneg (mem_halfBall.1 hy).2.le).trans hq_y
  push Not at hsmall
  have hd_gt0 : C_th0 * K * r < d := by
    have hnn : 0 ≤ C_th1 * K * r := by dsimp [C_th1]; positivity
    have heq : (C_th0 + C_th1) * K * r = C_th0 * K * r + C_th1 * K * r := by ring
    linarith only [hsmall, hnn, heq]
  have hd_gt1 : C_th1 * K * r < d := by
    have hnn : 0 ≤ C_th0 * K * r := by dsimp [C_th0]; positivity
    have heq : (C_th0 + C_th1) * K * r = C_th0 * K * r + C_th1 * K * r := by ring
    linarith only [hsmall, hnn, heq]
  -- Step 1: dyadic cube cover + pigeonhole inside `B_s = ball c_r (r / 32)`.
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  let c_r : EuclideanSpace ℝ (Fin (m + 1)) := z₀ + (r / 4) • e₀
  have hcr_i₀ : c_r i₀ = r / 4 := by simp [c_r, hz₀, he₀_i₀]
  have hcr_dist : dist c_r z₀ = r / 4 := by
    rw [dist_eq_norm, show c_r - z₀ = (r / 4) • e₀ by dsimp [c_r]; abel, norm_smul,
      Real.norm_of_nonneg (by linarith only [hr]), he₀_norm, mul_one]
  set h : ℝ := (7 / 64 : ℝ) * d * r
  have hh_pos : 0 < h := by positivity
  obtain ⟨k, j₀, hk_lo, hk_hi, hhit, hdens⟩ :=
    exists_dyadic_cube_cover_half_measure c_r hr hmeas
  set ρ₁ : ℝ := (2 : ℝ) ^ k * √n_r
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hρ₁_pos : 0 < ρ₁ := mul_pos h2k_pos hsn_pos
  have hρ₁_lo : r / (256 * n_r) < ρ₁ := by
    calc r / (256 * n_r) = (r / (256 * n_r * √n_r)) * √n_r := by field_simp [hsn_pos.ne']
      _ < (2 : ℝ) ^ k * √n_r := mul_lt_mul_of_pos_right hk_lo hsn_pos
  have hρ₁_hi : ρ₁ ≤ r / (128 * n_r) := by
    calc ρ₁ = (2 : ℝ) ^ k * √n_r := rfl
      _ ≤ (r / (128 * n_r * √n_r)) * √n_r := mul_le_mul_of_nonneg_right hk_hi hsn_pos.le
      _ = r / (128 * n_r) := by field_simp [hsn_pos.ne']
  have hρ₁_le128 : ρ₁ ≤ r / 128 := by
    calc ρ₁ ≤ r / (128 * n_r) := hρ₁_hi
      _ ≤ r / (128 * 1) :=
          div_le_div_of_nonneg_left hr.le (by positivity) (by linarith only [hn_ge1])
      _ = r / 128 := by ring
  let c_Q : EuclideanSpace ℝ (Fin (m + 1)) :=
    WithLp.toLp 2 (fun i ↦ ((j₀ i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k)
  let Q_euc : Set (EuclideanSpace ℝ (Fin (m + 1))) := WithLp.ofLp ⁻¹' dyadicCube k j₀
  have hdist_cQ_cr : dist c_Q c_r < 5 * r / 128 := by
    obtain ⟨xh, hxh_b, hxh_Q⟩ := hhit
    have h1 : dist c_Q xh < ρ₁ := by
      have h' := dist_toLp_lt_of_mem_dyadicCube (centre_mem_dyadicCube k j₀) hxh_Q
      simpa [c_Q, ρ₁, n_r, Fintype.card_fin] using h'
    calc dist c_Q c_r ≤ dist c_Q xh + dist xh c_r := dist_triangle c_Q xh c_r
      _ < ρ₁ + r / 32 := add_lt_add h1 (mem_ball.1 hxh_b)
      _ ≤ r / 128 + r / 32 := by linarith only [hρ₁_le128]
      _ = 5 * r / 128 := by ring
  have hcQ_i₀ : 27 * r / 128 < c_Q i₀ := by
    have hd1 : |c_Q i₀ - c_r i₀| ≤ dist c_Q c_r := by
      calc |c_Q i₀ - c_r i₀| = ‖(c_Q - c_r) i₀‖ := by simp
        _ ≤ ‖c_Q - c_r‖ := PiLp.norm_apply_le (c_Q - c_r) i₀
        _ = dist c_Q c_r := (dist_eq_norm c_Q c_r).symm
    linarith only [(abs_le.1 hd1).1, hcr_i₀, hdist_cQ_cr]
  have hcQ_z₀ : dist c_Q z₀ < 37 * r / 128 := by
    calc dist c_Q z₀ ≤ dist c_Q c_r + dist c_r z₀ := dist_triangle c_Q c_r z₀
      _ < 5 * r / 128 + r / 4 := by linarith only [hdist_cQ_cr, hcr_dist]
      _ = 37 * r / 128 := by ring
  -- Step 2: apply `PowerDecay` on `B(c_Q, R_Q)` with `R_Q = 4 * ρ₁` to `v = (T_b / h) * q`.
  set R_Q : ℝ := 4 * ρ₁
  have hRQ_pos : 0 < R_Q := by positivity
  have hRQ_le : R_Q ≤ r / 32 := by dsimp [R_Q]; linarith only [hρ₁_le128]
  have hball_RQ_sub : closedBall c_Q R_Q ⊆ halfBall z₀ i₀ r := fun x hx ↦ by
    have hdx : dist x c_Q ≤ R_Q := mem_closedBall.1 hx
    refine mem_halfBall.2 ⟨?_, ?_⟩
    · calc dist x z₀ ≤ dist x c_Q + dist c_Q z₀ := dist_triangle x c_Q z₀
        _ < r / 32 + 37 * r / 128 := by linarith only [hdx, hRQ_le, hcQ_z₀]
        _ < r := by linarith only [hr]
    · have hxi : |x i₀ - c_Q i₀| ≤ dist x c_Q := by
        calc |x i₀ - c_Q i₀| = ‖(x - c_Q) i₀‖ := by simp
          _ ≤ ‖x - c_Q‖ := PiLp.norm_apply_le (x - c_Q) i₀
          _ = dist x c_Q := (dist_eq_norm x c_Q).symm
      linarith only [(abs_le.1 hxi).1, hdx, hRQ_le, hcQ_i₀, hr]
  let v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ (T_b / h) * q x
  have hv_gt1 : ∀ x ∈ ball c_Q (2 * ρ₁), 1 < v x := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x_lo, hx_lo_b, hx_lo_le⟩ := hnot
    have ha_Q : UniformlyEllipticOn (ball c_Q R_Q) a lam Lam :=
      ha.mono_set (ball_subset_closedBall.trans hball_RQ_sub)
    have hLam_eq : Lam ≤ (Lam / lam) * lam := by
      rw [div_mul_cancel₀ _ hlam.ne']
    have hv_cont : ContinuousOn v (closedBall c_Q R_Q) :=
      continuousOn_const.mul (hq_cont.mono (hball_RQ_sub.trans halfBall_subset_closedHalfBall))
    have hv_cd : ContDiffOn ℝ 2 v (ball c_Q R_Q) :=
      contDiffOn_const.mul (hq_cd.mono (ball_subset_closedBall.trans hball_RQ_sub))
    have hv_nn : ∀ x ∈ closedBall c_Q R_Q, 0 ≤ v x := fun x hx ↦
      mul_nonneg (by positivity) (hq_nn x (halfBall_subset_closedHalfBall (hball_RQ_sub hx)))
    have hv_pde : ∀ x ∈ ball c_Q R_Q,
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ (T_b / h) * K := by
      intro x hx
      have hx_hb : x ∈ halfBall z₀ i₀ r := hball_RQ_sub (ball_subset_closedBall hx)
      have hopen : IsOpen (halfBall z₀ i₀ r) := isOpen_halfBall z₀ i₀ r
      have hD2 : fderiv ℝ (fderiv ℝ v) x = (T_b / h) • fderiv ℝ (fderiv ℝ q) x := by
        have h1 : fderiv ℝ v =ᶠ[𝓝 x] fun z ↦ (T_b / h) • fderiv ℝ q z := by
          filter_upwards [hopen.mem_nhds hx_hb] with z hz
          have hdz : DifferentiableAt ℝ q z :=
            (hq_cd.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
          exact (hdz.hasFDerivAt.const_mul (T_b / h)).fderiv
        rw [h1.fderiv_eq (𝕜 := ℝ)]
        have hq2 : DifferentiableAt ℝ (fderiv ℝ q) x :=
          ((hq_cd.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
            (hopen.mem_nhds hx_hb)).differentiableAt (by norm_num)
        exact (hq2.hasFDerivAt.const_smul (T_b / h)).fderiv
      rw [hD2]
      simp only [smul_apply, smul_eq_mul]
      have hrew : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * ((T_b / h) * fderiv ℝ (fderiv ℝ q) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          (T_b / h) * ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ q) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hq_pde x hx_hb) (by positivity)
    have hf_lp : ENNReal.ofReal R_Q *
        eLpNorm (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ((T_b / h) * K)⁺)
          (Fintype.card (Fin (m + 1))) (volume.restrict (ball c_Q R_Q)) ≤
        ENNReal.ofReal (ε₀ * lam) := by
      have hval_nn : 0 ≤ (T_b / h) * K := by positivity
      have hposPart : ((T_b / h) * K)⁺ = (T_b / h) * K := posPart_eq_self.2 hval_nn
      simp_rw [hposPart]
      have hlp := eLpNorm_const_restrict_ball_le (Nat.succ_pos m) c_Q hRQ_pos.le hval_nn
      calc ENNReal.ofReal R_Q * eLpNorm (fun _ ↦ (T_b / h) * K)
              (Fintype.card (Fin (m + 1))) (volume.restrict (ball c_Q R_Q))
          ≤ ENNReal.ofReal R_Q * ENNReal.ofReal ((T_b / h) * K * (2 * R_Q)) := by gcongr
        _ = ENNReal.ofReal (R_Q * ((T_b / h) * K * (2 * R_Q))) :=
              (ENNReal.ofReal_mul hRQ_pos.le).symm
        _ ≤ ENNReal.ofReal (ε₀ * lam) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hRQ2 : R_Q ^ 2 ≤ (r / 32) ^ 2 :=
                pow_le_pow_left₀ hRQ_pos.le hRQ_le 2
              have hrew : R_Q * ((T_b / h) * K * (2 * R_Q)) =
                  2 * R_Q ^ 2 * (T_b * K / h) := by ring
              rw [hrew]
              calc 2 * R_Q ^ 2 * (T_b * K / h)
                  ≤ 2 * (r / 32) ^ 2 * (T_b * K / h) := by gcongr
                _ = (T_b * K * r) / (56 * d) := by
                      dsimp [h]; field_simp [hd.ne', hr.ne']; ring
                _ ≤ ε₀ * lam := by
                      rw [div_le_iff₀ (by positivity)]
                      have h1 : (T_b / (56 * ε₀ * lam)) * K * r ≤ d := hd_gt0.le
                      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 56 * ε₀ * lam)
                      have heq : 56 * ε₀ * lam * ((T_b / (56 * ε₀ * lam)) * K * r) =
                          T_b * K * r := by
                        field_simp [hε₀.ne', hlam.ne']
                      linarith
    have hpow := hPower rfl (by dsimp [R_Q, ρ₁, n_r]; rw [Fintype.card_fin]; ring_nf; exact le_rfl)
      ha_Q hLam_eq hv_cont hv_cd hv_nn hv_pde hf_lp
      ⟨x_lo, by simpa [ρ₁, n_r, Fintype.card_fin, mul_assoc] using hx_lo_b, hx_lo_le⟩ hTb_pos
    have hCT_le : C * T_b ^ (-ε) ≤ 1 / 4 := by
      have hbase : (4 * C) ^ (ε⁻¹) ≤ T_b := le_max_right _ _
      have hrp : T_b ^ (-ε) ≤ ((4 * C) ^ (ε⁻¹)) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) hbase
          (neg_nonpos.2 hε.le)
      have heq : ((4 * C) ^ (ε⁻¹)) ^ (-ε) = (4 * C)⁻¹ := by
        rw [← Real.rpow_mul (by positivity), show ε⁻¹ * -ε = -1 by field_simp [hε.ne'],
          Real.rpow_neg_one]
      calc C * T_b ^ (-ε) ≤ C * ((4 * C) ^ (ε⁻¹)) ^ (-ε) :=
            mul_le_mul_of_nonneg_left hrp hC.le
        _ = C * (4 * C)⁻¹ := by rw [heq]
        _ = 1 / 4 := by field_simp [hC.ne']
    have hset : {x | h ≤ q x} ∩ Q_euc = {x | T_b ≤ v x} ∩ Q_euc := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, v]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        calc T_b = (T_b / h) * h := by field_simp [hh_pos.ne']
          _ ≤ (T_b / h) * q x := mul_le_mul_of_nonneg_left h1 (by positivity)
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h / T_b)
        have hL : h / T_b * T_b = h := by field_simp [hTb_pos.ne']
        have hR : h / T_b * (T_b / h * q x) = q x := by field_simp [hTb_pos.ne', hh_pos.ne']
        linarith
    have hQ_pos : 0 < volume Q_euc := by
      rw [show volume Q_euc = volume (dyadicCube k j₀) from
        (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
          (measurableSet_dyadicCube k j₀).nullMeasurableSet]
      exact volume_dyadicCube_pos k j₀
    have hQ_fin : volume Q_euc ≠ ∞ := by
      rw [show volume Q_euc = volume (dyadicCube k j₀) from
        (PiLp.volume_preserving_ofLp (Fin (m + 1))).measure_preimage
          (measurableSet_dyadicCube k j₀).nullMeasurableSet]
      exact volume_dyadicCube_ne_top k j₀
    have hle1 : ENNReal.ofReal (3 / 8 : ℝ) * volume Q_euc ≤
        ENNReal.ofReal (1 / 4 : ℝ) * volume Q_euc := by
      calc ENNReal.ofReal (3 / 8 : ℝ) * volume Q_euc
          ≤ volume ({x | h ≤ q x} ∩ Q_euc) := hdens
        _ = volume ({x | T_b ≤ v x} ∩ Q_euc) := by rw [hset]
        _ ≤ ENNReal.ofReal (C * T_b ^ (-ε)) * volume Q_euc := hpow
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) * volume Q_euc := by
              gcongr
    have hlt1 : ENNReal.ofReal (1 / 4 : ℝ) * volume Q_euc <
        ENNReal.ofReal (3 / 8 : ℝ) * volume Q_euc := by
      have h14 : ENNReal.ofReal (1 / 4 : ℝ) < ENNReal.ofReal (3 / 8 : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
      simpa [mul_comm] using ENNReal.mul_lt_mul_right hQ_pos.ne' hQ_fin h14
    exact (lt_of_le_of_lt hle1 hlt1).false
  have hq_inner : ∀ x ∈ closedBall c_Q ρ₁, h / T_b ≤ q x := fun x hx ↦ by
    have hxb : x ∈ ball c_Q (2 * ρ₁) :=
      mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith only [hρ₁_pos]))
    have h1 := hv_gt1 x hxb
    dsimp [v] at h1
    have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < h / T_b)
    have hR : h / T_b * (T_b / h * q x) = q x := by field_simp [hTb_pos.ne', hh_pos.ne']
    rw [mul_one, hR] at hmul
    exact hmul.le
  -- Step 3: Barrier 1 on `closedBall c_Q R₁ \ ball c_Q ρ₁` with `R₁ = 3 * r / 16`.
  set R₁ : ℝ := 3 * r / 16
  have hρ₁_lt_R₁ : ρ₁ < R₁ := by dsimp [R₁]; linarith only [hρ₁_le128, hr]
  have hball_R1_sub : closedBall c_Q R₁ ⊆ halfBall z₀ i₀ r := fun x hx ↦ by
    have hdx : dist x c_Q ≤ R₁ := mem_closedBall.1 hx
    dsimp [R₁] at hdx
    refine mem_halfBall.2 ⟨?_, ?_⟩
    · calc dist x z₀ ≤ dist x c_Q + dist c_Q z₀ := dist_triangle x c_Q z₀
        _ < 3 * r / 16 + 37 * r / 128 := by linarith only [hdx, hcQ_z₀]
        _ < r := by linarith only [hr]
    · have hxi : |x i₀ - c_Q i₀| ≤ dist x c_Q := by
        calc |x i₀ - c_Q i₀| = ‖(x - c_Q) i₀‖ := by simp
          _ ≤ ‖x - c_Q‖ := PiLp.norm_apply_le (x - c_Q) i₀
          _ = dist x c_Q := (dist_eq_norm x c_Q).symm
      linarith only [(abs_le.1 hxi).1, hdx, hcQ_i₀, hr]
  have hbar1 := barrier_rpow_pde_annulus c_Q hρ₁_pos hρ₁_lt_R₁ hlam hK (by positivity)
    (ha.mono_set (fun x hx ↦ hball_R1_sub (ball_subset_closedBall hx.1)))
    (hq_cont.mono (fun x hx ↦ halfBall_subset_closedHalfBall (hball_R1_sub hx.1)))
    (hq_cd.mono (fun x hx ↦ hball_R1_sub (ball_subset_closedBall hx.1)))
    (fun x hx ↦ hq_pde x (hball_R1_sub (ball_subset_closedBall hx.1)))
    (fun x hx ↦
      hq_nn x (halfBall_subset_closedHalfBall (hball_R1_sub (sphere_subset_closedBall hx))))
    (fun x hx ↦ hq_inner x (sphere_subset_closedBall hx))
  set m_in : ℝ := (1 / 2) * c_bar1 * (h / T_b)
  have hmin_nn : 0 ≤ m_in := by positivity
  have hq_cr_ball : ∀ x ∈ closedBall c_r (r / 16), m_in ≤ q x := fun x hx ↦ by
    by_cases hxin : x ∈ ball c_Q ρ₁
    · have h1 := hq_inner x (ball_subset_closedBall hxin)
      have h2 : m_in ≤ h / T_b := by
        dsimp [m_in]
        have hhalf : (1 / 2 : ℝ) * c_bar1 ≤ 1 := by linarith only [hc1_le1]
        calc (1 / 2) * c_bar1 * (h / T_b) ≤ 1 * (h / T_b) :=
              mul_le_mul_of_nonneg_right hhalf (by positivity)
          _ = h / T_b := one_mul _
      exact h2.trans h1
    · have hx_R1 : dist x c_Q < 13 * r / 128 := by
        calc dist x c_Q ≤ dist x c_r + dist c_r c_Q := dist_triangle x c_r c_Q
          _ = dist x c_r + dist c_Q c_r := by rw [dist_comm c_r c_Q]
          _ < r / 16 + 5 * r / 128 := add_lt_add_of_le_of_lt (mem_closedBall.1 hx) hdist_cQ_cr
          _ = 13 * r / 128 := by ring
      have hx_ann : x ∈ closedBall c_Q R₁ \ ball c_Q ρ₁ :=
        ⟨mem_closedBall.2 (by dsimp [R₁]; linarith only [hx_R1, hr]), hxin⟩
      have hb := hbar1 x hx_ann
      have hψ_ge : c_bar1 ≤
          ((‖x - c_Q‖ ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) /
            ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) := by
        rw [← dist_eq_norm]
        exact barrier1_ratio_ge hβ_pos hr hn_pos hρ₁_pos hρ₁_lo hρ₁_le128 hρ₁_lt_R₁ rfl
          dist_nonneg hx_R1
      have hQ1_le : (K / (2 * lam)) * (R₁ ^ 2 - ‖x - c_Q‖ ^ 2) ≤ m_in := by
        have hsq_le : R₁ ^ 2 - ‖x - c_Q‖ ^ 2 ≤ R₁ ^ 2 := sub_le_self _ (sq_nonneg _)
        have hle1 : (K / (2 * lam)) * (R₁ ^ 2 - ‖x - c_Q‖ ^ 2) ≤ (K / (2 * lam)) * R₁ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have hle2 : (K / (2 * lam)) * R₁ ^ 2 ≤ m_in := by
          have h1 : (9 * T_b / (28 * c_bar1 * lam)) * K * r ≤ d := hd_gt1.le
          have hmul := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (7 * c_bar1 / (128 * T_b)) * r)
          have hL : (7 * c_bar1 / (128 * T_b)) * r * ((9 * T_b / (28 * c_bar1 * lam)) * K * r) =
              (K / (2 * lam)) * R₁ ^ 2 := by
            dsimp [R₁]; field_simp [hTb_pos.ne', hc1_pos.ne', hlam.ne']; ring
          have hR : (7 * c_bar1 / (128 * T_b)) * r * d = m_in := by
            dsimp [m_in, h]; ring
          rw [hL, hR] at hmul
          exact hmul
        exact hle1.trans hle2
      have hterm1 : c_bar1 * (h / T_b) ≤ (h / T_b) *
          (((‖x - c_Q‖ ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) /
            ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β))) := by
        rw [mul_comm c_bar1]
        exact mul_le_mul_of_nonneg_left hψ_ge (by positivity)
      have hhalf_eq : m_in = (1 / 2) * (c_bar1 * (h / T_b)) := by dsimp [m_in]; ring
      have hhb : (h / T_b) *
          (((‖x - c_Q‖ ^ 2 + ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β)) /
            ((2 * ρ₁ ^ 2) ^ (-β) - (R₁ ^ 2 + ρ₁ ^ 2) ^ (-β))) -
          (K / (2 * lam)) * (R₁ ^ 2 - ‖x - c_Q‖ ^ 2) ≤ q x := hb
      linarith only [hhb, hterm1, hQ1_le, hhalf_eq]
  -- Step 4: Barrier 2 centered at `p = y' + (r / 4) • e₀` with `R₂ = r / 4`, `ρ₂ = r / 32`.
  have hy_dist : dist y z₀ < r / 32 := (mem_halfBall.1 hy).1
  have hy_pos : 0 < y i₀ := (mem_halfBall.1 hy).2
  have hy_i₀_lt : y i₀ < r / 32 := by
    have hd1 : |y i₀ - z₀ i₀| ≤ dist y z₀ := by
      calc |y i₀ - z₀ i₀| = ‖(y - z₀) i₀‖ := by simp
        _ ≤ ‖y - z₀‖ := PiLp.norm_apply_le (y - z₀) i₀
        _ = dist y z₀ := (dist_eq_norm y z₀).symm
    rw [hz₀, sub_zero, abs_of_pos hy_pos] at hd1
    linarith only [hd1, hy_dist]
  let y' : EuclideanSpace ℝ (Fin (m + 1)) := y - (y i₀) • e₀
  have hy'_i₀ : y' i₀ = 0 := by simp [y', he₀_i₀]
  have hy'_dist : dist y' z₀ ≤ dist y z₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖y' - z₀‖ ^ 2 ≤ ‖y - z₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simpa [y', hz₀, he₀_i₀] using sq_nonneg (y i)
      · simp [y', e₀, hi]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  let p : EuclideanSpace ℝ (Fin (m + 1)) := y' + (r / 4) • e₀
  have hp_i₀ : p i₀ = r / 4 := by simp [p, hy'_i₀, he₀_i₀]
  have hp_cr : dist p c_r < r / 32 := by
    have heq : p - c_r = y' - z₀ := by dsimp [p, c_r]; abel
    rw [dist_eq_norm, heq, ← dist_eq_norm]
    exact lt_of_le_of_lt hy'_dist hy_dist
  let R₂ : ℝ := r / 4
  let ρ₂ : ℝ := r / 32
  have hρ₂_pos : 0 < ρ₂ := by dsimp [ρ₂]; linarith only [hr]
  have hρ₂_lt_R₂ : ρ₂ < R₂ := by dsimp [ρ₂, R₂]; linarith only [hr]
  have hp_sub_closed : closedBall p R₂ ⊆ closedHalfBall z₀ i₀ r := fun x hx ↦ by
    have hdx : dist x p ≤ r / 4 := mem_closedBall.1 hx
    refine mem_closedHalfBall.2 ⟨?_, ?_⟩
    · have ht1 : dist x z₀ ≤ dist x p + dist p z₀ := dist_triangle x p z₀
      have ht2 : dist p z₀ ≤ dist p c_r + dist c_r z₀ := dist_triangle p c_r z₀
      linarith only [ht1, ht2, hdx, hp_cr, hcr_dist, hr]
    · have hxi : |x i₀ - p i₀| ≤ dist x p := by
        calc |x i₀ - p i₀| = ‖(x - p) i₀‖ := by simp
          _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) i₀
          _ = dist x p := (dist_eq_norm x p).symm
      linarith only [(abs_le.1 hxi).1, hdx, hp_i₀]
  have hp_sub_open : ball p R₂ ⊆ halfBall z₀ i₀ r := fun x hx ↦ by
    have hdx : dist x p < r / 4 := mem_ball.1 hx
    refine mem_halfBall.2 ⟨?_, ?_⟩
    · have ht1 : dist x z₀ ≤ dist x p + dist p z₀ := dist_triangle x p z₀
      have ht2 : dist p z₀ ≤ dist p c_r + dist c_r z₀ := dist_triangle p c_r z₀
      linarith only [ht1, ht2, hdx, hp_cr, hcr_dist, hr]
    · have hxi : |x i₀ - p i₀| ≤ dist x p := by
        calc |x i₀ - p i₀| = ‖(x - p) i₀‖ := by simp
          _ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) i₀
          _ = dist x p := (dist_eq_norm x p).symm
      linarith only [(abs_le.1 hxi).1, hdx, hp_i₀]
  have hp_ρ_sub : closedBall p ρ₂ ⊆ closedBall c_r (r / 16) := fun x hx ↦ by
    rw [mem_closedBall]
    have hxp : dist x p ≤ r / 32 := mem_closedBall.1 hx
    have ht : dist x c_r ≤ dist x p + dist p c_r := dist_triangle x p c_r
    linarith only [ht, hxp, hp_cr]
  have hbar2 := barrier_rpow_pde_annulus p hρ₂_pos hρ₂_lt_R₂ hlam hK hmin_nn
    (ha.mono_set (fun x hx ↦ hp_sub_open hx.1))
    (hq_cont.mono (fun x hx ↦ hp_sub_closed hx.1))
    (hq_cd.mono (fun x hx ↦ hp_sub_open hx.1))
    (fun x hx ↦ hq_pde x (hp_sub_open hx.1))
    (fun x hx ↦ hq_nn x (hp_sub_closed (sphere_subset_closedBall hx)))
    (fun x hx ↦ hq_cr_ball x (hp_ρ_sub (sphere_subset_closedBall hx)))
  have hyp_norm : ‖y - p‖ = R₂ - y i₀ := by
    have heq : y - p = (y i₀ - R₂) • e₀ := by dsimp [p, y', R₂]; module
    rw [heq, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg (by dsimp [R₂]; linarith only [hy_i₀_lt, hr])]
    ring
  have hy_ann : y ∈ closedBall p R₂ \ ball p ρ₂ := by
    refine ⟨mem_closedBall.2 ?_, fun hlt ↦ ?_⟩
    · rw [dist_eq_norm, hyp_norm]; linarith only [hy_pos]
    · rw [mem_ball, dist_eq_norm, hyp_norm] at hlt
      dsimp [R₂, ρ₂] at hlt; linarith only [hlt, hy_i₀_lt, hr]
  have hb2 := hbar2 y hy_ann
  rw [hyp_norm] at hb2
  -- Evaluate Barrier 2 at `y` via `barrier2_ratio_ge`.
  let aval : ℝ := (R₂ - y i₀) ^ 2 + ρ₂ ^ 2
  let bval : ℝ := R₂ ^ 2 + ρ₂ ^ 2
  have hψ2_ge : c_bar2 * (y i₀ / r) ≤
      (aval ^ (-β) - bval ^ (-β)) / ((2 * ρ₂ ^ 2) ^ (-β) - bval ^ (-β)) :=
    barrier2_ratio_ge hβ_pos hr hy_pos hy_i₀_lt
  have hQ2_le : (K / (2 * lam)) * (R₂ ^ 2 - (R₂ - y i₀) ^ 2) ≤ (K * r / (4 * lam)) * y i₀ := by
    have heq : R₂ ^ 2 - (R₂ - y i₀) ^ 2 = y i₀ * (2 * R₂ - y i₀) := by ring
    rw [heq]
    have h1 : y i₀ * (2 * R₂ - y i₀) ≤ y i₀ * (2 * R₂) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hy_pos.le) hy_pos.le
    calc (K / (2 * lam)) * (y i₀ * (2 * R₂ - y i₀))
        ≤ (K / (2 * lam)) * (y i₀ * (2 * R₂)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (K * r / (4 * lam)) * y i₀ := by dsimp [R₂]; ring
  have hmψ_ge : δ_bh * d * y i₀ ≤
      m_in * ((aval ^ (-β) - bval ^ (-β)) / ((2 * ρ₂ ^ 2) ^ (-β) - bval ^ (-β))) := by
    have h1 : m_in * (c_bar2 * (y i₀ / r)) = (7 * c_bar1 * c_bar2 / (128 * T_b)) * d * y i₀ := by
      dsimp [m_in, h]; field_simp [hTb_pos.ne', hr.ne']; ring
    calc δ_bh * d * y i₀
        ≤ (7 * c_bar1 * c_bar2 / (128 * T_b)) * d * y i₀ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hδ_le_prod hd.le) hy_pos.le
      _ = m_in * (c_bar2 * (y i₀ / r)) := h1.symm
      _ ≤ m_in * ((aval ^ (-β) - bval ^ (-β)) / ((2 * ρ₂ ^ 2) ^ (-β) - bval ^ (-β))) :=
            mul_le_mul_of_nonneg_left hψ2_ge hmin_nn
  have hC_ge_q : 1 / (4 * lam) ≤ C_step := by
    dsimp [C_step]
    have h1 : 0 ≤ T_b / (56 * ε₀ * lam) := by positivity
    have h2 : 0 ≤ 9 * T_b / (28 * c_bar1 * lam) := by positivity
    linarith only [h1, h2]
  have hQ_step : (K * r / (4 * lam)) * y i₀ ≤ C_step * K * r * y i₀ := by
    calc (K * r / (4 * lam)) * y i₀ = (1 / (4 * lam)) * (K * r * y i₀) := by ring
      _ ≤ C_step * (K * r * y i₀) :=
            mul_le_mul_of_nonneg_right hC_ge_q (by positivity)
      _ = C_step * K * r * y i₀ := by ring
  have hb2' : m_in * ((aval ^ (-β) - bval ^ (-β)) / ((2 * ρ₂ ^ 2) ^ (-β) - bval ^ (-β))) -
      (K / (2 * lam)) * (R₂ ^ 2 - (R₂ - y i₀) ^ 2) ≤ q y := hb2
  have hgoal_eq : (δ_bh * d - C_step * K * r) * y i₀ =
      δ_bh * d * y i₀ - C_step * K * r * y i₀ := by ring
  rw [hgoal_eq]
  linarith only [hb2', hmψ_ge, hQ2_le, hQ_step]

/-- One dyadic oscillation contraction step from scale `r` to `r / 64`: shrinks the bracket
`[m_lo, M_hi]` on `w y / y i₀` so that `M' - m' ≤ (1 - δ_bh) * (M_hi - m_lo) + C_step * K * r`. -/
private lemma boundary_harnack_osc_step {m : ℕ} {lam Lam C ε ε₀ : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hC : 0 < C) (hε : 0 < ε) (hε₀ : 0 < ε₀)
    (hPower :
      ∀ ⦃lam' Lam' R' : ℝ⦄ ⦃k : ℤ⦄ ⦃jm : Fin (m + 1) → ℤ⦄ ⦃c : EuclideanSpace ℝ (Fin (m + 1))⦄
        ⦃a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ⦄
        ⦃u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ⦄,
        c = WithLp.toLp 2 (fun i ↦ ((jm i : ℝ) + 2⁻¹) * 2 ^ k) →
        4 * 2 ^ k * √(Fintype.card (Fin (m + 1))) ≤ R' →
        UniformlyEllipticOn (ball c R') a lam' Lam' → Lam' ≤ (Lam / lam) * lam' →
        ContinuousOn u (closedBall c R') → ContDiffOn ℝ 2 u (ball c R') →
        (∀ x ∈ closedBall c R', 0 ≤ u x) →
        (∀ x ∈ ball c R', ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f x) →
        ENNReal.ofReal R' * eLpNorm (fun x ↦ (f x)⁺) (Fintype.card (Fin (m + 1)))
          (volume.restrict (ball c R')) ≤ ENNReal.ofReal (ε₀ * lam') →
        (∃ x ∈ ball c (2 * 2 ^ k * √(Fintype.card (Fin (m + 1)))), u x ≤ 1) →
        ∀ ⦃t : ℝ⦄, 0 < t → volume ({x | t ≤ u x} ∩ WithLp.ofLp ⁻¹' dyadicCube k jm) ≤
          ENNReal.ofReal (C * t ^ (-ε)) *
            volume (WithLp.ofLp ⁻¹' dyadicCube k jm : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (i₀ : Fin (m + 1)) {z₀ : EuclideanSpace ℝ (Fin (m + 1))} (hz₀ : z₀ i₀ = 0)
    {r K m_lo M_hi : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hmM : m_lo ≤ M_hi)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (ha : UniformlyEllipticOn (halfBall z₀ i₀ r) a lam Lam)
    (hw_cont : ContinuousOn w (closedHalfBall z₀ i₀ r))
    (hw_cd : ContDiffOn ℝ 2 w (halfBall z₀ i₀ r))
    (hw_bnd : ∀ y ∈ closedHalfBall z₀ i₀ r, m_lo * y i₀ ≤ w y ∧ w y ≤ M_hi * y i₀)
    (hw_pde : ∀ x ∈ halfBall z₀ i₀ r,
      |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a x i j * fderiv ℝ (fderiv ℝ w) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) :
    ∃ m' M' : ℝ, m_lo ≤ m' ∧ m' ≤ M' ∧ M' ≤ M_hi ∧
      (∀ y ∈ closedHalfBall z₀ i₀ (r / 64), m' * y i₀ ≤ w y ∧ w y ≤ M' * y i₀) ∧
      M' - m' ≤ (1 - bhDelta m lam Lam C ε) * (M_hi - m_lo) +
        bhCstep m lam Lam C ε ε₀ * K * r := by
  let δ_bh : ℝ := bhDelta m lam Lam C ε
  let C_step : ℝ := bhCstep m lam Lam C ε ε₀
  have hTb_pos : 0 < bhTb C ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc1_pos : 0 < bhCbar1 m lam Lam := bhCbar1_pos m lam Lam
  have hc2_pos : 0 < bhCbar2 m lam Lam := bhCbar2_pos m lam Lam
  have hCstep_nn : 0 ≤ C_step := by dsimp [C_step, bhCstep]; positivity
  have hδ_pos : 0 < δ_bh := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ_bh ≤ 1 / 2 := min_le_left _ _
  set d : ℝ := M_hi - m_lo
  rcases eq_or_lt_of_le (sub_nonneg.2 hmM) with hd0 | hd_pos
  · refine ⟨m_lo, M_hi, le_rfl, hmM, le_rfl,
      fun y hy ↦ hw_bnd y (closedHalfBall_subset_closedHalfBall (by linarith only [hr]) hy), ?_⟩
    have h0 : d = 0 := hd0.symm
    rw [← hd0, h0, mul_zero, zero_add]
    exact mul_nonneg (mul_nonneg hCstep_nn hK) hr.le
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
  let c_r : EuclideanSpace ℝ (Fin (m + 1)) := z₀ + (r / 4) • e₀
  let B_s : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball c_r (r / 32)
  let q₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ w y - m_lo * y i₀
  let q₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ M_hi * y i₀ - w y
  set h : ℝ := (7 / 64 : ℝ) * d * r
  have hcr_i₀ : c_r i₀ = r / 4 := by simp [c_r, hz₀, e₀]
  have hcov : B_s ⊆ ({y | h ≤ q₁ y} ∩ B_s) ∪ ({y | h ≤ q₂ y} ∩ B_s) := fun y hy ↦ by
    have hdy : |y i₀ - c_r i₀| ≤ dist y c_r := by
      calc |y i₀ - c_r i₀| = ‖(y - c_r) i₀‖ := by simp
        _ ≤ ‖y - c_r‖ := PiLp.norm_apply_le (y - c_r) i₀
        _ = dist y c_r := (dist_eq_norm y c_r).symm
    have hyi : 7 * r / 32 < y i₀ := by linarith [(abs_le.1 hdy).1, mem_ball.1 hy, hcr_i₀]
    have hsum : q₁ y + q₂ y = d * y i₀ := by dsimp [q₁, q₂, d]; ring
    have h2h : 2 * h < q₁ y + q₂ y := by
      rw [hsum]; dsimp [h]; nlinarith
    rcases le_or_gt h (q₁ y) with h1 | h1
    · exact Or.inl ⟨h1, hy⟩
    · exact Or.inr ⟨by change h ≤ q₂ y; linarith only [h2h, h1], hy⟩
  have hBs_fin : volume B_s ≠ ∞ := measure_ball_lt_top.ne
  have h1_fin : volume ({y | h ≤ q₁ y} ∩ B_s) ≠ ∞ :=
    ne_top_of_le_ne_top hBs_fin (measure_mono inter_subset_right)
  have h2_fin : volume ({y | h ≤ q₂ y} ∩ B_s) ≠ ∞ :=
    ne_top_of_le_ne_top hBs_fin (measure_mono inter_subset_right)
  have hdich : ENNReal.ofReal (1 / 2 : ℝ) * volume B_s ≤ volume ({y | h ≤ q₁ y} ∩ B_s) ∨
      ENNReal.ofReal (1 / 2 : ℝ) * volume B_s ≤ volume ({y | h ≤ q₂ y} ∩ B_s) := by
    have hle : volume B_s ≤ volume ({y | h ≤ q₁ y} ∩ B_s) + volume ({y | h ≤ q₂ y} ∩ B_s) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    have hle_r := (ENNReal.toReal_le_toReal hBs_fin (ENNReal.add_ne_top.2 ⟨h1_fin, h2_fin⟩)).2 hle
    rw [ENNReal.toReal_add h1_fin h2_fin] at hle_r
    have hhalf : (1 / 2 : ℝ) * (volume B_s).toReal ≤ (volume ({y | h ≤ q₁ y} ∩ B_s)).toReal ∨
        (1 / 2 : ℝ) * (volume B_s).toReal ≤ (volume ({y | h ≤ q₂ y} ∩ B_s)).toReal := by
      by_contra hboth
      push Not at hboth
      linarith
    rcases hhalf with h1 | h2
    · left
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.toReal_mul] at h1
      exact (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBs_fin) h1_fin).1 h1
    · right
      rw [← ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.toReal_mul] at h2
      exact (ENNReal.toReal_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBs_fin) h2_fin).1 h2
  have hcoord_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y i₀) :=
    (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).contDiff
  have hopen_hb : IsOpen (halfBall z₀ i₀ r) := isOpen_halfBall z₀ i₀ r
  set s : ℝ := max 0 (δ_bh * d - C_step * K * r)
  have hs_nn : 0 ≤ s := le_max_left _ _
  have hs_le : s ≤ d := max_le hd_pos.le (by
    have h1 : δ_bh * d ≤ (1 / 2) * d := mul_le_mul_of_nonneg_right hδ_le_half hd_pos.le
    have h2 : 0 ≤ C_step * K * r := mul_nonneg (mul_nonneg hCstep_nn hK) hr.le
    linarith only [h1, h2, hd_pos])
  have hs_ge : δ_bh * d - C_step * K * r ≤ s := le_max_right _ _
  rcases hdich with h1 | h2
  · have hq1_cont : ContinuousOn q₁ (closedHalfBall z₀ i₀ r) :=
      hw_cont.sub (continuousOn_const.mul (PiLp.continuous_apply 2 _ i₀).continuousOn)
    have hq1_cd : ContDiffOn ℝ 2 q₁ (halfBall z₀ i₀ r) :=
      hw_cd.sub (contDiffOn_const.mul hcoord_cd.contDiffOn)
    have hq1_nn : ∀ x ∈ closedHalfBall z₀ i₀ r, 0 ≤ q₁ x := fun x hx ↦
      sub_nonneg.2 (hw_bnd x hx).1
    have hq1_pde : ∀ x ∈ halfBall z₀ i₀ r,
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ q₁) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K := fun x hx ↦ by
      have hD2 : fderiv ℝ (fderiv ℝ q₁) x = fderiv ℝ (fderiv ℝ w) x := by
        have hf1 : fderiv ℝ q₁ =ᶠ[𝓝 x] fun z ↦
            fderiv ℝ w z -
              m_lo • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) := by
          filter_upwards [hopen_hb.mem_nhds hx] with z hz
          have hdw : DifferentiableAt ℝ w z :=
            (hw_cd.contDiffAt (hopen_hb.mem_nhds hz)).differentiableAt (by norm_num)
          have hdl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ m_lo * y i₀)
              (m_lo • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) z :=
            (m_lo • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)).hasFDerivAt
          exact (hdw.hasFDerivAt.sub hdl).fderiv
        rw [hf1.fderiv_eq (𝕜 := ℝ)]
        have hw2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
          ((hw_cd.fderiv_of_isOpen (m := 1) hopen_hb (by norm_num)).contDiffAt
            (hopen_hb.mem_nhds hx)).differentiableAt (by norm_num)
        exact (hw2.hasFDerivAt.sub_const _).fderiv
      rw [hD2]
      exact (abs_le.1 (hw_pde x hx)).2
    have hlow := boundary_harnack_lower_step hlam hLam hC hε hε₀ hPower i₀ hz₀ hr hK hd_pos
      ha hq1_cont hq1_cd hq1_nn hq1_pde h1
    refine ⟨m_lo + s, M_hi, by linarith only [hs_nn], by dsimp [d] at hs_le; linarith only [hs_le],
      le_rfl, ?_, by
        have hd_eq : d = M_hi - m_lo := rfl
        have heq : (1 - δ_bh) * (M_hi - m_lo) = d - δ_bh * d := by dsimp [d]; ring
        linarith only [hs_ge, hd_eq, heq]⟩
    intro y hy
    have hy_big : y ∈ closedHalfBall z₀ i₀ r :=
      closedHalfBall_subset_closedHalfBall (by linarith only [hr]) hy
    refine ⟨?_, (hw_bnd y hy_big).2⟩
    rcases eq_or_lt_of_le (mem_closedHalfBall.1 hy).2 with hy0 | hypos
    · have h0 : w y = 0 := by
        have hb := hw_bnd y hy_big
        rw [← hy0, mul_zero, mul_zero] at hb
        linarith only [hb.1, hb.2]
      rw [← hy0, mul_zero, h0]
    · have hy_hb : y ∈ halfBall z₀ i₀ (r / 32) :=
        mem_halfBall.2 ⟨lt_of_le_of_lt (mem_closedHalfBall.1 hy).1 (by linarith only [hr]), hypos⟩
      have hlo1 := hlow y hy_hb
      have hlo2 : 0 ≤ q₁ y := hq1_nn y hy_big
      have hs_mul : s * y i₀ ≤ q₁ y := by
        rcases max_choice 0 (δ_bh * d - C_step * K * r) with hmax | hmax
        · rw [show s = 0 from hmax, zero_mul]; exact hlo2
        · rw [show s = δ_bh * d - C_step * K * r from hmax]; exact hlo1
      dsimp [q₁] at hs_mul
      have hrew : (m_lo + s) * y i₀ = m_lo * y i₀ + s * y i₀ := by ring
      linarith only [hs_mul, hrew]
  · have hq2_cont : ContinuousOn q₂ (closedHalfBall z₀ i₀ r) :=
      (continuousOn_const.mul (PiLp.continuous_apply 2 _ i₀).continuousOn).sub hw_cont
    have hq2_cd : ContDiffOn ℝ 2 q₂ (halfBall z₀ i₀ r) :=
      (contDiffOn_const.mul hcoord_cd.contDiffOn).sub hw_cd
    have hq2_nn : ∀ x ∈ closedHalfBall z₀ i₀ r, 0 ≤ q₂ x := fun x hx ↦
      sub_nonneg.2 (hw_bnd x hx).2
    have hq2_pde : ∀ x ∈ halfBall z₀ i₀ r,
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ q₂) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K := fun x hx ↦ by
      have hD2 : fderiv ℝ (fderiv ℝ q₂) x = -fderiv ℝ (fderiv ℝ w) x := by
        have hf1 : fderiv ℝ q₂ =ᶠ[𝓝 x] fun z ↦
            M_hi • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) -
              fderiv ℝ w z := by
          filter_upwards [hopen_hb.mem_nhds hx] with z hz
          have hdw : DifferentiableAt ℝ w z :=
            (hw_cd.contDiffAt (hopen_hb.mem_nhds hz)).differentiableAt (by norm_num)
          have hdl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ M_hi * y i₀)
              (M_hi • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) z :=
            (M_hi • (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)).hasFDerivAt
          exact (hdl.sub hdw.hasFDerivAt).fderiv
        rw [hf1.fderiv_eq (𝕜 := ℝ)]
        have hw2 : DifferentiableAt ℝ (fderiv ℝ w) x :=
          ((hw_cd.fderiv_of_isOpen (m := 1) hopen_hb (by norm_num)).contDiffAt
            (hopen_hb.mem_nhds hx)).differentiableAt (by norm_num)
        exact (hw2.hasFDerivAt.const_sub _).fderiv
      rw [hD2]
      simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
      linarith [(abs_le.1 (hw_pde x hx)).1]
    have hlow := boundary_harnack_lower_step hlam hLam hC hε hε₀ hPower i₀ hz₀ hr hK hd_pos
      ha hq2_cont hq2_cd hq2_nn hq2_pde h2
    refine ⟨m_lo, M_hi - s, le_rfl, by dsimp [d] at hs_le; linarith only [hs_le],
      by linarith only [hs_nn], ?_, by
        have hd_eq : d = M_hi - m_lo := rfl
        have heq : (1 - δ_bh) * (M_hi - m_lo) = d - δ_bh * d := by dsimp [d]; ring
        linarith only [hs_ge, hd_eq, heq]⟩
    intro y hy
    have hy_big : y ∈ closedHalfBall z₀ i₀ r :=
      closedHalfBall_subset_closedHalfBall (by linarith only [hr]) hy
    refine ⟨(hw_bnd y hy_big).1, ?_⟩
    rcases eq_or_lt_of_le (mem_closedHalfBall.1 hy).2 with hy0 | hypos
    · have h0 : w y = 0 := by
        have hb := hw_bnd y hy_big
        rw [← hy0, mul_zero, mul_zero] at hb
        linarith only [hb.1, hb.2]
      rw [← hy0, mul_zero, h0]
    · have hy_hb : y ∈ halfBall z₀ i₀ (r / 32) :=
        mem_halfBall.2 ⟨lt_of_le_of_lt (mem_closedHalfBall.1 hy).1 (by linarith only [hr]), hypos⟩
      have hlo1 := hlow y hy_hb
      have hlo2 : 0 ≤ q₂ y := hq2_nn y hy_big
      have hs_mul : s * y i₀ ≤ q₂ y := by
        rcases max_choice 0 (δ_bh * d - C_step * K * r) with hmax | hmax
        · rw [show s = 0 from hmax, zero_mul]; exact hlo2
        · rw [show s = δ_bh * d - C_step * K * r from hmax]; exact hlo1
      dsimp [q₂] at hs_mul
      have hrew : (M_hi - s) * y i₀ = M_hi * y i₀ - s * y i₀ := by ring
      linarith only [hs_mul, hrew]

end OscillationStep

section MainTheorems

/-- **Single-point Krylov boundary `C^{1,γ₁}` estimate.** Given uniform ellipticity constants
`0 < lam ≤ Lam`, there exist `γ₁ ∈ (0, 1)` and `C_bh > 0` depending only on `m, lam, Lam` such
that any solution `w` on `halfBall z₀ i₀ R` (`z₀ i₀ = 0`) with `|w y| ≤ C₀ * y i₀` and
`|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ w| ≤ K` admits a limiting normal slope `L` with `|L| ≤ C₀`,
`|w y / y i₀ - L| ≤ C_bh * (dist y z₀ / R) ^ γ₁ * (C₀ + K * R)` for all `y ∈ halfBall z₀ i₀ R`,
and `L = L'` whenever `t ↦ w (z₀ + t • e₀)` has right derivative `L'` at `0`. -/
theorem exists_krylov_boundary_point_c1gamma {m : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ γ₁ C_bh : ℝ, 0 < γ₁ ∧ γ₁ < 1 ∧ 0 < C_bh ∧
      ∀ (i₀ : Fin (m + 1)) {z₀ : EuclideanSpace ℝ (Fin (m + 1))} (_ : z₀ i₀ = 0)
        {R C₀ K : ℝ}, 0 < R → 0 ≤ C₀ → 0 ≤ K →
        ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
          {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
          UniformlyEllipticOn (halfBall z₀ i₀ R) a lam Lam →
          ContinuousOn w (closedHalfBall z₀ i₀ R) →
          ContDiffOn ℝ 2 w (halfBall z₀ i₀ R) →
          (∀ y ∈ closedHalfBall z₀ i₀ R, |w y| ≤ C₀ * y i₀) →
          (∀ x ∈ halfBall z₀ i₀ R,
            |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a x i j * fderiv ℝ (fderiv ℝ w) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) →
          ∃ L : ℝ, |L| ≤ C₀ ∧
            (∀ y ∈ halfBall z₀ i₀ R,
              |w y / y i₀ - L| ≤ C_bh * (dist y z₀ / R) ^ γ₁ * (C₀ + K * R)) ∧
            (∀ L' : ℝ,
              HasDerivWithinAt (fun t : ℝ ↦ w (z₀ + t • EuclideanSpace.single i₀ 1))
                L' (Ici 0) 0 → L = L') := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hLam
  have hκ_pos : 0 < Lam / lam := div_pos hLam_pos hlam
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPower⟩ :=
    exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := Fin (m + 1)) hκ_pos
  let δ_bh : ℝ := bhDelta m lam Lam C ε
  let C_step : ℝ := bhCstep m lam Lam C ε ε₀
  have hTb_pos : 0 < bhTb C ε := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc1_pos : 0 < bhCbar1 m lam Lam := bhCbar1_pos m lam Lam
  have hc2_pos : 0 < bhCbar2 m lam Lam := bhCbar2_pos m lam Lam
  have hδ_pos : 0 < δ_bh := lt_min (by norm_num) (by positivity)
  have hδ_le : δ_bh ≤ 1 / 2 := min_le_left _ _
  have hCstep_pos : 0 < C_step := by dsimp [C_step, bhCstep]; positivity
  let θ : ℝ := 1 - δ_bh
  have hθ_ge : 1 / 2 ≤ θ := by dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  let γ₁ : ℝ := -Real.log θ / Real.log 64
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hγ₁_pos : 0 < γ₁ := div_pos (neg_pos.2 (Real.log_neg hθ_pos hθ_lt1)) hlog64
  have hγ₁_lt1 : γ₁ < 1 := by
    have h1 : Real.log (1 / 64 : ℝ) < Real.log θ := Real.log_lt_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 64 : ℝ) = -Real.log 64 := by rw [one_div, Real.log_inv]
    dsimp [γ₁]; rw [div_lt_one hlog64]; linarith
  let C_bh : ℝ := max 4 (8 * C_step)
  have hCbh_pos : 0 < C_bh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨γ₁, C_bh, hγ₁_pos, hγ₁_lt1, hCbh_pos, ?_⟩
  intro i₀ z₀ hz₀ R C₀ K hR hC₀ hK a w ha hw_cont hw_cd hw_bnd hw_pde
  -- Build nested sequence `(m_j, M_j)` at scales `r_j = R / 64 ^ j`.
  let P_step : ℕ → ℝ × ℝ → Prop := fun j p ↦
    p.1 ≤ p.2 ∧ -C₀ ≤ p.1 ∧ p.2 ≤ C₀ ∧
      (∀ y ∈ closedHalfBall z₀ i₀ (R / (64 : ℝ) ^ j), p.1 * y i₀ ≤ w y ∧ w y ≤ p.2 * y i₀)
  have hstep_ex : ∀ j : ℕ, ∀ p : ℝ × ℝ, P_step j p →
      ∃ p' : ℝ × ℝ, P_step (j + 1) p' ∧ p.1 ≤ p'.1 ∧ p'.2 ≤ p.2 ∧
        p'.2 - p'.1 ≤ θ * (p.2 - p.1) + C_step * K * (R / (64 : ℝ) ^ j) := by
    intro j p hp
    have hrj : 0 < R / (64 : ℝ) ^ j := by positivity
    have hrj_le : R / (64 : ℝ) ^ j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    obtain ⟨m', M', hm_le, hmM, hM_le, hbr, hosc⟩ :=
      boundary_harnack_osc_step hlam hLam hC hε hε₀ hPower i₀ hz₀ hrj hK hp.1
        (ha.mono_set (halfBall_subset_halfBall hrj_le))
        (hw_cont.mono (closedHalfBall_subset_closedHalfBall hrj_le))
        (hw_cd.mono (halfBall_subset_halfBall hrj_le))
        hp.2.2.2 (fun x hx ↦ hw_pde x (halfBall_subset_halfBall hrj_le hx))
    have hrew : R / (64 : ℝ) ^ j / 64 = R / (64 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
    rw [hrew] at hbr
    exact ⟨(m', M'), ⟨hmM, hp.2.1.trans hm_le, hM_le.trans hp.2.2.1, hbr⟩, hm_le, hM_le, hosc⟩
  have h0 : P_step 0 (-C₀, C₀) := by
    refine ⟨by linarith, le_rfl, le_rfl, fun y hy ↦ ?_⟩
    rw [pow_zero, div_one] at hy
    have h := abs_le.1 (hw_bnd y hy)
    exact ⟨by linarith, h.2⟩
  let recPair : (j : ℕ) → {p : ℝ × ℝ // P_step j p} := fun j ↦
    Nat.rec (⟨(-C₀, C₀), h0⟩ : {p : ℝ × ℝ // P_step 0 p})
      (fun k cur ↦ ⟨(hstep_ex k cur.val cur.property).choose,
          (hstep_ex k cur.val cur.property).choose_spec.1⟩) j
  let mj : ℕ → ℝ := fun j ↦ (recPair j).val.1
  let Mj : ℕ → ℝ := fun j ↦ (recPair j).val.2
  have hmj_step : ∀ j : ℕ, mj j ≤ mj (j + 1) ∧ Mj (j + 1) ≤ Mj j ∧
      Mj (j + 1) - mj (j + 1) ≤ θ * (Mj j - mj j) + C_step * K * (R / (64 : ℝ) ^ j) := fun j ↦ by
    have hs := (hstep_ex j (recPair j).val (recPair j).property).choose_spec
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hmj_mono : Monotone mj := monotone_nat_of_le_succ fun j ↦ (hmj_step j).1
  have hMj_anti : Antitone Mj := antitone_nat_of_succ_le fun j ↦ (hmj_step j).2.1
  have hmj_le_Mj : ∀ j k : ℕ, mj j ≤ Mj k := fun j k ↦
    (hmj_mono (le_max_left j k)).trans
      (((recPair (max j k)).property.1).trans (hMj_anti (le_max_right j k)))
  have hmj_bnd : ∀ j : ℕ, -C₀ ≤ mj j ∧ Mj j ≤ C₀ := fun j ↦
    ⟨(recPair j).property.2.1, (recPair j).property.2.2.1⟩
  have hosc_ind : ∀ j : ℕ,
      Mj j - mj j ≤ θ ^ j * (2 * C₀) + (4 * C_step * K * R) * (θ ^ j - (1 / 64 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, add_zero, one_mul]
      change C₀ - (-C₀) ≤ 2 * C₀
      linarith
    | succ j ih =>
      have hst := (hmj_step j).2.2
      have hrew : R / (64 : ℝ) ^ j = R * (1 / 64 : ℝ) ^ j := by
        rw [one_div, inv_pow, div_eq_mul_inv]
      rw [hrew] at hst
      set B : ℝ := 4 * C_step * K * R
      have hB_nn : 0 ≤ B := by positivity
      have hC_le_B : C_step * K * R ≤ B * (θ - 1 / 64) := by
        have : (1 / 4 : ℝ) ≤ θ - 1 / 64 := by linarith
        dsimp [B]; nlinarith [mul_nonneg hCstep_pos.le (mul_nonneg hK hR.le)]
      have hpow_nn : 0 ≤ (1 / 64 : ℝ) ^ j := by positivity
      calc Mj (j + 1) - mj (j + 1)
          ≤ θ * (Mj j - mj j) + C_step * K * (R * (1 / 64 : ℝ) ^ j) := hst
        _ ≤ θ * (θ ^ j * (2 * C₀) + B * (θ ^ j - (1 / 64 : ℝ) ^ j)) +
              (B * (θ - 1 / 64)) * (1 / 64 : ℝ) ^ j := by
            have h1 := mul_le_mul_of_nonneg_left ih hθ_pos.le
            have h2 := mul_le_mul_of_nonneg_right hC_le_B hpow_nn
            linarith [show C_step * K * (R * (1 / 64 : ℝ) ^ j) =
              C_step * K * R * (1 / 64 : ℝ) ^ j by ring]
        _ = θ ^ (j + 1) * (2 * C₀) + B * (θ ^ (j + 1) - (1 / 64 : ℝ) ^ (j + 1)) := by
            rw [pow_succ', pow_succ']; ring
  have hosc_le : ∀ j : ℕ, Mj j - mj j ≤ θ ^ j * (2 * C₀ + 4 * C_step * K * R) := fun j ↦ by
    have h1 := hosc_ind j
    have h2 : 0 ≤ (4 * C_step * K * R) * (1 / 64 : ℝ) ^ j := by positivity
    linarith
  let L : ℝ := iSup mj
  have hba : BddAbove (range mj) :=
    ⟨C₀, by rintro _ ⟨j, rfl⟩; exact (hmj_le_Mj j 0).trans (hmj_bnd 0).2⟩
  have hL_ge : ∀ j : ℕ, mj j ≤ L := fun j ↦ le_ciSup hba j
  have hL_le : ∀ j : ℕ, L ≤ Mj j := fun j ↦ ciSup_le fun k ↦ hmj_le_Mj k j
  have hL_abs : |L| ≤ C₀ := abs_le.2 ⟨(hmj_bnd 0).1.trans (hL_ge 0), (hL_le 0).trans (hmj_bnd 0).2⟩
  have hL_est : ∀ y ∈ halfBall z₀ i₀ R,
      |w y / y i₀ - L| ≤ C_bh * (dist y z₀ / R) ^ γ₁ * (C₀ + K * R) := by
    intro y hy
    have hy_pos : 0 < y i₀ := (mem_halfBall.1 hy).2
    have hd_lt : dist y z₀ < R := (mem_halfBall.1 hy).1
    have hd_pos : 0 < dist y z₀ := by
      have h1 : |y i₀ - z₀ i₀| ≤ dist y z₀ := by
        calc |y i₀ - z₀ i₀| = ‖(y - z₀) i₀‖ := by simp
          _ ≤ ‖y - z₀‖ := PiLp.norm_apply_le (y - z₀) i₀
          _ = dist y z₀ := (dist_eq_norm y z₀).symm
      rw [hz₀, sub_zero, abs_of_pos hy_pos] at h1
      exact lt_of_lt_of_le hy_pos h1
    have hratio_gt1 : 1 < R / dist y z₀ := (one_lt_div hd_pos).2 hd_lt
    have hlog_pos : 0 < Real.logb 64 (R / dist y z₀) := Real.logb_pos (by norm_num) hratio_gt1
    let j : ℕ := ⌊Real.logb 64 (R / dist y z₀)⌋₊
    have hj_le : (64 : ℝ) ^ j ≤ R / dist y z₀ := by
      have h1 : (j : ℝ) ≤ Real.logb 64 (R / dist y z₀) := Nat.floor_le hlog_pos.le
      have h2 := (Real.le_logb_iff_rpow_le (by norm_num) (div_pos hR hd_pos)).1 h1
      rwa [Real.rpow_natCast] at h2
    have hj_lt : R / dist y z₀ < (64 : ℝ) ^ (j + 1) := by
      have h1 : Real.logb 64 (R / dist y z₀) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := (Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos hR hd_pos)).1 h1
      rwa [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
    have hy_in_j : y ∈ closedHalfBall z₀ i₀ (R / (64 : ℝ) ^ j) := by
      refine mem_closedHalfBall.2 ⟨?_, hy_pos.le⟩
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_div_iff₀ hd_pos).1 hj_le
    have hbr := (recPair j).property.2.2.2 y hy_in_j
    have hlo_div : mj j ≤ w y / y i₀ := (le_div_iff₀ hy_pos).2 hbr.1
    have hhi_div : w y / y i₀ ≤ Mj j := (div_le_iff₀ hy_pos).2 hbr.2
    have hdiff : |w y / y i₀ - L| ≤ Mj j - mj j := by
      rw [abs_le]; constructor <;> linarith only [hlo_div, hhi_div, hL_ge j, hL_le j]
    have hθ_pow : θ ^ (j + 1) = ((1 / (64 : ℝ) ^ (j + 1))) ^ γ₁ := by
      have hθ1 : θ = (1 / 64 : ℝ) ^ γ₁ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 64), one_div, Real.log_inv]
        dsimp [γ₁]
        rw [show -Real.log 64 * (-Real.log θ / Real.log 64) = Real.log θ by
          field_simp [hlog64.ne']]
        exact (Real.exp_log hθ_pos).symm
      rw [hθ1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, one_div, ← inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hθj_le : θ ^ j ≤ 2 * (dist y z₀ / R) ^ γ₁ := by
      have hlt_inv : 1 / (64 : ℝ) ^ (j + 1) < dist y z₀ / R := by
        rw [div_lt_div_iff₀ (by positivity) hR, one_mul]
        exact (div_lt_iff₀ hd_pos).1 hj_lt |>.trans_eq (by ring)
      have h1 : θ ^ (j + 1) ≤ (dist y z₀ / R) ^ γ₁ := by
        rw [hθ_pow]
        exact Real.rpow_le_rpow (by positivity) hlt_inv.le hγ₁_pos.le
      rw [pow_succ'] at h1
      have hθ_inv : θ⁻¹ ≤ 2 := by
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hθ_ge
        linarith only [hinv]
      calc θ ^ j = θ⁻¹ * (θ * θ ^ j) := by field_simp [hθ_pos.ne']
        _ ≤ 2 * (dist y z₀ / R) ^ γ₁ :=
            mul_le_mul hθ_inv h1 (by positivity) (by norm_num)
    have hscale : 2 * (2 * C₀ + 4 * C_step * K * R) ≤ C_bh * (C₀ + K * R) := by
      have h4 : 4 ≤ C_bh := le_max_left _ _
      have h8 : 8 * C_step ≤ C_bh := le_max_right _ _
      have hKR : 0 ≤ K * R := mul_nonneg hK hR.le
      have h1 : 4 * C₀ ≤ C_bh * C₀ := mul_le_mul_of_nonneg_right h4 hC₀
      have h2 : (8 * C_step) * (K * R) ≤ C_bh * (K * R) := mul_le_mul_of_nonneg_right h8 hKR
      have heq1 : 2 * (2 * C₀ + 4 * C_step * K * R) = 4 * C₀ + (8 * C_step) * (K * R) := by ring
      have heq2 : C_bh * (C₀ + K * R) = C_bh * C₀ + C_bh * (K * R) := by ring
      linarith only [h1, h2, heq1, heq2]
    calc |w y / y i₀ - L| ≤ Mj j - mj j := hdiff
      _ ≤ θ ^ j * (2 * C₀ + 4 * C_step * K * R) := hosc_le j
      _ ≤ (2 * (dist y z₀ / R) ^ γ₁) * (2 * C₀ + 4 * C_step * K * R) :=
            mul_le_mul_of_nonneg_right hθj_le (by positivity)
      _ = (dist y z₀ / R) ^ γ₁ * (2 * (2 * C₀ + 4 * C_step * K * R)) := by ring
      _ ≤ (dist y z₀ / R) ^ γ₁ * (C_bh * (C₀ + K * R)) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = C_bh * (dist y z₀ / R) ^ γ₁ * (C₀ + K * R) := by ring
  refine ⟨L, hL_abs, hL_est, fun L' hderiv ↦ ?_⟩
  -- Uniqueness: compare `w (z₀ + t • e₀) / t → L'` with `→ L` as `t → 0⁺`.
  have hw0 : w z₀ = 0 := by
    have h := hw_bnd z₀ (mem_closedHalfBall.2 ⟨mem_closedBall_self hR.le, hz₀.symm.le⟩)
    rw [hz₀, mul_zero] at h
    exact abs_nonpos_iff.1 h
  have htend_L' : Tendsto (fun t : ℝ ↦ w (z₀ + t • EuclideanSpace.single i₀ 1) / t)
      (𝓝[>] 0) (𝓝 L') := by
    have h : Tendsto (slope (fun t : ℝ ↦ w (z₀ + t • EuclideanSpace.single i₀ 1)) 0)
        (𝓝[>] 0) (𝓝 L') :=
      (hasDerivWithinAt_iff_tendsto_slope.1 hderiv).mono_left
        (nhdsWithin_mono 0 fun t ht ↦ ⟨ht.le, ht.ne'⟩)
    exact h.congr fun t ↦ by simp [slope_def_field, hw0]
  have htend_L : Tendsto (fun t : ℝ ↦ w (z₀ + t • EuclideanSpace.single i₀ 1) / t)
      (𝓝[>] 0) (𝓝 L) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    let η : ℝ := min (R / 2) (R * (δ / (2 * (C_bh * (C₀ + K * R) + 1))) ^ (γ₁⁻¹))
    have hM_pos : 0 < C_bh * (C₀ + K * R) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hCbh_pos.le (add_nonneg hC₀ (mul_nonneg hK hR.le)))
        zero_lt_one
    have hη_pos : 0 < η := lt_min (by positivity)
      (mul_pos hR (Real.rpow_pos_of_pos (div_pos hδ (by linarith only [hM_pos])) _))
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_lt_R : t < R := ht.2.trans_le ((min_le_left _ _).trans (by linarith only [hR]))
    let y : EuclideanSpace ℝ (Fin (m + 1)) := z₀ + t • EuclideanSpace.single i₀ 1
    have hy_dist : dist y z₀ = t := by
      rw [dist_eq_norm, show y - z₀ = t • EuclideanSpace.single i₀ (1 : ℝ) by dsimp [y]; abel,
        norm_smul, Real.norm_of_nonneg ht_pos.le, PiLp.norm_single, norm_one, mul_one]
    have hy_i₀ : y i₀ = t := by simp [y, hz₀]
    have hy_mem : y ∈ halfBall z₀ i₀ R :=
      mem_halfBall.2 ⟨by rwa [hy_dist], by rwa [hy_i₀]⟩
    have he := hL_est y hy_mem
    rw [hy_dist, hy_i₀] at he
    rw [Real.dist_eq]
    have hpow_lt : (t / R) ^ γ₁ < δ / (2 * (C_bh * (C₀ + K * R) + 1)) := by
      have ht_le : t / R < (δ / (2 * (C_bh * (C₀ + K * R) + 1))) ^ (γ₁⁻¹) := by
        rw [div_lt_iff₀ hR]
        exact ht.2.trans_le (min_le_right _ _) |>.trans_eq (mul_comm _ _)
      have h1 := Real.rpow_lt_rpow (div_nonneg ht_pos.le hR.le) ht_le hγ₁_pos
      have h2 : ((δ / (2 * (C_bh * (C₀ + K * R) + 1))) ^ (γ₁⁻¹)) ^ γ₁ =
          δ / (2 * (C_bh * (C₀ + K * R) + 1)) := by
        rw [← Real.rpow_mul (div_nonneg hδ.le (by linarith only [hM_pos])),
          inv_mul_cancel₀ hγ₁_pos.ne', Real.rpow_one]
      rwa [h2] at h1
    have h1 : C_bh * (t / R) ^ γ₁ * (C₀ + K * R) = (C_bh * (C₀ + K * R)) * (t / R) ^ γ₁ := by ring
    calc |w y / t - L| ≤ (C_bh * (C₀ + K * R)) * (t / R) ^ γ₁ := by rw [← h1]; exact he
      _ < (C_bh * (C₀ + K * R) + 1) * (δ / (2 * (C_bh * (C₀ + K * R) + 1))) := by
            have hle1 : (C_bh * (C₀ + K * R)) * (t / R) ^ γ₁ ≤
                (C_bh * (C₀ + K * R) + 1) * (t / R) ^ γ₁ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (Real.rpow_nonneg (div_nonneg ht_pos.le hR.le) γ₁)
            exact hle1.trans_lt (mul_lt_mul_of_pos_left hpow_lt hM_pos)
      _ = δ / 2 := by
            have hne : C_bh * (C₀ + K * R) + 1 ≠ 0 := hM_pos.ne'
            field_simp [hne]
      _ < δ := by linarith only [hδ]
  exact tendsto_nhds_unique htend_L htend_L'

/-- **Flat-boundary Krylov `C^{1,γ₁}` Hölder theorem.** Given uniform ellipticity constants
`0 < lam ≤ Lam`, there exist `γ₁ ∈ (0, 1)` and `C_H > 0` depending only on `m, lam, Lam` such
that any solution `w` on `halfBall z_c i₀ R` (`z_c i₀ = 0`) with `|w y| ≤ C₀ * y i₀` and
`|∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼ w| ≤ K` admits a normal-derivative trace `a_bnd` on `ball z_c (R / 2) ∩ {z i₀ = 0}`
which is globally `C^{0,γ₁}` with constant `C_H * (C₀ + K * R) / R ^ γ₁`. -/
theorem exists_krylov_boundary_c1gamma {m : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ γ₁ C_H : ℝ, 0 < γ₁ ∧ γ₁ < 1 ∧ 0 < C_H ∧
      ∀ (i₀ : Fin (m + 1)) {z_c : EuclideanSpace ℝ (Fin (m + 1))} (_ : z_c i₀ = 0)
        {R C₀ K : ℝ}, 0 < R → 0 ≤ C₀ → 0 ≤ K →
        ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
          {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
          UniformlyEllipticOn (halfBall z_c i₀ R) a lam Lam →
          ContinuousOn w (closedHalfBall z_c i₀ R) →
          ContDiffOn ℝ 2 w (halfBall z_c i₀ R) →
          (∀ y ∈ closedHalfBall z_c i₀ R, |w y| ≤ C₀ * y i₀) →
          (∀ x ∈ halfBall z_c i₀ R,
            |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              a x i j * fderiv ℝ (fderiv ℝ w) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K) →
          ∃ a_bnd : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
            (∀ z ∈ ball z_c (R / 2), z i₀ = 0 → |a_bnd z| ≤ C₀) ∧
            (∀ z ∈ ball z_c (R / 2), z i₀ = 0 → ∀ y ∈ halfBall z i₀ (R / 2),
              |w y / y i₀ - a_bnd z| ≤ C_H * (dist y z / R) ^ γ₁ * (C₀ + K * R)) ∧
            (∀ z₁ ∈ ball z_c (R / 2), z₁ i₀ = 0 → ∀ z₂ ∈ ball z_c (R / 2), z₂ i₀ = 0 →
              |a_bnd z₁ - a_bnd z₂| ≤ C_H * (dist z₁ z₂ / R) ^ γ₁ * (C₀ + K * R)) ∧
            (∀ z ∈ ball z_c (R / 2), z i₀ = 0 → ∀ L' : ℝ,
              HasDerivWithinAt (fun t : ℝ ↦ w (z + t • EuclideanSpace.single i₀ 1))
                L' (Ici 0) 0 → a_bnd z = L') := by
  classical
  obtain ⟨γ₁, C_bh, hγ₁_pos, hγ₁_lt1, hCbh_pos, hpt⟩ :=
    exists_krylov_boundary_point_c1gamma (m := m) hlam hLam
  let C_H : ℝ := max 4 (4 * C_bh)
  have hCH_pos : 0 < C_H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨γ₁, C_H, hγ₁_pos, hγ₁_lt1, hCH_pos, ?_⟩
  intro i₀ z_c hzc R C₀ K hR hC₀ hK a w ha hw_cont hw_cd hw_bnd hw_pde
  have hR2 : 0 < R / 2 := by linarith only [hR]
  have hex : ∀ z : EuclideanSpace ℝ (Fin (m + 1)),
      z ∈ ball z_c (R / 2) ∧ z i₀ = 0 →
      ∃ L : ℝ, |L| ≤ C₀ ∧
        (∀ y ∈ halfBall z i₀ (R / 2),
          |w y / y i₀ - L| ≤ C_bh * (dist y z / (R / 2)) ^ γ₁ * (C₀ + K * (R / 2))) ∧
        (∀ L' : ℝ,
          HasDerivWithinAt (fun t : ℝ ↦ w (z + t • EuclideanSpace.single i₀ 1))
            L' (Ici 0) 0 → L = L') := by
    intro z ⟨hzb, hzi⟩
    have hsub_cl : closedHalfBall z i₀ (R / 2) ⊆ closedHalfBall z_c i₀ R := fun x hx ↦
      mem_closedHalfBall.2 ⟨(dist_triangle x z z_c).trans (by
        have h1 := (mem_closedHalfBall.1 hx).1
        have h2 := mem_ball.1 hzb
        linarith only [h1, h2]), (mem_closedHalfBall.1 hx).2⟩
    have hsub_op : halfBall z i₀ (R / 2) ⊆ halfBall z_c i₀ R := fun x hx ↦
      mem_halfBall.2 ⟨(dist_triangle x z z_c).trans_lt (by
        have h1 := (mem_halfBall.1 hx).1
        have h2 := mem_ball.1 hzb
        linarith only [h1, h2]), (mem_halfBall.1 hx).2⟩
    exact hpt i₀ hzi hR2 hC₀ hK (ha.mono_set hsub_op) (hw_cont.mono hsub_cl)
      (hw_cd.mono hsub_op) (fun y hy ↦ hw_bnd y (hsub_cl hy))
      (fun x hx ↦ hw_pde x (hsub_op hx))
  let a_bnd : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦
    if hz : z ∈ ball z_c (R / 2) ∧ z i₀ = 0 then (hex z hz).choose else 0
  have ha_spec : ∀ z ∈ ball z_c (R / 2), ∀ hzi : z i₀ = 0,
      |a_bnd z| ≤ C₀ ∧
        (∀ y ∈ halfBall z i₀ (R / 2),
          |w y / y i₀ - a_bnd z| ≤ C_bh * (dist y z / (R / 2)) ^ γ₁ * (C₀ + K * (R / 2))) ∧
        (∀ L' : ℝ,
          HasDerivWithinAt (fun t : ℝ ↦ w (z + t • EuclideanSpace.single i₀ 1))
            L' (Ici 0) 0 → a_bnd z = L') := fun z hzb hzi ↦ by
    have h1 : a_bnd z = (hex z ⟨hzb, hzi⟩).choose := by
      dsimp [a_bnd]; simp [hzb, hzi]
    rw [h1]
    exact (hex z ⟨hzb, hzi⟩).choose_spec
  have h2pow : (2 : ℝ) ^ γ₁ ≤ 2 := by
    calc (2 : ℝ) ^ γ₁ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ₁_lt1.le
      _ = 2 := Real.rpow_one 2
  refine ⟨a_bnd, fun z hzb hzi ↦ (ha_spec z hzb hzi).1, ?_, ?_,
    fun z hzb hzi L' hd ↦ (ha_spec z hzb hzi).2.2 L' hd⟩
  · intro z hzb hzi y hy
    have h := (ha_spec z hzb hzi).2.1 y hy
    have hdiv : dist y z / (R / 2) = 2 * (dist y z / R) := by ring
    rw [hdiv, Real.mul_rpow (by norm_num) (div_nonneg dist_nonneg hR.le)] at h
    have hKR : C₀ + K * (R / 2) ≤ C₀ + K * R := by nlinarith
    have h4C : 2 * C_bh ≤ C_H := by
      have hmax : 4 * C_bh ≤ C_H := le_max_right _ _
      linarith only [hmax, hCbh_pos]
    calc |w y / y i₀ - a_bnd z|
        ≤ C_bh * ((2 : ℝ) ^ γ₁ * (dist y z / R) ^ γ₁) * (C₀ + K * (R / 2)) := h
      _ ≤ C_bh * (2 * (dist y z / R) ^ γ₁) * (C₀ + K * R) := by
            have h1 : (2 : ℝ) ^ γ₁ * (dist y z / R) ^ γ₁ ≤ 2 * (dist y z / R) ^ γ₁ :=
              mul_le_mul_of_nonneg_right h2pow (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCbh_pos.le) hKR (by positivity)
              (by positivity)
      _ = (2 * C_bh) * (dist y z / R) ^ γ₁ * (C₀ + K * R) := by ring
      _ ≤ C_H * (dist y z / R) ^ γ₁ * (C₀ + K * R) := by
            gcongr
  · intro z₁ hz₁ h1i z₂ hz₂ h2i
    set δ := dist z₁ z₂
    rcases eq_or_lt_of_le (dist_nonneg (x := z₁) (y := z₂)) with hδ0 | hδ_pos
    · have heq : z₁ = z₂ := dist_eq_zero.1 hδ0.symm
      subst heq; simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hCH_pos.le (Real.rpow_nonneg (div_nonneg dist_nonneg hR.le) _))
        (by positivity)
    · by_cases hlt : δ < R / 2
      · let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i₀ 1
        have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
        have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
        let y : EuclideanSpace ℝ (Fin (m + 1)) := (1 / 2 : ℝ) • (z₁ + z₂) + (δ / 2) • e₀
        have hy_i₀ : y i₀ = δ / 2 := by simp [y, h1i, h2i, he₀_i₀]
        have hy_d1 : dist y z₁ ≤ δ := by
          rw [dist_eq_norm, show y - z₁ = (1 / 2 : ℝ) • (z₂ - z₁) + (δ / 2) • e₀ by
            dsimp [y]; module]
          calc ‖(1 / 2 : ℝ) • (z₂ - z₁) + (δ / 2) • e₀‖
              ≤ ‖(1 / 2 : ℝ) • (z₂ - z₁)‖ + ‖(δ / 2) • e₀‖ := norm_add_le _ _
            _ = (1 / 2) * dist z₂ z₁ + δ / 2 := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
                    Real.norm_of_nonneg (by linarith only [hδ_pos]), he₀_norm, mul_one,
                    ← dist_eq_norm]
            _ = δ := by rw [dist_comm]; ring
        have hy_d2 : dist y z₂ ≤ δ := by
          rw [dist_eq_norm, show y - z₂ = (1 / 2 : ℝ) • (z₁ - z₂) + (δ / 2) • e₀ by
            dsimp [y]; module]
          calc ‖(1 / 2 : ℝ) • (z₁ - z₂) + (δ / 2) • e₀‖
              ≤ ‖(1 / 2 : ℝ) • (z₁ - z₂)‖ + ‖(δ / 2) • e₀‖ := norm_add_le _ _
            _ = (1 / 2) * dist z₁ z₂ + δ / 2 := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
                    Real.norm_of_nonneg (by linarith only [hδ_pos]), he₀_norm, mul_one,
                    ← dist_eq_norm]
            _ = δ := by ring
        have hy_in1 : y ∈ halfBall z₁ i₀ (R / 2) :=
          mem_halfBall.2 ⟨hy_d1.trans_lt hlt, by rw [hy_i₀]; linarith only [hδ_pos]⟩
        have hy_in2 : y ∈ halfBall z₂ i₀ (R / 2) :=
          mem_halfBall.2 ⟨hy_d2.trans_lt hlt, by rw [hy_i₀]; linarith only [hδ_pos]⟩
        have h1 := (ha_spec z₁ hz₁ h1i).2.1 y hy_in1
        have h2 := (ha_spec z₂ hz₂ h2i).2.1 y hy_in2
        have hpow1 : (dist y z₁ / (R / 2)) ^ γ₁ ≤ 2 * (δ / R) ^ γ₁ := by
          have hle : dist y z₁ / (R / 2) ≤ 2 * (δ / R) := by
            calc dist y z₁ / (R / 2) ≤ δ / (R / 2) :=
                  div_le_div_of_nonneg_right hy_d1 hR2.le
              _ = 2 * (δ / R) := by ring
          calc (dist y z₁ / (R / 2)) ^ γ₁
              ≤ (2 * (δ / R)) ^ γ₁ := Real.rpow_le_rpow (by positivity) hle hγ₁_pos.le
            _ = (2 : ℝ) ^ γ₁ * (δ / R) ^ γ₁ := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (δ / R) ^ γ₁ := mul_le_mul_of_nonneg_right h2pow (by positivity)
        have hpow2 : (dist y z₂ / (R / 2)) ^ γ₁ ≤ 2 * (δ / R) ^ γ₁ := by
          have hle : dist y z₂ / (R / 2) ≤ 2 * (δ / R) := by
            calc dist y z₂ / (R / 2) ≤ δ / (R / 2) :=
                  div_le_div_of_nonneg_right hy_d2 hR2.le
              _ = 2 * (δ / R) := by ring
          calc (dist y z₂ / (R / 2)) ^ γ₁
              ≤ (2 * (δ / R)) ^ γ₁ := Real.rpow_le_rpow (by positivity) hle hγ₁_pos.le
            _ = (2 : ℝ) ^ γ₁ * (δ / R) ^ γ₁ := Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (δ / R) ^ γ₁ := mul_le_mul_of_nonneg_right h2pow (by positivity)
        have hKR : C₀ + K * (R / 2) ≤ C₀ + K * R := by nlinarith
        have h4C : 4 * C_bh ≤ C_H := le_max_right _ _
        calc |a_bnd z₁ - a_bnd z₂|
            = |(w y / y i₀ - a_bnd z₂) - (w y / y i₀ - a_bnd z₁)| := by congr 1; ring
          _ ≤ |w y / y i₀ - a_bnd z₂| + |w y / y i₀ - a_bnd z₁| := abs_sub _ _
          _ ≤ C_bh * (2 * (δ / R) ^ γ₁) * (C₀ + K * R) +
                C_bh * (2 * (δ / R) ^ γ₁) * (C₀ + K * R) := by
                have ha1 := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow1 hCbh_pos.le)
                  hKR (by positivity) (by positivity))
                have ha2 := h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hCbh_pos.le)
                  hKR (by positivity) (by positivity))
                linarith
          _ = (4 * C_bh) * (δ / R) ^ γ₁ * (C₀ + K * R) := by ring
          _ ≤ C_H * (δ / R) ^ γ₁ * (C₀ + K * R) := by gcongr
      · push Not at hlt
        have h1 : |a_bnd z₁| ≤ C₀ := (ha_spec z₁ hz₁ h1i).1
        have h2 : |a_bnd z₂| ≤ C₀ := (ha_spec z₂ hz₂ h2i).1
        have hratio : 1 / 2 ≤ δ / R := by
          rw [div_le_div_iff₀ (by norm_num) hR]; linarith
        have hpow : (1 / 2 : ℝ) ≤ (δ / R) ^ γ₁ := by
          calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (1 / 2 : ℝ) ^ γ₁ :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hγ₁_lt1.le
            _ ≤ (δ / R) ^ γ₁ := Real.rpow_le_rpow (by norm_num) hratio hγ₁_pos.le
        have h4 : 4 ≤ C_H := le_max_left _ _
        calc |a_bnd z₁ - a_bnd z₂|
            ≤ |a_bnd z₁| + |a_bnd z₂| := abs_sub _ _
          _ ≤ 2 * C₀ := by linarith
          _ = 4 * (1 / 2 : ℝ) * C₀ := by ring
          _ ≤ C_H * (δ / R) ^ γ₁ * (C₀ + K * R) := by
                have hKR : 0 ≤ K * R := mul_nonneg hK hR.le
                have h1' : 4 * (1 / 2 : ℝ) ≤ C_H * (δ / R) ^ γ₁ :=
                  mul_le_mul h4 hpow (by norm_num) hCH_pos.le
                exact mul_le_mul h1' (by linarith) hC₀ (by positivity)

end MainTheorems

end TauCeti.PDE

end
