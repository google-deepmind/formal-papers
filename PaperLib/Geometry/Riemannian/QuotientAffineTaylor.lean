/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.QuotientTaylorUpper

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Local Third-Order Taylor Expansion of Quotient-Affine Distance

This module under standard Lean axioms establishes the local third-order Taylor expansion of the
squared quotient-affine distance around `(C, C)` on `Matrix.PosDefMatrix n`:
$$d_Q(C_1, C_2)^2 = g^Q_C(C_1 - C_2, C_1 - C_2) +
  O\bigl(\|C_1 - C\|_F^3 + \|C_2 - C\|_F^3\bigr).$$

## Main declarations

* `Matrix.PosDefMatrix.exists_quotientAffineDist_sq_sub_quotientAffineMetric_le`: local
  third-order Taylor expansion of `quotientAffineDist C₁ C₂ ^ 2` around `(C, C)`.

## References

* Argyn Kuketayev, *Connecting Riemannian Geometry and Statistical Inference for Correlation
  Matrices*, arXiv:2608.27209 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open Matrix
open scoped MatrixOrder Topology

namespace Matrix

namespace PosDefMatrix

section QuotientTaylor

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma lower_bound_taylor_combine
    {c_vert cAlpha cE cCinv cH cC cBlin cHV K₁ δ₁ δ_lo cBeta p cR₂ : ℝ}
    {dC₁ dC₂ dBC dBC₁ dY dV dRB dH tr_HV tr_pert gQ dCBsq Nγ Nβ Nα R₁ R₂ S : ℝ}
    (hc_vert : 0 < c_vert) (hcAlpha : 0 ≤ cAlpha) (hcE : 0 < cE) (hcCinv : 0 ≤ cCinv)
    (hcH : 0 < cH) (hcC : 0 < cC) (hcBlin : 0 < cBlin) (hcHV : 0 < cHV) (hK₁ : 0 ≤ K₁)
    (hδ₁ : 0 < δ₁) (hcBeta : 0 < cBeta) (hcR₂ : 0 ≤ cR₂)
    (hdC₁_nn : 0 ≤ dC₁) (hdC₂_nn : 0 ≤ dC₂) (hdBC₁_nn : 0 ≤ dBC₁) (hdRB_nn : 0 ≤ dRB)
    (hdH_nn : 0 ≤ dH) (hdV_nn : 0 ≤ dV) (hNβ_nn : 0 ≤ Nβ)
    (hC₂ : dC₂ ≤ δ_lo) (hδ_1 : δ_lo ≤ 1)
    (hY_le : dY ≤ dC₁ + dC₂)
    (hH_Y : dH ≤ cH * dY) (hV_norm : dV ≤ p * cE * Nγ)
    (hRB_le_Nβ : dRB ≤ 2 * dC₂ * Nβ + cC * Nβ ^ 2) (hRB_split : dRB ≤ R₁ + R₂)
    (hR₂_bound : R₂ ≤ cR₂ * (dC₁ ^ 2 + dC₂ ^ 2))
    (hNβ_half : Nβ ≤ 1 / 2) (hNα_le : Nα ≤ p * cAlpha * dY)
    (hNβ_tri : Nβ ≤ Nγ + Nα) (hNγ_nn : 0 ≤ Nγ)
    (hNγ_le_δ₁ : Nγ ≤ (2 * cBeta + 1) * δ₁)
    (hδ₁_t : δ₁ * (64 * (K₁ + 1) * (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hS : 0 ≤ S)
    (hS_def : S = dC₁ ^ 3 + dC₂ ^ 3)
    (hB_tri : dBC ≤ p * cE * Nβ + dRB + dC₂)
    (hBC₁_tri : dBC₁ ≤ dH + dV + dRB)
    (hcBlin_def : cBlin = p * cE + 2 + cC) (hcHV_def : cHV = cH + p * cE + 2 + cC)
    (hp : 0 ≤ p)
    (htr_HV : gQ + c_vert * Nγ ^ 2 ≤ tr_HV)
    (hpert_12345 :
      2 * cCinv * dH * (2 * dC₂ * Nγ) +
      2 * cCinv * dH * (2 * cC * Nγ ^ 2) +
      2 * cCinv * (p * cE * Nγ) * R₁ +
      2 * cCinv * (p * cE * Nγ) * R₂ +
      cCinv * (R₁ + R₂) ^ 2 ≤
        (5 * c_vert / 8) * Nγ ^ 2 +
          ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
            (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
            4 * cCinv * cR₂ ^ 2) * S)
    (hR₁_def : R₁ = 2 * dC₂ * Nγ + 2 * cC * Nγ ^ 2)
    (hR₂ : 0 ≤ R₂)
    (hpert_le : |tr_pert| ≤ 2 * cCinv * (dH + dV) * dRB + cCinv * dRB ^ 2)
    (htr_CB : tr_HV + tr_pert - K₁ * (dC₁ + dBC) * dBC₁ ^ 2 ≤ dCBsq) :
    gQ - (4 * ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
      (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
      4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
      32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2) + 1) * S ≤
      dCBsq := by
  have hpert6 : 2 * cCinv * dH * R₂ ≤ 4 * cCinv * cH * cR₂ * S := by
    have h1 : dY * R₂ ≤ (dC₁ + dC₂) * (cR₂ * (dC₁ ^ 2 + dC₂ ^ 2)) :=
      (mul_le_mul_of_nonneg_right hY_le hR₂).trans
        (mul_le_mul_of_nonneg_left hR₂_bound (add_nonneg hdC₁_nn hdC₂_nn))
    have h2 : (dC₁ + dC₂) * (dC₁ ^ 2 + dC₂ ^ 2) ≤ 2 * S := by
      rw [hS_def]; nlinarith only [hdC₁_nn, hdC₂_nn, sq_nonneg (dC₁ - dC₂)]
    have h3 : 2 * cCinv * dH * R₂ ≤ 2 * cCinv * (cH * dY) * R₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_Y (by positivity)) hR₂
    calc
      2 * cCinv * dH * R₂ ≤ 2 * cCinv * cH * (dY * R₂) := by
        linarith only [h3, show 2 * cCinv * (cH * dY) * R₂ = 2 * cCinv * cH * (dY * R₂) by ring]
      _ ≤ 2 * cCinv * cH * ((dC₁ + dC₂) * (cR₂ * (dC₁ ^ 2 + dC₂ ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * cCinv * cH * cR₂ * ((dC₁ + dC₂) * (dC₁ ^ 2 + dC₂ ^ 2)) := by ring
      _ ≤ 2 * cCinv * cH * cR₂ * (2 * S) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * cCinv * cH * cR₂ * S := by ring
  let Z_sum := dC₁ + dC₂
  have hZ : 0 ≤ Z_sum := add_nonneg hdC₁_nn hdC₂_nn
  have hRB_lin : dRB ≤ (2 + cC) * Nβ := by
    have hC₂_1 : dC₂ ≤ 1 := by linarith only [hC₂, hδ_1]
    have h1 : 2 * dC₂ * Nβ ≤ 2 * Nβ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₂_1 zero_le_two) hNβ_nn
      linarith only [this]
    have h2 : cC * Nβ ^ 2 ≤ cC * Nβ := by
      have hsq_le : Nβ ^ 2 ≤ Nβ := by nlinarith only [hNβ_nn, hNβ_half]
      exact mul_le_mul_of_nonneg_left hsq_le hcC.le
    linarith only [hRB_le_Nβ, h1, h2]
  have hNβ_Z : Nβ ≤ Nγ + (p * cAlpha) * Z_sum := by
    have h1 : Nα ≤ (p * cAlpha) * Z_sum :=
      hNα_le.trans (mul_le_mul_of_nonneg_left hY_le (mul_nonneg hp hcAlpha))
    linarith only [hNβ_tri, h1]
  have hA_le2 : dC₁ + dBC ≤ (cBlin + 1) * Nγ + (cBlin + 1) * (p * cAlpha + 1) * Z_sum := by
    have hcoeff_nn : 0 ≤ p * cE + 2 + cC := by positivity
    have hmul := mul_le_mul_of_nonneg_left hNβ_Z hcoeff_nn
    have hrew : (cBlin + 1) * Nγ + (cBlin + 1) * (p * cAlpha + 1) * Z_sum =
        (p * cE + 2 + cC) * Nγ + Nγ +
          (p * cE + 2 + cC) * (p * cAlpha * Z_sum) +
          (p * cE + 2 + cC) * Z_sum + p * cAlpha * Z_sum + Z_sum := by
      rw [hcBlin_def]; ring
    have hpq_nn : 0 ≤ p * cAlpha * Z_sum := mul_nonneg (mul_nonneg hp hcAlpha) hZ
    have hcZ_nn : 0 ≤ (p * cE + 2 + cC) * Z_sum := mul_nonneg hcoeff_nn hZ
    dsimp [Z_sum] at hmul hrew hpq_nn hcZ_nn ⊢
    linarith only [hB_tri, hRB_lin, hmul, hrew, hNγ_nn, hdC₁_nn, hdC₂_nn, hpq_nn, hcZ_nn]
  have hB_le2 : dBC₁ ≤ cHV * Nγ + cHV * (p * cAlpha + 1) * Z_sum := by
    have h2c_nn : 0 ≤ 2 + cC := by positivity
    have hmul := mul_le_mul_of_nonneg_left hNβ_Z h2c_nn
    have hHY_Z : dH ≤ cH * Z_sum := hH_Y.trans (mul_le_mul_of_nonneg_left hY_le hcH.le)
    have hrew : cHV * Nγ + cHV * (p * cAlpha + 1) * Z_sum =
        cH * Nγ + (p * cE + 2 + cC) * Nγ +
          cH * (p * cAlpha * Z_sum) + cH * Z_sum +
          (p * cE + 2 + cC) * (p * cAlpha * Z_sum) + (p * cE + 2 + cC) * Z_sum := by
      rw [hcHV_def]; ring
    have h1_nn : 0 ≤ cH * Nγ := mul_nonneg hcH.le hNγ_nn
    have h2_nn : 0 ≤ cH * (p * cAlpha * Z_sum) :=
      mul_nonneg hcH.le (mul_nonneg (mul_nonneg hp hcAlpha) hZ)
    have h3_nn : 0 ≤ (p * cE + 2 + cC) * Z_sum := mul_nonneg (by positivity) hZ
    have h4_nn : 0 ≤ (p * cE) * (p * cAlpha * Z_sum) :=
      mul_nonneg (mul_nonneg hp hcE.le) (mul_nonneg (mul_nonneg hp hcAlpha) hZ)
    dsimp [Z_sum] at hmul hHY_Z hrew h2_nn h3_nn h4_nn ⊢
    linarith only [hBC₁_tri, hHY_Z, hV_norm, hRB_lin, hmul, hrew, h1_nn, h2_nn, h3_nn, h4_nn]
  have hB_sq2 : dBC₁ ^ 2 ≤ 2 * (cHV * Nγ) ^ 2 + 2 * (cHV * (p * cAlpha + 1) * Z_sum) ^ 2 := by
    have hsq : dBC₁ ^ 2 ≤ (cHV * Nγ + cHV * (p * cAlpha + 1) * Z_sum) ^ 2 :=
      pow_le_pow_left₀ hdBC₁_nn hB_le2 2
    nlinarith only [hsq, sq_nonneg (cHV * Nγ - cHV * (p * cAlpha + 1) * Z_sum)]
  have htay_CB_bound : K₁ * (dC₁ + dBC) * dBC₁ ^ 2 ≤
      (c_vert / 8) * Nγ ^ 2 +
        32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2 * S := by
    have hmix1 : Nγ * Z_sum ^ 2 ≤ Nγ ^ 3 + Z_sum ^ 3 := by
      have hsq_nn : 0 ≤ (Nγ + Z_sum) * (Nγ - Z_sum) ^ 2 :=
        mul_nonneg (add_nonneg hNγ_nn hZ) (sq_nonneg _)
      have h2_nn : 0 ≤ Nγ ^ 2 * Z_sum := mul_nonneg (sq_nonneg Nγ) hZ
      linarith only [hsq_nn, h2_nn, show (Nγ + Z_sum) * (Nγ - Z_sum) ^ 2 + Nγ ^ 2 * Z_sum =
        Nγ ^ 3 + Z_sum ^ 3 - Nγ * Z_sum ^ 2 by ring]
    have hmix2 : Z_sum * Nγ ^ 2 ≤ Nγ ^ 3 + Z_sum ^ 3 := by
      have hsq_nn : 0 ≤ (Nγ + Z_sum) * (Nγ - Z_sum) ^ 2 :=
        mul_nonneg (add_nonneg hNγ_nn hZ) (sq_nonneg _)
      have h2_nn : 0 ≤ Nγ * Z_sum ^ 2 := mul_nonneg hNγ_nn (sq_nonneg Z_sum)
      linarith only [hsq_nn, h2_nn, show (Nγ + Z_sum) * (Nγ - Z_sum) ^ 2 + Nγ * Z_sum ^ 2 =
        Nγ ^ 3 + Z_sum ^ 3 - Z_sum * Nγ ^ 2 by ring]
    have hZ_cub : Z_sum ^ 3 ≤ 4 * S := by
      dsimp [Z_sum]; rw [hS_def]; nlinarith only [sq_nonneg (dC₁ - dC₂), hdC₁_nn, hdC₂_nn]
    have hcoef_Nγ : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ≤ c_vert / 8 := by
      have hNγ_4 : Nγ ≤ (4 * cBeta + 1) * δ₁ := by
        nlinarith only [hNγ_le_δ₁, hcBeta, hδ₁]
      have hmul_c : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ≤
          8 * (K₁ * (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) * δ₁) := by
        have h1 := mul_le_mul_of_nonneg_left hNγ_4
          (show 0 ≤ 8 * K₁ * (cBlin + 1) * cHV ^ 2 by positivity)
        have h2 : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * ((4 * cBeta + 1) * δ₁) =
            8 * (K₁ * (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) * δ₁) := by ring
        linarith only [h1, h2]
      have hnn_term : 0 ≤ (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) * δ₁ := by positivity
      rw [mul_comm δ₁] at hδ₁_t
      linarith only [hmul_c, hδ₁_t, hnn_term, hδ₁]
    have hstep1 : K₁ * (dC₁ + dBC) * dBC₁ ^ 2 ≤
        K₁ * ((cBlin + 1) * Nγ + (cBlin + 1) * (p * cAlpha + 1) * Z_sum) *
          (2 * (cHV * Nγ) ^ 2 + 2 * (cHV * (p * cAlpha + 1) * Z_sum) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA_le2 hK₁) hB_sq2 (sq_nonneg dBC₁)
        (mul_nonneg hK₁ (add_nonneg (mul_nonneg (by positivity) hNγ_nn)
          (mul_nonneg (by positivity) hZ)))
    have hstep2 : K₁ * ((cBlin + 1) * Nγ + (cBlin + 1) * (p * cAlpha + 1) * Z_sum) *
        (2 * (cHV * Nγ) ^ 2 + 2 * (cHV * (p * cAlpha + 1) * Z_sum) ^ 2) ≤
        8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ^ 3 +
          8 * K₁ * (cBlin + 1) * cHV ^ 2 * (p * cAlpha + 1) ^ 3 * Z_sum ^ 3 := by
      have hc_nn : 0 ≤ K₁ * (cBlin + 1) * cHV ^ 2 := by positivity
      let W := (p * cAlpha + 1) * Z_sum
      have hW : 0 ≤ W := mul_nonneg (by positivity) hZ
      have hw1 : Nγ * W ^ 2 ≤ Nγ ^ 3 + W ^ 3 := by
        have hsq_nn : 0 ≤ (Nγ + W) * (Nγ - W) ^ 2 :=
          mul_nonneg (add_nonneg hNγ_nn hW) (sq_nonneg _)
        have h2_nn : 0 ≤ Nγ ^ 2 * W := mul_nonneg (sq_nonneg Nγ) hW
        linarith only [hsq_nn, h2_nn, show (Nγ + W) * (Nγ - W) ^ 2 + Nγ ^ 2 * W =
          Nγ ^ 3 + W ^ 3 - Nγ * W ^ 2 by ring]
      have hw2 : W * Nγ ^ 2 ≤ Nγ ^ 3 + W ^ 3 := by
        have hsq_nn : 0 ≤ (Nγ + W) * (Nγ - W) ^ 2 :=
          mul_nonneg (add_nonneg hNγ_nn hW) (sq_nonneg _)
        have h2_nn : 0 ≤ Nγ * W ^ 2 := mul_nonneg hNγ_nn (sq_nonneg W)
        linarith only [hsq_nn, h2_nn, show (Nγ + W) * (Nγ - W) ^ 2 + Nγ * W ^ 2 =
          Nγ ^ 3 + W ^ 3 - W * Nγ ^ 2 by ring]
      have hexp : K₁ * ((cBlin + 1) * Nγ + (cBlin + 1) * (p * cAlpha + 1) * Z_sum) *
          (2 * (cHV * Nγ) ^ 2 + 2 * (cHV * (p * cAlpha + 1) * Z_sum) ^ 2) =
          (K₁ * (cBlin + 1) * cHV ^ 2) *
            (2 * Nγ ^ 3 + 2 * (W * Nγ ^ 2) + 2 * (Nγ * W ^ 2) + 2 * W ^ 3) := by
        dsimp [W]; ring
      have hsum_inner : 2 * Nγ ^ 3 + 2 * (W * Nγ ^ 2) + 2 * (Nγ * W ^ 2) + 2 * W ^ 3 ≤
          8 * Nγ ^ 3 + 8 * W ^ 3 := by
        linarith only [hw1, hw2, pow_nonneg hNγ_nn 3, pow_nonneg hW 3]
      have hmul_c := mul_le_mul_of_nonneg_left hsum_inner hc_nn
      have hrhs_eq : (K₁ * (cBlin + 1) * cHV ^ 2) * (8 * Nγ ^ 3 + 8 * W ^ 3) =
          8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ^ 3 +
            8 * K₁ * (cBlin + 1) * cHV ^ 2 * (p * cAlpha + 1) ^ 3 * Z_sum ^ 3 := by
        dsimp [W]; ring
      linarith only [hexp, hmul_c, hrhs_eq]
    have hstep3 : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * (p * cAlpha + 1) ^ 3 ≤
        8 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2 := by
      linarith only [show 8 * K₁ * (cBlin + 1) * cHV ^ 2 * (p * cAlpha + 1) ^ 3 =
        8 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2 by ring]
    have hNγ_cub : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ^ 3 ≤ (c_vert / 8) * Nγ ^ 2 := by
      have : 8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ ^ 3 =
          (8 * K₁ * (cBlin + 1) * cHV ^ 2 * Nγ) * Nγ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hcoef_Nγ (sq_nonneg Nγ)
    have hZ3_S : 8 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) *
        (cHV * (p * cAlpha + 1)) ^ 2 * Z_sum ^ 3 ≤
        32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2 * S := by
      have : 0 ≤ K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2 := by
        positivity
      nlinarith only [this, hZ_cub]
    have hstep3_mul := mul_le_mul_of_nonneg_right hstep3 (pow_nonneg hZ 3)
    linarith only [hstep1, hstep2, hstep3_mul, hNγ_cub, hZ3_S]
  have hpert_all : |tr_pert| ≤
      (5 * c_vert / 8) * Nγ ^ 2 +
        ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
          (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
          4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂) * S := by
    have h1 : |tr_pert| ≤ 2 * cCinv * (dH + dV) * (R₁ + R₂) + cCinv * (R₁ + R₂) ^ 2 := by
      have h2 : 2 * cCinv * (dH + dV) * dRB ≤ 2 * cCinv * (dH + dV) * (R₁ + R₂) :=
        mul_le_mul_of_nonneg_left hRB_split (by
          have : 0 ≤ dH + dV := add_nonneg hdH_nn hdV_nn
          positivity)
      have h3 : cCinv * dRB ^ 2 ≤ cCinv * (R₁ + R₂) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdRB_nn hRB_split 2) hcCinv
      linarith only [hpert_le, h2, h3]
    have h2 : 2 * cCinv * (dH + dV) * (R₁ + R₂) ≤
        2 * cCinv * dH * (2 * dC₂ * Nγ) +
        2 * cCinv * dH * (2 * cC * Nγ ^ 2) +
        2 * cCinv * dH * R₂ +
        2 * cCinv * (p * cE * Nγ) * R₁ +
        2 * cCinv * (p * cE * Nγ) * R₂ := by
      have hR_nn : 0 ≤ R₁ + R₂ := by
        rw [hR₁_def]; have := mul_nonneg (mul_nonneg zero_le_two hdC₂_nn) hNγ_nn
        have := mul_nonneg (mul_nonneg zero_le_two hcC.le) (sq_nonneg Nγ)
        linarith only [hR₂, ‹0 ≤ 2 * dC₂ * Nγ›, ‹0 ≤ 2 * cC * Nγ ^ 2›]
      have hv1 : 2 * cCinv * (dH + dV) * (R₁ + R₂) ≤
          2 * cCinv * (dH + p * cE * Nγ) * (R₁ + R₂) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hV_norm) (mul_nonneg zero_le_two hcCinv))
          hR_nn
      have hv2 : 2 * cCinv * (dH + p * cE * Nγ) * (R₁ + R₂) =
          2 * cCinv * dH * (2 * dC₂ * Nγ) +
          2 * cCinv * dH * (2 * cC * Nγ ^ 2) +
          2 * cCinv * dH * R₂ +
          2 * cCinv * (p * cE * Nγ) * R₁ +
          2 * cCinv * (p * cE * Nγ) * R₂ := by
        rw [hR₁_def]; ring
      linarith only [hv1, hv2]
    linarith only [h1, h2, hpert_12345, hpert6]
  have hpert_lo := (abs_le.mp hpert_all).1
  have hrhs_s : (4 * ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
      (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
      4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
      32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2) + 1) * S =
      4 * ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
        (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
        4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
        32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2) * S + S := by
    ring
  have hcv_nn : 0 ≤ c_vert * Nγ ^ 2 := mul_nonneg hc_vert.le (sq_nonneg Nγ)
  have hAB_nn : 0 ≤ ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
      (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
      4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
      32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2) * S :=
    mul_nonneg (by positivity) hS
  linarith only [htr_CB, htr_HV, hpert_lo, htay_CB_bound, hS, hrhs_s, hcv_nn, hAB_nn]

private lemma lower_bound_pert12345
    {c_vert cAlpha cE cCinv cH cC cBeta cR₂ δ₁ δ_lo p dC₁ dC₂ dY Nγ Nβ Nα R₁ R₂ S : ℝ}
    (hc_vert : 0 < c_vert) (hcAlpha : 0 ≤ cAlpha) (hcE : 0 < cE) (hcCinv : 0 ≤ cCinv)
    (hcH : 0 < cH) (hcC : 0 < cC) (hcBeta : 0 < cBeta) (hδ₁ : 0 < δ₁) (hδ_lo : 0 < δ_lo)
    (hp : 0 ≤ p) (hdC₂_nn : 0 ≤ dC₂) (hdY_nn : 0 ≤ dY)
    (hNγ_nn : 0 ≤ Nγ) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (hS : 0 ≤ S)
    (hC₂ : dC₂ ≤ δ_lo) (hY_le : dY ≤ dC₁ + dC₂) (hY_2δ : dY ≤ 2 * δ_lo)
    (hδ_δ₁ : δ_lo * (4 * p * cAlpha + 4) ≤ δ₁) (hδ_le_δ₁ : δ_lo ≤ δ₁)
    (hδ₁_β : δ₁ * (4 * cBeta + 1) ≤ 1)
    (hδ_c : δ_lo * (128 * cCinv * cH * cC + 1) ≤ c_vert)
    (hδ₁_c : δ₁ * (64 * cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hδ₁_c2 : δ₁ * (64 * cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hNβ_le_BC₂ : Nβ ≤ cBeta * (2 * δ₁)) (hNα_le : Nα ≤ p * cAlpha * dY)
    (hNγ_tri : Nγ ≤ Nβ + Nα) (hR₁_def : R₁ = 2 * dC₂ * Nγ + 2 * cC * Nγ ^ 2)
    (hR₂_bound : R₂ ≤ cR₂ * (dC₁ ^ 2 + dC₂ ^ 2))
    (hfourth_le_cube : (dC₁ ^ 2 + dC₂ ^ 2) ^ 2 ≤ 2 * S) :
    2 * cCinv * (cH * dY) * (2 * dC₂ * Nγ) +
      2 * cCinv * (cH * dY) * (2 * cC * Nγ ^ 2) +
      2 * cCinv * (p * cE * Nγ) * R₁ +
      2 * cCinv * (p * cE * Nγ) * R₂ +
      cCinv * (R₁ + R₂) ^ 2 ≤
      (5 * c_vert / 8) * Nγ ^ 2 +
        ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
          (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
          4 * cCinv * cR₂ ^ 2) * S := by
  have hpert1 : 2 * cCinv * (cH * dY) *
      (2 * dC₂ * Nγ) ≤
      (c_vert / 8) * Nγ ^ 2 + (64 / c_vert) * (2 * cCinv * cH) ^ 2 * S := by
    have hpos_cv : c_vert ≠ 0 := hc_vert.ne'
    have hid : (c_vert / 8) * Nγ ^ 2 +
        (8 / c_vert) * ((2 * cCinv * cH) * dY *
          dC₂) ^ 2 -
        2 * ((2 * cCinv * cH) * dY *
          dC₂ * Nγ) =
        (8 / c_vert) * ((c_vert / 8) * Nγ - (2 * cCinv * cH) * dY *
          dC₂) ^ 2 := by
      field_simp [hpos_cv]; ring
    have h1 : 2 * ((2 * cCinv * cH) * dY *
        dC₂ * Nγ) ≤
        (c_vert / 8) * Nγ ^ 2 +
          (8 / c_vert) * ((2 * cCinv * cH) * dY *
            dC₂) ^ 2 := by
      have hnn : 0 ≤ (8 / c_vert) * ((c_vert / 8) * Nγ - (2 * cCinv * cH) * dY *
          dC₂) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hid, hnn]
    have hprod : dY * dC₂ ≤ 2 * (dC₁ ^ 2 + dC₂ ^ 2) := by
      nlinarith only [hY_le, sq_nonneg (dC₁ - dC₂), hdC₂_nn]
    have h2 : (dY * dC₂) ^ 2 ≤ 8 * S := by
      have hsqp : (dY * dC₂) ^ 2 ≤
          (2 * (dC₁ ^ 2 +
            dC₂ ^ 2)) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (mul_nonneg hdY_nn hdC₂_nn),
            abs_of_nonneg (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
          exact hprod)
      have hrew4 : (2 * (dC₁ ^ 2 +
            dC₂ ^ 2)) ^ 2 =
          4 * (dC₁ ^ 2 +
            dC₂ ^ 2) ^ 2 := by ring
      linarith only [hsqp, hrew4, hfourth_le_cube]
    have h3 : ((2 * cCinv * cH) * dY *
        dC₂) ^ 2 =
        (2 * cCinv * cH) ^ 2 *
          (dY * dC₂) ^ 2 := by ring
    have h4 : (8 / c_vert) * ((2 * cCinv * cH) ^ 2 *
        (dY * dC₂) ^ 2) ≤
        (64 / c_vert) * (2 * cCinv * cH) ^ 2 * S := by
      calc
        (8 / c_vert) * ((2 * cCinv * cH) ^ 2 *
            (dY * dC₂) ^ 2)
            ≤ (8 / c_vert) * ((2 * cCinv * cH) ^ 2 * (8 * S)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity)
        _ = (64 / c_vert) * (2 * cCinv * cH) ^ 2 * S := by ring
    rw [h3] at h1
    linarith only [h1, h4]
  have hpert2 : 2 * cCinv * (cH * dY) * (2 * cC * Nγ ^ 2) ≤ (c_vert / 16) * Nγ ^ 2 := by
    have hcoef2 : 4 * cCinv * cH * cC * dY ≤ c_vert / 16 := by
      have h1 : 4 * cCinv * cH * cC * dY ≤ 8 * (cCinv * cH * cC * δ_lo) := by
        calc
          4 * cCinv * cH * cC * dY
              = (4 * cCinv * cH * cC) * dY := by ring
          _ ≤ (4 * cCinv * cH * cC) * (2 * δ_lo) :=
              mul_le_mul_of_nonneg_left hY_2δ
                (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcCinv) hcH.le) hcC.le)
          _ = 8 * (cCinv * cH * cC * δ_lo) := by ring
      have h2 : cCinv * cH * cC * δ_lo ≤ (128 * cCinv * cH * cC + 1) * δ_lo / 128 := by
        have hnn : 0 ≤ cCinv * cH * cC * δ_lo :=
          mul_nonneg (mul_nonneg (mul_nonneg hcCinv hcH.le) hcC.le) hδ_lo.le
        linarith only [hnn, hδ_lo]
      rw [mul_comm δ_lo] at hδ_c
      linarith only [h1, h2, hδ_c]
    calc
      2 * cCinv * (cH * dY) * (2 * cC * Nγ ^ 2)
          = (4 * cCinv * cH * cC * dY) * Nγ ^ 2 := by ring
      _ ≤ (c_vert / 16) * Nγ ^ 2 := mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg Nγ)
  have hNγ_le_δ₁ : Nγ ≤ (2 * cBeta + 1) * δ₁ := by
    have h1 : Nβ ≤ cBeta * (2 * δ₁) := hNβ_le_BC₂
    have h2 : Nα ≤ (p * cAlpha) * (2 * δ_lo) :=
      hNα_le.trans (mul_le_mul_of_nonneg_left hY_2δ (by positivity))
    have h3 : (p * cAlpha) * (2 * δ_lo) ≤ δ₁ := by
      have hdiff : δ_lo * (4 * p * cAlpha + 4) - (p * cAlpha) * (2 * δ_lo) =
          2 * (δ_lo * (p * cAlpha)) + 4 * δ_lo := by ring
      have hnn1 : 0 ≤ δ_lo * (p * cAlpha) := mul_nonneg hδ_lo.le (mul_nonneg hp hcAlpha)
      linarith only [hδ_δ₁, hdiff, hnn1, hδ_lo.le]
    linarith only [hNγ_tri, h1, h2, h3]
  have hpert3 : 2 * cCinv * (p * cE * Nγ) * R₁ ≤ (c_vert / 8) * Nγ ^ 2 := by
    have hR₁_le : R₁ ≤ (2 * δ_lo + 2 * cC * Nγ) * Nγ := by
      rw [hR₁_def]; nlinarith only [hC₂, hNγ_nn]
    have hcoef : 2 * cCinv * (p * cE) * (2 * δ_lo + 2 * cC * Nγ) ≤ c_vert / 8 := by
      have h1 : 2 * δ_lo + 2 * cC * Nγ ≤ 2 * δ₁ + 2 * cC * ((2 * cBeta + 1) * δ₁) :=
        add_le_add (mul_le_mul_of_nonneg_left hδ_le_δ₁ zero_le_two)
          (mul_le_mul_of_nonneg_left hNγ_le_δ₁ (by positivity))
      have hdiff : (2 * (1 + cC)) * ((4 * cBeta + 1) * δ₁) -
          (2 * δ₁ + 2 * cC * ((2 * cBeta + 1) * δ₁)) =
          8 * (cBeta * δ₁) + 4 * (cC * (cBeta * δ₁)) := by ring
      have h2 : 0 ≤ cBeta * δ₁ := mul_nonneg hcBeta.le hδ₁.le
      have h3 : 0 ≤ cC * (cBeta * δ₁) := mul_nonneg hcC.le h2
      have h4 : 2 * δ_lo + 2 * cC * Nγ ≤ (2 * (1 + cC)) * ((4 * cBeta + 1) * δ₁) := by
        linarith only [h1, hdiff, h2, h3]
      have h5 : 2 * cCinv * (p * cE) * (2 * δ_lo + 2 * cC * Nγ) ≤
          2 * cCinv * (p * cE) * ((2 * (1 + cC)) * ((4 * cBeta + 1) * δ₁)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : 2 * cCinv * (p * cE) * ((2 * (1 + cC)) * ((4 * cBeta + 1) * δ₁)) =
          4 * (cCinv * (p * cE) * (1 + cC) * (4 * cBeta + 1) * δ₁) := by ring
      have h7 : cCinv * (p * cE) * (1 + cC) * (4 * cBeta + 1) * δ₁ ≤
          cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) * δ₁ := by
        have hnn : 0 ≤ cCinv * (1 + cC) * (4 * cBeta + 1) * δ₁ :=
          mul_nonneg (mul_nonneg (mul_nonneg hcCinv (by linarith only [hcC]))
            (by linarith only [hcBeta])) hδ₁.le
        nlinarith only [hnn]
      have h8 : cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) * δ₁ ≤
          (64 * cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) + 1) * δ₁ / 64 := by
        have hpE : 0 ≤ p * cE + 1 := by
          have := mul_nonneg hp hcE.le; linarith only [this]
        have hnn : 0 ≤ cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) * δ₁ :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hcCinv hpE)
            (by linarith only [hcC])) (by linarith only [hcBeta])) hδ₁.le
        linarith only [hnn, hδ₁]
      have hX_nn : 0 ≤ (64 * cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) + 1) * δ₁ := by
        have hpE : 0 ≤ p * cE + 1 := by
          have := mul_nonneg hp hcE.le; linarith only [this]
        refine mul_nonneg (by
          have hnn : 0 ≤ cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) :=
            mul_nonneg (mul_nonneg (mul_nonneg hcCinv hpE)
              (by linarith only [hcC])) (by linarith only [hcBeta])
          linarith only [hnn]) hδ₁.le
      rw [mul_comm δ₁] at hδ₁_c
      linarith only [h5, h6, h7, h8, hδ₁_c, hX_nn]
    calc
      2 * cCinv * (p * cE * Nγ) * R₁
          ≤ 2 * cCinv * (p * cE * Nγ) * ((2 * δ_lo + 2 * cC * Nγ) * Nγ) :=
            mul_le_mul_of_nonneg_left hR₁_le (by positivity)
      _ = (2 * cCinv * (p * cE) * (2 * δ_lo + 2 * cC * Nγ)) * Nγ ^ 2 := by ring
      _ ≤ (c_vert / 8) * Nγ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg Nγ)
  have hpert4 : 2 * cCinv * (p * cE * Nγ) * R₂ ≤
      (c_vert / 8) * Nγ ^ 2 + (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 * S := by
    have hpos_cv : c_vert ≠ 0 := hc_vert.ne'
    have hid : (c_vert / 8) * Nγ ^ 2 + (2 / c_vert) * ((2 * cCinv * p * cE) * R₂) ^ 2 -
        (2 * cCinv * p * cE) * R₂ * Nγ =
        (2 / c_vert) * ((c_vert / 4) * Nγ - (2 * cCinv * p * cE) * R₂) ^ 2 := by
      field_simp [hpos_cv]; ring
    have h1 : (2 * cCinv * p * cE) * R₂ * Nγ ≤
        (c_vert / 8) * Nγ ^ 2 + (2 / c_vert) * ((2 * cCinv * p * cE) * R₂) ^ 2 := by
      have hnn : 0 ≤ (2 / c_vert) * ((c_vert / 4) * Nγ - (2 * cCinv * p * cE) * R₂) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hid, hnn]
    have hR₂_sq : R₂ ^ 2 ≤ cR₂ ^ 2 * (2 * S) := by
      have hsq : R₂ ^ 2 ≤ (cR₂ * (dC₁ ^ 2 +
          dC₂ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hR₂ hR₂_bound 2
      have hrew : (cR₂ * (dC₁ ^ 2 +
          dC₂ ^ 2)) ^ 2 =
          cR₂ ^ 2 * (dC₁ ^ 2 +
            dC₂ ^ 2) ^ 2 := by ring
      calc
        R₂ ^ 2 ≤ cR₂ ^ 2 * (dC₁ ^ 2 +
            dC₂ ^ 2) ^ 2 := hsq.trans_eq hrew
        _ ≤ cR₂ ^ 2 * (2 * S) := mul_le_mul_of_nonneg_left hfourth_le_cube (sq_nonneg cR₂)
    have h2 : (2 / c_vert) * ((2 * cCinv * p * cE) * R₂) ^ 2 ≤
        (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 * S := by
      have hrew : ((2 * cCinv * p * cE) * R₂) ^ 2 = (2 * cCinv * p * cE) ^ 2 * R₂ ^ 2 := by ring
      have hrew2 : (2 * cCinv * p * cE * cR₂) ^ 2 = (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 := by ring
      have h3 : (2 / c_vert) * ((2 * cCinv * p * cE) ^ 2 * R₂ ^ 2) ≤
          (4 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S := by
        have hnn : 0 ≤ (2 / c_vert) * (2 * cCinv * p * cE) ^ 2 := by positivity
        calc
          (2 / c_vert) * ((2 * cCinv * p * cE) ^ 2 * R₂ ^ 2)
              ≤ (2 / c_vert) * ((2 * cCinv * p * cE) ^ 2 * (cR₂ ^ 2 * (2 * S))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hR₂_sq (sq_nonneg _)) (by positivity)
          _ = (4 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S := by ring
      have h4 : 0 ≤ (12 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S := by positivity
      have hsum : (4 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S +
          (12 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S =
          (16 / c_vert) * (2 * cCinv * p * cE) ^ 2 * cR₂ ^ 2 * S := by ring
      rw [hrew, hrew2, ← mul_assoc (2 / c_vert), ← mul_assoc (16 / c_vert)]
      rw [← mul_assoc (2 / c_vert)] at h3
      linarith only [h3, h4, hsum]
    have h5 : 2 * cCinv * (p * cE * Nγ) * R₂ = (2 * cCinv * p * cE) * R₂ * Nγ := by ring
    linarith only [h1, h2, h5]
  have hpert5 : cCinv * (R₁ + R₂) ^ 2 ≤
      (c_vert / 8) * Nγ ^ 2 + 4 * cCinv * cR₂ ^ 2 * S := by
    have hR₁_1 : R₁ ≤ (2 * δ_lo + 2 * cC * Nγ) * Nγ := by
      rw [hR₁_def]; nlinarith only [hC₂, hNγ_nn]
    have hR₁_coef2 : 2 * δ_lo + 2 * cC * Nγ ≤ (2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁) := by
      have h1 : 2 * δ_lo + 2 * cC * Nγ ≤ 2 * δ₁ + 2 * cC * ((2 * cBeta + 1) * δ₁) :=
        add_le_add (mul_le_mul_of_nonneg_left hδ_le_δ₁ zero_le_two)
          (mul_le_mul_of_nonneg_left hNγ_le_δ₁ (by positivity))
      have hdiff : (2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁) -
          (2 * δ₁ + 2 * cC * ((2 * cBeta + 1) * δ₁)) =
          2 * δ₁ + 16 * (cBeta * δ₁) + 4 * (cC * (cBeta * δ₁)) := by ring
      have h2 : 0 ≤ cBeta * δ₁ := mul_nonneg hcBeta.le hδ₁.le
      have h3 : 0 ≤ cC * (cBeta * δ₁) := mul_nonneg hcC.le h2
      linarith only [h1, hdiff, hδ₁.le, h2, h3]
    have hR₁_coef1 : 2 * δ_lo + 2 * cC * Nγ ≤ 2 * (2 + cC) := by
      calc
        2 * δ_lo + 2 * cC * Nγ ≤ (2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁) := hR₁_coef2
        _ ≤ (2 * (2 + cC)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [hδ₁_β]) (by positivity)
        _ = 2 * (2 + cC) := mul_one _
    have hR₁_coef_sq : 2 * cCinv * (2 * δ_lo + 2 * cC * Nγ) ^ 2 ≤ c_vert / 8 := by
      have h1 : (2 * δ_lo + 2 * cC * Nγ) ^ 2 ≤
          (2 * (2 + cC)) * ((2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁)) := by
        rw [sq]
        exact mul_le_mul hR₁_coef1 hR₁_coef2
          (add_nonneg (mul_nonneg zero_le_two hδ_lo.le)
            (mul_nonneg (mul_nonneg zero_le_two hcC.le) hNγ_nn))
          (mul_nonneg zero_le_two (by linarith only [hcC]))
      have h2 : 2 * cCinv * (2 * δ_lo + 2 * cC * Nγ) ^ 2 ≤
          2 * cCinv * ((2 * (2 + cC)) * ((2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁))) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg zero_le_two hcCinv)
      have h3 : 2 * cCinv * ((2 * (2 + cC)) * ((2 * (2 + cC)) * ((4 * cBeta + 1) * δ₁))) =
          8 * (cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) * δ₁) := by ring
      have h4 : cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) * δ₁ ≤
          (64 * cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) + 1) * δ₁ / 64 := by
        have hnn : 0 ≤ cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) * δ₁ :=
          mul_nonneg (mul_nonneg (mul_nonneg hcCinv (sq_nonneg (2 + cC)))
            (by linarith only [hcBeta])) hδ₁.le
        linarith only [hnn, hδ₁]
      have hX_nn : 0 ≤ (64 * cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) + 1) * δ₁ :=
        mul_nonneg (by
          have hnn : 0 ≤ cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) :=
            mul_nonneg (mul_nonneg hcCinv (sq_nonneg (2 + cC))) (by linarith only [hcBeta])
          linarith only [hnn]) hδ₁.le
      rw [mul_comm δ₁] at hδ₁_c2
      linarith only [h2, h3, h4, hδ₁_c2, hX_nn]
    have hR₁_sq : 2 * cCinv * R₁ ^ 2 ≤ (c_vert / 8) * Nγ ^ 2 := by
      have hsq : R₁ ^ 2 ≤ ((2 * δ_lo + 2 * cC * Nγ) * Nγ) ^ 2 :=
        pow_le_pow_left₀ hR₁ hR₁_1 2
      have hrew : ((2 * δ_lo + 2 * cC * Nγ) * Nγ) ^ 2 =
          (2 * δ_lo + 2 * cC * Nγ) ^ 2 * Nγ ^ 2 := by ring
      calc
        2 * cCinv * R₁ ^ 2 ≤ 2 * cCinv * ((2 * δ_lo + 2 * cC * Nγ) ^ 2 * Nγ ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans_eq hrew) (by positivity)
        _ = (2 * cCinv * (2 * δ_lo + 2 * cC * Nγ) ^ 2) * Nγ ^ 2 := by ring
        _ ≤ (c_vert / 8) * Nγ ^ 2 :=
          mul_le_mul_of_nonneg_right hR₁_coef_sq (sq_nonneg Nγ)
    have hR₂_sq : 2 * cCinv * R₂ ^ 2 ≤ 4 * cCinv * cR₂ ^ 2 * S := by
      have hsq : R₂ ^ 2 ≤ (cR₂ * (dC₁ ^ 2 +
          dC₂ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hR₂ hR₂_bound 2
      have hrew : (cR₂ * (dC₁ ^ 2 +
          dC₂ ^ 2)) ^ 2 =
          cR₂ ^ 2 * (dC₁ ^ 2 +
            dC₂ ^ 2) ^ 2 := by ring
      calc
        2 * cCinv * R₂ ^ 2 ≤ 2 * cCinv * (cR₂ ^ 2 *
            (dC₁ ^ 2 +
              dC₂ ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans_eq hrew) (by positivity)
        _ ≤ 2 * cCinv * (cR₂ ^ 2 * (2 * S)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfourth_le_cube (sq_nonneg cR₂)) (by positivity)
        _ = 4 * cCinv * cR₂ ^ 2 * S := by ring
    have hsq_sum : cCinv * (R₁ + R₂) ^ 2 ≤ 2 * cCinv * R₁ ^ 2 + 2 * cCinv * R₂ ^ 2 := by
      have := mul_nonneg hcCinv (sq_nonneg (R₁ - R₂))
      linarith only [this]
    linarith only [hsq_sum, hR₁_sq, hR₂_sq]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hpert1 hpert2) hpert3) hpert4) hpert5
  have hcv_nn : 0 ≤ c_vert * Nγ ^ 2 := mul_nonneg hc_vert.le (sq_nonneg Nγ)
  have hrhs : (c_vert / 8) * Nγ ^ 2 + (64 / c_vert) * (2 * cCinv * cH) ^ 2 * S +
      (c_vert / 16) * Nγ ^ 2 + (c_vert / 8) * Nγ ^ 2 +
      ((c_vert / 8) * Nγ ^ 2 + (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 * S) +
      ((c_vert / 8) * Nγ ^ 2 + 4 * cCinv * cR₂ ^ 2 * S) +
      (c_vert / 16) * Nγ ^ 2 =
      (5 * c_vert / 8) * Nγ ^ 2 +
        ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
          (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
          4 * cCinv * cR₂ ^ 2) * S := by ring
  linarith only [hsum, hcv_nn, hrhs]

private lemma lower_bound_for_diagCongr {C C₁ C₂ : PosDefMatrix n}
    {δ₁_raw K₁ c_vert cAlpha cE cCinv cH cMetric p cDiag cBeta cC cBlin cHV : ℝ}
    {δ₁ eps cDistC δ_lo cR₂ cL1 : ℝ}
    (hδ₁_raw : 0 < δ₁_raw) (hK₁ : 0 ≤ K₁)
    (hdist_taylor_raw : ∀ A B : PosDefMatrix n,
      frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁_raw →
      frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁_raw →
      |dist A B ^ 2 - traceMetric C ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))
          ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))| ≤
        K₁ * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
          frobNorm ((B : Matrix n n ℝ) - (A : Matrix n n ℝ)) ^ 2)
    (hc_vert : 0 < c_vert)
    (hcoerc : ∀ γ : n → ℝ,
      c_vert * ∑ k : n, γ k ^ 2 ≤
        traceMetric C (∑ k : n, γ k • C.verticalScaleDir k)
          (∑ k : n, γ k • C.verticalScaleDir k))
    (hcAlpha : 0 ≤ cAlpha) (hcE : 0 < cE) (hcCinv : 0 ≤ cCinv)
    (hcCinv_def : cCinv = frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2)
    (hcH : 0 < cH) (hcMetric : 0 ≤ cMetric) (hcL1 : 0 ≤ cL1)
    (hα_bound : ∀ Y : Matrix n n ℝ, ∀ k : n,
      |((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)) k| ≤ cAlpha * frobNorm Y)
    (hEk_bound : ∀ k : n, frobNorm (C.verticalScaleDir k) ≤ cE)
    (hH_bound : ∀ Y : Matrix n n ℝ, Y.IsSymm → frobNorm (C.horizontalLift Y) ≤ cH * frobNorm Y)
    (hgQ_bound : ∀ Y : Matrix n n ℝ, Y.IsSymm →
      C.quotientAffineMetric Y Y ≤ cMetric * frobNorm Y ^ 2)
    (hp : 0 ≤ p) (hp_def : p = (Fintype.card n : ℝ))
    (hcDiag_pos : 0 < cDiag) (hcDiag_le : ∀ k : n, cDiag ≤ (C : Matrix n n ℝ) k k)
    (hcBeta : 0 < cBeta) (hcBeta_def : cBeta = (2 / cDiag) * (p + 1))
    (hcC : 0 < cC) (hcBlin : 0 < cBlin) (hcHV : 0 < cHV)
    (hcBlin_def : cBlin = p * cE + 2 + cC) (hcHV_def : cHV = cH + p * cE + 2 + cC)
    (hcL1_def : cL1 = (64 / c_vert) * (2 * cCinv * cH) ^ 2 +
      (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
      4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
      32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2)
    (hδ₁ : 0 < δ₁) (hδ₁_raw_le : δ₁ ≤ δ₁_raw)
    (hδ₁_beta : δ₁ * (4 * cBeta + 1) ≤ 1)
    (hδ₁_c : δ₁ * (64 * cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hδ₁_c2 : δ₁ * (64 * cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hδ₁_t : δ₁ * (64 * (K₁ + 1) * (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) + 1) ≤ c_vert)
    (hdist_taylor : ∀ A B : PosDefMatrix n,
      frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
      frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
      |dist A B ^ 2 - traceMetric C ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))
          ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))| ≤
        K₁ * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
          frobNorm ((B : Matrix n n ℝ) - (A : Matrix n n ℝ)) ^ 2)
    (heps_pos : 0 < eps)
    (heps_sub : ∀ {B : PosDefMatrix n}, dist B C < eps →
      frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) < δ₁)
    (hcDistC : 0 < cDistC) (hcDistC_def : cDistC = Real.sqrt (cCinv + K₁) + 1)
    (hδ_lo : 0 < δ_lo)
    (hδ_eps : δ_lo * (4 * (Real.sqrt cMetric + cDistC + 1)) ≤ eps)
    (hδ_diag : δ_lo ≤ cDiag / 4)
    (hδ_c : δ_lo * (128 * cCinv * cH * cC + 1) ≤ c_vert)
    (hcR₂_def : cR₂ = 6 * p * cAlpha + 4 * cC * (p * cAlpha) ^ 2)
    (hC₁ : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_lo)
    (hC₂ : frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_lo)
    (hY_symm : ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)).IsSymm)
    (hY_nonneg : 0 ≤ frobNorm ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)))
    (hY_le : frobNorm ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤
      frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))
    (hY_2δ : frobNorm ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤ 2 * δ_lo)
    (hδ₁_1 : δ₁ ≤ 1)
    (hδ_δ₁ : δ_lo * (4 * p * cAlpha + 4) ≤ δ₁)
    (hδ_le_δ₁ : δ_lo ≤ δ₁)
    (hδ_1 : δ_lo ≤ 1)
    (hC₁_δ₁ : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁)
    (hC₂_δ₁ : frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁)
    (hC₂_norm : frobNorm (C₂ : Matrix n n ℝ) ≤ cC)
    (hfourth_le_cube : (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) ^ 2 ≤
      2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3))
    (d : Subtype (fun d : n → ℝ ↦ ∀ i, 0 < d i)) :
    Real.sqrt (C.quotientAffineMetric ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
        ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) -
      (4 * cL1 + 1) * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3)) ≤
      dist C₁ (diagPosCongr d.property C₂) := by
  classical
  let Y : Matrix n n ℝ := (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
  let S : ℝ := frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
    frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3
  have hS : 0 ≤ S := by
    dsimp [S]
    exact add_nonneg (pow_nonneg (frobNorm_nonneg _) 3) (pow_nonneg (frobNorm_nonneg _) 3)
  let B : PosDefMatrix n := diagPosCongr d.property C₂
  rw [← Real.sqrt_sq (dist_nonneg (x := C₁) (y := B))]
  refine Real.sqrt_le_sqrt ?_
  have hdistC₁C : dist C₁ C < eps / 2 := by
    have hC₁_raw : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁_raw :=
      hC₁_δ₁.trans hδ₁_raw_le
    have hC_raw : frobNorm ((C : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁_raw := by
      simp [frobNorm_zero, hδ₁_raw.le]
    have htC := hdist_taylor_raw C₁ C hC₁_raw hC_raw
    have hdiff_symm : (C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ) =
        -((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by ext i j; simp
    have hdiff_norm : frobNorm ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) =
        frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
      rw [hdiff_symm, frobNorm_neg]
    have htr_le : traceMetric C ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ))
        ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ≤
        cCinv * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [← hdiff_norm, hcCinv_def]
      calc
        |traceMetric C ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ))
            ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ))|
            ≤ frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 *
                frobNorm ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) *
                frobNorm ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) :=
              abs_traceMetric_le C _ _
        _ = frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 *
              frobNorm ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ^ 2 := by ring
    have ha := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have ha1 : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ 1 := by
      linarith only [hC₁, hδ_1]
    have hsq_c : cCinv + K₁ ≤ cDistC ^ 2 := by
      have h0 : 0 ≤ cCinv + K₁ := by positivity
      have hsq0 : Real.sqrt (cCinv + K₁) ^ 2 = cCinv + K₁ := Real.sq_sqrt h0
      rw [hcDistC_def]; nlinarith only [hsq0, Real.sqrt_nonneg (cCinv + K₁)]
    have hrem : K₁ * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
        frobNorm ((C : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ^ 2 ≤
        K₁ * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
      simp only [sub_self, frobNorm_zero, add_zero, hdiff_norm]
      have hdiff_nn : 0 ≤ K₁ * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 *
          (1 - frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) :=
        mul_nonneg hK₁ (mul_nonneg (sq_nonneg _) (by linarith only [ha1]))
      linarith only [hdiff_nn]
    have h1 : dist C₁ C ^ 2 ≤
        (cDistC * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 2 := by
      have hbound : dist C₁ C ^ 2 ≤
          (cCinv + K₁) * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        linarith only [(abs_le.mp htC).2, htr_le, hrem]
      have hmul : (cCinv + K₁) * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 ≤
          cDistC ^ 2 * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_c (sq_nonneg _)
      have hrew : (cDistC * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 2 =
          cDistC ^ 2 * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by ring
      linarith only [hbound, hmul, hrew]
    have h2 : dist C₁ C ≤ cDistC * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
      rw [← Real.sqrt_sq (dist_nonneg (x := C₁) (y := C)),
        ← Real.sqrt_sq (mul_nonneg hcDistC.le ha)]
      exact Real.sqrt_le_sqrt h1
    have h3 : cDistC * frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤
        (Real.sqrt cMetric + cDistC + 1) * δ_lo :=
      mul_le_mul (by linarith only [Real.sqrt_nonneg cMetric]) hC₁ ha (by positivity)
    have hrew : (Real.sqrt cMetric + cDistC + 1) * δ_lo =
        δ_lo * (4 * (Real.sqrt cMetric + cDistC + 1)) / 4 := by ring
    linarith only [h2, h3, hrew, hδ_eps, heps_pos]
  have hgQ_eps : C.quotientAffineMetric Y Y ≤ (eps / 2) ^ 2 := by
    have hsq_m : cMetric ≤ (Real.sqrt cMetric + cDistC + 1) ^ 2 := by
      have hsq0 : Real.sqrt cMetric ^ 2 = cMetric := Real.sq_sqrt hcMetric
      nlinarith only [hsq0, hcDistC, Real.sqrt_nonneg cMetric]
    have hq := hgQ_bound Y hY_symm
    have hY_sq : frobNorm Y ^ 2 ≤ (2 * δ_lo) ^ 2 := pow_le_pow_left₀ hY_nonneg hY_2δ 2
    have h1 : cMetric * frobNorm Y ^ 2 ≤
        (Real.sqrt cMetric + cDistC + 1) ^ 2 * (2 * δ_lo) ^ 2 :=
      mul_le_mul hsq_m hY_sq (sq_nonneg _) (sq_nonneg _)
    have h2 : (Real.sqrt cMetric + cDistC + 1) ^ 2 * (2 * δ_lo) ^ 2 =
        ((δ_lo * (4 * (Real.sqrt cMetric + cDistC + 1))) / 2) ^ 2 := by ring
    have h3 : ((δ_lo * (4 * (Real.sqrt cMetric + cDistC + 1))) / 2) ^ 2 ≤ (eps / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hδ_eps]) 2
    linarith only [hq, h1, h2, h3]
  by_cases hB_far : δ₁ < frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))
  · have hBC_ge : eps ≤ dist B C := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (heps_sub hlt).le hB_far
    have htri : dist B C ≤ dist C₁ B + dist C₁ C := by
      rw [dist_comm C₁ B]; exact dist_triangle B C₁ C
    have hC₁B_ge : eps / 2 ≤ dist C₁ B := by linarith only [hBC_ge, htri, hdistC₁C]
    have hsq : (eps / 2) ^ 2 ≤ dist C₁ B ^ 2 := by
      nlinarith only [hC₁B_ge, heps_pos]
    have hS_nn : 0 ≤ (4 * cL1 + 1) * S := mul_nonneg (by positivity) hS
    linarith only [hgQ_eps, hsq, hS_nn]
  push Not at hB_far
  let α : n → ℝ := (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)
  let β : n → ℝ := fun k ↦ d.val k - 1
  let γ : n → ℝ := fun k ↦ β k - α k
  let Nβ : ℝ := Real.sqrt (∑ k : n, β k ^ 2)
  let Nα : ℝ := Real.sqrt (∑ k : n, α k ^ 2)
  let Nγ : ℝ := Real.sqrt (∑ k : n, γ k ^ 2)
  have hNβ_eq : frobNorm (Matrix.diagonal β) = Nβ := frobNorm_diagonal_eq_sqrt_sum_sq β
  have hBC₂ : frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤ 2 * δ₁ := by
    have htri := frobNorm_add_le
      ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))
      ((C : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
    rw [sub_add_sub_cancel] at htri
    have hsym : frobNorm ((C : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) =
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
      rw [← neg_sub (C₂ : Matrix n n ℝ) (C : Matrix n n ℝ), frobNorm_neg]
    linarith only [htri, hsym, hB_far, hC₂_δ₁]
  have hβ_bound : ∀ k : n,
      |β k| ≤ (2 / cDiag) * frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) := by
    intro k
    have hCkk : cDiag / 2 ≤ (C₂ : Matrix n n ℝ) k k := by
      have hCk := hcDiag_le k
      have hdiff : |(C₂ : Matrix n n ℝ) k k - (C : Matrix n n ℝ) k k| ≤ δ_lo :=
        (abs_apply_le_frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) k k).trans hC₂
      linarith only [hCk, (abs_le.mp hdiff).1, hδ_diag, hcDiag_pos]
    have hdiag_diff : (B : Matrix n n ℝ) k k - (C₂ : Matrix n n ℝ) k k =
        β k * (d.val k + 1) * (C₂ : Matrix n n ℝ) k k := by
      simp only [B, coe_diagPosCongr, Matrix.mul_apply, Matrix.diagonal_apply, β, mul_ite,
        ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      ring
    have hC₂_pos : 0 < (C₂ : Matrix n n ℝ) k k := by linarith only [hcDiag_pos, hCkk]
    have hd_pos : 0 < d.val k := d.property k
    have habs_eq : |(B : Matrix n n ℝ) k k - (C₂ : Matrix n n ℝ) k k| =
        |β k| * (d.val k + 1) * (C₂ : Matrix n n ℝ) k k := by
      rw [hdiag_diff, abs_mul, abs_mul, abs_of_pos (add_pos hd_pos zero_lt_one),
        abs_of_pos hC₂_pos]
    have hle1 : |β k| * (cDiag / 2) ≤ frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) := by
      have h2 : |β k| * (cDiag / 2) ≤ |β k| * (d.val k + 1) * (C₂ : Matrix n n ℝ) k k := by
        calc
          |β k| * (cDiag / 2) ≤ |β k| * (C₂ : Matrix n n ℝ) k k :=
            mul_le_mul_of_nonneg_left hCkk (abs_nonneg _)
          _ = |β k| * 1 * (C₂ : Matrix n n ℝ) k k := by ring
          _ ≤ |β k| * (d.val k + 1) * (C₂ : Matrix n n ℝ) k k :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith only [hd_pos]) (abs_nonneg _))
              hC₂_pos.le
      exact h2.trans (habs_eq ▸
        abs_apply_le_frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) k k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hcDiag_pos]
    linarith only [hle1]
  have hNβ_le_BC₂ : Nβ ≤ cBeta * frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) := by
    rw [← hNβ_eq]
    refine (frobNorm_diagonal_le_sum β).trans ?_
    calc
      ∑ k : n, |β k| ≤ ∑ _k : n, (2 / cDiag) *
            frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hβ_bound k
      _ = p * ((2 / cDiag) * frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp_def]
      _ ≤ cBeta * frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) := by
        rw [hcBeta_def]
        have hnn : 0 ≤ (2 / cDiag) * frobNorm ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) :=
          mul_nonneg (div_nonneg zero_le_two hcDiag_pos.le) (frobNorm_nonneg _)
        nlinarith only [hnn]
  have hNβ_half : Nβ ≤ 1 / 2 := by
    nlinarith only [hNβ_le_BC₂, hBC₂, hδ₁_beta, hδ₁, hcBeta,
      frobNorm_nonneg ((B : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))]
  have hNα_le : Nα ≤ p * cAlpha * frobNorm Y := by
    dsimp [Nα]
    rw [← frobNorm_diagonal_eq_sqrt_sum_sq α]
    refine (frobNorm_diagonal_le_sum α).trans ?_
    calc
      ∑ k : n, |α k| ≤ ∑ _k : n, cAlpha * frobNorm Y :=
        Finset.sum_le_sum fun k _ ↦ hα_bound Y k
      _ = p * cAlpha * frobNorm Y := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hp_def]; ring
  have hNβ_tri : Nβ ≤ Nγ + Nα := by
    have hsplit : β = fun k ↦ γ k + α k := by ext k; dsimp [γ]; ring
    dsimp [Nβ, Nγ, Nα]; rw [hsplit]; exact l2_vec_triangle γ α
  have hNγ_tri : Nγ ≤ Nβ + Nα := by
    have hsplit : γ = fun k ↦ β k + (-α k) := by ext k; dsimp [γ]; ring
    dsimp [Nγ, Nβ, Nα]; rw [hsplit]
    simpa only [neg_sq] using l2_vec_triangle β (fun k ↦ -α k)
  have hNγ_1 : Nγ ≤ 1 := by
    have hpc : 0 ≤ p * cAlpha := mul_nonneg hp hcAlpha
    have hα_half : p * cAlpha * frobNorm Y ≤ 1 / 2 := by
      nlinarith only [hY_2δ, hδ_δ₁, hδ₁_1, hδ_lo, hpc]
    nlinarith only [hNγ_tri, hNβ_half, hNα_le, hα_half]
  let V : Matrix n n ℝ := ∑ k : n, γ k • C.verticalScaleDir k
  let R_B : Matrix n n ℝ :=
    Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β +
      Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β
  have hBC₁_split : (B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ) =
      (-C.horizontalLift Y + V) + R_B := by
    have hsub := diagPosCongr_sub_eq d.property C C₂
    rw [C.horizontalLift_def]
    have hV_split : V = (∑ k : n, β k • C.verticalScaleDir k) -
        (∑ k : n, α k • C.verticalScaleDir k) := by
      simp only [V, γ, sub_smul, Finset.sum_sub_distrib]
    dsimp [B, R_B, Y, β, α] at hsub hV_split ⊢
    rw [hV_split]
    calc
      (diagPosCongr d.property C₂ : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)
          = ((diagPosCongr d.property C₂ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) -
              ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) := by abel
      _ = _ := by rw [hsub]; abel
  have hV_norm : frobNorm V ≤ p * cE * Nγ := by
    have hγ_sum : ∑ k : n, |γ k| ≤ p * Nγ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
        (fun _ : n ↦ (1 : ℝ)) (fun k ↦ |γ k|)
      simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        one_mul, sq_abs, ← hp_def] at hcs
      have hnonneg : 0 ≤ ∑ k : n, |γ k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
      have hp_sq : p ≤ p ^ 2 := by
        rw [hp_def]
        cases Fintype.card n with
        | zero => simp
        | succ m =>
            push_cast
            have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
            nlinarith only [hm]
      have hsum_nn : 0 ≤ ∑ k : n, γ k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      rw [← Real.sqrt_sq hnonneg]
      dsimp [Nγ]; rw [← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith only [hcs, hp_sq, hsum_nn]
    calc
      frobNorm V ≤ ∑ k : n, frobNorm (γ k • C.verticalScaleDir k) :=
        frobNorm_sum_le Finset.univ fun k ↦ γ k • C.verticalScaleDir k
      _ ≤ ∑ k : n, |γ k| * cE := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [frobNorm_smul_eq]
            exact mul_le_mul_of_nonneg_left (hEk_bound k) (abs_nonneg _)
      _ = (∑ k : n, |γ k|) * cE := by rw [← Finset.sum_mul]
      _ ≤ (p * Nγ) * cE := mul_le_mul_of_nonneg_right hγ_sum hcE.le
      _ = p * cE * Nγ := by ring
  have hRB_le_Nβ : frobNorm R_B ≤
      2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nβ + cC * Nβ ^ 2 := by
    have h1 : frobNorm (Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ≤
        Nβ * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
      rw [← hNβ_eq]; exact frobNorm_mul_le _ _
    have h2 : frobNorm (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β) ≤
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nβ := by
      rw [← hNβ_eq]; exact frobNorm_mul_le _ _
    have h3 : frobNorm (Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β) ≤
        cC * Nβ ^ 2 := by
      have hmul1 : frobNorm (Matrix.diagonal β * (C₂ : Matrix n n ℝ)) ≤ Nβ * cC := by
        rw [← hNβ_eq]
        exact (frobNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hC₂_norm (frobNorm_nonneg _))
      have hmul2 : frobNorm (Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β) ≤
          (Nβ * cC) * Nβ := by
        refine (frobNorm_mul_le _ _).trans ?_
        rw [hNβ_eq]
        exact mul_le_mul_of_nonneg_right hmul1 (Real.sqrt_nonneg _)
      have hrew : (Nβ * cC) * Nβ = cC * Nβ ^ 2 := by ring
      linarith only [hmul2, hrew]
    have htri : frobNorm R_B ≤
        frobNorm (Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) +
          frobNorm (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β) +
          frobNorm (Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β) := by
      dsimp [R_B]
      calc
        frobNorm (Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β +
            Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β)
            ≤ frobNorm (Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
                ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β) +
              frobNorm (Matrix.diagonal β * (C₂ : Matrix n n ℝ) * Matrix.diagonal β) :=
            frobNorm_add_le _ _
        _ ≤ _ := add_le_add_left
              (frobNorm_add_le
                (Matrix.diagonal β * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))
                (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal β)) _
    linarith only [htri, h1, h2, h3]
  let R₁ : ℝ := 2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nγ + 2 * cC * Nγ ^ 2
  let R₂ : ℝ := 2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nα + 2 * cC * Nα ^ 2
  have hR₁ : 0 ≤ R₁ := by
    dsimp [R₁]
    exact add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (frobNorm_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hcC.le) (sq_nonneg _))
  have hR₂ : 0 ≤ R₂ := by
    dsimp [R₂]
    exact add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (frobNorm_nonneg _)) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two hcC.le) (sq_nonneg _))
  have hRB_split : frobNorm R_B ≤ R₁ + R₂ := by
    have hNβ_sq : Nβ ^ 2 ≤ 2 * Nγ ^ 2 + 2 * Nα ^ 2 := by
      nlinarith only [hNβ_tri, sq_nonneg (Nγ - Nα), Real.sqrt_nonneg (∑ k : n, β k ^ 2),
        Real.sqrt_nonneg (∑ k : n, γ k ^ 2), Real.sqrt_nonneg (∑ k : n, α k ^ 2)]
    dsimp [R₁, R₂]
    nlinarith only [hRB_le_Nβ, hNβ_tri, hNβ_sq, hcC,
      frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))]
  have hR₂_bound : R₂ ≤ cR₂ * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
      frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
    have ha := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have hb := frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have hY_sq : frobNorm Y ^ 2 ≤
        2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      nlinarith only [hY_nonneg, hY_le,
        sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))]
    have hcross : 2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) *
        (p * cAlpha * frobNorm Y) ≤
        2 * p * cAlpha * (frobNorm Y ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      have hpc : 0 ≤ p * cAlpha := mul_nonneg hp hcAlpha
      have hsq_diff : 0 ≤ (frobNorm Y -
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 2 := sq_nonneg _
      have hbase : 2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y ≤
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        linarith only [hsq_diff, show (frobNorm Y -
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 2 =
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 -
          2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y by ring]
      calc
        2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * (p * cAlpha * frobNorm Y)
            = (p * cAlpha) *
                (2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y) := by ring
        _ ≤ (p * cAlpha) * (frobNorm Y ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hbase hpc
        _ ≤ 2 * p * cAlpha * (frobNorm Y ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
            have hsum_nn : 0 ≤ frobNorm Y ^ 2 +
                frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 :=
              add_nonneg (sq_nonneg _) (sq_nonneg _)
            nlinarith only [hpc, hsum_nn]
    have h1 : R₂ ≤ 2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) *
        (p * cAlpha * frobNorm Y) + 2 * cC * (p * cAlpha * frobNorm Y) ^ 2 := by
      dsimp only [R₂]
      have hNα_nn : 0 ≤ Nα := Real.sqrt_nonneg _
      exact add_le_add
        (mul_le_mul_of_nonneg_left hNα_le (mul_nonneg zero_le_two hb))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNα_nn hNα_le 2)
          (mul_nonneg zero_le_two hcC.le))
    have hpc : 0 ≤ p * cAlpha := mul_nonneg hp hcAlpha
    have hterm1 : 2 * p * cAlpha * (frobNorm Y ^ 2 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) ≤
        6 * p * cAlpha * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      have hsum_le : frobNorm Y ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 ≤
          3 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
        linarith only [hY_sq, sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))),
          sq_nonneg (frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))]
      calc
        2 * p * cAlpha * (frobNorm Y ^ 2 +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2)
            = 2 * (p * cAlpha) * (frobNorm Y ^ 2 +
                frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by ring
        _ ≤ 2 * (p * cAlpha) * (3 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_le (mul_nonneg zero_le_two hpc)
        _ = 6 * p * cAlpha * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by ring
    have hterm2 : 2 * cC * (p * cAlpha * frobNorm Y) ^ 2 ≤
        4 * cC * (p * cAlpha) ^ 2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      calc
        2 * cC * (p * cAlpha * frobNorm Y) ^ 2
            = (2 * cC * (p * cAlpha) ^ 2) * frobNorm Y ^ 2 := by ring
        _ ≤ (2 * cC * (p * cAlpha) ^ 2) *
              (2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
                frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hY_sq
              (mul_nonneg (mul_nonneg zero_le_two hcC.le) (sq_nonneg _))
        _ = 4 * cC * (p * cAlpha) ^ 2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by ring
    rw [hcR₂_def]
    linarith only [h1, hcross, hterm1, hterm2,
      show (6 * p * cAlpha + 4 * cC * (p * cAlpha) ^ 2) *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) =
        6 * p * cAlpha * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) +
        4 * cC * (p * cAlpha) ^ 2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) by ring]
  have hV_symm : V.IsSymm := by
    ext i j
    simp only [V, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(C.isSymm_verticalScaleDir k).apply j i]
  have horth : traceMetric C V (C.horizontalLift Y) = 0 := by
    dsimp [V]
    rw [traceMetric_sum_left]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have h0 := C.traceMetric_verticalScaleDir_horizontalLift k hY_symm
      simp only [traceMetric_def] at h0 ⊢
      rw [h0, mul_zero]
  have htr_HV : C.quotientAffineMetric Y Y + c_vert * Nγ ^ 2 ≤
      traceMetric C (-C.horizontalLift Y + V) (-C.horizontalLift Y + V) := by
    have hsym_cross : traceMetric C (C.horizontalLift Y) V =
        traceMetric C V (C.horizontalLift Y) :=
      traceMetric_symm C
        (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
            exact C.isSymm_horizontalLift hY_symm)
        (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hV_symm)
    have hsplit : traceMetric C (-C.horizontalLift Y + V) (-C.horizontalLift Y + V) =
        traceMetric C (C.horizontalLift Y) (C.horizontalLift Y) -
          2 * traceMetric C V (C.horizontalLift Y) + traceMetric C V V := by
      simp only [traceMetric_def, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
        Matrix.mul_neg, trace_add, trace_neg] at hsym_cross ⊢
      linarith only [hsym_cross]
    rw [C.quotientAffineMetric_eq_traceMetric_horizontalLift hY_symm hY_symm,
      hsplit, horth]
    have hco : c_vert * Nγ ^ 2 ≤ traceMetric C V V := by
      have hsq : Nγ ^ 2 = ∑ k : n, γ k ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      rw [hsq]; exact hcoerc γ
    linarith only [hco]
  have hH_Y := hH_bound Y hY_symm
  have hpert_12345 := lower_bound_pert12345 hc_vert hcAlpha hcE hcCinv hcH hcC hcBeta
    hδ₁ hδ_lo hp (frobNorm_nonneg _) hY_nonneg
    (Real.sqrt_nonneg _) hR₁ hR₂ hS hC₂ hY_le hY_2δ hδ_δ₁ hδ_le_δ₁ hδ₁_beta hδ_c hδ₁_c hδ₁_c2
    (hNβ_le_BC₂.trans (mul_le_mul_of_nonneg_left hBC₂ hcBeta.le)) hNα_le hNγ_tri rfl hR₂_bound
    hfourth_le_cube
  have htay_CB := hdist_taylor C₁ B hC₁_δ₁ hB_far
  have hB_tri : frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤
      p * cE * Nβ + frobNorm R_B + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
    have h1 : (B : Matrix n n ℝ) - (C : Matrix n n ℝ) =
        (∑ k : n, β k • C.verticalScaleDir k) + R_B +
          ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
      have hsub := diagPosCongr_sub_eq d.property C C₂
      dsimp [B, R_B, β] at hsub ⊢
      calc
        (diagPosCongr d.property C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)
            = ((diagPosCongr d.property C₂ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) +
                ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by abel
        _ = _ := congrArg (· + ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) hsub
    have hVβ : frobNorm (∑ k : n, β k • C.verticalScaleDir k) ≤ p * cE * Nβ := by
      have hβ_sum : ∑ k : n, |β k| ≤ p * Nβ := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
          (fun _ : n ↦ (1 : ℝ)) (fun k ↦ |β k|)
        simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          one_mul, sq_abs, ← hp_def] at hcs
        have hnonneg : 0 ≤ ∑ k : n, |β k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
        have hp_sq : p ≤ p ^ 2 := by
          rw [hp_def]
          cases Fintype.card n with
          | zero => simp
          | succ m =>
              push_cast
              have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
              nlinarith only [hm]
        have hsum_nn : 0 ≤ ∑ k : n, β k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        rw [← Real.sqrt_sq hnonneg]
        dsimp [Nβ]; rw [← Real.sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        nlinarith only [hcs, hp_sq, hsum_nn]
      calc
        frobNorm (∑ k : n, β k • C.verticalScaleDir k)
            ≤ ∑ k : n, frobNorm (β k • C.verticalScaleDir k) :=
              frobNorm_sum_le Finset.univ fun k ↦ β k • C.verticalScaleDir k
        _ ≤ ∑ k : n, |β k| * cE := Finset.sum_le_sum fun k _ ↦ by
              rw [frobNorm_smul_eq]; exact mul_le_mul_of_nonneg_left (hEk_bound k) (abs_nonneg _)
        _ = (∑ k : n, |β k|) * cE := by rw [← Finset.sum_mul]
        _ ≤ (p * Nβ) * cE := mul_le_mul_of_nonneg_right hβ_sum hcE.le
        _ = p * cE * Nβ := by ring
    rw [h1]
    have htri1 := frobNorm_add_le ((∑ k : n, β k • C.verticalScaleDir k) + R_B)
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have htri2 := frobNorm_add_le (∑ k : n, β k • C.verticalScaleDir k) R_B
    linarith only [htri1, htri2, hVβ]
  have hBC₁_tri : frobNorm ((B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ≤
      frobNorm (C.horizontalLift Y) + frobNorm V + frobNorm R_B := by
    rw [hBC₁_split]
    have hnegH : frobNorm (-C.horizontalLift Y) = frobNorm (C.horizontalLift Y) :=
      frobNorm_neg _
    linarith only [frobNorm_add_le (-C.horizontalLift Y + V) R_B,
      frobNorm_add_le (-C.horizontalLift Y) V, hnegH]
  have hpert_le : |2 * traceMetric C (-C.horizontalLift Y + V) R_B + traceMetric C R_B R_B| ≤
      2 * cCinv * (frobNorm (C.horizontalLift Y) + frobNorm V) * frobNorm R_B +
        cCinv * frobNorm R_B ^ 2 := by
    have hHV_norm : frobNorm (-C.horizontalLift Y + V) ≤
        frobNorm (C.horizontalLift Y) + frobNorm V := by
      have hnegH : frobNorm (-C.horizontalLift Y) = frobNorm (C.horizontalLift Y) :=
        frobNorm_neg _
      exact (frobNorm_add_le _ _).trans (by rw [hnegH])
    calc
      |2 * traceMetric C (-C.horizontalLift Y + V) R_B + traceMetric C R_B R_B|
          ≤ |2 * traceMetric C (-C.horizontalLift Y + V) R_B| +
              |traceMetric C R_B R_B| := abs_add_le _ _
      _ ≤ 2 * (cCinv * frobNorm (-C.horizontalLift Y + V) * frobNorm R_B) +
            cCinv * frobNorm R_B * frobNorm R_B := by
          rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), hcCinv_def]
          exact add_le_add (mul_le_mul_of_nonneg_left (abs_traceMetric_le C _ _) zero_le_two)
            (abs_traceMetric_le C _ _)
      _ ≤ 2 * cCinv * (frobNorm (C.horizontalLift Y) + frobNorm V) * frobNorm R_B +
            cCinv * frobNorm R_B ^ 2 := by
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hHV_norm (mul_nonneg zero_le_two hcCinv))
            (frobNorm_nonneg R_B)
          linarith only [h2, show 2 * (cCinv * frobNorm (-C.horizontalLift Y + V) * frobNorm R_B) =
            2 * cCinv * frobNorm (-C.horizontalLift Y + V) * frobNorm R_B by ring,
            show cCinv * frobNorm R_B * frobNorm R_B = cCinv * frobNorm R_B ^ 2 by ring]
  have htr_CB : traceMetric C (-C.horizontalLift Y + V) (-C.horizontalLift Y + V) +
      (2 * traceMetric C (-C.horizontalLift Y + V) R_B + traceMetric C R_B R_B) -
      K₁ * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
        frobNorm ((B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ^ 2 ≤ dist C₁ B ^ 2 := by
    have heq : traceMetric C ((B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ))
        ((B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) =
        traceMetric C (-C.horizontalLift Y + V) (-C.horizontalLift Y + V) +
          (2 * traceMetric C (-C.horizontalLift Y + V) R_B + traceMetric C R_B R_B) := by
      have hHV_symm : (-C.horizontalLift Y + V).IsSymm :=
        (C.isSymm_horizontalLift hY_symm).neg.add hV_symm
      have hB_symm : ((B : Matrix n n ℝ)).IsSymm := by
        simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using B.prop.1.eq
      have hC₁_symm : ((C₁ : Matrix n n ℝ)).IsSymm := by
        simpa [Matrix.IsSymm, conjTranspose_eq_transpose_of_trivial] using C₁.prop.1.eq
      have hRB_symm : R_B.IsSymm := by
        have h1 : R_B = ((B : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) -
            (-C.horizontalLift Y + V) := by rw [hBC₁_split]; abel
        rw [h1]
        exact (hB_symm.sub hC₁_symm).sub hHV_symm
      have hsym_rb : traceMetric C R_B (-C.horizontalLift Y + V) =
          traceMetric C (-C.horizontalLift Y + V) R_B :=
        traceMetric_symm C
          (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hRB_symm)
          (by rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hHV_symm)
      rw [hBC₁_split]
      have hexp : traceMetric C ((-C.horizontalLift Y + V) + R_B)
          ((-C.horizontalLift Y + V) + R_B) =
          traceMetric C (-C.horizontalLift Y + V) (-C.horizontalLift Y + V) +
            traceMetric C (-C.horizontalLift Y + V) R_B +
            traceMetric C R_B (-C.horizontalLift Y + V) + traceMetric C R_B R_B := by
        simp only [traceMetric_def, Matrix.add_mul, Matrix.mul_add, trace_add]
        ring
      linarith only [hexp, hsym_rb]
    rw [← heq]
    linarith only [(abs_le.mp htay_CB).1]
  have hNγ_le_δ₁ : Nγ ≤ (2 * cBeta + 1) * δ₁ := by
    have h1 : Nβ ≤ cBeta * (2 * δ₁) :=
      hNβ_le_BC₂.trans (mul_le_mul_of_nonneg_left hBC₂ hcBeta.le)
    have h2 : Nα ≤ (p * cAlpha) * (2 * δ_lo) :=
      hNα_le.trans (mul_le_mul_of_nonneg_left hY_2δ (by positivity))
    have h3 : (p * cAlpha) * (2 * δ_lo) ≤ δ₁ := by
      have hdiff : δ_lo * (4 * p * cAlpha + 4) - (p * cAlpha) * (2 * δ_lo) =
          2 * (δ_lo * (p * cAlpha)) + 4 * δ_lo := by ring
      have hnn1 : 0 ≤ δ_lo * (p * cAlpha) := mul_nonneg hδ_lo.le (mul_nonneg hp hcAlpha)
      linarith only [hδ_δ₁, hdiff, hnn1, hδ_lo.le]
    linarith only [hNγ_tri, h1, h2, h3]
  have hpert_12345' :
      2 * cCinv * frobNorm (C.horizontalLift Y) *
          (2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nγ) +
        2 * cCinv * frobNorm (C.horizontalLift Y) * (2 * cC * Nγ ^ 2) +
        2 * cCinv * (p * cE * Nγ) * R₁ +
        2 * cCinv * (p * cE * Nγ) * R₂ +
        cCinv * (R₁ + R₂) ^ 2 ≤
        (5 * c_vert / 8) * Nγ ^ 2 +
          ((64 / c_vert) * (2 * cCinv * cH) ^ 2 +
            (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
            4 * cCinv * cR₂ ^ 2) * S := by
    have h1 : 2 * cCinv * frobNorm (C.horizontalLift Y) *
          (2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nγ) ≤
        2 * cCinv * (cH * frobNorm Y) *
          (2 * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Nγ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH_Y (mul_nonneg zero_le_two hcCinv))
        (mul_nonneg (mul_nonneg zero_le_two (frobNorm_nonneg _)) (Real.sqrt_nonneg _))
    have h2 : 2 * cCinv * frobNorm (C.horizontalLift Y) * (2 * cC * Nγ ^ 2) ≤
        2 * cCinv * (cH * frobNorm Y) * (2 * cC * Nγ ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH_Y (mul_nonneg zero_le_two hcCinv))
        (mul_nonneg (mul_nonneg zero_le_two hcC.le) (sq_nonneg _))
    linarith only [hpert_12345, h1, h2]
  rw [hcL1_def]
  exact lower_bound_taylor_combine hc_vert hcAlpha hcE hcCinv hcH hcC hcBlin hcHV hK₁
    hδ₁ hcBeta (by rw [hcR₂_def]; positivity)
    (frobNorm_nonneg _) (frobNorm_nonneg _) (frobNorm_nonneg _) (frobNorm_nonneg _)
    (frobNorm_nonneg _) (frobNorm_nonneg _) (Real.sqrt_nonneg _)
    hC₂ hδ_1 hY_le hH_Y hV_norm hRB_le_Nβ hRB_split hR₂_bound
    hNβ_half hNα_le hNβ_tri (Real.sqrt_nonneg _) hNγ_le_δ₁ hδ₁_t
    hS rfl hB_tri hBC₁_tri hcBlin_def hcHV_def hp htr_HV
    hpert_12345'
    rfl hR₂ hpert_le htr_CB

private lemma exists_quotientAffineDist_sq_sub_quotientAffineMetric_lower (C : PosDefMatrix n) :
    ∃ δ_lo : ℝ, 0 < δ_lo ∧ ∃ K_lo : ℝ, 0 ≤ K_lo ∧
      ∀ C₁ C₂ : PosDefMatrix n,
        frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_lo →
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_lo →
        C.quotientAffineMetric ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
            ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) -
          quotientAffineDist C₁ C₂ ^ 2 ≤
          K_lo * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
  classical
  obtain ⟨δ₁_raw, hδ₁_raw, K₁, hK₁, hdist_taylor_raw⟩ := dist_sq_sub_traceMetric_le C
  obtain ⟨c_vert, hc_vert, hcoerc⟩ := exists_vertical_coercive C
  obtain ⟨cAlpha, cE, _, cH, cMetric, hcAlpha, hcE, _, hcH, hcMetric,
    hα_bound, hEk_bound, _, hH_bound, hgQ_bound⟩ := exists_horizontal_and_metric_bounds C
  let cCinv : ℝ := frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2
  have hcCinv : 0 ≤ cCinv := sq_nonneg _
  let p : ℝ := (Fintype.card n : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  let cDiag : ℝ := if hn : Nonempty n then
    Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ (C : Matrix n n ℝ) i i) else 1
  have hcDiag_pos : 0 < cDiag := by
    dsimp [cDiag]
    split_ifs with hn
    · refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ?_
      have hpos := C.prop.2 (x := Finsupp.single i (1 : ℝ))
        (Finsupp.single_ne_zero.mpr one_ne_zero)
      simpa [Finsupp.sum_single_index] using hpos
    · exact zero_lt_one
  have hcDiag_le : ∀ k : n, cDiag ≤ (C : Matrix n n ℝ) k k := by
    intro k; dsimp [cDiag]; split_ifs with hn
    · exact Finset.inf'_le _ (Finset.mem_univ k)
    · exact False.elim (hn ⟨k⟩)
  let cBeta : ℝ := (2 / cDiag) * (p + 1)
  have hcBeta : 0 < cBeta := by positivity
  let cC : ℝ := frobNorm (C : Matrix n n ℝ) + 1
  have hcC : 0 < cC := add_pos_of_nonneg_of_pos (frobNorm_nonneg _) zero_lt_one
  let cBlin : ℝ := p * cE + 2 + cC
  have hcBlin : 0 < cBlin := by positivity
  let cHV : ℝ := cH + p * cE + 2 + cC
  have hcHV : 0 < cHV := by positivity
  let δ₁ : ℝ := min δ₁_raw
    (min (1 / (4 * cBeta + 1))
      (min (c_vert / (64 * cCinv * (p * cE + 1) * (1 + cC) * (4 * cBeta + 1) + 1))
        (min (c_vert / (64 * cCinv * (2 + cC) ^ 2 * (4 * cBeta + 1) + 1))
          (c_vert / (64 * (K₁ + 1) * (1 + cBlin) * cHV ^ 2 * (4 * cBeta + 1) + 1)))))
  have hδ₁ : 0 < δ₁ :=
    lt_min hδ₁_raw (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have hdist_taylor : ∀ A B : PosDefMatrix n,
      frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
      frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
      |dist A B ^ 2 - traceMetric C ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))
          ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))| ≤
        K₁ * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
          frobNorm ((B : Matrix n n ℝ) - (A : Matrix n n ℝ)) ^ 2 :=
    fun A B hA hB ↦ hdist_taylor_raw A B (hA.trans (min_le_left _ _)) (hB.trans (min_le_left _ _))
  have hball_open : {B : PosDefMatrix n |
      frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) < δ₁} ∈ 𝓝 C := by
    have hcont_f : Continuous (fun B : PosDefMatrix n ↦
        frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
      have hval : Continuous (fun B : PosDefMatrix n ↦ (B : Matrix n n ℝ)) :=
        PosDefMatrix.isEmbedding_coe.continuous
      have hcont_entry (i j : n) : Continuous (fun B : PosDefMatrix n ↦
          ((B : Matrix n n ℝ) i j - (C : Matrix n n ℝ) i j) ^ 2) :=
        (((continuous_apply j).comp ((continuous_apply i).comp hval)).sub continuous_const).pow 2
      have hcont_row (i : n) : Continuous (fun B : PosDefMatrix n ↦
          ∑ j : n, ((B : Matrix n n ℝ) i j - (C : Matrix n n ℝ) i j) ^ 2) := by
        suffices ∀ s : Finset n, Continuous (fun B : PosDefMatrix n ↦
            ∑ j ∈ s, ((B : Matrix n n ℝ) i j - (C : Matrix n n ℝ) i j) ^ 2) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hcont_entry i a).add ih
      have hcont_sum : Continuous (fun B : PosDefMatrix n ↦
          ∑ i : n, ∑ j : n, ((B : Matrix n n ℝ) i j - (C : Matrix n n ℝ) i j) ^ 2) := by
        suffices ∀ s : Finset n, Continuous (fun B : PosDefMatrix n ↦
            ∑ i ∈ s, ∑ j : n, ((B : Matrix n n ℝ) i j - (C : Matrix n n ℝ) i j) ^ 2) from
          this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hcont_row a).add ih
      exact Real.continuous_sqrt.comp hcont_sum
    exact hcont_f.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [frobNorm_zero] using hδ₁))
  obtain ⟨eps, heps_pos, heps_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_open
  let cDistC : ℝ := Real.sqrt (cCinv + K₁) + 1
  have hcDistC : 0 < cDistC := by positivity
  let δ_lo : ℝ := min (δ₁ / (4 * p * cAlpha + 4))
    (min (cDiag / 4)
      (min (eps / (4 * (Real.sqrt cMetric + cDistC + 1)))
        (c_vert / (128 * cCinv * cH * cC + 1))))
  have hδ_lo : 0 < δ_lo :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let cR₂ : ℝ := 6 * p * cAlpha + 4 * cC * (p * cAlpha) ^ 2
  let cL1 : ℝ := (64 / c_vert) * (2 * cCinv * cH) ^ 2 +
    (16 / c_vert) * (2 * cCinv * p * cE * cR₂) ^ 2 +
    4 * cCinv * cR₂ ^ 2 + 4 * cCinv * cH * cR₂ +
    32 * K₁ * ((cBlin + 1) * (p * cAlpha + 1)) * (cHV * (p * cAlpha + 1)) ^ 2
  have hcL1 : 0 ≤ cL1 := by positivity
  refine ⟨δ_lo, hδ_lo, 4 * cL1 + 1, by positivity, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  let Y : Matrix n n ℝ := (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
  have hY_symm : Y.IsSymm := by
    have h1 : ((C₁ : Matrix n n ℝ))ᵀ = (C₁ : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact C₁.prop.1.eq
    have h2 : ((C₂ : Matrix n n ℝ))ᵀ = (C₂ : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact C₂.prop.1.eq
    change ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))ᵀ = (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
    rw [Matrix.transpose_sub, h1, h2]
  have hY_nonneg : 0 ≤ frobNorm Y := frobNorm_nonneg _
  have hY_le : frobNorm Y ≤
      frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
    have h1 : Y = ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
        ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by ext i j; simp [Y]
    rw [h1]
    exact frobNorm_sub_le _ _
  have hY_2δ : frobNorm Y ≤ 2 * δ_lo := by linarith only [hY_le, hC₁, hC₂]
  have hδ₁_1 : δ₁ ≤ 1 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans
      (div_le_self zero_le_one (by linarith only [hcBeta]))
  have hδ_δ₁ : δ_lo * (4 * p * cAlpha + 4) ≤ δ₁ :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδ_1 : δ_lo ≤ 1 := by
    have hp_nn : 0 ≤ p * cAlpha := mul_nonneg hp hcAlpha
    nlinarith only [hδ_lo, hδ_δ₁, hδ₁_1, hp_nn]
  have hδ_le_δ₁ : δ_lo ≤ δ₁ := by
    have hp_nn : 0 ≤ p * cAlpha := mul_nonneg hp hcAlpha
    nlinarith only [hδ_lo, hδ_δ₁, hp_nn]
  have hC₁_δ₁ : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ :=
    hC₁.trans hδ_le_δ₁
  have hC₂_δ₁ : frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ :=
    hC₂.trans hδ_le_δ₁
  have hC₂_norm : frobNorm (C₂ : Matrix n n ℝ) ≤ cC := by
    have htri := frobNorm_add_le
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) (C : Matrix n n ℝ)
    rw [sub_add_cancel] at htri
    dsimp [cC]; linarith only [htri, hC₂, hδ_1]
  let S : ℝ := frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
    frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3
  have hS : 0 ≤ S := by
    dsimp [S]
    exact add_nonneg (pow_nonneg (frobNorm_nonneg _) 3) (pow_nonneg (frobNorm_nonneg _) 3)
  have hfourth_le_cube : (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
      frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) ^ 2 ≤ 2 * S := by
    have ha := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have hb := frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have ha1 : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ 1 := by
      linarith only [hC₁, hδ_1]
    have hb1 : frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ 1 := by
      linarith only [hC₂, hδ_1]
    dsimp [S]
    nlinarith only [ha, hb, ha1, hb1,
      sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 -
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2),
      mul_nonneg (sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) ha,
      mul_nonneg (sq_nonneg (frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) hb]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  by_cases hneg : C.quotientAffineMetric Y Y - (4 * cL1 + 1) * S ≤ 0
  · exact hneg.trans (sq_nonneg _)
  push Not at hneg
  let L : ℝ := Real.sqrt (C.quotientAffineMetric Y Y - (4 * cL1 + 1) * S)
  rw [← Real.sq_sqrt hneg.le]
  have hL_le : L ≤ quotientAffineDist C₁ C₂ := by
    rw [quotientAffineDist_def]
    refine le_csInf ⟨dist C₁ C₂, ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩, by simp⟩ ?_
    rintro _ ⟨d, rfl⟩
    exact lower_bound_for_diagCongr hδ₁_raw hK₁ hdist_taylor_raw hc_vert hcoerc
      hcAlpha hcE hcCinv rfl hcH hcMetric hcL1 hα_bound hEk_bound hH_bound hgQ_bound
      hp rfl hcDiag_pos hcDiag_le hcBeta rfl hcC hcBlin hcHV rfl rfl rfl hδ₁ (min_le_left _ _)
      ((le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _)))
      ((le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      ((le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))))
      ((le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _)))))
      hdist_taylor heps_pos (fun h ↦ heps_sub h) hcDistC rfl hδ_lo
      ((le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((le_div_iff₀ (by positivity)).mp
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      rfl hC₁ hC₂ hY_symm hY_nonneg hY_le hY_2δ hδ₁_1 hδ_δ₁ hδ_le_δ₁ hδ_1
      hC₁_δ₁ hC₂_δ₁ hC₂_norm hfourth_le_cube d
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (quotientAffineDist_nonneg _ _)]
    exact hL_le)


/-- Local third-order Taylor expansion of the squared quotient-affine distance around `(C, C)`:
there exist `δ > 0` and `K ≥ 0` such that for all `C₁, C₂ : PosDefMatrix n` within Frobenius
distance `δ` of `C`,
`|quotientAffineDist C₁ C₂ ^ 2 - C.quotientAffineMetric (C₁ - C₂) (C₁ - C₂)| ≤
  K * (frobNorm (C₁ - C) ^ 3 + frobNorm (C₂ - C) ^ 3)`. -/
public theorem exists_quotientAffineDist_sq_sub_quotientAffineMetric_le (C : PosDefMatrix n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, 0 ≤ K ∧
      ∀ C₁ C₂ : PosDefMatrix n,
        frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ →
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ →
        |quotientAffineDist C₁ C₂ ^ 2 -
            C.quotientAffineMetric ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
              ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))| ≤
          K * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
  obtain ⟨δ_up, hδ_up, K_up, hK_up, hup⟩ :=
    exists_quotientAffineDist_sq_sub_quotientAffineMetric_upper C
  obtain ⟨δ_lo, hδ_lo, K_lo, hK_lo, hlo⟩ :=
    exists_quotientAffineDist_sq_sub_quotientAffineMetric_lower C
  refine ⟨min δ_up δ_lo, lt_min hδ_up hδ_lo, K_up + K_lo, add_nonneg hK_up hK_lo,
    fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  have h1 := hup C₁ C₂ (hC₁.trans (min_le_left _ _)) (hC₂.trans (min_le_left _ _))
  have h2 := hlo C₁ C₂ (hC₁.trans (min_le_right _ _)) (hC₂.trans (min_le_right _ _))
  have hn1 := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
  have hn2 := frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
  have hS : 0 ≤ frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
      frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 := by positivity
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end QuotientTaylor

end PosDefMatrix

end Matrix

