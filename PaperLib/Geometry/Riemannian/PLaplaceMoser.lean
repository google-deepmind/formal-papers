/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceLp

import PaperLib.Geometry.Riemannian.LinearizedBochner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Nash–Moser Local `L^∞` and Global Gradient Estimates for Linearized `p`-Laplace Subsolutions

This module iterates the weighted Caccioppoli–Saloff-Coste integral inequality
(`pLaplace_caccioppoli_saloffCoste_ball`) starting from the three-quarter ball `L^γ` gradient
estimate (`pLaplace_lp_gradient_ball`) over concentric shrinking geodesic balls
`r_k = R / 2 + R / 4 ^ (k + 1)` with Sobolev-boosted exponents `β_k = (ν / (ν - 2)) ^ k * γ`,
obtaining local `L^∞` gradient estimates on half-balls `B(o, R / 2)`, global gradient bounds on
complete boundaryless smooth Riemannian `n`-manifolds (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`), and Ricci-nonnegative Liouville rigidity when `κ = 0`.

## Main declarations

* **Iteration constants**: `RiemannianGeometry.pLaplaceMoserC9` (`pLaplaceMoserC9_def`,
  `one_le_pLaplaceMoserC9`, `pLaplaceMoserC9_pos`), `RiemannianGeometry.pLaplaceMoserC10`
  (`pLaplaceMoserC10_def`, `pLaplaceMoserC10_two`, `pLaplaceMoserC10_pos`),
  `RiemannianGeometry.pLaplaceMoserC11` (`pLaplaceMoserC11_def`, `pLaplaceMoserC11_neg_right`,
  `pLaplaceMoserC11_pos`).
* **Local `L^∞` half-ball gradient estimates**: `RiemannianGeometry.pLaplace_moser_gradient_ball`,
  `RiemannianGeometry.pLaplace_moser_sSup_gradient_ball`,
  `RiemannianGeometry.pLaplace_moser_eLpNorm_top_gradient_ball`.
* **Global gradient estimate and Liouville rigidity**:
  `RiemannianGeometry.pLaplace_moser_gradient_global`,
  `RiemannianGeometry.pLaplace_moser_const_of_nonneg_ricci`.

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace RiemannianGeometry

/-! ### 1. Nash–Moser iteration constants -/

section Constants

/-- Single-step Nash–Moser iteration constant
`max 1 ((3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * pLaplaceMoserC4 p) /`
`pLaplaceMoserC3 p α₀)`. -/
@[expose] def pLaplaceMoserC9 (n : ℕ) (p α₀ : ℝ) : ℝ :=
  max 1
    ((3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * pLaplaceMoserC4 p) /
      pLaplaceMoserC3 p α₀)

theorem pLaplaceMoserC9_def (n : ℕ) (p α₀ : ℝ) :
    pLaplaceMoserC9 n p α₀ =
      max 1
        ((3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * pLaplaceMoserC4 p) /
          pLaplaceMoserC3 p α₀) := rfl

/-- Lower bound `1 ≤ pLaplaceMoserC9 n p α₀` for all parameters. -/
theorem one_le_pLaplaceMoserC9 (n : ℕ) (p α₀ : ℝ) : 1 ≤ pLaplaceMoserC9 n p α₀ :=
  le_max_left 1 _

/-- Positivity of `pLaplaceMoserC9 n p α₀` for all parameters. -/
theorem pLaplaceMoserC9_pos (n : ℕ) (p α₀ : ℝ) : 0 < pLaplaceMoserC9 n p α₀ :=
  zero_lt_one.trans_le (one_le_pLaplaceMoserC9 n p α₀)

/-- Cumulative Nash–Moser product constant
`pLaplaceMoserC9 n p α₀ ^ (ν / 4) * Real.exp (2 * ν) * 4 ^ (ν ^ 2 / 4)`, where
`ν = (saloffCosteDim n : ℝ)`. -/
@[expose] def pLaplaceMoserC10 (n : ℕ) (p α₀ : ℝ) : ℝ :=
  pLaplaceMoserC9 n p α₀ ^ ((saloffCosteDim n : ℝ) / 4) *
    Real.exp (2 * (saloffCosteDim n : ℝ)) *
    (4 : ℝ) ^ ((saloffCosteDim n : ℝ) ^ 2 / 4)

theorem pLaplaceMoserC10_def (n : ℕ) (p α₀ : ℝ) :
    pLaplaceMoserC10 n p α₀ =
      pLaplaceMoserC9 n p α₀ ^ ((saloffCosteDim n : ℝ) / 4) *
        Real.exp (2 * (saloffCosteDim n : ℝ)) *
        (4 : ℝ) ^ ((saloffCosteDim n : ℝ) ^ 2 / 4) := rfl

@[simp, grind =] theorem pLaplaceMoserC10_two (p α₀ : ℝ) :
    pLaplaceMoserC10 2 p α₀ = pLaplaceMoserC9 2 p α₀ * Real.exp 8 * 256 := by
  rw [pLaplaceMoserC10_def, saloffCosteDim_two]; norm_num

/-- Positivity of `pLaplaceMoserC10 n p α₀` for all parameters. -/
theorem pLaplaceMoserC10_pos (n : ℕ) (p α₀ : ℝ) : 0 < pLaplaceMoserC10 n p α₀ := by
  rw [pLaplaceMoserC10_def]
  have hC9 := pLaplaceMoserC9_pos n p α₀
  positivity

/-- Full local and global Nash–Moser gradient estimate constant
`pLaplaceMoserC10 n p α₀ * pLaplaceMoserC8 n p α₀ β * pLaplaceMoserBaseCoeff n p β C₁ ^ 2`. -/
@[expose] def pLaplaceMoserC11 (n : ℕ) (p α₀ β C₁ : ℝ) : ℝ :=
  pLaplaceMoserC10 n p α₀ * pLaplaceMoserC8 n p α₀ β * pLaplaceMoserBaseCoeff n p β C₁ ^ 2

theorem pLaplaceMoserC11_def (n : ℕ) (p α₀ β C₁ : ℝ) :
    pLaplaceMoserC11 n p α₀ β C₁ =
      pLaplaceMoserC10 n p α₀ * pLaplaceMoserC8 n p α₀ β *
        pLaplaceMoserBaseCoeff n p β C₁ ^ 2 := rfl

@[simp, grind =] theorem pLaplaceMoserC11_neg_right (n : ℕ) (p α₀ β C₁ : ℝ) :
    pLaplaceMoserC11 n p α₀ β (-C₁) = pLaplaceMoserC11 n p α₀ β C₁ := by
  simp only [pLaplaceMoserC11_def, pLaplaceMoserBaseCoeff_neg_right]

/-- Positivity of `pLaplaceMoserC11 n p α₀ β C₁` for `2 ≤ n`, `1 < p`, `3 / 2 ≤ α₀`, and `0 < β`. -/
theorem pLaplaceMoserC11_pos {n : ℕ} {p α₀ β C₁ : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) :
    0 < pLaplaceMoserC11 n p α₀ β C₁ := by
  rw [pLaplaceMoserC11_def]
  have h10 := pLaplaceMoserC10_pos n p α₀
  have h8 := pLaplaceMoserC8_pos hn hp hα₀ hβ
  have hc₀ : 0 < pLaplaceMoserBaseCoeff n p β C₁ :=
    zero_lt_two.trans_le (two_le_pLaplaceMoserBaseCoeff n p β C₁)
  positivity

end Constants

/-! ### 2. Analytic helpers for Moser exponent sums, recurrence, and `L^∞` limit -/

section MoserHelpers

private lemma rpow_inv_tendsto_one {c : ℝ} (hc : 0 < c) {β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) :
    Tendsto (fun k ↦ c ^ (1 / β k)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k ↦ (1 : ℝ) / β k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hβ
  have h1 : Tendsto (fun k ↦ Real.log c * (1 / β k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h0.const_mul (Real.log c)
  have h2 : Tendsto (fun k ↦ Real.exp (Real.log c * (1 / β k))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
  refine h2.congr fun k ↦ ?_
  rw [Real.rpow_def_of_pos hc]

private lemma moser_sum_inv_eq {ν γ : ℝ} (hν : 3 ≤ ν) (hγ : 0 < γ) (k : ℕ) :
    let s : ℝ := ν / (ν - 2)
    (∑ j ∈ Finset.range k, (s ^ j * γ)⁻¹) = (ν / (2 * γ)) * (1 - (s ^ k)⁻¹) := by
  intro s
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hs_pos : 0 < s := div_pos hν_pos hν2_pos
  have hs_inv_eq : s⁻¹ = 1 - 2 / ν := by
    dsimp only [s]; rw [inv_div]; field_simp [hν_pos.ne']
  have hs_inv_ne : s⁻¹ ≠ 1 := by rw [hs_inv_eq]; intro h; linarith [div_pos two_pos hν_pos]
  have hgeom : ∑ j ∈ Finset.range k, (s⁻¹) ^ j = (1 - (s⁻¹) ^ k) / (1 - s⁻¹) := by
    rw [geom_sum_eq hs_inv_ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have h1sub : 1 - s⁻¹ = 2 / ν := by rw [hs_inv_eq]; ring
  calc ∑ j ∈ Finset.range k, (s ^ j * γ)⁻¹
      = γ⁻¹ * ∑ j ∈ Finset.range k, (s⁻¹) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_inv, inv_pow, mul_comm]
    _ = γ⁻¹ * ((1 - (s⁻¹) ^ k) / (2 / ν)) := by rw [hgeom, h1sub]
    _ = (ν / (2 * γ)) * (1 - (s ^ k)⁻¹) := by
        rw [inv_pow]; field_simp [hν_pos.ne', hγ.ne']

private lemma moser_sum_two_mul_index_le {ν γ : ℝ} (hν : 3 ≤ ν) (hγ : 0 < γ) (k : ℕ) :
    let s : ℝ := ν / (ν - 2)
    (∑ j ∈ Finset.range k, (2 * (j : ℝ)) / (s ^ j * γ)) ≤ ν ^ 2 / (2 * γ) := by
  intro s; have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hs_pos : 0 < s := div_pos hν_pos hν2_pos
  set r : ℝ := s⁻¹
  have hr_eq : r = 1 - 2 / ν := by dsimp only [r, s]; rw [inv_div]; field_simp [hν_pos.ne']
  have hr_nn : 0 ≤ r := inv_nonneg.mpr hs_pos.le
  have hr_lt1 : r < 1 := by rw [hr_eq]; linarith [div_pos two_pos hν_pos]
  have h1r : 1 - r = 2 / ν := by rw [hr_eq]; ring
  have htele : (1 - r) * (∑ j ∈ Finset.range k, (j : ℝ) * r ^ j) + (k : ℝ) * r ^ k =
      ∑ j ∈ Finset.range k, r ^ (j + 1) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Nat.cast_succ, pow_succ]; linarith
  have hsum_r : ∑ j ∈ Finset.range k, r ^ (j + 1) ≤ r / (1 - r) := by
    have hgeom : ∑ j ∈ Finset.range k, r ^ j = (1 - r ^ k) / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    calc ∑ j ∈ Finset.range k, r ^ (j + 1)
        = r * ∑ j ∈ Finset.range k, r ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      _ = r * ((1 - r ^ k) / (1 - r)) := by rw [hgeom]
      _ ≤ r * (1 / (1 - r)) := by gcongr; linarith [pow_nonneg hr_nn k]
      _ = r / (1 - r) := by ring
  have hsum_jr : ∑ j ∈ Finset.range k, (j : ℝ) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
    have h1 : (1 - r) * (∑ j ∈ Finset.range k, (j : ℝ) * r ^ j) ≤ 1 / (1 - r) := by
      have := mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr_nn k)
      linarith [div_le_div_of_nonneg_right hr_lt1.le h1r_pos.le]
    rw [le_div_iff₀ (sq_pos_of_pos h1r_pos)]; linarith [(le_div_iff₀ h1r_pos).mp h1]
  calc ∑ j ∈ Finset.range k, (2 * (j : ℝ)) / (s ^ j * γ)
      = (2 / γ) * ∑ j ∈ Finset.range k, (j : ℝ) * r ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [r]; rw [inv_pow]; field_simp [hs_pos.ne', hγ.ne']
    _ ≤ (2 / γ) * (1 / (1 - r) ^ 2) := mul_le_mul_of_nonneg_left hsum_jr (by positivity)
    _ = ν ^ 2 / (2 * γ) := by rw [h1r]; field_simp [hν_pos.ne', hγ.ne']

private lemma moser_step_algebra {n : ℕ} {p α₀ β C₁ κ R V I_curr I_next : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hR : 0 < R) (hV : 0 < V)
    (hI_curr : 0 ≤ I_curr) (hI_next : 0 ≤ I_next) (k : ℕ)
    (hsob :
      let ν : ℝ := (saloffCosteDim n : ℝ)
      let s : ℝ := ν / (ν - 2)
      let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
      let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
      let βk : ℝ := s ^ k * γ
      let tk : ℝ := βk - (α₀ + p / 2 - 1)
      (pLaplaceMoserC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          I_next ^ ((ν - 2) / ν) ≤
        (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2 +
          (pLaplaceMoserC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) * I_curr) :
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let s : ℝ := ν / (ν - 2)
    let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
    let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
    let βk : ℝ := s ^ k * γ
    I_next ^ (1 / (s * βk)) ≤
      (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / βk) *
        (4 : ℝ) ^ ((2 * (k : ℝ)) / βk) * I_curr ^ (1 / βk) := by
  intro ν s t₀ γ βk; set tk : ℝ := βk - (α₀ + p / 2 - 1)
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hs_gt1 : 1 < s := (one_lt_div hν2_pos).mpr (by linarith)
  have hs_le3 : s ≤ 3 := (div_le_iff₀ hν2_pos).mpr (by linarith)
  have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht₀_pos : 0 < t₀ := by linarith
  have hγ_pos : 0 < γ := pLaplaceMoserGamma_pos hn hp hα₀ hR.le
  have hβk_pos : 0 < βk := mul_pos (pow_pos hs_pos k) hγ_pos
  have hγ_ge_q01 : α₀ + p / 2 + t₀ - 1 ≤ γ := by
    dsimp only [γ]; rw [pLaplaceMoserGamma_def]; exact le_mul_of_one_le_left (by linarith) hs_gt1.le
  have hβk_ge_γ : γ ≤ βk := le_mul_of_one_le_left hγ_pos.le (one_le_pow₀ hs_gt1.le)
  have htk_ge_t₀ : t₀ ≤ tk := by dsimp only [tk]; linarith
  have htk_pos : 0 < tk := lt_of_lt_of_le ht₀_pos htk_ge_t₀
  have hC₃ := pLaplaceMoserC3_pos hp hα₀; have hC₄ := pLaplaceMoserC4_pos hp
  have hC₅ := pLaplaceMoserC5_pos hn hp hα₀; have hC₉_pos := pLaplaceMoserC9_pos n p α₀
  have htk_le : tk ≤ 3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k) := by
    have hsk_le : s ^ k ≤ (4 : ℝ) ^ (2 * k) := by
      have h1 : s ≤ (4 : ℝ) ^ 2 := by linarith
      calc s ^ k ≤ ((4 : ℝ) ^ 2) ^ k := pow_le_pow_left₀ hs_pos.le h1 k
        _ = (4 : ℝ) ^ (2 * k) := (pow_mul (4 : ℝ) 2 k).symm
    have hq01_le : α₀ + p / 2 + t₀ - 1 ≤ (α₀ + p / 2 + 1) * t₀ := by nlinarith
    have hγ_le : γ ≤ 3 * (α₀ + p / 2 + 1) * t₀ := by
      dsimp only [γ]; rw [pLaplaceMoserGamma_def]
      calc s * (α₀ + p / 2 + t₀ - 1)
          ≤ 3 * ((α₀ + p / 2 + 1) * t₀) :=
            mul_le_mul hs_le3 hq01_le (by linarith) (by norm_num)
        _ = 3 * (α₀ + p / 2 + 1) * t₀ := by ring
    have htk_lt_βk : tk ≤ βk := by dsimp only [tk]; linarith
    calc tk ≤ s ^ k * γ := htk_lt_βk
      _ ≤ (4 : ℝ) ^ (2 * k) * (3 * (α₀ + p / 2 + 1) * t₀) :=
          mul_le_mul hsk_le hγ_le hγ_pos.le (by positivity)
      _ = 3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k) := by ring
  have hscaled := mul_le_mul_of_nonneg_left hsob
    (by positivity : 0 ≤ (tk / pLaplaceMoserC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2)
  have hlhs_cancel : (tk / pLaplaceMoserC3 p α₀) * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
      ((pLaplaceMoserC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ)) = 1 := by
    have hV_c : V ^ (-(2 / ν)) * V ^ (2 / ν) = 1 := by
      rw [← Real.rpow_add hV, neg_add_cancel, Real.rpow_zero]
    have hR2 : R ^ (2 : ℕ) * R ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
    have hexp : Real.exp t₀ * Real.exp (-t₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have htC : (tk / pLaplaceMoserC3 p α₀) * (pLaplaceMoserC3 p α₀ / tk) = 1 := by
      field_simp [htk_pos.ne', hC₃.ne']
    linear_combination ((Real.exp t₀ * Real.exp (-t₀)) * (V ^ (-(2 / ν)) * V ^ (2 / ν)) *
      (R ^ 2 * R ^ (-2 : ℝ))) * htC + ((V ^ (-(2 / ν)) * V ^ (2 / ν)) * (R ^ 2 * R ^ (-2 : ℝ))) *
      hexp + (R ^ 2 * R ^ (-2 : ℝ)) * hV_c + hR2
  dsimp only [ν, s, t₀, γ, βk, tk] at hlhs_cancel hscaled ⊢
  rw [← mul_assoc, hlhs_cancel, one_mul] at hscaled
  have hcoeff_le : (tk / pLaplaceMoserC3 p α₀) * R ^ 2 *
      (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2 +
        (pLaplaceMoserC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) ≤
      pLaplaceMoserC9 n p α₀ * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
    have hexpand : (tk / pLaplaceMoserC3 p α₀) * R ^ 2 *
        (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2 +
          (pLaplaceMoserC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) =
        (pLaplaceMoserC5 n p α₀ / pLaplaceMoserC3 p α₀) * tk * t₀ ^ 2 +
          (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * (4 : ℝ) ^ (2 * k) := by
      field_simp [hR.ne', hC₃.ne', htk_pos.ne']
    rw [hexpand]
    have hterm1 : (pLaplaceMoserC5 n p α₀ / pLaplaceMoserC3 p α₀) * tk * t₀ ^ 2 ≤
        (3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) / pLaplaceMoserC3 p α₀) *
          t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
      calc (pLaplaceMoserC5 n p α₀ / pLaplaceMoserC3 p α₀) * tk * t₀ ^ 2
          ≤ (pLaplaceMoserC5 n p α₀ / pLaplaceMoserC3 p α₀) *
              (3 * (α₀ + p / 2 + 1) * t₀ * (4 : ℝ) ^ (2 * k)) * t₀ ^ 2 := by gcongr
        _ = (3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) / pLaplaceMoserC3 p α₀) *
              t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by ring
    have hterm2 : (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * (4 : ℝ) ^ (2 * k) ≤
        (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
      have ht3 : 1 ≤ t₀ ^ 3 := by nlinarith
      calc (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * (4 : ℝ) ^ (2 * k)
          = (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * 1 * (4 : ℝ) ^ (2 * k) := by ring
        _ ≤ (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by
            gcongr
    have hC9_ge : (3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * pLaplaceMoserC4 p) /
        pLaplaceMoserC3 p α₀ ≤ pLaplaceMoserC9 n p α₀ := le_max_right 1 _
    calc (pLaplaceMoserC5 n p α₀ / pLaplaceMoserC3 p α₀) * tk * t₀ ^ 2 +
          (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * (4 : ℝ) ^ (2 * k)
        ≤ (3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) / pLaplaceMoserC3 p α₀) *
            t₀ ^ 3 * (4 : ℝ) ^ (2 * k) +
          (256 * pLaplaceMoserC4 p / pLaplaceMoserC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) :=
          add_le_add hterm1 hterm2
      _ = ((3 * pLaplaceMoserC5 n p α₀ * (α₀ + p / 2 + 1) + 256 * pLaplaceMoserC4 p) /
            pLaplaceMoserC3 p α₀) * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by ring
      _ ≤ pLaplaceMoserC9 n p α₀ * t₀ ^ 3 * (4 : ℝ) ^ (2 * k) := by gcongr
  have hmid : I_next ^ ((ν - 2) / ν) ≤
      (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) *
        (4 : ℝ) ^ (2 * k) * I_curr := by
    refine hscaled.trans ?_
    calc tk / pLaplaceMoserC3 p α₀ * Real.exp t₀ * V ^ (-(2 / ν)) * R ^ 2 *
          ((pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2 +
            pLaplaceMoserC4 p / tk * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2)) * I_curr)
        = Real.exp t₀ * V ^ (-(2 / ν)) *
          ((tk / pLaplaceMoserC3 p α₀) * R ^ 2 *
            (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2 +
              (pLaplaceMoserC4 p / tk) * (256 * (4 : ℝ) ^ (2 * k) / R ^ 2))) * I_curr := by ring
      _ ≤ Real.exp t₀ * V ^ (-(2 / ν)) *
          (pLaplaceMoserC9 n p α₀ * t₀ ^ 3 * (4 : ℝ) ^ (2 * k)) * I_curr := by gcongr
      _ = (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) *
            (4 : ℝ) ^ (2 * k) * I_curr := by ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hI_next _) hmid (by positivity : 0 ≤ 1 / βk)
  have hexp_lhs : ((ν - 2) / ν) * (1 / βk) = 1 / (s * βk) := by
    dsimp only [s]; field_simp [hν_pos.ne', hν2_pos.ne', hβk_pos.ne']
  have hfour_pow : ((4 : ℝ) ^ (2 * k)) ^ (1 / βk) = (4 : ℝ) ^ ((2 * (k : ℝ)) / βk) := by
    rw [← Real.rpow_natCast (4 : ℝ) (2 * k), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div]
  rw [← Real.rpow_mul hI_next, hexp_lhs,
    Real.mul_rpow (by positivity) hI_curr,
    Real.mul_rpow (by positivity) (by positivity), hfour_pow] at hroot
  exact hroot

private lemma moser_iterate_product_bound {n : ℕ} {p α₀ β C₁ κ R V : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hR : 0 < R) (hV : 0 < V)
    {I : ℕ → ℝ}
    (hI_zero :
      let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
      let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
      I 0 ^ (1 / γ) ≤ pLaplaceMoserC8 n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2))
    (hI_step : ∀ k : ℕ,
      let ν : ℝ := (saloffCosteDim n : ℝ)
      let s : ℝ := ν / (ν - 2)
      let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
      let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
      let βk : ℝ := s ^ k * γ
      I (k + 1) ^ (1 / (s * βk)) ≤
        (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / βk) *
          (4 : ℝ) ^ ((2 * (k : ℝ)) / βk) * I k ^ (1 / βk))
    (k : ℕ) :
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let s : ℝ := ν / (ν - 2)
    let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
    let βk : ℝ := s ^ k * γ
    I k ^ (1 / βk) ≤
      pLaplaceMoserC11 n p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2 * V ^ (1 / βk) := by
  intro ν s γ βk; set t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
  set A : ℝ := pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))
  set S₁ : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, (s ^ j * γ)⁻¹
  set S₂ : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, (2 * (j : ℝ)) / (s ^ j * γ)
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hs_pos : 0 < s := div_pos hν_pos hν2_pos
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht₀_pos : 0 < t₀ := by linarith
  have hγ_gt2 : 2 < γ := two_lt_pLaplaceMoserGamma hn hp hα₀ hR.le
  have hγ_pos : 0 < γ := zero_lt_two.trans hγ_gt2
  have hC₉_ge1 := one_le_pLaplaceMoserC9 n p α₀; have hC₉_pos := pLaplaceMoserC9_pos n p α₀
  have hA_pos : 0 < A := by positivity
  have hind : ∀ m : ℕ,
      I m ^ (1 / (s ^ m * γ)) ≤ A ^ S₁ m * (4 : ℝ) ^ S₂ m * I 0 ^ (1 / γ) := by
    intro m
    induction m with
    | zero => simp [S₁, S₂]
    | succ m ih =>
      have hstep := hI_step m
      dsimp only [ν, s, t₀, γ] at hstep ⊢
      have hpow_eq : s ^ (m + 1) * γ = s * (s ^ m * γ) := by rw [pow_succ']; ring
      rw [hpow_eq]
      calc I (m + 1) ^ (1 / (s * (s ^ m * γ)))
          ≤ A ^ (1 / (s ^ m * γ)) * (4 : ℝ) ^ ((2 * (m : ℝ)) / (s ^ m * γ)) *
              I m ^ (1 / (s ^ m * γ)) := hstep
        _ ≤ A ^ (1 / (s ^ m * γ)) * (4 : ℝ) ^ ((2 * (m : ℝ)) / (s ^ m * γ)) *
              (A ^ S₁ m * (4 : ℝ) ^ S₂ m * I 0 ^ (1 / γ)) := by gcongr
        _ = (A ^ S₁ m * A ^ (1 / (s ^ m * γ))) *
              ((4 : ℝ) ^ S₂ m * (4 : ℝ) ^ ((2 * (m : ℝ)) / (s ^ m * γ))) *
              I 0 ^ (1 / γ) := by ring
        _ = A ^ S₁ (m + 1) * (4 : ℝ) ^ S₂ (m + 1) * I 0 ^ (1 / γ) := by
            rw [← Real.rpow_add hA_pos, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
            simp only [S₁, S₂, Finset.sum_range_succ, one_div]
  have hS₁_eq : S₁ k = (ν / (2 * γ)) * (1 - (s ^ k)⁻¹) := moser_sum_inv_eq hν hγ_pos k
  have hS₁_nn : 0 ≤ S₁ k := Finset.sum_nonneg fun j _ ↦ by positivity
  have hS₁_le_half : S₁ k ≤ ν / (2 * γ) := by
    rw [hS₁_eq]
    have hsk_pos : 0 ≤ (s ^ k)⁻¹ := by positivity
    nlinarith [div_pos hν_pos (mul_pos two_pos hγ_pos)]
  have hS₁_le : S₁ k ≤ ν / 4 := by
    refine hS₁_le_half.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hS₂_le_half : S₂ k ≤ ν ^ 2 / (2 * γ) := moser_sum_two_mul_index_le hν hγ_pos k
  have hS₂_le : S₂ k ≤ ν ^ 2 / 4 := by
    refine hS₂_le_half.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hV_exp : -(2 / ν) * S₁ k + 1 / γ = 1 / βk := by
    rw [hS₁_eq]; dsimp only [βk]; field_simp [hν_pos.ne', hγ_pos.ne', (pow_pos hs_pos k).ne']; ring
  have hA_split : A ^ S₁ k =
      pLaplaceMoserC9 n p α₀ ^ S₁ k * Real.exp (t₀ * S₁ k) *
        (t₀ ^ (3 : ℕ)) ^ S₁ k * V ^ (-(2 / ν) * S₁ k) := by
    dsimp only [A]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.exp_mul, ← Real.rpow_mul hV.le]
  have hC₉_bound : pLaplaceMoserC9 n p α₀ ^ S₁ k ≤ pLaplaceMoserC9 n p α₀ ^ (ν / 4) :=
    Real.rpow_le_rpow_of_exponent_le hC₉_ge1 hS₁_le
  have ht₀_lt_γ : t₀ ≤ γ := by
    dsimp only [γ]; rw [pLaplaceMoserGamma_def]
    have hs_ge1 : 1 ≤ s := (one_le_div hν2_pos).mpr (by linarith)
    nlinarith
  have ht₀S₁_le : t₀ * S₁ k ≤ ν / 2 := by
    calc t₀ * S₁ k ≤ t₀ * (ν / (2 * γ)) := mul_le_mul_of_nonneg_left hS₁_le_half ht₀_pos.le
      _ = (t₀ / γ) * (ν / 2) := by ring
      _ ≤ 1 * (ν / 2) :=
          mul_le_mul_of_nonneg_right ((div_le_one hγ_pos).mpr ht₀_lt_γ) (by positivity)
      _ = ν / 2 := one_mul _
  have hexp_bound : Real.exp (t₀ * S₁ k) ≤ Real.exp (ν / 2) := Real.exp_le_exp.mpr ht₀S₁_le
  have ht₀3_bound : (t₀ ^ (3 : ℕ)) ^ S₁ k ≤ Real.exp (3 * ν / 2) := by
    have hpow_eq : (t₀ ^ (3 : ℕ)) ^ S₁ k = (t₀ ^ (3 / t₀)) ^ (t₀ * S₁ k) := by
      rw [← Real.rpow_natCast t₀ 3, ← Real.rpow_mul ht₀_pos.le, ← Real.rpow_mul ht₀_pos.le,
        Nat.cast_ofNat]
      congr 1; field_simp [ht₀_pos.ne']
    rw [hpow_eq]
    calc (t₀ ^ (3 / t₀)) ^ (t₀ * S₁ k)
        ≤ (Real.exp 3) ^ (t₀ * S₁ k) :=
          Real.rpow_le_rpow (by positivity) (rpow_three_div_le_exp_three (by linarith))
            (mul_nonneg ht₀_pos.le hS₁_nn)
      _ = Real.exp (3 * (t₀ * S₁ k)) := (Real.exp_mul 3 _).symm
      _ ≤ Real.exp (3 * (ν / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (3 * ν / 2) := by ring_nf
  have hfour_bound : (4 : ℝ) ^ S₂ k ≤ (4 : ℝ) ^ (ν ^ 2 / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hS₂_le
  have hC10_bound : pLaplaceMoserC9 n p α₀ ^ S₁ k * Real.exp (t₀ * S₁ k) *
      (t₀ ^ (3 : ℕ)) ^ S₁ k * (4 : ℝ) ^ S₂ k ≤ pLaplaceMoserC10 n p α₀ := by
    rw [pLaplaceMoserC10_def]
    calc pLaplaceMoserC9 n p α₀ ^ S₁ k * Real.exp (t₀ * S₁ k) *
          (t₀ ^ (3 : ℕ)) ^ S₁ k * (4 : ℝ) ^ S₂ k
        ≤ pLaplaceMoserC9 n p α₀ ^ (ν / 4) * Real.exp (ν / 2) *
            Real.exp (3 * ν / 2) * (4 : ℝ) ^ (ν ^ 2 / 4) := by gcongr
      _ = pLaplaceMoserC9 n p α₀ ^ (ν / 4) * (Real.exp (ν / 2) * Real.exp (3 * ν / 2)) *
            (4 : ℝ) ^ (ν ^ 2 / 4) := by ring
      _ = pLaplaceMoserC9 n p α₀ ^ (ν / 4) * Real.exp (2 * ν) * (4 : ℝ) ^ (ν ^ 2 / 4) := by
          rw [← Real.exp_add, show ν / 2 + 3 * ν / 2 = 2 * ν by ring]
  have hV_comb : V ^ (-(2 / ν) * S₁ k) * V ^ (1 / γ) = V ^ (1 / βk) := by
    rw [← Real.rpow_add hV, hV_exp]
  have ht₀_ratio : t₀ ^ 2 / R ^ 2 =
      pLaplaceMoserBaseCoeff n p β C₁ ^ 2 * ((1 + Real.sqrt κ * R) / R) ^ 2 := by
    dsimp only [t₀]; rw [pLaplaceMoserBaseExp_def]; ring
  have hC8_nn : 0 ≤ pLaplaceMoserC8 n p α₀ β := (pLaplaceMoserC8_pos hn hp hα₀ hβ).le
  calc I k ^ (1 / βk)
      ≤ A ^ S₁ k * (4 : ℝ) ^ S₂ k * I 0 ^ (1 / γ) := hind k
    _ ≤ A ^ S₁ k * (4 : ℝ) ^ S₂ k *
          (pLaplaceMoserC8 n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2)) := by gcongr
    _ = (pLaplaceMoserC9 n p α₀ ^ S₁ k * Real.exp (t₀ * S₁ k) *
          (t₀ ^ (3 : ℕ)) ^ S₁ k * (4 : ℝ) ^ S₂ k) *
          pLaplaceMoserC8 n p α₀ β * (t₀ ^ 2 / R ^ 2) *
          (V ^ (-(2 / ν) * S₁ k) * V ^ (1 / γ)) := by rw [hA_split]; ring
    _ ≤ pLaplaceMoserC10 n p α₀ * pLaplaceMoserC8 n p α₀ β *
          (t₀ ^ 2 / R ^ 2) * V ^ (1 / βk) := by rw [hV_comb]; gcongr
    _ = pLaplaceMoserC11 n p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2 * V ^ (1 / βk) := by
        rw [pLaplaceMoserC11_def, ht₀_ratio]; ring

private lemma pointwise_le_of_lp_ball_bounds {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {o : M} {R : ℝ} {f : M → ℝ}
    (hf_cont : ContinuousOn f (ball o R)) (hf_nn : ∀ x, 0 ≤ f x)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k) (hβ_top : Tendsto β atTop atTop)
    {r : ℕ → ℝ} (hr_ge : ∀ k, R / 2 ≤ r k) (hr_lt : ∀ k, r k < R)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hV_pos : 0 < μ.real (ball o R))
    (hbound : ∀ k, (∫ x in ball o (r k), f x ^ β k ∂μ) ^ (1 / β k) ≤
      B * μ.real (ball o R) ^ (1 / β k))
    {x₀ : M} (hx₀ : x₀ ∈ ball o (R / 2)) :
    f x₀ ≤ B := by
  by_contra hlt; push Not at hlt; set c : ℝ := (B + f x₀) / 2
  have hc_gt : B < c := by dsimp only [c]; linarith
  have hc_lt : c < f x₀ := by dsimp only [c]; linarith
  have hc_pos : 0 < c := lt_of_le_of_lt hB_nn hc_gt
  have hR_pos : 0 < R := by linarith [mem_ball.mp hx₀, dist_nonneg (x := x₀) (y := o)]
  have hcont_at : ContinuousAt f x₀ :=
    hf_cont.continuousAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx₀))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_at.eventually (lt_mem_nhds hc_lt)).and (isOpen_ball.mem_nhds hx₀))
  have hBδ_sub : ball x₀ δ ⊆ ball o (R / 2) := fun x hx ↦ (hδ_prop (mem_ball.mp hx)).2
  have hμδ_lt : μ (ball x₀ δ) < ⊤ := measure_ball_lt_top
  set v₀ : ℝ := μ.real (ball x₀ δ)
  have hv₀_pos : 0 < v₀ := ENNReal.toReal_pos (Metric.measure_ball_pos μ x₀ hδ_pos).ne' hμδ_lt.ne
  have hsub_rk : ∀ k, ball x₀ δ ⊆ ball o (r k) := fun k ↦ hBδ_sub.trans (ball_subset_ball (hr_ge k))
  have hstep : ∀ k, c * v₀ ^ (1 / β k) ≤ B * μ.real (ball o R) ^ (1 / β k) := fun k ↦ by
    have hInt_rk : IntegrableOn (fun x ↦ f x ^ β k) (ball o (r k)) μ :=
      (((hf_cont.mono (closedBall_subset_ball (hr_lt k))).rpow_const
        fun _ _ ↦ Or.inr (hβ_pos k).le).integrableOn_compact
        (isCompact_closedBall o (r k))).mono_set ball_subset_closedBall
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hμδ_lt.ne))
      (hInt_rk.mono_set (hsub_rk k)) isOpen_ball.measurableSet fun x hx ↦
        Real.rpow_le_rpow hc_pos.le (hδ_prop (mem_ball.mp hx)).1.le (hβ_pos k).le
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 : v₀ * c ^ β k ≤ ∫ x in ball o (r k), f x ^ β k ∂μ :=
      h1.trans (setIntegral_mono_set hInt_rk
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nn x) _) (Eventually.of_forall (hsub_rk k)))
    have h3 := Real.rpow_le_rpow (by positivity) h2 (div_nonneg zero_le_one (hβ_pos k).le)
    rw [Real.mul_rpow hv₀_pos.le (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_mul hc_pos.le,
      mul_one_div_cancel (hβ_pos k).ne', Real.rpow_one, mul_comm] at h3
    exact h3.trans (hbound k)
  have hle : c ≤ B := le_of_tendsto_of_tendsto'
    (by simpa only [mul_one] using (rpow_inv_tendsto_one hv₀_pos hβ_top).const_mul c)
    (by simpa only [mul_one] using (rpow_inv_tendsto_one hV_pos hβ_top).const_mul B) hstep
  linarith

end MoserHelpers

/-! ### 3. Local `L^∞` half-ball gradient estimates -/

section MoserBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_M : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiem_M : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

private lemma pLaplace_moser_step_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    (k : ℕ) :
    let n := Module.finrank ℝ E; let ν : ℝ := (saloffCosteDim n : ℝ); let s : ℝ := ν / (ν - 2)
    let μ := TauCeti.riemannianVolume I M; let V := μ.real (ball o R)
    let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
    let γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let r : ℕ → ℝ := fun j ↦ R / 2 + R / (4 : ℝ) ^ (j + 1); let βk : ℝ := s ^ k * γ
    (∫ y in ball o (r (k + 1)), f y ^ (s * βk) ∂μ) ^ (1 / (s * βk)) ≤
      (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / βk) *
        (4 : ℝ) ^ ((2 * (k : ℝ)) / βk) * (∫ y in ball o (r k), f y ^ βk ∂μ) ^ (1 / βk) := by
  intro n ν s μ V t₀ γ f r βk; have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hν_pos : 0 < ν := by linarith
  have hν2_pos : 0 < ν - 2 := by linarith
  have hs_gt1 : 1 < s := (one_lt_div hν2_pos).mpr (by linarith)
  have hγ_pos : 0 < γ := pLaplaceMoserGamma_pos hn hp hα₀ hR.le
  have hβk_pos : 0 < βk := mul_pos (pow_pos (zero_lt_one.trans hs_gt1) k) hγ_pos
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  have hr_lt : ∀ j, r j < R := fun j ↦ by
    dsimp only [r]
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos j)
    linarith [div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 4) h4]
  have hr_step : r (k + 1) < r k := by dsimp only [r]; gcongr <;> norm_num
  set tk : ℝ := βk - (α₀ + p / 2 - 1)
  have hγ_ge : α₀ + p / 2 + t₀ - 1 ≤ γ := by
    dsimp only [γ]; rw [pLaplaceMoserGamma_def]; exact le_mul_of_one_le_left (by linarith) hs_gt1.le
  have hβk_ge : γ ≤ βk := le_mul_of_one_le_left hγ_pos.le (one_le_pow₀ hs_gt1.le)
  have htk_ge : t₀ ≤ tk := by dsimp only [tk]; linarith
  have htk_pos : 0 < tk := by linarith
  obtain ⟨ηk, hηk_smooth, -, hηk_01, hηk_one, hηk_supp_rk, hηk_grad⟩ :=
    exists_smooth_radial_bump_ball (I := I) o (r₁ := r (k + 1)) (r₂ := r k) hr_step
  have hηk_cd : ContMDiff I 𝓘(ℝ) 1 ηk := hηk_smooth.of_le (by simp)
  have hηk_nn : ∀ y, 0 ≤ ηk y := fun y ↦ (hηk_01 y).1
  have hηk_supp : tsupport ηk ⊆ ball o R := hηk_supp_rk.trans (ball_subset_ball (hr_lt k).le)
  have hKη_compact : IsCompact (tsupport ηk) :=
    (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport (f := ηk))
      (hηk_supp.trans ball_subset_closedBall)
  have hvanish_η : ∀ y ∉ tsupport ηk, ηk y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hvanish_gη : ∀ y ∉ tsupport ηk, ‖mgradient I ηk y‖ = 0 := fun y hy ↦ by
    rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hy).mvfderiv_eq.trans
      mvfderiv_zero), norm_zero]
  have hcacc := pLaplace_caccioppoli_saloffCoste_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt
    hηk_cd hηk_nn hηk_supp htk_ge
  dsimp only at hcacc
  have hexp_beta : α₀ + p / 2 + tk - 1 = βk := by dsimp only [tk]; ring
  have hexp_next : ((α₀ + tk - 1) / 2 + p / 4) * (2 * ν / (ν - 2)) = s * βk := by
    dsimp only [tk, s]; field_simp [hν2_pos.ne']; ring
  have hdrop_nn : 0 ≤ β * ∫ y in ball o R, f y ^ (α₀ + p / 2 + tk) * ηk y ^ 2 ∂μ :=
    mul_nonneg hβ.le (setIntegral_nonneg isOpen_ball.measurableSet fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (sq_nonneg _))
  have hgrad_sq : ∀ y, ‖mgradient I ηk y‖ ^ 2 ≤ 256 * (4 : ℝ) ^ (2 * k) / R ^ 2 := fun y ↦ by
    have hgap : r k - r (k + 1) = 3 * R / (4 : ℝ) ^ (k + 2) := by
      dsimp only [r]; rw [pow_succ]; field_simp [(by positivity : (4 : ℝ) ^ (k + 1) ≠ 0)]; ring
    have hg1 : ‖mgradient I ηk y‖ ≤ 16 * (4 : ℝ) ^ k / R := by
      calc ‖mgradient I ηk y‖ ≤ 2 / (r k - r (k + 1)) := hηk_grad y
        _ = 2 * (4 : ℝ) ^ (k + 2) / (3 * R) := by rw [hgap, div_div_eq_mul_div]
        _ = (32 / 3) * (4 : ℝ) ^ k / R := by rw [pow_succ, pow_succ]; ring
        _ ≤ 16 * (4 : ℝ) ^ k / R := by gcongr; norm_num
    have h4sq : ((4 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc ‖mgradient I ηk y‖ ^ 2
        ≤ (16 * (4 : ℝ) ^ k / R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg1 2
      _ = 256 * (4 : ℝ) ^ (2 * k) / R ^ 2 := by rw [div_pow, mul_pow, h4sq]; norm_num
  have hI_curr_int : IntegrableOn (fun y ↦ f y ^ βk) (ball o (r k)) μ :=
    (((hf_cont.mono (closedBall_subset_ball (hr_lt k))).rpow_const
      fun _ _ ↦ Or.inr hβk_pos.le).integrableOn_compact
      (isCompact_closedBall o (r k))).mono_set ball_subset_closedBall
  have hη_int_le : ∫ y in ball o R, f y ^ βk * ηk y ^ 2 ∂μ ≤ ∫ y in ball o (r k), f y ^ βk ∂μ := by
    have hInt1 := integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hηk_supp
      hμ_ball_lt ((hf_cont.rpow_const fun _ _ ↦ Or.inr hβk_pos.le).mul
        (hηk_cd.continuous.continuousOn.pow 2)) fun y hy ↦ by simp [hvanish_η y hy.2]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet
      (ball_subset_ball (hr_lt k).le)
      (ae_of_all _ fun y hy ↦ by simp [hvanish_η y fun hmem ↦ hy.2 (hηk_supp_rk hmem)])]
    exact setIntegral_mono_on (hInt1.mono_set (ball_subset_ball (hr_lt k).le)) hI_curr_int
      isOpen_ball.measurableSet fun y _ ↦ by
        have h2 : ηk y ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (hηk_nn y) (hηk_01 y).2 2; linarith
        exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (sq_nonneg _) _)).trans (mul_one _).le
  have hgη_int_le : ∫ y in ball o R, f y ^ βk * ‖mgradient I ηk y‖ ^ 2 ∂μ ≤
      (256 * (4 : ℝ) ^ (2 * k) / R ^ 2) * ∫ y in ball o (r k), f y ^ βk ∂μ := by
    have hInt2 := integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hηk_supp
      hμ_ball_lt ((hf_cont.rpow_const fun _ _ ↦ Or.inr hβk_pos.le).mul
        ((continuous_norm_mgradient hηk_cd).continuousOn.pow 2)) fun y hy ↦ by
          simp [hvanish_gη y hy.2]
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero isOpen_ball.nullMeasurableSet
      (ball_subset_ball (hr_lt k).le)
      (ae_of_all _ fun y hy ↦ by simp [hvanish_gη y fun hmem ↦ hy.2 (hηk_supp_rk hmem)]),
      ← integral_const_mul]
    exact setIntegral_mono_on (hInt2.mono_set (ball_subset_ball (hr_lt k).le))
      (hI_curr_int.const_mul _) isOpen_ball.measurableSet fun y _ ↦
        (mul_le_mul_of_nonneg_left (hgrad_sq y) (Real.rpow_nonneg (sq_nonneg _) _)).trans_eq
          (mul_comm _ _)
  have hI_next_le : ∫ y in ball o (r (k + 1)), f y ^ (s * βk) ∂μ ≤
      ∫ y in ball o R, (f y ^ ((α₀ + tk - 1) / 2 + p / 4) * ηk y) ^ (2 * ν / (ν - 2)) ∂μ := by
    have hpt_eq : Set.EqOn (fun y ↦ f y ^ (s * βk))
        (fun y ↦ (f y ^ ((α₀ + tk - 1) / 2 + p / 4) * ηk y) ^ (2 * ν / (ν - 2)))
        (ball o (r (k + 1))) := fun y hy ↦ by
      dsimp only
      rw [hηk_one y (ball_subset_closedBall hy), mul_one, ← Real.rpow_mul (sq_nonneg _), hexp_next]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt_eq]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun y ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hηk_nn y)) _)
      (Eventually.of_forall (ball_subset_ball (hr_lt (k + 1)).le))
    exact integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hηk_supp hμ_ball_lt
      (((hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
        hηk_cd.continuous.continuousOn).rpow_const
          fun _ _ ↦ Or.inr (div_nonneg (by positivity) hν2_pos.le)) fun y hy ↦ by
        rw [hvanish_η y hy.2, mul_zero, Real.zero_rpow (div_pos (by positivity) hν2_pos).ne']
  have hI_curr_nn : 0 ≤ ∫ y in ball o (r k), f y ^ βk ∂μ :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hI_next_nn : 0 ≤ ∫ y in ball o (r (k + 1)), f y ^ (s * βk) ∂μ :=
    setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ Real.rpow_nonneg (sq_nonneg _) _
  have hC₃ := pLaplaceMoserC3_pos hp hα₀; have hC₄ := pLaplaceMoserC4_pos hp
  have hC₅ := pLaplaceMoserC5_pos hn hp hα₀
  have h1 := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hI_next_nn hI_next_le (div_nonneg hν2_pos.le hν_pos.le))
    (by positivity : 0 ≤ (pLaplaceMoserC3 p α₀ / tk) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))
  have ha := mul_le_mul_of_nonneg_left hη_int_le
    (by positivity : 0 ≤ pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2)
  have hb := mul_le_mul_of_nonneg_left hgη_int_le (by positivity : 0 ≤ pLaplaceMoserC4 p / tk)
  rw [hexp_beta] at hcacc
  exact moser_step_algebra hn hp hα₀ hR hV_pos hI_curr_nn hI_next_nn k (by linarith)

/-- **Nash–Moser local `L^∞` gradient estimate on half-balls.**
On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ -(n - 1) κ g`
(`0 ≤ κ`), let `1 < p`, `3 / 2 ≤ α₀`, `0 < β`, `C₁ : ℝ`, `o : M`, and `0 < R`, and suppose `w` is
`C¹` on `B(o, R)` such that at every `x ∈ B(o, R)` with `0 < ‖∇w(x)‖²`, `w` is `C³` at `x`,
`f = ‖∇w‖²` is `C²` at `x`, and
`β * f(x)² - (n - 1) * κ * f(x) - (C₁ / 2) * ‖∇f(x)‖ * f(x)^(1 / 2) ≤`
`f(x)^(2 - α₀ - p / 2) / (2 * α₀) * ℒ_w(f ^ α₀)(x)`.
Then for every `x ∈ B(o, R / 2)`,
`‖∇w(x)‖² ≤ pLaplaceMoserC11 n p α₀ β C₁ * ((1 + √κ · R) / R)²`. -/
theorem pLaplace_moser_gradient_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    {x : M} (hx : x ∈ ball o (R / 2)) :
    ‖mgradient I w x‖ ^ 2 ≤
      pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2 := by
  have : ProperSpace M := properSpace_of_completeSpace I
  set n := Module.finrank ℝ E; set ν : ℝ := (saloffCosteDim n : ℝ)
  set μ := TauCeti.riemannianVolume I M; set V := μ.real (ball o R)
  set t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
  set γ : ℝ := pLaplaceMoserGamma n p α₀ β C₁ κ R
  set s : ℝ := ν / (ν - 2); set f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
  set r : ℕ → ℝ := fun k ↦ R / 2 + R / (4 : ℝ) ^ (k + 1)
  set βseq : ℕ → ℝ := fun k ↦ s ^ k * γ
  set Iseq : ℕ → ℝ := fun k ↦ ∫ y in ball o (r k), f y ^ βseq k ∂μ
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have hs_gt1 : 1 < s := (one_lt_div (by linarith)).mpr (by linarith)
  have hγ_pos : 0 < γ := pLaplaceMoserGamma_pos hn hp hα₀ hR.le
  have hβ_pos : ∀ k, 0 < βseq k := fun k ↦ mul_pos (pow_pos (zero_lt_one.trans hs_gt1) k) hγ_pos
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' measure_ball_lt_top.ne
  have hr_ge : ∀ k, R / 2 ≤ r k := fun k ↦ by
    dsimp only [r]; linarith [show 0 < R / (4 : ℝ) ^ (k + 1) by positivity]
  have hr_lt : ∀ k, r k < R := fun k ↦ by
    dsimp only [r]
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos k)
    linarith [div_le_div_of_nonneg_left hR.le (by norm_num : (0 : ℝ) < 4) h4]
  have hI_zero : Iseq 0 ^ (1 / γ) ≤ pLaplaceMoserC8 n p α₀ β * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
    have hlp := pLaplace_lp_gradient_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt
    dsimp only at hlp
    simpa only [Iseq, show r 0 = 3 * R / 4 by dsimp only [r]; ring,
      show βseq 0 = γ by simp [βseq]] using hlp
  have hI_step : ∀ k : ℕ, Iseq (k + 1) ^ (1 / (s * βseq k)) ≤
      (pLaplaceMoserC9 n p α₀ * Real.exp t₀ * t₀ ^ 3 * V ^ (-(2 / ν))) ^ (1 / βseq k) *
        (4 : ℝ) ^ ((2 * (k : ℝ)) / βseq k) * Iseq k ^ (1 / βseq k) := fun k ↦ by
    have h := pLaplace_moser_step_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt k
    dsimp only at h
    simpa only [Iseq, show βseq (k + 1) = s * βseq k by dsimp only [βseq]; rw [pow_succ']; ring]
      using h
  exact pointwise_le_of_lp_ball_bounds hf_cont (fun _ ↦ sq_nonneg _) hβ_pos
    ((tendsto_pow_atTop_atTop_of_one_lt hs_gt1).atTop_mul_const hγ_pos) hr_ge hr_lt
    (mul_nonneg (pLaplaceMoserC11_pos hn hp hα₀ hβ).le (sq_nonneg _)) hV_pos
    (moser_iterate_product_bound hn hp hα₀ hβ hR hV_pos hI_zero hI_step) hx

/-- **Supremum form of the Nash–Moser local gradient estimate on half-balls.**
Under the hypotheses of `pLaplace_moser_gradient_ball`, the image of `‖∇w‖²` on `B(o, R / 2)` is
bounded above and its supremum is at most
`pLaplaceMoserC11 n p α₀ β C₁ * ((1 + √κ · R) / R)²`. -/
theorem pLaplace_moser_sSup_gradient_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    BddAbove ((fun y ↦ ‖mgradient I w y‖ ^ 2) '' ball o (R / 2)) ∧
      sSup ((fun y ↦ ‖mgradient I w y‖ ^ 2) '' ball o (R / 2)) ≤
        pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2 := by
  set B : ℝ := pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2
  have hpt_bd : ∀ x ∈ ball o (R / 2), ‖mgradient I w x‖ ^ 2 ≤ B :=
    fun x hx ↦ pLaplace_moser_gradient_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt hx
  refine ⟨⟨B, ?_⟩, csSup_le ⟨_, o, mem_ball_self (half_pos hR), rfl⟩ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hpt_bd y hy
  · rintro _ ⟨y, hy, rfl⟩; exact hpt_bd y hy

/-- **`L^∞` seminorm form of the Nash–Moser local gradient estimate on half-balls.**
Under the hypotheses of `pLaplace_moser_gradient_ball`, the essential supremum `eLpNorm · ⊤` of
`y ↦ ‖∇w(y)‖²` on `B(o, R / 2)` with respect to the Riemannian volume measure is bounded by
`ENNReal.ofReal (pLaplaceMoserC11 n p α₀ β C₁ * ((1 + √κ · R) / R)²)`. -/
theorem pLaplace_moser_eLpNorm_top_gradient_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    eLpNorm (fun y ↦ ‖mgradient I w y‖ ^ 2) ⊤
        ((TauCeti.riemannianVolume I M).restrict (ball o (R / 2))) ≤
      ENNReal.ofReal
        (pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * ((1 + Real.sqrt κ * R) / R) ^ 2) := by
  have haes : AEStronglyMeasurable (fun y ↦ ‖mgradient I w y‖ ^ 2)
      ((TauCeti.riemannianVolume I M).restrict (ball o (R / 2))) :=
    ((continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁).mono
      (ball_subset_ball (by linarith))).aestronglyMeasurable isOpen_ball.measurableSet
  rw [eLpNorm_exponent_top haes]
  refine eLpNormEssSup_le_of_ae_bound (ae_restrict_of_forall_mem isOpen_ball.measurableSet
    fun y hy ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pLaplace_moser_gradient_ball hn hp hα₀ hβ hκ hR hRic o hw₁ hpt hy

/-! ### 4. Global gradient estimate and Ricci-nonnegative Liouville rigidity -/

/-- **Global Nash–Moser gradient estimate on complete Riemannian manifolds.**
On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with `Ric ≥ -(n - 1) κ g`
(`0 ≤ κ`), if `w : M → ℝ` is globally `C¹` and satisfies the normalized divergence-form
`p`-Bochner differential inequality at every point `x : M` where `0 < ‖∇w(x)‖²`, then
`‖∇w(x)‖² ≤ pLaplaceMoserC11 n p α₀ β C₁ * κ` for every `x : M`. -/
theorem pLaplace_moser_gradient_global
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {w : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ) 1 w)
    (hpt : ∀ x : M, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    (x : M) :
    ‖mgradient I w x‖ ^ 2 ≤ pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * κ := by
  have hbound : ∀ m : ℕ, ‖mgradient I w x‖ ^ 2 ≤
      pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ *
        (1 / ((m : ℝ) + 1) + Real.sqrt κ) ^ 2 := fun m ↦ by
    set R : ℝ := (m : ℝ) + 1
    have hR : 0 < R := by positivity
    have hball := pLaplace_moser_gradient_ball hn hp hα₀ hβ hκ hR hRic x hw₁.contMDiffOn
      (fun y _ hy ↦ hpt y hy) (mem_ball_self (half_pos hR))
    rwa [show (1 + Real.sqrt κ * R) / R = 1 / R + Real.sqrt κ by field_simp [hR.ne']] at hball
  have hlim : Tendsto
      (fun m : ℕ ↦ pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ *
        (1 / ((m : ℝ) + 1) + Real.sqrt κ) ^ 2)
      atTop (𝓝 (pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁ * κ)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) + Real.sqrt κ) atTop
        (𝓝 (0 + Real.sqrt κ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.add tendsto_const_nhds
    have h2 := (h1.pow 2).const_mul (pLaplaceMoserC11 (Module.finrank ℝ E) p α₀ β C₁)
    rwa [zero_add, Real.sq_sqrt hκ] at h2
  exact ge_of_tendsto' hlim hbound

/-- **Ricci-nonnegative Liouville rigidity for linearized `p`-Laplace subsolutions.**
On a complete boundaryless smooth Riemannian `n`-manifold (`2 ≤ n`) with nonnegative Ricci
curvature `Ric ≥ 0`, any global `C¹` solution `w : M → ℝ` of the normalized divergence-form
`p`-Bochner differential inequality (with `κ = 0`) has identically vanishing gradient and is
globally constant on `M`. -/
theorem pLaplace_moser_const_of_nonneg_ricci
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V)
    {w : M → ℝ} (hw₁ : ContMDiff I 𝓘(ℝ) 1 w)
    (hpt : ∀ x : M, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x) :
    (∀ x : M, mgradient I w x = 0) ∧ (∀ x y : M, w x = w y) := by
  have hgrad0 : ∀ x : M, mgradient I w x = 0 := fun x ↦ by
    have hsq := pLaplace_moser_gradient_global hn hp hα₀ hβ le_rfl
      (fun y V ↦ by simpa using hRic y V) hw₁ (fun y hy ↦ by simpa using hpt y hy) x
    rw [mul_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  refine ⟨hgrad0, fun x y ↦ ?_⟩
  have hlip := abs_sub_le_mul_dist_of_norm_mgradient_le hw₁ le_rfl
    (fun z ↦ by rw [hgrad0 z, norm_zero]) x y
  rw [zero_mul] at hlip
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hlip)

end MoserBall

/-! ### 5. Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/- Concrete `[Nontrivial]` non-vacuity witness for `pLaplace_moser_gradient_ball` on
`EuclideanSpace ℝ (Fin 2)` at the sharp endpoint `α₀ = 3 / 2` with `p = 2`, `β = 1 / 2`, `C₁ = 0`,
`κ = 0`, `o = 0`, `R = 1`, and quadratic potential `w y = ‖y‖ ^ 2`, which has an interior critical
point `mgradient I₂ w 0 = 0`, a point `x₁ ∈ ball 0 (1 / 2)` with `0 < ‖mgradient I₂ w x₁‖ ^ 2`,
and satisfies `‖mgradient I₂ w x‖ ^ 2 ≤ pLaplaceMoserC11 2 2 (3 / 2) (1 / 2) 0` on
`ball 0 (1 / 2)`. -/
example :
    let _ : IsContinuousRiemannianBundle E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := ∞)
    ∃ (w : E₂ → ℝ) (x₁ : E₂),
      mgradient I₂ w 0 = 0 ∧ x₁ ∈ ball (0 : E₂) (1 / 2) ∧ 0 < ‖mgradient I₂ w x₁‖ ^ 2 ∧
      ∀ x ∈ ball (0 : E₂) (1 / 2),
        ‖mgradient I₂ w x‖ ^ 2 ≤ pLaplaceMoserC11 2 2 (3 / 2) (1 / 2) 0 := by
  intro _; let w : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w := (contDiff_norm_sq ℝ).contMDiff
  have hinner_gw : ∀ (y : E₂) (v : TangentSpace I₂ y),
      inner ℝ (mgradient I₂ w y) v = 2 * inner ℝ y (id (α := E₂) v) := fun y v ↦ by
    have hfd : HasFDerivAt (fun z : E₂ ↦ inner ℝ z z) ((innerSL ℝ y) + (innerSL ℝ y)) y :=
      ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv
        (by ext u; simp [fderivInnerCLM_apply, real_inner_comm])
    rw [inner_mgradient, mvfderiv_eq_fderiv,
      show w = fun z : E₂ ↦ inner ℝ z z from funext fun z ↦ (real_inner_self_eq_norm_sq z).symm,
      hfd.fderiv]
    let vE : E₂ := id (α := E₂) v; change inner ℝ y vE + inner ℝ y vE = 2 * inner ℝ y vE; ring
  have hu_eq : ∀ y : E₂, id (α := E₂) (mgradient I₂ w y) = (2 : ℝ) • y := fun y ↦
    ext_inner_right ℝ fun (z : E₂) ↦ by
      rw [show inner ℝ (id (α := E₂) (mgradient I₂ w y)) z = 2 * inner ℝ y z from hinner_gw y z,
        real_inner_smul_left]
  have hf_eq : ∀ y : E₂, ‖mgradient I₂ w y‖ ^ 2 = 4 * ‖y‖ ^ 2 := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_gw y (mgradient I₂ w y), hu_eq y,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hRic : ∀ (x : E₂) (v : TangentSpace I₂ x),
      -(((Module.finrank ℝ E₂ : ℝ) - 1) * (0 : ℝ)) * ‖v‖ ^ 2 ≤
        (leviCivitaConnection I₂ E₂).ricciTensor x v v := fun x _ ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hΔp_const : pLaplaceBeltrami I₂ 2 w = fun _ : E₂ ↦ (4 : ℝ) := by
    ext y; have hlap : laplaceBeltrami I₂ w y = 4 := by simp [w]; norm_num
    rw [pLaplaceBeltrami_def, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, zero_mul,
      add_zero, one_mul, hlap]
  have hpt : ∀ x ∈ ball (0 : E₂) 1, 0 < ‖mgradient I₂ w x‖ ^ 2 →
      ContMDiffAt I₂ 𝓘(ℝ) 3 w x ∧ ContMDiffAt I₂ 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x ∧
        (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E₂ : ℝ) - 1) * 0 * (‖mgradient I₂ w x‖ ^ 2) -
          (0 / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
            (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I₂ w x‖ ^ 2) ^ (2 - (3 / 2 : ℝ) - 2 / 2) / (2 * (3 / 2 : ℝ)) *
            linearizedPLaplaceDiv I₂ 2 w (fun y ↦ (‖mgradient I₂ w y‖ ^ 2) ^ (3 / 2 : ℝ)) x := by
    intro x hx hfx; have hw3 : ContMDiffAt I₂ 𝓘(ℝ) 3 w x := (hw_smooth.of_le (by simp)).contMDiffAt
    refine ⟨hw3, by
      simp_rw [hf_eq]; exact contMDiffAt_const.mul ((hw_smooth.of_le (by simp)).contMDiffAt), ?_⟩
    have hboch := div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le (I := I₂) (M := E₂)
      (by simp) one_lt_two (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hw3 fun h0 ↦ by simp [h0] at hfx
    dsimp only at hboch; rw [ricciTensor_leviCivitaConnection_model_space x] at hboch
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, LinearMap.zero_apply, hΔp_const,
      mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
      show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hboch
    have hnorm_lt : ‖x‖ < 1 := by simpa using hx
    have hfx_lt : ‖mgradient I₂ w x‖ ^ 2 < 4 := by rw [hf_eq x]; nlinarith [norm_nonneg x]
    set A := normalizedHessianGrad I₂ w x
    have hquad : (8 : ℝ) ≤ (2 * (3 / 2 : ℝ) - 1) * (2 - 1) * A ^ 2 +
        1 / ((2 : ℝ) - 1) * (4 - (2 - 1) * A) ^ 2 := by nlinarith [sq_nonneg (A - 4 / 3)]
    rw [show (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E₂ : ℝ) - 1) * 0 * (‖mgradient I₂ w x‖ ^ 2) -
        (0 / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
          (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 by ring]
    nlinarith [sq_nonneg (‖mgradient I₂ w x‖ ^ 2)]
  let x₁ : E₂ := EuclideanSpace.single 0 (1 / 4 : ℝ)
  have hx₁_sq : ‖x₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [x₁]; norm_num
  have hx₁_norm : ‖x₁‖ = 1 / 4 := by nlinarith [norm_nonneg x₁]
  have hx₁_ball : x₁ ∈ ball (0 : E₂) (1 / 2) := by
    rw [mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hgw0 : mgradient I₂ w 0 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hf_eq 0, norm_zero]; ring))
  refine ⟨w, x₁, hgw0, hx₁_ball, by rw [hf_eq x₁, hx₁_norm]; norm_num, fun x hx ↦ ?_⟩
  have hub := pLaplace_moser_gradient_ball (I := I₂) (M := E₂) (by simp) one_lt_two
    (le_refl (3 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl zero_lt_one hRic 0
    (hw_smooth.of_le (by simp)).contMDiffOn hpt hx
  simpa [finrank_euclideanSpace_fin] using hub

end Witness

end RiemannianGeometry
