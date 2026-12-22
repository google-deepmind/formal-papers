/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceDiv
public import PaperLib.Geometry.Riemannian.SaloffCoste

import PaperLib.Geometry.Riemannian.LinearizedBochner
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Linearized `p`-Laplace Caccioppoli–Saloff-Coste Integral Inequality

This module proves the local weighted Caccioppoli–Saloff-Coste integral inequality on geodesic
balls of complete boundaryless smooth Riemannian `n`-manifolds (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`) for `C¹` functions `w : M → ℝ` whose squared gradient norm `f = ‖∇w‖²` satisfies the
normalized divergence-form `p`-Bochner differential inequality on `{x ∈ B(o, R) | 0 < ‖∇w(x)‖²}`
(`p > 1`, `α₀ ≥ 3 / 2`, `β > 0`, `C₁ : ℝ`). Testing `ℒ_w(f ^ α₀)` against smooth positive-part
truncations `max(f - ε, 0) ^ t * η²` supported inside `{f > ε / 2}`, coupling with Saloff-Coste's
local `L²` Sobolev inequality, and letting `ε → 0⁺` avoids any `W^{2, 2}_{loc}` hypothesis across
`{∇w = 0}`.

## Main declarations

* **Structural constants**: `RiemannianGeometry.pLaplaceEllipticity` (`pLaplaceEllipticity_def`,
  `pLaplaceEllipticity_two`, `pLaplaceEllipticity_of_two_le`, `pLaplaceEllipticity_of_le_two`,
  `pLaplaceEllipticity_pos`, `pLaplaceEllipticity_pos_iff`, `pLaplaceEllipticity_le_one`),
  `RiemannianGeometry.pLaplaceMoserC3` (`pLaplaceMoserC3_def`, `pLaplaceMoserC3_pos`,
  `pLaplaceMoserC3_le_pLaplaceEllipticity`), `RiemannianGeometry.pLaplaceMoserC4`
  (`pLaplaceMoserC4_def`, `pLaplaceMoserC4_two`, `pLaplaceMoserC4_pos`),
  `RiemannianGeometry.pLaplaceMoserC5` (`pLaplaceMoserC5_def`, `pLaplaceMoserC5_pos`),
  `RiemannianGeometry.pLaplaceMoserBaseCoeff` (`pLaplaceMoserBaseCoeff_def`,
  `pLaplaceMoserBaseCoeff_neg_right`, `two_le_pLaplaceMoserBaseCoeff`),
  `RiemannianGeometry.pLaplaceMoserBaseExp` (`pLaplaceMoserBaseExp_def`,
  `pLaplaceMoserBaseExp_zero_kappa`, `pLaplaceMoserBaseExp_zero_radius`,
  `pLaplaceMoserBaseCoeff_le_pLaplaceMoserBaseExp`, `two_le_pLaplaceMoserBaseExp`).
* **Reusable analytic, manifold, and measure helpers**: `RiemannianGeometry.young_rpow_one_sub`,
  `RiemannianGeometry.hasDerivAt_posPartRpow`, `RiemannianGeometry.contDiff_posPartRpow`,
  `RiemannianGeometry.continuousOn_norm_sq_mgradient_of_contMDiffOn`,
  `RiemannianGeometry.integrableOn_of_continuousOn_compact_support`.
* **Main theorem**: `RiemannianGeometry.pLaplace_caccioppoli_saloffCoste_ball`.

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

/-! ### 1. Structural constants for linearized `p`-Laplace Caccioppoli–Moser estimates -/

section Constants

/-- Uniform ellipticity constant `min 1 (p - 1)` of the linearized `p`-Laplace tensor `𝒜_w`. -/
@[expose] def pLaplaceEllipticity (p : ℝ) : ℝ := min 1 (p - 1)

theorem pLaplaceEllipticity_def (p : ℝ) : pLaplaceEllipticity p = min 1 (p - 1) := rfl

@[simp, grind =] theorem pLaplaceEllipticity_two : pLaplaceEllipticity 2 = 1 := by
  rw [pLaplaceEllipticity_def]; norm_num

theorem pLaplaceEllipticity_of_two_le {p : ℝ} (hp : 2 ≤ p) : pLaplaceEllipticity p = 1 := by
  rw [pLaplaceEllipticity_def]; exact min_eq_left (by linarith)

theorem pLaplaceEllipticity_of_le_two {p : ℝ} (hp : p ≤ 2) : pLaplaceEllipticity p = p - 1 := by
  rw [pLaplaceEllipticity_def]; exact min_eq_right (by linarith)

/-- Positivity of `pLaplaceEllipticity p` when `1 < p`. -/
theorem pLaplaceEllipticity_pos {p : ℝ} (hp : 1 < p) : 0 < pLaplaceEllipticity p := by
  rw [pLaplaceEllipticity_def]; exact lt_min zero_lt_one (sub_pos.mpr hp)

@[simp, grind =] theorem pLaplaceEllipticity_pos_iff {p : ℝ} :
    0 < pLaplaceEllipticity p ↔ 1 < p := by
  rw [pLaplaceEllipticity_def, lt_min_iff]
  exact ⟨fun ⟨_, hp⟩ ↦ by linarith, fun hp ↦ ⟨zero_lt_one, sub_pos.mpr hp⟩⟩

/-- Upper bound `pLaplaceEllipticity p ≤ 1` for all `p : ℝ`. -/
theorem pLaplaceEllipticity_le_one (p : ℝ) : pLaplaceEllipticity p ≤ 1 := min_le_left 1 (p - 1)

/-- Structural Sobolev prefactor `4 * pLaplaceEllipticity p / (2 * α₀ + p) ^ 2`. -/
@[expose] def pLaplaceMoserC3 (p α₀ : ℝ) : ℝ := 4 * pLaplaceEllipticity p / (2 * α₀ + p) ^ 2

theorem pLaplaceMoserC3_def (p α₀ : ℝ) :
    pLaplaceMoserC3 p α₀ = 4 * pLaplaceEllipticity p / (2 * α₀ + p) ^ 2 := rfl

/-- Positivity of `pLaplaceMoserC3 p α₀` for `1 < p` and `3 / 2 ≤ α₀`. -/
theorem pLaplaceMoserC3_pos {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) :
    0 < pLaplaceMoserC3 p α₀ := by
  rw [pLaplaceMoserC3_def]; have := pLaplaceEllipticity_pos hp; have : 0 < 2 * α₀ + p := by linarith
  positivity

/-- Upper bound `pLaplaceMoserC3 p α₀ ≤ pLaplaceEllipticity p` for `1 < p` and `3 / 2 ≤ α₀`. -/
theorem pLaplaceMoserC3_le_pLaplaceEllipticity {p α₀ : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) :
    pLaplaceMoserC3 p α₀ ≤ pLaplaceEllipticity p := by
  have := pLaplaceEllipticity_pos hp; have : (4 : ℝ) ≤ (2 * α₀ + p) ^ 2 := by nlinarith
  rw [pLaplaceMoserC3_def, div_le_iff₀ (by positivity)]; nlinarith

/-- Cutoff-gradient constant
`4 * (p + 1) ^ 2 / pLaplaceEllipticity p + 2 * pLaplaceEllipticity p`. -/
@[expose] def pLaplaceMoserC4 (p : ℝ) : ℝ :=
  4 * (p + 1) ^ 2 / pLaplaceEllipticity p + 2 * pLaplaceEllipticity p

theorem pLaplaceMoserC4_def (p : ℝ) :
    pLaplaceMoserC4 p = 4 * (p + 1) ^ 2 / pLaplaceEllipticity p + 2 * pLaplaceEllipticity p := rfl

@[simp, grind =] theorem pLaplaceMoserC4_two : pLaplaceMoserC4 2 = 38 := by
  rw [pLaplaceMoserC4_def, pLaplaceEllipticity_two]; norm_num

/-- Positivity of `pLaplaceMoserC4 p` for `1 < p`. -/
theorem pLaplaceMoserC4_pos {p : ℝ} (hp : 1 < p) : 0 < pLaplaceMoserC4 p := by
  rw [pLaplaceMoserC4_def]; have := pLaplaceEllipticity_pos hp; have : 0 < p + 1 := by linarith
  positivity

/-- Curvature and zero-order Sobolev constant `((n : ℝ) - 1) / 2 + pLaplaceMoserC3 p α₀ / 2`. -/
@[expose] def pLaplaceMoserC5 (n : ℕ) (p α₀ : ℝ) : ℝ :=
  ((n : ℝ) - 1) / 2 + pLaplaceMoserC3 p α₀ / 2

theorem pLaplaceMoserC5_def (n : ℕ) (p α₀ : ℝ) :
    pLaplaceMoserC5 n p α₀ = ((n : ℝ) - 1) / 2 + pLaplaceMoserC3 p α₀ / 2 := rfl

/-- Positivity of `pLaplaceMoserC5 n p α₀` for `2 ≤ n`, `1 < p`, and `3 / 2 ≤ α₀`. -/
theorem pLaplaceMoserC5_pos {n : ℕ} {p α₀ : ℝ} (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) :
    0 < pLaplaceMoserC5 n p α₀ := by
  rw [pLaplaceMoserC5_def]; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [pLaplaceMoserC3_pos hp hα₀]

/-- Dimension-and-parameter base coefficient
`max (saloffCosteExpConst n + 1) (max 2 (C₁ ^ 2 / (pLaplaceEllipticity p * β)))`. -/
@[expose] def pLaplaceMoserBaseCoeff (n : ℕ) (p β C₁ : ℝ) : ℝ :=
  max (saloffCosteExpConst n + 1) (max 2 (C₁ ^ 2 / (pLaplaceEllipticity p * β)))

theorem pLaplaceMoserBaseCoeff_def (n : ℕ) (p β C₁ : ℝ) :
    pLaplaceMoserBaseCoeff n p β C₁ =
      max (saloffCosteExpConst n + 1) (max 2 (C₁ ^ 2 / (pLaplaceEllipticity p * β))) := rfl

@[simp, grind =] theorem pLaplaceMoserBaseCoeff_neg_right (n : ℕ) (p β C₁ : ℝ) :
    pLaplaceMoserBaseCoeff n p β (-C₁) = pLaplaceMoserBaseCoeff n p β C₁ := by
  simp only [pLaplaceMoserBaseCoeff_def, neg_sq]

/-- Lower bound `2 ≤ pLaplaceMoserBaseCoeff n p β C₁` for all parameters. -/
theorem two_le_pLaplaceMoserBaseCoeff (n : ℕ) (p β C₁ : ℝ) :
    2 ≤ pLaplaceMoserBaseCoeff n p β C₁ := (le_max_left 2 _).trans (le_max_right _ _)

/-- Initial Moser truncation exponent
`pLaplaceMoserBaseCoeff n p β C₁ * (1 + Real.sqrt κ * R)`. -/
@[expose] def pLaplaceMoserBaseExp (n : ℕ) (p β C₁ κ R : ℝ) : ℝ :=
  pLaplaceMoserBaseCoeff n p β C₁ * (1 + Real.sqrt κ * R)

theorem pLaplaceMoserBaseExp_def (n : ℕ) (p β C₁ κ R : ℝ) :
    pLaplaceMoserBaseExp n p β C₁ κ R =
      pLaplaceMoserBaseCoeff n p β C₁ * (1 + Real.sqrt κ * R) := rfl

@[simp, grind =] theorem pLaplaceMoserBaseExp_zero_kappa (n : ℕ) (p β C₁ R : ℝ) :
    pLaplaceMoserBaseExp n p β C₁ 0 R = pLaplaceMoserBaseCoeff n p β C₁ := by
  rw [pLaplaceMoserBaseExp_def, Real.sqrt_zero, zero_mul, add_zero, mul_one]

@[simp, grind =] theorem pLaplaceMoserBaseExp_zero_radius (n : ℕ) (p β C₁ κ : ℝ) :
    pLaplaceMoserBaseExp n p β C₁ κ 0 = pLaplaceMoserBaseCoeff n p β C₁ := by
  rw [pLaplaceMoserBaseExp_def, mul_zero, add_zero, mul_one]

/-- Lower bound `pLaplaceMoserBaseCoeff n p β C₁ ≤ pLaplaceMoserBaseExp n p β C₁ κ R` (`0 ≤ R`). -/
theorem pLaplaceMoserBaseCoeff_le_pLaplaceMoserBaseExp {n : ℕ} {p β C₁ κ R : ℝ} (hR : 0 ≤ R) :
    pLaplaceMoserBaseCoeff n p β C₁ ≤ pLaplaceMoserBaseExp n p β C₁ κ R := by
  rw [pLaplaceMoserBaseExp_def]
  exact le_mul_of_one_le_right (zero_le_two.trans (two_le_pLaplaceMoserBaseCoeff n p β C₁))
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg κ) hR))

/-- Lower bound `2 ≤ pLaplaceMoserBaseExp n p β C₁ κ R` for `0 ≤ R`. -/
theorem two_le_pLaplaceMoserBaseExp {n : ℕ} {p β C₁ κ R : ℝ} (hR : 0 ≤ R) :
    2 ≤ pLaplaceMoserBaseExp n p β C₁ κ R :=
  (two_le_pLaplaceMoserBaseCoeff n p β C₁).trans
    (pLaplaceMoserBaseCoeff_le_pLaplaceMoserBaseExp hR)

private theorem pLaplaceT2_coeff_le {p α₀ t : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (ht : 1 ≤ t) :
    (pLaplaceMoserC3 p α₀ / t) * (2 * ((α₀ + t - 1) / 2 + p / 4) ^ 2) ≤
      pLaplaceEllipticity p * t / 2 := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have h2αp : 0 < 2 * α₀ + p := by linarith
  have hq_le : (α₀ + t - 1) / 2 + p / 4 ≤ (2 * α₀ + p) * t / 4 := by
    have hnn : 0 ≤ (2 * α₀ + p - 2) * (t - 1) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith [show (2 * α₀ + p) * t / 4 - ((α₀ + t - 1) / 2 + p / 4) =
      (2 * α₀ + p - 2) * (t - 1) / 4 by ring]
  have hq_sq : ((α₀ + t - 1) / 2 + p / 4) ^ 2 ≤ ((2 * α₀ + p) * t / 4) ^ 2 :=
    sq_le_sq' (by nlinarith) hq_le
  calc (pLaplaceMoserC3 p α₀ / t) * (2 * ((α₀ + t - 1) / 2 + p / 4) ^ 2)
      ≤ (pLaplaceMoserC3 p α₀ / t) * (2 * ((2 * α₀ + p) * t / 4) ^ 2) := by
          have := pLaplaceMoserC3_pos hp hα₀; gcongr
    _ = pLaplaceEllipticity p * t / 2 := by
          rw [pLaplaceMoserC3_def]; field_simp [ht_pos.ne', h2αp.ne']; ring

private theorem pLaplaceMoserC4_coeff_le {p α₀ t : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀)
    (ht : 0 < t) :
    4 * (p + 1) ^ 2 / (pLaplaceEllipticity p * t) + 2 * (pLaplaceMoserC3 p α₀ / t) ≤
      pLaplaceMoserC4 p / t := by
  have hle := pLaplaceMoserC3_le_pLaplaceEllipticity hp hα₀
  have hC₂ := pLaplaceEllipticity_pos hp
  rw [pLaplaceMoserC4_def]
  calc 4 * (p + 1) ^ 2 / (pLaplaceEllipticity p * t) + 2 * (pLaplaceMoserC3 p α₀ / t)
      ≤ 4 * (p + 1) ^ 2 / (pLaplaceEllipticity p * t) + 2 * (pLaplaceEllipticity p / t) := by
        gcongr
    _ = (4 * (p + 1) ^ 2 / pLaplaceEllipticity p + 2 * pLaplaceEllipticity p) / t := by
        field_simp [hC₂.ne', ht.ne']

private theorem pLaplaceMoserC5_coeff_le {n : ℕ} {p α₀ β C₁ κ R t : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hκ : 0 ≤ κ) (hR : 0 < R)
    (ht : pLaplaceMoserBaseExp n p β C₁ κ R ≤ t) :
    2 * ((n : ℝ) - 1) * κ + (pLaplaceMoserC3 p α₀ / t) * R ^ (-2 : ℝ) ≤
      pLaplaceMoserC5 n p α₀ * pLaplaceMoserBaseExp n p β C₁ κ R ^ 2 / R ^ 2 := by
  set t₀ := pLaplaceMoserBaseExp n p β C₁ κ R
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht_ge2 : 2 ≤ t := ht₀_ge2.trans ht
  have hC₃ : 0 < pLaplaceMoserC3 p α₀ := pLaplaceMoserC3_pos hp hα₀
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hR_inv : R ^ (-2 : ℝ) = 1 / R ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast, one_div]
  have hκR : κ * R ^ 2 ≤ t₀ ^ 2 / 4 := by
    have hsqrt : 2 * (Real.sqrt κ * R) ≤ t₀ := by
      calc 2 * (Real.sqrt κ * R) ≤ 2 * (1 + Real.sqrt κ * R) := by linarith
        _ ≤ pLaplaceMoserBaseCoeff n p β C₁ * (1 + Real.sqrt κ * R) :=
            mul_le_mul_of_nonneg_right (two_le_pLaplaceMoserBaseCoeff n p β C₁) (by positivity)
        _ = t₀ := (pLaplaceMoserBaseExp_def n p β C₁ κ R).symm
    have hsq := pow_le_pow_left₀ (by positivity) hsqrt 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hκ] at hsq; linarith
  have hterm1 : 2 * ((n : ℝ) - 1) * κ ≤ (((n : ℝ) - 1) / 2) * t₀ ^ 2 / R ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hR)]; nlinarith
  have hterm2 : (pLaplaceMoserC3 p α₀ / t) * R ^ (-2 : ℝ) ≤
      (pLaplaceMoserC3 p α₀ / 2) * t₀ ^ 2 / R ^ 2 := by
    rw [hR_inv, mul_one_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hR)]
    calc pLaplaceMoserC3 p α₀ / t ≤ pLaplaceMoserC3 p α₀ / 2 :=
          div_le_div_of_nonneg_left hC₃.le two_pos ht_ge2
      _ = (pLaplaceMoserC3 p α₀ / 2) * 1 := (mul_one _).symm
      _ ≤ (pLaplaceMoserC3 p α₀ / 2) * t₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [pLaplaceMoserC5_def, add_mul, add_div]; exact add_le_add hterm1 hterm2

end Constants

/-! ### 2. Reusable real-power, positive-part, manifold, and measure helpers -/

section RealHelpers

private lemma young_weighted_sq {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    a * b ≤ ε * a ^ 2 + b ^ 2 / (4 * ε) := by
  refine sub_nonneg.mp ?_
  rw [show ε * a ^ 2 + b ^ 2 / (4 * ε) - a * b =
    ε * (a - b / (2 * ε)) ^ 2 by field_simp [hε.ne']; ring]
  exact mul_nonneg hε.le (sq_nonneg _)

/-- Weighted Young inequality `a ^ θ * b ^ (1 - θ) ≤ a + b` for `a, b ≥ 0` and `0 < θ < 1`. -/
theorem young_rpow_one_sub {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a ^ θ * b ^ (1 - θ) ≤ a + b := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  calc a ^ θ * b ^ (1 - θ)
      ≤ θ * a + (1 - θ) * b := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le ha hb (by ring)
    _ ≤ 1 * a + 1 * b := add_le_add
        (mul_le_mul_of_nonneg_right hθ1.le ha)
        (mul_le_mul_of_nonneg_right (by linarith) hb)
    _ = a + b := by ring

private lemma young_trunc_product {fv fe a b c gf gv ηv C₂ t : ℝ}
    (hf : 0 < fv) (hfe0 : 0 ≤ fe) (hfe : fe ≤ fv) (hC₂ : 0 < C₂) (ht : 1 < t) :
    c * (fv ^ ((a + b) / 2) * fe ^ t * gf * gv * ηv) ≤
      (C₂ * t / 4) * (fv ^ a * fe ^ (t - 1) * gf ^ 2 * ηv ^ 2) +
        (c ^ 2 / (C₂ * t)) * (fv ^ (b + 1) * fe ^ t * gv ^ 2) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  rcases eq_or_lt_of_le hfe0 with rfl | hfe_pos
  · rw [Real.zero_rpow ht0.ne', Real.zero_rpow (sub_pos.mpr ht).ne']
    linarith
  · set A : ℝ := fv ^ (a / 2) * fe ^ ((t - 1) / 2) * gf * ηv
    set B : ℝ := c * fv ^ (b / 2) * fe ^ ((t + 1) / 2) * gv
    have hrab : fv ^ (a / 2) * fv ^ (b / 2) = fv ^ ((a + b) / 2) := by
      rw [← Real.rpow_add hf]; congr 1; ring
    have hrt : fe ^ ((t - 1) / 2) * fe ^ ((t + 1) / 2) = fe ^ t := by
      rw [← Real.rpow_add hfe_pos]; congr 1; ring
    have hAB : A * B = c * (fv ^ ((a + b) / 2) * fe ^ t * gf * gv * ηv) := by
      dsimp only [A, B]
      linear_combination (c * gf * gv * ηv) *
        (fe ^ ((t - 1) / 2) * fe ^ ((t + 1) / 2) * hrab + fv ^ ((a + b) / 2) * hrt)
    have hrA : fv ^ (a / 2) * fv ^ (a / 2) = fv ^ a := by rw [← Real.rpow_add hf]; congr 1; ring
    have hrtA : fe ^ ((t - 1) / 2) * fe ^ ((t - 1) / 2) = fe ^ (t - 1) := by
      rw [← Real.rpow_add hfe_pos]; congr 1; ring
    have hA2 : A ^ 2 = fv ^ a * fe ^ (t - 1) * gf ^ 2 * ηv ^ 2 := by
      rw [sq]; dsimp only [A]
      linear_combination (gf ^ 2 * ηv ^ 2) *
        (fe ^ ((t - 1) / 2) * fe ^ ((t - 1) / 2) * hrA + fv ^ a * hrtA)
    have hrB : fv ^ (b / 2) * fv ^ (b / 2) = fv ^ b := by rw [← Real.rpow_add hf]; congr 1; ring
    have hrtB : fe ^ ((t + 1) / 2) * fe ^ ((t + 1) / 2) = fe ^ t * fe := by
      rw [← Real.rpow_add hfe_pos, show (t + 1) / 2 + (t + 1) / 2 = t + 1 by ring,
        Real.rpow_add_one hfe_pos.ne']
    have hr1 : fv ^ b * fv = fv ^ (b + 1) := (Real.rpow_add_one hf.ne' b).symm
    have hB2 : B ^ 2 / (C₂ * t) ≤ (c ^ 2 / (C₂ * t)) * (fv ^ (b + 1) * fe ^ t * gv ^ 2) := by
      have hBeq : B ^ 2 / (C₂ * t) =
          (c ^ 2 / (C₂ * t)) * (fv ^ b * fe ^ t * fe * gv ^ 2) := by
        rw [sq]; dsimp only [B]
        rw [show (c * fv ^ (b / 2) * fe ^ ((t + 1) / 2) * gv) *
              (c * fv ^ (b / 2) * fe ^ ((t + 1) / 2) * gv) / (C₂ * t) =
            (c ^ 2 / (C₂ * t)) * ((fv ^ (b / 2) * fv ^ (b / 2)) *
              (fe ^ ((t + 1) / 2) * fe ^ ((t + 1) / 2)) * gv ^ 2) by ring, hrB, hrtB]; ring
      rw [hBeq, ← hr1]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc fv ^ b * fe ^ t * fe * gv ^ 2 ≤ (fv ^ b * fe ^ t * fv) * gv ^ 2 := by gcongr
        _ = (fv ^ b * fv) * fe ^ t * gv ^ 2 := by ring
    have hy := young_weighted_sq (by positivity : 0 < C₂ * t / 4) A B
    rw [hAB, hA2, show 4 * (C₂ * t / 4) = C₂ * t by ring] at hy
    linarith

/-- Derivative of `y ↦ (max (y - ε) 0) ^ t` at any `s : ℝ` for `1 < t`. -/
theorem hasDerivAt_posPartRpow {ε t s : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ t) (t * (max (s - ε) 0) ^ (t - 1)) s := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have ht1 : 0 < t - 1 := sub_pos.mpr ht
  rcases lt_trichotomy s ε with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), Real.zero_rpow ht1.ne', mul_zero]
    have hev : (fun y : ℝ ↦ (max (y - ε) 0) ^ t) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hlt] with y hy
      simp [max_eq_right (sub_nonpos.mpr hy.le), Real.zero_rpow ht0.ne']
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · simp only [sub_self, max_self, Real.zero_rpow ht1.ne', mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.rpow_pos_of_pos hc (1 / (t - 1)))] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [add_sub_cancel_left, sub_self, max_self, Real.zero_rpow ht0.ne', sub_zero,
      smul_zero, Real.norm_eq_abs]
    rcases le_or_gt h 0 with hh0 | hh0
    · rw [max_eq_right hh0, Real.zero_rpow ht0.ne', abs_zero]; positivity
    · rw [max_eq_left hh0.le, abs_of_pos (Real.rpow_pos_of_pos hh0 t), abs_of_pos hh0]
      have hpow : h ^ (t - 1) ≤ c := by
        have hle := Real.rpow_le_rpow (abs_nonneg h) hh.le ht1.le
        rwa [abs_of_pos hh0, ← Real.rpow_mul hc.le, one_div_mul_cancel ht1.ne',
          Real.rpow_one] at hle
      calc h ^ t = h ^ (t - 1) * h := by
            conv_lhs => rw [show t = (t - 1) + 1 by ring]
            rw [Real.rpow_add hh0, Real.rpow_one]
        _ ≤ c * h := mul_le_mul_of_nonneg_right hpow hh0.le
  · have hpos : 0 < s - ε := sub_pos.mpr hgt
    rw [max_eq_left hpos.le]
    have hd : HasDerivAt (fun y : ℝ ↦ (y - ε) ^ t) (t * (s - ε) ^ (t - 1)) s := by
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id s).sub_const ε).rpow_const (p := t) (Or.inl hpos.ne')
    have hev : (fun y : ℝ ↦ (max (y - ε) 0) ^ t) =ᶠ[𝓝 s] fun y ↦ (y - ε) ^ t := by
      filter_upwards [lt_mem_nhds hgt] with y hy
      simp [max_eq_left (sub_pos.mpr hy).le]
    exact hd.congr_of_eventuallyEq hev

/-- Global `C¹` smoothness of `y ↦ (max (y - ε) 0) ^ t` on `ℝ` for `1 < t`. -/
theorem contDiff_posPartRpow (ε : ℝ) {t : ℝ} (ht : 1 < t) :
    ContDiff ℝ 1 (fun y : ℝ ↦ (max (y - ε) 0) ^ t) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hasDerivAt_posPartRpow ht).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ ↦ (max (y - ε) 0) ^ t) = fun s ↦ t * (max (s - ε) 0) ^ (t - 1) from
    funext fun s ↦ (hasDerivAt_posPartRpow ht).deriv]
  exact continuous_const.mul
    (((continuous_id.sub continuous_const).max continuous_const).rpow_const
      fun _ ↦ Or.inr (sub_pos.mpr ht).le)

private lemma rpow_mul_rpow_eq_add_nonneg {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (hq : 0 < q) :
    a ^ p * a ^ q = a ^ (p + q) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · rw [Real.zero_rpow hp.ne', Real.zero_rpow (add_pos hp hq).ne', zero_mul]
  · exact (Real.rpow_add hpos p q).symm

private lemma rpow_sub_rpow_le_of_le {a b p q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : 0 < p) (hq : 0 < q) :
    a ^ (p + q) ≤ b ^ p * a ^ q := by
  rw [← rpow_mul_rpow_eq_add_nonneg ha hp hq]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hp.le) (Real.rpow_nonneg ha q)

end RealHelpers

section MeasureHelpers

/-- A continuous function on an open set `U` of finite Borel measure that vanishes outside a
compact subset `K ⊆ U` is integrable on `U`. -/
theorem integrableOn_of_continuousOn_compact_support {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hμU : μ U < ⊤) {F : M → ℝ}
    (hF : ContinuousOn F U) (hF0 : ∀ x ∈ U \ K, F x = 0) :
    IntegrableOn F U μ := by
  have hbdd : ∃ C : ℝ, ∀ x ∈ U, ‖F x‖ ≤ C := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun x hx ↦ by simp [hF0 x ⟨hx, notMem_empty x⟩]⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (hF.norm.mono hKU)
      refine ⟨max ‖F x₀‖ 0, fun x hx ↦ ?_⟩
      by_cases hxK : x ∈ K
      · exact (hx₀ hxK).trans (le_max_left _ _)
      · simp [hF0 x ⟨hx, hxK⟩]
  obtain ⟨C, hC⟩ := hbdd
  have : Fact (μ U < ⊤) := ⟨hμU⟩
  exact IntegrableOn.of_bound hμU (hF.aestronglyMeasurable hU.measurableSet) C
    (ae_restrict_of_forall_mem hU.measurableSet hC)

end MeasureHelpers

section ManifoldHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_PC : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldZeroAddOne_PC : IsManifold I (0 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContMDiffRiemZero_PC :
    IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

/-- On an open subset `U` where `w` is `C¹`, `y ↦ ‖mgradient I w y‖ ^ 2` is continuous on `U`. -/
theorem continuousOn_norm_sq_mgradient_of_contMDiffOn {U : Set M} (hU : IsOpen U) {w : M → ℝ}
    (hw : ContMDiffOn I 𝓘(ℝ) 1 w U) : ContinuousOn (fun y ↦ ‖mgradient I w y‖ ^ 2) U := by
  intro x hx
  have hw_at : ContMDiffAt I 𝓘(ℝ) 1 w x := (hw x hx).contMDiffAt (hU.mem_nhds hx)
  have hgw : ContMDiffAt I I.tangent 0 (T% (mgradient I w)) x :=
    contMDiffAt_mgradient (n := 0) (by simpa using hw_at)
  have hin := ContMDiffAt.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
  simpa only [real_inner_self_eq_norm_sq] using hin.continuousAt.continuousWithinAt

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma mgradient_mul_at {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : MDifferentiableAt I 𝓘(ℝ) f₁ x) (hf₂ : MDifferentiableAt I 𝓘(ℝ) f₂ x) :
    mgradient I (fun y ↦ f₁ y * f₂ y) x = f₁ x • mgradient I f₂ x + f₂ x • mgradient I f₁ x := by
  apply ext_inner_right ℝ; intro v; change inner ℝ (mgradient I (f₁ * f₂) x) v = _
  rw [inner_mgradient, mvfderiv_mul hf₁ hf₂]
  simp only [inner_add_left, real_inner_smul_left, inner_mgradient, add_apply, smul_apply,
    smul_eq_mul]

end ManifoldHelpers

section TruncationTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_TTF : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

private lemma contMDiff_truncPower_mul [ProperSpace M]
    {o : M} {R : ℝ} {q : ℝ} (hq : 1 < q)
    {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hf₂ : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψ_supp : tsupport ψ ⊆ ball o R)
    {ε : ℝ} (hε : 0 < ε) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let Kε : Set M := {x ∈ tsupport ψ | ε ≤ f x}
    let Uε : Set M := {x ∈ ball o R | ε / 2 < f x}
    let h : M → ℝ := fun y ↦ (max (f y - ε) 0) ^ q * ψ y
    ContMDiff I 𝓘(ℝ) 1 h ∧ HasCompactSupport h ∧ IsCompact Kε ∧
      tsupport h ⊆ Kε ∧ Kε ⊆ Uε := by
  intro f Kε Uε h
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hKψ_compact : IsCompact (tsupport ψ) :=
    (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport ψ)
      (hψ_supp.trans ball_subset_closedBall)
  have hKε_closed : IsClosed Kε := by
    rw [show Kε = tsupport ψ ∩ (tsupport ψ ∩ f ⁻¹' Ici ε) by ext x; simp [Kε]]
    exact (isClosed_tsupport ψ).inter
      ((hf_cont.mono hψ_supp).preimage_isClosed_of_isClosed (isClosed_tsupport ψ) isClosed_Ici)
  have hKε_compact : IsCompact Kε := hKψ_compact.of_isClosed_subset hKε_closed fun _ hx ↦ hx.1
  have hsupp_sub : Function.support h ⊆ Kε := fun x hx ↦ by
    rw [Function.mem_support] at hx
    refine ⟨subset_tsupport ψ (Function.mem_support.mpr fun h0 ↦ hx (by simp [h, h0])), ?_⟩
    by_contra hlt; rw [not_le] at hlt
    exact hx (by simp [h, max_eq_right (sub_nonpos.mpr hlt.le), Real.zero_rpow hq0.ne'])
  have htsupp_sub : tsupport h ⊆ Kε := closure_minimal hsupp_sub hKε_closed
  have hKε_Uε : Kε ⊆ Uε := fun x hx ↦ ⟨hψ_supp hx.1, by linarith [hx.2]⟩
  have hh_cs : HasCompactSupport h :=
    hKε_compact.of_isClosed_subset (isClosed_tsupport h) htsupp_sub
  have hh_cd : ContMDiff I 𝓘(ℝ) 1 h := fun x ↦ by
    by_cases hx_supp : x ∈ tsupport ψ
    · by_cases hfx : ε / 2 < f x
      · exact ((contDiff_posPartRpow ε hq).contDiffAt.contMDiffAt.comp x
          ((hf₂ x (hψ_supp hx_supp) (by linarith)).of_le one_le_two)).mul (hψ x)
      · have hV_open : IsOpen {y ∈ ball o R | f y < 3 * ε / 4} :=
          hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
        refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hV_open.mem_nhds ⟨hψ_supp hx_supp, by linarith [not_lt.mp hfx]⟩] with y hy
        simp [h, max_eq_right (by linarith [hy.2] : f y - ε ≤ 0), Real.zero_rpow hq0.ne']
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx_supp] with y hy
      change (max (f y - ε) 0) ^ q * ψ y = 0; rw [hy, Pi.zero_apply, mul_zero]
  exact ⟨hh_cd, hh_cs, hKε_compact, htsupp_sub, hKε_Uε⟩

end TruncationTestFunction

/-! ### 3. Truncated energy, Saloff-Coste Sobolev coupling, and `ε → 0⁺` limit -/

section CaccioppoliBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_CB : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_CB : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContMDiffRiemOne_CB :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiem_CB : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [LindelofSpace M] in
private lemma integrableOn_trunc_rpow_mul {μ : Measure M} {U K : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hμU : μ U < ⊤)
    {f η G : M → ℝ} {ε r s : ℝ} (hs : 0 < s)
    (hfr : ContinuousOn (fun x ↦ f x ^ r) U) (hf : ContinuousOn f U)
    (hG : ContinuousOn G U) (hη0 : ∀ x ∉ tsupport η, G x = 0)
    (hK_def : K = {y ∈ tsupport η | ε ≤ f y}) :
    IntegrableOn (fun x ↦ f x ^ r * (max (f x - ε) 0) ^ s * G x) U μ :=
  integrableOn_of_continuousOn_compact_support hU hK hKU hμU
    ((hfr.mul (((hf.sub continuousOn_const).sup continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr hs.le)).mul hG) fun x hx ↦ by
      by_cases hx_supp : x ∈ tsupport η
      · have hlt : f x < ε := lt_of_not_ge fun hle ↦ hx.2 (hK_def ▸ ⟨hx_supp, hle⟩)
        rw [max_eq_right (by linarith : f x - ε ≤ 0), Real.zero_rpow hs.ne', mul_zero, zero_mul]
      · rw [hη0 x hx_supp, mul_zero]

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma integrableOn_mul_linearizedPLaplaceDiv_and_flux (p : ℝ) {U : Set M} (hU : IsOpen U)
    {w ψ φ : M → ℝ} (hw : ContMDiffOn I 𝓘(ℝ) 2 w U) (hg : ∀ x ∈ U, mgradient I w x ≠ 0)
    (hψ : ContMDiffOn I 𝓘(ℝ) 2 ψ U) (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    IntegrableOn (fun x ↦ φ x * linearizedPLaplaceDiv I p w ψ x) U
        (TauCeti.riemannianVolume I M) ∧
      IntegrableOn (fun x ↦ -inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x)) U
        (TauCeti.riemannianVolume I M) := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  obtain ⟨σ, hσ, hσ1, -, hσU, -⟩ := hφc.exists_contMDiff_one_nhds_tsupport_subset I hU hφU
  have hfluxU : ContMDiffOn I I.tangent 1 (T% (linearizedPLaplaceFlux I p w ψ)) U :=
    contMDiffOn_linearizedPLaplaceFlux I (n := 1) p hU
      (by simpa only [one_add_one_eq_two] using hw)
      (by simpa only [one_add_one_eq_two] using hψ) hg
  set X : (x : M) → TangentSpace I x := σ • linearizedPLaplaceFlux I p w ψ
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := U)).smul_section_of_tsupport hU hσU hfluxU
  have hdiv_cont : Continuous (fun x ↦ divergence I X x) :=
    (contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num) (by norm_num)
      (by simpa using hX)).continuous
  have hX_div_full : Integrable (fun x ↦ φ x * divergence I X x)
      (TauCeti.riemannianVolume I M) :=
    (hφ.continuous.mul hdiv_cont).integrable_of_hasCompactSupport hφc.mul_right
  refine ⟨hX_div_full.integrableOn.congr_fun (fun x hx ↦ ?_) hU.measurableSet, ?_⟩
  · dsimp only
    by_cases hx_supp : x ∈ tsupport φ
    · have hX_ev : X =ᶠ[𝓝 x] linearizedPLaplaceFlux I p w ψ := by
        filter_upwards [Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp)
          fun _ hy ↦ hy] with y hy
        change σ y • linearizedPLaplaceFlux I p w ψ y = _; rw [hy, one_smul]
      rw [linearizedPLaplaceDiv_def, divergence_def, divergence_def,
        (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          ((hX x).mdifferentiableAt one_ne_zero)
          ((hfluxU.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt one_ne_zero)
          Filter.univ_mem hX_ev]
    · simp [image_eq_zero_of_notMem_tsupport hx_supp]
  · have hφX : ContMDiff I I.tangent 1 (T% (fun x ↦ φ x • X x)) := hφ.smul_section hX
    have hφX_cs : HasCompactSupport (β := E) (fun x ↦ φ x • X x) :=
      hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
    have hdiv_prod : ∀ x, divergence I (fun y ↦ φ y • X y) x =
        φ x * divergence I X x + mvfderiv I φ x (X x) := fun x ↦
      divergence_smul_function I φ X x ((hφ x).mdifferentiableAt one_ne_zero)
        ((hX x).mdifferentiableAt one_ne_zero)
    have hmv_int : Integrable (fun x ↦ mvfderiv I φ x (X x)) (TauCeti.riemannianVolume I M) :=
      ((integrable_divergence hφX hφX_cs).sub hX_div_full).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hdiv_prod]; ring)
    have hX_int : IntegrableOn (fun x ↦ -inner ℝ (X x) (mgradient I φ x)) U
        (TauCeti.riemannianVolume I M) :=
      hmv_int.neg.integrableOn.congr_fun
        (fun x _ ↦ by simp only [Pi.neg_apply, inner_mgradient_right]) hU.measurableSet
    refine hX_int.congr_fun (fun x _ ↦ ?_) hU.measurableSet
    dsimp only
    by_cases hx_supp : x ∈ tsupport φ
    · change -inner ℝ (σ x • linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) = _
      rw [mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx_supp), one_smul]
    · rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx_supp).mvfderiv_eq.trans
        mvfderiv_zero), inner_zero_right, inner_zero_right]

private lemma caccioppoli_eps_energy
    {p α₀ β C₁ κ R t ε : ℝ} (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β) (hR : 0 < R)
    (hε : 0 < ε) (o : M) {w : M → ℝ} (hw₁ : ContMDiffOn I 𝓘(ℝ) 1 w (ball o R))
    (hpt : ∀ x ∈ ball o R, 0 < ‖mgradient I w x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 w x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I w y‖ ^ 2) x ∧
        β * (‖mgradient I w x‖ ^ 2) ^ 2 -
          ((Module.finrank ℝ E : ℝ) - 1) * κ * (‖mgradient I w x‖ ^ 2) -
          (C₁ / 2) * ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ *
            (‖mgradient I w x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I w x‖ ^ 2) ^ (2 - α₀ - p / 2) / (2 * α₀) *
            linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α₀) x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ ball o R)
    (ht : pLaplaceMoserBaseExp (Module.finrank ℝ E) p β C₁ κ R ≤ t) :
    let n := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let fε : M → ℝ := fun y ↦ max (f y - ε) 0
    let Uε : Set M := {x ∈ ball o R | ε / 2 < f x}
    IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
        ‖mgradient I f x‖ ^ 2 * η x ^ 2) Uε μ ∧
    IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2) (ball o R) μ ∧
    IntegrableOn (fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t *
        ‖mgradient I η x‖ ^ 2) (ball o R) μ ∧
    β * ∫ x in ball o R, f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2 ∂μ +
        (pLaplaceEllipticity p * t / 2) *
          ∫ x in Uε, f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
            ‖mgradient I f x‖ ^ 2 * η x ^ 2 ∂μ ≤
      2 * ((n : ℝ) - 1) * κ *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2 ∂μ +
        (4 * (p + 1) ^ 2 / (pLaplaceEllipticity p * t)) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n μ f fε Uε
  have : ProperSpace M := properSpace_of_completeSpace I
  have hC₂_pos : 0 < pLaplaceEllipticity p := pLaplaceEllipticity_pos hp
  have ht_gt1 : 1 < t := by linarith [(two_le_pLaplaceMoserBaseExp hR.le).trans ht]
  have ht_pos : 0 < t := zero_lt_one.trans ht_gt1
  have hα₀_pos : 0 < α₀ := by linarith
  set C₂ : ℝ := pLaplaceEllipticity p
  set Kε : Set M := {x ∈ tsupport η | ε ≤ f x}
  set φε : M → ℝ := fun y ↦ fε y ^ t * η y ^ 2
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hUε_open : IsOpen Uε := hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hUε_sub : Uε ⊆ ball o R := fun _ hx ↦ hx.1
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  have hμUε_lt : μ Uε < ⊤ := (measure_mono hUε_sub).trans_lt hμ_ball_lt
  have hη2_supp : tsupport (fun y ↦ η y ^ 2) ⊆ ball o R :=
    (closure_minimal (fun x hx ↦ subset_tsupport η
      (Function.mem_support.mpr fun h0 ↦ Function.mem_support.mp hx (by simp [h0])))
      (isClosed_tsupport η)).trans hη_supp
  have hpt2 : ∀ x ∈ ball o R, 0 < f x → ContMDiffAt I 𝓘(ℝ) 2 f x :=
    fun x hx hfx ↦ (hpt x hx hfx).2.1
  obtain ⟨hφε_cd, hφε_cs, -, hφε_sub_Kε2, -⟩ :=
    contMDiff_truncPower_mul ht_gt1 hw₁ hpt2 (hη.pow 2) hη2_supp hε
  have hKε_compact : IsCompact Kε := (contMDiff_truncPower_mul ht_gt1 hw₁ hpt2 hη hη_supp hε).2.2.1
  have hKε_ball : Kε ⊆ ball o R := fun x hx ↦ hη_supp hx.1
  have hKε_sub_Uε : Kε ⊆ Uε := fun x hx ↦ ⟨hη_supp hx.1, by linarith [hx.2]⟩
  have hφε_sub_Uε : tsupport φε ⊆ Uε :=
    hφε_sub_Kε2.trans fun x hx ↦ ⟨hη2_supp hx.1, by linarith [hx.2]⟩
  have hw_Uε : ContMDiffOn I 𝓘(ℝ) 2 w Uε := fun x hx ↦
    ((hpt x hx.1 (by linarith [hx.2])).1.of_le (by norm_num)).contMDiffWithinAt
  have hgw_Uε : ∀ x ∈ Uε, mgradient I w x ≠ 0 := fun x hx h0 ↦ by
    have : f x = 0 := by simp [f, h0]
    linarith [hx.2]
  have hfα_Uε : ContMDiffOn I 𝓘(ℝ) 2 (fun y ↦ f y ^ α₀) Uε := fun x hx ↦
    (((Real.contDiffAt_rpow_const (n := 2) (x := f x) (p := α₀)
      (Or.inl (by linarith [hx.2] : f x ≠ 0))).contMDiffAt).comp x
        (hpt x hx.1 (by linarith [hx.2])).2.1).contMDiffWithinAt
  have hibp := integral_mul_linearizedPLaplaceDiv p hUε_open hw_Uε hgw_Uε hfα_Uε
    hφε_cd hφε_cs hφε_sub_Uε
  obtain ⟨hdiv_int, hflux_int⟩ := integrableOn_mul_linearizedPLaplaceDiv_and_flux p hUε_open
    hw_Uε hgw_Uε hfα_Uε hφε_cd hφε_cs hφε_sub_Uε
  have hf_Uε_cont : ContinuousOn f Uε := hf_cont.mono hUε_sub
  have hf_Uε_cd1 : ContMDiffOn I 𝓘(ℝ) 1 f Uε := fun x hx ↦
    ((hpt x hx.1 (by linarith [hx.2])).2.1.of_le one_le_two).contMDiffWithinAt
  have hgf_cont : ContinuousOn (fun y ↦ ‖mgradient I f y‖) Uε := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      (continuousOn_norm_sq_mgradient_of_contMDiffOn hUε_open hf_Uε_cd1).sqrt
  have hgrad_η_cont : Continuous (fun y ↦ ‖mgradient I η y‖) := continuous_norm_mgradient hη
  have hmgrad_φε : ∀ x ∈ Uε, mgradient I φε x = (t * fε x ^ (t - 1) * η x ^ 2) • mgradient I f x +
      (2 * fε x ^ t * η x) • mgradient I η x := fun x hx ↦ by
    have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
      ((hpt x hx.1 (by linarith [hx.2])).2.1.of_le one_le_two).mdifferentiableAt one_ne_zero
    have hη_md : MDifferentiableAt I 𝓘(ℝ) η x := (hη x).mdifferentiableAt one_ne_zero
    have hfε_d : HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ t) (t * fε x ^ (t - 1)) (f x) :=
      hasDerivAt_posPartRpow ht_gt1
    have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ fε y ^ t) x :=
      hfε_d.differentiableAt.comp_mdifferentiableAt hf_md
    have hη2_d : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * η x) (η x) := by
      simpa using hasDerivAt_pow 2 (η x)
    have h2_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ η y ^ 2) x :=
      hη2_d.differentiableAt.comp_mdifferentiableAt hη_md
    change mgradient I (fun y ↦ fε y ^ t * η y ^ 2) x = _
    rw [mgradient_mul_at h1_md h2_md,
      show mgradient I (fun y ↦ fε y ^ t) x = (t * fε x ^ (t - 1)) • mgradient I f x from
        mgradient_comp_hasDerivAt hfε_d hf_md,
      show mgradient I (fun y ↦ η y ^ 2) x = (2 * η x) • mgradient I η x from
        mgradient_comp_hasDerivAt hη2_d hη_md, smul_smul, smul_smul, add_comm]
    congr 2 <;> ring
  have hflux_eq : ∀ x ∈ Uε, linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x =
      (α₀ * f x ^ (α₀ + p / 2 - 2)) • linearizedPLaplaceTensor I p w x (mgradient I f x) :=
    fun x hx ↦ by
      have hfx_pos : 0 < f x := by linarith [hx.2]
      have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
        ((hpt x hx.1 hfx_pos).2.1.of_le one_le_two).mdifferentiableAt one_ne_zero
      have hfα_grad : mgradient I (fun y ↦ f y ^ α₀) x = (α₀ * f x ^ (α₀ - 1)) • mgradient I f x :=
        mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hfx_pos.ne')) hf_md
      rw [linearizedPLaplaceFlux_def, hfα_grad, linearizedPLaplaceTensor_smul, smul_smul]; congr 1
      have hr : f x ^ (p / 2 - 1) * f x ^ (α₀ - 1) = f x ^ (α₀ + p / 2 - 2) := by
        rw [← Real.rpow_add hfx_pos]; congr 1; ring
      linear_combination α₀ * hr
  set T₁ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2
  set T₂ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) * ‖mgradient I f x‖ ^ 2 *
    η x ^ 2
  set T₃ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2
  set T₄ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 3 / 2) * ‖mgradient I f x‖ * fε x ^ t * η x ^ 2
  set T₅ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ t * ‖mgradient I f x‖ *
    ‖mgradient I η x‖ * η x
  set T₆ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2
  have hη0_sq : ∀ x ∉ tsupport η, η x ^ 2 = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport hx, sq, zero_mul]
  have hgη0_sq : ∀ x ∉ tsupport η, ‖mgradient I η x‖ ^ 2 = 0 := fun x hx ↦ by
    rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
      mvfderiv_zero), norm_zero, sq, zero_mul]
  have hT₁_ball : IntegrableOn T₁ (ball o R) μ := integrableOn_trunc_rpow_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt ht_pos (hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith))
    hf_cont (hη.continuous.continuousOn.pow 2) hη0_sq rfl
  have hT₃_ball : IntegrableOn T₃ (ball o R) μ := integrableOn_trunc_rpow_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt ht_pos (hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith))
    hf_cont (hη.continuous.continuousOn.pow 2) hη0_sq rfl
  have hT₆_ball : IntegrableOn T₆ (ball o R) μ := integrableOn_trunc_rpow_mul isOpen_ball
    hKε_compact hKε_ball hμ_ball_lt ht_pos (hf_cont.rpow_const fun _ _ ↦ Or.inr (by linarith))
    hf_cont (hgrad_η_cont.continuousOn.pow 2) hgη0_sq rfl
  have hT₁_int : IntegrableOn T₁ Uε μ := hT₁_ball.mono_set hUε_sub
  have hT₃_int : IntegrableOn T₃ Uε μ := hT₃_ball.mono_set hUε_sub
  have hT₆_int : IntegrableOn T₆ Uε μ := hT₆_ball.mono_set hUε_sub
  have hT₂_int : IntegrableOn T₂ Uε μ :=
    (integrableOn_trunc_rpow_mul hUε_open hKε_compact hKε_sub_Uε hμUε_lt (sub_pos.mpr ht_gt1)
      (hf_Uε_cont.rpow_const fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) hf_Uε_cont
      ((hgf_cont.pow 2).mul (hη.continuous.continuousOn.pow 2))
      (fun x hx ↦ by simp only [Pi.mul_apply, Pi.pow_apply, hη0_sq x hx, mul_zero]) rfl).congr_fun
      (fun x _ ↦ by simp only [T₂, fε, Pi.mul_apply, Pi.pow_apply]; ring) hUε_open.measurableSet
  have hT₄_int : IntegrableOn T₄ Uε μ :=
    (integrableOn_trunc_rpow_mul hUε_open hKε_compact hKε_sub_Uε hμUε_lt ht_pos
      (hf_Uε_cont.rpow_const fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) hf_Uε_cont
      (hgf_cont.mul (hη.continuous.continuousOn.pow 2))
      (fun x hx ↦ by simp only [Pi.mul_apply, Pi.pow_apply, hη0_sq x hx, mul_zero]) rfl).congr_fun
      (fun x _ ↦ by simp only [T₄, fε, Pi.mul_apply, Pi.pow_apply]; ring) hUε_open.measurableSet
  have hT₅_int : IntegrableOn T₅ Uε μ :=
    (integrableOn_trunc_rpow_mul hUε_open hKε_compact hKε_sub_Uε hμUε_lt ht_pos
      (hf_Uε_cont.rpow_const fun x hx ↦ Or.inl (by linarith [hx.2] : f x ≠ 0)) hf_Uε_cont
      ((hgf_cont.mul hgrad_η_cont.continuousOn).mul hη.continuous.continuousOn)
      (fun x hx ↦ by simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero])
      rfl).congr_fun (fun x _ ↦ by simp only [T₅, fε, Pi.mul_apply]; ring) hUε_open.measurableSet
  have hpt_lhs : ∀ x ∈ Uε,
      (2 * α₀ * β) * T₁ x - (2 * α₀ * ((n : ℝ) - 1) * κ) * T₃ x - (α₀ * C₁) * T₄ x ≤
        φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x := fun x hx ↦ by
    have hfx_pos : 0 < f x := by linarith [hx.2]
    have hφε_nn : 0 ≤ φε x := mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (sq_nonneg _)
    have hscale : 2 * α₀ * f x ^ (α₀ + p / 2 - 2) *
          (β * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
            (C₁ / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2)) ≤
        linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x := by
      have hmul := mul_le_mul_of_nonneg_left (hpt x hx.1 hfx_pos).2.2
        (by positivity : 0 ≤ 2 * α₀ * f x ^ (α₀ + p / 2 - 2))
      have hcan : (2 * α₀ * f x ^ (α₀ + p / 2 - 2)) *
          (f x ^ (2 - α₀ - p / 2) / (2 * α₀)) = 1 := by
        calc (2 * α₀ * f x ^ (α₀ + p / 2 - 2)) * (f x ^ (2 - α₀ - p / 2) / (2 * α₀))
            = f x ^ (α₀ + p / 2 - 2) * f x ^ (2 - α₀ - p / 2) := by field_simp [hα₀_pos.ne']
          _ = 1 := by
            rw [← Real.rpow_add hfx_pos, show α₀ + p / 2 - 2 + (2 - α₀ - p / 2) = 0 by ring,
              Real.rpow_zero]
      rwa [← mul_assoc, hcan, one_mul] at hmul
    have hmul := mul_le_mul_of_nonneg_right hscale hφε_nn
    have hf2 : f x ^ (α₀ + p / 2 - 2) * f x ^ 2 = f x ^ (α₀ + p / 2) := by
      rw [← Real.rpow_natCast (f x) 2, ← Real.rpow_add hfx_pos]; congr 1; push_cast; ring
    have hf1 : f x ^ (α₀ + p / 2 - 2) * f x = f x ^ (α₀ + p / 2 - 1) := by
      rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
    have hf12 : f x ^ (α₀ + p / 2 - 2) * f x ^ ((1 : ℝ) / 2) = f x ^ (α₀ + p / 2 - 3 / 2) := by
      rw [← Real.rpow_add hfx_pos]; congr 1; ring
    have hid : (2 * α₀ * f x ^ (α₀ + p / 2 - 2) *
          (β * f x ^ 2 - ((n : ℝ) - 1) * κ * f x -
            (C₁ / 2) * ‖mgradient I f x‖ * f x ^ ((1 : ℝ) / 2))) * φε x =
        (2 * α₀ * β) * T₁ x - (2 * α₀ * ((n : ℝ) - 1) * κ) * T₃ x - (α₀ * C₁) * T₄ x := by
      simp only [T₁, T₃, T₄, φε]
      linear_combination (2 * α₀ * β * fε x ^ t * η x ^ 2) * hf2 -
        (2 * α₀ * ((n : ℝ) - 1) * κ * fε x ^ t * η x ^ 2) * hf1 -
        (α₀ * C₁ * ‖mgradient I f x‖ * fε x ^ t * η x ^ 2) * hf12
    linarith [mul_comm (linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x) (φε x)]
  have hpt_rhs : ∀ x ∈ Uε,
      -inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x) (mgradient I φε x) ≤
        -(α₀ * C₂ * t) * T₂ x + (2 * α₀ * (p + 1)) * T₅ x := fun x hx ↦ by
    have hfx_pos : 0 < f x := by linarith [hx.2]
    rw [hflux_eq x hx, hmgrad_φε x hx, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
    have hc1_nn : 0 ≤ α₀ * f x ^ (α₀ + p / 2 - 2) * (t * fε x ^ (t - 1) * η x ^ 2) :=
      mul_nonneg (mul_nonneg hα₀_pos.le (Real.rpow_nonneg hfx_pos.le _))
        (mul_nonneg (mul_nonneg ht_pos.le (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _))
    have hc2_nn : 0 ≤ α₀ * f x ^ (α₀ + p / 2 - 2) * (2 * fε x ^ t * η x) :=
      mul_nonneg (mul_nonneg hα₀_pos.le (Real.rpow_nonneg hfx_pos.le _))
        (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_nonneg (le_max_right _ _) _)) (hη_nn x))
    have h1 := mul_le_mul_of_nonneg_left
      (inner_linearizedPLaplaceTensor_self_ge I p w x (mgradient I f x)) hc1_nn
    rw [← pLaplaceEllipticity_def p] at h1
    change α₀ * f x ^ (α₀ + p / 2 - 2) * (t * fε x ^ (t - 1) * η x ^ 2) *
        (C₂ * ‖mgradient I f x‖ ^ 2) ≤ _ at h1
    have h2 : -inner ℝ (linearizedPLaplaceTensor I p w x (mgradient I f x)) (mgradient I η x) ≤
        (p + 1) * ‖mgradient I f x‖ * ‖mgradient I η x‖ :=
      (neg_le_abs _).trans (abs_inner_linearizedPLaplaceTensor_le_add_one I hp w x _ _)
    have h2m := mul_le_mul_of_nonneg_left h2 hc2_nn
    have hid1 : α₀ * f x ^ (α₀ + p / 2 - 2) * (t * fε x ^ (t - 1) * η x ^ 2) *
        (C₂ * ‖mgradient I f x‖ ^ 2) = (α₀ * C₂ * t) * T₂ x := by simp only [T₂]; ring
    have hid2 : α₀ * f x ^ (α₀ + p / 2 - 2) * (2 * fε x ^ t * η x) *
        ((p + 1) * ‖mgradient I f x‖ * ‖mgradient I η x‖) = (2 * α₀ * (p + 1)) * T₅ x := by
      simp only [T₅]; ring
    linarith
  have hint_lhs : (2 * α₀ * β) * ∫ x in Uε, T₁ x ∂μ -
      (2 * α₀ * ((n : ℝ) - 1) * κ) * ∫ x in Uε, T₃ x ∂μ - (α₀ * C₁) * ∫ x in Uε, T₄ x ∂μ ≤
      ∫ x in Uε, φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x ∂μ := by
    have h12 : IntegrableOn (fun x ↦ (2 * α₀ * β) * T₁ x -
        (2 * α₀ * ((n : ℝ) - 1) * κ) * T₃ x) Uε μ := (hT₁_int.const_mul _).sub (hT₃_int.const_mul _)
    have hsub := setIntegral_mono_on (h12.sub (hT₄_int.const_mul _)) hdiv_int
      hUε_open.measurableSet hpt_lhs
    dsimp only [Pi.sub_apply] at hsub
    rwa [integral_sub h12 (hT₄_int.const_mul _),
      integral_sub (hT₁_int.const_mul _) (hT₃_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hsub
  have hint_rhs : ∫ x in Uε, -inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x)
        (mgradient I φε x) ∂μ ≤
      -(α₀ * C₂ * t) * ∫ x in Uε, T₂ x ∂μ + (2 * α₀ * (p + 1)) * ∫ x in Uε, T₅ x ∂μ := by
    have hadd := setIntegral_mono_on hflux_int
      ((hT₂_int.const_mul (-(α₀ * C₂ * t))).add (hT₅_int.const_mul (2 * α₀ * (p + 1))))
      hUε_open.measurableSet hpt_rhs
    dsimp only [Pi.add_apply] at hadd
    rwa [integral_add (hT₂_int.const_mul _) (hT₅_int.const_mul _),
      integral_const_mul, integral_const_mul] at hadd
  have hibp_neg : ∫ x in Uε, φε x * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α₀) x ∂μ =
      ∫ x in Uε, -inner ℝ (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α₀) x)
        (mgradient I φε x) ∂μ := by rw [hibp, integral_neg]
  have hint_comb : 2 * β * ∫ x in Uε, T₁ x ∂μ + C₂ * t * ∫ x in Uε, T₂ x ∂μ ≤
      2 * ((n : ℝ) - 1) * κ * ∫ x in Uε, T₃ x ∂μ + C₁ * ∫ x in Uε, T₄ x ∂μ +
        2 * (p + 1) * ∫ x in Uε, T₅ x ∂μ :=
    le_of_mul_le_mul_left (by linarith :
      α₀ * (2 * β * ∫ x in Uε, T₁ x ∂μ + C₂ * t * ∫ x in Uε, T₂ x ∂μ) ≤
        α₀ * (2 * ((n : ℝ) - 1) * κ * ∫ x in Uε, T₃ x ∂μ + C₁ * ∫ x in Uε, T₄ x ∂μ +
          2 * (p + 1) * ∫ x in Uε, T₅ x ∂μ)) hα₀_pos
  have hC₁_young : ∀ x ∈ Uε, C₁ * T₄ x ≤ (C₂ * t / 4) * T₂ x + (C₁ ^ 2 / (C₂ * t)) * T₁ x :=
    fun x hx ↦ by
      have hfx_pos : 0 < f x := by linarith [hx.2]
      have hy := young_trunc_product (fv := f x) (fe := fε x) (a := α₀ + p / 2 - 2)
        (b := α₀ + p / 2 - 1) (c := C₁) (gf := ‖mgradient I f x‖) (gv := η x) (ηv := η x)
        hfx_pos (le_max_right _ _) (max_le (by linarith) hfx_pos.le) hC₂_pos ht_gt1
      rw [show (α₀ + p / 2 - 2 + (α₀ + p / 2 - 1)) / 2 = α₀ + p / 2 - 3 / 2 by ring,
        show α₀ + p / 2 - 1 + 1 = α₀ + p / 2 by ring] at hy
      exact le_of_eq_of_le (by dsimp only [T₄]; ring) hy
  have hC₁_absorb : C₁ ^ 2 / (C₂ * t) ≤ β := by
    have hle : C₁ ^ 2 / (C₂ * β) ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans
      ((pLaplaceMoserBaseCoeff_le_pLaplaceMoserBaseExp hR.le).trans ht)
    rw [div_le_iff₀ (mul_pos hC₂_pos ht_pos)]; linarith [(div_le_iff₀ (mul_pos hC₂_pos hβ)).mp hle]
  have hp1_young : ∀ x ∈ Uε, 2 * (p + 1) * T₅ x ≤
      (C₂ * t / 4) * T₂ x + (4 * (p + 1) ^ 2 / (C₂ * t)) * T₆ x := fun x hx ↦ by
    have hfx_pos : 0 < f x := by linarith [hx.2]
    have hy := young_trunc_product (fv := f x) (fe := fε x) (a := α₀ + p / 2 - 2)
      (b := α₀ + p / 2 - 2) (c := 2 * (p + 1)) (gf := ‖mgradient I f x‖)
      (gv := ‖mgradient I η x‖) (ηv := η x)
      hfx_pos (le_max_right _ _) (max_le (by linarith) hfx_pos.le) hC₂_pos ht_gt1
    rwa [show (α₀ + p / 2 - 2 + (α₀ + p / 2 - 2)) / 2 = α₀ + p / 2 - 2 by ring,
      show α₀ + p / 2 - 2 + 1 = α₀ + p / 2 - 1 by ring,
      show (2 * (p + 1)) ^ 2 = 4 * (p + 1) ^ 2 by ring] at hy
  have hC₁_int : C₁ * ∫ x in Uε, T₄ x ∂μ ≤
      (C₂ * t / 4) * ∫ x in Uε, T₂ x ∂μ + β * ∫ x in Uε, T₁ x ∂μ := by
    have h1 := setIntegral_mono_on (hT₄_int.const_mul C₁)
      ((hT₂_int.const_mul (C₂ * t / 4)).add (hT₁_int.const_mul (C₁ ^ 2 / (C₂ * t))))
      hUε_open.measurableSet hC₁_young
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (hT₂_int.const_mul _) (hT₁_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have hT₁_nn : 0 ≤ ∫ x in Uε, T₁ x ∂μ := setIntegral_nonneg hUε_open.measurableSet fun x _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hC₁_absorb hT₁_nn]
  have hp1_int : 2 * (p + 1) * ∫ x in Uε, T₅ x ∂μ ≤
      (C₂ * t / 4) * ∫ x in Uε, T₂ x ∂μ + (4 * (p + 1) ^ 2 / (C₂ * t)) * ∫ x in Uε, T₆ x ∂μ := by
    have h1 := setIntegral_mono_on (hT₅_int.const_mul (2 * (p + 1)))
      ((hT₂_int.const_mul (C₂ * t / 4)).add (hT₆_int.const_mul (4 * (p + 1) ^ 2 / (C₂ * t))))
      hUε_open.measurableSet hp1_young
    dsimp only [Pi.add_apply] at h1
    rwa [integral_const_mul, integral_add (hT₂_int.const_mul _) (hT₆_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
  have hball_eq_Uε : ∀ {F : M → ℝ}, IntegrableOn F (ball o R) μ →
      (∀ x ∈ ball o R \ Uε, F x = 0) → ∫ x in Uε, F x ∂μ = ∫ x in ball o R, F x ∂μ :=
    fun {F} hF_int hF ↦ by
      have hdisj : Disjoint Uε (ball o R \ Uε) := Set.disjoint_left.mpr fun _ hx hnx ↦ hnx.2 hx
      rw [(Set.union_sdiff_cancel hUε_sub).symm,
        setIntegral_union hdisj (isOpen_ball.measurableSet.diff hUε_open.measurableSet)
          (hF_int.mono_set hUε_sub) (hF_int.mono_set Set.sdiff_subset),
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hF x hx, add_zero]
  have hvan_Uε : ∀ x ∈ ball o R \ Uε, fε x ^ t = 0 := fun x hx ↦ by
    simp [fε, max_eq_right (by linarith [not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩] : f x - ε ≤ 0),
      Real.zero_rpow ht_pos.ne']
  have hT₁_eq := hball_eq_Uε hT₁_ball fun x hx ↦ by simp only [T₁, hvan_Uε x hx, mul_zero, zero_mul]
  have hT₃_eq := hball_eq_Uε hT₃_ball fun x hx ↦ by simp only [T₃, hvan_Uε x hx, mul_zero, zero_mul]
  have hT₆_eq := hball_eq_Uε hT₆_ball fun x hx ↦ by simp only [T₆, hvan_Uε x hx, mul_zero, zero_mul]
  refine ⟨hT₂_int, hT₃_ball, hT₆_ball, ?_⟩
  rw [← hT₁_eq, ← hT₃_eq, ← hT₆_eq]; linarith

private lemma caccioppoli_eps
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R t ε : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hε : 0 < ε)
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
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ ball o R)
    (ht : pLaplaceMoserBaseExp (Module.finrank ℝ E) p β C₁ κ R ≤ t) :
    let n := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (ball o R)
    let t₀ := pLaplaceMoserBaseExp n p β C₁ κ R
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let fε : M → ℝ := fun y ↦ max (f y - ε) 0
    β * ∫ x in ball o R, f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2 ∂μ +
        (pLaplaceMoserC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R,
              |fε x ^ ((α₀ + t - 1) / 2 + p / 4) * η x| ^ (2 * ν / (ν - 2)) ∂μ) ^
            ((ν - 2) / ν) ≤
      (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2 ∂μ +
        (pLaplaceMoserC4 p / t) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n ν μ V t₀ f fε
  have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have ht_ge2 : 2 ≤ t := (two_le_pLaplaceMoserBaseExp hR.le).trans ht
  have ht_pos : 0 < t := by linarith
  have hq_gt1 : 1 < (α₀ + t - 1) / 2 + p / 4 := by linarith
  set q : ℝ := (α₀ + t - 1) / 2 + p / 4
  set C₂ : ℝ := pLaplaceEllipticity p
  set C₃ : ℝ := pLaplaceMoserC3 p α₀
  set C₄ : ℝ := pLaplaceMoserC4 p
  set C₅ : ℝ := pLaplaceMoserC5 n p α₀
  set Uε : Set M := {x ∈ ball o R | ε / 2 < f x}
  set gε : M → ℝ := fun y ↦ fε y ^ q * η y
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hUε_open : IsOpen Uε := hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hUε_sub : Uε ⊆ ball o R := fun _ hx ↦ hx.1
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  obtain ⟨hgε_cd, _, -, hgε_tsupp, -⟩ :=
    contMDiff_truncPower_mul hq_gt1 hw₁ (fun x hx hfx ↦ (hpt x hx hfx).2.1) hη hη_supp hε
  have hgε_sub_ball : tsupport gε ⊆ ball o R := hgε_tsupp.trans fun x hx ↦ hη_supp hx.1
  obtain ⟨hT₂_int_Uε, hT₃_int_ball, hT₆_int_ball, hstep2⟩ :=
    caccioppoli_eps_energy hp hα₀ hβ hR hε o hw₁ hpt hη hη_nn hη_supp ht
  set T₁ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2) * fε x ^ t * η x ^ 2
  set T₂ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) * ‖mgradient I f x‖ ^ 2 *
    η x ^ 2
  set T₃ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * η x ^ 2
  set T₆ : M → ℝ := fun x ↦ f x ^ (α₀ + p / 2 - 1) * fε x ^ t * ‖mgradient I η x‖ ^ 2
  have hmgrad_gε : ∀ x ∈ Uε,
      mgradient I gε x =
        (q * fε x ^ (q - 1) * η x) • mgradient I f x + fε x ^ q • mgradient I η x := fun x hx ↦ by
    have hf_md : MDifferentiableAt I 𝓘(ℝ) f x :=
      ((hpt x hx.1 (by linarith [hx.2])).2.1.of_le one_le_two).mdifferentiableAt one_ne_zero
    have hη_md : MDifferentiableAt I 𝓘(ℝ) η x := (hη x).mdifferentiableAt one_ne_zero
    have hfε_d : HasDerivAt (fun y : ℝ ↦ (max (y - ε) 0) ^ q) (q * fε x ^ (q - 1)) (f x) :=
      hasDerivAt_posPartRpow hq_gt1
    have h1_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ fε y ^ q) x :=
      hfε_d.differentiableAt.comp_mdifferentiableAt hf_md
    change mgradient I (fun y ↦ fε y ^ q * η y) x = _
    rw [mgradient_mul_at h1_md hη_md,
      show mgradient I (fun y ↦ fε y ^ q) x = (q * fε x ^ (q - 1)) • mgradient I f x from
        mgradient_comp_hasDerivAt hfε_d hf_md,
      smul_smul, add_comm]
    congr 2; ring
  have hfε_2q : ∀ x, (fε x ^ q) ^ 2 ≤ f x ^ (α₀ + p / 2 - 1) * fε x ^ t := fun x ↦ by
    have hfε_nn : 0 ≤ fε x := le_max_right _ _
    have hfε_le : fε x ≤ f x := max_le (by linarith) (sq_nonneg _)
    have hpow : (fε x ^ q) ^ 2 = fε x ^ ((α₀ + p / 2 - 1) + t) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hfε_nn]; congr 1; dsimp only [q]; ring
    rw [hpow]; exact rpow_sub_rpow_le_of_le hfε_nn hfε_le (by linarith) ht_pos
  have hgε_sq_le : ∀ x, gε x ^ 2 ≤ T₃ x := fun x ↦ by
    simp only [gε, mul_pow, T₃]; exact mul_le_mul_of_nonneg_right (hfε_2q x) (sq_nonneg _)
  have hgε_grad_pt : ∀ x ∈ ball o R, (1 / 2 : ℝ) * ‖mgradient I gε x‖ ^ 2 ≤
      Uε.indicator (fun y ↦ q ^ 2 * T₂ y) x + T₆ x := fun x hx ↦ by
    by_cases hxU : x ∈ Uε
    · rw [Set.indicator_of_mem hxU, hmgrad_gε x hxU]
      set u := (q * fε x ^ (q - 1) * η x) • mgradient I f x
      set v := fε x ^ q • mgradient I η x
      have htri : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
        linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2, sq_nonneg (‖u‖ - ‖v‖)]
      have hfε_nn : 0 ≤ fε x := le_max_right _ _
      have hfε_le : fε x ≤ f x := max_le (by linarith) (sq_nonneg _)
      have hterm1 : ‖u‖ ^ 2 ≤ q ^ 2 * T₂ x := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, mul_pow]
        have hpow : (fε x ^ (q - 1)) ^ 2 = fε x ^ ((α₀ + p / 2 - 2) + (t - 1)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hfε_nn]; congr 1; dsimp only [q]; ring
        have hle := rpow_sub_rpow_le_of_le hfε_nn hfε_le
          (by linarith : 0 < α₀ + p / 2 - 2) (by linarith : 0 < t - 1)
        rw [← hpow] at hle; simp only [T₂]
        calc q ^ 2 * (fε x ^ (q - 1)) ^ 2 * η x ^ 2 * ‖mgradient I f x‖ ^ 2
            ≤ q ^ 2 * (f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1)) * η x ^ 2 *
                ‖mgradient I f x‖ ^ 2 := by gcongr
          _ = q ^ 2 * (f x ^ (α₀ + p / 2 - 2) * fε x ^ (t - 1) *
                ‖mgradient I f x‖ ^ 2 * η x ^ 2) := by ring
      have hterm2 : ‖v‖ ^ 2 ≤ T₆ x := by
        dsimp only [v, T₆]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (hfε_2q x) (sq_nonneg _)
      linarith
    · rw [Set.indicator_of_notMem hxU, zero_add]
      have hg0 : gε =ᶠ[𝓝 x] 0 := by
        have hV_open : IsOpen {y ∈ ball o R | f y < 3 * ε / 4} :=
          hf_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
        filter_upwards [hV_open.mem_nhds ⟨hx, by linarith [not_lt.mp fun hlt ↦ hxU ⟨hx, hlt⟩]⟩]
          with y hy
        simp [gε, fε, max_eq_right (by linarith [hy.2] : f y - ε ≤ 0),
          Real.zero_rpow (zero_lt_one.trans hq_gt1).ne']
      rw [mgradient_eq_zero_iff.mpr (hg0.mvfderiv_eq.trans mvfderiv_zero), norm_zero, sq, mul_zero,
        mul_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
        (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hgε_grad_int_ball : IntegrableOn (fun x ↦ ‖mgradient I gε x‖ ^ 2) (ball o R) μ :=
    ((continuous_norm_mgradient hgε_cd).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall o R) |>.mono_set ball_subset_closedBall
  have hT₂_ind_int : IntegrableOn (Uε.indicator (fun y ↦ q ^ 2 * T₂ y)) (ball o R) μ :=
    (IntegrableOn.integrable_indicator (hT₂_int_Uε.const_mul (q ^ 2))
      hUε_open.measurableSet).integrableOn
  have hgε_grad_bound : (1 / 2 : ℝ) * ∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ ≤
      q ^ 2 * ∫ x in Uε, T₂ x ∂μ + ∫ x in ball o R, T₆ x ∂μ := by
    have hmono := setIntegral_mono_on (hgε_grad_int_ball.const_mul (1 / 2 : ℝ))
      (hT₂_ind_int.add hT₆_int_ball) isOpen_ball.measurableSet hgε_grad_pt
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_const_mul, integral_add hT₂_ind_int hT₆_int_ball,
      setIntegral_indicator hUε_open.measurableSet, inter_eq_right.mpr hUε_sub,
      integral_const_mul] at hmono
  have hgε_sq_bound : ∫ x in ball o R, gε x ^ 2 ∂μ ≤ ∫ x in ball o R, T₃ x ∂μ :=
    setIntegral_mono_on ((hgε_cd.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall o R) |>.mono_set ball_subset_closedBall)
      hT₃_int_ball isOpen_ball.measurableSet fun x _ ↦ hgε_sq_le x
  have hsob := saloffCoste_sobolev_ball hn hκ hRic o hR hgε_cd hgε_sub_ball
  have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos μ o hR).ne' hμ_ball_lt.ne
  have hC₃_pos : 0 < C₃ := pLaplaceMoserC3_pos hp hα₀
  have hV_cancel : V ^ (2 / ν) * V ^ (-(2 / ν)) = 1 := by
    rw [← Real.rpow_add hV_pos, add_neg_cancel, Real.rpow_zero]
  have hR_cancel : R ^ (-2 : ℝ) * R ^ (2 : ℕ) = 1 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]; norm_num
  have hexp_le : Real.exp (-t₀) * Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have hc₁_le : saloffCosteExpConst n ≤ pLaplaceMoserBaseCoeff n p β C₁ :=
      (by linarith : saloffCosteExpConst n ≤ saloffCosteExpConst n + 1).trans (le_max_left _ _)
    have hmul : saloffCosteExpConst n * (1 + Real.sqrt κ * R) ≤ t₀ := by
      dsimp only [t₀]; rw [pLaplaceMoserBaseExp_def]
      exact mul_le_mul_of_nonneg_right hc₁_le (by positivity)
    linarith
  have hsob_scaled : (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
      (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C₃ / t) * (2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ + 2 * ∫ x in ball o R, T₆ x ∂μ +
        R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ) := by
    have hmul := mul_le_mul_of_nonneg_left hsob
      (by positivity : 0 ≤ (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))
    have hrew : (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(2 / ν)) * R ^ 2 *
          (∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
            R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ)) =
        (C₃ / t) * (Real.exp (-t₀) * Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R))) *
          (V ^ (2 / ν) * V ^ (-(2 / ν))) * (R ^ (-2 : ℝ) * R ^ (2 : ℕ)) *
          (∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
            R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ) := by dsimp only [V, n, ν]; ring
    rw [hrew, hV_cancel, hR_cancel, mul_one, mul_one] at hmul
    have hrhs_nn : 0 ≤ ∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
        R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ := add_nonneg
      (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hR.le _)
        (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ C₃ / t)) hrhs_nn
    rw [mul_one] at h1
    have h2 : ∫ x in ball o R, ‖mgradient I gε x‖ ^ 2 ∂μ +
        R ^ (-2 : ℝ) * ∫ x in ball o R, gε x ^ 2 ∂μ ≤
        2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ + 2 * ∫ x in ball o R, T₆ x ∂μ +
          R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ := by
      linarith [mul_le_mul_of_nonneg_left hgε_sq_bound (Real.rpow_nonneg hR.le (-2 : ℝ))]
    exact hmul.trans (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hT₂_int_nn : 0 ≤ ∫ x in Uε, T₂ x ∂μ := setIntegral_nonneg hUε_open.measurableSet fun x _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)) (sq_nonneg _)
  have hT₃_int_nn : 0 ≤ ∫ x in ball o R, T₃ x ∂μ := setIntegral_nonneg isOpen_ball.measurableSet
    fun x _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hT₆_int_nn : 0 ≤ ∫ x in ball o R, T₆ x ∂μ := setIntegral_nonneg isOpen_ball.measurableSet
    fun x _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
      (Real.rpow_nonneg (le_max_right _ _) _)) (sq_nonneg _)
  have hT₂_coeff : (C₃ / t) * (2 * q ^ 2) ≤ C₂ * t / 2 := pLaplaceT2_coeff_le hp hα₀ (by linarith)
  have hC₄_coeff : 4 * (p + 1) ^ 2 / (C₂ * t) + 2 * (C₃ / t) ≤ C₄ / t :=
    pLaplaceMoserC4_coeff_le hp hα₀ ht_pos
  have hC₅_coeff : 2 * ((n : ℝ) - 1) * κ + (C₃ / t) * R ^ (-2 : ℝ) ≤ C₅ * t₀ ^ 2 / R ^ 2 :=
    pLaplaceMoserC5_coeff_le hn hp hα₀ hκ hR ht
  have hstep1 : (C₃ / t) * (2 * q ^ 2 * ∫ x in Uε, T₂ x ∂μ +
        2 * ∫ x in ball o R, T₆ x ∂μ + R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ) ≤
      (C₂ * t / 2) * ∫ x in Uε, T₂ x ∂μ + 2 * (C₃ / t) * ∫ x in ball o R, T₆ x ∂μ +
        (C₃ / t) * R ^ (-2 : ℝ) * ∫ x in ball o R, T₃ x ∂μ := by
    linarith [mul_le_mul_of_nonneg_right hT₂_coeff hT₂_int_nn]
  have hstep2' : β * ∫ x in ball o R, T₁ x ∂μ + (C₂ * t / 2) * ∫ x in Uε, T₂ x ∂μ ≤
      2 * ((n : ℝ) - 1) * κ * ∫ x in ball o R, T₃ x ∂μ +
        (4 * (p + 1) ^ 2 / (C₂ * t)) * ∫ x in ball o R, T₆ x ∂μ := hstep2
  have hmain : β * ∫ x in ball o R, T₁ x ∂μ +
      (C₃ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
        (∫ x in ball o R, |gε x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      (C₅ * t₀ ^ 2 / R ^ 2) * ∫ x in ball o R, T₃ x ∂μ +
        (C₄ / t) * ∫ x in ball o R, T₆ x ∂μ := by
    linarith [hsob_scaled.trans hstep1, hstep2', mul_le_mul_of_nonneg_right hC₅_coeff hT₃_int_nn,
      mul_le_mul_of_nonneg_right hC₄_coeff hT₆_int_nn]
  simpa only [T₁, T₃, T₆, gε, q, C₃, C₄, C₅] using hmain

omit [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [LindelofSpace M] in
private lemma tendsto_integral_f_rpow_fε_mul
    {μ : Measure M} {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hμU : μ U < ⊤) {f : M → ℝ} (hf : ContinuousOn f U) (hf_nn : ∀ x, 0 ≤ f x)
    {ε : ℕ → ℝ} (hε_pos : ∀ m, 0 < ε m) (hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)))
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) {h : M → ℝ} (hh_cont : ContinuousOn h U)
    (hh_van : ∀ x ∈ U \ K, h x = 0) :
    let fε : ℕ → M → ℝ := fun m y ↦ max (f y - ε m) 0
    Tendsto (fun m ↦ ∫ x in U, f x ^ r * fε m x ^ t * h x ^ 2 ∂μ)
      atTop (𝓝 (∫ x in U, f x ^ (r + t) * h x ^ 2 ∂μ)) := by
  intro fε
  have hdom : IntegrableOn (fun x ↦ f x ^ (r + t) * h x ^ 2) U μ :=
    integrableOn_of_continuousOn_compact_support hU hK hKU hμU
      ((hf.rpow_const fun _ _ ↦ Or.inr (add_pos hr ht).le).mul (hh_cont.pow 2))
      fun x hx ↦ by simp [hh_van x hx]
  have haes : ∀ m, AEStronglyMeasurable (fun x ↦ f x ^ r * fε m x ^ t * h x ^ 2)
      (μ.restrict U) := fun m ↦
    (((hf.rpow_const fun _ _ ↦ Or.inr hr.le).mul
      (((hf.sub continuousOn_const).sup continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr ht.le)).mul (hh_cont.pow 2)).aestronglyMeasurable hU.measurableSet
  refine tendsto_integral_of_dominated_convergence _ haes hdom (fun m ↦
    Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · have hnn : 0 ≤ fε m x := le_max_right _ _
    have hle : fε m x ≤ f x := max_le (by linarith [hε_pos m]) (hf_nn x)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hf_nn x) _)
      (Real.rpow_nonneg hnn _)) (sq_nonneg _))]
    have hpow : f x ^ r * fε m x ^ t ≤ f x ^ (r + t) := by
      rw [← rpow_mul_rpow_eq_add_nonneg (hf_nn x) hr ht]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hle ht.le)
        (Real.rpow_nonneg (hf_nn x) _)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  · have hfε_lim : Tendsto (fun m ↦ fε m x) atTop (𝓝 (f x)) := by
      have h1 := ((tendsto_const_nhds (x := f x)).sub hε_lim).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [sub_zero, max_eq_left (hf_nn x)] at h1
    have h2 := ((hfε_lim.rpow_const (Or.inr ht.le)).const_mul (f x ^ r)).mul_const (h x ^ 2)
    rwa [rpow_mul_rpow_eq_add_nonneg (hf_nn x) hr ht] at h2

/-- **Linearized `p`-Laplace Caccioppoli–Saloff-Coste integral inequality on geodesic balls.**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`), let `p > 1`, `3 / 2 ≤ α₀`, `0 < β`, `C₁ : ℝ`, `o : M`, and `0 < R`, and suppose `w` is
`C¹` on `B(o, R)` such that at every point `x ∈ B(o, R)` with `0 < ‖∇w(x)‖²`, `w` is `C³` at `x`,
`f = ‖∇w‖²` is `C²` at `x`, and
`β * f(x)² - (n - 1) * κ * f(x) - (C₁ / 2) * ‖∇f(x)‖ * f(x)^(1 / 2) ≤`
`f(x)^(2 - α₀ - p / 2) / (2 * α₀) * ℒ_w(f ^ α₀)(x)`.
Then for every nonnegative `C¹` cutoff `η` with `tsupport η ⊆ B(o, R)` and every
`t ≥ pLaplaceMoserBaseExp n p β C₁ κ R`, the weighted local Sobolev gradient integral inequality
holds without requiring global `W^{2, 2}_{loc}` regularity across `{∇w = 0}`. -/
theorem pLaplace_caccioppoli_saloffCoste_ball
    (hn : 2 ≤ Module.finrank ℝ E) {p α₀ β C₁ κ R t : ℝ}
    (hp : 1 < p) (hα₀ : 3 / 2 ≤ α₀) (hβ : 0 < β)
    (hκ : 0 ≤ κ) (hR : 0 < R)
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
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ ball o R)
    (ht : pLaplaceMoserBaseExp (Module.finrank ℝ E) p β C₁ κ R ≤ t) :
    let n := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (ball o R)
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let t₀ : ℝ := pLaplaceMoserBaseExp n p β C₁ κ R
    β * ∫ x in ball o R, f x ^ (α₀ + p / 2 + t) * η x ^ 2 ∂μ +
        (pLaplaceMoserC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in ball o R,
              (f x ^ ((α₀ + t - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ) ^
            ((ν - 2) / ν) ≤
      (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + t - 1) * η x ^ 2 ∂μ +
        (pLaplaceMoserC4 p / t) *
          ∫ x in ball o R, f x ^ (α₀ + p / 2 + t - 1) * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n ν μ V f t₀
  have : ProperSpace M := properSpace_of_completeSpace I
  have hν : (3 : ℝ) ≤ ν := by dsimp only [ν]; exact_mod_cast three_le_saloffCosteDim hn
  have ht₀_ge2 : 2 ≤ t₀ := two_le_pLaplaceMoserBaseExp hR.le
  have ht_pos : 0 < t := by linarith
  set q : ℝ := (α₀ + t - 1) / 2 + p / 4
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hf_cont : ContinuousOn f (ball o R) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn isOpen_ball hw₁
  have hgrad_η_cont : Continuous (fun y ↦ ‖mgradient I η y‖) := continuous_norm_mgradient hη
  have hKη_compact : IsCompact (tsupport η) :=
    (isCompact_closedBall o R).of_isClosed_subset (isClosed_tsupport η)
      (hη_supp.trans ball_subset_closedBall)
  have hμ_ball_lt : μ (ball o R) < ⊤ := measure_ball_lt_top
  set ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  set fε : ℕ → M → ℝ := fun m y ↦ max (f y - ε m) 0
  have hε_pos : ∀ m, 0 < ε m := fun m ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    simpa only [ε, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1)) atTop _)
  have hvan_η : ∀ x ∈ ball o R \ tsupport η, η x = 0 := fun _ hx ↦
    image_eq_zero_of_notMem_tsupport hx.2
  have hvan_gη : ∀ x ∈ ball o R \ tsupport η, ‖mgradient I η x‖ = 0 := fun _ hx ↦ by
    rw [mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx.2).mvfderiv_eq.trans
      mvfderiv_zero), norm_zero]
  have hlim1 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2) ht_pos
    hη.continuous.continuousOn hvan_η
  have hlim3 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
    hη.continuous.continuousOn hvan_η
  rw [show α₀ + p / 2 - 1 + t = α₀ + p / 2 + t - 1 by ring] at hlim3
  have hlim4 := tendsto_integral_f_rpow_fε_mul isOpen_ball hKη_compact hη_supp hμ_ball_lt
    hf_cont (fun _ ↦ sq_nonneg _) hε_pos hε_lim (by linarith : 0 < α₀ + p / 2 - 1) ht_pos
    hgrad_η_cont.continuousOn hvan_gη
  rw [show α₀ + p / 2 - 1 + t = α₀ + p / 2 + t - 1 by ring] at hlim4
  have hsob_exp_pos : 0 < 2 * ν / (ν - 2) := div_pos (by linarith) (by linarith)
  have hdom2 : IntegrableOn (fun x ↦ (f x ^ q * η x) ^ (2 * ν / (ν - 2))) (ball o R) μ :=
    integrableOn_of_continuousOn_compact_support isOpen_ball hKη_compact hη_supp hμ_ball_lt
      (((hf_cont.rpow_const fun _ _ ↦ Or.inr hq_pos.le).mul hη.continuous.continuousOn).rpow_const
        fun _ _ ↦ Or.inr hsob_exp_pos.le)
      fun x hx ↦ by simp [hvan_η x hx, Real.zero_rpow hsob_exp_pos.ne']
  have haes2 : ∀ m, AEStronglyMeasurable
      (fun x ↦ |fε m x ^ q * η x| ^ (2 * ν / (ν - 2))) (μ.restrict (ball o R)) :=
    fun m ↦ (((((hf_cont.sub continuousOn_const).sup continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr hq_pos.le).mul hη.continuous.continuousOn).abs.rpow_const
        fun _ _ ↦ Or.inr hsob_exp_pos.le).aestronglyMeasurable isOpen_ball.measurableSet
  have hlim2_int : Tendsto (fun m ↦ ∫ x in ball o R, |fε m x ^ q * η x| ^ (2 * ν / (ν - 2)) ∂μ)
      atTop (𝓝 (∫ x in ball o R, (f x ^ q * η x) ^ (2 * ν / (ν - 2)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ haes2 hdom2 (fun m ↦
      Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hfε_nn : 0 ≤ fε m x := le_max_right _ _
      have hnn : 0 ≤ fε m x ^ q * η x := mul_nonneg (Real.rpow_nonneg hfε_nn _) (hη_nn x)
      rw [abs_of_nonneg hnn]
      exact Real.rpow_le_rpow hnn (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hfε_nn (max_le (by linarith [hε_pos m]) (sq_nonneg _)) hq_pos.le)
        (hη_nn x)) hsob_exp_pos.le
    · have hfε_lim : Tendsto (fun m ↦ fε m x) atTop (𝓝 (f x)) := by
        have h1 := ((tendsto_const_nhds (x := f x)).sub hε_lim).max (tendsto_const_nhds (x := 0))
        rwa [sub_zero, max_eq_left (sq_nonneg _)] at h1
      have h1 := ((hfε_lim.rpow_const (Or.inr hq_pos.le)).mul_const (η x)).abs.rpow_const
        (Or.inr hsob_exp_pos.le)
      rwa [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hη_nn x))] at h1
  have hlim2 := hlim2_int.rpow_const (p := (ν - 2) / ν)
    (Or.inr (div_nonneg (by linarith) (by linarith)))
  exact le_of_tendsto_of_tendsto' ((hlim1.const_mul β).add
      (hlim2.const_mul ((pLaplaceMoserC3 p α₀ / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ))))
    ((hlim3.const_mul (pLaplaceMoserC5 n p α₀ * t₀ ^ 2 / R ^ 2)).add
      (hlim4.const_mul (pLaplaceMoserC4 p / t)))
    fun m ↦ caccioppoli_eps hn hp hα₀ hβ hκ hR (hε_pos m) hRic o hw₁ hpt hη hη_nn hη_supp ht

end CaccioppoliBall

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/- Concrete `[Nontrivial]` non-vacuity witness for `pLaplace_caccioppoli_saloffCoste_ball` on
`EuclideanSpace ℝ (Fin 2)` at the sharp endpoint `α₀ = 3 / 2` with `p = 2`, `β = 1 / 2`, `C₁ = 0`,
`κ = 0`, `o = 0`, `R = 1`, quadratic potential `w y = ‖y‖ ^ 2` (which has an interior critical
point at `0` and strictly positive gradient norm at `EuclideanSpace.single 0 (1 / 4)`), and a
smooth radial cutoff `η` equal to `1` on `closedBall 0 (1 / 2)`. -/
example :
    let _ : IsContinuousRiemannianBundle E₂ (fun x : E₂ ↦ TangentSpace I₂ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := ∞)
    let μ := TauCeti.riemannianVolume I₂ E₂
    let V := μ.real (ball (0 : E₂) 1)
    let t₀ := pLaplaceMoserBaseCoeff 2 2 (1 / 2) 0
    ∃ (w η : E₂ → ℝ) (x₁ : E₂),
      x₁ ∈ ball (0 : E₂) 1 ∧ mgradient I₂ w 0 = 0 ∧ 0 < ‖mgradient I₂ w x₁‖ ^ 2 ∧ η x₁ = 1 ∧
      (1 / 2 : ℝ) * ∫ x in ball (0 : E₂) 1,
          (‖mgradient I₂ w x‖ ^ 2) ^ ((5 : ℝ) / 2 + t₀) * η x ^ 2 ∂μ +
        (pLaplaceMoserC3 2 (3 / 2) / t₀) * Real.exp (-t₀) * V ^ ((1 : ℝ) / 2) *
          (∫ x in ball (0 : E₂) 1,
              ((‖mgradient I₂ w x‖ ^ 2) ^ ((t₀ + 3 / 2) / 2) * η x) ^ 4 ∂μ) ^ ((1 : ℝ) / 2) ≤
      (pLaplaceMoserC5 2 2 (3 / 2) * t₀ ^ 2) *
          ∫ x in ball (0 : E₂) 1, (‖mgradient I₂ w x‖ ^ 2) ^ ((3 : ℝ) / 2 + t₀) * η x ^ 2 ∂μ +
        (38 / t₀) * ∫ x in ball (0 : E₂) 1,
          (‖mgradient I₂ w x‖ ^ 2) ^ ((3 : ℝ) / 2 + t₀) * ‖mgradient I₂ η x‖ ^ 2 ∂μ := by
  intro _ μ V t₀
  let w : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w := (contDiff_norm_sq ℝ).contMDiff
  have hinner_gw : ∀ (y : E₂) (v : TangentSpace I₂ y),
      inner ℝ (mgradient I₂ w y) v = 2 * inner ℝ y (id (α := E₂) v) := fun y v ↦ by
    have hfd : HasFDerivAt (fun z : E₂ ↦ inner ℝ z z) ((innerSL ℝ y) + (innerSL ℝ y)) y := by
      refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
      ext u; simp [fderivInnerCLM_apply, real_inner_comm]
    have heq : w = fun z : E₂ ↦ inner ℝ z z := funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [inner_mgradient, mvfderiv_eq_fderiv, heq, hfd.fderiv]
    let vE : E₂ := id (α := E₂) v
    change inner ℝ y vE + inner ℝ y vE = 2 * inner ℝ y vE; ring
  have hu_eq : ∀ y : E₂, id (α := E₂) (mgradient I₂ w y) = (2 : ℝ) • y := fun y ↦
    ext_inner_right ℝ fun (z : E₂) ↦ by
      rw [show inner ℝ (id (α := E₂) (mgradient I₂ w y)) z = 2 * inner ℝ y z from hinner_gw y z,
        real_inner_smul_left]
  have hf_eq : ∀ y : E₂, ‖mgradient I₂ w y‖ ^ 2 = 4 * ‖y‖ ^ 2 := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_gw y (mgradient I₂ w y), hu_eq y,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  obtain ⟨η, hη_smooth, -, hη_01, hη_one, hη_supp, -⟩ :=
    exists_smooth_radial_bump_ball (I := I₂) (0 : E₂) (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
  have hη_cd1 : ContMDiff I₂ 𝓘(ℝ) 1 η := hη_smooth.of_le (by simp)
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
    intro x hx hfx
    have hw3 : ContMDiffAt I₂ 𝓘(ℝ) 3 w x := (hw_smooth.of_le (by simp)).contMDiffAt
    have hf2 : ContMDiffAt I₂ 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x := by
      simp_rw [hf_eq]; exact contMDiffAt_const.mul ((hw_smooth.of_le (by simp)).contMDiffAt)
    refine ⟨hw3, hf2, ?_⟩
    have hg_ne : mgradient I₂ w x ≠ 0 := fun h0 ↦ by simp [h0] at hfx
    have hboch := div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le (I := I₂) (M := E₂)
      (by simp) one_lt_two (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hw3 hg_ne
    dsimp only at hboch; rw [ricciTensor_leviCivitaConnection_model_space x] at hboch
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, LinearMap.zero_apply, hΔp_const,
      mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
      show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hboch
    have hnorm_lt : ‖x‖ < 1 := by simpa using hx
    have hfx_lt : ‖mgradient I₂ w x‖ ^ 2 < 4 := by rw [hf_eq x]; nlinarith [norm_nonneg x]
    set A := normalizedHessianGrad I₂ w x
    have hquad : (8 : ℝ) ≤ (2 * (3 / 2 : ℝ) - 1) * (2 - 1) * A ^ 2 +
        1 / ((2 : ℝ) - 1) * (4 - (2 - 1) * A) ^ 2 := by nlinarith [sq_nonneg (A - 4 / 3)]
    have hlhs_le : (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 ≤ 8 := by
      nlinarith [sq_nonneg (‖mgradient I₂ w x‖ ^ 2)]
    have h0sub : (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 -
        ((Module.finrank ℝ E₂ : ℝ) - 1) * 0 * (‖mgradient I₂ w x‖ ^ 2) -
        (0 / 2) * ‖mgradient I₂ (fun y ↦ ‖mgradient I₂ w y‖ ^ 2) x‖ *
          (‖mgradient I₂ w x‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (1 / 2 : ℝ) * (‖mgradient I₂ w x‖ ^ 2) ^ 2 := by ring
    rw [h0sub]; linarith
  have hcacc := pLaplace_caccioppoli_saloffCoste_ball (I := I₂) (M := E₂)
    (by simp) one_lt_two (le_refl (3 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
    le_rfl zero_lt_one hRic 0 (hw_smooth.of_le (by simp)).contMDiffOn hpt
    hη_cd1 (fun y ↦ (hη_01 y).1) hη_supp le_rfl
  dsimp only at hcacc
  have hexp1 : (3 / 2 : ℝ) + 2 / 2 + t₀ = 5 / 2 + t₀ := by ring
  have hexp2 : (5 / 2 : ℝ) + t₀ - 1 = 3 / 2 + t₀ := by ring
  have hexp3 : ((3 / 2 : ℝ) + t₀ - 1) / 2 + 1 / 2 = (t₀ + 3 / 2) / 2 := by ring
  have hexp4 : (2 : ℝ) / 4 = 1 / 2 := by norm_num
  have hexp5 : ((4 : ℝ) - 2) / 4 = 1 / 2 := by norm_num
  have hpow4 : ∀ a : ℝ, a ^ ((2 : ℝ) * 4 / (4 - 2)) = a ^ (4 : ℕ) := fun a ↦ by
    rw [show (2 : ℝ) * 4 / (4 - 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  dsimp only [t₀] at hexp1 hexp2 hexp3
  simp only [finrank_euclideanSpace_fin, saloffCosteDim_two, Nat.cast_ofNat,
    pLaplaceMoserBaseExp_zero_kappa, pLaplaceMoserC4_two, Real.one_rpow, mul_one,
    one_pow, div_one, hexp1, hexp4, hexp5, hpow4] at hcacc
  simp only [hexp2, hexp3] at hcacc
  let x₁ : E₂ := EuclideanSpace.single 0 (1 / 4 : ℝ)
  have hx₁_sq : ‖x₁‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [x₁]; norm_num
  have hx₁_norm : ‖x₁‖ = 1 / 4 := by nlinarith [norm_nonneg x₁]
  have hx₁_ball : x₁ ∈ ball (0 : E₂) 1 := by rw [mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hx₁_cball : x₁ ∈ closedBall (0 : E₂) (1 / 2) := by
    rw [mem_closedBall, dist_zero_right, hx₁_norm]; norm_num
  have hgw0 : mgradient I₂ w 0 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hf_eq 0, norm_zero]; ring))
  refine ⟨w, η, x₁, hx₁_ball, hgw0, ?_, hη_one x₁ hx₁_cball, hcacc⟩
  rw [hf_eq x₁, hx₁_norm]; norm_num

end Witness

end RiemannianGeometry
