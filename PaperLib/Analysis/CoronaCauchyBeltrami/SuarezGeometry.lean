module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezInterpolation

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Pseudohyperbolic Geometry and Finite Blaschke Division on the Unit Disc

This module develops two self-contained, (under standard Lean axioms) analytic tools on $B(0, 1)
\subset \mathbb{C}$
used in Suárez's perturbation theorem:

1. **Involutive Möbius automorphisms and pseudohyperbolic geometry**: the involution
   `Complex.discMobius a z = (a - z) / (1 - conj a * z)`, its invariance of
   `TauCeti.pseudoHyperbolicExpr`, the sharp hyperbolic triangle inequality
   `Complex.pseudoHyperbolicExpr_triangle_strong`, and boundary-distance comparisons on
   pseudohyperbolic discs.
2. **Finite Blaschke division**: removable-singularity division (`dslope` + Maximum Modulus
   Principle) giving $\|f(w)\| \le M \prod_{a \in F} \rho(w, a)$ and
   $\sum_{a \in F} (1 - \rho(w, a)^2) \le 2 \log(M / \eta)$ whenever $\|f\| \le M$,
   $\|f(w)\| \ge \eta > 0$, and $F$ is a finite set of zeros of $f$.

## Main declarations

- `Complex.discMobius`, `Complex.discMobius_apply_zero`, `Complex.discMobius_invol`,
  `Complex.discMobius_mem_ball`, `Complex.one_sub_norm_sq_discMobius`
- `Complex.one_sub_pseudoHyperbolicExpr_sq`, `Complex.pseudoHyperbolicExpr_discMobius`,
  `Complex.pseudoHyperbolicExpr_discMobius_left`, `Complex.pseudoHyperbolicExpr_triangle_strong`,
  `Complex.norm_and_dist_bounds_of_pseudoHyperbolicExpr_le`
- `Complex.exists_hInfty_div_blaschkeFactor`,
  `Complex.norm_le_mul_prod_pseudoHyperbolicExpr_of_zeros`,
  `Complex.sum_one_sub_pseudoHyperbolicExpr_sq_le_two_log`
-/

@[expose] public section

open Set Metric Filter
open scoped ComplexConjugate Topology

namespace Complex

section PseudohyperbolicGeometry

/-- Involutive Möbius automorphism $\varphi_a(z) := \frac{a - z}{1 - \bar{a} z}$ of the unit
disc $B(0, 1)$. -/
noncomputable def discMobius (a z : ℂ) : ℂ :=
  (a - z) / (1 - starRingEnd ℂ a * z)

/-- Definitional unfolding of `Complex.discMobius`. -/
theorem discMobius_def (a z : ℂ) :
    discMobius a z = (a - z) / (1 - starRingEnd ℂ a * z) := rfl

/-- Evaluation at $0$: `discMobius a 0 = a`. -/
@[simp]
theorem discMobius_apply_zero (a : ℂ) : discMobius a 0 = a := by
  simp [discMobius]

/-- Evaluation at $a$: `discMobius a a = 0`. -/
@[simp]
theorem discMobius_self (a : ℂ) : discMobius a a = 0 := by
  simp [discMobius]

/-- Nonvanishing of the denominator $1 - \bar{a} z$ when $\|a\| < 1$ and $\|z\| \le 1$. -/
private lemma discMobius_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - starRingEnd ℂ a * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz ha

/-- Norm of `discMobius a z` equals the pseudohyperbolic distance $\rho(a, z)$. -/
theorem norm_discMobius (a z : ℂ) :
    ‖discMobius a z‖ = TauCeti.pseudoHyperbolicExpr a z := by
  rw [discMobius_def, norm_div, TauCeti.pseudoHyperbolicExpr_comm,
    TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, norm_sub_rev]

/-- Identity $1 - \rho(z, w)^2 = \frac{(1 - \|z\|^2)(1 - \|w\|^2)}{\|1 - \bar{w} z\|^2}$ for
$z, w \in B(0, 1)$. -/
theorem one_sub_pseudoHyperbolicExpr_sq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - TauCeti.pseudoHyperbolicExpr z w ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - starRingEnd ℂ w * z‖ ^ 2 := by
  have hden_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
    one_sub_div (pow_ne_zero 2 hden_pos.ne')]
  congr 1
  exact TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w

/-- Identity $1 - \|\varphi_a(z)\|^2 = \frac{(1 - \|a\|^2)(1 - \|z\|^2)}{\|1 - \bar{a} z\|^2}$. -/
theorem one_sub_norm_sq_discMobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖discMobius a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  rw [norm_discMobius, TauCeti.pseudoHyperbolicExpr_comm, one_sub_pseudoHyperbolicExpr_sq hz ha,
    mul_comm (1 - ‖z‖ ^ 2)]

/-- `discMobius a` maps $B(0, 1)$ into $B(0, 1)$ for $\|a\| < 1$. -/
theorem discMobius_mem_ball {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    discMobius a z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_discMobius]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one ha (mem_ball_zero_iff.mp hz)

/-- Involution property $\varphi_a(\varphi_a(z)) = z$ for $\|a\| < 1$ and $\|z\| \le 1$. -/
theorem discMobius_invol {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    discMobius a (discMobius a z) = z := by
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 := discMobius_denom_ne_zero ha hz
  have ha1 : (1 : ℂ) - starRingEnd ℂ a * a ≠ 0 := by
    have hre : ((1 : ℂ) - starRingEnd ℂ a * a).re = 1 - ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re]
    intro h0
    rw [h0, Complex.zero_re] at hre
    nlinarith [norm_nonneg a]
  dsimp only [discMobius]
  have hden2 : 1 - starRingEnd ℂ a * ((a - z) / (1 - starRingEnd ℂ a * z)) =
      (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [eq_div_iff hden, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  have hnum2 : a - (a - z) / (1 - starRingEnd ℂ a * z) =
      z * (1 - starRingEnd ℂ a * a) / (1 - starRingEnd ℂ a * z) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hnum2, hden2, div_div_div_cancel_right₀ hden, mul_div_cancel_right₀ _ ha1]

/-- Invariance of the pseudohyperbolic distance under `discMobius a`. -/
theorem pseudoHyperbolicExpr_discMobius {a u v : ℂ}
    (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    TauCeti.pseudoHyperbolicExpr (discMobius a u) (discMobius a v) =
      TauCeti.pseudoHyperbolicExpr u v := by
  have hdu : 1 - starRingEnd ℂ a * u ≠ 0 := discMobius_denom_ne_zero ha hu.le
  have hdv : 1 - starRingEnd ℂ a * v ≠ 0 := discMobius_denom_ne_zero ha hv.le
  have hdv_c : 1 - a * starRingEnd ℂ v ≠ 0 := by
    have h1 : starRingEnd ℂ (1 - starRingEnd ℂ a * v) = 1 - a * starRingEnd ℂ v := by simp
    rw [← h1]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hdv
  have ha1 : (1 : ℂ) - a * starRingEnd ℂ a ≠ 0 := by
    have hre : ((1 : ℂ) - a * starRingEnd ℂ a).re = 1 - ‖a‖ ^ 2 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re]
    intro h0
    rw [h0, Complex.zero_re] at hre
    nlinarith [norm_nonneg a]
  have hnum : discMobius a u - discMobius a v =
      (1 - a * starRingEnd ℂ a) * (v - u) /
        ((1 - starRingEnd ℂ a * u) * (1 - starRingEnd ℂ a * v)) := by
    dsimp only [discMobius]
    rw [div_sub_div _ _ hdu hdv]
    congr 1
    ring
  have hden : 1 - starRingEnd ℂ (discMobius a v) * discMobius a u =
      (1 - a * starRingEnd ℂ a) * (1 - starRingEnd ℂ v * u) /
        ((1 - a * starRingEnd ℂ v) * (1 - starRingEnd ℂ a * u)) := by
    have hconj : starRingEnd ℂ (discMobius a v) =
        (starRingEnd ℂ a - starRingEnd ℂ v) / (1 - a * starRingEnd ℂ v) := by
      dsimp only [discMobius]
      simp
    rw [hconj]
    dsimp only [discMobius]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hdv_c hdu)]
    congr 1
    ring
  have hnorm_eq : ‖1 - starRingEnd ℂ a * v‖ = ‖1 - a * starRingEnd ℂ v‖ := by
    have h1 : starRingEnd ℂ (1 - starRingEnd ℂ a * v) = 1 - a * starRingEnd ℂ v := by simp
    rw [← h1, Complex.norm_conj]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
    hnum, hden, norm_div, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_eq,
    norm_sub_rev v u, mul_comm ‖1 - a * starRingEnd ℂ v‖ ‖1 - starRingEnd ℂ a * u‖]
  have hna : ‖(1 : ℂ) - a * starRingEnd ℂ a‖ ≠ 0 := norm_ne_zero_iff.mpr ha1
  have hnu : ‖1 - starRingEnd ℂ a * u‖ ≠ 0 := norm_ne_zero_iff.mpr hdu
  have hnv : ‖1 - a * starRingEnd ℂ v‖ ≠ 0 := norm_ne_zero_iff.mpr hdv_c
  rw [div_div_div_cancel_right₀ (mul_ne_zero hnu hnv), mul_div_mul_left _ _ hna]

/-- Pseudohyperbolic distance from $a$ to `discMobius a u` equals $\|u\|$. -/
theorem pseudoHyperbolicExpr_discMobius_left {a u : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ < 1) :
    TauCeti.pseudoHyperbolicExpr a (discMobius a u) = ‖u‖ := by
  calc TauCeti.pseudoHyperbolicExpr a (discMobius a u)
      = TauCeti.pseudoHyperbolicExpr (discMobius a 0) (discMobius a u) := by
          rw [discMobius_apply_zero]
    _ = TauCeti.pseudoHyperbolicExpr 0 u :=
          pseudoHyperbolicExpr_discMobius ha (by simp) hu
    _ = ‖u‖ := TauCeti.pseudoHyperbolicExpr_zero_left u

/-- Sharp hyperbolic triangle inequality for `TauCeti.pseudoHyperbolicExpr` on $B(0, 1)$. -/
theorem pseudoHyperbolicExpr_triangle_strong {z w ζ : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (hζ : ‖ζ‖ < 1) :
    TauCeti.pseudoHyperbolicExpr z w ≤
      (TauCeti.pseudoHyperbolicExpr z ζ + TauCeti.pseudoHyperbolicExpr ζ w) /
        (1 + TauCeti.pseudoHyperbolicExpr z ζ * TauCeti.pseudoHyperbolicExpr ζ w) := by
  let u := discMobius ζ z
  let v := discMobius ζ w
  have hu : ‖u‖ < 1 := mem_ball_zero_iff.mp (discMobius_mem_ball hζ (mem_ball_zero_iff.mpr hz))
  have hv : ‖v‖ < 1 := mem_ball_zero_iff.mp (discMobius_mem_ball hζ (mem_ball_zero_iff.mpr hw))
  have hu_eq : ‖u‖ = TauCeti.pseudoHyperbolicExpr z ζ := by
    rw [norm_discMobius, TauCeti.pseudoHyperbolicExpr_comm]
  have hv_eq : ‖v‖ = TauCeti.pseudoHyperbolicExpr ζ w := norm_discMobius ζ w
  have hzw : TauCeti.pseudoHyperbolicExpr z w = TauCeti.pseudoHyperbolicExpr u v := by
    rw [← discMobius_invol hζ hz.le, ← discMobius_invol hζ hw.le,
      pseudoHyperbolicExpr_discMobius hζ hu hv]
  rw [hzw, ← hu_eq, ← hv_eq]
  have hden_le : ‖1 - starRingEnd ℂ v * u‖ ≤ 1 + ‖u‖ * ‖v‖ := by
    calc ‖1 - starRingEnd ℂ v * u‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ v * u‖ := norm_sub_le _ _
      _ = 1 + ‖u‖ * ‖v‖ := by rw [norm_one, norm_mul, Complex.norm_conj, mul_comm]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ v * u‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hu.le hv
  have h1_pos : 0 < 1 + ‖u‖ * ‖v‖ := by positivity
  have hsq_ge : (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / (1 + ‖u‖ * ‖v‖) ^ 2 ≤
      1 - TauCeti.pseudoHyperbolicExpr u v ^ 2 := by
    rw [one_sub_pseudoHyperbolicExpr_sq hu hv]
    have hnum_nn : 0 ≤ (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) :=
      mul_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg u]))
        (sub_nonneg.mpr (by nlinarith [norm_nonneg v]))
    exact div_le_div_of_nonneg_left hnum_nn (pow_pos hden_pos 2)
      (pow_le_pow_left₀ hden_pos.le hden_le 2)
  have hident : 1 - ((‖u‖ + ‖v‖) / (1 + ‖u‖ * ‖v‖)) ^ 2 =
      (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2) / (1 + ‖u‖ * ‖v‖) ^ 2 := by
    field_simp
    ring
  have hsq :
      TauCeti.pseudoHyperbolicExpr u v ^ 2 ≤ ((‖u‖ + ‖v‖) / (1 + ‖u‖ * ‖v‖)) ^ 2 := by
    linarith
  exact (sq_le_sq₀ (TauCeti.pseudoHyperbolicExpr_nonneg u v) (by positivity)).mp hsq

/-- Comparison of distances to the boundary and Euclidean distance on a pseudohyperbolic disc of
radius $R < 1$. -/
theorem norm_and_dist_bounds_of_pseudoHyperbolicExpr_le {z w : ℂ} {R : ℝ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hph : TauCeti.pseudoHyperbolicExpr z w ≤ R) :
    (1 - R) / (2 * (1 + R)) * (1 - ‖z‖) ≤ 1 - ‖w‖ ∧
      1 - ‖w‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) ∧
      ‖1 - starRingEnd ℂ w * z‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) ∧
      ‖z - w‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) := by
  let u := discMobius z w
  have hu : ‖u‖ < 1 := mem_ball_zero_iff.mp (discMobius_mem_ball hz (mem_ball_zero_iff.mpr hw))
  have huR : ‖u‖ ≤ R := (norm_discMobius z w).symm ▸ hph
  have hw_eq :
      1 - ‖w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 - starRingEnd ℂ z * u‖ ^ 2 := by
    have h1 := one_sub_norm_sq_discMobius hz hu
    rw [discMobius_invol hz hw.le] at h1
    exact h1
  have hden_hi : ‖1 - starRingEnd ℂ z * u‖ ≤ 1 + R := by
    calc ‖1 - starRingEnd ℂ z * u‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ z * u‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖u‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
      _ ≤ 1 + 1 * R := by nlinarith [norm_nonneg z, norm_nonneg u]
      _ = 1 + R := by ring
  have hden_lo : 1 - R ≤ ‖1 - starRingEnd ℂ z * u‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ z * u) (-(starRingEnd ℂ z * u))
    rw [show (1 - starRingEnd ℂ z * u) - (-(starRingEnd ℂ z * u)) = 1 by ring,
      norm_one, norm_neg, norm_mul, Complex.norm_conj] at htri
    nlinarith [norm_nonneg z, norm_nonneg u]
  have hden_pos : 0 < ‖1 - starRingEnd ℂ z * u‖ := by linarith
  have hz_nn : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1mR : 0 < 1 - R := sub_pos.mpr hR1
  have h1pR : 0 < 1 + R := by linarith
  have hlow : (1 - R) / (2 * (1 + R)) * (1 - ‖z‖) ≤ 1 - ‖w‖ := by
    have h1 : (1 - ‖z‖ ^ 2) * (1 - R ^ 2) / (1 + R) ^ 2 ≤ 1 - ‖w‖ ^ 2 := by
      rw [hw_eq]
      have hu2 : 1 - R ^ 2 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
      have hnum : (1 - ‖z‖ ^ 2) * (1 - R ^ 2) ≤ (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu2 hz_nn
      exact (div_le_div_of_nonneg_right hnum (pow_pos h1pR 2).le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hz_nn (by nlinarith [norm_nonneg u]))
          (pow_pos hden_pos 2) (pow_le_pow_left₀ hden_pos.le hden_hi 2))
    have h2 : (1 - R) / (1 + R) * (1 - ‖z‖) ≤ 1 - ‖w‖ ^ 2 := by
      have h3 : (1 - R) / (1 + R) * (1 - ‖z‖) ≤
          (1 - ‖z‖ ^ 2) * (1 - R ^ 2) / (1 + R) ^ 2 := by
        have : (1 - ‖z‖ ^ 2) * (1 - R ^ 2) / (1 + R) ^ 2 =
            (1 - R) / (1 + R) * ((1 + ‖z‖) * (1 - ‖z‖)) := by
          field_simp
          ring
        rw [this]
        have hpos : 0 ≤ (1 - R) / (1 + R) := by positivity
        exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z]) hpos
      exact h3.trans h1
    have h4 : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
    have h5 : (1 - R) / (2 * (1 + R)) * (1 - ‖z‖) =
        ((1 - R) / (1 + R) * (1 - ‖z‖)) / 2 := by
      rw [div_mul_eq_div_div, div_right_comm, div_mul_eq_mul_div]
    linarith
  have hw2_tight : 1 - ‖w‖ ^ 2 ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) := by
    rw [hw_eq]
    have hnum : (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) ≤ 2 * (1 - ‖z‖) := by
      have : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖u‖]
    calc (1 - ‖z‖ ^ 2) * (1 - ‖u‖ ^ 2) / ‖1 - starRingEnd ℂ z * u‖ ^ 2
        ≤ 2 * (1 - ‖z‖) / ‖1 - starRingEnd ℂ z * u‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum (pow_pos hden_pos 2).le
      _ ≤ 2 * (1 - ‖z‖) / (1 - R) ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (pow_pos h1mR 2)
            (pow_le_pow_left₀ h1mR.le hden_lo 2)
      _ = 2 / (1 - R) ^ 2 * (1 - ‖z‖) := by ring
  have hhi : 1 - ‖w‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) :=
    (show 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w]).trans hw2_tight
  have hden_wz : ‖1 - starRingEnd ℂ w * z‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) := by
    have hph2 : 1 - R ^ 2 ≤ 1 - TauCeti.pseudoHyperbolicExpr z w ^ 2 := by
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg z w]
    rw [one_sub_pseudoHyperbolicExpr_sq hz hw] at hph2
    have hd_pos : 0 < ‖1 - starRingEnd ℂ w * z‖ :=
      TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
    have h1mR2 : 0 < 1 - R ^ 2 := by nlinarith
    have hsq : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤
        (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 - R ^ 2) := by
      rw [le_div_iff₀ h1mR2]
      have hmul := (le_div_iff₀ (pow_pos hd_pos 2)).mp hph2
      linarith
    have hprod_tight : (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) ≤
        4 / (1 - R) ^ 2 * (1 - ‖z‖) ^ 2 := by
      have hz2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
      have hmul := mul_le_mul hz2 hw2_tight (by nlinarith [norm_nonneg w]) (by linarith)
      calc (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)
          ≤ 2 * (1 - ‖z‖) * (2 / (1 - R) ^ 2 * (1 - ‖z‖)) := hmul
        _ = 4 / (1 - R) ^ 2 * (1 - ‖z‖) ^ 2 := by ring
    have hRsq : (1 - R) ^ 2 ≤ 1 - R ^ 2 := by nlinarith
    have hsq2 : ‖1 - starRingEnd ℂ w * z‖ ^ 2 ≤ (2 / (1 - R) ^ 2 * (1 - ‖z‖)) ^ 2 := by
      calc ‖1 - starRingEnd ℂ w * z‖ ^ 2
          ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / (1 - R ^ 2) := hsq
        _ ≤ (4 / (1 - R) ^ 2 * (1 - ‖z‖) ^ 2) / (1 - R ^ 2) :=
            div_le_div_of_nonneg_right hprod_tight h1mR2.le
        _ ≤ (4 / (1 - R) ^ 2 * (1 - ‖z‖) ^ 2) / (1 - R) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos h1mR 2) hRsq
        _ = (2 / (1 - R) ^ 2 * (1 - ‖z‖)) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2
  have hdist : ‖z - w‖ ≤ 2 / (1 - R) ^ 2 * (1 - ‖z‖) := by
    have hlt1 : TauCeti.pseudoHyperbolicExpr z w < 1 :=
      TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hz hw
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      div_lt_one (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw)] at hlt1
    exact hlt1.le.trans hden_wz
  exact ⟨hlow, hhi, hden_wz, hdist⟩

end PseudohyperbolicGeometry

section FiniteBlaschkeDivision

/-- Single-zero Blaschke factor division in $H^\infty_b(B(0, 1))$: if $h(a) = 0$ ($a \in B(0, 1)$)
and $\|h\| \le M$, then $h(z) = q(z) \cdot \frac{z - a}{1 - \bar{a} z}$ for some
$q \in H^\infty_b(B(0, 1))$ with $\|q\| \le M$. -/
theorem exists_hInfty_div_blaschkeFactor {h : HInftyBanachAlg (ball (0 : ℂ) 1)}
    {M : ℝ} (hM : 0 ≤ M) (hh : ‖h‖ ≤ M) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hzero : h.val ⟨a, ha⟩ = 0) :
    ∃ q : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖q‖ ≤ M ∧
        ∀ z : ball (0 : ℂ) 1,
          h.val z = q.val z * ((z.val - a) / (1 - starRingEnd ℂ a * z.val)) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let qMap : ℂ → ℂ := fun z ↦ dslope (bcfZeroExtend h.val) a z * (1 - starRingEnd ℂ a * z)
  have hq_diff : DifferentiableOn ℂ qMap (ball (0 : ℂ) 1) := by
    have hd1 : DifferentiableOn ℂ (dslope (bcfZeroExtend h.val) a) (ball (0 : ℂ) 1) :=
      (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr h.property
    have hd2 :
        DifferentiableOn ℂ (fun z : ℂ ↦ 1 - starRingEnd ℂ a * z) (ball (0 : ℂ) 1) :=
      (differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)
    exact hd1.mul hd2
  have hq_eq : ∀ z ∈ ball (0 : ℂ) 1,
      bcfZeroExtend h.val z = qMap z * ((z - a) / (1 - starRingEnd ℂ a * z)) := fun z hz ↦ by
    have hden_ne : 1 - starRingEnd ℂ a * z ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz ha
    dsimp only [qMap]
    have hsl : (z - a) • dslope (bcfZeroExtend h.val) a z =
        bcfZeroExtend h.val z - bcfZeroExtend h.val a := sub_smul_dslope (bcfZeroExtend h.val) a z
    rw [bcfZeroExtend_of_mem h.val ha, hzero, sub_zero, smul_eq_mul] at hsl
    calc bcfZeroExtend h.val z
        = (z - a) * dslope (bcfZeroExtend h.val) a z := hsl.symm
      _ = dslope (bcfZeroExtend h.val) a z * (1 - starRingEnd ℂ a * z) *
            ((z - a) / (1 - starRingEnd ℂ a * z)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hden_ne, mul_comm]
  have hq_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖qMap z‖ ≤ M := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let C_a : ℝ := (1 + ‖a‖) / (1 - ‖a‖)
    have hCa_pos : 0 < C_a := by dsimp only [C_a]; positivity
    have hM_div : 0 < M + ε := by linarith
    let δ₀ : ℝ := min ((1 - max ‖z‖ ‖a‖) / 2)
      ((1 - (M / (M + ε)) ^ 2) / (4 * C_a))
    have hM_ratio_lt : M / (M + ε) < 1 := (div_lt_one hM_div).mpr (by linarith)
    have hM_ratio_nn : 0 ≤ M / (M + ε) := by positivity
    have h1m_pos : 0 < 1 - (M / (M + ε)) ^ 2 := by nlinarith
    have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [max_lt hz_lt ha_lt]) (by positivity)
    let R : ℝ := 1 - δ₀
    have hR_gt_max : max ‖z‖ ‖a‖ < R := by
      have h1 : δ₀ ≤ (1 - max ‖z‖ ‖a‖) / 2 := min_le_left _ _
      dsimp only [R]; linarith [max_lt hz_lt ha_lt]
    have hR_lt1 : R < 1 := by dsimp only [R]; linarith
    have hz_ltR : ‖z‖ < R := lt_of_le_of_lt (le_max_left _ _) hR_gt_max
    have ha_ltR : ‖a‖ < R := lt_of_le_of_lt (le_max_right _ _) hR_gt_max
    have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hz_ltR
    have hcl_sub : closure (ball (0 : ℂ) R) ⊆ ball (0 : ℂ) 1 := by
      rw [closure_ball (0 : ℂ) hR_pos.ne']
      exact closedBall_subset_ball hR_lt1
    have hdiff_cl : DiffContOnCl ℂ qMap (ball (0 : ℂ) R) :=
      ⟨hq_diff.mono (ball_subset_ball hR_lt1.le), hq_diff.continuousOn.mono hcl_sub⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl (fun w hw ↦ ?_)
      (subset_closure (mem_ball_zero_iff.mpr hz_ltR))
    rw [frontier_ball (0 : ℂ) hR_pos.ne', mem_sphere_zero_iff_norm] at hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.symm ▸ hR_lt1)
    have hwa_ne : w ≠ a := fun h ↦ by rw [h] at hw; linarith
    have hph_pos : 0 < TauCeti.pseudoHyperbolicExpr w a :=
      lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg w a)
        (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hw_ball ha).not.mpr hwa_ne))
    have hq_norm : ‖qMap w‖ = ‖bcfZeroExtend h.val w‖ / TauCeti.pseudoHyperbolicExpr w a := by
      have h1 := congrArg norm (hq_eq w hw_ball)
      rw [norm_mul, ← TauCeti.pseudoHyperbolicExpr_def] at h1
      exact (eq_div_iff hph_pos.ne').mpr h1.symm
    have h1_sub_ph : 1 - TauCeti.pseudoHyperbolicExpr w a ^ 2 ≤ (1 - R ^ 2) * C_a := by
      rw [one_sub_pseudoHyperbolicExpr_sq (mem_ball_zero_iff.mp hw_ball) ha_lt, hw]
      have hden_lo : 1 - ‖a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ := by
        have htri := norm_sub_le (1 - starRingEnd ℂ a * w) (-(starRingEnd ℂ a * w))
        rw [show (1 - starRingEnd ℂ a * w) - (-(starRingEnd ℂ a * w)) = 1 by ring,
          norm_one, norm_neg, norm_mul, Complex.norm_conj, hw] at htri
        nlinarith [norm_nonneg a]
      have hnum_nn : 0 ≤ (1 - R ^ 2) * (1 - ‖a‖ ^ 2) :=
        mul_nonneg (by nlinarith) (by nlinarith [norm_nonneg a])
      calc (1 - R ^ 2) * (1 - ‖a‖ ^ 2) / ‖1 - starRingEnd ℂ a * w‖ ^ 2
          ≤ (1 - R ^ 2) * (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 2 :=
            div_le_div_of_nonneg_left hnum_nn (pow_pos (sub_pos.mpr ha_lt) 2)
              (pow_le_pow_left₀ (sub_pos.mpr ha_lt).le hden_lo 2)
        _ = (1 - R ^ 2) * C_a := by
            dsimp only [C_a]
            have hne : 1 - ‖a‖ ≠ 0 := (sub_pos.mpr ha_lt).ne'
            field_simp [hne]
            ring
    have h1mR2_le : (1 - R ^ 2) * C_a ≤ 1 - (M / (M + ε)) ^ 2 := by
      have hδ₀_le : δ₀ ≤ (1 - (M / (M + ε)) ^ 2) / (4 * C_a) := min_le_right _ _
      have h1 : 1 - R ^ 2 ≤ 2 * δ₀ := by dsimp only [R]; nlinarith
      have h2 : 2 * δ₀ * C_a ≤ (1 - (M / (M + ε)) ^ 2) / 2 := by
        have h3 := mul_le_mul_of_nonneg_right hδ₀_le hCa_pos.le
        have h4 : (1 - (M / (M + ε)) ^ 2) / (4 * C_a) * C_a =
            (1 - (M / (M + ε)) ^ 2) / 4 := by
          field_simp [hCa_pos.ne']
        linarith
      nlinarith
    have hph_ge : M / (M + ε) ≤ TauCeti.pseudoHyperbolicExpr w a := by
      have hsq : (M / (M + ε)) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr w a ^ 2 := by linarith
      exact (sq_le_sq₀ hM_ratio_nn hph_pos.le).mp hsq
    rw [hq_norm, div_le_iff₀ hph_pos]
    calc ‖bcfZeroExtend h.val w‖
        ≤ M := (norm_bcfZeroExtend_le_norm h w).trans hh
      _ = (M + ε) * (M / (M + ε)) := by field_simp [hM_div.ne']
      _ ≤ (M + ε) * TauCeti.pseudoHyperbolicExpr w a :=
          mul_le_mul_of_nonneg_left hph_ge hM_div.le
  have hq_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) qMap := ⟨hq_diff, M, hM, hq_bd⟩
  refine ⟨toHInftyBanachAlg hq_hol,
    (BoundedContinuousFunction.norm_le hM).mpr fun z ↦ by
      change ‖(toHInftyBanachAlg hq_hol).val z‖ ≤ M
      rw [coe_toHInftyBanachAlg_apply hq_hol]
      exact hq_bd z.val z.property,
    fun z ↦ ?_⟩
  rw [coe_toHInftyBanachAlg_apply hq_hol, ← bcfZeroExtend_of_mem h.val z.property]
  exact hq_eq z.val z.property

/-- Finite Blaschke division bound: if $f \in H^\infty_b(B(0, 1))$ satisfies $\|f\| \le M$ and
vanishes at every point of a finite set $F \subset B(0, 1)$, then
$\|f(w)\| \le M \prod_{a \in F} \rho(w, a)$ for all $w \in B(0, 1)$. -/
theorem norm_le_mul_prod_pseudoHyperbolicExpr_of_zeros
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {M : ℝ} (hM : 0 ≤ M) (hf : ‖f‖ ≤ M)
    {F : Finset ℂ} (hF : (↑F : Set ℂ) ⊆ ball (0 : ℂ) 1)
    (hzeros : ∀ a (ha : a ∈ F), f.val ⟨a, hF ha⟩ = 0) (w : ball (0 : ℂ) 1) :
    ‖f.val w‖ ≤ M * ∏ a ∈ F, TauCeti.pseudoHyperbolicExpr w.val a := by
  classical
  induction F using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.prod_empty, mul_one]
    exact (BoundedContinuousFunction.norm_coe_le_norm f.val w).trans hf
  | @insert a s ha ih =>
    have ha_ball : a ∈ ball (0 : ℂ) 1 := hF (Finset.mem_insert_self a s)
    have hs_ball : (↑s : Set ℂ) ⊆ ball (0 : ℂ) 1 := fun b hb ↦
      hF (Finset.mem_insert_of_mem hb)
    obtain ⟨q, hq_norm, hq_eq⟩ := exists_hInfty_div_blaschkeFactor hM hf ha_ball
      (hzeros a (Finset.mem_insert_self a s))
    have hq_zeros : ∀ b (hb : b ∈ s), q.val ⟨b, hs_ball hb⟩ = 0 := fun b hb ↦ by
      have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
      have hfac_ne : (b - a) / (1 - starRingEnd ℂ a * b) ≠ 0 :=
        div_ne_zero (sub_ne_zero.mpr hba)
          (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hs_ball hb) ha_ball)
      have hmul := hq_eq ⟨b, hs_ball hb⟩
      rw [hzeros b (Finset.mem_insert_of_mem hb)] at hmul
      exact (mul_eq_zero.mp hmul.symm).resolve_right hfac_ne
    have hih := ih hq_norm hs_ball hq_zeros
    rw [Finset.prod_insert ha, hq_eq w, norm_mul, ← TauCeti.pseudoHyperbolicExpr_def]
    calc ‖q.val w‖ * TauCeti.pseudoHyperbolicExpr w.val a
        ≤ (M * ∏ b ∈ s, TauCeti.pseudoHyperbolicExpr w.val b) *
            TauCeti.pseudoHyperbolicExpr w.val a :=
          mul_le_mul_of_nonneg_right hih (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
      _ = M * (TauCeti.pseudoHyperbolicExpr w.val a *
            ∏ b ∈ s, TauCeti.pseudoHyperbolicExpr w.val b) := by ring

/-- Logarithmic consequence of finite Blaschke division: if $\|f\| \le M$ and
$\|f(w)\| \ge \eta > 0$, then $\sum_{a \in F} (1 - \rho(w, a)^2) \le 2 \log(M / \eta)$ for any
finite set $F$ of zeros of $f$. -/
theorem sum_one_sub_pseudoHyperbolicExpr_sq_le_two_log
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {M η : ℝ}
    (hM : 0 < M) (hη : 0 < η) (hf : ‖f‖ ≤ M)
    {F : Finset ℂ} (hF : (↑F : Set ℂ) ⊆ ball (0 : ℂ) 1)
    (hzeros : ∀ a (ha : a ∈ F), f.val ⟨a, hF ha⟩ = 0)
    {w : ball (0 : ℂ) 1} (hw : η ≤ ‖f.val w‖) :
    ∑ a ∈ F, (1 - TauCeti.pseudoHyperbolicExpr w.val a ^ 2) ≤ 2 * Real.log (M / η) := by
  have hprod_le := norm_le_mul_prod_pseudoHyperbolicExpr_of_zeros hM.le hf hF hzeros w
  have hprod_ge : η / M ≤ ∏ a ∈ F, TauCeti.pseudoHyperbolicExpr w.val a :=
    (div_le_iff₀ hM).mpr (by linarith)
  have hterm_pos : ∀ a ∈ F, 0 < TauCeti.pseudoHyperbolicExpr w.val a := fun a ha ↦ by
    have hne : TauCeti.pseudoHyperbolicExpr w.val a ≠ 0 := fun h0 ↦ by
      have hp0 := Finset.prod_eq_zero (f := fun x ↦ TauCeti.pseudoHyperbolicExpr w.val x) ha h0
      linarith [div_pos hη hM]
    exact lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _) hne.symm
  have hterm_le : ∀ a ∈ F,
      1 - TauCeti.pseudoHyperbolicExpr w.val a ^ 2 ≤
        2 * (-Real.log (TauCeti.pseudoHyperbolicExpr w.val a)) := fun a ha ↦ by
    have hpos := hterm_pos a ha
    have h1 := Real.log_le_sub_one_of_pos (pow_pos hpos 2)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hsum : ∑ a ∈ F, (1 - TauCeti.pseudoHyperbolicExpr w.val a ^ 2) ≤
      2 * ∑ a ∈ F, (-Real.log (TauCeti.pseudoHyperbolicExpr w.val a)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hlog :
      ∑ a ∈ F, (-Real.log (TauCeti.pseudoHyperbolicExpr w.val a)) ≤ Real.log (M / η) := by
    rw [Finset.sum_neg_distrib, ← Real.log_prod (fun a ha ↦ (hterm_pos a ha).ne')]
    have h1 := Real.log_le_log (div_pos hη hM) hprod_ge
    rw [Real.log_div hη.ne' hM.ne'] at h1
    rw [Real.log_div hM.ne' hη.ne']
    linarith
  linarith

end FiniteBlaschkeDivision

end Complex
