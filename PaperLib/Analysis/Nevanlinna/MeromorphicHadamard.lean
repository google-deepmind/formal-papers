/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.PSeries

/-!
# Hadamard Factorization for Entire and Meromorphic Functions of Finite Order

This module develops the general-order Hadamard factorization theory for entire and meromorphic
functions on `ℂ` of arbitrary finite growth order `ρ ≥ 0`:

1. Global exponential upper and small-disk lower estimates for the genus-`p` Weierstrass primary
   factor `Complex.weierstrassFactor p`.
2. The genus-`p` Weierstrass canonical product `Complex.divisorProduct p D` over a locally
   finitely supported effective divisor `D : Function.locallyFinsupp ℂ ℤ`, including locally
   uniform convergence, entirety, exact vanishing-order matching away from the origin, growth-order
   upper bounds, and the Dupuy--Levin--Borel minimum-modulus lower bound outside summably small
   excluded disks.
3. The Nevanlinna Stieltjes counting-to-summability bridge (`summable_divisor_negPart` and
   `summable_divisor_posPart`) deducing convergence of divisor-weighted reciprocal `r`-powers for
   `r > ρ` from `ValueDistribution.HasOrderLE f ρ`.
4. General Hadamard factorization for entire (`Complex.exists_hadamard_factorization_entire`)
   and meromorphic functions (`Complex.exists_hadamard_factorization_meromorphic`), the
   rational-times-exponential specialization for meromorphic functions of finite order with finitely
   many zeros and poles (`Complex.exists_eq_evalRatFunc_mul_cexp_poly_of_finite_zeros_poles`), and
   non-vacuity and sharpness witnesses.

## Main declarations

* `Complex.exists_norm_weierstrassFactor_le_exp_rpow`,
  `Complex.exp_neg_eight_mul_rpow_le_norm_weierstrassFactor`: primary factor bounds.
* `Complex.divisorProduct`, `Complex.divisorProduct_def`, `Complex.divisorProduct_zero`,
  `Complex.divisorProduct_const_zero`, `Complex.hasProdLocallyUniformlyOn_divisorProduct`,
  `Complex.multipliable_divisorProduct`, `Complex.differentiable_divisorProduct`,
  `Complex.divisorProduct_ne_zero_of_notMem`, `Complex.analyticOrderNatAt_divisorProduct`,
  `Complex.orderLE_divisorProduct`, `Complex.exists_norm_divisorProduct_ge_exp_neg_rpow`:
  genus-`p` canonical product and minimum-modulus bound.
* `ValueDistribution.HasOrderLE.summable_divisor_negPart`,
  `ValueDistribution.HasOrderLE.summable_divisor_posPart`: divisor reciprocal-power summability.
* `Complex.exists_eq_polynomial_of_cexp_orderLE`: polynomial rigidity of entire logarithms.
* `Complex.exists_hadamard_factorization_meromorphic`,
  `Complex.exists_hadamard_factorization_entire`,
  `Complex.exists_eq_evalRatFunc_mul_cexp_poly_of_finite_zeros_poles`: general Hadamard
  factorization theorems and finite-divisor rational-exponential specialization.
* `Complex.hasOrderLE_rat_mul_cexp_cube`, `Complex.orderLE_sin_one_witness`,
  `Complex.not_exists_eq_pow_mul_cexp_poly_cexp_cexp`: non-vacuity and sharpness witnesses.

## References

* Tania Biswas, Sayantan Maity, Abhijit Banerjee, *On transcendental meromorphic solutions of
  certain types of differential equations*, arXiv:2103.14893 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Bornology Complex Filter MeasureTheory Metric Polynomial Set Topology
open scoped BigOperators ENNReal NNReal

namespace Complex

/-! ### 1. Growth and Lower Estimates for Genus-`p` Weierstrass Primary Factors -/

private lemma log_le_rpow_div_of_pos {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at hlog; rw [le_div_iff₀ hδ]; linarith

private lemma norm_div_rpow (z w : ℂ) (r : ℝ) : ‖z / w‖ ^ r = ‖z‖ ^ r * ‖w‖ ^ (-r) := by
  rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg z) (inv_nonneg.mpr (norm_nonneg w)),
    Real.inv_rpow (norm_nonneg w), Real.rpow_neg (norm_nonneg w)]

/-- Global exponential upper bound for the genus-`p` Weierstrass primary factor: for every
`p : ℕ` and `r : ℝ` with `0 < r` and `(p : ℝ) ≤ r ≤ p + 1`, there exists `C > 0` such that
`‖weierstrassFactor p w‖ ≤ Real.exp (C * ‖w‖ ^ r)` for all `w : ℂ`. -/
theorem exists_norm_weierstrassFactor_le_exp_rpow (p : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hpr : (p : ℝ) ≤ r) (hrp : r ≤ (p : ℝ) + 1) :
    ∃ C > 0, ∀ w : ℂ, ‖weierstrassFactor p w‖ ≤ Real.exp (C * ‖w‖ ^ r) := by
  set C : ℝ := 4 + 3 ^ r / r + (p : ℝ) * 2 ^ r
  refine ⟨C, by positivity, fun w ↦ ?_⟩
  rcases le_or_gt ‖w‖ (1 / 2) with hw | hw
  · rcases eq_or_ne w 0 with rfl | hw0
    · simp [weierstrassFactor_zero, Real.zero_rpow hr0.ne']
    · have hsub := norm_weierstrassFactor_sub_one_le p (hw.trans (by norm_num))
      have htri : ‖weierstrassFactor p w‖ ≤ 1 + 4 * ‖w‖ ^ (p + 1) := by
        have h1 := norm_add_le (1 : ℂ) (weierstrassFactor p w - 1)
        rw [add_sub_cancel, norm_one] at h1
        linarith [pow_nonneg (norm_nonneg w) (p + 1)]
      have hpow : ‖w‖ ^ (p + 1) ≤ ‖w‖ ^ r := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw0) (hw.trans (by norm_num))
          (by exact_mod_cast hrp)
      have hle4 : 1 + 4 * ‖w‖ ^ r ≤ Real.exp (4 * ‖w‖ ^ r) := by
        simpa [add_comm] using Real.add_one_le_exp (4 * ‖w‖ ^ r)
      refine (htri.trans (by linarith)).trans (hle4.trans (Real.exp_le_exp.mpr ?_))
      have h4C : (4 : ℝ) ≤ C := by
        have hpos_rest : 0 ≤ 3 ^ r / r + (p : ℝ) * 2 ^ r := by positivity
        dsimp [C]; linarith
      exact mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg (norm_nonneg w) r)
  · set t : ℝ := ‖w‖
    have ht_pos : 0 < t := by linarith
    have hlog : Real.log (1 + t) ≤ (3 ^ r / r) * t ^ r := calc
      Real.log (1 + t) ≤ (1 + t) ^ r / r := log_le_rpow_div_of_pos (by positivity) hr0
      _ ≤ (3 * t) ^ r / r := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) (by linarith) hr0.le) hr0.le
      _ = (3 ^ r / r) * t ^ r := by rw [Real.mul_rpow (by norm_num) ht_pos.le, mul_div_right_comm]
    have hsum_re :
        (∑ k ∈ Finset.range p, w ^ (k + 1) / ((k : ℂ) + 1)).re ≤ ((p : ℝ) * 2 ^ r) * t ^ r := by
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have hterm : ∀ k ∈ Finset.range p,
          ‖w ^ (k + 1) / ((k : ℂ) + 1)‖ ≤ 2 ^ r * t ^ r := fun k hk ↦ by
        have hkp : k + 1 ≤ p := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
        have hj_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hj_le_r : ((k + 1 : ℕ) : ℝ) ≤ r := (show ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) by
          exact_mod_cast hkp).trans hpr
        rw [norm_div, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
          Complex.norm_natCast]
        calc t ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ (2 * t) ^ ((k + 1 : ℕ) : ℝ) :=
              (div_le_self (pow_nonneg ht_pos.le _) hj_ge1).trans
                ((pow_le_pow_left₀ ht_pos.le (by linarith) _).trans_eq (Real.rpow_natCast _ _).symm)
          _ ≤ 2 ^ r * t ^ r := (Real.rpow_le_rpow_of_exponent_le (by linarith) hj_le_r).trans_eq
              (Real.mul_rpow (by norm_num) ht_pos.le)
      exact (Finset.sum_le_sum hterm).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    have h1w : ‖1 - w‖ ≤ Real.exp (Real.log (1 + t)) := by
      rw [Real.exp_log (by positivity)]; simpa [t] using norm_sub_le (1 : ℂ) w
    rw [weierstrassFactor_eq_mul_exp_sum, norm_mul, Complex.norm_exp]
    refine (mul_le_mul h1w (le_refl _) (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have htr_nn : 0 ≤ t ^ r := Real.rpow_nonneg ht_pos.le r
    dsimp [C]; linarith

/-- Small-disk exponential lower bound for the genus-`p` Weierstrass primary factor: when
`0 < r`, `r ≤ p + 1`, and `‖w‖ ≤ 1 / 8`, one has
`Real.exp (-8 * ‖w‖ ^ r) ≤ ‖weierstrassFactor p w‖`. -/
theorem exp_neg_eight_mul_rpow_le_norm_weierstrassFactor (p : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hrp : r ≤ (p : ℝ) + 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) :
    Real.exp (-8 * ‖w‖ ^ r) ≤ ‖weierstrassFactor p w‖ := by
  have hsub : ‖weierstrassFactor p w - 1‖ ≤ 4 * ‖w‖ ^ (p + 1) :=
    (norm_weierstrassFactor_sub_one_le p (hw.trans (by norm_num))).trans
      (by linarith [pow_nonneg (norm_nonneg w) (p + 1)])
  have htri := norm_sub_norm_le (1 : ℂ) (weierstrassFactor p w)
  rw [norm_one, norm_sub_rev] at htri
  set x : ℝ := 4 * ‖w‖ ^ (p + 1)
  have hx_le : x ≤ 1 / 2 := by
    have hp1 : ‖w‖ ^ (p + 1) ≤ 1 / 8 := (pow_le_pow_left₀ (norm_nonneg w) hw (p + 1)).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos p)).trans_eq (pow_one _))
    dsimp [x]; linarith
  have hpos : 0 < 1 + 2 * x := by positivity
  have hinv_exp : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    exact inv_anti₀ hpos (by simpa [add_comm] using Real.add_one_le_exp (2 * x))
  have hinv_sub : (1 + 2 * x)⁻¹ ≤ 1 - x :=
    (inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith [show 0 ≤ x by positivity])
  have hpow_le : ‖w‖ ^ (p + 1) ≤ ‖w‖ ^ r := by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [Real.zero_rpow hr0.ne']
    · rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hw0) (hw.trans (by norm_num))
        (by exact_mod_cast hrp)
  have hexp_r : Real.exp (-8 * ‖w‖ ^ r) ≤ Real.exp (-2 * x) :=
    Real.exp_le_exp.mpr (by dsimp [x]; linarith)
  linarith

/-! ### 2. Genus-`p` Canonical Product and Dupuy--Levin Minimum-Modulus Bound -/

/-- The genus-`p` Weierstrass canonical product associated to a locally finitely supported
divisor `D : Function.locallyFinsupp ℂ ℤ`, taken over all nonzero points of `D.support` with
multiplicity `(D ρ).toNat`. -/
noncomputable def divisorProduct (p : ℕ) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) : ℂ :=
  ∏' ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0},
    weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat

/-- Definitional formula for `Complex.divisorProduct`. -/
theorem divisorProduct_def (p : ℕ) (D : Function.locallyFinsupp ℂ ℤ) (z : ℂ) :
    divisorProduct p D z =
      ∏' ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0},
        weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat := by
  rfl

/-- Every genus-`p` canonical product is normalized to `1` at the origin. -/
@[simp]
theorem divisorProduct_zero (p : ℕ) (D : Function.locallyFinsupp ℂ ℤ) :
    divisorProduct p D 0 = 1 := by
  simp [divisorProduct_def, weierstrassFactor_zero]

/-- The genus-`p` canonical product of the zero divisor is identically `1`. -/
@[simp]
theorem divisorProduct_const_zero (p : ℕ) (z : ℂ) :
    divisorProduct p 0 z = 1 := by
  simp [divisorProduct_def]

private abbrev NonzeroSupport (D : Function.locallyFinsupp ℂ ℤ) : Type :=
  {z : ℂ // z ∈ D.support ∧ z ≠ 0}

private noncomputable def genusTerm (p : ℕ) (D : Function.locallyFinsupp ℂ ℤ)
    (ρ : NonzeroSupport D) (z : ℂ) : ℂ :=
  weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat

private lemma differentiable_genusTerm (p : ℕ) (D : Function.locallyFinsupp ℂ ℤ)
    (ρ : NonzeroSupport D) :
    Differentiable ℂ (genusTerm p D ρ) :=
  ((differentiable_weierstrassFactor p).comp (differentiable_id.div_const (ρ : ℂ))).pow
    (D ρ).toNat

private lemma nonzeroSupport_norm_sublevel_finite (D : Function.locallyFinsupp ℂ ℤ) (R : ℝ) :
    {ρ : NonzeroSupport D | ‖(ρ : ℂ)‖ ≤ R}.Finite := by
  have hd := LocallyFiniteSupport.finite_inter_support_of_isCompact
    D.locallyFiniteSupport (isCompact_closedBall (0 : ℂ) R)
  refine (Set.finite_image_iff (f := fun ρ : NonzeroSupport D ↦ (ρ : ℂ))
    Subtype.coe_injective.injOn).mp (hd.subset ?_)
  rintro z ⟨ρ, hρ, rfl⟩
  exact ⟨by simpa only [mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hρ, ρ.property.1⟩

private lemma divisor_pos_of_nonneg {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    (ρ : NonzeroSupport D) : 0 < (D ρ : ℝ) := by
  have h1 : 0 < D (ρ : ℂ) := lt_of_le_of_ne (hD (ρ : ℂ)) ρ.property.1.symm
  exact_mod_cast h1

private lemma divisor_toNat_eq_coe {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    (ρ : NonzeroSupport D) : ((D ρ).toNat : ℝ) = (D ρ : ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg (hD (ρ : ℂ))

private lemma summable_nonzeroSupport_of_le {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hsum : Summable (fun ρ : NonzeroSupport D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r₁))) :
    Summable (fun ρ : NonzeroSupport D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r₂)) := by
  refine Summable.of_norm_bounded_eventually hsum ?_
  filter_upwards [(nonzeroSupport_norm_sublevel_finite D 1).eventually_cofinite_notMem] with ρ hρ
  have hρ1 : 1 ≤ ‖(ρ : ℂ)‖ := le_of_lt (lt_of_not_ge hρ)
  have hm_nn : 0 ≤ (D ρ : ℝ) := Int.cast_nonneg (hD (ρ : ℂ))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nn (Real.rpow_nonneg (norm_nonneg _) _))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hρ1 (neg_le_neg hr)) hm_nn

private lemma norm_pow_sub_one_le_two_mul {u : ℂ} {m : ℕ} (hum : (m : ℝ) * ‖u‖ ≤ 1) :
    ‖(1 + u) ^ m - 1‖ ≤ 2 * (m : ℝ) * ‖u‖ := by
  have h1 : ‖(1 + u) ^ m - 1‖ ≤ Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
      Finset.norm_prod_one_add_sub_one_le (Finset.range m) (fun _ ↦ u)
  have hnorm : ‖(((m : ℝ) * ‖u‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hum
  have h2 := Complex.norm_exp_sub_one_le (x := (((m : ℝ) * ‖u‖ : ℝ) : ℂ)) hnorm
  have hexp_eq : ‖Complex.exp (((m : ℝ) * ‖u‖ : ℝ) : ℂ) - 1‖ =
      Real.exp ((m : ℝ) * ‖u‖) - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))]
  rw [hexp_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  linarith

private lemma summable_scale_divisor_pow {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hsum : Summable (fun ρ : NonzeroSupport D ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (R : ℝ) :
    Summable (fun ρ : NonzeroSupport D ↦
      8 * (max R 0) ^ (p + 1) * (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1))) :=
  (hsum.mul_left (8 * (max R 0) ^ (p + 1))).congr fun _ ↦ by ring

private lemma eventually_norm_genusTerm_sub_one_le {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : NonzeroSupport D ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (R : ℝ) :
    ∀ᶠ ρ : NonzeroSupport D in cofinite,
      ∀ z ∈ closedBall (0 : ℂ) R, ‖genusTerm p D ρ z - 1‖ ≤
        8 * (max R 0) ^ (p + 1) * (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)) := by
  set R' : ℝ := max R 0
  have hsmall : ∀ᶠ ρ : NonzeroSupport D in cofinite,
      4 * R' ^ (p + 1) * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1))) ≤ 1 := by
    have ht := hsum.tendsto_cofinite_zero.const_mul (4 * R' ^ (p + 1))
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  filter_upwards [hsmall,
    (nonzeroSupport_norm_sublevel_finite D (2 * R')).eventually_cofinite_notMem]
    with ρ hρ_small hρ_far z hz
  have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr ρ.property.2
  have hρR : 2 * R' < ‖(ρ : ℂ)‖ := lt_of_not_ge hρ_far
  have hzR' : ‖z‖ ≤ R' := (mem_closedBall_zero_iff.mp hz).trans (le_max_left R 0)
  have hw_half : ‖z / (ρ : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, div_le_iff₀ hρpos]; linarith
  have hu : ‖weierstrassFactor p (z / (ρ : ℂ)) - 1‖ ≤
      4 * R' ^ (p + 1) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)) := by
    calc ‖weierstrassFactor p (z / (ρ : ℂ)) - 1‖
        ≤ 4 * ‖z / (ρ : ℂ)‖ ^ (p + 1) :=
          (norm_weierstrassFactor_sub_one_le p (hw_half.trans (by norm_num))).trans
            (by linarith [pow_nonneg (norm_nonneg (z / (ρ : ℂ))) (p + 1)])
      _ = 4 * ‖z‖ ^ (p + 1) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)) := by
          rw [norm_div, div_pow, show -((p : ℝ) + 1) = -((p + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg hρpos.le, Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
      _ ≤ 4 * R' ^ (p + 1) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)) := by gcongr
  set m : ℕ := (D ρ).toNat
  have hum : (m : ℝ) * ‖weierstrassFactor p (z / (ρ : ℂ)) - 1‖ ≤
      4 * R' ^ (p + 1) * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1))) := by
    rw [divisor_toNat_eq_coe hD ρ]
    have hmul := mul_le_mul_of_nonneg_left hu (divisor_pos_of_nonneg hD ρ).le
    linarith
  have hstep := norm_pow_sub_one_le_two_mul (hum.trans hρ_small)
  rw [add_sub_cancel] at hstep
  change ‖weierstrassFactor p (z / (ρ : ℂ)) ^ m - 1‖ ≤ _
  linarith

private lemma hasProdLocallyUniformlyOn_sub {ι : Type*} {g : ι → ℂ → ℂ} {u : ι → ℝ} (R : ℝ)
    (hu : Summable u) (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hbd : ∀ᶠ i : ι in cofinite, ∀ z ∈ closedBall (0 : ℂ) R, ‖g i z - 1‖ ≤ u i) :
    HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R) := by
  have hprod := Summable.hasProdLocallyUniformlyOn_one_add isOpen_ball hu
    (hbd.mono fun _ h z hz ↦ h z (ball_subset_closedBall hz))
    (fun i ↦ ((hg_diff i).continuous.sub continuous_const).continuousOn)
  have h1 : (fun i z ↦ 1 + (g i z - 1)) = g := by ext i z; ring
  have h2 : (fun z ↦ ∏' i : ι, (1 + (g i z - 1))) = fun z ↦ ∏' i : ι, g i z := by
    funext z; exact tprod_congr fun i ↦ by ring
  rwa [h1, h2] at hprod

private lemma differentiable_tprod_sub {ι : Type*} {g : ι → ℂ → ℂ}
    (hg_diff : ∀ i : ι, Differentiable ℂ (g i))
    (hloc : ∀ R : ℝ, HasProdLocallyUniformlyOn g (fun z ↦ ∏' i : ι, g i z) (ball (0 : ℂ) R)) :
    Differentiable ℂ (fun z ↦ ∏' i : ι, g i z) := fun z ↦
  ((hloc (‖z‖ + 1)).differentiableOn
    (Eventually.of_forall fun _ ↦ (Differentiable.fun_finsetProd fun i _ ↦
      hg_diff i).differentiableOn) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds (by simp [mem_ball]))

/-- The genus-`p` canonical product converges locally uniformly on every open disk `ball 0 R`
whenever `0 ≤ D` and `∑ D(ρ) ‖ρ‖ ^ (-(p + 1)) < ∞`. -/
theorem hasProdLocallyUniformlyOn_divisorProduct {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (R : ℝ) :
    HasProdLocallyUniformlyOn
      (fun (ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0}) (z : ℂ) ↦
        weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat)
      (divisorProduct p D) (ball (0 : ℂ) R) :=
  hasProdLocallyUniformlyOn_sub R (summable_scale_divisor_pow hsum R)
    (differentiable_genusTerm p D) (eventually_norm_genusTerm_sub_one_le hD hsum R)

private lemma summable_norm_genusTerm_sub_one {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : NonzeroSupport D ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (z : ℂ) :
    Summable (fun ρ : NonzeroSupport D ↦ ‖genusTerm p D ρ z - 1‖) := by
  refine (summable_scale_divisor_pow hsum ‖z‖).of_norm_bounded_eventually ?_
  filter_upwards [eventually_norm_genusTerm_sub_one_le hD hsum ‖z‖] with ρ hρ
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    hρ z (mem_closedBall_zero_iff.mpr le_rfl)

/-- Pointwise convergence (`Multipliable`) of the genus-`p` canonical product at every `z : ℂ`
when `0 ≤ D` and `∑ D(ρ) ‖ρ‖ ^ (-(p + 1)) < ∞`. -/
theorem multipliable_divisorProduct {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (z : ℂ) :
    Multipliable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat) := by
  simpa only [add_sub_cancel, genusTerm] using
    multipliable_one_add_of_summable (summable_norm_genusTerm_sub_one hD hsum z)

/-- Entirety of the genus-`p` canonical product when `0 ≤ D` and
`∑ D(ρ) ‖ρ‖ ^ (-(p + 1)) < ∞`. -/
theorem differentiable_divisorProduct {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) :
    Differentiable ℂ (divisorProduct p D) :=
  differentiable_tprod_sub (differentiable_genusTerm p D)
    (hasProdLocallyUniformlyOn_divisorProduct hD hsum)

private lemma divisorProduct_eq_mul_compl {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : NonzeroSupport D ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1))))
    (w : NonzeroSupport D) :
    ∃ P_w : ℂ → ℂ, Differentiable ℂ P_w ∧ P_w (w : ℂ) ≠ 0 ∧
      ∀ z : ℂ, divisorProduct p D z = genusTerm p D w z * P_w z := by
  classical
  let g : NonzeroSupport D → ℂ → ℂ := fun ρ z ↦ if ρ = w then 1 else genusTerm p D ρ z
  have hg_diff (ρ : NonzeroSupport D) : Differentiable ℂ (g ρ) := by
    by_cases hρ : ρ = w
    · subst hρ; simp [g]
    · simpa [g, hρ] using differentiable_genusTerm p D ρ
  have hg_bd (R : ℝ) :
      ∀ᶠ ρ : NonzeroSupport D in cofinite,
        ∀ z ∈ closedBall (0 : ℂ) R, ‖g ρ z - 1‖ ≤
          8 * (max R 0) ^ (p + 1) * (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)) := by
    filter_upwards [eventually_norm_genusTerm_sub_one_le hD hsum R] with ρ hρ z hz
    by_cases hρw : ρ = w
    · simp only [g, ite_eq_left hρw, sub_self, norm_zero]
      have hm_nn := (divisor_pos_of_nonneg hD ρ).le
      positivity
    · simpa [g, hρw] using hρ z hz
  have hPw_diff : Differentiable ℂ (fun z ↦ ∏' ρ : NonzeroSupport D, g ρ z) :=
    differentiable_tprod_sub hg_diff fun R ↦
      hasProdLocallyUniformlyOn_sub R (summable_scale_divisor_pow hsum R) hg_diff (hg_bd R)
  have hg_norm_sum (z : ℂ) : Summable (fun ρ : NonzeroSupport D ↦ ‖g ρ z - 1‖) := by
    refine (summable_scale_divisor_pow hsum ‖z‖).of_norm_bounded_eventually ?_
    filter_upwards [hg_bd ‖z‖] with ρ hρ
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
      hρ z (mem_closedBall_zero_iff.mpr le_rfl)
  have hPw_ne : (∏' ρ : NonzeroSupport D, g ρ (w : ℂ)) ≠ 0 := by
    have hne_all (ρ : NonzeroSupport D) : 1 + (g ρ (w : ℂ) - 1) ≠ 0 := by
      rw [add_sub_cancel]
      by_cases hρw : ρ = w
      · simp [g, hρw]
      · simp only [g, ite_eq_right hρw, genusTerm]
        refine pow_ne_zero _ ((weierstrassFactor_eq_zero_iff p).not.mpr fun hdiv ↦ ?_)
        exact hρw (Subtype.ext ((div_eq_one_iff_eq ρ.property.2).mp hdiv).symm)
    simpa only [add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hne_all (hg_norm_sum (w : ℂ))
  refine ⟨fun z ↦ ∏' ρ : NonzeroSupport D, g ρ z, hPw_diff, hPw_ne, fun z ↦ ?_⟩
  have hm_upd : Multipliable
      (Function.update (fun ρ : NonzeroSupport D ↦ genusTerm p D ρ z) w 1) := by
    have heq : Function.update (fun ρ : NonzeroSupport D ↦ genusTerm p D ρ z) w 1 =
        fun ρ : NonzeroSupport D ↦ 1 + (g ρ z - 1) := by
      funext ρ; by_cases hρw : ρ = w <;> simp [Function.update, g, hρw]
    rw [heq]
    exact multipliable_one_add_of_summable (hg_norm_sum z)
  exact Multipliable.tprod_eq_mul_tprod_ite' w hm_upd

/-- The genus-`p` canonical product does not vanish at `0` or at any point outside `D.support`. -/
theorem divisorProduct_ne_zero_of_notMem {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1))))
    {z : ℂ} (hz : z = 0 ∨ z ∉ D.support) :
    divisorProduct p D z ≠ 0 := by
  rcases hz with rfl | hz_not
  · simp
  · have hne_all (ρ : NonzeroSupport D) : 1 + (genusTerm p D ρ z - 1) ≠ 0 := by
      rw [add_sub_cancel, genusTerm]
      refine pow_ne_zero _ ((weierstrassFactor_eq_zero_iff p).not.mpr fun hdiv ↦ ?_)
      have hzρ : z = (ρ : ℂ) := (div_eq_one_iff_eq ρ.property.2).mp hdiv
      exact hz_not (hzρ ▸ ρ.property.1)
    simpa only [divisorProduct_def, genusTerm, add_sub_cancel] using
      tprod_one_add_ne_zero_of_summable hne_all (summable_norm_genusTerm_sub_one hD hsum z)

/-- At every `z : ℂ`, the analytic vanishing order of `divisorProduct p D` equals `0` at `z = 0`
and `(D z).toNat` at `z ≠ 0`. -/
theorem analyticOrderNatAt_divisorProduct {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-((p : ℝ) + 1)))) (z : ℂ) :
    analyticOrderNatAt (divisorProduct p D) z = if z = 0 then 0 else (D z).toNat := by
  have hP_diff := differentiable_divisorProduct hD hsum
  by_cases hz0 : z = 0
  · subst hz0
    rw [ite_eq_left rfl, analyticOrderNatAt,
      (hP_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr (by simp), ENat.toNat_zero]
  · rw [ite_eq_right hz0]
    by_cases hz_mem : z ∈ D.support
    · set w : NonzeroSupport D := ⟨z, hz_mem, hz0⟩
      obtain ⟨P_w, hPw_diff, hPw_ne, hfac⟩ := divisorProduct_eq_mul_compl hD hsum w
      set m : ℕ := (D w).toNat
      have hcf_ord : analyticOrderAt (genusTerm p D w) (w : ℂ) = (m : ENat) := by
        have han : AnalyticAt ℂ (fun z ↦ weierstrassFactor p (z / (w : ℂ))) (w : ℂ) :=
          ((differentiable_weierstrassFactor p).comp
            (differentiable_id.div_const (w : ℂ))).analyticAt _
        have hpow : genusTerm p D w = (fun z ↦ weierstrassFactor p (z / (w : ℂ))) ^ m := rfl
        rw [hpow, analyticOrderAt_pow han m, analyticOrderAt_weierstrassFactor_div p w.property.2]
        simp
      have htot : analyticOrderAt (divisorProduct p D) (w : ℂ) = (m : ENat) := by
        rw [show divisorProduct p D = genusTerm p D w * P_w from funext hfac,
          analyticOrderAt_mul ((differentiable_genusTerm p D w).analyticAt (w : ℂ))
            (hPw_diff.analyticAt (w : ℂ)), hcf_ord,
          (hPw_diff.analyticAt (w : ℂ)).analyticOrderAt_eq_zero.mpr hPw_ne, add_zero]
      change analyticOrderNatAt (divisorProduct p D) (w : ℂ) = m
      rw [analyticOrderNatAt, htot, ENat.toNat_natCast]
    · have hDz : D z = 0 := Function.notMem_support.mp hz_mem
      have hPz := divisorProduct_ne_zero_of_notMem hD hsum (.inr hz_mem)
      rw [hDz, Int.toNat_zero, analyticOrderNatAt,
        (hP_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hPz, ENat.toNat_zero]

/-- Growth-order upper bound for the genus-`p` canonical product: if `0 ≤ D`, `0 < r`,
`(p : ℝ) ≤ r ≤ p + 1`, and `∑ D(ρ) ‖ρ‖ ^ (-r) < ∞`, then `divisorProduct p D` satisfies
`TauCeti.OrderLE (divisorProduct p D) r`. -/
theorem orderLE_divisorProduct {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ} (hD : 0 ≤ D)
    {r : ℝ} (hr0 : 0 < r) (hpr : (p : ℝ) ≤ r) (hrp : r ≤ (p : ℝ) + 1)
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    TauCeti.OrderLE (divisorProduct p D) r := by
  have hsump := summable_nonzeroSupport_of_le hD hrp hsum
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_norm_weierstrassFactor_le_exp_rpow p hr0 hpr hrp
  set M : ℝ := ∑' ρ : NonzeroSupport D, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)
  have hbound (z : ℂ) : ‖divisorProduct p D z‖ ≤ Real.exp ((C * M) * ‖z‖ ^ r) := by
    have hprod_norm :
        Tendsto (fun s : Finset (NonzeroSupport D) ↦ ∏ ρ ∈ s, ‖genusTerm p D ρ z‖)
          (SummationFilter.unconditional (NonzeroSupport D)).filter
          (𝓝 ‖divisorProduct p D z‖) := by
      rw [divisorProduct_def]
      exact ((multipliable_divisorProduct hD hsump z).hasProd.norm).congr
        fun _ ↦ by simp [genusTerm]
    refine le_of_tendsto hprod_norm (Eventually.of_forall fun s ↦ ?_)
    have hterm (ρ : NonzeroSupport D) :
        ‖genusTerm p D ρ z‖ ≤ Real.exp (C * ‖z‖ ^ r * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
      simp only [genusTerm, norm_pow]
      calc ‖weierstrassFactor p (z / (ρ : ℂ))‖ ^ (D ρ).toNat
          ≤ (Real.exp (C * ‖z / (ρ : ℂ)‖ ^ r)) ^ (D ρ).toNat :=
            pow_le_pow_left₀ (norm_nonneg _) (hC_bd (z / (ρ : ℂ))) _
        _ = Real.exp (C * ‖z‖ ^ r * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
            rw [← Real.exp_natCast_mul, norm_div_rpow, divisor_toNat_eq_coe hD ρ]; congr 1; ring
    calc ∏ ρ ∈ s, ‖genusTerm p D ρ z‖
        ≤ ∏ ρ ∈ s, Real.exp (C * ‖z‖ ^ r * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ρ _ ↦ hterm ρ
      _ = Real.exp (C * ‖z‖ ^ r * ∑ ρ ∈ s, ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((C * M) * ‖z‖ ^ r) := by
          rw [show (C * M) * ‖z‖ ^ r = C * ‖z‖ ^ r * M by ring]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hsum.sum_le_tsum s fun ρ _ ↦ mul_nonneg (divisor_pos_of_nonneg hD ρ).le
              (Real.rpow_nonneg (norm_nonneg _) _)) (by positivity))
  rw [TauCeti.orderLE_def]
  intro A' hA'
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)).trans
    (TauCeti.isBigO_exp_mul_norm_rpow (C * M) hA')
  simpa only [one_mul, Real.norm_eq_abs, Real.abs_exp] using hbound z

private lemma norm_divisorProduct_compl_ge {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {r : ℝ} (hr0 : 0 < r) (hrp : r ≤ (p : ℝ) + 1)
    (hsum : Summable (fun ρ : NonzeroSupport D ↦ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)))
    {z : ℂ} (S_in : Finset (NonzeroSupport D))
    (hSin_gt : ∀ ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, 8 * ‖z‖ < ‖(ρ.val : ℂ)‖)
    (hmult_out : Multipliable
      ((fun ρ : NonzeroSupport D ↦ genusTerm p D ρ z) ∘ (↑) :
        ↥(S_in : Set (NonzeroSupport D))ᶜ → ℂ)) :
    Real.exp (-(8 * ∑' ρ : NonzeroSupport D, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) * ‖z‖ ^ r) ≤
      ‖∏' ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, genusTerm p D ρ.val z‖ := by
  have hsum_nn (ρ : NonzeroSupport D) : 0 ≤ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) :=
    mul_nonneg (divisor_pos_of_nonneg hD ρ).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hprod_norm :
      Tendsto (fun t : Finset ↥(S_in : Set (NonzeroSupport D))ᶜ ↦ ∏ ρ ∈ t, ‖genusTerm p D ρ.val z‖)
        (SummationFilter.unconditional ↥(S_in : Set (NonzeroSupport D))ᶜ).filter
        (𝓝 ‖∏' ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, genusTerm p D ρ.val z‖) :=
    (hmult_out.hasProd.norm).congr fun _ ↦ by simp
  refine ge_of_tendsto hprod_norm (Eventually.of_forall fun t ↦ ?_)
  have hterm (ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ) :
      Real.exp (-8 * ‖z‖ ^ r * ((D ρ.val : ℝ) * ‖(ρ.val : ℂ)‖ ^ (-r))) ≤
          ‖genusTerm p D ρ.val z‖ := by
    have hρ_gt := hSin_gt ρ
    have hρpos : 0 < ‖(ρ.val : ℂ)‖ := lt_of_le_of_lt (by positivity) hρ_gt
    have hw18 : ‖z / (ρ.val : ℂ)‖ ≤ 1 / 8 := by
      rw [norm_div, div_le_div_iff₀ hρpos (by norm_num : (0 : ℝ) < 8)]; linarith
    have hwf : Real.exp (-8 * (‖z‖ ^ r * ‖(ρ.val : ℂ)‖ ^ (-r))) ≤
        ‖weierstrassFactor p (z / (ρ.val : ℂ))‖ := by
      rw [← norm_div_rpow]
      exact exp_neg_eight_mul_rpow_le_norm_weierstrassFactor p hr0 hrp hw18
    simp only [genusTerm, norm_pow]
    calc Real.exp (-8 * ‖z‖ ^ r * ((D ρ.val : ℝ) * ‖(ρ.val : ℂ)‖ ^ (-r)))
        = (Real.exp (-8 * (‖z‖ ^ r * ‖(ρ.val : ℂ)‖ ^ (-r)))) ^ (D ρ.val).toNat := by
          rw [← Real.exp_natCast_mul, divisor_toNat_eq_coe hD ρ.val]; congr 1; ring
      _ ≤ ‖weierstrassFactor p (z / (ρ.val : ℂ))‖ ^ (D ρ.val).toNat :=
          pow_le_pow_left₀ (Real.exp_nonneg _) hwf _
  have hsum_le : ∑ ρ ∈ t, (D ρ.val : ℝ) * ‖(ρ.val : ℂ)‖ ^ (-r) ≤
      ∑' ρ : NonzeroSupport D, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) := by
    simpa [Finset.sum_map] using
      hsum.sum_le_tsum (t.map (Function.Embedding.subtype _)) fun ρ _ ↦ hsum_nn ρ
  calc Real.exp (-(8 * ∑' ρ : NonzeroSupport D, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) * ‖z‖ ^ r)
      ≤ Real.exp (-8 * ‖z‖ ^ r * ∑ ρ ∈ t, (D ρ.val : ℝ) * ‖(ρ.val : ℂ)‖ ^ (-r)) := by
        refine Real.exp_le_exp.mpr ?_
        linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 8 * ‖z‖ ^ r)]
    _ = ∏ ρ ∈ t, Real.exp (-8 * ‖z‖ ^ r * ((D ρ.val : ℝ) * ‖(ρ.val : ℂ)‖ ^ (-r))) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ ρ ∈ t, ‖genusTerm p D ρ.val z‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.exp_nonneg _) fun ρ _ ↦ hterm ρ

private lemma norm_genusTerm_ge_of_mem_inner {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {r : ℝ} (hpr : (p : ℝ) ≤ r) {z : ℂ} (hz_pos : 0 < ‖z‖)
    {ρ : NonzeroSupport D} (hρ_le : ‖(ρ : ℂ)‖ ≤ 8 * ‖z‖)
    (havoid : z ∉ Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))) :
    Real.exp (-((D ρ : ℝ) * ((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
      Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1))))) ≤ ‖genusTerm p D ρ z‖ := by
  have hρ0 : (ρ : ℂ) ≠ 0 := ρ.property.2
  have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr hρ0
  have hdist : ‖(ρ : ℂ)‖ ^ (-r) ≤ ‖z - (ρ : ℂ)‖ := by
    rwa [Metric.mem_ball, dist_eq_norm, not_lt] at havoid
  have h1sub : ((8 : ℝ) ^ (r + 1) * ‖z‖ ^ (r + 1))⁻¹ ≤ ‖1 - z / (ρ : ℂ)‖ := by
    rw [show (1 : ℂ) - z / (ρ : ℂ) = -(z - (ρ : ℂ)) / (ρ : ℂ) by field_simp [hρ0]; ring,
      norm_div, norm_neg, ← Real.mul_rpow (by norm_num) hz_pos.le, ← Real.rpow_neg (by positivity)]
    calc (8 * ‖z‖) ^ (-(r + 1))
        ≤ ‖(ρ : ℂ)‖ ^ (-(r + 1)) := Real.rpow_le_rpow_of_nonpos hρpos hρ_le (by linarith)
      _ = ‖(ρ : ℂ)‖ ^ (-r) / ‖(ρ : ℂ)‖ := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hρpos]; congr 1; ring
      _ ≤ ‖z - (ρ : ℂ)‖ / ‖(ρ : ℂ)‖ := div_le_div_of_nonneg_right hdist hρpos.le
  have hexp_ge : Real.exp (-((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r))) ≤
      Real.exp (∑ k ∈ Finset.range p, (z / (ρ : ℂ)) ^ (k + 1) / ((k : ℂ) + 1)).re := by
    refine Real.exp_le_exp.mpr ?_
    have hre := neg_le_of_abs_le
      (Complex.abs_re_le_norm (∑ k ∈ Finset.range p, (z / (ρ : ℂ)) ^ (k + 1) / ((k : ℂ) + 1)))
    set u : ℝ := ‖z‖ / ‖(ρ : ℂ)‖
    have hu_pos : 0 < u := div_pos hz_pos hρpos
    have h8u : 1 ≤ 8 * u := by dsimp [u]; rw [mul_div_assoc', one_le_div hρpos]; exact hρ_le
    have hk_bd : ∀ k ∈ Finset.range p,
        ‖(z / (ρ : ℂ)) ^ (k + 1) / ((k : ℂ) + 1)‖ ≤
          (8 : ℝ) ^ r * (‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r)) := by
      intro k hk
      have hkp : k + 1 ≤ p := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hj_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hj_le_r : ((k + 1 : ℕ) : ℝ) ≤ r :=
        (show ((k + 1 : ℕ) : ℝ) ≤ (p : ℝ) by exact_mod_cast hkp).trans hpr
      have h1pow : 1 ≤ (8 * u) ^ (r - ((k + 1 : ℕ) : ℝ)) := Real.one_le_rpow h8u (by linarith)
      have h8pow : (8 : ℝ) ^ (r - ((k + 1 : ℕ) : ℝ)) ≤ (8 : ℝ) ^ r :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [norm_div, norm_pow, norm_div, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
      calc u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ u ^ ((k + 1 : ℕ) : ℝ) :=
            (div_le_self (pow_nonneg hu_pos.le _) hj_ge1).trans_eq (Real.rpow_natCast u _).symm
        _ ≤ u ^ ((k + 1 : ℕ) : ℝ) * (8 * u) ^ (r - ((k + 1 : ℕ) : ℝ)) :=
            le_mul_of_one_le_right (by positivity) h1pow
        _ = (8 : ℝ) ^ (r - ((k + 1 : ℕ) : ℝ)) * u ^ r := by
            rw [Real.mul_rpow (by norm_num) hu_pos.le, mul_left_comm, ← Real.rpow_add hu_pos,
              add_sub_cancel]
        _ ≤ (8 : ℝ) ^ r * (‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r)) := by
            simpa only [u, ← norm_div, norm_div_rpow] using
              mul_le_mul_of_nonneg_right h8pow (Real.rpow_nonneg hu_pos.le r)
    have hsum_norm : ‖∑ k ∈ Finset.range p, (z / (ρ : ℂ)) ^ (k + 1) / ((k : ℂ) + 1)‖ ≤
        (p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum hk_bd).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  have hwf : Real.exp (-((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
        Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1)))) ≤
      ‖weierstrassFactor p (z / (ρ : ℂ))‖ := by
    rw [weierstrassFactor_eq_mul_exp_sum, norm_mul, Complex.norm_exp,
      show -((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
          Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1))) =
        -Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1)) +
          -((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r)) by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    exact mul_le_mul h1sub hexp_ge (Real.exp_pos _).le (norm_nonneg _)
  simp only [genusTerm, norm_pow]
  calc Real.exp (-((D ρ : ℝ) * ((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
          Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1)))))
      = (Real.exp (-((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
          Real.log (8 ^ (r + 1) * ‖z‖ ^ (r + 1))))) ^ (D ρ).toNat := by
        rw [← Real.exp_natCast_mul, divisor_toNat_eq_coe hD ρ]; congr 1; ring
    _ ≤ ‖weierstrassFactor p (z / (ρ : ℂ))‖ ^ (D ρ).toNat :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hwf _

/-- **Dupuy--Levin--Borel minimum-modulus estimate for genus-`p` canonical products.**
Given an effective divisor `0 ≤ D` and exponents `0 < r`, `(p : ℝ) ≤ r ≤ p + 1`, and `r < r'`
with `Summable (fun ρ ↦ D(ρ) * ‖ρ‖ ^ (-r))`, there exist `c > 0` and `C > 0` such that
`c * Real.exp (-C * ‖z‖ ^ r') ≤ ‖divisorProduct p D z‖` for all `z : ℂ` outside the excluded
disks `⋃ ρ, Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))`. -/
theorem exists_norm_divisorProduct_ge_exp_neg_rpow {p : ℕ} {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {r r' : ℝ} (hr0 : 0 < r) (hpr : (p : ℝ) ≤ r) (hrp : r ≤ (p : ℝ) + 1)
    (hrr' : r < r')
    (hsum : Summable (fun ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0} ↦
      (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r))) :
    ∃ c > 0, ∃ C > 0, ∀ z : ℂ,
      (∀ ρ : {z : ℂ // z ∈ D.support ∧ z ≠ 0},
        z ∉ Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))) →
      c * Real.exp (-C * ‖z‖ ^ r') ≤ ‖divisorProduct p D z‖ := by
  classical
  have hsump := summable_nonzeroSupport_of_le hD hrp hsum
  have hP_diff := differentiable_divisorProduct hD hsump
  have hsum_nonneg (ρ : NonzeroSupport D) : 0 ≤ (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) :=
    mul_nonneg (divisor_pos_of_nonneg hD ρ).le (Real.rpow_nonneg (norm_nonneg _) _)
  set M_r : ℝ := ∑' ρ : NonzeroSupport D, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)
  have hMr_nn : 0 ≤ M_r := tsum_nonneg hsum_nonneg
  set δ : ℝ := (r' - r) / (r + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrr') (by linarith)
  set A_log : ℝ := 8 ^ (r + 1)
  have hA_pos : 0 < A_log := by positivity
  set C₁ : ℝ := 8 * M_r
  set C₂ : ℝ := (p : ℝ) * 8 ^ r * M_r
  set C₃ : ℝ := 8 ^ r * M_r * (A_log ^ δ / δ)
  set C : ℝ := C₁ + C₂ + C₃ + 1
  have hC_pos : 0 < C := by positivity
  set U : Set ℂ := ⋃ ρ : NonzeroSupport D, Metric.ball (ρ : ℂ) (‖(ρ : ℂ)‖ ^ (-r))
  set K : Set ℂ := closedBall (0 : ℂ) 1 \ U
  have hK_cpct : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) 1).diff (isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
  have hP_pos_on_K : ∀ z ∈ K, 0 < ‖divisorProduct p D z‖ := by
    intro z ⟨_, hzU⟩
    by_cases hz_case : z = 0 ∨ z ∉ D.support
    · exact norm_pos_iff.mpr (divisorProduct_ne_zero_of_notMem hD hsump hz_case)
    · push Not at hz_case
      obtain ⟨hz0, hz_mem⟩ := hz_case
      refine False.elim (hzU (Set.mem_iUnion.mpr ⟨⟨z, hz_mem, hz0⟩, ?_⟩))
      simp [Metric.mem_ball, Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) (-r)]
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > 0, ∀ z ∈ K, c₀ ≤ ‖divisorProduct p D z‖ := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_cpct.exists_isMinOn hKne hP_diff.continuous.norm.continuousOn
      exact ⟨‖divisorProduct p D z₀‖, hP_pos_on_K z₀ hz₀K, fun z hz ↦ hz₀min hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [Set.not_nonempty_iff_eq_empty.mp hKne] at hz⟩
  refine ⟨min c₀ 1, lt_min hc₀_pos zero_lt_one, C, hC_pos, fun z hz_avoid ↦ ?_⟩
  rcases le_or_gt ‖z‖ 1 with hz1 | hz1
  · have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.mpr hz1, fun hzU ↦
      let ⟨ρ, hρ⟩ := Set.mem_iUnion.mp hzU; hz_avoid ρ hρ⟩
    have hexp_le : Real.exp (-C * ‖z‖ ^ r') ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [Real.rpow_nonneg (norm_nonneg z) r']
    calc min c₀ 1 * Real.exp (-C * ‖z‖ ^ r')
        ≤ c₀ * 1 := mul_le_mul (min_le_left _ _) hexp_le (Real.exp_pos _).le hc₀_pos.le
      _ ≤ ‖divisorProduct p D z‖ := by simpa using hc₀_le z hzK
  · have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
    have hfin_in := nonzeroSupport_norm_sublevel_finite D (8 * ‖z‖)
    set S_in : Finset (NonzeroSupport D) := hfin_in.toFinset
    have hSin_mem {ρ : NonzeroSupport D} : ρ ∈ S_in ↔ ‖(ρ : ℂ)‖ ≤ 8 * ‖z‖ := hfin_in.mem_toFinset
    have hmult_out : Multipliable
        ((fun ρ : NonzeroSupport D ↦ genusTerm p D ρ z) ∘ (↑) :
          ↥(S_in : Set (NonzeroSupport D))ᶜ → ℂ) := by
      have hsub := (summable_norm_genusTerm_sub_one hD hsump z).subtype
        (· ∈ (S_in : Set (NonzeroSupport D))ᶜ)
      simpa only [Function.comp_def, add_sub_cancel] using multipliable_one_add_of_summable hsub
    have hsplit : divisorProduct p D z =
        (∏ ρ ∈ S_in, genusTerm p D ρ z) *
          (∏' ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, genusTerm p D ρ.val z) := by
      have h := Multipliable.tprod_mul_tprod_compl (s := (S_in : Set (NonzeroSupport D)))
        Multipliable.of_finite hmult_out
      rw [S_in.tprod_subtype' (fun ρ ↦ genusTerm p D ρ z)] at h
      simpa only [divisorProduct_def, genusTerm] using h.symm
    have hout : Real.exp (-C₁ * ‖z‖ ^ r) ≤
        ‖∏' ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, genusTerm p D ρ.val z‖ := by
      simpa only [C₁, neg_mul] using norm_divisorProduct_compl_ge hD hr0 hrp hsum S_in
        (fun ρ ↦ lt_of_not_ge fun hle ↦ ρ.property (hSin_mem.mpr hle)) hmult_out
    have hSin_m_le : ∑ ρ ∈ S_in, (D ρ : ℝ) ≤ 8 ^ r * M_r * ‖z‖ ^ r := by
      have hterm (ρ : NonzeroSupport D) (hρ : ρ ∈ S_in) : (D ρ : ℝ) ≤
          (8 * ‖z‖) ^ r * ((D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) := by
        have hρpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.mpr ρ.property.2
        have h1 : 1 ≤ (8 * ‖z‖) ^ r * ‖(ρ : ℂ)‖ ^ (-r) := by
          rw [Real.rpow_neg hρpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρpos r)]
          exact Real.rpow_le_rpow hρpos.le (hSin_mem.mp hρ) hr0.le
        linarith [mul_le_mul_of_nonneg_left h1 (divisor_pos_of_nonneg hD ρ).le]
      calc ∑ ρ ∈ S_in, (D ρ : ℝ)
          ≤ (8 * ‖z‖) ^ r * ∑ ρ ∈ S_in, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (8 * ‖z‖) ^ r * M_r := mul_le_mul_of_nonneg_left
              (hsum.sum_le_tsum S_in fun ρ _ ↦ hsum_nonneg ρ) (by positivity)
        _ = 8 ^ r * M_r * ‖z‖ ^ r := by rw [Real.mul_rpow (by norm_num) hz_pos.le]; ring
    have hlog_bound : Real.log (A_log * ‖z‖ ^ (r + 1)) ≤ (A_log ^ δ / δ) * ‖z‖ ^ (r' - r) := by
      have h1 := log_le_rpow_div_of_pos (by positivity : 0 < A_log * ‖z‖ ^ (r + 1)) hδ
      have hpow : (A_log * ‖z‖ ^ (r + 1)) ^ δ = A_log ^ δ * ‖z‖ ^ (r' - r) := by
        rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hz_pos.le _), ← Real.rpow_mul hz_pos.le,
          show (r + 1) * δ = r' - r from mul_div_cancel₀ (r' - r) (by linarith)]
      rwa [hpow, mul_div_right_comm] at h1
    have hlog_ge0 : 0 ≤ Real.log (A_log * ‖z‖ ^ (r + 1)) := Real.log_nonneg <|
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith))
        (Real.one_le_rpow hz1.le (by linarith))
    have hprod_log : (∑ ρ ∈ S_in, (D ρ : ℝ)) *
          Real.log (A_log * ‖z‖ ^ (r + 1)) ≤ C₃ * ‖z‖ ^ r' := by
      have hzr : ‖z‖ ^ r * ‖z‖ ^ (r' - r) = ‖z‖ ^ r' := by
        rw [← Real.rpow_add hz_pos, add_sub_cancel]
      calc (∑ ρ ∈ S_in, (D ρ : ℝ)) * Real.log (A_log * ‖z‖ ^ (r + 1))
          ≤ (8 ^ r * M_r * ‖z‖ ^ r) * ((A_log ^ δ / δ) * ‖z‖ ^ (r' - r)) :=
            mul_le_mul hSin_m_le hlog_bound hlog_ge0 (by positivity)
        _ = C₃ * ‖z‖ ^ r' := by rw [← hzr]; dsimp [C₃]; ring
    have hin : Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r')) ≤
        ∏ ρ ∈ S_in, ‖genusTerm p D ρ z‖ := by
      have hsum_in_r : ∑ ρ ∈ S_in, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r) ≤ M_r :=
        hsum.sum_le_tsum S_in fun ρ _ ↦ hsum_nonneg ρ
      calc Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r'))
          ≤ Real.exp (-((p : ℝ) * 8 ^ r * ‖z‖ ^ r *
                (∑ ρ ∈ S_in, (D ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-r)) +
              (∑ ρ ∈ S_in, (D ρ : ℝ)) * Real.log (A_log * ‖z‖ ^ (r + 1)))) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := mul_le_mul_of_nonneg_left hsum_in_r
              (by positivity : 0 ≤ (p : ℝ) * 8 ^ r * ‖z‖ ^ r)
            dsimp [C₂]; linarith
        _ = ∏ ρ ∈ S_in, Real.exp (-((D ρ : ℝ) *
              ((p : ℝ) * 8 ^ r * ‖z‖ ^ r * ‖(ρ : ℂ)‖ ^ (-r) +
                Real.log (A_log * ‖z‖ ^ (r + 1))))) := by
            rw [← Real.exp_sum]; congr 1
            rw [Finset.sum_neg_distrib, neg_inj, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ρ _ ↦ by ring
        _ ≤ ∏ ρ ∈ S_in, ‖genusTerm p D ρ z‖ := Finset.prod_le_prod₀
              (fun _ _ ↦ Real.exp_nonneg _) fun ρ hρ ↦
                norm_genusTerm_ge_of_mem_inner hD hpr hz_pos (hSin_mem.mp hρ) (hz_avoid ρ)
    have hzr_le : ‖z‖ ^ r ≤ ‖z‖ ^ r' := Real.rpow_le_rpow_of_exponent_le hz1.le hrr'.le
    rw [hsplit, norm_mul, norm_prod]
    calc min c₀ 1 * Real.exp (-C * ‖z‖ ^ r')
        ≤ Real.exp (-C * ‖z‖ ^ r') := mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)
      _ ≤ Real.exp (-(C₂ * ‖z‖ ^ r + C₃ * ‖z‖ ^ r')) * Real.exp (-C₁ * ‖z‖ ^ r) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := mul_le_mul_of_nonneg_left hzr_le (by positivity : 0 ≤ C₁)
          have h2 := mul_le_mul_of_nonneg_left hzr_le (by positivity : 0 ≤ C₂)
          have h3 := Real.rpow_nonneg (norm_nonneg z) r'
          dsimp [C]; linarith
      _ ≤ (∏ ρ ∈ S_in, ‖genusTerm p D ρ z‖) *
            ‖∏' ρ : ↥(S_in : Set (NonzeroSupport D))ᶜ, genusTerm p D ρ.val z‖ :=
          mul_le_mul hin hout (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

end Complex

/-! ### 3. Counting-to-Summability Bridge for Meromorphic Functions of Finite Order -/

namespace ValueDistribution

private lemma support_norm_sublevel_finite (D : Function.locallyFinsupp ℂ ℤ) (R : ℝ) :
    {ρ : D.support | ‖(ρ : ℂ)‖ ≤ R}.Finite := by
  have hd := LocallyFiniteSupport.finite_inter_support_of_isCompact
    (Function.locallyFinsupp.locallyFiniteSupport D) (isCompact_closedBall (0 : ℂ) R)
  refine (Set.finite_image_iff (f := fun ρ : D.support ↦ (ρ : ℂ))
    Subtype.coe_injective.injOn).mp (hd.subset ?_)
  rintro z ⟨ρ, hρ, rfl⟩
  exact ⟨by simpa only [mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hρ, ρ.property⟩

private lemma real_cast_poleMultiplicity_eq_negPart (f : ℂ → ℂ) (z : ℂ) :
    (poleMultiplicity f z : ℝ) = ((MeromorphicOn.divisor f Set.univ)⁻ z : ℝ) := by
  have hint : (poleMultiplicity f z : ℤ) = (MeromorphicOn.divisor f Set.univ)⁻ z := by
    rw [poleMultiplicity_def, Function.locallyFinsuppWithin.negPart_apply, negPart_def]; omega
  exact_mod_cast hint

/-- **Pole-divisor reciprocal-power summability**: if `f : ℂ → ℂ` satisfies `HasOrderLE f ρ`
with `0 ≤ ρ`, then for every `r > ρ` the pole divisor `(MeromorphicOn.divisor f Set.univ)⁻`
has summable multiplicity-weighted reciprocal `r`-powers over its support. -/
theorem HasOrderLE.summable_divisor_negPart {f : ℂ → ℂ} {ρ r : ℝ}
    (ho : HasOrderLE f ρ) (hρ : 0 ≤ ρ) (hr : ρ < r) :
    Summable (fun ρ₀ : (MeromorphicOn.divisor f Set.univ)⁻.support ↦
      ((MeromorphicOn.divisor f Set.univ)⁻ ρ₀ : ℝ) * ‖(ρ₀ : ℂ)‖ ^ (-r)) := by
  classical
  set D : Function.locallyFinsupp ℂ ℤ := (MeromorphicOn.divisor f Set.univ)⁻
  let rad : D.support → ℝ := fun ρ₀ ↦ max 1 ‖(ρ₀ : ℂ)‖
  let wt : D.support → ℝ := fun ρ₀ ↦ (D ρ₀ : ℝ)
  have hr_pos : 0 < r := hρ.trans_lt hr
  have hwt_nn (ρ₀ : D.support) : 0 ≤ wt ρ₀ :=
    Int.cast_nonneg (posPart_nonneg (-MeromorphicOn.divisor f Set.univ ρ₀))
  have hfin (R : ℝ) : {ρ₀ : D.support | rad ρ₀ ≤ R}.Finite :=
    (support_norm_sublevel_finite D R).subset fun ρ₀ hρ₀ ↦ by
      simp only [Set.mem_ofPred_eq, rad] at hρ₀ ⊢
      exact (le_max_right 1 _).trans hρ₀
  have htsum_le_n (R : ℝ) :
      (∑' i : {ρ₀ : D.support | rad ρ₀ ≤ R}, wt i.val) ≤ unintegratedCounting f R := by
    let : Fintype {ρ₀ : D.support | rad ρ₀ ≤ R} := (hfin R).fintype
    have hball_fin := LocallyFiniteSupport.finite_inter_support_of_isCompact
      (Function.locallyFinsupp.locallyFiniteSupport D) (isCompact_closedBall (0 : ℂ) R)
    let s : Finset ℂ := hball_fin.toFinset
    have hunint : unintegratedCounting f R = ∑ z ∈ s, (D z : ℝ) := by
      rw [unintegratedCounting_def, finsum_mem_eq_sum_of_subset
        (fun z ↦ (poleMultiplicity f z : ℝ)) (t := s)]
      · exact Finset.sum_congr rfl fun z _ ↦ real_cast_poleMultiplicity_eq_negPart f z
      · intro z hz
        rw [Finset.mem_coe, hball_fin.mem_toFinset]
        refine ⟨hz.1, fun hDz ↦ hz.2 ?_⟩
        dsimp only
        rw [real_cast_poleMultiplicity_eq_negPart]
        exact_mod_cast hDz
      · exact fun z hz ↦ (hball_fin.mem_toFinset.mp hz).1
    let emb : {ρ₀ : D.support | rad ρ₀ ≤ R} ↪ ℂ :=
      ⟨fun i ↦ (i.val : ℂ), fun i j hij ↦ Subtype.ext (Subtype.ext hij)⟩
    have hmap_sub : Finset.univ.map emb ⊆ s := fun z hz ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hz
      have hiR : ‖(i.val : ℂ)‖ ≤ R := (le_max_right 1 _).trans i.property
      exact hball_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr hiR, i.val.property⟩
    rw [tsum_fintype, hunint]
    change ∑ i : {ρ₀ : D.support | rad ρ₀ ≤ R}, (D (emb i) : ℝ) ≤ ∑ z ∈ s, (D z : ℝ)
    rw [← Finset.sum_map Finset.univ emb (fun z : ℂ ↦ (D z : ℝ))]
    exact Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun z _ _ ↦
      Int.cast_nonneg (posPart_nonneg (-MeromorphicOn.divisor f Set.univ z))
  set B : ℝ := (ρ + r) / 2
  have hρB : ρ < B := by dsimp [B]; linarith
  have hBr : B < r := by dsimp [B]; linarith
  obtain ⟨C₀, _, hC₀⟩ := (ho B hρB).exists_pos
  have htend2 : Tendsto (fun R : ℝ ↦ 2 * R) atTop atTop :=
    Filter.tendsto_id.const_mul_atTop two_pos
  have hcount : ∀ᶠ R : ℝ in atTop,
      (∑' i : {ρ₀ : D.support | rad ρ₀ ≤ R}, wt i.val) ≤ (2 * C₀ * (2 : ℝ) ^ B) * R ^ B := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), htend2.eventually hC₀.bound] with R hR1 hchar
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have h2R1 : 1 ≤ 2 * R := by linarith
    have hchar_le : characteristic f ⊤ (2 * R) ≤ C₀ * (2 * R) ^ B := by
      simpa only [Function.comp_apply, Real.norm_of_nonneg (characteristic_nonneg h2R1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * R) B)] using hchar
    have hn_le : unintegratedCounting f R ≤ 2 * characteristic f ⊤ (2 * R) := by
      have hcmp := unintegratedCounting_le_mul_logCounting_sub f hR_pos (by linarith : R < 2 * R)
      rw [show 2 * R - R = R by ring, mul_div_cancel_right₀ 2 hR_pos.ne'] at hcmp
      have hN1 : 0 ≤ logCounting f ⊤ R := logCounting_nonneg hR1
      have hm2 : 0 ≤ proximity f ⊤ (2 * R) := proximity_nonneg (2 * R)
      have hNT : logCounting f ⊤ (2 * R) ≤ characteristic f ⊤ (2 * R) := by
        simp only [characteristic, Pi.add_apply]; linarith
      linarith
    calc (∑' i : {ρ₀ : D.support | rad ρ₀ ≤ R}, wt i.val)
        ≤ unintegratedCounting f R := htsum_le_n R
      _ ≤ 2 * (C₀ * (2 * R) ^ B) := hn_le.trans (by gcongr)
      _ = (2 * C₀ * (2 : ℝ) ^ B) * R ^ B := by rw [Real.mul_rpow zero_le_two hR_pos.le]; ring
  have hs := TauCeti.summable_mul_rpow_of_count_growth rad wt (fun _ ↦ le_max_left 1 _) hwt_nn
    hfin hr_pos.le hBr hcount
  refine hs.congr_cofinite ?_
  filter_upwards [(support_norm_sublevel_finite D 1).eventually_cofinite_notMem] with ρ₀ hρ₀
  simp only [rad, wt, max_eq_right (le_of_lt (lt_of_not_ge hρ₀))]

/-- **Zero-divisor reciprocal-power summability**: if `f : ℂ → ℂ` is meromorphic and satisfies
`HasOrderLE f ρ` with `0 ≤ ρ`, then for every `r > ρ` the zero divisor
`(MeromorphicOn.divisor f Set.univ)⁺` has summable multiplicity-weighted reciprocal `r`-powers
over its support. -/
theorem HasOrderLE.summable_divisor_posPart {f : ℂ → ℂ} {ρ r : ℝ}
    (ho : HasOrderLE f ρ) (hf : Meromorphic f) (hρ : 0 ≤ ρ) (hr : ρ < r) :
    Summable (fun ρ₀ : (MeromorphicOn.divisor f Set.univ)⁺.support ↦
      ((MeromorphicOn.divisor f Set.univ)⁺ ρ₀ : ℝ) * ‖(ρ₀ : ℂ)‖ ^ (-r)) := by
  have ho_inv : HasOrderLE f⁻¹ ρ := by
    rw [← nevanlinnaOrder_le_ofReal_iff hρ, nevanlinnaOrder_inv hf,
      nevanlinnaOrder_le_ofReal_iff hρ]
    exact ho
  have hdiv_eq : (MeromorphicOn.divisor f⁻¹ Set.univ)⁻ = (MeromorphicOn.divisor f Set.univ)⁺ := by
    ext z
    rw [MeromorphicOn.divisor_inv, Function.locallyFinsuppWithin.negPart_apply,
      Function.locallyFinsuppWithin.posPart_apply, Function.locallyFinsuppWithin.coe_neg,
      Pi.neg_apply, negPart_neg]
  exact hdiv_eq ▸ ho_inv.summable_divisor_negPart hρ hr

end ValueDistribution

/-! ### 4. General Hadamard Factorization for Meromorphic and Entire Functions -/

namespace Complex

/-- **Polynomial rigidity of entire logarithms at arbitrary finite order.**
If `H : ℂ → ℂ` is entire, `0 ≤ ρ`, and `z ↦ Complex.exp (H z)` has growth order at most `ρ`, then
`H` is a polynomial `Q : ℂ[X]` with `(Q.natDegree : ℝ) ≤ ρ`. -/
theorem exists_eq_polynomial_of_cexp_orderLE {H : ℂ → ℂ} (hH : Differentiable ℂ H) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (ho : TauCeti.OrderLE (fun z ↦ Complex.exp (H z)) ρ) :
    ∃ Q : ℂ[X], (Q.natDegree : ℝ) ≤ ρ ∧ ∀ z : ℂ, H z = Q.eval z := by
  obtain ⟨Q, hQdeg, hQeq⟩ := ho.exists_eq_polynomial_eval_of_cexp hH
  exact ⟨Q, (Nat.cast_le.mpr hQdeg).trans (Nat.floor_le hρ), fun z ↦ congrFun hQeq z⟩

private lemma meromorphic_zpow (k : ℤ) : Meromorphic (fun w : ℂ ↦ w ^ k) := by
  cases k with
  | ofNat n =>
    simp_rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact fun z ↦ (analyticAt_id.pow n).meromorphicAt
  | negSucc n =>
    simp_rw [zpow_negSucc]
    exact (Meromorphic.inv (f := fun w : ℂ ↦ w ^ (n + 1)) fun z ↦
      (analyticAt_id.pow (n + 1)).meromorphicAt)

private lemma meromorphicOrderAt_zpow (k : ℤ) (z : ℂ) :
    meromorphicOrderAt (fun w : ℂ ↦ w ^ k) z = if z = 0 then (k : WithTop ℤ) else 0 := by
  have hnat (m : ℕ) : meromorphicOrderAt (fun w : ℂ ↦ w ^ m) z =
      if z = 0 then ((m : ℤ) : WithTop ℤ) else 0 := by
    have han : AnalyticAt ℂ (fun w : ℂ ↦ w ^ m) z := analyticAt_id.pow m
    rw [han.meromorphicOrderAt_eq]
    split_ifs with hz0
    · subst hz0
      have hm := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := m)
      have hfun : ((· - (0 : ℂ)) ^ m) = (fun w : ℂ ↦ w ^ m) := by ext w; simp
      rw [hfun] at hm; rw [hm]; rfl
    · rw [han.analyticOrderAt_eq_zero.mpr (pow_ne_zero m hz0)]; rfl
  cases k with
  | ofNat n => simp_rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n =>
    simp_rw [zpow_negSucc]
    change meromorphicOrderAt ((fun w : ℂ ↦ w ^ (n + 1))⁻¹) z = _
    rw [meromorphicOrderAt_inv, hnat (n + 1)]
    split_ifs with hz0 <;> [rfl; simp]

private lemma nevanlinnaOrder_zpow (k : ℤ) :
    ValueDistribution.nevanlinnaOrder (fun w : ℂ ↦ w ^ k) = 0 := by
  have hnat (m : ℕ) : ValueDistribution.nevanlinnaOrder (fun w : ℂ ↦ w ^ m) = 0 := by
    have heq : (fun w : ℂ ↦ w ^ m) = (Polynomial.X ^ m : ℂ[X]).eval := by ext w; simp
    rw [heq]; exact ValueDistribution.nevanlinnaOrder_polynomial_eval (Polynomial.X ^ m)
  cases k with
  | ofNat n => simp_rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n =>
    have hm : Meromorphic (fun w : ℂ ↦ w ^ (n + 1)) :=
      fun z ↦ ((differentiable_id.pow (n + 1)).analyticAt z).meromorphicAt
    have hinv : (fun w : ℂ ↦ w ^ Int.negSucc n) = (fun w : ℂ ↦ w ^ (n + 1))⁻¹ := by
      ext w; exact zpow_negSucc w n
    rw [hinv, ValueDistribution.nevanlinnaOrder_inv hm, hnat (n + 1)]

private lemma eventually_codiscrete_ne_zero_of_differentiable {P : ℂ → ℂ}
    (hP : Differentiable ℂ P) (hP0 : ∃ z₀, P z₀ ≠ 0) :
    ∀ᶠ z : ℂ in codiscrete ℂ, P z ≠ 0 := by
  obtain ⟨z₀, hz₀⟩ := hP0
  have hP_an : AnalyticOnNhd ℂ P Set.univ := fun z _ ↦ hP.analyticAt z
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hne_top := hP_an.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    ⟨z₀, mem_univ z₀, hz₀⟩ (mem_univ z)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hP.analyticAt z).meromorphicAt).mp
    hne_top

private lemma orderLE_divisorProduct_of_forall_gt {D : Function.locallyFinsupp ℂ ℤ}
    (hD : 0 ≤ D) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsum : ∀ r > ρ, Summable (fun ρ₀ : D.support ↦ (D ρ₀ : ℝ) * ‖(ρ₀ : ℂ)‖ ^ (-r))) :
    Differentiable ℂ (divisorProduct (Nat.floor ρ) D) ∧
      TauCeti.OrderLE (divisorProduct (Nat.floor ρ) D) ρ ∧
      (∀ z : ℂ, meromorphicOrderAt (divisorProduct (Nat.floor ρ) D) z =
        if z = 0 then 0 else (D z : WithTop ℤ)) := by
  set p : ℕ := Nat.floor ρ
  have hp_le : (p : ℝ) ≤ ρ := Nat.floor_le hρ
  have hρ_lt : ρ < (p : ℝ) + 1 := Nat.lt_floor_add_one ρ
  let incl : NonzeroSupport D → D.support := fun x ↦ ⟨x.val, x.property.1⟩
  have hincl : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : D.support → ℂ) h)
  have hsum_nz : ∀ r > ρ, Summable (fun ρ₀ : NonzeroSupport D ↦
      (D ρ₀ : ℝ) * ‖(ρ₀ : ℂ)‖ ^ (-r)) := fun r hr ↦
    (hsum r hr).comp_injective (i := incl) hincl
  have hsump := hsum_nz ((p : ℝ) + 1) hρ_lt
  have hdiff := differentiable_divisorProduct hD hsump
  have hord_le : TauCeti.OrderLE (divisorProduct p D) ρ := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    set r : ℝ := (ρ + min A' ((p : ℝ) + 1)) / 2
    have hmin : ρ < min A' ((p : ℝ) + 1) := lt_min hA' hρ_lt
    have hρr : ρ < r := by dsimp [r]; linarith
    have hrA' : r < A' := by have := min_le_left A' ((p : ℝ) + 1); dsimp [r]; linarith
    have hrp : r ≤ (p : ℝ) + 1 := by have := min_le_right A' ((p : ℝ) + 1); dsimp [r]; linarith
    exact (orderLE_divisorProduct hD (hρ.trans_lt hρr) (hp_le.trans hρr.le) hrp
      (hsum_nz r hρr)).isBigO hrA'
  refine ⟨hdiff, hord_le, fun z ↦ ?_⟩
  have han_at : AnalyticAt ℂ (divisorProduct p D) z := hdiff.analyticAt z
  have han : AnalyticOnNhd ℂ (divisorProduct p D) Set.univ := fun w _ ↦ hdiff.analyticAt w
  have hm_ne_top : meromorphicOrderAt (divisorProduct p D) z ≠ ⊤ :=
    han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
      ⟨0, mem_univ 0, by rw [divisorProduct_zero]; exact one_ne_zero⟩ (mem_univ z)
  have ha_ne_top : analyticOrderAt (divisorProduct p D) z ≠ ⊤ := fun htop ↦
    hm_ne_top (by rw [han_at.meromorphicOrderAt_eq, htop]; rfl)
  rw [han_at.meromorphicOrderAt_eq, (ENat.natCast_toNat ha_ne_top).symm, ← analyticOrderNatAt,
    analyticOrderNatAt_divisorProduct hD hsump z]
  split_ifs with hz0 <;> [rfl; simp [Int.toNat_of_nonneg (hD z)]]

/-- **General Hadamard Factorization Theorem for Meromorphic Functions of Finite Order.**
Let `f : ℂ → ℂ` be meromorphic on `ℂ`, not codiscretely zero, with `0 ≤ ρ` and
`ValueDistribution.HasOrderLE f ρ`. Setting `p := Nat.floor ρ`,
`k := (meromorphicOrderAt f 0).untop₀`,
`P₁ := divisorProduct p (MeromorphicOn.divisor f Set.univ)⁺`, and
`P₂ := divisorProduct p (MeromorphicOn.divisor f Set.univ)⁻`, there exists a polynomial
`Q : ℂ[X]` with `(Q.natDegree : ℝ) ≤ ρ` such that
`f =ᶠ[codiscrete ℂ] fun z ↦ z ^ k * Complex.exp (Q.eval z) * (P₁ z / P₂ z)`. -/
theorem exists_hadamard_factorization_meromorphic {f : ℂ → ℂ} (hf : Meromorphic f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ho : ValueDistribution.HasOrderLE f ρ) :
    ∃ Q : ℂ[X], (Q.natDegree : ℝ) ≤ ρ ∧
      f =ᶠ[codiscrete ℂ] fun z ↦
        z ^ (meromorphicOrderAt f 0).untop₀ * Complex.exp (Q.eval z) *
          (divisorProduct (Nat.floor ρ) (MeromorphicOn.divisor f Set.univ)⁺ z /
            divisorProduct (Nat.floor ρ) (MeromorphicOn.divisor f Set.univ)⁻ z) := by
  set p : ℕ := Nat.floor ρ
  set D : Function.locallyFinsupp ℂ ℤ := MeromorphicOn.divisor f Set.univ
  set k : ℤ := (meromorphicOrderAt f 0).untop₀
  set P₁ : ℂ → ℂ := divisorProduct p D⁺
  set P₂ : ℂ → ℂ := divisorProduct p D⁻
  obtain ⟨hP₁_diff, hP₁_ord, hP₁_mord⟩ := orderLE_divisorProduct_of_forall_gt
    (fun z ↦ posPart_nonneg (D z)) hρ fun r hr ↦ ho.summable_divisor_posPart hf hρ hr
  obtain ⟨hP₂_diff, hP₂_ord, hP₂_mord⟩ := orderLE_divisorProduct_of_forall_gt
    (fun z ↦ negPart_nonneg (D z)) hρ fun r hr ↦ ho.summable_divisor_negPart hρ hr
  have hf_fin : ∀ z : ℂ, meromorphicOrderAt f z ≠ ⊤ := fun z htop ↦
    hf0 (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨z, htop⟩)
  have hP₁_mero : Meromorphic P₁ := fun z ↦ (hP₁_diff.analyticAt z).meromorphicAt
  have hP₂_mero : Meromorphic P₂ := fun z ↦ (hP₂_diff.analyticAt z).meromorphicAt
  have hzk_mero : Meromorphic (fun z : ℂ ↦ z ^ k) := meromorphic_zpow k
  let q : ℂ → ℂ := (f * P₂) / ((fun z : ℂ ↦ z ^ k) * P₁)
  have hnum_mero : Meromorphic (f * P₂) := hf.mul hP₂_mero
  have hden_mero : Meromorphic ((fun z : ℂ ↦ z ^ k) * P₁) := hzk_mero.mul hP₁_mero
  have hq_mero : Meromorphic q := hnum_mero.div hden_mero
  have hq_on : MeromorphicOn q Set.univ := meromorphicOn_univ.mpr hq_mero
  let u : ℂ → ℂ := toMeromorphicNFOn q Set.univ
  have hu_nf : MeromorphicNFOn u Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hu_ord : ∀ z : ℂ, meromorphicOrderAt u z = 0 := fun z ↦ by
    rw [meromorphicOrderAt_toMeromorphicNFOn hq_on (mem_univ z)]
    dsimp only [q]
    rw [meromorphicOrderAt_div (hnum_mero z) (hden_mero z),
      meromorphicOrderAt_mul (hf z) (hP₂_mero z),
      meromorphicOrderAt_mul (hzk_mero z) (hP₁_mero z),
      meromorphicOrderAt_zpow k z, hP₁_mord z, hP₂_mord z]
    have hfz_eq : meromorphicOrderAt f z = (D z : WithTop ℤ) :=
      (WithTop.coe_untop₀_of_ne_top (hf_fin z)).symm.trans
        (congrArg (fun n : ℤ ↦ (n : WithTop ℤ)) (hf.meromorphicOn.divisor_apply (mem_univ z)).symm)
    rw [hfz_eq]
    by_cases hz0 : z = 0
    · subst hz0
      have hkD : k = D 0 := (hf.meromorphicOn.divisor_apply (mem_univ 0)).symm
      simp [hkD]
    · simp only [hz0, ↓reduceIte, zero_add]
      rw [← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
      have hsub : D⁺ z - D⁻ z = D z := posPart_sub_negPart (D z)
      have hzero : D z + D⁻ z - D⁺ z = 0 := by omega
      rw [hzero, WithTop.coe_zero]
  have hu_an : AnalyticOnNhd ℂ u Set.univ := fun z hz ↦
    (hu_nf hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp (hu_ord z).symm.le
  have hu_diff : Differentiable ℂ u := differentiableOn_univ.mp hu_an.differentiableOn
  have hu_ne : ∀ z : ℂ, u z ≠ 0 := fun z ↦
    (hu_nf (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hu_ord z)
  have hq_cod : q =ᶠ[codiscrete ℂ] u := by
    simpa [codiscrete] using toMeromorphicNFOn_eqOn_codiscrete hq_on
  have hq_nev : ValueDistribution.nevanlinnaOrder q ≤ ENNReal.ofReal ρ := by
    have hf_nev : ValueDistribution.nevanlinnaOrder f ≤ ENNReal.ofReal ρ :=
      (ValueDistribution.nevanlinnaOrder_le_ofReal_iff hρ).mpr ho
    have hP₁_nev : ValueDistribution.nevanlinnaOrder P₁ ≤ ENNReal.ofReal ρ :=
      (ValueDistribution.nevanlinnaOrder_le_ofReal_iff hρ).mpr
        ((ValueDistribution.hasOrderLE_iff_orderLE hP₁_diff hρ).mpr hP₁_ord)
    have hP₂_nev : ValueDistribution.nevanlinnaOrder P₂ ≤ ENNReal.ofReal ρ :=
      (ValueDistribution.nevanlinnaOrder_le_ofReal_iff hρ).mpr
        ((ValueDistribution.hasOrderLE_iff_orderLE hP₂_diff hρ).mpr hP₂_ord)
    have hden_nev : ValueDistribution.nevanlinnaOrder ((fun z : ℂ ↦ z ^ k) * P₁)⁻¹ ≤
        ENNReal.ofReal ρ := by
      rw [ValueDistribution.nevanlinnaOrder_inv hden_mero]
      exact (ValueDistribution.nevanlinnaOrder_mul_le hzk_mero hP₁_mero).trans
        (max_le (by simp [nevanlinnaOrder_zpow]) hP₁_nev)
    change ValueDistribution.nevanlinnaOrder ((f * P₂) * ((fun z : ℂ ↦ z ^ k) * P₁)⁻¹) ≤ _
    exact (ValueDistribution.nevanlinnaOrder_mul_le hnum_mero hden_mero.inv).trans
      (max_le ((ValueDistribution.nevanlinnaOrder_mul_le hf hP₂_mero).trans
        (max_le hf_nev hP₂_nev)) hden_nev)
  have hu_hasOrd : ValueDistribution.HasOrderLE u ρ := by
    have hq_hasOrd := (ValueDistribution.nevanlinnaOrder_le_ofReal_iff hρ).mp hq_nev
    intro σ' hσ'
    refine (hq_hasOrd σ' hσ').congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact ValueDistribution.characteristic_congr_codiscrete hq_cod (by linarith)
  have hu_ordLE : TauCeti.OrderLE u ρ :=
    (ValueDistribution.hasOrderLE_iff_orderLE hu_diff hρ).mp hu_hasOrd
  obtain ⟨Q, hQdeg, hQ⟩ :=
    hu_ordLE.exists_eq_cexp_polynomial_eval_of_forall_ne_zero hu_diff hu_ne
  refine ⟨Q, (Nat.cast_le.mpr hQdeg).trans (Nat.floor_le hρ), ?_⟩
  filter_upwards [hq_cod,
    eventually_codiscrete_ne_zero_of_differentiable differentiable_id ⟨1, one_ne_zero⟩,
    eventually_codiscrete_ne_zero_of_differentiable hP₁_diff
      ⟨0, by rw [divisorProduct_zero]; exact one_ne_zero⟩,
    eventually_codiscrete_ne_zero_of_differentiable hP₂_diff
      ⟨0, by rw [divisorProduct_zero]; exact one_ne_zero⟩]
    with z hqz hz0 hP₁z hP₂z
  have hzk_ne : z ^ k ≠ 0 := zpow_ne_zero k hz0
  have hden_ne : z ^ k * P₁ z ≠ 0 := mul_ne_zero hzk_ne hP₁z
  have hrel : f z * P₂ z = u z * (z ^ k * P₁ z) := (div_eq_iff hden_ne).mp hqz
  rw [hQ z] at hrel
  change f z = z ^ k * Complex.exp (Q.eval z) * (P₁ z / P₂ z)
  rw [mul_div_assoc', eq_div_iff hP₂z]
  linear_combination hrel

/-- **General Hadamard Factorization Theorem for Entire Functions of Finite Order.**
For every entire function `f : ℂ → ℂ` that is not identically zero and satisfies
`TauCeti.OrderLE f ρ` with `0 ≤ ρ`, there exists a polynomial `Q : ℂ[X]` with
`(Q.natDegree : ℝ) ≤ ρ` such that for all `z : ℂ`,
`f z = z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) *
  divisorProduct (Nat.floor ρ) (MeromorphicOn.divisor f Set.univ) z`. -/
theorem exists_hadamard_factorization_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : ∃ z₀ : ℂ, f z₀ ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (ho : TauCeti.OrderLE f ρ) :
    ∃ Q : ℂ[X], (Q.natDegree : ℝ) ≤ ρ ∧ ∀ z : ℂ,
      f z = z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) *
        divisorProduct (Nat.floor ρ) (MeromorphicOn.divisor f Set.univ) z := by
  obtain ⟨z₀, hfz₀⟩ := hf0
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hf_mero : Meromorphic f := fun z ↦ (hf_an z (mem_univ z)).meromorphicAt
  have hf_not_cod : ¬ f =ᶠ[codiscrete ℂ] 0 := fun hcod ↦ hfz₀ <|
    (((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).mp (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod z₀))).eq_of_nhds
  have ho_nev : ValueDistribution.HasOrderLE f ρ :=
    (ValueDistribution.hasOrderLE_iff_orderLE hf hρ).mpr ho
  obtain ⟨Q, hQdeg, hcod⟩ := exists_hadamard_factorization_meromorphic hf_mero hf_not_cod hρ ho_nev
  set p : ℕ := Nat.floor ρ
  set D : Function.locallyFinsupp ℂ ℤ := MeromorphicOn.divisor f Set.univ
  have hD_nn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_an
  have hD_pos : D⁺ = D := posPart_eq_self.mpr hD_nn
  have hD_neg : D⁻ = 0 := negPart_eq_zero.mpr hD_nn
  have hk_eq : (meromorphicOrderAt f 0).untop₀ = (analyticOrderNatAt f 0 : ℤ) := by
    rw [← hf_an.meromorphicOn.divisor_apply (mem_univ 0),
      MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn (hf.analyticAt 0)
        (mem_univ 0)]
  obtain ⟨hP_diff, -, -⟩ := orderLE_divisorProduct_of_forall_gt hD_nn hρ fun r hr ↦
    hD_pos ▸ ho_nev.summable_divisor_posPart hf_mero hρ hr
  let rhs : ℂ → ℂ := fun z ↦
    z ^ analyticOrderNatAt f 0 * Complex.exp (Q.eval z) * divisorProduct p D z
  have hrhs_cont : Continuous rhs :=
    ((continuous_id.pow _).mul (Complex.continuous_exp.comp Q.continuous)).mul hP_diff.continuous
  have hcod_rhs : f =ᶠ[codiscrete ℂ] rhs := hcod.mono fun z hz ↦ by
    dsimp only [rhs] at hz ⊢
    change f z = z ^ (meromorphicOrderAt f 0).untop₀ * Complex.exp (Q.eval z) *
      (divisorProduct p D⁺ z / divisorProduct p D⁻ z) at hz
    rw [hk_eq, zpow_natCast, hD_pos, hD_neg, divisorProduct_const_zero, div_one] at hz
    exact hz
  refine ⟨Q, hQdeg, fun z ↦ ?_⟩
  exact (((hf.continuous.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hrhs_cont.continuousAt).mp (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod_rhs z))).eq_of_nhds

/-! ### 5. Finite-Zeros-and-Poles Rational-Exponential Specialization and Witnesses -/

private lemma exists_eq_poly_mul_cexp_poly_divisorProduct_of_finite (p : ℕ)
    (D : Function.locallyFinsupp ℂ ℤ) (hfin : Finite (NonzeroSupport D)) :
    ∃ A R : ℂ[X], A ≠ 0 ∧ ∀ z : ℂ,
      divisorProduct p D z = A.eval z * Complex.exp (R.eval z) := by
  classical
  let : Fintype (NonzeroSupport D) := Fintype.ofFinite (NonzeroSupport D)
  let linPoly (ρ : NonzeroSupport D) : ℂ[X] :=
    (1 - Polynomial.C (ρ : ℂ)⁻¹ * Polynomial.X) ^ (D ρ).toNat
  let expPoly (ρ : NonzeroSupport D) : ℂ[X] :=
    Polynomial.C ((D ρ).toNat : ℂ) *
      ∑ k ∈ Finset.range p,
        Polynomial.C (((ρ : ℂ) ^ (k + 1) * ((k : ℂ) + 1))⁻¹) * Polynomial.X ^ (k + 1)
  set A : ℂ[X] := ∏ ρ : NonzeroSupport D, linPoly ρ
  set R : ℂ[X] := ∑ ρ : NonzeroSupport D, expPoly ρ
  have hA0 : A ≠ 0 := fun h0 ↦ by
    have hev : A.eval 0 = 1 := by
      rw [← coe_evalRingHom, map_prod]
      exact Finset.prod_eq_one fun ρ _ ↦ by simp [linPoly]
    rw [h0, Polynomial.eval_zero] at hev
    exact zero_ne_one hev
  refine ⟨A, R, hA0, fun z ↦ ?_⟩
  rw [divisorProduct_def, tprod_fintype]
  have hfac (ρ : NonzeroSupport D) :
      weierstrassFactor p (z / (ρ : ℂ)) ^ (D ρ).toNat =
        (linPoly ρ).eval z * Complex.exp ((expPoly ρ).eval z) := by
    rw [weierstrassFactor_eq_mul_exp_sum, mul_pow, ← exp_natCast_mul]
    congr 1
    · simp [linPoly, div_eq_inv_mul]
    · congr 1
      dsimp only [expPoly]
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← coe_evalRingHom, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  simp_rw [hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · rw [← coe_evalRingHom, map_prod]
  · rw [← coe_evalRingHom, map_sum]

/-- **Rational-exponential representation for finite-order meromorphic functions with finitely
many zeros and poles.**
If `f : ℂ → ℂ` is meromorphic of finite Nevanlinna order, not codiscretely zero, and has only
finitely many zeros and finitely many poles in `ℂ`, then there exist a nonzero rational function
`q : RatFunc ℂ` (`q ≠ 0`) and a polynomial `P : ℂ[X]` such that
`f =ᶠ[codiscrete ℂ] fun z ↦ ValueDistribution.evalRatFunc q z * Complex.exp (P.eval z)`, with
`1 ≤ P.natDegree` whenever `ValueDistribution.IsTranscendental f`. -/
theorem exists_eq_evalRatFunc_mul_cexp_poly_of_finite_zeros_poles {f : ℂ → ℂ}
    (hf : Meromorphic f) (hfin_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hf0 : ¬ f =ᶠ[codiscrete ℂ] 0)
    (hzeros : {z : ℂ | 0 < ValueDistribution.zeroMultiplicity f z}.Finite)
    (hpoles : {z : ℂ | 0 < ValueDistribution.poleMultiplicity f z}.Finite) :
    ∃ (q : RatFunc ℂ) (P : ℂ[X]),
      q ≠ 0 ∧
      (ValueDistribution.IsTranscendental f → 1 ≤ P.natDegree) ∧
      f =ᶠ[codiscrete ℂ] fun z ↦ ValueDistribution.evalRatFunc q z * Complex.exp (P.eval z) := by
  obtain ⟨ρ, hρ, ho⟩ := hfin_ord
  obtain ⟨Q, -, hcod⟩ := exists_hadamard_factorization_meromorphic hf hf0 hρ ho
  set p : ℕ := Nat.floor ρ
  set D : Function.locallyFinsupp ℂ ℤ := MeromorphicOn.divisor f Set.univ
  set k : ℤ := (meromorphicOrderAt f 0).untop₀
  have hfin_pos : Finite (NonzeroSupport D⁺) :=
    (show {z : ℂ | z ∈ D⁺.support ∧ z ≠ 0}.Finite from hzeros.subset fun z ⟨hz1, _⟩ ↦ by
      rw [Set.mem_ofPred_eq, ValueDistribution.zeroMultiplicity_def]
      rw [Function.mem_support, Function.locallyFinsuppWithin.posPart_apply, posPart_def] at hz1
      dsimp only [D] at hz1; omega).to_subtype
  have hfin_neg : Finite (NonzeroSupport D⁻) :=
    (show {z : ℂ | z ∈ D⁻.support ∧ z ≠ 0}.Finite from hpoles.subset fun z ⟨hz1, _⟩ ↦ by
      rw [Set.mem_ofPred_eq, ValueDistribution.poleMultiplicity_def]
      rw [Function.mem_support, Function.locallyFinsuppWithin.negPart_apply, negPart_def] at hz1
      dsimp only [D] at hz1; omega).to_subtype
  obtain ⟨A₁, R₁, hA₁0, hP₁⟩ :=
    exists_eq_poly_mul_cexp_poly_divisorProduct_of_finite p D⁺ hfin_pos
  obtain ⟨A₂, R₂, hA₂0, hP₂⟩ :=
    exists_eq_poly_mul_cexp_poly_divisorProduct_of_finite p D⁻ hfin_neg
  let zNum : ℂ[X] := if 0 ≤ k then Polynomial.X ^ k.toNat else 1
  let zDen : ℂ[X] := if 0 ≤ k then 1 else Polynomial.X ^ (-k).toNat
  have hzNum0 : zNum ≠ 0 := by
    dsimp [zNum]; split_ifs <;> [exact pow_ne_zero _ Polynomial.X_ne_zero; exact one_ne_zero]
  have hzDen0 : zDen ≠ 0 := by
    dsimp [zDen]; split_ifs <;> [exact one_ne_zero; exact pow_ne_zero _ Polynomial.X_ne_zero]
  set numP : ℂ[X] := zNum * A₁
  set denP : ℂ[X] := zDen * A₂
  have hnumP0 : numP ≠ 0 := mul_ne_zero hzNum0 hA₁0
  have hdenP0 : denP ≠ 0 := mul_ne_zero hzDen0 hA₂0
  set q : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) numP / algebraMap ℂ[X] (RatFunc ℂ) denP
  set P : ℂ[X] := Q + R₁ - R₂
  have hq0 : q ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hnumP0)
    (RatFunc.algebraMap_ne_zero hdenP0)
  have hA₂_ne_cod : ∀ᶠ z : ℂ in codiscrete ℂ, A₂.eval z ≠ 0 :=
    eventually_codiscrete_ne_zero_of_differentiable A₂.differentiable <| by
      by_contra! hall; exact hA₂0 (Polynomial.funext fun z ↦ by simp [hall z])
  have hfeq : f =ᶠ[codiscrete ℂ]
      fun z ↦ ValueDistribution.evalRatFunc q z * Complex.exp (P.eval z) := by
    filter_upwards [hcod, ValueDistribution.evalRatFunc_eq_div_eventuallyEq (r := q) hdenP0 rfl,
      eventually_codiscrete_ne_zero_of_differentiable differentiable_id ⟨1, one_ne_zero⟩,
      hA₂_ne_cod] with z hz hqz hz0 hA₂z
    have hz_ne : z ≠ 0 := hz0
    have hzk_eq : z ^ k = zNum.eval z / zDen.eval z := by
      dsimp [zNum, zDen]
      split_ifs with hk0
      · rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, div_one,
          ← zpow_natCast, Int.toNat_of_nonneg hk0]
      · have hk_neg : 0 ≤ -k := by omega
        rw [Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, one_div,
          ← zpow_natCast, Int.toNat_of_nonneg hk_neg, zpow_neg, inv_inv]
    have hzDen_z : zDen.eval z ≠ 0 := by
      dsimp [zDen]
      split_ifs
      · rw [Polynomial.eval_one]; exact one_ne_zero
      · rw [Polynomial.eval_pow, Polynomial.eval_X]; exact pow_ne_zero _ hz_ne
    have hexpR₂_ne : Complex.exp (R₂.eval z) ≠ 0 := Complex.exp_ne_zero _
    change f z = z ^ k * Complex.exp (Q.eval z) *
      (divisorProduct p D⁺ z / divisorProduct p D⁻ z) at hz
    rw [hz, hP₁ z, hP₂ z, hzk_eq, hqz]
    simp only [numP, denP, P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Complex.exp_sub, Complex.exp_add]
    field_simp [hzDen_z, hA₂z, hexpR₂_ne]
  refine ⟨q, P, hq0, fun htrans ↦ ?_, hfeq⟩
  by_contra hdeg
  have hP0 : P.natDegree = 0 := by omega
  have hP_const : ∀ z : ℂ, P.eval z = P.coeff 0 := fun z ↦ by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
    simp
  set c : ℂ := Complex.exp (P.coeff 0)
  have hrat : ValueDistribution.IsRationalFunction f := by
    rw [ValueDistribution.isRationalFunction_def]
    refine ⟨q * RatFunc.C c, hfeq.trans ?_⟩
    filter_upwards [ValueDistribution.evalRatFunc_mul_eventuallyEq q (RatFunc.C c)] with z hz
    rw [hz, ValueDistribution.evalRatFunc_C, hP_const z]
  obtain ⟨C, hC_pos, hC⟩ := hrat.isBigO_characteristic_log.exists_pos
  rw [ValueDistribution.isTranscendental_def] at htrans
  obtain ⟨-, hT_pos_ev, hlim⟩ := htrans
  have hlow : ∀ᶠ r : ℝ in atTop, C⁻¹ ≤ Real.log r / ValueDistribution.characteristic f ⊤ r := by
    filter_upwards [eventually_ge_atTop (Real.exp 1), hT_pos_ev, hC.bound] with r hr_exp hT_pos hCr
    have hlog_ge1 : 1 ≤ Real.log r := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr_exp
    have hlog_pos : 0 < Real.log r := zero_lt_one.trans_le hlog_ge1
    rw [Real.norm_of_nonneg hT_pos.le, Real.norm_of_nonneg hlog_pos.le] at hCr
    calc C⁻¹ = Real.log r / (C * Real.log r) := by field_simp [hC_pos.ne', hlog_pos.ne']
      _ ≤ Real.log r / ValueDistribution.characteristic f ⊤ r :=
          div_le_div_of_nonneg_left hlog_pos.le hT_pos hCr
  obtain ⟨r, hge, hlt⟩ :=
    (hlow.and (hlim.eventually (Iio_mem_nhds (inv_pos.mpr hC_pos)))).exists
  linarith

/-- Non-vacuity witness at order `3`: the meromorphic function
`z ↦ (z - 1) * Complex.exp (z ^ 3) / (z + 1)` is meromorphic, not codiscretely zero, and satisfies
`ValueDistribution.HasOrderLE · 3`, jointly inhabiting the hypotheses of
`Complex.exists_hadamard_factorization_meromorphic` beyond order two. -/
theorem hasOrderLE_rat_mul_cexp_cube :
    Meromorphic (fun z : ℂ ↦ (z - 1) * Complex.exp (z ^ 3) / (z + 1)) ∧
      ¬ (fun z : ℂ ↦ (z - 1) * Complex.exp (z ^ 3) / (z + 1)) =ᶠ[codiscrete ℂ] 0 ∧
      ValueDistribution.HasOrderLE (fun z : ℂ ↦ (z - 1) * Complex.exp (z ^ 3) / (z + 1)) 3 := by
  set f : ℂ → ℂ := fun z ↦ (z - 1) * Complex.exp (z ^ 3) / (z + 1)
  have hp1_diff : Differentiable ℂ (fun z : ℂ ↦ z - 1) :=
    differentiable_id.sub (differentiable_const 1)
  have hp2_diff : Differentiable ℂ (fun z : ℂ ↦ z + 1) :=
    differentiable_id.add (differentiable_const 1)
  have hexp_diff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (z ^ 3)) := by fun_prop
  have hp1_mero : Meromorphic (fun z : ℂ ↦ z - 1) := fun z ↦ (hp1_diff.analyticAt z).meromorphicAt
  have hp2_mero : Meromorphic (fun z : ℂ ↦ z + 1) := fun z ↦ (hp2_diff.analyticAt z).meromorphicAt
  have hexp_mero : Meromorphic (fun z : ℂ ↦ Complex.exp (z ^ 3)) :=
    fun z ↦ (hexp_diff.analyticAt z).meromorphicAt
  have hf_mero : Meromorphic f := (hp1_mero.mul hexp_mero).div hp2_mero
  have hf_not_cod : ¬ f =ᶠ[codiscrete ℂ] 0 := by
    intro hcod
    have hcont0 : ContinuousAt f 0 :=
      ((hp1_diff.continuous.continuousAt.mul hexp_diff.continuous.continuousAt).div
        hp2_diff.continuous.continuousAt (by norm_num))
    have hf0 : f 0 = 0 :=
      ((hcont0.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE continuousAt_const).mp
        (mem_codiscrete_iff_forall_mem_nhdsNE.mp hcod 0)).eq_of_nhds
    norm_num [f] at hf0
  have hord : ValueDistribution.nevanlinnaOrder f ≤ (3 : ℝ≥0∞) := by
    have h1 : ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ z - 1) = 0 := by
      have heq : (fun z : ℂ ↦ z - 1) = (Polynomial.X - 1 : ℂ[X]).eval := by ext z; simp
      rw [heq, ValueDistribution.nevanlinnaOrder_polynomial_eval]
    have h2 : ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ z + 1)⁻¹ = 0 := by
      rw [ValueDistribution.nevanlinnaOrder_inv hp2_mero]
      have heq : (fun z : ℂ ↦ z + 1) = (Polynomial.X + 1 : ℂ[X]).eval := by ext z; simp
      rw [heq, ValueDistribution.nevanlinnaOrder_polynomial_eval]
    have h3 : ValueDistribution.nevanlinnaOrder (fun z : ℂ ↦ Complex.exp (z ^ 3)) = 3 :=
      ValueDistribution.nevanlinnaOrder_cexp_pow (by norm_num : 1 ≤ 3)
    change ValueDistribution.nevanlinnaOrder
      (((fun z : ℂ ↦ z - 1) * (fun z : ℂ ↦ Complex.exp (z ^ 3))) * (fun z : ℂ ↦ z + 1)⁻¹) ≤ 3
    refine (ValueDistribution.nevanlinnaOrder_mul_le (hp1_mero.mul hexp_mero) hp2_mero.inv).trans ?_
    refine max_le ((ValueDistribution.nevanlinnaOrder_mul_le hp1_mero hexp_mero).trans ?_) ?_
    · simp [h1, h3]
    · simp [h2]
  exact ⟨hf_mero, hf_not_cod,
    (ValueDistribution.nevanlinnaOrder_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3)).mp
      (by simpa using hord)⟩

/-- Non-vacuity witness vanishing at the origin: `Complex.sin` is entire of growth order at most
`1` with `analyticOrderNatAt Complex.sin 0 = 1`, jointly inhabiting the hypotheses of
`Complex.exists_hadamard_factorization_entire` with nontrivial origin power `z ^ 1`. -/
theorem orderLE_sin_one_witness :
    Differentiable ℂ Complex.sin ∧ Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 ∧
      analyticOrderNatAt Complex.sin 0 = 1 ∧ TauCeti.OrderLE Complex.sin 1 := by
  refine ⟨Complex.differentiable_sin, ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    exact one_ne_zero
  · have han : AnalyticAt ℂ Complex.sin 0 := Complex.differentiable_sin.analyticAt 0
    have h1 : analyticOrderAt Complex.sin 0 = 1 :=
      han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero Complex.sin_zero
        (by rw [Complex.deriv_sin, Complex.cos_zero]; exact one_ne_zero)
    rw [analyticOrderNatAt, h1, ENat.toNat_one]
  · have hsin_eq : Complex.sin = fun z : ℂ ↦
        (2 * Complex.I)⁻¹ * (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) := by
      ext z
      rw [Complex.sin, show z * Complex.I = Complex.I * z by ring,
        show -z * Complex.I = -Complex.I * z by ring]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    rw [hsin_eq]
    exact ((TauCeti.orderLE_cexp_mul Complex.I).sub
      (TauCeti.orderLE_cexp_mul (-Complex.I))).const_mul (2 * Complex.I)⁻¹

/-- **Sharpness of the finite-order hypothesis in Hadamard's factorization theorem.**
The iterated exponential `z ↦ Complex.exp (Complex.exp z)` is entire and nowhere zero on `ℂ`,
yet there do not exist `k : ℕ` and `Q : ℂ[X]` such that
`∀ z : ℂ, Complex.exp (Complex.exp z) = z ^ k * Complex.exp (Q.eval z)`. -/
theorem not_exists_eq_pow_mul_cexp_poly_cexp_cexp :
    Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.exp z)) ∧
      (∀ z : ℂ, Complex.exp (Complex.exp z) ≠ 0) ∧
      ¬ ∃ (k : ℕ) (Q : ℂ[X]), ∀ z : ℂ,
        Complex.exp (Complex.exp z) = z ^ k * Complex.exp (Q.eval z) := by
  refine ⟨Complex.differentiable_exp.comp Complex.differentiable_exp,
    fun _ ↦ Complex.exp_ne_zero _, ?_⟩
  rintro ⟨k, Q, heq⟩
  have hzk : TauCeti.OrderLE (fun z : ℂ ↦ z ^ k) Q.natDegree := by
    have hp : (fun z : ℂ ↦ z ^ k) = (Polynomial.X ^ k : ℂ[X]).eval := by ext z; simp
    rw [hp]; exact (Polynomial.X ^ k : ℂ[X]).orderLE_eval.mono (Nat.cast_nonneg _)
  have hprod : TauCeti.OrderLE (fun z : ℂ ↦ z ^ k * Complex.exp (Q.eval z)) Q.natDegree :=
    hzk.mul Q.orderLE_cexp_eval
  have hfun : (fun z : ℂ ↦ Complex.exp (Complex.exp z)) =
      fun z : ℂ ↦ z ^ k * Complex.exp (Q.eval z) := funext heq
  exact TauCeti.not_isFiniteOrder_cexp_cexp (hfun ▸ hprod.isFiniteOrder)

end Complex
