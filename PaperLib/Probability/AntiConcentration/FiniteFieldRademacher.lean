/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Finite-Field Littlewood--Offord Anticoncentration for Rademacher Sums

Elementary discrete Fourier-analytic anticoncentration bounds for Rademacher linear
combinations $\sum_{i \in I} \varepsilon_i v_i$ over an odd prime field $\mathbb{F}_q$.
For any nonempty subset $I$ of size $|I| \le q$ and nonzero steps $v_i \in \mathbb{F}_q^\times$,
every point mass is bounded by $6 |I|^{-1/2}$ (strengthening the classical $129 |I|^{-1/2}$
bound).

## Main declarations

* `ProbabilityTheory.card_filter_rademacherSum_zmod_le`:
  Boolean-cube anticoncentration bound $6 |I|^{-1/2}$ over `ZMod q` for arbitrary nonzero steps.
* `ProbabilityTheory.card_filter_rademacherSum_zmod_pow_le`:
  specialization to power steps $i \mapsto a^i$ ($a \in \mathbb{F}_q^\times$).
* `ProbabilityTheory.measureReal_rademacherSum_zmod_eq_le`:
  fair coin-flip `Measure.infinitePi` corollary on `α → Bool`.
* `ProbabilityTheory.measureReal_rademacherSum_zmod_pow_eq_le`:
  `Measure.infinitePi` corollary for power steps $i \mapsto a^i$.
* `ProbabilityTheory.exists_nontrivial_rademacherSum_zmod_witness`,
  `ProbabilityTheory.exists_rademacherSum_zmod_violates_of_empty`,
  `ProbabilityTheory.exists_rademacherSum_zmod_violates_of_zero_coeff`,
  `ProbabilityTheory.exists_rademacherSum_zmod_violates_of_card_gt`:
  joint non-vacuity and sharpness witnesses for `1 ≤ I.card`, `v i ≠ 0`, and `I.card ≤ q`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Discrete Fourier inversion on `ZMod q` -/

section DiscreteFourier

private noncomputable def zmodUnitRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

private noncomputable def zmodChar (q : ℕ) (t : ZMod q) : ℂ :=
  (zmodUnitRoot q) ^ t.val

private lemma zmodUnitRoot_pow_self {q : ℕ} (hq : q ≠ 0) : (zmodUnitRoot q) ^ q = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [zmodUnitRoot, ← Complex.exp_natCast_mul,
    show (q : ℂ) * (2 * Real.pi * Complex.I / (q : ℂ)) = 2 * Real.pi * Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

private lemma zmodUnitRoot_ne_one {q : ℕ} (hq : 1 < q) : zmodUnitRoot q ≠ 1 := by
  intro h; rw [zmodUnitRoot, Complex.exp_eq_one_iff] at h; rcases h with ⟨k, hk⟩
  have hq0 : (0 : ℝ) < q := by positivity
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show 2 * Real.pi * Complex.I / (q : ℂ) = ((2 * Real.pi / q : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    show (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring] at hk
  have him := congr_arg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero] at him
  have h1 : (1 : ℝ) / q = k := mul_right_cancel₀ hpi.ne' (by rw [← him]; ring)
  have hk_lt : k < 1 :=
    by exact_mod_cast h1.symm.trans_lt ((div_lt_one hq0).mpr (by exact_mod_cast hq))
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast h1.symm.trans_gt (div_pos zero_lt_one hq0)
  omega

private lemma zmodChar_zero (q : ℕ) : zmodChar q 0 = 1 := by simp [zmodChar, ZMod.val_zero]

private lemma zmodChar_add {q : ℕ} (hq : q ≠ 0) (a b : ZMod q) :
    zmodChar q (a + b) = zmodChar q a * zmodChar q b := by
  have : NeZero q := ⟨hq⟩
  simp only [zmodChar, ZMod.val_add]
  calc (zmodUnitRoot q) ^ ((a.val + b.val) % q)
      = ((zmodUnitRoot q) ^ q) ^ ((a.val + b.val) / q) *
          (zmodUnitRoot q) ^ ((a.val + b.val) % q) := by
        rw [zmodUnitRoot_pow_self hq, one_pow, one_mul]
    _ = (zmodUnitRoot q) ^ (a.val + b.val) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ = (zmodUnitRoot q) ^ a.val * (zmodUnitRoot q) ^ b.val := pow_add _ _ _

private lemma zmodChar_neg {q : ℕ} (hq : q ≠ 0) (a : ZMod q) :
    zmodChar q (-a) = (zmodChar q a)⁻¹ := by
  have h := zmodChar_add hq (-a) a; rw [neg_add_cancel, zmodChar_zero] at h
  exact eq_inv_of_mul_eq_one_left h.symm

private lemma zmodChar_eq_cexp (q : ℕ) (t : ZMod q) :
    zmodChar q t = Complex.exp (2 * Real.pi * (t.val : ℂ) / (q : ℂ) * Complex.I) := by
  rw [zmodChar, zmodUnitRoot, ← Complex.exp_natCast_mul]; congr 1; ring

private lemma norm_zmodChar (q : ℕ) (t : ZMod q) : ‖zmodChar q t‖ = 1 := by
  rw [zmodChar_eq_cexp, show (2 * Real.pi * (t.val : ℂ) / (q : ℂ)) * Complex.I =
    (((2 * Real.pi * (t.val : ℝ) / (q : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zmodChar_add_neg_div_two {q : ℕ} (hq : q ≠ 0) (t : ZMod q) :
    (zmodChar q t + zmodChar q (-t)) / 2 =
      (Real.cos (2 * Real.pi * (t.val : ℝ) / q) : ℂ) := by
  rw [zmodChar_neg hq t, zmodChar_eq_cexp, ← Complex.exp_neg]
  set θ : ℝ := 2 * Real.pi * (t.val : ℝ) / q
  rw [show (2 * Real.pi * (t.val : ℂ) / (q : ℂ)) * Complex.I = (θ : ℂ) * Complex.I by
      simp only [θ]; push_cast; ring, Complex.exp_mul_I,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
  norm_cast; simp [Real.cos_neg, Real.sin_neg]; ring

private lemma sum_zmodChar_mul_eq {q : ℕ} [Fact (Nat.Prime q)] (y : ZMod q) :
    ∑ ξ : ZMod q, zmodChar q (y * ξ) = if y = 0 then (q : ℂ) else 0 := by
  have hprime : Nat.Prime q := Fact.out
  split_ifs with hy
  · subst hy; simp [zmodChar_zero, ZMod.card]
  · have hbij : ∑ ξ : ZMod q, zmodChar q (y * ξ) = ∑ u : ZMod q, zmodChar q u :=
      Fintype.sum_equiv (Equiv.mulLeft₀ y hy) _ _ (fun _ ↦ rfl)
    have hrange : ∑ u : ZMod q, zmodChar q u = ∑ k ∈ Finset.range q, (zmodUnitRoot q) ^ k :=
      Finset.sum_bij (fun u _ ↦ u.val) (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
        (fun _ _ _ _ h ↦ ZMod.val_injective q h)
        (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, hrange, geom_sum_eq (zmodUnitRoot_ne_one hprime.one_lt),
      zmodUnitRoot_pow_self hprime.ne_zero, sub_self, zero_div]

private lemma card_filter_rademacherSum_zmod_le_fourier {α : Type*} [DecidableEq α]
    {q : ℕ} [Fact (Nat.Prime q)] (I : Finset α) (v : α → ZMod q) (x : ZMod q) :
    ((Finset.univ.filter fun ε : I → Bool ↦
        (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
      (2 : ℝ) ^ I.card ≤
      1 / (q : ℝ) + (1 / (q : ℝ)) *
        ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
          ∏ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| := by
  have hprime : Nat.Prime q := Fact.out
  have hq0 : q ≠ 0 := hprime.ne_zero
  let S : (I → Bool) → ZMod q := fun ε ↦ ∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i
  have hsum_lhs :
      ∑ ε : I → Bool, ∑ ξ : ZMod q, zmodChar q ((S ε - x) * ξ) =
        (q : ℂ) * ((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℂ) := by
    simp_rw [fun ε ↦ by simpa [sub_eq_zero] using sum_zmodChar_mul_eq (S ε - x)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  have hprod : ∀ ξ : ZMod q,
      ∑ ε : I → Bool, zmodChar q ((S ε - x) * ξ) =
        zmodChar q (-x * ξ) * ∏ i : I, (2 : ℂ) *
          (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q) : ℂ) := by
    intro ξ
    have hdecomp : ∀ ε : I → Bool, zmodChar q ((S ε - x) * ξ) = zmodChar q (-x * ξ) *
        ∏ i : I, zmodChar q (if ε i then v i * ξ else -(v i * ξ)) := by
      intro ε
      have harg : (S ε - x) * ξ = -x * ξ + ∑ i : I, (if ε i then v i * ξ else -(v i * ξ)) := by
        rw [sub_eq_add_neg, add_mul, add_comm, neg_mul]; congr 1; simp only [S, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; cases ε i <;> simp [neg_mul]
      rw [harg, zmodChar_add hq0]; congr 1
      induction (Finset.univ : Finset I) using Finset.induction_on with
      | empty => simp [zmodChar_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodChar_add hq0, ih]
    simp_rw [hdecomp, ← Finset.mul_sum]; congr 1
    rw [← Fintype.prod_sum (fun (i : I) (b : Bool) ↦
      zmodChar q (if b then v i * ξ else -(v i * ξ)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]
    linear_combination 2 * zmodChar_add_neg_div_two hq0 (v i * ξ)
  have hident :
      (((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) / (2 : ℝ) ^ I.card : ℂ) =
        (1 / (q : ℂ)) * ∑ ξ : ZMod q, zmodChar q (-x * ξ) *
          ∏ i : I, (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q) : ℂ) := by
    have h1 := hsum_lhs
    rw [Finset.sum_comm] at h1; simp_rw [hprod] at h1
    have h2 : ∀ ξ : ZMod q,
        zmodChar q (-x * ξ) *
            ∏ i : I, (2 : ℂ) * (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q) : ℂ) =
          (2 : ℂ) ^ I.card * (zmodChar q (-x * ξ) *
            ∏ i : I, (Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q) : ℂ)) := fun ξ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]; ring
    simp_rw [h2, ← Finset.mul_sum] at h1
    rw [show (((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) / (2 : ℝ) ^ I.card : ℂ) =
        ((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℂ) / (2 : ℂ) ^ I.card by
        push_cast; rfl,
      div_eq_iff (pow_ne_zero _ two_ne_zero), mul_comm _ ((2 : ℂ) ^ I.card), ← mul_assoc,
      mul_comm ((2 : ℂ) ^ I.card) (1 / (q : ℂ)), mul_assoc, h1, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hq0), one_mul]
  have hre := congr_arg Complex.re hident
  have hlhs_re :
      ((((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) /
        (2 : ℝ) ^ I.card : ℂ)).re =
        ((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) / (2 : ℝ) ^ I.card := by
    norm_cast
  rw [hlhs_re, show (1 / (q : ℂ)) = ((1 / (q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q)),
    show (zmodChar q (-x * 0) *
      ∏ i : I, (Real.cos (2 * Real.pi * ((v i * 0).val : ℝ) / q) : ℂ)).re = 1 by
      simp [mul_zero, zmodChar_zero, ZMod.val_zero], mul_add, mul_one] at hre
  rw [hre]
  gcongr with ξ _
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_zmodChar, one_mul, norm_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ Complex.norm_real _

end DiscreteFourier

/-! ### 2. Weighted AM--GM and `ZMod` bijection -/

section ZModSymmetry

private lemma prod_abs_cos_le_avg_pow {α : Type*} (q : ℕ)
    (I : Finset α) (hI : 1 ≤ I.card) (v : α → ZMod q) (ξ : ZMod q) :
    ∏ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ≤
      (1 / (I.card : ℝ)) *
        ∑ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ^ I.card := by
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : I ↦ (1 : ℝ) / I.card)
    (fun i : I ↦ |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ^ I.card)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one_div_cancel hI_pos.ne'])
    (fun _ _ ↦ by positivity)
  have hsimp_lhs :
      ∏ i : I, (|Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ^ I.card) ^
          ((1 : ℝ) / I.card) =
        ∏ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      mul_one_div_cancel hI_pos.ne', Real.rpow_one]
  rw [hsimp_lhs, ← Finset.mul_sum] at hgm; exact hgm

private lemma abs_cos_two_pi_val_eq_cos_pi_natAbs_valMinAbs {q : ℕ} [Fact (Nat.Prime q)]
    (b : ZMod q) :
    |Real.cos (2 * Real.pi * (b.val : ℝ) / q)| =
      Real.cos (Real.pi * ((2 * b).valMinAbs.natAbs : ℝ) / q) := by
  have hprime : Nat.Prime q := Fact.out
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hprime.pos
  have : NeZero q := ⟨hprime.ne_zero⟩
  have hmod : ((2 * b).valMinAbs : ZMod q) = ((2 * (b.val : ℤ) : ℤ) : ZMod q) := by
    rw [ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ 2 * (b.val : ℤ) - (2 * b).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  have hangle : 2 * Real.pi * (b.val : ℝ) / q =
      Real.pi * ((2 * b).valMinAbs : ℝ) / q + (k : ℝ) * Real.pi := by
    have hkR : 2 * (b.val : ℝ) = ((2 * b).valMinAbs : ℝ) + (q : ℝ) * (k : ℝ) := by
      exact_mod_cast eq_add_of_sub_eq' hk
    field_simp; linarith
  have habs_int : |Real.cos (Real.pi * ((2 * b).valMinAbs : ℝ) / q + (k : ℝ) * Real.pi)| =
      |Real.cos (Real.pi * ((2 * b).valMinAbs : ℝ) / q)| := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) + Real.pi by
        push_cast; ring, ← add_assoc, Real.cos_add_pi, abs_neg, Real.cos_add_int_mul_two_pi]
  rw [hangle, habs_int]
  have hnatAbs : |Real.cos (Real.pi * ((2 * b).valMinAbs : ℝ) / q)| =
      |Real.cos (Real.pi * ((2 * b).valMinAbs.natAbs : ℝ) / q)| := by
    rcases Int.natAbs_eq (2 * b).valMinAbs with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, mul_neg, neg_div]
      rw [Real.cos_neg]
  rw [hnatAbs, abs_of_nonneg]
  refine Real.cos_nonneg_of_mem_Icc ⟨by
      have : (0 : ℝ) ≤ Real.pi * ((2 * b).valMinAbs.natAbs : ℝ) / q := by positivity
      linarith [Real.pi_pos], ?_⟩
  have hleR : ((2 * b).valMinAbs.natAbs : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hq_pos two_pos]
    have : (2 : ℝ) * ((2 * b).valMinAbs.natAbs : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (ZMod.natAbs_valMinAbs_le (2 * b))).trans
        (Nat.mul_div_le q 2)
    linarith
  linarith [mul_le_mul_of_nonneg_left hleR Real.pi_pos.le,
    mul_div_assoc Real.pi ((2 * b).valMinAbs.natAbs : ℝ) q]

private lemma sum_erase_zero_abs_cos_pow_eq {q : ℕ} [Fact (Nat.Prime q)]
    (hq_odd : q ≠ 2) {v : ZMod q} (hv : v ≠ 0) (n : ℕ) :
    ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
        |Real.cos (2 * Real.pi * ((v * ξ).val : ℝ) / q)| ^ n =
      2 * ∑ m ∈ Finset.Icc 1 ((q - 1) / 2),
        (Real.cos (Real.pi * (m : ℝ) / q)) ^ n := by
  have hprime : Nat.Prime q := Fact.out
  have : NeZero q := ⟨hprime.ne_zero⟩
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h; rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h
    exact hq_odd (by have := Nat.le_of_dvd zero_lt_two h; have := hprime.two_le; omega)
  have hc_ne : 2 * v ≠ 0 := mul_ne_zero h2_ne hv
  have hbij :
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
          |Real.cos (2 * Real.pi * ((v * ξ).val : ℝ) / q)| ^ n =
        ∑ u ∈ Finset.univ.erase (0 : ZMod q),
          (Real.cos (Real.pi * (u.valMinAbs.natAbs : ℝ) / q)) ^ n :=
    Finset.sum_bij (fun ξ _ ↦ 2 * v * ξ)
      (fun _ hξ ↦ by
        rw [Finset.mem_erase] at hξ ⊢; exact ⟨mul_ne_zero hc_ne hξ.1, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hc_ne h)
      (fun u hu ↦ by
        rw [Finset.mem_erase] at hu
        exact ⟨(2 * v)⁻¹ * u, Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hc_ne) hu.1,
          Finset.mem_univ _⟩, by rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]⟩)
      (fun ξ _ ↦ by rw [abs_cos_two_pi_val_eq_cos_pi_natAbs_valMinAbs (v * ξ), mul_assoc])
  rw [hbij]
  have hq_odd_nat : q % 2 = 1 := hprime.eq_two_or_odd.resolve_left hq_odd
  have hdiv2 : q / 2 = (q - 1) / 2 := by omega
  have hmaps : ∀ u ∈ Finset.univ.erase (0 : ZMod q),
      u.valMinAbs.natAbs ∈ Finset.Icc 1 ((q - 1) / 2) := fun u hu ↦ Finset.mem_Icc.mpr
    ⟨Int.natAbs_pos.mpr (mt (ZMod.valMinAbs_eq_zero u).mp (Finset.mem_erase.mp hu).1),
      by simpa [hdiv2] using ZMod.natAbs_valMinAbs_le u⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hm_ne0 : (m : ZMod q) ≠ 0 := fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact Nat.not_dvd_of_pos_of_lt hm.1 (by omega) h
  have hm_ne_neg : (m : ZMod q) ≠ -(m : ZMod q) := fun h ↦ by
    rcases mul_eq_zero.mp (show (2 : ZMod q) * (m : ZMod q) = 0 by linear_combination h) with
      h2 | hm0
    · exact h2_ne h2
    · exact hm_ne0 hm0
  have hm_valMinAbs : (m : ZMod q).valMinAbs.natAbs = m := by
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  have hfib : (Finset.univ.erase (0 : ZMod q)).filter (fun u ↦ u.valMinAbs.natAbs = m) =
      {(m : ZMod q), -(m : ZMod q)} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hu⟩ ↦ ?_, ?_⟩
    · rwa [← hm_valMinAbs, ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs] at hu
    · rintro (rfl | rfl)
      · exact ⟨hm_ne0, hm_valMinAbs⟩
      · exact ⟨neg_ne_zero.mpr hm_ne0, by rw [ZMod.natAbs_valMinAbs_neg, hm_valMinAbs]⟩
  rw [hfib, Finset.sum_pair hm_ne_neg, ZMod.natAbs_valMinAbs_neg, hm_valMinAbs, two_mul]

end ZModSymmetry

/-! ### 3. Elementary cosine-power sum bound -/

section CosineSumBound

private lemma cos_pi_mul_le_exp {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ Real.cos (Real.pi * u) ∧ Real.cos (Real.pi * u) ≤ Real.exp (-2 * u ^ 2) := by
  have hnonneg : 0 ≤ Real.cos (Real.pi * u) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hu0],
      by linarith [mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le]⟩
  have habs : |Real.pi * u| ≤ Real.pi := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hu0)]
    linarith [mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le, Real.pi_pos]
  have hcos := Real.cos_le_one_sub_mul_cos_sq habs
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show 1 - 2 / Real.pi ^ 2 * (Real.pi * u) ^ 2 = 1 - 2 * u ^ 2 by field_simp] at hcos
  exact ⟨hnonneg, hcos.trans (by linarith [Real.add_one_le_exp (-2 * u ^ 2)])⟩

private lemma sum_Icc_telescoping (K N : ℕ) (hK : 1 ≤ K) (hKN : K + 1 ≤ N) :
    ∑ m ∈ Finset.Icc (K + 1) N, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
      1 / (K : ℝ) - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le hKN with hEq | hLt
    · have : K = N := by omega
      subst this; simp
    · have hsplit : Finset.Icc (K + 1) (N + 1) = insert (N + 1) (Finset.Icc (K + 1) N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
        ih (by omega)]
      push_cast; ring

private lemma sum_Icc_one_div_sq_le (K M : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc (K + 1) M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rcases lt_or_ge M (K + 1) with hlt | hle
  · rw [Finset.Icc_eq_empty_iff.mpr (by omega), Finset.sum_empty]; positivity
  · have hterm : ∀ m ∈ Finset.Icc (K + 1) M,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      intro m hm; rw [Finset.mem_Icc] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_succ hK).trans hm.1
      have hm0 : (0 : ℝ) < m := by linarith
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hm1.ne' hm0.ne', one_mul, mul_one,
        show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [sum_Icc_telescoping K M hK hle]
    linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

private lemma sum_Icc_cos_pi_pow_le {q n : ℕ} (hq : 2 < q) (hn1 : 1 ≤ n) (hnq : n ≤ q) :
    ∑ m ∈ Finset.Icc 1 ((q - 1) / 2), (Real.cos (Real.pi * (m : ℝ) / q)) ^ n ≤
      (5 / 2 : ℝ) * ((q : ℝ) / Real.sqrt n) := by
  set M : ℕ := (q - 1) / 2
  set K : ℕ := Nat.ceil ((q : ℝ) / Real.sqrt n)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hK_pos_nat : 1 ≤ K := Nat.ceil_pos.mpr (div_pos hq_pos hsqrt_pos)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_ge : (q : ℝ) / Real.sqrt n ≤ K := Nat.le_ceil _
  have hK_lt : (K : ℝ) < (q : ℝ) / Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hunion : Finset.Icc 1 M = Finset.Icc 1 (min K M) ∪ Finset.Icc (K + 1) M := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (min K M)) (Finset.Icc (K + 1) M) :=
    Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by rw [Finset.mem_Icc] at hm1 hm2; omega
  rw [hunion, Finset.sum_union hdisj]
  have hm_half : ∀ {m}, m ≤ M → (m : ℝ) / q ≤ 1 / 2 := fun {m} hmM ↦ by
    rw [div_le_div_iff₀ hq_pos two_pos]; exact_mod_cast (show m * 2 ≤ 1 * q by omega)
  have hfirst : ∑ m ∈ Finset.Icc 1 (min K M), (Real.cos (Real.pi * (m : ℝ) / q)) ^ n ≤ (K : ℝ) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun m hm ↦ ?_).trans ?_
    · rw [Finset.mem_Icc] at hm
      have hcos := (cos_pi_mul_le_exp (by positivity) (hm_half (hm.2.trans (min_le_right K M)))).1
      rw [← mul_div_assoc] at hcos; exact pow_le_one₀ hcos (Real.cos_le_one _)
    · simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      exact_mod_cast (show min K M ≤ K by omega)
  have hsecond : ∑ m ∈ Finset.Icc (K + 1) M, (Real.cos (Real.pi * (m : ℝ) / q)) ^ n ≤
      (q : ℝ) ^ 2 / (2 * (n : ℝ)) * (1 / (K : ℝ)) := by
    have hle_inv : ∀ m ∈ Finset.Icc (K + 1) M, (Real.cos (Real.pi * (m : ℝ) / q)) ^ n ≤
        (q : ℝ) ^ 2 / (2 * (n : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ 2) := by
      intro m hm; rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      obtain ⟨hcos_nonneg, hcos_exp⟩ := cos_pi_mul_le_exp (by positivity) (hm_half hm.2)
      set t : ℝ := 2 * (n : ℝ) * ((m : ℝ) / q) ^ 2
      have ht_pos : 0 < t := by positivity
      have hpow : (Real.cos (Real.pi * ((m : ℝ) / q))) ^ n ≤ Real.exp (-t) := by
        refine (pow_le_pow_left₀ hcos_nonneg hcos_exp n).trans_eq ?_
        rw [← exp_natCast_mul]; congr 1; simp only [t]; ring
      have hexp_inv : Real.exp (-t) ≤ 1 / t := by
        rw [Real.exp_neg, le_div_iff₀ ht_pos]
        exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t])
          (by positivity)).trans_eq (inv_mul_cancel₀ (Real.exp_pos t).ne')
      rw [mul_div_assoc]; exact hpow.trans (hexp_inv.trans_eq (by simp only [t]; field_simp))
    refine (Finset.sum_le_sum hle_inv).trans ?_
    rw [← Finset.mul_sum]; gcongr; exact sum_Icc_one_div_sq_le K M hK_pos_nat
  have hsqrt_le_q : Real.sqrt (n : ℝ) ≤ q := by
    have : (n : ℝ) ≤ q := by exact_mod_cast hnq
    have : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hq_pos.le)
  have h1_le : (1 : ℝ) ≤ (q : ℝ) / Real.sqrt n := (one_le_div hsqrt_pos).mpr hsqrt_le_q
  have hsec_bound : (q : ℝ) ^ 2 / (2 * (n : ℝ)) * (1 / (K : ℝ)) ≤
      (1 / 2 : ℝ) * ((q : ℝ) / Real.sqrt n) := by
    have hinv_K : 1 / (K : ℝ) ≤ Real.sqrt n / q := by
      rw [div_le_div_iff₀ hK_pos hq_pos, one_mul, ← div_le_iff₀' hsqrt_pos]; exact hK_ge
    calc (q : ℝ) ^ 2 / (2 * (n : ℝ)) * (1 / (K : ℝ))
        ≤ (q : ℝ) ^ 2 / (2 * (n : ℝ)) * (Real.sqrt n / q) := by gcongr
      _ = (1 / 2 : ℝ) * ((q : ℝ) / Real.sqrt n) := by
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          field_simp; rw [sq, hsq]
  linarith

end CosineSumBound

/-! ### 4. Finite-field Littlewood--Offord bounds, `infinitePi` corollaries, and sharpness -/

section MainTheorems

/-- Finite-field Littlewood--Offord anticoncentration over an odd prime field `ZMod q`:
for any nonempty finite index set `I` with `I.card ≤ q`, any nonzero weights `v i ≠ 0` on `I`,
and any target `x : ZMod q`, the fraction of sign vectors `ε : I → Bool` with
`∑ i, (±1) * v i = x` is at most `6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem card_filter_rademacherSum_zmod_le {α : Type*} [DecidableEq α]
    {q : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2)
    (I : Finset α) (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ q)
    (v : α → ZMod q) (hv : ∀ i ∈ I, v i ≠ 0) (x : ZMod q) :
    ((Finset.univ.filter fun ε : I → Bool ↦
        (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
      (2 : ℝ) ^ I.card ≤ 6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hprime : Nat.Prime q := Fact.out
  have hq_gt_two : 2 < q := lt_of_le_of_ne hprime.two_le hq_odd.symm
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hprime.pos
  have hI_real_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI_pos
  have hsqrt_pos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.mpr hI_real_pos
  have hsum_i :
      ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
          ∏ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ≤
        5 * (q : ℝ) / Real.sqrt I.card := by
    calc ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
          ∏ i : I, |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)|
        ≤ (1 / (I.card : ℝ)) * ∑ i : I, ∑ ξ ∈ Finset.univ.erase (0 : ZMod q),
            |Real.cos (2 * Real.pi * ((v i * ξ).val : ℝ) / q)| ^ I.card := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_le_sum fun ξ _ ↦ prod_abs_cos_le_avg_pow q I hI_pos v ξ
      _ ≤ (1 / (I.card : ℝ)) * ∑ _i : I, 2 * ((5 / 2 : ℝ) * ((q : ℝ) / Real.sqrt I.card)) := by
          gcongr with i _
          rw [sum_erase_zero_abs_cos_pow_eq hq_odd (hv i.val i.property) I.card]
          gcongr; exact sum_Icc_cos_pi_pow_le hq_gt_two hI_pos hI_le
      _ = 5 * (q : ℝ) / Real.sqrt I.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; field_simp
  have hsqrt_le_q : Real.sqrt (I.card : ℝ) ≤ q := by
    have : (I.card : ℝ) ≤ q := by exact_mod_cast hI_le
    have : (1 : ℝ) ≤ q := by exact_mod_cast hprime.one_lt.le
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hq_pos.le)
  have hinv_q : 1 / (q : ℝ) ≤ 1 / Real.sqrt I.card :=
    one_div_le_one_div_of_le hsqrt_pos hsqrt_le_q
  rw [Real.rpow_neg hI_real_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
  calc ((Finset.univ.filter fun ε : I → Bool ↦
          (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) / (2 : ℝ) ^ I.card
      ≤ 1 / (q : ℝ) + (1 / (q : ℝ)) * (5 * (q : ℝ) / Real.sqrt I.card) := by
        refine (card_filter_rademacherSum_zmod_le_fourier I v x).trans ?_; gcongr
    _ = 1 / (q : ℝ) + 5 / Real.sqrt I.card := by field_simp
    _ ≤ 1 / Real.sqrt I.card + 5 / Real.sqrt I.card := by gcongr
    _ = 6 * (1 / Real.sqrt I.card) := by ring

/-- Specialization of `card_filter_rademacherSum_zmod_le` to power weights `i ↦ a ^ i`
for `a : ZMod q` with `a ≠ 0` and `I : Finset ℕ`. -/
theorem card_filter_rademacherSum_zmod_pow_le {q : ℕ} [Fact (Nat.Prime q)]
    (hq_odd : q ≠ 2) (I : Finset ℕ) (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (x : ZMod q) :
    ((Finset.univ.filter fun ε : I → Bool ↦
        (∑ i : I, (if ε i then (1 : ZMod q) else -1) * a ^ (i : ℕ)) = x).card : ℝ) /
      (2 : ℝ) ^ I.card ≤ 6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) :=
  card_filter_rademacherSum_zmod_le hq_odd I hI_pos hI_le (fun i ↦ a ^ i)
    (fun _ _ ↦ pow_ne_zero _ ha) x

private lemma measureReal_infinitePi_fairBool_eq_card_div {α : Type*} [DecidableEq α]
    (I : Finset α) (P : (I → Bool) → Prop) [DecidablePred P] :
    (Measure.infinitePi fun _ : α ↦
        Ber(true, false, (⟨1 / 2, by norm_num⟩ : unitInterval))).real
      {ω : α → Bool | P (I.restrict ω)} =
      ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ I.card := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ : Measure (α → Bool) := Measure.infinitePi fun _ : α ↦ Ber(true, false, p)
  let ν : Measure (I → Bool) := Measure.pi fun _ : I ↦ Ber(true, false, p)
  have h1 : μ {ω : α → Bool | P (I.restrict ω)} = ν {ε : I → Bool | P ε} := by
    rw [show {ω : α → Bool | P (I.restrict ω)} = I.restrict ⁻¹' {ε : I → Bool | P ε} from rfl,
      ← Measure.map_apply (Finset.measurable_restrict I)
        (Set.Finite.measurableSet (Set.toFinite _)),
      Measure.infinitePi_map_restrict]
  have hset_eq : {ε : I → Bool | P ε} = ↑(Finset.univ.filter P) := by ext ε; simp
  have hsing : ∀ ε : I → Bool, ν {ε} = (2⁻¹ : ℝ≥0∞) ^ I.card := fun ε ↦ by
    rw [show ({ε} : Set (I → Bool)) = Set.univ.pi fun i : I ↦ {ε i} by ext f; simp [funext_iff],
      Measure.pi_pi]
    have hcoord : ∀ i : I, Ber(true, false, p) {ε i} = (2⁻¹ : ℝ≥0∞) := fun i ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (Ber(true, false, p)) {ε i}), ← measureReal_def]
      cases hε : ε i <;>
        [rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _)
            (by simp) (by simp)];
          rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _)
            (by simp) (by simp)]] <;>
        · norm_num [p]; rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hmeas_real : μ.real {ω : α → Bool | P (I.restrict ω)} =
      ((Finset.univ.filter P).card : ℝ) * ((1 / 2 : ℝ) ^ I.card) := by
    rw [measureReal_def, h1, hset_eq, ← sum_measure_singleton (s := Finset.univ.filter P) (μ := ν)]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow]; norm_num
  rw [hmeas_real, one_div, inv_pow, ← div_eq_mul_inv]

/-- Fair coin-flip `Measure.infinitePi` corollary of `card_filter_rademacherSum_zmod_le`:
for independent uniform `Bool` coins on `α` (`Ber(true, false, 1/2)`), any finite `I` with
`1 ≤ I.card ≤ q`, and any nonzero weights `v : α → ZMod q`, the probability that
`∑ i ∈ I, (±1) * v i = x` is at most `6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem measureReal_rademacherSum_zmod_eq_le {α : Type*}
    {q : ℕ} [Fact (Nat.Prime q)] (hq_odd : q ≠ 2)
    (I : Finset α) (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ q)
    (v : α → ZMod q) (hv : ∀ i ∈ I, v i ≠ 0) (x : ZMod q) :
    (Measure.infinitePi fun _ : α ↦
        Ber(true, false, (⟨1 / 2, by norm_num⟩ : unitInterval))).real
      {ω : α → Bool | (∑ i ∈ I, (if ω i then (1 : ZMod q) else -1) * v i) = x} ≤
      6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have hset :
      {ω : α → Bool | (∑ i ∈ I, (if ω i then (1 : ZMod q) else -1) * v i) = x} =
        {ω : α → Bool |
          (∑ i : I, (if I.restrict ω i then (1 : ZMod q) else -1) * v i) = x} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [← Finset.sum_attach (s := I) (f := fun i ↦ (if ω i then (1 : ZMod q) else -1) * v i)]; rfl
  rw [hset]
  exact (measureReal_infinitePi_fairBool_eq_card_div I _).le.trans
    (card_filter_rademacherSum_zmod_le hq_odd I hI_pos hI_le v hv x)

/-- Fair coin-flip `Measure.infinitePi` corollary specialized to power weights `i ↦ a ^ i`. -/
theorem measureReal_rademacherSum_zmod_pow_eq_le {q : ℕ} [Fact (Nat.Prime q)]
    (hq_odd : q ≠ 2) (I : Finset ℕ) (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (x : ZMod q) :
    (Measure.infinitePi fun _ : ℕ ↦
        Ber(true, false, (⟨1 / 2, by norm_num⟩ : unitInterval))).real
      {ω : ℕ → Bool | (∑ i ∈ I, (if ω i then (1 : ZMod q) else -1) * a ^ i) = x} ≤
      6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) :=
  measureReal_rademacherSum_zmod_eq_le hq_odd I hI_pos hI_le (fun i ↦ a ^ i)
    (fun _ _ ↦ pow_ne_zero _ ha) x

/-- Joint non-vacuity witness: for `q = 5`, `I = {0, 1, 2}`, and `v i = i + 1`, all hypotheses
of `card_filter_rademacherSum_zmod_le` are jointly satisfied and the bound holds. -/
theorem exists_nontrivial_rademacherSum_zmod_witness :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (_ : q ≠ 2)
      (I : Finset ℕ) (_ : 1 ≤ I.card) (_ : I.card ≤ q)
      (v : ℕ → ZMod q) (_ : ∀ i ∈ I, v i ≠ 0) (x : ZMod q),
      ((Finset.univ.filter fun ε : I → Bool ↦
          (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
        (2 : ℝ) ^ I.card ≤ 6 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let I : Finset ℕ := Finset.range 3
  have hI_card : I.card = 3 := Finset.card_range 3
  have hv : ∀ i ∈ I, ((i + 1 : ℕ) : ZMod 5) ≠ 0 := fun i hi ↦ by
    rw [Finset.mem_range] at hi; rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  exact ⟨5, inferInstance, by omega, I, by omega, by omega, _, hv, 0,
    card_filter_rademacherSum_zmod_le (by omega) I (by omega) (by omega) _ hv 0⟩

private lemma rpow_neg_half_lt_inv {n m : ℝ} (hm : 0 < m) (hsq : m ^ 2 < n) :
    n ^ (-(1 / 2 : ℝ)) < 1 / m := by
  rw [Real.rpow_neg (by linarith [sq_nonneg m]), ← Real.sqrt_eq_rpow, one_div]
  exact (inv_lt_inv₀ (Real.sqrt_pos.mpr (by linarith [sq_nonneg m])) hm).mpr
    (Real.lt_sqrt_of_sq_lt hsq)

/-- Sharpness of `1 ≤ I.card`: when `I = ∅`, the Boolean-cube probability at `x = 0` is `1`,
strictly exceeding `129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) = 0`. -/
theorem exists_rademacherSum_zmod_violates_of_empty :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (_ : q ≠ 2)
      (I : Finset ℕ) (_ : I.card ≤ q)
      (v : ℕ → ZMod q) (_ : ∀ i ∈ I, v i ≠ 0) (x : ZMod q),
      129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) <
        ((Finset.univ.filter fun ε : I → Bool ↦
            (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
          (2 : ℝ) ^ I.card := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨3, inferInstance, by omega, ∅, by simp, fun _ ↦ 1, by simp, 0, by simp⟩

/-- Sharpness of `∀ i ∈ I, v i ≠ 0`: when `v ≡ 0` on a sufficiently large `I` (with `I.card ≤ q`),
the Boolean-cube probability at `x = 0` is `1 > 129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ))`. -/
theorem exists_rademacherSum_zmod_violates_of_zero_coeff :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (_ : q ≠ 2)
      (I : Finset ℕ) (_ : 1 ≤ I.card) (_ : I.card ≤ q)
      (v : ℕ → ZMod q) (x : ZMod q),
      129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) <
        ((Finset.univ.filter fun ε : I → Bool ↦
            (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
          (2 : ℝ) ^ I.card := by
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes 16642
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  let I : Finset ℕ := Finset.range 16642
  have hI_card : I.card = 16642 := Finset.card_range 16642
  refine ⟨q, inferInstance, by omega, I, by omega, by omega, fun _ ↦ 0, 0, ?_⟩
  rw [show (Finset.univ.filter fun ε : I → Bool ↦
      (∑ i : I, (if ε i then (1 : ZMod q) else -1) * (0 : ZMod q)) = 0).card = 2 ^ I.card by
    simp [Fintype.card_bool]]
  push_cast; rw [div_self (by positivity), hI_card]
  linarith [rpow_neg_half_lt_inv (n := 16642) (m := 129) (by norm_num) (by norm_num)]

/-- Sharpness of `I.card ≤ q`: for `q = 3` and `I = Finset.range 150000` with `v ≡ 1`,
pigeonhole produces `x : ZMod 3` with probability at least `1 / 3 > 129 * I.card ^ (-1 / 2)`. -/
theorem exists_rademacherSum_zmod_violates_of_card_gt :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (_ : q ≠ 2)
      (I : Finset ℕ) (_ : 1 ≤ I.card)
      (v : ℕ → ZMod q) (_ : ∀ i ∈ I, v i ≠ 0) (x : ZMod q),
      129 * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) <
        ((Finset.univ.filter fun ε : I → Bool ↦
            (∑ i : I, (if ε i then (1 : ZMod q) else -1) * v i) = x).card : ℝ) /
          (2 : ℝ) ^ I.card := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let I : Finset ℕ := Finset.range 150000
  have hI_card : I.card = 150000 := Finset.card_range 150000
  let S : (I → Bool) → ZMod 3 := fun ε ↦ ∑ i : I, (if ε i then (1 : ZMod 3) else -1) * 1
  have hsum_card :
      ∑ x : ZMod 3, (Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card = 2 ^ I.card := by
    rw [← Finset.card_biUnion (fun x _ y _ hxy ↦
      Finset.disjoint_filter.mpr fun _ _ hx hy ↦ hxy (hx.symm.trans hy)),
      show (Finset.univ : Finset (ZMod 3)).biUnion
        (fun x ↦ Finset.univ.filter fun ε : I → Bool ↦ S ε = x) = Finset.univ by ext; simp,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hmax : ∃ x : ZMod 3,
      (2 ^ I.card : ℝ) / 3 ≤ ((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) := by
    by_contra! hlt
    have h1 := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (ZMod 3)))
      Finset.univ_nonempty (fun x _ ↦ hlt x)
    rw [show ∑ x : ZMod 3, ((Finset.univ.filter fun ε : I → Bool ↦ S ε = x).card : ℝ) =
        (2 ^ I.card : ℝ) by exact_mod_cast hsum_card,
      show ∑ _x : ZMod 3, (2 ^ I.card : ℝ) / 3 = (2 ^ I.card : ℝ) by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring] at h1
    exact lt_irrefl _ h1
  rcases hmax with ⟨x, hx⟩
  refine ⟨3, inferInstance, by omega, I, by omega, fun _ ↦ 1, fun _ _ ↦ one_ne_zero, x, ?_⟩
  have h13 : (129 : ℝ) * (I.card : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 3 := by
    rw [hI_card]
    linarith [rpow_neg_half_lt_inv (n := 150000) (m := 387) (by norm_num) (by norm_num)]
  exact h13.trans_le (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)

end MainTheorems

end ProbabilityTheory
