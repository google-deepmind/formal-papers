/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Euler Beta Infinite Products, Punctured Duplication Products, and Catalan Products

This module establishes the infinite product expansions for Euler's beta function and reciprocal
gamma ratios over $\mathbb{C}$ and $\mathbb{R}$, covering both regular parameters and degenerations
at poles and zeros:

1. **Beta infinite products**: unconditional `HasProd` formulas for
   $\prod_{k=1}^\infty \frac{(1 + x/k)(1 + y/k)}{1 + (x+y)/k}$ equaling
   $\frac{\Gamma(x+y+1)}{\Gamma(x+1)\Gamma(y+1)}$ and its reciprocal
   $\prod_{k=1}^\infty \frac{1 + (x+y)/k}{(1 + x/k)(1 + y/k)}$, together with specializations to
   `Complex.betaIntegral` and real `HasProd` identities.
2. **Duplication-ratio infinite products**: the Legendre duplication identity
   $4^{-s}\pi^{-1/2}\Gamma(1/2 - s)\Gamma(1 - s)^{-1} = \Gamma(1 - 2s)/\Gamma(1 - s)^2$ for
   all $s \in \mathbb{C}$, the regular product
   $\prod_{k=1}^\infty \frac{(k - s)^2}{k(k - 2s)}$ away from positive half-integers, the inverted
   product valid at positive half-integers (vanishing at poles), and the punctured product
   $\prod_{k \ne m, 2m} \frac{(k - m)^2}{k(k - 2m)} = 4 / \binom{2m}{m}$ at positive integers
   $m \in \mathbb{N}_+$.
3. **Catalan product specialization**: both the finite product
   $C_m = \prod_{k=2}^m \frac{m + k}{k}$ and the infinite product specialization at $s = -m$.

## Main declarations

* `Complex.hasProd_eulerBeta_inv`, `Complex.hasProd_eulerBeta_add_one`,
  `Complex.hasProd_eulerBeta`, `Complex.betaIntegral_eq_tprod`:
  complex infinite product formulas for ratios of Gamma functions and `Complex.betaIntegral`.
* `Real.hasProd_eulerBeta_inv`, `Real.hasProd_eulerBeta`:
  real infinite product formulas for ratios of `Real.Gamma`.
* `Complex.Gamma_one_sub_two_mul_div_Gamma_sq`,
  `Complex.hasProd_Gamma_one_sub_two_mul_div_Gamma_sq`,
  `Complex.hasProd_Gamma_sq_mul_inv_Gamma_one_sub_two_mul`,
  `Complex.hasProd_Gamma_one_sub_two_mul_div_Gamma_sq_punctured`:
  duplication ratio, regular product, reciprocal product across half-integer poles, and punctured
  product at positive integers.
* `Nat.catalan_cast_eq_prod_Icc`, `Real.hasProd_catalan_mul_succ`, `Real.catalan_eq_tprod`,
  `Real.hasProd_catalan_mul_succ_two`, `Complex.hasProd_eulerBeta_inv_neg_half_half`:
  finite and infinite product formulas for Catalan numbers and concrete test evaluations.

## References

* Anders Karlsson, Massimiliano Pallich, *Volumes of spheres and special values of zeta
  functions of $\mathbb{Z}$ and $\mathbb{Z}/n\mathbb{Z}$*, arXiv:2209.03590 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Nat Topology Real

namespace Complex

/-! ### 1. Euler Beta Infinite Products -/

private lemma summable_pnat_inv_mul_add (a c : ℂ) :
    Summable fun k : ℕ+ ↦ a / ((k : ℂ) * ((k : ℂ) + c)) := by
  have h1 : Summable fun n : ℕ ↦ ‖2 * a‖ / ((n : ℝ) + 1) ^ 2 := by
    have hp := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine (hp.mul_left ‖2 * a‖).congr fun n ↦ ?_
    simp [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
  refine Equiv.pnatEquivNat.symm.summable_iff.mp
    (Summable.of_norm_bounded_eventually h1 ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖c‖)
  filter_upwards [Nat.cofinite_eq_atTop ▸ eventually_ge_atTop N] with n hn
  have hk_ge : (2 * ‖c‖ : ℝ) ≤ (n + 1 : ℝ) := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlow : ((n : ℝ) + 1) / 2 ≤ ‖((n + 1 : ℕ) : ℂ) + c‖ := by
    have hsub := norm_sub_norm_le (((n + 1 : ℕ) : ℂ)) (-c)
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at hsub
    have : (n : ℝ) + 1 - ‖c‖ ≤ ‖((n + 1 : ℕ) : ℂ) + c‖ := by push_cast at hsub ⊢; exact hsub
    linarith
  rw [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, norm_div, norm_mul, Complex.norm_natCast,
    Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
  have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2) := by positivity
  have hle_den : ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2) ≤
      ((n : ℝ) + 1) * ‖((n + 1 : ℕ) : ℂ) + c‖ :=
    mul_le_mul_of_nonneg_left hlow hk_pos.le
  calc ‖a‖ / (((n : ℝ) + 1) * ‖((n + 1 : ℕ) : ℂ) + c‖)
      ≤ ‖a‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) :=
        div_le_div_of_nonneg_left (norm_nonneg a) hden_pos hle_den
    _ = ‖2 * a‖ / ((n : ℝ) + 1) ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]
        field_simp [hk_pos.ne']

private lemma eulerBeta_inv_factor_sub_one {x y : ℂ} {k : ℕ+} (hk : x + y + k ≠ 0) :
    (1 + x / k) * (1 + y / k) / (1 + (x + y) / k) =
      1 + x * y / ((k : ℂ) * ((k : ℂ) + (x + y))) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hkxy : (k : ℂ) + (x + y) ≠ 0 := fun h ↦ hk (by linear_combination h)
  have hden : 1 + (x + y) / k ≠ 0 := fun h ↦ hkxy (by
    have h' := mul_eq_zero_of_left h k
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk0] at h'
    linear_combination h')
  field_simp [hk0, hkxy, hden]
  ring

private lemma multipliable_eulerBeta_inv {x y : ℂ} (hxy : ∀ k : ℕ+, x + y + k ≠ 0) :
    Multipliable fun k : ℕ+ ↦ (1 + x / k) * (1 + y / k) / (1 + (x + y) / k) := by
  have hsum : Summable fun k : ℕ+ ↦ x * y / ((k : ℂ) * ((k : ℂ) + (x + y))) :=
    summable_pnat_inv_mul_add (x * y) (x + y)
  exact (Complex.multipliable_one_add_of_summable hsum).congr fun k ↦
    (eulerBeta_inv_factor_sub_one (hxy k)).symm

private lemma prod_eulerBeta_inv_range {x y : ℂ}
    (hx : ∀ k : ℕ+, x + k ≠ 0) (hy : ∀ k : ℕ+, y + k ≠ 0)
    (hxy : ∀ k : ℕ+, x + y + k ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∏ j ∈ range n,
        ((1 + x / ((j + 1 : ℕ) : ℂ)) * (1 + y / ((j + 1 : ℕ) : ℂ)) /
          (1 + (x + y) / ((j + 1 : ℕ) : ℂ))) =
      ((1 + (x + y + 1) / n) / ((1 + (x + 1) / n) * (1 + (y + 1) / n))) *
        (GammaSeq (x + y + 1) n / (GammaSeq (x + 1) n * GammaSeq (y + 1) n)) := by
  have hx' : ∀ j : ℕ, x + 1 + j ≠ 0 := fun j h ↦ hx ⟨j + 1, Nat.succ_pos j⟩ (by
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
  have hy' : ∀ j : ℕ, y + 1 + j ≠ 0 := fun j h ↦ hy ⟨j + 1, Nat.succ_pos j⟩ (by
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
  have hxy' : ∀ j : ℕ, x + y + 1 + j ≠ 0 := fun j h ↦ hxy ⟨j + 1, Nat.succ_pos j⟩ (by
    simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnx : x + 1 + n ≠ 0 := hx' n
  have hny : y + 1 + n ≠ 0 := hy' n
  have hnxy : x + y + 1 + n ≠ 0 := hxy' n
  have hnx' : (n : ℂ) + (x + 1) ≠ 0 := fun h ↦ hnx (by linear_combination h)
  have hny' : (n : ℂ) + (y + 1) ≠ 0 := fun h ↦ hny (by linear_combination h)
  have hnxy' : (n : ℂ) + (x + y + 1) ≠ 0 := fun h ↦ hnxy (by linear_combination h)
  have hprod_x : ∏ j ∈ range n, (x + 1 + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hx' j
  have hprod_y : ∏ j ∈ range n, (y + 1 + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hy' j
  have hprod_xy : ∏ j ∈ range n, (x + y + 1 + j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hxy' j
  have hfact : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (n : ℂ) ^ (x + y + 1) = (n : ℂ) ^ (x + 1) * (n : ℂ) ^ (y + 1) / (n : ℂ) := by
    have h1 := cpow_add (x + y + 1) 1 hn0
    rw [cpow_one] at h1
    rw [← cpow_add (x + 1) (y + 1) hn0,
      show (x + 1) + (y + 1) = (x + y + 1) + 1 by ring, h1, mul_div_cancel_right₀ _ hn0]
  have hrhs_seq :
      GammaSeq (x + y + 1) n / (GammaSeq (x + 1) n * GammaSeq (y + 1) n) =
        ((n : ℂ) ^ (x + y + 1) * (n ! : ℂ) /
          ((∏ j ∈ range n, (x + y + 1 + j)) * (x + y + 1 + n))) /
        (((n : ℂ) ^ (x + 1) * (n ! : ℂ) /
          ((∏ j ∈ range n, (x + 1 + j)) * (x + 1 + n))) *
         ((n : ℂ) ^ (y + 1) * (n ! : ℂ) /
          ((∏ j ∈ range n, (y + 1 + j)) * (y + 1 + n)))) := by
    simp only [GammaSeq, prod_range_succ]
  have hlhs_rew :
      ∏ j ∈ range n,
          ((1 + x / ((j + 1 : ℕ) : ℂ)) * (1 + y / ((j + 1 : ℕ) : ℂ)) /
            (1 + (x + y) / ((j + 1 : ℕ) : ℂ))) =
        ((∏ j ∈ range n, (x + 1 + j)) * (∏ j ∈ range n, (y + 1 + j))) /
          ((n ! : ℂ) * (∏ j ∈ range n, (x + y + 1 + j))) := by
    have hterm : ∀ j : ℕ,
        (1 + x / ((j + 1 : ℕ) : ℂ)) * (1 + y / ((j + 1 : ℕ) : ℂ)) /
          (1 + (x + y) / ((j + 1 : ℕ) : ℂ)) =
          ((x + 1 + j) * (y + 1 + j)) / (((j + 1 : ℕ) : ℂ) * (x + y + 1 + j)) := by
      intro j
      have hj0 : (j : ℂ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero j
      have hjxy : x + y + 1 + j ≠ 0 := hxy' j
      have hjxy' : (j : ℂ) + 1 + (x + y) ≠ 0 := fun h ↦ hjxy (by linear_combination h)
      have hden : 1 + (x + y) / ((j : ℂ) + 1) ≠ 0 := fun h ↦ hjxy' (by
        have h' := mul_eq_zero_of_left h ((j : ℂ) + 1)
        rw [add_mul, one_mul, div_mul_cancel₀ _ hj0] at h'
        linear_combination h')
      push_cast
      field_simp [hj0, hjxy, hjxy', hden]
      ring
    simp_rw [hterm, prod_div_distrib, prod_mul_distrib, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]
  have h1x : 1 + (x + 1) / n ≠ 0 := fun h ↦ hnx (by
    have h' := mul_eq_zero_of_left h n
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn0] at h'
    linear_combination h')
  have h1y : 1 + (y + 1) / n ≠ 0 := fun h ↦ hny (by
    have h' := mul_eq_zero_of_left h n
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn0] at h'
    linear_combination h')
  have hnpowx : (n : ℂ) ^ (x + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  have hnpowy : (n : ℂ) ^ (y + 1) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
  rw [hlhs_rew, hrhs_seq, hpow]
  field_simp [hn0, hnx, hny, hnxy, hnx', hny', hnxy', hprod_x, hprod_y, hprod_xy,
    hfact, h1x, h1y, hnpowx, hnpowy]
  ring

private lemma hasProd_of_ofReal {ι : Type*} {g : ι → ℝ} {b : ℝ}
    (h : HasProd (fun k ↦ (g k : ℂ)) (b : ℂ)) : HasProd g b := by
  refine (Complex.continuous_re.tendsto (b : ℂ)).comp h |>.congr fun s ↦ ?_
  dsimp [Function.comp_def]
  have : ∏ k ∈ s, (g k : ℂ) = ((∏ k ∈ s, g k : ℝ) : ℂ) := by norm_cast
  rw [this, Complex.ofReal_re]

/-- **Euler Beta inverse infinite product**: for all `x, y : ℂ` with `x + y + k ≠ 0` for all
`k : ℕ+`,
$$\prod_{k=1}^\infty \frac{(1 + x/k)(1 + y/k)}{1 + (x + y)/k}
  = \frac{\Gamma(x + y + 1)}{\Gamma(x + 1)\,\Gamma(y + 1)}.$$
When `x` or `y` is a negative integer, both sides vanish. -/
theorem hasProd_eulerBeta_inv {x y : ℂ} (hxy : ∀ k : ℕ+, x + y + k ≠ 0) :
    HasProd (fun k : ℕ+ ↦ (1 + x / k) * (1 + y / k) / (1 + (x + y) / k))
      (Gamma (x + y + 1) / (Gamma (x + 1) * Gamma (y + 1))) := by
  by_cases hzero : (∃ k : ℕ+, x + k = 0) ∨ (∃ k : ℕ+, y + k = 0)
  · suffices Gamma (x + y + 1) / (Gamma (x + 1) * Gamma (y + 1)) = 0 by
      rw [this]
      refine hasProd_zero_of_exists_eq_zero ?_
      rcases hzero with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k, ?_⟩
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
        have h1 : 1 + x / k = 0 := by field_simp [hk0]; linear_combination hk
        rw [h1, zero_mul, zero_div]
      · refine ⟨k, ?_⟩
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
        have h1 : 1 + y / k = 0 := by field_simp [hk0]; linear_combination hk
        rw [h1, mul_zero, zero_div]
    rcases hzero with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkx : x + 1 = -(((k : ℕ) - 1 : ℕ) : ℂ) := by
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        have : (((k : ℕ) - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [this]; linear_combination hk
      rw [hkx, Gamma_neg_nat_eq_zero, zero_mul, div_zero]
    · have hky : y + 1 = -(((k : ℕ) - 1 : ℕ) : ℂ) := by
        have hk1 : 1 ≤ (k : ℕ) := k.pos
        have : (((k : ℕ) - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [this]; linear_combination hk
      rw [hky, Gamma_neg_nat_eq_zero, mul_zero, div_zero]
  push Not at hzero
  obtain ⟨hx, hy⟩ := hzero
  have hGx : Gamma (x + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
    hx ⟨m + 1, Nat.succ_pos m⟩ (by
      simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
  have hGy : Gamma (y + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
    hy ⟨m + 1, Nat.succ_pos m⟩ (by
      simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
  have hmult : Multipliable fun k : ℕ+ ↦ (1 + x / k) * (1 + y / k) / (1 + (x + y) / k) :=
    multipliable_eulerBeta_inv hxy
  rw [← Equiv.pnatEquivNat.symm.hasProd_iff]
  have hmult_nat := Equiv.pnatEquivNat.symm.multipliable_iff.mpr hmult
  refine hmult_nat.hasProd_iff_tendsto_nat.mpr ?_
  have hdiv_zero : ∀ c : ℂ, Tendsto (fun n : ℕ ↦ (1 : ℂ) + c / (n : ℂ)) atTop (𝓝 1) := fun c ↦ by
    have hc : Tendsto (fun n : ℕ ↦ c / (n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hR : Tendsto (fun n : ℕ ↦ ‖c‖ / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa [norm_div, Complex.norm_natCast] using hR
    simpa using tendsto_const_nhds.add hc
  have hpref : Tendsto (fun n : ℕ ↦
      (1 + (x + y + 1) / (n : ℂ)) / ((1 + (x + 1) / (n : ℂ)) * (1 + (y + 1) / (n : ℂ))))
      atTop (𝓝 1) := by
    have h := (hdiv_zero (x + y + 1)).div
      ((hdiv_zero (x + 1)).mul (hdiv_zero (y + 1))) (by norm_num)
    rw [mul_one, div_one] at h
    exact h.congr fun _ ↦ rfl
  have hgam : Tendsto (fun n : ℕ ↦
      GammaSeq (x + y + 1) n / (GammaSeq (x + 1) n * GammaSeq (y + 1) n)) atTop
      (𝓝 (Gamma (x + y + 1) / (Gamma (x + 1) * Gamma (y + 1)))) :=
    (GammaSeq_tendsto_Gamma (x + y + 1)).div
      ((GammaSeq_tendsto_Gamma (x + 1)).mul (GammaSeq_tendsto_Gamma (y + 1)))
      (mul_ne_zero hGx hGy)
  refine ((hpref.mul hgam).congr' ?_).trans (by rw [one_mul])
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp_def, Equiv.pnatEquivNat_symm_apply]
  exact (prod_eulerBeta_inv_range hx hy hxy hn).symm

/-- **Euler Beta infinite product** in shifted form: whenever `x, y ∉ -ℕ+`,
$$\prod_{k=1}^\infty \frac{1 + (x + y)/k}{(1 + x/k)(1 + y/k)}
  = \frac{\Gamma(x + 1)\,\Gamma(y + 1)}{\Gamma(x + y + 1)}.$$ -/
theorem hasProd_eulerBeta_add_one {x y : ℂ} (hx : ∀ k : ℕ+, x + k ≠ 0) (hy : ∀ k : ℕ+, y + k ≠ 0) :
    HasProd (fun k : ℕ+ ↦ (1 + (x + y) / k) / ((1 + x / k) * (1 + y / k)))
      (Gamma (x + 1) * Gamma (y + 1) / Gamma (x + y + 1)) := by
  by_cases hxy : ∀ k : ℕ+, x + y + k ≠ 0
  · have hne_xy : Gamma (x + y + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hxy ⟨m + 1, Nat.succ_pos m⟩ (by
        simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
    have hne_x : Gamma (x + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hx ⟨m + 1, Nat.succ_pos m⟩ (by
        simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
    have hne_y : Gamma (y + 1) ≠ 0 := Gamma_ne_zero fun m h ↦
      hy ⟨m + 1, Nat.succ_pos m⟩ (by
        simp only [PNat.mk_coe, Nat.cast_add, Nat.cast_one]; linear_combination h)
    have hinv := (hasProd_eulerBeta_inv hxy).inv₀ (div_ne_zero hne_xy (mul_ne_zero hne_x hne_y))
    rw [inv_div] at hinv
    exact hinv.congr_fun fun k ↦ (inv_div _ _).symm
  · push Not at hxy
    obtain ⟨k, hk⟩ := hxy
    have hk_gam : x + y + 1 = -(((k : ℕ) - 1 : ℕ) : ℂ) := by
      have hk1 : 1 ≤ (k : ℕ) := k.pos
      have : (((k : ℕ) - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
      rw [this]; linear_combination hk
    rw [hk_gam, Gamma_neg_nat_eq_zero, div_zero]
    refine hasProd_zero_of_exists_eq_zero ⟨k, ?_⟩
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    have h1 : 1 + (x + y) / k = 0 := by field_simp [hk0]; linear_combination hk
    rw [h1, zero_div]

/-- **Euler Beta infinite product**: for all `x, y : ℂ` with `x, y ∉ -ℕ` and `x + y ≠ 0`,
$$\prod_{k=1}^\infty \frac{1 + (x + y)/k}{(1 + x/k)(1 + y/k)}
  = \frac{xy}{x + y} \frac{\Gamma(x)\,\Gamma(y)}{\Gamma(x + y)}.$$ -/
theorem hasProd_eulerBeta {x y : ℂ} (hx : ∀ k : ℕ, x + k ≠ 0) (hy : ∀ k : ℕ, y + k ≠ 0)
    (hxy : x + y ≠ 0) :
    HasProd (fun k : ℕ+ ↦ (1 + (x + y) / k) / ((1 + x / k) * (1 + y / k)))
      ((x * y / (x + y)) * (Gamma x * Gamma y / Gamma (x + y))) := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hy0 : y ≠ 0 := by simpa using hy 0
  have hx' : ∀ k : ℕ+, x + k ≠ 0 := fun k ↦ hx k
  have hy' : ∀ k : ℕ+, y + k ≠ 0 := fun k ↦ hy k
  convert hasProd_eulerBeta_add_one hx' hy' using 1
  rw [Gamma_add_one x hx0, Gamma_add_one y hy0, Gamma_add_one (x + y) hxy]
  field_simp [hxy]

/-- Infinite-product representation of `Complex.betaIntegral` for `0 < x.re` and `0 < y.re`:
$$\mathrm{B}(x, y) = \frac{x + y}{xy} \prod_{k=1}^\infty
  \frac{1 + (x + y)/k}{(1 + x/k)(1 + y/k)}.$$ -/
theorem betaIntegral_eq_tprod {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    HasProd (fun k : ℕ+ ↦ (1 + (x + y) / k) / ((1 + x / k) * (1 + y / k)))
      ((x * y / (x + y)) * betaIntegral x y) ∧
    betaIntegral x y =
      ((x + y) / (x * y)) *
        ∏' k : ℕ+, (1 + (x + y) / k) / ((1 + x / k) * (1 + y / k)) := by
  have hxk : ∀ k : ℕ, x + k ≠ 0 := fun k h ↦ by
    have : (x + k).re = 0 := by rw [h, zero_re]
    simp only [add_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hyk : ∀ k : ℕ, y + k ≠ 0 := fun k h ↦ by
    have : (y + k).re = 0 := by rw [h, zero_re]
    simp only [add_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx0 : x ≠ 0 := by simpa using hxk 0
  have hy0 : y ≠ 0 := by simpa using hyk 0
  have hxy : x + y ≠ 0 := fun h ↦ by
    have : (x + y).re = 0 := by rw [h, zero_re]
    rw [add_re] at this
    linarith
  have hp := hasProd_eulerBeta hxk hyk hxy
  rw [← betaIntegral_eq_Gamma_mul_div x y hx hy] at hp
  refine ⟨hp, ?_⟩
  rw [hp.tprod_eq]
  field_simp [hx0, hy0, hxy]

end Complex

namespace Real

/-- **Real Euler Beta inverse infinite product**: for all `x, y : ℝ` with `x + y + k ≠ 0` for
all `k : ℕ+`,
$$\prod_{k=1}^\infty \frac{(1 + x/k)(1 + y/k)}{1 + (x + y)/k}
  = \frac{\Gamma(x + y + 1)}{\Gamma(x + 1)\,\Gamma(y + 1)}.$$ -/
theorem hasProd_eulerBeta_inv {x y : ℝ} (hxy : ∀ k : ℕ+, x + y + k ≠ 0) :
    HasProd (fun k : ℕ+ ↦ (1 + x / k) * (1 + y / k) / (1 + (x + y) / k))
      (Real.Gamma (x + y + 1) / (Real.Gamma (x + 1) * Real.Gamma (y + 1))) := by
  have hxyC : ∀ k : ℕ+, (x : ℂ) + (y : ℂ) + k ≠ 0 := fun k h ↦
    hxy k (by exact_mod_cast h)
  have hc := Complex.hasProd_eulerBeta_inv (x := (x : ℂ)) (y := (y : ℂ)) hxyC
  refine Complex.hasProd_of_ofReal ?_
  convert hc using 1
  · ext k; norm_cast
  · rw [show (x : ℂ) + (y : ℂ) + 1 = ((x + y + 1 : ℝ) : ℂ) by push_cast; ring,
      show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      show (y : ℂ) + 1 = ((y + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast

/-- **Real Euler Beta infinite product**: for all `x, y : ℝ` with `x, y ∉ -ℕ` and `x + y ≠ 0`,
$$\prod_{k=1}^\infty \frac{1 + (x + y)/k}{(1 + x/k)(1 + y/k)}
  = \frac{xy}{x + y} \frac{\Gamma(x)\,\Gamma(y)}{\Gamma(x + y)}.$$ -/
theorem hasProd_eulerBeta {x y : ℝ} (hx : ∀ k : ℕ, x + k ≠ 0)
    (hy : ∀ k : ℕ, y + k ≠ 0) (hxy : x + y ≠ 0) :
    HasProd (fun k : ℕ+ ↦ (1 + (x + y) / k) / ((1 + x / k) * (1 + y / k)))
      ((x * y / (x + y)) * (Real.Gamma x * Real.Gamma y / Real.Gamma (x + y))) := by
  have hxC : ∀ k : ℕ, (x : ℂ) + k ≠ 0 := fun k h ↦ hx k (by exact_mod_cast h)
  have hyC : ∀ k : ℕ, (y : ℂ) + k ≠ 0 := fun k h ↦ hy k (by exact_mod_cast h)
  have hxyC : (x : ℂ) + (y : ℂ) ≠ 0 := fun h ↦ hxy (by exact_mod_cast h)
  have hc := Complex.hasProd_eulerBeta (x := (x : ℂ)) (y := (y : ℂ)) hxC hyC hxyC
  refine Complex.hasProd_of_ofReal ?_
  convert hc using 1
  · ext k; norm_cast
  · rw [show (x : ℂ) + (y : ℂ) = ((x + y : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    norm_cast

end Real

namespace Complex

/-! ### 2. Duplication Ratio Infinite Products -/

/-- For every complex `s : ℂ`, Legendre's duplication formula equates the regular quotient
`4 ^ (-s) * π ^ (-1 / 2) * Γ(1 / 2 - s) * (Γ(1 - s))⁻¹` with `Γ(1 - 2 * s) / Γ(1 - s) ^ 2`
(both sides equal `0` at integers `s ∈ ℕ+` and half-integers `s ∈ ℕ + 1 / 2`). -/
theorem Gamma_one_sub_two_mul_div_Gamma_sq (s : ℂ) :
    (4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Gamma (1 / 2 - s) * (Gamma (1 - s))⁻¹ =
      Gamma (1 - 2 * s) / Gamma (1 - s) ^ 2 := by
  by_cases hG : Gamma (1 - s) = 0
  · rw [hG, inv_zero, mul_zero, sq, mul_zero, div_zero]
  have hdup := Gamma_mul_Gamma_add_half (1 / 2 - s)
  have hadd : (1 / 2 - s : ℂ) + 1 / 2 = 1 - s := by ring
  have hmul : 2 * (1 / 2 - s : ℂ) = 1 - 2 * s := by ring
  rw [hadd, hmul, show (1 : ℂ) - (1 - 2 * s) = 2 * s by ring] at hdup
  have h4 : (4 : ℂ) ^ (-s) = ((2 : ℂ) ^ (2 * s))⁻¹ := by
    have h22 : (4 : ℂ) = ((2 * 2 : ℝ) : ℂ) := by norm_num
    rw [h22, ofReal_mul, ofReal_mul_cpow (by positivity),
      ofReal_ofNat, ← cpow_add _ _ two_ne_zero, show -s + -s = -(2 * s) by ring, cpow_neg]
  have hpi : (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) = (√Real.pi : ℂ)⁻¹ := by
    rw [cpow_neg, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  have h2ne : (2 : ℂ) ^ (2 * s) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have hpine : (√Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [h4, hpi, eq_div_iff (pow_ne_zero 2 hG)]
  calc ((2 : ℂ) ^ (2 * s))⁻¹ * (√Real.pi : ℂ)⁻¹ * Gamma (1 / 2 - s) * (Gamma (1 - s))⁻¹ *
        Gamma (1 - s) ^ 2
      = ((2 : ℂ) ^ (2 * s))⁻¹ * (√Real.pi : ℂ)⁻¹ * (Gamma (1 / 2 - s) * Gamma (1 - s)) *
          ((Gamma (1 - s))⁻¹ * Gamma (1 - s)) := by ring
    _ = ((2 : ℂ) ^ (2 * s))⁻¹ * (√Real.pi : ℂ)⁻¹ * (Gamma (1 - 2 * s) * (2 : ℂ) ^ (2 * s) *
          (√Real.pi : ℂ)) * 1 := by rw [hdup, inv_mul_cancel₀ hG]
    _ = Gamma (1 - 2 * s) := by field_simp [h2ne, hpine]

/-- **Infinite product for the duplication ratio**: for every complex `s : ℂ` not in
`{k / 2 | k ∈ ℕ+}`,
$$\prod_{k=1}^\infty \frac{(k - s)^2}{k(k - 2s)}
  = 4^{-s} \pi^{-1/2} \frac{\Gamma(1/2 - s)}{\Gamma(1 - s)}
  = \frac{\Gamma(1 - 2s)}{\Gamma(1 - s)^2}.$$
At positive integers `s = m ∈ ℕ+`, the right-hand side vanishes and the hypothesis excludes
the singular index `k = 2m` from the formal denominators; the punctured product is treated by
`hasProd_Gamma_one_sub_two_mul_div_Gamma_sq_punctured`. -/
theorem hasProd_Gamma_one_sub_two_mul_div_Gamma_sq {s : ℂ} (hs : ∀ k : ℕ+, 2 * s ≠ k) :
    HasProd (fun k : ℕ+ ↦ ((k : ℂ) - s) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * s)))
      ((4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Gamma (1 / 2 - s) *
        (Gamma (1 - s))⁻¹) := by
  have hxy : ∀ k : ℕ+, (-s) + (-s) + k ≠ 0 := fun k h ↦
    hs k (by linear_combination -h)
  have hp := hasProd_eulerBeta_inv hxy
  rw [show (-s) + (-s) + 1 = 1 - 2 * s by ring, show (-s) + 1 = 1 - s by ring, ← sq,
    ← Gamma_one_sub_two_mul_div_Gamma_sq s] at hp
  refine hp.congr_fun fun k ↦ ?_
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hk2 : (k : ℂ) - 2 * s ≠ 0 := fun h ↦ hs k (by linear_combination -h)
  have hden : 1 + (-s + -s) / k ≠ 0 := fun h ↦ hk2 (by
    have h' := mul_eq_zero_of_left h k
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk0] at h'
    linear_combination h')
  field_simp [hk0, hk2, hden]
  ring

/-- **Reciprocal duplication-ratio infinite product**: for every complex `s ∉ ℕ+` (in particular
at every positive half-integer `s = m + 1 / 2`),
$$\prod_{k=1}^\infty \frac{k(k - 2s)}{(k - s)^2}
  = \left(4^{-s} \pi^{-1/2} \frac{\Gamma(1/2 - s)}{\Gamma(1 - s)}\right)^{-1},$$
which vanishes at every positive half-integer `s = m + 1 / 2`. -/
theorem hasProd_Gamma_sq_mul_inv_Gamma_one_sub_two_mul {s : ℂ} (hs : ∀ k : ℕ+, s ≠ k) :
    HasProd (fun k : ℕ+ ↦ (k : ℂ) * ((k : ℂ) - 2 * s) / ((k : ℂ) - s) ^ 2)
      (((4 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * Gamma (1 / 2 - s) *
        (Gamma (1 - s))⁻¹)⁻¹) := by
  have hx : ∀ k : ℕ+, (-s) + k ≠ 0 := fun k h ↦ hs k (by linear_combination -h)
  have hp := hasProd_eulerBeta_add_one hx hx
  rw [show (-s) + 1 = 1 - s by ring, show (-s) + (-s) + 1 = 1 - 2 * s by ring, ← sq,
    ← inv_div, ← Gamma_one_sub_two_mul_div_Gamma_sq s] at hp
  refine hp.congr_fun fun k ↦ ?_
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have hnum : 1 + (-s + -s) / (k : ℂ) = ((k : ℂ) - 2 * s) / (k : ℂ) := by
    field_simp [hk0]; ring
  have hden : 1 + -s / (k : ℂ) = ((k : ℂ) - s) / (k : ℂ) := by
    field_simp [hk0]; ring
  rw [hnum, hden, ← sq, div_pow, div_div_div_eq]
  rw [show ((k : ℂ) - 2 * s) * (k : ℂ) ^ 2 / ((k : ℂ) * ((k : ℂ) - s) ^ 2) =
      ((k : ℂ) * ((k : ℂ) - 2 * s) * (k : ℂ)) / (((k : ℂ) - s) ^ 2 * (k : ℂ)) by ring,
    mul_div_mul_right _ _ hk0]

private lemma prod_Icc_cast_eq_factorial (K : Type*) [CommRing K] (n : ℕ) :
    ∏ k ∈ Icc 1 n, (k : K) = (n ! : K) := by
  rw [← prod_range_add_one_eq_factorial n, Nat.cast_prod]
  symm
  refine prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  · intro _ _; push_cast; rfl

private lemma prod_Icc_add_one_mul_factorial (K : Type*) [CommRing K] {a b : ℕ} (hab : a ≤ b) :
    (∏ k ∈ Icc (a + 1) b, (k : K)) * (a ! : K) = (b ! : K) := by
  have hU : Icc 1 a ∪ Icc (a + 1) b = Icc 1 b := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hUd : Disjoint (Icc 1 a) (Icc (a + 1) b) := by
    rw [disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  rw [mul_comm, ← prod_Icc_cast_eq_factorial K a, ← prod_union hUd, hU,
    prod_Icc_cast_eq_factorial K b]

private lemma prod_Icc_sub_const (a b c : ℕ) (hac : a ≤ c) (hbc : b ≤ c) :
    ∏ k ∈ Icc a b, ((k : ℂ) - c) =
      (-1 : ℂ) ^ (Icc a b).card * ∏ j ∈ Icc (c - b) (c - a), (j : ℂ) := by
  calc ∏ k ∈ Icc a b, ((k : ℂ) - c)
      = ∏ k ∈ Icc a b, ((-1 : ℂ) * ((c - k : ℕ) : ℂ)) := by
        refine prod_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega)]
        ring
    _ = (-1 : ℂ) ^ (Icc a b).card * ∏ k ∈ Icc a b, ((c - k : ℕ) : ℂ) := by
        rw [prod_mul_distrib, prod_const]
    _ = (-1 : ℂ) ^ (Icc a b).card * ∏ j ∈ Icc (c - b) (c - a), (j : ℂ) := by
        congr 1
        refine prod_bij (fun k _ ↦ c - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨c - j, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro _ _; rfl

private lemma neg_one_pow_inv (k : ℕ) : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k :=
  inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)

private lemma sub_mul_sub_add_prod (m N : ℕ) (hm : 1 ≤ m) (hN : 3 * m ≤ N) :
    ∏ k ∈ (Icc 1 N \ ({m, 2 * m} : Finset ℕ)),
        (((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m))) =
      (4 / ((2 * m).choose m : ℂ)) *
        ((∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ)) /
          (∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ))) := by
  have hsplit : Icc 1 N \ ({m, 2 * m} : Finset ℕ) =
      Icc 1 (m - 1) ∪ Icc (m + 1) (2 * m - 1) ∪ Icc (2 * m + 1) N := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_union]
    omega
  have hd12 : Disjoint (Icc 1 (m - 1)) (Icc (m + 1) (2 * m - 1)) := by
    rw [disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hd123 : Disjoint (Icc 1 (m - 1) ∪ Icc (m + 1) (2 * m - 1)) (Icc (2 * m + 1) N) := by
    rw [disjoint_left]; intro k h12 h3
    simp only [Finset.mem_union, Finset.mem_Icc] at h12 h3; omega
  let term : ℕ → ℂ := fun k ↦ ((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m))
  rw [hsplit, prod_union hd123, prod_union hd12]
  have hp1 : ∏ k ∈ Icc 1 (m - 1), term k =
      (-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 /
        (((m - 1)! : ℂ) * (∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)))) := by
    have hbij : ∏ k ∈ Icc 1 (m - 1), ((k : ℂ) - m) ^ 2 = ((m - 1)! : ℂ) ^ 2 := by
      rw [prod_pow, prod_Icc_sub_const 1 (m - 1) m (by omega) (by omega), Nat.card_Icc,
        show m - 1 + 1 - 1 = m - 1 by omega, show m - (m - 1) = 1 by omega,
        prod_Icc_cast_eq_factorial ℂ (m - 1), mul_pow, ← pow_mul, mul_comm (m - 1) 2,
        pow_mul, neg_one_sq, one_pow, one_mul]
    have hden2 : ∏ k ∈ Icc 1 (m - 1), ((k : ℂ) - 2 * m) =
        (-1 : ℂ) ^ (m - 1) * ∏ j ∈ Icc (m + 1) (2 * m - 1), (j : ℂ) := by
      have h := prod_Icc_sub_const 1 (m - 1) (2 * m) (by omega) (by omega)
      rw [Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega,
        show 2 * m - (m - 1) = m + 1 by omega] at h
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    simp only [term, prod_div_distrib, prod_mul_distrib]
    rw [hbij, prod_Icc_cast_eq_factorial ℂ (m - 1), hden2,
      div_eq_mul_inv, mul_inv, mul_inv, neg_one_pow_inv]
    ring
  have hp2 : ∏ k ∈ Icc (m + 1) (2 * m - 1), term k =
      (-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 /
        ((∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)) * ((m - 1)! : ℂ))) := by
    have hnum : ∏ k ∈ Icc (m + 1) (2 * m - 1), ((k : ℂ) - m) ^ 2 = ((m - 1)! : ℂ) ^ 2 := by
      rw [prod_pow]
      congr 1
      rw [← prod_Icc_cast_eq_factorial ℂ (m - 1)]
      refine prod_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨m + j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.cast_sub (by omega)]
    have hden2 : ∏ k ∈ Icc (m + 1) (2 * m - 1), ((k : ℂ) - 2 * m) =
        (-1 : ℂ) ^ (m - 1) * ((m - 1)! : ℂ) := by
      have h := prod_Icc_sub_const (m + 1) (2 * m - 1) (2 * m) (by omega) (by omega)
      rw [Nat.card_Icc, show 2 * m - 1 + 1 - (m + 1) = m - 1 by omega,
        show 2 * m - (2 * m - 1) = 1 by omega, show 2 * m - (m + 1) = m - 1 by omega,
        prod_Icc_cast_eq_factorial ℂ (m - 1)] at h
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h
    simp only [term, prod_div_distrib, prod_mul_distrib]
    rw [hnum, hden2, div_eq_mul_inv, mul_inv, mul_inv, neg_one_pow_inv]
    ring
  have hp3 : ∏ k ∈ Icc (2 * m + 1) N, term k =
      (∏ j ∈ Icc (m + 1) (N - m), (j : ℂ)) ^ 2 /
        ((∏ k ∈ Icc (2 * m + 1) N, (k : ℂ)) * ((N - 2 * m)! : ℂ)) := by
    have hnum : ∏ k ∈ Icc (2 * m + 1) N, ((k : ℂ) - m) ^ 2 =
        (∏ j ∈ Icc (m + 1) (N - m), (j : ℂ)) ^ 2 := by
      rw [prod_pow]
      congr 1
      refine prod_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j + m, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.cast_sub (by omega)]
    have hden2 : ∏ k ∈ Icc (2 * m + 1) N, ((k : ℂ) - 2 * m) = ((N - 2 * m)! : ℂ) := by
      rw [← prod_Icc_cast_eq_factorial ℂ (N - 2 * m)]
      refine prod_bij (fun k _ ↦ k - 2 * m) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j + 2 * m, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    simp only [term, prod_div_distrib, prod_mul_distrib]
    rw [hnum, hden2]
  have hmid : (∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)) * (2 * (m : ℂ)) =
      ((2 * m).choose m : ℂ) * (m ! : ℂ) := by
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hchoose
    have hIcc := prod_Icc_add_one_mul_factorial ℂ (show m ≤ 2 * m by omega)
    have hsplit2m : ∏ k ∈ Icc (m + 1) (2 * m), (k : ℂ) =
        (∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)) * (2 * (m : ℂ)) := by
      have : Icc (m + 1) (2 * m) = insert (2 * m) (Icc (m + 1) (2 * m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, prod_insert (by simp [Finset.mem_Icc]; omega), mul_comm,
        Nat.cast_mul, Nat.cast_ofNat]
    have hmfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hchooseC : ((2 * m).choose m : ℂ) * (m ! : ℂ) * (m ! : ℂ) = ((2 * m)! : ℂ) := by
      exact_mod_cast hchoose
    rw [← hsplit2m]
    exact mul_right_cancel₀ hmfac (hIcc.trans (hchooseC.symm.trans (by ring)))
  have hshift1 : (∏ j ∈ Icc (m + 1) (N - m), (j : ℂ)) *
      (∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ)) =
      (∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)) * (2 * (m : ℂ)) *
        (∏ k ∈ Icc (2 * m + 1) N, (k : ℂ)) := by
    have hL : Icc (m + 1) (N - m) ∪ Icc (N - m + 1) N = Icc (m + 1) N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hLd : Disjoint (Icc (m + 1) (N - m)) (Icc (N - m + 1) N) := by
      rw [disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hR : Icc (m + 1) (2 * m - 1) ∪ {2 * m} ∪ Icc (2 * m + 1) N = Icc (m + 1) N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    have hR1 : Disjoint (Icc (m + 1) (2 * m - 1)) {2 * m} := by
      rw [disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
    have hR2 : Disjoint (Icc (m + 1) (2 * m - 1) ∪ {2 * m}) (Icc (2 * m + 1) N) := by
      rw [disjoint_left]; intro k h1 h2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
    have htail : ∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ) =
        ∏ k ∈ Icc (N - m + 1) N, (k : ℂ) := by
      refine prod_bij (fun j _ ↦ N - m + j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - (N - m + 1), mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [htail, ← prod_union hLd, hL]
    conv_rhs =>
      rw [show (2 * (m : ℂ)) = ((2 * m : ℕ) : ℂ) by push_cast; rfl,
        ← prod_singleton (f := fun k : ℕ ↦ (k : ℂ)) (2 * m),
        ← prod_union hR1, ← prod_union hR2, hR]
  have hshift2 : (∏ j ∈ Icc (m + 1) (N - m), (j : ℂ)) =
      (∏ j ∈ Icc (m + 1) (N - 2 * m), (j : ℂ)) *
        (∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ)) := by
    have hU : Icc (m + 1) (N - 2 * m) ∪ Icc (N - 2 * m + 1) (N - m) = Icc (m + 1) (N - m) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hUd : Disjoint (Icc (m + 1) (N - 2 * m)) (Icc (N - 2 * m + 1) (N - m)) := by
      rw [disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have htail : ∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ) =
        ∏ k ∈ Icc (N - 2 * m + 1) (N - m), (k : ℂ) := by
      refine prod_bij (fun j _ ↦ N - 2 * m + j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - (N - 2 * m + 1), mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [htail, ← prod_union hUd, hU]
  have hfac_split := prod_Icc_add_one_mul_factorial ℂ (show m ≤ N - 2 * m by omega)
  let M : ℂ := ∏ k ∈ Icc (m + 1) (2 * m - 1), (k : ℂ)
  let Q1 : ℂ := ∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ)
  let Q2 : ℂ := ∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ)
  let P_Nm : ℂ := ∏ j ∈ Icc (m + 1) (N - m), (j : ℂ)
  let P_2mN : ℂ := ∏ k ∈ Icc (2 * m + 1) N, (k : ℂ)
  let P_N2m : ℂ := ∏ j ∈ Icc (m + 1) (N - 2 * m), (j : ℂ)
  have hM_ne : M ≠ 0 := prod_ne_zero_iff.mpr fun k hk ↦
    Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
  have hQ1_ne : Q1 ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hPN2m_ne : P_N2m ≠ 0 := prod_ne_zero_iff.mpr fun k hk ↦
    Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmfac_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1fac_ne : ((m - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have hchoose_ne : ((2 * m).choose m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hm_rel : (m : ℂ) * ((m - 1)! : ℂ) = (m ! : ℂ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
  have hneg_sq : (-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hp1, hp2, hp3]
  change ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (((m - 1)! : ℂ) * M))) *
      ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (M * ((m - 1)! : ℂ)))) *
      (P_Nm ^ 2 / (P_2mN * ((N - 2 * m)! : ℂ))) =
    (4 / ((2 * m).choose m : ℂ)) * (Q2 / Q1)
  have hP2mN_eq : P_2mN = P_Nm * Q1 / (M * (2 * (m : ℂ))) := by
    field_simp [hM_ne, hm_ne]
    linear_combination -hshift1
  have hfac_split' : P_N2m * (m ! : ℂ) = ((N - 2 * m)! : ℂ) := hfac_split
  have hPNm_eq : P_Nm = P_N2m * Q2 := hshift2
  rw [hP2mN_eq, ← hfac_split', hPNm_eq]
  have h_red : ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (((m - 1)! : ℂ) * M))) *
      ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (M * ((m - 1)! : ℂ)))) =
      ((m - 1)! : ℂ) ^ 2 / M ^ 2 := by
    calc ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (((m - 1)! : ℂ) * M))) *
          ((-1 : ℂ) ^ (m - 1) * (((m - 1)! : ℂ) ^ 2 / (M * ((m - 1)! : ℂ))))
        = ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) *
            ((((m - 1)! : ℂ) ^ 2 * ((m - 1)! : ℂ) ^ 2) /
              ((((m - 1)! : ℂ) * M) * (M * ((m - 1)! : ℂ)))) := by ring
      _ = ((m - 1)! : ℂ) ^ 2 / M ^ 2 := by
          rw [hneg_sq, one_mul]
          field_simp [hm1fac_ne, hM_ne]
  rw [h_red]
  field_simp [hM_ne, hm_ne, hQ1_ne, hPN2m_ne, hmfac_ne, hchoose_ne]
  have hmid' : ((2 * m).choose m : ℂ) = M * (2 * (m : ℂ)) / (m ! : ℂ) :=
    eq_div_of_mul_eq hmfac_ne hmid.symm
  rw [hmid', ← hm_rel]
  field_simp [hm_ne, hm1fac_ne, hmfac_ne]
  ring

/-- **Punctured duplication-ratio infinite product**: at every positive integer `m ≥ 1`, omitting
the double zero at `k = m` and the simple pole at `k = 2m`,
$$\prod_{\substack{k \ge 1 \\ k \neq m,\, 2m}} \frac{(k - m)^2}{k(k - 2m)}
  = \frac{4}{\binom{2m}{m}}.$$ -/
theorem hasProd_Gamma_one_sub_two_mul_div_Gamma_sq_punctured {m : ℕ} (hm : 1 ≤ m) :
    HasProd (fun k : {k : ℕ+ // (k : ℕ) ≠ m ∧ (k : ℕ) ≠ 2 * m} ↦
        ((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m)))
      (4 / ((2 * m).choose m : ℂ)) := by
  let f : ℕ+ → ℂ := fun k ↦
    if (k : ℕ) = m ∨ (k : ℕ) = 2 * m then 1
    else ((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m))
  let s : Set ℕ+ := {k : ℕ+ | (k : ℕ) ≠ m ∧ (k : ℕ) ≠ 2 * m}
  have hsupp : Function.mulSupport f ⊆ s := by
    intro k hk
    simp only [Function.mem_mulSupport, ne_eq] at hk ⊢
    constructor <;> intro heq <;> apply hk <;> simp [f, heq]
  refine ((hasProd_subtype_iff_of_mulSupport_subset hsupp).mpr ?_).congr_fun fun k ↦ ?_
  · have hmult : Multipliable f := by
      let g : ℕ+ → ℂ := fun k ↦
        if (k : ℕ) = m ∨ (k : ℕ) = 2 * m then 0
        else (m : ℂ) ^ 2 / ((k : ℂ) * ((k : ℂ) + (-2 * (m : ℂ))))
      have hg_sum : Summable g := by
        refine Summable.of_norm_bounded
          (summable_pnat_inv_mul_add ((m : ℂ) ^ 2) (-2 * (m : ℂ))).norm fun k ↦ ?_
        dsimp only [g]
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
      refine (Complex.multipliable_one_add_of_summable hg_sum).congr fun k ↦ ?_
      dsimp only [f, g]
      split_ifs with h
      · ring
      · push Not at h
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
        have hk2m : (k : ℂ) - 2 * m ≠ 0 := fun heq ↦ h.2 (by
          have hnat : ((k : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) := by push_cast; linear_combination heq
          exact Nat.cast_injective hnat)
        have hden : (k : ℂ) * ((k : ℂ) - 2 * m) ≠ 0 := mul_ne_zero hk0 hk2m
        rw [show (k : ℂ) + (-2 * (m : ℂ)) = (k : ℂ) - 2 * m by ring]
        apply mul_right_cancel₀ hden
        rw [add_mul, one_mul, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
        ring
    have hmult_nat := Equiv.pnatEquivNat.symm.multipliable_iff.mpr hmult
    rw [← Equiv.pnatEquivNat.symm.hasProd_iff]
    refine hmult_nat.hasProd_iff_tendsto_nat.mpr ?_
    have hlim : Tendsto (fun N : ℕ ↦
        (4 / ((2 * m).choose m : ℂ)) *
          ((∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ)) /
            (∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ))))
        atTop (𝓝 (4 / ((2 * m).choose m : ℂ))) := by
      have hterm : ∀ j ∈ range m,
          Tendsto (fun N : ℕ ↦
            ((N - 2 * m + j + 1 : ℕ) : ℂ) / ((N - m + j + 1 : ℕ) : ℂ)) atTop (𝓝 1) := by
        intro j _
        have hdiv : ∀ c : ℂ, Tendsto (fun N : ℕ ↦ (1 : ℂ) + c / (N : ℂ)) atTop (𝓝 1) :=
          fun c ↦ by
            have hc : Tendsto (fun N : ℕ ↦ c / (N : ℂ)) atTop (𝓝 0) := by
              rw [tendsto_zero_iff_norm_tendsto_zero]
              have hR : Tendsto (fun N : ℕ ↦ ‖c‖ / (N : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              simpa [norm_div, Complex.norm_natCast] using hR
            simpa using tendsto_const_nhds.add hc
        have hq := (hdiv (-(2 * (m : ℂ)) + j + 1)).div (hdiv (-(m : ℂ) + j + 1)) one_ne_zero
        rw [div_one] at hq
        refine hq.congr' ?_
        filter_upwards [eventually_ge_atTop (3 * m)] with N hN
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hNum : ((N - 2 * m + j + 1 : ℕ) : ℂ) = (N : ℂ) + (-(2 * (m : ℂ)) + j + 1) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one]
          ring
        have hDen : ((N - m + j + 1 : ℕ) : ℂ) = (N : ℂ) + (-(m : ℂ) + j + 1) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
          ring
        dsimp only [Pi.div_apply]
        rw [hNum, hDen]
        field_simp [hN0]
      have hprod : Tendsto (fun N : ℕ ↦
          (∏ j ∈ range m, ((N - 2 * m + j + 1 : ℕ) : ℂ)) /
            (∏ j ∈ range m, ((N - m + j + 1 : ℕ) : ℂ))) atTop (𝓝 1) := by
        have hp := tendsto_finsetProd (range m) hterm
        simp only [prod_const_one] at hp
        exact hp.congr fun N ↦ by rw [← prod_div_distrib]
      simpa using tendsto_const_nhds.mul hprod
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (3 * m)] with N hN
    rw [← sub_mul_sub_add_prod m N hm hN]
    let fNat : ℕ → ℂ := fun k ↦
      if k = m ∨ k = 2 * m then 1
      else ((k : ℂ) - m) ^ 2 / ((k : ℂ) * ((k : ℂ) - 2 * m))
    have hIcc : (∏ j ∈ range N, (f ∘ Equiv.pnatEquivNat.symm) j) =
        ∏ k ∈ Icc 1 N, fNat k := by
      refine prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro _ _ _ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
      · intro j _
        simp only [Function.comp_apply, Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe,
          Nat.succ_eq_add_one, f, fNat]
        rfl
    rw [hIcc]
    have hSsub : ({m, 2 * m} : Finset ℕ) ⊆ Icc 1 N := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_Icc]
      omega
    rw [← prod_sdiff hSsub]
    have hSone : ∏ k ∈ ({m, 2 * m} : Finset ℕ), fNat k = 1 :=
      prod_eq_one fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        dsimp only [fNat]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
    rw [hSone, mul_one]
    symm
    refine prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hk
    dsimp only [fNat]
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd h hk.2
  · dsimp only [f, Function.comp_apply]
    symm
    rw [ite_eq_right_iff]
    exact fun h ↦ absurd h (not_or.mpr k.property)

/-! ### 3. Catalan Number Products -/

end Complex

namespace Nat

/-- Finite product formula for Catalan numbers over any field of characteristic zero:
$$C_m = \prod_{k=2}^m \frac{m + k}{k}.$$ -/
theorem catalan_cast_eq_prod_Icc {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (catalan m : K) = ∏ k ∈ Icc 2 m, ((m + k : ℕ) : K) / (k : K) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hnum_eq : ∏ k ∈ Icc 2 (m + 1), ((m + 1 + k : ℕ) : K) =
        ∏ j ∈ Icc (m + 3) (2 * (m + 1)), (j : K) := by
      refine prod_bij (fun k _ ↦ m + 1 + k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - (m + 1), Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hnum := Complex.prod_Icc_add_one_mul_factorial K (show m + 2 ≤ 2 * (m + 1) by omega)
    rw [show m + 2 + 1 = m + 3 by omega] at hnum
    have hden := Complex.prod_Icc_add_one_mul_factorial K hm1
    rw [Nat.factorial_one, Nat.cast_one, mul_one] at hden
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
    rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hchoose
    have hsucc : (m + 1 + 1) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom (m + 1)
    have hfac1 : (((m + 1)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac2 : (((m + 2)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hchooseK : ((2 * (m + 1)).choose (m + 1) : K) * (((m + 1)! : ℕ) : K) *
        (((m + 1)! : ℕ) : K) = (((2 * (m + 1))! : ℕ) : K) := by exact_mod_cast hchoose
    have hsuccK : ((m + 2 : ℕ) : K) * (catalan (m + 1) : K) =
        ((2 * (m + 1)).choose (m + 1) : K) := by exact_mod_cast hsucc
    have hfac_succ : (((m + 2)! : ℕ) : K) = ((m + 2 : ℕ) : K) * (((m + 1)! : ℕ) : K) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    rw [prod_div_distrib, hnum_eq, hden]
    symm
    rw [div_eq_iff hfac1]
    apply mul_right_cancel₀ hfac2
    calc (∏ j ∈ Icc (m + 3) (2 * (m + 1)), (j : K)) * (((m + 2)! : ℕ) : K)
        = (((2 * (m + 1))! : ℕ) : K) := hnum
      _ = ((2 * (m + 1)).choose (m + 1) : K) * (((m + 1)! : ℕ) : K) * (((m + 1)! : ℕ) : K) :=
          hchooseK.symm
      _ = (((m + 2 : ℕ) : K) * (catalan (m + 1) : K)) * (((m + 1)! : ℕ) : K) *
            (((m + 1)! : ℕ) : K) := by rw [hsuccK]
      _ = (catalan (m + 1) : K) * (((m + 1)! : ℕ) : K) * (((m + 2)! : ℕ) : K) := by
          rw [hfac_succ]; ring

end Nat

namespace Real

/-- **Infinite product for Catalan numbers**: for every `m : ℕ`,
$$\prod_{k=1}^\infty \frac{(k + m)^2}{k(k + 2m)} = (m + 1)\, C_m.$$ -/
theorem hasProd_catalan_mul_succ (m : ℕ) :
    HasProd (fun k : ℕ+ ↦ ((k : ℝ) + m) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2 * m)))
      (((m : ℝ) + 1) * (catalan m : ℝ)) := by
  have hs : ∀ k : ℕ+, 2 * (-(m : ℂ)) ≠ k := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.neg_re, Complex.natCast_re,
      Complex.im_ofNat, Complex.neg_im, Complex.natCast_im] at hre
    linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast k.pos, Nat.cast_nonneg (α := ℝ) m]
  have hc := Complex.hasProd_Gamma_one_sub_two_mul_div_Gamma_sq hs
  rw [Complex.Gamma_one_sub_two_mul_div_Gamma_sq] at hc
  have hrhs : Complex.Gamma (1 - 2 * (-(m : ℂ))) / Complex.Gamma (1 - (-(m : ℂ))) ^ 2 =
      ((((m : ℝ) + 1) * (catalan m : ℝ) : ℝ) : ℂ) := by
    have hnat1 : 1 - 2 * (-(m : ℂ)) = ((2 * m : ℕ) : ℂ) + 1 := by push_cast; ring
    have hnat2 : 1 - (-(m : ℂ)) = (m : ℂ) + 1 := by ring
    rw [hnat1, hnat2, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at hchoose
    have hsucc : (m + 1) * catalan m = (2 * m).choose m := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom m
    have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm2 : ((2 * m)! : ℂ) = ((2 * m).choose m : ℂ) * (m ! : ℂ) ^ 2 := by
      exact_mod_cast (by linarith [hchoose] : (2 * m)! = (2 * m).choose m * (m !)^2)
    have hm3 : ((m : ℂ) + 1) * (catalan m : ℂ) = ((2 * m).choose m : ℂ) := by
      exact_mod_cast hsucc
    rw [hm2, ← hm3]
    push_cast
    field_simp [hfac]
  rw [hrhs] at hc
  refine Complex.hasProd_of_ofReal ?_
  convert hc using 1
  ext k
  push_cast
  simp only [mul_neg, sub_neg_eq_add]

/-- Catalan numbers expressed via `tprod`:
$$C_m = \frac{1}{m + 1} \prod_{k=1}^\infty \frac{(k + m)^2}{k(k + 2m)}.$$ -/
theorem catalan_eq_tprod (m : ℕ) :
    (catalan m : ℝ) = ((m : ℝ) + 1)⁻¹ *
      ∏' k : ℕ+, ((k : ℝ) + m) ^ 2 / ((k : ℝ) * ((k : ℝ) + 2 * m)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [(hasProd_catalan_mul_succ m).tprod_eq, inv_mul_cancel_left₀ hm1]

/-- Sanity check witness at `m = 2` (`(2 + 1) * C_2 = 6`). -/
theorem hasProd_catalan_mul_succ_two :
    HasProd (fun k : ℕ+ ↦ ((k : ℝ) + 2) ^ 2 / ((k : ℝ) * ((k : ℝ) + 4))) (6 : ℝ) := by
  have h := hasProd_catalan_mul_succ 2
  norm_num [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose] at h
  simpa using h

end Real

namespace Complex

/-- Sanity check witness for `hasProd_eulerBeta_inv` at `x = -1 / 2`, `y = 1 / 2`
(Wallis product). -/
theorem hasProd_eulerBeta_inv_neg_half_half :
    HasProd (fun k : ℕ+ ↦ (1 - 1 / (2 * (k : ℂ))) * (1 + 1 / (2 * (k : ℂ))))
      (2 / (Real.pi : ℂ)) := by
  have hxy : ∀ k : ℕ+, (-(1 / 2 : ℂ)) + (1 / 2 : ℂ) + k ≠ 0 := fun k ↦ by simp
  have hp := hasProd_eulerBeta_inv hxy
  have hrhs : Gamma (-(1 / 2 : ℂ) + 1 / 2 + 1) /
      (Gamma (-(1 / 2 : ℂ) + 1) * Gamma ((1 / 2 : ℂ) + 1)) = 2 / (Real.pi : ℂ) := by
    rw [show (-(1 / 2 : ℂ)) + 1 / 2 + 1 = 1 by ring,
      show (-(1 / 2 : ℂ)) + 1 = 1 / 2 by ring,
      Gamma_one, Gamma_add_one _ (by norm_num), Gamma_one_half_eq]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
      rw [← cpow_add _ _ hpi, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cpow_one]
    calc (1 : ℂ) / ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)))
        = 2 / ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = 2 / (Real.pi : ℂ) := by rw [hsqrt]
  rw [hrhs] at hp
  refine hp.congr_fun fun k ↦ ?_
  have hadd : (-(1 / 2 : ℂ) + 1 / 2) / k = 0 := by ring
  rw [hadd, add_zero, div_one]
  ring

end Complex
