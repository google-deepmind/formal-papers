/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PaperLib.InformationTheory.Coding.LeeMetric.Basic

import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Wood's Constant-Lee-Weight Divisibility Theorem

This module proves Wood's constant-Lee-weight divisibility theorem over odd prime fields
`ZMod p` under standard Lean axioms, via the nonvanishing of `L(χ, -1)` for nontrivial even
Dirichlet characters `χ` modulo `p` and character orthogonality on `(ZMod p)ˣ`.

## Main results

* `DirichletCharacter.LFunction_neg_one_ne_zero_of_even`: for prime `p`, a nontrivial even
  character `χ` satisfies `χ.LFunction (-1) ≠ 0`.
* `DirichletCharacter.LFunction_neg_one_eq_neg_half_mul_generalizedBernoulli_two`,
  `DirichletCharacter.generalizedBernoulli_two_eq_of_even_ne_one`,
  `DirichletCharacter.generalizedBernoulli_two_ne_zero_of_even`: evaluation and nonvanishing of
  `χ.generalizedBernoulli 2` (`B_{2, χ}`) for nontrivial even characters modulo a prime `p`.
* `DirichletCharacter.one_sub_four_mul_generalizedBernoulli_two_eq`,
  `DirichletCharacter.sum_Icc_mul_ne_zero_of_even`,
  `DirichletCharacter.sum_mul_leeWeight_eq_two_mul_sum_Icc`,
  `DirichletCharacter.sum_mul_leeWeight_ne_zero_of_even`,
  `DirichletCharacter.sum_units_mul_leeWeight_ne_zero_of_even`: nonvanishing of the
  character-weighted Lee sum over `ZMod p` and `(ZMod p)ˣ`.
* `InformationTheory.Coding.wood_constant_leeWeight`: for an odd prime `p`, if every nonzero
  multiple `c • v` of a nonzero word `v : ι → ZMod p` has the same Lee weight `W`, then there
  exists `α ≥ 1` such that every Lee weight `j ∈ {1, ..., (p - 1) / 2}` occurs in exactly `α`
  coordinates of `v`; in particular `(p - 1) / 2 ∣ hammingNorm v`, `leeNorm v = W`, and
  `(W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p`.
* `InformationTheory.Coding.exists_card_leeWeight_eq_of_constant_leeNorm`,
  `InformationTheory.Coding.half_sub_one_dvd_hammingNorm_of_constant_leeNorm`,
  `InformationTheory.Coding.constant_leeNorm_eq_hammingNorm_mul_avgNonzeroLeeWeight`: projected
  multiplicity, divisibility, and average-weight consequences of Wood's theorem.
* `InformationTheory.Coding.half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq`: for a nonzero
  linear code `C : LinearCode (ZMod p) ι` (`p` odd prime), if
  `Set.leeMinDist C = hammingMinDist C * ZMod.avgNonzeroLeeWeight p`, then
  `(p - 1) / 2 ∣ hammingMinDist C`.
* `InformationTheory.Coding.constant_leeWeight_witness_two_five`,
  `InformationTheory.Coding.not_constant_leeWeight_rep_five`,
  `InformationTheory.Coding.code215_leeMinDist_eq_hammingMinDist_mul_avg`: non-vacuity and
  sharpness witnesses over `ZMod 5`.

## References

* J. A. Wood, *The structure of linear codes of constant weight*, Transactions of the American
  Mathematical Society 354 (2002), no. 3, 1007–1026, doi:10.1090/S0002-9947-01-02905-1.
* S. T. Dougherty, *Algebraic Coding Theory Over Finite Commutative Rings*, Springer, 2017,
  doi:10.1007/978-3-319-59806-2.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, Vol. 16, North-Holland, 1977, ISBN 0-444-85193-3,
  doi:10.1016/S0924-6509(08)X7030-8.
* Tim L. Alderson, *Bounds on MLDR Codes Over ${\mathbb Z}_{p^t}$*, arXiv:2408.11107 (2024)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Dirichlet L-values at `-1`, generalized Bernoulli numbers, and Lee character sums -/

namespace DirichletCharacter

open Complex Finset

/-- For a prime `p`, the L-function of a nontrivial even Dirichlet character mod `p` does not
vanish at `s = -1`. -/
theorem LFunction_neg_one_ne_zero_of_even {p : ℕ} [hp : Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    χ.LFunction (-1) ≠ 0 := by
  intro hzero
  have hprim : χ.IsPrimitive := isPrimitive_of_ne_one_of_prime hp.out hχ
  have hre : (-1 : ℂ).re ≤ 0 := by norm_num
  obtain ⟨hgamma, _⟩ := (LFunction_eq_zero_iff_of_re_nonpos hprim hre).mp hzero
  obtain ⟨n, hn⟩ := (gammaFactor_eq_zero_iff_of_even hχ_even).mp hgamma
  have hneg : (1 : ℂ) = 2 * (n : ℂ) := neg_inj.mp hn
  norm_cast at hneg
  omega

private lemma eval_bernoulli_two (q : ℚ) :
    (Polynomial.bernoulli 2).eval q = q ^ 2 - q + 1 / 6 := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.eval_add, Polynomial.eval_monomial]
  norm_num [Nat.choose]
  ring

private lemma eval_map_bernoulli_two (z : ℂ) :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval z = z ^ 2 - z + 1 / 6 := by
  simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial]
  norm_num [Nat.choose]
  ring

private lemma generalizedBernoulli_two_eq_sum_eval {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) :
    χ.generalizedBernoulli 2 =
      (p : ℂ) * ∑ a : ZMod p,
        χ a * ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval ((a.val : ℂ) / p) := by
  rw [generalizedBernoulli_def]
  simp only [Nat.cast_ofNat, Int.reduceSub, zpow_one, map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [eval_bernoulli_two, eval_map_bernoulli_two]
  by_cases ha : a = 0
  · subst ha
    simp
  · simp only [ha, ↓reduceIte, map_add, map_sub, map_pow, map_div₀, map_natCast, map_one,
      map_ofNat]

/-- At `s = -1`, the Dirichlet L-function equals `-(1 / 2) * χ.generalizedBernoulli 2`. -/
theorem LFunction_neg_one_eq_neg_half_mul_generalizedBernoulli_two {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) :
    χ.LFunction (-1) = -(1 / 2) * χ.generalizedBernoulli 2 := by
  rw [LFunction, ZMod.LFunction, generalizedBernoulli_two_eq_sum_eval]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hcpow : (p : ℂ) ^ (-(-1 : ℂ)) = (p : ℂ) := by rw [neg_neg, cpow_one]
  have hsum : ∑ a : ZMod p, χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) (-1) =
      -(1 / 2) * ∑ a : ZMod p, χ a *
        ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval ((a.val : ℂ) / p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : (a.val : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hp_pos.le,
        (div_le_one hp_pos).mpr (Nat.cast_le.mpr a.val_lt.le)⟩
    have hhz := HurwitzZeta.hurwitzZeta_neg_nat (k := 1) one_ne_zero hmem
    have h1 : (-(1 : ℕ) : ℂ) = (-1 : ℂ) := by norm_num
    have h2 : (-1 : ℂ) / ((1 : ℕ) + 1 : ℂ) = -(1 / 2 : ℂ) := by norm_num
    rw [h1, h2] at hhz
    rw [ZMod.toAddCircle_apply, hhz]
    push_cast
    ring
  rw [hcpow, hsum]
  ring

/-- For any nontrivial even Dirichlet character `χ` of modulus `p ≥ 1`,
`B_{2, χ} = p⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ) ^ 2`. -/
theorem generalizedBernoulli_two_eq_of_even_ne_one {p : ℕ} [NeZero p]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    χ.generalizedBernoulli 2 = (p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ) ^ 2 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp1 : p ≠ 1 := fun h ↦ hχ (level_one' χ h)
  have hχ0 : χ 0 = 0 := χ.map_zero' hp1
  have hsum0 : ∑ a : ZMod p, χ a = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hsum1 : ∑ a : ZMod p, χ a * (a.val : ℂ) = 0 := by
    have hneg : ∑ a : ZMod p, χ a * (a.val : ℂ) =
        ∑ a : ZMod p, χ a * ((-a).val : ℂ) := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun a ↦ ?_
      rw [Equiv.neg_apply, neg_neg, hχ_even.eval_neg]
    have h2 : (2 : ℂ) * ∑ a : ZMod p, χ a * (a.val : ℂ) = (p : ℂ) * ∑ a : ZMod p, χ a := by
      calc (2 : ℂ) * ∑ a : ZMod p, χ a * (a.val : ℂ)
        _ = (∑ a : ZMod p, χ a * (a.val : ℂ)) + ∑ a : ZMod p, χ a * ((-a).val : ℂ) := by
          rw [two_mul, ← hneg]
        _ = ∑ a : ZMod p, χ a * ((a.val : ℂ) + ((-a).val : ℂ)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ a : ZMod p, (p : ℂ) * χ a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a = 0
          · subst ha; simp [hχ0]
          · have hlt : a.val < p := a.val_lt
            have hnv : (-a).val = p - a.val := by rw [ZMod.neg_val]; simp [ha]
            rw [hnv, Nat.cast_sub hlt.le]; ring
        _ = (p : ℂ) * ∑ a : ZMod p, χ a := by rw [← Finset.mul_sum]
    rw [hsum0, mul_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [generalizedBernoulli_two_eq_sum_eval]
  simp_rw [eval_map_bernoulli_two]
  calc (p : ℂ) * ∑ a : ZMod p, χ a * (((a.val : ℂ) / p) ^ 2 - (a.val : ℂ) / p + 1 / 6)
    _ = ∑ a : ZMod p,
          ((p : ℂ)⁻¹ * (χ a * (a.val : ℂ) ^ 2) - χ a * (a.val : ℂ) + (p : ℂ) / 6 * χ a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      field_simp
    _ = (p : ℂ)⁻¹ * (∑ a : ZMod p, χ a * (a.val : ℂ) ^ 2) -
          (∑ a : ZMod p, χ a * (a.val : ℂ)) + (p : ℂ) / 6 * (∑ a : ZMod p, χ a) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (p : ℂ)⁻¹ * ∑ a : ZMod p, χ a * (a.val : ℂ) ^ 2 := by rw [hsum1, hsum0]; ring

/-- For a prime `p`, the second generalized Bernoulli number `χ.generalizedBernoulli 2` of a
nontrivial even Dirichlet character mod `p` is nonzero. -/
theorem generalizedBernoulli_two_ne_zero_of_even {p : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    χ.generalizedBernoulli 2 ≠ 0 := by
  intro hzero
  apply LFunction_neg_one_ne_zero_of_even hχ hχ_even
  rw [LFunction_neg_one_eq_neg_half_mul_generalizedBernoulli_two, hzero, mul_zero]

private lemma sum_zmod_eq_sum_Icc_pred {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (hf0 : f 0 = 0) :
    ∑ a : ZMod p, f a = ∑ j ∈ Finset.Icc 1 (p - 1), f (j : ZMod p) := by
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i ↦ (i.val : ZMod p)
      invFun := fun a ↦ ⟨a.val, a.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  rw [← Equiv.sum_comp e f]
  simp only [Equiv.coe_fn_mk, e]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (j : ZMod p)) p]
  have hp_pos : 0 < p := NeZero.pos p
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp_pos, Nat.cast_zero, hf0, zero_add]
  congr 1

private lemma sum_Icc_pred_eq_half {p : ℕ} (hp_odd : _root_.Odd p) (g : ℕ → ℂ) :
    ∑ a ∈ Finset.Icc 1 (p - 1), g a =
      ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (g j + g (p - j)) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hpred : 2 * m + 1 - 1 = 2 * m := by omega
  have hIcc (k : ℕ) : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hm, hpred, Finset.sum_add_distrib, hIcc (2 * m), hIcc m]
  have hsplit : ∑ a ∈ Finset.Ico 1 (2 * m + 1), g a =
      ∑ a ∈ Finset.Ico 1 (m + 1), g a + ∑ a ∈ Finset.Ico (m + 1) (2 * m + 1), g a :=
    (Finset.sum_Ico_consecutive g (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ 2 * m + 1)).symm
  rw [hsplit]
  congr 1
  refine Finset.sum_bij (fun a _ ↦ 2 * m + 1 - a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
  · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_Ico] at ha₁ ha₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨2 * m + 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha; rw [Finset.mem_Ico] at ha; exact congrArg g (by omega)

private lemma sum_Icc_pred_eq_even_odd {p : ℕ} (hp_odd : _root_.Odd p) (g : ℕ → ℂ) :
    ∑ a ∈ Finset.Icc 1 (p - 1), g a =
      ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (g (2 * j) + g (p - 2 * j)) := by
  obtain ⟨m, rfl⟩ := hp_odd
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hpred : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hm, hpred]
  let s := Finset.Icc 1 m
  let s₁ := s.image (2 * ·)
  let s₂ := s.image (2 * m + 1 - 2 * ·)
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rw [Finset.mem_image] at ha₁ ha₂
    rcases ha₁ with ⟨j₁, hj₁, rfl⟩
    rcases ha₂ with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  have hunion : Finset.Icc 1 (2 * m) = s₁ ∪ s₂ := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, s₁, s₂, s]
    constructor
    · intro ha
      by_cases hev : a % 2 = 0
      · left; exact ⟨a / 2, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨m - a / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image,
    Finset.sum_add_distrib]
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc, s] at hx hy
    dsimp only at hxy
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_Icc, s] at hx hy
    dsimp only at hxy
    omega

private lemma sum_Icc_half_eq_zero_of_even {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ (j : ZMod p) = 0 := by
  have hp_odd : _root_.Odd p := hp.out.odd_of_ne_two hp2.ne'
  have h0 : χ 0 = 0 := χ.map_zero' (by omega)
  have hsum : ∑ a : ZMod p, χ a = 0 := χ.sum_eq_zero_of_ne_one hχ
  rw [sum_zmod_eq_sum_Icc_pred χ h0, sum_Icc_pred_eq_half hp_odd (fun a ↦ χ (a : ZMod p))] at hsum
  have hpair : ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (χ (j : ZMod p) + χ ((p - j : ℕ) : ZMod p)) =
      2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ (j : ZMod p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hcast : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
      rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
    rw [hcast, hχ_even.eval_neg, two_mul]
  rw [hpair] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- Character-weighted identity relating `χ.generalizedBernoulli 2` to the half-interval sum
`∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ j * (j : ℂ)` for an odd prime `p` and nontrivial even
character `χ`. -/
theorem one_sub_four_mul_generalizedBernoulli_two_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    (1 - 4 * χ 2) * χ.generalizedBernoulli 2 =
      4 * χ 2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ (j : ZMod p) * (j : ℂ) := by
  have hp_odd : _root_.Odd p := hp.out.odd_of_ne_two hp2.ne'
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hχ0 : χ 0 = 0 := χ.map_zero' (by omega)
  have hhalf0 := sum_Icc_half_eq_zero_of_even hp2 hχ hχ_even
  let m := (p - 1) / 2
  let S₁ : ℂ := ∑ j ∈ Finset.Icc 1 m, χ (j : ZMod p) * (j : ℂ)
  let S₂ : ℂ := ∑ j ∈ Finset.Icc 1 m, χ (j : ZMod p) * (j : ℂ) ^ 2
  -- Step 1: Express `p * B_{2, χ}` as a sum over `1 ≤ a ≤ p - 1`.
  have hB : (p : ℂ) * χ.generalizedBernoulli 2 =
      ∑ a ∈ Finset.Icc 1 (p - 1), χ (a : ZMod p) * (a : ℂ) ^ 2 := by
    rw [generalizedBernoulli_two_eq_of_even_ne_one hχ hχ_even, mul_inv_cancel_left₀ hp_ne]
    rw [sum_zmod_eq_sum_Icc_pred (fun a ↦ χ a * (a.val : ℂ) ^ 2) (by simp [hχ0])]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Icc] at ha
    rw [ZMod.val_natCast_of_lt (by omega : a < p)]
  -- Step 2: Pair `j` with `p - j` to relate `p * B_{2, χ}` to `S₁` and `S₂`.
  have h1 : (p : ℂ) * χ.generalizedBernoulli 2 = 2 * S₂ - 2 * (p : ℂ) * S₁ := by
    rw [hB, sum_Icc_pred_eq_half hp_odd (fun a ↦ χ (a : ZMod p) * (a : ℂ) ^ 2)]
    have hexp : ∑ j ∈ Finset.Icc 1 m,
          (χ (j : ZMod p) * (j : ℂ) ^ 2 + χ ((p - j : ℕ) : ZMod p) * ((p - j : ℕ) : ℂ) ^ 2) =
        2 * S₂ - 2 * (p : ℂ) * S₁ + (p : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 m, χ (j : ZMod p) := by
      simp only [S₂, S₁, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hcast : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
      rw [hcast, hχ_even.eval_neg, Nat.cast_sub (by omega : j ≤ p)]
      ring
    rw [hexp, hhalf0, mul_zero, add_zero]
  -- Step 3: Partition `{1, ..., p - 1}` into even `2j` and odd `p - 2j`.
  have h2 : (p : ℂ) * χ.generalizedBernoulli 2 = χ 2 * (8 * S₂ - 4 * (p : ℂ) * S₁) := by
    rw [hB, sum_Icc_pred_eq_even_odd hp_odd (fun a ↦ χ (a : ZMod p) * (a : ℂ) ^ 2)]
    have hexp : ∑ j ∈ Finset.Icc 1 m,
          (χ ((2 * j : ℕ) : ZMod p) * ((2 * j : ℕ) : ℂ) ^ 2 +
            χ ((p - 2 * j : ℕ) : ZMod p) * ((p - 2 * j : ℕ) : ℂ) ^ 2) =
        χ 2 * (8 * S₂ - 4 * (p : ℂ) * S₁ +
          (p : ℂ) ^ 2 * ∑ j ∈ Finset.Icc 1 m, χ (j : ZMod p)) := by
      simp only [S₂, S₁, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have h2j_le : 2 * j ≤ p := by omega
      have h2j_mod : ((2 * j : ℕ) : ZMod p) = 2 * (j : ZMod p) := by push_cast; rfl
      have hsub_mod : ((p - 2 * j : ℕ) : ZMod p) = -(2 * (j : ZMod p)) := by
        rw [Nat.cast_sub h2j_le, ZMod.natCast_self, zero_sub, h2j_mod]
      rw [h2j_mod, hsub_mod, hχ_even.eval_neg, map_mul, Nat.cast_sub h2j_le]
      push_cast
      ring
    rw [hexp, hhalf0, mul_zero, add_zero]
  -- Step 4: Eliminate `S₂` and cancel the factor `p`.
  have hS₂ : 2 * S₂ = (p : ℂ) * χ.generalizedBernoulli 2 + 2 * (p : ℂ) * S₁ := by
    linear_combination -h1
  have hcomb : (p : ℂ) * ((1 - 4 * χ 2) * χ.generalizedBernoulli 2) =
      (p : ℂ) * (4 * χ 2 * S₁) := by
    linear_combination h2 + 4 * χ 2 * hS₂
  exact mul_left_cancel₀ hp_ne hcomb

/-- For an odd prime `p` and a nontrivial even Dirichlet character `χ` mod `p`, the weighted sum
`∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ j * (j : ℂ)` is nonzero. -/
theorem sum_Icc_mul_ne_zero_of_even {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ (j : ZMod p) * (j : ℂ) ≠ 0 := by
  have hBne : χ.generalizedBernoulli 2 ≠ 0 :=
    generalizedBernoulli_two_ne_zero_of_even hχ hχ_even
  have h2unit : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr ((hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt zero_lt_two hp2)).symm)
  have h2norm : ‖χ 2‖ = 1 := by
    simpa [h2unit.unit_spec] using unit_norm_eq_one χ h2unit.unit
  have h14 : 1 - 4 * χ 2 ≠ 0 := by
    intro h
    have heq : 4 * χ 2 = 1 := by linear_combination -h
    have hn : ‖4 * χ 2‖ = ‖(1 : ℂ)‖ := congrArg norm heq
    rw [norm_mul, norm_ofNat, h2norm, mul_one, norm_one] at hn
    norm_num at hn
  have hlhs : (1 - 4 * χ 2) * χ.generalizedBernoulli 2 ≠ 0 := mul_ne_zero h14 hBne
  rw [one_sub_four_mul_generalizedBernoulli_two_eq hp2 hχ hχ_even] at hlhs
  exact right_ne_zero_of_mul hlhs

/-- For an odd prime `p` and any even Dirichlet character `χ` mod `p`, the character-weighted Lee
sum over `ZMod p` equals `2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ j * (j : ℂ)`. -/
theorem sum_mul_leeWeight_eq_two_mul_sum_Icc {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ_even : χ.Even) :
    ∑ z : ZMod p, χ z * (ZMod.leeWeight z : ℂ) =
      2 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), χ (j : ZMod p) * (j : ℂ) := by
  have hp_odd : _root_.Odd p := hp.out.odd_of_ne_two hp2.ne'
  rw [sum_zmod_eq_sum_Icc_pred (fun z ↦ χ z * (ZMod.leeWeight z : ℂ)) (by simp),
    sum_Icc_pred_eq_half hp_odd (fun a ↦ χ (a : ZMod p) * (ZMod.leeWeight (a : ZMod p) : ℂ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hcast : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
    rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
  have hwj : ZMod.leeWeight (j : ZMod p) = j := by
    rw [ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : j < p)]
    omega
  rw [hcast, hχ_even.eval_neg, ZMod.leeWeight_neg, hwj]
  ring

/-- For an odd prime `p` and a nontrivial even Dirichlet character `χ` mod `p`, the
character-weighted Lee sum `∑ z : ZMod p, χ z * (ZMod.leeWeight z : ℂ)` is nonzero. -/
theorem sum_mul_leeWeight_ne_zero_of_even {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    ∑ z : ZMod p, χ z * (ZMod.leeWeight z : ℂ) ≠ 0 := by
  rw [sum_mul_leeWeight_eq_two_mul_sum_Icc hp2 hχ_even]
  exact mul_ne_zero two_ne_zero (sum_Icc_mul_ne_zero_of_even hp2 hχ hχ_even)

private lemma sum_units_eq_sum_erase_zero {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) :
    ∑ z : (ZMod p)ˣ, f (z : ZMod p) = ∑ z ∈ Finset.univ.erase (0 : ZMod p), f z := by
  refine Finset.sum_bij (fun (z : (ZMod p)ˣ) _ ↦ (z : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro z _
    rw [Finset.mem_erase]
    exact ⟨Units.ne_zero z, Finset.mem_univ _⟩
  · intro z₁ _ z₂ _ h
    exact Units.ext h
  · intro z hz
    rw [Finset.mem_erase] at hz
    exact ⟨Units.mk0 z hz.1, Finset.mem_univ _, rfl⟩

/-- Unit-group variant of `sum_mul_leeWeight_ne_zero_of_even`: for an odd prime `p` and a
nontrivial even Dirichlet character `χ` mod `p`,
`∑ z : (ZMod p)ˣ, χ z * (ZMod.leeWeight (z : ZMod p) : ℂ) ≠ 0`. -/
theorem sum_units_mul_leeWeight_ne_zero_of_even {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) (hχ_even : χ.Even) :
    ∑ z : (ZMod p)ˣ, χ (z : ZMod p) * (ZMod.leeWeight (z : ZMod p) : ℂ) ≠ 0 := by
  rw [sum_units_eq_sum_erase_zero (fun z ↦ χ z * (ZMod.leeWeight z : ℂ))]
  have h0 : ∑ z ∈ Finset.univ.erase (0 : ZMod p), χ z * (ZMod.leeWeight z : ℂ) =
      ∑ z : ZMod p, χ z * (ZMod.leeWeight z : ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    simp
  rw [h0]
  exact sum_mul_leeWeight_ne_zero_of_even hp2 hχ hχ_even

end DirichletCharacter

/-! ### 2. Wood's Constant-Lee-Weight Divisibility Theorem -/

namespace InformationTheory.Coding

open TauCeti

private lemma leeWeight_eq_iff_eq_or_eq_neg {q : ℕ} [NeZero q] (a b : ZMod q) :
    ZMod.leeWeight a = ZMod.leeWeight b ↔ a = b ∨ a = -b := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hid := ZMod.leeWeight_sub_eq_or_add a b
  rw [h, sub_self, abs_zero] at hid
  have hmin : min (ZMod.leeWeight (a - b)) (ZMod.leeWeight (a + b)) = 0 := by
    exact_mod_cast hid
  rcases min_eq_iff.mp hmin with ⟨h0, _⟩ | ⟨h0, _⟩
  · left; exact sub_eq_zero.mp (ZMod.leeWeight_eq_zero_iff.mp h0)
  · right; exact add_eq_zero_iff_eq_neg.mp (ZMod.leeWeight_eq_zero_iff.mp h0)

private lemma filter_units_leeWeight_eq {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    Finset.univ.filter (fun u : (ZMod p)ˣ ↦ ZMod.leeWeight x = ZMod.leeWeight (u : ZMod p)) =
      if hx : x = 0 then ∅ else {Units.mk0 x hx, -Units.mk0 x hx} := by
  split_ifs with hx
  · subst hx
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.leeWeight_zero,
      Finset.notMem_empty, iff_false]
    intro h
    exact Units.ne_zero u (ZMod.leeWeight_eq_zero_iff.mp h.symm)
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, ← Units.val_inj, Units.val_mk0, Units.val_neg]
    rw [eq_comm, leeWeight_eq_iff_eq_or_eq_neg]

private lemma unit_ne_neg_self {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (u : (ZMod p)ˣ) :
    u ≠ -u := by
  intro h
  have h2u : (2 : ZMod p) * (u : ZMod p) = 0 := by
    have hval := congrArg Units.val h
    rw [Units.val_neg] at hval
    linear_combination hval
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
    omega
  exact Units.ne_zero u ((mul_eq_zero.mp h2u).resolve_left h2ne)

private lemma sum_units_card_leeWeight_eq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] (v : ι → ZMod p) :
    ∑ u : (ZMod p)ˣ,
        (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
      2 * hammingNorm v := by
  have hswap :
      ∑ u : (ZMod p)ˣ,
          (Finset.univ.filter fun i : ι ↦
            ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
        ∑ i : ι,
          (Finset.univ.filter fun u : (ZMod p)ˣ ↦
            ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, hammingNorm, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [filter_units_leeWeight_eq (v i)]
  by_cases hi : v i = 0
  · simp [hi]
  · simp [hi, Finset.card_pair (unit_ne_neg_self hp2 (Units.mk0 (v i) hi))]

private lemma sum_units_leeWeight_mul_card_eq {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] (v : ι → ZMod p) (c : (ZMod p)ˣ) :
    ∑ u : (ZMod p)ˣ, ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) *
        (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
      2 * leeNorm ((c : ZMod p) • v) := by
  have hswap :
      ∑ u : (ZMod p)ˣ, ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) *
          (Finset.univ.filter fun i : ι ↦
            ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
        ∑ i : ι, ∑ u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ ↦
            ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)),
          ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) := by
    simp_rw [Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hswap, leeNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [filter_units_leeWeight_eq (v i)]
  by_cases hi : v i = 0
  · simp [hi]
  · simp [hi, Finset.sum_pair (unit_ne_neg_self hp2 (Units.mk0 (v i) hi)),
      Pi.smul_apply, smul_eq_mul, mul_neg, ZMod.leeWeight_neg, two_mul]

private lemma units_mult_const_of_constant_leeNorm {p : ℕ} [hp : Fact p.Prime] (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {v : ι → ZMod p} {W : ℕ}
    (hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = W) (u₀ : (ZMod p)ˣ) :
    ((p - 1) / 2) *
        (Finset.univ.filter fun i : ι ↦
          ZMod.leeWeight (v i) = ZMod.leeWeight (u₀ : ZMod p)).card =
      hammingNorm v := by
  let mult : (ZMod p)ˣ → ℕ := fun u ↦
    (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card
  -- Step 1: Show all nontrivial character Fourier coefficients of `mult` vanish.
  have horth (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
      ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) = 0 := by
    rcases χ.even_or_odd with hχ_even | hχ_odd
    · have hzero : (∑ z : (ZMod p)ˣ, χ (z : ZMod p) * (ZMod.leeWeight (z : ZMod p) : ℂ)) *
          ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) = 0 := by
        have hsum_char : ∑ c : (ZMod p)ˣ, χ (c : ZMod p) = 0 := by
          have h0 : χ 0 = 0 := χ.map_zero' (by omega)
          rw [DirichletCharacter.sum_units_eq_sum_erase_zero (fun c ↦ χ c)]
          have htot := χ.sum_eq_zero_of_ne_one hχ
          rw [← Finset.add_sum_erase Finset.univ χ (Finset.mem_univ (0 : ZMod p)), h0, zero_add]
            at htot
          exact htot
        have hLHS :
            ∑ c : (ZMod p)ˣ, χ (c : ZMod p) *
                ∑ u : (ZMod p)ˣ, (ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) : ℂ) *
                  (mult u : ℂ) = 0 := by
          have hterm (c : (ZMod p)ˣ) :
              ∑ u : (ZMod p)ˣ, (ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) : ℂ) *
                  (mult u : ℂ) = 2 * (W : ℂ) := by
            have hn := congrArg (Nat.cast (R := ℂ)) (sum_units_leeWeight_mul_card_eq hp2 v c)
            push_cast at hn
            rwa [hconst (c : ZMod p) (Units.ne_zero c)] at hn
          simp_rw [hterm, ← Finset.sum_mul, hsum_char, zero_mul]
        have hRHS :
            ∑ c : (ZMod p)ˣ, χ (c : ZMod p) *
                ∑ u : (ZMod p)ˣ, (ZMod.leeWeight ((c * u : (ZMod p)ˣ) : ZMod p) : ℂ) *
                  (mult u : ℂ) =
              (∑ z : (ZMod p)ˣ, χ (z : ZMod p) * (ZMod.leeWeight (z : ZMod p) : ℂ)) *
                ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun c ↦ ?_
          rw [Equiv.coe_mulRight, show χ (c : ZMod p) =
              χ ((c * u : (ZMod p)ˣ) : ZMod p) * χ⁻¹ (u : ZMod p) by
            rw [MulChar.inv_apply', Units.val_mul, ← map_mul, mul_assoc,
              mul_inv_cancel₀ (Units.ne_zero u), mul_one]]
          ring
        rw [← hRHS, hLHS]
      have hne : ∑ z : (ZMod p)ˣ, χ (z : ZMod p) * (ZMod.leeWeight (z : ZMod p) : ℂ) ≠ 0 :=
        DirichletCharacter.sum_units_mul_leeWeight_ne_zero_of_even hp2 hχ hχ_even
      exact (mul_eq_zero.mp hzero).resolve_left hne
    · have hinv_odd : χ⁻¹.Odd := by
        rw [DirichletCharacter.Odd, MulChar.inv_apply', inv_neg, inv_one, hχ_odd]
      have hneg_sum : ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) =
          -∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.neg (ZMod p)ˣ) _ _ fun u ↦ ?_
        have hmu : mult (-u) = mult u := by
          simp [mult, Units.val_neg, ZMod.leeWeight_neg]
        rw [Equiv.neg_apply, Units.val_neg, hinv_odd.eval_neg, hmu]
        ring
      have h2 : (2 : ℂ) * ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) = 0 := by
        linear_combination hneg_sum
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Step 2: Apply character orthogonality inversion at `u₀`.
  have h1 :
      ∑ χ : DirichletCharacter ℂ p,
          χ (u₀ : ZMod p) * ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) =
        ∑ u : (ZMod p)ˣ, (mult u : ℂ) := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ p)]
    · simp
    · intro χ _ hχ
      rw [horth χ hχ, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h2 :
      ∑ χ : DirichletCharacter ℂ p,
          χ (u₀ : ZMod p) * ∑ u : (ZMod p)ˣ, χ⁻¹ (u : ZMod p) * (mult u : ℂ) =
        (p.totient : ℂ) * (mult u₀ : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (u : (ZMod p)ˣ) :
        ∑ χ : DirichletCharacter ℂ p, χ (u₀ : ZMod p) * (χ⁻¹ (u : ZMod p) * (mult u : ℂ)) =
          (mult u : ℂ) * if u = u₀ then (p.totient : ℂ) else 0 := by
      have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit (u₀ : ZMod p)
      have heq :
          ∑ χ : DirichletCharacter ℂ p, χ (u₀ : ZMod p) * (χ⁻¹ (u : ZMod p) * (mult u : ℂ)) =
            (mult u : ℂ) * ∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p)⁻¹ * χ (u₀ : ZMod p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [MulChar.inv_apply']
        ring
      simp only [heq, hsum, Units.val_inj]
    simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  -- Step 3: Compare both evaluations in `ℕ` and cancel the factor of `2`.
  have heq_c : (p.totient : ℂ) * (mult u₀ : ℂ) = (2 * hammingNorm v : ℂ) := by
    have hsum_mult := congrArg (Nat.cast (R := ℂ)) (sum_units_card_leeWeight_eq hp2 v)
    push_cast at hsum_mult
    exact h2.symm.trans (h1.trans hsum_mult)
  norm_cast at heq_c
  rw [Nat.totient_prime hp.out] at heq_c
  have hp_sub : p - 1 = 2 * ((p - 1) / 2) := by
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two hp2.ne'
    omega
  rw [hp_sub, mul_assoc] at heq_c
  exact Nat.mul_left_cancel zero_lt_two heq_c

/-- **Wood's Constant-Lee-Weight Divisibility Theorem**: for an odd prime `p` and a nonzero word
`v : ι → ZMod p`, if every nonzero scalar multiple `c • v` (`c ≠ 0`) has the same Lee weight `W`,
then there exists `α ≥ 1` such that every Lee weight `j ∈ {1, ..., (p - 1) / 2}` occurs in
exactly `α` coordinates of `v`, and consequently `hammingNorm v = α * ((p - 1) / 2)`,
`(p - 1) / 2 ∣ hammingNorm v`, `leeNorm v = W`, and
`(W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p`. -/
theorem wood_constant_leeWeight {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {v : ι → ZMod p} (hv : v ≠ 0) {W : ℕ}
    (hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = W) :
    ∃ α : ℕ, 0 < α ∧
      (∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
        (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = j).card = α) ∧
      hammingNorm v = α * ((p - 1) / 2) ∧
      (p - 1) / 2 ∣ hammingNorm v ∧
      leeNorm v = W ∧
      (W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p := by
  have : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < (p - 1) / 2 := by omega
  let u₁ : (ZMod p)ˣ := Units.mk0 (1 : ZMod p) one_ne_zero
  let α : ℕ :=
    (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = ZMod.leeWeight (u₁ : ZMod p)).card
  -- Step 1: Uniform Lee-weight multiplicity across all units and `j ∈ {1, ..., (p - 1) / 2}`.
  have hunit_eq (u : (ZMod p)ˣ) :
      (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
        α := by
    have hu := units_mult_const_of_constant_leeNorm hp2 hconst u
    have hu₁ := units_mult_const_of_constant_leeNorm hp2 hconst u₁
    exact Nat.mul_left_cancel hm_pos (hu.trans hu₁.symm)
  have hIcc (j : ℕ) (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
      (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = j).card = α := by
    rw [Finset.mem_Icc] at hj
    have hj_ne : (j : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff j p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hwj : ZMod.leeWeight ((Units.mk0 (j : ZMod p) hj_ne : (ZMod p)ˣ) : ZMod p) = j := by
      rw [Units.val_mk0, ZMod.leeWeight_def, ZMod.val_natCast_of_lt (by omega : j < p)]
      omega
    rw [← hwj]
    exact hunit_eq (Units.mk0 (j : ZMod p) hj_ne)
  -- Step 2: Positivity of `α`, Hamming-weight divisibility, and Lee-weight formula.
  have hα_pos : 0 < α := by
    have hv_ex : ∃ i : ι, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i₀, hi₀⟩ := hv_ex
    rw [← hunit_eq (Units.mk0 (v i₀) hi₀)]
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hham : hammingNorm v = α * ((p - 1) / 2) := by
    rw [← units_mult_const_of_constant_leeNorm hp2 hconst u₁, mul_comm]
  have hdvd : (p - 1) / 2 ∣ hammingNorm v := ⟨α, by rw [hham, mul_comm]⟩
  have hlee : leeNorm v = W := by
    simpa using hconst (1 : ZMod p) one_ne_zero
  -- Step 3: Average nonzero Lee-weight identity over `ℚ`.
  have hW_rat : (W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p := by
    have hsum_one := sum_units_leeWeight_mul_card_eq hp2 v 1
    rw [Units.val_one, one_smul, hlee] at hsum_one
    have hsum_units :
        ∑ u : (ZMod p)ˣ, ZMod.leeWeight (u : ZMod p) *
            (Finset.univ.filter fun i : ι ↦
              ZMod.leeWeight (v i) = ZMod.leeWeight (u : ZMod p)).card =
          α * ∑ a : ZMod p, ZMod.leeWeight a := by
      simp_rw [hunit_eq, mul_comm _ α, ← Finset.mul_sum]
      congr 1
      rw [DirichletCharacter.sum_units_eq_sum_erase_zero ZMod.leeWeight,
        ← Finset.add_sum_erase Finset.univ ZMod.leeWeight (Finset.mem_univ (0 : ZMod p)),
        ZMod.leeWeight_zero, zero_add]
    simp only [one_mul] at hsum_one
    rw [hsum_units] at hsum_one
    have hq := congrArg (Nat.cast (R := ℚ)) hsum_one
    push_cast at hq
    rw [ZMod.sum_leeWeight_eq_sub_one_mul_avgNonzeroLeeWeight p] at hq
    have hp_sub : (p : ℚ) - 1 = 2 * (((p - 1) / 2 : ℕ) : ℚ) := by
      have : p - 1 = 2 * ((p - 1) / 2) := by
        obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2.ne'
        omega
      have h1le : 1 ≤ p := hp.one_lt.le
      rw [← Nat.cast_one, ← Nat.cast_sub h1le]
      nth_rw 1 [this]
      rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [hp_sub] at hq
    have hham_q : (hammingNorm v : ℚ) = (α : ℚ) * (((p - 1) / 2 : ℕ) : ℚ) := by
      exact_mod_cast hham
    have hmul : (2 : ℚ) * (W : ℚ) = 2 * ((hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p) := by
      rw [← hq, hham_q]; ring
    exact mul_left_cancel₀ two_ne_zero hmul
  exact ⟨α, hα_pos, hIcc, hham, hdvd, hlee, hW_rat⟩

/-- Multiplicity statement of Wood's theorem: for an odd prime `p`, every Lee weight
`j ∈ {1, ..., (p - 1) / 2}` occurs in the same positive number `α` of coordinates of a
constant-Lee-weight word `v : ι → ZMod p`. -/
theorem exists_card_leeWeight_eq_of_constant_leeNorm {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {v : ι → ZMod p} (hv : v ≠ 0) {W : ℕ}
    (hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = W) :
    ∃ α : ℕ, 0 < α ∧ ∀ j ∈ Finset.Icc 1 ((p - 1) / 2),
      (Finset.univ.filter fun i : ι ↦ ZMod.leeWeight (v i) = j).card = α := by
  obtain ⟨α, hα, hIcc, -⟩ := wood_constant_leeWeight hp hp2 hv hconst
  exact ⟨α, hα, hIcc⟩

/-- Divisibility statement of Wood's theorem: `(p - 1) / 2 ∣ hammingNorm v` for every nonzero
constant-Lee-weight word `v : ι → ZMod p` (`p` odd prime). -/
theorem half_sub_one_dvd_hammingNorm_of_constant_leeNorm {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {v : ι → ZMod p} (hv : v ≠ 0) {W : ℕ}
    (hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = W) :
    (p - 1) / 2 ∣ hammingNorm v :=
  (wood_constant_leeWeight hp hp2 hv hconst).choose_spec.2.2.2.1

/-- Weight formula of Wood's theorem: `leeNorm v = W` and
`(W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p` for every nonzero
constant-Lee-weight word `v : ι → ZMod p` (`p` odd prime). -/
theorem constant_leeNorm_eq_hammingNorm_mul_avgNonzeroLeeWeight {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) {ι : Type*} [Fintype ι] {v : ι → ZMod p} (hv : v ≠ 0) {W : ℕ}
    (hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = W) :
    leeNorm v = W ∧ (W : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight p := by
  obtain ⟨-, -, -, -, -, hlee, hW⟩ := wood_constant_leeWeight hp hp2 hv hconst
  exact ⟨hlee, hW⟩

/-- Code-level Wood divisibility corollary: for a nonzero linear code `C : LinearCode (ZMod p) ι`
over an odd prime field `ZMod p`, if `Set.leeMinDist C = hammingMinDist C * avgNonzeroLeeWeight p`,
then `(p - 1) / 2 ∣ hammingMinDist C`. -/
theorem half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {ι : Type*} [Fintype ι] {C : LinearCode (ZMod p) ι} (hC : C ≠ ⊥)
    (heq : (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) =
      ((C : Set (ι → ZMod p)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight p) :
    (p - 1) / 2 ∣ (C : Set (ι → ZMod p)).hammingMinDist := by
  have : Fact p.Prime := ⟨hp⟩
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  -- Step 1: Pick a minimum-Hamming-weight codeword `v ∈ C \ {0}`.
  obtain ⟨v, hvC, hv0, hv_ham⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'
  rw [Submodule.coe_toAddSubgroup] at hv_ham
  let d := (C : Set (ι → ZMod p)).hammingMinDist
  have h_le (c : ZMod p) (hc : c ≠ 0) :
      (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) ≤ (leeNorm (c • v) : ℚ) := by
    have hcv0 : c • v ≠ 0 := by
      intro h0
      have h1 : (c⁻¹ : ZMod p) • (c • v) = 0 := by rw [h0, smul_zero]
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
      exact hv0 h1
    exact Nat.cast_le.mpr (Set.leeMinDist_le_leeNorm C.zero_mem (C.smul_mem c hvC) hcv0)
  -- Step 2: Sum `leeNorm (c • v)` over `c ≠ 0` and match the minimum-distance lower bound.
  have hsum :
      ∑ c ∈ Finset.univ.erase (0 : ZMod p), (leeNorm (c • v) : ℚ) =
        ((p : ℚ) - 1) * (d : ℚ) * ZMod.avgNonzeroLeeWeight p := by
    calc ∑ c ∈ Finset.univ.erase (0 : ZMod p), (leeNorm (c • v) : ℚ)
      _ = ∑ c ∈ Finset.univ.erase (0 : ZMod p), ∑ i : ι, (ZMod.leeWeight (c * v i) : ℚ) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp [leeNorm_def, Pi.smul_apply, smul_eq_mul]
      _ = ∑ i : ι, ∑ c ∈ Finset.univ.erase (0 : ZMod p), (ZMod.leeWeight (c * v i) : ℚ) :=
        Finset.sum_comm
      _ = ∑ i : ι, (if v i ≠ 0 then ((p : ℚ) - 1) * ZMod.avgNonzeroLeeWeight p else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hvi
        · have hbij :
              ∑ c ∈ Finset.univ.erase (0 : ZMod p), (ZMod.leeWeight (c * v i) : ℚ) =
                ∑ a ∈ Finset.univ.erase (0 : ZMod p), (ZMod.leeWeight a : ℚ) :=
            Finset.sum_bij (fun c _ ↦ c * v i)
              (fun c hc ↦ Finset.mem_erase.mpr
                ⟨mul_ne_zero (Finset.mem_erase.mp hc).1 hvi, Finset.mem_univ _⟩)
              (fun c₁ _ c₂ _ h ↦ mul_right_cancel₀ hvi h)
              (fun a ha ↦ ⟨a * (v i)⁻¹,
                Finset.mem_erase.mpr
                  ⟨mul_ne_zero (Finset.mem_erase.mp ha).1 (inv_ne_zero hvi), Finset.mem_univ _⟩,
                by rw [mul_assoc, inv_mul_cancel₀ hvi, mul_one]⟩)
              (fun _ _ ↦ rfl)
          rw [hbij, ← ZMod.sum_leeWeight_eq_sub_one_mul_avgNonzeroLeeWeight p,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
            ZMod.leeWeight_zero, Nat.cast_zero, zero_add]
        · rw [not_not] at hvi
          simp [hvi]
      _ = (hammingNorm v : ℚ) * (((p : ℚ) - 1) * ZMod.avgNonzeroLeeWeight p) := by
        rw [hammingNorm, Finset.card_filter, Finset.sum_boole, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]
        congr 1
      _ = ((p : ℚ) - 1) * (d : ℚ) * ZMod.avgNonzeroLeeWeight p := by
        rw [hv_ham]; ring
  have hcard : ((Finset.univ.erase (0 : ZMod p)).card : ℚ) = (p : ℚ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  -- Step 3: Deduce every nonzero multiple `c • v` attains `Set.leeMinDist C` and apply Wood.
  have hconst_q (c : ZMod p) (hc : c ≠ 0) :
      (leeNorm (c • v) : ℚ) = (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) := by
    by_contra hne
    have hlt : (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ) < (leeNorm (c • v) : ℚ) :=
      lt_of_le_of_ne (h_le c hc) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum
      (f := fun _ ↦ (Set.leeMinDist (C : Set (ι → ZMod p)) : ℚ))
      (g := fun x ↦ (leeNorm (x • v) : ℚ))
      (fun x hx ↦ h_le x (Finset.mem_erase.mp hx).1)
      ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, hlt⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard, heq, hsum] at hstrict
    linarith
  have hconst : ∀ c : ZMod p, c ≠ 0 → leeNorm (c • v) = Set.leeMinDist (C : Set (ι → ZMod p)) :=
    fun c hc ↦ Nat.cast_inj.mp (hconst_q c hc)
  rw [← hv_ham]
  exact half_sub_one_dvd_hammingNorm_of_constant_leeNorm hp hp2 hv0 hconst

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witness

/-- Positive non-vacuity witness for `wood_constant_leeWeight`: `(1, 2) : Fin 2 → ZMod 5` has
constant Lee weight `3`, orbit multiplicity `α = 1`, `(5 - 1) / 2 ∣ 2`, and
`(3 : ℚ) = 2 * ZMod.avgNonzeroLeeWeight 5`. -/
theorem constant_leeWeight_witness_two_five :
    let v : Fin 2 → ZMod 5 := ![1, 2]
    v ≠ 0 ∧
      (∀ c : ZMod 5, c ≠ 0 → leeNorm (c • v) = 3) ∧
      (∀ j ∈ Finset.Icc 1 ((5 - 1) / 2),
        (Finset.univ.filter fun i : Fin 2 ↦ ZMod.leeWeight (v i) = j).card = 1) ∧
      (5 - 1) / 2 ∣ hammingNorm v ∧
      (3 : ℚ) = (hammingNorm v : ℚ) * ZMod.avgNonzeroLeeWeight 5 := by
  intro v
  have hv0 : v ≠ 0 := by decide
  have hconst : ∀ c : ZMod 5, c ≠ 0 → leeNorm (c • v) = 3 := by
    intro c hc
    fin_cases c
    · exact absurd rfl hc
    all_goals decide
  obtain ⟨α, _, hIcc, hham, hdvd, _, hW⟩ :=
    wood_constant_leeWeight (by decide : Nat.Prime 5) (by decide : 2 < 5) hv0 hconst
  have hα : α = 1 := by
    have h1 := hIcc 1 (by decide)
    have hcard :
        (Finset.univ.filter fun i : Fin 2 ↦ ZMod.leeWeight (v i) = 1).card = 1 := by
      decide
    exact h1.symm.trans hcard
  subst hα
  exact ⟨hv0, hconst, hIcc, hdvd, hW⟩

/-- Negative sharpness witness: `(1, 1) : Fin 2 → ZMod 5` is nonzero and satisfies
`2 ∣ hammingNorm`, yet fails the constant-Lee-weight hypothesis (`leeNorm (1 • v) = 2` while
`leeNorm (2 • v) = 4`). -/
theorem not_constant_leeWeight_rep_five :
    let v : Fin 2 → ZMod 5 := ![1, 1]
    v ≠ 0 ∧
      ¬ (∃ W : ℕ, ∀ c : ZMod 5, c ≠ 0 → leeNorm (c • v) = W) := by
  intro v
  refine ⟨by decide, fun ⟨W, hW⟩ ↦ ?_⟩
  have h1 : leeNorm ((1 : ZMod 5) • v) = 2 := by decide
  have h2 : leeNorm ((2 : ZMod 5) • v) = 4 := by decide
  have hW1 := hW 1 (by decide)
  have hW2 := hW 2 (by decide)
  omega

/-- Positive code-level non-vacuity witness for `half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq`:
the `[2, 1]_5` linear code spanned by `(1, 2)` satisfies all hypotheses and conclusion of the
corollary. -/
theorem code215_leeMinDist_eq_hammingMinDist_mul_avg :
    let C : LinearCode (ZMod 5) (Fin 2) := Submodule.span (ZMod 5) {![1, 2]}
    C ≠ ⊥ ∧
      (Set.leeMinDist (C : Set (Fin 2 → ZMod 5)) : ℚ) =
        ((C : Set (Fin 2 → ZMod 5)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight 5 ∧
      (5 - 1) / 2 ∣ (C : Set (Fin 2 → ZMod 5)).hammingMinDist := by
  intro C
  have hmem : (![1, 2] : Fin 2 → ZMod 5) ∈ C := Submodule.subset_span rfl
  have hv0 : (![1, 2] : Fin 2 → ZMod 5) ≠ 0 := by decide
  have hC : C ≠ ⊥ := fun h ↦ hv0 (by simpa [h] using hmem)
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  have hlee : Set.leeMinDist (C : Set (Fin 2 → ZMod 5)) = 3 := by
    refine le_antisymm ?_ ?_
    · have h3 : leeNorm (![1, 2] : Fin 2 → ZMod 5) = 3 := by decide
      exact (Set.leeMinDist_le_leeNorm C.zero_mem hmem hv0).trans_eq h3
    · refine (Set.le_leeMinDist_iff_leeNorm hC').mpr fun x hx hx0 ↦ ?_
      change x ∈ C at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hc : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
      fin_cases c
      · exact absurd rfl hc
      all_goals decide
  have hham : (C : Set (Fin 2 → ZMod 5)).hammingMinDist = 2 := by
    refine le_antisymm ?_ ?_
    · have h2 : hammingNorm (![1, 2] : Fin 2 → ZMod 5) = 2 := by decide
      exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hmem hv0).trans_eq h2
    · refine (Set.le_hammingMinDist_iff_hammingNorm hC').mpr fun x hx hx0 ↦ ?_
      change x ∈ C at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hc : c ≠ 0 := fun hc ↦ hx0 (by simp [hc])
      fin_cases c
      · exact absurd rfl hc
      all_goals decide
  have heq : (Set.leeMinDist (C : Set (Fin 2 → ZMod 5)) : ℚ) =
      ((C : Set (Fin 2 → ZMod 5)).hammingMinDist : ℚ) * ZMod.avgNonzeroLeeWeight 5 := by
    rw [hlee, hham, ZMod.avgNonzeroLeeWeight_five]
    norm_num
  exact ⟨hC, heq, half_sub_one_dvd_hammingMinDist_of_leeMinDist_eq
    (by decide : Nat.Prime 5) (by decide : 2 < 5) hC heq⟩

end Witness

end InformationTheory.Coding
