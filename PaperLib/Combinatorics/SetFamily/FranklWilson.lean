module

public import PaperLib.Combinatorics.SetFamily.GrassmannSpace
public import Mathlib.LinearAlgebra.Dual.Defs

import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Frankl–Wilson $s$-Intersecting Erdős–Ko–Rado Theorem for Vector Spaces

This module proves under standard Lean axioms the **Frankl–Wilson (1986) $s$-Intersecting
Erdős–Ko–Rado
Theorem for Vector Spaces** (`Submodule.natCard_le_qBinom_of_isSIntersecting` and
`Submodule.natCard_le_max_qBinom_of_isSIntersecting`) via the $q$-Wilson spectral matrix method on
`Grassmann.Space F V k`.

## Main declarations

- `qBinom_vandermonde`, `qAltVandermonde`, `qBinom_le_pow_mul_two`,
  `qBinom_le_pow_mul_eight_thirds`, `qBinom_le_pow_mul_thirtytwo_ninths`,
  `qBinom_sub_div_qBinom_le_zpow`
- `Submodule.IsCrossIntersecting`, `Submodule.IsSIntersecting`,
  `Submodule.isSIntersecting_one_iff_not_disjoint`, `Submodule.IsSIntersecting.map_linearEquiv`,
  `Submodule.IsSIntersecting.dualAnnihilator`
- `Grassmann.indVec`, `Grassmann.qDisjPairOp`, `Grassmann.qDisjPairOp_apply_eq`,
  `Grassmann.qDisjPairOp_isSymmetric`, `Grassmann.qDisjPairOp_apply_of_mem_harmonicSubspace`,
  `Grassmann.qWilsonCoeff`, `Grassmann.qWilsonMu`, `Grassmann.qWilsonOp`,
  `Grassmann.qWilsonOp_apply_of_mem_harmonicSubspace`, `Grassmann.inner_qWilsonOp_indVec_eq_zero`,
  `Grassmann.qWilsonMu_eq_neg_one`, `Grassmann.qWilsonMu_zero_add_one`,
  `Grassmann.abs_qWilsonMu_lt_one`, `Grassmann.neg_one_le_qWilsonMu`
- `Submodule.natCard_le_qBinom_of_isSIntersecting`,
  `Submodule.natCard_le_max_qBinom_of_isSIntersecting`,
  `Submodule.exists_isSIntersecting_two_star_attained_fin_six_zmod_two`,
  `Submodule.exists_isSIntersecting_two_subspace_attained_fin_six_zmod_two`,
  `Submodule.exists_not_isSIntersecting_two_fin_six_zmod_two`,
  `Submodule.exists_isSIntersecting_two_gt_star_fin_five_zmod_two`

## References

* Jiaqi Liao, Hong Liu, Guiying Yan, *Isodiametric inequality for vector spaces*,
  arXiv:2503.19239 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Algebraic $q$-Binomial Identities & Elementary Bounds -/

section QBinomialVandermondeAndBounds

open Finset

/-- **$q$-Vandermonde Convolution Identity** over any commutative semiring `R`:
$\binom{A + r}{m}_q = \sum_{s=0}^m q^{(m - s)(r - s)} \binom{A}{m - s}_q \binom{r}{s}_q$. -/
theorem qBinom_vandermonde {R : Type*} [CommSemiring R] (q : R) (A r m : ℕ) :
    qBinom q (A + r) m =
      ∑ s ∈ range (m + 1), q ^ ((m - s) * (r - s)) * qBinom q A (m - s) * qBinom q r s := by
  induction r generalizing m with
  | zero =>
    rw [add_zero, sum_range_succ']
    have hz : ∑ x ∈ range m, q ^ ((m - (x + 1)) * (0 - (x + 1))) *
        qBinom q A (m - (x + 1)) * qBinom q 0 (x + 1) = 0 :=
      sum_eq_zero fun x _ ↦ by rw [qBinom_zero_left_succ, mul_zero]
    rw [hz, zero_add]; simp
  | succ r ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hL : qBinom q (A + (r + 1)) (m + 1) =
          q ^ (m + 1) * qBinom q (A + r) (m + 1) + qBinom q (A + r) m := by
        rw [← add_assoc, qBinom_succ_succ]
      rw [hL, ih (m + 1), ih m, sum_range_succ' (fun s ↦ q ^ ((m + 1 - s) * (r - s)) *
          qBinom q A (m + 1 - s) * qBinom q r s) (m + 1), mul_add, mul_sum,
        sum_range_succ' (fun s ↦ q ^ ((m + 1 - s) * (r + 1 - s)) *
          qBinom q A (m + 1 - s) * qBinom q (r + 1) s) (m + 1)]
      have h0 : q ^ (m + 1) * (q ^ ((m + 1 - 0) * (r - 0)) * qBinom q A (m + 1 - 0) *
            qBinom q r 0) =
          q ^ ((m + 1 - 0) * (r + 1 - 0)) * qBinom q A (m + 1 - 0) * qBinom q (r + 1) 0 := by
        simp only [Nat.sub_zero, qBinom_zero_right, mul_one]
        rw [← mul_assoc, ← pow_add, show m + 1 + (m + 1) * r = (m + 1) * (r + 1) by ring]
      have htail : ∑ x ∈ range (m + 1), q ^ (m + 1) * (q ^ ((m + 1 - (x + 1)) * (r - (x + 1))) *
            qBinom q A (m + 1 - (x + 1)) * qBinom q r (x + 1)) +
          ∑ x ∈ range (m + 1), q ^ ((m - x) * (r - x)) * qBinom q A (m - x) * qBinom q r x =
          ∑ x ∈ range (m + 1), q ^ ((m + 1 - (x + 1)) * (r + 1 - (x + 1))) *
            qBinom q A (m + 1 - (x + 1)) * qBinom q (r + 1) (x + 1) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun x hx ↦ ?_
        have hxm : x ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hx)
        simp only [Nat.succ_sub_succ_eq_sub, qBinom_succ_succ, mul_add]; congr 1
        rcases lt_or_ge r (x + 1) with hlt | hle
        · rw [qBinom_eq_zero_of_lt q hlt]; simp
        · have hexp : (m + 1) + (m - x) * (r - (x + 1)) = (m - x) * (r - x) + (x + 1) := by
            have hr1 : r - x = (r - (x + 1)) + 1 := by omega
            rw [hr1, mul_add_one]; omega
          rw [← mul_assoc, ← mul_assoc, ← pow_add, hexp, pow_add]; ring
      rw [add_right_comm, htail, h0, add_comm]

private lemma qAltVandermonde_zero_left {R : Type*} [CommRing R] (q : R) (b c : ℕ) :
    ∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) * qBinom q b u =
      if b = 0 then 1 else (-1 : R) ^ c * q ^ ((c + 1).choose 2) * qBinom q (b - 1) c := by
  induction c with
  | zero => have hc0 : Nat.choose 0 2 = 0 := rfl; split_ifs <;> simp [hc0]
  | succ c ih =>
    rw [sum_range_succ, ih]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [qBinom_zero_left_succ]
    · simp only [hb0, ↓reduceIte]
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
      have hch : (c + 2).choose 2 = (c + 1).choose 2 + (c + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [Nat.succ_sub_one, qBinom_succ_succ, hch, pow_add, pow_succ (-1 : R)]; ring

/-- **Alternating $q$-Vandermonde Identity** over any commutative ring `R`:
$\sum_{u=0}^c (-1)^u q^{\binom{u}{2}} \binom{a + c - u}{c - u}_q \binom{b}{u}_q =
q^{bc} \binom{a - b + c}{c}_q$ if $b \le a$, and
$(-1)^c q^{ac + \binom{c+1}{2}} \binom{b - a - 1}{c}_q$ if $a < b$. -/
theorem qAltVandermonde {R : Type*} [CommRing R] (q : R) (a b c : ℕ) :
    ∑ u ∈ range (c + 1),
        (-1 : R) ^ u * q ^ (u.choose 2) * qBinom q (a + c - u) (c - u) * qBinom q b u =
      if b ≤ a then q ^ (b * c) * qBinom q (a - b + c) c
      else (-1 : R) ^ c * q ^ (a * c + (c + 1).choose 2) * qBinom q (b - a - 1) c := by
  induction a generalizing c with
  | zero =>
    have hc : ∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) * qBinom q (0 + c - u) (c - u) *
        qBinom q b u = ∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) * qBinom q b u :=
      sum_congr rfl fun u _ ↦ by rw [zero_add, qBinom_self, mul_one]
    rw [hc, qAltVandermonde_zero_left]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · simp [hb0, show ¬ b ≤ 0 by omega]
  | succ a ih_a =>
    induction c with
    | zero => have hc0 : Nat.choose 0 2 = 0 := rfl; split_ifs <;> simp [hc0]
    | succ c ih_c =>
      have hstep : ∑ u ∈ range (c + 2), (-1 : R) ^ u * q ^ (u.choose 2) *
            qBinom q ((a + 1) + (c + 1) - u) (c + 1 - u) * qBinom q b u =
          q ^ (a + 1) * (∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) *
            qBinom q ((a + 1) + c - u) (c - u) * qBinom q b u) +
          ∑ u ∈ range (c + 2), (-1 : R) ^ u * q ^ (u.choose 2) *
            qBinom q (a + (c + 1) - u) (c + 1 - u) * qBinom q b u := by
        rw [sum_range_succ, sum_range_succ (n := c + 1) (f := fun u ↦ (-1 : R) ^ u *
          q ^ (u.choose 2) * qBinom q (a + (c + 1) - u) (c + 1 - u) * qBinom q b u), mul_sum]
        have hinner : ∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) *
              qBinom q ((a + 1) + (c + 1) - u) (c + 1 - u) * qBinom q b u =
            ∑ u ∈ range (c + 1), q ^ (a + 1) * ((-1 : R) ^ u * q ^ (u.choose 2) *
              qBinom q ((a + 1) + c - u) (c - u) * qBinom q b u) +
            ∑ u ∈ range (c + 1), (-1 : R) ^ u * q ^ (u.choose 2) *
              qBinom q (a + (c + 1) - u) (c + 1 - u) * qBinom q b u := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun u hu ↦ ?_
          have huc : u ≤ c := Nat.lt_succ_iff.mp (mem_range.mp hu)
          rw [show a + 1 + (c + 1) - u = (a + c + 1 - u) + 1 by omega, show c + 1 - u = (c - u) + 1
            by omega, qBinom_succ_succ_dual, show a + c + 1 - u - (c - u) = a + 1 by omega,
            show a + c + 1 - u = (a + 1) + c - u by omega, show (c - u) + 1 = c + 1 - u by omega,
            show qBinom q ((a + 1) + c - u) (c + 1 - u) =
              qBinom q (a + (c + 1) - u) (c + 1 - u) by congr 1; omega]; ring
        simp only [Nat.sub_self, qBinom_zero_right] at hinner ⊢; rw [hinner]; ring
      rw [hstep, ih_c, ih_a (c + 1)]
      rcases lt_trichotomy b (a + 1) with hlt | rfl | hgt
      · have hba : b ≤ a := by omega
        have hba1 : b ≤ a + 1 := by omega
        simp only [hba, hba1, ↓reduceIte]
        rw [show a + 1 - b + (c + 1) = (a - b + c + 1) + 1 by omega, qBinom_succ_succ_dual,
          show a - b + c + 1 - c = a + 1 - b by omega, show a + 1 - b + c = a - b + c + 1 by omega,
          show a - b + (c + 1) = a - b + c + 1 by omega]
        have hp1 : q ^ (a + 1) * q ^ (b * c) = q ^ (b * (c + 1)) * q ^ (a + 1 - b) := by
          rw [← pow_add, ← pow_add]; congr 1; zify [hba1]; ring
        linear_combination (qBinom q (a - b + c + 1) c) * hp1
      · simp only [le_rfl, ↓reduceIte, show ¬ a + 1 ≤ a by omega, Nat.sub_self, zero_add,
          qBinom_self, mul_one, show a + 1 - a - 1 = 0 by omega, qBinom_zero_left_succ,
          mul_zero, add_zero, ← pow_add, show a + 1 + (a + 1) * c = (a + 1) * (c + 1) by ring]
      · simp only [show ¬ b ≤ a + 1 by omega, show ¬ b ≤ a by omega, ↓reduceIte]
        have hch : (c + 2).choose 2 = (c + 1).choose 2 + (c + 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hp1 : q ^ (a + 1) * q ^ ((a + 1) * c + (c + 1).choose 2) =
            q ^ ((a + 1) * (c + 1) + (c + 1).choose 2) := by rw [← pow_add]; congr 1; ring
        have hpas : qBinom q (b - a - 1) (c + 1) = q ^ (c + 1) *
            qBinom q (b - (a + 1) - 1) (c + 1) + qBinom q (b - (a + 1) - 1) c := by
          rw [show b - a - 1 = (b - (a + 1) - 1) + 1 by omega, qBinom_succ_succ]
        rw [show a * (c + 1) + (c + 1 + 1).choose 2 = (a + 1) * (c + 1) + (c + 1).choose 2 by
          change a * (c + 1) + (c + 2).choose 2 = _; rw [hch]; ring, hpas,
          show (c + 1 + 1).choose 2 = (c + 1).choose 2 + (c + 1) from hch,
          pow_add q ((a + 1) * (c + 1)) ((c + 1).choose 2 + (c + 1)), pow_add q ((c + 1).choose 2)
          (c + 1), pow_add q ((a + 1) * (c + 1)) ((c + 1).choose 2), pow_succ (-1 : R)]
        linear_combination ((-1 : R) ^ c * qBinom q (b - (a + 1) - 1) c) * hp1

private lemma qBinom_le_pow_div_prod {q a b : ℕ} (hq : 2 ≤ q) (hba : b ≤ a) :
    (qBinom q a b : ℝ) ≤
      (q : ℝ) ^ (b * (a - b)) / ∏ j ∈ range b, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hinv_le : (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
  have hinv_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := (inv_pos.mpr (zero_lt_one.trans hq1)).le
  rw [qBinom_eq_pow_mul_prod_div_prod hq1 hba]
  have hnum_le : ∏ j ∈ range b, (1 - (q : ℝ)⁻¹ ^ (a - j)) ≤ 1 := prod_le_one₀ (fun j hj ↦ by
    have hjb : j < b := mem_range.mp hj
    linarith [pow_lt_one₀ hinv_nn (inv_lt_one_of_one_lt₀ hq1) (by omega : a - j ≠ 0)])
    (fun j _ ↦ by linarith [pow_nonneg hinv_nn (a - j)])
  have hden2_pos : 0 < ∏ j ∈ range b, (1 - (1 / 2 : ℝ) ^ (j + 1)) :=
    prod_pos fun j _ ↦ sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero j))
  have hden_ge : ∏ j ∈ range b, (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤
      ∏ j ∈ range b, (1 - (q : ℝ)⁻¹ ^ (j + 1)) :=
    prod_le_prod₀ (fun j _ ↦ (sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num)
      (Nat.succ_ne_zero j))).le) (fun j _ ↦ by linarith [pow_le_pow_left₀ hinv_nn hinv_le (j + 1)])
  exact div_le_div₀ (pow_nonneg (zero_lt_one.trans hq1).le _)
    (mul_le_of_le_one_right (pow_nonneg (zero_lt_one.trans hq1).le _) hnum_le) hden2_pos hden_ge

private lemma sum_Ico_half_pow (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Ico a b, (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt; · simp
    · rw [sum_Ico_succ_top (by omega : a ≤ b), ih (by omega), pow_succ]; ring

private lemma prod_one_sub_half_pow_ge_nine_thirtytwo (b : ℕ) :
    (9 / 32 : ℝ) ≤ ∏ j ∈ range b, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  rcases le_or_gt b 2 with hb2 | hb3
  · interval_cases b <;> norm_num [prod_range_succ]
  · have hsplit : ∏ j ∈ range b, (1 - (1 / 2 : ℝ) ^ (j + 1)) =
        (∏ j ∈ range 2, (1 - (1 / 2 : ℝ) ^ (j + 1))) *
          ∏ j ∈ Ico 2 b, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      rw [range_eq_Ico, range_eq_Ico]
      exact (prod_Ico_consecutive (fun j ↦ 1 - (1 / 2 : ℝ) ^ (j + 1))
        (by omega : 0 ≤ 2) (by omega : 2 ≤ b)).symm
    have hpre : ∏ j ∈ range 2, (1 - (1 / 2 : ℝ) ^ (j + 1)) = (3 / 8 : ℝ) := by
      norm_num [prod_range_succ]
    have hsum_le : ∑ j ∈ Ico 2 b, (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 4 : ℝ) := by
      rw [sum_Ico_half_pow 2 b (by omega)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b by positivity,
        show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num]
    have htail : (3 / 4 : ℝ) ≤ ∏ j ∈ Ico 2 b, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      have hweier := one_sub_sum_le_prod_one_sub (s := Ico 2 b)
        (a := fun j ↦ (1 / 2 : ℝ) ^ (j + 1)) (fun _ _ ↦ by positivity)
        (fun j _ ↦ pow_le_one₀ (by norm_num) (by norm_num))
      linarith
    rw [hsplit, hpre]; linarith

/-- Elementary sharp upper bound for Gaussian $q$-binomial coefficients (`2 ≤ q`, `b ≤ a`,
`min b (a - b) ≤ 1`): $\binom{a}{b}_q \le 2 q^{b(a - b)}$. -/
theorem qBinom_le_pow_mul_two {q a b : ℕ} (hq : 2 ≤ q) (hba : b ≤ a) (hmin : min b (a - b) ≤ 1) :
    (qBinom q a b : ℝ) ≤ 2 * (q : ℝ) ^ (b * (a - b)) := by
  wlog hbb : b ≤ a - b generalizing b
  · have hsym := this (Nat.sub_le a b) (by rw [Nat.sub_sub_self hba, min_comm]; exact hmin)
      (by omega)
    rw [Nat.sub_sub_self hba, mul_comm (a - b) b] at hsym; rwa [← qBinom_symm (q : ℝ) hba]
  have hb1 : b ≤ 1 := by omega
  have hdiv := qBinom_le_pow_div_prod hq hba
  interval_cases b
  · simp
  · norm_num [prod_range_succ] at hdiv; simp only [one_mul]; linarith

/-- Elementary sharp upper bound for Gaussian $q$-binomial coefficients (`2 ≤ q`, `b ≤ a`,
`min b (a - b) ≤ 2`): $\binom{a}{b}_q \le \frac{8}{3} q^{b(a - b)}$. -/
theorem qBinom_le_pow_mul_eight_thirds {q a b : ℕ} (hq : 2 ≤ q) (hba : b ≤ a)
    (hmin : min b (a - b) ≤ 2) : (qBinom q a b : ℝ) ≤ (8 / 3 : ℝ) * (q : ℝ) ^ (b * (a - b)) := by
  wlog hbb : b ≤ a - b generalizing b
  · have hsym := this (Nat.sub_le a b) (by rw [Nat.sub_sub_self hba, min_comm]; exact hmin)
      (by omega)
    rw [Nat.sub_sub_self hba, mul_comm (a - b) b] at hsym; rwa [← qBinom_symm (q : ℝ) hba]
  have hb2 : b ≤ 2 := by omega
  have hdiv := qBinom_le_pow_div_prod hq hba
  have hqnn : (0 : ℝ) ≤ (q : ℝ) ^ (b * (a - b)) := pow_nonneg (Nat.cast_nonneg _) _
  interval_cases b
  · simp only [qBinom_zero_right, zero_mul, pow_zero, mul_one]; norm_num
  · norm_num [prod_range_succ] at hdiv; simp only [one_mul]
    nlinarith [pow_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (a - 1)]
  · norm_num [prod_range_succ] at hdiv; linarith

/-- Uniform elementary upper bound for all Gaussian $q$-binomial coefficients (`2 ≤ q`, `b ≤ a`):
$\binom{a}{b}_q \le \frac{32}{9} q^{b(a - b)}$. -/
theorem qBinom_le_pow_mul_thirtytwo_ninths {q a b : ℕ} (hq : 2 ≤ q) (hba : b ≤ a) :
    (qBinom q a b : ℝ) ≤ (32 / 9 : ℝ) * (q : ℝ) ^ (b * (a - b)) :=
  (qBinom_le_pow_div_prod hq hba).trans ((div_le_div_of_nonneg_left
    (pow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
    (prod_one_sub_half_pow_ge_nine_thirtytwo b)).trans_eq (by ring))

/-- Descending step-ratio upper bound for Gaussian $q$-binomial coefficients (`2 ≤ q`, `d ≤ B ≤ A`):
$\binom{A - d}{B - d}_q / \binom{A}{B}_q \le q^{-d(A - B)}$. -/
theorem qBinom_sub_div_qBinom_le_zpow {q A B d : ℕ} (hq : 2 ≤ q) (hdB : d ≤ B) (hBA : B ≤ A) :
    (qBinom q (A - d) (B - d) : ℝ) / (qBinom q A B : ℝ) ≤
      (q : ℝ) ^ (-((d * (A - B) : ℕ) : ℤ)) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (q : ℝ) ≠ 0 := (zero_lt_one.trans hq1).ne'
  induction d with
  | zero => simp [div_self (qBinom_pos (Nat.cast_nonneg q) hBA).ne']
  | succ d ih =>
    have hstep := qBinom_succ_succ_mul_pow_sub_one q (A - d - 1) (B - d - 1)
    rw [show A - d - 1 + 1 = A - d by omega, show B - d - 1 + 1 = B - d by omega] at hstep
    have hpos1 : (0 : ℝ) < (qBinom q (A - d) (B - d) : ℝ) :=
      qBinom_pos (Nat.cast_nonneg q) (by omega)
    have hpos2 : (0 : ℝ) < (qBinom q A B : ℝ) := qBinom_pos (Nat.cast_nonneg q) hBA
    have hA_pos : (0 : ℝ) < (q : ℝ) ^ (A - d) - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (A - B) := pow_pos (zero_lt_one.trans hq1) _
    have hstepR : (qBinom q (A - d) (B - d) : ℝ) * ((q : ℝ) ^ (B - d) - 1) =
        (qBinom q (A - d - 1) (B - d - 1) : ℝ) * ((q : ℝ) ^ (A - d) - 1) := by
      have h1 : 1 ≤ q ^ (B - d) := Nat.one_le_pow _ q (by omega)
      have h2 : 1 ≤ q ^ (A - d) := Nat.one_le_pow _ q (by omega)
      have hz : ((qBinom q (A - d) (B - d) * (q ^ (B - d) - 1) : ℕ) : ℝ) =
          ((qBinom q (A - d - 1) (B - d - 1) * (q ^ (A - d) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hstep
      push_cast [h1] at hz; push_cast [h2] at hz; simp only [qBinom_natCast] at hz; exact hz
    have hq_sub : ((q : ℝ) ^ (B - d) - 1) * (q : ℝ) ^ (A - B) ≤ (q : ℝ) ^ (A - d) - 1 := by
      rw [sub_mul, one_mul, ← pow_add, show B - d + (A - B) = A - d by omega]
      linarith [one_le_pow₀ hq1.le (n := A - B)]
    have hmul1 : (qBinom q (A - d - 1) (B - d - 1) : ℝ) * (q : ℝ) ^ (A - B) ≤
        (qBinom q (A - d) (B - d) : ℝ) := by
      apply le_of_mul_le_mul_right _ hA_pos
      calc (qBinom q (A - d - 1) (B - d - 1) : ℝ) * (q : ℝ) ^ (A - B) * ((q : ℝ) ^ (A - d) - 1)
          = (qBinom q (A - d - 1) (B - d - 1) : ℝ) * ((q : ℝ) ^ (A - d) - 1) *
              (q : ℝ) ^ (A - B) := by ring
        _ = (qBinom q (A - d) (B - d) : ℝ) * (((q : ℝ) ^ (B - d) - 1) * (q : ℝ) ^ (A - B)) := by
            rw [← hstepR]; ring
        _ ≤ (qBinom q (A - d) (B - d) : ℝ) * ((q : ℝ) ^ (A - d) - 1) :=
            mul_le_mul_of_nonneg_left hq_sub hpos1.le
    have hrat1 : (qBinom q (A - (d + 1)) (B - (d + 1)) : ℝ) / (qBinom q (A - d) (B - d) : ℝ) ≤
        (q : ℝ) ^ (-((A - B : ℕ) : ℤ)) := by
      rw [show A - (d + 1) = A - d - 1 by omega, show B - (d + 1) = B - d - 1 by omega,
        zpow_neg, zpow_natCast, div_le_iff₀ hpos1, inv_eq_one_div, one_div_mul_eq_div,
        le_div_iff₀ hpow_pos]
      exact hmul1
    have hmul := mul_le_mul hrat1 (ih (by omega))
      (div_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _) hpos2.le)
      (zpow_nonneg (Nat.cast_nonneg q) _)
    rw [div_mul_div_cancel₀ hpos1.ne', ← zpow_add₀ hq0] at hmul
    refine hmul.trans_eq ?_; congr 1; push_cast; ring

end QBinomialVandermondeAndBounds

/-! ### 2. Cross-Intersecting and $s$-Intersecting Subspace Families -/

namespace Submodule

section IntersectingSubmodules
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Two families `𝒜, ℬ` of subspaces of `V` are *cross-`s`-intersecting* if
`s ≤ Module.finrank F ↥(A ⊓ B)` for all `A ∈ 𝒜` and `B ∈ ℬ`. -/
def IsCrossIntersecting (s : ℕ) (𝒜 ℬ : Set (Submodule F V)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, s ≤ Module.finrank F ↥(A ⊓ B)

/-- A family `𝒞` of subspaces of `V` is *`s`-intersecting* if
`s ≤ Module.finrank F ↥(A ⊓ B)` for all `A, B ∈ 𝒞`. -/
def IsSIntersecting (s : ℕ) (𝒞 : Set (Submodule F V)) : Prop := IsCrossIntersecting s 𝒞 𝒞

/-- Definitional unfolding of `Submodule.IsCrossIntersecting`. -/
theorem isCrossIntersecting_def (s : ℕ) (𝒜 ℬ : Set (Submodule F V)) :
    IsCrossIntersecting s 𝒜 ℬ = (∀ A ∈ 𝒜, ∀ B ∈ ℬ, s ≤ Module.finrank F ↥(A ⊓ B)) := rfl

/-- Definitional unfolding of `Submodule.IsSIntersecting`. -/
theorem isSIntersecting_def (s : ℕ) (𝒞 : Set (Submodule F V)) :
    IsSIntersecting s 𝒞 = (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, s ≤ Module.finrank F ↥(A ⊓ B)) := rfl

@[simp, grind =] theorem isCrossIntersecting_iff {s : ℕ} {𝒜 ℬ : Set (Submodule F V)} :
    IsCrossIntersecting s 𝒜 ℬ ↔ ∀ A ∈ 𝒜, ∀ B ∈ ℬ, s ≤ Module.finrank F ↥(A ⊓ B) := Iff.rfl

@[simp, grind =] theorem isSIntersecting_iff {s : ℕ} {𝒞 : Set (Submodule F V)} :
    IsSIntersecting s 𝒞 ↔ ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, s ≤ Module.finrank F ↥(A ⊓ B) := Iff.rfl

/-- Symmetry of `Submodule.IsCrossIntersecting`. -/
theorem IsCrossIntersecting.symm {s : ℕ} {𝒜 ℬ : Set (Submodule F V)}
    (h : IsCrossIntersecting s 𝒜 ℬ) : IsCrossIntersecting s ℬ 𝒜 := fun B hB A hA ↦ by
  rw [inf_comm]; exact h A hA B hB

/-- Downward subset monotonicity of `Submodule.IsCrossIntersecting`. -/
theorem IsCrossIntersecting.mono {s : ℕ} {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (Submodule F V)}
    (h𝒜 : 𝒜₁ ⊆ 𝒜₂) (hℬ : ℬ₁ ⊆ ℬ₂) (h : IsCrossIntersecting s 𝒜₂ ℬ₂) :
    IsCrossIntersecting s 𝒜₁ ℬ₁ := fun A hA B hB ↦ h A (h𝒜 hA) B (hℬ hB)

/-- Antitonicity of `Submodule.IsSIntersecting` in the intersection dimension `s`. -/
theorem IsSIntersecting.mono {s₁ s₂ : ℕ} {𝒞 : Set (Submodule F V)} (hs : s₁ ≤ s₂)
    (h : IsSIntersecting s₂ 𝒞) : IsSIntersecting s₁ 𝒞 := fun A hA B hB ↦ hs.trans (h A hA B hB)

/-- Downward subset monotonicity of `Submodule.IsSIntersecting`. -/
theorem IsSIntersecting.subset {s : ℕ} {𝒞₁ 𝒞₂ : Set (Submodule F V)} (h𝒞 : 𝒞₁ ⊆ 𝒞₂)
    (h : IsSIntersecting s 𝒞₂) : IsSIntersecting s 𝒞₁ := IsCrossIntersecting.mono h𝒞 h𝒞 h

/-- In a finite-dimensional vector space `V`, `IsSIntersecting 1 𝒞` holds iff all pairs in `𝒞`
are non-disjoint. -/
theorem isSIntersecting_one_iff_not_disjoint [FiniteDimensional F V] {𝒞 : Set (Submodule F V)} :
    IsSIntersecting 1 𝒞 ↔ ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, ¬ Disjoint A B := by
  refine forall₂_congr fun A _ ↦ forall₂_congr fun B _ ↦ ?_
  rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero, disjoint_iff]

/-- Linear-equivalence invariance of `Submodule.IsSIntersecting`. -/
theorem IsSIntersecting.map_linearEquiv {V' : Type*} [AddCommGroup V'] [Module F V']
    {s : ℕ} {𝒞 : Set (Submodule F V)} (e : V ≃ₗ[F] V') (h : IsSIntersecting s 𝒞) :
    IsSIntersecting s ((fun A : Submodule F V ↦ A.map (e : V →ₗ[F] V')) '' 𝒞) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  rw [← Submodule.map_inf (e : V →ₗ[F] V') e.injective, e.finrank_map_eq]; exact h A hA B hB
end IntersectingSubmodules

/-- Projective duality for `Submodule.IsSIntersecting`: if `𝒞` is an `s`-intersecting family of
`k`-subspaces of a finite-dimensional `F`-vector space `V`, then `Submodule.dualAnnihilator '' 𝒞`
is `(Module.finrank F V + s - 2 * k)`-intersecting. -/
theorem IsSIntersecting.dualAnnihilator {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {k s : ℕ}
    {𝒞 : Set (Submodule F V)} (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hInt : IsSIntersecting s 𝒞) :
    IsSIntersecting (Module.finrank F V + s - 2 * k) (Submodule.dualAnnihilator '' 𝒞) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  rw [← Submodule.dualAnnihilator_sup_eq]
  have := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊔ B)
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have := h𝒞 A hA; have := h𝒞 B hB; have := hInt A hA B hB; omega

end Submodule

/-! ### 3. Grassmann $q$-Wilson Spectral Operator -/

namespace Grassmann

open Finset
open scoped RealInnerProductSpace

section IndicatorAndQDisjPair

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The `{0, 1}`-valued indicator vector of a subspace family `𝒞` in `Grassmann.Space F V k`. -/
noncomputable def indVec (k : ℕ) (𝒞 : Set (Submodule F V)) : Space F V k :=
  WithLp.toLp 2 fun A ↦ @ite ℝ (A.val ∈ 𝒞) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `Grassmann.indVec`. -/
theorem indVec_def (k : ℕ) (𝒞 : Set (Submodule F V)) : indVec k 𝒞 =
    WithLp.toLp 2 fun A : Slice F V k ↦ @ite ℝ (A.val ∈ 𝒞) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =]
theorem indVec_apply (k : ℕ) (𝒞 : Set (Submodule F V)) (A : Slice F V k) :
    indVec k 𝒞 A = @ite ℝ (A.val ∈ 𝒞) (Classical.propDecidable _) 1 0 := rfl

section Finite

variable [Finite F] [FiniteDimensional F V]

/-- Coordinate sum of `Grassmann.indVec k 𝒞` for a `k`-uniform subspace family `𝒞`. -/
theorem indVec_sum {k : ℕ} {𝒞 : Set (Submodule F V)} (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) :
    ∑ A : Slice F V k, indVec k 𝒞 A = (Nat.card 𝒞 : ℝ) := by
  classical
  have hsum : ∑ A : Slice F V k, indVec k 𝒞 A =
      ∑ A : Slice F V k, if A.val ∈ 𝒞 then (1 : ℝ) else 0 :=
    sum_congr rfl fun A _ ↦ by by_cases hA : A.val ∈ 𝒞 <;> simp [hA]
  rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩, invFun :=
        fun y ↦ ⟨⟨y.val, h𝒞 y.val y.property⟩, y.property⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl })

/-- Squared Euclidean norm of `Grassmann.indVec k 𝒞` for a `k`-uniform subspace family `𝒞`. -/
theorem indVec_norm_sq {k : ℕ} {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) : ‖indVec k 𝒞‖ ^ 2 = (Nat.card 𝒞 : ℝ) := by
  classical
  rw [← real_inner_self_eq_norm_sq, inner_space_eq, ← indVec_sum h𝒞]
  exact sum_congr rfl fun A _ ↦ by by_cases hA : A.val ∈ 𝒞 <;> simp [hA]

end Finite
end IndicatorAndQDisjPair

section QDisjPairOp
variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- The $q$-Wilson intersection-counting operator `Q_{k, r} = D_{k - r, k} ∘ K_{k - r, k}` on
`Grassmann.Space F V k`. -/
noncomputable def qDisjPairOp (k r : ℕ) : Space F V k →ₗ[ℝ] Space F V k :=
  (inclOp F V (k - r) k).comp (disjOp F V (k - r) k)

/-- Definitional unfolding of `Grassmann.qDisjPairOp`. -/
theorem qDisjPairOp_def (k r : ℕ) :
    qDisjPairOp F V k r = (inclOp F V (k - r) k).comp (disjOp F V (k - r) k) := rfl
end QDisjPairOp

section QDisjPairOpTheory

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Kernel coordinate formula for `Grassmann.qDisjPairOp F V k r`:
$(Q_{k, r} g)(A) = \sum_B q^{\dim(A \cap B) (k - r)} \binom{k - \dim(A \cap B)}{k - r}_q g(B)$. -/
@[simp, grind =]
theorem qDisjPairOp_apply_eq (k r : ℕ) (g : Space F V k) (A : Slice F V k) :
    qDisjPairOp F V k r g A = ∑ B : Slice F V k,
      ((Nat.card F : ℝ) ^ (Module.finrank F ↥(A.val ⊓ B.val) * (k - r)) *
        (qBinom (Nat.card F) (k - Module.finrank F ↥(A.val ⊓ B.val)) (k - r) : ℝ)) * g B := by
  classical
  rw [qDisjPairOp_def, LinearMap.comp_apply, inclOp_apply]; simp_rw [disjOp_apply]
  have hswap : ∀ I : Slice F V (k - r),
      (if I.val ≤ A.val then ∑ B : Slice F V k, if Disjoint I.val B.val then g B else 0 else 0) =
      ∑ B : Slice F V k, if I.val ≤ A.val ∧ Disjoint I.val B.val then g B else 0 := fun I ↦ by
    by_cases hIA : I.val ≤ A.val <;> simp [hIA]
  simp_rw [hswap]; rw [sum_comm]; refine sum_congr rfl fun B _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  let W₀ : Submodule F ↥A.val := (A.val ⊓ B.val).comap A.val.subtype
  have hW₀ : Module.finrank F W₀ = Module.finrank F ↥(A.val ⊓ B.val) :=
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : A.val ⊓ B.val ≤ A.val)).finrank_eq
  have hbij : Nat.card {I : Slice F V (k - r) // I.val ≤ A.val ∧ Disjoint I.val B.val} =
      Nat.card {J : Slice F ↥A.val (k - r) // (⊥ : Submodule F ↥A.val) ≤ J.val ∧
          Disjoint J.val W₀} :=
    Nat.card_congr
      { toFun := fun I ↦ ⟨⟨I.val.val.comap A.val.subtype,
          (Submodule.comapSubtypeEquivOfLe I.property.1).finrank_eq.trans I.val.property⟩, bot_le,
          disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ Subtype.ext
            ((Submodule.mem_bot F).mp (I.property.2.le_bot ⟨hx1, (Submodule.mem_inf.mp hx2).2⟩)))⟩
        invFun := fun J ↦ ⟨⟨J.val.val.map A.val.subtype,
          (Submodule.equivMapOfInjective A.val.subtype A.val.injective_subtype
            J.val.val).symm.finrank_eq.trans J.val.property⟩, Submodule.map_subtype_le A.val
                J.val.val,
          disjoint_iff.mpr (eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ ↦ by
            obtain ⟨x, hxJ, rfl⟩ := Submodule.mem_map.mp hy1
            simp [(Submodule.mem_bot F).mp (J.property.2.le_bot ⟨hxJ, ⟨x.property, hy2⟩⟩)])⟩
        left_inv := fun I ↦ Subtype.ext (Subtype.ext (by
          dsimp only; rw [Submodule.map_comap_subtype, inf_eq_right.mpr I.property.1]))
        right_inv := fun J ↦ Subtype.ext (Subtype.ext (by
          dsimp only; exact Submodule.comap_map_eq_of_injective A.val.injective_subtype
              J.val.val)) }
  rw [hbij, natCard_slice_le_and_disjoint (F := F) (V := ↥A.val) (Nat.zero_le (k - r))
    (finrank_bot F ↥A.val) hW₀ disjoint_bot_left, A.property]
  simp only [Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, qBinom_natCast]

/-- `Grassmann.qDisjPairOp F V k r` is symmetric on `Grassmann.Space F V k`. -/
theorem qDisjPairOp_isSymmetric (k r : ℕ) : (qDisjPairOp F V k r).IsSymmetric := fun x y ↦ by
  simp only [inner_space_eq, qDisjPairOp_apply_eq, mul_sum, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  rw [inf_comm B.val A.val]; ring

private lemma qDisjPairOp_mem_inclSubspace {k r m : ℕ} (hmk : m ≤ k) {w : Space F V k}
    (hw : w ∈ inclSubspace F V k m) : qDisjPairOp F V k r w ∈ inclSubspace F V k m := by
  rw [qDisjPairOp_def, LinearMap.comp_apply]
  rcases le_or_gt m (k - r) with hmkr | hgt
  · obtain ⟨u, hu⟩ := disjOp_mem_inclSubspace hmkr hmk hw
    rw [← hu, inclOp_comp_inclOp F V hmkr]; exact Submodule.smul_mem _ _ ⟨u, rfl⟩
  · obtain ⟨u, hu⟩ := show disjOp F V (k - r) k w ∈ inclSubspace F V (k - r) (k - r) by simp
    rw [← hu, inclOp_comp_inclOp F V le_rfl]
    exact inclSubspace_mono (by omega) hmk (Submodule.smul_mem _ _ ⟨u, rfl⟩)

/-- Exact eigenvalue of `Grassmann.qDisjPairOp F V k r` on `Grassmann.harmonicSubspace F V k i`
when `r ≤ k`. -/
theorem qDisjPairOp_apply_of_mem_harmonicSubspace {k r i : ℕ} (hrk : r ≤ k) {g : Space F V k}
    (hg : g ∈ harmonicSubspace F V k i) :
    qDisjPairOp F V k r g =
      ((-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
        (qBinom (Nat.card F) (k - i) r : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - k + r - i) (k - i) : ℝ)) • g := by
  rcases lt_or_ge (Module.finrank F V) k with hVk | hkV
  · have hg0 : g = 0 := by
      ext A; exact absurd (A.property ▸ Submodule.finrank_le A.val) (not_le_of_gt hVk)
    rw [hg0, map_zero, smul_zero]
  · rcases lt_or_ge k i with hki | hik
    · obtain ⟨f, hf⟩ := harmonicSubspace_le_inclSubspace k i hg
      rw [inclOp_eq_zero_of_lt F V hki] at hf; rw [← hf, map_zero, smul_zero]
    · have hdim_eq : Module.finrank F V - (k - r) - i = Module.finrank F V - k + r - i := by omega
      cases i with
      | zero =>
        have hc0 : Nat.choose 0 2 = 0 := rfl; obtain ⟨f, rfl⟩ := hg
        rw [qDisjPairOp_def, LinearMap.comp_apply, disjOp_inclOp_zero, map_smul,
          inclOp_comp_inclOp F V (Nat.zero_le _), smul_smul]
        simp only [Nat.sub_zero, pow_zero, hc0, add_zero, one_mul]
        rw [qBinom_symm (Nat.card F : ℝ) (k := r) hrk,
          show Module.finrank F V - (k - r) = Module.finrank F V - k + r by omega]; congr 1; ring
      | succ m =>
        obtain ⟨⟨f, rfl⟩, hg_orth⟩ := hg
        have horth : ∀ {c : ℝ}, qDisjPairOp F V k r (inclOp F V (m + 1) k f) -
              c • inclOp F V (m + 1) k f ∈ inclSubspace F V k m →
            qDisjPairOp F V k r (inclOp F V (m + 1) k f) = c • inclOp F V (m + 1) k f := fun hsub ↦
          sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp (Submodule.sub_mem _ (fun w hw ↦ by
            rw [← qDisjPairOp_isSymmetric (F := F) (V := V) k r w _]
            exact hg_orth _ (qDisjPairOp_mem_inclSubspace (by omega) hw))
            (Submodule.smul_mem _ _ hg_orth) _ hsub))
        refine horth ?_
        rcases le_or_gt (m + 1) (k - r) with hle | hlt
        · obtain ⟨u, hu⟩ := disjOp_inclOp_sub_mem_inclSubspace (F := F) (V := V)
            (a := k - r) (b := k) (i := m + 1) hik (by omega) f
          have hu' : inclOp F V m (k - r) u = disjOp F V (k - r) k (inclOp F V (m + 1) k f) -
              ((-1 : ℝ) ^ (m + 1) * (Nat.card F : ℝ) ^ ((k - r) * (k - (m + 1)) +
                (m + 1).choose 2) * (qBinom (Nat.card F) (Module.finrank F V - (k - r) - (m + 1))
                (k - (m + 1)) : ℝ)) • inclOp F V (m + 1) (k - r) f := hu
          have hmap := congrArg (inclOp F V (k - r) k) hu'
          rw [map_sub, map_smul, inclOp_comp_inclOp F V hle,
            inclOp_comp_inclOp F V (by omega)] at hmap
          have hsym : qBinom (Nat.card F : ℝ) (k - (m + 1)) (k - r - (m + 1)) =
              qBinom (Nat.card F : ℝ) (k - (m + 1)) r := by
            rw [← qBinom_symm (Nat.card F : ℝ) (by omega : k - r - (m + 1) ≤ k - (m + 1))]
            congr 1; omega
          rw [hsym, smul_smul, ← LinearMap.comp_apply, ← qDisjPairOp_def, hdim_eq] at hmap
          exact ⟨(qBinom (Nat.card F) (k - m) (k - r - m) : ℝ) • u, by
            rw [map_smul, hmap]; congr 2; ring⟩
        · rw [qBinom_eq_zero_of_lt _ (by omega : k - (m + 1) < r), mul_zero, zero_mul,
            zero_smul, sub_zero]
          obtain ⟨u, hu⟩ := show disjOp F V (k - r) k (inclOp F V (m + 1) k f) ∈
              inclSubspace F V (k - r) (k - r) by simp
          rw [qDisjPairOp_def, LinearMap.comp_apply, ← hu, inclOp_comp_inclOp F V le_rfl]
          exact inclSubspace_mono (by omega) (by omega) (Submodule.smul_mem _ _ ⟨u, rfl⟩)

end QDisjPairOpTheory

section QWilsonOperator

/-- Coefficient $c_r$ in the $q$-Wilson spectral linear combination of `Grassmann.qDisjPairOp`. -/
noncomputable def qWilsonCoeff (q n k t r : ℕ) : ℝ :=
  (-1 : ℝ) ^ (t - 1 - r) * (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
    ((qBinom q (k - 1 - r) (t - 1 - r) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ))

/-- Definitional unfolding of `Grassmann.qWilsonCoeff`. -/
theorem qWilsonCoeff_def (q n k t r : ℕ) : qWilsonCoeff q n k t r = (-1 : ℝ) ^ (t - 1 - r) *
    (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
    ((qBinom q (k - 1 - r) (t - 1 - r) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ)) := rfl

/-- The $i$-th harmonic eigenvalue $\mu_i(q; n, k, t)$ of `Grassmann.qWilsonOp`. -/
noncomputable def qWilsonMu (q n k t i : ℕ) : ℝ := (-1 : ℝ) ^ i * ∑ r ∈ range t,
  qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
  (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ)

/-- Definitional unfolding of `Grassmann.qWilsonMu`. -/
theorem qWilsonMu_def (q n k t i : ℕ) : qWilsonMu q n k t i = (-1 : ℝ) ^ i * ∑ r ∈ range t,
    qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
    (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ) := rfl

/-- The $q$-Wilson linear operator $M_{k, t} = \sum_{r=0}^{t-1} c_r Q_{k, r}$ on
`Grassmann.Space F V k`. -/
noncomputable def qWilsonOp (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (k t : ℕ) : Space F V k →ₗ[ℝ] Space F V k where
  toFun g := ∑ r ∈ range t,
    qWilsonCoeff (Nat.card F) (Module.finrank F V) k t r • qDisjPairOp F V k r g
  map_add' f g := by simp only [map_add, smul_add, sum_add_distrib]
  map_smul' c g := by simp only [map_smul, RingHom.id_apply, smul_sum, smul_comm c]

/-- Definitional unfolding of `Grassmann.qWilsonOp`. -/
theorem qWilsonOp_def {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k t : ℕ) (g : Space F V k) : qWilsonOp F V k t g = ∑ r ∈ range t,
    qWilsonCoeff (Nat.card F) (Module.finrank F V) k t r • qDisjPairOp F V k r g := rfl

@[simp, grind =]
theorem qWilsonOp_apply {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (k t : ℕ) (g : Space F V k) (A : Slice F V k) :
    qWilsonOp F V k t g A = ∑ r ∈ range t,
      qWilsonCoeff (Nat.card F) (Module.finrank F V) k t r * qDisjPairOp F V k r g A := by
  rw [qWilsonOp_def]; induction t with | zero => simp | succ t _ => simp [sum_range_succ]

/-- Spectral action of `Grassmann.qWilsonOp F V k t` on `Grassmann.harmonicSubspace F V k i`
(`t ≤ k`). -/
theorem qWilsonOp_apply_of_mem_harmonicSubspace {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t i : ℕ} (htk : t ≤ k)
    {g : Space F V k} (hg : g ∈ harmonicSubspace F V k i) :
    qWilsonOp F V k t g = qWilsonMu (Nat.card F) (Module.finrank F V) k t i • g := by
  rw [qWilsonOp_def]
  have hterm : ∀ r ∈ range t,
      qWilsonCoeff (Nat.card F) (Module.finrank F V) k t r • qDisjPairOp F V k r g =
        (qWilsonCoeff (Nat.card F) (Module.finrank F V) k t r * (-1 : ℝ) ^ i *
          (Nat.card F : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
          (qBinom (Nat.card F) (k - i) r : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - k + r - i) (k - i) : ℝ)) • g := fun r hr ↦ by
    rw [qDisjPairOp_apply_of_mem_harmonicSubspace (by have := mem_range.mp hr; omega) hg,
      smul_smul]; congr 1; ring
  rw [sum_congr rfl hterm, ← sum_smul, qWilsonMu_def, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- Orthogonal vanishing `⟪indVec k 𝒞, qWilsonOp F V k t (indVec k 𝒞)⟫ = 0` for any
`t`-intersecting family `𝒞` of `k`-subspaces. -/
theorem inner_qWilsonOp_indVec_eq_zero {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k t : ℕ} {𝒞 : Set (Submodule F V)}
    (hInt : Submodule.IsSIntersecting t 𝒞) :
    ⟪indVec k 𝒞, qWilsonOp F V k t (indVec k 𝒞)⟫ = 0 := by
  classical
  rw [qWilsonOp_def, inner_sum]; refine sum_eq_zero fun r hr ↦ ?_
  rw [mem_range] at hr; rw [inner_smul_right, inner_space_eq]
  suffices h : ∑ A : Slice F V k, indVec k 𝒞 A * qDisjPairOp F V k r (indVec k 𝒞) A = 0 by
    rw [h, mul_zero]
  refine sum_eq_zero fun A _ ↦ ?_
  by_cases hA : A.val ∈ 𝒞
  · rw [qDisjPairOp_apply_eq]
    suffices hsum : ∑ B : Slice F V k,
        ((Nat.card F : ℝ) ^ (Module.finrank F ↥(A.val ⊓ B.val) * (k - r)) *
          (qBinom (Nat.card F) (k - Module.finrank F ↥(A.val ⊓ B.val)) (k - r) : ℝ)) *
          indVec k 𝒞 B = 0 by rw [hsum, mul_zero]
    refine sum_eq_zero fun B _ ↦ ?_
    by_cases hB : B.val ∈ 𝒞
    · have hAB := hInt A.val hA B.val hB
      have hle : Module.finrank F ↥(A.val ⊓ B.val) ≤ k :=
        (Submodule.finrank_mono inf_le_left).trans_eq A.property
      rw [qBinom_eq_zero_of_lt _ (by omega : k - Module.finrank F ↥(A.val ⊓ B.val) < k - r),
        mul_zero, zero_mul]
    · simp [hB]
  · simp [hA]

end QWilsonOperator

section QWilsonSpectrum

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]; push_cast; linarith

private lemma qBinom_mul_qBinom_sub_right {q M r s : ℕ} (hq : 2 ≤ q) (hsr : s ≤ r) :
    qBinom q M r * qBinom q r s = qBinom q M s * qBinom q (M - s) (r - s) := by
  rcases le_or_gt r M with hrM | hlt
  · have htri := qBinom_mul_qBinom_sub (q := q) (m := M) (r := M - r) (s := s) hq (by omega)
    rw [show M - (M - r) = r by omega, qBinom_symm q hrM,
      ← qBinom_symm q (by omega : M - r ≤ M - s), show M - s - (M - r) = r - s by omega] at htri
    exact htri
  · rw [qBinom_eq_zero_of_lt q hlt, zero_mul]
    rcases lt_or_ge M s with hMs | hsM
    · rw [qBinom_eq_zero_of_lt q hMs, zero_mul]
    · rw [qBinom_eq_zero_of_lt q (by omega : M - s < r - s), mul_zero]

private lemma qBinom_ratio_eq_for_mu {q n k t i r : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (hit : i ≤ t) (htk : t ≤ k) :
    (qBinom q (n - k + r - i) (k - i) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ) =
      (qBinom q (n - k + r - i) (t - i) : ℝ) / (qBinom q (k - i) (t - i) : ℝ) := by
  have htri := qBinom_mul_qBinom_sub (q := q) (m := n - k + r - i) (r := n - 2 * k + r)
    (s := t - i) hq (by omega)
  rw [show n - k + r - i - (n - 2 * k + r) = k - i by omega,
    show n - k + r - i - (t - i) = n - k + r - t by omega] at htri
  have hs1 := qBinom_symm q (by omega : k - i ≤ n - k + r - i)
  rw [show n - k + r - i - (k - i) = n - 2 * k + r by omega] at hs1
  have hs2 := qBinom_symm q (by omega : k - t ≤ n - k + r - t)
  rw [show n - k + r - t - (k - t) = n - 2 * k + r by omega] at hs2
  rw [hs1, hs2] at htri
  have hR : ((qBinom q (n - k + r - i) (k - i) * qBinom q (k - i) (t - i) : ℕ) : ℝ) =
      ((qBinom q (n - k + r - i) (t - i) * qBinom q (n - k + r - t) (k - t) : ℕ) : ℝ) := by
    exact_mod_cast htri
  simp only [Nat.cast_mul, qBinom_natCast] at hR
  exact (div_eq_div_iff (qBinom_pos (Nat.cast_nonneg q) (by omega)).ne'
    (qBinom_pos (Nat.cast_nonneg q) (by omega)).ne').mpr hR

private lemma qWilson_mu_exp_eq {k t i s u : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (_htk : t ≤ k)
    (hs : s ≤ t - i) (hu : u ≤ t - 1 - s) :
    ((t - (s + u)).choose 2 : ℤ) - ((k - 1) * (k - (s + u)) : ℤ) +
        (((k - (s + u)) * (k - i) + i.choose 2) : ℤ) + (((t - i - s) * u) : ℤ) =
      (u.choose 2 : ℤ) +
        (((t - s).choose 2 : ℤ) - ((k - s) * (i - 1) : ℤ) + (i.choose 2 : ℤ)) := by
  have h1 := two_mul_choose_two_int (t - (s + u))
  have h2 := two_mul_choose_two_int u
  have h3 := two_mul_choose_two_int (t - s)
  zify [show s + u ≤ t by omega, show s + u ≤ k by omega, show i ≤ k by omega,
    show s + u ≤ t - i + (t - 1 - s) by omega, show s ≤ t - i by omega,
    show s ≤ t by omega, show s ≤ k by omega, hi] at h1 h2 h3 ⊢; linarith

/-- Exact harmonic eigenvalue $\mu_i(q; n, k, t) = -1$ for `1 ≤ i ≤ t ≤ k`, `2 * k ≤ n`,
and `2 ≤ q`. -/
theorem qWilsonMu_eq_neg_one {q n k t i : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n) (hi : 1 ≤ i)
    (hit : i ≤ t) (htk : t ≤ k) : qWilsonMu q n k t i = -1 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [qWilsonMu_def]
  have hterm : ∀ r ∈ range t, qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
        (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ) =
      ((qBinom q (k - i) (t - i) : ℝ)⁻¹) * ((-1 : ℝ) ^ (t - 1 - r) *
        (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ)) *
        (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
        (qBinom q (n - k - i + r) (t - i) : ℝ)) := fun r hr ↦ by
    have hrk : r ≤ k := by have := mem_range.mp hr; omega
    have hrat := qBinom_ratio_eq_for_mu (r := r) hq h2k hit htk
    rw [show n - k + r - i = n - k - i + r by omega] at hrat ⊢
    have hexp_t : (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) +
          (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ) =
        ((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ) := by zify [hrk, show i ≤ k by omega]
    rw [qWilsonCoeff_def, ← zpow_natCast (q : ℝ) ((k - r) * (k - i) + i.choose 2)]
    have hmul_q := (zpow_add₀ hq0 (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ))
      (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ)).symm
    rw [hexp_t] at hmul_q
    rw [show (-1 : ℝ) ^ (t - 1 - r) * (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
        ((qBinom q (k - 1 - r) (t - 1 - r) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ)) *
        (q : ℝ) ^ (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ) * (qBinom q (k - i) r : ℝ) *
        (qBinom q (n - k - i + r) (k - i) : ℝ) =
      (-1 : ℝ) ^ (t - 1 - r) * ((q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
        (q : ℝ) ^ (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ)) * (qBinom q (k - 1 - r) (t - 1 - r) :
        ℝ) * (qBinom q (k - i) r : ℝ) * ((qBinom q (n - k - i + r) (k - i) : ℝ) /
        (qBinom q (n - k + r - t) (k - t) : ℝ)) by ring, hmul_q, hrat]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  have hvand : ∀ r ∈ range t, (qBinom q (n - k - i + r) (t - i) : ℝ) =
      ∑ s ∈ range (t - i + 1), (q : ℝ) ^ ((t - i - s) * (r - s)) *
        (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ) := fun r _ ↦
    qBinom_vandermonde (q : ℝ) (n - k - i) r (t - i)
  have h1 : ∀ r ∈ range t, (-1 : ℝ) ^ (t - 1 - r) *
        (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ)) * (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) *
        (qBinom q (k - i) r : ℝ) * (qBinom q (n - k - i + r) (t - i) : ℝ) =
      ∑ s ∈ range (t - i + 1), (-1 : ℝ) ^ (t - 1 - r) *
        (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ) + (((t - i - s) * (r - s) : ℕ) : ℤ)) *
        (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
        (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ) := fun r hr ↦ by
    rw [hvand r hr, mul_sum]; refine sum_congr rfl fun s _ ↦ ?_
    rw [← zpow_natCast (q : ℝ) ((t - i - s) * (r - s))]
    have hz := (zpow_add₀ hq0 (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
      (((k - r) * (k - i) + i.choose 2) : ℤ)) (((t - i - s) * (r - s) : ℕ) : ℤ)).symm
    rw [show (-1 : ℝ) ^ (t - 1 - r) * (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) *
        (qBinom q (k - i) r : ℝ) * ((q : ℝ) ^ (((t - i - s) * (r - s) : ℕ) : ℤ) *
        (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ)) =
      (-1 : ℝ) ^ (t - 1 - r) * ((q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * (q : ℝ) ^ (((t - i - s) * (r - s) : ℕ) : ℤ)) *
        (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
        (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ) by ring, hz]
  rw [sum_congr rfl h1, sum_comm]
  have hinner : ∀ s ∈ range (t - i + 1),
      ∑ r ∈ range t, (-1 : ℝ) ^ (t - 1 - r) *
          (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
            (((k - r) * (k - i) + i.choose 2) : ℤ) + (((t - i - s) * (r - s) : ℕ) : ℤ)) *
          (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
          (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ) =
        if s = t - i then (-1 : ℝ) ^ (i - 1) * (qBinom q (k - i) (t - i) : ℝ) else 0 := by
    intro s hs; have hsti : s ≤ t - i := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hbij :
        ∑ r ∈ range t, (-1 : ℝ) ^ (t - 1 - r) *
            (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
              (((k - r) * (k - i) + i.choose 2) : ℤ) + (((t - i - s) * (r - s) : ℕ) : ℤ)) *
            (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
            (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q r s : ℝ) =
          (qBinom q (n - k - i) (t - i - s) : ℝ) * (qBinom q (k - i) s : ℝ) *
            ((-1 : ℝ) ^ (t - 1 - s) * (q : ℝ) ^ (((t - s).choose 2 : ℤ) -
              ((k - s) * (i - 1) : ℤ) + (i.choose 2 : ℤ))) *
            ∑ u ∈ range (t - 1 - s + 1), (-1 : ℝ) ^ u * (q : ℝ) ^ (u.choose 2) *
              qBinom (q : ℝ) ((k - t) + (t - 1 - s) - u) ((t - 1 - s) - u) *
              qBinom (q : ℝ) (k - i - s) u := by
      rw [← sum_subset (fun r hr ↦ mem_range.mpr (mem_Ico.mp hr).2 : Ico s t ⊆ range t)
        (fun r hr hr' ↦ by
          rw [mem_range] at hr; rw [mem_Ico] at hr'
          rw [qBinom_eq_zero_of_lt _ (by omega : r < s), mul_zero]), mul_sum]
      refine sum_bij (fun r _ ↦ r - s) (fun r hr ↦ by rw [mem_Ico] at hr; rw [mem_range]; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [mem_Ico] at hr₁ hr₂; omega)
        (fun u hu ↦ ⟨u + s, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hu; omega⟩, by omega⟩)
        fun r hr ↦ ?_
      rw [mem_Ico] at hr; obtain ⟨u, hu⟩ : ∃ u, r = s + u := ⟨r - s, by omega⟩; subst hu
      rw [Nat.add_sub_cancel_left]
      have hmul_qb : (qBinom q (k - i) (s + u) : ℝ) * (qBinom q (s + u) s : ℝ) =
          (qBinom q (k - i) s : ℝ) * (qBinom q (k - i - s) u : ℝ) := by
        have hnat := qBinom_mul_qBinom_sub_right (q := q) (M := k - i) (r := s + u) (s := s) hq
          (by omega)
        rw [Nat.add_sub_cancel_left] at hnat
        have hR : ((qBinom q (k - i) (s + u) * qBinom q (s + u) s : ℕ) : ℝ) =
            ((qBinom q (k - i) s * qBinom q (k - i - s) u : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [← qBinom_natCast] using hR
      have hpow_neg : (-1 : ℝ) ^ (t - 1 - (s + u)) = (-1 : ℝ) ^ (t - 1 - s) * (-1 : ℝ) ^ u := by
        have h1' : (-1 : ℝ) ^ (t - 1 - s) = (-1 : ℝ) ^ (t - 1 - (s + u)) * (-1 : ℝ) ^ u := by
          rw [← pow_add]; congr 1; omega
        rw [h1', mul_assoc, ← pow_add, show u + u = 2 * u by omega, pow_mul, neg_one_sq, one_pow,
          mul_one]
      have hpow_q : (q : ℝ) ^ (((t - (s + u)).choose 2 : ℤ) - ((k - 1) * (k - ((s + u : ℕ) : ℤ))) +
            (((k - ((s + u : ℕ) : ℤ)) * (k - i) + i.choose 2) : ℤ) +
            (((t - i - s) * u : ℕ) : ℤ)) = (q : ℝ) ^ (u.choose 2) *
          (q : ℝ) ^ (((t - s).choose 2 : ℤ) - ((k - s) * (i - 1) : ℤ) + (i.choose 2 : ℤ)) := by
        have hexp := qWilson_mu_exp_eq hi hit htk hsti (by omega : u ≤ t - 1 - s)
        have hcast : (((t - i - s) * u : ℕ) : ℤ) = (((t - i - s) * u) : ℤ) := by
          zify [show s ≤ t - i by omega, hit]
        have hsu : ((s + u : ℕ) : ℤ) = (s : ℤ) + u := by push_cast; rfl
        rw [← hcast, ← hsu] at hexp; rw [hexp, zpow_add₀ hq0, zpow_natCast]
      rw [hpow_neg, hpow_q, show k - 1 - (s + u) = k - t + (t - 1 - s) - u by omega,
        show t - 1 - (s + u) = t - 1 - s - u by omega]
      linear_combination (qBinom q (n - k - i) (t - i - s) : ℝ) * (-1 : ℝ) ^ (t - 1 - s) *
        (-1 : ℝ) ^ u * (q : ℝ) ^ (u.choose 2) * (q : ℝ) ^ (((t - s).choose 2 : ℤ) -
        ((k - s) * (i - 1) : ℤ) + (i.choose 2 : ℤ)) *
        (qBinom q (k - t + (t - 1 - s) - u) (t - 1 - s - u) : ℝ) * hmul_qb
    rw [hbij, qAltVandermonde (q : ℝ) (k - t) (k - i - s) (t - 1 - s)]
    by_cases hsti_eq : s = t - i
    · subst hsti_eq; rw [show k - i - (t - i) = k - t by omega]
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, zero_add, qBinom_self, mul_one,
        qBinom_zero_right, one_mul, show t - 1 - (t - i) = i - 1 by omega,
        show t - (t - i) = i by omega, ← zpow_natCast (q : ℝ) ((k - t) * (i - 1))]
      have hti_z : ((t - i : ℕ) : ℤ) = (t : ℤ) - i := by zify [hit]
      have hexp0 : ((i.choose 2 : ℤ) - ((k - (t - i)) * (i - 1) : ℤ) + (i.choose 2 : ℤ)) +
          (((k - t) * (i - 1) : ℕ) : ℤ) = 0 := by
        have h2 := two_mul_choose_two_int i
        zify [hi, show t - i ≤ k by omega, htk] at h2 ⊢; linarith
      have h1_pow : (q : ℝ) ^ ((i.choose 2 : ℤ) - ((k : ℤ) - (t - i)) * (i - 1) +
            (i.choose 2 : ℤ)) * (q : ℝ) ^ (((k - t) * (i - 1) : ℕ) : ℤ) = 1 := by
        rw [← zpow_add₀ hq0, hexp0, zpow_zero]
      rw [hti_z]; linear_combination (qBinom q (k - i) (t - i) : ℝ) * (-1 : ℝ) ^ (i - 1) * h1_pow
    · simp only [show ¬ k - i - s ≤ k - t by omega, ↓reduceIte, hsti_eq]
      rw [qBinom_eq_zero_of_lt _ (by omega : k - i - s - (k - t) - 1 < t - 1 - s)]; ring
  rw [sum_congr rfl hinner, sum_ite_eq' (range (t - i + 1)) (t - i)]
  simp only [mem_range.mpr (Nat.lt_succ_self _), ↓reduceIte]
  have hpos : (0 : ℝ) < (qBinom q (k - i) (t - i) : ℝ) := qBinom_pos (Nat.cast_nonneg q) (by omega)
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1) = -1 := by
    rw [← pow_add, show i + (i - 1) = 2 * (i - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  linear_combination ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (i - 1)) * inv_mul_cancel₀ hpos.ne' + hsign

private lemma norm_sq_eq_sum_qWilsonMu_add_one {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k t : ℕ} (htk : t ≤ k)
    {g : Space F V k} {h : Fin (k + 1) → Space F V k}
    (hh : ∀ i : Fin (k + 1), h i ∈ harmonicSubspace F V k i.val) (hg : g = ∑ i : Fin (k + 1), h i)
    (hM0 : ⟪g, qWilsonOp F V k t g⟫ = 0) : ‖g‖ ^ 2 = ∑ i : Fin (k + 1),
    (qWilsonMu (Nat.card F) (Module.finrank F V) k t i.val + 1) * ‖h i‖ ^ 2 := by
  have hM : ⟪g, qWilsonOp F V k t g⟫ = ∑ i : Fin (k + 1),
      qWilsonMu (Nat.card F) (Module.finrank F V) k t i.val * ‖h i‖ ^ 2 := by
    conv_lhs => rw [hg]
    rw [map_sum, sum_inner]; refine sum_congr rfl fun i _ ↦ ?_; rw [inner_sum, sum_eq_single i]
    · rw [qWilsonOp_apply_of_mem_harmonicSubspace htk (hh i),
        inner_smul_right, real_inner_self_eq_norm_sq]
    · intro j _ hji
      rw [qWilsonOp_apply_of_mem_harmonicSubspace htk (hh j),
        inner_smul_right, harmonicSubspace_orthogonal (Nat.lt_succ_iff.mp i.isLt)
          (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hji.symm) (hh i) (hh j), mul_zero]
    · intro hi; exact absurd (mem_univ i) hi
  have h0 : 0 + ‖g‖ ^ 2 =
      ∑ i : Fin (k + 1), (qWilsonMu (Nat.card F) (Module.finrank F V) k t i.val +
      1) * ‖h i‖ ^ 2 := by
    rw [← hM0, hM, norm_sq_eq_sum_of_decomp hh hg, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Calibration of the principal eigenvalue `qWilsonMu (Nat.card F) (Module.finrank F V) k t 0 + 1`
via the indicator of a trivial `t`-star in `Grassmann.inclSubspace F V k t`. -/
theorem qWilsonMu_zero_add_one {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k t : ℕ} (h2k : 2 * k ≤ Module.finrank F V)
    (ht : 1 ≤ t) (htk : t ≤ k) :
    qWilsonMu (Nat.card F) (Module.finrank F V) k t 0 + 1 =
      (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) /
        (qBinom (Nat.card F) (Module.finrank F V - t) (k - t) : ℝ) := by
  classical
  have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  obtain ⟨T, -, hTdim⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V) (h := t)
    (by rw [finrank_top]; omega)
  let 𝒮 : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ T ≤ A}
  have h𝒮_dim : ∀ A ∈ 𝒮, Module.finrank F A = k := fun _ hA ↦ hA.1
  have h𝒮_int : Submodule.IsSIntersecting t 𝒮 := fun A₁ hA₁ A₂ hA₂ ↦
    hTdim ▸ Submodule.finrank_mono (le_inf hA₁.2 hA₂.2)
  let χ : Space F V k := indVec k 𝒮
  have hχ_mem : χ ∈ inclSubspace F V k t := by
    refine ⟨WithLp.toLp 2 fun S : Slice F V t ↦ if S.val = T then (1 : ℝ) else 0, ?_⟩
    ext A; rw [inclOp_apply, sum_eq_single ⟨T, hTdim⟩
      (fun S _ hST ↦ by simp [show S.val ≠ T from fun h ↦ hST (Subtype.ext h)])
      (fun h ↦ absurd (mem_univ _) h)]
    by_cases hTA : T ≤ A.val <;> simp [χ, 𝒮, A.property, hTA]
  obtain ⟨h', hh', hsum'⟩ := exists_decomp_inclSubspace htk hχ_mem
  let h : Fin (k + 1) → Space F V k := fun j ↦ if hj : j.val < t + 1 then h' ⟨j.val, hj⟩ else 0
  have hh : ∀ j : Fin (k + 1), h j ∈ harmonicSubspace F V k j.val := fun j ↦ by
    dsimp only [h]; split_ifs with hj
    · exact hh' ⟨j.val, hj⟩
    · exact Submodule.zero_mem _
  have hsum : χ = ∑ j : Fin (k + 1), h j := by
    rw [hsum', Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < t + 1 then h' ⟨i, hi⟩ else 0),
      ← sum_subset (range_mono (by omega : t + 1 ≤ k + 1)) (fun m hm hm' ↦ by
        simp only [mem_range] at hm hm'; simp [hm']),
      ← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < t + 1 then h' ⟨i, hi⟩ else 0)]
    exact sum_congr rfl fun j _ ↦ by simp [j.isLt]
  have hnorm_eq := norm_sq_eq_sum_qWilsonMu_add_one htk hh hsum
    (inner_qWilsonOp_indVec_eq_zero h𝒮_int)
  have htail0 : ∑ j ∈ (univ : Finset (Fin (k + 1))).erase 0,
      (qWilsonMu (Nat.card F) (Module.finrank F V) k t j.val + 1) * ‖h j‖ ^ 2 = 0 :=
    sum_eq_zero fun j hj ↦ by
      by_cases hjt : j.val ≤ t
      · rw [qWilsonMu_eq_neg_one hq2 h2k (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (mem_erase.mp hj).1))
          hjt htk]; ring
      · dsimp only [h]; split_ifs <;> [omega; simp]
  rw [← add_sum_erase univ _ (mem_univ (0 : Fin (k + 1))), htail0, add_zero, Fin.val_zero]
    at hnorm_eq
  have hcard_𝒮 : Nat.card 𝒮 = qBinom (Nat.card F) (Module.finrank F V - t) (k - t) := by
    have heq : 𝒮 ≃ {A : Submodule F V // T ≤ A ∧ A ≤ ⊤ ∧
        Module.finrank F A = Module.finrank F T + (k - t)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [𝒮, le_top, true_and, hTdim]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [Nat.card_congr heq, Submodule.natCard_le_and_le_and_finrank_eq (le_top : T ≤ ⊤) (k - t),
      finrank_top, hTdim]
  rw [indVec_norm_sq h𝒮_dim, norm_sq_harmonic_zero (by omega) hh hsum,
    indVec_sum h𝒮_dim, hcard_𝒮, qBinom_natCast] at hnorm_eq
  have hpos1 : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V - t) (k - t) : ℝ) :=
    qBinom_pos (Nat.cast_nonneg _) (by omega)
  have hpos2 : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) :=
    qBinom_pos (Nat.cast_nonneg _) (by omega)
  field_simp [hpos1.ne', hpos2.ne'] at hnorm_eq
  exact (eq_div_iff hpos1.ne').mpr (by linarith)

private lemma choose_two_ge_three_mul {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    3 + 3 * (r - 1) ≤ (r + d + 1).choose 2 := by
  have hle : (r + 2).choose 2 ≤ (r + d + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.choose_two_right]
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  rcases eq_or_lt_of_le hr with rfl | hr2
  · exact le_trans (by decide : 3 + 3 * (1 - 1) ≤ (1 + 2).choose 2) hle
  · have h1 : 2 * (3 + 3 * (r - 1)) ≤ 2 * (r + 2).choose 2 := by
      have hc := two_mul_choose_two_int (r + 2)
      rw [show ((r + 2 : ℕ) : ℤ) - 1 = (r : ℤ) + 1 by omega] at hc
      have hr2Z : (2 : ℤ) ≤ r := by exact_mod_cast hr2
      zify [hr] at hc ⊢; nlinarith
    omega

private lemma qWilsonMu_abs_term_le {q n k t i r : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (hti : t + 1 ≤ i) (hik : i ≤ k) (hr : r < t) (hrm : r ≤ k - i) {C₁ C₂ : ℝ}
    (hC₁ : (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) ≤ C₁ * (q : ℝ) ^ ((t - 1 - r) * (k - t)))
    (hC₂ : (qBinom q (k - i) r : ℝ) ≤ C₂ * (q : ℝ) ^ (r * (k - i - r)))
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂) :
    |qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
        (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ)| ≤
      C₁ * C₂ * (q : ℝ) ^ (-(((i - t) * (k - i) + (r + (i - t) + 1).choose 2 +
        (i - t) * (n - 2 * k) : ℕ) : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  have hpos_den : (0 : ℝ) < (qBinom q (n - k + r - t) (k - t) : ℝ) :=
    qBinom_pos (Nat.cast_nonneg q) (by omega)
  have hrat := qBinom_sub_div_qBinom_le_zpow (q := q) (A := n - k + r - t) (B := k - t)
    (d := i - t) hq (by omega) (by omega)
  rw [show n - k + r - t - (i - t) = n - k + r - i by omega,
    show k - t - (i - t) = k - i by omega,
    show n - k + r - t - (k - t) = n - 2 * k + r by omega] at hrat
  have habs : |qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
        (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ)| =
      (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ)) * (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) *
        (qBinom q (k - i) r : ℝ) *
        ((qBinom q (n - k + r - i) (k - i) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ)) := by
    rw [qWilsonCoeff_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (zpow_nonneg hqpos.le _),
      abs_of_nonneg (div_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _) hpos_den.le),
      abs_of_nonneg (pow_nonneg hqpos.le _), abs_of_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _),
      abs_of_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _),
      ← zpow_natCast (q : ℝ) ((k - r) * (k - i) + i.choose 2)]
    have hq_mul : (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
          (q : ℝ) ^ (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ) =
        (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
          (((k - r) * (k - i) + i.choose 2) : ℤ)) := by
      rw [← zpow_add₀ hq0]; congr 1; zify [show r ≤ k by omega, show i ≤ k by omega]
    have hre1 : (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
          ((qBinom q (k - 1 - r) (t - 1 - r) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ)) *
          (q : ℝ) ^ (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ) * (qBinom q (k - i) r : ℝ) *
          (qBinom q (n - k + r - i) (k - i) : ℝ) =
        ((q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ)) *
          (q : ℝ) ^ (((k - r) * (k - i) + i.choose 2 : ℕ) : ℤ)) *
          (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
          ((qBinom q (n - k + r - i) (k - i) : ℝ) /
            (qBinom q (n - k + r - t) (k - t) : ℝ)) := by ring
    rw [hre1, hq_mul]
  rw [habs]
  have hp1 : (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) ≤
      C₁ * C₂ * (q : ℝ) ^ (((t - 1 - r) * (k - t) + r * (k - i - r) : ℕ) : ℤ) := by
    rw [zpow_natCast, pow_add]
    have hmul := mul_le_mul hC₁ hC₂ (qBinom_nonneg (Nat.cast_nonneg q) _ _)
      (mul_nonneg hC₁_nn (pow_nonneg hqpos.le _))
    linarith [show (C₁ * (q : ℝ) ^ ((t - 1 - r) * (k - t))) * (C₂ * (q : ℝ) ^ (r * (k - i - r))) =
      C₁ * C₂ * ((q : ℝ) ^ ((t - 1 - r) * (k - t)) * (q : ℝ) ^ (r * (k - i - r))) by ring]
  have hprod_le : (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) * (qBinom q (k - i) r : ℝ) *
        ((qBinom q (n - k + r - i) (k - i) : ℝ) / (qBinom q (n - k + r - t) (k - t) : ℝ)) ≤
      C₁ * C₂ * (q : ℝ) ^ (((t - 1 - r) * (k - t) + r * (k - i - r) : ℕ) : ℤ) *
        (q : ℝ) ^ (-(((i - t) * (n - 2 * k + r) : ℕ) : ℤ)) :=
    mul_le_mul hp1 hrat (div_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _) hpos_den.le)
      (mul_nonneg (mul_nonneg hC₁_nn hC₂_nn) (zpow_nonneg hqpos.le _))
  have hexp : (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) +
        (((t - 1 - r) * (k - t) + r * (k - i - r) : ℕ) : ℤ) +
        (-(((i - t) * (n - 2 * k + r) : ℕ) : ℤ)) =
      -(((i - t) * (k - i) + (r + (i - t) + 1).choose 2 + (i - t) * (n - 2 * k) : ℕ) : ℤ) := by
    have hch1 := two_mul_choose_two_int (t - r); have hch2 := two_mul_choose_two_int i
    have hch3 := two_mul_choose_two_int (r + (i - t) + 1)
    zify [show r ≤ t by omega, show r ≤ k by omega, show i ≤ k by omega, show 1 ≤ k by omega,
      show 1 ≤ i by omega, show 1 ≤ t by omega, show r ≤ t - 1 by omega, show t ≤ i by omega,
      show t ≤ k by omega, hrm, h2k] at hch1 hch2 hch3 ⊢; linarith
  have hmul_q := mul_le_mul_of_nonneg_left hprod_le
    (zpow_nonneg hqpos.le (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
      (((k - r) * (k - i) + i.choose 2) : ℤ)))
  have hz : (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) *
      (q : ℝ) ^ (((t - 1 - r) * (k - t) + r * (k - i - r) : ℕ) : ℤ) *
      (q : ℝ) ^ (-(((i - t) * (n - 2 * k + r) : ℕ) : ℤ)) =
      (q : ℝ) ^ (-(((i - t) * (k - i) + (r + (i - t) + 1).choose 2 +
        (i - t) * (n - 2 * k) : ℕ) : ℤ)) := by rw [← zpow_add₀ hq0, ← zpow_add₀ hq0, hexp]
  have hre2 : (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * ((qBinom q (k - 1 - r) (t - 1 - r) : ℝ) *
        (qBinom q (k - i) r : ℝ) * ((qBinom q (n - k + r - i) (k - i) : ℝ) /
        (qBinom q (n - k + r - t) (k - t) : ℝ))) =
      (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) *
      (qBinom q (k - i) r : ℝ) * ((qBinom q (n - k + r - i) (k - i) : ℝ) /
      (qBinom q (n - k + r - t) (k - t) : ℝ)) := by ring
  have hre3 : (q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * (C₁ * C₂ * (q : ℝ) ^ (((t - 1 - r) * (k - t) +
        r * (k - i - r) : ℕ) : ℤ) * (q : ℝ) ^ (-(((i - t) * (n - 2 * k + r) : ℕ) : ℤ))) =
      C₁ * C₂ * ((q : ℝ) ^ (((t - r).choose 2 : ℤ) - ((k - 1) * (k - r) : ℤ) +
        (((k - r) * (k - i) + i.choose 2) : ℤ)) * (q : ℝ) ^ (((t - 1 - r) * (k - t) +
        r * (k - i - r) : ℕ) : ℤ) * (q : ℝ) ^ (-(((i - t) * (n - 2 * k + r) : ℕ) : ℤ))) := by ring
  rw [hre2, hre3, hz] at hmul_q; exact hmul_q

private lemma half_pow_le_zpow {q E₁ E₂ : ℕ} (hq : 2 ≤ q) (hE : E₁ ≤ E₂) :
    (q : ℝ) ^ (-(E₂ : ℤ)) ≤ (1 / 2 : ℝ) ^ E₁ := by
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hinv_le : (q : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hq2R
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact (pow_le_pow_left₀ (by positivity) hinv_le _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hE)

private lemma qWilsonMu_abs_term_half_le {q n k t i r E : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (hti : t + 1 ≤ i) (hik : i ≤ k) (hr : r < t) (hrm : r ≤ k - i) {C₁ C₂ : ℝ}
    (hC₁ : (qBinom q (k - 1 - r) (t - 1 - r) : ℝ) ≤ C₁ * (q : ℝ) ^ ((t - 1 - r) * (k - t)))
    (hC₂ : (qBinom q (k - i) r : ℝ) ≤ C₂ * (q : ℝ) ^ (r * (k - i - r)))
    (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hE : E ≤ (i - t) * (k - i) + (r + (i - t) + 1).choose 2 + (i - t) * (n - 2 * k)) :
    |qWilsonCoeff q n k t r * (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) *
        (qBinom q (k - i) r : ℝ) * (qBinom q (n - k + r - i) (k - i) : ℝ)| ≤
      C₁ * C₂ * (1 / 2 : ℝ) ^ E :=
  (qWilsonMu_abs_term_le hq h2k hti hik hr hrm hC₁ hC₂ hC₁_nn hC₂_nn).trans
    (mul_le_mul_of_nonneg_left (half_pow_le_zpow hq hE) (mul_nonneg hC₁_nn hC₂_nn))

/-- Strict spectral gap $|qWilsonMu q n k t i| < 1$ for `2 ≤ q`, `2 * k ≤ n`, `1 ≤ t`,
`t + 1 ≤ i`, and `i ≤ k`. -/
theorem abs_qWilsonMu_lt_one {q n k t i : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n) (ht : 1 ≤ t)
    (hti : t + 1 ≤ i) (hik : i ≤ k) : |qWilsonMu q n k t i| < 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [qWilsonMu_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
  set d := i - (t' + 1); set m := k - i; have hd1 : 1 ≤ d := by omega
  let T : ℕ → ℝ := fun r ↦ qWilsonCoeff q n k (t' + 1) r *
    (q : ℝ) ^ ((k - r) * (k - i) + i.choose 2) * (qBinom q (k - i) r : ℝ) *
    (qBinom q (n - k + r - i) (k - i) : ℝ)
  have hT_zero_gt : ∀ r, m < r → |T r| = 0 := fun r hmr ↦ by
    rw [abs_eq_zero]; dsimp only [T]; rw [qBinom_eq_zero_of_lt (q : ℝ) hmr, mul_zero, zero_mul]
  have hC₁_32 : ∀ r ≤ t', (qBinom q (k - 1 - r) (t' + 1 - 1 - r) : ℝ) ≤
      (32 / 9 : ℝ) * (q : ℝ) ^ ((t' + 1 - 1 - r) * (k - (t' + 1))) := fun r hr ↦ by
    have h := qBinom_le_pow_mul_thirtytwo_ninths hq (a := k - 1 - r) (b := t' + 1 - 1 - r)
      (by omega)
    rwa [show k - 1 - r - (t' + 1 - 1 - r) = k - (t' + 1) by omega] at h
  have hC₁_8 : k - (t' + 1) ≤ 2 → ∀ r ≤ t', (qBinom q (k - 1 - r) (t' + 1 - 1 - r) : ℝ) ≤
      (8 / 3 : ℝ) * (q : ℝ) ^ ((t' + 1 - 1 - r) * (k - (t' + 1))) := fun h2 r hr ↦ by
    have h := qBinom_le_pow_mul_eight_thirds hq (a := k - 1 - r) (b := t' + 1 - 1 - r) (by omega)
      (min_le_of_right_le (by omega))
    rwa [show k - 1 - r - (t' + 1 - 1 - r) = k - (t' + 1) by omega] at h
  by_cases hm0 : m = 0
  · rw [sum_range_succ', add_comm, sum_eq_zero fun x _ ↦ hT_zero_gt (x + 1) (by omega), add_zero]
    by_cases hd1_eq : d = 1
    · have hk_eq : k = t' + 2 := by omega
      have hi_eq : i = t' + 2 := by omega
      have hqb_lt : (qBinom q (k - 1 - 0) (t' + 1 - 1 - 0) : ℝ) < (q : ℝ) ^ (t' + 1) := by
        rw [Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel, hk_eq,
          show t' + 2 - 1 = t' + 1 by omega, ← qBinom_natCast,
          ← qBinom_symm q (Nat.le_succ t'), show t' + 1 - t' = 1 by omega]
        have hstep := qBinom_one_right_mul_sub_one q (t' + 1)
        have hnat : qBinom q (t' + 1) 1 < q ^ (t' + 1) := by
          have := Nat.le_mul_of_pos_right (qBinom q (t' + 1) 1) (by omega : 1 ≤ q - 1)
          have hpow1 : 1 ≤ q ^ (t' + 1) := Nat.one_le_pow _ q (by omega); rw [hstep] at this; omega
        exact_mod_cast hnat
      have hpow_t_pos : (0 : ℝ) < (q : ℝ) ^ t' := pow_pos hqpos _
      let C₁ : ℝ := (qBinom q (k - 1 - 0) (t' + 1 - 1 - 0) : ℝ) / (q : ℝ) ^ t'
      have hC₁_eq : (qBinom q (k - 1 - 0) (t' + 1 - 1 - 0) : ℝ) =
          C₁ * (q : ℝ) ^ ((t' + 1 - 1 - 0) * (k - (t' + 1))) := by
        rw [show (t' + 1 - 1 - 0) * (k - (t' + 1)) = t' by rw [hk_eq]; simp,
          div_mul_cancel₀ _ hpow_t_pos.ne']
      have hC₁_lt : C₁ < (q : ℝ) := by rw [div_lt_iff₀ hpow_t_pos, ← pow_succ']; exact hqb_lt
      have hbound := qWilsonMu_abs_term_le hq h2k hti hik ht (Nat.zero_le m) (C₁ := C₁) (C₂ := 1)
        hC₁_eq.le (by simp) (div_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _) hpow_t_pos.le)
        zero_le_one
      have hq_exp_le : (q : ℝ) ^ (-(((i - (t' + 1)) * (k - i) +
            (0 + (i - (t' + 1)) + 1).choose 2 + (i - (t' + 1)) * (n - 2 * k) : ℕ) : ℤ)) ≤
          (q : ℝ) ^ (-1 : ℤ) := by
        have hch2 : Nat.choose 2 2 = 1 := rfl
        have hge1 : 1 ≤ (i - (t' + 1)) * (k - i) + (0 + (i - (t' + 1)) + 1).choose 2 +
            (i - (t' + 1)) * (n - 2 * k) := by
          rw [hi_eq, hk_eq, show t' + 2 - (t' + 1) = 1 by omega, zero_add, hch2]; omega
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_one]
        exact inv_anti₀ hqpos (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega))
      calc |T 0| ≤ C₁ * 1 * _ := hbound
        _ ≤ C₁ * (q : ℝ) ^ (-1 : ℤ) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hq_exp_le
              (div_nonneg (qBinom_nonneg (Nat.cast_nonneg q) _ _) hpow_t_pos.le)
        _ < (q : ℝ) * (q : ℝ) ^ (-1 : ℤ) := mul_lt_mul_of_pos_right hC₁_lt (zpow_pos hqpos _)
        _ = 1 := by rw [zpow_neg, zpow_one, mul_inv_cancel₀ hqpos.ne']
    · have hch_ge : 3 ≤ (0 + (i - (t' + 1)) + 1).choose 2 := by
        simpa [show 1 + (d - 1) + 1 = 0 + (i - (t' + 1)) + 1 by omega] using
          choose_two_ge_three_mul (r := 1) (d := d - 1) le_rfl (by omega)
      have hb := qWilsonMu_abs_term_half_le (E := 3) hq h2k hti hik ht (Nat.zero_le m)
        (C₁ := 32 / 9) (C₂ := 1) (hC₁_32 0 (Nat.zero_le t')) (by simp) (by norm_num) zero_le_one
        (by omega)
      linarith
  · by_cases hd1m1 : d = 1 ∧ m = 1
    · rcases hd1m1 with ⟨hd1_eq, hm1_eq⟩; have hch2 : Nat.choose 2 2 = 1 := rfl
      have hE0 : 2 ≤ (i - (t' + 1)) * (k - i) + (0 + (i - (t' + 1)) + 1).choose 2 +
          (i - (t' + 1)) * (n - 2 * k) := by
        rw [show i - (t' + 1) = 1 by omega, show k - i = 1 by omega, zero_add, hch2]; omega
      have hT0 := qWilsonMu_abs_term_half_le (E := 2) hq h2k hti hik ht (Nat.zero_le m)
        (C₁ := 8 / 3) (C₂ := 1) (hC₁_8 (by omega) 0 (Nat.zero_le t')) (by simp) (by norm_num)
        zero_le_one hE0
      cases t' with
      | zero => rw [sum_range_one]; change |T 0| < 1; linarith
      | succ t'' =>
        rw [sum_range_succ', sum_range_succ', sum_eq_zero fun x _ ↦ hT_zero_gt (x + 2) (by omega)]
        have hch3 : Nat.choose 3 2 = 3 := rfl
        have hE1 : 4 ≤ (i - (t'' + 1 + 1)) * (k - i) + (1 + (i - (t'' + 1 + 1)) + 1).choose 2 +
            (i - (t'' + 1 + 1)) * (n - 2 * k) := by
          rw [show i - (t'' + 1 + 1) = 1 by omega, show k - i = 1 by omega, hch3]; omega
        have hT1 := qWilsonMu_abs_term_half_le (E := 4) hq h2k hti hik (by omega : 1 < t'' + 1 + 1)
          (by omega : 1 ≤ m) (C₁ := 8 / 3) (C₂ := 1) (hC₁_8 (by omega) 1 (by omega))
          (by rw [show k - i = 1 by omega, qBinom_self]; simp) (by norm_num) zero_le_one hE1
        change |T 0| ≤ _ at hT0; change |T 1| ≤ _ at hT1; linarith
    · have hm1 : 1 ≤ m := by omega
      have hdm_prod : 2 ≤ (i - (t' + 1)) * (k - i) := by
        rcases eq_or_lt_of_le hd1 with hd_eq | hd2
        · have : 2 ≤ m := by omega
          change 2 ≤ d * m; rw [← hd_eq]; nlinarith
        · change 2 ≤ d * m; nlinarith
      have hch_ge : 3 ≤ (i - (t' + 1)) * (k - i) + (0 + (i - (t' + 1)) + 1).choose 2 := by
        rcases eq_or_lt_of_le hd1 with hd_eq | hd2
        · have hch2 : Nat.choose 2 2 = 1 := rfl
          rw [show i - (t' + 1) = 1 by omega, zero_add, hch2]; omega
        · have hc := choose_two_ge_three_mul (r := 1) (d := d - 1) le_rfl (by omega)
          rw [show 1 + (d - 1) + 1 = 0 + (i - (t' + 1)) + 1 by omega] at hc; omega
      have hT0 := qWilsonMu_abs_term_half_le (E := 3) hq h2k hti hik ht (Nat.zero_le m)
        (C₁ := 32 / 9) (C₂ := 1) (hC₁_32 0 (Nat.zero_le t')) (by simp) (by norm_num) zero_le_one
        (by omega)
      have hsum_le : ∑ r ∈ range (t' + 1), |T r| ≤
          4 / 9 + ((32 / 9 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 5) * ∑ j ∈ range t', (1 / 8 : ℝ) ^ j := by
        rw [sum_range_succ', add_comm, mul_sum]
        refine add_le_add (hT0.trans_eq (by norm_num)) (sum_le_sum fun j hj ↦ ?_)
        have hj_le : j + 1 ≤ t' := Nat.succ_le_of_lt (mem_range.mp hj)
        by_cases hjm : j + 1 ≤ m
        · have hch := choose_two_ge_three_mul (r := j + 1) (d := d) (by omega) hd1
          rw [Nat.add_sub_cancel] at hch
          have hE : 5 + 3 * j ≤ (i - (t' + 1)) * (k - i) +
              (j + 1 + (i - (t' + 1)) + 1).choose 2 + (i - (t' + 1)) * (n - 2 * k) := by
            dsimp only [d] at hch; omega
          have hbj := qWilsonMu_abs_term_half_le (E := 5 + 3 * j) hq h2k hti hik
            (Nat.succ_lt_succ (mem_range.mp hj)) hjm (C₁ := 32 / 9) (C₂ := 32 / 9)
            (hC₁_32 (j + 1) hj_le) (qBinom_le_pow_mul_thirtytwo_ninths hq (a := k - i) (b := j + 1)
            hjm) (by norm_num) (by norm_num) (by convert hE using 2)
          refine hbj.trans_eq ?_
          rw [pow_add, pow_mul, show ((1 / 2 : ℝ) ^ 3) ^ j = (1 / 8 : ℝ) ^ j by norm_num]; ring
        · rw [hT_zero_gt (j + 1) (by omega)]; positivity
      have hgeom_sum : ∑ j ∈ range t', (1 / 8 : ℝ) ^ j < 8 / 7 := by
        have hg := geom_sum_mul (1 / 8 : ℝ) t'
        have hp : (0 : ℝ) < (1 / 8 : ℝ) ^ t' := by positivity
        linarith
      have hgeom := mul_lt_mul_of_pos_left hgeom_sum
        (by norm_num : (0 : ℝ) < (32 / 9 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 5)
      linarith

/-- Nonnegativity of `qWilsonMu q n k t i + 1` (`-1 ≤ qWilsonMu q n k t i`) for `2 ≤ q`,
`2 * k ≤ n`, `1 ≤ t`, `t + 1 ≤ i ≤ k`. -/
theorem neg_one_le_qWilsonMu {q n k t i : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n) (ht : 1 ≤ t)
    (hti : t + 1 ≤ i) (hik : i ≤ k) : -1 ≤ qWilsonMu q n k t i :=
  (neg_le_neg (abs_qWilsonMu_lt_one hq h2k ht hti hik).le).trans (neg_abs_le _)

end QWilsonSpectrum

end Grassmann

/-! ### 4. Main Frankl–Wilson Theorems & Concrete Witnesses -/

namespace Submodule

open Finset
open scoped RealInnerProductSpace

private lemma qWilsonMu_add_one_nonneg {q n k t i : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (ht : 1 ≤ t) (htk : t ≤ k) (hi0 : i ≠ 0) (hik : i ≤ k) :
    0 ≤ Grassmann.qWilsonMu q n k t i + 1 := by
  by_cases hit : i ≤ t
  · rw [Grassmann.qWilsonMu_eq_neg_one hq h2k (Nat.pos_of_ne_zero hi0) hit htk]; linarith
  · linarith [Grassmann.neg_one_le_qWilsonMu hq h2k ht (by omega : t + 1 ≤ i) hik]

private lemma natCard_family_le_qBinom {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ} {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) :
    Nat.card 𝒞 ≤ qBinom (Nat.card F) (Module.finrank F V) k := by
  have hFinV : Finite V := Module.finite_of_finite F
  have hFintC : Fintype ↥𝒞 := Fintype.ofFinite ↥𝒞
  rw [Nat.card_eq_fintype_card, ← Grassmann.card_slice F V k]
  exact Fintype.card_le_of_injective
    (fun x : ↥𝒞 ↦ (⟨x.val, h𝒞 x.val x.property⟩ : Grassmann.Slice F V k))
    (fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : Grassmann.Slice F V k → Submodule F V) h))

/-- **Frankl–Wilson (1986) $s$-Intersecting Erdős–Ko–Rado Theorem for Vector Spaces**
($2k \le \dim_F V$): over any finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\, F$,
if $1 \le s \le k$, $2k \le \dim_F V$, and $\mathcal{C}$ is an $s$-intersecting family of
$k$-dimensional subspaces of $V$, then $|\mathcal{C}| \le \binom{\dim_F V - s}{k - s}_q$. -/
theorem natCard_le_qBinom_of_isSIntersecting {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k s : ℕ} (hs : 1 ≤ s)
    (hsk : s ≤ k) (h2k : 2 * k ≤ Module.finrank F V) {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) (hInt : IsSIntersecting s 𝒞) :
    Nat.card 𝒞 ≤ qBinom (Nat.card F) (Module.finrank F V - s) (k - s) := by
  rcases eq_or_ne (Nat.card 𝒞) 0 with hC0 | hC_ne
  · rw [hC0]; exact Nat.zero_le _
  · have hq2 : 2 ≤ Nat.card F := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
    set g : Grassmann.Space F V k := Grassmann.indVec k 𝒞
    obtain ⟨h, hh, hg_eq, _⟩ := Grassmann.exists_decomp_space k g
    have hsum_all := Grassmann.norm_sq_eq_sum_qWilsonMu_add_one hsk hh hg_eq
      (Grassmann.inner_qWilsonOp_indVec_eq_zero hInt)
    have htail_nn : 0 ≤ ∑ i ∈ (univ : Finset (Fin (k + 1))).erase 0,
        (Grassmann.qWilsonMu (Nat.card F) (Module.finrank F V) k s i.val + 1) * ‖h i‖ ^ 2 :=
      sum_nonneg fun i hi ↦ mul_nonneg (qWilsonMu_add_one_nonneg hq2 h2k hs hsk
        (Fin.val_ne_of_ne (mem_erase.mp hi).1) (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)
    rw [← add_sum_erase univ _ (mem_univ (0 : Fin (k + 1))), Fin.val_zero] at hsum_all
    have h0_le : (Grassmann.qWilsonMu (Nat.card F) (Module.finrank F V) k s 0 + 1) * ‖h 0‖ ^ 2 ≤
        ‖g‖ ^ 2 := by linarith
    rw [Grassmann.qWilsonMu_zero_add_one h2k hs hsk,
      Grassmann.norm_sq_harmonic_zero (by omega) hh hg_eq, Grassmann.indVec_sum h𝒞,
      Grassmann.indVec_norm_sq h𝒞] at h0_le
    have hpos1 : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V - s) (k - s) : ℝ) :=
      qBinom_pos (Nat.cast_nonneg _) (by omega)
    have hpos2 : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) :=
      qBinom_pos (Nat.cast_nonneg _) (by omega)
    have hCpos : (0 : ℝ) < (Nat.card 𝒞 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hC_ne
    field_simp [hpos1.ne', hpos2.ne'] at h0_le
    have hreal : (Nat.card 𝒞 : ℝ) ≤ (qBinom (Nat.card F) (Module.finrank F V - s) (k - s) : ℝ) :=
      by nlinarith
    rw [← qBinom_natCast] at hreal; exact_mod_cast hreal

/-- **Full Frankl–Wilson (1986) $s$-Intersecting Erdős–Ko–Rado Theorem for Vector Spaces**:
over any finite field $F$ of cardinality $q = \mathrm{Nat.card}\, F$, if $2k - s \le \dim_F V$ and
$\mathcal{C}$ is an $s$-intersecting family of $k$-dimensional subspaces of $V$, then
$|\mathcal{C}| \le \max\bigl(\binom{\dim_F V - s}{k - s}_q,\; \binom{2k - s}{k - s}_q\bigr)$. -/
theorem natCard_le_max_qBinom_of_isSIntersecting {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k s : ℕ}
    (hn : 2 * k - s ≤ Module.finrank F V) {𝒞 : Set (Submodule F V)}
    (h𝒞 : ∀ A ∈ 𝒞, Module.finrank F A = k) (hInt : IsSIntersecting s 𝒞) :
    Nat.card 𝒞 ≤ max (qBinom (Nat.card F) (Module.finrank F V - s) (k - s))
      (qBinom (Nat.card F) (2 * k - s) (k - s)) := by
  rcases Set.eq_empty_or_nonempty 𝒞 with rfl | ⟨A₀, hA₀⟩
  · simp
  · have hkV : k ≤ Module.finrank F V := (h𝒞 A₀ hA₀) ▸ Submodule.finrank_le A₀
    have hsk : s ≤ k := by have h0 := hInt A₀ hA₀ A₀ hA₀; rwa [inf_idem, h𝒞 A₀ hA₀] at h0
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [Nat.sub_zero]; exact (natCard_family_le_qBinom h𝒞).trans (le_max_left _ _)
    · rcases le_or_gt (2 * k) (Module.finrank F V) with h2k | hgt
      · exact (natCard_le_qBinom_of_isSIntersecting hs hsk h2k h𝒞 hInt).trans (le_max_left _ _)
      · rcases eq_or_lt_of_le hn with heq | hlt
        · have hle := natCard_family_le_qBinom h𝒞
          rw [← heq, ← qBinom_symm (Nat.card F) (by omega : k ≤ 2 * k - s),
            show 2 * k - s - k = k - s by omega] at hle
          exact hle.trans (le_max_right _ _)
        · let 𝒞' : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' 𝒞
          have hVdual : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
            _root_.Subspace.dual_finrank_eq
          have h𝒞' : ∀ A' ∈ 𝒞', Module.finrank F A' = Module.finrank F V - k := by
            rintro _ ⟨A, hA, rfl⟩
            have := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq A; have := h𝒞 A hA; omega
          have hcard := natCard_le_qBinom_of_isSIntersecting (F := F) (V := Module.Dual F V)
            (k := Module.finrank F V - k) (s := Module.finrank F V + s - 2 * k) (by omega)
            (by omega) (by rw [hVdual]; omega) h𝒞' (hInt.dualAnnihilator h𝒞)
          rw [Nat.card_image_of_injective (fun (_ _ : Submodule F V) h ↦
              _root_.Subspace.dualAnnihilator_inj.mp h), hVdual,
            show Module.finrank F V - (Module.finrank F V + s - 2 * k) = 2 * k - s by omega,
            show Module.finrank F V - k - (Module.finrank F V + s - 2 * k) = k - s by omega]
            at hcard
          exact hcard.trans (le_max_right _ _)

section FinSixZModTwoWitnesses
private abbrev V₂₆ := Fin 6 → ZMod 2

private def stdVec₂₆ (i : Fin 6) : V₂₆ := Pi.single i 1

private def coordLine₂₆ (i : Fin 6) : Submodule (ZMod 2) V₂₆ := ZMod 2 ∙ stdVec₂₆ i

private def coordPlane₂₆ (i j : Fin 6) : Submodule (ZMod 2) V₂₆ := coordLine₂₆ i ⊔ coordLine₂₆ j

private def coordThree₂₆ (i j k : Fin 6) : Submodule (ZMod 2) V₂₆ :=
  coordPlane₂₆ i j ⊔ coordLine₂₆ k

private lemma finrank_coordLine₂₆ (i : Fin 6) : Module.finrank (ZMod 2) (coordLine₂₆ i) = 1 :=
  finrank_span_singleton (fun h ↦ by simpa [stdVec₂₆] using congr_fun h i)

private lemma finrank_coordPlane₂₆ {i j : Fin 6} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlane₂₆ i j) = 2 := by
  have hnot : stdVec₂₆ j ∉ coordLine₂₆ i := fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    simpa [stdVec₂₆, Pi.single_eq_of_ne hij.symm] using congr_fun hc j
  exact (Submodule.finrank_sup_span_singleton hnot).trans (by rw [finrank_coordLine₂₆ i])

private lemma mem_coordThree₂₆_eq_zero {i j k : Fin 6} {x : V₂₆} (hx : x ∈ coordThree₂₆ i j k)
    {l : Fin 6} (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) : x l = 0 := by
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  simp [stdVec₂₆, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk]

private lemma finrank_coordThree₂₆ {i j k : Fin 6} (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j) :
    Module.finrank (ZMod 2) (coordThree₂₆ i j k) = 3 := by
  have hnot : stdVec₂₆ k ∉ coordPlane₂₆ i j := fun hmem ↦ by
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hk := congr_fun huw k
    simp [stdVec₂₆, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk] at hk
  exact (Submodule.finrank_sup_span_singleton hnot).trans (by rw [finrank_coordPlane₂₆ hij])

private lemma isSIntersecting_two_inside_four {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (W : Submodule (ZMod 2) V)
    (hW : Module.finrank (ZMod 2) W = 4) :
    IsSIntersecting 2 {A : Submodule (ZMod 2) V | A ≤ W ∧ Module.finrank (ZMod 2) A = 3} := by
  intro A₁ hA₁ A₂ hA₂; have := hA₁.2; have := hA₂.2
  have := Submodule.finrank_mono (sup_le hA₁.1 hA₂.1)
  have := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂; omega

private lemma finrank_ker_surj {n m : ℕ} (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hsurj : Function.Surjective L) : Module.finrank (ZMod 2) (LinearMap.ker L) = n - m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrn; omega

private lemma qBinom_two_four_one : qBinom 2 4 1 = 15 := by decide

/-- Positive sharpness witness on `Fin 6 → ZMod 2` ($n = 6, k = 3, s = 2$): the $2$-star of all
$3$-subspaces containing a fixed $2$-plane is $2$-intersecting and attains exact cardinality
$15 = \binom{4}{1}_2$. -/
theorem exists_isSIntersecting_two_star_attained_fin_six_zmod_two :
    ∃ 𝒞 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Nontrivial (Fin 6 → ZMod 2) ∧ (∀ A ∈ 𝒞, Module.finrank (ZMod 2) A = 3) ∧
      IsSIntersecting 2 𝒞 ∧
      Nat.card 𝒞 = qBinom (Nat.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 6 → ZMod 2) - 2) (3 - 2) ∧
      Nat.card 𝒞 = 15 := by
  let P := coordPlane₂₆ 0 1
  have hP : Module.finrank (ZMod 2) P = 2 := finrank_coordPlane₂₆ (by decide)
  let 𝒞 : Set (Submodule (ZMod 2) V₂₆) :=
    {A | P ≤ A ∧ A ≤ ⊤ ∧ Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) P + 1}
  have hcard : Nat.card 𝒞 = 15 := (natCard_le_and_le_and_finrank_eq (le_top : P ≤ ⊤) 1).trans (by
    rw [finrank_top, Module.finrank_fin_fun, hP, Nat.card_zmod]; exact qBinom_two_four_one)
  refine ⟨𝒞, inferInstance, fun A hA ↦ hA.2.2.trans (by rw [hP]),
    fun A₁ hA₁ A₂ hA₂ ↦ hP.symm.trans_le (Submodule.finrank_mono (le_inf hA₁.1 hA₂.1)),
    by rw [hcard, Nat.card_zmod, Module.finrank_fin_fun]; exact qBinom_two_four_one.symm, hcard⟩

/-- Positive dual sharpness witness on `Fin 6 → ZMod 2` ($n = 6, k = 3, s = 2$): the $4$-space
family of all $3$-subspaces inside a fixed $4$-subspace is $2$-intersecting and attains exact
cardinality $15 = \binom{4}{1}_2$. -/
theorem exists_isSIntersecting_two_subspace_attained_fin_six_zmod_two :
    ∃ 𝒞 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Nontrivial (Fin 6 → ZMod 2) ∧ (∀ A ∈ 𝒞, Module.finrank (ZMod 2) A = 3) ∧
      IsSIntersecting 2 𝒞 ∧
      Nat.card 𝒞 = qBinom (Nat.card (ZMod 2)) (2 * 3 - 2) (3 - 2) ∧
      Nat.card 𝒞 = 15 := by
  let L : V₂₆ →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x i ↦ if i = 0 then x 4 else x 5
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hW : Module.finrank (ZMod 2) (LinearMap.ker L) = 4 := finrank_ker_surj L
    fun y ↦ ⟨fun j ↦ if j = 4 then y 0 else y 1, by ext i; fin_cases i <;> simp [L]⟩
  let 𝒞 : Set (Submodule (ZMod 2) V₂₆) := {A | A ≤ LinearMap.ker L ∧ Module.finrank (ZMod 2) A = 3}
  have hcard : Nat.card 𝒞 = 15 := (natCard_le_and_finrank_eq (LinearMap.ker L) 3).trans (by
    rw [Nat.card_zmod, hW, ← qBinom_symm (2 : ℕ) (by decide : 3 ≤ 4)]; exact qBinom_two_four_one)
  exact ⟨𝒞, inferInstance, fun A hA ↦ hA.2, isSIntersecting_two_inside_four (LinearMap.ker L) hW,
    by rw [hcard, Nat.card_zmod]; exact qBinom_two_four_one.symm, hcard⟩

/-- Negative witness on `Fin 6 → ZMod 2`: two explicit $3$-dimensional subspaces intersecting in
dimension $1$, hence not $2$-intersecting. -/
theorem exists_not_isSIntersecting_two_fin_six_zmod_two :
    ∃ A₁ A₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      Nontrivial (Fin 6 → ZMod 2) ∧ Module.finrank (ZMod 2) A₁ = 3 ∧
      Module.finrank (ZMod 2) A₂ = 3 ∧ Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂) = 1 ∧
      ¬ IsSIntersecting 2 ({A₁, A₂} : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))) := by
  let A₁ := coordThree₂₆ 0 1 2; let A₂ := coordThree₂₆ 0 3 4
  have hinf : A₁ ⊓ A₂ = coordLine₂₆ 0 := by
    refine le_antisymm ?_ (le_inf (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left))
    rintro x ⟨hx1, hx2⟩
    have hx_eq : x = x 0 • stdVec₂₆ 0 := by
      have hzero : ∀ l : Fin 6, l ≠ 0 → x l = 0 := fun l hl ↦ by
        fin_cases l
        · exact absurd rfl hl
        · exact mem_coordThree₂₆_eq_zero hx2 (by decide) (by decide) (by decide)
        · exact mem_coordThree₂₆_eq_zero hx2 (by decide) (by decide) (by decide)
        · exact mem_coordThree₂₆_eq_zero hx1 (by decide) (by decide) (by decide)
        · exact mem_coordThree₂₆_eq_zero hx1 (by decide) (by decide) (by decide)
        · exact mem_coordThree₂₆_eq_zero hx1 (by decide) (by decide) (by decide)
      ext m; rw [Pi.smul_apply, smul_eq_mul, stdVec₂₆]
      by_cases hm : m = 0
      · subst hm; simp
      · rw [Pi.single_eq_of_ne hm, mul_zero]; exact hzero m hm
    rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hdim_inf : Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂) = 1 := by rw [hinf, finrank_coordLine₂₆ 0]
  refine ⟨A₁, A₂, inferInstance, finrank_coordThree₂₆ (by decide) (by decide) (by decide),
    finrank_coordThree₂₆ (by decide) (by decide) (by decide), hdim_inf, fun hInt ↦ ?_⟩
  have hle := hInt A₁ (by simp) A₂ (by simp); rw [hdim_inf] at hle; omega

/-- Threshold-separation witness on `Fin 5 → ZMod 2` ($n = 5 < 2k = 6, s = 2$): the $4$-space
family of $3$-subspaces inside a fixed $4$-subspace is $2$-intersecting and attains
$15 = \binom{4}{1}_2 > 7 = \binom{3}{1}_2$, demonstrating necessity of the second branch of `max`
in `Submodule.natCard_le_max_qBinom_of_isSIntersecting`. -/
theorem exists_isSIntersecting_two_gt_star_fin_five_zmod_two :
    ∃ 𝒞 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)),
      Nontrivial (Fin 5 → ZMod 2) ∧ (∀ A ∈ 𝒞, Module.finrank (ZMod 2) A = 3) ∧
      IsSIntersecting 2 𝒞 ∧ qBinom (Nat.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin 5 → ZMod 2) - 2) (3 - 2) < Nat.card 𝒞 ∧
      Nat.card 𝒞 = qBinom (Nat.card (ZMod 2)) (2 * 3 - 2) (3 - 2) ∧ Nat.card 𝒞 = 15 := by
  let L : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x _ ↦ x 4, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hW : Module.finrank (ZMod 2) (LinearMap.ker L) = 4 :=
    finrank_ker_surj L fun y ↦ ⟨fun j ↦ if j = 4 then y 0 else 0, by ext i; fin_cases i; simp [L]⟩
  let 𝒞 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    {A | A ≤ LinearMap.ker L ∧ Module.finrank (ZMod 2) A = 3}
  have hcard : Nat.card 𝒞 = 15 := (natCard_le_and_finrank_eq (LinearMap.ker L) 3).trans (by
    rw [Nat.card_zmod, hW, ← qBinom_symm (2 : ℕ) (by decide : 3 ≤ 4)]; exact qBinom_two_four_one)
  have hq31 : qBinom 2 3 1 = 7 := by decide
  exact ⟨𝒞, inferInstance, fun A hA ↦ hA.2, isSIntersecting_two_inside_four (LinearMap.ker L) hW,
    by rw [hcard, Nat.card_zmod, Module.finrank_fin_fun, hq31]; omega,
    by rw [hcard, Nat.card_zmod]; exact qBinom_two_four_one.symm, hcard⟩

end FinSixZModTwoWitnesses
end Submodule
end
