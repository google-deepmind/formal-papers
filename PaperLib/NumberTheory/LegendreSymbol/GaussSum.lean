module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic

import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values

/-!
# Primitive-Root Square Sums, Quadratic Gauss Sums, and Cohen's Discriminant Gauss Sum Theorem

This module establishes Gauss's product evaluations for $\sum_{x=0}^{2r} \zeta^{x^2}$ at primitive
$(2r+1)$-th roots of unity over arbitrary fields, defines the quadratic Gauss sum
`ZMod.quadGaussSum` and proves Gauss's exact sign determination modulo odd integers, evaluates
Legendre, odd-squarefree Jacobi, and dyadic (`ZMod.χ₄`, `ZMod.χ₈`, `ZMod.χ₈'`) character Gauss
sums, classifies fundamental discriminants into the four signed odd-squarefree forms via
`TauCeti.Multiquadratic.oddPrimeDiscriminant`, and proves Cohen's exact Gauss sum theorem
$\tau(\chi_D) = D^{1/2}$ (together with its general shift formula) for `TauCeti.kroneckerChar` and
`TauCeti.kroneckerSym`.

## Main declarations

* `IsPrimitiveRoot.sum_pow_sq_eq_prod_odd`, `IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc`: product
  evaluations of $\sum_{x=0}^{2r} \zeta^{x^2}$ at a primitive $(2r+1)$-th root of unity $\zeta$ in
  any field.
* `ZMod.quadGaussSum`, `ZMod.quadGaussSum_def`, `ZMod.quadGaussSum_eq_sum_stdAddChar`,
  `ZMod.conj_mul_quadGaussSum_of_odd`: quadratic Gauss sum $G(a, m)$ and its norm-square law for
  odd moduli.
* `ZMod.quadGaussSum_one_of_odd_eq_I_pow`, `ZMod.quadGaussSum_one_of_odd`,
  `ZMod.quadGaussSum_one_of_odd_eq_oddPrimeDiscriminant_cpow`: Gauss's exact sign determination for
  $G(1, m)$ at odd $m$.
* `ZMod.crtCrossMap`, `ZMod.crtCrossMap_def`, `ZMod.castHom_fst_crtCrossMap`,
  `ZMod.castHom_snd_crtCrossMap`, `ZMod.bijective_crtCrossMap`, `ZMod.stdAddChar_crtCrossMap`:
  CRT cross-product bijection `ZMod m₁ × ZMod m₂ → ZMod (m₁ * m₂)` and multiplicativity of
  `ZMod.stdAddChar`.
* `ZMod.sum_legendreSym_mul_stdAddChar_prime`, `ZMod.quadGaussSum_prime`,
  `ZMod.sum_legendreSym_mul_stdAddChar_prime_eq`, `ZMod.gaussSum_quadraticChar_stdAddChar`,
  `ZMod.sum_jacobiSym_mul_stdAddChar_of_squarefree`: exact Gauss sum evaluations for Legendre
  characters at odd primes and Jacobi symbols at odd squarefree moduli.
* `ZMod.sum_χ₄_mul_stdAddChar`, `ZMod.sum_χ₈_mul_stdAddChar`, `ZMod.sum_χ₈'_mul_stdAddChar`:
  explicit Gauss sums of the primitive dyadic quadratic characters modulo $4$ and $8$.
* `Int.IsFundamentalDiscr.exists_odd_squarefree_cases`, `Int.IsFundamentalDiscr.modEq_four`:
  four-branch classification of fundamental discriminants via `oddPrimeDiscriminant` and congruence
  modulo $4$.
* `TauCeti.sum_kroneckerSym_mul_stdAddChar_of_isFundamentalDiscr`,
  `TauCeti.gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr`,
  `TauCeti.sum_kroneckerSym_mul_stdAddChar_mul_of_isFundamentalDiscr`: Cohen's exact evaluation
  $(D : \mathbb{C})^{1/2}$ of the Kronecker Gauss sum of a fundamental discriminant $D$ and its
  general shift formula for all $a : \mathbb{Z}$.
-/

public section

section PrimitiveRootSquareSum

open Finset

private def qBinomAux {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinomAux q n (k + 1) + qBinomAux q n k

private lemma qBinomAux_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qBinomAux q n 0 = 1 := by cases n <;> rfl

private lemma qBinomAux_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : n < k) :
    qBinomAux q n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [qBinomAux, ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qBinomAux_mul_one_sub_pow {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (n - k)) * qBinomAux q n k = (1 - q ^ (k + 1)) * qBinomAux q n (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qBinomAux]
  | succ n ih =>
    cases k with
    | zero =>
      have ih0 := ih 0
      simp only [Nat.sub_zero, qBinomAux_zero_right, mul_one, zero_add] at ih0
      simp only [Nat.sub_zero, qBinomAux, qBinomAux_zero_right, mul_one, pow_succ', zero_add]
      linear_combination q * ih0
    | succ k =>
      rw [Nat.succ_sub_succ]
      rcases lt_or_ge n (k + 1) with hlt | hge
      · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, sub_self, zero_mul,
          qBinomAux_eq_zero_of_lt q (by omega : n + 1 < k + 2), mul_zero]
      · have ih1 := ih k
        have ih2 := ih (k + 1)
        simp only [qBinomAux]
        rw [show n - k = n - (k + 1) + 1 by omega, pow_add, pow_one, pow_add _ k 1,
          pow_one] at ih1 ⊢
        rw [show k + 1 + 1 = k + 2 from rfl, pow_add _ k 2, sq] at ih2 ⊢
        linear_combination ih1 + q ^ k * (q * q) * ih2

private lemma qBinomAux_succ_succ_mul_left {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    qBinomAux q (n + 1) (k + 1) = qBinomAux q n (k + 1) + q ^ (n - k) * qBinomAux q n k := by
  simp only [qBinomAux]
  linear_combination qBinomAux_mul_one_sub_pow q n k

private lemma qBinomAux_absorption {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    (1 - q ^ (n + 1 - k)) * qBinomAux q (n + 1) k = (1 - q ^ (n + 1)) * qBinomAux q n k := by
  cases k with
  | zero => simp [qBinomAux_zero_right]
  | succ j =>
    by_cases hjn : j ≤ n
    · have hpow : q ^ (n - j) * q ^ (j + 1) = q ^ (n + 1) := by
        rw [← pow_add, show n - j + (j + 1) = n + 1 by omega]
      rw [Nat.succ_sub_succ_eq_sub, qBinomAux_succ_succ_mul_left]
      linear_combination
        q ^ (n - j) * qBinomAux_mul_one_sub_pow q n j - qBinomAux q n (j + 1) * hpow
    · push Not at hjn
      rw [qBinomAux_eq_zero_of_lt q (Nat.succ_lt_succ hjn),
        qBinomAux_eq_zero_of_lt q (Nat.lt_succ_of_lt hjn), mul_zero, mul_zero]

private def gaussAltSumAux {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (-1) ^ k * qBinomAux q n k

private lemma gaussAltSumAux_add_two {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    gaussAltSumAux q (n + 2) = (1 - q ^ (n + 1)) * gaussAltSumAux q n := by
  have hsucc (m : ℕ) : gaussAltSumAux q (m + 1) =
      ∑ k ∈ range (m + 1), (-1) ^ k * (1 - q ^ (m - k)) * qBinomAux q m k := by
    have h1a := sum_range_succ' (fun k ↦ (-1 : R) ^ k * qBinomAux q m k) (m + 1)
    have h1b := sum_range_succ (fun k ↦ (-1 : R) ^ k * qBinomAux q m k) (m + 1)
    rw [pow_zero, qBinomAux_zero_right, mul_one] at h1a
    rw [qBinomAux_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero, add_zero] at h1b
    rw [gaussAltSumAux, sum_range_succ']
    simp only [pow_zero, qBinomAux_zero_right, mul_one, qBinomAux_succ_succ_mul_left, mul_add,
      sum_add_distrib]
    have hsum : ∑ k ∈ range (m + 1), (-1) ^ k * (1 - q ^ (m - k)) * qBinomAux q m k =
        ∑ k ∈ range (m + 1), (-1) ^ k * qBinomAux q m k +
          ∑ k ∈ range (m + 1), (-1) ^ (k + 1) * (q ^ (m - k) * qBinomAux q m k) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
    linear_combination -h1a + h1b - hsum
  rw [hsucc (n + 1), sum_congr rfl fun k _ ↦ show
      (-1) ^ k * (1 - q ^ (n + 1 - k)) * qBinomAux q (n + 1) k =
        (1 - q ^ (n + 1)) * ((-1) ^ k * qBinomAux q n k) by
      linear_combination (-1 : R) ^ k * qBinomAux_absorption q n k,
    ← mul_sum, sum_range_succ, qBinomAux_eq_zero_of_lt q (Nat.lt_succ_self n), mul_zero, add_zero,
    gaussAltSumAux]

private lemma gaussAltSumAux_two_mul {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    gaussAltSumAux q (2 * r) = ∏ j ∈ range r, (1 - q ^ (2 * j + 1)) := by
  induction r with
  | zero => simp [gaussAltSumAux, qBinomAux]
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by ring, gaussAltSumAux_add_two, ih, prod_range_succ,
      mul_comm]

private lemma sum_pow_add_sq_eq_sum_pow_sq {R : Type*} [CommRing R] {r : ℕ} {ζ : R}
    (hζ : ζ ^ (2 * r + 1) = 1) :
    ∑ k ∈ range (2 * r + 1), ζ ^ ((k + r + 1) ^ 2) = ∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) := by
  have hmod (a : ℕ) : ζ ^ (a ^ 2) = ζ ^ ((a % (2 * r + 1)) ^ 2) := by
    conv_lhs => rw [← Nat.div_add_mod a (2 * r + 1)]
    set q := a / (2 * r + 1); set rem := a % (2 * r + 1)
    have hexp : ((2 * r + 1) * q + rem) ^ 2 =
        (2 * r + 1) * ((2 * r + 1) * q ^ 2 + 2 * q * rem) + rem ^ 2 := by ring
    rw [hexp, pow_add, pow_mul, hζ, one_pow, one_mul]
  have hinv (x : ℕ) (hx : x < 2 * r + 1) :
      ((x + (r + 1)) % (2 * r + 1) + r) % (2 * r + 1) = x := by
    rw [Nat.mod_add_mod, show x + (r + 1) + r = (2 * r + 1) + x by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hx]
  refine sum_bij (fun k _ ↦ (k + r + 1) % (2 * r + 1))
    (fun k _ ↦ mem_range.mpr (Nat.mod_lt _ (by omega))) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
    (fun x hx ↦ ⟨(x + r) % (2 * r + 1), mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩)
    (fun k _ ↦ hmod (k + r + 1))
  · have := congrArg (fun t ↦ (t + r) % (2 * r + 1)) h
    simpa only [Nat.add_assoc, hinv _ (mem_range.mp hk₁), hinv _ (mem_range.mp hk₂)] using this
  · rw [Nat.add_assoc, Nat.mod_add_mod, show x + r + (r + 1) = (2 * r + 1) + x by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hx)]

private lemma prod_odd_sub_eq_neg_one_pow_mul_prod_Icc {R : Type*} [CommRing R] {r : ℕ} {ζ η : R}
    (hζ : ζ ^ (2 * r + 1) = 1) (hη : η ^ (2 * r + 1) = 1) (hζη : ζ * η = 1) :
    ∏ j ∈ range r, (ζ ^ (2 * j + 1) - η ^ (2 * j + 1)) =
      (-1) ^ (r / 2) * ∏ k ∈ Icc 1 r, (ζ ^ k - η ^ k) := by
  let f : ℕ → ℕ := fun j ↦ if 2 * j + 1 ≤ r then 2 * j + 1 else 2 * r - 2 * j
  have hite : ∏ j ∈ range r, (if 2 * j + 1 ≤ r then (1 : R) else -1) = (-1) ^ (r / 2) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const]; congr 1
    rw [show filter (fun j ↦ ¬ 2 * j + 1 ≤ r) (range r) = Ico ((r + 1) / 2) r by
      ext j; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]
    omega
  have hbij : ∏ k ∈ Icc 1 r, (ζ ^ k - η ^ k) =
      ∏ j ∈ range r,
        (if 2 * j + 1 ≤ r then 1 else -1 : R) * (ζ ^ (2 * j + 1) - η ^ (2 * j + 1)) := by
    symm; refine prod_bij (fun j _ ↦ f j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun k hk ↦ ?_) (fun j hj ↦ ?_)
    · rw [mem_range] at hj; rw [mem_Icc]; dsimp only [f]; split_ifs <;> omega
    · rw [mem_range] at hj₁ hj₂; dsimp only [f] at h; split_ifs at h <;> omega
    · rw [mem_Icc] at hk
      refine ⟨if k % 2 = 1 then k / 2 else r - k / 2, mem_range.mpr (by split_ifs <;> omega), ?_⟩
      dsimp only [f]; split_ifs <;> omega
    · rw [mem_range] at hj; dsimp only [f]; split_ifs with hle
      · ring
      · have hswap {a b : R} (ha : a ^ (2 * r + 1) = 1) (hab : a * b = 1) :
            a ^ (2 * r - 2 * j) = b ^ (2 * j + 1) := by
          rw [← mul_one (a ^ _), ← one_pow (2 * j + 1), ← hab, mul_pow, ← mul_assoc, ← pow_add,
            show 2 * r - 2 * j + (2 * j + 1) = 2 * r + 1 by omega, ha, one_mul]
        rw [hswap hζ hζη, hswap hη (mul_comm ζ η ▸ hζη)]; ring
  rw [hbij, prod_mul_distrib, ← mul_assoc, hite, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

private lemma qBinomAux_inv_sq_of_isPrimitiveRoot {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) {k : ℕ} (hk : k ≤ 2 * r) :
    qBinomAux (ζ⁻¹ ^ 2) (2 * r) k = (-1) ^ k * ζ ^ (k * (k + 1)) := by
  induction k with
  | zero => simp [qBinomAux_zero_right]
  | succ k ih =>
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have h1 : 1 - (ζ⁻¹ ^ 2) ^ (k + 1) ≠ 0 := fun hsub ↦ by
      have heq : ζ ^ (2 * (k + 1)) = 1 := by
        rw [pow_mul]
        exact inv_eq_one.mp (by rw [← inv_pow, ← inv_pow]; exact (sub_eq_zero.mp hsub).symm)
      have hdvd := (Nat.coprime_two_right.mpr ⟨r, rfl⟩).dvd_of_dvd_mul_left
        (hζ.dvd_of_pow_eq_one (2 * (k + 1)) heq)
      have := Nat.le_of_dvd (Nat.succ_pos k) hdvd; omega
    have hprod : (ζ⁻¹ ^ 2) ^ (2 * r - k) * (ζ⁻¹ ^ 2) ^ (k + 1) = 1 := by
      rw [← pow_add, show 2 * r - k + (k + 1) = 2 * r + 1 by omega, ← pow_right_comm, inv_pow,
        hζ.pow_eq_one, inv_one, one_pow]
    have hunit : ζ ^ (2 * (k + 1)) * (ζ⁻¹ ^ 2) ^ (k + 1) = 1 := by
      rw [pow_mul, ← mul_pow, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow, one_pow]
    have hrec := (qBinomAux_mul_one_sub_pow (ζ⁻¹ ^ 2) (2 * r) k).symm
    rw [show 1 - (ζ⁻¹ ^ 2) ^ (2 * r - k) = -(ζ ^ (2 * (k + 1)) * (1 - (ζ⁻¹ ^ 2) ^ (k + 1))) by
      linear_combination -(ζ ^ (2 * (k + 1))) * hprod + ((ζ⁻¹ ^ 2) ^ (2 * r - k) - 1) * hunit,
      ih (by omega)] at hrec
    have hcancel : (1 - (ζ⁻¹ ^ 2) ^ (k + 1)) *
        (qBinomAux (ζ⁻¹ ^ 2) (2 * r) (k + 1) - (-1) ^ (k + 1) * ζ ^ ((k + 1) * (k + 2))) = 0 := by
      rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring, pow_add, pow_succ (-1 : F)]
      linear_combination hrec
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left h1)

/-- **Gauss's primitive-root square sum identity (odd-exponent product form).** For any primitive
`(2 * r + 1)`-th root of unity `ζ` in a field `F`,
`∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) = ∏ j ∈ range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1))`. -/
theorem IsPrimitiveRoot.sum_pow_sq_eq_prod_odd {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) :
    ∑ x ∈ Finset.range (2 * r + 1), ζ ^ (x ^ 2) =
      ∏ j ∈ Finset.range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1)) := by
  have hpow_m : ζ ^ (2 * r + 1) = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hlhs : ∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) =
      ζ ^ (r ^ 2) * gaussAltSumAux (ζ⁻¹ ^ 2) (2 * r) := by
    rw [← sum_pow_add_sq_eq_sum_pow_sq hpow_m, gaussAltSumAux, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [qBinomAux_inv_sq_of_isPrimitiveRoot hζ (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    have hsign : (-1 : F) ^ k * ((-1 : F) ^ k * ζ ^ (k * (k + 1))) = ζ ^ (k * (k + 1)) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hexp : (k + r + 1) ^ 2 = (2 * r + 1) * (k + 1) + (r ^ 2 + k * (k + 1)) := by ring
    rw [hsign, ← pow_add, hexp, pow_add, pow_mul, hpow_m, one_pow, one_mul]
  have hsum_odd (n : ℕ) : ∑ j ∈ range n, (2 * j + 1) = n ^ 2 := by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, ih]; ring
  have hrhs : ζ ^ (r ^ 2) * ∏ j ∈ range r, (1 - (ζ⁻¹ ^ 2) ^ (2 * j + 1)) =
      ∏ j ∈ range r, (ζ ^ (2 * j + 1) - ζ⁻¹ ^ (2 * j + 1)) := by
    rw [← hsum_odd r, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    have hunit : ζ ^ (2 * j + 1) * ζ⁻¹ ^ (2 * j + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
    rw [sq (ζ⁻¹), mul_pow]
    linear_combination -ζ⁻¹ ^ (2 * j + 1) * hunit
  rw [hlhs, gaussAltSumAux_two_mul, hrhs]

/-- **Gauss's primitive-root square sum identity (consecutive-exponent product form).** For any
primitive `(2 * r + 1)`-th root of unity `ζ` in a field `F`,
`∑ x ∈ range (2 * r + 1), ζ ^ (x ^ 2) = (-1) ^ (r / 2) * ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k)`. -/
theorem IsPrimitiveRoot.sum_pow_sq_eq_prod_Icc {F : Type*} [Field F] {r : ℕ} {ζ : F}
    (hζ : IsPrimitiveRoot ζ (2 * r + 1)) :
    ∑ x ∈ Finset.range (2 * r + 1), ζ ^ (x ^ 2) =
      (-1) ^ (r / 2) * ∏ k ∈ Finset.Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k) := by
  rw [hζ.sum_pow_sq_eq_prod_odd]
  exact prod_odd_sub_eq_neg_one_pow_mul_prod_Icc hζ.pow_eq_one
    (by rw [inv_pow, hζ.pow_eq_one, inv_one]) (mul_inv_cancel₀ (hζ.ne_zero (by omega)))

end PrimitiveRootSquareSum

namespace ZMod

open Complex Finset
open scoped Real

/-! ### Quadratic Gauss sums and Gauss's exact sign determination -/

/-- The quadratic Gauss sum `G(a, m) = ∑ x ∈ range m, exp (2 * π * I * a * x ^ 2 / m)` over `ℂ`. -/
noncomputable def quadGaussSum (a : ℤ) (m : ℕ) : ℂ :=
  ∑ x ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * a * (x : ℂ) ^ 2 / m)

/-- Defining finite sum formula for `ZMod.quadGaussSum`. -/
theorem quadGaussSum_def (a : ℤ) (m : ℕ) :
    quadGaussSum a m =
      ∑ x ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * a * (x : ℂ) ^ 2 / m) := by rfl

/-- At modulus `0`, the quadratic Gauss sum `quadGaussSum a 0` is the empty sum `0`. -/
@[simp, grind =]
theorem quadGaussSum_zero_right (a : ℤ) : quadGaussSum a 0 = 0 := by simp [quadGaussSum_def]

/-- At modulus `1`, the quadratic Gauss sum `quadGaussSum a 1` equals `1`. -/
@[simp, grind =]
theorem quadGaussSum_one_right (a : ℤ) : quadGaussSum a 1 = 1 := by simp [quadGaussSum_def]

/-- At numerator `0`, the quadratic Gauss sum `quadGaussSum 0 m` equals `(m : ℂ)`. -/
@[simp, grind =]
theorem quadGaussSum_zero_left (m : ℕ) : quadGaussSum 0 m = m := by simp [quadGaussSum_def]

/-- For a nonzero modulus `m`, `quadGaussSum a m` equals the sum of `ZMod.stdAddChar (a * x ^ 2)`
over `x : ZMod m`. -/
theorem quadGaussSum_eq_sum_stdAddChar (a : ℤ) (m : ℕ) [NeZero m] :
    quadGaussSum a m = ∑ x : ZMod m, ZMod.stdAddChar ((a : ZMod m) * x ^ 2) := by
  rw [quadGaussSum_def, ← ZMod.sum_val_eq_sum_range]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [show ((a : ZMod m) * x ^ 2 : ZMod m) = ((a * (x.val : ℤ) ^ 2 : ℤ) : ZMod m) by simp,
    ZMod.stdAddChar_coe]; push_cast; ring_nf

private lemma conj_stdAddChar {m : ℕ} [NeZero m] (x : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    ZMod.stdAddChar_apply]

/-- For odd `m` and `a` coprime to `m`, the squared modulus `conj (G(a, m)) * G(a, m)` equals `m`.
-/
theorem conj_mul_quadGaussSum_of_odd {a : ℤ} {m : ℕ} (hm : Odd m) (ha : a.gcd m = 1) :
    starRingEnd ℂ (quadGaussSum a m) * quadGaussSum a m = m := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  rw [quadGaussSum_eq_sum_stdAddChar, map_sum, sum_mul]
  simp_rw [conj_stdAddChar, mul_sum, ← AddChar.map_add_eq_mul]
  have hshift (y : ZMod m) :
      ∑ x : ZMod m, ZMod.stdAddChar (-((a : ZMod m) * y ^ 2) + (a : ZMod m) * x ^ 2) =
        ∑ z : ZMod m, ZMod.stdAddChar ((a : ZMod m) * z ^ 2) *
          ZMod.stdAddChar (y * (2 * (a : ZMod m) * z)) :=
    (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z ↦ by
      rw [Equiv.coe_addLeft, ← AddChar.map_add_eq_mul]; congr 1; ring).symm
  simp_rw [hshift]; rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
  have hunit2 : IsUnit (2 : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  have hunita : IsUnit (a : ZMod m) := by
    have hunita_abs : IsUnit (a.natAbs : ZMod m) := (ZMod.isUnit_iff_coprime a.natAbs m).mpr ha
    rcases Int.natAbs_eq a with h | h <;> rw [h]
    · rw [Int.cast_natCast]; exact hunita_abs
    · rw [Int.cast_neg, Int.cast_natCast, IsUnit.neg_iff]; exact hunita_abs
  have hzero (z : ZMod m) : 2 * (a : ZMod m) * z = 0 ↔ z = 0 :=
    (hunit2.mul hunita).mul_right_eq_zero
  simp [hzero, ZMod.card m]

private lemma exp_two_pi_I_div_pow_sub_inv_pow (m k : ℕ) :
    (exp (2 * π * I / m)) ^ k - (exp (2 * π * I / m))⁻¹ ^ k =
      2 * I * (Real.sin (2 * π * k / m) : ℂ) := by
  rw [← exp_natCast_mul, ← exp_neg, ← exp_natCast_mul,
    show (k : ℂ) * (2 * π * I / m) = ((2 * π * k / m : ℝ) : ℂ) * I by push_cast; ring,
    show (k : ℂ) * -(2 * π * I / m) = -(((2 * π * k / m : ℝ) : ℂ) * I) by push_cast; ring,
    ← neg_mul, ← ofReal_neg, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma cpow_half_neg_one_pow_mul_natCast (r m : ℕ) :
    ((-1 : ℂ) ^ r * (m : ℂ)) ^ (1 / 2 : ℂ) = I ^ (r % 2) * (Real.sqrt m : ℂ) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · simp only [pow_mul, neg_one_sq, one_pow, one_mul, Nat.mul_mod_right, pow_zero,
        ← ofReal_natCast]
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hhalf, ← ofReal_cpow hm_pos.le, Real.sqrt_eq_rpow]
    · have hmod : (2 * k + 1) % 2 = 1 := by omega
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, hmod, pow_one]
      have hne : (-1 : ℂ) * (m : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm)
      have hlog : log ((-1 : ℂ) * (m : ℂ)) = Real.log m + π * I := by
        rw [mul_comm, ← ofReal_natCast, log_ofReal_mul hm_pos (by norm_num), log_neg_one]
      have hmul : (↑(Real.log ↑m) + ↑π * I) * (1 / 2) =
          ((Real.log m * (1 / 2) : ℝ) : ℂ) + π / 2 * I := by push_cast; ring
      rw [cpow_def_of_ne_zero hne, hlog, hmul, exp_add, ← ofReal_exp, ← Real.rpow_def_of_pos hm_pos,
        ← Real.sqrt_eq_rpow, exp_pi_div_two_mul_I, mul_comm]

/-- **Gauss's exact sign determination (`I`-power form).** For every odd natural number `m`,
`quadGaussSum 1 m = I ^ ((m - 1) / 2 % 2) * Real.sqrt m`. -/
theorem quadGaussSum_one_of_odd_eq_I_pow {m : ℕ} (hm : Odd m) :
    quadGaussSum 1 m = Complex.I ^ ((m - 1) / 2 % 2) * (Real.sqrt m : ℂ) := by
  obtain ⟨r, rfl⟩ := hm
  have hr : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hr]; set m := 2 * r + 1
  let ζ : ℂ := exp (2 * π * I / m)
  let P : ℝ := ∏ k ∈ Icc 1 r, (2 * Real.sin (2 * π * k / m))
  have hζ : IsPrimitiveRoot ζ m := isPrimitiveRoot_exp m (by omega)
  have hsum : quadGaussSum 1 m = ∑ x ∈ range m, ζ ^ (x ^ 2) := by
    rw [quadGaussSum_def]
    refine sum_congr rfl fun x _ ↦
      by dsimp only [ζ]; rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have hprod : ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k) = I ^ r * (P : ℂ) := by
    calc ∏ k ∈ Icc 1 r, (ζ ^ k - ζ⁻¹ ^ k)
      _ = ∏ k ∈ Icc 1 r, (I * ((2 * Real.sin (2 * π * k / m) : ℝ) : ℂ)) :=
        prod_congr rfl fun k _ ↦ by rw [exp_two_pi_I_div_pow_sub_inv_pow m k]; push_cast; ring
      _ = I ^ r * (P : ℂ) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← ofReal_prod]
  have hI : (-1 : ℂ) ^ (r / 2) * I ^ r = I ^ (r % 2) := by
    conv_lhs => arg 2; rw [← Nat.div_add_mod r 2]
    rw [pow_add, pow_mul, I_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hG : quadGaussSum 1 m = I ^ (r % 2) * (P : ℂ) := by
    rw [hsum, hζ.sum_pow_sq_eq_prod_Icc, hprod, ← mul_assoc, hI]
  have hconj : starRingEnd ℂ (I ^ (r % 2) * (P : ℂ)) * (I ^ (r % 2) * (P : ℂ)) = (P ^ 2 : ℂ) := by
    rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
    · simp [hr2, sq]
    · simp [hr2]; ring_nf; simp [I_sq]
  have hnorm := conj_mul_quadGaussSum_of_odd (a := 1) (m := m) ⟨r, rfl⟩ (by simp)
  rw [hG, hconj] at hnorm
  have hP_sq : P ^ 2 = (m : ℝ) := by exact_mod_cast hnorm
  have hP_nonneg : 0 ≤ P := prod_nonneg fun k hk ↦ by
    rw [mem_Icc] at hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hk_lt : (2 * k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * k < m)
    exact mul_nonneg zero_le_two (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos]))).le
  rw [hG, ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg m) hP_nonneg).mpr hP_sq.symm).symm]

/-- **Gauss's exact sign determination (principal square-root form).** For every odd natural
number `m`, `quadGaussSum 1 m = ((-1) ^ ((m - 1) / 2) * m) ^ (1 / 2)`. -/
theorem quadGaussSum_one_of_odd {m : ℕ} (hm : Odd m) :
    quadGaussSum 1 m = ((-1 : ℂ) ^ ((m - 1) / 2) * (m : ℂ)) ^ (1 / 2 : ℂ) := by
  rw [quadGaussSum_one_of_odd_eq_I_pow hm, cpow_half_neg_one_pow_mul_natCast]

/-- For every odd natural number `m`, `quadGaussSum 1 m` equals `(oddPrimeDiscriminant m) ^ (1/2)`.
-/
theorem quadGaussSum_one_of_odd_eq_oddPrimeDiscriminant_cpow {m : ℕ} (hm : Odd m) :
    quadGaussSum 1 m = (TauCeti.Multiquadratic.oddPrimeDiscriminant m : ℂ) ^ (1 / 2 : ℂ) := by
  rw [quadGaussSum_one_of_odd hm,
    TauCeti.Multiquadratic.oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hm]; push_cast; rfl

/-! ### Legendre, Jacobi, and dyadic character Gauss sums -/

/-- For an odd prime `p` and `a : ℤ` with `(a : ZMod p) ≠ 0`, the Legendre character Gauss sum
equals `quadGaussSum a p`. -/
theorem sum_legendreSym_mul_stdAddChar_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * y) =
      quadGaussSum a p := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hsq := TauCeti.sum_comp_mul_sq hchar one_ne_zero
    (fun y : ZMod p ↦ ZMod.stdAddChar ((a : ZMod p) * y))
  simp_rw [one_mul, zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul] at hsq
  rw [quadGaussSum_eq_sum_stdAddChar, hsq, sum_add_distrib,
    show ∑ y : ZMod p, ZMod.stdAddChar ((a : ZMod p) * y) = 0 by
      simp_rw [mul_comm (a : ZMod p)]
      rw [AddChar.sum_mulShift (a : ZMod p) (ZMod.isPrimitive_stdAddChar p)]; simp [ha],
    zero_add]
  refine sum_congr rfl fun y _ ↦ congrArg (· * _) (congrArg Int.cast ?_)
  rw [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- For an odd prime `p` and `a : ℤ` with `(a : ZMod p) ≠ 0`, `quadGaussSum a p` equals
`(legendreSym p a) * I ^ ((p - 1) / 2 % 2) * Real.sqrt p`. -/
theorem quadGaussSum_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    quadGaussSum a p =
      (legendreSym p a : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) := by
  have h1 : quadGaussSum 1 p = ∑ x : ZMod p, ZMod.stdAddChar (x ^ 2) := by
    simpa using quadGaussSum_eq_sum_stdAddChar 1 p
  have hprim : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 :=
    (ZMod.isPrimitive_stdAddChar p).ne_one
  have htwist := TauCeti.quadraticExpSum_eq_quadraticChar_mul hprim ha
  rw [TauCeti.quadraticExpSum_def, TauCeti.quadraticExpSum_one] at htwist
  rw [quadGaussSum_eq_sum_stdAddChar, htwist, ← h1,
    quadGaussSum_one_of_odd_eq_I_pow ((Fact.out : p.Prime).odd_of_ne_two hp),
    show quadraticChar (ZMod p) (a : ZMod p) = legendreSym p a from rfl, mul_assoc]

/-- For an odd prime `p` and `a : ℤ` with `(a : ZMod p) ≠ 0`, the Legendre character Gauss sum
equals `(legendreSym p a) * I ^ ((p - 1) / 2 % 2) * Real.sqrt p`. -/
theorem sum_legendreSym_mul_stdAddChar_prime_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a : ℤ}
    (ha : (a : ZMod p) ≠ 0) :
    ∑ y : ZMod p, (legendreSym p y.val : ℂ) * ZMod.stdAddChar ((a : ZMod p) * y) =
      (legendreSym p a : ℂ) * Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt p : ℂ) :=
  (sum_legendreSym_mul_stdAddChar_prime hp ha).trans (quadGaussSum_prime hp ha)

/-- For an odd prime `p`, Mathlib's `gaussSum` of `(quadraticChar (ZMod p)).ringHomComp
(Int.castRingHom ℂ)` against `ZMod.stdAddChar` equals `quadGaussSum 1 p`. -/
theorem gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      quadGaussSum 1 p := by
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by simp
  rw [gaussSum, ← sum_legendreSym_mul_stdAddChar_prime hp h1]
  refine sum_congr rfl fun y _ ↦ ?_
  have hy : legendreSym p y.val = quadraticChar (ZMod p) y := by
    change quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p) = quadraticChar (ZMod p) y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hy, MulChar.ringHomComp_apply, Int.coe_castRingHom, Int.cast_one, one_mul]

/-- Exact evaluation of Mathlib's `gaussSum` for the complex quadratic character modulo an odd
prime `p`: `gaussSum χ_p stdAddChar = (oddPrimeDiscriminant p) ^ (1 / 2)`. -/
theorem gaussSum_quadraticChar_stdAddChar {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar =
      (TauCeti.Multiquadratic.oddPrimeDiscriminant p : ℂ) ^ (1 / 2 : ℂ) := by
  rw [gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp,
    quadGaussSum_one_of_odd_eq_oddPrimeDiscriminant_cpow
      ((Fact.out : p.Prime).odd_of_ne_two hp)]

/-- The CRT cross-product map `(x₁, x₂) ↦ m₂ * x₁.val + m₁ * x₂.val` into `ZMod (m₁ * m₂)`. -/
def crtCrossMap (m₁ m₂ : ℕ) (p : ZMod m₁ × ZMod m₂) : ZMod (m₁ * m₂) :=
  (m₂ * p.1.val + m₁ * p.2.val : ℕ)

/-- Defining formula for `ZMod.crtCrossMap`. -/
theorem crtCrossMap_def (m₁ m₂ : ℕ) (p : ZMod m₁ × ZMod m₂) :
    crtCrossMap m₁ m₂ p = (m₂ * p.1.val + m₁ * p.2.val : ℕ) := by rfl

/-- Reducing `crtCrossMap m₁ m₂ p` modulo `m₁` yields `(m₂ : ZMod m₁) * p.1`. -/
theorem castHom_fst_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₁] (p : ZMod m₁ × ZMod m₂) :
    ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (crtCrossMap m₁ m₂ p) = (m₂ : ZMod m₁) * p.1 := by
  rw [crtCrossMap_def, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]

/-- Reducing `crtCrossMap m₁ m₂ p` modulo `m₂` yields `(m₁ : ZMod m₂) * p.2`. -/
theorem castHom_snd_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₂] (p : ZMod m₁ × ZMod m₂) :
    ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (crtCrossMap m₁ m₂ p) = (m₁ : ZMod m₂) * p.2 := by
  rw [crtCrossMap_def, map_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]

/-- For coprime nonzero moduli `m₁, m₂`, `crtCrossMap m₁ m₂` is a bijection. -/
theorem bijective_crtCrossMap {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂) :
    Function.Bijective (crtCrossMap m₁ m₂) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h ↦ Prod.ext ?_ ?_, by simp [ZMod.card]⟩
  · have h₁ := congr_arg (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) h
    rw [castHom_fst_crtCrossMap, castHom_fst_crtCrossMap] at h₁
    exact ((ZMod.isUnit_iff_coprime m₂ m₁).mpr hcop.symm).mul_left_cancel h₁
  · have h₂ := congr_arg (ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) h
    rw [castHom_snd_crtCrossMap, castHom_snd_crtCrossMap] at h₂
    exact ((ZMod.isUnit_iff_coprime m₁ m₂).mpr hcop).mul_left_cancel h₂

/-- The standard additive character factors multiplicatively across `crtCrossMap m₁ m₂`. -/
@[simp, grind =]
theorem stdAddChar_crtCrossMap (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] (p : ZMod m₁ × ZMod m₂) :
    ZMod.stdAddChar (crtCrossMap m₁ m₂ p) = ZMod.stdAddChar p.1 * ZMod.stdAddChar p.2 := by
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  conv_lhs =>
    rw [show crtCrossMap m₁ m₂ p =
        (((p.1.val : ℤ) * m₂ + (p.2.val : ℤ) * m₁ : ℤ) : ZMod (m₁ * m₂)) by
      rw [crtCrossMap_def]; push_cast; ring, ZMod.stdAddChar_coe]
  conv_rhs =>
    rw [show p.1 = ((p.1.val : ℤ) : ZMod m₁) by simp,
      show p.2 = ((p.2.val : ℤ) : ZMod m₂) by simp,
      ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← exp_add]
  congr 1; push_cast; field_simp

private lemma jacobiSym_crtMap_snd (m₁ m₂ : ℕ) (p : ZMod m₁ × ZMod m₂) :
    jacobiSym (crtCrossMap m₁ m₂ p).val m₂ = jacobiSym m₁ m₂ * jacobiSym p.2.val m₂ := by
  have hmod : (crtCrossMap m₁ m₂ p).val % m₂ = (m₁ * p.2.val) % m₂ := by
    rw [crtCrossMap_def, ZMod.val_natCast, Nat.mod_mul_left_mod, add_comm,
      Nat.add_mul_mod_self_left]
  rw [jacobiSym.mod_left, ← Int.natCast_emod, hmod, Int.natCast_emod, ← jacobiSym.mod_left,
    Nat.cast_mul, jacobiSym.mul_left]

private lemma sum_crt_factorization {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂)
    (f₁ : ℕ → ℂ)
    (hf₁ : ∀ p : ZMod m₁ × ZMod m₂, f₁ (crtCrossMap m₁ m₂ p).val = f₁ m₂ * f₁ p.1.val) :
    ∑ x : ZMod (m₁ * m₂), f₁ x.val * (jacobiSym x.val m₂ : ℂ) * ZMod.stdAddChar x =
      (f₁ m₂ * ∑ x₁ : ZMod m₁, f₁ x₁.val * ZMod.stdAddChar x₁) *
      ((jacobiSym m₁ m₂ : ℂ) * ∑ x₂ : ZMod m₂, (jacobiSym x₂.val m₂ : ℂ) * ZMod.stdAddChar x₂) := by
  rw [← (bijective_crtCrossMap hcop).sum_comp]
  have hterm (p : ZMod m₁ × ZMod m₂) :
      f₁ (crtCrossMap m₁ m₂ p).val * (jacobiSym (crtCrossMap m₁ m₂ p).val m₂ : ℂ) *
        ZMod.stdAddChar (crtCrossMap m₁ m₂ p) =
        (f₁ m₂ * (f₁ p.1.val * ZMod.stdAddChar p.1)) *
        ((jacobiSym m₁ m₂ : ℂ) * ((jacobiSym p.2.val m₂ : ℂ) * ZMod.stdAddChar p.2)) := by
    rw [hf₁ p, jacobiSym_crtMap_snd, stdAddChar_crtCrossMap]; push_cast; ring
  simp_rw [hterm]; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ← sum_mul, ← mul_sum]

private lemma sum_jacobiSym_mul_stdAddChar_mul {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) :
    ∑ x : ZMod (m₁ * m₂), (jacobiSym x.val (m₁ * m₂) : ℂ) * ZMod.stdAddChar x =
      ((jacobiSym m₂ m₁ : ℂ) * ∑ x₁ : ZMod m₁, (jacobiSym x₁.val m₁ : ℂ) * ZMod.stdAddChar x₁) *
      ((jacobiSym m₁ m₂ : ℂ) * ∑ x₂ : ZMod m₂, (jacobiSym x₂.val m₂ : ℂ) * ZMod.stdAddChar x₂) := by
  simp_rw [jacobiSym.mul_right, Int.cast_mul]
  refine sum_crt_factorization hcop (fun n ↦ (jacobiSym n m₁ : ℂ)) fun p ↦ ?_
  have hmod : (crtCrossMap m₁ m₂ p).val % m₁ = (m₂ * p.1.val) % m₁ := by
    rw [crtCrossMap_def, ZMod.val_natCast, Nat.mod_mul_right_mod, Nat.add_mul_mod_self_left]
  rw [jacobiSym.mod_left, ← Int.natCast_emod, hmod, Int.natCast_emod, ← jacobiSym.mod_left,
    Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]

private lemma neg_one_pow_mul_I_pow_mod_two_mul (r s : ℕ) :
    (-1 : ℂ) ^ (r * s) * I ^ (r % 2) * I ^ (s % 2) =
      I ^ ((2 * r * s + r + s) % 2) := by
  have hmod : (2 * r * s + r + s) % 2 = (r + s) % 2 := by
    rw [show 2 * r * s + r + s = (r + s) + 2 * (r * s) by ring, Nat.add_mul_mod_self_left]
  have hrs : (r * s) % 2 = (r % 2) * (s % 2) := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp [hr, hs]
  rw [hmod, ← Nat.div_add_mod (r * s) 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, hrs]
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp [hr, hs, Nat.add_mod]

private lemma jacobiSym_mul_quadGaussSum_one_of_odd {p k : ℕ} (hp : Odd p) (hk : Odd k)
    (hcop : Nat.Coprime p k) :
    ((jacobiSym k p : ℂ) * quadGaussSum 1 p) * ((jacobiSym p k : ℂ) * quadGaussSum 1 k) =
      quadGaussSum 1 (p * k) := by
  have hpk : Odd (p * k) := hp.mul hk
  have hqr : (jacobiSym k p : ℂ) * (jacobiSym p k : ℂ) = (-1 : ℂ) ^ (p / 2 * (k / 2)) := by
    norm_cast; rw [jacobiSym.quadratic_reciprocity hk hp, mul_assoc, ← sq,
      jacobiSym.sq_one (by exact hcop), mul_one, mul_comm (k / 2)]; rfl
  obtain ⟨r, rfl⟩ := hp; obtain ⟨s, rfl⟩ := hk
  have hrs : ((2 * r + 1) * (2 * s + 1) - 1) / 2 = 2 * r * s + r + s := by
    rw [show (2 * r + 1) * (2 * s + 1) = 2 * (2 * r * s + r + s) + 1 by ring]; omega
  rw [quadGaussSum_one_of_odd_eq_I_pow ⟨r, rfl⟩, quadGaussSum_one_of_odd_eq_I_pow ⟨s, rfl⟩,
    quadGaussSum_one_of_odd_eq_I_pow hpk, show (2 * r + 1 - 1) / 2 = r by omega,
    show (2 * s + 1 - 1) / 2 = s by omega, hrs,
    show (Real.sqrt ((2 * r + 1) * (2 * s + 1) : ℕ) : ℂ) =
      (Real.sqrt (2 * r + 1 : ℕ) : ℂ) * (Real.sqrt (2 * s + 1 : ℕ) : ℂ) by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity), ofReal_mul]]
  rw [show (2 * r + 1) / 2 = r by omega, show (2 * s + 1) / 2 = s by omega] at hqr
  linear_combination
    (Real.sqrt (2 * r + 1 : ℕ) : ℂ) * (Real.sqrt (2 * s + 1 : ℕ) : ℂ) *
      (I ^ (r % 2) * I ^ (s % 2) * hqr + neg_one_pow_mul_I_pow_mod_two_mul r s)

/-- For every odd squarefree natural number `m`, the Jacobi character Gauss sum over `ZMod m`
equals `quadGaussSum 1 m`. -/
theorem sum_jacobiSym_mul_stdAddChar_of_squarefree {m : ℕ} [NeZero m] (hm : Odd m)
    (hsf : Squarefree m) :
    ∑ x : ZMod m, (jacobiSym x.val m : ℂ) * ZMod.stdAddChar x = quadGaussSum 1 m := by
  refine @Nat.strong_induction_on
    (fun n ↦ ∀ [NeZero n], Odd n → Squarefree n →
      ∑ x : ZMod n, (jacobiSym x.val n : ℂ) * ZMod.stdAddChar x = quadGaussSum 1 n)
    m (fun n ih hn_ne hn_odd hn_sf ↦ ?_) _ hm hsf
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [show (Finset.univ : Finset (ZMod 1)) = {0} from rfl, sum_singleton, ZMod.val_zero,
      Nat.cast_zero, jacobiSym.one_right, Int.cast_one, one_mul, AddChar.map_zero_eq_one,
      quadGaussSum_one_of_odd_eq_I_pow odd_one]; simp
  · set p := n.minFac; set k := n / p
    have hp : p.Prime := Nat.minFac_prime hn1; have : Fact p.Prime := ⟨hp⟩
    have hn_eq : p * k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    obtain ⟨hp_odd, hk_odd⟩ := Nat.odd_mul.mp (hn_eq.symm ▸ hn_odd)
    have hp2 : p ≠ 2 := by obtain ⟨r, hr⟩ := hp_odd; omega
    have hk_sf : Squarefree k := (hn_eq.symm ▸ hn_sf).of_mul_right
    have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero k := ⟨hk_odd.pos.ne'⟩
    have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr fun ⟨c, hc⟩ ↦
      hp.not_isUnit (hn_sf p ⟨c, by rw [← hn_eq, hc]; ring⟩)
    have h_ih := ih k (Nat.div_lt_self hn_odd.pos hp.one_lt) hk_odd hk_sf
    have h_p : ∑ x : ZMod p, (jacobiSym x.val p : ℂ) * ZMod.stdAddChar x = quadGaussSum 1 p := by
      rw [← sum_legendreSym_mul_stdAddChar_prime hp2 (by simp : ((1 : ℤ) : ZMod p) ≠ 0)]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [jacobiSym.legendreSym.to_jacobiSym, Int.cast_one, one_mul]
    have hcongr {a b : ℕ} (h : a = b) [NeZero a] [NeZero b] :
        (∑ x : ZMod a, (jacobiSym x.val a : ℂ) * ZMod.stdAddChar x) =
          ∑ x : ZMod b, (jacobiSym x.val b : ℂ) * ZMod.stdAddChar x := by subst h; congr
    rw [hcongr hn_eq.symm, sum_jacobiSym_mul_stdAddChar_mul hcop,
      h_p, h_ih, jacobiSym_mul_quadGaussSum_one_of_odd hp_odd hk_odd hcop, hn_eq]

private lemma stdAddChar_zmod_four_natCast (k : ℕ) : ZMod.stdAddChar (k : ZMod 4) = I ^ k := by
  rw [show (k : ZMod 4) = ((k : ℤ) : ZMod 4) from (Int.cast_natCast k).symm, ZMod.stdAddChar_coe,
    show I ^ k = exp ((k : ℂ) * (π / 2 * I)) by rw [exp_natCast_mul, exp_pi_div_two_mul_I]]
  congr 1; push_cast; ring

private lemma stdAddChar_zmod_eight_natCast (k : ℕ) :
    ZMod.stdAddChar (k : ZMod 8) = exp (π * I / 4) ^ k := by
  rw [show (k : ZMod 8) = ((k : ℤ) : ZMod 8) from (Int.cast_natCast k).symm, ZMod.stdAddChar_coe,
    ← exp_natCast_mul]; congr 1; push_cast; ring

private lemma exp_pi_mul_I_div_four : exp (π * I / 4) = (Real.sqrt 2 : ℂ) / 2 * (1 + I) := by
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast; ring

private lemma sq_exp_pi_mul_I_div_four : exp (π * I / 4) ^ 2 = I := by
  rw [← exp_natCast_mul, show (2 : ℕ) * (π * I / 4) = π / 2 * I by push_cast; ring,
    exp_pi_div_two_mul_I]

/-- Exact Gauss sum of the primitive quadratic character `χ₄` modulo `4`:
`∑ x : ZMod 4, χ₄ x * stdAddChar x = 2 * I`. -/
theorem sum_χ₄_mul_stdAddChar :
    ∑ x : ZMod 4, (ZMod.χ₄ x : ℂ) * ZMod.stdAddChar x = 2 * Complex.I := by
  trans ∑ x ∈ range 4, (ZMod.χ₄ x : ℂ) * ZMod.stdAddChar (x : ZMod 4)
  · rw [← ZMod.sum_val_eq_sum_range]; simp_rw [ZMod.natCast_zmod_val]
  simp only [sum_range_succ, sum_range_zero, zero_add, stdAddChar_zmod_four_natCast, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, show ZMod.χ₄ 0 = 0 by decide, show ZMod.χ₄ 1 = 1 by decide,
    show ZMod.χ₄ 2 = 0 by decide, show ZMod.χ₄ 3 = -1 by decide]
  push_cast; rw [show I ^ 3 = I ^ 2 * I by ring, I_sq]; ring

private lemma sum_mod_eight_odd_stdAddChar (c₁ c₃ c₅ c₇ : ℂ) :
    c₁ * ZMod.stdAddChar (1 : ZMod 8) + c₃ * ZMod.stdAddChar (3 : ZMod 8) +
        c₅ * ZMod.stdAddChar (5 : ZMod 8) + c₇ * ZMod.stdAddChar (7 : ZMod 8) =
      ((c₁ - c₅) + I * (c₃ - c₇)) * ((Real.sqrt 2 : ℂ) / 2 * (1 + I)) := by
  simp only [show (1 : ZMod 8) = (1 : ℕ) by rfl, show (3 : ZMod 8) = (3 : ℕ) by rfl,
    show (5 : ZMod 8) = (5 : ℕ) by rfl, show (7 : ZMod 8) = (7 : ℕ) by rfl,
    stdAddChar_zmod_eight_natCast]
  set ζ := exp (π * I / 4)
  have hζ2 : ζ ^ 2 = I := sq_exp_pi_mul_I_div_four
  have hζ4 : ζ ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hζ2, I_sq]
  rw [pow_one, show ζ ^ 3 = ζ ^ 2 * ζ by ring, show ζ ^ 5 = ζ ^ 4 * ζ by ring,
    show ζ ^ 7 = ζ ^ 4 * (ζ ^ 2 * ζ) by ring, hζ2, hζ4, ← exp_pi_mul_I_div_four]; ring

/-- Exact Gauss sum of the even primitive quadratic character `χ₈` modulo `8`:
`∑ x : ZMod 8, χ₈ x * stdAddChar x = 2 * Real.sqrt 2`. -/
theorem sum_χ₈_mul_stdAddChar :
    ∑ x : ZMod 8, (ZMod.χ₈ x : ℂ) * ZMod.stdAddChar x = 2 * (Real.sqrt 2 : ℂ) := by
  trans ∑ x ∈ range 8, (ZMod.χ₈ x : ℂ) * ZMod.stdAddChar (x : ZMod 8)
  · rw [← ZMod.sum_val_eq_sum_range]; simp_rw [ZMod.natCast_zmod_val]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show ZMod.χ₈ 0 = 0 by decide, show ZMod.χ₈ 1 = 1 by decide, show ZMod.χ₈ 2 = 0 by decide,
    show ZMod.χ₈ 3 = -1 by decide, show ZMod.χ₈ 4 = 0 by decide, show ZMod.χ₈ 5 = -1 by decide,
    show ZMod.χ₈ 6 = 0 by decide, show ZMod.χ₈ 7 = 1 by decide, Int.cast_zero, zero_mul, add_zero]
  rw [sum_mod_eight_odd_stdAddChar]; push_cast; ring_nf; rw [I_sq]; ring

/-- Exact Gauss sum of the odd primitive quadratic character `χ₈'` modulo `8`:
`∑ x : ZMod 8, χ₈' x * stdAddChar x = 2 * Real.sqrt 2 * I`. -/
theorem sum_χ₈'_mul_stdAddChar :
    ∑ x : ZMod 8, (ZMod.χ₈' x : ℂ) * ZMod.stdAddChar x =
      2 * (Real.sqrt 2 : ℂ) * Complex.I := by
  trans ∑ x ∈ range 8, (ZMod.χ₈' x : ℂ) * ZMod.stdAddChar (x : ZMod 8)
  · rw [← ZMod.sum_val_eq_sum_range]; simp_rw [ZMod.natCast_zmod_val]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    show ZMod.χ₈' 0 = 0 by decide, show ZMod.χ₈' 1 = 1 by decide, show ZMod.χ₈' 2 = 0 by decide,
    show ZMod.χ₈' 3 = 1 by decide, show ZMod.χ₈' 4 = 0 by decide, show ZMod.χ₈' 5 = -1 by decide,
    show ZMod.χ₈' 6 = 0 by decide, show ZMod.χ₈' 7 = -1 by decide, Int.cast_zero, zero_mul,
    add_zero]
  rw [sum_mod_eight_odd_stdAddChar]; push_cast; ring_nf; rw [I_sq]; ring

private lemma sum_mulChar_mul_jacobiSym_mul_stdAddChar {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) (ψ : MulChar (ZMod m₁) ℤ) :
    ∑ x : ZMod (m₁ * m₂), (ψ x.val : ℂ) * (jacobiSym x.val m₂ : ℂ) * ZMod.stdAddChar x =
      ((ψ m₂ : ℂ) * ∑ x₁ : ZMod m₁, (ψ x₁ : ℂ) * ZMod.stdAddChar x₁) *
      ((jacobiSym m₁ m₂ : ℂ) * ∑ x₂ : ZMod m₂, (jacobiSym x₂.val m₂ : ℂ) * ZMod.stdAddChar x₂) := by
  convert sum_crt_factorization hcop (fun n ↦ (ψ n : ℂ)) (fun p ↦ ?_) using 3
  · simp
  · rw [← map_natCast (ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)), ZMod.natCast_zmod_val,
      castHom_fst_crtCrossMap, ZMod.natCast_zmod_val, map_mul, Int.cast_mul]

end ZMod

namespace Int

/-! ### Four-branch classification of fundamental discriminants -/

/-- Every fundamental discriminant satisfies `D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4]`. -/
theorem IsFundamentalDiscr.modEq_four {D : ℤ} (hD : D.IsFundamentalDiscr) :
    D ≡ 0 [ZMOD 4] ∨ D ≡ 1 [ZMOD 4] :=
  hD.emod_four_eq_zero_or_one.imp
    (fun h ↦ Int.modEq_zero_iff_dvd.mpr (Int.dvd_of_emod_eq_zero h)) id

private lemma odd_and_eq_oddPrimeDiscriminant_natAbs {d : ℤ} (hd : d % 4 = 1) :
    Odd d.natAbs ∧ d = TauCeti.Multiquadratic.oddPrimeDiscriminant d.natAbs := by
  rcases Int.natAbs_eq d with h | h
  · exact ⟨Nat.odd_iff.mpr (by omega),
      h.trans (TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one (by omega)).symm⟩
  · exact ⟨Nat.odd_iff.mpr (by omega),
      h.trans (TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three (by omega)).symm⟩

/-- **Classification of fundamental discriminants into four signed odd-squarefree forms.** Every
fundamental discriminant `D` takes one of the forms `D₀`, `-4 * D₀`, `8 * D₀`, or `-8 * D₀`, where
`D₀ = oddPrimeDiscriminant m` for an odd squarefree natural number `m`. -/
theorem IsFundamentalDiscr.exists_odd_squarefree_cases {D : ℤ} (hD : D.IsFundamentalDiscr) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧
      (D = TauCeti.Multiquadratic.oddPrimeDiscriminant m ∨
        D = -4 * TauCeti.Multiquadratic.oddPrimeDiscriminant m ∨
        D = 8 * TauCeti.Multiquadratic.oddPrimeDiscriminant m ∨
        D = -8 * TauCeti.Multiquadratic.oddPrimeDiscriminant m) := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hD1, hDsf⟩ | ⟨hD0, hDsf, hD23⟩
  · obtain ⟨hodd, heq⟩ := odd_and_eq_oddPrimeDiscriminant_natAbs hD1
    exact ⟨D.natAbs, hodd, Int.squarefree_natAbs.mpr hDsf, Or.inl heq⟩
  · set d := D / 4
    have hD_eq : D = 4 * d := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hD0)).symm
    rcases hD23 with hd2 | hd3
    · set e := d / 2
      have hd_eq : d = 2 * e := by omega
      have he_sf : Squarefree e := (hd_eq ▸ hDsf).of_mul_right
      rcases (by omega : e % 4 = 1 ∨ (-e) % 4 = 1) with he1 | hne1
      · obtain ⟨hodd, he_eq⟩ := odd_and_eq_oddPrimeDiscriminant_natAbs he1
        refine ⟨e.natAbs, hodd, Int.squarefree_natAbs.mpr he_sf, Or.inr (Or.inr (Or.inl ?_))⟩
        linear_combination hD_eq + 4 * hd_eq + 8 * he_eq
      · obtain ⟨hodd, hne_eq⟩ := odd_and_eq_oddPrimeDiscriminant_natAbs hne1
        rw [Int.natAbs_neg] at hodd hne_eq
        refine ⟨e.natAbs, hodd, Int.squarefree_natAbs.mpr he_sf, Or.inr (Or.inr (Or.inr ?_))⟩
        linear_combination hD_eq + 4 * hd_eq - 8 * hne_eq
    · have hnd1 : (-d) % 4 = 1 := by omega
      obtain ⟨hodd, hnd_eq⟩ := odd_and_eq_oddPrimeDiscriminant_natAbs hnd1
      rw [Int.natAbs_neg] at hodd hnd_eq
      refine ⟨d.natAbs, hodd, Int.squarefree_natAbs.mpr hDsf, Or.inr (Or.inl ?_)⟩
      linear_combination hD_eq - 4 * hnd_eq

end Int

namespace TauCeti

open Complex Finset TauCeti.Multiquadratic

/-! ### Cohen's exact Gauss sum theorem for fundamental discriminants -/

private lemma kroneckerSym_oddPrimeDiscriminant_eq_jacobiSym {m : ℕ} (hm : Odd m) (n : ℤ) :
    kroneckerSym (oddPrimeDiscriminant m) n = jacobiSym n m := by
  have hm4 : oddPrimeDiscriminant m ≡ 1 [ZMOD 4] :=
    oddPrimeDiscriminant_mod_four_eq_one_iff.mpr hm
  rw [kroneckerSym_eq_jacobiSym_natAbs hm4 n, oddPrimeDiscriminant_natAbs]

private lemma neg_one_pow_mul_I_mul_I_pow_mod_two (r : ℕ) :
    (-1 : ℂ) ^ r * I * I ^ (r % 2) = I ^ ((r + 1) % 2) := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega, pow_mul, neg_one_sq,
      one_pow, pow_zero, pow_one, one_mul, mul_one]
  · rw [show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1 + 1) % 2 = 0 by omega, pow_add,
      pow_mul, neg_one_sq, one_pow, one_mul, pow_one, pow_zero]
    ring_nf; rw [I_sq]; ring

private lemma ofReal_sqrt_eight_mul (m : ℕ) :
    (Real.sqrt (8 * m : ℕ) : ℂ) = 2 * (Real.sqrt 2 : ℂ) * (Real.sqrt m : ℂ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show ((8 : ℕ) : ℝ) = 2 ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two, ofReal_mul, ofReal_mul, ofReal_ofNat]

private lemma sum_kroneckerSym_oddPrimeDiscriminant {m : ℕ} [NeZero m] (hm : Odd m)
    (hsf : Squarefree m) :
    ∑ x : ZMod m, (kroneckerSym (oddPrimeDiscriminant m) x.val : ℂ) * ZMod.stdAddChar x =
      (oddPrimeDiscriminant m : ℂ) ^ (1 / 2 : ℂ) := by
  simp_rw [kroneckerSym_oddPrimeDiscriminant_eq_jacobiSym hm,
    ZMod.sum_jacobiSym_mul_stdAddChar_of_squarefree hm hsf,
    ZMod.quadGaussSum_one_of_odd_eq_oddPrimeDiscriminant_cpow hm]

private lemma sum_kroneckerSym_even_mul {c : ℤ} {q : ℕ} [NeZero q] {m : ℕ} [NeZero (q * m)]
    (hc : c ≠ 0) (hm : Odd m) (hsf : Squarefree m) (hcop : Nat.Coprime q m)
    (ψ : MulChar (ZMod q) ℤ) (hψ : ∀ n : ℕ, kroneckerSym c n = ψ n) :
    ∑ x : ZMod (q * m),
        (kroneckerSym (c * oddPrimeDiscriminant m) x.val : ℂ) * ZMod.stdAddChar x =
      ((ψ m : ℂ) * ∑ x₁ : ZMod q, (ψ x₁ : ℂ) * ZMod.stdAddChar x₁) *
        ((jacobiSym q m : ℂ) * (I ^ ((m - 1) / 2 % 2) * (Real.sqrt m : ℂ))) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hD0_ne : oddPrimeDiscriminant m ≠ 0 := oddPrimeDiscriminant_ne_zero.mpr hm.pos.ne'
  have hterm (x : ZMod (q * m)) :
      kroneckerSym (c * oddPrimeDiscriminant m) x.val = ψ x.val * jacobiSym x.val m := by
    rw [kroneckerSym_mul_left hc hD0_ne, hψ, kroneckerSym_oddPrimeDiscriminant_eq_jacobiSym hm]
  simp_rw [hterm, Int.cast_mul]
  rw [ZMod.sum_mulChar_mul_jacobiSym_mul_stdAddChar hcop ψ,
    ZMod.sum_jacobiSym_mul_stdAddChar_of_squarefree hm hsf,
    ZMod.quadGaussSum_one_of_odd_eq_I_pow hm]

private lemma sum_kroneckerSym_neg_four_mul {m : ℕ} [NeZero (4 * m)] (hm : Odd m)
    (hsf : Squarefree m) :
    ∑ x : ZMod (4 * m),
        (kroneckerSym (-4 * oddPrimeDiscriminant m) x.val : ℂ) * ZMod.stdAddChar x =
      ((-4 * oddPrimeDiscriminant m : ℤ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [sum_kroneckerSym_even_mul (by norm_num) hm hsf ((Nat.coprime_two_left.mpr hm).pow_left 2)
      ZMod.χ₄ (fun n ↦ by
        rw [← fundamentalDiscriminantChar_intCast isPrimeDiscriminant_neg_four.isFundamentalDiscr,
          fundamentalDiscriminantChar_neg_four, Int.cast_natCast]),
    ZMod.sum_χ₄_mul_stdAddChar, show jacobiSym (4 : ℕ) m = 1 from jacobiSym.at_four hm,
    Int.cast_mul]
  have hχ4 : ZMod.χ₄ (m : ZMod 4) = (-1 : ℤ) ^ ((m - 1) / 2) := by
    rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm)]; obtain ⟨r, rfl⟩ := hm; congr 1; omega
  have hcast : ((-4 : ℤ) : ℂ) * (oddPrimeDiscriminant m : ℂ) =
      (-1 : ℂ) ^ ((m - 1) / 2 + 1) * ((4 * m : ℕ) : ℂ) := by
    rw [oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hm]; push_cast; ring
  have hsqrt : (Real.sqrt (4 * m : ℕ) : ℂ) = 2 * (Real.sqrt m : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by positivity), show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, ofReal_mul, ofReal_ofNat]
  rw [hχ4, hcast, ZMod.cpow_half_neg_one_pow_mul_natCast, hsqrt]; push_cast
  linear_combination 2 * (Real.sqrt m : ℂ) * neg_one_pow_mul_I_mul_I_pow_mod_two ((m - 1) / 2)

private lemma sum_kroneckerSym_eight_mul {m : ℕ} [NeZero (8 * m)] (hm : Odd m)
    (hsf : Squarefree m) :
    ∑ x : ZMod (8 * m),
        (kroneckerSym (8 * oddPrimeDiscriminant m) x.val : ℂ) * ZMod.stdAddChar x =
      ((8 * oddPrimeDiscriminant m : ℤ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [sum_kroneckerSym_even_mul (by norm_num) hm hsf ((Nat.coprime_two_left.mpr hm).pow_left 3)
      ZMod.χ₈ (fun n ↦ by
        rw [← fundamentalDiscriminantChar_intCast isPrimeDiscriminant_eight.isFundamentalDiscr,
          fundamentalDiscriminantChar_eight, Int.cast_natCast]),
    ZMod.sum_χ₈_mul_stdAddChar, Int.cast_mul]
  have hj8 : jacobiSym (8 : ℕ) m = ZMod.χ₈ (m : ZMod 8) := by
    rw [show ((8 : ℕ) : ℤ) = 2 * 4 by ring, jacobiSym.mul_left, jacobiSym.at_two hm,
      jacobiSym.at_four hm, mul_one]
  have hsq : (ZMod.χ₈ (m : ZMod 8) : ℂ) * (ZMod.χ₈ (m : ZMod 8) : ℂ) = 1 := by
    norm_cast; rw [← jacobiSym.at_two hm, ← sq]
    exact jacobiSym.sq_one (Nat.coprime_two_left.mpr hm)
  have hcast : ((8 : ℤ) : ℂ) * (oddPrimeDiscriminant m : ℂ) =
      (-1 : ℂ) ^ ((m - 1) / 2) * ((8 * m : ℕ) : ℂ) := by
    rw [oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hm]; push_cast; ring
  rw [hj8, hcast, ZMod.cpow_half_neg_one_pow_mul_natCast, ofReal_sqrt_eight_mul]
  linear_combination 2 * (Real.sqrt 2 : ℂ) * I ^ (((m - 1) / 2) % 2) * (Real.sqrt m : ℂ) * hsq

private lemma sum_kroneckerSym_neg_eight_mul {m : ℕ} [NeZero (8 * m)] (hm : Odd m)
    (hsf : Squarefree m) :
    ∑ x : ZMod (8 * m),
        (kroneckerSym (-8 * oddPrimeDiscriminant m) x.val : ℂ) * ZMod.stdAddChar x =
      ((-8 * oddPrimeDiscriminant m : ℤ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [sum_kroneckerSym_even_mul (by norm_num) hm hsf ((Nat.coprime_two_left.mpr hm).pow_left 3)
      ZMod.χ₈' (fun n ↦ by
        rw [← fundamentalDiscriminantChar_intCast isPrimeDiscriminant_neg_eight.isFundamentalDiscr,
          fundamentalDiscriminantChar_neg_eight, Int.cast_natCast]),
    ZMod.sum_χ₈'_mul_stdAddChar, Int.cast_mul]
  have hj8 : jacobiSym (8 : ℕ) m = jacobiSym 2 m := by
    rw [show ((8 : ℕ) : ℤ) = 2 * 4 by ring, jacobiSym.mul_left, jacobiSym.at_four hm, mul_one]
  have hχ8' : ZMod.χ₈' (m : ZMod 8) = (-1 : ℤ) ^ ((m - 1) / 2) * jacobiSym 2 m := by
    rw [← jacobiSym.at_neg_two hm, show (-2 : ℤ) = -1 * 2 by ring, jacobiSym.mul_left,
      jacobiSym.at_neg_one hm, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hm)]
    obtain ⟨r, rfl⟩ := hm; congr 2; omega
  have hsq : (jacobiSym 2 m : ℂ) * (jacobiSym 2 m : ℂ) = 1 := by
    norm_cast; rw [← sq]; exact jacobiSym.sq_one (Nat.coprime_two_left.mpr hm)
  have hcast : ((-8 : ℤ) : ℂ) * (oddPrimeDiscriminant m : ℂ) =
      (-1 : ℂ) ^ ((m - 1) / 2 + 1) * ((8 * m : ℕ) : ℂ) := by
    rw [oddPrimeDiscriminant_eq_neg_one_pow_pred_div_two_mul hm]; push_cast; ring
  rw [hj8, hχ8', hcast, ZMod.cpow_half_neg_one_pow_mul_natCast, ofReal_sqrt_eight_mul]
  push_cast; linear_combination 2 * (Real.sqrt 2 : ℂ) * (Real.sqrt m : ℂ) *
      ((-1 : ℂ) ^ ((m - 1) / 2) * I * I ^ (((m - 1) / 2) % 2) * hsq +
        neg_one_pow_mul_I_mul_I_pow_mod_two ((m - 1) / 2))

private lemma sum_kroneckerSym_stdAddChar_congr {D : ℤ} {M : ℕ} [NeZero D.natAbs] [NeZero M]
    (hM : D.natAbs = M) :
    (∑ x : ZMod D.natAbs, (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar x) =
      ∑ x : ZMod M, (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar x := by subst hM; congr

/-- **Cohen's Gauss sum theorem (explicit sum form).** For every fundamental discriminant `D`,
`∑ x : ZMod D.natAbs, (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar x = (D : ℂ) ^ (1 / 2 : ℂ)`. -/
theorem sum_kroneckerSym_mul_stdAddChar_of_isFundamentalDiscr {D : ℤ}
    (hD : D.IsFundamentalDiscr) :
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
    ∑ x : ZMod D.natAbs, (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar x =
      (D : ℂ) ^ (1 / 2 : ℂ) := by
  intro _
  obtain ⟨m, hm, hsf, hcase⟩ := hD.exists_odd_squarefree_cases
  have : NeZero m := ⟨hm.pos.ne'⟩
  have hnat (c : ℤ) (k : ℕ) (hk : c.natAbs = k) : (c * oddPrimeDiscriminant m).natAbs = k * m := by
    rw [Int.natAbs_mul, oddPrimeDiscriminant_natAbs, hk]
  rcases hcase with rfl | rfl | rfl | rfl
  · rw [sum_kroneckerSym_stdAddChar_congr (oddPrimeDiscriminant_natAbs m),
      sum_kroneckerSym_oddPrimeDiscriminant hm hsf]
  · rw [sum_kroneckerSym_stdAddChar_congr (hnat (-4) 4 rfl), sum_kroneckerSym_neg_four_mul hm hsf]
  · rw [sum_kroneckerSym_stdAddChar_congr (hnat 8 8 rfl), sum_kroneckerSym_eight_mul hm hsf]
  · rw [sum_kroneckerSym_stdAddChar_congr (hnat (-8) 8 rfl), sum_kroneckerSym_neg_eight_mul hm hsf]

/-- **Cohen's Gauss sum theorem (`gaussSum` form).** For every fundamental discriminant `D`,
`gaussSum (kroneckerChar ℂ D hD.modEq_four hD.ne_zero) ZMod.stdAddChar = (D : ℂ) ^ (1 / 2 : ℂ)`.
-/
theorem gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr {D : ℤ}
    (hD : D.IsFundamentalDiscr) :
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
    gaussSum (kroneckerChar ℂ D hD.modEq_four hD.ne_zero) ZMod.stdAddChar =
      (D : ℂ) ^ (1 / 2 : ℂ) := by
  intro _; rw [gaussSum]; simp_rw [kroneckerChar_apply]
  exact sum_kroneckerSym_mul_stdAddChar_of_isFundamentalDiscr hD

/-- For a fundamental discriminant `D`, its Kronecker character valued in any characteristic-zero
commutative ring `R` is primitive of conductor `|D|`. -/
theorem isPrimitive_kroneckerChar_of_isFundamentalDiscr {R : Type*} [CommRing R] [CharZero R]
    {D : ℤ} (hD : D.IsFundamentalDiscr) :
    (kroneckerChar R D hD.modEq_four hD.ne_zero).IsPrimitive := by
  have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
  have heq : kroneckerChar R D hD.modEq_four hD.ne_zero =
      (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom R) := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [kroneckerChar_intCast, MulChar.ringHomComp_apply, Int.coe_castRingHom,
      fundamentalDiscriminantChar_intCast]
  rw [heq]
  exact (DirichletCharacter.isPrimitive_ringHomComp_iff _ _ Int.cast_injective).mpr
    (isPrimitive_fundamentalDiscriminantChar hD)

/-- **General shift formula for the Kronecker Gauss sum of a fundamental discriminant.** For every
fundamental discriminant `D` and every integer `a : ℤ` (whether or not `a` is coprime to `|D|`),
`∑ x : ZMod D.natAbs, (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar (a * x) =
  (kroneckerSym D a : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ)`. -/
theorem sum_kroneckerSym_mul_stdAddChar_mul_of_isFundamentalDiscr {D : ℤ}
    (hD : D.IsFundamentalDiscr) (a : ℤ) :
    have : NeZero D.natAbs := ⟨Int.natAbs_ne_zero.mpr hD.ne_zero⟩
    ∑ x : ZMod D.natAbs,
        (kroneckerSym D x.val : ℂ) * ZMod.stdAddChar ((a : ZMod D.natAbs) * x) =
      (kroneckerSym D a : ℂ) * (D : ℂ) ^ (1 / 2 : ℂ) := by
  intro _
  let χ := kroneckerChar ℂ D hD.modEq_four hD.ne_zero
  have hprim : χ.IsPrimitive := isPrimitive_kroneckerChar_of_isFundamentalDiscr hD
  have hquad : χ.IsQuadratic := kroneckerChar_isQuadratic hD.modEq_four hD.ne_zero
  have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (a : ZMod D.natAbs)
  rw [hquad.inv, gaussSum_kroneckerChar_stdAddChar_of_isFundamentalDiscr hD,
    kroneckerChar_intCast] at hshift
  rw [← hshift, gaussSum]
  exact sum_congr rfl fun x _ ↦ by rw [kroneckerChar_apply, AddChar.mulShift_apply]

end TauCeti
