module

public import PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Level-Two Finite Multiple Zeta Values on Two-One-Two Block Indices

This module establishes the Hessami Pilehrood--Hessami Pilehrood--Tauraso evaluation of level-two
finite multiple zeta values on block indices $(\{2\}^a, 1, \{2\}^b)$
(Kh. Hessami Pilehrood, T. Hessami Pilehrood, and R. Tauraso, *New properties of multiple harmonic
sums modulo $p$ and $p$-analogues of Leshchiner's series*, Trans. Amer. Math. Soc. **366** (6)
(2014), 3131--3159, Theorem 5.4), both modulo primes and in the Kontsevich--Kaneko--Zagier ring
$\mathcal{A}$:

1. **Combinatorial polynomial identity and generating kernel evaluation**: an exact identity in
   $\mathbb{Z}[X]$ yields the binomial summation
   $\sum_{n=\max(1,b)}^{a} (-1)^{n-1} \binom{a+n-1}{2n-1} \binom{2n}{n+b} = 2(-1)^{a-1}$ for
   $b < a$, and hence evaluates the rational generating kernel
   $\sum_{n=1}^{N} n^{-1} \prod_{j=1}^{n-1}(1 - a^2/j^2) \prod_{l=n+1}^{N}(1 - b^2/l^2)$ over any
   field $K$ in which $1, \dots, 2N$ are nonzero.
2. **Quadratic Lagrange interpolation modulo $p$ and double-sum reduction**: for every odd prime
   $p$ and $N = (p - 1)/2$, an explicit degree-$(N - 1)$ interpolation basis on the quadratic
   residues $\{1^2, \dots, N^2\} \subset \mathbb{Z}/p\mathbb{Z}$ extracts the $(a, b)$-coefficient
   of the two-variable generating polynomial, expressing
   $(-1)^{a+b} H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(\{2\}^a, 1, \{2\}^b)$ as an alternating
   double sum.
3. **Euler-polynomial reduction and block-index theorem**: applying the Euler-polynomial difference
   equation, $p$-integrality of Bernoulli numbers $B_j$ ($j < p - 1$), even-weight vanishing of
   half-range harmonic sums, and Lehmer's congruence yields
   $$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(\{2\}^a, 1, \{2\}^b)
     = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
       H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(2a + 2b + 1)$$
   in $\mathbb{Z}/p\mathbb{Z}$ for every prime $p > 2a + 2b + 2$, lifting unconditionally to
   $$\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)
     = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
       \zeta_{\mathcal{A}}^{(2)}(2a + 2b + 1)$$
   in $\mathcal{A}$ for all $a, b \in \mathbb{N}$, together with concrete evaluation and sharpness
   witnesses at $p = 5$ and $p = 3$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `MultipleZeta.sum_neg_one_pow_choose_mul_choose_eq`: alternating binomial identity
  $\sum_{n=\max(1,b)}^a (-1)^{n-1} \binom{a+n-1}{2n-1} \binom{2n}{n+b} = 2(-1)^{a-1}$ for $b < a$.
- `MultipleZeta.eval_blockGeneratingKernel`: closed-form evaluation of the block generating kernel
  at $(a^2, b^2)$ over any field $K$ in which $1, \dots, 2N$ are nonzero.
- `MultipleZeta.coeff_eq_neg_two_mul_sum_eval_sq_zmod`: quadratic-residue coefficient extraction
  for polynomials of degree $< (p - 1)/2$ over $\mathbb{Z}/p\mathbb{Z}$.
- `MultipleZeta.truncatedMultipleHarmonicList_half_zmod_block_eq_double_sum`:
  double-sum representation of $H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(\{2\}^a, 1, \{2\}^b)$.
- `MultipleZeta.truncatedMultipleHarmonicSum_half_zmod_replicate_two_one_replicate_two`:
  Hessami Pilehrood--Hessami Pilehrood--Tauraso Theorem 5.4 modulo primes $p > 2a + 2b + 2$.
- `MultipleZeta.finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two`,
  `MultipleZeta.finiteMultipleZetaLevelTwo_replicate_two_one_replicate_two`,
  `MultipleZeta.finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two_eq_bernoulli`:
  unconditional evaluation of $\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)$ in $\mathcal{A}$ in
  list, tuple, and Bernoulli forms.

## References

* Zhenlu Wang, *Refined sum formulas for finite multiple zeta values of level two*,
  arXiv:2609.23562 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MultipleZeta

/-! ### Section 1: Combinatorial Polynomial Identity and Generating Kernel Evaluation -/

section CombinatorialKernel

open Finset Polynomial

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m :=
  map_sum (Polynomial.lcoeff R m) f s

private lemma degree_C_mul_le' {R : Type*} [Semiring R] {c : R} {p : R[X]} :
    (C c * p).degree ≤ p.degree :=
  le_trans (degree_mul_le _ _) (by simpa using add_le_add degree_C_le le_rfl)

private noncomputable def combPolyQ (a : ℕ) : ℤ[X] :=
  ∑ n ∈ Icc 1 a,
    C (((a + n - 1).choose (2 * n - 1) : ℕ) : ℤ) * (X ^ 2 - 1) ^ (2 * n) * X ^ (2 * (a - n))

private noncomputable def combPolyR (a : ℕ) : ℤ[X] :=
  if a = 0 then 0
  else X ^ (4 * a) + 1 + 2 * ∑ k ∈ Icc 1 (2 * a - 1), C ((-1 : ℤ) ^ k) * X ^ (2 * k)

private lemma choose_two_step_int (a : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (((a + 2 + n - 1).choose (2 * n - 1) : ℕ) : ℤ) +
        (((a + n - 1).choose (2 * n - 1) : ℕ) : ℤ) =
      (if n = 1 then (0 : ℤ) else (((a + n - 1).choose (2 * n - 3) : ℕ) : ℤ)) +
        2 * (((a + 1 + n - 1).choose (2 * n - 1) : ℕ) : ℤ) := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · simp only [↓reduceIte, zero_add]
    have h1 : (a + 2 + 1 - 1).choose 1 = a + 2 := by simp
    have h2 : (a + 1 - 1).choose 1 = a := by simp
    have h3 : (a + 1 + 1 - 1).choose 1 = a + 1 := by simp
    rw [h1, h2, h3]; push_cast; ring
  · rw [ite_eq_right (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set M : ℕ := a + m + 1
    set K : ℕ := 2 * m + 1
    rw [show a + (m + 2) - 1 = M by omega, show a + 1 + (m + 2) - 1 = M + 1 by omega,
      show a + 2 + (m + 2) - 1 = M + 2 by omega, show 2 * (m + 2) - 3 = K by omega,
      show 2 * (m + 2) - 1 = K + 2 by omega]
    have hp1 := Nat.choose_succ_succ (M + 1) (K + 1)
    have hp2 := Nat.choose_succ_succ M K
    have hp3 := Nat.choose_succ_succ M (K + 1)
    simp only [Nat.succ_eq_add_one, show K + 1 + 1 = K + 2 by omega,
      show M + 1 + 1 = M + 2 by omega] at hp1 hp2 hp3
    have hnat : (M + 2).choose (K + 2) + M.choose (K + 2) =
        M.choose K + 2 * (M + 1).choose (K + 2) := by omega
    exact_mod_cast hnat

private lemma combPolyQ_recurrence (a : ℕ) :
    combPolyQ (a + 2) + X ^ 4 * combPolyQ a = (X ^ 4 + 1) * combPolyQ (a + 1) := by
  rw [show (X ^ 4 + 1 : ℤ[X]) = (X ^ 2 - 1) ^ 2 + 2 * X ^ 2 by ring, add_mul]
  have hshift : ∀ m ≤ a + 2,
      X ^ (2 * (a + 2 - m)) * combPolyQ m =
        ∑ n ∈ Icc 1 (a + 2),
          C (((m + n - 1).choose (2 * n - 1) : ℕ) : ℤ) * (X ^ 2 - 1) ^ (2 * n) *
            X ^ (2 * (a + 2 - n)) := fun m hm ↦ by
    rw [combPolyQ, Finset.mul_sum, ← Finset.sum_subset (Icc_subset_Icc_right hm)
      (fun n hn hnm ↦ by rw [mem_Icc] at hn hnm; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [show (X : ℤ[X]) ^ (2 * (a + 2 - n)) = X ^ (2 * (a + 2 - m)) * X ^ (2 * (m - n)) by
      rw [← pow_add]; congr 1; have := (mem_Icc.mp hn).2; omega]; ring
  have hX4 : X ^ 4 * combPolyQ a =
      ∑ n ∈ Icc 1 (a + 2),
        C (((a + n - 1).choose (2 * n - 1) : ℕ) : ℤ) * (X ^ 2 - 1) ^ (2 * n) *
          X ^ (2 * (a + 2 - n)) := by
    simpa [show 2 * (a + 2 - a) = 4 by omega] using hshift a (by omega)
  have h2X2 : 2 * X ^ 2 * combPolyQ (a + 1) =
      ∑ n ∈ Icc 1 (a + 2),
        C (2 * (((a + 1 + n - 1).choose (2 * n - 1) : ℕ) : ℤ)) * (X ^ 2 - 1) ^ (2 * n) *
          X ^ (2 * (a + 2 - n)) := by
    have h1 := hshift (a + 1) (by omega)
    rw [show 2 * (a + 2 - (a + 1)) = 2 by omega] at h1
    rw [mul_assoc, h1, Finset.mul_sum]
    exact sum_congr rfl fun n _ ↦ by rw [map_mul, map_ofNat]; ring
  have hsq : (X ^ 2 - 1) ^ 2 * combPolyQ (a + 1) =
      ∑ n ∈ Icc 1 (a + 2),
        C (if n = 1 then (0 : ℤ) else (((a + n - 1).choose (2 * n - 3) : ℕ) : ℤ)) *
          (X ^ 2 - 1) ^ (2 * n) * X ^ (2 * (a + 2 - n)) := by
    rw [combPolyQ, Finset.mul_sum,
      show Icc 1 (a + 2) = insert 1 (Icc 2 (a + 2)) by
        ext x; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    simp only [↓reduceIte, map_zero, zero_mul, zero_add]
    refine sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ by rw [mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ ⟨n - 1, mem_Icc.mpr ⟨by have := (mem_Icc.mp hn).1; omega,
        by have := (mem_Icc.mp hn).2; omega⟩, by have := (mem_Icc.mp hn).1; omega⟩)
      fun m hm ↦ ?_
    rw [mem_Icc] at hm
    rw [ite_eq_right (by omega), show a + 1 + m - 1 = a + (m + 1) - 1 by omega,
      show 2 * m - 1 = 2 * (m + 1) - 3 by omega, show a + 1 - m = a + 2 - (m + 1) by omega,
      show (X ^ 2 - 1 : ℤ[X]) ^ (2 * (m + 1)) = (X ^ 2 - 1) ^ 2 * (X ^ 2 - 1) ^ (2 * m) by
        rw [← pow_add]; congr 1; omega]
    ring
  rw [hX4, h2X2, hsq, combPolyQ, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  have hC := congr_arg (C (R := ℤ)) (choose_two_step_int a (mem_Icc.mp hn).1)
  simp only [map_add] at hC
  linear_combination (X ^ 2 - 1) ^ (2 * n) * X ^ (2 * (a + 2 - n)) * hC

private lemma combPolyR_mul_X_sq_add_one {a : ℕ} (ha : 1 ≤ a) :
    (X ^ 2 + 1) * combPolyR a = (X ^ 2 - 1) * (X ^ (4 * a) - 1) := by
  rw [combPolyR, ite_eq_right (by omega)]
  have htel : ∀ m : ℕ,
      (X ^ 2 + 1) * (∑ k ∈ Icc 1 m, C ((-1 : ℤ) ^ k) * X ^ (2 * k)) =
        C ((-1 : ℤ) ^ m) * X ^ (2 * m + 2) - X ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega), mul_add, ih,
        show C ((-1 : ℤ) ^ (m + 1)) = -C ((-1 : ℤ) ^ m) by rw [pow_succ, mul_neg, mul_one, map_neg],
        show (X : ℤ[X]) ^ (2 * (m + 1) + 2) = X ^ 2 * X ^ (2 * (m + 1)) by
          rw [← pow_add]; congr 1; omega]
      change _ = -C ((-1 : ℤ) ^ m) * (X ^ 2 * X ^ (2 * m + 2)) - X ^ 2
      ring
  have hodd : (-1 : ℤ) ^ (2 * a - 1) = -1 := by
    rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [mul_add, ← mul_assoc, mul_comm (X ^ 2 + 1) 2, mul_assoc 2, htel, hodd,
    show 2 * (2 * a - 1) + 2 = 4 * a by omega, map_neg, map_one]
  ring

private lemma combPolyR_recurrence {a : ℕ} (ha : 1 ≤ a) :
    combPolyR (a + 2) + X ^ 4 * combPolyR a = (X ^ 4 + 1) * combPolyR (a + 1) := by
  have hne : (X ^ 2 + 1 : ℤ[X]) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (eval 0) h; simp at h0
  apply mul_left_cancel₀ hne
  have h1 := combPolyR_mul_X_sq_add_one (a := a + 2) (by omega)
  have h2 := combPolyR_mul_X_sq_add_one (a := a + 1) (by omega)
  have h3 := combPolyR_mul_X_sq_add_one (a := a) ha
  have hx1 : (X : ℤ[X]) ^ (4 * (a + 2)) = X ^ 4 * X ^ (4 * (a + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hx2 : (X : ℤ[X]) ^ (4 * (a + 1)) = X ^ 4 * X ^ (4 * a) := by
    rw [← pow_add]; congr 1; omega
  linear_combination h1 + X ^ 4 * h3 - (X ^ 4 + 1) * h2 +
    (X ^ 2 - 1) * (hx1 - X ^ 4 * hx2)

private lemma combPolyQ_eq_combPolyR {a : ℕ} (ha : 1 ≤ a) : combPolyQ a = combPolyR a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rcases a with _ | a
    · omega
    · rcases a with _ | a
      · simp only [combPolyQ, combPolyR, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Icc_self, sum_singleton]
        norm_num; ring
      · rcases a with _ | a
        · simp only [combPolyQ, combPolyR, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [show Icc 1 2 = {1, 2} by decide, show Icc 1 3 = {1, 2, 3} by decide]
          simp only [sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
            sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
            sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), sum_singleton]
          norm_num [Nat.choose]; ring
        · have hQ := combPolyQ_recurrence (a + 1)
          have hR := combPolyR_recurrence (a := a + 1) (by omega)
          rw [ih (a + 1) (by omega) (by omega), ih (a + 2) (by omega) (by omega)] at hQ
          linear_combination hQ - hR

private lemma coeff_X_sq_sub_one_pow_mul_X_pow (a b n : ℕ) (hn : n ≤ a) :
    ((X ^ 2 - 1 : ℤ[X]) ^ (2 * n) * X ^ (2 * (a - n))).coeff (2 * a + 2 * b) =
      (-1 : ℤ) ^ (n + b) * ((2 * n).choose (n + b) : ℤ) := by
  have hexp : (X ^ 2 - 1 : ℤ[X]) ^ (2 * n) =
      ∑ j ∈ range (2 * n + 1), C ((-1 : ℤ) ^ j * ((2 * n).choose j : ℤ)) * X ^ (2 * j) := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsign : (-1 : ℤ) ^ (2 * n - j) = (-1 : ℤ) ^ j := by
      have h1 : (-1 : ℤ) ^ (2 * n - j) * (-1 : ℤ) ^ j = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hj_le, pow_mul, neg_one_sq, one_pow]
      have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-1 : ℤ) ^ j * h1 - (-1 : ℤ) ^ (2 * n - j) * h2
    rw [← pow_mul, show (-1 : ℤ[X]) = C (-1 : ℤ) by simp, ← map_pow, hsign, ← C_eq_natCast,
      map_mul]
    ring
  rw [hexp, Finset.sum_mul, coeff_finset_sum]
  have hterm : ∀ j ∈ range (2 * n + 1),
      (C ((-1 : ℤ) ^ j * ((2 * n).choose j : ℤ)) * X ^ (2 * j) * X ^ (2 * (a - n))).coeff
          (2 * a + 2 * b) =
        if j = n + b then (-1 : ℤ) ^ j * ((2 * n).choose j : ℤ) else 0 := fun j _ ↦ by
    rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow]
    simp only [show 2 * a + 2 * b = 2 * j + 2 * (a - n) ↔ j = n + b by omega,
      mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq']
  split_ifs with hlt
  · rfl
  · rw [mem_range] at hlt
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- **Alternating double-binomial summation identity**: for all integers $0 \le b < a$,
$$\sum_{n=\max(1,b)}^{a} (-1)^{n-1} \binom{a + n - 1}{2n - 1} \binom{2n}{n + b}
  = 2 (-1)^{a - 1}.$$ -/
theorem sum_neg_one_pow_choose_mul_choose_eq {a b : ℕ} (hba : b < a) :
    ∑ n ∈ Icc (max 1 b) a,
        (-1 : ℤ) ^ (n - 1) * ((a + n - 1).choose (2 * n - 1) : ℤ) *
          ((2 * n).choose (n + b) : ℤ) =
      2 * (-1 : ℤ) ^ (a - 1) := by
  have hQ_eq := congr_arg (fun P ↦ P.coeff (2 * a + 2 * b))
    (combPolyQ_eq_combPolyR (a := a) (by omega))
  have hQ_coeff : (combPolyQ a).coeff (2 * a + 2 * b) =
      ∑ n ∈ Icc (max 1 b) a,
        ((a + n - 1).choose (2 * n - 1) : ℤ) *
          ((-1 : ℤ) ^ (n + b) * ((2 * n).choose (n + b) : ℤ)) := by
    rw [combPolyQ, coeff_finset_sum]
    have hsub := sum_subset (Icc_subset_Icc_left (b := a) (le_max_left 1 b))
      (f := fun n ↦ (C (((a + n - 1).choose (2 * n - 1) : ℕ) : ℤ) * (X ^ 2 - 1) ^ (2 * n) *
        X ^ (2 * (a - n))).coeff (2 * a + 2 * b))
      fun n hn hn' ↦ by
        rw [mem_Icc] at hn hn'
        rw [mul_assoc, coeff_C_mul, coeff_X_sq_sub_one_pow_mul_X_pow a b n hn.2,
          Nat.choose_eq_zero_of_lt (show 2 * n < n + b by omega)]
        simp
    rw [← hsub]
    exact sum_congr rfl fun n hn ↦ by
      rw [mul_assoc, coeff_C_mul, coeff_X_sq_sub_one_pow_mul_X_pow a b n (mem_Icc.mp hn).2]
  have hR_coeff : (combPolyR a).coeff (2 * a + 2 * b) = 2 * (-1 : ℤ) ^ (a + b) := by
    rw [combPolyR, ite_eq_right (by omega), coeff_add, coeff_add, coeff_X_pow,
      ite_eq_right (by omega), coeff_one, ite_eq_right (by omega), zero_add, zero_add,
      show (2 : ℤ[X]) = C (2 : ℤ) by simp, coeff_C_mul, coeff_finset_sum]
    have hterm : ∀ k ∈ Icc 1 (2 * a - 1),
        (C ((-1 : ℤ) ^ k) * X ^ (2 * k)).coeff (2 * a + 2 * b) =
          if k = a + b then (-1 : ℤ) ^ k else 0 := fun k _ ↦ by
      rw [coeff_C_mul, coeff_X_pow]
      simp only [show 2 * a + 2 * b = 2 * k ↔ k = a + b by omega, mul_ite, mul_one, mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨by omega, by omega⟩)]
  rw [hQ_coeff, hR_coeff] at hQ_eq
  have hmul := congr_arg ((-1 : ℤ) ^ (b + 1) * ·) hQ_eq
  rw [Finset.mul_sum] at hmul
  have hsign_fn : ∀ t : ℕ, 1 ≤ t → (-1 : ℤ) ^ (b + 1) * (-1 : ℤ) ^ (t + b) = (-1 : ℤ) ^ (t - 1) :=
    fun t ht ↦ by
      rw [← pow_add, show (b + 1) + (t + b) = 2 * (b + 1) + (t - 1) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
  rw [← hsign_fn a (by omega)]
  calc
    ∑ n ∈ Icc (max 1 b) a, (-1 : ℤ) ^ (n - 1) * ((a + n - 1).choose (2 * n - 1) : ℤ) *
        ((2 * n).choose (n + b) : ℤ)
      = ∑ n ∈ Icc (max 1 b) a, (-1 : ℤ) ^ (b + 1) *
          (((a + n - 1).choose (2 * n - 1) : ℤ) *
            ((-1 : ℤ) ^ (n + b) * ((2 * n).choose (n + b) : ℤ))) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [← hsign_fn n (le_trans (le_max_left 1 b) (mem_Icc.mp hn).1)]; ring
    _ = (-1 : ℤ) ^ (b + 1) * (2 * (-1 : ℤ) ^ (a + b)) := hmul
    _ = 2 * ((-1 : ℤ) ^ (b + 1) * (-1 : ℤ) ^ (a + b)) := by ring

private lemma factorial_cast_ne_zero_of_le {K : Type*} [Field K] {M m : ℕ} (hm : m ≤ M)
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : K) ≠ 0) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (hK (m + 1) (by omega) hm) (ih (by omega))

private lemma prod_one_sub_sq_div_Icc_left {K : Type*} [Field K] {M a n : ℕ}
    (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (hna : n ≤ a) (haM : a + n - 1 ≤ M)
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : K) ≠ 0) :
    ∏ j ∈ Icc 1 (n - 1), (1 - (a : K) ^ 2 / (j : K) ^ 2) =
      ((-1 : K) ^ (n - 1) / (a : K)) *
        (((a + n - 1).factorial : K) /
          (((a - n).factorial : K) * (((n - 1).factorial : K) ^ 2))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp only [Nat.sub_self, Icc_eq_empty (by decide : ¬ 1 ≤ 0), prod_empty, pow_zero,
        Nat.add_sub_cancel, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
      have ha_ne : (a : K) ≠ 0 := hK a ha1 (by omega)
      have ha_fac : ((a - 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfac : (a.factorial : K) = (a : K) * ((a - 1).factorial : K) := by
        cases a with | zero => omega | succ a' => simp [Nat.factorial_succ]
      rw [hfac]; field_simp [ha_ne, ha_fac]
    · have ih' := ih (by omega) (by omega) (by omega)
      rw [show n + 1 - 1 = n from rfl] at ih'
      rw [show n + 1 + 1 - 1 = n + 1 by omega, prod_Icc_succ_top (by omega), ih']
      have ha_ne : (a : K) ≠ 0 := hK a ha1 (by omega)
      have hn1_ne : ((n + 1 : ℕ) : K) ≠ 0 := hK (n + 1) (by omega) (by omega)
      have hsub_ne : (a : K) - ((n + 1 : ℕ) : K) ≠ 0 := by
        rw [← Nat.cast_sub (by omega)]; exact hK (a - (n + 1)) (by omega) (by omega)
      have hfn : (n.factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfn1 : ((n + 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfan : ((a - (n + 2)).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfan1 : ((a - (n + 1)).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf1 : ((a + (n + 1 + 1) - 1).factorial : K) =
          ((a : K) + ((n + 1 : ℕ) : K)) * ((a + (n + 1) - 1).factorial : K) := by
        rw [show a + (n + 1 + 1) - 1 = (a + (n + 1) - 1) + 1 by omega, Nat.factorial_succ,
          Nat.cast_mul, show (a + (n + 1) - 1) + 1 = a + (n + 1) by omega, Nat.cast_add]
      have hf2 : ((a - (n + 1)).factorial : K) =
          ((a : K) - ((n + 1 : ℕ) : K)) * ((a - (n + 1 + 1)).factorial : K) := by
        rw [show a - (n + 1) = (a - (n + 1 + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (a - (n + 1 + 1)) + 1 = a - (n + 1) by omega, Nat.cast_sub (by omega)]
      have hf3 : ((n + 1).factorial : K) = ((n + 1 : ℕ) : K) * (n.factorial : K) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hf1, hf2, hf3, pow_succ (-1 : K) n]
      field_simp [ha_ne, hn1_ne, hsub_ne, hfn, hfn1, hfan, hfan1]; ring

private lemma prod_one_sub_sq_div_Icc_right {K : Type*} [Field K] {M N b n : ℕ}
    (hbN : b ≤ N) (hbn : b ≤ n) (hnN : n ≤ N) (hNM : N + b ≤ M)
    (hK : ∀ k : ℕ, 1 ≤ k → k ≤ M → (k : K) ≠ 0) :
    ∏ l ∈ Icc (n + 1) N, (1 - (b : K) ^ 2 / (l : K) ^ 2) =
      ((((N - b).factorial * (N + b).factorial : ℕ) : K) / ((N.factorial : K) ^ 2)) *
        (((n.factorial : K) ^ 2) / (((n - b).factorial : K) * ((n + b).factorial : K))) := by
  induction N with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : n = 0 := by omega
    simp
  | succ N ih =>
    rcases eq_or_lt_of_le hnN with rfl | hlt
    · have hfN : ((N + 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf1 : ((N + 1 - b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf2 : ((N + 1 + b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      rw [Icc_eq_empty (by omega), prod_empty, Nat.cast_mul]; field_simp [hfN, hf1, hf2]
    · rw [prod_Icc_succ_top (by omega), ih (by omega) (by omega) (by omega)]
      have hN1_ne : ((N + 1 : ℕ) : K) ≠ 0 := hK (N + 1) (by omega) (by omega)
      have hfN : (N.factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfN1 : ((N + 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfn1 : ((n - b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hfn2 : ((n + b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_sub : ((N + 1 - b).factorial : K) =
          (((N + 1 : ℕ) : K) - (b : K)) * ((N - b).factorial : K) := by
        rw [show N + 1 - b = (N - b) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (N - b) + 1 = N + 1 - b by omega, Nat.cast_sub (by omega)]
      have hf_add : ((N + 1 + b).factorial : K) =
          (((N + 1 : ℕ) : K) + (b : K)) * ((N + b).factorial : K) := by
        rw [show N + 1 + b = (N + b) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (N + b) + 1 = N + 1 + b by omega, Nat.cast_add]
      have hf_N : ((N + 1).factorial : K) = ((N + 1 : ℕ) : K) * (N.factorial : K) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [Nat.cast_mul, Nat.cast_mul, hf_sub, hf_add, hf_N]
      field_simp [hN1_ne, hfN, hfN1, hfn1, hfn2]; ring

/-- **Block generating kernel evaluation**: over any field $K$ in which $1, \dots, 2N$ are nonzero,
for all $1 \le a, b \le N$,
$$\sum_{n=1}^{N} n^{-1} \prod_{j=1}^{n-1} \left(1 - \frac{a^2}{j^2}\right)
  \prod_{l=n+1}^{N} \left(1 - \frac{b^2}{l^2}\right)
  = \begin{cases}
      0 & \text{if } a < b, \\
      \frac{(-1)^{a-1}}{2a} \frac{(N-b)!(N+b)!}{(N!)^2} & \text{if } a = b, \\
      \frac{(-1)^{a-1}}{a} \frac{(N-b)!(N+b)!}{(N!)^2} & \text{if } a > b.
    \end{cases}$$ -/
theorem eval_blockGeneratingKernel {K : Type*} [Field K] {N a b : ℕ}
    (ha1 : 1 ≤ a) (haN : a ≤ N) (hb1 : 1 ≤ b) (hbN : b ≤ N)
    (hK : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N → (m : K) ≠ 0) :
    ∑ n ∈ Icc 1 N,
        (n : K)⁻¹ *
          (∏ j ∈ Icc 1 (n - 1), (1 - (a : K) ^ 2 / (j : K) ^ 2)) *
          (∏ l ∈ Icc (n + 1) N, (1 - (b : K) ^ 2 / (l : K) ^ 2)) =
      if a < b then 0
      else if a = b then
        ((-1 : K) ^ (a - 1) / (2 * (a : K))) *
          ((((N - b).factorial * (N + b).factorial : ℕ) : K) / ((N.factorial : K) ^ 2))
      else
        ((-1 : K) ^ (a - 1) / (a : K)) *
          ((((N - b).factorial * (N + b).factorial : ℕ) : K) / ((N.factorial : K) ^ 2)) := by
  have hzero_gt : ∀ n ∈ Icc 1 N, a < n →
      ∏ j ∈ Icc 1 (n - 1), (1 - (a : K) ^ 2 / (j : K) ^ 2) = 0 := fun n _ han ↦
    prod_eq_zero (mem_Icc.mpr ⟨ha1, by omega⟩) <| by
      rw [div_self (pow_ne_zero 2 (hK a ha1 (by omega))), sub_self]
  have hzero_lt : ∀ n ∈ Icc 1 N, n < b →
      ∏ l ∈ Icc (n + 1) N, (1 - (b : K) ^ 2 / (l : K) ^ 2) = 0 := fun n _ hnb ↦
    prod_eq_zero (mem_Icc.mpr ⟨by omega, hbN⟩) <| by
      rw [div_self (pow_ne_zero 2 (hK b hb1 (by omega))), sub_self]
  have h2_ne : (2 : K) ≠ 0 := by simpa using hK 2 (by decide) (by omega)
  have ha_ne : (a : K) ≠ 0 := hK a ha1 (by omega)
  split_ifs with hab heq
  · refine sum_eq_zero fun n hn ↦ ?_
    rcases le_or_gt n a with hna | han
    · rw [hzero_lt n hn (by omega), mul_zero]
    · rw [hzero_gt n hn han, mul_zero, zero_mul]
  · subst heq
    rw [sum_eq_single a]
    · rw [prod_one_sub_sq_div_Icc_left ha1 ha1 (le_refl a) (by omega) hK,
        prod_one_sub_sq_div_Icc_right haN (le_refl a) haN (by omega) hK,
        Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, show a + a = 2 * a by omega]
      have hf1 : ((a - 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf2 : ((2 * a - 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_a : (a.factorial : K) = (a : K) * ((a - 1).factorial : K) := by
        cases a with | zero => omega | succ a' => simp [Nat.factorial_succ]
      have hf_2a : ((2 * a).factorial : K) = (2 * (a : K)) * ((2 * a - 1).factorial : K) := by
        rw [show 2 * a = (2 * a - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (2 * a - 1) + 1 = 2 * a by omega, Nat.cast_mul, Nat.cast_ofNat]
      rw [hf_a, hf_2a]; field_simp [ha_ne, h2_ne, hf1, hf2]
    · intro n hn hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hzero_lt n hn hlt, mul_zero]
      · rw [hzero_gt n hn hgt, mul_zero, zero_mul]
    · exact fun h ↦ absurd (mem_Icc.mpr ⟨ha1, haN⟩) h
  · have hba : b < a := by omega
    rw [← sum_subset (Icc_subset_Icc hb1 haN) fun n hn hnba ↦ by
      rw [mem_Icc] at hn hnba
      rcases lt_or_ge n b with hnb | hbn
      · rw [hzero_lt n (mem_Icc.mpr hn) hnb, mul_zero]
      · rw [hzero_gt n (mem_Icc.mpr hn) (by omega), mul_zero, zero_mul]]
    set R : K := ((((N - b).factorial * (N + b).factorial : ℕ) : K) / ((N.factorial : K) ^ 2))
    have hterm : ∀ n ∈ Icc b a,
        (n : K)⁻¹ * (∏ j ∈ Icc 1 (n - 1), (1 - (a : K) ^ 2 / (j : K) ^ 2)) *
            (∏ l ∈ Icc (n + 1) N, (1 - (b : K) ^ 2 / (l : K) ^ 2)) =
          (R / (2 * (a : K))) *
            ((-1 : K) ^ (n - 1) * ((a + n - 1).choose (2 * n - 1) : K) *
              ((2 * n).choose (n + b) : K)) := fun n hn ↦ by
      rw [mem_Icc] at hn
      have hn1 : 1 ≤ n := le_trans hb1 hn.1
      rw [prod_one_sub_sq_div_Icc_left ha1 hn1 hn.2 (by omega) hK,
        prod_one_sub_sq_div_Icc_right hbN hn.1 (le_trans hn.2 haN) (by omega) hK]
      have hn_ne : (n : K) ≠ 0 := hK n hn1 (by omega)
      have hf_an : ((a - n).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_n1 : ((n - 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_nb : ((n - b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_npb : ((n + b).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hf_2n1 : ((2 * n - 1).factorial : K) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
      have hch1 : ((a + n - 1).choose (2 * n - 1) : K) =
          ((a + n - 1).factorial : K) /
            (((2 * n - 1).factorial : K) * ((a - n).factorial : K)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (n := a + n - 1) (k := 2 * n - 1)
          (by omega)
        rw [show a + n - 1 - (2 * n - 1) = a - n by omega] at hnat
        have hK1 : ((a + n - 1).choose (2 * n - 1) : K) * ((2 * n - 1).factorial : K) *
            ((a - n).factorial : K) = ((a + n - 1).factorial : K) := by
          simpa only [Nat.cast_mul] using congr_arg (Nat.cast (R := K)) hnat
        field_simp [hf_2n1, hf_an]; linear_combination hK1
      have hch2 : ((2 * n).choose (n + b) : K) =
          ((2 * n).factorial : K) / (((n + b).factorial : K) * ((n - b).factorial : K)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n + b) (by omega)
        rw [show 2 * n - (n + b) = n - b by omega] at hnat
        have hK2 : ((2 * n).choose (n + b) : K) * ((n + b).factorial : K) *
            ((n - b).factorial : K) = ((2 * n).factorial : K) := by
          simpa only [Nat.cast_mul] using congr_arg (Nat.cast (R := K)) hnat
        field_simp [hf_npb, hf_nb]; linear_combination hK2
      have hfn : (n.factorial : K) = (n : K) * ((n - 1).factorial : K) := by
        cases n with | zero => omega | succ n' => simp [Nat.factorial_succ]
      have hf2n : ((2 * n).factorial : K) = (2 * (n : K)) * ((2 * n - 1).factorial : K) := by
        rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show (2 * n - 1) + 1 = 2 * n by omega, Nat.cast_mul, Nat.cast_ofNat]
      dsimp only [R]
      rw [hch1, hch2, hfn, hf2n]
      field_simp [ha_ne, h2_ne, hn_ne, hf_an, hf_n1, hf_nb, hf_npb, hf_2n1]
    rw [sum_congr rfl hterm, ← Finset.mul_sum]
    have hcomb := congr_arg (Int.cast : ℤ → K) (sum_neg_one_pow_choose_mul_choose_eq hba)
    rw [show max 1 b = b by omega] at hcomb
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_ofNat] at hcomb
    rw [hcomb]; field_simp [h2_ne, ha_ne]

end CombinatorialKernel

/-! ### Section 2: Quadratic Interpolation and Alternating Double-Sum Reduction Modulo $p$ -/

section QuadraticInterpolation

open Finset Polynomial

private lemma natCast_zmod_ne_zero_of_bounds {p m : ℕ} [Fact p.Prime] (hm1 : 1 ≤ m) (hmp : m < p) :
    (m : ZMod p) ≠ 0 :=
  fun h ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m p).mp h))
    (not_le_of_gt hmp)

private lemma sq_injOn_half_zmod {p : ℕ} [Fact p.Prime] {a c : ℕ}
    (ha : a ∈ Icc 1 ((p - 1) / 2)) (hc : c ∈ Icc 1 ((p - 1) / 2))
    (heq : (a : ZMod p) ^ 2 = (c : ZMod p) ^ 2) : a = c := by
  rw [mem_Icc] at ha hc
  have hmul : ((a : ZMod p) - (c : ZMod p)) * ((a : ZMod p) + (c : ZMod p)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · have hval := congr_arg ZMod.val (sub_eq_zero.mp hsub)
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  · exact absurd (by rwa [Nat.cast_add] : ((a + c : ℕ) : ZMod p) = 0)
      (natCast_zmod_ne_zero_of_bounds (by omega) (by omega))

private noncomputable def quadLagrangeBasis (p a : ℕ) : (ZMod p)[X] :=
  ∑ r ∈ range ((p - 1) / 2), C ((-2 : ZMod p) * ((a : ZMod p) ^ (2 * r))⁻¹) * X ^ r

private lemma quadLagrangeBasis_degree_lt {p a : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) :
    (quadLagrangeBasis p a).degree < (((p - 1) / 2 : ℕ) : WithBot ℕ) := by
  have hNpos : 0 < (p - 1) / 2 := by have := hp_fact.out.two_le; omega
  rw [quadLagrangeBasis]
  refine lt_of_le_of_lt (degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro r hr
  exact lt_of_le_of_lt (degree_C_mul_X_pow_le r _) (by exact_mod_cast mem_range.mp hr)

private lemma quadLagrangeBasis_mul_linear {p a : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : a ∈ Icc 1 ((p - 1) / 2)) :
    (1 - C (((a : ZMod p) ^ 2)⁻¹) * X) * quadLagrangeBasis p a =
      C (-2 : ZMod p) * (1 - X ^ ((p - 1) / 2)) := by
  have hp_odd : p % 2 = 1 := hp_fact.out.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have h2N : 2 * N = p - 1 := by omega
  rw [mem_Icc] at ha
  have ha_ne : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_bounds ha.1 (by omega)
  set u : ZMod p := ((a : ZMod p) ^ 2)⁻¹
  have hL : quadLagrangeBasis p a = C (-2 : ZMod p) * ∑ r ∈ range N, (C u * X) ^ r := by
    rw [quadLagrangeBasis, Finset.mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_pow, ← map_pow, map_mul, mul_assoc]
    congr 2; dsimp only [u]; rw [inv_pow, ← pow_mul]
  have hgeom : ∀ (q : (ZMod p)[X]) (n : ℕ), (1 - q) * ∑ r ∈ range n, q ^ r = 1 - q ^ n := by
    intro q n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [hL, mul_left_comm, hgeom]; congr 1
  rw [mul_pow, ← map_pow]
  have huN : u ^ N = 1 := by
    dsimp only [u]
    rw [inv_pow, ← pow_mul, h2N, ZMod.pow_card_sub_one_eq_one ha_ne, inv_one]
  rw [huN, map_one, one_mul]

private lemma quadLagrangeBasis_eval_sq {p a c : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (ha : a ∈ Icc 1 ((p - 1) / 2)) (hc : c ∈ Icc 1 ((p - 1) / 2)) :
    (quadLagrangeBasis p a).eval ((c : ZMod p) ^ 2) = if c = a then 1 else 0 := by
  have hp : p.Prime := hp_fact.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have h2N : 2 * N = p - 1 := by omega
  have ha' := mem_Icc.mp ha; have hc' := mem_Icc.mp hc
  have ha_ne : (a : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_bounds ha'.1 (by omega)
  have hc_ne : (c : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_bounds hc'.1 (by omega)
  split_ifs with hca
  · subst hca
    rw [quadLagrangeBasis, eval_finsetSum]
    have hterm : ∀ r ∈ range N,
        (C ((-2 : ZMod p) * ((c : ZMod p) ^ (2 * r))⁻¹) * X ^ r).eval ((c : ZMod p) ^ 2) = -2 :=
      fun r _ ↦ by
        simp only [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul]
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (2 * r) hc_ne), mul_one]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
    have h2N_mod : (2 * (N : ZMod p)) = -1 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2N, Nat.cast_sub hp.pos, CharP.cast_eq_zero,
        Nat.cast_one, zero_sub]
    linear_combination -h2N_mod
  · have hev := congr_arg (eval ((c : ZMod p) ^ 2)) (quadLagrangeBasis_mul_linear hp2 ha)
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_pow] at hev
    rw [← pow_mul, h2N, ZMod.pow_card_sub_one_eq_one hc_ne, sub_self, mul_zero] at hev
    have hlin_ne : 1 - ((a : ZMod p) ^ 2)⁻¹ * (c : ZMod p) ^ 2 ≠ 0 := fun hzero ↦ by
      have h1 : ((a : ZMod p) ^ 2)⁻¹ * (c : ZMod p) ^ 2 = 1 := (sub_eq_zero.mp hzero).symm
      have h2 := congr_arg ((a : ZMod p) ^ 2 * ·) h1
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ha_ne), one_mul, mul_one] at h2
      exact hca (sq_injOn_half_zmod ha hc h2.symm).symm
    exact (mul_eq_zero.mp hev).resolve_left hlin_ne

/-- **Quadratic-residue coefficient extraction over $\mathbb{Z}/p\mathbb{Z}$**: for an odd prime
$p$, any polynomial $F \in (\mathbb{Z}/p\mathbb{Z})[X]$ of degree strictly less than $(p - 1)/2$,
and any $r < (p - 1)/2$,
$$[X^r]\,F(X) = -2 \sum_{a=1}^{(p-1)/2} F(a^2)\,a^{-2r}$$
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem coeff_eq_neg_two_mul_sum_eval_sq_zmod {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    {F : (ZMod p)[X]} (hdeg : F.degree < (((p - 1) / 2 : ℕ) : WithBot ℕ))
    {r : ℕ} (hr : r < (p - 1) / 2) :
    F.coeff r =
      (-2 : ZMod p) *
        ∑ a ∈ Icc 1 ((p - 1) / 2), F.eval ((a : ZMod p) ^ 2) * ((a : ZMod p) ^ (2 * r))⁻¹ := by
  set N : ℕ := (p - 1) / 2
  set G : (ZMod p)[X] := ∑ a ∈ Icc 1 N, C (F.eval ((a : ZMod p) ^ 2)) * quadLagrangeBasis p a
  have hFG : F = G := by
    set D : (ZMod p)[X] := F - G
    suffices hD : D = 0 from sub_eq_zero.mp hD
    by_contra hD_ne
    have hG_deg : G.degree < (N : WithBot ℕ) := by
      have hNpos : 0 < N := by have := hp_fact.out.two_le; omega
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      exact fun a _ ↦ lt_of_le_of_lt degree_C_mul_le' (quadLagrangeBasis_degree_lt hp2)
    have hD_natDeg : D.natDegree < N := by
      have hD_deg := lt_of_le_of_lt (degree_sub_le F G) (max_lt hdeg hG_deg)
      rw [degree_eq_natDegree hD_ne] at hD_deg; exact_mod_cast hD_deg
    set S : Finset (ZMod p) := (Icc 1 N).image (fun c : ℕ ↦ (c : ZMod p) ^ 2)
    have hS_card : S.card = N := by
      rw [card_image_of_injOn (fun a ha c hc h ↦ sq_injOn_half_zmod ha hc h),
        Nat.card_Icc, add_tsub_cancel_right]
    have hS_sub : S ⊆ D.roots.toFinset := by
      intro x hx
      rcases mem_image.mp hx with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hD_ne, IsRoot.def]
      dsimp only [D, G]; rw [eval_sub, eval_finsetSum]
      have hterm : ∀ a ∈ Icc 1 N,
          (C (F.eval ((a : ZMod p) ^ 2)) * quadLagrangeBasis p a).eval ((c : ZMod p) ^ 2) =
            if c = a then F.eval ((a : ZMod p) ^ 2) else 0 := fun a ha ↦ by
        rw [eval_mul, eval_C, quadLagrangeBasis_eval_sq hp2 ha hc]; split_ifs <;> simp
      rw [sum_congr rfl hterm, sum_ite_eq, ite_eq_left hc, sub_self]
    have hle1 : N ≤ D.roots.toFinset.card := hS_card ▸ card_le_card hS_sub
    have hle2 : D.roots.toFinset.card ≤ D.roots.card := Multiset.toFinset_card_le _
    have hle3 : D.roots.card ≤ D.natDegree := card_roots' D
    omega
  conv_lhs => rw [hFG]
  dsimp only [G]
  rw [coeff_finset_sum, Finset.mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [coeff_C_mul, quadLagrangeBasis, coeff_finset_sum]
  have hterm : ∀ j ∈ range N,
      (C ((-2 : ZMod p) * ((a : ZMod p) ^ (2 * j))⁻¹) * X ^ j).coeff r =
        if j = r then (-2 : ZMod p) * ((a : ZMod p) ^ (2 * j))⁻¹ else 0 := fun j _ ↦ by
    rw [coeff_C_mul, coeff_X_pow]
    simp only [show r = j ↔ j = r from eq_comm, mul_ite, mul_one, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq', ite_eq_left (mem_range.mpr hr)]; ring

private lemma coeff_prod_one_sub_inv_sq_mul_X_Ioo (K : Type*) [Field K] (M N r : ℕ) :
    (∏ j ∈ Ioo M N, (1 - C (((j : K) ^ 2)⁻¹) * X)).coeff r =
      (-1 : K) ^ r * intervalMultipleHarmonicSum K M N (List.replicate r 2) := by
  induction N generalizing r with
  | zero =>
    rw [show Ioo M 0 = ∅ by simp, prod_empty, coeff_one]
    cases r with
    | zero => simp
    | succ r =>
      rw [ite_eq_right (Nat.succ_ne_zero r), intervalMultipleHarmonicSum_eq_zero_of_le_succ K
        (Nat.zero_le _) (by simp), mul_zero]
  | succ N ih =>
    rcases le_or_gt N M with hle | hlt
    · rw [show Ioo M (N + 1) = ∅ by ext x; simp only [mem_Ioo, notMem_empty, iff_false]; omega,
        prod_empty, coeff_one]
      cases r with
      | zero => simp
      | succ r =>
        rw [ite_eq_right (Nat.succ_ne_zero r), intervalMultipleHarmonicSum_eq_zero_of_le_succ K
          (by omega) (by simp), mul_zero]
    · have hIoo : Ioo M (N + 1) = insert N (Ioo M N) := by
        ext x; simp only [mem_Ioo, mem_insert]; omega
      rw [hIoo, prod_insert (by simp), sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, ih r]
      cases r with
      | zero => simp
      | succ r =>
        rw [coeff_X_mul, ih r, List.replicate_succ',
          intervalMultipleHarmonicSum_succ_append_singleton K hlt (List.replicate r 2) 2, pow_succ]
        ring

private lemma degree_prod_one_sub_C_mul_X_le {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    (∏ j ∈ s, (1 - C (f j) * X)).degree ≤ (s.card : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]
    have hlin : (1 - C (f a) * X).degree ≤ (1 : WithBot ℕ) :=
      le_trans (degree_sub_le _ _) (max_le (le_trans degree_one_le (by decide))
        (le_trans degree_C_mul_le' (by simp)))
    exact le_trans (degree_mul_le _ _) (add_le_add hlin ih)

private lemma factorial_ratio_half_zmod {p b : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2)
    (hb : b ≤ (p - 1) / 2) :
    (((((p - 1) / 2 - b).factorial * ((p - 1) / 2 + b).factorial : ℕ) : ZMod p) /
        (((p - 1) / 2).factorial : ZMod p) ^ 2) =
      (-1 : ZMod p) ^ b := by
  have hp_odd : p % 2 = 1 := hp_fact.out.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have hK : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N → (m : ZMod p) ≠ 0 :=
    fun m hm1 hm2 ↦ natCast_zmod_ne_zero_of_bounds hm1 (by omega)
  have hfN : (N.factorial : ZMod p) ≠ 0 := factorial_cast_ne_zero_of_le (by omega) hK
  induction b with
  | zero => simp only [Nat.sub_zero, add_zero, Nat.cast_mul, pow_zero]; field_simp [hfN]
  | succ b ih =>
    have ih' := ih (by omega)
    have hneg : ((N + b + 1 : ℕ) : ZMod p) = -((N - b : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_left <| by
        rw [← Nat.cast_add, show N + b + 1 + (N - b) = p by omega, CharP.cast_eq_zero]
    have hf1 : ((N - b).factorial : ZMod p) =
        ((N - b : ℕ) : ZMod p) * ((N - (b + 1)).factorial : ZMod p) := by
      rw [show N - b = (N - (b + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show (N - (b + 1)) + 1 = N - b by omega]
    have hf2 : ((N + (b + 1)).factorial : ZMod p) =
        ((N + b + 1 : ℕ) : ZMod p) * ((N + b).factorial : ZMod p) := by
      rw [show N + (b + 1) = (N + b) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.cast_mul] at ih' ⊢
    rw [hf2, hneg, pow_succ (-1 : ZMod p) b]
    calc
      ((N - (b + 1)).factorial : ZMod p) *
          (-((N - b : ℕ) : ZMod p) * ((N + b).factorial : ZMod p)) / (N.factorial : ZMod p) ^ 2
        = -((((N - b : ℕ) : ZMod p) * ((N - (b + 1)).factorial : ZMod p)) *
            ((N + b).factorial : ZMod p) / (N.factorial : ZMod p) ^ 2) := by ring
      _ = -((-1 : ZMod p) ^ b) := by rw [← hf1, ih']
      _ = (-1 : ZMod p) ^ b * -1 := by ring

/-- **Alternating double-sum representation of block half-range harmonic sums**:
for every odd prime $p$ and nonnegative integers $r, s < (p - 1)/2$,
$$(-1)^{r+s} H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(\{2\}^r, 1, \{2\}^s)
  = 4 \sum_{a=1}^{(p-1)/2} \frac{(-1)^{a-1}}{a^{2r+1}}
    \left(\sum_{b=1}^{a-1} \frac{(-1)^b}{b^{2s}} + \frac{(-1)^a}{2 a^{2s}}\right)$$
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicList_half_zmod_block_eq_double_sum
    {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) {r s : ℕ}
    (hr : r < (p - 1) / 2) (hs : s < (p - 1) / 2) :
    (-1 : ZMod p) ^ (r + s) *
        truncatedMultipleHarmonicList (ZMod p) ((p - 1) / 2)
          (List.replicate r 2 ++ 1 :: List.replicate s 2) =
      4 * ∑ a ∈ Icc 1 ((p - 1) / 2),
        (-1 : ZMod p) ^ (a - 1) * ((a : ZMod p) ^ (2 * r + 1))⁻¹ *
          ((∑ b ∈ Icc 1 (a - 1), (-1 : ZMod p) ^ b * ((b : ZMod p) ^ (2 * s))⁻¹) +
            (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ a * ((a : ZMod p) ^ (2 * s))⁻¹) := by
  have hp_odd : p % 2 = 1 := hp_fact.out.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have h2N : 2 * N = p - 1 := by omega
  let GX : ZMod p → (ZMod p)[X] := fun y ↦
    ∑ n ∈ Icc 1 N,
      C ((n : ZMod p)⁻¹ * ∏ l ∈ Icc (n + 1) N, (1 - ((l : ZMod p) ^ 2)⁻¹ * y)) *
        ∏ j ∈ Icc 1 (n - 1), (1 - C (((j : ZMod p) ^ 2)⁻¹) * X)
  let HY : (ZMod p)[X] :=
    ∑ n ∈ Icc 1 N,
      C ((-1 : ZMod p) ^ r * (n : ZMod p)⁻¹ *
          intervalMultipleHarmonicSum (ZMod p) 0 n (List.replicate r 2)) *
        ∏ l ∈ Icc (n + 1) N, (1 - C (((l : ZMod p) ^ 2)⁻¹) * X)
  have hGX_deg : ∀ y : ZMod p, (GX y).degree < (N : WithBot ℕ) := fun y ↦ by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro n hn; rw [mem_Icc] at hn
    refine lt_of_le_of_lt degree_C_mul_le' (lt_of_le_of_lt (degree_prod_one_sub_C_mul_X_le _ _) ?_)
    rw [Nat.card_Icc, add_tsub_cancel_right]; exact_mod_cast show n - 1 < N by omega
  have hHY_deg : HY.degree < (N : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro n hn; rw [mem_Icc] at hn
    refine lt_of_le_of_lt degree_C_mul_le' (lt_of_le_of_lt (degree_prod_one_sub_C_mul_X_le _ _) ?_)
    rw [Nat.card_Icc]; exact_mod_cast show N + 1 - (n + 1) < N by omega
  have hHY_coeff : HY.coeff s =
      (-1 : ZMod p) ^ (r + s) *
        truncatedMultipleHarmonicList (ZMod p) N
          (List.replicate r 2 ++ 1 :: List.replicate s 2) := by
    rw [truncatedMultipleHarmonicList_eq_intervalMultipleHarmonicSum,
      intervalMultipleHarmonicSum_append_cons (ZMod p) (Nat.zero_le (N + 1)),
      show Ioo 0 (N + 1) = Icc 1 N by ext x; simp only [mem_Ioo, mem_Icc]; omega,
      coeff_finset_sum, Finset.mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [coeff_C_mul,
      show Icc (n + 1) N = Ioo n (N + 1) by ext x; simp only [mem_Icc, mem_Ioo]; omega,
      coeff_prod_one_sub_inv_sq_mul_X_Ioo, pow_one, pow_add]; ring
  have hHY_eval : ∀ y : ZMod p, HY.eval y = (GX y).coeff r := fun y ↦ by
    rw [eval_finsetSum, coeff_finset_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [eval_mul, eval_C, eval_prod, coeff_C_mul,
      show Icc 1 (n - 1) = Ioo 0 n by ext x; simp only [mem_Icc, mem_Ioo]; omega,
      coeff_prod_one_sub_inv_sq_mul_X_Ioo]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]; ring
  have hinterp := coeff_eq_neg_two_mul_sum_eval_sq_zmod hp2 hHY_deg hs
  rw [hHY_coeff] at hinterp
  have hdouble :
      (-1 : ZMod p) ^ (r + s) *
          truncatedMultipleHarmonicList (ZMod p) N
            (List.replicate r 2 ++ 1 :: List.replicate s 2) =
        4 * ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N,
          (GX ((b : ZMod p) ^ 2)).eval ((a : ZMod p) ^ 2) *
            ((a : ZMod p) ^ (2 * r))⁻¹ * ((b : ZMod p) ^ (2 * s))⁻¹ := by
    rw [hinterp, Finset.sum_comm]
    have hstep : ∑ b ∈ Icc 1 N, HY.eval ((b : ZMod p) ^ 2) * ((b : ZMod p) ^ (2 * s))⁻¹ =
        (-2 : ZMod p) * ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 N,
          (GX ((b : ZMod p) ^ 2)).eval ((a : ZMod p) ^ 2) *
            ((a : ZMod p) ^ (2 * r))⁻¹ * ((b : ZMod p) ^ (2 * s))⁻¹ := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [hHY_eval, coeff_eq_neg_two_mul_sum_eval_sq_zmod hp2 (hGX_deg _) hr,
        Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [hstep]; ring
  rw [hdouble]; congr 1
  have hK : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * N → (m : ZMod p) ≠ 0 :=
    fun m hm1 hm2 ↦ natCast_zmod_ne_zero_of_bounds hm1 (by omega)
  refine sum_congr rfl fun a ha ↦ ?_
  have ha' := mem_Icc.mp ha
  have hGX_eval : ∀ b ∈ Icc 1 N,
      (GX ((b : ZMod p) ^ 2)).eval ((a : ZMod p) ^ 2) =
        if a < b then 0
        else if a = b then ((-1 : ZMod p) ^ (a - 1) / (2 * (a : ZMod p))) * (-1 : ZMod p) ^ b
        else ((-1 : ZMod p) ^ (a - 1) / (a : ZMod p)) * (-1 : ZMod p) ^ b := fun b hb ↦ by
    have hb' := mem_Icc.mp hb
    have hker := eval_blockGeneratingKernel (K := ZMod p) ha'.1 ha'.2 hb'.1 hb'.2 hK
    rw [factorial_ratio_half_zmod hp2 hb'.2] at hker
    rw [← hker, eval_finsetSum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_mul_inv,
      mul_comm ((a : ZMod p) ^ 2), mul_comm ((b : ZMod p) ^ 2)]; ring
  rw [sum_congr rfl fun b hb ↦ by rw [hGX_eval b hb]]
  have hsplit : Icc 1 N = insert a (Icc 1 (a - 1)) ∪ Icc (a + 1) N := by
    ext b; simp only [mem_Icc, mem_union, mem_insert]; omega
  have hdisj : Disjoint (insert a (Icc 1 (a - 1))) (Icc (a + 1) N) :=
    disjoint_left.mpr fun b hb1 hb2 ↦ by simp only [mem_insert, mem_Icc] at hb1 hb2; omega
  rw [hsplit, sum_union hdisj, sum_insert (by simp only [mem_Icc]; omega)]
  have hupper : (∑ b ∈ Icc (a + 1) N,
      (if a < b then (0 : ZMod p)
        else if a = b then ((-1 : ZMod p) ^ (a - 1) / (2 * (a : ZMod p))) * (-1 : ZMod p) ^ b
        else ((-1 : ZMod p) ^ (a - 1) / (a : ZMod p)) * (-1 : ZMod p) ^ b) *
        ((a : ZMod p) ^ (2 * r))⁻¹ * ((b : ZMod p) ^ (2 * s))⁻¹) = 0 :=
    sum_eq_zero fun b hb ↦ by
      rw [ite_eq_left (by have := (mem_Icc.mp hb).1; omega), zero_mul, zero_mul]
  rw [hupper, add_zero, ite_eq_right (lt_irrefl a), ite_eq_left rfl]
  have hlower : (∑ b ∈ Icc 1 (a - 1),
      (if a < b then (0 : ZMod p)
        else if a = b then ((-1 : ZMod p) ^ (a - 1) / (2 * (a : ZMod p))) * (-1 : ZMod p) ^ b
        else ((-1 : ZMod p) ^ (a - 1) / (a : ZMod p)) * (-1 : ZMod p) ^ b) *
        ((a : ZMod p) ^ (2 * r))⁻¹ * ((b : ZMod p) ^ (2 * s))⁻¹) =
      (-1 : ZMod p) ^ (a - 1) * ((a : ZMod p) ^ (2 * r + 1))⁻¹ *
        ∑ b ∈ Icc 1 (a - 1), (-1 : ZMod p) ^ b * ((b : ZMod p) ^ (2 * s))⁻¹ := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun b hb ↦ ?_
    rw [mem_Icc] at hb
    rw [ite_eq_right (by omega), ite_eq_right (by omega), div_eq_mul_inv, pow_succ, mul_inv]; ring
  rw [hlower, mul_add]
  have hdiag : ((-1 : ZMod p) ^ (a - 1) / (2 * (a : ZMod p))) * (-1 : ZMod p) ^ a *
        ((a : ZMod p) ^ (2 * r))⁻¹ * ((a : ZMod p) ^ (2 * s))⁻¹ =
      (-1 : ZMod p) ^ (a - 1) * ((a : ZMod p) ^ (2 * r + 1))⁻¹ *
        ((2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ a * ((a : ZMod p) ^ (2 * s))⁻¹) := by
    rw [div_eq_mul_inv, mul_inv, pow_succ, mul_inv]; ring
  rw [hdiag, add_comm]

end QuadraticInterpolation

/-! ### Section 3: Euler-Polynomial Reduction and Block-Index Theorem -/

section BlockIndexTheorem

open Finset

private lemma sum_Icc_neg_one_pow_add_half {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    (∑ b ∈ Icc 1 m, (-1 : K) ^ b) + (2 : K)⁻¹ * (-1 : K) ^ (m + 1) = -(2 : K)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hstep : (-1 : K) ^ (m + 1) + (2 : K)⁻¹ * (-1 : K) ^ (m + 2) =
        (2 : K)⁻¹ * (-1 : K) ^ (m + 1) := by
      rw [pow_succ (-1 : K) (m + 1)]; field_simp [h2]; ring
    linear_combination ih + hstep

private lemma two_mul_sum_alt_pow_eq_euler_rat (d m : ℕ) :
    2 * ∑ b ∈ Icc 1 m, (-1 : ℚ) ^ b * (b : ℚ) ^ d =
      -(Polynomial.euler d).eval 1 -
        (-1 : ℚ) ^ (m + 1) * (Polynomial.euler d).eval ((m + 1 : ℕ) : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    have hdiff := Polynomial.aeval_euler_add_one_add (R := ℚ) d ((m + 1 : ℕ) : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hdiff
    rw [show ((m + 1 : ℕ) : ℚ) + 1 = ((m + 1 + 1 : ℕ) : ℚ) by push_cast; ring] at hdiff
    rw [pow_succ (-1 : ℚ) (m + 1)]
    linear_combination -((-1 : ℚ) ^ (m + 1)) * hdiff

private lemma euler_eval_one_eq_zero_of_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    (Polynomial.euler d).eval (1 : ℚ) = 0 := by
  have h1 := Polynomial.aeval_euler_one (R := ℚ) (n := d) (by omega)
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    RingHom.id_apply] at h1
  rcases heven with ⟨k, rfl⟩
  rw [h1, bernoulli_eq_zero_of_odd ⟨k, by omega⟩ (by omega), mul_zero]

private noncomputable def eulerZeroZMod (p : ℕ) [Fact p.Prime] (j : ℕ) : ZMod p :=
  -(2 * ((2 : ZMod p) ^ (j + 1) - 1) / ((j + 1 : ℕ) : ZMod p)) * (bernoulli (j + 1) : ZMod p)

private lemma eulerZeroZMod_zero {p : ℕ} [hp_fact : Fact p.Prime] (hp2 : p ≠ 2) :
    eulerZeroZMod p 0 = 1 := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_bounds (p := p) (m := 2) (by decide)
      (lt_of_le_of_ne hp_fact.out.two_le hp2.symm)
  have hb1 : (bernoulli 1 : ZMod p) = -(2 : ZMod p)⁻¹ := by
    have hq : bernoulli 1 = ⟨-1, 2, by decide, by decide⟩ := by
      rw [bernoulli_one, ← Rat.num_div_den ⟨-1, 2, by decide, by decide⟩]; norm_num
    rw [hq, Rat.cast_def]
    simp only [Int.cast_neg, Int.cast_one, Nat.cast_ofNat, div_eq_mul_inv, neg_one_mul]
  rw [eulerZeroZMod, zero_add, pow_one, Nat.cast_one, div_one, hb1]
  field_simp [h2_ne]; ring

private lemma eulerZeroZMod_eq_zero_of_even {p j : ℕ} [Fact p.Prime] (hj : 2 ≤ j) (heven : Even j) :
    eulerZeroZMod p j = 0 := by
  rcases heven with ⟨k, rfl⟩
  rw [eulerZeroZMod, bernoulli_eq_zero_of_odd ⟨k, by omega⟩ (by omega), Rat.cast_zero, mul_zero]

private lemma sum_alt_pow_zmod_eq_eulerZero {p d a : ℕ} [hp_fact : Fact p.Prime]
    (hd2 : 2 ≤ d) (hdp : d + 2 < p) (hdeven : Even d) (ha1 : 1 ≤ a) :
    ∑ b ∈ Icc 1 (a - 1), (-1 : ZMod p) ^ b * (b : ZMod p) ^ d =
      -(2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ a *
        ∑ j ∈ range (d + 1),
          (d.choose j : ZMod p) * eulerZeroZMod p j * (a : ZMod p) ^ (d - j) := by
  have hp : p.Prime := hp_fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_bounds (p := p) (m := 2) (by decide) (by omega)
  have hrat :
      2 * ∑ b ∈ Icc 1 (a - 1), (-1 : ℚ) ^ b * (b : ℚ) ^ d =
        -(-1 : ℚ) ^ a * ∑ j ∈ range (d + 1),
          (d.choose j : ℚ) *
            (-(2 * ((2 : ℚ) ^ (j + 1) - 1) / ((j + 1 : ℕ) : ℚ)) * bernoulli (j + 1)) *
            (a : ℚ) ^ (d - j) := by
    have ht := two_mul_sum_alt_pow_eq_euler_rat d (a - 1)
    rw [Nat.sub_add_cancel ha1, euler_eval_one_eq_zero_of_even hd2 hdeven, neg_zero, zero_sub] at ht
    rw [ht, neg_mul]; congr 1
    have hadd := Polynomial.aeval_euler_add (R := ℚ) d (0 : ℚ) (a : ℚ)
    simp only [zero_add, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hadd
    rw [hadd]; congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    have hz := Polynomial.aeval_euler_zero (R := ℚ) j
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      RingHom.id_apply] at hz
    rw [hz]; push_cast; rfl
  set D : ℕ := (d + 1).factorial * ∏ j ∈ range (d + 1), (bernoulli (j + 1)).den
  have hfac_ndvd : ∀ m : ℕ, m < p → ¬ p ∣ m.factorial := by
    intro m; induction m with
    | zero => intro _; simpa using hp.not_dvd_one
    | succ m ih =>
      intro hlt hdvd; rw [Nat.factorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos m) h1) (not_le_of_gt hlt)
      · exact ih (by omega) h2
  have hprod_ndvd : ∀ s : Finset ℕ, (∀ j ∈ s, j + 1 < p - 1) →
      ¬ p ∣ ∏ j ∈ s, (bernoulli (j + 1)).den := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hp.not_dvd_one
    | insert x s hx ih =>
      intro hlt hdvd; rw [prod_insert hx] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact not_dvd_den_bernoulli_of_lt (hlt x (mem_insert_self x s)) h1
      · exact ih (fun j hj ↦ hlt j (mem_insert_of_mem hj)) h2
  have hD_ne : (D : ZMod p) ≠ 0 := fun hzero ↦ by
    rcases hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff D p).mp hzero) with hfac | hprod
    · exact hfac_ndvd (d + 1) (by omega) hfac
    · exact hprod_ndvd (range (d + 1)) (fun j hj ↦ by have := mem_range.mp hj; omega) hprod
  have hden_dvd : ∀ j ∈ range (d + 1), (j + 1) * (bernoulli (j + 1)).den ∣ D := fun j hj ↦
    mul_dvd_mul (Nat.dvd_factorial (by omega) (by have := mem_range.mp hj; omega))
      (dvd_prod_of_mem _ hj)
  let c : ℕ → ℤ := fun j ↦
    -(2 * ((2 : ℤ) ^ (j + 1) - 1)) *
      ((D / ((j + 1) * (bernoulli (j + 1)).den) : ℕ) : ℤ) * (bernoulli (j + 1)).num
  have hc_rat : ∀ j ∈ range (d + 1),
      (c j : ℚ) =
        (D : ℚ) * (-(2 * ((2 : ℚ) ^ (j + 1) - 1) / ((j + 1 : ℕ) : ℚ)) * bernoulli (j + 1)) :=
    fun j hj ↦ by
      set q : ℚ := bernoulli (j + 1)
      set m : ℕ := D / ((j + 1) * q.den)
      have hD_eq : (D : ℚ) = (((j + 1) * q.den : ℕ) : ℚ) * (m : ℚ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hden_dvd j hj)]
      have hj_ne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      dsimp only [c]
      change ((-(2 * ((2 : ℤ) ^ (j + 1) - 1)) * (m : ℤ) * q.num : ℤ) : ℚ) =
        (D : ℚ) * (-(2 * ((2 : ℚ) ^ (j + 1) - 1) / ((j + 1 : ℕ) : ℚ)) * q)
      rw [hD_eq]; conv_rhs => arg 2; arg 2; rw [← Rat.num_div_den q]
      push_cast; field_simp [hj_ne, hq_ne]
  have hc_zmod : ∀ j ∈ range (d + 1), (c j : ZMod p) = (D : ZMod p) * eulerZeroZMod p j :=
    fun j hj ↦ by
      set q : ℚ := bernoulli (j + 1)
      set m : ℕ := D / ((j + 1) * q.den)
      have hjlt : j + 1 < p - 1 := by have := mem_range.mp hj; omega
      have hj_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 :=
        natCast_zmod_ne_zero_of_bounds (by omega) (by omega)
      have hq_ne : (q.den : ZMod p) ≠ 0 := fun h ↦
        not_dvd_den_bernoulli_of_lt hjlt ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have hD_eq : (D : ZMod p) = (((j + 1) * q.den : ℕ) : ZMod p) * (m : ZMod p) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' (hden_dvd j hj)]
      dsimp only [c, eulerZeroZMod]
      change ((-(2 * ((2 : ℤ) ^ (j + 1) - 1)) * (m : ℤ) * q.num : ℤ) : ZMod p) =
        (D : ZMod p) * (-(2 * ((2 : ZMod p) ^ (j + 1) - 1) / ((j + 1 : ℕ) : ZMod p)) *
          (q : ZMod p))
      rw [hD_eq, Rat.cast_def]; push_cast at hj_ne ⊢; field_simp [hj_ne, hq_ne]
  have hZ :
      (D : ℤ) * (2 * ∑ b ∈ Icc 1 (a - 1), (-1 : ℤ) ^ b * (b : ℤ) ^ d) =
        -(-1 : ℤ) ^ a * ∑ j ∈ range (d + 1), (d.choose j : ℤ) * c j * (a : ℤ) ^ (d - j) := by
    apply Int.cast_injective (α := ℚ)
    push_cast; rw [hrat]
    have hsum_rat :
        (∑ j ∈ range (d + 1), (d.choose j : ℚ) * (c j : ℚ) * (a : ℚ) ^ (d - j)) =
          (D : ℚ) * ∑ j ∈ range (d + 1),
            (d.choose j : ℚ) *
              (-(2 * (2 ^ (j + 1) - 1) / ((j + 1 : ℕ) : ℚ)) * bernoulli (j + 1)) *
              (a : ℚ) ^ (d - j) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j hj ↦ by rw [hc_rat j hj]; ring
    rw [hsum_rat]; ring
  have hmod := congr_arg (Int.cast : ℤ → ZMod p) hZ
  push_cast at hmod
  have hsum_mod :
      (∑ j ∈ range (d + 1), (d.choose j : ZMod p) * (c j : ZMod p) * (a : ZMod p) ^ (d - j)) =
        (D : ZMod p) * ∑ j ∈ range (d + 1),
          (d.choose j : ZMod p) * eulerZeroZMod p j * (a : ZMod p) ^ (d - j) := by
    rw [Finset.mul_sum]; exact sum_congr rfl fun j hj ↦ by rw [hc_zmod j hj]; ring
  rw [hsum_mod] at hmod
  have hcancel :
      2 * ∑ b ∈ Icc 1 (a - 1), (-1 : ZMod p) ^ b * (b : ZMod p) ^ d =
        -(-1 : ZMod p) ^ a * ∑ j ∈ range (d + 1),
          (d.choose j : ZMod p) * eulerZeroZMod p j * (a : ZMod p) ^ (d - j) :=
    mul_left_cancel₀ hD_ne (by linear_combination hmod)
  apply mul_left_cancel₀ h2_ne; rw [hcancel]; field_simp [h2_ne]

private lemma choose_prime_sub_one_sub_zmod {p m n : ℕ} [Fact p.Prime] (hmn : m + n < p) :
    ((p - 1 - n).choose m : ZMod p) = (-1 : ZMod p) ^ m * ((m + n).choose m : ZMod p) := by
  have hm_fac : (m.factorial : ZMod p) ≠ 0 := factorial_cast_ne_zero_of_le (le_refl m)
    (fun k hk1 hk2 ↦ natCast_zmod_ne_zero_of_bounds hk1 (by omega))
  apply mul_left_cancel₀ hm_fac
  have h1 : (m.factorial : ZMod p) * ((p - 1 - n).choose m : ZMod p) =
      ∏ i ∈ range m, ((p - 1 - n - i : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h2 : (m.factorial : ZMod p) * ((m + n).choose m : ZMod p) =
      ∏ i ∈ range m, ((n + 1 + i : ℕ) : ZMod p) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    symm
    refine prod_bij (fun i _ ↦ m - 1 - i)
      (fun i hi ↦ mem_range.mpr (by have := mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by have := mem_range.mp hi₁; have := mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨m - 1 - j, mem_range.mpr (by have := mem_range.mp hj; omega),
        by have := mem_range.mp hj; omega⟩)
      (fun i hi ↦ by congr 1; have := mem_range.mp hi; omega)
  have hm1 : (-1 : ZMod p) ^ m = ∏ _i ∈ range m, (-1 : ZMod p) := by simp
  rw [h1, mul_left_comm, h2, hm1, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hsum : ((p - 1 - n - i : ℕ) : ZMod p) + ((n + 1 + i : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show (p - 1 - n - i) + (n + 1 + i) = p by
      have := mem_range.mp hi; omega, CharP.cast_eq_zero]
  linear_combination hsum

/-- **Hessami Pilehrood--Hessami Pilehrood--Tauraso block-index evaluation modulo primes**:
for every prime $p$ and nonnegative integers $a, b \in \mathbb{N}$ satisfying $2a + 2b + 2 < p$,
$$H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(\{2\}^a, 1, \{2\}^b)
  = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
    H_{(p-1)/2}^{(\mathbb{Z}/p\mathbb{Z})}(2a + 2b + 1)$$
in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicSum_half_zmod_replicate_two_one_replicate_two
    {p : ℕ} [hp_fact : Fact p.Prime] (a b : ℕ) (hp : 2 * a + 2 * b + 2 < p) :
    truncatedMultipleHarmonicList (ZMod p) ((p - 1) / 2)
      (List.replicate a 2 ++ 1 :: List.replicate b 2) =
    ((-1 : ZMod p) ^ (a + b) / (4 : ZMod p) ^ (a + b)) *
      ((2 * a + 2 * b + 1).choose (2 * a + 1) : ZMod p) *
      truncatedMultipleHarmonicSum (ZMod p) ((p - 1) / 2) ![2 * a + 2 * b + 1] := by
  have hp_prime : p.Prime := hp_fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  set N : ℕ := (p - 1) / 2
  have h2N : 2 * N = p - 1 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_zmod_ne_zero_of_bounds (p := p) (m := 2) (by decide) (by omega)
  suffices hgoal :
      (-1 : ZMod p) ^ (a + b) *
          truncatedMultipleHarmonicList (ZMod p) N
            (List.replicate a 2 ++ 1 :: List.replicate b 2) =
        ((4 : ZMod p) ^ (a + b))⁻¹ * ((2 * a + 2 * b + 1).choose (2 * a + 1) : ZMod p) *
          truncatedMultipleHarmonicSum (ZMod p) N ![2 * a + 2 * b + 1] by
    have hmul := congr_arg ((-1 : ZMod p) ^ (a + b) * ·) hgoal
    have hsq : (-1 : ZMod p) ^ (a + b) * (-1 : ZMod p) ^ (a + b) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc, hsq, one_mul] at hmul
    rw [hmul, div_eq_mul_inv]; ring
  rw [truncatedMultipleHarmonicList_half_zmod_block_eq_double_sum hp2 (by omega) (by omega)]
  rcases b with _ | b'
  · simp only [mul_zero, add_zero, pow_zero, inv_one, mul_one, Nat.choose_self, Nat.cast_one]
    have hinner : ∀ x ∈ Icc 1 N,
        (-1 : ZMod p) ^ (x - 1) * ((x : ZMod p) ^ (2 * a + 1))⁻¹ *
          ((∑ y ∈ Icc 1 (x - 1), (-1 : ZMod p) ^ y) + (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ x) =
        (2 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ x * ((x : ZMod p) ^ (2 * a + 1))⁻¹) := fun x hx ↦ by
      have hx1 : 1 ≤ x := (mem_Icc.mp hx).1
      have hs := sum_Icc_neg_one_pow_add_half h2_ne (x - 1)
      rw [Nat.sub_add_cancel hx1] at hs
      rw [hs, show (-1 : ZMod p) ^ x = (-1 : ZMod p) ^ (x - 1) * -1 by
        rw [← pow_succ, Nat.sub_add_cancel hx1]]; ring
    rw [sum_congr rfl hinner, ← Finset.mul_sum,
      sum_neg_one_pow_inv_pow_half_zmod (p := p) (r := 2 * a + 1) ⟨a, rfl⟩,
      show (2 : ZMod p) ^ (2 * a + 1) = 2 * (4 : ZMod p) ^ a by rw [pow_succ', pow_mul]; norm_num,
      mul_inv]
    field_simp [h2_ne]; ring
  · set b : ℕ := b' + 1
    set k : ℕ := 2 * a + 2 * b + 1
    set d : ℕ := p - 1 - 2 * b
    have hfermat : ∀ x : ℕ, 1 ≤ x → x ≤ N → ((x : ZMod p) ^ (2 * b))⁻¹ = (x : ZMod p) ^ d :=
      fun x hx1 hxN ↦ inv_eq_of_mul_eq_one_right <| by
        rw [← pow_add, show 2 * b + d = p - 1 by omega,
          ZMod.pow_card_sub_one_eq_one (natCast_zmod_ne_zero_of_bounds hx1 (by omega))]
    have houter :
        4 * ∑ x ∈ Icc 1 N,
            (-1 : ZMod p) ^ (x - 1) * ((x : ZMod p) ^ (2 * a + 1))⁻¹ *
              ((∑ y ∈ Icc 1 (x - 1), (-1 : ZMod p) ^ y * ((y : ZMod p) ^ (2 * b))⁻¹) +
                (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ x * ((x : ZMod p) ^ (2 * b))⁻¹) =
          2 * ∑ j ∈ Icc 1 d, (d.choose j : ZMod p) * eulerZeroZMod p j *
            ∑ x ∈ Icc 1 N, ((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (d - j) := by
      have hterm_x : ∀ x ∈ Icc 1 N,
          (-1 : ZMod p) ^ (x - 1) * ((x : ZMod p) ^ (2 * a + 1))⁻¹ *
              ((∑ y ∈ Icc 1 (x - 1), (-1 : ZMod p) ^ y * ((y : ZMod p) ^ (2 * b))⁻¹) +
                (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ x * ((x : ZMod p) ^ (2 * b))⁻¹) =
            (2 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 d, (d.choose j : ZMod p) * eulerZeroZMod p j *
              (((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (d - j)) := fun x hx ↦ by
        have hx' := mem_Icc.mp hx
        have hy : (∑ y ∈ Icc 1 (x - 1), (-1 : ZMod p) ^ y * ((y : ZMod p) ^ (2 * b))⁻¹) =
            ∑ y ∈ Icc 1 (x - 1), (-1 : ZMod p) ^ y * (y : ZMod p) ^ d :=
          sum_congr rfl fun y hy ↦ by
            rw [hfermat y (mem_Icc.mp hy).1 (by have := (mem_Icc.mp hy).2; omega)]
        rw [hy, sum_alt_pow_zmod_eq_eulerZero (by omega) (by omega) ⟨N - b, by omega⟩ hx'.1,
          hfermat x hx'.1 hx'.2,
          show range (d + 1) = insert 0 (Icc 1 d) by
            ext j; simp only [mem_range, mem_insert, mem_Icc]; omega,
          sum_insert (by simp only [mem_Icc]; omega), Nat.choose_zero_right, Nat.cast_one, one_mul,
          eulerZeroZMod_zero hp2, one_mul, Nat.sub_zero]
        have hsign : (-1 : ZMod p) ^ (x - 1) * (-1 : ZMod p) ^ x = -1 := by
          rw [← pow_add, show (x - 1) + x = 2 * (x - 1) + 1 by omega, pow_succ, pow_mul,
            neg_one_sq, one_pow, one_mul]
        set S : ZMod p := ∑ j ∈ Icc 1 d,
          (d.choose j : ZMod p) * eulerZeroZMod p j * (x : ZMod p) ^ (d - j)
        have hstep : (-1 : ZMod p) ^ (x - 1) * ((x : ZMod p) ^ (2 * a + 1))⁻¹ *
              (-(2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ x * ((x : ZMod p) ^ d + S) +
                (2 : ZMod p)⁻¹ * (-1 : ZMod p) ^ x * (x : ZMod p) ^ d) =
            (2 : ZMod p)⁻¹ * (((x : ZMod p) ^ (2 * a + 1))⁻¹ * S) := by
          linear_combination -((x : ZMod p) ^ (2 * a + 1))⁻¹ * (2 : ZMod p)⁻¹ * S * hsign
        rw [hstep]; dsimp only [S]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [sum_congr rfl hterm_x, ← Finset.mul_sum, Finset.sum_comm, ← mul_assoc,
        show (4 : ZMod p) * (2 : ZMod p)⁻¹ = 2 by field_simp [h2_ne]; ring]
      congr 1; exact sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [houter]
    set j0 : ℕ := p - 1 - k
    have hj0_mem : j0 ∈ Icc 1 d := mem_Icc.mpr ⟨by omega, by omega⟩
    have hj0_odd : Odd j0 := ⟨N - a - b - 1, by omega⟩
    rw [sum_eq_single j0]
    · have hsum_one :
          (∑ x ∈ Icc 1 N, ((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (d - j0)) =
            -(2 : ZMod p)⁻¹ := by
        rw [show d - j0 = 2 * a + 1 by omega]
        have h1 : ∀ x ∈ Icc 1 N, ((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (2 * a + 1) = 1 :=
          fun x hx ↦ inv_mul_cancel₀ (pow_ne_zero _ (natCast_zmod_ne_zero_of_bounds
            (mem_Icc.mp hx).1 (by have := (mem_Icc.mp hx).2; omega)))
        rw [sum_congr rfl h1, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
        apply mul_left_cancel₀ h2_ne
        rw [mul_neg, mul_inv_cancel₀ h2_ne, ← Nat.cast_ofNat, ← Nat.cast_mul, h2N,
          Nat.cast_sub hp_prime.pos, CharP.cast_eq_zero, Nat.cast_one, zero_sub]
      have hchoose : (d.choose j0 : ZMod p) = -(k.choose (2 * a + 1) : ZMod p) := by
        rw [← Nat.choose_symm (by omega : j0 ≤ d), show d - j0 = 2 * a + 1 by omega]
        have hch := choose_prime_sub_one_sub_zmod (p := p) (m := 2 * a + 1) (n := 2 * b) (by omega)
        rw [show 2 * a + 1 + 2 * b = k by omega,
          show (-1 : ZMod p) ^ (2 * a + 1) = -1 by
            rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul], neg_one_mul] at hch
        exact hch
      have heuler : eulerZeroZMod p j0 =
          ((4 : ZMod p) ^ (a + b))⁻¹ * truncatedMultipleHarmonicSum (ZMod p) N ![k] := by
        rw [eulerZeroZMod, show j0 + 1 = p - k by omega,
          truncatedMultipleHarmonicSum_half_zmod_eq_bernoulli
            (p := p) (k := k) (by omega) (by omega)]
        have hk_ne : (k : ZMod p) ≠ 0 := natCast_zmod_ne_zero_of_bounds (by omega) (by omega)
        have hpk : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
          rw [Nat.cast_sub (by omega), CharP.cast_eq_zero, zero_sub]
        have h2k : (2 : ZMod p) ^ k = 2 * (4 : ZMod p) ^ (a + b) := by
          rw [show k = 2 * (a + b) + 1 by omega, pow_succ', pow_mul]; norm_num
        have h4_ne : (4 : ZMod p) ^ (a + b) ≠ 0 := by
          rw [show (4 : ZMod p) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ (pow_ne_zero _ h2_ne)
        have h2pk_eq : (2 : ZMod p) ^ (p - k) = ((4 : ZMod p) ^ (a + b))⁻¹ := by
          apply mul_left_cancel₀ (pow_ne_zero k h2_ne)
          rw [← pow_add, show k + (p - k) = p by omega, ZMod.pow_card, h2k, mul_assoc,
            mul_inv_cancel₀ h4_ne, mul_one]
        rw [hpk, h2pk_eq]; field_simp [h2_ne, hk_ne, h4_ne]; rw [h2k]; ring
      rw [hsum_one, hchoose, heuler]; field_simp [h2_ne]
    · intro j hj hne
      have hj' := mem_Icc.mp hj
      rcases Nat.even_or_odd j with hj_even | hj_odd
      · rw [eulerZeroZMod_eq_zero_of_even (by rcases hj_even with ⟨t, rfl⟩; omega) hj_even,
          mul_zero, zero_mul]
      · suffices h0 : ∑ x ∈ Icc 1 N, ((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (d - j) = 0 by
          rw [h0, mul_zero]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases (show Even (k + j) by rcases hj_odd with ⟨t, rfl⟩; exact ⟨a + b + t + 1, by omega⟩)
            with ⟨m, hm⟩
          have hhm := truncatedMultipleHarmonicSum_half_zmod_even_eq_zero (p := p) (m := m)
            (by omega) (by omega)
          rw [truncatedMultipleHarmonicSum_depth_one] at hhm
          simp only [Matrix.cons_val_zero] at hhm
          rw [← hhm]
          refine sum_congr rfl fun x hx ↦ ?_
          have hx_ne : (x : ZMod p) ≠ 0 :=
            natCast_zmod_ne_zero_of_bounds (mem_Icc.mp hx).1 (by have := (mem_Icc.mp hx).2; omega)
          apply mul_left_cancel₀ (pow_ne_zero (2 * a + 1) hx_ne)
          apply mul_left_cancel₀ (pow_ne_zero (2 * m) hx_ne)
          calc
            (x : ZMod p) ^ (2 * m) * ((x : ZMod p) ^ (2 * a + 1) *
                (((x : ZMod p) ^ (2 * a + 1))⁻¹ * (x : ZMod p) ^ (d - j)))
              = (x : ZMod p) ^ (2 * m + (d - j)) := by
                  rw [← mul_assoc ((x : ZMod p) ^ (2 * a + 1)),
                    mul_inv_cancel₀ (pow_ne_zero (2 * a + 1) hx_ne), one_mul, ← pow_add]
            _ = (x : ZMod p) ^ (2 * a + 1) := by
                  rw [show 2 * m + (d - j) = (p - 1) + (2 * a + 1) by omega, pow_add,
                    ZMod.pow_card_sub_one_eq_one hx_ne, one_mul]
            _ = (x : ZMod p) ^ (2 * m) *
                  ((x : ZMod p) ^ (2 * a + 1) * ((x : ZMod p) ^ (2 * m))⁻¹) := by
                  rw [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero (2 * m) hx_ne), mul_one]
        · rcases (show Even (j - j0) by
              rcases hj_odd with ⟨t, rfl⟩; rcases hj0_odd with ⟨s, hs⟩; exact ⟨t - s, by omega⟩)
            with ⟨m, hm⟩
          have hhm := truncatedMultipleHarmonicSum_half_zmod_even_eq_zero (p := p) (m := m)
            (by omega) (by omega)
          rw [truncatedMultipleHarmonicSum_depth_one] at hhm
          simp only [Matrix.cons_val_zero] at hhm
          rw [← hhm]
          refine sum_congr rfl fun x hx ↦ ?_
          have hx_ne : (x : ZMod p) ≠ 0 :=
            natCast_zmod_ne_zero_of_bounds (mem_Icc.mp hx).1 (by have := (mem_Icc.mp hx).2; omega)
          apply mul_left_cancel₀ (pow_ne_zero (2 * a + 1) hx_ne)
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * a + 1) hx_ne), one_mul,
            show 2 * a + 1 = (d - j) + 2 * m by omega, pow_add, mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero (2 * m) hx_ne), mul_one]
    · exact fun h ↦ absurd hj0_mem h

/-- **Hessami Pilehrood--Hessami Pilehrood--Tauraso block-index evaluation in $\mathcal{A}$ (list
form)**: for all nonnegative integers $a, b \in \mathbb{N}$,
$$\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)
  = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
    \zeta_{\mathcal{A}}^{(2)}(2a + 2b + 1)$$
in the Kontsevich--Kaneko--Zagier ring $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two (a b : ℕ) :
    finiteMultipleZetaLevelTwoList (List.replicate a 2 ++ 1 :: List.replicate b 2) =
    algebraMap ℚ KanekoZagierRing
      (((-1 : ℚ) ^ (a + b) / (4 : ℚ) ^ (a + b)) *
        ((2 * a + 2 * b + 1).choose (2 * a + 1) : ℚ)) *
      finiteMultipleZetaLevelTwo ![2 * a + 2 * b + 1] := by
  set num : ℤ := (-1 : ℤ) ^ (a + b) * ((2 * a + 2 * b + 1).choose (2 * a + 1) : ℤ)
  have hrat :
      (((-1 : ℚ) ^ (a + b) / (4 : ℚ) ^ (a + b)) *
          ((2 * a + 2 * b + 1).choose (2 * a + 1) : ℚ)) =
        (num : ℚ) / ((4 ^ (a + b) : ℕ) : ℚ) := by
    dsimp only [num]; push_cast; ring
  rw [hrat, algebraMap_rat_div_kanekoZagierRing num (pow_ne_zero (a + b) (by decide)),
    finiteMultipleZetaLevelTwoList_eq_mkKanekoZagier, finiteMultipleZetaLevelTwo_def, ← map_mul]
  refine mkKanekoZagier_eq_of_forall_gt (2 * a + 2 * b + 2) fun p hp ↦ ?_
  let : Fact p.val.Prime := ⟨p.property⟩
  dsimp only [num]
  simp only [Pi.mul_apply, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [truncatedMultipleHarmonicSum_half_zmod_replicate_two_one_replicate_two a b hp, div_eq_mul_inv]
  ring

private lemma finiteMultipleZetaLevelTwo_congr {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    (k₁ : Fin r₁ → ℕ) (k₂ : Fin r₂ → ℕ) (hk : ∀ i : Fin r₁, k₁ i = k₂ (i.cast hr)) :
    finiteMultipleZetaLevelTwo k₁ = finiteMultipleZetaLevelTwo k₂ := by
  subst hr; congr 1; ext i; exact hk i

/-- **Hessami Pilehrood--Hessami Pilehrood--Tauraso block-index evaluation in $\mathcal{A}$ (tuple
form)**: for all nonnegative integers $a, b \in \mathbb{N}$, representing $(\{2\}^a, 1, \{2\}^b)$ as
`fun i : Fin (a + 1 + b) ↦ if i.1 = a then 1 else 2`,
$$\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)
  = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
    \zeta_{\mathcal{A}}^{(2)}(2a + 2b + 1)$$
in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwo_replicate_two_one_replicate_two (a b : ℕ) :
    finiteMultipleZetaLevelTwo (fun i : Fin (a + 1 + b) ↦ if i.val = a then 1 else 2) =
    algebraMap ℚ KanekoZagierRing
      (((-1 : ℚ) ^ (a + b) / (4 : ℚ) ^ (a + b)) *
        ((2 * a + 2 * b + 1).choose (2 * a + 1) : ℚ)) *
      finiteMultipleZetaLevelTwo ![2 * a + 2 * b + 1] := by
  rw [← finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two a b,
    finiteMultipleZetaLevelTwoList_def]
  set L : List ℕ := List.replicate a 2 ++ 1 :: List.replicate b 2
  have hlen : a + 1 + b = L.length := by
    simp only [L, List.length_append, List.length_cons, List.length_replicate]; omega
  refine finiteMultipleZetaLevelTwo_congr hlen _ _ fun i ↦ ?_
  simp only [L, List.get_eq_getElem, Fin.val_cast]
  rcases lt_trichotomy i.val a with hlt | heq | hgt
  · rw [ite_eq_right (ne_of_lt hlt), List.getElem_append_left (by simp [hlt]),
      List.getElem_replicate]
  · rw [ite_eq_left heq, List.getElem_append_right (by simp [heq])]; simp [heq]
  · rw [ite_eq_right (ne_of_gt hgt), List.getElem_append_right (by simp; omega)]
    have hidx : i.val - (List.replicate a 2).length = (i.val - a - 1) + 1 := by
      simp only [List.length_replicate]; omega
    simp only [hidx, List.getElem_cons_succ, List.getElem_replicate]

/-- **Bernoulli evaluation of $\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)$ in $\mathcal{A}$**:
for all $a, b \in \mathbb{N}$ with $a + b \ge 1$,
$$\zeta_{\mathcal{A}}^{(2)}(\{2\}^a, 1, \{2\}^b)
  = \frac{(-1)^{a+b}}{4^{a+b}} \binom{2a + 2b + 1}{2a + 1}
    \bigl(2 - 2^{2a + 2b + 1}\bigr)\, Z_{\mathcal{A}}(2a + 2b + 1)$$
in $\mathcal{A}$. -/
theorem finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two_eq_bernoulli
    {a b : ℕ} (hab : 1 ≤ a + b) :
    finiteMultipleZetaLevelTwoList (List.replicate a 2 ++ 1 :: List.replicate b 2) =
    algebraMap ℚ KanekoZagierRing
      (((-1 : ℚ) ^ (a + b) / (4 : ℚ) ^ (a + b)) *
        ((2 * a + 2 * b + 1).choose (2 * a + 1) : ℚ)) *
      (2 - (2 : KanekoZagierRing) ^ (2 * a + 2 * b + 1)) *
      bernoulliKanekoZagier (2 * a + 2 * b + 1) := by
  rw [finiteMultipleZetaLevelTwoList_replicate_two_one_replicate_two a b,
    finiteMultipleZetaLevelTwo_eq_bernoulli (by omega), mul_assoc]

/-- Concrete non-vacuity witness at $p = 5$ and $(a, b) = (1, 0)$:
$H_2^{(\mathbb{Z}/5\mathbb{Z})}(2, 1) = 3 \ne 0$, agreeing with
$\frac{-1}{4} \binom{3}{3} H_2^{(\mathbb{Z}/5\mathbb{Z})}(3)$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicList_half_zmod_five_two_one :
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    truncatedMultipleHarmonicList (ZMod 5) 2 [2, 1] = 3 ∧
      truncatedMultipleHarmonicList (ZMod 5) 2 [2, 1] ≠ 0 ∧
      truncatedMultipleHarmonicList (ZMod 5) 2 [2, 1] =
        ((-1 : ZMod 5) ^ (1 + 0) / (4 : ZMod 5) ^ (1 + 0)) *
          ((2 * 1 + 2 * 0 + 1).choose (2 * 1 + 1) : ZMod 5) *
          truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hthm := truncatedMultipleHarmonicSum_half_zmod_replicate_two_one_replicate_two
    (p := 5) 1 0 (by decide)
  have hthm' : truncatedMultipleHarmonicList (ZMod 5) 2 [2, 1] =
      ((-1 : ZMod 5) ^ (1 + 0) / (4 : ZMod 5) ^ (1 + 0)) *
        ((2 * 1 + 2 * 0 + 1).choose (2 * 1 + 1) : ZMod 5) *
        truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] := hthm
  have hval : truncatedMultipleHarmonicList (ZMod 5) 2 [2, 1] = 3 := by
    have h4inv : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have h3 : truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] = 3 := by
      simpa using truncatedMultipleHarmonicSum_half_zmod_five_three.1
    rw [hthm', h3, div_eq_mul_inv]
    simp only [Nat.add_zero, pow_one, mul_one, Nat.mul_zero, Nat.choose_self, Nat.cast_one,
      h4inv]
    decide
  exact ⟨hval, by rw [hval]; decide, hthm'⟩

/-- Concrete non-vacuity witness at $p = 5$ and $(a, b) = (0, 1)$:
$H_2^{(\mathbb{Z}/5\mathbb{Z})}(1, 2) = 4 \ne 0$, agreeing with
$\frac{-1}{4} \binom{3}{1} H_2^{(\mathbb{Z}/5\mathbb{Z})}(3)$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicList_half_zmod_five_one_two :
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    truncatedMultipleHarmonicList (ZMod 5) 2 [1, 2] = 4 ∧
      truncatedMultipleHarmonicList (ZMod 5) 2 [1, 2] ≠ 0 ∧
      truncatedMultipleHarmonicList (ZMod 5) 2 [1, 2] =
        ((-1 : ZMod 5) ^ (0 + 1) / (4 : ZMod 5) ^ (0 + 1)) *
          ((2 * 0 + 2 * 1 + 1).choose (2 * 0 + 1) : ZMod 5) *
          truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hthm := truncatedMultipleHarmonicSum_half_zmod_replicate_two_one_replicate_two
    (p := 5) 0 1 (by decide)
  have hthm' : truncatedMultipleHarmonicList (ZMod 5) 2 [1, 2] =
      ((-1 : ZMod 5) ^ (0 + 1) / (4 : ZMod 5) ^ (0 + 1)) *
        ((2 * 0 + 2 * 1 + 1).choose (2 * 0 + 1) : ZMod 5) *
        truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] := hthm
  have hval : truncatedMultipleHarmonicList (ZMod 5) 2 [1, 2] = 4 := by
    have h4inv : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
    have h3 : truncatedMultipleHarmonicSum (ZMod 5) 2 ![3] = 3 := by
      simpa using truncatedMultipleHarmonicSum_half_zmod_five_three.1
    rw [hthm', h3, div_eq_mul_inv]
    simp only [Nat.zero_add, pow_one, Nat.mul_zero, mul_one,
      show (3 : ℕ).choose 1 = 3 by decide, h4inv]
    decide
  exact ⟨hval, by rw [hval]; decide, hthm'⟩

/-- Sharpness witness for the prime bound $2a + 2b + 2 < p$ at $p = 3$ and $(a, b) = (1, 0)$:
$H_1^{(\mathbb{Z}/3\mathbb{Z})}(2, 1) = 0 \ne 2 =
  \frac{-1}{4} \binom{3}{3} H_1^{(\mathbb{Z}/3\mathbb{Z})}(3)$ in $\mathbb{Z}/3\mathbb{Z}$. -/
theorem truncatedMultipleHarmonicList_half_zmod_three_two_one_sharp :
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    truncatedMultipleHarmonicList (ZMod 3) 1 [2, 1] = 0 ∧
      truncatedMultipleHarmonicList (ZMod 3) 1 [2, 1] ≠
        ((-1 : ZMod 3) ^ (1 + 0) / (4 : ZMod 3) ^ (1 + 0)) *
          ((2 * 1 + 2 * 0 + 1).choose (2 * 1 + 1) : ZMod 3) *
          truncatedMultipleHarmonicSum (ZMod 3) 1 ![3] := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hlhs : truncatedMultipleHarmonicList (ZMod 3) 1 [2, 1] = 0 :=
    truncatedMultipleHarmonicSum_of_lt (ZMod 3) (by decide) [2, 1].get
  have h1_3 : truncatedMultipleHarmonicSum (ZMod 3) 1 ![3] = 1 := by
    rw [truncatedMultipleHarmonicSum_depth_one, Icc_self, sum_singleton]; simp
  refine ⟨hlhs, ?_⟩
  rw [hlhs, h1_3, div_eq_mul_inv]
  have h4 : (4 : ZMod 3) = 1 := by decide
  norm_num [Nat.choose, h4]
  decide

end BlockIndexTheorem

end MultipleZeta
