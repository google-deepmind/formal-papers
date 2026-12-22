module

public import PaperLib.Combinatorics.Enumerative.SchurPartition.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial

/-!
# Alladi--Schur Polynomials, Parity Shift Recurrences, and Schur's Partition Theorem

Polynomial generating-function proof (under standard Lean axioms) of Andrews' weighted refinement of
the Alladi--Schur theorem and Schur's 1926 partition theorem in `(ℤ[q])[x]`
(`Polynomial (Polynomial ℤ)`), where the inner indeterminate represents `q` and the outer
indeterminate represents `x`.

For each upper part bound `N : ℤ`, the **Alladi--Schur polynomial**
`PaperLib.Nat.Partition.alladiSchurPoly` (`d_N(x)`) encodes the bounded weighted Schur partition
counts `schurWeightedBoundedCount N m n` (`D_N(m, n)`) as bivariate coefficients
`[x^m][q^n] d_N(x) = D_N(m, n)`. Using the `q`-shift ring endomorphism
`PaperLib.Nat.Partition.bivShiftQ` (`f(x) ↦ f(x q^k)`) and the trinomial factors
`PaperLib.Nat.Partition.alladiSchurLambda` (`\lambda_N(x) = 1 + x q^{2N - 1} + x^2 q^{4N - 2}`)
and finite products `PaperLib.Nat.Partition.alladiSchurFactor`
(`p_n(x) = \prod_{i = 1}^n \lambda_i(x)`), the largest-part recurrence for `D_N(m, n)` lifts to a
polynomial recurrence (`alladiSchurPoly_rec`) and thence by simultaneous strong induction
modulo `6` to Andrews' even and odd `q`-shift recurrences (`alladiSchurPoly_two_mul`,
`alladiSchurPoly_two_mul_sub_one`). Stabilizing `N` yields the two-parameter recurrence for
`(schurWeighted m n).card`, Andrews' refinement
`(oddAtMostTwiceOfCard m n).card = (schurWeighted m n).card`, coefficient stabilization of
`alladiSchurFactor K` for `n < 2 * K`, and Schur's 1926 partition theorem
`(oddAtMostTwice n).card = (schurPartitions n).card`.

## Main definitions

- `PaperLib.Nat.Partition.bivShiftQ`, `PaperLib.Nat.Partition.alladiSchurPoly`,
  `PaperLib.Nat.Partition.alladiSchurLambda`, `PaperLib.Nat.Partition.alladiSchurFactor`

## Main results

- `PaperLib.Nat.Partition.bivShiftQ_add`, `PaperLib.Nat.Partition.coeff_bivShiftQ`,
  `PaperLib.Nat.Partition.coeff_coeff_bivShiftQ`,
  `PaperLib.Nat.Partition.coeff_coeff_alladiSchurLambda_one_mul_bivShiftQ_two`,
  `PaperLib.Nat.Partition.bivShiftQ_two_alladiSchurLambda`,
  `PaperLib.Nat.Partition.alladiSchurFactor_succ_eq_mul_bivShiftQ`,
  `PaperLib.Nat.Partition.coeff_one_alladiSchurFactor`
- `PaperLib.Nat.Partition.coeff_coeff_alladiSchurPoly`,
  `PaperLib.Nat.Partition.coeff_zero_alladiSchurPoly`,
  `PaperLib.Nat.Partition.coeff_one_alladiSchurPoly`,
  `PaperLib.Nat.Partition.alladiSchurPoly_of_nonpos`,
  `PaperLib.Nat.Partition.alladiSchurPoly_rec`, `PaperLib.Nat.Partition.alladiSchurPoly_one`,
  `PaperLib.Nat.Partition.alladiSchurPoly_two`, `PaperLib.Nat.Partition.alladiSchurPoly_three`,
  `PaperLib.Nat.Partition.alladiSchurPoly_four`, `PaperLib.Nat.Partition.alladiSchurPoly_five`,
  `PaperLib.Nat.Partition.alladiSchurPoly_six`
- `PaperLib.Nat.Partition.alladiSchurPoly_two_mul`,
  `PaperLib.Nat.Partition.alladiSchurPoly_two_mul_sub_one`,
  `PaperLib.Nat.Partition.alladiSchurPoly_three_sub_odd_rhs`,
  `PaperLib.Nat.Partition.alladiSchurPoly_three_ne_odd_rhs`
- `PaperLib.Nat.Partition.card_schurWeighted_zero_left`,
  `PaperLib.Nat.Partition.card_schurWeighted_rec`,
  `PaperLib.Nat.Partition.card_oddAtMostTwiceOfCard_eq_card_schurWeighted`,
  `PaperLib.Nat.Partition.coeff_coeff_alladiSchurFactor_eq_card`,
  `PaperLib.Nat.Partition.coeff_coeff_alladiSchurFactor_eq_card_schurWeighted`,
  `PaperLib.Nat.Partition.card_oddAtMostTwice_eq_card_schurPartitions`

## References

- G. E. Andrews, *A new generalization of Schur's second partition theorem*, Acta Arith. **14**
  (1968), 429–434, `doi:10.4064/aa-14-4-429-434`.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- K. Alladi and B. Gordon, *Generalizations of Schur's partition theorem*, Manuscripta Math. **79**
  (1993), 113–126, `doi:10.1007/bf02568332`.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* Yazan Alamoudi, *On a nonnegativity conjecture of Andrews*, arXiv:2508.10871 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat.Partition

/-! ### Section 1: Definitions of `q`-Shifts, Alladi--Schur Polynomials & Trinomial Products -/

/-- The `q`-shift ring endomorphism `f(x) ↦ f(x q^k)` on `(ℤ[q])[x]`
(`Polynomial (Polynomial ℤ)`), fixing the inner coefficient ring `ℤ[q]` elementwise and sending the
outer indeterminate `x` to `x q^k`. -/
@[expose] noncomputable def bivShiftQ (k : ℕ) :
    Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℤ) :=
  Polynomial.eval₂RingHom Polynomial.C
    (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k) * Polynomial.X)

/-- Definitional expansion of `PaperLib.Nat.Partition.bivShiftQ`. -/
theorem bivShiftQ_def (k : ℕ) :
    bivShiftQ k =
      Polynomial.eval₂RingHom Polynomial.C
        (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k) * Polynomial.X) := rfl

/-- The Alladi--Schur polynomial `d_N(x) ∈ (ℤ[q])[x]` (`Polynomial (Polynomial ℤ)`), defined for
`N : ℤ` via `N_+ = N.toNat` as `\sum_{m = 0}^{2 N_+} (\sum_{n = 0}^{N_+^2} D_N(m, n) q^n) x^m`. -/
@[expose] noncomputable def alladiSchurPoly (N : ℤ) : Polynomial (Polynomial ℤ) :=
  ∑ m ∈ Finset.range (2 * N.toNat + 1),
    Polynomial.C
      (∑ n ∈ Finset.range (N.toNat ^ 2 + 1),
        Polynomial.C (schurWeightedBoundedCount N m n : ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ n) *
      Polynomial.X ^ m

/-- Definitional expansion of `PaperLib.Nat.Partition.alladiSchurPoly`. -/
theorem alladiSchurPoly_def (N : ℤ) :
    alladiSchurPoly N =
      ∑ m ∈ Finset.range (2 * N.toNat + 1),
        Polynomial.C
          (∑ n ∈ Finset.range (N.toNat ^ 2 + 1),
            Polynomial.C (schurWeightedBoundedCount N m n : ℤ) *
              (Polynomial.X : Polynomial ℤ) ^ n) *
          Polynomial.X ^ m := rfl

/-- The trinomial factor polynomial `1 + x q^{2N - 1} + x^2 q^{4N - 2} ∈ (ℤ[q])[x]`, representing
`\lambda_N(x)` for `1 ≤ N` (with natural subtraction evaluating `2 * 0 - 1 = 0` and
`4 * 0 - 2 = 0` at `N = 0`). -/
@[expose] noncomputable def alladiSchurLambda (N : ℕ) : Polynomial (Polynomial ℤ) :=
  1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N - 1)) * Polynomial.X +
    Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (4 * N - 2)) * Polynomial.X ^ 2

/-- Definitional expansion of `PaperLib.Nat.Partition.alladiSchurLambda`. -/
theorem alladiSchurLambda_def (N : ℕ) :
    alladiSchurLambda N =
      1 + Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N - 1)) * Polynomial.X +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (4 * N - 2)) * Polynomial.X ^ 2 := rfl

/-- The finite trinomial product `p_n(x) = \prod_{i = 1}^n \lambda_i(x) ∈ (ℤ[q])[x]`. -/
@[expose] noncomputable def alladiSchurFactor (n : ℕ) : Polynomial (Polynomial ℤ) :=
  ∏ i ∈ Finset.Icc 1 n, alladiSchurLambda i

/-- Definitional expansion of `PaperLib.Nat.Partition.alladiSchurFactor`. -/
theorem alladiSchurFactor_def (n : ℕ) :
    alladiSchurFactor n = ∏ i ∈ Finset.Icc 1 n, alladiSchurLambda i := rfl

/-! ### Section 2: Algebraic Properties of `q`-Shifts and Trinomial Products -/

/-- `bivShiftQ k` fixes scalar polynomials `p ∈ ℤ[q]` (`Polynomial.C p`). -/
@[simp]
theorem bivShiftQ_C (k : ℕ) (p : Polynomial ℤ) :
    bivShiftQ k (Polynomial.C p) = Polynomial.C p := by
  simp [bivShiftQ_def]

/-- `bivShiftQ k` sends the outer indeterminate `x` to `q^k x`. -/
@[simp]
theorem bivShiftQ_X (k : ℕ) :
    bivShiftQ k Polynomial.X =
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ k) * Polynomial.X := by
  simp [bivShiftQ_def]

/-- At shift `k = 0`, `bivShiftQ 0` is the identity on `(ℤ[q])[x]`. -/
@[simp]
theorem bivShiftQ_zero (f : Polynomial (Polynomial ℤ)) : bivShiftQ 0 f = f := by
  simp [bivShiftQ_def]

/-- Action of `bivShiftQ k` on a bivariate monomial `q^b x^a`, shifting the `q`-exponent to
`b + k * a`. -/
theorem bivShiftQ_C_X_pow_mul_X_pow (k a b : ℕ) :
    bivShiftQ k (Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ b) * Polynomial.X ^ a) =
      Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (b + k * a)) * Polynomial.X ^ a := by
  simp only [map_mul, map_pow, bivShiftQ_C, bivShiftQ_X, pow_add, pow_mul]
  ring

/-- Semigroup composition law for `q`-shifts: applying `bivShiftQ j` followed by `bivShiftQ k`
equals `bivShiftQ (j + k)`. -/
theorem bivShiftQ_add (j k : ℕ) (f : Polynomial (Polynomial ℤ)) :
    bivShiftQ k (bivShiftQ j f) = bivShiftQ (j + k) f := by
  change ((bivShiftQ k).comp (bivShiftQ j)) f = bivShiftQ (j + k) f
  refine RingHom.congr_fun (Polynomial.ringHom_ext (fun p ↦ ?_) ?_) f
  · simp
  · simp [← mul_assoc, ← pow_add]

/-- Extracting `[x^m]` after `bivShiftQ k` multiplies the `m`-th `ℤ[q]`-coefficient by
`q^{k * m}`. -/
theorem coeff_bivShiftQ (k m : ℕ) (f : Polynomial (Polynomial ℤ)) :
    (bivShiftQ k f).coeff m = f.coeff m * Polynomial.X ^ (k * m) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial d a =>
    rw [bivShiftQ_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow,
      ← Polynomial.C_pow, ← pow_mul, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; rfl
    · simp

/-- Bivariate coefficient rule `[x^m][q^n] f(x q^k) = \mathbf{1}_{k * m ≤ n} [x^m][q^{n - k * m}]
f(x)`. -/
theorem coeff_coeff_bivShiftQ (k m n : ℕ) (f : Polynomial (Polynomial ℤ)) :
    ((bivShiftQ k f).coeff m).coeff n =
      if k * m ≤ n then (f.coeff m).coeff (n - k * m) else 0 := by
  rw [coeff_bivShiftQ, Polynomial.coeff_mul_X_pow']

/-- Explicit expansion `\lambda_1(x) = 1 + x q + x^2 q^2`. -/
theorem alladiSchurLambda_one :
    alladiSchurLambda 1 =
      1 + Polynomial.C Polynomial.X * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 := by
  simp [alladiSchurLambda_def]

/-- The `[x^0]` coefficient of `\lambda_N(x)` is `1` for every `N : ℕ`. -/
@[simp]
theorem coeff_zero_alladiSchurLambda (N : ℕ) : (alladiSchurLambda N).coeff 0 = 1 := by
  simp [alladiSchurLambda_def]

/-- Every trinomial factor `alladiSchurLambda N` is nonzero in `(ℤ[q])[x]`. -/
theorem alladiSchurLambda_ne_zero (N : ℕ) : alladiSchurLambda N ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p ↦ p.coeff 0) h
  simp at h0

/-- For `1 ≤ N`, shifting `\lambda_N(x)` by `x ↦ x q^2` yields `\lambda_{N + 1}(x)`. -/
theorem bivShiftQ_two_alladiSchurLambda {N : ℕ} (hN : 1 ≤ N) :
    bivShiftQ 2 (alladiSchurLambda N) = alladiSchurLambda (N + 1) := by
  have h1 : 2 * (N + 1) - 1 = (2 * N - 1) + 2 := by omega
  have h2 : 4 * (N + 1) - 2 = (4 * N - 2) + 4 := by omega
  rw [alladiSchurLambda_def, alladiSchurLambda_def, h1, h2]
  simp only [map_add, map_one, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X, pow_add]
  ring

private theorem coeff_coeff_C_X_pow_mul_X_pow_mul (a b : ℕ) (f : Polynomial (Polynomial ℤ))
    (m n : ℕ) :
    ((Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ b) * Polynomial.X ^ a * f).coeff m).coeff n =
      if a ≤ m ∧ b ≤ n then (f.coeff (m - a)).coeff (n - b) else 0 := by
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
  by_cases ha : a ≤ m <;> by_cases hb : b ≤ n <;> simp [ha, hb]

/-- At `[x^0]`, `bivShiftQ k` preserves the constant-in-`x` coefficient `(bivShiftQ k f).coeff 0 =
f.coeff 0`. -/
@[simp]
theorem coeff_zero_bivShiftQ (k : ℕ) (f : Polynomial (Polynomial ℤ)) :
    (bivShiftQ k f).coeff 0 = f.coeff 0 := by
  rw [coeff_bivShiftQ, mul_zero, pow_zero, mul_one]

/-- Multiplying `bivShiftQ 2 h` by `\lambda_1(x)` preserves the `[x^0]` coefficient `h.coeff 0`. -/
theorem coeff_zero_alladiSchurLambda_one_mul_bivShiftQ_two (h : Polynomial (Polynomial ℤ)) :
    (alladiSchurLambda 1 * bivShiftQ 2 h).coeff 0 = h.coeff 0 := by
  simp

/-- Bivariate `[x^0][q^n]` coefficient of `(1 + x q + x^2 q^2) h(x q^2)` equals
`[x^0][q^n] h(x)`. -/
theorem coeff_coeff_zero_alladiSchurLambda_one_mul_bivShiftQ_two (n : ℕ)
    (h : Polynomial (Polynomial ℤ)) :
    ((alladiSchurLambda 1 * bivShiftQ 2 h).coeff 0).coeff n = (h.coeff 0).coeff n := by
  rw [coeff_zero_alladiSchurLambda_one_mul_bivShiftQ_two]

/-- For `1 ≤ m`, extracting `[x^m][q^n]` from `\lambda_1(x) h(x q^2)` yields the three-term shifted
coefficient combination at `(m, n - 2m)`, `(m - 1, n + 1 - 2m)`, and `(m - 2, n + 2 - 2m)`. -/
theorem coeff_coeff_alladiSchurLambda_one_mul_bivShiftQ_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (h : Polynomial (Polynomial ℤ)) :
    ((alladiSchurLambda 1 * bivShiftQ 2 h).coeff m).coeff n =
      (if 2 * m ≤ n then (h.coeff m).coeff (n - 2 * m) else 0) +
        (if 2 * m - 1 ≤ n then (h.coeff (m - 1)).coeff (n + 1 - 2 * m) else 0) +
        (if 2 ≤ m ∧ 2 * m - 2 ≤ n then (h.coeff (m - 2)).coeff (n + 2 - 2 * m) else 0) := by
  have hexp :
      alladiSchurLambda 1 * bivShiftQ 2 h =
        bivShiftQ 2 h +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ 1) * Polynomial.X ^ 1 * bivShiftQ 2 h +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ 2) * Polynomial.X ^ 2 * bivShiftQ 2 h := by
    rw [alladiSchurLambda_one, pow_one, pow_one]
    ring
  rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    coeff_coeff_bivShiftQ, coeff_coeff_C_X_pow_mul_X_pow_mul, coeff_coeff_C_X_pow_mul_X_pow_mul]
  congr 1
  · congr 1
    split_ifs with hcond h1 h1
    · rw [coeff_coeff_bivShiftQ]
      split_ifs with hs
      · congr 1; omega
      · omega
    · rw [coeff_coeff_bivShiftQ]
      split_ifs with hs
      · omega
      · rfl
    · exfalso; exact hcond ⟨hm, by omega⟩
    · rfl
  · split_ifs with hcond h2 h2
    · rw [coeff_coeff_bivShiftQ]
      split_ifs with hs
      · congr 1; omega
      · omega
    · rw [coeff_coeff_bivShiftQ]
      split_ifs with hs
      · omega
      · rfl
    · exfalso; exact hcond ⟨h2.1, by omega⟩
    · rfl

/-- The empty product `p_0(x)` equals `1`. -/
@[simp]
theorem alladiSchurFactor_zero : alladiSchurFactor 0 = 1 := by
  simp [alladiSchurFactor_def]

/-- Right-factor step `p_{n + 1}(x) = p_n(x) \lambda_{n + 1}(x)`. -/
theorem alladiSchurFactor_succ (n : ℕ) :
    alladiSchurFactor (n + 1) = alladiSchurFactor n * alladiSchurLambda (n + 1) := by
  rw [alladiSchurFactor_def, alladiSchurFactor_def, Finset.prod_Icc_succ_top (by omega)]

/-- `q`-shift factorization `p_{n + 1}(x) = \lambda_1(x) p_n(x q^2)`. -/
theorem alladiSchurFactor_succ_eq_mul_bivShiftQ (n : ℕ) :
    alladiSchurFactor (n + 1) = alladiSchurLambda 1 * bivShiftQ 2 (alladiSchurFactor n) := by
  induction n with
  | zero => simp [alladiSchurFactor_succ]
  | succ n ih =>
    conv_lhs => rw [alladiSchurFactor_succ (n + 1), ih]
    rw [mul_assoc, ← bivShiftQ_two_alladiSchurLambda (by omega : 1 ≤ n + 1), ← map_mul,
      ← alladiSchurFactor_succ n]

/-- The `[x^0]` coefficient of `p_n(x)` is `1` for every `n : ℕ`. -/
@[simp]
theorem coeff_zero_alladiSchurFactor (n : ℕ) : (alladiSchurFactor n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alladiSchurFactor_succ, Polynomial.mul_coeff_zero, ih, coeff_zero_alladiSchurLambda,
      mul_one]

/-- The `[x^1]` coefficient of `p_n(x)` is `\sum_{i = 1}^n q^{2i - 1}`. -/
theorem coeff_one_alladiSchurFactor (n : ℕ) :
    (alladiSchurFactor n).coeff 1 =
      ∑ i ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ (2 * i - 1) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    have hexp :
        alladiSchurFactor n * alladiSchurLambda (n + 1) =
          alladiSchurFactor n +
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * (n + 1) - 1)) *
              (Polynomial.X * alladiSchurFactor n) +
            Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (4 * (n + 1) - 2)) *
              (Polynomial.X ^ 2 * alladiSchurFactor n) := by
      rw [alladiSchurLambda_def]
      ring
    have hpow2 : ((Polynomial.X ^ 2 * alladiSchurFactor n).coeff 1) = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with h2
      · omega
      · rfl
    rw [alladiSchurFactor_succ, hexp, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul (alladiSchurFactor n) 0, hpow2, coeff_zero_alladiSchurFactor,
      mul_one, mul_zero, add_zero, ih, Finset.sum_Icc_succ_top (by omega)]

/-- Every finite trinomial product `alladiSchurFactor n` is nonzero in `(ℤ[q])[x]`. -/
theorem alladiSchurFactor_ne_zero (n : ℕ) : alladiSchurFactor n ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p ↦ p.coeff 0) h
  simp at h0

/-! ### Section 3: Alladi--Schur Coefficients, Initial Collapse & Largest-Part Recurrence -/

/-- Exact bivariate coefficient identity `[x^m][q^n] d_N(x) = D_N(m, n)` for all `N : ℤ` and
`m, n : ℕ`. -/
@[simp, grind =]
theorem coeff_coeff_alladiSchurPoly (N : ℤ) (m n : ℕ) :
    ((alladiSchurPoly N).coeff m).coeff n = (schurWeightedBoundedCount N m n : ℤ) := by
  rw [alladiSchurPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hn
    · rfl
    · symm
      rcases le_or_gt N 0 with hN | hN
      · have hto0 : N.toNat = 0 := Int.toNat_of_nonpos hN
        rw [hto0] at hn
        rw [schurWeightedBoundedCount_of_nonpos hN]
        split_ifs with h0
        · omega
        · rfl
      · rw [schurWeightedBoundedCount_eq_zero_of_sq_lt (by omega) (by omega), Nat.cast_zero]
  · simp only [Polynomial.coeff_zero]
    symm
    rcases le_or_gt N 0 with hN | hN
    · have hto0 : N.toNat = 0 := Int.toNat_of_nonpos hN
      rw [hto0] at hm
      rw [schurWeightedBoundedCount_of_nonpos hN]
      split_ifs with h0
      · omega
      · rfl
    · rw [schurWeightedBoundedCount_eq_zero_of_two_mul_toNat_lt (by omega) (by omega),
        Nat.cast_zero]

/-- Every bivariate coefficient of `alladiSchurPoly N` is nonnegative. -/
theorem coeff_coeff_alladiSchurPoly_nonneg (N : ℤ) (m n : ℕ) :
    0 ≤ ((alladiSchurPoly N).coeff m).coeff n := by
  rw [coeff_coeff_alladiSchurPoly]
  exact Int.natCast_nonneg _

/-- For every `N : ℤ`, the `[x^0]` coefficient of `d_N(x)` is `1`. -/
@[simp]
theorem coeff_zero_alladiSchurPoly (N : ℤ) : (alladiSchurPoly N).coeff 0 = 1 := by
  ext n
  rw [coeff_coeff_alladiSchurPoly, Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', schurWeightedBoundedCount_zero_left_of_pos N hn]

/-- For `0 ≤ N`, the `[x^1]` coefficient of `d_N(x)` is the sum of `q^n` over odd `n ∈ [1, N]`. -/
theorem coeff_one_alladiSchurPoly {N : ℤ} (hN : 0 ≤ N) :
    (alladiSchurPoly N).coeff 1 =
      ∑ n ∈ (Finset.Icc 1 N.toNat).filter Odd, (Polynomial.X : Polynomial ℤ) ^ n := by
  have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
  ext n
  rw [coeff_coeff_alladiSchurPoly, schurWeightedBoundedCount_one_left, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_Icc]
  by_cases h1 : Odd n ∧ (n : ℤ) ≤ N
  · have h2 : (1 ≤ n ∧ n ≤ N.toNat) ∧ Odd n := by
      rcases h1 with ⟨⟨k, hk⟩, hle⟩
      exact ⟨⟨by omega, by omega⟩, ⟨k, hk⟩⟩
    simp [h1, h2]
  · have h2 : ¬ ((1 ≤ n ∧ n ≤ N.toNat) ∧ Odd n) := fun ⟨⟨_, _hle⟩, hodd⟩ ↦ h1 ⟨hodd, by omega⟩
    simp [h1, h2]

/-- Every Alladi--Schur polynomial `alladiSchurPoly N` is nonzero in `(ℤ[q])[x]`. -/
theorem alladiSchurPoly_ne_zero (N : ℤ) : alladiSchurPoly N ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p ↦ p.coeff 0) h
  simp at h0

/-- Nonpositive collapse: `d_N(x) = 1` for every integer `N ≤ 0`. -/
theorem alladiSchurPoly_of_nonpos {N : ℤ} (hN : N ≤ 0) : alladiSchurPoly N = 1 := by
  ext m n
  rw [coeff_coeff_alladiSchurPoly, schurWeightedBoundedCount_of_nonpos hN]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one, hm.ne']

/-- At `N = 0`, `d_0(x) = 1`. -/
@[simp]
theorem alladiSchurPoly_zero : alladiSchurPoly 0 = 1 :=
  alladiSchurPoly_of_nonpos (le_refl 0)

/-- At `N = -1`, `d_{-1}(x) = 1`. -/
@[simp]
theorem alladiSchurPoly_neg_one : alladiSchurPoly (-1) = 1 :=
  alladiSchurPoly_of_nonpos (by omega)

/-- Largest-part polynomial recurrence for `1 ≤ N`:
`d_N(x) = d_{N - 1}(x) + x^{1 + \chi_2(N)} q^N d_{N - 3 - \chi_3(N)}(x)`. -/
theorem alladiSchurPoly_rec {N : ℤ} (hN : 1 ≤ N) :
    alladiSchurPoly N =
      alladiSchurPoly (N - 1) +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ N.toNat) *
          Polynomial.X ^ (1 + dvdIndicator 2 N) *
          alladiSchurPoly (N - 3 - (dvdIndicator 3 N : ℤ)) := by
  ext m n
  rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_coeff_alladiSchurPoly,
    coeff_coeff_alladiSchurPoly, coeff_coeff_C_X_pow_mul_X_pow_mul,
    schurWeightedBoundedCount_rec hN m n, Nat.cast_add]
  congr 1
  split_ifs with h
  · rw [coeff_coeff_alladiSchurPoly]
  · rfl

/-- Largest-part recurrence when `1 ≤ N`, `¬ (2 : ℤ) ∣ N`, and `¬ (3 : ℤ) ∣ N`:
`d_N(x) = d_{N - 1}(x) + x q^N d_{N - 3}(x)`. -/
theorem alladiSchurPoly_rec_of_not_dvd_two_of_not_dvd_three {N : ℤ}
    (hN : 1 ≤ N) (h2 : ¬ (2 : ℤ) ∣ N) (h3 : ¬ (3 : ℤ) ∣ N) :
    alladiSchurPoly N =
      alladiSchurPoly (N - 1) +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ N.toNat) * Polynomial.X *
          alladiSchurPoly (N - 3) := by
  rw [alladiSchurPoly_rec hN, dvdIndicator_of_not_dvd h2, dvdIndicator_of_not_dvd h3]
  simp

/-- Largest-part recurrence when `1 ≤ N`, `¬ (2 : ℤ) ∣ N`, and `(3 : ℤ) ∣ N`:
`d_N(x) = d_{N - 1}(x) + x q^N d_{N - 4}(x)`. -/
theorem alladiSchurPoly_rec_of_not_dvd_two_of_dvd_three {N : ℤ}
    (hN : 1 ≤ N) (h2 : ¬ (2 : ℤ) ∣ N) (h3 : (3 : ℤ) ∣ N) :
    alladiSchurPoly N =
      alladiSchurPoly (N - 1) +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ N.toNat) * Polynomial.X *
          alladiSchurPoly (N - 4) := by
  have hsub : N - 3 - 1 = N - 4 := by omega
  rw [alladiSchurPoly_rec hN, dvdIndicator_of_not_dvd h2, dvdIndicator_of_dvd h3, Nat.cast_one,
    hsub]
  simp

/-- Largest-part recurrence when `1 ≤ N`, `(2 : ℤ) ∣ N`, and `¬ (3 : ℤ) ∣ N`:
`d_N(x) = d_{N - 1}(x) + x^2 q^N d_{N - 3}(x)`. -/
theorem alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three {N : ℤ}
    (hN : 1 ≤ N) (h2 : (2 : ℤ) ∣ N) (h3 : ¬ (3 : ℤ) ∣ N) :
    alladiSchurPoly N =
      alladiSchurPoly (N - 1) +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ N.toNat) * Polynomial.X ^ 2 *
          alladiSchurPoly (N - 3) := by
  rw [alladiSchurPoly_rec hN, dvdIndicator_of_dvd h2, dvdIndicator_of_not_dvd h3]
  simp

/-- Largest-part recurrence when `1 ≤ N`, `(2 : ℤ) ∣ N`, and `(3 : ℤ) ∣ N`:
`d_N(x) = d_{N - 1}(x) + x^2 q^N d_{N - 4}(x)`. -/
theorem alladiSchurPoly_rec_of_dvd_two_of_dvd_three {N : ℤ}
    (hN : 1 ≤ N) (h2 : (2 : ℤ) ∣ N) (h3 : (3 : ℤ) ∣ N) :
    alladiSchurPoly N =
      alladiSchurPoly (N - 1) +
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ N.toNat) * Polynomial.X ^ 2 *
          alladiSchurPoly (N - 4) := by
  have hsub : N - 3 - 1 = N - 4 := by omega
  rw [alladiSchurPoly_rec hN, dvdIndicator_of_dvd h2, dvdIndicator_of_dvd h3, Nat.cast_one, hsub]

/-- Explicit evaluation `d_1(x) = 1 + x q`. -/
theorem alladiSchurPoly_one :
    alladiSchurPoly 1 = 1 + Polynomial.C Polynomial.X * Polynomial.X := by
  rw [alladiSchurPoly_rec_of_not_dvd_two_of_not_dvd_three (by omega) (by omega) (by omega)]
  have h0 : (1 : ℤ) - 1 = 0 := by omega
  have hm2 : (1 : ℤ) - 3 = -2 := by omega
  rw [h0, hm2, alladiSchurPoly_zero, alladiSchurPoly_of_nonpos (by omega)]
  simp

/-- Explicit evaluation `d_2(x) = 1 + x q + x^2 q^2`. -/
theorem alladiSchurPoly_two :
    alladiSchurPoly 2 =
      1 + Polynomial.C Polynomial.X * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 := by
  rw [alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three (N := 2) (by omega) (by decide) (by omega)]
  have h1 : (2 : ℤ) - 1 = 1 := by omega
  have hm1 : (2 : ℤ) - 3 = -1 := by omega
  rw [h1, hm1, alladiSchurPoly_one, alladiSchurPoly_neg_one]
  simp

/-- Identification `d_2(x) = \lambda_1(x)`. -/
theorem alladiSchurPoly_two_eq_alladiSchurLambda_one :
    alladiSchurPoly 2 = alladiSchurLambda 1 := by
  rw [alladiSchurPoly_two, alladiSchurLambda_one]

/-- Explicit evaluation `d_3(x) = 1 + x(q + q^3) + x^2 q^2`. -/
theorem alladiSchurPoly_three :
    alladiSchurPoly 3 =
      1 + Polynomial.C (Polynomial.X + Polynomial.X ^ 3) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2) * Polynomial.X ^ 2 := by
  rw [alladiSchurPoly_rec_of_not_dvd_two_of_dvd_three (N := 3) (by omega) (by omega) (by decide)]
  have h2 : (3 : ℤ) - 1 = 2 := by omega
  have hm1 : (3 : ℤ) - 4 = -1 := by omega
  have hto : ((3 : ℤ)).toNat = 3 := rfl
  rw [h2, hm1, hto, alladiSchurPoly_two, alladiSchurPoly_neg_one]
  simp only [map_add, map_pow]
  ring

/-- Explicit evaluation `d_4(x) = 1 + x(q + q^3) + x^2(q^2 + q^4) + x^3 q^5`. -/
theorem alladiSchurPoly_four :
    alladiSchurPoly 4 =
      1 + Polynomial.C (Polynomial.X + Polynomial.X ^ 3) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2 + Polynomial.X ^ 4) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 5) * Polynomial.X ^ 3 := by
  rw [alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three (N := 4) (by omega) (by decide) (by omega)]
  have h3 : (4 : ℤ) - 1 = 3 := by omega
  have h1 : (4 : ℤ) - 3 = 1 := by omega
  have hto : ((4 : ℤ)).toNat = 4 := rfl
  rw [h3, h1, hto, alladiSchurPoly_three, alladiSchurPoly_one]
  simp only [map_add, map_pow]
  ring

/-- Explicit evaluation `d_5(x) = 1 + x(q + q^3 + q^5) + x^2(q^2 + q^4 + q^6) + x^3(q^5 + q^7)`. -/
theorem alladiSchurPoly_five :
    alladiSchurPoly 5 =
      1 + Polynomial.C (Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 5) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 6) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 5 + Polynomial.X ^ 7) * Polynomial.X ^ 3 := by
  rw [alladiSchurPoly_rec_of_not_dvd_two_of_not_dvd_three (N := 5) (by omega) (by omega) (by omega)]
  have h4 : (5 : ℤ) - 1 = 4 := by omega
  have h2 : (5 : ℤ) - 3 = 2 := by omega
  have hto : ((5 : ℤ)).toNat = 5 := rfl
  rw [h4, h2, hto, alladiSchurPoly_four, alladiSchurPoly_two]
  simp only [map_add, map_pow]
  ring

/-- Explicit evaluation
`d_6(x) = 1 + x(q + q^3 + q^5) + x^2(q^2 + q^4 + 2 q^6) + x^3(q^5 + 2 q^7) + x^4 q^8`. -/
theorem alladiSchurPoly_six :
    alladiSchurPoly 6 =
      1 + Polynomial.C (Polynomial.X + Polynomial.X ^ 3 + Polynomial.X ^ 5) * Polynomial.X +
        Polynomial.C (Polynomial.X ^ 2 + Polynomial.X ^ 4 + 2 * Polynomial.X ^ 6) *
          Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 7) * Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.X ^ 8) * Polynomial.X ^ 4 := by
  rw [alladiSchurPoly_rec_of_dvd_two_of_dvd_three (N := 6) (by omega) (by decide) (by decide)]
  have h5 : (6 : ℤ) - 1 = 5 := by omega
  have h2 : (6 : ℤ) - 4 = 2 := by omega
  have hto : ((6 : ℤ)).toNat = 6 := rfl
  rw [h5, h2, hto, alladiSchurPoly_five, alladiSchurPoly_two]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-! ### Section 4: Andrews' Even and Odd `q`-Shift Recurrences -/

private def andrewsParityProp (M : ℕ) : Prop :=
  (∀ N : ℤ, (M : ℤ) = 2 * N → 1 ≤ N →
    alladiSchurPoly (2 * N) =
      alladiSchurLambda 1 * bivShiftQ 2 (alladiSchurPoly (2 * N - 3))) ∧
  (∀ N : ℤ, (M : ℤ) = 2 * N - 1 → 3 ≤ N →
    alladiSchurPoly (2 * N - 1) =
      alladiSchurLambda 1 *
        (bivShiftQ 2 (alladiSchurPoly (2 * N - 4)) +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N - 1).toNat) * Polynomial.X *
            (1 - Polynomial.C Polynomial.X * Polynomial.X) *
            bivShiftQ 2 (alladiSchurPoly (2 * N - 7))))

private theorem andrewsParityProp_even_step {M : ℕ} (hM5 : 5 ≤ M)
    (ih : ∀ m < M, andrewsParityProp m) (N : ℤ) (hM : (M : ℤ) = 2 * N) :
    alladiSchurPoly (2 * N) =
      alladiSchurLambda 1 * bivShiftQ 2 (alladiSchurPoly (2 * N - 3)) := by
  have hn_eq : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  set n := N.toNat
  rw [← hn_eq] at hM ⊢
  have hd2_2n : (2 : ℤ) ∣ (2 * (n : ℤ)) := ⟨n, rfl⟩
  by_cases h3 : (3 : ℤ) ∣ (2 * (n : ℤ))
  · -- Case 3: `M = 2 * n` even, `3 ∣ 2 * n`, so `n ≥ 3`
    have _hn3 : 3 ≤ n := by omega
    have hrec_2n :=
      alladiSchurPoly_rec_of_dvd_two_of_dvd_three (N := 2 * (n : ℤ)) (by omega) hd2_2n h3
    have ih_odd := (ih (2 * n - 1) (by omega)).2 (n : ℤ) (by omega) (by omega)
    have ih_even := (ih (2 * n - 4) (by omega)).1 ((n : ℤ) - 2) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 2) - 3 = 2 * (n : ℤ) - 7 by omega,
      show 2 * ((n : ℤ) - 2) = 2 * (n : ℤ) - 4 by omega] at ih_even
    have hrec_2n3 :=
      alladiSchurPoly_rec_of_not_dvd_two_of_dvd_three (N := 2 * (n : ℤ) - 3) (by omega) (by omega)
        (by obtain ⟨c, hc⟩ := h3; exact ⟨c - 1, by omega⟩)
    rw [show 2 * (n : ℤ) - 3 - 1 = 2 * (n : ℤ) - 4 by omega,
      show 2 * (n : ℤ) - 3 - 4 = 2 * (n : ℤ) - 7 by omega] at hrec_2n3
    have hshift_2n3 := congr_arg (bivShiftQ 2) hrec_2n3
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n3
    set k := 2 * n - 3
    conv_lhs => rw [hrec_2n, ih_even, ih_odd]
    conv_rhs => rw [hshift_2n3]
    rw [show (2 * (n : ℤ) - 3).toNat = k by omega, show (2 * (n : ℤ) - 1).toNat = k + 2 by omega,
      show (2 * (n : ℤ)).toNat = k + 3 by omega]
    simp only [Polynomial.C_pow]
    simp only [pow_add]
    ring
  · -- Case 4: `M = 2 * n` even, `¬ 3 ∣ 2 * n`, so `n ≥ 4`
    have hn4 : 4 ≤ n := by
      by_contra hlt; exact h3 ⟨2, by omega⟩
    have hrec_2n :=
      alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three (N := 2 * (n : ℤ)) (by omega) hd2_2n h3
    have ih_odd1 := (ih (2 * n - 1) (by omega)).2 (n : ℤ) (by omega) (by omega)
    have ih_odd2 := (ih (2 * n - 3) (by omega)).2 ((n : ℤ) - 1) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 1) - 1 = 2 * (n : ℤ) - 3 by omega,
      show 2 * ((n : ℤ) - 1) - 4 = 2 * (n : ℤ) - 6 by omega,
      show 2 * ((n : ℤ) - 1) - 7 = 2 * (n : ℤ) - 9 by omega] at ih_odd2
    have hrec_2n6 :=
      alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three (N := 2 * (n : ℤ) - 6) (by omega)
        ⟨(n : ℤ) - 3, by omega⟩ (fun ⟨c, hc⟩ ↦ h3 ⟨c + 2, by omega⟩)
    rw [show 2 * (n : ℤ) - 6 - 1 = 2 * (n : ℤ) - 7 by omega,
      show 2 * (n : ℤ) - 6 - 3 = 2 * (n : ℤ) - 9 by omega] at hrec_2n6
    have hshift_2n6 := congr_arg (bivShiftQ 2) hrec_2n6
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n6
    have hd7 := eq_sub_of_add_eq hshift_2n6.symm
    have hrec_2n3 :=
      alladiSchurPoly_rec_of_not_dvd_two_of_not_dvd_three (N := 2 * (n : ℤ) - 3) (by omega)
        (by omega) (fun ⟨c, hc⟩ ↦ h3 ⟨c + 1, by omega⟩)
    rw [show 2 * (n : ℤ) - 3 - 1 = 2 * (n : ℤ) - 4 by omega,
      show 2 * (n : ℤ) - 3 - 3 = 2 * (n : ℤ) - 6 by omega] at hrec_2n3
    have hshift_2n3 := congr_arg (bivShiftQ 2) hrec_2n3
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n3
    set k := 2 * n - 6
    conv_lhs => rw [hrec_2n, ih_odd2, ih_odd1, hd7]
    conv_rhs => rw [hshift_2n3]
    rw [show (2 * (n : ℤ) - 6).toNat = k by omega, show (2 * (n : ℤ) - 3).toNat = k + 3 by omega,
      show (2 * (n : ℤ) - 1).toNat = k + 5 by omega, show (2 * (n : ℤ)).toNat = k + 6 by omega]
    simp only [Polynomial.C_pow]
    simp only [pow_add]
    ring

private theorem andrewsParityProp_odd_step {M : ℕ} (ih : ∀ m < M, andrewsParityProp m)
    (N : ℤ) (hM : (M : ℤ) = 2 * N - 1) (hN : 3 ≤ N) :
    alladiSchurPoly (2 * N - 1) =
      alladiSchurLambda 1 *
        (bivShiftQ 2 (alladiSchurPoly (2 * N - 4)) +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N - 1).toNat) * Polynomial.X *
            (1 - Polynomial.C Polynomial.X * Polynomial.X) *
            bivShiftQ 2 (alladiSchurPoly (2 * N - 7))) := by
  have hn_eq : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  set n := N.toNat
  rw [← hn_eq] at hM hN ⊢
  have _hn3 : 3 ≤ n := by omega
  by_cases h3 : (3 : ℤ) ∣ (2 * (n : ℤ) - 1)
  · -- Case 2: `M = 2 * n - 1` odd, `3 ∣ 2 * n - 1`, so `n ≥ 5`
    have _hn5 : 5 ≤ n := by obtain ⟨c, hc⟩ := h3; omega
    have hrec_odd :=
      alladiSchurPoly_rec_of_not_dvd_two_of_dvd_three (N := 2 * (n : ℤ) - 1) (by omega)
        (by omega) h3
    rw [show 2 * (n : ℤ) - 1 - 1 = 2 * (n : ℤ) - 2 by omega,
      show 2 * (n : ℤ) - 1 - 4 = 2 * (n : ℤ) - 5 by omega] at hrec_odd
    have ih_even := (ih (2 * n - 2) (by omega)).1 ((n : ℤ) - 1) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 1) - 3 = 2 * (n : ℤ) - 5 by omega,
      show 2 * ((n : ℤ) - 1) = 2 * (n : ℤ) - 2 by omega] at ih_even
    have ih_odd := (ih (2 * n - 5) (by omega)).2 ((n : ℤ) - 2) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 2) - 1 = 2 * (n : ℤ) - 5 by omega,
      show 2 * ((n : ℤ) - 2) - 4 = 2 * (n : ℤ) - 8 by omega,
      show 2 * ((n : ℤ) - 2) - 7 = 2 * (n : ℤ) - 11 by omega] at ih_odd
    have hrec_2n4 :=
      alladiSchurPoly_rec_of_dvd_two_of_dvd_three (N := 2 * (n : ℤ) - 4) (by omega)
        ⟨(n : ℤ) - 2, by omega⟩ (by obtain ⟨c, hc⟩ := h3; exact ⟨c - 1, by omega⟩)
    rw [show 2 * (n : ℤ) - 4 - 1 = 2 * (n : ℤ) - 5 by omega,
      show 2 * (n : ℤ) - 4 - 4 = 2 * (n : ℤ) - 8 by omega] at hrec_2n4
    have hshift_2n4 := congr_arg (bivShiftQ 2) hrec_2n4
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n4
    have hrec_2n7 :=
      alladiSchurPoly_rec_of_not_dvd_two_of_dvd_three (N := 2 * (n : ℤ) - 7) (by omega)
        (by omega) (by obtain ⟨c, hc⟩ := h3; exact ⟨c - 2, by omega⟩)
    rw [show 2 * (n : ℤ) - 7 - 1 = 2 * (n : ℤ) - 8 by omega,
      show 2 * (n : ℤ) - 7 - 4 = 2 * (n : ℤ) - 11 by omega] at hrec_2n7
    have hshift_2n7 := congr_arg (bivShiftQ 2) hrec_2n7
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n7
    set k := 2 * n - 7
    conv_lhs => rw [hrec_odd, ih_odd, ih_even]
    conv_rhs => rw [hshift_2n4, hshift_2n7]
    rw [show (2 * (n : ℤ) - 7).toNat = k by omega, show (2 * (n : ℤ) - 5).toNat = k + 2 by omega,
      show (2 * (n : ℤ) - 4).toNat = k + 3 by omega, show (2 * (n : ℤ) - 1).toNat = k + 6 by omega]
    simp only [Polynomial.C_pow]
    simp only [pow_add]
    ring
  · -- Case 1: `M = 2 * n - 1` odd, `¬ 3 ∣ 2 * n - 1`, `n ≥ 3`
    have hrec_odd :=
      alladiSchurPoly_rec_of_not_dvd_two_of_not_dvd_three (N := 2 * (n : ℤ) - 1) (by omega)
        (by omega) h3
    rw [show 2 * (n : ℤ) - 1 - 1 = 2 * (n : ℤ) - 2 by omega,
      show 2 * (n : ℤ) - 1 - 3 = 2 * (n : ℤ) - 4 by omega] at hrec_odd
    have ih_even1 := (ih (2 * n - 2) (by omega)).1 ((n : ℤ) - 1) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 1) - 3 = 2 * (n : ℤ) - 5 by omega,
      show 2 * ((n : ℤ) - 1) = 2 * (n : ℤ) - 2 by omega] at ih_even1
    have ih_even2 := (ih (2 * n - 4) (by omega)).1 ((n : ℤ) - 2) (by omega) (by omega)
    rw [show 2 * ((n : ℤ) - 2) - 3 = 2 * (n : ℤ) - 7 by omega,
      show 2 * ((n : ℤ) - 2) = 2 * (n : ℤ) - 4 by omega] at ih_even2
    have hrec_2n4 :=
      alladiSchurPoly_rec_of_dvd_two_of_not_dvd_three (N := 2 * (n : ℤ) - 4) (by omega)
        ⟨(n : ℤ) - 2, by omega⟩ (fun ⟨c, hc⟩ ↦ h3 ⟨c + 1, by omega⟩)
    rw [show 2 * (n : ℤ) - 4 - 1 = 2 * (n : ℤ) - 5 by omega,
      show 2 * (n : ℤ) - 4 - 3 = 2 * (n : ℤ) - 7 by omega] at hrec_2n4
    have hshift_2n4 := congr_arg (bivShiftQ 2) hrec_2n4
    simp only [map_add, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X] at hshift_2n4
    set k := 2 * n - 4
    conv_lhs => rw [hrec_odd, ih_even2, ih_even1]
    conv_rhs => rw [hshift_2n4]
    rw [show (2 * (n : ℤ) - 4).toNat = k by omega, show (2 * (n : ℤ) - 1).toNat = k + 3 by omega]
    simp only [Polynomial.C_pow]
    simp only [pow_add]
    ring

private theorem andrewsParityProp_all (M : ℕ) : andrewsParityProp M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases M with _ | _ | _ | _ | _ | M'
    · exact ⟨fun N hN1 _hN2 ↦ by omega, fun N hN1 _hN2 ↦ by omega⟩
    · exact ⟨fun N hN1 _hN2 ↦ by omega, fun N hN1 _hN2 ↦ by omega⟩
    · refine ⟨fun N hN1 _ ↦ ?_, fun N hN1 _ ↦ by omega⟩
      have hN : N = 1 := by omega
      subst hN
      rw [show 2 * (1 : ℤ) - 3 = -1 by omega, show 2 * (1 : ℤ) = 2 by omega,
        alladiSchurPoly_neg_one, map_one, mul_one]
      exact alladiSchurPoly_two_eq_alladiSchurLambda_one
    · exact ⟨fun N hN1 _ ↦ by omega, fun N hN1 hN2 ↦ by omega⟩
    · refine ⟨fun N hN1 _ ↦ ?_, fun N hN1 _ ↦ by omega⟩
      have hN : N = 2 := by omega
      subst hN
      rw [show 2 * (2 : ℤ) - 3 = 1 by omega, show 2 * (2 : ℤ) = 4 by omega, alladiSchurPoly_four,
        alladiSchurLambda_one, alladiSchurPoly_one]
      simp only [map_add, map_one, map_mul, map_pow, bivShiftQ_C, bivShiftQ_X]
      ring
    · exact ⟨fun N hM _ ↦ andrewsParityProp_even_step (by omega) ih N hM,
        andrewsParityProp_odd_step ih⟩

/-- Andrews' even `q`-shift recurrence (`1 ≤ N`):
`d_{2N}(x) = (1 + x q + x^2 q^2) d_{2N - 3}(x q^2)`. -/
theorem alladiSchurPoly_two_mul {N : ℤ} (hN : 1 ≤ N) :
    alladiSchurPoly (2 * N) =
      alladiSchurLambda 1 * bivShiftQ 2 (alladiSchurPoly (2 * N - 3)) :=
  (andrewsParityProp_all (2 * N).toNat).1 N (Int.toNat_of_nonneg (by omega)) hN

/-- Andrews' odd `q`-shift recurrence (`3 ≤ N`):
`d_{2N - 1}(x) = (1 + x q + x^2 q^2)`
`* (d_{2N - 4}(x q^2) + x q^{2N - 1}(1 - x q) d_{2N - 7}(x q^2))`. -/
theorem alladiSchurPoly_two_mul_sub_one {N : ℤ} (hN : 3 ≤ N) :
    alladiSchurPoly (2 * N - 1) =
      alladiSchurLambda 1 *
        (bivShiftQ 2 (alladiSchurPoly (2 * N - 4)) +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * N - 1).toNat) * Polynomial.X *
            (1 - Polynomial.C Polynomial.X * Polynomial.X) *
            bivShiftQ 2 (alladiSchurPoly (2 * N - 7))) :=
  (andrewsParityProp_all (2 * N - 1).toNat).2 N (Int.toNat_of_nonneg (by omega)) hN

/-- Exact discrepancy at `N = 2` (`2N - 1 = 3`) in Andrews' odd `q`-shift recurrence: the
right-hand side equals `d_3(x) - x^4 q^6`. -/
theorem alladiSchurPoly_three_sub_odd_rhs :
    alladiSchurLambda 1 *
        (bivShiftQ 2 (alladiSchurPoly 0) +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (3 : ℕ)) * Polynomial.X *
            (1 - Polynomial.C Polynomial.X * Polynomial.X) *
            bivShiftQ 2 (alladiSchurPoly (-3))) =
      alladiSchurPoly 3 - Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ 6) * Polynomial.X ^ 4 := by
  rw [alladiSchurPoly_zero, alladiSchurPoly_of_nonpos (N := -3) (by omega), map_one,
    alladiSchurLambda_one, alladiSchurPoly_three]
  simp only [map_add, map_pow]
  ring

/-- Sharpness of the threshold `3 ≤ N` in `alladiSchurPoly_two_mul_sub_one`: at `N = 2`
(`2N - 1 = 3`), the odd `q`-shift recurrence fails. -/
theorem alladiSchurPoly_three_ne_odd_rhs :
    alladiSchurPoly 3 ≠
      alladiSchurLambda 1 *
        (bivShiftQ 2 (alladiSchurPoly (2 * (2 : ℤ) - 4)) +
          Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ (2 * (2 : ℤ) - 1).toNat) * Polynomial.X *
            (1 - Polynomial.C Polynomial.X * Polynomial.X) *
            bivShiftQ 2 (alladiSchurPoly (2 * (2 : ℤ) - 7))) := by
  have hsub4 : 2 * (2 : ℤ) - 4 = 0 := by omega
  have hsub7 : 2 * (2 : ℤ) - 7 = -3 := by omega
  have hto3 : (2 * (2 : ℤ) - 1).toNat = 3 := rfl
  rw [hsub4, hsub7, hto3, alladiSchurPoly_three_sub_odd_rhs]
  intro heq
  have hsub := congr_arg (fun p ↦ alladiSchurPoly 3 - p) heq
  rw [sub_self, sub_sub_cancel] at hsub
  have hc := congr_arg (fun p : Polynomial (Polynomial ℤ) ↦ (p.coeff 4).coeff 6) hsub.symm
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
    Polynomial.coeff_X_pow_self] at hc
  exact one_ne_zero hc

/-! ### Section 5: Andrews' Refinement & Schur's 1926 Partition Theorem -/

/-- At weight `m = 0`, `|\mathcal{D}(0, n)| = 1` if `n = 0` and `0` otherwise. -/
theorem card_schurWeighted_zero_left (n : ℕ) :
    (schurWeighted 0 n).card = if n = 0 then 1 else 0 := by
  rw [← schurWeightedBoundedCount_eq_card_schurWeighted (le_refl (n : ℤ))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', schurWeightedBoundedCount_zero_left_of_pos (n : ℤ) hn]

/-- Stabilized two-parameter recurrence for `|\mathcal{D}(m, n)|` (`1 ≤ m`), matching the
smallest-odd-part peeling recurrence `card_oddAtMostTwiceOfCard_rec`. -/
theorem card_schurWeighted_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (schurWeighted m n).card =
      (if 2 * m ≤ n then (schurWeighted m (n - 2 * m)).card else 0) +
        (if 2 * m - 1 ≤ n then (schurWeighted (m - 1) (n + 1 - 2 * m)).card else 0) +
        (if 2 ≤ m ∧ 2 * m - 2 ≤ n then (schurWeighted (m - 2) (n + 2 - 2 * m)).card else 0) := by
  set N : ℤ := (n : ℤ) + 2
  have hev := alladiSchurPoly_two_mul (N := N) (by omega)
  have hc := congr_arg (fun p : Polynomial (Polynomial ℤ) ↦ (p.coeff m).coeff n) hev
  rw [coeff_coeff_alladiSchurPoly, coeff_coeff_alladiSchurLambda_one_mul_bivShiftQ_two hm n,
    schurWeightedBoundedCount_eq_card_schurWeighted (by omega : (n : ℤ) ≤ 2 * N)] at hc
  have t1 :
      (if 2 * m ≤ n then ((alladiSchurPoly (2 * N - 3)).coeff m).coeff (n - 2 * m) else 0) =
        ((if 2 * m ≤ n then (schurWeighted m (n - 2 * m)).card else 0 : ℕ) : ℤ) := by
    split_ifs with h1
    · rw [coeff_coeff_alladiSchurPoly,
        schurWeightedBoundedCount_eq_card_schurWeighted
          (by omega : ((n - 2 * m : ℕ) : ℤ) ≤ 2 * N - 3)]
    · rfl
  have t2 :
      (if 2 * m - 1 ≤ n then
          ((alladiSchurPoly (2 * N - 3)).coeff (m - 1)).coeff (n + 1 - 2 * m) else 0) =
        ((if 2 * m - 1 ≤ n then (schurWeighted (m - 1) (n + 1 - 2 * m)).card else 0 : ℕ) : ℤ) := by
    split_ifs with h2
    · rw [coeff_coeff_alladiSchurPoly,
        schurWeightedBoundedCount_eq_card_schurWeighted
          (by omega : ((n + 1 - 2 * m : ℕ) : ℤ) ≤ 2 * N - 3)]
    · rfl
  have t3 :
      (if 2 ≤ m ∧ 2 * m - 2 ≤ n then
          ((alladiSchurPoly (2 * N - 3)).coeff (m - 2)).coeff (n + 2 - 2 * m) else 0) =
        ((if 2 ≤ m ∧ 2 * m - 2 ≤ n then
          (schurWeighted (m - 2) (n + 2 - 2 * m)).card else 0 : ℕ) : ℤ) := by
    split_ifs with h3
    · rw [coeff_coeff_alladiSchurPoly,
        schurWeightedBoundedCount_eq_card_schurWeighted
          (by omega : ((n + 2 - 2 * m : ℕ) : ℤ) ≤ 2 * N - 3)]
    · rfl
  rw [t1, t2, t3] at hc
  exact_mod_cast hc

private theorem card_oddAtMostTwiceOfCard_eq_card_schurWeighted_aux (s : ℕ) :
    ∀ m n : ℕ, m + n = s → (oddAtMostTwiceOfCard m n).card = (schurWeighted m n).card := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hs
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [card_schurWeighted_zero_left]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [hn.ne', card_oddAtMostTwiceOfCard_zero_left hn]
    · rw [card_oddAtMostTwiceOfCard_rec hm n, card_schurWeighted_rec hm n]
      congr 1
      · congr 1
        · split_ifs with h1
          · exact ih (m + (n - 2 * m)) (by omega) m (n - 2 * m) rfl
          · rfl
        · split_ifs with h2
          · exact ih ((m - 1) + (n + 1 - 2 * m)) (by omega) (m - 1) (n + 1 - 2 * m) rfl
          · rfl
      · split_ifs with h3
        · exact ih ((m - 2) + (n + 2 - 2 * m)) (by omega) (m - 2) (n + 2 - 2 * m) rfl
        · rfl

/-- Andrews' refinement of the Alladi--Schur theorem: the number `|C(m, n)|` of partitions of `n`
into `m` odd parts occurring at most twice equals the number `|\mathcal{D}(m, n)|` of Schur
partitions of `n` of even-weighted length `m`. -/
theorem card_oddAtMostTwiceOfCard_eq_card_schurWeighted (m n : ℕ) :
    (oddAtMostTwiceOfCard m n).card = (schurWeighted m n).card :=
  card_oddAtMostTwiceOfCard_eq_card_schurWeighted_aux (m + n) m n rfl

private theorem coeff_coeff_zero_alladiSchurFactor_eq_card (K n : ℕ) :
    ((alladiSchurFactor K).coeff 0).coeff n = ((oddAtMostTwiceOfCard 0 n).card : ℤ) := by
  rw [coeff_zero_alladiSchurFactor, Polynomial.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', card_oddAtMostTwiceOfCard_zero_left hn]

/-- Finite trinomial product stabilization (`n < 2 * K`): `[x^m][q^n] p_K(x) = |C(m, n)|`. -/
theorem coeff_coeff_alladiSchurFactor_eq_card {K m n : ℕ} (hK : n < 2 * K) :
    ((alladiSchurFactor K).coeff m).coeff n = ((oddAtMostTwiceOfCard m n).card : ℤ) := by
  induction K generalizing m n with
  | zero => omega
  | succ K ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact coeff_coeff_zero_alladiSchurFactor_eq_card (K + 1) n
    · have hm1 : 1 ≤ m := hm
      rw [alladiSchurFactor_succ_eq_mul_bivShiftQ,
        coeff_coeff_alladiSchurLambda_one_mul_bivShiftQ_two hm1 n,
        card_oddAtMostTwiceOfCard_rec hm1 n, Nat.cast_add, Nat.cast_add]
      congr 1
      · congr 1
        · split_ifs with h1
          · exact ih (by omega)
          · simp
        · split_ifs with h2
          · rcases eq_or_lt_of_le hm1 with rfl | hm2
            · simpa using coeff_coeff_zero_alladiSchurFactor_eq_card K (n + 1 - 2 * 1)
            · exact ih (by omega)
          · simp
      · split_ifs with h3
        · rcases eq_or_lt_of_le h3.1 with rfl | hm3
          · simpa using coeff_coeff_zero_alladiSchurFactor_eq_card K (n + 2 - 2 * 2)
          · exact ih (by omega)
        · simp

/-- Finite trinomial product stabilization (`n < 2 * K`):
`[x^m][q^n] p_K(x) = |\mathcal{D}(m, n)|`. -/
theorem coeff_coeff_alladiSchurFactor_eq_card_schurWeighted {K m n : ℕ} (hK : n < 2 * K) :
    ((alladiSchurFactor K).coeff m).coeff n = ((schurWeighted m n).card : ℤ) := by
  rw [coeff_coeff_alladiSchurFactor_eq_card hK, card_oddAtMostTwiceOfCard_eq_card_schurWeighted]

/-- **Schur's 1926 Partition Theorem**: for every `n : ℕ`, the number of partitions of `n` into odd
parts occurring at most twice equals the number of Schur partitions of `n`. -/
theorem card_oddAtMostTwice_eq_card_schurPartitions (n : ℕ) :
    (oddAtMostTwice n).card = (schurPartitions n).card := by
  rw [card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard, card_schurPartitions_eq_sum_schurWeighted]
  have hsub :
      ∑ m ∈ Finset.range (n + 1), (oddAtMostTwiceOfCard m n).card =
        ∑ m ∈ Finset.range (2 * n + 1), (oddAtMostTwiceOfCard m n).card := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm2 hm1 ↦ ?_
    rw [Finset.mem_range] at hm1 hm2
    rw [oddAtMostTwiceOfCard_eq_empty_of_lt (by omega), Finset.card_empty]
  rw [hsub]
  exact Finset.sum_congr rfl fun m _ ↦ card_oddAtMostTwiceOfCard_eq_card_schurWeighted m n

end PaperLib.Nat.Partition
