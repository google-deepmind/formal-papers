module

public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Formal Pseudo-Differential Operators and Adler's Trace

This module develops the algebraic theory of formal pseudo-differential operators
`\Psi = F((D^{-1}))` over a differential commutative algebra `(F, \delta)`, together with Adler's
residue, Lie commutator elimination, and uniqueness of Lie traces modulo total derivatives.

## Main declarations

- `PseudoDiffOp.intBinom`: integer-argument binomial coefficient `\binom{n}{k}` (`n: \mathbb{Z}`,
  `k: \mathbb{N}`), with falling-factorial, Pascal, Chu--Vandermonde, absorption, and Adler
  reflection identities.
- `PseudoDiffOp`: associative ring and `R`-algebra `F((D^{-1}))` of formal pseudo-differential
  operators with upper-bounded Laurent coefficients, `C`, `D`, `DInv`, `dPow`, `DUnit`, and
  the generalized Leibniz rule.
- `PseudoDiffOp.adlerResidue`, `PseudoDiffOp.adlerResidue_lie_mem_range`,
  `PseudoDiffOp.adlerQuotientTrace`, `PseudoDiffOp.adlerIntegralTrace`: Adler's residue,
  vanishing of commutator residues modulo `LinearMap.range \delta.toLinearMap`, and the Adler
  integral trace.
- `PseudoDiffOp.lieTraceSubmodule`, `PseudoDiffOp.coeff_mul_C_sub_C_mul_of_deriv_eq_one`,
  `PseudoDiffOp.sub_monomial_adlerResidue_eq_lie`,
  `PseudoDiffOp.lieTrace_eq_comp_adlerQuotientTrace`, `PseudoDiffOp.lieTraceEquivQuotDual`,
  `PseudoDiffOp.eq_smul_adlerIntegralTrace_of_ker_le_range`,
  `PseudoDiffOp.eq_smul_adlerIntegralTrace_of_field`: commutator elimination when all positive
  naturals are units in `R` and `\exists x, \delta x = 1`, yielding the canonical isomorphism
  between Lie traces on `PseudoDiffOp \delta` and `(F \mathbin{/} \mathrm{range}\,\delta)^*`.

-:


 (M. Adler, *Invent. Math.* 50 (1979), 219--248; Yu. I. Manin,
  *J. Soviet Math.* 11 (1979), 1--122; A. G. Reiman, *J. Soviet Math.* 19 (1982), 1507--1545).

## References

* Dimitry Leites, Irina Shchepochkina, *Supertraces on queerified algebras*, arXiv:2302.11857
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Integer binomial coefficients -/

namespace PseudoDiffOp

open scoped Nat

/-- Integer-argument binomial coefficient `binom(n, k)` for `n : ℤ` and `k : ℕ`, defined without
division as `m.choose k` for `n = m : ℕ` and `(-1)^k * (m + k).choose k` for `n = -(m + 1)`. -/
@[expose] def intBinom (n : ℤ) (k : ℕ) : ℤ :=
  match n with
  | Int.ofNat m => (Nat.choose m k : ℤ)
  | Int.negSucc m => (-1 : ℤ) ^ k * (Nat.choose (m + k) k : ℤ)

/-- Definitional unfolding of `intBinom`. -/
theorem intBinom_def (n : ℤ) (k : ℕ) :
    intBinom n k = match n with
      | Int.ofNat m => (Nat.choose m k : ℤ)
      | Int.negSucc m => (-1 : ℤ) ^ k * (Nat.choose (m + k) k : ℤ) := rfl

/-- `intBinom n 0 = 1`. -/
@[simp, grind =] theorem intBinom_zero_right (n : ℤ) : intBinom n 0 = 1 := by
  cases n <;> simp [intBinom]

/-- `intBinom (m : ℤ) k = m.choose k`. -/
@[simp, grind =] theorem intBinom_natCast (m k : ℕ) :
    intBinom (m : ℤ) k = (Nat.choose m k : ℤ) := rfl

/-- `intBinom (Int.negSucc m) k = (-1)^k * (m + k).choose k`. -/
@[simp, grind =] theorem intBinom_negSucc (m k : ℕ) :
    intBinom (Int.negSucc m) k = (-1 : ℤ) ^ k * (Nat.choose (m + k) k : ℤ) := rfl

/-- `intBinom 0 k = if k = 0 then 1 else 0`. -/
@[simp, grind =] theorem intBinom_zero_left (k : ℕ) : intBinom 0 k = if k = 0 then 1 else 0 := by
  cases k with | zero => simp | succ k => exact Int.natCast_eq_zero.mpr (Nat.choose_zero_succ k)

/-- `intBinom 1 k = if k ≤ 1 then 1 else 0`. -/
@[simp, grind =] theorem intBinom_one_left (k : ℕ) : intBinom 1 k = if k ≤ 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · change ((Nat.choose 1 1 : ℕ) : ℤ) = 1; simp
  · change ((Nat.choose 1 (k + 2) : ℕ) : ℤ) = 0; simp [Nat.choose_eq_zero_of_lt]

/-- `intBinom (-1) k = (-1)^k`. -/
@[simp, grind =] theorem intBinom_neg_one (k : ℕ) : intBinom (-1) k = (-1 : ℤ) ^ k := by
  change intBinom (Int.negSucc 0) k = (-1 : ℤ) ^ k
  rw [intBinom_negSucc, zero_add, Nat.choose_self, Nat.cast_one, mul_one]

private def intBinomPoly (k : ℕ) : Polynomial ℚ :=
  ((Nat.factorial k : ℚ)⁻¹) • ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℚ))

private lemma intBinomPoly_eval (k : ℕ) (x : ℚ) :
    (intBinomPoly k).eval x = (Nat.factorial k : ℚ)⁻¹ * ∏ j ∈ Finset.range k, (x - (j : ℚ)) := by
  change (Polynomial.evalRingHom x) (intBinomPoly k) = _
  simp only [intBinomPoly, Polynomial.smul_eq_C_mul, map_mul, map_prod, map_sub,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

private lemma descFactorial_natCast_eq_prod (m k : ℕ) :
    (m.descFactorial k : ℚ) = ∏ j ∈ Finset.range k, ((m : ℚ) - (j : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, mul_comm]
    by_cases hkm : k ≤ m
    · rw [ih, Nat.cast_sub hkm]
    · have h0 := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hkm)
      rw [h0, Nat.cast_zero, zero_mul, ← ih, h0, Nat.cast_zero, zero_mul]

private lemma prod_negSucc_eq_descFactorial (m k : ℕ) :
    ∏ j ∈ Finset.range k, (-(m + 1 : ℚ) - (j : ℚ)) =
      (-1 : ℚ) ^ k * ((m + k).descFactorial k : ℚ) := by
  have hnat : ∀ N r, r ≤ N →
      (N.descFactorial r : ℚ) = ∏ i ∈ Finset.range r, ((N - i : ℕ) : ℚ) := by
    intro N r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, mul_comm,
        ih (Nat.le_of_succ_le hr)]
  have h1 : ∏ j ∈ Finset.range k, (-(m + 1 : ℚ) - (j : ℚ)) =
      ∏ j ∈ Finset.range k, (-1 : ℚ) * ((m + 1 + j : ℕ) : ℚ) :=
    Finset.prod_congr rfl fun j _ ↦ by push_cast; ring
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]; congr 1
  have h2 : ∏ j ∈ Finset.range k, ((m + 1 + j : ℕ) : ℚ) =
      ∏ j ∈ Finset.range k, (((m + k) - (k - 1 - j) : ℕ) : ℚ) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have := Finset.mem_range.mp hj; rw [show m + 1 + j = m + k - (k - 1 - j) by omega]
  rw [h2, Finset.prod_range_reflect (fun i ↦ (((m + k) - i : ℕ) : ℚ)) k,
    ← hnat (m + k) k (Nat.le_add_left k m)]

private lemma ratCast_intBinom_eq_eval_intBinomPoly (n : ℤ) (k : ℕ) :
    (intBinom n k : ℚ) = (intBinomPoly k).eval (n : ℚ) := by
  rw [intBinomPoly_eval]
  have hkf : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, intBinom_natCast, Int.cast_natCast, Int.cast_natCast,
      ← descFactorial_natCast_eq_prod m k, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hkf, one_mul]
  | negSucc m =>
    rw [intBinom_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, Int.cast_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      show -((m : ℚ) + 1) = -(m + 1 : ℚ) by ring, prod_negSucc_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      mul_left_comm ((-1 : ℚ) ^ k) (Nat.factorial k : ℚ),
      ← mul_assoc (Nat.factorial k : ℚ)⁻¹ (Nat.factorial k : ℚ), inv_mul_cancel₀ hkf, one_mul]

private lemma int_eq_of_poly_eval {p q : Polynomial ℚ}
    (hp : ∀ m : ℕ, p.eval (m : ℚ) = q.eval (m : ℚ)) (n : ℤ) : p.eval (n : ℚ) = q.eval (n : ℚ) :=
  congrArg (fun P : Polynomial ℚ ↦ P.eval (n : ℚ)) <| Polynomial.eq_of_infinite_eval_eq p q <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono (by rintro _ ⟨m, rfl⟩; exact hp m)

/-- Falling-factorial identity `(k! : ℤ) * intBinom n k = ∏ j ∈ Finset.range k, (n - j)`. -/
theorem factorial_mul_intBinom (n : ℤ) (k : ℕ) :
    (Nat.factorial k : ℤ) * intBinom n k = ∏ j ∈ Finset.range k, (n - (j : ℤ)) := by
  apply Int.cast_injective (α := ℚ)
  have hkf : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast; rw [ratCast_intBinom_eq_eval_intBinomPoly, intBinomPoly_eval, ← mul_assoc,
    mul_inv_cancel₀ hkf, one_mul]

/-- Pascal's identity `intBinom (n + 1) (k + 1) = intBinom n (k + 1) + intBinom n k`. -/
theorem intBinom_succ_succ (n : ℤ) (k : ℕ) :
    intBinom (n + 1) (k + 1) = intBinom n (k + 1) + intBinom n k := by
  have h := int_eq_of_poly_eval (p := (intBinomPoly (k + 1)).comp (Polynomial.X + 1))
    (q := intBinomPoly (k + 1) + intBinomPoly k) (fun m ↦ by
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      rw [show (m : ℚ) + 1 = (((m + 1 : ℕ) : ℤ) : ℚ) by push_cast; ring,
        ← ratCast_intBinom_eq_eval_intBinomPoly, ← Int.cast_natCast m,
        ← ratCast_intBinom_eq_eval_intBinomPoly, ← ratCast_intBinom_eq_eval_intBinomPoly]
      simp only [intBinom_natCast, ← Int.cast_add, ← Nat.cast_add, Nat.choose_succ_succ',
        add_comm (Nat.choose m k)]) n
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one] at h
  rw [show (n : ℚ) + 1 = ((n + 1 : ℤ) : ℚ) by push_cast; ring,
    ← ratCast_intBinom_eq_eval_intBinomPoly, ← ratCast_intBinom_eq_eval_intBinomPoly,
    ← ratCast_intBinom_eq_eval_intBinomPoly] at h
  exact_mod_cast h

/-- Chu--Vandermonde identity for integer binomial coefficients. -/
theorem intBinom_add (a b : ℤ) (k : ℕ) :
    intBinom (a + b) k = ∑ ij ∈ Finset.antidiagonal k, intBinom a ij.1 * intBinom b ij.2 := by
  have eval_sum' : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Polynomial ℚ) (x : ℚ),
      (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := fun s f x ↦ by
    change Polynomial.evalRingHom x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.evalRingHom x (f i)
    exact map_sum (Polynomial.evalRingHom x) f s
  have hnat : ∀ (m : ℕ) (y : ℤ), intBinom ((m : ℤ) + y) k =
      ∑ ij ∈ Finset.antidiagonal k, intBinom (m : ℤ) ij.1 * intBinom y ij.2 := fun m y ↦ by
    have h := int_eq_of_poly_eval
      (p := (intBinomPoly k).comp (Polynomial.C (m : ℚ) + Polynomial.X))
      (q := ∑ ij ∈ Finset.antidiagonal k,
        Polynomial.C (intBinom (m : ℤ) ij.1 : ℚ) * intBinomPoly ij.2) (fun r ↦ by
        rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
          eval_sum', show (m : ℚ) + (r : ℚ) = (((m + r : ℕ) : ℤ) : ℚ) by push_cast; ring,
          ← ratCast_intBinom_eq_eval_intBinomPoly]
        have hch : (intBinom ((m + r : ℕ) : ℤ) k : ℚ) = ∑ ij ∈ Finset.antidiagonal k,
            (intBinom (m : ℤ) ij.1 : ℚ) * (intBinom (r : ℤ) ij.2 : ℚ) := by
          simp only [intBinom_natCast]; exact_mod_cast Nat.add_choose_eq m r k
        rw [hch]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
        have h2 := ratCast_intBinom_eq_eval_intBinomPoly (r : ℤ) ij.2
        rw [Int.cast_natCast] at h2; rw [Polynomial.eval_mul, Polynomial.eval_C, ← h2]) y
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      eval_sum', show (m : ℚ) + (y : ℚ) = (((m : ℤ) + y : ℤ) : ℚ) by push_cast; ring,
      ← ratCast_intBinom_eq_eval_intBinomPoly] at h
    exact Int.cast_injective (α := ℚ) (by
      push_cast; exact h.trans <| Finset.sum_congr rfl fun ij _ ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          ← ratCast_intBinom_eq_eval_intBinomPoly y ij.2])
  have h := int_eq_of_poly_eval
    (p := (intBinomPoly k).comp (Polynomial.X + Polynomial.C (b : ℚ)))
    (q := ∑ ij ∈ Finset.antidiagonal k,
      intBinomPoly ij.1 * Polynomial.C (intBinom b ij.2 : ℚ)) (fun m ↦ by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        eval_sum', show (m : ℚ) + (b : ℚ) = (((m : ℤ) + b : ℤ) : ℚ) by push_cast; ring,
        ← ratCast_intBinom_eq_eval_intBinomPoly]
      have hm : (intBinom ((m : ℤ) + b) k : ℚ) = ∑ ij ∈ Finset.antidiagonal k,
          (intBinom (m : ℤ) ij.1 : ℚ) * (intBinom b ij.2 : ℚ) := by exact_mod_cast hnat m b
      rw [hm]; refine Finset.sum_congr rfl fun ij _ ↦ ?_
      have h1 := ratCast_intBinom_eq_eval_intBinomPoly (m : ℤ) ij.1
      rw [Int.cast_natCast] at h1; rw [Polynomial.eval_mul, Polynomial.eval_C, ← h1]) a
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    eval_sum', show (a : ℚ) + (b : ℚ) = ((a + b : ℤ) : ℚ) by push_cast; ring,
    ← ratCast_intBinom_eq_eval_intBinomPoly] at h
  exact Int.cast_injective (α := ℚ) (by
    push_cast; exact h.trans <| Finset.sum_congr rfl fun ij _ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← ratCast_intBinom_eq_eval_intBinomPoly a ij.1])

/-- Absorption identity
`intBinom a (i + v) * (i + v).choose i = intBinom a i * intBinom (a - i) v`. -/
theorem intBinom_mul_choose (a : ℤ) (i v : ℕ) :
    intBinom a (i + v) * ((i + v).choose i : ℤ) = intBinom a i * intBinom (a - i) v := by
  have h := int_eq_of_poly_eval
    (p := Polynomial.C ((Nat.choose (i + v) i : ℤ) : ℚ) * intBinomPoly (i + v))
    (q := intBinomPoly i * (intBinomPoly v).comp (Polynomial.X - Polynomial.C (i : ℚ)))
    (fun m ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [show (m : ℚ) - (i : ℚ) = (((m : ℤ) - (i : ℤ) : ℤ) : ℚ) by push_cast; ring,
        ← Int.cast_natCast m, ← ratCast_intBinom_eq_eval_intBinomPoly (m : ℤ) (i + v),
        ← ratCast_intBinom_eq_eval_intBinomPoly (m : ℤ) i,
        ← ratCast_intBinom_eq_eval_intBinomPoly ((m : ℤ) - (i : ℤ)) v]
      by_cases him : i ≤ m
      · rw [show (m : ℤ) - (i : ℤ) = ((m - i : ℕ) : ℤ) by omega]; simp only [intBinom_natCast]
        have hm1 : (m - i).descFactorial v * m.descFactorial i = m.descFactorial (i + v) := by
          simpa [Nat.add_sub_cancel_left] using Nat.descFactorial_mul_descFactorial
            (n := m) (k := i) (m := i + v) (Nat.le_add_right i v)
        have hch : (i + v).choose i * Nat.factorial v * Nat.factorial i =
            Nat.factorial (i + v) := by
          simpa [add_comm] using Nat.add_choose_mul_factorial_mul_factorial v i
        have hfac : (Nat.factorial (i + v) * (m - i).descFactorial v : ℕ) * m.descFactorial i =
            (Nat.factorial i * Nat.factorial v * (i + v).choose i) * m.descFactorial (i + v) := by
          calc (Nat.factorial (i + v) * (m - i).descFactorial v : ℕ) * m.descFactorial i
              = Nat.factorial (i + v) * ((m - i).descFactorial v * m.descFactorial i) := by ring
            _ = (Nat.factorial i * Nat.factorial v * (i + v).choose i) *
                  m.descFactorial (i + v) := by rw [hm1, ← hch]; ring
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          Nat.descFactorial_eq_factorial_mul_choose] at hfac
        have hnz : (Nat.factorial i * Nat.factorial v * Nat.factorial (i + v) : ℕ) ≠ 0 := by
          positivity
        exact_mod_cast Nat.mul_left_cancel (Nat.pos_of_ne_zero hnz) (by linarith only [hfac])
      · have hmi : m < i := Nat.lt_of_not_ge him
        simp [intBinom_natCast, Nat.choose_eq_zero_of_lt hmi,
          Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hmi (Nat.le_add_right i v))]) a
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, ← ratCast_intBinom_eq_eval_intBinomPoly a (i + v),
    ← ratCast_intBinom_eq_eval_intBinomPoly a i] at h
  rw [show (a : ℚ) - (i : ℚ) = ((a - (i : ℤ) : ℤ) : ℚ) by push_cast; ring,
    ← ratCast_intBinom_eq_eval_intBinomPoly (a - (i : ℤ)) v, mul_comm] at h
  exact_mod_cast h

/-- Adler's binomial symmetry: if `a + b + 1 = k`, then `intBinom b k = (-1)^k * intBinom a k`. -/
theorem intBinom_symm_of_add_add_one {a b : ℤ} {k : ℕ} (h : a + b + 1 = (k : ℤ)) :
    intBinom b k = (-1 : ℤ) ^ k * intBinom a k := by
  have hkf : (Nat.factorial k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply Int.eq_of_mul_eq_mul_left hkf
  rw [factorial_mul_intBinom b k, mul_left_comm, factorial_mul_intBinom a k]
  have hprod : ∏ j ∈ Finset.range k, (b - (j : ℤ)) =
      ∏ j ∈ Finset.range k, (-1 : ℤ) * (a - ((k - 1 - j : ℕ) : ℤ)) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hjlt : j < k := Finset.mem_range.mp hj
      rw [show b = (k : ℤ) - 1 - a by omega,
        show ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) by omega]; ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_range_reflect (fun i ↦ (a - (i : ℤ))) k]

end PseudoDiffOp

/-! ### 2. Formal pseudo-differential operators `F((D^{-1}))` -/

/-- The associative algebra `F((D^{-1}))` of formal pseudo-differential operators with
coefficients in a commutative `R`-algebra `F` equipped with an `R`-derivation `δ`. -/
@[ext]
structure PseudoDiffOp {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
    (δ : Derivation R F F) where
  /-- The coefficient `f_n` of `D^n` for `n : ℤ`. -/
  coeff : ℤ → F
  /-- Existence of an upper order bound above which all coefficients vanish. -/
  exists_upper : ∃ N : ℤ, ∀ n : ℤ, N < n → coeff n = 0

namespace PseudoDiffOp

section Additive

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F] {δ : Derivation R F F}

instance instZero : Zero (PseudoDiffOp δ) := ⟨⟨0, ⟨0, fun _ _ ↦ rfl⟩⟩⟩

instance instAdd : Add (PseudoDiffOp δ) := ⟨fun P Q ↦ ⟨P.coeff + Q.coeff, by
  obtain ⟨NP, hP⟩ := P.exists_upper; obtain ⟨NQ, hQ⟩ := Q.exists_upper
  exact ⟨max NP NQ, fun n hn ↦ by
    simp [hP n ((le_max_left NP NQ).trans_lt hn), hQ n ((le_max_right NP NQ).trans_lt hn)]⟩⟩⟩

instance instNeg : Neg (PseudoDiffOp δ) := ⟨fun P ↦ ⟨-P.coeff, by
  obtain ⟨NP, hP⟩ := P.exists_upper; exact ⟨NP, fun n hn ↦ by simp [hP n hn]⟩⟩⟩

instance instSub : Sub (PseudoDiffOp δ) := ⟨fun P Q ↦ ⟨P.coeff - Q.coeff, by
  obtain ⟨NP, hP⟩ := P.exists_upper; obtain ⟨NQ, hQ⟩ := Q.exists_upper
  exact ⟨max NP NQ, fun n hn ↦ by
    simp [hP n ((le_max_left NP NQ).trans_lt hn), hQ n ((le_max_right NP NQ).trans_lt hn)]⟩⟩⟩

instance instSMul {S : Type*} [SMulZeroClass S F] : SMul S (PseudoDiffOp δ) :=
  ⟨fun r P ↦ ⟨fun n ↦ r • P.coeff n, by
    obtain ⟨NP, hP⟩ := P.exists_upper; exact ⟨NP, fun n hn ↦ by simp [hP n hn]⟩⟩⟩

/-- Coefficient of `0 : PseudoDiffOp δ`. -/
@[simp, grind =] theorem zero_coeff (n : ℤ) : (0 : PseudoDiffOp δ).coeff n = 0 := rfl

/-- Coefficient of `P + Q`. -/
@[simp, grind =] theorem add_coeff (P Q : PseudoDiffOp δ) (n : ℤ) :
    (P + Q).coeff n = P.coeff n + Q.coeff n := rfl

/-- Coefficient of `-P`. -/
@[simp, grind =] theorem neg_coeff (P : PseudoDiffOp δ) (n : ℤ) : (-P).coeff n = -P.coeff n := rfl

/-- Coefficient of `P - Q`. -/
@[simp, grind =] theorem sub_coeff (P Q : PseudoDiffOp δ) (n : ℤ) :
    (P - Q).coeff n = P.coeff n - Q.coeff n := rfl

/-- Coefficient of `r • P`. -/
@[simp, grind =] theorem smul_coeff {S : Type*} [SMulZeroClass S F] (r : S)
    (P : PseudoDiffOp δ) (n : ℤ) : (r • P).coeff n = r • P.coeff n := rfl

instance instAddCommGroup : AddCommGroup (PseudoDiffOp δ) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero _ := by ext; simp
  nsmul_succ _ _ := by ext; simp [add_smul]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [add_smul]
  zsmul_neg' _ _ := by
    ext; simp only [smul_coeff, neg_coeff, zsmul_eq_mul, Int.cast_negSucc]; push_cast; ring

instance instModule {S : Type*} [Semiring S] [Module S F] : Module S (PseudoDiffOp δ) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [smul_add]
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

private def coeffAddMonoidHom (δ : Derivation R F F) (n : ℤ) : PseudoDiffOp δ →+ F where
  toFun P := P.coeff n; map_zero' := rfl; map_add' _ _ := rfl

/-- Coefficient of a finite sum in `PseudoDiffOp δ`. -/
@[simp] theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → PseudoDiffOp δ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (coeffAddMonoidHom δ n) f s

end Additive

section RingStructure

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F] {δ : Derivation R F F}

private lemma derivation_iterate_zero (k : ℕ) : (δ : F → F)^[k] 0 = 0 := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma derivation_iterate_add (k : ℕ) (a b : F) :
    (δ : F → F)^[k] (a + b) = (δ : F → F)^[k] a + (δ : F → F)^[k] b := by
  induction k generalizing a b with
  | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih]

private lemma derivation_iterate_zsmul (k : ℕ) (z : ℤ) (a : F) :
    (δ : F → F)^[k] (z • a) = z • (δ : F → F)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_zsmul]

private lemma derivation_iterate_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → F) :
    (δ : F → F)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (δ : F → F)^[k] (f i) := by
  induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply', ih, map_sum]

private def mulTerm (δ : Derivation R F F) (P Q : PseudoDiffOp δ) (m p q : ℤ) : F :=
  if m ≤ p + q then
    intBinom p (p + q - m).toNat • (P.coeff p * (δ : F → F)^[(p + q - m).toNat] (Q.coeff q))
  else 0

private def mulCoeffWith (δ : Derivation R F F) (P Q : PseudoDiffOp δ) (NP NQ m : ℤ) : F :=
  ∑ p ∈ Finset.Icc (m - NQ) NP, ∑ q ∈ Finset.Icc (m - NP) NQ, mulTerm δ P Q m p q

private lemma mulCoeffWith_eq_of_le {P Q : PseudoDiffOp δ} {NP NQ NP' NQ' : ℤ} (m : ℤ)
    (hP : ∀ p, NP < p → P.coeff p = 0) (hQ : ∀ q, NQ < q → Q.coeff q = 0)
    (hNP : NP ≤ NP') (hNQ : NQ ≤ NQ') :
    mulCoeffWith δ P Q NP NQ m = mulCoeffWith δ P Q NP' NQ' m := by
  have hsub : Finset.Icc (m - NQ) NP ×ˢ Finset.Icc (m - NP) NQ ⊆
      Finset.Icc (m - NQ') NP' ×ˢ Finset.Icc (m - NP') NQ' := fun pq hpq ↦ by
    simp only [Finset.mem_product, Finset.mem_Icc] at hpq ⊢; omega
  rw [mulCoeffWith, ← Finset.sum_product', mulCoeffWith, ← Finset.sum_product']
  refine Finset.sum_subset hsub fun pq hpq hn ↦ ?_
  simp only [Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hpq hn
  by_cases hp : pq.1 ≤ NP
  · by_cases hq : pq.2 ≤ NQ
    · by_cases hm : m ≤ pq.1 + pq.2
      · exfalso; exact absurd hq (not_le_of_gt (hn ⟨by omega, hp⟩ (by omega)))
      · simp [mulTerm, hm]
    · dsimp only [mulTerm]; split_ifs
      · rw [hQ pq.2 (lt_of_not_ge hq), derivation_iterate_zero, mul_zero, smul_zero]
      · rfl
  · simp [mulTerm, hP pq.1 (lt_of_not_ge hp)]

private lemma mulCoeffWith_eq_of_bounds {P Q : PseudoDiffOp δ} {NP NQ NP' NQ' : ℤ} (m : ℤ)
    (hP : ∀ p, NP < p → P.coeff p = 0) (hQ : ∀ q, NQ < q → Q.coeff q = 0)
    (hP' : ∀ p, NP' < p → P.coeff p = 0) (hQ' : ∀ q, NQ' < q → Q.coeff q = 0) :
    mulCoeffWith δ P Q NP NQ m = mulCoeffWith δ P Q NP' NQ' m :=
  (mulCoeffWith_eq_of_le m hP hQ (le_max_left NP NP') (le_max_left NQ NQ')).trans
    (mulCoeffWith_eq_of_le m hP' hQ' (le_max_right NP NP') (le_max_right NQ NQ')).symm

instance instOne : One (PseudoDiffOp δ) where
  one := ⟨fun n ↦ if n = 0 then 1 else 0,
    ⟨0, fun _ hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hn)⟩⟩

/-- Coefficient of `1 : PseudoDiffOp δ`. -/
@[simp, grind =] theorem one_coeff (n : ℤ) :
    (1 : PseudoDiffOp δ).coeff n = if n = 0 then 1 else 0 := rfl

/-- Product of two formal pseudo-differential operators via the generalized Leibniz rule. -/
def mul (P Q : PseudoDiffOp δ) : PseudoDiffOp δ :=
  let NP := Classical.choose P.exists_upper; let NQ := Classical.choose Q.exists_upper
  { coeff := fun m ↦ mulCoeffWith δ P Q NP NQ m
    exists_upper := ⟨NP + NQ, fun m hm ↦ by
      simp [mulCoeffWith, Finset.Icc_eq_empty_of_lt (by omega : NP < m - NQ)]⟩ }

instance instMul : Mul (PseudoDiffOp δ) := ⟨mul⟩

/-- Coefficient of `(P * Q).coeff m` computed using any valid upper bounds `NP` and `NQ`. -/
theorem coeff_mul_eq_sum (P Q : PseudoDiffOp δ) {NP NQ : ℤ}
    (hP : ∀ p, NP < p → P.coeff p = 0) (hQ : ∀ q, NQ < q → Q.coeff q = 0) (m : ℤ) :
    (P * Q).coeff m =
      ∑ p ∈ Finset.Icc (m - NQ) NP, ∑ q ∈ Finset.Icc (m - NP) NQ,
        if m ≤ p + q then
          intBinom p (p + q - m).toNat •
            (P.coeff p * (δ : F → F)^[(p + q - m).toNat] (Q.coeff q))
        else 0 :=
  mulCoeffWith_eq_of_bounds m (Classical.choose_spec P.exists_upper)
    (Classical.choose_spec Q.exists_upper) hP hQ

private lemma coeff_mul_of_left_zero_deg {P Q : PseudoDiffOp δ}
    (hP0 : ∀ p, p ≠ 0 → P.coeff p = 0) (m : ℤ) : (P * Q).coeff m = P.coeff 0 * Q.coeff m := by
  obtain ⟨NQ, hQ⟩ := Q.exists_upper
  rw [coeff_mul_eq_sum P Q (fun p hp ↦ hP0 p (ne_of_gt hp)) hQ m]
  by_cases hm : m ≤ NQ
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (fun p _ hp0 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hP0 p hp0]),
      Finset.sum_eq_single_of_mem m (Finset.mem_Icc.mpr ⟨by omega, hm⟩)]
    · simp
    · intro q hq hqm
      have hm_lt : m < q := lt_of_le_of_ne (by simpa using (Finset.mem_Icc.mp hq).1) hqm.symm
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (0 + q - m).toNat ≠ 0)
      simp only [zero_add] at hk
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ 0 + q) h), zero_add, hk,
        intBinom_zero_left, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
        zero_smul]
  · rw [Finset.Icc_eq_empty_of_lt (by omega : 0 < m - NQ), Finset.sum_empty,
      hQ m (lt_of_not_ge hm), mul_zero]

private lemma coeff_mul_of_right_const {P Q : PseudoDiffOp δ} {b : ℤ}
    (hQ0 : ∀ q, q ≠ b → Q.coeff q = 0) (hd : δ (Q.coeff b) = 0) (m : ℤ) :
    (P * Q).coeff m = P.coeff (m - b) * Q.coeff b := by
  obtain ⟨NP, hP⟩ := P.exists_upper
  rw [coeff_mul_eq_sum P Q hP (fun q hq ↦ hQ0 q (ne_of_gt hq)) m]
  by_cases hm : m - b ≤ NP
  · have hb : b ∈ Finset.Icc (m - NP) b := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single_of_mem (m - b) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]
    · rw [Finset.sum_eq_single_of_mem b hb (fun q _ hqb ↦ by simp [hQ0 q hqb])]; simp
    · intro p hp hpm
      have hm_lt : m - b < p := lt_of_le_of_ne (Finset.mem_Icc.mp hp).1 hpm.symm
      rw [Finset.sum_eq_single_of_mem b hb (fun q _ hqb ↦ by simp [hQ0 q hqb])]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (p + b - m).toNat ≠ 0)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ p + b) h), hk,
        Function.iterate_succ_apply, hd, derivation_iterate_zero, mul_zero, smul_zero]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hm), Finset.sum_empty,
      hP (m - b) (lt_of_not_ge hm), zero_mul]

private lemma sum_antidiagonal_antidiagonal {M : Type*} [AddCommMonoid M] (s : ℕ)
    (F : ℕ → ℕ → ℕ → M) :
    ∑ rl ∈ Finset.antidiagonal s, ∑ uv ∈ Finset.antidiagonal rl.1, F uv.1 uv.2 rl.2 =
      ∑ ij ∈ Finset.antidiagonal s, ∑ vl ∈ Finset.antidiagonal ij.2, F ij.1 vl.1 vl.2 := by
  let B := ((Finset.range (s + 1) ×ˢ Finset.range (s + 1) ×ˢ Finset.range (s + 1)).filter
    fun x : ℕ × ℕ × ℕ ↦ x.1 + x.2.1 + x.2.2 = s)
  have hL : ∑ rl ∈ Finset.antidiagonal s, ∑ uv ∈ Finset.antidiagonal rl.1, F uv.1 uv.2 rl.2 =
      ∑ x ∈ B, F x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.2.1, (p.2.2, p.1.2)))
      (fun ⟨⟨r, l⟩, ⟨u, v⟩⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
      (fun ⟨⟨r₁, l₁⟩, ⟨u₁, v₁⟩⟩ hp₁ ⟨⟨r₂, l₂⟩, ⟨u₂, v₂⟩⟩ hp₂ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp₁ hp₂
        rcases h with ⟨rfl, rfl, rfl⟩; simp only [show r₁ = r₂ by omega])
      (fun b hb ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
        exact ⟨⟨(b.1 + b.2.1, b.2.2), (b.1, b.2.1)⟩, by simp [hb.2], rfl⟩) (fun _ _ ↦ rfl)
  have hR : ∑ ij ∈ Finset.antidiagonal s, ∑ vl ∈ Finset.antidiagonal ij.2, F ij.1 vl.1 vl.2 =
      ∑ x ∈ B, F x.1 x.2.1 x.2.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.1.1, (p.2.1, p.2.2)))
      (fun ⟨⟨i, j⟩, ⟨v, l⟩⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
      (fun ⟨⟨i₁, j₁⟩, ⟨v₁, l₁⟩⟩ hp₁ ⟨⟨i₂, j₂⟩, ⟨v₂, l₂⟩⟩ hp₂ h ↦ by
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hp₁ hp₂
        rcases h with ⟨rfl, rfl, rfl⟩; simp only [show j₁ = j₂ by omega])
      (fun b hb ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb
        exact ⟨⟨(b.1, b.2.1 + b.2.2), (b.2.1, b.2.2)⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr (by rw [← hb.2]; ring),
            Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩) (fun _ _ ↦ rfl)
  exact hL.trans hR.symm

private lemma monomial_assoc_coeff (a b c m : ℤ) (f g h : F)
    {NP NQ NS : ℤ} (ha : a ≤ NP) (hb : b ≤ NQ) (hc : c ≤ NS) :
    (∑ r ∈ Finset.Icc (m - NS) (NP + NQ),
      if m ≤ r + c then intBinom r (r + c - m).toNat •
        ((if r ≤ a + b then intBinom a (a + b - r).toNat • (f * (δ : F → F)^[(a + b - r).toNat] g)
          else 0) * (δ : F → F)^[(r + c - m).toNat] h) else 0) =
    (∑ t ∈ Finset.Icc (m - NP) (NQ + NS),
      if m ≤ a + t then intBinom a (a + t - m).toNat •
        (f * (δ : F → F)^[(a + t - m).toNat] (if t ≤ b + c then
          intBinom b (b + c - t).toNat • (g * (δ : F → F)^[(b + c - t).toNat] h) else 0))
      else 0) := by
  by_cases hm : m ≤ a + b + c
  · set s : ℕ := (a + b + c - m).toNat
    have hL : (∑ r ∈ Finset.Icc (m - NS) (NP + NQ),
        if m ≤ r + c then intBinom r (r + c - m).toNat •
          ((if r ≤ a + b then intBinom a (a + b - r).toNat •
            (f * (δ : F → F)^[(a + b - r).toNat] g) else 0) *
            (δ : F → F)^[(r + c - m).toNat] h) else 0) =
        ∑ ij ∈ Finset.antidiagonal s, (intBinom a ij.1 * intBinom (a + b - (ij.1 : ℤ)) ij.2) •
          (f * (δ : F → F)^[ij.1] g * (δ : F → F)^[ij.2] h) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
          Finset.Icc (m - c) (a + b) ⊆ Finset.Icc (m - NS) (NP + NQ)) (fun r hr hnr ↦ by
        simp only [Finset.mem_Icc, not_and, not_le] at hr hnr
        split_ifs with h1 h2 <;> [exact absurd h2 (not_le_of_gt (hnr (by omega))); simp; rfl])]
      refine Finset.sum_bij (fun r _ ↦ ((a + b - r).toNat, (r + c - m).toNat))
        (fun r hr ↦ by simp only [Finset.mem_Icc] at hr; simp [Finset.mem_antidiagonal]; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by
          simp only [Finset.mem_Icc] at hr₁ hr₂; have := congrArg Prod.fst h; omega)
        (fun ij hij ↦ by
          simp only [Finset.mem_antidiagonal] at hij
          exact ⟨a + b - (ij.1 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by ext <;> dsimp only <;> omega⟩)
        (fun r hr ↦ by
          simp only [Finset.mem_Icc] at hr
          rw [ite_eq_left_iff.mpr (fun h_abs ↦ absurd (by omega : m ≤ r + c) h_abs),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd hr.2 h_abs), smul_mul_assoc, ← smul_assoc,
            smul_eq_mul, mul_comm (intBinom _ _), show a + b - ↑(a + b - r).toNat = r by omega])
    have hR : (∑ t ∈ Finset.Icc (m - NP) (NQ + NS),
        if m ≤ a + t then intBinom a (a + t - m).toNat •
          (f * (δ : F → F)^[(a + t - m).toNat]
            (if t ≤ b + c then intBinom b (b + c - t).toNat •
              (g * (δ : F → F)^[(b + c - t).toNat] h) else 0)) else 0) =
        ∑ rl ∈ Finset.antidiagonal s, (intBinom a rl.1 * intBinom b rl.2) •
          (f * (δ : F → F)^[rl.1] (g * (δ : F → F)^[rl.2] h)) := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
          Finset.Icc (m - a) (b + c) ⊆ Finset.Icc (m - NP) (NQ + NS)) (fun t ht hnt ↦ by
        simp only [Finset.mem_Icc, not_and, not_le] at ht hnt
        split_ifs with h1 h2
        · exact absurd h2 (not_le_of_gt (hnt (by omega)))
        · rw [derivation_iterate_zero, mul_zero, smul_zero]
        · rfl)]
      refine Finset.sum_bij (fun t _ ↦ ((a + t - m).toNat, (b + c - t).toNat))
        (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; simp [Finset.mem_antidiagonal]; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by
          simp only [Finset.mem_Icc] at ht₁ ht₂; have := congrArg Prod.fst h; omega)
        (fun rl hrl ↦ by
          simp only [Finset.mem_antidiagonal] at hrl
          exact ⟨b + c - (rl.2 : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            by ext <;> dsimp only <;> omega⟩)
        (fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          rw [ite_eq_left_iff.mpr (fun h_abs ↦ absurd (by omega : m ≤ a + t) h_abs),
            ite_eq_left_iff.mpr (fun h_abs ↦ absurd (by omega : t ≤ b + c) h_abs),
            derivation_iterate_zsmul, mul_smul_comm, ← smul_assoc, smul_eq_mul])
    rw [hL, hR]
    have hR1 : (∑ rl ∈ Finset.antidiagonal s, (intBinom a rl.1 * intBinom b rl.2) •
            (f * (δ : F → F)^[rl.1] (g * (δ : F → F)^[rl.2] h))) =
        ∑ rl ∈ Finset.antidiagonal s, ∑ uv ∈ Finset.antidiagonal rl.1,
          (intBinom a (uv.1 + uv.2) * ((uv.1 + uv.2).choose uv.1 : ℤ) * intBinom b rl.2) •
            (f * (δ : F → F)^[uv.1] g * (δ : F → F)^[uv.2 + rl.2] h) := by
      refine Finset.sum_congr rfl fun rl _ ↦ ?_
      rw [Derivation.iterate_apply_mul δ rl.1 g ((δ : F → F)^[rl.2] h),
        Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      rw [← Finset.mem_antidiagonal.mp huv, ← Function.iterate_add_apply (δ : F → F) uv.2 rl.2,
        mul_smul_comm, ← natCast_zsmul, smul_smul, ← mul_assoc,
        mul_right_comm (intBinom a (uv.1 + uv.2)) (intBinom b rl.2)
          ((uv.1 + uv.2).choose uv.1 : ℤ), mul_assoc f]
    rw [hR1, sum_antidiagonal_antidiagonal s (fun u v l ↦
      (intBinom a (u + v) * ((u + v).choose u : ℤ) * intBinom b l) •
        (f * (δ : F → F)^[u] g * (δ : F → F)^[v + l] h))]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hcoeff : ∑ vl ∈ Finset.antidiagonal ij.2,
          intBinom a (ij.1 + vl.1) * ((ij.1 + vl.1).choose ij.1 : ℤ) * intBinom b vl.2 =
        intBinom a ij.1 * intBinom (a + b - (ij.1 : ℤ)) ij.2 := by
      calc _ = ∑ vl ∈ Finset.antidiagonal ij.2,
              (intBinom a ij.1 * intBinom (a - (ij.1 : ℤ)) vl.1) * intBinom b vl.2 :=
            Finset.sum_congr rfl fun vl _ ↦ by rw [intBinom_mul_choose]
        _ = intBinom a ij.1 * ∑ vl ∈ Finset.antidiagonal ij.2,
              intBinom (a - (ij.1 : ℤ)) vl.1 * intBinom b vl.2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = intBinom a ij.1 * intBinom (a + b - (ij.1 : ℤ)) ij.2 := by rw [← intBinom_add]; ring_nf
    have hconst : (∑ vl ∈ Finset.antidiagonal ij.2,
          (intBinom a (ij.1 + vl.1) * ((ij.1 + vl.1).choose ij.1 : ℤ) * intBinom b vl.2) •
            (f * (δ : F → F)^[ij.1] g * (δ : F → F)^[vl.1 + vl.2] h)) =
        ∑ vl ∈ Finset.antidiagonal ij.2,
          (intBinom a (ij.1 + vl.1) * ((ij.1 + vl.1).choose ij.1 : ℤ) * intBinom b vl.2) •
            (f * (δ : F → F)^[ij.1] g * (δ : F → F)^[ij.2] h) :=
      Finset.sum_congr rfl fun vl hvl ↦ by rw [Finset.mem_antidiagonal.mp hvl]
    rw [hconst, ← hcoeff, Finset.sum_smul]
  · refine (Finset.sum_eq_zero fun r _ ↦ ?_).trans (Finset.sum_eq_zero fun t _ ↦ ?_).symm
    · split_ifs <;> [omega; simp; rfl]
    · split_ifs <;> [omega; (rw [derivation_iterate_zero, mul_zero, smul_zero]); rfl]

private lemma coeff_mul_box {P Q : PseudoDiffOp δ} {NP NQ LoP LoQ r : ℤ}
    (hP : ∀ p, NP < p → P.coeff p = 0) (hQ : ∀ q, NQ < q → Q.coeff q = 0)
    (hrP : LoP ≤ r - NQ) (hrQ : LoQ ≤ r - NP) :
    (P * Q).coeff r = ∑ a ∈ Finset.Icc LoP NP, ∑ b ∈ Finset.Icc LoQ NQ,
      if r ≤ a + b then intBinom a (a + b - r).toNat •
        (P.coeff a * (δ : F → F)^[(a + b - r).toNat] (Q.coeff b)) else 0 := by
  rw [coeff_mul_eq_sum P Q hP hQ r, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_subset (fun ⟨a, b⟩ hab ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢; omega)
    fun ⟨a, b⟩ hab hnab ↦ by
      simp only [Finset.mem_product, Finset.mem_Icc, not_and, not_le] at hab hnab
      split_ifs with hle
      · exact absurd hab.2.2 (not_le_of_gt (hnab ⟨by omega, hab.1.2⟩ (by omega)))
      · rfl

instance instRing : Ring (PseudoDiffOp δ) where
  __ := instAddCommGroup
  mul_assoc P Q S := by
    ext m
    obtain ⟨NP₀, hP₀⟩ := P.exists_upper; obtain ⟨NQ₀, hQ₀⟩ := Q.exists_upper
    obtain ⟨NS₀, hS₀⟩ := S.exists_upper
    let N := max (max NP₀ NQ₀) (max NS₀ 0)
    have hN0 : 0 ≤ N := le_trans (le_max_right NS₀ 0) (le_max_right _ _)
    have hP : ∀ p, N < p → P.coeff p = 0 := fun p hp ↦
      hP₀ p (lt_of_le_of_lt (le_trans (le_max_left NP₀ NQ₀) (le_max_left _ _)) hp)
    have hQ : ∀ q, N < q → Q.coeff q = 0 := fun q hq ↦
      hQ₀ q (lt_of_le_of_lt (le_trans (le_max_right NP₀ NQ₀) (le_max_left _ _)) hq)
    have hS : ∀ c, N < c → S.coeff c = 0 := fun c hc ↦
      hS₀ c (lt_of_le_of_lt (le_trans (le_max_left NS₀ 0) (le_max_right _ _)) hc)
    have hPQ : ∀ r, N + N < r → (P * Q).coeff r = 0 := fun r hr ↦ by
      rw [coeff_mul_eq_sum P Q hP hQ r,
        Finset.Icc_eq_empty_of_lt (by omega : N < r - N), Finset.sum_empty]
    have hQS : ∀ t, N + N < t → (Q * S).coeff t = 0 := fun t ht ↦ by
      rw [coeff_mul_eq_sum Q S hQ hS t,
        Finset.Icc_eq_empty_of_lt (by omega : N < t - N), Finset.sum_empty]
    rw [coeff_mul_eq_sum (P * Q) S hPQ hS m, coeff_mul_eq_sum P (Q * S) hP hQS m]
    let A := Finset.Icc (m - 3 * N) N
    have hAsub : Finset.Icc (m - (N + N)) N ⊆ A := Finset.Icc_subset_Icc_left (by omega)
    have hL_box : (∑ r ∈ Finset.Icc (m - N) (N + N), ∑ c ∈ Finset.Icc (m - (N + N)) N,
          if m ≤ r + c then intBinom r (r + c - m).toNat •
            ((P * Q).coeff r * (δ : F → F)^[(r + c - m).toNat] (S.coeff c)) else 0) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ r ∈ Finset.Icc (m - N) (N + N),
          if m ≤ r + c then intBinom r (r + c - m).toNat •
            ((if r ≤ a + b then intBinom a (a + b - r).toNat •
              (P.coeff a * (δ : F → F)^[(a + b - r).toNat] (Q.coeff b)) else 0) *
              (δ : F → F)^[(r + c - m).toNat] (S.coeff c)) else 0 := by
      have hL_in : ∀ r ∈ Finset.Icc (m - N) (N + N), ∀ c ∈ A,
          (if m ≤ r + c then intBinom r (r + c - m).toNat •
            ((P * Q).coeff r * (δ : F → F)^[(r + c - m).toNat] (S.coeff c)) else 0) =
          ∑ a ∈ A, ∑ b ∈ A, if m ≤ r + c then intBinom r (r + c - m).toNat •
            ((if r ≤ a + b then intBinom a (a + b - r).toNat •
              (P.coeff a * (δ : F → F)^[(a + b - r).toNat] (Q.coeff b)) else 0) *
              (δ : F → F)^[(r + c - m).toNat] (S.coeff c)) else 0 := by
        intro r hr c hc; simp only [A, Finset.mem_Icc] at hr hc
        split_ifs
        · have h1 : m - 3 * N ≤ r - N := by omega
          rw [coeff_mul_box hP hQ h1 h1, Finset.sum_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_mul, Finset.smul_sum]
        · simp
      calc _ = ∑ r ∈ Finset.Icc (m - N) (N + N), ∑ c ∈ A,
              if m ≤ r + c then intBinom r (r + c - m).toNat •
                ((P * Q).coeff r * (δ : F → F)^[(r + c - m).toNat] (S.coeff c)) else 0 :=
              Finset.sum_congr rfl fun r hr ↦ Finset.sum_subset hAsub fun c hc hnc ↦ by
                simp only [A, Finset.mem_Icc, not_and, not_le] at hr hc hnc
                split_ifs <;> [omega; rfl]
        _ = ∑ r ∈ Finset.Icc (m - N) (N + N), ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, _ :=
              Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun c hc ↦ hL_in r hr c hc
        _ = ∑ c ∈ A, ∑ r ∈ Finset.Icc (m - N) (N + N), ∑ a ∈ A, ∑ b ∈ A, _ := Finset.sum_comm
        _ = ∑ c ∈ A, ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ Finset.Icc (m - N) (N + N), _ :=
              Finset.sum_congr rfl fun c _ ↦ by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ a ∈ A, ∑ c ∈ A, ∑ b ∈ A, ∑ r ∈ Finset.Icc (m - N) (N + N), _ := Finset.sum_comm
        _ = ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ r ∈ Finset.Icc (m - N) (N + N), _ :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    have hR_box : (∑ a ∈ Finset.Icc (m - (N + N)) N, ∑ t ∈ Finset.Icc (m - N) (N + N),
          if m ≤ a + t then intBinom a (a + t - m).toNat •
            (P.coeff a * (δ : F → F)^[(a + t - m).toNat] ((Q * S).coeff t)) else 0) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ Finset.Icc (m - N) (N + N),
          if m ≤ a + t then intBinom a (a + t - m).toNat •
            (P.coeff a * (δ : F → F)^[(a + t - m).toNat]
              (if t ≤ b + c then intBinom b (b + c - t).toNat •
                (Q.coeff b * (δ : F → F)^[(b + c - t).toNat] (S.coeff c)) else 0)) else 0 := by
      have hR_in : ∀ a ∈ A, ∀ t ∈ Finset.Icc (m - N) (N + N),
          (if m ≤ a + t then intBinom a (a + t - m).toNat •
            (P.coeff a * (δ : F → F)^[(a + t - m).toNat] ((Q * S).coeff t)) else 0) =
          ∑ b ∈ A, ∑ c ∈ A, if m ≤ a + t then intBinom a (a + t - m).toNat •
            (P.coeff a * (δ : F → F)^[(a + t - m).toNat]
              (if t ≤ b + c then intBinom b (b + c - t).toNat •
                (Q.coeff b * (δ : F → F)^[(b + c - t).toNat] (S.coeff c)) else 0)) else 0 := by
        intro a ha t ht; simp only [A, Finset.mem_Icc] at ha ht
        split_ifs
        · have h1 : m - 3 * N ≤ t - N := by omega
          rw [coeff_mul_box hQ hS h1 h1, derivation_iterate_sum, Finset.mul_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [derivation_iterate_sum, Finset.mul_sum, Finset.smul_sum]
        · simp
      calc _ = ∑ a ∈ A, ∑ t ∈ Finset.Icc (m - N) (N + N),
              if m ≤ a + t then intBinom a (a + t - m).toNat •
                (P.coeff a * (δ : F → F)^[(a + t - m).toNat] ((Q * S).coeff t)) else 0 :=
              Finset.sum_subset hAsub fun a ha hna ↦ Finset.sum_eq_zero fun t ht ↦ by
                simp only [A, Finset.mem_Icc, not_and, not_le] at ha hna ht
                split_ifs
                · rw [hQS t (by omega), derivation_iterate_zero, mul_zero, smul_zero]
                · rfl
        _ = ∑ a ∈ A, ∑ t ∈ Finset.Icc (m - N) (N + N), ∑ b ∈ A, ∑ c ∈ A, _ :=
              Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun t ht ↦ hR_in a ha t ht
        _ = ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ t ∈ Finset.Icc (m - N) (N + N), _ :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    rw [hL_box, hR_box]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      Finset.sum_congr rfl fun c hc ↦ ?_
    dsimp only [A] at ha hb hc; simp only [Finset.mem_Icc] at ha hb hc
    exact monomial_assoc_coeff a b c m (P.coeff a) (Q.coeff b) (S.coeff c) ha.2 hb.2 hc.2
  one_mul P := by ext m; rw [coeff_mul_of_left_zero_deg (fun p hp ↦ by simp [hp])]; simp
  mul_one P := by
    ext m; rw [coeff_mul_of_right_const (b := 0) (fun q hq ↦ by simp [hq]) (by simp)]; simp
  left_distrib P Q S := by
    ext m; obtain ⟨NP, hP⟩ := P.exists_upper; obtain ⟨NQ, hQ⟩ := Q.exists_upper
    obtain ⟨NS, hS⟩ := S.exists_upper; let NQS := max NQ NS
    have hQ' : ∀ q, NQS < q → Q.coeff q = 0 := fun q hq ↦ hQ q ((le_max_left NQ NS).trans_lt hq)
    have hS' : ∀ q, NQS < q → S.coeff q = 0 := fun q hq ↦ hS q ((le_max_right NQ NS).trans_lt hq)
    rw [add_coeff, coeff_mul_eq_sum P (Q + S) hP (fun q hq ↦ by simp [hQ' q hq, hS' q hq]) m,
      coeff_mul_eq_sum P Q hP hQ' m, coeff_mul_eq_sum P S hP hS' m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> [rw [add_coeff, derivation_iterate_add, mul_add, smul_add]; rw [add_zero]]
  right_distrib P Q S := by
    ext m; obtain ⟨NP, hP⟩ := P.exists_upper; obtain ⟨NQ, hQ⟩ := Q.exists_upper
    obtain ⟨NS, hS⟩ := S.exists_upper; let NPQ := max NP NQ
    have hP' : ∀ p, NPQ < p → P.coeff p = 0 := fun p hp ↦ hP p ((le_max_left NP NQ).trans_lt hp)
    have hQ' : ∀ p, NPQ < p → Q.coeff p = 0 := fun p hp ↦ hQ p ((le_max_right NP NQ).trans_lt hp)
    rw [add_coeff, coeff_mul_eq_sum (P + Q) S (fun p hp ↦ by simp [hP' p hp, hQ' p hp]) hS m,
      coeff_mul_eq_sum P S hP' hS m, coeff_mul_eq_sum Q S hQ' hS m, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> simp [add_mul, smul_add]
  zero_mul P := by
    ext m; obtain ⟨NP, hP⟩ := P.exists_upper
    rw [coeff_mul_eq_sum 0 P (fun _ _ ↦ rfl) hP (NP := 0) m, zero_coeff]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
  mul_zero P := by
    ext m; obtain ⟨NP, hP⟩ := P.exists_upper
    rw [coeff_mul_eq_sum P 0 hP (fun _ _ ↦ rfl) (NQ := 0) m, zero_coeff]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      split_ifs <;> [rw [zero_coeff, derivation_iterate_zero, mul_zero, smul_zero]; rfl]
  zsmul := (· • ·)
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [add_smul]
  zsmul_neg' _ _ := by
    ext; simp only [smul_coeff, neg_coeff, zsmul_eq_mul, Int.cast_negSucc]; push_cast; ring

/-- Monomial `f D^n` in `PseudoDiffOp δ`. -/
@[expose] def monomial (δ : Derivation R F F) (n : ℤ) (f : F) : PseudoDiffOp δ where
  coeff k := if k = n then f else 0
  exists_upper := ⟨n, fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hk)⟩

/-- Coefficient of a monomial `monomial δ n f`. -/
@[simp, grind =] theorem monomial_coeff (n k : ℤ) (f : F) :
    (monomial δ n f).coeff k = if k = n then f else 0 := rfl

/-- `monomial δ n 0 = 0`. -/
@[simp] theorem monomial_zero (n : ℤ) : monomial δ n (0 : F) = 0 := by ext; simp

/-- Additivity of `monomial δ n` in the coefficient argument. -/
theorem monomial_add (n : ℤ) (f g : F) :
    monomial δ n (f + g) = monomial δ n f + monomial δ n g := by
  ext; simp only [monomial_coeff, add_coeff]; split_ifs <;> simp

/-- Product of two monomials `f D^a` and `g D^b` in `PseudoDiffOp δ`. -/
theorem monomial_mul_monomial_coeff (a b : ℤ) (f g : F) (m : ℤ) :
    (monomial δ a f * monomial δ b g).coeff m =
      if m ≤ a + b then intBinom a (a + b - m).toNat • (f * (δ : F → F)^[(a + b - m).toNat] g)
      else 0 := by
  have ha : ∀ p, a < p → (monomial δ a f).coeff p = 0 := fun _ hp ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hp)
  have hb : ∀ q, b < q → (monomial δ b g).coeff q = 0 := fun _ hq ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hq)
  rw [coeff_mul_eq_sum (monomial δ a f) (monomial δ b g) ha hb m]
  by_cases hm : m ≤ a + b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
      Finset.sum_eq_single_of_mem a (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (fun _ _ hpa ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hpa]),
      Finset.sum_eq_single_of_mem b (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (fun _ _ hqb ↦ by simp [hqb])]
    simp [hm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
      Finset.Icc_eq_empty_of_lt (by omega : a < m - b), Finset.sum_empty]

/-- Product of two degree-`0` monomials. -/
theorem monomial_zero_mul (f g : F) :
    monomial δ 0 f * monomial δ 0 g = monomial δ 0 (f * g) := by
  ext m; rw [coeff_mul_of_left_zero_deg (fun p hp ↦ by simp [hp])]; simp

instance instAlgebra : Algebra R (PseudoDiffOp δ) where
  algebraMap :=
    { toFun := fun r ↦ monomial δ 0 (algebraMap R F r)
      map_one' := by ext m; simp
      map_mul' _ _ := by rw [map_mul, monomial_zero_mul]
      map_zero' := by ext m; simp
      map_add' _ _ := by rw [map_add, monomial_add] }
  commutes' r P := by
    ext m
    change (monomial δ 0 (algebraMap R F r) * P).coeff m =
      (P * monomial δ 0 (algebraMap R F r)).coeff m
    rw [coeff_mul_of_left_zero_deg (fun p hp ↦ by simp [hp]),
      coeff_mul_of_right_const (b := 0) (fun q hq ↦ by simp [hq])
        (by simp [Derivation.map_algebraMap δ r])]
    simp [Algebra.commutes]
  smul_def' r P := by
    ext m; change r • P.coeff m = (monomial δ 0 (algebraMap R F r) * P).coeff m
    rw [coeff_mul_of_left_zero_deg (fun p hp ↦ by simp [hp])]; simp [Algebra.smul_def]

/-- Canonical `R`-algebra embedding `C : F →ₐ[R] PseudoDiffOp δ` of order-`0` operators. -/
@[expose] def C (δ : Derivation R F F) : F →ₐ[R] PseudoDiffOp δ where
  toFun := monomial δ 0
  map_one' := by ext m; simp
  map_mul' f g := (monomial_zero_mul f g).symm
  map_zero' := monomial_zero 0
  map_add' := monomial_add 0
  commutes' _ := rfl

/-- Coefficient of `C δ f`. -/
@[simp, grind =] theorem C_coeff (f : F) (n : ℤ) : (C δ f).coeff n = if n = 0 then f else 0 := rfl

/-- Underlying monomial form of `C δ f`. -/
theorem C_apply (f : F) : C δ f = monomial δ 0 f := rfl

/-- Injectivity of the order-`0` coefficient embedding `C δ`. -/
theorem C_injective : Function.Injective (C δ) := fun _ _ h ↦ by
  simpa only [C_coeff, ↓reduceIte] using congrArg (fun P : PseudoDiffOp δ ↦ P.coeff 0) h

/-- Coefficient of left multiplication `C δ f * P`. -/
@[simp] theorem coeff_C_mul (f : F) (P : PseudoDiffOp δ) (m : ℤ) :
    (C δ f * P).coeff m = f * P.coeff m := by
  rw [coeff_mul_of_left_zero_deg (fun p hp ↦ by simp [hp])]; simp

/-- Formal derivation operator `D` in `PseudoDiffOp δ`. -/
@[expose] def D (δ : Derivation R F F) : PseudoDiffOp δ := monomial δ 1 1

/-- Formal inverse operator `D⁻¹` in `PseudoDiffOp δ`. -/
@[expose] def DInv (δ : Derivation R F F) : PseudoDiffOp δ := monomial δ (-1) 1

/-- Integer power `D^n` in `PseudoDiffOp δ`. -/
@[expose] def dPow (δ : Derivation R F F) (n : ℤ) : PseudoDiffOp δ := monomial δ n 1

/-- Coefficient of `D δ`. -/
@[simp, grind =] theorem D_coeff (k : ℤ) : (D δ).coeff k = if k = 1 then 1 else 0 := rfl

/-- Coefficient of `DInv δ`. -/
@[simp, grind =] theorem DInv_coeff (k : ℤ) : (DInv δ).coeff k = if k = -1 then 1 else 0 := rfl

/-- Coefficient of `dPow δ n`. -/
@[simp, grind =] theorem dPow_coeff (n k : ℤ) :
    (dPow δ n).coeff k = if k = n then 1 else 0 := rfl

/-- `D^0 = 1`. -/
@[simp] theorem dPow_zero : dPow δ 0 = 1 := by ext; simp

/-- `D^1 = D`. -/
@[simp] theorem dPow_one : dPow δ 1 = D δ := rfl

/-- `D^{-1} = DInv`. -/
@[simp] theorem dPow_neg_one : dPow δ (-1) = DInv δ := rfl

/-- Decomposition `monomial δ n f = C δ f * dPow δ n`. -/
theorem monomial_eq_C_mul_dPow (n : ℤ) (f : F) : monomial δ n f = C δ f * dPow δ n := by
  ext m; rw [coeff_C_mul]; simp

/-- Multiplication of integer powers `D^a * D^b = D^{a + b}`. -/
@[simp] theorem dPow_mul_dPow (a b : ℤ) : dPow δ a * dPow δ b = dPow δ (a + b) := by
  ext m
  rw [coeff_mul_of_right_const (b := b) (fun q hq ↦ by simp [hq]) (by simp [δ.map_one_eq_zero])]
  simp [sub_eq_iff_eq_add]

/-- Right inverse relation `D * D⁻¹ = 1`. -/
@[simp] theorem D_mul_DInv : D δ * DInv δ = 1 := by simpa using dPow_mul_dPow (δ := δ) 1 (-1)

/-- Left inverse relation `D⁻¹ * D = 1`. -/
@[simp] theorem DInv_mul_D : DInv δ * D δ = 1 := by simpa using dPow_mul_dPow (δ := δ) (-1) 1

/-- Canonical unit `DUnit : (PseudoDiffOp δ)ˣ` with `(DUnit : PseudoDiffOp δ) = D δ`. -/
@[expose] def DUnit (δ : Derivation R F F) : (PseudoDiffOp δ)ˣ where
  val := D δ; inv := DInv δ; val_inv := D_mul_DInv; inv_val := DInv_mul_D

/-- Coercion of `DUnit δ` to `PseudoDiffOp δ`. -/
@[simp] theorem coe_DUnit : ((DUnit δ : (PseudoDiffOp δ)ˣ) : PseudoDiffOp δ) = D δ := rfl

/-- Coercion of `(DUnit δ)⁻¹` to `PseudoDiffOp δ`. -/
@[simp] theorem coe_DUnit_inv : (((DUnit δ)⁻¹ : (PseudoDiffOp δ)ˣ) : PseudoDiffOp δ) = DInv δ :=
  rfl

/-- Generalized Leibniz coefficient formula for `D^n * C δ f`. -/
theorem dPow_mul_C_coeff (n : ℤ) (f : F) (m : ℤ) :
    (dPow δ n * C δ f).coeff m =
      if m ≤ n then intBinom n (n - m).toNat • (δ : F → F)^[(n - m).toNat] f else 0 := by
  rw [dPow, C_apply, monomial_mul_monomial_coeff]; simp only [add_zero, one_mul]

/-- Explicit `(n - k)`-coefficient of `D^n * C δ f`. -/
@[simp] theorem dPow_mul_C_coeff_sub (n : ℤ) (f : F) (k : ℕ) :
    (dPow δ n * C δ f).coeff (n - k) = intBinom n k • (δ : F → F)^[k] f := by
  rw [dPow_mul_C_coeff]; simp

/-- Finite Leibniz expansion of `D^m * C δ f` for `m : ℕ`. -/
theorem dPow_natCast_mul_C (m : ℕ) (f : F) :
    dPow δ m * C δ f = ∑ k ∈ Finset.range (m + 1),
      intBinom m k • (C δ ((δ : F → F)^[k] f) * dPow δ ((m : ℤ) - k)) := by
  ext n; rw [dPow_mul_C_coeff, sum_coeff]
  simp only [smul_coeff, coeff_C_mul, dPow_coeff, mul_ite, mul_one, mul_zero]
  by_cases hn : n ≤ m
  · by_cases hn0 : 0 ≤ n
    · set k₀ : ℕ := ((m : ℤ) - n).toNat
      rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_range.mpr (by omega))
        (fun k _ hne ↦ by simp [show n ≠ (m : ℤ) - k by omega])]
      simp [hn, k₀]
    · have h0 : (∑ k ∈ Finset.range (m + 1),
          intBinom m k • (if n = (m : ℤ) - k then (δ : F → F)^[k] f else 0)) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have := Finset.mem_range.mp hk; simp [show n ≠ (m : ℤ) - k by omega]
      rw [h0, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
      simp [Nat.choose_eq_zero_of_lt (by omega : m < ((m : ℤ) - n).toNat)]
  · have h0 : (∑ k ∈ Finset.range (m + 1),
        intBinom m k • (if n = (m : ℤ) - k then (δ : F → F)^[k] f else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [show n ≠ (m : ℤ) - k by omega]
    rw [h0, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Ore commutator identity `D * C f = C f * D + C (δ f)`. -/
theorem D_mul_C (f : F) : D δ * C δ f = C δ f * D δ + C δ (δ f) := by
  ext m; rw [← dPow_one, add_coeff, dPow_mul_C_coeff, coeff_C_mul, dPow_coeff, C_coeff]
  rcases lt_trichotomy m 1 with hm | rfl | hm
  · by_cases hm0 : m = 0
    · subst hm0; simp
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 - m).toNat = k + 2 := ⟨(1 - m).toNat - 2, by omega⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ 1) h), hk, intBinom_one_left,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_smul]
      simp [show m ≠ 1 by omega, hm0]
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm))]
    simp [show m ≠ 1 by omega, show m ≠ 0 by omega]

/-- Coefficient formula for `D δ * P`. -/
@[simp] theorem coeff_D_mul (P : PseudoDiffOp δ) (n : ℤ) :
    (D δ * P).coeff n = P.coeff (n - 1) + δ (P.coeff n) := by
  obtain ⟨NP, hP⟩ := P.exists_upper
  have hD : ∀ p, 1 < p → (D δ).coeff p = 0 := fun p hp ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hp)
  rw [coeff_mul_eq_sum (D δ) P hD hP n]
  by_cases hn : n ≤ 1 + NP
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (fun _ _ hp1 ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hp1])]
    simp only [D_coeff, ↓reduceIte, one_mul]
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left NP n)) fun q hq hn' ↦ by
        simp only [Finset.mem_Icc, not_and, not_le] at hq hn'
        split_ifs <;> [rw [hP q (by omega), derivation_iterate_zero, smul_zero]; rfl],
      ← Finset.sum_subset (s₁ := ({n - 1, n} : Finset ℤ))
        (fun q hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          simp only [Finset.mem_Icc]; rcases hq with rfl | rfl <;> omega)
        (fun q hq hnq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnq
          simp only [Finset.mem_Icc] at hq
          obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 + q - n).toNat = k + 2 := ⟨(1 + q - n).toNat - 2, by omega⟩
          split_ifs
          · rw [hk, intBinom_one_left, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
              zero_smul]
          · rfl),
      Finset.sum_pair (by omega : n - 1 ≠ n)]
    have h0 : (1 + (n - 1) - n).toNat = 0 := by omega
    have h1 : (1 + n - n).toNat = 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : n ≤ 1 + (n - 1)) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : n ≤ 1 + n) h), h0, h1]
    simp
  · rw [Finset.Icc_eq_empty_of_lt (by omega : 1 < n - NP), Finset.sum_empty,
      hP (n - 1) (by omega), hP n (by omega), map_zero, add_zero]

/-- Coefficient formula for `P * D δ`. -/
@[simp] theorem coeff_mul_D (P : PseudoDiffOp δ) (n : ℤ) :
    (P * D δ).coeff n = P.coeff (n - 1) := by
  rw [coeff_mul_of_right_const (b := 1) (fun q hq ↦ by simp [hq]) (by simp [δ.map_one_eq_zero])]
  simp

/-- Commutator coefficient `(D δ * P - P * D δ).coeff n = δ (P.coeff n)`. -/
theorem coeff_D_mul_sub_mul_D (P : PseudoDiffOp δ) (n : ℤ) :
    (D δ * P - P * D δ).coeff n = δ (P.coeff n) := by
  rw [sub_coeff, coeff_D_mul, coeff_mul_D, add_sub_cancel_left]

/-! ### 3. Adler residue and Adler integral trace -/

/-- Adler residue `adlerResidue P = P.coeff (-1)` extracting the `D⁻¹`-coefficient. -/
@[expose] def adlerResidue (δ : Derivation R F F) : PseudoDiffOp δ →ₗ[R] F where
  toFun P := P.coeff (-1); map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation formula `adlerResidue δ P = P.coeff (-1)`. -/
@[simp, grind =] theorem adlerResidue_apply (P : PseudoDiffOp δ) :
    adlerResidue δ P = P.coeff (-1) := rfl

private lemma sub_neg_one_pow_mul_iterate_mem_range (k : ℕ) (f g : F) :
    f * (δ : F → F)^[k] g - (-1 : ℤ) ^ k • (g * (δ : F → F)^[k] f) ∈
      LinearMap.range δ.toLinearMap := by
  induction k generalizing f g with
  | zero => simp [mul_comm f g]
  | succ k ih =>
    have hleib :
        δ (f * (δ : F → F)^[k] g) = f * (δ : F → F)^[k + 1] g + δ f * (δ : F → F)^[k] g := by
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm ((δ : F → F)^[k] g) (δ f),
        Function.iterate_succ_apply']
    have hid : f * (δ : F → F)^[k + 1] g - (-1 : ℤ) ^ (k + 1) • (g * (δ : F → F)^[k + 1] f) =
        δ (f * (δ : F → F)^[k] g) -
          (δ f * (δ : F → F)^[k] g - (-1 : ℤ) ^ k • (g * (δ : F → F)^[k] (δ f))) := by
      rw [hleib, Function.iterate_succ_apply δ k f, pow_succ, mul_neg_one, neg_smul]; abel
    rw [hid]; exact sub_mem ⟨f * (δ : F → F)^[k] g, rfl⟩ (ih (δ f) g)

/-- **Adler's theorem**: `adlerResidue δ (P * Q - Q * P) ∈ LinearMap.range δ.toLinearMap`. -/
theorem adlerResidue_lie_mem_range (P Q : PseudoDiffOp δ) :
    adlerResidue δ (P * Q - Q * P) ∈ LinearMap.range δ.toLinearMap := by
  rw [adlerResidue_apply, sub_coeff]
  obtain ⟨NP, hP⟩ := P.exists_upper; obtain ⟨NQ, hQ⟩ := Q.exists_upper
  let N := max NP NQ
  have hP' : ∀ p, N < p → P.coeff p = 0 := fun p hp ↦ hP p ((le_max_left NP NQ).trans_lt hp)
  have hQ' : ∀ q, N < q → Q.coeff q = 0 := fun q hq ↦ hQ q ((le_max_right NP NQ).trans_lt hq)
  rw [coeff_mul_eq_sum P Q hP' hQ' (-1), coeff_mul_eq_sum Q P hQ' hP' (-1),
    Finset.sum_comm (s := Finset.Icc (-1 - N) N) (t := Finset.Icc (-1 - N) N)
      (f := fun q p ↦ if (-1 : ℤ) ≤ q + p then
        intBinom q (q + p - -1).toNat •
          (Q.coeff q * (δ : F → F)^[(q + p - -1).toNat] (P.coeff p)) else 0),
    ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun p _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  by_cases hpq : (-1 : ℤ) ≤ p + q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (-1 : ℤ) ≤ q + p) h)]
    set k : ℕ := (p + q - -1).toNat
    rw [show (q + p - -1).toNat = k by omega,
      intBinom_symm_of_add_add_one (by omega : p + q + 1 = (k : ℤ)), mul_smul,
      smul_comm ((-1 : ℤ) ^ k) (intBinom p k), ← smul_sub,
      ← Int.cast_smul_eq_zsmul R (intBinom p k)]
    exact Submodule.smul_mem _ _ (sub_neg_one_pow_mul_iterate_mem_range k (P.coeff p) (Q.coeff q))
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
      ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : (-1 : ℤ) ≤ p + q) hpq), sub_self]
    exact Submodule.zero_mem _

/-- Adler's canonical `R`-linear trace taking values in `F ⧸ LinearMap.range δ.toLinearMap`. -/
@[expose] def adlerQuotientTrace (δ : Derivation R F F) :
    PseudoDiffOp δ →ₗ[R] (F ⧸ LinearMap.range δ.toLinearMap) :=
  (LinearMap.range δ.toLinearMap).mkQ.comp (adlerResidue δ)

/-- Evaluation formula for `adlerQuotientTrace`. -/
@[simp] theorem adlerQuotientTrace_apply (P : PseudoDiffOp δ) :
    adlerQuotientTrace δ P = (LinearMap.range δ.toLinearMap).mkQ (adlerResidue δ P) := rfl

/-- `adlerQuotientTrace` is an associative trace on `PseudoDiffOp δ`. -/
theorem adlerQuotientTrace_mul_comm (P Q : PseudoDiffOp δ) :
    adlerQuotientTrace δ (P * Q) = adlerQuotientTrace δ (Q * P) := by
  apply sub_eq_zero.mp
  rw [← map_sub, adlerQuotientTrace_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact adlerResidue_lie_mem_range P Q

/-- Adler integral trace `P ↦ int (adlerResidue δ P)`. -/
@[expose] def adlerIntegralTrace (δ : Derivation R F F) (int : F →ₗ[R] R) :
    PseudoDiffOp δ →ₗ[R] R :=
  int.comp (adlerResidue δ)

/-- Evaluation formula for `adlerIntegralTrace`. -/
@[simp, grind =] theorem adlerIntegralTrace_apply (int : F →ₗ[R] R) (P : PseudoDiffOp δ) :
    adlerIntegralTrace δ int P = int (adlerResidue δ P) := rfl

/-- `adlerIntegralTrace δ int` is a trace whenever `int` vanishes on `LinearMap.range δ`. -/
theorem adlerIntegralTrace_mul_comm (int : F →ₗ[R] R) (hint : ∀ f : F, int (δ f) = 0)
    (P Q : PseudoDiffOp δ) :
    adlerIntegralTrace δ int (P * Q) = adlerIntegralTrace δ int (Q * P) := by
  apply sub_eq_zero.mp; rw [← map_sub, adlerIntegralTrace_apply]
  obtain ⟨h, hh⟩ := adlerResidue_lie_mem_range P Q; rw [← hh]; exact hint h

/-- Non-commutativity witness `D δ * C δ f ≠ C δ f * D δ` when `δ f ≠ 0`. -/
theorem D_mul_C_ne_C_mul_D {f : F} (hf : δ f ≠ 0) : D δ * C δ f ≠ C δ f * D δ := fun h ↦ hf <| by
  have h1 := congrArg (fun P : PseudoDiffOp δ ↦ P.coeff 0) h
  rw [D_mul_C, add_coeff, coeff_C_mul, D_coeff, C_coeff] at h1
  simpa only [zero_ne_one, ↓reduceIte, mul_zero, zero_add] using h1

/-- Normalization `adlerResidue δ (C δ f * DInv δ) = f`. -/
theorem adlerResidue_C_mul_DInv (f : F) : adlerResidue δ (C δ f * DInv δ) = f := by
  simp only [adlerResidue_apply, coeff_C_mul, DInv_coeff, ↓reduceIte, mul_one]

end RingStructure

/-! ### 4. Lie commutator elimination and uniqueness of Adler's trace -/

section CommutatorElimination

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F] {δ : Derivation R F F}

/-- `intBinom n 1 = n` for every `n : ℤ`. -/
@[simp, grind =] theorem intBinom_one_right (n : ℤ) : intBinom n 1 = n := by
  simpa using factorial_mul_intBinom n 1

/-- Right multiplication by `C δ x` when `δ x = 1`: `(Q * C δ x).coeff m = Q.coeff m * x +
(m + 1) • Q.coeff (m + 1)`. -/
theorem coeff_mul_C_of_deriv_eq_one {x : F} (hx : δ x = 1) (Q : PseudoDiffOp δ) (m : ℤ) :
    (Q * C δ x).coeff m = Q.coeff m * x + (m + 1) • Q.coeff (m + 1) := by
  obtain ⟨NQ, hQ⟩ := Q.exists_upper
  let N : ℤ := max NQ (m + 1)
  have hQ' : ∀ p, N < p → Q.coeff p = 0 := fun p hp ↦
    hQ p ((le_max_left NQ (m + 1)).trans_lt hp)
  have hC : ∀ q, (0 : ℤ) < q → (C δ x).coeff q = 0 := fun q hq ↦ by simp [ne_of_gt hq]
  have hmN : m ≤ N := by omega
  have hm1N : m + 1 ≤ N := le_max_right NQ (m + 1)
  have h0Icc : (0 : ℤ) ∈ Finset.Icc (m - N) 0 := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [coeff_mul_eq_sum Q (C δ x) hQ' hC m, sub_zero]
  have hsumq : ∀ p ∈ Finset.Icc m N,
      (∑ q ∈ Finset.Icc (m - N) 0,
        if m ≤ p + q then intBinom p (p + q - m).toNat •
          (Q.coeff p * (δ : F → F)^[(p + q - m).toNat] ((C δ x).coeff q)) else 0) =
      if m ≤ p then intBinom p (p - m).toNat •
        (Q.coeff p * (δ : F → F)^[(p - m).toNat] x) else 0 := fun p _ ↦ by
    rw [Finset.sum_eq_single_of_mem 0 h0Icc (fun q _ hq0 ↦ by simp [hq0])]; simp
  rw [Finset.sum_congr rfl hsumq]
  have hsub : ({m, m + 1} : Finset ℤ) ⊆ Finset.Icc m N := fun p hp ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_Icc]; rcases hp with rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub (fun p hp hnp ↦ by
    simp only [Finset.mem_Icc] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (p - m).toNat = k + 2 := ⟨(p - m).toNat - 2, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp.1 h), hk, Function.iterate_add_apply,
      Function.iterate_succ_apply', Function.iterate_one, hx, δ.map_one_eq_zero,
      derivation_iterate_zero, mul_zero, smul_zero])]
  rw [Finset.sum_pair (by omega : m ≠ m + 1)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m ≤ m + 1) h),
    sub_self, Int.toNat_zero, intBinom_zero_right, one_zsmul, Function.iterate_zero_apply,
    show (m + 1 - m).toNat = 1 by omega, Function.iterate_one, hx, mul_one, intBinom_one_right]

/-- Commutator with a coordinate `x` satisfying `δ x = 1`:
`(Q * C δ x - C δ x * Q).coeff m = (m + 1) • Q.coeff (m + 1)`. -/
theorem coeff_mul_C_sub_C_mul_of_deriv_eq_one {x : F} (hx : δ x = 1) (Q : PseudoDiffOp δ)
    (m : ℤ) : (Q * C δ x - C δ x * Q).coeff m = (m + 1) • Q.coeff (m + 1) := by
  rw [sub_coeff, coeff_mul_C_of_deriv_eq_one hx, coeff_C_mul, mul_comm x (Q.coeff m),
    add_sub_cancel_left]

private def zIntUnit (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (k : ℤ) (hk : k ≠ 0) : Rˣ :=
  let u := (hinv k.natAbs (Int.natAbs_pos.mpr hk)).unit
  if 0 ≤ k then u else -u

private lemma zIntUnit_coe (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) (k : ℤ) (hk : k ≠ 0) :
    ((zIntUnit hinv k hk : Rˣ) : R) = (k : R) := by
  dsimp only [zIntUnit]
  split_ifs with h0
  · rw [IsUnit.unit_spec, ← Int.cast_natCast (R := R), Int.natAbs_of_nonneg h0]
  · rw [Units.val_neg, IsUnit.unit_spec, ← Int.cast_natCast (R := R),
      Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0), Int.cast_neg, neg_neg]

/-- Commutator elimination off the `-1`-mode: if every positive natural number is a unit in `R`
and `δ x = 1`, then every `P : PseudoDiffOp δ` satisfies
`P - monomial δ (-1) (adlerResidue δ P) = Q * C δ x - C δ x * Q` for some `Q`. -/
theorem sub_monomial_adlerResidue_eq_lie (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F}
    (hx : δ x = 1) (P : PseudoDiffOp δ) :
    ∃ Q : PseudoDiffOp δ, P - monomial δ (-1) (adlerResidue δ P) = Q * C δ x - C δ x * Q := by
  classical
  obtain ⟨NP, hP⟩ := P.exists_upper
  let Q : PseudoDiffOp δ :=
    { coeff := fun m ↦ if hm : m = 0 then 0 else ((zIntUnit hinv m hm)⁻¹ : Rˣ) • P.coeff (m - 1)
      exists_upper := ⟨max NP 0 + 1, fun m hm ↦ by
        have hm0 : m ≠ 0 := by omega
        have hm1 : NP < m - 1 := by omega
        split_ifs with h0
        · exact absurd h0 hm0
        · rw [hP (m - 1) hm1, smul_zero]⟩ }
  refine ⟨Q, ?_⟩
  ext m
  rw [coeff_mul_C_sub_C_mul_of_deriv_eq_one hx, sub_coeff, monomial_coeff, adlerResidue_apply]
  by_cases hm : m = -1
  · subst hm; simp [Q]
  · have hm1 : m + 1 ≠ 0 := by omega
    have hQcoeff : Q.coeff (m + 1) = ((zIntUnit hinv (m + 1) hm1)⁻¹ : Rˣ) • P.coeff m := by
      dsimp only [Q]; split_ifs with h0
      · exact absurd h0 hm1
      · rw [add_sub_cancel_right]
    rw [hQcoeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), sub_zero,
      ← Int.cast_smul_eq_zsmul R (m + 1), ← zIntUnit_coe hinv (m + 1) hm1,
      ← Units.smul_def, smul_smul, mul_inv_cancel, one_smul]

/-- Commutator presentation of `monomial δ (-1) (δ g)` via `D` and `C δ g * DInv δ`. -/
theorem monomial_neg_one_deriv (g : F) :
    D δ * (C δ g * DInv δ) - (C δ g * DInv δ) * D δ = monomial δ (-1) (δ g) := by
  rw [← mul_assoc (D δ), D_mul_C, add_mul, mul_assoc (C δ g) (D δ), D_mul_DInv, mul_one,
    mul_assoc (C δ g) (DInv δ), DInv_mul_D, mul_one, add_sub_cancel_left,
    monomial_eq_C_mul_dPow, dPow_neg_one]

/-- Surjectivity of `adlerQuotientTrace δ`. -/
theorem adlerQuotientTrace_surjective : Function.Surjective (adlerQuotientTrace δ) := fun q ↦ by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  exact ⟨monomial δ (-1) f, by simp [adlerQuotientTrace_apply]⟩

/-- The `R`-submodule of `R`-linear Lie traces on `PseudoDiffOp δ`. -/
@[expose] def lieTraceSubmodule (δ : Derivation R F F) :
    Submodule R (PseudoDiffOp δ →ₗ[R] R) where
  carrier := {T | ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P)}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ P Q := by simp [h₁ P Q, h₂ P Q]
  smul_mem' r _ h P Q := by simp [h P Q]

/-- Definitional unfolding of `lieTraceSubmodule`. -/
theorem lieTraceSubmodule_def (δ : Derivation R F F) :
    (lieTraceSubmodule δ : Set (PseudoDiffOp δ →ₗ[R] R)) =
      {T | ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P)} := rfl

/-- Membership characterization for `lieTraceSubmodule δ`. -/
@[simp, grind =] theorem mem_lieTraceSubmodule_iff {T : PseudoDiffOp δ →ₗ[R] R} :
    T ∈ lieTraceSubmodule δ ↔ ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P) := Iff.rfl

/-- **Adler's uniqueness theorem (quotient form)**: if every positive natural number is a unit in
`R` and there exists `x : F` with `δ x = 1`, then every `R`-linear Lie trace `T` on `PseudoDiffOp δ`
factors uniquely through `adlerQuotientTrace δ`. -/
theorem lieTrace_eq_comp_adlerQuotientTrace (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F}
    (hx : δ x = 1) {T : PseudoDiffOp δ →ₗ[R] R}
    (hT : ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P)) :
    ∃! φ : (F ⧸ LinearMap.range δ.toLinearMap) →ₗ[R] R, T = φ.comp (adlerQuotientTrace δ) := by
  have hT_lie : ∀ P Q : PseudoDiffOp δ, T (P * Q - Q * P) = 0 := fun P Q ↦ by
    rw [map_sub, hT P Q, sub_self]
  let φ₀ : F →ₗ[R] R :=
    { toFun := fun f ↦ T (monomial δ (-1) f)
      map_add' := fun f g ↦ by rw [monomial_add, map_add]
      map_smul' := fun r f ↦ by
        have hsmul : monomial δ (-1) (r • f) = r • monomial δ (-1) f := by ext; simp
        rw [hsmul, map_smul, RingHom.id_apply] }
  have hker : LinearMap.range δ.toLinearMap ≤ LinearMap.ker φ₀ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    change T (monomial δ (-1) (δ g)) = 0
    rw [← monomial_neg_one_deriv]
    exact hT_lie (D δ) (C δ g * DInv δ)
  let φ : (F ⧸ LinearMap.range δ.toLinearMap) →ₗ[R] R :=
    (LinearMap.range δ.toLinearMap).liftQ φ₀ hker
  refine ⟨φ, LinearMap.ext fun P ↦ ?_, fun ψ hψ ↦ ?_⟩
  · obtain ⟨Q, hQ⟩ := sub_monomial_adlerResidue_eq_lie hinv hx P
    have hsub0 : T (P - monomial δ (-1) (adlerResidue δ P)) = 0 := hQ ▸ hT_lie Q (C δ x)
    rw [map_sub, sub_eq_zero] at hsub0
    rw [LinearMap.comp_apply, adlerQuotientTrace_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply]
    exact hsub0
  · refine LinearMap.ext fun q ↦ ?_
    obtain ⟨P, rfl⟩ := adlerQuotientTrace_surjective q
    have h1 := LinearMap.congr_fun hψ P
    have h2 : T P = φ (adlerQuotientTrace δ P) := by
      obtain ⟨Q, hQ⟩ := sub_monomial_adlerResidue_eq_lie hinv hx P
      have hsub0 : T (P - monomial δ (-1) (adlerResidue δ P)) = 0 := hQ ▸ hT_lie Q (C δ x)
      rw [map_sub, sub_eq_zero] at hsub0
      exact hsub0
    exact h1.symm.trans h2

/-- Canonical `R`-linear equivalence between Lie traces on `PseudoDiffOp δ` and
`(F ⧸ LinearMap.range δ.toLinearMap) →ₗ[R] R`, assuming positive naturals are units in `R` and
`\exists x : F, δ x = 1`. -/
def lieTraceEquivQuotDual (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F} (hx : δ x = 1) :
    lieTraceSubmodule δ ≃ₗ[R] ((F ⧸ LinearMap.range δ.toLinearMap) →ₗ[R] R) where
  toFun T := Classical.choose (lieTrace_eq_comp_adlerQuotientTrace hinv hx T.property).exists
  invFun φ := ⟨φ.comp (adlerQuotientTrace δ), fun P Q ↦ by
    simp only [LinearMap.comp_apply, adlerQuotientTrace_mul_comm]⟩
  left_inv T := Subtype.ext
    (Classical.choose_spec (lieTrace_eq_comp_adlerQuotientTrace hinv hx T.property).exists).symm
  right_inv φ := by
    have hu := lieTrace_eq_comp_adlerQuotientTrace hinv hx
      (fun P Q ↦ by simp only [LinearMap.comp_apply, adlerQuotientTrace_mul_comm] :
        ∀ P Q, (φ.comp (adlerQuotientTrace δ)) (P * Q) =
          (φ.comp (adlerQuotientTrace δ)) (Q * P))
    exact hu.unique (Classical.choose_spec hu.exists) rfl
  map_add' T₁ T₂ := by
    have hu := lieTrace_eq_comp_adlerQuotientTrace hinv hx (T₁ + T₂).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext P
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_adlerQuotientTrace hinv hx T₁.property).exists) P
    have h2 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_adlerQuotientTrace hinv hx T₂.property).exists) P
    simp [h1, h2]
  map_smul' r T := by
    have hu := lieTrace_eq_comp_adlerQuotientTrace hinv hx (r • T).property
    refine hu.unique (Classical.choose_spec hu.exists) ?_
    ext P
    have h1 := LinearMap.congr_fun
      (Classical.choose_spec (lieTrace_eq_comp_adlerQuotientTrace hinv hx T.property).exists) P
    simp [h1]

@[simp] theorem lieTraceEquivQuotDual_symm_apply (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F} (hx : δ x = 1) (φ : (F ⧸ LinearMap.range δ.toLinearMap) →ₗ[R] R) :
    ((lieTraceEquivQuotDual hinv hx).symm φ : PseudoDiffOp δ →ₗ[R] R) =
      φ.comp (adlerQuotientTrace δ) := by
  dsimp only [lieTraceEquivQuotDual]; rfl

theorem lieTraceEquivQuotDual_apply_comp (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R)) {x : F}
    (hx : δ x = 1) (T : lieTraceSubmodule δ) :
    (lieTraceEquivQuotDual hinv hx T).comp (adlerQuotientTrace δ) = (T : PseudoDiffOp δ →ₗ[R] R) :=
  (Classical.choose_spec (lieTrace_eq_comp_adlerQuotientTrace hinv hx T.property).exists).symm

/-- Integral-trace uniqueness over a commutative ring `R`: if `int : F →ₗ[R] R` takes value `1`
at some `e₀ : F` and `LinearMap.ker int ≤ LinearMap.range δ.toLinearMap`, then every `R`-linear
Lie trace on `PseudoDiffOp δ` is a scalar multiple of `adlerIntegralTrace δ int`. -/
theorem eq_smul_adlerIntegralTrace_of_ker_le_range (hinv : ∀ n : ℕ, 0 < n → IsUnit (n : R))
    {x : F} (hx : δ x = 1) (int : F →ₗ[R] R) {e₀ : F} (he₀ : int e₀ = 1)
    (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap) {T : PseudoDiffOp δ →ₗ[R] R}
    (hT : ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P)) :
    ∃ c : R, T = c • adlerIntegralTrace δ int := by
  refine ⟨T (monomial δ (-1) e₀), LinearMap.ext fun P ↦ ?_⟩
  obtain ⟨φ, hφ, _⟩ := lieTrace_eq_comp_adlerQuotientTrace hinv hx hT
  have hP := LinearMap.congr_fun hφ P
  have hm : adlerQuotientTrace δ (monomial δ (-1) (adlerResidue δ P)) = adlerQuotientTrace δ P := by
    simp [adlerQuotientTrace_apply]
  have hf_ker : adlerResidue δ P - int (adlerResidue δ P) • e₀ ∈ LinearMap.ker int := by
    simp [LinearMap.mem_ker, he₀]
  obtain ⟨g, hg⟩ := hker hf_ker
  change δ g = adlerResidue δ P - int (adlerResidue δ P) • e₀ at hg
  have hdiff0 : T (monomial δ (-1) (adlerResidue δ P - int (adlerResidue δ P) • e₀)) = 0 := by
    rw [← hg, ← monomial_neg_one_deriv, map_sub, hT (D δ) (C δ g * DInv δ), sub_self]
  have hlin : monomial δ (-1) (adlerResidue δ P - int (adlerResidue δ P) • e₀) =
      monomial δ (-1) (adlerResidue δ P) - int (adlerResidue δ P) • monomial δ (-1) e₀ := by
    ext; simp only [monomial_coeff, sub_coeff, smul_coeff]; split_ifs <;> simp
  rw [hlin, map_sub, map_smul, sub_eq_zero] at hdiff0
  have hres : T P = T (monomial δ (-1) (adlerResidue δ P)) := by
    rw [hP, LinearMap.comp_apply, ← hm, ← LinearMap.comp_apply, ← hφ]
  rw [hres, hdiff0, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm,
    adlerIntegralTrace_apply]

end CommutatorElimination

/-- Integral-trace uniqueness over a characteristic-`0` field `K`: if `δ x = 1`, `int ≠ 0`, and
`LinearMap.ker int ≤ LinearMap.range δ.toLinearMap`, then every `K`-linear Lie trace on
`PseudoDiffOp δ` is a `K`-scalar multiple of `adlerIntegralTrace δ int`. -/
theorem eq_smul_adlerIntegralTrace_of_field {K F : Type*} [Field K] [CharZero K] [CommRing F]
    [Algebra K F] {δ : Derivation K F F} {x : F} (hx : δ x = 1) (int : F →ₗ[K] K)
    (hint : int ≠ 0) (hker : LinearMap.ker int ≤ LinearMap.range δ.toLinearMap)
    {T : PseudoDiffOp δ →ₗ[K] K} (hT : ∀ P Q : PseudoDiffOp δ, T (P * Q) = T (Q * P)) :
    ∃ c : K, T = c • adlerIntegralTrace δ int := by
  have hinv : ∀ n : ℕ, 0 < n → IsUnit (n : K) := fun n hn ↦
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  have hex : ∃ f₀ : F, int f₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hint (LinearMap.ext h)
  obtain ⟨f₀, hf₀⟩ := hex
  exact eq_smul_adlerIntegralTrace_of_ker_le_range hinv hx int
    (e₀ := (int f₀)⁻¹ • f₀) (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]) hker hT

end PseudoDiffOp
