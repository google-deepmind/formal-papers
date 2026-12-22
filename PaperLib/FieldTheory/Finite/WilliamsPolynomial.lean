module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Williams's Cubic Polynomial Sequence and Characteristic-2 Cubic Factorization

This module develops Williams's recursively defined polynomial sequence $p_k(X)$ and associated
exponent sequence $m_k = (2^k - (-1)^k) / 3$ (K. S. Williams, *Note on cubics over
$\mathrm{GF}(2^n)$ and $\mathrm{GF}(3^n)$*, J. Number Theory 7 (1975), 361–365), together with the
explicit factorization of depressed cubics $X^3 + X + a$ over the algebraic closure of a field of
characteristic $2$:

1. **Williams's polynomial sequence (`Polynomial.williamsPoly`)**:
   the recursive sequence $p_0(X) = 0$, $p_1(X) = p_2(X) = X$, and
   $p_{k+3}(X) = p_{k+2}(X) + X^{2^k} p_{k+1}(X)$ over an arbitrary semiring $R$, commuting with
   coefficient ring homomorphisms (`Polynomial.map_williamsPoly`).
2. **Williams's exponent sequence (`Polynomial.williamsExp`) and evaluation identity**:
   the sequence $m_0 = 0$, $m_1 = 1$, $m_{k+2} = 2^k + m_k$, satisfying $m_k + m_{k+1} = 2^k$,
   $3 m_k + (-1)^k = 2^k$, oddness for $k \ge 1$, and Williams's characteristic-$2$ identity
   $t^{(m_k + 1)/2} p_k(t + t^{-1}) = (t + 1)(t^{m_k} + 1)$
   (`Polynomial.williamsPoly_eval_add_inv`).
3. **Characteristic-$2$ cubic splitting over `AlgebraicClosure K`
   (`FiniteField.exists_cubic_split_algClosure`)**:
   for any nonzero $a \in K$ with $\mathrm{char}(K) = 2$, choosing $t, y, \omega \in \overline{K}$
   with $t + t^{-1} = a$, $y^3 = t$, and $\omega^2 + \omega + 1 = 0$ yields pairwise distinct roots
   $r_j = \omega^j y + (\omega^j y)^{-1}$ ($j = 0, 1, 2$) such that
   $X^3 + X + a = (X - r_0)(X - r_1)(X - r_2)$ in $\overline{K}[X]$.

## Main declarations

* `Polynomial.williamsPoly`, `Polynomial.williamsPoly_def`, `Polynomial.williamsPoly_zero`,
  `Polynomial.williamsPoly_one`, `Polynomial.williamsPoly_two`,
  `Polynomial.williamsPoly_add_three`, `Polynomial.williamsPoly_three`,
  `Polynomial.map_williamsPoly`
* `Polynomial.williamsExp`, `Polynomial.williamsExp_def`, `Polynomial.williamsExp_zero`,
  `Polynomial.williamsExp_one`, `Polynomial.williamsExp_two`, `Polynomial.williamsExp_add_two`,
  `Polynomial.williamsExp_add_adjacent`, `Polynomial.three_mul_williamsExp_add_neg_one_pow`,
  `Polynomial.three_mul_williamsExp_eq`, `Polynomial.odd_williamsExp`,
  `Polynomial.williamsPoly_eval_add_inv`
* `FiniteField.add_inv_eq_add_inv_iff`, `FiniteField.charTwo_sq_ne_one`,
  `FiniteField.exists_cubic_split_algClosure`

## References

* Kirpa Garg, Sartaj Ul Hasan, Pantelimon Stanica, *The differential properties of certain
  permutation polynomials over finite fields*, arXiv:2310.20205 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Polynomial

section WilliamsSequence

/-- Williams's recursively defined polynomial sequence $p_k(X)$:
$p_0(X) = 0$, $p_1(X) = p_2(X) = X$, and $p_{k+3}(X) = p_{k+2}(X) + X^{2^k} p_{k+1}(X)$. -/
noncomputable def williamsPoly {R : Type*} [Semiring R] : ℕ → R[X]
  | 0 => 0
  | 1 => X
  | 2 => X
  | k + 3 => williamsPoly (k + 2) + X ^ (2 ^ k) * williamsPoly (k + 1)

/-- Unfolding equation for `Polynomial.williamsPoly`. -/
theorem williamsPoly_def {R : Type*} [Semiring R] (k : ℕ) :
    williamsPoly (R := R) k =
      match k with
      | 0 => 0
      | 1 => X
      | 2 => X
      | k + 3 => williamsPoly (k + 2) + X ^ (2 ^ k) * williamsPoly (k + 1) := by
  rcases k with _ | _ | _ | k <;> rfl

@[simp, grind =]
theorem williamsPoly_zero {R : Type*} [Semiring R] : williamsPoly (R := R) 0 = 0 := by
  rfl

@[simp, grind =]
theorem williamsPoly_one {R : Type*} [Semiring R] : williamsPoly (R := R) 1 = X := by
  rfl

@[simp, grind =]
theorem williamsPoly_two {R : Type*} [Semiring R] : williamsPoly (R := R) 2 = X := by
  rfl

@[simp, grind =]
theorem williamsPoly_add_three {R : Type*} [Semiring R] (k : ℕ) :
    williamsPoly (R := R) (k + 3) =
      williamsPoly (k + 2) + X ^ (2 ^ k) * williamsPoly (k + 1) := by
  rfl

/-- Explicit value $p_3(X) = X + X^2$. -/
theorem williamsPoly_three {R : Type*} [Semiring R] :
    williamsPoly (R := R) 3 = X + X ^ 2 := by
  rw [williamsPoly_add_three, williamsPoly_two, williamsPoly_one, pow_zero, pow_one, sq]

/-- Williams's polynomial sequence commutes with polynomial coefficient ring homomorphisms. -/
@[simp]
theorem map_williamsPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (k : ℕ) :
    (williamsPoly k).map f = williamsPoly k := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp
    · rw [williamsPoly_add_three, williamsPoly_add_three, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        ih (k + 2) (by omega), ih (k + 1) (by omega)]

/-- Explicit exponent $m_k = (2^k - (-1)^k) / 3$ in Williams's parameterization
$t^{(m_k + 1)/2} p_k(t + t^{-1}) = (t + 1)(t^{m_k} + 1)$ over fields of characteristic $2$. -/
def williamsExp : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 ^ k + williamsExp k

/-- Unfolding equation for `Polynomial.williamsExp`. -/
theorem williamsExp_def (k : ℕ) :
    williamsExp k =
      match k with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 ^ k + williamsExp k := by
  rcases k with _ | _ | k <;> rfl

@[simp]
theorem williamsExp_zero : williamsExp 0 = 0 := by
  rfl

@[simp]
theorem williamsExp_one : williamsExp 1 = 1 := by
  rfl

/-- Base value $m_2 = 1$ of Williams's exponent sequence. -/
theorem williamsExp_two : williamsExp 2 = 1 := by
  rfl

/-- Even/odd step recurrence $m_{k+2} = 2^k + m_k$ for `Polynomial.williamsExp`. -/
theorem williamsExp_add_two (k : ℕ) : williamsExp (k + 2) = 2 ^ k + williamsExp k := by
  rfl

/-- Adjacent Williams exponents satisfy $m_k + m_{k+1} = 2^k$ for all $k \ge 1$. -/
theorem williamsExp_add_adjacent (k : ℕ) (hk : 1 ≤ k) :
    williamsExp k + williamsExp (k + 1) = 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · decide
    · have ih' : williamsExp (k + 1) + williamsExp (k + 2) = 2 ^ (k + 1) := ih (by omega)
      have hrec : williamsExp (k + 3) = 2 ^ (k + 1) + williamsExp (k + 1) := rfl
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      change williamsExp (k + 2) + williamsExp (k + 3) = 2 ^ (k + 2)
      omega

/-- Integer identity $3 m_k + (-1)^k = 2^k$ for all $k \in \mathbb{N}$. -/
theorem three_mul_williamsExp_add_neg_one_pow (k : ℕ) :
    (3 : ℤ) * (williamsExp k : ℤ) + (-1 : ℤ) ^ k = (2 : ℤ) ^ k := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | k
    · norm_num [williamsExp]
    · norm_num [williamsExp]
    · have ihk := ih k (by omega)
      change (3 : ℤ) * ((2 ^ k + williamsExp k : ℕ) : ℤ) + (-1 : ℤ) ^ (k + 2) =
        (2 : ℤ) ^ (k + 2)
      push_cast
      have hpow : (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k := by ring
      rw [hpow]
      linarith [ihk, show (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k by ring]

/-- Parity-split closed form for `Polynomial.williamsExp`:
$3 m_n + 1 = 2^n$ when $n$ is even, and $3 m_n = 2^n + 1$ when $n$ is odd. -/
theorem three_mul_williamsExp_eq (n : ℕ) :
    (Even n → 3 * williamsExp n + 1 = 2 ^ n) ∧
    (Odd n → 3 * williamsExp n = 2 ^ n + 1) := by
  have h := three_mul_williamsExp_add_neg_one_pow n
  constructor
  · intro hn
    have hpow : (-1 : ℤ) ^ n = 1 := hn.neg_one_pow
    rw [hpow] at h
    zify
    linarith
  · intro hn
    have hpow : (-1 : ℤ) ^ n = -1 := hn.neg_one_pow
    rw [hpow] at h
    zify
    linarith

/-- Every Williams exponent $m_k$ with $k \ge 1$ is odd. -/
theorem odd_williamsExp {k : ℕ} (hk : 1 ≤ k) : Odd (williamsExp k) := by
  have h := three_mul_williamsExp_add_neg_one_pow k
  rcases Nat.even_or_odd (williamsExp k) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2k : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
      rcases k with _ | k
      · omega
      · simp [pow_succ, mul_comm]
    have heven : Even ((-1 : ℤ) ^ k) := by
      refine ⟨(2 : ℤ) ^ (k - 1) - 3 * (r : ℤ), ?_⟩
      have h' : (3 : ℤ) * ((r + r : ℕ) : ℤ) + (-1 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
        simpa [hr, h2k] using h
      push_cast at h'
      linarith
    have hodd : Odd ((-1 : ℤ) ^ k) := by
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj, two_mul]
    exact absurd heven (Int.not_even_iff_odd.mpr hodd)
  · exact ⟨r, hr⟩

private lemma williamsShift_sub_prev {k : ℕ} (hk : 1 ≤ k) :
    (williamsExp (k + 1) + 1) / 2 - (williamsExp k + 1) / 2 =
      if k = 1 then 0 else williamsExp (k - 1) := by
  rcases k with _ | _ | k
  · omega
  · decide
  · have h2 := odd_williamsExp (by omega : 1 ≤ k + 2)
    have h3 := odd_williamsExp (by omega : 1 ≤ k + 3)
    have hrec : williamsExp (k + 3) = 2 ^ (k + 1) + williamsExp (k + 1) := rfl
    have hadj : williamsExp (k + 1) + williamsExp (k + 2) = 2 ^ (k + 1) :=
      williamsExp_add_adjacent (k + 1) (by omega)
    rcases h2 with ⟨r2, hr2⟩
    rcases h3 with ⟨r3, hr3⟩
    have hne : k + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), show k + 2 - 1 = k + 1 by omega]
    have hhalf2 : (williamsExp (k + 2) + 1) / 2 = r2 + 1 := by omega
    have hhalf3 : (williamsExp (k + 3) + 1) / 2 = r3 + 1 := by omega
    rw [hhalf2, hhalf3]
    omega

/-- Williams's characteristic-$2$ evaluation identity: for any nonzero $t$ in a field $L$ of
characteristic $2$ and every $k \ge 1$,
$t^{(m_k + 1)/2} p_k(t + t^{-1}) = (t + 1)(t^{m_k} + 1)$. -/
theorem williamsPoly_eval_add_inv {L : Type*} [Field L] [CharP L 2]
    {t : L} (ht : t ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    t ^ ((williamsExp k + 1) / 2) * (williamsPoly k).eval (t + t⁻¹) =
      (t + 1) * (t ^ williamsExp k + 1) := by
  revert hk
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | k
    · omega
    · rw [williamsExp_one, williamsPoly_one, eval_X, show (1 + 1) / 2 = 1 by decide, pow_one,
        mul_add, mul_inv_cancel₀ ht]
      linear_combination -t * (CharTwo.two_eq_zero : (2 : L) = 0)
    · rw [williamsExp_two, williamsPoly_two, eval_X, show (1 + 1) / 2 = 1 by decide, pow_one,
        mul_add, mul_inv_cancel₀ ht]
      linear_combination -t * (CharTwo.two_eq_zero : (2 : L) = 0)
    · have ih2 := ih (k + 2) (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      have : ExpChar L 2 := ExpChar.prime Nat.prime_two
      have hstep : (williamsPoly (k + 3)).eval (t + t⁻¹) =
          (williamsPoly (k + 2)).eval (t + t⁻¹) +
            (t ^ (2 ^ k) + (t ^ (2 ^ k))⁻¹) * (williamsPoly (k + 1)).eval (t + t⁻¹) := by
        rw [williamsPoly_add_three, eval_add, eval_mul, eval_pow, eval_X,
          add_pow_expChar_pow, inv_pow]
      have hpow_add : t ^ (2 ^ k) + (t ^ (2 ^ k))⁻¹ =
          (t ^ (2 ^ k))⁻¹ * (t ^ (2 ^ (k + 1)) + 1) := by
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        rw [h2, pow_add]
        field_simp [pow_ne_zero (2 ^ k) ht]
      have hs3 : (williamsExp (k + 3) + 1) / 2 =
          (williamsExp (k + 2) + 1) / 2 + williamsExp (k + 1) := by
        have hs := williamsShift_sub_prev (by omega : 1 ≤ k + 2)
        have hne : k + 2 ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), show k + 2 - 1 = k + 1 by omega] at hs
        have ho2 := odd_williamsExp (by omega : 1 ≤ k + 2)
        have ho3 := odd_williamsExp (by omega : 1 ≤ k + 3)
        rcases ho2 with ⟨r2, hr2⟩
        rcases ho3 with ⟨r3, hr3⟩
        have hadj : williamsExp (k + 1) + williamsExp (k + 2) = 2 ^ (k + 1) :=
          williamsExp_add_adjacent (k + 1) (by omega)
        have hrec : williamsExp (k + 3) = 2 ^ (k + 1) + williamsExp (k + 1) := rfl
        omega
      have hs_k1 : (williamsExp (k + 3) + 1) / 2 =
          (williamsExp (k + 1) + 1) / 2 + 2 ^ k := by
        have ho1 := odd_williamsExp (by omega : 1 ≤ k + 1)
        have ho3 := odd_williamsExp (by omega : 1 ≤ k + 3)
        rcases ho1 with ⟨r1, hr1⟩
        rcases ho3 with ⟨r3, hr3⟩
        have hrec : williamsExp (k + 3) = 2 ^ (k + 1) + williamsExp (k + 1) := rfl
        have hexp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [hstep, mul_add]
      have term1 : t ^ ((williamsExp (k + 3) + 1) / 2) * (williamsPoly (k + 2)).eval (t + t⁻¹) =
          (t + 1) * (t ^ williamsExp (k + 1) * (t ^ williamsExp (k + 2) + 1)) := by
        rw [hs3, pow_add]
        calc
          t ^ ((williamsExp (k + 2) + 1) / 2) * t ^ williamsExp (k + 1) *
              (williamsPoly (k + 2)).eval (t + t⁻¹)
            = t ^ williamsExp (k + 1) *
                (t ^ ((williamsExp (k + 2) + 1) / 2) *
                  (williamsPoly (k + 2)).eval (t + t⁻¹)) := by ring
          _ = t ^ williamsExp (k + 1) * ((t + 1) * (t ^ williamsExp (k + 2) + 1)) := by rw [ih2]
          _ = (t + 1) * (t ^ williamsExp (k + 1) * (t ^ williamsExp (k + 2) + 1)) := by ring
      have term2 : t ^ ((williamsExp (k + 3) + 1) / 2) *
            ((t ^ (2 ^ k) + (t ^ (2 ^ k))⁻¹) * (williamsPoly (k + 1)).eval (t + t⁻¹)) =
          (t + 1) * ((t ^ (2 ^ (k + 1)) + 1) * (t ^ williamsExp (k + 1) + 1)) := by
        rw [hpow_add, hs_k1, pow_add]
        have hinv : t ^ (2 ^ k) * (t ^ (2 ^ k))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero (2 ^ k) ht)
        calc
          (t ^ ((williamsExp (k + 1) + 1) / 2) * t ^ (2 ^ k)) *
              (((t ^ (2 ^ k))⁻¹ * (t ^ (2 ^ (k + 1)) + 1)) *
                (williamsPoly (k + 1)).eval (t + t⁻¹))
            = (t ^ (2 ^ k) * (t ^ (2 ^ k))⁻¹) * (t ^ (2 ^ (k + 1)) + 1) *
                (t ^ ((williamsExp (k + 1) + 1) / 2) *
                  (williamsPoly (k + 1)).eval (t + t⁻¹)) := by ring
          _ = 1 * (t ^ (2 ^ (k + 1)) + 1) * ((t + 1) * (t ^ williamsExp (k + 1) + 1)) := by
              rw [hinv, ih1]
          _ = (t + 1) * ((t ^ (2 ^ (k + 1)) + 1) * (t ^ williamsExp (k + 1) + 1)) := by ring
      rw [term1, term2, ← mul_add]
      congr 1
      have hadj : williamsExp (k + 1) + williamsExp (k + 2) = 2 ^ (k + 1) :=
        williamsExp_add_adjacent (k + 1) (by omega)
      have hsum_exp : williamsExp (k + 1) + 2 ^ (k + 1) = williamsExp (k + 3) := by
        change williamsExp (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1) + williamsExp (k + 1)
        omega
      have hpow1 : t ^ williamsExp (k + 1) * t ^ williamsExp (k + 2) = t ^ (2 ^ (k + 1)) := by
        rw [← pow_add, hadj]
      have hpow2 : t ^ (2 ^ (k + 1)) * t ^ williamsExp (k + 1) = t ^ williamsExp (k + 3) := by
        rw [← pow_add, add_comm, hsum_exp]
      linear_combination hpow1 + hpow2 +
        (t ^ (2 ^ (k + 1)) + t ^ williamsExp (k + 1)) * (CharTwo.two_eq_zero : (2 : L) = 0)

end WilliamsSequence

end Polynomial

namespace FiniteField

open Polynomial

section CubicSplitting

private lemma add_inv_cube_eq {L : Type*} [Field L] [CharP L 2] {y : L} (hy : y ≠ 0) :
    (y + y⁻¹) ^ 3 + (y + y⁻¹) = y ^ 3 + (y ^ 3)⁻¹ := by
  have h2 : (2 : L) = 0 := CharTwo.two_eq_zero
  have hyy : y * y⁻¹ = 1 := mul_inv_cancel₀ hy
  calc
    (y + y⁻¹) ^ 3 + (y + y⁻¹)
      = y ^ 3 + 3 * (y * (y * y⁻¹)) + 3 * ((y * y⁻¹) * y⁻¹) + (y⁻¹) ^ 3 + y + y⁻¹ := by ring
    _ = y ^ 3 + 3 * y + 3 * y⁻¹ + (y ^ 3)⁻¹ + y + y⁻¹ := by
      rw [hyy, mul_one, one_mul, inv_pow]
    _ = y ^ 3 + 2 * (2 * y + 2 * y⁻¹) + (y ^ 3)⁻¹ := by ring
    _ = y ^ 3 + (y ^ 3)⁻¹ := by rw [h2, zero_mul, add_zero]

/-- Over any field, $u + u^{-1} = v + v^{-1}$ for nonzero $u, v$ holds if and only if
$u = v$ or $u = v^{-1}$. -/
theorem add_inv_eq_add_inv_iff {L : Type*} [Field L] {u v : L} (hu : u ≠ 0) (hv : v ≠ 0) :
    u + u⁻¹ = v + v⁻¹ ↔ u = v ∨ u = v⁻¹ := by
  have hmul : (u + u⁻¹) - (v + v⁻¹) = (u - v) * (u * v - 1) * (u * v)⁻¹ := by
    field_simp [hu, hv]
    ring
  rw [← sub_eq_zero, hmul, mul_eq_zero, mul_eq_zero]
  simp only [inv_eq_zero, mul_eq_zero, hu, hv, or_self, or_false, sub_eq_zero]
  constructor
  · rintro (rfl | huv)
    · exact Or.inl rfl
    · exact Or.inr (eq_inv_of_mul_eq_one_left huv)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (inv_mul_cancel₀ hv)

/-- In a field of characteristic $2$, $z \neq 1$ implies $z^2 \neq 1$. -/
theorem charTwo_sq_ne_one {L : Type*} [Field L] [CharP L 2]
    {z : L} (hz1 : z ≠ 1) : z ^ 2 ≠ 1 := by
  intro hsq
  have h2 : (z - 1) ^ 2 = 0 := by
    calc
      (z - 1) ^ 2 = z ^ 2 - 2 * z + 1 := by ring
      _ = 0 := by rw [hsq, CharTwo.two_eq_zero, zero_mul, sub_zero, CharTwo.add_self_eq_zero]
  exact hz1 (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))

private lemma degree_X_sq_add_C_mul_X_add_one_pos {L : Type*} [Field L] (c : L) :
    0 < (X ^ 2 + C c * X + 1 : L[X]).degree := by
  have h1 : (C c * X : L[X]).degree ≤ 1 :=
    (degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)
  have hlt : (C c * X + 1 : L[X]).degree < (X ^ 2 : L[X]).degree := by
    calc
      (C c * X + 1 : L[X]).degree
        ≤ max (C c * X : L[X]).degree (1 : L[X]).degree := degree_add_le _ _
      _ ≤ 1 := max_le h1 (by simp)
      _ < 2 := by decide
      _ = (X ^ 2 : L[X]).degree := (degree_X_pow 2).symm
  rw [add_assoc, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  decide

private lemma exists_add_inv_eq_algClosure {K : Type*} [Field K] [CharP K 2]
    {a : K} (ha : a ≠ 0) :
    ∃ t : AlgebraicClosure K,
      t ≠ 0 ∧ t ≠ 1 ∧ t + t⁻¹ = algebraMap K (AlgebraicClosure K) a := by
  let L := AlgebraicClosure K
  let aL : L := algebraMap K L a
  have haL : aL ≠ 0 := by
    simpa [aL] using (FaithfulSMul.algebraMap_injective K L).ne ha
  let Qt : L[X] := X ^ 2 + C aL * X + 1
  obtain ⟨t, ht_root⟩ :=
    IsAlgClosed.exists_root Qt (ne_of_gt (degree_X_sq_add_C_mul_X_add_one_pos aL))
  have ht_eq : t ^ 2 + aL * t + 1 = 0 := by
    simpa [Qt, eval_add, eval_mul, eval_pow, eval_C, eval_X] using ht_root
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at ht_eq
  have ht1 : t ≠ 1 := fun h1 ↦ by
    have h1_eq := ht_eq
    rw [h1, one_pow, mul_one] at h1_eq
    exact haL (by linear_combination h1_eq - (CharTwo.two_eq_zero : (2 : L) = 0))
  have hta : t + t⁻¹ = aL := by
    apply mul_right_cancel₀ ht0
    rw [add_mul, inv_mul_cancel₀ ht0]
    exact CharTwo.add_eq_zero.mp (by linear_combination ht_eq)
  exact ⟨t, ht0, ht1, hta⟩

private lemma exists_primitive_cubeRoot_algClosure {L : Type*} [Field L] [IsAlgClosed L]
    [CharP L 2] :
    ∃ ω : L, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 := by
  let Qω : L[X] := X ^ 2 + C (1 : L) * X + 1
  obtain ⟨ω, hω_root⟩ :=
    IsAlgClosed.exists_root Qω (ne_of_gt (degree_X_sq_add_C_mul_X_add_one_pos (1 : L)))
  have hω2 : ω ^ 2 + ω + 1 = 0 := by
    simpa [Qω, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hω_root
  have hω0 : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω2
  have hω1 : ω ≠ 1 := fun h1 ↦ by
    have h1_eq := hω2
    rw [h1, one_pow] at h1_eq
    exact one_ne_zero (by linear_combination h1_eq - (CharTwo.two_eq_zero : (2 : L) = 0))
  have hω3 : ω ^ 3 = 1 := by
    have h : ω ^ 3 - 1 = (ω - 1) * (ω ^ 2 + ω + 1) := by ring
    rw [hω2, mul_zero] at h
    exact sub_eq_zero.mp h
  exact ⟨ω, hω2, hω0, hω1, hω3⟩

private lemma cubic_roots_pairwise_ne {L : Type*} [Field L] [CharP L 2] {t y ω : L}
    (hy0 : y ≠ 0) (ht1 : t ≠ 1) (hy3 : y ^ 3 = t)
    (hω2 : ω ^ 2 + ω + 1 = 0) (hω0 : ω ≠ 0) (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) :
    let r0 := y + y⁻¹
    let r1 := ω * y + (ω * y)⁻¹
    let r2 := ω ^ 2 * y + (ω ^ 2 * y)⁻¹
    r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 := by
  have hy6_ne1 : y ^ 6 ≠ 1 := fun h6 ↦
    charTwo_sq_ne_one ht1 (by rwa [← hy3, ← pow_mul])
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    rw [add_inv_eq_add_inv_iff hy0 (mul_ne_zero hω0 hy0)] at heq
    rcases heq with heq | heq
    · have h0 : (ω - 1) * y = 0 := by linear_combination -heq
      exact hω1 (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hy0))
    · have hmul1 : ω * y ^ 2 = 1 := by
        have h := congrArg (· * (ω * y)) heq
        rw [inv_mul_cancel₀ (mul_ne_zero hω0 hy0)] at h
        linear_combination h
      exact hy6_ne1 (by
        calc
          y ^ 6 = ω ^ 3 * (y ^ 2) ^ 3 := by rw [hω3, one_mul]; ring
          _ = (ω * y ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hmul1, one_pow])
  · intro heq
    rw [add_inv_eq_add_inv_iff hy0 (mul_ne_zero (pow_ne_zero 2 hω0) hy0)] at heq
    rcases heq with heq | heq
    · have h0 : (ω ^ 2 - 1) * y = 0 := by linear_combination -heq
      have hω2_1 : ω ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hy0)
      exact hω0 (by linear_combination hω2 - hω2_1 - (CharTwo.two_eq_zero : (2 : L) = 0))
    · have hmul1 : ω ^ 2 * y ^ 2 = 1 := by
        have h := congrArg (· * (ω ^ 2 * y)) heq
        rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hω0) hy0)] at h
        linear_combination h
      exact hy6_ne1 (by
        calc
          y ^ 6 = (ω ^ 3) ^ 2 * (y ^ 2) ^ 3 := by rw [hω3, one_pow, one_mul]; ring
          _ = (ω ^ 2 * y ^ 2) ^ 3 := by ring
          _ = 1 := by rw [hmul1, one_pow])
  · intro heq
    rw [add_inv_eq_add_inv_iff (mul_ne_zero hω0 hy0)
      (mul_ne_zero (pow_ne_zero 2 hω0) hy0)] at heq
    rcases heq with heq | heq
    · have h0 : (ω ^ 2 - ω) * y = 0 := by linear_combination -heq
      have hω_sq : ω * (ω - 1) = 0 := by
        linear_combination (mul_eq_zero.mp h0).resolve_right hy0
      rcases mul_eq_zero.mp hω_sq with h0 | h1
      · exact hω0 h0
      · exact hω1 (sub_eq_zero.mp h1)
    · have hmul1 : ω ^ 3 * y ^ 2 = 1 := by
        have h := congrArg (· * (ω ^ 2 * y)) heq
        rw [inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero 2 hω0) hy0)] at h
        linear_combination h
      rw [hω3, one_mul] at hmul1
      exact hy6_ne1 (by calc y ^ 6 = (y ^ 2) ^ 3 := by ring
        _ = 1 := by rw [hmul1, one_pow])

/-- In `AlgebraicClosure K` for a field `K` of characteristic `2`, any nonzero `a : K` yields
elements `t, y, ω : AlgebraicClosure K` with `t ≠ 0`, `t ≠ 1`,
`t + t⁻¹ = algebraMap K (AlgebraicClosure K) a`, `y ^ 3 = t`, `ω ^ 2 + ω + 1 = 0`, `ω ≠ 1`,
and `ω ^ 3 = 1` such that `r0 = y + y⁻¹`, `r1 = ω * y + (ω * y)⁻¹`, and
`r2 = ω ^ 2 * y + (ω ^ 2 * y)⁻¹` are pairwise distinct, split `X ^ 3 + X + C (algebraMap K _ a)`
into three linear factors, and characterize all roots of `X ^ 3 + X + C a` in `K`. -/
theorem exists_cubic_split_algClosure {K : Type*} [Field K] [CharP K 2]
    {a : K} (ha : a ≠ 0) :
    ∃ (t y ω : AlgebraicClosure K),
      t ≠ 0 ∧ t ≠ 1 ∧ t + t⁻¹ = algebraMap K (AlgebraicClosure K) a ∧
      y ^ 3 = t ∧ ω ^ 2 + ω + 1 = 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 ∧
      let r0 := y + y⁻¹
      let r1 := ω * y + (ω * y)⁻¹
      let r2 := ω ^ 2 * y + (ω ^ 2 * y)⁻¹
      r0 ≠ r1 ∧ r0 ≠ r2 ∧ r1 ≠ r2 ∧
      (X ^ 3 + X + C (algebraMap K (AlgebraicClosure K) a) :
          (AlgebraicClosure K)[X]) =
        (X - C r0) * (X - C r1) * (X - C r2) ∧
      ∀ x : K, (X ^ 3 + X + C a : K[X]).eval x = 0 ↔
        algebraMap K (AlgebraicClosure K) x = r0 ∨
        algebraMap K (AlgebraicClosure K) x = r1 ∨
        algebraMap K (AlgebraicClosure K) x = r2 := by
  let L := AlgebraicClosure K
  let aL : L := algebraMap K L a
  obtain ⟨t, ht0, ht1, hta⟩ := exists_add_inv_eq_algClosure ha
  let Qy : L[X] := X ^ 3 + C t
  have hQy_deg : 0 < Qy.degree := by
    have hlt : (C t : L[X]).degree < (X ^ 3 : L[X]).degree :=
      degree_C_le.trans_lt (by rw [degree_X_pow]; decide)
    rw [show Qy.degree = (X ^ 3 : L[X]).degree from degree_add_eq_left_of_degree_lt hlt,
      degree_X_pow]
    decide
  obtain ⟨y, hy_root⟩ := IsAlgClosed.exists_root Qy (ne_of_gt hQy_deg)
  have hy_cube : y ^ 3 = t := by
    have he : y ^ 3 + t = 0 := by
      simpa [Qy, eval_add, eval_pow, eval_C, eval_X] using hy_root
    exact CharTwo.add_eq_zero.mp he
  have hy0 : y ≠ 0 := fun h0 ↦ ht0 (by rw [← hy_cube, h0]; norm_num)
  obtain ⟨ω, hω2, hω0, hω1, hω3⟩ := exists_primitive_cubeRoot_algClosure (L := L)
  obtain ⟨hr01, hr02, hr12⟩ := cubic_roots_pairwise_ne hy0 ht1 hy_cube hω2 hω0 hω1 hω3
  let r0 := y + y⁻¹
  let r1 := ω * y + (ω * y)⁻¹
  let r2 := ω ^ 2 * y + (ω ^ 2 * y)⁻¹
  have hf_sum : r0 + r1 + r2 = 0 := by
    have h1ω : 1 + ω + ω ^ 2 = 0 := by linear_combination hω2
    have hω_inv : ω⁻¹ = ω ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hω3])
    have hω2_inv : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hω3])
    dsimp only [r0, r1, r2]
    rw [mul_inv, mul_inv, hω_inv, hω2_inv]
    linear_combination (y + y⁻¹) * h1ω
  have h_ev0 : r0 ^ 3 + r0 + aL = 0 := by
    dsimp only [r0]
    rw [add_inv_cube_eq hy0, hy_cube, hta, CharTwo.add_self_eq_zero]
  have h_ev1 : r1 ^ 3 + r1 + aL = 0 := by
    dsimp only [r1]
    rw [add_inv_cube_eq (mul_ne_zero hω0 hy0), mul_pow, hω3, one_mul, hy_cube, hta,
      CharTwo.add_self_eq_zero]
  have hquad : r0 ^ 2 + r0 * r1 + r1 ^ 2 + 1 = 0 := by
    have hsub_cube : (r0 - r1) * (r0 ^ 2 + r0 * r1 + r1 ^ 2 + 1) = 0 := by
      linear_combination h_ev0 - h_ev1
    exact (mul_eq_zero.mp hsub_cube).resolve_left (sub_ne_zero.mpr hr01)
  have hr2_eq : r2 = r0 + r1 := CharTwo.add_eq_zero.mp (by linear_combination hf_sum)
  have hf_sym2 : r0 * r1 + r0 * r2 + r1 * r2 = 1 := by
    rw [hr2_eq]
    linear_combination hquad + (r0 * r1 - 1) * (CharTwo.two_eq_zero : (2 : L) = 0)
  have hf_prod : r0 * r1 * r2 = aL := by
    have haL_eq : aL = r0 ^ 3 + r0 := CharTwo.add_eq_zero.mp (by linear_combination h_ev0)
    rw [haL_eq, hr2_eq]
    linear_combination r0 * hquad - (r0 ^ 3 + r0) * (CharTwo.two_eq_zero : (2 : L) = 0)
  have hfac : (X ^ 3 + X + C aL : L[X]) = (X - C r0) * (X - C r1) * (X - C r2) := by
    have hpoly : (X - C r0) * (X - C r1) * (X - C r2) =
        X ^ 3 - C (r0 + r1 + r2) * X ^ 2 + C (r0 * r1 + r0 * r2 + r1 * r2) * X -
          C (r0 * r1 * r2) := by
      simp only [map_add, map_mul]
      ring
    rw [hpoly, hf_sum, hf_sym2, hf_prod, map_zero, map_one, zero_mul, one_mul, sub_zero,
      CharTwo.sub_eq_add]
  refine ⟨t, y, ω, ht0, ht1, hta, hy_cube, hω2, hω1, hω3, hr01, hr02, hr12, hfac, fun x ↦ ?_⟩
  have hinj := FaithfulSMul.algebraMap_injective K L
  have hev : algebraMap K L ((X ^ 3 + X + C a : K[X]).eval x) =
      (X ^ 3 + X + C aL : L[X]).eval (algebraMap K L x) := by
    simp [aL, eval_add, eval_pow, eval_X, eval_C]
  rw [← hinj.eq_iff, map_zero, hev, hfac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub,
    eval_X, eval_C, eval_C, eval_C]
  simp only [mul_eq_zero, sub_eq_zero]
  tauto

end CubicSplitting

end FiniteField
