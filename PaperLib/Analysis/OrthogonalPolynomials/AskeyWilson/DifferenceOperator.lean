module

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.ComputeDegree

/-!
# Askey--Wilson Divided-Difference Operator and Eigenvalue Theorem

This module defines the second-order Askey--Wilson divided-difference operator
`Polynomial.askeyWilsonOp`, its potential `Polynomial.askeyWilsonPotential`, and its eigenvalues
`Polynomial.askeyWilsonEigenvalue` (Koekoek, Lesky, and Swarttouw, *Hypergeometric Orthogonal
Polynomials and Their q-Analogues*, 2010, §14.1, Eqs. (14.1.6)–(14.1.7); Askey and Wilson, 1985),
proves its Joukowsky evaluation formula and cofinite uniqueness characterizations, derives its
two-term bidiagonal action on `Polynomial.askeyWilsonMonomial`, and establishes the Askey--Wilson
eigenvalue theorem `askeyWilsonOp_askeyWilsonPoly`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Polynomial.askeyWilsonEigenvalue`, `Polynomial.askeyWilsonPotential`,
  `Polynomial.askeyWilsonOp`: eigenvalues, rational potential, and `K`-linear divided-difference
  endomorphism on `K[X]`.
* `Polynomial.eval_askeyWilsonOp_joukowsky`, `Polynomial.eq_askeyWilsonOp_of_eval_joukowsky`,
  `Polynomial.eq_askeyWilsonOp_of_cofinite_eval_joukowsky`: Laurent evaluation identity and
  uniqueness characterizations.
* `Polynomial.askeyWilsonOp_askeyWilsonMonomial`, `Polynomial.askeyWilsonOp_askeyWilsonPoly`:
  two-term bidiagonal action on generalized powers and the Askey--Wilson eigenvalue theorem.
* `Polynomial.askeyWilsonForwardShift`, `Polynomial.eval_askeyWilsonForwardShift_joukowsky`,
  `Polynomial.askeyWilsonForwardShift_askeyWilsonMonomial`,
  `Polynomial.askeyWilsonForwardShift_askeyWilsonPoly`: the half-step divided-difference operator
  $\mathcal{D}_{s^2}$ and its parameter-shifting forward-shift identities (KLS Eq. (14.1.9)).

## References

* Iván Area, *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah
  connection coefficients*, arXiv:2608.04802 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Polynomial

/-! ### 1. Private Helpers -/

private lemma qPochhammer_ne_zero_of_le {K : Type*} [Field K] {a q : K} {k m : ℕ}
    (hk : k ≤ m) (hm : TauCeti.qPochhammer a q m ≠ 0) :
    TauCeti.qPochhammer a q k ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [TauCeti.qPochhammer_add] at hm
  exact left_ne_zero_of_mul hm

private lemma degree_C_mul_le' {R : Type*} [CommRing R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree :=
  (degree_mul_le (C c) p).trans (le_trans (add_le_add degree_C_le le_rfl) (zero_add _).le)

/-! ### 2. Divided-Difference Operator and Eigenvalue Theorem -/

section DifferenceOperator

/-- Eigenvalue `λ_m = (q^(-m) - 1) * (1 - a b c d q^(m - 1))` of the second-order
Askey--Wilson divided-difference operator `Polynomial.askeyWilsonOp` (KLS Eq. (14.1.7)). -/
noncomputable def askeyWilsonEigenvalue {K : Type*} [Field K] (a b c d q : K) (m : ℕ) : K :=
  (q ^ (-(m : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((m : ℤ) - 1))

/-- Definitional expansion of `Polynomial.askeyWilsonEigenvalue`. -/
theorem askeyWilsonEigenvalue_def {K : Type*} [Field K] (a b c d q : K) (m : ℕ) :
    askeyWilsonEigenvalue a b c d q m =
      (q ^ (-(m : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((m : ℤ) - 1)) := by
  rfl

/-- Degree-zero Askey--Wilson eigenvalue `λ_0(a, b, c, d; q) = 0`. -/
@[simp]
theorem askeyWilsonEigenvalue_zero {K : Type*} [Field K] (a b c d q : K) :
    askeyWilsonEigenvalue a b c d q 0 = 0 := by
  simp [askeyWilsonEigenvalue_def]

/-- Askey--Wilson potential `A(z) = ((1-az)(1-bz)(1-cz)(1-dz)) / ((1 - z^2)(1 - q z^2))`
(KLS Eq. (14.1.6)). -/
noncomputable def askeyWilsonPotential {K : Type*} [Field K] (a b c d q z : K) : K :=
  ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)) /
    ((1 - z ^ 2) * (1 - q * z ^ 2))

/-- Definitional expansion of `Polynomial.askeyWilsonPotential`. -/
theorem askeyWilsonPotential_def {K : Type*} [Field K] (a b c d q z : K) :
    askeyWilsonPotential a b c d q z =
      ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)) /
        ((1 - z ^ 2) * (1 - q * z ^ 2)) := by
  rfl

/-- Evaluation of `Polynomial.askeyWilsonPotential` at `z = 0`. -/
@[simp]
theorem askeyWilsonPotential_zero {K : Type*} [Field K] (a b c d q : K) :
    askeyWilsonPotential a b c d q 0 = 1 := by
  simp [askeyWilsonPotential_def]

private noncomputable def chebyshevDivOneSubSq {R : Type*} [CommRing R] (m : ℤ) : R[X] :=
  -Polynomial.Chebyshev.U R (m - 2)

private lemma chebyshevDivOneSubSq_zero {R : Type*} [CommRing R] :
    chebyshevDivOneSubSq (R := R) 0 = 1 := by
  have h := Polynomial.Chebyshev.U_add_two R (-2)
  have h2 : (-2 : ℤ) + 2 = 0 := by omega
  have h1 : (-2 : ℤ) + 1 = -1 := by omega
  rw [h2, h1, Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_neg_one, mul_zero, zero_sub] at h
  rw [chebyshevDivOneSubSq, zero_sub, ← h]

private lemma chebyshevDivOneSubSq_one {R : Type*} [CommRing R] :
    chebyshevDivOneSubSq (R := R) 1 = 0 := by
  rw [chebyshevDivOneSubSq, show (1 : ℤ) - 2 = -1 by omega,
    Polynomial.Chebyshev.U_neg_one, neg_zero]

private lemma chebyshevDivOneSubSq_add_two {R : Type*} [CommRing R] (m : ℤ) :
    chebyshevDivOneSubSq (R := R) (m + 2) =
      2 * X * chebyshevDivOneSubSq (R := R) (m + 1) - chebyshevDivOneSubSq (R := R) m := by
  simp only [chebyshevDivOneSubSq]
  have h := Polynomial.Chebyshev.U_add_two R (m - 2)
  rw [show m - 2 + 2 = m + 2 - 2 by omega, show m - 2 + 1 = m + 1 - 2 by omega] at h
  linear_combination -h

private lemma eval_chebyshevDivOneSubSq_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (m : ℤ) {z : K} (hz : z ≠ 0) :
    (chebyshevDivOneSubSq (R := K) m).eval ((z + z⁻¹) / 2) * (1 - z ^ 2) =
      z ^ m - z ^ (2 - m) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have htwo : 2 * ((z + z⁻¹) / 2) = z + z⁻¹ := by field_simp [h2]
  have hrec_eval : ∀ n : ℤ,
      (chebyshevDivOneSubSq (R := K) (n + 2)).eval ((z + z⁻¹) / 2) =
        2 * ((z + z⁻¹) / 2) * (chebyshevDivOneSubSq (R := K) (n + 1)).eval ((z + z⁻¹) / 2) -
          (chebyshevDivOneSubSq (R := K) n).eval ((z + z⁻¹) / 2) := fun n ↦ by
    simpa only [eval_sub, eval_mul, eval_ofNat, eval_X] using
      congrArg (eval ((z + z⁻¹) / 2)) (chebyshevDivOneSubSq_add_two (R := K) n)
  have hpow : ∀ n : ℤ, (z + z⁻¹) * (z ^ (n + 1) - z ^ (2 - (n + 1))) -
      (z ^ n - z ^ (2 - n)) = z ^ (n + 2) - z ^ (2 - (n + 2)) := fun n ↦ by
    have hz1 : z * z ^ (n + 1) = z ^ (n + 2) := by
      rw [← zpow_one_add₀ hz]; congr 1; ring
    have hz2 : z⁻¹ * z ^ (n + 1) = z ^ n := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
    have hz3 : z * z ^ (2 - (n + 1)) = z ^ (2 - n) := by
      rw [← zpow_one_add₀ hz]; congr 1; ring
    have hz4 : z⁻¹ * z ^ (2 - (n + 1)) = z ^ (2 - (n + 2)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
    linear_combination hz1 + hz2 - hz3 - hz4
  have h0 : (chebyshevDivOneSubSq (R := K) 0).eval ((z + z⁻¹) / 2) * (1 - z ^ 2) =
      z ^ (0 : ℤ) - z ^ (2 - (0 : ℤ)) := by
    simp [chebyshevDivOneSubSq_zero]
  have h1 : (chebyshevDivOneSubSq (R := K) 1).eval ((z + z⁻¹) / 2) * (1 - z ^ 2) =
      z ^ (1 : ℤ) - z ^ (2 - (1 : ℤ)) := by
    simp [chebyshevDivOneSubSq_one]
  induction m using Polynomial.Chebyshev.induct with
  | zero => exact h0
  | one => exact h1
  | add_two n ih1 ih0 =>
    rw [hrec_eval n, sub_mul, mul_assoc (2 * ((z + z⁻¹) / 2)), ih1, ih0, htwo]
    exact hpow n
  | neg_add_one n ih0 ih1 =>
    set k : ℤ := -(n : ℤ) - 1
    have hcur : (chebyshevDivOneSubSq (R := K) k).eval ((z + z⁻¹) / 2) =
        2 * ((z + z⁻¹) / 2) * (chebyshevDivOneSubSq (R := K) (k + 1)).eval ((z + z⁻¹) / 2) -
          (chebyshevDivOneSubSq (R := K) (k + 2)).eval ((z + z⁻¹) / 2) := by
      linear_combination hrec_eval k
    have hk1 : k + 1 = -(n : ℤ) := by ring
    have hk2 : k + 2 = -(n : ℤ) + 1 := by ring
    rw [hcur, hk1, hk2, sub_mul, mul_assoc (2 * ((z + z⁻¹) / 2)), ih0, ih1, htwo, ← hk2, ← hk1]
    linear_combination hpow k

private lemma eval_chebyshevT_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (k : ℤ) {z : K} (hz : z ≠ 0) :
    2 * (Polynomial.Chebyshev.T K k).eval ((z + z⁻¹) / 2) = z ^ k + z ^ (-k) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hup : ∀ n : ℤ,
      (2 * (Polynomial.Chebyshev.T K n).eval ((z + z⁻¹) / 2) = z ^ n + z ^ (-n)) →
      (2 * (Polynomial.Chebyshev.T K (n + 1)).eval ((z + z⁻¹) / 2) =
        z ^ (n + 1) + z ^ (-(n + 1))) →
      (2 * (Polynomial.Chebyshev.T K (n + 2)).eval ((z + z⁻¹) / 2) =
        z ^ (n + 2) + z ^ (-(n + 2))) := by
    intro n ih0 ih1
    have hrec := congrArg (eval ((z + z⁻¹) / 2)) (Polynomial.Chebyshev.T_add_two K n)
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
    have hz1 : z * z ^ (n + 1) = z ^ (n + 2) := by
      rw [← zpow_one_add₀ hz (n + 1)]; congr 1; ring
    have hz2 : z⁻¹ * z ^ (n + 1) = z ^ n := by
      rw [← zpow_neg_one, ← zpow_add₀ hz, neg_add_eq_sub, add_sub_cancel_right]
    have hz3 : z * z ^ (-(n + 1)) = z ^ (-n) := by
      rw [← zpow_one_add₀ hz]; congr 1; ring
    have hz4 : z⁻¹ * z ^ (-(n + 1)) = z ^ (-(n + 2)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hz]; congr 1; ring
    calc
      2 * (Polynomial.Chebyshev.T K (n + 2)).eval ((z + z⁻¹) / 2)
        = (z + z⁻¹) * (2 * (Polynomial.Chebyshev.T K (n + 1)).eval ((z + z⁻¹) / 2)) -
            2 * (Polynomial.Chebyshev.T K n).eval ((z + z⁻¹) / 2) := by
          rw [hrec]; field_simp [h2]
      _ = (z + z⁻¹) * (z ^ (n + 1) + z ^ (-(n + 1))) - (z ^ n + z ^ (-n)) := by
          rw [ih1, ih0]
      _ = z ^ (n + 2) + z ^ (-(n + 2)) := by
          linear_combination hz1 + hz2 + hz3 + hz4
  induction k using Polynomial.Chebyshev.induct' with
  | zero => simp; ring
  | one => simp; field_simp [h2]
  | add_two n ih1 ih0 => exact hup n ih0 ih1
  | neg n ih =>
    rw [Polynomial.Chebyshev.T_neg, ih, neg_neg, add_comm]

private noncomputable def chebyshevTBasis {K : Type*} [Field K] [NeZero (2 : K)] :
    Module.Basis ℕ K K[X] :=
  (Polynomial.Chebyshev.chebyshevTSequence K).basis fun i ↦ by
    rw [Polynomial.Chebyshev.chebyshevTSequence]
    change IsUnit (Polynomial.Chebyshev.T K i).leadingCoeff
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    exact IsUnit.mk0 _ (pow_ne_zero _ (NeZero.ne (2 : K)))

private lemma chebyshevTBasis_apply {K : Type*} [Field K] [NeZero (2 : K)] (i : ℕ) :
    chebyshevTBasis (K := K) i = Polynomial.Chebyshev.T K i :=
  Polynomial.Sequence.basis_eq_self _ _ i

private noncomputable def askeyWilsonOpAux {K : Type*} [Field K]
    (a b c d q : K) (k : ℕ) : K[X] :=
  if k = 0 then 0 else
  let e₁ := -(a + b + c + d)
  let e₂ := a * b + a * c + a * d + b * c + b * d + c * d
  let e₃ := -(a * b * c + a * b * d + a * c * d + b * c * d)
  let e₄ := a * b * c * d
  ((q ^ (-(k : ℤ)) - 1) / 2) • ∑ j ∈ range k, q ^ j •
    (chebyshevDivOneSubSq (2 * (j : ℤ) - (k : ℤ)) +
      e₁ • chebyshevDivOneSubSq (2 * (j : ℤ) - (k : ℤ) + 1) +
      e₂ • chebyshevDivOneSubSq (2 * (j : ℤ) - (k : ℤ) + 2) +
      e₃ • chebyshevDivOneSubSq (2 * (j : ℤ) - (k : ℤ) + 3) +
      e₄ • chebyshevDivOneSubSq (2 * (j : ℤ) - (k : ℤ) + 4))

/-- The second-order Askey--Wilson divided-difference operator
`(L_{a,b,c,d;q} P)(x) = A(z)(P(x(qz)) - P(x(z))) + A(z⁻¹)(P(x(z/q)) - P(x(z)))`
(`x(z) = (z + z⁻¹) / 2`), represented globally as a `K`-linear endomorphism of `K[X]`. -/
noncomputable def askeyWilsonOp {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) : K[X] →ₗ[K] K[X] :=
  (chebyshevTBasis (K := K)).constr K (askeyWilsonOpAux a b c d q)

private lemma askeyWilsonOp_chebyshevT {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (k : ℕ) :
    askeyWilsonOp a b c d q (Polynomial.Chebyshev.T K k) = askeyWilsonOpAux a b c d q k := by
  rw [askeyWilsonOp, ← chebyshevTBasis_apply k, Module.Basis.constr_basis]

/-- Vanishing of `Polynomial.askeyWilsonOp` on the unit polynomial `1`. -/
@[simp]
theorem askeyWilsonOp_one {K : Type*} [Field K] [NeZero (2 : K)] (a b c d q : K) :
    askeyWilsonOp a b c d q 1 = 0 := by
  simpa [askeyWilsonOpAux] using askeyWilsonOp_chebyshevT a b c d q 0

private lemma sum_geom_zpow_cancel {K : Type*} [Field K] (r : K) (k : ℕ) :
    (∑ j ∈ range k, r ^ j) * (1 - r) = 1 - r ^ k := by
  simpa [mul_comm] using geom_sum_mul_neg r k

private lemma eval_askeyWilsonOp_chebyshevT_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d : K) {q : K} (hq : q ≠ 0) (k : ℕ) {z : K}
    (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (hqz2 : q * z ^ 2 ≠ 1) (hz2q : z ^ 2 ≠ q) :
    (askeyWilsonOp a b c d q (Polynomial.Chebyshev.T K k)).eval ((z + z⁻¹) / 2) =
      askeyWilsonPotential a b c d q z *
          ((Polynomial.Chebyshev.T K k).eval ((q * z + (q * z)⁻¹) / 2) -
            (Polynomial.Chebyshev.T K k).eval ((z + z⁻¹) / 2)) +
        askeyWilsonPotential a b c d q z⁻¹ *
          ((Polynomial.Chebyshev.T K k).eval ((z / q + (z / q)⁻¹) / 2) -
            (Polynomial.Chebyshev.T K k).eval ((z + z⁻¹) / 2)) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have h1qz2 : 1 - q * z ^ 2 ≠ 0 := sub_ne_zero.mpr hqz2.symm
  have hqz : q * z ≠ 0 := mul_ne_zero hq hz
  have hzq : z / q ≠ 0 := div_ne_zero hz hq
  have h1qzinv2 : 1 - q * (z⁻¹) ^ 2 ≠ 0 := by
    intro h0
    have hmul : z ^ 2 * (1 - q * (z⁻¹) ^ 2) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one] at hmul
    exact hz2q (sub_eq_zero.mp hmul)
  cases k with
  | zero =>
    rw [askeyWilsonOp_chebyshevT, askeyWilsonOpAux]
    simp
  | succ m =>
    set k := m + 1
    set x := (z + z⁻¹) / 2
    set Pz := (1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)
    set Pzi := (1 - a * z⁻¹) * (1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹)
    set S1 := ∑ j ∈ range k, q ^ j * z ^ (2 * (j : ℤ) - (k : ℤ))
    set S2 := ∑ j ∈ range k, q ^ j * z ^ ((k : ℤ) + 2 - 2 * (j : ℤ))
    have hlhs : (askeyWilsonOp a b c d q (Polynomial.Chebyshev.T K k)).eval x * (1 - z ^ 2) =
        ((q ^ (-(k : ℤ)) - 1) / 2) * (Pz * S1 - Pzi * S2) := by
      rw [askeyWilsonOp_chebyshevT, askeyWilsonOpAux,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
        eval_smul, smul_eq_mul, eval_finsetSum, mul_assoc, sum_mul]
      rw [show Pz * S1 - Pzi * S2 = ∑ j ∈ range k, q ^ j *
          (Pz * z ^ (2 * (j : ℤ) - (k : ℤ)) - Pzi * z ^ ((k : ℤ) + 2 - 2 * (j : ℤ))) by
        simp only [S1, S2, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ by ring]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [eval_smul, smul_eq_mul, mul_assoc]
      congr 1
      have hcheb (r : ℤ) :
          (chebyshevDivOneSubSq (R := K) r).eval x * (1 - z ^ 2) = z ^ r - z ^ (2 - r) :=
        eval_chebyshevDivOneSubSq_joukowsky r hz
      simp only [eval_add, eval_smul, smul_eq_mul, add_mul, mul_assoc, hcheb]
      have hz_add (r : ℕ) : z ^ (2 * (j : ℤ) - (k : ℤ) + (r : ℤ)) =
          z ^ (2 * (j : ℤ) - (k : ℤ)) * z ^ r := by
        rw [← zpow_natCast z r, ← zpow_add₀ hz]
      have hzi_add (r : ℕ) : z ^ (2 - (2 * (j : ℤ) - (k : ℤ) + (r : ℤ))) =
          z ^ ((k : ℤ) + 2 - 2 * (j : ℤ)) * (z⁻¹) ^ r := by
        rw [inv_pow, ← zpow_natCast z r, ← zpow_neg, ← zpow_add₀ hz]
        congr 1; ring
      have hze : z ^ (2 - (2 * (j : ℤ) - (k : ℤ))) = z ^ ((k : ℤ) + 2 - 2 * (j : ℤ)) := by
        congr 1; ring
      rw [show 2 * (j : ℤ) - (k : ℤ) + 1 = 2 * (j : ℤ) - (k : ℤ) + ((1 : ℕ) : ℤ) by push_cast; rfl,
        show 2 * (j : ℤ) - (k : ℤ) + 2 = 2 * (j : ℤ) - (k : ℤ) + ((2 : ℕ) : ℤ) by push_cast; rfl,
        show 2 * (j : ℤ) - (k : ℤ) + 3 = 2 * (j : ℤ) - (k : ℤ) + ((3 : ℕ) : ℤ) by push_cast; rfl,
        show 2 * (j : ℤ) - (k : ℤ) + 4 = 2 * (j : ℤ) - (k : ℤ) + ((4 : ℕ) : ℤ) by push_cast; rfl,
        hz_add 1, hz_add 2, hz_add 3, hz_add 4,
        hzi_add 1, hzi_add 2, hzi_add 3, hzi_add 4, hze]
      simp only [Pz, Pzi]
      ring
    have hsum1 : S1 * (1 - q * z ^ 2) = z ^ (-(k : ℤ)) - q ^ (k : ℤ) * z ^ (k : ℤ) := by
      have hterm : ∀ j : ℕ, q ^ j * z ^ (2 * (j : ℤ) - (k : ℤ)) =
          z ^ (-(k : ℤ)) * (q * z ^ 2) ^ j := fun j ↦ by
        rw [mul_pow, ← pow_mul, ← zpow_natCast q j, ← zpow_natCast z (2 * j),
          mul_left_comm (z ^ (-(k : ℤ))), ← zpow_add₀ hz]
        exact congrArg (q ^ (j : ℤ) * z ^ ·) (by push_cast; ring)
      simp_rw [S1, hterm, ← mul_sum, mul_assoc, sum_geom_zpow_cancel _ k]
      rw [mul_sub, mul_one, mul_pow, ← pow_mul, ← zpow_natCast q k, ← zpow_natCast z (2 * k),
        mul_left_comm (z ^ (-(k : ℤ))), ← zpow_add₀ hz,
        show -(k : ℤ) + ((2 * k : ℕ) : ℤ) = (k : ℤ) by push_cast; ring]
    have hsum2 : S2 * (1 - q * (z⁻¹) ^ 2) =
        z ^ ((k : ℤ) + 2) - q ^ (k : ℤ) * z ^ (-(k : ℤ) + 2) := by
      have hterm : ∀ j : ℕ, q ^ j * z ^ ((k : ℤ) + 2 - 2 * (j : ℤ)) =
          z ^ ((k : ℤ) + 2) * (q * (z⁻¹) ^ 2) ^ j := fun j ↦ by
        rw [mul_pow, ← pow_mul, inv_pow, ← zpow_natCast q j, ← zpow_natCast z (2 * j),
          ← zpow_neg, mul_left_comm (z ^ ((k : ℤ) + 2)), ← zpow_add₀ hz]
        exact congrArg (q ^ (j : ℤ) * z ^ ·) (by push_cast; ring)
      simp_rw [S2, hterm, ← mul_sum, mul_assoc, sum_geom_zpow_cancel _ k]
      rw [mul_sub, mul_one, mul_pow, ← pow_mul, inv_pow, ← zpow_natCast q k,
        ← zpow_natCast z (2 * k), ← zpow_neg, mul_left_comm (z ^ ((k : ℤ) + 2)),
        ← zpow_add₀ hz, show (k : ℤ) + 2 + -((2 * k : ℕ) : ℤ) = -(k : ℤ) + 2 by push_cast; ring]
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hT_qz := eval_chebyshevT_joukowsky (K := K) k hqz
    have hT_zq := eval_chebyshevT_joukowsky (K := K) k hzq
    have hT_z := eval_chebyshevT_joukowsky (K := K) k hz
    have hE1 : (Polynomial.Chebyshev.T K k).eval ((q * z + (q * z)⁻¹) / 2) -
        (Polynomial.Chebyshev.T K k).eval x =
        ((q ^ (-(k : ℤ)) - 1) / 2) * (z ^ (-(k : ℤ)) - q ^ (k : ℤ) * z ^ (k : ℤ)) := by
      have hqk : q ^ (k : ℤ) ≠ 0 := zpow_ne_zero (k : ℤ) hq
      have hzk : z ^ (k : ℤ) ≠ 0 := zpow_ne_zero (k : ℤ) hz
      apply mul_left_cancel₀ h2
      rw [mul_sub, hT_qz, hT_z, mul_zpow, mul_zpow, zpow_neg, zpow_neg]
      field_simp [h2, hqk, hzk]; ring
    have hE2 : (Polynomial.Chebyshev.T K k).eval ((z / q + (z / q)⁻¹) / 2) -
        (Polynomial.Chebyshev.T K k).eval x =
        ((q ^ (-(k : ℤ)) - 1) / 2) * (z ^ (k : ℤ) - q ^ (k : ℤ) * z ^ (-(k : ℤ))) := by
      have hqk : q ^ (k : ℤ) ≠ 0 := zpow_ne_zero (k : ℤ) hq
      have hzk : z ^ (k : ℤ) ≠ 0 := zpow_ne_zero (k : ℤ) hz
      apply mul_left_cancel₀ h2
      rw [mul_sub, hT_zq, hT_z, div_zpow, div_zpow, zpow_neg, zpow_neg]
      field_simp [h2, hqk, hzk]; ring
    have hS1_eq : S1 = (z ^ (-(k : ℤ)) - q ^ (k : ℤ) * z ^ (k : ℤ)) / (1 - q * z ^ 2) :=
      eq_div_of_mul_eq h1qz2 hsum1
    have hS2_eq : S2 = (z ^ ((k : ℤ) + 2) - q ^ (k : ℤ) * z ^ (-(k : ℤ) + 2)) /
        (1 - q * (z⁻¹) ^ 2) := eq_div_of_mul_eq h1qzinv2 hsum2
    have hpot_z : askeyWilsonPotential a b c d q z * (1 - z ^ 2) = Pz / (1 - q * z ^ 2) := by
      rw [askeyWilsonPotential_def]
      dsimp only [Pz]
      field_simp [h1z2, h1qz2]
    have hpot_zi : askeyWilsonPotential a b c d q z⁻¹ * (1 - z ^ 2) =
        -Pzi * z ^ 2 / (1 - q * (z⁻¹) ^ 2) := by
      rw [askeyWilsonPotential_def]
      dsimp only [Pzi]
      rw [show 1 - (z⁻¹) ^ 2 = -(1 - z ^ 2) / z ^ 2 by field_simp [hz]; ring]
      field_simp [h1z2, h1qzinv2, hz]
    have hpow_z2 : -(z ^ 2 * (z ^ (k : ℤ) - q ^ (k : ℤ) * z ^ (-(k : ℤ)))) =
        -(z ^ ((k : ℤ) + 2) - q ^ (k : ℤ) * z ^ (-(k : ℤ) + 2)) := by
      rw [mul_sub, mul_left_comm (z ^ 2), ← zpow_natCast z 2, ← zpow_add₀ hz, ← zpow_add₀ hz,
        show ((2 : ℕ) : ℤ) + (k : ℤ) = (k : ℤ) + 2 by push_cast; ring,
        show ((2 : ℕ) : ℤ) + -(k : ℤ) = -(k : ℤ) + 2 by push_cast; ring]
    apply mul_right_cancel₀ h1z2
    rw [hlhs, hS1_eq, hS2_eq, hE1, hE2, add_mul]
    have hL1 (u : K) : askeyWilsonPotential a b c d q z * u * (1 - z ^ 2) =
        (askeyWilsonPotential a b c d q z * (1 - z ^ 2)) * u := by ring
    have hL2 (u : K) : askeyWilsonPotential a b c d q z⁻¹ * u * (1 - z ^ 2) =
        (askeyWilsonPotential a b c d q z⁻¹ * (1 - z ^ 2)) * u := by ring
    rw [hL1, hL2, hpot_z, hpot_zi]
    have hterm2 : -Pzi * z ^ 2 / (1 - q * (z⁻¹) ^ 2) *
        (((q ^ (-(k : ℤ)) - 1) / 2) * (z ^ (k : ℤ) - q ^ (k : ℤ) * z ^ (-(k : ℤ)))) =
        -((q ^ (-(k : ℤ)) - 1) / 2) *
          (Pzi * ((z ^ ((k : ℤ) + 2) - q ^ (k : ℤ) * z ^ (-(k : ℤ) + 2)) /
            (1 - q * (z⁻¹) ^ 2))) := by
      rw [show -Pzi * z ^ 2 / (1 - q * (z⁻¹) ^ 2) *
          (((q ^ (-(k : ℤ)) - 1) / 2) * (z ^ (k : ℤ) - q ^ (k : ℤ) * z ^ (-(k : ℤ)))) =
          ((q ^ (-(k : ℤ)) - 1) / 2) *
            (Pzi * (-(z ^ 2 * (z ^ (k : ℤ) - q ^ (k : ℤ) * z ^ (-(k : ℤ)))) /
              (1 - q * (z⁻¹) ^ 2))) by ring, hpow_z2]
      ring
    rw [hterm2]; ring

/-- Laurent evaluation formula for `askeyWilsonOp` (KLS Eq. (14.1.6)): for `q ≠ 0`, `z ≠ 0`,
`z^2 ≠ 1`, `q z^2 ≠ 1`, and `z^2 ≠ q`,
`(askeyWilsonOp a b c d q P).eval ((z + z⁻¹)/2) =`
`A(z)(P(x(qz)) - P(x(z))) + A(z⁻¹)(P(x(z/q)) - P(x(z)))`. -/
theorem eval_askeyWilsonOp_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d : K) {q : K} (hq : q ≠ 0) (P : K[X]) {z : K}
    (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1) (hqz2 : q * z ^ 2 ≠ 1) (hz2q : z ^ 2 ≠ q) :
    (askeyWilsonOp a b c d q P).eval ((z + z⁻¹) / 2) =
      askeyWilsonPotential a b c d q z *
          (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
        askeyWilsonPotential a b c d q z⁻¹ *
          (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) := by
  have hmem : P ∈ Submodule.span K (Set.range (chebyshevTBasis (K := K))) := by
    rw [(chebyshevTBasis (K := K)).span_eq]
    trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩
    rw [chebyshevTBasis_apply]
    exact eval_askeyWilsonOp_chebyshevT_joukowsky a b c d hq k hz hz2 hqz2 hz2q
  | zero => simp
  | add p₁ p₂ _ _ hp₁ hp₂ =>
    simp only [map_add, eval_add, hp₁, hp₂]
    ring
  | smul c p _ hp =>
    simp only [map_smul, eval_smul, smul_eq_mul, hp]
    ring

/-- Uniqueness of `askeyWilsonOp` from infinitely many Joukowsky evaluations. -/
theorem eq_askeyWilsonOp_of_eval_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d : K) {q : K} (hq : q ≠ 0) (P Q : K[X])
    (hinf : {z : K | z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ q * z ^ 2 ≠ 1 ∧ z ^ 2 ≠ q ∧
      Q.eval ((z + z⁻¹) / 2) =
        askeyWilsonPotential a b c d q z *
            (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
          askeyWilsonPotential a b c d q z⁻¹ *
            (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2))}.Infinite) :
    Q = askeyWilsonOp a b c d q P := by
  classical
  refine Polynomial.eq_of_infinite_eval_eq Q (askeyWilsonOp a b c d q P) ?_
  set S := {z : K | z ≠ 0 ∧ z ^ 2 ≠ 1 ∧ q * z ^ 2 ≠ 1 ∧ z ^ 2 ≠ q ∧
    Q.eval ((z + z⁻¹) / 2) =
      askeyWilsonPotential a b c d q z *
          (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
        askeyWilsonPotential a b c d q z⁻¹ *
          (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2))}
  set T := {x : K | Q.eval x = (askeyWilsonOp a b c d q P).eval x}
  let f : K → K := fun z ↦ (z + z⁻¹) / 2
  have hsub : f '' S ⊆ T := by
    rintro x ⟨z, hzS, rfl⟩
    change Q.eval ((z + z⁻¹) / 2) = (askeyWilsonOp a b c d q P).eval ((z + z⁻¹) / 2)
    rw [hzS.2.2.2.2, eval_askeyWilsonOp_joukowsky a b c d hq P hzS.1 hzS.2.1 hzS.2.2.1 hzS.2.2.2.1]
  have hfin_pre : ∀ x : K, (S ∩ f ⁻¹' {x}).Finite := fun x ↦ by
    have hsubp : S ∩ f ⁻¹' {x} ⊆ (X ^ 2 - C (2 * x) * X + 1 : K[X]).roots.toFinset := by
      intro z ⟨hzS, hfz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hfz
      have hroot : (X ^ 2 - C (2 * x) * X + 1 : K[X]).IsRoot z := by
        rw [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]
        have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
        have hzx : z + z⁻¹ = 2 * x := by rw [← hfz]; field_simp [h2]
        calc z ^ 2 - 2 * x * z + 1 = z ^ 2 - (z + z⁻¹) * z + 1 := by rw [hzx]
          _ = 1 - z⁻¹ * z := by ring
          _ = 0 := by rw [inv_mul_cancel₀ hzS.1, sub_self]
      have hne0 : (X ^ 2 - C (2 * x) * X + 1 : K[X]) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h0
        simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one] at hc
        norm_num at hc
      exact Multiset.mem_toFinset.mpr ((mem_roots hne0).mpr hroot)
    exact (Finset.finite_toSet _).subset hsubp
  have himg : (f '' S).Infinite := by
    intro hfin
    have hSU : S ⊆ ⋃ x ∈ f '' S, (S ∩ f ⁻¹' {x}) := fun z hzS ↦
      Set.mem_biUnion (Set.mem_image_of_mem f hzS) ⟨hzS, rfl⟩
    exact hinf ((hfin.biUnion fun x _ ↦ hfin_pre x).subset hSU)
  exact himg.mono hsub

/-- Uniqueness of `askeyWilsonOp` over an infinite field from cofinite Joukowsky evaluations. -/
theorem eq_askeyWilsonOp_of_cofinite_eval_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    [Infinite K] (a b c d : K) {q : K} (hq : q ≠ 0) (P Q : K[X])
    (hcof : ∀ᶠ z : K in Filter.cofinite,
      z ≠ 0 → z ^ 2 ≠ 1 → q * z ^ 2 ≠ 1 → z ^ 2 ≠ q →
      Q.eval ((z + z⁻¹) / 2) =
        askeyWilsonPotential a b c d q z *
            (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
          askeyWilsonPotential a b c d q z⁻¹ *
            (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2))) :
    Q = askeyWilsonOp a b c d q P := by
  classical
  refine eq_askeyWilsonOp_of_eval_joukowsky a b c d hq P Q ?_
  have hbad : {z : K | z = 0 ∨ z ^ 2 = 1 ∨ q * z ^ 2 = 1 ∨ z ^ 2 = q}.Finite := by
    have h0 : ({(0 : K)} : Set K).Finite := Set.finite_singleton 0
    have h1 : {z : K | z ^ 2 = 1}.Finite := by
      have : {z : K | z ^ 2 = 1} ⊆ ({-1, 1} : Set K) := fun z hz ↦ by
        simpa [sq_eq_one_iff, or_comm] using hz
      exact (Set.finite_singleton (1 : K) |>.insert (-1)).subset this
    have h2f : {z : K | q * z ^ 2 = 1}.Finite := by
      have hne : (C q * X ^ 2 - 1 : K[X]) ≠ 0 := fun h0p ↦ by
        have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h0p
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_one,
          OfNat.ofNat_ne_zero, sub_zero, coeff_zero] at hc
        exact hq hc
      exact (Finset.finite_toSet _).subset fun z hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hne).mpr
        (by rw [IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, hz, sub_self]))
    have h3f : {z : K | z ^ 2 = q}.Finite := by
      have hne : (X ^ 2 - C q : K[X]) ≠ 0 := fun h0p ↦ by
        have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h0p
        simp at hc
      exact (Finset.finite_toSet _).subset fun z hz ↦ Multiset.mem_toFinset.mpr ((mem_roots hne).mpr
        (by rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, hz, sub_self]))
    exact h0.union (h1.union (h2f.union h3f))
  have hexc : {z : K | ¬ (z ≠ 0 → z ^ 2 ≠ 1 → q * z ^ 2 ≠ 1 → z ^ 2 ≠ q →
      Q.eval ((z + z⁻¹) / 2) =
        askeyWilsonPotential a b c d q z *
            (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
          askeyWilsonPotential a b c d q z⁻¹ *
            (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)))}.Finite :=
    Filter.eventually_cofinite.mp hcof
  refine (Set.infinite_univ.sdiff (hbad.union hexc)).mono fun z hz_mem ↦ ?_
  have hzbad : z ∉ {z : K | z = 0 ∨ z ^ 2 = 1 ∨ q * z ^ 2 = 1 ∨ z ^ 2 = q} ∪
      {z : K | ¬ (z ≠ 0 → z ^ 2 ≠ 1 → q * z ^ 2 ≠ 1 → z ^ 2 ≠ q →
        Q.eval ((z + z⁻¹) / 2) =
          askeyWilsonPotential a b c d q z *
              (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
            askeyWilsonPotential a b c d q z⁻¹ *
              (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)))} := hz_mem.2
  have hz : z ≠ 0 := fun h ↦ hzbad (Or.inl (Or.inl h))
  have hz2 : z ^ 2 ≠ 1 := fun h ↦ hzbad (Or.inl (Or.inr (Or.inl h)))
  have hqz2 : q * z ^ 2 ≠ 1 := fun h ↦ hzbad (Or.inl (Or.inr (Or.inr (Or.inl h))))
  have hz2q : z ^ 2 ≠ q := fun h ↦ hzbad (Or.inl (Or.inr (Or.inr (Or.inr h))))
  have hgood : Q.eval ((z + z⁻¹) / 2) =
      askeyWilsonPotential a b c d q z *
          (P.eval ((q * z + (q * z)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) +
        askeyWilsonPotential a b c d q z⁻¹ *
          (P.eval ((z / q + (z / q)⁻¹) / 2) - P.eval ((z + z⁻¹) / 2)) := by
    by_contra hne
    exact hzbad (Or.inr fun h ↦ hne (h hz hz2 hqz2 hz2q))
  exact ⟨hz, hz2, hqz2, hz2q, hgood⟩

private lemma askeyWilsonMonomial_shift_diff_clean {K : Type*} [Field K] {a q z : K}
    (hq : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (1 - a * z) *
        (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
            TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) =
      TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
        (1 - a * z * q ^ m) * (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
        (a * q ^ m * z⁻¹ * (q * z ^ 2 - 1)) := by
  have hL : (1 - a * z) * TauCeti.qPochhammer (a * (q * z)) q (m + 1) =
      TauCeti.qPochhammer (a * z) q m * (1 - a * z * q ^ m) * (1 - a * z * q ^ (m + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← mul_assoc, show a * (q * z) = a * z * q by ring,
      ← TauCeti.qPochhammer_succ', TauCeti.qPochhammer_succ,
      mul_assoc (a * z) q (q ^ m), ← pow_succ']
  have hR : (1 - a * z) * TauCeti.qPochhammer (a * z) q (m + 1) =
      TauCeti.qPochhammer (a * z) q m * (1 - a * z) * (1 - a * z * q ^ m) := by
    rw [TauCeti.qPochhammer_succ]
    ring
  have hinv_q : (q * z)⁻¹ = q⁻¹ * z⁻¹ := by rw [mul_inv_rev, mul_comm]
  have hQinv : TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) =
      (1 - a * q⁻¹ * z⁻¹) * TauCeti.qPochhammer (a * z⁻¹) q m := by
    rw [hinv_q, ← mul_assoc, TauCeti.qPochhammer_succ',
      show a * q⁻¹ * z⁻¹ * q = a * z⁻¹ by field_simp [hq]]
  have hQ : TauCeti.qPochhammer (a * z⁻¹) q (m + 1) =
      TauCeti.qPochhammer (a * z⁻¹) q m * (1 - a * z⁻¹ * q ^ m) :=
    TauCeti.qPochhammer_succ _ _ _
  have hdiff : (1 - a * z * q ^ (m + 1)) * (1 - a * q⁻¹ * z⁻¹) -
      (1 - a * z) * (1 - a * z⁻¹ * q ^ m) =
      (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) * (a * q ^ m * z⁻¹ * (q * z ^ 2 - 1)) := by
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq
    rw [zpow_neg, zpow_natCast, pow_succ q m, mul_inv]
    field_simp [hq, hz, hqm]
    ring
  calc
    (1 - a * z) *
        (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
            TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1))
      = ((1 - a * z) * TauCeti.qPochhammer (a * (q * z)) q (m + 1)) *
          TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
        ((1 - a * z) * TauCeti.qPochhammer (a * z) q (m + 1)) *
          TauCeti.qPochhammer (a * z⁻¹) q (m + 1) := by ring
    _ = TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
          (1 - a * z * q ^ m) *
          ((1 - a * z * q ^ (m + 1)) * (1 - a * q⁻¹ * z⁻¹) -
            (1 - a * z) * (1 - a * z⁻¹ * q ^ m)) := by
          rw [hL, hR, hQinv, hQ]; ring
    _ = TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
          (1 - a * z * q ^ m) * (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
          (a * q ^ m * z⁻¹ * (q * z ^ 2 - 1)) := by
          rw [hdiff]; ring

private lemma askeyWilsonMonomial_shift_eval_eq {K : Type*} [Field K]
    (a b c d : K) {q z : K} (hq : q ≠ 0) (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1)
    (hqz2 : q * z ^ 2 ≠ 1) (hz2q : z ^ 2 ≠ q) (m : ℕ) :
    askeyWilsonPotential a b c d q z *
        (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
            TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) +
      askeyWilsonPotential a b c d q z⁻¹ *
        (TauCeti.qPochhammer (a * (z / q)) q (m + 1) *
            TauCeti.qPochhammer (a * (z / q)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) =
      TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
        (askeyWilsonEigenvalue a b c d q (m + 1) * (1 - a * z * q ^ m) * (1 - a * z⁻¹ * q ^ m) -
          (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) * (1 - a * b * q ^ m) * (1 - a * c * q ^ m) *
            (1 - a * d * q ^ m)) := by
  have h1z2 : 1 - z ^ 2 ≠ 0 := sub_ne_zero.mpr hz2.symm
  have h1qz2 : 1 - q * z ^ 2 ≠ 0 := sub_ne_zero.mpr hqz2.symm
  have h1qzinv2 : 1 - q * (z⁻¹) ^ 2 ≠ 0 := by
    intro h0
    have hmul : z ^ 2 * (1 - q * (z⁻¹) ^ 2) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one] at hmul
    exact hz2q (sub_eq_zero.mp hmul)
  have hdiff_plus := askeyWilsonMonomial_shift_diff_clean (a := a) hq hz m
  have hA_plus :
      askeyWilsonPotential a b c d q z *
        (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
            TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) =
      TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
        ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
          (-(1 - b * z) * (1 - c * z) * (1 - d * z) * (1 - a * z * q ^ m) *
            a * q ^ m * z⁻¹ / (1 - z ^ 2))) := by
    rw [askeyWilsonPotential_def, show ((1 - a * z) * (1 - b * z) * (1 - c * z) * (1 - d * z)) /
        ((1 - z ^ 2) * (1 - q * z ^ 2)) *
        (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
            TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) =
        ((1 - b * z) * (1 - c * z) * (1 - d * z) / ((1 - z ^ 2) * (1 - q * z ^ 2))) *
          ((1 - a * z) * (TauCeti.qPochhammer (a * (q * z)) q (m + 1) *
              TauCeti.qPochhammer (a * (q * z)⁻¹) q (m + 1) -
            TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)))
        by ring, hdiff_plus, show ((1 - b * z) * (1 - c * z) * (1 - d * z) /
          ((1 - z ^ 2) * (1 - q * z ^ 2))) *
          (TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
            (1 - a * z * q ^ m) * (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
            (a * q ^ m * z⁻¹ * (q * z ^ 2 - 1))) =
        TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
          ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
            (((1 - b * z) * (1 - c * z) * (1 - d * z) * (1 - a * z * q ^ m) *
              a * q ^ m * z⁻¹ * (q * z ^ 2 - 1)) /
              ((1 - z ^ 2) * (1 - q * z ^ 2)))) by ring]
    congr 2
    rw [div_eq_div_iff (mul_ne_zero h1z2 h1qz2) h1z2]
    ring
  have hA_minus :
      askeyWilsonPotential a b c d q z⁻¹ *
        (TauCeti.qPochhammer (a * (z / q)) q (m + 1) *
            TauCeti.qPochhammer (a * (z / q)⁻¹) q (m + 1) -
          TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1)) =
      TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
        ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
          ((1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) * (1 - a * z⁻¹ * q ^ m) *
            a * q ^ m * z ^ 3 / (1 - z ^ 2))) := by
    have hdiff_minus' : (1 - a * z⁻¹) *
        (TauCeti.qPochhammer (a * (q * z⁻¹)) q (m + 1) *
            TauCeti.qPochhammer (a * (z / q)) q (m + 1) -
          TauCeti.qPochhammer (a * z⁻¹) q (m + 1) * TauCeti.qPochhammer (a * z) q (m + 1)) =
        TauCeti.qPochhammer (a * z⁻¹) q m * TauCeti.qPochhammer (a * z) q m *
          (1 - a * z⁻¹ * q ^ m) * (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
          (a * q ^ m * z * (q * (z⁻¹) ^ 2 - 1)) := by
      have h' := askeyWilsonMonomial_shift_diff_clean (a := a) hq (inv_ne_zero hz) m
      rw [inv_inv, show (q * z⁻¹)⁻¹ = z / q by field_simp [hq]] at h'
      exact h'
    have hcomm : TauCeti.qPochhammer (a * (z / q)) q (m + 1) *
          TauCeti.qPochhammer (a * (z / q)⁻¹) q (m + 1) -
        TauCeti.qPochhammer (a * z) q (m + 1) * TauCeti.qPochhammer (a * z⁻¹) q (m + 1) =
        TauCeti.qPochhammer (a * (q * z⁻¹)) q (m + 1) *
            TauCeti.qPochhammer (a * (z / q)) q (m + 1) -
          TauCeti.qPochhammer (a * z⁻¹) q (m + 1) * TauCeti.qPochhammer (a * z) q (m + 1) := by
      rw [show (z / q)⁻¹ = q * z⁻¹ by field_simp [hq]]
      ring
    have h1zi2 : 1 - (z⁻¹) ^ 2 ≠ 0 := by
      intro h0
      have hmul : z ^ 2 * (1 - (z⁻¹) ^ 2) = 0 := by rw [h0, mul_zero]
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow] at hmul
      exact hz2 (sub_eq_zero.mp hmul)
    rw [askeyWilsonPotential_def, hcomm,
      show ((1 - a * z⁻¹) * (1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹)) /
          ((1 - (z⁻¹) ^ 2) * (1 - q * (z⁻¹) ^ 2)) *
          (TauCeti.qPochhammer (a * (q * z⁻¹)) q (m + 1) *
              TauCeti.qPochhammer (a * (z / q)) q (m + 1) -
            TauCeti.qPochhammer (a * z⁻¹) q (m + 1) * TauCeti.qPochhammer (a * z) q (m + 1)) =
          ((1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) /
            ((1 - (z⁻¹) ^ 2) * (1 - q * (z⁻¹) ^ 2))) *
          ((1 - a * z⁻¹) * (TauCeti.qPochhammer (a * (q * z⁻¹)) q (m + 1) *
              TauCeti.qPochhammer (a * (z / q)) q (m + 1) -
            TauCeti.qPochhammer (a * z⁻¹) q (m + 1) * TauCeti.qPochhammer (a * z) q (m + 1)))
        by ring, hdiff_minus',
      show ((1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) /
            ((1 - (z⁻¹) ^ 2) * (1 - q * (z⁻¹) ^ 2))) *
          (TauCeti.qPochhammer (a * z⁻¹) q m * TauCeti.qPochhammer (a * z) q m *
            (1 - a * z⁻¹ * q ^ m) * (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
            (a * q ^ m * z * (q * (z⁻¹) ^ 2 - 1))) =
        TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
          ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
            (((1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) * (1 - a * z⁻¹ * q ^ m) *
              a * q ^ m * z * (q * (z⁻¹) ^ 2 - 1)) /
              ((1 - (z⁻¹) ^ 2) * (1 - q * (z⁻¹) ^ 2)))) by ring]
    congr 2
    rw [div_eq_div_iff (mul_ne_zero h1zi2 h1qzinv2) h1z2]
    field_simp [hz]
    ring
  have hpoly_id :
      ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
        (-(1 - b * z) * (1 - c * z) * (1 - d * z) * (1 - a * z * q ^ m) *
          a * q ^ m * z⁻¹ / (1 - z ^ 2) +
        (1 - b * z⁻¹) * (1 - c * z⁻¹) * (1 - d * z⁻¹) * (1 - a * z⁻¹ * q ^ m) *
          a * q ^ m * z ^ 3 / (1 - z ^ 2))) =
      askeyWilsonEigenvalue a b c d q (m + 1) * (1 - a * z * q ^ m) * (1 - a * z⁻¹ * q ^ m) -
        (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) * (1 - a * b * q ^ m) * (1 - a * c * q ^ m) *
          (1 - a * d * q ^ m) := by
    have hqm1 : q ^ (((m + 1 : ℕ) : ℤ) - 1) = q ^ m := by
      have : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [this, zpow_natCast]
    rw [askeyWilsonEigenvalue_def, hqm1]
    simp only [mul_assoc]
    rw [← mul_sub]
    congr 1
    apply mul_right_cancel₀ h1z2
    rw [add_mul, div_mul_cancel₀ _ h1z2, div_mul_cancel₀ _ h1z2]
    field_simp [hz]
    ring
  rw [hA_plus, hA_minus, ← mul_add, ← mul_add, hpoly_id]

/-- Two-term bidiagonal action of `askeyWilsonOp` on `askeyWilsonMonomial a q k` over
`[Field K] [CharZero K]`:
- at `k = 0`, `askeyWilsonOp a b c d q 1 = 0`;
- at `k ≥ 1`, `askeyWilsonOp a b c d q (φ_k(·; a | q)) = λ_k φ_k - μ_k φ_{k-1}`. -/
theorem askeyWilsonOp_askeyWilsonMonomial {K : Type*} [Field K] [CharZero K]
    (a b c d : K) {q : K} (hq : q ≠ 0) :
    ∀ k : ℕ, askeyWilsonOp a b c d q (askeyWilsonMonomial a q k) =
      if k = 0 then 0 else
        C (askeyWilsonEigenvalue a b c d q k) * askeyWilsonMonomial a q k -
          C ((q ^ (-(k : ℤ)) - 1) * (1 - a * b * q ^ (k - 1)) *
            (1 - a * c * q ^ (k - 1)) * (1 - a * d * q ^ (k - 1))) *
            askeyWilsonMonomial a q (k - 1) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro k
  cases k with
  | zero =>
    simp
  | succ m =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    set RHS := C (askeyWilsonEigenvalue a b c d q (m + 1)) * askeyWilsonMonomial a q (m + 1) -
      C ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) * (1 - a * b * q ^ m) *
        (1 - a * c * q ^ m) * (1 - a * d * q ^ m)) * askeyWilsonMonomial a q m
    refine (eq_askeyWilsonOp_of_cofinite_eval_joukowsky a b c d hq
      (askeyWilsonMonomial a q (m + 1)) RHS (Filter.Eventually.of_forall fun z hz hz2 hqz2 hz2q ↦
        ?_)).symm
    have hqz : q * z ≠ 0 := mul_ne_zero hq hz
    have hzq : z / q ≠ 0 := div_ne_zero hz hq
    rw [eval_askeyWilsonMonomial_joukowsky a q (m + 1) hqz,
      eval_askeyWilsonMonomial_joukowsky a q (m + 1) hzq]
    have hRHS_eq : RHS.eval ((z + z⁻¹) / 2) =
        TauCeti.qPochhammer (a * z) q m * TauCeti.qPochhammer (a * z⁻¹) q m *
          (askeyWilsonEigenvalue a b c d q (m + 1) * (1 - a * z * q ^ m) * (1 - a * z⁻¹ * q ^ m) -
            (q ^ (-((m + 1 : ℕ) : ℤ)) - 1) * (1 - a * b * q ^ m) * (1 - a * c * q ^ m) *
              (1 - a * d * q ^ m)) := by
      rw [eval_sub, eval_mul, eval_C, eval_mul, eval_C,
        eval_askeyWilsonMonomial_joukowsky a q (m + 1) hz,
        eval_askeyWilsonMonomial_joukowsky a q m hz,
        TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
      ring
    rw [eval_askeyWilsonMonomial_joukowsky a q (m + 1) hz, hRHS_eq]
    exact (askeyWilsonMonomial_shift_eval_eq a b c d hq hz hz2 hqz2 hz2q m).symm

/-- **Askey--Wilson eigenvalue theorem** (KLS Eq. (14.1.7)):
`askeyWilsonOp a b c d q (askeyWilsonPoly a b c d q n) = λ_n • askeyWilsonPoly a b c d q n`
whenever `q ≠ 0` and `(q; q)_k ≠ 0` for all `k ≤ n`. -/
theorem askeyWilsonOp_askeyWilsonPoly {K : Type*} [Field K] [CharZero K]
    (a b c d : K) {q : K} (hq : q ≠ 0) (n : ℕ)
    (hqq : ∀ k ≤ n, TauCeti.qPochhammer q q k ≠ 0) :
    askeyWilsonOp a b c d q (askeyWilsonPoly a b c d q n) =
      askeyWilsonEigenvalue a b c d q n • askeyWilsonPoly a b c d q n := by
  let eig : ℕ → K := fun k ↦ askeyWilsonEigenvalue a b c d q k
  let sub : ℕ → K := fun k ↦
    -((q ^ (-(k : ℤ)) - 1) * (1 - a * b * q ^ (k - 1)) *
      (1 - a * c * q ^ (k - 1)) * (1 - a * d * q ^ (k - 1)))
  let coeff : ℕ → K := fun k ↦
    a ^ (-(n : ℤ)) *
      ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k *
          TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k * q ^ k *
          TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * d * q ^ k) q (n - k)) /
        TauCeti.qPochhammer q q k)
  have hpoly : askeyWilsonPoly a b c d q n =
      ∑ k ∈ range (n + 1), coeff k • askeyWilsonMonomial a q k := by
    rw [askeyWilsonPoly_def, smul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  rw [hpoly]
  refine Hypergeometric.map_sum_eq_smul_of_bidiagonal (askeyWilsonOp a b c d q)
    (askeyWilsonMonomial a q) eig sub coeff n ?_ ?_ ?_
  · simp [eig]
  · intro k hk1 _
    have hk := askeyWilsonOp_askeyWilsonMonomial a b c d hq k
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hk1)] at hk
    rw [hk, smul_eq_C_mul, smul_eq_C_mul]
    simp only [eig, sub, map_neg, neg_mul, sub_eq_add_neg]
  · intro k hkn
    have hqqk : TauCeti.qPochhammer q q (k + 1) ≠ 0 := hqq (k + 1) hkn
    have h1qk : 1 - q ^ (k + 1) ≠ 0 := by
      have h' := hqqk
      rw [TauCeti.qPochhammer_succ, ← pow_succ'] at h'
      exact right_ne_zero_of_mul h'
    have hshift_n : TauCeti.qPochhammer (q ^ (-(n : ℤ))) q (k + 1) =
        TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * (1 - q ^ (-(n : ℤ)) * q ^ k) :=
      TauCeti.qPochhammer_succ _ _ _
    have hshift_abcd : TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q (k + 1) =
        TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k *
          (1 - a * b * c * d * q ^ ((n : ℤ) - 1) * q ^ k) :=
      TauCeti.qPochhammer_succ _ _ _
    have hnk : n - k = (n - (k + 1)) + 1 := by omega
    have hshift_b : TauCeti.qPochhammer (a * b * q ^ k) q (n - k) =
        (1 - a * b * q ^ k) * TauCeti.qPochhammer (a * b * q ^ (k + 1)) q (n - (k + 1)) := by
      rw [hnk, TauCeti.qPochhammer_succ', mul_assoc (a * b) (q ^ k) q, ← pow_succ]
    have hshift_c : TauCeti.qPochhammer (a * c * q ^ k) q (n - k) =
        (1 - a * c * q ^ k) * TauCeti.qPochhammer (a * c * q ^ (k + 1)) q (n - (k + 1)) := by
      rw [hnk, TauCeti.qPochhammer_succ', mul_assoc (a * c) (q ^ k) q, ← pow_succ]
    have hshift_d : TauCeti.qPochhammer (a * d * q ^ k) q (n - k) =
        (1 - a * d * q ^ k) * TauCeti.qPochhammer (a * d * q ^ (k + 1)) q (n - (k + 1)) := by
      rw [hnk, TauCeti.qPochhammer_succ', mul_assoc (a * d) (q ^ k) q, ← pow_succ]
    have hqq_succ : TauCeti.qPochhammer q q (k + 1) =
        TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hqqk0 : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ k) hqqk
    have hq_rel :
        q ^ (-((k + 1 : ℕ) : ℤ)) - 1 = (1 - q ^ (k + 1)) * q ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have hqk1 : q ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hq
      field_simp [hqk1]
    have heig_rel :
        -(1 - q ^ (-(n : ℤ)) * q ^ k) * (1 - a * b * c * d * q ^ ((n : ℤ) - 1) * q ^ k) *
            q * q ^ (-((k + 1 : ℕ) : ℤ)) =
          (q ^ (-(n : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((n : ℤ) - 1)) -
            (q ^ (-(k : ℤ)) - 1) * (1 - a * b * c * d * q ^ ((k : ℤ) - 1)) := by
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
      have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
      rw [show q ^ (-((k + 1 : ℕ) : ℤ)) = q⁻¹ * (q ^ k)⁻¹ by
        rw [zpow_neg, zpow_natCast, pow_succ, mul_inv, mul_comm]]
      rw [show q ^ ((k : ℤ) - 1) = q ^ k * q⁻¹ by
        rw [zpow_sub_one₀ hq, zpow_natCast]]
      rw [show q ^ ((n : ℤ) - 1) = q ^ n * q⁻¹ by
        rw [zpow_sub_one₀ hq, zpow_natCast]]
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
      field_simp [hq, hqn, hqk]
      ring
    dsimp only [coeff, eig, sub]
    rw [askeyWilsonEigenvalue_def, askeyWilsonEigenvalue_def, Nat.add_sub_cancel,
      hshift_n, hshift_abcd, hqq_succ, hq_rel]
    set P0 := a ^ (-(n : ℤ)) *
      ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k *
          TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k * q ^ k *
          TauCeti.qPochhammer (a * b * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * c * q ^ k) q (n - k) *
          TauCeti.qPochhammer (a * d * q ^ k) q (n - k)) /
        TauCeti.qPochhammer q q k)
    have hterm2 :
        a ^ (-(n : ℤ)) *
          ((TauCeti.qPochhammer (q ^ (-(n : ℤ))) q k * (1 - q ^ (-(n : ℤ)) * q ^ k) *
              (TauCeti.qPochhammer (a * b * c * d * q ^ ((n : ℤ) - 1)) q k *
                (1 - a * b * c * d * q ^ ((n : ℤ) - 1) * q ^ k)) *
              q ^ (k + 1) *
              TauCeti.qPochhammer (a * b * q ^ (k + 1)) q (n - (k + 1)) *
              TauCeti.qPochhammer (a * c * q ^ (k + 1)) q (n - (k + 1)) *
              TauCeti.qPochhammer (a * d * q ^ (k + 1)) q (n - (k + 1))) /
            (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1)))) *
          -((1 - q ^ (k + 1)) * q ^ (-((k + 1 : ℕ) : ℤ)) *
              (1 - a * b * q ^ k) * (1 - a * c * q ^ k) * (1 - a * d * q ^ k)) =
        P0 * (-(1 - q ^ (-(n : ℤ)) * q ^ k) *
          (1 - a * b * c * d * q ^ ((n : ℤ) - 1) * q ^ k) * q * q ^ (-((k + 1 : ℕ) : ℤ))) := by
      dsimp only [P0]
      rw [hshift_b, hshift_c, hshift_d, mul_assoc (a ^ (-(n : ℤ))), mul_assoc (a ^ (-(n : ℤ))),
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero hqqk0 h1qk) hqqk0]
      ring
    rw [hterm2, heig_rel]
    ring

/-! ### 3. Half-Step Divided-Difference Operator and Forward Shift (KLS Eq. (14.1.9)) -/

/-- The Askey--Wilson half-step divided-difference operator
`D_{s^2} : K[X] →ₗ[K] K[X]` (with half-step parameter `s`, so `q = s^2`), characterized on
Joukowsky nodes `x(z) = (z + z⁻¹)/2` by
`(D_{s^2} P)(x(z)) = (P(x(s z)) - P(x(z / s))) / (x(s z) - x(z / s))`. -/
noncomputable def askeyWilsonForwardShift {K : Type*} [Field K] [NeZero (2 : K)] (s : K) :
    K[X] →ₗ[K] K[X] :=
  (chebyshevTBasis (K := K)).constr K fun k ↦
    if k = 0 then 0 else ((s ^ (k : ℤ) - s ^ (-(k : ℤ))) / (s - s⁻¹)) •
      Polynomial.Chebyshev.U K ((k : ℤ) - 1)

/-- Vanishing of `Polynomial.askeyWilsonForwardShift` on the unit polynomial `1`. -/
@[simp]
theorem askeyWilsonForwardShift_one {K : Type*} [Field K] [NeZero (2 : K)] (s : K) :
    askeyWilsonForwardShift s 1 = 0 := by
  have hT0 : (1 : K[X]) = chebyshevTBasis (K := K) 0 := by
    simp [chebyshevTBasis_apply]
  rw [hT0, askeyWilsonForwardShift, Module.Basis.constr_basis]
  simp

/-- Action of `Polynomial.askeyWilsonForwardShift` on Chebyshev polynomials `T_k`. -/
theorem askeyWilsonForwardShift_T {K : Type*} [Field K] [NeZero (2 : K)] (s : K) (k : ℕ) :
    askeyWilsonForwardShift s (Polynomial.Chebyshev.T K k) =
      if k = 0 then 0 else ((s ^ (k : ℤ) - s ^ (-(k : ℤ))) / (s - s⁻¹)) •
        Polynomial.Chebyshev.U K ((k : ℤ) - 1) := by
  rw [askeyWilsonForwardShift, ← chebyshevTBasis_apply k, Module.Basis.constr_basis]

private lemma eval_chebyshevU_sub_one_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (k : ℕ) {z : K} (hz : z ≠ 0) :
    (Polynomial.Chebyshev.U K ((k : ℤ) - 1)).eval ((z + z⁻¹) / 2) * (z - z⁻¹) =
      z ^ (k : ℤ) - z ^ (-(k : ℤ)) := by
  have h := eval_chebyshevDivOneSubSq_joukowsky (K := K) ((k : ℤ) + 1) hz
  rw [chebyshevDivOneSubSq, show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring, eval_neg] at h
  have h1z2 : 1 - z ^ 2 = -z * (z - z⁻¹) := by field_simp [hz]; ring
  have hz1 : z ^ ((k : ℤ) + 1) = z * z ^ (k : ℤ) := by
    rw [← zpow_one_add₀ hz]; congr 1; ring
  have hz2 : z ^ (2 - ((k : ℤ) + 1)) = z * z ^ (-(k : ℤ)) := by
    rw [← zpow_one_add₀ hz]; congr 1; ring
  rw [h1z2, hz1, hz2] at h
  apply mul_left_cancel₀ hz
  linear_combination h

private lemma eq_of_forall_joukowsky_ne_zero {K : Type*} [Field K] [NeZero (2 : K)] [Infinite K]
    (P Q : K[X])
    (h : ∀ z : K, z ≠ 0 → z ^ 2 ≠ 1 → Q.eval ((z + z⁻¹) / 2) = P.eval ((z + z⁻¹) / 2)) :
    Q = P := by
  classical
  refine Polynomial.eq_of_infinite_eval_eq Q P ?_
  set S : Set K := {z : K | z ≠ 0 ∧ z ^ 2 ≠ 1}
  have hbad : ({z : K | z = 0 ∨ z ^ 2 = 1} : Set K).Finite := by
    have h1 : {z : K | z ^ 2 = 1}.Finite :=
      ((Set.finite_singleton (1 : K)).insert (-1)).subset fun z hz ↦ by
        simpa [sq_eq_one_iff, or_comm] using hz
    exact (Set.finite_singleton (0 : K)).union h1
  have hS_inf : S.Infinite := by
    refine (Set.infinite_univ.sdiff hbad).mono ?_
    rintro z ⟨-, hz_not⟩
    exact ⟨fun h0 ↦ hz_not (Or.inl h0), fun h1 ↦ hz_not (Or.inr h1)⟩
  let f : K → K := fun z ↦ (z + z⁻¹) / 2
  have hfin_pre : ∀ x : K, (S ∩ f ⁻¹' {x}).Finite := fun x ↦ by
    have hne0 : (X ^ 2 - C (2 * x) * X + 1 : K[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : K[X] ↦ p.coeff 2) h0
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one] at hc
      norm_num at hc
    refine (Finset.finite_toSet _).subset fun z ⟨hzS, hfz⟩ ↦
      Multiset.mem_toFinset.mpr ((mem_roots hne0).mpr ?_)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hfz
    rw [IsRoot, eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_one]
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hzx : z + z⁻¹ = 2 * x := by rw [← hfz]; field_simp [h2]
    rw [← hzx, show z ^ 2 - (z + z⁻¹) * z + 1 = 1 - z⁻¹ * z by ring,
      inv_mul_cancel₀ hzS.1, sub_self]
  have himg : (f '' S).Infinite := fun hfin ↦
    hS_inf ((hfin.biUnion fun x _ ↦ hfin_pre x).subset fun z hzS ↦
      Set.mem_biUnion (Set.mem_image_of_mem f hzS) ⟨hzS, rfl⟩)
  refine himg.mono ?_
  rintro x ⟨z, hzS, rfl⟩
  exact h z hzS.1 hzS.2

/-- Joukowsky evaluation formula for `askeyWilsonForwardShift`: for `s ≠ 0`, `s^2 ≠ 1`, `z ≠ 0`,
and `z^2 ≠ 1`, `(D_{s^2} P)((z + z⁻¹)/2) = (P(x(sz)) - P(x(z/s))) / (x(sz) - x(z/s))`. -/
theorem eval_askeyWilsonForwardShift_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    {s : K} (hs : s ≠ 0) (hs2 : s ^ 2 ≠ 1) (P : K[X]) {z : K} (hz : z ≠ 0) (hz2 : z ^ 2 ≠ 1) :
    (askeyWilsonForwardShift s P).eval ((z + z⁻¹) / 2) =
      (P.eval ((s * z + (s * z)⁻¹) / 2) - P.eval ((z / s + (z / s)⁻¹) / 2)) /
        (((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2)) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hss : s - s⁻¹ ≠ 0 := fun h0 ↦ hs2 (by
    have hm : s * (s - s⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, ← sq, mul_inv_cancel₀ hs] at hm
    exact sub_eq_zero.mp hm)
  have hzz : z - z⁻¹ ≠ 0 := fun h0 ↦ hz2 (by
    have hm : z * (z - z⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, ← sq, mul_inv_cancel₀ hz] at hm
    exact sub_eq_zero.mp hm)
  have hdx : ((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2) =
      (s - s⁻¹) * (z - z⁻¹) / 2 := by field_simp [h2, hs, hz]; ring
  have hdx_ne : ((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2) ≠ 0 := by
    rw [hdx]
    exact div_ne_zero (mul_ne_zero hss hzz) h2
  have hmem : P ∈ Submodule.span K (Set.range (chebyshevTBasis (K := K))) := by
    rw [(chebyshevTBasis (K := K)).span_eq]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k, rfl⟩
    rw [askeyWilsonForwardShift, Module.Basis.constr_basis, chebyshevTBasis_apply]
    cases k with
    | zero => simp
    | succ m =>
      set k := m + 1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), eval_smul, smul_eq_mul,
        eq_div_iff hdx_ne, hdx]
      have hU := eval_chebyshevU_sub_one_joukowsky (K := K) k hz
      have hTp := eval_chebyshevT_joukowsky (K := K) k (mul_ne_zero hs hz)
      have hTm := eval_chebyshevT_joukowsky (K := K) k (div_ne_zero hz hs)
      apply mul_left_cancel₀ h2
      have hlhs : 2 * (((s ^ (k : ℤ) - s ^ (-(k : ℤ))) / (s - s⁻¹) *
            (Polynomial.Chebyshev.U K ((k : ℤ) - 1)).eval ((z + z⁻¹) / 2)) *
          ((s - s⁻¹) * (z - z⁻¹) / 2)) =
          (s ^ (k : ℤ) - s ^ (-(k : ℤ))) *
            ((Polynomial.Chebyshev.U K ((k : ℤ) - 1)).eval ((z + z⁻¹) / 2) * (z - z⁻¹)) := by
        field_simp [h2, hss]
      rw [hlhs, hU, mul_sub, mul_sub 2, hTp, hTm, mul_zpow, mul_zpow, div_zpow, div_zpow,
        zpow_neg s (k : ℤ), zpow_neg z (k : ℤ)]
      field_simp [hs, hz, zpow_ne_zero (k : ℤ) hs, zpow_ne_zero (k : ℤ) hz]
      ring
  | zero => simp
  | add p₁ p₂ _ _ hp₁ hp₂ =>
    simp only [map_add, eval_add, hp₁, hp₂]
    field_simp [hdx_ne]; ring
  | smul c p _ hp =>
    simp only [map_smul, eval_smul, smul_eq_mul, hp]
    field_simp [hdx_ne]

/-- Action of `askeyWilsonForwardShift s` on `askeyWilsonMonomial a (s^2) k`:
`D_{s^2}(φ_0) = 0` and
`D_{s^2}(φ_{m+1}(·; a | s^2)) = (-2a(1 - (s^2)^{m+1}) / (1 - s^2)) φ_m(·; as | s^2)`. -/
theorem askeyWilsonForwardShift_askeyWilsonMonomial {K : Type*} [Field K] [CharZero K]
    (a : K) {s : K} (hs : s ≠ 0) (hs2 : s ^ 2 ≠ 1) (k : ℕ) :
    askeyWilsonForwardShift s (askeyWilsonMonomial a (s ^ 2) k) =
      if k = 0 then 0 else
        ((-2 * a * (1 - (s ^ 2) ^ k)) / (1 - s ^ 2)) •
          askeyWilsonMonomial (a * s) (s ^ 2) (k - 1) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h1s2 : 1 - s ^ 2 ≠ 0 := sub_ne_zero.mpr hs2.symm
  cases k with
  | zero =>
    simp
  | succ m =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    refine eq_of_forall_joukowsky_ne_zero _ _ fun z hz hz2 ↦ ?_
    rw [eval_askeyWilsonForwardShift_joukowsky hs hs2 _ hz hz2, eval_smul, smul_eq_mul,
      eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (mul_ne_zero hs hz),
      eval_askeyWilsonMonomial_joukowsky a (s ^ 2) (m + 1) (div_ne_zero hz hs),
      eval_askeyWilsonMonomial_joukowsky (a * s) (s ^ 2) m hz]
    have hzz : z - z⁻¹ ≠ 0 := fun h0 ↦ hz2 (by
      have hm : z * (z - z⁻¹) = 0 := by rw [h0, mul_zero]
      rw [mul_sub, ← sq, mul_inv_cancel₀ hz] at hm
      exact sub_eq_zero.mp hm)
    have hp1 : TauCeti.qPochhammer (a * (s * z)) (s ^ 2) (m + 1) =
        TauCeti.qPochhammer (a * s * z) (s ^ 2) m * (1 - a * s * z * (s ^ 2) ^ m) := by
      rw [← mul_assoc, TauCeti.qPochhammer_succ]
    have hp2 : TauCeti.qPochhammer (a * (s * z)⁻¹) (s ^ 2) (m + 1) =
        (1 - a * s⁻¹ * z⁻¹) * TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m := by
      rw [mul_inv, ← mul_assoc, TauCeti.qPochhammer_succ',
        show a * s⁻¹ * z⁻¹ * s ^ 2 = a * s * z⁻¹ by field_simp [hs]]
    have hm1 : TauCeti.qPochhammer (a * (z / s)) (s ^ 2) (m + 1) =
        (1 - a * s⁻¹ * z) * TauCeti.qPochhammer (a * s * z) (s ^ 2) m := by
      rw [show a * (z / s) = a * s⁻¹ * z by field_simp [hs],
        TauCeti.qPochhammer_succ',
        show a * s⁻¹ * z * s ^ 2 = a * s * z by field_simp [hs]]
    have hm2 : TauCeti.qPochhammer (a * (z / s)⁻¹) (s ^ 2) (m + 1) =
        TauCeti.qPochhammer (a * s * z⁻¹) (s ^ 2) m * (1 - a * s * z⁻¹ * (s ^ 2) ^ m) := by
      rw [show a * (z / s)⁻¹ = a * s * z⁻¹ by field_simp [hs],
        TauCeti.qPochhammer_succ]
    have hdx : ((s * z + (s * z)⁻¹) / 2) - ((z / s + (z / s)⁻¹) / 2) =
        -(1 - s ^ 2) * s⁻¹ * (z - z⁻¹) / 2 := by field_simp [h2, hs, hz]; ring
    rw [hp1, hp2, hm1, hm2, hdx, pow_succ (s ^ 2) m]
    field_simp [h2, hs, hz, h1s2, hzz]
    ring

/-- **Askey--Wilson forward-shift identity** (KLS Eq. (14.1.9)):
`D_{s^2}(p_{m+1}(·; a, b, c, d | s^2)) =`
`(2 s^{m+2} λ_{m+1}(a, b, c, d; s^2) / (1 - s^2)) • p_m(·; as, bs, cs, ds | s^2)`
whenever `a ≠ 0`, `s ≠ 0`, `s^2 ≠ 1`, and `(s^2; s^2)_k ≠ 0` for `k ≤ m + 1`. -/
theorem askeyWilsonForwardShift_askeyWilsonPoly {K : Type*} [Field K] [CharZero K]
    {a : K} (ha : a ≠ 0) (b c d : K) {s : K} (hs : s ≠ 0) (hs2 : s ^ 2 ≠ 1) (m : ℕ)
    (hqq : ∀ k ≤ m + 1, TauCeti.qPochhammer (s ^ 2) (s ^ 2) k ≠ 0) :
    askeyWilsonForwardShift s (askeyWilsonPoly a b c d (s ^ 2) (m + 1)) =
      (2 * s ^ (m + 2) * askeyWilsonEigenvalue a b c d (s ^ 2) (m + 1) / (1 - s ^ 2)) •
        askeyWilsonPoly (a * s) (b * s) (c * s) (d * s) (s ^ 2) m := by
  set q := s ^ 2
  have hq : q ≠ 0 := pow_ne_zero 2 hs
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hs2.symm
  have hzero0 : askeyWilsonForwardShift s (askeyWilsonMonomial a q 0) = 0 := by simp
  rw [askeyWilsonPoly_def, askeyWilsonPoly_def]
  simp_rw [← smul_eq_C_mul]
  rw [map_smul, map_sum, sum_range_succ', map_smul, hzero0, smul_zero,
    add_zero, smul_sum, smul_smul, smul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hqqj1 : TauCeti.qPochhammer q q (j + 1) ≠ 0 := hqq (j + 1) (Nat.succ_le_succ hjm)
  have hqqj : TauCeti.qPochhammer q q j ≠ 0 := qPochhammer_ne_zero_of_le (Nat.le_succ j) hqqj1
  have h1qj1 : 1 - q ^ (j + 1) ≠ 0 := by
    have h' := hqqj1
    rw [TauCeti.qPochhammer_succ, ← pow_succ'] at h'
    exact right_ne_zero_of_mul h'
  rw [map_smul, askeyWilsonForwardShift_askeyWilsonMonomial a hs hs2 (j + 1),
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), Nat.add_sub_cancel,
    smul_smul, smul_smul, smul_smul]
  congr 1
  have hqn : TauCeti.qPochhammer (q ^ (-((m + 1 : ℕ) : ℤ))) q (j + 1) =
      (1 - q ^ (-((m + 1 : ℕ) : ℤ))) * TauCeti.qPochhammer (q ^ (-(m : ℤ))) q j := by
    rw [TauCeti.qPochhammer_succ']
    congr 2
    rw [← zpow_add_one₀ hq]
    congr 1; push_cast; ring
  have hqabcd :
      TauCeti.qPochhammer (a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)) q (j + 1) =
        (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)) *
          TauCeti.qPochhammer ((a * s) * (b * s) * (c * s) * (d * s) * q ^ ((m : ℤ) - 1)) q j := by
    rw [TauCeti.qPochhammer_succ']
    congr 2
    have hm1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
    have hm0 : q ^ (m : ℤ) * q = q ^ (2 : ℕ) * q ^ ((m : ℤ) - 1) := by
      rw [← zpow_add_one₀ hq, ← zpow_natCast q 2, ← zpow_add₀ hq]
      congr 1; push_cast; ring
    rw [hm1, mul_assoc (a * b * c * d), hm0]
    dsimp only [q]
    ring
  have hqq_s : TauCeti.qPochhammer q q (j + 1) = TauCeti.qPochhammer q q j * (1 - q ^ (j + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hab : a * b * q ^ (j + 1) = (a * s) * (b * s) * q ^ j := by dsimp only [q]; ring
  have hac : a * c * q ^ (j + 1) = (a * s) * (c * s) * q ^ j := by dsimp only [q]; ring
  have had : a * d * q ^ (j + 1) = (a * s) * (d * s) * q ^ j := by dsimp only [q]; ring
  have hsub_idx : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ_eq_sub m j
  rw [hqn, hqabcd, hqq_s, hsub_idx, hab, hac, had, askeyWilsonEigenvalue_def]
  have ha_pow : a ^ (-((m + 1 : ℕ) : ℤ)) * a = a ^ (-(m : ℤ)) := by
    rw [← zpow_add_one₀ ha]
    congr 1; push_cast; ring
  have has_pow : (a * s) ^ (-(m : ℤ)) * s ^ (m + 2) = a ^ (-(m : ℤ)) * q := by
    rw [mul_zpow, mul_assoc, show s ^ (m + 2) = s ^ m * s ^ 2 by ring,
      ← mul_assoc (s ^ (-(m : ℤ))), zpow_neg s (m : ℤ), zpow_natCast s m,
      inv_mul_cancel₀ (pow_ne_zero m hs), one_mul]
  have hpre :
      2 * s ^ (m + 2) *
          ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
            (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1))) /
          (1 - q) * (a * s) ^ (-(m : ℤ)) =
        a ^ (-((m + 1 : ℕ) : ℤ)) * a * (-2) * q * (1 - q ^ (-((m + 1 : ℕ) : ℤ))) *
          (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)) / (1 - q) := by
    rw [ha_pow, show 2 * s ^ (m + 2) *
        ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
          (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1))) /
        (1 - q) * (a * s) ^ (-(m : ℤ)) =
      ((a * s) ^ (-(m : ℤ)) * s ^ (m + 2)) * (2 * ((q ^ (-((m + 1 : ℕ) : ℤ)) - 1) *
        (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)))) / (1 - q) by ring, has_pow]
    field_simp [h1q]
    ring
  set M := TauCeti.qPochhammer (q ^ (-(m : ℤ))) q j *
    TauCeti.qPochhammer ((a * s) * (b * s) * (c * s) * (d * s) * q ^ ((m : ℤ) - 1)) q j *
    q ^ j *
    TauCeti.qPochhammer ((a * s) * (b * s) * q ^ j) q (m - j) *
    TauCeti.qPochhammer ((a * s) * (c * s) * q ^ j) q (m - j) *
    TauCeti.qPochhammer ((a * s) * (d * s) * q ^ j) q (m - j)
  set D := TauCeti.qPochhammer q q j
  have hD : D ≠ 0 := hqqj
  rw [hpre]
  have h1qjs : 1 - (s ^ 2) ^ (j + 1) = 1 - q ^ (j + 1) := rfl
  have h1s2q : 1 - s ^ 2 = 1 - q := rfl
  rw [h1qjs, h1s2q]
  have hnum_lhs :
      ((1 - q ^ (-((m + 1 : ℕ) : ℤ))) * TauCeti.qPochhammer (q ^ (-(m : ℤ))) q j *
          ((1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)) *
            TauCeti.qPochhammer ((a * s) * (b * s) * (c * s) * (d * s) * q ^ ((m : ℤ) - 1)) q j) *
          q ^ (j + 1) *
          TauCeti.qPochhammer ((a * s) * (b * s) * q ^ j) q (m - j) *
          TauCeti.qPochhammer ((a * s) * (c * s) * q ^ j) q (m - j) *
          TauCeti.qPochhammer ((a * s) * (d * s) * q ^ j) q (m - j)) =
        (1 - q ^ (-((m + 1 : ℕ) : ℤ))) *
          (1 - a * b * c * d * q ^ (((m + 1 : ℕ) : ℤ) - 1)) * q * M := by
    dsimp only [M]
    rw [pow_succ q j]
    ring
  rw [hnum_lhs]
  field_simp [h1q, hD, h1qj1]

end DifferenceOperator

end Polynomial
