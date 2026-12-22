module

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.Padics.HeightOneSpectrum

/-!
# Admissible Linear Tuples and the Prime $k$-Tuples Conjectures

This module formalizes admissible linear tuples `(a, b)` of integer linear forms
`a_i X + b_i` (`a_i > 0`, `(a_i, b_i)` pairwise distinct, and no fixed prime divisor),
the prime-tuple counting function `primeTupleCount`, the canonical (under standard Lean axioms)
statements of Dickson's conjecture (`DicksonConjecture`) and the Hardy--Littlewood /
Bateman--Horn prime $k$-tuples conjecture (`PrimeKTuplesConjecture`), the equivalence between
unrestricted and nonzero-shift formulations, conditional infinitude consequences (including
arithmetic-progression constraints `D ∣ m`), unconditional base cases for `k = 0` and `k = 1`
(Dirichlet's theorem with the prime number theorem in arithmetic progressions via `TauCeti`), and
explicit counterexamples demonstrating sharpness of both injectivity and fixed-divisor freeness.

Every declaration in this module uses only standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- `PaperLib.PrimeTuples.linearTuplePoly`, `PaperLib.PrimeTuples.linearTuplePoly_def`,
  `PaperLib.PrimeTuples.eval_linearTuplePoly`, `PaperLib.PrimeTuples.evalLinearTuple`,
  `PaperLib.PrimeTuples.evalLinearTuple_def`, `PaperLib.PrimeTuples.evalLinearTuple_apply`,
  `PaperLib.PrimeTuples.evalLinearTuple_eq_eval`: linear tuple polynomials
  `∏ i, (a_i X + b_i)` and evaluation lemmas.
- `PaperLib.PrimeTuples.IsAdmissibleLinearTuple`,
  `PaperLib.PrimeTuples.isAdmissibleLinearTuple_def`,
  `PaperLib.PrimeTuples.isAdmissibleLinearTuple_iff`,
  `PaperLib.PrimeTuples.IsAdmissibleLinearTuple.pos`,
  `PaperLib.PrimeTuples.IsAdmissibleLinearTuple.injective`,
  `PaperLib.PrimeTuples.IsAdmissibleLinearTuple.hasNoFixedPrimeDivisor`,
  `PaperLib.PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat`,
  `PaperLib.PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod`,
  `PaperLib.PrimeTuples.IsAdmissibleLinearTuple.gcd_eq_one`,
  `PaperLib.PrimeTuples.IsAdmissibleLinearTuple.mul_const_of_forall_prime`,
  `PaperLib.PrimeTuples.hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const`: admissibility
  and fixed-divisor equivalences and criteria.
- `PaperLib.PrimeTuples.primeTupleCount`, `PaperLib.PrimeTuples.primeTupleCount_def`,
  `PaperLib.PrimeTuples.primeTupleCount_eq_card_natPrime`,
  `PaperLib.PrimeTuples.primeTupleCount_of_lt_one`,
  `PaperLib.PrimeTuples.primeTupleCount_mono`,
  `PaperLib.PrimeTuples.pos_and_prime_iff_pos_and_natAbs_prime`: prime-tuple counting function
  and basic API.
- `PaperLib.PrimeTuples.DicksonConjecture`, `PaperLib.PrimeTuples.dicksonConjecture_def`,
  `PaperLib.PrimeTuples.dicksonConjecture_iff`, `PaperLib.PrimeTuples.PrimeKTuplesConjecture`,
  `PaperLib.PrimeTuples.primeKTuplesConjecture_def`,
  `PaperLib.PrimeTuples.primeKTuplesConjecture_iff`,
  `PaperLib.PrimeTuples.primeKTuplesConjecture_iff_pos_and_forall_ne_zero`,
  `PaperLib.PrimeTuples.PrimeKTuplesConjecture.infinite_of_isAdmissibleLinearTuple`,
  `PaperLib.PrimeTuples.PrimeKTuplesConjecture.dicksonConjecture`,
  `PaperLib.PrimeTuples.PrimeKTuplesConjecture.infinite_dvd_of_isAdmissibleLinearTuple`:
  canonical open conjectures, shift-invariance equivalence, and conditional consequences.
- `PaperLib.PrimeTuples.satisfiesPrimeTupleAsymptotic_fin_zero`,
  `PaperLib.PrimeTuples.satisfiesPrimeTupleAsymptotic_fin_one`,
  `PaperLib.PrimeTuples.not_exists_primeTuple_asymptotic_duplicate`,
  `PaperLib.PrimeTuples.not_hasNoFixedPrimeDivisor_two_two_one_two`,
  `PaperLib.PrimeTuples.primeTupleCount_two_two_one_two_eq_zero`,
  `PaperLib.PrimeTuples.primeTupleCount_two_two_one_two_le_one`,
  `PaperLib.PrimeTuples.not_exists_primeTuple_asymptotic_fixed_divisor`: unconditional
  `k = 0, 1` asymptotics and sharpness witnesses.

## References

* Sridhar Tamilvanan, Subramani Muthukrishnan, *A new characterization for the Lucas-Carmichael
  Integers and sums of base-$p$ digits*, arXiv:2311.08012 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Asymptotics Filter Polynomial
open scoped NumberField Topology

namespace PaperLib.PrimeTuples

/-! ### 1. Linear Tuple Polynomials and Admissibility -/

/-- The integer polynomial `∏ i, (a i * X + b i)` associated to a tuple of linear forms
`m ↦ a i * m + b i`. -/
@[expose] noncomputable def linearTuplePoly {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) : ℤ[X] :=
  ∏ i, (C (a i : ℤ) * X + C (b i))

/-- Definitional equality for `PaperLib.PrimeTuples.linearTuplePoly`. -/
lemma linearTuplePoly_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :
    linearTuplePoly a b = ∏ i, (C (a i : ℤ) * X + C (b i)) :=
  rfl

/-- Evaluation of `linearTuplePoly a b` at an integer `m : ℤ`. -/
@[simp, grind =]
theorem eval_linearTuplePoly {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m : ℤ) :
    (linearTuplePoly a b).eval m = ∏ i, ((a i : ℤ) * m + b i) := by
  rw [linearTuplePoly_def, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Direct product evaluation of the linear tuple `(a, b)` at a natural number `m`. -/
@[expose] def evalLinearTuple {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m : ℕ) : ℤ :=
  ∏ i, ((a i : ℤ) * (m : ℤ) + b i)

/-- Definitional equality for `PaperLib.PrimeTuples.evalLinearTuple`. -/
lemma evalLinearTuple_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m : ℕ) :
    evalLinearTuple a b m = ∏ i, ((a i : ℤ) * (m : ℤ) + b i) :=
  rfl

/-- Product evaluation of `evalLinearTuple a b m`. -/
@[simp, grind =]
theorem evalLinearTuple_apply {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m : ℕ) :
    evalLinearTuple a b m = ∏ i, ((a i : ℤ) * (m : ℤ) + b i) :=
  rfl

/-- Comparison between `evalLinearTuple a b m` and `(linearTuplePoly a b).eval (m : ℤ)`. -/
@[grind =]
theorem evalLinearTuple_eq_eval {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (m : ℕ) :
    evalLinearTuple a b m = (linearTuplePoly a b).eval (m : ℤ) := by
  simp [evalLinearTuple]

/-- A `k`-tuple of integer linear forms `(a i, b i)` is *admissible* if every leading coefficient
`a i` is strictly positive, the pairs `(a i, b i)` are pairwise distinct, and the product
polynomial `linearTuplePoly a b` has no fixed prime divisor. -/
@[expose] def IsAdmissibleLinearTuple {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) : Prop :=
  (∀ i, 0 < a i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b)

/-- Definitional equality for `PaperLib.PrimeTuples.IsAdmissibleLinearTuple`. -/
lemma isAdmissibleLinearTuple_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :
    IsAdmissibleLinearTuple a b =
      ((∀ i, 0 < a i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
        PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b)) :=
  rfl

/-- Unfolding characterization of `PaperLib.PrimeTuples.IsAdmissibleLinearTuple`. -/
@[grind =]
theorem isAdmissibleLinearTuple_iff {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} :
    IsAdmissibleLinearTuple a b ↔
      (∀ i, 0 < a i) ∧ Function.Injective (fun i ↦ (a i, b i)) ∧
        PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) :=
  Iff.rfl

/-- Leading-coefficient positivity extracted from `IsAdmissibleLinearTuple`. -/
theorem IsAdmissibleLinearTuple.pos {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple a b) : ∀ i, 0 < a i :=
  h.1

/-- Distinctness of linear forms extracted from `IsAdmissibleLinearTuple`. -/
theorem IsAdmissibleLinearTuple.injective {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple a b) : Function.Injective (fun i ↦ (a i, b i)) :=
  h.2.1

/-- Fixed-divisor freeness extracted from `IsAdmissibleLinearTuple`. -/
theorem IsAdmissibleLinearTuple.hasNoFixedPrimeDivisor {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple a b) :
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) :=
  h.2.2

/-- Characterization of fixed-prime-divisor freeness of `linearTuplePoly a b` by non-divisibility
witnesses `m ≥ 1` for every prime `p`. -/
theorem hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat {k : ℕ} (a : Fin k → ℕ)
    (b : Fin k → ℤ) :
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) ↔
      ∀ p : ℕ, p.Prime → ∃ m : ℕ, 1 ≤ m ∧ ¬ ((p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i)) := by
  rw [PaperLib.Polynomial.hasNoFixedPrimeDivisor_iff_forall_prime_nat]
  simp only [eval_linearTuplePoly]

private lemma map_eval_linearTuplePoly_zmod {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (p : ℕ)
    (r : ZMod p) :
    ((linearTuplePoly a b).map (Int.castRingHom (ZMod p))).eval r =
      ∏ i, ((a i : ZMod p) * r + (b i : ZMod p)) := by
  rw [linearTuplePoly_def, Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Characterization of fixed-prime-divisor freeness of `linearTuplePoly a b` modulo primes:
for every prime `p`, some residue `r : ZMod p` misses all linear factors modulo `p`. -/
theorem hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) ↔
      ∀ p : ℕ, p.Prime → ∃ r : ZMod p, ∀ i, (a i : ZMod p) * r + (b i : ZMod p) ≠ 0 := by
  rw [PaperLib.Polynomial.hasNoFixedPrimeDivisor_iff_zmod]
  refine forall₂_congr fun p hp ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  refine exists_congr fun r ↦ ?_
  rw [map_eval_linearTuplePoly_zmod, Finset.prod_ne_zero_iff]
  simp

/-- In an admissible linear tuple `(a, b)`, each linear form `a i * X + b i` has coprime
coefficients `Int.gcd (a i : ℤ) (b i) = 1`. -/
theorem IsAdmissibleLinearTuple.gcd_eq_one {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (h : IsAdmissibleLinearTuple a b) (i : Fin k) : Int.gcd (a i : ℤ) (b i) = 1 := by
  set d := Int.gcd (a i : ℤ) (b i)
  by_contra hd1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hpa : (p : ℤ) ∣ (a i : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_left (a i : ℤ) (b i))
  have hpb : (p : ℤ) ∣ b i :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (Int.gcd_dvd_right (a i : ℤ) (b i))
  obtain ⟨m, -, hm⟩ :=
    (hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat a b).mp
      h.hasNoFixedPrimeDivisor p hp
  exact hm (dvd_trans (dvd_add (dvd_mul_of_dvd_left hpa _) hpb)
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

/-- Arithmetic-progression dilation criterion for `IsAdmissibleLinearTuple`: scaling the leading
coefficients of a positive injective tuple `(a, b)` by a positive integer `D` produces an
admissible tuple whenever no prime divides all values `∏ i, ((D * a i : ℤ) * m + b i)`. -/
theorem IsAdmissibleLinearTuple.mul_const_of_forall_prime {k : ℕ} {a : Fin k → ℕ}
    {b : Fin k → ℤ} (ha : ∀ i, 0 < a i) (hinj : Function.Injective (fun i ↦ (a i, b i)))
    {D : ℕ} (hD : 0 < D)
    (hprime : ∀ p : ℕ, p.Prime →
      ∃ m : ℕ, 1 ≤ m ∧ ¬ ((p : ℤ) ∣ ∏ i, (((D * a i : ℕ) : ℤ) * (m : ℤ) + b i))) :
    IsAdmissibleLinearTuple (fun i ↦ D * a i) b := by
  refine ⟨fun i ↦ Nat.mul_pos hD (ha i), fun i j hij ↦ ?_, ?_⟩
  · simp only [Prod.mk.injEq] at hij
    exact hinj (Prod.ext (Nat.eq_of_mul_eq_mul_left hD hij.1) hij.2)
  · exact (hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat _ _).mpr hprime

/-- Finite-prime criterion for fixed-divisor freeness: if every prime `p` dividing the constant
term `∏ i, b i` has a non-divisibility witness `m ≥ 1`, then `linearTuplePoly a b` has no fixed
prime divisor (since for any prime `p ∤ ∏ i, b i`, the choice `m = p` works automatically). -/
theorem hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const {k : ℕ} (a : Fin k → ℕ)
    (b : Fin k → ℤ)
    (h : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ ∏ i, b i) →
      ∃ m : ℕ, 1 ≤ m ∧ ¬ ((p : ℤ) ∣ ∏ i, ((a i : ℤ) * (m : ℤ) + b i))) :
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) := by
  rw [hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat]
  intro p hp
  by_cases hdvd : (p : ℤ) ∣ ∏ i, b i
  · exact h p hp hdvd
  · refine ⟨p, hp.one_le, fun hd ↦ hdvd ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
    have heq :
        ((∏ i : Fin k, ((a i : ℤ) * (p : ℤ) + b i) : ℤ) : ZMod p) =
          ((∏ i : Fin k, b i : ℤ) : ZMod p) := by
      simp only [Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, mul_zero, zero_add]
    rwa [← heq]

/-! ### 2. Prime Tuple Counting Function and Open Conjectures -/

/-- Number of positive integers `1 ≤ m ≤ x` such that `a i * m + b i` is a positive prime integer
for every `i : Fin k`. -/
@[expose] noncomputable def primeTupleCount {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (x : ℝ) : ℕ :=
  have := Classical.propDecidable
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦
    ∀ i : Fin k, 0 < (a i : ℤ) * (m : ℤ) + b i ∧ Prime ((a i : ℤ) * (m : ℤ) + b i))).card

/-- Definitional equality for `PaperLib.PrimeTuples.primeTupleCount`. -/
lemma primeTupleCount_def {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (x : ℝ) :
    primeTupleCount a b x =
      (have := Classical.propDecidable
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦
        ∀ i : Fin k, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
          Prime ((a i : ℤ) * (m : ℤ) + b i))).card) :=
  rfl

/-- Characterization of positive prime integers via `Nat.Prime z.natAbs`. -/
theorem pos_and_prime_iff_pos_and_natAbs_prime (z : ℤ) :
    (0 < z ∧ Prime z) ↔ (0 < z ∧ z.natAbs.Prime) :=
  and_congr_right fun _ ↦ Int.prime_iff_natAbs_prime

/-- Explicit natural-prime filter formula for `primeTupleCount`. -/
theorem primeTupleCount_eq_card_natPrime {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (x : ℝ) :
    primeTupleCount a b x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦
        ∀ i : Fin k, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
          ((a i : ℤ) * (m : ℤ) + b i).natAbs.Prime)).card := by
  classical
  rw [primeTupleCount_def]
  apply congrArg Finset.card
  ext m
  simp [pos_and_prime_iff_pos_and_natAbs_prime]

/-- Vanishing of `primeTupleCount` for `x < 1`. -/
@[simp]
theorem primeTupleCount_of_lt_one {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {x : ℝ}
    (hx : x < 1) : primeTupleCount a b x = 0 := by
  rw [primeTupleCount_eq_card_natPrime, Nat.floor_eq_zero.mpr hx]
  simp

/-- Monotonicity of `primeTupleCount` in the threshold `x`. -/
theorem primeTupleCount_mono {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) {x y : ℝ}
    (hxy : x ≤ y) : primeTupleCount a b x ≤ primeTupleCount a b y := by
  rw [primeTupleCount_eq_card_natPrime, primeTupleCount_eq_card_natPrime]
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)))

/-- **Dickson's Conjecture** (L. E. Dickson, *Messenger of Math.* 33 (1904), 155--161):
for any finite tuple of integer linear forms `a i * X + b i` with `a i > 0` whose product
polynomial has no fixed prime divisor, there are infinitely many positive integers `m ≥ 1` at
which all forms take positive prime values simultaneously. -/
@[expose] def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
    (∀ i, 0 < a i) → PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) →
      {m : ℕ | 1 ≤ m ∧ ∀ i, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
        Prime ((a i : ℤ) * (m : ℤ) + b i)}.Infinite

/-- Definitional equality for `PaperLib.PrimeTuples.DicksonConjecture`. -/
lemma dicksonConjecture_def :
    DicksonConjecture =
      (∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
        (∀ i, 0 < a i) → PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) →
          {m : ℕ | 1 ≤ m ∧ ∀ i, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
            Prime ((a i : ℤ) * (m : ℤ) + b i)}.Infinite) :=
  rfl

/-- Unfolding characterization of `PaperLib.PrimeTuples.DicksonConjecture`. -/
@[grind =]
theorem dicksonConjecture_iff :
    DicksonConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
        (∀ i, 0 < a i) → PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a b) →
          {m : ℕ | 1 ≤ m ∧ ∀ i, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
            Prime ((a i : ℤ) * (m : ℤ) + b i)}.Infinite :=
  Iff.rfl

/-- **Prime `k`-Tuples Conjecture** (G. H. Hardy and J. E. Littlewood, *Acta Math.* 44 (1923),
1--70; P. T. Bateman and R. A. Horn, *Math. Comp.* 16 (1962), 363--367; S. S. Wagstaff, Jr.,
*Integers* 22 (2022)):
for every admissible linear `k`-tuple `(a, b)`, there exists a positive constant `c > 0` such that
`primeTupleCount a b x ~ c * x / (Real.log x) ^ k` as `x → ∞`. -/
@[expose] def PrimeKTuplesConjecture : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
    IsAdmissibleLinearTuple a b →
      ∃ c : ℝ, 0 < c ∧
        (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
          (fun x : ℝ ↦ c * x / (Real.log x) ^ k)

/-- Definitional equality for `PaperLib.PrimeTuples.PrimeKTuplesConjecture`. -/
lemma primeKTuplesConjecture_def :
    PrimeKTuplesConjecture =
      (∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
        IsAdmissibleLinearTuple a b →
          ∃ c : ℝ, 0 < c ∧
            (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
              (fun x : ℝ ↦ c * x / (Real.log x) ^ k)) :=
  rfl

/-- Unfolding characterization of `PaperLib.PrimeTuples.PrimeKTuplesConjecture`. -/
@[grind =]
theorem primeKTuplesConjecture_iff :
    PrimeKTuplesConjecture ↔
      ∀ (k : ℕ) (a : Fin k → ℕ) (b : Fin k → ℤ),
        IsAdmissibleLinearTuple a b →
          ∃ c : ℝ, 0 < c ∧
            (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
              (fun x : ℝ ↦ c * x / (Real.log x) ^ k) :=
  Iff.rfl

private lemma tendsto_div_log_pow_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x / (Real.log x) ^ k) atTop atTop := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact tendsto_id.congr fun x ↦ by simp
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hinv : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
    have hlog := (isLittleO_log_rpow_atTop hinv).tendsto_div_nhds_zero
    have hpow : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (k : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
      simpa [zero_pow hk] using hlog.pow k
    have hpow_eq : Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝 0) := by
      refine hpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_pow, ← Real.rpow_natCast (x ^ (k : ℝ)⁻¹) k, ← Real.rpow_mul hx.le,
        inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    have hwithin :
        Tendsto (fun x : ℝ ↦ (Real.log x) ^ k / x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow_eq
        (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          exact div_pos (pow_pos (Real.log_pos hx) k) (by linarith))
    exact hwithin.inv_tendsto_nhdsGT_zero.congr fun _ ↦ inv_div _ _

private lemma tendsto_div_zero_of_abs_le_const {f g : ℝ → ℝ} (B x₀ : ℝ)
    (hg : Tendsto g atTop atTop) (hbd : ∀ x : ℝ, x₀ ≤ x → |f x| ≤ B) :
    Tendsto (fun x : ℝ ↦ f x / g x) atTop (𝓝 0) := by
  have hupp : Tendsto (fun x : ℝ ↦ max B 0 / g x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  have hlow : Tendsto (fun x : ℝ ↦ -(max B 0 / g x)) atTop (𝓝 0) := by
    simpa using hupp.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop x₀, hg.eventually_gt_atTop 0] with x hx hgx
  · rw [← neg_div]
    exact div_le_div_of_nonneg_right
      (neg_le.mp ((le_abs_self (-f x)).trans
        (by rw [abs_neg]; exact (hbd x hx).trans (le_max_left B 0))))
      hgx.le
  · exact div_le_div_of_nonneg_right
      ((le_abs_self (f x)).trans ((hbd x hx).trans (le_max_left B 0))) hgx.le

private lemma isEquivalent_of_abs_sub_le_const {f₁ f₂ g : ℝ → ℝ} (B x₀ : ℝ)
    (hg : Tendsto g atTop atTop) (hf₂ : f₂ ~[atTop] g)
    (hbd : ∀ x : ℝ, x₀ ≤ x → |f₁ x - f₂ x| ≤ B) :
    f₁ ~[atTop] g := by
  have hne : ∀ᶠ x in atTop, g x ≠ 0 :=
    (hg.eventually_gt_atTop 0).mono fun _ h ↦ h.ne'
  have h₂ : Tendsto (f₂ / g) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp hf₂
  have herr : Tendsto (fun x : ℝ ↦ (f₁ x - f₂ x) / g x) atTop (𝓝 0) :=
    tendsto_div_zero_of_abs_le_const B x₀ hg hbd
  have hsum : Tendsto (fun x : ℝ ↦ (f₂ / g) x + (f₁ x - f₂ x) / g x) atTop (𝓝 (1 + 0)) :=
    h₂.add herr
  rw [add_zero] at hsum
  refine (isEquivalent_iff_tendsto_one hne).mpr (hsum.congr fun x ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [← add_div, add_sub_cancel]

private lemma isEquivalent_linear_shift_div_log_pow (k : ℕ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    (fun x : ℝ ↦ (α * x + β) / (Real.log (α * x + β)) ^ k) ~[atTop]
      (fun x : ℝ ↦ α * x / (Real.log x) ^ k) := by
  have hy : Tendsto (fun x : ℝ ↦ α * x + β) atTop atTop :=
    (tendsto_id.const_mul_atTop hα).atTop_add tendsto_const_nhds
  have hratio : Tendsto (fun x : ℝ ↦ (α * x + β) / (α * x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + β / (α * x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hα))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hα.ne', hx.ne']
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (α * x + β) / Real.log x) atTop (𝓝 1) := by
    have h_ax : Tendsto (fun x : ℝ ↦ Real.log (α * x) / Real.log x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) + Real.log α / Real.log x) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [Real.log_mul hα.ne' (by linarith), add_div, div_self (Real.log_pos hx).ne', add_comm]
    have h_log_q : Tendsto (fun x : ℝ ↦ Real.log ((α * x + β) / (α * x))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    have h_rem :
        Tendsto (fun x : ℝ ↦ Real.log ((α * x + β) / (α * x)) / Real.log x) atTop (𝓝 0) :=
      h_log_q.div_atTop Real.tendsto_log_atTop
    have hlog_add :
        Tendsto (fun x : ℝ ↦ Real.log (α * x) / Real.log x +
          Real.log ((α * x + β) / (α * x)) / Real.log x) atTop (𝓝 (1 + 0)) :=
      h_ax.add h_rem
    rw [add_zero] at hlog_add
    refine hlog_add.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hy.eventually_gt_atTop 0] with x hx hyx
    have hax0 : α * x ≠ 0 := (mul_pos hα (by linarith)).ne'
    rw [← add_div, ← Real.log_mul hax0 (div_pos hyx (mul_pos hα (by linarith))).ne',
      mul_div_cancel₀ _ hax0]
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (mul_pos hα (by linarith)) (pow_pos (Real.log_pos hx) k)).ne'
  · have hlog_inv :
        Tendsto (fun x : ℝ ↦ (Real.log x / Real.log (α * x + β)) ^ k) atTop (𝓝 1) := by
      simpa using ((hlog.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _).pow k
    have hlim :
        Tendsto (fun x : ℝ ↦
          ((α * x + β) / (α * x)) * (Real.log x / Real.log (α * x + β)) ^ k) atTop (𝓝 1) := by
      simpa using hratio.mul hlog_inv
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hy.eventually_gt_atTop 1] with x hx hyx
    dsimp only [Pi.div_apply]
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hlogy : Real.log (α * x + β) ≠ 0 := (Real.log_pos hyx).ne'
    have : α * x ≠ 0 := (mul_pos hα (by linarith)).ne'
    rw [div_pow]
    field_simp

/-- Unconditional `k = 0` base case: for an empty tuple, `primeTupleCount a b x = ⌊x⌋₊` for
`x ≥ 1`, hence `primeTupleCount a b x ~ 1 * x / (Real.log x) ^ 0` as `x → ∞`. -/
theorem satisfiesPrimeTupleAsymptotic_fin_zero (a : Fin 0 → ℕ) (b : Fin 0 → ℤ) :
    (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ (1 : ℝ) * x / (Real.log x) ^ 0) := by
  have hcnt : ∀ x : ℝ, 1 ≤ x → primeTupleCount a b x = ⌊x⌋₊ := fun x _ ↦ by
    rw [primeTupleCount_eq_card_natPrime]
    have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦
        ∀ i : Fin 0, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
          ((a i : ℤ) * (m : ℤ) + b i).natAbs.Prime) = Finset.Icc 1 ⌊x⌋₊ := by
      ext m
      simp
    rw [hfilt, Nat.card_Icc]
    omega
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simpa using hx.ne'
  · have hlow : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (1 : ℝ) / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (1 : ℝ) / x) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    · dsimp only [Pi.div_apply]
      have hx0 : 0 < x := by linarith
      rw [hcnt x hx, pow_zero, div_one, one_mul]
      have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have hsub : (1 : ℝ) - (1 : ℝ) / x = (x - 1) / x := by
        rw [sub_div, div_self hx0.ne']
      rw [hsub]
      exact ((div_lt_div_iff_of_pos_right hx0).mpr hlt).le
    · dsimp only [Pi.div_apply]
      have hx0 : 0 < x := by linarith
      rw [hcnt x hx, pow_zero, div_one, one_mul]
      exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)

/-- Equivalence between the unrestricted `PrimeKTuplesConjecture` and its restriction to
`1 ≤ k` with nonzero constant shifts `∀ i, b i ≠ 0`. -/
theorem primeKTuplesConjecture_iff_pos_and_forall_ne_zero :
    PrimeKTuplesConjecture ↔
      ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin k → ℕ) (b : Fin k → ℤ),
        (∀ i, b i ≠ 0) → IsAdmissibleLinearTuple a b →
          ∃ c : ℝ, 0 < c ∧
            (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
              (fun x : ℝ ↦ c * x / (Real.log x) ^ k) := by
  constructor
  · intro hPKT k _ a b _ hadm
    exact hPKT k a b hadm
  · intro hpos k a b hadm
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨1, zero_lt_one, satisfiesPrimeTupleAsymptotic_fin_zero a b⟩
    · set M : ℕ := Finset.univ.sup (fun i : Fin k ↦ (b i).natAbs) + 1
      let b' : Fin k → ℤ := fun i ↦ (a i : ℤ) * (M : ℤ) + b i
      have hb'_pos : ∀ i, 0 < b' i := fun i ↦ by
        have hsup : (b i).natAbs ≤ Finset.univ.sup (fun j : Fin k ↦ (b j).natAbs) :=
          Finset.le_sup (f := fun j : Fin k ↦ (b j).natAbs) (Finset.mem_univ i)
        have hM_gt : (b i).natAbs < M := Nat.lt_succ_of_le hsup
        have hbi : -(b i) ≤ ((b i).natAbs : ℤ) := by
          have h1 := Int.le_natAbs (a := -b i)
          rw [Int.natAbs_neg] at h1
          exact h1
        have ha1 : (1 : ℤ) ≤ (a i : ℤ) := Int.ofNat_le.mpr (hadm.pos i)
        have hM1 : (M : ℤ) ≤ (a i : ℤ) * (M : ℤ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg M) ha1
        have : ((b i).natAbs : ℤ) < (M : ℤ) := by exact_mod_cast hM_gt
        dsimp [b']
        omega
      have hadm' : IsAdmissibleLinearTuple a b' := by
        refine ⟨hadm.pos, fun i j hij ↦ ?_, ?_⟩
        · simp only [Prod.mk.injEq, b'] at hij
          refine hadm.injective (Prod.ext hij.1 ?_)
          rw [hij.1] at hij
          linarith
        · rw [hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod]
          intro p hp
          obtain ⟨r, hr⟩ :=
            (hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod a b).mp
              hadm.hasNoFixedPrimeDivisor p hp
          refine ⟨r - (M : ZMod p), fun i ↦ ?_⟩
          have heq : (a i : ZMod p) * (r - (M : ZMod p)) + (b' i : ZMod p) =
              (a i : ZMod p) * r + (b i : ZMod p) := by
            simp only [b', Int.cast_add, Int.cast_mul, Int.cast_natCast]
            ring
          rw [heq]
          exact hr i
      obtain ⟨c, hc_pos, hequiv'⟩ := hpos k hk_pos a b' (fun i ↦ (hb'_pos i).ne') hadm'
      refine ⟨c, hc_pos, ?_⟩
      have hcount_diff : ∀ x : ℝ, (M : ℝ) + 1 ≤ x →
          |(primeTupleCount a b x : ℝ) - (primeTupleCount a b' (x - M) : ℝ)| ≤ (M : ℝ) := by
        intro x hx
        let Q : ℕ → Prop := fun m ↦
          ∀ i : Fin k, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
            ((a i : ℤ) * (m : ℤ) + b i).natAbs.Prime
        let Q' : ℕ → Prop := fun m' ↦
          ∀ i : Fin k, 0 < (a i : ℤ) * (m' : ℤ) + b' i ∧
            ((a i : ℤ) * (m' : ℤ) + b' i).natAbs.Prime
        have hQ_shift : ∀ m' : ℕ, Q' m' ↔ Q (m' + M) := fun m' ↦ by
          refine forall_congr' fun i ↦ ?_
          have heq : (a i : ℤ) * ((m' + M : ℕ) : ℤ) + b i = (a i : ℤ) * (m' : ℤ) + b' i := by
            simp only [b', Nat.cast_add]
            ring
          rw [heq]
        have hM_le_floor : M ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
        have hsplit : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 M ∪ Finset.Icc (M + 1) ⌊x⌋₊ := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_union]
          exact ⟨fun ⟨h1, h2⟩ ↦ by
            by_cases hmM : m ≤ M
            · exact Or.inl ⟨h1, hmM⟩
            · exact Or.inr ⟨Nat.lt_of_not_le hmM, h2⟩,
            fun h ↦ h.elim (fun ⟨h1, hmM⟩ ↦ ⟨h1, hmM.trans hM_le_floor⟩)
              (fun ⟨h1, h2⟩ ↦ ⟨(Nat.le_add_left 1 M).trans h1, h2⟩)⟩
        have hcard_eq :
            primeTupleCount a b' (x - M) = ((Finset.Icc (M + 1) ⌊x⌋₊).filter Q).card := by
          rw [primeTupleCount_eq_card_natPrime]
          refine Finset.card_bij (fun m' _ ↦ m' + M) ?_ ?_ ?_
          · intro m' hm'
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm' ⊢
            have hm'x : (m' : ℝ) ≤ x - M :=
              (Nat.cast_le.mpr hm'.1.2).trans (Nat.floor_le (by linarith))
            exact ⟨⟨(by rw [Nat.add_comm] : M + 1 = 1 + M) ▸ Nat.add_le_add_right hm'.1.1 M,
              Nat.le_floor (by push_cast; linarith)⟩, (hQ_shift m').mp hm'.2⟩
          · intro m₁ _ m₂ _ h
            exact Nat.add_right_cancel h
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_Icc] at hm
            have hmM : M < m := hm.1.1
            refine ⟨m - M, ?_, Nat.sub_add_cancel hmM.le⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hmx : (m : ℝ) ≤ x :=
              (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))
            refine ⟨⟨Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hm.1.1),
              Nat.le_floor ?_⟩, (hQ_shift (m - M)).mpr ?_⟩
            · rw [Nat.cast_sub hmM.le]
              linarith
            · rw [Nat.sub_add_cancel hmM.le]
              exact hm.2
        have hcard_le : primeTupleCount a b x ≤
            ((Finset.Icc 1 M).filter Q).card + primeTupleCount a b' (x - M) := by
          rw [primeTupleCount_eq_card_natPrime]
          change ((Finset.Icc 1 ⌊x⌋₊).filter Q).card ≤ _
          rw [hsplit, Finset.filter_union, hcard_eq]
          exact Finset.card_union_le _ _
        have hcard_ge : primeTupleCount a b' (x - M) ≤ primeTupleCount a b x := by
          rw [hcard_eq, primeTupleCount_eq_card_natPrime]
          exact Finset.card_le_card (Finset.filter_subset_filter _
            (Finset.Icc_subset_Icc_left (Nat.le_add_left 1 M)))
        have hhead_le : ((Finset.Icc 1 M).filter Q).card ≤ M :=
          (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
        rw [abs_le]
        constructor
        · have : (primeTupleCount a b' (x - M) : ℝ) ≤ (primeTupleCount a b x : ℝ) := by
            exact_mod_cast hcard_ge
          linarith [Nat.cast_nonneg (α := ℝ) M]
        · have : (primeTupleCount a b x : ℝ) ≤ (M : ℝ) + (primeTupleCount a b' (x - M) : ℝ) := by
            exact_mod_cast hcard_le.trans (Nat.add_le_add_right hhead_le _)
          linarith
      let g : ℝ → ℝ := fun x ↦ c * x / (Real.log x) ^ k
      have hg_atTop : Tendsto g atTop atTop :=
        ((tendsto_div_log_pow_atTop k).const_mul_atTop hc_pos).congr fun x ↦ by
          dsimp [g]
          ring
      have hshift_tendsto : Tendsto (fun x : ℝ ↦ x - (M : ℝ)) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hcnt'_equiv :
          (fun x : ℝ ↦ (primeTupleCount a b' (x - M) : ℝ)) ~[atTop]
            (fun x : ℝ ↦ g (x - M)) :=
        hequiv'.comp_tendsto hshift_tendsto
      have hg_shift : (fun x : ℝ ↦ g (x - M)) ~[atTop] g := by
        have h1 := isEquivalent_linear_shift_div_log_pow k zero_lt_one (-(M : ℝ))
        have h2 := (IsEquivalent.refl (u := fun _ : ℝ ↦ c)).mul h1
        refine (h2.congr_left ?_).congr_right ?_
        · filter_upwards with x
          dsimp [g]
          rw [one_mul, ← sub_eq_add_neg]
          ring
        · filter_upwards with x
          dsimp [g]
          ring
      exact isEquivalent_of_abs_sub_le_const (M : ℝ) ((M : ℝ) + 1) hg_atTop
        (hcnt'_equiv.trans hg_shift) hcount_diff

/-- Conditional consequence: `PrimeKTuplesConjecture` implies infinitely many `m ≥ 1` at which
every form in an admissible linear tuple `(a, b)` takes a positive prime value. -/
theorem PrimeKTuplesConjecture.infinite_of_isAdmissibleLinearTuple
    (hPKT : PrimeKTuplesConjecture) {k : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (hadm : IsAdmissibleLinearTuple a b) :
    {m : ℕ | 1 ≤ m ∧ ∀ i, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
      Prime ((a i : ℤ) * (m : ℤ) + b i)}.Infinite := by
  obtain ⟨c, hc_pos, hequiv⟩ := hPKT k a b hadm
  let g : ℝ → ℝ := fun x ↦ c * x / (Real.log x) ^ k
  have hg_atTop : Tendsto g atTop atTop :=
    ((tendsto_div_log_pow_atTop k).const_mul_atTop hc_pos).congr fun x ↦ by
      dsimp [g]
      ring
  have hcnt_atTop : Tendsto (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) atTop atTop := by
    have hratio : Tendsto ((fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) / g) atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one
        (hg_atTop.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')).mp hequiv
    refine (Tendsto.pos_mul_atTop zero_lt_one hratio hg_atTop).congr' ?_
    filter_upwards [hg_atTop.eventually_gt_atTop 0] with x hx
    dsimp only [Pi.div_apply]
    exact div_mul_cancel₀ _ hx.ne'
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let F : Finset ℕ := hfin.toFinset
  obtain ⟨x, hx⟩ := eventually_atTop.mp (hcnt_atTop.eventually_gt_atTop (F.card : ℝ))
  have hle : primeTupleCount a b x ≤ F.card := by
    rw [primeTupleCount_eq_card_natPrime]
    refine Finset.card_le_card fun m hm ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact hfin.mem_toFinset.mpr ⟨hm.1.1, fun i ↦
      (pos_and_prime_iff_pos_and_natAbs_prime _).mpr (hm.2 i)⟩
  have hle_real : (primeTupleCount a b x : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hle
  linarith [hx x le_rfl]

/-- Conditional consequence: the quantitative `PrimeKTuplesConjecture` implies the qualitative
`DicksonConjecture` (by deduplicating repeated linear forms `(a i, b i)`). -/
theorem PrimeKTuplesConjecture.dicksonConjecture (hPKT : PrimeKTuplesConjecture) :
    DicksonConjecture := by
  classical
  intro k a b ha hnd
  let S : Finset (ℕ × ℤ) := Finset.univ.image (fun i : Fin k ↦ (a i, b i))
  let k' : ℕ := S.card
  let e : Fin k' ≃ S := S.equivFin.symm
  let a' : Fin k' → ℕ := fun j ↦ (e j).val.1
  let b' : Fin k' → ℤ := fun j ↦ (e j).val.2
  have hj_mem : ∀ j : Fin k', ∃ i : Fin k, (a i, b i) = (a' j, b' j) := fun j ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (e j).property
    exact ⟨i, hi⟩
  have hadm' : IsAdmissibleLinearTuple a' b' := by
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hij ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hj_mem j
      have hai : a i = a' j := congrArg Prod.fst hi
      rw [← hai]
      exact ha i
    · simp only [Prod.mk.injEq] at hij
      exact e.injective (Subtype.ext (Prod.ext hij.1 hij.2))
    · rw [hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod]
      intro p hp
      obtain ⟨r, hr⟩ :=
        (hasNoFixedPrimeDivisor_linearTuplePoly_iff_zmod a b).mp hnd p hp
      refine ⟨r, fun j ↦ ?_⟩
      obtain ⟨i, hi⟩ := hj_mem j
      have hai : a i = a' j := congrArg Prod.fst hi
      have hbi : b i = b' j := congrArg Prod.snd hi
      rw [← hai, ← hbi]
      exact hr i
  refine (hPKT.infinite_of_isAdmissibleLinearTuple hadm').mono ?_
  rintro m ⟨hm1, hm'⟩
  refine ⟨hm1, fun i ↦ ?_⟩
  have hmem : (a i, b i) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  let j : Fin k' := e.symm ⟨(a i, b i), hmem⟩
  have hej : (e j).val = (a i, b i) := by
    simp [j]
  have haj : a' j = a i := congrArg Prod.fst hej
  have hbj : b' j = b i := congrArg Prod.snd hej
  rw [← haj, ← hbj]
  exact hm' j

/-- Conditional consequence: if `(fun i ↦ D * a i, b)` is admissible with `0 < D`, then
`PrimeKTuplesConjecture` yields infinitely many `m ≥ 1` with `D ∣ m` such that all values
`a i * m + b i` are positive primes. -/
theorem PrimeKTuplesConjecture.infinite_dvd_of_isAdmissibleLinearTuple
    (hPKT : PrimeKTuplesConjecture) {k D : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (hD : 0 < D) (hadm : IsAdmissibleLinearTuple (fun i ↦ D * a i) b) :
    {m : ℕ | 1 ≤ m ∧ D ∣ m ∧ ∀ i, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
      Prime ((a i : ℤ) * (m : ℤ) + b i)}.Infinite := by
  have hinf := hPKT.infinite_of_isAdmissibleLinearTuple hadm
  have himg : ((fun n : ℕ ↦ D * n) ''
      {n : ℕ | 1 ≤ n ∧ ∀ i, 0 < ((D * a i : ℕ) : ℤ) * (n : ℤ) + b i ∧
        Prime (((D * a i : ℕ) : ℤ) * (n : ℤ) + b i)}).Infinite :=
    hinf.image (fun x _ y _ h ↦ mul_left_cancel₀ hD.ne' h)
  refine himg.mono ?_
  rintro m ⟨n, ⟨hn1, hn_prime⟩, rfl⟩
  refine ⟨Nat.mul_pos hD hn1, dvd_mul_right D n, fun i ↦ ?_⟩
  have heq : (a i : ℤ) * ((D * n : ℕ) : ℤ) + b i =
      ((D * a i : ℕ) : ℤ) * (n : ℤ) + b i := by
    push_cast
    ring
  rw [heq]
  exact hn_prime i

/-! ### 3. Unconditional `k = 1` Case and Sharpness Counterexamples -/

private lemma card_filter_prime_modEq_eq_primeCount (m r : ℕ) (X : ℝ) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = r % m)).card : ℝ) =
      TauCeti.primeCount ℚ
        {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) |
          Ideal.absNorm p.asIdeal % m = r % m} X := by
  classical
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) := fun v w h ↦
    IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  have himg : ((TauCeti.primesLE ℚ X).filter (fun v ↦
      Ideal.absNorm v.asIdeal % m = r % m)).image Rat.HeightOneSpectrum.natGenerator =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = r % m) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter, TauCeti.mem_normLE, Finset.mem_Icc]
    refine ⟨fun ⟨v, ⟨hv, hmod⟩, hgen⟩ ↦ ?_, fun ⟨⟨_, hp_le⟩, hp, hmod⟩ ↦ ?_⟩
    · subst hgen
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv hmod
      exact ⟨⟨(Rat.HeightOneSpectrum.prime_natGenerator v).pos, Nat.le_floor hv⟩,
        Rat.HeightOneSpectrum.prime_natGenerator v, hmod⟩
    · have hX0 : 0 ≤ X := by
        by_contra! hneg
        rw [Nat.floor_of_nonpos hneg.le] at hp_le
        omega
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      exact ⟨v, ⟨hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hX0), hv ▸ hmod⟩,
        (Rat.HeightOneSpectrum.absNorm_asIdeal v).symm ▸ hv⟩
  rw [TauCeti.primeCount_eq_card]
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.card_image_of_injective _ hinj, himg]

/-- Unconditional `k = 1` case (Dirichlet's theorem with the prime number theorem in arithmetic
progressions): for every admissible linear `1`-tuple `(a, b)`,
`primeTupleCount a b x ~ ((a 0 : ℝ) / (Nat.totient (a 0) : ℝ)) * x / (Real.log x) ^ 1` as
`x → ∞`. -/
theorem satisfiesPrimeTupleAsymptotic_fin_one {a : Fin 1 → ℕ} {b : Fin 1 → ℤ}
    (hadm : IsAdmissibleLinearTuple a b) :
    (fun x : ℝ ↦ (primeTupleCount a b x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ ((a 0 : ℝ) / (Nat.totient (a 0) : ℝ)) * x / (Real.log x) ^ 1) := by
  set a₀ : ℕ := a 0
  set b₀ : ℤ := b 0
  have ha₀_pos : 0 < a₀ := hadm.pos 0
  have ha₀_real : (0 : ℝ) < (a₀ : ℝ) := by exact_mod_cast ha₀_pos
  have ha₀_int : (0 : ℤ) < (a₀ : ℤ) := by exact_mod_cast ha₀_pos
  have hne : NeZero a₀ := ⟨ha₀_pos.ne'⟩
  have hgcd : Int.gcd (a₀ : ℤ) b₀ = 1 := hadm.gcd_eq_one 0
  set r₀ : ℕ := (b₀ % (a₀ : ℤ)).toNat
  have hr₀_eq : (r₀ : ℤ) = b₀ % (a₀ : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg b₀ ha₀_int.ne')
  have hr₀_unit : IsUnit (r₀ : ZMod a₀) := by
    have hcop_int : Int.gcd (r₀ : ℤ) (a₀ : ℤ) = 1 := by
      have hmod : Int.ModEq (a₀ : ℤ) (r₀ : ℤ) b₀ := by
        rw [hr₀_eq]
        exact Int.mod_modEq b₀ (a₀ : ℤ)
      have hdvd1 : (Int.gcd (r₀ : ℤ) (a₀ : ℤ) : ℤ) ∣ b₀ := by
        obtain ⟨q, hq⟩ := hmod.symm.dvd
        have hr_dvd : (Int.gcd (r₀ : ℤ) (a₀ : ℤ) : ℤ) ∣ (r₀ : ℤ) :=
          Int.gcd_dvd_left (r₀ : ℤ) (a₀ : ℤ)
        have ha_dvd : (Int.gcd (r₀ : ℤ) (a₀ : ℤ) : ℤ) ∣ (a₀ : ℤ) :=
          Int.gcd_dvd_right (r₀ : ℤ) (a₀ : ℤ)
        have hsub : b₀ = (r₀ : ℤ) - (a₀ : ℤ) * q := by linarith
        rw [hsub]
        exact dvd_sub hr_dvd (dvd_mul_of_dvd_left ha_dvd q)
      have hdvd_gcd : Int.gcd (r₀ : ℤ) (a₀ : ℤ) ∣ Int.gcd (a₀ : ℤ) b₀ :=
        Int.dvd_gcd (Int.gcd_dvd_right (r₀ : ℤ) (a₀ : ℤ)) hdvd1
      rw [hgcd] at hdvd_gcd
      exact Nat.dvd_one.mp hdvd_gcd
    have hcop_nat : r₀.Coprime a₀ := by
      simpa [Nat.Coprime] using hcop_int
    exact (ZMod.isUnit_iff_coprime r₀ a₀).mpr hcop_nat
  have hp_ap :
      Tendsto (fun y : ℝ ↦
        (((Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p % a₀ = r₀ % a₀)).card : ℝ) /
          (y / Real.log y))
        atTop (𝓝 (1 / (Nat.totient a₀ : ℝ))) := by
    refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent a₀ r₀ hr₀_unit).congr
      fun y ↦ ?_
    rw [card_filter_prime_modEq_eq_primeCount]
  let Y : ℝ → ℝ := fun x ↦ (a₀ : ℝ) * x + (b₀ : ℝ)
  have hY_atTop : Tendsto Y atTop atTop :=
    (tendsto_id.const_mul_atTop ha₀_real).atTop_add tendsto_const_nhds
  let P_ap : ℝ → ℕ := fun y ↦
    ((Finset.Icc 1 ⌊y⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p % a₀ = r₀ % a₀)).card
  have hP_Y_equiv :
      (fun x : ℝ ↦ (P_ap (Y x) : ℝ)) ~[atTop]
        (fun x : ℝ ↦ (1 / (Nat.totient a₀ : ℝ)) * (Y x / Real.log (Y x))) := by
    have htot_ne : (1 / (Nat.totient a₀ : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr ha₀_pos).ne')
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [hY_atTop.eventually_gt_atTop 1] with x hx
      exact (mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha₀_pos)))
        (div_pos (by linarith) (Real.log_pos hx))).ne'
    · have h1 := (hp_ap.comp hY_atTop).div_const (1 / (Nat.totient a₀ : ℝ))
      rw [div_self htot_ne] at h1
      refine h1.congr' ?_
      filter_upwards [hY_atTop.eventually_gt_atTop 1] with x hx
      dsimp only [Pi.div_apply, Function.comp_apply, P_ap]
      have hlogY : Real.log (Y x) ≠ 0 := (Real.log_pos hx).ne'
      have hY0 : Y x ≠ 0 := by linarith
      field_simp
  have hY_equiv :
      (fun x : ℝ ↦ (1 / (Nat.totient a₀ : ℝ)) * (Y x / Real.log (Y x))) ~[atTop]
        (fun x : ℝ ↦ ((a₀ : ℝ) / (Nat.totient a₀ : ℝ)) * x / (Real.log x) ^ 1) := by
    have h1 := isEquivalent_linear_shift_div_log_pow 1 ha₀_real (b₀ : ℝ)
    have h2 := (IsEquivalent.refl (u := fun _ : ℝ ↦ (1 / (Nat.totient a₀ : ℝ)))).mul h1
    refine (h2.congr_left ?_).congr_right ?_
    · filter_upwards with x
      dsimp [Y]
      rw [pow_one]
    · filter_upwards with x
      dsimp
      rw [pow_one]
      ring
  have hP_equiv :
      (fun x : ℝ ↦ (P_ap (Y x) : ℝ)) ~[atTop]
        (fun x : ℝ ↦ ((a₀ : ℝ) / (Nat.totient a₀ : ℝ)) * x / (Real.log x) ^ 1) :=
    hP_Y_equiv.trans hY_equiv
  let B : ℕ := a₀ + b₀.natAbs + 1
  let f_map : ℕ → ℕ := fun m ↦ ((a₀ : ℤ) * (m : ℤ) + b₀).natAbs
  have hf_inj : ∀ m₁ m₂ : ℕ,
      0 < (a₀ : ℤ) * (m₁ : ℤ) + b₀ → 0 < (a₀ : ℤ) * (m₂ : ℤ) + b₀ →
        f_map m₁ = f_map m₂ → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    have heq_nat : (((f_map m₁ : ℕ) : ℤ)) = (((f_map m₂ : ℕ) : ℤ)) :=
      congrArg Nat.cast heq
    have heqZ : (a₀ : ℤ) * (m₁ : ℤ) + b₀ = (a₀ : ℤ) * (m₂ : ℤ) + b₀ := by
      dsimp [f_map] at heq_nat
      rwa [Int.natAbs_of_nonneg h1.le, Int.natAbs_of_nonneg h2.le] at heq_nat
    have hmul : (a₀ : ℤ) * (m₁ : ℤ) = (a₀ : ℤ) * (m₂ : ℤ) := by linarith
    exact Int.ofNat.inj (mul_left_cancel₀ ha₀_int.ne' hmul)
  have hdiff_bound : ∀ x : ℝ, 1 ≤ x → 0 ≤ Y x →
      |(primeTupleCount a b x : ℝ) - (P_ap (Y x) : ℝ)| ≤ (B : ℝ) := by
    intro x hx hYx
    have hmod_iff : ∀ p : ℕ, p % a₀ = r₀ % a₀ ↔ ((a₀ : ℤ) ∣ (p : ℤ) - b₀) := fun p ↦ by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero,
        ← ZMod.natCast_eq_natCast_iff']
      have hrb : ((r₀ : ℤ) : ZMod a₀) = (b₀ : ZMod a₀) := by
        rw [hr₀_eq, ZMod.intCast_eq_intCast_iff]
        exact Int.mod_modEq b₀ a₀
      simp only [Int.cast_natCast] at hrb ⊢
      rw [← hrb]
    let S_src : Finset ℕ := (Finset.Icc 1 ⌊x⌋₊).filter (fun m : ℕ ↦
      ∀ i : Fin 1, 0 < (a i : ℤ) * (m : ℤ) + b i ∧
        ((a i : ℤ) * (m : ℤ) + b i).natAbs.Prime)
    have hcard_le : primeTupleCount a b x ≤ P_ap (Y x) := by
      rw [primeTupleCount_eq_card_natPrime]
      refine Finset.card_le_card_of_injOn f_map ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
        have hm0 := hm.2 (0 : Fin 1)
        have hpos : 0 < (a₀ : ℤ) * (m : ℤ) + b₀ := hm0.1
        have hp : (f_map m).Prime := hm0.2
        have hcast : ((f_map m : ℕ) : ℤ) = (a₀ : ℤ) * (m : ℤ) + b₀ :=
          Int.natAbs_of_nonneg hpos.le
        have hmx : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))
        have hpY : (f_map m : ℝ) ≤ Y x := by
          have h1 : (f_map m : ℝ) = (((f_map m : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
          rw [h1, hcast]
          push_cast
          dsimp [Y]
          gcongr
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp.one_le, Nat.le_floor hpY⟩, hp, (hmod_iff _).mpr ?_⟩
        rw [hcast]
        exact ⟨(m : ℤ), by ring⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        exact hf_inj m₁ m₂ (hm₁.2 0).1 (hm₂.2 0).1 heq
    have hcard_ge : P_ap (Y x) ≤ primeTupleCount a b x + B := by
      let S_ap := (Finset.Icc 1 ⌊Y x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ p % a₀ = r₀ % a₀)
      let S_img : Finset ℕ := S_src.image f_map
      have hsub : S_ap ⊆ S_img ∪ Finset.range B := by
        intro p hp
        simp only [S_ap, Finset.mem_filter, Finset.mem_Icc] at hp
        rw [Finset.mem_union]
        by_cases hpB : p < B
        · exact Or.inr (Finset.mem_range.mpr hpB)
        · left
          obtain ⟨mℤ, hmℤ⟩ := (hmod_iff p).mp hp.2.2
          have hpm : (p : ℤ) = (a₀ : ℤ) * mℤ + b₀ := by linarith
          have hm_ge1 : 1 ≤ mℤ := by
            have hb_le : b₀ ≤ (b₀.natAbs : ℤ) := Int.le_natAbs
            have hp_ge : ((a₀ + b₀.natAbs + 1 : ℕ) : ℤ) ≤ (p : ℤ) :=
              Int.ofNat_le.mpr (not_lt.mp hpB)
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hp_ge
            have hmul : (a₀ : ℤ) * 1 ≤ (a₀ : ℤ) * mℤ := by linarith
            exact le_of_mul_le_mul_left hmul ha₀_int
          set m : ℕ := mℤ.toNat
          have hm_eq : (m : ℤ) = mℤ := Int.toNat_of_nonneg (by linarith)
          have hpm_nat : (p : ℤ) = (a₀ : ℤ) * (m : ℤ) + b₀ := by rw [hm_eq, hpm]
          have hm_le_x : (m : ℝ) ≤ x := by
            have hp_le_Y : (p : ℝ) ≤ Y x :=
              (Nat.cast_le.mpr hp.1.2).trans (Nat.floor_le hYx)
            have hpm_real : (p : ℝ) = (a₀ : ℝ) * (m : ℝ) + (b₀ : ℝ) := by
              exact_mod_cast hpm_nat
            dsimp [Y] at hp_le_Y
            rw [hpm_real] at hp_le_Y
            exact le_of_mul_le_mul_left (by linarith) ha₀_real
          rw [Finset.mem_image]
          refine ⟨m, ?_, ?_⟩
          · simp only [S_src, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, Nat.le_floor hm_le_x⟩, fun i ↦ ?_⟩
            fin_cases i
            change 0 < (a₀ : ℤ) * (m : ℤ) + b₀ ∧ ((a₀ : ℤ) * (m : ℤ) + b₀).natAbs.Prime
            rw [← hpm_nat]
            exact ⟨by exact_mod_cast hp.2.1.pos, by simpa using hp.2.1⟩
          · dsimp [f_map]
            rw [← hpm_nat]
            exact Int.natAbs_natCast p
      have hcard_img : S_img.card = primeTupleCount a b x := by
        rw [primeTupleCount_eq_card_natPrime]
        exact Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦ by
          simp only [S_src, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
          exact hf_inj m₁ m₂ (hm₁.2 0).1 (hm₂.2 0).1 heq
      calc P_ap (Y x) = S_ap.card := rfl
        _ ≤ (S_img ∪ Finset.range B).card := Finset.card_le_card hsub
        _ ≤ S_img.card + (Finset.range B).card := Finset.card_union_le _ _
        _ = primeTupleCount a b x + B := by rw [hcard_img, Finset.card_range]
    rw [abs_le]
    constructor
    · have : (P_ap (Y x) : ℝ) ≤ (primeTupleCount a b x : ℝ) + (B : ℝ) := by
        exact_mod_cast hcard_ge
      linarith
    · have : (primeTupleCount a b x : ℝ) ≤ (P_ap (Y x) : ℝ) := by
        exact_mod_cast hcard_le
      linarith [Nat.cast_nonneg (α := ℝ) B]
  let g : ℝ → ℝ := fun x ↦ ((a₀ : ℝ) / (Nat.totient a₀ : ℝ)) * x / (Real.log x) ^ 1
  have hc_pos : (0 : ℝ) < (a₀ : ℝ) / (Nat.totient a₀ : ℝ) :=
    div_pos ha₀_real (Nat.cast_pos.mpr (Nat.totient_pos.mpr ha₀_pos))
  have hg_atTop : Tendsto g atTop atTop :=
    ((tendsto_div_log_pow_atTop 1).const_mul_atTop hc_pos).congr fun x ↦ by
      dsimp [g]
      ring
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hY_atTop.eventually_ge_atTop 0)
  exact isEquivalent_of_abs_sub_le_const (B : ℝ) (max X₀ 1) hg_atTop hP_equiv
    fun x hx ↦ hdiff_bound x ((le_max_right X₀ 1).trans hx) (hX₀ x ((le_max_left X₀ 1).trans hx))

/-- Sharpness of `Function.Injective`: the duplicate `2`-tuple `(a_dup, b_dup)` with
`a_dup = ![1, 1]` and `b_dup = ![1, 1]` has positive leading coefficients, nonzero constant terms,
and no fixed prime divisor, yet fails the `(c * x / (Real.log x) ^ 2)` prime-tuple asymptotic
because `primeTupleCount a_dup b_dup x ~ x / Real.log x`. -/
theorem not_exists_primeTuple_asymptotic_duplicate :
    let a_dup : Fin 2 → ℕ := ![1, 1]
    let b_dup : Fin 2 → ℤ := ![1, 1]
    (∀ i, 0 < a_dup i) ∧
    (∀ i, b_dup i ≠ 0) ∧
    PaperLib.Polynomial.HasNoFixedPrimeDivisor (linearTuplePoly a_dup b_dup) ∧
    ¬ ∃ c : ℝ, 0 < c ∧
      (fun x : ℝ ↦ (primeTupleCount a_dup b_dup x : ℝ)) ~[atTop]
        (fun x : ℝ ↦ c * x / (Real.log x) ^ 2) := by
  intro a_dup b_dup
  refine ⟨fun i ↦ by fin_cases i <;> simp [a_dup],
    fun i ↦ by fin_cases i <;> simp [b_dup], ?_, ?_⟩
  · refine hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const a_dup b_dup fun p hp hdvd ↦ ?_
    have hprod : (∏ i : Fin 2, b_dup i) = 1 := by
      simp [b_dup, Fin.prod_univ_two]
    rw [hprod] at hdvd
    have hp1 := Int.eq_one_of_dvd_one (Nat.cast_nonneg p) hdvd
    have hp2 := hp.two_le
    omega
  · rintro ⟨c, hc_pos, hequiv⟩
    let a₁ : Fin 1 → ℕ := ![1]
    let b₁ : Fin 1 → ℤ := ![1]
    have hadm₁ : IsAdmissibleLinearTuple a₁ b₁ := by
      refine ⟨fun i ↦ by fin_cases i; simp [a₁],
        fun i j _ ↦ by fin_cases i; fin_cases j; rfl, ?_⟩
      refine hasNoFixedPrimeDivisor_linearTuplePoly_of_coprime_const a₁ b₁ fun p hp hdvd ↦ ?_
      have hprod : (∏ i : Fin 1, b₁ i) = 1 := by simp [b₁]
      rw [hprod] at hdvd
      have hp1 := Int.eq_one_of_dvd_one (Nat.cast_nonneg p) hdvd
      have hp2 := hp.two_le
      omega
    have hequiv₁ := satisfiesPrimeTupleAsymptotic_fin_one hadm₁
    have hcount_eq : ∀ x : ℝ, primeTupleCount a_dup b_dup x = primeTupleCount a₁ b₁ x := by
      intro x
      rw [primeTupleCount_eq_card_natPrime, primeTupleCount_eq_card_natPrime]
      apply congrArg Finset.card
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
      intro _
      constructor
      · intro h i
        fin_cases i
        exact h 0
      · intro h i
        fin_cases i
        · exact h 0
        · exact h 0
    have h1_equiv :
        (fun x : ℝ ↦ (primeTupleCount a_dup b_dup x : ℝ)) ~[atTop]
          (fun x : ℝ ↦ x / Real.log x) := by
      refine (hequiv₁.congr_left ?_).congr_right ?_
      · filter_upwards with x
        rw [hcount_eq x]
      · filter_upwards with x
        simp [a₁, Nat.totient_one]
    have hratio :
        (fun x : ℝ ↦ x / Real.log x) ~[atTop]
          (fun x : ℝ ↦ c * x / (Real.log x) ^ 2) :=
      h1_equiv.symm.trans hequiv
    have hlim :
        Tendsto ((fun x : ℝ ↦ x / Real.log x) / (fun x : ℝ ↦ c * x / (Real.log x) ^ 2))
          atTop (𝓝 1) :=
      (isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact (div_pos (mul_pos hc_pos (by linarith)) (pow_pos (Real.log_pos hx) 2)).ne')).mp
        hratio
    have hlog_lim : Tendsto (fun x : ℝ ↦ Real.log x / c) atTop (𝓝 1) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      dsimp only [Pi.div_apply]
      have hx0 : x ≠ 0 := by linarith
      have hlog0 : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      field_simp
    have hlog_atTop : Tendsto (fun x : ℝ ↦ Real.log x / c) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const hc_pos
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog_atTop.eventually_gt_atTop 2)
    obtain ⟨N₂, hN₂⟩ :=
      eventually_atTop.mp (hlog_lim.eventually_lt_const (by norm_num : (1 : ℝ) < 2))
    linarith [hN₁ (max N₁ N₂) (le_max_left _ _), hN₂ (max N₁ N₂) (le_max_right _ _)]

/-- Sharpness of `HasNoFixedPrimeDivisor`: the `2`-tuple `a = ![2, 2], b = ![1, 2]` has
positive leading coefficients, distinct linear forms, and nonzero constant terms, yet fails
`HasNoFixedPrimeDivisor` at `p = 2`. -/
theorem not_hasNoFixedPrimeDivisor_two_two_one_two :
    ¬ PaperLib.Polynomial.HasNoFixedPrimeDivisor
        (linearTuplePoly (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ)) := by
  rw [hasNoFixedPrimeDivisor_linearTuplePoly_iff_forall_prime_nat]
  push Not
  refine ⟨2, Nat.prime_two, fun m _ ↦ ?_⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (1 : Fin 2)))
  refine ⟨(m : ℤ) + 1, ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- For `a = ![2, 2], b = ![1, 2]`, `2 * m + 2 = 2 * (m + 1) ≥ 4` is never prime for `m ≥ 1`,
so `primeTupleCount ![2, 2] ![1, 2] x = 0` for all `x : ℝ`. -/
theorem primeTupleCount_two_two_one_two_eq_zero (x : ℝ) :
    primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x = 0 := by
  rw [primeTupleCount_eq_card_natPrime, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm hmem
  simp only [Finset.mem_Icc] at hm
  have h1 := (pos_and_prime_iff_pos_and_natAbs_prime _).mpr (hmem 1) |>.2
  have heq : (2 : ℤ) * (m : ℤ) + 2 = 2 * ((m : ℤ) + 1) := by ring
  change Prime ((2 : ℤ) * (m : ℤ) + 2) at h1
  rw [heq] at h1
  rcases h1.irreducible.isUnit_or_isUnit rfl with hu | hu
  · simp [Int.isUnit_iff] at hu
  · have : (m : ℤ) + 1 = 1 ∨ (m : ℤ) + 1 = -1 := Int.isUnit_iff.mp hu
    omega

/-- In particular, `primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x ≤ 1` for all
`x : ℝ`. -/
theorem primeTupleCount_two_two_one_two_le_one (x : ℝ) :
    primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x ≤ 1 := by
  rw [primeTupleCount_two_two_one_two_eq_zero]
  omega

/-- Consequently, `a = ![2, 2], b = ![1, 2]` cannot satisfy any positive asymptotic of the form
`c * x / (Real.log x) ^ 2`. -/
theorem not_exists_primeTuple_asymptotic_fixed_divisor :
    ¬ ∃ c : ℝ, 0 < c ∧
      (fun x : ℝ ↦ (primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x : ℝ))
        ~[atTop] (fun x : ℝ ↦ c * x / (Real.log x) ^ 2) := by
  rintro ⟨c, hc_pos, hequiv⟩
  have hratio :
      Tendsto ((fun x : ℝ ↦
        (primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x : ℝ)) /
          (fun x : ℝ ↦ c * x / (Real.log x) ^ 2)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact (div_pos (mul_pos hc_pos (by linarith)) (pow_pos (Real.log_pos hx) 2)).ne')).mp
      hequiv
  have hzero :
      Tendsto ((fun x : ℝ ↦
        (primeTupleCount (![2, 2] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℤ) x : ℝ)) /
          (fun x : ℝ ↦ c * x / (Real.log x) ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun x ↦ ?_
    dsimp only [Pi.div_apply]
    simp [primeTupleCount_two_two_one_two_eq_zero]
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique hratio hzero
  norm_num at h01

end PaperLib.PrimeTuples
