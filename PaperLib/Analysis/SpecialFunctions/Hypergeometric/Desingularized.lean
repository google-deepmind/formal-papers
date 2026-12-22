module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Instances.Rat
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.Binomial
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Desingularized Terminating `₂F₁` Hypergeometric Series and Binomial Generating Identities

This module develops the denominator-free (desingularized) terminating Gauss hypergeometric
polynomial `Hypergeometric.desingularizedHypergeom` over arbitrary commutative rings, together
with its bridge to `ordinaryHypergeometric` (`₂F₁`) away from lower-parameter poles, Pfaff-type
generating-series representations in `PowerSeries.binomialSeries`, and two general
`(1 ± X)^α (1 ∓ X)^β` binomial coefficient identities.

## Main declarations

* `Hypergeometric.desingularizedHypergeom`, `Hypergeometric.desingularizedHypergeom_def`,
  `Hypergeometric.desingularizedHypergeom_zero`,
  `Hypergeometric.desingularizedHypergeom_zero_upper`,
  `Hypergeometric.desingularizedHypergeom_eval_zero`,
  `Hypergeometric.map_desingularizedHypergeom`: definition, base evaluations, and ring-hom
  preservation of the desingularized terminating hypergeometric sum.
* `Hypergeometric.desingularizedHypergeom_eq_sum_pochhammer`,
  `Hypergeometric.desingularizedHypergeom_eq_ascPochhammer_mul_ordinaryHypergeometric`:
  Pochhammer-quotient form and multiplication bridge to `₂F₁(-N, b; c; z)` when `(c)_N ≠ 0`.
* `Hypergeometric.desingularizedHypergeom_eq_factorial_mul_coeff_binomialSeries`,
  `Hypergeometric.desingularizedHypergeom_two_eq_factorial_mul_coeff`,
  `Hypergeometric.neg_one_pow_mul_desingularizedHypergeom_two`: formal generating-function and
  `z = 2` Pfaff-type specializations over commutative `ℚ`-algebras.
* `Hypergeometric.coeff_one_sub_binomialSeries_mul_one_add`,
  `Hypergeometric.coeff_one_add_binomialSeries_mul_one_sub`,
  `Hypergeometric.coeff_one_add_binomialSeries_mul_one_sub_field`: general coefficient formulas
  for `(1 - X)^(n - 1 - a) (1 + X)^a` and `(1 + X)^(2n - 1 + a) (1 - X)^(1 - a)`.
* `Hypergeometric.desingularizedHypergeom_nonpole_witness_rat`,
  `Hypergeometric.desingularizedHypergeom_pole_witness_rat`: concrete `ℚ` witnesses demonstrating
  non-pole agreement with `₂F₁` and nonvanishing well-definedness at the `c = -1` pole.

## References

* Robert S. Maier, *Boson Operator Ordering Identities from Generalized Stirling and Eulerian
  Numbers*, arXiv:2308.10332 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Finset PowerSeries
open scoped Nat

/-! ### 1. Desingularized Terminating `₂F₁` Polynomial and Classical Bridge -/
section Basic

/-- The desingularized (denominator-free) terminating `₂F₁(-N, b; c; z)` polynomial over a
commutative ring `R`:
`∑ k ∈ range (N + 1), (-1)^k * N.choose k * (b)_k * (c + k)_{N - k} * z^k`.
When `c` is a nonpositive integer `-m` with `m < N`, this agrees with `(c)_N * ₂F₁(-N, b; c; z)`
away from poles while remaining well-defined and polynomial at poles. -/
def desingularizedHypergeom {R : Type*} [CommRing R] (N : ℕ) (b c z : R) : R :=
  ∑ k ∈ range (N + 1),
    (-1 : R) ^ k * (N.choose k : R) * (ascPochhammer R k).eval b *
      (ascPochhammer R (N - k)).eval (c + k) * z ^ k

/-- Definitional expansion of `Hypergeometric.desingularizedHypergeom`. -/
theorem desingularizedHypergeom_def {R : Type*} [CommRing R] (N : ℕ) (b c z : R) :
    desingularizedHypergeom N b c z =
      ∑ k ∈ range (N + 1),
        (-1 : R) ^ k * (N.choose k : R) * (ascPochhammer R k).eval b *
          (ascPochhammer R (N - k)).eval (c + k) * z ^ k := by
  rfl

/-- At `N = 0`, `Hypergeometric.desingularizedHypergeom 0 b c z = 1`. -/
@[simp]
theorem desingularizedHypergeom_zero {R : Type*} [CommRing R] (b c z : R) :
    desingularizedHypergeom 0 b c z = 1 := by
  simp [desingularizedHypergeom_def]

/-- At `b = 0`, `Hypergeometric.desingularizedHypergeom N 0 c z = (c)_N`. -/
@[simp]
theorem desingularizedHypergeom_zero_upper {R : Type*} [CommRing R] (N : ℕ) (c z : R) :
    desingularizedHypergeom N 0 c z = (ascPochhammer R N).eval c := by
  rw [desingularizedHypergeom_def, sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp
  · simp

/-- At `z = 0`, `Hypergeometric.desingularizedHypergeom N b c 0 = (c)_N`. -/
@[simp]
theorem desingularizedHypergeom_eval_zero {R : Type*} [CommRing R] (N : ℕ) (b c : R) :
    desingularizedHypergeom N b c 0 = (ascPochhammer R N).eval c := by
  rw [desingularizedHypergeom_def, sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · simp

/-- Ring homomorphisms commute with `Hypergeometric.desingularizedHypergeom`. -/
@[simp]
theorem map_desingularizedHypergeom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (N : ℕ) (b c z : R) :
    f (desingularizedHypergeom N b c z) = desingularizedHypergeom N (f b) (f c) (f z) := by
  rw [desingularizedHypergeom_def, desingularizedHypergeom_def, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hb : f ((ascPochhammer R k).eval b) = (ascPochhammer S k).eval (f b) := by
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  have hc : f ((ascPochhammer R (N - k)).eval (c + k)) =
      (ascPochhammer S (N - k)).eval (f c + k) := by
    rw [← Polynomial.eval_map_apply, ascPochhammer_map, map_add, map_natCast]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, hb, hc]

/-- Rewriting `Hypergeometric.desingularizedHypergeom` over a field of characteristic zero via the
negative-integer Pochhammer factor `(-N)_k / k!`. -/
theorem desingularizedHypergeom_eq_sum_pochhammer {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (b c z : K) :
    desingularizedHypergeom N b c z =
      ∑ k ∈ range (N + 1),
        (ascPochhammer K k).eval (-(N : K)) * (ascPochhammer K k).eval b *
          (ascPochhammer K (N - k)).eval (c + k) * (z ^ k / (k ! : K)) := by
  rw [desingularizedHypergeom_def]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp [hk_ne]

/-- Away from lower-parameter poles `(c)_N ≠ 0`, `Hypergeometric.desingularizedHypergeom` equals
`(c)_N * ₂F₁(-N, b; c; z)`. -/
theorem desingularizedHypergeom_eq_ascPochhammer_mul_ordinaryHypergeometric
    {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [IsTopologicalRing K]
    {N : ℕ} (b : K) {c : K} (z : K) (hc : (ascPochhammer K N).eval c ≠ 0) :
    (ascPochhammer K N).eval c * ordinaryHypergeometric (-(N : K)) b c z =
      desingularizedHypergeom N b c z := by
  rw [TauCeti.ordinaryHypergeometric_neg_nat_eq_sum, mul_sum, desingularizedHypergeom_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hck : (ascPochhammer K k).eval c ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkN hc
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsplit : (ascPochhammer K N).eval c =
      (ascPochhammer K k).eval c * (ascPochhammer K (N - k)).eval (c + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkN, TauCeti.ascPochhammer_add_eval]
  rw [hsplit, smul_eq_mul, TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp [hck, hk_ne]

end Basic

/-! ### 2. Formal Power-Series Generating Identities and Pfaff `z = 2` Specialization -/
section PowerSeriesGenerating

private lemma mul_derivative_rescale_binomialSeries {R : Type*} [CommRing R] [BinomialRing R]
    (r a : R) :
    (1 + C r * X) * d⁄dX (rescale r (binomialSeries R a)) =
      C (a * r) * rescale r (binomialSeries R a) := by
  have h0 := congrArg (rescale r) (one_add_X_mul_derivative_binomialSeries (A := R) a)
  rw [map_mul, map_add, map_one, rescale_X, rescale_smul, smul_eq_C_mul] at h0
  calc
    (1 + C r * X) * d⁄dX (rescale r (binomialSeries R a))
        = C r * ((1 + C r * X) * rescale r (d⁄dX (binomialSeries R a))) := by
          rw [derivative_rescale]; ring
    _ = C r * (C a * rescale r (binomialSeries R a)) := by rw [h0]
    _ = C (a * r) * rescale r (binomialSeries R a) := by
          rw [← mul_assoc, ← map_mul, mul_comm r a]

private lemma rescale_binomialSeries_mul_subst {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (a z : R) :
    rescale (-1 : R) (binomialSeries R a) *
        (binomialSeries R a).subst (X * (C z * (invOneSubPow R 1).val)) =
      rescale (z - 1) (binomialSeries R a) := by
  have : HasUniqueDiv R := .of_module_rat R
  let U : R⟦X⟧ := (invOneSubPow R 1).val
  have hU : (1 - X) * U = 1 := by
    have h := (invOneSubPow R 1).inv_val
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  let S : R⟦X⟧ := X * (C z * U)
  have hS : HasSubst S := HasSubst.X'.mul_left
  have hS0 : constantCoeff S = 0 := by simp [S]
  have h1S : (1 - X) * (1 + S) = 1 + C (z - 1) * X := by
    calc
      (1 - X) * (1 + S) = (1 - X) + X * C z * ((1 - X) * U) := by dsimp [S]; ring
      _ = (1 - X) + X * C z * 1 := by rw [hU]
      _ = 1 + C (z - 1) * X := by rw [map_sub, map_one]; ring
  have hdS : (1 - X) ^ 2 * d⁄dX S = C z := by
    have hlhs : d⁄dX ((1 - X) * (1 + S)) = (1 - X) * d⁄dX S - (1 + S) := by
      rw [Derivation.leibniz, show d⁄dX (1 + S) = d⁄dX S by simp,
        show d⁄dX (1 - X : R⟦X⟧) = -1 by simp, smul_eq_mul, smul_eq_mul]
      ring
    have hrhs : d⁄dX (1 + C (z - 1) * X) = C (z - 1) := by
      rw [map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X, derivative_C,
        smul_zero, add_zero, smul_eq_mul, mul_one]
    have hdiff : (1 - X) * d⁄dX S - (1 + S) = C (z - 1) := by
      rw [← hlhs, ← hrhs, h1S]
    have hdiff' : -(1 - X) * (1 + S) + (1 - X) ^ 2 * d⁄dX S = C (z - 1) * (1 - X) := by
      linear_combination (1 - X) * hdiff
    rw [neg_mul, h1S] at hdiff'
    calc
      (1 - X) ^ 2 * d⁄dX S = (1 + C (z - 1) * X) + C (z - 1) * (1 - X) := by
          linear_combination hdiff'
      _ = C z := by rw [map_sub, map_one]; ring
  let F : R⟦X⟧ := rescale (-1 : R) (binomialSeries R a)
  let G : R⟦X⟧ := (binomialSeries R a).subst S
  have hF : (1 - X) * d⁄dX F = -C a * F := by
    simpa [F, sub_eq_add_neg] using mul_derivative_rescale_binomialSeries (-1 : R) a
  have hG_sub : (1 + S) * (d⁄dX (binomialSeries R a)).subst S = C a * G := by
    simpa [G, smul_eq_C_mul] using one_add_mul_subst_derivative_binomialSeries (A := R) a hS
  have hG : (1 + C (z - 1) * X) * d⁄dX G = C a * G * ((1 - X) * d⁄dX S) := by
    dsimp [G]
    rw [derivative_subst hS, ← h1S]
    calc
      (1 - X) * (1 + S) * ((d⁄dX (binomialSeries R a)).subst S * d⁄dX S)
          = ((1 + S) * (d⁄dX (binomialSeries R a)).subst S) * ((1 - X) * d⁄dX S) := by ring
      _ = C a * G * ((1 - X) * d⁄dX S) := by rw [hG_sub]
  have hFG_mul : (1 - X) * ((1 + C (z - 1) * X) * d⁄dX (F * G)) =
      (1 - X) * (C (a * (z - 1)) * (F * G)) := by
    calc
      (1 - X) * ((1 + C (z - 1) * X) * d⁄dX (F * G))
          = (1 + C (z - 1) * X) * ((1 - X) * d⁄dX F) * G +
              F * ((1 - X) * ((1 + C (z - 1) * X) * d⁄dX G)) := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      _ = (1 + C (z - 1) * X) * (-C a * F) * G +
              F * (C a * G) * ((1 - X) ^ 2 * d⁄dX S) := by
            rw [hF, hG]; ring
      _ = (-(1 + C (z - 1) * X) + C z) * (C a * (F * G)) := by rw [hdS]; ring
      _ = (1 - X) * (C (a * (z - 1)) * (F * G)) := by
            rw [map_mul, map_sub, map_one]; ring
  have hFG : (1 + C (z - 1) * X) * d⁄dX (F * G) = C (a * (z - 1)) * (F * G) := by
    have hU' := congrArg (U * ·) hFG_mul
    simpa only [← mul_assoc, mul_comm U (1 - X), hU, one_mul] using hU'
  have hcFG : constantCoeff (F * G) = 1 := by
    have hconstG : constantCoeff G = 1 := by
      dsimp [G]
      rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hS0,
        binomialSeries_constantCoeff, map_one]
    rw [map_mul, hconstG, mul_one]
    dsimp [F]
    rw [constantCoeff_rescale, binomialSeries_constantCoeff]
  have hcR : constantCoeff (rescale (z - 1) (binomialSeries R a)) = 1 := by
    rw [constantCoeff_rescale, binomialSeries_constantCoeff]
  exact eq_of_mul_derivative_eq_mul (by simp) (hcFG.trans hcR.symm) hFG
    (mul_derivative_rescale_binomialSeries (z - 1) a)

private lemma coeff_mul_subst_X_mul {R : Type*} [CommRing R] (N : ℕ) (W f S' : R⟦X⟧) :
    coeff N (W * f.subst (X * S')) =
      ∑ k ∈ range (N + 1), coeff k f * coeff N (W * X ^ k * S' ^ k) := by
  rw [coeff_mul_subst_eq_sum_range W f (by simp) N]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_pow, ← mul_assoc]

private lemma factorial_mul_neg_one_pow_mul_choose_neg {R : Type*} [CommRing R] [BinomialRing R]
    (u : R) (m : ℕ) :
    (m ! : R) * ((-1 : R) ^ m * Ring.choose (-u) m) = (ascPochhammer R m).eval u := by
  have h := TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow (-u) m
  rw [neg_neg] at h
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

private lemma rescale_neg_one_invOneSubPow_one_pow_mul {R : Type*} [CommRing R]
    [BinomialRing R] (c : R) (k : ℕ) :
    ((invOneSubPow R 1).val : R⟦X⟧) ^ k * rescale (-1 : R) (binomialSeries R (-c)) =
      rescale (-1 : R) (binomialSeries R (-(c + k))) := by
  have hk : ((invOneSubPow R 1).val : R⟦X⟧) ^ k =
      rescale (-1 : R) (binomialSeries R (-(k : R))) := by
    have hb := congrArg (rescale (-1 : R)) (rescale_neg_one_invOneSubPow_zpow (R := R) (k : ℤ))
    rw [rescale_neg_one_rescale_neg_one, ← binomialSeries_algebraMap (R := ℤ) (S := R)] at hb
    simpa using hb
  rw [hk, ← map_mul, ← binomialSeries_add]
  congr 2; ring

/-- Power-series generating identity for `Hypergeometric.desingularizedHypergeom` over any
commutative `ℚ`-algebra binomial ring `R`:
`desingularizedHypergeom N b c z = N! * [X^N] ((1 - X)^(b - c) * (1 + (z - 1) X)^(-b))`. -/
theorem desingularizedHypergeom_eq_factorial_mul_coeff_binomialSeries
    {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] (N : ℕ) (b c z : R) :
    desingularizedHypergeom N b c z =
      (N ! : R) *
        coeff N
          (rescale (-1 : R) (binomialSeries R (b - c)) *
            rescale (z - 1) (binomialSeries R (-b))) := by
  let U : R⟦X⟧ := (invOneSubPow R 1).val
  have hpfaff : rescale (-1 : R) (binomialSeries R (b - c)) *
      rescale (z - 1) (binomialSeries R (-b)) =
      rescale (-1 : R) (binomialSeries R (-c)) *
        (binomialSeries R (-b)).subst (X * (C z * U)) := by
    have hsub := rescale_binomialSeries_mul_subst (-b) z
    have hbc : b - c = -c + b := by ring
    calc
      rescale (-1 : R) (binomialSeries R (b - c)) * rescale (z - 1) (binomialSeries R (-b))
          = rescale (-1 : R) (binomialSeries R (-c)) *
              (rescale (-1 : R) (binomialSeries R b) *
                rescale (z - 1) (binomialSeries R (-b))) := by
            rw [hbc, binomialSeries_add, map_mul, mul_assoc]
      _ = rescale (-1 : R) (binomialSeries R (-c)) *
            ((rescale (-1 : R) (binomialSeries R b) *
                rescale (-1 : R) (binomialSeries R (-b))) *
              (binomialSeries R (-b)).subst (X * (C z * U))) := by
            rw [← hsub]; ring
      _ = rescale (-1 : R) (binomialSeries R (-c)) *
            (binomialSeries R (-b)).subst (X * (C z * U)) := by
            rw [← map_mul, ← binomialSeries_add, add_neg_cancel, binomialSeries_zero, map_one,
              one_mul]
  rw [hpfaff, coeff_mul_subst_X_mul N (rescale (-1 : R) (binomialSeries R (-c)))
    (binomialSeries R (-b)) (C z * U), mul_sum, desingularizedHypergeom_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcoeff : coeff N (rescale (-1 : R) (binomialSeries R (-c)) * X ^ k * (C z * U) ^ k) =
      z ^ k * ((-1 : R) ^ (N - k) * Ring.choose (-(c + k)) (N - k)) := by
    have hr : rescale (-1 : R) (binomialSeries R (-c)) * X ^ k * (C z * U) ^ k =
        C (z ^ k) * (X ^ k * (U ^ k * rescale (-1 : R) (binomialSeries R (-c)))) := by
      rw [mul_pow, ← map_pow]; ring
    rw [hr, coeff_C_mul, rescale_neg_one_invOneSubPow_one_pow_mul, ← Nat.sub_add_cancel hkN,
      coeff_X_pow_mul, Nat.add_sub_cancel, coeff_rescale, binomialSeries_coeff, smul_eq_mul,
      mul_one]
  have hfac : (N ! : R) = (N.choose k : R) * (k ! : R) * ((N - k)! : R) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hkN]
  rw [hcoeff, binomialSeries_coeff, smul_eq_mul, mul_one, hfac]
  have hb := factorial_mul_neg_one_pow_mul_choose_neg b k
  have hc := factorial_mul_neg_one_pow_mul_choose_neg (c + k) (N - k)
  have hneg : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← hb, ← hc]
  calc
    (-1 : R) ^ k * (N.choose k : R) * ((k ! : R) * ((-1 : R) ^ k * Ring.choose (-b) k)) *
        (((N - k)! : R) * ((-1 : R) ^ (N - k) * Ring.choose (-(c + k)) (N - k))) * z ^ k
        = ((-1 : R) ^ k * (-1 : R) ^ k) * ((N.choose k : R) * (k ! : R) * ((N - k)! : R) *
            (Ring.choose (-b) k * (z ^ k * ((-1 : R) ^ (N - k) *
              Ring.choose (-(c + k)) (N - k))))) := by ring
    _ = _ := by rw [hneg, one_mul]

/-- Specialization of `desingularizedHypergeom_eq_factorial_mul_coeff_binomialSeries` at `z = 2`:
`desingularizedHypergeom N b c 2 = N! * [X^N] ((1 - X)^(b - c) * (1 + X)^(-b))`. -/
theorem desingularizedHypergeom_two_eq_factorial_mul_coeff
    {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] (N : ℕ) (b c : R) :
    desingularizedHypergeom N b c 2 =
      (N ! : R) *
        coeff N (rescale (-1 : R) (binomialSeries R (b - c)) * binomialSeries R (-b)) := by
  have h := desingularizedHypergeom_eq_factorial_mul_coeff_binomialSeries N b c 2
  simpa only [show (2 : R) - 1 = 1 by norm_num, rescale_one, RingHom.id_apply] using h

/-- Reflection of `desingularizedHypergeom N b c 2` under `X ↦ -X`:
`(-1)^N * desingularizedHypergeom N b c 2 = N! * [X^N] ((1 + X)^(b - c) * (1 - X)^(-b))`. -/
theorem neg_one_pow_mul_desingularizedHypergeom_two
    {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R] (N : ℕ) (b c : R) :
    (-1 : R) ^ N * desingularizedHypergeom N b c 2 =
      (N ! : R) *
        coeff N (binomialSeries R (b - c) * rescale (-1 : R) (binomialSeries R (-b))) := by
  rw [desingularizedHypergeom_two_eq_factorial_mul_coeff]
  have hres : (-1 : R) ^ N *
      coeff N (rescale (-1 : R) (binomialSeries R (b - c)) * binomialSeries R (-b)) =
      coeff N (binomialSeries R (b - c) * rescale (-1 : R) (binomialSeries R (-b))) := by
    have h : rescale (-1 : R)
        (rescale (-1 : R) (binomialSeries R (b - c)) * binomialSeries R (-b)) =
        binomialSeries R (b - c) * rescale (-1 : R) (binomialSeries R (-b)) := by
      rw [map_mul, rescale_rescale, neg_one_mul, neg_neg, rescale_one, RingHom.id_apply]
    have hc := congrArg (coeff N) h
    rw [coeff_rescale] at hc
    exact hc
  rw [← hres]; ring

end PowerSeriesGenerating

/-! ### 3. General `(1 ± X)^α (1 ∓ X)^β` Binomial Coefficient Formulas -/
section BinomialCoeffFormulas

private lemma rescale_neg_one_binomialSeries_mul_binomialSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] [BinomialRing R] (a : R) :
    rescale (-1 : R) (binomialSeries R (-a)) * binomialSeries R a =
      (binomialSeries R a).subst (X * (C 2 * (invOneSubPow R 1).val)) := by
  have hsub := rescale_binomialSeries_mul_subst a 2
  rw [show (2 : R) - 1 = 1 by norm_num, rescale_one, RingHom.id_apply] at hsub
  have hmul := congrArg (rescale (-1 : R) (binomialSeries R (-a)) * ·) hsub
  rw [← mul_assoc, ← map_mul, ← binomialSeries_add, neg_add_cancel, binomialSeries_zero, map_one,
    one_mul] at hmul
  exact hmul.symm

/-- First general mixed-sign binomial coefficient formula over a commutative `ℚ`-algebra binomial
ring `R`: `[X^n] ((1 - X)^(n - 1 - a) * (1 + X)^a) = 2^n * Ring.choose a n`. -/
theorem coeff_one_sub_binomialSeries_mul_one_add {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (n : ℕ) (a : R) :
    coeff n (rescale (-1 : R) (binomialSeries R ((n : R) - 1 - a)) * binomialSeries R a) =
      (2 : R) ^ n * Ring.choose a n := by
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_rescale,
      binomialSeries_constantCoeff, binomialSeries_constantCoeff, mul_one, pow_zero,
      Ring.choose_zero_right, mul_one]
  | succ m =>
    let U : R⟦X⟧ := (invOneSubPow R 1).val
    have hU : (1 - X) * U = 1 := by
      have h := (invOneSubPow R 1).inv_val
      rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
    have hsplit : rescale (-1 : R) (binomialSeries R (((m + 1 : ℕ) : R) - 1 - a)) *
        binomialSeries R a =
        (1 - X) ^ m * (binomialSeries R a).subst (X * (C 2 * U)) := by
      have hexp : ((m + 1 : ℕ) : R) - 1 - a = (m : R) + (-a) := by push_cast; ring
      rw [hexp, binomialSeries_add, map_mul, mul_assoc,
        rescale_neg_one_binomialSeries_mul_binomialSeries, binomialSeries_nat, map_pow, map_add,
        map_one, rescale_neg_one_X, ← sub_eq_add_neg]
    rw [hsplit, coeff_mul_subst_X_mul (m + 1) ((1 - X) ^ m) (binomialSeries R a) (C 2 * U),
      sum_eq_single (m + 1)]
    · have h0 : constantCoeff ((1 - X) ^ m * U ^ (m + 1)) = 1 := by
        have hU0 : constantCoeff U = 1 := by
          have := congrArg (constantCoeff (R := R)) hU
          simpa using this
        simp [hU0]
      have hcoeffX : coeff (m + 1) (X ^ (m + 1) * ((1 - X : R⟦X⟧) ^ m * U ^ (m + 1))) = 1 := by
        have hc := coeff_X_pow_mul ((1 - X : R⟦X⟧) ^ m * U ^ (m + 1)) (m + 1) 0
        rwa [zero_add, coeff_zero_eq_constantCoeff_apply, h0] at hc
      rw [binomialSeries_coeff, smul_eq_mul, mul_one,
        show (1 - X : R⟦X⟧) ^ m * X ^ (m + 1) * (C 2 * U) ^ (m + 1) =
          C ((2 : R) ^ (m + 1)) * (X ^ (m + 1) * ((1 - X) ^ m * U ^ (m + 1))) by
            rw [mul_pow, ← map_pow]; ring,
        coeff_C_mul, hcoeffX, mul_one]
      ring
    · intro k hk _
      have hkm : k ≤ m := by rw [mem_range] at hk; omega
      have hpow : (1 - X : R⟦X⟧) ^ m * X ^ k * (C 2 * U) ^ k =
          C ((2 : R) ^ k) * (X ^ k * (1 - X) ^ (m - k)) := by
        rw [mul_pow, ← map_pow]
        calc
          (1 - X : R⟦X⟧) ^ m * X ^ k * (C (2 ^ k) * U ^ k)
              = C ((2 : R) ^ k) * (X ^ k * ((1 - X) ^ (m - k + k) * U ^ k)) := by
                rw [Nat.sub_add_cancel hkm]; ring
          _ = C ((2 : R) ^ k) * (X ^ k * ((1 - X) ^ (m - k) * ((1 - X) * U) ^ k)) := by
                rw [pow_add, mul_assoc, mul_pow]
          _ = C ((2 : R) ^ k) * (X ^ k * (1 - X) ^ (m - k)) := by rw [hU, one_pow, mul_one]
      have hdeg :
          (Polynomial.X ^ k * (1 - Polynomial.X : Polynomial R) ^ (m - k)).natDegree < m + 1 := by
        have h1x : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_sub_le 1 Polynomial.X)
            (max_le (by simp) Polynomial.natDegree_X_le)
        have h1 : (Polynomial.X ^ k * (1 - Polynomial.X : Polynomial R) ^ (m - k)).natDegree ≤
            k + (m - k) := by
          refine le_trans Polynomial.natDegree_mul_le ?_
          exact Nat.add_le_add (Polynomial.natDegree_X_pow_le k)
            (le_trans Polynomial.natDegree_pow_le
              (by simpa using Nat.mul_le_mul_left (m - k) h1x))
        omega
      have hzero : coeff (m + 1) (X ^ k * (1 - X : R⟦X⟧) ^ (m - k)) = 0 := by
        have hcoe : (X ^ k * (1 - X : R⟦X⟧) ^ (m - k)) =
            ((Polynomial.X ^ k * (1 - Polynomial.X : Polynomial R) ^ (m - k) : Polynomial R) :
              R⟦X⟧) := by simp
        rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
      rw [hpow, coeff_C_mul, hzero, mul_zero, mul_zero]
    · simp

private lemma binomialSeries_mul_rescale_neg_one {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (a : R) :
    binomialSeries R a * rescale (-1 : R) (binomialSeries R (-a)) =
      (binomialSeries R (algebraMap ℚ R (-1 / 2) * a)).subst
        (X * (C (-4 : R) * rescale (-1 : R) (invOneSubPow R 2).val)) := by
  have : HasUniqueDiv R := .of_module_rat R
  let U : R⟦X⟧ := (invOneSubPow R 1).val
  have hU : (1 - X) * U = 1 := by
    have h := (invOneSubPow R 1).inv_val
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  let V : R⟦X⟧ := rescale (-1 : R) (invOneSubPow R 2).val
  have hV : (1 + X) ^ 2 * V = 1 := by
    have h0 := congrArg (rescale (-1 : R)) (invOneSubPow R 2).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow] at h0
    simpa [V, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] using h0
  let T : R⟦X⟧ := X * (C (-4 : R) * V)
  have hT : HasSubst T := HasSubst.X'.mul_left
  have hT0 : constantCoeff T = 0 := by simp [T]
  have h1T : (1 + X) ^ 2 * (1 + T) = (1 - X) ^ 2 := by
    calc
      (1 + X) ^ 2 * (1 + T) = (1 + X) ^ 2 + X * C (-4 : R) * ((1 + X) ^ 2 * V) := by
          dsimp [T]; ring
      _ = (1 + X) ^ 2 + X * C (-4 : R) * 1 := by rw [hV]
      _ = (1 - X) ^ 2 := by rw [map_neg, map_ofNat]; ring
  have hdT : (1 + X) ^ 3 * d⁄dX T = C (-4 : R) * (1 - X) := by
    have hdiff := congrArg (derivative (R := R)) h1T
    simp only [Derivation.leibniz, derivative_pow, Nat.cast_ofNat, map_add, map_sub,
      derivative_one, derivative_X, zero_add, zero_sub, mul_one, mul_neg, smul_eq_mul] at hdiff
    have hdiff' : 2 * (1 + X) ^ 2 * (1 + T) + (1 + X) ^ 3 * d⁄dX T = -2 * (1 - X) * (1 + X) := by
      linear_combination (1 + X) * hdiff
    rw [mul_assoc 2, h1T] at hdiff'
    calc
      (1 + X) ^ 3 * d⁄dX T = -2 * (1 - X) * (1 + X) - 2 * (1 - X) ^ 2 := by
          linear_combination hdiff'
      _ = C (-4 : R) * (1 - X) := by rw [map_neg, map_ofNat]; ring
  let α : R := algebraMap ℚ R (-1 / 2) * a
  have hα : (-4 : R) * α = 2 * a := by
    have h2 : (2 : R) * algebraMap ℚ R (-1 / 2) = -1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    calc
      (-4 : R) * (algebraMap ℚ R (-1 / 2) * a) = -(2 * (2 * algebraMap ℚ R (-1 / 2))) * a := by
          ring
      _ = 2 * a := by rw [h2]; ring
  let L : R⟦X⟧ := binomialSeries R a * rescale (-1 : R) (binomialSeries R (-a))
  let G : R⟦X⟧ := (binomialSeries R α).subst T
  have hL : (1 + X) * (1 - X) * d⁄dX L = C (2 * a) * L := by
    have h1 : (1 + X) * d⁄dX (binomialSeries R a) = C a * binomialSeries R a := by
      simpa [smul_eq_C_mul] using one_add_X_mul_derivative_binomialSeries (A := R) a
    have h2 : (1 - X) * d⁄dX (rescale (-1 : R) (binomialSeries R (-a))) =
        C a * rescale (-1 : R) (binomialSeries R (-a)) := by
      simpa [sub_eq_add_neg] using mul_derivative_rescale_binomialSeries (-1 : R) (-a)
    calc
      (1 + X) * (1 - X) * d⁄dX L
          = (1 - X) * ((1 + X) * d⁄dX (binomialSeries R a)) *
                rescale (-1 : R) (binomialSeries R (-a)) +
              (1 + X) * binomialSeries R a *
                ((1 - X) * d⁄dX (rescale (-1 : R) (binomialSeries R (-a)))) := by
            dsimp [L]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
      _ = (1 - X) * (C a * binomialSeries R a) * rescale (-1 : R) (binomialSeries R (-a)) +
            (1 + X) * binomialSeries R a * (C a * rescale (-1 : R) (binomialSeries R (-a))) := by
            rw [h1, h2]
      _ = C (2 * a) * L := by
            dsimp [L]; rw [map_mul, map_ofNat]; ring
  have hG_sub : (1 + T) * (d⁄dX (binomialSeries R α)).subst T = C α * G := by
    simpa [G, smul_eq_C_mul] using one_add_mul_subst_derivative_binomialSeries (A := R) α hT
  have hG_mul : (1 - X) * ((1 + X) * (1 - X) * d⁄dX G) = (1 - X) * (C (2 * a) * G) := by
    have hG' : (1 + X) * (1 - X) ^ 2 * d⁄dX G = (1 + X) ^ 3 * (1 + T) * d⁄dX G := by
      rw [← h1T]; ring
    rw [show (1 - X : R⟦X⟧) * ((1 + X) * (1 - X) * d⁄dX G) = (1 + X) * (1 - X) ^ 2 * d⁄dX G by
        ring, hG']
    dsimp [G]
    rw [derivative_subst hT]
    have hCα : C α * C (-4 : R) = C (2 * a) := by
      rw [← map_mul, mul_comm, hα]
    calc
      (1 + X) ^ 3 * (1 + T) * ((d⁄dX (binomialSeries R α)).subst T * d⁄dX T)
          = ((1 + T) * (d⁄dX (binomialSeries R α)).subst T) * ((1 + X) ^ 3 * d⁄dX T) := by ring
      _ = (C α * G) * (C (-4 : R) * (1 - X)) := by rw [hG_sub, hdT]
      _ = (1 - X) * ((C α * C (-4 : R)) * G) := by ring
      _ = (1 - X) * (C (2 * a) * G) := by rw [hCα]
  have hG : (1 + X) * (1 - X) * d⁄dX G = C (2 * a) * G := by
    have hU' := congrArg (U * ·) hG_mul
    simpa only [← mul_assoc, mul_comm U (1 - X), hU, one_mul] using hU'
  have hcL : constantCoeff L = 1 := by
    dsimp [L]
    rw [map_mul, constantCoeff_rescale, binomialSeries_constantCoeff,
      binomialSeries_constantCoeff, mul_one]
  have hcG : constantCoeff G = 1 := by
    dsimp [G]
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hT0,
      binomialSeries_constantCoeff, map_one]
  exact eq_of_mul_derivative_eq_mul (by simp) (hcL.trans hcG.symm) hL hG

/-- Second general mixed-sign binomial coefficient formula over a commutative `ℚ`-algebra binomial
ring `R`: `[X^n] ((1 + X)^(2n - 1 + a) * (1 - X)^(1 - a)) = (-4)^n * Ring.choose (-a / 2) n`,
with `-a / 2` written as `algebraMap ℚ R (-1 / 2) * a`. -/
theorem coeff_one_add_binomialSeries_mul_one_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (n : ℕ) (a : R) :
    coeff n (binomialSeries R ((2 * n : R) - 1 + a) *
        rescale (-1 : R) (binomialSeries R (1 - a))) =
      (-4 : R) ^ n * Ring.choose (algebraMap ℚ R (-1 / 2) * a) n := by
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_rescale,
      binomialSeries_constantCoeff, binomialSeries_constantCoeff, mul_one, pow_zero,
      Ring.choose_zero_right, mul_one]
  | succ m =>
    let n : ℕ := m + 1
    let V : R⟦X⟧ := rescale (-1 : R) (invOneSubPow R 2).val
    have hV : (1 + X) ^ 2 * V = 1 := by
      have h0 := congrArg (rescale (-1 : R)) (invOneSubPow R 2).inv_val
      rw [invOneSubPow_inv_eq_one_sub_pow] at h0
      simpa [V, map_pow, map_sub, map_one, rescale_neg_one_X, sub_neg_eq_add] using h0
    let α : R := algebraMap ℚ R (-1 / 2) * a
    have hsplit : binomialSeries R (2 * (n : R) - 1 + a) *
        rescale (-1 : R) (binomialSeries R (1 - a)) =
        ((1 + X) ^ (2 * n - 1) * (1 - X)) *
          (binomialSeries R α).subst (X * (C (-4 : R) * V)) := by
      have hexp1 : 2 * (n : R) - 1 + a = ((2 * n - 1 : ℕ) : R) + a := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul]; push_cast; ring
      have hexp2 : (1 - a : R) = ((1 : ℕ) : R) + (-a) := by push_cast; ring
      rw [hexp1, hexp2, binomialSeries_add, binomialSeries_add, binomialSeries_nat,
        binomialSeries_nat, pow_one, map_mul, map_add, map_one, rescale_neg_one_X,
        ← sub_eq_add_neg, ← binomialSeries_mul_rescale_neg_one a]
      ring
    rw [hsplit, coeff_mul_subst_X_mul n ((1 + X) ^ (2 * n - 1) * (1 - X)) (binomialSeries R α)
      (C (-4 : R) * V), sum_eq_single n]
    · have hV0 : constantCoeff V = 1 := by
        have := congrArg (constantCoeff (R := R)) hV
        simpa using this
      have h0 : constantCoeff ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X) * V ^ n) = 1 := by
        simp [hV0]
      have hcoeffX :
          coeff n (X ^ n * ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X) * V ^ n)) = 1 := by
        have hc := coeff_X_pow_mul ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X) * V ^ n) n 0
        rwa [zero_add, coeff_zero_eq_constantCoeff_apply, h0] at hc
      rw [binomialSeries_coeff, smul_eq_mul, mul_one,
        show ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X)) * X ^ n * (C (-4 : R) * V) ^ n =
          C ((-4 : R) ^ n) * (X ^ n * ((1 + X) ^ (2 * n - 1) * (1 - X) * V ^ n)) by
            rw [mul_pow, ← map_pow]; ring,
        coeff_C_mul, hcoeffX, mul_one]
      dsimp [n]
      ring
    · intro k hk _
      have hkn : k < n := by rw [mem_range] at hk; omega
      let d : ℕ := n - k
      have hd1 : 1 ≤ d := by omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le' hd1
      have hexp : 2 * n - 1 = 2 * k + (2 * e + 1) := by omega
      have hpow : ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X)) * X ^ k * (C (-4 : R) * V) ^ k =
          C ((-4 : R) ^ k) * (X ^ k * ((1 - X) * (1 + X) ^ (2 * e + 1))) := by
        rw [mul_pow, ← map_pow]
        calc
          ((1 + X : R⟦X⟧) ^ (2 * n - 1) * (1 - X)) * X ^ k * (C ((-4 : R) ^ k) * V ^ k)
              = C ((-4 : R) ^ k) *
                  (X ^ k * ((1 - X) * (1 + X) ^ (2 * e + 1) * ((1 + X) ^ 2 * V) ^ k)) := by
                rw [hexp, pow_add, pow_mul, mul_pow]; ring
          _ = C ((-4 : R) ^ k) * (X ^ k * ((1 - X) * (1 + X) ^ (2 * e + 1))) := by
                rw [hV, one_pow, mul_one]
      have hzero : coeff n (X ^ k * ((1 - X : R⟦X⟧) * (1 + X) ^ (2 * e + 1))) = 0 := by
        have hnk : d + k = n := by omega
        rw [← hnk, coeff_X_pow_mul, he, sub_mul, one_mul, map_sub, coeff_succ_X_mul]
        have hcoe : (1 + X : R⟦X⟧) ^ (2 * e + 1) =
            (((1 + Polynomial.X : Polynomial R) ^ (2 * e + 1) : Polynomial R) : R⟦X⟧) := by
          simp
        rw [hcoe, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow,
          Polynomial.coeff_one_add_X_pow]
        have hsymm : (2 * e + 1).choose (e + 1) = (2 * e + 1).choose e := by
          rw [← Nat.choose_symm (by omega : e + 1 ≤ 2 * e + 1),
            show 2 * e + 1 - (e + 1) = e by omega]
        rw [hsymm, sub_self]
      rw [hpow, coeff_C_mul, hzero, mul_zero, mul_zero]
    · simp

/-- Characteristic-zero field version of `coeff_one_add_binomialSeries_mul_one_sub`, written
directly with `-a / 2`. -/
theorem coeff_one_add_binomialSeries_mul_one_sub_field {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) :
    coeff n (binomialSeries K ((2 * n : K) - 1 + a) *
        rescale (-1 : K) (binomialSeries K (1 - a))) =
      (-4 : K) ^ n * Ring.choose (-a / 2) n := by
  have h := coeff_one_add_binomialSeries_mul_one_sub (R := K) n a
  have ha : algebraMap ℚ K (-1 / 2) * a = -a / 2 := by
    rw [map_div₀, map_neg, map_one, map_ofNat]
    ring
  rwa [ha] at h

end BinomialCoeffFormulas

/-! ### 4. Concrete Rational Witnesses -/
section Witnesses

/-- Non-pole rational agreement witness: at `N = 2, b = 1, c = 3, z = 1 / 2`, `(3)_2 = 12 ≠ 0`
and `(3)_2 * ₂F₁(-2, 1; 3; 1/2) = desingularizedHypergeom 2 1 3 (1/2) = 17 / 2`. -/
theorem desingularizedHypergeom_nonpole_witness_rat :
    (ascPochhammer ℚ 2).eval (3 : ℚ) ≠ 0 ∧
      (ascPochhammer ℚ 2).eval (3 : ℚ) *
          ordinaryHypergeometric (-((2 : ℕ) : ℚ)) 1 3 (1 / 2 : ℚ) = 17 / 2 ∧
      desingularizedHypergeom 2 (1 : ℚ) 3 (1 / 2) = 17 / 2 := by
  have hne : (ascPochhammer ℚ 2).eval (3 : ℚ) ≠ 0 := by
    norm_num [ascPochhammer_succ_eval]
  have hdes : desingularizedHypergeom 2 (1 : ℚ) 3 (1 / 2) = 17 / 2 := by
    rw [desingularizedHypergeom_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp [ascPochhammer_succ_eval]
    norm_num
  refine ⟨hne, ?_, hdes⟩
  rw [desingularizedHypergeom_eq_ascPochhammer_mul_ordinaryHypergeometric (1 : ℚ) (1 / 2) hne,
    hdes]

/-- Pole rational witness at `c = -1`: at `N = 2, b = 1, c = -1, z = 2`, `(c)_2 = 0` so the
classical `₂F₁` bridge degenerates (`0 ≠ 8`), whereas `desingularizedHypergeom 2 1 (-1) 2 = 8`. -/
theorem desingularizedHypergeom_pole_witness_rat :
    (ascPochhammer ℚ 2).eval (-1 : ℚ) = 0 ∧
      desingularizedHypergeom 2 (1 : ℚ) (-1) 2 = 8 ∧
      (ascPochhammer ℚ 2).eval (-1 : ℚ) *
          ordinaryHypergeometric (-((2 : ℕ) : ℚ)) 1 (-1) (2 : ℚ) ≠
        desingularizedHypergeom 2 (1 : ℚ) (-1) 2 := by
  have hzero : (ascPochhammer ℚ 2).eval (-1 : ℚ) = 0 := by
    simp [ascPochhammer_succ_eval]
  have hdes : desingularizedHypergeom 2 (1 : ℚ) (-1) 2 = 8 := by
    rw [desingularizedHypergeom_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp [ascPochhammer_succ_eval]
    norm_num
  refine ⟨hzero, hdes, ?_⟩
  rw [hzero, zero_mul, hdes]
  norm_num

end Witnesses

end Hypergeometric

end
