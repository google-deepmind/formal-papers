module

public import PaperLib.FieldTheory.FiniteDirection.Redei
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Bivariate Rédei Polynomials for Affine Blocking Sets over Finite Fields

Bivariate Rédei polynomial decomposition, coprimality under affine minimality, Hasse--Schmidt
derivative vanishing, and line-intersection multiplicity congruences for non-vertical affine
blocking sets `U : Finset (K × K)` over finite fields `K`, proved under standard Lean axioms.

## Main declarations

* `Projectivization.BivariateTotDegLe`, `Projectivization.bivariateTotDegLe_def`,
  `Projectivization.bivariateTotDegLe_iff`: total-degree bound `≤ d` on `P : (Polynomial K)[X]`.
* `Projectivization.hasseDerivY`, `Projectivization.hasseDerivY_def`,
  `Projectivization.coeff_hasseDerivY`: coefficientwise Hasse--Schmidt derivative in `Y`.
* `Projectivization.affineRedeiPoly`, `Projectivization.affineRedeiPoly_def`,
  `Projectivization.monic_affineRedeiPoly`, `Projectivization.natDegree_affineRedeiPoly`,
  `Projectivization.bivariateTotDegLe_affineRedeiPoly`, `Projectivization.evalY_affineRedeiPoly`:
  bivariate Rédei polynomial `∏ u ∈ U, (X + C (C u.1 * Y - C u.2))` and its basic properties.
* `Projectivization.exists_affineRedeiPoly_decomp`,
  `Projectivization.not_irreducible_dvd_both_of_minimal_affine`: Szőnyi's bivariate polynomial
  division identity and coprimality under non-vertical affine minimality.
* `Projectivization.hasseDeriv_eq_zero_of_affine_inter_dvd`: bridge from `ringChar K ^ e`
  divisibility of affine line excesses to sub-`p ^ e` Hasse derivative vanishing of `G` and `F`.
* `Projectivization.hasseDeriv_pow_vanish_of_small_affine`: inductive Hasse--Schmidt derivative
  lifting from `ringChar K ^ e` to `ringChar K ^ (e + 1)` under `(s + 2) * k' - s < q + k'`.
* `Projectivization.exists_minimal_affine_blocking_redei_zmod_two`,
  `Projectivization.exists_minimal_affine_blocking_redei_zmod_three`: concrete witnesses over
  `ZMod 2` and `ZMod 3`.

## References

* Sam Adriaensen, Peter Sziklai, Zsuzsa Weiner, *A note on short minimal codes from
  subgeometries*, arXiv:2511.15372 (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Projectivization

/-! ### 1. Bivariate Total Degree, Inner Hasse Derivatives, and Affine Rédei Polynomials -/

section Defs

variable {K : Type*}

/-- Total-degree bound `≤ d` on a bivariate polynomial `P : (Polynomial K)[X]`, expressed via the
inner `Y`-degrees of its `X^i`-coefficients. -/
def BivariateTotDegLe [Semiring K] (d : ℕ) (P : (Polynomial K)[X]) : Prop :=
  ∀ i : ℕ, (i ≤ d → (P.coeff i).natDegree + i ≤ d) ∧ (d < i → P.coeff i = 0)

/-- Definitional unfolding of `Projectivization.BivariateTotDegLe`. -/
theorem bivariateTotDegLe_def [Semiring K] (d : ℕ) (P : (Polynomial K)[X]) :
    BivariateTotDegLe d P ↔
      ∀ i : ℕ, (i ≤ d → (P.coeff i).natDegree + i ≤ d) ∧ (d < i → P.coeff i = 0) := by
  rfl

/-- Characterization of `Projectivization.BivariateTotDegLe` in terms of `X`-coefficients. -/
theorem bivariateTotDegLe_iff [Semiring K] {d : ℕ} {P : (Polynomial K)[X]} :
    BivariateTotDegLe d P ↔
      ∀ i : ℕ, (i ≤ d → (P.coeff i).natDegree + i ≤ d) ∧ (d < i → P.coeff i = 0) := by
  rfl

/-- Coefficientwise `k`-th Hasse--Schmidt derivative in the inner variable `Y` on
`(Polynomial K)[X]`. -/
noncomputable def hasseDerivY [Semiring K] (k : ℕ) (P : (Polynomial K)[X]) : (Polynomial K)[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial i (Polynomial.hasseDeriv k (P.coeff i))

/-- Definitional unfolding of `Projectivization.hasseDerivY`. -/
theorem hasseDerivY_def [Semiring K] (k : ℕ) (P : (Polynomial K)[X]) :
    hasseDerivY k P =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial i (Polynomial.hasseDeriv k (P.coeff i)) := by
  rfl

/-- The `X^i`-coefficient of `hasseDerivY k P` is `Polynomial.hasseDeriv k (P.coeff i)`. -/
@[simp, grind =]
theorem coeff_hasseDerivY [Semiring K] (k : ℕ) (P : (Polynomial K)[X]) (i : ℕ) :
    (hasseDerivY k P).coeff i = Polynomial.hasseDeriv k (P.coeff i) := by
  simp only [hasseDerivY, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- The bivariate Rédei polynomial in `(Polynomial K)[X]` associated to a finite affine point set
`U : Finset (K × K)`. -/
noncomputable def affineRedeiPoly [CommRing K] (U : Finset (K × K)) : (Polynomial K)[X] :=
  ∏ u ∈ U, (Polynomial.X + Polynomial.C (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))

/-- Definitional unfolding of `Projectivization.affineRedeiPoly`. -/
theorem affineRedeiPoly_def [CommRing K] (U : Finset (K × K)) :
    affineRedeiPoly U =
      ∏ u ∈ U,
        (Polynomial.X + Polynomial.C (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2)) := by
  rfl

private noncomputable def linFactor [CommRing K] (a b : K) : (Polynomial K)[X] :=
  Polynomial.X + Polynomial.C (Polynomial.C a * Polynomial.X - Polynomial.C b)

private lemma affineRedeiPoly_eq_prod_linFactor [CommRing K] (U : Finset (K × K)) :
    affineRedeiPoly U = ∏ u ∈ U, linFactor u.1 u.2 := rfl

private lemma linFactor_eq_X_sub_C [CommRing K] (a b : K) :
    linFactor a b =
      Polynomial.X - Polynomial.C (Polynomial.C b - Polynomial.C a * Polynomial.X) := by
  simp only [linFactor, map_sub]; ring

private lemma linFactor_monic [CommRing K] (a b : K) : (linFactor a b).Monic := by
  rw [linFactor_eq_X_sub_C]; exact Polynomial.monic_X_sub_C _

private lemma linFactor_ne_zero [CommRing K] [Nontrivial K] (a b : K) : linFactor a b ≠ 0 :=
  (linFactor_monic a b).ne_zero

private lemma natDegree_linFactor [CommRing K] [Nontrivial K] (a b : K) :
    (linFactor a b).natDegree = 1 := by
  rw [linFactor_eq_X_sub_C]; exact Polynomial.natDegree_X_sub_C _

private lemma linFactor_inj [CommRing K] {a₁ b₁ a₂ b₂ : K}
    (h : linFactor a₁ b₁ = linFactor a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff 0) h
  simp only [linFactor, Polynomial.coeff_add, Polynomial.coeff_X_zero, zero_add,
    Polynomial.coeff_C_zero] at h0
  exact ⟨by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) h0,
    by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) h0⟩

private lemma bivariateTotDegLe_mono [Semiring K] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {P : (Polynomial K)[X]} (hP : BivariateTotDegLe d₁ P) : BivariateTotDegLe d₂ P := fun i ↦ by
  refine ⟨fun hi ↦ ?_, fun hi ↦ (hP i).2 (hd.trans_lt hi)⟩
  by_cases hi1 : i ≤ d₁
  · exact ((hP i).1 hi1).trans hd
  · rw [(hP i).2 (not_le.mp hi1), Polynomial.natDegree_zero, zero_add]; exact hi

private lemma bivariateTotDegLe_add [Semiring K] {d : ℕ} {P Q : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d P) (hQ : BivariateTotDegLe d Q) : BivariateTotDegLe d (P + Q) :=
  fun i ↦ by
    refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [Polynomial.coeff_add, (hP i).2 hi, (hQ i).2 hi, add_zero]⟩
    rw [Polynomial.coeff_add]
    have hp := (hP i).1 hi; have hq := (hQ i).1 hi
    have h1 := (Polynomial.natDegree_add_le (P.coeff i) (Q.coeff i)).trans
      (Nat.max_le.mpr ⟨by omega, by omega⟩ : _ ≤ d - i)
    omega

private lemma bivariateTotDegLe_neg [Ring K] {d : ℕ} {P : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d P) : BivariateTotDegLe d (-P) := fun i ↦ by
  rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
  exact ⟨(hP i).1, fun hi ↦ by rw [(hP i).2 hi, neg_zero]⟩

private lemma bivariateTotDegLe_sub [Ring K] {d : ℕ} {P Q : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d P) (hQ : BivariateTotDegLe d Q) : BivariateTotDegLe d (P - Q) := by
  rw [sub_eq_add_neg]; exact bivariateTotDegLe_add hP (bivariateTotDegLe_neg hQ)

private lemma bivariateTotDegLe_mul [Semiring K] {d₁ d₂ : ℕ} {P Q : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d₁ P) (hQ : BivariateTotDegLe d₂ Q) :
    BivariateTotDegLe (d₁ + d₂) (P * Q) := fun i ↦ by
  rw [Polynomial.coeff_mul]
  refine ⟨fun hi ↦ ?_, fun hi ↦ Finset.sum_eq_zero fun x hx ↦ ?_⟩
  · have hsum : (∑ x ∈ Finset.antidiagonal i, P.coeff x.1 * Q.coeff x.2).natDegree ≤
        d₁ + d₂ - i := by
      refine Polynomial.natDegree_sum_le_of_forall_le (s := Finset.antidiagonal i) _ fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : d₁ < x.1
      · rw [(hP x.1).2 h1]; simp
      · by_cases h2 : d₂ < x.2
        · rw [(hQ x.2).2 h2]; simp
        · refine Polynomial.natDegree_mul_le.trans ?_
          have hp1 := (hP x.1).1 (not_lt.mp h1); have hq2 := (hQ x.2).1 (not_lt.mp h2); omega
    omega
  · rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : d₁ < x.1
    · rw [(hP x.1).2 h1, zero_mul]
    · rw [(hQ x.2).2 (by omega), mul_zero]

private lemma bivariateTotDegLe_hasseDeriv_X [Semiring K] {d k : ℕ} {P : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d P) : BivariateTotDegLe (d - k) (Polynomial.hasseDeriv k P) :=
  fun i ↦ by
    rw [Polynomial.hasseDeriv_coeff]
    refine ⟨fun hi ↦ ?_, fun hi ↦ by rw [(hP (i + k)).2 (by omega), mul_zero]⟩
    by_cases hik : i + k ≤ d
    · rw [← Polynomial.C_eq_natCast]
      have hle := Polynomial.natDegree_C_mul_le (((i + k).choose k : ℕ) : K) (P.coeff (i + k))
      have hp := (hP (i + k)).1 hik; omega
    · rw [(hP (i + k)).2 (not_le.mp hik), mul_zero, Polynomial.natDegree_zero, zero_add]; exact hi

private lemma bivariateTotDegLe_hasseDerivY [Semiring K] {d k : ℕ} {P : (Polynomial K)[X]}
    (hP : BivariateTotDegLe d P) : BivariateTotDegLe (d - k) (hasseDerivY k P) := fun i ↦ by
  rw [coeff_hasseDerivY]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · by_cases hid : i ≤ d
    · have hd_le : (Polynomial.hasseDeriv k (P.coeff i)).natDegree ≤ (P.coeff i).natDegree - k :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
          rw [Polynomial.hasseDeriv_coeff,
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.coeff i).natDegree < m + k),
            mul_zero]
      have hp := (hP i).1 hid; omega
    · rw [(hP i).2 (not_le.mp hid), map_zero, Polynomial.natDegree_zero, zero_add]; exact hi
  · by_cases hdi : d < i
    · rw [(hP i).2 hdi, map_zero]
    · have hp := (hP i).1 (not_lt.mp hdi)
      ext m; rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (P.coeff i).natDegree < m + k),
        mul_zero]

private lemma bivariateTotDegLe_linFactor [CommRing K] (a b : K) :
    BivariateTotDegLe 1 (linFactor a b) := fun i ↦ by
  cases i with
  | zero =>
    simp only [linFactor, Polynomial.coeff_add, Polynomial.coeff_X_zero, zero_add,
      Polynomial.coeff_C_zero, Nat.add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, and_true]
    intro _
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
  | succ j =>
    cases j with
    | zero => simp [linFactor]
    | succ m => simp [linFactor, Polynomial.coeff_X]

/-- For every `U : Finset (K × K)`, `affineRedeiPoly U` is monic in `X`. -/
theorem monic_affineRedeiPoly [CommRing K] (U : Finset (K × K)) : (affineRedeiPoly U).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun u _ ↦ linFactor_monic u.1 u.2

/-- Over a nontrivial commutative ring `K`, `affineRedeiPoly U` has `X`-degree `U.card`. -/
@[simp]
theorem natDegree_affineRedeiPoly [CommRing K] [Nontrivial K] (U : Finset (K × K)) :
    (affineRedeiPoly U).natDegree = U.card := by
  rw [affineRedeiPoly_eq_prod_linFactor,
    Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ linFactor_monic u.1 u.2]
  simp [natDegree_linFactor]

/-- For every `U : Finset (K × K)`, `affineRedeiPoly U` has bivariate total degree at most
`U.card`. -/
theorem bivariateTotDegLe_affineRedeiPoly [CommRing K] (U : Finset (K × K)) :
    BivariateTotDegLe U.card (affineRedeiPoly U) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro i; cases i with
    | zero => simp [affineRedeiPoly]
    | succ m => simp [affineRedeiPoly, Polynomial.coeff_one]
  | @insert u S hu ih =>
    rw [affineRedeiPoly_eq_prod_linFactor, Finset.prod_insert hu,
      Finset.card_insert_of_notMem hu, add_comm]
    exact bivariateTotDegLe_mul (bivariateTotDegLe_linFactor u.1 u.2) ih

/-- Specializing `Y = y₀` in `affineRedeiPoly U` yields `∏ u ∈ U, (X - C (u.2 - u.1 * y₀))`. -/
@[simp, grind =]
theorem evalY_affineRedeiPoly [CommRing K] (U : Finset (K × K)) (y₀ : K) :
    FiniteField.evalY y₀ (affineRedeiPoly U) =
      ∏ u ∈ U, (Polynomial.X - Polynomial.C (u.2 - u.1 * y₀)) := by
  rw [affineRedeiPoly_eq_prod_linFactor, map_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [linFactor_eq_X_sub_C, map_sub, FiniteField.evalY_X, FiniteField.evalY_C,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_comm]

end Defs

/-! ### 2. Polynomial Decomposition and Coprimality under Affine Minimality -/

section DecompAndCoprime

variable {K : Type*} [Field K]

private lemma evalY_X_pow_natCard_sub_X (y₀ : K) :
    FiniteField.evalY y₀ (Polynomial.X ^ Nat.card K - Polynomial.X) =
      Polynomial.X ^ Nat.card K - Polynomial.X := by
  simp [map_sub, map_pow]

private lemma evalY_C_X_pow_natCard_sub_X [Finite K] (y₀ : K) :
    FiniteField.evalY y₀ (Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X)) = 0 := by
  let _ := Fintype.ofFinite K
  rw [FiniteField.evalY_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self, map_zero]

private lemma evalY_decomp [Finite K] {U : Finset (K × K)} {G F : (Polynomial K)[X]}
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (y₀ : K) :
    (∏ u ∈ U, (Polynomial.X - Polynomial.C (u.2 - u.1 * y₀))) =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * FiniteField.evalY y₀ G := by
  have hev := congrArg (FiniteField.evalY y₀) hdecomp
  rwa [evalY_affineRedeiPoly, map_add, map_mul, map_mul, evalY_X_pow_natCard_sub_X,
    evalY_C_X_pow_natCard_sub_X, zero_mul, add_zero] at hev

private lemma eq_zero_of_natDegree_lt_card_of_eval_eq_zero [Finite K] {f : Polynomial K}
    (hdeg : f.natDegree < Nat.card K) (heval : ∀ x : K, f.eval x = 0) : f = 0 := by
  let _ := Fintype.ofFinite K
  by_contra hne
  have hdvd : (Polynomial.X ^ Nat.card K - Polynomial.X : Polynomial K) ∣ f := by
    rw [← FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X]
    exact Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
      (fun x _ ↦ Polynomial.dvd_iff_isRoot.mpr (heval x))
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  have hq1 : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hq1),
    Polynomial.natDegree_X_pow] at hle
  omega

private lemma coeff_X_pow_sub_X_mul (q : ℕ) (P : (Polynomial K)[X]) (i : ℕ) :
    ((Polynomial.X ^ q - Polynomial.X) * P).coeff i =
      (if q ≤ i then P.coeff (i - q) else 0) - (if 1 ≤ i then P.coeff (i - 1) else 0) := by
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  congr 1
  simpa using Polynomial.coeff_X_pow_mul' P 1 i

private lemma irreducible_linFactor (a b : K) : Irreducible (linFactor a b) := by
  refine ⟨fun hu ↦ ?_, fun P Q hPQ ↦ ?_⟩
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_linFactor] at hd; exact one_ne_zero hd
  · by_cases hP0 : P = 0
    · subst hP0; rw [zero_mul] at hPQ; exact absurd hPQ (linFactor_ne_zero a b)
    · by_cases hQ0 : Q = 0
      · subst hQ0; rw [mul_zero] at hPQ; exact absurd hPQ (linFactor_ne_zero a b)
      · have hdeg : P.natDegree + Q.natDegree = 1 := by
          rw [← Polynomial.natDegree_mul hP0 hQ0, ← hPQ, natDegree_linFactor]
        by_cases hPdeg : P.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hPdeg] at hPQ ⊢
          have hc1 := congrArg (fun R : (Polynomial K)[X] ↦ R.coeff 1) hPQ
          simp only [linFactor, Polynomial.coeff_add, Polynomial.coeff_X_one,
            Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_C_mul] at hc1
          exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one _ hc1.symm)
        · right
          have hQdeg : Q.natDegree = 0 := by omega
          rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg] at hPQ ⊢
          rw [mul_comm] at hPQ
          have hc1 := congrArg (fun R : (Polynomial K)[X] ↦ R.coeff 1) hPQ
          simp only [linFactor, Polynomial.coeff_add, Polynomial.coeff_X_one,
            Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_C_mul] at hc1
          exact Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one _ hc1.symm)

private lemma dvd_symm_of_irreducible {A : Type*} [CommMonoidWithZero A] {p q : A}
    (hp : Irreducible p) (hq : Irreducible q) (hpq : p ∣ q) : q ∣ p := by
  rcases hpq with ⟨u, rfl⟩
  rcases hq.isUnit_or_isUnit rfl with hup | hu
  · exact absurd hup hp.not_isUnit
  · rcases hu with ⟨v, rfl⟩
    exact ⟨↑v⁻¹, by simp [mul_assoc]⟩

/-- **Bivariate Rédei polynomial decomposition**: if `U : Finset (K × K)` over a finite field `K`
has cardinality `Nat.card K + k'` with `k' < Nat.card K` and meets every non-vertical affine line
`y₀ * x + y = c`, then `affineRedeiPoly U = (X ^ q - X) * G + C (Y ^ q - Y) * F` for polynomials
`G, F : (Polynomial K)[X]` of bivariate total degree at most `k'` with `G` monic of `X`-degree
`k'`. -/
theorem exists_affineRedeiPoly_decomp [Finite K] {U : Finset (K × K)} {k' : ℕ}
    (hcard : U.card = Nat.card K + k') (hk' : k' < Nat.card K)
    (hblock : ∀ y₀ c : K, ∃ u ∈ U, y₀ * u.1 + u.2 = c) :
    ∃ G F : (Polynomial K)[X],
      affineRedeiPoly U =
        (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
          Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F ∧
      BivariateTotDegLe k' G ∧ BivariateTotDegLe k' F ∧ G.Monic ∧ G.natDegree = k' := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  have hq1 : 1 < q := by
    change 1 < Nat.card K; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  set MX : (Polynomial K)[X] := Polynomial.X ^ q - Polynomial.X
  have hMX_mon : MX.Monic := Polynomial.monic_X_pow_sub (by simpa using hq1)
  have hMX_deg : MX.natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> [simp; simpa using hq1]
  have hMX_ne1 : MX ≠ 1 := fun h1 ↦ by rw [h1, Polynomial.natDegree_one] at hMX_deg; omega
  set G := affineRedeiPoly U /ₘ MX
  set rem := affineRedeiPoly U %ₘ MX
  have hdiv : affineRedeiPoly U = MX * G + rem := by
    have h1 := Polynomial.modByMonic_add_div (affineRedeiPoly U) MX
    linear_combination h1.symm
  have hrem_deg : rem.natDegree < q :=
    hMX_deg ▸ Polynomial.natDegree_modByMonic_lt (affineRedeiPoly U) hMX_mon hMX_ne1
  have hHdeg : (affineRedeiPoly U).natDegree = q + k' := (natDegree_affineRedeiPoly U).trans hcard
  have hG_ne : G ≠ 0 := fun hG0 ↦ by rw [hdiv, hG0, mul_zero, zero_add] at hHdeg; omega
  have hMXG_deg : (MX * G).natDegree = q + G.natDegree := by
    rw [Polynomial.natDegree_mul hMX_mon.ne_zero hG_ne, hMX_deg]
  have hG_deg : G.natDegree = k' := by
    have hH_eq : (affineRedeiPoly U).natDegree = (MX * G).natDegree := by
      rw [hdiv, Polynomial.natDegree_add_eq_left_of_natDegree_lt]; omega
    omega
  have hG_mon : G.Monic := by
    have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff (q + k')) hdiv
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < q + k'),
      add_zero, show (affineRedeiPoly U).coeff (q + k') = 1 from
        hHdeg ▸ (monic_affineRedeiPoly U).leadingCoeff] at hc
    have hMXGlead : (MX * G).coeff (q + k') = G.leadingCoeff := by
      rw [← (by omega : (MX * G).natDegree = q + k')]
      change (MX * G).leadingCoeff = G.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hMX_mon.leadingCoeff, one_mul]
    exact (hMXGlead ▸ hc).symm
  have heval_rem : ∀ y₀ : K, FiniteField.evalY y₀ rem = 0 := fun y₀ ↦ by
    have hev := congrArg (FiniteField.evalY y₀) hdiv
    rw [map_add, map_mul, evalY_X_pow_natCard_sub_X] at hev
    have hdvd_H : (Polynomial.X ^ q - Polynomial.X : Polynomial K) ∣
        FiniteField.evalY y₀ (affineRedeiPoly U) := by
      rw [← FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X]
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
        (fun c _ ↦ ?_)
      obtain ⟨u, huU, huc⟩ := hblock (-y₀) c
      rw [evalY_affineRedeiPoly, show c = u.2 - u.1 * y₀ by linear_combination -huc]
      exact Finset.dvd_prod_of_mem _ huU
    rcases hdvd_H with ⟨Q, hQ⟩
    have hdvd_rem : (Polynomial.X ^ q - Polynomial.X : Polynomial K) ∣ FiniteField.evalY y₀ rem :=
      ⟨Q - FiniteField.evalY y₀ G, by linear_combination hQ - hev⟩
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_rem hne
    have hdeg1 : (Polynomial.X ^ q - Polynomial.X : Polynomial K).natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> [simp; simpa using hq1]
    have hdeg2 : (FiniteField.evalY y₀ rem).natDegree ≤ rem.natDegree := Polynomial.natDegree_map_le
    omega
  have hdvd_coeff : ∀ i : ℕ, (Polynomial.X ^ q - Polynomial.X : Polynomial K) ∣ rem.coeff i :=
    fun i ↦ by
      rw [← FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X]
      exact Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab)))
        (fun y₀ _ ↦ by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← FiniteField.coeff_evalY,
            heval_rem y₀, Polynomial.coeff_zero])
  choose f_coeff hf_coeff using hdvd_coeff
  let F : (Polynomial K)[X] := ∑ i ∈ Finset.range q, Polynomial.monomial i (f_coeff i)
  have hF_coeff : ∀ i : ℕ, F.coeff i = if i < q then f_coeff i else 0 := fun i ↦ by
    simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq, Finset.mem_range]
  have hrem_eq : Polynomial.C (Polynomial.X ^ q - Polynomial.X) * F = rem := by
    ext i : 2; rw [Polynomial.coeff_C_mul, hF_coeff]
    by_cases hi : i < q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ← hf_coeff i]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hrem_deg.trans_le (not_lt.mp hi))]
  have hdecomp : affineRedeiPoly U = MX * G + Polynomial.C (Polynomial.X ^ q - Polynomial.X) * F :=
    by rw [hdiv, hrem_eq]
  have hG_high_deg : ∀ m : ℕ, k' ≤ m → (G.coeff m).natDegree = 0 := fun m hm ↦ by
    by_cases hmk : m = k'
    · subst hmk; have hlead : G.coeff G.natDegree = 1 := hG_mon.leadingCoeff
      rw [hG_deg] at hlead; simp [hlead]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < m)]; simp
  have htotG : BivariateTotDegLe k' G := fun j ↦ by
    refine ⟨fun hj ↦ ?_, fun hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.symm ▸ hj)⟩
    have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff (j + q)) hdecomp
    rw [Polynomial.coeff_add, hrem_eq,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < j + q), add_zero,
      coeff_X_pow_sub_X_mul q, ite_eq_left_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega), Nat.add_sub_cancel] at hc
    have hGj : G.coeff j = (affineRedeiPoly U).coeff (j + q) + G.coeff (j + q - 1) := by
      linear_combination -hc
    rw [hGj]
    have hH := (bivariateTotDegLe_affineRedeiPoly U (j + q)).1 (by rw [hcard]; omega)
    rw [hcard] at hH
    have hdeg_add : ((affineRedeiPoly U).coeff (j + q) + G.coeff (j + q - 1)).natDegree ≤ k' - j :=
      (Polynomial.natDegree_add_le _ _).trans
        (Nat.max_le.mpr ⟨by omega, by rw [hG_high_deg (j + q - 1) (by omega)]; omega⟩)
    omega
  set MY : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hMY_ne : MY ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hMY_deg : MY.natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> [simp; simpa using hq1]
  have hF_zero : ∀ i : ℕ, k' < i → F.coeff i = 0 := fun i hi ↦ by
    by_contra hFi
    have hiq : i < q := by
      by_contra hge; exact hFi (by rw [hF_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h hge)])
    have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff i) hdecomp
    rw [Polynomial.coeff_add, coeff_X_pow_sub_X_mul q,
      ite_eq_right_iff.mpr (by omega), zero_sub, Polynomial.coeff_C_mul] at hc
    have hprod_eq : MY * F.coeff i =
        (affineRedeiPoly U).coeff i + (if 1 ≤ i then G.coeff (i - 1) else 0) := by
      linear_combination hc.symm
    have hdeg_rhs :
        ((affineRedeiPoly U).coeff i + (if 1 ≤ i then G.coeff (i - 1) else 0)).natDegree ≤ q - 1 :=
      (Polynomial.natDegree_add_le _ _).trans (Nat.max_le.mpr ⟨by
        have hH := (bivariateTotDegLe_affineRedeiPoly U i).1 (by rw [hcard]; omega)
        rw [hcard] at hH; omega, by
        split_ifs with h1 <;> [ (rw [hG_high_deg (i - 1) (by omega)]; omega); simp ]⟩)
    rw [← hprod_eq, Polynomial.natDegree_mul hMY_ne hFi, hMY_deg] at hdeg_rhs
    omega
  have htotF : BivariateTotDegLe k' F := fun i ↦ by
    refine ⟨fun hi ↦ ?_, hF_zero i⟩
    by_cases hFi : F.coeff i = 0
    · simp [hFi, hi]
    · have hiq : i < q := by omega
      have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff i) hdecomp
      rw [Polynomial.coeff_add, coeff_X_pow_sub_X_mul q,
        ite_eq_right_iff.mpr (by omega), zero_sub, Polynomial.coeff_C_mul] at hc
      have hprod_eq : MY * F.coeff i =
          (affineRedeiPoly U).coeff i + (if 1 ≤ i then G.coeff (i - 1) else 0) := by
        linear_combination hc.symm
      have hdeg_rhs : ((affineRedeiPoly U).coeff i +
          (if 1 ≤ i then G.coeff (i - 1) else 0)).natDegree ≤ q + k' - i :=
        (Polynomial.natDegree_add_le _ _).trans (Nat.max_le.mpr ⟨by
          have hH := (bivariateTotDegLe_affineRedeiPoly U i).1 (by rw [hcard]; omega)
          rw [hcard] at hH; omega, by
          split_ifs with h1 <;> [ (have hG := (htotG (i - 1)).1 (by omega); omega); simp ]⟩)
      rw [← hprod_eq, Polynomial.natDegree_mul hMY_ne hFi, hMY_deg] at hdeg_rhs
      omega
  exact ⟨G, F, hdecomp, htotG, htotF, hG_mon, hG_deg⟩

/-- **Coprimality under affine minimality**: if `U : Finset (K × K)` is minimal with respect to
blocking all non-vertical affine lines over a finite field `K`, then the quotient components `G`
and `F` in the Rédei decomposition share no irreducible factor in `(Polynomial K)[X]`. -/
theorem not_irreducible_dvd_both_of_minimal_affine [Finite K] {U : Finset (K × K)}
    {G F : (Polynomial K)[X]}
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (hminU : ∀ u₀ ∈ U, ¬ ∀ y₀ c : K, ∃ u ∈ U, u ≠ u₀ ∧ y₀ * u.1 + u.2 = c) :
    ∀ ϖ : (Polynomial K)[X], Irreducible ϖ → ¬ (ϖ ∣ G ∧ ϖ ∣ F) := by
  classical
  let _ := Fintype.ofFinite K
  intro ϖ hϖ ⟨hdG, hdF⟩
  have hprime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  have hdH : ϖ ∣ ∏ u ∈ U, linFactor u.1 u.2 := by
    rw [← affineRedeiPoly_eq_prod_linFactor, hdecomp]
    exact dvd_add (dvd_mul_of_dvd_right hdG _) (dvd_mul_of_dvd_right hdF _)
  obtain ⟨u₀, hu₀, hdu₀⟩ := hprime.exists_mem_finset_dvd hdH
  have hL_dvd_ϖ : linFactor u₀.1 u₀.2 ∣ ϖ :=
    dvd_symm_of_irreducible hϖ (irreducible_linFactor u₀.1 u₀.2) hdu₀
  rcases dvd_trans hL_dvd_ϖ hdG with ⟨G₁, rfl⟩
  rcases dvd_trans hL_dvd_ϖ hdF with ⟨F₁, rfl⟩
  have hdecomp₁ : affineRedeiPoly (U.erase u₀) =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G₁ +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F₁ := by
    apply mul_left_cancel₀ (linFactor_ne_zero u₀.1 u₀.2)
    calc linFactor u₀.1 u₀.2 * affineRedeiPoly (U.erase u₀)
        = affineRedeiPoly U := by
            rw [affineRedeiPoly_eq_prod_linFactor, affineRedeiPoly_eq_prod_linFactor]
            exact Finset.mul_prod_erase U (fun u ↦ linFactor u.1 u.2) hu₀
      _ = (Polynomial.X ^ Nat.card K - Polynomial.X) * (linFactor u₀.1 u₀.2 * G₁) +
            Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) *
              (linFactor u₀.1 u₀.2 * F₁) := hdecomp
      _ = linFactor u₀.1 u₀.2 * ((Polynomial.X ^ Nat.card K - Polynomial.X) * G₁ +
            Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F₁) := by ring
  apply hminU u₀ hu₀
  intro y₀ c
  have hev := evalY_decomp hdecomp₁ (-y₀)
  have hroot : Polynomial.IsRoot
      (∏ u ∈ U.erase u₀, (Polynomial.X - Polynomial.C (u.2 - u.1 * -y₀))) c := by
    rw [Polynomial.IsRoot.def, hev, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Nat.card_eq_fintype_card, FiniteField.pow_card,
      sub_self, zero_mul]
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨u, hu, huc⟩ := hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at huc
  exact ⟨u, (Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1, by linear_combination -huc⟩

end DecompAndCoprime

/-! ### 3. Bridge Between Affine Line Multiplicities and Hasse Derivatives -/

section MultiplicityBridge

variable {K : Type*} [Field K]

private lemma prod_X_sub_C_pow_eq_mul_pow [Fintype K] {s : ℕ} {m : K → ℕ}
    (hm1 : ∀ c : K, 1 ≤ m c) (hdvd : ∀ c : K, s ∣ m c - 1) :
    (∏ c : K, (Polynomial.X - Polynomial.C c) ^ m c) =
      (Polynomial.X ^ Nat.card K - Polynomial.X) *
        (∏ c : K, (Polynomial.X - Polynomial.C c) ^ ((m c - 1) / s)) ^ s := by
  have hsplit : (∏ c : K, (Polynomial.X - Polynomial.C c) ^ m c) =
      (∏ c : K, (Polynomial.X - Polynomial.C c)) *
        ∏ c : K, (Polynomial.X - Polynomial.C c) ^ (m c - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    conv_lhs => rw [show m c = 1 + (m c - 1) by have := hm1 c; omega, pow_add, pow_one]
  rw [hsplit, FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun c _ ↦ by rw [← pow_mul, Nat.div_mul_cancel (hdvd c)]

private lemma hasseDeriv_eval_C (j : ℕ) (x₀ : K) (P : (Polynomial K)[X]) :
    Polynomial.hasseDeriv j (P.eval (Polynomial.C x₀)) =
      (hasseDerivY j P).eval (Polynomial.C x₀) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have hy : hasseDerivY j (P + Q) = hasseDerivY j P + hasseDerivY j Q := by
      ext i : 2; simp [map_add]
    rw [Polynomial.eval_add, map_add, ihP, ihQ, hy, Polynomial.eval_add]
  | monomial i p =>
    have hy : hasseDerivY j (Polynomial.monomial i p) =
        Polynomial.monomial i (Polynomial.hasseDeriv j p) := by
      ext n : 2
      rw [coeff_hasseDerivY, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
      split_ifs <;> simp
    rw [hy, Polynomial.eval_monomial, Polynomial.eval_monomial, ← Polynomial.C_pow,
      mul_comm p, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, Polynomial.smul_eq_C_mul,
      mul_comm]

private noncomputable def sliceCoeff (m : ℕ) (P : (Polynomial K)[X]) : Polynomial K :=
  ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i ((P.coeff i).coeff m)

private lemma coeff_sliceCoeff (m : ℕ) (P : (Polynomial K)[X]) (i : ℕ) :
    (sliceCoeff m P).coeff i = (P.coeff i).coeff m := by
  simp only [sliceCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      Polynomial.coeff_zero]

private lemma natDegree_sliceCoeff_le (m : ℕ) (P : (Polynomial K)[X]) :
    (sliceCoeff m P).natDegree ≤ P.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_sliceCoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.coeff_zero]

private lemma eval_sliceCoeff (m : ℕ) (P : (Polynomial K)[X]) (x₀ : K) :
    (sliceCoeff m P).eval x₀ = (P.eval (Polynomial.C x₀)).coeff m := by
  change (Polynomial.evalRingHom x₀) (sliceCoeff m P) = _
  rw [sliceCoeff, map_sum, Polynomial.eval_eq_sum_range, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (Polynomial.monomial i ((P.coeff i).coeff m)).eval x₀ = _
  rw [Polynomial.eval_monomial, ← Polynomial.C_pow, mul_comm (P.coeff i),
    Polynomial.coeff_C_mul, mul_comm]

/-- **Multiplicity-to-Hasse-derivative bridge**: if `U : Finset (K × K)` satisfies the Rédei
decomposition with `BivariateTotDegLe k' G` and `BivariateTotDegLe k' F` (`k' < Nat.card K`), and
every non-vertical affine line `y₀ * x + y = c` meets `U` in `m ≥ 1` points with
`ringChar K ^ e ∣ m - 1`, then all positive Hasse--Schmidt derivatives of order `< ringChar K ^ e`
annihilate `G` in `X` and `F` in `Y`. -/
theorem hasseDeriv_eq_zero_of_affine_inter_dvd [Finite K] {U : Finset (K × K)}
    {G F : (Polynomial K)[X]} {k' e : ℕ} (hk' : k' < Nat.card K)
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (htotG : BivariateTotDegLe k' G) (htotF : BivariateTotDegLe k' F)
    (hmult : ∀ y₀ c : K,
      1 ≤ {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard ∧
        ringChar K ^ e ∣ {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard - 1) :
    (∀ k : ℕ, 0 < k → k < ringChar K ^ e → Polynomial.hasseDeriv k G = 0) ∧
      (∀ j : ℕ, 0 < j → j < ringChar K ^ e → hasseDerivY j F = 0) := by
  classical
  let _ := Fintype.ofFinite K
  have hmult' : ∀ y₀ c : K,
      1 ≤ (U.filter fun u ↦ y₀ * u.1 + u.2 = c).card ∧
        ringChar K ^ e ∣ (U.filter fun u ↦ y₀ * u.1 + u.2 = c).card - 1 := fun y₀ c ↦ by
    have heq : (U.filter fun u ↦ y₀ * u.1 + u.2 = c).card =
        {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard := by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]; rfl
    rw [heq]; exact hmult y₀ c
  set q := Nat.card K
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have : Fact p.Prime := ⟨hp⟩
  have hq1 : 1 < q := by
    change 1 < Nat.card K; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hMY_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial K) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero hq1
  constructor
  · intro k hk0 hkl
    have htotDG := bivariateTotDegLe_hasseDeriv_X (k := k) htotG
    ext i : 2
    have hdeg_lt : ((Polynomial.hasseDeriv k G).coeff i).natDegree < q := by
      by_cases hi : i ≤ k' - k
      · have h1 := (htotDG i).1 hi; omega
      · rw [(htotDG i).2 (not_le.mp hi), Polynomial.natDegree_zero]; omega
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero hdeg_lt fun y₀ ↦ ?_
    rw [← FiniteField.coeff_evalY, ← FiniteField.hasseDeriv_evalY]
    have hev := evalY_decomp hdecomp y₀
    have hfiber : (∏ u ∈ U, (Polynomial.X - Polynomial.C (u.2 - u.1 * y₀))) =
        ∏ c : K,
          (Polynomial.X - Polynomial.C c) ^
            (U.filter fun u ↦ (-y₀) * u.1 + u.2 = c).card := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun u : K × K ↦ (-y₀) * u.1 + u.2) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_congr rfl (g := fun _ ↦ Polynomial.X - Polynomial.C c) fun u hu ↦ by
        rw [show u.2 - u.1 * y₀ = c by linear_combination (Finset.mem_filter.mp hu).2],
        Finset.prod_const]
    rw [hfiber, prod_X_sub_C_pow_eq_mul_pow (fun c ↦ (hmult' (-y₀) c).1)
      (fun c ↦ (hmult' (-y₀) c).2)] at hev
    rw [mul_left_cancel₀ hMY_ne hev.symm,
      Polynomial.hasseDeriv_pow_char_pow_eq_zero_of_not_dvd _ (Nat.not_dvd_of_pos_of_lt hk0 hkl),
      Polynomial.coeff_zero]
  · intro j hj0 hjl
    have htotDF := bivariateTotDegLe_hasseDerivY (k := j) htotF
    have hDF_deg : (hasseDerivY j F).natDegree < q :=
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ (htotDF i).2 (by omega)).trans_lt
        hk'
    have heval_DF : ∀ x₀ : K, (hasseDerivY j F).eval (Polynomial.C x₀) = 0 := fun x₀ ↦ by
      rw [← hasseDeriv_eval_C]
      have hev := congrArg (Polynomial.eval (Polynomial.C x₀)) hdecomp
      have hCx0 : (Polynomial.C x₀ : Polynomial K) ^ q - Polynomial.C x₀ = 0 := by
        rw [← Polynomial.C_pow, ← map_sub]
        have hx0 : x₀ ^ q = x₀ := by
          change x₀ ^ Nat.card K = x₀; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x₀
        rw [hx0, sub_self, map_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hCx0, zero_mul, zero_add] at hev
      have hlhs : (affineRedeiPoly U).eval (Polynomial.C x₀) =
          ∏ u ∈ U, (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2)) := by
        rw [affineRedeiPoly_def, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun u _ ↦ by simp
      rw [hlhs] at hev
      by_cases h0 : ∃ u ∈ U, u.1 = 0 ∧ u.2 = x₀
      · obtain ⟨u, hu, hu1, hu2⟩ := h0
        rw [Finset.prod_eq_zero hu (by rw [hu1, hu2]; simp)] at hev
        rw [(mul_eq_zero.mp hev.symm).resolve_left hMY_ne, map_zero]
      · set U₀ := U.filter fun u ↦ u.1 = 0
        set U₁ := U.filter fun u ↦ u.1 ≠ 0
        have hpart : (∏ u ∈ U,
            (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))) =
            (∏ u ∈ U₀,
              (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))) *
            (∏ u ∈ U₁,
              (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))) := by
          simpa [U₀, U₁] using (Finset.prod_filter_mul_prod_filter_not U (fun u ↦ u.1 = 0)
            (fun u ↦ Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))).symm
        have hU0 : (∏ u ∈ U₀,
            (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))) =
            Polynomial.C (∏ u ∈ U₀, (x₀ - u.2)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          rw [(Finset.mem_filter.mp hu).2, map_zero, zero_mul, zero_sub, map_sub]; ring
        have hU1 : (∏ u ∈ U₁,
            (Polynomial.C x₀ + (Polynomial.C u.1 * Polynomial.X - Polynomial.C u.2))) =
            Polynomial.C (∏ u ∈ U₁, u.1) *
              ∏ u ∈ U₁, (Polynomial.X - Polynomial.C ((u.2 - x₀) * u.1⁻¹)) := by
          rw [map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun u hu ↦ ?_
          have hu1 : u.1 ≠ 0 := (Finset.mem_filter.mp hu).2
          rw [mul_sub, ← map_mul, mul_comm u.1, inv_mul_cancel_right₀ hu1, map_sub]; ring
        have hfiber1 : (∏ u ∈ U₁, (Polynomial.X - Polynomial.C ((u.2 - x₀) * u.1⁻¹))) =
            ∏ y₀ : K,
              (Polynomial.X - Polynomial.C y₀) ^
                (U.filter fun u ↦ (-y₀) * u.1 + u.2 = x₀).card := by
          rw [← Finset.prod_fiberwise_of_maps_to
            (g := fun u : K × K ↦ (u.2 - x₀) * u.1⁻¹) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun y₀ _ ↦ ?_
          have hset : U₁.filter (fun u ↦ (u.2 - x₀) * u.1⁻¹ = y₀) =
              U.filter (fun u ↦ (-y₀) * u.1 + u.2 = x₀) := by
            ext u; simp only [U₁, Finset.mem_filter]
            refine ⟨fun ⟨⟨huU, hu1⟩, hy⟩ ↦ ⟨huU, ?_⟩, fun ⟨huU, hlin⟩ ↦ ?_⟩
            · have hmul := congrArg (· * u.1) hy
              rw [inv_mul_cancel_right₀ hu1] at hmul; linear_combination hmul
            · have hu1 : u.1 ≠ 0 := fun hz ↦
                h0 ⟨u, huU, hz, by linear_combination hlin - (-y₀) * hz⟩
              refine ⟨⟨huU, hu1⟩, ?_⟩
              rw [show u.2 - x₀ = y₀ * u.1 by linear_combination hlin, mul_inv_cancel_right₀ hu1]
          rw [Finset.prod_congr rfl (g := fun _ ↦ Polynomial.X - Polynomial.C y₀)
            fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2], Finset.prod_const, hset]
        rw [hpart, hU0, hU1, hfiber1,
          prod_X_sub_C_pow_eq_mul_pow (fun y₀ ↦ (hmult' (-y₀) x₀).1)
            (fun y₀ ↦ (hmult' (-y₀) x₀).2)] at hev
        set c₀ : K := (∏ u ∈ U₀, (x₀ - u.2)) * (∏ u ∈ U₁, u.1)
        set g : Polynomial K := ∏ y₀ : K, (Polynomial.X - Polynomial.C y₀) ^
          (((U.filter fun u ↦ (-y₀) * u.1 + u.2 = x₀).card - 1) / p ^ e)
        have hev' : (Polynomial.X ^ q - Polynomial.X) * F.eval (Polynomial.C x₀) =
            (Polynomial.X ^ q - Polynomial.X) * (Polynomial.C c₀ * g ^ p ^ e) := by
          have hc0 : Polynomial.C c₀ =
              Polynomial.C (∏ u ∈ U₀, (x₀ - u.2)) * Polynomial.C (∏ u ∈ U₁, u.1) := map_mul _ _ _
          linear_combination -hev - (Polynomial.X ^ q - Polynomial.X) * g ^ p ^ e * hc0
        rw [mul_left_cancel₀ hMY_ne hev', ← Polynomial.smul_eq_C_mul, LinearMap.map_smul,
          Polynomial.hasseDeriv_pow_char_pow_eq_zero_of_not_dvd g
            (Nat.not_dvd_of_pos_of_lt hj0 hjl), smul_zero]
    ext i m
    rw [Polynomial.coeff_zero, Polynomial.coeff_zero, ← coeff_sliceCoeff,
      eq_zero_of_natDegree_lt_card_of_eval_eq_zero ((natDegree_sliceCoeff_le m _).trans_lt hDF_deg)
        (fun x₀ ↦ by rw [eval_sliceCoeff, heval_DF x₀, Polynomial.coeff_zero]),
      Polynomial.coeff_zero]

end MultiplicityBridge

/-! ### 4. Inductive Hasse--Schmidt Derivative Lifting for Small Affine Blocking Sets -/

section SmallLift

variable {K : Type*} [Field K]

private lemma eval_X_pow_natCard_sub_X_linRoot [Finite K] (a b : K) :
    (Polynomial.X ^ Nat.card K - Polynomial.X : (Polynomial K)[X]).eval
      (Polynomial.C b - Polynomial.C a * Polynomial.X) =
      -(Polynomial.C a * (Polynomial.X ^ Nat.card K - Polynomial.X)) := by
  let _ := Fintype.ofFinite K
  obtain ⟨h, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Nat.card_eq_fintype_card]
  rw [hcard, sub_pow_char_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
    ← hcard, FiniteField.pow_card, FiniteField.pow_card]
  ring

private lemma dvd_of_dvd_pow_mul_of_not_irreducible_dvd {A : Type*} [CommRing A]
    [UniqueFactorizationMonoid A] {G F D : A} (hG : G ≠ 0)
    (hcop : ∀ ϖ : A, Irreducible ϖ → ¬ (ϖ ∣ G ∧ ϖ ∣ F)) (m : ℕ) (hdvd : G ∣ F ^ m * D) :
    G ∣ D := by
  have hrel : IsRelPrime G (F ^ m) := fun d hdG hdFm ↦ by
    by_contra hnotu
    have hd0 : d ≠ 0 := fun h0 ↦ hG (zero_dvd_iff.mp (h0 ▸ hdG))
    obtain ⟨ϖ, hϖ, hϖd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hd0
    have hprime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
    exact hcop ϖ hϖ ⟨dvd_trans hϖd hdG, hprime.dvd_of_dvd_pow (dvd_trans hϖd hdFm)⟩
  exact hrel.dvd_of_dvd_mul_left hdvd

private lemma finset_prod_linFactor_dvd {U : Finset (K × K)} {Q : (Polynomial K)[X]}
    (hdvd : ∀ u ∈ U, linFactor u.1 u.2 ∣ Q) : affineRedeiPoly U ∣ Q := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [affineRedeiPoly]
  | @insert a S ha ih =>
    rw [affineRedeiPoly_eq_prod_linFactor, Finset.prod_insert ha]
    obtain ⟨R, hR⟩ := ih fun u hu ↦ hdvd u (Finset.mem_insert_of_mem hu)
    rw [affineRedeiPoly_eq_prod_linFactor] at hR
    have hprime : Prime (linFactor a.1 a.2) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_linFactor a.1 a.2)
    have haQ : linFactor a.1 a.2 ∣ (∏ u ∈ S, linFactor u.1 u.2) * R :=
      hR ▸ hdvd a (Finset.mem_insert_self a S)
    rcases hprime.dvd_or_dvd haQ with hprod | ⟨T, rfl⟩
    · obtain ⟨b, hb, hab⟩ := hprime.exists_mem_finset_dvd hprod
      have heq : linFactor a.1 a.2 = linFactor b.1 b.2 :=
        Polynomial.eq_of_monic_of_associated (linFactor_monic a.1 a.2) (linFactor_monic b.1 b.2)
          (associated_of_dvd_dvd hab
            (dvd_symm_of_irreducible (irreducible_linFactor a.1 a.2)
              (irreducible_linFactor b.1 b.2) hab))
      obtain ⟨ha1, ha2⟩ := linFactor_inj heq
      exact absurd (Prod.ext ha1 ha2 ▸ hb) ha
    · exact ⟨T, by rw [hR]; ring⟩

private noncomputable def shiftYRingHom : Polynomial K →+* (Polynomial K)[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
    (Polynomial.C Polynomial.X + Polynomial.X)

private lemma coeff_shiftYRingHom (p : Polynomial K) (r : ℕ) :
    (shiftYRingHom p).coeff r = Polynomial.hasseDeriv r p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n c =>
    rw [shiftYRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
      add_pow, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Polynomial.hasseDeriv_monomial]
    have hterm : ∀ b : ℕ,
        ((Polynomial.C Polynomial.X ^ b * Polynomial.X ^ (n - b) *
            (n.choose b : (Polynomial K)[X])).coeff r) =
          if n - b = r then Polynomial.X ^ b * (n.choose b : Polynomial K) else 0 := fun b ↦ by
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.X ^ (n - b)),
        mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ (n - b)),
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : n - b = r <;> [simp [h]; simp [h, Ne.symm h]]
    simp_rw [hterm]
    by_cases hr : r ≤ n
    · rw [Finset.sum_eq_single (n - r)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_sub_self hr) h),
          Nat.choose_symm hr, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul,
          Polynomial.C_eq_natCast]
        ring
      · intro b hb hbnr
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by
          have := Finset.mem_range.mp hb; omega) hbnr
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hr), Nat.cast_zero, zero_mul,
        Polynomial.monomial_zero_right, Finset.sum_eq_zero]
      · exact mul_zero _
      · intro b _
        exact ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hr

private noncomputable def shiftXYRingHom (a₀ b₀ : K) : (Polynomial K)[X] →+* (Polynomial K)[X] :=
  Polynomial.eval₂RingHom shiftYRingHom
    (Polynomial.C (Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X) -
      Polynomial.C (Polynomial.C a₀) * Polynomial.X)

private lemma coeff_shiftX_pow (a₀ b₀ : K) (m j : ℕ) :
    ((Polynomial.C (Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X) -
        Polynomial.C (Polynomial.C a₀) * Polynomial.X : (Polynomial K)[X]) ^ m).coeff j =
      if j ≤ m then (m.choose j : Polynomial K) *
        (Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X) ^ (m - j) *
          (-Polynomial.C a₀) ^ j else 0 := by
  set w : Polynomial K := Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X
  have hrew : (Polynomial.C w - Polynomial.C (Polynomial.C a₀) * Polynomial.X : (Polynomial K)[X]) =
      Polynomial.C (-Polynomial.C a₀) * Polynomial.X + Polynomial.C w := by
    simp only [map_neg]; ring
  rw [hrew, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ l : ℕ,
      (((Polynomial.C (-Polynomial.C a₀) * Polynomial.X) ^ l * Polynomial.C w ^ (m - l) *
          (m.choose l : (Polynomial K)[X])).coeff j) =
        if j = l then (m.choose l : Polynomial K) * w ^ (m - l) * (-Polynomial.C a₀) ^ l else 0 :=
    fun l ↦ by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        show Polynomial.C ((-Polynomial.C a₀) ^ l) * Polynomial.X ^ l * Polynomial.C (w ^ (m - l)) *
            Polynomial.C (m.choose l : Polynomial K) =
          Polynomial.C ((m.choose l : Polynomial K) * w ^ (m - l) * (-Polynomial.C a₀) ^ l) *
            Polynomial.X ^ l by simp only [map_mul]; ring,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_apply]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_shiftXYRingHom (a₀ b₀ : K) (P : (Polynomial K)[X]) (r : ℕ) :
    (shiftXYRingHom a₀ b₀ P).coeff r =
      ∑ jk ∈ Finset.antidiagonal r, (-Polynomial.C a₀) ^ jk.2 *
        ((hasseDerivY jk.1 (Polynomial.hasseDeriv jk.2 P)).eval
          (Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X)) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, Polynomial.coeff_add, ihP, ihQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    have hy : hasseDerivY jk.1 (Polynomial.hasseDeriv jk.2 P + Polynomial.hasseDeriv jk.2 Q) =
        hasseDerivY jk.1 (Polynomial.hasseDeriv jk.2 P) +
          hasseDerivY jk.1 (Polynomial.hasseDeriv jk.2 Q) := by ext i : 2; simp [map_add]
    rw [hy, Polynomial.eval_add]; ring
  | monomial m p =>
    rw [shiftXYRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun jk _ ↦ ?_
    rw [coeff_shiftYRingHom, coeff_shiftX_pow, Polynomial.hasseDeriv_monomial]
    split_ifs with hjk
    · have hmon : hasseDerivY jk.1
          (Polynomial.monomial (m - jk.2) ((m.choose jk.2 : Polynomial K) * p)) =
          Polynomial.monomial (m - jk.2)
            ((m.choose jk.2 : Polynomial K) * Polynomial.hasseDeriv jk.1 p) := by
        ext i : 2
        rw [coeff_hasseDerivY, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
        split_ifs
        · rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
        · simp
      rw [hmon, Polynomial.eval_monomial]; ring
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hjk), Nat.cast_zero, zero_mul,
        Polynomial.monomial_zero_right]
      have h0 : hasseDerivY jk.1 (0 : (Polynomial K)[X]) = 0 := by ext i : 2; simp
      rw [h0, Polynomial.eval_zero]; ring

private lemma hasseDerivY_comm_hasseDeriv_X (j k : ℕ) (P : (Polynomial K)[X]) :
    hasseDerivY j (Polynomial.hasseDeriv k P) = Polynomial.hasseDeriv k (hasseDerivY j P) := by
  ext i : 2
  rw [coeff_hasseDerivY, Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff,
    coeff_hasseDerivY, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private lemma coeff_mul_of_coeff_ge_two_eq_zero {P Q : (Polynomial K)[X]} {r : ℕ}
    (hP : ∀ i, 2 ≤ i → i ≤ r → P.coeff i = 0) :
    (P * Q).coeff r =
      P.coeff 0 * Q.coeff r + (if 1 ≤ r then P.coeff 1 * Q.coeff (r - 1) else 0) := by
  rw [Polynomial.coeff_mul]
  cases r with
  | zero => simp
  | succ m =>
    have hmem0 : (0, m + 1) ∈ Finset.antidiagonal (m + 1) :=
      Finset.mem_antidiagonal.mpr (zero_add (m + 1))
    have hmem1 : (1, m) ∈ Finset.antidiagonal (m + 1) := Finset.mem_antidiagonal.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem0,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp, hmem1⟩), ← add_assoc]
    simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    suffices h0 : ∑ x ∈ ((Finset.antidiagonal (m + 1)).erase (0, m + 1)).erase (1, m),
        P.coeff x.1 * Q.coeff x.2 = 0 by rw [h0, add_zero]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hne1 := (Finset.mem_erase.mp hx).1
    have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hx1 : 2 ≤ x.1 := by
      by_contra hlt; push Not at hlt; interval_cases h : x.1
      · exact hne0 (Prod.ext h (by omega))
      · exact hne1 (Prod.ext h (by omega))
    rw [hP x.1 hx1 (by omega), zero_mul]

private lemma sum_antidiagonal_eq_endpoints {M : Type*} [AddCommMonoid M] {s : ℕ} (hs1 : 1 ≤ s)
    (f : ℕ × ℕ → M) (hmid : ∀ jk : ℕ × ℕ, jk.1 + jk.2 = s → 0 < jk.1 → 0 < jk.2 → f jk = 0) :
    ∑ jk ∈ Finset.antidiagonal s, f jk = f (s, 0) + f (0, s) := by
  have hmem1 : (s, 0) ∈ Finset.antidiagonal s := Finset.mem_antidiagonal.mpr (add_zero s)
  have hmem2 : (0, s) ∈ Finset.antidiagonal s := Finset.mem_antidiagonal.mpr (zero_add s)
  rw [← Finset.add_sum_erase _ _ hmem1,
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by simp [show s ≠ 0 by omega], hmem2⟩),
    ← add_assoc]
  suffices h0 : ∑ jk ∈ ((Finset.antidiagonal s).erase (s, 0)).erase (0, s), f jk = 0 by
    rw [h0, add_zero]
  refine Finset.sum_eq_zero fun jk hjk ↦ ?_
  have hne2 := (Finset.mem_erase.mp hjk).1
  have hne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hjk).2).1
  have hsum := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hjk).2).2
  exact hmid jk hsum
    (by by_contra h0; push Not at h0; exact hne2 (Prod.ext (by omega) (by omega)))
    (by by_contra h0; push Not at h0; exact hne1 (Prod.ext (by omega) (by omega)))

private lemma linFactor_dvd_Q_of_vanish_lt [Finite K] {U : Finset (K × K)}
    {G F : (Polynomial K)[X]} {s : ℕ} (hs1 : 1 ≤ s) (hsq : s < Nat.card K)
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (hGX : ∀ k : ℕ, 0 < k → k < s → Polynomial.hasseDeriv k G = 0)
    (hFY : ∀ j : ℕ, 0 < j → j < s → hasseDerivY j F = 0)
    {u₀ : K × K} (hu₀ : u₀ ∈ U) :
    linFactor u₀.1 u₀.2 ∣
      ((-1 : (Polynomial K)[X]) ^ (s + 1) * F ^ (s + 1) * Polynomial.hasseDeriv s G -
        G ^ s * F * hasseDerivY s G +
        (-1 : (Polynomial K)[X]) ^ s * G * F ^ s * Polynomial.hasseDeriv s F +
        G ^ (s + 1) * hasseDerivY s F) := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  have hq1 : 1 < q := by omega
  obtain ⟨h, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have hq_eq : q = ringChar K ^ (h : ℕ) := by
    change Nat.card K = _; rw [Nat.card_eq_fintype_card]; exact hcard
  set a₀ := u₀.1; set b₀ := u₀.2
  set w : Polynomial K := Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X
  set X₁ : (Polynomial K)[X] := Polynomial.C w - Polynomial.C (Polynomial.C a₀) * Polynomial.X
  set Y₁ : (Polynomial K)[X] := Polynomial.C Polynomial.X + Polynomial.X
  let φ := shiftXYRingHom a₀ b₀
  have hφ_lin : φ (linFactor a₀ b₀) = 0 := by
    dsimp only [φ]
    rw [shiftXYRingHom, linFactor, map_add, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, shiftYRingHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    simp only [RingHom.comp_apply, map_sub, map_mul]; ring
  have hφ_decomp : (X₁ ^ q - X₁) * φ G + (Y₁ ^ q - Y₁) * φ F = 0 := by
    have h1 := congrArg φ hdecomp
    have hφH : φ (affineRedeiPoly U) = 0 := by
      rw [affineRedeiPoly_eq_prod_linFactor, map_prod]; exact Finset.prod_eq_zero hu₀ hφ_lin
    have hφX : φ Polynomial.X = X₁ := by
      dsimp only [φ]; rw [shiftXYRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hφCY : φ (Polynomial.C (Polynomial.X ^ q - Polynomial.X)) = Y₁ ^ q - Y₁ := by
      dsimp only [φ]
      rw [shiftXYRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, shiftYRingHom,
        map_sub, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [hφH, map_add, map_mul, map_mul, map_sub, map_pow, hφX, hφCY] at h1
    exact h1.symm
  have hX₁_pow_q :
      X₁ ^ q = Polynomial.C (w ^ q) - Polynomial.C (Polynomial.C a₀ ^ q) * Polynomial.X ^ q := by
    dsimp only [X₁]; rw [hq_eq, sub_pow_char_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
  have hY₁_pow_q : Y₁ ^ q = Polynomial.C (Polynomial.X ^ q) + Polynomial.X ^ q := by
    dsimp only [Y₁]; rw [hq_eq, add_pow_char_pow, ← Polynomial.C_pow]
  have hMX_coeff : ∀ r ≤ s,
      (X₁ ^ q - X₁).coeff r =
        if r = 0 then -(Polynomial.C a₀ * (Polynomial.X ^ q - Polynomial.X))
        else if r = 1 then Polynomial.C a₀ else 0 := fun r _ ↦ by
    rw [hX₁_pow_q]
    have h0 : w ^ q - w = -(Polynomial.C a₀ * (Polynomial.X ^ q - Polynomial.X)) := by
      simpa [w, q] using eval_X_pow_natCard_sub_X_linRoot (K := K) a₀ b₀
    cases r with
    | zero =>
      simp only [↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, show (0 : ℕ) ≠ q by omega, mul_zero, sub_zero, X₁,
        Polynomial.coeff_X_zero]
      exact h0
    | succ m =>
      cases m with
      | zero =>
        change ((Polynomial.C (w ^ q) - Polynomial.C (Polynomial.C a₀ ^ q) * Polynomial.X ^ q) -
          X₁).coeff 1 = _
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.coeff_sub,
          Polynomial.coeff_C_succ, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          show (1 : ℕ) ≠ q by omega, mul_zero, zero_sub, X₁, Polynomial.coeff_X_one, mul_one]
        ring
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_C_succ,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show n + 1 + 1 ≠ q by omega, mul_zero,
          sub_zero, X₁, Polynomial.coeff_X, show n + 1 + 1 ≠ 1 by omega]
  have hMY_coeff : ∀ r ≤ s,
      (Y₁ ^ q - Y₁).coeff r =
        if r = 0 then Polynomial.X ^ q - Polynomial.X
        else if r = 1 then -1 else 0 := fun r _ ↦ by
    rw [hY₁_pow_q]
    cases r with
    | zero =>
      simp only [↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_pow, show (0 : ℕ) ≠ q by omega, add_zero, Y₁, Polynomial.coeff_X_zero]
    | succ m =>
      cases m with
      | zero =>
        change ((Polynomial.C (Polynomial.X ^ q) + Polynomial.X ^ q) - Y₁).coeff 1 = _
        simp only [one_ne_zero, ↓reduceIte, Polynomial.coeff_sub,
          Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_pow,
          show (1 : ℕ) ≠ q by omega, zero_add, Y₁, Polynomial.coeff_X_one, zero_sub]
      | succ n =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_C_succ, Polynomial.coeff_X_pow, show n + 1 + 1 ≠ q by omega, add_zero,
          Y₁, Polynomial.coeff_X, show n + 1 + 1 ≠ 1 by omega, sub_zero]
  have h0Y : ∀ P : (Polynomial K)[X], hasseDerivY 0 P = P := fun P ↦ by ext i : 2; simp
  have h0Z : ∀ k : ℕ, hasseDerivY k (0 : (Polynomial K)[X]) = 0 := fun k ↦ by ext i : 2; simp
  have hφG_lt : ∀ r < s, (φ G).coeff r = (hasseDerivY r G).eval w := fun r hr ↦ by
    dsimp only [φ]
    rw [coeff_shiftXYRingHom, Finset.sum_eq_single (r, 0)]
    · simp [w]
    · intro jk hjk hne; rw [Finset.mem_antidiagonal] at hjk
      have hk0 : 0 < jk.2 := by
        by_contra h0; push Not at h0; exact hne (Prod.ext (by omega) (by omega))
      rw [hGX jk.2 hk0 (by omega), h0Z, Polynomial.eval_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (add_zero r)) hmem
  have hφF_lt : ∀ r < s,
      (φ F).coeff r = (-Polynomial.C a₀) ^ r * (Polynomial.hasseDeriv r F).eval w := fun r hr ↦ by
    dsimp only [φ]
    rw [coeff_shiftXYRingHom, Finset.sum_eq_single (0, r)]
    · rw [h0Y]
    · intro jk hjk hne; rw [Finset.mem_antidiagonal] at hjk
      have hj0 : 0 < jk.1 := by
        by_contra h0; push Not at h0; exact hne (Prod.ext (by omega) (by omega))
      rw [hasseDerivY_comm_hasseDeriv_X, hFY jk.1 hj0 (by omega), map_zero,
        Polynomial.eval_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add r)) hmem
  have hφG_s : (φ G).coeff s =
      (hasseDerivY s G).eval w + (-Polynomial.C a₀) ^ s * (Polynomial.hasseDeriv s G).eval w := by
    dsimp only [φ]
    rw [coeff_shiftXYRingHom, sum_antidiagonal_eq_endpoints hs1 _ fun jk hsum hj0 hk0 ↦ by
      rw [hGX jk.2 hk0 (by omega), h0Z, Polynomial.eval_zero, mul_zero]]
    simp [h0Y, w]
  have hφF_s : (φ F).coeff s =
      (-Polynomial.C a₀) ^ s * (Polynomial.hasseDeriv s F).eval w + (hasseDerivY s F).eval w := by
    dsimp only [φ]
    rw [coeff_shiftXYRingHom, sum_antidiagonal_eq_endpoints hs1 _ fun jk hsum hj0 hk0 ↦ by
      rw [hasseDerivY_comm_hasseDeriv_X, hFY jk.1 hj0 (by omega), map_zero,
        Polynomial.eval_zero, mul_zero]]
    rw [h0Y]; simp [add_comm, w]
  set MY : Polynomial K := Polynomial.X ^ q - Polynomial.X
  have hMY_ne : MY ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
  have hcoeff_zero : ∀ r ≤ s,
      (X₁ ^ q - X₁).coeff 0 * (φ G).coeff r +
        (if 1 ≤ r then (X₁ ^ q - X₁).coeff 1 * (φ G).coeff (r - 1) else 0) +
        ((Y₁ ^ q - Y₁).coeff 0 * (φ F).coeff r +
          (if 1 ≤ r then (Y₁ ^ q - Y₁).coeff 1 * (φ F).coeff (r - 1) else 0)) = 0 := fun r hr ↦ by
    have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff r) hφ_decomp
    rwa [Polynomial.coeff_zero, Polynomial.coeff_add,
      coeff_mul_of_coeff_ge_two_eq_zero (fun i hi2 hir ↦ by
        rw [hMX_coeff i (hir.trans hr)]; simp [show i ≠ 0 by omega, show i ≠ 1 by omega]),
      coeff_mul_of_coeff_ge_two_eq_zero (fun i hi2 hir ↦ by
        rw [hMY_coeff i (hir.trans hr)]; simp [show i ≠ 0 by omega, show i ≠ 1 by omega])] at hc
  have hrel0 : F.eval w = Polynomial.C a₀ * G.eval w := by
    have hc0 := hcoeff_zero 0 (Nat.zero_le s)
    rw [hMX_coeff 0 (Nat.zero_le s), hMY_coeff 0 (Nat.zero_le s),
      hφG_lt 0 hs1, hφF_lt 0 hs1, h0Y] at hc0
    simp only [↓reduceIte, Polynomial.hasseDeriv_zero, LinearMap.id_coe, id_eq, pow_zero,
      one_mul, Nat.not_le.mpr Nat.one_pos, add_zero] at hc0
    have hfac : MY * (F.eval w - Polynomial.C a₀ * G.eval w) = 0 := by
      change (Polynomial.X ^ q - Polynomial.X) * (F.eval w - Polynomial.C a₀ * G.eval w) = 0
      linear_combination hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hMY_ne)
  have hrel_lt : ∀ r : ℕ, 1 ≤ r → r < s →
      Polynomial.C a₀ * (hasseDerivY r G).eval w =
        (-Polynomial.C a₀) ^ r * (Polynomial.hasseDeriv r F).eval w := by
    intro r hr1 hrs
    induction r with
    | zero => omega
    | succ m ih =>
      have hcr := hcoeff_zero (m + 1) (Nat.le_of_lt hrs)
      simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        not_false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hcr
      rw [hMX_coeff 0 (Nat.zero_le s), hMX_coeff 1 hs1,
        hMY_coeff 0 (Nat.zero_le s), hMY_coeff 1 hs1,
        hφG_lt (m + 1) hrs, hφG_lt m (by omega),
        hφF_lt (m + 1) hrs, hφF_lt m (by omega)] at hcr
      simp only [↓reduceIte, one_ne_zero] at hcr
      have hprev : Polynomial.C a₀ * (hasseDerivY m G).eval w +
          (-1) * ((-Polynomial.C a₀) ^ m * (Polynomial.hasseDeriv m F).eval w) = 0 := by
        cases m with
        | zero =>
          rw [h0Y]; simp only [Polynomial.hasseDeriv_zero, LinearMap.id_coe, id_eq, pow_zero,
            one_mul]; linear_combination -hrel0
        | succ k => linear_combination ih (by omega) (by omega)
      have hfac : MY * ((-Polynomial.C a₀) ^ (m + 1) * (Polynomial.hasseDeriv (m + 1) F).eval w -
          Polynomial.C a₀ * (hasseDerivY (m + 1) G).eval w) = 0 := by
        change (Polynomial.X ^ q - Polynomial.X) * _ = 0; linear_combination hcr - hprev
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hMY_ne)).symm
  have hcs := hcoeff_zero s le_rfl
  rw [hMX_coeff 0 (Nat.zero_le s), hMX_coeff 1 hs1,
    hMY_coeff 0 (Nat.zero_le s), hMY_coeff 1 hs1,
    hφG_s, hφG_lt (s - 1) (by omega), hφF_s, hφF_lt (s - 1) (by omega)] at hcs
  simp only [↓reduceIte, one_ne_zero, hs1] at hcs
  have hprev_s : Polynomial.C a₀ * (hasseDerivY (s - 1) G).eval w +
      (-1) * ((-Polynomial.C a₀) ^ (s - 1) * (Polynomial.hasseDeriv (s - 1) F).eval w) = 0 := by
    cases hs_eq : s - 1 with
    | zero =>
      rw [h0Y]; simp only [Polynomial.hasseDeriv_zero, LinearMap.id_coe, id_eq, pow_zero, one_mul]
      linear_combination -hrel0
    | succ k => linear_combination hrel_lt (k + 1) (by omega) (by omega)
  have hfac_s : MY * ((-Polynomial.C a₀) ^ (s + 1) * (Polynomial.hasseDeriv s G).eval w -
      Polynomial.C a₀ * (hasseDerivY s G).eval w +
      (-Polynomial.C a₀) ^ s * (Polynomial.hasseDeriv s F).eval w +
      (hasseDerivY s F).eval w) = 0 := by
    change (Polynomial.X ^ q - Polynomial.X) * _ = 0
    have hpow_a : -Polynomial.C a₀ * (-Polynomial.C a₀) ^ s = (-Polynomial.C a₀) ^ (s + 1) :=
      (pow_succ' (-Polynomial.C a₀) s).symm
    linear_combination hcs - hprev_s +
      (Polynomial.X ^ q - Polynomial.X) * (Polynomial.hasseDeriv s G).eval w * hpow_a
  have hlin_s := (mul_eq_zero.mp hfac_s).resolve_left hMY_ne
  rw [linFactor_eq_X_sub_C]
  apply Polynomial.dvd_iff_isRoot.mpr
  rw [Polynomial.IsRoot.def, show Polynomial.C b₀ - Polynomial.C a₀ * Polynomial.X = w from rfl]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one]
  have h_aG : Polynomial.C a₀ * G.eval w = F.eval w := hrel0.symm
  have h1 : (-1 : Polynomial K) ^ (s + 1) * (F.eval w) ^ (s + 1) =
      (G.eval w) ^ (s + 1) * (-Polynomial.C a₀) ^ (s + 1) := by rw [← h_aG]; ring
  have h2 : (G.eval w) ^ s * F.eval w = (G.eval w) ^ (s + 1) * Polynomial.C a₀ := by
    rw [← h_aG]; ring
  have h3 : (-1 : Polynomial K) ^ s * G.eval w * (F.eval w) ^ s =
      (G.eval w) ^ (s + 1) * (-Polynomial.C a₀) ^ s := by rw [← h_aG]; ring
  calc (-1 : Polynomial K) ^ (s + 1) * (F.eval w) ^ (s + 1) * (Polynomial.hasseDeriv s G).eval w -
        (G.eval w) ^ s * F.eval w * (hasseDerivY s G).eval w +
        (-1 : Polynomial K) ^ s * G.eval w * (F.eval w) ^ s * (Polynomial.hasseDeriv s F).eval w +
        (G.eval w) ^ (s + 1) * (hasseDerivY s F).eval w
      = (G.eval w) ^ (s + 1) * ((-Polynomial.C a₀) ^ (s + 1) * (Polynomial.hasseDeriv s G).eval w -
          Polynomial.C a₀ * (hasseDerivY s G).eval w +
          (-Polynomial.C a₀) ^ s * (Polynomial.hasseDeriv s F).eval w +
          (hasseDerivY s F).eval w) := by rw [h1, h2, h3]; ring
    _ = 0 := by rw [hlin_s, mul_zero]

private lemma choose_pow_mul_self_cast {p : ℕ} [Fact p.Prime] [CharP K p] (e m : ℕ) :
    (((p ^ e * m).choose (p ^ e) : ℕ) : K) = (m : K) := by
  induction e generalizing m with
  | zero => simp
  | succ e ih =>
    rw [show p ^ (e + 1) * m = p * (p ^ e * m) by rw [pow_succ']; ring, pow_succ' p e,
      CharP.natCast_eq_natCast' K p Choose.choose_mul_mul_modEq_choose_nat, ih]

/-- **Inductive Hasse--Schmidt derivative lifting for small affine blocking sets**: if
`U : Finset (K × K)` has `U.card = Nat.card K + k'` satisfying the smallness bound
`(ringChar K ^ e + 2) * k' - ringChar K ^ e < Nat.card K + k'` with `ringChar K ^ e < Nat.card K`,
`G` and `F` are coprime in `(Polynomial K)[X]`, and all positive Hasse--Schmidt derivatives of
order `< ringChar K ^ e` annihilate `G` in `X` and `F` in `Y`, then `Polynomial.hasseDeriv k G = 0`
for all `0 < k < ringChar K ^ (e + 1)`. -/
theorem hasseDeriv_pow_vanish_of_small_affine [Finite K] {U : Finset (K × K)}
    {G F : (Polynomial K)[X]} {k' e : ℕ}
    (hcard : U.card = Nat.card K + k')
    (hsq : ringChar K ^ e < Nat.card K)
    (hsmall : (ringChar K ^ e + 2) * k' - ringChar K ^ e < Nat.card K + k')
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (htotG : BivariateTotDegLe k' G) (htotF : BivariateTotDegLe k' F)
    (hG_mon : G.Monic) (hG_deg : G.natDegree = k')
    (hcop : ∀ ϖ : (Polynomial K)[X], Irreducible ϖ → ¬ (ϖ ∣ G ∧ ϖ ∣ F))
    (hGX : ∀ k : ℕ, 0 < k → k < ringChar K ^ e → Polynomial.hasseDeriv k G = 0)
    (hFY : ∀ j : ℕ, 0 < j → j < ringChar K ^ e → hasseDerivY j F = 0) :
    ∀ k : ℕ, 0 < k → k < ringChar K ^ (e + 1) → Polynomial.hasseDeriv k G = 0 := by
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have : Fact p.Prime := ⟨hp⟩
  set s := p ^ e
  have hs1 : 1 ≤ s := Nat.one_le_pow e p hp.pos
  suffices hGs : Polynomial.hasseDeriv s G = 0 by
    rw [FiniteField.forall_hasseDeriv_eq_zero_iff_coeff_eq_zero hp (e + 1)]
    intro n hndvd
    by_cases hsdvd : s ∣ n
    · rcases hsdvd with ⟨m, rfl⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        exact hndvd (by simp [hm0])
      have hpm : ¬ p ∣ m := fun ⟨r, hr⟩ ↦ hndvd ⟨r, by rw [hr, pow_succ]; ring⟩
      have hc := congrArg (fun P : (Polynomial K)[X] ↦ P.coeff ((m - 1) * s)) hGs
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero,
        show (m - 1) * s + s = s * m by
          calc (m - 1) * s + s = ((m - 1) + 1) * s := by ring
            _ = s * m := by rw [Nat.sub_add_cancel hm_pos, mul_comm]] at hc
      have hcast : (((s * m).choose s : ℕ) : Polynomial K) = Polynomial.C (m : K) := by
        rw [← Polynomial.C_eq_natCast, Polynomial.C_inj]; exact choose_pow_mul_self_cast e m
      rw [hcast] at hc
      have hm_ne : (m : K) ≠ 0 := fun hm0 ↦ hpm ((CharP.cast_eq_zero_iff K p m).mp hm0)
      calc G.coeff (s * m) =
            Polynomial.C (m : K)⁻¹ * (Polynomial.C (m : K) * G.coeff (s * m)) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm_ne, map_one, one_mul]
        _ = 0 := by rw [hc, mul_zero]
    · exact ((FiniteField.forall_hasseDeriv_eq_zero_iff_coeff_eq_zero hp e G).mp hGX) n hsdvd
  by_cases hks : k' < s
  · exact Polynomial.hasseDeriv_eq_zero_of_lt_natDegree G s (hG_deg.trans_lt hks)
  set Qs : (Polynomial K)[X] :=
    (-1 : (Polynomial K)[X]) ^ (s + 1) * F ^ (s + 1) * Polynomial.hasseDeriv s G -
      G ^ s * F * hasseDerivY s G +
      (-1 : (Polynomial K)[X]) ^ s * G * F ^ s * Polynomial.hasseDeriv s F +
      G ^ (s + 1) * hasseDerivY s F
  have hHdvd : affineRedeiPoly U ∣ Qs :=
    finset_prod_linFactor_dvd fun u hu ↦ linFactor_dvd_Q_of_vanish_lt hs1 hsq hdecomp hGX hFY hu
  have htot_pow : ∀ (d m : ℕ) (P : (Polynomial K)[X]),
      BivariateTotDegLe d P → BivariateTotDegLe (m * d) (P ^ m) := fun d m P hP ↦ by
    induction m with
    | zero =>
      rw [pow_zero]; intro i; cases i with | zero => simp | succ n => simp [Polynomial.coeff_one]
    | succ m ih => rw [pow_succ', Nat.succ_mul, add_comm]; exact bivariateTotDegLe_mul hP ih
  have htot_neg1 : ∀ m : ℕ, BivariateTotDegLe 0 ((-1 : (Polynomial K)[X]) ^ m) := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero]; intro i; cases i with | zero => simp | succ n => simp [Polynomial.coeff_one]
    | succ m ih =>
      rw [pow_succ', show (0 : ℕ) = 0 + 0 from rfl]
      exact bivariateTotDegLe_mul (bivariateTotDegLe_neg (by
        intro i; cases i with | zero => simp | succ n => simp [Polynomial.coeff_one])) ih
  have hsk1 : (s + 1) * k' = s * k' + k' := by ring
  have hsk2 : (s + 2) * k' = s * k' + 2 * k' := by ring
  have htotQs : BivariateTotDegLe ((s + 2) * k' - s) Qs :=
    bivariateTotDegLe_add (bivariateTotDegLe_add
      (bivariateTotDegLe_sub
        (bivariateTotDegLe_mono (by omega) (bivariateTotDegLe_mul
          (bivariateTotDegLe_mul (htot_neg1 (s + 1)) (htot_pow k' (s + 1) F htotF))
          (bivariateTotDegLe_hasseDeriv_X (k := s) htotG)))
        (bivariateTotDegLe_mono (by omega) (bivariateTotDegLe_mul
          (bivariateTotDegLe_mul (htot_pow k' s G htotG) htotF)
          (bivariateTotDegLe_hasseDerivY (k := s) htotG))))
      (bivariateTotDegLe_mono (by omega) (bivariateTotDegLe_mul
        (bivariateTotDegLe_mul (bivariateTotDegLe_mul (htot_neg1 s) htotG) (htot_pow k' s F htotF))
        (bivariateTotDegLe_hasseDeriv_X (k := s) htotF))))
      (bivariateTotDegLe_mono (by omega) (bivariateTotDegLe_mul
        (htot_pow k' (s + 1) G htotG) (bivariateTotDegLe_hasseDerivY (k := s) htotF)))
  have hQs0 : Qs = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hHdvd hne
    have hQs_deg : Qs.natDegree ≤ (s + 2) * k' - s := by
      by_contra hgt
      exact Polynomial.leadingCoeff_ne_zero.mpr hne ((htotQs Qs.natDegree).2 (not_le.mp hgt))
    rw [natDegree_affineRedeiPoly, hcard] at hle; omega
  have hGdvd : G ∣ F ^ (s + 1) * Polynomial.hasseDeriv s G := by
    have hG_split : G ^ (s + 1) = G * G ^ s := pow_succ' G s
    have hGs_split : G ^ s = G * G ^ (s - 1) := by
      cases hs_eq : s with | zero => omega | succ m => rw [pow_succ', Nat.add_sub_cancel]
    have hsign : (-1 : (Polynomial K)[X]) ^ (s + 1) * (-1 : (Polynomial K)[X]) ^ (s + 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    refine ⟨(-1 : (Polynomial K)[X]) ^ (s + 1) *
      (G ^ (s - 1) * F * hasseDerivY s G -
        (-1 : (Polynomial K)[X]) ^ s * F ^ s * Polynomial.hasseDeriv s F -
        G ^ s * hasseDerivY s F), ?_⟩
    have hmul : (-1 : (Polynomial K)[X]) ^ (s + 1) * Qs = 0 := by rw [hQs0, mul_zero]
    calc F ^ (s + 1) * Polynomial.hasseDeriv s G
        = ((-1 : (Polynomial K)[X]) ^ (s + 1) * (-1 : (Polynomial K)[X]) ^ (s + 1)) *
            (F ^ (s + 1) * Polynomial.hasseDeriv s G) := by rw [hsign, one_mul]
      _ = G * ((-1 : (Polynomial K)[X]) ^ (s + 1) *
            (G ^ (s - 1) * F * hasseDerivY s G -
              (-1 : (Polynomial K)[X]) ^ s * F ^ s * Polynomial.hasseDeriv s F -
              G ^ s * hasseDerivY s F)) := by
          linear_combination hmul +
            (-1 : (Polynomial K)[X]) ^ (s + 1) * (hasseDerivY s G * F * hGs_split) -
            (-1 : (Polynomial K)[X]) ^ (s + 1) * (hasseDerivY s F * hG_split)
  have hGdvd_deriv := dvd_of_dvd_pow_mul_of_not_irreducible_dvd hG_mon.ne_zero hcop (s + 1) hGdvd
  by_contra hderiv_ne
  have hle := Polynomial.natDegree_le_of_dvd hGdvd_deriv hderiv_ne
  have hlt : (Polynomial.hasseDeriv s G).natDegree < G.natDegree := by
    by_contra hge
    have hc := Polynomial.leadingCoeff_ne_zero.mpr hderiv_ne
    rw [Polynomial.leadingCoeff, Polynomial.hasseDeriv_coeff,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < _), mul_zero] at hc
    exact hc rfl
  omega

end SmallLift

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses over `ZMod 2` and `ZMod 3` -/

section Witnesses

private def witnessZMod2 : Finset (ZMod 2 × ZMod 2) := {(0, 0), (1, 0), (0, 1)}

private lemma witnessZMod2_card : witnessZMod2.card = 3 := by decide

private lemma witnessZMod2_block :
    ∀ a b c : ZMod 2, (a, b) ≠ (0, 0) → ∃ u ∈ witnessZMod2, a * u.1 + b * u.2 = c := by decide

private lemma witnessZMod2_min :
    ∀ u₀ ∈ witnessZMod2, ¬ ∀ a b c : ZMod 2, (a, b) ≠ (0, 0) →
      ∃ u ∈ witnessZMod2.erase u₀, a * u.1 + b * u.2 = c := by decide

/-- Over `ZMod 2`, the `3`-point set `U = {(0, 0), (1, 0), (0, 1)}` has cardinality
`Nat.card (ZMod 2) + 1 = 3`, is inclusion-minimal among sets blocking all affine lines
`a * x + b * y = c` (`(a, b) ≠ (0, 0)`), and admits a bivariate Rédei decomposition with
`k' = 1`. -/
theorem exists_minimal_affine_blocking_redei_zmod_two :
    ∃ U : Finset (ZMod 2 × ZMod 2),
      U.card = Nat.card (ZMod 2) + 1 ∧
      (∀ a b c : ZMod 2, (a, b) ≠ (0, 0) → ∃ u ∈ U, a * u.1 + b * u.2 = c) ∧
      (∀ u₀ ∈ U, ¬ ∀ a b c : ZMod 2, (a, b) ≠ (0, 0) →
        ∃ u ∈ U.erase u₀, a * u.1 + b * u.2 = c) ∧
      ∃ G F : (Polynomial (ZMod 2))[X],
        affineRedeiPoly U =
          (Polynomial.X ^ Nat.card (ZMod 2) - Polynomial.X) * G +
            Polynomial.C (Polynomial.X ^ Nat.card (ZMod 2) - Polynomial.X) * F ∧
        BivariateTotDegLe 1 G ∧ BivariateTotDegLe 1 F ∧ G.Monic ∧ G.natDegree = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardK : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hcardU : witnessZMod2.card = Nat.card (ZMod 2) + 1 := by rw [witnessZMod2_card, hcardK]
  refine ⟨witnessZMod2, hcardU, witnessZMod2_block, witnessZMod2_min,
    exists_affineRedeiPoly_decomp hcardU (by rw [hcardK]; omega) fun y₀ c ↦ ?_⟩
  obtain ⟨u, hu, huc⟩ := witnessZMod2_block y₀ 1 c (fun h ↦ one_ne_zero (congrArg Prod.snd h))
  exact ⟨u, hu, by simpa only [one_mul] using huc⟩

private def witnessZMod3 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2)}

private lemma witnessZMod3_card : witnessZMod3.card = 5 := by decide

private lemma witnessZMod3_block :
    ∀ y₀ c : ZMod 3, ∃ u ∈ witnessZMod3, y₀ * u.1 + u.2 = c := by decide

private lemma witnessZMod3_min :
    ∀ u₀ ∈ witnessZMod3, ¬ ∀ y₀ c : ZMod 3,
      ∃ u ∈ witnessZMod3.erase u₀, y₀ * u.1 + u.2 = c := by decide

/-- Over `ZMod 3`, the `5`-point set `U = {(0, 0), (1, 0), (1, 1), (2, 0), (2, 2)}` has
cardinality `Nat.card (ZMod 3) + 2 = 5` (`k' = 2 < 3`), is inclusion-minimal with respect to
blocking non-vertical affine lines, and admits coprime Rédei quotient components `G, F`. -/
theorem exists_minimal_affine_blocking_redei_zmod_three :
    ∃ U : Finset (ZMod 3 × ZMod 3),
      U.card = Nat.card (ZMod 3) + 2 ∧
      (∀ y₀ c : ZMod 3, ∃ u ∈ U, y₀ * u.1 + u.2 = c) ∧
      (∀ u₀ ∈ U, ¬ ∀ y₀ c : ZMod 3, ∃ u ∈ U.erase u₀, y₀ * u.1 + u.2 = c) ∧
      ∃ G F : (Polynomial (ZMod 3))[X],
        affineRedeiPoly U =
          (Polynomial.X ^ Nat.card (ZMod 3) - Polynomial.X) * G +
            Polynomial.C (Polynomial.X ^ Nat.card (ZMod 3) - Polynomial.X) * F ∧
        BivariateTotDegLe 2 G ∧ BivariateTotDegLe 2 F ∧ G.Monic ∧ G.natDegree = 2 ∧
        (∀ ϖ : (Polynomial (ZMod 3))[X], Irreducible ϖ → ¬ (ϖ ∣ G ∧ ϖ ∣ F)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcardK : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hcardU : witnessZMod3.card = Nat.card (ZMod 3) + 2 := by rw [witnessZMod3_card, hcardK]
  obtain ⟨G, F, hdecomp, htotG, htotF, hG_mon, hG_deg⟩ :=
    exists_affineRedeiPoly_decomp hcardU (by rw [hcardK]; omega) witnessZMod3_block
  refine ⟨witnessZMod3, hcardU, witnessZMod3_block, witnessZMod3_min,
    G, F, hdecomp, htotG, htotF, hG_mon, hG_deg,
    not_irreducible_dvd_both_of_minimal_affine hdecomp fun u₀ hu₀ hall ↦
      witnessZMod3_min u₀ hu₀ fun y₀ c ↦ ?_⟩
  obtain ⟨u, hu, hne, huc⟩ := hall y₀ c
  exact ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩, huc⟩

end Witnesses

end Projectivization
