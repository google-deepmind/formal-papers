/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Complete Permutation Polynomials and Prime-Field Rigidity

This module develops the general theory of complete permutation polynomials over semirings, rings,
and finite fields, extending `PaperLib.FieldTheory.Finite.PermutationPolynomial`, all proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complete permutation polynomials (`Polynomial.IsCompletePermutation`,
   `Polynomial.IsCompleteToLevel`, `Polynomial.IsMaximallyComplete`)**:
   a polynomial `f ∈ R[X]` is a complete permutation polynomial if both `f` and `f + X` permute
   `R`; it is complete to level `k > 0` if `f + j X` permutes `R` for all `0 ≤ j ≤ k`; and it is
   maximally complete if it is complete to level `ringChar R - 1`. We establish basic projections,
   monotonicity, `0`/`1` simp characterizations, and invariance under ring isomorphisms.
2. **Characteristic-two collapse and prime-characteristic periodicity**:
   over any semiring of characteristic `2`, completeness to any positive level `k > 0` collapses to
   `Polynomial.IsCompletePermutation`; over any ring of prime characteristic `p`, maximal
   completeness is equivalent to completeness to every positive level `k > 0`.
3. **Affine completeness thresholds**:
   over a finite field `K` of prime characteristic `p`, any linear polynomial `a X + b` with `a`
   outside the prime subfield `𝔽_p = Set.range (Nat.cast : ℕ → K)` is maximally complete; in
   contrast, for `1 ≤ a' < p - 1`, `a' X + b` is complete to exact level `p - 1 - a'` and fails at
   level `p - a'`, and `-X + b` is never complete.
4. **Prime-field complete permutation rigidity (Niederreiter–Robinson)**:
   over a prime field `K = 𝔽_p` with `p ≥ 3`, every polynomial `f ∈ K[X]` complete to level `p - 2`
   evaluates identically to `x ↦ x + f(0)`, has reduced remainder `f %ₘ (X ^ p - X) = X + C (f 0)`,
   and therefore has reduced degree `1`; consequently no polynomial over a prime field is maximally
   complete. Concrete witnesses exhibit a maximally complete linear polynomial over
   `𝔽_9 = GaloisField 3 2` and rule out nonlinear reduced polynomials of degree `< 5` complete to
   level `3` over `ZMod 5`.

## Main definitions

- `Polynomial.IsCompletePermutation`: predicate asserting that both `f` and `f + X` are permutation
  polynomials of `R`.
- `Polynomial.IsCompleteToLevel`: predicate asserting `0 < k` and `(f + C (j : R) * X)` is a
  permutation polynomial for every `j ≤ k`.
- `Polynomial.IsMaximallyComplete`: completeness to level `ringChar R - 1`.

## Main results

- `Polynomial.not_isCompleteToLevel_zero`, `Polynomial.isCompleteToLevel_one_iff`,
  `Polynomial.IsCompleteToLevel.mono`, `Polynomial.isCompleteToLevel_map_iff_of_ringEquiv`,
  `Polynomial.isCompletePermutation_map_iff_of_ringEquiv`: basic API, monotonicity, `0`/`1` simp
  laws, and ring-isomorphism transport.
- `FiniteField.isCompleteToLevel_iff_isCompletePermutation_of_char_two`,
  `Polynomial.IsMaximallyComplete.isCompleteToLevel`,
  `Polynomial.isMaximallyComplete_iff_forall_isCompleteToLevel`: characteristic-two collapse and
  prime-characteristic maximal completeness periodicity.
- `FiniteField.isMaximallyComplete_C_mul_X_add_C`,
  `FiniteField.isCompleteToLevel_C_mul_X_add_C_of_natCast`,
  `FiniteField.not_isCompleteToLevel_C_mul_X_add_C_of_natCast`,
  `FiniteField.not_isCompletePermutation_neg_X_add_C`: exact affine completeness thresholds.
- `FiniteField.eval_eq_add_eval_zero_of_isCompleteToLevel_prime`,
  `FiniteField.modByMonic_eq_X_add_C_of_isCompleteToLevel_prime`,
  `FiniteField.natDegree_modByMonic_eq_one_of_isCompleteToLevel_prime`,
  `FiniteField.exists_isMaximallyComplete_galoisField_three_two`,
  `FiniteField.not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five`,
  `FiniteField.not_isMaximallyComplete_of_prime`: prime-field rigidity, nonexistence of maximally
  complete polynomials over prime fields, and concrete finite-field witnesses.

## References

- H. Niederreiter and K. H. Robinson, *Complete mappings of finite fields*, Journal of the
  Australian Mathematical Society, Series A, 33(2), 1982, pp. 197–212,
  `doi:10.1017/s1446788700018346`.
- R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, `doi:10.1017/cbo9780511525926`.
- L. A. Bassalygo and V. A. Zinoviev, *Permutation and complete permutation polynomials*, Finite
  Fields and Their Applications, 2015, `doi:10.1016/j.ffa.2014.11.010`.
- Z. Tu, X. Zeng, and L. Hu, *Several classes of complete permutation polynomials*, Finite Fields
  and Their Applications, 2013, `doi:10.1016/j.ffa.2013.09.007`.
- G. Wu, N. Li, T. Helleseth, and Y. Zhang, *Some classes of monomial complete permutation
  polynomials over finite fields of characteristic two*, Finite Fields and Their Applications,
  2014, `doi:10.1016/j.ffa.2014.01.011`.
- B. Wu and D. Lin, *On constructing complete permutation polynomials over finite fields of even
  characteristic*, Discrete Applied Mathematics, 2014, `doi:10.1016/j.dam.2014.11.008`.
* S. Rajagopal, P. Vanchinathan, *Higher Level Completeness for Permutation Polynomials*,
  arXiv:2310.12466 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A univariate polynomial $f \in R[X]$ over a semiring $R$ is a *complete permutation
polynomial* if both $f$ and $f + X$ are permutation polynomials of $R$. -/
@[expose]
def IsCompletePermutation (f : R[X]) : Prop :=
  f.IsPermutation ∧ (f + X).IsPermutation

/-- Definitional unfolding of `Polynomial.IsCompletePermutation`. -/
theorem isCompletePermutation_def (f : R[X]) :
    f.IsCompletePermutation = (f.IsPermutation ∧ (f + X).IsPermutation) :=
  rfl

/-- Equivalence characterization of `Polynomial.IsCompletePermutation`. -/
@[grind =]
theorem isCompletePermutation_iff {f : R[X]} :
    f.IsCompletePermutation ↔ f.IsPermutation ∧ (f + X).IsPermutation :=
  Iff.rfl

/-- A complete permutation polynomial $f \in R[X]$ is in particular a permutation polynomial. -/
theorem IsCompletePermutation.isPermutation {f : R[X]} (hf : f.IsCompletePermutation) :
    f.IsPermutation :=
  hf.1

/-- If $f \in R[X]$ is a complete permutation polynomial, then $f + X$ is a permutation polynomial.
-/
theorem IsCompletePermutation.add_X_isPermutation {f : R[X]} (hf : f.IsCompletePermutation) :
    (f + X).IsPermutation :=
  hf.2

/-- A univariate polynomial $f \in R[X]$ over a semiring $R$ is *complete to level $k$*
($k \in \mathbb{N}$) if $k > 0$ and $f + j X$ is a permutation polynomial of $R$ for every
$0 \le j \le k$. -/
@[expose]
def IsCompleteToLevel (k : ℕ) (f : R[X]) : Prop :=
  0 < k ∧ ∀ j : ℕ, j ≤ k → (f + C (j : R) * X).IsPermutation

/-- Definitional unfolding of `Polynomial.IsCompleteToLevel`. -/
theorem isCompleteToLevel_def (k : ℕ) (f : R[X]) :
    f.IsCompleteToLevel k = (0 < k ∧ ∀ j : ℕ, j ≤ k → (f + C (j : R) * X).IsPermutation) :=
  rfl

/-- Equivalence characterization of `Polynomial.IsCompleteToLevel`. -/
@[grind =]
theorem isCompleteToLevel_iff {k : ℕ} {f : R[X]} :
    f.IsCompleteToLevel k ↔ 0 < k ∧ ∀ j : ℕ, j ≤ k → (f + C (j : R) * X).IsPermutation :=
  Iff.rfl

/-- Completeness to level $k$ forces $k > 0$. -/
theorem IsCompleteToLevel.pos {k : ℕ} {f : R[X]} (hf : f.IsCompleteToLevel k) : 0 < k :=
  hf.1

/-- If $f \in R[X]$ is complete to level $k$, then $f + j X$ is a permutation polynomial for every
$j \le k$. -/
theorem IsCompleteToLevel.isPermutation_add_natCast_mul_X {k : ℕ} {f : R[X]}
    (hf : f.IsCompleteToLevel k) {j : ℕ} (hj : j ≤ k) :
    (f + C (j : R) * X).IsPermutation :=
  hf.2 j hj

/-- Any polynomial complete to some level $k$ is a permutation polynomial (at $j = 0$). -/
theorem IsCompleteToLevel.isPermutation {k : ℕ} {f : R[X]} (hf : f.IsCompleteToLevel k) :
    f.IsPermutation := by
  simpa using hf.isPermutation_add_natCast_mul_X (Nat.zero_le k)

/-- Any polynomial complete to some level $k$ is a complete permutation polynomial (evaluating at
$j = 0$ and $j = 1$). -/
theorem IsCompleteToLevel.isCompletePermutation {k : ℕ} {f : R[X]} (hf : f.IsCompleteToLevel k) :
    f.IsCompletePermutation :=
  ⟨hf.isPermutation, by simpa using hf.isPermutation_add_natCast_mul_X hf.pos⟩

/-- No polynomial is complete to level $0$. -/
@[simp]
theorem not_isCompleteToLevel_zero (f : R[X]) : ¬ f.IsCompleteToLevel 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- Completeness to level $1$ is equivalent to being a complete permutation polynomial. -/
@[simp, grind =]
theorem isCompleteToLevel_one_iff {f : R[X]} :
    f.IsCompleteToLevel 1 ↔ f.IsCompletePermutation := by
  refine ⟨IsCompleteToLevel.isCompletePermutation, fun hf ↦ ⟨Nat.one_pos, fun j hj ↦ ?_⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · simpa using hf.isPermutation
  · simpa using hf.add_X_isPermutation

/-- Completeness to level $k$ is downward monotone in the level $k' > 0$. -/
theorem IsCompleteToLevel.mono {k k' : ℕ} (hk' : 0 < k') (hle : k' ≤ k) {f : R[X]}
    (hf : f.IsCompleteToLevel k) : f.IsCompleteToLevel k' :=
  ⟨hk', fun _ hj ↦ hf.isPermutation_add_natCast_mul_X (hj.trans hle)⟩

/-- A univariate polynomial $f \in R[X]$ is *maximally complete* if it is complete to level
`ringChar R - 1` (covering all $0 \le j < p$ in prime characteristic $p$). -/
@[expose]
def IsMaximallyComplete (f : R[X]) : Prop :=
  f.IsCompleteToLevel (ringChar R - 1)

/-- Definitional unfolding of `Polynomial.IsMaximallyComplete`. -/
theorem isMaximallyComplete_def (f : R[X]) :
    f.IsMaximallyComplete = f.IsCompleteToLevel (ringChar R - 1) :=
  rfl

/-- Equivalence characterization of `Polynomial.IsMaximallyComplete`. -/
@[grind =]
theorem isMaximallyComplete_iff {f : R[X]} :
    f.IsMaximallyComplete ↔ f.IsCompleteToLevel (ringChar R - 1) :=
  Iff.rfl

/-- Transporting `Polynomial.IsCompleteToLevel` across a ring isomorphism $e : R \simeq+* S$. -/
theorem isCompleteToLevel_map_iff_of_ringEquiv {S : Type*} [Semiring S] (e : R ≃+* S) {k : ℕ}
    {f : R[X]} : (f.map (e : R →+* S)).IsCompleteToLevel k ↔ f.IsCompleteToLevel k := by
  rw [isCompleteToLevel_iff, isCompleteToLevel_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  have hmap : (f + C (j : R) * X).map (e : R →+* S) = f.map (e : R →+* S) + C (j : S) * X := by
    simp
  rw [← hmap, isPermutation_map_iff_of_ringEquiv e]

/-- Transporting `Polynomial.IsCompletePermutation` across a ring isomorphism $e : R \simeq+* S$.
-/
theorem isCompletePermutation_map_iff_of_ringEquiv {S : Type*} [Semiring S] (e : R ≃+* S)
    {f : R[X]} : (f.map (e : R →+* S)).IsCompletePermutation ↔ f.IsCompletePermutation := by
  simp only [← isCompleteToLevel_one_iff]
  exact isCompleteToLevel_map_iff_of_ringEquiv e

end Semiring

section Ring

/-- Over a ring $R$ of prime characteristic $p$, any maximally complete polynomial is complete to
every positive level $k > 0$. -/
theorem IsMaximallyComplete.isCompleteToLevel {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {f : R[X]} (hf : f.IsMaximallyComplete) {k : ℕ} (hk : 0 < k) :
    f.IsCompleteToLevel k := by
  rw [isMaximallyComplete_iff] at hf
  rw [isCompleteToLevel_iff]
  refine ⟨hk, fun j _ ↦ ?_⟩
  have hrc : ringChar R = p := ringChar.eq R p
  have hlt : j % p < p := Nat.mod_lt j (Fact.out : p.Prime).pos
  have hle : j % p ≤ ringChar R - 1 := by omega
  have hcast : (j : R) = ((j % p : ℕ) : R) := CharP.cast_eq_mod R p j
  rw [hcast]
  exact hf.isPermutation_add_natCast_mul_X hle

/-- Over a ring $R$ of prime characteristic $p$, maximal completeness is equivalent to completeness
to every positive level $k > 0$. -/
theorem isMaximallyComplete_iff_forall_isCompleteToLevel {R : Type*} [Ring R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {f : R[X]} :
    f.IsMaximallyComplete ↔ ∀ k : ℕ, 0 < k → f.IsCompleteToLevel k := by
  refine ⟨fun hf k hk ↦ hf.isCompleteToLevel hk, fun h ↦ ?_⟩
  have hrc : ringChar R = p := ringChar.eq R p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [isMaximallyComplete_iff]
  exact h (ringChar R - 1) (by omega)

end Ring

end Polynomial

namespace FiniteField

section BasicAndAffine

/-- Over any semiring $R$ of characteristic $2$, completeness to any positive level $k > 0$
coincides with being a complete permutation polynomial. -/
theorem isCompleteToLevel_iff_isCompletePermutation_of_char_two {R : Type*} [Semiring R]
    [CharP R 2] {k : ℕ} (hk : 0 < k) {f : R[X]} :
    f.IsCompleteToLevel k ↔ f.IsCompletePermutation := by
  refine ⟨IsCompleteToLevel.isCompletePermutation, fun hf ↦ ?_⟩
  rw [isCompleteToLevel_iff]
  refine ⟨hk, fun j _ ↦ ?_⟩
  rw [CharP.cast_eq_mod R 2 j]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]
    simpa using hf.isPermutation
  · rw [h1]
    simpa using hf.add_X_isPermutation

private lemma natCast_ringChar_sub_one {R : Type*} [Ring R] (hpos : 0 < ringChar R) :
    ((ringChar R - 1 : ℕ) : R) = -1 := by
  have hadd : ((ringChar R - 1 : ℕ) : R) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hpos, ringChar.Nat.cast_ringChar]
  exact eq_neg_of_add_eq_zero_left hadd

/-- Over a finite field $K$, any linear polynomial $a X + b \in K[X]$ whose leading coefficient
$a \in K$ does not lie in the image of $\mathbb{N} \to K$ (the prime subfield) is maximally
complete. -/
theorem isMaximallyComplete_C_mul_X_add_C {K : Type*} [Field K] [Finite K] {a : K}
    (ha : a ∉ Set.range (Nat.cast : ℕ → K)) (b : K) :
    (C a * X + C b).IsMaximallyComplete := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  rw [isMaximallyComplete_iff, isCompleteToLevel_iff]
  refine ⟨Nat.sub_pos_of_lt hp.one_lt, fun j _ ↦ ?_⟩
  have hpoly : C a * X + C b + C (j : K) * X = C (a + (j : K)) * X + C b := by
    rw [C_add]
    ring
  rw [hpoly]
  refine IsUnit.isPermutation_C_mul_X_add_C (Ne.isUnit ?_) b
  intro hzero
  apply ha
  refine ⟨j * (ringChar K - 1), ?_⟩
  rw [Nat.cast_mul, natCast_ringChar_sub_one hp.pos, mul_neg_one]
  exact (eq_neg_of_add_eq_zero_left hzero).symm

/-- Over a field $K$ of characteristic $p = \mathrm{ringChar}(K)$, for any integer
$1 \le a' < p - 1$ and $b \in K$, the prime-subfield linear polynomial $a' X + b \in K[X]$ is
complete to level $p - 1 - a'$. -/
theorem isCompleteToLevel_C_mul_X_add_C_of_natCast {K : Type*} [Field K] {a' : ℕ}
    (ha1 : 1 ≤ a') (ha2 : a' < ringChar K - 1) (b : K) :
    (C (a' : K) * X + C b).IsCompleteToLevel (ringChar K - 1 - a') := by
  rw [isCompleteToLevel_iff]
  refine ⟨by omega, fun j hj ↦ ?_⟩
  have hpoly : C (a' : K) * X + C b + C (j : K) * X = C ((a' + j : ℕ) : K) * X + C b := by
    rw [Nat.cast_add, C_add]
    ring
  rw [hpoly]
  refine IsUnit.isPermutation_C_mul_X_add_C (Ne.isUnit ?_) b
  rw [ne_eq, ringChar.spec]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- Over a finite field $K$ of characteristic $p = \mathrm{ringChar}(K)$, for any integer
$0 \le a' \le p - 1$ and $b \in K$, the linear polynomial $a' X + b \in K[X]$ fails to be
complete to level $p - a'$. -/
theorem not_isCompleteToLevel_C_mul_X_add_C_of_natCast {K : Type*} [Field K] [Finite K] {a' : ℕ}
    (ha2 : a' ≤ ringChar K - 1) (b : K) :
    ¬ (C (a' : K) * X + C b).IsCompleteToLevel (ringChar K - a') := by
  have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
  have ha_le : a' ≤ ringChar K :=
    le_of_lt (Nat.lt_of_le_of_lt ha2 (Nat.sub_lt hp.pos Nat.one_pos))
  intro hcomp
  have hperm := hcomp.isPermutation_add_natCast_mul_X (le_refl (ringChar K - a'))
  have hcast : (a' : K) + ((ringChar K - a' : ℕ) : K) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' ha_le, ringChar.Nat.cast_ringChar]
  have hpoly : C (a' : K) * X + C b + C ((ringChar K - a' : ℕ) : K) * X = C b := by
    calc C (a' : K) * X + C b + C ((ringChar K - a' : ℕ) : K) * X
        = C ((a' : K) + ((ringChar K - a' : ℕ) : K)) * X + C b := by rw [C_add]; ring
      _ = C b := by rw [hcast, C_0, zero_mul, zero_add]
  rw [hpoly] at hperm
  exact not_isPermutation_C b hperm

/-- Over any field $K$, $-X + b \in K[X]$ is not a complete permutation polynomial. -/
theorem not_isCompletePermutation_neg_X_add_C {K : Type*} [Field K] (b : K) :
    ¬ (-X + C b : K[X]).IsCompletePermutation := by
  intro hcomp
  have hperm := hcomp.add_X_isPermutation
  have hpoly : (-X + C b : K[X]) + X = C b := by ring
  rw [hpoly] at hperm
  exact not_isPermutation_C b hperm

end BasicAndAffine

section PrimeFieldRigidity

/-- **Prime-field complete permutation rigidity**: over a prime field $K = \mathbb{F}_p$ of odd
characteristic $p = \mathrm{ringChar}(K) \ge 3$, every polynomial $f \in K[X]$ complete to level
$p - 2$ evaluates identically to $x \mapsto x + f(0)$. -/
theorem eval_eq_add_eval_zero_of_isCompleteToLevel_prime {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = ringChar K) (hp3 : 3 ≤ ringChar K) {f : K[X]}
    (hf : f.IsCompleteToLevel (ringChar K - 2)) (x : K) :
    f.eval x = x + f.eval 0 := by
  by_cases hx : x = 0
  · simp [hx]
  let _ := Fintype.ofFinite K
  let p := ringChar K
  have hFcard : Fintype.card K = p := Nat.card_eq_fintype_card.symm.trans hcard
  have hbij : Function.Bijective (fun m : Fin p ↦ (m.val : K)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab ↦ Fin.ext ?_, by rw [Fintype.card_fin, hFcard]⟩
    exact CharP.natCast_injOn_Iio K p (Set.mem_Iio.mpr a.isLt) (Set.mem_Iio.mpr b.isLt) hab
  let q : K := (f.eval x - f.eval 0) / x
  obtain ⟨⟨m, hm⟩, hmq⟩ := hbij.surjective q
  have hm1 : m = 1 := by
    by_contra hne
    let j : ℕ := if m = 0 then 0 else p - m
    have hj_le : j ≤ p - 2 := by
      dsimp only [j]
      split_ifs <;> omega
    have hqj : q + (j : K) = 0 := by
      rw [← hmq]
      dsimp only [j]
      split_ifs with hm0
      · simp [hm0]
      · rw [← Nat.cast_add, Nat.add_sub_cancel' (le_of_lt hm), ringChar.Nat.cast_ringChar]
    have heval : (f + C (j : K) * X).eval x = (f + C (j : K) * X).eval 0 := by
      have hmul : (q + (j : K)) * x = 0 := by rw [hqj, zero_mul]
      have hqx : q * x = f.eval x - f.eval 0 := div_mul_cancel₀ _ hx
      simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
      linear_combination hmul - hqx
    exact hx ((hf.isPermutation_add_natCast_mul_X hj_le).injective heval)
  have hq1 : q = 1 := by simpa [hm1] using hmq.symm
  have hsub : f.eval x - f.eval 0 = x := by
    calc f.eval x - f.eval 0 = q * x := (div_mul_cancel₀ _ hx).symm
      _ = x := by rw [hq1, one_mul]
  exact eq_add_of_sub_eq hsub

/-- Over a prime field $K = \mathbb{F}_p$ ($p \ge 3$), any polynomial $f \in K[X]$ complete to
level $p - 2$ reduces modulo $X^{|K|} - X$ to the linear polynomial $X + C(f(0))$. -/
theorem modByMonic_eq_X_add_C_of_isCompleteToLevel_prime {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = ringChar K) (hp3 : 3 ≤ ringChar K) {f : K[X]}
    (hf : f.IsCompleteToLevel (ringChar K - 2)) :
    f %ₘ (X ^ Fintype.card K - X) = X + C (f.eval 0) := by
  have hcard' : Nat.card K = ringChar K := Nat.card_eq_fintype_card.trans hcard
  have heval : ∀ x : K, f.eval x = (X + C (f.eval 0)).eval x := fun x ↦ by
    simpa using eval_eq_add_eval_zero_of_isCompleteToLevel_prime hcard' hp3 hf x
  rw [eval_eq_iff_modByMonic_eq.mp heval]
  have hmonic : (X ^ Fintype.card K - X : K[X]).Monic :=
    monic_X_pow_sub (by simp [Fintype.one_lt_card])
  have hlt : (X + C (f.eval 0)).degree < (X ^ Fintype.card K - X : K[X]).degree := by
    rw [degree_X_add_C, degree_X_pow_sub_X Fintype.one_lt_card]
    exact_mod_cast (by omega : 1 < Fintype.card K)
  exact (modByMonic_eq_self_iff hmonic).mpr hlt

/-- Over a prime field $K = \mathbb{F}_p$ ($p \ge 3$), any polynomial $f \in K[X]$ complete to
level $p - 2$ has reduced remainder of degree $1$ modulo $X^{|K|} - X$. -/
theorem natDegree_modByMonic_eq_one_of_isCompleteToLevel_prime {K : Type*} [Field K] [Fintype K]
    (hcard : Fintype.card K = ringChar K) (hp3 : 3 ≤ ringChar K) {f : K[X]}
    (hf : f.IsCompleteToLevel (ringChar K - 2)) :
    (f %ₘ (X ^ Fintype.card K - X)).natDegree = 1 := by
  rw [modByMonic_eq_X_add_C_of_isCompleteToLevel_prime hcard hp3 hf, natDegree_X_add_C]

/-- Non-prime finite-field witness: $\mathbb{F}_9 = \mathrm{GF}(3, 2)$ admits a maximally complete
(linear) polynomial. -/
theorem exists_isMaximallyComplete_galoisField_three_two :
    ∃ f : (GaloisField 3 2)[X], f.IsMaximallyComplete := by
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ := Fintype.ofFinite (GaloisField 3 2)
  classical
  let primeSub : Finset (GaloisField 3 2) := (range 3).image (Nat.cast : ℕ → GaloisField 3 2)
  have hcardSub : #primeSub ≤ 3 := (card_image_le).trans (by simp)
  have hcardField : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hlt : #primeSub < #(univ : Finset (GaloisField 3 2)) := by
    rw [card_univ, hcardField]
    omega
  have hnot_sub : ¬ (univ : Finset (GaloisField 3 2)) ⊆ primeSub :=
    fun hsub ↦ hlt.not_ge (card_le_card hsub)
  obtain ⟨a, _, ha_notMem⟩ := not_subset.mp hnot_sub
  have ha_range : a ∉ Set.range (Nat.cast : ℕ → GaloisField 3 2) := by
    rintro ⟨n, rfl⟩
    apply ha_notMem
    refine mem_image.mpr ⟨n % 3, mem_range.mpr (Nat.mod_lt n (by decide)), ?_⟩
    exact (CharP.cast_eq_mod (GaloisField 3 2) 3 n).symm
  exact ⟨C a * X, by simpa using isMaximallyComplete_C_mul_X_add_C ha_range 0⟩

/-- Concrete prime-field non-existence witness: over $\mathbb{F}_5$, no reduced polynomial $f$
with $1 < \deg(f) < 5$ is complete to level $3$. -/
theorem not_exists_nonLinear_reduced_isCompleteToLevel_zmod_five :
    ¬ ∃ f : (ZMod 5)[X], 1 < f.natDegree ∧ f.natDegree < 5 ∧ f.IsCompleteToLevel 3 := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  rintro ⟨f, hdeg1, hdeg5, hf⟩
  have hcard : Fintype.card (ZMod 5) = ringChar (ZMod 5) := by
    rw [ZMod.card 5, ringChar.eq (ZMod 5) 5]
  have hp3 : 3 ≤ ringChar (ZMod 5) := by
    rw [ringChar.eq (ZMod 5) 5]
    decide
  have hf' : f.IsCompleteToLevel (ringChar (ZMod 5) - 2) := by
    rwa [ringChar.eq (ZMod 5) 5]
  have hred_deg : (f %ₘ (X ^ Fintype.card (ZMod 5) - X)).natDegree = 1 :=
    natDegree_modByMonic_eq_one_of_isCompleteToLevel_prime hcard hp3 hf'
  have hmonic : (X ^ Fintype.card (ZMod 5) - X : (ZMod 5)[X]).Monic :=
    monic_X_pow_sub (by simp)
  have hlt : f.degree < (X ^ Fintype.card (ZMod 5) - X : (ZMod 5)[X]).degree := by
    rw [degree_X_pow_sub_X Fintype.one_lt_card, ZMod.card 5]
    exact degree_lt_iff_coeff_zero f 5 |>.mpr fun m hm ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  rw [(modByMonic_eq_self_iff hmonic).mpr hlt] at hred_deg
  omega

/-- Over a prime field $K = \mathbb{F}_p$, no polynomial $f \in K[X]$ is maximally complete. -/
theorem not_isMaximallyComplete_of_prime {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = ringChar K) (f : K[X]) : ¬ f.IsMaximallyComplete := by
  intro hf
  let _ := Fintype.ofFinite K
  let p := ringChar K
  have hp_prime : p.Prime := CharP.char_is_prime K p
  have hFcard : Fintype.card K = p := Nat.card_eq_fintype_card.symm.trans hcard
  rcases hp_prime.eq_two_or_odd with hp2 | _
  · classical
    have hperm0 : f.IsPermutation := (isMaximallyComplete_iff.mp hf).isPermutation
    have hperm1 : (f + X).IsPermutation :=
      (isMaximallyComplete_iff.mp hf).isCompletePermutation.add_X_isPermutation
    have hsum0 : ∑ x : K, f.eval x = ∑ x : K, x :=
      Equiv.sum_comp hperm0.toEquiv (fun x : K ↦ x)
    have hsum1 : ∑ x : K, (f + X).eval x = ∑ x : K, x :=
      Equiv.sum_comp hperm1.toEquiv (fun x : K ↦ x)
    have hsum_add : ∑ x : K, (f + X).eval x = (∑ x : K, f.eval x) + ∑ x : K, x := by
      simp [eval_add, sum_add_distrib]
    have hsum_zero : ∑ x : K, x = 0 := by
      rw [hsum1, hsum0] at hsum_add
      exact left_eq_add.mp hsum_add
    have huniv : ({0, 1} : Finset K) = univ := by
      apply Finset.eq_of_subset_of_card_le (subset_univ _)
      rw [card_pair (zero_ne_one' K), card_univ, hFcard, hp2]
    rw [← huniv, sum_pair (zero_ne_one' K), zero_add] at hsum_zero
    exact one_ne_zero hsum_zero
  · have hp3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    have hf_sub : f.IsCompleteToLevel (p - 2) :=
      (isMaximallyComplete_iff.mp hf).mono (by omega) (by omega)
    have hf_max : (f + C ((p - 1 : ℕ) : K) * X).IsPermutation :=
      (isMaximallyComplete_iff.mp hf).isPermutation_add_natCast_mul_X (le_refl (p - 1))
    have hconst : (f + C ((p - 1 : ℕ) : K) * X).eval 1 =
        (f + C ((p - 1 : ℕ) : K) * X).eval 0 := by
      have hev1 := eval_eq_add_eval_zero_of_isCompleteToLevel_prime hcard hp3 hf_sub 1
      have hm1 : ((p - 1 : ℕ) : K) = -1 := natCast_ringChar_sub_one hp_prime.pos
      simp only [eval_add, eval_mul, eval_C, eval_X, hev1, hm1]
      ring
    exact one_ne_zero (hf_max.injective hconst)

end PrimeFieldRigidity

end FiniteField
