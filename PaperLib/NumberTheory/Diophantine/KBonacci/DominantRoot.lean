/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Analysis.Real.GeomSumRoot
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dominant Root and Ratio Asymptotics of $k$-Generalized Fibonacci Sequences

This module develops the spectral, generating-function, and asymptotic theory of the order-$k$
$k$-generalized Fibonacci ($k$-bonacci) linear recurrence $u_{n+k} = \sum_{i=0}^{k-1} u_{n+i}$
and its canonical integer sequence `PaperLib.Nat.kBonacci k`, under standard Lean axioms.

For $k \ge 1$, the denominator polynomial `PaperLib.Polynomial.kBonacciDenomPoly k`
($1 - \sum_{j=1}^k X^j \in \mathbb{Z}[X]$) vanishes at `Real.geomSumRoot k` and satisfies the
strict complex minimum-modulus inequality `Real.geomSumRoot k < ‖z‖` at every other complex root
`z`. Passing to reciprocals for $k \ge 2$, the monic characteristic polynomial
`PaperLib.Polynomial.kBonacciPoly k` ($X^k - \sum_{j=0}^{k-1} X^j \in \mathbb{Z}[X]$) has
`(Real.geomSumRoot k)⁻¹` as its unique simple dominant root over $\mathbb{C}$ and $\mathbb{Q}$.
Using minimal characteristic polynomials and Binet expansions, every rational solution of
`PaperLib.LinearRecurrence.kBonacciRec ℚ k` with nonnegative initial values $u_0, \dots, u_{k-1}$
not all zero has unique simple dominant root `(Real.geomSumRoot k)⁻¹`, strictly positive dominant
coefficient, and consecutive-term ratio limit
$u_{n+1} / u_n \to (\mathrm{geomSumRoot}\;k)^{-1}$ (Miles 1960; Flores 1967; Knuth 1998).

## Main declarations

* `PaperLib.Polynomial.kBonacciPoly`, `PaperLib.Polynomial.monic_kBonacciPoly`,
  `PaperLib.Polynomial.natDegree_kBonacciPoly`, `PaperLib.Polynomial.aeval_kBonacciPoly`,
  `PaperLib.Polynomial.kBonacciPoly_two`, `PaperLib.Polynomial.kBonacciDenomPoly`,
  `PaperLib.Polynomial.coeff_zero_kBonacciDenomPoly`,
  `PaperLib.Polynomial.aeval_kBonacciDenomPoly`: characteristic and denominator polynomials of the
  $k$-generalized Fibonacci recurrence over `ℤ`.
* `PaperLib.Polynomial.aeval_geomSumRoot_kBonacciDenomPoly`,
  `PaperLib.Polynomial.geomSumRoot_lt_norm_of_aeval_kBonacciDenomPoly_eq_zero`,
  `PaperLib.Polynomial.geomSumRoot_le_norm_of_aeval_kBonacciDenomPoly_eq_zero`,
  `PaperLib.Polynomial.aeval_inv_geomSumRoot_kBonacciPoly`,
  `PaperLib.Polynomial.isUniqueSimpleDominantRoot_kBonacciPoly`,
  `PaperLib.Polynomial.hasUniqueSimpleDominantRealRoot_kBonacciPoly`: complex minimum-modulus root
  property of `kBonacciDenomPoly k` at `Real.geomSumRoot k` and unique simple dominant root
  property of `kBonacciPoly k` at `(Real.geomSumRoot k)⁻¹` for $k \ge 2$.
* `PaperLib.LinearRecurrence.kBonacciRec`, `PaperLib.LinearRecurrence.isSolution_kBonacciRec_iff`,
  `PaperLib.LinearRecurrence.charPoly_kBonacciRec`,
  `PaperLib.LinearRecurrence.denomPoly_kBonacciRec`,
  `PaperLib.LinearRecurrence.kBonacci_isSolution_kBonacciRec`,
  `PaperLib.PowerSeries.coe_kBonacciDenomPoly_mul_mk_kBonacci`: the order-$k$ $k$-bonacci linear
  recurrence and the formal power series generating-function identity
  $(1 - X - \dots - X^k) \sum_{n \ge 0} F_n^{(k)} X^n = X^{k-1}$.
* `PaperLib.LinearRecurrence.pos_of_kBonacciRec`,
  `PaperLib.LinearRecurrence.hasUniqueSimpleDominantRoot_of_kBonacciRec`,
  `PaperLib.LinearRecurrence.dominantCoeff_pos_of_kBonacciRec`,
  `PaperLib.LinearRecurrence.tendsto_ratio_of_kBonacciRec`,
  `PaperLib.LinearRecurrence.not_hasUniqueSimpleDominantRoot_zero`,
  `PaperLib.LinearRecurrence.hasUniqueSimpleDominantRoot_kBonacci`,
  `PaperLib.LinearRecurrence.dominantCoeff_pos_kBonacci`,
  `PaperLib.Real.tendsto_kBonacci_ratio`: eventual positivity, unique simple dominant root, positive
  dominant coefficient, and consecutive ratio convergence $F_{n+1}^{(k)} / F_n^{(k)} \to
  (\mathrm{geomSumRoot}\;k)^{-1}$ for $k \ge 2$.

## References

* E. P. Miles, *Generalized Fibonacci Numbers and Associated Matrices*, The American Mathematical
  Monthly **67** (1960), 745–752, `doi:10.1080/00029890.1960.11989593`.
* I. Flores, *Direct Calculation of $k$-Generalized Fibonacci Numbers*, The Fibonacci Quarterly
  **5** (1967), 259–266, `doi:10.1080/00150517.1967.12431301`.
* M. D. Miller, *On Generalized Fibonacci Numbers*, The American Mathematical Monthly **78**
  (1971), 1108–1109, `doi:10.1080/00029890.1971.11992952`.
* D. A. Wolfram, *Solving Generalized Fibonacci Recurrences*, The Fibonacci Quarterly **36**
  (1998), 129–145, `doi:10.1080/00150517.1998.12428948`.
* D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*, 2nd ed.,
  Addison-Wesley, 1998.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  Mathematical Surveys and Monographs **104**, American Mathematical Society, 2003,
  `doi:10.1090/surv/104`.
* Elisa Heinrich Mora, Noah A. Rosenberg, *An nth-cousin mating model and the n-anacci numbers*,
  arXiv:2506.16577 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Topology

/-! ### 1. Characteristic and denominator polynomials of the $k$-bonacci recurrence -/

namespace PaperLib.Polynomial

/-- The characteristic polynomial `X ^ k - ∑ j ∈ Finset.range k, X ^ j` in `ℤ[X]` of the order-`k`
$k$-generalized Fibonacci recurrence. -/
noncomputable def kBonacciPoly (k : ℕ) : ℤ[X] :=
  X ^ k - ∑ j ∈ Finset.range k, X ^ j

/-- Definitional expansion of `PaperLib.Polynomial.kBonacciPoly`. -/
theorem kBonacciPoly_def (k : ℕ) :
    kBonacciPoly k = X ^ k - ∑ j ∈ Finset.range k, X ^ j := by
  rfl

private lemma degree_sum_range_X_pow_lt {R : Type*} [Ring R] [Nontrivial R] (k : ℕ) :
    (∑ j ∈ Finset.range k, (X : R[X]) ^ j).degree < ((X : R[X]) ^ k).degree := by
  rw [degree_X_pow]
  refine (degree_sum_le (Finset.range k) fun j ↦ (X : R[X]) ^ j).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j hj ↦ ?_
  rw [degree_X_pow]
  exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj)

/-- For every `k : ℕ`, `PaperLib.Polynomial.kBonacciPoly k` is monic. -/
theorem monic_kBonacciPoly (k : ℕ) : (kBonacciPoly k).Monic := by
  rcases eq_or_ne k 0 with rfl | _
  · rw [kBonacciPoly_def, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
    exact monic_one
  · rw [kBonacciPoly_def]
    exact (monic_X_pow k).sub_of_left (degree_sum_range_X_pow_lt k)

/-- The natural degree of `PaperLib.Polynomial.kBonacciPoly k` is `k`. -/
@[simp, grind =]
theorem natDegree_kBonacciPoly (k : ℕ) : (kBonacciPoly k).natDegree = k := by
  rcases eq_or_ne k 0 with rfl | _
  · rw [kBonacciPoly_def, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero, natDegree_one]
  · apply natDegree_eq_of_degree_eq_some
    rw [kBonacciPoly_def, degree_sub_eq_left_of_degree_lt (degree_sum_range_X_pow_lt k),
      degree_X_pow]

/-- For every `k : ℕ`, `PaperLib.Polynomial.kBonacciPoly k` is nonzero. -/
theorem kBonacciPoly_ne_zero (k : ℕ) : kBonacciPoly k ≠ 0 :=
  (monic_kBonacciPoly k).ne_zero

/-- Evaluation of `PaperLib.Polynomial.kBonacciPoly k` in any commutative ring `R`. -/
theorem aeval_kBonacciPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    aeval x (kBonacciPoly k) = x ^ k - ∑ j ∈ Finset.range k, x ^ j := by
  rw [kBonacciPoly_def]
  simp [map_sub, map_sum]

/-- At `k = 2`, `PaperLib.Polynomial.kBonacciPoly 2` is the Fibonacci polynomial
`X ^ 2 - X - 1`. -/
theorem kBonacciPoly_two : kBonacciPoly 2 = X ^ 2 - X - 1 := by
  rw [kBonacciPoly_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  ring

/-- The denominator (reciprocal characteristic) polynomial `1 - ∑ j ∈ Finset.Icc 1 k, X ^ j` in
`ℤ[X]` of the order-`k` $k$-generalized Fibonacci recurrence. -/
noncomputable def kBonacciDenomPoly (k : ℕ) : ℤ[X] :=
  1 - ∑ j ∈ Finset.Icc 1 k, X ^ j

/-- Definitional expansion of `PaperLib.Polynomial.kBonacciDenomPoly`. -/
theorem kBonacciDenomPoly_def (k : ℕ) :
    kBonacciDenomPoly k = 1 - ∑ j ∈ Finset.Icc 1 k, X ^ j := by
  rfl

/-- The constant coefficient of `PaperLib.Polynomial.kBonacciDenomPoly k` is `1`. -/
@[simp, grind =]
theorem coeff_zero_kBonacciDenomPoly (k : ℕ) : (kBonacciDenomPoly k).coeff 0 = 1 := by
  rw [kBonacciDenomPoly_def, coeff_sub, AddMonoidAlgebra.coeff_one_zero, finsetSum_coeff]
  suffices ∑ j ∈ Finset.Icc 1 k, ((X : ℤ[X]) ^ j).coeff 0 = 0 by rw [this, sub_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [coeff_X_pow]
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)

/-- For every `k : ℕ`, `PaperLib.Polynomial.kBonacciDenomPoly k` is nonzero. -/
theorem kBonacciDenomPoly_ne_zero (k : ℕ) : kBonacciDenomPoly k ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : ℤ[X] ↦ P.coeff 0) h
  simp at h0

/-- Evaluation of `PaperLib.Polynomial.kBonacciDenomPoly k` in any commutative ring `R`. -/
theorem aeval_kBonacciDenomPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    aeval x (kBonacciDenomPoly k) = 1 - ∑ j ∈ Finset.Icc 1 k, x ^ j := by
  rw [kBonacciDenomPoly_def]
  simp [map_sub, map_sum]

/-- Over `ℝ`, evaluating `PaperLib.Polynomial.kBonacciDenomPoly k` at `y` gives
`1 - Real.geomSum k y`. -/
theorem aeval_real_kBonacciDenomPoly (k : ℕ) (y : ℝ) :
    aeval y (kBonacciDenomPoly k) = 1 - Real.geomSum k y := by
  rw [aeval_kBonacciDenomPoly, Real.geomSum_def]

/-- For `1 ≤ k`, `Real.geomSumRoot k` is a real root of
`PaperLib.Polynomial.kBonacciDenomPoly k`. -/
theorem aeval_geomSumRoot_kBonacciDenomPoly {k : ℕ} (hk : 1 ≤ k) :
    aeval (Real.geomSumRoot k) (kBonacciDenomPoly k) = 0 := by
  rw [aeval_real_kBonacciDenomPoly, Real.geomSum_geomSumRoot hk, sub_self]

/-- For `1 ≤ k`, `(Real.geomSumRoot k : ℂ)` is a complex root of
`PaperLib.Polynomial.kBonacciDenomPoly k`. -/
theorem aeval_complex_geomSumRoot_kBonacciDenomPoly {k : ℕ} (hk : 1 ≤ k) :
    aeval (Real.geomSumRoot k : ℂ) (kBonacciDenomPoly k) = 0 := by
  rw [aeval_kBonacciDenomPoly]
  exact_mod_cast (aeval_kBonacciDenomPoly k (Real.geomSumRoot k) ▸
    aeval_geomSumRoot_kBonacciDenomPoly hk)

/-- **Strict minimum-modulus property of `Real.geomSumRoot k`.**
For `1 ≤ k`, every complex root `z ≠ (Real.geomSumRoot k : ℂ)` of `kBonacciDenomPoly k` satisfies
`Real.geomSumRoot k < ‖z‖`. -/
theorem geomSumRoot_lt_norm_of_aeval_kBonacciDenomPoly_eq_zero {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : aeval z (kBonacciDenomPoly k) = 0) (hne : z ≠ (Real.geomSumRoot k : ℂ)) :
    Real.geomSumRoot k < ‖z‖ := by
  have hsum : ∑ j ∈ Finset.Icc 1 k, z ^ j = 1 := by
    rw [aeval_kBonacciDenomPoly, sub_eq_zero] at hz
    exact hz.symm
  have hgeom : 1 ≤ Real.geomSum k ‖z‖ := by
    rw [Real.geomSum_def]
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖∑ j ∈ Finset.Icc 1 k, z ^ j‖ := by rw [hsum]
      _ ≤ ∑ j ∈ Finset.Icc 1 k, ‖z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 k, ‖z‖ ^ j := by
        refine Finset.sum_congr rfl fun j _ ↦ norm_pow z j
  have hle : Real.geomSumRoot k ≤ ‖z‖ :=
    (Real.one_le_geomSum_iff hk (norm_nonneg z)).mp hgeom
  by_contra hnot_lt
  have hnorm_eq : ‖z‖ = Real.geomSumRoot k := le_antisymm (not_lt.mp hnot_lt) hle
  have hdiff_zero : ∑ j ∈ Finset.Icc 1 k, (‖z ^ j‖ - (z ^ j).re) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hnorm_sum : ∑ j ∈ Finset.Icc 1 k, ‖z ^ j‖ = 1 := by
      calc
        ∑ j ∈ Finset.Icc 1 k, ‖z ^ j‖ = ∑ j ∈ Finset.Icc 1 k, ‖z‖ ^ j :=
          Finset.sum_congr rfl fun j _ ↦ norm_pow z j
        _ = Real.geomSum k (Real.geomSumRoot k) := by rw [hnorm_eq, ← Real.geomSum_def]
        _ = 1 := Real.geomSum_geomSumRoot hk
    have hre_sum : ∑ j ∈ Finset.Icc 1 k, (z ^ j).re = 1 := by
      rw [← Complex.re_sum, hsum, Complex.one_re]
    rw [hnorm_sum, hre_sum, sub_self]
  have hterm_nonneg : ∀ j ∈ Finset.Icc 1 k, 0 ≤ ‖z ^ j‖ - (z ^ j).re := fun j _ ↦
    sub_nonneg.mpr (Complex.re_le_norm (z ^ j))
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero
  have h1_zero := hall_zero 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  rw [pow_one] at h1_zero
  have hre_eq : z.re = ‖z‖ := (sub_eq_zero.mp h1_zero).symm
  have him_sq : z.im * z.im = 0 := by
    have hsq := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, ← hre_eq] at hsq
    linarith
  have him_zero : z.im = 0 := mul_self_eq_zero.mp him_sq
  apply hne
  apply Complex.ext
  · rw [Complex.ofReal_re, hre_eq, hnorm_eq]
  · rw [Complex.ofReal_im, him_zero]

/-- For `1 ≤ k`, every complex root `z` of `kBonacciDenomPoly k` satisfies
`Real.geomSumRoot k ≤ ‖z‖`. -/
theorem geomSumRoot_le_norm_of_aeval_kBonacciDenomPoly_eq_zero {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : aeval z (kBonacciDenomPoly k) = 0) :
    Real.geomSumRoot k ≤ ‖z‖ := by
  by_cases h : z = (Real.geomSumRoot k : ℂ)
  · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.geomSumRoot_pos hk)]
  · exact (geomSumRoot_lt_norm_of_aeval_kBonacciDenomPoly_eq_zero hk hz h).le

/-- For `1 ≤ k`, `(Real.geomSumRoot k)⁻¹` is a real root of
`PaperLib.Polynomial.kBonacciPoly k`. -/
theorem aeval_inv_geomSumRoot_kBonacciPoly {k : ℕ} (hk : 1 ≤ k) :
    aeval (Real.geomSumRoot k)⁻¹ (kBonacciPoly k) = 0 := by
  rw [aeval_kBonacciPoly, Real.inv_geomSumRoot_pow_eq_sum hk, sub_self]

private lemma sum_Icc_sub_eq_sum_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.Icc 1 k, f (k - m) = ∑ j ∈ Finset.range k, f j := by
  refine Finset.sum_nbij' (fun m ↦ k - m) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro m hm
    obtain ⟨_, hmk⟩ := Finset.mem_Icc.mp hm
    omega
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    omega
  · intro _ _
    rfl

private lemma eval_map_kBonacciPoly_complex (k : ℕ) (w : ℂ) :
    ((kBonacciPoly k).map (Int.castRingHom ℂ)).eval w = aeval w (kBonacciPoly k) := by
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

private lemma eval_map_kBonacciPoly_eq_mul_denomPoly {k : ℕ} {w : ℂ} (hw : w ≠ 0) :
    ((kBonacciPoly k).map (Int.castRingHom ℂ)).eval w =
      w ^ k * aeval w⁻¹ (kBonacciDenomPoly k) := by
  rw [eval_map_kBonacciPoly_complex, aeval_kBonacciPoly, aeval_kBonacciDenomPoly,
    mul_sub, mul_one, Finset.mul_sum]
  congr 1
  rw [← sum_Icc_sub_eq_sum_range k (fun j ↦ w ^ j)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  have hsplit : w ^ k = w ^ (k - m) * w ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmk]
  rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hw), mul_one]

private lemma X_mul_derivative_X_pow_complex (j : ℕ) :
    (X : ℂ[X]) * derivative ((X : ℂ[X]) ^ j) = C (j : ℂ) * X ^ j := by
  cases j with
  | zero => simp
  | succ m =>
    rw [derivative_X_pow, Nat.add_sub_cancel]
    push_cast
    ring

private lemma eval_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, ih]

/-- **Unique simple dominant complex root of `kBonacciPoly k`.**
For every `k ≥ 2`, `(Real.geomSumRoot k)⁻¹` is the unique simple dominant complex root of
`(kBonacciPoly k).map (Int.castRingHom ℂ)`. -/
theorem isUniqueSimpleDominantRoot_kBonacciPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kBonacciPoly k).map (Int.castRingHom ℂ)).IsUniqueSimpleDominantRoot
      ((Real.geomSumRoot k)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv]
  have hk1 : 1 ≤ k := by omega
  set P : ℂ[X] := (kBonacciPoly k).map (Int.castRingHom ℂ)
  set α : ℝ := (Real.geomSumRoot k)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hk1)
  have hP_monic : P.Monic := (monic_kBonacciPoly k).map (Int.castRingHom ℂ)
  have hP0 : P ≠ 0 := hP_monic.ne_zero
  have hP_eval_zero : P.eval 0 = -1 := by
    rw [eval_map_kBonacciPoly_complex, aeval_kBonacciPoly, zero_pow (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    rw [Finset.sum_range_succ', pow_zero]
    have hrest : ∑ i ∈ Finset.range m, (0 : ℂ) ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ zero_pow (Nat.succ_ne_zero i)
    rw [hrest, zero_add, zero_sub]
  have hα_root : P.IsRoot (α : ℂ) := by
    rw [IsRoot.def, eval_map_kBonacciPoly_complex, aeval_kBonacciPoly]
    exact_mod_cast (aeval_kBonacciPoly k α ▸ aeval_inv_geomSumRoot_kBonacciPoly hk1)
  have hderiv_id : X * P.derivative - C (k : ℂ) * P =
      ∑ j ∈ Finset.range k, (C (k : ℂ) - C (j : ℂ)) * X ^ j := by
    have hP_exp : P = X ^ k - ∑ j ∈ Finset.range k, X ^ j := by
      dsimp only [P]
      rw [kBonacciPoly_def]
      simp [_root_.Polynomial.map_sub, _root_.Polynomial.map_sum]
    rw [hP_exp, derivative_sub, derivative_sum, mul_sub, Finset.mul_sum,
      X_mul_derivative_X_pow_complex]
    have hsum_deriv : ∑ i ∈ Finset.range k, (X : ℂ[X]) * derivative (X ^ i) =
        ∑ i ∈ Finset.range k, C (i : ℂ) * X ^ i :=
      Finset.sum_congr rfl fun i _ ↦ X_mul_derivative_X_pow_complex i
    rw [hsum_deriv, mul_sub, Finset.mul_sum]
    have hsub_sum : ∑ j ∈ Finset.range k, (C (k : ℂ) - C (j : ℂ)) * X ^ j =
        ∑ j ∈ Finset.range k, C (k : ℂ) * X ^ j -
          ∑ j ∈ Finset.range k, C (j : ℂ) * X ^ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ sub_mul _ _ _
    rw [hsub_sum]
    ring
  have hderiv_ne : P.derivative.eval (α : ℂ) ≠ 0 := by
    intro h0
    have heval := congrArg (eval (α : ℂ)) hderiv_id
    rw [eval_sub, eval_mul, eval_X, eval_mul, eval_C, h0, hα_root.eq_zero, mul_zero, mul_zero,
      sub_self, eval_finset_sum_complex] at heval
    have heval' : ∑ j ∈ Finset.range k, ((k : ℂ) - (j : ℂ)) * (α : ℂ) ^ j = 0 := by
      rw [heval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [eval_mul, eval_sub, eval_pow, eval_X]
    have hreal_sum_pos : 0 < ∑ j ∈ Finset.range k, ((k : ℝ) - (j : ℝ)) * α ^ j := by
      refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
      have hjk : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
      exact mul_pos (sub_pos.mpr hjk) (pow_pos hα_pos j)
    have hcast : (∑ j ∈ Finset.range k, ((k : ℂ) - (j : ℂ)) * (α : ℂ) ^ j) =
        ((∑ j ∈ Finset.range k, ((k : ℝ) - (j : ℝ)) * α ^ j : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast] at heval'
    exact hreal_sum_pos.ne' (Complex.ofReal_eq_zero.mp heval')
  have hmult : P.rootMultiplicity (α : ℂ) = 1 := by
    have hpos : 0 < P.rootMultiplicity (α : ℂ) := (rootMultiplicity_pos hP0).mpr hα_root
    by_contra hne1
    have h2 : 2 ≤ P.rootMultiplicity (α : ℂ) := by omega
    obtain ⟨Q, hQ⟩ :=
      dvd_trans (pow_dvd_pow (X - C (α : ℂ)) h2) (pow_rootMultiplicity_dvd P (α : ℂ))
    have hP_fac : P = (X - C (α : ℂ)) * ((X - C (α : ℂ)) * Q) := by
      rw [hQ]; ring
    have hd : P.derivative.eval (α : ℂ) = 0 := by
      rw [hP_fac, derivative_mul]
      simp
    exact hderiv_ne hd
  rw [isUniqueSimpleDominantRoot_iff]
  refine ⟨hP0, hmult, fun w hw hne ↦ ?_⟩
  have hw_eval : P.eval w = 0 := by
    rw [mem_rootSet_of_ne hP0, aeval_def, eval₂_eq_eval_map] at hw
    change (P.map (RingHom.id ℂ)).eval w = 0 at hw
    rwa [_root_.Polynomial.map_id] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [hP_eval_zero] at hw_eval
    norm_num at hw_eval
  have hdenom_zero : aeval w⁻¹ (kBonacciDenomPoly k) = 0 := by
    have hmul := hw_eval
    rw [eval_map_kBonacciPoly_eq_mul_denomPoly hw0] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hw0)
  have hwinv_ne : w⁻¹ ≠ (Real.geomSumRoot k : ℂ) := by
    intro heq
    apply hne
    calc
      w = (w⁻¹)⁻¹ := (inv_inv w).symm
      _ = (Real.geomSumRoot k : ℂ)⁻¹ := by rw [heq]
      _ = (α : ℂ) := by dsimp only [α]; rw [Complex.ofReal_inv]
  have hlt_inv : Real.geomSumRoot k < ‖w‖⁻¹ := by
    rw [← norm_inv]
    exact geomSumRoot_lt_norm_of_aeval_kBonacciDenomPoly_eq_zero hk1 hdenom_zero hwinv_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hlt : ‖w‖ < α := (lt_inv_comm₀ hw_pos (Real.geomSumRoot_pos hk1)).mpr hlt_inv
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos]

/-- **Unique simple dominant real root of `kBonacciPoly k`.**
For every `k ≥ 2`, `(Real.geomSumRoot k)⁻¹` is the unique simple dominant real root of
`(kBonacciPoly k).map (Int.castRingHom ℚ)`. -/
theorem hasUniqueSimpleDominantRealRoot_kBonacciPoly {k : ℕ} (hk : 2 ≤ k) :
    ((kBonacciPoly k).map (Int.castRingHom ℚ)).HasUniqueSimpleDominantRealRoot
      (Real.geomSumRoot k)⁻¹ := by
  rw [hasUniqueSimpleDominantRealRoot_iff, Complex.ofReal_inv, _root_.Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
  exact isUniqueSimpleDominantRoot_kBonacciPoly hk

end PaperLib.Polynomial

/-! ### 2. The order-$k$ $k$-bonacci linear recurrence and rational generating function -/

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

/-- The order-`k` homogeneous $k$-generalized Fibonacci linear recurrence
`u (n + k) = ∑ i : Fin k, u (n + i)` over a commutative semiring `R`. -/
def kBonacciRec (R : Type*) [CommSemiring R] (k : ℕ) : _root_.LinearRecurrence R :=
  ⟨k, fun _ ↦ 1⟩

/-- Definitional expansion of `PaperLib.LinearRecurrence.kBonacciRec`. -/
theorem kBonacciRec_def (R : Type*) [CommSemiring R] (k : ℕ) :
    kBonacciRec R k = ⟨k, fun _ ↦ 1⟩ := by
  rfl

/-- The order of `PaperLib.LinearRecurrence.kBonacciRec R k` is `k`. -/
@[simp, grind =]
theorem kBonacciRec_order (R : Type*) [CommSemiring R] (k : ℕ) :
    (kBonacciRec R k).order = k := by
  rfl

/-- Every recurrence coefficient of `PaperLib.LinearRecurrence.kBonacciRec R k` equals `1`. -/
@[simp, grind =]
theorem kBonacciRec_coeffs (R : Type*) [CommSemiring R] (k : ℕ)
    (i : Fin (kBonacciRec R k).order) :
    (kBonacciRec R k).coeffs i = 1 := by
  rfl

/-- A sequence `u : ℕ → R` solves `kBonacciRec R k` if and only if
`u (n + k) = ∑ i : Fin k, u (n + i)` for all `n : ℕ`. -/
theorem isSolution_kBonacciRec_iff {R : Type*} [CommSemiring R] {k : ℕ} (u : ℕ → R) :
    (kBonacciRec R k).IsSolution u ↔ ∀ n : ℕ, u (n + k) = ∑ i : Fin k, u (n + i) := by
  rw [kBonacciRec_def]
  refine forall_congr' fun n ↦ ?_
  change u (n + k) = ∑ i : Fin k, 1 * u (n + i) ↔ u (n + k) = ∑ i : Fin k, u (n + i)
  simp

/-- The characteristic polynomial of `kBonacciRec R k` is
`(PaperLib.Polynomial.kBonacciPoly k).map (Int.castRingHom R)`. -/
theorem charPoly_kBonacciRec (R : Type*) [CommRing R] (k : ℕ) :
    (kBonacciRec R k).charPoly = (Polynomial.kBonacciPoly k).map (Int.castRingHom R) := by
  rw [charPoly, kBonacciRec_def, Polynomial.kBonacciPoly_def]
  simp only [_root_.Polynomial.map_sub, _root_.Polynomial.map_pow, _root_.Polynomial.map_X,
    _root_.Polynomial.map_sum, ← C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (X : R[X]) ^ j) k]

/-- The denominator polynomial of `kBonacciRec R k` is
`(PaperLib.Polynomial.kBonacciDenomPoly k).map (Int.castRingHom R)`. -/
theorem denomPoly_kBonacciRec (R : Type*) [CommRing R] (k : ℕ) :
    (kBonacciRec R k).denomPoly = (Polynomial.kBonacciDenomPoly k).map (Int.castRingHom R) := by
  rw [denomPoly_def, kBonacciRec_def, Polynomial.kBonacciDenomPoly_def]
  simp only [_root_.Polynomial.map_sub, _root_.Polynomial.map_one, _root_.Polynomial.map_sum,
    _root_.Polynomial.map_pow, _root_.Polynomial.map_X, ← C_mul_X_pow_eq_monomial, map_one,
    one_mul]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (X : R[X]) ^ (k - m)) k]
  refine Finset.sum_nbij' (fun m ↦ k - m) (fun j ↦ k - j) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro m hm
    have hmk : m < k := Finset.mem_range.mp hm
    omega
  · intro j hj
    obtain ⟨_, hjk⟩ := Finset.mem_Icc.mp hj
    omega
  · intro _ _
    rfl

/-- For `1 ≤ k`, the cast $k$-generalized Fibonacci sequence `n ↦ (PaperLib.Nat.kBonacci k n : R)`
solves `kBonacciRec R k` over any commutative semiring `R`. -/
theorem kBonacci_isSolution_kBonacciRec (R : Type*) [CommSemiring R] {k : ℕ} (hk : 1 ≤ k) :
    (kBonacciRec R k).IsSolution (fun n ↦ (PaperLib.Nat.kBonacci k n : R)) := by
  rw [isSolution_kBonacciRec_iff]
  intro n
  have hnat := PaperLib.Nat.kBonacci_add_eq_sum hk n
  rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ PaperLib.Nat.kBonacci k (n + i)) k] at hnat
  have hcast := congrArg (Nat.cast (R := R)) hnat
  rwa [Nat.cast_sum] at hcast

end PaperLib.LinearRecurrence

namespace PaperLib.PowerSeries

open scoped _root_.PowerSeries

/-- **Generating function of the $k$-generalized Fibonacci sequence.**
Over any commutative ring `R` and for any `1 ≤ k`, multiplying the formal power series
`∑ n, F_n^{(k)} X^n` by `1 - ∑ j ∈ Icc 1 k, X^j` yields `X ^ (k - 1)`. -/
theorem coe_kBonacciDenomPoly_mul_mk_kBonacci (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (((Polynomial.kBonacciDenomPoly k).map (Int.castRingHom R) : R[X]) : R⟦X⟧) *
      _root_.PowerSeries.mk (fun n ↦ (PaperLib.Nat.kBonacci k n : R)) =
    _root_.PowerSeries.X ^ (k - 1) := by
  set E : _root_.LinearRecurrence R := LinearRecurrence.kBonacciRec R k
  set u : ℕ → R := fun n ↦ (PaperLib.Nat.kBonacci k n : R)
  have hdenom : ((Polynomial.kBonacciDenomPoly k).map (Int.castRingHom R) : R[X]) = E.denomPoly :=
    (LinearRecurrence.denomPoly_kBonacciRec R k).symm
  rw [hdenom]
  have hu : E.IsSolution u := LinearRecurrence.kBonacci_isSolution_kBonacciRec R hk
  ext m
  by_cases hmk : m < k
  · rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_X_pow]
    split_ifs with heq
    · subst heq
      rw [Finset.sum_eq_single (0, k - 1)]
      · rw [_root_.Polynomial.coeff_coe, E.denomPoly_coeff_zero, _root_.PowerSeries.coeff_mk]
        simp [u, PaperLib.Nat.kBonacci_sub_one hk]
      · intro p hp hne
        have hp_sum : p.1 + p.2 = k - 1 := Finset.mem_antidiagonal.mp hp
        have hp2_lt : p.2 < k - 1 := by
          by_contra hge
          have hp2_eq : p.2 = k - 1 := by omega
          have hp1_eq : p.1 = 0 := by omega
          exact hne (Prod.ext hp1_eq hp2_eq)
        rw [_root_.PowerSeries.coeff_mk]
        simp [u, PaperLib.Nat.kBonacci_eq_zero_of_lt hp2_lt]
      · intro hnot
        exact False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.zero_add (k - 1))))
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      have hp2_lt : p.2 < k - 1 := by omega
      rw [_root_.PowerSeries.coeff_mk]
      simp [u, PaperLib.Nat.kBonacci_eq_zero_of_lt hp2_lt]
  · have _hle : k ≤ m := not_lt.mp hmk
    have hm_eq : m = (m - k) + E.order := by
      change m = (m - k) + k
      omega
    rw [hm_eq, E.coeff_coe_denomPoly_mul_mk_add_order u (m - k), sub_eq_zero.mpr (hu (m - k)),
      _root_.PowerSeries.coeff_X_pow]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by change (m - k) + k ≠ k - 1; omega)).symm

end PaperLib.PowerSeries

/-! ### 3. Dominant root and consecutive-term ratio asymptotics -/

namespace PaperLib.LinearRecurrence

open _root_.LinearRecurrence

private lemma nonneg_of_kBonacciRec {k : ℕ} {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j) :
    ∀ n : ℕ, 0 ≤ u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnk : n < k
    · exact hnonneg n hnk
    · have hle : k ≤ n := not_lt.mp hnk
      have hn_eq : n = (n - k) + k := (Nat.sub_add_cancel hle).symm
      rw [hn_eq, (isSolution_kBonacciRec_iff u).mp hu (n - k)]
      exact Finset.sum_nonneg fun i _ ↦ ih (n - k + i) (by omega)

/-- **Eventual strict positivity for positive-initial-value $k$-bonacci solutions.**
If `1 ≤ k` and `u : ℕ → ℚ` solves `kBonacciRec ℚ k` with `u j ≥ 0` for all `j < k` and `u j₀ > 0`
for at least one `j₀ < k`, then `0 < u n` for every `n ≥ k`. -/
theorem pos_of_kBonacciRec {k : ℕ} (hk : 1 ≤ k) {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j)
    (hpos : ∃ j < k, 0 < u j) {n : ℕ} (hn : k ≤ n) :
    0 < u n := by
  have hall_nonneg := nonneg_of_kBonacciRec hu hnonneg
  obtain ⟨j₀, hj₀_lt, hj₀_pos⟩ := hpos
  let ij₀ : Fin k := ⟨j₀, hj₀_lt⟩
  have hshift : ∀ m : ℕ, 0 < u (m + k) := by
    intro m
    induction m with
    | zero =>
      rw [(isSolution_kBonacciRec_iff u).mp hu 0]
      have hle : u (0 + ij₀) ≤ ∑ i : Fin k, u (0 + i) :=
        Finset.single_le_sum (f := fun i : Fin k ↦ u (0 + i))
          (fun i _ ↦ hall_nonneg (0 + i)) (Finset.mem_univ ij₀)
      have hij₀ : 0 + (ij₀ : ℕ) = j₀ := zero_add j₀
      rw [hij₀] at hle
      exact hj₀_pos.trans_le hle
    | succ m ih =>
      rw [(isSolution_kBonacciRec_iff u).mp hu (m + 1)]
      let ilast : Fin k := ⟨k - 1, by omega⟩
      have hle : u ((m + 1) + ilast) ≤ ∑ i : Fin k, u ((m + 1) + i) :=
        Finset.single_le_sum (f := fun i : Fin k ↦ u ((m + 1) + i))
          (fun i _ ↦ hall_nonneg ((m + 1) + i)) (Finset.mem_univ ilast)
      have hidx : (m + 1) + (ilast : ℕ) = m + k := by
        dsimp only [ilast]
        omega
      rw [hidx] at hle
      exact ih.trans_le hle
  have hn_eq : n = (n - k) + k := (Nat.sub_add_cancel hn).symm
  rw [hn_eq]
  exact hshift (n - k)

private lemma exists_pos_mul_pow_le_of_kBonacciRec {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j)
    (hpos : ∃ j < k, 0 < u j) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, c * ((Real.geomSumRoot k)⁻¹) ^ m ≤ (u (k + m) : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  set α : ℝ := (Real.geomSumRoot k)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hk1)
  let f : ℕ → ℝ := fun i ↦ (u (k + i) : ℝ) / α ^ i
  let S : Finset ℝ := (Finset.range k).image f
  have hS_ne : S.Nonempty := ⟨f 0, Finset.mem_image_of_mem f (Finset.mem_range.mpr (by omega))⟩
  set c : ℝ := S.min' hS_ne
  have hc_pos : 0 < c := by
    rw [Finset.lt_min'_iff]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hui : 0 < u (k + i) := pos_of_kBonacciRec hk1 hu hnonneg hpos (Nat.le_add_right k i)
    exact div_pos (Rat.cast_pos.mpr hui) (pow_pos hα_pos i)
  refine ⟨c, hc_pos, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmk : m < k
    · have hmin : c ≤ f m :=
        Finset.min'_le S (f m) (Finset.mem_image_of_mem f (Finset.mem_range.mpr hmk))
      exact (le_div_iff₀ (pow_pos hα_pos m)).mp hmin
    · have hle : k ≤ m := not_lt.mp hmk
      have hrec : u ((k + (m - k)) + k) = ∑ i : Fin k, u ((k + (m - k)) + i) :=
        (isSolution_kBonacciRec_iff u).mp hu (k + (m - k))
      have hkm : (k + (m - k)) + k = k + m := by omega
      rw [hkm, Fin.sum_univ_eq_sum_range (fun i ↦ u ((k + (m - k)) + i)) k] at hrec
      have hrecR : (u (k + m) : ℝ) = ∑ i ∈ Finset.range k, (u (k + (m - k + i)) : ℝ) := by
        have hcast := congrArg (Rat.cast (K := ℝ)) hrec
        rw [Rat.cast_sum] at hcast
        rw [hcast]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.add_assoc]
      rw [hrecR]
      calc
        c * α ^ m = c * α ^ (m - k) * α ^ k := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        _ = c * α ^ (m - k) * ∑ i ∈ Finset.range k, α ^ i := by
          rw [Real.inv_geomSumRoot_pow_eq_sum hk1]
        _ = ∑ i ∈ Finset.range k, c * α ^ (m - k + i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add, mul_assoc]
        _ ≤ ∑ i ∈ Finset.range k, (u (k + (m - k + i)) : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          exact ih (m - k + i) (by omega)

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (nhds 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    simpa only [Finset.sum_cons, add_zero] using
      (hf a (Finset.mem_cons_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_eval_mul_pow_div_pow_zero (Q : ℂ[X]) {θ : ℂ} {α : ℝ}
    (hα : 0 < α) (hθ : ‖θ‖ < α) :
    Tendsto (fun n : ℕ ↦ ‖Q.eval (n : ℂ) * θ ^ n‖ / α ^ n) atTop (nhds 0) := by
  have hr_nonneg : 0 ≤ ‖θ‖ / α := div_nonneg (norm_nonneg θ) hα.le
  have hr_lt : ‖θ‖ / α < 1 := (div_lt_one hα).mpr hθ
  have hupper : Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1),
        ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / α) ^ n))
      atTop (nhds 0) :=
    tendsto_sum_zero (Finset.range (Q.natDegree + 1)) fun j _ ↦ by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one j hr_nonneg hr_lt).const_mul ‖Q.coeff j‖
  refine squeeze_zero (fun n ↦ div_nonneg (norm_nonneg _) (pow_nonneg hα.le n)) (fun n ↦ ?_) hupper
  have hQ_le : ‖Q.eval (n : ℂ)‖ ≤
      ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j := by
    rw [eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc
    ‖Q.eval (n : ℂ) * θ ^ n‖ / α ^ n
        = ‖Q.eval (n : ℂ)‖ * (‖θ‖ / α) ^ n := by
          rw [norm_mul, norm_pow, div_pow, mul_div_assoc]
    _ ≤ (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * (n : ℝ) ^ j) * (‖θ‖ / α) ^ n :=
      mul_le_mul_of_nonneg_right hQ_le (pow_nonneg hr_nonneg n)
    _ = ∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖ * ((n : ℝ) ^ j * (‖θ‖ / α) ^ n) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

/-- **Dominant root theorem for positive-initial-value $k$-bonacci recurrences.**
For `k ≥ 2`, every rational solution `u : ℕ → ℚ` of `kBonacciRec ℚ k` with `u j ≥ 0` for all
`j < k` and `u j₀ > 0` for some `j₀ < k` has `(Real.geomSumRoot k)⁻¹` as its unique simple dominant
root. -/
theorem hasUniqueSimpleDominantRoot_of_kBonacciRec {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j)
    (hpos : ∃ j < k, 0 < u j) :
    HasUniqueSimpleDominantRoot u (Real.geomSumRoot k)⁻¹ := by
  classical
  have hk1 : 1 ≤ k := by omega
  set α : ℝ := (Real.geomSumRoot k)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hk1)
  have hcf : IsCFinite u := hu.isCFinite
  have hdvd_rat : minCharPoly u ∣ (kBonacciRec ℚ k).charPoly :=
    (minCharPoly_dvd_charPoly_iff (kBonacciRec ℚ k) u).mpr hu
  rw [charPoly_kBonacciRec ℚ k] at hdvd_rat
  set Qℂ : ℂ[X] := (minCharPoly u).map (algebraMap ℚ ℂ)
  set Pℂ : ℂ[X] := (Polynomial.kBonacciPoly k).map (Int.castRingHom ℂ)
  have hdvdℂ : Qℂ ∣ Pℂ := by
    obtain ⟨R, hR⟩ := hdvd_rat
    refine ⟨R.map (algebraMap ℚ ℂ), ?_⟩
    have hmap := congrArg (_root_.Polynomial.map (algebraMap ℚ ℂ)) hR
    rw [_root_.Polynomial.map_mul, _root_.Polynomial.map_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ
        from RingHom.ext_int _ _] at hmap
    exact hmap
  have hQℂ_monic : Qℂ.Monic := (monic_minCharPoly hcf).map (algebraMap ℚ ℂ)
  have hQℂ0 : Qℂ ≠ 0 := hQℂ_monic.ne_zero
  have hdomP : Pℂ.IsUniqueSimpleDominantRoot (α : ℂ) := by
    dsimp only [α, Pℂ]
    rw [Complex.ofReal_inv]
    exact Polynomial.isUniqueSimpleDominantRoot_kBonacciPoly hk
  have hQ_in_P : ∀ w : ℂ, Qℂ.IsRoot w → w ∈ Pℂ.rootSet ℂ := by
    intro w hw
    obtain ⟨Rℂ, hRℂ⟩ := hdvdℂ
    rw [mem_rootSet_of_ne hdomP.ne_zero, aeval_def, eval₂_eq_eval_map]
    change (Pℂ.map (RingHom.id ℂ)).eval w = 0
    rw [_root_.Polynomial.map_id, hRℂ, eval_mul, hw.eq_zero, zero_mul]
  have hα_root_Q : Qℂ.IsRoot (α : ℂ) := by
    by_contra hnot_root
    obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_pow_le_of_kBonacciRec hk hu hnonneg hpos
    set Eℂ : _root_.LinearRecurrence ℂ := (minRecurrence u).map (algebraMap ℚ ℂ)
    have hEℂ_char : Eℂ.charPoly = Qℂ := by
      rw [charPoly_map, charPoly_minRecurrence hcf]
    have hEℂ_sol : Eℂ.IsSolution ((algebraMap ℚ ℂ) ∘ u) :=
      (isSolution_minRecurrence hcf).map (algebraMap ℚ ℂ)
    obtain ⟨P, _, hPeq⟩ :=
      (isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero Eℂ
        (IsAlgClosed.splits Eℂ.charPoly)).mp hEℂ_sol
    set S : Finset ℂ := Eℂ.charPoly.roots.toFinset.erase 0
    have hS_lt : ∀ θ ∈ S, ‖θ‖ < α := by
      intro θ hθ
      have hθr : θ ∈ Qℂ.roots := by
        rw [← hEℂ_char]
        exact Multiset.mem_toFinset.mp (Finset.mem_erase.mp hθ).2
      have hθ_isRoot : Qℂ.IsRoot θ := (mem_roots hQℂ0).mp hθr
      have hne_α : θ ≠ (α : ℂ) := fun heq ↦ hnot_root (heq ▸ hθ_isRoot)
      have hlt := hdomP.norm_lt (hQ_in_P θ hθ_isRoot) hne_α
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα_pos] at hlt
    have hsum_tendsto : Tendsto
        (fun n : ℕ ↦ ∑ θ ∈ S, ‖(P θ).eval (n : ℂ) * θ ^ n‖ / α ^ n) atTop (nhds 0) :=
      tendsto_sum_zero S fun θ hθ ↦
        tendsto_eval_mul_pow_div_pow_zero (P θ) hα_pos (hS_lt θ hθ)
    have hthresh_pos : 0 < c / α ^ k := div_pos hc_pos (pow_pos hα_pos k)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsum_tendsto.eventually (gt_mem_nhds hthresh_pos))
    set m : ℕ := max N (Eℂ.charPoly.rootMultiplicity 0)
    have hm_N : N ≤ k + m := (le_max_left _ _).trans (Nat.le_add_left m k)
    have hm_mult : Eℂ.charPoly.rootMultiplicity 0 ≤ k + m :=
      (le_max_right _ _).trans (Nat.le_add_left m k)
    have hu_eq : (u (k + m) : ℂ) = ∑ θ ∈ S, (P θ).eval ((k + m : ℕ) : ℂ) * θ ^ (k + m) := by
      simpa [Function.comp_apply, S] using hPeq (k + m) hm_mult
    have hlo : c / α ^ k ≤ ‖(u (k + m) : ℂ)‖ / α ^ (k + m) := by
      have hu_nonneg : 0 ≤ (u (k + m) : ℝ) :=
        (mul_nonneg hc_pos.le (pow_nonneg hα_pos.le m)).trans (hc_le m)
      have hnorm_u : ‖(u (k + m) : ℂ)‖ = (u (k + m) : ℝ) := by
        rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_nonneg]
      rw [hnorm_u, pow_add]
      calc
        c / α ^ k = (c * α ^ m) / (α ^ k * α ^ m) := by
          field_simp [pow_ne_zero m hα_pos.ne']
        _ ≤ (u (k + m) : ℝ) / (α ^ k * α ^ m) :=
          div_le_div_of_nonneg_right (hc_le m) (by positivity)
    have hhi : ‖(u (k + m) : ℂ)‖ / α ^ (k + m) ≤
        ∑ θ ∈ S, ‖(P θ).eval ((k + m : ℕ) : ℂ) * θ ^ (k + m)‖ / α ^ (k + m) := by
      rw [hu_eq, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hα_pos.le (k + m))
    exact lt_irrefl (c / α ^ k) ((hlo.trans hhi).trans_lt (hN (k + m) hm_N))
  rw [hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff,
    isUniqueSimpleDominantRoot_iff]
  change Qℂ ≠ 0 ∧ Qℂ.rootMultiplicity (α : ℂ) = 1 ∧
    ∀ w ∈ Qℂ.rootSet ℂ, w ≠ (α : ℂ) → ‖w‖ < ‖(α : ℂ)‖
  refine ⟨hQℂ0, ?_, fun w hw hne ↦ ?_⟩
  · obtain ⟨Rℂ, hRℂ⟩ := hdvdℂ
    have hmult_P : Pℂ.rootMultiplicity (α : ℂ) = 1 := hdomP.rootMultiplicity_eq_one
    rw [hRℂ, rootMultiplicity_mul (hRℂ ▸ hdomP.ne_zero)] at hmult_P
    have hpos_Q : 0 < Qℂ.rootMultiplicity (α : ℂ) := (rootMultiplicity_pos hQℂ0).mpr hα_root_Q
    linarith
  · have hw_eval : Qℂ.eval w = 0 := by
      rw [mem_rootSet_of_ne hQℂ0, aeval_def, eval₂_eq_eval_map] at hw
      change (Qℂ.map (RingHom.id ℂ)).eval w = 0 at hw
      rwa [_root_.Polynomial.map_id] at hw
    exact hdomP.norm_lt (hQ_in_P w hw_eval) hne

/-- **Strict positivity of the dominant Binet coefficient.**
For `k ≥ 2`, every rational solution `u : ℕ → ℚ` of `kBonacciRec ℚ k` with `u j ≥ 0` for all
`j < k` and `u j₀ > 0` for some `j₀ < k` satisfies `0 < dominantCoeff u (Real.geomSumRoot k)⁻¹`. -/
theorem dominantCoeff_pos_of_kBonacciRec {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j)
    (hpos : ∃ j < k, 0 < u j) :
    0 < dominantCoeff u (Real.geomSumRoot k)⁻¹ := by
  have hk1 : 1 ≤ k := by omega
  set α : ℝ := (Real.geomSumRoot k)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hk1)
  have hdom : HasUniqueSimpleDominantRoot u α :=
    hasUniqueSimpleDominantRoot_of_kBonacciRec hk hu hnonneg hpos
  have hne : dominantCoeff u α ≠ 0 := dominantCoeff_ne_zero hdom hα_pos.ne'
  have hlim : Tendsto (fun n : ℕ ↦ (u n : ℝ) / α ^ n) atTop (nhds (dominantCoeff u α)) :=
    tendsto_div_pow_dominantCoeff hdom hα_pos.ne'
  have hge : 0 ≤ dominantCoeff u α := by
    refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
    have hun : 0 < u n := pos_of_kBonacciRec hk1 hu hnonneg hpos hn
    exact div_nonneg (Rat.cast_nonneg.mpr hun.le) (pow_nonneg hα_pos.le n)
  exact lt_of_le_of_ne hge hne.symm

/-- **Consecutive-term ratio convergence for $k$-bonacci recurrences.**
For `k ≥ 2`, every rational solution `u : ℕ → ℚ` of `kBonacciRec ℚ k` with `u j ≥ 0` for all
`j < k` and `u j₀ > 0` for some `j₀ < k` satisfies
`(u (n + 1) : ℝ) / (u n : ℝ) → (Real.geomSumRoot k)⁻¹` as `n → ∞`. -/
theorem tendsto_ratio_of_kBonacciRec {k : ℕ} (hk : 2 ≤ k) {u : ℕ → ℚ}
    (hu : (kBonacciRec ℚ k).IsSolution u) (hnonneg : ∀ j < k, 0 ≤ u j)
    (hpos : ∃ j < k, 0 < u j) :
    Tendsto (fun n : ℕ ↦ (u (n + 1) : ℝ) / (u n : ℝ)) atTop (nhds (Real.geomSumRoot k)⁻¹) := by
  have hk1 : 1 ≤ k := by omega
  set α : ℝ := (Real.geomSumRoot k)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (Real.geomSumRoot_pos hk1)
  have hdom : HasUniqueSimpleDominantRoot u α :=
    hasUniqueSimpleDominantRoot_of_kBonacciRec hk hu hnonneg hpos
  set A : ℝ := dominantCoeff u α
  have hA_ne : A ≠ 0 := dominantCoeff_ne_zero hdom hα_pos.ne'
  have hlim : Tendsto (fun n : ℕ ↦ (u n : ℝ) / α ^ n) atTop (nhds A) :=
    tendsto_div_pow_dominantCoeff hdom hα_pos.ne'
  have hnum : Tendsto (fun n : ℕ ↦ α * ((u (n + 1) : ℝ) / α ^ (n + 1))) atTop (nhds (α * A)) :=
    (hlim.comp (tendsto_add_atTop_nat 1)).const_mul α
  have hquot : Tendsto
      (fun n : ℕ ↦ (α * ((u (n + 1) : ℝ) / α ^ (n + 1))) / ((u n : ℝ) / α ^ n))
      atTop (nhds α) := by
    simpa only [Pi.div_def, mul_div_cancel_right₀ α hA_ne] using hnum.div hlim hA_ne
  refine hquot.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
  have hun : (u n : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (pos_of_kBonacciRec hk1 hu hnonneg hpos hn).ne'
  have hαn : α ^ n ≠ 0 := pow_ne_zero n hα_pos.ne'
  rw [pow_succ]
  field_simp [hun, hαn, hα_pos.ne']

/-- Non-tautology witness: the identically zero sequence `0 : ℕ → ℚ` solves `kBonacciRec ℚ k`
with `u j ≥ 0` for all `j < k` (violating `∃ j < k, 0 < u j`), and does not admit
`(Real.geomSumRoot k)⁻¹` as a unique simple dominant root. -/
theorem not_hasUniqueSimpleDominantRoot_zero (k : ℕ) :
    ¬ HasUniqueSimpleDominantRoot (0 : ℕ → ℚ) (Real.geomSumRoot k)⁻¹ := by
  intro h
  have h1_mem : (1 : ℚ[X]) ∈ annihilatorIdeal (0 : ℕ → ℚ) := by
    rw [annihilatorIdeal_zero]
    exact Submodule.mem_top
  obtain ⟨R, hR⟩ := minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr h1_mem
  have hdom : ((minCharPoly (0 : ℕ → ℚ)).map (algebraMap ℚ ℂ)).IsUniqueSimpleDominantRoot
      (((Real.geomSumRoot k)⁻¹ : ℝ) : ℂ) :=
    ((hasUniqueSimpleDominantRoot_iff _ _).mp h).isUniqueSimpleDominantRoot
  have hroot := hdom.isRoot.eq_zero
  have hmap := congrArg (fun P : ℚ[X] ↦ (P.map (algebraMap ℚ ℂ)).eval
    (((Real.geomSumRoot k)⁻¹ : ℝ) : ℂ)) hR
  rw [_root_.Polynomial.map_one, eval_one, _root_.Polynomial.map_mul, eval_mul, hroot,
    zero_mul] at hmap
  exact one_ne_zero hmap

/-- For `k ≥ 2`, the cast $k$-generalized Fibonacci sequence `n ↦ (PaperLib.Nat.kBonacci k n : ℚ)`
has `(Real.geomSumRoot k)⁻¹` as its unique simple dominant root. -/
theorem hasUniqueSimpleDominantRoot_kBonacci {k : ℕ} (hk : 2 ≤ k) :
    HasUniqueSimpleDominantRoot (fun n : ℕ ↦ (PaperLib.Nat.kBonacci k n : ℚ))
      (Real.geomSumRoot k)⁻¹ := by
  refine hasUniqueSimpleDominantRoot_of_kBonacciRec hk
    (kBonacci_isSolution_kBonacciRec ℚ (by omega))
    (fun _ _ ↦ Nat.cast_nonneg _)
    ⟨k - 1, by omega, ?_⟩
  rw [PaperLib.Nat.kBonacci_sub_one (by omega), Nat.cast_one]
  exact zero_lt_one

/-- For `k ≥ 2`, the dominant coefficient of `n ↦ (PaperLib.Nat.kBonacci k n : ℚ)` at
`(Real.geomSumRoot k)⁻¹` is strictly positive. -/
theorem dominantCoeff_pos_kBonacci {k : ℕ} (hk : 2 ≤ k) :
    0 < dominantCoeff (fun n : ℕ ↦ (PaperLib.Nat.kBonacci k n : ℚ)) (Real.geomSumRoot k)⁻¹ := by
  refine dominantCoeff_pos_of_kBonacciRec hk
    (kBonacci_isSolution_kBonacciRec ℚ (by omega))
    (fun _ _ ↦ Nat.cast_nonneg _)
    ⟨k - 1, by omega, ?_⟩
  rw [PaperLib.Nat.kBonacci_sub_one (by omega), Nat.cast_one]
  exact zero_lt_one

end PaperLib.LinearRecurrence

namespace PaperLib.Real

/-- **Asymptotic consecutive-term ratio of the $k$-generalized Fibonacci sequence.**
For every `k ≥ 2`, `(PaperLib.Nat.kBonacci k (n + 1) : ℝ) / (PaperLib.Nat.kBonacci k n : ℝ)`
converges to `(Real.geomSumRoot k)⁻¹` as `n → ∞`. -/
theorem tendsto_kBonacci_ratio {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (PaperLib.Nat.kBonacci k (n + 1) : ℝ) / (PaperLib.Nat.kBonacci k n : ℝ))
      atTop (nhds (_root_.Real.geomSumRoot k)⁻¹) := by
  have hrat := LinearRecurrence.tendsto_ratio_of_kBonacciRec hk
    (LinearRecurrence.kBonacci_isSolution_kBonacciRec ℚ (by omega))
    (fun _ _ ↦ Nat.cast_nonneg _)
    ⟨k - 1, by omega, by
      rw [PaperLib.Nat.kBonacci_sub_one (by omega), Nat.cast_one]; exact zero_lt_one⟩
  simpa only [Rat.cast_natCast] using hrat

end PaperLib.Real
