module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Type-I and Type-II Multiple Orthogonal Polynomials on Real Sets

This module develops the general real-analytic and linear-algebraic theory of Type-I and Type-II
multiple orthogonal polynomials on an arbitrary subset $s \subseteq \mathbb{R}$ with respect to an
$r$-tuple of real weight functions $w = (w_0, \dots, w_{r-1})$ and a multi-index
$\vec{n} = (n_0, \dots, n_{r-1}) \in \mathbb{N}^r$ of total weight
$|\vec{n}| = \sum_{j=0}^{r-1} n_j$ (following Ismail, *Classical and Quantum Orthogonal Polynomials
in One Variable*, Chapter 23, and Nikishin--Sorokin, *Rational Approximations and Orthogonality*).

## Main declarations

* `Polynomial.multiIndexNorm`, `Polynomial.typeILinearForm`, `Polynomial.HasTypeIDegreeBound`:
  the multi-index length $|\vec{n}| = \sum_j n_j$, the Type-I linear form
  $Q_{\vec{n}}(x) = \sum_j A_j(x) w_j(x)$, and the subtraction-safe Type-I degree bound
  $\deg A_j + 1 \le n_j$ for $A_j \neq 0$ (forcing $A_j = 0$ whenever $n_j = 0$).
* `Polynomial.IsTypeIMultipleOrthogonalOn`, `Polynomial.IsNormalTypeIOn`:
  Type-I multiple orthogonality against monomials $x^k$ for $k + 1 < |\vec{n}|$, and normalized
  Type-I systems whose top moment $k = |\vec{n}| - 1$ equals $1$.
* `Polynomial.IsTypeIIMultipleOrthogonalOn`, `Polynomial.IsMonicTypeIIOn`:
  Type-II multiple orthogonality of a single nonzero polynomial $P$ of degree at most $|\vec{n}|$
  (respectively monic of exact degree $|\vec{n}|$) against $x^k w_j(x)$ for all $0 \le k < n_j$.
* `Polynomial.IsTypeIIMultipleOrthogonalOn.biorthogonal_of_le`,
  `Polynomial.IsTypeIIMultipleOrthogonalOn.biorthogonal_of_multiIndexNorm_lt`:
  Type-I / Type-II biorthogonality relations.
* `Polynomial.IsMonicOrthogonalOn.isMonicTypeIIOn`,
  `Polynomial.IsMonicOrthogonalOn.isNormalTypeIOn`:
  rank-one ($r = 1$) bridge recovering classical monic orthogonal polynomials.
* `Polynomial.existsUnique_isMonicTypeIIOn_iff`,
  `Polynomial.existsUnique_isNormalTypeIOn_iff`,
  `Polynomial.existsUnique_isNormalTypeIOn_iff_existsUnique_isMonicTypeIIOn`:
  exact finite-dimensional linear-algebraic characterizations of Type-II and Type-I normality and
  their transpose duality under finite moments.
* `Polynomial.isMonicTypeIIOn_Ioo_zero_one_one_sq`,
  `Polynomial.isNormalTypeIOn_Ioo_zero_one_one_sq`,
  `Polynomial.not_existsUnique_isMonicTypeIIOn_Ioo_zero_one_repeated`,
  `Polynomial.not_isNormalTypeIOn_Ioo_zero_one_repeated`:
  explicit rank-two ($r = 2$) normal witnesses on $(0, 1)$ for weights $(1, x^2)$ and
  non-normality sharpness counterexamples for repeated weights $(1, 1)$.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Multi-indices, Type-I linear forms, and degree bounds -/

/-- The total weight (or $\ell^1$ norm) $|\vec{n}| = \sum_{j=0}^{r-1} n_j$ of a multi-index
`n : Fin r → ℕ`. -/
def multiIndexNorm {r : ℕ} (n : Fin r → ℕ) : ℕ := ∑ j, n j

theorem multiIndexNorm_def {r : ℕ} (n : Fin r → ℕ) : multiIndexNorm n = ∑ j, n j := rfl

@[simp, grind =]
theorem multiIndexNorm_zero {r : ℕ} : multiIndexNorm (0 : Fin r → ℕ) = 0 := by
  simp [multiIndexNorm_def]

@[simp, grind =]
theorem multiIndexNorm_fin_zero (n : Fin 0 → ℕ) : multiIndexNorm n = 0 := by
  simp [multiIndexNorm_def]

@[simp, grind =]
theorem multiIndexNorm_fin_one (n : Fin 1 → ℕ) : multiIndexNorm n = n 0 := by
  simp [multiIndexNorm_def]

@[simp, grind =]
theorem multiIndexNorm_fin_two (n : Fin 2 → ℕ) : multiIndexNorm n = n 0 + n 1 := by
  simp [multiIndexNorm_def, Fin.sum_univ_two]

@[simp, grind =]
theorem multiIndexNorm_fin_three (n : Fin 3 → ℕ) : multiIndexNorm n = n 0 + n 1 + n 2 := by
  simp [multiIndexNorm_def, Fin.sum_univ_three]

/-- Every component `n j` is bounded above by `multiIndexNorm n`. -/
theorem le_multiIndexNorm {r : ℕ} (n : Fin r → ℕ) (j : Fin r) : n j ≤ multiIndexNorm n :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- `multiIndexNorm n = 0` if and only if every component `n j` vanishes. -/
theorem multiIndexNorm_eq_zero_iff {r : ℕ} {n : Fin r → ℕ} :
    multiIndexNorm n = 0 ↔ ∀ j, n j = 0 := by simp [multiIndexNorm_def]

/-- `multiIndexNorm` is monotone with respect to componentwise inequality of multi-indices. -/
theorem multiIndexNorm_mono {r : ℕ} {m n : Fin r → ℕ} (h : ∀ j, m j ≤ n j) :
    multiIndexNorm m ≤ multiIndexNorm n := Finset.sum_le_sum fun j _ ↦ h j

/-- The Type-I linear form $Q_{\vec{n}}(x) = \sum_{j=0}^{r-1} A_j(x) w_j(x)$ associated with a
weight vector `w : Fin r → ℝ → ℝ` and a polynomial tuple `A : Fin r → ℝ[X]`. -/
noncomputable def typeILinearForm {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) (x : ℝ) : ℝ :=
  ∑ j, (A j).eval x * w j x

theorem typeILinearForm_def {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) :
    typeILinearForm w A = fun x ↦ ∑ j, (A j).eval x * w j x := rfl

theorem typeILinearForm_apply {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) (x : ℝ) :
    typeILinearForm w A x = ∑ j, (A j).eval x * w j x := rfl

@[simp, grind =]
theorem typeILinearForm_zero {r : ℕ} (w : Fin r → ℝ → ℝ) (x : ℝ) :
    typeILinearForm w 0 x = 0 := by simp [typeILinearForm_apply]

@[simp, grind =]
theorem typeILinearForm_fin_zero (w : Fin 0 → ℝ → ℝ) (A : Fin 0 → ℝ[X]) (x : ℝ) :
    typeILinearForm w A x = 0 := by simp [typeILinearForm_apply]

@[simp, grind =]
theorem typeILinearForm_fin_one (w : Fin 1 → ℝ → ℝ) (A : Fin 1 → ℝ[X]) (x : ℝ) :
    typeILinearForm w A x = (A 0).eval x * w 0 x := by simp [typeILinearForm_apply]

@[simp, grind =]
theorem typeILinearForm_fin_two (w : Fin 2 → ℝ → ℝ) (A : Fin 2 → ℝ[X]) (x : ℝ) :
    typeILinearForm w A x = (A 0).eval x * w 0 x + (A 1).eval x * w 1 x := by
  simp [typeILinearForm_apply, Fin.sum_univ_two]

@[simp, grind =]
theorem typeILinearForm_add {r : ℕ} (w : Fin r → ℝ → ℝ) (A₁ A₂ : Fin r → ℝ[X]) (x : ℝ) :
    typeILinearForm w (A₁ + A₂) x = typeILinearForm w A₁ x + typeILinearForm w A₂ x := by
  simp only [typeILinearForm_apply, Pi.add_apply, eval_add, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem typeILinearForm_neg {r : ℕ} (w : Fin r → ℝ → ℝ) (A : Fin r → ℝ[X]) (x : ℝ) :
    typeILinearForm w (-A) x = -typeILinearForm w A x := by
  simp only [typeILinearForm_apply, Pi.neg_apply, eval_neg, neg_mul, Finset.sum_neg_distrib]

@[simp, grind =]
theorem typeILinearForm_sub {r : ℕ} (w : Fin r → ℝ → ℝ) (A₁ A₂ : Fin r → ℝ[X]) (x : ℝ) :
    typeILinearForm w (A₁ - A₂) x = typeILinearForm w A₁ x - typeILinearForm w A₂ x := by
  rw [sub_eq_add_neg, typeILinearForm_add, typeILinearForm_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem typeILinearForm_smul {r : ℕ} (w : Fin r → ℝ → ℝ) (c : ℝ) (A : Fin r → ℝ[X]) (x : ℝ) :
    typeILinearForm w (c • A) x = c * typeILinearForm w A x := by
  simp only [typeILinearForm_apply, Pi.smul_apply, smul_eq_C_mul, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- A polynomial vector `A : Fin r → ℝ[X]` satisfies the Type-I degree bound for the multi-index
`n : Fin r → ℕ` if every nonzero component `A j` has degree at most `n j - 1`, written without
truncated subtraction as `(A j).natDegree + 1 ≤ n j`. When `n j = 0`, this forces `A j = 0`. -/
def HasTypeIDegreeBound {r : ℕ} (n : Fin r → ℕ) (A : Fin r → ℝ[X]) : Prop :=
  ∀ j, A j ≠ 0 → (A j).natDegree + 1 ≤ n j

theorem hasTypeIDegreeBound_def {r : ℕ} (n : Fin r → ℕ) (A : Fin r → ℝ[X]) :
    HasTypeIDegreeBound n A = ∀ j, A j ≠ 0 → (A j).natDegree + 1 ≤ n j := rfl

@[simp]
theorem hasTypeIDegreeBound_zero {r : ℕ} (n : Fin r → ℕ) : HasTypeIDegreeBound n 0 :=
  fun _ h ↦ absurd rfl h

namespace HasTypeIDegreeBound

/-- When `n j = 0`, any polynomial tuple satisfying `HasTypeIDegreeBound n A` has `A j = 0`. -/
theorem eq_zero_of_n_eq_zero {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound n A) {j : Fin r} (hj : n j = 0) :
    A j = 0 := by
  by_contra hne
  have hle := hA j hne
  omega

/-- When `multiIndexNorm n = 0`, any `A` satisfying `HasTypeIDegreeBound n A` is identically `0`. -/
theorem eq_zero_of_multiIndexNorm_eq_zero {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound n A) (hn : multiIndexNorm n = 0) :
    A = 0 := by
  ext j : 1
  exact hA.eq_zero_of_n_eq_zero (multiIndexNorm_eq_zero_iff.mp hn j)

/-- Every component `A j` either vanishes or has degree strictly less than `n j`. -/
theorem eq_zero_or_natDegree_lt {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound n A) (j : Fin r) :
    A j = 0 ∨ (A j).natDegree < n j := by
  by_cases hj : A j = 0
  · exact Or.inl hj
  · exact Or.inr (Nat.lt_of_succ_le (hA j hj))

/-- Monotonicity of `HasTypeIDegreeBound` in the multi-index `n`. -/
theorem mono {r : ℕ} {m n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound m A) (hmn : ∀ j, m j ≤ n j) :
    HasTypeIDegreeBound n A :=
  fun j hj ↦ (hA j hj).trans (hmn j)

/-- Closure of `HasTypeIDegreeBound n` under componentwise addition. -/
theorem add {r : ℕ} {n : Fin r → ℕ} {A₁ A₂ : Fin r → ℝ[X]}
    (h₁ : HasTypeIDegreeBound n A₁) (h₂ : HasTypeIDegreeBound n A₂) :
    HasTypeIDegreeBound n (A₁ + A₂) := by
  intro j hj
  simp only [Pi.add_apply] at hj ⊢
  by_cases hA₁ : A₁ j = 0
  · rw [hA₁, zero_add] at hj ⊢
    exact h₂ j hj
  · by_cases hA₂ : A₂ j = 0
    · rw [hA₂, add_zero] at hj ⊢
      exact h₁ j hj
    · have hdeg := natDegree_add_le (A₁ j) (A₂ j)
      have hb₁ := h₁ j hA₁
      have hb₂ := h₂ j hA₂
      omega

/-- Closure of `HasTypeIDegreeBound n` under real scalar multiplication. -/
theorem smul {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound n A) (c : ℝ) :
    HasTypeIDegreeBound n (c • A) := by
  intro j hj
  simp only [Pi.smul_apply] at hj ⊢
  have hAj : A j ≠ 0 := right_ne_zero_of_smul hj
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (natDegree_smul_le c (A j)) (hA j hAj))

/-- Closure of `HasTypeIDegreeBound n` under negation. -/
theorem neg {r : ℕ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}
    (hA : HasTypeIDegreeBound n A) :
    HasTypeIDegreeBound n (-A) := by
  simpa using hA.smul (-1 : ℝ)

/-- Closure of `HasTypeIDegreeBound n` under subtraction. -/
theorem sub {r : ℕ} {n : Fin r → ℕ} {A₁ A₂ : Fin r → ℝ[X]}
    (h₁ : HasTypeIDegreeBound n A₁) (h₂ : HasTypeIDegreeBound n A₂) :
    HasTypeIDegreeBound n (A₁ - A₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add h₂.neg

end HasTypeIDegreeBound

/-! ### Private polynomial-expansion helpers -/

private lemma integrableOn_and_integral_eval_mul_eq_zero {s : Set ℝ} {f : ℝ → ℝ} {Q : ℝ[X]} {d : ℕ}
    (hQ : Q = 0 ∨ Q.natDegree < d)
    (hpow : ∀ k < d, MeasureTheory.IntegrableOn (fun x ↦ x ^ k * f x) s ∧
      ∫ x in s, x ^ k * f x = 0) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * f x) s ∧
      ∫ x in s, Q.eval x * f x = 0 := by
  rcases hQ with rfl | hdeg
  · simp
  · have hfun : (fun x ↦ Q.eval x * f x) =
        fun x ↦ ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k * (x ^ k * f x) := by
      ext x
      rw [Q.eval_eq_sum_range, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfun]
    have hint : ∀ k ∈ Finset.range (Q.natDegree + 1),
        MeasureTheory.IntegrableOn (fun x ↦ Q.coeff k * (x ^ k * f x)) s := by
      intro k hk
      have hkd : k < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdeg
      exact (hpow k hkd).1.const_mul (Q.coeff k)
    refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ hint]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkd : k < d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hdeg
    rw [MeasureTheory.integral_const_mul, (hpow k hkd).2, mul_zero]

/-! ### Type-I multiple orthogonality and normal Type-I systems -/

/-- A polynomial tuple `A : Fin r → ℝ[X]` is *Type-I multiple orthogonal* on `s : Set ℝ` with
respect to weights `w : Fin r → ℝ → ℝ` and multi-index `n : Fin r → ℕ` if `A` is not identically
zero, satisfies `HasTypeIDegreeBound n A`, and its linear form `typeILinearForm w A` is integrable
and orthogonal against every monomial `x ^ k` with `k + 1 < multiIndexNorm n`. -/
structure IsTypeIMultipleOrthogonalOn {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) (A : Fin r → ℝ[X]) : Prop where
  /-- At least one polynomial component `A j` is nonzero. -/
  exists_ne_zero : ∃ j, A j ≠ 0
  /-- Each component `A j` has degree strictly less than `n j` (or vanishes). -/
  degree_bound : HasTypeIDegreeBound n A
  /-- Vanishing and integrability of moments of order `0 ≤ k ≤ |n| - 2`. -/
  ortho : ∀ k, k + 1 < multiIndexNorm n →
    MeasureTheory.IntegrableOn (fun x ↦ x ^ k * typeILinearForm w A x) s ∧
      ∫ x in s, x ^ k * typeILinearForm w A x = 0

/-- A polynomial tuple `A : Fin r → ℝ[X]` is a *normal (normalized) Type-I vector* on `s : Set ℝ`
with respect to `w : Fin r → ℝ → ℝ` and `n : Fin r → ℕ` if `1 ≤ multiIndexNorm n`, `A` satisfies
`HasTypeIDegreeBound n A`, all moments of order `k + 1 < multiIndexNorm n` vanish, and the top
moment of order `multiIndexNorm n - 1` equals `1`. -/
structure IsNormalTypeIOn {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) (A : Fin r → ℝ[X]) : Prop where
  /-- The multi-index has positive total weight `1 ≤ |n|`. -/
  norm_pos : 1 ≤ multiIndexNorm n
  /-- Each component `A j` has degree strictly less than `n j` (or vanishes). -/
  degree_bound : HasTypeIDegreeBound n A
  /-- Vanishing and integrability of moments of order `0 ≤ k ≤ |n| - 2`. -/
  ortho : ∀ k, k + 1 < multiIndexNorm n →
    MeasureTheory.IntegrableOn (fun x ↦ x ^ k * typeILinearForm w A x) s ∧
      ∫ x in s, x ^ k * typeILinearForm w A x = 0
  /-- Normalization and integrability of the top moment of order `|n| - 1`. -/
  top_moment :
    MeasureTheory.IntegrableOn (fun x ↦ x ^ (multiIndexNorm n - 1) * typeILinearForm w A x) s ∧
      ∫ x in s, x ^ (multiIndexNorm n - 1) * typeILinearForm w A x = 1

namespace IsTypeIMultipleOrthogonalOn

variable {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} {A : Fin r → ℝ[X]}

/-- Any Type-I multiple orthogonal vector is nonzero. -/
theorem ne_zero (hA : IsTypeIMultipleOrthogonalOn s w n A) : A ≠ 0 := by
  obtain ⟨j, hj⟩ := hA.exists_ne_zero
  intro h0
  exact hj (by simp [h0])

/-- Any multi-index admitting a Type-I multiple orthogonal vector has positive norm
`1 ≤ multiIndexNorm n`. -/
theorem one_le_multiIndexNorm (hA : IsTypeIMultipleOrthogonalOn s w n A) :
    1 ≤ multiIndexNorm n := by
  obtain ⟨j, hj⟩ := hA.exists_ne_zero
  have h1 : 1 ≤ n j := by
    have hdeg := hA.degree_bound j hj
    omega
  exact h1.trans (le_multiIndexNorm n j)

/-- Polynomial-test orthogonality for Type-I linear forms: every polynomial `Q` that is zero or
satisfies `Q.natDegree + 1 < multiIndexNorm n` has `Q(x) Q_{\vec{n}}(x)` integrable on `s` with
vanishing integral. -/
theorem eval_mul_ortho (hA : IsTypeIMultipleOrthogonalOn s w n A) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree + 1 < multiIndexNorm n) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * typeILinearForm w A x) s ∧
      ∫ x in s, Q.eval x * typeILinearForm w A x = 0 := by
  have hQ' : Q = 0 ∨ Q.natDegree < multiIndexNorm n - 1 := by
    rcases hQ with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  refine integrableOn_and_integral_eval_mul_eq_zero hQ' fun k hk ↦ ?_
  exact hA.ortho k (by omega)

/-- Integrability part of `eval_mul_ortho`. -/
theorem integrableOn_eval_mul (hA : IsTypeIMultipleOrthogonalOn s w n A) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree + 1 < multiIndexNorm n) :
    MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * typeILinearForm w A x) s :=
  (hA.eval_mul_ortho hQ).1

/-- Integral-vanishing part of `eval_mul_ortho`. -/
theorem integral_eval_mul_eq_zero (hA : IsTypeIMultipleOrthogonalOn s w n A) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree + 1 < multiIndexNorm n) :
    ∫ x in s, Q.eval x * typeILinearForm w A x = 0 :=
  (hA.eval_mul_ortho hQ).2

/-- Nonzero scalar multiples of a Type-I multiple orthogonal vector remain Type-I multiple
orthogonal. -/
theorem smul (hA : IsTypeIMultipleOrthogonalOn s w n A) {c : ℝ} (hc : c ≠ 0) :
    IsTypeIMultipleOrthogonalOn s w n (c • A) := by
  refine
    { exists_ne_zero := ?_
      degree_bound := hA.degree_bound.smul c
      ortho := fun k hk ↦ ?_ }
  · obtain ⟨j, hj⟩ := hA.exists_ne_zero
    exact ⟨j, smul_ne_zero hc hj⟩
  · have hfun : (fun x ↦ x ^ k * typeILinearForm w (c • A) x) =
        fun x ↦ c * (x ^ k * typeILinearForm w A x) := by
      ext x
      rw [typeILinearForm_smul]
      ring
    rw [hfun]
    refine ⟨(hA.ortho k hk).1.const_mul c, ?_⟩
    rw [MeasureTheory.integral_const_mul, (hA.ortho k hk).2, mul_zero]

end IsTypeIMultipleOrthogonalOn

namespace IsNormalTypeIOn

variable {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} {A A₁ A₂ : Fin r → ℝ[X]}

/-- Every normalized Type-I vector is Type-I multiple orthogonal, since its top moment equals
`1 ≠ 0` and therefore forces `∃ j, A j ≠ 0`. -/
theorem isTypeIMultipleOrthogonalOn (hA : IsNormalTypeIOn s w n A) :
    IsTypeIMultipleOrthogonalOn s w n A := by
  refine
    { exists_ne_zero := ?_
      degree_bound := hA.degree_bound
      ortho := hA.ortho }
  by_contra hzero
  push Not at hzero
  have hA0 : A = 0 := _root_.funext hzero
  have htop := hA.top_moment.2
  rw [hA0] at htop
  simp at htop

/-- For a normalized Type-I vector, `x ^ k * typeILinearForm w A x` is integrable on `s` for every
`k < multiIndexNorm n`. -/
theorem integrableOn_pow_mul_of_lt (hA : IsNormalTypeIOn s w n A) {k : ℕ}
    (hk : k < multiIndexNorm n) :
    MeasureTheory.IntegrableOn (fun x ↦ x ^ k * typeILinearForm w A x) s := by
  by_cases hlt : k + 1 < multiIndexNorm n
  · exact (hA.ortho k hlt).1
  · have heq : k = multiIndexNorm n - 1 := by omega
    rw [heq]
    exact hA.top_moment.1

/-- If `A₁` and `A₂` both satisfy `IsNormalTypeIOn s w n`, then their difference `A₁ - A₂`
satisfies `HasTypeIDegreeBound n (A₁ - A₂)` and has vanishing moments against all monomials `x ^ k`
for `0 ≤ k < multiIndexNorm n`. -/
theorem sub_degree_bound_and_ortho (h₁ : IsNormalTypeIOn s w n A₁)
    (h₂ : IsNormalTypeIOn s w n A₂) :
    HasTypeIDegreeBound n (A₁ - A₂) ∧
      ∀ k < multiIndexNorm n,
        MeasureTheory.IntegrableOn (fun x ↦ x ^ k * typeILinearForm w (A₁ - A₂) x) s ∧
          ∫ x in s, x ^ k * typeILinearForm w (A₁ - A₂) x = 0 := by
  refine ⟨h₁.degree_bound.sub h₂.degree_bound, fun k hk ↦ ?_⟩
  have hfun : (fun x ↦ x ^ k * typeILinearForm w (A₁ - A₂) x) =
      fun x ↦ x ^ k * typeILinearForm w A₁ x - x ^ k * typeILinearForm w A₂ x := by
    ext x
    rw [typeILinearForm_sub]
    ring
  rw [hfun]
  have hint₁ := h₁.integrableOn_pow_mul_of_lt hk
  have hint₂ := h₂.integrableOn_pow_mul_of_lt hk
  refine ⟨hint₁.sub hint₂, ?_⟩
  rw [MeasureTheory.integral_sub hint₁ hint₂]
  by_cases hlt : k + 1 < multiIndexNorm n
  · rw [(h₁.ortho k hlt).2, (h₂.ortho k hlt).2, sub_self]
  · have heq : k = multiIndexNorm n - 1 := by omega
    rw [heq, h₁.top_moment.2, h₂.top_moment.2, sub_self]

/-- Uniqueness of `IsNormalTypeIOn` whenever the homogeneous Type-I moment system of order
`k < multiIndexNorm n` has only the trivial solution `B = 0`. -/
theorem eq_of_isNormalTypeIOn (h₁ : IsNormalTypeIOn s w n A₁)
    (h₂ : IsNormalTypeIOn s w n A₂)
    (htriv : ∀ B : Fin r → ℝ[X], HasTypeIDegreeBound n B →
      (∀ k < multiIndexNorm n, ∫ x in s, x ^ k * typeILinearForm w B x = 0) → B = 0) :
    A₁ = A₂ := by
  obtain ⟨hb, ho⟩ := h₁.sub_degree_bound_and_ortho h₂
  exact sub_eq_zero.mp (htriv (A₁ - A₂) hb fun k hk ↦ (ho k hk).2)

end IsNormalTypeIOn

/-! ### Type-II multiple orthogonality, biorthogonality, and the rank-one bridge -/

/-- A polynomial `P : ℝ[X]` is *Type-II multiple orthogonal* on `s : Set ℝ` with respect to
weights `w : Fin r → ℝ → ℝ` and multi-index `n : Fin r → ℕ` if `P ≠ 0`,
`P.natDegree ≤ multiIndexNorm n`, and `P(x) x^k w_j(x)` is integrable on `s` with integral `0` for
every `j : Fin r` and `0 ≤ k < n j`. -/
structure IsTypeIIMultipleOrthogonalOn {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) (P : ℝ[X]) : Prop where
  /-- The polynomial `P` is nonzero. -/
  ne_zero : P ≠ 0
  /-- The degree of `P` is bounded above by `|n| = ∑ j, n j`. -/
  natDegree_le : P.natDegree ≤ multiIndexNorm n
  /-- Orthogonality and integrability against `x ^ k * w j x` for all `j` and `0 ≤ k < n j`. -/
  ortho : ∀ j : Fin r, ∀ k < n j,
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * x ^ k * w j x) s ∧
      ∫ x in s, P.eval x * x ^ k * w j x = 0

/-- A polynomial `P : ℝ[X]` is a *monic Type-II multiple orthogonal polynomial* on `s : Set ℝ`
with respect to `w : Fin r → ℝ → ℝ` and `n : Fin r → ℕ` if `P` is monic of exact degree
`multiIndexNorm n` and orthogonal to `x ^ k` with respect to `w j` on `s` for all `0 ≤ k < n j`. -/
structure IsMonicTypeIIOn {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) (P : ℝ[X]) : Prop where
  /-- `P` is monic. -/
  monic : P.Monic
  /-- `P` has exact degree `multiIndexNorm n`. -/
  natDegree : P.natDegree = multiIndexNorm n
  /-- Orthogonality and integrability against `x ^ k * w j x` for all `j` and `0 ≤ k < n j`. -/
  ortho : ∀ j : Fin r, ∀ k < n j,
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * x ^ k * w j x) s ∧
      ∫ x in s, P.eval x * x ^ k * w j x = 0

namespace IsTypeIIMultipleOrthogonalOn

variable {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} {P : ℝ[X]}

/-- Polynomial-test orthogonality for Type-II multiple orthogonal polynomials: for any `j : Fin r`
and any polynomial `Q : ℝ[X]` with `Q = 0 ∨ Q.natDegree < n j`, `P(x) Q(x) w_j(x)` is integrable
on `s` and its integral over `s` vanishes. -/
theorem eval_mul_ortho (hP : IsTypeIIMultipleOrthogonalOn s w n P) (j : Fin r) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree < n j) :
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * Q.eval x * w j x) s ∧
      ∫ x in s, P.eval x * Q.eval x * w j x = 0 := by
  have hfun : (fun x ↦ P.eval x * Q.eval x * w j x) =
      fun x ↦ Q.eval x * (P.eval x * w j x) := by
    ext x; ring
  rw [hfun]
  refine integrableOn_and_integral_eval_mul_eq_zero hQ fun k hk ↦ ?_
  have heq : (fun x ↦ x ^ k * (P.eval x * w j x)) = fun x ↦ P.eval x * x ^ k * w j x := by
    ext x; ring
  rw [heq]
  exact hP.ortho j k hk

/-- Integrability part of `eval_mul_ortho`. -/
theorem integrableOn_eval_mul (hP : IsTypeIIMultipleOrthogonalOn s w n P) (j : Fin r) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree < n j) :
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * Q.eval x * w j x) s :=
  (hP.eval_mul_ortho j hQ).1

/-- Integral-vanishing part of `eval_mul_ortho`. -/
theorem integral_eval_mul_eq_zero (hP : IsTypeIIMultipleOrthogonalOn s w n P) (j : Fin r)
    {Q : ℝ[X]} (hQ : Q = 0 ∨ Q.natDegree < n j) :
    ∫ x in s, P.eval x * Q.eval x * w j x = 0 :=
  (hP.eval_mul_ortho j hQ).2

/-- Scalar invariance of Type-II multiple orthogonality under nonzero real scaling. -/
theorem smul (hP : IsTypeIIMultipleOrthogonalOn s w n P) {c : ℝ} (hc : c ≠ 0) :
    IsTypeIIMultipleOrthogonalOn s w n (c • P) := by
  refine
    { ne_zero := smul_ne_zero hc hP.ne_zero
      natDegree_le := (natDegree_smul_le c P).trans hP.natDegree_le
      ortho := fun j k hk ↦ ?_ }
  have hfun : (fun x ↦ (c • P).eval x * x ^ k * w j x) =
      fun x ↦ c * (P.eval x * x ^ k * w j x) := by
    ext x
    rw [smul_eq_C_mul, eval_mul, eval_C]
    ring
  rw [hfun]
  refine ⟨(hP.ortho j k hk).1.const_mul c, ?_⟩
  rw [MeasureTheory.integral_const_mul, (hP.ortho j k hk).2, mul_zero]

/-- Type-I / Type-II biorthogonality (first branch): if `P` is Type-II multiple orthogonal for `n`
and `A` satisfies `HasTypeIDegreeBound m A` with `m ≤ n` componentwise, then
`P(x) Q_{\vec{m}}(x)` is integrable on `s` with integral `0`. -/
theorem biorthogonal_of_le (hP : IsTypeIIMultipleOrthogonalOn s w n P) {m : Fin r → ℕ}
    {A : Fin r → ℝ[X]} (hA : HasTypeIDegreeBound m A) (hmn : ∀ j, m j ≤ n j) :
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * typeILinearForm w A x) s ∧
      ∫ x in s, P.eval x * typeILinearForm w A x = 0 := by
  have hAn : HasTypeIDegreeBound n A := hA.mono hmn
  have hfun : (fun x ↦ P.eval x * typeILinearForm w A x) =
      fun x ↦ ∑ j : Fin r, P.eval x * (A j).eval x * w j x := by
    ext x
    rw [typeILinearForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      MeasureTheory.IntegrableOn (fun x ↦ P.eval x * (A j).eval x * w j x) s :=
    fun j _ ↦ hP.integrableOn_eval_mul j (hAn.eq_zero_or_natDegree_lt j)
  refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun j _ ↦ hP.integral_eval_mul_eq_zero j (hAn.eq_zero_or_natDegree_lt j)

/-- Type-I / Type-II biorthogonality (second branch): if `P` is Type-II multiple orthogonal for `n`,
`A` is Type-I multiple orthogonal for `m`, and `multiIndexNorm n + 1 < multiIndexNorm m`, then
`P(x) Q_{\vec{m}}(x)` is integrable on `s` with integral `0`. -/
theorem biorthogonal_of_multiIndexNorm_lt (hP : IsTypeIIMultipleOrthogonalOn s w n P)
    {m : Fin r → ℕ} {A : Fin r → ℝ[X]} (hA : IsTypeIMultipleOrthogonalOn s w m A)
    (hlt : multiIndexNorm n + 1 < multiIndexNorm m) :
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * typeILinearForm w A x) s ∧
      ∫ x in s, P.eval x * typeILinearForm w A x = 0 :=
  hA.eval_mul_ortho (Or.inr (lt_of_le_of_lt (Nat.succ_le_succ hP.natDegree_le) hlt))

end IsTypeIIMultipleOrthogonalOn

namespace IsMonicTypeIIOn

variable {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} {P : ℝ[X]}

/-- Every monic Type-II multiple orthogonal polynomial satisfies `IsTypeIIMultipleOrthogonalOn`. -/
theorem isTypeIIMultipleOrthogonalOn (hP : IsMonicTypeIIOn s w n P) :
    IsTypeIIMultipleOrthogonalOn s w n P where
  ne_zero := hP.monic.ne_zero
  natDegree_le := hP.natDegree.le
  ortho := hP.ortho

/-- Polynomial-test orthogonality for `IsMonicTypeIIOn`. -/
theorem eval_mul_ortho (hP : IsMonicTypeIIOn s w n P) (j : Fin r) {Q : ℝ[X]}
    (hQ : Q = 0 ∨ Q.natDegree < n j) :
    MeasureTheory.IntegrableOn (fun x ↦ P.eval x * Q.eval x * w j x) s ∧
      ∫ x in s, P.eval x * Q.eval x * w j x = 0 :=
  hP.isTypeIIMultipleOrthogonalOn.eval_mul_ortho j hQ

/-- When `multiIndexNorm n = 0`, the unique monic Type-II polynomial is `1`. -/
theorem eq_one_of_multiIndexNorm_eq_zero (hP : IsMonicTypeIIOn s w n P)
    (hn : multiIndexNorm n = 0) :
    P = 1 :=
  eq_one_of_monic_natDegree_zero hP.monic (hP.natDegree.trans hn)

end IsMonicTypeIIOn

/-- Rank-one Type-II bridge: every polynomial `P m` of a classical monic orthogonal polynomial
sequence `IsMonicOrthogonalOn s w₀ P h` satisfies `IsMonicTypeIIOn s ![w₀] ![m] (P m)`. -/
theorem IsMonicOrthogonalOn.isMonicTypeIIOn {s : Set ℝ} {w₀ : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w₀ P h) (m : ℕ) :
    IsMonicTypeIIOn s ![w₀] ![m] (P m) where
  monic := hO.monic m
  natDegree := by simp [hO.natDegree m]
  ortho := fun j k hk ↦ by
    rw [Subsingleton.elim j 0] at hk ⊢
    simp only [Matrix.cons_val_zero] at hk ⊢
    have hint : MeasureTheory.IntegrableOn (fun x ↦ (P m).eval x * x ^ k * w₀ x) s := by
      simpa using hO.integrableOn_eval_mul_eval_mul_weight (P m) (X ^ k)
    refine ⟨hint, ?_⟩
    have hcomm : (fun x ↦ (P m).eval x * x ^ k * w₀ x) =
        fun x ↦ x ^ k * (P m).eval x * w₀ x := by
      ext x; ring
    rw [hcomm]
    exact hO.integral_pow_mul_eq_zero_of_lt hk

/-- Rank-one Type-I bridge: for any classical monic orthogonal polynomial sequence
`IsMonicOrthogonalOn s w₀ P h`, the normalized singleton `![C (h m)⁻¹ * P m]` satisfies
`IsNormalTypeIOn s ![w₀] ![m + 1]`. -/
theorem IsMonicOrthogonalOn.isNormalTypeIOn {s : Set ℝ} {w₀ : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : IsMonicOrthogonalOn s w₀ P h) (m : ℕ) :
    IsNormalTypeIOn s ![w₀] ![m + 1] ![C (h m)⁻¹ * P m] where
  norm_pos := by simp
  degree_bound := fun j _ ↦ by
    rw [Subsingleton.elim j 0]
    simp only [Matrix.cons_val_zero]
    have hle : (C (h m)⁻¹ * P m).natDegree ≤ m :=
      (natDegree_C_mul_le _ _).trans (hO.natDegree m).le
    omega
  ortho := fun k hk ↦ by
    simp only [multiIndexNorm_fin_one, Matrix.cons_val_zero] at hk
    have hkm : k < m := by omega
    have hfun : (fun x ↦ x ^ k * typeILinearForm ![w₀] ![C (h m)⁻¹ * P m] x) =
        fun x ↦ (h m)⁻¹ * (x ^ k * (P m).eval x * w₀ x) := by
      ext x
      rw [typeILinearForm_fin_one]
      simp only [Matrix.cons_val_zero, eval_mul, eval_C]
      ring
    rw [hfun]
    have hint : MeasureTheory.IntegrableOn (fun x ↦ x ^ k * (P m).eval x * w₀ x) s := by
      simpa using hO.integrableOn_eval_mul_eval_mul_weight (X ^ k) (P m)
    refine ⟨hint.const_mul (h m)⁻¹, ?_⟩
    rw [MeasureTheory.integral_const_mul, hO.integral_pow_mul_eq_zero_of_lt hkm, mul_zero]
  top_moment := by
    simp only [multiIndexNorm_fin_one, Matrix.cons_val_zero, Nat.add_sub_cancel]
    have hfun : (fun x ↦ x ^ m * typeILinearForm ![w₀] ![C (h m)⁻¹ * P m] x) =
        fun x ↦ (h m)⁻¹ * (x ^ m * (P m).eval x * w₀ x) := by
      ext x
      rw [typeILinearForm_fin_one]
      simp only [Matrix.cons_val_zero, eval_mul, eval_C]
      ring
    rw [hfun]
    have hint : MeasureTheory.IntegrableOn (fun x ↦ x ^ m * (P m).eval x * w₀ x) s := by
      simpa using hO.integrableOn_eval_mul_eval_mul_weight (X ^ m) (P m)
    refine ⟨hint.const_mul (h m)⁻¹, ?_⟩
    rw [MeasureTheory.integral_const_mul, hO.integral_pow_mul_eq_normSq m,
      inv_mul_cancel₀ (hO.normSq_ne_zero m)]

/-! ### Finite-dimensional normality and Type-I / Type-II duality -/

private noncomputable def polyOfCoeffs (d : ℕ) (c : Fin d → ℝ) : ℝ[X] :=
  ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

private lemma coeff_polyOfCoeffs_of_lt {d k : ℕ} (c : Fin d → ℝ) (hk : k < d) :
    (polyOfCoeffs d c).coeff k = c ⟨k, hk⟩ := by
  simp only [polyOfCoeffs, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro i _ hne
    have hval : k ≠ (i : ℕ) := fun heq ↦ hne (Fin.ext heq.symm)
    simp [hval]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma coeff_polyOfCoeffs_of_le {d k : ℕ} (c : Fin d → ℝ) (hk : d ≤ k) :
    (polyOfCoeffs d c).coeff k = 0 := by
  simp only [polyOfCoeffs, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : k ≠ (i : ℕ) := Nat.ne_of_gt (lt_of_lt_of_le i.isLt hk)
  simp [hne]

private lemma natDegree_polyOfCoeffs_lt {d : ℕ} (c : Fin d → ℝ) (h : polyOfCoeffs d c ≠ 0) :
    (polyOfCoeffs d c).natDegree < d := by
  by_contra hge
  push Not at hge
  have hlc : (polyOfCoeffs d c).leadingCoeff = 0 := by
    rw [leadingCoeff]
    exact coeff_polyOfCoeffs_of_le c hge
  exact (leadingCoeff_ne_zero.mpr h) hlc

private lemma eq_polyOfCoeffs_of_natDegree_lt {d : ℕ} {Q : ℝ[X]}
    (hQ : Q ≠ 0 → Q.natDegree < d) :
    Q = polyOfCoeffs d (fun i ↦ Q.coeff i.val) := by
  ext k
  by_cases hk : k < d
  · rw [coeff_polyOfCoeffs_of_lt _ hk]
  · push Not at hk
    rw [coeff_polyOfCoeffs_of_le _ hk]
    by_cases h0 : Q = 0
    · simp [h0]
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hQ h0) hk)

private lemma eval_polyOfCoeffs (d : ℕ) (c : Fin d → ℝ) (x : ℝ) :
    (polyOfCoeffs d c).eval x = ∑ i : Fin d, c i * x ^ (i : ℕ) := by
  simp [polyOfCoeffs, eval_finsetSum]

private lemma monic_add_of_natDegree_lt {P₀ Q : ℝ[X]} {d : ℕ}
    (hP₀ : P₀.Monic) (hdP₀ : P₀.natDegree = d) (hQ : Q ≠ 0 → Q.natDegree < d) :
    (P₀ + Q).Monic ∧ (P₀ + Q).natDegree = d := by
  by_cases h0 : Q = 0
  · simp [h0, hP₀, hdP₀]
  · have hdeg_lt : Q.degree < P₀.degree := by
      rw [degree_eq_natDegree hP₀.ne_zero, hdP₀]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (hQ h0))
    refine ⟨hP₀.add_of_left hdeg_lt, ?_⟩
    have hdeg_eq : (P₀ + Q).degree = P₀.degree := degree_add_eq_left_of_degree_lt hdeg_lt
    rw [degree_eq_natDegree hP₀.ne_zero, hdP₀] at hdeg_eq
    exact natDegree_eq_of_degree_eq_some hdeg_eq

private lemma monic_sub_natDegree_lt_of_ne {P₁ P₂ : ℝ[X]} {d : ℕ}
    (h₁ : P₁.Monic) (hd₁ : P₁.natDegree = d) (h₂ : P₂.Monic) (hd₂ : P₂.natDegree = d)
    (hne : P₁ ≠ P₂) :
    (P₁ - P₂).natDegree < d := by
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff : ∀ k, d ≤ k → (P₁ - P₂).coeff k = 0 := by
    intro k hk
    rw [coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hc₁ : P₁.coeff P₁.natDegree = 1 := h₁.coeff_natDegree
      have hc₂ : P₂.coeff P₂.natDegree = 1 := h₂.coeff_natDegree
      rw [hd₁] at hc₁
      rw [hd₂] at hc₂
      rw [hc₁, hc₂, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hd₁ ▸ hlt),
        coeff_eq_zero_of_natDegree_lt (hd₂ ▸ hlt), sub_self]
  by_contra hge
  push Not at hge
  have hlc : (P₁ - P₂).leadingCoeff = 0 := by
    rw [leadingCoeff]
    exact hcoeff _ hge
  exact (leadingCoeff_ne_zero.mpr hsub_ne) hlc

/-- If `P₁` and `P₂` are distinct monic Type-II multiple orthogonal polynomials for the same set
`s`, weights `w`, and multi-index `n`, then `P₁ - P₂` is a nonzero Type-II multiple orthogonal
polynomial of strictly smaller degree `(P₁ - P₂).natDegree < multiIndexNorm n`. -/
theorem IsMonicTypeIIOn.sub_isTypeIIMultipleOrthogonalOn_of_ne {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} {P₁ P₂ : ℝ[X]}
    (h₁ : IsMonicTypeIIOn s w n P₁) (h₂ : IsMonicTypeIIOn s w n P₂) (hne : P₁ ≠ P₂) :
    (P₁ - P₂).natDegree < multiIndexNorm n ∧
      IsTypeIIMultipleOrthogonalOn s w n (P₁ - P₂) := by
  have hdeg : (P₁ - P₂).natDegree < multiIndexNorm n :=
    monic_sub_natDegree_lt_of_ne h₁.monic h₁.natDegree h₂.monic h₂.natDegree hne
  refine ⟨hdeg, { ne_zero := sub_ne_zero.mpr hne, natDegree_le := hdeg.le, ortho := ?_ }⟩
  intro j k hk
  have hfun : (fun x ↦ (P₁ - P₂).eval x * x ^ k * w j x) =
      fun x ↦ P₁.eval x * x ^ k * w j x - P₂.eval x * x ^ k * w j x := by
    ext x
    rw [eval_sub]
    ring
  rw [hfun]
  refine ⟨(h₁.ortho j k hk).1.sub (h₂.ortho j k hk).1, ?_⟩
  rw [MeasureTheory.integral_sub (h₁.ortho j k hk).1 (h₂.ortho j k hk).1,
    (h₁.ortho j k hk).2, (h₂.ortho j k hk).2, sub_self]

/-- Uniqueness of `IsMonicTypeIIOn` whenever no nonzero polynomial of degree strictly less than
`multiIndexNorm n` satisfies the Type-II orthogonality relations. -/
theorem IsMonicTypeIIOn.eq_of_isMonicTypeIIOn {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ}
    {n : Fin r → ℕ} {P₁ P₂ : ℝ[X]}
    (h₁ : IsMonicTypeIIOn s w n P₁) (h₂ : IsMonicTypeIIOn s w n P₂)
    (htriv : ∀ Q : ℝ[X], (Q ≠ 0 → Q.natDegree < multiIndexNorm n) →
      (∀ j : Fin r, ∀ k < n j, ∫ x in s, Q.eval x * x ^ k * w j x = 0) → Q = 0) :
    P₁ = P₂ := by
  by_contra hne
  obtain ⟨hdeg, hsub⟩ := h₁.sub_isTypeIIMultipleOrthogonalOn_of_ne h₂ hne
  exact hsub.ne_zero (htriv (P₁ - P₂) (fun _ ↦ hdeg) fun j k hk ↦ (hsub.ortho j k hk).2)

private noncomputable def typeIIMomentLinearMap {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) : (Fin (multiIndexNorm n) → ℝ) →ₗ[ℝ] ((j : Fin r) → Fin (n j) → ℝ) where
  toFun c j m := ∑ i : Fin (multiIndexNorm n), c i * ∫ x in s, x ^ (i.val + m.val) * w j x
  map_add' c₁ c₂ := by ext j m; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext j m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def typeIMomentLinearMap {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ)
    (n : Fin r → ℕ) : (((j : Fin r) → Fin (n j) → ℝ)) →ₗ[ℝ] (Fin (multiIndexNorm n) → ℝ) where
  toFun b i := ∑ j : Fin r, ∑ m : Fin (n j), b j m * ∫ x in s, x ^ (i.val + m.val) * w j x
  map_add' b₁ b₂ := by ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finrank_coeff_eq_finrank_pi {r : ℕ} (n : Fin r → ℕ) :
    Module.finrank ℝ (Fin (multiIndexNorm n) → ℝ) =
      Module.finrank ℝ ((j : Fin r) → Fin (n j) → ℝ) := by
  rw [Module.finrank_fin_fun, Module.finrank_pi_fintype]
  simp [multiIndexNorm_def]

private lemma moment_bilinear_pairing {r : ℕ} (s : Set ℝ) (w : Fin r → ℝ → ℝ) (n : Fin r → ℕ)
    (c : Fin (multiIndexNorm n) → ℝ) (b : (j : Fin r) → Fin (n j) → ℝ) :
    ∑ i : Fin (multiIndexNorm n), c i * typeIMomentLinearMap s w n b i =
      ∑ j : Fin r, ∑ m : Fin (n j), b j m * typeIIMomentLinearMap s w n c j m := by
  simp only [typeIMomentLinearMap, typeIIMomentLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  trans ∑ i : Fin (multiIndexNorm n), ∑ j : Fin r, ∑ m : Fin (n j),
      c i * (b j m * ∫ x in s, x ^ (i.val + m.val) * w j x)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma typeIMomentLinearMap_injective_iff_typeIIMomentLinearMap_injective {r : ℕ}
    (s : Set ℝ) (w : Fin r → ℝ → ℝ) (n : Fin r → ℕ) :
    Function.Injective (typeIMomentLinearMap s w n) ↔
      Function.Injective (typeIIMomentLinearMap s w n) := by
  have hdim := finrank_coeff_eq_finrank_pi n
  constructor
  · intro hinjI
    have hsurjI : Function.Surjective (typeIMomentLinearMap s w n) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp hinjI
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    obtain ⟨b, hb⟩ := hsurjI c
    have hsq : ∑ i : Fin (multiIndexNorm n), c i * c i = 0 := by
      calc
        ∑ i : Fin (multiIndexNorm n), c i * c i
            = ∑ i : Fin (multiIndexNorm n), c i * typeIMomentLinearMap s w n b i := by rw [hb]
        _ = ∑ j : Fin r, ∑ m : Fin (n j), b j m * typeIIMomentLinearMap s w n c j m :=
            moment_bilinear_pairing s w n c b
        _ = 0 := by simp [hc]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (c i))).mp hsq
    ext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · intro hinjII
    have hsurjII : Function.Surjective (typeIIMomentLinearMap s w n) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjII
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    rw [LinearMap.mem_ker] at hb
    obtain ⟨c, hc⟩ := hsurjII b
    have hsq : ∑ j : Fin r, ∑ m : Fin (n j), b j m * b j m = 0 := by
      calc
        ∑ j : Fin r, ∑ m : Fin (n j), b j m * b j m
            = ∑ j : Fin r, ∑ m : Fin (n j), b j m * typeIIMomentLinearMap s w n c j m := by
                rw [hc]
        _ = ∑ i : Fin (multiIndexNorm n), c i * typeIMomentLinearMap s w n b i :=
            (moment_bilinear_pairing s w n c b).symm
        _ = 0 := by simp [hb]
    have hall_j := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ Finset.sum_nonneg fun m _ ↦ mul_self_nonneg (b j m))).mp hsq
    ext j m
    have hall_m := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ mul_self_nonneg (b j m))).mp (hall_j j (Finset.mem_univ j))
    exact mul_self_eq_zero.mp (hall_m m (Finset.mem_univ m))

private lemma integrableOn_and_integral_polyOfCoeffs_mul_pow {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ}
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s)
    (c : Fin (multiIndexNorm n) → ℝ) (j : Fin r) {k : ℕ} (hk : k < n j) :
    MeasureTheory.IntegrableOn (fun x ↦ (polyOfCoeffs (multiIndexNorm n) c).eval x * x ^ k * w j x)
        s ∧
      ∫ x in s, (polyOfCoeffs (multiIndexNorm n) c).eval x * x ^ k * w j x =
        typeIIMomentLinearMap s w n c j ⟨k, hk⟩ := by
  have hfun : (fun x ↦ (polyOfCoeffs (multiIndexNorm n) c).eval x * x ^ k * w j x) =
      fun x ↦ ∑ i : Fin (multiIndexNorm n), c i * (x ^ (i.val + k) * w j x) := by
    ext x
    rw [eval_polyOfCoeffs, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add]
    ring
  rw [hfun]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (multiIndexNorm n))),
      MeasureTheory.IntegrableOn (fun x ↦ c i * (x ^ (i.val + k) * w j x)) s :=
    fun i _ ↦ (hMom j (i.val + k) (Nat.add_lt_add i.isLt hk)).const_mul (c i)
  refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ hint]
  simp only [typeIIMomentLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
    MeasureTheory.integral_const_mul]

private lemma integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ}
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s)
    (b : (j : Fin r) → Fin (n j) → ℝ) {k : ℕ} (hk : k < multiIndexNorm n) :
    MeasureTheory.IntegrableOn
        (fun x ↦ x ^ k * typeILinearForm w (fun j ↦ polyOfCoeffs (n j) (b j)) x) s ∧
      ∫ x in s, x ^ k * typeILinearForm w (fun j ↦ polyOfCoeffs (n j) (b j)) x =
        typeIMomentLinearMap s w n b ⟨k, hk⟩ := by
  have hcomp : ∀ j : Fin r,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * ((polyOfCoeffs (n j) (b j)).eval x * w j x)) s ∧
        ∫ x in s, x ^ k * ((polyOfCoeffs (n j) (b j)).eval x * w j x) =
          ∑ m : Fin (n j), b j m * ∫ x in s, x ^ (k + m.val) * w j x := by
    intro j
    have hfun : (fun x ↦ x ^ k * ((polyOfCoeffs (n j) (b j)).eval x * w j x)) =
        fun x ↦ ∑ m : Fin (n j), b j m * (x ^ (k + m.val) * w j x) := by
      ext x
      rw [eval_polyOfCoeffs, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_add]
      ring
    rw [hfun]
    have hint : ∀ m ∈ (Finset.univ : Finset (Fin (n j))),
        MeasureTheory.IntegrableOn (fun x ↦ b j m * (x ^ (k + m.val) * w j x)) s :=
      fun m _ ↦ (hMom j (k + m.val) (Nat.add_lt_add hk m.isLt)).const_mul (b j m)
    refine ⟨MeasureTheory.integrable_finsetSum _ hint, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ hint]
    simp only [MeasureTheory.integral_const_mul]
  have hfun_tot : (fun x ↦ x ^ k * typeILinearForm w (fun j ↦ polyOfCoeffs (n j) (b j)) x) =
      fun x ↦ ∑ j : Fin r, x ^ k * ((polyOfCoeffs (n j) (b j)).eval x * w j x) := by
    ext x
    rw [typeILinearForm_apply, Finset.mul_sum]
  rw [hfun_tot]
  refine ⟨MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hcomp j).1, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hcomp j).1]
  simp only [typeIMomentLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun j _ ↦ (hcomp j).2

private lemma typeIIMomentLinearMap_injective_iff_trivial {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ}
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s) :
    Function.Injective (typeIIMomentLinearMap s w n) ↔
      ∀ Q : ℝ[X], (Q ≠ 0 → Q.natDegree < multiIndexNorm n) →
        (∀ j : Fin r, ∀ k < n j, ∫ x in s, Q.eval x * x ^ k * w j x = 0) → Q = 0 := by
  constructor
  · intro hinj Q hQ ho
    have hQeq := eq_polyOfCoeffs_of_natDegree_lt hQ
    let c : Fin (multiIndexNorm n) → ℝ := fun i ↦ Q.coeff i.val
    have hLc : typeIIMomentLinearMap s w n c = 0 := by
      ext j m
      rw [← (integrableOn_and_integral_polyOfCoeffs_mul_pow hMom c j m.isLt).2, ← hQeq]
      exact ho j m.val m.isLt
    have hc0 : c = 0 := hinj (by simpa using hLc)
    rw [hQeq]
    change polyOfCoeffs (multiIndexNorm n) c = 0
    simp [hc0, polyOfCoeffs]
  · intro htriv
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    let Q := polyOfCoeffs (multiIndexNorm n) c
    have hQ0 : Q = 0 := by
      refine htriv Q (natDegree_polyOfCoeffs_lt c) fun j k hk ↦ ?_
      rw [(integrableOn_and_integral_polyOfCoeffs_mul_pow hMom c j hk).2]
      exact congrFun (congrFun hc j) ⟨k, hk⟩
    ext i
    rw [← coeff_polyOfCoeffs_of_lt c i.isLt]
    change Q.coeff i.val = 0
    simp [hQ0]

private lemma typeIMomentLinearMap_injective_iff_trivial {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ}
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s) :
    Function.Injective (typeIMomentLinearMap s w n) ↔
      ∀ B : Fin r → ℝ[X], HasTypeIDegreeBound n B →
        (∀ k < multiIndexNorm n, ∫ x in s, x ^ k * typeILinearForm w B x = 0) → B = 0 := by
  constructor
  · intro hinj B hB ho
    let b : (j : Fin r) → Fin (n j) → ℝ := fun j m ↦ (B j).coeff m.val
    have hBeq : B = fun j ↦ polyOfCoeffs (n j) (b j) := by
      ext j : 1
      exact eq_polyOfCoeffs_of_natDegree_lt fun hne ↦ Nat.lt_of_succ_le (hB j hne)
    have hLb : typeIMomentLinearMap s w n b = 0 := by
      ext i
      rw [← (integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs hMom b i.isLt).2,
        ← hBeq]
      exact ho i.val i.isLt
    have hb0 : b = 0 := hinj (by simpa using hLb)
    rw [hBeq, hb0]
    ext j : 1
    simp [polyOfCoeffs]
  · intro htriv
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro b hb
    rw [LinearMap.mem_ker] at hb
    let B : Fin r → ℝ[X] := fun j ↦ polyOfCoeffs (n j) (b j)
    have hB_deg : HasTypeIDegreeBound n B :=
      fun j hj ↦ Nat.succ_le_of_lt (natDegree_polyOfCoeffs_lt (b j) hj)
    have hB0 : B = 0 := by
      refine htriv B hB_deg fun k hk ↦ ?_
      rw [(integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs hMom b hk).2]
      exact congrFun hb ⟨k, hk⟩
    ext j m
    rw [← coeff_polyOfCoeffs_of_lt (b j) m.isLt]
    change (B j).coeff m.val = 0
    simp [hB0]

/-- Linear-algebraic characterization of Type-II normality: under finite moments of orders
`k < multiIndexNorm n + n j`, there exists a unique monic Type-II multiple orthogonal polynomial
`IsMonicTypeIIOn s w n P` if and only if no nonzero polynomial `Q` of degree strictly less than
`multiIndexNorm n` satisfies the Type-II orthogonality relations. -/
theorem existsUnique_isMonicTypeIIOn_iff {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ}
    {n : Fin r → ℕ}
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s) :
    (∃! P : ℝ[X], IsMonicTypeIIOn s w n P) ↔
      ∀ Q : ℝ[X], (Q ≠ 0 → Q.natDegree < multiIndexNorm n) →
        (∀ j : Fin r, ∀ k < n j, ∫ x in s, Q.eval x * x ^ k * w j x = 0) → Q = 0 := by
  constructor
  · rintro ⟨P₀, hP₀, huniq⟩ Q hQ ho
    have hQeq := eq_polyOfCoeffs_of_natDegree_lt hQ
    obtain ⟨hmon, hdeg⟩ := monic_add_of_natDegree_lt hP₀.monic hP₀.natDegree hQ
    have hP₁ : IsMonicTypeIIOn s w n (P₀ + Q) := by
      refine { monic := hmon, natDegree := hdeg, ortho := fun j k hk ↦ ?_ }
      have hintQ : MeasureTheory.IntegrableOn (fun x ↦ Q.eval x * x ^ k * w j x) s := by
        rw [hQeq]
        exact (integrableOn_and_integral_polyOfCoeffs_mul_pow hMom _ j hk).1
      have hfun : (fun x ↦ (P₀ + Q).eval x * x ^ k * w j x) =
          fun x ↦ P₀.eval x * x ^ k * w j x + Q.eval x * x ^ k * w j x := by
        ext x
        rw [eval_add]
        ring
      rw [hfun]
      refine ⟨(hP₀.ortho j k hk).1.add hintQ, ?_⟩
      rw [MeasureTheory.integral_add (hP₀.ortho j k hk).1 hintQ, (hP₀.ortho j k hk).2,
        ho j k hk, add_zero]
    exact add_eq_left.mp (huniq (P₀ + Q) hP₁)
  · intro htriv
    have hinj : Function.Injective (typeIIMomentLinearMap s w n) :=
      (typeIIMomentLinearMap_injective_iff_trivial hMom).mpr htriv
    have hsurj : Function.Surjective (typeIIMomentLinearMap s w n) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (finrank_coeff_eq_finrank_pi n)).mp hinj
    obtain ⟨c, hc⟩ := hsurj (fun j m ↦ -∫ x in s, x ^ (multiIndexNorm n + m.val) * w j x)
    let P := X ^ multiIndexNorm n + polyOfCoeffs (multiIndexNorm n) c
    obtain ⟨hmon, hdeg⟩ := monic_add_of_natDegree_lt (monic_X_pow (multiIndexNorm n))
      (natDegree_X_pow (multiIndexNorm n)) (natDegree_polyOfCoeffs_lt c)
    have hP : IsMonicTypeIIOn s w n P := by
      refine { monic := hmon, natDegree := hdeg, ortho := fun j k hk ↦ ?_ }
      have hint_top : MeasureTheory.IntegrableOn
          (fun x ↦ x ^ (multiIndexNorm n + k) * w j x) s :=
        hMom j (multiIndexNorm n + k) (Nat.add_lt_add_left hk (multiIndexNorm n))
      obtain ⟨hint_low, hval_low⟩ :=
        integrableOn_and_integral_polyOfCoeffs_mul_pow hMom c j hk
      have hfun : (fun x ↦ P.eval x * x ^ k * w j x) =
          fun x ↦ x ^ (multiIndexNorm n + k) * w j x +
            (polyOfCoeffs (multiIndexNorm n) c).eval x * x ^ k * w j x := by
        ext x
        simp only [P, eval_add, eval_pow, eval_X, pow_add]
        ring
      rw [hfun]
      refine ⟨hint_top.add hint_low, ?_⟩
      rw [MeasureTheory.integral_add hint_top hint_low, hval_low,
        congrFun (congrFun hc j) ⟨k, hk⟩, add_neg_cancel]
    exact ⟨P, hP, fun P' hP' ↦ hP'.eq_of_isMonicTypeIIOn hP htriv⟩

/-- Linear-algebraic characterization of Type-I normality: when `1 ≤ multiIndexNorm n` and moments
of orders `k < multiIndexNorm n + n j` are integrable on `s`, there exists a unique normalized
Type-I vector `IsNormalTypeIOn s w n A` if and only if the homogeneous Type-I moment system of
orders `k < multiIndexNorm n` has only the trivial solution `B = 0`. -/
theorem existsUnique_isNormalTypeIOn_iff {r : ℕ} {s : Set ℝ} {w : Fin r → ℝ → ℝ}
    {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s) :
    (∃! A : Fin r → ℝ[X], IsNormalTypeIOn s w n A) ↔
      ∀ B : Fin r → ℝ[X], HasTypeIDegreeBound n B →
        (∀ k < multiIndexNorm n, ∫ x in s, x ^ k * typeILinearForm w B x = 0) → B = 0 := by
  constructor
  · rintro ⟨A₀, hA₀, huniq⟩ B hB ho
    let b : (j : Fin r) → Fin (n j) → ℝ := fun j m ↦ (B j).coeff m.val
    have hBeq : B = fun j ↦ polyOfCoeffs (n j) (b j) := by
      ext j : 1
      exact eq_polyOfCoeffs_of_natDegree_lt fun hne ↦ Nat.lt_of_succ_le (hB j hne)
    have hintB : ∀ k < multiIndexNorm n,
        MeasureTheory.IntegrableOn (fun x ↦ x ^ k * typeILinearForm w B x) s := by
      intro k hk
      rw [hBeq]
      exact (integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs hMom b hk).1
    have hA₁ : IsNormalTypeIOn s w n (A₀ + B) := by
      refine
        { norm_pos := hn
          degree_bound := hA₀.degree_bound.add hB
          ortho := fun k hk ↦ ?_
          top_moment := ?_ }
      · have hlt : k < multiIndexNorm n := by omega
        have hfun : (fun x ↦ x ^ k * typeILinearForm w (A₀ + B) x) =
            fun x ↦ x ^ k * typeILinearForm w A₀ x + x ^ k * typeILinearForm w B x := by
          ext x
          rw [typeILinearForm_add]
          ring
        rw [hfun]
        refine ⟨(hA₀.ortho k hk).1.add (hintB k hlt), ?_⟩
        rw [MeasureTheory.integral_add (hA₀.ortho k hk).1 (hintB k hlt),
          (hA₀.ortho k hk).2, ho k hlt, add_zero]
      · have hlt : multiIndexNorm n - 1 < multiIndexNorm n := by omega
        have hfun : (fun x ↦ x ^ (multiIndexNorm n - 1) * typeILinearForm w (A₀ + B) x) =
            fun x ↦ x ^ (multiIndexNorm n - 1) * typeILinearForm w A₀ x +
              x ^ (multiIndexNorm n - 1) * typeILinearForm w B x := by
          ext x
          rw [typeILinearForm_add]
          ring
        rw [hfun]
        refine ⟨hA₀.top_moment.1.add (hintB _ hlt), ?_⟩
        rw [MeasureTheory.integral_add hA₀.top_moment.1 (hintB _ hlt),
          hA₀.top_moment.2, ho _ hlt, add_zero]
    exact add_eq_left.mp (huniq (A₀ + B) hA₁)
  · intro htriv
    have hinj : Function.Injective (typeIMomentLinearMap s w n) :=
      (typeIMomentLinearMap_injective_iff_trivial hMom).mpr htriv
    have hsurj : Function.Surjective (typeIMomentLinearMap s w n) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (finrank_coeff_eq_finrank_pi n).symm).mp hinj
    obtain ⟨b, hb⟩ := hsurj (fun i ↦ if i.val = multiIndexNorm n - 1 then 1 else 0)
    let A : Fin r → ℝ[X] := fun j ↦ polyOfCoeffs (n j) (b j)
    have hA : IsNormalTypeIOn s w n A := by
      refine
        { norm_pos := hn
          degree_bound := fun j hj ↦ Nat.succ_le_of_lt (natDegree_polyOfCoeffs_lt (b j) hj)
          ortho := fun k hk ↦ ?_
          top_moment := ?_ }
      · have hlt : k < multiIndexNorm n := by omega
        have hne : k ≠ multiIndexNorm n - 1 := by omega
        obtain ⟨hint, hval⟩ :=
          integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs hMom b hlt
        refine ⟨hint, ?_⟩
        rw [hval, congrFun hb ⟨k, hlt⟩, ite_eq_right hne]
      · have hlt : multiIndexNorm n - 1 < multiIndexNorm n := by omega
        obtain ⟨hint, hval⟩ :=
          integrableOn_and_integral_pow_mul_typeILinearForm_polyOfCoeffs hMom b hlt
        refine ⟨hint, ?_⟩
        rw [hval, congrFun hb ⟨multiIndexNorm n - 1, hlt⟩, ite_eq_left rfl]
    exact ⟨A, hA, fun A' hA' ↦ hA'.eq_of_isNormalTypeIOn hA htriv⟩

/-- Transpose duality between Type-I and Type-II normality (Ismail, Theorem 23.1.1): when
`1 ≤ multiIndexNorm n` and moments of orders `k < multiIndexNorm n + n j` are integrable on `s`,
there exists a unique normalized Type-I vector `IsNormalTypeIOn s w n A` if and only if there
exists a unique monic Type-II multiple orthogonal polynomial `IsMonicTypeIIOn s w n P`. -/
theorem existsUnique_isNormalTypeIOn_iff_existsUnique_isMonicTypeIIOn {r : ℕ} {s : Set ℝ}
    {w : Fin r → ℝ → ℝ} {n : Fin r → ℕ} (hn : 1 ≤ multiIndexNorm n)
    (hMom : ∀ j : Fin r, ∀ k < multiIndexNorm n + n j,
      MeasureTheory.IntegrableOn (fun x ↦ x ^ k * w j x) s) :
    (∃! A : Fin r → ℝ[X], IsNormalTypeIOn s w n A) ↔
      (∃! P : ℝ[X], IsMonicTypeIIOn s w n P) := by
  rw [existsUnique_isNormalTypeIOn_iff hn hMom,
    ← typeIMomentLinearMap_injective_iff_trivial hMom,
    typeIMomentLinearMap_injective_iff_typeIIMomentLinearMap_injective,
    typeIIMomentLinearMap_injective_iff_trivial hMom,
    ← existsUnique_isMonicTypeIIOn_iff hMom]

/-! ### Explicit rank-two witnesses and non-normality counterexamples on `(0, 1)` -/

private lemma integrableOn_Ioo_zero_one_pow (k : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ k) (Set.Ioo (0 : ℝ) 1) :=
  (continuous_pow k).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma integral_Ioo_zero_one_pow (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
  have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    intro x _
    have hd := (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1)
    push_cast at hd
    rwa [mul_div_cancel_left₀ (x ^ k) hk_ne] at hd
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    at hftc
  rw [hftc, one_pow, zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]

private lemma monic_deg_two_quad (b c : ℝ) :
    (X ^ 2 + C b * X + C c : ℝ[X]).Monic ∧ (X ^ 2 + C b * X + C c : ℝ[X]).natDegree = 2 := by
  let Q : ℝ[X] := C b * X + C c
  have hQ : Q ≠ 0 → Q.natDegree < 2 := by
    intro _
    have hle : Q.natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le b X).trans (by simp)
      · exact natDegree_C c ▸ Nat.zero_le 1
    omega
  have heq : (X ^ 2 + C b * X + C c : ℝ[X]) = X ^ 2 + Q := by simp [Q, add_assoc]
  rw [heq]
  exact monic_add_of_natDegree_lt (monic_X_pow 2) (natDegree_X_pow 2) hQ

private lemma quad_moment_Ioo_zero_one (b c : ℝ) (m : ℕ) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (X ^ 2 + C b * X + C c : ℝ[X]).eval x * x ^ m) (Set.Ioo (0 : ℝ) 1) ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, (X ^ 2 + C b * X + C c : ℝ[X]).eval x * x ^ m =
        1 / ((m + 2 : ℕ) + 1 : ℝ) + b * (1 / ((m + 1 : ℕ) + 1 : ℝ)) +
          c * (1 / ((m : ℝ) + 1)) := by
  have hfun : (fun x : ℝ ↦ (X ^ 2 + C b * X + C c : ℝ[X]).eval x * x ^ m) =
      fun x ↦ x ^ (m + 2) + b * x ^ (m + 1) + c * x ^ m := by
    ext x
    simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C, pow_add]
    ring
  rw [hfun]
  have h1 := integrableOn_Ioo_zero_one_pow (m + 2)
  have h2 := (integrableOn_Ioo_zero_one_pow (m + 1)).const_mul b
  have h12 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (m + 2) + b * x ^ (m + 1))
      (Set.Ioo (0 : ℝ) 1) := h1.add h2
  have h3 := (integrableOn_Ioo_zero_one_pow m).const_mul c
  refine ⟨h12.add h3, ?_⟩
  rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioo_zero_one_pow (m + 2), integral_Ioo_zero_one_pow (m + 1),
    integral_Ioo_zero_one_pow m]

private lemma two_pow_moment_Ioo_zero_one (a₀ a₁ : ℝ) (m₁ m₂ : ℕ) :
    MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ a₀ * x ^ m₁ + a₁ * x ^ m₂) (Set.Ioo (0 : ℝ) 1) ∧
      ∫ x in Set.Ioo (0 : ℝ) 1, (a₀ * x ^ m₁ + a₁ * x ^ m₂) =
        a₀ * (1 / ((m₁ : ℝ) + 1)) + a₁ * (1 / ((m₂ : ℝ) + 1)) := by
  have h1 := (integrableOn_Ioo_zero_one_pow m₁).const_mul a₀
  have h2 := (integrableOn_Ioo_zero_one_pow m₂).const_mul a₁
  refine ⟨h1.add h2, ?_⟩
  rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_Ioo_zero_one_pow m₁, integral_Ioo_zero_one_pow m₂]

/-- Explicit rank-two positive witness for `IsMonicTypeIIOn` on `(0, 1)` with weights `(1, x^2)`
and multi-index `(1, 1)`: the monic quadratic polynomial `X^2 - (16/15) X + 1/5` is orthogonal on
`(0, 1)` to constants with respect to both `1` and `x^2`. -/
theorem isMonicTypeIIOn_Ioo_zero_one_one_sq :
    IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun x ↦ x ^ 2] ![1, 1]
      (X ^ 2 - C (16 / 15) * X + C (1 / 5)) := by
  have hquad : (X ^ 2 - C (16 / 15) * X + C (1 / 5) : ℝ[X]) =
      X ^ 2 + C (-16 / 15) * X + C (1 / 5) := by
    rw [show (-16 / 15 : ℝ) = -(16 / 15) by norm_num, map_neg]
    ring
  rw [hquad]
  obtain ⟨hmon, hdeg⟩ := monic_deg_two_quad (-16 / 15) (1 / 5)
  refine { monic := hmon, natDegree := by rw [hdeg]; simp, ortho := fun j k hk ↦ ?_ }
  fin_cases j
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hk ⊢
    obtain rfl : k = 0 := by omega
    obtain ⟨hint, hval⟩ := quad_moment_Ioo_zero_one (-16 / 15) (1 / 5) 0
    refine ⟨by simpa using hint, ?_⟩
    rw [show (fun x : ℝ ↦
        (X ^ 2 + C (-16 / 15) * X + C (1 / 5) : ℝ[X]).eval x * x ^ 0 * 1) =
        fun x ↦ (X ^ 2 + C (-16 / 15) * X + C (1 / 5) : ℝ[X]).eval x * x ^ 0 by ext x; ring, hval]
    norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hk ⊢
    obtain rfl : k = 0 := by omega
    obtain ⟨hint, hval⟩ := quad_moment_Ioo_zero_one (-16 / 15) (1 / 5) 2
    refine ⟨by simpa using hint, ?_⟩
    rw [show (fun x : ℝ ↦
        (X ^ 2 + C (-16 / 15) * X + C (1 / 5) : ℝ[X]).eval x * x ^ 0 * x ^ 2) =
        fun x ↦ (X ^ 2 + C (-16 / 15) * X + C (1 / 5) : ℝ[X]).eval x * x ^ 2 by ext x; ring, hval]
    norm_num

private lemma moments_integrable_Ioo_zero_one_one_sq :
    ∀ j : Fin 2, ∀ k < multiIndexNorm ![1, 1] + (![1, 1] : Fin 2 → ℕ) j,
      MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ x ^ k * (![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x ^ 2] : Fin 2 → ℝ → ℝ) j x)
        (Set.Ioo (0 : ℝ) 1) := by
  intro j k _
  fin_cases j
  · simpa using integrableOn_Ioo_zero_one_pow k
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ← pow_add]
    exact integrableOn_Ioo_zero_one_pow (k + 2)

private lemma trivial_kernel_Ioo_zero_one_one_sq :
    ∀ Q : ℝ[X], (Q ≠ 0 → Q.natDegree < multiIndexNorm ![1, 1]) →
      (∀ j : Fin 2, ∀ k < (![1, 1] : Fin 2 → ℕ) j,
        ∫ x in Set.Ioo (0 : ℝ) 1,
          Q.eval x * x ^ k * (![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x ^ 2] : Fin 2 → ℝ → ℝ) j x =
            0) →
      Q = 0 := by
  intro Q hQ ho
  have hQdeg : Q ≠ 0 → Q.natDegree < 2 := by simpa using hQ
  have hQeq := eq_polyOfCoeffs_of_natDegree_lt hQdeg
  have hQlin : ∀ x : ℝ, Q.eval x = Q.coeff 0 * x ^ 0 + Q.coeff 1 * x ^ 1 := by
    intro x
    conv_lhs => rw [hQeq]
    rw [eval_polyOfCoeffs, Fin.sum_univ_two]
    simp
  have h0 := ho 0 0 (by simp)
  have h0_eq :
      (fun x : ℝ ↦ Q.eval x * x ^ 0 * (![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x ^ 2] 0 x)) =
        fun x ↦ Q.coeff 0 * x ^ 0 + Q.coeff 1 * x ^ 1 := by
    ext x
    simp [hQlin x]
  rw [h0_eq, (two_pow_moment_Ioo_zero_one (Q.coeff 0) (Q.coeff 1) 0 1).2] at h0
  have h1 := ho 1 0 (by simp)
  have h1_eq :
      (fun x : ℝ ↦ Q.eval x * x ^ 0 * (![fun _ : ℝ ↦ (1 : ℝ), fun x : ℝ ↦ x ^ 2] 1 x)) =
        fun x ↦ Q.coeff 0 * x ^ 2 + Q.coeff 1 * x ^ 3 := by
    ext x
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pow_zero, mul_one, hQlin x]
    ring
  rw [h1_eq, (two_pow_moment_Ioo_zero_one (Q.coeff 0) (Q.coeff 1) 2 3).2] at h1
  have hc0 : Q.coeff 0 = 0 := by linarith
  have hc1 : Q.coeff 1 = 0 := by linarith
  rw [hQeq]
  ext k
  by_cases hk : k < 2
  · rw [coeff_polyOfCoeffs_of_lt _ hk]
    interval_cases k
    · exact hc0
    · exact hc1
  · push Not at hk
    simpa using coeff_polyOfCoeffs_of_le _ hk

/-- Exact uniqueness of the monic Type-II polynomial on `(0, 1)` for weights `(1, x^2)` and
multi-index `(1, 1)`. -/
theorem existsUnique_isMonicTypeIIOn_Ioo_zero_one_one_sq :
    ∃! P : ℝ[X],
      IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun x ↦ x ^ 2] ![1, 1] P :=
  (existsUnique_isMonicTypeIIOn_iff moments_integrable_Ioo_zero_one_one_sq).mpr
    trivial_kernel_Ioo_zero_one_one_sq

/-- Any monic Type-II polynomial on `(0, 1)` for `(1, x^2)` at `(1, 1)` equals
`X^2 - (16/15) X + 1/5`. -/
theorem eq_of_isMonicTypeIIOn_Ioo_zero_one_one_sq {P : ℝ[X]}
    (hP : IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun x ↦ x ^ 2] ![1, 1] P) :
    P = X ^ 2 - C (16 / 15) * X + C (1 / 5) :=
  hP.eq_of_isMonicTypeIIOn isMonicTypeIIOn_Ioo_zero_one_one_sq trivial_kernel_Ioo_zero_one_one_sq

/-- Explicit rank-two positive witness for `IsNormalTypeIOn` on `(0, 1)` with weights `(1, x^2)`
and multi-index `(1, 1)`: the constant polynomial pair `(-4, 12)` yields the linear form
`-4 + 12 x^2`, whose zeroth moment on `(0, 1)` vanishes and whose first moment equals `1`. -/
theorem isNormalTypeIOn_Ioo_zero_one_one_sq :
    IsNormalTypeIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun x ↦ x ^ 2] ![1, 1]
      ![C (-4), C 12] where
  norm_pos := by simp
  degree_bound := fun j _ ↦ by fin_cases j <;> simp
  ortho := fun k hk ↦ by
    simp only [multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hk
    obtain rfl : k = 0 := by omega
    have hfun :
        (fun x : ℝ ↦ x ^ 0 * typeILinearForm ![fun _ ↦ 1, fun x ↦ x ^ 2] ![C (-4), C 12] x) =
          fun x ↦ (-4 : ℝ) * x ^ 0 + 12 * x ^ 2 := by
      ext x; rw [typeILinearForm_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_C]; ring
    rw [hfun]
    obtain ⟨hint, hval⟩ := two_pow_moment_Ioo_zero_one (-4) 12 0 2
    exact ⟨hint, by rw [hval]; norm_num⟩
  top_moment := by
    simp only [multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfun :
        (fun x : ℝ ↦
            x ^ (1 + 1 - 1) * typeILinearForm ![fun _ ↦ 1, fun x ↦ x ^ 2] ![C (-4), C 12] x) =
          fun x ↦ (-4 : ℝ) * x ^ 1 + 12 * x ^ 3 := by
      ext x; rw [typeILinearForm_fin_two]
      simp only [Nat.add_sub_cancel, Matrix.cons_val_zero, Matrix.cons_val_one, eval_C]; ring
    rw [hfun]
    obtain ⟨hint, hval⟩ := two_pow_moment_Ioo_zero_one (-4) 12 1 3
    exact ⟨hint, by rw [hval]; norm_num⟩

/-- Exact uniqueness of the normalized Type-I vector on `(0, 1)` for weights `(1, x^2)` and
multi-index `(1, 1)`, deduced directly from Type-I / Type-II normality duality. -/
theorem existsUnique_isNormalTypeIOn_Ioo_zero_one_one_sq :
    ∃! A : Fin 2 → ℝ[X],
      IsNormalTypeIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun x ↦ x ^ 2] ![1, 1] A :=
  (existsUnique_isNormalTypeIOn_iff_existsUnique_isMonicTypeIIOn (by simp)
    moments_integrable_Ioo_zero_one_one_sq).mpr existsUnique_isMonicTypeIIOn_Ioo_zero_one_one_sq

/-- Non-normality sharpness witness (first monic polynomial): for repeated weights `(1, 1)` and
multi-index `(1, 1)` on `(0, 1)`, `X^2 - 1/3` satisfies `IsMonicTypeIIOn`. -/
theorem isMonicTypeIIOn_Ioo_zero_one_repeated_first :
    IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1]
      (X ^ 2 - C (1 / 3)) := by
  have hquad : (X ^ 2 - C (1 / 3) : ℝ[X]) = X ^ 2 + C 0 * X + C (-1 / 3) := by
    rw [show (-1 / 3 : ℝ) = -(1 / 3) by norm_num, map_neg, map_zero]; ring
  rw [hquad]
  obtain ⟨hmon, hdeg⟩ := monic_deg_two_quad 0 (-1 / 3)
  obtain ⟨hint, hval⟩ := quad_moment_Ioo_zero_one 0 (-1 / 3) 0
  refine { monic := hmon, natDegree := by rw [hdeg]; simp, ortho := fun j k hk ↦ ?_ }
  fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
      obtain rfl : k = 0 := by omega
      refine ⟨by simpa using hint, ?_⟩
      rw [show (fun x : ℝ ↦ (X ^ 2 + C 0 * X + C (-1 / 3) : ℝ[X]).eval x * x ^ 0 * 1) =
          fun x ↦ (X ^ 2 + C 0 * X + C (-1 / 3) : ℝ[X]).eval x * x ^ 0 by ext x; ring, hval]
      norm_num

/-- Non-normality sharpness witness (second monic polynomial): for repeated weights `(1, 1)` and
multi-index `(1, 1)` on `(0, 1)`, `X^2 - X + 1/6` also satisfies `IsMonicTypeIIOn`. -/
theorem isMonicTypeIIOn_Ioo_zero_one_repeated_second :
    IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1]
      (X ^ 2 - X + C (1 / 6)) := by
  have hquad : (X ^ 2 - X + C (1 / 6) : ℝ[X]) = X ^ 2 + C (-1) * X + C (1 / 6) := by
    rw [map_neg, map_one]; ring
  rw [hquad]
  obtain ⟨hmon, hdeg⟩ := monic_deg_two_quad (-1) (1 / 6)
  obtain ⟨hint, hval⟩ := quad_moment_Ioo_zero_one (-1) (1 / 6) 0
  refine { monic := hmon, natDegree := by rw [hdeg]; simp, ortho := fun j k hk ↦ ?_ }
  fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at hk ⊢
      obtain rfl : k = 0 := by omega
      refine ⟨by simpa using hint, ?_⟩
      rw [show (fun x : ℝ ↦ (X ^ 2 + C (-1) * X + C (1 / 6) : ℝ[X]).eval x * x ^ 0 * 1) =
          fun x ↦ (X ^ 2 + C (-1) * X + C (1 / 6) : ℝ[X]).eval x * x ^ 0 by ext x; ring, hval]
      norm_num

/-- Failure of Type-II uniqueness without weight moment independence: on `(0, 1)` with repeated
weights `(1, 1)` and multi-index `(1, 1)`, the two monic quadratic polynomials `X^2 - 1/3` and
`X^2 - X + 1/6` are distinct yet both satisfy `IsMonicTypeIIOn`. -/
theorem exists_ne_isMonicTypeIIOn_Ioo_zero_one_repeated :
    ∃ P₁ P₂ : ℝ[X], P₁ ≠ P₂ ∧
      IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1] P₁ ∧
      IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1] P₂ := by
  refine ⟨X ^ 2 - C (1 / 3), X ^ 2 - X + C (1 / 6), ?_,
    isMonicTypeIIOn_Ioo_zero_one_repeated_first,
    isMonicTypeIIOn_Ioo_zero_one_repeated_second⟩
  intro heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  norm_num at heval

/-- Consequently, `IsMonicTypeIIOn` is not unique for repeated weights `(1, 1)` at `(1, 1)` on
`(0, 1)`. -/
theorem not_existsUnique_isMonicTypeIIOn_Ioo_zero_one_repeated :
    ¬ ∃! P : ℝ[X],
      IsMonicTypeIIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1] P := by
  rintro ⟨P, _, huniq⟩
  obtain ⟨P₁, P₂, hne, h₁, h₂⟩ := exists_ne_isMonicTypeIIOn_Ioo_zero_one_repeated
  exact hne ((huniq P₁ h₁).trans (huniq P₂ h₂).symm)

/-- Dual failure of Type-I existence for repeated weights `(1, 1)` at `(1, 1)` on `(0, 1)`: no
polynomial tuple `A` satisfies `IsNormalTypeIOn`. -/
theorem not_isNormalTypeIOn_Ioo_zero_one_repeated (A : Fin 2 → ℝ[X]) :
    ¬ IsNormalTypeIOn (Set.Ioo (0 : ℝ) 1) ![fun _ ↦ 1, fun _ ↦ 1] ![1, 1] A := by
  intro hA
  have hdeg0 : (A 0).natDegree = 0 := by
    rcases hA.degree_bound.eq_zero_or_natDegree_lt 0 with h0 | hlt
    · simp [h0]
    · simp only [Matrix.cons_val_zero] at hlt
      omega
  have hdeg1 : (A 1).natDegree = 0 := by
    rcases hA.degree_bound.eq_zero_or_natDegree_lt 1 with h1 | hlt
    · simp [h1]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hlt
      omega
  have hform : ∀ x : ℝ,
      typeILinearForm ![fun _ ↦ 1, fun _ ↦ 1] A x = (A 0).coeff 0 + (A 1).coeff 0 := by
    intro x
    rw [typeILinearForm_fin_two, eq_C_of_natDegree_eq_zero hdeg0, eq_C_of_natDegree_eq_zero hdeg1]
    simp
  have ho := (hA.ortho 0 (by simp)).2
  have ho_eq :
      (fun x : ℝ ↦ x ^ 0 * typeILinearForm ![fun _ ↦ 1, fun _ ↦ 1] A x) =
        fun x ↦ ((A 0).coeff 0 + (A 1).coeff 0) * x ^ 0 := by
    ext x
    rw [hform x]
    ring
  rw [ho_eq, MeasureTheory.integral_const_mul, integral_Ioo_zero_one_pow 0] at ho
  have hsum : (A 0).coeff 0 + (A 1).coeff 0 = 0 := by linarith
  have htop := hA.top_moment.2
  have htop_eq :
      (fun x : ℝ ↦
          x ^ (multiIndexNorm ![1, 1] - 1) * typeILinearForm ![fun _ ↦ 1, fun _ ↦ 1] A x) =
        fun _ ↦ 0 := by
    ext x
    rw [hform x, hsum, mul_zero]
  rw [htop_eq] at htop
  simp at htop

end Polynomial

end
