/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import PaperLib.RingTheory.GeneralizedInverse.Drazin

/-!
# Generalized and One-Sided Generalized Drazin Inverses

Ring-theoretic defect identities and spectral theory of generalized (Koliha--Drazin) and one-sided
(left and right) generalized Drazin inverses in seminormed and normed rings (Koliha 1996;
Drazin 2016):

* **Ring-theoretic defect and idempotent identities**: idempotence of $x a$, $1 - x a$, $a y$, and
  $1 - a y$, commutation of $a$ with the defect idempotents, power-absorption formulas
  $x^{n+1} a^n = x$ and $a^n y^{n+1} = y$, and explicit formulas for $(a x a - a)^n$ and
  $(a - a y a)^n$.
* **Generalized and one-sided generalized Drazin inverses**:
  `GeneralizedDrazin.IsGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsGeneralizedDrazinInvertible`,
  `GeneralizedDrazin.IsLeftGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsRightGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsLeftGeneralizedDrazinInvertible`, and
  `GeneralizedDrazin.IsRightGeneralizedDrazinInvertible`, together with definitional
  characterizations, projection lemmas, and reduced (von Neumann-regular) existence equivalences.
* **Operator bridge**: `ContinuousLinearMap.isGeneralizedDrazinInvertible_clm_iff`, identifying
  ring-theoretic generalized Drazin invertibility in $\mathcal{B}(X)$ with spectral-decomposition
  generalized Drazin invertibility (`ContinuousLinearMap.IsGeneralizedDrazinInvertible`).
* **Intertwining uniqueness and two-sided equivalence**: in any normed ring $A$, if $x$ is a left
  generalized Drazin inverse of $a$, $y$ is a right generalized Drazin inverse of $b$, and
  $a z = z b$, then $x z = z y$
  (`GeneralizedDrazin.IsLeftGeneralizedDrazinInverseOf.mul_eq_mul_of_intertwine`).
  Consequently left and right generalized Drazin inverses of the same element coincide,
  generalized Drazin inverses are unique, and an element is generalized Drazin invertible iff it is
  both left and right generalized Drazin invertible.
* **Concrete examples**: units, zero, nilpotent elements, idempotents,
  the nonzero complex shear operator, and the reciprocal diagonal operator on $\mathbb{N} \to_b
  \mathbb{C}$.

## Main declarations

* `GeneralizedDrazin.isIdempotentElem_mul_of_mul_self_left`,
  `GeneralizedDrazin.isIdempotentElem_one_sub_mul_of_mul_self_left`,
  `GeneralizedDrazin.commute_one_sub_mul_of_mul_self_left`,
  `GeneralizedDrazin.mul_one_sub_mul_eq_zero_of_mul_self_left`,
  `GeneralizedDrazin.pow_succ_mul_pow_eq_of_mul_self_left`,
  `GeneralizedDrazin.pow_succ_mul_pow_succ_eq_of_mul_self_left`,
  `GeneralizedDrazin.mul_self_sub_pow_eq_of_mul_self_left`.
* `GeneralizedDrazin.isIdempotentElem_mul_of_mul_self_right`,
  `GeneralizedDrazin.isIdempotentElem_one_sub_mul_of_mul_self_right`,
  `GeneralizedDrazin.commute_one_sub_mul_of_mul_self_right`,
  `GeneralizedDrazin.one_sub_mul_mul_eq_zero_of_mul_self_right`,
  `GeneralizedDrazin.pow_mul_pow_succ_eq_of_mul_self_right`,
  `GeneralizedDrazin.pow_succ_mul_pow_succ_eq_of_mul_self_right`,
  `GeneralizedDrazin.sub_mul_self_pow_eq_of_mul_self_right`.
* `GeneralizedDrazin.IsGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsGeneralizedDrazinInvertible`,
  `GeneralizedDrazin.IsLeftGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsRightGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsLeftGeneralizedDrazinInvertible`,
  `GeneralizedDrazin.IsRightGeneralizedDrazinInvertible`.
* `GeneralizedDrazin.isLeftGeneralizedDrazinInvertible_iff_exists_reduced`,
  `GeneralizedDrazin.isRightGeneralizedDrazinInvertible_iff_exists_reduced`,
  `ContinuousLinearMap.isGeneralizedDrazinInvertible_clm_iff`.
* `GeneralizedDrazin.IsLeftGeneralizedDrazinInverseOf.mul_eq_mul_of_intertwine`,
  `GeneralizedDrazin.IsLeftGeneralizedDrazinInverseOf.eq_of_isRightGeneralizedDrazinInverseOf`,
  `GeneralizedDrazin.IsGeneralizedDrazinInverseOf.unique`,
  `GeneralizedDrazin.isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff`.

## References

* Kai Yan, *On the spectral identities and fundamental properties of one-sided Drazin inverses
  in Banach algebras*, arXiv:2504.18995 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

private lemma tendsto_zero_of_nonneg_of_tendsto_rpow_inv_nat {f : ℕ → ℝ}
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hf : Tendsto (fun n : ℕ ↦ f n ^ (n : ℝ)⁻¹) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall hf0) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hf.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ne_atTop 0] with n hle hn0
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  calc f n = (f n ^ (n : ℝ)⁻¹) ^ (n : ℝ) := (Real.rpow_inv_rpow (hf0 n) hn).symm
    _ = (f n ^ (n : ℝ)⁻¹) ^ n := Real.rpow_natCast _ n
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.rpow_nonneg (hf0 n) _) hle n

namespace GeneralizedDrazin

/-! ### 1. Ring-theoretic defect and idempotent identities -/

section RingIdentities

variable {R : Type*} [Ring R]

/-- If $a x a = x a^2$ and $x^2 a = x$ in a ring $R$, then $x a$ is idempotent. -/
theorem isIdempotentElem_mul_of_mul_self_left {a x : R}
    (h1 : a * x * a = x * a ^ 2) (h2 : x ^ 2 * a = x) : IsIdempotentElem (x * a) := by
  rw [IsIdempotentElem]
  calc (x * a) * (x * a) = x * (a * x * a) := by simp only [mul_assoc]
    _ = x * (x * a ^ 2) := by rw [h1]
    _ = (x ^ 2 * a) * a := by rw [sq x, sq a]; simp only [mul_assoc]
    _ = x * a := by rw [h2]

/-- If $a x a = x a^2$ and $x^2 a = x$ in a ring $R$, then $1 - x a$ is idempotent. -/
theorem isIdempotentElem_one_sub_mul_of_mul_self_left {a x : R}
    (h1 : a * x * a = x * a ^ 2) (h2 : x ^ 2 * a = x) : IsIdempotentElem (1 - x * a) :=
  (isIdempotentElem_mul_of_mul_self_left h1 h2).one_sub

/-- If $a x a = x a^2$ in a ring $R$, then $a$ commutes with $1 - x a$. -/
theorem commute_one_sub_mul_of_mul_self_left {a x : R}
    (h1 : a * x * a = x * a ^ 2) : Commute a (1 - x * a) := by
  rw [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h1, sq, mul_assoc]

/-- If $x^2 a = x$ in a ring $R$, then $x (1 - x a) = 0$. -/
theorem mul_one_sub_mul_eq_zero_of_mul_self_left {a x : R}
    (h2 : x ^ 2 * a = x) : x * (1 - x * a) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, ← sq, h2, sub_self]

/-- If $x^2 a = x$ in a ring $R$, then $x^{n+1} a^n = x$ for every $n \in \mathbb{N}$. -/
theorem pow_succ_mul_pow_eq_of_mul_self_left {a x : R}
    (h2 : x ^ 2 * a = x) (n : ℕ) : x ^ (n + 1) * a ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 2) * a ^ (n + 1) = x ^ n * (x ^ 2 * a) * a ^ n := by
          rw [pow_add x n 2, pow_succ' a n]; simp only [mul_assoc]
      _ = x ^ (n + 1) * a ^ n := by rw [h2, pow_succ x n]
      _ = x := ih

/-- If $x^2 a = x$ in a ring $R$, then $x^{n+1} a^{n+1} = x a$ for every $n \in \mathbb{N}$. -/
theorem pow_succ_mul_pow_succ_eq_of_mul_self_left {a x : R}
    (h2 : x ^ 2 * a = x) (n : ℕ) : x ^ (n + 1) * a ^ (n + 1) = x * a := by
  rw [pow_succ a n, ← mul_assoc, pow_succ_mul_pow_eq_of_mul_self_left h2 n]

/-- If $a x a = x a^2$ and $x^2 a = x$ in a ring $R$, then
$(a x a - a)^n = (-1)^n (a^n - x a^{n+1})$ for all $n \ge 1$. -/
theorem mul_self_sub_pow_eq_of_mul_self_left {a x : R}
    (h1 : a * x * a = x * a ^ 2) (h2 : x ^ 2 * a = x) {n : ℕ} (hn : 1 ≤ n) :
    (a * x * a - a) ^ n = (-1 : R) ^ n * (a ^ n - x * a ^ (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hp : IsIdempotentElem (1 - x * a) :=
    isIdempotentElem_one_sub_mul_of_mul_self_left h1 h2
  have hcp : Commute a (1 - x * a) := commute_one_sub_mul_of_mul_self_left h1
  have hcxa : Commute a (x * a) := by
    rw [Commute, SemiconjBy, ← mul_assoc, h1, sq, mul_assoc]
  have hdef : a * x * a - a = (-1 : R) * (a * (1 - x * a)) := by
    rw [mul_sub, mul_one, ← mul_assoc, neg_one_mul, neg_sub]
  rw [hdef, (Commute.neg_one_left _).mul_pow, hcp.mul_pow, hp.pow_succ_eq,
    mul_sub, mul_one, (hcxa.pow_left (m + 1)).eq, mul_assoc x a, ← pow_succ']

/-- If $a y a = a^2 y$ and $a y^2 = y$ in a ring $R$, then $a y$ is idempotent. -/
theorem isIdempotentElem_mul_of_mul_self_right {a y : R}
    (h1 : a * y * a = a ^ 2 * y) (h2 : a * y ^ 2 = y) : IsIdempotentElem (a * y) := by
  rw [IsIdempotentElem]
  calc (a * y) * (a * y) = (a * y * a) * y := by simp only [mul_assoc]
    _ = (a ^ 2 * y) * y := by rw [h1]
    _ = a * (a * y ^ 2) := by rw [sq a, sq y]; simp only [mul_assoc]
    _ = a * y := by rw [h2]

/-- If $a y a = a^2 y$ and $a y^2 = y$ in a ring $R$, then $1 - a y$ is idempotent. -/
theorem isIdempotentElem_one_sub_mul_of_mul_self_right {a y : R}
    (h1 : a * y * a = a ^ 2 * y) (h2 : a * y ^ 2 = y) : IsIdempotentElem (1 - a * y) :=
  (isIdempotentElem_mul_of_mul_self_right h1 h2).one_sub

/-- If $a y a = a^2 y$ in a ring $R$, then $a$ commutes with $1 - a y$. -/
theorem commute_one_sub_mul_of_mul_self_right {a y : R}
    (h1 : a * y * a = a ^ 2 * y) : Commute a (1 - a * y) := by
  rw [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, h1, sq, mul_assoc]

/-- If $a y^2 = y$ in a ring $R$, then $(1 - a y) y = 0$. -/
theorem one_sub_mul_mul_eq_zero_of_mul_self_right {a y : R}
    (h2 : a * y ^ 2 = y) : (1 - a * y) * y = 0 := by
  rw [sub_mul, one_mul, mul_assoc, ← sq, h2, sub_self]

/-- If $a y^2 = y$ in a ring $R$, then $a^n y^{n+1} = y$ for every $n \in \mathbb{N}$. -/
theorem pow_mul_pow_succ_eq_of_mul_self_right {a y : R}
    (h2 : a * y ^ 2 = y) (n : ℕ) : a ^ n * y ^ (n + 1) = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a ^ (n + 1) * y ^ (n + 2) = a ^ n * (a * y ^ 2) * y ^ n := by
          rw [pow_succ a n, show n + 2 = 2 + n by omega, pow_add y 2 n]; simp only [mul_assoc]
      _ = a ^ n * y ^ (n + 1) := by rw [h2, mul_assoc, pow_succ' y n]
      _ = y := ih

/-- If $a y^2 = y$ in a ring $R$, then $a^{n+1} y^{n+1} = a y$ for every $n \in \mathbb{N}$. -/
theorem pow_succ_mul_pow_succ_eq_of_mul_self_right {a y : R}
    (h2 : a * y ^ 2 = y) (n : ℕ) : a ^ (n + 1) * y ^ (n + 1) = a * y := by
  rw [pow_succ', mul_assoc, pow_mul_pow_succ_eq_of_mul_self_right h2 n]

/-- If $a y a = a^2 y$ and $a y^2 = y$ in a ring $R$, then
$(a - a y a)^n = a^n - a^{n+1} y$ for all $n \ge 1$. -/
theorem sub_mul_self_pow_eq_of_mul_self_right {a y : R}
    (h1 : a * y * a = a ^ 2 * y) (h2 : a * y ^ 2 = y) {n : ℕ} (hn : 1 ≤ n) :
    (a - a * y * a) ^ n = a ^ n - a ^ (n + 1) * y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hq : IsIdempotentElem (1 - a * y) :=
    isIdempotentElem_one_sub_mul_of_mul_self_right h1 h2
  have hcq : Commute a (1 - a * y) := commute_one_sub_mul_of_mul_self_right h1
  have hdef : a - a * y * a = a * (1 - a * y) := by
    rw [mul_sub, mul_one, ← mul_assoc, h1, sq, mul_assoc]
  rw [hdef, hcq.mul_pow, hq.pow_succ_eq, mul_sub, mul_one, ← mul_assoc, ← pow_succ]

end RingIdentities

/-! ### 2. Generalized and one-sided generalized Drazin inverses -/

section Definitions

variable {A : Type*} [SeminormedRing A]

/-- An element $x \in A$ is a *generalized Drazin inverse* (Koliha--Drazin inverse) of $a \in A$ if
$a x = x a$, $x^2 a = x$, and $a - a x a$ is quasinilpotent. -/
def IsGeneralizedDrazinInverseOf (a x : A) : Prop :=
  Commute a x ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a - a * x * a)

theorem isGeneralizedDrazinInverseOf_def {a x : A} :
    IsGeneralizedDrazinInverseOf a x ↔
      Commute a x ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a - a * x * a) := Iff.rfl

theorem isGeneralizedDrazinInverseOf_iff {a x : A} :
    IsGeneralizedDrazinInverseOf a x ↔
      Commute a x ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a - a * x * a) := Iff.rfl

/-- Any generalized Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsGeneralizedDrazinInverseOf.commute {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : Commute a x := h.1

/-- Any generalized Drazin inverse $x$ of $a$ satisfies $x^2 a = x$. -/
theorem IsGeneralizedDrazinInverseOf.sq_mul {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : x ^ 2 * a = x := h.2.1

/-- Any generalized Drazin inverse $x$ of $a$ has quasinilpotent defect $a - a x a$. -/
theorem IsGeneralizedDrazinInverseOf.isQuasinilpotent {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : IsQuasinilpotent (a - a * x * a) := h.2.2

/-- Any generalized Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsGeneralizedDrazinInverseOf.mul_self {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : x * a * x = x := by
  rw [mul_assoc, h.1.eq, ← mul_assoc, ← sq, h.2.1]

/-- Any generalized Drazin inverse $x$ of $a$ has quasinilpotent defect $a - a^2 x$. -/
theorem IsGeneralizedDrazinInverseOf.isQuasinilpotent_sub_sq_mul {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : IsQuasinilpotent (a - a ^ 2 * x) := by
  have heq : a - a ^ 2 * x = a - a * x * a := by
    calc a - a ^ 2 * x = a - a * (a * x) := by rw [sq, mul_assoc]
      _ = a - a * (x * a) := by rw [h.1.eq]
      _ = a - a * x * a := by rw [mul_assoc]
  rw [heq]; exact h.2.2

/-- Any generalized Drazin inverse $x$ of $a$ has quasinilpotent defect $a x a - a$. -/
theorem IsGeneralizedDrazinInverseOf.isQuasinilpotent_mul_self_sub {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : IsQuasinilpotent (a * x * a - a) := by
  simpa [neg_sub] using h.2.2.neg

/-- An element $a \in A$ is *generalized Drazin invertible* if it admits a generalized Drazin
inverse. -/
def IsGeneralizedDrazinInvertible (a : A) : Prop :=
  ∃ x : A, IsGeneralizedDrazinInverseOf a x

theorem isGeneralizedDrazinInvertible_def {a : A} :
    IsGeneralizedDrazinInvertible a ↔ ∃ x : A, IsGeneralizedDrazinInverseOf a x := Iff.rfl

theorem isGeneralizedDrazinInvertible_iff {a : A} :
    IsGeneralizedDrazinInvertible a ↔ ∃ x : A, IsGeneralizedDrazinInverseOf a x := Iff.rfl

/-- An element $x \in A$ is a *left generalized Drazin inverse* of $a \in A$ if $a x a = x a^2$,
$x^2 a = x$, and $a x a - a$ is quasinilpotent. -/
def IsLeftGeneralizedDrazinInverseOf (a x : A) : Prop :=
  a * x * a = x * a ^ 2 ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a * x * a - a)

theorem isLeftGeneralizedDrazinInverseOf_def {a x : A} :
    IsLeftGeneralizedDrazinInverseOf a x ↔
      a * x * a = x * a ^ 2 ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a * x * a - a) := Iff.rfl

theorem isLeftGeneralizedDrazinInverseOf_iff {a x : A} :
    IsLeftGeneralizedDrazinInverseOf a x ↔
      a * x * a = x * a ^ 2 ∧ x ^ 2 * a = x ∧ IsQuasinilpotent (a * x * a - a) := Iff.rfl

/-- Any left generalized Drazin inverse $x$ of $a$ satisfies $a x a = x a^2$. -/
theorem IsLeftGeneralizedDrazinInverseOf.mul_self_left {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : a * x * a = x * a ^ 2 := h.1

/-- Any left generalized Drazin inverse $x$ of $a$ satisfies $x^2 a = x$. -/
theorem IsLeftGeneralizedDrazinInverseOf.sq_mul {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : x ^ 2 * a = x := h.2.1

/-- Any left generalized Drazin inverse $x$ of $a$ has quasinilpotent defect $a x a - a$. -/
theorem IsLeftGeneralizedDrazinInverseOf.isQuasinilpotent {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : IsQuasinilpotent (a * x * a - a) := h.2.2

/-- Any left generalized Drazin inverse $x$ of $a$ has quasinilpotent defect $a - a x a$. -/
theorem IsLeftGeneralizedDrazinInverseOf.isQuasinilpotent_sub_mul_self {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : IsQuasinilpotent (a - a * x * a) := by
  simpa [neg_sub] using h.2.2.neg

/-- For a left generalized Drazin inverse $x$ of $a$, $x a$ is idempotent. -/
theorem IsLeftGeneralizedDrazinInverseOf.isIdempotentElem_mul {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : IsIdempotentElem (x * a) :=
  isIdempotentElem_mul_of_mul_self_left h.1 h.2.1

/-- For a left generalized Drazin inverse $x$ of $a$, $1 - x a$ is idempotent. -/
theorem IsLeftGeneralizedDrazinInverseOf.isIdempotentElem_one_sub_mul {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : IsIdempotentElem (1 - x * a) :=
  isIdempotentElem_one_sub_mul_of_mul_self_left h.1 h.2.1

/-- For a left generalized Drazin inverse $x$ of $a$, $a$ commutes with $1 - x a$. -/
theorem IsLeftGeneralizedDrazinInverseOf.commute_one_sub_mul {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : Commute a (1 - x * a) :=
  commute_one_sub_mul_of_mul_self_left h.1

/-- For a left generalized Drazin inverse $x$ of $a$, $x (1 - x a) = 0$. -/
theorem IsLeftGeneralizedDrazinInverseOf.mul_one_sub_mul_eq_zero {a x : A}
    (h : IsLeftGeneralizedDrazinInverseOf a x) : x * (1 - x * a) = 0 :=
  mul_one_sub_mul_eq_zero_of_mul_self_left h.2.1

/-- An element $y \in A$ is a *right generalized Drazin inverse* of $a \in A$ if $a y a = a^2 y$,
$a y^2 = y$, and $a y a - a$ is quasinilpotent. -/
def IsRightGeneralizedDrazinInverseOf (a y : A) : Prop :=
  a * y * a = a ^ 2 * y ∧ a * y ^ 2 = y ∧ IsQuasinilpotent (a * y * a - a)

theorem isRightGeneralizedDrazinInverseOf_def {a y : A} :
    IsRightGeneralizedDrazinInverseOf a y ↔
      a * y * a = a ^ 2 * y ∧ a * y ^ 2 = y ∧ IsQuasinilpotent (a * y * a - a) := Iff.rfl

theorem isRightGeneralizedDrazinInverseOf_iff {a y : A} :
    IsRightGeneralizedDrazinInverseOf a y ↔
      a * y * a = a ^ 2 * y ∧ a * y ^ 2 = y ∧ IsQuasinilpotent (a * y * a - a) := Iff.rfl

/-- Any right generalized Drazin inverse $y$ of $a$ satisfies $a y a = a^2 y$. -/
theorem IsRightGeneralizedDrazinInverseOf.mul_self_right {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : a * y * a = a ^ 2 * y := h.1

/-- Any right generalized Drazin inverse $y$ of $a$ satisfies $a y^2 = y$. -/
theorem IsRightGeneralizedDrazinInverseOf.mul_sq {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : a * y ^ 2 = y := h.2.1

/-- Any right generalized Drazin inverse $y$ of $a$ has quasinilpotent defect $a y a - a$. -/
theorem IsRightGeneralizedDrazinInverseOf.isQuasinilpotent {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : IsQuasinilpotent (a * y * a - a) := h.2.2

/-- Any right generalized Drazin inverse $y$ of $a$ has quasinilpotent defect $a - a y a$. -/
theorem IsRightGeneralizedDrazinInverseOf.isQuasinilpotent_sub_mul_self {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : IsQuasinilpotent (a - a * y * a) := by
  simpa [neg_sub] using h.2.2.neg

/-- For a right generalized Drazin inverse $y$ of $a$, $a y$ is idempotent. -/
theorem IsRightGeneralizedDrazinInverseOf.isIdempotentElem_mul {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : IsIdempotentElem (a * y) :=
  isIdempotentElem_mul_of_mul_self_right h.1 h.2.1

/-- For a right generalized Drazin inverse $y$ of $a$, $1 - a y$ is idempotent. -/
theorem IsRightGeneralizedDrazinInverseOf.isIdempotentElem_one_sub_mul {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : IsIdempotentElem (1 - a * y) :=
  isIdempotentElem_one_sub_mul_of_mul_self_right h.1 h.2.1

/-- For a right generalized Drazin inverse $y$ of $a$, $a$ commutes with $1 - a y$. -/
theorem IsRightGeneralizedDrazinInverseOf.commute_one_sub_mul {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : Commute a (1 - a * y) :=
  commute_one_sub_mul_of_mul_self_right h.1

/-- For a right generalized Drazin inverse $y$ of $a$, $(1 - a y) y = 0$. -/
theorem IsRightGeneralizedDrazinInverseOf.one_sub_mul_mul_eq_zero {a y : A}
    (h : IsRightGeneralizedDrazinInverseOf a y) : (1 - a * y) * y = 0 :=
  one_sub_mul_mul_eq_zero_of_mul_self_right h.2.1

/-- An element $a \in A$ is *left generalized Drazin invertible* if it admits a left generalized
Drazin inverse. -/
def IsLeftGeneralizedDrazinInvertible (a : A) : Prop :=
  ∃ x : A, IsLeftGeneralizedDrazinInverseOf a x

theorem isLeftGeneralizedDrazinInvertible_def {a : A} :
    IsLeftGeneralizedDrazinInvertible a ↔ ∃ x : A, IsLeftGeneralizedDrazinInverseOf a x := Iff.rfl

theorem isLeftGeneralizedDrazinInvertible_iff {a : A} :
    IsLeftGeneralizedDrazinInvertible a ↔ ∃ x : A, IsLeftGeneralizedDrazinInverseOf a x := Iff.rfl

/-- An element $a \in A$ is *right generalized Drazin invertible* if it admits a right generalized
Drazin inverse. -/
def IsRightGeneralizedDrazinInvertible (a : A) : Prop :=
  ∃ y : A, IsRightGeneralizedDrazinInverseOf a y

theorem isRightGeneralizedDrazinInvertible_def {a : A} :
    IsRightGeneralizedDrazinInvertible a ↔ ∃ y : A, IsRightGeneralizedDrazinInverseOf a y := Iff.rfl

theorem isRightGeneralizedDrazinInvertible_iff {a : A} :
    IsRightGeneralizedDrazinInvertible a ↔ ∃ y : A, IsRightGeneralizedDrazinInverseOf a y := Iff.rfl

/-- Every generalized Drazin inverse of $a$ is a left generalized Drazin inverse of $a$. -/
theorem IsGeneralizedDrazinInverseOf.isLeftGeneralizedDrazinInverseOf {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : IsLeftGeneralizedDrazinInverseOf a x :=
  ⟨by rw [h.1.eq, mul_assoc, ← sq], h.2.1, h.isQuasinilpotent_mul_self_sub⟩

/-- Every generalized Drazin inverse of $a$ is a right generalized Drazin inverse of $a$. -/
theorem IsGeneralizedDrazinInverseOf.isRightGeneralizedDrazinInverseOf {a x : A}
    (h : IsGeneralizedDrazinInverseOf a x) : IsRightGeneralizedDrazinInverseOf a x :=
  ⟨by rw [mul_assoc a x a, h.1.symm.eq, ← mul_assoc, ← sq],
    by rw [(h.1.pow_right 2).eq, h.2.1], h.isQuasinilpotent_mul_self_sub⟩

/-- Every generalized Drazin invertible element is left generalized Drazin invertible. -/
theorem IsGeneralizedDrazinInvertible.isLeftGeneralizedDrazinInvertible {a : A}
    (h : IsGeneralizedDrazinInvertible a) : IsLeftGeneralizedDrazinInvertible a :=
  let ⟨x, hx⟩ := h; ⟨x, hx.isLeftGeneralizedDrazinInverseOf⟩

/-- Every generalized Drazin invertible element is right generalized Drazin invertible. -/
theorem IsGeneralizedDrazinInvertible.isRightGeneralizedDrazinInvertible {a : A}
    (h : IsGeneralizedDrazinInvertible a) : IsRightGeneralizedDrazinInvertible a :=
  let ⟨x, hx⟩ := h; ⟨x, hx.isRightGeneralizedDrazinInverseOf⟩

/-- **Reduced characterization of left generalized Drazin invertibility**: $a \in A$ is left
generalized Drazin invertible iff there exists $b \in A$ with $a b a = b a^2$, $b a b = b$,
$b^2 a = b$, and $a b a - a$ quasinilpotent. -/
theorem isLeftGeneralizedDrazinInvertible_iff_exists_reduced {a : A} :
    IsLeftGeneralizedDrazinInvertible a ↔
      ∃ b : A, a * b * a = b * a ^ 2 ∧ b * a * b = b ∧ b ^ 2 * a = b ∧
        IsQuasinilpotent (a * b * a - a) := by
  constructor
  · rintro ⟨x, hx1, hx2, hx3⟩
    have hxa_idem : IsIdempotentElem (x * a) := isIdempotentElem_mul_of_mul_self_left hx1 hx2
    have hba : (x * a * x) * a = x * a := by
      calc (x * a * x) * a = x * (a * x * a) := by simp only [mul_assoc]
        _ = x * (x * a ^ 2) := by rw [hx1]
        _ = (x ^ 2 * a) * a := by rw [sq x, sq a]; simp only [mul_assoc]
        _ = x * a := by rw [hx2]
    refine ⟨x * a * x, ?_, ?_, ?_, ?_⟩
    · calc a * (x * a * x) * a = a * ((x * a * x) * a) := by simp only [mul_assoc]
        _ = a * (x * a) := by rw [hba]
        _ = x * a ^ 2 := by rw [← mul_assoc, hx1]
        _ = (x * a * x) * a ^ 2 := by rw [sq a, ← mul_assoc (x * a * x), hba, mul_assoc]
    · calc (x * a * x) * a * (x * a * x) = ((x * a) * (x * a)) * x := by
            rw [hba]; simp only [mul_assoc]
        _ = x * a * x := by rw [hxa_idem.eq]
    · calc (x * a * x) ^ 2 * a = (x * a * x) * ((x * a * x) * a) := by
            rw [sq]; simp only [mul_assoc]
        _ = x * a * (x ^ 2 * a) := by rw [hba, sq x]; simp only [mul_assoc]
        _ = x * a * x := by rw [hx2]
    · rwa [mul_assoc a (x * a * x) a, hba, ← mul_assoc a x a]
  · rintro ⟨b, hb1, _, hb3, hb4⟩
    exact ⟨b, hb1, hb3, hb4⟩

/-- **Reduced characterization of right generalized Drazin invertibility**: $a \in A$ is right
generalized Drazin invertible iff there exists $c \in A$ with $a c a = a^2 c$, $c a c = c$,
$a c^2 = c$, and $a c a - a$ quasinilpotent. -/
theorem isRightGeneralizedDrazinInvertible_iff_exists_reduced {a : A} :
    IsRightGeneralizedDrazinInvertible a ↔
      ∃ c : A, a * c * a = a ^ 2 * c ∧ c * a * c = c ∧ a * c ^ 2 = c ∧
        IsQuasinilpotent (a * c * a - a) := by
  constructor
  · rintro ⟨y, hy1, hy2, hy3⟩
    have hay_idem : IsIdempotentElem (a * y) := isIdempotentElem_mul_of_mul_self_right hy1 hy2
    have hac : a * (y * a * y) = a * y := by
      calc a * (y * a * y) = (a * y * a) * y := by simp only [mul_assoc]
        _ = (a ^ 2 * y) * y := by rw [hy1]
        _ = a * (a * y ^ 2) := by rw [sq a, sq y]; simp only [mul_assoc]
        _ = a * y := by rw [hy2]
    refine ⟨y * a * y, ?_, ?_, ?_, ?_⟩
    · calc a * (y * a * y) * a = (a * (y * a * y)) * a := rfl
        _ = a * y * a := by rw [hac]
        _ = a ^ 2 * y := hy1
        _ = a ^ 2 * (y * a * y) := by rw [sq a, mul_assoc a a (y * a * y), hac, ← mul_assoc]
    · calc (y * a * y) * a * (y * a * y) = y * ((a * y) * (a * y)) := by
            rw [mul_assoc (y * a * y) a (y * a * y), hac]; simp only [mul_assoc]
        _ = y * a * y := by rw [hay_idem.eq, ← mul_assoc]
    · calc a * (y * a * y) ^ 2 = (a * (y * a * y)) * (y * a * y) := by
            rw [sq]; simp only [mul_assoc]
        _ = (a * y ^ 2) * (a * y) := by rw [hac, sq y]; simp only [mul_assoc]
        _ = y * a * y := by rw [hy2, ← mul_assoc]
    · rwa [hac]
  · rintro ⟨c, hc1, _, hc3, hc4⟩
    exact ⟨c, hc1, hc3, hc4⟩

end Definitions

/-! ### 3. Intertwining uniqueness and two-sided equivalence in a normed ring -/

section NormedRingUniqueness

variable {A : Type*} [NormedRing A]

private lemma exists_tendsto_rpow_inv_nat {c : ℝ} (hc : 0 ≤ c) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ c ^ (n : ℝ)⁻¹) atTop (𝓝 L) := by
  rcases hc.eq_or_lt with rfl | hpos
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  · refine ⟨1, ?_⟩
    simpa [Function.comp_def] using
      ((Real.continuous_const_rpow hpos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat

/-- **Intertwining uniqueness (Koliha 1996; Drazin 2016)**: in a normed ring $A$, if $x$ is a left
generalized Drazin inverse of $a$, $y$ is a right generalized Drazin inverse of $b$, and
$a z = z b$, then $x z = z y$. -/
theorem IsLeftGeneralizedDrazinInverseOf.mul_eq_mul_of_intertwine {a b x y z : A}
    (hx : IsLeftGeneralizedDrazinInverseOf a x) (hy : IsRightGeneralizedDrazinInverseOf b y)
    (hz : a * z = z * b) : x * z = z * y := by
  have hpow_z : ∀ k : ℕ, a ^ k * z = z * b ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, hz, mul_assoc]
  have hdiff : ∀ n : ℕ, 1 ≤ n →
      x * z - z * y =
        x ^ (n + 1) * z * (b - b * y * b) ^ n -
          (-1 : A) ^ n * (a * x * a - a) ^ n * z * y ^ (n + 1) := by
    intro n hn
    have hbn : b ^ n = b ^ (n + 1) * y + (b - b * y * b) ^ n := by
      rw [sub_mul_self_pow_eq_of_mul_self_right hy.1 hy.2.1 hn, add_sub_cancel]
    have han : a ^ n = x * a ^ (n + 1) + (-1 : A) ^ n * (a * x * a - a) ^ n := by
      have hm1 : (-1 : A) ^ n * (-1 : A) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hmul : (-1 : A) ^ n * (a * x * a - a) ^ n = a ^ n - x * a ^ (n + 1) := by
        rw [mul_self_sub_pow_eq_of_mul_self_left hx.1 hx.2.1 hn, ← mul_assoc, hm1, one_mul]
      rw [hmul, add_sub_cancel]
    have hxz : x * z = x * a * z * y + x ^ (n + 1) * z * (b - b * y * b) ^ n := by
      calc x * z = x ^ (n + 1) * (a ^ n * z) := by
            rw [← mul_assoc, pow_succ_mul_pow_eq_of_mul_self_left hx.2.1 n]
        _ = x ^ (n + 1) * z * b ^ n := by rw [hpow_z n, mul_assoc]
        _ = x ^ (n + 1) * z * (b ^ (n + 1) * y + (b - b * y * b) ^ n) := by rw [hbn]
        _ = (x ^ (n + 1) * (z * b ^ (n + 1))) * y + x ^ (n + 1) * z * (b - b * y * b) ^ n := by
            rw [mul_add]; simp only [mul_assoc]
        _ = x * a * z * y + x ^ (n + 1) * z * (b - b * y * b) ^ n := by
            rw [← hpow_z (n + 1), ← mul_assoc (x ^ (n + 1)),
              pow_succ_mul_pow_succ_eq_of_mul_self_left hx.2.1 n]
    have hzy : z * y = x * a * z * y + (-1 : A) ^ n * (a * x * a - a) ^ n * z * y ^ (n + 1) := by
      calc z * y = (z * b ^ n) * y ^ (n + 1) := by
            rw [mul_assoc, pow_mul_pow_succ_eq_of_mul_self_right hy.2.1 n]
        _ = a ^ n * z * y ^ (n + 1) := by rw [← hpow_z n]
        _ = (x * a ^ (n + 1) + (-1 : A) ^ n * (a * x * a - a) ^ n) * z * y ^ (n + 1) := by
            rw [han]
        _ = x * (a ^ (n + 1) * z) * y ^ (n + 1) +
              (-1 : A) ^ n * (a * x * a - a) ^ n * z * y ^ (n + 1) := by
            rw [add_mul, add_mul]; simp only [mul_assoc]
        _ = x * a * z * y + (-1 : A) ^ n * (a * x * a - a) ^ n * z * y ^ (n + 1) := by
            have hmain : x * (a ^ (n + 1) * z) * y ^ (n + 1) = x * a * z * y := by
              calc x * (a ^ (n + 1) * z) * y ^ (n + 1)
                  = x * z * (b ^ (n + 1) * y ^ (n + 1)) := by
                    rw [hpow_z (n + 1)]; simp only [mul_assoc]
                _ = (x * (z * b)) * y := by
                    rw [pow_succ_mul_pow_succ_eq_of_mul_self_right hy.2.1 n]; simp only [mul_assoc]
                _ = x * a * z * y := by rw [← hz]; simp only [mul_assoc]
            rw [hmain]
    rw [hxz, hzy, add_sub_add_left_eq_sub]
  set T₁ : ℕ → ℝ := fun n ↦ ‖x‖ ^ (n + 1) * ‖z‖ * ‖(b - b * y * b) ^ n‖
  set T₂ : ℕ → ℝ := fun n ↦ ‖(-1 : A)‖ ^ n * ‖(a * x * a - a) ^ n‖ * ‖z‖ * ‖y‖ ^ (n + 1)
  obtain ⟨L₁, hL₁⟩ := exists_tendsto_rpow_inv_nat (mul_nonneg (norm_nonneg x) (norm_nonneg z))
  obtain ⟨L₂, hL₂⟩ := exists_tendsto_rpow_inv_nat (mul_nonneg (norm_nonneg z) (norm_nonneg y))
  have hT₁_rpow : Tendsto (fun n : ℕ ↦ T₁ n ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((‖x‖ * ‖z‖) ^ (n : ℝ)⁻¹ * ‖x‖) * ‖(b - b * y * b) ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (hL₁.mul_const ‖x‖).mul hy.isQuasinilpotent_sub_mul_self.tendsto_norm_pow_rpow
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hrew : T₁ n = ((‖x‖ * ‖z‖) * ‖x‖ ^ n) * ‖(b - b * y * b) ^ n‖ := by
      dsimp only [T₁]; rw [pow_succ']; ring
    rw [hrew, Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg x) n))
      (norm_nonneg _), Real.mul_rpow (by positivity) (pow_nonneg (norm_nonneg x) n),
      ← Real.rpow_natCast ‖x‖ n, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hn,
      Real.rpow_one]
  have hT₂_rpow : Tendsto (fun n : ℕ ↦ T₂ n ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((‖z‖ * ‖y‖) ^ (n : ℝ)⁻¹ * (‖(-1 : A)‖ * ‖y‖)) *
          ‖(a * x * a - a) ^ n‖ ^ (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (hL₂.mul_const (‖(-1 : A)‖ * ‖y‖)).mul hx.isQuasinilpotent.tendsto_norm_pow_rpow
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hbase : 0 ≤ ‖(-1 : A)‖ * ‖y‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrew : T₂ n = ((‖z‖ * ‖y‖) * (‖(-1 : A)‖ * ‖y‖) ^ n) * ‖(a * x * a - a) ^ n‖ := by
      dsimp only [T₂]; rw [pow_succ', mul_pow]; ring
    rw [hrew, Real.mul_rpow (mul_nonneg (by positivity) (pow_nonneg hbase n)) (norm_nonneg _),
      Real.mul_rpow (by positivity) (pow_nonneg hbase n)]
    conv_lhs =>
      rw [← Real.rpow_one (‖(-1 : A)‖ * ‖y‖), ← mul_inv_cancel₀ hn, Real.rpow_mul hbase,
        Real.rpow_natCast]
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ T₁ n + T₂ n) atTop (𝓝 0) := by
    simpa using (tendsto_zero_of_nonneg_of_tendsto_rpow_inv_nat (fun _ ↦ by positivity)
      hT₁_rpow).add (tendsto_zero_of_nonneg_of_tendsto_rpow_inv_nat (fun _ ↦ by positivity)
      hT₂_rpow)
  have hle : ∀ᶠ n : ℕ in atTop, ‖x * z - z * y‖ ≤ T₁ n + T₂ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [hdiff n hn]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
        (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_pow_le' _ hn1) (norm_nonneg _)) (norm_nonneg _)
    · calc ‖(-1 : A) ^ n * (a * x * a - a) ^ n * z * y ^ (n + 1)‖
          ≤ ‖(-1 : A) ^ n * (a * x * a - a) ^ n * z‖ * ‖y ^ (n + 1)‖ := norm_mul_le _ _
        _ ≤ (‖(-1 : A) ^ n * (a * x * a - a) ^ n‖ * ‖z‖) * ‖y ^ (n + 1)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ (‖(-1 : A) ^ n‖ * ‖(a * x * a - a) ^ n‖ * ‖z‖) * ‖y ^ (n + 1)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ ‖(-1 : A)‖ ^ n * ‖(a * x * a - a) ^ n‖ * ‖z‖ * ‖y‖ ^ (n + 1) := by
            gcongr
            · exact norm_pow_le' _ hn
            · exact norm_pow_le' _ hn1
  exact sub_eq_zero.mp
    (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tendsto hle))

/-- In a normed ring $A$, any left generalized Drazin inverse of $a$ equals any right generalized
Drazin inverse of $a$. -/
theorem IsLeftGeneralizedDrazinInverseOf.eq_of_isRightGeneralizedDrazinInverseOf {a x y : A}
    (hx : IsLeftGeneralizedDrazinInverseOf a x) (hy : IsRightGeneralizedDrazinInverseOf a y) :
    x = y := by
  simpa using hx.mul_eq_mul_of_intertwine hy (by simp : a * 1 = 1 * a)

/-- **Uniqueness of the generalized Drazin inverse**: in a normed ring $A$, any two generalized
Drazin inverses of $a$ are equal. -/
theorem IsGeneralizedDrazinInverseOf.unique {a x₁ x₂ : A}
    (h₁ : IsGeneralizedDrazinInverseOf a x₁) (h₂ : IsGeneralizedDrazinInverseOf a x₂) :
    x₁ = x₂ :=
  h₁.isLeftGeneralizedDrazinInverseOf.eq_of_isRightGeneralizedDrazinInverseOf
    h₂.isRightGeneralizedDrazinInverseOf

/-- In a normed ring $A$, if $a$ is right generalized Drazin invertible, then every left
generalized Drazin inverse of $a$ is a two-sided generalized Drazin inverse of $a$. -/
theorem IsLeftGeneralizedDrazinInverseOf.isGeneralizedDrazinInverseOf_of_right
    {a x : A} (hx : IsLeftGeneralizedDrazinInverseOf a x)
    (hr : IsRightGeneralizedDrazinInvertible a) : IsGeneralizedDrazinInverseOf a x := by
  obtain ⟨y, hy⟩ := hr
  have hxy : x = y := hx.eq_of_isRightGeneralizedDrazinInverseOf hy
  have hy' : IsRightGeneralizedDrazinInverseOf a x := hxy ▸ hy
  refine ⟨?_, hx.2.1, hx.isQuasinilpotent_sub_mul_self⟩
  rw [Commute, SemiconjBy]
  conv_lhs => rw [← hx.2.1]
  rw [← mul_assoc, hy'.2.1]

/-- **Two-sided characterization (Drazin 2016)**: an element $a$ of a normed ring $A$ is
generalized Drazin invertible iff it is both left and right generalized Drazin invertible. -/
theorem isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff {a : A} :
    IsLeftGeneralizedDrazinInvertible a ∧ IsRightGeneralizedDrazinInvertible a ↔
      IsGeneralizedDrazinInvertible a :=
  ⟨fun ⟨⟨x, hx⟩, hr⟩ ↦ ⟨x, hx.isGeneralizedDrazinInverseOf_of_right hr⟩,
    fun h ↦ ⟨h.isLeftGeneralizedDrazinInvertible, h.isRightGeneralizedDrazinInvertible⟩⟩

end NormedRingUniqueness

/-! ### 4. Concrete examples -/

section OneAndZeroWitnesses

variable {A : Type*} [SeminormedRing A]

/-- The identity element $1$ in a seminormed ring $A$ is generalized Drazin invertible. -/
theorem isGeneralizedDrazinInvertible_one : IsGeneralizedDrazinInvertible (1 : A) :=
  ⟨1, Commute.one_right 1, by simp, by simp⟩

/-- In a seminormed ring $A$, $0$ is its own generalized Drazin inverse. -/
theorem isGeneralizedDrazinInverseOf_zero : IsGeneralizedDrazinInverseOf (0 : A) 0 :=
  ⟨Commute.zero_right 0, by simp, by simp⟩

/-- The zero element $0$ in a seminormed ring $A$ is generalized Drazin invertible. -/
theorem isGeneralizedDrazinInvertible_zero : IsGeneralizedDrazinInvertible (0 : A) :=
  ⟨0, isGeneralizedDrazinInverseOf_zero⟩

end OneAndZeroWitnesses

end GeneralizedDrazin

section UpstreamDotMethods

open GeneralizedDrazin

variable {A : Type*} [SeminormedRing A]

/-- Every algebraic Drazin inverse in a seminormed ring is a generalized Drazin inverse. -/
theorem IsDrazinInverseOf.isGeneralizedDrazinInverseOf {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) : IsGeneralizedDrazinInverseOf a x :=
  ⟨h.1, by rw [sq, mul_assoc, h.1.symm.eq, ← mul_assoc, h.2.1],
    by simpa [neg_sub] using h.isNilpotent_mul_self_sub.isQuasinilpotent.neg⟩

/-- Every algebraically Drazin-invertible element in a seminormed ring is generalized Drazin
invertible. -/
theorem IsDrazinInvertible.isGeneralizedDrazinInvertible_ring {a : A}
    (ha : IsDrazinInvertible a) : IsGeneralizedDrazinInvertible a :=
  let ⟨x, _, hx⟩ := ha; ⟨x, hx.isGeneralizedDrazinInverseOf⟩

/-- In a seminormed ring $A$, $u^{-1}$ is the generalized Drazin inverse of any unit
$u \in A^\times$. -/
theorem Units.isGeneralizedDrazinInverseOf_inv (u : Aˣ) :
    IsGeneralizedDrazinInverseOf (u : A) (↑u⁻¹ : A) :=
  u.isDrazinInverseOf_inv.isGeneralizedDrazinInverseOf

/-- Every unit in a seminormed ring $A$ is generalized Drazin invertible. -/
theorem IsUnit.isGeneralizedDrazinInvertible {a : A} (ha : IsUnit a) :
    IsGeneralizedDrazinInvertible a :=
  ha.isDrazinInvertible.isGeneralizedDrazinInvertible_ring

/-- In a seminormed ring $A$, $0$ is the generalized Drazin inverse of any nilpotent element. -/
theorem IsNilpotent.isGeneralizedDrazinInverseOf_zero {a : A} (ha : IsNilpotent a) :
    IsGeneralizedDrazinInverseOf a 0 :=
  let ⟨_, hk⟩ := ha; (IsDrazinInverseOf.zero_of_pow_eq_zero hk).isGeneralizedDrazinInverseOf

/-- Every nilpotent element in a seminormed ring $A$ is generalized Drazin invertible. -/
theorem IsNilpotent.isGeneralizedDrazinInvertible {a : A} (ha : IsNilpotent a) :
    IsGeneralizedDrazinInvertible a :=
  ha.isDrazinInvertible.isGeneralizedDrazinInvertible_ring

/-- In a seminormed ring $A$, every idempotent $p$ is its own generalized Drazin inverse. -/
theorem IsIdempotentElem.isGeneralizedDrazinInverseOf_self {p : A} (hp : IsIdempotentElem p) :
    IsGeneralizedDrazinInverseOf p p :=
  hp.isDrazinInverseOf_self.isGeneralizedDrazinInverseOf

/-- Every idempotent in a seminormed ring $A$ is generalized Drazin invertible. -/
theorem IsIdempotentElem.isGeneralizedDrazinInvertible {p : A} (hp : IsIdempotentElem p) :
    IsGeneralizedDrazinInvertible p :=
  hp.isDrazinInvertible.isGeneralizedDrazinInvertible_ring

end UpstreamDotMethods

namespace ContinuousLinearMap

open GeneralizedDrazin

/-- Ring-theoretic generalized Drazin invertibility in $\mathcal{B}(X)$ agrees with spectral
direct-sum generalized Drazin invertibility
(`ContinuousLinearMap.IsGeneralizedDrazinInvertible`). -/
theorem isGeneralizedDrazinInvertible_clm_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (T : X →L[𝕜] X) :
    GeneralizedDrazin.IsGeneralizedDrazinInvertible T ↔ T.IsGeneralizedDrazinInvertible := by
  rw [GeneralizedDrazin.isGeneralizedDrazinInvertible_iff,
    isGeneralizedDrazinInvertible_iff_exists_kolihaInverse]
  refine ⟨fun ⟨S, hc, hS2T, hqn⟩ ↦ ⟨S, hc, ?_, ?_⟩, fun ⟨S, hc, hSTS, hqn⟩ ↦ ⟨S, hc, ?_, ?_⟩⟩
  · rwa [mul_assoc, hc.eq, ← mul_assoc, ← sq]
  · have heq : T - T ^ 2 * S = T - T * S * T := by
      rw [sq, mul_assoc T T S, hc.eq, ← mul_assoc T S T, hc.eq]
    rwa [heq]
  · rwa [sq, mul_assoc, hc.symm.eq, ← mul_assoc]
  · have heq : T - T * S * T = T - T ^ 2 * S := by
      rw [sq, mul_assoc T T S, hc.eq, ← mul_assoc T S T, hc.eq]
    rwa [heq]

/-- The nonzero nilpotent shear operator on `ℂ × ℂ` is left generalized Drazin invertible. -/
theorem isLeftGeneralizedDrazinInvertible_complexShear :
    IsLeftGeneralizedDrazinInvertible complexShear :=
  (isGeneralizedDrazinInvertible_clm_iff complexShear).mpr
    isGeneralizedDrazinInvertible_complexShear |>.isLeftGeneralizedDrazinInvertible

/-- The nonzero nilpotent shear operator on `ℂ × ℂ` is right generalized Drazin invertible. -/
theorem isRightGeneralizedDrazinInvertible_complexShear :
    IsRightGeneralizedDrazinInvertible complexShear :=
  (isGeneralizedDrazinInvertible_clm_iff complexShear).mpr
    isGeneralizedDrazinInvertible_complexShear |>.isRightGeneralizedDrazinInvertible

/-- `ContinuousLinearMap.reciprocalDiag` on `ℕ →ᵇ ℂ` cannot be simultaneously left and right
generalized Drazin invertible. -/
theorem not_isLeftGeneralizedDrazinInvertible_and_right_reciprocalDiag :
    ¬ (IsLeftGeneralizedDrazinInvertible reciprocalDiag ∧
      IsRightGeneralizedDrazinInvertible reciprocalDiag) := by
  rw [isLeftGeneralizedDrazinInvertible_and_isRightGeneralizedDrazinInvertible_iff,
    isGeneralizedDrazinInvertible_clm_iff]
  exact not_isGeneralizedDrazinInvertible_reciprocalDiag

end ContinuousLinearMap

end
