module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Complex-Coefficient Splitting Schemes

This file develops the algebraic, symmetry, unitarity, differentiation, order-condition,
and asymptotic local-error theory for operator splitting methods with complex coefficients
in complete normed `ℂ`-algebras, using only standard Lean axioms.

## Main Definitions

* `NumericalAnalysis.ComplexSplittingScheme`: an `s`-stage splitting scheme with complex
  coefficients `a : Fin s → ℂ` and `b : Fin (s + 1) → ℂ`.
* `NumericalAnalysis.ComplexSplittingScheme.eval`: the exponential product
  `exp (b_s h B) * exp (a_{s-1} h A) * ... * exp (a_0 h A) * exp (b_0 h B)`.
* `NumericalAnalysis.ComplexSplittingScheme.conj`, `scale`, `rev`, `compose`: algebraic
  transformations and composition of splitting schemes.
* `NumericalAnalysis.ComplexSplittingScheme.IsSymmetricConjugate`, `IsPalindromic`,
  `IsRealA`, `IsRealCoeffs`, `IsConsistent`, `IsPositiveRealPart`: structural predicates.
* `NumericalAnalysis.PairSplittingScheme` and `IsOrder1`–`IsOrder4`: pair-indexed
  splitting schemes and polynomial order conditions up to order four.
* `NumericalAnalysis.lieTrotterScheme`, `NumericalAnalysis.strangScheme`,
  `NumericalAnalysis.strangCompose3`, and `NumericalAnalysis.IsTripleCompOrder4`:
  classical low-order schemes and triple-composition fourth-order conditions.

## Main Results

* `NumericalAnalysis.ComplexSplittingScheme.eval_compose`: composition corresponds to
  operator product.
* `NumericalAnalysis.ComplexSplittingScheme.isSymmetricConjugate_compose_conj` and
  `isPalindromic_compose_conj`: duality between palindromic and symmetric-conjugate
  schemes under half-step composition with the complex conjugate.
* `NumericalAnalysis.ComplexSplittingScheme.eval_mul_eval_neg_of_isPalindromic` and
  `conj_eval_mul_eval_neg_of_isSymmetricConjugate`: time-reversibility and adjoint
  identities.
* `NumericalAnalysis.ComplexSplittingScheme.star_eval_eq_eval_neg_of_isSymmetricConjugate`
  and `eval_mem_unitary_of_isRealCoeffs`: adjoint and unitarity preservation for
  skew-adjoint generators.
* `NumericalAnalysis.ComplexSplittingScheme.hasDerivAt_eval_zero`: first-order derivative
  at zero time step.
* `NumericalAnalysis.strangCompose3_isOrder4_of_isTripleCompOrder4`: triple composition
  order-four criterion implies all fourth-order pair splitting conditions.
* `NumericalAnalysis.lieTrotter_isBigO_order1` and `NumericalAnalysis.strang_isBigO_order2`:
  asymptotic local-error bounds in any complete normed `ℂ`-algebra.

## References

* S. Blanes, F. Casas, A. Escorihuela-Tomàs, *Applying splitting methods with complex
  coefficients to the numerical integration of unitary problems*, arXiv:2104.02412 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Asymptotics

namespace NumericalAnalysis

/-! ### Section 1: Splitting Schemes, Operations, and Predicates -/

/-- An `s`-stage operator splitting scheme with complex coefficients, representing
`exp (b_s h B) * exp (a_{s-1} h A) * ... * exp (a_0 h A) * exp (b_0 h B)`. -/
@[ext]
structure ComplexSplittingScheme (s : ℕ) where
  /-- Coefficients multiplying the generator `A`. -/
  a : Fin s → ℂ
  /-- Coefficients multiplying the generator `B`. -/
  b : Fin (s + 1) → ℂ

namespace ComplexSplittingScheme

variable {s t : ℕ}

/-- Evaluate a complex splitting scheme on generators `A, B` in a normed `ℂ`-algebra
at step size `h : ℂ`. -/
def eval {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme s) (A B : R) (h : ℂ) : R :=
  (List.finRange s).foldl
    (fun acc j ↦
      NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc)
    (NormedSpace.exp ((S.b 0 * h) • B))

/-- Definitional unfolding of `ComplexSplittingScheme.eval`. -/
theorem eval_def {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme s) (A B : R) (h : ℂ) :
    S.eval A B h =
      (List.finRange s).foldl
        (fun acc j ↦
          NormedSpace.exp ((S.b j.succ * h) • B) * NormedSpace.exp ((S.a j * h) • A) * acc)
        (NormedSpace.exp ((S.b 0 * h) • B)) :=
  rfl

/-- Complex conjugate of a splitting scheme. -/
def conj (S : ComplexSplittingScheme s) : ComplexSplittingScheme s where
  a j := star (S.a j)
  b j := star (S.b j)

/-- Definitional unfolding of `ComplexSplittingScheme.conj`. -/
theorem conj_def (S : ComplexSplittingScheme s) :
    S.conj = ⟨fun j ↦ star (S.a j), fun j ↦ star (S.b j)⟩ :=
  rfl

/-- The `a`-coefficients of `S.conj`. -/
@[simp]
theorem conj_a (S : ComplexSplittingScheme s) (j : Fin s) : S.conj.a j = star (S.a j) :=
  rfl

/-- The `b`-coefficients of `S.conj`. -/
@[simp]
theorem conj_b (S : ComplexSplittingScheme s) (j : Fin (s + 1)) : S.conj.b j = star (S.b j) :=
  rfl

/-- Conjugation is an involution on splitting schemes. -/
@[simp]
theorem conj_conj (S : ComplexSplittingScheme s) : S.conj.conj = S := by
  ext j <;> simp

/-- Rescale all coefficients of a splitting scheme by a complex factor `c`. -/
def scale (c : ℂ) (S : ComplexSplittingScheme s) : ComplexSplittingScheme s where
  a j := c * S.a j
  b j := c * S.b j

/-- Definitional unfolding of `ComplexSplittingScheme.scale`. -/
theorem scale_def (c : ℂ) (S : ComplexSplittingScheme s) :
    S.scale c = ⟨fun j ↦ c * S.a j, fun j ↦ c * S.b j⟩ :=
  rfl

/-- The `a`-coefficients of `S.scale c`. -/
@[simp]
theorem scale_a (c : ℂ) (S : ComplexSplittingScheme s) (j : Fin s) :
    (S.scale c).a j = c * S.a j :=
  rfl

/-- The `b`-coefficients of `S.scale c`. -/
@[simp]
theorem scale_b (c : ℂ) (S : ComplexSplittingScheme s) (j : Fin (s + 1)) :
    (S.scale c).b j = c * S.b j :=
  rfl

/-- Scaling by `1` leaves a splitting scheme unchanged. -/
@[simp]
theorem scale_one (S : ComplexSplittingScheme s) : S.scale 1 = S := by
  ext j <;> simp

/-- Nested scaling multiplies the scaling factors. -/
@[simp]
theorem scale_mul (c₁ c₂ : ℂ) (S : ComplexSplittingScheme s) :
    (S.scale c₂).scale c₁ = S.scale (c₁ * c₂) := by
  ext j <;> simp [mul_assoc]

/-- Reverse the stage order of a splitting scheme. -/
def rev (S : ComplexSplittingScheme s) : ComplexSplittingScheme s where
  a j := S.a j.rev
  b j := S.b j.rev

/-- Definitional unfolding of `ComplexSplittingScheme.rev`. -/
theorem rev_def (S : ComplexSplittingScheme s) :
    S.rev = ⟨fun j ↦ S.a j.rev, fun j ↦ S.b j.rev⟩ :=
  rfl

/-- The `a`-coefficients of `S.rev`. -/
@[simp]
theorem rev_a (S : ComplexSplittingScheme s) (j : Fin s) : S.rev.a j = S.a j.rev :=
  rfl

/-- The `b`-coefficients of `S.rev`. -/
@[simp]
theorem rev_b (S : ComplexSplittingScheme s) (j : Fin (s + 1)) : S.rev.b j = S.b j.rev :=
  rfl

/-- Stage reversal is an involution. -/
@[simp]
theorem rev_rev (S : ComplexSplittingScheme s) : S.rev.rev = S := by
  ext j <;> simp

/-- Stage reversal commutes with complex conjugation. -/
theorem rev_conj (S : ComplexSplittingScheme s) : S.conj.rev = S.rev.conj := by
  ext j <;> simp

/-- A splitting scheme is symmetric-conjugate if reversing its coefficients yields their
complex conjugates. -/
def IsSymmetricConjugate (S : ComplexSplittingScheme s) : Prop :=
  (∀ j, S.a j.rev = star (S.a j)) ∧ (∀ j, S.b j.rev = star (S.b j))

/-- Definitional unfolding of `IsSymmetricConjugate`. -/
theorem isSymmetricConjugate_def (S : ComplexSplittingScheme s) :
    S.IsSymmetricConjugate =
      ((∀ j, S.a j.rev = star (S.a j)) ∧ (∀ j, S.b j.rev = star (S.b j))) :=
  rfl

/-- Equivalence characterization of `IsSymmetricConjugate`. -/
@[simp]
theorem isSymmetricConjugate_iff (S : ComplexSplittingScheme s) :
    S.IsSymmetricConjugate ↔
      (∀ j, S.a j.rev = star (S.a j)) ∧ (∀ j, S.b j.rev = star (S.b j)) :=
  Iff.rfl

/-- A symmetric-conjugate scheme satisfies `S.rev = S.conj`. -/
theorem rev_eq_conj_of_isSymmetricConjugate {S : ComplexSplittingScheme s}
    (hS : S.IsSymmetricConjugate) : S.rev = S.conj := by
  ext j
  · exact hS.1 j
  · exact hS.2 j

/-- A splitting scheme is palindromic if reversing its coefficients leaves it invariant. -/
def IsPalindromic (S : ComplexSplittingScheme s) : Prop :=
  (∀ j, S.a j.rev = S.a j) ∧ (∀ j, S.b j.rev = S.b j)

/-- Definitional unfolding of `IsPalindromic`. -/
theorem isPalindromic_def (S : ComplexSplittingScheme s) :
    S.IsPalindromic = ((∀ j, S.a j.rev = S.a j) ∧ (∀ j, S.b j.rev = S.b j)) :=
  rfl

/-- Equivalence characterization of `IsPalindromic`. -/
@[simp]
theorem isPalindromic_iff (S : ComplexSplittingScheme s) :
    S.IsPalindromic ↔ (∀ j, S.a j.rev = S.a j) ∧ (∀ j, S.b j.rev = S.b j) :=
  Iff.rfl

/-- A palindromic scheme satisfies `S.rev = S`. -/
theorem rev_eq_self_of_isPalindromic {S : ComplexSplittingScheme s} (hS : S.IsPalindromic) :
    S.rev = S := by
  ext j
  · exact hS.1 j
  · exact hS.2 j

/-- All `A`-coefficients of the splitting scheme are real. -/
def IsRealA (S : ComplexSplittingScheme s) : Prop :=
  ∀ j, (S.a j).im = 0

/-- Definitional unfolding of `IsRealA`. -/
theorem isRealA_def (S : ComplexSplittingScheme s) :
    S.IsRealA = (∀ j, (S.a j).im = 0) :=
  rfl

/-- Equivalence characterization of `IsRealA`. -/
@[simp]
theorem isRealA_iff (S : ComplexSplittingScheme s) :
    S.IsRealA ↔ ∀ j, (S.a j).im = 0 :=
  Iff.rfl

/-- All coefficients of the splitting scheme are real. -/
def IsRealCoeffs (S : ComplexSplittingScheme s) : Prop :=
  (∀ j, (S.a j).im = 0) ∧ (∀ j, (S.b j).im = 0)

/-- Definitional unfolding of `IsRealCoeffs`. -/
theorem isRealCoeffs_def (S : ComplexSplittingScheme s) :
    S.IsRealCoeffs = ((∀ j, (S.a j).im = 0) ∧ (∀ j, (S.b j).im = 0)) :=
  rfl

/-- Equivalence characterization of `IsRealCoeffs`. -/
@[simp]
theorem isRealCoeffs_iff (S : ComplexSplittingScheme s) :
    S.IsRealCoeffs ↔ (∀ j, (S.a j).im = 0) ∧ (∀ j, (S.b j).im = 0) :=
  Iff.rfl

/-- A scheme with real coefficients is fixed by complex conjugation. -/
theorem conj_eq_self_of_isRealCoeffs {S : ComplexSplittingScheme s} (hS : S.IsRealCoeffs) :
    S.conj = S := by
  ext j
  · exact Complex.ext rfl (by simp [hS.1 j])
  · exact Complex.ext rfl (by simp [hS.2 j])

/-- First-order consistency: both coefficient families sum to `1`. -/
def IsConsistent (S : ComplexSplittingScheme s) : Prop :=
  (∑ j, S.a j = 1) ∧ (∑ j, S.b j = 1)

/-- Definitional unfolding of `IsConsistent`. -/
theorem isConsistent_def (S : ComplexSplittingScheme s) :
    S.IsConsistent = ((∑ j, S.a j = 1) ∧ (∑ j, S.b j = 1)) :=
  rfl

/-- Equivalence characterization of `IsConsistent`. -/
@[simp]
theorem isConsistent_iff (S : ComplexSplittingScheme s) :
    S.IsConsistent ↔ (∑ j, S.a j = 1) ∧ (∑ j, S.b j = 1) :=
  Iff.rfl

/-- All coefficients of the splitting scheme have strictly positive real part. -/
def IsPositiveRealPart (S : ComplexSplittingScheme s) : Prop :=
  (∀ j, 0 < (S.a j).re) ∧ (∀ j, 0 < (S.b j).re)

/-- Definitional unfolding of `IsPositiveRealPart`. -/
theorem isPositiveRealPart_def (S : ComplexSplittingScheme s) :
    S.IsPositiveRealPart = ((∀ j, 0 < (S.a j).re) ∧ (∀ j, 0 < (S.b j).re)) :=
  rfl

/-- Equivalence characterization of `IsPositiveRealPart`. -/
@[simp]
theorem isPositiveRealPart_iff (S : ComplexSplittingScheme s) :
    S.IsPositiveRealPart ↔ (∀ j, 0 < (S.a j).re) ∧ (∀ j, 0 < (S.b j).re) :=
  Iff.rfl

/-- Compose two splitting schemes `S` (applied second) and `T` (applied first), fusing the
adjacent boundary `B`-stages `T.b (Fin.last t)` and `S.b 0`. -/
def compose (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t) :
    ComplexSplittingScheme (t + s) where
  a j :=
    if h : j.val < t then T.a ⟨j.val, h⟩
    else S.a ⟨j.val - t, by omega⟩
  b j :=
    if hlt : j.val < t then T.b ⟨j.val, by omega⟩
    else if _heq : j.val = t then T.b (Fin.last t) + S.b 0
    else S.b ⟨j.val - t, by omega⟩

/-- Definitional unfolding of `ComplexSplittingScheme.compose`. -/
theorem compose_def (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t) :
    S.compose T =
      ⟨fun j ↦ if h : j.val < t then T.a ⟨j.val, h⟩ else S.a ⟨j.val - t, by omega⟩,
       fun j ↦ if hlt : j.val < t then T.b ⟨j.val, by omega⟩
         else if _heq : j.val = t then T.b (Fin.last t) + S.b 0
         else S.b ⟨j.val - t, by omega⟩⟩ :=
  rfl

/-- Value of `(S.compose T).a` on indices belonging to `T`. -/
@[simp]
theorem compose_a_lt (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t)
    (j : Fin (t + s)) (hj : j.val < t) : (S.compose T).a j = T.a ⟨j.val, hj⟩ := by
  rw [compose]
  exact dite_eq_left hj

/-- Value of `(S.compose T).a` on indices belonging to `S`. -/
@[simp]
theorem compose_a_ge (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t)
    (j : Fin (t + s)) (hj : t ≤ j.val) :
    (S.compose T).a j = S.a ⟨j.val - t, by omega⟩ := by
  rw [compose]
  exact dite_eq_right (not_lt.mpr hj)

/-- Value of `(S.compose T).b` strictly before the fusion index `t`. -/
@[simp]
theorem compose_b_lt (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t)
    (j : Fin (t + s + 1)) (hj : j.val < t) :
    (S.compose T).b j = T.b ⟨j.val, by omega⟩ := by
  rw [compose]
  exact dite_eq_left hj

/-- Value of `(S.compose T).b` at the fusion index `t`. -/
@[simp]
theorem compose_b_eq (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t)
    (j : Fin (t + s + 1)) (hj : j.val = t) :
    (S.compose T).b j = T.b (Fin.last t) + S.b 0 := by
  simp [compose, hj]

/-- Value of `(S.compose T).b` strictly after the fusion index `t`. -/
@[simp]
theorem compose_b_gt (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t)
    (j : Fin (t + s + 1)) (hj : t < j.val) :
    (S.compose T).b j = S.b ⟨j.val - t, by omega⟩ := by
  have h1 : ¬ j.val < t := by omega
  have h2 : j.val ≠ t := by omega
  simp [compose, h1, h2]

/-! ### Section 2: Structural Identities for `eval` and Symmetries -/

private lemma foldl_mul_left {α R : Type*} [Monoid R] (f : α → R) (l : List α) (acc : R) :
    l.foldl (fun x j ↦ f j * x) acc = l.foldl (fun x j ↦ f j * x) 1 * acc := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (f a * acc), ih (f a), mul_assoc]

private def init (S : ComplexSplittingScheme (s + 1)) : ComplexSplittingScheme s where
  a j := S.a j.castSucc
  b j := S.b j.castSucc

private def tail (S : ComplexSplittingScheme (s + 1)) : ComplexSplittingScheme s where
  a j := S.a j.succ
  b j := S.b j.succ

private lemma eval_zero_stages {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme 0) (A B : R) (h : ℂ) :
    S.eval A B h = NormedSpace.exp ((S.b 0 * h) • B) := by
  simp [eval]

private lemma eval_succ_left {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme (s + 1)) (A B : R) (h : ℂ) :
    S.eval A B h =
      NormedSpace.exp ((S.b (Fin.last (s + 1)) * h) • B) *
        NormedSpace.exp ((S.a (Fin.last s) * h) • A) * S.init.eval A B h := by
  simp only [eval, List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.foldl_map]
  rfl

private lemma eval_succ_right {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme (s + 1)) (A B : R) (h : ℂ) :
    S.eval A B h =
      S.tail.eval A B h *
        NormedSpace.exp ((S.a 0 * h) • A) * NormedSpace.exp ((S.b 0 * h) • B) := by
  simp only [eval, List.finRange_succ, List.foldl_cons, List.foldl_map]
  let f : Fin s → R := fun j ↦
    NormedSpace.exp ((S.b j.succ.succ * h) • B) * NormedSpace.exp ((S.a j.succ * h) • A)
  change (List.finRange s).foldl (fun acc j ↦ f j * acc)
      (NormedSpace.exp ((S.b (0 : Fin (s + 1)).succ * h) • B) *
        NormedSpace.exp ((S.a 0 * h) • A) * NormedSpace.exp ((S.b 0 * h) • B)) =
    (List.finRange s).foldl (fun acc j ↦ f j * acc)
      (NormedSpace.exp ((S.b (0 : Fin (s + 1)).succ * h) • B)) *
        NormedSpace.exp ((S.a 0 * h) • A) * NormedSpace.exp ((S.b 0 * h) • B)
  rw [foldl_mul_left f (List.finRange s)]
  conv_rhs => rw [foldl_mul_left f (List.finRange s)]
  simp only [mul_assoc]

private lemma exp_smul_add {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (c₁ c₂ : ℂ) (X : R) :
    NormedSpace.exp (c₁ • X) * NormedSpace.exp (c₂ • X) =
      NormedSpace.exp ((c₁ + c₂) • X) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  rw [add_smul, ← NormedSpace.exp_add_of_commute]
  exact (Commute.refl X).smul_left c₁ |>.smul_right c₂

private lemma exp_smul_mul_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (c : ℂ) (X : R) :
    NormedSpace.exp (c • X) * NormedSpace.exp ((-c) • X) = 1 := by
  rw [exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Evaluating any splitting scheme at zero step size yields the identity. -/
@[simp]
theorem eval_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (S : ComplexSplittingScheme s) (A B : R) : S.eval A B 0 = 1 := by
  induction s with
  | zero => simp [eval_zero_stages]
  | succ k ih =>
    rw [eval_succ_left, ih]
    simp

/-- Scaling the scheme coefficients scales the time step. -/
theorem eval_scale {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (c : ℂ) (S : ComplexSplittingScheme s) (A B : R) (h : ℂ) :
    (S.scale c).eval A B h = S.eval A B (c * h) := by
  induction s with
  | zero =>
    simp [eval_zero_stages, scale, mul_assoc, mul_left_comm, mul_comm]
  | succ k ih =>
    rw [eval_succ_left, eval_succ_left]
    have hinit : (S.scale c).init = S.init.scale c := by
      ext j <;> rfl
    rw [hinit, ih]
    simp only [scale_a, scale_b]
    ring_nf

private lemma eval_compose_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (S : ComplexSplittingScheme 0) (T : ComplexSplittingScheme t) (A B : R) (h : ℂ) :
    (S.compose T).eval A B h = S.eval A B h * T.eval A B h := by
  cases t with
  | zero =>
    rw [eval_zero_stages, eval_zero_stages, eval_zero_stages]
    have hb : (S.compose T).b 0 = T.b 0 + S.b 0 := compose_b_eq S T 0 rfl
    rw [hb, add_comm (T.b 0), add_mul, ← exp_smul_add]
  | succ m =>
    rw [eval_succ_left (S.compose T), eval_zero_stages S, eval_succ_left T]
    have hinit : (S.compose T).init = T.init := by
      ext j
      · exact compose_a_lt S T j.castSucc (Nat.lt_succ_of_lt j.isLt)
      · exact compose_b_lt S T j.castSucc j.isLt
    have ha : (S.compose T).a (Fin.last m) = T.a (Fin.last m) :=
      compose_a_lt S T (Fin.last m) (Nat.lt_succ_self m)
    have hb : (S.compose T).b (Fin.last (m + 1)) = T.b (Fin.last (m + 1)) + S.b 0 :=
      compose_b_eq S T (Fin.last (m + 1)) rfl
    rw [hinit, ha, hb, add_comm (T.b (Fin.last (m + 1))), add_mul, ← exp_smul_add]
    simp only [mul_assoc]

/-- Evaluating a composed scheme equals the product of the evaluations. -/
theorem eval_compose {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (S : ComplexSplittingScheme s) (T : ComplexSplittingScheme t) (A B : R) (h : ℂ) :
    (S.compose T).eval A B h = S.eval A B h * T.eval A B h := by
  induction s with
  | zero => exact eval_compose_zero S T A B h
  | succ k ih =>
    rw [eval_succ_left (S.compose T), eval_succ_left S]
    have hinit : (S.compose T).init = S.init.compose T := by
      ext j
      · by_cases hj : j.val < t
        · simp [init, hj]
        · have hge : t ≤ j.val := not_lt.mp hj
          change (S.compose T).a j.castSucc = (S.init.compose T).a j
          rw [compose_a_ge S T j.castSucc hge, compose_a_ge S.init T j hge]
          rfl
      · by_cases hlt : j.val < t
        · simp [init, hlt]
        · by_cases heq : j.val = t
          · simp [init, heq]
          · have hgt : t < j.val := by omega
            change (S.compose T).b j.castSucc = (S.init.compose T).b j
            rw [compose_b_gt S T j.castSucc hgt, compose_b_gt S.init T j hgt]
            rfl
    have ha : (S.compose T).a (Fin.last (t + k)) = S.a (Fin.last k) := by
      rw [compose_a_ge S T (Fin.last (t + k)) (Nat.le_add_right t k)]
      congr 1
      ext
      simp
    have hb : (S.compose T).b (Fin.last (t + k + 1)) = S.b (Fin.last (k + 1)) := by
      rw [compose_b_gt S T (Fin.last (t + k + 1)) (by simp)]
      congr 1
      ext
      simp
      omega
    change NormedSpace.exp (((S.compose T).b (Fin.last (t + k + 1)) * h) • B) *
        NormedSpace.exp (((S.compose T).a (Fin.last (t + k)) * h) • A) *
        (S.compose T).init.eval A B h =
      NormedSpace.exp ((S.b (Fin.last (k + 1)) * h) • B) *
        NormedSpace.exp ((S.a (Fin.last k) * h) • A) * S.init.eval A B h * T.eval A B h
    rw [hinit, ha, hb, ih]
    simp only [mul_assoc]

/-- Composing a palindromic scheme at half step with its complex conjugate produces a
symmetric-conjugate scheme. -/
theorem isSymmetricConjugate_compose_conj {S : ComplexSplittingScheme s}
    (hS : S.IsPalindromic) :
    ((S.scale (1 / 2 : ℂ)).compose (S.conj.scale (1 / 2 : ℂ))).IsSymmetricConjugate := by
  constructor
  · intro j
    by_cases hj : j.val < s
    · have hrev : s ≤ j.rev.val := by simp [Fin.val_rev]; omega
      rw [compose_a_lt _ _ _ hj, compose_a_ge _ _ _ hrev]
      simp only [scale_a, conj_a, star_mul', star_div₀, star_one, star_ofNat, star_star]
      have hidx : (⟨j.rev.val - s, by omega⟩ : Fin s) = (⟨j.val, hj⟩ : Fin s).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.1, mul_comm]
    · have hge : s ≤ j.val := not_lt.mp hj
      have hrev : j.rev.val < s := by simp [Fin.val_rev]; omega
      rw [compose_a_ge _ _ _ hge, compose_a_lt _ _ _ hrev]
      simp only [scale_a, conj_a, star_mul', star_div₀, star_one, star_ofNat]
      have hidx : (⟨j.rev.val, hrev⟩ : Fin s) = (⟨j.val - s, by omega⟩ : Fin s).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.1, mul_comm]
  · intro j
    by_cases hlt : j.val < s
    · have hrev : s < j.rev.val := by simp [Fin.val_rev]; omega
      rw [compose_b_lt _ _ _ hlt, compose_b_gt _ _ _ hrev]
      simp only [scale_b, conj_b, star_mul', star_div₀, star_one, star_ofNat, star_star]
      have hidx : (⟨j.rev.val - s, by omega⟩ : Fin (s + 1)) =
          (⟨j.val, by omega⟩ : Fin (s + 1)).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.2, mul_comm]
    · by_cases heq : j.val = s
      · have hrev : j.rev.val = s := by simp [Fin.val_rev, heq]
        rw [compose_b_eq _ _ _ heq, compose_b_eq _ _ _ hrev]
        have hlast : S.b (Fin.last s) = S.b 0 := by
          have h0 := hS.2 0
          simpa using h0
        simp only [scale_b, conj_b, hlast, star_add, star_mul', star_div₀, star_one, star_ofNat,
          star_star]
        ring
      · have hgt : s < j.val := by omega
        have hrev : j.rev.val < s := by simp [Fin.val_rev]; omega
        rw [compose_b_gt _ _ _ hgt, compose_b_lt _ _ _ hrev]
        simp only [scale_b, conj_b, star_mul', star_div₀, star_one, star_ofNat]
        have hidx : (⟨j.rev.val, by omega⟩ : Fin (s + 1)) =
            (⟨j.val - s, by omega⟩ : Fin (s + 1)).rev := by
          ext; simp [Fin.val_rev]; omega
        rw [hidx, hS.2, mul_comm]

/-- Composing a symmetric-conjugate scheme at half step with its complex conjugate produces
a palindromic scheme. -/
theorem isPalindromic_compose_conj {S : ComplexSplittingScheme s}
    (hS : S.IsSymmetricConjugate) :
    ((S.scale (1 / 2 : ℂ)).compose (S.conj.scale (1 / 2 : ℂ))).IsPalindromic := by
  constructor
  · intro j
    by_cases hj : j.val < s
    · have hrev : s ≤ j.rev.val := by simp [Fin.val_rev]; omega
      rw [compose_a_lt _ _ _ hj, compose_a_ge _ _ _ hrev]
      simp only [scale_a, conj_a]
      have hidx : (⟨j.rev.val - s, by omega⟩ : Fin s) = (⟨j.val, hj⟩ : Fin s).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.1]
    · have hge : s ≤ j.val := not_lt.mp hj
      have hrev : j.rev.val < s := by simp [Fin.val_rev]; omega
      rw [compose_a_ge _ _ _ hge, compose_a_lt _ _ _ hrev]
      simp only [scale_a, conj_a]
      have hidx : (⟨j.rev.val, hrev⟩ : Fin s) = (⟨j.val - s, by omega⟩ : Fin s).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.1, star_star]
  · intro j
    by_cases hlt : j.val < s
    · have hrev : s < j.rev.val := by simp [Fin.val_rev]; omega
      rw [compose_b_lt _ _ _ hlt, compose_b_gt _ _ _ hrev]
      simp only [scale_b, conj_b]
      have hidx : (⟨j.rev.val - s, by omega⟩ : Fin (s + 1)) =
          (⟨j.val, by omega⟩ : Fin (s + 1)).rev := by
        ext; simp [Fin.val_rev]; omega
      rw [hidx, hS.2]
    · by_cases heq : j.val = s
      · have hrev : j.rev.val = s := by simp [Fin.val_rev, heq]
        rw [compose_b_eq _ _ _ heq, compose_b_eq _ _ _ hrev]
      · have hgt : s < j.val := by omega
        have hrev : j.rev.val < s := by simp [Fin.val_rev]; omega
        rw [compose_b_gt _ _ _ hgt, compose_b_lt _ _ _ hrev]
        simp only [scale_b, conj_b]
        have hidx : (⟨j.rev.val, by omega⟩ : Fin (s + 1)) =
            (⟨j.val - s, by omega⟩ : Fin (s + 1)).rev := by
          ext; simp [Fin.val_rev]; omega
        rw [hidx, hS.2, star_star]

/-- Reversing the stages and negating the step size yields the right inverse of `S.eval`. -/
theorem eval_mul_rev_eval_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (S : ComplexSplittingScheme s) (A B : R) (h : ℂ) :
    S.eval A B h * S.rev.eval A B (-h) = 1 := by
  induction s with
  | zero =>
    rw [eval_zero_stages, eval_zero_stages]
    have hb : S.rev.b 0 = S.b 0 := by simp [rev]
    rw [hb, mul_neg]
    exact exp_smul_mul_neg (S.b 0 * h) B
  | succ k ih =>
    rw [eval_succ_right S, eval_succ_left S.rev]
    have hinit : S.rev.init = S.tail.rev := by
      ext j
      · simp only [init, tail, rev_a]
        congr 1
        ext
        simp [Fin.val_rev]
        omega
      · simp only [init, tail, rev_b]
        congr 1
        ext
        simp [Fin.val_rev]
        omega
    have ha : S.rev.a (Fin.last k) = S.a 0 := by simp [rev]
    have hb : S.rev.b (Fin.last (k + 1)) = S.b 0 := by simp [rev]
    rw [hinit, ha, hb, mul_neg, mul_neg]
    calc
      S.tail.eval A B h * NormedSpace.exp ((S.a 0 * h) • A) *
          NormedSpace.exp ((S.b 0 * h) • B) *
          (NormedSpace.exp ((-(S.b 0 * h)) • B) * NormedSpace.exp ((-(S.a 0 * h)) • A) *
            S.tail.rev.eval A B (-h))
        = S.tail.eval A B h * NormedSpace.exp ((S.a 0 * h) • A) *
            (NormedSpace.exp ((S.b 0 * h) • B) * NormedSpace.exp ((-(S.b 0 * h)) • B)) *
            NormedSpace.exp ((-(S.a 0 * h)) • A) * S.tail.rev.eval A B (-h) := by
          simp only [mul_assoc]
      _ = S.tail.eval A B h *
            (NormedSpace.exp ((S.a 0 * h) • A) * NormedSpace.exp ((-(S.a 0 * h)) • A)) *
            S.tail.rev.eval A B (-h) := by
          rw [exp_smul_mul_neg, mul_one]
          simp only [mul_assoc]
      _ = S.tail.eval A B h * S.tail.rev.eval A B (-h) := by
          rw [exp_smul_mul_neg, mul_one]
      _ = 1 := ih S.tail

/-- Reversing the stages and negating the step size yields the left inverse of `S.eval`. -/
theorem rev_eval_neg_mul_eval {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (S : ComplexSplittingScheme s) (A B : R) (h : ℂ) :
    S.rev.eval A B (-h) * S.eval A B h = 1 := by
  have h1 := eval_mul_rev_eval_neg S.rev A B (-h)
  simpa using h1

/-- A palindromic splitting scheme is time-reversible: `Ψ(h) * Ψ(-h) = 1` and
`Ψ(-h) * Ψ(h) = 1`. -/
theorem eval_mul_eval_neg_of_isPalindromic {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {S : ComplexSplittingScheme s} (hS : S.IsPalindromic)
    (A B : R) (h : ℂ) :
    S.eval A B h * S.eval A B (-h) = 1 ∧ S.eval A B (-h) * S.eval A B h = 1 := by
  have hrev : S.rev = S := rev_eq_self_of_isPalindromic hS
  constructor
  · simpa [hrev] using eval_mul_rev_eval_neg S A B h
  · simpa [hrev] using rev_eval_neg_mul_eval S A B h

/-- A symmetric-conjugate splitting scheme satisfies `Ψ̄(h) * Ψ(-h) = 1`. -/
theorem conj_eval_mul_eval_neg_of_isSymmetricConjugate {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {S : ComplexSplittingScheme s}
    (hS : S.IsSymmetricConjugate) (A B : R) (h : ℂ) :
    S.conj.eval A B h * S.eval A B (-h) = 1 := by
  have hrev : S.rev = S.conj := rev_eq_conj_of_isSymmetricConjugate hS
  have h1 := rev_eval_neg_mul_eval S A B (-h)
  simpa [hrev] using h1

private lemma star_exp_smul_skew {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [StarRing R] [ContinuousStar R] [StarModule ℂ R]
    {X : R} (hX : star X = -X) (c : ℂ) (h : ℝ) :
    star (NormedSpace.exp ((c * (h : ℂ)) • X)) =
      NormedSpace.exp ((star c * ((-h : ℝ) : ℂ)) • X) := by
  rw [NormedSpace.star_exp, star_smul, hX, smul_neg, ← neg_smul]
  congr 1
  simp [mul_neg]

/-- For skew-adjoint generators `A, B` and a real step size `h`, the adjoint of `S.eval A B h`
equals the evaluation of the reversed complex-conjugate scheme at `-h`. -/
theorem star_eval_eq_conj_rev_eval_neg {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [StarRing R] [ContinuousStar R] [StarModule ℂ R]
    (S : ComplexSplittingScheme s) {A B : R} (hA : star A = -A) (hB : star B = -B) (h : ℝ) :
    star (S.eval A B (h : ℂ)) = S.conj.rev.eval A B ((-h : ℝ) : ℂ) := by
  induction s with
  | zero =>
    rw [eval_zero_stages, eval_zero_stages]
    have hb : S.conj.rev.b 0 = star (S.b 0) := by simp [conj, rev]
    rw [hb]
    exact star_exp_smul_skew hB (S.b 0) h
  | succ k ih =>
    rw [eval_succ_left S, eval_succ_right S.conj.rev]
    have htail : S.conj.rev.tail = S.init.conj.rev := by
      ext j
      · simp only [init, tail, conj_a, rev_a]
        congr 2
        ext
        simp [Fin.val_rev]
      · simp only [init, tail, conj_b, rev_b]
        congr 2
        ext
        simp [Fin.val_rev]
    have ha : S.conj.rev.a 0 = star (S.a (Fin.last k)) := by simp [conj, rev]
    have hb : S.conj.rev.b 0 = star (S.b (Fin.last (k + 1))) := by simp [conj, rev]
    rw [star_mul, star_mul, ih S.init, star_exp_smul_skew hA, star_exp_smul_skew hB,
      htail, ha, hb, mul_assoc]

/-- For skew-adjoint generators `A, B`, real step size `h`, and a symmetric-conjugate scheme,
the adjoint of `Ψ(h)` equals `Ψ(-h)`. -/
theorem star_eval_eq_eval_neg_of_isSymmetricConjugate {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [StarRing R] [ContinuousStar R] [StarModule ℂ R]
    {S : ComplexSplittingScheme s} (hS : S.IsSymmetricConjugate)
    {A B : R} (hA : star A = -A) (hB : star B = -B) (h : ℝ) :
    star (S.eval A B (h : ℂ)) = S.eval A B ((-h : ℝ) : ℂ) := by
  rw [star_eval_eq_conj_rev_eval_neg S hA hB h, rev_conj, rev_eq_conj_of_isSymmetricConjugate hS,
    conj_conj]

/-- A splitting scheme with real coefficients preserves unitarity for skew-adjoint generators
and real step sizes. -/
theorem eval_mem_unitary_of_isRealCoeffs {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] [StarRing R] [ContinuousStar R] [StarModule ℂ R]
    {S : ComplexSplittingScheme s} (hS : S.IsRealCoeffs)
    {A B : R} (hA : star A = -A) (hB : star B = -B) (h : ℝ) :
    S.eval A B (h : ℂ) ∈ unitary R := by
  rw [Unitary.mem_iff]
  have hstar : star (S.eval A B (h : ℂ)) = S.rev.eval A B (-(h : ℂ)) := by
    rw [star_eval_eq_conj_rev_eval_neg S hA hB h, conj_eq_self_of_isRealCoeffs hS,
      Complex.ofReal_neg]
  rw [hstar]
  exact ⟨rev_eval_neg_mul_eval S A B (h : ℂ), eval_mul_rev_eval_neg S A B (h : ℂ)⟩

private lemma hasDerivAt_exp_mul_smul {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (c : ℂ) (X : R) :
    HasDerivAt (fun h : ℂ ↦ NormedSpace.exp ((c * h) • X)) (c • X) 0 := by
  have h1 : HasDerivAt (fun u : ℂ ↦ NormedSpace.exp (u • X))
      (NormedSpace.exp ((0 : ℂ) • X) * X) (c * 0) := by
    rw [mul_zero]
    exact hasDerivAt_exp_smul_const X 0
  have h2 : HasDerivAt (fun h : ℂ ↦ c * h) c 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
  have hcomp := h1.scomp (0 : ℂ) h2
  simpa [Function.comp_def, smul_eq_mul] using hcomp

/-- Complex derivative of `h ↦ S.eval A B h` at `h = 0`. -/
theorem hasDerivAt_eval_zero_complex {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (S : ComplexSplittingScheme s) (A B : R) :
    HasDerivAt (fun h : ℂ ↦ S.eval A B h) ((∑ j, S.a j) • A + (∑ j, S.b j) • B) 0 := by
  induction s with
  | zero =>
    have hfun : (fun h : ℂ ↦ S.eval A B h) =
        fun h : ℂ ↦ NormedSpace.exp ((S.b 0 * h) • B) := by
      ext h
      exact eval_zero_stages S A B h
    rw [hfun]
    simpa using hasDerivAt_exp_mul_smul (S.b 0) B
  | succ k ih =>
    have hfun : (fun h : ℂ ↦ S.eval A B h) =
        fun h : ℂ ↦
          NormedSpace.exp ((S.b (Fin.last (k + 1)) * h) • B) *
            NormedSpace.exp ((S.a (Fin.last k) * h) • A) * S.init.eval A B h := by
      ext h
      exact eval_succ_left S A B h
    rw [hfun]
    have hb := hasDerivAt_exp_mul_smul (S.b (Fin.last (k + 1))) B
    have ha := hasDerivAt_exp_mul_smul (S.a (Fin.last k)) A
    have hinit := ih S.init
    have hmul := (hb.mul ha).mul hinit
    have hsum_a : ∑ j : Fin (k + 1), S.a j = (∑ j : Fin k, S.init.a j) + S.a (Fin.last k) :=
      Fin.sum_univ_castSucc S.a
    have hsum_b :
        ∑ j : Fin (k + 2), S.b j = (∑ j : Fin (k + 1), S.init.b j) + S.b (Fin.last (k + 1)) :=
      Fin.sum_univ_castSucc S.b
    convert hmul using 1
    simp only [Pi.mul_apply, mul_zero, zero_smul, NormedSpace.exp_zero, eval_zero, one_mul,
      mul_one, hsum_a, hsum_b, add_smul]
    abel

/-- Real derivative of `t ↦ S.eval A B (t : ℂ)` at `t = 0`. -/
theorem hasDerivAt_eval_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] (S : ComplexSplittingScheme s) (A B : R) :
    HasDerivAt (fun t : ℝ ↦ S.eval A B (t : ℂ)) ((∑ j, S.a j) • A + (∑ j, S.b j) • B) 0 := by
  let : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
  have hC : HasDerivAt (fun h : ℂ ↦ S.eval A B h) ((∑ j, S.a j) • A + (∑ j, S.b j) • B)
      ((0 : ℝ) : ℂ) := by
    simpa using hasDerivAt_eval_zero_complex S A B
  have hR : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hcomp := hC.scomp (0 : ℝ) hR
  simpa [Function.comp_def] using hcomp

end ComplexSplittingScheme

/-! ### Section 3: Pair-Indexed Order Conditions and Triple Composition -/

/-- A pair-indexed splitting scheme with `m` stages `(a_i, b_i)` representing
`∏_{i=m-1}^0 exp (b_i h B) * exp (a_i h A)`. -/
@[ext]
structure PairSplittingScheme (m : ℕ) where
  /-- Coefficients multiplying `A`. -/
  a : Fin m → ℂ
  /-- Coefficients multiplying `B`. -/
  b : Fin m → ℂ

/-- Embed an `s`-stage `ComplexSplittingScheme` into a `(s + 1)`-stage `PairSplittingScheme`
by prepending `a'_0 = 0`. -/
def ComplexSplittingScheme.toPair {s : ℕ} (S : ComplexSplittingScheme s) :
    PairSplittingScheme (s + 1) where
  a := Fin.cases 0 S.a
  b := S.b

/-- Definitional unfolding of `ComplexSplittingScheme.toPair`. -/
theorem ComplexSplittingScheme.toPair_def {s : ℕ} (S : ComplexSplittingScheme s) :
    S.toPair = ⟨Fin.cases 0 S.a, S.b⟩ :=
  rfl

/-- Leading `a`-coefficient of `S.toPair` is zero. -/
@[simp]
theorem ComplexSplittingScheme.toPair_a_zero {s : ℕ} (S : ComplexSplittingScheme s) :
    S.toPair.a 0 = 0 :=
  rfl

/-- Successor `a`-coefficients of `S.toPair` match `S.a`. -/
@[simp]
theorem ComplexSplittingScheme.toPair_a_succ {s : ℕ} (S : ComplexSplittingScheme s) (j : Fin s) :
    S.toPair.a j.succ = S.a j :=
  rfl

/-- The `b`-coefficients of `S.toPair` match `S.b`. -/
@[simp]
theorem ComplexSplittingScheme.toPair_b {s : ℕ} (S : ComplexSplittingScheme s)
    (j : Fin (s + 1)) : S.toPair.b j = S.b j :=
  rfl

namespace PairSplittingScheme

variable {m : ℕ}

/-- First-order conditions for a pair-indexed splitting scheme. -/
def IsOrder1 (P : PairSplittingScheme m) : Prop :=
  (∑ i : Fin m, P.a i = 1) ∧ (∑ i : Fin m, P.b i = 1)

/-- Definitional unfolding of `PairSplittingScheme.IsOrder1`. -/
theorem isOrder1_def (P : PairSplittingScheme m) :
    P.IsOrder1 = ((∑ i : Fin m, P.a i = 1) ∧ (∑ i : Fin m, P.b i = 1)) :=
  rfl

/-- Equivalence characterization of `PairSplittingScheme.IsOrder1`. -/
@[simp]
theorem isOrder1_iff (P : PairSplittingScheme m) :
    P.IsOrder1 ↔ (∑ i : Fin m, P.a i = 1) ∧ (∑ i : Fin m, P.b i = 1) :=
  Iff.rfl

/-- Second-order conditions for a pair-indexed splitting scheme. -/
def IsOrder2 (P : PairSplittingScheme m) : Prop :=
  P.IsOrder1 ∧
    ∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) = 1 / 2

/-- Definitional unfolding of `PairSplittingScheme.IsOrder2`. -/
theorem isOrder2_def (P : PairSplittingScheme m) :
    P.IsOrder2 =
      (P.IsOrder1 ∧
        ∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) = 1 / 2) :=
  rfl

/-- Equivalence characterization of `PairSplittingScheme.IsOrder2`. -/
@[simp]
theorem isOrder2_iff (P : PairSplittingScheme m) :
    P.IsOrder2 ↔
      P.IsOrder1 ∧
        ∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) = 1 / 2 :=
  Iff.rfl

/-- Third-order conditions for a pair-indexed splitting scheme. -/
def IsOrder3 (P : PairSplittingScheme m) : Prop :=
  P.IsOrder2 ∧
    (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 2 = 1 / 3) ∧
    (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2 = 1 / 3)

/-- Definitional unfolding of `PairSplittingScheme.IsOrder3`. -/
theorem isOrder3_def (P : PairSplittingScheme m) :
    P.IsOrder3 =
      (P.IsOrder2 ∧
        (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 2 = 1 / 3) ∧
        (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2 = 1 / 3)) :=
  rfl

/-- Equivalence characterization of `PairSplittingScheme.IsOrder3`. -/
@[simp]
theorem isOrder3_iff (P : PairSplittingScheme m) :
    P.IsOrder3 ↔
      P.IsOrder2 ∧
        (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 2 = 1 / 3) ∧
        (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2 = 1 / 3) :=
  Iff.rfl

/-- Fourth-order conditions for a pair-indexed splitting scheme. -/
def IsOrder4 (P : PairSplittingScheme m) : Prop :=
  P.IsOrder3 ∧
    (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 3 = 1 / 4) ∧
    (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 3 = 1 / 4) ∧
    ((∑ i : Fin m, P.a i ^ 2 * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2) +
      2 * ∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (· < i), P.a j) *
        (∑ k ∈ Finset.univ.filter (i ≤ ·), P.b k) ^ 2 = 1 / 6)

/-- Definitional unfolding of `PairSplittingScheme.IsOrder4`. -/
theorem isOrder4_def (P : PairSplittingScheme m) :
    P.IsOrder4 =
      (P.IsOrder3 ∧
        (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 3 = 1 / 4) ∧
        (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 3 = 1 / 4) ∧
        ((∑ i : Fin m, P.a i ^ 2 * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2) +
          2 * ∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (· < i), P.a j) *
            (∑ k ∈ Finset.univ.filter (i ≤ ·), P.b k) ^ 2 = 1 / 6)) :=
  rfl

/-- Equivalence characterization of `PairSplittingScheme.IsOrder4`. -/
@[simp]
theorem isOrder4_iff (P : PairSplittingScheme m) :
    P.IsOrder4 ↔
      P.IsOrder3 ∧
        (∑ i : Fin m, P.b i * (∑ j ∈ Finset.univ.filter (· ≤ i), P.a j) ^ 3 = 1 / 4) ∧
        (∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 3 = 1 / 4) ∧
        ((∑ i : Fin m, P.a i ^ 2 * (∑ j ∈ Finset.univ.filter (i ≤ ·), P.b j) ^ 2) +
          2 * ∑ i : Fin m, P.a i * (∑ j ∈ Finset.univ.filter (· < i), P.a j) *
            (∑ k ∈ Finset.univ.filter (i ≤ ·), P.b k) ^ 2 = 1 / 6) :=
  Iff.rfl

end PairSplittingScheme

/-- The first-order Lie–Trotter splitting scheme `exp (h A) * exp (h B)`. -/
def lieTrotterScheme : ComplexSplittingScheme 1 where
  a := ![1]
  b := ![1, 0]

/-- Definitional unfolding of `lieTrotterScheme`. -/
theorem lieTrotterScheme_def : lieTrotterScheme = ⟨![1], ![1, 0]⟩ :=
  rfl

/-- Explicit evaluation formula for the Lie–Trotter scheme. -/
theorem eval_lieTrotterScheme {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A B : R) (h : ℂ) :
    lieTrotterScheme.eval A B h = NormedSpace.exp (h • A) * NormedSpace.exp (h • B) := by
  simp [ComplexSplittingScheme.eval, lieTrotterScheme, List.finRange_succ]

/-- The second-order Strang splitting scheme
`exp ((h / 2) B) * exp (h A) * exp ((h / 2) B)`. -/
def strangScheme : ComplexSplittingScheme 1 where
  a := ![1]
  b := ![1 / 2, 1 / 2]

/-- Definitional unfolding of `strangScheme`. -/
theorem strangScheme_def : strangScheme = ⟨![1], ![1 / 2, 1 / 2]⟩ :=
  rfl

/-- Explicit evaluation formula for the Strang splitting scheme. -/
theorem eval_strangScheme {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (A B : R) (h : ℂ) :
    strangScheme.eval A B h =
      NormedSpace.exp (((1 / 2 : ℂ) * h) • B) * NormedSpace.exp (h • A) *
        NormedSpace.exp (((1 / 2 : ℂ) * h) • B) := by
  simp [ComplexSplittingScheme.eval, strangScheme, List.finRange_succ]

/-- The Strang splitting scheme is palindromic. -/
theorem strangScheme_isPalindromic : strangScheme.IsPalindromic := by
  constructor
  · intro j; fin_cases j; rfl
  · intro j; fin_cases j <;> rfl

/-- The Strang splitting scheme is consistent. -/
theorem strangScheme_isConsistent : strangScheme.IsConsistent := by
  constructor <;> simp [strangScheme, Fin.sum_univ_succ]; ring

/-- The Strang splitting scheme satisfies the second-order pair conditions. -/
theorem strangScheme_toPair_isOrder2 : strangScheme.toPair.IsOrder2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [ComplexSplittingScheme.toPair, strangScheme, Fin.sum_univ_succ]
  · simp [ComplexSplittingScheme.toPair, strangScheme, Fin.sum_univ_succ]
    ring
  · simp [ComplexSplittingScheme.toPair, strangScheme, Fin.sum_univ_succ, Finset.sum_filter]

/-- Triple composition of Strang splitting with step weights `γ : Fin 3 → ℂ`. -/
def strangCompose3 (γ : Fin 3 → ℂ) : ComplexSplittingScheme 3 where
  a := ![γ 0, γ 1, γ 2]
  b := ![γ 0 / 2, (γ 0 + γ 1) / 2, (γ 1 + γ 2) / 2, γ 2 / 2]

/-- Definitional unfolding of `strangCompose3`. -/
theorem strangCompose3_def (γ : Fin 3 → ℂ) :
    strangCompose3 γ =
      ⟨![γ 0, γ 1, γ 2], ![γ 0 / 2, (γ 0 + γ 1) / 2, (γ 1 + γ 2) / 2, γ 2 / 2]⟩ :=
  rfl

/-- Evaluating `strangCompose3 γ` equals the product of three scaled Strang evaluations. -/
theorem eval_strangCompose3 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (γ : Fin 3 → ℂ) (A B : R) (h : ℂ) :
    (strangCompose3 γ).eval A B h =
      strangScheme.eval A B (γ 2 * h) * strangScheme.eval A B (γ 1 * h) *
        strangScheme.eval A B (γ 0 * h) := by
  have heq : strangCompose3 γ =
      (strangScheme.scale (γ 2)).compose
        ((strangScheme.scale (γ 1)).compose (strangScheme.scale (γ 0))) := by
    ext j
    · fin_cases j <;> simp [strangCompose3, strangScheme, ComplexSplittingScheme.compose,
        ComplexSplittingScheme.scale]
    · fin_cases j <;> simp [strangCompose3, strangScheme, ComplexSplittingScheme.compose,
        ComplexSplittingScheme.scale] <;> ring
  rw [heq, ComplexSplittingScheme.eval_compose, ComplexSplittingScheme.eval_compose,
    ComplexSplittingScheme.eval_scale, ComplexSplittingScheme.eval_scale,
    ComplexSplittingScheme.eval_scale, mul_assoc]

/-- The three polynomial fourth-order conditions for a triple composition of a symmetric
second-order integrator with step weights `γ : Fin 3 → ℂ`. -/
def IsTripleCompOrder4 (γ : Fin 3 → ℂ) : Prop :=
  (∑ j : Fin 3, γ j = 1) ∧
  (∑ j : Fin 3, γ j ^ 3 = 0) ∧
  (∑ j : Fin 3,
    (γ j ^ 3 * (∑ k ∈ Finset.univ.filter (j < ·), γ k) -
      γ j * (∑ k ∈ Finset.univ.filter (j < ·), γ k ^ 3)) = 0)

/-- Definitional unfolding of `IsTripleCompOrder4`. -/
theorem isTripleCompOrder4_def (γ : Fin 3 → ℂ) :
    IsTripleCompOrder4 γ =
      ((∑ j : Fin 3, γ j = 1) ∧
       (∑ j : Fin 3, γ j ^ 3 = 0) ∧
       (∑ j : Fin 3,
         (γ j ^ 3 * (∑ k ∈ Finset.univ.filter (j < ·), γ k) -
           γ j * (∑ k ∈ Finset.univ.filter (j < ·), γ k ^ 3)) = 0)) :=
  rfl

/-- Equivalence characterization of `IsTripleCompOrder4`. -/
@[simp]
theorem isTripleCompOrder4_iff (γ : Fin 3 → ℂ) :
    IsTripleCompOrder4 γ ↔
      (∑ j : Fin 3, γ j = 1) ∧
      (∑ j : Fin 3, γ j ^ 3 = 0) ∧
      (∑ j : Fin 3,
        (γ j ^ 3 * (∑ k ∈ Finset.univ.filter (j < ·), γ k) -
          γ j * (∑ k ∈ Finset.univ.filter (j < ·), γ k ^ 3)) = 0) :=
  Iff.rfl

/-- If `γ` satisfies the triple-composition fourth-order conditions, then the resulting
triple Strang composition satisfies all fourth-order pair splitting conditions. -/
theorem strangCompose3_isOrder4_of_isTripleCompOrder4 {γ : Fin 3 → ℂ}
    (hγ : IsTripleCompOrder4 γ) : (strangCompose3 γ).toPair.IsOrder4 := by
  obtain ⟨h1, h3, h4⟩ := hγ
  simp only [Fin.sum_univ_three, Finset.sum_filter] at h1 h3 h4
  have h4' : γ 0 ^ 3 * (γ 1 + γ 2) - γ 0 * (γ 1 ^ 3 + γ 2 ^ 3) +
      (γ 1 ^ 3 * γ 2 - γ 1 * γ 2 ^ 3) = 0 := by
    simpa using h4
  have hg2 : γ 2 = 1 - γ 0 - γ 1 := by linear_combination h1
  rw [hg2] at h3 h4'
  have ha0 : (strangCompose3 γ).toPair.a 0 = 0 := rfl
  have ha1 : (strangCompose3 γ).toPair.a 1 = γ 0 := rfl
  have ha2 : (strangCompose3 γ).toPair.a 2 = γ 1 := rfl
  have ha3 : (strangCompose3 γ).toPair.a 3 = γ 2 := rfl
  have hb0 : (strangCompose3 γ).b 0 = γ 0 / 2 := rfl
  have hb1 : (strangCompose3 γ).b 1 = (γ 0 + γ 1) / 2 := rfl
  have hb2 : (strangCompose3 γ).b 2 = (γ 1 + γ 2) / 2 := rfl
  have hb3 : (strangCompose3 γ).b 3 = γ 2 / 2 := rfl
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, ha0, ha1, ha2, ha3, hg2]
  · simp [Fin.sum_univ_four, ComplexSplittingScheme.toPair_b, hb0, hb1, hb2, hb3, hg2]
    ring
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    ring
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    linear_combination (1 / 6 : ℂ) * h3
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    linear_combination -(1 / 12 : ℂ) * h3
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    linear_combination (1 / 4 : ℂ) * h3 - (1 / 4 : ℂ) * h4'
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    linear_combination -(1 / 8 : ℂ) * h3 - (1 / 8 : ℂ) * h4'
  · simp [Fin.sum_univ_four, Finset.sum_filter, ComplexSplittingScheme.toPair_b,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3, hg2]
    linear_combination (1 / 12 : ℂ) * h3 + (1 / 4 : ℂ) * h4'

/-! ### Section 4: Asymptotic Local Error Bounds for Lie–Trotter and Strang Splitting -/

private lemma expTail_smul_isBigO {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (N : ℕ) (X : R) :
    (fun h : ℂ ↦ NormedSpace.expTail (N + 1) (h • X)) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ (N + 1) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp ‖X‖ * (‖X‖ ^ (N + 1) / ((N + 1).factorial : ℝ)), ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with h hh
  have hle : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  have hnorm : ‖h • X‖ ≤ ‖X‖ := by
    calc ‖h • X‖ = ‖h‖ * ‖X‖ := norm_smul h X
      _ ≤ 1 * ‖X‖ := by gcongr
      _ = ‖X‖ := one_mul _
  have htail := NormedSpace.norm_expTail_succ_le N (h • X)
  have hexp : Real.exp ‖h • X‖ ≤ Real.exp ‖X‖ := Real.exp_le_exp.mpr hnorm
  have hfac : (0 : ℝ) ≤ ((N + 1).factorial : ℝ) := Nat.cast_nonneg _
  have hpow : ‖h • X‖ ^ (N + 1) = ‖h‖ ^ (N + 1) * ‖X‖ ^ (N + 1) := by
    rw [norm_smul, mul_pow]
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg h) _)]
  calc ‖NormedSpace.expTail (N + 1) (h • X)‖
      ≤ Real.exp ‖h • X‖ * (‖h • X‖ ^ (N + 1) / ((N + 1).factorial : ℝ)) := htail
    _ ≤ Real.exp ‖X‖ * (‖h • X‖ ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        gcongr
    _ = Real.exp ‖X‖ * (‖X‖ ^ (N + 1) / ((N + 1).factorial : ℝ)) * ‖h‖ ^ (N + 1) := by
        rw [hpow]; ring

private lemma pow_smul_isBigO {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {k m : ℕ} (hkm : m ≤ k) (X : R) :
    (fun h : ℂ ↦ (h ^ k) • X) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ m := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖X‖, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with h hh
  have hle : ‖h‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hh
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg h) _)]
  have hpow : ‖h‖ ^ k ≤ ‖h‖ ^ m := pow_le_pow_of_le_one (norm_nonneg h) hle hkm
  calc ‖h‖ ^ k * ‖X‖ = ‖X‖ * ‖h‖ ^ k := mul_comm _ _
    _ ≤ ‖X‖ * ‖h‖ ^ m := by gcongr

private lemma isBigO_mul_of_norm_le {R : Type*} [NormedRing R]
    {f g : ℂ → R} {k : ℕ} (hf : f =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ k)
    (hg : g =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ)) :
    (fun h ↦ f h * g h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ k := by
  simpa using hf.mul hg

private lemma isBigO_mul_right_of_norm_le {R : Type*} [NormedRing R]
    {f g : ℂ → R} {k : ℕ} (hf : f =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ))
    (hg : g =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ k) :
    (fun h ↦ f h * g h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ k := by
  simpa using hf.mul hg

private lemma exp_smul_isBigO_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (X : R) :
    (fun h : ℂ ↦ NormedSpace.exp (h • X)) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
  let : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hcont : ContinuousAt (fun h : ℂ ↦ NormedSpace.exp (h • X)) 0 :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousAt
  exact hcont.norm.isBoundedUnder_le.isBigO_one ℝ

private lemma exp_smul_eq_order1 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (X : R) (h : ℂ) :
    NormedSpace.exp (h • X) = 1 + h • X + NormedSpace.expTail 2 (h • X) := by
  have h1 := NormedSpace.expTail_eq_sub_sum ℂ 2 (h • X)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, zero_add] at h1
  abel_nf at h1 ⊢
  rw [h1]
  abel

private lemma exp_smul_eq_order2 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (X : R) (h : ℂ) :
    NormedSpace.exp (h • X) =
      1 + h • X + ((2 : ℂ)⁻¹ * h ^ 2) • X ^ 2 + NormedSpace.expTail 3 (h • X) := by
  have h1 := NormedSpace.expTail_eq_sub_sum ℂ 3 (h • X)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_smul,
    one_mul, zero_add, smul_pow, smul_smul] at h1
  rw [h1]
  abel

/-- First-order local truncation error for Lie–Trotter splitting in any complete normed
`ℂ`-algebra. -/
theorem lieTrotter_isBigO_order1 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (A B : R) :
    (fun h : ℂ ↦ NormedSpace.exp (h • (A + B)) - lieTrotterScheme.eval A B h) =O[𝓝 (0 : ℂ)]
      fun h ↦ ‖h‖ ^ 2 := by
  have hdecomp :
      (fun h : ℂ ↦ NormedSpace.exp (h • (A + B)) - lieTrotterScheme.eval A B h) =
      fun h : ℂ ↦
        NormedSpace.expTail 2 (h • (A + B)) -
        ((h ^ 2) • (A * B) +
          (1 + h • A) * NormedSpace.expTail 2 (h • B) +
          NormedSpace.expTail 2 (h • A) * NormedSpace.exp (h • B)) := by
    ext h
    rw [eval_lieTrotterScheme, exp_smul_eq_order1 (A + B) h]
    conv_lhs =>
      arg 2
      arg 1
      rw [exp_smul_eq_order1 A h]
    rw [add_mul]
    conv_lhs =>
      arg 2
      arg 1
      rw [exp_smul_eq_order1 B h]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, sq]
    abel
  rw [hdecomp]
  have h1 : (fun h : ℂ ↦ NormedSpace.expTail 2 (h • (A + B))) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 2 :=
    expTail_smul_isBigO 1 (A + B)
  have h2 : (fun h : ℂ ↦ (h ^ 2) • (A * B)) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 2 :=
    pow_smul_isBigO le_rfl (A * B)
  have hlin : (fun h : ℂ ↦ (1 : R) + h • A) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    have hcont : ContinuousAt (fun h : ℂ ↦ (1 : R) + h • A) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact hcont.norm.isBoundedUnder_le.isBigO_one ℝ
  have h3 : (fun h : ℂ ↦ (1 + h • A) * NormedSpace.expTail 2 (h • B)) =O[𝓝 (0 : ℂ)]
      fun h ↦ ‖h‖ ^ 2 :=
    isBigO_mul_right_of_norm_le hlin (expTail_smul_isBigO 1 B)
  have h4 : (fun h : ℂ ↦ NormedSpace.expTail 2 (h • A) * NormedSpace.exp (h • B)) =O[𝓝 (0 : ℂ)]
      fun h ↦ ‖h‖ ^ 2 :=
    isBigO_mul_of_norm_le (expTail_smul_isBigO 1 A) (exp_smul_isBigO_one B)
  exact h1.sub ((h2.add h3).add h4)

private lemma poly2_isBigO_one {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (X : R) :
    (fun h : ℂ ↦ (1 : R) + h • X + ((2 : ℂ)⁻¹ * h ^ 2) • X ^ 2) =O[𝓝 (0 : ℂ)]
      fun _ ↦ (1 : ℝ) := by
  have hcont : ContinuousAt
      (fun h : ℂ ↦ (1 : R) + h • X + ((2 : ℂ)⁻¹ * h ^ 2) • X ^ 2) 0 :=
    ((continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_const.mul (continuous_pow 2)).smul continuous_const)).continuousAt
  exact hcont.norm.isBoundedUnder_le.isBigO_one ℝ

private lemma strang_poly_sub_isBigO {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (A B : R) :
    (fun h : ℂ ↦
      (1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) -
      (1 + h • ((1 / 2 : ℂ) • B) + ((2 : ℂ)⁻¹ * h ^ 2) • ((1 / 2 : ℂ) • B) ^ 2) *
      (1 + h • A + ((2 : ℂ)⁻¹ * h ^ 2) • A ^ 2) *
      (1 + h • ((1 / 2 : ℂ) • B) + ((2 : ℂ)⁻¹ * h ^ 2) • ((1 / 2 : ℂ) • B) ^ 2))
    =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := by
  let B' : R := (1 / 2 : ℂ) • B
  have hpoly : ∀ h : ℂ,
      (1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) -
      (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2) *
      (1 + h • A + ((2 : ℂ)⁻¹ * h ^ 2) • A ^ 2) *
      (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2) =
      -((h ^ 3) •
          ((2 : ℂ)⁻¹ • (B' ^ 2 * A + A ^ 2 * B' + B' * A ^ 2 + A * B' ^ 2 +
            B' ^ 2 * B' + B' * B' ^ 2) + B' * A * B') +
        (h ^ 4) •
          ((4 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 + A ^ 2 * B' ^ 2 + B' ^ 2 * B' ^ 2) +
            (2 : ℂ)⁻¹ • (B' ^ 2 * A * B' + B' * A ^ 2 * B' + B' * A * B' ^ 2)) +
        (h ^ 5) •
          ((4 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 * B' + B' * A ^ 2 * B' ^ 2 + B' ^ 2 * A * B' ^ 2)) +
        (h ^ 6) • ((8 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 * B' ^ 2))) := by
    intro h
    have hB : B = (2 : ℂ) • B' := by
      simp [B', smul_smul]
    have hABsq : (A + B) ^ 2 = A ^ 2 + A * B + B * A + B ^ 2 := by
      simp only [sq, mul_add, add_mul]
      abel
    rw [hABsq, hB]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ, pow_zero, mul_assoc]
    module
  have hpoly' :
      (fun h : ℂ ↦
        (1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) -
        (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2) *
        (1 + h • A + ((2 : ℂ)⁻¹ * h ^ 2) • A ^ 2) *
        (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2)) =
      fun h : ℂ ↦
        -((h ^ 3) •
            ((2 : ℂ)⁻¹ • (B' ^ 2 * A + A ^ 2 * B' + B' * A ^ 2 + A * B' ^ 2 +
              B' ^ 2 * B' + B' * B' ^ 2) + B' * A * B') +
          (h ^ 4) •
            ((4 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 + A ^ 2 * B' ^ 2 + B' ^ 2 * B' ^ 2) +
              (2 : ℂ)⁻¹ • (B' ^ 2 * A * B' + B' * A ^ 2 * B' + B' * A * B' ^ 2)) +
          (h ^ 5) •
            ((4 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 * B' + B' * A ^ 2 * B' ^ 2 + B' ^ 2 * A * B' ^ 2)) +
          (h ^ 6) • ((8 : ℂ)⁻¹ • (B' ^ 2 * A ^ 2 * B' ^ 2))) :=
    funext hpoly
  change (fun h : ℂ ↦
      (1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) -
      (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2) *
      (1 + h • A + ((2 : ℂ)⁻¹ * h ^ 2) • A ^ 2) *
      (1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2)) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3
  rw [hpoly']
  exact (((((pow_smul_isBigO (by norm_num : 3 ≤ 3) _).add
    (pow_smul_isBigO (by norm_num : 3 ≤ 4) _)).add
    (pow_smul_isBigO (by norm_num : 3 ≤ 5) _)).add
    (pow_smul_isBigO (by norm_num : 3 ≤ 6) _)).neg_left)

/-- Second-order local truncation error for Strang splitting in any complete normed
`ℂ`-algebra. -/
theorem strang_isBigO_order2 {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (A B : R) :
    (fun h : ℂ ↦ NormedSpace.exp (h • (A + B)) - strangScheme.eval A B h) =O[𝓝 (0 : ℂ)]
      fun h ↦ ‖h‖ ^ 3 := by
  let B' : R := (1 / 2 : ℂ) • B
  let PB : ℂ → R := fun h ↦ 1 + h • B' + ((2 : ℂ)⁻¹ * h ^ 2) • B' ^ 2
  let PA : ℂ → R := fun h ↦ 1 + h • A + ((2 : ℂ)⁻¹ * h ^ 2) • A ^ 2
  let RB : ℂ → R := fun h ↦ NormedSpace.expTail 3 (h • B')
  let RA : ℂ → R := fun h ↦ NormedSpace.expTail 3 (h • A)
  have hBsmul : ∀ h : ℂ, ((1 / 2 : ℂ) * h) • B = h • B' := by
    intro h
    simp [B', smul_smul, mul_comm]
  have hdecomp :
      (fun h : ℂ ↦ NormedSpace.exp (h • (A + B)) - strangScheme.eval A B h) =
      fun h : ℂ ↦
        NormedSpace.expTail 3 (h • (A + B)) +
        ((1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) - PB h * PA h * PB h) -
        (PB h * PA h * RB h +
          PB h * RA h * NormedSpace.exp (h • B') +
          RB h * (NormedSpace.exp (h • A) * NormedSpace.exp (h • B'))) := by
    ext h
    rw [eval_strangScheme, hBsmul h, exp_smul_eq_order2 (A + B) h]
    have heB : NormedSpace.exp (h • B') = PB h + RB h := exp_smul_eq_order2 B' h
    have heA : NormedSpace.exp (h • A) = PA h + RA h := exp_smul_eq_order2 A h
    calc
      1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2 +
          NormedSpace.expTail 3 (h • (A + B)) -
          NormedSpace.exp (h • B') * NormedSpace.exp (h • A) * NormedSpace.exp (h • B')
        = 1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2 +
            NormedSpace.expTail 3 (h • (A + B)) -
            ((PB h + RB h) * NormedSpace.exp (h • A) * NormedSpace.exp (h • B')) := by
          rw [← heB]
      _ = 1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2 +
            NormedSpace.expTail 3 (h • (A + B)) -
            (PB h * (PA h + RA h) * NormedSpace.exp (h • B') +
              RB h * (NormedSpace.exp (h • A) * NormedSpace.exp (h • B'))) := by
          rw [add_mul, add_mul, ← heA, mul_assoc (RB h)]
      _ = 1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2 +
            NormedSpace.expTail 3 (h • (A + B)) -
            (PB h * PA h * (PB h + RB h) +
              PB h * RA h * NormedSpace.exp (h • B') +
              RB h * (NormedSpace.exp (h • A) * NormedSpace.exp (h • B'))) := by
          rw [mul_add, add_mul, ← heB]
      _ = NormedSpace.expTail 3 (h • (A + B)) +
            ((1 + h • (A + B) + ((2 : ℂ)⁻¹ * h ^ 2) • (A + B) ^ 2) - PB h * PA h * PB h) -
            (PB h * PA h * RB h +
              PB h * RA h * NormedSpace.exp (h • B') +
              RB h * (NormedSpace.exp (h • A) * NormedSpace.exp (h • B'))) := by
          rw [mul_add]
          abel
  rw [hdecomp]
  have h1 : (fun h : ℂ ↦ NormedSpace.expTail 3 (h • (A + B))) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 :=
    expTail_smul_isBigO 2 (A + B)
  have h2 := strang_poly_sub_isBigO A B
  have hPB : PB =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := poly2_isBigO_one B'
  have hPA : PA =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := poly2_isBigO_one A
  have hPBPA : (fun h ↦ PB h * PA h) =O[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℝ) := by
    simpa using hPB.mul hPA
  have hRB : RB =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := expTail_smul_isBigO 2 B'
  have hRA : RA =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 := expTail_smul_isBigO 2 A
  have h3 : (fun h ↦ PB h * PA h * RB h) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 :=
    isBigO_mul_right_of_norm_le hPBPA hRB
  have h4 : (fun h ↦ PB h * RA h * NormedSpace.exp (h • B')) =O[𝓝 (0 : ℂ)] fun h ↦ ‖h‖ ^ 3 :=
    isBigO_mul_of_norm_le (isBigO_mul_right_of_norm_le hPB hRA) (exp_smul_isBigO_one B')
  have h5 : (fun h ↦ RB h * (NormedSpace.exp (h • A) * NormedSpace.exp (h • B'))) =O[𝓝 (0 : ℂ)]
      fun h ↦ ‖h‖ ^ 3 := by
    have heAB : (fun h : ℂ ↦ NormedSpace.exp (h • A) * NormedSpace.exp (h • B')) =O[𝓝 (0 : ℂ)]
        fun _ ↦ (1 : ℝ) := by
      simpa using (exp_smul_isBigO_one A).mul (exp_smul_isBigO_one B')
    exact isBigO_mul_of_norm_le hRB heAB
  exact (h1.add h2).sub ((h3.add h4).add h5)

end NumericalAnalysis
