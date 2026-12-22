module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial Transfer Matrices of Multi-Stage Splitting and Force-Gradient Integrators

Developed under standard Lean axioms, algebraic and parity theory of $2 \times 2$ polynomial
transfer matrices for multi-stage splitting and force-gradient time integrators applied to the
scalar harmonic oscillator $y'' = -\omega^2 y$: stage-matrix factorization, symplectic
unit-determinant invariant, reflection conjugation, consistency, velocity- and position-symmetric
palindromic structures, diagonal equality, degree bounds, and fourth-order Taylor asymptotics.

## Main declarations

- `NumericalAnalysis.stabilityPosMatPoly`, `NumericalAnalysis.stabilityFGMatPoly`,
  `NumericalAnalysis.stabilityStageMatPoly`, `NumericalAnalysis.stabilityMatrixPoly`,
  `NumericalAnalysis.stabilityMatrix`, `NumericalAnalysis.stabilityPoly`,
  `NumericalAnalysis.reflectSignMatrix`: polynomial and real transfer matrices, half-trace
  stability polynomial, and phase-space reflection matrix $\mathrm{diag}(1, -1)$.
- `NumericalAnalysis.det_stabilityMatrixPoly`, `NumericalAnalysis.det_stabilityMatrix`,
  `NumericalAnalysis.conj_stabilityMatrix_neg`: unit-determinant and reflection-conjugation
  invariants.
- `NumericalAnalysis.IsConsistentStageTriples`, `NumericalAnalysis.IsVelocitySymmetricTriples`,
  `NumericalAnalysis.IsPositionSymmetricTriples`, `NumericalAnalysis.IsSelfAdjointStageTriples`,
  `NumericalAnalysis.stabilityMatrixPoly_diag_eq`, `NumericalAnalysis.stabilityPoly_comp_neg_X`,
  `NumericalAnalysis.natDegree_stabilityPoly_le`,
  `NumericalAnalysis.stabilityPoly_sub_quadratic_isBigO`: consistency, self-adjointness, diagonal
  equality, parity, degree bounds, and fourth-order consistency expansion.

## References

* Kevin Schäfers, Jacob Finkenrath, Michael Günther, Francesco Knechtli, *Numerical stability of
  force-gradient integrators and their Hessian-free variants in lattice QCD simulations*,
  arXiv:2506.08813 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Topology Matrix

namespace NumericalAnalysis

/-! ### 1. Polynomial Stability Matrices and Algebraic Invariants -/

section StageMatrices

/-- Position-update (drift) polynomial transfer matrix
$\begin{pmatrix} 1 & a X \\ 0 & 1 \end{pmatrix}$ in $\mathrm{Mat}_2(\mathbb{R}[X])$. -/
noncomputable def stabilityPosMatPoly (a : ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else Polynomial.C a * Polynomial.X)
    else (if j = 0 then 0 else 1)

/-- Definitional unfolding of `stabilityPosMatPoly`. -/
lemma stabilityPosMatPoly_def (a : ℝ) :
    stabilityPosMatPoly a =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else Polynomial.C a * Polynomial.X)
        else (if j = 0 then 0 else 1) := rfl

@[simp, grind =] lemma stabilityPosMatPoly_apply_zero_zero (a : ℝ) :
    stabilityPosMatPoly a 0 0 = 1 := rfl

@[simp, grind =] lemma stabilityPosMatPoly_apply_zero_one (a : ℝ) :
    stabilityPosMatPoly a 0 1 = Polynomial.C a * Polynomial.X := rfl

@[simp, grind =] lemma stabilityPosMatPoly_apply_one_zero (a : ℝ) :
    stabilityPosMatPoly a 1 0 = 0 := rfl

@[simp, grind =] lemma stabilityPosMatPoly_apply_one_one (a : ℝ) :
    stabilityPosMatPoly a 1 1 = 1 := rfl

/-- Force-gradient momentum-update (kick) polynomial transfer matrix
$\begin{pmatrix} 1 & 0 \\ -b X + 2 c X^3 & 1 \end{pmatrix}$ in $\mathrm{Mat}_2(\mathbb{R}[X])$. -/
noncomputable def stabilityFGMatPoly (b c : ℝ) : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else
      (if j = 0 then Polynomial.C (-b) * Polynomial.X + Polynomial.C (2 * c) * Polynomial.X ^ 3
       else 1)

/-- Definitional unfolding of `stabilityFGMatPoly`. -/
lemma stabilityFGMatPoly_def (b c : ℝ) :
    stabilityFGMatPoly b c =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else
          (if j = 0 then Polynomial.C (-b) * Polynomial.X + Polynomial.C (2 * c) * Polynomial.X ^ 3
           else 1) := rfl

@[simp, grind =] lemma stabilityFGMatPoly_apply_zero_zero (b c : ℝ) :
    stabilityFGMatPoly b c 0 0 = 1 := rfl

@[simp, grind =] lemma stabilityFGMatPoly_apply_zero_one (b c : ℝ) :
    stabilityFGMatPoly b c 0 1 = 0 := rfl

@[simp, grind =] lemma stabilityFGMatPoly_apply_one_zero (b c : ℝ) :
    stabilityFGMatPoly b c 1 0 =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C (2 * c) * Polynomial.X ^ 3 := rfl

@[simp, grind =] lemma stabilityFGMatPoly_apply_one_one (b c : ℝ) :
    stabilityFGMatPoly b c 1 1 = 1 := rfl

/-- Single-stage polynomial transfer matrix $B(b, c) A(a)$ for a stage triple $(a, b, c)$. -/
noncomputable def stabilityStageMatPoly (st : ℝ × ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  stabilityFGMatPoly st.2.1 st.2.2 * stabilityPosMatPoly st.1

/-- Definitional unfolding of `stabilityStageMatPoly`. -/
lemma stabilityStageMatPoly_def (st : ℝ × ℝ × ℝ) :
    stabilityStageMatPoly st = stabilityFGMatPoly st.2.1 st.2.2 * stabilityPosMatPoly st.1 := rfl

@[simp, grind =] lemma stabilityStageMatPoly_apply_zero_zero (st : ℝ × ℝ × ℝ) :
    stabilityStageMatPoly st 0 0 = 1 := by
  simp [stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma stabilityStageMatPoly_apply_zero_one (st : ℝ × ℝ × ℝ) :
    stabilityStageMatPoly st 0 1 = Polynomial.C st.1 * Polynomial.X := by
  simp [stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma stabilityStageMatPoly_apply_one_zero (st : ℝ × ℝ × ℝ) :
    stabilityStageMatPoly st 1 0 =
      Polynomial.C (-st.2.1) * Polynomial.X + Polynomial.C (2 * st.2.2) * Polynomial.X ^ 3 := by
  simp [stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma stabilityStageMatPoly_apply_one_one (st : ℝ × ℝ × ℝ) :
    stabilityStageMatPoly st 1 1 =
      (Polynomial.C (-st.2.1) * Polynomial.X + Polynomial.C (2 * st.2.2) * Polynomial.X ^ 3) *
        (Polynomial.C st.1 * Polynomial.X) + 1 := by
  simp [stabilityStageMatPoly_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Composite polynomial transfer matrix $K(X)$ obtained by folding `stages` left to right. -/
noncomputable def stabilityMatrixPoly (stages : List (ℝ × ℝ × ℝ)) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  stages.foldl (fun acc st ↦ stabilityStageMatPoly st * acc) 1

/-- Definitional unfolding of `stabilityMatrixPoly`. -/
lemma stabilityMatrixPoly_def (stages : List (ℝ × ℝ × ℝ)) :
    stabilityMatrixPoly stages =
      stages.foldl (fun acc st ↦ stabilityStageMatPoly st * acc) 1 := rfl

@[simp, grind =] lemma stabilityMatrixPoly_nil :
    stabilityMatrixPoly [] = 1 := rfl

private lemma foldl_mul_left_eq {α M : Type*} [Monoid M] (f : α → M) (xs : List α) (acc : M) :
    xs.foldl (fun a x ↦ f x * a) acc = xs.foldl (fun a x ↦ f x * a) 1 * acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (f x * acc), ih (f x), mul_assoc]

/-- Prepending a stage multiplies `stabilityMatrixPoly` on the right. -/
@[simp, grind =] lemma stabilityMatrixPoly_cons (st : ℝ × ℝ × ℝ) (stages : List (ℝ × ℝ × ℝ)) :
    stabilityMatrixPoly (st :: stages) = stabilityMatrixPoly stages * stabilityStageMatPoly st := by
  simp only [stabilityMatrixPoly_def, List.foldl_cons, mul_one]
  exact foldl_mul_left_eq stabilityStageMatPoly stages (stabilityStageMatPoly st)

/-- Appending stage lists reverses the order of matrix multiplication. -/
lemma stabilityMatrixPoly_append (s₁ s₂ : List (ℝ × ℝ × ℝ)) :
    stabilityMatrixPoly (s₁ ++ s₂) = stabilityMatrixPoly s₂ * stabilityMatrixPoly s₁ := by
  induction s₁ with
  | nil => simp
  | cons st s₁ ih => simp [ih, mul_assoc]

/-- Real stability matrix $K(z)$ obtained by evaluating `stabilityMatrixPoly stages` at $z$. -/
noncomputable def stabilityMatrix (stages : List (ℝ × ℝ × ℝ)) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (stabilityMatrixPoly stages).map (Polynomial.eval z)

/-- Definitional unfolding of `stabilityMatrix`. -/
lemma stabilityMatrix_def (stages : List (ℝ × ℝ × ℝ)) (z : ℝ) :
    stabilityMatrix stages z = (stabilityMatrixPoly stages).map (Polynomial.eval z) := rfl

@[simp, grind =] lemma stabilityMatrix_apply (stages : List (ℝ × ℝ × ℝ)) (z : ℝ) (i j : Fin 2) :
    stabilityMatrix stages z i j = (stabilityMatrixPoly stages i j).eval z := rfl

/-- Half-trace stability polynomial $p(X) = \frac{1}{2}(K_{00}(X) + K_{11}(X))$. -/
noncomputable def stabilityPoly (stages : List (ℝ × ℝ × ℝ)) : Polynomial ℝ :=
  (1 / 2 : ℝ) • (stabilityMatrixPoly stages 0 0 + stabilityMatrixPoly stages 1 1)

/-- Definitional unfolding of `stabilityPoly`. -/
lemma stabilityPoly_def (stages : List (ℝ × ℝ × ℝ)) :
    stabilityPoly stages =
      (1 / 2 : ℝ) • (stabilityMatrixPoly stages 0 0 + stabilityMatrixPoly stages 1 1) := rfl

/-- Unit determinant of `stabilityPosMatPoly`. -/
@[simp, grind =] theorem det_stabilityPosMatPoly (a : ℝ) :
    (stabilityPosMatPoly a).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Unit determinant of `stabilityFGMatPoly`. -/
@[simp, grind =] theorem det_stabilityFGMatPoly (b c : ℝ) :
    (stabilityFGMatPoly b c).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Unit determinant of `stabilityStageMatPoly`. -/
@[simp, grind =] theorem det_stabilityStageMatPoly (st : ℝ × ℝ × ℝ) :
    (stabilityStageMatPoly st).det = 1 := by
  rw [stabilityStageMatPoly_def, Matrix.det_mul, det_stabilityFGMatPoly,
    det_stabilityPosMatPoly, mul_one]

/-- Every multi-stage polynomial transfer matrix has determinant $1$. -/
@[simp, grind =] theorem det_stabilityMatrixPoly (stages : List (ℝ × ℝ × ℝ)) :
    (stabilityMatrixPoly stages).det = 1 := by
  induction stages with
  | nil => simp
  | cons st stages ih =>
    rw [stabilityMatrixPoly_cons, Matrix.det_mul, ih, det_stabilityStageMatPoly, mul_one]

/-- Every evaluated real stability matrix has determinant $1$. -/
@[simp, grind =] theorem det_stabilityMatrix (stages : List (ℝ × ℝ × ℝ)) (z : ℝ) :
    (stabilityMatrix stages z).det = 1 := by
  have h := congr_arg (Polynomial.eval z) (det_stabilityMatrixPoly stages)
  simpa [stabilityMatrix_def, Matrix.det_fin_two] using h

/-- Phase-space sign-reflection matrix $\mathrm{diag}(1, -1)$ on $\mathbb{R}^2$. -/
def reflectSignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

/-- Definitional unfolding of `reflectSignMatrix`. -/
lemma reflectSignMatrix_def :
    reflectSignMatrix =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := rfl

@[simp, grind =] lemma reflectSignMatrix_apply_zero_zero : reflectSignMatrix 0 0 = 1 := rfl

@[simp, grind =] lemma reflectSignMatrix_apply_zero_one : reflectSignMatrix 0 1 = 0 := rfl

@[simp, grind =] lemma reflectSignMatrix_apply_one_zero : reflectSignMatrix 1 0 = 0 := rfl

@[simp, grind =] lemma reflectSignMatrix_apply_one_one : reflectSignMatrix 1 1 = -1 := rfl

private noncomputable def reflectSignMatrixPoly : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  reflectSignMatrix.map Polynomial.C

@[simp] private lemma reflectSignMatrixPoly_mul_self :
    reflectSignMatrixPoly * reflectSignMatrixPoly = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_neg_X_stabilityPosMatPoly (a : ℝ) :
    (stabilityPosMatPoly a).map (·.comp (-Polynomial.X)) =
      reflectSignMatrixPoly * stabilityPosMatPoly a * reflectSignMatrixPoly := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_neg_X_stabilityFGMatPoly (b c : ℝ) :
    (stabilityFGMatPoly b c).map (·.comp (-Polynomial.X)) =
      reflectSignMatrixPoly * stabilityFGMatPoly b c * reflectSignMatrixPoly := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma map_comp_neg_X_mul (A B : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)) :
    (A * B).map (·.comp (-Polynomial.X)) =
      A.map (·.comp (-Polynomial.X)) * B.map (·.comp (-Polynomial.X)) := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.add_comp, Polynomial.mul_comp]

private lemma map_neg_X_stabilityMatrixPoly (stages : List (ℝ × ℝ × ℝ)) :
    (stabilityMatrixPoly stages).map (·.comp (-Polynomial.X)) =
      reflectSignMatrixPoly * stabilityMatrixPoly stages * reflectSignMatrixPoly := by
  induction stages with
  | nil =>
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]
  | cons st stages ih =>
    rw [stabilityMatrixPoly_cons, map_comp_neg_X_mul, ih, stabilityStageMatPoly_def,
      map_comp_neg_X_mul, map_neg_X_stabilityFGMatPoly, map_neg_X_stabilityPosMatPoly]
    calc
      reflectSignMatrixPoly * stabilityMatrixPoly stages * reflectSignMatrixPoly *
          (reflectSignMatrixPoly * stabilityFGMatPoly st.2.1 st.2.2 * reflectSignMatrixPoly *
            (reflectSignMatrixPoly * stabilityPosMatPoly st.1 * reflectSignMatrixPoly))
        = reflectSignMatrixPoly * stabilityMatrixPoly stages *
            (reflectSignMatrixPoly * reflectSignMatrixPoly) * stabilityFGMatPoly st.2.1 st.2.2 *
            (reflectSignMatrixPoly * reflectSignMatrixPoly) * stabilityPosMatPoly st.1 *
            reflectSignMatrixPoly := by simp only [mul_assoc]
      _ = reflectSignMatrixPoly *
            (stabilityMatrixPoly stages *
              (stabilityFGMatPoly st.2.1 st.2.2 * stabilityPosMatPoly st.1)) *
            reflectSignMatrixPoly := by
            rw [reflectSignMatrixPoly_mul_self]
            simp only [mul_one, mul_assoc]

/-- Conjugation of `stabilityMatrix stages z` by `reflectSignMatrix` negates the step parameter. -/
theorem conj_stabilityMatrix_neg (stages : List (ℝ × ℝ × ℝ)) (z : ℝ) :
    reflectSignMatrix * stabilityMatrix stages z * reflectSignMatrix =
      stabilityMatrix stages (-z) := by
  have h := congr_arg (fun M ↦ M.map (Polynomial.eval z)) (map_neg_X_stabilityMatrixPoly stages)
  refine Matrix.ext fun i j ↦ ?_
  have hij := congr_fun (congr_fun h i) j
  simp only [Matrix.map_apply, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hij
  fin_cases i <;> fin_cases j <;>
    simpa [stabilityMatrix_def, reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two] using
      hij.symm

/-! ### 2. Consistency, Self-Adjoint Symmetry, Parity, and Degree Bounds -/

/-- First-order consistency of stage triples: position weights and momentum weights each sum
to $1$. -/
def IsConsistentStageTriples (stages : List (ℝ × ℝ × ℝ)) : Prop :=
  (stages.map (·.1)).sum = 1 ∧ (stages.map (·.2.1)).sum = 1

/-- Definitional unfolding of `IsConsistentStageTriples`. -/
lemma isConsistentStageTriples_def (stages : List (ℝ × ℝ × ℝ)) :
    IsConsistentStageTriples stages =
      ((stages.map (·.1)).sum = 1 ∧ (stages.map (·.2.1)).sum = 1) := rfl

@[simp, grind =] lemma isConsistentStageTriples_iff {stages : List (ℝ × ℝ × ℝ)} :
    IsConsistentStageTriples stages ↔
      (stages.map (·.1)).sum = 1 ∧ (stages.map (·.2.1)).sum = 1 := Iff.rfl

/-- Velocity-symmetric (kick–drift–kick / BAB-type) stage triples: the initial position weight is
zero, the force/momentum weight pairs $(b_j, c_j)$ form a palindrome, and the remaining position
weights $(a_2, \dots, a_s)$ form a palindrome. -/
def IsVelocitySymmetricTriples : List (ℝ × ℝ × ℝ) → Prop
  | [] => False
  | st₀ :: rest =>
    st₀.1 = 0 ∧
    ((st₀ :: rest).map (·.2)).reverse = (st₀ :: rest).map (·.2) ∧
    (rest.map (·.1)).reverse = rest.map (·.1)

/-- Definitional unfolding of `IsVelocitySymmetricTriples`. -/
lemma isVelocitySymmetricTriples_def (stages : List (ℝ × ℝ × ℝ)) :
    IsVelocitySymmetricTriples stages =
      match stages with
      | [] => False
      | st₀ :: rest =>
        st₀.1 = 0 ∧
        ((st₀ :: rest).map (·.2)).reverse = (st₀ :: rest).map (·.2) ∧
        (rest.map (·.1)).reverse = rest.map (·.1) := rfl

@[simp, grind =] lemma isVelocitySymmetricTriples_nil :
    IsVelocitySymmetricTriples [] ↔ False := Iff.rfl

@[simp, grind =] lemma isVelocitySymmetricTriples_cons (st₀ : ℝ × ℝ × ℝ)
    (rest : List (ℝ × ℝ × ℝ)) :
    IsVelocitySymmetricTriples (st₀ :: rest) ↔
      st₀.1 = 0 ∧
      ((st₀ :: rest).map (·.2)).reverse = (st₀ :: rest).map (·.2) ∧
      (rest.map (·.1)).reverse = rest.map (·.1) := Iff.rfl

lemma isVelocitySymmetricTriples_iff_exists_cons {stages : List (ℝ × ℝ × ℝ)} :
    IsVelocitySymmetricTriples stages ↔
      ∃ (b₀ c₀ : ℝ) (rest : List (ℝ × ℝ × ℝ)),
        stages = (0, b₀, c₀) :: rest ∧
        (stages.map (·.2)).reverse = stages.map (·.2) ∧
        (rest.map (·.1)).reverse = rest.map (·.1) := by
  cases stages with
  | nil => simp
  | cons st₀ rest =>
    rcases st₀ with ⟨a₀, b₀, c₀⟩
    constructor
    · rintro ⟨rfl, hbc, ha⟩
      exact ⟨b₀, c₀, rest, rfl, hbc, ha⟩
    · rintro ⟨b₀', c₀', rest', h_eq, hbc, ha⟩
      cases h_eq
      exact ⟨rfl, hbc, ha⟩

/-- Position-symmetric (drift–kick–drift / ABA-type) stage triples: the final momentum and
force-gradient weights vanish, all position weights $(a_1, \dots, a_s)$ form a palindrome, and the
first $s - 1$ momentum/force-gradient weight pairs $((b_1, c_1), \dots, (b_{s-1}, c_{s-1}))$ form a
palindrome. -/
def IsPositionSymmetricTriples (stages : List (ℝ × ℝ × ℝ)) : Prop :=
  match stages.reverse with
  | [] => False
  | stLast :: revInit =>
    stLast.2 = (0, 0) ∧
    (stages.map (·.1)).reverse = stages.map (·.1) ∧
    (revInit.map (·.2)).reverse = revInit.map (·.2)

/-- Definitional unfolding of `IsPositionSymmetricTriples`. -/
lemma isPositionSymmetricTriples_def (stages : List (ℝ × ℝ × ℝ)) :
    IsPositionSymmetricTriples stages =
      match stages.reverse with
      | [] => False
      | stLast :: revInit =>
        stLast.2 = (0, 0) ∧
        (stages.map (·.1)).reverse = stages.map (·.1) ∧
        (revInit.map (·.2)).reverse = revInit.map (·.2) := rfl

@[simp, grind =] lemma isPositionSymmetricTriples_nil :
    IsPositionSymmetricTriples [] ↔ False := Iff.rfl

@[simp, grind =] lemma isPositionSymmetricTriples_append_singleton
    (init : List (ℝ × ℝ × ℝ)) (stLast : ℝ × ℝ × ℝ) :
    IsPositionSymmetricTriples (init ++ [stLast]) ↔
      stLast.2 = (0, 0) ∧
      ((init ++ [stLast]).map (·.1)).reverse = (init ++ [stLast]).map (·.1) ∧
      (init.map (·.2)).reverse = init.map (·.2) := by
  rw [isPositionSymmetricTriples_def, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  simp only [List.map_reverse, List.reverse_reverse, eq_comm]

lemma isPositionSymmetricTriples_iff_exists_append {stages : List (ℝ × ℝ × ℝ)} :
    IsPositionSymmetricTriples stages ↔
      ∃ (init : List (ℝ × ℝ × ℝ)) (aLast : ℝ),
        stages = init ++ [(aLast, 0, 0)] ∧
        (stages.map (·.1)).reverse = stages.map (·.1) ∧
        (init.map (·.2)).reverse = init.map (·.2) := by
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton init stLast _ =>
    rcases stLast with ⟨aLast, bLast, cLast⟩
    rw [isPositionSymmetricTriples_append_singleton]
    constructor
    · rintro ⟨hbc, ha, hbc_init⟩
      cases hbc
      exact ⟨init, aLast, rfl, ha, hbc_init⟩
    · rintro ⟨init', aLast', h_eq, ha, hbc_init⟩
      have h_init : init = init' := List.append_inj_left' h_eq rfl
      have h_last_list : [(aLast, bLast, cLast)] = [(aLast', 0, 0)] :=
        List.append_inj_right' h_eq rfl
      cases h_init
      have h_last : (aLast, bLast, cLast) = (aLast', 0, 0) := List.singleton_inj.mp h_last_list
      cases h_last
      exact ⟨rfl, ha, hbc_init⟩

/-- Self-adjointness of a stage-triple list: either velocity-symmetric or position-symmetric. -/
def IsSelfAdjointStageTriples (stages : List (ℝ × ℝ × ℝ)) : Prop :=
  IsVelocitySymmetricTriples stages ∨ IsPositionSymmetricTriples stages

/-- Definitional unfolding of `IsSelfAdjointStageTriples`. -/
lemma isSelfAdjointStageTriples_def (stages : List (ℝ × ℝ × ℝ)) :
    IsSelfAdjointStageTriples stages =
      (IsVelocitySymmetricTriples stages ∨ IsPositionSymmetricTriples stages) := rfl

@[simp, grind =] lemma isSelfAdjointStageTriples_iff {stages : List (ℝ × ℝ × ℝ)} :
    IsSelfAdjointStageTriples stages ↔
      IsVelocitySymmetricTriples stages ∨ IsPositionSymmetricTriples stages := Iff.rfl

private lemma reverse_eq_self_cons_append {α : Type*} {x z : α} {mid : List α}
    (h : (x :: (mid ++ [z])).reverse = x :: (mid ++ [z])) :
    z = x ∧ mid.reverse = mid := by
  simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
    List.singleton_append] at h
  injection h with h1 h2
  exact ⟨h1, List.append_inj_left' h2 rfl⟩

private lemma posMatPoly_reflect_mul (a : ℝ) :
    stabilityPosMatPoly a * reflectSignMatrixPoly * stabilityPosMatPoly a =
      reflectSignMatrixPoly := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fgMatPoly_reflect_mul (b c : ℝ) :
    stabilityFGMatPoly b c * reflectSignMatrixPoly * stabilityFGMatPoly b c =
      reflectSignMatrixPoly := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two]

private lemma stabilityStageMatPoly_zero_pos (b c : ℝ) :
    stabilityStageMatPoly (0, b, c) = stabilityFGMatPoly b c := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma stabilityStageMatPoly_zero_fg (a : ℝ) :
    stabilityStageMatPoly (a, 0, 0) = stabilityPosMatPoly a := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma reflect_conj_three {X Y : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)}
    (hX : X * reflectSignMatrixPoly * X = reflectSignMatrixPoly)
    (hY : Y * reflectSignMatrixPoly * Y = reflectSignMatrixPoly) :
    (X * Y * X) * reflectSignMatrixPoly * (X * Y * X) = reflectSignMatrixPoly := by
  calc
    (X * Y * X) * reflectSignMatrixPoly * (X * Y * X)
      = X * Y * (X * reflectSignMatrixPoly * X) * Y * X := by simp only [mul_assoc]
    _ = X * (Y * reflectSignMatrixPoly * Y) * X := by rw [hX]; simp only [mul_assoc]
    _ = X * reflectSignMatrixPoly * X := by rw [hY]
    _ = reflectSignMatrixPoly := hX

private lemma reflect_conj_five {X Y M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ)}
    (hX : X * reflectSignMatrixPoly * X = reflectSignMatrixPoly)
    (hY : Y * reflectSignMatrixPoly * Y = reflectSignMatrixPoly)
    (hM : M * reflectSignMatrixPoly * M = reflectSignMatrixPoly) :
    (X * Y * M * Y * X) * reflectSignMatrixPoly * (X * Y * M * Y * X) =
      reflectSignMatrixPoly := by
  calc
    (X * Y * M * Y * X) * reflectSignMatrixPoly * (X * Y * M * Y * X)
      = X * Y * M * Y * (X * reflectSignMatrixPoly * X) * Y * M * Y * X := by
          simp only [mul_assoc]
    _ = X * Y * M * (Y * reflectSignMatrixPoly * Y) * M * Y * X := by
          rw [hX]; simp only [mul_assoc]
    _ = X * Y * (M * reflectSignMatrixPoly * M) * Y * X := by
          rw [hY]; simp only [mul_assoc]
    _ = X * (Y * reflectSignMatrixPoly * Y) * X := by
          rw [hM]; simp only [mul_assoc]
    _ = X * reflectSignMatrixPoly * X := by rw [hY]
    _ = reflectSignMatrixPoly := hX

private lemma stabilityMatrixPoly_reflect_of_velocity :
    ∀ n : ℕ, ∀ stages : List (ℝ × ℝ × ℝ), stages.length = n →
      IsVelocitySymmetricTriples stages →
      stabilityMatrixPoly stages * reflectSignMatrixPoly * stabilityMatrixPoly stages =
        reflectSignMatrixPoly := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro stages hlen hvel
    rw [isVelocitySymmetricTriples_iff_exists_cons] at hvel
    rcases hvel with ⟨b₀, c₀, rest, rfl, hbc, ha⟩
    cases rest with
    | nil =>
      rw [stabilityMatrixPoly_cons, stabilityMatrixPoly_nil, one_mul,
        stabilityStageMatPoly_zero_pos]
      exact fgMatPoly_reflect_mul b₀ c₀
    | cons st₁ rest' =>
      cases rest' using List.reverseRecOn with
      | nil =>
        have hst₁ : st₁ = (st₁.1, b₀, c₀) := by
          rcases st₁ with ⟨a₁, b₁, c₁⟩
          simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.singleton_append, List.cons.injEq, Prod.mk.injEq,
            and_true] at hbc
          rw [hbc.1.1, hbc.1.2]
        rw [hst₁, stabilityMatrixPoly_cons, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
          one_mul, stabilityStageMatPoly_zero_pos, stabilityStageMatPoly_def]
        exact reflect_conj_three (fgMatPoly_reflect_mul b₀ c₀) (posMatPoly_reflect_mul st₁.1)
      | append_singleton mid stLast =>
        have hbc' : ((b₀, c₀) :: ((st₁.2 :: mid.map (·.2)) ++ [stLast.2])).reverse =
            (b₀, c₀) :: ((st₁.2 :: mid.map (·.2)) ++ [stLast.2]) := by
          simpa [List.map_append] using hbc
        have ha' : (st₁.1 :: (mid.map (·.1) ++ [stLast.1])).reverse =
            st₁.1 :: (mid.map (·.1) ++ [stLast.1]) := by
          simpa [List.map_append] using ha
        obtain ⟨hbc_last, hbc_mid⟩ := reverse_eq_self_cons_append hbc'
        obtain ⟨ha_last, ha_mid⟩ := reverse_eq_self_cons_append ha'
        have hstLast : stLast = (st₁.1, b₀, c₀) := by
          rcases stLast with ⟨aL, bL, cL⟩
          simp only [Prod.mk.injEq] at ha_last hbc_last ⊢
          exact ⟨ha_last, hbc_last.1, hbc_last.2⟩
        let sub : List (ℝ × ℝ × ℝ) := (0, st₁.2.1, st₁.2.2) :: mid
        have hsub_len : sub.length < n := by
          simp only [sub, List.length_cons, List.length_append] at hlen ⊢
          omega
        have hsub_vel : IsVelocitySymmetricTriples sub := by
          rw [isVelocitySymmetricTriples_cons]
          exact ⟨rfl, hbc_mid, ha_mid⟩
        have hsub_refl := ih sub.length hsub_len sub rfl hsub_vel
        have hmat :
            stabilityMatrixPoly ((0, b₀, c₀) :: st₁ :: (mid ++ [stLast])) =
              stabilityFGMatPoly b₀ c₀ * stabilityPosMatPoly st₁.1 *
                stabilityMatrixPoly sub * stabilityPosMatPoly st₁.1 *
                stabilityFGMatPoly b₀ c₀ := by
          have hsub_eq :
              stabilityMatrixPoly sub =
                stabilityMatrixPoly mid * stabilityFGMatPoly st₁.2.1 st₁.2.2 := by
            simp only [sub, stabilityMatrixPoly_cons, stabilityStageMatPoly_zero_pos]
          rw [hstLast, stabilityMatrixPoly_cons, stabilityMatrixPoly_cons,
            stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
            one_mul, stabilityStageMatPoly_zero_pos, stabilityStageMatPoly_def,
            stabilityStageMatPoly_def, hsub_eq]
          simp only [mul_assoc]
        rw [hmat]
        exact reflect_conj_five (fgMatPoly_reflect_mul b₀ c₀) (posMatPoly_reflect_mul st₁.1)
          hsub_refl

private lemma stabilityMatrixPoly_reflect_of_position :
    ∀ n : ℕ, ∀ stages : List (ℝ × ℝ × ℝ), stages.length = n →
      IsPositionSymmetricTriples stages →
      stabilityMatrixPoly stages * reflectSignMatrixPoly * stabilityMatrixPoly stages =
        reflectSignMatrixPoly := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro stages hlen hpos
    rw [isPositionSymmetricTriples_iff_exists_append] at hpos
    rcases hpos with ⟨init, aLast, rfl, ha, hbc⟩
    cases init with
    | nil =>
      simp only [List.nil_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil, one_mul,
        stabilityStageMatPoly_zero_fg]
      exact posMatPoly_reflect_mul aLast
    | cons st₀ init' =>
      rcases List.eq_nil_or_concat init' with rfl | ⟨mid, stPen, rfl⟩
      · have ha_eq : aLast = st₀.1 := by
          simp only [List.singleton_append, List.map_cons, List.map_nil, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons.injEq, and_true] at ha
          exact ha.1
        have hmat :
            stabilityMatrixPoly ([st₀] ++ [(aLast, 0, 0)]) =
              stabilityPosMatPoly st₀.1 * stabilityFGMatPoly st₀.2.1 st₀.2.2 *
                stabilityPosMatPoly st₀.1 := by
          rw [ha_eq, stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
            one_mul, stabilityStageMatPoly_zero_fg, stabilityMatrixPoly_cons,
            stabilityMatrixPoly_nil, one_mul, stabilityStageMatPoly_def]
          simp only [mul_assoc]
        rw [hmat]
        exact reflect_conj_three (posMatPoly_reflect_mul st₀.1)
          (fgMatPoly_reflect_mul st₀.2.1 st₀.2.2)
      · rcases st₀ with ⟨a₀, b₀, c₀⟩
        rcases stPen with ⟨aP, bP, cP⟩
        have ha' : (a₀ :: ((mid.map (·.1) ++ [aP]) ++ [aLast])).reverse =
            a₀ :: ((mid.map (·.1) ++ [aP]) ++ [aLast]) := by
          simpa [List.map_append, List.append_assoc] using ha
        have hbc' : ((b₀, c₀) :: (mid.map (·.2) ++ [(bP, cP)])).reverse =
            (b₀, c₀) :: (mid.map (·.2) ++ [(bP, cP)]) := by
          simpa [List.map_append] using hbc
        obtain ⟨ha_last, ha_mid⟩ := reverse_eq_self_cons_append ha'
        obtain ⟨hbc_pen, hbc_mid⟩ := reverse_eq_self_cons_append hbc'
        simp only [Prod.mk.injEq] at hbc_pen
        obtain ⟨hb_eq, hc_eq⟩ := hbc_pen
        subst bP cP aLast
        let sub : List (ℝ × ℝ × ℝ) := mid ++ [(aP, 0, 0)]
        have hsub_len : sub.length < n := by
          simp only [sub, List.length_append, List.length_cons, List.length_nil,
            List.length_concat] at hlen ⊢
          omega
        have hsub_pos : IsPositionSymmetricTriples sub := by
          rw [isPositionSymmetricTriples_append_singleton]
          exact ⟨rfl, by simpa [sub, List.map_append] using ha_mid, hbc_mid⟩
        have hsub_refl := ih sub.length hsub_len sub rfl hsub_pos
        have hmat :
            stabilityMatrixPoly (((a₀, b₀, c₀) :: (mid ++ [(aP, b₀, c₀)])) ++ [(a₀, 0, 0)]) =
              stabilityPosMatPoly a₀ * stabilityFGMatPoly b₀ c₀ *
                stabilityMatrixPoly sub * stabilityFGMatPoly b₀ c₀ *
                stabilityPosMatPoly a₀ := by
          have hsub_eq :
              stabilityMatrixPoly sub =
                stabilityPosMatPoly aP * stabilityMatrixPoly mid := by
            simp only [sub, stabilityMatrixPoly_append, stabilityMatrixPoly_cons,
              stabilityMatrixPoly_nil, one_mul, stabilityStageMatPoly_zero_fg]
          rw [stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
            one_mul, stabilityStageMatPoly_zero_fg, stabilityMatrixPoly_cons,
            stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil,
            one_mul, stabilityStageMatPoly_def, stabilityStageMatPoly_def]
          calc
            stabilityPosMatPoly a₀ *
                (stabilityFGMatPoly b₀ c₀ * stabilityPosMatPoly aP *
                  stabilityMatrixPoly mid *
                  (stabilityFGMatPoly b₀ c₀ * stabilityPosMatPoly a₀))
              = stabilityPosMatPoly a₀ * stabilityFGMatPoly b₀ c₀ *
                  (stabilityPosMatPoly aP * stabilityMatrixPoly mid) *
                  stabilityFGMatPoly b₀ c₀ * stabilityPosMatPoly a₀ := by
                  simp only [mul_assoc]
            _ = stabilityPosMatPoly a₀ * stabilityFGMatPoly b₀ c₀ *
                  stabilityMatrixPoly sub * stabilityFGMatPoly b₀ c₀ *
                  stabilityPosMatPoly a₀ := by rw [← hsub_eq]
        rw [List.concat_eq_append, hmat]
        exact reflect_conj_five (posMatPoly_reflect_mul a₀)
          (fgMatPoly_reflect_mul b₀ c₀) hsub_refl

/-- For any self-adjoint stage list, the polynomial transfer matrix $M$ satisfies
$M \cdot \mathrm{diag}(1, -1) \cdot M = \mathrm{diag}(1, -1)$. -/
theorem stabilityMatrixPoly_mul_reflect_mul_self {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    stabilityMatrixPoly stages * reflectSignMatrix.map Polynomial.C *
      stabilityMatrixPoly stages = reflectSignMatrix.map Polynomial.C := by
  rcases hsym with hvel | hpos
  · exact stabilityMatrixPoly_reflect_of_velocity stages.length stages rfl hvel
  · exact stabilityMatrixPoly_reflect_of_position stages.length stages rfl hpos

/-- For any self-adjoint stage list, the two diagonal entries of `stabilityMatrixPoly stages`
equal `stabilityPoly stages`. -/
theorem stabilityMatrixPoly_diag_eq {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    stabilityMatrixPoly stages 0 0 = stabilityPoly stages ∧
      stabilityMatrixPoly stages 1 1 = stabilityPoly stages := by
  set M := stabilityMatrixPoly stages
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [M, Matrix.det_fin_two] using det_stabilityMatrixPoly stages
  have hrefl := stabilityMatrixPoly_mul_reflect_mul_self hsym
  have h00_raw := congr_fun (congr_fun hrefl 0) 0
  have h11_raw := congr_fun (congr_fun hrefl 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    reflectSignMatrix_apply_zero_zero, reflectSignMatrix_apply_zero_one,
    reflectSignMatrix_apply_one_zero, reflectSignMatrix_apply_one_one,
    map_one, map_zero, map_neg] at h00_raw h11_raw
  have h00 : M 0 0 * M 0 0 - M 0 1 * M 1 0 = 1 := by linear_combination h00_raw
  have h11 : M 1 1 * M 1 1 - M 0 1 * M 1 0 = 1 := by linear_combination -h11_raw
  have hdiag : M 0 0 = M 1 1 := by
    have hmul0 : M 0 0 * (M 1 1 - M 0 0) = 0 := by linear_combination hdet - h00
    rcases mul_eq_zero.mp hmul0 with h0 | hdiff
    · have h1sq : M 1 1 * M 1 1 = 0 := by linear_combination h11 - h00 + h0 * M 0 0
      have h1 : M 1 1 = 0 := mul_self_eq_zero.mp h1sq
      rw [h0, h1]
    · exact (sub_eq_zero.mp hdiff).symm
  have hpoly : stabilityPoly stages = M 0 0 := by
    rw [stabilityPoly_def]
    change (1 / 2 : ℝ) • (M 0 0 + M 1 1) = M 0 0
    rw [← hdiag, ← two_smul ℝ (M 0 0), smul_smul]
    norm_num
  exact ⟨hpoly.symm, hdiag.symm.trans hpoly.symm⟩

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℝ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial k a =>
    have hneg : (-1 : Polynomial ℝ) ^ k = Polynomial.C ((-1 : ℝ) ^ k) := by simp
    rw [Polynomial.monomial_comp, neg_pow, hneg, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [Ne.symm hkn]

/-- Parity of `stabilityPoly stages` for any self-adjoint stage list: $p(-X) = p(X)$. -/
theorem stabilityPoly_comp_neg_X {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    (stabilityPoly stages).comp (-Polynomial.X) = stabilityPoly stages := by
  rw [← (stabilityMatrixPoly_diag_eq hsym).1]
  have h := congr_fun (congr_fun (map_neg_X_stabilityMatrixPoly stages) 0) 0
  simpa [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- All odd-degree coefficients of `stabilityPoly stages` vanish for any self-adjoint stage
list. -/
theorem stabilityPoly_coeff_odd {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) (k : ℕ) :
    (stabilityPoly stages).coeff (2 * k + 1) = 0 := by
  have h := congr_arg (fun q ↦ q.coeff (2 * k + 1)) (stabilityPoly_comp_neg_X hsym)
  rw [coeff_comp_neg_X, pow_add, pow_mul] at h
  norm_num at h
  linarith

/-- Parity of the $(0, 1)$ transfer entry: $K_{01}(-X) = -K_{01}(X)$. -/
theorem stabilityMatrixPoly_zero_one_comp_neg_X (stages : List (ℝ × ℝ × ℝ)) :
    (stabilityMatrixPoly stages 0 1).comp (-Polynomial.X) =
      -(stabilityMatrixPoly stages 0 1) := by
  have h := congr_fun (congr_fun (map_neg_X_stabilityMatrixPoly stages) 0) 1
  simpa [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- Parity of the $(1, 0)$ transfer entry: $K_{10}(-X) = -K_{10}(X)$. -/
theorem stabilityMatrixPoly_one_zero_comp_neg_X (stages : List (ℝ × ℝ × ℝ)) :
    (stabilityMatrixPoly stages 1 0).comp (-Polynomial.X) =
      -(stabilityMatrixPoly stages 1 0) := by
  have h := congr_fun (congr_fun (map_neg_X_stabilityMatrixPoly stages) 1) 0
  simpa [reflectSignMatrixPoly, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- All even-degree coefficients of $K_{01}(X)$ vanish. -/
theorem stabilityMatrixPoly_zero_one_coeff_even (stages : List (ℝ × ℝ × ℝ)) (k : ℕ) :
    (stabilityMatrixPoly stages 0 1).coeff (2 * k) = 0 := by
  have h := congr_arg (fun q ↦ q.coeff (2 * k)) (stabilityMatrixPoly_zero_one_comp_neg_X stages)
  rw [coeff_comp_neg_X, pow_mul, Polynomial.coeff_neg] at h
  norm_num at h
  linarith

/-- All even-degree coefficients of $K_{10}(X)$ vanish. -/
theorem stabilityMatrixPoly_one_zero_coeff_even (stages : List (ℝ × ℝ × ℝ)) (k : ℕ) :
    (stabilityMatrixPoly stages 1 0).coeff (2 * k) = 0 := by
  have h := congr_arg (fun q ↦ q.coeff (2 * k)) (stabilityMatrixPoly_one_zero_comp_neg_X stages)
  rw [coeff_comp_neg_X, pow_mul, Polynomial.coeff_neg] at h
  norm_num at h
  linarith

private lemma natDegree_add_le_of_le {p q : Polynomial ℝ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  le_trans (Polynomial.natDegree_add_le p q) (max_le hp hq)

private lemma natDegree_mul_le_of_le {p q : Polynomial ℝ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) : (p * q).natDegree ≤ m + n :=
  le_trans Polynomial.natDegree_mul_le (add_le_add hp hq)

private lemma natDegree_C_mul_X_le (a : ℝ) :
    (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine le_trans Polynomial.natDegree_mul_le ?_
  simp

private lemma natDegree_fg_entry_le (b c : ℝ) :
    (Polynomial.C (-b) * Polynomial.X + Polynomial.C (2 * c) * Polynomial.X ^ 3).natDegree ≤ 3 := by
  refine natDegree_add_le_of_le ?_ ?_
  · exact le_trans (natDegree_C_mul_X_le (-b)) (by decide)
  · refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]

private lemma stabilityMatrixPoly_natDegree_bounds :
    ∀ stages : List (ℝ × ℝ × ℝ), 1 ≤ stages.length →
      (stabilityMatrixPoly stages 0 0).natDegree ≤ 4 * (stages.length - 1) ∧
      (stabilityMatrixPoly stages 0 1).natDegree ≤ 4 * stages.length - 3 ∧
      (stabilityMatrixPoly stages 1 0).natDegree ≤ 4 * stages.length - 1 ∧
      (stabilityMatrixPoly stages 1 1).natDegree ≤ 4 * stages.length := by
  intro stages
  induction stages using List.reverseRecOn with
  | nil => simp
  | append_singleton stages st ih =>
    intro _
    cases stages with
    | nil =>
      simp only [List.nil_append, List.length_singleton, Nat.sub_self, mul_zero,
        stabilityMatrixPoly_cons, stabilityMatrixPoly_nil, one_mul,
        stabilityStageMatPoly_apply_zero_zero, Polynomial.natDegree_one, le_refl, true_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [stabilityStageMatPoly_apply_zero_one]
        exact natDegree_C_mul_X_le st.1
      · rw [stabilityStageMatPoly_apply_one_zero]
        exact natDegree_fg_entry_le st.2.1 st.2.2
      · rw [stabilityStageMatPoly_apply_one_one]
        refine natDegree_add_le_of_le ?_ (by simp)
        exact le_trans
          (natDegree_mul_le_of_le (natDegree_fg_entry_le st.2.1 st.2.2) (natDegree_C_mul_X_le st.1))
          (by decide)
    | cons st₀ rest =>
      have hlen : 1 ≤ (st₀ :: rest).length := by simp
      obtain ⟨h00, h01, h10, h11⟩ := ih hlen
      set s := (st₀ :: rest).length
      have hs : 1 ≤ s := hlen
      have hlen_app : ((st₀ :: rest) ++ [st]).length = s + 1 := by simp [s]
      rw [hlen_app, stabilityMatrixPoly_append, stabilityMatrixPoly_cons,
        stabilityMatrixPoly_nil, one_mul]
      have hS00 : stabilityStageMatPoly st 0 0 = 1 := stabilityStageMatPoly_apply_zero_zero st
      have hS01 : stabilityStageMatPoly st 0 1 = Polynomial.C st.1 * Polynomial.X :=
        stabilityStageMatPoly_apply_zero_one st
      have hS10 : stabilityStageMatPoly st 1 0 = Polynomial.C (-st.2.1) * Polynomial.X +
          Polynomial.C (2 * st.2.2) * Polynomial.X ^ 3 := stabilityStageMatPoly_apply_one_zero st
      have hS11 : stabilityStageMatPoly st 1 1 =
          stabilityStageMatPoly st 1 0 * stabilityStageMatPoly st 0 1 + 1 := by
        rw [stabilityStageMatPoly_apply_one_one, hS10, hS01]
      have hdS01 : (stabilityStageMatPoly st 0 1).natDegree ≤ 1 :=
        hS01 ▸ natDegree_C_mul_X_le st.1
      have hdS10 : (stabilityStageMatPoly st 1 0).natDegree ≤ 3 :=
        hS10 ▸ natDegree_fg_entry_le st.2.1 st.2.2
      have hdS11 : (stabilityStageMatPoly st 1 1).natDegree ≤ 4 := by
        rw [hS11]
        exact natDegree_add_le_of_le (natDegree_mul_le_of_le hdS10 hdS01) (by simp)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Nat.add_sub_cancel]
        refine natDegree_add_le_of_le (le_trans h00 (by omega)) ?_
        exact le_trans (natDegree_mul_le_of_le hdS01 h10) (by omega)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul]
        refine natDegree_add_le_of_le (le_trans h01 (by omega)) ?_
        exact le_trans (natDegree_mul_le_of_le hdS01 h11) (by omega)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        refine natDegree_add_le_of_le ?_ ?_
        · exact le_trans (natDegree_mul_le_of_le hdS10 h00) (by omega)
        · exact le_trans (natDegree_mul_le_of_le hdS11 h10) (by omega)
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]
        refine natDegree_add_le_of_le ?_ ?_
        · exact le_trans (natDegree_mul_le_of_le hdS10 h01) (by omega)
        · exact le_trans (natDegree_mul_le_of_le hdS11 h11) (by omega)

/-- Degree bound $\deg p \le 4(s - 1)$ for self-adjoint $s$-stage schemes ($s \ge 1$). -/
theorem natDegree_stabilityPoly_le {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) (hs : 1 ≤ stages.length) :
    (stabilityPoly stages).natDegree ≤ 4 * (stages.length - 1) := by
  rw [← (stabilityMatrixPoly_diag_eq hsym).1]
  exact (stabilityMatrixPoly_natDegree_bounds stages hs).1

/-- General degree bound $\deg K_{01} \le 4s - 3$ for $s$-stage schemes ($s \ge 1$). -/
theorem natDegree_stabilityMatrixPoly_zero_one_le (stages : List (ℝ × ℝ × ℝ))
    (hs : 1 ≤ stages.length) :
    (stabilityMatrixPoly stages 0 1).natDegree ≤ 4 * stages.length - 3 :=
  (stabilityMatrixPoly_natDegree_bounds stages hs).2.1

/-- General degree bound $\deg K_{10} \le 4s - 1$ for $s$-stage schemes ($s \ge 1$). -/
theorem natDegree_stabilityMatrixPoly_one_zero_le (stages : List (ℝ × ℝ × ℝ))
    (hs : 1 ≤ stages.length) :
    (stabilityMatrixPoly stages 1 0).natDegree ≤ 4 * stages.length - 1 :=
  (stabilityMatrixPoly_natDegree_bounds stages hs).2.2.1

/-- Sharper degree bound $\deg K_{01} \le 4s - 7$ for velocity-symmetric $s$-stage schemes
($s \ge 2$). -/
theorem natDegree_stabilityMatrixPoly_zero_one_le_of_velocity {stages : List (ℝ × ℝ × ℝ)}
    (hvel : IsVelocitySymmetricTriples stages) (hs : 2 ≤ stages.length) :
    (stabilityMatrixPoly stages 0 1).natDegree ≤ 4 * stages.length - 7 := by
  rw [isVelocitySymmetricTriples_iff_exists_cons] at hvel
  rcases hvel with ⟨b₀, c₀, rest, rfl, _, _⟩
  have hrest : 1 ≤ rest.length := by simp at hs; omega
  have hentry :
      stabilityMatrixPoly ((0, b₀, c₀) :: rest) 0 1 = stabilityMatrixPoly rest 0 1 := by
    rw [stabilityMatrixPoly_cons, stabilityStageMatPoly_zero_pos]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hentry]
  have hdeg := (stabilityMatrixPoly_natDegree_bounds rest hrest).2.1
  simp only [List.length_cons]
  omega

/-- Vanishing of the top two odd coefficients $k_{2s-2} = k_{2s-1} = 0$ of $K_{01}(X)$ for
velocity-symmetric $s$-stage schemes ($s \ge 2$). -/
theorem coeff_stabilityMatrixPoly_zero_one_top_two_odd {stages : List (ℝ × ℝ × ℝ)}
    (hvel : IsVelocitySymmetricTriples stages) (hs : 2 ≤ stages.length) :
    (stabilityMatrixPoly stages 0 1).coeff (4 * stages.length - 5) = 0 ∧
      (stabilityMatrixPoly stages 0 1).coeff (4 * stages.length - 3) = 0 := by
  have hdeg := natDegree_stabilityMatrixPoly_zero_one_le_of_velocity hvel hs
  exact ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- Sharper degree bound $\deg K_{10} \le 4s - 5$ for position-symmetric $s$-stage schemes
($s \ge 2$). -/
theorem natDegree_stabilityMatrixPoly_one_zero_le_of_position {stages : List (ℝ × ℝ × ℝ)}
    (hpos : IsPositionSymmetricTriples stages) (hs : 2 ≤ stages.length) :
    (stabilityMatrixPoly stages 1 0).natDegree ≤ 4 * stages.length - 5 := by
  rw [isPositionSymmetricTriples_iff_exists_append] at hpos
  rcases hpos with ⟨init, aLast, rfl, _, _⟩
  have hinit : 1 ≤ init.length := by simp at hs; omega
  have hentry :
      stabilityMatrixPoly (init ++ [(aLast, 0, 0)]) 1 0 = stabilityMatrixPoly init 1 0 := by
    rw [stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil, one_mul,
      stabilityStageMatPoly_zero_fg]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hentry]
  have hdeg := (stabilityMatrixPoly_natDegree_bounds init hinit).2.2.1
  simp only [List.length_append, List.length_singleton]
  omega

/-- Vanishing of the top two odd coefficients $\bar{k}_{2s-1} = \bar{k}_{2s} = 0$ of $K_{10}(X)$
for position-symmetric $s$-stage schemes ($s \ge 2$). -/
theorem coeff_stabilityMatrixPoly_one_zero_top_two_odd {stages : List (ℝ × ℝ × ℝ)}
    (hpos : IsPositionSymmetricTriples stages) (hs : 2 ≤ stages.length) :
    (stabilityMatrixPoly stages 1 0).coeff (4 * stages.length - 3) = 0 ∧
      (stabilityMatrixPoly stages 1 0).coeff (4 * stages.length - 1) = 0 := by
  have hdeg := natDegree_stabilityMatrixPoly_one_zero_le_of_position hpos hs
  exact ⟨Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩

private lemma poly_coeff_mul_zero (p q : Polynomial ℝ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [h, Finset.sum_singleton]

private lemma poly_coeff_mul_one (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma poly_coeff_mul_two (p q : Polynomial ℝ) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have h : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

private lemma stabilityMatrixPoly_low_coeffs (stages : List (ℝ × ℝ × ℝ)) :
    (stabilityMatrixPoly stages 0 0).coeff 0 = 1 ∧
    (stabilityMatrixPoly stages 0 0).coeff 1 = 0 ∧
    (stabilityMatrixPoly stages 0 1).coeff 0 = 0 ∧
    (stabilityMatrixPoly stages 0 1).coeff 1 = (stages.map (·.1)).sum ∧
    (stabilityMatrixPoly stages 1 0).coeff 0 = 0 ∧
    (stabilityMatrixPoly stages 1 0).coeff 1 = -(stages.map (·.2.1)).sum ∧
    (stabilityMatrixPoly stages 1 1).coeff 0 = 1 ∧
    (stabilityMatrixPoly stages 1 1).coeff 1 = 0 := by
  induction stages using List.reverseRecOn with
  | nil => simp [Polynomial.coeff_one]
  | append_singleton stages st ih =>
    rcases ih with ⟨h00_0, h00_1, h01_0, h01_1, h10_0, h10_1, h11_0, h11_1⟩
    rw [stabilityMatrixPoly_append, stabilityMatrixPoly_cons, stabilityMatrixPoly_nil, one_mul,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hS00 : stabilityStageMatPoly st 0 0 = 1 := stabilityStageMatPoly_apply_zero_zero st
    have hS01 : stabilityStageMatPoly st 0 1 = Polynomial.C st.1 * Polynomial.X :=
      stabilityStageMatPoly_apply_zero_one st
    have hS10 : stabilityStageMatPoly st 1 0 = Polynomial.C (-st.2.1) * Polynomial.X +
        Polynomial.C (2 * st.2.2) * Polynomial.X ^ 3 := stabilityStageMatPoly_apply_one_zero st
    have hS11 : stabilityStageMatPoly st 1 1 =
        stabilityStageMatPoly st 1 0 * stabilityStageMatPoly st 0 1 + 1 := by
      rw [stabilityStageMatPoly_apply_one_one, hS10, hS01]
    have cS01_0 : (stabilityStageMatPoly st 0 1).coeff 0 = 0 := by simp [hS01]
    have cS01_1 : (stabilityStageMatPoly st 0 1).coeff 1 = st.1 := by simp [hS01]
    have cS10_0 : (stabilityStageMatPoly st 1 0).coeff 0 = 0 := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
        zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
    have cS10_1 : (stabilityStageMatPoly st 1 0).coeff 1 = -st.2.1 := by
      rw [hS10, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      norm_num
    have cS11_0 : (stabilityStageMatPoly st 1 1).coeff 0 = 1 := by
      rw [hS11, Polynomial.coeff_add, poly_coeff_mul_zero, cS10_0, cS01_0, Polynomial.coeff_one]
      norm_num
    have cS11_1 : (stabilityStageMatPoly st 1 1).coeff 1 = 0 := by
      rw [hS11, Polynomial.coeff_add, poly_coeff_mul_one, cS10_0, cS01_0, Polynomial.coeff_one]
      norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        poly_coeff_mul_zero, h00_0, cS01_0, h10_0, mul_zero, add_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        poly_coeff_mul_one, h00_1, cS01_0, h10_0, mul_zero, zero_mul, add_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        poly_coeff_mul_zero, h01_0, cS01_0, h11_0]
      norm_num
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hS00, one_mul, Polynomial.coeff_add,
        poly_coeff_mul_one, h01_1, cS01_0, h11_1, cS01_1, h11_0, mul_zero, mul_one, zero_add]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add, poly_coeff_mul_zero,
        cS10_0, h00_0, cS11_0, h10_0, zero_mul, one_mul, add_zero]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add, poly_coeff_mul_one,
        cS10_0, h00_1, cS10_1, h00_0, cS11_0, h10_1, cS11_1, h10_0, zero_mul, mul_one, zero_add,
        add_zero]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add, poly_coeff_mul_zero,
        cS10_0, h01_0, cS11_0, h11_0]
      norm_num
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add, poly_coeff_mul_one,
        cS10_0, h01_1, cS10_1, h01_0, cS11_0, h11_1, cS11_1, h11_0, zero_mul, mul_zero, add_zero]

/-- Low-degree Taylor coefficients of `stabilityPoly stages` and the off-diagonal transfer entries
for any consistent self-adjoint stage list. -/
theorem stabilityPoly_consistent_coeffs {stages : List (ℝ × ℝ × ℝ)}
    (hcons : IsConsistentStageTriples stages) (hsym : IsSelfAdjointStageTriples stages) :
    (stabilityPoly stages).coeff 0 = 1 ∧
      (stabilityPoly stages).coeff 2 = -(1 / 2 : ℝ) ∧
      (stabilityMatrixPoly stages 0 1).coeff 1 = 1 ∧
      (stabilityMatrixPoly stages 1 0).coeff 1 = -1 := by
  obtain ⟨h00_0, h00_1, h01_0, h01_1, h10_0, h10_1, _, _⟩ := stabilityMatrixPoly_low_coeffs stages
  rw [isConsistentStageTriples_iff] at hcons
  have hdiag := stabilityMatrixPoly_diag_eq hsym
  have hp0 : (stabilityPoly stages).coeff 0 = 1 := by rw [← hdiag.1]; exact h00_0
  have hp1 : (stabilityPoly stages).coeff 1 = 0 := by rw [← hdiag.1]; exact h00_1
  have h01 : (stabilityMatrixPoly stages 0 1).coeff 1 = 1 := h01_1.trans hcons.1
  have h10 : (stabilityMatrixPoly stages 1 0).coeff 1 = -1 := by rw [h10_1, hcons.2]
  have hdet :
      stabilityPoly stages * stabilityPoly stages -
        stabilityMatrixPoly stages 0 1 * stabilityMatrixPoly stages 1 0 = 1 := by
    have hd := det_stabilityMatrixPoly stages
    rw [Matrix.det_fin_two, hdiag.1, hdiag.2] at hd
    exact hd
  have hc2 := congr_arg (fun q ↦ q.coeff 2) hdet
  rw [Polynomial.coeff_sub, poly_coeff_mul_two, poly_coeff_mul_two, hp0, hp1, h01_0, h01,
    h10_0, h10, Polynomial.coeff_one] at hc2
  norm_num at hc2
  have hp2 : (stabilityPoly stages).coeff 2 = -(1 / 2 : ℝ) := by linarith
  exact ⟨hp0, hp2, h01, h10⟩

/-- Fourth-order consistency asymptotics $p(z) - (1 - z^2 / 2) = O(z^4)$ as $z \to 0$ for any
consistent self-adjoint stage list. -/
theorem stabilityPoly_sub_quadratic_isBigO {stages : List (ℝ × ℝ × ℝ)}
    (hcons : IsConsistentStageTriples stages) (hsym : IsSelfAdjointStageTriples stages) :
    (fun z ↦ (stabilityPoly stages).eval z - (1 - z ^ 2 / 2)) =O[𝓝 0] (fun z ↦ z ^ 4) := by
  obtain ⟨hp0, hp2, _, _⟩ := stabilityPoly_consistent_coeffs hcons hsym
  have hp1 : (stabilityPoly stages).coeff 1 = 0 := by simpa using stabilityPoly_coeff_odd hsym 0
  have hp3 : (stabilityPoly stages).coeff 3 = 0 := by simpa using stabilityPoly_coeff_odd hsym 1
  set r : Polynomial ℝ := stabilityPoly stages - (1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2)
  have hdvd : Polynomial.X ^ 4 ∣ r := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    interval_cases d <;> norm_num [hp0, hp1, hp2, hp3]
  rcases hdvd with ⟨q, hq_eq⟩
  have hball : ∀ᶠ z : ℝ in 𝓝 0, |q.eval z - q.eval 0| < 1 :=
    Metric.tendsto_nhds.mp q.continuous.continuousAt 1 zero_lt_one
  rw [Asymptotics.isBigO_iff]
  refine ⟨|q.eval 0| + 1, hball.mono fun z hz ↦ ?_⟩
  have heval : (stabilityPoly stages).eval z - (1 - z ^ 2 / 2) = z ^ 4 * q.eval z := by
    have h := congr_arg (Polynomial.eval z) hq_eq
    simp only [r, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at h
    linarith
  rw [heval, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  have htri := abs_sub_abs_le_abs_sub (q.eval z) (q.eval 0)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- At $z = 0$, the real transfer matrix of any stage-triple list equals the identity $I_2$. -/
theorem stabilityMatrix_zero (stages : List (ℝ × ℝ × ℝ)) :
    stabilityMatrix stages 0 = 1 := by
  obtain ⟨h00_0, _, h01_0, _, h10_0, _, h11_0, _⟩ := stabilityMatrixPoly_low_coeffs stages
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp [stabilityMatrix_apply, ← Polynomial.coeff_zero_eq_eval_zero, h00_0]
  · simp [stabilityMatrix_apply, ← Polynomial.coeff_zero_eq_eval_zero, h01_0]
  · simp [stabilityMatrix_apply, ← Polynomial.coeff_zero_eq_eval_zero, h10_0]
  · simp [stabilityMatrix_apply, ← Polynomial.coeff_zero_eq_eval_zero, h11_0]

/-- The constant term of `stabilityPoly stages` is $1$ for any self-adjoint stage-triple list. -/
theorem stabilityPoly_coeff_zero {stages : List (ℝ × ℝ × ℝ)}
    (hsym : IsSelfAdjointStageTriples stages) :
    (stabilityPoly stages).coeff 0 = 1 := by
  rw [← (stabilityMatrixPoly_diag_eq hsym).1]
  exact (stabilityMatrixPoly_low_coeffs stages).1

end StageMatrices

end NumericalAnalysis
