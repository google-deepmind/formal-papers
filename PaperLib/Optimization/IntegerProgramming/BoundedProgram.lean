module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Order.WithBot

import Mathlib.Tactic.Linarith

/-!
# General and Bounded Integer Linear Programming Formulations

This module provides universe-polymorphic formulations for general-form and bounded-variable
integer linear programming (ILP) problems on top of `Matrix.halfspacePolyhedron` and `integerHull`
from `PaperLib.Optimization.IntegerProgramming.Basic`:

- `Optimization.IntegerProgramming.ILPInstance`: general inequality-form ILP
  $\min \{ c^\top x \mid A x \le b,\; x \in \mathbb{Z}^n \}$.
- `Optimization.IntegerProgramming.BoundedILPInstance`: generalized ILP with explicit extended
  integer variable bounds $\min \{ c^\top x \mid A x \le b,\; x^l \le x \le x^u,\;
  x \in \mathbb{Z}^n \}$ where $x^l \in (\mathbb{Z} \cup \{-\infty\})^n$ (`WithBot ℤ`) and
  $x^u \in (\mathbb{Z} \cup \{+\infty\})^n$ (`WithTop ℤ`).
- `Optimization.IntegerProgramming.BoundedILPInstance.toFullILP`: canonical embedding of any
  bounded ILP into inequality form, preserving objective values, feasibility, and optimality.
- Coordinatewise convexity of integer feasibility (`isFeasible_add_smul_single_of_between`) and
  coordinatewise monotonicity of linear objectives (`obj_between_of_obj_le`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Peng Lin, Shaowei Cai, Mengchuan Zou, Jinkun Lin, *New Characterizations and Efficient Local
  Search for General Integer Linear Programming*, arXiv:2305.00188 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace Optimization.IntegerProgramming

/-! ### Coordinatewise integer embedding helpers -/

/-- Casting a single-coordinate integer shift `x + t • Pi.single j 1` to `ℝ`. -/
lemma intCastAddMonoidHom_add_zsmul_single {n : Type*} [DecidableEq n]
    (x : n → ℤ) (j : n) (t : ℤ) :
    (Int.castAddHom ℝ).compLeft n (x + t • Pi.single j 1) =
      (Int.castAddHom ℝ).compLeft n x + (t : ℝ) • Pi.single j (1 : ℝ) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hk]

/-- Casting a single-coordinate update `Function.update x j v` to `ℝ`. -/
lemma intCastAddMonoidHom_update {n : Type*} [DecidableEq n]
    (x : n → ℤ) (j : n) (v : ℤ) :
    (Int.castAddHom ℝ).compLeft n (Function.update x j v) =
      (Int.castAddHom ℝ).compLeft n x + ((v : ℝ) - (x j : ℝ)) • Pi.single j (1 : ℝ) := by
  ext k
  by_cases hk : k = j
  · subst hk
    simp [Pi.single_eq_same]
  · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]

/-! ### General-form Integer Linear Programming instances -/

/-- A general-form integer linear programming instance
$\min \{ c^\top x \mid A x \le b,\; x \in \mathbb{Z}^n \}$ where variable bounds, if any, are
absorbed into the linear constraint matrix $A$ and right-hand side $b$. -/
@[ext]
structure ILPInstance (m n : Type*) [Fintype n] where
  /-- Constraint coefficient matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix m n ℝ
  /-- Constraint right-hand side vector $b \in \mathbb{R}^m$. -/
  b : m → ℝ
  /-- Linear objective coefficient vector $c \in \mathbb{R}^n$. -/
  c : n → ℝ

namespace ILPInstance

variable {m n : Type*} [Fintype n]

/-- The LP-relaxation polyhedron $P = \{ x \in \mathbb{R}^n \mid A x \le b \}$ of an ILP instance,
reusing `Matrix.halfspacePolyhedron`. -/
@[expose]
def polyhedron (Q : ILPInstance m n) : Set (n → ℝ) :=
  Q.A.halfspacePolyhedron Q.b

/-- Definitional equality for `ILPInstance.polyhedron`. -/
lemma polyhedron_def (Q : ILPInstance m n) :
    Q.polyhedron = Q.A.halfspacePolyhedron Q.b :=
  rfl

/-- Membership in `Q.polyhedron` holds if and only if `Q.A.mulVec x ≤ Q.b`. -/
@[simp, grind =]
lemma mem_polyhedron_iff (Q : ILPInstance m n) {x : n → ℝ} :
    x ∈ Q.polyhedron ↔ Q.A.mulVec x ≤ Q.b :=
  Iff.rfl

/-- The LP-relaxation polyhedron of an ILP instance is convex. -/
theorem convex_polyhedron (Q : ILPInstance m n) : Convex ℝ Q.polyhedron :=
  Q.A.convex_halfspacePolyhedron Q.b

/-- The LP-relaxation polyhedron of an ILP instance is closed. -/
theorem isClosed_polyhedron (Q : ILPInstance m n) : IsClosed Q.polyhedron :=
  Q.A.isClosed_halfspacePolyhedron Q.b

/-- The integer hull $P_I = \mathrm{conv}(P \cap \mathbb{Z}^n)$ of an ILP instance. -/
@[expose]
def integerHull (Q : ILPInstance m n) : Set (n → ℝ) :=
  _root_.integerHull Q.polyhedron

/-- Definitional equality for `ILPInstance.integerHull`. -/
lemma integerHull_def (Q : ILPInstance m n) :
    Q.integerHull = _root_.integerHull Q.polyhedron :=
  rfl

/-- The linear objective value $c^\top x$ evaluated on an integer assignment `x : n → ℤ`. -/
@[expose]
def obj (Q : ILPInstance m n) (x : n → ℤ) : ℝ :=
  Q.c ⬝ᵥ (Int.castAddHom ℝ).compLeft n x

/-- Definitional equality for `ILPInstance.obj`. -/
lemma obj_def (Q : ILPInstance m n) (x : n → ℤ) :
    Q.obj x = Q.c ⬝ᵥ (Int.castAddHom ℝ).compLeft n x :=
  rfl

/-- Objective change under a single-coordinate integer shift `x + t • Pi.single j 1`. -/
lemma obj_add_zsmul_single [DecidableEq n] (Q : ILPInstance m n)
    (x : n → ℤ) (j : n) (t : ℤ) :
    Q.obj (x + t • Pi.single j 1) = Q.obj x + (t : ℝ) * Q.c j := by
  simp only [obj, intCastAddMonoidHom_add_zsmul_single, dotProduct_add, dotProduct_smul,
    dotProduct_single, mul_one, smul_eq_mul]

/-- Objective change under a positive unit step `x + Pi.single j 1`. -/
@[simp]
lemma obj_add_single [DecidableEq n] (Q : ILPInstance m n) (x : n → ℤ) (j : n) :
    Q.obj (x + Pi.single j 1) = Q.obj x + Q.c j := by
  simpa using Q.obj_add_zsmul_single x j 1

/-- Objective change under a negative unit step `x - Pi.single j 1`. -/
@[simp]
lemma obj_sub_single [DecidableEq n] (Q : ILPInstance m n) (x : n → ℤ) (j : n) :
    Q.obj (x - Pi.single j 1) = Q.obj x - Q.c j := by
  have h : x - Pi.single j (1 : ℤ) = x + (-1 : ℤ) • Pi.single j 1 := by
    simp [sub_eq_add_neg]
  rw [h, Q.obj_add_zsmul_single]
  ring

/-- Objective change under a single-coordinate update `Function.update x j v`. -/
@[simp]
lemma obj_update [DecidableEq n] (Q : ILPInstance m n) (x : n → ℤ) (j : n) (v : ℤ) :
    Q.obj (Function.update x j v) = Q.obj x + Q.c j * ((v : ℝ) - (x j : ℝ)) := by
  simp only [obj, intCastAddMonoidHom_update, dotProduct_add, dotProduct_smul,
    dotProduct_single, smul_eq_mul, one_mul, mul_comm (Q.c j)]

/-- The slack $\Delta_i(x) = b_i - (A x)_i$ of constraint `i` at integer assignment `x`. -/
@[expose]
def slack (Q : ILPInstance m n) (i : m) (x : n → ℤ) : ℝ :=
  Q.b i - Q.A.mulVec ((Int.castAddHom ℝ).compLeft n x) i

/-- Definitional equality for `ILPInstance.slack`. -/
lemma slack_def (Q : ILPInstance m n) (i : m) (x : n → ℤ) :
    Q.slack i x = Q.b i - Q.A.mulVec ((Int.castAddHom ℝ).compLeft n x) i :=
  rfl

/-- Constraint activity under a single-coordinate integer shift `x + t • Pi.single j 1`. -/
lemma mulVec_add_zsmul_single [DecidableEq n] (Q : ILPInstance m n)
    (i : m) (x : n → ℤ) (j : n) (t : ℤ) :
    Q.A.mulVec ((Int.castAddHom ℝ).compLeft n (x + t • Pi.single j 1)) i =
      Q.A.mulVec ((Int.castAddHom ℝ).compLeft n x) i + Q.A i j * (t : ℝ) := by
  rw [intCastAddMonoidHom_add_zsmul_single, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp [Matrix.mulVec_single, mul_comm]

/-- Slack change under a single-coordinate integer shift `x + t • Pi.single j 1`. -/
lemma slack_add_zsmul_single [DecidableEq n] (Q : ILPInstance m n)
    (i : m) (x : n → ℤ) (j : n) (t : ℤ) :
    Q.slack i (x + t • Pi.single j 1) = Q.slack i x - Q.A i j * (t : ℝ) := by
  simp only [slack, Q.mulVec_add_zsmul_single]
  ring

/-- Slack change under a single-coordinate update `Function.update x j v`. -/
@[simp]
lemma slack_update [DecidableEq n] (Q : ILPInstance m n)
    (i : m) (x : n → ℤ) (j : n) (v : ℤ) :
    Q.slack i (Function.update x j v) = Q.slack i x - Q.A i j * ((v : ℝ) - (x j : ℝ)) := by
  have h : Function.update x j v = x + (v - x j) • Pi.single j 1 := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [h, Q.slack_add_zsmul_single]
  push_cast
  ring

/-- Assignment `x` satisfies constraint `i` if $(A x)_i \le b_i$. -/
@[expose]
def SatisfiesConstraint (Q : ILPInstance m n) (i : m) (x : n → ℤ) : Prop :=
  Q.A.mulVec ((Int.castAddHom ℝ).compLeft n x) i ≤ Q.b i

/-- Definitional equality for `ILPInstance.SatisfiesConstraint`. -/
lemma satisfiesConstraint_def (Q : ILPInstance m n) (i : m) (x : n → ℤ) :
    Q.SatisfiesConstraint i x ↔ Q.A.mulVec ((Int.castAddHom ℝ).compLeft n x) i ≤ Q.b i :=
  Iff.rfl

/-- Constraint `i` is satisfied at `x` if and only if its slack is nonnegative. -/
@[simp, grind =]
lemma satisfiesConstraint_iff_slack_nonneg (Q : ILPInstance m n) (i : m) (x : n → ℤ) :
    Q.SatisfiesConstraint i x ↔ 0 ≤ Q.slack i x := by
  simp [SatisfiesConstraint, slack, sub_nonneg]

/-- An integer assignment `x : n → ℤ` is feasible for `Q` if its real embedding lies in
`Q.polyhedron`. -/
@[expose]
def IsFeasible (Q : ILPInstance m n) (x : n → ℤ) : Prop :=
  (Int.castAddHom ℝ).compLeft n x ∈ Q.polyhedron

/-- Definitional equality for `ILPInstance.IsFeasible`. -/
lemma isFeasible_def (Q : ILPInstance m n) (x : n → ℤ) :
    Q.IsFeasible x ↔ (Int.castAddHom ℝ).compLeft n x ∈ Q.polyhedron :=
  Iff.rfl

/-- Feasibility holds if and only if every linear constraint is satisfied. -/
lemma isFeasible_iff_forall_satisfiesConstraint (Q : ILPInstance m n) (x : n → ℤ) :
    Q.IsFeasible x ↔ ∀ i : m, Q.SatisfiesConstraint i x :=
  Iff.rfl

/-- Feasibility holds if and only if every constraint slack is nonnegative. -/
lemma isFeasible_iff_forall_slack_nonneg (Q : ILPInstance m n) (x : n → ℤ) :
    Q.IsFeasible x ↔ ∀ i : m, 0 ≤ Q.slack i x := by
  simp [isFeasible_iff_forall_satisfiesConstraint]

/-- Every feasible integer solution embeds into the integer hull `Q.integerHull`. -/
lemma intCast_mem_integerHull_of_isFeasible (Q : ILPInstance m n) {x : n → ℤ}
    (hx : Q.IsFeasible x) :
    (Int.castAddHom ℝ).compLeft n x ∈ Q.integerHull :=
  inter_intPoints_subset_integerHull Q.polyhedron ⟨hx, intCast_mem_intPoints x⟩

/-- The set of feasible integer assignments $P \cap \mathbb{Z}^n$ viewed as a subset of `n → ℤ`. -/
@[expose]
def feasibleSet (Q : ILPInstance m n) : Set (n → ℤ) :=
  {x | Q.IsFeasible x}

/-- Definitional equality for `ILPInstance.feasibleSet`. -/
lemma feasibleSet_def (Q : ILPInstance m n) :
    Q.feasibleSet = {x | Q.IsFeasible x} :=
  rfl

/-- Membership in `Q.feasibleSet` is equivalent to `Q.IsFeasible`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff (Q : ILPInstance m n) {x : n → ℤ} :
    x ∈ Q.feasibleSet ↔ Q.IsFeasible x :=
  Iff.rfl

/-- An integer assignment `x` is optimal for `Q` if it is feasible and minimizes `Q.obj` over all
feasible integer assignments. -/
@[expose]
def IsOptimal (Q : ILPInstance m n) (x : n → ℤ) : Prop :=
  Q.IsFeasible x ∧ ∀ y : n → ℤ, Q.IsFeasible y → Q.obj x ≤ Q.obj y

/-- Definitional equality for `ILPInstance.IsOptimal`. -/
lemma isOptimal_def (Q : ILPInstance m n) (x : n → ℤ) :
    Q.IsOptimal x ↔ Q.IsFeasible x ∧ ∀ y : n → ℤ, Q.IsFeasible y → Q.obj x ≤ Q.obj y :=
  Iff.rfl

/-- Optimality is equivalent to feasibility together with `IsMinOn Q.obj Q.feasibleSet x`. -/
lemma isOptimal_iff_isMinOn (Q : ILPInstance m n) {x : n → ℤ} :
    Q.IsOptimal x ↔ Q.IsFeasible x ∧ IsMinOn Q.obj Q.feasibleSet x :=
  Iff.rfl

/-- Coordinatewise convexity of ILP feasibility: if `x₁` and `x₂ = x₁ + k e_j` with `k > 0` are
both feasible for `Q`, then every intermediate integer point `x₁ + t e_j` with `0 ≤ t ≤ k` is also
feasible. -/
theorem isFeasible_add_smul_single_of_between [DecidableEq n] (Q : ILPInstance m n)
    {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (h₁ : Q.IsFeasible x₁) (h₂ : Q.IsFeasible x₂)
    (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.IsFeasible (x₁ + t • Pi.single j 1) := by
  rw [isFeasible_iff_forall_slack_nonneg] at h₁ h₂ ⊢
  intro i
  have h1i : 0 ≤ Q.slack i x₁ := h₁ i
  have h2i : 0 ≤ Q.slack i x₁ - Q.A i j * (k : ℝ) := by
    have := h₂ i
    rwa [hx₂, Q.slack_add_zsmul_single] at this
  rw [Q.slack_add_zsmul_single]
  have hkR : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := Int.cast_nonneg ht0
  have htkR : (t : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr htk
  by_cases hA : 0 ≤ Q.A i j
  · have hmul : Q.A i j * (t : ℝ) ≤ Q.A i j * (k : ℝ) := mul_le_mul_of_nonneg_left htkR hA
    linarith
  · push Not at hA
    have hmul : Q.A i j * (t : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA.le ht0R
    linarith

/-- Coordinatewise monotonicity of the linear objective: if `x₂ = x₁ + k e_j` with `k > 0` and
`obj(x₁) ≤ obj(x₂)`, then every intermediate point `x₁ + t e_j` with `0 ≤ t ≤ k` satisfies
`obj(x₁) ≤ obj(x₁ + t e_j) ≤ obj(x₂)`. -/
theorem obj_between_of_obj_le [DecidableEq n] (Q : ILPInstance m n)
    {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (hobj : Q.obj x₁ ≤ Q.obj x₂)
    (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.obj x₁ ≤ Q.obj (x₁ + t • Pi.single j 1) ∧
      Q.obj (x₁ + t • Pi.single j 1) ≤ Q.obj x₂ := by
  rw [hx₂, Q.obj_add_zsmul_single] at hobj ⊢
  rw [Q.obj_add_zsmul_single]
  have hkR : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  have ht0R : (0 : ℝ) ≤ (t : ℝ) := Int.cast_nonneg ht0
  have htkR : (t : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr htk
  have hc : 0 ≤ Q.c j := by
    have hmul : 0 ≤ (k : ℝ) * Q.c j := by linarith
    exact nonneg_of_mul_nonneg_right hmul hkR
  constructor
  · have : 0 ≤ (t : ℝ) * Q.c j := mul_nonneg ht0R hc
    linarith
  · have : (t : ℝ) * Q.c j ≤ (k : ℝ) * Q.c j := mul_le_mul_of_nonneg_right htkR hc
    linarith

end ILPInstance

/-! ### Bounded-form Integer Linear Programming instances -/

/-- A generalized ILP instance with explicit lower and upper variable bounds:
$\min \{ c^\top x \mid A x \le b,\; x^l \le x \le x^u,\; x \in \mathbb{Z}^n \}$, where
$x^l_j \in \mathbb{Z} \cup \{-\infty\}$ (`WithBot ℤ`) and
$x^u_j \in \mathbb{Z} \cup \{+\infty\}$ (`WithTop ℤ`). -/
@[ext]
structure BoundedILPInstance (m n : Type*) [Fintype n] where
  /-- Constraint coefficient matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix m n ℝ
  /-- Constraint right-hand side vector $b \in \mathbb{R}^m$. -/
  b : m → ℝ
  /-- Linear objective coefficient vector $c \in \mathbb{R}^n$. -/
  c : n → ℝ
  /-- Variable lower bounds $x^l \in (\mathbb{Z} \cup \{-\infty\})^n$. -/
  lb : n → WithBot ℤ
  /-- Variable upper bounds $x^u \in (\mathbb{Z} \cup \{+\infty\})^n$. -/
  ub : n → WithTop ℤ

namespace BoundedILPInstance

variable {m n : Type*} [Fintype n]

/-- The underlying linear-constraint ILP instance obtained by forgetting variable bounds. -/
@[expose]
def toILP (Q : BoundedILPInstance m n) : ILPInstance m n :=
  ⟨Q.A, Q.b, Q.c⟩

/-- Definitional equality for `BoundedILPInstance.toILP`. -/
lemma toILP_def (Q : BoundedILPInstance m n) :
    Q.toILP = ⟨Q.A, Q.b, Q.c⟩ :=
  rfl

/-- Projection simp lemma for `toILP.A`. -/
@[simp]
lemma toILP_A (Q : BoundedILPInstance m n) : Q.toILP.A = Q.A := rfl

/-- Projection simp lemma for `toILP.b`. -/
@[simp]
lemma toILP_b (Q : BoundedILPInstance m n) : Q.toILP.b = Q.b := rfl

/-- Projection simp lemma for `toILP.c`. -/
@[simp]
lemma toILP_c (Q : BoundedILPInstance m n) : Q.toILP.c = Q.c := rfl

/-- Objective value $c^\top x$ of an integer assignment `x` for a bounded ILP instance. -/
@[expose]
def obj (Q : BoundedILPInstance m n) (x : n → ℤ) : ℝ :=
  Q.toILP.obj x

/-- Definitional equality for `BoundedILPInstance.obj`. -/
lemma obj_def (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.obj x = Q.toILP.obj x :=
  rfl

/-- Objective change under a single-coordinate shift. -/
lemma obj_add_zsmul_single [DecidableEq n] (Q : BoundedILPInstance m n)
    (x : n → ℤ) (j : n) (t : ℤ) :
    Q.obj (x + t • Pi.single j 1) = Q.obj x + (t : ℝ) * Q.c j :=
  Q.toILP.obj_add_zsmul_single x j t

/-- Objective change under a single-coordinate update. -/
@[simp]
lemma obj_update [DecidableEq n] (Q : BoundedILPInstance m n)
    (x : n → ℤ) (j : n) (v : ℤ) :
    Q.obj (Function.update x j v) = Q.obj x + Q.c j * ((v : ℝ) - (x j : ℝ)) :=
  Q.toILP.obj_update x j v

/-- Constraint slack $\Delta_i(x) = b_i - (A x)_i$ for a bounded ILP instance. -/
@[expose]
def slack (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) : ℝ :=
  Q.toILP.slack i x

/-- Definitional equality for `BoundedILPInstance.slack`. -/
lemma slack_def (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) :
    Q.slack i x = Q.toILP.slack i x :=
  rfl

/-- Slack change under a single-coordinate shift. -/
lemma slack_add_zsmul_single [DecidableEq n] (Q : BoundedILPInstance m n)
    (i : m) (x : n → ℤ) (j : n) (t : ℤ) :
    Q.slack i (x + t • Pi.single j 1) = Q.slack i x - Q.A i j * (t : ℝ) :=
  Q.toILP.slack_add_zsmul_single i x j t

/-- Slack change under a single-coordinate update. -/
@[simp]
lemma slack_update [DecidableEq n] (Q : BoundedILPInstance m n)
    (i : m) (x : n → ℤ) (j : n) (v : ℤ) :
    Q.slack i (Function.update x j v) = Q.slack i x - Q.A i j * ((v : ℝ) - (x j : ℝ)) :=
  Q.toILP.slack_update i x j v

/-- Assignment `x` satisfies linear constraint `i` of `Q`. -/
@[expose]
def SatisfiesConstraint (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) : Prop :=
  Q.toILP.SatisfiesConstraint i x

/-- Definitional equality for `BoundedILPInstance.SatisfiesConstraint`. -/
lemma satisfiesConstraint_def (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) :
    Q.SatisfiesConstraint i x ↔ Q.toILP.SatisfiesConstraint i x :=
  Iff.rfl

/-- Constraint satisfaction is equivalent to nonnegative slack. -/
@[simp, grind =]
lemma satisfiesConstraint_iff_slack_nonneg (Q : BoundedILPInstance m n) (i : m) (x : n → ℤ) :
    Q.SatisfiesConstraint i x ↔ 0 ≤ Q.slack i x :=
  Q.toILP.satisfiesConstraint_iff_slack_nonneg i x

/-- An integer value `v` lies within the global bounds `[lb j, ub j]` of variable `j`. -/
@[expose]
def SatisfiesVarBounds (Q : BoundedILPInstance m n) (j : n) (v : ℤ) : Prop :=
  Q.lb j ≤ (v : WithBot ℤ) ∧ (v : WithTop ℤ) ≤ Q.ub j

/-- Definitional equality for `BoundedILPInstance.SatisfiesVarBounds`. -/
lemma satisfiesVarBounds_def (Q : BoundedILPInstance m n) (j : n) (v : ℤ) :
    Q.SatisfiesVarBounds j v ↔ Q.lb j ≤ (v : WithBot ℤ) ∧ (v : WithTop ℤ) ≤ Q.ub j :=
  Iff.rfl

/-- `v` satisfies the bounds of variable `j` iff `l ≤ v` for finite lower bound `l` and `v ≤ u`
for finite upper bound `u`. -/
lemma satisfiesVarBounds_iff (Q : BoundedILPInstance m n) (j : n) (v : ℤ) :
    Q.SatisfiesVarBounds j v ↔
      (∀ l : ℤ, Q.lb j = (l : WithBot ℤ) → l ≤ v) ∧
        (∀ u : ℤ, Q.ub j = (u : WithTop ℤ) → v ≤ u) := by
  constructor
  · rintro ⟨hl, hu⟩
    refine ⟨fun l hlj ↦ ?_, fun u huj ↦ ?_⟩
    · rw [hlj] at hl; exact WithBot.coe_le_coe.mp hl
    · rw [huj] at hu; exact WithTop.coe_le_coe.mp hu
  · rintro ⟨hl, hu⟩
    constructor
    · cases h : Q.lb j with
      | bot => exact bot_le
      | coe l => exact WithBot.coe_le_coe.mpr (hl l h)
    · cases h : Q.ub j with
      | top => exact le_top
      | coe u => exact WithTop.coe_le_coe.mpr (hu u h)

/-- An integer assignment `x` satisfies all global variable bounds of `Q`. -/
@[expose]
def SatisfiesBounds (Q : BoundedILPInstance m n) (x : n → ℤ) : Prop :=
  ∀ j : n, Q.SatisfiesVarBounds j (x j)

/-- Definitional equality for `BoundedILPInstance.SatisfiesBounds`. -/
lemma satisfiesBounds_def (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.SatisfiesBounds x ↔ ∀ j : n, Q.SatisfiesVarBounds j (x j) :=
  Iff.rfl

/-- Updating a single coordinate `j` to a value `v` within `[lb j, ub j]` preserves
`SatisfiesBounds`. -/
lemma satisfiesBounds_update [DecidableEq n] (Q : BoundedILPInstance m n) {x : n → ℤ} {j : n}
    {v : ℤ} (hx : Q.SatisfiesBounds x) (hv : Q.SatisfiesVarBounds j v) :
    Q.SatisfiesBounds (Function.update x j v) := by
  intro k
  by_cases hk : k = j
  · subst hk; simpa using hv
  · simpa [Function.update_of_ne hk] using hx k

/-- An integer assignment `x` is feasible for a bounded ILP instance if it satisfies every linear
constraint in `A x ≤ b` and every variable bound `lb ≤ x ≤ ub`. -/
@[expose]
def IsFeasible (Q : BoundedILPInstance m n) (x : n → ℤ) : Prop :=
  Q.toILP.IsFeasible x ∧ Q.SatisfiesBounds x

/-- Definitional equality for `BoundedILPInstance.IsFeasible`. -/
lemma isFeasible_def (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.IsFeasible x ↔ Q.toILP.IsFeasible x ∧ Q.SatisfiesBounds x :=
  Iff.rfl

/-- The set of feasible integer solutions of a bounded ILP instance. -/
@[expose]
def feasibleSet (Q : BoundedILPInstance m n) : Set (n → ℤ) :=
  {x | Q.IsFeasible x}

/-- Definitional equality for `BoundedILPInstance.feasibleSet`. -/
lemma feasibleSet_def (Q : BoundedILPInstance m n) :
    Q.feasibleSet = {x | Q.IsFeasible x} :=
  rfl

/-- Membership in `Q.feasibleSet` is equivalent to `Q.IsFeasible`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff (Q : BoundedILPInstance m n) {x : n → ℤ} :
    x ∈ Q.feasibleSet ↔ Q.IsFeasible x :=
  Iff.rfl

/-- An integer assignment `x` is optimal for a bounded ILP instance if it is feasible and
minimizes `Q.obj` over all feasible integer assignments. -/
@[expose]
def IsOptimal (Q : BoundedILPInstance m n) (x : n → ℤ) : Prop :=
  Q.IsFeasible x ∧ ∀ y : n → ℤ, Q.IsFeasible y → Q.obj x ≤ Q.obj y

/-- Definitional equality for `BoundedILPInstance.IsOptimal`. -/
lemma isOptimal_def (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.IsOptimal x ↔ Q.IsFeasible x ∧ ∀ y : n → ℤ, Q.IsFeasible y → Q.obj x ≤ Q.obj y :=
  Iff.rfl

/-- A bounded ILP instance is a 0-1 (binary) ILP instance if every variable has lower bound `0`
and upper bound `1`. -/
@[expose]
def IsBinary (Q : BoundedILPInstance m n) : Prop :=
  ∀ j : n, Q.lb j = (0 : ℤ) ∧ Q.ub j = (1 : ℤ)

/-- Definitional equality for `BoundedILPInstance.IsBinary`. -/
lemma isBinary_def (Q : BoundedILPInstance m n) :
    Q.IsBinary ↔ ∀ j : n, Q.lb j = (0 : ℤ) ∧ Q.ub j = (1 : ℤ) :=
  Iff.rfl

/-- For a binary ILP instance, any feasible assignment takes values in `{0, 1}`. -/
lemma eq_zero_or_one_of_isBinary (Q : BoundedILPInstance m n) (hbin : Q.IsBinary)
    {x : n → ℤ} (hx : Q.IsFeasible x) (j : n) :
    x j = 0 ∨ x j = 1 := by
  have ⟨hl, hu⟩ := (Q.satisfiesVarBounds_iff j (x j)).mp (hx.2 j)
  have h0 : 0 ≤ x j := hl 0 (hbin j).1
  have h1 : x j ≤ 1 := hu 1 (hbin j).2
  omega

/-- Row index type for absorbing finite lower and upper bounds of `Q` into a general-form
`ILPInstance`: original linear constraints `m`, finite lower bounds, and finite upper bounds. -/
abbrev FullRowIndex (Q : BoundedILPInstance m n) : Type _ :=
  m ⊕ ({j : n // Q.lb j ≠ ⊥} ⊕ {j : n // Q.ub j ≠ ⊤})

/-- Canonical embedding of a `BoundedILPInstance` into a general-form `ILPInstance` by appending
rows $-x_j \le -x_j^l$ for each finite lower bound and $x_j \le x_j^u$ for each finite upper
bound. -/
@[expose]
noncomputable def toFullILP (Q : BoundedILPInstance m n) :
    ILPInstance Q.FullRowIndex n := by
  classical
  refine
    { A := fun r k ↦ match r with
        | Sum.inl i => Q.A i k
        | Sum.inr (Sum.inl j) => if k = j.val then -1 else 0
        | Sum.inr (Sum.inr j) => if k = j.val then 1 else 0
      b := fun r ↦ match r with
        | Sum.inl i => Q.b i
        | Sum.inr (Sum.inl j) => -((Q.lb j.val).unbot j.property : ℝ)
        | Sum.inr (Sum.inr j) => ((Q.ub j.val).untop j.property : ℝ)
      c := Q.c }

/-- `toFullILP` preserves the objective function identically. -/
@[simp]
lemma toFullILP_obj (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.toFullILP.obj x = Q.obj x :=
  rfl

/-- An integer assignment is feasible for `Q.toFullILP` if and only if it is feasible for `Q`. -/
@[simp]
theorem toFullILP_isFeasible_iff (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.toFullILP.IsFeasible x ↔ Q.IsFeasible x := by
  classical
  rw [ILPInstance.isFeasible_iff_forall_satisfiesConstraint, isFeasible_def,
    ILPInstance.isFeasible_iff_forall_satisfiesConstraint, satisfiesBounds_def]
  constructor
  · intro h
    refine ⟨fun i ↦ h (Sum.inl i), fun j ↦ (Q.satisfiesVarBounds_iff j (x j)).mpr ⟨?_, ?_⟩⟩
    · intro l hlj
      have hne : Q.lb j ≠ ⊥ := by rw [hlj]; exact WithBot.coe_ne_bot
      have hrow := h (Sum.inr (Sum.inl ⟨j, hne⟩))
      simp only [ILPInstance.SatisfiesConstraint, toFullILP, Matrix.mulVec, dotProduct,
        AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom] at hrow
      have hsum : (∑ k : n, (if k = j then (-1 : ℝ) else 0) * (x k : ℝ)) = -(x j : ℝ) := by
        simp [Finset.sum_ite_eq']
      rw [hsum] at hrow
      have hunbot : (Q.lb j).unbot hne = l := by
        rw [WithBot.unbot_eq_iff]; exact hlj
      rw [hunbot] at hrow
      have hle : (l : ℝ) ≤ (x j : ℝ) := by linarith
      exact Int.cast_le.mp hle
    · intro u huj
      have hne : Q.ub j ≠ ⊤ := by rw [huj]; exact WithTop.coe_ne_top
      have hrow := h (Sum.inr (Sum.inr ⟨j, hne⟩))
      simp only [ILPInstance.SatisfiesConstraint, toFullILP, Matrix.mulVec, dotProduct,
        AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom] at hrow
      have hsum : (∑ k : n, (if k = j then (1 : ℝ) else 0) * (x k : ℝ)) = (x j : ℝ) := by
        simp [Finset.sum_ite_eq']
      rw [hsum] at hrow
      have huntop : (Q.ub j).untop hne = u := by
        rw [WithTop.untop_eq_iff]; exact huj
      rw [huntop] at hrow
      exact Int.cast_le.mp hrow
  · rintro ⟨hlin, hbnd⟩ r
    rcases r with i | ⟨⟨j, hne⟩ | ⟨j, hne⟩⟩
    · exact hlin i
    · simp only [ILPInstance.SatisfiesConstraint, toFullILP, Matrix.mulVec, dotProduct,
        AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom]
      have hsum : (∑ k : n, (if k = j then (-1 : ℝ) else 0) * (x k : ℝ)) = -(x j : ℝ) := by
        simp [Finset.sum_ite_eq']
      rw [hsum]
      have hle : (Q.lb j).unbot hne ≤ x j :=
        ((Q.satisfiesVarBounds_iff j (x j)).mp (hbnd j)).1 _ (WithBot.coe_unbot _ hne).symm
      have hleR : ((Q.lb j).unbot hne : ℝ) ≤ (x j : ℝ) := Int.cast_le.mpr hle
      linarith
    · simp only [ILPInstance.SatisfiesConstraint, toFullILP, Matrix.mulVec, dotProduct,
        AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom]
      have hsum : (∑ k : n, (if k = j then (1 : ℝ) else 0) * (x k : ℝ)) = (x j : ℝ) := by
        simp [Finset.sum_ite_eq']
      rw [hsum]
      have hle : x j ≤ (Q.ub j).untop hne :=
        ((Q.satisfiesVarBounds_iff j (x j)).mp (hbnd j)).2 _ (WithTop.coe_untop _ hne).symm
      exact Int.cast_le.mpr hle

/-- Optimality for `Q.toFullILP` coincides with optimality for `Q`. -/
@[simp]
theorem toFullILP_isOptimal_iff (Q : BoundedILPInstance m n) (x : n → ℤ) :
    Q.toFullILP.IsOptimal x ↔ Q.IsOptimal x := by
  simp [ILPInstance.IsOptimal, IsOptimal]

/-- Coordinatewise convexity of feasibility for bounded ILP instances. -/
theorem isFeasible_add_smul_single_of_between [DecidableEq n] (Q : BoundedILPInstance m n)
    {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (h₁ : Q.IsFeasible x₁) (h₂ : Q.IsFeasible x₂)
    (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.IsFeasible (x₁ + t • Pi.single j 1) := by
  rw [← Q.toFullILP_isFeasible_iff] at h₁ h₂ ⊢
  exact Q.toFullILP.isFeasible_add_smul_single_of_between hk hx₂ h₁ h₂ ht0 htk

/-- Coordinatewise monotonicity of the linear objective for bounded ILP instances. -/
theorem obj_between_of_obj_le [DecidableEq n] (Q : BoundedILPInstance m n)
    {x₁ x₂ : n → ℤ} {j : n} {k t : ℤ}
    (hk : 0 < k) (hx₂ : x₂ = x₁ + k • Pi.single j 1)
    (hobj : Q.obj x₁ ≤ Q.obj x₂)
    (ht0 : 0 ≤ t) (htk : t ≤ k) :
    Q.obj x₁ ≤ Q.obj (x₁ + t • Pi.single j 1) ∧
      Q.obj (x₁ + t • Pi.single j 1) ≤ Q.obj x₂ :=
  Q.toILP.obj_between_of_obj_le hk hx₂ hobj ht0 htk

/-- Canonical binary-variable bounded ILP instance on `[0, 1]^n` with linear constraints `(A, b)`
and objective `c`. -/
@[expose]
def ofBinary (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) : BoundedILPInstance m n where
  A := A
  b := b
  c := c
  lb := fun _ ↦ (0 : ℤ)
  ub := fun _ ↦ (1 : ℤ)

/-- Every `ofBinary` instance satisfies `IsBinary`. -/
theorem isBinary_ofBinary (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) :
    (ofBinary A b c).IsBinary :=
  fun _ ↦ ⟨rfl, rfl⟩

end BoundedILPInstance

end Optimization.IntegerProgramming
