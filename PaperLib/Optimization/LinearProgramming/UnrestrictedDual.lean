module

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Unrestricted-Variable Inequality Linear Programming Duality

This module develops primal–dual linear programming theory for inequality-constrained linear
programs with **sign-unrestricted** primal variables $\min \{c^\top x : A x \ge b\}$ ($x \in K^n$)
and dual $\max \{b^\top y : A^\top y = c,\; y \ge 0\}$ ($y \in K^m$):

1. **Primal–dual definitions and row-stacked decompositions**: sign-unrestricted inequality primal
   feasibility (`IsUnrestrictedIneqPrimalFeasible`), primal optimality
   (`IsUnrestrictedIneqPrimalOptimal`), dual feasibility (`IsUnrestrictedIneqDualFeasible`), and
   dual optimality (`IsUnrestrictedIneqDualOptimal`), together with two-block `Matrix.fromRows`
   characterizations (`isUnrestrictedIneqPrimalFeasible_fromRows_iff`,
   `fromRows_transpose_mulVec`,
   `isUnrestrictedIneqDualFeasible_fromRows_iff`) and Sigma-indexed scenario row stacking
   (`sigmaRowMatrix`, `isUnrestrictedIneqPrimalFeasible_sigmaRowMatrix_iff`,
   `sigmaRowMatrix_transpose_mulVec`, `sigma_dotProduct`,
   `isUnrestrictedIneqDualFeasible_sigmaRowMatrix_iff`).
2. **Weak duality and complementary slackness**: weak duality over ordered commutative semirings
   (`unrestrictedIneq_weak_duality`), exact duality-gap identities
   (`unrestrictedIneq_primalObj_sub_dualObj_eq`,
   `unrestrictedIneq_primalObj_sub_dualObj_eq_of_transpose_mulVec_eq`), and complementary slackness
   optimality characterizations (`unrestrictedIneq_complementary_slackness_iff`,
   `isUnrestrictedIneqPrimalOptimal_of_complementary_slackness`,
   `isUnrestrictedIneqDualOptimal_of_complementary_slackness`).
3. **Unconditional strong duality over linearly ordered fields**: variable-splitting reduction
   $x = x^+ - x^-$ (`Matrix.fromCols A (-A)`, `Sum.elim c (-c)`) and dual standard-form
   transposition yielding lower-bound dual feasibility
   (`exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le`), universal lower-bound
   duality (`forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible`), primal/dual
   optimality transfer, zero-gap characterizations, simultaneous attainment from joint feasibility
   or boundedness below, and `ℝ`-valued `sInf`/`sSup` optimal-value identities.
4. **Nontrivial `Fin 2` witnesses and hypothesis sharpness**: positive and negative witnesses on
   `Fin 2 → ℝ` for all four predicates, an explicit coupled `2 × 2` strong-duality witness whose
   primal optimal vector has a strictly negative coordinate
   (`exists_unrestrictedIneqStrongDuality_neg_coord_witness_fin2`), and sharpness counterexamples
   on `Fin 2 → ℚ` and `Fin 2 → ℝ` when primal feasibility is omitted.

## Main declarations

- `LinearProgramming.IsUnrestrictedIneqPrimalFeasible`,
  `LinearProgramming.IsUnrestrictedIneqPrimalOptimal`,
  `LinearProgramming.IsUnrestrictedIneqDualFeasible`,
  `LinearProgramming.IsUnrestrictedIneqDualOptimal`.
- `LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff`,
  `LinearProgramming.fromRows_transpose_mulVec`,
  `LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff`,
  `LinearProgramming.sigmaRowMatrix`,
  `LinearProgramming.isUnrestrictedIneqPrimalFeasible_sigmaRowMatrix_iff`,
  `LinearProgramming.sigmaRowMatrix_transpose_mulVec`,
  `LinearProgramming.sigma_dotProduct`,
  `LinearProgramming.isUnrestrictedIneqDualFeasible_sigmaRowMatrix_iff`.
- `LinearProgramming.unrestrictedIneq_weak_duality`,
  `LinearProgramming.unrestrictedIneq_primalObj_sub_dualObj_eq`,
  `LinearProgramming.unrestrictedIneq_primalObj_sub_dualObj_eq_of_transpose_mulVec_eq`,
  `LinearProgramming.unrestrictedIneq_complementary_slackness_iff`,
  `LinearProgramming.isUnrestrictedIneqPrimalOptimal_of_complementary_slackness`,
  `LinearProgramming.isUnrestrictedIneqDualOptimal_of_complementary_slackness`.
- `LinearProgramming.exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le`,
  `LinearProgramming.forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible`,
  `LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal`,
  `LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal`,
  `LinearProgramming.exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal`,
  `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_of_isUnrestrictedIneqDualOptimal`,
  `LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq`,
  `LinearProgramming.isUnrestrictedIneqDualOptimal_iff_exists_isUnrestrictedIneqPrimalFeasible_eq`,
  `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible`,
  `LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow`,
  `LinearProgramming.IsUnrestrictedIneqPrimalOptimal.dotProduct_eq_sInf`,
  `LinearProgramming.IsUnrestrictedIneqDualOptimal.dotProduct_eq_sSup`,
  `LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible`,
  `LinearProgramming.sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_bddBelow`.
- `LinearProgramming.exists_unrestrictedIneqStrongDuality_neg_coord_witness_fin2`,
  `LinearProgramming.exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2`,
  `LinearProgramming.exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2_rat`,
  `LinearProgramming.exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2_real`.

## References

* Marius Roland, Alexandre Forel, Thibaut Vidal, *Adaptive Partitioning for Chance-Constrained
  Problems with Finite Support*, arXiv:2312.13180 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace LinearProgramming

/-! ### Unrestricted-variable inequality LP definitions and row-stacked decompositions -/

section UnrestrictedIneqPrimalDefs
variable {m n R : Type*} [Fintype n] [CommSemiring R] [PartialOrder R]

/-- Primal feasibility for an inequality-form LP with sign-unrestricted variables:
`b i ≤ (A *ᵥ x) i` for all `i`. -/
def IsUnrestrictedIneqPrimalFeasible (A : Matrix m n R) (b : m → R) (x : n → R) : Prop :=
  ∀ i, b i ≤ (A *ᵥ x) i

lemma isUnrestrictedIneqPrimalFeasible_def (A : Matrix m n R) (b : m → R) (x : n → R) :
    IsUnrestrictedIneqPrimalFeasible A b x = ∀ i, b i ≤ (A *ᵥ x) i := rfl

variable {A : Matrix m n R} {b : m → R} {c x x' : n → R}

@[simp, grind =] lemma isUnrestrictedIneqPrimalFeasible_iff :
    IsUnrestrictedIneqPrimalFeasible A b x ↔ ∀ i, b i ≤ (A *ᵥ x) i := .rfl

/-- An unrestricted inequality-form primal feasible vector satisfies `b i ≤ (A *ᵥ x) i` for every
`i`. -/
theorem IsUnrestrictedIneqPrimalFeasible.le_mulVec
    (hx : IsUnrestrictedIneqPrimalFeasible A b x) (i : m) :
    b i ≤ (A *ᵥ x) i := hx i

/-- Nonnegative-variable inequality primal feasibility implies sign-unrestricted inequality primal
feasibility. -/
theorem IsIneqPrimalFeasible.to_isUnrestrictedIneqPrimalFeasible
    (hx : IsIneqPrimalFeasible A b x) :
    IsUnrestrictedIneqPrimalFeasible A b x := hx.le_mulVec

/-- Nonnegative-variable inequality primal feasibility is equivalent to sign-unrestricted inequality
primal feasibility together with coordinatewise nonnegativity. -/
theorem isIneqPrimalFeasible_iff_isUnrestrictedIneqPrimalFeasible_and_nonneg :
    IsIneqPrimalFeasible A b x ↔ IsUnrestrictedIneqPrimalFeasible A b x ∧ ∀ j, 0 ≤ x j := .rfl

/-- Primal optimality for an inequality-form LP with sign-unrestricted variables: `x` is primal
feasible and minimizes `c ⬝ᵥ x` over all primal feasible vectors. -/
def IsUnrestrictedIneqPrimalOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (x : n → R) :
    Prop :=
  IsUnrestrictedIneqPrimalFeasible A b x ∧
    ∀ x', IsUnrestrictedIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isUnrestrictedIneqPrimalOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R)
    (x : n → R) :
    IsUnrestrictedIneqPrimalOptimal A b c x =
      (IsUnrestrictedIneqPrimalFeasible A b x ∧
        ∀ x', IsUnrestrictedIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =] lemma isUnrestrictedIneqPrimalOptimal_iff :
    IsUnrestrictedIneqPrimalOptimal A b c x ↔
      IsUnrestrictedIneqPrimalFeasible A b x ∧
        ∀ x', IsUnrestrictedIneqPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x' := .rfl

/-- An unrestricted inequality-form primal optimal vector is primal feasible. -/
theorem IsUnrestrictedIneqPrimalOptimal.isUnrestrictedIneqPrimalFeasible
    (hx : IsUnrestrictedIneqPrimalOptimal A b c x) :
    IsUnrestrictedIneqPrimalFeasible A b x := hx.1

/-- An unrestricted inequality-form primal optimal vector minimizes `c ⬝ᵥ x` over all feasible
vectors. -/
theorem IsUnrestrictedIneqPrimalOptimal.le_dotProduct
    (hx : IsUnrestrictedIneqPrimalOptimal A b c x)
    (hx' : IsUnrestrictedIneqPrimalFeasible A b x') : c ⬝ᵥ x ≤ c ⬝ᵥ x' := hx.2 x' hx'

/-- Block-row primal feasibility characterization for `Matrix.fromRows A₁ A₂` and
`Sum.elim b₁ b₂`. -/
theorem isUnrestrictedIneqPrimalFeasible_fromRows_iff {m₁ m₂ : Type*}
    {A₁ : Matrix m₁ n R} {A₂ : Matrix m₂ n R} {b₁ : m₁ → R} {b₂ : m₂ → R} {x : n → R} :
    IsUnrestrictedIneqPrimalFeasible (Matrix.fromRows A₁ A₂) (Sum.elim b₁ b₂) x ↔
      IsUnrestrictedIneqPrimalFeasible A₁ b₁ x ∧ IsUnrestrictedIneqPrimalFeasible A₂ b₂ x := by
  simp [isUnrestrictedIneqPrimalFeasible_iff]

end UnrestrictedIneqPrimalDefs

section UnrestrictedIneqDualDefs
variable {m n R : Type*} [Fintype m] [CommSemiring R] [PartialOrder R]

/-- Dual feasibility for an inequality-form LP with sign-unrestricted primal variables:
`Aᵀ *ᵥ y = c` and `0 ≤ y i` for all `i`. -/
def IsUnrestrictedIneqDualFeasible (A : Matrix m n R) (c : n → R) (y : m → R) : Prop :=
  Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i

lemma isUnrestrictedIneqDualFeasible_def (A : Matrix m n R) (c : n → R) (y : m → R) :
    IsUnrestrictedIneqDualFeasible A c y = (Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i) := rfl

variable {A : Matrix m n R} {b y y' : m → R} {c : n → R}

@[simp, grind =] lemma isUnrestrictedIneqDualFeasible_iff :
    IsUnrestrictedIneqDualFeasible A c y ↔ Aᵀ *ᵥ y = c ∧ ∀ i, 0 ≤ y i := .rfl

/-- An unrestricted inequality-form dual feasible vector satisfies `Aᵀ *ᵥ y = c`. -/
theorem IsUnrestrictedIneqDualFeasible.transpose_mulVec_eq
    (hy : IsUnrestrictedIneqDualFeasible A c y) :
    Aᵀ *ᵥ y = c := hy.1

/-- Every coordinate of an unrestricted inequality-form dual feasible vector is nonnegative. -/
theorem IsUnrestrictedIneqDualFeasible.nonneg
    (hy : IsUnrestrictedIneqDualFeasible A c y) (i : m) :
    0 ≤ y i := hy.2 i

/-- Unrestricted inequality-form dual feasibility implies nonnegative-variable inequality-form dual
feasibility. -/
theorem IsUnrestrictedIneqDualFeasible.to_isIneqDualFeasible
    (hy : IsUnrestrictedIneqDualFeasible A c y) :
    IsIneqDualFeasible A c y :=
  ⟨fun j ↦ (congrFun hy.transpose_mulVec_eq j).le, hy.nonneg⟩

/-- Unrestricted inequality-form dual feasibility implies standard-form dual feasibility. -/
theorem IsUnrestrictedIneqDualFeasible.to_isDualFeasible
    (hy : IsUnrestrictedIneqDualFeasible A c y) :
    IsDualFeasible A c y :=
  hy.to_isIneqDualFeasible.to_isDualFeasible

/-- Unrestricted inequality-form dual feasibility for `(A, c)` coincides with standard-form primal
feasibility for `(Aᵀ, c)`. -/
theorem isUnrestrictedIneqDualFeasible_iff_isPrimalFeasible_transpose :
    IsUnrestrictedIneqDualFeasible A c y ↔ IsPrimalFeasible Aᵀ c y := .rfl

/-- Dual optimality for an inequality-form LP with sign-unrestricted primal variables: `y` is dual
feasible and maximizes `b ⬝ᵥ y` over all dual feasible vectors. -/
def IsUnrestrictedIneqDualOptimal (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    Prop :=
  IsUnrestrictedIneqDualFeasible A c y ∧
    ∀ y', IsUnrestrictedIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

lemma isUnrestrictedIneqDualOptimal_def (A : Matrix m n R) (b : m → R) (c : n → R) (y : m → R) :
    IsUnrestrictedIneqDualOptimal A b c y =
      (IsUnrestrictedIneqDualFeasible A c y ∧
        ∀ y', IsUnrestrictedIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y) := rfl

@[simp, grind =] lemma isUnrestrictedIneqDualOptimal_iff :
    IsUnrestrictedIneqDualOptimal A b c y ↔
      IsUnrestrictedIneqDualFeasible A c y ∧
        ∀ y', IsUnrestrictedIneqDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y := .rfl

/-- An unrestricted inequality-form dual optimal vector is dual feasible. -/
theorem IsUnrestrictedIneqDualOptimal.isUnrestrictedIneqDualFeasible
    (hy : IsUnrestrictedIneqDualOptimal A b c y) :
    IsUnrestrictedIneqDualFeasible A c y := hy.1

/-- An unrestricted inequality-form dual optimal vector maximizes `b ⬝ᵥ y` over all dual feasible
vectors. -/
theorem IsUnrestrictedIneqDualOptimal.dotProduct_le
    (hy : IsUnrestrictedIneqDualOptimal A b c y)
    (hy' : IsUnrestrictedIneqDualFeasible A c y') : b ⬝ᵥ y' ≤ b ⬝ᵥ y := hy.2 y' hy'

end UnrestrictedIneqDualDefs

section BlockRowDual

/-- Transpose matrix-vector product of a row-stacked matrix `Matrix.fromRows A₁ A₂` against
`Sum.elim y₁ y₂`. -/
@[simp] theorem fromRows_transpose_mulVec {m₁ m₂ n R : Type*} [Fintype m₁] [Fintype m₂]
    [Semiring R] (A₁ : Matrix m₁ n R) (A₂ : Matrix m₂ n R) (y₁ : m₁ → R) (y₂ : m₂ → R) :
    (Matrix.fromRows A₁ A₂)ᵀ *ᵥ Sum.elim y₁ y₂ = A₁ᵀ *ᵥ y₁ + A₂ᵀ *ᵥ y₂ := by
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim]

/-- Block-row dual feasibility characterization for `Matrix.fromRows A₁ A₂` and
`Sum.elim y₁ y₂`. -/
theorem isUnrestrictedIneqDualFeasible_fromRows_iff {m₁ m₂ n R : Type*}
    [Fintype m₁] [Fintype m₂] [CommSemiring R] [PartialOrder R]
    {A₁ : Matrix m₁ n R} {A₂ : Matrix m₂ n R} {c : n → R} {y₁ : m₁ → R} {y₂ : m₂ → R} :
    IsUnrestrictedIneqDualFeasible (Matrix.fromRows A₁ A₂) c (Sum.elim y₁ y₂) ↔
      A₁ᵀ *ᵥ y₁ + A₂ᵀ *ᵥ y₂ = c ∧ (∀ i₁, 0 ≤ y₁ i₁) ∧ ∀ i₂, 0 ≤ y₂ i₂ := by
  rw [isUnrestrictedIneqDualFeasible_iff, fromRows_transpose_mulVec, Sum.forall]
  exact and_congr_right' .rfl

end BlockRowDual

section SigmaRowMatrix

/-- Sigma-indexed row-stacked matrix assembling a family `A : ∀ s : S, Matrix (κ s) n R` into a
single matrix with row index `Σ s, κ s`. -/
def sigmaRowMatrix {S n R : Type*} {κ : S → Type*}
    (A : ∀ s : S, Matrix (κ s) n R) : Matrix (Σ s, κ s) n R :=
  Matrix.of fun i j ↦ A i.1 i.2 j

lemma sigmaRowMatrix_def {S n R : Type*} {κ : S → Type*}
    (A : ∀ s : S, Matrix (κ s) n R) :
    sigmaRowMatrix A = Matrix.of fun i j ↦ A i.1 i.2 j := rfl

@[simp, grind =] lemma sigmaRowMatrix_apply {S n R : Type*} {κ : S → Type*}
    (A : ∀ s : S, Matrix (κ s) n R) (i : Σ s, κ s) (j : n) :
    sigmaRowMatrix A i j = A i.1 i.2 j := rfl

@[simp, grind =] lemma sigmaRowMatrix_mulVec_apply {S n R : Type*} {κ : S → Type*}
    [Fintype n] [NonUnitalNonAssocSemiring R]
    (A : ∀ s : S, Matrix (κ s) n R) (x : n → R) (i : Σ s, κ s) :
    (sigmaRowMatrix A *ᵥ x) i = (A i.1 *ᵥ x) i.2 := by
  simp [Matrix.mulVec, dotProduct]

/-- Scenario-indexed primal feasibility characterization for `sigmaRowMatrix A`: `x` is primal
feasible for `sigmaRowMatrix A` and `fun i ↦ b i.1 i.2` iff `x` is primal feasible for `A s` and
`b s` for every `s : S` (without requiring `S` or `κ s` to be finite). -/
theorem isUnrestrictedIneqPrimalFeasible_sigmaRowMatrix_iff {S n R : Type*} {κ : S → Type*}
    [Fintype n] [CommSemiring R] [PartialOrder R]
    {A : ∀ s : S, Matrix (κ s) n R} {b : ∀ s : S, κ s → R} {x : n → R} :
    IsUnrestrictedIneqPrimalFeasible (sigmaRowMatrix A) (fun i ↦ b i.1 i.2) x ↔
      ∀ s : S, IsUnrestrictedIneqPrimalFeasible (A s) (b s) x := by
  simp [isUnrestrictedIneqPrimalFeasible_iff, Sigma.forall]

/-- Transpose matrix-vector product of `sigmaRowMatrix A` decomposes as the sum over `s : S` of
`(A s)ᵀ *ᵥ fun k ↦ y ⟨s, k⟩`. -/
theorem sigmaRowMatrix_transpose_mulVec {S n R : Type*} {κ : S → Type*}
    [Fintype S] [∀ s, Fintype (κ s)] [NonUnitalNonAssocSemiring R]
    (A : ∀ s : S, Matrix (κ s) n R) (y : (Σ s, κ s) → R) :
    (sigmaRowMatrix A)ᵀ *ᵥ y = ∑ s : S, (A s)ᵀ *ᵥ fun k ↦ y ⟨s, k⟩ := by
  ext j
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_sigma]

/-- Dot product over a Sigma index type `Σ s, κ s` decomposes as the sum over `s : S` of scenario
block dot products `(fun k ↦ u ⟨s, k⟩) ⬝ᵥ (fun k ↦ v ⟨s, k⟩)`. -/
theorem sigma_dotProduct {S R : Type*} {κ : S → Type*}
    [Fintype S] [∀ s, Fintype (κ s)] [Mul R] [AddCommMonoid R]
    (u v : (Σ s, κ s) → R) :
    u ⬝ᵥ v = ∑ s : S, (fun k ↦ u ⟨s, k⟩) ⬝ᵥ (fun k ↦ v ⟨s, k⟩) := by
  simp [dotProduct, Fintype.sum_sigma]

/-- Dual feasibility characterization for `sigmaRowMatrix A` over finite scenario/row index types:
`y` is dual feasible iff `∑ s, (A s)ᵀ *ᵥ (fun k ↦ y ⟨s, k⟩) = c` and `0 ≤ y ⟨s, k⟩` for all
`s` and `k`. -/
theorem isUnrestrictedIneqDualFeasible_sigmaRowMatrix_iff {S n R : Type*} {κ : S → Type*}
    [Fintype S] [∀ s, Fintype (κ s)] [CommSemiring R] [PartialOrder R]
    {A : ∀ s : S, Matrix (κ s) n R} {c : n → R} {y : (Σ s, κ s) → R} :
    IsUnrestrictedIneqDualFeasible (sigmaRowMatrix A) c y ↔
      (∑ s : S, (A s)ᵀ *ᵥ fun k ↦ y ⟨s, k⟩) = c ∧ ∀ (s : S) (k : κ s), 0 ≤ y ⟨s, k⟩ := by
  rw [isUnrestrictedIneqDualFeasible_iff, sigmaRowMatrix_transpose_mulVec, Sigma.forall]

end SigmaRowMatrix

/-! ### Weak duality and complementary slackness -/

section UnrestrictedIneqWeakDuality
variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R]

/-- **Unrestricted-variable inequality weak LP duality** over an ordered commutative semiring: for
any primal feasible `x` and dual feasible `y`, `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem unrestrictedIneq_weak_duality {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}
    (hx : IsUnrestrictedIneqPrimalFeasible A b x)
    (hy : IsUnrestrictedIneqDualFeasible A c y) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  have h1 : b ⬝ᵥ y ≤ (A *ᵥ x) ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx.le_mulVec i) (hy.nonneg i)
  have h2 : (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
    rw [dotProduct_comm (A *ᵥ x) y, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hy.transpose_mulVec_eq] at h2
  exact h1.trans_eq h2

end UnrestrictedIneqWeakDuality

section UnrestrictedIneqComplementarySlackness
variable {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]

/-- Exact duality-gap identity for an unrestricted-variable inequality LP: for any `x` and `y`,
`c ⬝ᵥ x - b ⬝ᵥ y = (c - Aᵀ *ᵥ y) ⬝ᵥ x + (A *ᵥ x - b) ⬝ᵥ y`. -/
theorem unrestrictedIneq_primalObj_sub_dualObj_eq (A : Matrix m n R) (b : m → R) (c x : n → R)
    (y : m → R) :
    c ⬝ᵥ x - b ⬝ᵥ y = (c - Aᵀ *ᵥ y) ⬝ᵥ x + (A *ᵥ x - b) ⬝ᵥ y := by
  have hswap : (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [sub_dotProduct, sub_dotProduct, hswap]
  ring

/-- When `Aᵀ *ᵥ y = c`, the primal–dual objective gap simplifies to `(A *ᵥ x - b) ⬝ᵥ y`. -/
theorem unrestrictedIneq_primalObj_sub_dualObj_eq_of_transpose_mulVec_eq
    {A : Matrix m n R} {c : n → R} {y : m → R} (hy : Aᵀ *ᵥ y = c) (b : m → R) (x : n → R) :
    c ⬝ᵥ x - b ⬝ᵥ y = (A *ᵥ x - b) ⬝ᵥ y := by
  rw [unrestrictedIneq_primalObj_sub_dualObj_eq, hy, sub_self, zero_dotProduct, zero_add]

variable [PartialOrder R]

/-- For any unrestricted inequality-form dual feasible `y`,
`c ⬝ᵥ x - b ⬝ᵥ y = (A *ᵥ x - b) ⬝ᵥ y`. -/
theorem IsUnrestrictedIneqDualFeasible.primalObj_sub_dualObj_eq
    {A : Matrix m n R} {c : n → R} {y : m → R}
    (hy : IsUnrestrictedIneqDualFeasible A c y) (b : m → R) (x : n → R) :
    c ⬝ᵥ x - b ⬝ᵥ y = (A *ᵥ x - b) ⬝ᵥ y :=
  unrestrictedIneq_primalObj_sub_dualObj_eq_of_transpose_mulVec_eq hy.transpose_mulVec_eq b x

variable [IsOrderedRing R] {A : Matrix m n R} {b : m → R} {c x : n → R} {y : m → R}

/-- **Complementary slackness characterization** for unrestricted-variable inequality LPs: for
primal feasible `x` and dual feasible `y`, `c ⬝ᵥ x = b ⬝ᵥ y` iff `((A *ᵥ x) i - b i) * y i = 0`
for all `i`. -/
theorem unrestrictedIneq_complementary_slackness_iff
    (hx : IsUnrestrictedIneqPrimalFeasible A b x)
    (hy : IsUnrestrictedIneqDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ i, ((A *ᵥ x) i - b i) * y i = 0 := by
  rw [← sub_eq_zero, hy.primalObj_sub_dualObj_eq, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (show 0 ≤ (A *ᵥ x - b) i from sub_nonneg.mpr (hx.le_mulVec i)) (hy.nonneg i)]
  simp

/-- Complementary slackness certifies primal optimality for an unrestricted-variable inequality
LP. -/
theorem isUnrestrictedIneqPrimalOptimal_of_complementary_slackness
    (hx : IsUnrestrictedIneqPrimalFeasible A b x)
    (hy : IsUnrestrictedIneqDualFeasible A c y)
    (hcs : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) :
    IsUnrestrictedIneqPrimalOptimal A b c x :=
  ⟨hx, fun _ hx' ↦
    ((unrestrictedIneq_complementary_slackness_iff hx hy).mpr hcs).trans_le
      (unrestrictedIneq_weak_duality hx' hy)⟩

/-- Complementary slackness certifies dual optimality for an unrestricted-variable inequality
LP. -/
theorem isUnrestrictedIneqDualOptimal_of_complementary_slackness
    (hx : IsUnrestrictedIneqPrimalFeasible A b x)
    (hy : IsUnrestrictedIneqDualFeasible A c y)
    (hcs : ∀ i, ((A *ᵥ x) i - b i) * y i = 0) :
    IsUnrestrictedIneqDualOptimal A b c y :=
  ⟨hy, fun _ hy' ↦
    (unrestrictedIneq_weak_duality hx hy').trans_eq
      ((unrestrictedIneq_complementary_slackness_iff hx hy).mpr hcs)⟩

end UnrestrictedIneqComplementarySlackness

/-! ### Unconditional strong duality over linearly ordered fields -/

section UnrestrictedIneqStrongDuality
variable {m n K : Type*}

private def splitMatrix [Neg K] (A : Matrix m n K) : Matrix m (n ⊕ n) K :=
  Matrix.fromCols A (-A)

private def splitCost [Neg K] (c : n → K) : n ⊕ n → K :=
  Sum.elim c (-c)

private def unsplitVec [Sub K] (z : n ⊕ n → K) : n → K :=
  fun j ↦ z (.inl j) - z (.inr j)

private def splitVec [Zero K] [Neg K] [LinearOrder K] (x : n → K) : n ⊕ n → K :=
  Sum.elim (fun j ↦ max (x j) 0) (fun j ↦ max (-x j) 0)

private lemma splitMatrix_mulVec [Fintype n] [Ring K] (A : Matrix m n K) (z : n ⊕ n → K) :
    splitMatrix A *ᵥ z = A *ᵥ unsplitVec z := by
  rw [splitMatrix, Matrix.fromCols_mulVec, Matrix.neg_mulVec, ← sub_eq_add_neg,
    ← Matrix.mulVec_sub]
  rfl

private lemma splitCost_dotProduct [Fintype n] [CommRing K] (c : n → K) (z : n ⊕ n → K) :
    splitCost c ⬝ᵥ z = c ⬝ᵥ unsplitVec z := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := (Sum.elim_comp_inl_inr z).symm
  nth_rw 1 [hz]
  rw [splitCost, sumElim_dotProduct_sumElim, neg_dotProduct, ← sub_eq_add_neg, ← dotProduct_sub]
  rfl

private lemma unsplitVec_splitVec [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (x : n → K) :
    unsplitVec (splitVec x) = x := by
  ext j
  simp only [unsplitVec, splitVec, Sum.elim_inl, Sum.elim_inr]
  rcases le_total 0 (x j) with hxj | hxj
  · rw [max_eq_left hxj, max_eq_right (neg_nonpos.mpr hxj), sub_zero]
  · rw [max_eq_right hxj, max_eq_left (neg_nonneg.mpr hxj), zero_sub, neg_neg]

private lemma splitVec_nonneg [Zero K] [Neg K] [LinearOrder K] (x : n → K) (k : n ⊕ n) :
    0 ≤ splitVec x k := by
  cases k <;> simp [splitVec]

section
variable [Fintype m] [CommRing K] [PartialOrder K] [IsOrderedAddMonoid K]

private lemma isIneqDualFeasible_split_iff {A : Matrix m n K} {c : n → K} {y : m → K} :
    IsIneqDualFeasible (splitMatrix A) (splitCost c) y ↔
      IsUnrestrictedIneqDualFeasible A c y := by
  rw [isIneqDualFeasible_iff, isUnrestrictedIneqDualFeasible_iff]
  refine and_congr ?_ .rfl
  rw [splitMatrix, Matrix.transpose_fromCols, Matrix.transpose_neg, Matrix.fromRows_mulVec,
    splitCost, Sum.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ funext fun j ↦ le_antisymm (h1 j) (h2 j),
    fun h ↦ ⟨fun j ↦ (congrFun h j).le, fun j ↦ (congrFun h j).ge⟩⟩

private lemma isIneqDualOptimal_split_iff {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} :
    IsIneqDualOptimal (splitMatrix A) b (splitCost c) y ↔
      IsUnrestrictedIneqDualOptimal A b c y := by
  simp only [isIneqDualOptimal_iff, isUnrestrictedIneqDualOptimal_iff, isIneqDualFeasible_split_iff]

end

section
variable [Fintype n] [CommRing K] [PartialOrder K]

private lemma isUnrestrictedIneqPrimalFeasible_of_split {A : Matrix m n K} {b : m → K}
    {z : n ⊕ n → K} (hz : IsIneqPrimalFeasible (splitMatrix A) b z) :
    IsUnrestrictedIneqPrimalFeasible A b (unsplitVec z) := fun i ↦ by
  have hi := hz.le_mulVec i
  rwa [splitMatrix_mulVec] at hi

end

section
variable [Fintype n] [CommRing K] [LinearOrder K] [IsOrderedAddMonoid K]

private lemma isIneqPrimalFeasible_split_of_unrestricted {A : Matrix m n K} {b : m → K}
    {x : n → K} (hx : IsUnrestrictedIneqPrimalFeasible A b x) :
    IsIneqPrimalFeasible (splitMatrix A) b (splitVec x) :=
  ⟨fun i ↦ by rw [splitMatrix_mulVec, unsplitVec_splitVec]; exact hx.le_mulVec i,
    splitVec_nonneg x⟩

private lemma isIneqPrimalOptimal_split_of_unrestricted {A : Matrix m n K} {b : m → K}
    {c x : n → K} (hx : IsUnrestrictedIneqPrimalOptimal A b c x) :
    IsIneqPrimalOptimal (splitMatrix A) b (splitCost c) (splitVec x) :=
  ⟨isIneqPrimalFeasible_split_of_unrestricted hx.isUnrestrictedIneqPrimalFeasible,
    fun z hz ↦ by
      rw [splitCost_dotProduct, splitCost_dotProduct, unsplitVec_splitVec]
      exact hx.le_dotProduct (isUnrestrictedIneqPrimalFeasible_of_split hz)⟩

private lemma isUnrestrictedIneqPrimalOptimal_of_split {A : Matrix m n K} {b : m → K}
    {c : n → K} {z : n ⊕ n → K} (hz : IsIneqPrimalOptimal (splitMatrix A) b (splitCost c) z) :
    IsUnrestrictedIneqPrimalOptimal A b c (unsplitVec z) :=
  ⟨isUnrestrictedIneqPrimalFeasible_of_split hz.isIneqPrimalFeasible,
    fun x' hx' ↦ by
      have hle := hz.le_dotProduct (isIneqPrimalFeasible_split_of_unrestricted hx')
      rwa [splitCost_dotProduct, splitCost_dotProduct, unsplitVec_splitVec] at hle⟩

end

variable [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field `K`, if an unrestricted-variable inequality LP is primal
feasible and its objective is bounded below by `δ`, then there exists a dual feasible vector `y`
with `δ ≤ b ⬝ᵥ y`. -/
theorem exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le
    {A : Matrix m n K} {b : m → K} {c : n → K} {δ : K}
    (hfeas : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x)
    (hbound : ∀ x, IsUnrestrictedIneqPrimalFeasible A b x → δ ≤ c ⬝ᵥ x) :
    ∃ y : m → K, IsUnrestrictedIneqDualFeasible A c y ∧ δ ≤ b ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hbdd : BddBelow ((splitCost c ⬝ᵥ ·) '' {z | IsIneqPrimalFeasible (splitMatrix A) b z}) :=
    ⟨δ, by
      rintro _ ⟨z, hz, rfl⟩
      change δ ≤ splitCost c ⬝ᵥ z
      rw [splitCost_dotProduct]
      exact hbound (unsplitVec z) (isUnrestrictedIneqPrimalFeasible_of_split hz)⟩
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow
    ⟨splitVec x₀, isIneqPrimalFeasible_split_of_unrestricted hx₀⟩ hbdd
  rw [splitCost_dotProduct] at hEq
  exact ⟨y, (isIneqDualOptimal_split_iff.mp hy).isUnrestrictedIneqDualFeasible,
    (hbound (unsplitVec z)
      (isUnrestrictedIneqPrimalFeasible_of_split hz.isIneqPrimalFeasible)).trans_eq hEq⟩

/-- **Universal lower-bound duality** for unrestricted-variable inequality LPs over any linearly
ordered field `K`: assuming primal feasibility `hP`, a scalar `γ : K` lower-bounds `c ⬝ᵥ x` over
all primal feasible vectors `x` if and only if there exists a dual feasible `y` with `γ ≤ b ⬝ᵥ y`.
This holds whether the primal objective is bounded below or unbounded below. -/
theorem forall_le_dotProduct_iff_exists_isUnrestrictedIneqDualFeasible
    {A : Matrix m n K} {b : m → K} {c : n → K} {γ : K}
    (hP : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x) :
    (∀ x, IsUnrestrictedIneqPrimalFeasible A b x → γ ≤ c ⬝ᵥ x) ↔
      ∃ y : m → K, IsUnrestrictedIneqDualFeasible A c y ∧ γ ≤ b ⬝ᵥ y :=
  ⟨exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le hP,
    fun ⟨_, hy, hγ⟩ _ hx ↦ hγ.trans (unrestrictedIneq_weak_duality hx hy)⟩

/-- **Unrestricted inequality LP strong duality (primal optimal to dual feasible)**: over any
linearly ordered field `K`, every primal optimal `x` admits a dual feasible `y` with
`b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
    {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hx : IsUnrestrictedIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsUnrestrictedIneqDualFeasible A c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ :=
    exists_isIneqDualFeasible_of_isIneqPrimalOptimal (isIneqPrimalOptimal_split_of_unrestricted hx)
  rw [splitCost_dotProduct, unsplitVec_splitVec] at hEq
  exact ⟨y, isIneqDualFeasible_split_iff.mp hy, hEq⟩

/-- **Unrestricted inequality LP strong duality (primal optimal to dual optimal)**: over any
linearly ordered field `K`, every primal optimal `x` admits a dual optimal `y` with
`b ⬝ᵥ y = c ⬝ᵥ x`. -/
theorem exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
    {A : Matrix m n K} {b : m → K} {c x : n → K}
    (hx : IsUnrestrictedIneqPrimalOptimal A b c x) :
    ∃ y : m → K, IsUnrestrictedIneqDualOptimal A b c y ∧ b ⬝ᵥ y = c ⬝ᵥ x := by
  obtain ⟨y, hy, hEq⟩ :=
    exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hx
  exact ⟨y, ⟨hy, fun _ hy' ↦
    (unrestrictedIneq_weak_duality hx.isUnrestrictedIneqPrimalFeasible hy').trans_eq hEq.symm⟩,
    hEq⟩

/-- **Unrestricted inequality LP strong duality (dual optimal to primal feasible)**: over any
linearly ordered field `K`, every dual optimal `y` admits a primal feasible `x` with
`c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K}
    (hy : IsUnrestrictedIneqDualOptimal A b c y) :
    ∃ x : n → K, IsUnrestrictedIneqPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have hyStd : IsPrimalOptimal Aᵀ c (-b) y :=
    ⟨hy.isUnrestrictedIneqDualFeasible, fun y' hy' ↦ by
      rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
      exact hy.dotProduct_le hy'⟩
  obtain ⟨z, hz, hEq⟩ := exists_isDualFeasible_of_isPrimalOptimal hyStd
  refine ⟨-z, fun i ↦ ?_, ?_⟩
  · have hi := hz.le i
    rw [Matrix.transpose_transpose, Pi.neg_apply] at hi
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    exact le_neg.mp hi
  · rw [dotProduct_neg, hEq, neg_dotProduct, neg_neg]

/-- **Unrestricted inequality LP strong duality (dual optimal to primal optimal)**: over any
linearly ordered field `K`, every dual optimal `y` admits a primal optimal `x` with
`c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isUnrestrictedIneqPrimalOptimal_of_isUnrestrictedIneqDualOptimal
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K}
    (hy : IsUnrestrictedIneqDualOptimal A b c y) :
    ∃ x : n → K, IsUnrestrictedIneqPrimalOptimal A b c x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x, hx, hEq⟩ :=
    exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal hy
  exact ⟨x, ⟨hx, fun _ hx' ↦
    hEq.trans_le (unrestrictedIneq_weak_duality hx' hy.isUnrestrictedIneqDualFeasible)⟩, hEq⟩

/-- **Zero-gap optimality characterization (unrestricted inequality primal)**: over any linearly
ordered field `K`, `x` is primal optimal iff `x` is primal feasible and matches some dual feasible
objective value. -/
theorem isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq
    {A : Matrix m n K} {b : m → K} {c x : n → K} :
    IsUnrestrictedIneqPrimalOptimal A b c x ↔
      IsUnrestrictedIneqPrimalFeasible A b x ∧
        ∃ y : m → K, IsUnrestrictedIneqDualFeasible A c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx, y, hy, hEq⟩ ↦
    ⟨hx, fun _ hx' ↦ hEq.trans_le (unrestrictedIneq_weak_duality hx' hy)⟩⟩
  obtain ⟨y, hy, hEq⟩ :=
    exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hx
  exact ⟨hx.isUnrestrictedIneqPrimalFeasible, y, hy, hEq.symm⟩

/-- **Zero-gap optimality characterization (unrestricted inequality dual)**: over any linearly
ordered field `K`, `y` is dual optimal iff `y` is dual feasible and matches some primal feasible
objective value. -/
theorem isUnrestrictedIneqDualOptimal_iff_exists_isUnrestrictedIneqPrimalFeasible_eq
    {A : Matrix m n K} {b : m → K} {c : n → K} {y : m → K} :
    IsUnrestrictedIneqDualOptimal A b c y ↔
      IsUnrestrictedIneqDualFeasible A c y ∧
        ∃ x : n → K, IsUnrestrictedIneqPrimalFeasible A b x ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy, x, hx, hEq⟩ ↦
    ⟨hy, fun _ hy' ↦ (unrestrictedIneq_weak_duality hx hy').trans_eq hEq⟩⟩
  obtain ⟨x, hx, hEq⟩ :=
    exists_isUnrestrictedIneqPrimalFeasible_of_isUnrestrictedIneqDualOptimal hy
  exact ⟨hy.isUnrestrictedIneqDualFeasible, x, hx, hEq⟩

/-- **Unconditional strong LP duality from primal and dual feasibility** for unrestricted-variable
inequality LPs: over any linearly ordered field `K`, whenever the program is both primal and dual
feasible, there exist primal optimal `x` and dual optimal `y` attaining `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hP : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x)
    (hD : ∃ y, IsUnrestrictedIneqDualFeasible A c y) :
    ∃ x y, IsUnrestrictedIneqPrimalOptimal A b c x ∧
      IsUnrestrictedIneqDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨x₀, hx₀⟩ := hP
  obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨z, y, hz, hy, hEq⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
    ⟨splitVec x₀, isIneqPrimalFeasible_split_of_unrestricted hx₀⟩
    ⟨y₀, isIneqDualFeasible_split_iff.mpr hy₀⟩
  rw [splitCost_dotProduct] at hEq
  exact ⟨unsplitVec z, y, isUnrestrictedIneqPrimalOptimal_of_split hz,
    isIneqDualOptimal_split_iff.mp hy, hEq⟩

/-- **Unconditional strong LP duality from primal feasibility and boundedness below** for
unrestricted-variable inequality LPs: over any linearly ordered field `K`, if the program is primal
feasible and its primal objective image is bounded below, then both primal and dual attain
optimality with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
    {A : Matrix m n K} {b : m → K} {c : n → K}
    (hfeas : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x | IsUnrestrictedIneqPrimalFeasible A b x})) :
    ∃ x y, IsUnrestrictedIneqPrimalOptimal A b c x ∧
      IsUnrestrictedIneqDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  obtain ⟨δ, hδ⟩ := hbdd
  obtain ⟨y₀, hy₀, -⟩ :=
    exists_isUnrestrictedIneqDualFeasible_le_dotProduct_of_forall_le hfeas fun x hx ↦
      hδ ⟨x, hx, rfl⟩
  exact exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hfeas ⟨y₀, hy₀⟩

end UnrestrictedIneqStrongDuality

/-! ### Real `sInf` / `sSup` optimal-value identities -/

section UnrestrictedIneqRealInfSup
variable {m n : Type*}

/-- The objective value of any unrestricted inequality-form primal optimal solution over `ℝ` equals
the infimum of the primal objective image. -/
theorem IsUnrestrictedIneqPrimalOptimal.dotProduct_eq_sInf [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ}
    (hx : IsUnrestrictedIneqPrimalOptimal A b c x) :
    c ⬝ᵥ x = sInf ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsUnrestrictedIneqPrimalFeasible A b x'}) :=
  (show IsLeast ((c ⬝ᵥ ·) '' {x' : n → ℝ | IsUnrestrictedIneqPrimalFeasible A b x'}) (c ⬝ᵥ x) from
    ⟨⟨x, hx.isUnrestrictedIneqPrimalFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_dotProduct hx'⟩).csInf_eq.symm

/-- The objective value of any unrestricted inequality-form dual optimal solution over `ℝ` equals
the supremum of the dual objective image. -/
theorem IsUnrestrictedIneqDualOptimal.dotProduct_eq_sSup [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {y : m → ℝ}
    (hy : IsUnrestrictedIneqDualOptimal A b c y) :
    b ⬝ᵥ y = sSup ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsUnrestrictedIneqDualFeasible A c y'}) :=
  (show IsGreatest ((b ⬝ᵥ ·) '' {y' : m → ℝ | IsUnrestrictedIneqDualFeasible A c y'}) (b ⬝ᵥ y) from
    ⟨⟨y, hy.isUnrestrictedIneqDualFeasible, rfl⟩,
      by rintro _ ⟨y', hy', rfl⟩; exact hy.dotProduct_le hy'⟩).csSup_eq.symm

/-- For an unrestricted-variable inequality LP over `ℝ` that is both primal and dual feasible, the
infimal primal objective value equals the supremal dual objective value. -/
theorem sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_feasible
    [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x)
    (hD : ∃ y, IsUnrestrictedIneqDualFeasible A c y) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsUnrestrictedIneqPrimalFeasible A b x}) =
      sSup ((b ⬝ᵥ ·) '' {y : m → ℝ | IsUnrestrictedIneqDualFeasible A c y}) := by
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible hP hD
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

/-- For an unrestricted-variable inequality LP over `ℝ` that is primal feasible with primal
objective image bounded below, the infimal primal objective value equals the supremal dual
objective value. -/
theorem sInf_unrestrictedIneqPrimalObj_eq_sSup_unrestrictedIneqDualObj_of_bddBelow
    [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hP : ∃ x, IsUnrestrictedIneqPrimalFeasible A b x)
    (hbdd : BddBelow ((c ⬝ᵥ ·) '' {x : n → ℝ | IsUnrestrictedIneqPrimalFeasible A b x})) :
    sInf ((c ⬝ᵥ ·) '' {x : n → ℝ | IsUnrestrictedIneqPrimalFeasible A b x}) =
      sSup ((b ⬝ᵥ ·) '' {y : m → ℝ | IsUnrestrictedIneqDualFeasible A c y}) := by
  obtain ⟨x, y, hx, hy, hEq⟩ :=
    exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow hP hbdd
  rw [← hx.dotProduct_eq_sInf, ← hy.dotProduct_eq_sSup, hEq]

end UnrestrictedIneqRealInfSup

/-! ### Nontrivial `Fin 2` witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Positive `Fin 2 → ℝ` witness for `IsUnrestrictedIneqPrimalFeasible` (attained at a vector with
a negative coordinate). -/
theorem exists_isUnrestrictedIneqPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsUnrestrictedIneqPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ -1) x :=
  ⟨fun i ↦ if i = 0 then -1 else 1, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative `Fin 2 → ℝ` witness for `IsUnrestrictedIneqPrimalFeasible`. -/
theorem exists_not_isUnrestrictedIneqPrimalFeasible_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsUnrestrictedIneqPrimalFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ by have h0 := h.le_mulVec 0; simp at h0; norm_num at h0⟩

/-- Positive `Fin 2 → ℝ` witness for `IsUnrestrictedIneqDualFeasible`. -/
theorem exists_isUnrestrictedIneqDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ,
      IsUnrestrictedIneqDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ 2, by simp [isUnrestrictedIneqDualFeasible_iff]⟩

/-- Negative `Fin 2 → ℝ` witness for `IsUnrestrictedIneqDualFeasible`. -/
theorem exists_not_isUnrestrictedIneqDualFeasible_fin2 :
    ∃ y : Fin 2 → ℝ,
      ¬ IsUnrestrictedIneqDualFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 2) y :=
  ⟨fun _ ↦ -2, fun h ↦ by have h0 := h.nonneg 0; norm_num at h0⟩

/-- Positive `Fin 2 → ℝ` witness for `IsUnrestrictedIneqPrimalOptimal`. -/
theorem exists_isUnrestrictedIneqPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      IsUnrestrictedIneqPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ -1) (fun _ ↦ 1) x :=
  ⟨fun _ ↦ -1, ⟨by simp [isUnrestrictedIneqPrimalFeasible_iff], fun x' hx' ↦ by
    have h0 := hx'.le_mulVec 0
    have h1 := hx'.le_mulVec 1
    simp only [Matrix.one_mulVec] at h0 h1
    simp only [dotProduct, Fin.sum_univ_two, one_mul]
    linarith⟩⟩

/-- Negative `Fin 2 → ℝ` witness for `IsUnrestrictedIneqPrimalOptimal` (primal feasible yet
strictly suboptimal). -/
theorem exists_not_isUnrestrictedIneqPrimalOptimal_fin2 :
    ∃ x : Fin 2 → ℝ,
      ¬ IsUnrestrictedIneqPrimalOptimal (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ -1)
          (fun _ ↦ 1) x :=
  ⟨fun _ ↦ 0, fun h ↦ by
    have hle := h.le_dotProduct (x' := fun _ ↦ -1) (by simp [isUnrestrictedIneqPrimalFeasible_iff])
    simp [dotProduct] at hle
    norm_num at hle⟩

/-- Positive `Fin 2 → ℝ` witness for `IsUnrestrictedIneqDualOptimal`. -/
theorem exists_isUnrestrictedIneqDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      IsUnrestrictedIneqDualOptimal
        (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
        (fun i ↦ if i = 0 then 0 else 1)
        (fun j ↦ if j = 0 then 1 else 0) y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hx : IsUnrestrictedIneqPrimalFeasible A b x := fun i ↦ by
    fin_cases i <;> norm_num [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy : IsUnrestrictedIneqDualFeasible A c y :=
    ⟨funext fun j ↦ by
        fin_cases j <;> norm_num [A, c, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num [y]⟩
  exact ⟨y, isUnrestrictedIneqDualOptimal_of_complementary_slackness hx hy fun i ↦ by
    fin_cases i <;> norm_num [A, b, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩

/-- Negative `Fin 2 → ℝ` witness for `IsUnrestrictedIneqDualOptimal` (dual feasible yet strictly
suboptimal). -/
theorem exists_not_isUnrestrictedIneqDualOptimal_fin2 :
    ∃ y : Fin 2 → ℝ,
      IsUnrestrictedIneqDualFeasible
        (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
        (fun j ↦ if j = 0 then 1 else 0) y ∧
      ¬ IsUnrestrictedIneqDualOptimal
        (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
        (fun i ↦ if i = 0 then 0 else 1)
        (fun j ↦ if j = 0 then 1 else 0) y := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let y' : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hy : IsUnrestrictedIneqDualFeasible A c y :=
    ⟨funext fun j ↦ by
        fin_cases j <;> norm_num [A, c, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num [y]⟩
  have hy' : IsUnrestrictedIneqDualFeasible A c y' :=
    ⟨funext fun j ↦ by
        fin_cases j <;> norm_num [A, c, y', Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num [y']⟩
  refine ⟨y, hy, fun hopt ↦ ?_⟩
  have hle := hopt.dotProduct_le hy'
  norm_num [b, y, y', dotProduct, Fin.sum_univ_two] at hle

/-- Coupled `2 × 2` witness on `Fin 2 → ℝ` for unrestricted-variable inequality strong LP duality
in which the primal optimal solution `x` has a **strictly negative coordinate** `x 0 < 0` (and is
therefore infeasible for `IsIneqPrimalFeasible`). -/
theorem exists_unrestrictedIneqStrongDuality_neg_coord_witness_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c x y : Fin 2 → ℝ),
      IsUnrestrictedIneqPrimalOptimal A b c x ∧
      IsUnrestrictedIneqDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧
      x 0 < 0 ∧
      ¬ IsIneqPrimalFeasible A b x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  let c : Fin 2 → ℝ := fun _ ↦ 3
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 2
  let y : Fin 2 → ℝ := fun _ ↦ 1
  have hx : IsUnrestrictedIneqPrimalFeasible A b x := fun i ↦ by
    fin_cases i <;> norm_num [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hy : IsUnrestrictedIneqDualFeasible A c y :=
    ⟨funext fun j ↦ by
        fin_cases j <;> norm_num [A, c, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun _ ↦ zero_le_one⟩
  have hcs : ∀ i : Fin 2, ((A *ᵥ x) i - b i) * y i = 0 := fun i ↦ by
    fin_cases i <;> norm_num [A, b, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨A, b, c, x, y,
    isUnrestrictedIneqPrimalOptimal_of_complementary_slackness hx hy hcs,
    isUnrestrictedIneqDualOptimal_of_complementary_slackness hx hy hcs,
    (unrestrictedIneq_complementary_slackness_iff hx hy).mpr hcs,
    by norm_num [x],
    fun hineq ↦ by have h0 := hineq.nonneg 0; norm_num [x] at h0⟩

/-- **Sharpness of primal feasibility in universal lower-bound duality**: over any linearly ordered
strict-ordered commutative ring `R`, without `∃ x, IsUnrestrictedIneqPrimalFeasible A b x`, the
universal bound `∀ x, IsUnrestrictedIneqPrimalFeasible A b x → γ ≤ c ⬝ᵥ x` can hold vacuously on
`Fin 2 → R` while `∃ y, IsUnrestrictedIneqDualFeasible A c y ∧ γ ≤ b ⬝ᵥ y` fails (indeed the dual
is infeasible). -/
theorem exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ (A : Matrix (Fin 2) (Fin 2) R) (b c : Fin 2 → R) (γ : R),
      (¬ ∃ x, IsUnrestrictedIneqPrimalFeasible A b x) ∧
      (∀ x, IsUnrestrictedIneqPrimalFeasible A b x → γ ≤ c ⬝ᵥ x) ∧
      ¬ ∃ y : Fin 2 → R, IsUnrestrictedIneqDualFeasible A c y ∧ γ ≤ b ⬝ᵥ y := by
  let A : Matrix (Fin 2) (Fin 2) R :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
  let b : Fin 2 → R := fun i ↦ if i = 0 then 1 else 0
  let c : Fin 2 → R := fun j ↦ if j = 0 then 0 else 1
  have hnoP : ¬ ∃ x, IsUnrestrictedIneqPrimalFeasible A b x := by
    rintro ⟨x, hx⟩
    have h0 := hx.le_mulVec 0
    have h1 := hx.le_mulVec 1
    simp only [A, b, Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, one_mul, zero_mul, add_zero, neg_mul] at h0 h1
    exact not_le_of_gt zero_lt_one (h0.trans (neg_nonneg.mp h1))
  refine ⟨A, b, c, 0, hnoP, fun x hx ↦ False.elim (hnoP ⟨x, hx⟩), ?_⟩
  rintro ⟨y, hy, -⟩
  have h1 := congrFun hy.transpose_mulVec_eq 1
  simp only [A, c, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply, zero_mul, add_zero] at h1
  exact zero_ne_one h1

/-- Concrete `Fin 2 → ℚ` specialization of
`LinearProgramming.exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2`. -/
theorem exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2_rat :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (b c : Fin 2 → ℚ) (γ : ℚ),
      (¬ ∃ x, IsUnrestrictedIneqPrimalFeasible A b x) ∧
      (∀ x, IsUnrestrictedIneqPrimalFeasible A b x → γ ≤ c ⬝ᵥ x) ∧
      ¬ ∃ y : Fin 2 → ℚ, IsUnrestrictedIneqDualFeasible A c y ∧ γ ≤ b ⬝ᵥ y :=
  exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2

/-- Concrete `Fin 2 → ℝ` specialization of
`LinearProgramming.exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2`. -/
theorem exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2_real :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (γ : ℝ),
      (¬ ∃ x, IsUnrestrictedIneqPrimalFeasible A b x) ∧
      (∀ x, IsUnrestrictedIneqPrimalFeasible A b x → γ ≤ c ⬝ᵥ x) ∧
      ¬ ∃ y : Fin 2 → ℝ, IsUnrestrictedIneqDualFeasible A c y ∧ γ ≤ b ⬝ᵥ y :=
  exists_forall_le_not_exists_isUnrestrictedIneqDualFeasible_fin2

end Witnesses

end LinearProgramming
