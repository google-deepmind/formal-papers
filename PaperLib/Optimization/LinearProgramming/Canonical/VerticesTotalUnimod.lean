module

public import PaperLib.Combinatorics.Optimization.IncidenceMatrix
public import PaperLib.Optimization.LinearProgramming.DantzigWolfe.BasicFeasible
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.Canonical.StrongDuality
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import PaperLib.Optimization.IntegerProgramming.GhouilaHouri
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import PaperLib.Optimization.LinearProgramming.PolyhedralVertex

/-!
# Canonical Linear Programming: Vertices, Basic Feasible Solutions, and Total Unimodularity

This module develops the polyhedral geometry and integrality foundations of canonical linear
programming over arbitrary linearly ordered fields `F` and over `ℤ`/`ℝ`:

1. **Canonical polyhedra**: standard-form polyhedra `{x | A *ᵥ x = b ∧ 0 ≤ x}`, general half-space
   polyhedra `{x | A *ᵥ x ≤ b}`, and nonnegative half-space polyhedra `{x | 0 ≤ x ∧ A *ᵥ x ≤ b}`
   over any ordered commutative semiring/field, with convexity and canonical bridges to
   `Matrix.halfspacePolyhedron` over `ℝ`.
2. **Basic feasible solutions and extreme points**: `IsBasicFeasibleSol`, the exact vertex
   equivalence `isExtremePoint_iff_isBasicFeasibleSol` (extreme points of `{x | A *ᵥ x = b ∧ 0 ≤ x}`
   coincide with feasible points whose positive-support columns are linearly independent),
   finiteness of extreme points, and vertex attainment for every feasible standard-form LP bounded
   from below (`exists_optimal_basicFeasibleSol`, `exists_optimal_extremePoint_standardLP`).
3. **Total unimodularity**: `IsTotallyUnimodular (A : Matrix m n ℤ)` (every square submatrix has
   determinant in `{-1, 0, 1}`), exact equivalence with Mathlib's `Matrix.IsTotallyUnimodular`,
   closure under transpose, negation, row/column reindexing (permutation), appending identity rows
   or columns, and total unimodularity of bipartite graph and digraph incidence matrices.
4. **Hoffman–Kruskal theorem (both directions)**: `hoffman_kruskal_integral_vertices` proves that
   an integer matrix `A : Matrix m n ℤ` is totally unimodular if and only if for every integer
   right-hand side `b : m → ℤ`, every extreme point of `{x : n → ℝ | 0 ≤ x ∧ A *ᵥ x ≤ b}` is
   integral (`∈ intPoints n`), together with integral LP attainment and non-vacuity / sharpness
   witnesses (including the fractional vertex `(1/2, 1/2, 1/2)` of the 3-cycle incidence matrix).

## Main declarations

- `Optimization.CanonicalLP.standardPolyhedron`, `Optimization.CanonicalLP.halfspacePolyhedron`,
  `Optimization.CanonicalLP.nonnegHalfspacePolyhedron`.
- `Optimization.CanonicalLP.IsBasicFeasibleSol`,
  `Optimization.CanonicalLP.isExtremePoint_iff_isBasicFeasibleSol`,
  `Optimization.CanonicalLP.finite_extremePoints_standardPolyhedron`,
  `Optimization.CanonicalLP.exists_basicFeasibleSol_of_nonempty`,
  `Optimization.CanonicalLP.exists_optimal_basicFeasibleSol`,
  `Optimization.CanonicalLP.exists_optimal_basicFeasibleSol_of_bddBelow`,
  `Optimization.CanonicalLP.exists_optimal_extremePoint_standardLP`.
- `Optimization.CanonicalLP.IsTotallyUnimodular`,
  `Optimization.CanonicalLP.isTotallyUnimodular_iff_matrix`,
  `Optimization.CanonicalLP.IsTotallyUnimodular.transpose`,
  `Optimization.CanonicalLP.IsTotallyUnimodular.neg`,
  `Optimization.CanonicalLP.IsTotallyUnimodular.reindex`,
  `Optimization.CanonicalLP.isTotallyUnimodular_fromRows_one_iff`,
  `Optimization.CanonicalLP.isTotallyUnimodular_fromCols_one_iff`,
  `Optimization.CanonicalLP.isTotallyUnimodular_bipartite_incMatrix`,
  `Optimization.CanonicalLP.isTotallyUnimodular_incMatrix_iff_isBipartite`,
  `Optimization.CanonicalLP.isTotallyUnimodular_digraph_incMatrix`.
- `Optimization.CanonicalLP.hoffman_kruskal_integral_vertices`,
  `Optimization.CanonicalLP.hoffman_kruskal_integral_lp_min`.

## References

* Hartosh Singh Bal, *Perfecting the Line Graph*, arXiv:2507.23231 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization.CanonicalLP

/-! ### 1. Canonical LP polyhedra -/

section Polyhedra
variable {m n F : Type*} [Fintype n] [CommSemiring F] [PartialOrder F]

/-- Standard-form LP polyhedron `{x : n → F | A *ᵥ x = b ∧ 0 ≤ x}`. -/
def standardPolyhedron (A : Matrix m n F) (b : m → F) : Set (n → F) :=
  {x | A *ᵥ x = b ∧ 0 ≤ x}

lemma standardPolyhedron_def (A : Matrix m n F) (b : m → F) :
    standardPolyhedron A b = {x | A *ᵥ x = b ∧ 0 ≤ x} := by rfl

@[simp, grind =] lemma mem_standardPolyhedron_iff {A : Matrix m n F} {b : m → F} {x : n → F} :
    x ∈ standardPolyhedron A b ↔ A *ᵥ x = b ∧ 0 ≤ x := .rfl

/-- Membership in `standardPolyhedron A b` coincides with `LinearProgramming.IsPrimalFeasible`. -/
theorem mem_standardPolyhedron_iff_isPrimalFeasible {A : Matrix m n F} {b : m → F} {x : n → F} :
    x ∈ standardPolyhedron A b ↔ LinearProgramming.IsPrimalFeasible A b x := .rfl

/-- Set equality between `standardPolyhedron A b` and `{x | IsPrimalFeasible A b x}`. -/
theorem standardPolyhedron_eq_setOf_isPrimalFeasible (A : Matrix m n F) (b : m → F) :
    standardPolyhedron A b = {x | LinearProgramming.IsPrimalFeasible A b x} := by
  ext x
  exact mem_standardPolyhedron_iff_isPrimalFeasible

/-- Membership in `standardPolyhedron P.A P.b` coincides with `P.IsPrimalFeasible`. -/
theorem mem_standardPolyhedron_iff_standardLP {P : StandardLP m n F} {x : n → F} :
    x ∈ standardPolyhedron P.A P.b ↔ P.IsPrimalFeasible x := by
  simp only [mem_standardPolyhedron_iff, StandardLP.isPrimalFeasible_iff, Pi.le_def, Pi.zero_apply]

/-- Half-space polyhedron `{x : n → F | A *ᵥ x ≤ b}` over an ordered commutative semiring. -/
def halfspacePolyhedron (A : Matrix m n F) (b : m → F) : Set (n → F) :=
  {x | A *ᵥ x ≤ b}

lemma halfspacePolyhedron_def (A : Matrix m n F) (b : m → F) :
    halfspacePolyhedron A b = {x | A *ᵥ x ≤ b} := by rfl

@[simp, grind =] lemma mem_halfspacePolyhedron_iff {A : Matrix m n F} {b : m → F} {x : n → F} :
    x ∈ halfspacePolyhedron A b ↔ A *ᵥ x ≤ b := .rfl

/-- Nonnegative half-space polyhedron `{x : n → F | 0 ≤ x ∧ A *ᵥ x ≤ b}`. -/
def nonnegHalfspacePolyhedron (A : Matrix m n F) (b : m → F) : Set (n → F) :=
  {x | 0 ≤ x ∧ A *ᵥ x ≤ b}

lemma nonnegHalfspacePolyhedron_def (A : Matrix m n F) (b : m → F) :
    nonnegHalfspacePolyhedron A b = {x | 0 ≤ x ∧ A *ᵥ x ≤ b} := by rfl

@[simp, grind =] lemma mem_nonnegHalfspacePolyhedron_iff {A : Matrix m n F} {b : m → F}
    {x : n → F} :
    x ∈ nonnegHalfspacePolyhedron A b ↔ 0 ≤ x ∧ A *ᵥ x ≤ b := .rfl

end Polyhedra

section PolyhedraConvex
variable {m n F : Type*} [Fintype n] [CommSemiring F] [PartialOrder F] [IsOrderedRing F]

/-- The standard-form polyhedron `{x | A *ᵥ x = b ∧ 0 ≤ x}` is convex over any ordered commutative
semiring. -/
theorem convex_standardPolyhedron (A : Matrix m n F) (b : m → F) :
    Convex F (standardPolyhedron A b) := by
  intro x hx y hy a b' ha hb' hab
  refine ⟨?_, fun j ↦ add_nonneg (mul_nonneg ha (hx.2 j)) (mul_nonneg hb' (hy.2 j))⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx.1, hy.1, ← add_smul, hab,
    one_smul]

/-- The half-space polyhedron `{x | A *ᵥ x ≤ b}` is convex over any ordered commutative semiring. -/
theorem convex_halfspacePolyhedron (A : Matrix m n F) (b : m → F) :
    Convex F (halfspacePolyhedron A b) := by
  intro x hx y hy a b' ha hb' hab i
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc a * (A *ᵥ x) i + b' * (A *ᵥ y) i
      ≤ a * b i + b' * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb')
    _ = (a + b') * b i := (add_mul a b' (b i)).symm
    _ = b i := by rw [hab, one_mul]

/-- The nonnegative half-space polyhedron `{x | 0 ≤ x ∧ A *ᵥ x ≤ b}` is convex. -/
theorem convex_nonnegHalfspacePolyhedron (A : Matrix m n F) (b : m → F) :
    Convex F (nonnegHalfspacePolyhedron A b) := by
  intro x hx y hy a b' ha hb' hab
  exact ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb' (hy.1 j)),
    convex_halfspacePolyhedron A b hx.2 hy.2 ha hb' hab⟩

end PolyhedraConvex

section RealPolyhedraBridge
variable {m n : Type*} [Fintype n]

/-- Over `ℝ`, `halfspacePolyhedron A b` coincides with `Matrix.halfspacePolyhedron A b`. -/
theorem halfspacePolyhedron_real_eq (A : Matrix m n ℝ) (b : m → ℝ) :
    halfspacePolyhedron A b = A.halfspacePolyhedron b := by
  ext x
  rw [mem_halfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff]

/-- Over `ℝ`, `nonnegHalfspacePolyhedron A b` equals the half-space polyhedron of the stacked
matrix `fromRows A (-1)` with right-hand side `Sum.elim b 0`. -/
theorem nonnegHalfspacePolyhedron_real_eq_fromRows [DecidableEq n] (A : Matrix m n ℝ) (b : m → ℝ) :
    nonnegHalfspacePolyhedron A b =
      (Matrix.fromRows A (-1 : Matrix n n ℝ)).halfspacePolyhedron (Sum.elim b 0) := by
  ext x
  rw [mem_nonnegHalfspacePolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def,
    Pi.le_def, Sum.forall]
  have hrow_inl (i : m) :
      ((Matrix.fromRows A (-1 : Matrix n n ℝ)) *ᵥ x) (.inl i) = (A *ᵥ x) i := rfl
  have hrow_inr (j : n) :
      ((Matrix.fromRows A (-1 : Matrix n n ℝ)) *ᵥ x) (.inr j) = -x j := by
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
  simp only [hrow_inl, hrow_inr, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Left.neg_nonpos_iff]
  exact and_comm

end RealPolyhedraBridge

/-! ### 2. Basic feasible solutions, extreme points, and vertex optimality -/

section BasicFeasibleSolutions
variable {m n F : Type*} [Fintype n] [CommRing F] [PartialOrder F]

/-- A vector `x : n → F` is a *basic feasible solution* of the standard-form system
`A *ᵥ x = b, x ≥ 0` if `x ∈ standardPolyhedron A b` and the columns of `A` indexed by the strictly
positive support `{j : n // 0 < x j}` are linearly independent over `F`. -/
def IsBasicFeasibleSol (A : Matrix m n F) (b : m → F) (x : n → F) : Prop :=
  PaperLib.LinearProgramming.IsBasicFeasible A b x

lemma isBasicFeasibleSol_def (A : Matrix m n F) (b : m → F) (x : n → F) :
    IsBasicFeasibleSol A b x = PaperLib.LinearProgramming.IsBasicFeasible A b x := by rfl

@[simp, grind =] lemma isBasicFeasibleSol_iff {A : Matrix m n F} {b : m → F} {x : n → F} :
    IsBasicFeasibleSol A b x ↔
      (A *ᵥ x = b ∧ ∀ j, 0 ≤ x j) ∧
        LinearIndependent F (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val) := by
  rw [isBasicFeasibleSol_def, PaperLib.LinearProgramming.isBasicFeasible_iff,
    LinearProgramming.isPrimalFeasible_iff]

/-- Bridge between `IsBasicFeasibleSol` and `PaperLib.LinearProgramming.IsBasicFeasible`. -/
theorem isBasicFeasibleSol_iff_linearProgramming {A : Matrix m n F} {b : m → F} {x : n → F} :
    IsBasicFeasibleSol A b x ↔ PaperLib.LinearProgramming.IsBasicFeasible A b x := .rfl

/-- Every basic feasible solution belongs to `standardPolyhedron A b`. -/
theorem IsBasicFeasibleSol.mem_standardPolyhedron {A : Matrix m n F} {b : m → F} {x : n → F}
    (hx : IsBasicFeasibleSol A b x) : x ∈ standardPolyhedron A b :=
  (isBasicFeasibleSol_iff.mp hx).1

/-- The columns of `A` indexed by the strictly positive coordinates of a basic feasible solution
are linearly independent over `F`. -/
theorem IsBasicFeasibleSol.linearIndependent {A : Matrix m n F} {b : m → F} {x : n → F}
    (hx : IsBasicFeasibleSol A b x) :
    LinearIndependent F (fun j : {j : n // 0 < x j} ↦ fun i : m ↦ A i j.val) :=
  (isBasicFeasibleSol_iff.mp hx).2

end BasicFeasibleSolutions

section ExtremePointEquivalence
variable {m n F : Type*} [Fintype n] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **Vertex–BFS equivalence**: over any linearly ordered field `F` with finitely many constraints
`m`, a vector `x : n → F` is an extreme point of the standard-form polyhedron
`{x | A *ᵥ x = b ∧ 0 ≤ x}` iff `x` is a basic feasible solution (`IsBasicFeasibleSol`). -/
theorem isExtremePoint_iff_isBasicFeasibleSol [Finite m] {A : Matrix m n F} {b : m → F}
    {x : n → F} :
    x ∈ Set.extremePoints F (standardPolyhedron A b) ↔ IsBasicFeasibleSol A b x := by
  rw [standardPolyhedron_eq_setOf_isPrimalFeasible, isBasicFeasibleSol_iff_linearProgramming]
  exact PaperLib.LinearProgramming.isBasicFeasible_iff_mem_extremePoints.symm

/-- Every standard-form polyhedron over a linearly ordered field has only finitely many extreme
points. -/
theorem finite_extremePoints_standardPolyhedron [Finite m] (A : Matrix m n F) (b : m → F) :
    (Set.extremePoints F (standardPolyhedron A b)).Finite := by
  rw [standardPolyhedron_eq_setOf_isPrimalFeasible]
  exact PaperLib.LinearProgramming.finite_extremePoints_setOf_isPrimalFeasible A b

/-- Every nonempty standard-form polyhedron over a linearly ordered field contains a basic feasible
solution. -/
theorem exists_basicFeasibleSol_of_nonempty {A : Matrix m n F} {b : m → F}
    (hne : (standardPolyhedron A b).Nonempty) :
    ∃ x : n → F, IsBasicFeasibleSol A b x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x, hx, -⟩ :=
    PaperLib.LinearProgramming.exists_isBasicFeasible_of_isPrimalFeasible hx₀
  exact ⟨x, hx⟩

/-- **Fundamental theorem of linear programming (vertex attainment)**: over any linearly ordered
field `F`, every feasible standard-form LP whose objective is bounded from below attains its global
minimum at a basic feasible solution. -/
theorem exists_optimal_basicFeasibleSol {P : StandardLP m n F}
    (hfeas : ∃ x, P.IsPrimalFeasible x)
    (hbdd : ∃ L : F, ∀ x, P.IsPrimalFeasible x → L ≤ P.primalObj x) :
    ∃ x : n → F, P.IsPrimalOptimal x ∧ IsBasicFeasibleSol P.A P.b x := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨L, hL⟩ := hbdd
  have hfeas' : LinearProgramming.IsPrimalFeasible P.A P.b x₀ :=
    P.isPrimalFeasible_iff_linearProgramming.mp hx₀
  have hbdd' : ∃ L' : F, ∀ x, LinearProgramming.IsPrimalFeasible P.A P.b x → L' ≤ P.c ⬝ᵥ x :=
    ⟨L, fun x hx ↦ by
      simpa [StandardLP.primalObj_eq] using
        hL x (P.isPrimalFeasible_iff_linearProgramming.mpr hx)⟩
  obtain ⟨x, hx⟩ := PaperLib.LinearProgramming.exists_isBasicOptimal_of_bddBelow hfeas' hbdd'
  exact ⟨x, P.isPrimalOptimal_iff_linearProgramming.mpr hx.isPrimalOptimal, hx.isBasicFeasible⟩

/-- `BddBelow` formulation of vertex attainment for standard-form LPs over any linearly ordered
field `F`. -/
theorem exists_optimal_basicFeasibleSol_of_bddBelow {P : StandardLP m n F}
    (hfeas : ∃ x, P.IsPrimalFeasible x)
    (hbdd : BddBelow (P.primalObj '' {x | P.IsPrimalFeasible x})) :
    ∃ x : n → F, P.IsPrimalOptimal x ∧ IsBasicFeasibleSol P.A P.b x := by
  obtain ⟨L, hL⟩ := hbdd
  exact exists_optimal_basicFeasibleSol hfeas ⟨L, fun x hx ↦ hL ⟨x, hx, rfl⟩⟩

/-- Every feasible standard-form LP bounded from below over a linearly ordered field with finitely
many constraints attains its minimum at an extreme point of `standardPolyhedron P.A P.b`. -/
theorem exists_optimal_extremePoint_standardLP [Finite m] {P : StandardLP m n F}
    (hfeas : ∃ x, P.IsPrimalFeasible x)
    (hbdd : ∃ L : F, ∀ x, P.IsPrimalFeasible x → L ≤ P.primalObj x) :
    ∃ x : n → F, P.IsPrimalOptimal x ∧ x ∈ Set.extremePoints F (standardPolyhedron P.A P.b) := by
  obtain ⟨x, hopt, hbfs⟩ := exists_optimal_basicFeasibleSol hfeas hbdd
  exact ⟨x, hopt, isExtremePoint_iff_isBasicFeasibleSol.mpr hbfs⟩

end ExtremePointEquivalence

/-! ### 3. Total unimodularity and structural closure properties -/

section TotalUnimodularity

/-- An integer matrix `A : Matrix m n ℤ` is *totally unimodular* if every square submatrix of `A`
has determinant in `{-1, 0, 1}` (defined directly via Mathlib's `Matrix.IsTotallyUnimodular`). -/
@[expose] def IsTotallyUnimodular {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  A.IsTotallyUnimodular

private lemma mem_signRange_int_iff (z : ℤ) :
    z ∈ Set.range (SignType.cast : SignType → ℤ) ↔ z ∈ ({-1, 0, 1} : Set ℤ) := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨.neg, rfl⟩
    · exact ⟨.zero, rfl⟩
    · exact ⟨.pos, rfl⟩

@[simp, grind =] lemma isTotallyUnimodular_iff {m n : Type*} {A : Matrix m n ℤ} :
    IsTotallyUnimodular A ↔
      ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), (A.submatrix f g).det ∈ ({-1, 0, 1} : Set ℤ) := by
  change A.IsTotallyUnimodular ↔ _
  rw [Matrix.isTotallyUnimodular_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ mem_signRange_int_iff _

lemma isTotallyUnimodular_def {m n : Type*} (A : Matrix m n ℤ) :
    IsTotallyUnimodular A =
      ∀ (k : ℕ) (f : Fin k → m) (g : Fin k → n), (A.submatrix f g).det ∈ ({-1, 0, 1} : Set ℤ) :=
  propext isTotallyUnimodular_iff

/-- Exact equivalence between `Optimization.CanonicalLP.IsTotallyUnimodular` and Mathlib's
`Matrix.IsTotallyUnimodular` over `ℤ`. -/
theorem isTotallyUnimodular_iff_matrix {m n : Type*} (A : Matrix m n ℤ) :
    IsTotallyUnimodular A ↔ A.IsTotallyUnimodular := .rfl

/-- Every entry of a totally unimodular integer matrix lies in `{-1, 0, 1}`. -/
theorem IsTotallyUnimodular.entry_mem {m n : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) (i : m) (j : n) :
    A i j ∈ ({-1, 0, 1} : Set ℤ) :=
  (mem_signRange_int_iff _).mp (Matrix.IsTotallyUnimodular.apply hA i j)

/-- Any submatrix of a totally unimodular integer matrix is totally unimodular. -/
theorem IsTotallyUnimodular.submatrix {m m' n n' : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) (f : m' → m) (g : n' → n) :
    IsTotallyUnimodular (A.submatrix f g) :=
  Matrix.IsTotallyUnimodular.submatrix f g hA

/-- Closure of total unimodularity under matrix transposition. -/
theorem IsTotallyUnimodular.transpose {m n : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) : IsTotallyUnimodular Aᵀ :=
  Matrix.IsTotallyUnimodular.transpose hA

/-- Transposition preserves total unimodularity. -/
theorem isTotallyUnimodular_transpose_iff {m n : Type*} (A : Matrix m n ℤ) :
    IsTotallyUnimodular Aᵀ ↔ IsTotallyUnimodular A :=
  Matrix.transpose_isTotallyUnimodular_iff A

/-- Closure of total unimodularity under matrix negation. -/
theorem IsTotallyUnimodular.neg {m n : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) : IsTotallyUnimodular (-A) :=
  Matrix.IsTotallyUnimodular.neg hA

/-- Negation preserves total unimodularity. -/
theorem isTotallyUnimodular_neg_iff {m n : Type*} (A : Matrix m n ℤ) :
    IsTotallyUnimodular (-A) ↔ IsTotallyUnimodular A :=
  Matrix.neg_isTotallyUnimodular_iff A

/-- Closure of total unimodularity under row and column reindexing (in particular permutations). -/
theorem IsTotallyUnimodular.reindex {m m' n n' : Type*} {A : Matrix m n ℤ}
    (hA : IsTotallyUnimodular A) (em : m ≃ m') (en : n ≃ n') :
    IsTotallyUnimodular (A.reindex em en) :=
  Matrix.IsTotallyUnimodular.reindex em en hA

/-- Row and column reindexing (permutations) preserve total unimodularity. -/
theorem isTotallyUnimodular_reindex_iff {m m' n n' : Type*} (A : Matrix m n ℤ)
    (em : m ≃ m') (en : n ≃ n') :
    IsTotallyUnimodular (A.reindex em en) ↔ IsTotallyUnimodular A :=
  Matrix.reindex_isTotallyUnimodular A em en

/-- The zero integer matrix is totally unimodular. -/
theorem isTotallyUnimodular_zero {m n : Type*} :
    IsTotallyUnimodular (0 : Matrix m n ℤ) :=
  Matrix.zero_isTotallyUnimodular

/-- The identity integer matrix is totally unimodular. -/
theorem isTotallyUnimodular_one {n : Type*} [DecidableEq n] :
    IsTotallyUnimodular (1 : Matrix n n ℤ) :=
  Matrix.one_isTotallyUnimodular

/-- Appending an identity block below `A` preserves total unimodularity. -/
theorem isTotallyUnimodular_fromRows_one_iff {m n : Type*} [DecidableEq n] (A : Matrix m n ℤ) :
    IsTotallyUnimodular (Matrix.fromRows A (1 : Matrix n n ℤ)) ↔ IsTotallyUnimodular A :=
  Matrix.fromRows_one_isTotallyUnimodular_iff A

/-- Appending an identity block to the right of `A` preserves total unimodularity. -/
theorem isTotallyUnimodular_fromCols_one_iff {m n : Type*} [DecidableEq m] (A : Matrix m n ℤ) :
    IsTotallyUnimodular (Matrix.fromCols A (1 : Matrix m m ℤ)) ↔ IsTotallyUnimodular A :=
  Matrix.fromCols_one_isTotallyUnimodular_iff A

/-- Appending a negated identity block `-I` below `A` preserves total unimodularity. -/
theorem isTotallyUnimodular_fromRows_neg_one_iff {m n : Type*} [DecidableEq n]
    (A : Matrix m n ℤ) :
    IsTotallyUnimodular (Matrix.fromRows A (-(1 : Matrix n n ℤ))) ↔ IsTotallyUnimodular A :=
  Matrix.fromRows_neg_one_isTotallyUnimodular_iff A

/-- The vertex–edge incidence matrix of every bipartite simple graph is totally unimodular. -/
theorem isTotallyUnimodular_bipartite_incMatrix {V : Type*} {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (hG : G.IsBipartite) :
    IsTotallyUnimodular (G.incMatrix ℤ) :=
  hG.isTotallyUnimodular_incMatrix ℤ

/-- The integer vertex–edge incidence matrix of a simple graph is totally unimodular if and only
if the graph is bipartite. -/
theorem isTotallyUnimodular_incMatrix_iff_isBipartite {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    IsTotallyUnimodular (G.incMatrix ℤ) ↔ G.IsBipartite :=
  SimpleGraph.isTotallyUnimodular_incMatrix_int_iff G

/-- The oriented vertex–arc incidence matrix of every directed graph is totally unimodular. -/
theorem isTotallyUnimodular_digraph_incMatrix {V : Type*} (D : Digraph V)
    [DecidableEq V] [DecidableRel D.Adj] :
    IsTotallyUnimodular (D.incMatrix ℤ) :=
  D.isTotallyUnimodular_incMatrix ℤ

end TotalUnimodularity

/-! ### 4. Hoffman–Kruskal theorem (both directions) -/

section HoffmanKruskal

private lemma nonnegHalfspacePolyhedron_intCast_eq_fromRows {m n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) (b : m → ℤ) :
    nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) =
      ((Matrix.fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun k ↦ ((Sum.elim b (0 : n → ℤ) k : ℤ) : ℝ)) := by
  rw [nonnegHalfspacePolyhedron_real_eq_fromRows]
  have hmap : (Matrix.fromRows A (-(1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ) =
      Matrix.fromRows (A.map (Int.cast : ℤ → ℝ)) (-1 : Matrix n n ℝ) := by
    ext (i | j) j'
    · rfl
    · by_cases hjj' : j = j' <;> simp [hjj']
  have hrhs : (fun k : m ⊕ n ↦ ((Sum.elim b (0 : n → ℤ) k : ℤ) : ℝ)) =
      Sum.elim (fun i ↦ (b i : ℝ)) 0 := by
    ext (i | j) <;> simp
  rw [hmap, hrhs]

private lemma isTotallyUnimodular_of_integral_extremePoints {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ}
    (hint : ∀ b : m → ℤ,
      Set.extremePoints ℝ
        (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) ⊆
        intPoints n) :
    IsTotallyUnimodular A := by
  classical
  rw [isTotallyUnimodular_iff_matrix, Matrix.isTotallyUnimodular_iff]
  intro k f g
  let B : Matrix (Fin k) (Fin k) ℤ := A.submatrix f g
  by_cases hdet : B.det = 0
  · exact ⟨.zero, by simp [B, hdet]⟩
  have hf : Function.Injective f := by
    intro p₁ p₂ hfp
    by_contra hne
    apply hdet
    exact Matrix.det_zero_of_row_eq hne (funext fun q ↦ by simp [B, hfp])
  have hg : Function.Injective g := by
    intro q₁ q₂ hgq
    by_contra hne
    apply hdet
    exact Matrix.det_zero_of_column_eq hne (fun p ↦ by simp [B, hgq])
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let B_ℝ : Matrix (Fin k) (Fin k) ℝ := B.map (Int.cast : ℤ → ℝ)
  have hB_det_eq : B_ℝ.det = (B.det : ℝ) := by
    simpa [B_ℝ] using ((Int.castRingHom ℝ).map_det B).symm
  have hB_unit : IsUnit B_ℝ.det := isUnit_iff_ne_zero.mpr (by rw [hB_det_eq]; exact_mod_cast hdet)
  have hmul_inv : B_ℝ * B_ℝ⁻¹ = 1 := Matrix.mul_nonsing_inv B_ℝ hB_unit
  have hinv_mul : B_ℝ⁻¹ * B_ℝ = 1 := Matrix.nonsing_inv_mul B_ℝ hB_unit
  have hinv_int : ∀ r q : Fin k, ∃ t : ℤ, (t : ℝ) = B_ℝ⁻¹ q r := by
    intro r
    let e_r : Fin k → ℝ := Pi.single r (1 : ℝ)
    let u : Fin k → ℝ := B_ℝ⁻¹ *ᵥ e_r
    have hu_eq (q : Fin k) : u q = B_ℝ⁻¹ q r := by
      simp [u, e_r]
    let y : Fin k → ℤ := fun q ↦ -⌊u q⌋
    let z : Fin k → ℝ := fun q ↦ u q + (y q : ℝ)
    have hz_nonneg (q : Fin k) : 0 ≤ z q := by
      have hfl : (⌊u q⌋ : ℝ) ≤ u q := Int.floor_le (u q)
      simp only [z, y, Int.cast_neg]
      linarith
    let x : n → ℝ := fun j ↦ if h : ∃ q : Fin k, g q = j then z h.choose else 0
    have hx_g (q : Fin k) : x (g q) = z q := by
      have hex : ∃ q' : Fin k, g q' = g q := ⟨q, rfl⟩
      simp only [x, dite_eq_left hex]
      congr 1
      exact hg hex.choose_spec
    have hx_off {j : n} (hj : j ∉ Set.range g) : x j = 0 := by
      have hne : ¬ ∃ q : Fin k, g q = j := fun ⟨q, hq⟩ ↦ hj ⟨q, hq⟩
      simp only [x, dite_eq_right hne]
    have hx_nonneg : 0 ≤ x := fun j ↦ by
      by_cases hj : ∃ q : Fin k, g q = j
      · simp only [x, dite_eq_left hj]
        exact hz_nonneg hj.choose
      · simp only [x, dite_eq_right hj]
        exact le_rfl
    have hmul_sub (v : n → ℝ) (hv_off : ∀ j ∉ Set.range g, v j = 0) (p : Fin k) :
        (A_ℝ *ᵥ v) (f p) = (B_ℝ *ᵥ (v ∘ g)) p := by
      have hsum : ∑ j : n, A_ℝ (f p) j * v j =
          ∑ j ∈ Finset.univ.image g, A_ℝ (f p) j * v j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj' : j ∉ Set.range g := by
          rintro ⟨q, rfl⟩
          exact hj (Finset.mem_image_of_mem g (Finset.mem_univ q))
        rw [hv_off j hj', mul_zero]
      rw [Matrix.mulVec, dotProduct, hsum, Finset.sum_image (fun _ _ _ _ h ↦ hg h)]
      rfl
    have hAx_f (p : Fin k) : (A_ℝ *ᵥ x) (f p) = (B_ℝ *ᵥ z) p := by
      rw [hmul_sub x (fun j hj ↦ hx_off hj) p]
      congr 1
      ext q
      exact hx_g q
    let e_rZ : Fin k → ℤ := Pi.single r (1 : ℤ)
    let w : Fin k → ℤ := e_rZ + B *ᵥ y
    have hBz_eq (p : Fin k) : (B_ℝ *ᵥ z) p = (w p : ℝ) := by
      have hz_split : z = u + fun q ↦ (y q : ℝ) := rfl
      have hBu : B_ℝ *ᵥ u = e_r := by
        rw [show u = B_ℝ⁻¹ *ᵥ e_r from rfl, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
      have hBy : (B_ℝ *ᵥ fun q ↦ (y q : ℝ)) p = ((B *ᵥ y) p : ℝ) := by
        simp [B_ℝ, Matrix.mulVec, dotProduct]
      have he_r : e_r p = (e_rZ p : ℝ) := by
        by_cases hpr : p = r <;> simp [e_r, e_rZ, hpr]
      calc (B_ℝ *ᵥ z) p = (B_ℝ *ᵥ u) p + (B_ℝ *ᵥ fun q ↦ (y q : ℝ)) p := by
            rw [hz_split, Matrix.mulVec_add, Pi.add_apply]
        _ = e_r p + ((B *ᵥ y) p : ℝ) := by rw [hBu, hBy]
        _ = (w p : ℝ) := by simp [w, he_r]
    let b : m → ℤ := fun i ↦ if h : ∃ p : Fin k, f p = i then w h.choose else ⌈(A_ℝ *ᵥ x) i⌉
    have hb_f (p : Fin k) : b (f p) = w p := by
      have hex : ∃ p' : Fin k, f p' = f p := ⟨p, rfl⟩
      simp only [b, dite_eq_left hex]
      congr 1
      exact hf hex.choose_spec
    have hAx_le_b : A_ℝ *ᵥ x ≤ fun i ↦ (b i : ℝ) := fun i ↦ by
      by_cases hi : ∃ p : Fin k, f p = i
      · obtain ⟨p, rfl⟩ := hi
        dsimp only
        rw [hAx_f p, hBz_eq p, hb_f p]
      · dsimp only
        simp only [b, dite_eq_right hi]
        exact Int.le_ceil _
    have hx_ext : x ∈ Set.extremePoints ℝ (nonnegHalfspacePolyhedron A_ℝ (fun i ↦ (b i : ℝ))) := by
      rw [nonnegHalfspacePolyhedron_real_eq_fromRows,
        Matrix.mem_extremePoints_halfspacePolyhedron_iff]
      refine ⟨?_, fun d hd ↦ ?_⟩
      · rw [← nonnegHalfspacePolyhedron_real_eq_fromRows]
        exact ⟨hx_nonneg, hAx_le_b⟩
      have hd_off : ∀ j ∉ Set.range g, d j = 0 := by
        intro j hj
        have hact : ((Matrix.fromRows A_ℝ (-1 : Matrix n n ℝ)) *ᵥ x) (.inr j) =
            Sum.elim (fun i ↦ (b i : ℝ)) (0 : n → ℝ) (.inr j) := by
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite, hx_off hj]
        have hdj := hd (.inr j) hact
        simp only [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr, Matrix.neg_apply,
          Matrix.one_apply, neg_mul, one_mul, zero_mul, ite_mul] at hdj
        simpa [apply_ite] using hdj
      have hBd_zero : B_ℝ *ᵥ (d ∘ g) = 0 := by
        ext p
        rw [← hmul_sub d hd_off p]
        have hact : ((Matrix.fromRows A_ℝ (-1 : Matrix n n ℝ)) *ᵥ x) (.inl (f p)) =
            Sum.elim (fun i ↦ (b i : ℝ)) (0 : n → ℝ) (.inl (f p)) := by
          change (A_ℝ *ᵥ x) (f p) = (b (f p) : ℝ)
          rw [hAx_f p, hBz_eq p, hb_f p]
        simpa using hd (.inl (f p)) hact
      have hdg_zero : d ∘ g = 0 := by
        calc d ∘ g = (1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ (d ∘ g) := (Matrix.one_mulVec _).symm
          _ = (B_ℝ⁻¹ * B_ℝ) *ᵥ (d ∘ g) := by rw [hinv_mul]
          _ = B_ℝ⁻¹ *ᵥ (B_ℝ *ᵥ (d ∘ g)) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = B_ℝ⁻¹ *ᵥ 0 := by rw [hBd_zero]
          _ = 0 := Matrix.mulVec_zero _
      ext j
      by_cases hj : j ∈ Set.range g
      · obtain ⟨q, rfl⟩ := hj
        exact congrFun hdg_zero q
      · exact hd_off j hj
    have hx_int : x ∈ intPoints n := hint b hx_ext
    intro q
    obtain ⟨t, ht⟩ := mem_intPoints_iff.mp hx_int (g q)
    refine ⟨t - y q, ?_⟩
    rw [hx_g q] at ht
    simp only [z, hu_eq q] at ht
    push_cast
    linarith
  let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun q r ↦ (hinv_int r q).choose
  have hC_map : C.map (Int.cast : ℤ → ℝ) = B_ℝ⁻¹ := by
    ext q r
    exact (hinv_int r q).choose_spec
  have hBC_map : (B * C).map (Int.cast : ℤ → ℝ) = (1 : Matrix (Fin k) (Fin k) ℤ).map Int.cast := by
    have hmul_map : (B * C).map (Int.cast : ℤ → ℝ) = B_ℝ * C.map (Int.cast : ℤ → ℝ) := by
      ext p q
      simpa [B_ℝ] using ((Int.castRingHom ℝ).map_matrix_mul B C p q)
    rw [hmul_map, hC_map, hmul_inv]
    ext p q
    by_cases hpq : p = q <;> simp [Matrix.one_apply, hpq]
  have hBC : B * C = 1 := by
    ext p q
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hBC_map p) q)
  have hdet_mul : B.det * C.det = 1 := by
    rw [← Matrix.det_mul, hBC, Matrix.det_one]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul with h1 | hm1
  · exact ⟨.pos, by simp [B, h1]⟩
  · exact ⟨.neg, by simp [B, hm1]⟩

/-- **Hoffman–Kruskal theorem**: an integer matrix `A : Matrix m n ℤ` (`[Finite m] [Fintype n]`)
is totally unimodular if and only if for every integer right-hand side `b : m → ℤ`, every extreme
point of `{x : n → ℝ | 0 ≤ x ∧ A *ᵥ x ≤ b}` is an integer vector (`∈ intPoints n`). -/
theorem hoffman_kruskal_integral_vertices {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) :
    IsTotallyUnimodular A ↔
      ∀ b : m → ℤ,
        Set.extremePoints ℝ
          (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) ⊆
          intPoints n := by
  constructor
  · intro hA b
    classical
    rw [nonnegHalfspacePolyhedron_intCast_eq_fromRows]
    have hTU : (Matrix.fromRows A (-(1 : Matrix n n ℤ))).IsTotallyUnimodular :=
      Matrix.IsTotallyUnimodular.fromRows_neg_one hA
    exact hTU.extremePoints_halfspacePolyhedron_subset_intPoints (Sum.elim b 0)
  · exact isTotallyUnimodular_of_integral_extremePoints

/-- **Integral LP optimality for totally unimodular constraints**: if `A : Matrix m n ℤ` is totally
unimodular, `b : m → ℤ`, and `c : n → ℝ`, then whenever `P := {x ≥ 0 | A *ᵥ x ≤ b}` is nonempty
and `c ⬝ᵥ ·` is bounded below on `P`, the linear program attains its minimum at an integer extreme
point `x* ∈ P ∩ intPoints n`. -/
theorem hoffman_kruskal_integral_lp_min {m n : Type*} [Finite m] [Fintype n]
    {A : Matrix m n ℤ} (hA : IsTotallyUnimodular A) (b : m → ℤ) (c : n → ℝ)
    (hne : (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))).Nonempty)
    (hbdd : BddBelow ((c ⬝ᵥ ·) ''
      nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)))) :
    ∃ xStar ∈ Set.extremePoints ℝ
        (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))),
      xStar ∈ intPoints n ∧
      IsMinOn (c ⬝ᵥ ·)
        (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) xStar := by
  classical
  have hP := nonnegHalfspacePolyhedron_real_eq_fromRows (A.map (Int.cast : ℤ → ℝ))
    (fun i ↦ (b i : ℝ))
  have hline : LinearProgramming.IsLineFreeMatrix
      (Matrix.fromRows (A.map (Int.cast : ℤ → ℝ)) (-1 : Matrix n n ℝ)) :=
    LinearProgramming.isLineFreeMatrix_fromRows_neg_one _
  rw [hP] at hne hbdd
  obtain ⟨xStar, hxExt, hxMin⟩ :=
    LinearProgramming.exists_extremePoint_isMinOn_halfspacePolyhedron hne hline hbdd
  rw [← hP] at hxExt hxMin
  exact ⟨xStar, hxExt, (hoffman_kruskal_integral_vertices A).mp hA b hxExt, hxMin⟩

end HoffmanKruskal

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete separation witness for `IsBasicFeasibleSol` over any linearly ordered field `F`: for
`x₀ + x₁ = 2, x₁ + x₂ = 1, x ≥ 0`, `(1, 1, 0)` is a basic feasible solution (extreme point),
whereas `(3/2, 1/2, 1/2)` is feasible but not a basic feasible solution. -/
private theorem exists_bfs_and_non_bfs_witness {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∃ (xBfs xInt : Fin 3 → F),
      IsBasicFeasibleSol (sampleStandardLP F).A (sampleStandardLP F).b xBfs ∧
      xBfs ∈
        Set.extremePoints F (standardPolyhedron (sampleStandardLP F).A (sampleStandardLP F).b) ∧
      xInt ∈ standardPolyhedron (sampleStandardLP F).A (sampleStandardLP F).b ∧
      ¬ IsBasicFeasibleSol (sampleStandardLP F).A (sampleStandardLP F).b xInt := by
  let A := (sampleStandardLP F).A
  let b := (sampleStandardLP F).b
  let xBfs : Fin 3 → F := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  let xInt : Fin 3 → F := fun j ↦ match j with | 0 => 3 / 2 | 1 => 1 / 2 | 2 => 1 / 2
  have hBfsFeas : LinearProgramming.IsPrimalFeasible A b xBfs := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      · simp [A, b, xBfs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        norm_num
      · simp [A, b, xBfs, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> simp [xBfs]
  have hBfs : IsBasicFeasibleSol A b xBfs := by
    rw [isBasicFeasibleSol_iff_linearProgramming,
      PaperLib.LinearProgramming.isBasicFeasible_iff_ker_zero]
    refine ⟨hBfsFeas, fun w hAw hw0 ↦ funext fun j ↦ ?_⟩
    have hw2 : w 2 = 0 := hw0 2 rfl
    have h0 := congrFun hAw 0
    have h1 := congrFun hAw 1
    simp only [A, Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_three,
      sampleStandardLP_A_apply, one_mul, zero_mul, add_zero, zero_add, hw2] at h0 h1
    fin_cases j <;> simp only [Pi.zero_apply]
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
    · exact hw2
  have hIntFeas : xInt ∈ standardPolyhedron A b := by
    refine ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        simp [A, b, xInt, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · fin_cases j <;> norm_num [xInt]
  have hIntNotBfs : ¬ IsBasicFeasibleSol A b xInt := by
    rw [isBasicFeasibleSol_iff_linearProgramming,
      PaperLib.LinearProgramming.isBasicFeasible_iff_ker_zero]
    rintro ⟨-, hker⟩
    let w : Fin 3 → F := fun j ↦ match j with | 0 => 1 | 1 => -1 | 2 => 1
    have hAw : A *ᵥ w = 0 := by
      ext i
      fin_cases i <;>
        simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hw0 : ∀ j : Fin 3, xInt j = 0 → w j = 0 := fun j hj ↦ by
      fin_cases j <;> norm_num [xInt] at hj
    have hw := congrFun (hker w hAw hw0) 0
    exact one_ne_zero hw
  exact ⟨xBfs, xInt, hBfs, isExtremePoint_iff_isBasicFeasibleSol.mpr hBfs, hIntFeas, hIntNotBfs⟩

/-- The `3 × 3` cyclic incidence matrix of the 3-cycle (`K₃`):
`[[1, 1, 0], [0, 1, 1], [1, 0, 1]]`, with determinant `2`. -/
def triangleCycleMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1

lemma triangleCycleMatrix_def :
    triangleCycleMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
        | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

@[simp, grind =] lemma triangleCycleMatrix_apply (i j : Fin 3) :
    triangleCycleMatrix i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

/-- The `3 × 3` triangle-cycle matrix has determinant `2`, so it is not totally unimodular. -/
theorem not_isTotallyUnimodular_triangleCycleMatrix :
    ¬ IsTotallyUnimodular triangleCycleMatrix := by
  intro hTU
  have hdet : (triangleCycleMatrix.submatrix id id).det ∈ ({-1, 0, 1} : Set ℤ) :=
    isTotallyUnimodular_iff.mp hTU 3 id id
  rw [Matrix.submatrix_id_id] at hdet
  have hval : triangleCycleMatrix.det = 2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [hval] at hdet
  norm_num at hdet

/-- Sharpness witness for Hoffman–Kruskal: the non-TU triangle-cycle matrix admits the fractional
extreme point `(1/2, 1/2, 1/2) ∉ intPoints (Fin 3)` for `b = (1, 1, 1)`. -/
theorem half_mem_extremePoints_triangleCycleMatrix :
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈
      Set.extremePoints ℝ
        (nonnegHalfspacePolyhedron (triangleCycleMatrix.map (Int.cast : ℤ → ℝ))
          (fun _ ↦ ((1 : ℤ) : ℝ))) ∧
    (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∉ intPoints (Fin 3) := by
  let A_ℝ : Matrix (Fin 3) (Fin 3) ℝ := triangleCycleMatrix.map (Int.cast : ℤ → ℝ)
  let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
  refine ⟨?_, ?_⟩
  · rw [nonnegHalfspacePolyhedron_real_eq_fromRows,
      Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨?_, fun d hd ↦ ?_⟩
    · rw [← nonnegHalfspacePolyhedron_real_eq_fromRows]
      refine ⟨fun _ ↦ by norm_num [x], fun i ↦ ?_⟩
      fin_cases i <;>
        simp [triangleCycleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    have hact (i : Fin 3) :
        ((Matrix.fromRows A_ℝ (-1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ x) (.inl i) =
          Sum.elim (fun _ : Fin 3 ↦ ((1 : ℤ) : ℝ)) (0 : Fin 3 → ℝ) (.inl i) := by
      fin_cases i <;>
        simp [A_ℝ, triangleCycleMatrix, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    have h0 := hd (.inl 0) (hact 0)
    have h1 := hd (.inl 1) (hact 1)
    have h2 := hd (.inl 2) (hact 2)
    simp only [triangleCycleMatrix, Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl,
      Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_three, Int.cast_one, Int.cast_zero,
      one_mul, zero_mul, add_zero, zero_add] at h0 h1 h2
    ext j
    fin_cases j
    · change d 0 = 0; linarith
    · change d 1 = 0; linarith
    · change d 2 = 0; linarith
  · intro hx
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hx 0
    have h0 : (0 : ℝ) < (z : ℝ) := by rw [hz]; norm_num
    have h1 : (z : ℝ) < 1 := by rw [hz]; norm_num
    have hz0 : (0 : ℤ) < z := by exact_mod_cast h0
    have hz1 : z < 1 := by exact_mod_cast h1
    omega

/-- Non-vacuity witness for `IsTotallyUnimodular` and `hoffman_kruskal_integral_vertices`: the
upper-triangular `2 × 2` matrix `[[1, 1], [0, 1]]` is totally unimodular and every extreme point
of `{x ≥ 0 | A x ≤ b}` is integral for every `b : Fin 2 → ℤ`. -/
theorem exists_nontrivial_tu_and_non_tu_separation :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ),
      IsTotallyUnimodular A ∧
      (∀ b : Fin 2 → ℤ,
        Set.extremePoints ℝ
          (nonnegHalfspacePolyhedron (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) ⊆
          intPoints (Fin 2)) ∧
      ¬ IsTotallyUnimodular B ∧
      ∃ (b : Fin 3 → ℤ) (x : Fin 3 → ℝ),
        x ∈ Set.extremePoints ℝ
          (nonnegHalfspacePolyhedron (B.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ))) ∧
        x ∉ intPoints (Fin 3) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  have hA : IsTotallyUnimodular A := by
    have hrows : ∀ i : Fin 2, Matrix.IsIntervalRow (A i) := fun i ↦ by
      fin_cases i
      · refine ⟨Set.univ, Set.ordConnected_univ, fun j ↦ Or.inl ⟨trivial, by fin_cases j <;> rfl⟩⟩
      · refine ⟨Set.Ici (1 : Fin 2), Set.ordConnected_Ici, fun j ↦ ?_⟩
        fin_cases j
        · exact Or.inr ⟨by decide, rfl⟩
        · exact Or.inl ⟨by decide, rfl⟩
    exact Matrix.isTotallyUnimodular_of_intervalRows hrows
  exact ⟨A, triangleCycleMatrix, hA, (hoffman_kruskal_integral_vertices A).mp hA,
    not_isTotallyUnimodular_triangleCycleMatrix, fun _ ↦ 1, fun _ ↦ 1 / 2,
    half_mem_extremePoints_triangleCycleMatrix⟩

end Witnesses

end Optimization.CanonicalLP
