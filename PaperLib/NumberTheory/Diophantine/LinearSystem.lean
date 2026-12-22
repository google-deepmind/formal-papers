module

public import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence

import Mathlib.RingTheory.Int.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Matrix.Dual.RowRank
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Linear Diophantine Systems, Smith Diagonalization, and Rational Dual Obstructions

Let `R` be a commutative semiring or commutative ring and let `ι, κ` be finite index types. Given
a matrix `A : Matrix ι κ R` and a target vector `b : ι → R`, the linear Diophantine system
`A *ᵥ x = b` asks for coordinate vectors `x : κ → R` mapping to `b` under matrix-vector
multiplication; for a single row vector `a : κ → R` and scalar `c : R`, this specializes to the
dot-product hyperplane equation `a ⬝ᵥ x = c`.

This module develops the general solution-set, unimodular-equivalence, Smith-diagonalization,
Hermite-normal-form, and rational Fredholm–Farkas duality theory of linear Diophantine systems,
bridging Layer 2's `TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Diagonal`,
`TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int`,
`TauCeti.LinearAlgebra.Matrix.Divisibility`,
`TauCeti.LinearAlgebra.Matrix.Range`, and
`TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence`:

1. **Solution sets and solvability predicates**:
   `Matrix.rowLinearSolSet`, `Matrix.IsRowLinearSolvable`, `Matrix.linearSolSet`, and
   `Matrix.IsLinearSolvable` at `CommSemiring` generality, together with range and scalar-map
   permanence lemmas.
2. **Affine kernel cosets, unimodular equivalence, and greatest-common-divisor criteria**:
   explicit affine translation `Matrix.linearSolEquivKer` (`ker A.mulVecLin ≃ A.linearSolSet b`),
   explicit two-sided unimodular equivalence `Matrix.linearSolEquivOfGL` and unit-determinant
   solvability invariance `Matrix.isLinearSolvable_mul_mul_iff`, ideal-span solvability
   `Matrix.isRowLinearSolvable_iff_mem_span`, the integer tuple greatest common divisor
   `Int.tupleGcd` and Bézout solvability `Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd`, and
   entrywise divisor propagation `Matrix.dvd_of_isLinearSolvable`.
3. **Smith diagonalization, free kernel coordinates, Hermite normal form, and Fredholm–Farkas**:
   coordinatewise divisibility `A.IsLinearSolvable b ↔ ∀ i, d i ∣ (L *ᵥ b) i` under any
   unit-determinant diagonalization `L * A * Q = Matrix.diagonal d`, existence over principal ideal
   domains via `Matrix.exists_mul_mul_eq_diagonal`, explicit free-coordinate linear isomorphism
   `Matrix.kerLinearEquivFreeCoords` and affine solution-set parametrization
   `Matrix.linearSolEquivFreeCoords` over integral domains, uniqueness
   `Matrix.subsingleton_linearSolSet_of_det_ne_zero` when `A.det ≠ 0`, rectangular integer
   solvability via unique coordinates in `A.hermiteBasis`
   (`Matrix.isLinearSolvable_int_iff_existsUnique_hermiteBasis`), the Fredholm–Farkas rational dual
   certificate `Matrix.isLinearSolvable_ratCast_iff_forall_transpose_mulVec_eq_zero`, induced
   integral insolvability `Matrix.not_isLinearSolvable_of_exists_rat_transpose_mulVec_eq_zero`, and
   nontrivial positive and negative separation witnesses on `Fin 2 → ℤ` (comparing rational
   solvability with `ℤ`-torsion obstruction on `Matrix.diagonal ![2, 1]`).

## Main declarations

- `Matrix.rowLinearSolSet`, `Matrix.IsRowLinearSolvable`: hyperplane dot-product solution set and
  solvability predicate.
- `Matrix.linearSolSet`, `Matrix.IsLinearSolvable`: matrix linear Diophantine solution set and
  solvability predicate.
- `Matrix.linearSolEquivKer`: affine translation equivalence between `LinearMap.ker A.mulVecLin`
  and `A.linearSolSet b` around a particular solution `x₀`.
- `Matrix.linearSolEquivOfGL`, `Matrix.isLinearSolvable_mul_mul_iff_of_GL`,
  `Matrix.isLinearSolvable_mul_mul_iff`: explicit solution-set equivalence and solvability
  invariance under two-sided unimodular transformations.
- `Int.tupleGcd`, `Matrix.isRowLinearSolvable_iff_mem_span`,
  `Matrix.isRowLinearSolvable_int_iff_tupleGcd_dvd`, `Matrix.dvd_of_isLinearSolvable`: ideal-span,
  integer tuple greatest-common-divisor, and common entry divisor criteria.
- `Matrix.isLinearSolvable_iff_forall_dvd_of_mul_mul_eq_diagonal`,
  `Matrix.exists_isUnit_det_mul_mul_eq_diagonal_and_isLinearSolvable_iff`,
  `Matrix.exists_smith_normal_form_and_isLinearSolvable_iff`,
  `Matrix.invariant_factor_zero_dvd_of_isLinearSolvable`: unimodular diagonalization solvability
  criterion, principal-ideal-domain existence bridge, and nonsingular integer Smith normal form
  and first-invariant-factor divisibility bridges.
- `Matrix.zeroLocusExtend`, `Matrix.kerLinearEquivFreeCoords`, `Matrix.linearSolEquivFreeCoords`,
  `Matrix.subsingleton_linearSolSet_of_det_ne_zero`, `Matrix.eq_of_mem_linearSolSet_of_det_ne_zero`:
  free-coordinate kernel isomorphism, affine lattice parametrization, and nonsingular uniqueness
  over integral domains.
- `Matrix.isLinearSolvable_int_iff_existsUnique_hermiteBasis`: rectangular integer solvability via
  unique `Matrix.hermiteBasis` coordinates.
- `Matrix.isLinearSolvable_field_iff_forall_transpose_mulVec_eq_zero`,
  `Matrix.isLinearSolvable_ratCast_iff_forall_transpose_mulVec_eq_zero`,
  `Matrix.not_isLinearSolvable_of_exists_rat_transpose_mulVec_eq_zero`,
  `Matrix.linearSolSet_eq_empty_of_exists_rat_transpose_mulVec_eq_zero`,
  `Matrix.exists_fin_two_int_det_eq_two_ratCast_solvable_and_not_solvable`: Fredholm–Farkas dual
  characterization, rational dual certificate obstruction, and strict separation on `Fin 2 → ℤ`.
-/

public section

open scoped Matrix

namespace Int

section TupleGcd

variable {κ : Type*}

/-- The nonnegative generator of the ideal in `ℤ` spanned by the entries of a finite integer tuple
`a : κ → ℤ`. For the zero tuple (or empty index type), `Int.tupleGcd a = 0`. -/
noncomputable def tupleGcd (a : κ → ℤ) : ℕ :=
  (Submodule.IsPrincipal.generator (Ideal.span (Set.range a))).natAbs

/-- Definitional unfolding of `Int.tupleGcd` as the `natAbs` of the principal-ideal generator of
`Ideal.span (Set.range a)`. -/
theorem tupleGcd_def (a : κ → ℤ) :
    tupleGcd a = (Submodule.IsPrincipal.generator (Ideal.span (Set.range a))).natAbs := by rfl

/-- The tuple greatest common divisor of the zero tuple vanishes. -/
@[simp]
theorem tupleGcd_zero : tupleGcd (0 : κ → ℤ) = 0 := by
  have hmem : Submodule.IsPrincipal.generator (Ideal.span (Set.range (0 : κ → ℤ))) ∈
      Ideal.span (Set.range (0 : κ → ℤ)) :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd _).mpr dvd_rfl
  have hbot : Ideal.span (Set.range (0 : κ → ℤ)) = (⊥ : Ideal ℤ) := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  rw [tupleGcd_def]
  rw [hbot] at hmem ⊢
  rw [Ideal.mem_bot.mp hmem]; rfl

/-- An integer lies in the ideal generated by the entries of `a` if and only if it is divisible by
`(Int.tupleGcd a : ℤ)`. -/
theorem mem_span_range_iff_tupleGcd_dvd (a : κ → ℤ) (c : ℤ) :
    c ∈ Ideal.span (Set.range a) ↔ (tupleGcd a : ℤ) ∣ c := by
  rw [tupleGcd_def, Int.natAbs_dvd, ← Submodule.IsPrincipal.mem_iff_generator_dvd]

/-- The ideal in `ℤ` generated by the entries of `a` coincides with the principal ideal generated
by `(Int.tupleGcd a : ℤ)`. -/
theorem span_singleton_tupleGcd (a : κ → ℤ) :
    Ideal.span ({(tupleGcd a : ℤ)} : Set ℤ) = Ideal.span (Set.range a) := by
  ext c
  rw [Ideal.mem_span_singleton, mem_span_range_iff_tupleGcd_dvd]

/-- `(Int.tupleGcd a : ℤ)` divides every coordinate `a j` of `a`. -/
theorem tupleGcd_dvd (a : κ → ℤ) (j : κ) : (tupleGcd a : ℤ) ∣ a j :=
  (mem_span_range_iff_tupleGcd_dvd a (a j)).mp (Ideal.subset_span ⟨j, rfl⟩)

/-- An integer `d` divides `(Int.tupleGcd a : ℤ)` if and only if `d` divides every coordinate of
`a`. -/
theorem dvd_tupleGcd_iff (a : κ → ℤ) (d : ℤ) :
    d ∣ (tupleGcd a : ℤ) ↔ ∀ j : κ, d ∣ a j := by
  constructor
  · exact fun hd j ↦ hd.trans (tupleGcd_dvd a j)
  · intro hd
    have hle : Ideal.span (Set.range a) ≤ Ideal.span ({d} : Set ℤ) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hd j)
    have hmem : (tupleGcd a : ℤ) ∈ Ideal.span (Set.range a) :=
      (mem_span_range_iff_tupleGcd_dvd a _).mpr dvd_rfl
    exact Ideal.mem_span_singleton.mp (hle hmem)

end TupleGcd

end Int

namespace Matrix

/-! ### Solution sets and solvability predicates -/

section Defs

variable {R ι κ : Type*} [CommSemiring R] [Fintype κ]

/-- The hyperplane Diophantine solution set `{x : κ → R | a ⬝ᵥ x = c}` of a single linear equation
with row coefficients `a : κ → R` and scalar right-hand side `c : R`. -/
def rowLinearSolSet (a : κ → R) (c : R) : Set (κ → R) :=
  {x | a ⬝ᵥ x = c}

/-- Definitional expansion of `Matrix.rowLinearSolSet`. -/
theorem rowLinearSolSet_def (a : κ → R) (c : R) :
    rowLinearSolSet a c = {x | a ⬝ᵥ x = c} := by rfl

/-- Membership characterization for `Matrix.rowLinearSolSet`. -/
@[simp, grind =]
theorem mem_rowLinearSolSet_iff {a : κ → R} {c : R} {x : κ → R} :
    x ∈ rowLinearSolSet a c ↔ a ⬝ᵥ x = c := by rfl

/-- A single linear dot-product equation `a ⬝ᵥ x = c` is solvable over `R` when its solution set
`Matrix.rowLinearSolSet a c` is nonempty. -/
def IsRowLinearSolvable (a : κ → R) (c : R) : Prop :=
  (rowLinearSolSet a c).Nonempty

/-- Definitional expansion of `Matrix.IsRowLinearSolvable`. -/
theorem isRowLinearSolvable_def (a : κ → R) (c : R) :
    IsRowLinearSolvable a c ↔ (rowLinearSolSet a c).Nonempty := by rfl

/-- Characterization of `Matrix.IsRowLinearSolvable` via existence of a dot-product solution. -/
@[simp, grind =]
theorem isRowLinearSolvable_iff {a : κ → R} {c : R} :
    IsRowLinearSolvable a c ↔ ∃ x : κ → R, a ⬝ᵥ x = c := by rfl

/-- Zero right-hand side is always solvable for a single linear equation via `x = 0`. -/
theorem zero_mem_rowLinearSolSet_zero (a : κ → R) : (0 : κ → R) ∈ rowLinearSolSet a 0 := by simp

/-- Any homogeneous single-row equation `a ⬝ᵥ x = 0` is linearly solvable. -/
theorem isRowLinearSolvable_zero (a : κ → R) : IsRowLinearSolvable a 0 :=
  ⟨0, zero_mem_rowLinearSolSet_zero a⟩

/-- The linear Diophantine solution set `{x : κ → R | A *ᵥ x = b}` of a matrix system `A *ᵥ x = b`
over `R`. -/
def linearSolSet (A : Matrix ι κ R) (b : ι → R) : Set (κ → R) :=
  {x | A *ᵥ x = b}

/-- Definitional expansion of `Matrix.linearSolSet`. -/
theorem linearSolSet_def (A : Matrix ι κ R) (b : ι → R) :
    A.linearSolSet b = {x | A *ᵥ x = b} := by rfl

/-- Membership characterization for `Matrix.linearSolSet`. -/
@[simp, grind =]
theorem mem_linearSolSet_iff {A : Matrix ι κ R} {b : ι → R} {x : κ → R} :
    x ∈ A.linearSolSet b ↔ A *ᵥ x = b := by rfl

/-- A matrix linear system `A *ᵥ x = b` is solvable over `R` when its solution set
`A.linearSolSet b` is nonempty. -/
def IsLinearSolvable (A : Matrix ι κ R) (b : ι → R) : Prop :=
  (A.linearSolSet b).Nonempty

/-- Definitional expansion of `Matrix.IsLinearSolvable`. -/
theorem isLinearSolvable_def (A : Matrix ι κ R) (b : ι → R) :
    A.IsLinearSolvable b ↔ (A.linearSolSet b).Nonempty := by rfl

/-- Characterization of `Matrix.IsLinearSolvable` via existence of a matrix-vector solution. -/
@[simp, grind =]
theorem isLinearSolvable_iff {A : Matrix ι κ R} {b : ι → R} :
    A.IsLinearSolvable b ↔ ∃ x : κ → R, A *ᵥ x = b := by rfl

/-- Solvability of `A *ᵥ x = b` is equivalent to membership of `b` in the `R`-linear column range
`LinearMap.range A.mulVecLin`. -/
theorem isLinearSolvable_iff_mem_range {A : Matrix ι κ R} {b : ι → R} :
    A.IsLinearSolvable b ↔ b ∈ LinearMap.range A.mulVecLin := by rfl

/-- The solution set of `A *ᵥ x = b` is empty if and only if `(A, b)` is not linearly solvable. -/
theorem linearSolSet_eq_empty_iff {A : Matrix ι κ R} {b : ι → R} :
    A.linearSolSet b = ∅ ↔ ¬ A.IsLinearSolvable b :=
  Set.not_nonempty_iff_eq_empty.symm

/-- The zero vector solves any homogeneous matrix system `A *ᵥ x = 0`. -/
theorem zero_mem_linearSolSet_zero (A : Matrix ι κ R) : (0 : κ → R) ∈ A.linearSolSet 0 := by simp

/-- Every homogeneous matrix system `A *ᵥ x = 0` is linearly solvable. -/
theorem isLinearSolvable_zero (A : Matrix ι κ R) : A.IsLinearSolvable 0 :=
  ⟨0, zero_mem_linearSolSet_zero A⟩

/-- Scalar ring homomorphisms carry solutions of `A *ᵥ x = b` over `R` to solutions of the mapped
system `(A.map f) *ᵥ (f ∘ x) = f ∘ b`. -/
theorem map_comp_mem_linearSolSet {S : Type*} [CommSemiring S] (f : R →+* S)
    {A : Matrix ι κ R} {b : ι → R} {x : κ → R} (hx : x ∈ A.linearSolSet b) :
    (f ∘ x) ∈ (A.map f).linearSolSet (f ∘ b) := by
  rw [mem_linearSolSet_iff] at hx ⊢
  ext i
  simpa only [mulVec, dotProduct, map_apply, Function.comp_apply, map_sum, map_mul] using
    congrArg f (congrFun hx i)

/-- If `(A, b)` is linearly solvable over `R`, then `(A.map f, f ∘ b)` is linearly solvable along
any ring homomorphism `f : R →+* S`. -/
theorem IsLinearSolvable.map {S : Type*} [CommSemiring S] (f : R →+* S)
    {A : Matrix ι κ R} {b : ι → R} (h : A.IsLinearSolvable b) :
    (A.map f).IsLinearSolvable (f ∘ b) := by
  rcases h with ⟨x, hx⟩
  exact ⟨f ∘ x, map_comp_mem_linearSolSet f hx⟩

/-- Common entry divisor obstruction: if `d` divides every entry of `A` and `A *ᵥ x = b` is
solvable over `R`, then `d` divides every entry of `b`. -/
theorem dvd_of_isLinearSolvable {A : Matrix ι κ R} {b : ι → R} {d : R}
    (hA : ∀ i j, d ∣ A i j) (hsol : A.IsLinearSolvable b) (i : ι) :
    d ∣ b i := by
  rcases hsol with ⟨x, rfl⟩
  exact Finset.dvd_sum fun j _ ↦ (hA i j).mul_right (x j)

end Defs

/-! ### Affine kernel cosets, unimodular equivalence, and ideal / gcd criteria -/

section AffineAndUnimodular

variable {R ι κ : Type*} [CommRing R] [Fintype κ]

/-- Given a particular solution `x₀ ∈ A.linearSolSet b`, a vector `x : κ → R` solves `A *ᵥ x = b`
if and only if `x - x₀` lies in `LinearMap.ker A.mulVecLin`. -/
theorem mem_linearSolSet_iff_sub_mem_ker {A : Matrix ι κ R} {b : ι → R} {x₀ : κ → R}
    (hx₀ : x₀ ∈ A.linearSolSet b) {x : κ → R} :
    x ∈ A.linearSolSet b ↔ x - x₀ ∈ LinearMap.ker A.mulVecLin := by
  rw [mem_linearSolSet_iff] at hx₀ ⊢
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, hx₀, sub_eq_zero]

/-- Given a particular solution `x₀ ∈ rowLinearSolSet a c`, a vector `x : κ → R` satisfies
`a ⬝ᵥ x = c` if and only if `a ⬝ᵥ (x - x₀) = 0`. -/
theorem mem_rowLinearSolSet_iff_dotProduct_sub_eq_zero {a : κ → R} {c : R} {x₀ : κ → R}
    (hx₀ : x₀ ∈ rowLinearSolSet a c) {x : κ → R} :
    x ∈ rowLinearSolSet a c ↔ a ⬝ᵥ (x - x₀) = 0 := by
  rw [mem_rowLinearSolSet_iff] at hx₀ ⊢
  rw [dotProduct_sub, hx₀, sub_eq_zero]

/-- Explicit affine coset parametrization of `A.linearSolSet b` by `LinearMap.ker A.mulVecLin`
via translation `z ↦ x₀ + z` around a particular solution `x₀ ∈ A.linearSolSet b`. -/
def linearSolEquivKer {A : Matrix ι κ R} {b : ι → R} (x₀ : κ → R)
    (hx₀ : x₀ ∈ A.linearSolSet b) :
    LinearMap.ker A.mulVecLin ≃ A.linearSolSet b where
  toFun z := ⟨x₀ + z.val, by
    have hz : A *ᵥ z.val = 0 := z.property
    rw [mem_linearSolSet_iff, mulVec_add, mem_linearSolSet_iff.mp hx₀, hz, add_zero]⟩
  invFun x := ⟨x.val - x₀, (mem_linearSolSet_iff_sub_mem_ker hx₀).mp x.property⟩
  left_inv z := Subtype.ext (add_sub_cancel_left x₀ z.val)
  right_inv x := Subtype.ext (add_sub_cancel x₀ x.val)

/-- Forward evaluation formula for `Matrix.linearSolEquivKer`. -/
@[simp]
theorem linearSolEquivKer_apply {A : Matrix ι κ R} {b : ι → R} (x₀ : κ → R)
    (hx₀ : x₀ ∈ A.linearSolSet b) (z : LinearMap.ker A.mulVecLin) :
    (linearSolEquivKer x₀ hx₀ z : κ → R) = x₀ + z.val := by rfl

/-- Inverse evaluation formula for `Matrix.linearSolEquivKer`. -/
@[simp]
theorem linearSolEquivKer_symm_apply {A : Matrix ι κ R} {b : ι → R} (x₀ : κ → R)
    (hx₀ : x₀ ∈ A.linearSolSet b) (x : A.linearSolSet b) :
    ((linearSolEquivKer x₀ hx₀).symm x : κ → R) = x.val - x₀ := by rfl

/-- Over any commutative ring `R`, the single-row dot-product equation `a ⬝ᵥ x = c` is solvable if
and only if `c` belongs to the ideal generated by the entries of `a`. -/
theorem isRowLinearSolvable_iff_mem_span (a : κ → R) (c : R) :
    IsRowLinearSolvable a c ↔ c ∈ Ideal.span (Set.range a) := by
  rw [isRowLinearSolvable_iff, Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simp [dotProduct, mul_comm]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    simp [dotProduct, mul_comm]

/-- Over `ℤ`, the single-row linear Diophantine equation `a ⬝ᵥ x = c` is solvable if and only if
`(Int.tupleGcd a : ℤ)` divides `c`. -/
theorem isRowLinearSolvable_int_iff_tupleGcd_dvd (a : κ → ℤ) (c : ℤ) :
    IsRowLinearSolvable a c ↔ (Int.tupleGcd a : ℤ) ∣ c := by
  rw [isRowLinearSolvable_iff_mem_span, Int.mem_span_range_iff_tupleGcd_dvd]

section UnimodularGL

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Explicit bijection between the solution sets of `(L * A * Q, L *ᵥ b)` and `(A, b)` for
invertible row and column matrices `L ∈ GL ι R` and `Q ∈ GL κ R`, acting by `y ↦ Q *ᵥ y` with
inverse `x ↦ Q⁻¹ *ᵥ x`. -/
def linearSolEquivOfGL (A : Matrix ι κ R) (b : ι → R)
    (L : GeneralLinearGroup ι R) (Q : GeneralLinearGroup κ R) :
    linearSolSet ((L : Matrix ι ι R) * A * (Q : Matrix κ κ R)) ((L : Matrix ι ι R) *ᵥ b) ≃
      A.linearSolSet b where
  toFun y := ⟨(Q : Matrix κ κ R) *ᵥ y.val, by
    have hy : ((L : Matrix ι ι R) * A * (Q : Matrix κ κ R)) *ᵥ y.val =
        (L : Matrix ι ι R) *ᵥ b := mem_linearSolSet_iff.mp y.property
    have hL_inv : (↑L⁻¹ : Matrix ι ι R) * (L : Matrix ι ι R) = 1 :=
      congrArg Units.val (inv_mul_cancel L)
    rw [mem_linearSolSet_iff]
    calc A *ᵥ ((Q : Matrix κ κ R) *ᵥ y.val)
        = ((↑L⁻¹ : Matrix ι ι R) * (L : Matrix ι ι R)) *ᵥ
            (A *ᵥ ((Q : Matrix κ κ R) *ᵥ y.val)) := by rw [hL_inv, one_mulVec]
      _ = (↑L⁻¹ : Matrix ι ι R) *ᵥ
            (((L : Matrix ι ι R) * A * (Q : Matrix κ κ R)) *ᵥ y.val) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (↑L⁻¹ : Matrix ι ι R) *ᵥ ((L : Matrix ι ι R) *ᵥ b) := by rw [hy]
      _ = b := by rw [mulVec_mulVec, hL_inv, one_mulVec]⟩
  invFun x := ⟨(↑Q⁻¹ : Matrix κ κ R) *ᵥ x.val, by
    have hx : A *ᵥ x.val = b := mem_linearSolSet_iff.mp x.property
    have hQ : (Q : Matrix κ κ R) * (↑Q⁻¹ : Matrix κ κ R) = 1 :=
      congrArg Units.val (mul_inv_cancel Q)
    rw [mem_linearSolSet_iff]
    calc ((L : Matrix ι ι R) * A * (Q : Matrix κ κ R)) *ᵥ ((↑Q⁻¹ : Matrix κ κ R) *ᵥ x.val)
        = (L : Matrix ι ι R) *ᵥ (A *ᵥ (((Q : Matrix κ κ R) * (↑Q⁻¹ : Matrix κ κ R)) *ᵥ x.val)) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (L : Matrix ι ι R) *ᵥ b := by rw [hQ, one_mulVec, hx]⟩
  left_inv y := Subtype.ext <| by
    change (↑Q⁻¹ : Matrix κ κ R) *ᵥ ((Q : Matrix κ κ R) *ᵥ y.val) = y.val
    have hQ : (↑Q⁻¹ : Matrix κ κ R) * (Q : Matrix κ κ R) = 1 :=
      congrArg Units.val (inv_mul_cancel Q)
    rw [mulVec_mulVec, hQ, one_mulVec]
  right_inv x := Subtype.ext <| by
    change (Q : Matrix κ κ R) *ᵥ ((↑Q⁻¹ : Matrix κ κ R) *ᵥ x.val) = x.val
    have hQ : (Q : Matrix κ κ R) * (↑Q⁻¹ : Matrix κ κ R) = 1 :=
      congrArg Units.val (mul_inv_cancel Q)
    rw [mulVec_mulVec, hQ, one_mulVec]

/-- Forward evaluation formula for `Matrix.linearSolEquivOfGL`. -/
@[simp]
theorem linearSolEquivOfGL_apply (A : Matrix ι κ R) (b : ι → R)
    (L : GeneralLinearGroup ι R) (Q : GeneralLinearGroup κ R)
    (y : linearSolSet ((L : Matrix ι ι R) * A * (Q : Matrix κ κ R))
      ((L : Matrix ι ι R) *ᵥ b)) :
    (linearSolEquivOfGL A b L Q y : κ → R) = (Q : Matrix κ κ R) *ᵥ y.val := by rfl

/-- Inverse evaluation formula for `Matrix.linearSolEquivOfGL`. -/
@[simp]
theorem linearSolEquivOfGL_symm_apply (A : Matrix ι κ R) (b : ι → R)
    (L : GeneralLinearGroup ι R) (Q : GeneralLinearGroup κ R) (x : A.linearSolSet b) :
    ((linearSolEquivOfGL A b L Q).symm x : κ → R) = (↑Q⁻¹ : Matrix κ κ R) *ᵥ x.val := by rfl

/-- Two-sided `GL` equivalence preserves linear solvability: `((L * A * Q), L *ᵥ b)` is solvable
if and only if `(A, b)` is solvable. -/
theorem isLinearSolvable_mul_mul_iff_of_GL (A : Matrix ι κ R) (b : ι → R)
    (L : GeneralLinearGroup ι R) (Q : GeneralLinearGroup κ R) :
    IsLinearSolvable ((L : Matrix ι ι R) * A * (Q : Matrix κ κ R)) ((L : Matrix ι ι R) *ᵥ b) ↔
      A.IsLinearSolvable b := by
  rw [isLinearSolvable_def, isLinearSolvable_def, ← Set.nonempty_coe_sort,
    ← Set.nonempty_coe_sort]
  exact (linearSolEquivOfGL A b L Q).nonempty_congr

/-- Two-sided unimodular transformation by matrices `L` and `Q` of unit determinant preserves
linear solvability: `(L * A * Q) *ᵥ y = L *ᵥ b` is solvable if and only if `A *ᵥ x = b` is
solvable. -/
theorem isLinearSolvable_mul_mul_iff {A : Matrix ι κ R} {b : ι → R}
    {L : Matrix ι ι R} {Q : Matrix κ κ R} (hL : IsUnit L.det) (hQ : IsUnit Q.det) :
    IsLinearSolvable (L * A * Q) (L *ᵥ b) ↔ A.IsLinearSolvable b :=
  isLinearSolvable_mul_mul_iff_of_GL A b (GeneralLinearGroup.mk'' L hL)
    (GeneralLinearGroup.mk'' Q hQ)

end UnimodularGL

end AffineAndUnimodular

/-! ### Smith diagonalization, free kernel coordinates, and nonsingular uniqueness -/

section DiagonalSolvability

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- A diagonal system `(diagonal d) *ᵥ y = v` is solvable over `R` if and only if `d i ∣ v i` for
every coordinate `i : ι`. -/
theorem isLinearSolvable_diagonal_iff (d v : ι → R) :
    (diagonal d).IsLinearSolvable v ↔ ∀ i : ι, d i ∣ v i := by
  rw [isLinearSolvable_iff]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, by simp [mulVec_diagonal]⟩
  · intro hd
    choose y hy using hd
    refine ⟨y, ?_⟩
    ext i
    simp [mulVec_diagonal, hy i]

end DiagonalSolvability

section UnimodularDiagonalization

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- **Unimodular diagonalization solvability criterion.** If `L, Q : Matrix ι ι R` have unit
determinants and satisfy `L * A * Q = Matrix.diagonal d`, then `A *ᵥ x = b` is solvable over `R`
if and only if `d i ∣ (L *ᵥ b) i` for every `i : ι`. -/
theorem isLinearSolvable_iff_forall_dvd_of_mul_mul_eq_diagonal {A L Q : Matrix ι ι R} {d : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d) (b : ι → R) :
    A.IsLinearSolvable b ↔ ∀ i : ι, d i ∣ (L *ᵥ b) i := by
  rw [← isLinearSolvable_mul_mul_iff hL hQ, hdiag, isLinearSolvable_diagonal_iff]

/-- Over any principal ideal domain `R`, every square matrix `A : Matrix ι ι R` admits unit-
determinant matrices `L, Q` and diagonal entries `d : ι → R` such that `L * A * Q = diagonal d`
and `A.IsLinearSolvable b ↔ ∀ i, d i ∣ (L *ᵥ b) i` holds simultaneously for every `b : ι → R`. -/
theorem exists_isUnit_det_mul_mul_eq_diagonal_and_isLinearSolvable_iff [IsDomain R]
    [IsPrincipalIdealRing R] (A : Matrix ι ι R) :
    ∃ (L Q : Matrix ι ι R) (d : ι → R),
      IsUnit L.det ∧ IsUnit Q.det ∧ L * A * Q = diagonal d ∧
        ∀ b : ι → R, A.IsLinearSolvable b ↔ ∀ i : ι, d i ∣ (L *ᵥ b) i := by
  obtain ⟨L, Q, d, hL, hQ, hdiag⟩ := A.exists_mul_mul_eq_diagonal
  exact ⟨L, Q, d, hL, hQ, hdiag,
    isLinearSolvable_iff_forall_dvd_of_mul_mul_eq_diagonal hL hQ hdiag⟩

end UnimodularDiagonalization

/-- **Nonsingular integer Smith normal form solvability criterion.** Every nonsingular integer
matrix `A : Matrix (Fin n) (Fin n) ℤ` (`A.det ≠ 0`) admits `L, R ∈ GL (Fin n) ℤ` and a strictly
positive divisibility chain `d : Fin n → ℤ` with `L * A * R = diagonal d` such that for every
`b : Fin n → ℤ`, `A.IsLinearSolvable b ↔ ∀ i, d i ∣ (L *ᵥ b) i`. -/
theorem exists_smith_normal_form_and_isLinearSolvable_iff {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    ∃ (L R : GeneralLinearGroup (Fin n) ℤ) (d : Fin n → ℤ),
      (∀ i, 0 < d i) ∧ (∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j) ∧
      (L : Matrix (Fin n) (Fin n) ℤ) * A * (R : Matrix (Fin n) (Fin n) ℤ) = diagonal d ∧
      ∀ b : Fin n → ℤ, A.IsLinearSolvable b ↔
        ∀ i : Fin n, d i ∣ ((L : Matrix (Fin n) (Fin n) ℤ) *ᵥ b) i := by
  obtain ⟨L, R, d, hd_pos, hd_chain, hdiag⟩ := A.exists_smith_normal_form_of_det_ne_zero hA
  exact ⟨L, R, d, hd_pos, hd_chain, hdiag,
    isLinearSolvable_iff_forall_dvd_of_mul_mul_eq_diagonal
      (isUnits_det_units L) (isUnits_det_units R) hdiag⟩

/-- If `L * A * R = diagonal d` is a chained unimodular diagonalization (`d 0 ∣ d k` for all `k`)
over a commutative semiring `S` and `A.IsLinearSolvable b`, then the first invariant factor `d 0`
divides every coordinate `b i`. -/
theorem invariant_factor_zero_dvd_of_isLinearSolvable {S : Type*} [CommSemiring S] {n : ℕ}
    [NeZero n] {A : Matrix (Fin n) (Fin n) S} {d : Fin n → S} (hd0 : ∀ k, d 0 ∣ d k)
    (L R : GeneralLinearGroup (Fin n) S)
    (h : (L : Matrix (Fin n) (Fin n) S) * A * (R : Matrix (Fin n) (Fin n) S) = diagonal d)
    {b : Fin n → S} (hb : A.IsLinearSolvable b) (i : Fin n) :
    d 0 ∣ b i :=
  dvd_of_isLinearSolvable (invariant_factor_zero_dvd_entries A d hd0 L R h) hb i

section ZeroLocusExtend

variable {R ι : Type*} [Zero R]

/-- Extends a coordinate tuple `t : {i : ι // d i = 0} → R` supported on the zero-locus of `d` to
the full index type `ι → R` by setting coordinates with `d i ≠ 0` to `0`. -/
noncomputable def zeroLocusExtend (d : ι → R) (t : {i : ι // d i = 0} → R) : ι → R :=
  fun i ↦ dite (d i = 0) (h := Classical.propDecidable _) (fun h ↦ t ⟨i, h⟩) (fun _ ↦ 0)

/-- Definitional expansion of `Matrix.zeroLocusExtend`. -/
theorem zeroLocusExtend_def (d : ι → R) (t : {i : ι // d i = 0} → R) (i : ι) :
    zeroLocusExtend d t i =
      dite (d i = 0) (h := Classical.propDecidable _) (fun h ↦ t ⟨i, h⟩) (fun _ ↦ 0) := by rfl

/-- On an index `i` where `d i = 0`, `Matrix.zeroLocusExtend d t i` equals `t ⟨i, hi⟩`. -/
@[simp]
theorem zeroLocusExtend_apply_of_eq_zero {d : ι → R} (t : {i : ι // d i = 0} → R) {i : ι}
    (hi : d i = 0) :
    zeroLocusExtend d t i = t ⟨i, hi⟩ :=
  dite_eq_left hi

/-- On an index `i` where `d i ≠ 0`, `Matrix.zeroLocusExtend d t i` vanishes. -/
@[simp]
theorem zeroLocusExtend_apply_of_ne_zero {d : ι → R} (t : {i : ι // d i = 0} → R) {i : ι}
    (hi : d i ≠ 0) :
    zeroLocusExtend d t i = 0 :=
  dite_eq_right hi

/-- Under any decidability instance on `fun i ↦ d i = 0`, `Matrix.zeroLocusExtend d t` agrees with
`fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0`. -/
theorem zeroLocusExtend_eq_dite {d : ι → R} [DecidablePred fun i : ι ↦ d i = 0]
    (t : {i : ι // d i = 0} → R) :
    zeroLocusExtend d t = fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0 := by
  ext i
  by_cases hi : d i = 0
  · rw [zeroLocusExtend_apply_of_eq_zero t hi, dite_eq_left hi]
  · rw [zeroLocusExtend_apply_of_ne_zero t hi, dite_eq_right hi]

end ZeroLocusExtend

section ZeroLocusExtendLinear

variable {R ι : Type*} [Semiring R]

private lemma zeroLocusExtend_add (d : ι → R) (t₁ t₂ : {i : ι // d i = 0} → R) :
    zeroLocusExtend d (t₁ + t₂) = zeroLocusExtend d t₁ + zeroLocusExtend d t₂ := by
  ext i
  by_cases hi : d i = 0 <;> simp [hi]

private lemma zeroLocusExtend_smul (d : ι → R) (r : R) (t : {i : ι // d i = 0} → R) :
    zeroLocusExtend d (r • t) = r • zeroLocusExtend d t := by
  ext i
  by_cases hi : d i = 0 <;> simp [hi]

end ZeroLocusExtendLinear

section DomainKernelAndUniqueness

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]

/-- Over an integral domain `R`, a unit-determinant diagonalization `L * A * Q = diagonal d`
identifies `{i : ι // d i = 0} → R` `R`-linearly with `LinearMap.ker A.mulVecLin` via
`t ↦ Q *ᵥ zeroLocusExtend d t` with inverse `z ↦ fun i ↦ (Q⁻¹ *ᵥ z.1) i.1`. -/
noncomputable def kerLinearEquivFreeCoords {A L Q : Matrix ι ι R} {d : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d) :
    ({i : ι // d i = 0} → R) ≃ₗ[R] LinearMap.ker A.mulVecLin where
  toFun t := ⟨Q *ᵥ zeroLocusExtend d t, by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    have h1 : L *ᵥ (A *ᵥ (Q *ᵥ zeroLocusExtend d t)) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, hdiag]
      ext i
      by_cases hi : d i = 0 <;> simp [mulVec_diagonal, hi]
    have h2 := congrArg (L⁻¹ *ᵥ ·) h1
    rwa [mulVec_mulVec, nonsing_inv_mul L hL, one_mulVec, mulVec_zero] at h2⟩
  map_add' t₁ t₂ := Subtype.ext <| by
    change Q *ᵥ zeroLocusExtend d (t₁ + t₂) =
      Q *ᵥ zeroLocusExtend d t₁ + Q *ᵥ zeroLocusExtend d t₂
    rw [zeroLocusExtend_add, mulVec_add]
  map_smul' r t := Subtype.ext <| by
    change Q *ᵥ zeroLocusExtend d (r • t) = r • (Q *ᵥ zeroLocusExtend d t)
    rw [zeroLocusExtend_smul, mulVec_smul]
  invFun z i := (Q⁻¹ *ᵥ z.val) i.val
  left_inv t := by
    ext ⟨i, hi⟩
    simp [mulVec_mulVec, nonsing_inv_mul Q hQ, hi]
  right_inv z := Subtype.ext <| by
    have hz : L *ᵥ (A *ᵥ z.val) = 0 := by
      have hz0 : A *ᵥ z.val = 0 := z.property
      rw [hz0, mulVec_zero]
    have hQz : diagonal d *ᵥ (Q⁻¹ *ᵥ z.val) = 0 := by
      calc diagonal d *ᵥ (Q⁻¹ *ᵥ z.val)
          = (L * A * Q) *ᵥ (Q⁻¹ *ᵥ z.val) := by rw [hdiag]
        _ = L *ᵥ (A *ᵥ ((Q * Q⁻¹) *ᵥ z.val)) := by simp [mulVec_mulVec, Matrix.mul_assoc]
        _ = L *ᵥ (A *ᵥ z.val) := by rw [mul_nonsing_inv Q hQ, one_mulVec]
        _ = 0 := hz
    have hcoord : zeroLocusExtend d (fun i : {i : ι // d i = 0} ↦ (Q⁻¹ *ᵥ z.val) i.val) =
        Q⁻¹ *ᵥ z.val := by
      ext j
      by_cases hj : d j = 0
      · simp [hj]
      · rw [zeroLocusExtend_apply_of_ne_zero _ hj]
        have hdj := congrFun hQz j
        simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hdj
        exact (hdj.resolve_left hj).symm
    change Q *ᵥ zeroLocusExtend d (fun i : {i : ι // d i = 0} ↦ (Q⁻¹ *ᵥ z.val) i.val) = z.val
    rw [hcoord, mulVec_mulVec, mul_nonsing_inv Q hQ, one_mulVec]

/-- Forward evaluation formula for `Matrix.kerLinearEquivFreeCoords`. -/
@[simp]
theorem kerLinearEquivFreeCoords_apply {A L Q : Matrix ι ι R} {d : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (t : {i : ι // d i = 0} → R) :
    (kerLinearEquivFreeCoords hL hQ hdiag t : ι → R) = Q *ᵥ zeroLocusExtend d t := by rfl

/-- Under a decidability instance on `fun i ↦ d i = 0`, `Matrix.kerLinearEquivFreeCoords` acts by
`t ↦ Q *ᵥ (fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0)`. -/
theorem kerLinearEquivFreeCoords_apply_dite {A L Q : Matrix ι ι R} {d : ι → R}
    [DecidablePred fun i : ι ↦ d i = 0]
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (t : {i : ι // d i = 0} → R) :
    (kerLinearEquivFreeCoords hL hQ hdiag t : ι → R) =
      Q *ᵥ (fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0) := by
  rw [kerLinearEquivFreeCoords_apply, zeroLocusExtend_eq_dite]

/-- Inverse evaluation formula for `Matrix.kerLinearEquivFreeCoords`. -/
@[simp]
theorem kerLinearEquivFreeCoords_symm_apply {A L Q : Matrix ι ι R} {d : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (z : LinearMap.ker A.mulVecLin) (i : {i : ι // d i = 0}) :
    (kerLinearEquivFreeCoords hL hQ hdiag).symm z i = (Q⁻¹ *ᵥ z.val) i.val := by rfl

/-- Explicit affine lattice parametrization of `A.linearSolSet b` over an integral domain `R` from
a unit-determinant diagonalization `L * A * Q = diagonal d` and a particular solution
`x₀ ∈ A.linearSolSet b`, sending free coordinates `t : {i : ι // d i = 0} → R` to
`x₀ + Q *ᵥ zeroLocusExtend d t`. -/
noncomputable def linearSolEquivFreeCoords {A L Q : Matrix ι ι R} {d : ι → R} {b : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (x₀ : ι → R) (hx₀ : x₀ ∈ A.linearSolSet b) :
    ({i : ι // d i = 0} → R) ≃ A.linearSolSet b :=
  (kerLinearEquivFreeCoords hL hQ hdiag).toEquiv.trans (linearSolEquivKer x₀ hx₀)

/-- Forward evaluation formula for `Matrix.linearSolEquivFreeCoords`. -/
@[simp]
theorem linearSolEquivFreeCoords_apply {A L Q : Matrix ι ι R} {d : ι → R} {b : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (x₀ : ι → R) (hx₀ : x₀ ∈ A.linearSolSet b) (t : {i : ι // d i = 0} → R) :
    (linearSolEquivFreeCoords hL hQ hdiag x₀ hx₀ t : ι → R) =
      x₀ + Q *ᵥ zeroLocusExtend d t := by rfl

/-- Under a decidability instance on `fun i ↦ d i = 0`, `Matrix.linearSolEquivFreeCoords` acts by
`t ↦ x₀ + Q *ᵥ (fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0)`. -/
theorem linearSolEquivFreeCoords_apply_dite {A L Q : Matrix ι ι R} {d : ι → R} {b : ι → R}
    [DecidablePred fun i : ι ↦ d i = 0]
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (x₀ : ι → R) (hx₀ : x₀ ∈ A.linearSolSet b) (t : {i : ι // d i = 0} → R) :
    (linearSolEquivFreeCoords hL hQ hdiag x₀ hx₀ t : ι → R) =
      x₀ + Q *ᵥ (fun i ↦ if h : d i = 0 then t ⟨i, h⟩ else 0) := by
  rw [linearSolEquivFreeCoords_apply, zeroLocusExtend_eq_dite]

/-- Inverse evaluation formula for `Matrix.linearSolEquivFreeCoords`. -/
@[simp]
theorem linearSolEquivFreeCoords_symm_apply {A L Q : Matrix ι ι R} {d : ι → R} {b : ι → R}
    (hL : IsUnit L.det) (hQ : IsUnit Q.det) (hdiag : L * A * Q = diagonal d)
    (x₀ : ι → R) (hx₀ : x₀ ∈ A.linearSolSet b) (x : A.linearSolSet b)
    (i : {i : ι // d i = 0}) :
    (linearSolEquivFreeCoords hL hQ hdiag x₀ hx₀).symm x i = (Q⁻¹ *ᵥ (x.val - x₀)) i.val := by rfl

/-- Over an integral domain `R`, if `A : Matrix ι ι R` has nonzero determinant `A.det ≠ 0`, any
two solutions `x₁, x₂ ∈ A.linearSolSet b` are equal. -/
theorem eq_of_mem_linearSolSet_of_det_ne_zero {A : Matrix ι ι R} {b : ι → R}
    (hdet : A.det ≠ 0) {x₁ x₂ : ι → R}
    (hx₁ : x₁ ∈ A.linearSolSet b) (hx₂ : x₂ ∈ A.linearSolSet b) :
    x₁ = x₂ := by
  have hsub : A *ᵥ (x₁ - x₂) = 0 := by
    rw [mulVec_sub, mem_linearSolSet_iff.mp hx₁, mem_linearSolSet_iff.mp hx₂, sub_self]
  have hadj := congrArg (A.adjugate *ᵥ ·) hsub
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hadj
  exact sub_eq_zero.mp ((smul_eq_zero.mp hadj).resolve_left hdet)

/-- Over an integral domain `R`, if `A.det ≠ 0`, then the linear Diophantine solution set
`A.linearSolSet b` has at most one element (`Subsingleton (A.linearSolSet b)`). -/
theorem subsingleton_linearSolSet_of_det_ne_zero {A : Matrix ι ι R} (b : ι → R)
    (hdet : A.det ≠ 0) :
    Subsingleton (A.linearSolSet b) :=
  ⟨fun x₁ x₂ ↦ Subtype.ext (eq_of_mem_linearSolSet_of_det_ne_zero hdet x₁.property x₂.property)⟩

end DomainKernelAndUniqueness

/-! ### Hermite normal form criterion for rectangular integer systems -/

section HermiteCriterion

/-- **Hermite normal form solvability criterion for rectangular integer systems.** A rectangular
integer system `A *ᵥ x = b` (`A : Matrix (Fin m) (Fin n) ℤ`, `b : Fin m → ℤ`) is solvable over `ℤ`
if and only if there exists a unique coordinate vector `c : Fin A.rank → ℤ` in the canonical
column Hermite basis `A.hermiteBasis` satisfying `A.hermiteBasis *ᵥ c = b`. -/
theorem isLinearSolvable_int_iff_existsUnique_hermiteBasis {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    A.IsLinearSolvable b ↔ ∃! c : Fin A.rank → ℤ, A.hermiteBasis *ᵥ c = b := by
  rw [isLinearSolvable_iff_mem_range, A.mem_range_iff_hermite]

end HermiteCriterion

/-! ### Fredholm–Farkas rational dual certificate and integral torsion separation -/

section FredholmFarkas

/-- **Fredholm–Farkas theorem over an arbitrary field.** For a finite matrix `B : Matrix ι κ K`
over a field `K` and target vector `v : ι → K`, the linear system `B *ᵥ x = v` is solvable over `K`
if and only if every `y : ι → K` in the left kernel (`Bᵀ *ᵥ y = 0`) satisfies `y ⬝ᵥ v = 0`. -/
theorem isLinearSolvable_field_iff_forall_transpose_mulVec_eq_zero {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] (B : Matrix ι κ K) (v : ι → K) :
    B.IsLinearSolvable v ↔ ∀ y : ι → K, Bᵀ *ᵥ y = 0 → y ⬝ᵥ v = 0 := by
  classical
  rw [isLinearSolvable_iff]
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [← dotProduct_transpose_mulVec, hy, dotProduct_zero]
  · intro h
    by_contra hnsol
    have hv : v ∉ LinearMap.range B.mulVecLin := fun ⟨x, hx⟩ ↦ hnsol ⟨x, hx⟩
    obtain ⟨f, hfv, hker⟩ := Submodule.exists_le_ker_of_notMem hv
    let y : ι → K := (dotProductEquiv K ι).symm f
    have hy_app (w : ι → K) : y ⬝ᵥ w = f w := by
      have h1 := DFunLike.congr_fun ((dotProductEquiv K ι).apply_symm_apply f) w
      simpa only [y, dotProductEquiv_apply_apply] using h1
    have hBy : Bᵀ *ᵥ y = 0 := by
      ext j
      have hj := hker (B.col_mem_range_mulVecLin j)
      rw [LinearMap.mem_ker, ← hy_app, dotProduct_comm] at hj
      exact hj
    exact hfv (by rw [← hy_app, h y hBy])

/-- **Rational Fredholm–Farkas equivalence for integer systems.** For `A : Matrix (Fin m) (Fin n) ℤ`
and `b : Fin m → ℤ`, the rationalized system `(A.map Int.cast) *ᵥ x = (b · : ℚ)` is solvable over
`ℚ` if and only if every `y : Fin m → ℚ` satisfying `(A.map Int.cast)ᵀ *ᵥ y = 0` also satisfies
`y ⬝ᵥ (fun i ↦ (b i : ℚ)) = 0`. -/
theorem isLinearSolvable_ratCast_iff_forall_transpose_mulVec_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    IsLinearSolvable (A.map (Int.cast : ℤ → ℚ)) (fun i ↦ (b i : ℚ)) ↔
      ∀ y : Fin m → ℚ, (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ y = 0 →
        y ⬝ᵥ (fun i ↦ (b i : ℚ)) = 0 :=
  isLinearSolvable_field_iff_forall_transpose_mulVec_eq_zero _ _

/-- **Rational dual certificate obstruction to integral solvability.** If there exists
`y : Fin m → ℚ` such that `(A.map Int.cast)ᵀ *ᵥ y = 0` and `y ⬝ᵥ (fun i ↦ (b i : ℚ)) ≠ 0`, then
`A *ᵥ x = b` has no integer solution (`¬ A.IsLinearSolvable b`). -/
theorem not_isLinearSolvable_of_exists_rat_transpose_mulVec_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hcert : ∃ y : Fin m → ℚ, (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ y = 0 ∧
      y ⬝ᵥ (fun i ↦ (b i : ℚ)) ≠ 0) :
    ¬ A.IsLinearSolvable b := by
  rcases hcert with ⟨y, hy0, hyb⟩
  intro hsol
  have hrat : IsLinearSolvable (A.map (Int.cast : ℤ → ℚ)) (fun i ↦ (b i : ℚ)) := by
    simpa only [Int.coe_castRingHom, Function.comp_def] using hsol.map (Int.castRingHom ℚ)
  exact hyb ((isLinearSolvable_ratCast_iff_forall_transpose_mulVec_eq_zero A b).mp hrat y hy0)

/-- Under a rational dual certificate `y : Fin m → ℚ` with `(A.map Int.cast)ᵀ *ᵥ y = 0` and
`y ⬝ᵥ (fun i ↦ (b i : ℚ)) ≠ 0`, the integer solution set `A.linearSolSet b` is empty. -/
theorem linearSolSet_eq_empty_of_exists_rat_transpose_mulVec_eq_zero {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (hcert : ∃ y : Fin m → ℚ, (A.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ y = 0 ∧
      y ⬝ᵥ (fun i ↦ (b i : ℚ)) ≠ 0) :
    A.linearSolSet b = ∅ :=
  linearSolSet_eq_empty_iff.mpr
    (not_isLinearSolvable_of_exists_rat_transpose_mulVec_eq_zero hcert)

end FredholmFarkas

/-! ### Nontrivial solvability and torsion-separation witnesses on `Fin 2 → ℤ` -/

section Witnesses

/-- On `Fin 2 → ℤ`, the nonsingular diagonal matrix `A = Matrix.diagonal ![2, 1]` and target
`b = ![1, 0]` satisfy `A.det = 2`, are linearly solvable over `ℚ` (via `![1/2, 0]`), and are not
linearly solvable over `ℤ` due to `2`-torsion obstruction (`A.linearSolSet b = ∅`). -/
theorem isLinearSolvable_ratCast_and_not_int_diagonal_two_one :
    (diagonal (![2, 1] : Fin 2 → ℤ)).det = 2 ∧
      IsLinearSolvable ((diagonal (![2, 1] : Fin 2 → ℤ)).map (Int.cast : ℤ → ℚ))
        (fun i ↦ ((![1, 0] : Fin 2 → ℤ) i : ℚ)) ∧
      ¬ (diagonal (![2, 1] : Fin 2 → ℤ)).IsLinearSolvable (![1, 0] : Fin 2 → ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [det_diagonal, Fin.prod_univ_two]
  · rw [isLinearSolvable_iff]
    refine ⟨![1 / 2, 0], ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, diagonal]
  · rw [isLinearSolvable_diagonal_iff]
    intro h
    have h0 : (2 : ℤ) ∣ 1 := by simpa using h 0
    omega

/-- Strict separation between rational solvability (vanishing Fredholm–Farkas dual obstruction) and
integral solvability on the `[Nontrivial]` carrier `Fin 2 → ℤ`: there exist `A : Matrix (Fin 2)
(Fin 2) ℤ` and `b : Fin 2 → ℤ` with `A.det = 2` such that `(A.map Int.cast, b_ℚ)` is solvable over
`ℚ` whereas `A.linearSolSet b = ∅` over `ℤ`. -/
theorem exists_fin_two_int_det_eq_two_ratCast_solvable_and_not_solvable :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ),
      A.det = 2 ∧
        IsLinearSolvable (A.map (Int.cast : ℤ → ℚ)) (fun i ↦ (b i : ℚ)) ∧
        ¬ A.IsLinearSolvable b ∧ A.linearSolSet b = ∅ := by
  obtain ⟨hdet, hrat, hnint⟩ := isLinearSolvable_ratCast_and_not_int_diagonal_two_one
  exact ⟨diagonal ![2, 1], ![1, 0], hdet, hrat, hnint, linearSolSet_eq_empty_iff.mpr hnint⟩

/-- Positive and negative solvability witnesses for `Matrix.IsLinearSolvable` on the `[Nontrivial]`
carrier `Fin 2 → ℤ`. -/
theorem exists_fin_two_int_isLinearSolvable_and_not_isLinearSolvable :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ), b ≠ 0 ∧ A.IsLinearSolvable b) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (b : Fin 2 → ℤ), ¬ A.IsLinearSolvable b) := by
  refine ⟨⟨diagonal ![2, 1], ![2, 3], ?_, ?_⟩,
    ⟨diagonal ![2, 1], ![1, 0], isLinearSolvable_ratCast_and_not_int_diagonal_two_one.2.2⟩⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · rw [isLinearSolvable_diagonal_iff]
    intro i
    fin_cases i <;> simp

/-- Positive and negative solvability witnesses for `Matrix.IsRowLinearSolvable` on the
`[Nontrivial]` carrier `Fin 2 → ℤ`. -/
theorem exists_fin_two_int_isRowLinearSolvable_and_not_isRowLinearSolvable :
    (∃ (a : Fin 2 → ℤ) (c : ℤ), c ≠ 0 ∧ IsRowLinearSolvable a c) ∧
      (∃ (a : Fin 2 → ℤ) (c : ℤ), ¬ IsRowLinearSolvable a c) := by
  refine ⟨⟨![6, 10], 2, by decide, ?_⟩, ⟨![6, 10], 3, ?_⟩⟩
  · rw [isRowLinearSolvable_iff]
    refine ⟨![2, -1], ?_⟩
    simp [dotProduct, Fin.sum_univ_two]
  · rw [isRowLinearSolvable_iff]
    rintro ⟨x, hx⟩
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hx
    omega

end Witnesses

end Matrix
