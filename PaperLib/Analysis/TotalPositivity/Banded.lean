module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.JacobiInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.BidiagonalFactorization

/-!
# Banded Total Positivity, Positive Bidiagonal Factorizations, and Metelmann Structure

Foundational predicates, factor structures, and Gauss–Borel bridges for finite and semi-infinite
`(p, q)`-banded totally positive matrices, oscillatory matrices, positive bidiagonal
factorizations (`PBF`), and Metelmann bidiagonal parameterizations over universe-polymorphic
partially and linearly ordered rings and fields:

1. **Banded total positivity, total nonnegativity, and oscillatory predicates**:
   `Matrix.IsStructurallyAdmissible` (with diagonal admissibility and bandwidth monotonicity),
   `Matrix.IsBandedTotallyPositive`, `Matrix.IsInfBandedTotallyPositive`,
   `Matrix.IsInfTotallyNonneg`, and `Matrix.IsOscillatory`.
2. **Positive bidiagonal factorizations and Metelmann structure**:
   `Matrix.FinHasPBF`, `Matrix.InfPBFFactors` (with `.lower`, `.diagMat`, `.upper`, `.matrix`,
   and `.IsUniformlyBounded`), `Matrix.InfHasPBF`, `Matrix.IsMetelmannLowerParams`,
   `Matrix.IsInfMetelmannLowerParams`, `Matrix.FinIsMetelmannFactorization`, and
   `Matrix.IsInfMetelmannFactorization`.
3. **Structural and Gauss–Borel bridges**:
   unitriangularity, `(p, 0)`/`(0, q)`/`(p, q)`-bandedness, leading principal section factor
   compatibility, and normalized LDU structure for `Matrix.InfPBFFactors`; finite leading-section
   reduction for `Matrix.InfHasPBF` and `Matrix.IsInfBandedTotallyPositive`; finite-minor
   equivalence for `Matrix.IsInfTotallyNonneg`; and Gauss–Borel / canonical normalized LDU
   existence for `Matrix.IsInfBandedTotallyPositive`.
4. **Non-vacuity and sharpness witnesses**:
   active `2 × 2` finite PBF and `(1, 1)`-BTP witness, uniformly bounded constant semi-infinite
   PBF witness, and sharpness witness showing that `1 : Matrix (Fin 2) (Fin 2) R` is totally
   nonnegative and `(0, 0)`-banded yet fails `Matrix.IsBandedTotallyPositive 1 1`.

## Main declarations

* `Matrix.IsStructurallyAdmissible`, `Matrix.isStructurallyAdmissible_def`,
  `Matrix.isStructurallyAdmissible_diag`, `Matrix.isStructurallyAdmissible_finZero`,
  `Matrix.IsStructurallyAdmissible.mono`
* `Matrix.IsBandedTotallyPositive`, `Matrix.isBandedTotallyPositive_def`,
  `Matrix.IsBandedTotallyPositive.isBanded`, `Matrix.IsBandedTotallyPositive.isTotallyNonneg`,
  `Matrix.IsBandedTotallyPositive.minor_pos_iff`, `Matrix.IsBandedTotallyPositive.det_pos`
* `Matrix.IsInfBandedTotallyPositive`, `Matrix.isInfBandedTotallyPositive_def`,
  `Matrix.IsInfTotallyNonneg`, `Matrix.isInfTotallyNonneg_def`,
  `Matrix.IsOscillatory`, `Matrix.isOscillatory_def`
* `Matrix.FinHasPBF`, `Matrix.finHasPBF_def`, `Matrix.InfPBFFactors`,
  `Matrix.InfPBFFactors.lower`, `Matrix.InfPBFFactors.diagMat`,
  `Matrix.InfPBFFactors.diagMat_apply_eq`, `Matrix.InfPBFFactors.diagMat_apply_ne`,
  `Matrix.InfPBFFactors.upper`, `Matrix.InfPBFFactors.matrix`,
  `Matrix.InfPBFFactors.IsUniformlyBounded`, `Matrix.InfHasPBF`, `Matrix.infHasPBF_def`
* `Matrix.IsMetelmannLowerParams`, `Matrix.isMetelmannLowerParams_def`,
  `Matrix.isMetelmannLowerParams_zero`, `Matrix.IsInfMetelmannLowerParams`,
  `Matrix.isInfMetelmannLowerParams_def`, `Matrix.FinIsMetelmannFactorization`,
  `Matrix.finIsMetelmannFactorization_def`, `Matrix.IsInfMetelmannFactorization`,
  `Matrix.isInfMetelmannFactorization_def`
* `Matrix.InfPBFFactors.lower_isInfUnitLowerTriangular`, `Matrix.InfPBFFactors.lower_diag`,
  `Matrix.InfPBFFactors.lower_apply_of_lt`, `Matrix.InfPBFFactors.upper_isInfUnitUpperTriangular`,
  `Matrix.InfPBFFactors.upper_diag`, `Matrix.InfPBFFactors.upper_apply_of_gt`,
  `Matrix.InfPBFFactors.lower_isInfBanded`, `Matrix.InfPBFFactors.upper_isInfBanded`,
  `Matrix.InfPBFFactors.matrix_isInfBanded`, `Matrix.InfPBFFactors.leadingPrincipal_matrix`,
  `Matrix.InfPBFFactors.isInfNormalizedLDU`, `Matrix.InfHasPBF.finHasPBF`
* `Matrix.isInfBandedTotallyPositive_iff_forall_leadingPrincipal`,
  `Matrix.IsInfBandedTotallyPositive.isInfTotallyNonneg`,
  `Matrix.isInfTotallyNonneg_iff_forall_minor_nonneg`,
  `Matrix.hasGaussBorel_of_isInfBandedTotallyPositive`,
  `Matrix.isInfNormalizedLDU_normFactor_of_isInfBandedTotallyPositive`
* `Matrix.exists_finHasPBF_and_isBandedTotallyPositive_finTwo`,
  `Matrix.exists_infHasPBF_uniformlyBounded_const`,
  `Matrix.not_isBandedTotallyPositive_one_finTwo`

## References

* Amílcar Branquinho, Ana Foulquié-Moreno, Manuel Mañas, *Spectral theory for Markov chains with
  transition matrix admitting a stochastic bidiagonal factorization*, arXiv:2601.10890 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Banded total positivity, total nonnegativity, and oscillatory predicates -/

section Predicates

/-- A minor indexed by `rows, cols : Fin r → ℕ` is *structurally admissible* for lower bandwidth
`p` and upper bandwidth `q` if `-(q : ℤ) ≤ (rows a : ℤ) - cols a ≤ p` for every `a : Fin r`. -/
def IsStructurallyAdmissible (p q : ℕ) {r : ℕ} (rows cols : Fin r → ℕ) : Prop :=
  ∀ a : Fin r, -(q : ℤ) ≤ (rows a : ℤ) - cols a ∧ (rows a : ℤ) - cols a ≤ p

/-- Definitional characterization of `Matrix.IsStructurallyAdmissible`. -/
theorem isStructurallyAdmissible_def (p q : ℕ) {r : ℕ} (rows cols : Fin r → ℕ) :
    IsStructurallyAdmissible p q rows cols ↔
      ∀ a : Fin r, -(q : ℤ) ≤ (rows a : ℤ) - cols a ∧ (rows a : ℤ) - cols a ≤ p :=
  Iff.rfl

/-- Every principal index tuple `(rows, rows)` is structurally admissible for any `(p, q)`. -/
@[simp] theorem isStructurallyAdmissible_diag (p q : ℕ) {r : ℕ} (rows : Fin r → ℕ) :
    IsStructurallyAdmissible p q rows rows := fun a ↦ by
  rw [sub_self]
  exact ⟨by omega, by omega⟩

/-- Every empty (`r = 0`) minor index pair is structurally admissible for any `(p, q)`. -/
@[simp] theorem isStructurallyAdmissible_finZero (p q : ℕ) (rows cols : Fin 0 → ℕ) :
    IsStructurallyAdmissible p q rows cols := fun a ↦ a.elim0

/-- Increasing either bandwidth parameter preserves `Matrix.IsStructurallyAdmissible`. -/
theorem IsStructurallyAdmissible.mono {p₁ p₂ q₁ q₂ r : ℕ} {rows cols : Fin r → ℕ}
    (h : IsStructurallyAdmissible p₁ q₁ rows cols) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    IsStructurallyAdmissible p₂ q₂ rows cols := fun a ↦ by
  have ha := h a
  omega

/-- Finite `(p, q)`-banded total positivity (`BTP_{p,q}^{(d)}`): `T` is `(p, q)`-banded, totally
nonnegative, and a minor `det (T.submatrix rows cols)` is strictly positive if and only if
`(rows, cols)` is structurally admissible for `(p, q)`. -/
def IsBandedTotallyPositive {d : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) : Prop :=
  T.IsBanded p q ∧ T.IsTotallyNonneg ∧
    ∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → Fin d⦄,
      StrictMono rows → StrictMono cols →
        (0 < (T.submatrix rows cols).det ↔
          IsStructurallyAdmissible p q (fun a ↦ (rows a).val) (fun a ↦ (cols a).val))

/-- Definitional characterization of `Matrix.IsBandedTotallyPositive`. -/
theorem isBandedTotallyPositive_def {d : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) :
    IsBandedTotallyPositive p q T ↔
      T.IsBanded p q ∧ T.IsTotallyNonneg ∧
        ∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → Fin d⦄,
          StrictMono rows → StrictMono cols →
            (0 < (T.submatrix rows cols).det ↔
              IsStructurallyAdmissible p q (fun a ↦ (rows a).val) (fun a ↦ (cols a).val)) :=
  Iff.rfl

/-- A `(p, q)`-banded totally positive matrix is `(p, q)`-banded. -/
theorem IsBandedTotallyPositive.isBanded {d p q : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {T : Matrix (Fin d) (Fin d) R} (hT : IsBandedTotallyPositive p q T) :
    T.IsBanded p q :=
  ((isBandedTotallyPositive_def p q T).mp hT).1

/-- A `(p, q)`-banded totally positive matrix is totally nonnegative. -/
theorem IsBandedTotallyPositive.isTotallyNonneg {d p q : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {T : Matrix (Fin d) (Fin d) R} (hT : IsBandedTotallyPositive p q T) :
    T.IsTotallyNonneg :=
  ((isBandedTotallyPositive_def p q T).mp hT).2.1

/-- Strictly positive minors of a `(p, q)`-banded totally positive matrix are precisely those
indexed by structurally admissible pairs `(rows, cols)`. -/
theorem IsBandedTotallyPositive.minor_pos_iff {d p q : ℕ} {R : Type*} [CommRing R]
    [PartialOrder R] {T : Matrix (Fin d) (Fin d) R} (hT : IsBandedTotallyPositive p q T)
    {r : ℕ} {rows cols : Fin r → Fin d} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    0 < (T.submatrix rows cols).det ↔
      IsStructurallyAdmissible p q (fun a ↦ (rows a).val) (fun a ↦ (cols a).val) :=
  ((isBandedTotallyPositive_def p q T).mp hT).2.2 hrows hcols

/-- Every finite `(p, q)`-banded totally positive square matrix has strictly positive
determinant. -/
theorem IsBandedTotallyPositive.det_pos {d p q : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    {T : Matrix (Fin d) (Fin d) R} (hT : IsBandedTotallyPositive p q T) :
    0 < T.det := by
  simpa [submatrix_id_id] using
    (hT.minor_pos_iff strictMono_id strictMono_id).mpr (isStructurallyAdmissible_diag p q _)

/-- Semi-infinite `(p, q)`-banded total positivity: `T : ℕ → ℕ → R` is `(p, q)`-banded, every
finite minor is nonnegative, and a finite minor is strictly positive if and only if it is
structurally admissible for `(p, q)`. -/
def IsInfBandedTotallyPositive {R : Type*} [CommRing R] [PartialOrder R]
    (p q : ℕ) (T : ℕ → ℕ → R) : Prop :=
  IsInfBanded p q T ∧
    (∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → ℕ⦄,
      StrictMono rows → StrictMono cols →
        0 ≤ (of (fun a b ↦ T (rows a) (cols b))).det) ∧
    (∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → ℕ⦄,
      StrictMono rows → StrictMono cols →
        (0 < (of (fun a b ↦ T (rows a) (cols b))).det ↔
          IsStructurallyAdmissible p q rows cols))

/-- Definitional characterization of `Matrix.IsInfBandedTotallyPositive`. -/
theorem isInfBandedTotallyPositive_def {R : Type*} [CommRing R] [PartialOrder R]
    (p q : ℕ) (T : ℕ → ℕ → R) :
    IsInfBandedTotallyPositive p q T ↔
      IsInfBanded p q T ∧
        (∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → ℕ⦄,
          StrictMono rows → StrictMono cols →
            0 ≤ (of (fun a b ↦ T (rows a) (cols b))).det) ∧
        (∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → ℕ⦄,
          StrictMono rows → StrictMono cols →
            (0 < (of (fun a b ↦ T (rows a) (cols b))).det ↔
              IsStructurallyAdmissible p q rows cols)) :=
  Iff.rfl

/-- Semi-infinite total nonnegativity: every finite leading principal section of `T : ℕ → ℕ → R`
is totally nonnegative. -/
def IsInfTotallyNonneg {R : Type*} [CommRing R] [PartialOrder R] (T : ℕ → ℕ → R) : Prop :=
  ∀ d : ℕ, (leadingPrincipal T d).IsTotallyNonneg

/-- Definitional characterization of `Matrix.IsInfTotallyNonneg`. -/
theorem isInfTotallyNonneg_def {R : Type*} [CommRing R] [PartialOrder R] (T : ℕ → ℕ → R) :
    IsInfTotallyNonneg T ↔ ∀ d : ℕ, (leadingPrincipal T d).IsTotallyNonneg :=
  Iff.rfl

/-- A square matrix `T : Matrix (Fin d) (Fin d) R` is *oscillatory* if it is totally nonnegative
and some positive integer power `T ^ k` (`1 ≤ k`) is totally positive. -/
def IsOscillatory {d : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (T : Matrix (Fin d) (Fin d) R) : Prop :=
  T.IsTotallyNonneg ∧ ∃ k : ℕ, 1 ≤ k ∧ (T ^ k).IsTotallyPositive

/-- Definitional characterization of `Matrix.IsOscillatory`. -/
theorem isOscillatory_def {d : ℕ} {R : Type*} [CommRing R] [PartialOrder R]
    (T : Matrix (Fin d) (Fin d) R) :
    IsOscillatory T ↔ T.IsTotallyNonneg ∧ ∃ k : ℕ, 1 ≤ k ∧ (T ^ k).IsTotallyPositive :=
  Iff.rfl

/-- Finite positive bidiagonal factorization (`PBF_{p,q}^{(d)}`): existence of unit lower and
upper bidiagonal factors `L_1 ⋯ L_p` and `U_q ⋯ U_1` and a diagonal matrix `D` such that
`T = L_1 ⋯ L_p D U_q ⋯ U_1` with strictly positive active subdiagonal, superdiagonal, and
diagonal entries. -/
def FinHasPBF {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) : Prop :=
  ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
    (∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → n < d → 0 < a i n) ∧
    (∀ j : Fin q, ∀ n : ℕ, 1 ≤ n → n < d → 0 < b j n) ∧
    (∀ n : ℕ, n < d → 0 < diag n) ∧
    T = finProd (fun i ↦ finUnitLowerBidiag d (a i)) *
        diagonal (fun k : Fin d ↦ diag k.val) *
        finRevProd (fun j ↦ finUnitUpperBidiag d (b j))

/-- Definitional characterization of `Matrix.FinHasPBF`. -/
theorem finHasPBF_def {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) :
    FinHasPBF p q T ↔
      ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
        (∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → n < d → 0 < a i n) ∧
        (∀ j : Fin q, ∀ n : ℕ, 1 ≤ n → n < d → 0 < b j n) ∧
        (∀ n : ℕ, n < d → 0 < diag n) ∧
        T = finProd (fun i ↦ finUnitLowerBidiag d (a i)) *
            diagonal (fun k : Fin d ↦ diag k.val) *
            finRevProd (fun j ↦ finUnitUpperBidiag d (b j)) :=
  Iff.rfl

/-- Concrete semi-infinite positive bidiagonal factorization parameter tuple
`L_1 ⋯ L_p D U_q ⋯ U_1` over a partially ordered scalar type with zero. -/
@[ext] structure InfPBFFactors (p q : ℕ) (R : Type*) [Zero R] [PartialOrder R] where
  /-- Lower bidiagonal subdiagonal entries `a_i(n)` for `i : Fin p`, `n ≥ 1`. -/
  lowerParam : Fin p → ℕ → R
  /-- Upper bidiagonal superdiagonal entries `b_j(n)` for `j : Fin q`, `n ≥ 1`. -/
  upperParam : Fin q → ℕ → R
  /-- Diagonal pivot entries `d_n > 0` for `n ∈ ℕ`. -/
  diagParam : ℕ → R
  /-- Strict positivity of every active lower subdiagonal parameter `a_i(n)` (`1 ≤ n`). -/
  lower_pos : ∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → 0 < lowerParam i n
  /-- Strict positivity of every active upper superdiagonal parameter `b_j(n)` (`1 ≤ n`). -/
  upper_pos : ∀ j : Fin q, ∀ n : ℕ, 1 ≤ n → 0 < upperParam j n
  /-- Strict positivity of every diagonal pivot `d_n`. -/
  diag_pos : ∀ n : ℕ, 0 < diagParam n

/-- Lower normalized triangular product `L = L_1 ⋯ L_p` of an `InfPBFFactors` tuple. -/
noncomputable def InfPBFFactors.lower {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) : ℕ → ℕ → R :=
  infProd fun i ↦ unitLowerBidiag (F.lowerParam i)

/-- Definitional characterization of `Matrix.InfPBFFactors.lower`. -/
theorem InfPBFFactors.lower_def {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    F.lower = infProd fun i ↦ unitLowerBidiag (F.lowerParam i) := by
  rfl

/-- Diagonal factor `D = infDiag F.diagParam` of an `InfPBFFactors` tuple. -/
def InfPBFFactors.diagMat {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) : ℕ → ℕ → R :=
  infDiag F.diagParam

/-- Definitional characterization of `Matrix.InfPBFFactors.diagMat`. -/
theorem InfPBFFactors.diagMat_def {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    F.diagMat = infDiag F.diagParam := by
  rfl

/-- Pointwise evaluation of `Matrix.InfPBFFactors.diagMat`. -/
theorem InfPBFFactors.diagMat_apply {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) (i j : ℕ) :
    F.diagMat i j = infDiag F.diagParam i j := by
  rfl

@[simp] theorem InfPBFFactors.diagMat_apply_eq {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) (i : ℕ) :
    F.diagMat i i = F.diagParam i := by
  rw [F.diagMat_def]
  exact infDiag_apply_eq F.diagParam i

@[simp] theorem InfPBFFactors.diagMat_apply_ne {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) {i j : ℕ} (h : i ≠ j) :
    F.diagMat i j = 0 := by
  rw [F.diagMat_def]
  exact infDiag_apply_ne F.diagParam h

/-- Upper normalized triangular product `U = U_q ⋯ U_1` of an `InfPBFFactors` tuple. -/
noncomputable def InfPBFFactors.upper {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) : ℕ → ℕ → R :=
  infRevProd fun j ↦ unitUpperBidiag (F.upperParam j)

/-- Definitional characterization of `Matrix.InfPBFFactors.upper`. -/
theorem InfPBFFactors.upper_def {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    F.upper = infRevProd fun j ↦ unitUpperBidiag (F.upperParam j) := by
  rfl

/-- Full semi-infinite matrix `L D U` assembled from an `InfPBFFactors` tuple. -/
noncomputable def InfPBFFactors.matrix {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) : ℕ → ℕ → R :=
  infMul F.lower (infMul F.diagMat F.upper)

/-- Definitional characterization of `Matrix.InfPBFFactors.matrix`. -/
theorem InfPBFFactors.matrix_def {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    F.matrix = infMul F.lower (infMul F.diagMat F.upper) := by
  rfl

/-- An `InfPBFFactors` tuple has *uniformly bounded positive entries* if all active lower, upper,
and diagonal parameters lie in a compact positive interval `Set.Icc α A` with `0 < α ≤ A`. -/
def InfPBFFactors.IsUniformlyBounded {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) : Prop :=
  ∃ α A : R, 0 < α ∧ α ≤ A ∧
    (∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → F.lowerParam i n ∈ Set.Icc α A) ∧
    (∀ j : Fin q, ∀ n : ℕ, 1 ≤ n → F.upperParam j n ∈ Set.Icc α A) ∧
    (∀ n : ℕ, F.diagParam n ∈ Set.Icc α A)

/-- Definitional characterization of `Matrix.InfPBFFactors.IsUniformlyBounded`. -/
theorem InfPBFFactors.isUniformlyBounded_def {p q : ℕ} {R : Type*} [Zero R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    F.IsUniformlyBounded ↔
      ∃ α A : R, 0 < α ∧ α ≤ A ∧
        (∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → F.lowerParam i n ∈ Set.Icc α A) ∧
        (∀ j : Fin q, ∀ n : ℕ, 1 ≤ n → F.upperParam j n ∈ Set.Icc α A) ∧
        (∀ n : ℕ, F.diagParam n ∈ Set.Icc α A) :=
  Iff.rfl

/-- Semi-infinite positive bidiagonal factorization (`PBF`): `T = F.matrix` for some
`F : InfPBFFactors p q R`. -/
def InfHasPBF {R : Type*} [Semiring R] [PartialOrder R] (p q : ℕ) (T : ℕ → ℕ → R) : Prop :=
  ∃ F : InfPBFFactors p q R, T = F.matrix

/-- Definitional characterization of `Matrix.InfHasPBF`. -/
theorem infHasPBF_def {R : Type*} [Semiring R] [PartialOrder R] (p q : ℕ) (T : ℕ → ℕ → R) :
    InfHasPBF p q T ↔ ∃ F : InfPBFFactors p q R, T = F.matrix :=
  Iff.rfl

/-- Finite Metelmann zero/positivity pattern for `p` bidiagonal factors of size `d`:
`a i n = 0` for `1 ≤ n ≤ p - (i + 1)` and `0 < a i n` for `p - (i + 1) < n < d`. -/
def IsMetelmannLowerParams (d p : ℕ) {R : Type*} [Zero R] [PartialOrder R]
    (a : Fin p → ℕ → R) : Prop :=
  ∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → n < d →
    (n ≤ p - (i.val + 1) → a i n = 0) ∧ (p - (i.val + 1) < n → 0 < a i n)

/-- Definitional characterization of `Matrix.IsMetelmannLowerParams`. -/
theorem isMetelmannLowerParams_def (d p : ℕ) {R : Type*} [Zero R] [PartialOrder R]
    (a : Fin p → ℕ → R) :
    IsMetelmannLowerParams d p a ↔
      ∀ i : Fin p, ∀ n : ℕ, 1 ≤ n → n < d →
        (n ≤ p - (i.val + 1) → a i n = 0) ∧ (p - (i.val + 1) < n → 0 < a i n) :=
  Iff.rfl

/-- Every parameter family vacuously satisfies `Matrix.IsMetelmannLowerParams 0 p`. -/
@[simp] theorem isMetelmannLowerParams_zero (p : ℕ) {R : Type*} [Zero R] [PartialOrder R]
    (a : Fin p → ℕ → R) :
    IsMetelmannLowerParams 0 p a := fun _ _ _ hn ↦ absurd hn (Nat.not_lt_zero _)

/-- Semi-infinite Metelmann zero/positivity pattern: `a i n = 0` for `1 ≤ n ≤ p - (i + 1)` and
`0 < a i n` for `p - (i + 1) < n`. -/
def IsInfMetelmannLowerParams (p : ℕ) {R : Type*} [Zero R] [PartialOrder R]
    (a : Fin p → ℕ → R) : Prop :=
  ∀ i : Fin p, ∀ n : ℕ, 1 ≤ n →
    (n ≤ p - (i.val + 1) → a i n = 0) ∧ (p - (i.val + 1) < n → 0 < a i n)

/-- Definitional characterization of `Matrix.IsInfMetelmannLowerParams`. -/
theorem isInfMetelmannLowerParams_def (p : ℕ) {R : Type*} [Zero R] [PartialOrder R]
    (a : Fin p → ℕ → R) :
    IsInfMetelmannLowerParams p a ↔
      ∀ i : Fin p, ∀ n : ℕ, 1 ≤ n →
        (n ≤ p - (i.val + 1) → a i n = 0) ∧ (p - (i.val + 1) < n → 0 < a i n) :=
  Iff.rfl

/-- Finite Metelmann factorization `T = L̂_1 ⋯ L̂_p D Û_q ⋯ Û_1` with Metelmann lower and upper
bidiagonal zero/positivity patterns and strictly positive diagonal pivots. -/
def FinIsMetelmannFactorization {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) : Prop :=
  ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
    IsMetelmannLowerParams d p a ∧ IsMetelmannLowerParams d q b ∧
    (∀ n : ℕ, n < d → 0 < diag n) ∧
    T = finProd (fun i ↦ finUnitLowerBidiag d (a i)) *
        diagonal (fun k : Fin d ↦ diag k.val) *
        finRevProd (fun j ↦ finUnitUpperBidiag d (b j))

/-- Definitional characterization of `Matrix.FinIsMetelmannFactorization`. -/
theorem finIsMetelmannFactorization_def {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : Matrix (Fin d) (Fin d) R) :
    FinIsMetelmannFactorization p q T ↔
      ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
        IsMetelmannLowerParams d p a ∧ IsMetelmannLowerParams d q b ∧
        (∀ n : ℕ, n < d → 0 < diag n) ∧
        T = finProd (fun i ↦ finUnitLowerBidiag d (a i)) *
            diagonal (fun k : Fin d ↦ diag k.val) *
            finRevProd (fun j ↦ finUnitUpperBidiag d (b j)) :=
  Iff.rfl

/-- Semi-infinite Metelmann factorization `T = L̂_1 ⋯ L̂_p D Û_q ⋯ Û_1` with semi-infinite
Metelmann lower and upper bidiagonal zero/positivity patterns and positive diagonal pivots. -/
def IsInfMetelmannFactorization {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : ℕ → ℕ → R) : Prop :=
  ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
    IsInfMetelmannLowerParams p a ∧ IsInfMetelmannLowerParams q b ∧
    (∀ n : ℕ, 0 < diag n) ∧
    T = infMul (infProd fun i ↦ unitLowerBidiag (a i))
          (infMul (infDiag diag) (infRevProd fun j ↦ unitUpperBidiag (b j)))

/-- Definitional characterization of `Matrix.IsInfMetelmannFactorization`. -/
theorem isInfMetelmannFactorization_def {R : Type*} [Semiring R] [PartialOrder R]
    (p q : ℕ) (T : ℕ → ℕ → R) :
    IsInfMetelmannFactorization p q T ↔
      ∃ (a : Fin p → ℕ → R) (b : Fin q → ℕ → R) (diag : ℕ → R),
        IsInfMetelmannLowerParams p a ∧ IsInfMetelmannLowerParams q b ∧
        (∀ n : ℕ, 0 < diag n) ∧
        T = infMul (infProd fun i ↦ unitLowerBidiag (a i))
              (infMul (infDiag diag) (infRevProd fun j ↦ unitUpperBidiag (b j))) :=
  Iff.rfl

end Predicates

/-! ### 2. Structural and Gauss–Borel bridges -/

section Bridges

/-- The lower factor `F.lower` of an `InfPBFFactors` tuple is unit lower triangular. -/
theorem InfPBFFactors.lower_isInfUnitLowerTriangular {p q : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] (F : InfPBFFactors p q R) :
    IsInfUnitLowerTriangular F.lower := by
  rw [F.lower_def]
  exact infProd_isInfUnitLowerTriangular fun i ↦
    unitLowerBidiag_isInfUnitLowerTriangular (F.lowerParam i)

@[simp] theorem InfPBFFactors.lower_diag {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) (i : ℕ) :
    F.lower i i = 1 :=
  F.lower_isInfUnitLowerTriangular.2 i

@[simp] theorem InfPBFFactors.lower_apply_of_lt {p q : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] (F : InfPBFFactors p q R) {i j : ℕ} (hij : i < j) :
    F.lower i j = 0 :=
  F.lower_isInfUnitLowerTriangular.1 i j hij

/-- The upper factor `F.upper` of an `InfPBFFactors` tuple is unit upper triangular. -/
theorem InfPBFFactors.upper_isInfUnitUpperTriangular {p q : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] (F : InfPBFFactors p q R) :
    IsInfUnitUpperTriangular F.upper := by
  rw [F.upper_def]
  exact infRevProd_isInfUnitUpperTriangular fun j ↦
    unitUpperBidiag_isInfUnitUpperTriangular (F.upperParam j)

@[simp] theorem InfPBFFactors.upper_diag {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) (i : ℕ) :
    F.upper i i = 1 :=
  F.upper_isInfUnitUpperTriangular.2 i

@[simp] theorem InfPBFFactors.upper_apply_of_gt {p q : ℕ} {R : Type*} [Semiring R]
    [PartialOrder R] (F : InfPBFFactors p q R) {i j : ℕ} (hji : j < i) :
    F.upper i j = 0 :=
  F.upper_isInfUnitUpperTriangular.1 i j hji

/-- The lower factor `F.lower` of an `InfPBFFactors p q R` tuple is `(p, 0)`-banded. -/
theorem InfPBFFactors.lower_isInfBanded {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    IsInfBanded p 0 F.lower := by
  rw [F.lower_def]
  simpa using infProd_isInfBanded fun i ↦ unitLowerBidiag_isInfBanded (F.lowerParam i)

/-- The upper factor `F.upper` of an `InfPBFFactors p q R` tuple is `(0, q)`-banded. -/
theorem InfPBFFactors.upper_isInfBanded {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    IsInfBanded 0 q F.upper := by
  rw [F.upper_def]
  simpa using infRevProd_isInfBanded fun j ↦ unitUpperBidiag_isInfBanded (F.upperParam j)

/-- The assembled matrix `F.matrix` of an `InfPBFFactors p q R` tuple is `(p, q)`-banded. -/
theorem InfPBFFactors.matrix_isInfBanded {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    IsInfBanded p q F.matrix := by
  have hd : IsInfBanded 0 0 F.diagMat := by
    rw [F.diagMat_def]
    exact isInfBanded_infDiag F.diagParam
  rw [F.matrix_def]
  simpa using isInfBanded_infMul F.lower_isInfBanded (isInfBanded_infMul hd F.upper_isInfBanded)

/-- The `d × d` leading principal submatrix of `F.matrix` equals the corresponding finite
bidiagonal product `L_1 ⋯ L_p D U_q ⋯ U_1`. -/
theorem InfPBFFactors.leadingPrincipal_matrix {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) (d : ℕ) :
    leadingPrincipal F.matrix d =
      finProd (fun i ↦ finUnitLowerBidiag d (F.lowerParam i)) *
        diagonal (fun k : Fin d ↦ F.diagParam k.val) *
        finRevProd (fun j ↦ finUnitUpperBidiag d (F.upperParam j)) := by
  have hL : (fun i ↦ leadingPrincipal (unitLowerBidiag (F.lowerParam i)) d) =
      fun i ↦ finUnitLowerBidiag d (F.lowerParam i) :=
    funext fun i ↦ (finUnitLowerBidiag_def d (F.lowerParam i)).symm
  have hU : (fun j ↦ leadingPrincipal (unitUpperBidiag (F.upperParam j)) d) =
      fun j ↦ finUnitUpperBidiag d (F.upperParam j) :=
    funext fun j ↦ (finUnitUpperBidiag_def d (F.upperParam j)).symm
  rw [F.matrix_def, leadingPrincipal_infMul_of_lower F.lower_isInfUnitLowerTriangular.1,
    leadingPrincipal_infMul_of_upper _ F.upper_isInfUnitUpperTriangular.1,
    F.lower_def, F.diagMat_def, F.upper_def,
    leadingPrincipal_infProd_of_lower (fun i ↦ unitLowerBidiag_isInfLowerTriangular _) d,
    leadingPrincipal_infDiag,
    leadingPrincipal_infRevProd_of_upper (fun j ↦ unitUpperBidiag_isInfUpperTriangular _) d,
    hL, hU, ← Matrix.mul_assoc]

/-- Every `InfPBFFactors` tuple induces a semi-infinite normalized LDU decomposition
`F.matrix = F.lower (F.diagMat F.upper)`. -/
theorem InfPBFFactors.isInfNormalizedLDU {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (F : InfPBFFactors p q R) :
    IsInfNormalizedLDU F.lower F.diagMat F.upper F.matrix :=
  (isInfNormalizedLDU_def _ _ _ _).mpr
    ⟨F.lower_isInfUnitLowerTriangular, ⟨F.diagParam, F.diag_pos, F.diagMat_def⟩,
      F.upper_isInfUnitUpperTriangular, F.matrix_def⟩

/-- Every finite leading principal section of a semi-infinite PBF matrix admits a finite PBF of
the same bandwidth `(p, q)`. -/
theorem InfHasPBF.finHasPBF {p q : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    {T : ℕ → ℕ → R} (hT : InfHasPBF p q T) (d : ℕ) :
    FinHasPBF p q (leadingPrincipal T d) := by
  rw [infHasPBF_def] at hT
  rcases hT with ⟨F, rfl⟩
  rw [finHasPBF_def]
  exact ⟨F.lowerParam, F.upperParam, F.diagParam,
    fun i n hn _ ↦ F.lower_pos i n hn,
    fun j n hn _ ↦ F.upper_pos j n hn,
    fun n _ ↦ F.diag_pos n,
    F.leadingPrincipal_matrix d⟩

private lemma exists_leadingPrincipal_submatrix_eq {R : Type*} (T : ℕ → ℕ → R)
    {r : ℕ} {rows cols : Fin r → ℕ} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ∃ (d : ℕ) (rows' cols' : Fin r → Fin d),
      StrictMono rows' ∧ StrictMono cols' ∧
      (∀ a, (rows' a).val = rows a) ∧ (∀ a, (cols' a).val = cols a) ∧
      of (fun a b ↦ T (rows a) (cols b)) = (leadingPrincipal T d).submatrix rows' cols' := by
  cases r with
  | zero =>
      refine ⟨0, Fin.elim0, Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0,
        fun a ↦ a.elim0, fun a ↦ a.elim0, ?_⟩
      ext a _
      exact a.elim0
  | succ r' =>
      let d := max (rows ⟨r', Nat.lt_succ_self r'⟩) (cols ⟨r', Nat.lt_succ_self r'⟩) + 1
      let rows' : Fin (r' + 1) → Fin d := fun a ↦
        ⟨rows a, Nat.lt_succ_of_le (le_trans (hrows.monotone (Fin.le_last a))
          (le_max_left _ _))⟩
      let cols' : Fin (r' + 1) → Fin d := fun a ↦
        ⟨cols a, Nat.lt_succ_of_le (le_trans (hcols.monotone (Fin.le_last a))
          (le_max_right _ _))⟩
      refine ⟨d, rows', cols', fun _ _ h ↦ hrows h, fun _ _ h ↦ hcols h,
        fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
      ext a b
      simp [rows', cols', leadingPrincipal_apply]

/-- A semi-infinite matrix `T : ℕ → ℕ → R` is `(p, q)`-banded totally positive if and only if
every `d × d` leading principal section `leadingPrincipal T d` is `(p, q)`-banded totally
positive. -/
theorem isInfBandedTotallyPositive_iff_forall_leadingPrincipal {R : Type*} [CommRing R]
    [PartialOrder R] (p q : ℕ) (T : ℕ → ℕ → R) :
    IsInfBandedTotallyPositive p q T ↔
      ∀ d : ℕ, IsBandedTotallyPositive p q (leadingPrincipal T d) := by
  rw [isInfBandedTotallyPositive_def]
  constructor
  · intro ⟨hband, htn, hpos⟩ d
    rw [isBandedTotallyPositive_def]
    refine ⟨fun i j hij ↦ hband i.val j.val (by omega), ?_, ?_⟩
    · intro r rows cols hrows hcols
      have hmat : (leadingPrincipal T d).submatrix rows cols =
          of (fun a b ↦ T (rows a).val (cols b).val) := by
        ext a b
        simp [leadingPrincipal_apply]
      rw [hmat]
      exact htn (fun _ _ h ↦ hrows h) (fun _ _ h ↦ hcols h)
    · intro r rows cols hrows hcols
      have hmat : (leadingPrincipal T d).submatrix rows cols =
          of (fun a b ↦ T (rows a).val (cols b).val) := by
        ext a b
        simp [leadingPrincipal_apply]
      rw [hmat]
      exact hpos (fun _ _ h ↦ hrows h) (fun _ _ h ↦ hcols h)
  · intro hd
    have hd' := fun d ↦ (isBandedTotallyPositive_def p q (leadingPrincipal T d)).mp (hd d)
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      let d := max i j + 1
      have h := (isBanded_def _ p q).mp (hd' d).1
        ⟨i, by omega⟩ ⟨j, by omega⟩ (by dsimp; omega)
      simpa [leadingPrincipal_apply] using h
    · intro r rows cols hrows hcols
      rcases exists_leadingPrincipal_submatrix_eq T hrows hcols with
        ⟨d, rows', cols', hr', hc', _, _, hmat⟩
      rw [hmat]
      exact (hd' d).2.1 hr' hc'
    · intro r rows cols hrows hcols
      rcases exists_leadingPrincipal_submatrix_eq T hrows hcols with
        ⟨d, rows', cols', hr', hc', hrEq, hcEq, hmat⟩
      rw [hmat, (hd' d).2.2 hr' hc']
      simp [isStructurallyAdmissible_def, hrEq, hcEq]

/-- Every semi-infinite `(p, q)`-banded totally positive matrix is semi-infinite totally
nonnegative. -/
theorem IsInfBandedTotallyPositive.isInfTotallyNonneg {R : Type*} [CommRing R] [PartialOrder R]
    {p q : ℕ} {T : ℕ → ℕ → R} (hT : IsInfBandedTotallyPositive p q T) :
    IsInfTotallyNonneg T :=
  (isInfTotallyNonneg_def T).mpr fun d ↦
    ((isInfBandedTotallyPositive_iff_forall_leadingPrincipal p q T).mp hT d).isTotallyNonneg

/-- A semi-infinite matrix `T : ℕ → ℕ → R` is semi-infinite totally nonnegative if and only if
every finite minor of `T` has nonnegative determinant. -/
theorem isInfTotallyNonneg_iff_forall_minor_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    (T : ℕ → ℕ → R) :
    IsInfTotallyNonneg T ↔
      ∀ ⦃r : ℕ⦄ ⦃rows cols : Fin r → ℕ⦄, StrictMono rows → StrictMono cols →
        0 ≤ (of fun a b ↦ T (rows a) (cols b)).det := by
  constructor
  · intro hTN r rows cols hrows hcols
    rcases exists_leadingPrincipal_submatrix_eq T hrows hcols with
      ⟨d, rows', cols', hr', hc', _, _, hmat⟩
    rw [hmat]
    exact (isInfTotallyNonneg_def T).mp hTN d hr' hc'
  · intro h
    rw [isInfTotallyNonneg_def]
    intro d r rows cols hrows hcols
    have hmat : (leadingPrincipal T d).submatrix rows cols =
        of (fun a b ↦ T (rows a).val (cols b).val) := by
      ext a b
      simp [leadingPrincipal_apply]
    rw [hmat]
    exact h (fun _ _ h' ↦ hrows h') (fun _ _ h' ↦ hcols h')

/-- Every semi-infinite `(p, q)`-banded totally positive matrix over an ordered field satisfies
`Matrix.HasGaussBorel`. -/
theorem hasGaussBorel_of_isInfBandedTotallyPositive {K : Type*} [Field K] [PartialOrder K]
    {p q : ℕ} {T : ℕ → ℕ → K} (hT : IsInfBandedTotallyPositive p q T) :
    HasGaussBorel T := by
  intro d
  have hpos : 0 < (leadingPrincipal T d).det := by
    have hsub := ((isInfBandedTotallyPositive_def p q T).mp hT).2.2
      (rows := fun a : Fin d ↦ a.val) (cols := fun a : Fin d ↦ a.val)
      (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    have hmat : leadingPrincipal T d = of (fun a b : Fin d ↦ T a.val b.val) := by
      ext a b
      simp [leadingPrincipal_apply]
    rw [hmat]
    exact hsub.mpr (isStructurallyAdmissible_diag p q _)
  exact hpos.ne'

private lemma leadingPrincipal_det_of_infLDU {R : Type*} [CommRing R] {L U T : ℕ → ℕ → R}
    {d : ℕ → R} (hL : IsInfUnitLowerTriangular L) (hU : IsInfUnitUpperTriangular U)
    (hT : T = infMul L (infMul (infDiag d) U)) (N : ℕ) :
    (leadingPrincipal T N).det = ∏ k : Fin N, d k.val := by
  rw [hT, leadingPrincipal_infMul_of_lower hL.1 _ N, leadingPrincipal_infMul_of_upper _ hU.1 N,
    leadingPrincipal_infDiag, det_mul, det_mul,
    det_of_isLowerTriangular (leadingPrincipal L N) (fun i j hij ↦ hL.1 i.val j.val hij),
    det_of_isUpperTriangular (M := leadingPrincipal U N) (fun i j hji ↦ hU.1 i.val j.val hji),
    det_diagonal]
  simp [hL.2, hU.2]

/-- For every semi-infinite `(p, q)`-banded totally positive matrix `T` over a linearly ordered
field `K`, the canonical Gauss–Borel factors `(normFactorL T, normFactorD T, normFactorU T)`
form a semi-infinite normalized LDU decomposition with strictly positive diagonal pivots. -/
theorem isInfNormalizedLDU_normFactor_of_isInfBandedTotallyPositive {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {p q : ℕ} {T : ℕ → ℕ → K}
    (hT : IsInfBandedTotallyPositive p q T) :
    IsInfNormalizedLDU (normFactorL T) (normFactorD T) (normFactorU T) T := by
  have hGB : HasGaussBorel T := hasGaussBorel_of_isInfBandedTotallyPositive hT
  obtain ⟨hL, _, hU, hfac⟩ := normFactorTriple_spec hGB
  have hdetPos : ∀ N : ℕ, 0 < (leadingPrincipal T N).det := fun N ↦ by
    have hsub := ((isInfBandedTotallyPositive_def p q T).mp hT).2.2
      (rows := fun a : Fin N ↦ a.val) (cols := fun a : Fin N ↦ a.val)
      (fun _ _ h ↦ h) (fun _ _ h ↦ h)
    have hmat : leadingPrincipal T N = of (fun a b : Fin N ↦ T a.val b.val) := by
      ext a b
      simp [leadingPrincipal_apply]
    rw [hmat]
    exact hsub.mpr (isStructurallyAdmissible_diag p q _)
  have hdpos : ∀ n : ℕ, 0 < (normFactorTriple T).2.1 n := fun n ↦ by
    have h1 : 0 < ∏ k : Fin (n + 1), (normFactorTriple T).2.1 k.val := by
      rw [← leadingPrincipal_det_of_infLDU hL hU hfac (n + 1)]
      exact hdetPos (n + 1)
    have h0 : 0 < ∏ k : Fin n, (normFactorTriple T).2.1 k.val := by
      rw [← leadingPrincipal_det_of_infLDU hL hU hfac n]
      exact hdetPos n
    have hsplit : ∏ k : Fin (n + 1), (normFactorTriple T).2.1 k.val =
        (∏ k : Fin n, (normFactorTriple T).2.1 k.val) * (normFactorTriple T).2.1 n := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rw [hsplit] at h1
    exact pos_of_mul_pos_right h1 h0.le
  rw [isInfNormalizedLDU_def, normFactorL_def, normFactorD_def, normFactorU_def]
  exact ⟨hL, ⟨(normFactorTriple T).2.1, hdpos, rfl⟩, hU, hfac⟩

end Bridges

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- Non-vacuity witness: over any linearly strictly ordered commutative ring `R`, the matrix
`[[1, 1], [1, 2]]` admits a finite `(1, 1)`-PBF and is `(1, 1)`-banded totally positive. -/
theorem exists_finHasPBF_and_isBandedTotallyPositive_finTwo {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ T : Matrix (Fin 2) (Fin 2) R, FinHasPBF 1 1 T ∧ IsBandedTotallyPositive 1 1 T := by
  let T : Matrix (Fin 2) (Fin 2) R :=
    of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (1 + 1 : R) else 1
  refine ⟨T, ?_, ?_⟩
  · rw [finHasPBF_def]
    refine ⟨fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ 1, fun _ _ _ _ ↦ zero_lt_one,
      fun _ _ _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Matrix.diagonal]
  · rw [isBandedTotallyPositive_def]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij, ?_, ?_⟩
    · intro r rows cols hrows hcols
      have hr : r ≤ 2 := by
        simpa using Fintype.card_le_of_injective rows hrows.injective
      interval_cases r
      · simp [Matrix.det_fin_zero]
      · rw [Matrix.det_fin_one]
        rcases fin_two_eq_zero_or_one (rows 0) with hr0 | hr0 <;>
          rcases fin_two_eq_zero_or_one (cols 0) with hc0 | hc0 <;>
          simp [Matrix.submatrix_apply, T, hr0, hc0, zero_le_one,
            add_nonneg zero_le_one zero_le_one]
      · have hrow0 : rows 0 = 0 := by have := hrows (by decide : (0 : Fin 2) < 1); omega
        have hrow1 : rows 1 = 1 := by have := hrows (by decide : (0 : Fin 2) < 1); omega
        have hcol0 : cols 0 = 0 := by have := hcols (by decide : (0 : Fin 2) < 1); omega
        have hcol1 : cols 1 = 1 := by have := hcols (by decide : (0 : Fin 2) < 1); omega
        have hdet : (T.submatrix rows cols).det = 1 := by
          rw [Matrix.det_fin_two]
          simp [Matrix.submatrix_apply, T, hrow0, hrow1, hcol0, hcol1]
        rw [hdet]
        exact zero_le_one
    · intro r rows cols hrows hcols
      have hr : r ≤ 2 := by
        simpa using Fintype.card_le_of_injective rows hrows.injective
      interval_cases r
      · rw [isStructurallyAdmissible_def]
        constructor
        · intro _ a
          exact a.elim0
        · intro _
          simp [Matrix.det_fin_zero, zero_lt_one]
      · rw [isStructurallyAdmissible_def]
        constructor
        · intro _ a
          fin_cases a
          have := (rows 0).isLt
          have := (cols 0).isLt
          omega
        · intro _
          rw [Matrix.det_fin_one]
          rcases fin_two_eq_zero_or_one (rows 0) with hr0 | hr0 <;>
            rcases fin_two_eq_zero_or_one (cols 0) with hc0 | hc0 <;>
            simp [Matrix.submatrix_apply, T, hr0, hc0, zero_lt_one,
              add_pos zero_lt_one zero_lt_one]
      · rw [isStructurallyAdmissible_def]
        have hrow0 : rows 0 = 0 := by have := hrows (by decide : (0 : Fin 2) < 1); omega
        have hrow1 : rows 1 = 1 := by have := hrows (by decide : (0 : Fin 2) < 1); omega
        have hcol0 : cols 0 = 0 := by have := hcols (by decide : (0 : Fin 2) < 1); omega
        have hcol1 : cols 1 = 1 := by have := hcols (by decide : (0 : Fin 2) < 1); omega
        constructor
        · intro _ a
          fin_cases a <;> simp [hrow0, hrow1, hcol0, hcol1]
        · intro _
          have hdet : (T.submatrix rows cols).det = 1 := by
            rw [Matrix.det_fin_two]
            simp [Matrix.submatrix_apply, T, hrow0, hrow1, hcol0, hcol1]
          rw [hdet]
          exact zero_lt_one

/-- Non-vacuity witness: over any strictly ordered semiring `R`, the constant `1`-parameter
`InfPBFFactors 1 1 R` tuple is uniformly bounded, realizes `InfHasPBF 1 1`, and has strictly
positive `(1, 0)` and `(0, 1)` entries. -/
theorem exists_infHasPBF_uniformlyBounded_const {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    ∃ F : InfPBFFactors 1 1 R,
      F.IsUniformlyBounded ∧ InfHasPBF 1 1 F.matrix ∧ 0 < F.matrix 1 0 ∧ 0 < F.matrix 0 1 := by
  let F : InfPBFFactors 1 1 R :=
    { lowerParam := fun _ _ ↦ 1
      upperParam := fun _ _ ↦ 1
      diagParam := fun _ ↦ 1
      lower_pos := fun _ _ _ ↦ zero_lt_one
      upper_pos := fun _ _ _ ↦ zero_lt_one
      diag_pos := fun _ ↦ zero_lt_one }
  refine ⟨F, (F.isUniformlyBounded_def).mpr ⟨1, 1, zero_lt_one, le_rfl,
    fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, ⟨F, rfl⟩, ?_, ?_⟩
  · have h10 : F.matrix 1 0 = 1 := by
      rw [F.matrix_def, infMul_eq_sum_of_lower F.lower_isInfUnitLowerTriangular.1]
      simp [F, F.lower_def, F.diagMat_def, F.upper_def, sum_range_succ]
    rw [h10]
    exact zero_lt_one
  · have h01 : F.matrix 0 1 = 1 := by
      rw [F.matrix_def, infMul_eq_sum_of_lower F.lower_isInfUnitLowerTriangular.1]
      simp [F, F.lower_def, F.diagMat_def, F.upper_def]
    rw [h01]
    exact zero_lt_one

/-- Sharpness witness: over any ordered commutative ring `R`, `1 : Matrix (Fin 2) (Fin 2) R` is
totally nonnegative and `(0, 0)`-banded, yet fails `IsBandedTotallyPositive 1 1` because its
structurally admissible `(0, 1)`-entry vanishes. -/
theorem not_isBandedTotallyPositive_one_finTwo {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] :
    (1 : Matrix (Fin 2) (Fin 2) R).IsTotallyNonneg ∧
      (1 : Matrix (Fin 2) (Fin 2) R).IsBanded 0 0 ∧
      ¬ IsBandedTotallyPositive 1 1 (1 : Matrix (Fin 2) (Fin 2) R) := by
  refine ⟨IsTotallyNonneg.one, IsBanded.one 2 0 0, fun hBTP ↦ ?_⟩
  let rows : Fin 1 → Fin 2 := fun _ ↦ 0
  let cols : Fin 1 → Fin 2 := fun _ ↦ 1
  have hrows : StrictMono rows := fun a b hab ↦ absurd hab (by omega)
  have hcols : StrictMono cols := fun a b hab ↦ absurd hab (by omega)
  have hadm : IsStructurallyAdmissible 1 1 (fun a ↦ (rows a).val) (fun a ↦ (cols a).val) :=
    (isStructurallyAdmissible_def 1 1 _ _).mpr fun _ ↦ by simp [rows, cols]
  have hpos := (hBTP.minor_pos_iff hrows hcols).mpr hadm
  rw [Matrix.det_fin_one] at hpos
  simp [Matrix.submatrix_apply, rows, cols] at hpos

end Witnesses

end Matrix
