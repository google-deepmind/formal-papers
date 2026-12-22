module

public import PaperLib.LinearAlgebra.Matrix.GaussBorel
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Bidiagonal Factorizations, Iterated Products, and Normalized LDU Decompositions

Algebraic infrastructure for explicit unit and general bidiagonal matrices, finite and semi-infinite
iterated matrix products, normalized LDU factorizations, canonical Gauss–Borel factor triples, and
alternating-sign triangular inverses over universe-polymorphic scalar rings and fields:

1. **Bidiagonal constructors and finite leading sections**: `Matrix.unitLowerBidiag`,
   `Matrix.unitUpperBidiag`, `Matrix.upperBidiagSeq`, `Matrix.upperLinearBidiag`,
   `Matrix.finUnitLowerBidiag`, and `Matrix.finUnitUpperBidiag`, with diagonal, subdiagonal,
   superdiagonal, and off-band APIs.
2. **Triangularity, boundedness, and bandedness API**: triangularity, row/column boundedness,
   and `(p, q)`-bandedness for bidiagonal constructors, finite leading sections, identity/diagonal
   matrices, and semi-infinite products (`Matrix.isInfBanded_infMul`).
3. **Iterated finite and semi-infinite matrix products**: `Matrix.infProd`, `Matrix.infRevProd`,
   `Matrix.finProd`, and `Matrix.finRevProd`, their unitriangularity, bandedness, leading
   principal section compatibility, and boundary entry evaluations on bidiagonal products.
4. **Normalized LDU and canonical Gauss–Borel factor triples**: `Matrix.IsFinNormalizedLDU`,
   `Matrix.IsInfNormalizedLDU`, `Matrix.normFactorTriple`, `Matrix.normFactorL`,
   `Matrix.normFactorD`, `Matrix.normFactorU`, and uniqueness of normalized LDU decompositions
   via `Matrix.HasGaussBorel`.
5. **Alternating-sign infinite diagonal and signed triangular inverse**: `Matrix.altSignInf`
   (together with its leading principal matrix) and `Matrix.signedInv`.
6. **Non-vacuity witnesses**: explicit non-diagonal finite `2 × 2` and semi-infinite constant
   normalized LDU factorizations.

## Main declarations

* `Matrix.unitLowerBidiag`, `Matrix.unitUpperBidiag`, `Matrix.upperBidiagSeq`,
  `Matrix.upperLinearBidiag`, `Matrix.finUnitLowerBidiag`, `Matrix.finUnitUpperBidiag`
* `Matrix.isInfBanded_isInfRowBounded`, `Matrix.isInfBanded_isInfColBounded`,
  `Matrix.isInfBanded_mono`, `Matrix.isInfBanded_infDiag`, `Matrix.isInfBanded_infOne`,
  `Matrix.isInfBanded_infMul`
* `Matrix.infProd`, `Matrix.infRevProd`, `Matrix.finProd`, `Matrix.finRevProd`,
  `Matrix.leadingPrincipal_infOne`, `Matrix.leadingPrincipal_infDiag`,
  `Matrix.leadingPrincipal_infProd_of_lower`, `Matrix.leadingPrincipal_infRevProd_of_upper`,
  `Matrix.infRevProd_apply_zero_of_lt`, `Matrix.infRevProd_apply_zero_diag`,
  `Matrix.infProd_apply_zero_of_gt`, `Matrix.infProd_apply_diag_zero`
* `Matrix.IsFinNormalizedLDU`, `Matrix.IsInfNormalizedLDU`, `Matrix.normFactorTriple`,
  `Matrix.normFactorL`, `Matrix.normFactorD`, `Matrix.normFactorU`, `Matrix.normFactorTriple_spec`,
  `Matrix.normFactorTriple_eq_of_hasGaussBorel`, `Matrix.hasGaussBorel_of_isInfNormalizedLDU`,
  `Matrix.normFactor_eq_of_isInfNormalizedLDU`, `Matrix.isInfNormalizedLDU_unique`
* `Matrix.altSignInf`, `Matrix.leadingPrincipal_altSignInf`, `Matrix.signedInv`
* `Matrix.exists_isFinNormalizedLDU_finTwo`, `Matrix.exists_isInfNormalizedLDU_const`

## References

* Amílcar Branquinho, Ana Foulquié-Moreno, Manuel Mañas, *Spectral theory for Markov chains with
  transition matrix admitting a stochastic bidiagonal factorization*, arXiv:2601.10890 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-! ### 1. Bidiagonal constructors and finite leading sections -/

section Constructors

variable {R : Type*}

/-- Unit lower bidiagonal semi-infinite matrix with `1`s on the main diagonal and `a (j + 1)` at
`(j + 1, j)`. -/
def unitLowerBidiag [Zero R] [One R] (a : ℕ → R) : ℕ → ℕ → R :=
  fun i j ↦ if i = j then 1 else if i = j + 1 then a (j + 1) else 0

/-- Definitional characterization of `Matrix.unitLowerBidiag`. -/
theorem unitLowerBidiag_def [Zero R] [One R] (a : ℕ → R) :
    unitLowerBidiag a = fun i j ↦ if i = j then 1 else if i = j + 1 then a (j + 1) else 0 := by
  rfl

/-- Pointwise evaluation of `Matrix.unitLowerBidiag`. -/
theorem unitLowerBidiag_apply [Zero R] [One R] (a : ℕ → R) (i j : ℕ) :
    unitLowerBidiag a i j = if i = j then 1 else if i = j + 1 then a (j + 1) else 0 := by rfl

@[simp] theorem unitLowerBidiag_diag [Zero R] [One R] (a : ℕ → R) (i : ℕ) :
    unitLowerBidiag a i i = 1 := by
  simp [unitLowerBidiag_def]

@[simp] theorem unitLowerBidiag_subdiag [Zero R] [One R] (a : ℕ → R) (j : ℕ) :
    unitLowerBidiag a (j + 1) j = a (j + 1) := by
  simp [unitLowerBidiag_def]

@[simp] theorem unitLowerBidiag_apply_ne [Zero R] [One R] (a : ℕ → R) {i j : ℕ}
    (h1 : i ≠ j) (h2 : i ≠ j + 1) : unitLowerBidiag a i j = 0 := by
  simp [unitLowerBidiag_def, h1, h2]

/-- Unit upper bidiagonal semi-infinite matrix `L(b)ᵀ` with `1`s on the main diagonal and
`b (i + 1)` at `(i, i + 1)`. -/
def unitUpperBidiag [Zero R] [One R] (b : ℕ → R) : ℕ → ℕ → R :=
  fun i j ↦ unitLowerBidiag b j i

/-- Definitional characterization of `Matrix.unitUpperBidiag`. -/
theorem unitUpperBidiag_def [Zero R] [One R] (b : ℕ → R) :
    unitUpperBidiag b = fun i j ↦ unitLowerBidiag b j i := by rfl

/-- Pointwise evaluation of `Matrix.unitUpperBidiag`. -/
theorem unitUpperBidiag_apply [Zero R] [One R] (b : ℕ → R) (i j : ℕ) :
    unitUpperBidiag b i j = unitLowerBidiag b j i := by rfl

@[simp] theorem unitUpperBidiag_diag [Zero R] [One R] (b : ℕ → R) (i : ℕ) :
    unitUpperBidiag b i i = 1 :=
  unitLowerBidiag_diag b i

@[simp] theorem unitUpperBidiag_superdiag [Zero R] [One R] (b : ℕ → R) (i : ℕ) :
    unitUpperBidiag b i (i + 1) = b (i + 1) :=
  unitLowerBidiag_subdiag b i

@[simp] theorem unitUpperBidiag_apply_ne [Zero R] [One R] (b : ℕ → R) {i j : ℕ}
    (h1 : j ≠ i) (h2 : j ≠ i + 1) : unitUpperBidiag b i j = 0 :=
  unitLowerBidiag_apply_ne b h1 h2

/-- General upper bidiagonal semi-infinite matrix with main diagonal `u` and first superdiagonal
`v` (`U_{i,i} = u i`, `U_{i,i+1} = v i`). -/
def upperBidiagSeq [Zero R] (u v : ℕ → R) : ℕ → ℕ → R :=
  fun i j ↦ if i = j then u i else if j = i + 1 then v i else 0

/-- Definitional characterization of `Matrix.upperBidiagSeq`. -/
theorem upperBidiagSeq_def [Zero R] (u v : ℕ → R) :
    upperBidiagSeq u v = fun i j ↦ if i = j then u i else if j = i + 1 then v i else 0 := by rfl

/-- Pointwise evaluation of `Matrix.upperBidiagSeq`. -/
theorem upperBidiagSeq_apply [Zero R] (u v : ℕ → R) (i j : ℕ) :
    upperBidiagSeq u v i j = if i = j then u i else if j = i + 1 then v i else 0 := by rfl

@[simp] theorem upperBidiagSeq_diag [Zero R] (u v : ℕ → R) (i : ℕ) :
    upperBidiagSeq u v i i = u i := by
  simp [upperBidiagSeq_def]

@[simp] theorem upperBidiagSeq_superdiag [Zero R] (u v : ℕ → R) (i : ℕ) :
    upperBidiagSeq u v i (i + 1) = v i := by
  simp [upperBidiagSeq_def]

@[simp] theorem upperBidiagSeq_apply_ne [Zero R] (u v : ℕ → R) {i j : ℕ}
    (h1 : i ≠ j) (h2 : j ≠ i + 1) : upperBidiagSeq u v i j = 0 := by
  simp [upperBidiagSeq_def, h1, h2]

/-- Toeplitz upper bidiagonal shift factor `Λ + η I`. -/
def upperLinearBidiag [Zero R] [One R] (η : R) : ℕ → ℕ → R :=
  upperBidiagSeq (fun _ ↦ η) (fun _ ↦ 1)

/-- Definitional characterization of `Matrix.upperLinearBidiag`. -/
theorem upperLinearBidiag_def [Zero R] [One R] (η : R) :
    upperLinearBidiag η = upperBidiagSeq (fun _ ↦ η) (fun _ ↦ 1) := by rfl

@[simp] theorem upperLinearBidiag_apply [Zero R] [One R] (η : R) (i j : ℕ) :
    upperLinearBidiag η i j = if i = j then η else if j = i + 1 then 1 else 0 := by rfl

/-- Finite `d × d` leading principal section of `Matrix.unitLowerBidiag a`. -/
def finUnitLowerBidiag [Zero R] [One R] (d : ℕ) (a : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  leadingPrincipal (unitLowerBidiag a) d

/-- Definitional characterization of `Matrix.finUnitLowerBidiag`. -/
theorem finUnitLowerBidiag_def [Zero R] [One R] (d : ℕ) (a : ℕ → R) :
    finUnitLowerBidiag d a = leadingPrincipal (unitLowerBidiag a) d := by rfl

@[simp] theorem finUnitLowerBidiag_apply [Zero R] [One R] (d : ℕ) (a : ℕ → R) (i j : Fin d) :
    finUnitLowerBidiag d a i j = unitLowerBidiag a i.val j.val := by rfl

/-- Finite `d × d` leading principal section of `Matrix.unitUpperBidiag b`. -/
def finUnitUpperBidiag [Zero R] [One R] (d : ℕ) (b : ℕ → R) : Matrix (Fin d) (Fin d) R :=
  leadingPrincipal (unitUpperBidiag b) d

/-- Definitional characterization of `Matrix.finUnitUpperBidiag`. -/
theorem finUnitUpperBidiag_def [Zero R] [One R] (d : ℕ) (b : ℕ → R) :
    finUnitUpperBidiag d b = leadingPrincipal (unitUpperBidiag b) d := by rfl

@[simp] theorem finUnitUpperBidiag_apply [Zero R] [One R] (d : ℕ) (b : ℕ → R) (i j : Fin d) :
    finUnitUpperBidiag d b i j = unitUpperBidiag b i.val j.val := by rfl

end Constructors

/-! ### 2. Triangularity, boundedness, and bandedness API -/

section BandedAPI

variable {R : Type*}

/-- `Matrix.unitLowerBidiag a` is unit lower bidiagonal. -/
theorem unitLowerBidiag_isInfUnitLowerBidiagonal [Zero R] [One R] (a : ℕ → R) :
    IsInfUnitLowerBidiagonal (unitLowerBidiag a) :=
  ⟨fun _ _ h ↦ unitLowerBidiag_apply_ne a h.1 h.2, unitLowerBidiag_diag a⟩

/-- `Matrix.unitLowerBidiag a` is unit lower triangular. -/
theorem unitLowerBidiag_isInfUnitLowerTriangular [Zero R] [One R] (a : ℕ → R) :
    IsInfUnitLowerTriangular (unitLowerBidiag a) :=
  (unitLowerBidiag_isInfUnitLowerBidiagonal a).isInfUnitLowerTriangular

/-- `Matrix.unitLowerBidiag a` is lower triangular. -/
theorem unitLowerBidiag_isInfLowerTriangular [Zero R] [One R] (a : ℕ → R) :
    IsInfLowerTriangular (unitLowerBidiag a) :=
  (unitLowerBidiag_isInfUnitLowerTriangular a).1

/-- `Matrix.unitLowerBidiag a` is row-bounded. -/
theorem unitLowerBidiag_isInfRowBounded [Zero R] [One R] (a : ℕ → R) :
    IsInfRowBounded (unitLowerBidiag a) :=
  (unitLowerBidiag_isInfLowerTriangular a).isInfRowBounded

/-- `Matrix.unitLowerBidiag a` is `(1, 0)`-banded. -/
theorem unitLowerBidiag_isInfBanded [Zero R] [One R] (a : ℕ → R) :
    IsInfBanded 1 0 (unitLowerBidiag a) :=
  (isInfLowerBidiagonal_iff_isInfBanded _).mp
    (unitLowerBidiag_isInfUnitLowerBidiagonal a).1

/-- `Matrix.unitUpperBidiag b` is unit upper bidiagonal. -/
theorem unitUpperBidiag_isInfUnitUpperBidiagonal [Zero R] [One R] (b : ℕ → R) :
    IsInfUnitUpperBidiagonal (unitUpperBidiag b) :=
  ⟨fun _ _ h ↦ unitUpperBidiag_apply_ne b h.1 h.2, unitUpperBidiag_diag b⟩

/-- `Matrix.unitUpperBidiag b` is unit upper triangular. -/
theorem unitUpperBidiag_isInfUnitUpperTriangular [Zero R] [One R] (b : ℕ → R) :
    IsInfUnitUpperTriangular (unitUpperBidiag b) :=
  (unitUpperBidiag_isInfUnitUpperBidiagonal b).isInfUnitUpperTriangular

/-- `Matrix.unitUpperBidiag b` is upper triangular. -/
theorem unitUpperBidiag_isInfUpperTriangular [Zero R] [One R] (b : ℕ → R) :
    IsInfUpperTriangular (unitUpperBidiag b) :=
  (unitUpperBidiag_isInfUnitUpperTriangular b).1

/-- `Matrix.unitUpperBidiag b` is column-bounded. -/
theorem unitUpperBidiag_isInfColBounded [Zero R] [One R] (b : ℕ → R) :
    IsInfColBounded (unitUpperBidiag b) :=
  (unitUpperBidiag_isInfUpperTriangular b).isInfColBounded

/-- `Matrix.unitUpperBidiag b` is `(0, 1)`-banded. -/
theorem unitUpperBidiag_isInfBanded [Zero R] [One R] (b : ℕ → R) :
    IsInfBanded 0 1 (unitUpperBidiag b) :=
  (isInfUpperBidiagonal_iff_isInfBanded _).mp
    (unitUpperBidiag_isInfUnitUpperBidiagonal b).1

/-- `Matrix.upperBidiagSeq u v` is upper bidiagonal. -/
theorem upperBidiagSeq_isInfUpperBidiagonal [Zero R] (u v : ℕ → R) :
    IsInfUpperBidiagonal (upperBidiagSeq u v) :=
  fun _ _ h ↦ upperBidiagSeq_apply_ne u v h.1.symm h.2

/-- `Matrix.upperBidiagSeq u v` is upper triangular. -/
theorem upperBidiagSeq_isInfUpperTriangular [Zero R] (u v : ℕ → R) :
    IsInfUpperTriangular (upperBidiagSeq u v) :=
  (upperBidiagSeq_isInfUpperBidiagonal u v).isInfUpperTriangular

/-- `Matrix.upperBidiagSeq u v` is column-bounded. -/
theorem upperBidiagSeq_isInfColBounded [Zero R] (u v : ℕ → R) :
    IsInfColBounded (upperBidiagSeq u v) :=
  (upperBidiagSeq_isInfUpperTriangular u v).isInfColBounded

/-- `Matrix.upperBidiagSeq u v` is `(0, 1)`-banded. -/
theorem upperBidiagSeq_isInfBanded [Zero R] (u v : ℕ → R) :
    IsInfBanded 0 1 (upperBidiagSeq u v) :=
  (isInfUpperBidiagonal_iff_isInfBanded _).mp
    (upperBidiagSeq_isInfUpperBidiagonal u v)

/-- `Matrix.upperLinearBidiag η` is upper bidiagonal. -/
theorem upperLinearBidiag_isInfUpperBidiagonal [Zero R] [One R] (η : R) :
    IsInfUpperBidiagonal (upperLinearBidiag η) :=
  fun _ _ h ↦ by simp [h.1.symm, h.2]

/-- `Matrix.finUnitLowerBidiag d a` is lower bidiagonal. -/
theorem finUnitLowerBidiag_isLowerBidiagonal [Zero R] [One R] (d : ℕ) (a : ℕ → R) :
    (finUnitLowerBidiag d a).IsLowerBidiagonal :=
  fun _ _ hij ↦ by simp [unitLowerBidiag_apply_ne a hij.1 hij.2]

/-- `Matrix.finUnitLowerBidiag d a` is unit lower triangular. -/
theorem finUnitLowerBidiag_isUnitLowerTriangular [Zero R] [One R] (d : ℕ) (a : ℕ → R) :
    (finUnitLowerBidiag d a).IsUnitLowerTriangular := by
  rw [isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  have hlt : (i : ℕ) < (j : ℕ) := hij
  have h1 : (i : ℕ) ≠ j := by omega
  have h2 : (i : ℕ) ≠ j + 1 := by omega
  rw [finUnitLowerBidiag_apply, unitLowerBidiag_apply_ne a h1 h2]

/-- `Matrix.finUnitUpperBidiag d b` is upper bidiagonal. -/
theorem finUnitUpperBidiag_isUpperBidiagonal [Zero R] [One R] (d : ℕ) (b : ℕ → R) :
    (finUnitUpperBidiag d b).IsUpperBidiagonal :=
  fun _ _ hij ↦ by simp [unitUpperBidiag_apply_ne b hij.1 hij.2]

/-- `Matrix.finUnitUpperBidiag d b` is upper unitriangular. -/
theorem finUnitUpperBidiag_isUpperUnitriangular [Zero R] [One R] (d : ℕ) (b : ℕ → R) :
    (finUnitUpperBidiag d b).IsUpperUnitriangular := by
  rw [isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
  have hlt : (j : ℕ) < (i : ℕ) := hij
  have h1 : (j : ℕ) ≠ i := by omega
  have h2 : (j : ℕ) ≠ i + 1 := by omega
  rw [finUnitUpperBidiag_apply, unitUpperBidiag_apply_ne b h1 h2]

/-- Every `(p, q)`-banded semi-infinite matrix is row-bounded. -/
theorem isInfBanded_isInfRowBounded [Zero R] {p q : ℕ} {A : ℕ → ℕ → R}
    (hA : IsInfBanded p q A) : IsInfRowBounded A :=
  fun i ↦ ⟨i + q + 1, fun k hk ↦ hA i k (Or.inr (by omega))⟩

/-- Every `(p, q)`-banded semi-infinite matrix is column-bounded. -/
theorem isInfBanded_isInfColBounded [Zero R] {p q : ℕ} {A : ℕ → ℕ → R}
    (hA : IsInfBanded p q A) : IsInfColBounded A :=
  fun j ↦ ⟨j + p + 1, fun k hk ↦ hA k j (Or.inl (by omega))⟩

/-- Increasing bandwidth bounds preserves `Matrix.IsInfBanded`. -/
theorem isInfBanded_mono [Zero R] {p₁ p₂ q₁ q₂ : ℕ} {A : ℕ → ℕ → R}
    (hA : IsInfBanded p₁ q₁ A) (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) : IsInfBanded p₂ q₂ A :=
  fun i j hij ↦ hA i j (by omega)

/-- Every semi-infinite diagonal matrix is `(0, 0)`-banded. -/
theorem isInfBanded_infDiag [Zero R] (d : ℕ → R) : IsInfBanded 0 0 (infDiag d) :=
  fun _ _ hij ↦ infDiag_apply_ne d (by omega)

/-- The semi-infinite identity matrix is `(0, 0)`-banded. -/
theorem isInfBanded_infOne [Zero R] [One R] : IsInfBanded 0 0 (infOne : ℕ → ℕ → R) :=
  fun _ _ hij ↦ infOne_apply_ne (by omega)

/-- The semi-infinite product of a `(p₁, q₁)`-banded matrix and a `(p₂, q₂)`-banded matrix is
`(p₁ + p₂, q₁ + q₂)`-banded. -/
theorem isInfBanded_infMul [NonUnitalNonAssocSemiring R] {p₁ q₁ p₂ q₂ : ℕ} {A B : ℕ → ℕ → R}
    (hA : IsInfBanded p₁ q₁ A) (hB : IsInfBanded p₂ q₂ B) :
    IsInfBanded (p₁ + p₂) (q₁ + q₂) (infMul A B) := by
  intro i j hij
  rw [infMul_eq_sum_range_of_row_bound (M := i + q₁ + 1) (fun k hk ↦ hA i k (Or.inr (by omega)))]
  refine sum_eq_zero fun k hk ↦ ?_
  rw [mem_range] at hk
  rcases hij with hp | hq
  · by_cases hki : k + p₁ < i
    · rw [hA i k (Or.inl hki), zero_mul]
    · rw [hB k j (Or.inl (by omega)), mul_zero]
  · by_cases hik : i + q₁ < k
    · rw [hA i k (Or.inr hik), zero_mul]
    · rw [hB k j (Or.inr (by omega)), mul_zero]

end BandedAPI

/-! ### 3. Iterated finite and semi-infinite matrix products -/

section IteratedProducts

variable {R : Type*}

/-- Left-to-right iterated semi-infinite matrix product `M 0 * M 1 * ⋯ * M (m - 1)`. -/
noncomputable def infProd [Semiring R] : ∀ {m : ℕ}, (Fin m → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _ => infOne
  | _ + 1, M => infMul (M 0) (infProd fun k ↦ M k.succ)

@[simp] theorem infProd_zero [Semiring R] (M : Fin 0 → ℕ → ℕ → R) :
    infProd M = infOne := by rfl

@[simp] theorem infProd_succ [Semiring R] {m : ℕ} (M : Fin (m + 1) → ℕ → ℕ → R) :
    infProd M = infMul (M 0) (infProd fun k ↦ M k.succ) := by rfl

/-- Right-to-left iterated semi-infinite matrix product `M (m - 1) * ⋯ * M 1 * M 0`. -/
noncomputable def infRevProd [Semiring R] : ∀ {m : ℕ}, (Fin m → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _ => infOne
  | _ + 1, M => infMul (infRevProd fun k ↦ M k.succ) (M 0)

@[simp] theorem infRevProd_zero [Semiring R] (M : Fin 0 → ℕ → ℕ → R) :
    infRevProd M = infOne := by rfl

@[simp] theorem infRevProd_succ [Semiring R] {m : ℕ} (M : Fin (m + 1) → ℕ → ℕ → R) :
    infRevProd M = infMul (infRevProd fun k ↦ M k.succ) (M 0) := by rfl

/-- Left-to-right iterated finite `d × d` matrix product `M 0 * ⋯ * M (m - 1)`. -/
def finProd [Semiring R] {d : ℕ} :
    ∀ {m : ℕ}, (Fin m → Matrix (Fin d) (Fin d) R) → Matrix (Fin d) (Fin d) R
  | 0, _ => 1
  | _ + 1, M => M 0 * finProd fun k ↦ M k.succ

@[simp] theorem finProd_zero [Semiring R] {d : ℕ} (M : Fin 0 → Matrix (Fin d) (Fin d) R) :
    finProd M = 1 := by rfl

@[simp] theorem finProd_succ [Semiring R] {d m : ℕ} (M : Fin (m + 1) → Matrix (Fin d) (Fin d) R) :
    finProd M = M 0 * finProd fun k ↦ M k.succ := by rfl

/-- Right-to-left iterated finite `d × d` matrix product `M (m - 1) * ⋯ * M 1 * M 0`. -/
def finRevProd [Semiring R] {d : ℕ} :
    ∀ {m : ℕ}, (Fin m → Matrix (Fin d) (Fin d) R) → Matrix (Fin d) (Fin d) R
  | 0, _ => 1
  | _ + 1, M => (finRevProd fun k ↦ M k.succ) * M 0

@[simp] theorem finRevProd_zero [Semiring R] {d : ℕ} (M : Fin 0 → Matrix (Fin d) (Fin d) R) :
    finRevProd M = 1 := by rfl

@[simp] theorem finRevProd_succ [Semiring R] {d m : ℕ}
    (M : Fin (m + 1) → Matrix (Fin d) (Fin d) R) :
    finRevProd M = (finRevProd fun k ↦ M k.succ) * M 0 := by rfl

/-- A left-to-right product of unit lower triangular semi-infinite matrices is unit lower
triangular. -/
theorem infProd_isInfUnitLowerTriangular [Semiring R] :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUnitLowerTriangular (M k)) → IsInfUnitLowerTriangular (infProd M)
  | 0, _, _ => by
      rw [infProd_zero]
      exact ⟨fun _ _ hij ↦ infOne_apply_ne (by omega), infOne_apply_eq⟩
  | _ + 1, M, hM => by
      rw [infProd_succ]
      exact (hM 0).infMul (infProd_isInfUnitLowerTriangular fun k ↦ hM k.succ)

/-- A right-to-left product of unit upper triangular semi-infinite matrices is unit upper
triangular. -/
theorem infRevProd_isInfUnitUpperTriangular [Semiring R] :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUnitUpperTriangular (M k)) → IsInfUnitUpperTriangular (infRevProd M)
  | 0, _, _ => by
      rw [infRevProd_zero]
      exact ⟨fun _ _ hij ↦ infOne_apply_ne (by omega), infOne_apply_eq⟩
  | _ + 1, M, hM => by
      rw [infRevProd_succ]
      exact (infRevProd_isInfUnitUpperTriangular fun k ↦ hM k.succ).infMul (hM 0)

/-- A left-to-right product of `m` matrices that are `(p, q)`-banded is `(m * p, m * q)`-banded. -/
theorem infProd_isInfBanded [Semiring R] {p q : ℕ} :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfBanded p q (M k)) → IsInfBanded (m * p) (m * q) (infProd M)
  | 0, _, _ => by
      simpa [infProd_zero] using (isInfBanded_infOne (R := R))
  | m + 1, M, hM => by
      rw [infProd_succ, Nat.succ_mul, Nat.succ_mul, Nat.add_comm (m * p) p, Nat.add_comm (m * q) q]
      exact isInfBanded_infMul (hM 0) (infProd_isInfBanded fun k ↦ hM k.succ)

/-- A right-to-left product of `m` matrices that are `(p, q)`-banded is
`(m * p, m * q)`-banded. -/
theorem infRevProd_isInfBanded [Semiring R] {p q : ℕ} :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfBanded p q (M k)) → IsInfBanded (m * p) (m * q) (infRevProd M)
  | 0, _, _ => by
      simpa [infRevProd_zero] using (isInfBanded_infOne (R := R))
  | _ + 1, M, hM => by
      rw [infRevProd_succ, Nat.succ_mul, Nat.succ_mul]
      exact isInfBanded_infMul (infRevProd_isInfBanded fun k ↦ hM k.succ) (hM 0)

/-- Leading `d × d` principal submatrix of `Matrix.infOne`. -/
theorem leadingPrincipal_infOne [Zero R] [One R] (d : ℕ) :
    leadingPrincipal (infOne : ℕ → ℕ → R) d = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne h]

/-- Leading `d × d` principal submatrix of `Matrix.infDiag diag`. -/
theorem leadingPrincipal_infDiag [Zero R] (diag : ℕ → R) (d : ℕ) :
    leadingPrincipal (infDiag diag) d = diagonal (fun k : Fin d ↦ diag k.val) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne h]

/-- Leading `d × d` principal submatrix of a product of lower triangular semi-infinite matrices
equals the finite product of their leading `d × d` submatrices. -/
theorem leadingPrincipal_infProd_of_lower [Semiring R] :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfLowerTriangular (M k)) →
      ∀ d : ℕ, leadingPrincipal (infProd M) d = finProd fun k ↦ leadingPrincipal (M k) d
  | 0, _, _, d => by rw [infProd_zero, finProd_zero, leadingPrincipal_infOne]
  | _ + 1, M, hM, d => by
      rw [infProd_succ, finProd_succ, leadingPrincipal_infMul_of_lower (hM 0) _ d,
        leadingPrincipal_infProd_of_lower (fun k ↦ hM k.succ) d]

/-- Leading `d × d` principal submatrix of a reversed product of upper triangular semi-infinite
matrices equals the reversed finite product of their leading `d × d` submatrices. -/
theorem leadingPrincipal_infRevProd_of_upper [Semiring R] :
    ∀ {m : ℕ} {M : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUpperTriangular (M k)) →
      ∀ d : ℕ, leadingPrincipal (infRevProd M) d = finRevProd fun k ↦ leadingPrincipal (M k) d
  | 0, _, _, d => by rw [infRevProd_zero, finRevProd_zero, leadingPrincipal_infOne]
  | _ + 1, M, hM, d => by
      rw [infRevProd_succ, finRevProd_succ, leadingPrincipal_infMul_of_upper _ (hM 0) d,
        leadingPrincipal_infRevProd_of_upper (fun k ↦ hM k.succ) d]

/-- Row-`0` vanishing outside the `(0, m)` band for a reversed product of `m` upper bidiagonal
semi-infinite matrices. -/
theorem infRevProd_apply_zero_of_lt [Semiring R] :
    ∀ {m : ℕ} {U : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUpperBidiagonal (U k)) → ∀ {j : ℕ}, m < j → infRevProd U 0 j = 0
  | 0, _, _, j, hm => by
      rw [infRevProd_zero, infOne_apply_ne (by omega)]
  | m + 1, U, hU, j, hm => by
      have hband : IsInfBanded 0 m (infRevProd fun k ↦ U k.succ) := by
        simpa using infRevProd_isInfBanded fun k ↦
          (isInfUpperBidiagonal_iff_isInfBanded _).mp (hU k.succ)
      rw [infRevProd_succ, infMul_eq_sum_of_upper _ (hU 0).isInfUpperTriangular]
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk
      by_cases hkm : m < k
      · rw [hband 0 k (Or.inr (by omega)), zero_mul]
      · rw [hU 0 k j ⟨by omega, by omega⟩, mul_zero]

/-- Entry `(0, m)` of a reversed product of `m` upper bidiagonal semi-infinite matrices over a
semiring, written as the ordered list product `U_{m-1} * ⋯ * U_0`. -/
theorem infRevProd_apply_zero_diag_semiring [Semiring R] :
    ∀ {m : ℕ} {U : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUpperBidiagonal (U k)) →
      infRevProd U 0 m =
        (List.ofFn fun k : Fin m ↦ U ⟨m - 1 - k.val, by omega⟩ k.val (k.val + 1)).prod
  | 0, _, _ => by simp [infRevProd_zero]
  | m + 1, U, hU => by
      have hband : IsInfBanded 0 m (infRevProd fun k ↦ U k.succ) := by
        simpa using infRevProd_isInfBanded fun k ↦
          (isInfUpperBidiagonal_iff_isInfBanded _).mp (hU k.succ)
      rw [infRevProd_succ, infMul_eq_sum_of_upper _ (hU 0).isInfUpperTriangular, sum_eq_single m]
      · rw [infRevProd_apply_zero_diag_semiring (fun k ↦ hU k.succ), List.ofFn_succ',
          List.concat_eq_append, List.prod_append, List.prod_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hhead : (⟨m + 1 - 1 - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
        have htail :
            (fun k : Fin m ↦ U (Fin.succ ⟨m - 1 - k.val, by omega⟩) k.val (k.val + 1)) =
              (fun i : Fin m ↦ U ⟨m + 1 - 1 - i.val, by omega⟩ i.val (i.val + 1)) := by
          funext k
          exact congrArg (fun idx ↦ U idx k.val (k.val + 1)) (Fin.ext (by simp; omega))
        rw [hhead, htail]
      · intro k hk hkm
        rw [mem_range] at hk
        by_cases hkm' : k = m + 1
        · subst hkm'
          rw [hband 0 (m + 1) (Or.inr (by omega)), zero_mul]
        · rw [(hU 0) k (m + 1) ⟨by omega, by omega⟩, mul_zero]
      · intro hm
        exact absurd (mem_range.mpr (by omega)) hm

/-- Entry `(0, m)` of a reversed product of `m` upper bidiagonal semi-infinite matrices over a
commutative semiring equals `∏ k : Fin m, U k (m - 1 - k.1) (m - k.1)`. -/
theorem infRevProd_apply_zero_diag [CommSemiring R] :
    ∀ {m : ℕ} {U : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfUpperBidiagonal (U k)) →
      infRevProd U 0 m = ∏ k : Fin m, U k (m - 1 - k.val) (m - k.val)
  | 0, _, _ => by simp [infRevProd_zero]
  | m + 1, U, hU => by
      have hband : IsInfBanded 0 m (infRevProd fun k ↦ U k.succ) := by
        simpa using infRevProd_isInfBanded fun k ↦
          (isInfUpperBidiagonal_iff_isInfBanded _).mp (hU k.succ)
      rw [infRevProd_succ, infMul_eq_sum_of_upper _ (hU 0).isInfUpperTriangular, sum_eq_single m]
      · rw [infRevProd_apply_zero_diag (fun k ↦ hU k.succ), Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, mul_comm]
        congr 1
        refine prod_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_succ]
        rw [show m - 1 - k.val = m - (k.val + 1) by omega,
          show m - k.val = m + 1 - (k.val + 1) by omega]
      · intro k hk hkm
        rw [mem_range] at hk
        by_cases hkm' : k = m + 1
        · subst hkm'
          rw [hband 0 (m + 1) (Or.inr (by omega)), zero_mul]
        · rw [(hU 0) k (m + 1) ⟨by omega, by omega⟩, mul_zero]
      · intro hm
        exact absurd (mem_range.mpr (by omega)) hm

/-- Column-`0` vanishing outside the `(m, 0)` band for a product of `m` lower bidiagonal
semi-infinite matrices. -/
theorem infProd_apply_zero_of_gt [Semiring R] :
    ∀ {m : ℕ} {L : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfLowerBidiagonal (L k)) → ∀ {i : ℕ}, m < i → infProd L i 0 = 0
  | 0, _, _, i, hm => by
      rw [infProd_zero, infOne_apply_ne (by omega)]
  | m + 1, L, hL, i, hm => by
      have hband : IsInfBanded m 0 (infProd fun k ↦ L k.succ) := by
        simpa using infProd_isInfBanded fun k ↦
          (isInfLowerBidiagonal_iff_isInfBanded _).mp (hL k.succ)
      rw [infProd_succ, infMul_eq_sum_of_lower (hL 0).isInfLowerTriangular]
      refine sum_eq_zero fun k hk ↦ ?_
      rw [mem_range] at hk
      by_cases hkm : m < k
      · rw [hband k 0 (Or.inl (by omega)), mul_zero]
      · rw [(hL 0) i k ⟨by omega, by omega⟩, zero_mul]

/-- Entry `(m, 0)` of a product of `m` lower bidiagonal semi-infinite matrices over a semiring,
written as the ordered list product `L_0 * ⋯ * L_{m-1}`. -/
theorem infProd_apply_diag_zero_semiring [Semiring R] :
    ∀ {m : ℕ} {L : Fin m → ℕ → ℕ → R},
      (∀ k, IsInfLowerBidiagonal (L k)) →
      infProd L m 0 = (List.ofFn fun k : Fin m ↦ L k (m - k.val) (m - 1 - k.val)).prod
  | 0, _, _ => by simp [infProd_zero]
  | m + 1, L, hL => by
      have hband : IsInfBanded m 0 (infProd fun k ↦ L k.succ) := by
        simpa using infProd_isInfBanded fun k ↦
          (isInfLowerBidiagonal_iff_isInfBanded _).mp (hL k.succ)
      rw [infProd_succ, infMul_eq_sum_of_lower (hL 0).isInfLowerTriangular, sum_eq_single m]
      · rw [infProd_apply_diag_zero_semiring (fun k ↦ hL k.succ), List.ofFn_succ, List.prod_cons]
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        have htail :
            (fun k : Fin m ↦ L k.succ (m - k.val) (m - 1 - k.val)) =
              (fun i : Fin m ↦ L i.succ (m + 1 - i.succ.val) (m - i.succ.val)) := by
          funext k
          simp only [Fin.val_succ]
          rw [show m + 1 - (k.val + 1) = m - k.val by omega,
            show m - 1 - k.val = m - (k.val + 1) by omega]
        rw [htail]
      · intro k hk hkm
        rw [mem_range] at hk
        by_cases hkm' : k = m + 1
        · subst hkm'
          rw [hband (m + 1) 0 (Or.inl (by omega)), mul_zero]
        · rw [(hL 0) (m + 1) k ⟨by omega, by omega⟩, zero_mul]
      · intro hm
        exact absurd (mem_range.mpr (by omega)) hm

/-- Entry `(m, 0)` of a product of `m` lower bidiagonal semi-infinite matrices over a commutative
semiring equals `∏ k : Fin m, L k (m - k.1) (m - 1 - k.1)`. -/
theorem infProd_apply_diag_zero [CommSemiring R] {m : ℕ} {L : Fin m → ℕ → ℕ → R}
    (hL : ∀ k, IsInfLowerBidiagonal (L k)) :
    infProd L m 0 = ∏ k : Fin m, L k (m - k.val) (m - 1 - k.val) :=
  (infProd_apply_diag_zero_semiring hL).trans List.prod_ofFn

end IteratedProducts

/-! ### 4. Normalized LDU decompositions and canonical Gauss–Borel factor triples -/

section NormalizedLDU

/-- Normalized LDU decomposition `T = L * D * U` for finite `d × d` matrices with unit triangular
factors and strictly positive diagonal pivots. -/
def IsFinNormalizedLDU {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (L D U T : Matrix (Fin d) (Fin d) R) : Prop :=
  L.IsUnitLowerTriangular ∧
    (∃ diag : Fin d → R, (∀ i, 0 < diag i) ∧ D = diagonal diag) ∧
    U.IsUpperUnitriangular ∧ T = L * D * U

/-- Definitional characterization of `Matrix.IsFinNormalizedLDU`. -/
theorem isFinNormalizedLDU_def {d : ℕ} {R : Type*} [Semiring R] [PartialOrder R]
    (L D U T : Matrix (Fin d) (Fin d) R) :
    IsFinNormalizedLDU L D U T ↔
      L.IsUnitLowerTriangular ∧
        (∃ diag : Fin d → R, (∀ i, 0 < diag i) ∧ D = diagonal diag) ∧
        U.IsUpperUnitriangular ∧ T = L * D * U := Iff.rfl

/-- Normalized LDU decomposition `T = L D U` for semi-infinite matrices with unit triangular
factors and strictly positive diagonal pivots. -/
def IsInfNormalizedLDU {R : Type*} [Semiring R] [PartialOrder R]
    (L D U T : ℕ → ℕ → R) : Prop :=
  IsInfUnitLowerTriangular L ∧
    (∃ diag : ℕ → R, (∀ n, 0 < diag n) ∧ D = infDiag diag) ∧
    IsInfUnitUpperTriangular U ∧ T = infMul L (infMul D U)

/-- Definitional characterization of `Matrix.IsInfNormalizedLDU`. -/
theorem isInfNormalizedLDU_def {R : Type*} [Semiring R] [PartialOrder R]
    (L D U T : ℕ → ℕ → R) :
    IsInfNormalizedLDU L D U T ↔
      IsInfUnitLowerTriangular L ∧
        (∃ diag : ℕ → R, (∀ n, 0 < diag n) ∧ D = infDiag diag) ∧
        IsInfUnitUpperTriangular U ∧ T = infMul L (infMul D U) := Iff.rfl

/-- Canonical normalized Gauss–Borel triple `(L, d, U)` for `T : ℕ → ℕ → K` satisfying
`T = infMul L (infMul (infDiag d) U)` when `Matrix.HasGaussBorel T`, and defaulting to
`(infOne, fun _ ↦ 1, infOne)` otherwise. -/
noncomputable def normFactorTriple {K : Type*} [Field K] (T : ℕ → ℕ → K) :
    (ℕ → ℕ → K) × (ℕ → K) × (ℕ → ℕ → K) := by
  classical
  exact if h : HasGaussBorel T then
    (infLowerInv (existsUnique_unitriangular_gaussBorel h).choose.1,
      (existsUnique_unitriangular_gaussBorel h).choose.2.1,
      infUpperInv (existsUnique_unitriangular_gaussBorel h).choose.2.2)
  else
    (infOne, fun _ ↦ 1, infOne)

/-- Evaluation of `Matrix.normFactorTriple` when `Matrix.HasGaussBorel T` holds. -/
theorem normFactorTriple_of_hasGaussBorel {K : Type*} [Field K] {T : ℕ → ℕ → K}
    (h : HasGaussBorel T) :
    normFactorTriple T =
      (infLowerInv (existsUnique_unitriangular_gaussBorel h).choose.1,
        (existsUnique_unitriangular_gaussBorel h).choose.2.1,
        infUpperInv (existsUnique_unitriangular_gaussBorel h).choose.2.2) := by
  unfold normFactorTriple
  exact dite_eq_left h

/-- Evaluation of `Matrix.normFactorTriple` when `Matrix.HasGaussBorel T` fails. -/
theorem normFactorTriple_of_not_hasGaussBorel {K : Type*} [Field K] {T : ℕ → ℕ → K}
    (h : ¬ HasGaussBorel T) :
    normFactorTriple T = (infOne, fun _ ↦ 1, infOne) := by
  unfold normFactorTriple
  exact dite_eq_right h

/-- Canonical normalized unit lower triangular factor `L` of `T = L D U`. -/
noncomputable def normFactorL {K : Type*} [Field K] (T : ℕ → ℕ → K) : ℕ → ℕ → K :=
  (normFactorTriple T).1

/-- Definitional characterization of `Matrix.normFactorL`. -/
theorem normFactorL_def {K : Type*} [Field K] (T : ℕ → ℕ → K) :
    normFactorL T = (normFactorTriple T).1 := by rfl

/-- Canonical normalized diagonal factor `D = infDiag d` of `T = L D U`. -/
noncomputable def normFactorD {K : Type*} [Field K] (T : ℕ → ℕ → K) : ℕ → ℕ → K :=
  infDiag (normFactorTriple T).2.1

/-- Definitional characterization of `Matrix.normFactorD`. -/
theorem normFactorD_def {K : Type*} [Field K] (T : ℕ → ℕ → K) :
    normFactorD T = infDiag (normFactorTriple T).2.1 := by rfl

/-- Canonical normalized unit upper triangular factor `U` of `T = L D U`. -/
noncomputable def normFactorU {K : Type*} [Field K] (T : ℕ → ℕ → K) : ℕ → ℕ → K :=
  (normFactorTriple T).2.2

/-- Definitional characterization of `Matrix.normFactorU`. -/
theorem normFactorU_def {K : Type*} [Field K] (T : ℕ → ℕ → K) :
    normFactorU T = (normFactorTriple T).2.2 := by rfl

/-- When `Matrix.HasGaussBorel T` holds, `Matrix.normFactorTriple T` supplies unit triangular
factors and nonzero diagonal pivots satisfying `T = L D U`. -/
theorem normFactorTriple_spec {K : Type*} [Field K] {T : ℕ → ℕ → K} (h : HasGaussBorel T) :
    IsInfUnitLowerTriangular (normFactorTriple T).1 ∧
      (∀ n, (normFactorTriple T).2.1 n ≠ 0) ∧
      IsInfUnitUpperTriangular (normFactorTriple T).2.2 ∧
      T = infMul (normFactorTriple T).1
        (infMul (infDiag (normFactorTriple T).2.1) (normFactorTriple T).2.2) := by
  have hdef := normFactorTriple_of_hasGaussBorel h
  obtain ⟨hL, hd, hU, hT⟩ := (existsUnique_unitriangular_gaussBorel h).choose_spec.1
  rw [hdef]
  refine ⟨hL.infLowerInv, hd, hU.infUpperInv, ?_⟩
  exact hT.trans (infMul_assoc_of_row_col_bounded
    hL.infLowerInv.1.isInfRowBounded _ hU.infUpperInv.1.isInfColBounded)

/-- Uniqueness identification of `Matrix.normFactorTriple T` with any normalized Gauss–Borel
triple `(L, d, U)` satisfying `T = infMul L (infMul (infDiag d) U)`. -/
theorem normFactorTriple_eq_of_hasGaussBorel {K : Type*} [Field K] {T L U : ℕ → ℕ → K}
    {d : ℕ → K} (h : HasGaussBorel T) (hL : IsInfUnitLowerTriangular L) (hd : ∀ n, d n ≠ 0)
    (hU : IsInfUnitUpperTriangular U) (hT : T = infMul L (infMul (infDiag d) U)) :
    normFactorTriple T = (L, d, U) := by
  have hdef := normFactorTriple_of_hasGaussBorel h
  obtain ⟨ht1, _⟩ := (existsUnique_unitriangular_gaussBorel h).choose_spec
  have hT' : T = infMul (infMul (infLowerInv (infLowerInv L)) (infDiag d))
      (infUpperInv (infUpperInv U)) := by
    rw [infLowerInv_infLowerInv hL.1 (fun i ↦ by rw [hL.2]; exact one_ne_zero),
      infUpperInv_infUpperInv hU.1 (fun i ↦ by rw [hU.2]; exact one_ne_zero)]
    exact hT.trans (infMul_assoc_of_row_col_bounded hL.1.isInfRowBounded _
      hU.1.isInfColBounded).symm
  obtain ⟨h1, h2, h3⟩ := unique_unitriangular_gaussBorel h ht1.1 ht1.2.1 ht1.2.2.1
    ht1.2.2.2 hL.infLowerInv hd hU.infUpperInv hT'
  rw [hdef, h1, h2, h3,
    infLowerInv_infLowerInv hL.1 (fun i ↦ by rw [hL.2]; exact one_ne_zero),
    infUpperInv_infUpperInv hU.1 (fun i ↦ by rw [hU.2]; exact one_ne_zero)]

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

/-- Any semi-infinite matrix admitting a normalized LDU decomposition over an ordered field
satisfies `Matrix.HasGaussBorel`. -/
theorem hasGaussBorel_of_isInfNormalizedLDU {K : Type*} [Field K] [PartialOrder K]
    {L D U T : ℕ → ℕ → K} (h : IsInfNormalizedLDU L D U T) : HasGaussBorel T := by
  rcases (isInfNormalizedLDU_def L D U T).mp h with ⟨hL, ⟨d, hd, rfl⟩, hU, hT⟩
  intro N
  rw [leadingPrincipal_det_of_infLDU hL hU hT N]
  exact prod_ne_zero_iff.mpr fun k _ ↦ (hd k.val).ne'

/-- Any normalized LDU decomposition `T = L D U` coincides with the canonical Gauss–Borel factors
`(normFactorL T, normFactorD T, normFactorU T)`. -/
theorem normFactor_eq_of_isInfNormalizedLDU {K : Type*} [Field K] [PartialOrder K]
    {L D U T : ℕ → ℕ → K} (h : IsInfNormalizedLDU L D U T) :
    normFactorL T = L ∧ normFactorD T = D ∧ normFactorU T = U := by
  have hGB : HasGaussBorel T := hasGaussBorel_of_isInfNormalizedLDU h
  rcases (isInfNormalizedLDU_def L D U T).mp h with ⟨hL, ⟨d, hd, hD⟩, hU, hT⟩
  have htriple := normFactorTriple_eq_of_hasGaussBorel hGB hL (fun n ↦ (hd n).ne') hU
    (by rwa [← hD])
  rw [normFactorL_def, normFactorD_def, normFactorU_def, htriple, ← hD]
  exact ⟨rfl, rfl, rfl⟩

/-- Uniqueness of the semi-infinite normalized LDU decomposition `T = L D U`. -/
theorem isInfNormalizedLDU_unique {K : Type*} [Field K] [PartialOrder K]
    {L₁ D₁ U₁ L₂ D₂ U₂ T : ℕ → ℕ → K}
    (h₁ : IsInfNormalizedLDU L₁ D₁ U₁ T) (h₂ : IsInfNormalizedLDU L₂ D₂ U₂ T) :
    L₁ = L₂ ∧ D₁ = D₂ ∧ U₁ = U₂ := by
  obtain ⟨hL1, hD1, hU1⟩ := normFactor_eq_of_isInfNormalizedLDU h₁
  obtain ⟨hL2, hD2, hU2⟩ := normFactor_eq_of_isInfNormalizedLDU h₂
  exact ⟨hL1.symm.trans hL2, hD1.symm.trans hD2, hU1.symm.trans hU2⟩

end NormalizedLDU

/-! ### 5. Alternating-sign infinite diagonal and signed triangular inverse -/

section SignedInverse

/-- Semi-infinite alternating-sign diagonal matrix `diag((-1)^n)_{n ∈ ℕ}`. -/
def altSignInf (R : Type*) [Ring R] : ℕ → ℕ → R :=
  infDiag fun n ↦ (-1 : R) ^ n

/-- Definitional characterization of `Matrix.altSignInf`. -/
theorem altSignInf_def (R : Type*) [Ring R] :
    altSignInf R = infDiag fun n ↦ (-1 : R) ^ n := by rfl

@[simp] theorem altSignInf_apply_eq (R : Type*) [Ring R] (n : ℕ) :
    altSignInf R n n = (-1 : R) ^ n :=
  infDiag_apply_eq _ n

@[simp] theorem altSignInf_apply_ne (R : Type*) [Ring R] {i j : ℕ} (h : i ≠ j) :
    altSignInf R i j = 0 :=
  infDiag_apply_ne _ h

/-- Leading `d × d` principal submatrix of `Matrix.altSignInf R`. -/
theorem leadingPrincipal_altSignInf (R : Type*) [Ring R] (d : ℕ) :
    leadingPrincipal (altSignInf R) d = diagonal fun k : Fin d ↦ (-1 : R) ^ k.val :=
  leadingPrincipal_infDiag _ d

/-- Signed triangular inverse `Σ L⁻¹ Σ` for a semi-infinite unit lower triangular matrix `L`. -/
noncomputable def signedInv {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) : ℕ → ℕ → K :=
  infMul (altSignInf K) (infMul (infLowerInv L) (altSignInf K))

/-- Definitional characterization of `Matrix.signedInv`. -/
theorem signedInv_def {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) :
    signedInv L = infMul (altSignInf K) (infMul (infLowerInv L) (altSignInf K)) := by rfl

@[simp] theorem signedInv_apply {K : Type*} [DivisionRing K] (L : ℕ → ℕ → K) (i j : ℕ) :
    signedInv L i j = (-1 : K) ^ i * infLowerInv L i j * (-1 : K) ^ j := by
  simp [signedInv_def, altSignInf_def, mul_assoc]

end SignedInverse

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-diagonal `2 × 2` normalized LDU witness over any nontrivial strictly ordered
semiring. -/
theorem exists_isFinNormalizedLDU_finTwo {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    ∃ (L D U T : Matrix (Fin 2) (Fin 2) R),
      IsFinNormalizedLDU L D U T ∧ L 1 0 ≠ 0 ∧ U 0 1 ≠ 0 := by
  let L := finUnitLowerBidiag 2 (fun _ ↦ (1 : R))
  let D := diagonal (fun _ : Fin 2 ↦ (1 : R))
  let U := finUnitUpperBidiag 2 (fun _ ↦ (1 : R))
  let T : Matrix (Fin 2) (Fin 2) R :=
    of fun i j ↦ if i = 1 ∧ j = 1 then (1 + 1 : R) else 1
  refine ⟨L, D, U, T, ?_, ?_, ?_⟩
  · rw [isFinNormalizedLDU_def]
    refine ⟨finUnitLowerBidiag_isUnitLowerTriangular 2 _,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩,
      finUnitUpperBidiag_isUpperUnitriangular 2 _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, D, U, T, Matrix.mul_apply]
  · simp [L]
  · simp [U]

/-- Concrete semi-infinite constant normalized LDU witness over any nontrivial strictly ordered
semiring. -/
theorem exists_isInfNormalizedLDU_const {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    ∃ (L D U T : ℕ → ℕ → R),
      IsInfNormalizedLDU L D U T ∧ L 1 0 ≠ 0 ∧ U 0 1 ≠ 0 ∧ T 1 0 ≠ 0 ∧ T 0 1 ≠ 0 := by
  let L : ℕ → ℕ → R := unitLowerBidiag (fun _ ↦ 1)
  let D : ℕ → ℕ → R := infDiag (fun _ ↦ 1)
  let U : ℕ → ℕ → R := unitUpperBidiag (fun _ ↦ 1)
  let T : ℕ → ℕ → R := infMul L (infMul D U)
  refine ⟨L, D, U, T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isInfNormalizedLDU_def]
    exact ⟨unitLowerBidiag_isInfUnitLowerTriangular _,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, rfl⟩,
      unitUpperBidiag_isInfUnitUpperTriangular _, rfl⟩
  · simp [L]
  · simp [U]
  · have h10 : T 1 0 = 1 := by
      simp [T, L, D, U, infMul_eq_sum_of_lower (unitLowerBidiag_isInfLowerTriangular _),
        sum_range_succ]
    simp [h10]
  · have h01 : T 0 1 = 1 := by
      simp [T, L, D, U, infMul_eq_sum_of_lower (unitLowerBidiag_isInfLowerTriangular _)]
    simp [h01]

end Witnesses

end Matrix
