module

public import PaperLib.LinearAlgebra.Matrix.BlockHankelRref
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# MIMO Relative Degree, Invertibility Matrices, and Rank Invariance

Definitions and foundational algebraic properties for row-wise relative degree, regular relative
degree, output controllability matrices, skew-lower-triangular block Hankel invertibility
matrices, invertibility indices, transfer matrices, and coordinate/feedback rank invariance of
square multi-input multi-output (MIMO) linear time-invariant systems $(A, B, C)$ with
$A \in M_n(K)$, $B \in M_{n \times m}(K)$, and $C \in M_{m \times n}(K)$.

## Main declarations

- `Matrix.HasMimoRowRelativeDegree`, `Matrix.HasMimoRelativeDegree`,
  `Matrix.HasMimoRelativeDegree.unique`, `Matrix.mimoCouplingMatrix`,
  `Matrix.HasRegularRelativeDegreeWith`, `Matrix.HasRegularRelativeDegree`: row-wise relative
  degree $r_i \in \{1, \dots, n\}$, decoupling/coupling matrix $D(r)$, and regular relative
  degree $\det D(r) \in K^\times$.
- `Matrix.outputControllabilityMatrix`, `Matrix.invertibilityMatrix`,
  `Matrix.invertibilityIndex`, `Matrix.mimoTransferFunction`, `Matrix.IsInvertibleMimoSystem`:
  Markov parameter block matrices $O_i$, skew-lower-triangular block Hankel matrices $D^{[i]}$,
  invertibility indices $d_i$, strictly proper transfer matrix $G(s) = C(sI - A)^{-1}B$, and
  invertibility via nonsingularity of $G(s)$.
- `Matrix.hasRegularRelativeDegree_of_invertibilityIndex_one`,
  `Matrix.hasMimoRowRelativeDegree_conj_iff`, `Matrix.hasMimoRelativeDegree_conj_iff`,
  `Matrix.mimoCouplingMatrix_conj`, `Matrix.hasRegularRelativeDegreeWith_conj_iff`,
  `Matrix.hasRegularRelativeDegree_conj_iff`: sufficient condition $d_1 = m$ and invariance
  under state and input coordinate transformations.
- `Matrix.rank_invertibilityMatrix_add_mul_left`,
  `Matrix.rank_outputControllabilityMatrix_add_mul_left`,
  `Matrix.rank_invertibilityMatrix_add_mul_right`,
  `Matrix.rank_invertibilityMatrix_equiv`, `Matrix.rank_outputControllabilityMatrix_equiv`:
  invariance of $\mathrm{rank}(D^{[i]})$ and $\mathrm{rank}(O_i)$ under state feedback,
  output injection, and complete equivalence transformations.
- `Matrix.exists_hasRegularRelativeDegree_fin_two_rat`,
  `Matrix.exists_not_hasRegularRelativeDegree_mul_left_fin_two_rat`: explicit $2 \times 2$
  rational witnesses for existence and failure of regular relative degree under output
  transformation.

## References

* Shida Cao, Bin Zhou, Guang-Ren Duan, *Determination of the output injection of invertible
  linear systems for guaranteeing a regular relative degree*, arXiv:2609.20018 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Part 1: MIMO Relative Degree, Coupling Matrix, and Invertibility Indices -/

section Definitions

/-- Row `i` of a square MIMO system `(A, B, C)` has relative degree `r` (`1 ≤ r ≤ n`) if
`(C * A ^ j * B) i = 0` for all `j < r - 1` and `(C * A ^ (r - 1) * B) i ≠ 0`. -/
def HasMimoRowRelativeDegree {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin m) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ n ∧ (∀ j < r - 1, (C * A ^ j * B) i = 0) ∧ (C * A ^ (r - 1) * B) i ≠ 0

/-- Definitional unfolding of `Matrix.HasMimoRowRelativeDegree`. -/
theorem hasMimoRowRelativeDegree_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin m) (r : ℕ) :
    HasMimoRowRelativeDegree A B C i r =
      (1 ≤ r ∧ r ≤ n ∧ (∀ j < r - 1, (C * A ^ j * B) i = 0) ∧ (C * A ^ (r - 1) * B) i ≠ 0) := by
  unfold HasMimoRowRelativeDegree; rfl

/-- Characterization of `Matrix.HasMimoRowRelativeDegree`. -/
@[simp, grind =]
theorem hasMimoRowRelativeDegree_iff {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : Fin m) (r : ℕ) :
    HasMimoRowRelativeDegree A B C i r ↔
      1 ≤ r ∧ r ≤ n ∧ (∀ j < r - 1, (C * A ^ j * B) i = 0) ∧ (C * A ^ (r - 1) * B) i ≠ 0 := by
  rw [hasMimoRowRelativeDegree_def]

/-- Uniqueness of row relative degree. -/
theorem HasMimoRowRelativeDegree.unique {n m : ℕ} {K : Type*} [Semiring K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {i : Fin m} {r₁ r₂ : ℕ}
    (h₁ : HasMimoRowRelativeDegree A B C i r₁)
    (h₂ : HasMimoRowRelativeDegree A B C i r₂) : r₁ = r₂ := by
  rw [hasMimoRowRelativeDegree_iff] at h₁ h₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2.2.2 (h₂.2.2.1 (r₁ - 1) (by have := h₁.1; omega))
  · exact h₂.2.2.2 (h₁.2.2.1 (r₂ - 1) (by have := h₂.1; omega))

/-- A square MIMO system `(A, B, C)` has vector relative degree `r : Fin m → ℕ` if each output
row `i : Fin m` has row relative degree `r i`. -/
def HasMimoRelativeDegree {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, HasMimoRowRelativeDegree A B C i (r i)

/-- Definitional unfolding of `Matrix.HasMimoRelativeDegree`. -/
theorem hasMimoRelativeDegree_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasMimoRelativeDegree A B C r = ∀ i : Fin m, HasMimoRowRelativeDegree A B C i (r i) := by
  unfold HasMimoRelativeDegree; rfl

/-- Characterization of `Matrix.HasMimoRelativeDegree`. -/
@[simp, grind =]
theorem hasMimoRelativeDegree_iff {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasMimoRelativeDegree A B C r ↔ ∀ i : Fin m, HasMimoRowRelativeDegree A B C i (r i) := by
  rw [hasMimoRelativeDegree_def]

/-- Uniqueness of the MIMO vector relative degree when it exists. -/
theorem HasMimoRelativeDegree.unique {n m : ℕ} {K : Type*} [Semiring K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {r₁ r₂ : Fin m → ℕ}
    (h₁ : HasMimoRelativeDegree A B C r₁) (h₂ : HasMimoRelativeDegree A B C r₂) :
    r₁ = r₂ :=
  funext fun i ↦ ((hasMimoRelativeDegree_iff _ _ _ _).mp h₁ i).unique
    ((hasMimoRelativeDegree_iff _ _ _ _).mp h₂ i)

/-- The `m × m` decoupling/coupling matrix `D(r)` whose `i`-th row is `(C * A ^ (r i - 1) * B) i`.
-/
def mimoCouplingMatrix {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ (C * A ^ (r i - 1) * B) i j

/-- Definitional unfolding of `Matrix.mimoCouplingMatrix`. -/
theorem mimoCouplingMatrix_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    mimoCouplingMatrix A B C r = Matrix.of fun i j ↦ (C * A ^ (r i - 1) * B) i j := by
  unfold mimoCouplingMatrix; rfl

/-- Entrywise evaluation of `Matrix.mimoCouplingMatrix`. -/
@[simp, grind =]
theorem mimoCouplingMatrix_apply {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) (i j : Fin m) :
    mimoCouplingMatrix A B C r i j = (C * A ^ (r i - 1) * B) i j := by
  simp [mimoCouplingMatrix_def]

/-- `(A, B, C)` has regular relative degree with vector `r` if it has vector relative degree `r`
and its coupling matrix `mimoCouplingMatrix A B C r` has unit determinant. -/
def HasRegularRelativeDegreeWith {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) : Prop :=
  HasMimoRelativeDegree A B C r ∧ IsUnit (mimoCouplingMatrix A B C r).det

/-- Definitional unfolding of `Matrix.HasRegularRelativeDegreeWith`. -/
theorem hasRegularRelativeDegreeWith_def {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasRegularRelativeDegreeWith A B C r =
      (HasMimoRelativeDegree A B C r ∧ IsUnit (mimoCouplingMatrix A B C r).det) := by
  unfold HasRegularRelativeDegreeWith; rfl

/-- Characterization of `Matrix.HasRegularRelativeDegreeWith`. -/
@[simp, grind =]
theorem hasRegularRelativeDegreeWith_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (r : Fin m → ℕ) :
    HasRegularRelativeDegreeWith A B C r ↔
      HasMimoRelativeDegree A B C r ∧ IsUnit (mimoCouplingMatrix A B C r).det := by
  rw [hasRegularRelativeDegreeWith_def]

/-- `(A, B, C)` has regular relative degree if there exists a relative degree vector `r` for
which `HasRegularRelativeDegreeWith A B C r` holds. -/
def HasRegularRelativeDegree {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ r : Fin m → ℕ, HasRegularRelativeDegreeWith A B C r

/-- Definitional unfolding of `Matrix.HasRegularRelativeDegree`. -/
theorem hasRegularRelativeDegree_def {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    HasRegularRelativeDegree A B C = ∃ r : Fin m → ℕ, HasRegularRelativeDegreeWith A B C r := by
  unfold HasRegularRelativeDegree; rfl

/-- Characterization of `Matrix.HasRegularRelativeDegree`. -/
@[simp, grind =]
theorem hasRegularRelativeDegree_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    HasRegularRelativeDegree A B C ↔ ∃ r : Fin m → ℕ, HasRegularRelativeDegreeWith A B C r := by
  rw [hasRegularRelativeDegree_def]

/-- The `i`-step output controllability (Markov parameter) matrix
`O_i = [C B, C A B, ..., C A^{i-1} B] : Matrix (Fin m) (Fin i × Fin m) K`. -/
def outputControllabilityMatrix {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) : Matrix (Fin m) (Fin i × Fin m) K :=
  Matrix.of fun a p ↦ (C * A ^ p.1.val * B) a p.2

/-- Definitional unfolding of `Matrix.outputControllabilityMatrix`. -/
theorem outputControllabilityMatrix_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    outputControllabilityMatrix A B C i =
      Matrix.of fun a p ↦ (C * A ^ p.1.val * B) a p.2 := by
  unfold outputControllabilityMatrix; rfl

/-- Entrywise evaluation of `Matrix.outputControllabilityMatrix`. -/
@[simp, grind =]
theorem outputControllabilityMatrix_apply {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) (a : Fin m) (p : Fin i × Fin m) :
    outputControllabilityMatrix A B C i a p = (C * A ^ p.1.val * B) a p.2 := by
  simp [outputControllabilityMatrix_def]

/-- The order-`0` output controllability matrix is empty (hence zero). -/
@[simp]
theorem outputControllabilityMatrix_zero {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    outputControllabilityMatrix A B C 0 = 0 := by
  ext a p; exact Fin.elim0 p.1

/-- The `i`-th skew-lower-triangular block Hankel invertibility matrix `D^[i]` built from the
Markov parameter sequence `k ↦ C * A ^ k * B`. -/
def invertibilityMatrix {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) : Matrix (Fin i × Fin m) (Fin i × Fin m) K :=
  skewLowerBlockHankel (fun k ↦ C * A ^ k * B) i

/-- Definitional unfolding of `Matrix.invertibilityMatrix`. -/
theorem invertibilityMatrix_def {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    invertibilityMatrix A B C i = skewLowerBlockHankel (fun k ↦ C * A ^ k * B) i := by
  unfold invertibilityMatrix; rfl

/-- Entrywise evaluation of `Matrix.invertibilityMatrix`. -/
@[simp, grind =]
theorem invertibilityMatrix_apply {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) (p q : Fin i × Fin m) :
    invertibilityMatrix A B C i p q =
      if p.1.val + q.1.val < i - 1 then 0
      else (C * A ^ (p.1.val + q.1.val + 1 - i) * B) p.2 q.2 := by
  simp [invertibilityMatrix_def]

/-- The order-`0` invertibility matrix is empty (hence zero). -/
@[simp]
theorem invertibilityMatrix_zero {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    invertibilityMatrix A B C 0 = 0 := by
  simp [invertibilityMatrix_def]

/-- The `i`-th invertibility index `d_i = rank(D^[i]) - rank(D^[i - 1])` (with `d_0 = 0`). -/
noncomputable def invertibilityIndex {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (invertibilityMatrix A B C i).rank - (invertibilityMatrix A B C (i - 1)).rank

/-- Definitional unfolding of `Matrix.invertibilityIndex`. -/
theorem invertibilityIndex_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    invertibilityIndex A B C i =
      if i = 0 then 0
      else (invertibilityMatrix A B C i).rank - (invertibilityMatrix A B C (i - 1)).rank := by
  unfold invertibilityIndex; rfl

/-- The `0`-th invertibility index is `0`. -/
@[simp]
theorem invertibilityIndex_zero {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    invertibilityIndex A B C 0 = 0 := by
  simp [invertibilityIndex_def]

/-- Successor evaluation of `Matrix.invertibilityIndex`. -/
@[simp]
theorem invertibilityIndex_succ {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    invertibilityIndex A B C (i + 1) =
      (invertibilityMatrix A B C (i + 1)).rank - (invertibilityMatrix A B C i).rank := by
  simp [invertibilityIndex_def]

/-- The strictly proper MIMO transfer function `G(s) = C (s I - A)⁻¹ B` evaluated at `s : K`. -/
noncomputable def mimoTransferFunction {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (s : K) : Matrix (Fin m) (Fin m) K :=
  C * (s • (1 : Matrix (Fin n) (Fin n) K) - A)⁻¹ * B

/-- Definitional unfolding of `Matrix.mimoTransferFunction`. -/
theorem mimoTransferFunction_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (s : K) :
    mimoTransferFunction A B C s = C * (s • (1 : Matrix (Fin n) (Fin n) K) - A)⁻¹ * B := by
  unfold mimoTransferFunction; rfl

/-- Entrywise evaluation of `Matrix.mimoTransferFunction`. -/
@[simp, grind =]
theorem mimoTransferFunction_apply {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (s : K) (i j : Fin m) :
    mimoTransferFunction A B C s i j =
      (C * (s • (1 : Matrix (Fin n) (Fin n) K) - A)⁻¹ * B) i j := by
  simp [mimoTransferFunction_def]

/-- A square MIMO system `(A, B, C)` is invertible if there exists `s : K` away from the
spectrum of `A` at which `mimoTransferFunction A B C s` has unit determinant. -/
def IsInvertibleMimoSystem {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : Prop :=
  ∃ s : K, IsUnit (s • (1 : Matrix (Fin n) (Fin n) K) - A).det ∧
    IsUnit (mimoTransferFunction A B C s).det

/-- Definitional unfolding of `Matrix.IsInvertibleMimoSystem`. -/
theorem isInvertibleMimoSystem_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    IsInvertibleMimoSystem A B C =
      ∃ s : K, IsUnit (s • (1 : Matrix (Fin n) (Fin n) K) - A).det ∧
        IsUnit (mimoTransferFunction A B C s).det := by
  unfold IsInvertibleMimoSystem; rfl

/-- Characterization of `Matrix.IsInvertibleMimoSystem`. -/
@[simp, grind =]
theorem isInvertibleMimoSystem_iff {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    IsInvertibleMimoSystem A B C ↔
      ∃ s : K, IsUnit (s • (1 : Matrix (Fin n) (Fin n) K) - A).det ∧
        IsUnit (mimoTransferFunction A B C s).det := by
  rw [isInvertibleMimoSystem_def]

end Definitions

/-! ### Part 2: Basic Relative Degree Properties and Coordinate Invariance -/

section BasicProperties

private lemma isUnit_det_of_rank_eq_fin {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (h : M.rank = m) : IsUnit M.det := by
  have hcol : LinearIndependent K M.transpose.col :=
    linearIndependent_iff_card_eq_finrank_span.mpr
      (by rw [Fintype.card_fin]; exact h.symm.trans (Matrix.finrank_span_range_row M).symm)
  have hsurj : Function.Surjective M.transpose.mulVecLin :=
    LinearMap.injective_iff_surjective.mp (Matrix.mulVec_injective_iff.mpr hcol)
  choose B hB using fun j : Fin m ↦ hsurj (Pi.single j 1)
  have hmul : M.transpose * Matrix.of (fun r c ↦ B c r) = 1 := by
    ext r c
    have hc := congr_fun (hB c) r
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, Pi.single_apply, mul_comm] using hc
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_transpose M, ← Matrix.det_mul, hmul,
    Matrix.det_one])

/-- If `0 < n` and the first invertibility index equals `m`, then `(A, B, C)` has regular
relative degree `(1, ..., 1)`. -/
theorem hasRegularRelativeDegree_of_invertibilityIndex_one {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n) (hidx : invertibilityIndex A B C 1 = m) :
    HasRegularRelativeDegreeWith A B C (fun _ ↦ 1) := by
  rw [invertibilityIndex_succ, invertibilityMatrix_zero, Matrix.rank_zero, Nat.sub_zero] at hidx
  have hreindex :
      (invertibilityMatrix A B C 1).reindex (Equiv.uniqueProd (Fin m) (Fin 1))
        (Equiv.uniqueProd (Fin m) (Fin 1)) = mimoCouplingMatrix A B C (fun _ ↦ 1) := by
    ext i j
    simp [invertibilityMatrix_apply, mimoCouplingMatrix_apply]
  have hrank : (mimoCouplingMatrix A B C (fun _ ↦ 1)).rank = m := by
    rw [← hreindex, Matrix.rank_reindex]; exact hidx
  have hunit : IsUnit (mimoCouplingMatrix A B C (fun _ ↦ 1)).det :=
    isUnit_det_of_rank_eq_fin _ hrank
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff]
  refine ⟨fun i ↦ ?_, hunit⟩
  rw [hasMimoRowRelativeDegree_iff]
  refine ⟨le_rfl, hn, fun j hj ↦ by dsimp at hj; omega, fun hrow0 ↦ ?_⟩
  have hdet0 : (mimoCouplingMatrix A B C (fun _ ↦ 1)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by
      simpa [mimoCouplingMatrix_apply] using congr_fun hrow0 j
  exact hunit.ne_zero hdet0

private lemma conj_pow {n : ℕ} {K : Type*} [CommRing K]
    (A Tx : Matrix (Fin n) (Fin n) K) (hTx : IsUnit Tx.det) (k : ℕ) :
    (Tx * A * Tx⁻¹) ^ k = Tx * A ^ k * Tx⁻¹ := by
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv Tx hTx]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (Tx * A ^ k * Tx⁻¹) * (Tx * A * Tx⁻¹) =
          Tx * A ^ k * (Tx⁻¹ * Tx) * A * Tx⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Tx * A ^ k * (1 : Matrix (Fin n) (Fin n) K) * A * Tx⁻¹ := by
          rw [Matrix.nonsing_inv_mul Tx hTx]
      _ = Tx * (A ^ k * A) * Tx⁻¹ := by simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma conj_markov {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (k : ℕ) :
    (C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ k * (Tx * B * Tu⁻¹) = C * A ^ k * B * Tu⁻¹ := by
  rw [conj_pow A Tx hTx k]
  calc
    (C * Tx⁻¹) * (Tx * A ^ k * Tx⁻¹) * (Tx * B * Tu⁻¹) =
        C * (Tx⁻¹ * Tx) * A ^ k * (Tx⁻¹ * Tx) * B * Tu⁻¹ := by simp only [Matrix.mul_assoc]
    _ = C * (1 : Matrix (Fin n) (Fin n) K) * A ^ k * (1 : Matrix (Fin n) (Fin n) K) * B *
          Tu⁻¹ := by rw [Matrix.nonsing_inv_mul Tx hTx]
    _ = C * A ^ k * B * Tu⁻¹ := by simp only [Matrix.mul_one, Matrix.mul_assoc]

private lemma row_mul_inv_eq_zero_iff {m : ℕ} {K : Type*} [CommRing K]
    (M Tu : Matrix (Fin m) (Fin m) K) (hTu : IsUnit Tu.det) (i : Fin m) :
    (M * Tu⁻¹) i = 0 ↔ M i = 0 := by
  constructor
  · intro h
    have hmul : (M * Tu⁻¹) * Tu = M := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Tu hTu, Matrix.mul_one]
    rw [← hmul]
    ext j
    simp only [Matrix.mul_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hl := congr_fun h l
    simp only [Matrix.mul_apply, Pi.zero_apply] at hl
    rw [hl, zero_mul]
  · intro h
    ext j
    simp only [Matrix.mul_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hl := congr_fun h l
    simp only [Pi.zero_apply] at hl
    rw [hl, zero_mul]

/-- Row relative degree is invariant under state and input coordinate transformations. -/
theorem hasMimoRowRelativeDegree_conj_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det)
    (i : Fin m) (r : ℕ) :
    HasMimoRowRelativeDegree (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (C * Tx⁻¹) i r ↔
      HasMimoRowRelativeDegree A B C i r := by
  simp only [hasMimoRowRelativeDegree_iff, conj_markov A B C Tx Tu hTx, ne_eq,
    row_mul_inv_eq_zero_iff _ Tu hTu]

/-- Vector relative degree is invariant under state and input coordinate transformations. -/
theorem hasMimoRelativeDegree_conj_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det)
    (r : Fin m → ℕ) :
    HasMimoRelativeDegree (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (C * Tx⁻¹) r ↔
      HasMimoRelativeDegree A B C r := by
  simp only [hasMimoRelativeDegree_iff, hasMimoRowRelativeDegree_conj_iff A B C Tx Tu hTx hTu]

/-- Under state and input coordinate transformations, `mimoCouplingMatrix` transforms by right
multiplication by `Tu⁻¹`. -/
theorem mimoCouplingMatrix_conj {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (r : Fin m → ℕ) :
    mimoCouplingMatrix (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (C * Tx⁻¹) r =
      mimoCouplingMatrix A B C r * Tu⁻¹ := by
  ext i j
  rw [mimoCouplingMatrix_apply, conj_markov A B C Tx Tu hTx, Matrix.mul_apply]
  rfl

/-- `HasRegularRelativeDegreeWith` is invariant under state and input coordinate
transformations. -/
theorem hasRegularRelativeDegreeWith_conj_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det)
    (r : Fin m → ℕ) :
    HasRegularRelativeDegreeWith (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (C * Tx⁻¹) r ↔
      HasRegularRelativeDegreeWith A B C r := by
  have hTu_inv : IsUnit (Tu⁻¹).det :=
    IsUnit.of_mul_eq_one Tu.det (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Tu hTu,
      Matrix.det_one])
  simp only [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_conj_iff A B C Tx Tu hTx hTu,
    mimoCouplingMatrix_conj A B C Tx Tu hTx, Matrix.det_mul]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.mul hTu_inv⟩
  rcases h with ⟨u, hu⟩
  refine IsUnit.of_mul_eq_one (Tu⁻¹.det * (u⁻¹ : Kˣ).val) ?_
  calc
    (mimoCouplingMatrix A B C r).det * (Tu⁻¹.det * (u⁻¹ : Kˣ).val) =
        ((mimoCouplingMatrix A B C r).det * Tu⁻¹.det) * (u⁻¹ : Kˣ).val := by ring
    _ = (u : K) * (u⁻¹ : Kˣ).val := by rw [hu]
    _ = 1 := u.mul_inv

/-- `HasRegularRelativeDegree` is invariant under state and input coordinate transformations. -/
theorem hasRegularRelativeDegree_conj_iff {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu : Matrix (Fin m) (Fin m) K) (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det) :
    HasRegularRelativeDegree (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (C * Tx⁻¹) ↔
      HasRegularRelativeDegree A B C := by
  simp only [hasRegularRelativeDegree_iff,
    hasRegularRelativeDegreeWith_conj_iff A B C Tx Tu hTx hTu]

end BasicProperties

/-! ### Part 3: Rank Invariance under State/Output Feedback and Complete Equivalence -/

section RankInvariance

private def feedbackSeries {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | d + 1 => ∑ j ∈ Finset.range (d + 1), Kf * A ^ j * B * feedbackSeries A B Kf (d - j)

private lemma add_mul_pow_mul_eq_sum_feedbackSeries {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    (A + B * Kf) ^ k * B =
      ∑ j ∈ Finset.range (k + 1), A ^ j * B * feedbackSeries A B Kf (k - j) := by
  induction k with
  | zero => simp [feedbackSeries]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.add_mul, Matrix.mul_sum (M := A)]
    conv_rhs =>
      rw [Finset.sum_range_succ' (n := k + 1), Nat.sub_zero, pow_zero, Matrix.one_mul]
    have hsum1 :
        (∑ j ∈ Finset.range (k + 1), A * (A ^ j * B * feedbackSeries A B Kf (k - j))) =
        ∑ j ∈ Finset.range (k + 1),
          A ^ (j + 1) * B * feedbackSeries A B Kf (k + 1 - (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ',
        show k + 1 - (j + 1) = k - j by omega]
    have hsum2 :
        (B * Kf) * (∑ j ∈ Finset.range (k + 1), A ^ j * B * feedbackSeries A B Kf (k - j)) =
        B * feedbackSeries A B Kf (k + 1) := by
      simp only [feedbackSeries]
      rw [Matrix.mul_sum (M := B * Kf), Matrix.mul_sum (M := B)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.mul_assoc]
    exact congrArg₂ (· + ·) hsum1 hsum2

private lemma markov_add_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    C * (A + B * Kf) ^ k * B =
      ∑ j ∈ Finset.range (k + 1), (C * A ^ j * B) * feedbackSeries A B Kf (k - j) := by
  rw [Matrix.mul_assoc, add_mul_pow_mul_eq_sum_feedbackSeries, Matrix.mul_sum (M := C)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_assoc]

private def feedbackUpperTriangular {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    Matrix (Fin i × Fin m) (Fin i × Fin m) K :=
  Matrix.of fun p q ↦
    if p.1.val ≤ q.1.val then feedbackSeries A B Kf (q.1.val - p.1.val) p.2 q.2 else 0

private lemma val_finProdFinEquiv_symm {i m : ℕ} (x : Fin (i * m)) :
    (x : ℕ) = (finProdFinEquiv.symm x).1.val * m + (finProdFinEquiv.symm x).2.val := by
  have h : (finProdFinEquiv (finProdFinEquiv.symm x) : ℕ) = x.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply x)
  rw [← h]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  ring

private lemma isUnit_det_feedbackUpperTriangular {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    IsUnit (feedbackUpperTriangular A B Kf i).det := by
  let U := (feedbackUpperTriangular A B Kf i).reindex finProdFinEquiv finProdFinEquiv
  have htri : U.BlockTriangular id := by
    intro x y hlt
    change feedbackUpperTriangular A B Kf i
      (finProdFinEquiv.symm x) (finProdFinEquiv.symm y) = 0
    simp only [feedbackUpperTriangular, Matrix.of_apply]
    have hlt_val : (finProdFinEquiv.symm y).1.val * m + (finProdFinEquiv.symm y).2.val <
        (finProdFinEquiv.symm x).1.val * m + (finProdFinEquiv.symm x).2.val := by
      rw [← val_finProdFinEquiv_symm y, ← val_finProdFinEquiv_symm x]
      exact hlt
    have hy2 := (finProdFinEquiv.symm y).2.isLt
    have hx2 := (finProdFinEquiv.symm x).2.isLt
    split_ifs with hle
    · have heq1 : (finProdFinEquiv.symm y).1.val = (finProdFinEquiv.symm x).1.val := by nlinarith
      have hne2 : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := by
        intro heq2
        have hlt2 : (finProdFinEquiv.symm y).2.val < (finProdFinEquiv.symm x).2.val := by nlinarith
        exact lt_irrefl _ (heq2 ▸ hlt2)
      rw [heq1, Nat.sub_self, feedbackSeries, Matrix.one_apply_ne hne2]
    · rfl
  have hdet1 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    change feedbackUpperTriangular A B Kf i
      (finProdFinEquiv.symm x) (finProdFinEquiv.symm x) = 1
    simp [feedbackUpperTriangular, feedbackSeries]
  have hdet_eq : U.det = (feedbackUpperTriangular A B Kf i).det :=
    Matrix.det_reindex_self finProdFinEquiv _
  rw [← hdet_eq, hdet1]
  exact isUnit_one

private lemma outputControllabilityMatrix_add_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    outputControllabilityMatrix (A + B * Kf) B C i =
      outputControllabilityMatrix A B C i * feedbackUpperTriangular A B Kf i := by
  ext a p
  rw [outputControllabilityMatrix_apply, markov_add_mul_left, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hsplit :
      (∑ q : Fin i, ∑ c : Fin m,
        outputControllabilityMatrix A B C i a (q, c) *
          feedbackUpperTriangular A B Kf i (q, c) p) =
      ∑ q : Fin i,
        if q.val ≤ p.1.val then
          ((C * A ^ q.val * B) * feedbackSeries A B Kf (p.1.val - q.val)) a p.2
        else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [outputControllabilityMatrix_apply, feedbackUpperTriangular, Matrix.of_apply]
    split_ifs with hle
    · rw [Matrix.mul_apply]
    · simp only [mul_zero, Finset.sum_const_zero]
  rw [hsplit, ← Finset.sum_filter]
  have hbij :
      (∑ q ∈ Finset.univ.filter (fun q : Fin i ↦ q.val ≤ p.1.val),
        ((C * A ^ q.val * B) * feedbackSeries A B Kf (p.1.val - q.val)) a p.2) =
      ∑ j ∈ Finset.range (p.1.val + 1),
        ((C * A ^ j * B) * feedbackSeries A B Kf (p.1.val - j)) a p.2 := by
    refine Finset.sum_nbij Fin.val (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ Fin.ext h)
      (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_range.mpr (by omega)
    · have hj' : j ≤ p.1.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨⟨j, lt_of_le_of_lt hj' p.1.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  rw [hbij, Matrix.sum_apply]

private lemma invertibilityMatrix_add_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    invertibilityMatrix (A + B * Kf) B C i =
      invertibilityMatrix A B C i * feedbackUpperTriangular A B Kf i := by
  ext p q'
  rw [invertibilityMatrix_apply,
    Matrix.mul_apply (M := invertibilityMatrix A B C i) (N := feedbackUpperTriangular A B Kf i),
    Fintype.sum_prod_type]
  have hinner :
      (∑ q : Fin i, ∑ c : Fin m,
        invertibilityMatrix A B C i p (q, c) * feedbackUpperTriangular A B Kf i (q, c) q') =
      ∑ q : Fin i,
        if i - 1 ≤ p.1.val + q.val ∧ q.val ≤ q'.1.val then
          ((C * A ^ (p.1.val + q.val + 1 - i) * B) *
            feedbackSeries A B Kf (q'.1.val - q.val)) p.2 q'.2
        else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [invertibilityMatrix_apply, feedbackUpperTriangular, Matrix.of_apply]
    by_cases h1 : p.1.val + q.val < i - 1
    · have hnot : ¬(i - 1 ≤ p.1.val + q.val ∧ q.val ≤ q'.1.val) := by omega
      simp only [h1, hnot, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · by_cases h2 : q.val ≤ q'.1.val
      · have hyes : i - 1 ≤ p.1.val + q.val ∧ q.val ≤ q'.1.val := by omega
        simp only [h1, h2, hyes, ↓reduceIte, Matrix.mul_apply, and_self]
      · simp only [h1, h2, ↓reduceIte, and_false, mul_zero, Finset.sum_const_zero]
  rw [hinner, ← Finset.sum_filter]
  split_ifs with hlt
  · symm
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    omega
  · rw [markov_add_mul_left, Matrix.sum_apply]
    symm
    set k := p.1.val + q'.1.val + 1 - i
    refine Finset.sum_nbij (fun q : Fin i ↦ p.1.val + q.val + 1 - i)
      (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_) (fun u hu ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_range.mpr (by omega)
    · have hq₁' := (Finset.mem_filter.mp hq₁).2
      have hq₂' := (Finset.mem_filter.mp hq₂).2
      dsimp at h
      exact Fin.ext (by omega)
    · have hu' : u ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      let qval := u + i - 1 - p.1.val
      have hq_lt : qval < i := by omega
      exact ⟨⟨qval, hq_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [qval]; omega⟩,
        by dsimp [qval]; omega⟩
    · have hq' := (Finset.mem_filter.mp hq).2
      exact congrArg
        (fun d ↦ ((C * A ^ (p.1.val + q.val + 1 - i) * B) * feedbackSeries A B Kf d) p.2 q'.2)
        (by dsimp [k]; omega)

/-- The rank of `invertibilityMatrix A B C i` is invariant under state feedback
`A ↦ A + B * Kf`. -/
theorem rank_invertibilityMatrix_add_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    (invertibilityMatrix (A + B * Kf) B C i).rank = (invertibilityMatrix A B C i).rank := by
  rw [invertibilityMatrix_add_mul_left]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_feedbackUpperTriangular A B Kf i)

/-- The rank of `outputControllabilityMatrix A B C i` is invariant under state feedback
`A ↦ A + B * Kf`. -/
theorem rank_outputControllabilityMatrix_add_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Kf : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    (outputControllabilityMatrix (A + B * Kf) B C i).rank =
      (outputControllabilityMatrix A B C i).rank := by
  rw [outputControllabilityMatrix_add_mul_left]
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_feedbackUpperTriangular A B Kf i)

private lemma transpose_invertibilityMatrix {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    (invertibilityMatrix A B C i)ᵀ = invertibilityMatrix Aᵀ Cᵀ Bᵀ i := by
  ext p q
  simp only [Matrix.transpose_apply, invertibilityMatrix_apply, Nat.add_comm q.1.val p.1.val]
  split_ifs with hlt
  · rfl
  · have htr :
        ((C * A ^ (p.1.val + q.1.val + 1 - i) * B)ᵀ) p.2 q.2 =
          (C * A ^ (p.1.val + q.1.val + 1 - i) * B) q.2 p.2 := rfl
    rw [← htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_pow,
      Matrix.mul_assoc]

/-- The rank of `invertibilityMatrix A B C i` is invariant under output injection
`A ↦ A + L * C`. -/
theorem rank_invertibilityMatrix_add_mul_right {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    (invertibilityMatrix (A + L * C) B C i).rank = (invertibilityMatrix A B C i).rank := by
  rw [← Matrix.rank_transpose (invertibilityMatrix (A + L * C) B C i),
    transpose_invertibilityMatrix, Matrix.transpose_add, Matrix.transpose_mul,
    rank_invertibilityMatrix_add_mul_left, ← transpose_invertibilityMatrix,
    Matrix.rank_transpose]

private def blockDiagRepeat {m : ℕ} {K : Type*} [Zero K]
    (M : Matrix (Fin m) (Fin m) K) (i : ℕ) :
    Matrix (Fin i × Fin m) (Fin i × Fin m) K :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0

private lemma isUnit_det_blockDiagRepeat {m : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) (i : ℕ) :
    IsUnit (blockDiagRepeat M i).det := by
  have hmul : blockDiagRepeat M i * blockDiagRepeat M⁻¹ i = 1 := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRepeat, Matrix.of_apply,
      Matrix.one_apply, Prod.ext_iff]
    by_cases hpq : p₁ = q₁
    · subst hpq
      simp only [true_and]
      rw [Finset.sum_eq_single p₁]
      · simp only [↓reduceIte, ← Matrix.mul_apply, Matrix.mul_nonsing_inv M hM, Matrix.one_apply]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
    · simp only [hpq, ↓reduceIte, false_and]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h1 h2
      · exact absurd (h1.trans h2) hpq
      · simp
      · simp
      · simp
  exact IsUnit.of_mul_eq_one (blockDiagRepeat M⁻¹ i).det
    (by rw [← Matrix.det_mul, hmul, Matrix.det_one])

/-- The rank of `invertibilityMatrix A B C i` is invariant under complete equivalence
`(A, B, C) ↦ (Tx * A * Tx⁻¹, Tx * B * Tu⁻¹, Ty * C * Tx⁻¹)`. -/
theorem rank_invertibilityMatrix_equiv {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu Ty : Matrix (Fin m) (Fin m) K)
    (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det) (hTy : IsUnit Ty.det) (i : ℕ) :
    (invertibilityMatrix (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (Ty * C * Tx⁻¹) i).rank =
      (invertibilityMatrix A B C i).rank := by
  have hTu_inv : IsUnit (Tu⁻¹).det :=
    IsUnit.of_mul_eq_one Tu.det (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Tu hTu,
      Matrix.det_one])
  have hmat :
      invertibilityMatrix (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (Ty * C * Tx⁻¹) i =
        blockDiagRepeat Ty i * invertibilityMatrix A B C i * blockDiagRepeat Tu⁻¹ i := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    have hmark :
        (Ty * C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ (p₁.val + q₁.val + 1 - i) * (Tx * B * Tu⁻¹) =
          Ty * (C * A ^ (p₁.val + q₁.val + 1 - i) * B) * Tu⁻¹ := by
      calc
        (Ty * C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ (p₁.val + q₁.val + 1 - i) * (Tx * B * Tu⁻¹) =
            Ty * ((C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ (p₁.val + q₁.val + 1 - i) *
              (Tx * B * Tu⁻¹)) := by
          simp only [Matrix.mul_assoc]
        _ = Ty * (C * A ^ (p₁.val + q₁.val + 1 - i) * B * Tu⁻¹) := by
          rw [conj_markov A B C Tx Tu hTx]
        _ = Ty * (C * A ^ (p₁.val + q₁.val + 1 - i) * B) * Tu⁻¹ := by
          simp only [Matrix.mul_assoc]
    rw [invertibilityMatrix_apply,
      Matrix.mul_apply (M := blockDiagRepeat Ty i * invertibilityMatrix A B C i)
        (N := blockDiagRepeat Tu⁻¹ i),
      Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single q₁]
    · have hinner :
          (∑ x : Fin m,
            (blockDiagRepeat Ty i * invertibilityMatrix A B C i) (p₁, p₂) (q₁, x) *
              blockDiagRepeat Tu⁻¹ i (q₁, x) (q₁, q₂)) =
          ∑ x : Fin m, (∑ x₂ : Fin m, Ty p₂ x₂ *
            if p₁.val + q₁.val < i - 1 then 0 else (C * A ^ (p₁.val + q₁.val + 1 - i) * B) x₂ x) *
            Tu⁻¹ x q₂ := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hbr : blockDiagRepeat Tu⁻¹ i (q₁, x) (q₁, q₂) = Tu⁻¹ x q₂ := by
          simp [blockDiagRepeat]
        rw [hbr]
        congr 1
        rw [Matrix.mul_apply (M := blockDiagRepeat Ty i) (N := invertibilityMatrix A B C i),
          Fintype.sum_prod_type, Finset.sum_eq_single p₁]
        · refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          simp [blockDiagRepeat, invertibilityMatrix_apply]
        · intro x₁ _ hx₁
          refine Finset.sum_eq_zero fun x₂ _ ↦ ?_
          simp [blockDiagRepeat, hx₁.symm]
        · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
      rw [hinner]
      split_ifs with hlt
      · simp only [mul_zero, zero_mul, Finset.sum_const_zero]
      · rw [hmark]; rfl
    · intro r _ hr
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [blockDiagRepeat, hr]
    · intro hmem; exact absurd (Finset.mem_univ q₁) hmem
  rw [hmat,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_blockDiagRepeat Tu⁻¹ hTu_inv i),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_blockDiagRepeat Ty hTy i)]

/-- The rank of `outputControllabilityMatrix A B C i` is invariant under complete equivalence
`(A, B, C) ↦ (Tx * A * Tx⁻¹, Tx * B * Tu⁻¹, Ty * C * Tx⁻¹)`. -/
theorem rank_outputControllabilityMatrix_equiv {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (Tx : Matrix (Fin n) (Fin n) K)
    (Tu Ty : Matrix (Fin m) (Fin m) K)
    (hTx : IsUnit Tx.det) (hTu : IsUnit Tu.det) (hTy : IsUnit Ty.det) (i : ℕ) :
    (outputControllabilityMatrix (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (Ty * C * Tx⁻¹) i).rank =
      (outputControllabilityMatrix A B C i).rank := by
  have hTu_inv : IsUnit (Tu⁻¹).det :=
    IsUnit.of_mul_eq_one Tu.det (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul Tu hTu,
      Matrix.det_one])
  have hmat :
      outputControllabilityMatrix (Tx * A * Tx⁻¹) (Tx * B * Tu⁻¹) (Ty * C * Tx⁻¹) i =
        Ty * outputControllabilityMatrix A B C i * blockDiagRepeat Tu⁻¹ i := by
    ext a ⟨q₁, q₂⟩
    have hmark :
        (Ty * C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ q₁.val * (Tx * B * Tu⁻¹) =
          Ty * (C * A ^ q₁.val * B) * Tu⁻¹ := by
      calc
        (Ty * C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ q₁.val * (Tx * B * Tu⁻¹) =
            Ty * ((C * Tx⁻¹) * (Tx * A * Tx⁻¹) ^ q₁.val * (Tx * B * Tu⁻¹)) := by
          simp only [Matrix.mul_assoc]
        _ = Ty * (C * A ^ q₁.val * B * Tu⁻¹) := by rw [conj_markov A B C Tx Tu hTx]
        _ = Ty * (C * A ^ q₁.val * B) * Tu⁻¹ := by simp only [Matrix.mul_assoc]
    rw [outputControllabilityMatrix_apply, hmark]
    calc
      (Ty * (C * A ^ q₁.val * B) * Tu⁻¹) a q₂ =
          ∑ c : Fin m, (∑ x : Fin m, Ty a x * (C * A ^ q₁.val * B) x c) * Tu⁻¹ c q₂ := rfl
      _ = (Ty * outputControllabilityMatrix A B C i * blockDiagRepeat Tu⁻¹ i) a (q₁, q₂) := by
        rw [Matrix.mul_apply (M := Ty * outputControllabilityMatrix A B C i)
          (N := blockDiagRepeat Tu⁻¹ i), Fintype.sum_prod_type, Finset.sum_eq_single q₁]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hbr : blockDiagRepeat Tu⁻¹ i (q₁, c) (q₁, q₂) = Tu⁻¹ c q₂ := by
            simp [blockDiagRepeat]
          rw [hbr]
          congr 1
        · intro x' _ hx'
          refine Finset.sum_eq_zero fun c _ ↦ ?_
          simp [blockDiagRepeat, hx']
        · intro hmem; exact absurd (Finset.mem_univ q₁) hmem
  rw [hmat,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_blockDiagRepeat Tu⁻¹ hTu_inv i),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hTy]

end RankInvariance

/-! ### Part 4: Base-Case and Sharpness Witnesses over `ℚ` -/

section Witnesses

private def witnessRegularA : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def witnessRegularB : Matrix (Fin 2) (Fin 2) ℚ := 1

private def witnessRegularC : Matrix (Fin 2) (Fin 2) ℚ := 1

/-- Base-case witness: a `2 × 2` rational LTI system with regular relative degree `(1, 1)`. -/
theorem exists_hasRegularRelativeDegree_fin_two_rat :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ), HasRegularRelativeDegree A B C := by
  refine ⟨witnessRegularA, witnessRegularB, witnessRegularC, fun _ ↦ 1, ?_⟩
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff]
  have hcb : witnessRegularC * witnessRegularA ^ 0 * witnessRegularB = 1 := by
    simp [witnessRegularB, witnessRegularC]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hasMimoRowRelativeDegree_iff]
    refine ⟨le_rfl, by omega, fun j hj ↦ by dsimp at hj; omega, fun hrow0 ↦ ?_⟩
    have hi := congr_fun hrow0 i
    simp only [Nat.sub_self, hcb, Matrix.one_apply_eq, Pi.zero_apply, one_ne_zero] at hi
  · have hcoupl : mimoCouplingMatrix witnessRegularA witnessRegularB witnessRegularC (fun _ ↦ 1) =
        1 := by
      ext i j
      rw [mimoCouplingMatrix_apply]
      simp only [Nat.sub_self, hcb]
    rw [hcoupl, Matrix.det_one]
    exact isUnit_one

private def witnessSingularB : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private lemma witnessSingularB_col_one (k : ℕ) (i : Fin 2) :
    (witnessRegularA ^ k * witnessSingularB) i 1 = 0 := by
  induction k generalizing i with
  | zero => simp [witnessSingularB]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [ih l, mul_zero]

/-- Sharpness witness: a `2 × 2` rational LTI system that fails to have regular relative degree
under every output transformation `Ty`. -/
theorem exists_not_hasRegularRelativeDegree_mul_left_fin_two_rat :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℚ),
      ∀ Ty : Matrix (Fin 2) (Fin 2) ℚ, ¬ HasRegularRelativeDegree A B (Ty * C) := by
  refine ⟨witnessRegularA, witnessSingularB, witnessRegularC, fun Ty hreg ↦ ?_⟩
  rw [hasRegularRelativeDegree_iff] at hreg
  rcases hreg with ⟨r, _, hdet⟩
  have hcol1 : ∀ i : Fin 2,
      mimoCouplingMatrix witnessRegularA witnessSingularB (Ty * witnessRegularC) r i 1 = 0 := by
    intro i
    rw [mimoCouplingMatrix_apply, witnessRegularC, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [witnessSingularB_col_one (r i - 1) l, mul_zero]
  have hdet0 :
      (mimoCouplingMatrix witnessRegularA witnessSingularB (Ty * witnessRegularC) r).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 1 hcol1
  exact hdet.ne_zero hdet0

end Witnesses

end Matrix
end
