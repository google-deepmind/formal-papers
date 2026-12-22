module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith

/-!
# Countable-Outcome Hilbert-Space Quantum Measurements

This module formalizes general discrete and countable-outcome quantum measurements (Kraus operator
families) on complex inner product spaces, their Born-rule probability distributions, the
non-eigenstate measurement condition, and orthogonal projective measurements:

1. **Operator Born probabilities**:
   - `bornProbOp`: the Born probability `‖X ψ‖²` associated with a bounded linear measurement
     operator `X : H →L[ℂ] H` acting on a vector `ψ : H`, together with nonnegativity and
     inner-product representations via the Hilbert-space adjoint (`bornProbOp_eq_inner_adjoint`)
     and via symmetric operators (`bornProbOp_eq_inner_selfAdjoint`).
2. **Discrete and countable-outcome Hilbert-space measurements**:
   - `HilbertMeasurement`: a family `op : ι → (H →L[ℂ] H)` of bounded linear measurement operators
     satisfying summability and the completeness relation `∑' x, ‖op x ψ‖² = ‖ψ‖²` for every
     vector `ψ : H`, along with the finite-outcome constructor `HilbertMeasurement.ofFintype`,
     Hermiticity (`HilbertMeasurement.IsHermitian`), Born-probability normalization theorems, and
     the induced Born probability mass function `HilbertMeasurement.bornPMF`.
3. **Non-eigenstate condition and projective measurements**:
   - `IsNonEigenstateMeasurement`: the condition that `M.op x ψ ≠ c • ψ` for every outcome `x` and
     every nonzero scalar `c ∈ ℂ`, together with unit-probability concentration on unit-modulus
     eigenstates (`bornProbOp_eq_one_of_unit_eigenstate`,
     `bornProbOp_other_eq_zero_of_bornProbOp_eq_one`,
     `bornProbOp_other_eq_zero_of_unit_eigenstate`).
   - `IsOrthogonalProjection` and `HilbertMeasurement.IsProjective`: symmetric idempotent bounded
     operators, their Pythagorean norm decomposition, fixed-vector characterization of unit Born
     probability and nonzero-eigenvalue eigenstates, and the projective characterization
     `IsNonEigenstateMeasurement M ψ ↔ ∀ x, bornProbOp (M.op x) ψ < 1`.
4. **Non-vacuity witnesses**:
   - `exists_isProjective_hilbertMeasurement` and `exists_not_isProjective_hilbertMeasurement`:
     concrete two-outcome projective and Hermitian non-projective measurements on a nontrivial
     complex Hilbert space.

All results are proved under standard Lean axioms.

## Main declarations

- `QuantumInformation.bornProbOp`, `QuantumInformation.bornProbOp_eq_inner_adjoint`,
  `QuantumInformation.bornProbOp_eq_inner_selfAdjoint`
- `QuantumInformation.HilbertMeasurement`, `QuantumInformation.HilbertMeasurement.ofFintype`,
  `QuantumInformation.HilbertMeasurement.IsHermitian`,
  `QuantumInformation.HilbertMeasurement.bornPMF`
- `QuantumInformation.tsum_bornProbOp_eq_one`, `QuantumInformation.sum_bornProbOp_eq_one`,
  `QuantumInformation.bornProbOp_le_one`
- `QuantumInformation.IsNonEigenstateMeasurement`,
  `QuantumInformation.bornProbOp_eq_one_of_unit_eigenstate`,
  `QuantumInformation.bornProbOp_other_eq_zero_of_unit_eigenstate`
- `QuantumInformation.IsOrthogonalProjection`,
  `QuantumInformation.HilbertMeasurement.IsProjective`,
  `QuantumInformation.IsOrthogonalProjection.norm_sq_eq_add_norm_sq_sub`,
  `QuantumInformation.IsOrthogonalProjection.bornProbOp_eq_one_iff`,
  `HilbertMeasurement.IsProjective.isNonEigenstateMeasurement_iff_bornProbOp_lt_one`
- `QuantumInformation.exists_isProjective_hilbertMeasurement`,
  `QuantumInformation.exists_not_isProjective_hilbertMeasurement`

## References

* Liam P. McGuinness, *Genuine certifiable randomness from a black-box*, arXiv:2603.00401 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

/-! ### 1. Operator Born probability -/

section BornProbOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator Born probability `‖X ψ‖²` associated with a bounded linear measurement operator
`X : H →L[ℂ] H` acting on a state vector `ψ : H`. -/
def bornProbOp (X : H →L[ℂ] H) (ψ : H) : ℝ :=
  ‖X ψ‖ ^ 2

/-- Function-level definitional expansion of `bornProbOp`. -/
theorem bornProbOp_def (X : H →L[ℂ] H) :
    bornProbOp X = fun ψ : H ↦ ‖X ψ‖ ^ 2 := by
  rfl

/-- Evaluation lemma for `bornProbOp`. -/
@[simp, grind =]
theorem bornProbOp_apply (X : H →L[ℂ] H) (ψ : H) :
    bornProbOp X ψ = ‖X ψ‖ ^ 2 := by
  rfl

/-- The operator Born probability is always nonnegative. -/
theorem bornProbOp_nonneg (X : H →L[ℂ] H) (ψ : H) :
    0 ≤ bornProbOp X ψ := by
  exact sq_nonneg ‖X ψ‖

/-- In a complete complex Hilbert space, the operator Born probability equals the inner product
`⟪ψ, X† (X ψ)⟫_ℂ`. -/
theorem bornProbOp_eq_inner_adjoint [CompleteSpace H] (X : H →L[ℂ] H) (ψ : H) :
    (bornProbOp X ψ : ℂ) = ⟪ψ, (ContinuousLinearMap.adjoint X) (X ψ)⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, bornProbOp_apply]
  norm_cast

/-- For a symmetric bounded operator `X`, the operator Born probability equals `⟪ψ, X (X ψ)⟫_ℂ`. -/
theorem bornProbOp_eq_inner_selfAdjoint (X : H →L[ℂ] H)
    (hX : ∀ u v : H, ⟪X u, v⟫_ℂ = ⟪u, X v⟫_ℂ) (ψ : H) :
    (bornProbOp X ψ : ℂ) = ⟪ψ, X (X ψ)⟫_ℂ := by
  rw [← hX ψ (X ψ), inner_self_eq_norm_sq_to_K, bornProbOp_apply]
  norm_cast

end BornProbOp

/-! ### 2. Countable and discrete Hilbert-space measurements -/

/-- A discrete- or countable-outcome quantum measurement on a complex inner product space `H`
indexed by `ι`, given by a family of bounded linear Kraus operators `op x : H →L[ℂ] H` whose
squared norms are summable and satisfy the completeness relation `∑' x, ‖op x ψ‖² = ‖ψ‖²`. -/
structure HilbertMeasurement (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The measurement operator `X_x` associated with outcome `x`. -/
  op : ι → (H →L[ℂ] H)
  /-- Summability of the Born outcome weights `‖op x ψ‖²` for every vector `ψ`. -/
  summable_sq : ∀ ψ : H, Summable (fun x : ι ↦ ‖op x ψ‖ ^ 2)
  /-- Completeness relation `∑' x, ‖op x ψ‖² = ‖ψ‖²` for every vector `ψ`. -/
  complete : ∀ ψ : H, ∑' x : ι, ‖op x ψ‖ ^ 2 = ‖ψ‖ ^ 2

section HilbertMeasurementAPI

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Construct a `HilbertMeasurement` on a finite outcome type `ι` from finite-sum completeness. -/
def HilbertMeasurement.ofFintype [Fintype ι] (op : ι → (H →L[ℂ] H))
    (hcomplete : ∀ ψ : H, ∑ x : ι, ‖op x ψ‖ ^ 2 = ‖ψ‖ ^ 2) :
    HilbertMeasurement ι H where
  op := op
  summable_sq ψ := (hasSum_fintype (fun x : ι ↦ ‖op x ψ‖ ^ 2)).summable
  complete ψ := by rw [tsum_fintype, hcomplete ψ]

/-- Evaluation of the operator family of `HilbertMeasurement.ofFintype`. -/
@[simp, grind =]
theorem HilbertMeasurement.ofFintype_op [Fintype ι] (op : ι → (H →L[ℂ] H))
    (hcomplete : ∀ ψ : H, ∑ x : ι, ‖op x ψ‖ ^ 2 = ‖ψ‖ ^ 2) (x : ι) :
    (HilbertMeasurement.ofFintype op hcomplete).op x = op x := by
  rfl

/-- A `HilbertMeasurement` is Hermitian if each of its measurement operators is symmetric with
respect to the complex inner product. -/
def HilbertMeasurement.IsHermitian (M : HilbertMeasurement ι H) : Prop :=
  ∀ (x : ι) (u v : H), ⟪M.op x u, v⟫_ℂ = ⟪u, M.op x v⟫_ℂ

/-- Definitional equality for `HilbertMeasurement.IsHermitian`. -/
theorem HilbertMeasurement.isHermitian_def (M : HilbertMeasurement ι H) :
    M.IsHermitian = (∀ (x : ι) (u v : H), ⟪M.op x u, v⟫_ℂ = ⟪u, M.op x v⟫_ℂ) := by
  rfl

/-- Unfolding characterization of `HilbertMeasurement.IsHermitian`. -/
theorem HilbertMeasurement.isHermitian_iff (M : HilbertMeasurement ι H) :
    M.IsHermitian ↔ ∀ (x : ι) (u v : H), ⟪M.op x u, v⟫_ℂ = ⟪u, M.op x v⟫_ℂ := by
  rfl

/-- For any vector `ψ`, the family of operator Born probabilities `bornProbOp (M.op x) ψ` is
summable. -/
theorem summable_bornProbOp (M : HilbertMeasurement ι H) (ψ : H) :
    Summable (fun x : ι ↦ bornProbOp (M.op x) ψ) := by
  exact M.summable_sq ψ

/-- For any vector `ψ`, the operator Born probabilities sum to `‖ψ‖²`. -/
theorem tsum_bornProbOp_eq_norm_sq (M : HilbertMeasurement ι H) (ψ : H) :
    ∑' x : ι, bornProbOp (M.op x) ψ = ‖ψ‖ ^ 2 := by
  exact M.complete ψ

/-- For any normalized quantum state `ψ`, the operator Born probabilities sum to `1`. -/
theorem tsum_bornProbOp_eq_one (M : HilbertMeasurement ι H) {ψ : H} (hψ : IsNormalizedState ψ) :
    ∑' x : ι, bornProbOp (M.op x) ψ = 1 := by
  rw [tsum_bornProbOp_eq_norm_sq, (isNormalizedState_iff ψ).mp hψ, one_pow]

/-- On a finite outcome type, the operator Born probabilities sum to `‖ψ‖²`. -/
theorem sum_bornProbOp_eq_norm_sq [Fintype ι] (M : HilbertMeasurement ι H) (ψ : H) :
    ∑ x : ι, bornProbOp (M.op x) ψ = ‖ψ‖ ^ 2 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional ι), tsum_bornProbOp_eq_norm_sq]

/-- On a finite outcome type, the operator Born probabilities on a normalized state sum to `1`. -/
theorem sum_bornProbOp_eq_one [Fintype ι] (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) :
    ∑ x : ι, bornProbOp (M.op x) ψ = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional ι), tsum_bornProbOp_eq_one M hψ]

/-- Each operator Born probability of a measurement on a normalized state is at most `1`. -/
theorem bornProbOp_le_one (M : HilbertMeasurement ι H) {ψ : H} (hψ : IsNormalizedState ψ)
    (x : ι) :
    bornProbOp (M.op x) ψ ≤ 1 := by
  rw [← tsum_bornProbOp_eq_one M hψ]
  exact le_hasSum (summable_bornProbOp M ψ).hasSum x (fun y _ ↦ bornProbOp_nonneg (M.op y) ψ)

/-- The Born-rule probability mass function on outcomes `ι` induced by a `HilbertMeasurement`
acting on a normalized state `ψ`. -/
noncomputable def HilbertMeasurement.bornPMF (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) : PMF ι :=
  ⟨fun x ↦ ENNReal.ofReal (bornProbOp (M.op x) ψ), by
    have htsum : ∑' x : ι, ENNReal.ofReal (bornProbOp (M.op x) ψ) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ bornProbOp_nonneg (M.op x) ψ)
        (summable_bornProbOp M ψ), tsum_bornProbOp_eq_one M hψ, ENNReal.ofReal_one]
    simpa only [htsum] using
      (CompleteLattice.summable
        (f := fun x : ι ↦ ENNReal.ofReal (bornProbOp (M.op x) ψ))).hasSum⟩

/-- Evaluation lemma for `HilbertMeasurement.bornPMF`. -/
@[simp, grind =]
theorem HilbertMeasurement.bornPMF_apply (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) (x : ι) :
    M.bornPMF hψ x = ENNReal.ofReal (bornProbOp (M.op x) ψ) := by
  rfl

/-- Real-valued probability mass of outcome `x` under `HilbertMeasurement.bornPMF`. -/
theorem HilbertMeasurement.toReal_bornPMF_apply (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) (x : ι) :
    (M.bornPMF hψ x).toReal = bornProbOp (M.op x) ψ := by
  rw [HilbertMeasurement.bornPMF_apply, ENNReal.toReal_ofReal (bornProbOp_nonneg (M.op x) ψ)]

/-! ### 3. Non-eigenstate condition and projective measurements -/

/-- Non-eigenstate measurement condition: for every outcome `x` and every nonzero complex scalar
`c ≠ 0`, `M.op x ψ ≠ c • ψ`. -/
def IsNonEigenstateMeasurement (M : HilbertMeasurement ι H) (ψ : H) : Prop :=
  ∀ x : ι, ∀ c : ℂ, c ≠ 0 → M.op x ψ ≠ c • ψ

/-- Definitional equality for `IsNonEigenstateMeasurement`. -/
theorem isNonEigenstateMeasurement_def (M : HilbertMeasurement ι H) (ψ : H) :
    IsNonEigenstateMeasurement M ψ = (∀ x : ι, ∀ c : ℂ, c ≠ 0 → M.op x ψ ≠ c • ψ) := by
  rfl

/-- Unfolding characterization of `IsNonEigenstateMeasurement`. -/
theorem isNonEigenstateMeasurement_iff (M : HilbertMeasurement ι H) (ψ : H) :
    IsNonEigenstateMeasurement M ψ ↔ ∀ x : ι, ∀ c : ℂ, c ≠ 0 → M.op x ψ ≠ c • ψ := by
  rfl

/-- If a normalized state `ψ` is an eigenstate of `M.op x` with unit-modulus eigenvalue `c`,
then outcome `x` occurs with Born probability `1`. -/
theorem bornProbOp_eq_one_of_unit_eigenstate (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) (x : ι) {c : ℂ} (hc : ‖c‖ = 1) (heig : M.op x ψ = c • ψ) :
    bornProbOp (M.op x) ψ = 1 := by
  simp [bornProbOp_apply, heig, norm_smul, hc, (isNormalizedState_iff ψ).mp hψ]

/-- If outcome `x` has unit Born probability on a normalized state `ψ`, then every distinct
outcome `y ≠ x` has Born probability `0`. -/
theorem bornProbOp_other_eq_zero_of_bornProbOp_eq_one (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) {x : ι} (hx : bornProbOp (M.op x) ψ = 1) {y : ι} (hy : y ≠ x) :
    bornProbOp (M.op y) ψ = 0 := by
  classical
  have hle : ∑ z ∈ ({x, y} : Finset ι), bornProbOp (M.op z) ψ ≤
      ∑' z : ι, bornProbOp (M.op z) ψ :=
    sum_le_hasSum ({x, y} : Finset ι) (fun z _ ↦ bornProbOp_nonneg (M.op z) ψ)
      (summable_bornProbOp M ψ).hasSum
  rw [Finset.sum_pair hy.symm, hx, tsum_bornProbOp_eq_one M hψ] at hle
  linarith [bornProbOp_nonneg (M.op y) ψ]

/-- If a normalized state `ψ` is an eigenstate of `M.op x` with unit-modulus eigenvalue `c`,
then every distinct outcome `y ≠ x` has Born probability `0`. -/
theorem bornProbOp_other_eq_zero_of_unit_eigenstate (M : HilbertMeasurement ι H) {ψ : H}
    (hψ : IsNormalizedState ψ) {x : ι} {c : ℂ} (hc : ‖c‖ = 1) (heig : M.op x ψ = c • ψ)
    {y : ι} (hy : y ≠ x) :
    bornProbOp (M.op y) ψ = 0 :=
  bornProbOp_other_eq_zero_of_bornProbOp_eq_one M hψ
    (bornProbOp_eq_one_of_unit_eigenstate M hψ x hc heig) hy

/-- An orthogonal projection on a complex inner product space is a symmetric idempotent bounded
linear operator (`LinearMap.IsSymmetricProjection`). On a complete complex Hilbert space, this
coincides with Mathlib's `IsStarProjection`. -/
def IsOrthogonalProjection (P : H →L[ℂ] H) : Prop :=
  (P : H →ₗ[ℂ] H).IsSymmetricProjection

/-- Definitional characterization of `IsOrthogonalProjection` as Mathlib's
`LinearMap.IsSymmetricProjection`. -/
theorem isOrthogonalProjection_iff_isSymmetricProjection (P : H →L[ℂ] H) :
    IsOrthogonalProjection P ↔ (P : H →ₗ[ℂ] H).IsSymmetricProjection :=
  Iff.rfl

/-- On a complete complex Hilbert space, `IsOrthogonalProjection` coincides with Mathlib's
`IsStarProjection`. -/
theorem isOrthogonalProjection_iff_isStarProjection [CompleteSpace H] (P : H →L[ℂ] H) :
    IsOrthogonalProjection P ↔ IsStarProjection P :=
  ContinuousLinearMap.isStarProjection_iff_isSymmetricProjection.symm

/-- Unfolding characterization of `IsOrthogonalProjection`. -/
theorem isOrthogonalProjection_iff (P : H →L[ℂ] H) :
    IsOrthogonalProjection P ↔
      (∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) ∧ ∀ u : H, P (P u) = P u := by
  rw [isOrthogonalProjection_iff_isSymmetricProjection, LinearMap.isSymmetricProjection_iff]
  simp only [LinearMap.IsSymmetric, IsIdempotentElem, LinearMap.ext_iff,
    mul_apply_eq_comp, ContinuousLinearMap.coe_coe]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- Definitional equality for `IsOrthogonalProjection`. -/
theorem isOrthogonalProjection_def (P : H →L[ℂ] H) :
    IsOrthogonalProjection P =
      ((∀ u v : H, ⟪P u, v⟫_ℂ = ⟪u, P v⟫_ℂ) ∧ ∀ u : H, P (P u) = P u) :=
  propext (isOrthogonalProjection_iff P)

/-- A `HilbertMeasurement` is projective if every measurement operator is an orthogonal
projection. -/
def HilbertMeasurement.IsProjective (M : HilbertMeasurement ι H) : Prop :=
  ∀ x : ι, IsOrthogonalProjection (M.op x)

/-- Definitional equality for `HilbertMeasurement.IsProjective`. -/
theorem HilbertMeasurement.isProjective_def (M : HilbertMeasurement ι H) :
    M.IsProjective = (∀ x : ι, IsOrthogonalProjection (M.op x)) := by
  rfl

/-- Unfolding characterization of `HilbertMeasurement.IsProjective`. -/
theorem HilbertMeasurement.isProjective_iff (M : HilbertMeasurement ι H) :
    M.IsProjective ↔ ∀ x : ι, IsOrthogonalProjection (M.op x) := by
  rfl

/-- Every projective `HilbertMeasurement` is Hermitian. -/
theorem HilbertMeasurement.IsProjective.isHermitian {M : HilbertMeasurement ι H}
    (hM : M.IsProjective) : M.IsHermitian :=
  fun x ↦ (hM x).isSymmetric

/-- For an orthogonal projection `P`, `P ψ` is orthogonal to `ψ - P ψ`. -/
theorem IsOrthogonalProjection.inner_sub_eq_zero {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) (ψ : H) :
    ⟪P ψ, ψ - P ψ⟫_ℂ = 0 := by
  have hP' := (isOrthogonalProjection_iff P).mp hP
  rw [inner_sub_right, ← hP'.1 (P ψ) ψ, hP'.2 ψ, sub_self]

/-- Pythagorean norm decomposition `‖ψ‖² = ‖P ψ‖² + ‖ψ - P ψ‖²` for an orthogonal projection
`P`. -/
theorem IsOrthogonalProjection.norm_sq_eq_add_norm_sq_sub {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) (ψ : H) :
    ‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2 := by
  have h1 : ψ = P ψ + (ψ - P ψ) := (add_sub_cancel (P ψ) ψ).symm
  have horth : ⟪P ψ, ψ - P ψ⟫_ℂ = 0 := hP.inner_sub_eq_zero ψ
  have h2 : ‖P ψ + (ψ - P ψ)‖ * ‖P ψ + (ψ - P ψ)‖ =
      ‖P ψ‖ * ‖P ψ‖ + ‖ψ - P ψ‖ * ‖ψ - P ψ‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P ψ) (ψ - P ψ) horth
  calc
    ‖ψ‖ ^ 2 = ‖P ψ + (ψ - P ψ)‖ ^ 2 := by rw [← h1]
    _ = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2 := by simpa only [sq] using h2

/-- For an orthogonal projection `P` and a normalized state `ψ`, `bornProbOp P ψ = 1` if and
only if `P ψ = ψ`. -/
theorem IsOrthogonalProjection.bornProbOp_eq_one_iff {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) {ψ : H} (hψ : IsNormalizedState ψ) :
    bornProbOp P ψ = 1 ↔ P ψ = ψ := by
  constructor
  · intro hprob
    have hpyth := hP.norm_sq_eq_add_norm_sq_sub ψ
    rw [(isNormalizedState_iff ψ).mp hψ, one_pow] at hpyth
    rw [bornProbOp_apply] at hprob
    have hsub_sq : ‖ψ - P ψ‖ ^ 2 = 0 := by linarith
    have hsub_norm : ‖ψ - P ψ‖ = 0 := sq_eq_zero_iff.mp hsub_sq
    exact (sub_eq_zero.mp (norm_eq_zero.mp hsub_norm)).symm
  · intro hfix
    simp [bornProbOp_apply, hfix, (isNormalizedState_iff ψ).mp hψ]

/-- For an orthogonal projection `P` and a normalized state `ψ`, `ψ` is a nonzero-eigenvalue
eigenvector of `P` if and only if `P ψ = ψ`. -/
theorem IsOrthogonalProjection.exists_ne_zero_smul_iff {P : H →L[ℂ] H}
    (hP : IsOrthogonalProjection P) {ψ : H} (hψ : IsNormalizedState ψ) :
    (∃ c : ℂ, c ≠ 0 ∧ P ψ = c • ψ) ↔ P ψ = ψ := by
  constructor
  · rintro ⟨c, hc_ne, heig⟩
    have hψ_ne : ψ ≠ 0 := by
      intro h0
      have h1 : ‖ψ‖ = 1 := (isNormalizedState_iff ψ).mp hψ
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hidem : P (P ψ) = P ψ := ((isOrthogonalProjection_iff P).mp hP).2 ψ
    rw [heig, map_smul, heig, smul_smul] at hidem
    have hsub : (c * c - c) • ψ = 0 := by rw [sub_smul, hidem, sub_self]
    have hc_eq : c * c - c = 0 := (smul_eq_zero.mp hsub).resolve_right hψ_ne
    have hfactor : c * (c - 1) = 0 := by
      calc
        c * (c - 1) = c * c - c := by ring
        _ = 0 := hc_eq
    have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hc_ne)
    rw [heig, hc1, one_smul]
  · intro hfix
    exact ⟨1, one_ne_zero, by rw [hfix, one_smul]⟩

/-- For a projective `HilbertMeasurement` acting on a normalized state `ψ`, the non-eigenstate
measurement condition holds if and only if every outcome has Born probability strictly less than
`1`. -/
theorem HilbertMeasurement.IsProjective.isNonEigenstateMeasurement_iff_bornProbOp_lt_one
    {M : HilbertMeasurement ι H} (hM : M.IsProjective) {ψ : H} (hψ : IsNormalizedState ψ) :
    IsNonEigenstateMeasurement M ψ ↔ ∀ x : ι, bornProbOp (M.op x) ψ < 1 := by
  constructor
  · intro hne x
    have hle : bornProbOp (M.op x) ψ ≤ 1 := bornProbOp_le_one M hψ x
    refine lt_of_le_of_ne hle ?_
    intro hprob
    have hfix : M.op x ψ = ψ := ((hM x).bornProbOp_eq_one_iff hψ).mp hprob
    exact hne x 1 one_ne_zero (by rw [hfix, one_smul])
  · intro hlt x c hc heig
    have hfix : M.op x ψ = ψ :=
      ((hM x).exists_ne_zero_smul_iff hψ).mp ⟨c, hc, heig⟩
    have hprob : bornProbOp (M.op x) ψ = 1 :=
      ((hM x).bornProbOp_eq_one_iff hψ).mpr hfix
    exact (ne_of_lt (hlt x)) hprob

end HilbertMeasurementAPI

/-! ### 4. Non-vacuity witnesses -/

section NonVacuity

private noncomputable def coordProjOp (i : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℂ))

private theorem coordProjOp_apply (i : Fin 2) (ψ : EuclideanSpace ℂ (Fin 2)) :
    coordProjOp i ψ = ψ i • EuclideanSpace.single i (1 : ℂ) := by
  rfl

private theorem norm_coordProjOp_sq (i : Fin 2) (ψ : EuclideanSpace ℂ (Fin 2)) :
    ‖coordProjOp i ψ‖ ^ 2 = ‖ψ i‖ ^ 2 := by
  simp [coordProjOp_apply, norm_smul]

private theorem isOrthogonalProjection_coordProjOp (i : Fin 2) :
    IsOrthogonalProjection (coordProjOp i) := by
  rw [isOrthogonalProjection_iff]
  refine ⟨?_, ?_⟩
  · intro u v
    rw [coordProjOp_apply, coordProjOp_apply, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    simp [mul_comm]
  · intro u
    rw [coordProjOp_apply, coordProjOp_apply, PiLp.smul_apply]
    simp

/-- Positive non-vacuity witness: on a nontrivial complex Hilbert space, there exists a
two-outcome projective `HilbertMeasurement`. -/
theorem exists_isProjective_hilbertMeasurement :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : Nontrivial H)
      (M : HilbertMeasurement (Fin 2) H), M.IsProjective := by
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine HilbertMeasurement.ofFintype coordProjOp (fun ψ ↦ ?_)
    simp_rw [norm_coordProjOp_sq]
    exact (EuclideanSpace.norm_sq_eq ψ).symm
  · intro i
    exact isOrthogonalProjection_coordProjOp i

/-- Separation non-vacuity witness: on a nontrivial complex Hilbert space, there exists a
two-outcome Hermitian `HilbertMeasurement` that is not projective. -/
theorem exists_not_isProjective_hilbertMeasurement :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : Nontrivial H)
      (M : HilbertMeasurement (Fin 2) H), M.IsHermitian ∧ ¬ M.IsProjective := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  let op : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun _ ↦ (c : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hcomplete : ∀ ψ : EuclideanSpace ℂ (Fin 2), ∑ x : Fin 2, ‖op x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    intro ψ
    have hterm : ∀ x : Fin 2, ‖op x ψ‖ ^ 2 = (1 / 2 : ℝ) * ‖ψ‖ ^ 2 := by
      intro x
      simp only [op, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow, hc_sq]
    simp_rw [hterm, Fin.sum_univ_two]
    ring
  refine ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    HilbertMeasurement.ofFintype op hcomplete, ?_, ?_⟩
  · intro x u v
    simp only [HilbertMeasurement.ofFintype_op, op, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  · intro hproj
    have hidem :=
      ((isOrthogonalProjection_iff _).mp (hproj 0)).2 (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
    simp only [HilbertMeasurement.ofFintype_op, op, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul] at hidem
    have hnorm := congrArg norm hidem
    have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
    simp only [norm_smul, hsingle, mul_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hnorm
    have hc_eq_one : c = 1 := by
      have : c * (c - 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc_pos.ne')
    have hsq_eq_one : c ^ 2 = 1 := by rw [hc_eq_one, one_pow]
    linarith

end NonVacuity

end QuantumInformation
