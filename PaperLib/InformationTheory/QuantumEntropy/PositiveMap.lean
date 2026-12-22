module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Positive, Unital, and Trace-Preserving Linear Maps on Matrix Algebras

For finite-dimensional matrix algebras `Matrix n n 𝕜` over an `RCLike` field `𝕜` (`ℝ` or `ℂ`),
this module defines positive, unital, and trace-preserving linear maps together with the
Hilbert–Schmidt adjoint `Matrix.hsAdjoint`. It establishes duality between unitality and trace
preservation and between positivity of a map and positivity of its adjoint over `ℂ`, proves
trace–operator-norm duality and equality attainment on matrices via singular value decomposition,
and deduces the Russo–Dye / Choi operator-norm contraction bound for positive unital maps and the
dual trace-norm contraction bound for positive trace-preserving maps.

## Main declarations

- `Matrix.IsPositiveLinearMap`, `Matrix.IsUnitalLinearMap`,
  `Matrix.IsTracePreservingLinearMap`, `Matrix.hsAdjoint`.
- `Matrix.trace_conjTranspose_hsAdjoint_mul`,
  `Matrix.hsAdjoint_eq_of_trace_conjTranspose_mul_eq`,
  `Matrix.hsAdjoint_hsAdjoint`, `Matrix.hsAdjoint_id`, `Matrix.hsAdjoint_comp`,
  `Matrix.isUnitalLinearMap_hsAdjoint_iff`, `Matrix.isTracePreservingLinearMap_hsAdjoint_iff`,
  `Matrix.conjTranspose_hsAdjoint_of_map_conjTranspose`,
  `Matrix.trace_hsAdjoint_mul_of_map_conjTranspose`,
  `Matrix.hsAdjoint_eq_of_trace_mul_eq_of_map_conjTranspose`,
  `Matrix.IsPositiveLinearMap.isHermitian`, `Matrix.IsPositiveLinearMap.map_conjTranspose`,
  `Matrix.IsPositiveLinearMap.conjTranspose_hsAdjoint`,
  `Matrix.IsPositiveLinearMap.trace_hsAdjoint_mul`,
  `Matrix.PosSemidef.trace_mul_nonneg_complex`, `Matrix.IsPositiveLinearMap.toHsAdjoint`,
  `Matrix.isPositiveLinearMap_hsAdjoint_iff`,
  `Matrix.IsPositiveLinearMap.maps_isDensityMatrix_of_isTracePreserving`.
- `Matrix.norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one`,
  `Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm`,
  `Matrix.exists_opNorm_le_one_trace_conjTranspose_mul_eq`.
- `Matrix.IsPositiveLinearMap.opNorm_map_le_of_isUnital`,
  `Matrix.IsPositiveLinearMap.schattenNorm_one_map_le_of_isTracePreserving`.
- `Matrix.transposeLinearMap`, `Matrix.exists_positive_unital_map_fin_two`.

## References

* Eric A. Carlen, *A monotonicity version of a concavity theorem of Lieb*, arXiv:2203.02789
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Module InnerProductSpace
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### Section 1: Positive, Unital, and Trace-Preserving Maps and Hilbert–Schmidt Adjoint -/

section Defs

variable {𝕜 n m : Type*} [RCLike 𝕜]

/-- A `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜` is *positive* if it maps positive
semidefinite matrices to positive semidefinite matrices. -/
def IsPositiveLinearMap (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : Prop :=
  ∀ ⦃A : Matrix n n 𝕜⦄, A.PosSemidef → (Φ A).PosSemidef

theorem isPositiveLinearMap_def (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsPositiveLinearMap Φ = ∀ ⦃A : Matrix n n 𝕜⦄, A.PosSemidef → (Φ A).PosSemidef := rfl

@[simp, grind =] theorem isPositiveLinearMap_iff {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} :
    IsPositiveLinearMap Φ ↔ ∀ ⦃A : Matrix n n 𝕜⦄, A.PosSemidef → (Φ A).PosSemidef := Iff.rfl

/-- A `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜` is *unital* if `Φ 1 = 1`. -/
def IsUnitalLinearMap [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : Prop :=
  Φ 1 = 1

theorem isUnitalLinearMap_def [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsUnitalLinearMap Φ = (Φ 1 = 1) := rfl

@[simp, grind =] theorem isUnitalLinearMap_iff [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} :
    IsUnitalLinearMap Φ ↔ Φ 1 = 1 := Iff.rfl

/-- A `𝕜`-linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜` is *trace-preserving* if
`(Φ X).trace = X.trace` for all `X`. -/
def IsTracePreservingLinearMap [Fintype n] [Fintype m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : Prop :=
  ∀ X : Matrix n n 𝕜, (Φ X).trace = X.trace

theorem isTracePreservingLinearMap_def [Fintype n] [Fintype m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsTracePreservingLinearMap Φ = ∀ X : Matrix n n 𝕜, (Φ X).trace = X.trace := rfl

@[simp, grind =] theorem isTracePreservingLinearMap_iff [Fintype n] [Fintype m]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} :
    IsTracePreservingLinearMap Φ ↔ ∀ X : Matrix n n 𝕜, (Φ X).trace = X.trace := Iff.rfl

/-- The Hilbert–Schmidt adjoint `hsAdjoint Φ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜` of a
linear map `Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜` with respect to the Hilbert–Schmidt inner
product `(X, Y) ↦ (Xᴴ * Y).trace`, characterized by
`((hsAdjoint Φ Y)ᴴ * X).trace = (Yᴴ * Φ X).trace`. -/
def hsAdjoint [Fintype m] [DecidableEq n] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun Y := Matrix.of fun i j ↦ ((Φ (Matrix.single i j 1))ᴴ * Y).trace
  map_add' Y₁ Y₂ := by
    ext i j; simp [mul_add, trace_add]
  map_smul' c Y := by
    ext i j; simp [mul_smul_comm, trace_smul]

theorem hsAdjoint_def [Fintype m] [DecidableEq n] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜)
    (Y : Matrix m m 𝕜) :
    hsAdjoint Φ Y = Matrix.of fun i j ↦ ((Φ (Matrix.single i j 1))ᴴ * Y).trace := rfl

@[simp, grind =] theorem hsAdjoint_apply_entry [Fintype m] [DecidableEq n]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) (Y : Matrix m m 𝕜) (i j : n) :
    hsAdjoint Φ Y i j = ((Φ (Matrix.single i j 1))ᴴ * Y).trace := rfl

end Defs

section AdjointDuality

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]

/-- Fundamental Hilbert–Schmidt adjoint identity for `Matrix.hsAdjoint`:
`((hsAdjoint Φ Y)ᴴ * X).trace = (Yᴴ * Φ X).trace`. -/
@[simp] theorem trace_conjTranspose_hsAdjoint_mul [DecidableEq n]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) (Y : Matrix m m 𝕜) (X : Matrix n n 𝕜) :
    ((hsAdjoint Φ Y)ᴴ * X).trace = (Yᴴ * Φ X).trace := by
  have hX : X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : 𝕜) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hstar (i j : n) :
      star (hsAdjoint Φ Y i j) = (Yᴴ * Φ (Matrix.single i j 1)).trace := by
    rw [hsAdjoint_apply_entry, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose]
  calc ((hsAdjoint Φ Y)ᴴ * X).trace
      = ∑ i : n, ∑ j : n, X i j * star (hsAdjoint Φ Y i j) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = ∑ i : n, ∑ j : n, X i j * (Yᴴ * Φ (Matrix.single i j 1)).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hstar i j]
    _ = (Yᴴ * Φ (∑ i : n, ∑ j : n, X i j • Matrix.single i j 1)).trace := by
        simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul,
          smul_eq_mul]
    _ = (Yᴴ * Φ X).trace := by rw [← hX]

/-- Characterization of `hsAdjoint Φ` by the Hilbert–Schmidt inner-product adjoint identity. -/
theorem hsAdjoint_eq_of_trace_conjTranspose_mul_eq [DecidableEq n]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) (Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (h : ∀ (Y : Matrix m m 𝕜) (X : Matrix n n 𝕜), ((Ψ Y)ᴴ * X).trace = (Yᴴ * Φ X).trace) :
    hsAdjoint Φ = Ψ := by
  ext Y i j
  have h1 := h Y (Matrix.single i j 1)
  have h2 : ((Ψ Y)ᴴ * Matrix.single i j 1).trace = star (Ψ Y i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hr; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hr.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h3 : star (hsAdjoint Φ Y i j) = star (Ψ Y i j) := by
    have h4 := trace_conjTranspose_hsAdjoint_mul Φ Y (Matrix.single i j 1)
    have h5 : ((hsAdjoint Φ Y)ᴴ * Matrix.single i j 1).trace = star (hsAdjoint Φ Y i j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
        Matrix.single_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro c _ hc; simp [hc.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro r _ hr; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hr.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← h5, h4, ← h1, h2]
  exact star_injective h3

/-- Double Hilbert–Schmidt adjoint recovers the original map. -/
@[simp] theorem hsAdjoint_hsAdjoint [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    hsAdjoint (hsAdjoint Φ) = Φ := by
  refine hsAdjoint_eq_of_trace_conjTranspose_mul_eq (hsAdjoint Φ) Φ fun X Y ↦ ?_
  have h := congrArg star (trace_conjTranspose_hsAdjoint_mul Φ Y X)
  simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using h.symm

/-- The Hilbert–Schmidt adjoint of the identity map is the identity map. -/
@[simp] theorem hsAdjoint_id [DecidableEq n] :
    hsAdjoint (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) = LinearMap.id :=
  hsAdjoint_eq_of_trace_conjTranspose_mul_eq LinearMap.id LinearMap.id fun Y X ↦ by
    rw [LinearMap.id_apply, LinearMap.id_apply]

omit [Fintype n] in
/-- The Hilbert–Schmidt adjoint reverses composition of linear maps. -/
@[simp] theorem hsAdjoint_comp [DecidableEq n] [DecidableEq m] {k : Type*} [Fintype k]
    (Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix k k 𝕜) (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    hsAdjoint (Ψ.comp Φ) = (hsAdjoint Φ).comp (hsAdjoint Ψ) := by
  ext Z i j
  simp only [LinearMap.comp_apply, hsAdjoint_apply_entry]
  have h1 := congrArg star (trace_conjTranspose_hsAdjoint_mul Ψ Z (Φ (Matrix.single i j 1)))
  simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose] using h1.symm

/-- `hsAdjoint Φ` is unital if and only if `Φ` is trace-preserving. -/
theorem isUnitalLinearMap_hsAdjoint_iff [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsUnitalLinearMap (hsAdjoint Φ) ↔ IsTracePreservingLinearMap Φ := by
  refine ⟨fun h X ↦ ?_, fun h ↦ ?_⟩
  · have h1 := trace_conjTranspose_hsAdjoint_mul Φ 1 X
    rw [h, conjTranspose_one, Matrix.one_mul, conjTranspose_one, Matrix.one_mul] at h1
    exact h1.symm
  · ext i j
    rw [hsAdjoint_apply_entry, Matrix.mul_one, trace_conjTranspose, h (Matrix.single i j 1),
      ← trace_conjTranspose, conjTranspose_single, star_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have hnone : ∀ x : n, ¬ (j = x ∧ i = x) := fun x ⟨h1, h2⟩ ↦ hij (h2.trans h1.symm)
      simp [hij, hnone]

/-- `hsAdjoint Φ` is trace-preserving if and only if `Φ` is unital. -/
theorem isTracePreservingLinearMap_hsAdjoint_iff [DecidableEq n] [DecidableEq m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsTracePreservingLinearMap (hsAdjoint Φ) ↔ IsUnitalLinearMap Φ := by
  rw [← isUnitalLinearMap_hsAdjoint_iff, hsAdjoint_hsAdjoint]

omit [Fintype n] in
/-- If `Φ` commutes with conjugate transpose (`Φ Aᴴ = (Φ A)ᴴ`), then so does `hsAdjoint Φ`. -/
theorem conjTranspose_hsAdjoint_of_map_conjTranspose [DecidableEq n]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hconj : ∀ A : Matrix n n 𝕜, Φ Aᴴ = (Φ A)ᴴ)
    (Y : Matrix m m 𝕜) :
    (hsAdjoint Φ Y)ᴴ = hsAdjoint Φ Yᴴ := by
  ext i j
  rw [conjTranspose_apply, hsAdjoint_apply_entry, hsAdjoint_apply_entry,
    ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hs : Φ (Matrix.single i j (1 : 𝕜)) = (Φ (Matrix.single j i 1))ᴴ := by
    rw [← hconj (Matrix.single j i 1), conjTranspose_single, star_one]
  rw [hs, conjTranspose_conjTranspose, trace_mul_comm]

/-- If `Φ` commutes with conjugate transpose (`Φ Aᴴ = (Φ A)ᴴ`), then `hsAdjoint Φ` also
satisfies the bilinear trace-duality identity `(hsAdjoint Φ Y * X).trace = (Y * Φ X).trace`. -/
theorem trace_hsAdjoint_mul_of_map_conjTranspose [DecidableEq n]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hconj : ∀ A : Matrix n n 𝕜, Φ Aᴴ = (Φ A)ᴴ)
    (Y : Matrix m m 𝕜) (X : Matrix n n 𝕜) :
    (hsAdjoint Φ Y * X).trace = (Y * Φ X).trace := by
  calc (hsAdjoint Φ Y * X).trace
      = ((hsAdjoint Φ Yᴴ)ᴴ * X).trace := by
        rw [← conjTranspose_hsAdjoint_of_map_conjTranspose hconj, conjTranspose_conjTranspose]
    _ = ((Yᴴ)ᴴ * Φ X).trace := trace_conjTranspose_hsAdjoint_mul Φ Yᴴ X
    _ = (Y * Φ X).trace := by rw [conjTranspose_conjTranspose]

/-- Characterization of `hsAdjoint Φ` via the bilinear trace pairing when `Φ` commutes with
conjugate transpose. -/
theorem hsAdjoint_eq_of_trace_mul_eq_of_map_conjTranspose [DecidableEq n]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hconj : ∀ A : Matrix n n 𝕜, Φ Aᴴ = (Φ A)ᴴ)
    (Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜)
    (h : ∀ (Y : Matrix m m 𝕜) (X : Matrix n n 𝕜), (Ψ Y * X).trace = (Y * Φ X).trace) :
    hsAdjoint Φ = Ψ := by
  ext Y i j
  have h1 : (hsAdjoint Φ Y * Matrix.single j i 1).trace =
      (Ψ Y * Matrix.single j i 1).trace :=
    (trace_hsAdjoint_mul_of_map_conjTranspose hconj Y (Matrix.single j i 1)).trans
      (h Y (Matrix.single j i 1)).symm
  have hL : (hsAdjoint Φ Y * Matrix.single j i 1).trace = hsAdjoint Φ Y i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro r _ hr; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hr.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hR : (Ψ Y * Matrix.single j i 1).trace = Ψ Y i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro r _ hr; refine Finset.sum_eq_zero fun c _ ↦ ?_; simp [hr.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [← hL, ← hR, h1]

end AdjointDuality

/-! ### Section 2: Hermiticity, Conjugate Transpose, and Positivity Duality -/

section PositivityDuality

variable {𝕜 n m : Type*} [RCLike 𝕜]

/-- Every positive linear map preserves Hermiticity. -/
theorem IsPositiveLinearMap.isHermitian [Finite n]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hΦ : IsPositiveLinearMap Φ)
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) : (Φ A).IsHermitian := by
  classical
  let : Fintype n := Fintype.ofFinite n
  let Apos : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ max x 0) A
  let Aneg : Matrix n n 𝕜 := cfc (fun x : ℝ ↦ max (-x) 0) A
  have hApos : Apos.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right x 0)
  have hAneg : Aneg.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ le_max_right (-x) 0)
  have hdecomp : A = Apos - Aneg := by
    have hfun : (fun x : ℝ ↦ x) = (fun x : ℝ ↦ max x 0) - (fun x : ℝ ↦ max (-x) 0) := by
      ext x; dsimp; rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    calc A = cfc (fun x : ℝ ↦ x) A := (cfc_id' ℝ A hA.isSelfAdjoint).symm
      _ = cfc ((fun x : ℝ ↦ max x 0) - (fun x : ℝ ↦ max (-x) 0)) A := by rw [hfun]
      _ = Apos - Aneg := cfc_sub (fun x ↦ max x 0) (fun x ↦ max (-x) 0) A
  rw [hdecomp, map_sub]
  exact (hΦ hApos).isHermitian.sub (hΦ hAneg).isHermitian

/-- Over `ℂ`, every positive linear map commutes with conjugate transpose (`Φ (Xᴴ) = (Φ X)ᴴ`). -/
theorem IsPositiveLinearMap.map_conjTranspose [Finite n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ) (X : Matrix n n ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  let H₁ : Matrix n n ℂ := X + Xᴴ
  let H₂ : Matrix n n ℂ := Complex.I • (X - Xᴴ)
  have hH₁ : H₁.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp [H₂, conjTranspose_apply, sub_eq_add_neg, add_comm]
  have h1 := (hΦ.isHermitian hH₁).eq
  have h2 := (hΦ.isHermitian hH₂).eq
  simp only [H₁, H₂, map_add, map_sub, map_smul, conjTranspose_add, conjTranspose_sub,
    conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul] at h1 h2
  have h2' : (Φ X)ᴴ - (Φ Xᴴ)ᴴ = -(Φ X - Φ Xᴴ) := by
    have this := congrArg (Complex.I • ·) h2
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      smul_smul, Complex.I_mul_I, neg_one_smul] at this
    exact this
  have hsum : (2 : ℂ) • Φ Xᴴ = (2 : ℂ) • (Φ X)ᴴ := by
    calc (2 : ℂ) • Φ Xᴴ = (Φ X + Φ Xᴴ) - (Φ X - Φ Xᴴ) := by
          rw [two_smul]; abel
      _ = ((Φ X)ᴴ + (Φ Xᴴ)ᴴ) - (Φ X - Φ Xᴴ) := by rw [← h1]
      _ = ((Φ X)ᴴ + (Φ Xᴴ)ᴴ) + ((Φ X)ᴴ - (Φ Xᴴ)ᴴ) := by rw [sub_eq_add_neg, ← h2']
      _ = (2 : ℂ) • (Φ X)ᴴ := by
          rw [two_smul]; abel
  exact smul_right_injective (Matrix m m ℂ) (by norm_num : (2 : ℂ) ≠ 0) hsum

/-- Over `ℂ`, the Hilbert–Schmidt adjoint of a positive linear map commutes with conjugate
transpose. -/
theorem IsPositiveLinearMap.conjTranspose_hsAdjoint [Finite n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ) (Y : Matrix m m ℂ) :
    (hsAdjoint Φ Y)ᴴ = hsAdjoint Φ Yᴴ :=
  conjTranspose_hsAdjoint_of_map_conjTranspose hΦ.map_conjTranspose Y

/-- Over `ℂ`, the Hilbert–Schmidt adjoint of a positive linear map satisfies the bilinear
trace-duality identity `(hsAdjoint Φ Y * X).trace = (Y * Φ X).trace`. -/
theorem IsPositiveLinearMap.trace_hsAdjoint_mul [Fintype n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (Y : Matrix m m ℂ) (X : Matrix n n ℂ) :
    (hsAdjoint Φ Y * X).trace = (Y * Φ X).trace :=
  trace_hsAdjoint_mul_of_map_conjTranspose hΦ.map_conjTranspose Y X

private lemma posSemidef_re_trace_mul_nonneg [Fintype m] {A B : Matrix m m 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ RCLike.re (A * B).trace := by
  classical
  have hAB : A * B = cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ x) B := by
    rw [cfc_id' ℝ A hA.1.isSelfAdjoint, cfc_id' ℝ B hB.1.isSelfAdjoint]
  rw [hAB, IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _)

/-- Trace of the product of two positive semidefinite matrices over `ℂ` is nonnegative (`≥ 0`). -/
theorem PosSemidef.trace_mul_nonneg_complex [Fintype m] {A B : Matrix m m ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  have hreal : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.1.eq, hB.1.eq, trace_mul_comm]
  have him : (A * B).trace.im = 0 := Complex.conj_eq_iff_im.mp hreal
  rw [Complex.le_def]
  exact ⟨posSemidef_re_trace_mul_nonneg hA hB, him.symm⟩

/-- Over `ℂ`, the Hilbert–Schmidt adjoint of a positive linear map is positive. -/
theorem IsPositiveLinearMap.toHsAdjoint [Finite n] [Fintype m] [DecidableEq n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ) :
    IsPositiveLinearMap (hsAdjoint Φ) := by
  let : Fintype n := Fintype.ofFinite n
  intro Y hY
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [IsHermitian, hΦ.conjTranspose_hsAdjoint Y, hY.isHermitian.eq], fun v ↦ ?_⟩
  let Pv : Matrix n n ℂ := Matrix.of fun i j ↦ v i * star (v j)
  have hPv : Pv.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [Pv, mul_comm], fun w ↦ ?_⟩
    have hquad : star w ⬝ᵥ (Pv *ᵥ w) =
        (∑ i : n, star (w i) * v i) * star (∑ j : n, star (w j) * v j) := by
      simp only [dotProduct, mulVec, Pv, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        star_sum, star_mul, star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow (K := ℂ)]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  have hquad : star v ⬝ᵥ (hsAdjoint Φ Y *ᵥ v) = (hsAdjoint Φ Y * Pv).trace := by
    simp only [dotProduct, mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pv,
      Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad, hΦ.trace_hsAdjoint_mul Y Pv]
  exact hY.trace_mul_nonneg_complex (hΦ hPv)

/-- Over `ℂ`, `hsAdjoint Φ` is positive if and only if `Φ` is positive. -/
theorem isPositiveLinearMap_hsAdjoint_iff [Finite n] [Fintype m] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsPositiveLinearMap (hsAdjoint Φ) ↔ IsPositiveLinearMap Φ := by
  classical
  let : Fintype n := Fintype.ofFinite n
  exact ⟨fun h ↦ by simpa only [hsAdjoint_hsAdjoint] using h.toHsAdjoint, fun h ↦ h.toHsAdjoint⟩

/-- A positive trace-preserving linear map sends density matrices to density matrices. -/
theorem IsPositiveLinearMap.maps_isDensityMatrix_of_isTracePreserving [Fintype n] [Fintype m]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hΦ : IsPositiveLinearMap Φ)
    (htp : IsTracePreservingLinearMap Φ) {ρ : Matrix n n 𝕜} (hρ : Matrix.IsDensityMatrix ρ) :
    Matrix.IsDensityMatrix (Φ ρ) :=
  isDensityMatrix_iff.mpr ⟨hΦ hρ.posSemidef, (htp ρ).trans hρ.trace⟩

/-- Over `ℂ`, the Hilbert–Schmidt adjoint of a unital positive linear map sends density matrices
to density matrices. -/
theorem IsPositiveLinearMap.hsAdjoint_maps_isDensityMatrix_of_isUnital
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsPositiveLinearMap Φ)
    (hu : IsUnitalLinearMap Φ) {W : Matrix m m ℂ} (hW : Matrix.IsDensityMatrix W) :
    Matrix.IsDensityMatrix (hsAdjoint Φ W) :=
  hΦ.toHsAdjoint.maps_isDensityMatrix_of_isTracePreserving
    ((isTracePreservingLinearMap_hsAdjoint_iff Φ).mpr hu) hW

end PositivityDuality

/-! ### Section 3: Trace–Operator-Norm Duality for Schatten `1`-Norm -/

section SchattenMatrix

variable {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m] [DecidableEq m]

/-- Hilbert–Schmidt trace pairing in terms of `Matrix.toEuclideanLin` and `LinearMap.adjoint`. -/
theorem trace_adjoint_toEuclideanLin_comp (B A : Matrix n m 𝕜) :
    LinearMap.trace 𝕜 (EuclideanSpace 𝕜 m)
      ((LinearMap.adjoint (Matrix.toEuclideanLin B)) ∘ₗ Matrix.toEuclideanLin A) =
      (Bᴴ * A).trace := by
  let b := EuclideanSpace.basisFun m 𝕜
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    PiLp.inner_apply, RCLike.inner_apply, conjTranspose_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Matrix.toEuclideanLin B (b j)).ofLp i = B i j := by
    change (B *ᵥ (b j).ofLp) i = B i j
    simp [b, mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  have h2 : (Matrix.toEuclideanLin A (b j)).ofLp i = A i j := by
    change (A *ᵥ (b j).ofLp) i = A i j
    simp [b, mulVec, dotProduct, EuclideanSpace.basisFun_apply]
  rw [h1, h2, RCLike.star_def, mul_comm]

private lemma trace_adjoint_rankOne_comp_rankOne {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] (v v' : E) (w w' : F) :
    LinearMap.trace 𝕜 E
      ((LinearMap.adjoint (InnerProductSpace.rankOne 𝕜 w' v').toLinearMap) ∘ₗ
        (InnerProductSpace.rankOne 𝕜 w v).toLinearMap) =
      inner 𝕜 w' w * inner 𝕜 v v' := by
  let b := stdOrthonormalBasis 𝕜 E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right]
  calc ∑ i, inner 𝕜 v (b i) * ((starRingEnd 𝕜) (inner 𝕜 v' (b i)) * inner 𝕜 w' w)
      = inner 𝕜 w' w * ∑ i, inner 𝕜 v (b i) * inner 𝕜 (b i) v' := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc : (starRingEnd 𝕜) (inner 𝕜 v' (b i)) = inner 𝕜 (b i) v' := by
          simp only [inner_conj_symm]
        rw [hc]
        ring
    _ = inner 𝕜 w' w * inner 𝕜 v v' := by rw [b.sum_inner_mul_inner v v']

private lemma sum_min_finrank_singularValues_eq_schattenNorm_one (A : Matrix n m 𝕜) :
    ∑ i : Fin (min (finrank 𝕜 (EuclideanSpace 𝕜 m)) (finrank 𝕜 (EuclideanSpace 𝕜 n))),
        A.toEuclideanLin.singularValues i =
      schattenNorm 1 A := by
  let dm := finrank 𝕜 (EuclideanSpace 𝕜 m)
  let dn := finrank 𝕜 (EuclideanSpace 𝕜 n)
  let d := min dm dn
  have hd_m : d ≤ Fintype.card m := (min_le_left dm dn).trans_eq finrank_euclideanSpace
  rw [schattenNorm_one, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ A.toEuclideanLin.singularValues i),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ A.toEuclideanLin.singularValues i)]
  rw [← Finset.sum_range_add_sum_Ico (fun i ↦ A.toEuclideanLin.singularValues i) hd_m]
  have htail : ∑ i ∈ Finset.Ico d (Fintype.card m), A.toEuclideanLin.singularValues i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hge : d ≤ i := (Finset.mem_Ico.mp hi).1
    rcases min_cases dm dn with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have him : finrank 𝕜 (EuclideanSpace 𝕜 m) ≤ i := by simpa only [d, hmin] using hge
      exact A.toEuclideanLin.singularValues_of_finrank_le him
    · have hin : finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ i := by simpa only [d, hmin] using hge
      exact A.toEuclideanLin.singularValues_of_finrank_le_right hin
  rw [htail, add_zero]

private lemma linearMap_sum_comp {E F G : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [AddCommMonoid G] [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G] {ι : Type*} (s : Finset ι)
    (f : ι → F →ₗ[𝕜] G) (g : E →ₗ[𝕜] F) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x; simp

private lemma linearMap_comp_sum {E F G : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [AddCommMonoid G] [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G] {ι : Type*} (s : Finset ι)
    (f : F →ₗ[𝕜] G) (g : ι → E →ₗ[𝕜] F) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, f ∘ₗ g i := by
  ext x; simp

/-- **Trace–operator-norm duality inequality**:
`‖(Bᴴ * A).trace‖ ≤ ‖B‖ * schattenNorm 1 A`. -/
theorem norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one (B A : Matrix n m 𝕜) :
    ‖(Bᴴ * A).trace‖ ≤ ‖B‖ * schattenNorm 1 A := by
  set TA : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n := Matrix.toEuclideanLin A
  set TB : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n := Matrix.toEuclideanLin B
  let d := min (finrank 𝕜 (EuclideanSpace 𝕜 m)) (finrank 𝕜 (EuclideanSpace 𝕜 n))
  obtain ⟨v, w, hv, hw, hTA⟩ :=
    LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne TA
  obtain ⟨v', w', hv', hw', hTB⟩ :=
    LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne TB
  have htr : (Bᴴ * A).trace =
      ∑ i : Fin d, ∑ j : Fin d,
        ((TA.singularValues i : ℝ) : 𝕜) * star ((TB.singularValues j : ℝ) : 𝕜) *
          (inner 𝕜 (w' j) (w i) * inner 𝕜 (v i) (v' j)) := by
    rw [← trace_adjoint_toEuclideanLin_comp,
      show Matrix.toEuclideanLin B = TB from rfl, show Matrix.toEuclideanLin A = TA from rfl]
    conv_lhs => rw [hTA, hTB]
    rw [map_sum, linearMap_sum_comp, map_sum]
    simp_rw [linearMap_comp_sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul, map_smul, map_smul,
      trace_adjoint_rankOne_comp_rankOne, smul_eq_mul, smul_eq_mul]
    simp only [RCLike.star_def, RCLike.conj_ofReal]
    ring
  let opB := ‖B‖
  have hB_bound (j : ℕ) : TB.singularValues j ≤ opB := by
    have h0 : TB.singularValues j ≤ TB.singularValues 0 :=
      TB.singularValues_antitone (Nat.zero_le _)
    rwa [← TB.norm_toContinuousLinearMap_eq_singularValues_zero] at h0
  have hw_row (i : Fin d) : ∑ j : Fin d, ‖inner 𝕜 (w' j) (w i)‖ ^ 2 ≤ 1 :=
    (hw'.sum_inner_products_le (w i)).trans_eq (by rw [hw.norm_eq_one i, one_pow])
  have hv_row (i : Fin d) : ∑ j : Fin d, ‖inner 𝕜 (v i) (v' j)‖ ^ 2 ≤ 1 := by
    have hsymm : (fun j : Fin d ↦ ‖inner 𝕜 (v i) (v' j)‖ ^ 2) =
        fun j : Fin d ↦ ‖inner 𝕜 (v' j) (v i)‖ ^ 2 := by
      ext j; rw [norm_inner_symm]
    rw [hsymm]
    exact (hv'.sum_inner_products_le (v i)).trans_eq (by rw [hv.norm_eq_one i, one_pow])
  have hA1 : ∑ i : Fin d, TA.singularValues i = schattenNorm 1 A :=
    sum_min_finrank_singularValues_eq_schattenNorm_one A
  calc ‖(Bᴴ * A).trace‖
      ≤ ∑ i : Fin d, ∑ j : Fin d, TA.singularValues i * TB.singularValues j *
          ‖inner 𝕜 (w' j) (w i)‖ * ‖inner 𝕜 (v i) (v' j)‖ := by
        rw [htr]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (TA.singularValues_nonneg _),
          abs_of_nonneg (TB.singularValues_nonneg _), RCLike.star_def, RCLike.conj_ofReal]
        ring_nf; rfl
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, opB * TA.singularValues i *
          (2⁻¹ * (‖inner 𝕜 (w' j) (w i)‖ ^ 2 + ‖inner 𝕜 (v i) (v' j)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hxy : ‖inner 𝕜 (w' j) (w i)‖ * ‖inner 𝕜 (v i) (v' j)‖ ≤
            2⁻¹ * (‖inner 𝕜 (w' j) (w i)‖ ^ 2 + ‖inner 𝕜 (v i) (v' j)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖inner 𝕜 (w' j) (w i)‖ - ‖inner 𝕜 (v i) (v' j)‖)]
        have h1 : TA.singularValues i * TB.singularValues j ≤ opB * TA.singularValues i := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB_bound j) (TA.singularValues_nonneg _)
        have h2 : 0 ≤ opB * TA.singularValues i :=
          mul_nonneg (norm_nonneg _) (TA.singularValues_nonneg _)
        have h3 : 0 ≤ ‖inner 𝕜 (w' j) (w i)‖ * ‖inner 𝕜 (v i) (v' j)‖ :=
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc TA.singularValues i * TB.singularValues j *
              ‖inner 𝕜 (w' j) (w i)‖ * ‖inner 𝕜 (v i) (v' j)‖
            = (TA.singularValues i * TB.singularValues j) *
                (‖inner 𝕜 (w' j) (w i)‖ * ‖inner 𝕜 (v i) (v' j)‖) := by ring
          _ ≤ (opB * TA.singularValues i) *
                (2⁻¹ * (‖inner 𝕜 (w' j) (w i)‖ ^ 2 + ‖inner 𝕜 (v i) (v' j)‖ ^ 2)) :=
              mul_le_mul h1 hxy h3 h2
          _ = opB * TA.singularValues i *
                (2⁻¹ * (‖inner 𝕜 (w' j) (w i)‖ ^ 2 + ‖inner 𝕜 (v i) (v' j)‖ ^ 2)) := by ring
    _ = opB * ∑ i : Fin d, TA.singularValues i *
          (2⁻¹ * ((∑ j : Fin d, ‖inner 𝕜 (w' j) (w i)‖ ^ 2) +
            (∑ j : Fin d, ‖inner 𝕜 (v i) (v' j)‖ ^ 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
    _ ≤ opB * schattenNorm 1 A := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∑ i : Fin d, TA.singularValues i *
                (2⁻¹ * ((∑ j : Fin d, ‖inner 𝕜 (w' j) (w i)‖ ^ 2) +
                  (∑ j : Fin d, ‖inner 𝕜 (v i) (v' j)‖ ^ 2)))
            ≤ ∑ i : Fin d, TA.singularValues i * (2⁻¹ * (1 + 1)) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (by linarith [hw_row i, hv_row i])
                  (TA.singularValues_nonneg _)
          _ = ∑ i : Fin d, TA.singularValues i :=
              Finset.sum_congr rfl fun i _ ↦ by norm_num
          _ = schattenNorm 1 A := hA1

/-- **Symmetric trace–operator-norm duality inequality**:
`‖(Bᴴ * A).trace‖ ≤ schattenNorm 1 B * ‖A‖`. -/
theorem norm_trace_conjTranspose_mul_le_schattenNorm_one_mul_opNorm
    (B A : Matrix n m 𝕜) :
    ‖(Bᴴ * A).trace‖ ≤ schattenNorm 1 B * ‖A‖ := by
  classical
  have htr : ‖(Bᴴ * A).trace‖ = ‖(Aᴴ * B).trace‖ := by
    have hconj : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← hconj, RCLike.star_def, RCLike.norm_conj]
  rw [htr, mul_comm]
  exact norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one A B

/-- **Attainment of the Schatten `1`-norm by a contraction**: for any `A : Matrix n m 𝕜`, there
exists `B : Matrix n m 𝕜` with `‖B‖ ≤ 1` and `(Bᴴ * A).trace = schattenNorm 1 A`. -/
theorem exists_opNorm_le_one_trace_conjTranspose_mul_eq (A : Matrix n m 𝕜) :
    ∃ B : Matrix n m 𝕜, ‖B‖ ≤ 1 ∧ (Bᴴ * A).trace = (schattenNorm 1 A : 𝕜) := by
  set TA : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n := Matrix.toEuclideanLin A
  let d := min (finrank 𝕜 (EuclideanSpace 𝕜 m)) (finrank 𝕜 (EuclideanSpace 𝕜 n))
  obtain ⟨v, w, hv, hw, hTA⟩ := LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne TA
  let TB : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    ∑ i : Fin d, (InnerProductSpace.rankOne 𝕜 (w i) (v i)).toLinearMap
  let B : Matrix n m 𝕜 := Matrix.of fun i j ↦ (TB (EuclideanSpace.basisFun m 𝕜 j)).ofLp i
  have hB_lin : Matrix.toEuclideanLin B = TB := by
    ext x i
    have hx : x = ∑ j : m, x.ofLp j • EuclideanSpace.basisFun m 𝕜 j :=
      ((EuclideanSpace.basisFun m 𝕜).sum_repr x).symm
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change (B *ᵥ x.ofLp) i = ∑ j : m, x.ofLp j * (TB (EuclideanSpace.basisFun m 𝕜 j)).ofLp i
    simp only [B, mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  refine ⟨B, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_def B]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hBx : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap B) x = TB x := by
      change Matrix.toEuclideanLin B x = TB x; rw [hB_lin]
    rw [hBx]
    have hTBx : TB x = ∑ i : Fin d, inner 𝕜 (v i) x • w i := by
      simp [TB, LinearMap.sum_apply, InnerProductSpace.rankOne_apply]
    have hsq : ‖TB x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hTBx]
      have horth := hw.inner_sum (fun i : Fin d ↦ inner 𝕜 (v i) x)
        (fun i : Fin d ↦ inner 𝕜 (v i) x) Finset.univ
      simp only [RCLike.conj_mul, inner_self_eq_norm_sq_to_K] at horth
      have hnorm : ‖∑ i : Fin d, inner 𝕜 (v i) x • w i‖ ^ 2 =
          ∑ i : Fin d, ‖inner 𝕜 (v i) x‖ ^ 2 := by
        exact_mod_cast horth
      rw [hnorm]
      exact hv.sum_inner_products_le x
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  · rw [← trace_adjoint_toEuclideanLin_comp, hB_lin,
      show Matrix.toEuclideanLin A = TA from rfl]
    conv_lhs => rw [hTA]
    have hsum_eq :
        LinearMap.trace 𝕜 (EuclideanSpace 𝕜 m)
          ((LinearMap.adjoint (∑ j : Fin d,
              (InnerProductSpace.rankOne 𝕜 (w j) (v j)).toLinearMap)) ∘ₗ
            ∑ i : Fin d, ((TA.singularValues i : ℝ) : 𝕜) •
              (InnerProductSpace.rankOne 𝕜 (w i) (v i)).toLinearMap) =
        ∑ j : Fin d, ((TA.singularValues j : ℝ) : 𝕜) := by
      rw [map_sum, linearMap_sum_comp, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [linearMap_comp_sum, map_sum, Finset.sum_eq_single j]
      · rw [LinearMap.comp_smul, map_smul, trace_adjoint_rankOne_comp_rankOne,
          orthonormal_iff_ite.mp hw, orthonormal_iff_ite.mp hv]
        simp
      · intro i _ hij
        rw [LinearMap.comp_smul, map_smul, trace_adjoint_rankOne_comp_rankOne,
          orthonormal_iff_ite.mp hw, ite_eq_right_iff.mpr (fun h ↦ absurd h hij.symm)]
        simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum_eq, ← RCLike.ofReal_sum, sum_min_finrank_singularValues_eq_schattenNorm_one A]

end SchattenMatrix

/-! ### Section 4: Russo–Dye Contraction for Positive Unital Maps and Trace-Norm Contraction -/

section Contraction

private lemma complex_linearMap_exists_eigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] (U : E →ₗ[ℂ] E) :
    ∃ μ : ℂ, Module.End.HasEigenvalue U μ := by
  have hne : (spectrum ℂ U).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional (𝕜 := ℂ) U
  obtain ⟨μ, hμ⟩ := hne
  exact ⟨μ, Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ⟩

private lemma unitary_spectral_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] :
    ∀ (d : ℕ) (U : E →ₗ[ℂ] E), LinearMap.adjoint U ∘ₗ U = LinearMap.id → finrank ℂ E = d →
      ∃ (e : OrthonormalBasis (Fin d) ℂ E) (z : Fin d → ℂ),
        (∀ i, ‖z i‖ = 1) ∧ U = ∑ i, z i • (InnerProductSpace.rankOne ℂ (e i) (e i)).toLinearMap
  | 0, U, _, hd => by
      have : Subsingleton E := Module.finrank_zero_iff.mp hd
      refine ⟨stdOrthonormalBasis ℂ E |>.reindex (finCongr hd), Fin.elim0,
        fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  | d + 1, U, hU, hd => by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ E)
      obtain ⟨μ, hμ⟩ := complex_linearMap_exists_eigenvalue U
      obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hv_eig
      set v₀ : E := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        simp [v₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
      have hv₀_eig : U v₀ = μ • v₀ := by
        have h1 : U ((‖v‖⁻¹ : ℝ) • v) = (‖v‖⁻¹ : ℝ) • U v :=
          LinearMap.map_smul_of_tower U (‖v‖⁻¹ : ℝ) v
        have h2 : (‖v‖⁻¹ : ℝ) • (μ • v) = μ • ((‖v‖⁻¹ : ℝ) • v) := smul_comm _ _ _
        change U (‖v‖⁻¹ • v) = μ • (‖v‖⁻¹ • v)
        rw [h1, hv_eig, h2]
      have hinner_pres (x y : E) : inner ℂ (U x) (U y) = inner ℂ x y := by
        rw [← LinearMap.adjoint_inner_left]
        exact congrArg (inner ℂ · y) (LinearMap.congr_fun hU x)
      have hμ_norm : ‖μ‖ = 1 := by
        have h1 : ‖U v₀‖ = ‖v₀‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
          have hvv := hinner_pres v₀ v₀
          rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hvv
          exact_mod_cast hvv
        rw [hv₀_eig, norm_smul, hv₀_norm, mul_one] at h1
        exact h1
      let H : Submodule ℂ E := (ℂ ∙ v₀)ᗮ
      have hH_inv : ∀ x ∈ H, U x ∈ H := by
        intro x hx
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
        have h0 : μ * inner ℂ (U x) v₀ = 0 := by
          calc μ * inner ℂ (U x) v₀ = inner ℂ (U x) (μ • v₀) := (inner_smul_right _ _ _).symm
            _ = inner ℂ (U x) (U v₀) := by rw [hv₀_eig]
            _ = inner ℂ x v₀ := hinner_pres x v₀
            _ = 0 := hx
        rcases mul_eq_zero.mp h0 with hμ0 | hres
        · exact absurd hμ0 (norm_ne_zero_iff.mp (by rw [hμ_norm]; exact one_ne_zero))
        · exact hres
      have hH_dim : finrank ℂ H = d := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ v₀)
        have hline : finrank ℂ (ℂ ∙ v₀) = 1 :=
          finrank_span_singleton (fun h ↦ by simp [h] at hv₀_norm)
        change finrank ℂ (ℂ ∙ v₀) + finrank ℂ H = finrank ℂ E at hsum
        omega
      let UH : H →ₗ[ℂ] H := U.restrict hH_inv
      have hUH : LinearMap.adjoint UH ∘ₗ UH = LinearMap.id := by
        ext x
        refine congrArg Subtype.val ?_
        refine ext_inner_right ℂ fun y : H ↦ ?_
        have hleft : inner ℂ (UH x) (UH y) = inner ℂ x y := by
          change inner ℂ (U x.val) (U y.val) = inner ℂ x.val y.val
          exact hinner_pres x.val y.val
        calc inner ℂ ((LinearMap.adjoint UH ∘ₗ UH) x) y
            = inner ℂ (UH x) (UH y) := by
              rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
          _ = inner ℂ x y := hleft
          _ = inner ℂ (LinearMap.id x) y := rfl
      obtain ⟨e', z', hz', hUH_eq⟩ := unitary_spectral_decomp d UH hUH hH_dim
      let eVec : Fin (d + 1) → E := Fin.cons v₀ (fun i ↦ (e' i : E))
      have heVec_orth : Orthonormal ℂ eVec := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
        · simp [eVec, inner_self_eq_norm_sq_to_K, hv₀_norm]
        · have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e' j').property
          have h0' : inner ℂ v₀ (e' j' : E) = 0 := by
            rw [← inner_conj_symm, h0, map_zero]
          simp [eVec, h0', (Fin.succ_ne_zero j').symm]
        · have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e' i').property
          simp [eVec, h0, Fin.succ_ne_zero]
        · simpa [eVec] using orthonormal_iff_ite.mp e'.orthonormal i' j'
      have heVec_span : (Submodule.span ℂ (Set.range eVec))ᗮ = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        rw [Submodule.mem_orthogonal] at hy
        have hy_v₀ : inner ℂ y v₀ = 0 := by
          have h1 := hy v₀ (Submodule.subset_span ⟨0, rfl⟩)
          rw [← inner_conj_symm, h1, map_zero]
        have hy_H : y ∈ H := (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hy_v₀
        let yH : H := ⟨y, hy_H⟩
        have hyH_orth : ∀ i : Fin d, inner ℂ (e' i) yH = 0 := fun i ↦
          hy (e' i : E) (Submodule.subset_span ⟨i.succ, rfl⟩)
        have hyH_zero : yH = 0 := by
          rw [← e'.sum_repr' yH]
          simp [hyH_orth]
        have hy_val : y = 0 := congrArg Subtype.val hyH_zero
        rw [Submodule.mem_bot]
        exact hy_val
      let e : OrthonormalBasis (Fin (d + 1)) ℂ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot heVec_orth heVec_span
      let z : Fin (d + 1) → ℂ := Fin.cons μ z'
      refine ⟨e, z, fun i ↦ Fin.cases hμ_norm hz' i, ?_⟩
      refine e.toBasis.ext fun k ↦ ?_
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        orthonormal_iff_ite.mp e.orthonormal, ite_smul, one_smul, zero_smul]
      have he_eq (i : Fin (d + 1)) : e i = eVec i := by
        simp [e, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
      simp_rw [he_eq]
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp [eVec, z, hv₀_eig]
      · have hact : U (eVec k'.succ) = (UH (e' k') : E) := rfl
        have he'_val : (UH (e' k') : E) = z' k' • (e' k' : E) := by
          have h1 : UH (e' k') = z' k' • e' k' := by
            simp [hUH_eq, LinearMap.sum_apply, LinearMap.smul_apply,
              ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
              orthonormal_iff_ite.mp e'.orthonormal, ite_smul, one_smul, zero_smul]
          exact congrArg (fun x : H ↦ (x : E)) h1
        have hrhs : (∑ i : Fin (d + 1), z i • if i = k'.succ then eVec i else 0) =
            z' k' • (e' k' : E) := by
          rw [Finset.sum_eq_single k'.succ]
          · simp [z, eVec]
          · intro i _ hik; simp [hik]
          · intro hk; exact absurd (Finset.mem_univ k'.succ) hk
        rw [hact, he'_val, hrhs]

private lemma posSemidef_inner_cauchySchwarz {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (u v : EuclideanSpace ℂ n) :
    ‖inner ℂ u (Matrix.toEuclideanLin A v)‖ ^ 2 ≤
      RCLike.re (inner ℂ u (Matrix.toEuclideanLin A u)) *
        RCLike.re (inner ℂ v (Matrix.toEuclideanLin A v)) := by
  let S : EuclideanSpace ℂ n := Matrix.toEuclideanLin (cfc Real.sqrt A) u
  let T : EuclideanSpace ℂ n := Matrix.toEuclideanLin (cfc Real.sqrt A) v
  have hsqrt : cfc Real.sqrt A * cfc Real.sqrt A = A := by
    rw [← cfc_mul Real.sqrt Real.sqrt A]
    have hfun : Set.EqOn (fun x ↦ Real.sqrt x * Real.sqrt x) id (spectrum ℝ A) := by
      intro x hx
      rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    rw [cfc_congr hfun, cfc_id ℝ A hA.1.isSelfAdjoint]
  have hsqrt_herm : (cfc Real.sqrt A).IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt A)
  have hinner (x y : EuclideanSpace ℂ n) :
      inner ℂ (Matrix.toEuclideanLin (cfc Real.sqrt A) x)
        (Matrix.toEuclideanLin (cfc Real.sqrt A) y) =
      inner ℂ x (Matrix.toEuclideanLin A y) := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hsqrt_herm.eq, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hsqrt]
  have hST : inner ℂ S T = inner ℂ u (Matrix.toEuclideanLin A v) := hinner u v
  have hSS : RCLike.re (inner ℂ S S) = RCLike.re (inner ℂ u (Matrix.toEuclideanLin A u)) := by
    rw [hinner u u]
  have hTT : RCLike.re (inner ℂ T T) = RCLike.re (inner ℂ v (Matrix.toEuclideanLin A v)) := by
    rw [hinner v v]
  rw [← hST, ← hSS, ← hTT, inner_self_eq_norm_sq, inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm S T) 2

private lemma opNorm_map_unitary_le_one {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : IsPositiveLinearMap Φ) (hu : IsUnitalLinearMap Φ)
    {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) :
    ‖Φ U‖ ≤ 1 := by
  have hU_lin : LinearMap.adjoint (Matrix.toEuclideanLin U) ∘ₗ Matrix.toEuclideanLin U =
      LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same, hU,
      Matrix.toLpLin_one]
  obtain ⟨e, z, hz, hdecomp⟩ :=
    unitary_spectral_decomp (Fintype.card n) (Matrix.toEuclideanLin U) hU_lin (by simp)
  let P (i : Fin (Fintype.card n)) : Matrix n n ℂ :=
    Matrix.of fun a b ↦ (e i).ofLp a * star ((e i).ofLp b)
  have hP_pos (i : Fin (Fintype.card n)) : (P i).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; simp [P, mul_comm], fun w ↦ ?_⟩
    have hquad : star w ⬝ᵥ (P i *ᵥ w) =
        (∑ a : n, star (w a) * (e i).ofLp a) * star (∑ b : n, star (w b) * (e i).ofLp b) := by
      simp only [dotProduct, mulVec, P, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        star_sum, star_mul, star_star, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hquad, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow (K := ℂ)]
    exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  have hP_sum : ∑ i : Fin (Fintype.card n), P i = 1 := by
    ext a b
    simp only [Matrix.sum_apply, P, Matrix.of_apply, Matrix.one_apply]
    have hparseval := e.sum_inner_mul_inner (EuclideanSpace.basisFun n ℂ a)
      (EuclideanSpace.basisFun n ℂ b)
    simp only [PiLp.inner_apply, RCLike.inner_apply, EuclideanSpace.basisFun_apply] at hparseval
    have hcomp (c x : n) :
        (EuclideanSpace.single c (1 : ℂ)).ofLp x = if x = c then 1 else 0 := by
      change (Pi.single c (1 : ℂ) : n → ℂ) x = if x = c then 1 else 0
      simp [Pi.single_apply]
    simp_rw [hcomp] at hparseval
    have hterm (i : Fin (Fintype.card n)) :
        (∑ x : n, (e i).ofLp x * (starRingEnd ℂ) (if x = a then (1 : ℂ) else 0)) *
          (∑ x : n, (if x = b then (1 : ℂ) else 0) * (starRingEnd ℂ) ((e i).ofLp x)) =
        (e i).ofLp a * star ((e i).ofLp b) := by
      have hs1 : ∑ x : n, (e i).ofLp x * (starRingEnd ℂ) (if x = a then (1 : ℂ) else 0) =
          (e i).ofLp a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hs2 : ∑ x : n, (if x = b then (1 : ℂ) else 0) * (starRingEnd ℂ) ((e i).ofLp x) =
          star ((e i).ofLp b) := by
        rw [Finset.sum_eq_single b]
        · simp [RCLike.star_def]
        · intro x _ hx; simp [hx]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      rw [hs1, hs2]
    have hleft :
        ∑ i : Fin (Fintype.card n), (e i).ofLp a * star ((e i).ofLp b) =
          ∑ x : n,
            (if x = b then (1 : ℂ) else 0) *
              (starRingEnd ℂ) (if x = a then (1 : ℂ) else 0) := by
      simp_rw [← hterm]
      exact hparseval
    rw [hleft]
    rcases eq_or_ne a b with rfl | hab
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rcases eq_or_ne x b with rfl | hxb
      · simp [hab.symm]
      · simp [hxb]
  have hU_eq : U = ∑ i : Fin (Fintype.card n), z i • P i := by
    apply Matrix.toEuclideanLin.injective
    rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    congr 1
    ext x a
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply, mulVec, dotProduct,
      P, Matrix.of_apply, Finset.sum_mul, RCLike.star_def]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hΦU : Φ U = ∑ i : Fin (Fintype.card n), z i • Φ (P i) := by
    rw [hU_eq, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul Φ (z i) (P i)
  have hΦP_sum : ∑ i : Fin (Fintype.card n), Φ (P i) = 1 := by
    rw [← map_sum, hP_sum, hu]
  rw [Matrix.l2_opNorm_def (Φ U)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  set w : EuclideanSpace ℂ m := Matrix.toEuclideanLin (Φ U) v
  suffices hinner : ‖inner ℂ w w‖ ≤ ‖w‖ * ‖v‖ by
    have hnorm : ‖inner ℂ w w‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow (K := ℂ), RCLike.norm_ofReal,
        abs_of_nonneg (sq_nonneg ‖w‖)]
    rw [hnorm, sq] at hinner
    rcases eq_or_ne ‖w‖ 0 with hw0 | hw_pos
    · change ‖w‖ ≤ ‖v‖; rw [hw0]; exact norm_nonneg v
    · exact le_of_mul_le_mul_left hinner (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw_pos))
  calc ‖inner ℂ w (Matrix.toEuclideanLin (Φ U) v)‖
      = ‖∑ i : Fin (Fintype.card n), z i * inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) v)‖ := by
        rw [hΦU, map_sum, LinearMap.sum_apply, inner_sum]
        refine congrArg norm (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [map_smul, LinearMap.smul_apply, inner_smul_right]
    _ ≤ ∑ i : Fin (Fintype.card n), ‖inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) v)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, hz i, one_mul]
    _ ≤ ∑ i : Fin (Fintype.card n),
          Real.sqrt (RCLike.re (inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) w))) *
            Real.sqrt (RCLike.re (inner ℂ v (Matrix.toEuclideanLin (Φ (P i)) v))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcs := posSemidef_inner_cauchySchwarz (hΦ (hP_pos i)) w v
        have ha : 0 ≤ RCLike.re (inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) w)) := by
          have hdot := (hΦ (hP_pos i)).re_dotProduct_nonneg w.ofLp
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          exact hdot
        rw [← Real.sqrt_mul ha]
        exact Real.le_sqrt_of_sq_le hcs
    _ ≤ Real.sqrt (∑ i : Fin (Fintype.card n),
            RCLike.re (inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) w))) *
          Real.sqrt (∑ i : Fin (Fintype.card n),
            RCLike.re (inner ℂ v (Matrix.toEuclideanLin (Φ (P i)) v))) := by
        have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun i ↦ Real.sqrt (RCLike.re (inner ℂ w (Matrix.toEuclideanLin (Φ (P i)) w))))
          (fun i ↦ Real.sqrt (RCLike.re (inner ℂ v (Matrix.toEuclideanLin (Φ (P i)) v))))
        refine hcauchy.trans_eq ?_
        congr 2
        · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ?_
          have hdot := (hΦ (hP_pos i)).re_dotProduct_nonneg w.ofLp
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          exact hdot
        · refine Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt ?_
          have hdot := (hΦ (hP_pos i)).re_dotProduct_nonneg v.ofLp
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          exact hdot
    _ = ‖w‖ * ‖v‖ := by
        have hsum_id (x : EuclideanSpace ℂ m) :
            ∑ i : Fin (Fintype.card n),
              RCLike.re (inner ℂ x (Matrix.toEuclideanLin (Φ (P i)) x)) = ‖x‖ ^ 2 := by
          have h1 : (∑ i : Fin (Fintype.card n),
              inner ℂ x (Matrix.toEuclideanLin (Φ (P i)) x)) = inner ℂ x x := by
            rw [← inner_sum]
            congr 1
            have : (∑ i : Fin (Fintype.card n), Matrix.toEuclideanLin (Φ (P i))) x =
                Matrix.toEuclideanLin (∑ i : Fin (Fintype.card n), Φ (P i)) x := by
              rw [map_sum]
            rw [← LinearMap.sum_apply, this, hΦP_sum, Matrix.toLpLin_one, LinearMap.id_apply]
          rw [← map_sum, h1, inner_self_eq_norm_sq]
        rw [hsum_id w, hsum_id v, Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)]

/-- **Russo–Dye / Choi contraction theorem**: every positive unital linear map
`Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is a contraction in the Euclidean operator norm. -/
theorem IsPositiveLinearMap.opNorm_map_le_of_isUnital {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hΦ : IsPositiveLinearMap Φ) (hu : IsUnitalLinearMap Φ) (X : Matrix n n ℂ) :
    ‖Φ X‖ ≤ ‖X‖ := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  set opX := ‖X‖
  have hopX_pos : 0 < opX := norm_pos_iff.mpr hX
  suffices hunit : ∀ Y : Matrix n n ℂ, ‖Y‖ ≤ 1 → ‖Φ Y‖ ≤ 1 by
    have hY_norm : ‖(opX⁻¹ : ℂ) • X‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hopX_pos.le, inv_mul_cancel₀ hopX_pos.ne']
    have hres := hunit ((opX⁻¹ : ℂ) • X) hY_norm
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hopX_pos.le] at hres
    simpa only [mul_one] using (inv_mul_le_iff₀ hopX_pos).mp hres
  intro Y hY
  set TY : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin Y
  let d' := min (finrank ℂ (EuclideanSpace ℂ n)) (finrank ℂ (EuclideanSpace ℂ n))
  have hd : d' = Fintype.card n := by simp [d']
  obtain ⟨v, w, hv, hw, hTY⟩ := LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne TY
  have hv_span : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hlin : LinearIndependent ℂ v := hv.linearIndependent
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) =
        Module.finrank ℂ (EuclideanSpace ℂ n) := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
      exact hd.trans finrank_euclideanSpace.symm
    have htop : Submodule.span ℂ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hcard
    rw [htop] at hx
    have hx0 : inner ℂ x x = 0 := (Submodule.mem_orthogonal ⊤ x).mp hx x trivial
    rw [inner_self_eq_zero] at hx0
    rw [hx0]; exact Submodule.zero_mem _
  have hw_span : (Submodule.span ℂ (Set.range w))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hlin : LinearIndependent ℂ w := hw.linearIndependent
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) =
        Module.finrank ℂ (EuclideanSpace ℂ n) := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
      exact hd.trans finrank_euclideanSpace.symm
    have htop : Submodule.span ℂ (Set.range w) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hcard
    rw [htop] at hx
    have hx0 : inner ℂ x x = 0 := (Submodule.mem_orthogonal ⊤ x).mp hx x trivial
    rw [inner_self_eq_zero] at hx0
    rw [hx0]; exact Submodule.zero_mem _
  let bv : OrthonormalBasis (Fin d') ℂ (EuclideanSpace ℂ n) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv hv_span
  let bw : OrthonormalBasis (Fin d') ℂ (EuclideanSpace ℂ n) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hw hw_span
  have hs_le (i : Fin d') : TY.singularValues i ≤ 1 := by
    have h0 : TY.singularValues i ≤ TY.singularValues 0 :=
      TY.singularValues_antitone (Nat.zero_le _)
    rw [← TY.norm_toContinuousLinearMap_eq_singularValues_zero] at h0
    exact h0.trans ((Matrix.l2_opNorm_def Y).symm ▸ hY)
  let θ (i : Fin d') : ℝ := Real.arccos (TY.singularValues i)
  let z₁ (i : Fin d') : ℂ := Complex.exp (Complex.I * (θ i : ℂ))
  let z₂ (i : Fin d') : ℂ := Complex.exp (-(Complex.I * (θ i : ℂ)))
  have hz_avg (i : Fin d') : (2⁻¹ : ℂ) * (z₁ i + z₂ i) = (TY.singularValues i : ℂ) := by
    have hcos : Complex.cos (θ i : ℂ) = (2⁻¹ : ℂ) * (z₁ i + z₂ i) := by
      dsimp only [z₁, z₂]
      rw [Complex.cos, div_eq_inv_mul]
      congr 1
      have harg1 : (θ i : ℂ) * Complex.I = Complex.I * (θ i : ℂ) := by ring
      have harg2 : -(θ i : ℂ) * Complex.I = -(Complex.I * (θ i : ℂ)) := by ring
      rw [harg1, harg2]
    rw [← hcos, ← Complex.ofReal_cos,
      Real.cos_arccos (by linarith [TY.singularValues_nonneg i]) (hs_le i)]
  let makeU (z : Fin d' → ℂ) : Matrix n n ℂ :=
    Matrix.of fun a b ↦
      ((∑ i : Fin d', z i • (InnerProductSpace.rankOne ℂ (bw i) (bv i)).toLinearMap)
        (EuclideanSpace.basisFun n ℂ b)).ofLp a
  have hU_lin (z : Fin d' → ℂ) :
      Matrix.toEuclideanLin (makeU z) =
        ∑ i : Fin d', z i • (InnerProductSpace.rankOne ℂ (bw i) (bv i)).toLinearMap := by
    ext x a
    have hx : x = ∑ b : n, x.ofLp b • EuclideanSpace.basisFun n ℂ b :=
      ((EuclideanSpace.basisFun n ℂ).sum_repr x).symm
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    change (makeU z *ᵥ x.ofLp) a =
      ∑ b : n, x.ofLp b *
        ((∑ i : Fin d', z i • (InnerProductSpace.rankOne ℂ (bw i) (bv i)).toLinearMap)
          (EuclideanSpace.basisFun n ℂ b)).ofLp a
    simp only [makeU, mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hU_unitary (z : Fin d' → ℂ) (hz : ∀ i, ‖z i‖ = 1) : (makeU z)ᴴ * makeU z = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext; intro x
    refine ext_inner_right ℂ fun y : EuclideanSpace ℂ n ↦ ?_
    have h1 : inner ℂ (Matrix.toEuclideanLin ((makeU z)ᴴ * makeU z) x) y =
        inner ℂ (Matrix.toEuclideanLin (makeU z) x) (Matrix.toEuclideanLin (makeU z) y) := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [h1, hU_lin]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    rw [sum_inner]
    have hleft_sum :
        ∑ i : Fin d',
            ⟪z i • ⟪bv i, x⟫_ℂ • bw i,
              ∑ j : Fin d', z j • ⟪bv j, y⟫_ℂ • bw j⟫_ℂ =
          ∑ i : Fin d', (star (z i * ⟪bv i, x⟫_ℂ)) * (z i * ⟪bv i, y⟫_ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [smul_smul, inner_sum, inner_smul_left]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_right, bw.inner_eq_one, mul_one]; rfl
      · intro j _ hij
        rw [inner_smul_right, bw.inner_eq_zero hij.symm, mul_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hleft_sum]
    have hterm (i : Fin d') :
        star (z i * inner ℂ (bv i) x) * (z i * inner ℂ (bv i) y) =
          inner ℂ x (bv i) * inner ℂ (bv i) y := by
      have hconj : star (z i * inner ℂ (bv i) x) = star (z i) * inner ℂ x (bv i) := by
        rw [star_mul, mul_comm, RCLike.star_def, inner_conj_symm]
      have hz_sq : star (z i) * z i = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
        have hnsq : Complex.normSq (z i) = ‖z i‖ ^ 2 := Complex.normSq_eq_norm_sq (z i)
        rw [hnsq, hz i, one_pow, Complex.ofReal_one]
      rw [hconj]
      calc (star (z i) * inner ℂ x (bv i)) * (z i * inner ℂ (bv i) y)
          = (star (z i) * z i) * (inner ℂ x (bv i) * inner ℂ (bv i) y) := by ring
        _ = inner ℂ x (bv i) * inner ℂ (bv i) y := by rw [hz_sq, one_mul]
    simp_rw [hterm, bv.sum_inner_mul_inner x y]
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hY_eq : Y = (2⁻¹ : ℂ) • (makeU z₁ + makeU z₂) := by
    apply Matrix.toEuclideanLin.injective
    rw [map_smul, map_add, hU_lin, hU_lin,
      show Matrix.toEuclideanLin Y = TY from rfl, hTY, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbv : bv i = v i := by simp [bv, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    have hbw : bw i = w i := by simp [bw, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
    rw [hbv, hbw, ← add_smul, smul_smul, hz_avg i]
    rfl
  have hz₁_norm (i : Fin d') : ‖z₁ i‖ = 1 := by
    dsimp [z₁]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz₂_norm (i : Fin d') : ‖z₂ i‖ = 1 := by
    dsimp [z₂]
    have harg : -(Complex.I * (θ i : ℂ)) = ((-θ i : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hY_eq, map_smul, map_add]
  calc ‖(2⁻¹ : ℂ) • (Φ (makeU z₁) + Φ (makeU z₂))‖
      ≤ ‖(2⁻¹ : ℂ)‖ * (‖Φ (makeU z₁)‖ + ‖Φ (makeU z₂)‖) := by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ 2⁻¹ * (1 + 1) := by
        have h2 : ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) := by norm_num
        rw [h2]
        gcongr
        · exact opNorm_map_unitary_le_one hΦ hu (hU_unitary z₁ hz₁_norm)
        · exact opNorm_map_unitary_le_one hΦ hu (hU_unitary z₂ hz₂_norm)
    _ = 1 := by norm_num

/-- **Trace-norm contraction for positive trace-preserving maps**: every positive trace-preserving
linear map `Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is a contraction in the Schatten `1`-norm. -/
theorem IsPositiveLinearMap.schattenNorm_one_map_le_of_isTracePreserving
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΨ : IsPositiveLinearMap Ψ)
    (htp : IsTracePreservingLinearMap Ψ) (X : Matrix n n ℂ) :
    schattenNorm 1 (Ψ X) ≤ schattenNorm 1 X := by
  obtain ⟨B, hB_op, hB_tr⟩ := exists_opNorm_le_one_trace_conjTranspose_mul_eq (Ψ X)
  have hΨ_adj_pos : IsPositiveLinearMap (hsAdjoint Ψ) := hΨ.toHsAdjoint
  have hΨ_adj_unital : IsUnitalLinearMap (hsAdjoint Ψ) :=
    (isUnitalLinearMap_hsAdjoint_iff Ψ).mpr htp
  have htr : ((hsAdjoint Ψ B)ᴴ * X).trace = (schattenNorm 1 (Ψ X) : ℂ) := by
    rw [trace_conjTranspose_hsAdjoint_mul]
    exact hB_tr
  calc schattenNorm 1 (Ψ X)
      = ‖(schattenNorm 1 (Ψ X) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (schattenNorm_nonneg 1 (Ψ X))]
    _ = ‖((hsAdjoint Ψ B)ᴴ * X).trace‖ := by rw [← htr]
    _ ≤ ‖hsAdjoint Ψ B‖ * schattenNorm 1 X :=
        norm_trace_conjTranspose_mul_le_opNorm_mul_schattenNorm_one (hsAdjoint Ψ B) X
    _ ≤ 1 * schattenNorm 1 X :=
        mul_le_mul_of_nonneg_right
          ((hΨ_adj_pos.opNorm_map_le_of_isUnital hΨ_adj_unital B).trans hB_op)
          (schattenNorm_nonneg 1 X)
    _ = schattenNorm 1 X := one_mul _

end Contraction

/-! ### Section 5: Non-Vacuity Witness (Matrix Transpose Map on `Fin 2`) -/

section Witness

/-- The matrix transpose linear map `X ↦ Xᵀ` on `Matrix n n 𝕜`. -/
def transposeLinearMap (𝕜 n : Type*) [CommSemiring 𝕜] :
    Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun X := Xᵀ
  map_add' _ _ := transpose_add _ _
  map_smul' _ _ := transpose_smul _ _

@[simp] theorem transposeLinearMap_apply {𝕜 n : Type*} [CommSemiring 𝕜] (X : Matrix n n 𝕜) :
    transposeLinearMap 𝕜 n X = Xᵀ := rfl

/-- The transpose linear map is self-adjoint with respect to `hsAdjoint`. -/
@[simp] theorem hsAdjoint_transposeLinearMap {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] :
    hsAdjoint (transposeLinearMap 𝕜 n) = transposeLinearMap 𝕜 n := by
  refine hsAdjoint_eq_of_trace_conjTranspose_mul_eq
    (transposeLinearMap 𝕜 n) (transposeLinearMap 𝕜 n) fun Y X ↦ ?_
  rw [transposeLinearMap_apply, transposeLinearMap_apply, ← trace_transpose (Yᴴ * Xᵀ),
    transpose_mul, transpose_transpose, trace_mul_comm]
  rfl

/-- The transpose linear map is positive on `Matrix n n ℂ`. -/
theorem isPositiveLinearMap_transposeLinearMap (n : Type*) :
    IsPositiveLinearMap (transposeLinearMap ℂ n) := by
  intro A hA
  exact hA.transpose

/-- The transpose linear map is unital. -/
theorem isUnitalLinearMap_transposeLinearMap (n : Type*) [DecidableEq n] :
    IsUnitalLinearMap (transposeLinearMap ℂ n) := by
  simp [IsUnitalLinearMap]

/-- The transpose linear map is trace-preserving. -/
theorem isTracePreservingLinearMap_transposeLinearMap (n : Type*) [Fintype n] :
    IsTracePreservingLinearMap (transposeLinearMap ℂ n) := fun X ↦ trace_transpose X

/-- Concrete `Fin 2` witness: `transposeLinearMap ℂ (Fin 2)` is a nontrivial unital, positive,
and trace-preserving linear map on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_positive_unital_map_fin_two :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      Φ ≠ LinearMap.id ∧ IsPositiveLinearMap Φ ∧ IsUnitalLinearMap Φ ∧
        IsTracePreservingLinearMap Φ := by
  refine ⟨transposeLinearMap ℂ (Fin 2), fun h ↦ ?_,
    isPositiveLinearMap_transposeLinearMap (Fin 2),
    isUnitalLinearMap_transposeLinearMap (Fin 2),
    isTracePreservingLinearMap_transposeLinearMap (Fin 2)⟩
  have h1 := congrFun (congrFun (LinearMap.congr_fun h (Matrix.single 0 1 1)) 1) 0
  simp at h1

end Witness

end Matrix
