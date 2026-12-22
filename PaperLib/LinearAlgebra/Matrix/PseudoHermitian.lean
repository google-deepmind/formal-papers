module

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.SesquilinearForm.Adjoint
public import Mathlib.Algebra.Field.ZMod

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Pseudo-Hermitian, Quasi-Hermitian, and Weakly Pseudo-Hermitian Matrices

Linear-algebraic and spectral theory of matrices satisfying $A^* = \eta A \eta^{-1}$ over
commutative star rings, partially ordered star rings, fields, and `RCLike` scalar fields
($\mathbb{R}$ and $\mathbb{C}$), following Mostafazadeh (2002, 2006, 2010), Solombrino (2002), and
Albeverio–Günther–Kuzhel (2009, 2010):

1. **Three-tier hierarchy and algebraic permanence**: `PaperLib.Matrix.IsWeaklyPseudoHermitianWith`,
   `PaperLib.Matrix.IsWeaklyPseudoHermitian`, `PaperLib.Matrix.IsPseudoHermitianWith`,
   `PaperLib.Matrix.IsPseudoHermitian`, `PaperLib.Matrix.IsQuasiHermitianWith`, and
   `PaperLib.Matrix.IsQuasiHermitian`, with division-free criteria ($A^* \eta = \eta A$),
   identity-metric bridges to `Matrix.IsHermitian`, ring closure, conjugate transpose duality under
   $(\eta^{-1})^*$, and similarity covariance.
2. **Krein sesquilinear form bridge**: `PaperLib.Matrix.kreinSesqForm` $(u, v) \mapsto u^* \eta v$
   on $n \to R$, identifying $\eta$-pseudo-Hermiticity with `LinearMap.IsSesqSelfAdjoint`.
3. **Conjugate-symmetric spectrum**: `PaperLib.Matrix.charpoly_conjTranspose`, star-invariance of
   $\chi_A(X)$, self-adjointness of $\mathrm{tr}(A)$ and $\det(A)$, and conjugate pairing of
   characteristic roots and vector eigenvalues.
4. **Quasi-Hermitian reality and Jordan-chain simplicity**: over `[RCLike 𝕜]`, reality of vector
   eigenvalues ($\mu^* = \mu$, $\mathrm{Im}(\mu) = 0$) and collapse of generalized eigenspaces.
5. **Two-by-two exceptional points**: `PaperLib.Matrix.IsExceptionalPoint2`, discriminant and
   trace-zero criteria when $2 \neq 0$, `ZMod 2` sharpness, and quasi-Hermitian exclusion.
6. **Pauli-$Z$ Krein trichotomy and Solombrino separation**: `PaperLib.Matrix.pauliZKreinMetric`,
   entrywise characterization, explicit non-Hermitian witnesses for all three spectral phases, and
   `PaperLib.Matrix.solombrinoMetric`.

## Main declarations

* `PaperLib.Matrix.IsWeaklyPseudoHermitianWith`, `PaperLib.Matrix.IsWeaklyPseudoHermitian`,
  `PaperLib.Matrix.IsPseudoHermitianWith`, `PaperLib.Matrix.IsPseudoHermitian`,
  `PaperLib.Matrix.IsQuasiHermitianWith`, `PaperLib.Matrix.IsQuasiHermitian`,
  `PaperLib.Matrix.isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq`,
  `PaperLib.Matrix.isPseudoHermitianWith_iff_conjTranspose_mul_eq`,
  `PaperLib.Matrix.IsPseudoHermitianWith.conjTranspose`,
  `PaperLib.Matrix.IsPseudoHermitianWith.conj_mul_inv`.
* `PaperLib.Matrix.kreinSesqForm`, `PaperLib.Matrix.isSesqSelfAdjoint_kreinSesqForm_toLin'_iff`,
  `PaperLib.Matrix.isPseudoHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm`,
  `PaperLib.Matrix.charpoly_conjTranspose`,
  `PaperLib.Matrix.IsWeaklyPseudoHermitianWith.charpoly_map_starRingEnd`,
  `PaperLib.Matrix.IsWeaklyPseudoHermitianWith.exists_eigenvector_star_iff`.
* `PaperLib.Matrix.IsQuasiHermitianWith.star_eigenvalue_eq_self`,
  `PaperLib.Matrix.IsQuasiHermitianWith.sub_smul_one_mulVec_eq_zero_of_sq`,
  `PaperLib.Matrix.IsExceptionalPoint2`,
  `PaperLib.Matrix.isExceptionalPoint2_iff_trace_sq_eq_four_mul_det`,
  `PaperLib.Matrix.isExceptionalPoint2_iff_det_eq_zero_of_trace_eq_zero`,
  `PaperLib.Matrix.IsQuasiHermitian.not_isExceptionalPoint2`, `PaperLib.Matrix.pauliZKreinMetric`,
  `PaperLib.Matrix.pauliZRealRegimeWitness`, `PaperLib.Matrix.pauliZComplexRegimeWitness`,
  `PaperLib.Matrix.pauliZExceptionalWitness`, `PaperLib.Matrix.solombrinoMetric`.

## References

* Bijan Bagchi, Sauvik Sen, *Artificial Hawking radiation, weak pseudo-Hermiticity and Weyl
  semimetal blackhole analogy*, arXiv:2208.00599 (2022) (source licensed under CC0 1.0).
-/

public section

open Polynomial
open scoped ComplexOrder
open _root_.Matrix

namespace PaperLib.Matrix

/-! ### Part 1: Three-Tier Metric Hierarchy and Algebraic Permanence -/

section HierarchyRing
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- A matrix $A \in M_n(R)$ is **weakly pseudo-Hermitian with respect to $\eta$** (Solombrino,
2002) if $\eta$ is invertible in $M_n(R)$ and $A^* = \eta A \eta^{-1}$. -/
@[expose] def IsWeaklyPseudoHermitianWith (A η : Matrix n n R) : Prop := IsUnit η ∧ Aᴴ = η * A * η⁻¹

/-- Definitional expansion of `PaperLib.Matrix.IsWeaklyPseudoHermitianWith`. -/
theorem isWeaklyPseudoHermitianWith_def (A η : Matrix n n R) :
    IsWeaklyPseudoHermitianWith A η = (IsUnit η ∧ Aᴴ = η * A * η⁻¹) := rfl

@[simp, grind =] theorem isWeaklyPseudoHermitianWith_iff {A η : Matrix n n R} :
    IsWeaklyPseudoHermitianWith A η ↔ IsUnit η ∧ Aᴴ = η * A * η⁻¹ := Iff.rfl

/-- Projection to invertibility of $\eta$ from `IsWeaklyPseudoHermitianWith A η`. -/
theorem IsWeaklyPseudoHermitianWith.isUnit {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : IsUnit η := h.1

/-- Projection to $A^* = \eta A \eta^{-1}$ from `IsWeaklyPseudoHermitianWith A η`. -/
theorem IsWeaklyPseudoHermitianWith.conjTranspose_eq {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : Aᴴ = η * A * η⁻¹ := h.2

/-- **Division-free intertwining criterion for weak pseudo-Hermiticity**: $A$ is weakly
pseudo-Hermitian with respect to $\eta$ if and only if $\eta$ is a unit and $A^* \eta = \eta A$. -/
theorem isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq {A η : Matrix n n R} :
    IsWeaklyPseudoHermitianWith A η ↔ IsUnit η ∧ Aᴴ * η = η * A := by
  rw [isWeaklyPseudoHermitianWith_iff]
  refine and_congr_right fun hη ↦ ?_
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp hη
  refine ⟨fun h ↦ by rw [h, Matrix.mul_assoc, nonsing_inv_mul η hd, Matrix.mul_one], fun h ↦ ?_⟩
  calc Aᴴ = Aᴴ * (η * η⁻¹) := by rw [mul_nonsing_inv η hd, Matrix.mul_one]
    _ = (Aᴴ * η) * η⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = η * A * η⁻¹ := by rw [h]

/-- Intertwining identity $A^* \eta = \eta A$ extracted from `IsWeaklyPseudoHermitianWith A η`. -/
theorem IsWeaklyPseudoHermitianWith.conjTranspose_mul_eq {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : Aᴴ * η = η * A :=
  (isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq.mp h).2

/-- A matrix $A \in M_n(R)$ is **weakly pseudo-Hermitian** if $A$ is weakly pseudo-Hermitian with
respect to some metric $\eta \in M_n(R)$. -/
@[expose] def IsWeaklyPseudoHermitian (A : Matrix n n R) : Prop :=
  ∃ η : Matrix n n R, IsWeaklyPseudoHermitianWith A η

/-- Definitional expansion of `PaperLib.Matrix.IsWeaklyPseudoHermitian`. -/
theorem isWeaklyPseudoHermitian_def (A : Matrix n n R) :
    IsWeaklyPseudoHermitian A = ∃ η : Matrix n n R, IsWeaklyPseudoHermitianWith A η := rfl

@[grind =] theorem isWeaklyPseudoHermitian_iff {A : Matrix n n R} :
    IsWeaklyPseudoHermitian A ↔ ∃ η : Matrix n n R, IsWeaklyPseudoHermitianWith A η := Iff.rfl

/-- Witnessing `IsWeaklyPseudoHermitian A` from `IsWeaklyPseudoHermitianWith A η`. -/
theorem IsWeaklyPseudoHermitianWith.isWeaklyPseudoHermitian {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : IsWeaklyPseudoHermitian A := ⟨η, h⟩

/-- A matrix $A \in M_n(R)$ is **pseudo-Hermitian with respect to $\eta$** (Mostafazadeh, 2002) if
$\eta$ is Hermitian ($\eta^* = \eta$) and $A$ is weakly pseudo-Hermitian with respect to $\eta$. -/
@[expose] def IsPseudoHermitianWith (A η : Matrix n n R) : Prop :=
  η.IsHermitian ∧ IsWeaklyPseudoHermitianWith A η

/-- Definitional expansion of `PaperLib.Matrix.IsPseudoHermitianWith`. -/
theorem isPseudoHermitianWith_def (A η : Matrix n n R) :
    IsPseudoHermitianWith A η = (η.IsHermitian ∧ IsWeaklyPseudoHermitianWith A η) := rfl

@[simp, grind =] theorem isPseudoHermitianWith_iff {A η : Matrix n n R} :
    IsPseudoHermitianWith A η ↔ η.IsHermitian ∧ IsWeaklyPseudoHermitianWith A η := Iff.rfl

/-- Projection to Hermiticity of $\eta$ from `IsPseudoHermitianWith A η`. -/
theorem IsPseudoHermitianWith.isHermitian_metric {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : η.IsHermitian := h.1

/-- Every $\eta$-pseudo-Hermitian matrix is $\eta$-weakly pseudo-Hermitian. -/
theorem IsPseudoHermitianWith.isWeaklyPseudoHermitianWith {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : IsWeaklyPseudoHermitianWith A η := h.2

/-- Projection to invertibility of $\eta$ from `IsPseudoHermitianWith A η`. -/
theorem IsPseudoHermitianWith.isUnit {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : IsUnit η := h.2.1

/-- Projection to $A^* = \eta A \eta^{-1}$ from `IsPseudoHermitianWith A η`. -/
theorem IsPseudoHermitianWith.conjTranspose_eq {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : Aᴴ = η * A * η⁻¹ := h.2.2

/-- Projection to $A^* \eta = \eta A$ from `IsPseudoHermitianWith A η`. -/
theorem IsPseudoHermitianWith.conjTranspose_mul_eq {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : Aᴴ * η = η * A := h.2.conjTranspose_mul_eq

/-- **Division-free intertwining criterion for pseudo-Hermiticity**: $A$ is $\eta$-pseudo-Hermitian
if and only if $\eta$ is Hermitian, $\eta$ is a unit, and $A^* \eta = \eta A$. -/
theorem isPseudoHermitianWith_iff_conjTranspose_mul_eq {A η : Matrix n n R} :
    IsPseudoHermitianWith A η ↔ η.IsHermitian ∧ IsUnit η ∧ Aᴴ * η = η * A := by
  rw [isPseudoHermitianWith_def, isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]

/-- A matrix $A \in M_n(R)$ is **pseudo-Hermitian** if $A$ is pseudo-Hermitian with respect to some
Hermitian invertible metric $\eta \in M_n(R)$. -/
@[expose] def IsPseudoHermitian (A : Matrix n n R) : Prop :=
  ∃ η : Matrix n n R, IsPseudoHermitianWith A η

/-- Definitional expansion of `PaperLib.Matrix.IsPseudoHermitian`. -/
theorem isPseudoHermitian_def (A : Matrix n n R) :
    IsPseudoHermitian A = ∃ η : Matrix n n R, IsPseudoHermitianWith A η := rfl

@[grind =] theorem isPseudoHermitian_iff {A : Matrix n n R} :
    IsPseudoHermitian A ↔ ∃ η : Matrix n n R, IsPseudoHermitianWith A η := Iff.rfl

/-- Witnessing `IsPseudoHermitian A` from `IsPseudoHermitianWith A η`. -/
theorem IsPseudoHermitianWith.isPseudoHermitian {A η : Matrix n n R}
    (h : IsPseudoHermitianWith A η) : IsPseudoHermitian A := ⟨η, h⟩

/-- Every pseudo-Hermitian matrix is weakly pseudo-Hermitian. -/
theorem IsPseudoHermitian.isWeaklyPseudoHermitian {A : Matrix n n R} (h : IsPseudoHermitian A) :
    IsWeaklyPseudoHermitian A := let ⟨η, hη⟩ := h; ⟨η, hη.isWeaklyPseudoHermitianWith⟩

/-- A matrix $A \in M_n(R)$ over a partially ordered commutative star ring $R$ is
**quasi-Hermitian with respect to $\eta$** (Mostafazadeh, 2010) if $\eta$ is positive definite and
$A$ is weakly pseudo-Hermitian with respect to $\eta$. -/
@[expose] def IsQuasiHermitianWith [PartialOrder R] (A η : Matrix n n R) : Prop :=
  η.PosDef ∧ IsWeaklyPseudoHermitianWith A η

/-- Definitional expansion of `PaperLib.Matrix.IsQuasiHermitianWith`. -/
theorem isQuasiHermitianWith_def [PartialOrder R] (A η : Matrix n n R) :
    IsQuasiHermitianWith A η = (η.PosDef ∧ IsWeaklyPseudoHermitianWith A η) := rfl

@[simp, grind =] theorem isQuasiHermitianWith_iff [PartialOrder R] {A η : Matrix n n R} :
    IsQuasiHermitianWith A η ↔ η.PosDef ∧ IsWeaklyPseudoHermitianWith A η := Iff.rfl

/-- Projection to positive definiteness of $\eta$ from `IsQuasiHermitianWith A η`. -/
theorem IsQuasiHermitianWith.posDef_metric [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : η.PosDef := h.1

/-- Every $\eta$-quasi-Hermitian matrix is $\eta$-weakly pseudo-Hermitian. -/
theorem IsQuasiHermitianWith.isWeaklyPseudoHermitianWith [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : IsWeaklyPseudoHermitianWith A η := h.2

/-- Every $\eta$-quasi-Hermitian matrix is $\eta$-pseudo-Hermitian. -/
theorem IsQuasiHermitianWith.isPseudoHermitianWith [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : IsPseudoHermitianWith A η := ⟨h.1.isHermitian, h.2⟩

/-- Projection to invertibility of $\eta$ from `IsQuasiHermitianWith A η`. -/
theorem IsQuasiHermitianWith.isUnit [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : IsUnit η := h.2.1

/-- Projection to $A^* = \eta A \eta^{-1}$ from `IsQuasiHermitianWith A η`. -/
theorem IsQuasiHermitianWith.conjTranspose_eq [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : Aᴴ = η * A * η⁻¹ := h.2.2

/-- Projection to $A^* \eta = \eta A$ from `IsQuasiHermitianWith A η`. -/
theorem IsQuasiHermitianWith.conjTranspose_mul_eq [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : Aᴴ * η = η * A := h.2.conjTranspose_mul_eq

/-- **Division-free intertwining criterion for quasi-Hermiticity**: $A$ is $\eta$-quasi-Hermitian
if and only if $\eta$ is positive definite, $\eta$ is a unit, and $A^* \eta = \eta A$. -/
theorem isQuasiHermitianWith_iff_conjTranspose_mul_eq [PartialOrder R] {A η : Matrix n n R} :
    IsQuasiHermitianWith A η ↔ η.PosDef ∧ IsUnit η ∧ Aᴴ * η = η * A := by
  rw [isQuasiHermitianWith_def, isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]

/-- A matrix $A \in M_n(R)$ over a partially ordered commutative star ring $R$ is
**quasi-Hermitian** if $A$ is quasi-Hermitian with respect to some positive definite invertible
metric $\eta \in M_n(R)$. -/
@[expose] def IsQuasiHermitian [PartialOrder R] (A : Matrix n n R) : Prop :=
  ∃ η : Matrix n n R, IsQuasiHermitianWith A η

/-- Definitional expansion of `PaperLib.Matrix.IsQuasiHermitian`. -/
theorem isQuasiHermitian_def [PartialOrder R] (A : Matrix n n R) :
    IsQuasiHermitian A = ∃ η : Matrix n n R, IsQuasiHermitianWith A η := rfl

@[grind =] theorem isQuasiHermitian_iff [PartialOrder R] {A : Matrix n n R} :
    IsQuasiHermitian A ↔ ∃ η : Matrix n n R, IsQuasiHermitianWith A η := Iff.rfl

/-- Witnessing `IsQuasiHermitian A` from `IsQuasiHermitianWith A η`. -/
theorem IsQuasiHermitianWith.isQuasiHermitian [PartialOrder R] {A η : Matrix n n R}
    (h : IsQuasiHermitianWith A η) : IsQuasiHermitian A := ⟨η, h⟩

/-- Every quasi-Hermitian matrix is pseudo-Hermitian. -/
theorem IsQuasiHermitian.isPseudoHermitian [PartialOrder R] {A : Matrix n n R}
    (h : IsQuasiHermitian A) : IsPseudoHermitian A :=
  let ⟨η, hη⟩ := h; ⟨η, hη.isPseudoHermitianWith⟩

/-- Every quasi-Hermitian matrix is weakly pseudo-Hermitian. -/
theorem IsQuasiHermitian.isWeaklyPseudoHermitian [PartialOrder R] {A : Matrix n n R}
    (h : IsQuasiHermitian A) : IsWeaklyPseudoHermitian A :=
  h.isPseudoHermitian.isWeaklyPseudoHermitian

/-- Every Hermitian matrix is weakly pseudo-Hermitian with respect to the identity metric $1$. -/
theorem IsHermitian.isWeaklyPseudoHermitianWith_one {A : Matrix n n R} (hA : A.IsHermitian) :
    IsWeaklyPseudoHermitianWith A 1 := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨isUnit_one, by rw [hA.eq, Matrix.mul_one, Matrix.one_mul]⟩

/-- Weak pseudo-Hermiticity with respect to $1$ is equivalent to Hermiticity. -/
theorem isWeaklyPseudoHermitianWith_one_iff {A : Matrix n n R} :
    IsWeaklyPseudoHermitianWith A 1 ↔ A.IsHermitian := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq, Matrix.mul_one, Matrix.one_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isUnit_one, h.eq⟩⟩

/-- Every Hermitian matrix is pseudo-Hermitian with respect to the identity metric $1$. -/
theorem IsHermitian.isPseudoHermitianWith_one {A : Matrix n n R} (hA : A.IsHermitian) :
    IsPseudoHermitianWith A 1 := ⟨isHermitian_one, IsHermitian.isWeaklyPseudoHermitianWith_one hA⟩

/-- Pseudo-Hermiticity with respect to $1$ is equivalent to Hermiticity. -/
theorem isPseudoHermitianWith_one_iff {A : Matrix n n R} :
    IsPseudoHermitianWith A 1 ↔ A.IsHermitian := by
  rw [isPseudoHermitianWith_def, isWeaklyPseudoHermitianWith_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isHermitian_one, h⟩⟩

/-- Over a proper star-ordered commutative ring, every Hermitian matrix is quasi-Hermitian with
respect to the identity metric $1$. -/
theorem IsHermitian.isQuasiHermitianWith_one [PartialOrder R] [StarOrderedRing R] [IsProperStar R]
    {A : Matrix n n R} (hA : A.IsHermitian) : IsQuasiHermitianWith A 1 :=
  ⟨PosDef.one, IsHermitian.isWeaklyPseudoHermitianWith_one hA⟩

/-- Over a proper star-ordered commutative ring, quasi-Hermiticity with respect to $1$ is
equivalent to Hermiticity. -/
theorem isQuasiHermitianWith_one_iff [PartialOrder R] [StarOrderedRing R] [IsProperStar R]
    {A : Matrix n n R} : IsQuasiHermitianWith A 1 ↔ A.IsHermitian := by
  rw [isQuasiHermitianWith_def, isWeaklyPseudoHermitianWith_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨PosDef.one, h⟩⟩

/-- The zero matrix is weakly pseudo-Hermitian with respect to any invertible metric $\eta$. -/
theorem isWeaklyPseudoHermitianWith_zero {η : Matrix n n R} (hη : IsUnit η) :
    IsWeaklyPseudoHermitianWith (0 : Matrix n n R) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]; simp [hη]

/-- The identity matrix is weakly pseudo-Hermitian with respect to any invertible metric $\eta$. -/
theorem isWeaklyPseudoHermitianWith_one_left {η : Matrix n n R} (hη : IsUnit η) :
    IsWeaklyPseudoHermitianWith (1 : Matrix n n R) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]; simp [hη]

/-- The zero matrix is pseudo-Hermitian with respect to any Hermitian invertible metric $\eta$. -/
theorem isPseudoHermitianWith_zero {η : Matrix n n R} (hη_herm : η.IsHermitian) (hη : IsUnit η) :
    IsPseudoHermitianWith (0 : Matrix n n R) η := ⟨hη_herm, isWeaklyPseudoHermitianWith_zero hη⟩

/-- The identity matrix is pseudo-Hermitian with respect to any Hermitian invertible metric
$\eta$. -/
theorem isPseudoHermitianWith_one_left {η : Matrix n n R} (hη_herm : η.IsHermitian)
    (hη : IsUnit η) : IsPseudoHermitianWith (1 : Matrix n n R) η :=
  ⟨hη_herm, isWeaklyPseudoHermitianWith_one_left hη⟩

/-- The zero matrix is quasi-Hermitian with respect to any positive definite invertible metric
$\eta$. -/
theorem isQuasiHermitianWith_zero [PartialOrder R] {η : Matrix n n R} (hη_pos : η.PosDef)
    (hη : IsUnit η) : IsQuasiHermitianWith (0 : Matrix n n R) η :=
  ⟨hη_pos, isWeaklyPseudoHermitianWith_zero hη⟩

/-- The identity matrix is quasi-Hermitian with respect to any positive definite invertible metric
$\eta$. -/
theorem isQuasiHermitianWith_one_left [PartialOrder R] {η : Matrix n n R} (hη_pos : η.PosDef)
    (hη : IsUnit η) : IsQuasiHermitianWith (1 : Matrix n n R) η :=
  ⟨hη_pos, isWeaklyPseudoHermitianWith_one_left hη⟩

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under addition. -/
theorem IsWeaklyPseudoHermitianWith.add {A B η : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) (hB : IsWeaklyPseudoHermitianWith B η) :
    IsWeaklyPseudoHermitianWith (A + B) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨hA.isUnit, by rw [conjTranspose_add, Matrix.add_mul, hA.conjTranspose_mul_eq,
    hB.conjTranspose_mul_eq, Matrix.mul_add]⟩

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under negation. -/
theorem IsWeaklyPseudoHermitianWith.neg {A η : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) : IsWeaklyPseudoHermitianWith (-A) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨hA.isUnit, by rw [conjTranspose_neg, Matrix.neg_mul, hA.conjTranspose_mul_eq,
    Matrix.mul_neg]⟩

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under subtraction. -/
theorem IsWeaklyPseudoHermitianWith.sub {A B η : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) (hB : IsWeaklyPseudoHermitianWith B η) :
    IsWeaklyPseudoHermitianWith (A - B) η := by rw [sub_eq_add_neg]; exact hA.add hB.neg

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under self-adjoint scalar
multiplication. -/
theorem IsWeaklyPseudoHermitianWith.smul {A η : Matrix n n R} {c : R} (hc : IsSelfAdjoint c)
    (hA : IsWeaklyPseudoHermitianWith A η) : IsWeaklyPseudoHermitianWith (c • A) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨hA.isUnit, by rw [conjTranspose_smul, hc.star_eq, Matrix.smul_mul,
    hA.conjTranspose_mul_eq, Matrix.mul_smul]⟩

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under natural powers $A^k$. -/
theorem IsWeaklyPseudoHermitianWith.pow {A η : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) (k : ℕ) : IsWeaklyPseudoHermitianWith (A ^ k) η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨hA.isUnit, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      hA.conjTranspose_mul_eq, Matrix.mul_assoc, ← pow_succ', ← pow_succ]

/-- Weak pseudo-Hermiticity with respect to $\eta$ is closed under nonsingular inversion when $A$
is invertible. -/
theorem IsWeaklyPseudoHermitianWith.inv {A η : Matrix n n R} (hA_unit : IsUnit A)
    (hA : IsWeaklyPseudoHermitianWith A η) : IsWeaklyPseudoHermitianWith A⁻¹ η := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  have hdA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA_unit
  have hdAH : IsUnit Aᴴ.det := det_conjTranspose A ▸ hdA.star
  refine ⟨hA.isUnit, ?_⟩
  rw [conjTranspose_nonsing_inv]
  calc Aᴴ⁻¹ * η = Aᴴ⁻¹ * (η * (A * A⁻¹)) := by rw [mul_nonsing_inv A hdA, Matrix.mul_one]
    _ = (Aᴴ⁻¹ * Aᴴ) * (η * A⁻¹) := by
        rw [← Matrix.mul_assoc η, ← hA.conjTranspose_mul_eq]; simp only [Matrix.mul_assoc]
    _ = η * A⁻¹ := by rw [nonsing_inv_mul Aᴴ hdAH, Matrix.one_mul]

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under addition. -/
theorem IsPseudoHermitianWith.add {A B η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) (hB : IsPseudoHermitianWith B η) :
    IsPseudoHermitianWith (A + B) η := ⟨hA.1, hA.2.add hB.2⟩

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under negation. -/
theorem IsPseudoHermitianWith.neg {A η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) : IsPseudoHermitianWith (-A) η := ⟨hA.1, hA.2.neg⟩

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under subtraction. -/
theorem IsPseudoHermitianWith.sub {A B η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) (hB : IsPseudoHermitianWith B η) :
    IsPseudoHermitianWith (A - B) η := ⟨hA.1, hA.2.sub hB.2⟩

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under self-adjoint scalar
multiplication. -/
theorem IsPseudoHermitianWith.smul {A η : Matrix n n R} {c : R} (hc : IsSelfAdjoint c)
    (hA : IsPseudoHermitianWith A η) : IsPseudoHermitianWith (c • A) η := ⟨hA.1, hA.2.smul hc⟩

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under natural powers $A^k$. -/
theorem IsPseudoHermitianWith.pow {A η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) (k : ℕ) : IsPseudoHermitianWith (A ^ k) η :=
  ⟨hA.1, hA.2.pow k⟩

/-- Pseudo-Hermiticity with respect to $\eta$ is closed under nonsingular inversion when $A$ is
invertible. -/
theorem IsPseudoHermitianWith.inv {A η : Matrix n n R} (hA_unit : IsUnit A)
    (hA : IsPseudoHermitianWith A η) : IsPseudoHermitianWith A⁻¹ η := ⟨hA.1, hA.2.inv hA_unit⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under addition. -/
theorem IsQuasiHermitianWith.add [PartialOrder R] {A B η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) (hB : IsQuasiHermitianWith B η) :
    IsQuasiHermitianWith (A + B) η := ⟨hA.1, hA.2.add hB.2⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under negation. -/
theorem IsQuasiHermitianWith.neg [PartialOrder R] {A η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) : IsQuasiHermitianWith (-A) η := ⟨hA.1, hA.2.neg⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under subtraction. -/
theorem IsQuasiHermitianWith.sub [PartialOrder R] {A B η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) (hB : IsQuasiHermitianWith B η) :
    IsQuasiHermitianWith (A - B) η := ⟨hA.1, hA.2.sub hB.2⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under self-adjoint scalar multiplication. -/
theorem IsQuasiHermitianWith.smul [PartialOrder R] {A η : Matrix n n R} {c : R}
    (hc : IsSelfAdjoint c) (hA : IsQuasiHermitianWith A η) :
    IsQuasiHermitianWith (c • A) η := ⟨hA.1, hA.2.smul hc⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under natural powers $A^k$. -/
theorem IsQuasiHermitianWith.pow [PartialOrder R] {A η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) (k : ℕ) : IsQuasiHermitianWith (A ^ k) η :=
  ⟨hA.1, hA.2.pow k⟩

/-- Quasi-Hermiticity with respect to $\eta$ is closed under nonsingular inversion when $A$ is
invertible. -/
theorem IsQuasiHermitianWith.inv [PartialOrder R] {A η : Matrix n n R} (hA_unit : IsUnit A)
    (hA : IsQuasiHermitianWith A η) : IsQuasiHermitianWith A⁻¹ η := ⟨hA.1, hA.2.inv hA_unit⟩

private lemma posDef_conjTranspose_mul_mul_inv [PartialOrder R] {η P : Matrix n n R}
    (hη : η.PosDef) (hP : IsUnit P) : ((P⁻¹)ᴴ * η * P⁻¹).PosDef :=
  (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_nonsing_inv_iff.mpr hP)).mpr hη

/-- If $A$ is weakly pseudo-Hermitian with respect to $\eta$, then $A^*$ is weakly
pseudo-Hermitian with respect to $(\eta^{-1})^*$. -/
theorem IsWeaklyPseudoHermitianWith.conjTranspose {A η : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) : IsWeaklyPseudoHermitianWith Aᴴ (η⁻¹)ᴴ := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  have hη_inv : IsUnit η⁻¹ := isUnit_nonsing_inv_iff.mpr hA.isUnit
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp hA.isUnit
  refine ⟨by simpa only [star_eq_conjTranspose] using hη_inv.star, ?_⟩
  have hinv_eq : η⁻¹ * Aᴴ = A * η⁻¹ := by
    calc η⁻¹ * Aᴴ = η⁻¹ * (Aᴴ * η) * η⁻¹ := by
          rw [Matrix.mul_assoc η⁻¹, Matrix.mul_assoc, mul_nonsing_inv η hd, Matrix.mul_one]
      _ = (η⁻¹ * η) * A * η⁻¹ := by simp only [hA.conjTranspose_mul_eq, Matrix.mul_assoc]
      _ = A * η⁻¹ := by rw [nonsing_inv_mul η hd, Matrix.one_mul]
  simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose hinv_eq

/-- If $A$ is pseudo-Hermitian with respect to $\eta$, then $A^*$ is pseudo-Hermitian with respect
to $(\eta^{-1})^*$. -/
theorem IsPseudoHermitianWith.conjTranspose {A η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) : IsPseudoHermitianWith Aᴴ (η⁻¹)ᴴ :=
  ⟨hA.1.inv.conjTranspose, hA.2.conjTranspose⟩

/-- If $A$ is pseudo-Hermitian with respect to $\eta$, then $A^*$ is pseudo-Hermitian with respect
to $\eta^{-1}$. -/
theorem IsPseudoHermitianWith.conjTranspose_inv {A η : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) : IsPseudoHermitianWith Aᴴ η⁻¹ :=
  hA.1.inv.eq ▸ hA.conjTranspose

/-- If $A$ is quasi-Hermitian with respect to $\eta$, then $A^*$ is quasi-Hermitian with respect
to $(\eta^{-1})^*$. -/
theorem IsQuasiHermitianWith.conjTranspose [PartialOrder R] {A η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) : IsQuasiHermitianWith Aᴴ (η⁻¹)ᴴ := by
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp hA.isUnit
  have hpos : ((η⁻¹)ᴴ).PosDef := by
    have h := posDef_conjTranspose_mul_mul_inv hA.1 hA.isUnit
    rwa [Matrix.mul_assoc, mul_nonsing_inv η hd, Matrix.mul_one] at h
  exact ⟨hpos, hA.2.conjTranspose⟩

/-- If $A$ is quasi-Hermitian with respect to $\eta$, then $A^*$ is quasi-Hermitian with respect
to $\eta^{-1}$. -/
theorem IsQuasiHermitianWith.conjTranspose_inv [PartialOrder R] {A η : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) : IsQuasiHermitianWith Aᴴ η⁻¹ :=
  hA.1.isHermitian.inv.eq ▸ hA.conjTranspose

/-- **Similarity covariance of weak pseudo-Hermiticity**: for any invertible matrix $P$, if $A$ is
weakly pseudo-Hermitian with respect to $\eta$, then $P A P^{-1}$ is weakly pseudo-Hermitian with
respect to $(P^{-1})^* \eta P^{-1}$. -/
theorem IsWeaklyPseudoHermitianWith.conj_mul_inv {A η P : Matrix n n R}
    (hA : IsWeaklyPseudoHermitianWith A η) (hP : IsUnit P) :
    IsWeaklyPseudoHermitianWith (P * A * P⁻¹) ((P⁻¹)ᴴ * η * P⁻¹) := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  have hPinv : IsUnit P⁻¹ := isUnit_nonsing_inv_iff.mpr hP
  have hPinvH : IsUnit (P⁻¹)ᴴ := by simpa only [star_eq_conjTranspose] using hPinv.star
  have hdP : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  refine ⟨(hPinvH.mul hA.isUnit).mul hPinv, ?_⟩
  have hPP : Pᴴ * (P⁻¹)ᴴ = 1 := by
    rw [← conjTranspose_mul, nonsing_inv_mul P hdP, conjTranspose_one]
  calc (P * A * P⁻¹)ᴴ * ((P⁻¹)ᴴ * η * P⁻¹)
      = (P⁻¹)ᴴ * Aᴴ * (Pᴴ * (P⁻¹)ᴴ) * η * P⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (P⁻¹)ᴴ * (Aᴴ * η) * P⁻¹ := by rw [hPP, Matrix.mul_one, Matrix.mul_assoc (P⁻¹)ᴴ]
    _ = (P⁻¹)ᴴ * η * (P⁻¹ * P) * A * P⁻¹ := by
        rw [hA.conjTranspose_mul_eq, nonsing_inv_mul P hdP, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = ((P⁻¹)ᴴ * η * P⁻¹) * (P * A * P⁻¹) := by simp only [Matrix.mul_assoc]

/-- **Similarity covariance of pseudo-Hermiticity**: for any invertible matrix $P$, if $A$ is
pseudo-Hermitian with respect to $\eta$, then $P A P^{-1}$ is pseudo-Hermitian with respect to
$(P^{-1})^* \eta P^{-1}$. -/
theorem IsPseudoHermitianWith.conj_mul_inv {A η P : Matrix n n R}
    (hA : IsPseudoHermitianWith A η) (hP : IsUnit P) :
    IsPseudoHermitianWith (P * A * P⁻¹) ((P⁻¹)ᴴ * η * P⁻¹) :=
  ⟨isHermitian_conjTranspose_mul_mul P⁻¹ hA.1, hA.2.conj_mul_inv hP⟩

/-- **Similarity covariance of quasi-Hermiticity**: for any invertible matrix $P$, if $A$ is
quasi-Hermitian with respect to $\eta$, then $P A P^{-1}$ is quasi-Hermitian with respect to
$(P^{-1})^* \eta P^{-1}$. -/
theorem IsQuasiHermitianWith.conj_mul_inv [PartialOrder R] {A η P : Matrix n n R}
    (hA : IsQuasiHermitianWith A η) (hP : IsUnit P) :
    IsQuasiHermitianWith (P * A * P⁻¹) ((P⁻¹)ᴴ * η * P⁻¹) :=
  ⟨posDef_conjTranspose_mul_mul_inv hA.1 hP, hA.2.conj_mul_inv hP⟩

/-- Existential weak pseudo-Hermiticity is preserved under similarity $P A P^{-1}$ ($P$ a unit). -/
theorem IsWeaklyPseudoHermitian.conj_mul_inv {A P : Matrix n n R}
    (hA : IsWeaklyPseudoHermitian A) (hP : IsUnit P) : IsWeaklyPseudoHermitian (P * A * P⁻¹) :=
  let ⟨_, hη⟩ := hA; ⟨_, hη.conj_mul_inv hP⟩

/-- Existential pseudo-Hermiticity is preserved under similarity $P A P^{-1}$ ($P$ a unit). -/
theorem IsPseudoHermitian.conj_mul_inv {A P : Matrix n n R}
    (hA : IsPseudoHermitian A) (hP : IsUnit P) : IsPseudoHermitian (P * A * P⁻¹) :=
  let ⟨_, hη⟩ := hA; ⟨_, hη.conj_mul_inv hP⟩

/-- Existential quasi-Hermiticity is preserved under similarity $P A P^{-1}$ ($P$ a unit). -/
theorem IsQuasiHermitian.conj_mul_inv [PartialOrder R] {A P : Matrix n n R}
    (hA : IsQuasiHermitian A) (hP : IsUnit P) : IsQuasiHermitian (P * A * P⁻¹) :=
  let ⟨_, hη⟩ := hA; ⟨_, hη.conj_mul_inv hP⟩

end HierarchyRing

section HierarchyField
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K] [PartialOrder K]

/-- Over a partially ordered star field $K$, positive definiteness of $\eta$ automatically implies
invertibility of $\eta$, so $A$ is $\eta$-quasi-Hermitian if and only if $\eta$ is positive
definite and $A^* \eta = \eta A$. -/
theorem isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq {A η : Matrix n n K} :
    IsQuasiHermitianWith A η ↔ η.PosDef ∧ Aᴴ * η = η * A := by
  rw [isQuasiHermitianWith_iff_conjTranspose_mul_eq]
  exact ⟨fun ⟨hp, _, hmul⟩ ↦ ⟨hp, hmul⟩, fun ⟨hp, hmul⟩ ↦ ⟨hp, hp.isUnit, hmul⟩⟩

end HierarchyField

/-! ### Part 2: Krein Sesquilinear Form Bridge -/

section KreinBridge
variable {n R : Type*} [Fintype n] [CommRing R] [StarRing R]

/-- The **Krein sesquilinear form** $\langle u, v \rangle_\eta = u^* \eta v$ on $n \to R$
associated to a metric matrix $\eta \in M_n(R)$, star-semilinear in its first argument and
$R$-linear in its second argument. -/
@[expose] def kreinSesqForm (η : Matrix n n R) : (n → R) →ₗ⋆[R] (n → R) →ₗ[R] R :=
  LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R) (fun u v ↦ star u ⬝ᵥ (η *ᵥ v))
    (fun u₁ u₂ v ↦ by rw [star_add, add_dotProduct])
    (fun c u v ↦ by rw [star_smul, smul_dotProduct, starRingEnd_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [mulVec_add, dotProduct_add])
    (fun c u v ↦ by rw [mulVec_smul, dotProduct_smul, RingHom.id_apply, smul_eq_mul])

/-- Definitional expansion of `PaperLib.Matrix.kreinSesqForm`. -/
theorem kreinSesqForm_def (η : Matrix n n R) :
    kreinSesqForm η = LinearMap.mk₂'ₛₗ (starRingEnd R) (RingHom.id R)
      (fun u v ↦ star u ⬝ᵥ (η *ᵥ v))
      (fun u₁ u₂ v ↦ by rw [star_add, add_dotProduct])
      (fun c u v ↦ by rw [star_smul, smul_dotProduct, starRingEnd_apply, smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [mulVec_add, dotProduct_add])
      (fun c u v ↦ by rw [mulVec_smul, dotProduct_smul, RingHom.id_apply, smul_eq_mul]) := rfl

@[simp, grind =] theorem kreinSesqForm_apply (η : Matrix n n R) (u v : n → R) :
    kreinSesqForm η u v = star u ⬝ᵥ (η *ᵥ v) := rfl

private lemma kreinSesqForm_single_single [DecidableEq n] (η : Matrix n n R) (i j : n) :
    kreinSesqForm η (Pi.single i 1) (Pi.single j 1) = η i j := by
  have hst : star (Pi.single i 1 : n → R) = Pi.single i 1 := by
    ext k; by_cases hk : k = i <;> simp [hk]
  rw [kreinSesqForm_apply, hst, single_one_dotProduct, mulVec_single_one]; rfl

/-- `kreinSesqForm η` is star-symmetric if and only if $\eta$ is Hermitian. -/
theorem isSymm_kreinSesqForm_iff {η : Matrix n n R} :
    (kreinSesqForm η).IsSymm ↔ η.IsHermitian := by
  classical
  refine ⟨fun h ↦ IsHermitian.ext fun i j ↦ ?_, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · have hij := h.eq (Pi.single j 1) (Pi.single i 1)
    rwa [kreinSesqForm_single_single, kreinSesqForm_single_single, starRingEnd_apply] at hij
  · rw [kreinSesqForm_apply, kreinSesqForm_apply, starRingEnd_apply]
    exact h.star_dotProduct_mulVec_comm u v

/-- Over a partially ordered commutative star ring, `kreinSesqForm η` is positive definite if and
only if $\eta$ is positive definite. -/
theorem isPosDef_kreinSesqForm_iff [PartialOrder R] {η : Matrix n n R} :
    (kreinSesqForm η).IsPosDef ↔ η.PosDef := by
  rw [LinearMap.isPosDef_iff, posDef_iff_dotProduct_mulVec, isSymm_kreinSesqForm_iff]; rfl

variable [DecidableEq n]

/-- **Unconditional sesquilinear self-adjointness criterion**: left multiplication `A.toLin'` is
`kreinSesqForm η`-self-adjoint if and only if $A^* \eta = \eta A$. -/
theorem isSesqSelfAdjoint_kreinSesqForm_toLin'_iff {A η : Matrix n n R} :
    LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑A.toLin' ↔ Aᴴ * η = η * A := by
  have hL (u v : n → R) : kreinSesqForm η (A.toLin' u) v = kreinSesqForm (Aᴴ * η) u v := by
    rw [toLin'_apply', mulVecLin_apply, kreinSesqForm_apply, kreinSesqForm_apply, star_mulVec,
      dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
  have hR (u v : n → R) : kreinSesqForm η u (A.toLin' v) = kreinSesqForm (η * A) u v := by
    rw [toLin'_apply', mulVecLin_apply, kreinSesqForm_apply, kreinSesqForm_apply, mulVec_mulVec]
  rw [LinearMap.isSesqSelfAdjoint_iff]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h u v ↦ by rw [hL, hR, h]⟩
  have hij := h (Pi.single i 1) (Pi.single j 1)
  rwa [hL, hR, kreinSesqForm_single_single, kreinSesqForm_single_single] at hij

/-- When $\eta$ is invertible, $A$ is weakly pseudo-Hermitian with respect to $\eta$ if and only if
`A.toLin'` is self-adjoint with respect to `kreinSesqForm η`. -/
theorem isWeaklyPseudoHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm {A η : Matrix n n R}
    (hη : IsUnit η) :
    IsWeaklyPseudoHermitianWith A η ↔
      LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑A.toLin' := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq,
    isSesqSelfAdjoint_kreinSesqForm_toLin'_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hη, h⟩⟩

/-- **Krein sesquilinear self-adjointness characterization of pseudo-Hermiticity**: for a Hermitian
invertible metric $\eta$, $A$ is $\eta$-pseudo-Hermitian if and only if `A.toLin'` is self-adjoint
with respect to `kreinSesqForm η`. -/
theorem isPseudoHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm {A η : Matrix n n R}
    (hη_herm : η.IsHermitian) (hη_unit : IsUnit η) :
    IsPseudoHermitianWith A η ↔
      LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑A.toLin' := by
  rw [isPseudoHermitianWith_def,
    isWeaklyPseudoHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm hη_unit]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hη_herm, h⟩⟩

/-- Over a partially ordered star field $K$, for a positive definite metric $\eta$, $A$ is
$\eta$-quasi-Hermitian if and only if `A.toLin'` is self-adjoint with respect to
`kreinSesqForm η`. -/
theorem isQuasiHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm
    {K : Type*} [Field K] [StarRing K] [PartialOrder K] {A η : Matrix n n K} (hη : η.PosDef) :
    IsQuasiHermitianWith A η ↔
      LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑A.toLin' := by
  rw [isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq,
    isSesqSelfAdjoint_kreinSesqForm_toLin'_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hη, h⟩⟩

end KreinBridge

/-! ### Part 3: Conjugate-Symmetric Spectrum of Weakly Pseudo-Hermitian Matrices -/

section ConjugateSpectrum
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- The characteristic polynomial of $A^*$ equals the coefficientwise star-conjugate of
$\chi_A$: $\chi_{A^*}(X) = \chi_A^\star(X)$. -/
theorem charpoly_conjTranspose (A : Matrix n n R) :
    Aᴴ.charpoly = A.charpoly.map (starRingEnd R) := by
  change (Aᵀ.map (starRingEnd R)).charpoly = A.charpoly.map (starRingEnd R)
  rw [charpoly_map, charpoly_transpose]

/-- Every matrix weakly pseudo-Hermitian with respect to $\eta$ has star-self-conjugate
characteristic polynomial: $\chi_A^\star(X) = \chi_A(X)$. -/
theorem IsWeaklyPseudoHermitianWith.charpoly_map_starRingEnd {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : A.charpoly.map (starRingEnd R) = A.charpoly := by
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp h.isUnit
  rw [← charpoly_conjTranspose, h.conjTranspose_eq, charpoly_mul_comm, ← Matrix.mul_assoc,
    nonsing_inv_mul η hd, Matrix.one_mul]

/-- Every weakly pseudo-Hermitian matrix has star-self-conjugate characteristic polynomial. -/
theorem IsWeaklyPseudoHermitian.charpoly_map_starRingEnd {A : Matrix n n R}
    (h : IsWeaklyPseudoHermitian A) : A.charpoly.map (starRingEnd R) = A.charpoly :=
  let ⟨_, hη⟩ := h; hη.charpoly_map_starRingEnd

/-- Every matrix weakly pseudo-Hermitian with respect to $\eta$ has self-adjoint trace. -/
theorem IsWeaklyPseudoHermitianWith.isSelfAdjoint_trace {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : IsSelfAdjoint A.trace := by
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp h.isUnit
  rw [isSelfAdjoint_iff, ← trace_conjTranspose, h.conjTranspose_eq, trace_mul_comm,
    ← Matrix.mul_assoc, nonsing_inv_mul η hd, Matrix.one_mul]

/-- Every weakly pseudo-Hermitian matrix has self-adjoint trace. -/
theorem IsWeaklyPseudoHermitian.isSelfAdjoint_trace {A : Matrix n n R}
    (h : IsWeaklyPseudoHermitian A) : IsSelfAdjoint A.trace :=
  let ⟨_, hη⟩ := h; hη.isSelfAdjoint_trace

/-- Every matrix weakly pseudo-Hermitian with respect to $\eta$ has self-adjoint determinant. -/
theorem IsWeaklyPseudoHermitianWith.isSelfAdjoint_det {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) : IsSelfAdjoint A.det := by
  have hd : IsUnit η.det := (isUnit_iff_isUnit_det η).mp h.isUnit
  rw [isSelfAdjoint_iff, ← det_conjTranspose, h.conjTranspose_eq, det_mul, det_mul,
    mul_right_comm η.det A.det η⁻¹.det, ← det_mul η η⁻¹, mul_nonsing_inv η hd, det_one, one_mul]

/-- Every weakly pseudo-Hermitian matrix has self-adjoint determinant. -/
theorem IsWeaklyPseudoHermitian.isSelfAdjoint_det {A : Matrix n n R}
    (h : IsWeaklyPseudoHermitian A) : IsSelfAdjoint A.det :=
  let ⟨_, hη⟩ := h; hη.isSelfAdjoint_det

/-- For a matrix weakly pseudo-Hermitian with respect to $\eta$, $\mu^\star$ is a root of $\chi_A$
if and only if $\mu$ is a root of $\chi_A$. -/
theorem IsWeaklyPseudoHermitianWith.isRoot_charpoly_star_iff {A η : Matrix n n R}
    (h : IsWeaklyPseudoHermitianWith A η) (μ : R) :
    Polynomial.IsRoot A.charpoly (star μ) ↔ Polynomial.IsRoot A.charpoly μ := by
  have heval : A.charpoly.eval (star μ) = star (A.charpoly.eval μ) := by
    conv_lhs => rw [← h.charpoly_map_starRingEnd]
    simpa only [starRingEnd_apply] using
      Polynomial.eval_map_apply (starRingEnd R) μ (p := A.charpoly)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, heval, star_eq_zero]

/-- For a weakly pseudo-Hermitian matrix, $\mu^\star$ is a root of $\chi_A$ if and only if $\mu$ is
a root of $\chi_A$. -/
theorem IsWeaklyPseudoHermitian.isRoot_charpoly_star_iff {A : Matrix n n R}
    (h : IsWeaklyPseudoHermitian A) (μ : R) :
    Polynomial.IsRoot A.charpoly (star μ) ↔ Polynomial.IsRoot A.charpoly μ :=
  let ⟨_, hη⟩ := h; hη.isRoot_charpoly_star_iff μ

end ConjugateSpectrum

section ConjugateEigenvaluesField
variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]

/-- Over a star field $K$, if $A$ is weakly pseudo-Hermitian with respect to $\eta$, then
$\mu^\star$ is a vector eigenvalue of $A$ if and only if $\mu$ is a vector eigenvalue of $A$. -/
theorem IsWeaklyPseudoHermitianWith.exists_eigenvector_star_iff {A η : Matrix n n K}
    (h : IsWeaklyPseudoHermitianWith A η) (μ : K) :
    (∃ v ≠ 0, A *ᵥ v = (star μ) • v) ↔ ∃ v ≠ 0, A *ᵥ v = μ • v := by
  rw [← Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul,
    ← Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul]
  exact h.isRoot_charpoly_star_iff μ

/-- Over a star field $K$, if $A$ is weakly pseudo-Hermitian, then $\mu^\star$ is a vector
eigenvalue of $A$ if and only if $\mu$ is a vector eigenvalue of $A$. -/
theorem IsWeaklyPseudoHermitian.exists_eigenvector_star_iff {A : Matrix n n K}
    (h : IsWeaklyPseudoHermitian A) (μ : K) :
    (∃ v ≠ 0, A *ᵥ v = (star μ) • v) ↔ ∃ v ≠ 0, A *ᵥ v = μ • v :=
  let ⟨_, hη⟩ := h; hη.exists_eigenvector_star_iff μ

end ConjugateEigenvaluesField

/-! ### Part 4: Quasi-Hermitian Reality and Jordan-Chain Simplicity over `RCLike` -/

section QuasiHermitianRCLike
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **Eigenvalue reality for $\eta$-quasi-Hermitian matrices**: over `[RCLike 𝕜]`, every vector
eigenvalue $\mu$ ($v \neq 0$, $A v = \mu v$) of an $\eta$-quasi-Hermitian matrix satisfies
$\mu^\star = \mu$. -/
theorem IsQuasiHermitianWith.star_eigenvalue_eq_self {A η : Matrix n n 𝕜}
    (hA : IsQuasiHermitianWith A η) {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : star μ = μ := by
  have hself : LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑A.toLin' :=
    (isQuasiHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm hA.posDef_metric).mp hA
  have hvv : kreinSesqForm η v v ≠ 0 := ne_of_gt (hA.posDef_metric.dotProduct_mulVec_pos hv)
  exact hself.map_eigenvalue_eq_self (by simpa [toLin'_apply', mulVecLin_apply] using heig) hvv

/-- Over `[RCLike 𝕜]`, every vector eigenvalue of a quasi-Hermitian matrix satisfies
$\mu^\star = \mu$. -/
theorem IsQuasiHermitian.star_eigenvalue_eq_self {A : Matrix n n 𝕜}
    (hA : IsQuasiHermitian A) {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : star μ = μ :=
  let ⟨_, hη⟩ := hA; hη.star_eigenvalue_eq_self hv heig

/-- Over `[RCLike 𝕜]`, every vector eigenvalue of an $\eta$-quasi-Hermitian matrix has vanishing
imaginary part. -/
theorem IsQuasiHermitianWith.im_eigenvalue_eq_zero {A η : Matrix n n 𝕜}
    (hA : IsQuasiHermitianWith A η) {v : n → 𝕜} {μ : 𝕜} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : RCLike.im μ = 0 :=
  RCLike.conj_eq_iff_im.mp (hA.star_eigenvalue_eq_self hv heig)

/-- Over $\mathbb{C}$, every vector eigenvalue of an $\eta$-quasi-Hermitian matrix has vanishing
imaginary part. -/
theorem IsQuasiHermitianWith.im_eigenvalue_eq_zero_complex {A η : Matrix n n ℂ}
    (hA : IsQuasiHermitianWith A η) {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : μ.im = 0 := hA.im_eigenvalue_eq_zero hv heig

/-- Over $\mathbb{C}$, every vector eigenvalue of a quasi-Hermitian matrix has vanishing imaginary
part. -/
theorem IsQuasiHermitian.im_eigenvalue_eq_zero_complex {A : Matrix n n ℂ}
    (hA : IsQuasiHermitian A) {v : n → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : μ.im = 0 :=
  let ⟨_, hη⟩ := hA; hη.im_eigenvalue_eq_zero_complex hv heig

/-- **Absence of nontrivial Jordan blocks for $\eta$-quasi-Hermitian matrices**: if $A$ is
$\eta$-quasi-Hermitian over `[RCLike 𝕜]` and $\mu^\star = \mu$, then
$(A - \mu \cdot 1)^2 v = 0 \implies (A - \mu \cdot 1) v = 0$. -/
theorem IsQuasiHermitianWith.sub_smul_one_mulVec_eq_zero_of_sq {A η : Matrix n n 𝕜}
    (hA : IsQuasiHermitianWith A η) {μ : 𝕜} (hμ : star μ = μ) {v : n → 𝕜}
    (hv : (A - μ • 1) ^ 2 *ᵥ v = 0) : (A - μ • 1) *ᵥ v = 0 := by
  let B : Matrix n n 𝕜 := A - μ • 1
  have hB : IsQuasiHermitianWith B η :=
    hA.sub ((isQuasiHermitianWith_one_left hA.posDef_metric hA.isUnit).smul hμ)
  have hself : LinearMap.IsSesqSelfAdjoint (kreinSesqForm η) ⇑B.toLin' :=
    (isQuasiHermitianWith_iff_isSesqSelfAdjoint_kreinSesqForm hA.posDef_metric).mp hB
  have hzero : star (B *ᵥ v) ⬝ᵥ (η *ᵥ (B *ᵥ v)) = 0 := by
    have h1 := hself v (B *ᵥ v)
    simp only [toLin'_apply', mulVecLin_apply] at h1
    rw [mulVec_mulVec, ← sq, hv, map_zero] at h1
    simpa only [kreinSesqForm_apply] using h1
  by_contra hw
  exact lt_irrefl (0 : 𝕜) (hzero ▸ hA.posDef_metric.dotProduct_mulVec_pos hw)

/-- **Absence of nontrivial Jordan blocks for quasi-Hermitian matrices**: if $A$ is quasi-Hermitian
over `[RCLike 𝕜]` and $\mu^\star = \mu$, then
$(A - \mu \cdot 1)^2 v = 0 \implies (A - \mu \cdot 1) v = 0$. -/
theorem IsQuasiHermitian.sub_smul_one_mulVec_eq_zero_of_sq {A : Matrix n n 𝕜}
    (hA : IsQuasiHermitian A) {μ : 𝕜} (hμ : star μ = μ) {v : n → 𝕜}
    (hv : (A - μ • 1) ^ 2 *ᵥ v = 0) : (A - μ • 1) *ᵥ v = 0 :=
  let ⟨_, hη⟩ := hA; hη.sub_smul_one_mulVec_eq_zero_of_sq hμ hv

/-- For any $\eta$-quasi-Hermitian matrix $A$ over `[RCLike 𝕜]`, any scalar $\mu$ with
$\mu^\star = \mu$, and any $k \ge 1$, $(A - \mu \cdot 1)^k v = 0 \implies (A - \mu \cdot 1) v =
0$. -/
theorem IsQuasiHermitianWith.sub_smul_one_mulVec_eq_zero_of_pow {A η : Matrix n n 𝕜}
    (hA : IsQuasiHermitianWith A η) {μ : 𝕜} (hμ : star μ = μ) {k : ℕ} (hk : 1 ≤ k) {v : n → 𝕜}
    (hv : (A - μ • 1) ^ k *ᵥ v = 0) : (A - μ • 1) *ᵥ v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    apply ih (Nat.le_add_right 1 m)
    have hsq : (A - μ • 1) ^ 2 *ᵥ ((A - μ • 1) ^ m *ᵥ v) = 0 := by
      rwa [mulVec_mulVec, ← pow_add, show 2 + m = 1 + (m + 1) by omega]
    have hstep := hA.sub_smul_one_mulVec_eq_zero_of_sq hμ hsq
    rwa [mulVec_mulVec, ← pow_succ', show m + 1 = 1 + m by omega] at hstep

/-- Unconditional Jordan-chain collapse at any vector eigenvalue $\mu$ of an
$\eta$-quasi-Hermitian matrix: if $A u = \mu u$ for some $u \neq 0$, then
$(A - \mu \cdot 1)^2 v = 0 \implies (A - \mu \cdot 1) v = 0$. -/
theorem IsQuasiHermitianWith.sub_smul_one_mulVec_eq_zero_of_eigenvector {A η : Matrix n n 𝕜}
    (hA : IsQuasiHermitianWith A η) {u v : n → 𝕜} {μ : 𝕜} (hu : u ≠ 0) (heig : A *ᵥ u = μ • u)
    (hv : (A - μ • 1) ^ 2 *ᵥ v = 0) : (A - μ • 1) *ᵥ v = 0 :=
  hA.sub_smul_one_mulVec_eq_zero_of_sq (hA.star_eigenvalue_eq_self hu heig) hv

end QuasiHermitianRCLike

/-! ### Part 5: Exceptional Points of $2 \times 2$ Matrices -/

section ExceptionalPoint2
variable {K : Type*} [Field K]

/-- A $2 \times 2$ matrix $A \in M_2(K)$ over a field $K$ is an **exceptional point** if there
exists a coalescent eigenvalue $\mu \in K$ with $\chi_A(X) = (X - \mu)^2$ and
$\dim_K \ker(A - \mu \cdot 1) = 1$. -/
@[expose] def IsExceptionalPoint2 (A : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ μ : K, A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2 ∧
    Module.finrank K (LinearMap.ker (A - μ • 1).toLin') = 1

/-- Definitional expansion of `PaperLib.Matrix.IsExceptionalPoint2`. -/
theorem isExceptionalPoint2_def (A : Matrix (Fin 2) (Fin 2) K) :
    IsExceptionalPoint2 A = (∃ μ : K, A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2 ∧
      Module.finrank K (LinearMap.ker (A - μ • 1).toLin') = 1) := rfl

@[grind =] theorem isExceptionalPoint2_iff {A : Matrix (Fin 2) (Fin 2) K} :
    IsExceptionalPoint2 A ↔ ∃ μ : K, A.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2 ∧
      Module.finrank K (LinearMap.ker (A - μ • 1).toLin') = 1 := Iff.rfl

private lemma charpoly_fin_two_eq_X_sub_C_sq_iff (A : Matrix (Fin 2) (Fin 2) K) (μ : K) :
    A.charpoly = (X - C μ) ^ 2 ↔ A.trace = 2 * μ ∧ A.det = μ ^ 2 := by
  have hxp : (X - C μ) ^ 2 = X ^ 2 - C (2 * μ) * X + C (μ ^ 2) := by
    rw [sub_sq, map_mul, map_pow, map_ofNat]; ring
  rw [charpoly_fin_two A, hxp]
  refine ⟨fun h ↦ ?_, fun ⟨htr, hdet⟩ ↦ by rw [htr, hdet]⟩
  have hc1 : -A.trace = -(2 * μ) := by
    simpa [-map_pow] using congrArg (fun p : K[X] ↦ p.coeff 1) h
  have hc0 : A.det = μ ^ 2 := by
    simpa [-map_pow] using congrArg (fun p : K[X] ↦ p.coeff 0) h
  exact ⟨neg_inj.mp hc1, hc0⟩

private lemma finrank_ker_toLin'_fin_two_eq_one_iff_ne_zero {B : Matrix (Fin 2) (Fin 2) K}
    (hdet : B.det = 0) :
    Module.finrank K (LinearMap.ker B.toLin') = 1 ↔ B ≠ 0 := by
  set W := LinearMap.ker B.toLin'
  set d := Module.finrank K W
  have hle : d ≤ 2 := by simpa [d, Module.finrank_fin_fun] using Submodule.finrank_le W
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hne_bot : W ≠ ⊥ := fun hbot ↦ hv_ne <| by
    have hvW : v ∈ W :=
      LinearMap.mem_ker.mpr (by simpa [toLin'_apply', mulVecLin_apply] using hv0)
    rwa [hbot, Submodule.mem_bot] at hvW
  have hpos : d ≠ 0 := fun h0 ↦
    hne_bot ((Submodule.finrank_eq_zero (R := K) (M := Fin 2 → K)).mp h0)
  have htop_iff : d = 2 ↔ B = 0 := by
    refine ⟨fun h2 ↦ ?_, fun hB ↦ ?_⟩
    · have htop : W = ⊤ :=
        Submodule.eq_top_of_finrank_eq (h2.trans (Module.finrank_fin_fun K).symm)
      apply toLin'.injective
      refine LinearMap.ext fun x ↦ ?_
      have hx : x ∈ W := htop ▸ Submodule.mem_top
      simpa [W] using LinearMap.mem_ker.mp hx
    · have htop : W = ⊤ := by subst hB; ext x; simp [W]
      change Module.finrank K W = 2
      rw [htop, finrank_top, Module.finrank_fin_fun]
  refine ⟨fun h1 hB ↦ ?_, fun hB ↦ ?_⟩
  · have h2 := htop_iff.mpr hB; omega
  · have hnot2 : d ≠ 2 := mt htop_iff.mp hB; omega

/-- Characteristic-free algebraic criterion for $2 \times 2$ exceptional points: $A$ is an
exceptional point iff $\exists \mu \in K$, $\mathrm{tr}(A) = 2\mu$, $\det(A) = \mu^2$, and
$A \neq \mu \cdot 1$. -/
theorem isExceptionalPoint2_iff_exists_trace_det_ne {A : Matrix (Fin 2) (Fin 2) K} :
    IsExceptionalPoint2 A ↔ ∃ μ : K, A.trace = 2 * μ ∧ A.det = μ ^ 2 ∧ A ≠ μ • 1 := by
  rw [isExceptionalPoint2_iff]
  refine exists_congr fun μ ↦ ?_
  rw [charpoly_fin_two_eq_X_sub_C_sq_iff]
  refine ⟨fun ⟨⟨htr, hdet⟩, hker⟩ ↦ ⟨htr, hdet, ?_⟩, fun ⟨htr, hdet, hne⟩ ↦ ⟨⟨htr, hdet⟩, ?_⟩⟩
  · intro hA
    rw [hA, sub_self, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun] at hker
    norm_num at hker
  · have hch : A.charpoly = (X - C μ) ^ 2 :=
      (charpoly_fin_two_eq_X_sub_C_sq_iff A μ).mpr ⟨htr, hdet⟩
    have hdetB : (A - μ • 1).det = 0 := by
      have hev := eval_charpoly A μ
      rw [hch, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow two_ne_zero] at hev
      have hneg : Matrix.scalar (Fin 2) μ - A = -(A - μ • 1) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [hneg, det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul] at hev
      exact hev.symm
    exact (finrank_ker_toLin'_fin_two_eq_one_iff_ne_zero hdetB).mpr (sub_ne_zero.mpr hne)

/-- Every $2 \times 2$ exceptional point satisfies $\mathrm{tr}(A)^2 = 4\det(A)$. -/
theorem IsExceptionalPoint2.trace_sq_eq_four_mul_det {A : Matrix (Fin 2) (Fin 2) K}
    (h : IsExceptionalPoint2 A) : A.trace ^ 2 = 4 * A.det := by
  obtain ⟨μ, htr, hdet, -⟩ := isExceptionalPoint2_iff_exists_trace_det_ne.mp h
  rw [htr, hdet]; ring

/-- **Discriminant characterization of $2 \times 2$ exceptional points**: when $2 \neq 0$ in $K$,
$A \in M_2(K)$ is an exceptional point iff $\mathrm{tr}(A)^2 = 4\det(A)$ and $A$ is non-scalar. -/
theorem isExceptionalPoint2_iff_trace_sq_eq_four_mul_det {A : Matrix (Fin 2) (Fin 2) K}
    (h2 : (2 : K) ≠ 0) :
    IsExceptionalPoint2 A ↔ A.trace ^ 2 = 4 * A.det ∧ ¬ ∃ c : K, A = Matrix.scalar (Fin 2) c := by
  have hscalar_eq : ∀ c : K, Matrix.scalar (Fin 2) c = (c • 1 : Matrix (Fin 2) (Fin 2) K) :=
    fun c ↦ by ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
  refine ⟨fun h ↦ ⟨h.trace_sq_eq_four_mul_det, ?_⟩, fun ⟨hdisc, hnotscal⟩ ↦ ?_⟩
  · obtain ⟨μ, htr, -, hne⟩ := isExceptionalPoint2_iff_exists_trace_det_ne.mp h
    rintro ⟨c, hc⟩
    rw [hscalar_eq] at hc
    have htrc : A.trace = 2 * c := by
      rw [hc, trace_smul, trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_comm]
    exact hne (mul_left_cancel₀ h2 (htrc.symm.trans htr) ▸ hc)
  · rw [isExceptionalPoint2_iff_exists_trace_det_ne]
    refine ⟨A.trace / 2, (mul_div_cancel₀ A.trace h2).symm, ?_, fun hA ↦
      hnotscal ⟨A.trace / 2, hA.trans (hscalar_eq _).symm⟩⟩
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      exact this ▸ mul_ne_zero h2 h2
    apply mul_left_cancel₀ h4
    calc 4 * A.det = A.trace ^ 2 := hdisc.symm
      _ = (2 * (A.trace / 2)) ^ 2 := by rw [mul_div_cancel₀ A.trace h2]
      _ = 4 * (A.trace / 2) ^ 2 := by ring

/-- **Trace-zero characterization of $2 \times 2$ exceptional points**: when $2 \neq 0$ in $K$ and
$\mathrm{tr}(A) = 0$, $A$ is an exceptional point if and only if $\det(A) = 0$ and $A \neq 0$. -/
theorem isExceptionalPoint2_iff_det_eq_zero_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) K}
    (h2 : (2 : K) ≠ 0) (htr : A.trace = 0) :
    IsExceptionalPoint2 A ↔ A.det = 0 ∧ A ≠ 0 := by
  rw [isExceptionalPoint2_iff_trace_sq_eq_four_mul_det h2, htr, zero_pow two_ne_zero]
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    exact this ▸ mul_ne_zero h2 h2
  refine ⟨fun ⟨hdet4, hns⟩ ↦ ⟨(mul_eq_zero.mp hdet4.symm).resolve_left h4, fun h0 ↦
    hns ⟨0, by simp [h0]⟩⟩, fun ⟨hdet, hne⟩ ↦ ⟨by rw [hdet, mul_zero], ?_⟩⟩
  rintro ⟨c, hc⟩
  have htrc : A.trace = 2 * c := by rw [hc]; simp [Matrix.trace, Matrix.scalar_apply, two_mul]
  have hc0 : c = 0 := mul_left_cancel₀ h2 (htrc.symm.trans (htr.trans (mul_zero 2).symm))
  exact hne (by simp [hc, hc0])

/-- When $2 \neq 0$ in $K$ and $\mathrm{tr}(A) = 0$, every exceptional point $A$ has characteristic
polynomial $X^2$ (unique coalescent eigenvalue $0$). -/
theorem IsExceptionalPoint2.charpoly_eq_X_sq_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) K}
    (h : IsExceptionalPoint2 A) (h2 : (2 : K) ≠ 0) (htr : A.trace = 0) :
    A.charpoly = X ^ 2 := by
  have hdet := ((isExceptionalPoint2_iff_det_eq_zero_of_trace_eq_zero h2 htr).mp h).1
  rw [charpoly_fin_two A, htr, hdet, C_0, zero_mul, sub_zero, add_zero]

/-- When $2 \neq 0$ in $K$ and $\mathrm{tr}(A) = 0$, every exceptional point $A$ satisfies
$A^2 = 0$. -/
theorem IsExceptionalPoint2.sq_eq_zero_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) K}
    (h : IsExceptionalPoint2 A) (h2 : (2 : K) ≠ 0) (htr : A.trace = 0) : A ^ 2 = 0 := by
  have hch := h.charpoly_eq_X_sq_of_trace_eq_zero h2 htr
  simpa only [hch, map_pow, aeval_X] using aeval_self_charpoly A

end ExceptionalPoint2

section CharTwoSharpness

/-- The Pauli-$X$ permutation matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ over `ZMod 2`,
witnessing sharpness of $(2 : K) \neq 0$ in the trace-zero exceptional-point criterion. -/
@[expose] def pauliXZModTwo : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- `pauliXZModTwo` has trace $0$ in `ZMod 2`. -/
theorem pauliXZModTwo_trace : pauliXZModTwo.trace = 0 := by
  simp [pauliXZModTwo, Matrix.trace, Fin.sum_univ_two]

/-- `pauliXZModTwo` has nonzero determinant $1$ in `ZMod 2`. -/
theorem pauliXZModTwo_det : pauliXZModTwo.det = 1 := by
  simp [pauliXZModTwo, Matrix.det_fin_two]

/-- `pauliXZModTwo` is not nilpotent ($J^2 \neq 0$) in `ZMod 2`. -/
theorem pauliXZModTwo_sq_ne_zero : pauliXZModTwo ^ 2 ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [pauliXZModTwo, sq, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Over `ZMod 2`, `pauliXZModTwo` is an exceptional point (with coalescent eigenvalue $\mu = 1$)
despite having $\mathrm{tr} = 0$, $\det = 1 \neq 0$, and $J^2 \neq 0$. -/
theorem pauliXZModTwo_isExceptionalPoint2 : IsExceptionalPoint2 pauliXZModTwo := by
  rw [isExceptionalPoint2_iff_exists_trace_det_ne]
  have h2z : (2 : ZMod 2) = 0 := by change ((2 : ℕ) : ZMod 2) = 0; exact ZMod.natCast_self 2
  refine ⟨1, by rw [pauliXZModTwo_trace, h2z, zero_mul],
    by rw [pauliXZModTwo_det, one_pow], fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [pauliXZModTwo] at h00

end CharTwoSharpness

section NoQuasiHermitianExceptionalPoint

/-- **No-go theorem for quasi-Hermitian exceptional points**: over any `[RCLike 𝕜]` field
($\mathbb{R}$ or $\mathbb{C}$), no quasi-Hermitian $2 \times 2$ matrix is an exceptional point. -/
theorem IsQuasiHermitian.not_isExceptionalPoint2 {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin 2) (Fin 2) 𝕜} (hA : IsQuasiHermitian A) : ¬ IsExceptionalPoint2 A := by
  intro ⟨μ, hch, hker⟩
  have hne_bot : LinearMap.ker (A - μ • 1).toLin' ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker; exact zero_ne_one hker
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have heig : A *ᵥ u = μ • u := by
    have hu0 : A *ᵥ u - μ • u = 0 := by
      simpa [toLin'_apply', mulVecLin_apply, sub_mulVec] using LinearMap.mem_ker.mp hu_mem
    exact sub_eq_zero.mp hu0
  have hμ_real : star μ = μ := hA.star_eigenvalue_eq_self hu_ne heig
  have hsq : (A - μ • 1) ^ 2 = 0 := by
    have h := aeval_self_charpoly A
    rwa [hch, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
  have hker_top : LinearMap.ker (A - μ • 1).toLin' = ⊤ := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true, toLin'_apply', mulVecLin_apply]
    exact hA.sub_smul_one_mulVec_eq_zero_of_sq hμ_real (by rw [hsq, zero_mulVec])
  rw [hker_top, finrank_top, Module.finrank_fin_fun] at hker; norm_num at hker

/-- Over $\mathbb{C}$, no quasi-Hermitian $2 \times 2$ matrix has an exceptional point. -/
theorem IsQuasiHermitian.not_isExceptionalPoint2_complex {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : IsQuasiHermitian A) : ¬ IsExceptionalPoint2 A := hA.not_isExceptionalPoint2

end NoQuasiHermitianExceptionalPoint

/-! ### Part 6: Pauli-$Z$ Krein Trichotomy and Solombrino Separation on $M_2(\mathbb{C})$ -/

section PauliWitnesses

/-- The canonical $2 \times 2$ complex Pauli-$Z$ Krein metric
$\eta_z = \mathrm{diag}(1, -1) \in M_2(\mathbb{C})$, obtained by complexifying
`QuantumInformation.pauliZMat`. -/
@[expose] noncomputable def pauliZKreinMetric : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliZMat.map Complex.ofReal

/-- Definitional expansion of `PaperLib.Matrix.pauliZKreinMetric`. -/
theorem pauliZKreinMetric_def :
    pauliZKreinMetric = QuantumInformation.pauliZMat.map Complex.ofReal := rfl

@[simp, grind =] theorem pauliZKreinMetric_apply_zero_zero : pauliZKreinMetric 0 0 = 1 := by
  simp [pauliZKreinMetric_def]

@[simp, grind =] theorem pauliZKreinMetric_apply_zero_one : pauliZKreinMetric 0 1 = 0 := by
  simp [pauliZKreinMetric_def]

@[simp, grind =] theorem pauliZKreinMetric_apply_one_zero : pauliZKreinMetric 1 0 = 0 := by
  simp [pauliZKreinMetric_def]

@[simp, grind =] theorem pauliZKreinMetric_apply_one_one : pauliZKreinMetric 1 1 = -1 := by
  simp [pauliZKreinMetric_def]

/-- `pauliZKreinMetric` is Hermitian ($\eta_z^* = \eta_z$). -/
theorem pauliZKreinMetric_isHermitian : pauliZKreinMetric.IsHermitian :=
  QuantumInformation.pauliZMat_isHermitian.map Complex.ofReal fun _ ↦ by simp

@[simp] theorem pauliZKreinMetric_conjTranspose : pauliZKreinMetricᴴ = pauliZKreinMetric :=
  pauliZKreinMetric_isHermitian

/-- `pauliZKreinMetric` is an involution ($\eta_z \cdot \eta_z = 1$). -/
@[simp] theorem pauliZKreinMetric_mul_self : pauliZKreinMetric * pauliZKreinMetric = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `pauliZKreinMetric` belongs to the $2 \times 2$ complex unitary group $\mathrm{U}(2)$. -/
theorem pauliZKreinMetric_mem_unitaryGroup :
    pauliZKreinMetric ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, pauliZKreinMetric_conjTranspose,
    pauliZKreinMetric_mul_self]

/-- `pauliZKreinMetric` is an invertible matrix in $M_2(\mathbb{C})$. -/
theorem isUnit_pauliZKreinMetric : IsUnit pauliZKreinMetric :=
  isUnit_iff_exists.mpr ⟨pauliZKreinMetric, pauliZKreinMetric_mul_self, pauliZKreinMetric_mul_self⟩

/-- `pauliZKreinMetric` is equal to its own nonsingular inverse ($\eta_z^{-1} = \eta_z$). -/
@[simp] theorem pauliZKreinMetric_inv : pauliZKreinMetric⁻¹ = pauliZKreinMetric :=
  inv_eq_left_inv pauliZKreinMetric_mul_self

/-- Standard basis vector $e_0 = (1, 0)$ is an eigenvector of `pauliZKreinMetric` for $1$. -/
theorem pauliZKreinMetric_mulVec_single_zero :
    pauliZKreinMetric *ᵥ Pi.single 0 (1 : ℂ) = (1 : ℂ) • Pi.single 0 (1 : ℂ) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Standard basis vector $e_1 = (0, 1)$ is an eigenvector of `pauliZKreinMetric` for $-1$. -/
theorem pauliZKreinMetric_mulVec_single_one :
    pauliZKreinMetric *ᵥ Pi.single 1 (1 : ℂ) = (-1 : ℂ) • Pi.single 1 (1 : ℂ) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `pauliZKreinMetric` is not positive definite. -/
theorem not_posDef_pauliZKreinMetric : ¬ pauliZKreinMetric.PosDef := by
  intro h; have h11 : (0 : ℂ) < pauliZKreinMetric 1 1 := h.diag_pos
  rw [pauliZKreinMetric_apply_one_one, Complex.lt_def] at h11; norm_num at h11

/-- `-pauliZKreinMetric` is not positive definite, establishing indefiniteness of $\eta_z$. -/
theorem not_posDef_neg_pauliZKreinMetric : ¬ (-pauliZKreinMetric).PosDef := by
  intro h; have h00 : (0 : ℂ) < (-pauliZKreinMetric) 0 0 := h.diag_pos
  rw [Matrix.neg_apply, pauliZKreinMetric_apply_zero_zero, Complex.lt_def] at h00; norm_num at h00

/-- **Entrywise characterization of $\eta_z$-pseudo-Hermitian $2 \times 2$ complex matrices**:
$A \in M_2(\mathbb{C})$ is pseudo-Hermitian with respect to `pauliZKreinMetric` if and only if its
diagonal entries are real and $A_{1 0} = -\overline{A_{0 1}}$. -/
theorem isPseudoHermitianWith_pauliZKreinMetric_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsPseudoHermitianWith A pauliZKreinMetric ↔
      (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧ A 1 0 = -star (A 0 1) := by
  rw [isPseudoHermitianWith_iff_conjTranspose_mul_eq]
  simp only [pauliZKreinMetric_isHermitian, isUnit_pauliZKreinMetric, true_and]
  refine ⟨fun h ↦ ?_, fun ⟨h00, h11, h10⟩ ↦ ?_⟩
  · have e00 : (starRingEnd ℂ) (A 0 0) = A 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
    have e10 : (starRingEnd ℂ) (A 0 1) = -A 1 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 0
    have e11 : -(starRingEnd ℂ) (A 1 1) = -A 1 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 1) 1
    refine ⟨Complex.conj_eq_iff_im.mp e00, Complex.conj_eq_iff_im.mp (neg_inj.mp e11), ?_⟩
    calc A 1 0 = -(-A 1 0) := (neg_neg _).symm
      _ = -star (A 0 1) := by rw [← e10, Complex.star_def]
  · have h01 : -((starRingEnd ℂ) (A 1 0)) = A 0 1 := by
      rw [h10, Complex.star_def, map_neg, Complex.conj_conj, neg_neg]
    have h10' : (starRingEnd ℂ) (A 0 1) = -A 1 0 := by
      rw [h10, Complex.star_def, neg_neg]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using Complex.conj_eq_iff_im.mpr h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10'
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using Complex.conj_eq_iff_im.mpr h11

/-- Explicit non-Hermitian $\eta_z$-pseudo-Hermitian $2 \times 2$ matrix
$\begin{pmatrix} 5/4 & 3/4 \\ -3/4 & -5/4 \end{pmatrix}$ in the unbroken quasi-Hermitian regime,
having distinct real eigenvalues $1$ and $-1$. -/
@[expose] noncomputable def pauliZRealRegimeWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 5 / 4 | 0, 1 => 3 / 4 | 1, 0 => -3 / 4 | 1, 1 => -5 / 4

/-- Pauli-basis expansion of `pauliZRealRegimeWitness` via `pauliZKreinMetric` and
`QuantumInformation.pauliYMat`. -/
theorem pauliZRealRegimeWitness_eq_pauli :
    pauliZRealRegimeWitness = (5 / 4 : ℂ) • pauliZKreinMetric +
      ((3 / 4 : ℂ) * Complex.I) • QuantumInformation.pauliYMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZRealRegimeWitness, mul_assoc, neg_div]

/-- `pauliZRealRegimeWitness` is pseudo-Hermitian with respect to `pauliZKreinMetric`. -/
theorem pauliZRealRegimeWitness_isPseudoHermitianWith :
    IsPseudoHermitianWith pauliZRealRegimeWitness pauliZKreinMetric := by
  rw [isPseudoHermitianWith_pauliZKreinMetric_iff]; norm_num [pauliZRealRegimeWitness]

/-- `pauliZRealRegimeWitness` is not Hermitian. -/
theorem not_isHermitian_pauliZRealRegimeWitness : ¬ pauliZRealRegimeWitness.IsHermitian := by
  intro h; have h10 := congrFun (congrFun h.eq 1) 0; norm_num [pauliZRealRegimeWitness] at h10

/-- `pauliZRealRegimeWitness` is quasi-Hermitian, witnessing strictness of `IsHermitian` inside
`IsQuasiHermitian`. -/
theorem pauliZRealRegimeWitness_isQuasiHermitian : IsQuasiHermitian pauliZRealRegimeWitness := by
  let P : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun | 0, 0 => 3 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -3
  have hP_mul : P * ((1 / 8 : ℂ) • P) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_mul' : ((1 / 8 : ℂ) • P) * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_unit : IsUnit P := isUnit_iff_exists.mpr ⟨(1 / 8 : ℂ) • P, hP_mul, hP_mul'⟩
  have hP_inv : P⁻¹ = (1 / 8 : ℂ) • P := inv_eq_right_inv hP_mul
  have hsim : P * pauliZKreinMetric * P⁻¹ = pauliZRealRegimeWitness := by
    rw [hP_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, pauliZRealRegimeWitness, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← hsim]
  have hqh :=
    (IsHermitian.isQuasiHermitianWith_one pauliZKreinMetric_isHermitian).isQuasiHermitian
  exact hqh.conj_mul_inv hP_unit

/-- The characteristic polynomial of `pauliZRealRegimeWitness` is $(X - 1)(X + 1)$. -/
theorem pauliZRealRegimeWitness_charpoly :
    pauliZRealRegimeWitness.charpoly = (X - 1) * (X + 1) := by
  have htr : pauliZRealRegimeWitness.trace = 0 := by
    norm_num [pauliZRealRegimeWitness, Matrix.trace, Fin.sum_univ_two]
  have hdet : pauliZRealRegimeWitness.det = -1 := by
    norm_num [pauliZRealRegimeWitness, Matrix.det_fin_two]
  rw [charpoly_fin_two, htr, hdet, C_0, C_neg, C_1]; ring

/-- Eigenvector $(3, -1)$ of `pauliZRealRegimeWitness` for the real eigenvalue $1$. -/
theorem pauliZRealRegimeWitness_mulVec_pos :
    pauliZRealRegimeWitness *ᵥ (fun i : Fin 2 ↦ if i = 0 then (3 : ℂ) else -1) =
      (1 : ℂ) • (fun i : Fin 2 ↦ if i = 0 then (3 : ℂ) else -1) := by
  ext i; fin_cases i <;>
    norm_num [pauliZRealRegimeWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Eigenvector $(1, -3)$ of `pauliZRealRegimeWitness` for the real eigenvalue $-1$. -/
theorem pauliZRealRegimeWitness_mulVec_neg :
    pauliZRealRegimeWitness *ᵥ (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -3) =
      (-1 : ℂ) • (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -3) := by
  ext i; fin_cases i <;>
    norm_num [pauliZRealRegimeWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit non-Hermitian $\eta_z$-pseudo-Hermitian $2 \times 2$ matrix
$i \sigma_x = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$ in the broken-symmetry regime, having
non-real complex-conjugate eigenvalues $i$ and $-i$. -/
@[expose] noncomputable def pauliZComplexRegimeWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • QuantumInformation.pauliXMat.map Complex.ofReal

/-- `pauliZComplexRegimeWitness` is pseudo-Hermitian with respect to `pauliZKreinMetric`. -/
theorem pauliZComplexRegimeWitness_isPseudoHermitianWith :
    IsPseudoHermitianWith pauliZComplexRegimeWitness pauliZKreinMetric := by
  rw [isPseudoHermitianWith_pauliZKreinMetric_iff]; simp [pauliZComplexRegimeWitness]

/-- `pauliZComplexRegimeWitness` is not Hermitian. -/
theorem not_isHermitian_pauliZComplexRegimeWitness : ¬ pauliZComplexRegimeWitness.IsHermitian := by
  intro h; have h10 := congrArg Complex.im (congrFun (congrFun h.eq 1) 0)
  simp [pauliZComplexRegimeWitness] at h10; norm_num at h10

/-- Eigenvector $(1, 1)$ of `pauliZComplexRegimeWitness` for the eigenvalue $i$. -/
theorem pauliZComplexRegimeWitness_mulVec_pos :
    pauliZComplexRegimeWitness *ᵥ (fun _ : Fin 2 ↦ (1 : ℂ)) =
      Complex.I • (fun _ : Fin 2 ↦ (1 : ℂ)) := by
  ext i; fin_cases i <;>
    simp [pauliZComplexRegimeWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Eigenvector $(1, -1)$ of `pauliZComplexRegimeWitness` for the conjugate eigenvalue $-i$. -/
theorem pauliZComplexRegimeWitness_mulVec_neg :
    pauliZComplexRegimeWitness *ᵥ (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) =
      (-Complex.I) • (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else -1) := by
  ext i; fin_cases i <;>
    simp [pauliZComplexRegimeWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `pauliZComplexRegimeWitness` is not quasi-Hermitian, witnessing strictness of
`IsQuasiHermitian` inside `IsPseudoHermitian`. -/
theorem not_isQuasiHermitian_pauliZComplexRegimeWitness :
    ¬ IsQuasiHermitian pauliZComplexRegimeWitness := by
  intro hQ
  have hv : (fun _ : Fin 2 ↦ (1 : ℂ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have him := hQ.im_eigenvalue_eq_zero_complex hv pauliZComplexRegimeWitness_mulVec_pos
  norm_num at him

/-- The characteristic polynomial of `pauliZComplexRegimeWitness` is $X^2 + 1$. -/
theorem pauliZComplexRegimeWitness_charpoly :
    pauliZComplexRegimeWitness.charpoly = X ^ 2 + 1 := by
  have htr : pauliZComplexRegimeWitness.trace = 0 := by
    simp [pauliZComplexRegimeWitness, Matrix.trace, Fin.sum_univ_two]
  have hdet : pauliZComplexRegimeWitness.det = 1 := by
    simp [pauliZComplexRegimeWitness, Matrix.det_fin_two]
  rw [charpoly_fin_two, htr, hdet, C_0, C_1]; ring

/-- `pauliZComplexRegimeWitness` is not an exceptional point. -/
theorem not_isExceptionalPoint2_pauliZComplexRegimeWitness :
    ¬ IsExceptionalPoint2 pauliZComplexRegimeWitness := by
  intro hEP
  have hdisc := hEP.trace_sq_eq_four_mul_det
  have htr : pauliZComplexRegimeWitness.trace = 0 := by
    simp [pauliZComplexRegimeWitness, Matrix.trace, Fin.sum_univ_two]
  have hdet : pauliZComplexRegimeWitness.det = 1 := by
    simp [pauliZComplexRegimeWitness, Matrix.det_fin_two]
  rw [htr, hdet] at hdisc; norm_num at hdisc

/-- Explicit non-Hermitian $\eta_z$-pseudo-Hermitian $2 \times 2$ matrix
$\begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$ at an exceptional point with coalescent
eigenvalue $0$. -/
@[expose] def pauliZExceptionalWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1

/-- Pauli-basis expansion of `pauliZExceptionalWitness` as $\eta_z + i\sigma_y$. -/
theorem pauliZExceptionalWitness_eq_pauli :
    pauliZExceptionalWitness = pauliZKreinMetric + Complex.I • QuantumInformation.pauliYMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZExceptionalWitness]

/-- `pauliZExceptionalWitness` is pseudo-Hermitian with respect to `pauliZKreinMetric`. -/
theorem pauliZExceptionalWitness_isPseudoHermitianWith :
    IsPseudoHermitianWith pauliZExceptionalWitness pauliZKreinMetric := by
  rw [isPseudoHermitianWith_pauliZKreinMetric_iff]; simp [pauliZExceptionalWitness]

/-- `pauliZExceptionalWitness` is not Hermitian. -/
theorem not_isHermitian_pauliZExceptionalWitness : ¬ pauliZExceptionalWitness.IsHermitian := by
  intro h; have h10 := congrFun (congrFun h.eq 1) 0; norm_num [pauliZExceptionalWitness] at h10

/-- `pauliZExceptionalWitness` is a $2 \times 2$ exceptional point. -/
theorem pauliZExceptionalWitness_isExceptionalPoint2 :
    IsExceptionalPoint2 pauliZExceptionalWitness := by
  have htr : pauliZExceptionalWitness.trace = 0 := by
    norm_num [pauliZExceptionalWitness, Matrix.trace, Fin.sum_univ_two]
  rw [isExceptionalPoint2_iff_det_eq_zero_of_trace_eq_zero two_ne_zero htr]
  refine ⟨by norm_num [pauliZExceptionalWitness, Matrix.det_fin_two], fun h0 ↦ ?_⟩
  have h00 := congrFun (congrFun h0 0) 0; norm_num [pauliZExceptionalWitness] at h00

/-- `pauliZExceptionalWitness` is nilpotent of index $2$: $A_{\mathrm{ep}}^2 = 0$. -/
theorem pauliZExceptionalWitness_sq : pauliZExceptionalWitness ^ 2 = 0 := by
  have htr : pauliZExceptionalWitness.trace = 0 := by
    norm_num [pauliZExceptionalWitness, Matrix.trace, Fin.sum_univ_two]
  exact pauliZExceptionalWitness_isExceptionalPoint2.sq_eq_zero_of_trace_eq_zero two_ne_zero htr

/-- The characteristic polynomial of `pauliZExceptionalWitness` is $X^2$. -/
theorem pauliZExceptionalWitness_charpoly : pauliZExceptionalWitness.charpoly = X ^ 2 := by
  have htr : pauliZExceptionalWitness.trace = 0 := by
    norm_num [pauliZExceptionalWitness, Matrix.trace, Fin.sum_univ_two]
  exact pauliZExceptionalWitness_isExceptionalPoint2.charpoly_eq_X_sq_of_trace_eq_zero
    two_ne_zero htr

/-- `pauliZExceptionalWitness` is not quasi-Hermitian. -/
theorem not_isQuasiHermitian_pauliZExceptionalWitness :
    ¬ IsQuasiHermitian pauliZExceptionalWitness :=
  fun hQ ↦ hQ.not_isExceptionalPoint2_complex pauliZExceptionalWitness_isExceptionalPoint2

/-- Non-Hermitian invertible metric matrix $\rho = -i\sigma_x \in M_2(\mathbb{C})$ (Solombrino,
2002) separating `IsWeaklyPseudoHermitianWith` from `IsPseudoHermitianWith`. -/
@[expose] noncomputable def solombrinoMetric : Matrix (Fin 2) (Fin 2) ℂ :=
  -Complex.I • QuantumInformation.pauliXMat.map Complex.ofReal

/-- Definitional expansion of `PaperLib.Matrix.solombrinoMetric`. -/
theorem solombrinoMetric_def :
    solombrinoMetric = -Complex.I • QuantumInformation.pauliXMat.map Complex.ofReal := rfl

/-- `solombrinoMetric` is invertible in $M_2(\mathbb{C})$. -/
theorem isUnit_solombrinoMetric : IsUnit solombrinoMetric := by
  refine isUnit_iff_exists.mpr ⟨pauliZComplexRegimeWitness, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [solombrinoMetric_def, pauliZComplexRegimeWitness, Matrix.mul_apply, Fin.sum_univ_two])

/-- `solombrinoMetric` is not Hermitian ($\rho^* \neq \rho$). -/
theorem not_isHermitian_solombrinoMetric : ¬ solombrinoMetric.IsHermitian := by
  intro h; have h01 := congrArg Complex.im (congrFun (congrFun h.eq 0) 1)
  simp [solombrinoMetric_def] at h01; norm_num at h01

/-- The diagonal matrix $i\eta_z \in M_2(\mathbb{C})$ is not Hermitian. -/
theorem not_isHermitian_smul_I_pauliZKreinMetric :
    ¬ (Complex.I • pauliZKreinMetric).IsHermitian := by
  intro h; have h00 := congrArg Complex.im (congrFun (congrFun h.eq 0) 0)
  simp at h00; norm_num at h00

/-- The non-Hermitian matrix $i\eta_z$ is weakly pseudo-Hermitian with respect to
`solombrinoMetric`. -/
theorem isWeaklyPseudoHermitianWith_solombrinoMetric :
    IsWeaklyPseudoHermitianWith (Complex.I • pauliZKreinMetric) solombrinoMetric := by
  rw [isWeaklyPseudoHermitianWith_iff_conjTranspose_mul_eq]
  refine ⟨isUnit_solombrinoMetric, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [solombrinoMetric_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix $i\eta_z$ is not pseudo-Hermitian with respect to `solombrinoMetric`. -/
theorem not_isPseudoHermitianWith_solombrinoMetric :
    ¬ IsPseudoHermitianWith (Complex.I • pauliZKreinMetric) solombrinoMetric :=
  fun h ↦ not_isHermitian_solombrinoMetric h.isHermitian_metric

end PauliWitnesses

end PaperLib.Matrix
