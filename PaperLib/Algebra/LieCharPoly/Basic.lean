module

public import PaperLib.Algebra.Lie.Reductive
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.Algebra.Lie.Prod

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.Lie.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Pi

/-!
# Multivariable Characteristic Polynomial of a Lie Module

Given a commutative ring `R`, a Lie algebra `L` over `R` with finite basis `B : Module.Basis ι R L`,
and a finite free `L`-module `V`, this file defines the multivariable characteristic matrix
`LieModule.genericCharMatrix` and the multivariable characteristic polynomial
`LieModule.charPoly R L V B` in `MvPolynomial (Option ι) R`, corresponding to
$\det(x_0 \cdot \mathrm{id}_V + \sum_{i \in \iota} x_i \cdot \rho_V(B_i))$.

## Main declarations

* `Matrix.charPolyBlockMatrix`, `Matrix.charPolyBlockMatrix_mul`,
  `Matrix.isUnit_charPolyBlockMatrix`, `Matrix.inv_charPolyBlockMatrix`: block-diagonal extension of
  a change-of-basis matrix on `ι` to `Option ι`, sending `none` to `1`.
* `MvPolynomial.charPolyRename`, `MvPolynomial.eval_charPolyRename`: `R`-algebra endomorphism on
  `MvPolynomial (Option ι) R` induced by a linear transformation of basis coordinates, and its
  duality with `Matrix.vecMul` under evaluation.
* `MvPolynomial.projectiveSpectrum`, `MvPolynomial.mem_projectiveSpectrum_iff`: zero locus of a
  multivariate polynomial over `R`.
* `LieModule.genericCharMatrix`, `LieModule.det_genericCharMatrix_eq`, `LieModule.charPoly`,
  `LieModule.charPoly_eq_det_genericCharMatrix`: basis-independent definition of the multivariable
  characteristic polynomial of a finite free Lie module `V` relative to an `R`-basis `B` of `L`.
* `LieModule.eval₂_charPoly`, `LieModule.aeval_charPoly`, `LieModule.eval_charPoly`,
  `LieModule.eval_charPoly_optionElim_zero`, `LieModule.eval_charPoly_optionElim_one`,
  `LieModule.charPoly_ne_zero`, `LieModule.isHomogeneous_charPoly`,
  `LieModule.totalDegree_charPoly_le`, `LieModule.totalDegree_charPoly`: evaluation formulas,
  nonvanishing over nontrivial rings, and homogeneity of degree `Module.finrank R V`.
* `LieModule.charPoly_basisChange`, `LieModule.eval_charPoly_basisChange`,
  `LieModule.projectiveSpectrum_charPoly_basisChange`, `LieModule.charPolyBasisChangeLinearEquiv`,
  `LieModule.projectiveSpectrumEquiv`, `LieModule.projectiveSpectrumHomeomorph`: covariance under
  change of basis on `L` and the induced equivalence and homeomorphism on projective spectra.
* `LieModule.charPoly_congr`, `LieModule.charPoly_compLieHom`, `LieModule.charPoly_map_lieEquiv`,
  `LieModule.charPoly_map_lieEquiv_eq_of_equiv`, `LieModule.charPoly_map_adAct`,
  `LieModule.charPoly_adjoint_map_lieEquiv`: invariance under module isomorphisms, Lie algebra
  pullbacks, coupled inner automorphisms (`LieModule.InnerAutGroup`), and adjoint automorphisms.
* `LieModule.charPoly_eq_mul_of_free`, `LieModule.charPoly_eq_mul_of_exact`,
  `LieModule.charPoly_prod`, `LieModule.charPoly_directSum`, `LieModule.charPoly_pi`,
  `LieModule.charPoly_of_isTrivial`, `LieModule.charPoly_compLieHom_of_apply_eq`,
  `LieModule.charPoly_compLieHom_aeval`, `LieModule.charPoly_restrict_sum`,
  `LieModule.map_charPoly_baseChange`: multiplicativity on exact sequences, binary products, finite
  direct sums and products, trivial-module powers, subalgebra restriction, and scalar base change.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

open scoped DirectSum Matrix TensorProduct

/-! ### 1. Block matrices and projective linear coordinate changes -/

namespace Matrix

section BlockMatrix

/-- Block-diagonal extension of a matrix `b : Matrix ι₂ ι₁ R` to `Option ι₂ × Option ι₁`,
sending `(none, none)` to `1`, `(some i, some j)` to `b i j`, and all off-diagonal pairs to `0`. -/
def charPolyBlockMatrix {ι₁ ι₂ R : Type*} [Zero R] [One R] (b : Matrix ι₂ ι₁ R) :
    Matrix (Option ι₂) (Option ι₁) R :=
  Matrix.of fun x y ↦ match x, y with
    | none, none => 1
    | some i, some j => b i j
    | _, _ => 0

/-- Definitional formula for `Matrix.charPolyBlockMatrix`. -/
theorem charPolyBlockMatrix_def {ι₁ ι₂ R : Type*} [Zero R] [One R] (b : Matrix ι₂ ι₁ R) :
    charPolyBlockMatrix b = Matrix.of fun x y ↦ match x, y with
      | none, none => 1
      | some i, some j => b i j
      | _, _ => 0 := (rfl)

@[simp]
theorem charPolyBlockMatrix_none_none {ι₁ ι₂ R : Type*} [Zero R] [One R]
    (b : Matrix ι₂ ι₁ R) :
    charPolyBlockMatrix b none none = 1 := (rfl)

@[simp]
theorem charPolyBlockMatrix_none_some {ι₁ ι₂ R : Type*} [Zero R] [One R]
    (b : Matrix ι₂ ι₁ R) (j : ι₁) :
    charPolyBlockMatrix b none (some j) = 0 := (rfl)

@[simp]
theorem charPolyBlockMatrix_some_none {ι₁ ι₂ R : Type*} [Zero R] [One R]
    (b : Matrix ι₂ ι₁ R) (i : ι₂) :
    charPolyBlockMatrix b (some i) none = 0 := (rfl)

@[simp]
theorem charPolyBlockMatrix_some_some {ι₁ ι₂ R : Type*} [Zero R] [One R]
    (b : Matrix ι₂ ι₁ R) (i : ι₂) (j : ι₁) :
    charPolyBlockMatrix b (some i) (some j) = b i j := (rfl)

@[simp]
theorem charPolyBlockMatrix_one {ι R : Type*} [DecidableEq ι] [Zero R] [One R] :
    charPolyBlockMatrix (1 : Matrix ι ι R) = 1 := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.one_apply]

/-- Multiplication of `Matrix.charPolyBlockMatrix` respects matrix multiplication. -/
theorem charPolyBlockMatrix_mul {ι₁ ι₂ ι₃ R : Type*} [Fintype ι₂] [NonAssocSemiring R]
    (b₁ : Matrix ι₃ ι₂ R) (b₂ : Matrix ι₂ ι₁ R) :
    charPolyBlockMatrix b₁ * charPolyBlockMatrix b₂ = charPolyBlockMatrix (b₁ * b₂) := by
  ext x y
  cases x <;> cases y <;> simp [Matrix.mul_apply, Fintype.sum_option]

/-- If `b` is a unit matrix, then `Matrix.charPolyBlockMatrix b` is also a unit. -/
theorem isUnit_charPolyBlockMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {b : Matrix ι ι R} (hb : IsUnit b) :
    IsUnit (charPolyBlockMatrix b) := by
  have hb_det : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  have hmul₁ : charPolyBlockMatrix b * charPolyBlockMatrix b⁻¹ = 1 := by
    rw [charPolyBlockMatrix_mul, Matrix.mul_nonsing_inv b hb_det, charPolyBlockMatrix_one]
  have hmul₂ : charPolyBlockMatrix b⁻¹ * charPolyBlockMatrix b = 1 := by
    rw [charPolyBlockMatrix_mul, Matrix.nonsing_inv_mul b hb_det, charPolyBlockMatrix_one]
  exact ⟨⟨charPolyBlockMatrix b, charPolyBlockMatrix b⁻¹, hmul₁, hmul₂⟩, rfl⟩

/-- The inverse of `Matrix.charPolyBlockMatrix b` for an invertible matrix `b` is
`Matrix.charPolyBlockMatrix b⁻¹`. -/
@[simp]
theorem inv_charPolyBlockMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {b : Matrix ι ι R} (hb : IsUnit b) :
    (charPolyBlockMatrix b)⁻¹ = charPolyBlockMatrix b⁻¹ := by
  have hb_det : IsUnit b.det := (Matrix.isUnit_iff_isUnit_det b).mp hb
  refine Matrix.inv_eq_left_inv ?_
  rw [charPolyBlockMatrix_mul, Matrix.nonsing_inv_mul b hb_det, charPolyBlockMatrix_one]

/-- The determinant of `Matrix.charPolyBlockMatrix b` equals the determinant of `b`. -/
@[simp]
theorem det_charPolyBlockMatrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (b : Matrix ι ι R) :
    (charPolyBlockMatrix b).det = b.det := by
  let e : Option ι ≃ Unit ⊕ ι :=
    { toFun := fun x ↦ Option.elim x (Sum.inl ()) Sum.inr
      invFun := Sum.elim (fun _ ↦ none) some
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟩ | i <;> rfl }
  have hblock : (charPolyBlockMatrix b).submatrix e.symm e.symm =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 0 b := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;> simp [e]
  rw [← Matrix.det_reindex_self e, Matrix.reindex_apply, hblock,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

@[simp]
theorem vecMul_charPolyBlockMatrix_none {ι₁ ι₂ R : Type*} [Fintype ι₂] [Semiring R]
    (z : Option ι₂ → R) (b : Matrix ι₂ ι₁ R) :
    Matrix.vecMul z (charPolyBlockMatrix b) none = z none := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_option]

@[simp]
theorem vecMul_charPolyBlockMatrix_some {ι₁ ι₂ R : Type*} [Fintype ι₂] [Semiring R]
    (z : Option ι₂ → R) (b : Matrix ι₂ ι₁ R) (j : ι₁) :
    Matrix.vecMul z (charPolyBlockMatrix b) (some j) = ∑ i : ι₂, z (some i) * b i j := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_option]

end BlockMatrix

end Matrix

/-! ### 2. Linear coordinate change and projective spectrum for multivariate polynomials -/

namespace MvPolynomial

/-- The `R`-algebra homomorphism `MvPolynomial (Option ι₁) R →ₐ[R] MvPolynomial (Option ι₂) R`
induced by a matrix `b : Matrix ι₂ ι₁ R`, fixing `X none` and mapping
`X (some j) ↦ ∑ i, C (b i j) * X (some i)`. -/
noncomputable def charPolyRename {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommSemiring R]
    (b : Matrix ι₂ ι₁ R) : MvPolynomial (Option ι₁) R →ₐ[R] MvPolynomial (Option ι₂) R :=
  MvPolynomial.aeval fun x ↦ Option.elim x (MvPolynomial.X none)
    fun j ↦ ∑ i : ι₂, MvPolynomial.C (b i j) * MvPolynomial.X (some i)

/-- Definitional formula for `MvPolynomial.charPolyRename`. -/
theorem charPolyRename_def {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommSemiring R]
    (b : Matrix ι₂ ι₁ R) :
    charPolyRename b = MvPolynomial.aeval (fun x ↦ Option.elim x (MvPolynomial.X none)
      fun j ↦ ∑ i : ι₂, MvPolynomial.C (b i j) * MvPolynomial.X (some i)) := (rfl)

@[simp, grind =]
theorem charPolyRename_X_none {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommSemiring R]
    (b : Matrix ι₂ ι₁ R) :
    charPolyRename b (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [charPolyRename]

@[simp, grind =]
theorem charPolyRename_X_some {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommSemiring R]
    (b : Matrix ι₂ ι₁ R) (j : ι₁) :
    charPolyRename b (MvPolynomial.X (some j)) =
      ∑ i : ι₂, MvPolynomial.C (b i j) * MvPolynomial.X (some i) := by
  simp [charPolyRename]

/-- Evaluating `MvPolynomial.charPolyRename b f` at `z` equals evaluating `f` at the
row-vector product `z ᵥ* Matrix.charPolyBlockMatrix b`. -/
theorem eval_charPolyRename {ι₁ ι₂ R : Type*} [Fintype ι₂] [CommSemiring R]
    (b : Matrix ι₂ ι₁ R) (z : Option ι₂ → R) (f : MvPolynomial (Option ι₁) R) :
    MvPolynomial.eval z (charPolyRename b f) =
      MvPolynomial.eval (Matrix.vecMul z (Matrix.charPolyBlockMatrix b)) f := by
  have hcomp : (MvPolynomial.aeval z).comp (charPolyRename b) =
      MvPolynomial.aeval (Matrix.vecMul z (Matrix.charPolyBlockMatrix b)) := by
    refine MvPolynomial.algHom_ext fun x ↦ ?_
    cases x with
    | none => simp
    | some j =>
      simp only [AlgHom.coe_comp, Function.comp_apply, charPolyRename_X_some, map_sum, map_mul,
        aeval_C, Algebra.algebraMap_self, RingHom.id_apply, aeval_X,
        Matrix.vecMul_charPolyBlockMatrix_some]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  simpa only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_eq_eval] using
    AlgHom.congr_fun hcomp f

/-- The affine zero locus (projective spectrum cone) of a multivariate polynomial `f` over `R`. -/
def projectiveSpectrum {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) : Set (σ → R) :=
  {z : σ → R | MvPolynomial.eval z f = 0}

/-- Definitional formula for `MvPolynomial.projectiveSpectrum`. -/
theorem projectiveSpectrum_def {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) :
    projectiveSpectrum f = {z : σ → R | MvPolynomial.eval z f = 0} := (rfl)

@[simp]
theorem mem_projectiveSpectrum_iff {σ R : Type*} [CommSemiring R] {f : MvPolynomial σ R}
    {z : σ → R} :
    z ∈ projectiveSpectrum f ↔ MvPolynomial.eval z f = 0 := Iff.rfl

end MvPolynomial

/-! ### 3. Generic characteristic matrix and multivariable characteristic polynomial -/

namespace LieModule

section Generic

variable (R L V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The generic multivariable characteristic matrix of an `L`-module `V` with respect to an
`R`-basis `B` of `L` and an `R`-basis `c` of `V`:
`x_none • 1 + ∑ i, x_(some i) • toMatrix c c (toEnd R L V (B i))`. -/
noncomputable def genericCharMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι R L) (c : Module.Basis κ R V) :
    Matrix κ κ (MvPolynomial (Option ι) R) :=
  Matrix.scalar κ (MvPolynomial.X none) +
    ∑ i : ι, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) •
      (LinearMap.toMatrix c c (toEnd R L V (B i))).map MvPolynomial.C

/-- Definitional formula for `LieModule.genericCharMatrix`. -/
theorem genericCharMatrix_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι R L) (c : Module.Basis κ R V) :
    genericCharMatrix R L V B c =
      Matrix.scalar κ (MvPolynomial.X none) +
        ∑ i : ι, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) •
          (LinearMap.toMatrix c c (toEnd R L V (B i))).map MvPolynomial.C := (rfl)

/-- Entrywise formula for `LieModule.genericCharMatrix`. -/
theorem genericCharMatrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι R L) (c : Module.Basis κ R V) (j k : κ) :
    genericCharMatrix R L V B c j k =
      (if j = k then MvPolynomial.X none else 0) +
        ∑ i : ι, MvPolynomial.X (some i) *
          MvPolynomial.C (LinearMap.toMatrix c c (toEnd R L V (B i)) j k) := by
  simp [genericCharMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

variable {R L V}

/-- The determinant of `LieModule.genericCharMatrix` is independent of the choice of basis on
`V`, even across distinct index types. -/
theorem det_genericCharMatrix_eq {ι κ κ' : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (B : Module.Basis ι R L) (c : Module.Basis κ R V) (c' : Module.Basis κ' R V) :
    (genericCharMatrix R L V B c').det = (genericCharMatrix R L V B c).det := by
  let P : Matrix κ' κ (MvPolynomial (Option ι) R) := (c'.toMatrix c).map MvPolynomial.C
  let Q : Matrix κ κ' (MvPolynomial (Option ι) R) := (c.toMatrix c').map MvPolynomial.C
  have hPQ : P * Q = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.one_apply]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip]
    refine Matrix.ext fun i j ↦ ?_
    simp [Matrix.one_apply]
  have hconj : genericCharMatrix R L V B c' = P * genericCharMatrix R L V B c * Q := by
    simp only [genericCharMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · simp_rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      dsimp only [P, Q]
      rw [← Matrix.map_mul, ← Matrix.map_mul,
        basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  rw [hconj]
  exact Matrix.det_conj_of_mul_eq_one hPQ hQP

private theorem isHomogeneous_det_genericCharMatrix {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (B : Module.Basis ι R L) (c : Module.Basis κ R V) :
    MvPolynomial.IsHomogeneous (genericCharMatrix R L V B c).det (Fintype.card κ) := by
  have hentry (j k : κ) : (genericCharMatrix R L V B c j k).IsHomogeneous 1 := by
    rw [genericCharMatrix_apply]
    refine MvPolynomial.IsHomogeneous.add ?_ (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_)
    · split_ifs
      · exact MvPolynomial.isHomogeneous_X R none
      · exact MvPolynomial.isHomogeneous_zero (Option ι) R 1
    · rw [mul_comm]
      exact MvPolynomial.isHomogeneous_C_mul_X _ (some i)
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul,
    ← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Option ι) R)]
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun j ↦ genericCharMatrix R L V B c (σ j) j) (fun _ ↦ 1) fun j _ ↦ hentry (σ j) j

end Generic

section CharPoly

variable (R L V : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [Module.Free R V] [Module.Finite R V]

/-- The multivariable characteristic polynomial of a finite free `L`-module `V` with respect to a
finite `R`-basis `B` of `L`:
$$\det\bigl(x_0 \cdot \mathrm{id}_V + \sum_{i \in \iota} x_i \cdot \rho_V(B_i)\bigr).$$ -/
noncomputable def charPoly {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    MvPolynomial (Option ι) R :=
  (genericCharMatrix R L V B (Module.Free.chooseBasis R V)).det

/-- Definitional formula for `LieModule.charPoly`. -/
theorem charPoly_def {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    charPoly R L V B = (genericCharMatrix R L V B (Module.Free.chooseBasis R V)).det := (rfl)

variable {R L V}

/-- `LieModule.charPoly` is the determinant of `LieModule.genericCharMatrix` in any finite basis
of `V`. -/
theorem charPoly_eq_det_genericCharMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι R L) (c : Module.Basis κ R V) :
    charPoly R L V B = (genericCharMatrix R L V B c).det :=
  det_genericCharMatrix_eq B c (Module.Free.chooseBasis R V)

/-- Evaluating `LieModule.charPoly R L V B` along a ring homomorphism `f : R →+* S` and point
`z : Option ι → S` computes the determinant of the `f`-mapped characteristic matrix in any basis
`c` of `V`. -/
theorem eval₂_charPoly {ι κ S : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CommRing S]
    (f : R →+* S) (z : Option ι → S) (B : Module.Basis ι R L) (c : Module.Basis κ R V) :
    MvPolynomial.eval₂ f z (charPoly R L V B) =
      (Matrix.scalar κ (z none) +
        ∑ i : ι, z (some i) •
          (LinearMap.toMatrix c c (toEnd R L V (B i))).map f).det := by
  rw [charPoly_eq_det_genericCharMatrix B c, ← MvPolynomial.coe_eval₂Hom, RingHom.map_det]
  congr 1
  ext j k
  simp [genericCharMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Evaluating `LieModule.charPoly R L V B` in an `R`-algebra `S` computes the determinant of the
corresponding base-changed endomorphism on `S ⊗[R] V`. -/
theorem aeval_charPoly {ι S : Type*} [Fintype ι] [CommRing S] [Algebra R S]
    (z : Option ι → S) (B : Module.Basis ι R L) :
    MvPolynomial.aeval z (charPoly R L V B) =
      LinearMap.det (z none • LinearMap.id +
        ∑ i : ι, z (some i) • (toEnd R L V (B i)).baseChange S) := by
  let c := Module.Free.chooseBasis R V
  rw [MvPolynomial.aeval_def, eval₂_charPoly (algebraMap R S) z B c,
    ← LinearMap.det_toMatrix (Algebra.TensorProduct.basis S c)]
  congr 1
  ext j k
  simp [LinearMap.toMatrix_baseChange, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]

/-- Evaluating `LieModule.charPoly R L V B` at `z : Option ι → R` yields
`LinearMap.det (z none • LinearMap.id + ∑ i, z (some i) • toEnd R L V (B i))`. -/
theorem eval_charPoly {ι : Type*} [Fintype ι] (z : Option ι → R) (B : Module.Basis ι R L) :
    MvPolynomial.eval z (charPoly R L V B) =
      LinearMap.det (z none • LinearMap.id + ∑ i : ι, z (some i) • toEnd R L V (B i)) := by
  let c := Module.Free.chooseBasis R V
  rw [← MvPolynomial.eval₂_id, eval₂_charPoly (RingHom.id R) z B c, ← LinearMap.det_toMatrix c]
  congr 1
  ext j k
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]

/-- Evaluating `LieModule.charPoly R L V B` at `(z₀, 0, …, 0)` gives `z₀ ^ Module.finrank R V`. -/
@[simp]
theorem eval_charPoly_optionElim_zero {ι : Type*} [Fintype ι] (z₀ : R) (B : Module.Basis ι R L) :
    MvPolynomial.eval (fun x ↦ Option.elim x z₀ 0) (charPoly R L V B) =
      z₀ ^ Module.finrank R V := by
  simp [eval_charPoly, LinearMap.det_smul]

/-- Evaluating `LieModule.charPoly R L V B` at `(1, 0, …, 0)` gives `1`. -/
theorem eval_charPoly_optionElim_one {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    MvPolynomial.eval (fun x ↦ Option.elim x (1 : R) 0) (charPoly R L V B) = 1 := by
  simp [eval_charPoly]

/-- Over a nontrivial commutative ring `R`, `LieModule.charPoly R L V B` is nonzero. -/
theorem charPoly_ne_zero [Nontrivial R] {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    charPoly R L V B ≠ 0 := by
  intro h
  have h1 := eval_charPoly_optionElim_one (V := V) B
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- `LieModule.charPoly R L V B` is homogeneous of degree `Module.finrank R V`. -/
theorem isHomogeneous_charPoly {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    MvPolynomial.IsHomogeneous (charPoly R L V B) (Module.finrank R V) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (charPoly R L V B) 0]
    exact MvPolynomial.isHomogeneous_zero (Option ι) R _
  · rw [charPoly_def, Module.finrank_eq_card_chooseBasisIndex]
    exact isHomogeneous_det_genericCharMatrix B (Module.Free.chooseBasis R V)

/-- The total degree of `LieModule.charPoly R L V B` is at most `Module.finrank R V`. -/
theorem totalDegree_charPoly_le {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    (charPoly R L V B).totalDegree ≤ Module.finrank R V :=
  (isHomogeneous_charPoly B).totalDegree_le

/-- Over a nontrivial commutative ring `R`, the total degree of `LieModule.charPoly R L V B` equals
`Module.finrank R V`. -/
theorem totalDegree_charPoly [Nontrivial R] {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    (charPoly R L V B).totalDegree = Module.finrank R V :=
  (isHomogeneous_charPoly B).totalDegree (charPoly_ne_zero B)

end CharPoly

/-! ### 4. Basis change on `L` and projective spectrum equivalence -/

section BasisChange

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

private theorem genericCharMatrix_compLieHom {L' ι ι' κ : Type*}
    [LieRing L'] [LieAlgebra R L'] [Fintype ι] [Fintype ι'] [Fintype κ] [DecidableEq κ]
    (φ : L' →ₗ⁅R⁆ L) (B' : Module.Basis ι' R L') (B : Module.Basis ι R L)
    (c : Module.Basis κ R V) (m : Matrix ι' ι R) (hm : ∀ i, φ (B' i) = ∑ j, m i j • B j) :
    (let _ := LieRingModule.compLieHom V φ
     let _ := LieModule.compLieHom V φ
     genericCharMatrix R L' V B' c) =
      (genericCharMatrix R L V B c).map (MvPolynomial.charPolyRename m) := by
  let _ := LieRingModule.compLieHom V φ
  let _ := LieModule.compLieHom V φ
  refine Matrix.ext fun a d ↦ ?_
  simp only [genericCharMatrix_apply, Matrix.map_apply, map_add, map_sum, map_mul,
    MvPolynomial.charPolyRename_X_some, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  congr 1
  · split_ifs <;> simp
  · simp_rw [MvPolynomial.algebraMap_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_eq :
        ∑ x : ι, MvPolynomial.C (m i x) * MvPolynomial.X (some i) *
            MvPolynomial.C (LinearMap.toMatrix c c (toEnd R L V (B x)) a d) =
          MvPolynomial.X (some i) *
            MvPolynomial.C (∑ x : ι, m i x * LinearMap.toMatrix c c (toEnd R L V (B x)) a d) :=
      calc
        ∑ x : ι, MvPolynomial.C (m i x) * MvPolynomial.X (some i) *
            MvPolynomial.C (LinearMap.toMatrix c c (toEnd R L V (B x)) a d)
          = ∑ x : ι, MvPolynomial.X (some i) *
              MvPolynomial.C (m i x * LinearMap.toMatrix c c (toEnd R L V (B x)) a d) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [mul_right_comm, mul_comm _ (MvPolynomial.X (some i)), ← map_mul]
        _ = MvPolynomial.X (some i) *
              MvPolynomial.C
                (∑ x : ι, m i x * LinearMap.toMatrix c c (toEnd R L V (B x)) a d) := by
            rw [← Finset.mul_sum, ← map_sum]
    rw [hsum_eq]
    congr 2
    have hend : toEnd R L' V (B' i) = toEnd R L V (∑ j : ι, m i j • B j) := by
      ext v
      change ⁅φ (B' i), v⁆ = ⁅∑ j : ι, m i j • B j, v⁆
      rw [hm i]
    rw [hend, map_sum]
    simp [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

variable [Module.Free R V] [Module.Finite R V]

/-- Pulling back the `L`-module `V` along a Lie algebra homomorphism `φ : L' →ₗ⁅R⁆ L` transforms
`LieModule.charPoly` by `MvPolynomial.charPolyRename ((B.toMatrix (φ ∘ B'))ᵀ)`. -/
theorem charPoly_compLieHom {L' ι ι' : Type*} [LieRing L'] [LieAlgebra R L']
    [Fintype ι] [Fintype ι'] (φ : L' →ₗ⁅R⁆ L)
    (B' : Module.Basis ι' R L') (B : Module.Basis ι R L) :
    (let _ := LieRingModule.compLieHom V φ
     let _ := LieModule.compLieHom V φ
     charPoly R L' V B') =
      MvPolynomial.charPolyRename ((B.toMatrix (φ ∘ B'))ᵀ) (charPoly R L V B) := by
  let _ := LieRingModule.compLieHom V φ
  let _ := LieModule.compLieHom V φ
  let c := Module.Free.chooseBasis R V
  rw [charPoly_eq_det_genericCharMatrix B' c, charPoly_eq_det_genericCharMatrix B c,
    AlgHom.map_det]
  congr 1
  exact genericCharMatrix_compLieHom φ B' B c ((B.toMatrix (φ ∘ B'))ᵀ) fun i ↦ by
    simp [Matrix.transpose_apply]

/-- Explicit-matrix version of `LieModule.charPoly_compLieHom`. -/
theorem charPoly_compLieHom_of_matrix {L' ι ι' : Type*} [LieRing L'] [LieAlgebra R L']
    [Fintype ι] [Fintype ι'] (φ : L' →ₗ⁅R⁆ L)
    (B' : Module.Basis ι' R L') (B : Module.Basis ι R L)
    (m : Matrix ι' ι R) (hm : ∀ i, φ (B' i) = ∑ j, m i j • B j) :
    (let _ := LieRingModule.compLieHom V φ
     let _ := LieModule.compLieHom V φ
     charPoly R L' V B') = MvPolynomial.charPolyRename m (charPoly R L V B) := by
  let _ := LieRingModule.compLieHom V φ
  let _ := LieModule.compLieHom V φ
  let c := Module.Free.chooseBasis R V
  rw [charPoly_eq_det_genericCharMatrix B' c, charPoly_eq_det_genericCharMatrix B c,
    AlgHom.map_det]
  congr 1
  exact genericCharMatrix_compLieHom φ B' B c m hm

/-- Changing basis on `L` from `B₁` to `B₂` transforms `LieModule.charPoly` via
`MvPolynomial.charPolyRename ((B₁.toMatrix B₂)ᵀ)`. -/
theorem charPoly_basisChange {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B₁ : Module.Basis ι₁ R L) (B₂ : Module.Basis ι₂ R L) :
    charPoly R L V B₂ = MvPolynomial.charPolyRename ((B₁.toMatrix B₂)ᵀ) (charPoly R L V B₁) := by
  let c := Module.Free.chooseBasis R V
  rw [charPoly_eq_det_genericCharMatrix B₂ c, charPoly_eq_det_genericCharMatrix B₁ c,
    AlgHom.map_det, AlgHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun a d ↦ ?_
  simp only [genericCharMatrix_apply, Matrix.map_apply, map_add, map_sum, map_mul,
    MvPolynomial.charPolyRename_X_some, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  congr 1
  · split_ifs <;> simp
  · simp_rw [MvPolynomial.algebraMap_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_eq :
        ∑ x : ι₁, MvPolynomial.C ((B₁.toMatrix B₂)ᵀ i x) * MvPolynomial.X (some i) *
            MvPolynomial.C (LinearMap.toMatrix c c (toEnd R L V (B₁ x)) a d) =
          MvPolynomial.X (some i) *
            MvPolynomial.C (∑ x : ι₁,
              (B₁.toMatrix B₂)ᵀ i x * LinearMap.toMatrix c c (toEnd R L V (B₁ x)) a d) :=
      calc
        ∑ x : ι₁, MvPolynomial.C ((B₁.toMatrix B₂)ᵀ i x) * MvPolynomial.X (some i) *
            MvPolynomial.C (LinearMap.toMatrix c c (toEnd R L V (B₁ x)) a d)
          = ∑ x : ι₁, MvPolynomial.X (some i) *
              MvPolynomial.C ((B₁.toMatrix B₂)ᵀ i x *
                LinearMap.toMatrix c c (toEnd R L V (B₁ x)) a d) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [mul_right_comm, mul_comm _ (MvPolynomial.X (some i)), ← map_mul]
        _ = MvPolynomial.X (some i) *
              MvPolynomial.C (∑ x : ι₁,
                (B₁.toMatrix B₂)ᵀ i x * LinearMap.toMatrix c c (toEnd R L V (B₁ x)) a d) := by
            rw [← Finset.mul_sum, ← map_sum]
    rw [hsum_eq]
    congr 2
    have hB₂ : B₂ i = ∑ j : ι₁, (B₁.toMatrix B₂)ᵀ i j • B₁ j := by
      simp [Matrix.transpose_apply]
    rw [hB₂, map_sum]
    simp [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]

/-- Evaluating `LieModule.charPoly R L V B₂` at `z` equals evaluating `LieModule.charPoly R L V B₁`
at `z ᵥ* Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)`. -/
theorem eval_charPoly_basisChange {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B₁ : Module.Basis ι₁ R L) (B₂ : Module.Basis ι₂ R L) (z : Option ι₂ → R) :
    MvPolynomial.eval z (charPoly R L V B₂) =
      MvPolynomial.eval (Matrix.vecMul z (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)))
        (charPoly R L V B₁) := by
  rw [charPoly_basisChange B₁ B₂, MvPolynomial.eval_charPolyRename]

end BasisChange

section BasisChangeSpectrum

private theorem isUnit_transpose_toMatrix {R L ι : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L) :
    IsUnit ((B₁.toMatrix B₂)ᵀ) := by
  have h1 : (B₁.toMatrix B₂)ᵀ * (B₂.toMatrix B₁)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have h2 : (B₂.toMatrix B₁)ᵀ * (B₁.toMatrix B₂)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  exact ⟨⟨(B₁.toMatrix B₂)ᵀ, (B₂.toMatrix B₁)ᵀ, h1, h2⟩, rfl⟩

/-- The `R`-linear equivalence `(Option ι → R) ≃ₗ[R] (Option ι → R)` induced by a change of basis
from `B₁` to `B₂` on `L`, mapping the projective spectrum of `charPoly R L V B₁` onto that of
`charPoly R L V B₂`. -/
noncomputable def charPolyBasisChangeLinearEquiv (R L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] {ι : Type*} [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L) :
    (Option ι → R) ≃ₗ[R] (Option ι → R) where
  toFun w := Matrix.vecMul w (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹
  map_add' _ _ := Matrix.add_vecMul _ _ _
  map_smul' _ _ := Matrix.smul_vecMul _ _ _
  invFun z := Matrix.vecMul z (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))
  left_inv w := by
    dsimp only
    have hD : IsUnit (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)) :=
      Matrix.isUnit_charPolyBlockMatrix (isUnit_transpose_toMatrix B₁ B₂)
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
      Matrix.vecMul_one]
  right_inv z := by
    dsimp only
    have hD : IsUnit (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)) :=
      Matrix.isUnit_charPolyBlockMatrix (isUnit_transpose_toMatrix B₁ B₂)
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
      Matrix.vecMul_one]

/-- Definitional characterization of `LieModule.charPolyBasisChangeLinearEquiv`. -/
theorem charPolyBasisChangeLinearEquiv_def {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ι : Type*} [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L) :
    (charPolyBasisChangeLinearEquiv R L B₁ B₂ : (Option ι → R) → (Option ι → R)) =
      fun w ↦ Matrix.vecMul w (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹ := (rfl)

@[simp]
theorem charPolyBasisChangeLinearEquiv_apply {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ι : Type*} [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L)
    (w : Option ι → R) :
    charPolyBasisChangeLinearEquiv R L B₁ B₂ w =
      Matrix.vecMul w (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹ := (rfl)

@[simp]
theorem charPolyBasisChangeLinearEquiv_symm_apply {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ι : Type*} [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L)
    (z : Option ι → R) :
    (charPolyBasisChangeLinearEquiv R L B₁ B₂).symm z =
      Matrix.vecMul z (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)) := (rfl)

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [Module.Free R V] [Module.Finite R V]

theorem mem_projectiveSpectrum_charPolyBasisChangeLinearEquiv_iff {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L) (w : Option ι → R) :
    charPolyBasisChangeLinearEquiv R L B₁ B₂ w ∈
        MvPolynomial.projectiveSpectrum (charPoly R L V B₂) ↔
      w ∈ MvPolynomial.projectiveSpectrum (charPoly R L V B₁) := by
  have hD : IsUnit (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ)) :=
    Matrix.isUnit_charPolyBlockMatrix (isUnit_transpose_toMatrix B₁ B₂)
  simp only [MvPolynomial.mem_projectiveSpectrum_iff, charPolyBasisChangeLinearEquiv_apply,
    eval_charPoly_basisChange B₁ B₂]
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD),
    Matrix.vecMul_one]

/-- The projective spectrum of `charPoly R L V B₂` is the linear image of that of
`charPoly R L V B₁` under multiplication by
`(Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹`. -/
theorem projectiveSpectrum_charPoly_basisChange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι R L) :
    MvPolynomial.projectiveSpectrum (charPoly R L V B₂) =
      (fun w ↦ Matrix.vecMul w (Matrix.charPolyBlockMatrix ((B₁.toMatrix B₂)ᵀ))⁻¹) ''
        MvPolynomial.projectiveSpectrum (charPoly R L V B₁) := by
  ext z
  refine ⟨fun hz ↦ ⟨(charPolyBasisChangeLinearEquiv R L B₁ B₂).symm z, ?_, ?_⟩, ?_⟩
  · simpa [MvPolynomial.mem_projectiveSpectrum_iff, eval_charPoly_basisChange B₁ B₂] using hz
  · exact (charPolyBasisChangeLinearEquiv R L B₁ B₂).apply_symm_apply z
  · rintro ⟨w, hw, rfl⟩
    exact (mem_projectiveSpectrum_charPolyBasisChangeLinearEquiv_iff B₁ B₂ w).mpr hw

variable (R L V)

/-- Canonical bijection between the projective spectra of `charPoly R L V B₁` and
`charPoly R L V B₂` induced by `LieModule.charPolyBasisChangeLinearEquiv`. -/
noncomputable def projectiveSpectrumEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι R L) :
    MvPolynomial.projectiveSpectrum (charPoly R L V B₁) ≃
      MvPolynomial.projectiveSpectrum (charPoly R L V B₂) where
  toFun w := ⟨charPolyBasisChangeLinearEquiv R L B₁ B₂ w.val,
    (mem_projectiveSpectrum_charPolyBasisChangeLinearEquiv_iff B₁ B₂ w.val).mpr w.property⟩
  invFun z := ⟨(charPolyBasisChangeLinearEquiv R L B₁ B₂).symm z.val, by
    have hz := z.property
    rw [MvPolynomial.mem_projectiveSpectrum_iff, eval_charPoly_basisChange B₁ B₂] at hz
    exact hz⟩
  left_inv w := Subtype.ext ((charPolyBasisChangeLinearEquiv R L B₁ B₂).left_inv w.val)
  right_inv z := Subtype.ext ((charPolyBasisChangeLinearEquiv R L B₁ B₂).right_inv z.val)

@[simp]
theorem coe_projectiveSpectrumEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι R L) (w : MvPolynomial.projectiveSpectrum (charPoly R L V B₁)) :
    (projectiveSpectrumEquiv R L V B₁ B₂ w : Option ι → R) =
      charPolyBasisChangeLinearEquiv R L B₁ B₂ w.val := (rfl)

@[simp]
theorem coe_projectiveSpectrumEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₁ B₂ : Module.Basis ι R L) (z : MvPolynomial.projectiveSpectrum (charPoly R L V B₂)) :
    ((projectiveSpectrumEquiv R L V B₁ B₂).symm z : Option ι → R) =
      (charPolyBasisChangeLinearEquiv R L B₁ B₂).symm z.val := (rfl)

/-- Over a topological ring `R`, changing basis on `L` induces a homeomorphism between the
projective spectra of `charPoly R L V B₁` and `charPoly R L V B₂`. -/
noncomputable def projectiveSpectrumHomeomorph [TopologicalSpace R] [IsTopologicalRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (B₁ B₂ : Module.Basis ι R L) :
    MvPolynomial.projectiveSpectrum (charPoly R L V B₁) ≃ₜ
      MvPolynomial.projectiveSpectrum (charPoly R L V B₂) where
  toEquiv := projectiveSpectrumEquiv R L V B₁ B₂
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    simp only [charPolyBasisChangeLinearEquiv_apply, Matrix.vecMul, dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
    simp only [charPolyBasisChangeLinearEquiv_symm_apply, Matrix.vecMul, dotProduct]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const

end BasisChangeSpectrum

/-! ### 5. Module isomorphisms, automorphisms, and inner automorphism invariance -/

section Equivariance

variable {R L V W : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- Isomorphic `L`-modules have the same multivariable characteristic polynomial. -/
theorem charPoly_congr {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) (e : V ≃ₗ⁅R,L⁆ W) :
    charPoly R L V B = charPoly R L W B := by
  let c := Module.Free.chooseBasis R V
  let c' := c.map e.toLinearEquiv
  rw [charPoly_eq_det_genericCharMatrix B c, charPoly_eq_det_genericCharMatrix B c']
  congr 1
  refine Matrix.ext fun a d ↦ ?_
  simp only [genericCharMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simp only [LinearMap.toMatrix_apply, toEnd_apply_apply, c', Module.Basis.map_repr,
    Module.Basis.map_apply, LinearEquiv.trans_apply, LieModuleEquiv.coe_toLinearEquiv,
    ← LieModuleEquiv.coe_toLieModuleHom, ← LieModuleHom.map_lie]
  simp only [LieModuleEquiv.coe_toLieModuleHom, ← LieModuleEquiv.coe_toLinearEquiv,
    LinearEquiv.symm_apply_apply]

end Equivariance

section AutomorphismInvariance

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [Module.Free R V] [Module.Finite R V]

/-- Pushing forward the basis `B` of `L` along a Lie algebra automorphism `τ : L ≃ₗ⁅R⁆ L`
corresponds to pulling back the `L`-action on `V` along `τ.toLieHom`. -/
theorem charPoly_map_lieEquiv {ι : Type*} [Fintype ι]
    (B : Module.Basis ι R L) (τ : L ≃ₗ⁅R⁆ L) :
    charPoly R L V (B.map τ.toLinearEquiv) =
      (let instM := LieModule.compLieHom V τ.toLieHom
       let _ := LieRingModule.compLieHom V τ.toLieHom
       let _ := instM
       charPoly R L V B) := by
  let c := Module.Free.chooseBasis R V
  have hlhs := charPoly_eq_det_genericCharMatrix (B.map τ.toLinearEquiv) c
  let instM := LieModule.compLieHom V τ.toLieHom
  let _ := LieRingModule.compLieHom V τ.toLieHom
  let _ := instM
  rw [hlhs, charPoly_eq_det_genericCharMatrix B c]
  congr 1

/-- If a Lie algebra automorphism `τ : L ≃ₗ⁅R⁆ L` is intertwined with a linear automorphism `e`
of `V` (`e ⁅τ x, v⁆ = ⁅x, e v⁆`), then pushing `B` forward by `τ` preserves `LieModule.charPoly`.
-/
theorem charPoly_map_lieEquiv_eq_of_equiv {ι : Type*} [Fintype ι]
    (B : Module.Basis ι R L) (τ : L ≃ₗ⁅R⁆ L)
    (h : ∃ e : V ≃ₗ[R] V, ∀ (x : L) (v : V), e ⁅τ x, v⁆ = ⁅x, e v⁆) :
    charPoly R L V (B.map τ.toLinearEquiv) = charPoly R L V B := by
  obtain ⟨e, he⟩ := h
  let c := Module.Free.chooseBasis R V
  let c' := c.map e.symm
  rw [charPoly_eq_det_genericCharMatrix (B.map τ.toLinearEquiv) c',
    charPoly_eq_det_genericCharMatrix B c]
  congr 1
  refine Matrix.ext fun a d ↦ ?_
  simp only [genericCharMatrix_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simp only [LinearMap.toMatrix_apply, toEnd_apply_apply, Module.Basis.map_apply,
    LieEquiv.coe_toLinearEquiv, c', Module.Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm]
  rw [he, e.apply_symm_apply]

end AutomorphismInvariance

section InnerAutInvariance

/-- Pushing `B` forward by the adjoint component `u.adAct` of any element `u` of the coupled
inner automorphism group `LieModule.InnerAutGroup K L V` preserves `LieModule.charPoly`. -/
theorem charPoly_map_adAct {K L V ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] [Fintype ι] (B : Module.Basis ι K L) (u : InnerAutGroup K L V) :
    charPoly K L V (B.map u.adAct.toLinearEquiv) = charPoly K L V B := by
  refine charPoly_map_lieEquiv_eq_of_equiv B u.adAct ⟨u.modAct.symm, fun x v ↦ ?_⟩
  apply u.modAct.injective
  rw [u.modAct.apply_symm_apply, InnerAutGroup.modAct_lie, u.modAct.apply_symm_apply]

/-- For the adjoint representation `V = L`, any Lie algebra automorphism `τ : L ≃ₗ⁅R⁆ L`
preserves `LieModule.charPoly` when applied to the basis `B`. -/
theorem charPoly_adjoint_map_lieEquiv {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [Module.Free R L] [Module.Finite R L] [Fintype ι]
    (B : Module.Basis ι R L) (τ : L ≃ₗ⁅R⁆ L) :
    charPoly R L L (B.map τ.toLinearEquiv) = charPoly R L L B := by
  refine charPoly_map_lieEquiv_eq_of_equiv B τ ⟨τ.symm.toLinearEquiv, fun x v ↦ ?_⟩
  apply τ.toLinearEquiv.injective
  simp only [LieEquiv.coe_toLinearEquiv, τ.apply_symm_apply, LieEquiv.map_lie]

end InnerAutInvariance

/-! ### 6. Exact sequences, products, trivial modules, restriction, and scalar base change -/

section Structural

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Multiplicativity of `LieModule.charPoly` in a short exact sequence `0 → N → V → V ⧸ N → 0`
when `V`, `N`, and `V ⧸ N` are finite free over `R`. -/
theorem charPoly_eq_mul_of_free [Module.Free R V] [Module.Finite R V] {ι : Type*} [Fintype ι]
    (B : Module.Basis ι R L) (N : LieSubmodule R L V)
    [Module.Free R N] [Module.Finite R N] [Module.Free R (V ⧸ N)] [Module.Finite R (V ⧸ N)] :
    charPoly R L V B = charPoly R L N B * charPoly R L (V ⧸ N) B := by
  let bN := Module.Free.chooseBasis R N
  let bQ := Module.Free.chooseBasis R (V ⧸ N)
  let b := Module.Basis.sumQuot bN bQ
  let U : ι → Matrix _ _ R := fun i ↦
    Matrix.of fun j l ↦ b.repr (toEnd R L V (B i) (b (Sum.inr l))) (Sum.inl j)
  have htoMat (i : ι) :
      LinearMap.toMatrix b b (toEnd R L V (B i)) =
        Matrix.fromBlocks (LinearMap.toMatrix bN bN (toEnd R L N (B i))) (U i) 0
          (LinearMap.toMatrix bQ bQ (toEnd R L (V ⧸ N) (B i))) := by
    ext u v
    cases u with
    | inl j =>
      cases v with
      | inl k =>
        simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl, toEnd_apply_apply,
          Matrix.fromBlocks_apply₁₁]
        have hmem : ⁅B i, (bN k : V)⁆ ∈ N.toSubmodule := N.lie_mem (Submodule.coe_mem (bN k))
        exact Module.Basis.sumQuot_repr_inl_of_mem bN bQ _ hmem j
      | inr l =>
        simp [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, U, b]
    | inr j =>
      cases v with
      | inl k =>
        simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_inl, toEnd_apply_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hmem : ⁅B i, (bN k : V)⁆ ∈ N.toSubmodule := N.lie_mem (Submodule.coe_mem (bN k))
        exact Module.Basis.sumQuot_repr_inr_of_mem bN bQ _ hmem j
      | inr l =>
        simp only [LinearMap.toMatrix_apply, b, Module.Basis.sumQuot_repr_inr, toEnd_apply_apply,
          Matrix.fromBlocks_apply₂₂]
        have hmk : (N : Submodule R V).mkQ ⁅B i, Module.Basis.sumQuot bN bQ (Sum.inr l)⁆ =
            ⁅B i, bQ l⁆ := by
          change LieSubmodule.Quotient.mk' N ⁅B i, Module.Basis.sumQuot bN bQ (Sum.inr l)⁆ =
            ⁅B i, bQ l⁆
          rw [(LieSubmodule.Quotient.mk' N).map_lie]
          congr 1
          exact Module.Basis.sumQuot_inr bN bQ l
        rw [hmk]
  have hmat : genericCharMatrix R L V B b =
      Matrix.fromBlocks (genericCharMatrix R L N B bN)
        (∑ i : ι, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) •
          (U i).map MvPolynomial.C) 0
        (genericCharMatrix R L (V ⧸ N) B bQ) := by
    refine Matrix.ext fun u v ↦ ?_
    cases u <;> cases v <;>
      simp [genericCharMatrix_apply, htoMat, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
  rw [charPoly_eq_det_genericCharMatrix B b, hmat, Matrix.det_fromBlocks_zero₂₁,
    ← charPoly_eq_det_genericCharMatrix B bN, ← charPoly_eq_det_genericCharMatrix B bQ]

/-- `LieModule.charPoly` of a binary product of Lie modules is the product of their
characteristic polynomials. -/
theorem charPoly_prod {W ι : Type*} [AddCommGroup W] [Module R W]
    [LieRingModule L W] [LieModule R L W] [Module.Free R V] [Module.Finite R V]
    [Module.Free R W] [Module.Finite R W] [Fintype ι] (B : Module.Basis ι R L) :
    charPoly R L (V × W) B = charPoly R L V B * charPoly R L W B := by
  let c₁ := Module.Free.chooseBasis R V
  let c₂ := Module.Free.chooseBasis R W
  let c := c₁.prod c₂
  have htoMat (i : ι) :
      LinearMap.toMatrix c c (toEnd R L (V × W) (B i)) =
        Matrix.fromBlocks (LinearMap.toMatrix c₁ c₁ (toEnd R L V (B i))) 0 0
          (LinearMap.toMatrix c₂ c₂ (toEnd R L W (B i))) := by
    have hend : toEnd R L (V × W) (B i) = (toEnd R L V (B i)).prodMap (toEnd R L W (B i)) :=
      rfl
    rw [hend]
    exact LinearMap.toMatrix_prodMap c₁ c₂ c₁ c₂ (toEnd R L V (B i)) (toEnd R L W (B i))
  have hmat : genericCharMatrix R L (V × W) B c =
      Matrix.fromBlocks (genericCharMatrix R L V B c₁) 0 0 (genericCharMatrix R L W B c₂) := by
    refine Matrix.ext fun u v ↦ ?_
    cases u <;> cases v <;> simp [genericCharMatrix_apply, htoMat]
  rw [charPoly_eq_det_genericCharMatrix B c, hmat, Matrix.det_fromBlocks_zero₂₁,
    ← charPoly_eq_det_genericCharMatrix B c₁, ← charPoly_eq_det_genericCharMatrix B c₂]

/-- `LieModule.charPoly` of a finite direct sum of Lie modules is the product of the
characteristic polynomials of its summands. -/
theorem charPoly_directSum {α ι : Type*} [Fintype α] [Fintype ι]
    (M : α → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    [∀ a, LieRingModule L (M a)] [∀ a, LieModule R L (M a)]
    [∀ a, Module.Free R (M a)] [∀ a, Module.Finite R (M a)]
    (B : Module.Basis ι R L) :
    charPoly R L (⨁ a, M a) B = ∏ a : α, charPoly R L (M a) B := by
  classical
  let c (a : α) := Module.Free.chooseBasis R (M a)
  let e : (∀ a, M a) ≃ₗ[R] (⨁ a, M a) := (DirectSum.linearEquivFunOnFintype R α M).symm
  let b : Module.Basis (Σ a, Module.Free.ChooseBasisIndex R (M a)) R (⨁ a, M a) :=
    (Pi.basis c).map e
  have htoMat (i : ι) :
      LinearMap.toMatrix b b (toEnd R L (⨁ a, M a) (B i)) =
        Matrix.blockDiagonal' fun a ↦ LinearMap.toMatrix (c a) (c a) (toEnd R L (M a) (B i)) := by
    have hconj : e.symm.toLinearMap ∘ₗ toEnd R L (⨁ a, M a) (B i) ∘ₗ e.toLinearMap =
        LinearMap.piMap (fun a ↦ toEnd R L (M a) (B i)) := by
      refine LinearMap.ext fun g ↦ funext fun a ↦ ?_
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        toEnd_apply_apply, LinearMap.coe_piMap, Pi.map_apply, e, LinearEquiv.symm_symm]
      change (⁅B i, (DirectSum.linearEquivFunOnFintype R α M).symm g⁆ : ⨁ b, M b) a = _
      rw [DirectSum.lie_module_bracket_apply]
      change ⁅B i, (DirectSum.linearEquivFunOnFintype R α M)
        ((DirectSum.linearEquivFunOnFintype R α M).symm g) a⁆ = _
      rw [LinearEquiv.apply_symm_apply]
    rw [← LinearMap.toMatrix_piMap c c (fun a ↦ toEnd R L (M a) (B i)), ← hconj]
    ext ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
    simp [b, LinearMap.toMatrix_apply, Module.Basis.map_repr, Module.Basis.map_apply]
  have hmat : genericCharMatrix R L (⨁ a, M a) B b =
      Matrix.blockDiagonal' fun a ↦ genericCharMatrix R L (M a) B (c a) := by
    refine Matrix.ext fun ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ ↦ ?_
    by_cases ha : a₁ = a₂
    · subst ha
      simp [genericCharMatrix_apply, htoMat, Matrix.blockDiagonal'_apply]
    · have hne : (⟨a₁, j₁⟩ : Σ a, Module.Free.ChooseBasisIndex R (M a)) ≠ ⟨a₂, j₂⟩ := by
        intro h
        exact ha (congrArg Sigma.fst h)
      simp [genericCharMatrix_apply, htoMat, Matrix.blockDiagonal'_apply, ha, hne]
  rw [charPoly_eq_det_genericCharMatrix B b, hmat, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun a _ ↦ (charPoly_eq_det_genericCharMatrix B (c a)).symm

section PiCharPoly

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `LieModule.charPoly` of a finite dependent product of Lie modules (via
`LieHom.piRepresentation`) is the product of the characteristic polynomials of its factors. -/
theorem charPoly_pi {α ι : Type*} [Fintype α] [Fintype ι]
    (M : α → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
    [∀ a, LieRingModule L (M a)] [∀ a, LieModule R L (M a)]
    [∀ a, Module.Free R (M a)] [∀ a, Module.Finite R (M a)]
    (B : Module.Basis ι R L) :
    (let _ := LieRingModule.compLieHom (∀ a, M a)
       (LieHom.piRepresentation fun a ↦ toEnd R L (M a))
     let _ := LieModule.compLieHom (∀ a, M a)
       (LieHom.piRepresentation fun a ↦ toEnd R L (M a))
     charPoly R L (∀ a, M a) B) = ∏ a : α, charPoly R L (M a) B := by
  let _ := LieRingModule.compLieHom (∀ a, M a)
    (LieHom.piRepresentation fun a ↦ toEnd R L (M a))
  let _ := LieModule.compLieHom (∀ a, M a)
    (LieHom.piRepresentation fun a ↦ toEnd R L (M a))
  let e : (⨁ a, M a) ≃ₗ⁅R,L⁆ (∀ a, M a) :=
    { toLinearMap := (DirectSum.linearEquivFunOnFintype R α M).toLinearMap
      map_lie' := fun {x m} ↦ by
        ext a
        change ⁅x, m⁆ a = (LieHom.piRepresentation (fun b ↦ toEnd R L (M b)) x (m : ∀ b, M b)) a
        simp [DirectSum.lie_module_bracket_apply]
      invFun := (DirectSum.linearEquivFunOnFintype R α M).symm
      left_inv := (DirectSum.linearEquivFunOnFintype R α M).left_inv
      right_inv := (DirectSum.linearEquivFunOnFintype R α M).right_inv }
  rw [← charPoly_congr B e, charPoly_directSum]

end PiCharPoly

/-- On a trivial Lie module `V`, `LieModule.charPoly R L V B = MvPolynomial.X none ^ finrank R V`.
-/
theorem charPoly_of_isTrivial [Module.Free R V] [Module.Finite R V] [LieModule.IsTrivial L V]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    charPoly R L V B = MvPolynomial.X none ^ Module.finrank R V := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · let c := Module.Free.chooseBasis R V
    have hmat : genericCharMatrix R L V B c = Matrix.diagonal (fun _ ↦ MvPolynomial.X none) := by
      refine Matrix.ext fun j k ↦ ?_
      simp [genericCharMatrix_apply, LieModule.toEnd_eq_zero_of_isTrivial, Matrix.diagonal_apply]
    rw [charPoly_eq_det_genericCharMatrix B c, hmat, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]

/-- On a trivial Lie module `V` of rank `1`, `LieModule.charPoly R L V B = MvPolynomial.X none`. -/
theorem charPoly_of_isTrivial_of_finrank_eq_one [Module.Free R V] [Module.Finite R V]
    [LieModule.IsTrivial L V] {ι : Type*} [Fintype ι] (B : Module.Basis ι R L)
    (hfin : Module.finrank R V = 1) :
    charPoly R L V B = MvPolynomial.X none := by
  rw [charPoly_of_isTrivial B, hfin, pow_one]

/-- Specializing variables under a Lie algebra homomorphism `φ : L₁ →ₗ⁅R⁆ L` sending `B₁ i` to
`B (f i)` computes `LieModule.charPoly` of the restricted module. -/
theorem charPoly_compLieHom_of_apply_eq [Module.Free R V] [Module.Finite R V]
    {L₁ ι₁ ι : Type*} [LieRing L₁] [LieAlgebra R L₁] [Fintype ι₁] [Fintype ι] [DecidableEq ι]
    (φ : L₁ →ₗ⁅R⁆ L) (B₁ : Module.Basis ι₁ R L₁) (B : Module.Basis ι R L)
    (f : ι₁ → ι) (hf : ∀ i, φ (B₁ i) = B (f i)) :
    (let _ := LieRingModule.compLieHom V φ
     let _ := LieModule.compLieHom V φ
     charPoly R L₁ V B₁) =
      MvPolynomial.aeval (fun x ↦ Option.elim x (MvPolynomial.X none)
        fun j ↦ ∑ i : ι₁, if f i = j then MvPolynomial.X (some i) else 0)
        (charPoly R L V B) := by
  let _ := LieRingModule.compLieHom V φ
  let _ := LieModule.compLieHom V φ
  rw [charPoly_compLieHom φ B₁ B]
  congr 1
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  cases x with
  | none => simp
  | some j =>
    simp only [MvPolynomial.charPolyRename_X_some, MvPolynomial.aeval_X, Option.elim_some,
      Matrix.transpose_apply, Module.Basis.toMatrix_apply, Function.comp_apply, hf,
      Module.Basis.repr_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : f i = j
    · simp [hij]
    · simp [hij]

/-- Under an injective basis embedding `φ (B₁ i) = B (f i)` along `φ : L₁ →ₗ⁅R⁆ L`, any
`R`-algebra specialization `g` fixing `X none`, sending `X (some (f i)) ↦ X (some i)`, and
vanishing off `Set.range f` sends `charPoly R L V B` to `charPoly R L₁ V B₁`. -/
theorem charPoly_compLieHom_aeval [Module.Free R V] [Module.Finite R V]
    {L₁ ι₁ ι : Type*} [LieRing L₁] [LieAlgebra R L₁] [Fintype ι₁] [Fintype ι]
    (φ : L₁ →ₗ⁅R⁆ L) (B₁ : Module.Basis ι₁ R L₁) (B : Module.Basis ι R L)
    (f : ι₁ → ι) (hf : ∀ i, φ (B₁ i) = B (f i)) (hf_inj : Function.Injective f)
    (g : Option ι → MvPolynomial (Option ι₁) R)
    (hg0 : g none = MvPolynomial.X none)
    (hghit : ∀ i, g (some (f i)) = MvPolynomial.X (some i))
    (hgmiss : ∀ j, j ∉ Set.range f → g (some j) = 0) :
    MvPolynomial.aeval g (charPoly R L V B) =
      (let _ := LieRingModule.compLieHom V φ
       let _ := LieModule.compLieHom V φ
       charPoly R L₁ V B₁) := by
  classical
  rw [charPoly_compLieHom_of_apply_eq φ B₁ B f hf]
  congr 1
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  cases x with
  | none => simp [hg0]
  | some j =>
    simp only [MvPolynomial.aeval_X, Option.elim_some]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i₀, rfl⟩ := hj
      rw [hghit i₀, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hf_inj.ne hi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    · rw [hgmiss j hj, Finset.sum_eq_zero]
      intro i _
      have hne : f i ≠ j := fun h ↦ hj ⟨i, h⟩
      simp [hne]

/-- Restriction of `LieModule.charPoly` along a `LieSubalgebra` `L₁ ≤ L` whose basis `B₁` embeds
into a basis `B` of `L` via `f : ι₁ → ι`. -/
theorem charPoly_restrict_of_apply_eq [Module.Free R V] [Module.Finite R V]
    {ι₁ ι : Type*} [Fintype ι₁] [Fintype ι] [DecidableEq ι]
    (L₁ : LieSubalgebra R L) (B₁ : Module.Basis ι₁ R L₁) (B : Module.Basis ι R L)
    (f : ι₁ → ι) (hf : ∀ i, (B₁ i : L) = B (f i)) :
    MvPolynomial.aeval (fun x ↦ Option.elim x (MvPolynomial.X none)
        fun j ↦ ∑ i : ι₁, if f i = j then MvPolynomial.X (some i) else 0)
        (charPoly R L V B) = charPoly R L₁ V B₁ := by
  let c := Module.Free.chooseBasis R V
  have hcomp : charPoly R L₁ V B₁ =
      (let _ := LieRingModule.compLieHom V L₁.incl
       let _ := LieModule.compLieHom V L₁.incl
       charPoly R L₁ V B₁) := by
    have hlhs := charPoly_eq_det_genericCharMatrix (L := L₁) B₁ c
    let _ := LieRingModule.compLieHom V L₁.incl
    let _ := LieModule.compLieHom V L₁.incl
    rw [hlhs, charPoly_eq_det_genericCharMatrix B₁ c]
    rfl
  rw [hcomp, ← charPoly_compLieHom_of_apply_eq L₁.incl B₁ B f fun i ↦ by simpa using hf i]

/-- If `L₁ : LieSubalgebra R L` has basis `B₁` extending to a direct-sum basis `B` of `L`
(`B (.inl i) = B₁ i`), then specializing the complementary coordinates to `0` maps
`charPoly R L V B` to `charPoly R L₁ V B₁`. -/
theorem charPoly_restrict_sum [Module.Free R V] [Module.Finite R V]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (L₁ : LieSubalgebra R L) (B₁ : Module.Basis ι₁ R L₁) (B : Module.Basis (ι₁ ⊕ ι₂) R L)
    (hB : ∀ i, B (.inl i) = (B₁ i : L)) :
    MvPolynomial.aeval (fun x ↦ Option.elim x (MvPolynomial.X none)
        (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0)))
        (charPoly R L V B) = charPoly R L₁ V B₁ := by
  classical
  rw [← charPoly_restrict_of_apply_eq L₁ B₁ B Sum.inl fun i ↦ (hB i).symm]
  congr 1
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  cases x with
  | none => simp
  | some k =>
    cases k with
    | inl i₀ =>
      simp only [MvPolynomial.aeval_X, Option.elim_some, Sum.elim_inl]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    | inr j =>
      simp

/-- Extension of scalars `R →+* A` sends `LieModule.charPoly R L V B` to
`LieModule.charPoly A (A ⊗[R] L) (A ⊗[R] V) (B.baseChange A)`. -/
theorem map_charPoly_baseChange [Module.Free R V] [Module.Finite R V]
    {A ι : Type*} [CommRing A] [Algebra R A] [Fintype ι] (B : Module.Basis ι R L) :
    MvPolynomial.map (algebraMap R A) (charPoly R L V B) =
      charPoly A (A ⊗[R] L) (A ⊗[R] V) (B.baseChange A) := by
  let c := Module.Free.chooseBasis R V
  let cA := Algebra.TensorProduct.basis A c
  rw [charPoly_eq_det_genericCharMatrix B c, charPoly_eq_det_genericCharMatrix (B.baseChange A) cA,
    RingHom.map_det (MvPolynomial.map (algebraMap R A)), RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun a d ↦ ?_
  simp only [Matrix.map_apply, genericCharMatrix_apply, map_add, map_sum, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C]
  congr 1
  · split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    rw [Module.Basis.baseChange_apply, LieModule.toEnd_baseChange,
      LinearMap.toMatrix_baseChange, Matrix.map_apply]

end Structural

section FieldExact

/-- Over a field `K`, `LieModule.charPoly` is multiplicative on short exact sequences
`0 → N → V → V ⧸ N → 0` for any `LieSubmodule K L V`. -/
theorem charPoly_eq_mul_of_exact {K L V ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] [Fintype ι] (B : Module.Basis ι K L) (N : LieSubmodule K L V) :
    charPoly K L V B = charPoly K L N B * charPoly K L (V ⧸ N) B :=
  charPoly_eq_mul_of_free B N

end FieldExact

/-! ### 7. Non-vacuity witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Non-vacuity witness on a `2`-dimensional trivial module over `ℚ`, confirming degree `2` and
monomial specialization. -/
theorem charPoly_trivial_fin_two_rat :
    let _ := LieRingModule.compLieHom (Fin 2 → ℚ) (0 : ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin 2 → ℚ))
    let _ := LieModule.compLieHom (Fin 2 → ℚ) (0 : ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin 2 → ℚ))
    charPoly ℚ ℚ (Fin 2 → ℚ) (Module.Basis.singleton Unit ℚ) = MvPolynomial.X none ^ 2 := by
  extract_lets inst1 inst2
  have _ : LieModule.IsTrivial ℚ (Fin 2 → ℚ) := ⟨fun _ _ ↦ rfl⟩
  rw [charPoly_of_isTrivial, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Non-vacuity witness for `LieModule.eval_charPoly` on a nontrivial `ℚ`-representation of
`Matrix (Fin 2) (Fin 2) ℚ` via `Matrix.toLinAlgEquiv'`, giving a nontrivial linear dependence on
the Lie algebra coordinates. -/
theorem eval_charPoly_matrix_fin_two_diag_rat :
    let φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ (Fin 2 → ℚ) :=
      (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom.toLieHom
    let _ := LieRingModule.compLieHom (Fin 2 → ℚ) φ
    let _ := LieModule.compLieHom (Fin 2 → ℚ) φ
    let B := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
    MvPolynomial.eval (fun x ↦ Option.elim x (3 : ℚ) fun p ↦ if p = (0, 0) then 2 else 0)
        (charPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) B) = 15 := by
  extract_lets φ inst1 inst2 B
  rw [eval_charPoly, ← LinearMap.det_toMatrix (Pi.basisFun ℚ (Fin 2))]
  simp only [Option.elim_none, Option.elim_some]
  have hsum : ∑ i : Fin 2 × Fin 2,
      (if i = (0, 0) then (2 : ℚ) else 0) • toEnd ℚ _ (Fin 2 → ℚ) (B i) =
      (2 : ℚ) • toEnd ℚ _ (Fin 2 → ℚ) (B (0, 0)) := by
    rw [Finset.sum_eq_single (0, 0)]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hp
      exact False.elim (hp (Finset.mem_univ _))
  rw [hsum]
  simp only [map_add, map_smul, LinearMap.toMatrix_id]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℚ (Fin 2)) (Pi.basisFun ℚ (Fin 2))
      (toEnd ℚ _ (Fin 2 → ℚ) (B (0, 0))) = Matrix.single 0 0 1 := by
    ext j k
    simp [toEnd_apply_apply, LieRingModule.compLieHom_apply, B,
      Matrix.stdBasis_eq_single, Matrix.single_apply, φ]
  rw [hmat]
  norm_num [Matrix.det_fin_two]

end Witnesses

end LieModule

end
