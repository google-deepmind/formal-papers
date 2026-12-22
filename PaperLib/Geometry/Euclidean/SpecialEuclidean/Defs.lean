module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# The Special Euclidean Group, Homogeneous Representation, Screws, and Adjoint Duality

This module develops the foundational semidirect-product group structure of the three-dimensional
special Euclidean group $\mathrm{SE}(3, R)$, its faithful $4 \times 4$ homogeneous matrix
embedding, its isometric affine action on $R^3$, the six-dimensional $R$-module of screws
$\mathfrak{se}(3, R)$, the $6 \times 6$ adjoint and coadjoint representations, virtual-power
duality, and Klein's symmetric reciprocal bilinear form over an arbitrary commutative ring $R$:

- `SpecialEuclidean`: pairs $C = (\mathbf{R}, \mathbf{r})$ with $\mathbf{R} \in \mathrm{SO}(3, R)$
  and $\mathbf{r} \in R^3$, equipped with `Group`, pure rotation and translation embeddings
  `SpecialEuclidean.ofRot` and `SpecialEuclidean.ofTrans`, the faithful $4 \times 4$ homogeneous
  matrix homomorphism `SpecialEuclidean.homMatrixHom` (`SpecialEuclidean.toHomMatrix`), and the
  rigid affine `MulAction` on `Fin 3 → R`.
- `Screw`: six-dimensional twists and co-screws $\mathbf{X} = (\boldsymbol{\omega}, \mathbf{v})$
  equipped with `AddCommGroup`, `Module R`, pure angular/linear inclusions `Screw.ofAng` and
  `Screw.ofLin`, block-vector equivalence `Screw.toVecLinearEquiv` on `Fin 3 ⊕ Fin 3 → R`, and the
  injective $4 \times 4$ homogeneous hat map `Screw.hatMatrix`.
- `SpecialEuclidean.AdMatrix`, `SpecialEuclidean.adjoint`, `SpecialEuclidean.coadjoint`,
  `SpecialEuclidean.coadjointPullback`, `Screw.pairing`, and `Screw.reciprocal`: the $6 \times 6$
  adjoint homomorphism, $4 \times 4$ conjugation intertwining
  $\Phi_{\mathrm{hom}}(C)\widehat{\mathbf{X}}\Phi_{\mathrm{hom}}(C^{-1}) =
  \widehat{\mathrm{Ad}_C \mathbf{X}}$,
  power conservation between wrenches and twists, and $\mathrm{Ad}$-invariance of Klein's
  reciprocal product.

## Main declarations

- `EuclideanGeometry.SpecialEuclidean`, `EuclideanGeometry.SpecialEuclidean.ofRot`,
  `EuclideanGeometry.SpecialEuclidean.ofTrans`, `EuclideanGeometry.SpecialEuclidean.toHomMatrix`,
  `EuclideanGeometry.SpecialEuclidean.homMatrixHom`,
  `EuclideanGeometry.SpecialEuclidean.toHomMatrix_injective`,
  `EuclideanGeometry.SpecialEuclidean.det_toHomMatrix`.
- `EuclideanGeometry.Screw`, `EuclideanGeometry.Screw.ofAng`, `EuclideanGeometry.Screw.ofLin`,
  `EuclideanGeometry.Screw.toVecLinearEquiv`, `EuclideanGeometry.Screw.hatMatrix`,
  `EuclideanGeometry.Screw.hatMatrix_injective`.
- `EuclideanGeometry.SpecialEuclidean.AdMatrix`, `EuclideanGeometry.SpecialEuclidean.adjoint`,
  `EuclideanGeometry.SpecialEuclidean.AdMatrix_mul`,
  `EuclideanGeometry.SpecialEuclidean.AdMatrix_inv`,
  `EuclideanGeometry.SpecialEuclidean.toHomMatrix_mul_hatMatrix_mul_inv`.
- `EuclideanGeometry.Screw.pairing`, `EuclideanGeometry.SpecialEuclidean.coadjoint`,
  `EuclideanGeometry.SpecialEuclidean.coadjointPullback`,
  `EuclideanGeometry.SpecialEuclidean.pairing_coadjointPullback`,
  `EuclideanGeometry.SpecialEuclidean.pairing_coadjoint_adjoint`,
  `EuclideanGeometry.Screw.reciprocal`, `EuclideanGeometry.Screw.IsReciprocal`,
  `EuclideanGeometry.SpecialEuclidean.reciprocal_adjoint`.

## References

* Andreas Mueller, *Screw and Lie Group Theory in Multibody Dynamics -- Recursive Algorithms and
  Equations of Motion of Tree-Topology Systems*, arXiv:2306.17793 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Matrix
open scoped Matrix

namespace EuclideanGeometry

/-! ### Special Euclidean Group and Homogeneous Representation -/

/-- The three-dimensional special Euclidean group
$\mathrm{SE}(3, R) = \mathrm{SO}(3, R) \ltimes R^3$ over a commutative ring $R$, consisting of a
rotation $\mathbf{R} \in \mathrm{SO}(3, R)$ and a translation $\mathbf{r} \in R^3$. -/
@[ext]
structure SpecialEuclidean (R : Type*) [CommRing R] where
  /-- Rotation component in $\mathrm{SO}(3, R)$. -/
  rot : Matrix.specialOrthogonalGroup (Fin 3) R
  /-- Translation component in $R^3$. -/
  trans : Fin 3 → R

namespace SpecialEuclidean

/-- Block index type `Fin 3 ⊕ Unit` for $4 \times 4$ homogeneous matrices. -/
abbrev HomIdx : Type := Fin 3 ⊕ Unit

/-- Helper embedding a 3-vector as a $3 \times 1$ column matrix indexed by `Unit`. -/
@[expose] def colUnit {R : Type*} (v : Fin 3 → R) : Matrix (Fin 3) Unit R :=
  Matrix.of fun i _ ↦ v i

lemma colUnit_def {R : Type*} (v : Fin 3 → R) :
    colUnit v = Matrix.of (fun i _ ↦ v i) :=
  rfl

@[simp, grind =]
lemma colUnit_apply {R : Type*} (v : Fin 3 → R) (i : Fin 3) (u : Unit) :
    colUnit v i u = v i :=
  rfl

@[simp, grind =]
lemma colUnit_zero {R : Type*} [Zero R] : colUnit (0 : Fin 3 → R) = 0 := by
  ext i u
  rfl

@[simp, grind =]
lemma colUnit_add {R : Type*} [Add R] (u v : Fin 3 → R) :
    colUnit (u + v) = colUnit u + colUnit v := by
  ext i q
  rfl

@[simp, grind =]
lemma colUnit_sub {R : Type*} [Sub R] (u v : Fin 3 → R) :
    colUnit (u - v) = colUnit u - colUnit v := by
  ext i q
  rfl

@[simp, grind =]
lemma colUnit_smul {R : Type*} [SMul R R] (c : R) (v : Fin 3 → R) :
    colUnit (c • v) = c • colUnit v := by
  ext i q
  rfl

section GroupAndAction

variable {R : Type*} [CommRing R]

@[simp, grind =]
lemma mul_colUnit (M : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    M * colUnit v = colUnit (M *ᵥ v) := by
  ext i u
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Underlying $3 \times 3$ rotation matrix of a rigid configuration $C \in \mathrm{SE}(3, R)$. -/
@[expose] def rotMat (C : SpecialEuclidean R) : Matrix (Fin 3) (Fin 3) R :=
  C.rot.val

/-- Definitional unfolding of `SpecialEuclidean.rotMat`. -/
lemma rotMat_def (C : SpecialEuclidean R) : C.rotMat = C.rot.val :=
  rfl

@[simp, grind =]
lemma rotMat_mk (rot : Matrix.specialOrthogonalGroup (Fin 3) R) (trans : Fin 3 → R) :
    (⟨rot, trans⟩ : SpecialEuclidean R).rotMat = rot.val :=
  rfl

/-- Membership of `C.rotMat` in `Matrix.specialOrthogonalGroup (Fin 3) R`. -/
lemma rotMat_mem_specialOrthogonalGroup (C : SpecialEuclidean R) :
    C.rotMat ∈ Matrix.specialOrthogonalGroup (Fin 3) R :=
  C.rot.property

/-- Orthogonality $\mathbf{R}\mathbf{R}^T = \mathbf{I}_3$ of the rotation component. -/
@[simp, grind =]
lemma rotMat_mul_transpose (C : SpecialEuclidean R) :
    C.rotMat * C.rotMatᵀ = 1 := by
  let : StarRing R := starRingOfComm
  exact Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialOrthogonalGroup_iff.mp C.rot.property).1

/-- Orthogonality $\mathbf{R}^T\mathbf{R} = \mathbf{I}_3$ of the rotation component. -/
@[simp, grind =]
lemma transpose_mul_rotMat (C : SpecialEuclidean R) :
    C.rotMatᵀ * C.rotMat = 1 := by
  let : StarRing R := starRingOfComm
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp C.rot.property).1

/-- Unit determinant $\det \mathbf{R} = 1$ of the rotation component. -/
@[simp, grind =]
lemma det_rotMat (C : SpecialEuclidean R) : C.rotMat.det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp C.rot.property).2

/-- Extensionality of `SpecialEuclidean R` via `rotMat` and `trans`. -/
lemma ext_rotMat {C₁ C₂ : SpecialEuclidean R} (hR : C₁.rotMat = C₂.rotMat)
    (hr : C₁.trans = C₂.trans) : C₁ = C₂ := by
  ext1
  · exact Subtype.ext hR
  · exact hr

/-- Rotations in $\mathrm{SE}(3, R)$ preserve the three-dimensional cross product. -/
lemma rotMat_mulVec_cross (C : SpecialEuclidean R) (u w : Fin 3 → R) :
    (C.rotMat *ᵥ u) ⨯₃ (C.rotMat *ᵥ w) = C.rotMat *ᵥ (u ⨯₃ w) :=
  Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup C.rot.property u w

/-- Inverse rotations $\mathbf{R}^T$ preserve the three-dimensional cross product. -/
lemma transpose_rotMat_mulVec_cross (C : SpecialEuclidean R) (u w : Fin 3 → R) :
    (C.rotMatᵀ *ᵥ u) ⨯₃ (C.rotMatᵀ *ᵥ w) = C.rotMatᵀ *ᵥ (u ⨯₃ w) := by
  have hmem : C.rotMatᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) R := by
    let : StarRing R := starRingOfComm
    exact (C.rot⁻¹).property
  exact Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hmem u w

/-- Rotation matrices preserve dot products in $R^3$. -/
lemma dotProduct_rotMat_mulVec (C : SpecialEuclidean R) (u w : Fin 3 → R) :
    (C.rotMat *ᵥ u) ⬝ᵥ (C.rotMat *ᵥ w) = u ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    C.transpose_mul_rotMat, one_mulVec]

/-- Conjugation of a $3 \times 3$ cross-product matrix by $\mathbf{R} \in \mathrm{SO}(3, R)$:
$\mathbf{R}\widetilde{\mathbf{u}}\mathbf{R}^T = \widetilde{\mathbf{R}\mathbf{u}}$. -/
lemma rotMat_conj_crossProductMatrix (C : SpecialEuclidean R) (u : Fin 3 → R) :
    C.rotMat * TauCeti.crossProductMatrix R u * C.rotMatᵀ =
      TauCeti.crossProductMatrix R (C.rotMat *ᵥ u) := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.mulVecLin_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, ← C.rotMat_mulVec_cross, Matrix.mulVec_mulVec,
    C.rotMat_mul_transpose, one_mulVec]

/-- Conjugation of a $3 \times 3$ cross-product matrix by $\mathbf{R}^T$:
$\mathbf{R}^T\widetilde{\mathbf{u}}\mathbf{R} = \widetilde{\mathbf{R}^T\mathbf{u}}$. -/
lemma transpose_rotMat_conj_crossProductMatrix (C : SpecialEuclidean R) (u : Fin 3 → R) :
    C.rotMatᵀ * TauCeti.crossProductMatrix R u * C.rotMat =
      TauCeti.crossProductMatrix R (C.rotMatᵀ *ᵥ u) := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.mulVecLin_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, ← C.transpose_rotMat_mulVec_cross, Matrix.mulVec_mulVec,
    C.transpose_mul_rotMat, one_mulVec]

/-- Identity configuration $I = (\mathbf{I}_3, \mathbf{0}) \in \mathrm{SE}(3, R)$. -/
instance instOne : One (SpecialEuclidean R) where
  one := ⟨1, 0⟩

/-- Semidirect product multiplication
$(\mathbf{R}_1, \mathbf{r}_1)(\mathbf{R}_2, \mathbf{r}_2) =
(\mathbf{R}_1 \mathbf{R}_2, \mathbf{r}_1 + \mathbf{R}_1 \mathbf{r}_2)$. -/
instance instMul : Mul (SpecialEuclidean R) where
  mul C₁ C₂ := ⟨C₁.rot * C₂.rot, C₁.trans + C₁.rotMat *ᵥ C₂.trans⟩

/-- Rigid configuration inversion
$(\mathbf{R}, \mathbf{r})^{-1} = (\mathbf{R}^T, -\mathbf{R}^T \mathbf{r})$. -/
instance instInv : Inv (SpecialEuclidean R) where
  inv C := ⟨C.rot⁻¹, -(C.rotMatᵀ *ᵥ C.trans)⟩

@[simp, grind =] lemma one_rot : (1 : SpecialEuclidean R).rot = 1 := rfl

@[simp, grind =] lemma one_rotMat : (1 : SpecialEuclidean R).rotMat = 1 := rfl

@[simp, grind =] lemma one_trans : (1 : SpecialEuclidean R).trans = 0 := rfl

@[simp, grind =]
lemma mul_rot (C₁ C₂ : SpecialEuclidean R) : (C₁ * C₂).rot = C₁.rot * C₂.rot :=
  rfl

@[simp, grind =]
lemma mul_rotMat (C₁ C₂ : SpecialEuclidean R) : (C₁ * C₂).rotMat = C₁.rotMat * C₂.rotMat :=
  rfl

@[simp, grind =]
lemma mul_trans (C₁ C₂ : SpecialEuclidean R) :
    (C₁ * C₂).trans = C₁.trans + C₁.rotMat *ᵥ C₂.trans :=
  rfl

@[simp, grind =]
lemma inv_rot (C : SpecialEuclidean R) : C⁻¹.rot = C.rot⁻¹ :=
  rfl

@[simp, grind =]
lemma inv_rotMat (C : SpecialEuclidean R) : C⁻¹.rotMat = C.rotMatᵀ := by
  let : StarRing R := starRingOfComm
  rfl

@[simp, grind =]
lemma inv_trans (C : SpecialEuclidean R) : C⁻¹.trans = -(C.rotMatᵀ *ᵥ C.trans) :=
  rfl

/-- Group structure on $\mathrm{SE}(3, R)$. -/
instance instGroup : Group (SpecialEuclidean R) where
  mul_assoc C₁ C₂ C₃ := by
    refine ext_rotMat (Matrix.mul_assoc _ _ _) ?_
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
  one_mul C := by
    refine ext_rotMat (Matrix.one_mul _) ?_
    simp
  mul_one C := by
    refine ext_rotMat (Matrix.mul_one _) ?_
    simp
  inv_mul_cancel C := by
    refine ext_rotMat C.transpose_mul_rotMat ?_
    simp

/-- Pure rotation embedding $\iota_{\mathrm{rot}} : \mathrm{SO}(3, R) \to* \mathrm{SE}(3, R)$,
$\mathbf{R} \mapsto (\mathbf{R}, \mathbf{0})$. -/
@[expose] def ofRot : Matrix.specialOrthogonalGroup (Fin 3) R →* SpecialEuclidean R where
  toFun M := ⟨M, 0⟩
  map_one' := rfl
  map_mul' M₁ M₂ := by
    ext1
    · rfl
    · simp

lemma ofRot_def (M : Matrix.specialOrthogonalGroup (Fin 3) R) : ofRot M = ⟨M, 0⟩ :=
  rfl

@[simp, grind =]
lemma ofRot_rot (M : Matrix.specialOrthogonalGroup (Fin 3) R) : (ofRot M).rot = M :=
  rfl

@[simp, grind =]
lemma ofRot_rotMat (M : Matrix.specialOrthogonalGroup (Fin 3) R) : (ofRot M).rotMat = M.val :=
  rfl

@[simp, grind =]
lemma ofRot_trans (M : Matrix.specialOrthogonalGroup (Fin 3) R) : (ofRot M).trans = 0 :=
  rfl

lemma ofRot_injective : Function.Injective (ofRot (R := R)) := by
  intro M₁ M₂ h
  exact congrArg rot h

/-- Pure translation embedding $\iota_{\mathrm{tr}} : R^3 \to \mathrm{SE}(3, R)$,
$\mathbf{r} \mapsto (\mathbf{I}_3, \mathbf{r})$. -/
@[expose] def ofTrans (r : Fin 3 → R) : SpecialEuclidean R :=
  ⟨1, r⟩

lemma ofTrans_def (r : Fin 3 → R) : ofTrans r = ⟨1, r⟩ :=
  rfl

@[simp, grind =] lemma ofTrans_rot (r : Fin 3 → R) : (ofTrans r).rot = 1 := rfl

@[simp, grind =] lemma ofTrans_rotMat (r : Fin 3 → R) : (ofTrans r).rotMat = 1 := rfl

@[simp, grind =] lemma ofTrans_trans (r : Fin 3 → R) : (ofTrans r).trans = r := rfl

@[simp, grind =] lemma ofTrans_zero : ofTrans (0 : Fin 3 → R) = 1 := rfl

@[simp, grind =]
lemma ofTrans_add (r₁ r₂ : Fin 3 → R) : ofTrans (r₁ + r₂) = ofTrans r₁ * ofTrans r₂ := by
  refine ext_rotMat ?_ ?_ <;> simp

@[simp, grind =]
lemma ofTrans_neg (r : Fin 3 → R) : ofTrans (-r) = (ofTrans r)⁻¹ := by
  refine ext_rotMat ?_ ?_ <;> simp

@[simp, grind =]
lemma ofTrans_sub (r₁ r₂ : Fin 3 → R) : ofTrans (r₁ - r₂) = ofTrans r₁ * (ofTrans r₂)⁻¹ := by
  rw [sub_eq_add_neg, ofTrans_add, ofTrans_neg]

lemma ofTrans_injective : Function.Injective (ofTrans (R := R)) := by
  intro r₁ r₂ h
  exact congrArg trans h

/-- Every configuration $C = (\mathbf{R}, \mathbf{r}) \in \mathrm{SE}(3, R)$ factors as
$\iota_{\mathrm{tr}}(\mathbf{r})\iota_{\mathrm{rot}}(\mathbf{R})$. -/
lemma ofTrans_mul_ofRot (C : SpecialEuclidean R) :
    ofTrans C.trans * ofRot C.rot = C := by
  refine ext_rotMat ?_ ?_
  · simp [rotMat_def]
  · simp

/-- Semidirect conjugation law
$\iota_{\mathrm{rot}}(\mathbf{R})\iota_{\mathrm{tr}}(\mathbf{r})
\iota_{\mathrm{rot}}(\mathbf{R})^{-1} = \iota_{\mathrm{tr}}(\mathbf{R}\mathbf{r})$. -/
lemma ofRot_mul_ofTrans_mul_inv (M : Matrix.specialOrthogonalGroup (Fin 3) R) (r : Fin 3 → R) :
    ofRot M * ofTrans r * (ofRot M)⁻¹ = ofTrans (M.val *ᵥ r) := by
  refine ext_rotMat ?_ ?_
  · simpa [mul_rotMat, ofRot_rotMat, ofTrans_rotMat, inv_rotMat] using
      (ofRot M).rotMat_mul_transpose
  · simp

/-- Homogeneous $4 \times 4$ matrix $\Phi_{\mathrm{hom}}(\mathbf{R}, \mathbf{r}) =
\begin{psmallmatrix} \mathbf{R} & \mathbf{r} \\ \mathbf{0}^T & 1 \end{psmallmatrix}$. -/
@[expose] def toHomMatrix (C : SpecialEuclidean R) : Matrix HomIdx HomIdx R :=
  Matrix.fromBlocks C.rotMat (colUnit C.trans) 0 1

lemma toHomMatrix_def (C : SpecialEuclidean R) :
    C.toHomMatrix = Matrix.fromBlocks C.rotMat (colUnit C.trans) 0 1 :=
  rfl

@[simp, grind =]
lemma toHomMatrix_one : (1 : SpecialEuclidean R).toHomMatrix = 1 := by
  rw [toHomMatrix_def, one_rotMat, one_trans, colUnit_zero, Matrix.fromBlocks_one]

@[simp, grind =]
lemma toHomMatrix_mul (C₁ C₂ : SpecialEuclidean R) :
    (C₁ * C₂).toHomMatrix = C₁.toHomMatrix * C₂.toHomMatrix := by
  simp [toHomMatrix_def, Matrix.fromBlocks_multiply, add_comm]

/-- Bundled multiplicative homomorphism $\Phi_{\mathrm{hom}} : \mathrm{SE}(3, R) \to* M_4(R)$. -/
@[expose] def homMatrixHom : SpecialEuclidean R →* Matrix HomIdx HomIdx R where
  toFun := toHomMatrix
  map_one' := toHomMatrix_one
  map_mul' := toHomMatrix_mul

lemma homMatrixHom_def : (homMatrixHom (R := R) : SpecialEuclidean R → _) = toHomMatrix :=
  rfl

@[simp, grind =]
lemma homMatrixHom_apply (C : SpecialEuclidean R) : homMatrixHom C = C.toHomMatrix :=
  rfl

@[simp, grind =]
lemma toHomMatrix_inv_mul (C : SpecialEuclidean R) :
    C⁻¹.toHomMatrix * C.toHomMatrix = 1 := by
  rw [← toHomMatrix_mul, inv_mul_cancel, toHomMatrix_one]

@[simp, grind =]
lemma toHomMatrix_mul_inv (C : SpecialEuclidean R) :
    C.toHomMatrix * C⁻¹.toHomMatrix = 1 := by
  rw [← toHomMatrix_mul, mul_inv_cancel, toHomMatrix_one]

/-- The $4 \times 4$ homogeneous matrix representation $\Phi_{\mathrm{hom}}$ is injective. -/
lemma toHomMatrix_injective : Function.Injective (toHomMatrix (R := R)) := by
  intro C₁ C₂ h
  refine ext_rotMat ?_ ?_
  · ext i j
    simpa [toHomMatrix_def] using congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
  · ext i
    simpa [toHomMatrix_def] using congr_fun (congr_fun h (Sum.inl i)) (Sum.inr ())

/-- Every homogeneous matrix in the image of $\mathrm{SE}(3, R)$ has determinant $1$. -/
@[simp, grind =]
lemma det_toHomMatrix (C : SpecialEuclidean R) : C.toHomMatrix.det = 1 := by
  rw [toHomMatrix_def, Matrix.det_fromBlocks_zero₂₁, C.det_rotMat, Matrix.det_one, mul_one]

/-- Rigid affine action $C \cdot \mathbf{p} = \mathbf{R}\mathbf{p} + \mathbf{r}$ on $R^3$. -/
@[expose] def actPt (C : SpecialEuclidean R) (p : Fin 3 → R) : Fin 3 → R :=
  C.rotMat *ᵥ p + C.trans

lemma actPt_def (C : SpecialEuclidean R) (p : Fin 3 → R) :
    C.actPt p = C.rotMat *ᵥ p + C.trans :=
  rfl

/-- Left `MulAction` of $\mathrm{SE}(3, R)$ on $R^3$ by rigid motions. -/
instance instMulActionPt : MulAction (SpecialEuclidean R) (Fin 3 → R) where
  smul := actPt
  one_smul p := by
    change (1 : SpecialEuclidean R).rotMat *ᵥ p + (1 : SpecialEuclidean R).trans = p
    simp
  mul_smul C₁ C₂ p := by
    change (C₁ * C₂).rotMat *ᵥ p + (C₁ * C₂).trans =
      C₁.rotMat *ᵥ (C₂.rotMat *ᵥ p + C₂.trans) + C₁.trans
    simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_left_comm, add_comm]

@[grind =]
lemma smul_pt_def (C : SpecialEuclidean R) (p : Fin 3 → R) :
    C • p = C.rotMat *ᵥ p + C.trans :=
  rfl

/-- Homogeneous point embedding $\mathbf{p} \mapsto (\mathbf{p}^T, 1)^T \in R^4$. -/
@[expose] def homPt (p : Fin 3 → R) : HomIdx → R :=
  Sum.elim p (fun _ ↦ 1)

lemma homPt_def (p : Fin 3 → R) : homPt p = Sum.elim p (fun _ ↦ 1) :=
  rfl

/-- Homogeneous matrix multiplication intertwines the affine action on $R^3$. -/
@[simp, grind =]
lemma toHomMatrix_mulVec_homPt (C : SpecialEuclidean R) (p : Fin 3 → R) :
    C.toHomMatrix *ᵥ homPt p = homPt (C • p) := by
  ext idx
  cases idx with
  | inl i =>
    simp [toHomMatrix_def, homPt_def, smul_pt_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]
  | inr u =>
    cases u
    simp [toHomMatrix_def, homPt_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Differences of transformed points transform linearly by $\mathbf{R}$. -/
lemma smul_sub_smul (C : SpecialEuclidean R) (p q : Fin 3 → R) :
    C • p - C • q = C.rotMat *ᵥ (p - q) := by
  rw [smul_pt_def, smul_pt_def, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]

/-- Rigid motions preserve the standard dot product of point differences. -/
lemma dotProduct_smul_sub (C : SpecialEuclidean R) (p q u w : Fin 3 → R) :
    (C • p - C • q) ⬝ᵥ (C • u - C • w) = (p - q) ⬝ᵥ (u - w) := by
  rw [smul_sub_smul, smul_sub_smul, C.dotProduct_rotMat_mulVec]

/-- Rigid motions transform the cross product of point differences equivariantly by $\mathbf{R}$. -/
lemma cross_smul_sub (C : SpecialEuclidean R) (p q u w : Fin 3 → R) :
    (C • p - C • q) ⨯₃ (C • u - C • w) = C.rotMat *ᵥ ((p - q) ⨯₃ (u - w)) := by
  rw [smul_sub_smul, smul_sub_smul, C.rotMat_mulVec_cross]

end GroupAndAction

end SpecialEuclidean

/-! ### Six-Dimensional Screws, Hat Map, Adjoint & Coadjoint Actions, and Klein Form -/

/-- Six-dimensional screw $\mathbf{X} = (\boldsymbol{\omega}, \mathbf{v})$ over $R$, representing a
motion twist in $\mathfrak{se}(3, R)$ or a co-screw (wrench / spatial momentum) in
$\mathfrak{se}(3, R)^*$. -/
@[ext]
structure Screw (R : Type*) where
  /-- Three-dimensional angular component ($\boldsymbol{\omega}$ for twists, torque $\mathbf{t}$ for
  wrenches). -/
  ang : Fin 3 → R
  /-- Three-dimensional linear component ($\mathbf{v}$ for twists, force $\mathbf{f}$ for
  wrenches). -/
  lin : Fin 3 → R

namespace Screw

/-- Block index type `Fin 3 ⊕ Fin 3` for 6-vectors and $6 \times 6$ spatial matrices. -/
abbrev ScrewIdx : Type := Fin 3 ⊕ Fin 3

section BareType

variable {R : Type*}

/-- Underlying 6-vector `Sum.elim X.ang X.lin : ScrewIdx → R` of a screw `X`. -/
@[expose] def toVec (X : Screw R) : ScrewIdx → R :=
  Sum.elim X.ang X.lin

/-- Screw reconstructed from a 6-vector `x : ScrewIdx → R`. -/
@[expose] def ofVec (x : ScrewIdx → R) : Screw R :=
  ⟨x ∘ Sum.inl, x ∘ Sum.inr⟩

lemma toVec_def (X : Screw R) : X.toVec = Sum.elim X.ang X.lin :=
  rfl

lemma ofVec_def (x : ScrewIdx → R) : ofVec x = ⟨x ∘ Sum.inl, x ∘ Sum.inr⟩ :=
  rfl

@[simp, grind =]
lemma toVec_inl (X : Screw R) (i : Fin 3) : X.toVec (Sum.inl i) = X.ang i :=
  rfl

@[simp, grind =]
lemma toVec_inr (X : Screw R) (i : Fin 3) : X.toVec (Sum.inr i) = X.lin i :=
  rfl

@[simp, grind =]
lemma ofVec_ang (x : ScrewIdx → R) : (ofVec x).ang = x ∘ Sum.inl :=
  rfl

@[simp, grind =]
lemma ofVec_lin (x : ScrewIdx → R) : (ofVec x).lin = x ∘ Sum.inr :=
  rfl

@[simp, grind =]
lemma ofVec_toVec (X : Screw R) : ofVec X.toVec = X :=
  rfl

@[simp, grind =]
lemma toVec_ofVec (x : ScrewIdx → R) : (ofVec x).toVec = x := by
  ext idx
  cases idx <;> rfl

lemma toVec_injective : Function.Injective (toVec (R := R)) := by
  intro X Y h
  calc
    X = ofVec X.toVec := rfl
    _ = ofVec Y.toVec := by rw [h]
    _ = Y := rfl

end BareType

section AddCommGroup

variable {R : Type*} [AddCommGroup R]

instance instZero : Zero (Screw R) where
  zero := ⟨0, 0⟩

instance instAdd : Add (Screw R) where
  add X Y := ⟨X.ang + Y.ang, X.lin + Y.lin⟩

instance instNeg : Neg (Screw R) where
  neg X := ⟨-X.ang, -X.lin⟩

instance instSub : Sub (Screw R) where
  sub X Y := ⟨X.ang - Y.ang, X.lin - Y.lin⟩

instance instSMulNat : SMul ℕ (Screw R) where
  smul n X := ⟨n • X.ang, n • X.lin⟩

instance instSMulInt : SMul ℤ (Screw R) where
  smul n X := ⟨n • X.ang, n • X.lin⟩

@[simp, grind =] lemma zero_ang : (0 : Screw R).ang = 0 := rfl

@[simp, grind =] lemma zero_lin : (0 : Screw R).lin = 0 := rfl

@[simp, grind =] lemma add_ang (X Y : Screw R) : (X + Y).ang = X.ang + Y.ang := rfl

@[simp, grind =] lemma add_lin (X Y : Screw R) : (X + Y).lin = X.lin + Y.lin := rfl

@[simp, grind =] lemma neg_ang (X : Screw R) : (-X).ang = -X.ang := rfl

@[simp, grind =] lemma neg_lin (X : Screw R) : (-X).lin = -X.lin := rfl

@[simp, grind =] lemma sub_ang (X Y : Screw R) : (X - Y).ang = X.ang - Y.ang := rfl

@[simp, grind =] lemma sub_lin (X Y : Screw R) : (X - Y).lin = X.lin - Y.lin := rfl

@[simp, grind =] lemma nsmul_ang (n : ℕ) (X : Screw R) : (n • X).ang = n • X.ang := rfl

@[simp, grind =] lemma nsmul_lin (n : ℕ) (X : Screw R) : (n • X).lin = n • X.lin := rfl

@[simp, grind =] lemma zsmul_ang (n : ℤ) (X : Screw R) : (n • X).ang = n • X.ang := rfl

@[simp, grind =] lemma zsmul_lin (n : ℤ) (X : Screw R) : (n • X).lin = n • X.lin := rfl

instance instAddCommGroup : AddCommGroup (Screw R) where
  add_assoc X Y Z := by ext <;> simp [add_assoc]
  zero_add X := by ext <;> simp
  add_zero X := by ext <;> simp
  neg_add_cancel X := by ext <;> simp
  add_comm X Y := by ext <;> simp [add_comm]
  sub_eq_add_neg X Y := by ext <;> simp [sub_eq_add_neg]
  nsmul n X := n • X
  nsmul_zero X := by ext <;> simp
  nsmul_succ n X := by ext <;> simp [add_nsmul]
  zsmul n X := n • X
  zsmul_zero' X := by ext <;> simp
  zsmul_succ' n X := by ext <;> simp [Nat.cast_add, add_zsmul]
  zsmul_neg' n X := by
    ext i
    · exact SubNegMonoid.zsmul_neg' n (X.ang i)
    · exact SubNegMonoid.zsmul_neg' n (X.lin i)

@[simp, grind =]
lemma toVec_zero : (0 : Screw R).toVec = 0 := by
  ext idx
  cases idx <;> rfl

@[simp, grind =]
lemma toVec_add (X Y : Screw R) : (X + Y).toVec = X.toVec + Y.toVec := by
  ext idx
  cases idx <;> rfl

@[simp, grind =]
lemma toVec_neg (X : Screw R) : (-X).toVec = -X.toVec := by
  ext idx
  cases idx <;> rfl

@[simp, grind =]
lemma toVec_sub (X Y : Screw R) : (X - Y).toVec = X.toVec - Y.toVec := by
  ext idx
  cases idx <;> rfl

@[simp, grind =]
lemma sum_ang {ι : Type*} (s : Finset ι) (f : ι → Screw R) :
    (∑ i ∈ s, f i).ang = ∑ i ∈ s, (f i).ang := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
lemma sum_lin {ι : Type*} (s : Finset ι) (f : ι → Screw R) :
    (∑ i ∈ s, f i).lin = ∑ i ∈ s, (f i).lin := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =]
lemma toVec_sum {ι : Type*} (s : Finset ι) (f : ι → Screw R) :
    (∑ i ∈ s, f i).toVec = ∑ i ∈ s, (f i).toVec := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end AddCommGroup

section CommRing

variable {R : Type*} [CommRing R]

instance instSMul : SMul R (Screw R) where
  smul c X := ⟨c • X.ang, c • X.lin⟩

@[simp, grind =] lemma smul_ang (c : R) (X : Screw R) : (c • X).ang = c • X.ang := rfl

@[simp, grind =] lemma smul_lin (c : R) (X : Screw R) : (c • X).lin = c • X.lin := rfl

instance instModule : Module R (Screw R) where
  one_smul X := by ext <;> simp
  mul_smul a b X := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a X Y := by ext <;> simp [mul_add]
  add_smul a b X := by ext <;> simp [add_mul]
  zero_smul X := by ext <;> simp

@[simp, grind =]
lemma toVec_smul (c : R) (X : Screw R) : (c • X).toVec = c • X.toVec := by
  ext idx
  cases idx <;> rfl

variable (R) in
/-- Canonical $R$-linear equivalence between `Screw R` and `ScrewIdx → R`. -/
@[expose] def toVecLinearEquiv : Screw R ≃ₗ[R] (ScrewIdx → R) where
  toFun := toVec
  map_add' := toVec_add
  map_smul' := toVec_smul
  invFun := ofVec
  left_inv := ofVec_toVec
  right_inv := toVec_ofVec

@[simp, grind =]
lemma toVecLinearEquiv_apply (X : Screw R) : toVecLinearEquiv R X = X.toVec :=
  rfl

@[simp, grind =]
lemma toVecLinearEquiv_symm_apply (x : ScrewIdx → R) :
    (toVecLinearEquiv R).symm x = ofVec x :=
  rfl

variable (R) in
/-- Pure angular screw inclusion $\boldsymbol{\omega} \mapsto (\boldsymbol{\omega}, \mathbf{0})$. -/
@[expose] def ofAng : (Fin 3 → R) →ₗ[R] Screw R where
  toFun ω := ⟨ω, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

variable (R) in
/-- Pure linear screw inclusion $\mathbf{v} \mapsto (\mathbf{0}, \mathbf{v})$. -/
@[expose] def ofLin : (Fin 3 → R) →ₗ[R] Screw R where
  toFun v := ⟨0, v⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] lemma ofAng_ang (ω : Fin 3 → R) : (ofAng R ω).ang = ω := rfl

@[simp, grind =] lemma ofAng_lin (ω : Fin 3 → R) : (ofAng R ω).lin = 0 := rfl

@[simp, grind =] lemma ofLin_ang (v : Fin 3 → R) : (ofLin R v).ang = 0 := rfl

@[simp, grind =] lemma ofLin_lin (v : Fin 3 → R) : (ofLin R v).lin = v := rfl

/-- Decomposition $\mathbf{X} = \overset{\omega}{\mathbf{X}} + \overset{v}{\mathbf{X}}$ into pure
angular and pure linear screws. -/
lemma ofAng_add_ofLin (X : Screw R) : ofAng R X.ang + ofLin R X.lin = X := by
  ext <;> simp

variable (R) in
/-- The $4 \times 4$ homogeneous hat map
$\widehat{\mathbf{X}} = \begin{psmallmatrix} \widetilde{\boldsymbol{\omega}} & \mathbf{v} \\
\mathbf{0}^T & 0 \end{psmallmatrix}$. -/
@[expose]
def hatMatrix : Screw R →ₗ[R] Matrix SpecialEuclidean.HomIdx SpecialEuclidean.HomIdx R where
  toFun X :=
    Matrix.fromBlocks (TauCeti.crossProductMatrix R X.ang)
      (SpecialEuclidean.colUnit X.lin) 0 0
  map_add' X Y := by
    ext idx₁ idx₂
    cases idx₁ <;> cases idx₂ <;> simp [Matrix.fromBlocks]
  map_smul' c X := by
    ext idx₁ idx₂
    cases idx₁ <;> cases idx₂ <;> simp [Matrix.fromBlocks]

lemma hatMatrix_apply_def (X : Screw R) :
    hatMatrix R X =
      Matrix.fromBlocks (TauCeti.crossProductMatrix R X.ang)
        (SpecialEuclidean.colUnit X.lin) 0 0 :=
  rfl

/-- The $4 \times 4$ homogeneous hat map is injective over any commutative ring $R$. -/
lemma hatMatrix_injective : Function.Injective (hatMatrix R) := by
  intro X Y h
  ext i
  · fin_cases i
    · have h21 := congr_fun (congr_fun h (Sum.inl 2)) (Sum.inl 1)
      simpa [hatMatrix_apply_def, TauCeti.crossProductMatrix_apply] using h21
    · have h02 := congr_fun (congr_fun h (Sum.inl 0)) (Sum.inl 2)
      simpa [hatMatrix_apply_def, TauCeti.crossProductMatrix_apply] using h02
    · have h10 := congr_fun (congr_fun h (Sum.inl 1)) (Sum.inl 0)
      simpa [hatMatrix_apply_def, TauCeti.crossProductMatrix_apply] using h10
  · have hi := congr_fun (congr_fun h (Sum.inl i)) (Sum.inr ())
    simpa [hatMatrix_apply_def] using hi

/-- Canonical wrench-twist virtual power pairing
$\langle \mathbf{W}, \mathbf{V} \rangle =
\mathbf{t} \cdot \boldsymbol{\omega} + \mathbf{f} \cdot \mathbf{v}$. -/
@[expose] def pairing (W V : Screw R) : R :=
  W.ang ⬝ᵥ V.ang + W.lin ⬝ᵥ V.lin

lemma pairing_def (W V : Screw R) : pairing W V = W.ang ⬝ᵥ V.ang + W.lin ⬝ᵥ V.lin :=
  rfl

/-- The wrench-twist pairing equals the 6-vector dot product `W.toVec ⬝ᵥ V.toVec`. -/
lemma pairing_eq_dotProduct_toVec (W V : Screw R) :
    pairing W V = W.toVec ⬝ᵥ V.toVec := by
  simp [pairing_def, toVec_def, dotProduct, Fintype.sum_sum_type]

lemma pairing_comm (W V : Screw R) : pairing W V = pairing V W := by
  rw [pairing_eq_dotProduct_toVec, pairing_eq_dotProduct_toVec, dotProduct_comm]

@[simp, grind =] lemma pairing_zero_left (V : Screw R) : pairing 0 V = 0 := by simp [pairing_def]

@[simp, grind =] lemma pairing_zero_right (W : Screw R) : pairing W 0 = 0 := by simp [pairing_def]

lemma pairing_add_left (W₁ W₂ V : Screw R) :
    pairing (W₁ + W₂) V = pairing W₁ V + pairing W₂ V := by
  simp [pairing_eq_dotProduct_toVec, add_dotProduct]

lemma pairing_add_right (W V₁ V₂ : Screw R) :
    pairing W (V₁ + V₂) = pairing W V₁ + pairing W V₂ := by
  simp [pairing_eq_dotProduct_toVec, dotProduct_add]

lemma pairing_smul_left (c : R) (W V : Screw R) : pairing (c • W) V = c * pairing W V := by
  simp [pairing_eq_dotProduct_toVec, smul_dotProduct]

lemma pairing_smul_right (c : R) (W V : Screw R) : pairing W (c • V) = c * pairing W V := by
  simp [pairing_eq_dotProduct_toVec, dotProduct_smul]

/-- Klein's symmetric reciprocal product
$\mathbf{X}_1 \odot \mathbf{X}_2 = \boldsymbol{\omega}_1 \cdot \mathbf{v}_2 +
\mathbf{v}_1 \cdot \boldsymbol{\omega}_2$. -/
@[expose] def reciprocal (X Y : Screw R) : R :=
  X.ang ⬝ᵥ Y.lin + X.lin ⬝ᵥ Y.ang

lemma reciprocal_def (X Y : Screw R) :
    reciprocal X Y = X.ang ⬝ᵥ Y.lin + X.lin ⬝ᵥ Y.ang :=
  rfl

/-- Two screws are reciprocal if their Klein reciprocal product vanishes. -/
@[expose] def IsReciprocal (X Y : Screw R) : Prop :=
  reciprocal X Y = 0

lemma isReciprocal_def (X Y : Screw R) : IsReciprocal X Y ↔ reciprocal X Y = 0 :=
  Iff.rfl

lemma reciprocal_comm (X Y : Screw R) : reciprocal X Y = reciprocal Y X := by
  simp [reciprocal_def, dotProduct_comm, add_comm]

lemma isReciprocal_comm {X Y : Screw R} : IsReciprocal X Y ↔ IsReciprocal Y X := by
  rw [isReciprocal_def, isReciprocal_def, reciprocal_comm]

@[simp, grind =] lemma reciprocal_zero_left (Y : Screw R) : reciprocal 0 Y = 0 := by
  simp [reciprocal_def]

@[simp, grind =] lemma reciprocal_zero_right (X : Screw R) : reciprocal X 0 = 0 := by
  simp [reciprocal_def]

lemma reciprocal_add_left (X₁ X₂ Y : Screw R) :
    reciprocal (X₁ + X₂) Y = reciprocal X₁ Y + reciprocal X₂ Y := by
  simp [reciprocal_def, add_dotProduct]
  ring

lemma reciprocal_add_right (X Y₁ Y₂ : Screw R) :
    reciprocal X (Y₁ + Y₂) = reciprocal X Y₁ + reciprocal X Y₂ := by
  simp [reciprocal_def, dotProduct_add]
  ring

lemma reciprocal_smul_left (c : R) (X Y : Screw R) :
    reciprocal (c • X) Y = c * reciprocal X Y := by
  simp [reciprocal_def, smul_dotProduct, mul_add]

lemma reciprocal_smul_right (c : R) (X Y : Screw R) :
    reciprocal X (c • Y) = c * reciprocal X Y := by
  simp [reciprocal_def, dotProduct_smul, mul_add]

end CommRing

end Screw

namespace SpecialEuclidean

section AdjointAndCoadjoint

variable {R : Type*} [CommRing R]

/-- The $6 \times 6$ adjoint screw transformation matrix
$\mathbf{Ad}_C = \begin{psmallmatrix} \mathbf{R} & \mathbf{0} \\
\widetilde{\mathbf{r}}\mathbf{R} & \mathbf{R} \end{psmallmatrix}$. -/
@[expose] def AdMatrix (C : SpecialEuclidean R) : Matrix Screw.ScrewIdx Screw.ScrewIdx R :=
  Matrix.fromBlocks C.rotMat 0 (TauCeti.crossProductMatrix R C.trans * C.rotMat) C.rotMat

lemma AdMatrix_def (C : SpecialEuclidean R) :
    C.AdMatrix =
      Matrix.fromBlocks C.rotMat 0 (TauCeti.crossProductMatrix R C.trans * C.rotMat) C.rotMat :=
  rfl

@[simp, grind =]
lemma AdMatrix_one : (1 : SpecialEuclidean R).AdMatrix = 1 := by
  simp [AdMatrix_def, Matrix.fromBlocks_one]

/-- Pure-rotation adjoint matrix $\mathbf{Ad}_{\iota_{\mathrm{rot}}(\mathbf{R})} =
\mathrm{diag}(\mathbf{R}, \mathbf{R})$. -/
lemma AdMatrix_ofRot (M : Matrix.specialOrthogonalGroup (Fin 3) R) :
    (ofRot M).AdMatrix = Matrix.fromBlocks M.val 0 0 M.val := by
  simp [AdMatrix_def]

/-- Pure-translation adjoint matrix $\mathbf{Ad}_{\iota_{\mathrm{tr}}(\mathbf{r})} =
\begin{psmallmatrix} \mathbf{I}_3 & \mathbf{0} \\ \widetilde{\mathbf{r}} & \mathbf{I}_3
\end{psmallmatrix}$. -/
lemma AdMatrix_ofTrans (r : Fin 3 → R) :
    (ofTrans r).AdMatrix = Matrix.fromBlocks 1 0 (TauCeti.crossProductMatrix R r) 1 := by
  simp [AdMatrix_def]

/-- Multiplicativity $\mathbf{Ad}_{C_1 C_2} = \mathbf{Ad}_{C_1}\mathbf{Ad}_{C_2}$. -/
@[simp, grind =]
lemma AdMatrix_mul (C₁ C₂ : SpecialEuclidean R) :
    (C₁ * C₂).AdMatrix = C₁.AdMatrix * C₂.AdMatrix := by
  simp only [AdMatrix_def, Matrix.fromBlocks_multiply, mul_rotMat, mul_trans, map_add]
  congr 1
  · simp
  · simp
  · calc
      (TauCeti.crossProductMatrix R C₁.trans +
          TauCeti.crossProductMatrix R (C₁.rotMat *ᵥ C₂.trans)) *
          (C₁.rotMat * C₂.rotMat)
        = TauCeti.crossProductMatrix R C₁.trans * (C₁.rotMat * C₂.rotMat) +
          (C₁.rotMat * TauCeti.crossProductMatrix R C₂.trans * C₁.rotMatᵀ) *
            (C₁.rotMat * C₂.rotMat) := by
          rw [← C₁.rotMat_conj_crossProductMatrix, add_mul]
      _ = TauCeti.crossProductMatrix R C₁.trans * C₁.rotMat * C₂.rotMat +
          C₁.rotMat * (TauCeti.crossProductMatrix R C₂.trans * C₂.rotMat) := by
          rw [← Matrix.mul_assoc (TauCeti.crossProductMatrix R C₁.trans)]
          congr 1
          calc
            (C₁.rotMat * TauCeti.crossProductMatrix R C₂.trans * C₁.rotMatᵀ) *
                (C₁.rotMat * C₂.rotMat)
              = C₁.rotMat * TauCeti.crossProductMatrix R C₂.trans *
                  (C₁.rotMatᵀ * C₁.rotMat) * C₂.rotMat := by
                simp only [Matrix.mul_assoc]
            _ = C₁.rotMat * (TauCeti.crossProductMatrix R C₂.trans * C₂.rotMat) := by
                rw [C₁.transpose_mul_rotMat, Matrix.mul_one, Matrix.mul_assoc]
  · simp

/-- Translational-rotational factorization
$\mathbf{Ad}_C =
\mathbf{Ad}_{\iota_{\mathrm{tr}}(\mathbf{r})}\mathbf{Ad}_{\iota_{\mathrm{rot}}(\mathbf{R})}$. -/
lemma AdMatrix_eq_ofTrans_mul_ofRot (C : SpecialEuclidean R) :
    C.AdMatrix = (ofTrans C.trans).AdMatrix * (ofRot C.rot).AdMatrix := by
  rw [← AdMatrix_mul, ofTrans_mul_ofRot]

/-- Explicit block form of the inverse adjoint matrix
$\mathbf{Ad}_{C^{-1}} = \begin{psmallmatrix} \mathbf{R}^T & \mathbf{0} \\
-\mathbf{R}^T\widetilde{\mathbf{r}} & \mathbf{R}^T \end{psmallmatrix}$. -/
lemma AdMatrix_inv (C : SpecialEuclidean R) :
    C⁻¹.AdMatrix =
      Matrix.fromBlocks C.rotMatᵀ 0 (-(C.rotMatᵀ * TauCeti.crossProductMatrix R C.trans))
        C.rotMatᵀ := by
  rw [AdMatrix_def, inv_rotMat, inv_trans, map_neg, Matrix.neg_mul]
  congr 2
  calc
    TauCeti.crossProductMatrix R (C.rotMatᵀ *ᵥ C.trans) * C.rotMatᵀ
      = (C.rotMatᵀ * TauCeti.crossProductMatrix R C.trans * C.rotMat) * C.rotMatᵀ := by
        rw [C.transpose_rotMat_conj_crossProductMatrix]
    _ = C.rotMatᵀ * TauCeti.crossProductMatrix R C.trans * (C.rotMat * C.rotMatᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = C.rotMatᵀ * TauCeti.crossProductMatrix R C.trans := by
        rw [C.rotMat_mul_transpose, Matrix.mul_one]

@[simp, grind =]
lemma AdMatrix_inv_mul (C : SpecialEuclidean R) : C⁻¹.AdMatrix * C.AdMatrix = 1 := by
  rw [← AdMatrix_mul, inv_mul_cancel, AdMatrix_one]

@[simp, grind =]
lemma AdMatrix_mul_inv (C : SpecialEuclidean R) : C.AdMatrix * C⁻¹.AdMatrix = 1 := by
  rw [← AdMatrix_mul, mul_inv_cancel, AdMatrix_one]

/-- Adjoint action $\mathrm{Ad}_C : \mathfrak{se}(3, R) \simeq_R \mathfrak{se}(3, R)$ on screws. -/
@[expose] def adjoint (C : SpecialEuclidean R) : Screw R ≃ₗ[R] Screw R where
  toFun X := ⟨C.rotMat *ᵥ X.ang, C.trans ⨯₃ (C.rotMat *ᵥ X.ang) + C.rotMat *ᵥ X.lin⟩
  map_add' X Y := by
    ext i
    · simp [Matrix.mulVec_add]
    · simp only [Screw.add_ang, Screw.add_lin, Matrix.mulVec_add, map_add, Pi.add_apply]
      ring
  map_smul' c X := by
    ext i
    · simp [Matrix.mulVec_smul]
    · simp only [Screw.smul_ang, Screw.smul_lin, RingHom.id_apply, Matrix.mulVec_smul, map_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  invFun X :=
    ⟨C⁻¹.rotMat *ᵥ X.ang, C⁻¹.trans ⨯₃ (C⁻¹.rotMat *ᵥ X.ang) + C⁻¹.rotMat *ᵥ X.lin⟩
  left_inv X := by
    apply Screw.toVec_injective
    have hVec : ∀ (D : SpecialEuclidean R) (Y : Screw R),
        (⟨D.rotMat *ᵥ Y.ang,
          D.trans ⨯₃ (D.rotMat *ᵥ Y.ang) + D.rotMat *ᵥ Y.lin⟩ : Screw R).toVec =
          D.AdMatrix *ᵥ Y.toVec := by
      intro D Y
      ext idx
      cases idx with
      | inl i =>
        simp [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      | inr i =>
        have hcross : (TauCeti.crossProductMatrix R D.trans * D.rotMat) *ᵥ Y.ang =
            D.trans ⨯₃ (D.rotMat *ᵥ Y.ang) := by
          rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
        simpa [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] using congr_fun (congrArg (· + D.rotMat *ᵥ Y.lin) hcross).symm i
    rw [hVec, hVec, Matrix.mulVec_mulVec, AdMatrix_inv_mul, one_mulVec]
  right_inv X := by
    apply Screw.toVec_injective
    have hVec : ∀ (D : SpecialEuclidean R) (Y : Screw R),
        (⟨D.rotMat *ᵥ Y.ang,
          D.trans ⨯₃ (D.rotMat *ᵥ Y.ang) + D.rotMat *ᵥ Y.lin⟩ : Screw R).toVec =
          D.AdMatrix *ᵥ Y.toVec := by
      intro D Y
      ext idx
      cases idx with
      | inl i =>
        simp [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      | inr i =>
        have hcross : (TauCeti.crossProductMatrix R D.trans * D.rotMat) *ᵥ Y.ang =
            D.trans ⨯₃ (D.rotMat *ᵥ Y.ang) := by
          rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
        simpa [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type] using congr_fun (congrArg (· + D.rotMat *ᵥ Y.lin) hcross).symm i
    rw [hVec, hVec, Matrix.mulVec_mulVec, AdMatrix_mul_inv, one_mulVec]

@[simp, grind =]
lemma adjoint_ang (C : SpecialEuclidean R) (X : Screw R) :
    (C.adjoint X).ang = C.rotMat *ᵥ X.ang :=
  rfl

@[simp, grind =]
lemma adjoint_lin (C : SpecialEuclidean R) (X : Screw R) :
    (C.adjoint X).lin = C.trans ⨯₃ (C.rotMat *ᵥ X.ang) + C.rotMat *ᵥ X.lin :=
  rfl

@[simp, grind =]
lemma adjoint_symm (C : SpecialEuclidean R) : C.adjoint.symm = C⁻¹.adjoint := by
  ext X i <;> rfl

/-- In 6-vector coordinates, `C.adjoint` acts as matrix multiplication by `C.AdMatrix`. -/
@[simp, grind =]
lemma toVec_adjoint (C : SpecialEuclidean R) (X : Screw R) :
    (C.adjoint X).toVec = C.AdMatrix *ᵥ X.toVec := by
  ext idx
  cases idx with
  | inl i =>
    simp [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr i =>
    have hcross : (TauCeti.crossProductMatrix R C.trans * C.rotMat) *ᵥ X.ang =
        C.trans ⨯₃ (C.rotMat *ᵥ X.ang) := by
      rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
    simpa [AdMatrix_def, Screw.toVec_def, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type] using congr_fun (congrArg (· + C.rotMat *ᵥ X.lin) hcross).symm i

@[simp, grind =]
lemma adjoint_one (X : Screw R) : (1 : SpecialEuclidean R).adjoint X = X := by
  apply Screw.toVec_injective
  simp

@[simp, grind =]
lemma adjoint_mul (C₁ C₂ : SpecialEuclidean R) (X : Screw R) :
    (C₁ * C₂).adjoint X = C₁.adjoint (C₂.adjoint X) := by
  apply Screw.toVec_injective
  simp [Matrix.mulVec_mulVec]

@[simp, grind =]
lemma adjoint_inv_adjoint (C : SpecialEuclidean R) (X : Screw R) :
    C⁻¹.adjoint (C.adjoint X) = X := by
  rw [← adjoint_mul, inv_mul_cancel, adjoint_one]

@[simp, grind =]
lemma adjoint_adjoint_inv (C : SpecialEuclidean R) (X : Screw R) :
    C.adjoint (C⁻¹.adjoint X) = X := by
  rw [← adjoint_mul, mul_inv_cancel, adjoint_one]

/-- Homogeneous $4 \times 4$ conjugation intertwines $\Phi_{\mathrm{hom}}$ and $\mathrm{Ad}$:
$\Phi_{\mathrm{hom}}(C)\widehat{\mathbf{X}}\Phi_{\mathrm{hom}}(C^{-1}) =
\widehat{\mathrm{Ad}_C(\mathbf{X})}$. -/
theorem toHomMatrix_mul_hatMatrix_mul_inv (C : SpecialEuclidean R) (X : Screw R) :
    C.toHomMatrix * Screw.hatMatrix R X * C⁻¹.toHomMatrix =
      Screw.hatMatrix R (C.adjoint X) := by
  simp only [toHomMatrix_def, Screw.hatMatrix_apply_def, inv_rotMat, inv_trans,
    Matrix.fromBlocks_multiply]
  congr 1
  · simp [C.rotMat_conj_crossProductMatrix]
  · ext i u
    cases u
    have hrot := C.rotMat_conj_crossProductMatrix X.ang
    have hv :
        (C.rotMat * TauCeti.crossProductMatrix R X.ang) *ᵥ (-(C.rotMatᵀ *ᵥ C.trans)) =
          C.trans ⨯₃ (C.rotMat *ᵥ X.ang) := by
      calc
        (C.rotMat * TauCeti.crossProductMatrix R X.ang) *ᵥ (-(C.rotMatᵀ *ᵥ C.trans))
          = -((C.rotMat * TauCeti.crossProductMatrix R X.ang * C.rotMatᵀ) *ᵥ C.trans) := by
              rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
        _ = -((C.rotMat *ᵥ X.ang) ⨯₃ C.trans) := by
              rw [hrot, TauCeti.crossProductMatrix_mulVec]
        _ = C.trans ⨯₃ (C.rotMat *ᵥ X.ang) :=
              cross_anticomm _ _
    have hentry := congr_fun hv i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, add_comm] using
      congrArg (· + (C.rotMat *ᵥ X.lin) i) hentry
  · simp
  · simp

/-- Contragredient coadjoint pullback ${}^2\mathbf{W} = \mathbf{Ad}_C^T ({}^1\mathbf{W})$
transforming wrenches along a frame transformation $C$. -/
@[expose] def coadjointPullback (C : SpecialEuclidean R) : Screw R ≃ₗ[R] Screw R where
  toFun W := Screw.ofVec (C.AdMatrixᵀ *ᵥ W.toVec)
  map_add' W₁ W₂ := by
    apply Screw.toVec_injective
    simp [Matrix.mulVec_add]
  map_smul' c W := by
    apply Screw.toVec_injective
    simp [Matrix.mulVec_smul]
  invFun W := Screw.ofVec (C⁻¹.AdMatrixᵀ *ᵥ W.toVec)
  left_inv W := by
    apply Screw.toVec_injective
    simp only [Screw.toVec_ofVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      AdMatrix_mul_inv, Matrix.transpose_one, one_mulVec]
  right_inv W := by
    apply Screw.toVec_injective
    simp only [Screw.toVec_ofVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      AdMatrix_inv_mul, Matrix.transpose_one, one_mulVec]

/-- Left coadjoint action $\mathrm{Ad}_C^* = \mathbf{Ad}_{C^{-1}}^T$ on co-screws. -/
@[expose] def coadjoint (C : SpecialEuclidean R) : Screw R ≃ₗ[R] Screw R :=
  C⁻¹.coadjointPullback

@[simp, grind =]
lemma toVec_coadjointPullback (C : SpecialEuclidean R) (W : Screw R) :
    (C.coadjointPullback W).toVec = C.AdMatrixᵀ *ᵥ W.toVec := by
  change (Screw.ofVec (C.AdMatrixᵀ *ᵥ W.toVec)).toVec = C.AdMatrixᵀ *ᵥ W.toVec
  exact Screw.toVec_ofVec _

@[simp, grind =]
lemma toVec_coadjoint (C : SpecialEuclidean R) (W : Screw R) :
    (C.coadjoint W).toVec = C⁻¹.AdMatrixᵀ *ᵥ W.toVec :=
  toVec_coadjointPullback C⁻¹ W

@[simp, grind =]
lemma coadjoint_one (W : Screw R) : (1 : SpecialEuclidean R).coadjoint W = W := by
  apply Screw.toVec_injective
  simp

@[simp, grind =]
lemma coadjoint_mul (C₁ C₂ : SpecialEuclidean R) (W : Screw R) :
    (C₁ * C₂).coadjoint W = C₁.coadjoint (C₂.coadjoint W) := by
  apply Screw.toVec_injective
  simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Virtual-power conservation under wrench pullback
${}^2\mathbf{W} = \mathbf{Ad}_C^T ({}^1\mathbf{W})$ and twist pushforward
${}^1\mathbf{V} = \mathrm{Ad}_C({}^2\mathbf{V})$. -/
theorem pairing_coadjointPullback (C : SpecialEuclidean R) (W V : Screw R) :
    Screw.pairing (C.coadjointPullback W) V = Screw.pairing W (C.adjoint V) := by
  rw [Screw.pairing_eq_dotProduct_toVec, Screw.pairing_eq_dotProduct_toVec,
    toVec_coadjointPullback, toVec_adjoint, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, dotProduct_comm]

/-- Invariance of the canonical pairing under simultaneous coadjoint and adjoint actions. -/
@[simp, grind =]
theorem pairing_coadjoint_adjoint (C : SpecialEuclidean R) (W V : Screw R) :
    Screw.pairing (C.coadjoint W) (C.adjoint V) = Screw.pairing W V := by
  rw [coadjoint, pairing_coadjointPullback, adjoint_inv_adjoint]

/-- $\mathrm{Ad}$-invariance of the angular Killing-type symmetric bilinear form
$(\mathbf{X}, \mathbf{Y}) \mapsto \boldsymbol{\omega}_X \cdot \boldsymbol{\omega}_Y$. -/
theorem ang_dotProduct_adjoint (C : SpecialEuclidean R) (X Y : Screw R) :
    (C.adjoint X).ang ⬝ᵥ (C.adjoint Y).ang = X.ang ⬝ᵥ Y.ang := by
  rw [adjoint_ang, adjoint_ang, C.dotProduct_rotMat_mulVec]

/-- $\mathrm{Ad}$-invariance of Klein's reciprocal product:
$(\mathrm{Ad}_C \mathbf{X}) \odot (\mathrm{Ad}_C \mathbf{Y}) = \mathbf{X} \odot \mathbf{Y}$. -/
@[simp, grind =]
theorem reciprocal_adjoint (C : SpecialEuclidean R) (X Y : Screw R) :
    Screw.reciprocal (C.adjoint X) (C.adjoint Y) = Screw.reciprocal X Y := by
  simp only [Screw.reciprocal_def, adjoint_ang, adjoint_lin, dotProduct_add, add_dotProduct]
  have h1 : (C.rotMat *ᵥ X.ang) ⬝ᵥ (C.rotMat *ᵥ Y.lin) = X.ang ⬝ᵥ Y.lin :=
    C.dotProduct_rotMat_mulVec X.ang Y.lin
  have h2 : (C.rotMat *ᵥ X.lin) ⬝ᵥ (C.rotMat *ᵥ Y.ang) = X.lin ⬝ᵥ Y.ang :=
    C.dotProduct_rotMat_mulVec X.lin Y.ang
  have hskew :
      (C.rotMat *ᵥ X.ang) ⬝ᵥ (C.trans ⨯₃ (C.rotMat *ᵥ Y.ang)) +
        (C.trans ⨯₃ (C.rotMat *ᵥ X.ang)) ⬝ᵥ (C.rotMat *ᵥ Y.ang) = 0 := by
    set a := C.rotMat *ᵥ X.ang
    set b := C.rotMat *ᵥ Y.ang
    calc
      a ⬝ᵥ (C.trans ⨯₃ b) + (C.trans ⨯₃ a) ⬝ᵥ b
        = a ⬝ᵥ (C.trans ⨯₃ b) + b ⬝ᵥ (C.trans ⨯₃ a) := by rw [dotProduct_comm (C.trans ⨯₃ a) b]
      _ = b ⬝ᵥ (a ⨯₃ C.trans) + b ⬝ᵥ (C.trans ⨯₃ a) := by
            rw [← triple_product_permutation b a C.trans]
      _ = b ⬝ᵥ (a ⨯₃ C.trans + C.trans ⨯₃ a) := (dotProduct_add b _ _).symm
      _ = 0 := by rw [← cross_anticomm a C.trans, add_neg_cancel, dotProduct_zero]
  calc
    (C.rotMat *ᵥ X.ang) ⬝ᵥ (C.trans ⨯₃ (C.rotMat *ᵥ Y.ang)) +
        (C.rotMat *ᵥ X.ang) ⬝ᵥ (C.rotMat *ᵥ Y.lin) +
        ((C.trans ⨯₃ (C.rotMat *ᵥ X.ang)) ⬝ᵥ (C.rotMat *ᵥ Y.ang) +
          (C.rotMat *ᵥ X.lin) ⬝ᵥ (C.rotMat *ᵥ Y.ang))
      = ((C.rotMat *ᵥ X.ang) ⬝ᵥ (C.trans ⨯₃ (C.rotMat *ᵥ Y.ang)) +
          (C.trans ⨯₃ (C.rotMat *ᵥ X.ang)) ⬝ᵥ (C.rotMat *ᵥ Y.ang)) +
          ((C.rotMat *ᵥ X.ang) ⬝ᵥ (C.rotMat *ᵥ Y.lin) +
            (C.rotMat *ᵥ X.lin) ⬝ᵥ (C.rotMat *ᵥ Y.ang)) := by ring
    _ = X.ang ⬝ᵥ Y.lin + X.lin ⬝ᵥ Y.ang := by rw [hskew, zero_add, h1, h2]

end AdjointAndCoadjoint

end SpecialEuclidean

end EuclideanGeometry
