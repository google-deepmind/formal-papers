module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Trace.Basic

/-!
# Lattice Shapes and Shapes of Number Fields

This module formalizes the general theory of lattice shapes in rank `r` and shapes of number
fields `K` of degree `n = r + 1`:

1. **Shape space `S_r` and the symmetric positive-definite model `H_r`**:
   - `NumberField.generalOrthogonalGroup r : Subgroup (GL (Fin r) ℝ)`: invertible matrices `M` with
     `Mᵀ * M = c • 1` for some `c > 0`.
   - `NumberField.glIntSubgroupReal r : Subgroup (GL (Fin r) ℝ)`: image of `GL (Fin r) ℤ`.
   - `NumberField.ShapeSpace r`: double coset space `GL_r(ℤ) \ GL_r(ℝ) / GO_r(ℝ)`.
   - `NumberField.NormPosDefMatrix r`: positive-definite real `r × r` matrices of determinant `1`,
     with congruence action of `GL (Fin r) ℤ` and quotient `NumberField.NormPosDefQuotient r`.
   - `NumberField.shapeSpaceEquivNormPosDefQuotient r`: explicit bijection `S_r ≃ GL_r(ℤ) \ H_r`
     via `A ↦ |det A| ^ (-2 / r) • (A * Aᵀ)` using the real spectral theorem.
   - `NumberField.gramShape`: shape of any `ℝ`-linearly independent `r`-frame in an inner product
     space via its Gram matrix, invariant under `GL (Fin r) ℤ` basis change and nonzero scaling.

2. **Rank-2 upper half-plane model & rank-3 Iwasawa / Minkowski domain**:
   - `NumberField.normPosDefTwoEquivUpperHalfPlane`: `H_2 ≃ UpperHalfPlane` (`ℍ`).
   - `NumberField.IsMinkowskiReduced3` and `NumberField.iwasawaReduced3_fd`: Iwasawa coordinates
     and `(FD1)`/`(FD2)` inequalities for Minkowski-reduced rank-3 matrices.

3. **Trace-zero lattice and `NumberField.shape K`**:
   - `NumberField.traceZeroMap K`: `x ↦ n • x - Tr(x) • 1` on `𝓞 K`, with range
     `NumberField.traceZeroSubmodule K`, basis transport from `{1, α₁, ..., α_r}`, and canonical
     Euclidean Minkowski inner product `NumberField.canonicalEuclidean`.
   - `NumberField.shape K`: shape in `ShapeSpace (finrank ℚ K - 1)` of the trace-zero lattice,
     connected to `gramShape` of any `ℤ`-basis of `traceZeroSubmodule K` and proved invariant
     under field isomorphisms `K ≃+* L`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `NumberField.generalOrthogonalGroup`, `NumberField.glIntSubgroupReal`, `NumberField.ShapeSpace`
* `NumberField.NormPosDefMatrix`, `NumberField.NormPosDefQuotient`,
  `NumberField.shapeSpaceEquivNormPosDefQuotient`
* `NumberField.gramShape`, `NumberField.gramShape_smul`, `NumberField.gramShape_mulVec`,
  `NumberField.gramShape_eq_of_gram_eq_smul`
* `NumberField.normPosDefTwoEquivUpperHalfPlane`, `NumberField.IsMinkowskiReduced3`,
  `NumberField.iwasawaReduced3_fd`
* `NumberField.traceZeroMap`, `NumberField.traceZeroSubmodule`, `NumberField.canonicalEuclidean`,
  `NumberField.inner_canonicalEuclidean`, `NumberField.inner_canonicalEuclidean_one`,
 * `NumberField.shape`, `NumberField.shape_eq_gramShape_of_basis`,
  `NumberField.shape_eq_of_ringEquiv`

## References

* Sudipa Das, Sushant Kala, Arunabha Mukhopadhyay, Anwesh Ray, *On the distribution of shapes of
  pure quartic number fields*, arXiv:2506.23766 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix Real
open scoped BigOperators ComplexOrder InnerProductSpace UpperHalfPlane

namespace NumberField

/-! ### Part 1: General orthogonal group, `GL_r(ℤ)`, and shape space `S_r` -/

/-- The general orthogonal group `GO_r(ℝ) ≤ GL (Fin r) ℝ`, consisting of invertible real `r × r`
matrices satisfying `Mᵀ * M = c • 1` for some `c > 0`. -/
def generalOrthogonalGroup (r : ℕ) : Subgroup (GL (Fin r) ℝ) where
  carrier := {M | ∃ c : ℝ, 0 < c ∧ (M : Matrix (Fin r) (Fin r) ℝ)ᵀ * M = c • 1}
  mul_mem' := by
    rintro A B ⟨c₁, hc₁, hA⟩ ⟨c₂, hc₂, hB⟩
    refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, ?_⟩
    simp only [Units.val_mul, Matrix.transpose_mul]
    calc
      (B : Matrix (Fin r) (Fin r) ℝ)ᵀ * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ * (↑A * ↑B)
          = ↑Bᵀ * (↑Aᵀ * ↑A) * ↑B := by simp only [Matrix.mul_assoc]
      _ = ↑Bᵀ * (c₁ • 1) * ↑B := by rw [hA]
      _ = c₁ • (↑Bᵀ * ↑B) := by simp
      _ = c₁ • (c₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) := by rw [hB]
      _ = (c₁ * c₂) • 1 := by rw [smul_smul]
  one_mem' := ⟨1, one_pos, by simp⟩
  inv_mem' := by
    rintro M ⟨c, hc, hM⟩
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    have hM_inv : (M : Matrix (Fin r) (Fin r) ℝ) *
        ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 := by
      change ((M * M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1
      simp
    have hM_mul : ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
        c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
      have hleft : (c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ) * M = 1 := by
        rw [Matrix.smul_mul, hM, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have h := congrArg (· * ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) hleft
      rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one, Matrix.one_mul] at h
      exact h.symm
    have hMMt : (M : Matrix (Fin r) (Fin r) ℝ) * (M : Matrix (Fin r) (Fin r) ℝ)ᵀ = c • 1 := by
      have hR : (M : Matrix (Fin r) (Fin r) ℝ) * (c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 1 := by
        rw [← hM_mul, hM_inv]
      have hR' := congrArg (c • ·) hR
      simpa [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne'] using hR'
    rw [hM_mul, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, hMMt, smul_smul, smul_smul]
    congr 1
    field_simp [hc.ne']

/-- Membership characterization for `NumberField.generalOrthogonalGroup`. -/
@[simp]
theorem mem_generalOrthogonalGroup_iff {r : ℕ} (M : GL (Fin r) ℝ) :
    M ∈ generalOrthogonalGroup r ↔
      ∃ c : ℝ, 0 < c ∧ (M : Matrix (Fin r) (Fin r) ℝ)ᵀ * M = c • 1 :=
  Iff.rfl

/-- `M * Mᵀ = c • 1` whenever `M ∈ GO_r(ℝ)`. -/
theorem mul_transpose_eq_smul_one_of_mem_generalOrthogonalGroup {r : ℕ} {M : GL (Fin r) ℝ}
    (hM : M ∈ generalOrthogonalGroup r) :
    ∃ c : ℝ, 0 < c ∧ (M : Matrix (Fin r) (Fin r) ℝ) * (M : Matrix (Fin r) (Fin r) ℝ)ᵀ = c • 1 := by
  obtain ⟨c, hc, hMtM⟩ := hM
  refine ⟨c, hc, ?_⟩
  have hM_inv : (M : Matrix (Fin r) (Fin r) ℝ) *
      ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    change ((M * M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1
    simp
  have hL : (c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ) * M = 1 := by
    rw [Matrix.smul_mul, hMtM, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hMinv : ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
      c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    have h := congrArg (· * ((M⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) hL
    rw [Matrix.mul_assoc, hM_inv, Matrix.mul_one, Matrix.one_mul] at h
    exact h.symm
  have hR : (M : Matrix (Fin r) (Fin r) ℝ) * (c⁻¹ • (M : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 1 := by
    rw [← hMinv, hM_inv]
  have hR' := congrArg (c • ·) hR
  simpa [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne'] using hR'

/-- If `M ∈ GO_r(ℝ)`, then `(Mᵀ)ᵀ * Mᵀ = c • 1` for some `c > 0`. -/
theorem transpose_mem_generalOrthogonalGroup {r : ℕ} {M : GL (Fin r) ℝ}
    (hM : M ∈ generalOrthogonalGroup r) :
    ∃ c : ℝ, 0 < c ∧
      ((M : Matrix (Fin r) (Fin r) ℝ)ᵀ)ᵀ * (M : Matrix (Fin r) (Fin r) ℝ)ᵀ = c • 1 := by
  simpa [Matrix.transpose_transpose] using
    mul_transpose_eq_smul_one_of_mem_generalOrthogonalGroup hM

/-- If `c ≠ 0`, nonzero scalar matrices belong to `GO_r(ℝ)`. -/
theorem smul_mem_generalOrthogonalGroup {r : ℕ} (c : ℝ) (hc : c ≠ 0) :
    Matrix.GeneralLinearGroup.scalar (Fin r) (Units.mk0 c hc) ∈ generalOrthogonalGroup r := by
  refine ⟨c ^ 2, sq_pos_of_ne_zero hc, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.smul_apply, Matrix.one_apply,
    Matrix.scalar_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp [Finset.sum_ite_eq', sq]
  · simp [hij, eq_comm]

/-- Subgroup `GL_r(ℤ)` inside `GL_r(ℝ)`. -/
def glIntSubgroupReal (r : ℕ) : Subgroup (GL (Fin r) ℝ) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)).range

@[simp]
theorem mem_glIntSubgroupReal_iff {r : ℕ} (A : GL (Fin r) ℝ) :
    A ∈ glIntSubgroupReal r ↔
      ∃ U : GL (Fin r) ℤ, Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U = A :=
  Iff.rfl

/-- The rank-`r` lattice shape space `S_r = GL_r(ℤ) \ GL_r(ℝ) / GO_r(ℝ)`. -/
abbrev ShapeSpace (r : ℕ) : Type :=
  DoubleCoset.Quotient (glIntSubgroupReal r : Set (GL (Fin r) ℝ)) (generalOrthogonalGroup r)

/-- Canonical projection `GL_r(ℝ) → S_r`. -/
noncomputable abbrev ShapeSpace.mk {r : ℕ} (A : GL (Fin r) ℝ) : ShapeSpace r :=
  DoubleCoset.mk (glIntSubgroupReal r) (generalOrthogonalGroup r) A

/-- Equivalence criterion in `ShapeSpace r`. -/
theorem ShapeSpace.eq_iff {r : ℕ} (A B : GL (Fin r) ℝ) :
    ShapeSpace.mk A = ShapeSpace.mk B ↔
      ∃ U ∈ glIntSubgroupReal r, ∃ O ∈ generalOrthogonalGroup r,
        (U : GL (Fin r) ℝ) * A * O = B := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨U, hU, O, hO, rfl⟩
    exact ⟨U, hU, O, hO, rfl⟩
  · rintro ⟨U, hU, O, hO, hEq⟩
    exact ⟨U, hU, O, hO, hEq.symm⟩

/-! ### Part 2: Normalized `H_r` matrices and `S_r ≃ GL_r(ℤ) \ H_r` -/

/-- Normalized positive-definite real `r × r` matrices of determinant `1` (`H_r`). -/
@[ext]
structure NormPosDefMatrix (r : ℕ) where
  /-- Underlying `r × r` real matrix. -/
  mat : Matrix (Fin r) (Fin r) ℝ
  /-- Positive definiteness. -/
  posDef : mat.PosDef
  /-- Determinant equal to `1`. -/
  det_eq_one : mat.det = 1

namespace NormPosDefMatrix

instance {r : ℕ} : CoeOut (NormPosDefMatrix r) (Matrix (Fin r) (Fin r) ℝ) :=
  ⟨NormPosDefMatrix.mat⟩

theorem isHermitian {r : ℕ} (Y : NormPosDefMatrix r) : Y.mat.IsHermitian :=
  Y.posDef.isHermitian

theorem transpose_eq {r : ℕ} (Y : NormPosDefMatrix r) : Y.matᵀ = Y.mat :=
  Y.posDef.isHermitian.eq

private lemma det_glInt_map_eq_one {r : ℕ} (U : GL (Fin r) ℤ) :
    |((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
      Matrix (Fin r) (Fin r) ℝ).det| = 1 := by
  let Ug : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U
  have hm : (Ug : Matrix (Fin r) (Fin r) ℝ) =
      (Int.castRingHom ℝ).mapMatrix (U : Matrix (Fin r) (Fin r) ℤ) := rfl
  have hd : (Ug : Matrix (Fin r) (Fin r) ℝ).det =
      ((U : Matrix (Fin r) (Fin r) ℤ).det : ℝ) := by
    rw [hm, ← RingHom.map_det]
    rfl
  rw [hd]
  rcases Int.isUnit_iff.mp U.det.isUnit with h | h
  · have h1 : (U : Matrix (Fin r) (Fin r) ℤ).det = 1 := by simpa using h
    rw [h1]; norm_num
  · have h1 : (U : Matrix (Fin r) (Fin r) ℤ).det = -1 := by simpa using h
    rw [h1]; norm_num

/-- Congruence action of `GL (Fin r) ℤ` on `NormPosDefMatrix r` via `U • Y := U * Y * Uᵀ`. -/
instance instMulActionGLInt (r : ℕ) : MulAction (GL (Fin r) ℤ) (NormPosDefMatrix r) where
  smul U Y :=
    { mat := ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) * Y.mat *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ
      posDef := by
        let Ug : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U
        let U_R : Matrix (Fin r) (Fin r) ℝ := Ug
        have hinj : Function.Injective U_R.vecMul := by
          intro x y hxy
          have h := congrArg (· ᵥ* ((Ug⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) hxy
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at h
          change x ᵥ* ((Ug * Ug⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
              y ᵥ* ((Ug * Ug⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) at h
          simpa using h
        simpa [U_R, Ug, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Y.posDef.mul_mul_conjTranspose_same hinj
      det_eq_one := by
        let Ug : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U
        have hdetU : ((Ug : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 = 1 := by
          rw [← sq_abs, det_glInt_map_eq_one U, one_pow]
        calc
          ((Ug : Matrix (Fin r) (Fin r) ℝ) * Y.mat * (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ).det
              = (Ug : Matrix (Fin r) (Fin r) ℝ).det * Y.mat.det *
                  (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ.det := by simp [Matrix.det_mul]
          _ = (Ug : Matrix (Fin r) (Fin r) ℝ).det ^ 2 * Y.mat.det := by
              rw [Matrix.det_transpose]; ring
          _ = 1 := by rw [hdetU, Y.det_eq_one, mul_one] }
  one_smul Y := by
    ext i j
    change (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (1 : GL (Fin r) ℤ) : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) * Y.mat *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (1 : GL (Fin r) ℤ) : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ) i j = Y.mat i j
    simp
  mul_smul U V Y := by
    ext i j
    change (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (U * V) : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) * Y.mat *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (U * V) : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ) i j =
      (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) *
        (((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) V : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) * Y.mat *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) V : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ) *
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ) i j
    simp [map_mul, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem smul_mat {r : ℕ} (U : GL (Fin r) ℤ) (Y : NormPosDefMatrix r) :
    (U • Y).mat =
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ) * Y.mat *
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U : GL (Fin r) ℝ) :
        Matrix (Fin r) (Fin r) ℝ)ᵀ :=
  rfl

end NormPosDefMatrix

/-- Quotient `GL_r(ℤ) \ H_r` of normalized positive-definite matrices modulo `GL_r(ℤ)`
congruence. -/
abbrev NormPosDefQuotient (r : ℕ) : Type :=
  MulAction.orbitRel.Quotient (GL (Fin r) ℤ) (NormPosDefMatrix r)

/-- Normalized Gram-like symmetric positive-definite matrix `|det A|^{-2/r} (A * Aᵀ)` attached to
`A : GL (Fin r) ℝ`. -/
noncomputable def normalizeMatrix {r : ℕ} (A : GL (Fin r) ℝ) : NormPosDefMatrix r :=
  if hr : r = 0 then
    { mat := 1
      posDef := Matrix.PosDef.one
      det_eq_one := Matrix.det_one }
  else
    let c : ℝ := |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ))
    have hdet_ne : (A : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := A.det.ne_zero
    have hdet_pos : 0 < |(A : Matrix (Fin r) (Fin r) ℝ).det| := abs_pos.mpr hdet_ne
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hdet_pos _
    { mat := c • ((A : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ)
      posDef := by
        have hinj : Function.Injective (A : Matrix (Fin r) (Fin r) ℝ).vecMul := by
          intro x y hxy
          have h := congrArg (· ᵥ* ((A⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)) hxy
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul] at h
          change x ᵥ* ((A * A⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
              y ᵥ* ((A * A⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) at h
          simpa using h
        have hpos : ((A : Matrix (Fin r) (Fin r) ℝ) *
            (A : Matrix (Fin r) (Fin r) ℝ)ᵀ).PosDef := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.PosDef.mul_conjTranspose_self (A : Matrix (Fin r) (Fin r) ℝ) hinj
        exact hpos.smul hc_pos
      det_eq_one := by
        have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_transpose, ← sq]
        have hsq : (A : Matrix (Fin r) (Fin r) ℝ).det ^ 2 =
            |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (2 : ℝ) := by
          rw [Real.rpow_two, sq_abs]
        rw [hsq]
        have hpow : c ^ r = |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ)) := by
          dsimp [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
          congr 1
          field_simp [hr_pos]
        rw [hpow, ← Real.rpow_add hdet_pos, show (-(2 : ℝ) + 2) = 0 by ring, Real.rpow_zero] }

/-- Right multiplication by `O ∈ GO_r(ℝ)` preserves `normalizeMatrix`. -/
theorem normalizeMatrix_mul_right {r : ℕ} (A : GL (Fin r) ℝ) {O : GL (Fin r) ℝ}
    (hO : O ∈ generalOrthogonalGroup r) :
    normalizeMatrix (A * O) = normalizeMatrix A := by
  by_cases hr : r = 0
  · ext i
    exact Fin.elim0 (hr ▸ i)
  · obtain ⟨c, hc_pos, hO_eq⟩ := mul_transpose_eq_smul_one_of_mem_generalOrthogonalGroup hO
    have hdet_O_sq : ((O : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 = c ^ r := by
      have hdet := congrArg Matrix.det hO_eq
      rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_one] at hdet
      simpa [smul_eq_mul] using hdet
    have hdetO_abs : |(O : Matrix (Fin r) (Fin r) ℝ).det| = c ^ ((r : ℝ) / 2) := by
      have hsq : |(O : Matrix (Fin r) (Fin r) ℝ).det| ^ 2 = (c ^ ((r : ℝ) / 2)) ^ 2 := by
        rw [sq_abs, hdet_O_sq, ← Real.rpow_natCast c r, ← Real.rpow_two (c ^ ((r : ℝ) / 2)),
          ← Real.rpow_mul hc_pos.le]
        congr 1; ring
      exact (sq_eq_sq₀ (abs_nonneg _) (Real.rpow_nonneg hc_pos.le _)).mp hsq
    have hdetA_ne : (A : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := A.det.ne_zero
    have hdetA_pos : 0 < |(A : Matrix (Fin r) (Fin r) ℝ).det| := abs_pos.mpr hdetA_ne
    ext i j
    simp only [normalizeMatrix, hr, ↓reduceDIte]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
    have hdet_mul : |((A * O : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).det| =
        |(A : Matrix (Fin r) (Fin r) ℝ).det| * c ^ ((r : ℝ) / 2) := by
      rw [Units.val_mul, Matrix.det_mul, abs_mul, hdetO_abs]
    have hscalar :
        |((A * O : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ)) * c =
          |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ)) := by
      rw [hdet_mul, Real.mul_rpow hdetA_pos.le (Real.rpow_nonneg hc_pos.le _),
        ← Real.rpow_mul hc_pos.le]
      have hexp : ((r : ℝ) / 2) * (-(2 : ℝ) / (r : ℝ)) = -1 := by field_simp [hr0]
      rw [hexp, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
    have hmat_mul : ((A * O : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
        ((A * O : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)ᵀ =
        c • ((A : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by
      rw [Units.val_mul, Matrix.transpose_mul]
      calc (A : Matrix (Fin r) (Fin r) ℝ) * (O : Matrix (Fin r) (Fin r) ℝ) *
            ((O : Matrix (Fin r) (Fin r) ℝ)ᵀ * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ)
            = ↑A * (↑O * ↑Oᵀ) * ↑Aᵀ := by simp only [Matrix.mul_assoc]
        _ = ↑A * (c • 1) * ↑Aᵀ := by rw [hO_eq]
        _ = c • ((A : Matrix (Fin r) (Fin r) ℝ) * ↑Aᵀ) := by simp
    rw [hmat_mul, smul_smul]
    exact congrFun (congrFun (congrArg (· • ((A : Matrix (Fin r) (Fin r) ℝ) *
      (A : Matrix (Fin r) (Fin r) ℝ)ᵀ)) hscalar) i) j

/-- Left multiplication by `U ∈ GL_r(ℤ)` acts on `normalizeMatrix` by congruence `U • _`. -/
theorem normalizeMatrix_mul_left {r : ℕ} (U : GL (Fin r) ℤ) (A : GL (Fin r) ℝ) :
    normalizeMatrix (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U * A) =
      U • normalizeMatrix A := by
  by_cases hr : r = 0
  · ext i; exact Fin.elim0 (hr ▸ i)
  · let Ug : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U
    have hdetU : |((Ug : Matrix (Fin r) (Fin r) ℝ).det)| = 1 :=
      NormPosDefMatrix.det_glInt_map_eq_one U
    ext i j
    simp only [normalizeMatrix, hr, ↓reduceDIte, NormPosDefMatrix.smul_mat, Units.val_mul,
      Matrix.transpose_mul]
    have hmat : ((Ug : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)) *
        ((A : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ) =
        (Ug : Matrix (Fin r) (Fin r) ℝ) * ((A : Matrix (Fin r) (Fin r) ℝ) *
          (A : Matrix (Fin r) (Fin r) ℝ)ᵀ) * (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
      simp only [Matrix.mul_assoc]
    have hdet_eq : |((Ug : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)).det| =
        |(A : Matrix (Fin r) (Fin r) ℝ).det| := by rw [Matrix.det_mul, abs_mul, hdetU, one_mul]
    rw [hdet_eq, hmat]
    change (|(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ)) •
        ((Ug : Matrix (Fin r) (Fin r) ℝ) * ((A : Matrix (Fin r) (Fin r) ℝ) *
          (A : Matrix (Fin r) (Fin r) ℝ)ᵀ) * (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ)) i j =
      ((Ug : Matrix (Fin r) (Fin r) ℝ) *
        (|(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ)) •
          ((A : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ)) *
        (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ) i j
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Every positive-definite matrix `Y` of determinant `1` has a matrix square root
`R : GL (Fin r) ℝ` satisfying `R * Rᵀ = Y` and `|det R| = 1`, via the real spectral theorem. -/
private noncomputable def sqrtGLOfNormPosDef {r : ℕ} (Y : NormPosDefMatrix r) :
    { R : GL (Fin r) ℝ //
      (R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ = Y.mat ∧
      |((R : Matrix (Fin r) (Fin r) ℝ).det)| = 1 } := by
  let hY : Y.mat.IsHermitian := Y.posDef.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := (hY.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let d : Fin r → ℝ := fun i ↦ Real.sqrt (hY.eigenvalues i)
  let dinv : Fin r → ℝ := fun i ↦ (Real.sqrt (hY.eigenvalues i))⁻¹
  have hd_pos : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (Y.posDef.eigenvalues_pos i)
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hY.eigenvectorUnitary
    change U * Uᴴ = 1 at h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUU' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hY.eigenvectorUnitary
    change Uᴴ * U = 1 at h
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hmul : (U * diagonal d) * (diagonal dinv * Uᵀ) = 1 := by
    have hd_mul : diagonal d * diagonal dinv = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, dinv, mul_inv_cancel₀ (hd_pos i).ne']
      · simp [hij]
    calc (U * diagonal d) * (diagonal dinv * Uᵀ)
          = U * (diagonal d * diagonal dinv) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [hd_mul, Matrix.mul_one]
      _ = 1 := hUU
  have hmul' : (diagonal dinv * Uᵀ) * (U * diagonal d) = 1 := by
    have hd_mul' : diagonal dinv * diagonal d = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, dinv, inv_mul_cancel₀ (hd_pos i).ne']
      · simp [hij]
    calc (diagonal dinv * Uᵀ) * (U * diagonal d)
          = diagonal dinv * (Uᵀ * U) * diagonal d := by simp only [Matrix.mul_assoc]
      _ = diagonal dinv * diagonal d := by rw [hUU', Matrix.mul_one]
      _ = 1 := hd_mul'
  let R : GL (Fin r) ℝ := ⟨U * diagonal d, diagonal dinv * Uᵀ, hmul, hmul'⟩
  have hRRt : (R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ = Y.mat := by
    have hspec := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change Y.mat = U * diagonal (fun i ↦ hY.eigenvalues i) * star U at hspec
    have hspec' : Y.mat = U * diagonal hY.eigenvalues * Uᵀ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hd2 : diagonal d * (diagonal d)ᵀ = diagonal hY.eigenvalues := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [d, Real.mul_self_sqrt (Y.posDef.eigenvalues_pos i).le]
      · simp [hij]
    calc (R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ
          = U * diagonal d * (diagonal d * Uᵀ) := by
              simp [R, Matrix.transpose_mul, Matrix.diagonal_transpose]
      _ = U * (diagonal d * (diagonal d)ᵀ) * Uᵀ := by
              simp only [Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal hY.eigenvalues * Uᵀ := by rw [hd2]
      _ = Y.mat := hspec'.symm
  have hdet_abs : |((R : Matrix (Fin r) (Fin r) ℝ).det)| = 1 := by
    have hsq : |((R : Matrix (Fin r) (Fin r) ℝ).det)| ^ 2 = 1 ^ 2 := by
      rw [sq_abs]
      have hd_eq : ((R : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 =
          ((R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ).det := by
        calc ((R : Matrix (Fin r) (Fin r) ℝ).det) ^ 2
              = (R : Matrix (Fin r) (Fin r) ℝ).det * (R : Matrix (Fin r) (Fin r) ℝ).det := sq _
          _ = (R : Matrix (Fin r) (Fin r) ℝ).det * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ.det := by
                rw [Matrix.det_transpose]
          _ = ((R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ).det :=
                (Matrix.det_mul _ _).symm
      rw [hd_eq, hRRt, Y.det_eq_one, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  exact ⟨R, hRRt, hdet_abs⟩

private lemma normalizeMatrix_sqrtGL {r : ℕ} (Y : NormPosDefMatrix r) :
    normalizeMatrix (sqrtGLOfNormPosDef Y).val = Y := by
  by_cases hr : r = 0
  · ext i; exact Fin.elim0 (hr ▸ i)
  · have hprop := (sqrtGLOfNormPosDef Y).property
    ext i j
    simp only [normalizeMatrix, hr, ↓reduceDIte, hprop.2, Real.one_rpow, one_smul]
    exact congrFun (congrFun hprop.1 i) j

private lemma mem_generalOrthogonalGroup_of_mul_transpose_eq {r : ℕ} {A B : GL (Fin r) ℝ}
    {c : ℝ} (h : (A : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ =
      c • ((B : Matrix (Fin r) (Fin r) ℝ) * (B : Matrix (Fin r) (Fin r) ℝ)ᵀ))
    (hc : 0 < c) :
    B⁻¹ * A ∈ generalOrthogonalGroup r := by
  refine ⟨c, hc, ?_⟩
  have hB_inv_mul : ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
      (B : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    change ((B⁻¹ * B : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1; simp
  have hBt_mul_invt : (B : Matrix (Fin r) (Fin r) ℝ)ᵀ *
      ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hB_inv_mul, Matrix.transpose_one]
  let O := B⁻¹ * A
  have hOOt : (O : Matrix (Fin r) (Fin r) ℝ) * (O : Matrix (Fin r) (Fin r) ℝ)ᵀ = c • 1 := by
    calc (O : Matrix (Fin r) (Fin r) ℝ) * (O : Matrix (Fin r) (Fin r) ℝ)ᵀ
          = ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * (↑A * ↑Aᵀ) *
              ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
              simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * (c • (↑B * ↑Bᵀ)) *
              ((B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)ᵀ := by rw [h]
      _ = c • (((↑(B⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * ↑B) *
              ((B : Matrix (Fin r) (Fin r) ℝ)ᵀ * ↑(B⁻¹ : GL (Fin r) ℝ)ᵀ)) := by simp
      _ = c • 1 := by rw [hB_inv_mul, hBt_mul_invt, Matrix.mul_one]
  have hO_inv_mul : ((O⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
      (O : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    change ((O⁻¹ * O : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1; simp
  have hOinv : ((O⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) =
      c⁻¹ • (O : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
    have hR : (O : Matrix (Fin r) (Fin r) ℝ) * (c⁻¹ • (O : Matrix (Fin r) (Fin r) ℝ)ᵀ) = 1 := by
      rw [Matrix.mul_smul, hOOt, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    have h2 := congrArg (((O⁻¹ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * ·) hR
    rw [← Matrix.mul_assoc, hO_inv_mul, Matrix.one_mul, Matrix.mul_one] at h2
    exact h2.symm
  have hOtO_inv : (c⁻¹ • (O : Matrix (Fin r) (Fin r) ℝ)ᵀ) * (O : Matrix (Fin r) (Fin r) ℝ) = 1 := by
    rw [← hOinv, hO_inv_mul]
  have hres := congrArg (c • ·) hOtO_inv
  simpa [O, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc.ne'] using hres

/-- Explicit bijection `S_r = GL_r(ℤ) \ GL_r(ℝ) / GO_r(ℝ) ≃ GL_r(ℤ) \ H_r`. -/
noncomputable def shapeSpaceEquivNormPosDefQuotient (r : ℕ) :
    ShapeSpace r ≃ NormPosDefQuotient r where
  toFun q := Quotient.liftOn q (fun A ↦ Quotient.mk'' (normalizeMatrix A)) (by
    intro A B hAB
    change DoubleCoset.setoid (glIntSubgroupReal r : Set (GL (Fin r) ℝ))
      (generalOrthogonalGroup r) A B at hAB
    rw [DoubleCoset.rel_iff] at hAB
    obtain ⟨U, hU, O, hO, rfl⟩ := hAB
    obtain ⟨Uℤ, rfl⟩ := (mem_glIntSubgroupReal_iff U).mp hU
    rw [normalizeMatrix_mul_right _ hO, normalizeMatrix_mul_left]
    exact Quotient.sound ⟨Uℤ⁻¹, by simp [inv_smul_smul]⟩)
  invFun q := Quotient.liftOn q (fun Y ↦ ShapeSpace.mk (sqrtGLOfNormPosDef Y).val) (by
    intro Y₁ Y₂ hY
    obtain ⟨Uℤ, rfl⟩ := hY
    apply Quotient.sound
    change DoubleCoset.setoid (glIntSubgroupReal r : Set (GL (Fin r) ℝ))
      (generalOrthogonalGroup r) _ _
    rw [DoubleCoset.rel_iff]
    let R₁ := (sqrtGLOfNormPosDef Y₂).val
    let R₂ := (sqrtGLOfNormPosDef (Uℤ • Y₂)).val
    let Ug := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) Uℤ
    have hRR₁ := (sqrtGLOfNormPosDef Y₂).property.1
    have hRR₂ := (sqrtGLOfNormPosDef (Uℤ • Y₂)).property.1
    have hUR : ((Ug * R₁ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
        ((Ug * R₁ : GL (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ)ᵀ =
        (1 : ℝ) • ((R₂ : Matrix (Fin r) (Fin r) ℝ) * (R₂ : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by
      rw [one_smul, hRR₂, NormPosDefMatrix.smul_mat, Units.val_mul, Matrix.transpose_mul]
      calc (Ug : Matrix (Fin r) (Fin r) ℝ) * ↑R₁ * ((R₁ : Matrix (Fin r) (Fin r) ℝ)ᵀ * ↑Ugᵀ)
            = ↑Ug * (↑R₁ * ↑R₁ᵀ) * ↑Ugᵀ := by simp only [Matrix.mul_assoc]
        _ = ↑Ug * Y₂.mat * ↑Ugᵀ := by rw [hRR₁]
    have hO := mem_generalOrthogonalGroup_of_mul_transpose_eq hUR zero_lt_one
    refine ⟨Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) Uℤ⁻¹,
      ⟨Uℤ⁻¹, rfl⟩, R₂⁻¹ * (Ug * R₁), hO, ?_⟩
    simp only [map_inv]
    change R₁ = (Ug⁻¹ * R₂ * (R₂⁻¹ * (Ug * R₁)) : GL (Fin r) ℝ)
    group)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h A =>
      change ShapeSpace.mk (sqrtGLOfNormPosDef (normalizeMatrix A)).val = ShapeSpace.mk A
      rw [ShapeSpace.eq_iff]
      by_cases hr : r = 0
      · refine ⟨1, Subgroup.one_mem _, (sqrtGLOfNormPosDef (normalizeMatrix A)).val⁻¹ * A, ?_, ?_⟩
        · refine ⟨1, one_pos, ?_⟩; ext i; exact Fin.elim0 (hr ▸ i)
        · group
      · let R := (sqrtGLOfNormPosDef (normalizeMatrix A)).val
        have hRR := (sqrtGLOfNormPosDef (normalizeMatrix A)).property.1
        have hdet_pos : 0 < |(A : Matrix (Fin r) (Fin r) ℝ).det| := abs_pos.mpr A.det.ne_zero
        let c : ℝ := |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ ((2 : ℝ) / (r : ℝ))
        have hc_pos : 0 < c := Real.rpow_pos_of_pos hdet_pos _
        have hA_eq : (A : Matrix (Fin r) (Fin r) ℝ) * (A : Matrix (Fin r) (Fin r) ℝ)ᵀ =
            c • ((R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ) := by
          rw [hRR]
          simp only [normalizeMatrix, hr, ↓reduceDIte, smul_smul]
          have hmul_pow : c * |(A : Matrix (Fin r) (Fin r) ℝ).det| ^ (-(2 : ℝ) / (r : ℝ)) = 1 := by
            dsimp [c]
            rw [← Real.rpow_add hdet_pos, show (2 : ℝ) / (r : ℝ) + -(2 : ℝ) / (r : ℝ) = 0 by ring,
              Real.rpow_zero]
          rw [hmul_pow, one_smul]
        have hO := mem_generalOrthogonalGroup_of_mul_transpose_eq hA_eq hc_pos
        exact ⟨1, Subgroup.one_mem _, R⁻¹ * A, hO, by
          change (1 : GL (Fin r) ℝ) * R * (R⁻¹ * A) = A; group⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h Y =>
      change Quotient.mk'' (normalizeMatrix (sqrtGLOfNormPosDef Y).val) = Quotient.mk'' Y
      rw [normalizeMatrix_sqrtGL]

/-! ### Part 3: Gram-matrix shape invariant `NumberField.gramShape` -/

/-- Normalized positive-definite Gram matrix `|det Gr(v)|^{-1/r} Gr(v)` of an `ℝ`-linearly
independent family `v : Fin r → E`. -/
noncomputable def gramNormPosDef {r : ℕ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin r → E} (hv : LinearIndependent ℝ v) : NormPosDefMatrix r :=
  let G := Matrix.gram ℝ v
  have hG : G.PosDef := Matrix.posDef_gram_of_linearIndependent hv
  have hdet_pos : 0 < G.det := hG.det_pos
  let c : ℝ := G.det ^ (-(1 : ℝ) / (r : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hdet_pos _
  { mat := c • G
    posDef := hG.smul hc_pos
    det_eq_one := by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      rw [Matrix.det_smul, Fintype.card_fin]
      have hpow : c ^ r = G.det ^ (-(1 : ℝ)) := by
        dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
        congr 1; field_simp [hr0]
      rw [hpow, Real.rpow_neg_one, inv_mul_cancel₀ hdet_pos.ne'] }

/-- The lattice shape `NumberField.gramShape hv : ShapeSpace r` associated to an `ℝ`-linearly
independent family `v : Fin r → E` via its normalized Gram matrix. -/
noncomputable def gramShape {r : ℕ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : Fin r → E} (hv : LinearIndependent ℝ v) : ShapeSpace r :=
  (shapeSpaceEquivNormPosDefQuotient r).symm (Quotient.mk'' (gramNormPosDef hr hv))

/-- Left multiplication by a `Matrix (Fin r) (Fin r) ℝ` transforms the Gram matrix via
`Gr(U · v) = U * Gr(v) * Uᵀ`. -/
theorem gram_mulVec {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Matrix (Fin r) (Fin r) ℝ) (v : Fin r → E) :
    Matrix.gram ℝ (fun i ↦ ∑ j : Fin r, U i j • v j) = U * Matrix.gram ℝ v * Uᵀ := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x : Fin r, ∑ i_1 : Fin r, U j x * (U i i_1 * ⟪v i_1, v x⟫_ℝ)
      = ∑ x : Fin r, ∑ i_1 : Fin r, U i i_1 * ⟪v i_1, v x⟫_ℝ * U j x := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i_1 _ ↦ ?_
          ring

/-- `gram (c • v) = (c^2) • gram v`. -/
theorem gram_smul {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (v : Fin r → E) :
    Matrix.gram ℝ (fun i ↦ c • v i) = (c ^ 2) • Matrix.gram ℝ v := by
  ext i j; simp [Matrix.gram_apply, inner_smul_left, inner_smul_right, sq, mul_assoc]

/-- Nonzero scaling preserves `gramShape`: `Gr(λ v)` has the same normalized shape as `Gr(v)`. -/
theorem gramShape_smul {r : ℕ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) {v : Fin r → E} (hv : LinearIndependent ℝ v) :
    gramShape hr (hv.units_smul (fun _ ↦ Units.mk0 c hc)) = gramShape hr hv := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hnorm : gramNormPosDef hr (hv.units_smul (fun _ ↦ Units.mk0 c hc)) =
      gramNormPosDef hr hv := by
    ext i j
    have hGr : Matrix.gram ℝ ((fun _ : Fin r ↦ Units.mk0 c hc) • v) =
        (c ^ 2) • Matrix.gram ℝ v := by
      have hfun : ((fun _ : Fin r ↦ Units.mk0 c hc) • v) = (fun i ↦ c • v i) := by ext k; rfl
      rw [hfun]; exact gram_smul c v
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hdet_pos : 0 < (Matrix.gram ℝ v).det :=
      (Matrix.posDef_gram_of_linearIndependent hv).det_pos
    have hc2r_pos : 0 < (c ^ 2) ^ r := pow_pos hc2_pos r
    change ((gramNormPosDef hr (hv.units_smul (fun _ ↦ Units.mk0 c hc))).mat) i j =
      ((gramNormPosDef hr hv).mat) i j
    dsimp only [gramNormPosDef]
    rw [hGr, Matrix.det_smul, Fintype.card_fin, Real.mul_rpow hc2r_pos.le hdet_pos.le, smul_smul,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hcr : c ^ 2 * ((c ^ 2) ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (c ^ 2) r, ← Real.rpow_mul hc2_pos.le]
      have hexp : (r : ℝ) * (-(1 : ℝ) / (r : ℝ)) = -1 := by field_simp [hr0]
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hc2_pos.ne']
    calc ((c ^ 2) ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (Matrix.gram ℝ v).det ^ (-(1 : ℝ) / (r : ℝ)) *
          c ^ 2 * Matrix.gram ℝ v i j
        = (c ^ 2 * ((c ^ 2) ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) *
            ((Matrix.gram ℝ v).det ^ (-(1 : ℝ) / (r : ℝ)) * Matrix.gram ℝ v i j) := by ring
      _ = (Matrix.gram ℝ v).det ^ (-(1 : ℝ) / (r : ℝ)) * Matrix.gram ℝ v i j := by
            rw [hcr, one_mul]
  simp only [gramShape, hnorm]

/-- Base change by `U ∈ GL (Fin r) ℤ` preserves `gramShape`. -/
theorem gramShape_mulVec {r : ℕ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : GL (Fin r) ℤ) {v : Fin r → E} (hv : LinearIndependent ℝ v)
    (hUv : LinearIndependent ℝ (fun i ↦ ∑ j : Fin r,
      ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) • v j)) :
    gramShape hr hUv = gramShape hr hv := by
  let Ug : GL (Fin r) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) U
  have hdetU : |((Ug : Matrix (Fin r) (Fin r) ℝ).det)| = 1 :=
    NormPosDefMatrix.det_glInt_map_eq_one U
  have hdetU2 : ((Ug : Matrix (Fin r) (Fin r) ℝ).det) ^ 2 = 1 := by
    rw [← sq_abs, hdetU, one_pow]
  have hnorm : gramNormPosDef hr hUv = U • gramNormPosDef hr hv := by
    ext i j
    dsimp only [gramNormPosDef, NormPosDefMatrix.smul_mat]
    have hGr : Matrix.gram ℝ (fun i ↦ ∑ j : Fin r,
        ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) • v j) =
        (Ug : Matrix (Fin r) (Fin r) ℝ) * Matrix.gram ℝ v *
          (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
      have hu : ∀ a b : Fin r, ((U : Matrix (Fin r) (Fin r) ℤ) a b : ℝ) =
          (Ug : Matrix (Fin r) (Fin r) ℝ) a b := fun _ _ ↦ rfl
      simp_rw [hu]; exact gram_mulVec (Ug : Matrix (Fin r) (Fin r) ℝ) v
    have hdet_eq : ((Ug : Matrix (Fin r) (Fin r) ℝ) * Matrix.gram ℝ v *
        (Ug : Matrix (Fin r) (Fin r) ℝ)ᵀ).det = (Matrix.gram ℝ v).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc (Ug : Matrix (Fin r) (Fin r) ℝ).det * (Matrix.gram ℝ v).det *
            (Ug : Matrix (Fin r) (Fin r) ℝ).det
          = ((Ug : Matrix (Fin r) (Fin r) ℝ).det ^ 2) * (Matrix.gram ℝ v).det := by ring
        _ = (Matrix.gram ℝ v).det := by rw [hdetU2, one_mul]
    rw [hGr, hdet_eq, Matrix.mul_smul, Matrix.smul_mul]
  rw [gramShape, gramShape, hnorm]
  congr 1; exact Quotient.sound ⟨U, rfl⟩

/-- If `Gr(v) = s • Gr(w)` for `s > 0`, then `v` and `w` define the same `gramShape`. -/
theorem gramShape_eq_of_gram_eq_smul {r : ℕ} (hr : 0 < r) {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {v : Fin r → E₁} (hv : LinearIndependent ℝ v)
    {w : Fin r → E₂} (hw : LinearIndependent ℝ w)
    {s : ℝ} (hs : 0 < s) (hgram : Matrix.gram ℝ v = s • Matrix.gram ℝ w) :
    gramShape hr hv = gramShape hr hw := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hnorm : gramNormPosDef hr hv = gramNormPosDef hr hw := by
    ext i j
    have hdet_pos : 0 < (Matrix.gram ℝ w).det :=
      (Matrix.posDef_gram_of_linearIndependent hw).det_pos
    have hsr_pos : 0 < s ^ r := pow_pos hs r
    change ((gramNormPosDef hr hv).mat) i j = ((gramNormPosDef hr hw).mat) i j
    dsimp only [gramNormPosDef]
    rw [hgram, Matrix.det_smul, Fintype.card_fin, Real.mul_rpow hsr_pos.le hdet_pos.le, smul_smul,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hsr : s * (s ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) = 1 := by
      rw [← Real.rpow_natCast s r, ← Real.rpow_mul hs.le]
      have hexp : (r : ℝ) * (-(1 : ℝ) / (r : ℝ)) = -1 := by field_simp [hr0]
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ hs.ne']
    calc (s ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ)) * (Matrix.gram ℝ w).det ^ (-(1 : ℝ) / (r : ℝ)) * s *
          Matrix.gram ℝ w i j
        = (s * (s ^ r : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) *
            ((Matrix.gram ℝ w).det ^ (-(1 : ℝ) / (r : ℝ)) * Matrix.gram ℝ w i j) := by ring
      _ = (Matrix.gram ℝ w).det ^ (-(1 : ℝ) / (r : ℝ)) * Matrix.gram ℝ w i j := by
            rw [hsr, one_mul]
  simp only [gramShape, hnorm]

/-! ### Part 4: Rank-2 upper half-plane bijection and rank-3 Minkowski inequalities -/

/-- Explicit bijection `NormPosDefMatrix 2 ≃ ℍ` (`UpperHalfPlane`), sending
`![![a, b], ![b, c]]` (`a > 0, ac - b^2 = 1`) to `b/c + i √(a/c - (b/c)^2)` (`= (b + i)/c`) and
`z = x + i y` to `![![y + y⁻¹ * x^2, y⁻¹ * x], ![y⁻¹ * x, y⁻¹]]`. -/
noncomputable def normPosDefTwoEquivUpperHalfPlane : NormPosDefMatrix 2 ≃ ℍ where
  toFun Y :=
    let a := Y.mat 0 0
    let b := Y.mat 0 1
    let c := Y.mat 1 1
    have hc : 0 < c := Y.posDef.diag_pos
    have hsym : Y.mat 1 0 = b := by simpa using congrFun (congrFun Y.transpose_eq 0) 1
    have hdet : a * c - b * b = 1 := by
      have hd := Y.det_eq_one
      rw [Matrix.det_fin_two, hsym] at hd
      exact hd
    have him : 0 < Real.sqrt (a / c - (b / c) ^ 2) := by
      apply Real.sqrt_pos.mpr
      have hdiff : a / c - (b / c) ^ 2 = 1 / c ^ 2 := by
        field_simp [hc.ne']
        linarith [hdet]
      rw [hdiff]
      positivity
    ⟨⟨b / c, Real.sqrt (a / c - (b / c) ^ 2)⟩, him⟩
  invFun z :=
    let x := z.re
    let y := z.im
    have hy : 0 < y := z.im_pos
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![y + y⁻¹ * x ^ 2, y⁻¹ * x], ![y⁻¹ * x, y⁻¹]]
    have hpos : M.PosDef := by
      let B : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![Real.sqrt y, x / Real.sqrt y], ![0, 1 / Real.sqrt y]]
      have hMB : M = B * Bᵀ := by
        have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
        have hne : Real.sqrt y ≠ 0 := Real.sqrt_ne_zero'.mpr hy
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [M, B, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Fin.sum_univ_two]
        · simp; field_simp [hne]; rw [show √y ^ 4 = (√y ^ 2) ^ 2 by ring, hsq]; ring
        · simp; field_simp [hne]; rw [hsq]; ring
        · simp; field_simp [hne]; rw [hsq]; ring
        · simp; field_simp [hne]; rw [hsq]
      have hinj : Function.Injective B.vecMul := by
        have hdetB : B.det ≠ 0 := by
          simp [B, Matrix.det_fin_two, Real.sqrt_ne_zero'.mpr hy]
        let U : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero B hdetB
        intro u v huv
        have hU : (U : Matrix (Fin 2) (Fin 2) ℝ) = B := rfl
        have h := congrArg (· ᵥ* ((U⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) huv
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← hU] at h
        change u ᵥ* ((U * U⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
            v ᵥ* ((U * U⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) at h
        simpa using h
      rw [hMB]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.mul_conjTranspose_self B hinj
    have hdet : M.det = 1 := by
      simp [M, Matrix.det_fin_two]
      field_simp [hy.ne']
      ring
    ⟨M, hpos, hdet⟩
  left_inv Y := by
    let a := Y.mat 0 0
    let b := Y.mat 0 1
    let c := Y.mat 1 1
    have hc : 0 < c := Y.posDef.diag_pos
    have hsym : Y.mat 1 0 = b := by simpa using congrFun (congrFun Y.transpose_eq 0) 1
    have hdet : a * c - b * b = 1 := by
      have hd := Y.det_eq_one
      rw [Matrix.det_fin_two, hsym] at hd
      exact hd
    have hsqrt : Real.sqrt (a / c - (b / c) ^ 2) = c⁻¹ := by
      have hdiff : a / c - (b / c) ^ 2 = (c⁻¹) ^ 2 := by
        field_simp [hc.ne']
        linarith [hdet]
      rw [hdiff, Real.sqrt_sq (inv_nonneg.mpr hc.le)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, UpperHalfPlane.coe_mk]
    · simp only [Matrix.of_apply]
      change Real.sqrt (a / c - (b / c) ^ 2) +
          (Real.sqrt (a / c - (b / c) ^ 2))⁻¹ * (b / c) ^ 2 = a
      rw [hsqrt, inv_inv]
      field_simp [hc.ne']
      linarith [hdet]
    · simp only [Matrix.of_apply]
      change (Real.sqrt (a / c - (b / c) ^ 2))⁻¹ * (b / c) = b
      rw [hsqrt, inv_inv]
      field_simp [hc.ne']
    · simp only [Matrix.of_apply]
      change (Real.sqrt (a / c - (b / c) ^ 2))⁻¹ * (b / c) = Y.mat 1 0
      rw [hsqrt, inv_inv, hsym]
      field_simp [hc.ne']
    · simp only [Matrix.of_apply]
      change (Real.sqrt (a / c - (b / c) ^ 2))⁻¹ = c
      rw [hsqrt, inv_inv]
  right_inv z := by
    apply UpperHalfPlane.ext_re_im
    · have hy : z.im ≠ 0 := z.im_ne_zero
      simp only [UpperHalfPlane.mk_re, Matrix.of_apply]
      change z.im⁻¹ * z.re / z.im⁻¹ = z.re
      field_simp [hy]
    · have hy : 0 < z.im := z.im_pos
      have hdiff : (z.im + z.im⁻¹ * z.re ^ 2) / z.im⁻¹ - (z.im⁻¹ * z.re / z.im⁻¹) ^ 2 =
          z.im ^ 2 := by
        field_simp [hy.ne']
        ring
      simp only [UpperHalfPlane.mk_im, Matrix.of_apply]
      change Real.sqrt ((z.im + z.im⁻¹ * z.re ^ 2) / z.im⁻¹ - (z.im⁻¹ * z.re / z.im⁻¹) ^ 2) =
        z.im
      rw [hdiff, Real.sqrt_sq hy.le]

/-- Rank-3 Iwasawa symmetric factorization `Uᵀ diag(y₁, y₂, y₃) U` with upper-triangular `U`
having off-diagonal entries `x₁, x₂, x₃`. -/
def iwasawaMat3 (x₁ x₂ x₃ y₁ y₂ y₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, x₁, x₂], ![0, 1, x₃], ![0, 0, 1]]
  Uᵀ * Matrix.diagonal ![y₁, y₂, y₃] * U

/-- Minkowski reduction inequalities for a rank-3 matrix `Y : NormPosDefMatrix 3`. -/
def IsMinkowskiReduced3 (Y : NormPosDefMatrix 3) : Prop :=
  Y.mat 0 0 ≤ Y.mat 1 1 ∧ Y.mat 1 1 ≤ Y.mat 2 2 ∧
  0 ≤ Y.mat 0 1 ∧ Y.mat 0 1 ≤ Y.mat 0 0 / 2 ∧
  0 ≤ Y.mat 1 2 ∧ Y.mat 1 2 ≤ Y.mat 1 1 / 2 ∧
  |Y.mat 0 2| ≤ Y.mat 0 0 / 2 ∧
  ∀ e : Fin 3 → ℝ, (∀ i, e i = 1 ∨ e i = -1) →
    Y.mat 2 2 ≤ e ⬝ᵥ (Y.mat *ᵥ e)

/-- Derivation of `(FD1)` and `(FD2)` Iwasawa inequalities (`0 ≤ x₁ ≤ 1/2`, `|x₂| ≤ 1/2`,
`0 ≤ y₁ x₁ x₂ + y₂ x₃ ≤ (y₁ x₁² + y₂)/2`, `-(1/4) y₁ / y₂ ≤ x₃ ≤ 1/2 + (3/8) y₁ / y₂`) for any
Minkowski-reduced matrix in `iwasawaMat3` coordinates. -/
theorem iwasawaReduced3_fd {Y : NormPosDefMatrix 3} (hred : IsMinkowskiReduced3 Y)
    {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (_hy₃ : 0 < y₃)
    (hY : Y.mat = iwasawaMat3 x₁ x₂ x₃ y₁ y₂ y₃) :
    0 ≤ x₁ ∧ x₁ ≤ 1 / 2 ∧
    |x₂| ≤ 1 / 2 ∧
    0 ≤ y₁ * x₁ * x₂ + y₂ * x₃ ∧ y₁ * x₁ * x₂ + y₂ * x₃ ≤ (y₁ * x₁ ^ 2 + y₂) / 2 ∧
    -(1 / 4 : ℝ) * (y₁ / y₂) ≤ x₃ ∧ x₃ ≤ 1 / 2 + (3 / 8 : ℝ) * (y₁ / y₂) := by
  rcases hred with ⟨_, _, hy01_0, hy01_hi, hy12_0, hy12_hi, hy02_abs, _⟩
  have he00 : Y.mat 0 0 = y₁ := by
    rw [hY]; simp [iwasawaMat3, Matrix.mul_apply, Fin.sum_univ_three]
  have he01 : Y.mat 0 1 = y₁ * x₁ := by
    rw [hY]; simp [iwasawaMat3, Matrix.mul_apply, Fin.sum_univ_three]
  have he02 : Y.mat 0 2 = y₁ * x₂ := by
    rw [hY]; simp [iwasawaMat3, Matrix.mul_apply, Fin.sum_univ_three]
  have he11 : Y.mat 1 1 = y₁ * x₁ ^ 2 + y₂ := by
    rw [hY]; simp [iwasawaMat3, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have he12 : Y.mat 1 2 = y₁ * x₁ * x₂ + y₂ * x₃ := by
    rw [hY, iwasawaMat3]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have h01 : ((0 : Fin 3) = 1) = False := propext ⟨by decide, False.elim⟩
    have h02 : ((0 : Fin 3) = 2) = False := propext ⟨by decide, False.elim⟩
    have h10 : ((1 : Fin 3) = 0) = False := propext ⟨by decide, False.elim⟩
    have h12 : ((1 : Fin 3) = 2) = False := propext ⟨by decide, False.elim⟩
    simp only [h01, h02, h10, h12, ↓reduceIte]
    ring
  have hy01_0' : 0 ≤ y₁ * x₁ := he01 ▸ hy01_0
  have hy01_hi' : y₁ * x₁ ≤ y₁ / 2 := by linarith [he00, he01, hy01_hi]
  have hy02_abs' : |y₁ * x₂| ≤ y₁ / 2 := by rwa [he02, he00] at hy02_abs
  have hy12_0' : 0 ≤ y₁ * x₁ * x₂ + y₂ * x₃ := he12 ▸ hy12_0
  have hy12_hi' : y₁ * x₁ * x₂ + y₂ * x₃ ≤ (y₁ * x₁ ^ 2 + y₂) / 2 := by
    linarith [he11, he12, hy12_hi]
  have hx₁0 : 0 ≤ x₁ := nonneg_of_mul_nonneg_right hy01_0' hy₁
  have hx₁hi : x₁ ≤ 1 / 2 := (mul_le_mul_iff_right₀ hy₁).mp (by linarith)
  have hx₂abs : |x₂| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hy₁] at hy02_abs'
    exact (mul_le_mul_iff_right₀ hy₁).mp (by linarith)
  have hx₂_bounds : -(1 / 2) ≤ x₂ ∧ x₂ ≤ 1 / 2 := abs_le.mp hx₂abs
  have hx₁x₂_lo : -(1 / 4 : ℝ) ≤ x₁ * x₂ := by nlinarith [hx₁0, hx₁hi, hx₂_bounds.1, hx₂_bounds.2]
  have hx₁x₂_hi : x₁ * x₂ ≤ 1 / 4 := by nlinarith [hx₁0, hx₁hi, hx₂_bounds.1, hx₂_bounds.2]
  have hx₃_lo : -(1 / 4 : ℝ) * (y₁ / y₂) ≤ x₃ := by
    have h1 : y₂ * x₃ ≥ -y₁ * (x₁ * x₂) := by linarith
    have h2 : -y₁ * (x₁ * x₂) ≥ -(1 / 4 : ℝ) * y₁ := by nlinarith [hy₁, hx₁x₂_hi]
    have h3 : -(1 / 4 : ℝ) * y₁ ≤ y₂ * x₃ := by linarith
    calc -(1 / 4 : ℝ) * (y₁ / y₂) = (-(1 / 4 : ℝ) * y₁) / y₂ := by ring
      _ ≤ (y₂ * x₃) / y₂ := div_le_div_of_nonneg_right h3 hy₂.le
      _ = x₃ := by field_simp [hy₂.ne']
  have hx₃_hi : x₃ ≤ 1 / 2 + (3 / 8 : ℝ) * (y₁ / y₂) := by
    have hx₁_sq : x₁ ^ 2 ≤ 1 / 4 := by nlinarith [hx₁0, hx₁hi]
    have h1 : y₂ * x₃ ≤ y₁ * (x₁ ^ 2 / 2 - x₁ * x₂) + y₂ / 2 := by linarith
    have h2 : x₁ ^ 2 / 2 - x₁ * x₂ ≤ 3 / 8 := by linarith [hx₁_sq, hx₁x₂_lo]
    have h3 : y₂ * x₃ ≤ (3 / 8 : ℝ) * y₁ + y₂ / 2 := by nlinarith [hy₁, h1, h2]
    calc x₃ = (y₂ * x₃) / y₂ := by field_simp [hy₂.ne']
      _ ≤ ((3 / 8 : ℝ) * y₁ + y₂ / 2) / y₂ := div_le_div_of_nonneg_right h3 hy₂.le
      _ = 1 / 2 + (3 / 8 : ℝ) * (y₁ / y₂) := by field_simp [hy₂.ne']; ring
  exact ⟨hx₁0, hx₁hi, hx₂abs, hy12_0', hy12_hi', hx₃_lo, hx₃_hi⟩

/-! ### Part 5: Trace-zero lattice and `NumberField.shape K` -/

section FieldShape

variable (K : Type*) [Field K] [NumberField K]

/-- The trace-zero projection `α ↦ [K : ℚ] • α - Tr(α) • 1` on `𝓞 K`. -/
@[expose] noncomputable def traceZeroMap : 𝓞 K →ₗ[ℤ] 𝓞 K :=
  (Module.finrank ℚ K : ℤ) • LinearMap.id -
    (Algebra.trace ℤ (𝓞 K)).smulRight (1 : 𝓞 K)

theorem traceZeroMap_apply (x : 𝓞 K) :
    traceZeroMap K x =
      (Module.finrank ℚ K : ℤ) • x - (Algebra.trace ℤ (𝓞 K) x) • (1 : 𝓞 K) :=
  rfl

private lemma trace_int_one_eq_finrank :
    Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = (Module.finrank ℚ K : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have h1 : (((1 : 𝓞 K) : K)) = algebraMap ℚ K 1 := by simp
  rw [Algebra.coe_trace_int, h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  norm_cast

@[simp]
theorem traceZeroMap_one : traceZeroMap K 1 = 0 := by
  simp only [traceZeroMap_apply, trace_int_one_eq_finrank, sub_self]

/-- The trace-zero submodule `𝓞_K^⊥ = range (traceZeroMap K) ≤ 𝓞 K`. -/
@[expose] noncomputable def traceZeroSubmodule : Submodule ℤ (𝓞 K) :=
  LinearMap.range (traceZeroMap K)

theorem mem_traceZeroSubmodule_iff (y : 𝓞 K) :
    y ∈ traceZeroSubmodule K ↔ ∃ x : 𝓞 K, traceZeroMap K x = y :=
  Iff.rfl

theorem trace_eq_zero_of_mem_traceZeroSubmodule {y : 𝓞 K} (hy : y ∈ traceZeroSubmodule K) :
    Algebra.trace ℤ (𝓞 K) y = 0 := by
  obtain ⟨x, rfl⟩ := hy
  simp only [traceZeroMap_apply, map_sub, map_smul, smul_eq_mul]
  rw [trace_int_one_eq_finrank, mul_comm, sub_self]

/-- Given a `ℤ`-basis `b : Fin (r + 1) → 𝓞 K` with `b 0 = 1`, the images
`i ↦ traceZeroMap K (b i.succ)` form a `ℤ`-basis of `traceZeroSubmodule K`. -/
noncomputable def traceZeroBasisOfBasis {r : ℕ} (b : Module.Basis (Fin (r + 1)) ℤ (𝓞 K))
    (hb0 : b 0 = 1) : Module.Basis (Fin r) ℤ (traceZeroSubmodule K) := by
  have hfin : Module.finrank ℚ K = r + 1 := by
    have hcard : Module.finrank ℤ (𝓞 K) = r + 1 := by
      simpa using Module.finrank_eq_card_basis b
    rw [← RingOfIntegers.rank K, hcard]
  refine Module.Basis.mk
    (v := fun i : Fin r ↦ ⟨traceZeroMap K (b i.succ), ⟨b i.succ, rfl⟩⟩) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (∑ j : Fin r, c j • traceZeroMap K (b j.succ)) = 0 := by
      have := congrArg Subtype.val hc; simpa using this
    have hcomb : traceZeroMap K (∑ j : Fin r, c j • b j.succ) = 0 := by
      rw [map_sum]; simpa only [map_smul] using hsum
    simp only [traceZeroMap_apply, hfin, sub_eq_zero] at hcomb
    have hsum_eq : (∑ j : Fin r, (((r + 1 : ℕ) : ℤ) * c j) • b j.succ) =
        (Algebra.trace ℤ (𝓞 K) (∑ j : Fin r, c j • b j.succ)) • b 0 := by
      rw [hb0]
      calc ∑ j : Fin r, (((r + 1 : ℕ) : ℤ) * c j) • b j.succ
            = ∑ j : Fin r, ((r + 1 : ℕ) : ℤ) • (c j • b j.succ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← smul_smul]
        _ = ((r + 1 : ℕ) : ℤ) • ∑ j : Fin r, c j • b j.succ := (Finset.smul_sum).symm
        _ = (Algebra.trace ℤ (𝓞 K) (∑ j : Fin r, c j • b j.succ)) • (1 : 𝓞 K) := hcomb
    have hlin := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    let w : Fin (r + 1) → ℤ :=
      Fin.cons (-Algebra.trace ℤ (𝓞 K) (∑ j : Fin r, c j • b j.succ))
        (fun j : Fin r ↦ ((r + 1 : ℕ) : ℤ) * c j)
    have hw : ∑ k : Fin (r + 1), w k • b k = 0 := by
      rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ, neg_smul]
      rw [hsum_eq, neg_add_cancel]
    have hi0 := hlin w hw i.succ
    simp only [w, Fin.cons_succ] at hi0
    exact (mul_eq_zero.mp hi0).resolve_left (by positivity)
  · rintro ⟨y, ⟨x, rfl⟩⟩ _
    have hx_mem : x ∈ Submodule.span ℤ (Set.range b) := b.span_eq ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_mem
    have hy_eq : traceZeroMap K x = ∑ j : Fin r, c j.succ • traceZeroMap K (b j.succ) := by
      rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_succ, map_add, map_smul,
        hb0, traceZeroMap_one, smul_zero, zero_add, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    refine Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨Finsupp.onFinset Finset.univ
      (fun j ↦ c j.succ) (fun _ _ ↦ Finset.mem_univ _), ?_⟩
    apply Subtype.ext; rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [hy_eq]

/-- Canonical Minkowski Euclidean embedding `K → EuclideanSpace ℂ (K →+* ℂ)` via
`x ↦ WithLp.toLp 2 (NumberField.canonicalEmbedding K x)`. -/
@[expose] noncomputable def canonicalEuclidean (x : K) : EuclideanSpace ℂ (K →+* ℂ) :=
  WithLp.toLp 2 (NumberField.canonicalEmbedding K x)

/-- Real-valued Euclidean inner product on `EuclideanSpace ℂ (K →+* ℂ)` restricted along
`canonicalEuclidean`: `⟪j x, j y⟫_ℝ = ∑ σ, (σ x * star (σ y)).re`. -/
theorem inner_canonicalEuclidean (x y : K) :
    ⟪canonicalEuclidean K x, canonicalEuclidean K y⟫_ℝ =
      ∑ σ : K →+* ℂ, (σ x * star (σ y)).re := by
  rw [canonicalEuclidean, canonicalEuclidean, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [NumberField.canonicalEmbedding.apply_at, Complex.inner]
  rw [← Complex.conj_re (σ y * starRingEnd ℂ (σ x)), map_mul]
  simp [mul_comm]

/-- Inner product with `j 1` equals the field trace: `⟪j 1, j x⟫_ℝ = Algebra.trace ℚ K x`. -/
theorem inner_canonicalEuclidean_one (x : K) :
    ⟪canonicalEuclidean K 1, canonicalEuclidean K x⟫_ℝ = (Algebra.trace ℚ K x : ℝ) := by
  rw [inner_canonicalEuclidean]
  have htr : (((Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) = ∑ σ : K →+* ℂ, σ x := by
    have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := x)
    have heq : (((Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) =
        algebraMap ℚ ℂ (Algebra.trace ℚ K x) := by norm_cast
    rw [heq, h]
    refine Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ).symm _ _ fun σ ↦ ?_
    rfl
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [map_one]

/-- Every element of `traceZeroSubmodule K` maps into the orthogonal complement of `j 1`. -/
theorem inner_canonicalEuclidean_one_of_mem_traceZero {y : 𝓞 K} (hy : y ∈ traceZeroSubmodule K) :
    ⟪canonicalEuclidean K 1, canonicalEuclidean K (y : K)⟫_ℝ = 0 := by
  rw [inner_canonicalEuclidean_one, ← Algebra.coe_trace_int,
    trace_eq_zero_of_mem_traceZeroSubmodule K hy]
  simp

/-- `ℝ`-linear independence of the canonical Euclidean images of any `ℚ`-linearly independent
family in `K`. -/
theorem linearIndependent_canonicalEuclidean_of_rat {ι : Type*} [Finite ι] {v : ι → K}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i ↦ canonicalEuclidean K (v i)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hlat : LinearIndependent ℝ (fun j ↦ canonicalEmbedding K (integralBasis K j : K)) := by
    have hC := (canonicalEmbedding.latticeBasis K).linearIndependent
    have hR := hC.restrict_scalars (R := ℝ) (by
      intro a b hab
      exact Complex.ofReal_injective (by simpa [Algebra.smul_def] using hab))
    have hfun : (⇑(canonicalEmbedding.latticeBasis K)) =
        fun j ↦ canonicalEmbedding K (integralBasis K j : K) := by
      funext j; exact canonicalEmbedding.latticeBasis_apply K j
    rwa [hfun] at hR
  have hv_rat : ∀ i, ∃ q : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℚ,
      v i = ∑ j, q j • (integralBasis K j : K) := by
    intro i
    have hmem : v i ∈ Submodule.span ℚ (Set.range (fun j ↦ (integralBasis K j : K))) :=
      (integralBasis K).span_eq ▸ Submodule.mem_top
    obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    exact ⟨fun j ↦ f j, by rw [← hf, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]⟩
  choose q hq using hv_rat
  have hcomb_L : ∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      (∑ i : ι, c i * (q i j : ℝ)) • canonicalEmbedding K (integralBasis K j : K) = 0 := by
    have hof : ∑ i : ι, c i • canonicalEmbedding K (v i) = 0 := by
      have := congrArg WithLp.ofLp hc; simpa [canonicalEuclidean] using this
    calc ∑ j, (∑ i, c i * (q i j : ℝ)) • canonicalEmbedding K (integralBasis K j : K)
        = ∑ i, c i • ∑ j, (q i j : ℝ) • canonicalEmbedding K (integralBasis K j : K) := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
      _ = ∑ i, c i • canonicalEmbedding K (v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; ext σ
            have hq' := congrArg (fun x : K ↦ σ x) (hq i)
            simp only [map_sum, Algebra.smul_def, map_mul, Finset.sum_apply,
              NumberField.canonicalEmbedding.apply_at] at hq' ⊢
            rw [hq']
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcast : ((q i j : ℝ) : ℂ) = σ (algebraMap ℚ K (q i j)) := by
              rw [show σ (algebraMap ℚ K (q i j)) = (σ.comp (algebraMap ℚ K)) (q i j) by rfl,
                eq_ratCast (σ.comp (algebraMap ℚ K)) (q i j)]
              norm_cast
            rw [← hcast]; rfl
      _ = 0 := hof
  have hj0 : ∀ j, ∑ i : ι, c i * (q i j : ℝ) = 0 :=
    (Fintype.linearIndependent_iff.mp hlat) _ hcomb_L
  have hdual : ∀ i₀ : ι, ∃ f : K →ₗ[ℚ] ℚ, ∀ i : ι, f (v i) = if i = i₀ then 1 else 0 := by
    intro i₀
    let S : Submodule ℚ K := Submodule.span ℚ (Set.range v)
    let bS : Module.Basis ι ℚ S := Module.Basis.span hv
    let g : S →ₗ[ℚ] ℚ := bS.coord i₀
    obtain ⟨f, hf⟩ := g.exists_extend
    refine ⟨f, fun i ↦ ?_⟩
    have hvi : (⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ : S) = bS i :=
      (Module.Basis.span_apply hv i).symm
    calc f (v i) = f (Submodule.subtype S ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩) := rfl
      _ = g ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
            simpa using LinearMap.congr_fun hf ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      _ = bS.coord i₀ (bS i) := by rw [hvi]
      _ = if i = i₀ then 1 else 0 := by
            rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
            simp only [eq_comm (a := i₀)]
  intro i₀
  obtain ⟨f, hf⟩ := hdual i₀
  have hsum_f : ∀ i : ι, (f (v i) : ℝ) = ∑ j, (q i j : ℝ) * (f (integralBasis K j : K) : ℝ) := by
    intro i; have h1 := congrArg f (hq i)
    simp only [map_sum, map_smul, smul_eq_mul] at h1; push_cast [h1]; rfl
  calc c i₀ = ∑ i, c i * (if i = i₀ then (1 : ℝ) else 0) := by simp
    _ = ∑ i, c i * (f (v i) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hf i]; split_ifs <;> simp
    _ = ∑ i, c i * ∑ j, (q i j : ℝ) * (f (integralBasis K j : K) : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hsum_f i]
    _ = ∑ j, (∑ i, c i * (q i j : ℝ)) * (f (integralBasis K j : K) : ℝ) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = 0 := by simp [hj0]

/-- Any `ℤ`-basis `b` of `traceZeroSubmodule K` has `ℝ`-linearly independent canonical Euclidean
embedding `i ↦ j (b i : K)`. -/
theorem linearIndependent_canonicalEuclidean_of_traceZeroBasis {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ (traceZeroSubmodule K)) :
    LinearIndependent ℝ (fun i ↦ canonicalEuclidean K ((b i : 𝓞 K) : K)) := by
  classical
  apply linearIndependent_canonicalEuclidean_of_rat
  have hZ := b.linearIndependent
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro q hq
  obtain ⟨d, hd_pos, hd⟩ : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ n : ℤ, q i = (n : ℚ) / d := by
    let D : ℕ := ∏ i : ι, (q i).den
    have hD : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
    refine ⟨D, hD, fun i ↦ ?_⟩
    let D' : ℕ := ∏ j ∈ Finset.univ.erase i, (q j).den
    refine ⟨(q i).num * (D' : ℤ), ?_⟩
    have hD_eq : D = (q i).den * D' := by
      simpa [D, D'] using
        (Finset.mul_prod_erase Finset.univ (fun j ↦ (q j).den) (Finset.mem_univ i)).symm
    rw [hD_eq]; push_cast
    have hq_eq : q i = ((q i).num : ℚ) / ((q i).den : ℚ) := (Rat.num_div_den (q i)).symm
    conv_lhs => rw [hq_eq]
    have hden0 : ((q i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_ne_zero
    have hD'0 : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (q j).den_pos).ne'
    field_simp [hden0, hD'0]
  choose n hn using hd
  have hsum0 : ∑ i : ι, n i • (b i : 𝓞 K) = 0 := by
    apply RingOfIntegers.coe_injective
    simp only [map_sum, map_zsmul, map_zero]
    have hq0 : ∑ i : ι, q i • ((b i : 𝓞 K) : K) = 0 := hq
    have hmul := congrArg ((d : ℚ) • ·) hq0
    rw [smul_zero, Finset.smul_sum] at hmul
    convert hmul using 2 with i _
    rw [smul_smul, hn i]
    have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have heq : (d : ℚ) * ((n i : ℚ) / (d : ℚ)) = (n i : ℚ) := by field_simp [hdQ]
    rw [heq]; norm_cast
  have hsum_sub : ∑ i : ι, n i • b i = 0 := by apply Subtype.ext; simpa using hsum0
  have hn0 := Fintype.linearIndependent_iff.mp hZ n hsum_sub
  intro i; rw [hn i, hn0 i, Int.cast_zero, zero_div]

/-- The rank of `traceZeroSubmodule K` equals `Module.finrank ℚ K - 1`. -/
theorem finrank_traceZeroSubmodule :
    Module.finrank ℤ (traceZeroSubmodule K) = Module.finrank ℚ K - 1 := by
  have hK : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hrank : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K := RingOfIntegers.rank K
  let q := traceZeroMap K
  have hker_pos : 1 ≤ Module.finrank ℤ (LinearMap.ker q) := by
    have h1mem : (1 : 𝓞 K) ∈ LinearMap.ker q := LinearMap.mem_ker.mpr (traceZeroMap_one K)
    let f : ℤ →ₗ[ℤ] LinearMap.ker q :=
      LinearMap.toSpanSingleton ℤ (LinearMap.ker q) ⟨(1 : 𝓞 K), h1mem⟩
    have hinj : Function.Injective f := fun a b hab ↦ by
      have hval := congrArg (fun z : LinearMap.ker q ↦ (z : 𝓞 K)) hab; simpa [f] using hval
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  have hker_le : Module.finrank ℤ (LinearMap.ker q) ≤ 1 := by
    let φ : LinearMap.ker q →ₗ[ℤ] ℤ := (Algebra.trace ℤ (𝓞 K)).comp (LinearMap.ker q).subtype
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ htr; apply Subtype.ext; change x = 0
      rw [LinearMap.mem_ker, traceZeroMap_apply] at hx
      change Algebra.trace ℤ (𝓞 K) x = 0 at htr; rw [htr, zero_smul, sub_zero] at hx
      have hn : ((Module.finrank ℚ K : ℤ) : 𝓞 K) * x = 0 := by simpa [zsmul_eq_mul] using hx
      have hn0 : ((Module.finrank ℚ K : ℤ) : 𝓞 K) ≠ 0 := by
        exact_mod_cast (show (Module.finrank ℚ K : ℤ) ≠ 0 by omega)
      exact (mul_eq_zero.mp hn).resolve_left hn0
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  have hker_eq : Module.finrank ℤ (LinearMap.ker q) = 1 := le_antisymm hker_le hker_pos
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.ker q)
  have hquot : Module.finrank ℤ (𝓞 K ⧸ LinearMap.ker q) = Module.finrank ℤ (traceZeroSubmodule K) :=
    q.quotKerEquivRange.finrank_eq
  rw [hquot, hker_eq, hrank] at hadd; omega

/-- The canonical shape `NumberField.shape K : ShapeSpace (Module.finrank ℚ K - 1)` of a number
field `K`, defined via the trace-zero lattice `j(𝓞_K^⊥)` whenever `1 < Module.finrank ℚ K`. -/
noncomputable def shape : ShapeSpace (Module.finrank ℚ K - 1) :=
  if hr : 1 < Module.finrank ℚ K then
    let b := Module.Free.chooseBasis ℤ (traceZeroSubmodule K)
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (traceZeroSubmodule K)) =
        Module.finrank ℚ K - 1 := by
      rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_traceZeroSubmodule K]
    gramShape (by omega)
      (linearIndependent_canonicalEuclidean_of_traceZeroBasis K
        (b.reindex (Fintype.equivFinOfCardEq hcard)))
  else
    ShapeSpace.mk 1

/-- Any `ℤ`-basis `b : Module.Basis (Fin r) ℤ (traceZeroSubmodule K)` (where
`r = Module.finrank ℚ K - 1 > 0`) computes `NumberField.shape K` via `gramShape`. -/
theorem shape_eq_gramShape_of_basis {hr : 1 < Module.finrank ℚ K}
    (b : Module.Basis (Fin (Module.finrank ℚ K - 1)) ℤ (traceZeroSubmodule K)) :
    shape K =
      gramShape (by omega) (linearIndependent_canonicalEuclidean_of_traceZeroBasis K b) := by
  rw [shape, dite_eq_left_of_eq_true (eq_true hr)]
  let r := Module.finrank ℚ K - 1
  have hrpos : 0 < r := by omega
  let b₀ := Module.Free.chooseBasis ℤ (traceZeroSubmodule K)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (traceZeroSubmodule K)) = r := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_traceZeroSubmodule K]
  let b₁ : Module.Basis (Fin r) ℤ (traceZeroSubmodule K) :=
    b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let M : Matrix (Fin r) (Fin r) ℤ := (b.toMatrix b₁)ᵀ
  let N : Matrix (Fin r) (Fin r) ℤ := (b₁.toMatrix b)ᵀ
  have hMN : M * N = 1 := by
    dsimp [M, N]; rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix,
      Module.Basis.toMatrix_self, Matrix.transpose_one]
  have hNM : N * M = 1 := by
    dsimp [M, N]; rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix,
      Module.Basis.toMatrix_self, Matrix.transpose_one]
  let U : GL (Fin r) ℤ := ⟨M, N, hMN, hNM⟩
  have hvec : (fun i : Fin r ↦ canonicalEuclidean K ((b₁ i : 𝓞 K) : K)) =
      (fun i : Fin r ↦ ∑ j : Fin r,
        ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) • canonicalEuclidean K ((b j : 𝓞 K) : K)) := by
    funext i
    have hrep : b₁ i = ∑ j : Fin r, ((U : Matrix (Fin r) (Fin r) ℤ) i j) • b j :=
      (b.sum_toMatrix_smul_self (j := i) (v := b₁)).symm
    have hcoe : ((b₁ i : 𝓞 K) : K) =
        ∑ j : Fin r, ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℚ) • ((b j : 𝓞 K) : K) := by
      have hv := congrArg (fun z : traceZeroSubmodule K ↦ (z : 𝓞 K)) hrep
      rw [Submodule.coe_sum] at hv
      have hv' := congrArg (algebraMap (𝓞 K) K) hv
      change ((b₁ i : 𝓞 K) : K) = algebraMap (𝓞 K) K
        (∑ j : Fin r, ((U : Matrix (Fin r) (Fin r) ℤ) i j • (b j : 𝓞 K))) at hv'
      rw [hv', map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def, map_intCast]
    ext σ
    have hσ := congrArg (fun x : K ↦ σ x) hcoe
    simp only [canonicalEuclidean, map_sum, NumberField.canonicalEmbedding.apply_at] at hσ ⊢
    change σ ((b₁ i : 𝓞 K) : K) = (∑ j : Fin r, ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) •
      WithLp.toLp 2 (NumberField.canonicalEmbedding K ((b j : 𝓞 K) : K))) σ
    rw [hσ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      NumberField.canonicalEmbedding.apply_at]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, map_mul, Complex.real_smul,
      show σ (algebraMap ℚ K ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℚ)) =
        (σ.comp (algebraMap ℚ K)) ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℚ) by rfl,
      eq_ratCast]
    norm_cast
  have hUv : LinearIndependent ℝ (fun i : Fin r ↦ ∑ j : Fin r,
      ((U : Matrix (Fin r) (Fin r) ℤ) i j : ℝ) • canonicalEuclidean K ((b j : 𝓞 K) : K)) := by
    rw [← hvec]; exact linearIndependent_canonicalEuclidean_of_traceZeroBasis K b₁
  have hgr : gramShape hrpos hUv =
      gramShape hrpos (linearIndependent_canonicalEuclidean_of_traceZeroBasis K b) :=
    gramShape_mulVec hrpos U (linearIndependent_canonicalEuclidean_of_traceZeroBasis K b) hUv
  have hcong : gramShape hrpos (linearIndependent_canonicalEuclidean_of_traceZeroBasis K b₁) =
      gramShape hrpos hUv := by
    simp only [gramShape]; congr 1; apply Quotient.sound
    exact ⟨1, by ext i j; simp [gramNormPosDef, hvec]⟩
  exact hcong.trans hgr

/-- Any integral basis `{1, α₁, ..., α_r}` of `𝓞 K` gives `NumberField.shape K` via the
`gramShape` of `j (traceZeroMap K α_i)`. -/
theorem shape_eq_gramShape_of_integralBasis {hr : 1 < Module.finrank ℚ K}
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K))
    (hb0 : b ⟨0, Nat.zero_lt_of_lt hr⟩ = 1) :
    shape K =
      let b' : Module.Basis (Fin (Module.finrank ℚ K - 1)) ℤ (traceZeroSubmodule K) :=
        traceZeroBasisOfBasis K (b.reindex (finCongr (by omega))) (by
          rw [Module.Basis.reindex_apply]
          convert hb0 using 2
          ext; simp)
      gramShape (by omega) (linearIndependent_canonicalEuclidean_of_traceZeroBasis K b') := by
  let b_re : Module.Basis (Fin (Module.finrank ℚ K - 1 + 1)) ℤ (𝓞 K) :=
    b.reindex (finCongr (by omega))
  have hb0' : b_re 0 = 1 := by
    dsimp [b_re]
    rw [Module.Basis.reindex_apply]
    convert hb0 using 2
    ext; simp
  exact shape_eq_gramShape_of_basis K (hr := hr) (traceZeroBasisOfBasis K b_re hb0')

end FieldShape

section IsoInvariant

private lemma shapeSpace_cast_gramShape {n m : ℕ} (hn : 1 < n) (h : n = m)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {v₁ : Fin (n - 1) → E₁} (hv₁ : LinearIndependent ℝ v₁)
    {v₂ : Fin (m - 1) → E₂} (hv₂ : LinearIndependent ℝ v₂)
    (hgram : ∀ i j : Fin (n - 1),
      ⟪v₁ i, v₁ j⟫_ℝ = ⟪v₂ (Fin.cast (congrArg (· - 1) h) i),
        v₂ (Fin.cast (congrArg (· - 1) h) j)⟫_ℝ) :
    (congrArg (fun k ↦ ShapeSpace (k - 1)) h) ▸ gramShape (by omega) hv₁ =
      gramShape (by omega) hv₂ := by
  subst h
  refine gramShape_eq_of_gram_eq_smul (by omega) hv₁ hv₂ one_pos ?_
  ext i j; simp only [Matrix.gram_apply, one_smul]; exact hgram i j

private lemma shapeSpace_cast_mk_one {n m : ℕ} (h : n = m) :
    (congrArg (fun k ↦ ShapeSpace (k - 1)) h) ▸ ShapeSpace.mk (1 : GL (Fin (n - 1)) ℝ) =
      ShapeSpace.mk 1 := by
  subst h; rfl

/-- `NumberField.shape` is invariant under field isomorphisms `e : K ≃+* L` (casting along
`Module.finrank ℚ K = Module.finrank ℚ L`). -/
theorem shape_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (e : K ≃+* L) :
    let hfin : Module.finrank ℚ K = Module.finrank ℚ L :=
      (e.toRatAlgEquiv).toLinearEquiv.finrank_eq
    (congrArg (fun n ↦ ShapeSpace (n - 1)) hfin) ▸ shape K = shape L := by
  intro hfin
  by_cases hrK : 1 < Module.finrank ℚ K
  · have hrL : 1 < Module.finrank ℚ L := hfin ▸ hrK
    let eQ : K ≃ₐ[ℚ] L := e.toRatAlgEquiv
    let eO : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e
    have htz_map : ∀ x : 𝓞 K, traceZeroMap L (eO x) = eO (traceZeroMap K x) := by
      intro x; simp only [traceZeroMap_apply, map_sub, map_zsmul, map_one]
      have htr : Algebra.trace ℤ (𝓞 L) (eO x) = Algebra.trace ℤ (𝓞 K) x := by
        apply Int.cast_injective (α := ℚ)
        rw [Algebra.coe_trace_int, Algebra.coe_trace_int]
        exact Algebra.trace_eq_of_algEquiv eQ (x : K)
      rw [htr, hfin]
    have htz_mem : ∀ y : 𝓞 K, y ∈ traceZeroSubmodule K → eO y ∈ traceZeroSubmodule L := by
      rintro y ⟨x, rfl⟩; exact ⟨eO x, htz_map x⟩
    let bK : Module.Basis (Fin (Module.finrank ℚ K - 1)) ℤ (traceZeroSubmodule K) :=
      (Module.Free.chooseBasis ℤ (traceZeroSubmodule K)).reindex (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_chooseBasisIndex, finrank_traceZeroSubmodule K]))
    have hmem_inv : ∀ z : 𝓞 L, z ∈ traceZeroSubmodule L → eO.symm z ∈ traceZeroSubmodule K := by
      rintro z ⟨w, rfl⟩; refine ⟨eO.symm w, ?_⟩
      apply eO.injective; rw [← htz_map, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    let eSub : traceZeroSubmodule K ≃ₗ[ℤ] traceZeroSubmodule L :=
      { toFun := fun y ↦ ⟨eO y.val, htz_mem y.val y.property⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (eO.map_add y₁.val y₂.val)
        map_smul' := fun m y ↦ Subtype.ext (map_zsmul eO m y.val)
        invFun := fun z ↦ ⟨eO.symm z.val, hmem_inv z.val z.property⟩
        left_inv := fun y ↦ Subtype.ext (eO.symm_apply_apply y.val)
        right_inv := fun z ↦ Subtype.ext (eO.apply_symm_apply z.val) }
    let bL : Module.Basis (Fin (Module.finrank ℚ L - 1)) ℤ (traceZeroSubmodule L) :=
      (bK.map eSub).reindex (finCongr (congrArg (· - 1) hfin))
    have hbK_shape := shape_eq_gramShape_of_basis K (hr := hrK) bK
    have hbL_shape := shape_eq_gramShape_of_basis L (hr := hrL) bL
    rw [hbK_shape, hbL_shape]
    refine shapeSpace_cast_gramShape hrK hfin
      (linearIndependent_canonicalEuclidean_of_traceZeroBasis K bK)
      (linearIndependent_canonicalEuclidean_of_traceZeroBasis L bL) fun i j ↦ ?_
    rw [inner_canonicalEuclidean, inner_canonicalEuclidean]
    have hbi : ((bL (Fin.cast (congrArg (· - 1) hfin) i) : 𝓞 L) : L) =
        e ((bK i : 𝓞 K) : K) := by
      simp [bL, eSub, eO, RingOfIntegers.mapRingEquiv_apply]
    have hbj : ((bL (Fin.cast (congrArg (· - 1) hfin) j) : 𝓞 L) : L) =
        e ((bK j : 𝓞 K) : K) := by
      simp [bL, eSub, eO, RingOfIntegers.mapRingEquiv_apply]
    rw [hbi, hbj]
    let φ : (L →+* ℂ) ≃ (K →+* ℂ) :=
      { toFun := fun σ ↦ σ.comp (e : K →+* L)
        invFun := fun τ ↦ τ.comp (e.symm : L →+* K)
        left_inv := fun σ ↦ by ext x; simp
        right_inv := fun τ ↦ by ext x; simp }
    exact (Fintype.sum_equiv φ _ _ fun σ ↦ rfl).symm
  · have hrL : ¬ 1 < Module.finrank ℚ L := by omega
    rw [show shape K = ShapeSpace.mk 1 by
          unfold shape; exact dite_eq_right (fun h ↦ False.elim (hrK h)),
      show shape L = ShapeSpace.mk 1 by
          unfold shape; exact dite_eq_right (fun h ↦ False.elim (hrL h))]
    exact shapeSpace_cast_mk_one hfin

/-- Non-vacuity witness: `ℚ(i)` (`CyclotomicField 4 ℚ`) is a quadratic number field of degree `2`,
so its trace-zero lattice has rank `1`, and `NumberField.shape (CyclotomicField 4 ℚ)` is
defined on a nontrivial genuine number field with `gramShape` matching its `Fin 1` basis. -/
theorem shape_nonvacuous_quadratic :
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 ∧
    Module.finrank ℤ (traceZeroSubmodule (CyclotomicField 4 ℚ)) = 1 ∧
    shape (CyclotomicField 4 ℚ) = ShapeSpace.mk 1 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (K := ℚ) (L := CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  have htz : Module.finrank ℤ (traceZeroSubmodule (CyclotomicField 4 ℚ)) = 1 := by
    rw [finrank_traceZeroSubmodule, hfin]
  refine ⟨hfin, htz, ?_⟩
  have hsub : Subsingleton (ShapeSpace 1) := by
    refine ⟨fun a b ↦ ?_⟩
    induction a using Quotient.inductionOn with
    | h A =>
      induction b using Quotient.inductionOn with
      | h B =>
        apply (shapeSpaceEquivNormPosDefQuotient 1).injective
        apply Quotient.sound
        refine ⟨1, ?_⟩
        ext i j; fin_cases i; fin_cases j
        have h1 : ((1 : GL (Fin 1) ℤ) • normalizeMatrix B).mat = (normalizeMatrix B).mat := by
          rw [one_smul]
        have hlhs : (normalizeMatrix A).mat 0 0 =
            ((1 : GL (Fin 1) ℤ) • normalizeMatrix B).mat 0 0 := by
          rw [h1]
          have hdA := (normalizeMatrix A).det_eq_one
          have hdB := (normalizeMatrix B).det_eq_one
          rw [Matrix.det_unique] at hdA hdB
          exact hdA.trans hdB.symm
        simpa [Fin.ext_iff] using hlhs.symm
  have hdim : Module.finrank ℚ (CyclotomicField 4 ℚ) - 1 = 1 := by omega
  have hsub' : Subsingleton (ShapeSpace (Module.finrank ℚ (CyclotomicField 4 ℚ) - 1)) := by
    rw [hdim]; exact hsub
  exact @Subsingleton.elim (ShapeSpace (Module.finrank ℚ (CyclotomicField 4 ℚ) - 1)) hsub' _ _

end IsoInvariant

end NumberField
