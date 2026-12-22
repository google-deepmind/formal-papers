/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.ProjectiveConic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Planar Projective Homographies, Affine Subgroups, and the Jacobian Determinant

This module develops planar projective homographies on `EuclideanSpace ℝ (Fin 2)` via
homogeneous coordinates `EuclideanGeometry.affineToProj : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℝ)`
and $3 \times 3$ matrices, together with their projective group law, explicit Fréchet derivative,
the projective Jacobian determinant identity $\det D\phi_H(x) = \det(H) / (e_3^\top H x^h)^3$,
and the planar affine subgroup $\mathrm{Aff}(2) \subset \mathrm{GL}_3(K)$ over commutative rings
and fields. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.EuclideanGeometry.perspProj`: perspective projection from homogeneous coordinates
  `Fin 3 → ℝ` to `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.EuclideanGeometry.homographyAction`: projective homography action of a $3 \times 3$
  real matrix on `EuclideanSpace ℝ (Fin 2)` via `EuclideanGeometry.affineToProj`.
* `PaperLib.EuclideanGeometry.homographyJacobianMatrix`: explicit $2 \times 2$ Jacobian matrix of
  `PaperLib.EuclideanGeometry.homographyAction`.
* `PaperLib.EuclideanGeometry.affHomographyMatrix`: matrix embedding of $2 \times 2$ affine maps
  into $3 \times 3$ homographies.

## Main results

* `PaperLib.EuclideanGeometry.perspProj_smul`,
  `PaperLib.EuclideanGeometry.perspProj_affineToProj`,
  `PaperLib.EuclideanGeometry.homographyAction_one`,
  `PaperLib.EuclideanGeometry.homographyAction_smul`,
  `PaperLib.EuclideanGeometry.homographyAction_mul`,
  `PaperLib.EuclideanGeometry.homographyAction_inv_mul`,
  `PaperLib.EuclideanGeometry.homographyAction_mul_inv`: scale invariance, projective group action,
  and inversion laws on the affine chart.
* `PaperLib.EuclideanGeometry.hasFDerivAt_homographyAction`,
  `PaperLib.EuclideanGeometry.differentiableAt_homographyAction`,
  `PaperLib.EuclideanGeometry.continuousAt_homographyAction`,
  `PaperLib.EuclideanGeometry.fderiv_homographyAction`,
  `PaperLib.EuclideanGeometry.det_homographyJacobianMatrix`,
  `PaperLib.EuclideanGeometry.det_fderiv_homographyAction`: exact Fréchet derivative, regularity,
  and Jacobian determinant formula for planar homographies.
* `PaperLib.EuclideanGeometry.affHomographyMatrix_one`,
  `PaperLib.EuclideanGeometry.affHomographyMatrix_mul`,
  `PaperLib.EuclideanGeometry.affHomographyMatrix_row_two`,
  `PaperLib.EuclideanGeometry.det_affHomographyMatrix`,
  `PaperLib.EuclideanGeometry.isUnit_affHomographyMatrix_iff`,
  `PaperLib.EuclideanGeometry.affHomographyMatrix_inv`,
  `PaperLib.EuclideanGeometry.affHomographyMatrix_mulVec_two`,
  `PaperLib.EuclideanGeometry.homographyAction_affHomographyMatrix`,
  `PaperLib.EuclideanGeometry.det_fderiv_homographyAction_affHomographyMatrix`: subgroup closure,
  unit and inverse characterization, affine chart action, and Jacobian determinant specialization.

## References

* M. Berger, *Geometry I*, Universitext, Springer, Berlin, 1987,
  `doi:10.1007/978-3-540-93815-6`.
* Shintaro Shiba, Yoshimitsu Aoki, Guillermo Gallego, *A Fast Geometric Regularizer to Mitigate
  Event Collapse in the Contrast Maximization Framework*, arXiv:2212.07350 (2022) (source
  licensed under CC BY 4.0).

## Tags

projective geometry, homography, perspective projection, Jacobian determinant, affine group
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib

open EuclideanGeometry

namespace EuclideanGeometry

section PerspectiveAndAction

/-- Perspective projection from homogeneous coordinates `Fin 3 → ℝ` to the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`, sending `(v₀, v₁, v₂)` to `(v₀ / v₂, v₁ / v₂)`. -/
noncomputable def perspProj (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0 / v 2, v 1 / v 2]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.perspProj`. -/
theorem perspProj_def (v : Fin 3 → ℝ) :
    perspProj v = WithLp.toLp 2 ![v 0 / v 2, v 1 / v 2] := by rfl

/-- The first coordinate of `perspProj v` is `v 0 / v 2`. -/
@[simp, grind =]
theorem perspProj_apply_zero (v : Fin 3 → ℝ) : perspProj v 0 = v 0 / v 2 := by rfl

/-- The second coordinate of `perspProj v` is `v 1 / v 2`. -/
@[simp, grind =]
theorem perspProj_apply_one (v : Fin 3 → ℝ) : perspProj v 1 = v 1 / v 2 := by rfl

/-- Perspective projection is invariant under nonzero homogeneous rescaling. -/
theorem perspProj_smul {c : ℝ} (hc : c ≠ 0) (v : Fin 3 → ℝ) :
    perspProj (c • v) = perspProj v := by
  ext i
  fin_cases i <;> simp [perspProj, mul_div_mul_left _ _ hc]

/-- Perspective projection is left inverse to `EuclideanGeometry.affineToProj`. -/
@[simp]
theorem perspProj_affineToProj (x : EuclideanSpace ℝ (Fin 2)) :
    perspProj (affineToProj x) = x := by
  ext i
  fin_cases i <;> simp [perspProj]

/-- Projective homography action of a $3 \times 3$ matrix `H` on the affine chart
`EuclideanSpace ℝ (Fin 2)`, defined by $\phi_H(x) = \pi(H x^h)$. -/
noncomputable def homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  perspProj (H *ᵥ affineToProj x)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.homographyAction`. -/
theorem homographyAction_def (H : Matrix (Fin 3) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    homographyAction H x = perspProj (H *ᵥ affineToProj x) := by rfl

/-- The identity matrix acts trivially on the affine chart. -/
@[simp]
theorem homographyAction_one (x : EuclideanSpace ℝ (Fin 2)) :
    homographyAction 1 x = x := by
  simp [homographyAction]

/-- Nonzero scalar multiples of a matrix induce the same projective action. -/
theorem homographyAction_smul {c : ℝ} (hc : c ≠ 0) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    homographyAction (c • H) x = homographyAction H x := by
  rw [homographyAction_def, Matrix.smul_mulVec, perspProj_smul hc, homographyAction_def]

private lemma affineToProj_perspProj {v : Fin 3 → ℝ} (hv : v 2 ≠ 0) :
    affineToProj (perspProj v) = (v 2)⁻¹ • v := by
  ext i
  fin_cases i <;> simp [perspProj, div_eq_inv_mul, inv_mul_cancel₀ hv]

/-- Projective homography action is compatible with matrix multiplication away from the horizon
`(H₁ *ᵥ affineToProj x) 2 = 0`. -/
theorem homographyAction_mul (H₂ H₁ : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (h₁ : (H₁ *ᵥ affineToProj x) 2 ≠ 0) :
    homographyAction (H₂ * H₁) x = homographyAction H₂ (homographyAction H₁ x) := by
  rw [homographyAction_def, homographyAction_def, homographyAction_def,
    affineToProj_perspProj h₁, Matrix.mulVec_smul, perspProj_smul (inv_ne_zero h₁),
    ← Matrix.mulVec_mulVec]

/-- Applying `homographyAction H⁻¹` inverts `homographyAction H` when `(H *ᵥ affineToProj x) 2 ≠ 0`
and `H.det ≠ 0`. -/
theorem homographyAction_inv_mul {H : Matrix (Fin 3) (Fin 3) ℝ} (hdet : H.det ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : (H *ᵥ affineToProj x) 2 ≠ 0) :
    homographyAction H⁻¹ (homographyAction H x) = x := by
  rw [← homographyAction_mul H⁻¹ H hx, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    homographyAction_one]

/-- Applying `homographyAction H` inverts `homographyAction H⁻¹` when
`(H⁻¹ *ᵥ affineToProj x) 2 ≠ 0` and `H.det ≠ 0`. -/
theorem homographyAction_mul_inv {H : Matrix (Fin 3) (Fin 3) ℝ} (hdet : H.det ≠ 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : (H⁻¹ *ᵥ affineToProj x) 2 ≠ 0) :
    homographyAction H (homographyAction H⁻¹ x) = x := by
  rw [← homographyAction_mul H H⁻¹ hx, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    homographyAction_one]

end PerspectiveAndAction

section JacobianDeterminant

/-- Explicit $2 \times 2$ Jacobian matrix of `homographyAction H` at `x`. -/
noncomputable def homographyJacobianMatrix (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let u := H *ᵥ affineToProj x
  let w := u 2
  Matrix.of fun i j : Fin 2 ↦
    (H i.castSucc j.castSucc * w - u i.castSucc * H 2 j.castSucc) / w ^ 2

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.homographyJacobianMatrix`. -/
theorem homographyJacobianMatrix_def (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    homographyJacobianMatrix H x =
      let u := H *ᵥ affineToProj x
      let w := u 2
      Matrix.of fun i j : Fin 2 ↦
        (H i.castSucc j.castSucc * w - u i.castSucc * H 2 j.castSucc) / w ^ 2 := by rfl

private noncomputable def homCoordLinear (H : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  H k 0 • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 +
    H k 1 • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def homCoordAffine (H : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (H *ᵥ affineToProj x) k

private lemma homCoordAffine_eq (H : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    homCoordAffine H k x = homCoordLinear H k x + H k 2 := by
  simp [homCoordAffine, homCoordLinear, mulVec, dotProduct, Fin.sum_univ_three]

private lemma hasFDerivAt_homCoordAffine (H : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (homCoordAffine H k) (homCoordLinear H k) x := by
  have hfun : homCoordAffine H k = fun y ↦ homCoordLinear H k y + H k 2 :=
    funext (homCoordAffine_eq H k)
  rw [hfun]
  exact (homCoordLinear H k).hasFDerivAt.add_const (H k 2)

private lemma hasFDerivAt_homCoordDiv (H : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    HasFDerivAt (fun y ↦ (H *ᵥ affineToProj y) i.castSucc / (H *ᵥ affineToProj y) 2)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) (homographyJacobianMatrix H x)) x := by
  have hu := hasFDerivAt_homCoordAffine H i.castSucc x
  have hden := hasFDerivAt_homCoordAffine H 2 x
  have hinv : HasFDerivAt (fun y ↦ (homCoordAffine H 2 y)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-((homCoordAffine H 2 x) ^ 2)⁻¹) ∘L
        homCoordLinear H 2) x :=
    (hasFDerivAt_inv hw).comp x hden
  have hmul := hu.mul hinv
  have hfn : (fun y ↦ (H *ᵥ affineToProj y) i.castSucc / (H *ᵥ affineToProj y) 2) =
      fun y ↦ homCoordAffine H i.castSucc y * (homCoordAffine H 2 y)⁻¹ := by
    ext y
    simp [homCoordAffine, div_eq_mul_inv]
  rw [hfn]
  refine hmul.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply,
    Matrix.toEuclideanCLM_apply_apply, homographyJacobianMatrix_def, Matrix.of_apply,
    Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, homCoordLinear, homCoordAffine,
    smul_eq_mul]
  field_simp [hw]
  ring

/-- Explicit Fréchet derivative of `homographyAction H` at `x` whenever
`(H *ᵥ affineToProj x) 2 ≠ 0`. -/
theorem hasFDerivAt_homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    HasFDerivAt (homographyAction H)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (homographyJacobianMatrix H x)) x := by
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun y ↦ homographyAction H y i)
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) (homographyJacobianMatrix H x)) x := by
    intro i
    fin_cases i
    · simpa [homographyAction_def, perspProj_def] using hasFDerivAt_homCoordDiv H 0 hw
    · simpa [homographyAction_def, perspProj_def] using hasFDerivAt_homCoordDiv H 1 hw
  have hpi := (hasFDerivAt_pi (𝕜 := ℝ)).mpr hcomp
  have htolp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun i : Fin 2 ↦ (homographyAction H x) i)).comp x hpi
  refine htolp.congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.proj_apply,
    Matrix.toEuclideanCLM_apply_apply, PiLp.toLp_apply]

/-- `homographyAction H` is Fréchet differentiable at `x` whenever
`(H *ᵥ affineToProj x) 2 ≠ 0`. -/
@[fun_prop]
theorem differentiableAt_homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    DifferentiableAt ℝ (homographyAction H) x :=
  (hasFDerivAt_homographyAction H hw).differentiableAt

/-- `homographyAction H` is continuous at `x` whenever `(H *ᵥ affineToProj x) 2 ≠ 0`. -/
@[fun_prop]
theorem continuousAt_homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    ContinuousAt (homographyAction H) x :=
  (differentiableAt_homographyAction H hw).continuousAt

/-- Exact `fderiv` of `homographyAction H` at `x` when `(H *ᵥ affineToProj x) 2 ≠ 0`. -/
theorem fderiv_homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    fderiv ℝ (homographyAction H) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (homographyJacobianMatrix H x) :=
  (hasFDerivAt_homographyAction H hw).fderiv

/-- Determinant of `homographyJacobianMatrix H x` equals `H.det / ((H *ᵥ affineToProj x) 2) ^ 3`
when `(H *ᵥ affineToProj x) 2 ≠ 0`. -/
theorem det_homographyJacobianMatrix (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    (homographyJacobianMatrix H x).det = H.det / ((H *ᵥ affineToProj x) 2) ^ 3 := by
  rw [homographyJacobianMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.castSucc_zero, Fin.castSucc_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, affineToProj_zero, affineToProj_one, affineToProj_two,
    mul_one] at hw ⊢
  rw [Matrix.det_fin_three]
  field_simp [hw]
  ring

/-- **Projective homography Jacobian determinant formula**: for any $3 \times 3$ matrix `H` and
Euclidean point `x` with nonzero homogeneous third coordinate `(H *ᵥ affineToProj x) 2 ≠ 0`,
$\det D\phi_H(x) = \det(H) / \bigl((H x^h)_2\bigr)^3$. -/
theorem det_fderiv_homographyAction (H : Matrix (Fin 3) (Fin 3) ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hw : (H *ᵥ affineToProj x) 2 ≠ 0) :
    (fderiv ℝ (homographyAction H) x).det = H.det / ((H *ᵥ affineToProj x) 2) ^ 3 := by
  rw [fderiv_homographyAction H hw, Matrix.det_toEuclideanCLM, det_homographyJacobianMatrix H hw]

end JacobianDeterminant

section AffineSubgroup

/-- Embeds a $2 \times 2$ linear part `A` and $2$-vector translation `b` into the planar affine
homography matrix $\begin{pmatrix} A & b \\ 0 & 1 \end{pmatrix}$. -/
def affHomographyMatrix {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![A 0 0, A 0 1, b 0], ![A 1 0, A 1 1, b 1], ![0, 0, 1]]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.affHomographyMatrix`. -/
theorem affHomographyMatrix_def {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) :
    affHomographyMatrix A b =
      Matrix.of ![![A 0 0, A 0 1, b 0], ![A 1 0, A 1 1, b 1], ![0, 0, 1]] := by rfl

/-- Embedding the identity linear part and zero translation yields the $3 \times 3$ identity. -/
@[simp]
theorem affHomographyMatrix_one {R : Type*} [Zero R] [One R] :
    affHomographyMatrix (1 : Matrix (Fin 2) (Fin 2) R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affHomographyMatrix]

/-- The bottom row of `affHomographyMatrix A b` is `(0, 0, 1)`. -/
@[simp]
theorem affHomographyMatrix_row_two {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) :
    (affHomographyMatrix A b) 2 = ![0, 0, 1] := by
  ext j
  fin_cases j <;> simp [affHomographyMatrix]

/-- Planar affine homography matrices are closed under matrix multiplication. -/
theorem affHomographyMatrix_mul {R : Type*} [Semiring R]
    (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (b₁ b₂ : Fin 2 → R) :
    affHomographyMatrix A₁ b₁ * affHomographyMatrix A₂ b₂ =
      affHomographyMatrix (A₁ * A₂) (b₁ + A₁ *ᵥ b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affHomographyMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two] <;>
    ac_rfl

/-- The determinant of `affHomographyMatrix A b` equals `A.det`. -/
@[simp]
theorem det_affHomographyMatrix {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) :
    (affHomographyMatrix A b).det = A.det := by
  rw [affHomographyMatrix_def, Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Over a commutative ring, `affHomographyMatrix A b` is a unit iff `A.det` is a unit. -/
theorem isUnit_affHomographyMatrix_iff {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (b : Fin 2 → R) :
    IsUnit (affHomographyMatrix A b) ↔ IsUnit A.det := by
  rw [Matrix.isUnit_iff_isUnit_det, det_affHomographyMatrix]

/-- Over a field, when `A.det ≠ 0`, the inverse of `affHomographyMatrix A b` is the affine
homography matrix `affHomographyMatrix A⁻¹ (-(A⁻¹ *ᵥ b))`. -/
theorem affHomographyMatrix_inv {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (hA : A.det ≠ 0) (b : Fin 2 → K) :
    (affHomographyMatrix A b)⁻¹ = affHomographyMatrix A⁻¹ (-(A⁻¹ *ᵥ b)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [affHomographyMatrix_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec, add_neg_cancel, affHomographyMatrix_one]

/-- The affine action `(affHomographyMatrix A b *ᵥ affineToProj x) 2` is identically `1`. -/
@[simp]
theorem affHomographyMatrix_mulVec_two (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (affHomographyMatrix A b *ᵥ affineToProj x) 2 = 1 := by
  simp [affHomographyMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Projective action of `affHomographyMatrix A b` reduces to `x ↦ A x + b`. -/
theorem homographyAction_affHomographyMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    homographyAction (affHomographyMatrix A b) x = WithLp.toLp 2 (A *ᵥ x.ofLp + b) := by
  ext i
  fin_cases i <;>
    simp [homographyAction_def, perspProj_def, affHomographyMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.toLp_apply]

/-- The Jacobian determinant of `homographyAction (affHomographyMatrix A b)` is `A.det`. -/
theorem det_fderiv_homographyAction_affHomographyMatrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ (homographyAction (affHomographyMatrix A b)) x).det = A.det := by
  have hw : (affHomographyMatrix A b *ᵥ affineToProj x) 2 ≠ 0 := by
    rw [affHomographyMatrix_mulVec_two]
    exact one_ne_zero
  rw [det_fderiv_homographyAction _ hw, det_affHomographyMatrix, affHomographyMatrix_mulVec_two,
    one_pow, div_one]

end AffineSubgroup

section Examples

example :
    let H : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    (H *ᵥ affineToProj x) 2 = 2 ∧
      H.det = 1 ∧
      homographyAction H x = WithLp.toLp 2 ![1 / 2, 1] ∧
      (fderiv ℝ (homographyAction H) x).det = 1 / 8 := by
  intro H x
  have hw : (H *ᵥ affineToProj x) 2 = 2 := by
    simp [H, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hdet : H.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [H]
  refine ⟨hw, hdet, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [H, x, homographyAction_def, perspProj_def, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  · have hw0 : (H *ᵥ affineToProj x) 2 ≠ 0 := by
      rw [hw]
      norm_num
    rw [det_fderiv_homographyAction H hw0, hdet, hw]
    norm_num

example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    let b : Fin 2 → ℝ := ![4, -1]
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    IsUnit (affHomographyMatrix A b) ∧
      (fderiv ℝ (homographyAction (affHomographyMatrix A b)) x).det = 6 := by
  intro A b x
  have hAdet : A.det = 6 := by
    rw [Matrix.det_fin_two]
    simp [A]
    norm_num
  refine ⟨(isUnit_affHomographyMatrix_iff A b).mpr ?_, ?_⟩
  · rw [hAdet]
    exact Ne.isUnit (by norm_num)
  · rw [det_fderiv_homographyAction_affHomographyMatrix, hAdet]

end Examples

end EuclideanGeometry

end PaperLib

