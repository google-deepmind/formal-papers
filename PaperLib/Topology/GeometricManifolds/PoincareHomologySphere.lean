module

public import PaperLib.AlgebraicTopology.PoincareDuality.IntersectionForm
public import PaperLib.Topology.GeometricManifolds.HopfManifold
public import Mathlib.Analysis.Quaternion
public import TauCeti.Geometry.Manifold.Basic
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.GeometricStructure.Basic

import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.Transfer.Degree
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.Analysis.Quaternion.Basic
import TauCeti.Geometry.Manifold.Instances.LensSpace
import TauCeti.Geometry.Manifold.Orientation.Quotient
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The Poincaré Homology Sphere and Three-Manifold Sharpness Witnesses

Construction (under standard Lean axioms) of the binary icosahedral group $2I \le S^3(\mathbb{H})$
(finite, perfect,
order $120$, acting freely by analytic orientation-preserving isometries on
$S^3 \subset \mathbb{H}$) and its orbit quotient, the **Poincaré homology sphere**
$\Sigma(2, 3, 5) = S^3 / 2I$, together with $S^3$ base-case witnesses and non-compact,
disconnected, and lens-space three-manifold sharpness witnesses.

## Main declarations

- `TauCeti.factFinrankQuaternion`, `TauCeti.sphereQuaternionHomeomorph`,
  `TauCeti.quaternionLeftMulIsom`: `S³(ℍ) ≃ₜ S³(ℝ⁴)` and left multiplication by `unitary ℍ[ℝ]`.
- `TauCeti.icosianX`, `TauCeti.icosianY`, `TauCeti.binaryIcosahedralGroup`,
  `TauCeti.card_binaryIcosahedralGroup`,
  `TauCeti.subsingleton_abelianization_binaryIcosahedralGroup`: generators of `2I`, relations
  `x^3 = y^5 = (xy)^2 = -1`, order `120`, perfectness, and free analytic isometric action on `S³`.
- `TauCeti.PoincareHomologySphere` and its API (`mk`, `isQuotientCoveringMap_mk`,
  `isClosedConnectedThreeManifold`, `hasGeometricStructure_spherical`, `fundamentalGroupMulEquiv`,
  `card_fundamentalGroup`, `nontrivial_fundamentalGroup`, `not_simplyConnectedSpace`,
  `isEmpty_homeomorph_sphere_three`, `subsingleton_singularHomology_one`, `orientable`,
  `isHomologySphere_rat`).
- `TauCeti.simplyConnectedSpace_sphere_three`,
  `TauCeti.isClosedConnectedThreeManifold_sphere_three`,
  `TauCeti.orientable_sphere_three`, `TauCeti.hasGeometricStructure_spherical_sphere_three`,
  `TauCeti.isEmpty_homeomorph_euclideanSpace_three_sphere_three`,
  `TauCeti.isEmpty_homeomorph_puncturedEuclidean_three_sphere_three`,
  `TauCeti.isEmpty_homeomorph_bool_prod_sphere_three`,
  `TauCeti.isEmpty_homeomorph_lensSpace_sphere_three`: `S³` base-case and sharpness witnesses.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Metric Module
open scoped Manifold ContDiff EuclideanSpace Quaternion

namespace TauCeti

/-! ### 1. Quaternionic Unit 3-Sphere and Left-Multiplication Isometries -/

section QuaternionSphere

/-- The real dimension of `ℍ` is `4 = 3 + 1`, giving `Metric.sphere (0 : ℍ) 1` its canonical
analytic 3-manifold structure. -/
instance factFinrankQuaternion : Fact (Module.finrank ℝ ℍ = 3 + 1) :=
  ⟨Quaternion.finrank_eq_four⟩

/-- Canonical homeomorphism `S³(ℍ) ≃ₜ S³(ℝ⁴)` induced by `Quaternion.linearIsometryEquivTuple`. -/
def sphereQuaternionHomeomorph :
    sphere (0 : ℍ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (LinearIsometryEquiv.unitSphereIsometryEquiv Quaternion.linearIsometryEquivTuple).toHomeomorph

/-- Underlying coordinate map of `sphereQuaternionHomeomorph` on `S³(ℍ)`. -/
@[simp]
theorem coe_sphereQuaternionHomeomorph_apply (q : sphere (0 : ℍ) 1) :
    (sphereQuaternionHomeomorph q : EuclideanSpace ℝ (Fin 4)) =
      Quaternion.linearIsometryEquivTuple (q : ℍ) := by
  simp [sphereQuaternionHomeomorph]

/-- Underlying coordinate map of `sphereQuaternionHomeomorph.symm` on `S³(ℝ⁴)`. -/
@[simp]
theorem coe_sphereQuaternionHomeomorph_symm_apply
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (sphereQuaternionHomeomorph.symm x : ℍ) =
      Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4)) := by
  simp [sphereQuaternionHomeomorph]

/-- Left multiplication by a unit quaternion `u ∈ unitary ℍ[ℝ]` as a real linear isometry
equivalence `ℍ ≃ₗᵢ[ℝ] ℍ`. -/
def quaternionLeftMulIsom : unitary ℍ[ℝ] →* (ℍ ≃ₗᵢ[ℝ] ℍ) where
  toFun u :=
    { toFun := fun q ↦ (u : ℍ) * q
      invFun := fun q ↦ (u⁻¹ : unitary ℍ[ℝ]) * q
      left_inv := fun q ↦ by
        dsimp; rw [← mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
      right_inv := fun q ↦ by
        dsimp; rw [← mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mul]
      map_add' := fun q₁ q₂ ↦ mul_add (u : ℍ) q₁ q₂
      map_smul' := fun r q ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
      norm_map' := fun q ↦ by
        have hu : ‖(u : ℍ)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp
              ((Quaternion.mem_unitary_iff_mem_sphere_zero_one u.val).mp u.property)
        dsimp; rw [norm_mul, hu, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun q ↦ by simp
  map_mul' u v := LinearIsometryEquiv.ext fun q ↦ by
    change ((u * v : unitary ℍ[ℝ]) : ℍ) * q = (u : ℍ) * ((v : ℍ) * q); simp [mul_assoc]

/-- Evaluating `quaternionLeftMulIsom u` at `q` multiplies `q` on the left by `u`. -/
@[simp]
theorem quaternionLeftMulIsom_apply (u : unitary ℍ[ℝ]) (q : ℍ) :
    quaternionLeftMulIsom u q = (u : ℍ) * q :=
  (rfl)

/-- Left multiplication on `ℍ` is faithful: `quaternionLeftMulIsom` is injective. -/
theorem quaternionLeftMulIsom_injective : Function.Injective quaternionLeftMulIsom := by
  intro u v h
  exact Subtype.ext <| by
    simpa only [quaternionLeftMulIsom_apply, mul_one] using congrArg (fun e : ℍ ≃ₗᵢ[ℝ] ℍ ↦ e 1) h

private theorem det_quaternionLeftMulIsom (u : unitary ℍ[ℝ]) :
    (quaternionLeftMulIsom u).toLinearMap.det = 1 := by
  let b := Quaternion.orthonormalBasisOneIJK.toBasis
  rw [← LinearMap.det_toMatrix b]
  have hM : LinearMap.toMatrix b b (quaternionLeftMulIsom u).toLinearMap =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 0 => u.val.re  | 0, 1 => -u.val.imI | 0, 2 => -u.val.imJ | 0, 3 => -u.val.imK
        | 1, 0 => u.val.imI | 1, 1 => u.val.re   | 1, 2 => -u.val.imK | 1, 3 => u.val.imJ
        | 2, 0 => u.val.imJ | 2, 1 => u.val.imK  | 2, 2 => u.val.re   | 2, 3 => -u.val.imI
        | 3, 0 => u.val.imK | 3, 1 => -u.val.imJ | 3, 2 => u.val.imI  | 3, 3 => u.val.re := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ (q : ℍ) (k : Fin 4), b.repr q k =
        match k with | 0 => q.re | 1 => q.imI | 2 => q.imJ | 3 => q.imK := fun q k ↦ by
      have : b.repr q k = Quaternion.linearIsometryEquivTuple q k := by simp [b]
      rw [this]; fin_cases k <;> rfl
    have hb : ∀ k : Fin 4, b k = match k with
        | 0 => (1 : ℍ) | 1 => ⟨0, 1, 0, 0⟩ | 2 => ⟨0, 0, 1, 0⟩ | 3 => ⟨0, 0, 0, 1⟩ := fun k ↦ by
      rw [OrthonormalBasis.coe_toBasis, Quaternion.coe_orthonormalBasisOneIJK]; fin_cases k <;> rfl
    rw [hrepr]; fin_cases i <;> fin_cases j <;> simp [hb, quaternionLeftMulIsom_apply]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.of_apply, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  have hu : ‖(u : ℍ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp
        ((Quaternion.mem_unitary_iff_mem_sphere_zero_one u.val).mp u.property)
  have hn : Quaternion.normSq (u : ℍ) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hu, mul_one]
  rw [Quaternion.normSq_def'] at hn
  have hsq : (u.val.re ^ 2 + u.val.imI ^ 2 + u.val.imJ ^ 2 + u.val.imK ^ 2) ^ 2 = 1 := by
      rw [hn, one_pow]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]; linarith [hsq]

private theorem isOrientationPreservingAt_quaternionLeftMulIsom (u : unitary ℍ[ℝ])
    (x : sphere (0 : ℍ) 1) :
    Manifold.Orientation.IsOrientationPreservingAt
      Quaternion.orthonormalBasisOneIJK.toBasis.orientation.sphereOrientation
      Quaternion.orthonormalBasisOneIJK.toBasis.orientation.sphereOrientation
      ((quaternionLeftMulIsom u) • ·) x := by
  let b := Quaternion.orthonormalBasisOneIJK
  let d := (quaternionLeftMulIsom u).unitSphereDiffeomorph (n := 3) (k := 3) 1
  have hd : (d : sphere (0 : ℍ) 1 → sphere (0 : ℍ) 1) = ((quaternionLeftMulIsom u) • ·) :=
    funext fun y ↦ Subtype.ext (by simp [d])
  rw [← hd]
  let hf := d.isLocalDiffeomorph x
  let e := hf.mfderivToContinuousLinearEquiv one_ne_zero
  let c := finBasisOfFinrankEq ℝ (TangentSpace (𝓡 3) x) (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let c' := c.map e.toLinearEquiv
  have hcc' : ∀ i, mfderiv (𝓡 3) (𝓡 3) d x (c i) = c' i := fun i ↦ by
    rw [← hf.mfderivToContinuousLinearEquiv_coe one_ne_zero]; rfl
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_basis c c' hcc',
    b.toBasis.orientation.orientation_eq_orientationAt_sphereOrientation_iff,
    b.toBasis.orientation.orientation_eq_orientationAt_sphereOrientation_iff]
  have hcons : (Fin.cons ((d x : sphere (0 : ℍ) 1) : ℍ)
      fun i ↦ mvfderiv (𝓡 3) ((↑) : sphere (0 : ℍ) 1 → ℍ) (d x) (c' i)) =
      (quaternionLeftMulIsom u).toLinearMap ∘
        (Fin.cons (x : ℍ) fun i ↦ mvfderiv (𝓡 3) ((↑) : sphere (0 : ℍ) 1 → ℍ) x (c i)) := by
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Function.comp_apply, Fin.cons_zero]; simp [d]
    · simp only [Fin.cons_succ, Function.comp_apply, ← hcc']
      have hdu : (d : sphere (0 : ℍ) 1 → sphere (0 : ℍ) 1) =
          (quaternionLeftMulIsom u).unitSphereEquiv :=
        funext fun y ↦ Subtype.ext (by simp [d])
      rw [hdu]
      exact LinearIsometryEquiv.mvfderiv_coe_sphere_unitSphereEquiv
        (quaternionLeftMulIsom u) x (c i)
  rw [hcons, b.toBasis.orientation.volumeForm_robust b rfl, b.toBasis.det_comp,
    det_quaternionLeftMulIsom, one_mul, ← b.toBasis.orientation.volumeForm_robust b rfl]

end QuaternionSphere

/-! ### 2. The Binary Icosahedral Group `2I ≤ (ℍ ≃ₗᵢ[ℝ] ℍ)` -/

section BinaryIcosahedralGroup

/-- First generator `x = (1 + i + j + k) / 2` of the binary icosahedral group `2I`. -/
def icosianX : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- Second generator `y = (φ + φ⁻¹ i + j) / 2` of the binary icosahedral group `2I`, where
`φ = (1 + √5) / 2` and `φ⁻¹ = φ - 1`. -/
def icosianY : ℍ := ⟨Real.goldenRatio / 2, (Real.goldenRatio - 1) / 2, 1 / 2, 0⟩

/-- The reduced quaternion norm of `icosianX` is `1`. -/
theorem normSq_icosianX : Quaternion.normSq icosianX = 1 := by
  rw [Quaternion.normSq_def']; norm_num [icosianX]

/-- The Euclidean norm of `icosianX` is `1`. -/
theorem norm_icosianX : ‖icosianX‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self icosianX
  rw [normSq_icosianX] at h; nlinarith [norm_nonneg icosianX]

/-- The reduced quaternion norm of `icosianY` is `1`. -/
theorem normSq_icosianY : Quaternion.normSq icosianY = 1 := by
  rw [Quaternion.normSq_def']; dsimp [icosianY]; nlinarith [Real.goldenRatio_sq]

/-- The Euclidean norm of `icosianY` is `1`. -/
theorem norm_icosianY : ‖icosianY‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self icosianY
  rw [normSq_icosianY] at h; nlinarith [norm_nonneg icosianY]

/-- The generator `icosianX` lies in the unit quaternion group `unitary ℍ[ℝ]`. -/
theorem icosianX_mem_unitary : icosianX ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_mem_sphere_zero_one icosianX).mpr
    (mem_sphere_zero_iff_norm.mpr norm_icosianX)

/-- The generator `icosianY` lies in the unit quaternion group `unitary ℍ[ℝ]`. -/
theorem icosianY_mem_unitary : icosianY ∈ unitary ℍ[ℝ] :=
  (Quaternion.mem_unitary_iff_mem_sphere_zero_one icosianY).mpr
    (mem_sphere_zero_iff_norm.mpr norm_icosianY)

/-- The generator `icosianX` is distinct from `1`. -/
theorem icosianX_ne_one : icosianX ≠ 1 := fun h ↦ by
  have hre := congrArg QuaternionAlgebra.re h; norm_num [icosianX] at hre

/-! #### Exact Golden-Integer Icosian Arithmetic -/

private structure GoldenInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace GoldenInt

private def zero : GoldenInt := ⟨0, 0⟩

private def one : GoldenInt := ⟨1, 0⟩

private def two : GoldenInt := ⟨2, 0⟩

private def phi : GoldenInt := ⟨0, 1⟩

private def phiInv : GoldenInt := ⟨-1, 1⟩

private def neg (z : GoldenInt) : GoldenInt := ⟨-z.a, -z.b⟩

private def add (u v : GoldenInt) : GoldenInt := ⟨u.a + v.a, u.b + v.b⟩

private def sub (u v : GoldenInt) : GoldenInt := ⟨u.a - v.a, u.b - v.b⟩

private def mul (u v : GoldenInt) : GoldenInt :=
  ⟨u.a * v.a + u.b * v.b, u.a * v.b + u.b * v.a + u.b * v.b⟩

private def isEven (z : GoldenInt) : Bool := z.a % 2 == 0 && z.b % 2 == 0

private def div2 (z : GoldenInt) : GoldenInt := ⟨z.a / 2, z.b / 2⟩

private def toReal (z : GoldenInt) : ℝ := (z.a : ℝ) + (z.b : ℝ) * Real.goldenRatio

private theorem toReal_add (u v : GoldenInt) : (u.add v).toReal = u.toReal + v.toReal := by
  simp [add, toReal]; ring

private theorem toReal_sub (u v : GoldenInt) : (u.sub v).toReal = u.toReal - v.toReal := by
  simp [sub, toReal]; ring

private theorem toReal_mul (u v : GoldenInt) : (u.mul v).toReal = u.toReal * v.toReal := by
  simp only [mul, toReal, Int.cast_add, Int.cast_mul]
  calc
    (u.a : ℝ) * v.a + u.b * v.b + (u.a * v.b + u.b * v.a + u.b * v.b) * Real.goldenRatio =
        u.a * v.a + (u.a * v.b + u.b * v.a) * Real.goldenRatio +
          u.b * v.b * (Real.goldenRatio + 1) := by ring
    _ = u.a * v.a + (u.a * v.b + u.b * v.a) * Real.goldenRatio +
          u.b * v.b * Real.goldenRatio ^ 2 := by
        rw [Real.goldenRatio_sq]
    _ = (u.a + u.b * Real.goldenRatio) * (v.a + v.b * Real.goldenRatio) := by ring

private theorem two_mul_toReal_div2 {z : GoldenInt} (hz : z.isEven = true) :
    2 * z.div2.toReal = z.toReal := by
  simp only [isEven, Bool.and_eq_true, beq_iff_eq] at hz
  have ha : (2 : ℝ) * (z.a / 2 : ℤ) = (z.a : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz.1)
  have hb : (2 : ℝ) * (z.b / 2 : ℤ) = (z.b : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz.2)
  simp only [div2, toReal]; linarith [congrArg (· * Real.goldenRatio) hb]

end GoldenInt

private structure RawIcosian where
  r : GoldenInt
  i : GoldenInt
  j : GoldenInt
  k : GoldenInt
  deriving DecidableEq

namespace RawIcosian

private def toQuat (p : RawIcosian) : ℍ :=
  ⟨p.r.toReal / 2, p.i.toReal / 2, p.j.toReal / 2, p.k.toReal / 2⟩

private def rawOne : RawIcosian := ⟨.two, .zero, .zero, .zero⟩

private def rawNegOne : RawIcosian := ⟨GoldenInt.two.neg, .zero, .zero, .zero⟩

private def rawX : RawIcosian := ⟨.one, .one, .one, .one⟩

private def rawY : RawIcosian := ⟨.phi, .phiInv, .one, .zero⟩

private def rawI : RawIcosian := ⟨.zero, .two, .zero, .zero⟩

private def rawNegI : RawIcosian := ⟨.zero, GoldenInt.two.neg, .zero, .zero⟩

private def rawJ : RawIcosian := ⟨.zero, .zero, .two, .zero⟩

private def rawNegJ : RawIcosian := ⟨.zero, .zero, GoldenInt.two.neg, .zero⟩

private def rawK : RawIcosian := ⟨.zero, .zero, .zero, .two⟩

private def rawNegK : RawIcosian := ⟨.zero, .zero, .zero, GoldenInt.two.neg⟩

private def prodR (p q : RawIcosian) : GoldenInt :=
  (((p.r.mul q.r).sub (p.i.mul q.i)).sub (p.j.mul q.j)).sub (p.k.mul q.k)

private def prodI (p q : RawIcosian) : GoldenInt :=
  (((p.r.mul q.i).add (p.i.mul q.r)).add (p.j.mul q.k)).sub (p.k.mul q.j)

private def prodJ (p q : RawIcosian) : GoldenInt :=
  (((p.r.mul q.j).sub (p.i.mul q.k)).add (p.j.mul q.r)).add (p.k.mul q.i)

private def prodK (p q : RawIcosian) : GoldenInt :=
  (((p.r.mul q.k).add (p.i.mul q.j)).sub (p.j.mul q.i)).add (p.k.mul q.r)

private def mulEven (p q : RawIcosian) : Bool :=
  (prodR p q).isEven && (prodI p q).isEven && (prodJ p q).isEven && (prodK p q).isEven

private def mul (p q : RawIcosian) : RawIcosian :=
  ⟨(prodR p q).div2, (prodI p q).div2, (prodJ p q).div2, (prodK p q).div2⟩

private theorem toQuat_mul {p q : RawIcosian} (h : mulEven p q = true) :
    (mul p q).toQuat = p.toQuat * q.toQuat := by
  simp only [mulEven, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hr, hi⟩, hj⟩, hk⟩ := h
  have hR := GoldenInt.two_mul_toReal_div2 hr; have hI := GoldenInt.two_mul_toReal_div2 hi
  have hJ := GoldenInt.two_mul_toReal_div2 hj; have hK := GoldenInt.two_mul_toReal_div2 hk
  ext <;> dsimp [mul, toQuat, prodR, prodI, prodJ, prodK] at hR hI hJ hK ⊢ <;>
    simp only [GoldenInt.toReal_sub, GoldenInt.toReal_add, GoldenInt.toReal_mul] at hR hI hJ hK <;>
    linarith

private theorem toQuat_rawOne : rawOne.toQuat = 1 := by
  ext <;> simp [rawOne, toQuat, GoldenInt.toReal, GoldenInt.two, GoldenInt.zero]

private theorem toQuat_rawNegOne : rawNegOne.toQuat = -1 := by
  ext <;> simp [rawNegOne, toQuat, GoldenInt.toReal, GoldenInt.two, GoldenInt.neg, GoldenInt.zero]

private theorem toQuat_rawX : rawX.toQuat = icosianX := by
  ext <;> simp [rawX, icosianX, toQuat, GoldenInt.toReal, GoldenInt.one]

private theorem toQuat_rawY : rawY.toQuat = icosianY := by
  ext <;> simp [rawY, icosianY, toQuat, GoldenInt.toReal, GoldenInt.phi, GoldenInt.phiInv,
    GoldenInt.one, GoldenInt.zero]; ring

private def sgn (b : Bool) (z : GoldenInt) : GoldenInt := if b then z else z.neg

/-- The explicit 120-element list of scaled icosians (`8 + 16 + 96 = 120`). -/
private def icosianList : List RawIcosian :=
  let bs : List Bool := [true, false]
  let part8 := bs.flatMap fun s ↦
    [ ⟨sgn s .two, .zero, .zero, .zero⟩, ⟨.zero, sgn s .two, .zero, .zero⟩,
      ⟨.zero, .zero, sgn s .two, .zero⟩, ⟨.zero, .zero, .zero, sgn s .two⟩ ]
  let part16 := bs.flatMap fun s0 ↦ bs.flatMap fun s1 ↦ bs.flatMap fun s2 ↦ bs.map fun s3 ↦
    ⟨sgn s0 .one, sgn s1 .one, sgn s2 .one, sgn s3 .one⟩
  let part96 := bs.flatMap fun s1 ↦ bs.flatMap fun s2 ↦ bs.flatMap fun s3 ↦
    let a := sgn s1 .one; let b := sgn s2 .phiInv; let c := sgn s3 .phi
    [ ⟨.zero, a, b, c⟩, ⟨.zero, b, c, a⟩, ⟨.zero, c, a, b⟩,
      ⟨a, .zero, c, b⟩, ⟨b, .zero, a, c⟩, ⟨c, .zero, b, a⟩,
      ⟨a, b, .zero, c⟩, ⟨b, c, .zero, a⟩, ⟨c, a, .zero, b⟩,
      ⟨a, c, b, .zero⟩, ⟨b, a, c, .zero⟩, ⟨c, b, a, .zero⟩ ]
  part8 ++ part16 ++ part96

private theorem icosianList_length : icosianList.length = 120 := by decide

private theorem rawOne_mem_icosianList : rawOne ∈ icosianList := by decide

private theorem icosianList_closed_X :
    icosianList.all (fun p ↦ mulEven rawX p && icosianList.contains (mul rawX p)) = true := by
  decide

private theorem icosianList_closed_Y :
    icosianList.all (fun p ↦ mulEven rawY p && icosianList.contains (mul rawY p)) = true := by
  decide

private def q8Raw : Fin 8 → RawIcosian :=
  ![rawOne, rawNegOne, rawI, rawNegI, rawJ, rawNegJ, rawK, rawNegK]

private theorem q8Raw_mul :
    ∀ a b : Fin 8, ∃ c : Fin 8,
      mulEven (q8Raw a) (q8Raw b) = true ∧ mul (q8Raw a) (q8Raw b) = q8Raw c := by
  decide

private theorem q8Raw_inv :
    ∀ a : Fin 8, ∃ c : Fin 8,
      mulEven (q8Raw c) (q8Raw a) = true ∧ mul (q8Raw c) (q8Raw a) = rawOne := by
  decide

private theorem word_negI :
    icosianY * icosianX * icosianX * icosianY * icosianY * icosianX = rawNegI.toQuat := by
  have h : (mul rawY (mul rawX (mul rawX (mul rawY (mul rawY rawX))))).toQuat =
      icosianY * (icosianX * (icosianX * (icosianY * (icosianY * icosianX)))) := by
    rw [toQuat_mul (by decide), toQuat_mul (by decide), toQuat_mul (by decide),
      toQuat_mul (by decide), toQuat_mul (by decide), toQuat_rawX, toQuat_rawY]
  have heq : mul rawY (mul rawX (mul rawX (mul rawY (mul rawY rawX)))) = rawNegI := by decide
  simpa [heq, mul_assoc] using h.symm

private theorem word_negJ :
    icosianX * icosianY * icosianX * icosianX * icosianY * icosianY = rawNegJ.toQuat := by
  have h : (mul rawX (mul rawY (mul rawX (mul rawX (mul rawY rawY))))).toQuat =
      icosianX * (icosianY * (icosianX * (icosianX * (icosianY * icosianY)))) := by
    rw [toQuat_mul (by decide), toQuat_mul (by decide), toQuat_mul (by decide),
      toQuat_mul (by decide), toQuat_mul (by decide), toQuat_rawX, toQuat_rawY]
  have heq : mul rawX (mul rawY (mul rawX (mul rawX (mul rawY rawY)))) = rawNegJ := by decide
  simpa [heq, mul_assoc] using h.symm

end RawIcosian

/-- Presentation relation `x^3 = -1`. -/
theorem icosianX_pow_three : icosianX ^ 3 = -1 := by
  rw [pow_succ, pow_two]; ext <;> norm_num [icosianX]

/-- Presentation relation `y^5 = -1`. -/
theorem icosianY_pow_five : icosianY ^ 5 = -1 := by
  have h : (RawIcosian.mul RawIcosian.rawY (RawIcosian.mul RawIcosian.rawY
      (RawIcosian.mul RawIcosian.rawY (RawIcosian.mul RawIcosian.rawY RawIcosian.rawY)))).toQuat =
      icosianY * (icosianY * (icosianY * (icosianY * icosianY))) := by
    rw [RawIcosian.toQuat_mul (by decide), RawIcosian.toQuat_mul (by decide),
      RawIcosian.toQuat_mul (by decide), RawIcosian.toQuat_mul (by decide), RawIcosian.toQuat_rawY]
  have heq : RawIcosian.mul RawIcosian.rawY (RawIcosian.mul RawIcosian.rawY
      (RawIcosian.mul RawIcosian.rawY (RawIcosian.mul RawIcosian.rawY RawIcosian.rawY))) =
      RawIcosian.rawNegOne := by decide
  rw [heq, RawIcosian.toQuat_rawNegOne] at h
  rw [show icosianY ^ 5 = icosianY * (icosianY * (icosianY * (icosianY * icosianY))) by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc], ← h]

/-- Presentation relation `(x * y)^2 = -1`. -/
theorem icosianX_mul_icosianY_sq : (icosianX * icosianY) ^ 2 = -1 := by
  have h : (RawIcosian.mul (RawIcosian.mul RawIcosian.rawX RawIcosian.rawY)
      (RawIcosian.mul RawIcosian.rawX RawIcosian.rawY)).toQuat =
      (icosianX * icosianY) * (icosianX * icosianY) := by
    rw [RawIcosian.toQuat_mul (by decide), RawIcosian.toQuat_mul (by decide),
      RawIcosian.toQuat_rawX, RawIcosian.toQuat_rawY]
  have heq : RawIcosian.mul (RawIcosian.mul RawIcosian.rawX RawIcosian.rawY)
      (RawIcosian.mul RawIcosian.rawX RawIcosian.rawY) = RawIcosian.rawNegOne := by decide
  rw [pow_two, ← h, heq, RawIcosian.toQuat_rawNegOne]

private def icosianXIsom : ℍ ≃ₗᵢ[ℝ] ℍ := quaternionLeftMulIsom ⟨icosianX, icosianX_mem_unitary⟩

private def icosianYIsom : ℍ ≃ₗᵢ[ℝ] ℍ := quaternionLeftMulIsom ⟨icosianY, icosianY_mem_unitary⟩

/-- The **binary icosahedral group** `2I ≤ (ℍ ≃ₗᵢ[ℝ] ℍ)`, generated by left multiplication by
`icosianX = (1 + i + j + k) / 2` and `icosianY = (φ + φ⁻¹ i + j) / 2`. It is a finite perfect
group of order `120` acting freely by orientation-preserving isometries on `S³ ⊆ ℍ`. -/
def binaryIcosahedralGroup : Subgroup (ℍ ≃ₗᵢ[ℝ] ℍ) :=
  Subgroup.closure {icosianXIsom, icosianYIsom}

private theorem binaryIcosahedralGroup_le_range :
    binaryIcosahedralGroup ≤ quaternionLeftMulIsom.range := by
  rw [binaryIcosahedralGroup, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact ⟨⟨icosianX, icosianX_mem_unitary⟩, rfl⟩
  · exact ⟨⟨icosianY, icosianY_mem_unitary⟩, rfl⟩

private theorem icosianXIsom_mem : icosianXIsom ∈ binaryIcosahedralGroup :=
  Subgroup.subset_closure (by simp)

private theorem icosianYIsom_mem : icosianYIsom ∈ binaryIcosahedralGroup :=
  Subgroup.subset_closure (by simp)

private theorem icosianXIsom_pow_three : icosianXIsom ^ 3 = LinearIsometryEquiv.neg ℝ := by
  apply LinearIsometryEquiv.ext; intro q
  rw [icosianXIsom, ← map_pow, quaternionLeftMulIsom_apply, SubmonoidClass.coe_pow,
    icosianX_pow_three]; simp

private theorem icosianYIsom_pow_five : icosianYIsom ^ 5 = LinearIsometryEquiv.neg ℝ := by
  apply LinearIsometryEquiv.ext; intro q
  rw [icosianYIsom, ← map_pow, quaternionLeftMulIsom_apply, SubmonoidClass.coe_pow,
    icosianY_pow_five]; simp

private theorem icosianXIsom_mul_icosianYIsom_sq :
    (icosianXIsom * icosianYIsom) ^ 2 = LinearIsometryEquiv.neg ℝ := by
  apply LinearIsometryEquiv.ext; intro q
  rw [icosianXIsom, icosianYIsom, ← map_mul, ← map_pow, quaternionLeftMulIsom_apply,
    SubmonoidClass.coe_pow, Submonoid.coe_mul, icosianX_mul_icosianY_sq]; simp

private def icosianSet : Set ℍ := RawIcosian.toQuat '' {p | p ∈ RawIcosian.icosianList}

private theorem one_mem_icosianSet : (1 : ℍ) ∈ icosianSet :=
  ⟨RawIcosian.rawOne, RawIcosian.rawOne_mem_icosianList, RawIcosian.toQuat_rawOne⟩

private theorem mul_mem_icosianSet_of_all {r : RawIcosian}
    (hall : RawIcosian.icosianList.all
      (fun p ↦ RawIcosian.mulEven r p && RawIcosian.icosianList.contains (RawIcosian.mul r p)) =
      true) {q : ℍ} (hq : q ∈ icosianSet) : r.toQuat * q ∈ icosianSet := by
  rcases hq with ⟨p, hp, rfl⟩
  have h := (List.all_eq_true.mp hall) p hp
  simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact ⟨RawIcosian.mul r p, h.2, RawIcosian.toQuat_mul h.1⟩

private theorem pow_mem_icosianSet {g : ℍ ≃ₗᵢ[ℝ] ℍ}
    (hg : ∀ q ∈ icosianSet, g q ∈ icosianSet) :
    ∀ (n : ℕ) {q : ℍ}, q ∈ icosianSet → (g ^ n) q ∈ icosianSet
  | 0, _, hq => by simpa using hq
  | n + 1, q, hq => by rw [pow_succ']; exact hg _ (pow_mem_icosianSet hg n hq)

private def icosianStab : Subgroup (ℍ ≃ₗᵢ[ℝ] ℍ) where
  carrier := {g | ∀ q ∈ icosianSet, g q ∈ icosianSet ∧ g⁻¹ q ∈ icosianSet}
  one_mem' _ hq := ⟨by simpa using hq, by simpa using hq⟩
  mul_mem' ha hb q hq :=
    ⟨(ha _ (hb q hq).1).1, by rw [mul_inv_rev]; exact (hb _ (ha q hq).2).2⟩
  inv_mem' ha q hq := ⟨(ha q hq).2, by rw [inv_inv]; exact (ha q hq).1⟩

private theorem neg_sq_eq_one : (LinearIsometryEquiv.neg ℝ (E := ℍ)) ^ 2 = 1 :=
  LinearIsometryEquiv.ext fun q ↦ by simp [pow_two]

private theorem binaryIcosahedralGroup_le_icosianStab : binaryIcosahedralGroup ≤ icosianStab := by
  rw [binaryIcosahedralGroup, Subgroup.closure_le]
  rintro g (rfl | rfl)
  · have hX : ∀ q ∈ icosianSet, icosianXIsom q ∈ icosianSet := fun q hq ↦ by
      simpa [icosianXIsom, RawIcosian.toQuat_rawX] using
        mul_mem_icosianSet_of_all RawIcosian.icosianList_closed_X hq
    have hx6 : icosianXIsom ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, icosianXIsom_pow_three, neg_sq_eq_one]
    have hinv : icosianXIsom⁻¹ = icosianXIsom ^ 5 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hx6])
    exact fun q hq ↦ ⟨hX q hq, hinv ▸ pow_mem_icosianSet hX 5 hq⟩
  · have hY : ∀ q ∈ icosianSet, icosianYIsom q ∈ icosianSet := fun q hq ↦ by
      simpa [icosianYIsom, RawIcosian.toQuat_rawY] using
        mul_mem_icosianSet_of_all RawIcosian.icosianList_closed_Y hq
    have hy10 : icosianYIsom ^ 10 = 1 := by
      rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, icosianYIsom_pow_five, neg_sq_eq_one]
    have hinv : icosianYIsom⁻¹ = icosianYIsom ^ 9 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy10])
    exact fun q hq ↦ ⟨hY q hq, hinv ▸ pow_mem_icosianSet hY 9 hq⟩

private theorem binaryIcosahedralGroup_eval_one_injective :
    Function.Injective (fun g : binaryIcosahedralGroup ↦ g.val 1) := by
  intro g₁ g₂ h
  obtain ⟨u₁, hu₁⟩ := binaryIcosahedralGroup_le_range g₁.property
  obtain ⟨u₂, hu₂⟩ := binaryIcosahedralGroup_le_range g₂.property
  have h' : g₁.val 1 = g₂.val 1 := h
  rw [← hu₁, ← hu₂, quaternionLeftMulIsom_apply, quaternionLeftMulIsom_apply,
    mul_one, mul_one] at h'
  exact Subtype.ext (by rw [← hu₁, ← hu₂, Subtype.ext h'])

/-- The binary icosahedral group `2I` is finite (it embeds into the 120-element icosian set). -/
instance instFiniteBinaryIcosahedralGroup : Finite binaryIcosahedralGroup := by
  have : Finite icosianSet := (RawIcosian.icosianList.finite_toSet.image _).to_subtype
  exact Finite.of_injective
    (fun g : binaryIcosahedralGroup ↦
      (⟨g.val 1, (binaryIcosahedralGroup_le_icosianStab g.property 1 one_mem_icosianSet).1⟩ :
          icosianSet))
    fun _ _ h ↦ binaryIcosahedralGroup_eval_one_injective (congrArg Subtype.val h)

private theorem card_binaryIcosahedralGroup_le : Nat.card binaryIcosahedralGroup ≤ 120 := by
  have : Finite icosianSet := (RawIcosian.icosianList.finite_toSet.image _).to_subtype
  have hle1 : Nat.card binaryIcosahedralGroup ≤ Nat.card icosianSet :=
    Nat.card_le_card_of_injective
      (fun g : binaryIcosahedralGroup ↦
        (⟨g.val 1, (binaryIcosahedralGroup_le_icosianStab g.property 1 one_mem_icosianSet).1⟩ :
            icosianSet))
      fun _ _ h ↦ binaryIcosahedralGroup_eval_one_injective (congrArg Subtype.val h)
  let f : Fin RawIcosian.icosianList.length → icosianSet :=
    fun idx ↦ ⟨(RawIcosian.icosianList[idx]).toQuat,
      ⟨RawIcosian.icosianList[idx], List.getElem_mem idx.isLt, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, p, hp, rfl⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp; exact ⟨⟨i, hi⟩, rfl⟩
  exact hle1.trans (by simpa [Nat.card_fin, RawIcosian.icosianList_length] using
    Nat.card_le_card_of_surjective f hsurj)

/-- The binary icosahedral group `2I` is nontrivial (its generator `x` is not `1`). -/
instance instNontrivialBinaryIcosahedralGroup : Nontrivial binaryIcosahedralGroup :=
  ⟨⟨⟨icosianXIsom, icosianXIsom_mem⟩, 1, fun h ↦ icosianX_ne_one <| by
    simpa [icosianXIsom] using congrArg (fun g : binaryIcosahedralGroup ↦ g.val 1) h⟩⟩

private theorem eval_one_mul (a b : binaryIcosahedralGroup) : (a * b).val 1 =
    a.val 1 * b.val 1 := by
  obtain ⟨ua, hua⟩ := binaryIcosahedralGroup_le_range a.property
  obtain ⟨ub, hub⟩ := binaryIcosahedralGroup_le_range b.property
  change (a.val * b.val) 1 = a.val 1 * b.val 1; rw [← hua, ← hub, ← map_mul]; simp

private theorem eight_dvd_card_binaryIcosahedralGroup : 8 ∣ Nat.card binaryIcosahedralGroup := by
  let xG : binaryIcosahedralGroup := ⟨icosianXIsom, icosianXIsom_mem⟩
  let yG : binaryIcosahedralGroup := ⟨icosianYIsom, icosianYIsom_mem⟩
  let neg1G := xG ^ 3; let negIG := yG * xG * xG * yG * yG * xG
  let negJG := xG * yG * xG * xG * yG * yG
  let iG := neg1G * negIG; let jG := neg1G * negJG; let kG := iG * jG; let negKG := neg1G * kG
  have hv1 : (1 : binaryIcosahedralGroup).val 1 = RawIcosian.rawOne.toQuat :=
    RawIcosian.toQuat_rawOne.symm
  have hvm1 : neg1G.val 1 = RawIcosian.rawNegOne.toQuat := by
    have h : neg1G.val = LinearIsometryEquiv.neg ℝ := icosianXIsom_pow_three
    rw [h, RawIcosian.toQuat_rawNegOne]; simp
  have hvmi : negIG.val 1 = RawIcosian.rawNegI.toQuat := by
    simpa only [negIG, eval_one_mul, xG, yG, icosianXIsom, icosianYIsom,
      quaternionLeftMulIsom_apply, mul_one] using RawIcosian.word_negI
  have hvmj : negJG.val 1 = RawIcosian.rawNegJ.toQuat := by
    simpa only [negJG, eval_one_mul, xG, yG, icosianXIsom, icosianYIsom,
      quaternionLeftMulIsom_apply, mul_one] using RawIcosian.word_negJ
  have hvi : iG.val 1 = RawIcosian.rawI.toQuat := by
    rw [eval_one_mul, hvm1, hvmi, ← RawIcosian.toQuat_mul (by decide)]; rfl
  have hvj : jG.val 1 = RawIcosian.rawJ.toQuat := by
    rw [eval_one_mul, hvm1, hvmj, ← RawIcosian.toQuat_mul (by decide)]; rfl
  have hvk : kG.val 1 = RawIcosian.rawK.toQuat := by
    rw [eval_one_mul, hvi, hvj, ← RawIcosian.toQuat_mul (by decide)]; rfl
  have hvmk : negKG.val 1 = RawIcosian.rawNegK.toQuat := by
    rw [eval_one_mul, hvm1, hvk, ← RawIcosian.toQuat_mul (by decide)]; rfl
  let q8Elems : Fin 8 → binaryIcosahedralGroup := ![1, neg1G, iG, negIG, jG, negJG, kG, negKG]
  have hq8_val : ∀ t : Fin 8, (q8Elems t).val 1 = (RawIcosian.q8Raw t).toQuat := fun t ↦ by
    fin_cases t <;> assumption
  have hq8_inj : Function.Injective q8Elems := fun t₁ t₂ h ↦ by
    have hv := congrArg (fun g : binaryIcosahedralGroup ↦ g.val 1) h
    rw [hq8_val, hq8_val] at hv
    fin_cases t₁ <;> fin_cases t₂ <;> try rfl
    all_goals
      exfalso
      simp [RawIcosian.q8Raw, RawIcosian.rawOne, RawIcosian.rawNegOne, RawIcosian.rawI,
        RawIcosian.rawNegI, RawIcosian.rawJ, RawIcosian.rawNegJ, RawIcosian.rawK,
        RawIcosian.rawNegK, RawIcosian.toQuat, GoldenInt.toReal, GoldenInt.two, GoldenInt.neg,
        GoldenInt.zero, QuaternionAlgebra.ext_iff] at hv
    all_goals norm_num at hv
  let q8 : Subgroup binaryIcosahedralGroup :=
    { carrier := Set.range q8Elems
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
        obtain ⟨c, hev, hmul⟩ := RawIcosian.q8Raw_mul t₁ t₂
        refine ⟨c, binaryIcosahedralGroup_eval_one_injective ?_⟩
        change (q8Elems c).val 1 = (q8Elems t₁ * q8Elems t₂).val 1
        rw [eval_one_mul, hq8_val, hq8_val, hq8_val, ← hmul, RawIcosian.toQuat_mul hev]
      inv_mem' := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨c, hev, hmul⟩ := RawIcosian.q8Raw_inv t
        refine ⟨c, (inv_eq_of_mul_eq_one_left (binaryIcosahedralGroup_eval_one_injective ?_)).symm⟩
        change (q8Elems c * q8Elems t).val 1 = (1 : binaryIcosahedralGroup).val 1
        rw [eval_one_mul, hq8_val, hq8_val, hv1, ← hmul, RawIcosian.toQuat_mul hev] }
  have hcard_q8 : Nat.card q8 = 8 := by
    have heq : Fin 8 ≃ q8 := Equiv.ofBijective (fun t ↦ ⟨q8Elems t, ⟨t, rfl⟩⟩)
      ⟨fun _ _ h ↦ hq8_inj (congrArg Subtype.val h), fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
    rw [← Nat.card_congr heq, Nat.card_fin]
  exact hcard_q8 ▸ Subgroup.card_subgroup_dvd_card q8

/-- **The binary icosahedral group `2I` has exact order `120`**: `|2I| ≤ 120` by the 120-element
icosian set, while `x` (order 6), `y` (order 10), and `Q₈ ≤ 2I` (order 8) give
`lcm(6, 10, 8) = 120 ∣ |2I|`. -/
theorem card_binaryIcosahedralGroup : Nat.card binaryIcosahedralGroup = 120 := by
  let xG : binaryIcosahedralGroup := ⟨icosianXIsom, icosianXIsom_mem⟩
  let yG : binaryIcosahedralGroup := ⟨icosianYIsom, icosianYIsom_mem⟩
  have heval_pow : ∀ (u : unitary ℍ[ℝ]) (n : ℕ), (quaternionLeftMulIsom u ^ n) 1 = (u : ℍ) ^ n :=
    fun u n ↦ by rw [← map_pow, quaternionLeftMulIsom_apply, mul_one, SubmonoidClass.coe_pow]
  have hx6 : xG ^ 6 = 1 := Subtype.ext <| by
    change icosianXIsom ^ 6 = 1
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, icosianXIsom_pow_three, neg_sq_eq_one]
  have hx2 : xG ^ 2 ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : binaryIcosahedralGroup ↦ (g.val 1).re) h
    have hval : (xG ^ 2).val 1 = icosianX ^ 2 := heval_pow ⟨icosianX, icosianX_mem_unitary⟩ 2
    rw [hval, pow_two] at h1; norm_num [icosianX] at h1
  have hx3 : xG ^ 3 ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : binaryIcosahedralGroup ↦ (g.val 1).re) h
    have hval : (xG ^ 3).val 1 = icosianX ^ 3 := heval_pow ⟨icosianX, icosianX_mem_unitary⟩ 3
    rw [hval, icosianX_pow_three] at h1; norm_num at h1
  have hordX : orderOf xG = 6 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hx6; have hpos := orderOf_pos xG
    have hne1 : orderOf xG ≠ 1 := fun h ↦ hx2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf xG ≠ 2 := fun h ↦ hx2 (h ▸ pow_orderOf_eq_one xG)
    have hne3 : orderOf xG ≠ 3 := fun h ↦ hx3 (h ▸ pow_orderOf_eq_one xG)
    have hle := Nat.le_of_dvd (by decide) hdvd; interval_cases h : orderOf xG <;> simp_all
  have hy10 : yG ^ 10 = 1 := Subtype.ext <| by
    change icosianYIsom ^ 10 = 1
    rw [show (10 : ℕ) = 5 * 2 from rfl, pow_mul, icosianYIsom_pow_five, neg_sq_eq_one]
  have hy2 : yG ^ 2 ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : binaryIcosahedralGroup ↦ (g.val 1).re) h
    have hval : (yG ^ 2).val 1 = icosianY ^ 2 := heval_pow ⟨icosianY, icosianY_mem_unitary⟩ 2
    rw [hval, pow_two] at h1
    dsimp [icosianY] at h1; nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  have hy5 : yG ^ 5 ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : binaryIcosahedralGroup ↦ (g.val 1).re) h
    have hval : (yG ^ 5).val 1 = icosianY ^ 5 := heval_pow ⟨icosianY, icosianY_mem_unitary⟩ 5
    rw [hval, icosianY_pow_five] at h1; norm_num at h1
  have hordY : orderOf yG = 10 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hy10; have hpos := orderOf_pos yG
    have hne1 : orderOf yG ≠ 1 := fun h ↦ hy2 (by rw [orderOf_eq_one_iff.mp h, one_pow])
    have hne2 : orderOf yG ≠ 2 := fun h ↦ hy2 (h ▸ pow_orderOf_eq_one yG)
    have hne5 : orderOf yG ≠ 5 := fun h ↦ hy5 (h ▸ pow_orderOf_eq_one yG)
    have hle := Nat.le_of_dvd (by decide) hdvd; interval_cases h : orderOf yG <;> simp_all
  have h6 : 6 ∣ Nat.card binaryIcosahedralGroup := hordX ▸ orderOf_dvd_natCard xG
  have h10 : 10 ∣ Nat.card binaryIcosahedralGroup := hordY ▸ orderOf_dvd_natCard yG
  have hdvd120 : 120 ∣ Nat.card binaryIcosahedralGroup := by
    simpa [show Nat.lcm (Nat.lcm 6 10) 8 = 120 by decide] using
      Nat.lcm_dvd (Nat.lcm_dvd h6 h10) eight_dvd_card_binaryIcosahedralGroup
  have hle := card_binaryIcosahedralGroup_le
  have hge := Nat.le_of_dvd Nat.card_pos hdvd120
  omega

/-- **The binary icosahedral group `2I` is perfect**: `Abelianization binaryIcosahedralGroup` is
trivial, because `x^3 = y^5 = (xy)^2` forces `x = y^2` and `y^5 = y^6` in any abelian quotient. -/
theorem subsingleton_abelianization_binaryIcosahedralGroup :
    Subsingleton (Group.Abelianization binaryIcosahedralGroup) := by
  let xG : binaryIcosahedralGroup := ⟨icosianXIsom, icosianXIsom_mem⟩
  let yG : binaryIcosahedralGroup := ⟨icosianYIsom, icosianYIsom_mem⟩
  have hxy_rel : (xG * yG) ^ 2 = xG ^ 3 := Subtype.ext <| by
    change (icosianXIsom * icosianYIsom) ^ 2 = icosianXIsom ^ 3
    rw [icosianXIsom_mul_icosianYIsom_sq, icosianXIsom_pow_three]
  have hyx_rel : yG ^ 5 = xG ^ 3 := Subtype.ext <| by
    change icosianYIsom ^ 5 = icosianXIsom ^ 3; rw [icosianYIsom_pow_five, icosianXIsom_pow_three]
  set a : Group.Abelianization binaryIcosahedralGroup := Group.Abelianization.of xG
  set b : Group.Abelianization binaryIcosahedralGroup := Group.Abelianization.of yG
  have hab1 : a ^ 2 * b ^ 2 = a ^ 3 := by
    simpa [a, b, mul_pow] using congrArg Group.Abelianization.of hxy_rel
  have hab2 : b ^ 5 = a ^ 3 := by simpa [a, b] using congrArg Group.Abelianization.of hyx_rel
  have ha_eq : a = b ^ 2 := mul_left_cancel (a := a ^ 2) (by rw [← pow_succ, hab1])
  have hb_eq : b = 1 := mul_left_cancel (a := b ^ 5) <| by
    rw [mul_one, ← pow_succ]; calc
      b ^ 6 = (b ^ 2) ^ 3 := by rw [← pow_mul]
      _ = a ^ 3 := by rw [ha_eq]
      _ = b ^ 5 := hab2.symm
  have ha1 : a = 1 := by rw [ha_eq, hb_eq, one_pow]
  have hall : ∀ g : binaryIcosahedralGroup, Group.Abelianization.of g = 1 := fun ⟨g, hg⟩ ↦ by
    have hle : binaryIcosahedralGroup ≤
        (Group.Abelianization.of (G := binaryIcosahedralGroup)).ker.map
          binaryIcosahedralGroup.subtype := by
      rw [binaryIcosahedralGroup, Subgroup.closure_le]
      rintro z (rfl | rfl); exacts [⟨xG, ha1, rfl⟩, ⟨yG, hb_eq, rfl⟩]
    obtain ⟨g', hg', hval⟩ := hle hg
    exact (Subtype.ext hval.symm : (⟨g, hg⟩ : binaryIcosahedralGroup) = g') ▸ hg'
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective z₁
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective z₂
  change Group.Abelianization.of g₁ = Group.Abelianization.of g₂; rw [hall g₁, hall g₂]

/-- The binary icosahedral group acts on `S³ ⊆ ℍ` by isometries. -/
instance instIsIsometricSMulBinaryIcosahedralGroup :
    IsIsometricSMul binaryIcosahedralGroup (sphere (0 : ℍ) 1) :=
  ⟨fun g ↦ g.val.isometry_unitSphereEquiv⟩

/-- The binary icosahedral group acts freely on `S³ ⊆ ℍ`. -/
instance instIsCancelSMulBinaryIcosahedralGroup :
    IsCancelSMul binaryIcosahedralGroup (sphere (0 : ℍ) 1) := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hx ↦ ?_
  obtain ⟨u, hu⟩ := binaryIcosahedralGroup_le_range g.property
  have hmul : (u : ℍ) * (x : ℍ) = (x : ℍ) := by
    simpa [Subgroup.smul_def, ← hu] using congrArg Subtype.val hx
  have hu1 : u = 1 := Subtype.ext <|
    mul_right_cancel₀ (ne_zero_of_mem_unit_sphere x) (hmul.trans (one_mul _).symm)
  exact Subtype.ext (by rw [← hu, hu1, map_one]; rfl)

/-- The binary icosahedral group acts properly discontinuously on `S³ ⊆ ℍ`. -/
instance instProperlyDiscontinuousSMulBinaryIcosahedralGroup :
    ProperlyDiscontinuousSMul binaryIcosahedralGroup (sphere (0 : ℍ) 1) :=
  inferInstance

/-- The binary icosahedral group acts on `S³ ⊆ ℍ` by analytic diffeomorphisms. -/
instance instContMDiffConstSMulBinaryIcosahedralGroup :
    ContMDiffConstSMul (𝓡 3) ω binaryIcosahedralGroup (sphere (0 : ℍ) 1) :=
  IsScalarTower.contMDiffConstSMul (ℍ ≃ₗᵢ[ℝ] ℍ)

end BinaryIcosahedralGroup

/-! ### 3. The Poincaré Homology Sphere `Σ(2, 3, 5) = S³ / 2I` -/

/-- The **Poincaré homology sphere** `Σ(2, 3, 5) = S³ / 2I`, defined as the orbit space of the unit
quaternion 3-sphere `Metric.sphere (0 : ℍ) 1` under the free isometric action of the binary
icosahedral group `TauCeti.binaryIcosahedralGroup`. -/
@[expose] def PoincareHomologySphere : Type :=
  MulAction.orbitRel.Quotient binaryIcosahedralGroup (sphere (0 : ℍ) 1)

namespace PoincareHomologySphere

/-- Quotient topology on `PoincareHomologySphere`. -/
instance instTopologicalSpace : TopologicalSpace PoincareHomologySphere :=
  inferInstanceAs (TopologicalSpace
    (MulAction.orbitRel.Quotient binaryIcosahedralGroup (sphere (0 : ℍ) 1)))

/-- `PoincareHomologySphere` is compact as a quotient of `S³(ℍ)`. -/
instance instCompactSpace : CompactSpace PoincareHomologySphere :=
  inferInstanceAs (CompactSpace
    (Quotient (MulAction.orbitRel binaryIcosahedralGroup (sphere (0 : ℍ) 1))))

/-- `PoincareHomologySphere` is Hausdorff. -/
instance instT2Space : T2Space PoincareHomologySphere :=
  inferInstanceAs (T2Space
    (Quotient (MulAction.orbitRel binaryIcosahedralGroup (sphere (0 : ℍ) 1))))

/-- `PoincareHomologySphere` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology PoincareHomologySphere :=
  ContinuousConstSMul.secondCountableTopology

/-- `PoincareHomologySphere` is path-connected as a quotient of `S³(ℍ)`. -/
instance instPathConnectedSpace : PathConnectedSpace PoincareHomologySphere := by
  have : PathConnectedSpace (sphere (0 : ℍ) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num
  exact inferInstanceAs (PathConnectedSpace
    (Quotient (MulAction.orbitRel binaryIcosahedralGroup (sphere (0 : ℍ) 1))))

/-- `PoincareHomologySphere` is connected. -/
instance instConnectedSpace : ConnectedSpace PoincareHomologySphere := inferInstance

/-- The canonical orbit projection `S³(ℍ) → Σ(2, 3, 5)`. -/
def mk : sphere (0 : ℍ) 1 → PoincareHomologySphere :=
  Quotient.mk (MulAction.orbitRel binaryIcosahedralGroup (sphere (0 : ℍ) 1))

/-- Definitional characterization of `PoincareHomologySphere.mk` as `Quotient.mk`. -/
theorem mk_def :
    mk = Quotient.mk (MulAction.orbitRel binaryIcosahedralGroup (sphere (0 : ℍ) 1)) :=
  (rfl)

/-- The orbit projection `mk : S³(ℍ) → Σ(2, 3, 5)` is surjective. -/
theorem mk_surjective : Function.Surjective mk := Quotient.mk_surjective

/-- Induction principle for points of `PoincareHomologySphere`. -/
@[elab_as_elim]
protected theorem inductionOn {motive : PoincareHomologySphere → Prop}
    (x : PoincareHomologySphere) (h : ∀ y : sphere (0 : ℍ) 1, motive (mk y)) : motive x :=
  Quotient.inductionOn x h

/-- Two points of `S³(ℍ)` have the same image in `Σ(2, 3, 5)` iff they lie in the same
`2I`-orbit. -/
@[simp]
theorem mk_eq_mk_iff (x y : sphere (0 : ℍ) 1) :
    mk x = mk y ↔ ∃ g : binaryIcosahedralGroup, g • y = x := by
  dsimp only [mk, PoincareHomologySphere]
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- The orbit projection `mk` is invariant under the action of `2I`. -/
@[simp]
theorem mk_smul (g : binaryIcosahedralGroup) (x : sphere (0 : ℍ) 1) : mk (g • x) = mk x :=
  Quotient.sound ⟨g, rfl⟩

/-- A `2I`-invariant function on `S³(ℍ)` descends to `Σ(2, 3, 5)`. -/
protected def lift {α : Sort*} (f : sphere (0 : ℍ) 1 → α)
    (h : ∀ (g : binaryIcosahedralGroup) x, f (g • x) = f x) : PoincareHomologySphere → α :=
  Quotient.lift f fun _ y hxy ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hxy); exact h g y

/-- Evaluating `PoincareHomologySphere.lift f h` on `mk x` recovers `f x`. -/
@[simp]
protected theorem lift_mk {α : Sort*} (f : sphere (0 : ℍ) 1 → α)
    (h : ∀ (g : binaryIcosahedralGroup) x, f (g • x) = f x) (x : sphere (0 : ℍ) 1) :
    PoincareHomologySphere.lift f h (mk x) = f x :=
  (rfl)

/-- The orbit projection `S³(ℍ) → Σ(2, 3, 5)` is a quotient covering map with group `2I`. -/
theorem isQuotientCoveringMap_mk : IsQuotientCoveringMap mk binaryIcosahedralGroup :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit projection `mk : S³(ℍ) → Σ(2, 3, 5)` is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap mk := isQuotientCoveringMap_mk.isCoveringMap

/-- The orbit projection `mk : S³(ℍ) → Σ(2, 3, 5)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous mk := isCoveringMap_mk.continuous

/-- The orbit projection `mk : S³(ℍ) → Σ(2, 3, 5)` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap mk := MulAction.isOpenQuotientMap_quotientMk

/-- Canonical `ℝ³`-valued atlas on `PoincareHomologySphere` descended from `S³(ℍ)`. -/
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) PoincareHomologySphere :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3))
    (MulAction.orbitRel.Quotient binaryIcosahedralGroup (sphere (0 : ℍ) 1)))

/-- **The Poincaré homology sphere is an analytic 3-manifold.** -/
instance instIsManifoldOmega : IsManifold (𝓡 3) ω PoincareHomologySphere :=
  inferInstanceAs (IsManifold (𝓡 3) ω
    (MulAction.orbitRel.Quotient binaryIcosahedralGroup (sphere (0 : ℍ) 1)))

/-- **The Poincaré homology sphere is a smooth (`C^∞`) 3-manifold.** -/
instance instIsManifoldInfty : IsManifold (𝓡 3) ∞ PoincareHomologySphere :=
  IsManifold.of_le (m := ∞) (n := ω) (by simp)

/-- The orbit projection `mk : S³(ℍ) → Σ(2, 3, 5)` is a real-analytic local diffeomorphism. -/
theorem isLocalDiffeomorph_mk : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω mk :=
  mk_def ▸ isLocalDiffeomorph_quotientMk

/-- **The Poincaré homology sphere is a closed connected 3-manifold.** -/
theorem isClosedConnectedThreeManifold : IsClosedConnectedThreeManifold PoincareHomologySphere :=
  TauCeti.isClosedConnectedThreeManifold PoincareHomologySphere

/-- **The Poincaré homology sphere is a spherical 3-manifold.** -/
theorem hasGeometricStructure_spherical :
    HasGeometricStructure PoincareHomologySphere .spherical := by
  let e : ℍ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple
  let ρ : binaryIcosahedralGroup →* Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (LinearIsometryEquiv.unitSphereIsomHom (n := 3)).comp
      { toFun g := (e.symm.trans g.val).trans e
        map_one' := by ext; simp
        map_mul' g g' := by ext; simp [LinearIsometryEquiv.mul_def] }
  let ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : ℍ) 1 :=
    sphereQuaternionHomeomorph.symm
  have hρ (g : binaryIcosahedralGroup) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ψ (ρ g • x) = g • ψ x := by ext1; simp [ψ, ρ, e, Subgroup.smul_def]
  have : Finite ρ.range := (Set.finite_range ρ).to_subtype
  have : IsCancelSMul ρ.range (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ x hx ↦ Subtype.ext ?_
    obtain ⟨g, hg⟩ := γ.property
    have hfix := congrArg ψ hx; rw [Subgroup.smul_def, ← hg, hρ] at hfix
    have hg1 : g = 1 :=
      isCancelSMul_iff_eq_one_of_smul_eq.1 instIsCancelSMulBinaryIcosahedralGroup g (ψ x) hfix
    rw [← hg, hg1, map_one, OneMemClass.coe_one]
  refine hasGeometricStructure_of_isQuotientMap (M := PoincareHomologySphere) (G := .spherical)
    ρ.range (f := mk ∘ ψ) (mk_def ▸ isQuotientMap_quotient_mk'.comp ψ.isQuotientMap) fun x y ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, mk_eq_mk_iff, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨ρ g, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩, ψ.injective ?_⟩
    rw [Subgroup.smul_def, Subgroup.coe_mk, hρ, hg]
  · rintro ⟨γ, hγ⟩
    obtain ⟨g, hg⟩ := γ.property
    refine ⟨g, ?_⟩; rw [← hγ]
    change g • ψ y = ψ ((γ : Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) • y)
    rw [← hg, hρ]

/-- **The fundamental group of `Σ(2, 3, 5)` is `(2I)ᵒᵖ`**, at any basepoint `x` with lift `e`. -/
def fundamentalGroupMulEquiv {x : PoincareHomologySphere} (e : mk ⁻¹' {x}) :
    FundamentalGroup PoincareHomologySphere x ≃* binaryIcosahedralGroupᵐᵒᵖ :=
  have : SimplyConnectedSpace (sphere (0 : ℍ) 1) := by
    refine simplyConnectedSpace_sphere ?_ 0 zero_le_one
    rw [← finrank_eq_rank, Quaternion.finrank_eq_four]; norm_num
  isQuotientCoveringMap_mk.fundamentalGroupEquiv e

/-- The fundamental group of the Poincaré homology sphere has order `120`. -/
theorem card_fundamentalGroup (x : PoincareHomologySphere) :
    Nat.card (FundamentalGroup PoincareHomologySphere x) = 120 := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  rw [Nat.card_congr (fundamentalGroupMulEquiv ⟨y, rfl⟩).toEquiv,
    Nat.card_congr MulOpposite.opEquiv.symm, card_binaryIcosahedralGroup]

/-- The fundamental group of the Poincaré homology sphere is nontrivial. -/
theorem nontrivial_fundamentalGroup (x : PoincareHomologySphere) :
    Nontrivial (FundamentalGroup PoincareHomologySphere x) := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  have : Nontrivial binaryIcosahedralGroupᵐᵒᵖ := MulOpposite.opEquiv.nontrivial
  exact (fundamentalGroupMulEquiv ⟨y, rfl⟩).toEquiv.nontrivial

/-- The Poincaré homology sphere is not simply connected. -/
theorem not_simplyConnectedSpace : ¬ SimplyConnectedSpace PoincareHomologySphere := by
  let x : PoincareHomologySphere := Classical.arbitrary _
  have := nontrivial_fundamentalGroup x
  exact not_simplyConnectedSpace_of_nontrivial_fundamentalGroup x

/-- **The Poincaré homology sphere is not homeomorphic to `S³`**. -/
theorem isEmpty_homeomorph_sphere_three :
    IsEmpty (PoincareHomologySphere ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e ↦ not_simplyConnectedSpace ?_⟩
  let _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- **Vanishing of integral first homology**: `H₁(Σ(2, 3, 5); ℤ) = 0`, by Hurewicz and
perfectness of `2I`. -/
theorem subsingleton_singularHomology_one :
    Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of PoincareHomologySphere)) := by
  let y : sphere (0 : ℍ) 1 := ⟨1, by simp⟩
  let x : PoincareHomologySphere := mk y
  have := subsingleton_abelianization_binaryIcosahedralGroup
  have hsubOp : Subsingleton (Group.Abelianization binaryIcosahedralGroupᵐᵒᵖ) := by
    refine ⟨fun z₁ z₂ ↦ ?_⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective z₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective z₂
    let φ : binaryIcosahedralGroup →* binaryIcosahedralGroupᵐᵒᵖ :=
      ⟨⟨fun g ↦ MulOpposite.op g⁻¹, by simp⟩, fun a b ↦ by simp [mul_inv_rev]⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a, φ a = g₁ := ⟨g₁.unop⁻¹, by simp [φ]⟩
    obtain ⟨a₂, ha₂⟩ : ∃ a, φ a = g₂ := ⟨g₂.unop⁻¹, by simp [φ]⟩
    change Group.Abelianization.of g₁ = Group.Abelianization.of g₂
    rw [← ha₁, ← ha₂, ← Group.Abelianization.map_of, ← Group.Abelianization.map_of]
    exact congrArg (Group.Abelianization.map φ) (Subsingleton.elim _ _)
  have hsubAb : Subsingleton (Group.Abelianization (FundamentalGroup PoincareHomologySphere x)) :=
    (fundamentalGroupMulEquiv ⟨y, rfl⟩).abelianizationCongr.toEquiv.subsingleton
  have hsubAdd : Subsingleton
      (Additive (Group.Abelianization (FundamentalGroup PoincareHomologySphere x))) :=
    Additive.ofMul.symm.subsingleton
  exact (HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of PoincareHomologySphere) x (RingEquiv.refl ℤ)).symm.toEquiv.subsingleton

private def orientation : Manifold.Orientation (𝓡 3) PoincareHomologySphere (Fin 3) :=
  (Quaternion.orthonormalBasisOneIJK.toBasis.orientation.sphereOrientation).quotient fun g x ↦ by
    obtain ⟨u, hu⟩ := binaryIcosahedralGroup_le_range g.property
    have hsmul : ((g • ·) : sphere (0 : ℍ) 1 → sphere (0 : ℍ) 1) =
        ((quaternionLeftMulIsom u) • ·) :=
      funext fun y ↦ Subtype.ext (by simp [Subgroup.smul_def, ← hu])
    rw [hsmul]; exact isOrientationPreservingAt_quaternionLeftMulIsom u x

/-- **The Poincaré homology sphere is orientable.** -/
theorem orientable : Orientable (𝓡 3) PoincareHomologySphere := by
  constructor; rw [finrank_euclideanSpace_fin]; exact ⟨orientation⟩

/-- **The Poincaré homology sphere is a rational homology 3-sphere**: in every degree `k : ℕ`,
`H_k(Σ(2, 3, 5); ℚ) ≃ₗ[ℚ] H_k(S³; ℚ)`. -/
theorem isHomologySphere_rat : TopologicalSpace.IsHomologySphere ℚ 3 PoincareHomologySphere := by
  refine ⟨fun k ↦ ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hpcS3 : PathConnectedSpace (TopCat.sphere.{0} 3) := by
      have hpcE : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 4))) 1) := by
        refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
        rw [← finrank_eq_rank, finrank_euclideanSpace_ulift_fin]; norm_num
      have himg := isPathConnected_univ.image (f := (diskBoundaryHomeomorph 4).symm)
        (diskBoundaryHomeomorph 4).symm.continuous
      rw [Set.image_univ, (diskBoundaryHomeomorph 4).symm.surjective.range_eq] at himg
      exact pathConnectedSpace_iff_univ.mpr himg
    let eP : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of PoincareHomologySphere) ≅ ModuleCat.of ℚ ℚ :=
      { hom := (TopCat.of PoincareHomologySphere).singularHomology₀ε (ModuleCat.of ℚ ℚ)
        inv := singularHomology₀Section (ModuleCat.of ℚ ℚ) (Classical.arbitrary _)
        hom_inv_id := singularHomology₀ε_singularHomology₀Section _ _
        inv_hom_id := singularHomology₀Section_singularHomology₀ε _ _ }
    let eS3 : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.sphere.{0} 3) ≅ ModuleCat.of ℚ ℚ :=
      { hom := (TopCat.sphere.{0} 3).singularHomology₀ε (ModuleCat.of ℚ ℚ)
        inv := singularHomology₀Section (ModuleCat.of ℚ ℚ) (Classical.arbitrary _)
        hom_inv_id := singularHomology₀ε_singularHomology₀Section _ _
        inv_hom_id := singularHomology₀Section_singularHomology₀ε _ _ }
    exact ⟨(eP ≪≫ eS3.symm).toLinearEquiv⟩
  · by_cases hk3 : k = 3
    · subst hk3
      have : IsManifold (𝓡 3) 1 PoincareHomologySphere := IsManifold.of_le (m := 1) (n := ω)
        (by simp)
      let ho := orientation.toHomologicalOrientation (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
        (finrank_euclideanSpace_fin (𝕜 := ℝ))
      let e1 := ho.rationalFundamentalClassEquiv (finrank_euclideanSpace_fin (𝕜 := ℝ))
      let e2 :
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) 3).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.sphere.{0} 3)) ≃ₗ[ℚ] ℚ :=
        (((reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) 2).app (TopCat.sphere.{0} 3)).symm ≪≫
          reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℚ ℚ) 3).toLinearEquiv
      exact ⟨e1.symm.trans e2.symm⟩
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hzeroS3 : Limits.IsZero
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.sphere.{0} 3)) :=
        isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of ℚ ℚ) hk3
      have hhomeo : sphere (0 : ℍ) 1 ≃ₜ TopCat.sphere.{0} 3 :=
        (sphereHomeomorphOfFinrankEq
          (Quaternion.finrank_eq_four.trans (finrank_euclideanSpace_ulift_fin.{0} 4).symm)).trans
          (diskBoundaryHomeomorph 4).symm
      have hzeroH : Limits.IsZero
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.of (sphere (0 : ℍ) 1))) :=
        hzeroS3.of_iso
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).mapIso
            (TopCat.isoOfHomeo hhomeo))
      let p : TopCat.of (sphere (0 : ℍ) 1) ⟶ TopCat.of PoincareHomologySphere :=
        TopCat.ofHom ⟨mk, continuous_mk⟩
      have hp : IsCoveringMap p := isCoveringMap_mk
      have hfib : ∀ b : PoincareHomologySphere, Nonempty (binaryIcosahedralGroup ≃ (p ⁻¹' {b})) :=
        fun b ↦ by
          obtain ⟨y, rfl⟩ := mk_surjective b
          refine ⟨Equiv.ofBijective (fun g ↦ ⟨g • y, by simp [p]⟩) ⟨fun g₁ g₂ h ↦ ?_, ?_⟩⟩
          · have h' : g₁ • y = g₂ • y := congrArg Subtype.val h
            exact inv_mul_eq_one.mp <| isCancelSMul_iff_eq_one_of_smul_eq.mp
              instIsCancelSMulBinaryIcosahedralGroup (g₁⁻¹ * g₂) y
              (by rw [mul_smul, ← h', inv_smul_smul])
          · rintro ⟨z, hz⟩
            obtain ⟨g, hg⟩ := (mk_eq_mk_iff z y).mp hz; exact ⟨g, Subtype.ext hg⟩
      have hfin : ∀ b : TopCat.of PoincareHomologySphere, Finite ↥(p ⁻¹' {b}) := fun b ↦
        (hfib b).elim fun e ↦ Finite.of_equiv binaryIcosahedralGroup e
      have hcard : ∀ b : TopCat.of PoincareHomologySphere, Nat.card (p ⁻¹' {b}) = 120 := fun b ↦
        (hfib b).elim fun e ↦ (Nat.card_congr e.symm).trans card_binaryIcosahedralGroup
      have htr := hp.homologyMap_singularTransfer_comp_homologyMap hfin (ModuleCat.of ℚ ℚ)
        hcard (q + 1)
      have hpzero : SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of ℚ ℚ) (q + 1) = 0 :=
        hzeroH.eq_of_src _ 0
      rw [hpzero, Limits.comp_zero] at htr
      have hsubP : Subsingleton
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.of PoincareHomologySphere)) := by
        refine ⟨fun u v ↦ ?_⟩
        have h0 : ∀ w : (((TopCat.toSSet.obj (TopCat.of PoincareHomologySphere)).chainComplex
            (ModuleCat.of ℚ ℚ)).homology (q + 1)), w = 0 := fun w ↦ by
          have hw := congrArg (fun f ↦ f.hom w) htr.symm
          simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero,
            LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply] at hw
          have hq120 : ((120 : ℕ) : ℚ) • w = 0 := by rwa [Nat.cast_smul_eq_nsmul]
          exact (smul_eq_zero.mp hq120).resolve_left (by norm_num)
        exact (h0 u).trans (h0 v).symm
      have hsubS3 : Subsingleton
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj
            (TopCat.sphere.{0} 3)) :=
        ModuleCat.isZero_iff_subsingleton.mp hzeroS3
      exact ⟨LinearEquiv.ofBijective (0 : _ →ₗ[ℚ] _)
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩⟩

end PoincareHomologySphere

/-! ### 4. standard Lean axioms `S³` Base-Case and Three-Manifold Sharpness Witnesses -/

section SharpnessWitnesses

/-- The round 3-sphere `S³ ⊆ ℝ⁴` is simply connected. -/
theorem simplyConnectedSpace_sphere_three :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)

/-- The round 3-sphere `S³ ⊆ ℝ⁴` is a closed connected 3-manifold. -/
theorem isClosedConnectedThreeManifold_sphere_three :
    IsClosedConnectedThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  exact isClosedConnectedThreeManifold (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The round 3-sphere `S³ ⊆ ℝ⁴` is orientable. -/
theorem orientable_sphere_three :
    Orientable (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  orientable_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)

/-- The round 3-sphere `S³ ⊆ ℝ⁴` admits a spherical geometric structure. -/
theorem hasGeometricStructure_spherical_sphere_three :
    HasGeometricStructure (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) .spherical :=
  hasGeometricStructure_space .spherical

/-- **Compactness sharpness (`ℝ³`)**: `ℝ³` is simply connected and connected, but non-compact and
hence not homeomorphic to `S³`. -/
theorem isEmpty_homeomorph_euclideanSpace_three_sphere_three :
    IsEmpty (EuclideanSpace ℝ (Fin 3) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun e ↦ not_compactSpace_iff.mpr
    (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3))) e.symm.compactSpace⟩

/-- **Compactness sharpness (`ℝ³ \ {0}`)**: `PuncturedNormed ℝ³` is simply connected and connected,
but non-compact (`≃ₜ S² × ℝ`) and hence not homeomorphic to `S³`. -/
theorem isEmpty_homeomorph_puncturedEuclidean_three_sphere_three :
    IsEmpty (PuncturedNormed (EuclideanSpace ℝ (Fin 3)) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : CompactSpace (PuncturedNormed (EuclideanSpace ℝ (Fin 3))) := e.symm.compactSpace
  have _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :=
    (hopfPolarHomeomorph (EuclideanSpace ℝ (Fin 3)) one_lt_two).symm.compactSpace
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)
    ((Prod.snd_surjective (α := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (β := ℝ)).compactSpace
      continuous_snd)

/-- **Connectedness sharpness (`Bool × S³`)**: two disjoint copies of `S³` form a compact smooth
3-manifold, disconnected and hence not homeomorphic to `S³`. -/
theorem isEmpty_homeomorph_bool_prod_sphere_three :
    IsEmpty (Bool × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    NormedSpace.sphere_nonempty_rclike ℝ zero_le_one
  have hpre : _root_.IsPreconnected (Set.univ : Set Bool) := by
    have himg := isPreconnected_univ.image (f := Prod.fst ∘ e.symm)
      (continuous_fst.comp e.symm.continuous).continuousOn
    have hsurj : Function.Surjective (Prod.fst ∘ e.symm) :=
      (Prod.fst_surjective (α := Bool) (β := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).comp
        e.symm.surjective
    rwa [Set.image_univ, hsurj.range_eq] at himg
  obtain ⟨_, -, ht, hf⟩ :=
    hpre {true} {false} (isOpen_discrete _) (isOpen_discrete _) (fun b _ ↦ by cases b <;> simp)
      ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
  exact Bool.false_ne_true (hf.symm.trans ht)

/-- **Simple-connectivity sharpness (lens spaces `L(m; ℓ₀, ℓ₁)`)**: for every `m ≥ 2` and every
weight pair `ℓ : Fin 2 → (ZMod m)ˣ`, `LensSpace m ℓ` is a closed connected smooth spherical
3-manifold that is not simply connected and hence not homeomorphic to `S³`. -/
theorem isEmpty_homeomorph_lensSpace_sphere_three (m : ℕ) [NeZero m] (ℓ : Fin 2 → (ZMod m)ˣ)
    (hm : 2 ≤ m) :
    IsEmpty (LensSpace m ℓ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e ↦ LensSpace.not_simplyConnectedSpace m ℓ le_rfl (by omega) ?_⟩
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_three
  exact e.toHomotopyEquiv.simplyConnectedSpace

end SharpnessWitnesses

end TauCeti

end
