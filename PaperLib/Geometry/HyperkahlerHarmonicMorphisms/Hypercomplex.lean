/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Geometry.Symplectic.CompatibleMetric

/-!
# Linear Hypercomplex Structures, Twistor Spheres, and Hyperhermitian Forms

Fiberwise linear algebra of hypercomplex and hyperhermitian real vector spaces and inner product
spaces: Hamilton's quaternion relations, the two-sphere of twistor almost complex structures,
quaternionic commutation trace-vanishing, compatible symplectic two-forms, quaternionic orthonormal
frames, and the holomorphic symplectic `(2, 0)`-form.

## Main declarations

* `TauCeti.euclidCross`: Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` bridged to
  `crossProduct`.
* `TauCeti.LinearHypercomplexStructure`: bundled triple `(I, J, K)` of pointwise almost complex
  structures satisfying `I ∘ J = K`.
* `TauCeti.LinearHypercomplexStructure.twistorEndo`: directional twistor endomorphism
  `J_a = a_0 • I + a_1 • J + a_2 • K` for `a : EuclideanSpace ℝ (Fin 3)`.
* `TauCeti.LinearHypercomplexStructure.toQuaternionBasis`,
  `TauCeti.LinearHypercomplexStructure.toQuaternionAlgHom`,
  `TauCeti.LinearHypercomplexStructure.quaternionModule`, and
  `TauCeti.LinearHypercomplexStructure.dvd_finrank`: unital `ℝ`-algebra morphism
  `ℍ →ₐ[ℝ] Module.End ℝ V`, induced left `ℍ`-module structure, and divisibility `4 ∣ finrank ℝ V`.
* `TauCeti.LinearHypercomplexStructure.twistorEndo_comp_twistorEndo`,
  `TauCeti.LinearHypercomplexStructure.twistorAlmostComplex`, and
  `TauCeti.LinearHypercomplexStructure.rotate`: Clifford--cross-product composition law, unit
  twistor two-sphere of almost complex structures, and rotated hypercomplex triples.
* `TauCeti.LinearHypercomplexStructure.trace_twistorEndo_comp_eq_zero`: trace vanishing
  `trace (J_a ∘ A) = 0` for endomorphisms commuting with `(I, J)`.
* `TauCeti.LinearHypercomplexStructure.IsHyperhermitian`,
  `TauCeti.LinearHypercomplexStructure.fundamentalForm`,
  `TauCeti.LinearHypercomplexStructure.IsHyperhermitian.twistorSymplecticForm`, and
  `TauCeti.LinearHypercomplexStructure.complexSymplecticForm`: hyperhermitian compatibility,
  twistor symplectic forms, quaternionic frame orthogonality, and nondegenerate `(2, 0)`-form.
* `TauCeti.leftQuatHypercomplex`, `TauCeti.rightQuatHypercomplex`, and
  `TauCeti.rescaledQuatHypercomplex`: canonical left/right quaternionic hyperhermitian models on
  `PiLp 2 (fun _ : ι ↦ ℍ)` and a concrete non-hyperhermitian witness on `ℍ`.
-/

public section

open WithLp
open scoped Matrix Quaternion RealInnerProductSpace
namespace TauCeti

/-! ### Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` -/
section EuclidCross
/-- The Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`, transporting `crossProduct` across
`WithLp`. -/
@[expose] noncomputable def euclidCross (a b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := toLp 2 (ofLp a ⨯₃ ofLp b)

/-- Defining formula for `euclidCross` via `WithLp` and `crossProduct`. -/
theorem euclidCross_def (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b = toLp 2 (ofLp a ⨯₃ ofLp b) := rfl

@[simp, grind =] theorem ofLp_euclidCross (a b : EuclideanSpace ℝ (Fin 3)) :
    ofLp (euclidCross a b) = ofLp a ⨯₃ ofLp b := rfl

@[simp, grind =] theorem euclidCross_apply_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp, grind =] theorem euclidCross_apply_one (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp, grind =] theorem euclidCross_apply_two (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

@[simp] theorem euclidCross_self (a : EuclideanSpace ℝ (Fin 3)) : euclidCross a a = 0 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

@[simp] theorem euclidCross_zero_left (b : EuclideanSpace ℝ (Fin 3)) : euclidCross 0 b = 0 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

@[simp] theorem euclidCross_zero_right (a : EuclideanSpace ℝ (Fin 3)) : euclidCross a 0 = 0 :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

/-- Skew-symmetry of the Euclidean cross product on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidCross_anticomm (a b : EuclideanSpace ℝ (Fin 3)) :
    euclidCross b a = -euclidCross a b := PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

/-- Lagrange's norm-squared identity `‖a × b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_sq_euclidCross (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖euclidCross a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (⟪a, b⟫) ^ 2 := by
  simp_rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    RCLike.re_to_real, ofLp_euclidCross, cross_dot_cross, dotProduct_comm (ofLp b) (ofLp a), sq]

/-- The cross product of two orthogonal unit vectors in `EuclideanSpace ℝ (Fin 3)` has unit norm. -/
theorem norm_euclidCross_of_norm_eq_one {a b : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) : ‖euclidCross a b‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by rw [norm_sq_euclidCross, ha, hb, hab]; ring

private lemma inner_euclid_fin_three (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
end EuclidCross

/-! ### Linear hypercomplex structures and Hamilton's relations -/
/-- A linear hypercomplex structure on a real module `V` consists of three pointwise almost complex
structures `structI`, `structJ`, and `structK` satisfying `structI ∘ structJ = structK`. -/
@[ext] structure LinearHypercomplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The first almost complex structure `I`, satisfying `I ^ 2 = -id`. -/
  structI : AlmostComplexStructure V
  /-- The second almost complex structure `J`, satisfying `J ^ 2 = -id`. -/
  structJ : AlmostComplexStructure V
  /-- The third almost complex structure `K`, satisfying `K ^ 2 = -id`. -/
  structK : AlmostComplexStructure V
  /-- Hamilton's composition law `I ∘ J = K`. -/
  comp_structI_structJ : structI.toLinearMap.comp structJ.toLinearMap = structK.toLinearMap
namespace LinearHypercomplexStructure
section Module
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
/-- Two linear hypercomplex structures with equal `I` and `J` components are equal, since
`K = I ∘ J` is uniquely determined. -/
theorem ext_of_structI_structJ {H₁ H₂ : LinearHypercomplexStructure V}
    (hI : H₁.structI = H₂.structI) (hJ : H₁.structJ = H₂.structJ) : H₁ = H₂ :=
  LinearHypercomplexStructure.ext hI hJ <| AlmostComplexStructure.toLinearMap_injective <| by
    rw [← H₁.comp_structI_structJ, ← H₂.comp_structI_structJ, hI, hJ]

@[simp, grind =] theorem structI_apply_structJ (H : LinearHypercomplexStructure V) (v : V) :
    H.structI (H.structJ v) = H.structK v := LinearMap.congr_fun H.comp_structI_structJ v

/-- Hamilton's composition identity `I ∘ K = -J` at the linear-map level. -/
theorem comp_structI_structK (H : LinearHypercomplexStructure V) :
    H.structI.toLinearMap.comp H.structK.toLinearMap = -H.structJ.toLinearMap :=
  LinearMap.ext fun v ↦ by
    change H.structI (H.structK v) = -H.structJ v
    rw [← H.structI_apply_structJ, H.structI.apply_apply]

@[simp, grind =] theorem structI_apply_structK (H : LinearHypercomplexStructure V) (v : V) :
    H.structI (H.structK v) = -H.structJ v := LinearMap.congr_fun H.comp_structI_structK v

/-- Hamilton's composition identity `K ∘ J = -I` at the linear-map level. -/
theorem comp_structK_structJ (H : LinearHypercomplexStructure V) :
    H.structK.toLinearMap.comp H.structJ.toLinearMap = -H.structI.toLinearMap :=
  LinearMap.ext fun v ↦ by
    change H.structK (H.structJ v) = -H.structI v
    rw [← H.structI_apply_structJ, H.structJ.apply_apply, map_neg]

@[simp, grind =] theorem structK_apply_structJ (H : LinearHypercomplexStructure V) (v : V) :
    H.structK (H.structJ v) = -H.structI v := LinearMap.congr_fun H.comp_structK_structJ v

/-- Hamilton's anticommutation identity `J ∘ I = -K` at the linear-map level. -/
theorem comp_structJ_structI (H : LinearHypercomplexStructure V) :
    H.structJ.toLinearMap.comp H.structI.toLinearMap = -H.structK.toLinearMap :=
  LinearMap.ext fun v ↦ H.structI.injective <| H.structK.injective <| by
    change H.structK (H.structI (H.structJ (H.structI v))) = H.structK (H.structI (-H.structK v))
    rw [H.structI_apply_structJ, H.structK.apply_apply, map_neg, H.structI_apply_structK, neg_neg,
      H.structK_apply_structJ]

@[simp, grind =] theorem structJ_apply_structI (H : LinearHypercomplexStructure V) (v : V) :
    H.structJ (H.structI v) = -H.structK v := LinearMap.congr_fun H.comp_structJ_structI v

/-- Hamilton's cyclic composition identity `J ∘ K = I` at the linear-map level. -/
theorem comp_structJ_structK (H : LinearHypercomplexStructure V) :
    H.structJ.toLinearMap.comp H.structK.toLinearMap = H.structI.toLinearMap :=
  LinearMap.ext fun v ↦ by
    change H.structJ (H.structK v) = H.structI v
    rw [← neg_neg (H.structK v), ← H.structJ_apply_structI, map_neg, H.structJ.apply_apply, neg_neg]

@[simp, grind =] theorem structJ_apply_structK (H : LinearHypercomplexStructure V) (v : V) :
    H.structJ (H.structK v) = H.structI v := LinearMap.congr_fun H.comp_structJ_structK v

/-- Hamilton's cyclic composition identity `K ∘ I = J` at the linear-map level. -/
theorem comp_structK_structI (H : LinearHypercomplexStructure V) :
    H.structK.toLinearMap.comp H.structI.toLinearMap = H.structJ.toLinearMap :=
  LinearMap.ext fun v ↦ by
    change H.structK (H.structI v) = H.structJ v
    rw [← neg_neg (H.structK (H.structI v)), ← H.structJ_apply_structI, H.structI.apply_apply,
      map_neg, neg_neg]

@[simp, grind =] theorem structK_apply_structI (H : LinearHypercomplexStructure V) (v : V) :
    H.structK (H.structI v) = H.structJ v := LinearMap.congr_fun H.comp_structK_structI v

/-- Cyclic permutation `(J, K, I)` of a linear hypercomplex structure `(I, J, K)`. -/
@[expose] def cycle (H : LinearHypercomplexStructure V) : LinearHypercomplexStructure V :=
  ⟨H.structJ, H.structK, H.structI, H.comp_structJ_structK⟩

@[simp] theorem cycle_structI (H : LinearHypercomplexStructure V) : H.cycle.structI = H.structJ :=
  rfl

@[simp] theorem cycle_structJ (H : LinearHypercomplexStructure V) : H.cycle.structJ = H.structK :=
  rfl

@[simp] theorem cycle_structK (H : LinearHypercomplexStructure V) : H.cycle.structK = H.structI :=
  rfl

/-- Transport a linear hypercomplex structure across a real linear equivalence `e : V ≃ₗ[ℝ] W` by
conjugating each almost complex structure. -/
@[expose] def congr (e : V ≃ₗ[ℝ] W) (H : LinearHypercomplexStructure V) :
    LinearHypercomplexStructure W where
  structI := ⟨e.conj H.structI.toLinearMap, LinearMap.ext fun w ↦ by simp⟩
  structJ := ⟨e.conj H.structJ.toLinearMap, LinearMap.ext fun w ↦ by simp⟩
  structK := ⟨e.conj H.structK.toLinearMap, LinearMap.ext fun w ↦ by simp⟩
  comp_structI_structJ := LinearMap.ext fun w ↦ by simp

@[simp, grind =] theorem congr_structI_apply (e : V ≃ₗ[ℝ] W) (H : LinearHypercomplexStructure V)
    (w : W) : (H.congr e).structI w = e (H.structI (e.symm w)) := rfl

@[simp, grind =] theorem congr_structJ_apply (e : V ≃ₗ[ℝ] W) (H : LinearHypercomplexStructure V)
    (w : W) : (H.congr e).structJ w = e (H.structJ (e.symm w)) := rfl

@[simp, grind =] theorem congr_structK_apply (e : V ≃ₗ[ℝ] W) (H : LinearHypercomplexStructure V)
    (w : W) : (H.congr e).structK w = e (H.structK (e.symm w)) := rfl

/-! ### Quaternion algebra basis, left `ℍ`-module structure, and real dimension divisibility -/
/-- A linear hypercomplex structure on `V` determines a `QuaternionAlgebra.Basis` of
`Module.End ℝ V` with parameters `(-1, 0, -1)`. -/
@[expose] def toQuaternionBasis (H : LinearHypercomplexStructure V) :
    QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) (0 : ℝ) (-1 : ℝ) :=
  { i := H.structI.toLinearMap, j := H.structJ.toLinearMap, k := H.structK.toLinearMap
    i_mul_i := by simp
    j_mul_j := by simp
    i_mul_j := H.comp_structI_structJ
    j_mul_i := by simpa [Module.End.mul_eq_comp] using H.comp_structJ_structI }

@[simp] theorem toQuaternionBasis_i (H : LinearHypercomplexStructure V) :
    H.toQuaternionBasis.i = H.structI.toLinearMap := rfl

@[simp] theorem toQuaternionBasis_j (H : LinearHypercomplexStructure V) :
    H.toQuaternionBasis.j = H.structJ.toLinearMap := rfl

@[simp] theorem toQuaternionBasis_k (H : LinearHypercomplexStructure V) :
    H.toQuaternionBasis.k = H.structK.toLinearMap := rfl

/-- Unital `ℝ`-algebra homomorphism `ℍ →ₐ[ℝ] Module.End ℝ V` induced by a linear hypercomplex
structure `H = (I, J, K)`, sending `⟨q₀, q₁, q₂, q₃⟩` to `q₀ • id + q₁ • I + q₂ • J + q₃ • K`. -/
@[expose] def toQuaternionAlgHom (H : LinearHypercomplexStructure V) : ℍ →ₐ[ℝ] Module.End ℝ V :=
  H.toQuaternionBasis.liftHom

/-- Defining formula for `toQuaternionAlgHom` in terms of real and imaginary components. -/
theorem toQuaternionAlgHom_def (H : LinearHypercomplexStructure V) (q : ℍ) :
    H.toQuaternionAlgHom q =
      q.re • LinearMap.id + q.imI • H.structI.toLinearMap + q.imJ • H.structJ.toLinearMap +
        q.imK • H.structK.toLinearMap := rfl

@[simp, grind =] theorem toQuaternionAlgHom_apply_apply (H : LinearHypercomplexStructure V)
    (q : ℍ) (v : V) : H.toQuaternionAlgHom q v =
      q.re • v + q.imI • H.structI v + q.imJ • H.structJ v + q.imK • H.structK v := rfl

/-- The left `ℍ`-module structure on `V` induced by a linear hypercomplex structure `H` via
`Module.compHom V H.toQuaternionAlgHom.toRingHom`. -/
@[expose, implicit_reducible] def quaternionModule (H : LinearHypercomplexStructure V) :
    Module ℍ V := Module.compHom V H.toQuaternionAlgHom.toRingHom

/-- Scalar multiplication formula in `H.quaternionModule`. -/
theorem quaternionModule_smul_def (H : LinearHypercomplexStructure V) (q : ℍ) (v : V) :
    let _ := H.quaternionModule
    q • v = q.re • v + q.imI • H.structI v + q.imJ • H.structJ v + q.imK • H.structK v := by
  let _ := H.quaternionModule; rfl

/-- Compatibility of `H.quaternionModule` with the ambient `ℝ`-module structure on `V`. -/
theorem quaternionModule_isScalarTower (H : LinearHypercomplexStructure V) :
    let _ := H.quaternionModule
    IsScalarTower ℝ ℍ V := by
  let _ := H.quaternionModule
  refine IsScalarTower.of_algebraMap_smul fun r v ↦ ?_
  rw [MulAction.compHom_smul_def, Module.End.smul_def]
  change (H.toQuaternionAlgHom (algebraMap ℝ ℍ r)) v = r • v
  rw [H.toQuaternionAlgHom.commutes]; rfl

/-- Any finite-dimensional real vector space admitting a linear hypercomplex structure has real
dimension divisible by `4`. -/
theorem dvd_finrank [FiniteDimensional ℝ V] (H : LinearHypercomplexStructure V) :
    4 ∣ Module.finrank ℝ V := by
  let _ := H.quaternionModule
  have _ := H.quaternionModule_isScalarTower
  have _ : Module.Finite ℍ V := Module.Finite.of_restrictScalars_finite ℝ ℍ V
  have _ : Module.Free ℍ V := Module.Free.of_divisionRing ℍ V
  have h := Module.finrank_mul_finrank ℝ ℍ V
  rw [Quaternion.finrank_eq_four] at h; exact ⟨Module.finrank ℍ V, h.symm⟩

/-! ### Twistor endomorphism family, Clifford law, and two-sphere of almost complex structures -/
/-- The twistor endomorphism `J_a = a_0 • I + a_1 • J + a_2 • K` on `V` in direction
`a : EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def twistorEndo (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) : V →ₗ[ℝ] V :=
  a 0 • H.structI.toLinearMap + a 1 • H.structJ.toLinearMap + a 2 • H.structK.toLinearMap

/-- Defining formula for `twistorEndo`. -/
theorem twistorEndo_def (H : LinearHypercomplexStructure V) (a : EuclideanSpace ℝ (Fin 3)) :
    H.twistorEndo a =
      a 0 • H.structI.toLinearMap + a 1 • H.structJ.toLinearMap + a 2 • H.structK.toLinearMap :=
  rfl

@[simp, grind =] theorem twistorEndo_apply (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) (v : V) :
    H.twistorEndo a v = a 0 • H.structI v + a 1 • H.structJ v + a 2 • H.structK v := rfl

@[simp] theorem twistorEndo_zero (H : LinearHypercomplexStructure V) : H.twistorEndo 0 = 0 :=
  LinearMap.ext fun v ↦ by simp

@[simp] theorem twistorEndo_add (H : LinearHypercomplexStructure V)
    (a b : EuclideanSpace ℝ (Fin 3)) : H.twistorEndo (a + b) = H.twistorEndo a + H.twistorEndo b :=
  LinearMap.ext fun v ↦ by
    simp only [twistorEndo_apply, PiLp.add_apply, LinearMap.add_apply, add_smul]; abel

@[simp] theorem twistorEndo_neg (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) : H.twistorEndo (-a) = -H.twistorEndo a :=
  LinearMap.ext fun v ↦ by
    simp only [twistorEndo_apply, PiLp.neg_apply, LinearMap.neg_apply, neg_smul]; abel

@[simp] theorem twistorEndo_sub (H : LinearHypercomplexStructure V)
    (a b : EuclideanSpace ℝ (Fin 3)) : H.twistorEndo (a - b) = H.twistorEndo a - H.twistorEndo b :=
  by rw [sub_eq_add_neg, twistorEndo_add, twistorEndo_neg, sub_eq_add_neg]

@[simp] theorem twistorEndo_smul (H : LinearHypercomplexStructure V) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) : H.twistorEndo (c • a) = c • H.twistorEndo a :=
  LinearMap.ext fun v ↦ by
    simp only [twistorEndo_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.smul_apply, mul_smul,
      smul_add]

@[simp] theorem twistorEndo_single_zero (H : LinearHypercomplexStructure V) (c : ℝ) :
    H.twistorEndo (EuclideanSpace.single 0 c) = c • H.structI.toLinearMap :=
  LinearMap.ext fun v ↦ by simp

@[simp] theorem twistorEndo_single_one (H : LinearHypercomplexStructure V) (c : ℝ) :
    H.twistorEndo (EuclideanSpace.single 1 c) = c • H.structJ.toLinearMap :=
  LinearMap.ext fun v ↦ by simp

@[simp] theorem twistorEndo_single_two (H : LinearHypercomplexStructure V) (c : ℝ) :
    H.twistorEndo (EuclideanSpace.single 2 c) = c • H.structK.toLinearMap :=
  LinearMap.ext fun v ↦ by simp

/-- **Twistor Clifford--cross-product composition law**: for all `a, b : EuclideanSpace ℝ (Fin 3)`,
`J_a ∘ J_b = -⟪a, b⟫ • id + J_{a × b}`. -/
theorem twistorEndo_comp_twistorEndo (H : LinearHypercomplexStructure V)
    (a b : EuclideanSpace ℝ (Fin 3)) : (H.twistorEndo a).comp (H.twistorEndo b) =
      (-⟪a, b⟫) • LinearMap.id + H.twistorEndo (euclidCross a b) := by
  ext v
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    twistorEndo_apply, map_add, map_smul, AlmostComplexStructure.apply_apply, structI_apply_structJ,
    structI_apply_structK, structJ_apply_structI, structJ_apply_structK, structK_apply_structI,
    structK_apply_structJ, euclidCross_apply_zero, euclidCross_apply_one, euclidCross_apply_two,
    inner_euclid_fin_three]; module

/-- Pointwise evaluation of `twistorEndo_comp_twistorEndo`. -/
theorem twistorEndo_apply_twistorEndo (H : LinearHypercomplexStructure V)
    (a b : EuclideanSpace ℝ (Fin 3)) (v : V) :
    H.twistorEndo a (H.twistorEndo b v) = (-⟪a, b⟫) • v + H.twistorEndo (euclidCross a b) v :=
  LinearMap.congr_fun (H.twistorEndo_comp_twistorEndo a b) v

/-- **Twistor square identity**: `(J_a) ^ 2 = -(‖a‖ ^ 2 • id)` for every
`a : EuclideanSpace ℝ (Fin 3)`. -/
theorem twistorEndo_sq (H : LinearHypercomplexStructure V) (a : EuclideanSpace ℝ (Fin 3)) :
    (H.twistorEndo a).comp (H.twistorEndo a) = -((‖a‖ ^ 2) • (LinearMap.id : V →ₗ[ℝ] V)) := by
  rw [H.twistorEndo_comp_twistorEndo, euclidCross_self, H.twistorEndo_zero, add_zero,
    real_inner_self_eq_norm_sq, neg_smul]

/-- Pointwise evaluation of `twistorEndo_sq`. -/
theorem twistorEndo_apply_self (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) (v : V) : H.twistorEndo a (H.twistorEndo a v) = -(‖a‖ ^ 2) • v :=
  by simpa using LinearMap.congr_fun (H.twistorEndo_sq a) v

/-- **Twistor Clifford anticommutation law**: `J_a ∘ J_b + J_b ∘ J_a = (-2 * ⟪a, b⟫) • id`. -/
theorem twistorEndo_anticomm (H : LinearHypercomplexStructure V)
    (a b : EuclideanSpace ℝ (Fin 3)) :
    (H.twistorEndo a).comp (H.twistorEndo b) + (H.twistorEndo b).comp (H.twistorEndo a) =
      (-2 * ⟪a, b⟫) • LinearMap.id := by
  rw [H.twistorEndo_comp_twistorEndo, H.twistorEndo_comp_twistorEndo, real_inner_comm b a,
    euclidCross_anticomm, H.twistorEndo_neg]; ext v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply]
  module

/-- Every unit vector `a ∈ Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)` defines an almost
complex structure `J_a` on `V`. -/
@[expose] def twistorAlmostComplex (H : LinearHypercomplexStructure V)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : AlmostComplexStructure V where
  toLinearMap := H.twistorEndo a.val
  square_neg := by have ha : ‖a.val‖ = 1 := by simp
                   rw [H.twistorEndo_sq, ha, one_pow, one_smul]

@[simp] theorem twistorAlmostComplex_toLinearMap (H : LinearHypercomplexStructure V)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (H.twistorAlmostComplex a).toLinearMap = H.twistorEndo a.val := rfl

@[simp, grind =] theorem twistorAlmostComplex_apply (H : LinearHypercomplexStructure V)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : V) :
    H.twistorAlmostComplex a v = H.twistorEndo a.val v := rfl

/-- On a nontrivial real vector space `V`, the twistor endomorphism `J_a` squares to `-id` if and
only if `‖a‖ = 1`. -/
theorem twistorEndo_comp_self_eq_neg_id_iff [Nontrivial V] (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) :
    (H.twistorEndo a).comp (H.twistorEndo a) = -LinearMap.id ↔ ‖a‖ = 1 := by
  rw [H.twistorEndo_sq]
  refine ⟨fun h ↦ ?_, fun ha ↦ by rw [ha, one_pow, one_smul]⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv' : (‖a‖ ^ 2) • v = v := by
    simpa only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply, neg_inj] using
      LinearMap.congr_fun h v
  have hsub : (‖a‖ ^ 2 - 1) • v = 0 := by rw [sub_smul, one_smul, hv', sub_self]
  have hsq : ‖a‖ ^ 2 = 1 ^ 2 := by linarith [(smul_eq_zero.mp hsub).resolve_right hv]
  exact (sq_eq_sq₀ (norm_nonneg a) zero_le_one).mp hsq

/-- Any pair of orthogonal unit vectors `a, b ∈ Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 3)`
rotates `H` into a new linear hypercomplex structure `(J_a, J_b, J_{a × b})`. -/
@[expose] noncomputable def rotate (H : LinearHypercomplexStructure V)
    (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hab : ⟪a.val, b.val⟫ = 0) :
    LinearHypercomplexStructure V where
  structI := H.twistorAlmostComplex a
  structJ := H.twistorAlmostComplex b
  structK := H.twistorAlmostComplex ⟨euclidCross a.val b.val, by
    rw [mem_sphere_zero_iff_norm]; exact norm_euclidCross_of_norm_eq_one (by simp) (by simp) hab⟩
  comp_structI_structJ := by
    simp only [twistorAlmostComplex_toLinearMap, twistorEndo_comp_twistorEndo, hab, neg_zero,
      zero_smul, zero_add]

@[simp] theorem rotate_structI (H : LinearHypercomplexStructure V)
    (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hab : ⟪a.val, b.val⟫ = 0) :
    (H.rotate a b hab).structI = H.twistorAlmostComplex a := rfl

@[simp] theorem rotate_structJ (H : LinearHypercomplexStructure V)
    (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hab : ⟪a.val, b.val⟫ = 0) :
    (H.rotate a b hab).structJ = H.twistorAlmostComplex b := rfl

@[simp] theorem rotate_structK_toLinearMap (H : LinearHypercomplexStructure V)
    (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hab : ⟪a.val, b.val⟫ = 0) :
    (H.rotate a b hab).structK.toLinearMap = H.twistorEndo (euclidCross a.val b.val) := rfl

/-! ### Quaternionic commutation and trace vanishing -/
/-- Any linear endomorphism `A : V →ₗ[ℝ] V` commuting with `I` and `J` automatically commutes with
`K = I ∘ J`. -/
theorem comm_structK_of_comm_structI_structJ (H : LinearHypercomplexStructure V) {A : V →ₗ[ℝ] V}
    (hI : A.comp H.structI.toLinearMap = H.structI.toLinearMap.comp A)
    (hJ : A.comp H.structJ.toLinearMap = H.structJ.toLinearMap.comp A) :
    A.comp H.structK.toLinearMap = H.structK.toLinearMap.comp A := by
  rw [← H.comp_structI_structJ, ← LinearMap.comp_assoc, hI, LinearMap.comp_assoc, hJ,
    ← LinearMap.comp_assoc]

/-- Any linear endomorphism `A : V →ₗ[ℝ] V` commuting with `I` and `J` commutes with every twistor
endomorphism `J_a`. -/
theorem comm_twistorEndo_of_comm_structI_structJ (H : LinearHypercomplexStructure V)
    {A : V →ₗ[ℝ] V} (hI : A.comp H.structI.toLinearMap = H.structI.toLinearMap.comp A)
    (hJ : A.comp H.structJ.toLinearMap = H.structJ.toLinearMap.comp A)
    (a : EuclideanSpace ℝ (Fin 3)) : A.comp (H.twistorEndo a) = (H.twistorEndo a).comp A := by
  have hK := H.comm_structK_of_comm_structI_structJ hI hJ
  simp only [twistorEndo_def, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, hI, hJ, hK]

private lemma trace_comp_eq_zero_of_conj (P Q : AlmostComplexStructure V) {A : V →ₗ[ℝ] V}
    (hQPK : ∀ v, Q (P (Q v)) = P v) (hAQ : A.comp Q.toLinearMap = Q.toLinearMap.comp A) :
    LinearMap.trace ℝ V (P.toLinearMap.comp A) = 0 := by
  have hconj : Q.linearEquiv.conj (P.toLinearMap.comp A) = -(P.toLinearMap.comp A) := by
    ext v
    have hAQv : A (Q v) = Q (A v) := LinearMap.congr_fun hAQ v
    have hAQ_neg : A (-Q v) = -Q (A v) := by rw [map_neg, hAQv]
    change Q (P (A (-Q v))) = -P (A v); rw [hAQ_neg, map_neg, map_neg, hQPK]
  have h1 := LinearMap.trace_conj' (P.toLinearMap.comp A) Q.linearEquiv
  rw [hconj, map_neg] at h1; linarith

/-- If `A : V →ₗ[ℝ] V` commutes with `J`, then `trace (I ∘ A) = 0`. -/
theorem trace_structI_comp_eq_zero (H : LinearHypercomplexStructure V)
    {A : V →ₗ[ℝ] V} (hJ : A.comp H.structJ.toLinearMap = H.structJ.toLinearMap.comp A) :
    LinearMap.trace ℝ V (H.structI.toLinearMap.comp A) = 0 :=
  trace_comp_eq_zero_of_conj H.structI H.structJ (fun v ↦ by simp) hJ

/-- If `A : V →ₗ[ℝ] V` commutes with `I`, then `trace (J ∘ A) = 0`. -/
theorem trace_structJ_comp_eq_zero (H : LinearHypercomplexStructure V)
    {A : V →ₗ[ℝ] V} (hI : A.comp H.structI.toLinearMap = H.structI.toLinearMap.comp A) :
    LinearMap.trace ℝ V (H.structJ.toLinearMap.comp A) = 0 :=
  trace_comp_eq_zero_of_conj H.structJ H.structI (fun v ↦ by simp) hI

/-- If `A : V →ₗ[ℝ] V` commutes with `I`, then `trace (K ∘ A) = 0`. -/
theorem trace_structK_comp_eq_zero (H : LinearHypercomplexStructure V)
    {A : V →ₗ[ℝ] V} (hI : A.comp H.structI.toLinearMap = H.structI.toLinearMap.comp A) :
    LinearMap.trace ℝ V (H.structK.toLinearMap.comp A) = 0 :=
  trace_comp_eq_zero_of_conj H.structK H.structI (fun v ↦ by simp) hI

/-- **Quaternionic commutation trace-vanishing**: on a real vector space `V`, if
`A : V →ₗ[ℝ] V` commutes with `I` and `J` (and hence with `K`), then `trace (J_a ∘ A) = 0` for
every direction `a : EuclideanSpace ℝ (Fin 3)`. -/
theorem trace_twistorEndo_comp_eq_zero (H : LinearHypercomplexStructure V) {A : V →ₗ[ℝ] V}
    (hI : A.comp H.structI.toLinearMap = H.structI.toLinearMap.comp A)
    (hJ : A.comp H.structJ.toLinearMap = H.structJ.toLinearMap.comp A)
    (a : EuclideanSpace ℝ (Fin 3)) : LinearMap.trace ℝ V ((H.twistorEndo a).comp A) = 0 := by
  rw [twistorEndo_def, LinearMap.add_comp, LinearMap.add_comp, LinearMap.smul_comp,
    LinearMap.smul_comp, LinearMap.smul_comp, map_add, map_add, map_smul, map_smul, map_smul,
    H.trace_structI_comp_eq_zero hJ, H.trace_structJ_comp_eq_zero hI,
    H.trace_structK_comp_eq_zero hI]; simp
end Module

/-! ### Linear hyperhermitian structures, fundamental two-forms, and `(2, 0)`-symplectic form -/
section InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A linear hypercomplex structure `H = (I, J, K)` on a real inner product space `V` is
**hyperhermitian** if `I`, `J`, and `K` preserve the inner product. -/
@[expose] def IsHyperhermitian (H : LinearHypercomplexStructure V) : Prop :=
  ∀ u v : V, ⟪H.structI u, H.structI v⟫ = ⟪u, v⟫ ∧ ⟪H.structJ u, H.structJ v⟫ = ⟪u, v⟫ ∧
    ⟪H.structK u, H.structK v⟫ = ⟪u, v⟫

/-- Defining formula for `IsHyperhermitian`. -/
theorem isHyperhermitian_def (H : LinearHypercomplexStructure V) :
    H.IsHyperhermitian =
      (∀ u v : V, ⟪H.structI u, H.structI v⟫ = ⟪u, v⟫ ∧ ⟪H.structJ u, H.structJ v⟫ = ⟪u, v⟫ ∧
        ⟪H.structK u, H.structK v⟫ = ⟪u, v⟫) := rfl

@[grind =] theorem isHyperhermitian_iff (H : LinearHypercomplexStructure V) :
    H.IsHyperhermitian ↔
      (∀ u v : V, ⟪H.structI u, H.structI v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪H.structJ u, H.structJ v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪H.structK u, H.structK v⟫ = ⟪u, v⟫) :=
  ⟨fun h ↦ ⟨fun u v ↦ (h u v).1, fun u v ↦ (h u v).2.1, fun u v ↦ (h u v).2.2⟩,
    fun ⟨hI, hJ, hK⟩ u v ↦ ⟨hI u v, hJ u v, hK u v⟩⟩

/-- Since `K = I ∘ J`, orthogonality of `I` and `J` automatically implies orthogonality of `K`. -/
theorem isHyperhermitian_of_structI_structJ {H : LinearHypercomplexStructure V}
    (hI : ∀ u v : V, ⟪H.structI u, H.structI v⟫ = ⟪u, v⟫)
    (hJ : ∀ u v : V, ⟪H.structJ u, H.structJ v⟫ = ⟪u, v⟫) : H.IsHyperhermitian :=
  H.isHyperhermitian_iff.mpr ⟨hI, hJ, fun u v ↦ by
    rw [← H.structI_apply_structJ, ← H.structI_apply_structJ, hI, hJ]⟩

/-- Transporting a hyperhermitian structure across a `LinearIsometryEquiv` preserves
hyperhermiticity. -/
theorem IsHyperhermitian.congr {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) (e : V ≃ₗᵢ[ℝ] W) :
    (H.congr e.toLinearEquiv).IsHyperhermitian :=
  isHyperhermitian_of_structI_structJ
    (fun u w ↦ by simp [(hH (e.symm u) (e.symm w)).1])
    (fun u w ↦ by simp [(hH (e.symm u) (e.symm w)).2.1])

/-- The fundamental real bilinear form `ω_a(u, v) = ⟪J_a u, v⟫` associated to a linear hypercomplex
structure `H` in direction `a : EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def fundamentalForm (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪H.twistorEndo a u, v⟫)
    (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left])
    (fun c u v ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ inner_add_right _ v₁ v₂)
    (fun c u v ↦ by rw [real_inner_smul_right, smul_eq_mul])

/-- Defining formula for `fundamentalForm`. -/
theorem fundamentalForm_def (H : LinearHypercomplexStructure V) (a : EuclideanSpace ℝ (Fin 3)) :
    H.fundamentalForm a =
      LinearMap.mk₂ ℝ (fun u v ↦ ⟪H.twistorEndo a u, v⟫)
        (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left])
        (fun c u v ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
        (fun u v₁ v₂ ↦ inner_add_right _ v₁ v₂)
        (fun c u v ↦ by rw [real_inner_smul_right, smul_eq_mul]) := rfl

@[simp, grind =] theorem fundamentalForm_apply (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) (u v : V) :
    H.fundamentalForm a u v = ⟪H.twistorEndo a u, v⟫ := rfl

/-- The fundamental bilinear form `ω_I(u, v) = ⟪I u, v⟫` in the first basis direction. -/
@[expose] noncomputable def fundamentalFormI (H : LinearHypercomplexStructure V) :
    LinearMap.BilinForm ℝ V := H.fundamentalForm (EuclideanSpace.single 0 1)

/-- The fundamental bilinear form `ω_J(u, v) = ⟪J u, v⟫` in the second basis direction. -/
@[expose] noncomputable def fundamentalFormJ (H : LinearHypercomplexStructure V) :
    LinearMap.BilinForm ℝ V := H.fundamentalForm (EuclideanSpace.single 1 1)

/-- The fundamental bilinear form `ω_K(u, v) = ⟪K u, v⟫` in the third basis direction. -/
@[expose] noncomputable def fundamentalFormK (H : LinearHypercomplexStructure V) :
    LinearMap.BilinForm ℝ V := H.fundamentalForm (EuclideanSpace.single 2 1)

@[simp, grind =] theorem fundamentalFormI_apply (H : LinearHypercomplexStructure V) (u v : V) :
    H.fundamentalFormI u v = ⟪H.structI u, v⟫ := by simp [fundamentalFormI]

@[simp, grind =] theorem fundamentalFormJ_apply (H : LinearHypercomplexStructure V) (u v : V) :
    H.fundamentalFormJ u v = ⟪H.structJ u, v⟫ := by simp [fundamentalFormJ]

@[simp, grind =] theorem fundamentalFormK_apply (H : LinearHypercomplexStructure V) (u v : V) :
    H.fundamentalFormK u v = ⟪H.structK u, v⟫ := by simp [fundamentalFormK]

/-- Linear expansion `ω_a = a_0 • ω_I + a_1 • ω_J + a_2 • ω_K` of the directional fundamental
form. -/
theorem fundamentalForm_eq_linearCombination (H : LinearHypercomplexStructure V)
    (a : EuclideanSpace ℝ (Fin 3)) : H.fundamentalForm a =
      a 0 • H.fundamentalFormI + a 1 • H.fundamentalFormJ + a 2 • H.fundamentalFormK := by
  ext u v; simp [twistorEndo_apply, inner_add_left, real_inner_smul_left]

/-- The complex-valued bilinear form `Ω_I(u, v) = ω_J(u, v) + i ω_K(u, v)` associated to `(H, g)`
with respect to `I`. -/
@[expose] noncomputable def complexSymplecticForm (H : LinearHypercomplexStructure V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (H.fundamentalFormJ u v : ℂ) + Complex.I * (H.fundamentalFormK u v : ℂ))
    (fun u₁ u₂ v ↦ by simp only [map_add, LinearMap.add_apply, Complex.ofReal_add]; ring)
    (fun c u v ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
      ring)
    (fun u v₁ v₂ ↦ by simp only [map_add, Complex.ofReal_add]; ring)
    (fun c u v ↦ by simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]; ring)

/-- Defining formula for `complexSymplecticForm` in terms of `ω_J` and `ω_K`. -/
theorem complexSymplecticForm_def (H : LinearHypercomplexStructure V) (u v : V) :
    H.complexSymplecticForm u v =
      (H.fundamentalFormJ u v : ℂ) + Complex.I * (H.fundamentalFormK u v : ℂ) := rfl

@[simp, grind =] theorem complexSymplecticForm_apply (H : LinearHypercomplexStructure V)
    (u v : V) : H.complexSymplecticForm u v =
      (⟪H.structJ u, v⟫ : ℂ) + Complex.I * (⟪H.structK u, v⟫ : ℂ) := by
  simp [complexSymplecticForm_def]

/-- Real part of `complexSymplecticForm` recovers `ω_J`. -/
theorem complexSymplecticForm_re (H : LinearHypercomplexStructure V) (u v : V) :
    (H.complexSymplecticForm u v).re = ⟪H.structJ u, v⟫ := by simp

/-- Imaginary part of `complexSymplecticForm` recovers `ω_K`. -/
theorem complexSymplecticForm_im (H : LinearHypercomplexStructure V) (u v : V) :
    (H.complexSymplecticForm u v).im = ⟪H.structK u, v⟫ := by simp

/-- `I`-complex linearity of `Ω_I` in its first argument: `Ω_I (I u) v = i * Ω_I u v`
(`(2, 0)`-bidegree with respect to `I`, holding unconditionally for any linear hypercomplex
structure). -/
theorem complexSymplecticForm_structI_left (H : LinearHypercomplexStructure V) (u v : V) :
    H.complexSymplecticForm (H.structI u) v = Complex.I * H.complexSymplecticForm u v := by
  simp only [complexSymplecticForm_apply, H.structJ_apply_structI, H.structK_apply_structI,
    inner_neg_left, Complex.ofReal_neg]
  linear_combination -⟪H.structK u, v⟫ * Complex.I_sq

/-- Complex scalar linearity of `Ω_I` in its first argument for `(x + i y) • u = x • u + y • I u`.
-/
theorem complexSymplecticForm_complex_smul_left (H : LinearHypercomplexStructure V) (z : ℂ)
    (u v : V) : H.complexSymplecticForm (z.re • u + z.im • H.structI u) v =
      z * H.complexSymplecticForm u v := by
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, H.complexSymplecticForm_structI_left, Complex.real_smul,
    Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

/-- Nondegeneracy of the complex-symplectic `(2, 0)`-form `Ω_I`: `Ω_I u v = 0` for all `v` if and
only if `u = 0` (tested on `v = J u`). -/
theorem complexSymplecticForm_eq_zero_iff (H : LinearHypercomplexStructure V) (u : V) :
    (∀ v : V, H.complexSymplecticForm u v = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun hu v ↦ by simp [hu]⟩
  have hre := congrArg Complex.re (h (H.structJ u))
  simpa only [complexSymplecticForm_re, Complex.zero_re, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
    norm_eq_zero, AlmostComplexStructure.map_eq_zero_iff] using hre
namespace IsHyperhermitian
variable {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian)
include hH

/-- Orthogonality of `I` under `IsHyperhermitian`. -/
theorem inner_structI (u v : V) : ⟪H.structI u, H.structI v⟫ = ⟪u, v⟫ := (hH u v).1

/-- Orthogonality of `J` under `IsHyperhermitian`. -/
theorem inner_structJ (u v : V) : ⟪H.structJ u, H.structJ v⟫ = ⟪u, v⟫ := (hH u v).2.1

/-- Orthogonality of `K` under `IsHyperhermitian`. -/
theorem inner_structK (u v : V) : ⟪H.structK u, H.structK v⟫ = ⟪u, v⟫ := (hH u v).2.2

/-- `I` preserves the norm under `IsHyperhermitian`. -/
theorem norm_structI (u : V) : ‖H.structI u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hH.inner_structI]

/-- `J` preserves the norm under `IsHyperhermitian`. -/
theorem norm_structJ (u : V) : ‖H.structJ u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hH.inner_structJ]

/-- `K` preserves the norm under `IsHyperhermitian`. -/
theorem norm_structK (u : V) : ‖H.structK u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hH.inner_structK]

/-- Skew-adjointness of `I`: `⟪I u, v⟫ = -⟪u, I v⟫`. -/
theorem inner_structI_left (u v : V) : ⟪H.structI u, v⟫ = -⟪u, H.structI v⟫ := by
  have h := hH.inner_structI u (H.structI v); rw [H.structI.apply_apply, inner_neg_right] at h
  linarith

/-- Skew-adjointness of `J`: `⟪J u, v⟫ = -⟪u, J v⟫`. -/
theorem inner_structJ_left (u v : V) : ⟪H.structJ u, v⟫ = -⟪u, H.structJ v⟫ := by
  have h := hH.inner_structJ u (H.structJ v); rw [H.structJ.apply_apply, inner_neg_right] at h
  linarith

/-- Skew-adjointness of `K`: `⟪K u, v⟫ = -⟪u, K v⟫`. -/
theorem inner_structK_left (u v : V) : ⟪H.structK u, v⟫ = -⟪u, H.structK v⟫ := by
  have h := hH.inner_structK u (H.structK v); rw [H.structK.apply_apply, inner_neg_right] at h
  linarith

/-- `I u` is orthogonal to `u` under `IsHyperhermitian`. -/
theorem inner_structI_self (u : V) : ⟪H.structI u, u⟫ = 0 := by
  linarith [hH.inner_structI_left u u, real_inner_comm u (H.structI u)]

/-- `J u` is orthogonal to `u` under `IsHyperhermitian`. -/
theorem inner_structJ_self (u : V) : ⟪H.structJ u, u⟫ = 0 := by
  linarith [hH.inner_structJ_left u u, real_inner_comm u (H.structJ u)]

/-- `K u` is orthogonal to `u` under `IsHyperhermitian`. -/
theorem inner_structK_self (u : V) : ⟪H.structK u, u⟫ = 0 := by
  linarith [hH.inner_structK_left u u, real_inner_comm u (H.structK u)]

/-- Every twistor endomorphism `J_a` of a hyperhermitian structure is skew-adjoint:
`⟪J_a u, v⟫ = -⟪u, J_a v⟫`. -/
theorem inner_twistorEndo_left (a : EuclideanSpace ℝ (Fin 3)) (u v : V) :
    ⟪H.twistorEndo a u, v⟫ = -⟪u, H.twistorEndo a v⟫ := by
  simp only [twistorEndo_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hH.inner_structI_left, hH.inner_structJ_left, hH.inner_structK_left]
  ring

/-- `J_a u` is orthogonal to `u` under `IsHyperhermitian`. -/
theorem inner_twistorEndo_self_eq_zero (a : EuclideanSpace ℝ (Fin 3)) (u : V) :
    ⟪H.twistorEndo a u, u⟫ = 0 := by
  linarith [hH.inner_twistorEndo_left a u u, real_inner_comm u (H.twistorEndo a u)]

/-- Every fundamental bilinear form `ω_a` of a hyperhermitian structure is alternating. -/
theorem fundamentalForm_isAlt (a : EuclideanSpace ℝ (Fin 3)) : (H.fundamentalForm a).IsAlt :=
  fun u ↦ hH.inner_twistorEndo_self_eq_zero a u

/-- Diagonal vanishing `ω_a(u, u) = 0` under `IsHyperhermitian`. -/
theorem fundamentalForm_self (a : EuclideanSpace ℝ (Fin 3)) (u : V) :
    H.fundamentalForm a u u = 0 := hH.fundamentalForm_isAlt a u

/-- Skew-symmetry `ω_a(u, v) = -ω_a(v, u)` of the directional fundamental form. -/
theorem fundamentalForm_swap (a : EuclideanSpace ℝ (Fin 3)) (u v : V) :
    H.fundamentalForm a u v = -H.fundamentalForm a v u := by
  rw [fundamentalForm_apply, fundamentalForm_apply, hH.inner_twistorEndo_left, real_inner_comm]

/-- General inner-product identity for two twistor endomorphisms:
`⟪J_a u, J_b v⟫ = ⟪a, b⟫ * ⟪u, v⟫ + ⟪u, J_{b × a} v⟫`. -/
theorem inner_twistorEndo_twistorEndo (a b : EuclideanSpace ℝ (Fin 3)) (u v : V) :
    ⟪H.twistorEndo a u, H.twistorEndo b v⟫ =
      ⟪a, b⟫ * ⟪u, v⟫ + ⟪u, H.twistorEndo (euclidCross b a) v⟫ := by
  have h1 : ⟪H.twistorEndo a u, H.twistorEndo b v⟫ = -⟪H.twistorEndo b (H.twistorEndo a u), v⟫ := by
    rw [real_inner_comm, hH.inner_twistorEndo_left b v (H.twistorEndo a u), real_inner_comm]
  rw [h1, H.twistorEndo_apply_twistorEndo b a u, inner_add_left, real_inner_smul_left,
    hH.inner_twistorEndo_left (euclidCross b a) u v, real_inner_comm b a]; ring

/-- **Quaternionic frame identity**: `⟪J_a u, J_b u⟫ = ⟪a, b⟫ * ‖u‖ ^ 2` for all `u : V` and
`a, b : EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_twistorEndo_self (a b : EuclideanSpace ℝ (Fin 3)) (u : V) :
    ⟪H.twistorEndo a u, H.twistorEndo b u⟫ = ⟪a, b⟫ * ‖u‖ ^ 2 := by
  have h0 : ⟪u, H.twistorEndo (euclidCross b a) u⟫ = 0 := by
    rw [real_inner_comm, hH.inner_twistorEndo_self_eq_zero]
  rw [hH.inner_twistorEndo_twistorEndo, h0, add_zero, real_inner_self_eq_norm_sq]

/-- Norm scaling of twistor endomorphisms: `‖J_a u‖ = ‖a‖ * ‖u‖`. -/
theorem norm_twistorEndo (a : EuclideanSpace ℝ (Fin 3)) (u : V) :
    ‖H.twistorEndo a u‖ = ‖a‖ * ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, hH.inner_twistorEndo_self, real_inner_self_eq_norm_sq, mul_pow]

/-- Every unit vector `a ∈ Metric.sphere 0 1` defines an orthogonal twistor almost complex
structure: `⟪J_a u, J_a v⟫ = ⟪u, v⟫`. -/
theorem inner_twistorAlmostComplex (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (u v : V) : ⟪H.twistorAlmostComplex a u, H.twistorAlmostComplex a v⟫ = ⟪u, v⟫ := by
  have ha : ‖a.val‖ = 1 := by simp
  rw [twistorAlmostComplex_apply, twistorAlmostComplex_apply, hH.inner_twistorEndo_twistorEndo,
    euclidCross_self, H.twistorEndo_zero, LinearMap.zero_apply, inner_zero_right, add_zero,
    real_inner_self_eq_norm_sq, ha, one_pow, one_mul]

/-- Rotating a hyperhermitian structure by an orthogonal pair `a, b ∈ Metric.sphere 0 1` preserves
hyperhermiticity. -/
theorem rotate {a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hab : ⟪a.val, b.val⟫ = 0) :
    (H.rotate a b hab).IsHyperhermitian :=
  isHyperhermitian_of_structI_structJ (hH.inner_twistorAlmostComplex a)
    (hH.inner_twistorAlmostComplex b)

/-- For every unit vector `u : V` (`‖u‖ = 1`), the quaternionic quadruple
`![u, I u, J u, K u] : Fin 4 → V` is orthonormal in `V`. -/
theorem orthonormal_quaternionicFrame {u : V} (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![u, H.structI u, H.structJ u, H.structK u] := by
  have hIJ : ⟪H.structI u, H.structJ u⟫ = 0 := by
    rw [hH.inner_structI_left, H.structI_apply_structJ, real_inner_comm, hH.inner_structK_self,
      neg_zero]
  have hIK : ⟪H.structI u, H.structK u⟫ = 0 := by
    rw [← H.structI_apply_structJ, hH.inner_structI, real_inner_comm, hH.inner_structJ_self]
  have hJK : ⟪H.structJ u, H.structK u⟫ = 0 := by
    rw [hH.inner_structJ_left, H.structJ_apply_structK, real_inner_comm, hH.inner_structI_self,
      neg_zero]
  have hJI : ⟪H.structJ u, H.structI u⟫ = 0 := by rw [real_inner_comm, hIJ]
  have hKI : ⟪H.structK u, H.structI u⟫ = 0 := by rw [real_inner_comm, hIK]
  have hKJ : ⟪H.structK u, H.structJ u⟫ = 0 := by rw [real_inner_comm, hJK]
  have huI : ⟪u, H.structI u⟫ = 0 := by rw [real_inner_comm, hH.inner_structI_self]
  have huJ : ⟪u, H.structJ u⟫ = 0 := by rw [real_inner_comm, hH.inner_structJ_self]
  have huK : ⟪u, H.structK u⟫ = 0 := by rw [real_inner_comm, hH.inner_structK_self]
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hu, hH.norm_structI, hH.norm_structJ, hH.norm_structK, hH.inner_structI_self,
      hH.inner_structJ_self, hH.inner_structK_self, huI, huJ, huK, hIJ, hIK, hJK, hJI, hKI, hKJ]

/-- For every unit direction `a ∈ Metric.sphere 0 1`, the fundamental form `ω_a` is a nondegenerate
symplectic bilinear form on `V`. -/
@[expose] noncomputable def twistorSymplecticForm
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : SymplecticForm V where
  toBilinForm := H.fundamentalForm a.val
  isAlt := hH.fundamentalForm_isAlt a.val
  nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (hH.fundamentalForm_isAlt a.val).isRefl).mpr fun u hu ↦ by
    have ha : ‖a.val‖ = 1 := by simp
    have hself : ‖H.twistorEndo a.val u‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact hu (H.twistorEndo a.val u)
    rwa [hH.norm_twistorEndo, ha, one_mul, sq_eq_zero_iff, norm_eq_zero] at hself

@[simp] theorem twistorSymplecticForm_toBilinForm
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (hH.twistorSymplecticForm a).toBilinForm = H.fundamentalForm a.val := rfl

@[simp, grind =] theorem twistorSymplecticForm_apply
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : V) :
    hH.twistorSymplecticForm a u v = ⟪H.twistorEndo a.val u, v⟫ := rfl

/-- Evaluating `ω_a(u, J_a v)` for `a ∈ Metric.sphere 0 1` recovers the inner product `⟪u, v⟫`. -/
theorem twistorSymplecticForm_associatedBilinForm_apply
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (u v : V) :
    (hH.twistorSymplecticForm a).associatedBilinForm (H.twistorAlmostComplex a) u v = ⟪u, v⟫ := by
  rw [SymplecticForm.associatedBilinForm_apply, twistorSymplecticForm_apply,
    ← twistorAlmostComplex_apply]; exact hH.inner_twistorAlmostComplex a u v

/-- For every unit vector `a ∈ Metric.sphere 0 1`, the symplectic form `ω_a` is compatible with the
twistor almost complex structure `J_a`. -/
theorem twistorSymplecticForm_compatible
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (hH.twistorSymplecticForm a).Compatible (H.twistorAlmostComplex a) := by
  refine SymplecticForm.Compatible.of_tames ?_ fun u hu ↦ ?_
  · exact SymplecticForm.invariant_of_apply_apply_eq_inner fun u v ↦
      hH.twistorSymplecticForm_associatedBilinForm_apply a u v
  · change 0 < (hH.twistorSymplecticForm a).associatedBilinForm (H.twistorAlmostComplex a) u u
    rw [hH.twistorSymplecticForm_associatedBilinForm_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)

/-! ### Properties of the holomorphic symplectic `(2, 0)`-form `Ω_I` -/

/-- The complex-symplectic form `Ω_I = ω_J + i ω_K` is alternating (`Ω_I u u = 0`). -/
theorem complexSymplecticForm_self (u : V) : H.complexSymplecticForm u u = 0 := by
  simp [hH.inner_structJ_self, hH.inner_structK_self]

/-- Skew-symmetry of `Ω_I`: `Ω_I u v = -Ω_I v u`. -/
theorem complexSymplecticForm_swap (u v : V) :
    H.complexSymplecticForm u v = -H.complexSymplecticForm v u := by
  have hJ : ⟪H.structJ u, v⟫ = -⟪H.structJ v, u⟫ := by rw [hH.inner_structJ_left, real_inner_comm]
  have hK : ⟪H.structK u, v⟫ = -⟪H.structK v, u⟫ := by rw [hH.inner_structK_left, real_inner_comm]
  simp only [complexSymplecticForm_apply, hJ, hK, Complex.ofReal_neg]; ring

/-- `I`-complex linearity of `Ω_I` in its second argument: `Ω_I u (I v) = i * Ω_I u v`. -/
theorem complexSymplecticForm_structI_right (u v : V) :
    H.complexSymplecticForm u (H.structI v) = Complex.I * H.complexSymplecticForm u v := by
  rw [hH.complexSymplecticForm_swap u (H.structI v), H.complexSymplecticForm_structI_left v u,
    hH.complexSymplecticForm_swap v u]; ring

/-- Complex scalar linearity of `Ω_I` in its second argument for `(x + i y) • v = x • v + y • I v`.
-/
theorem complexSymplecticForm_complex_smul_right (z : ℂ) (u v : V) :
    H.complexSymplecticForm u (z.re • v + z.im • H.structI v) =
      z * H.complexSymplecticForm u v := by
  rw [map_add, map_smul, map_smul, hH.complexSymplecticForm_structI_right, Complex.real_smul,
    Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring
end IsHyperhermitian
end InnerProductSpace
end LinearHypercomplexStructure

/-! ### Canonical quaternionic models on `PiLp 2 (fun _ : ι ↦ ℍ)` and non-vacuity witnesses -/
section QuaternionicModels

/-- Coordinatewise left multiplication by a fixed quaternion `q : ℍ` as an `ℝ`-linear map on
`PiLp 2 (fun _ : ι ↦ ℍ)`. -/
@[expose] noncomputable def piLpQuatLeftMulLinearMap (ι : Type*) (q : ℍ) :
    PiLp 2 (fun _ : ι ↦ ℍ) →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ ℍ) :=
  { toFun := fun v ↦ toLp 2 fun r ↦ q * ofLp v r
    map_add' := fun u v ↦ PiLp.ext fun r ↦ mul_add q (ofLp u r) (ofLp v r)
    map_smul' := fun c v ↦ PiLp.ext fun r ↦ mul_smul_comm c q (ofLp v r) }

/-- Coordinatewise right multiplication by a fixed quaternion `q : ℍ` as an `ℝ`-linear map on
`PiLp 2 (fun _ : ι ↦ ℍ)`. -/
@[expose] noncomputable def piLpQuatRightMulLinearMap (ι : Type*) (q : ℍ) :
    PiLp 2 (fun _ : ι ↦ ℍ) →ₗ[ℝ] PiLp 2 (fun _ : ι ↦ ℍ) :=
  { toFun := fun v ↦ toLp 2 fun r ↦ ofLp v r * q
    map_add' := fun u v ↦ PiLp.ext fun r ↦ add_mul (ofLp u r) (ofLp v r) q
    map_smul' := fun c v ↦ PiLp.ext fun r ↦ smul_mul_assoc c (ofLp v r) q }

@[simp, grind =] theorem ofLp_piLpQuatLeftMulLinearMap (ι : Type*) (q : ℍ)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp (piLpQuatLeftMulLinearMap ι q v) r = q * ofLp v r := rfl

@[simp, grind =] theorem ofLp_piLpQuatRightMulLinearMap (ι : Type*) (q : ℍ)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp (piLpQuatRightMulLinearMap ι q v) r = ofLp v r * q := rfl

private lemma inner_quat_left_mul_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) (x y : ℍ) :
    ⟪q * x, q * y⟫ = ⟪x, y⟫ := by
  have hnorm (z : ℍ) : ‖q * z‖ = ‖z‖ := by rw [norm_mul, hq, one_mul]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
    ← mul_add, hnorm, hnorm, hnorm]

private lemma inner_quat_right_mul_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) (x y : ℍ) :
    ⟪x * q, y * q⟫ = ⟪x, y⟫ := by
  have hnorm (z : ℍ) : ‖z * q‖ = ‖z‖ := by rw [norm_mul, hq, mul_one]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
    ← add_mul, hnorm, hnorm, hnorm]

private lemma norm_quat_of_normSq_eq_one {q : ℍ} (hq : q.normSq = 1) : ‖q‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, hq, Real.sqrt_one]

/-- Canonical linear hypercomplex structure on `PiLp 2 (fun _ : ι ↦ ℍ)` given by coordinatewise
left multiplication by `(i, j, k)`. -/
@[expose] noncomputable def leftQuatHypercomplex (ι : Type*) :
    LinearHypercomplexStructure (PiLp 2 fun _ : ι ↦ ℍ) where
  structI := ⟨piLpQuatLeftMulLinearMap ι ⟨0, 1, 0, 0⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  structJ := ⟨piLpQuatLeftMulLinearMap ι ⟨0, 0, 1, 0⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  structK := ⟨piLpQuatLeftMulLinearMap ι ⟨0, 0, 0, 1⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  comp_structI_structJ := LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp

@[simp, grind =] theorem ofLp_leftQuatHypercomplex_structI (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((leftQuatHypercomplex ι).structI v) r = (⟨0, 1, 0, 0⟩ : ℍ) * ofLp v r := rfl

@[simp, grind =] theorem ofLp_leftQuatHypercomplex_structJ (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((leftQuatHypercomplex ι).structJ v) r = (⟨0, 0, 1, 0⟩ : ℍ) * ofLp v r := rfl

@[simp, grind =] theorem ofLp_leftQuatHypercomplex_structK (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((leftQuatHypercomplex ι).structK v) r = (⟨0, 0, 0, 1⟩ : ℍ) * ofLp v r := rfl

/-- Canonical opposite linear hypercomplex structure on `PiLp 2 (fun _ : ι ↦ ℍ)` given by
coordinatewise right multiplication by `(-i, -j, -k)`. -/
@[expose] noncomputable def rightQuatHypercomplex (ι : Type*) :
    LinearHypercomplexStructure (PiLp 2 fun _ : ι ↦ ℍ) where
  structI := ⟨piLpQuatRightMulLinearMap ι ⟨0, -1, 0, 0⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  structJ := ⟨piLpQuatRightMulLinearMap ι ⟨0, 0, -1, 0⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  structK := ⟨piLpQuatRightMulLinearMap ι ⟨0, 0, 0, -1⟩,
    LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp⟩
  comp_structI_structJ := LinearMap.ext fun v ↦ PiLp.ext fun r ↦ by ext <;> simp

@[simp, grind =] theorem ofLp_rightQuatHypercomplex_structI (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((rightQuatHypercomplex ι).structI v) r = ofLp v r * (⟨0, -1, 0, 0⟩ : ℍ) := rfl

@[simp, grind =] theorem ofLp_rightQuatHypercomplex_structJ (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((rightQuatHypercomplex ι).structJ v) r = ofLp v r * (⟨0, 0, -1, 0⟩ : ℍ) := rfl

@[simp, grind =] theorem ofLp_rightQuatHypercomplex_structK (ι : Type*)
    (v : PiLp 2 fun _ : ι ↦ ℍ) (r : ι) :
    ofLp ((rightQuatHypercomplex ι).structK v) r = ofLp v r * (⟨0, 0, 0, -1⟩ : ℍ) := rfl

/-- Left multiplication by `(i, j, k)` on `PiLp 2 (fun _ : ι ↦ ℍ)` is hyperhermitian. -/
theorem leftQuatHypercomplex_isHyperhermitian (ι : Type*) [Fintype ι] :
    (leftQuatHypercomplex ι).IsHyperhermitian := by
  have hi : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  have hj : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  exact LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (fun u v ↦ by simp [PiLp.inner_apply, inner_quat_left_mul_of_norm_eq_one hi])
    (fun u v ↦ by simp [PiLp.inner_apply, inner_quat_left_mul_of_norm_eq_one hj])

/-- Right multiplication by `(-i, -j, -k)` on `PiLp 2 (fun _ : ι ↦ ℍ)` is hyperhermitian. -/
theorem rightQuatHypercomplex_isHyperhermitian (ι : Type*) [Fintype ι] :
    (rightQuatHypercomplex ι).IsHyperhermitian := by
  have hi : ‖(⟨0, -1, 0, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  have hj : ‖(⟨0, 0, -1, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  exact LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (fun u v ↦ by simp [PiLp.inner_apply, inner_quat_right_mul_of_norm_eq_one hi])
    (fun u v ↦ by simp [PiLp.inner_apply, inner_quat_right_mul_of_norm_eq_one hj])

/-- Canonical left-multiplication linear hypercomplex structure on `ℍ` itself. -/
@[expose] noncomputable def quatHypercomplex : LinearHypercomplexStructure ℍ where
  structI := ⟨LinearMap.mulLeft ℝ ⟨0, 1, 0, 0⟩, LinearMap.ext fun q ↦ by ext <;> simp⟩
  structJ := ⟨LinearMap.mulLeft ℝ ⟨0, 0, 1, 0⟩, LinearMap.ext fun q ↦ by ext <;> simp⟩
  structK := ⟨LinearMap.mulLeft ℝ ⟨0, 0, 0, 1⟩, LinearMap.ext fun q ↦ by ext <;> simp⟩
  comp_structI_structJ := LinearMap.ext fun q ↦ by ext <;> simp

@[simp, grind =] theorem quatHypercomplex_structI_apply (q : ℍ) :
    quatHypercomplex.structI q = (⟨0, 1, 0, 0⟩ : ℍ) * q := rfl

@[simp, grind =] theorem quatHypercomplex_structJ_apply (q : ℍ) :
    quatHypercomplex.structJ q = (⟨0, 0, 1, 0⟩ : ℍ) * q := rfl

@[simp, grind =] theorem quatHypercomplex_structK_apply (q : ℍ) :
    quatHypercomplex.structK q = (⟨0, 0, 0, 1⟩ : ℍ) * q := rfl

/-- The standard left-multiplication hypercomplex structure on `ℍ` is hyperhermitian. -/
theorem quatHypercomplex_isHyperhermitian : quatHypercomplex.IsHyperhermitian := by
  have hi : ‖(⟨0, 1, 0, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  have hj : ‖(⟨0, 0, 1, 0⟩ : ℍ)‖ = 1 :=
    norm_quat_of_normSq_eq_one (by norm_num [Quaternion.normSq_def'])
  exact LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (fun u v ↦ inner_quat_left_mul_of_norm_eq_one hi u v)
    (fun u v ↦ inner_quat_left_mul_of_norm_eq_one hj u v)

/-- Real-part rescaling equivalence `(w, x, y, z) ↦ (2 * w, x, y, z)` on `ℍ`. -/
@[expose] noncomputable def quatRescaleRealEquiv : ℍ ≃ₗ[ℝ] ℍ :=
  { toFun := fun q ↦ ⟨2 * q.re, q.imI, q.imJ, q.imK⟩
    map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
    map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm]
    invFun := fun q ↦ ⟨(1 / 2 : ℝ) * q.re, q.imI, q.imJ, q.imK⟩
    left_inv := fun _ ↦ by ext <;> simp
    right_inv := fun _ ↦ by ext <;> simp }

/-- Linear hypercomplex structure on `ℍ` obtained by conjugating `quatHypercomplex` by
`quatRescaleRealEquiv`: preserves Hamilton's hypercomplex identities while breaking orthogonality.
-/
@[expose] noncomputable def rescaledQuatHypercomplex : LinearHypercomplexStructure ℍ :=
  quatHypercomplex.congr quatRescaleRealEquiv

/-- Rescaling the real coordinate on `ℍ` yields a linear hypercomplex structure that is **not**
hyperhermitian (`¬ rescaledQuatHypercomplex.IsHyperhermitian`). -/
theorem not_isHyperhermitian_rescaledQuatHypercomplex :
    ¬ rescaledQuatHypercomplex.IsHyperhermitian := by
  intro hH
  have h1 := (hH 1 1).1
  have hval : rescaledQuatHypercomplex.structI 1 = ⟨0, 1 / 2, 0, 0⟩ := by
    ext <;> simp [rescaledQuatHypercomplex, quatRescaleRealEquiv]
  rw [hval, Quaternion.inner_self, Quaternion.inner_self] at h1
  norm_num [Quaternion.normSq_def'] at h1

/-- Non-vacuity witness on the nontrivial real inner product space `ℍ`: there exist both a
hyperhermitian linear hypercomplex structure and a non-hyperhermitian linear hypercomplex
structure. -/
theorem exists_isHyperhermitian_and_not_isHyperhermitian :
    (∃ H : LinearHypercomplexStructure ℍ, H.IsHyperhermitian) ∧
      ∃ H : LinearHypercomplexStructure ℍ, ¬ H.IsHyperhermitian :=
  ⟨⟨quatHypercomplex, quatHypercomplex_isHyperhermitian⟩,
    ⟨rescaledQuatHypercomplex, not_isHyperhermitian_rescaledQuatHypercomplex⟩⟩
end QuaternionicModels
end TauCeti

end
