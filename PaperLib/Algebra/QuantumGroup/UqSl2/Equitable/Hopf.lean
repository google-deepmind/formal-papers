/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl2.Hopf
public import PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.Basic
public import PaperLib.Algebra.QuantumGroup.UqSl2.Equitable.LadderRep
public import Mathlib.RingTheory.Bialgebra.Equiv
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
public import TauCeti.Algebra.HopfAlgebra.Basic

import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Tactic
import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Hopf Structure, Equitable Transport, and Borel Coideal of $U_q(\mathfrak{sl}_2)$

This module formalizes the uninverted quadratic equitable algebra `UqSl2Quad 𝕜 q` and its order-3
cyclic rotation `quadRotate` fixing `quadCasimir`, constructs the unconditional Hopf algebra
structure on `Chevalley 𝕜 q` over an arbitrary field `𝕜` and `q : 𝕜`, proves `S²(x) = K⁻¹ x K`,
antipode bijectivity, bialgebra equivalence `chevalleyBialgEquivTauCeti` with `TauCeti.UqSl2 q`,
and injective Hopf embeddings `chevalleyToUqGl2` and `chevalleyToUqGl2Quot` over any field `𝕜`,
transports the Hopf structure along `equitableEquivChevalley` to `Equitable 𝕜 q` whenever
`q - q⁻¹ ≠ 0`, and proves that `equitableBorel 𝕜 q = ⟨Y, Z⟩` (and its Chevalley and
`TauCeti.UqSl2` image) is a right coideal subalgebra.

## Main declarations

* `QuantumGroup.QuadGen`, `QuantumGroup.QuadRel`, `QuantumGroup.UqSl2Quad`,
  `QuantumGroup.quadX`, `QuantumGroup.quadY`, `QuantumGroup.quadZ`, `QuantumGroup.quadLift`,
  `QuantumGroup.quad_hom_ext`, `QuantumGroup.quadRotate`, `QuantumGroup.quadCasimir`,
  `QuantumGroup.quadRotate_quadCasimir`, `QuantumGroup.quadToEquitable`,
  `QuantumGroup.eqCasimir_cyclic`.
* `QuantumGroup.chevComul`, `QuantumGroup.chevCounit`,
  `QuantumGroup.instBialgebraChevalley`, `QuantumGroup.chevAntipodeOp`,
  `QuantumGroup.instHopfAlgebraChevalley`, `QuantumGroup.chevAntipode_antipode`,
  `QuantumGroup.chevAntipode_bijective`, `QuantumGroup.chevAntipodeEquiv`,
  `QuantumGroup.chevalleyBialgEquivTauCeti`, `QuantumGroup.chevalleyToUqGl2`,
  `QuantumGroup.chevalleyToUqGl2Quot`, `QuantumGroup.chevalleyToUqGl2Quot_injective`,
  `QuantumGroup.chevalleyToUqGl2_injective`.
* `QuantumGroup.eqComul`, `QuantumGroup.eqCounit`, `QuantumGroup.instBialgebraEquitable`,
  `QuantumGroup.eqAntipodeOp`, `QuantumGroup.instHopfAlgebraEquitable`,
  `QuantumGroup.eq_comul_eq_of_generators`, `QuantumGroup.eq_counit_eq_of_generators`,
  `QuantumGroup.eq_antipode_eq_of_conv`, `QuantumGroup.equitableBialgEquivChevalley`,
  `QuantumGroup.equitableBialgEquivTauCeti`, `QuantumGroup.eqAntipode_antipode`,
  `QuantumGroup.eqAntipode_bijective`, `QuantumGroup.eqAntipodeEquiv`,
  `QuantumGroup.equitableToUqGl2`, `QuantumGroup.equitableToUqGl2Quot`,
  `QuantumGroup.equitableToUqGl2Quot_injective`, `QuantumGroup.equitableToUqGl2_injective`.
* `QuantumGroup.comul_mem_equitableBorel_tensor`,
  `QuantumGroup.comul_mem_equitableBorel_rTensor`, `QuantumGroup.equitableBorelSubcomodule`,
  `QuantumGroup.chevalleyBorel`, `QuantumGroup.comul_mem_chevalleyBorel_tensor`,
  `QuantumGroup.comul_mem_chevalleyBorel_rTensor`, `QuantumGroup.chevalleyBorelSubcomodule`,
  `QuantumGroup.tauCetiBorel`, `QuantumGroup.comul_mem_tauCetiBorel_tensor`,
  `QuantumGroup.comul_mem_tauCetiBorel_rTensor`, `QuantumGroup.tauCetiBorelSubcomodule`.
-/

@[expose] public section

open scoped TensorProduct

namespace QuantumGroup

open TauCeti TauCeti.UqSl2

private lemma ne_zero_of_sub_inv_ne_zero {𝕜 : Type*} [Field 𝕜] {q : 𝕜}
    (h : q - q⁻¹ ≠ 0) : q ≠ 0 := by
  rintro rfl; simp at h

private lemma chevE_zero_eq {𝕜 : Type*} [Field 𝕜] : chevE (0 : 𝕜) = 0 := by
  rw [← chevKInv_mul_chevK_mul (chevE (0 : 𝕜)), chevK_mul_chevE]; simp

private lemma chevF_zero_eq {𝕜 : Type*} [Field 𝕜] : chevF (0 : 𝕜) = 0 := by
  rw [← chevKInv_mul_chevK_mul (chevF (0 : 𝕜)), chevK_mul_chevF]; simp

/-! ### 1. Uninverted quadratic equitable algebra and cyclic rotation -/

section QuadraticEquitable

/-- The three generator labels of the uninverted quadratic equitable algebra
`UqSl2Quad 𝕜 q`. -/
inductive QuadGen | x | y | z deriving DecidableEq

/-- The defining quadratic relations of `UqSl2Quad 𝕜 q` on `FreeAlgebra 𝕜 QuadGen`. -/
inductive QuadRel {𝕜 : Type*} [Field 𝕜] (q : 𝕜) :
    FreeAlgebra 𝕜 QuadGen → FreeAlgebra 𝕜 QuadGen → Prop
  | x_qcomm_y : QuadRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .y) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .y * FreeAlgebra.ι 𝕜 .x))) 1
  | y_qcomm_z : QuadRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .y * FreeAlgebra.ι 𝕜 .z) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .z * FreeAlgebra.ι 𝕜 .y))) 1
  | z_qcomm_x : QuadRel q
      ((q - q⁻¹)⁻¹ • (q • (FreeAlgebra.ι 𝕜 .z * FreeAlgebra.ι 𝕜 .x) -
        q⁻¹ • (FreeAlgebra.ι 𝕜 .x * FreeAlgebra.ι 𝕜 .z))) 1

/-- The uninverted quadratic equitable algebra $U_q^{\mathrm{quad}}(\mathfrak{sl}_2)$ over `𝕜`. -/
def UqSl2Quad (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Type _ := RingQuot (QuadRel (𝕜 := 𝕜) q)

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Ring (UqSl2Quad 𝕜 q) :=
  inferInstanceAs (Ring (RingQuot (QuadRel (𝕜 := 𝕜) q)))

instance (𝕜 : Type*) [Field 𝕜] (q : 𝕜) : Algebra 𝕜 (UqSl2Quad 𝕜 q) :=
  inferInstanceAs (Algebra 𝕜 (RingQuot (QuadRel (𝕜 := 𝕜) q)))

section QuadAPI

variable {𝕜 : Type*} [Field 𝕜] {q : 𝕜}

/-- The canonical quotient map from the free algebra to `UqSl2Quad 𝕜 q`. -/
def quadMkAlgHom (q : 𝕜) : FreeAlgebra 𝕜 QuadGen →ₐ[𝕜] UqSl2Quad 𝕜 q :=
  RingQuot.mkAlgHom 𝕜 (QuadRel (𝕜 := 𝕜) q)

/-- The image of a generator label in `UqSl2Quad 𝕜 q`. -/
def quadGenerator (q : 𝕜) (g : QuadGen) : UqSl2Quad 𝕜 q := quadMkAlgHom q (FreeAlgebra.ι 𝕜 g)

@[simp] theorem quadMkAlgHom_ι (q : 𝕜) (g : QuadGen) :
    quadMkAlgHom q (FreeAlgebra.ι 𝕜 g) = quadGenerator q g := (rfl)

/-- The generator `X` of `UqSl2Quad 𝕜 q`. -/
abbrev quadX (q : 𝕜) : UqSl2Quad 𝕜 q := quadGenerator q .x

/-- The generator `Y` of `UqSl2Quad 𝕜 q`. -/
abbrev quadY (q : 𝕜) : UqSl2Quad 𝕜 q := quadGenerator q .y

/-- The generator `Z` of `UqSl2Quad 𝕜 q`. -/
abbrev quadZ (q : 𝕜) : UqSl2Quad 𝕜 q := quadGenerator q .z

private lemma quad_rel {a b : FreeAlgebra 𝕜 QuadGen} (h : QuadRel (𝕜 := 𝕜) q a b) :
    quadMkAlgHom q a = quadMkAlgHom q b := RingQuot.mkAlgHom_rel 𝕜 h

/-- Normalized $q$-commutation relation between `X` and `Y` in `UqSl2Quad 𝕜 q`. -/
theorem quadX_qcomm_quadY :
    (q - q⁻¹)⁻¹ • (q • (quadX q * quadY q) - q⁻¹ • (quadY q * quadX q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, quadMkAlgHom_ι] using
    quad_rel (.x_qcomm_y : QuadRel q _ _)

/-- Normalized $q$-commutation relation between `Y` and `Z` in `UqSl2Quad 𝕜 q`. -/
theorem quadY_qcomm_quadZ :
    (q - q⁻¹)⁻¹ • (q • (quadY q * quadZ q) - q⁻¹ • (quadZ q * quadY q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, quadMkAlgHom_ι] using
    quad_rel (.y_qcomm_z : QuadRel q _ _)

/-- Normalized $q$-commutation relation between `Z` and `X` in `UqSl2Quad 𝕜 q`. -/
theorem quadZ_qcomm_quadX :
    (q - q⁻¹)⁻¹ • (q • (quadZ q * quadX q) - q⁻¹ • (quadX q * quadZ q)) = 1 := by
  simpa only [map_sub, map_mul, map_smul, map_one, quadMkAlgHom_ι] using
    quad_rel (.z_qcomm_x : QuadRel q _ _)

/-- Universal property of `UqSl2Quad 𝕜 q`. -/
def quadLift {B : Type*} [Ring B] [Algebra 𝕜 B] (q : 𝕜) (vx vy vz : B)
    (hxy : (q - q⁻¹)⁻¹ • (q • (vx * vy) - q⁻¹ • (vy * vx)) = 1)
    (hyz : (q - q⁻¹)⁻¹ • (q • (vy * vz) - q⁻¹ • (vz * vy)) = 1)
    (hzx : (q - q⁻¹)⁻¹ • (q • (vz * vx) - q⁻¹ • (vx * vz)) = 1) : UqSl2Quad 𝕜 q →ₐ[𝕜] B :=
  RingQuot.liftAlgHom 𝕜 ⟨FreeAlgebra.lift 𝕜 (fun | .x => vx | .y => vy | .z => vz), by
    rintro _ _ (h | h | h)
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hxy
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hyz
    · simpa only [map_sub, map_mul, map_smul, map_one, FreeAlgebra.lift_ι_apply] using hzx⟩

section QuadLiftProps
variable {B : Type*} [Ring B] [Algebra 𝕜 B]

@[simp] theorem quadLift_x (q : 𝕜) (vx vy vz : B) (hxy hyz hzx) :
    quadLift q vx vy vz hxy hyz hzx (quadX q) = vx :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem quadLift_y (q : 𝕜) (vx vy vz : B) (hxy hyz hzx) :
    quadLift q vx vy vz hxy hyz hzx (quadY q) = vy :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

@[simp] theorem quadLift_z (q : 𝕜) (vx vy vz : B) (hxy hyz hzx) :
    quadLift q vx vy vz hxy hyz hzx (quadZ q) = vz :=
  (RingQuot.liftAlgHom_mkAlgHom_apply 𝕜 _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two `𝕜`-algebra homomorphisms from `UqSl2Quad 𝕜 q` agreeing on `X, Y, Z` are equal. -/
@[ext high]
theorem quad_hom_ext {F G : UqSl2Quad 𝕜 q →ₐ[𝕜] B}
    (hx : F (quadX q) = G (quadX q)) (hy : F (quadY q) = G (quadY q))
    (hz : F (quadZ q) = G (quadZ q)) : F = G := by
  apply RingQuot.ringQuot_ext' 𝕜 F G; apply FreeAlgebra.hom_ext; funext g; cases g <;> assumption

end QuadLiftProps

/-- The order-$3$ cyclic rotation automorphism $r(X, Y, Z) = (Y, Z, X)$ of `UqSl2Quad 𝕜 q`. -/
def quadRotate (q : 𝕜) : UqSl2Quad 𝕜 q ≃ₐ[𝕜] UqSl2Quad 𝕜 q :=
  let r : UqSl2Quad 𝕜 q →ₐ[𝕜] UqSl2Quad 𝕜 q :=
    quadLift q (quadY q) (quadZ q) (quadX q) quadY_qcomm_quadZ quadZ_qcomm_quadX quadX_qcomm_quadY
  have hr3 : r.comp (r.comp r) = AlgHom.id 𝕜 (UqSl2Quad 𝕜 q) := by
    apply quad_hom_ext <;> simp [r]
  AlgEquiv.ofAlgHom r (r.comp r) hr3 (by rw [AlgHom.comp_assoc, hr3])

@[simp] theorem quadRotate_x : quadRotate q (quadX q) = quadY q := by
  dsimp [quadRotate]; exact quadLift_x ..

@[simp] theorem quadRotate_y : quadRotate q (quadY q) = quadZ q := by
  dsimp [quadRotate]; exact quadLift_y ..

@[simp] theorem quadRotate_z : quadRotate q (quadZ q) = quadX q := by
  dsimp [quadRotate]; exact quadLift_z ..

@[simp] theorem quadRotate_symm_x : (quadRotate q).symm (quadX q) = quadZ q := by
  rw [AlgEquiv.symm_apply_eq, quadRotate_z]

@[simp] theorem quadRotate_symm_y : (quadRotate q).symm (quadY q) = quadX q := by
  rw [AlgEquiv.symm_apply_eq, quadRotate_x]

@[simp] theorem quadRotate_symm_z : (quadRotate q).symm (quadZ q) = quadY q := by
  rw [AlgEquiv.symm_apply_eq, quadRotate_y]

/-- Applying `quadRotate q` three times is the identity. -/
@[simp] theorem quadRotate_cubed (a : UqSl2Quad 𝕜 q) :
    quadRotate q (quadRotate q (quadRotate q a)) = a := by
  have h : (quadRotate q).toAlgHom.comp ((quadRotate q).toAlgHom.comp (quadRotate q).toAlgHom) =
      AlgHom.id 𝕜 (UqSl2Quad 𝕜 q) := by apply quad_hom_ext <;> simp
  exact DFunLike.congr_fun h a

/-- The cyclic rotation automorphism `quadRotate q` has order dividing $3$. -/
theorem quadRotate_pow_three : (quadRotate q) ^ 3 = 1 := by
  ext a; simp [pow_succ]

/-- The quadratic equitable Casimir element $\Omega_e = q X + q^{-1} Y + q Z - q X Y Z$. -/
def quadCasimir (q : 𝕜) : UqSl2Quad 𝕜 q :=
  q • quadX q + q⁻¹ • quadY q + q • quadZ q - q • (quadX q * quadY q * quadZ q)

/-- Defining formula for `quadCasimir`. -/
theorem quadCasimir_def (q : 𝕜) :
    quadCasimir q =
      q • quadX q + q⁻¹ • quadY q + q • quadZ q - q • (quadX q * quadY q * quadZ q) := (rfl)

/-- Cyclic identity for `quadCasimir`:
$q X + q^{-1} Y + q Z - q X Y Z = q Y + q^{-1} Z + q X - q Y Z X$. -/
theorem quadCasimir_cyclic :
    quadCasimir q =
      q • quadY q + q⁻¹ • quadZ q + q • quadX q - q • (quadY q * quadZ q * quadX q) := by
  rcases eq_or_ne (q - q⁻¹) 0 with hd | hd
  · have hzero : (0 : UqSl2Quad 𝕜 q) = 1 := by
      simpa only [hd, inv_zero, zero_smul] using quadX_qcomm_quadY (q := q)
    have : Subsingleton (UqSl2Quad 𝕜 q) := subsingleton_of_zero_eq_one hzero
    exact Subsingleton.elim _ _
  · have hxy : q • (quadX q * quadY q) =
        q⁻¹ • (quadY q * quadX q) + (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) := by
      have h := congrArg ((q - q⁻¹) • ·) (quadX_qcomm_quadY (q := q))
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul] at h
      rw [← h]; abel
    have hzx : q⁻¹ • (quadX q * quadZ q) =
        q • (quadZ q * quadX q) - (q - q⁻¹) • (1 : UqSl2Quad 𝕜 q) := by
      have h := congrArg ((q - q⁻¹) • ·) (quadZ_qcomm_quadX (q := q))
      rw [smul_smul, mul_inv_cancel₀ hd, one_smul] at h
      rw [← h]; abel
    have hxyz : q • (quadX q * quadY q * quadZ q) =
        q • (quadY q * quadZ q * quadX q) - (q - q⁻¹) • quadY q + (q - q⁻¹) • quadZ q := by
      calc q • (quadX q * quadY q * quadZ q)
          = (q • (quadX q * quadY q)) * quadZ q := by rw [smul_mul_assoc]
        _ = (q⁻¹ • (quadY q * quadX q) + (q - q⁻¹) • 1) * quadZ q := by rw [hxy]
        _ = quadY q * (q⁻¹ • (quadX q * quadZ q)) + (q - q⁻¹) • quadZ q := by
            simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
        _ = quadY q * (q • (quadZ q * quadX q) - (q - q⁻¹) • 1) + (q - q⁻¹) • quadZ q := by
            rw [hzx]
        _ = q • (quadY q * quadZ q * quadX q) - (q - q⁻¹) • quadY q + (q - q⁻¹) • quadZ q := by
            simp only [mul_sub, mul_smul_comm, mul_one, mul_assoc]
    rw [quadCasimir_def, hxyz]; match_scalars <;> abel

/-- The cyclic rotation `quadRotate q` fixes `quadCasimir q`. -/
@[simp] theorem quadRotate_quadCasimir : quadRotate q (quadCasimir q) = quadCasimir q := by
  nth_rw 1 [quadCasimir_def]
  simp only [map_sub, map_add, map_smul, map_mul, quadRotate_x, quadRotate_y, quadRotate_z]
  exact quadCasimir_cyclic.symm

/-- Canonical `𝕜`-algebra homomorphism from `UqSl2Quad 𝕜 q` to `Equitable 𝕜 q`. -/
def quadToEquitable (q : 𝕜) : UqSl2Quad 𝕜 q →ₐ[𝕜] Equitable 𝕜 q :=
  quadLift q (eqX q) (eqY q) (eqZ q) eqX_qcomm_eqY eqY_qcomm_eqZ eqZ_qcomm_eqX

@[simp] theorem quadToEquitable_x : quadToEquitable q (quadX q) = eqX q := quadLift_x ..

@[simp] theorem quadToEquitable_y : quadToEquitable q (quadY q) = eqY q := quadLift_y ..

@[simp] theorem quadToEquitable_z : quadToEquitable q (quadZ q) = eqZ q := quadLift_z ..

@[simp] theorem quadToEquitable_quadCasimir :
    quadToEquitable q (quadCasimir q) = eqCasimir q := by
  rw [quadCasimir_def, eqCasimir_def]; simp

/-- Cyclic forms of the equitable Casimir element in `Equitable 𝕜 q`. -/
theorem eqCasimir_cyclic (q : 𝕜) :
    eqCasimir q = q • eqY q + q⁻¹ • eqZ q + q • eqX q - q • (eqY q * eqZ q * eqX q) ∧
      eqCasimir q = q • eqZ q + q⁻¹ • eqX q + q • eqY q - q • (eqZ q * eqX q * eqY q) := by
  have h1 := congrArg (quadToEquitable q) (quadCasimir_cyclic (q := q))
  have h2 := congrArg (quadToEquitable q)
    ((congrArg (quadRotate q) (quadCasimir_cyclic (q := q))).symm.trans quadRotate_quadCasimir)
  simp only [quadToEquitable_quadCasimir, map_sub, map_add, map_smul, map_mul, quadRotate_x,
    quadRotate_y, quadRotate_z, quadToEquitable_x, quadToEquitable_y, quadToEquitable_z] at h1 h2
  exact ⟨h1, h2.symm⟩

end QuadAPI

end QuadraticEquitable

/-! ### 2. Hopf algebra structure on `Chevalley 𝕜 q` and `UqGl2` embeddings -/

section ChevalleyHopf

variable {𝕜 : Type*} [Field 𝕜]

/-- The comultiplication `𝕜`-algebra homomorphism on `Chevalley 𝕜 q`. -/
noncomputable def chevComul (q : 𝕜) : Chevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q ⊗[𝕜] Chevalley 𝕜 q :=
  chevLift q
    (chevE q ⊗ₜ[𝕜] 1 + chevK q ⊗ₜ[𝕜] chevE q)
    (chevF q ⊗ₜ[𝕜] chevKInv q + 1 ⊗ₜ[𝕜] chevF q)
    (chevK q ⊗ₜ[𝕜] chevK q)
    (chevKInv q ⊗ₜ[𝕜] chevKInv q)
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def])
    (by
      simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, chevK_mul_chevE,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add])
    (by
      simp [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, chevK_mul_chevF,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add])
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp [chevE_zero_eq, chevF_zero_eq]
      · simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        rw [chevK_mul_chevF, chevE_mul_chevKInv]
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero 2 hq), one_smul]
        calc _ = (chevE q * chevF q - chevF q * chevE q) ⊗ₜ[𝕜] chevKInv q +
                chevK q ⊗ₜ[𝕜] (chevE q * chevF q - chevF q * chevE q) := by
              simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
          _ = _ := by
              rw [chevE_mul_chevF_sub]
              simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.sub_tmul,
                TensorProduct.tmul_sub, ← smul_add]
              congr 1; abel)

private theorem chevComul_eAux (q : 𝕜) :
    chevComul q (chevE q) = chevE q ⊗ₜ[𝕜] 1 + chevK q ⊗ₜ[𝕜] chevE q := chevLift_e ..

private theorem chevComul_fAux (q : 𝕜) :
    chevComul q (chevF q) = chevF q ⊗ₜ[𝕜] chevKInv q + 1 ⊗ₜ[𝕜] chevF q := chevLift_f ..

private theorem chevComul_kAux (q : 𝕜) :
    chevComul q (chevK q) = chevK q ⊗ₜ[𝕜] chevK q := chevLift_k ..

private theorem chevComul_kInvAux (q : 𝕜) :
    chevComul q (chevKInv q) = chevKInv q ⊗ₜ[𝕜] chevKInv q := chevLift_kInv ..

/-- The counit `𝕜`-algebra homomorphism on `Chevalley 𝕜 q`. -/
def chevCounit (q : 𝕜) : Chevalley 𝕜 q →ₐ[𝕜] 𝕜 :=
  chevLift q 0 0 1 1 (mul_one 1) (mul_one 1) (by simp) (by simp) (by simp)

private theorem chevCounit_eAux (q : 𝕜) : chevCounit q (chevE q) = 0 := chevLift_e ..

private theorem chevCounit_fAux (q : 𝕜) : chevCounit q (chevF q) = 0 := chevLift_f ..

private theorem chevCounit_kAux (q : 𝕜) : chevCounit q (chevK q) = 1 := chevLift_k ..

private theorem chevCounit_kInvAux (q : 𝕜) : chevCounit q (chevKInv q) = 1 := chevLift_kInv ..

/-- Unconditional bialgebra structure on `Chevalley 𝕜 q` for every field `𝕜` and `q : 𝕜`. -/
noncomputable instance instBialgebraChevalley (q : 𝕜) : Bialgebra 𝕜 (Chevalley 𝕜 q) :=
  Bialgebra.ofAlgHom (chevComul q) (chevCounit q)
    (by
      apply chev_hom_ext <;>
        simp [chevComul_eAux, chevComul_fAux, chevComul_kAux, chevComul_kInvAux,
          TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
          Algebra.TensorProduct.one_def])
    (by
      apply chev_hom_ext <;>
        simp [chevComul_eAux, chevComul_fAux, chevComul_kAux, chevCounit_eAux, chevCounit_fAux,
          chevCounit_kAux])
    (by
      apply chev_hom_ext <;>
        simp [chevComul_eAux, chevComul_fAux, chevComul_kAux, chevCounit_eAux, chevCounit_fAux,
          chevCounit_kAux, chevCounit_kInvAux])

/-- Opposite-valued antipode `𝕜`-algebra homomorphism on `Chevalley 𝕜 q`. -/
def chevAntipodeOp (q : 𝕜) : Chevalley 𝕜 q →ₐ[𝕜] (Chevalley 𝕜 q)ᵐᵒᵖ :=
  chevLift q
    (MulOpposite.op (-(chevKInv q * chevE q)))
    (MulOpposite.op (-(chevF q * chevK q)))
    (MulOpposite.op (chevKInv q))
    (MulOpposite.op (chevK q))
    (by apply MulOpposite.unop_injective; simp)
    (by apply MulOpposite.unop_injective; simp)
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul, neg_mul,
        mul_neg, mul_assoc]
      rw [chevE_mul_chevKInv, mul_smul_comm, smul_neg])
    (by
      apply MulOpposite.unop_injective
      rcases eq_or_ne q 0 with rfl | hq
      · simp [chevF_zero_eq]
      · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_smul, neg_mul,
          mul_neg, mul_assoc]
        rw [chevK_mul_chevKInv, mul_one, ← mul_assoc (chevKInv q), chevKInv_mul_chevF,
          smul_mul_assoc, mul_assoc, chevKInv_mul_chevK, mul_one, smul_neg, smul_smul, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul])
    (by
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op,
        MulOpposite.unop_smul, neg_mul_neg]
      rcases eq_or_ne q 0 with rfl | hq
      · simp [chevE_zero_eq, chevF_zero_eq]
      · have h : chevKInv q * chevE q * (chevF q * chevK q) = chevE q * chevF q := by
          rw [chevKInv_mul_chevE, smul_mul_assoc, mul_assoc, ← mul_assoc (chevKInv q),
            chevKInv_mul_chevF, smul_mul_assoc, mul_smul_comm, smul_smul, inv_pow,
            inv_mul_cancel₀ (pow_ne_zero 2 hq), one_smul, mul_assoc (chevF q),
            chevKInv_mul_chevK, mul_one]
        rw [h, mul_assoc (chevF q), chevK_mul_chevKInv_mul, ← neg_sub, chevE_mul_chevF_sub,
          ← smul_neg, neg_sub])

private theorem chevAntipodeOp_eAux (q : 𝕜) :
    chevAntipodeOp q (chevE q) = MulOpposite.op (-(chevKInv q * chevE q)) := chevLift_e ..

private theorem chevAntipodeOp_fAux (q : 𝕜) :
    chevAntipodeOp q (chevF q) = MulOpposite.op (-(chevF q * chevK q)) := chevLift_f ..

private theorem chevAntipodeOp_kAux (q : 𝕜) :
    chevAntipodeOp q (chevK q) = MulOpposite.op (chevKInv q) := chevLift_k ..

private theorem chevAntipodeOp_kInvAux (q : 𝕜) :
    chevAntipodeOp q (chevKInv q) = MulOpposite.op (chevK q) := chevLift_kInv ..

/-- Unconditional Hopf algebra structure on `Chevalley 𝕜 q` for every field `𝕜` and `q : 𝕜`. -/
noncomputable instance instHopfAlgebraChevalley (q : 𝕜) : HopfAlgebra 𝕜 (Chevalley 𝕜 q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (chevAntipodeOp q) (chev_adjoin_range_generator q)
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, chevComul_eAux, chevComul_fAux, chevComul_kAux,
          chevComul_kInvAux, chevCounit_eAux, chevCounit_fAux, chevCounit_kAux, chevCounit_kInvAux,
          chevAntipodeOp_eAux, chevAntipodeOp_fAux, chevAntipodeOp_kAux, chevAntipodeOp_kInvAux,
          mul_assoc])
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, chevComul_eAux, chevComul_fAux, chevComul_kAux,
          chevComul_kInvAux, chevCounit_eAux, chevCounit_fAux, chevCounit_kAux, chevCounit_kInvAux,
          chevAntipodeOp_eAux, chevAntipodeOp_fAux, chevAntipodeOp_kAux, chevAntipodeOp_kInvAux,
          ← mul_assoc (chevK q)])

@[simp] theorem chevComul_e (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (chevE q) = chevE q ⊗ₜ[𝕜] 1 + chevK q ⊗ₜ[𝕜] chevE q :=
  chevComul_eAux q

@[simp] theorem chevComul_f (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (chevF q) = chevF q ⊗ₜ[𝕜] chevKInv q + 1 ⊗ₜ[𝕜] chevF q :=
  chevComul_fAux q

@[simp] theorem chevComul_k (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (chevK q) = chevK q ⊗ₜ[𝕜] chevK q := chevComul_kAux q

@[simp] theorem chevComul_kInv (q : 𝕜) :
    Coalgebra.comul (R := 𝕜) (chevKInv q) = chevKInv q ⊗ₜ[𝕜] chevKInv q := chevComul_kInvAux q

@[simp] theorem chevCounit_e (q : 𝕜) : Coalgebra.counit (R := 𝕜) (chevE q) = 0 := chevCounit_eAux q

@[simp] theorem chevCounit_f (q : 𝕜) : Coalgebra.counit (R := 𝕜) (chevF q) = 0 := chevCounit_fAux q

@[simp] theorem chevCounit_k (q : 𝕜) : Coalgebra.counit (R := 𝕜) (chevK q) = 1 := chevCounit_kAux q

@[simp] theorem chevCounit_kInv (q : 𝕜) : Coalgebra.counit (R := 𝕜) (chevKInv q) = 1 :=
  chevCounit_kInvAux q

@[simp] theorem chevAntipode_e (q : 𝕜) :
    HopfAlgebra.antipode 𝕜 (chevE q) = -(chevKInv q * chevE q) := by
  simp [HopfAlgebra.antipode, chevAntipodeOp_eAux]

@[simp] theorem chevAntipode_f (q : 𝕜) :
    HopfAlgebra.antipode 𝕜 (chevF q) = -(chevF q * chevK q) := by
  simp [HopfAlgebra.antipode, chevAntipodeOp_fAux]

@[simp] theorem chevAntipode_k (q : 𝕜) : HopfAlgebra.antipode 𝕜 (chevK q) = chevKInv q := by
  simp [HopfAlgebra.antipode, chevAntipodeOp_kAux]

@[simp] theorem chevAntipode_kInv (q : 𝕜) : HopfAlgebra.antipode 𝕜 (chevKInv q) = chevK q := by
  simp [HopfAlgebra.antipode, chevAntipodeOp_kInvAux]

@[simp] theorem chevComul_apply (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevComul q x = Coalgebra.comul x := rfl

@[simp] theorem chevCounit_apply (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevCounit q x = Coalgebra.counit x := rfl

@[simp] theorem chevAntipodeOp_apply (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevAntipodeOp q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := rfl

private theorem opComm_chevAntipodeOp_comp_chevAntipodeOp (q : 𝕜) :
    (AlgHom.opComm (chevAntipodeOp q)).comp (chevAntipodeOp q) =
      (MulSemiringAction.toAlgEquiv 𝕜 (Chevalley 𝕜 q)
        (ConjAct.toConjAct (chevKUnit q)⁻¹)).toAlgHom := by
  apply chev_hom_ext <;>
    simp [ConjAct.units_smul_def, HopfAlgebra.antipode_mul_antidistrib, mul_assoc]

/-- The square of the antipode on `Chevalley 𝕜 q` is `S²(x) = K⁻¹ x K`. -/
theorem chevAntipode_antipode (q : 𝕜) (x : Chevalley 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (HopfAlgebra.antipode 𝕜 x) = chevKInv q * x * chevK q := by
  simpa [ConjAct.units_smul_def] using
    AlgHom.congr_fun (opComm_chevAntipodeOp_comp_chevAntipodeOp q) x

/-- The antipode on `Chevalley 𝕜 q` is bijective for every field `𝕜` and `q : 𝕜`. -/
theorem chevAntipode_bijective (q : 𝕜) :
    Function.Bijective (HopfAlgebra.antipode 𝕜 : Chevalley 𝕜 q →ₗ[𝕜] Chevalley 𝕜 q) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode (g := (chevKUnit q)⁻¹) fun x ↦ by
    simpa using chevAntipode_antipode q x

/-- The antipode of `Chevalley 𝕜 q` as an algebra isomorphism onto `(Chevalley 𝕜 q)ᵐᵒᵖ`. -/
noncomputable def chevAntipodeEquiv (q : 𝕜) : Chevalley 𝕜 q ≃ₐ[𝕜] (Chevalley 𝕜 q)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (chevAntipodeOp q)
    ((MulOpposite.opEquiv.bijective).comp (chevAntipode_bijective q))

@[simp] theorem chevAntipodeEquiv_toAlgHom (q : 𝕜) :
    (chevAntipodeEquiv q).toAlgHom = chevAntipodeOp q := (rfl)

@[simp] theorem chevAntipodeEquiv_apply (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevAntipodeEquiv q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := (rfl)

/-- The inverse antipode on `Chevalley 𝕜 q` is `x ↦ K S(x) K⁻¹`. -/
theorem chevAntipodeEquiv_symm_apply (q : 𝕜) (x : (Chevalley 𝕜 q)ᵐᵒᵖ) :
    (chevAntipodeEquiv q).symm x = chevK q * HopfAlgebra.antipode 𝕜 x.unop * chevKInv q := by
  rw [AlgEquiv.symm_apply_eq, chevAntipodeEquiv_apply, ← MulOpposite.unop_inj,
    MulOpposite.unop_op]
  simp only [HopfAlgebra.antipode_mul_antidistrib, chevAntipode_antipode, chevAntipode_k,
    chevAntipode_kInv]
  rw [mul_assoc, mul_assoc, chevK_mul_chevKInv, mul_one, ← mul_assoc, chevK_mul_chevKInv, one_mul]

@[simp] theorem chevAntipodeEquiv_symm_op_e (q : 𝕜) :
    (chevAntipodeEquiv q).symm (MulOpposite.op (chevE q)) = -(chevE q * chevKInv q) := by
  simp [chevAntipodeEquiv_symm_apply, ← mul_assoc]

@[simp] theorem chevAntipodeEquiv_symm_op_f (q : 𝕜) :
    (chevAntipodeEquiv q).symm (MulOpposite.op (chevF q)) = -(chevK q * chevF q) := by
  simp [chevAntipodeEquiv_symm_apply, mul_assoc]

@[simp] theorem chevAntipodeEquiv_symm_op_k (q : 𝕜) :
    (chevAntipodeEquiv q).symm (MulOpposite.op (chevK q)) = chevKInv q := by
  simp [chevAntipodeEquiv_symm_apply]

@[simp] theorem chevAntipodeEquiv_symm_op_kInv (q : 𝕜) :
    (chevAntipodeEquiv q).symm (MulOpposite.op (chevKInv q)) = chevK q := by
  simp [chevAntipodeEquiv_symm_apply, mul_assoc]

/-- When `[Fact (q ≠ 0)]`, `chevalleyEquivTauCeti q` is a bialgebra (hence Hopf algebra)
equivalence `Chevalley ℂ q ≃ₐc[ℂ] TauCeti.UqSl2 q`. -/
noncomputable def chevalleyBialgEquivTauCeti (q : ℂ) [Fact (q ≠ 0)] :
    Chevalley ℂ q ≃ₐc[ℂ] UqSl2 q :=
  BialgEquiv.ofAlgEquiv (chevalleyEquivTauCeti q)
    (by apply chev_hom_ext <;> simp)
    (by apply chev_hom_ext <;> simp)

@[simp] theorem chevalleyBialgEquivTauCeti_apply (q : ℂ) [Fact (q ≠ 0)] (x : Chevalley ℂ q) :
    chevalleyBialgEquivTauCeti q x = chevalleyEquivTauCeti q x := (rfl)

@[simp] theorem chevalleyBialgEquivTauCeti_toAlgEquiv (q : ℂ) [Fact (q ≠ 0)] :
    (chevalleyBialgEquivTauCeti q : Chevalley ℂ q ≃ₐ[ℂ] UqSl2 q) = chevalleyEquivTauCeti q :=
  (rfl)

@[simp] theorem chevalleyBialgEquivTauCeti_symm_apply (q : ℂ) [Fact (q ≠ 0)] (y : UqSl2 q) :
    (chevalleyBialgEquivTauCeti q).symm y = (chevalleyEquivTauCeti q).symm y := (rfl)

/-- When `[Fact (q ≠ 0)]`, `chevalleyEquivTauCeti q` intertwines comultiplication. -/
theorem chevalleyEquivTauCeti_comul (q : ℂ) [Fact (q ≠ 0)] (x : Chevalley ℂ q) :
    Coalgebra.comul (R := ℂ) (chevalleyEquivTauCeti q x) =
      TensorProduct.map (chevalleyEquivTauCeti q).toLinearMap
        (chevalleyEquivTauCeti q).toLinearMap (Coalgebra.comul (R := ℂ) x) :=
  (CoalgHomClass.map_comp_comul_apply (chevalleyBialgEquivTauCeti q) x).symm

/-- When `[Fact (q ≠ 0)]`, `chevalleyEquivTauCeti q` intertwines the counit. -/
theorem chevalleyEquivTauCeti_counit (q : ℂ) [Fact (q ≠ 0)] (x : Chevalley ℂ q) :
    Coalgebra.counit (R := ℂ) (chevalleyEquivTauCeti q x) = Coalgebra.counit (R := ℂ) x :=
  CoalgHomClass.counit_comp_apply (chevalleyBialgEquivTauCeti q) x

/-- When `[Fact (q ≠ 0)]`, `chevalleyEquivTauCeti q` intertwines the antipode. -/
theorem chevalleyEquivTauCeti_antipode (q : ℂ) [Fact (q ≠ 0)] (x : Chevalley ℂ q) :
    HopfAlgebra.antipode ℂ (chevalleyEquivTauCeti q x) =
      chevalleyEquivTauCeti q (HopfAlgebra.antipode ℂ x) :=
  (BialgHomClass.map_antipode (chevalleyBialgEquivTauCeti q) x).symm

/-- The canonical Hopf algebra embedding `Chevalley 𝕜 q →ₐc[𝕜] UqGl2 𝕜 q`. -/
noncomputable def chevalleyToUqGl2 (q : 𝕜) : Chevalley 𝕜 q →ₐc[𝕜] UqGl2 𝕜 q :=
  let φ : Chevalley 𝕜 q →ₐ[𝕜] UqGl2 𝕜 q :=
    chevLift q (UqGl2.e q) (UqGl2.f q) (UqGl2.k₁ q * UqGl2.k₂Inv q)
      (UqGl2.k₁Inv q * UqGl2.k₂ q)
      (by rw [mul_assoc (UqGl2.k₁ q), ← mul_assoc (UqGl2.k₂Inv q), ← UqGl2.k₁Inv_mul_k₂Inv,
          mul_assoc (UqGl2.k₁Inv q)]; simp)
      (by rw [mul_assoc (UqGl2.k₁Inv q), ← mul_assoc (UqGl2.k₂ q), ← UqGl2.k₁_mul_k₂,
          mul_assoc (UqGl2.k₁ q)]; simp)
      (by rw [mul_assoc, UqGl2.k₂Inv_mul_e, mul_smul_comm, ← mul_assoc, UqGl2.k₁_mul_e,
          smul_mul_assoc, smul_smul, sq, mul_assoc])
      (by rw [mul_assoc, UqGl2.k₂Inv_mul_f, mul_smul_comm, ← mul_assoc, UqGl2.k₁_mul_f,
          smul_mul_assoc, smul_smul, sq, mul_assoc])
      UqGl2.e_mul_f_sub_f_mul_e
  BialgHom.ofAlgHom φ (by apply chev_hom_ext <;> simp [φ])
    (by apply chev_hom_ext <;> simp [φ, Algebra.TensorProduct.tmul_mul_tmul])

@[simp] theorem chevalleyToUqGl2_e (q : 𝕜) : chevalleyToUqGl2 q (chevE q) = UqGl2.e q := by
  dsimp [chevalleyToUqGl2]; exact chevLift_e ..

@[simp] theorem chevalleyToUqGl2_f (q : 𝕜) : chevalleyToUqGl2 q (chevF q) = UqGl2.f q := by
  dsimp [chevalleyToUqGl2]; exact chevLift_f ..

@[simp] theorem chevalleyToUqGl2_k (q : 𝕜) :
    chevalleyToUqGl2 q (chevK q) = UqGl2.k₁ q * UqGl2.k₂Inv q := by
  dsimp [chevalleyToUqGl2]; exact chevLift_k ..

@[simp] theorem chevalleyToUqGl2_kInv (q : 𝕜) :
    chevalleyToUqGl2 q (chevKInv q) = UqGl2.k₁Inv q * UqGl2.k₂ q := by
  dsimp [chevalleyToUqGl2]; exact chevLift_kInv ..

/-- The canonical Hopf algebra embedding `Chevalley 𝕜 q →ₐc[𝕜] UqGl2Quot 𝕜 q`. -/
noncomputable def chevalleyToUqGl2Quot (q : 𝕜) : Chevalley 𝕜 q →ₐc[𝕜] UqGl2.UqGl2Quot 𝕜 q :=
  (UqGl2.quotMkBialgHom q).comp (chevalleyToUqGl2 q)

@[simp] theorem chevalleyToUqGl2Quot_apply (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevalleyToUqGl2Quot q x = UqGl2.quotMk q (chevalleyToUqGl2 q x) := (rfl)

/-- `chevalleyToUqGl2Quot q` sends `E` to `quotMk q (e q)`. -/
theorem chevalleyToUqGl2Quot_e (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevE q) = UqGl2.quotMk q (UqGl2.e q) := by simp

/-- `chevalleyToUqGl2Quot q` sends `F` to `quotMk q (f q)`. -/
theorem chevalleyToUqGl2Quot_f (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevF q) = UqGl2.quotMk q (UqGl2.f q) := by simp

/-- `chevalleyToUqGl2Quot q` sends `K` to `(quotMk q (k₁ q)) ^ 2`. -/
theorem chevalleyToUqGl2Quot_k (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevK q) = UqGl2.quotMk q (UqGl2.k₁ q) ^ 2 := by
  simp [UqGl2.quotMk_k₂Inv_eq_k₁, sq]

/-- `chevalleyToUqGl2Quot q` sends `K⁻¹` to `(quotMk q (k₁Inv q)) ^ 2`. -/
theorem chevalleyToUqGl2Quot_kInv (q : 𝕜) :
    chevalleyToUqGl2Quot q (chevKInv q) = UqGl2.quotMk q (UqGl2.k₁Inv q) ^ 2 := by
  simp [UqGl2.quotMk_k₂_eq_k₁Inv, sq]

/-- Compatibility of `chevalleyToUqGl2` with `TauCeti.UqSl2` over `ℂ`. -/
theorem chevalleyToUqGl2_eq_tauCeti (q : ℂ) :
    (chevalleyToUqGl2 q : Chevalley ℂ q →ₐ[ℂ] UqGl2 ℂ q) =
      (UqGl2.tauCetiToUqGl2 q).comp (chevalleyEquivTauCeti q).toAlgHom := by
  apply chev_hom_ext <;> simp

private def chevCrossedTwist (q : 𝕜) : Chevalley 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q :=
  chevLift q (q • chevE q) (q⁻¹ • chevF q) (chevK q) (chevKInv q)
    chevK_mul_chevKInv chevKInv_mul_chevK
    (by rw [mul_smul_comm, chevK_mul_chevE, smul_mul_assoc, smul_comm])
    (by rw [mul_smul_comm, chevK_mul_chevF, smul_mul_assoc, smul_comm])
    (by
      rcases eq_or_ne q 0 with rfl | hq
      · simp [chevE_zero_eq, chevF_zero_eq]
      · simp [smul_smul, hq, chevE_mul_chevF_sub])

@[local simp] private theorem chevCrossedTwist_e (q : 𝕜) :
    chevCrossedTwist q (chevE q) = q • chevE q := chevLift_e ..

@[local simp] private theorem chevCrossedTwist_f (q : 𝕜) :
    chevCrossedTwist q (chevF q) = q⁻¹ • chevF q := chevLift_f ..

@[local simp] private theorem chevCrossedTwist_k (q : 𝕜) :
    chevCrossedTwist q (chevK q) = chevK q := chevLift_k ..

@[local simp] private theorem chevCrossedTwist_kInv (q : 𝕜) :
    chevCrossedTwist q (chevKInv q) = chevKInv q := chevLift_kInv ..

private theorem chevCrossedTwist_crossedTwist_mul_k (q : 𝕜) (x : Chevalley 𝕜 q) :
    chevCrossedTwist q (chevCrossedTwist q x) * chevK q = chevK q * x := by
  induction x using chev_induction with
  | algebraMap c => simp [Algebra.commutes]
  | generator g =>
    cases g <;> simp [chevK_mul_chevE, chevK_mul_chevF, smul_smul, sq]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb =>
    calc chevCrossedTwist q (chevCrossedTwist q (a * b)) * chevK q
        = chevCrossedTwist q (chevCrossedTwist q a) *
            (chevCrossedTwist q (chevCrossedTwist q b) * chevK q) := by
          simp only [map_mul, mul_assoc]
      _ = chevK q * (a * b) := by rw [hb, ← mul_assoc, ha, mul_assoc]

@[ext]
private structure ChevCrossedExt (q : 𝕜) where
  fst : Chevalley 𝕜 q
  snd : Chevalley 𝕜 q

private instance (q : 𝕜) : Zero (ChevCrossedExt q) := ⟨⟨0, 0⟩⟩

private instance (q : 𝕜) : Add (ChevCrossedExt q) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance (q : 𝕜) : Neg (ChevCrossedExt q) :=
  ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance (q : 𝕜) : One (ChevCrossedExt q) := ⟨⟨1, 0⟩⟩

private instance (q : 𝕜) : Mul (ChevCrossedExt q) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + x.snd * chevCrossedTwist q y.snd * chevK q,
    x.fst * y.snd + x.snd * chevCrossedTwist q y.fst⟩⟩

private instance (q : 𝕜) : SMul 𝕜 (ChevCrossedExt q) :=
  ⟨fun c x ↦ ⟨c • x.fst, c • x.snd⟩⟩

@[local simp] private theorem chevExt_zero_fst (q : 𝕜) : (0 : ChevCrossedExt q).fst = 0 := rfl

@[local simp] private theorem chevExt_zero_snd (q : 𝕜) : (0 : ChevCrossedExt q).snd = 0 := rfl

@[local simp] private theorem chevExt_one_fst (q : 𝕜) : (1 : ChevCrossedExt q).fst = 1 := rfl

@[local simp] private theorem chevExt_one_snd (q : 𝕜) : (1 : ChevCrossedExt q).snd = 0 := rfl

@[local simp] private theorem chevExt_add_fst (q : 𝕜) (x y : ChevCrossedExt q) :
    (x + y).fst = x.fst + y.fst := rfl

@[local simp] private theorem chevExt_add_snd (q : 𝕜) (x y : ChevCrossedExt q) :
    (x + y).snd = x.snd + y.snd := rfl

@[local simp] private theorem chevExt_neg_fst (q : 𝕜) (x : ChevCrossedExt q) :
    (-x).fst = -x.fst := rfl

@[local simp] private theorem chevExt_neg_snd (q : 𝕜) (x : ChevCrossedExt q) :
    (-x).snd = -x.snd := rfl

@[local simp] private theorem chevExt_mul_fst (q : 𝕜) (x y : ChevCrossedExt q) :
    (x * y).fst = x.fst * y.fst + x.snd * chevCrossedTwist q y.snd * chevK q := rfl

@[local simp] private theorem chevExt_mul_snd (q : 𝕜) (x y : ChevCrossedExt q) :
    (x * y).snd = x.fst * y.snd + x.snd * chevCrossedTwist q y.fst := rfl

@[local simp] private theorem chevExt_smul_fst (q : 𝕜) (c : 𝕜) (x : ChevCrossedExt q) :
    (c • x).fst = c • x.fst := rfl

@[local simp] private theorem chevExt_smul_snd (q : 𝕜) (c : 𝕜) (x : ChevCrossedExt q) :
    (c • x).snd = c • x.snd := rfl

private instance (q : 𝕜) : Ring (ChevCrossedExt q) where
  zero := 0
  add := (· + ·)
  neg := (-·)
  one := 1
  mul := (· * ·)
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  npow_zero _ := rfl; npow_succ _ _ := rfl
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp [mul_add, add_mul] <;> abel
  right_distrib _ _ _ := by ext <;> simp [add_mul] <;> abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by
    ext
    · simp only [chevExt_mul_fst, chevExt_mul_snd, mul_add, add_mul, map_add, map_mul, mul_assoc]
      rw [chevCrossedTwist_crossedTwist_mul_k]; abel
    · simp only [chevExt_mul_fst, chevExt_mul_snd, mul_add, add_mul, map_add, map_mul,
        chevCrossedTwist_k, mul_assoc]
      rw [chevCrossedTwist_crossedTwist_mul_k]; abel
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast_zero := ChevCrossedExt.ext Nat.cast_zero rfl
  natCast_succ n := ChevCrossedExt.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := ChevCrossedExt.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ChevCrossedExt.ext (Int.cast_negSucc n) neg_zero.symm

@[local simp] private theorem chevExt_sub_fst (q : 𝕜) (x y : ChevCrossedExt q) :
    (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, chevExt_add_fst, chevExt_neg_fst, sub_eq_add_neg]

@[local simp] private theorem chevExt_sub_snd (q : 𝕜) (x y : ChevCrossedExt q) :
    (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, chevExt_add_snd, chevExt_neg_snd, sub_eq_add_neg]

private instance (q : 𝕜) : Module 𝕜 (ChevCrossedExt q) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

private noncomputable instance (q : 𝕜) : Algebra 𝕜 (ChevCrossedExt q) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp [smul_add])
    (fun _ _ _ ↦ by ext <;> simp [smul_add])

private noncomputable def uqGl2QuotToChevCrossedExt (q : 𝕜) :
    UqGl2.UqGl2Quot 𝕜 q →ₐ[𝕜] ChevCrossedExt q :=
  UqGl2.quotLift q
    (UqGl2.lift q ⟨chevE q, 0⟩ ⟨chevF q, 0⟩ ⟨0, 1⟩ ⟨0, chevKInv q⟩ ⟨0, chevKInv q⟩ ⟨0, 1⟩
      (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)
      (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)
      (by
        ext
        · simp
        · rcases eq_or_ne q 0 with rfl | hq
          · simp [chevE_zero_eq]
          · simp only [chevExt_mul_snd, chevExt_smul_snd, zero_mul, zero_add, add_zero,
              chevCrossedTwist_e, mul_smul_comm, chevE_mul_chevKInv, smul_smul]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul])
      (by
        ext
        · simp
        · rcases eq_or_ne q 0 with rfl | hq
          · simp [chevF_zero_eq]
          · simp only [chevExt_mul_snd, chevExt_smul_snd, zero_mul, zero_add, add_zero,
              chevCrossedTwist_f, mul_smul_comm, chevKInv_mul_chevF, smul_smul]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hq, one_mul])
      (by ext <;> simp [chevE_mul_chevF_sub, mul_assoc]))
    (by rw [UqGl2.lift_k₁, UqGl2.lift_k₂]; ext <;> simp)

private theorem uqGl2QuotToChevCrossedExt_chevalleyToUqGl2Quot (q : 𝕜) (x : Chevalley 𝕜 q) :
    uqGl2QuotToChevCrossedExt q (chevalleyToUqGl2Quot q x) = ⟨x, 0⟩ := by
  have h : (uqGl2QuotToChevCrossedExt q).comp (chevalleyToUqGl2Quot q : _ →ₐ[𝕜] _) =
      { toFun := fun a ↦ ⟨a, 0⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ by ext <;> simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ by ext <;> simp
        commutes' := fun _ ↦ by ext <;> simp [Algebra.algebraMap_eq_smul_one] } := by
    apply chev_hom_ext
    · simp [uqGl2QuotToChevCrossedExt]
    · simp [uqGl2QuotToChevCrossedExt]
    · simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, chevalleyToUqGl2Quot_k,
        uqGl2QuotToChevCrossedExt, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, sq]
      ext <;> simp
  exact DFunLike.congr_fun h x

/-- Unconditional injectivity of `chevalleyToUqGl2Quot q` for every field `𝕜` and `q : 𝕜`. -/
theorem chevalleyToUqGl2Quot_injective (q : 𝕜) :
    Function.Injective (chevalleyToUqGl2Quot (𝕜 := 𝕜) q) := by
  intro x y hxy
  have h := congrArg (uqGl2QuotToChevCrossedExt q) hxy
  rw [uqGl2QuotToChevCrossedExt_chevalleyToUqGl2Quot,
    uqGl2QuotToChevCrossedExt_chevalleyToUqGl2Quot] at h
  exact congrArg ChevCrossedExt.fst h

/-- Unconditional injectivity of `chevalleyToUqGl2 q` for every field `𝕜` and `q : 𝕜`. -/
theorem chevalleyToUqGl2_injective (q : 𝕜) :
    Function.Injective (chevalleyToUqGl2 (𝕜 := 𝕜) q) :=
  fun _ _ hxy ↦ chevalleyToUqGl2Quot_injective q (by simp [hxy])

end ChevalleyHopf

/-! ### 3. Hopf algebra structure on `Equitable 𝕜 q` -/

section EquitableHopf

variable {𝕜 : Type*} [Field 𝕜]

section EquitableStructure

variable (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)]

/-- The comultiplication `𝕜`-algebra homomorphism on `Equitable 𝕜 q`, transported from
`Chevalley 𝕜 q` along `equitableEquivChevalley`. -/
noncomputable def eqComul : Equitable 𝕜 q →ₐ[𝕜] Equitable 𝕜 q ⊗[𝕜] Equitable 𝕜 q :=
  let hqd : q - q⁻¹ ≠ 0 := Fact.out
  let φ := equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero hqd) hqd
  (Algebra.TensorProduct.map φ.symm.toAlgHom φ.symm.toAlgHom).comp
    ((Bialgebra.comulAlgHom 𝕜 (Chevalley 𝕜 q)).comp φ.toAlgHom)

/-- The counit `𝕜`-algebra homomorphism on `Equitable 𝕜 q`, transported from `Chevalley 𝕜 q`. -/
noncomputable def eqCounit : Equitable 𝕜 q →ₐ[𝕜] 𝕜 :=
  let hqd : q - q⁻¹ ≠ 0 := Fact.out
  (Bialgebra.counitAlgHom 𝕜 (Chevalley 𝕜 q)).comp
    (equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero hqd) hqd).toAlgHom

private theorem eqComul_xAux : eqComul q (eqX q) = eqX q ⊗ₜ[𝕜] eqX q := by
  dsimp only [eqComul, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_x, Bialgebra.comulAlgHom_apply, chevComul_k,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, equitableEquivChevalley_symm_k]

private theorem eqComul_xInvAux : eqComul q (eqXInv q) = eqXInv q ⊗ₜ[𝕜] eqXInv q := by
  dsimp only [eqComul, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_xInv, Bialgebra.comulAlgHom_apply,
    chevComul_kInv, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    equitableEquivChevalley_symm_kInv]

private theorem eqComul_yAux :
    eqComul q (eqY q) = (eqY q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqY q := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  dsimp only [eqComul, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_y, Bialgebra.comulAlgHom_apply, map_add,
    map_smul, chevComul_kInv, chevComul_f, map_add, map_smul, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, map_one,
    equitableEquivChevalley_symm_kInv, equitableEquivChevalley_symm_f, smul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hqd]
  simp only [one_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private theorem eqComul_zAux :
    eqComul q (eqZ q) = (eqZ q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqZ q := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  have hq : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hqd
  have hke : Coalgebra.comul (R := 𝕜) (chevKInv q * chevE q) =
      (chevKInv q * chevE q) ⊗ₜ[𝕜] chevKInv q + 1 ⊗ₜ[𝕜] (chevKInv q * chevE q) := by
    rw [Bialgebra.comul_mul, chevComul_kInv, chevComul_e, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      chevKInv_mul_chevK]
  have hsymm : (equitableEquivChevalley hq hqd).symm (chevKInv q * chevE q) =
      (q⁻¹ * (q - q⁻¹)⁻¹) • (eqXInv q - eqZ q) := by
    rw [map_mul, equitableEquivChevalley_symm_kInv, equitableEquivChevalley_symm_e,
      mul_smul_comm, mul_sub, mul_one, ← mul_assoc, eqXInv_mul_eqX, one_mul]
  have hcoef : (q * (q - q⁻¹)) * (q⁻¹ * (q - q⁻¹)⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hq, mul_inv_cancel₀ hqd, mul_one]
  dsimp only [eqComul, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_z, Bialgebra.comulAlgHom_apply, map_sub,
    map_smul, chevComul_kInv, hke, map_sub, map_smul, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    map_one, equitableEquivChevalley_symm_kInv, hsymm, smul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, smul_smul, hcoef]
  simp only [one_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private theorem eqCounit_xAux : eqCounit q (eqX q) = 1 := by simp [eqCounit]

private theorem eqCounit_xInvAux : eqCounit q (eqXInv q) = 1 := by simp [eqCounit]

private theorem eqCounit_yAux : eqCounit q (eqY q) = 1 := by simp [eqCounit]

private theorem eqCounit_zAux : eqCounit q (eqZ q) = 1 := by simp [eqCounit]

/-- Bialgebra structure on `Equitable 𝕜 q` whenever `[Fact (q - q⁻¹ ≠ 0)]`. -/
noncomputable instance instBialgebraEquitable : Bialgebra 𝕜 (Equitable 𝕜 q) :=
  Bialgebra.ofAlgHom (eqComul q) (eqCounit q)
    (by
      apply eq_hom_ext <;>
        simp [eqComul_xAux, eqComul_xInvAux, eqComul_yAux, eqComul_zAux,
          TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul,
          TensorProduct.tmul_add, Algebra.TensorProduct.one_def] <;> abel)
    (by
      apply eq_hom_ext <;>
        simp [eqComul_xAux, eqComul_yAux, eqComul_zAux, eqCounit_xAux,
          eqCounit_yAux, eqCounit_zAux, TensorProduct.sub_tmul])
    (by
      apply eq_hom_ext <;>
        simp [eqComul_xAux, eqComul_yAux, eqComul_zAux, eqCounit_xAux, eqCounit_xInvAux,
          eqCounit_yAux, eqCounit_zAux, TensorProduct.sub_tmul])

/-- Opposite-valued antipode `𝕜`-algebra homomorphism on `Equitable 𝕜 q`. -/
noncomputable def eqAntipodeOp : Equitable 𝕜 q →ₐ[𝕜] (Equitable 𝕜 q)ᵐᵒᵖ :=
  let hqd : q - q⁻¹ ≠ 0 := Fact.out
  let φ := equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero hqd) hqd
  ((φ.symm.toAlgHom).op.comp (chevAntipodeOp q)).comp φ.toAlgHom

private theorem eqAntipodeOp_xAux :
    eqAntipodeOp q (eqX q) = MulOpposite.op (eqXInv q) := by simp [eqAntipodeOp]

private theorem eqAntipodeOp_xInvAux :
    eqAntipodeOp q (eqXInv q) = MulOpposite.op (eqX q) := by simp [eqAntipodeOp]

private theorem eqAntipodeOp_yAux :
    eqAntipodeOp q (eqY q) = MulOpposite.op (1 + eqX q - eqY q * eqX q) := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  dsimp only [eqAntipodeOp, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_y, chevAntipodeOp_apply, map_add, map_smul,
    chevAntipode_kInv, chevAntipode_f, AlgHom.op_apply_apply, MulOpposite.unop_op, map_add,
    map_smul, map_neg, map_mul, AlgEquiv.coe_toAlgHom, equitableEquivChevalley_symm_k,
    equitableEquivChevalley_symm_f, smul_mul_assoc, smul_neg, smul_smul, mul_inv_cancel₀ hqd,
    one_smul, sub_mul, eqXInv_mul_eqX]
  congr 1; abel

private theorem eqAntipodeOp_zAux :
    eqAntipodeOp q (eqZ q) = MulOpposite.op (1 + eqX q - eqZ q * eqX q) := by
  have hqd : q - q⁻¹ ≠ 0 := Fact.out
  have hq : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hqd
  have hcoef : (q * (q - q⁻¹)) * (q⁻¹ * (q - q⁻¹)⁻¹) = 1 := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hq, mul_inv_cancel₀ hqd, mul_one]
  dsimp only [eqAntipodeOp, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, equitableEquivChevalley_z, chevAntipodeOp_apply, map_sub, map_smul,
    chevAntipode_kInv, HopfAlgebra.antipode_mul_antidistrib, chevAntipode_e,
    chevAntipode_kInv, AlgHom.op_apply_apply, MulOpposite.unop_op, map_sub, map_smul, map_mul,
    map_neg, map_mul, AlgEquiv.coe_toAlgHom, equitableEquivChevalley_symm_k,
    equitableEquivChevalley_symm_kInv, equitableEquivChevalley_symm_e, mul_smul_comm,
    neg_mul, smul_mul_assoc, smul_neg, smul_smul, hcoef, one_smul, mul_sub, sub_mul, mul_one,
    eqXInv_mul_eqX, eqXInv_mul_eqX_mul, sub_neg_eq_add]
  congr 1; abel

/-- Hopf algebra structure on `Equitable 𝕜 q` whenever `[Fact (q - q⁻¹ ≠ 0)]`. -/
noncomputable instance instHopfAlgebraEquitable : HopfAlgebra 𝕜 (Equitable 𝕜 q) :=
  HopfAlgebra.ofAntipodeOfAdjoin (eqAntipodeOp q) (eq_adjoin_range_generator q)
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, eqComul_xAux, eqComul_xInvAux, eqComul_yAux,
          eqComul_zAux, eqCounit_xAux, eqCounit_xInvAux, eqCounit_yAux, eqCounit_zAux,
          eqAntipodeOp_xAux, eqAntipodeOp_xInvAux, eqAntipodeOp_yAux, eqAntipodeOp_zAux, add_mul,
          sub_mul, mul_assoc] <;> abel)
    (by
      rintro _ ⟨g, rfl⟩
      cases g <;>
        simp [Coalgebra.comul, Coalgebra.counit, eqComul_xAux, eqComul_xInvAux, eqComul_yAux,
          eqComul_zAux, eqCounit_xAux, eqCounit_xInvAux, eqCounit_yAux, eqCounit_zAux,
          eqAntipodeOp_xAux, eqAntipodeOp_xInvAux, eqAntipodeOp_yAux, eqAntipodeOp_zAux,
          sub_mul])

@[simp] theorem eqComul_x : Coalgebra.comul (R := 𝕜) (eqX q) = eqX q ⊗ₜ[𝕜] eqX q := eqComul_xAux q

@[simp] theorem eqComul_xInv :
    Coalgebra.comul (R := 𝕜) (eqXInv q) = eqXInv q ⊗ₜ[𝕜] eqXInv q := eqComul_xInvAux q

@[simp] theorem eqComul_y :
    Coalgebra.comul (R := 𝕜) (eqY q) = (eqY q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqY q := eqComul_yAux q

@[simp] theorem eqComul_z :
    Coalgebra.comul (R := 𝕜) (eqZ q) = (eqZ q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqZ q := eqComul_zAux q

@[simp] theorem eqCounit_x : Coalgebra.counit (R := 𝕜) (eqX q) = 1 := eqCounit_xAux q

@[simp] theorem eqCounit_xInv : Coalgebra.counit (R := 𝕜) (eqXInv q) = 1 := eqCounit_xInvAux q

@[simp] theorem eqCounit_y : Coalgebra.counit (R := 𝕜) (eqY q) = 1 := eqCounit_yAux q

@[simp] theorem eqCounit_z : Coalgebra.counit (R := 𝕜) (eqZ q) = 1 := eqCounit_zAux q

@[simp] theorem eqAntipode_x : HopfAlgebra.antipode 𝕜 (eqX q) = eqXInv q := by
  simp [HopfAlgebra.antipode, eqAntipodeOp_xAux]

@[simp] theorem eqAntipode_xInv : HopfAlgebra.antipode 𝕜 (eqXInv q) = eqX q := by
  simp [HopfAlgebra.antipode, eqAntipodeOp_xInvAux]

@[simp] theorem eqAntipode_y : HopfAlgebra.antipode 𝕜 (eqY q) = 1 + eqX q - eqY q * eqX q := by
  simp [HopfAlgebra.antipode, eqAntipodeOp_yAux]

@[simp] theorem eqAntipode_z : HopfAlgebra.antipode 𝕜 (eqZ q) = 1 + eqX q - eqZ q * eqX q := by
  simp [HopfAlgebra.antipode, eqAntipodeOp_zAux]

@[simp] theorem eqComul_apply (x : Equitable 𝕜 q) : eqComul q x = Coalgebra.comul x := rfl

@[simp] theorem eqCounit_apply (x : Equitable 𝕜 q) : eqCounit q x = Coalgebra.counit x := rfl

@[simp] theorem eqAntipodeOp_apply (x : Equitable 𝕜 q) :
    eqAntipodeOp q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := rfl

/-- Uniqueness of the comultiplication algebra map on `Equitable 𝕜 q` from generator values. -/
theorem eq_comul_eq_of_generators
    (Δ' : Equitable 𝕜 q →ₐ[𝕜] Equitable 𝕜 q ⊗[𝕜] Equitable 𝕜 q)
    (hx : Δ' (eqX q) = eqX q ⊗ₜ[𝕜] eqX q)
    (hy : Δ' (eqY q) = (eqY q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqY q)
    (hz : Δ' (eqZ q) = (eqZ q - 1) ⊗ₜ[𝕜] eqXInv q + 1 ⊗ₜ[𝕜] eqZ q) :
    Δ' = Bialgebra.comulAlgHom 𝕜 (Equitable 𝕜 q) := by
  apply eq_hom_ext <;> simp [hx, hy, hz]

/-- Uniqueness of the counit algebra map on `Equitable 𝕜 q` from generator values. -/
theorem eq_counit_eq_of_generators (ε' : Equitable 𝕜 q →ₐ[𝕜] 𝕜)
    (hx : ε' (eqX q) = 1) (hy : ε' (eqY q) = 1) (hz : ε' (eqZ q) = 1) :
    ε' = Bialgebra.counitAlgHom 𝕜 (Equitable 𝕜 q) := by
  apply eq_hom_ext <;> simp [hx, hy, hz]

/-- Uniqueness of the antipode on `Equitable 𝕜 q` as a left convolution inverse of `id`. -/
theorem eq_antipode_eq_of_conv (S' : Equitable 𝕜 q →ₗ[𝕜] Equitable 𝕜 q)
    (hS : WithConv.toConv S' * WithConv.toConv LinearMap.id = 1) :
    S' = HopfAlgebra.antipode 𝕜 :=
  HopfAlgebra.eq_antipode_of_convMul_id_eq_one hS

/-- The Ito--Terwilliger--Weng isomorphism bundled as a `𝕜`-bialgebra (hence Hopf algebra)
equivalence `Equitable 𝕜 q ≃ₐc[𝕜] Chevalley 𝕜 q`. -/
noncomputable def equitableBialgEquivChevalley : Equitable 𝕜 q ≃ₐc[𝕜] Chevalley 𝕜 q :=
  let hqd : q - q⁻¹ ≠ 0 := Fact.out
  BialgEquiv.ofAlgEquiv (equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero hqd) hqd)
    (by apply eq_hom_ext <;> simp)
    (by
      apply AlgHom.ext
      intro x
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← eqComul_apply q, eqComul]
      rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
        AlgEquiv.comp_symm, Algebra.TensorProduct.map_id, AlgHom.id_apply])

@[simp] theorem equitableBialgEquivChevalley_apply (x : Equitable 𝕜 q) :
    equitableBialgEquivChevalley q x =
      equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero Fact.out) Fact.out x := (rfl)

@[simp] theorem equitableBialgEquivChevalley_toAlgEquiv :
    (equitableBialgEquivChevalley (𝕜 := 𝕜) q).toAlgEquiv =
      equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero Fact.out) Fact.out := (rfl)

@[simp] theorem equitableBialgEquivChevalley_symm_apply (y : Chevalley 𝕜 q) :
    (equitableBialgEquivChevalley (𝕜 := 𝕜) q).symm y =
      (equitableEquivChevalley (ne_zero_of_sub_inv_ne_zero Fact.out) Fact.out).symm y := (rfl)

/-- `equitableBialgEquivChevalley` intertwines the antipodes. -/
theorem equitableBialgEquivChevalley_antipode (x : Equitable 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (equitableBialgEquivChevalley q x) =
      equitableBialgEquivChevalley q (HopfAlgebra.antipode 𝕜 x) :=
  (BialgHomClass.map_antipode (equitableBialgEquivChevalley q) x).symm

/-- The square of the antipode on `Equitable 𝕜 q` is `S²(x) = X⁻¹ x X`. -/
theorem eqAntipode_antipode (x : Equitable 𝕜 q) :
    HopfAlgebra.antipode 𝕜 (HopfAlgebra.antipode 𝕜 x) = eqXInv q * x * eqX q := by
  apply (equitableBialgEquivChevalley (𝕜 := 𝕜) q).injective
  change equitableBialgEquivChevalley q (HopfAlgebra.antipode 𝕜 (HopfAlgebra.antipode 𝕜 x)) =
    equitableBialgEquivChevalley q (eqXInv q * x * eqX q)
  rw [← equitableBialgEquivChevalley_antipode, ← equitableBialgEquivChevalley_antipode,
    chevAntipode_antipode]
  simp only [map_mul, equitableBialgEquivChevalley_apply, equitableEquivChevalley_x,
    equitableEquivChevalley_xInv]

/-- The antipode on `Equitable 𝕜 q` is bijective. -/
theorem eqAntipode_bijective :
    Function.Bijective (HopfAlgebra.antipode 𝕜 : Equitable 𝕜 q →ₗ[𝕜] Equitable 𝕜 q) :=
  TauCeti.HopfAlgebra.antipode_bijective_of_antipode_antipode (g := (eqXUnit q)⁻¹) fun x ↦ by
    simpa using eqAntipode_antipode q x

end EquitableStructure

/-- The antipode on `Equitable 𝕜 q` as an algebra isomorphism onto `(Equitable 𝕜 q)ᵐᵒᵖ`. -/
noncomputable def eqAntipodeEquiv (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Equitable 𝕜 q ≃ₐ[𝕜] (Equitable 𝕜 q)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (eqAntipodeOp q)
    ((MulOpposite.opEquiv.bijective).comp (eqAntipode_bijective q))

/-- The canonical Hopf algebra embedding `Equitable 𝕜 q →ₐc[𝕜] UqGl2 𝕜 q`. -/
noncomputable def equitableToUqGl2 (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Equitable 𝕜 q →ₐc[𝕜] UqGl2 𝕜 q :=
  (chevalleyToUqGl2 q).comp (equitableBialgEquivChevalley q).toBialgHom

/-- The canonical Hopf algebra embedding `Equitable 𝕜 q →ₐc[𝕜] UqGl2Quot 𝕜 q`. -/
noncomputable def equitableToUqGl2Quot (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    Equitable 𝕜 q →ₐc[𝕜] UqGl2.UqGl2Quot 𝕜 q :=
  (UqGl2.quotMkBialgHom q).comp (equitableToUqGl2 q)

section EquitableEmbeddings

variable (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)]

@[simp] theorem eqAntipodeEquiv_toAlgHom :
    (eqAntipodeEquiv q).toAlgHom = eqAntipodeOp q := (rfl)

@[simp] theorem eqAntipodeEquiv_apply (x : Equitable 𝕜 q) :
    eqAntipodeEquiv q x = MulOpposite.op (HopfAlgebra.antipode 𝕜 x) := (rfl)

/-- The inverse antipode on `Equitable 𝕜 q` is `x ↦ X S(x) X⁻¹`. -/
theorem eqAntipodeEquiv_symm_apply (x : (Equitable 𝕜 q)ᵐᵒᵖ) :
    (eqAntipodeEquiv q).symm x = eqX q * HopfAlgebra.antipode 𝕜 x.unop * eqXInv q := by
  rw [AlgEquiv.symm_apply_eq, eqAntipodeEquiv_apply, ← MulOpposite.unop_inj,
    MulOpposite.unop_op]
  simp only [HopfAlgebra.antipode_mul_antidistrib, eqAntipode_antipode, eqAntipode_x,
    eqAntipode_xInv]
  rw [mul_assoc, mul_assoc, eqX_mul_eqXInv, mul_one, ← mul_assoc, eqX_mul_eqXInv, one_mul]

/-- Evaluation formula for `equitableToUqGl2`. -/
theorem equitableToUqGl2_apply (x : Equitable 𝕜 q) :
    equitableToUqGl2 q x = chevalleyToUqGl2 q (equitableBialgEquivChevalley q x) := (rfl)

@[simp] theorem equitableToUqGl2_x :
    equitableToUqGl2 q (eqX q) = UqGl2.k₁ q * UqGl2.k₂Inv q := by simp [equitableToUqGl2]

@[simp] theorem equitableToUqGl2_xInv :
    equitableToUqGl2 q (eqXInv q) = UqGl2.k₁Inv q * UqGl2.k₂ q := by simp [equitableToUqGl2]

@[simp] theorem equitableToUqGl2_y :
    equitableToUqGl2 q (eqY q) = UqGl2.k₁Inv q * UqGl2.k₂ q + (q - q⁻¹) • UqGl2.f q := by
  simp [equitableToUqGl2]

@[simp] theorem equitableToUqGl2_z :
    equitableToUqGl2 q (eqZ q) =
      UqGl2.k₁Inv q * UqGl2.k₂ q - (q * (q - q⁻¹)) • (UqGl2.k₁Inv q * UqGl2.k₂ q * UqGl2.e q) := by
  simp [equitableToUqGl2]

@[simp] theorem equitableToUqGl2Quot_apply (x : Equitable 𝕜 q) :
    equitableToUqGl2Quot q x = UqGl2.quotMk q (equitableToUqGl2 q x) := (rfl)

/-- Unconditional injectivity of `equitableToUqGl2Quot q` whenever `[Fact (q - q⁻¹ ≠ 0)]`. -/
theorem equitableToUqGl2Quot_injective :
    Function.Injective (equitableToUqGl2Quot (𝕜 := 𝕜) q) := by
  intro x y hxy
  apply (equitableBialgEquivChevalley (𝕜 := 𝕜) q).injective
  apply chevalleyToUqGl2Quot_injective q
  exact hxy

/-- Unconditional injectivity of `equitableToUqGl2 q` whenever `[Fact (q - q⁻¹ ≠ 0)]`. -/
theorem equitableToUqGl2_injective :
    Function.Injective (equitableToUqGl2 (𝕜 := 𝕜) q) :=
  fun _ _ h ↦ equitableToUqGl2Quot_injective q (by simp [h])

end EquitableEmbeddings

/-- Over `ℂ`, the Ito--Terwilliger--Weng isomorphism bundled as a bialgebra (hence Hopf algebra)
equivalence `Equitable ℂ q ≃ₐc[ℂ] TauCeti.UqSl2 q`. -/
noncomputable def equitableBialgEquivTauCeti (q : ℂ) [Fact (q ≠ 0)] [Fact (q - q⁻¹ ≠ 0)] :
    Equitable ℂ q ≃ₐc[ℂ] UqSl2 q :=
  (equitableBialgEquivChevalley (𝕜 := ℂ) q).trans (chevalleyBialgEquivTauCeti q)

@[simp] theorem equitableBialgEquivTauCeti_apply (q : ℂ) [Fact (q ≠ 0)] [Fact (q - q⁻¹ ≠ 0)]
    (x : Equitable ℂ q) :
    equitableBialgEquivTauCeti q x =
      equitableEquivTauCeti (ne_zero_of_sub_inv_ne_zero Fact.out) Fact.out x := (rfl)

@[simp] theorem equitableBialgEquivTauCeti_symm_apply (q : ℂ) [Fact (q ≠ 0)] [Fact (q - q⁻¹ ≠ 0)]
    (y : UqSl2 q) :
    (equitableBialgEquivTauCeti q).symm y =
      (equitableEquivTauCeti (ne_zero_of_sub_inv_ne_zero Fact.out) Fact.out).symm y := (rfl)

end EquitableHopf

/-! ### 4. Non-homogeneous Borel subalgebra as a right coideal subalgebra -/

section BorelCoideal

variable {𝕜 : Type*} [Field 𝕜]

private lemma comul_mem_map_rightCoideal {R A B : Type*} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring B] [Bialgebra R B] (f : A →ₐc[R] B) (S : Subalgebra R A)
    (T : Subalgebra R B) (hT : S.map (f : A →ₐ[R] B) = T)
    (hS : ∀ ⦃a : A⦄, a ∈ S →
      Coalgebra.comul (R := R) a ∈
        LinearMap.range (TensorProduct.map S.toSubmodule.subtype (LinearMap.id : A →ₗ[R] A)))
    {b : B} (hb : b ∈ T) :
    Coalgebra.comul (R := R) b ∈
      LinearMap.range (TensorProduct.map T.toSubmodule.subtype (LinearMap.id : B →ₗ[R] B)) := by
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp (hT ▸ hb)
  obtain ⟨w, hw⟩ := hS ha
  let g : S.toSubmodule →ₗ[R] T.toSubmodule :=
    ((f : A →ₗ[R] B).comp S.toSubmodule.subtype).codRestrict T.toSubmodule
      fun x ↦ hT ▸ Subalgebra.mem_map.mpr ⟨x.val, x.property, rfl⟩
  refine ⟨TensorProduct.map g (f : A →ₗ[R] B) w, ?_⟩
  have hg : T.toSubmodule.subtype.comp g = (f : A →ₗ[R] B).comp S.toSubmodule.subtype := by
    ext; rfl
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hg, LinearMap.id_comp,
    ← LinearMap.comp_id (f : A →ₗ[R] B), TensorProduct.map_comp, LinearMap.comp_apply, hw,
    LinearMap.comp_id]
  exact CoalgHomClass.map_comp_comul_apply f a

/-- The non-homogeneous Borel subalgebra `equitableBorel 𝕜 q = ⟨Y, Z⟩` is closed under right
comultiplication into `equitableBorel 𝕜 q ⊗ Equitable 𝕜 q`. -/
theorem comul_mem_equitableBorel_tensor (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)]
    {b : Equitable 𝕜 q} (hb : b ∈ equitableBorel 𝕜 q) :
    Coalgebra.comul (R := 𝕜) b ∈
      (Algebra.TensorProduct.map (equitableBorel 𝕜 q).val (AlgHom.id 𝕜 (Equitable 𝕜 q))).range := by
  let ι := Algebra.TensorProduct.map (equitableBorel 𝕜 q).val (AlgHom.id 𝕜 (Equitable 𝕜 q))
  have hle : equitableBorel 𝕜 q ≤ ι.range.comap (Bialgebra.comulAlgHom 𝕜 (Equitable 𝕜 q)) := by
    refine le_trans (le_of_eq (equitableBorel_def 𝕜 q)) (Algebra.adjoin_le ?_)
    rintro _ (rfl | rfl)
    · refine ⟨⟨eqY q - 1, sub_mem (eqY_mem_equitableBorel q) (one_mem _)⟩ ⊗ₜ[𝕜] eqXInv q +
        1 ⊗ₜ[𝕜] eqY q, by simp [ι]⟩
    · refine ⟨⟨eqZ q - 1, sub_mem (eqZ_mem_equitableBorel q) (one_mem _)⟩ ⊗ₜ[𝕜] eqXInv q +
        1 ⊗ₜ[𝕜] eqZ q, by simp [ι]⟩
  exact hle hb

/-- `TauCeti.Subcomodule`-style right coideal criterion for `equitableBorel 𝕜 q`. -/
theorem comul_mem_equitableBorel_rTensor (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)]
    {b : Equitable 𝕜 q} (hb : b ∈ equitableBorel 𝕜 q) :
    Coalgebra.comul (R := 𝕜) b ∈
      LinearMap.range (TensorProduct.map (Subalgebra.toSubmodule (equitableBorel 𝕜 q)).subtype
        (LinearMap.id : Equitable 𝕜 q →ₗ[𝕜] Equitable 𝕜 q)) :=
  let ⟨w, hw⟩ := comul_mem_equitableBorel_tensor q hb; ⟨w, hw⟩

/-- The non-homogeneous Borel subalgebra `equitableBorel 𝕜 q` as a `TauCeti.Subcomodule` of
`Equitable 𝕜 q`. -/
noncomputable def equitableBorelSubcomodule (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    TauCeti.Subcomodule 𝕜 (Equitable 𝕜 q) (Equitable 𝕜 q) where
  carrier := Subalgebra.toSubmodule (equitableBorel 𝕜 q)
  coact_mem' _ hb := comul_mem_equitableBorel_rTensor q hb

@[simp] theorem equitableBorelSubcomodule_toSubmodule (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)] :
    (equitableBorelSubcomodule q).toSubmodule = Subalgebra.toSubmodule (equitableBorel 𝕜 q) :=
  (rfl)

@[simp] theorem mem_equitableBorelSubcomodule (q : 𝕜) [Fact (q - q⁻¹ ≠ 0)]
    {b : Equitable 𝕜 q} : b ∈ equitableBorelSubcomodule q ↔ b ∈ equitableBorel 𝕜 q := Iff.rfl

/-- Image of the non-homogeneous Borel subalgebra in `Chevalley 𝕜 q`. -/
def chevalleyBorel (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : Subalgebra 𝕜 (Chevalley 𝕜 q) :=
  (equitableBorel 𝕜 q).map (equitableEquivChevalley hq hqd).toAlgHom

theorem chevalleyBorel_def (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyBorel q hq hqd =
      (equitableBorel 𝕜 q).map (equitableEquivChevalley hq hqd).toAlgHom := (rfl)

/-- Generator description of `chevalleyBorel q hq hqd`. -/
theorem chevalleyBorel_eq_adjoin (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    chevalleyBorel q hq hqd =
      Algebra.adjoin 𝕜
        {chevKInv q + (q - q⁻¹) • chevF q,
         chevKInv q - (q * (q - q⁻¹)) • (chevKInv q * chevE q)} := by
  rw [chevalleyBorel_def, equitableBorel_def, AlgHom.map_adjoin]; simp

/-- `TauCeti.Subcomodule`-style right coideal criterion for `chevalleyBorel q hq hqd`. -/
theorem comul_mem_chevalleyBorel_rTensor {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    {b : Chevalley 𝕜 q} (hb : b ∈ chevalleyBorel q hq hqd) :
    Coalgebra.comul (R := 𝕜) b ∈
      LinearMap.range (TensorProduct.map (Subalgebra.toSubmodule (chevalleyBorel q hq hqd)).subtype
        (LinearMap.id : Chevalley 𝕜 q →ₗ[𝕜] Chevalley 𝕜 q)) := by
  let _ : Fact (q - q⁻¹ ≠ 0) := ⟨hqd⟩
  let f : Equitable 𝕜 q →ₐc[𝕜] Chevalley 𝕜 q :=
    (equitableBialgEquivChevalley (𝕜 := 𝕜) q).toBialgHom
  have hT : (equitableBorel 𝕜 q).map (f : Equitable 𝕜 q →ₐ[𝕜] Chevalley 𝕜 q) =
      chevalleyBorel q hq hqd := by rw [chevalleyBorel_def]; rfl
  exact comul_mem_map_rightCoideal f (equitableBorel 𝕜 q) (chevalleyBorel q hq hqd) hT
    (fun _ h ↦ comul_mem_equitableBorel_rTensor q h) hb

/-- `chevalleyBorel q hq hqd` is a right coideal subalgebra of `Chevalley 𝕜 q`. -/
theorem comul_mem_chevalleyBorel_tensor {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0)
    {b : Chevalley 𝕜 q} (hb : b ∈ chevalleyBorel q hq hqd) :
    Coalgebra.comul (R := 𝕜) b ∈
      (Algebra.TensorProduct.map (chevalleyBorel q hq hqd).val
        (AlgHom.id 𝕜 (Chevalley 𝕜 q))).range :=
  let ⟨w, hw⟩ := comul_mem_chevalleyBorel_rTensor hq hqd hb; (AlgHom.mem_range _).mpr ⟨w, hw⟩

/-- `chevalleyBorel q hq hqd` as a `TauCeti.Subcomodule` of `Chevalley 𝕜 q`. -/
noncomputable def chevalleyBorelSubcomodule (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    TauCeti.Subcomodule 𝕜 (Chevalley 𝕜 q) (Chevalley 𝕜 q) where
  carrier := Subalgebra.toSubmodule (chevalleyBorel q hq hqd)
  coact_mem' _ hb := comul_mem_chevalleyBorel_rTensor hq hqd hb

@[simp] theorem chevalleyBorelSubcomodule_toSubmodule (q : 𝕜) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    (chevalleyBorelSubcomodule q hq hqd).toSubmodule =
      Subalgebra.toSubmodule (chevalleyBorel q hq hqd) := (rfl)

/-- Image of the non-homogeneous Borel subalgebra in `TauCeti.UqSl2 q` over `ℂ`. -/
noncomputable def tauCetiBorel (q : ℂ) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) : Subalgebra ℂ (UqSl2 q) :=
  (equitableBorel ℂ q).map (equitableEquivTauCeti hq hqd).toAlgHom

theorem tauCetiBorel_def (q : ℂ) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    tauCetiBorel q hq hqd =
      (equitableBorel ℂ q).map (equitableEquivTauCeti hq hqd).toAlgHom := (rfl)

/-- Generator description of `tauCetiBorel q hq hqd`. -/
theorem tauCetiBorel_eq_adjoin (q : ℂ) (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    tauCetiBorel q hq hqd =
      Algebra.adjoin ℂ
        {kInv q + (q - q⁻¹) • f q, kInv q - (q * (q - q⁻¹)) • (kInv q * e q)} := by
  rw [tauCetiBorel_def, equitableBorel_def, AlgHom.map_adjoin]
  simp only [Set.image_insert_eq, Set.image_singleton, AlgEquiv.coe_toAlgHom,
    equitableEquivTauCeti_y, equitableEquivTauCeti_z]

/-- `TauCeti.Subcomodule`-style right coideal criterion for `tauCetiBorel q Fact.out hqd`. -/
theorem comul_mem_tauCetiBorel_rTensor (q : ℂ) [Fact (q ≠ 0)] (hqd : q - q⁻¹ ≠ 0)
    {b : UqSl2 q} (hb : b ∈ tauCetiBorel q Fact.out hqd) :
    Coalgebra.comul (R := ℂ) b ∈
      LinearMap.range (TensorProduct.map
        (Subalgebra.toSubmodule (tauCetiBorel q Fact.out hqd)).subtype
        (LinearMap.id : UqSl2 q →ₗ[ℂ] UqSl2 q)) := by
  let _ : Fact (q - q⁻¹ ≠ 0) := ⟨hqd⟩
  let f : Equitable ℂ q →ₐc[ℂ] UqSl2 q := (equitableBialgEquivTauCeti q).toBialgHom
  have hT : (equitableBorel ℂ q).map (f : Equitable ℂ q →ₐ[ℂ] UqSl2 q) =
      tauCetiBorel q Fact.out hqd := by rw [tauCetiBorel_def]; rfl
  exact comul_mem_map_rightCoideal f (equitableBorel ℂ q) (tauCetiBorel q Fact.out hqd) hT
    (fun _ h ↦ comul_mem_equitableBorel_rTensor q h) hb

/-- `tauCetiBorel q Fact.out hqd` is a right coideal subalgebra of `TauCeti.UqSl2 q`. -/
theorem comul_mem_tauCetiBorel_tensor (q : ℂ) [Fact (q ≠ 0)] (hqd : q - q⁻¹ ≠ 0)
    {b : UqSl2 q} (hb : b ∈ tauCetiBorel q Fact.out hqd) :
    Coalgebra.comul (R := ℂ) b ∈
      (Algebra.TensorProduct.map (tauCetiBorel q Fact.out hqd).val
        (AlgHom.id ℂ (UqSl2 q))).range :=
  let ⟨w, hw⟩ := comul_mem_tauCetiBorel_rTensor q hqd hb; (AlgHom.mem_range _).mpr ⟨w, hw⟩

/-- `tauCetiBorel q Fact.out hqd` as a `TauCeti.Subcomodule` of `TauCeti.UqSl2 q`. -/
noncomputable def tauCetiBorelSubcomodule (q : ℂ) [Fact (q ≠ 0)] (hqd : q - q⁻¹ ≠ 0) :
    TauCeti.Subcomodule ℂ (UqSl2 q) (UqSl2 q) where
  carrier := Subalgebra.toSubmodule (tauCetiBorel q Fact.out hqd)
  coact_mem' _ hb := comul_mem_tauCetiBorel_rTensor q hqd hb

@[simp] theorem tauCetiBorelSubcomodule_toSubmodule (q : ℂ) [Fact (q ≠ 0)] (hqd : q - q⁻¹ ≠ 0) :
    (tauCetiBorelSubcomodule q hqd).toSubmodule =
      Subalgebra.toSubmodule (tauCetiBorel q Fact.out hqd) := (rfl)

end BorelCoideal

/-! ### 5. Concrete nontriviality and non-involutivity witnesses -/

section Witnesses

variable {𝕜 : Type*} [Field 𝕜]

/-- `UqSl2Quad 𝕜 q` is nontrivial whenever `q ≠ 0` and `q - q⁻¹ ≠ 0`. -/
theorem nontrivial_uqSl2Quad {q : 𝕜} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) :
    Nontrivial (UqSl2Quad 𝕜 q) :=
  ((equitableLadderRep hq hqd 0).comp (quadToEquitable q)).toRingHom.domain_nontrivial

/-- Concrete nonvanishing witness: `quadCasimir 2 ≠ 0` in `UqSl2Quad ℂ 2`. -/
theorem quadCasimir_two_ne_zero : quadCasimir (2 : ℂ) ≠ 0 := by
  intro h0
  have h := congrArg (quadToEquitable (2 : ℂ)) h0
  rw [quadToEquitable_quadCasimir, map_zero] at h
  exact eqCasimir_two_ne_zero h

/-- Concrete non-involutivity witness: `S²(E) ≠ E` in `Chevalley ℂ 2`. -/
theorem chevAntipode_antipode_two_e_ne :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (chevE (2 : ℂ))) ≠ chevE (2 : ℂ) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hd : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  intro h
  have h2 := congrArg (fun x ↦ UqGl2.evalFund h2 hd (chevalleyToUqGl2 (2 : ℂ) x) 0 1) h
  rw [chevAntipode_antipode] at h2
  simp only [map_mul, chevalleyToUqGl2_kInv, chevalleyToUqGl2_e, chevalleyToUqGl2_k,
    UqGl2.evalFund_k₁Inv, UqGl2.evalFund_k₂, UqGl2.evalFund_e, UqGl2.evalFund_k₁,
    UqGl2.evalFund_k₂Inv, Matrix.mul_apply, Fin.sum_univ_two] at h2
  norm_num at h2

/-- Concrete non-commutativity witness in `equitableBorel ℂ 2`: `Y * Z ≠ Z * Y`. -/
theorem equitableBorel_two_noncomm :
    (⟨eqY (2 : ℂ), eqY_mem_equitableBorel (2 : ℂ)⟩ : equitableBorel ℂ 2) *
        ⟨eqZ (2 : ℂ), eqZ_mem_equitableBorel (2 : ℂ)⟩ ≠
      ⟨eqZ (2 : ℂ), eqZ_mem_equitableBorel (2 : ℂ)⟩ *
        ⟨eqY (2 : ℂ), eqY_mem_equitableBorel (2 : ℂ)⟩ := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hd : (2 : ℂ) - (2 : ℂ)⁻¹ ≠ 0 := by norm_num
  intro h
  have h00 := congrArg (fun u : equitableBorel ℂ 2 ↦ equitableLadderRep h2 hd 1 u.val 0 0) h
  simp only [Subalgebra.coe_mul, map_mul, equitableLadderRep_y, equitableLadderRep_z,
    Matrix.mul_apply] at h00
  simp at h00; norm_num at h00
end Witnesses
end QuantumGroup
