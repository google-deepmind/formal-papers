/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumKahler.Kahler
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.BimoduleConnection
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumRiemannian.DualConnection
public import Mathlib.Algebra.Module.Projective

/-!
# Holomorphic Modules, Hermitian Modules, and Twisted Kähler Inner Products

Over a unital complex `*`-algebra `A` equipped with a `*`-differential calculus `C`, an integrable
almost complex structure `J`, and a Hodge star / Kähler structure, this module develops conjugate
right `A`-modules, left Hermitian module structures, isometric splittings into standard free
Hermitian modules, `A`-valued twisted bundle metrics on `Ω ⊗_A E`, faithful states and induced
`ℂ`-valued inner products, affine spaces of left connections, Dolbeault `(0, 2)`-curvature, and
holomorphic modules under standard Lean axioms.

## Main declarations

* `QuantumKahler.ConjugateModule`: the conjugate right `A`-module `Ē` of a left `A`-module `E`,
  with right action `(op a • ē).val = star a • e`.
* `QuantumKahler.HermitianStructure`, `QuantumKahler.HermitianModule`,
  `QuantumKahler.HermitianStructure.pairing`,
  `QuantumKahler.HermitianStructure.IsStrictlyPositiveDefinite`: right `A`-linear isomorphism
  `Ē ≃ₗ[Aᵐᵒᵖ] LeftBimoduleDual A E` whose sesquilinear pairing `h(e, k) = h(k̄)(e)` is conjugate
  symmetric and `starPositiveCone`-valued.
* `QuantumKahler.standardFreeHermitian`, `QuantumKahler.IsometricSplitting`: canonical Hermitian
  structure on the free left `A`-module `Fin m → A` and isometric splittings of projective
  Hermitian modules.
* `QuantumKahler.twistedMetric`,
  `QuantumKahler.IsometricSplitting.twistedMetric_mem_starPositiveCone`,
  `QuantumKahler.IsometricSplitting.eq_zero_of_twistedMetric_eq_zero`: canonical `A`-valued metric
  `g_E` on `Ω ⊗_A E` and preservation of positivity and strict positive-definiteness under
  isometric splittings.
* `QuantumKahler.FaithfulState`, `QuantumKahler.twistedInner`,
  `QuantumKahler.dimOneHodgeStar_twistedInner_conj_symm`: faithful normalized positive linear
  functionals `τ: A → ℂ`, automatic `*`-preservation `τ(a*) = conj(τ(a))`, and the induced
  conjugate-symmetric `ℂ`-valued inner product `⟨x, y⟩_E = τ(g_E(y, x))`.
* `QuantumKahler.addConnectionMap`, `QuantumKahler.subConnection`,
  `QuantumKahler.delBarCurvature`, `QuantumKahler.IsFlatDelBar`,
  `QuantumKahler.isFlatDelBar_of_dim_one`, `QuantumKahler.HolomorphicModule`: affine torsor
  operations on `LeftConnection`, genuine Dolbeault `(0, 2)`-curvature `∂̄_E²: E → Ω^{0,2} ⊗_A E`,
  left `A`-linearity of curvature from integrability, automatic flatness in complex dimension `1`,
  and finitely generated projective holomorphic left `A`-modules.

## Source correspondence

Corresponds to the companion `QuantumKahler/HolomorphicHermitian.tex` blueprint
(

  ); see also
R. Ó Buachalla, *Noncommutative Kähler structures on quantum homogeneous spaces*, Adv. Math. 322
(2017), 892–939, E. J. Beggs and S. Majid, *Quantum Riemannian Geometry*, Springer, 2020,
Chapters 3–7, and M. Khalkhali, *Basic Noncommutative Geometry*, 2nd ed., EMS, 2013.

## References

* Soumalya Joardar, Atibur Rahaman, *Twisted edge Laplacians on finite graphs from a Kähler
  structure*, arXiv:2407.11400 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace QuantumKahler

open MulOpposite TauCeti
open scoped BigOperators

universe u v w

/-! ### 1. Conjugate Right `A`-Module and Left Hermitian Structures -/

/-- The conjugate right `A`-module `Ē` associated with a left `A`-module `E` over a `*`-ring `A`,
carrying the right action `ē · a = (a* • e)̄`. -/
structure ConjugateModule (A : Type u) (E : Type w) where
  /-- Underlying element of `E`. -/
  val : E

namespace ConjugateModule

@[ext] theorem ext {A : Type u} {E : Type w} {x y : ConjugateModule A E} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

section AddCommGroup

variable {A : Type u} {E : Type w} [AddCommGroup E]

instance instZero : Zero (ConjugateModule A E) := ⟨⟨0⟩⟩

instance instAdd : Add (ConjugateModule A E) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance instNeg : Neg (ConjugateModule A E) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instSub : Sub (ConjugateModule A E) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance instSMulNat : SMul ℕ (ConjugateModule A E) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance instSMulInt : SMul ℤ (ConjugateModule A E) := ⟨fun z x ↦ ⟨z • x.val⟩⟩

@[simp] theorem val_zero : (0 : ConjugateModule A E).val = 0 := by rfl

@[simp] theorem val_add (x y : ConjugateModule A E) : (x + y).val = x.val + y.val := by rfl

@[simp] theorem val_neg (x : ConjugateModule A E) : (-x).val = -x.val := by rfl

@[simp] theorem val_sub (x y : ConjugateModule A E) : (x - y).val = x.val - y.val := by rfl

@[simp] theorem val_nsmul (n : ℕ) (x : ConjugateModule A E) : (n • x).val = n • x.val := by rfl

@[simp] theorem val_zsmul (z : ℤ) (x : ConjugateModule A E) : (z • x).val = z • x.val := by rfl

instance instAddCommGroup : AddCommGroup (ConjugateModule A E) where
  add_assoc x y z := ConjugateModule.ext (add_assoc x.val y.val z.val)
  zero_add x := ConjugateModule.ext (zero_add x.val)
  add_zero x := ConjugateModule.ext (add_zero x.val)
  nsmul n x := n • x
  nsmul_zero x := ConjugateModule.ext (zero_smul ℕ x.val)
  nsmul_succ n x := ConjugateModule.ext (succ_nsmul x.val n)
  zsmul z x := z • x
  zsmul_zero' x := ConjugateModule.ext (zero_smul ℤ x.val)
  zsmul_succ' n x := ConjugateModule.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ConjugateModule.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ConjugateModule.ext (neg_add_cancel x.val)
  add_comm x y := ConjugateModule.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ConjugateModule.ext (sub_eq_add_neg x.val y.val)

end AddCommGroup

section Ring

variable {A : Type u} {E : Type w} [Ring A] [StarRing A] [AddCommGroup E] [Module A E]

instance instSMulRight : SMul Aᵐᵒᵖ (ConjugateModule A E) :=
  ⟨fun a x ↦ ⟨star a.unop • x.val⟩⟩

/-- Right `A`-action on `ConjugateModule A E` acts on `.val` by `star a.unop`. -/
@[simp] theorem val_smul_op (a : Aᵐᵒᵖ) (x : ConjugateModule A E) :
    (a • x).val = star a.unop • x.val := by
  rfl

instance instModuleRight : Module Aᵐᵒᵖ (ConjugateModule A E) where
  one_smul x := ConjugateModule.ext (by simp)
  mul_smul a b x := ConjugateModule.ext (by simp [unop_mul, star_mul, mul_smul])
  smul_zero a := ConjugateModule.ext (by simp)
  smul_add a x y := ConjugateModule.ext (by simp [smul_add])
  add_smul a b x := ConjugateModule.ext (by simp [unop_add, star_add, add_smul])
  zero_smul x := ConjugateModule.ext (by simp)

end Ring

end ConjugateModule

/-- A left Hermitian structure on a left `A`-module `E`: a right `A`-linear isomorphism
`h_E : ConjugateModule A E ≃ₗ[Aᵐᵒᵖ] LeftBimoduleDual A E` whose induced pairing
`h(ξ, η) = h_E(η̄)(ξ)` satisfies `h(ξ, η) = star (h(η, ξ))` and `h(ξ, ξ) ∈ starPositiveCone A`. -/
structure HermitianStructure (A : Type u) (E : Type w)
    [Ring A] [StarRing A] [AddCommGroup E] [Module A E] where
  /-- Underlying right `A`-linear isomorphism `Ē ≃ₗ[Aᵐᵒᵖ] ∨E`. -/
  toLinearEquiv : ConjugateModule A E ≃ₗ[Aᵐᵒᵖ] LeftBimoduleDual A E
  /-- Conjugate symmetry `h(ξ, η) = star (h(η, ξ))`. -/
  pairing_symm (ξ η : E) : toLinearEquiv ⟨η⟩ ξ = star (toLinearEquiv ⟨ξ⟩ η)
  /-- Positivity `h(ξ, ξ) ∈ starPositiveCone A`. -/
  pairing_pos (ξ : E) : toLinearEquiv ⟨ξ⟩ ξ ∈ starPositiveCone A

/-- A finitely generated projective left Hermitian module over `A`. -/
structure HermitianModule (A : Type u) (E : Type w)
    [Ring A] [StarRing A] [AddCommGroup E] [Module A E]
    extends HermitianStructure A E where
  /-- Finiteness of `E` as a left `A`-module. -/
  finite : Module.Finite A E
  /-- Projectivity of `E` as a left `A`-module. -/
  projective : Module.Projective A E

namespace HermitianStructure

variable {A : Type u} {E : Type w} [Ring A] [StarRing A] [AddCommGroup E] [Module A E]

/-- Associated `A`-valued sesquilinear pairing `h(ξ, η) = h_E(η̄)(ξ)`, `A`-linear in `ξ` and
conjugate `A`-linear in `η`. -/
def pairing (H : HermitianStructure A E) (ξ η : E) : A :=
  H.toLinearEquiv ⟨η⟩ ξ

/-- Unfolding formula for `H.pairing`. -/
theorem pairing_def (H : HermitianStructure A E) (ξ η : E) :
    H.pairing ξ η = H.toLinearEquiv ⟨η⟩ ξ := by
  rfl

/-- Strict positive-definiteness of `H`: `H.pairing ξ ξ = 0 → ξ = 0`. -/
@[expose] def IsStrictlyPositiveDefinite (H : HermitianStructure A E) : Prop :=
  ∀ ξ : E, H.pairing ξ ξ = 0 → ξ = 0

/-- Conjugate symmetry `H.pairing ξ η = star (H.pairing η ξ)`. -/
theorem pairing_conj_symm (H : HermitianStructure A E) (ξ η : E) :
    H.pairing ξ η = star (H.pairing η ξ) :=
  H.pairing_symm ξ η

/-- Self-pairings lie in `starPositiveCone A`. -/
theorem pairing_self_mem_starPositiveCone (H : HermitianStructure A E) (ξ : E) :
    H.pairing ξ ξ ∈ starPositiveCone A :=
  H.pairing_pos ξ

/-- Additivity of `H.pairing` in the first argument. -/
theorem pairing_add_left (H : HermitianStructure A E) (ξ₁ ξ₂ η : E) :
    H.pairing (ξ₁ + ξ₂) η = H.pairing ξ₁ η + H.pairing ξ₂ η :=
  map_add (H.toLinearEquiv ⟨η⟩) ξ₁ ξ₂

/-- Additivity of `H.pairing` in the second argument. -/
theorem pairing_add_right (H : HermitianStructure A E) (ξ η₁ η₂ : E) :
    H.pairing ξ (η₁ + η₂) = H.pairing ξ η₁ + H.pairing ξ η₂ := by
  have hmk : (⟨η₁ + η₂⟩ : ConjugateModule A E) = ⟨η₁⟩ + ⟨η₂⟩ := rfl
  rw [pairing_def, hmk, map_add, LeftBimoduleDual.add_apply]
  rfl

@[simp] theorem pairing_zero_left (H : HermitianStructure A E) (η : E) : H.pairing 0 η = 0 :=
  map_zero (H.toLinearEquiv ⟨η⟩)

@[simp] theorem pairing_zero_right (H : HermitianStructure A E) (ξ : E) : H.pairing ξ 0 = 0 := by
  have hmk : (⟨0⟩ : ConjugateModule A E) = 0 := rfl
  rw [pairing_def, hmk, map_zero, LeftBimoduleDual.zero_apply]

/-- Left `A`-linearity `H.pairing (a • ξ) η = a * H.pairing ξ η`. -/
theorem pairing_smul_left (H : HermitianStructure A E) (a : A) (ξ η : E) :
    H.pairing (a • ξ) η = a * H.pairing ξ η :=
  (H.toLinearEquiv ⟨η⟩).map_smul_left a ξ

/-- Conjugate right `A`-linearity `H.pairing ξ (a • η) = H.pairing ξ η * star a`. -/
theorem pairing_smul_right (H : HermitianStructure A E) (a : A) (ξ η : E) :
    H.pairing ξ (a • η) = H.pairing ξ η * star a := by
  have hmk : (⟨a • η⟩ : ConjugateModule A E) = op (star a) • ⟨η⟩ := by
    ext
    simp
  rw [pairing_def, hmk, H.toLinearEquiv.map_smul, LeftBimoduleDual.smul_right_apply]
  rfl

end HermitianStructure

/-! ### 2. Standard Free Hermitian Module and Isometric Splittings -/

/-- Canonical left Hermitian structure on the rank-`m` free left `A`-module `Fin m → A`, with
pairing `h(u, v) = ∑_{j : Fin m} u_j (v_j)*`. -/
def standardFreeHermitian (A : Type u) [Ring A] [StarRing A] (m : ℕ) :
    HermitianStructure A (Fin m → A) where
  toLinearEquiv :=
    { toFun := fun v ↦
        LeftBimoduleDual.of
          { toFun := fun u ↦ ∑ j : Fin m, u j * star (v.val j)
            map_add' := fun u₁ u₂ ↦ by
              simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun a u ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
      map_add' := fun v₁ v₂ ↦ by
        ext u
        simp [LeftBimoduleDual.of_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        ext u
        rw [RingHom.id_apply]
        conv_rhs => rw [← op_unop a, LeftBimoduleDual.smul_right_apply]
        simp only [LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
          ConjugateModule.val_smul_op, Pi.smul_apply, smul_eq_mul, star_mul, star_star,
          Finset.sum_mul, mul_assoc]
      invFun := fun Φ ↦ ⟨fun j ↦ star (Φ (Pi.single j 1))⟩
      left_inv := fun v ↦ ConjugateModule.ext <| funext fun j ↦ by
        simp only [LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
        have hterm : ∀ k : Fin m,
            (if k = j then (1 : A) else 0) * star (v.val k) =
              if k = j then star (v.val j) else 0 := fun k ↦ by
          by_cases hkj : k = j
          · subst hkj; simp
          · simp [hkj]
        simp_rw [hterm]
        simp
      right_inv := fun Φ ↦ by
        ext u
        simp only [LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk, star_star]
        have hu : u = ∑ j : Fin m, u j • (Pi.single j (1 : A) : Fin m → A) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hu]
        have hsum : Φ (∑ j : Fin m, u j • (Pi.single j (1 : A) : Fin m → A)) =
            ∑ j : Fin m, u j * Φ (Pi.single j 1) := by
          rw [← LeftBimoduleDual.coe_toLinearMap, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Φ.map_smul_left (u j) _
        exact hsum.symm }
  pairing_symm u v := by
    simp only [LinearEquiv.coe_mk, LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
      star_sum, star_mul, star_star]
  pairing_pos u := by
    simp only [LinearEquiv.coe_mk, LeftBimoduleDual.of_apply, LinearMap.coe_mk, AddHom.coe_mk]
    refine sum_mem fun j _ ↦ ?_
    have hsq : u j * star (u j) = star (star (u j)) * star (u j) := by rw [star_star]
    rw [hsq]
    exact star_mul_self_mem_starPositiveCone (star (u j))

/-- Pairing formula for `standardFreeHermitian A m`. -/
@[simp] theorem standardFreeHermitian_pairing {A : Type u} [Ring A] [StarRing A] {m : ℕ}
    (u v : Fin m → A) :
    (standardFreeHermitian A m).pairing u v = ∑ j : Fin m, u j * star (v j) := by
  rw [HermitianStructure.pairing_def]
  change (LeftBimoduleDual.of _ : LeftBimoduleDual A (Fin m → A)) u = ∑ j : Fin m, u j * star (v j)
  rw [LeftBimoduleDual.of_apply]
  rfl

/-- An isometric left `A`-linear splitting of `(E, H)` as a direct summand of the rank-`m`
standard free Hermitian module `(Fin m → A, standardFreeHermitian A m)`. -/
structure IsometricSplitting {A : Type u} {E : Type w} [Ring A] [StarRing A]
    [AddCommGroup E] [Module A E] (H : HermitianStructure A E) (m : ℕ) where
  /-- Isometric left `A`-linear embedding `E →ₗ[A] (Fin m → A)`. -/
  toFun : E →ₗ[A] (Fin m → A)
  /-- Left `A`-linear retraction `(Fin m → A) →ₗ[A] E`. -/
  retract : (Fin m → A) →ₗ[A] E
  /-- Splitting identity `retract ∘ toFun = id`. -/
  retract_comp : retract.comp toFun = LinearMap.id
  /-- Isometric preservation of the `A`-valued Hermitian pairing. -/
  isometry (ξ η : E) : (standardFreeHermitian A m).pairing (toFun ξ) (toFun η) = H.pairing ξ η

/-! ### 3. Twisted Bundle Metric `g_E` on `Ω ⊗_A E` and Faithful States -/

section TwistedMetric

variable {A : Type u} {Ω : Type v} {E : Type w}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring Ω] [Algebra ℂ Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower ℂ A Ω] [IsScalarTower ℂ Aᵐᵒᵖ Ω]
  [SMulCommClass A ℂ Ω] [SMulCommClass Aᵐᵒᵖ ℂ Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module ℂ E] [Module A E] [IsScalarTower ℂ A E]
  {C : StarDifferentialCalculus A Ω} {N : ℕ}

private noncomputable def twistedMetricLeft (S : HodgeStarStructure C N)
    (H : HermitianStructure A E) (ω₂ : Ω) (e₂ : E) :
    BalancedTensorProduct ℂ A Ω E →ₗ[ℂ] A :=
  BalancedTensorProduct.lift
    { toFun := fun ω₁ ↦
        { toFun := fun e₁ ↦ S.kahlerMetric (op (H.pairing e₁ e₂) • ω₁) ω₂
          map_add' := fun e₁ e₁' ↦ by
            rw [H.pairing_add_left, op_add, add_smul, S.kahlerMetric_add_left]
          map_smul' := fun c e₁ ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul A c e₁, H.pairing_smul_left,
              ← Algebra.smul_def, op_smul, smul_assoc, S.kahlerMetric_smul_left] }
      map_add' := fun ω₁ ω₁' ↦ LinearMap.ext fun e₁ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [smul_add, S.kahlerMetric_add_left, LinearMap.add_apply]
        rfl
      map_smul' := fun c ω₁ ↦ LinearMap.ext fun e₁ ↦ by
        rw [RingHom.id_apply]
        change S.kahlerMetric (op (H.pairing e₁ e₂) • (c • ω₁)) ω₂ =
          c • S.kahlerMetric (op (H.pairing e₁ e₂) • ω₁) ω₂
        rw [smul_comm (op (H.pairing e₁ e₂)) c ω₁, S.kahlerMetric_smul_left] }
    fun a ω₁ e₁ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [H.pairing_smul_left, op_mul, mul_smul]

private noncomputable def twistedMetricStarRight (S : HodgeStarStructure C N)
    (H : HermitianStructure A E) (x : BalancedTensorProduct ℂ A Ω E) :
    BalancedTensorProduct ℂ A Ω E →ₗ[ℂ] A :=
  BalancedTensorProduct.lift
    { toFun := fun ω₂ ↦
        { toFun := fun e₂ ↦ star (twistedMetricLeft S H ω₂ e₂ x)
          map_add' := fun e₂ e₂' ↦ by
            have hadd : twistedMetricLeft S H ω₂ (e₂ + e₂') x =
                twistedMetricLeft S H ω₂ e₂ x + twistedMetricLeft S H ω₂ e₂' x := by
              induction x using BalancedTensorProduct.induction_on with
              | ht ω₁ e₁ =>
                simp only [twistedMetricLeft, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
                  AddHom.coe_mk, H.pairing_add_right, op_add, add_smul, S.kahlerMetric_add_left]
              | ha u v ihu ihv =>
                rw [map_add, map_add, map_add, ihu, ihv]
                abel
            rw [hadd, star_add]
          map_smul' := fun c e₂ ↦ by
            rw [RingHom.id_apply]
            have hsmul : twistedMetricLeft S H ω₂ (c • e₂) x =
                star c • twistedMetricLeft S H ω₂ e₂ x := by
              induction x using BalancedTensorProduct.induction_on with
              | ht ω₁ e₁ =>
                simp only [twistedMetricLeft, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
                  AddHom.coe_mk]
                rw [← algebraMap_smul A c e₂, H.pairing_smul_right, Algebra.algebraMap_eq_smul_one,
                  star_smul, star_one, mul_smul_one, op_smul, smul_assoc, S.kahlerMetric_smul_left]
              | ha u v ihu ihv =>
                rw [map_add, map_add, ihu, ihv, smul_add]
            rw [hsmul, star_smul, star_star] }
      map_add' := fun ω₂ ω₂' ↦ LinearMap.ext fun e₂ ↦ by
        have hadd : twistedMetricLeft S H (ω₂ + ω₂') e₂ x =
            twistedMetricLeft S H ω₂ e₂ x + twistedMetricLeft S H ω₂' e₂ x := by
          induction x using BalancedTensorProduct.induction_on with
          | ht ω₁ e₁ =>
            simp only [twistedMetricLeft, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, S.kahlerMetric_add_right]
          | ha u v ihu ihv =>
            rw [map_add, map_add, map_add, ihu, ihv]
            abel
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hadd, star_add]
        rfl
      map_smul' := fun c ω₂ ↦ LinearMap.ext fun e₂ ↦ by
        rw [RingHom.id_apply]
        have hsmul : twistedMetricLeft S H (c • ω₂) e₂ x =
            star c • twistedMetricLeft S H ω₂ e₂ x := by
          induction x using BalancedTensorProduct.induction_on with
          | ht ω₁ e₁ =>
            simp only [twistedMetricLeft, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, S.kahlerMetric_smul_right]
          | ha u v ihu ihv =>
            rw [map_add, map_add, ihu, ihv, smul_add]
        change star (twistedMetricLeft S H (c • ω₂) e₂ x) =
          c • star (twistedMetricLeft S H ω₂ e₂ x)
        rw [hsmul, star_smul, star_star] }
    fun b ω₂ e₂ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      induction x using BalancedTensorProduct.induction_on with
      | ht ω₁ e₁ =>
        simp only [twistedMetricLeft, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [S.kahlerMetric_smul_op_right, ← mul_smul, ← op_mul, ← H.pairing_smul_right]
      | ha u v ihu ihv =>
        rw [map_add, map_add, ihu, ihv]

/-- Canonical `A`-valued Hermitian metric `g_E` on `Ω ⊗_A E`, determined on pure tensors by
`g_E(ω₁ ⊗ e₁, ω₂ ⊗ e₂) = g_κ(ω₁ · h(e₁, e₂), ω₂)`. -/
noncomputable def twistedMetric (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (x y : BalancedTensorProduct ℂ A Ω E) : A :=
  star (twistedMetricStarRight S H x y)

/-- Evaluation of `twistedMetric` on pure balanced tensors. -/
@[simp] theorem twistedMetric_tmul (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (ω₁ ω₂ : Ω) (e₁ e₂ : E) :
    twistedMetric S H (BalancedTensorProduct.tmul ℂ A ω₁ e₁)
      (BalancedTensorProduct.tmul ℂ A ω₂ e₂) =
      S.kahlerMetric (op (H.pairing e₁ e₂) • ω₁) ω₂ := by
  rw [twistedMetric, twistedMetricStarRight, BalancedTensorProduct.lift_tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [star_star, twistedMetricLeft, BalancedTensorProduct.lift_tmul]
  rfl

/-- Additivity of `twistedMetric` in the first argument. -/
theorem twistedMetric_add_left (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (x₁ x₂ y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H (x₁ + x₂) y = twistedMetric S H x₁ y + twistedMetric S H x₂ y := by
  induction y using BalancedTensorProduct.induction_on with
  | ht ω₂ e₂ =>
    simp only [twistedMetric, twistedMetricStarRight, BalancedTensorProduct.lift_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, star_star, map_add]
  | ha u v ihu ihv =>
    simp only [twistedMetric, map_add, star_add] at ihu ihv ⊢
    rw [ihu, ihv]
    abel

/-- Additivity of `twistedMetric` in the second argument. -/
theorem twistedMetric_add_right (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (x y₁ y₂ : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H x (y₁ + y₂) = twistedMetric S H x y₁ + twistedMetric S H x y₂ := by
  rw [twistedMetric, map_add, star_add, ← twistedMetric, ← twistedMetric]

@[simp] theorem twistedMetric_zero_left (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H 0 y = 0 := by
  have h := twistedMetric_add_left S H 0 0 y
  rw [zero_add] at h
  have hsub := sub_eq_zero.mpr h.symm
  rwa [add_sub_cancel_left] at hsub

@[simp] theorem twistedMetric_zero_right (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (x : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H x 0 = 0 := by
  rw [twistedMetric, map_zero, star_zero]

/-- `ℂ`-linearity of `twistedMetric` in the first argument. -/
theorem twistedMetric_smul_left (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (c : ℂ) (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H (c • x) y = c • twistedMetric S H x y := by
  induction y using BalancedTensorProduct.induction_on with
  | ht ω₂ e₂ =>
    simp only [twistedMetric, twistedMetricStarRight, BalancedTensorProduct.lift_tmul,
      LinearMap.coe_mk, AddHom.coe_mk, star_star, map_smul]
  | ha u v ihu ihv =>
    rw [twistedMetric_add_right, twistedMetric_add_right, ihu, ihv, smul_add]

/-- Conjugate `ℂ`-linearity of `twistedMetric` in the second argument. -/
theorem twistedMetric_smul_right (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (c : ℂ) (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H x (c • y) = star c • twistedMetric S H x y := by
  rw [twistedMetric, map_smul, star_smul, ← twistedMetric]

private noncomputable def splittingCoordProj {H : HermitianStructure A E} {m : ℕ}
    (sp : IsometricSplitting H m) (j : Fin m) :
    BalancedTensorProduct ℂ A Ω E →ₗ[ℂ] Ω :=
  BalancedTensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun e ↦ op (sp.toFun e j) • ω
          map_add' := fun e₁ e₂ ↦ by
            rw [map_add, Pi.add_apply, op_add, add_smul]
          map_smul' := fun c e ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul A c e, sp.toFun.map_smul, Pi.smul_apply,
              smul_eq_mul, ← Algebra.smul_def, op_smul, smul_assoc] }
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun e ↦ smul_add _ _ _
      map_smul' := fun c ω ↦ LinearMap.ext fun e ↦ by
        rw [RingHom.id_apply]
        exact smul_comm (op (sp.toFun e j)) c ω }
    fun a ω e ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [sp.toFun.map_smul, Pi.smul_apply, smul_eq_mul, op_mul, mul_smul]

private lemma twistedMetric_eq_sum_splittingCoordProj {H : HermitianStructure A E} {m : ℕ}
    (sp : IsometricSplitting H m) (S : HodgeStarStructure C N)
    (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H x y =
      ∑ j : Fin m, S.kahlerMetric (splittingCoordProj sp j x) (splittingCoordProj sp j y) := by
  induction x using BalancedTensorProduct.induction_on with
  | ht ω₁ e₁ =>
    induction y using BalancedTensorProduct.induction_on with
    | ht ω₂ e₂ =>
      rw [twistedMetric_tmul, ← sp.isometry e₁ e₂, standardFreeHermitian_pairing]
      have hsum_op : ∀ (s : Finset (Fin m)) (f : Fin m → A),
          S.kahlerMetric (op (∑ j ∈ s, f j) • ω₁) ω₂ =
            ∑ j ∈ s, S.kahlerMetric (op (f j) • ω₁) ω₂ := fun s f ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, op_add, add_smul,
            S.kahlerMetric_add_left, ih]
      rw [hsum_op]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [splittingCoordProj, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [S.kahlerMetric_smul_op_right, ← mul_smul, ← op_mul]
    | ha u v ihu ihv =>
      simp only [twistedMetric_add_right, map_add, S.kahlerMetric_add_right,
        Finset.sum_add_distrib, ihu, ihv]
  | ha u v ihu ihv =>
    simp only [twistedMetric_add_left, map_add, S.kahlerMetric_add_left,
      Finset.sum_add_distrib, ihu, ihv]

omit [StarModule ℂ A] [Module A Ω] [IsScalarTower ℂ A Ω]
  [SMulCommClass A ℂ Ω] [SMulCommClass A Aᵐᵒᵖ Ω] in
private lemma sum_tmul_splittingCoordProj {H : HermitianStructure A E} {m : ℕ}
    (sp : IsometricSplitting H m) (x : BalancedTensorProduct ℂ A Ω E) :
    (∑ j : Fin m,
      BalancedTensorProduct.tmul ℂ A (splittingCoordProj sp j x)
        (sp.retract (Pi.single j 1))) = x := by
  induction x using BalancedTensorProduct.induction_on with
  | ht ω e =>
    have hcoord : ∀ j : Fin m,
        splittingCoordProj sp j (BalancedTensorProduct.tmul ℂ A ω e) = op (sp.toFun e j) • ω :=
      fun j ↦ by
        rw [splittingCoordProj, BalancedTensorProduct.lift_tmul]
        rfl
    simp_rw [hcoord, BalancedTensorProduct.balance, ← sp.retract.map_smul,
      ← BalancedTensorProduct.mk_apply]
    rw [← map_sum, ← map_sum sp.retract]
    have hvec : (∑ j : Fin m, sp.toFun e j • (Pi.single j (1 : A) : Fin m → A)) = sp.toFun e := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hret : sp.retract (sp.toFun e) = e := LinearMap.congr_fun sp.retract_comp e
    rw [hvec, hret]
  | ha u v ihu ihv =>
    simp only [map_add, BalancedTensorProduct.add_tmul, Finset.sum_add_distrib, ihu, ihv]

/-- Positivity of `twistedMetric`: if `S.kahlerMetric ω ω ∈ starPositiveCone A` for all `ω` and
`H` admits an isometric splitting into a standard free Hermitian module, then
`twistedMetric S H x x ∈ starPositiveCone A` for every `x ∈ Ω ⊗_A E`. -/
theorem IsometricSplitting.twistedMetric_mem_starPositiveCone {H : HermitianStructure A E} {m : ℕ}
    (sp : IsometricSplitting H m) (S : HodgeStarStructure C N)
    (hS : ∀ ω : Ω, S.kahlerMetric ω ω ∈ starPositiveCone A)
    (x : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric S H x x ∈ starPositiveCone A := by
  rw [twistedMetric_eq_sum_splittingCoordProj sp S x x]
  exact sum_mem fun j _ ↦ hS (splittingCoordProj sp j x)

/-- Strict positive-definiteness of `twistedMetric`: if `S` is positive definite, `starPositiveCone`
is pointed, and `H` admits an isometric splitting, then `twistedMetric S H x x = 0` implies
`x = 0`. -/
theorem IsometricSplitting.eq_zero_of_twistedMetric_eq_zero {H : HermitianStructure A E} {m : ℕ}
    (sp : IsometricSplitting H m) (S : HodgeStarStructure C N)
    (hS : S.IsPositiveDefinite)
    (hcone : ∀ a : A, a ∈ starPositiveCone A → -a ∈ starPositiveCone A → a = 0)
    {x : BalancedTensorProduct ℂ A Ω E}
    (hx : twistedMetric S H x x = 0) :
    x = 0 := by
  rw [twistedMetric_eq_sum_splittingCoordProj sp S x x] at hx
  have hj0 : ∀ j : Fin m, splittingCoordProj sp j x = 0 := fun j ↦ by
    set p : Fin m → A := fun i ↦ S.kahlerMetric (splittingCoordProj sp i x)
      (splittingCoordProj sp i x)
    have hp_mem : p j ∈ starPositiveCone A := hS.1 _
    have hsum_erase : p j + ∑ i ∈ Finset.univ.erase j, p i = 0 := by
      rwa [Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)]
    have hneg : -p j = ∑ i ∈ Finset.univ.erase j, p i :=
      neg_eq_iff_add_eq_zero.mpr (add_comm (p j) _ ▸ hsum_erase)
    have hneg_mem : -p j ∈ starPositiveCone A := by
      rw [hneg]
      exact sum_mem fun i _ ↦ hS.1 _
    exact hS.2 _ (hcone (p j) hp_mem hneg_mem)
  rw [← sum_tmul_splittingCoordProj sp x]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hj0 j, BalancedTensorProduct.zero_tmul]

end TwistedMetric

/-! ### 4. Faithful States and Twisted `ℂ`-Valued Inner Products -/

/-- A faithful normalized state on a unital complex `*`-algebra `A`: a `ℂ`-linear functional
`τ : A →ₗ[ℂ] ℂ` sending `1` to `1`, taking real nonnegative values on `starPositiveCone A`, and
vanishing on `starPositiveCone A` only at `0`. -/
structure FaithfulState (A : Type u) [Ring A] [StarRing A] [Algebra ℂ A] where
  /-- Underlying `ℂ`-linear functional `A →ₗ[ℂ] ℂ`. -/
  toLinearMap : A →ₗ[ℂ] ℂ
  /-- Normalization `τ(1) = 1`. -/
  map_one' : toLinearMap 1 = 1
  /-- Positivity on `starPositiveCone A`. -/
  map_pos' : ∀ {p : A}, p ∈ starPositiveCone A →
    0 ≤ (toLinearMap p).re ∧ (toLinearMap p).im = 0
  /-- Faithfulness on `starPositiveCone A`. -/
  faithful' : ∀ {p : A}, p ∈ starPositiveCone A → toLinearMap p = 0 → p = 0

namespace FaithfulState

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A]

instance instFunLike : FunLike (FaithfulState A) A ℂ where
  coe τ := τ.toLinearMap
  coe_injective τ₁ τ₂ h := by
    cases τ₁; cases τ₂; congr
    exact LinearMap.ext fun a ↦ congrFun h a

instance instLinearMapClass : LinearMapClass (FaithfulState A) ℂ A ℂ where
  map_add τ := τ.toLinearMap.map_add
  map_smulₛₗ τ := τ.toLinearMap.map_smul

@[simp] theorem map_one (τ : FaithfulState A) : τ 1 = 1 :=
  τ.map_one'

/-- By polarization on `(1 + a)* (1 + a)` and `(1 + i • a)* (1 + i • a)`, every state `τ`
automatically satisfies `τ (star a) = star (τ a)` for all `a : A`. -/
theorem map_star [StarModule ℂ A] (τ : FaithfulState A) (a : A) :
    τ (star a) = star (τ a) := by
  have him_zero : ∀ p ∈ starPositiveCone A, (τ p).im = 0 := fun _ hp ↦ (τ.map_pos' hp).2
  have h1 : (1 : A) ∈ starPositiveCone A := by
    simpa using star_mul_self_mem_starPositiveCone (1 : A)
  have haa : star a * a ∈ starPositiveCone A := star_mul_self_mem_starPositiveCone a
  have h_sum_im : ∀ x : A, (τ (x + star x)).im = 0 := fun x ↦ by
    have hxp : star (1 + x) * (1 + x) ∈ starPositiveCone A :=
      star_mul_self_mem_starPositiveCone (1 + x)
    have hexp : star (1 + x) * (1 + x) = 1 + star x * x + (x + star x) := by
      rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one]
      abel
    have him := him_zero _ hxp
    rw [hexp, map_add, map_add, Complex.add_im, Complex.add_im, him_zero 1 h1,
      him_zero _ (star_mul_self_mem_starPositiveCone x), zero_add, zero_add] at him
    exact him
  have him_a := h_sum_im a
  rw [map_add, Complex.add_im] at him_a
  have him_ia := h_sum_im (Complex.I • a)
  rw [star_smul, Complex.star_def, Complex.conj_I, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, neg_mul, Complex.add_im, Complex.neg_im, Complex.I_mul_im,
    Complex.I_mul_im] at him_ia
  apply Complex.ext
  · rw [Complex.star_def, Complex.conj_re]; linarith
  · rw [Complex.star_def, Complex.conj_im]; linarith

end FaithfulState

section TwistedInner

variable {A : Type u} {Ω : Type v} {E : Type w}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring Ω] [Algebra ℂ Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower ℂ A Ω] [IsScalarTower ℂ Aᵐᵒᵖ Ω]
  [SMulCommClass A ℂ Ω] [SMulCommClass Aᵐᵒᵖ ℂ Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  [AddCommGroup E] [Module ℂ E] [Module A E] [IsScalarTower ℂ A E]
  {C : StarDifferentialCalculus A Ω}

/-- `ℂ`-valued inner product `⟨x, y⟩_E = τ(g_E(y, x))` (conjugate-linear in `x`, `ℂ`-linear in `y`,
matching Mathlib's `InnerProductSpace ℂ` convention). -/
noncomputable def twistedInner {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (x y : BalancedTensorProduct ℂ A Ω E) : ℂ :=
  τ (twistedMetric S H y x)

/-- Unfolding formula for `twistedInner`. -/
theorem twistedInner_def {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedInner S H τ x y = τ (twistedMetric S H y x) := by
  rfl

/-- Additivity of `twistedInner` in the first argument. -/
theorem twistedInner_add_left {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (x₁ x₂ y : BalancedTensorProduct ℂ A Ω E) :
    twistedInner S H τ (x₁ + x₂) y = twistedInner S H τ x₁ y + twistedInner S H τ x₂ y := by
  rw [twistedInner_def, twistedMetric_add_right, map_add, ← twistedInner_def, ← twistedInner_def]

/-- Additivity of `twistedInner` in the second argument. -/
theorem twistedInner_add_right {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (x y₁ y₂ : BalancedTensorProduct ℂ A Ω E) :
    twistedInner S H τ x (y₁ + y₂) = twistedInner S H τ x y₁ + twistedInner S H τ x y₂ := by
  rw [twistedInner_def, twistedMetric_add_left, map_add, ← twistedInner_def, ← twistedInner_def]

/-- Conjugate `ℂ`-linearity of `twistedInner` in the first argument. -/
theorem twistedInner_smul_left {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (c : ℂ) (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedInner S H τ (c • x) y = star c * twistedInner S H τ x y := by
  rw [twistedInner_def, twistedMetric_smul_right, map_smul, smul_eq_mul, ← twistedInner_def]

/-- `ℂ`-linearity of `twistedInner` in the second argument. -/
theorem twistedInner_smul_right {N : ℕ} (S : HodgeStarStructure C N) (H : HermitianStructure A E)
    (τ : FaithfulState A) (c : ℂ) (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedInner S H τ x (c • y) = c * twistedInner S H τ x y := by
  rw [twistedInner_def, twistedMetric_smul_left, map_smul, smul_eq_mul, ← twistedInner_def]

/-- In complex dimension `1`, `twistedMetric` is conjugate-symmetric:
`twistedMetric K.dimOneHodgeStar H x y = star (twistedMetric K.dimOneHodgeStar H y x)`. -/
theorem dimOneHodgeStar_twistedMetric_conj_symm {J : AlmostComplexStructure C}
    (K : KahlerStructure J 1) (H : HermitianStructure A E)
    (x y : BalancedTensorProduct ℂ A Ω E) :
    twistedMetric K.dimOneHodgeStar H x y = star (twistedMetric K.dimOneHodgeStar H y x) := by
  induction x using BalancedTensorProduct.induction_on with
  | ht ω₁ e₁ =>
    induction y using BalancedTensorProduct.induction_on with
    | ht ω₂ e₂ =>
      rw [twistedMetric_tmul, twistedMetric_tmul, K.dimOneHodgeStar_kahlerMetric_symm]
      congr 1
      rw [K.dimOneHodgeStar.kahlerMetric_smul_op_right, ← H.pairing_conj_symm e₂ e₁]
    | ha u v ihu ihv =>
      rw [twistedMetric_add_right, twistedMetric_add_left, star_add, ihu, ihv]
  | ha u v ihu ihv =>
    rw [twistedMetric_add_left, twistedMetric_add_right, star_add, ihu, ihv]

/-- Conjugate symmetry `star (twistedInner K.dimOneHodgeStar H τ x y) =
twistedInner K.dimOneHodgeStar H τ y x` in complex dimension `1`. -/
theorem dimOneHodgeStar_twistedInner_conj_symm {J : AlmostComplexStructure C}
    (K : KahlerStructure J 1) (H : HermitianStructure A E) (τ : FaithfulState A)
    (x y : BalancedTensorProduct ℂ A Ω E) :
    star (twistedInner K.dimOneHodgeStar H τ x y) = twistedInner K.dimOneHodgeStar H τ y x := by
  rw [twistedInner_def, twistedInner_def, ← τ.map_star,
    ← dimOneHodgeStar_twistedMetric_conj_symm K H x y]

end TwistedInner

/-! ### 5. Affine Connections, Dolbeault `(0, 2)`-Curvature, and Holomorphic Modules -/

section ConnectionsAndHolomorphic

section ConnectionTorsor

variable {k : Type*} {A : Type u} {Ω₁ : Type v} {E : Type w}
  [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup Ω₁] [Module k Ω₁] [Module A Ω₁] [Module Aᵐᵒᵖ Ω₁]
  [SMulCommClass A k Ω₁] [SMulCommClass A Aᵐᵒᵖ Ω₁]
  [AddCommGroup E] [Module k E] [Module A E]

/-- Local left `A`-module instance on `Ω₁ ⊗_A E` from `BalancedTensorProduct.leftModule`. -/
local instance instLeftModuleBTP : Module A (BalancedTensorProduct k A Ω₁ E) :=
  BalancedTensorProduct.leftModule A

/-- Adding a left `A`-linear map `ζ : E →ₗ[A] Ω₁ ⊗_A E` to a left connection `nabla` yields a
left connection `nabla + ζ`. -/
def addConnectionMap [IsScalarTower k A Ω₁] [IsScalarTower k A E]
    {d : BimoduleDerivation k A Ω₁}
    (nabla : LeftConnection d E)
    (ζ : E →ₗ[A] BalancedTensorProduct k A Ω₁ E) :
    LeftConnection d E where
  toLinearMap :=
    { toFun := fun e ↦ nabla e + ζ e
      map_add' := fun e₁ e₂ ↦ by rw [map_add, map_add]; abel
      map_smul' := fun c e ↦ by
        have hks : ∀ z : BalancedTensorProduct k A Ω₁ E,
            (algebraMap k A c) • z = c • z := fun z ↦ by
          induction z using BalancedTensorProduct.induction_on with
          | ht ω f =>
            rw [BalancedTensorProduct.smul_tmul_left, algebraMap_smul,
              BalancedTensorProduct.smul_tmul]
          | ha u v ihu ihv =>
            rw [smul_add, smul_add, ihu, ihv]
        rw [RingHom.id_apply, map_smul nabla c e, ← algebraMap_smul A c e, ζ.map_smul,
          hks (ζ e), smul_add] }
  leibniz_left' a e := by
    change nabla (a • e) + ζ (a • e) =
      BalancedTensorProduct.tmul k A (d a) e + a • (nabla e + ζ e)
    rw [nabla.leibniz_left a e, ζ.map_smul, smul_add, add_assoc]

/-- Evaluation of `addConnectionMap nabla ζ` at `e`. -/
@[simp] theorem addConnectionMap_apply [IsScalarTower k A Ω₁] [IsScalarTower k A E]
    {d : BimoduleDerivation k A Ω₁}
    (nabla : LeftConnection d E)
    (ζ : E →ₗ[A] BalancedTensorProduct k A Ω₁ E) (e : E) :
    addConnectionMap nabla ζ e = nabla e + ζ e := by
  rfl

/-- The difference `nabla₁ - nabla₂` of any two left connections over the same derivation `d` is a
left `A`-linear map `E →ₗ[A] Ω₁ ⊗_A E`. -/
def subConnection {d : BimoduleDerivation k A Ω₁}
    (nabla₁ nabla₂ : LeftConnection d E) :
    E →ₗ[A] BalancedTensorProduct k A Ω₁ E where
  toFun e := nabla₁ e - nabla₂ e
  map_add' e₁ e₂ := by simp only [map_add]; abel
  map_smul' a e := by
    rw [RingHom.id_apply, nabla₁.leibniz_left, nabla₂.leibniz_left]
    change (BalancedTensorProduct.tmul k A (d a) e + a • nabla₁ e) -
        (BalancedTensorProduct.tmul k A (d a) e + a • nabla₂ e) =
      a • (nabla₁ e - nabla₂ e)
    rw [add_sub_add_left_eq_sub, smul_sub]

/-- Evaluation of `subConnection nabla₁ nabla₂` at `e`. -/
@[simp] theorem subConnection_apply {d : BimoduleDerivation k A Ω₁}
    (nabla₁ nabla₂ : LeftConnection d E) (e : E) :
    subConnection nabla₁ nabla₂ e = nabla₁ e - nabla₂ e := by
  rfl

end ConnectionTorsor

section Holomorphic

variable {A : Type u} {Ω : Type v}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring Ω] [Algebra ℂ Ω] [Module A Ω] [Module Aᵐᵒᵖ Ω]
  [IsScalarTower ℂ A Ω] [IsScalarTower ℂ Aᵐᵒᵖ Ω]
  [SMulCommClass A ℂ Ω] [SMulCommClass Aᵐᵒᵖ ℂ Ω] [SMulCommClass A Aᵐᵒᵖ Ω]
  {C : StarDifferentialCalculus A Ω} {J : AlmostComplexStructure C}

/-- Lagrange-interpolation `(0, 2)`-projection `ω ↦ 8⁻¹ • ((2i) • J ω - J (J ω))` on `Ω`, acting
as `0` on `Ω^{2,0} + Ω^{1,1}` and as the identity on `Ω^{0,2}`. -/
noncomputable def AlmostComplexStructure.proj02 (J : AlmostComplexStructure C) : Ω →ₗ[ℂ] Ω :=
  (8⁻¹ : ℂ) • ((2 * Complex.I) • J.J - J.J.comp J.J)

private lemma proj02_eq_zero_of_mem_20 {ω : Ω} (hω : ω ∈ J.formBidegree 2 0) :
    J.proj02 ω = 0 := by
  have hJ := (J.mem_formBidegree_iff.mp hω).2
  simp only [Nat.cast_ofNat, Nat.cast_zero, sub_zero] at hJ
  simp only [AlmostComplexStructure.proj02, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, hJ, map_smul, smul_smul]
  have h0 : (2 * Complex.I) * (Complex.I * 2) - (Complex.I * 2) * (Complex.I * 2) = 0 := by ring
  rw [← sub_smul, h0, zero_smul, smul_zero]

private lemma proj02_eq_zero_of_mem_11 {ω : Ω} (hω : ω ∈ J.formBidegree 1 1) :
    J.proj02 ω = 0 := by
  have hJ := (J.mem_formBidegree_iff.mp hω).2
  simp only [Nat.cast_one, sub_self, mul_zero, zero_smul] at hJ
  simp [AlmostComplexStructure.proj02, hJ]

private lemma proj02_eq_self_of_mem_02 {ω : Ω} (hω : ω ∈ J.formBidegree 0 2) :
    J.proj02 ω = ω := by
  have hJ := (J.mem_formBidegree_iff.mp hω).2
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_sub, mul_neg] at hJ
  simp only [AlmostComplexStructure.proj02, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, hJ, map_smul, smul_smul]
  have h8 : (2 * Complex.I) * -(Complex.I * 2) - -(Complex.I * 2) * -(Complex.I * 2) = (8 : ℂ) := by
    calc (2 * Complex.I) * -(Complex.I * 2) - -(Complex.I * 2) * -(Complex.I * 2)
      _ = -(8 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = 8 := by rw [Complex.I_mul_I]; ring
  rw [← sub_smul, h8, smul_smul]
  norm_num

private lemma proj02_mem_of_mem_two {ω : Ω} (hω : ω ∈ C.grading 2) :
    J.proj02 ω ∈ J.formBidegree 0 2 := by
  have hdec := J.bidegree_decomp 2 ω hω
  have hsup : (⨆ p ∈ Finset.range 3,
      C.grading 2 ⊓ Module.End.eigenspace J.J (Complex.I * ((p : ℂ) - ((2 - p : ℕ) : ℂ)))) ≤
      J.formBidegree 0 2 ⊔ J.formBidegree 1 1 ⊔ J.formBidegree 2 0 := by
    refine iSup₂_le fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    rcases p with _ | _ | _ | p
    · have hp0 : C.grading 2 ⊓
          Module.End.eigenspace J.J (Complex.I * (((0 : ℕ) : ℂ) - (((2 - 0 : ℕ) : ℂ)))) =
          J.formBidegree 0 2 := by
        simp [J.formBidegree_def]
      rw [hp0]
      exact le_sup_of_le_left le_sup_left
    · have hp1 : C.grading 2 ⊓
          Module.End.eigenspace J.J (Complex.I * (((1 : ℕ) : ℂ) - (((2 - 1 : ℕ) : ℂ)))) =
          J.formBidegree 1 1 := by
        simp [J.formBidegree_def]
      rw [hp1]
      exact le_sup_of_le_left le_sup_right
    · have hp2 : C.grading 2 ⊓
          Module.End.eigenspace J.J (Complex.I * (((2 : ℕ) : ℂ) - (((2 - 2 : ℕ) : ℂ)))) =
          J.formBidegree 2 0 := by
        simp [J.formBidegree_def]
      rw [hp2]
      exact le_sup_right
    · omega
  have hmem := hsup hdec
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨u, hu, w₂₀, hw₂₀, rfl⟩
  rw [Submodule.mem_sup] at hu
  rcases hu with ⟨w₀₂, hw₀₂, w₁₁, hw₁₁, rfl⟩
  rw [map_add, map_add, proj02_eq_self_of_mem_02 hw₀₂, proj02_eq_zero_of_mem_11 hw₁₁,
    proj02_eq_zero_of_mem_20 hw₂₀, add_zero, add_zero]
  exact hw₀₂

private lemma proj02_smul_right (a : A) (ω : Ω) :
    J.proj02 (op a • ω) = op a • J.proj02 ω := by
  simp only [AlmostComplexStructure.proj02, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, J.J_smul_right]
  rw [smul_comm (2 * Complex.I) (op a), ← smul_sub, smul_comm (8⁻¹ : ℂ) (op a)]

/-- Degree-`1` Dolbeault operator `∂̄₁ = proj02 ∘ d : Ω^{0,1} →ₗ[ℂ] Ω^{0,2}`. -/
noncomputable def AlmostComplexStructure.dBar₁ (J : AlmostComplexStructure C) :
    ↥(J.formBidegree 0 1) →ₗ[ℂ] ↥(J.formBidegree 0 2) where
  toFun ω :=
    ⟨J.proj02 (C.d ω.val), proj02_mem_of_mem_two (C.d_mem (J.mem_formBidegree_iff.mp ω.property).1)⟩
  map_add' ω η := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c ω := Subtype.ext (by simp only [Submodule.coe_smul, map_smul]; rfl)

private lemma dBar₁_dBar₀_eq_zero (hJ : J.IsIntegrable) (a : A) :
    J.dBar₁ (J.dBar₀ a) = 0 := by
  apply Subtype.ext
  change J.proj02 (C.d (J.dBar₀ a : Ω)) = 0
  rw [J.coe_dBar₀]
  have hsplit : C.d (C.ι a) = J.proj10 (C.d (C.ι a)) + J.proj01 (C.d (C.ι a)) :=
    (J.proj10_add_proj01 _).symm
  have hmem10 : J.proj10 (C.d (C.ι a)) ∈ J.formBidegree 1 0 :=
    J.proj10_mem_of_mem_one (C.d_mem (C.ι_mem_zero a))
  have hd10 := hJ.d_mem_10 hmem10
  rw [Submodule.mem_sup] at hd10
  rcases hd10 with ⟨u₂₀, hu₂₀, u₁₁, hu₁₁, hu_eq⟩
  have hp10 : J.proj02 (C.d (J.proj10 (C.d (C.ι a)))) = 0 := by
    rw [← hu_eq, map_add, proj02_eq_zero_of_mem_20 hu₂₀, proj02_eq_zero_of_mem_11 hu₁₁, add_zero]
  have h0 : J.proj02 (C.d (C.d (C.ι a))) = 0 := by rw [C.d_sq, map_zero]
  rw [hsplit, map_add, map_add, hp10, zero_add] at h0
  exact h0

private lemma dBar₁_smul_right (a : A) (ω : ↥(J.formBidegree 0 1)) :
    J.dBar₁ (op a • ω) =
      op a • J.dBar₁ ω -
        ⟨ω.val * (J.dBar₀ a).val, J.mul_mem_formBidegree ω.property (J.dBar₀ a).property⟩ := by
  apply Subtype.ext
  rw [Submodule.coe_sub, J.coe_bidegree_smul_right]
  change J.proj02 (C.d (op a • ω : ↥(J.formBidegree 0 1)).val) =
    op a • J.proj02 (C.d ω.val) - ω.val * (J.dBar₀ a : Ω)
  rw [J.coe_bidegree_smul_right, J.coe_dBar₀]
  have hω1 : ω.val ∈ C.grading 1 := (J.mem_formBidegree_iff.mp ω.property).1
  rw [C.smul_right_eq_mul, C.leibniz hω1 (C.ι a), pow_one, neg_one_smul, ← sub_eq_add_neg,
    ← C.smul_right_eq_mul, map_sub, proj02_smul_right]
  congr 1
  conv_lhs => rw [← J.proj10_add_proj01 (C.d (C.ι a))]
  rw [mul_add, map_add]
  have hm11 : ω.val * J.proj10 (C.d (C.ι a)) ∈ J.formBidegree 1 1 := by
    simpa only [zero_add, add_zero] using
      J.mul_mem_formBidegree ω.property (J.proj10_mem_of_mem_one (C.d_mem (C.ι_mem_zero a)))
  have hm02 : ω.val * J.proj01 (C.d (C.ι a)) ∈ J.formBidegree 0 2 :=
    J.mul_mem_formBidegree ω.property (J.proj01_mem_of_mem_one (C.d_mem (C.ι_mem_zero a)))
  rw [proj02_eq_zero_of_mem_11 hm11, proj02_eq_self_of_mem_02 hm02, zero_add]

private noncomputable def wedge01Left {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (ω : ↥(J.formBidegree 0 1)) :
    BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E →ₗ[ℂ]
      BalancedTensorProduct ℂ A ↥(J.formBidegree 0 2) E :=
  BalancedTensorProduct.lift
    { toFun := fun η ↦
        { toFun := fun e ↦
            BalancedTensorProduct.tmul ℂ A
              ⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ e
          map_add' := fun e₁ e₂ ↦ BalancedTensorProduct.tmul_add _ _ _ _ _
          map_smul' := fun c e ↦ BalancedTensorProduct.tmul_smul _ _ _ _ _ }
      map_add' := fun η₁ η₂ ↦ LinearMap.ext fun e ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hm : (⟨ω.val * (η₁ + η₂).val,
            J.mul_mem_formBidegree ω.property (η₁ + η₂).property⟩ : ↥(J.formBidegree 0 2)) =
            ⟨ω.val * η₁.val, J.mul_mem_formBidegree ω.property η₁.property⟩ +
              ⟨ω.val * η₂.val, J.mul_mem_formBidegree ω.property η₂.property⟩ :=
          Subtype.ext (mul_add ω.val η₁.val η₂.val)
        rw [hm, BalancedTensorProduct.add_tmul]
        rfl
      map_smul' := fun c η ↦ LinearMap.ext fun e ↦ by
        rw [RingHom.id_apply]
        have hm : (⟨ω.val * (c • η).val,
            J.mul_mem_formBidegree ω.property (c • η).property⟩ : ↥(J.formBidegree 0 2)) =
            c • ⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ :=
          Subtype.ext (mul_smul_comm c ω.val η.val)
        change BalancedTensorProduct.tmul ℂ A
            (⟨ω.val * (c • η).val,
              J.mul_mem_formBidegree ω.property (c • η).property⟩ : ↥(J.formBidegree 0 2)) e =
          c • BalancedTensorProduct.tmul ℂ A
            (⟨ω.val * η.val,
              J.mul_mem_formBidegree ω.property η.property⟩ : ↥(J.formBidegree 0 2)) e
        rw [hm, BalancedTensorProduct.smul_tmul] }
    fun a η e ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hm : (⟨ω.val * (op a • η).val,
          J.mul_mem_formBidegree ω.property (op a • η).property⟩ : ↥(J.formBidegree 0 2)) =
          op a • ⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ :=
        Subtype.ext (by
          change ω.val * (op a • η : ↥(J.formBidegree 0 1)).val =
            ((op a • (⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ :
              ↥(J.formBidegree 0 2))) : Ω)
          rw [J.coe_bidegree_smul_right]
          change ω.val * (op a • η.val) = op a • (ω.val * η.val)
          rw [C.smul_right_eq_mul, C.smul_right_eq_mul, mul_assoc])
      rw [hm, BalancedTensorProduct.balance]

private noncomputable def delBarExt1 {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) :
    BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E →ₗ[ℂ]
      BalancedTensorProduct ℂ A ↥(J.formBidegree 0 2) E :=
  BalancedTensorProduct.lift
    { toFun := fun ω ↦
        { toFun := fun e ↦
            BalancedTensorProduct.tmul ℂ A (J.dBar₁ ω) e - wedge01Left ω (nabla e)
          map_add' := fun e₁ e₂ ↦ by
            rw [BalancedTensorProduct.tmul_add, map_add, map_add]
            abel
          map_smul' := fun c e ↦ by
            rw [RingHom.id_apply, BalancedTensorProduct.tmul_smul, map_smul, map_smul, smul_sub] }
      map_add' := fun ω₁ ω₂ ↦ LinearMap.ext fun e ↦ by
        have hw : ∀ z : BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E,
            wedge01Left (ω₁ + ω₂) z = wedge01Left ω₁ z + wedge01Left ω₂ z := fun z ↦ by
          induction z using BalancedTensorProduct.induction_on with
          | ht η f =>
            simp only [wedge01Left, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            have hm : (⟨(ω₁ + ω₂).val * η.val,
                J.mul_mem_formBidegree (ω₁ + ω₂).property η.property⟩ : ↥(J.formBidegree 0 2)) =
                ⟨ω₁.val * η.val, J.mul_mem_formBidegree ω₁.property η.property⟩ +
                  ⟨ω₂.val * η.val, J.mul_mem_formBidegree ω₂.property η.property⟩ :=
              Subtype.ext (add_mul ω₁.val ω₂.val η.val)
            rw [hm, BalancedTensorProduct.add_tmul]
          | ha u v ihu ihv =>
            rw [map_add, map_add, map_add, ihu, ihv]
            abel
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_add, BalancedTensorProduct.add_tmul, hw (nabla e), LinearMap.add_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        abel
      map_smul' := fun c ω ↦ LinearMap.ext fun e ↦ by
        rw [RingHom.id_apply]
        have hw : ∀ z : BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E,
            wedge01Left (c • ω) z = c • wedge01Left ω z := fun z ↦ by
          induction z using BalancedTensorProduct.induction_on with
          | ht η f =>
            simp only [wedge01Left, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            have hm : (⟨(c • ω).val * η.val,
                J.mul_mem_formBidegree (c • ω).property η.property⟩ : ↥(J.formBidegree 0 2)) =
                c • ⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ :=
              Subtype.ext (smul_mul_assoc c ω.val η.val)
            rw [hm, BalancedTensorProduct.smul_tmul]
          | ha u v ihu ihv =>
            rw [map_add, map_add, ihu, ihv, smul_add]
        change BalancedTensorProduct.tmul ℂ A (J.dBar₁ (c • ω)) e - wedge01Left (c • ω) (nabla e) =
          c • (BalancedTensorProduct.tmul ℂ A (J.dBar₁ ω) e - wedge01Left ω (nabla e))
        rw [map_smul, BalancedTensorProduct.smul_tmul, hw (nabla e), smul_sub] }
    fun a ω e ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsub_tmul : ∀ (u v : ↥(J.formBidegree 0 2)) (x : E),
          BalancedTensorProduct.tmul ℂ A (u - v) x =
            BalancedTensorProduct.tmul ℂ A u x - BalancedTensorProduct.tmul ℂ A v x :=
        fun u v x ↦ by
          rw [sub_eq_add_neg, BalancedTensorProduct.add_tmul, ← neg_one_smul ℂ v,
            BalancedTensorProduct.smul_tmul, neg_one_smul, ← sub_eq_add_neg]
      rw [dBar₁_smul_right, nabla.leibniz_left, map_add, hsub_tmul, BalancedTensorProduct.balance]
      have hw1 : wedge01Left ω (BalancedTensorProduct.tmul ℂ A (J.dBar₀ a) e) =
          BalancedTensorProduct.tmul ℂ A
            ⟨ω.val * (J.dBar₀ a).val, J.mul_mem_formBidegree ω.property (J.dBar₀ a).property⟩ e :=
        by simp [wedge01Left]
      have hw2 : ∀ z : BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E,
          wedge01Left (op a • ω) z =
            wedge01Left ω
              (let _ := BalancedTensorProduct.leftModule
                (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 1)) (N := E) A
               a • z) := fun z ↦ by
        induction z using BalancedTensorProduct.induction_on with
        | ht η f =>
          let _ := BalancedTensorProduct.leftModule
            (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 1)) (N := E) A
          rw [BalancedTensorProduct.smul_tmul_left]
          simp only [wedge01Left, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
          congr 1
          apply Subtype.ext
          change (op a • ω : ↥(J.formBidegree 0 1)).val * η.val =
            ω.val * (a • η : ↥(J.formBidegree 0 1)).val
          rw [J.coe_bidegree_smul_right, J.coe_bidegree_smul_left,
            C.smul_right_eq_mul, C.smul_left_eq_mul, mul_assoc]
        | ha u v ihu ihv =>
          let _ := BalancedTensorProduct.leftModule
            (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 1)) (N := E) A
          rw [smul_add, map_add, map_add, ihu, ihv]
      rw [hw1, hw2 (nabla e)]
      abel

/-- Dolbeault `(0, 2)`-curvature `∂̄_E² = delBarExt1 ∘ nabla : E →ₗ[ℂ] Ω^{0,2} ⊗_A E` of a left
`(0, 1)`-connection `nabla` over an integrable almost complex structure `hJ : J.IsIntegrable`. -/
noncomputable def delBarCurvature (_hJ : J.IsIntegrable) {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) :
    E →ₗ[ℂ] BalancedTensorProduct ℂ A ↥(J.formBidegree 0 2) E :=
  (delBarExt1 nabla).comp nabla.toLinearMap

/-- When `J` is integrable, `delBarCurvature hJ nabla` is left `A`-linear:
`F^{0,2}_∇(a • e) = a • F^{0,2}_∇(e)`. -/
theorem delBarCurvature_smul_left (hJ : J.IsIntegrable) {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) (a : A) (e : E) :
    delBarCurvature hJ nabla (a • e) =
      (let _ := BalancedTensorProduct.leftModule
          (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 2)) (N := E) A
       a • delBarCurvature hJ nabla e) := by
  let _ := BalancedTensorProduct.leftModule
    (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 1)) (N := E) A
  let _ := BalancedTensorProduct.leftModule
    (k := ℂ) (A := A) (M := ↥(J.formBidegree 0 2)) (N := E) A
  change delBarExt1 nabla (nabla (a • e)) = a • delBarExt1 nabla (nabla e)
  rw [nabla.leibniz_left, map_add]
  have hfirst : delBarExt1 nabla (BalancedTensorProduct.tmul ℂ A (J.dBar₀ a) e) =
      -wedge01Left (J.dBar₀ a) (nabla e) := by
    simp only [delBarExt1, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      dBar₁_dBar₀_eq_zero hJ a, BalancedTensorProduct.zero_tmul, zero_sub]
  have hsecond : ∀ z : BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E,
      delBarExt1 nabla (a • z) =
        wedge01Left (J.dBar₀ a) z + a • delBarExt1 nabla z := fun z ↦ by
    induction z using BalancedTensorProduct.induction_on with
    | ht ω f =>
      rw [BalancedTensorProduct.smul_tmul_left]
      simp only [delBarExt1, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      have hw0 : wedge01Left (J.dBar₀ a) (BalancedTensorProduct.tmul ℂ A ω f) =
          BalancedTensorProduct.tmul ℂ A
            ⟨(J.dBar₀ a).val * ω.val, J.mul_mem_formBidegree (J.dBar₀ a).property ω.property⟩ f :=
        by simp [wedge01Left]
      rw [hw0]
      have hd1 : J.dBar₁ (a • ω) =
          ⟨(J.dBar₀ a).val * ω.val, J.mul_mem_formBidegree (J.dBar₀ a).property ω.property⟩ +
            a • J.dBar₁ ω := by
        apply Subtype.ext
        rw [Submodule.coe_add, J.coe_bidegree_smul_left]
        change J.proj02 (C.d (a • ω : ↥(J.formBidegree 0 1)).val) =
          (J.dBar₀ a : Ω) * ω.val + a • J.proj02 (C.d ω.val)
        rw [J.coe_bidegree_smul_left, J.coe_dBar₀]
        have hproj_left : ∀ b : A, ∀ x : Ω, J.proj02 (b • x) = b • J.proj02 x := fun b x ↦ by
          simp only [AlmostComplexStructure.proj02, LinearMap.smul_apply, LinearMap.sub_apply,
            LinearMap.comp_apply, J.J_smul_left]
          rw [smul_comm (2 * Complex.I) b, ← smul_sub, smul_comm (8⁻¹ : ℂ) b]
        rw [C.smul_left_eq_mul, C.leibniz (C.ι_mem_zero a) ω.val, pow_zero, one_smul,
          ← C.smul_left_eq_mul, map_add, hproj_left]
        congr 1
        conv_lhs => rw [← J.proj10_add_proj01 (C.d (C.ι a))]
        rw [add_mul, map_add]
        have hm11 : J.proj10 (C.d (C.ι a)) * ω.val ∈ J.formBidegree 1 1 :=
          J.mul_mem_formBidegree (J.proj10_mem_of_mem_one (C.d_mem (C.ι_mem_zero a))) ω.property
        have hm02 : J.proj01 (C.d (C.ι a)) * ω.val ∈ J.formBidegree 0 2 :=
          J.mul_mem_formBidegree (J.proj01_mem_of_mem_one (C.d_mem (C.ι_mem_zero a))) ω.property
        rw [proj02_eq_zero_of_mem_11 hm11, proj02_eq_self_of_mem_02 hm02, zero_add]
      have hw_smul : ∀ u : BalancedTensorProduct ℂ A ↥(J.formBidegree 0 1) E,
          wedge01Left (a • ω) u = a • wedge01Left ω u := fun u ↦ by
        induction u using BalancedTensorProduct.induction_on with
        | ht η g =>
          simp only [wedge01Left, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk,
            BalancedTensorProduct.smul_tmul_left]
          congr 1
          apply Subtype.ext
          change (a • ω : ↥(J.formBidegree 0 1)).val * η.val =
            ((a • (⟨ω.val * η.val, J.mul_mem_formBidegree ω.property η.property⟩ :
              ↥(J.formBidegree 0 2))) : Ω)
          rw [J.coe_bidegree_smul_left]
          change (a • ω.val) * η.val = a • (ω.val * η.val)
          rw [C.smul_left_eq_mul, C.smul_left_eq_mul, mul_assoc]
        | ha u₁ u₂ ih₁ ih₂ =>
          rw [map_add, map_add, ih₁, ih₂, smul_add]
      rw [hd1, BalancedTensorProduct.add_tmul, hw_smul (nabla f), smul_sub,
        BalancedTensorProduct.smul_tmul_left]
      abel
    | ha u v ihu ihv =>
      rw [smul_add, map_add, map_add, map_add, ihu, ihv, smul_add]
      abel
  rw [hfirst, hsecond (nabla e), neg_add_cancel_left]

/-- Flatness predicate `∂̄_E² = 0` for a left `(0, 1)`-connection `nabla` over an integrable almost
complex structure `hJ : J.IsIntegrable`. -/
def IsFlatDelBar (hJ : J.IsIntegrable) {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) : Prop :=
  delBarCurvature hJ nabla = 0

/-- Unfolding characterization of `IsFlatDelBar`. -/
theorem isFlatDelBar_def (hJ : J.IsIntegrable) {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) :
    IsFlatDelBar hJ nabla ↔ delBarCurvature hJ nabla = 0 := by
  rfl

/-- In complex dimension `1`, `Ω^{0,2} = ⊥`, so every left `(0, 1)`-connection is automatically
flat (`∂̄_E² = 0`). -/
theorem isFlatDelBar_of_dim_one (K : KahlerStructure J 1) (hJ : J.IsIntegrable) {E : Type w}
    [AddCommGroup E] [Module ℂ E] [Module A E]
    (nabla : LeftConnection J.dBar₀ E) :
    IsFlatDelBar hJ nabla := by
  have hsub : Subsingleton ↥(J.formBidegree 0 2) := by
    rw [K.formBidegree_02_eq_bot]
    infer_instance
  ext e
  exact Subsingleton.elim _ _

/-- A holomorphic left module `(E, ∂̄_E)` over `A` with respect to an integrable almost complex
structure `hJ : J.IsIntegrable`: `E` is finitely generated and projective as a left `A`-module,
equipped with a flat left `(0, 1)`-connection `dBarE : E → Ω^{0,1} ⊗_A E`. -/
structure HolomorphicModule (hJ : J.IsIntegrable) (E : Type w)
    [AddCommGroup E] [Module ℂ E] [Module A E] where
  /-- Finiteness of `E` as a left `A`-module. -/
  finite : Module.Finite A E
  /-- Projectivity of `E` as a left `A`-module. -/
  projective : Module.Projective A E
  /-- Underlying left `(0, 1)`-connection `∂̄_E`. -/
  dBarE : LeftConnection J.dBar₀ E
  /-- Flatness `∂̄_E² = 0` of `dBarE`. -/
  flat : IsFlatDelBar hJ dBarE

end Holomorphic

end ConnectionsAndHolomorphic

end QuantumKahler
