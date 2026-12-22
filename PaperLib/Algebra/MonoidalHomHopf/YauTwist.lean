module

public import PaperLib.Algebra.MonoidalHomHopf.Hopf
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Yau Twisting and Group-Based Monoidal Hom-Hopf Algebras

General Yau twisting construction (`YauTwist`) turning any ordinary Hopf algebra `(H, *, 1, Δ,
ε, S)` equipped with a bialgebra automorphism `α : H ≃ₐc[R] H` (which automatically commutes
with the antipode) into a monoidal Hom-Hopf algebra `(H, α, ·_α, 1, Δ_α, ε, S)` with `x ·_α y =
α (x * y)` and `Δ_α = (α⁻¹ ⊗ α⁻¹) ∘ Δ` (`Caenepeel–Goyvaerts 2011`), together with two concrete
non-associative families:

1. **Yau-twisted group monoidal Hom-Hopf algebras (`TwistedGroupAlgebra`)**: `YauTwist R R[G]`
   for the bialgebra automorphism `MonoidAlgebra.domCongrBialgEquiv R R φ` induced by a group
   automorphism `φ : G ≃* G`, proving involutive (hence bijective) antipode and non-associativity
   on `Equiv.Perm (Fin 3)`.
2. **Yau-twisted finite group function Hom-Hopf algebras (`TwistedGroupDual`)**: `YauTwist R
   (TauCeti.ConstantGroup.coordinateRing R G)` induced by `TauCeti.ConvolutionDual.mapEquiv R
   (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)`, identifying its carrier linearly with `G → R`.
   Over `Equiv.Perm (Fin 3)` with `φ = MulAut.conj (Equiv.swap 0 1)`, this yields a commutative,
   genuinely non-cocommutative, non-associative monoidal Hom-Hopf algebra with bijective antipode.

## Main declarations

- `MonoidalHom.YauTwist`, `MonoidalHom.YauTwist.instMonoidalHomHopfAlgebra`,
  `MonoidalHom.YauTwist.hmul_of`, `MonoidalHom.YauTwist.comul_of`,
  `MonoidalHom.YauTwist.counit_of`, `MonoidalHom.YauTwist.antipode_of`.
- `MonoidalHom.TwistedGroupAlgebra`,
  `MonoidalHom.TwistedGroupAlgebra.antipode_bijective`,
  `MonoidalHom.TwistedGroupAlgebra.exists_hmul_hmul_ne_permFinThree`.
- `MonoidalHom.TwistedGroupDual`,
  `MonoidalHom.TwistedGroupDual.funEquiv`, `MonoidalHom.TwistedGroupDual.delta`,
  `MonoidalHom.TwistedGroupDual.antipode_bijective`,
  `MonoidalHom.TwistedGroupDual.exists_hmul_hmul_ne_permFinThree`,
  `MonoidalHom.TwistedGroupDual.not_cocomm_permFinThree`.

## References

* Serkan Karaçuha, *Covariant Differential Calculus Over Monoidal Hom-Hopf Algebras*,
  arXiv:1905.10639 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct Coalgebra

namespace MonoidalHom

/-! ### 1. General Yau twist of an ordinary Hopf algebra -/

/-- Wrapper equipping an ordinary `R`-Hopf algebra `H` with the Yau-twisted monoidal Hom-Hopf
algebra structure associated to a bialgebra automorphism `α : H ≃ₐc[R] H`. -/
structure YauTwist (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H]
    (α : H ≃ₐc[R] H) where
  /-- Wraps an element of `H` into `YauTwist R H α`. -/ of ::
  /-- Unwraps an element of `YauTwist R H α` back into `H`. -/ val : H

namespace YauTwist

section Basic

/-- Canonical equivalence `YauTwist R H α ≃ H`. -/
def equiv (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] (α : H ≃ₐc[R] H) :
    YauTwist R H α ≃ H :=
  ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

section Instances

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] {α : H ≃ₐc[R] H}

@[ext]
theorem ext {x y : YauTwist R H α} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

@[simp]
theorem val_of (x : H) : (of x : YauTwist R H α).val = x := rfl

@[simp]
theorem of_val (x : YauTwist R H α) : (of x.val : YauTwist R H α) = x := rfl

instance : AddCommGroup (YauTwist R H α) :=
  (equiv R H α).addCommGroup

@[simp]
theorem val_zero : (0 : YauTwist R H α).val = 0 := rfl

@[simp]
theorem val_add (x y : YauTwist R H α) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_neg (x : YauTwist R H α) : (-x).val = -x.val := rfl

@[simp]
theorem val_sub (x y : YauTwist R H α) : (x - y).val = x.val - y.val := rfl

instance : Module R (YauTwist R H α) where
  smul r a := of (r • a.val)
  one_smul a := ext (one_smul R a.val)
  mul_smul r s a := ext (mul_smul r s a.val)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.val b.val)
  add_smul r s a := ext (add_smul r s a.val)
  zero_smul a := ext (zero_smul R a.val)

@[simp]
theorem val_smul (r : R) (x : YauTwist R H α) : (r • x).val = r • x.val := rfl

end Instances

/-- Canonical `R`-linear equivalence `YauTwist R H α ≃ₗ[R] H`. -/
def linearEquiv (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H] (α : H ≃ₐc[R] H) :
    YauTwist R H α ≃ₗ[R] H where
  __ := equiv R H α
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section TwistDefs

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] {α : H ≃ₐc[R] H}

@[simp]
theorem linearEquiv_of (x : H) : linearEquiv R H α (of x) = x := rfl

@[simp]
theorem linearEquiv_symm_apply (x : H) : (linearEquiv R H α).symm x = of x := rfl

instance : HomModule R (YauTwist R H α) where
  twist := (linearEquiv R H α).trans (α.toCoalgEquiv.toLinearEquiv.trans (linearEquiv R H α).symm)

@[simp]
theorem twist_of (x : H) : twist (R := R) (of x : YauTwist R H α) = of (α x) := rfl

@[simp]
theorem twistInv_of (x : H) :
    twistInv (R := R) (of x : YauTwist R H α) = of (α.symm x) := rfl

end TwistDefs

end Basic

/-- Yau-twisted multiplication `x ·_e y = e (x * y)` on `YauTwist R H e`. -/
noncomputable def yauMul (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H]
    (e : H ≃ₐc[R] H) :
    YauTwist R H e ⊗[R] YauTwist R H e →ₗ[R] YauTwist R H e :=
  let φ := (linearEquiv R H e).symm.toLinearMap
  let ψ := (linearEquiv R H e).toLinearMap
  (φ.comp (e.toCoalgEquiv.toLinearEquiv : H →ₗ[R] H)).comp
    ((LinearMap.mul' R H).comp (TensorProduct.map ψ ψ))

/-- Yau-twisted comultiplication `Δ_e = (e⁻¹ ⊗ e⁻¹) ∘ Δ` on `YauTwist R H e`. -/
noncomputable def yauComul (R H : Type*) [CommRing R] [Ring H] [HopfAlgebra R H]
    (e : H ≃ₐc[R] H) :
    YauTwist R H e →ₗ[R] YauTwist R H e ⊗[R] YauTwist R H e :=
  let φ := (linearEquiv R H e).symm.toLinearMap
  let ψ := (linearEquiv R H e).toLinearMap
  let eInv : H →ₗ[R] H := e.symm.toCoalgEquiv.toLinearEquiv.toLinearMap
  (TensorProduct.map (φ.comp eInv) (φ.comp eInv)).comp ((Coalgebra.comul (R := R) (A := H)).comp ψ)

section HopInst

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H] {α : H ≃ₐc[R] H}

private lemma yauMul_tmul (x y : H) :
    yauMul R H α (of x ⊗ₜ[R] of y) = of (α (x * y)) := rfl

private lemma yauComul_eq_map (x : H) :
    yauComul R H α (of x) =
      TensorProduct.map
        ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
        ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
        (Coalgebra.comul (R := R) x) := rfl

/-- Every ordinary `R`-Hopf algebra `H` with bialgebra automorphism `α : H ≃ₐc[R] H` carries a
canonical Yau-twisted monoidal Hom-Hopf algebra structure `YauTwist R H α`. -/
noncomputable instance instMonoidalHomHopfAlgebra : MonoidalHomHopfAlgebra R (YauTwist R H α) where
  mul := yauMul R H α
  one := of 1
  mul_twist a b := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change yauMul R H α (of (α x) ⊗ₜ[R] of (α y)) =
      twist (R := R) (yauMul R H α (of x ⊗ₜ[R] of y))
    rw [yauMul_tmul, yauMul_tmul, twist_of, map_mul]
    simp
  twist_one := by
    change of (α 1) = of 1
    rw [map_one]
  hom_assoc a b c := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩; rcases c with ⟨z⟩
    change yauMul R H α (of (α x) ⊗ₜ[R] yauMul R H α (of y ⊗ₜ[R] of z)) =
      yauMul R H α (yauMul R H α (of x ⊗ₜ[R] of y) ⊗ₜ[R] of (α z))
    simp only [yauMul_tmul, ← map_mul α, mul_assoc]
  one_mul a := by
    rcases a with ⟨x⟩
    change yauMul R H α (of 1 ⊗ₜ[R] of x) = of (α x)
    rw [yauMul_tmul, one_mul]
  mul_one a := by
    rcases a with ⟨x⟩
    change yauMul R H α (of x ⊗ₜ[R] of 1) = of (α x)
    rw [yauMul_tmul, mul_one]
  comul := yauComul R H α
  counit := (Coalgebra.counit (R := R) (A := H)).comp (linearEquiv R H α).toLinearMap
  comul_twist := by
    apply LinearMap.ext
    intro ⟨x⟩
    change yauComul R H α (of (α x)) =
      (TensorProduct.map (twist (R := R)).toLinearMap (twist (R := R)).toLinearMap)
        (yauComul R H α (of x))
    have hΔ := CoalgHomClass.map_comp_comul_apply α.toCoalgEquiv.toCoalgHom x
    rw [yauComul_eq_map, yauComul_eq_map]
    change (TensorProduct.map _ _) (Coalgebra.comul (R := R) (α x)) = _
    rw [show α.toCoalgEquiv.toCoalgHom x = α x from rfl] at hΔ
    rw [← hΔ]
    generalize Coalgebra.comul (R := R) x = cx
    induction cx using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      change of (α.symm (α a)) ⊗ₜ[R] of (α.symm (α b)) =
        twist (R := R) (of (α.symm a)) ⊗ₜ[R] twist (R := R) (of (α.symm b))
      simp
    | add u v hu hv => simp only [map_add, hu, hv]
  counit_twist := by
    apply LinearMap.ext
    intro ⟨x⟩
    change Coalgebra.counit (R := R) (α x) = Coalgebra.counit (R := R) x
    exact CoalgHomClass.counit_comp_apply α.toCoalgEquiv.toCoalgHom x
  hom_coassoc := by
    apply LinearMap.ext
    intro ⟨x⟩
    have hco := DFunLike.congr_fun (Coalgebra.coassoc (R := R) (A := H)) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hco
    have h_lhs :
        (TensorProduct.map (twistInv (R := R)).toLinearMap (yauComul R H α))
            (yauComul R H α (of x)) =
          (TensorProduct.map
              ((linearEquiv R H α).symm.toLinearMap.comp
                (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))
              (TensorProduct.map
                ((linearEquiv R H α).symm.toLinearMap.comp
                  (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))
                ((linearEquiv R H α).symm.toLinearMap.comp
                  (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))))
            ((Coalgebra.comul (R := R)).lTensor H (Coalgebra.comul (R := R) x)) := by
      rw [yauComul_eq_map]
      generalize Coalgebra.comul (R := R) x = cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.lTensor_tmul]
        have hΔ := CoalgHomClass.map_comp_comul_apply α.symm.toCoalgEquiv.toCoalgHom b
        rw [yauComul_eq_map]
        change _ ⊗ₜ[R] (TensorProduct.map _ _) (Coalgebra.comul (R := R) (α.symm b)) = _
        change _ ⊗ₜ[R] (TensorProduct.map _ _)
          (Coalgebra.comul (R := R) (α.symm.toCoalgEquiv.toCoalgHom b)) = _
        rw [← hΔ]
        generalize Coalgebra.comul (R := R) b = cb
        induction cb using TensorProduct.inductionOn with
        | tmul b₁ b₂ => rfl
        | add u v hu hv =>
          simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv => simp only [map_add, hu, hv]
    have h_rhs :
        (TensorProduct.assoc R (YauTwist R H α) (YauTwist R H α) (YauTwist R H α)).toLinearMap
            ((TensorProduct.map (yauComul R H α) (twistInv (R := R)).toLinearMap)
              (yauComul R H α (of x))) =
          (TensorProduct.map
              ((linearEquiv R H α).symm.toLinearMap.comp
                (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))
              (TensorProduct.map
                ((linearEquiv R H α).symm.toLinearMap.comp
                  (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))
                ((linearEquiv R H α).symm.toLinearMap.comp
                  (α.symm.toCoalgEquiv.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap))))
            ((TensorProduct.assoc R H H H).toLinearMap
              ((Coalgebra.comul (R := R)).rTensor H (Coalgebra.comul (R := R) x))) := by
      rw [yauComul_eq_map]
      generalize Coalgebra.comul (R := R) x = cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.rTensor_tmul]
        have hΔ := CoalgHomClass.map_comp_comul_apply α.symm.toCoalgEquiv.toCoalgHom a
        rw [yauComul_eq_map]
        change (TensorProduct.assoc R _ _ _).toLinearMap
            ((TensorProduct.map _ _) (Coalgebra.comul (R := R) (α.symm a)) ⊗ₜ[R] _) = _
        change (TensorProduct.assoc R _ _ _).toLinearMap
            ((TensorProduct.map _ _)
              (Coalgebra.comul (R := R) (α.symm.toCoalgEquiv.toCoalgHom a)) ⊗ₜ[R] _) = _
        rw [← hΔ]
        generalize Coalgebra.comul (R := R) a = ca
        induction ca using TensorProduct.inductionOn with
        | tmul a₁ a₂ => rfl
        | add u v hu hv =>
          simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
          rw [hu, hv]
      | add u v hu hv => simp only [map_add, hu, hv]
    change (TensorProduct.map (twistInv (R := R)).toLinearMap (yauComul R H α))
        (yauComul R H α (of x)) =
      (TensorProduct.assoc R _ _ _).toLinearMap
        ((TensorProduct.map (yauComul R H α) (twistInv (R := R)).toLinearMap)
          (yauComul R H α (of x)))
    rw [h_lhs, h_rhs, ← hco]
    rfl
  counit_comul_left := by
    apply LinearMap.ext
    intro ⟨x⟩
    have hc := congrArg (TensorProduct.lid R H) (Coalgebra.rTensor_counit_comul (R := R) x)
    simp only [TensorProduct.lid_tmul, one_smul] at hc
    change (TensorProduct.lid R _)
        ((TensorProduct.map ((Coalgebra.counit (R := R)).comp (linearEquiv R H α).toLinearMap)
          LinearMap.id) (yauComul R H α (of x))) = of (α.symm x)
    rw [yauComul_eq_map]
    have h_eq : ∀ cx : H ⊗[R] H,
        (TensorProduct.lid R (YauTwist R H α))
          ((TensorProduct.map ((Coalgebra.counit (R := R)).comp (linearEquiv R H α).toLinearMap)
            LinearMap.id)
            ((TensorProduct.map
              ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
              ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)) cx)) =
          of (α.symm ((TensorProduct.lid R H) ((TensorProduct.map (Coalgebra.counit (R := R))
            LinearMap.id) cx))) := by
      intro cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          linearEquiv_symm_apply, linearEquiv_of, LinearMap.id_apply, TensorProduct.lid_tmul]
        have hε := CoalgHomClass.counit_comp_apply α.symm.toCoalgEquiv.toCoalgHom a
        change Coalgebra.counit (R := R) (α.symm a) • of (α.symm b) =
          of (α.symm (Coalgebra.counit (R := R) a • b))
        rw [show Coalgebra.counit (R := R) (α.symm a) =
            Coalgebra.counit (R := R) (α.symm.toCoalgEquiv.toCoalgHom a) from rfl, hε,
          map_smul]
        rfl
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        rfl
    rw [h_eq, show (TensorProduct.map (Coalgebra.counit (R := R)) LinearMap.id)
        (Coalgebra.comul (R := R) x) = (Coalgebra.counit (R := R)).rTensor H
        (Coalgebra.comul (R := R) x) from rfl, hc]
  counit_comul_right := by
    apply LinearMap.ext
    intro ⟨x⟩
    have hc := congrArg (TensorProduct.rid R H) (Coalgebra.lTensor_counit_comul (R := R) x)
    simp only [TensorProduct.rid_tmul, one_smul] at hc
    change (TensorProduct.rid R _)
        ((TensorProduct.map LinearMap.id ((Coalgebra.counit (R := R)).comp
          (linearEquiv R H α).toLinearMap)) (yauComul R H α (of x))) = of (α.symm x)
    rw [yauComul_eq_map]
    have h_eq : ∀ cx : H ⊗[R] H,
        (TensorProduct.rid R (YauTwist R H α))
          ((TensorProduct.map LinearMap.id ((Coalgebra.counit (R := R)).comp
            (linearEquiv R H α).toLinearMap))
            ((TensorProduct.map
              ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
              ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)) cx)) =
          of (α.symm ((TensorProduct.rid R H) ((TensorProduct.map LinearMap.id
            (Coalgebra.counit (R := R))) cx))) := by
      intro cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.id_apply, linearEquiv_symm_apply, linearEquiv_of, TensorProduct.rid_tmul]
        have hε := CoalgHomClass.counit_comp_apply α.symm.toCoalgEquiv.toCoalgHom b
        change Coalgebra.counit (R := R) (α.symm b) • of (α.symm a) =
          of (α.symm (Coalgebra.counit (R := R) b • a))
        rw [show Coalgebra.counit (R := R) (α.symm b) =
            Coalgebra.counit (R := R) (α.symm.toCoalgEquiv.toCoalgHom b) from rfl, hε,
          map_smul]
        rfl
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        rfl
    rw [h_eq, show (TensorProduct.map LinearMap.id (Coalgebra.counit (R := R)))
        (Coalgebra.comul (R := R) x) = (Coalgebra.counit (R := R)).lTensor H
        (Coalgebra.comul (R := R) x) from rfl, hc]
  comul_hmul a b := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change yauComul R H α (of (α (x * y))) =
      (TensorProduct.map (yauMul R H α) (yauMul R H α))
        ((TensorProduct.tensorTensorTensorComm R (YauTwist R H α) (YauTwist R H α)
          (YauTwist R H α) (YauTwist R H α)).toLinearMap
          (yauComul R H α (of x) ⊗ₜ[R] yauComul R H α (of y)))
    have hΔα := CoalgHomClass.map_comp_comul_apply α.toCoalgEquiv.toCoalgHom (x * y)
    have hΔmul := Bialgebra.comul_mul (R := R) x y
    rw [yauComul_eq_map]
    change (TensorProduct.map _ _) (Coalgebra.comul (R := R) (α (x * y))) = _
    change (TensorProduct.map _ _)
        (Coalgebra.comul (R := R) (α.toCoalgEquiv.toCoalgHom (x * y))) = _
    rw [← hΔα, hΔmul]
    rw [yauComul_eq_map, yauComul_eq_map]
    generalize Coalgebra.comul (R := R) x = cx
    generalize Coalgebra.comul (R := R) y = cy
    induction cx using TensorProduct.inductionOn with
    | tmul x₁ x₂ =>
      induction cy using TensorProduct.inductionOn with
      | tmul y₁ y₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply,
          TensorProduct.tensorTensorTensorComm_tmul]
        change of (α.symm (α (x₁ * y₁))) ⊗ₜ[R] of (α.symm (α (x₂ * y₂))) =
          yauMul R H α (of (α.symm x₁) ⊗ₜ[R] of (α.symm y₁)) ⊗ₜ[R]
            yauMul R H α (of (α.symm x₂) ⊗ₜ[R] of (α.symm y₂))
        simp [yauMul_tmul, map_mul]
      | add u v hu hv =>
        simp only [mul_add, map_add, TensorProduct.tmul_add] at hu hv ⊢
        rw [hu, hv]
    | add u v hu hv =>
      simp only [add_mul, map_add, TensorProduct.add_tmul] at hu hv ⊢
      rw [hu, hv]
  comul_one := by
    rw [yauComul_eq_map, Bialgebra.comul_one]
    simp only [Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply]
    change of (α.symm 1) ⊗ₜ[R] of (α.symm 1) = of 1 ⊗ₜ[R] of 1
    rw [map_one]
  counit_hmul a b := by
    rcases a with ⟨x⟩; rcases b with ⟨y⟩
    change Coalgebra.counit (R := R) (α (x * y)) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y
    have hε := CoalgHomClass.counit_comp_apply α.toCoalgEquiv.toCoalgHom (x * y)
    change Coalgebra.counit (R := R) (α (x * y)) = Coalgebra.counit (x * y) at hε
    rw [hε, Bialgebra.counit_mul]
  counit_one := by
    change Coalgebra.counit (R := R) (1 : H) = 1
    exact Bialgebra.counit_one
  antipode := (linearEquiv R H α).symm.toLinearMap.comp
    ((HopfAlgebra.antipode R).comp (linearEquiv R H α).toLinearMap)
  antipode_twist := by
    apply LinearMap.ext
    intro ⟨x⟩
    change of (HopfAlgebra.antipode R (α x)) = of (α (HopfAlgebra.antipode R x))
    rw [BialgHomClass.map_antipode]
  mul_antipode_comul := by
    apply LinearMap.ext
    intro ⟨x⟩
    have h_ant := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) x
    change (yauMul R H α) ((TensorProduct.map _ LinearMap.id) (yauComul R H α (of x))) =
      Coalgebra.counit (R := R) x • of (1 : H)
    rw [yauComul_eq_map]
    have h_eq : ∀ cx : H ⊗[R] H,
        (yauMul R H α) ((TensorProduct.map
          ((linearEquiv R H α).symm.toLinearMap.comp
            ((HopfAlgebra.antipode R).comp (linearEquiv R H α).toLinearMap)) LinearMap.id)
          ((TensorProduct.map
            ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
            ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)) cx)) =
          of (LinearMap.mul' R H ((HopfAlgebra.antipode R).rTensor H cx)) := by
      intro cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          linearEquiv_symm_apply, linearEquiv_of, LinearMap.id_apply, yauMul_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply]
        change of (α (HopfAlgebra.antipode R (α.symm a) * α.symm b)) =
          of (HopfAlgebra.antipode R a * b)
        rw [← BialgHomClass.map_antipode α.symm a, ← map_mul α.symm]
        simp
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        rfl
    rw [h_eq, h_ant, Algebra.algebraMap_eq_smul_one]
    rfl
  mul_comul_antipode := by
    apply LinearMap.ext
    intro ⟨x⟩
    have h_ant := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) x
    change (yauMul R H α) ((TensorProduct.map LinearMap.id _) (yauComul R H α (of x))) =
      Coalgebra.counit (R := R) x • of (1 : H)
    rw [yauComul_eq_map]
    have h_eq : ∀ cx : H ⊗[R] H,
        (yauMul R H α) ((TensorProduct.map LinearMap.id
          ((linearEquiv R H α).symm.toLinearMap.comp
            ((HopfAlgebra.antipode R).comp (linearEquiv R H α).toLinearMap)))
          ((TensorProduct.map
            ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
            ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)) cx)) =
          of (LinearMap.mul' R H ((HopfAlgebra.antipode R).lTensor H cx)) := by
      intro cx
      induction cx using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          linearEquiv_symm_apply, linearEquiv_of, LinearMap.id_apply, yauMul_tmul,
          LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        change of (α (α.symm a * HopfAlgebra.antipode R (α.symm b))) =
          of (a * HopfAlgebra.antipode R b)
        rw [← BialgHomClass.map_antipode α.symm b, ← map_mul α.symm]
        simp
      | add u v hu hv =>
        simp only [map_add, hu, hv]
        rfl
    rw [h_eq, h_ant, Algebra.algebraMap_eq_smul_one]
    rfl

@[simp]
theorem hmul_of (x y : H) :
    hmul R (of x : YauTwist R H α) (of y) = of (α (x * y)) :=
  rfl

@[simp]
theorem one_eq : (one (R := R) (A := YauTwist R H α)) = of 1 := rfl

@[simp]
theorem comul_of (x : H) :
    comul (R := R) (of x : YauTwist R H α) =
      TensorProduct.map
        ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
        ((linearEquiv R H α).symm.toLinearMap.comp α.symm.toCoalgEquiv.toLinearMap)
        (Coalgebra.comul (R := R) x) :=
  rfl

@[simp]
theorem counit_of (x : H) :
    counit (R := R) (of x : YauTwist R H α) = Coalgebra.counit (R := R) x :=
  rfl

@[simp]
theorem antipode_of (x : H) :
    antipode (R := R) (of x : YauTwist R H α) = of (HopfAlgebra.antipode R x) :=
  rfl

end HopInst

end YauTwist

/-! ### 2. Yau-twisted group monoidal Hom-Hopf algebras -/

/-- The Yau-twisted group monoidal Hom-Hopf algebra `R[G]_φ` attached to a group `G` and an
automorphism `φ : G ≃* G`. -/
abbrev TwistedGroupAlgebra (R G : Type*) [CommRing R] [Group G] (φ : G ≃* G) : Type _ :=
  YauTwist R (MonoidAlgebra R G) (MonoidAlgebra.domCongrBialgEquiv R R φ)

namespace TwistedGroupAlgebra

section Instances

variable {R G : Type*} [CommRing R] [Group G] (φ : G ≃* G)

/-- Basis element `single φ g r` in `TwistedGroupAlgebra R G φ`. -/
noncomputable def single (g : G) (r : R) : TwistedGroupAlgebra R G φ :=
  YauTwist.of (MonoidAlgebra.single g r)

@[simp]
theorem twist_single (g : G) (r : R) :
    twist (R := R) (single φ g r) = single φ (φ g) r := by
  simp only [single, YauTwist.twist_of]
  exact congrArg YauTwist.of (MonoidAlgebra.domCongr_single (R := R) φ g r)

@[simp]
theorem twistInv_single (g : G) (r : R) :
    twistInv (R := R) (single φ g r) = single φ (φ.symm g) r := by
  simp only [single, YauTwist.twistInv_of]
  exact congrArg YauTwist.of (MonoidAlgebra.domCongr_single (R := R) φ.symm g r)

@[simp]
theorem hmul_single (g h : G) (r s : R) :
    hmul R (single φ g r) (single φ h s) = single φ (φ (g * h)) (r * s) := by
  simp only [single, YauTwist.hmul_of, MonoidAlgebra.single_mul_single]
  exact congrArg YauTwist.of (MonoidAlgebra.domCongr_single (R := R) φ (g * h) (r * s))

@[simp]
theorem antipode_single (g : G) (r : R) :
    antipode (R := R) (single φ g r) = single φ g⁻¹ r := by
  simp [single, MonoidAlgebra.antipode_single]

/-- The antipode on `TwistedGroupAlgebra R G φ` is involutive and hence bijective. -/
theorem antipode_bijective :
    Function.Bijective (antipode (R := R) (H := TwistedGroupAlgebra R G φ)) := by
  have hinv : Function.Involutive (antipode (R := R) (H := TwistedGroupAlgebra R G φ)) := by
    rintro ⟨x⟩
    change YauTwist.of (HopfAlgebra.antipode R (HopfAlgebra.antipode R x)) = YauTwist.of x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      simp only [YauTwist.ext_iff] at hu hv
      simp [map_add, hu, hv]
    | single g r => simp [MonoidAlgebra.antipode_single]
  exact hinv.bijective

/-- Whenever `φ` is nontrivial (`φ g ≠ g`), `TwistedGroupAlgebra R G φ` (for nontrivial `R`) is
genuinely non-associative. -/
theorem exists_hmul_hmul_ne_of_exists_apply_ne [Nontrivial R] (hφ : ∃ g : G, φ g ≠ g) :
    ∃ a b c : TwistedGroupAlgebra R G φ,
      hmul R (hmul R a b) c ≠ hmul R a (hmul R b c) := by
  rcases hφ with ⟨g, hg⟩
  refine ⟨single φ g 1, single φ 1 1, single φ 1 1, ?_⟩
  simp only [hmul_single, mul_one]
  intro heq
  have h0 := congrArg (fun x : TwistedGroupAlgebra R G φ ↦ x.val.coeff (φ (φ g))) heq
  have h1 : φ (φ g) ≠ φ g := fun h ↦ hg (φ.injective h)
  change (MonoidAlgebra.single (φ (φ g)) (1 : R)).coeff (φ (φ g)) =
    (MonoidAlgebra.single (φ (g * φ 1)) (1 : R)).coeff (φ (φ g)) at h0
  rw [map_one, mul_one, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1] at h0
  exact one_ne_zero h0

/-- Non-associativity witness on `Equiv.Perm (Fin 3)` twisted by transposition conjugation. -/
theorem exists_hmul_hmul_ne_permFinThree :
    ∃ a b c : TwistedGroupAlgebra ℚ (Equiv.Perm (Fin 3)) (MulAut.conj (Equiv.swap 0 1)),
      hmul ℚ (hmul ℚ a b) c ≠ hmul ℚ a (hmul ℚ b c) := by
  refine exists_hmul_hmul_ne_of_exists_apply_ne (R := ℚ) (MulAut.conj (Equiv.swap 0 1)) ?_
  refine ⟨Equiv.swap 1 2, ?_⟩
  intro h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
  revert h0
  decide

end Instances

end TwistedGroupAlgebra

/-! ### 3. Yau-twisted finite group function monoidal Hom-Hopf algebras -/

/-- The Yau-twisted finite group function monoidal Hom-Hopf algebra `Fun(G, R)_φ` attached to a
finite group `G` and group automorphism `φ : G ≃* G`. -/
abbrev TwistedGroupDual (R G : Type*) [CommRing R] [Group G] [Finite G] (φ : G ≃* G) : Type _ :=
  YauTwist R (TauCeti.ConstantGroup.coordinateRing R G)
    (TauCeti.ConvolutionDual.mapEquiv R (MonoidAlgebra.domCongrBialgEquiv R R φ.symm))

namespace TwistedGroupDual

section Instances

variable {R G : Type*} [CommRing R] [Group G] [Finite G] (φ : G ≃* G)

/-- Canonical `R`-linear equivalence identifying `TwistedGroupDual R G φ` with `G → R`. -/
noncomputable def funEquiv : TwistedGroupDual R G φ ≃ₗ[R] (G → R) :=
  (YauTwist.linearEquiv R _ _).trans (TauCeti.ConstantGroup.functionAlgEquiv R G).toLinearEquiv

/-- Indicator function `δ_g` in `TwistedGroupDual R G φ`. -/
noncomputable def delta (g : G) : TwistedGroupDual R G φ :=
  YauTwist.of (TauCeti.ConstantGroup.delta R G g)

@[simp]
theorem funEquiv_delta [DecidableEq G] (g : G) :
    funEquiv (R := R) φ (delta (R := R) φ g) = Pi.single g 1 := by
  change TauCeti.ConstantGroup.functionAlgEquiv R G (TauCeti.ConstantGroup.delta R G g) = _
  simp

@[simp]
theorem funEquiv_twist (x : TwistedGroupDual R G φ) (g : G) :
    funEquiv φ (twist (R := R) x) g = funEquiv φ x (φ.symm g) := by
  rcases x with ⟨f⟩
  change TauCeti.ConstantGroup.functionAlgEquiv R G
      (TauCeti.ConvolutionDual.mapEquiv R (MonoidAlgebra.domCongrBialgEquiv R R φ.symm) f) g =
    TauCeti.ConstantGroup.functionAlgEquiv R G f (φ.symm g)
  simp only [TauCeti.ConstantGroup.functionAlgEquiv_apply, TauCeti.ConvolutionDual.mapEquiv_apply,
    TauCeti.ConvolutionDual.map_apply_apply]
  exact congrArg f.ofConv (MonoidAlgebra.domCongr_single (R := R) φ.symm g 1)

@[simp]
theorem funEquiv_hmul (x y : TwistedGroupDual R G φ) (g : G) :
    funEquiv φ (hmul R x y) g = funEquiv φ x (φ.symm g) * funEquiv φ y (φ.symm g) := by
  rcases x with ⟨f₁⟩; rcases y with ⟨f₂⟩
  change TauCeti.ConstantGroup.functionAlgEquiv R G
      (TauCeti.ConvolutionDual.mapEquiv R (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)
        (f₁ * f₂)) g = _
  rw [map_mul, map_mul, Pi.mul_apply]
  exact congrArg₂ (· * ·) (funEquiv_twist φ (YauTwist.of f₁) g)
    (funEquiv_twist φ (YauTwist.of f₂) g)

theorem funEquiv_one (g : G) :
    funEquiv φ (one (R := R) (A := TwistedGroupDual R G φ)) g = 1 := by
  change TauCeti.ConstantGroup.functionAlgEquiv R G 1 g = 1
  simp

@[simp]
theorem funEquiv_of_one (g : G) :
    funEquiv φ (YauTwist.of (1 : TauCeti.ConstantGroup.coordinateRing R G)) g = 1 :=
  funEquiv_one φ g

@[simp]
theorem funEquiv_antipode (x : TwistedGroupDual R G φ) (g : G) :
    funEquiv φ (antipode (R := R) x) g = funEquiv φ x g⁻¹ := by
  rcases x with ⟨f⟩
  rw [show antipode (R := R) (YauTwist.of f : TwistedGroupDual R G φ) =
    YauTwist.of (HopfAlgebra.antipode R f) from rfl]
  change TauCeti.ConstantGroup.functionAlgEquiv R G (HopfAlgebra.antipode R f) g =
    TauCeti.ConstantGroup.functionAlgEquiv R G f g⁻¹
  exact TauCeti.ConstantGroup.antipode_apply R G f g

@[simp]
theorem counit_apply (x : TwistedGroupDual R G φ) :
    counit (R := R) x = funEquiv φ x 1 := by
  rcases x with ⟨f⟩
  change Coalgebra.counit (R := R) f = TauCeti.ConstantGroup.functionAlgEquiv R G f 1
  exact TauCeti.ConstantGroup.counit_apply R G f

/-- The antipode on `TwistedGroupDual R G φ` is involutive and hence bijective. -/
theorem antipode_bijective :
    Function.Bijective (antipode (R := R) (H := TwistedGroupDual R G φ)) := by
  have hinv : Function.Involutive (antipode (R := R) (H := TwistedGroupDual R G φ)) := by
    intro x
    apply (funEquiv φ).injective
    ext g
    simp
  exact hinv.bijective

/-- Non-associativity witness on
`TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) (MulAut.conj (swap 0 1))`. -/
theorem exists_hmul_hmul_ne_permFinThree :
    ∃ a b c : TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) (MulAut.conj (Equiv.swap 0 1)),
      hmul ℚ (hmul ℚ a b) c ≠ hmul ℚ a (hmul ℚ b c) := by
  let φ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) := MulAut.conj (Equiv.swap 0 1)
  refine ⟨delta φ (Equiv.swap 1 2), one (R := ℚ), one (R := ℚ), ?_⟩
  intro h
  have h0 := congrArg (fun x ↦ funEquiv φ x (φ (Equiv.swap 1 2))) h
  simp only [funEquiv_hmul, funEquiv_one, mul_one, funEquiv_delta,
    MulEquiv.symm_apply_apply] at h0
  have hne : φ.symm (Equiv.swap 1 2) ≠ Equiv.swap 1 2 := by
    intro heq
    have hpt := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) heq
    revert hpt
    decide
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
  exact one_ne_zero h0.symm

/-- Evaluating `comul` in `TwistedGroupDual R G φ` at `(g₁, g₂)` gives
`funEquiv φ u (φ g₁ * φ g₂)`. -/
theorem comul_eval (g₁ g₂ : G) (u : TwistedGroupDual R G φ) :
    (TensorProduct.lid R R).toLinearMap
        ((TensorProduct.map
          ((LinearMap.proj g₁).comp (funEquiv φ).toLinearMap)
          ((LinearMap.proj g₂).comp (funEquiv φ).toLinearMap))
          (comul (R := R) u)) =
      funEquiv φ u (φ g₁ * φ g₂) := by
  rcases u with ⟨f⟩
  have hΔ := TauCeti.ConstantGroup.comul_apply R G f (φ g₁) (φ g₂)
  change _ = TauCeti.ConstantGroup.functionAlgEquiv R G f (φ g₁ * φ g₂)
  rw [← hΔ]
  change _ = TauCeti.ConvolutionDual.dualDistribEquiv R _ (Coalgebra.comul f)
    (MonoidAlgebra.single (φ g₁) 1 ⊗ₜ[R] MonoidAlgebra.single (φ g₂) 1)
  rw [show (YauTwist.of f : TwistedGroupDual R G φ) = YauTwist.of f from rfl, YauTwist.comul_of]
  generalize Coalgebra.comul (R := R) f = cf
  induction cf using TensorProduct.inductionOn with
  | tmul u₁ u₂ =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      TensorProduct.lid_tmul, LinearMap.proj_apply, smul_eq_mul,
      TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply]
    have heval (v : TauCeti.ConstantGroup.coordinateRing R G) (g : G) :
        funEquiv φ (YauTwist.of ((TauCeti.ConvolutionDual.mapEquiv R
            (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)).symm v)) g =
          v.ofConv (MonoidAlgebra.single (φ g) 1) := by
      change TauCeti.ConstantGroup.functionAlgEquiv R G
          ((TauCeti.ConvolutionDual.mapEquiv R
            (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)).symm v) g =
        v.ofConv (MonoidAlgebra.single (φ g) 1)
      simp only [TauCeti.ConstantGroup.functionAlgEquiv_apply,
        TauCeti.ConvolutionDual.mapEquiv_symm, TauCeti.ConvolutionDual.mapEquiv_apply,
        TauCeti.ConvolutionDual.map_apply_apply]
      exact congrArg v.ofConv (MonoidAlgebra.domCongr_single (R := R) φ g 1)
    change funEquiv φ (YauTwist.of ((TauCeti.ConvolutionDual.mapEquiv R
          (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)).symm u₁)) g₁ *
        funEquiv φ (YauTwist.of ((TauCeti.ConvolutionDual.mapEquiv R
          (MonoidAlgebra.domCongrBialgEquiv R R φ.symm)).symm u₂)) g₂ =
      u₁.ofConv (MonoidAlgebra.single (φ g₁) 1) * u₂.ofConv (MonoidAlgebra.single (φ g₂) 1)
    rw [heval u₁ g₁, heval u₂ g₂]
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    rfl

/-- Non-cocommutativity witness on `TwistedGroupDual ℚ (Equiv.Perm (Fin 3))`. -/
theorem not_cocomm_permFinThree :
    ∃ x : TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) (MulAut.conj (Equiv.swap 0 1)),
      comul (R := ℚ) x ≠
        (TensorProduct.comm ℚ
          (TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) (MulAut.conj (Equiv.swap 0 1)))
          (TwistedGroupDual ℚ (Equiv.Perm (Fin 3))
            (MulAut.conj (Equiv.swap 0 1)))).toLinearMap (comul (R := ℚ) x) := by
  let φ : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) := MulAut.conj (Equiv.swap 0 1)
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨delta φ (φ a * φ b), ?_⟩
  intro h
  let P : TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ ⊗[ℚ]
      TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ →ₗ[ℚ] ℚ :=
    (TensorProduct.lid ℚ ℚ).toLinearMap.comp
      (TensorProduct.map ((LinearMap.proj a).comp (funEquiv φ).toLinearMap)
        ((LinearMap.proj b).comp (funEquiv φ).toLinearMap))
  have hP := congrArg P h
  have h_lhs : P (comul (R := ℚ) (delta φ (φ a * φ b))) = 1 := by
    rw [show P (comul (R := ℚ) (delta φ (φ a * φ b))) =
        funEquiv φ (delta φ (φ a * φ b)) (φ a * φ b) from comul_eval φ a b _]
    simp
  have h_comm :
      P ((TensorProduct.comm ℚ (TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ)
          (TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ)).toLinearMap
        (comul (R := ℚ) (delta φ (φ a * φ b)))) =
      funEquiv φ (delta φ (φ a * φ b)) (φ b * φ a) := by
    have h_eq :
        P.comp (TensorProduct.comm ℚ (TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ)
            (TwistedGroupDual ℚ (Equiv.Perm (Fin 3)) φ)).toLinearMap =
          (TensorProduct.lid ℚ ℚ).toLinearMap.comp
            (TensorProduct.map ((LinearMap.proj b).comp (funEquiv φ).toLinearMap)
              ((LinearMap.proj a).comp (funEquiv φ).toLinearMap)) := by
      apply TensorProduct.ext'
      intro u v
      simp [P, mul_comm]
    rw [← LinearMap.comp_apply, h_eq]
    exact comul_eval φ b a (delta φ (φ a * φ b))
  rw [h_lhs, h_comm, funEquiv_delta] at hP
  have hne : φ b * φ a ≠ φ a * φ b := by
    intro heq
    have hpt := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) heq
    revert hpt
    decide
  rw [Pi.single_eq_of_ne hne] at hP
  exact one_ne_zero hP

end Instances

end TwistedGroupDual

end MonoidalHom
