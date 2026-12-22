module

public import PaperLib.LinearAlgebra.TensorAlgebra.Conjugation
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.HopfAlgebra.Basic

import Mathlib.LinearAlgebra.TensorPower.Pairing
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Cocommutative Primitive Bialgebra and Hopf Algebra on `TensorAlgebra`

Given a commutative semiring `R` and `R`-modules `M` and `N`, this module constructs the
cocommutative primitive bialgebra and Hopf algebra structures on `TensorAlgebra R M`:

- Over `[CommSemiring R] [AddCommMonoid M] [Module R M]`, `TensorAlgebra.instBialgebra` equips
  `TensorAlgebra R M` with the cocommutative (`TensorAlgebra.instIsCocomm`) primitive bialgebra
  structure sending `ι R x` to `ι R x ⊗ₜ 1 + 1 ⊗ₜ ι R x` with counit `algebraMapInv`; every
  generator `ι R x` is primitive (`TensorAlgebra.isPrimitiveElem_ι`), and linear maps and
  equivalences lift functorially to `TensorAlgebra.mapBialgHom` and `TensorAlgebra.mapBialgEquiv`.
- Over `[CommRing R] [AddCommGroup M] [Module R M]`, `TensorAlgebra.instHopfAlgebra` upgrades
  `TensorAlgebra R M` to a cocommutative Hopf algebra with antipode `TensorAlgebra.antipode`.
  Concrete integer witnesses on `TensorAlgebra ℤ (Fin 2 → ℤ)` verify non-commutativity and
  nontriviality of `HopfAlgebra.antipode`.

## Main declarations

- `TensorAlgebra.instBialgebra`, `TensorAlgebra.comul_ι`, `TensorAlgebra.counit_ι`,
  `TensorAlgebra.counitAlgHom_eq`, `TensorAlgebra.counit_eq_algebraMapInv`,
  `TensorAlgebra.isPrimitiveElem_ι`, `TensorAlgebra.instIsCocomm`: cocommutative primitive
  bialgebra structure on `TensorAlgebra R M`.
- `TensorAlgebra.mapBialgHom`, `TensorAlgebra.mapBialgEquiv`: functorial bialgebra homomorphisms
  and equivalences on tensor algebras.
- `TensorAlgebra.instHopfAlgebra`, `TensorAlgebra.hopfAlgebraAntipode_eq`,
  `TensorAlgebra.exists_mul_ne_comm_and_hopfAntipode_ne_self_int`: Hopf algebra structure on
  `TensorAlgebra R M` with signed word-reversal antipode and integer non-commutativity witness.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorAlgebra

section Bialgebra

section SingleModule

variable (R : Type*) [CommSemiring R] (M : Type*) [AddCommMonoid M] [Module R M]

variable {R M} in
/-- The augmentation algebra homomorphism `TensorAlgebra.algebraMapInv` vanishes on generators
`ι R x`. -/
@[simp, grind =]
theorem algebraMapInv_ι (x : M) :
    algebraMapInv (ι R x) = 0 :=
  lift_ι_apply (0 : M →ₗ[R] R) x

/-- The canonical cocommutative `R`-bialgebra structure on `TensorAlgebra R M` in which every
generator `ι R x` is primitive (`Δ(ι x) = ι x ⊗ 1 + 1 ⊗ ι x`, `ε(ι x) = 0`). -/
noncomputable instance instBialgebra : Bialgebra R (TensorAlgebra R M) :=
  .ofAlgHom
    (lift R <|
      (TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M)).flip 1 ∘ₗ ι R +
        TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M) 1 ∘ₗ ι R)
    algebraMapInv
    (by
      ext x
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by ext x; simp)
    (by ext x; simp)

variable {R M}

/-- Primitive comultiplication on a generator `ι R x` of `TensorAlgebra R M`. -/
@[simp, grind =]
theorem comul_ι (x : M) :
    Coalgebra.comul (R := R) (ι R x) = ι R x ⊗ₜ[R] 1 + 1 ⊗ₜ[R] ι R x :=
  lift_ι_apply
    ((TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M)).flip 1 ∘ₗ ι R +
      TensorProduct.mk R (TensorAlgebra R M) (TensorAlgebra R M) 1 ∘ₗ ι R)
    x

/-- Primitive counit on a generator `ι R x` of `TensorAlgebra R M`. -/
@[simp, grind =]
theorem counit_ι (x : M) :
    Coalgebra.counit (R := R) (ι R x) = 0 :=
  algebraMapInv_ι x

/-- The counit algebra homomorphism of `TensorAlgebra R M` is `TensorAlgebra.algebraMapInv`. -/
@[simp]
theorem counitAlgHom_eq :
    Bialgebra.counitAlgHom R (TensorAlgebra R M) = algebraMapInv :=
  rfl

/-- Applying `Coalgebra.counit` on `TensorAlgebra R M` agrees with `TensorAlgebra.algebraMapInv`. -/
theorem counit_eq_algebraMapInv (x : TensorAlgebra R M) :
    Coalgebra.counit (R := R) x = algebraMapInv x :=
  rfl

/-- Every generator `ι R x` (`x : M`) is a primitive element of `TensorAlgebra R M`. -/
theorem isPrimitiveElem_ι (x : M) : Bialgebra.IsPrimitiveElem R (ι R x) where
  counit_eq_zero := counit_ι x
  comul_eq_tmul_add_tmul := (comul_ι x).trans (add_comm _ _)

variable (R M) in
/-- The primitive bialgebra structure on `TensorAlgebra R M` is cocommutative. -/
instance instIsCocomm : Coalgebra.IsCocomm R (TensorAlgebra R M) where
  comm_comp_comul := by
    have h :
        (Algebra.TensorProduct.comm R (TensorAlgebra R M) (TensorAlgebra R M)).toAlgHom.comp
            (Bialgebra.comulAlgHom R (TensorAlgebra R M)) =
          Bialgebra.comulAlgHom R (TensorAlgebra R M) := by
      ext x
      simp
      abel
    congrm ($h).toLinearMap

end SingleModule

section Functoriality

section TwoModules

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Functorial `R`-bialgebra homomorphism `TensorAlgebra R M →ₐc[R] TensorAlgebra R N` induced by
an `R`-linear map `f : M →ₗ[R] N`. -/
noncomputable def mapBialgHom (f : M →ₗ[R] N) :
    TensorAlgebra R M →ₐc[R] TensorAlgebra R N :=
  BialgHom.ofAlgHom (map f)
    (by ext x; simp)
    (by ext x; simp)

/-- Definitional construction of `TensorAlgebra.mapBialgHom` from `TensorAlgebra.map`. -/
theorem mapBialgHom_def (f : M →ₗ[R] N) :
    mapBialgHom f =
      BialgHom.ofAlgHom (map f) (by ext x; simp) (by ext x; simp) :=
  rfl

/-- The underlying `R`-algebra homomorphism of `TensorAlgebra.mapBialgHom f` is
`TensorAlgebra.map f`. -/
@[simp]
theorem mapBialgHom_toAlgHom (f : M →ₗ[R] N) :
    (mapBialgHom f : TensorAlgebra R M →ₐ[R] TensorAlgebra R N) = map f :=
  rfl

/-- Pointwise evaluation of `TensorAlgebra.mapBialgHom f` agrees with `TensorAlgebra.map f`. -/
@[simp, grind =]
theorem mapBialgHom_apply (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    mapBialgHom f x = map f x :=
  rfl

/-- `TensorAlgebra.mapBialgHom f` acts as `f` on canonical generators `ι R m`. -/
@[grind =]
theorem mapBialgHom_ι (f : M →ₗ[R] N) (m : M) :
    mapBialgHom f (ι R m) = ι R (f m) :=
  map_apply_ι f m

/-- Functorial `R`-bialgebra equivalence `TensorAlgebra R M ≃ₐc[R] TensorAlgebra R N` induced by
an `R`-linear equivalence `e : M ≃ₗ[R] N`. -/
noncomputable def mapBialgEquiv (e : M ≃ₗ[R] N) :
    TensorAlgebra R M ≃ₐc[R] TensorAlgebra R N :=
  BialgEquiv.ofBialgHom (mapBialgHom e.toLinearMap) (mapBialgHom e.symm.toLinearMap)
    (BialgHom.coe_toAlgHom_injective <| by
      rw [BialgHom.comp_toAlgHom, mapBialgHom_toAlgHom, mapBialgHom_toAlgHom, map_comp_map]
      simp)
    (BialgHom.coe_toAlgHom_injective <| by
      rw [BialgHom.comp_toAlgHom, mapBialgHom_toAlgHom, mapBialgHom_toAlgHom, map_comp_map]
      simp)

/-- Definitional underlying bialgebra homomorphism of `TensorAlgebra.mapBialgEquiv`. -/
@[simp]
theorem mapBialgEquiv_toBialgHom (e : M ≃ₗ[R] N) :
    (mapBialgEquiv e).toBialgHom =
      mapBialgHom e.toLinearMap :=
  rfl

/-- The underlying `R`-algebra equivalence of `TensorAlgebra.mapBialgEquiv e` is
`TensorAlgebra.mapEquiv e`. -/
@[simp]
theorem mapBialgEquiv_toAlgEquiv (e : M ≃ₗ[R] N) :
    (mapBialgEquiv e : TensorAlgebra R M ≃ₐ[R] TensorAlgebra R N) = mapEquiv e := by
  ext x
  rfl

/-- Pointwise evaluation of `TensorAlgebra.mapBialgEquiv e` agrees with
`TensorAlgebra.map e.toLinearMap`. -/
@[simp, grind =]
theorem mapBialgEquiv_apply (e : M ≃ₗ[R] N) (x : TensorAlgebra R M) :
    mapBialgEquiv e x = map e.toLinearMap x :=
  rfl

/-- Pointwise evaluation of `(TensorAlgebra.mapBialgEquiv e).symm` agrees with
`TensorAlgebra.map e.symm.toLinearMap`. -/
@[simp, grind =]
theorem mapBialgEquiv_symm_apply (e : M ≃ₗ[R] N) (y : TensorAlgebra R N) :
    (mapBialgEquiv e).symm y = map e.symm.toLinearMap y :=
  rfl

/-- The inverse bialgebra equivalence `(TensorAlgebra.mapBialgEquiv e).symm` equals
`TensorAlgebra.mapBialgEquiv e.symm`. -/
@[simp]
theorem mapBialgEquiv_symm (e : M ≃ₗ[R] N) :
    (TensorAlgebra.mapBialgEquiv e).symm = TensorAlgebra.mapBialgEquiv e.symm :=
  rfl

end TwoModules

section IdentityAndComp

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- `TensorAlgebra.mapBialgHom` sends the identity linear map to the identity bialgebra
homomorphism. -/
@[simp]
theorem mapBialgHom_id :
    mapBialgHom (LinearMap.id : M →ₗ[R] M) = BialgHom.id R (TensorAlgebra R M) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [mapBialgHom_toAlgHom, map_id, BialgHom.id_toAlgHom]

/-- `TensorAlgebra.mapBialgHom` is covariant with respect to composition of linear maps. -/
@[simp]
theorem mapBialgHom_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    mapBialgHom (g.comp f) = (mapBialgHom g).comp (mapBialgHom f) := by
  apply BialgHom.coe_toAlgHom_injective
  rw [mapBialgHom_toAlgHom, BialgHom.comp_toAlgHom, mapBialgHom_toAlgHom, mapBialgHom_toAlgHom,
    map_comp_map]

/-- `TensorAlgebra.mapBialgEquiv` sends the identity linear equivalence to `BialgEquiv.refl`. -/
@[simp]
theorem mapBialgEquiv_refl :
    mapBialgEquiv (LinearEquiv.refl R M) = BialgEquiv.refl R (TensorAlgebra R M) := by
  ext x
  exact AlgHom.congr_fun map_id x

/-- `TensorAlgebra.mapBialgEquiv` respects composition of linear equivalences. -/
@[simp]
theorem mapBialgEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapBialgEquiv (e₁.trans e₂) = (mapBialgEquiv e₁).trans (mapBialgEquiv e₂) := by
  ext x
  exact (map_map e₁.toLinearMap e₂.toLinearMap x).symm

end IdentityAndComp

end Functoriality

end Bialgebra

section HopfAlgebra

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, `TensorAlgebra R M` is a cocommutative `R`-Hopf algebra whose
antipode is the signed word-reversal anti-automorphism `TensorAlgebra.antipode`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (TensorAlgebra R M) :=
  HopfAlgebra.ofConvInverse (antipode (R := R) (M := M))
    (by
      rw [antipode_def]
      exact HopfAlgebra.convMul_id_eq_one_of_adjoin_eq_top
        (antipodeOp (R := R) (M := M)) adjoin_range_ι <| by
          rintro _ ⟨x, rfl⟩
          simp [comul_ι])
    (by
      rw [antipode_def]
      exact HopfAlgebra.id_convMul_eq_one_of_adjoin_eq_top
        (antipodeOp (R := R) (M := M)) adjoin_range_ι <| by
          rintro _ ⟨x, rfl⟩
          simp [comul_ι])

variable {R M}

/-- The Hopf algebra antipode on `TensorAlgebra R M` coincides with `TensorAlgebra.antipode`. -/
@[simp]
theorem hopfAlgebraAntipode_eq :
    HopfAlgebra.antipode R (A := TensorAlgebra R M) = antipode :=
  rfl

/-- Concrete non-commutativity and non-vacuity witness on the cocommutative Hopf algebra
`TensorAlgebra ℤ (Fin 2 → ℤ)`: there exist primitive elements `x, y` and `z = x * y` such that
`x * y ≠ y * x` and `HopfAlgebra.antipode ℤ z ≠ z`. -/
theorem exists_mul_ne_comm_and_hopfAntipode_ne_self_int :
    ∃ x y z : TensorAlgebra ℤ (Fin 2 → ℤ),
      Bialgebra.IsPrimitiveElem ℤ x ∧
        Bialgebra.IsPrimitiveElem ℤ y ∧
        x * y ≠ y * x ∧
        HopfAlgebra.antipode ℤ z ≠ z := by
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0
  have hne : (ι ℤ e₀ * ι ℤ e₁ : TensorAlgebra ℤ (Fin 2 → ℤ)) ≠ ι ℤ e₁ * ι ℤ e₀ := by
    intro hcomm
    have hproj := congrArg (fun u ↦ tensorPowerProjection 2 u) hcomm
    have hp01 :
        tensorPowerProjection 2 (ι ℤ e₀ * ι ℤ e₁ : TensorAlgebra ℤ (Fin 2 → ℤ)) =
          PiTensorProduct.tprod ℤ ![e₀, e₁] := by
      have ht : tprod ℤ (Fin 2 → ℤ) 2 ![e₀, e₁] = ι ℤ e₀ * ι ℤ e₁ := by
        simp [tprod_apply]
      rw [← ht, tensorPowerProjection_tprod_self]
    have hp10 :
        tensorPowerProjection 2 (ι ℤ e₁ * ι ℤ e₀ : TensorAlgebra ℤ (Fin 2 → ℤ)) =
          PiTensorProduct.tprod ℤ ![e₁, e₀] := by
      have ht : tprod ℤ (Fin 2 → ℤ) 2 ![e₁, e₀] = ι ℤ e₁ * ι ℤ e₀ := by
        simp [tprod_apply]
      rw [← ht, tensorPowerProjection_tprod_self]
    rw [hp01, hp10] at hproj
    let φ₀ : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 0
    let φ₁ : Module.Dual ℤ (Fin 2 → ℤ) := LinearMap.proj 1
    have heval := congrArg
      (TensorPower.pairingDual ℤ (Fin 2 → ℤ) 2 (PiTensorProduct.tprod ℤ ![φ₀, φ₁])) hproj
    rw [TensorPower.pairingDual_tprod_tprod, TensorPower.pairingDual_tprod_tprod,
      Fin.prod_univ_two, Fin.prod_univ_two] at heval
    simp [φ₀, φ₁, e₀, e₁] at heval
  refine ⟨ι ℤ e₀, ι ℤ e₁, ι ℤ e₀ * ι ℤ e₁, isPrimitiveElem_ι e₀, isPrimitiveElem_ι e₁, hne, ?_⟩
  rw [hopfAlgebraAntipode_eq, antipode_mul, antipode_ι, antipode_ι, neg_mul_neg]
  exact hne.symm

end HopfAlgebra

end TensorAlgebra
