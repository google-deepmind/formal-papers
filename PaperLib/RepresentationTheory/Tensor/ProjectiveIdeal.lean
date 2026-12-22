module

public import PaperLib.RepresentationTheory.Induction.RelativeProjectivity
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.Regular

import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.RepresentationTheory.Finsupp
import TauCeti.RepresentationTheory.Induction.Projection

/-!
# Alperin–Benson Projective and Higman Relatively Projective Tensor Ideals

This module establishes the two-sided tensor-ideal closure theorems of modular representation
theory for arbitrary (possibly infinite) groups:

1. **Alperin–Benson projective group-algebra tensor ideal**: Hopf untwisting produces an explicit
   `k[G]`-linear equivalence `Representation.leftRegularTprodEquiv` between
   `((leftRegular k G).tprod σ).asModule` and the base change `k[G] ⊗[k] W`. Passing to direct
   summands of free `k[G]`-modules yields the typeclass instances
   `Representation.instProjectiveAsModuleTprodLeft` and
   `Representation.instProjectiveAsModuleTprodRight`: over any commutative semiring `k` and
   arbitrary group `G` (with no finiteness assumptions on `G`, `V`, or `W`), tensoring a
   `k[G]`-projective representation with any `k`-projective representation produces a
   `k[G]`-projective representation on both sides.
2. **Higman relatively projective two-sided tensor ideal**: using the Frobenius projection formula
   `TauCeti.indProjection`, `Rep.IsRelProjective.tensorRight`, `Rep.IsRelProjective.tensorLeft`,
   and `Rep.IsRelProjective.tensor_and` show that for any commutative ring `k`, arbitrary group
   `G`, subgroup `H ≤ G`, and companion object `N : Rep k G` (with no projectivity or finiteness
   assumptions on `N` or `H`), tensoring with a relatively `H`-projective object remains relatively
   `H`-projective on both sides.
3. **Modular tensor separation over `ZMod 2`**: on `G = Multiplicative (ZMod 2)` at `H = ⊥`,
   `Rep.leftRegular ⊗ Rep.trivial` is relatively `⊥`-projective of dimension `2`
   (`Rep.isRelProjective_bot_leftRegular_tensor_trivial_zmod_two`,
   `Rep.finrank_leftRegular_tensor_trivial_zmod_two`), whereas `Rep.trivial ⊗ Rep.trivial` is
   nontrivial and not relatively `⊥`-projective
   (`Rep.nontrivial_leftRegular_tensor_trivial_zmod_two`,
   `Rep.trivialTensorTrivialIsoZModTwo`,
   `Rep.not_isRelProjective_bot_trivial_tensor_trivial_zmod_two`,
   `Rep.nontrivial_trivial_tensor_trivial_zmod_two`).

## Main declarations

- `Representation.leftRegularTprodEquiv`, `Representation.instProjectiveAsModuleTprodLeft`,
  `Representation.instProjectiveAsModuleTprodRight`
- `Rep.IsRelProjective.tensorRight`, `Rep.IsRelProjective.tensorLeft`,
  `Rep.IsRelProjective.tensor_and`
- `Rep.isRelProjective_bot_leftRegular_tensor_trivial_zmod_two`,
  `Rep.finrank_leftRegular_tensor_trivial_zmod_two`,
  `Rep.nontrivial_leftRegular_tensor_trivial_zmod_two`,
  `Rep.trivialTensorTrivialIsoZModTwo`,
  `Rep.not_isRelProjective_bot_trivial_tensor_trivial_zmod_two`,
  `Rep.nontrivial_trivial_tensor_trivial_zmod_two`
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct

/-! ### Alperin–Benson projective group-algebra tensor ideal -/

namespace Representation

section ProjectiveIdeal

universe u v w x

variable {k : Type u} {G : Type v} {V : Type w} {W : Type x}
  [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- Canonical `k[G]`-linear equivalence between the diagonal tensor representation
`((leftRegular k G).tprod σ).asModule` and the base-change `k[G]`-module `k[G] ⊗[k] W`, sending
`single g r ⊗ₜ w` to `single g r ⊗ₜ σ g⁻¹ w` with no finiteness assumptions on `G` or `W`. -/
noncomputable def leftRegularTprodEquiv (σ : Representation k G W) :
    ((leftRegular k G).tprod σ).asModule ≃ₗ[k[G]] k[G] ⊗[k] W :=
  let eTriv : ((leftRegular k G).tprod (trivial k G W)).Equiv (ofModule' (k[G] ⊗[k] W)) :=
    .mk (LinearEquiv.refl k _) fun g ↦ by
      ext a w
      simp [TauCeti.Representation.ofModule'_apply, TensorProduct.smul_tmul']
  (TauCeti.Representation.asModuleLinearEquivOfEquiv
    ((leftRegularTensorEquivTrivial σ).trans eTriv)).trans
    (TauCeti.Representation.ofModule'AsModuleEquiv _)

/-- Forward formula for `Representation.leftRegularTprodEquiv` on a pure tensor
`MonoidAlgebra.single g r ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem leftRegularTprodEquiv_apply_single_tmul (σ : Representation k G W)
    (g : G) (r : k) (w : W) :
    leftRegularTprodEquiv σ (MonoidAlgebra.single g r ⊗ₜ[k] w) =
      MonoidAlgebra.single g r ⊗ₜ[k] σ g⁻¹ w := by
  change leftRegularTprodEquiv σ
      (((leftRegular k G).tprod σ).asModuleEquiv.symm
        (MonoidAlgebra.single g r ⊗ₜ[k] w)) = _
  rw [leftRegularTprodEquiv, LinearEquiv.trans_apply,
    TauCeti.Representation.ofModule'AsModuleEquiv_apply,
    TauCeti.Representation.asModuleLinearEquivOfEquiv_apply,
    LinearEquiv.apply_symm_apply, Equiv.trans_apply, Equiv.mk_apply,
    LinearEquiv.refl_apply, leftRegularTensorEquivTrivial_apply_single_tmul,
    asModuleEquiv_symm_apply]

/-- Inverse formula for `Representation.leftRegularTprodEquiv` on a pure tensor
`MonoidAlgebra.single g r ⊗ₜ[k] w`. -/
@[simp, grind =]
theorem leftRegularTprodEquiv_symm_apply_single_tmul (σ : Representation k G W)
    (g : G) (r : k) (w : W) :
    (leftRegularTprodEquiv σ).symm (MonoidAlgebra.single g r ⊗ₜ[k] w) =
      MonoidAlgebra.single g r ⊗ₜ[k] σ g w := by
  apply (leftRegularTprodEquiv σ).injective
  rw [LinearEquiv.apply_symm_apply, leftRegularTprodEquiv_apply_single_tmul,
    inv_self_apply]

/-- **Alperin–Benson projective tensor-ideal theorem (left factor)**: over any commutative semiring
`k` and arbitrary group `G` (with no finiteness assumptions on `G`, `V`, or `W`), tensoring a
`k[G]`-projective representation `ρ` on the right with any `k`-projective representation `σ` yields
a `k[G]`-projective representation `(ρ.tprod σ).asModule`. -/
instance instProjectiveAsModuleTprodLeft (ρ : Representation k G V) (σ : Representation k G W)
    [Module.Projective k[G] ρ.asModule] [Module.Projective k W] :
    Module.Projective k[G] (ρ.tprod σ).asModule := by
  classical
  have : Module.Projective k[G] ((leftRegular k G).tprod σ).asModule :=
    Module.Projective.of_equiv (leftRegularTprodEquiv σ).symm
  have : Module.Projective k[G] (((leftRegular k G).tprod σ).finsupp ρ.asModule).asModule :=
    Module.Projective.of_equiv
      ((((leftRegular k G).tprod σ).finsuppAsModuleEquiv ρ.asModule).trans
        (finsuppLequivDFinsupp k[G])).symm
  have : Module.Projective k[G] ((free k G ρ.asModule).tprod σ).asModule :=
    Module.Projective.of_equiv
      (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (finsuppTensorLeft (leftRegular k G) σ ρ.asModule)).symm
  obtain ⟨sρ, hsρ⟩ := Module.projective_def'.mp ‹Module.Projective k[G] ρ.asModule›
  let eFree := finsuppLEquivFreeAsModule k G ρ.asModule
  let iρ := (IntertwiningMap.equivLinearMapAsModule ρ (free k G ρ.asModule)).symm
    (eFree.toLinearMap ∘ₗ sρ)
  let pρ := (IntertwiningMap.equivLinearMapAsModule (free k G ρ.asModule) ρ).symm
    (Finsupp.linearCombination k[G] id ∘ₗ eFree.symm.toLinearMap)
  have hpρ : pρ.comp iρ = .id ρ := by
    apply IntertwiningMap.ext
    ext v
    have hv := LinearMap.congr_fun hsρ (ρ.asModuleEquiv.symm v)
    change ((IntertwiningMap.equivLinearMapAsModule (free k G ρ.asModule) ρ).symm
      (Finsupp.linearCombination k[G] id ∘ₗ eFree.symm.toLinearMap)) (iρ v) = v
    rw [IntertwiningMap.equivLinearMapAsModule_symm_apply]
    have hiρ : (free k G ρ.asModule).asModuleEquiv.symm (iρ v) =
        eFree (sρ (ρ.asModuleEquiv.symm v)) :=
      (free k G ρ.asModule).asModuleEquiv.symm_apply_apply _
    rw [hiρ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eFree.symm_apply_apply]
    exact (congrArg ρ.asModuleEquiv hv).trans (ρ.asModuleEquiv.apply_symm_apply v)
  let iR := IntertwiningMap.rTensor σ iρ
  let pR := IntertwiningMap.rTensor σ pρ
  have hpR : (IntertwiningMap.equivLinearMapAsModule _ _ pR).comp
      (IntertwiningMap.equivLinearMapAsModule _ _ iR) = LinearMap.id := by
    have hcomp : pR.comp iR = .id _ :=
      IntertwiningMap.ext <| TensorProduct.ext' fun v w ↦
        congrArg (· ⊗ₜ[k] w) (congr($hpρ v))
    ext z
    exact congr($hcomp ((ρ.tprod σ).asModuleEquiv z))
  exact Module.Projective.of_split
    (IntertwiningMap.equivLinearMapAsModule _ _ iR)
    (IntertwiningMap.equivLinearMapAsModule _ _ pR) hpR

/-- **Alperin–Benson projective tensor-ideal theorem (right factor)**: over any commutative
semiring `k` and arbitrary group `G` (with no finiteness assumptions on `G`, `V`, or `W`),
tensoring any `k`-projective representation `σ` on the right with a `k[G]`-projective
representation `ρ` yields a `k[G]`-projective representation `(σ.tprod ρ).asModule`. -/
instance instProjectiveAsModuleTprodRight (ρ : Representation k G V) (σ : Representation k G W)
    [Module.Projective k[G] ρ.asModule] [Module.Projective k W] :
    Module.Projective k[G] (σ.tprod ρ).asModule :=
  Module.Projective.of_equiv
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (TensorProduct.comm ρ σ))

end ProjectiveIdeal

end Representation

/-! ### Higman relatively projective two-sided tensor ideal -/

namespace Rep

section RelProjectiveIdeal

universe u

variable {k : Type u} {G : Type u} [CommRing k] [Group G]

/-- **Relative projectivity right tensor-ideal theorem**: for an arbitrary group `G`, subgroup
`H ≤ G`, and objects `M, N : Rep.{u} k G` (with no projectivity or finiteness hypotheses on `N` or
`H`), if `M` is relatively `H`-projective then `(M ⊗ N : Rep k G)` is relatively `H`-projective. -/
theorem IsRelProjective.tensorRight {H : Subgroup G} {M : Rep.{u} k G}
    (hM : M.IsRelProjective H) (N : Rep.{u} k G) :
    (M ⊗ N : Rep.{u} k G).IsRelProjective H := by
  obtain ⟨σ, hσ⟩ := hM
  let ε : Rep.ind H.subtype (Rep.res H.subtype M) ⟶ M :=
    (Rep.indResAdjunction k H.subtype).counit.app M
  have hret : (σ ▷ N) ≫ (ε ▷ N) = 𝟙 (M ⊗ N : Rep.{u} k G) := by
    rw [← comp_whiskerRight, hσ, id_whiskerRight]
  have hInd : (Rep.ind H.subtype (Rep.res H.subtype M) ⊗ N : Rep.{u} k G).IsRelProjective H :=
    (isRelProjective_ind H
      (Rep.res H.subtype M ⊗ Rep.res H.subtype N : Rep.{u} k H)).of_iso
      (TauCeti.indProjection H.subtype (Rep.res H.subtype M) N)
  exact hInd.of_retract (σ ▷ N) (ε ▷ N) hret

/-- **Relative projectivity left tensor-ideal theorem**: for an arbitrary group `G`, subgroup
`H ≤ G`, and objects `M, N : Rep.{u} k G` (with no projectivity or finiteness hypotheses on `M` or
`H`), if `N` is relatively `H`-projective then `(M ⊗ N : Rep k G)` is relatively `H`-projective. -/
theorem IsRelProjective.tensorLeft {H : Subgroup G} (M : Rep.{u} k G) {N : Rep.{u} k G}
    (hN : N.IsRelProjective H) :
    (M ⊗ N : Rep.{u} k G).IsRelProjective H :=
  (hN.tensorRight M).of_iso (β_ N M)

/-- **Simultaneous relative projectivity of tensor products**: if `M` is relatively `H`-projective
and `N` is relatively `K`-projective in `Rep.{u} k G`, then `(M ⊗ N : Rep k G)` is simultaneously
relatively `H`-projective and relatively `K`-projective. -/
theorem IsRelProjective.tensor_and {H K : Subgroup G} {M N : Rep.{u} k G}
    (hM : M.IsRelProjective H) (hN : N.IsRelProjective K) :
    (M ⊗ N : Rep.{u} k G).IsRelProjective H ∧ (M ⊗ N : Rep.{u} k G).IsRelProjective K :=
  ⟨hM.tensorRight N, hN.tensorLeft M⟩

end RelProjectiveIdeal

/-! ### Modular tensor separation over `ZMod 2` -/

section ModularTensorSeparation

/-- Positive modular tensor separation witness over `ZMod 2`: on `G = Multiplicative (ZMod 2)` at
`H = ⊥`, the tensor product of the regular representation with the trivial representation is
relatively `⊥`-projective. -/
theorem isRelProjective_bot_leftRegular_tensor_trivial_zmod_two :
    (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)) ⊗
      Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
        Rep (ZMod 2) (Multiplicative (ZMod 2))).IsRelProjective ⊥ :=
  isRelProjective_bot_leftRegular_zmod_two.tensorRight _

/-- Over `ZMod 2` and `G = Multiplicative (ZMod 2)`, the tensor product of `Rep.leftRegular` with
the one-dimensional trivial representation has dimension `2`. -/
theorem finrank_leftRegular_tensor_trivial_zmod_two :
    Module.finrank (ZMod 2)
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)) ⊗
        Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
          Rep (ZMod 2) (Multiplicative (ZMod 2))).V = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L := Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))
  change Module.finrank (ZMod 2) (L.V ⊗[ZMod 2] ZMod 2) = 2
  rw [Module.finrank_tensorProduct, Module.finrank_self, mul_one]
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) (ZMod 2)),
    Fintype.card_multiplicative, ZMod.card]

/-- Over `ZMod 2` and `G = Multiplicative (ZMod 2)`, the tensor product of `Rep.leftRegular` with
the one-dimensional trivial representation is nontrivial. -/
theorem nontrivial_leftRegular_tensor_trivial_zmod_two :
    Nontrivial
      (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)) ⊗
        Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
          Rep (ZMod 2) (Multiplicative (ZMod 2))).V :=
  Module.nontrivial_of_finrank_pos (R := ZMod 2)
    (by rw [finrank_leftRegular_tensor_trivial_zmod_two]; omega)

/-- Canonical isomorphism `T ⊗ T ≅ T` for the one-dimensional trivial `ZMod 2`-representation of
`Multiplicative (ZMod 2)`. -/
noncomputable def trivialTensorTrivialIsoZModTwo :
    (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) ⊗
      Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
        Rep (ZMod 2) (Multiplicative (ZMod 2))) ≅
      Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :=
  Rep.mkIso (Representation.TensorProduct.rid (ZMod 2) _)

/-- Negative modular tensor separation witness over `ZMod 2`: on `G = Multiplicative (ZMod 2)` at
`H = ⊥`, the tensor square of the one-dimensional trivial representation is not relatively
`⊥`-projective. -/
theorem not_isRelProjective_bot_trivial_tensor_trivial_zmod_two :
    ¬ (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) ⊗
        Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
          Rep (ZMod 2) (Multiplicative (ZMod 2))).IsRelProjective ⊥ := by
  rw [isRelProjective_congr trivialTensorTrivialIsoZModTwo]
  exact not_isRelProjective_bot_trivial_zmod_two

/-- Over `ZMod 2` and `G = Multiplicative (ZMod 2)`, the tensor square of the one-dimensional
trivial representation is nontrivial. -/
theorem nontrivial_trivial_tensor_trivial_zmod_two :
    Nontrivial
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) ⊗
        Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2) :
          Rep (ZMod 2) (Multiplicative (ZMod 2))).V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)
  have hfin : Module.finrank (ZMod 2) (T ⊗ T : Rep (ZMod 2) (Multiplicative (ZMod 2))).V = 1 := by
    change Module.finrank (ZMod 2) (ZMod 2 ⊗[ZMod 2] ZMod 2) = 1
    rw [Module.finrank_tensorProduct, Module.finrank_self]
  exact Module.nontrivial_of_finrank_pos (R := ZMod 2) (by rw [hfin]; omega)

end ModularTensorSeparation

end Rep
