module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.Algebra.Category.FGModuleCat.Rigid
public import TauCeti.Data.ZMod.MonoidHomEquiv
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Induction.Restriction
public import TauCeti.RepresentationTheory.Rep.Dual
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Contragredient Induction–Coinduction Duality and Linear Character Twists

This module develops universal contragredient duality between induced and coinduced group
representations, self-duality predicates and their finite-index induction permanence in `Rep` and
`FDRep`, categorical linear-character twists and their commutation with induction and class-function
induction, and concrete separation witnesses over `ℂ` on the cyclic group of order `3`.

## Main declarations

* `Representation.dualIndEquivCoindDual`: universal `H`-equivariant `k`-linear equivalence
  `(ρ.ind φ).dual.Equiv (ρ.dual.coind φ)` for an arbitrary group homomorphism `φ : G →* H` over a
  commutative ring `k`.
* `Rep.dualIndIsoCoindDual` and `Rep.dualIndIsoCoindDual_naturality`: bundled isomorphism
  `(Rep.ind φ A).dual ≅ Rep.coind φ A.dual` in `Rep k H`, natural in `A`.
* `Rep.IsSelfDual` and `FDRep.IsSelfDual`: contragredient self-duality predicates on `Rep k G` and
  `FDRep k G`, bridged in `FDRep k G` to both rigid duals `ᘁV` and `Vᘁ` via
  `FDRep.leftDualIsoOfDual` and `FDRep.rightDualIsoOfDual`.
* `Rep.dualIndIsoIndDual`, `Rep.IsSelfDual.ind`, `FDRep.dualIndFDRepIso`, and
  `FDRep.IsSelfDual.indFDRep`: finite-index commutation `(Ind_S^G A)^∨ ≅ Ind_S^G(A^∨)` and
  preservation of self-duality under induction from a finite-index subgroup `S ≤ G`.
* `Rep.charTwist`, `Rep.charTwistMap`, `FDRep.charTwist`, and `FDRep.charTwistMap`: categorical
  lifts of `Representation.charTwist` to `Rep k G` and `FDRep k G` with dimension, character,
  simplicity, and restriction `@[simp]` APIs.
* `Representation.indCharTwistEquiv`, `Rep.indCharTwistIso`, and `FDRep.indFDRepCharTwistIso`:
  explicit commutation of induction with twisting by a multiplicative linear character.
* `Subgroup.indClassFun_charTwist`: class-function twist identity
  `Subgroup.indClassFun S (fun s ↦ (χ s : k) * f s) g = (χ g : k) * Subgroup.indClassFun S f g`.
* `FDRep.isSelfDual_trivial`, `FDRep.not_isSelfDual_ofLinearCharacter_zmodThree`,
  `FDRep.exists_nontrivial_isSelfDual`, and `FDRep.exists_nontrivial_not_isSelfDual`: nontrivial
  positive and negative witnesses separating `FDRep.IsSelfDual` (and `Rep.IsSelfDual`) over `ℂ` on
  `Multiplicative (ZMod 3)`. -/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidAlgebra TensorProduct

universe u v v' w w'

/-! ### Universal Contragredient Duality Between Induction and Coinduction -/

namespace Representation

section DualIndCoind

variable {k : Type u} {G : Type v} {H : Type v'} {V : Type w}
  [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  (φ : G →* H) (ρ : Representation k G V)

private noncomputable def dualIndToCoindDual :
    Module.Dual k (IndV φ ρ) →ₗ[k] coindV φ ρ.dual where
  toFun Ψ := ⟨fun h ↦ Ψ ∘ₗ IndV.mk φ ρ h, fun g h ↦ by
    ext v
    simp only [LinearMap.comp_apply, dual_apply, Module.Dual.transpose_apply]
    refine congrArg Ψ ?_
    have hmk := Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) ρ) g
      (MonoidAlgebra.single h 1 ⊗ₜ[k] ρ g⁻¹ v)
    simp only [tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp, Function.comp_apply,
      ofMulAction_single, smul_eq_mul, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self] at hmk
    exact hmk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coindDualToDualInd :
    coindV φ ρ.dual →ₗ[k] Module.Dual k (IndV φ ρ) where
  toFun F := Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift (Module.Dual k V) k H F.val) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h v
      simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
        tprod_apply, MonoidHom.coe_comp]
      have hF := LinearMap.congr_fun (F.property g h) (ρ g v)
      simpa [dual_apply, Module.Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul] using hF
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Universal contragredient duality between induction and coinduction: for any commutative ring
`k`, any group homomorphism `φ : G →* H`, and any `k`-linear representation `ρ` of `G`, assigning
`Ψ ↦ (h ↦ Ψ ∘ₗ IndV.mk φ ρ h)` gives a canonical `H`-equivariant `k`-linear isomorphism
`(ρ.ind φ).dual.Equiv (ρ.dual.coind φ)`. -/
noncomputable def dualIndEquivCoindDual : (ρ.ind φ).dual.Equiv (ρ.dual.coind φ) :=
  .mk (LinearEquiv.ofLinearMap (dualIndToCoindDual φ ρ) (coindDualToDualInd φ ρ)
    (by ext F h v; simp [dualIndToCoindDual, coindDualToDualInd])
    (by ext Ψ h v; simp [dualIndToCoindDual, coindDualToDualInd]))
    fun x ↦ by
      ext Ψ h v
      change (dualIndToCoindDual φ ρ (((ρ.ind φ).dual x) Ψ)).val h v =
        (dualIndToCoindDual φ ρ Ψ).val (h * x) v
      simp [dualIndToCoindDual, dual_apply, Module.Dual.transpose_apply]

/-- Underlying function `H → V^∨` assigned to `Ψ` by `Representation.dualIndEquivCoindDual`. -/
theorem dualIndEquivCoindDual_def (Ψ : Module.Dual k (IndV φ ρ)) :
    (dualIndEquivCoindDual φ ρ Ψ).val = fun h ↦ Ψ ∘ₗ IndV.mk φ ρ h := by
  rw [dualIndEquivCoindDual]
  rfl

/-- Evaluation of `Representation.dualIndEquivCoindDual φ ρ Ψ` at `h : H`. -/
@[simp, grind =] theorem coe_dualIndEquivCoindDual_apply (Ψ : Module.Dual k (IndV φ ρ)) (h : H) :
    (dualIndEquivCoindDual φ ρ Ψ).val h = Ψ ∘ₗ IndV.mk φ ρ h := by rw [dualIndEquivCoindDual_def]

/-- Inverse of `Representation.dualIndEquivCoindDual` evaluated on a generator `IndV.mk φ ρ h v`. -/
theorem dualIndEquivCoindDual_symm_apply_mk (F : coindV φ ρ.dual) (h : H) (v : V) :
    (dualIndEquivCoindDual φ ρ).symm F (IndV.mk φ ρ h v) = F.val h v := by
  simp [dualIndEquivCoindDual, coindDualToDualInd]

/-- Precomposing `(dualIndEquivCoindDual φ ρ).symm F` with `IndV.mk φ ρ h` recovers `F.1 h`. -/
@[simp, grind =] theorem dualIndEquivCoindDual_symm_comp_mk (F : coindV φ ρ.dual) (h : H) :
    ((dualIndEquivCoindDual φ ρ).symm F).comp (IndV.mk φ ρ h) = F.val h :=
  LinearMap.ext (dualIndEquivCoindDual_symm_apply_mk φ ρ F h)

/-- Inverse of `Representation.dualIndEquivCoindDual` evaluated on a coinvariant generator
`Coinvariants.mk _ (single h 1 ⊗ₜ v)`. -/
@[simp, grind =] theorem dualIndEquivCoindDual_symm_apply_coinvariantsMk
    (F : coindV φ ρ.dual) (h : H) (v : V) :
    (dualIndEquivCoindDual φ ρ).symm F
      (Coinvariants.mk (tprod ((leftRegular k H).comp φ) ρ) (MonoidAlgebra.single h 1 ⊗ₜ[k] v)) =
      F.val h v := dualIndEquivCoindDual_symm_apply_mk φ ρ F h v

end DualIndCoind

end Representation

namespace Rep

section DualIndCoind

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H]

/-- Bundled contragredient duality isomorphism `(Rep.ind φ A).dual ≅ Rep.coind φ A.dual` in
`Rep k H` for any group homomorphism `φ : G →* H` and any `A : Rep k G`. -/
@[expose]
noncomputable def dualIndIsoCoindDual (φ : G →* H) (A : Rep.{w} k G) :
    (Rep.ind φ A).dual ≅ Rep.coind φ A.dual :=
  Rep.mkIso (Representation.dualIndEquivCoindDual φ A.ρ)

/-- Definitional unfolding of `Rep.dualIndIsoCoindDual` in terms of `Rep.mkIso`. -/
theorem dualIndIsoCoindDual_def (φ : G →* H) (A : Rep.{w} k G) :
    dualIndIsoCoindDual φ A = Rep.mkIso (Representation.dualIndEquivCoindDual φ A.ρ) := rfl

/-- Evaluation of `(Rep.dualIndIsoCoindDual φ A).hom` at `h : H`. -/
@[simp, grind =] theorem coe_dualIndIsoCoindDual_hom_apply (φ : G →* H) (A : Rep.{w} k G)
    (Ψ : (Rep.ind φ A).dual) (h : H) :
    ((dualIndIsoCoindDual φ A).hom.hom Ψ).val h = Ψ ∘ₗ Representation.IndV.mk φ A.ρ h := by
  rw [dualIndIsoCoindDual_def]; exact Representation.coe_dualIndEquivCoindDual_apply φ A.ρ Ψ h

/-- Evaluation of the inverse of `Rep.dualIndIsoCoindDual` on an induced generator. -/
theorem dualIndIsoCoindDual_inv_apply_mk (φ : G →* H) (A : Rep.{w} k G)
    (F : Rep.coind φ A.dual) (h : H) (a : A) :
    (dualIndIsoCoindDual φ A).inv.hom F (Representation.IndV.mk φ A.ρ h a) = F.val h a :=
  Representation.dualIndEquivCoindDual_symm_apply_mk φ A.ρ F h a

/-- Naturality of `Rep.dualIndIsoCoindDual` with respect to morphisms `f : A ⟶ B` in `Rep k G`:
`Coind_φ(f^∨) ∘ Ω_B = Ω_A ∘ (Ind_φ f)^∨`. -/
@[reassoc]
theorem dualIndIsoCoindDual_naturality (φ : G →* H) {A B : Rep.{w} k G} (f : A ⟶ B) :
    (dualIndIsoCoindDual φ B).hom ≫ Rep.coindMap φ (Rep.dualMap f) =
      Rep.dualMap (Rep.indMap φ f) ≫ (dualIndIsoCoindDual φ A).hom := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun Ψ ↦ ?_))
  ext h a
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply]
  have lhs : (((Rep.coindMap φ (Rep.dualMap f)).hom
    ((dualIndIsoCoindDual φ B).hom.hom Ψ)).val h) a =
      ((Rep.dualMap f).hom (((dualIndIsoCoindDual φ B).hom.hom Ψ).val h)) a := rfl
  rw [lhs, Rep.dualMap_hom_apply, coe_dualIndIsoCoindDual_hom_apply,
    coe_dualIndIsoCoindDual_hom_apply, LinearMap.comp_apply]
  change Ψ (Representation.IndV.mk φ B.ρ h (f.hom a)) =
    ((Rep.dualMap (Rep.indMap φ f)).hom Ψ) (Representation.IndV.mk φ A.ρ h a)
  rw [Rep.dualMap_hom_apply, Rep.indMap_hom_mk]

/-- Naturality of the inverse of `Rep.dualIndIsoCoindDual` with respect to morphisms `f : A ⟶ B`. -/
@[reassoc]
theorem dualIndIsoCoindDual_inv_naturality (φ : G →* H) {A B : Rep.{w} k G} (f : A ⟶ B) :
    Rep.coindMap φ (Rep.dualMap f) ≫ (dualIndIsoCoindDual φ A).inv =
      (dualIndIsoCoindDual φ B).inv ≫ Rep.dualMap (Rep.indMap φ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, dualIndIsoCoindDual_naturality]

end DualIndCoind

/-! ### Self-Dual Representations and Finite-Index Commutation in `Rep` and `FDRep` -/

section SelfDual

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Contravariant isomorphism `W.dual ≅ V.dual` induced by an isomorphism `e : V ≅ W` in
`Rep k G`. -/
@[expose]
def dualIso {V W : Rep.{w} k G} (e : V ≅ W) : W.dual ≅ V.dual where
  hom := Rep.dualMap e.hom
  inv := Rep.dualMap e.inv
  hom_inv_id := by rw [← Rep.dualMap_comp, e.inv_hom_id, Rep.dualMap_id]
  inv_hom_id := by rw [← Rep.dualMap_comp, e.hom_inv_id, Rep.dualMap_id]

/-- Forward morphism of `Rep.dualIso e` is `Rep.dualMap e.hom`. -/
@[simp, grind =] theorem dualIso_hom {V W : Rep.{w} k G} (e : V ≅ W) :
    (dualIso e).hom = Rep.dualMap e.hom := rfl

/-- Inverse morphism of `Rep.dualIso e` is `Rep.dualMap e.inv`. -/
@[simp, grind =] theorem dualIso_inv {V W : Rep.{w} k G} (e : V ≅ W) :
    (dualIso e).inv = Rep.dualMap e.inv := rfl

/-- A representation `V : Rep.{max u w} k G` over a commutative ring `k` is self-dual if it is
isomorphic in `Rep k G` to its contragredient dual `V.dual`. -/
@[expose]
def IsSelfDual (V : Rep.{max u w} k G) : Prop :=
  Nonempty (V.dual ≅ V)

/-- Definitional equation for `Rep.IsSelfDual`. -/
theorem isSelfDual_def (V : Rep.{max u w} k G) : V.IsSelfDual = Nonempty (V.dual ≅ V) := rfl

/-- Equivalence unfolding `Rep.IsSelfDual V` to `Nonempty (V.dual ≅ V)`. -/
@[simp, grind =] theorem isSelfDual_iff (V : Rep.{max u w} k G) :
    V.IsSelfDual ↔ Nonempty (V.dual ≅ V) := Iff.rfl

/-- Self-duality in `Rep k G` transfers across representation isomorphisms. -/
theorem IsSelfDual.of_iso {V W : Rep.{max u w} k G} (hV : V.IsSelfDual) (e : V ≅ W) :
    W.IsSelfDual := by
  obtain ⟨i⟩ := hV
  exact ⟨dualIso e ≪≫ i ≪≫ e⟩

/-- Isomorphic objects in `Rep k G` are simultaneously self-dual or non-self-dual. -/
theorem isSelfDual_congr {V W : Rep.{max u w} k G} (e : V ≅ W) :
    V.IsSelfDual ↔ W.IsSelfDual :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The contragredient dual of a self-dual representation in `Rep k G` is self-dual. -/
theorem IsSelfDual.dual {V : Rep.{max u w} k G} (hV : V.IsSelfDual) : V.dual.IsSelfDual := by
  obtain ⟨i⟩ := hV
  exact ⟨(dualIso i).symm⟩

/-- Finite-index commutation of induction and contragredient duality in `Rep k G`: for a subgroup
`S ≤ G` of finite index, `(Rep.ind S.subtype A).dual ≅ Rep.ind S.subtype A.dual`. -/
noncomputable def dualIndIsoIndDual (S : Subgroup G) [S.FiniteIndex] (A : Rep.{w} k S) :
    (Rep.ind S.subtype A).dual ≅ Rep.ind S.subtype A.dual := by
  classical
  exact dualIndIsoCoindDual S.subtype A ≪≫ (Rep.indCoindIso.{w, u, v} A.dual).symm

/-- Explicit factorization of `Rep.dualIndIsoIndDual` through `Rep.dualIndIsoCoindDual` and
`(Rep.indCoindIso A.dual).symm`. -/
theorem dualIndIsoIndDual_def (S : Subgroup G) [S.FiniteIndex]
    [hdec : DecidableRel (QuotientGroup.rightRel S)] (A : Rep.{w} k S) :
    dualIndIsoIndDual S A =
      dualIndIsoCoindDual S.subtype A ≪≫
        (@Rep.indCoindIso k G _ _ S hdec _ A.dual).symm := by
  dsimp only [dualIndIsoIndDual]
  congr 2
  have hsub : Subsingleton (DecidableRel (QuotientGroup.rightRel S)) := inferInstance
  exact congrArg (fun d ↦ @Rep.indCoindIso.{w, u, v} k G _ _ S d _ A.dual) (hsub.elim _ hdec)

/-- Naturality of `Rep.dualIndIsoIndDual` with respect to morphisms `f : A ⟶ B` in `Rep k S`. -/
@[reassoc]
theorem dualIndIsoIndDual_naturality (S : Subgroup G) [S.FiniteIndex]
    {A B : Rep.{w} k S} (f : A ⟶ B) :
    (dualIndIsoIndDual S B).hom ≫ Rep.indMap S.subtype (Rep.dualMap f) =
      Rep.dualMap (Rep.indMap S.subtype f) ≫ (dualIndIsoIndDual S A).hom := by
  classical
  have hnat := (Rep.indCoindNatIso.{w, u, v} k S).inv.naturality (Rep.dualMap f)
  dsimp only [Rep.coindFunctor_map, Rep.indFunctor_map, Rep.indCoindNatIso_inv_app] at hnat
  dsimp only [dualIndIsoIndDual, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, ← hnat, ← Category.assoc, dualIndIsoCoindDual_naturality, Category.assoc]

/-- Inducing a self-dual representation from a finite-index subgroup `S ≤ G` yields a self-dual
representation of `G` in `Rep k G`. -/
theorem IsSelfDual.ind {S : Subgroup G} [S.FiniteIndex] {A : Rep.{max u v w} k S}
    (hA : IsSelfDual.{u, v, max v w} A) :
    IsSelfDual.{u, v, max v w} (Rep.ind S.subtype A) := by
  obtain ⟨e⟩ := hA
  exact ⟨dualIndIsoIndDual S A ≪≫ (Rep.indFunctor k S.subtype).mapIso e⟩

end SelfDual

end Rep

namespace FDRep

section SelfDual

variable {k : Type u} {G : Type v} [Field k] [Group G]

private noncomputable def isoOfEquiv {X Y : FDRep k G} (e : Representation.Equiv X.ρ Y.ρ) :
    X ≅ Y :=
  e.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x

private noncomputable def indFDRepEquiv {S : Subgroup G} [S.FiniteIndex] (A : FDRep k S) :
    Representation.Equiv (TauCeti.indFDRep A).ρ (Representation.ind S.subtype A.ρ) :=
  FDRep.forget₂_ρ (TauCeti.indFDRep A) ▸ FDRep.forget₂_ρ A ▸ TauCeti.indFDRepForgetEquiv A

/-- Contravariant isomorphism between bundled contragredient duals induced by `e : V ≅ W` in
`FDRep k G`. -/
noncomputable def dualIso {V W : FDRep k G} (e : V ≅ W) :
    FDRep.of (Representation.dual W.ρ) ≅ FDRep.of (Representation.dual V.ρ) :=
  isoOfEquiv (FDRep.isoToEquiv e).symm.dual

/-- Canonical isomorphism identifying the categorical left dual `ᘁV` in `FDRep k G` with the
contragredient representation `FDRep.of (Representation.dual V.ρ)`. -/
noncomputable def leftDualIsoOfDual (V : FDRep k G) :
    (ᘁV : FDRep k G) ≅ FDRep.of (Representation.dual V.ρ) :=
  Action.mkIso (eqToIso (FGModuleCat.leftDual_eq V.V)) fun g ↦
    FGModuleCat.hom_ext <| by
      have h1 : (Action.ρ (ᘁV) g).asHom = ᘁ(Action.ρ V g⁻¹).asHom := Action.leftDual_ρ V g
      have h2 := congrArg (fun m : (ᘁV.V : FGModuleCat k) ⟶ ᘁV.V ↦ m.hom.hom) h1
      rw [FGModuleCat.leftAdjointMate_hom] at h2
      exact h2

/-- Canonical isomorphism identifying the categorical right dual `Vᘁ` in `FDRep k G` with the
contragredient representation `FDRep.of (Representation.dual V.ρ)`. -/
noncomputable def rightDualIsoOfDual (V : FDRep k G) :
    Vᘁ ≅ FDRep.of (Representation.dual V.ρ) :=
  CategoryTheory.rightDualIso HasRightDual.exact
    (BraidedCategory.exactPairing_swap (ᘁV : FDRep k G) V) ≪≫ leftDualIsoOfDual V

/-- A finite-dimensional representation `V : FDRep k G` over a field `k` is self-dual if it is
isomorphic in `FDRep k G` to its contragredient dual `FDRep.of (Representation.dual V.ρ)`. -/
@[expose]
def IsSelfDual (V : FDRep k G) : Prop :=
  Nonempty (FDRep.of (Representation.dual V.ρ) ≅ V)

/-- Definitional equation for `FDRep.IsSelfDual`. -/
theorem isSelfDual_def (V : FDRep k G) :
    V.IsSelfDual = Nonempty (FDRep.of (Representation.dual V.ρ) ≅ V) := rfl

/-- Equivalence unfolding `FDRep.IsSelfDual V` to
`Nonempty (FDRep.of (Representation.dual V.ρ) ≅ V)`. -/
@[simp, grind =] theorem isSelfDual_iff (V : FDRep k G) :
    V.IsSelfDual ↔ Nonempty (FDRep.of (Representation.dual V.ρ) ≅ V) := Iff.rfl

/-- Self-duality in `FDRep k G` is equivalent to isomorphism with the categorical left dual `ᘁV`. -/
theorem isSelfDual_iff_nonempty_iso_leftDual (V : FDRep k G) :
    V.IsSelfDual ↔ Nonempty (V ≅ (ᘁV : FDRep k G)) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.symm ≪≫ (leftDualIsoOfDual V).symm⟩,
    fun ⟨e⟩ ↦ ⟨(leftDualIsoOfDual V).symm ≪≫ e.symm⟩⟩

/-- Self-duality in `FDRep k G` is equivalent to isomorphism with the categorical right dual
`Vᘁ`. -/
theorem isSelfDual_iff_nonempty_iso_rightDual (V : FDRep k G) :
    V.IsSelfDual ↔ Nonempty (V ≅ Vᘁ) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.symm ≪≫ (rightDualIsoOfDual V).symm⟩,
    fun ⟨e⟩ ↦ ⟨(rightDualIsoOfDual V).symm ≪≫ e.symm⟩⟩

/-- Self-duality in `FDRep k G` transfers across representation isomorphisms. -/
theorem IsSelfDual.of_iso {V W : FDRep k G} (hV : V.IsSelfDual) (e : V ≅ W) :
    W.IsSelfDual := by
  obtain ⟨i⟩ := hV
  exact ⟨dualIso e ≪≫ i ≪≫ e⟩

/-- Isomorphic finite-dimensional representations are simultaneously self-dual or non-self-dual. -/
theorem isSelfDual_congr {V W : FDRep k G} (e : V ≅ W) :
    V.IsSelfDual ↔ W.IsSelfDual :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- The contragredient dual of a self-dual finite-dimensional representation is self-dual. -/
theorem IsSelfDual.dual {V : FDRep k G} (hV : V.IsSelfDual) :
    (FDRep.of (Representation.dual V.ρ)).IsSelfDual := by
  obtain ⟨i⟩ := hV
  exact ⟨(dualIso i).symm⟩

/-- The trace character of a self-dual finite-dimensional representation is invariant under group
inversion. -/
theorem IsSelfDual.char_inv_eq {V : FDRep k G} (hV : V.IsSelfDual) (g : G) :
    V.character g⁻¹ = V.character g := by
  obtain ⟨e⟩ := hV
  rw [← FDRep.char_dual V g, FDRep.char_iso e]

/-- Finite-index commutation of finite-dimensional induction and contragredient duality in
`FDRep k G`: for any field `k`, group `G` (possibly in a different universe from `k`), finite-index
subgroup `S ≤ G`, and `A : FDRep k S`, the dual of `TauCeti.indFDRep A` is isomorphic to
`TauCeti.indFDRep (FDRep.of (Representation.dual A.ρ))`. -/
noncomputable def dualIndFDRepIso (S : Subgroup G) [S.FiniteIndex] (A : FDRep k S) :
    FDRep.of (Representation.dual (TauCeti.indFDRep A).ρ) ≅
      TauCeti.indFDRep (FDRep.of (Representation.dual A.ρ)) := by
  classical
  let e1 := (indFDRepEquiv A).dual
  let e2 := Representation.dualIndEquivCoindDual S.subtype A.ρ
  let e3 : (Representation.coind S.subtype (Representation.dual A.ρ)).Equiv
      (Representation.ind S.subtype (Representation.dual A.ρ)) :=
    Representation.equivOfIso (Rep.indCoindIso.{0, u, v} (Rep.of (Representation.dual A.ρ))).symm
  let e4 := (indFDRepEquiv (FDRep.of (Representation.dual A.ρ))).symm
  exact isoOfEquiv (((e1.trans e2).trans e3).trans e4)

/-- Inducing a self-dual finite-dimensional representation from a finite-index subgroup `S ≤ G`
yields a self-dual representation in `FDRep k G`. -/
theorem IsSelfDual.indFDRep {S : Subgroup G} [S.FiniteIndex] {A : FDRep k S}
    (hA : A.IsSelfDual) : (TauCeti.indFDRep A).IsSelfDual := by
  obtain ⟨e⟩ := hA
  obtain ⟨eInd⟩ := TauCeti.nonempty_iso_indFDRep (S := S) e
  exact ⟨dualIndFDRepIso S A ≪≫ eInd⟩

end SelfDual

end FDRep

/-! ### Linear Character Twists and Commutation with Induction -/

namespace Representation

section CharTwistEquiv

variable {k : Type u} {G : Type v} {V : Type w} [CommSemiring k]

/-- Contragredient dual of a character-twisted representation: dualizing `ρ.charTwist χ` rescales
the dual action by the inverse character `χ⁻¹`. -/
@[simp, grind =] theorem dual_charTwist [Group G] [AddCommMonoid V] [Module k V]
    (χ : G →* kˣ) (ρ : Representation k G V) : (ρ.charTwist χ).dual = ρ.dual.charTwist χ⁻¹ := by
  ext g f v; simp [dual_apply, charTwist_apply, Module.Dual.transpose_apply]

end CharTwistEquiv

section IndCharTwist

variable {k : Type u} {G : Type v} {H : Type v'} {V : Type w}
  [CommRing k] [Group G] [Group H] [AddCommGroup V] [Module k V]
  (φ : G →* H) (χ : H →* kˣ) (ρ : Representation k G V)

private noncomputable def indCharTwistHom :
    IndV φ (ρ.charTwist (χ.comp φ)) →ₗ[k] IndV φ ρ :=
  Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift (V →ₗ[k] IndV φ ρ) k H fun h ↦ ((χ h)⁻¹ : kˣ) • IndV.mk φ ρ h) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h v
      have hmk := Coinvariants.mk_self_apply (tprod ((leftRegular k H).comp φ) ρ) g
        (MonoidAlgebra.single h 1 ⊗ₜ[k] v)
      simp only [tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp, Function.comp_apply,
        ofMulAction_single, smul_eq_mul] at hmk
      simp only [Units.smul_def, tprod_apply, MonoidHom.coe_comp, Function.comp_apply,
        charTwist_apply, LinearMap.coe_comp, MonoidAlgebra.lsingle_apply,
        TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
        TensorProduct.curry_apply, TensorProduct.map_tmul, ofMulAction_single, smul_eq_mul,
        LinearMap.smul_apply, TensorProduct.tmul_smul, map_smul, TensorProduct.lift.tmul,
        LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply,
          MonoidAlgebra.coeff_single,
        Finsupp.lift_apply, map_mul, mul_inv_rev, Units.val_mul, mul_smul, zero_smul,
        Finsupp.sum_single_index, one_smul, TensorProduct.mk_apply, hmk]
      set z := (Coinvariants.mk (tprod (MonoidHom.comp (leftRegular k H) φ) ρ))
        (MonoidAlgebra.single h 1 ⊗ₜ[k] v)
      change (χ (φ g) : k) • (((χ h)⁻¹ : kˣ) : k) • (((χ (φ g))⁻¹ : kˣ) : k) • z =
        (((χ h)⁻¹ : kˣ) : k) • z
      rw [smul_smul, smul_smul, mul_right_comm (χ (φ g) : k) (((χ h)⁻¹ : kˣ) : k)
        (((χ (φ g))⁻¹ : kˣ) : k), Units.mul_inv, one_mul]

private noncomputable def indCharTwistInv :
    IndV φ ρ →ₗ[k] IndV φ (ρ.charTwist (χ.comp φ)) :=
  Coinvariants.lift _
    (TensorProduct.lift <|
      (Finsupp.lift (V →ₗ[k] IndV φ (ρ.charTwist (χ.comp φ))) k H fun h ↦
        (χ h : k) • IndV.mk φ (ρ.charTwist (χ.comp φ)) h) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
    fun g ↦ by
      ext h v
      have hmk := Coinvariants.mk_self_apply
        (tprod ((leftRegular k H).comp φ) (ρ.charTwist (χ.comp φ))) g
        (MonoidAlgebra.single h 1 ⊗ₜ[k] v)
      simp only [tprod_apply, TensorProduct.map_tmul, MonoidHom.coe_comp, Function.comp_apply,
        ofMulAction_single, smul_eq_mul, charTwist_apply_apply, TensorProduct.tmul_smul,
        map_smul] at hmk
      simp only [tprod_apply, MonoidHom.coe_comp, Function.comp_apply, LinearMap.coe_comp,
        MonoidAlgebra.lsingle_apply, TensorProduct.AlgebraTensorModule.curry_apply,
        LinearMap.restrictScalars_self, TensorProduct.curry_apply, TensorProduct.map_tmul,
        ofMulAction_single, smul_eq_mul, TensorProduct.lift.tmul, LinearEquiv.coe_toLinearMap,
        MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lift_apply,
        map_mul, Units.val_mul, mul_smul, zero_smul, Finsupp.sum_single_index, one_smul,
        LinearMap.smul_apply, TensorProduct.mk_apply]
      rw [smul_comm, hmk]

/-- Induction commutes with twisting by a multiplicative linear character: for any commutative ring
`k`, group homomorphism `φ : G →* H`, linear character `χ : H →* kˣ`, and representation `ρ` of
`G`, sending `[h ⊗ v] ↦ (χ h)⁻¹ • [h ⊗ v]` defines an explicit `H`-equivariant `k`-linear
equivalence `((ρ.charTwist (χ.comp φ)).ind φ).Equiv ((ρ.ind φ).charTwist χ)` with inverse
`[h ⊗ v] ↦ χ h • [h ⊗ v]`. -/
noncomputable def indCharTwistEquiv :
    ((ρ.charTwist (χ.comp φ)).ind φ).Equiv ((ρ.ind φ).charTwist χ) :=
  .mk (LinearEquiv.ofLinearMap (indCharTwistHom φ χ ρ) (indCharTwistInv φ χ ρ)
    (by ext h v; simp [indCharTwistHom, indCharTwistInv, Units.smul_def, smul_smul])
    (by ext h v; simp [indCharTwistHom, indCharTwistInv, Units.smul_def, smul_smul]))
    fun x ↦ by ext h v; simp [indCharTwistHom, Units.smul_def, smul_smul]

/-- Forward evaluation of `Representation.indCharTwistEquiv` on a generator `IndV.mk`. -/
theorem indCharTwistEquiv_apply_mk (h : H) (v : V) :
    indCharTwistEquiv φ χ ρ (IndV.mk φ (ρ.charTwist (χ.comp φ)) h v) =
      (((χ h)⁻¹ : kˣ) : k) • IndV.mk φ ρ h v := by
  simp [indCharTwistEquiv, indCharTwistHom, Units.smul_def]

/-- Inverse evaluation of `Representation.indCharTwistEquiv` on a generator `IndV.mk`. -/
theorem indCharTwistEquiv_symm_apply_mk (h : H) (v : V) :
    (indCharTwistEquiv φ χ ρ).symm (IndV.mk φ ρ h v) =
      (χ h : k) • IndV.mk φ (ρ.charTwist (χ.comp φ)) h v := by
  simp [indCharTwistEquiv, indCharTwistInv]

/-- Composition of `Representation.indCharTwistEquiv` with the canonical generator `IndV.mk`. -/
@[simp, grind =] theorem indCharTwistEquiv_comp_mk (h : H) :
    (indCharTwistEquiv φ χ ρ).toLinearMap.comp (IndV.mk φ (ρ.charTwist (χ.comp φ)) h) =
      (((χ h)⁻¹ : kˣ) : k) • IndV.mk φ ρ h := LinearMap.ext (indCharTwistEquiv_apply_mk φ χ ρ h)

/-- Composition of `(Representation.indCharTwistEquiv).symm` with the canonical generator
`IndV.mk`. -/
@[simp, grind =] theorem indCharTwistEquiv_symm_comp_mk (h : H) :
    (indCharTwistEquiv φ χ ρ).symm.toLinearMap.comp (IndV.mk φ ρ h) =
      (χ h : k) • IndV.mk φ (ρ.charTwist (χ.comp φ)) h :=
  LinearMap.ext (indCharTwistEquiv_symm_apply_mk φ χ ρ h)

end IndCharTwist

end Representation

namespace Rep

section CharTwistMonoid

variable {k : Type u} {G : Type v} {H : Type v'} [CommSemiring k] [Monoid G]

/-- Categorical twist of an object `V : Rep k G` by a linear character `χ : G →* kˣ`, retaining the
underlying `k`-module and rescaling the `G`-action by `χ`. -/
@[expose]
def charTwist (χ : G →* kˣ) (V : Rep.{w} k G) : Rep.{w} k G :=
  Rep.of (V.ρ.charTwist χ)

/-- Underlying `ModuleCat k` object of `Rep.charTwist χ V`. -/
theorem charTwist_V (χ : G →* kˣ) (V : Rep.{w} k G) : (charTwist χ V).V = V.V := rfl

/-- Underlying representation homomorphism of `Rep.charTwist χ V`. -/
theorem charTwist_ρ (χ : G →* kˣ) (V : Rep.{w} k G) : (charTwist χ V).ρ = V.ρ.charTwist χ := rfl

/-- Definitional equation for `Rep.charTwist`. -/
theorem charTwist_def (χ : G →* kˣ) (V : Rep.{w} k G) :
    charTwist χ V = Rep.of (V.ρ.charTwist χ) := rfl

/-- Functorial action of `Rep.charTwist χ` on a morphism `f : V ⟶ W`, keeping the same underlying
`k`-linear map. -/
@[expose]
def charTwistMap (χ : G →* kˣ) {V W : Rep.{w} k G} (f : V ⟶ W) :
    charTwist χ V ⟶ charTwist χ W :=
  Rep.ofHom ⟨f.hom.toLinearMap, fun g ↦ by
    ext v
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
      Representation.charTwist_apply, LinearMap.smul_apply, map_smul, Rep.hom_comm_apply]⟩

/-- Underlying vector action of `Rep.charTwistMap χ f` agrees with `f.hom`. -/
@[simp, grind =] theorem charTwistMap_hom_apply (χ : G →* kˣ) {V W : Rep.{w} k G}
    (f : V ⟶ W) (v : charTwist χ V) : (charTwistMap χ f).hom v = f.hom (show V from v) := rfl

/-- `Rep.charTwistMap χ` preserves identity morphisms. -/
@[simp, grind =] theorem charTwistMap_id (χ : G →* kˣ) (V : Rep.{w} k G) :
    charTwistMap χ (𝟙 V) = 𝟙 (charTwist χ V) := rfl

/-- `Rep.charTwistMap χ` preserves composition of morphisms. -/
@[simp, grind =] theorem charTwistMap_comp (χ : G →* kˣ) {U V W : Rep.{w} k G}
    (f : U ⟶ V) (g : V ⟶ W) : charTwistMap χ (f ≫ g) = charTwistMap χ f ≫ charTwistMap χ g := rfl

/-- Twisting by the trivial character `1 : G →* kˣ` fixes `V : Rep k G`. -/
@[simp, grind =] theorem charTwist_one (V : Rep.{w} k G) : charTwist (1 : G →* kˣ) V = V := by
  rw [charTwist_def]; cases V; simp

/-- Twisting by a product `χ * ψ` equals iteratively twisting by `ψ` then `χ`. -/
@[simp, grind =] theorem charTwist_mul (χ ψ : G →* kˣ) (V : Rep.{w} k G) :
    charTwist (χ * ψ) V = charTwist χ (charTwist ψ V) := by
  rw [charTwist_def, charTwist_def, charTwist_def]; cases V
  simp [← Representation.charTwist_charTwist]

/-- Successive character twists collapse to a single twist by `χ * ψ`. -/
theorem charTwist_charTwist (χ ψ : G →* kˣ) (V : Rep.{w} k G) :
    charTwist χ (charTwist ψ V) = charTwist (χ * ψ) V :=
  (charTwist_mul χ ψ V).symm

/-- Restriction `Rep.res φ` commutes with `Rep.charTwist`. -/
@[simp, grind =] theorem res_charTwist [Monoid H] (φ : H →* G) (χ : G →* kˣ) (V : Rep.{w} k G) :
    Rep.res φ (charTwist χ V) = charTwist (χ.comp φ) (Rep.res φ V) := by
  change Rep.of ((V.ρ.charTwist χ).comp φ) =
    Rep.of (Representation.charTwist (χ.comp φ) (V.ρ.comp φ))
  rw [Representation.charTwist_comp]

end CharTwistMonoid

section CharTwistField

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- Character twisting preserves and reflects simplicity in `Rep k G`. -/
@[simp, grind =] theorem simple_charTwist_iff (χ : G →* kˣ) (V : Rep.{w} k G) :
    Simple (charTwist χ V) ↔ Simple V := by
  rw [charTwist_def, Rep.simple_iff_isIrreducible, Rep.simple_iff_isIrreducible, Rep.of_ρ,
    Representation.isIrreducible_charTwist_iff]

end CharTwistField

section IndCharTwist

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H]

/-- Bundled isomorphism `Rep.ind φ (A.charTwist (χ.comp φ)) ≅ (Rep.ind φ A).charTwist χ` in
`Rep k H` witnessing commutation of induction with linear-character twists. -/
noncomputable def indCharTwistIso (φ : G →* H) (χ : H →* kˣ) (A : Rep.{w} k G) :
    Rep.ind φ (charTwist (χ.comp φ) A) ≅ charTwist χ (Rep.ind φ A) :=
  Rep.mkIso (Representation.indCharTwistEquiv φ χ A.ρ)

/-- Naturality of `Rep.indCharTwistIso` with respect to morphisms `f : A ⟶ B` in `Rep k G`. -/
@[reassoc]
theorem indCharTwistIso_naturality (φ : G →* H) (χ : H →* kˣ) {A B : Rep.{w} k G} (f : A ⟶ B) :
    Rep.indMap φ (charTwistMap (χ.comp φ) f) ≫ (indCharTwistIso φ χ B).hom =
      (indCharTwistIso φ χ A).hom ≫ charTwistMap χ (Rep.indMap φ f) := by
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (Representation.IndV.hom_ext φ _ fun h ↦ ?_)
  ext a
  change (indCharTwistIso φ χ B).hom.hom
      ((Rep.indMap φ (charTwistMap (χ.comp φ) f)).hom
        (Representation.IndV.mk φ (charTwist (χ.comp φ) A).ρ h a)) =
    (charTwistMap χ (Rep.indMap φ f)).hom
      ((indCharTwistIso φ χ A).hom.hom
        (Representation.IndV.mk φ (charTwist (χ.comp φ) A).ρ h a))
  rw [Rep.indMap_hom_mk, charTwistMap_hom_apply, charTwistMap_hom_apply]
  change Representation.indCharTwistEquiv φ χ B.ρ
      (Representation.IndV.mk φ (B.ρ.charTwist (χ.comp φ)) h (f.hom (show A from a))) =
    (Rep.indMap φ f).hom
      (Representation.indCharTwistEquiv φ χ A.ρ
        (Representation.IndV.mk φ (A.ρ.charTwist (χ.comp φ)) h (show A from a)))
  rw [Representation.indCharTwistEquiv_apply_mk, Representation.indCharTwistEquiv_apply_mk,
    map_smul, Rep.indMap_hom_mk]

end IndCharTwist

end Rep

namespace FDRep

section CharTwistRing

variable {k : Type u} {G : Type v} [CommRing k]

/-- Categorical twist of a finitely generated representation `V : FDRep k G` by a linear character
`χ : G →* kˣ`, defined on the same underlying module by `FDRep.of (Representation.charTwist χ V.ρ)`.
-/
@[expose]
noncomputable def charTwist [Monoid G] (χ : G →* kˣ) (V : FDRep k G) : FDRep k G :=
  FDRep.of (Representation.charTwist χ V.ρ)

/-- Definitional equation for `FDRep.charTwist`. -/
theorem charTwist_def [Monoid G] (χ : G →* kˣ) (V : FDRep k G) :
    charTwist χ V = FDRep.of (Representation.charTwist χ V.ρ) := rfl

/-- Functorial action of `FDRep.charTwist χ` on a morphism `f : V ⟶ W` in `FDRep k G`. -/
@[expose]
noncomputable def charTwistMap [Monoid G] (χ : G →* kˣ) {V W : FDRep k G} (f : V ⟶ W) :
    charTwist χ V ⟶ charTwist χ W :=
  ⟨f.hom, fun g ↦ FGModuleCat.hom_ext <| by
    change f.hom.hom.hom ∘ₗ (FDRep.of (Representation.charTwist χ V.ρ)).ρ g =
      (FDRep.of (Representation.charTwist χ W.ρ)).ρ g ∘ₗ f.hom.hom.hom
    rw [FDRep.of_ρ', FDRep.of_ρ', Representation.charTwist_apply, Representation.charTwist_apply,
      LinearMap.comp_smul, LinearMap.smul_comp, FDRep.hom_hom_hom_comm f g]⟩

/-- `FDRep.charTwistMap χ` preserves identity morphisms. -/
@[simp, grind =] theorem charTwistMap_id [Monoid G] (χ : G →* kˣ) (V : FDRep k G) :
    charTwistMap χ (𝟙 V) = 𝟙 (charTwist χ V) := rfl

/-- `FDRep.charTwistMap χ` preserves composition of morphisms. -/
@[simp, grind =] theorem charTwistMap_comp [Monoid G] (χ : G →* kˣ) {U V W : FDRep k G}
    (f : U ⟶ V) (g : V ⟶ W) : charTwistMap χ (f ≫ g) = charTwistMap χ f ≫ charTwistMap χ g := rfl

/-- Twisting by the trivial character `1 : G →* kˣ` fixes `V : FDRep k G`. -/
@[simp, grind =] theorem charTwist_one [Monoid G] (V : FDRep k G) :
    charTwist (1 : G →* kˣ) V = V := by
  rw [charTwist_def, Representation.charTwist_one, FDRep.of_ρ_eq_self]

/-- Twisting by a product `χ * ψ` equals iteratively twisting by `ψ` then `χ`. -/
@[simp, grind =] theorem charTwist_mul [Monoid G] (χ ψ : G →* kˣ) (V : FDRep k G) :
    charTwist (χ * ψ) V = charTwist χ (charTwist ψ V) := by
  change FDRep.of (Representation.charTwist (χ * ψ) V.ρ) =
    FDRep.of (Representation.charTwist χ (Representation.charTwist ψ V.ρ))
  rw [Representation.charTwist_charTwist]

/-- Successive character twists in `FDRep k G` collapse to a single twist by `χ * ψ`. -/
theorem charTwist_charTwist [Monoid G] (χ ψ : G →* kˣ) (V : FDRep k G) :
    charTwist χ (charTwist ψ V) = charTwist (χ * ψ) V :=
  (charTwist_mul χ ψ V).symm

/-- Character twisting preserves the dimension `Module.finrank k` of `V : FDRep k G`. -/
@[simp] theorem finrank_charTwist [Monoid G] (χ : G →* kˣ) (V : FDRep k G) :
    Module.finrank k (charTwist χ V) = Module.finrank k V := rfl

/-- Restriction `Action.res (FGModuleCat k) φ` commutes with `FDRep.charTwist`. -/
@[simp, grind =] theorem res_charTwist [Monoid G] {H : Type*} [Monoid H] (φ : H →* G) (χ : G →* kˣ)
    (V : FDRep k G) :
    (Action.res (FGModuleCat k) φ).obj (charTwist χ V) =
      charTwist (χ.comp φ) ((Action.res (FGModuleCat k) φ).obj V) := by
  change FDRep.of ((Representation.charTwist χ V.ρ).comp φ) =
    FDRep.of (Representation.charTwist (χ.comp φ) (V.ρ.comp φ))
  rw [Representation.charTwist_comp]

/-- Subgroup restriction `Subgroup.resFDRep S` commutes with `FDRep.charTwist`. -/
theorem resFDRep_charTwist [Group G] (S : Subgroup G) (χ : G →* kˣ) (V : FDRep k G) :
    Subgroup.resFDRep S (charTwist χ V) =
      charTwist (χ.comp S.subtype) (Subgroup.resFDRep S V) :=
  res_charTwist S.subtype χ V

/-- Twisting `FDRep.ofLinearCharacter ψ` by `χ` yields `FDRep.ofLinearCharacter (χ * ψ)`. -/
@[simp, grind =] theorem charTwist_ofLinearCharacter [Monoid G] (χ ψ : G →* kˣ) :
    charTwist χ (FDRep.ofLinearCharacter ψ) = FDRep.ofLinearCharacter (χ * ψ) := by
  rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def, charTwist_def, FDRep.of_ρ',
    ← Representation.charTwist_trivial ψ, Representation.charTwist_charTwist,
    Representation.charTwist_trivial (χ * ψ)]

end CharTwistRing

section CharTwistField

variable {k : Type u} {G : Type v} [Field k]

/-- Trace character of `FDRep.charTwist χ V` multiplies `V.character g` by `χ g`. -/
@[simp, grind =] theorem character_charTwist [Monoid G] (χ : G →* kˣ) (V : FDRep k G) (g : G) :
    (charTwist χ V).character g = (χ g : k) * V.character g :=
  Representation.char_charTwist χ V.ρ g

/-- Character twisting preserves and reflects simplicity in `FDRep k G`. -/
@[simp, grind =] theorem simple_charTwist_iff [Monoid G] (χ : G →* kˣ) (V : FDRep k G) :
    Simple (charTwist χ V) ↔ Simple V := by
  rw [charTwist_def, FDRep.simple_iff_isIrreducible, FDRep.simple_iff_isIrreducible, FDRep.of_ρ',
    Representation.isIrreducible_charTwist_iff]

/-- Twisting a simple finite-dimensional representation by a linear character yields a simple
representation. -/
instance simple_charTwist [Monoid G] (χ : G →* kˣ) (V : FDRep k G) [Simple V] :
    Simple (charTwist χ V) :=
  (simple_charTwist_iff χ V).mpr ‹_›

/-- Finite-dimensional induction from a finite-index subgroup `S ≤ G` commutes with twisting by a
linear character `χ : G →* kˣ` in `FDRep k G`. -/
noncomputable def indFDRepCharTwistIso [Group G] (S : Subgroup G) [S.FiniteIndex]
    (χ : G →* kˣ) (A : FDRep k S) :
    TauCeti.indFDRep (charTwist (χ.comp S.subtype) A) ≅
      charTwist χ (TauCeti.indFDRep A) := by
  let e1 : Representation.Equiv (TauCeti.indFDRep (charTwist (χ.comp S.subtype) A)).ρ
      ((Representation.charTwist (χ.comp S.subtype) A.ρ).ind S.subtype) :=
    indFDRepEquiv (charTwist (χ.comp S.subtype) A)
  let e2 := Representation.indCharTwistEquiv S.subtype χ A.ρ
  let e3 : (((Representation.ind S.subtype A.ρ).charTwist χ)).Equiv
      (Representation.charTwist χ (TauCeti.indFDRep A).ρ) :=
    (indFDRepEquiv A).symm.charTwist χ
  exact isoOfEquiv ((e1.trans e2).trans e3)

end CharTwistField

end FDRep

namespace Subgroup

/-- Twisting an arbitrary subgroup function `f : S → k` by the restriction of a linear character
`χ : G →* kˣ` before applying `Subgroup.indClassFun` rescales the induced class function by `χ`. -/
@[simp]
theorem indClassFun_charTwist {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] (χ : G →* kˣ) (f : S → k) (g : G) :
    Subgroup.indClassFun S (fun s : S ↦ (χ s : k) * f s) g =
      (χ g : k) * Subgroup.indClassFun S f g := by
  have hconj : ∀ x c : G, (χ (c * x * c⁻¹) : k) = (χ x : k) := fun x c ↦ by
    congr 1
    rw [map_mul, map_mul, map_inv, mul_right_comm (χ c) (χ x) (χ c)⁻¹, mul_inv_cancel, one_mul]
  exact congrFun
    (Subgroup.indClassFun_comp_subtype_smul S (f := fun x : G ↦ (χ x : k)) hconj f) g

/-- Function-level form of `Subgroup.indClassFun_charTwist`. -/
theorem indClassFun_charTwist_eq {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (S : Subgroup G) [S.FiniteIndex] (χ : G →* kˣ) (f : S → k) :
    Subgroup.indClassFun S (fun s : S ↦ (χ s : k) * f s) =
      fun g : G ↦ (χ g : k) * Subgroup.indClassFun S f g :=
  funext (indClassFun_charTwist S χ f)

end Subgroup

/-! ### Self-Duality of Linear Characters and Separation Witnesses on `C_3` -/

namespace Representation

/-- The contragredient dual of the one-dimensional representation `ofLinearCharacter χ` is
canonically equivalent to `ofLinearCharacter χ⁻¹` via evaluation at `1 : k`. -/
@[expose]
def dualOfLinearCharacterEquiv {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    (χ : G →* kˣ) :
    (ofLinearCharacter χ).dual.Equiv (ofLinearCharacter χ⁻¹) :=
  .mk (LinearMap.ringLmapEquivSelf k k k) fun g ↦ by
    ext f
    simp [dual_apply, Module.Dual.transpose_apply, ofLinearCharacter_apply, mul_comm]

/-- Forward evaluation of `Representation.dualOfLinearCharacterEquiv χ` evaluates `f` at `1`. -/
@[simp, grind =] theorem dualOfLinearCharacterEquiv_apply {k : Type u} {G : Type v}
    [CommSemiring k] [Group G] (χ : G →* kˣ) (f : Module.Dual k k) :
    dualOfLinearCharacterEquiv χ f = f 1 := rfl

end Representation

namespace Rep

/-- The one-dimensional trivial representation `Rep.of (Representation.trivial k G k)` is self-dual
over any commutative ring `k` and group `G`. -/
theorem isSelfDual_trivial (k : Type u) (G : Type v) [CommRing k] [Group G] :
    (Rep.of (Representation.trivial k G k)).IsSelfDual := by
  refine ⟨Rep.mkIso ?_⟩
  rw [← Representation.ofLinearCharacter_one]
  simpa using Representation.dualOfLinearCharacterEquiv (1 : G →* kˣ)

end Rep

namespace FDRep

section LinearCharSelfDual

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- Bundled isomorphism in `FDRep k G` identifying the contragredient dual of
`FDRep.ofLinearCharacter χ` with `FDRep.ofLinearCharacter χ⁻¹`. -/
noncomputable def dualOfLinearCharacterIso (χ : G →* kˣ) :
    FDRep.of (Representation.dual (FDRep.ofLinearCharacter χ).ρ) ≅
      FDRep.ofLinearCharacter χ⁻¹ := by
  have heqv : Representation.Equiv
      (FDRep.of (Representation.dual (FDRep.ofLinearCharacter χ).ρ)).ρ
      (FDRep.ofLinearCharacter χ⁻¹).ρ := by
    rw [FDRep.ofLinearCharacter_def, FDRep.ofLinearCharacter_def, FDRep.of_ρ', FDRep.of_ρ',
      FDRep.of_ρ']
    exact Representation.dualOfLinearCharacterEquiv χ
  exact isoOfEquiv heqv

/-- A one-dimensional representation `FDRep.ofLinearCharacter χ` over a field `k` is self-dual if
and only if `χ⁻¹ = χ`. -/
theorem isSelfDual_ofLinearCharacter_iff (χ : G →* kˣ) :
    (FDRep.ofLinearCharacter χ).IsSelfDual ↔ χ⁻¹ = χ := by
  rw [isSelfDual_iff, ← FDRep.nonempty_iso_ofLinearCharacter_iff χ⁻¹ χ]
  exact ⟨fun ⟨e⟩ ↦ ⟨(dualOfLinearCharacterIso χ).symm ≪≫ e⟩,
    fun ⟨e⟩ ↦ ⟨dualOfLinearCharacterIso χ ≪≫ e⟩⟩

variable (k G) in
/-- The one-dimensional trivial representation `FDRep.of (Representation.trivial k G k)` is
self-dual over any field `k` and group `G`. -/
theorem isSelfDual_trivial : (FDRep.of (Representation.trivial k G k)).IsSelfDual := by
  have h1 : FDRep.of (Representation.trivial k G k) = FDRep.ofLinearCharacter (1 : G →* kˣ) := by
    rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
  rw [h1, isSelfDual_ofLinearCharacter_iff, inv_one]

end LinearCharSelfDual

/-- Every one-dimensional representation `FDRep.ofLinearCharacter χ` over a nontrivial commutative
ring has a nontrivial underlying carrier. -/
instance nontrivial_ofLinearCharacter {R : Type u} {G : Type v} [CommRing R] [Nontrivial R]
    [Monoid G] (χ : G →* Rˣ) : Nontrivial (FDRep.ofLinearCharacter χ) := by
  rw [FDRep.ofLinearCharacter_def]
  infer_instance

section Separation

private noncomputable def cubeRootComplex : ℂ := (-1 + Real.sqrt 3 * Complex.I) / 2

private theorem cubeRootComplex_pow_three : cubeRootComplex ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3c : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by exact_mod_cast h3
  dsimp only [cubeRootComplex]
  calc
    ((-1 + ↑(Real.sqrt 3) * Complex.I) / 2) ^ 3
      = (-1 + 3 * (-1) * (↑(Real.sqrt 3) ^ 2 * Complex.I ^ 2) +
          (3 * ↑(Real.sqrt 3) - ↑(Real.sqrt 3) * (↑(Real.sqrt 3) ^ 2) * (-Complex.I ^ 2)) *
            Complex.I) / 8 := by ring
    _ = 1 := by
      rw [h3c, Complex.I_sq]
      ring

private noncomputable def cubeRootUnit : ℂˣ :=
  Units.mkOfMulEqOne cubeRootComplex (cubeRootComplex ^ 2) (by
    rw [← pow_succ', cubeRootComplex_pow_three])

private theorem cubeRootUnit_pow_three : cubeRootUnit ^ 3 = 1 := Units.ext cubeRootComplex_pow_three

private theorem cubeRootUnit_ne_one : cubeRootUnit ≠ 1 := by
  intro h
  have hre := congrArg (fun u : ℂˣ ↦ (u : ℂ).re) h
  simp [cubeRootUnit, cubeRootComplex] at hre
  norm_num at hre

/-- Multiplicative linear character `Multiplicative (ZMod 3) →* ℂˣ` sending the generator
`Multiplicative.ofAdd 1` to a cube root of unity `ζ : ℂˣ` satisfying `ζ ^ 3 = 1`. -/
@[expose]
noncomputable def zmodThreeChar (ζ : ℂˣ) (hζ : ζ ^ 3 = 1) :
    Multiplicative (ZMod 3) →* ℂˣ :=
  (TauCeti.zmodMonoidHomEquiv 3 ℂˣ).symm ⟨ζ, hζ⟩

/-- Definitional equation for `FDRep.zmodThreeChar`. -/
theorem zmodThreeChar_def (ζ : ℂˣ) (hζ : ζ ^ 3 = 1) :
    zmodThreeChar ζ hζ = (TauCeti.zmodMonoidHomEquiv 3 ℂˣ).symm ⟨ζ, hζ⟩ := rfl

/-- Evaluation of `FDRep.zmodThreeChar ζ hζ` on `Multiplicative.ofAdd a` is `ζ ^ a.val`. -/
@[simp, grind =] theorem zmodThreeChar_ofAdd (ζ : ℂˣ) (hζ : ζ ^ 3 = 1) (a : ZMod 3) :
    zmodThreeChar ζ hζ (Multiplicative.ofAdd a) = ζ ^ a.val :=
  TauCeti.zmodMonoidHomEquiv_symm_apply ⟨ζ, hζ⟩ a

/-- Value of `FDRep.zmodThreeChar` on the canonical generator `Multiplicative.ofAdd 1`. -/
theorem zmodThreeChar_ofAdd_one (ζ : ℂˣ) (hζ : ζ ^ 3 = 1) :
    zmodThreeChar ζ hζ (Multiplicative.ofAdd 1) = ζ :=
  TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one ⟨ζ, hζ⟩

/-- For any nontrivial cube root of unity `ζ : ℂˣ` (`ζ ^ 3 = 1`, `ζ ≠ 1`), the associated
one-dimensional representation of `Multiplicative (ZMod 3)` over `ℂ` is not self-dual. -/
theorem not_isSelfDual_ofLinearCharacter_zmodThree {ζ : ℂˣ} (hζ3 : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1) :
    ¬ (FDRep.ofLinearCharacter (zmodThreeChar ζ hζ3)).IsSelfDual := by
  rw [isSelfDual_ofLinearCharacter_iff]
  intro hχ
  have hζ_inv : ζ⁻¹ = ζ := by
    have h1 := congrArg (fun φ : Multiplicative (ZMod 3) →* ℂˣ ↦ φ (Multiplicative.ofAdd 1)) hχ
    simpa only [MonoidHom.inv_apply, zmodThreeChar_ofAdd_one] using h1
  have hζ2 : ζ ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← hζ_inv]
    exact inv_mul_cancel ζ
  apply hζ1
  calc
    ζ = ζ ^ 3 * (ζ ^ 2)⁻¹ := by group
    _ = 1 := by rw [hζ3, hζ2, inv_one, mul_one]

/-- Over `ℂ` and `Multiplicative (ZMod 3)`, there exists a nontrivial finite-dimensional
representation that is self-dual. -/
theorem exists_nontrivial_isSelfDual :
    ∃ V : FDRep ℂ (Multiplicative (ZMod 3)), Nontrivial V ∧ V.IsSelfDual :=
  ⟨FDRep.of (Representation.trivial ℂ (Multiplicative (ZMod 3)) ℂ),
    inferInstance, isSelfDual_trivial ℂ (Multiplicative (ZMod 3))⟩

/-- Over `ℂ` and `Multiplicative (ZMod 3)`, there exists a nontrivial finite-dimensional
representation that is not self-dual. -/
theorem exists_nontrivial_not_isSelfDual :
    ∃ V : FDRep ℂ (Multiplicative (ZMod 3)), Nontrivial V ∧ ¬ V.IsSelfDual :=
  ⟨FDRep.ofLinearCharacter (zmodThreeChar cubeRootUnit cubeRootUnit_pow_three),
    inferInstance,
    not_isSelfDual_ofLinearCharacter_zmodThree cubeRootUnit_pow_three cubeRootUnit_ne_one⟩

end Separation

end FDRep

namespace Rep

/-- Over `ℂ` and `Multiplicative (ZMod 3)`, there exists a nontrivial representation in
`Rep ℂ (Multiplicative (ZMod 3))` that is self-dual. -/
theorem exists_nontrivial_isSelfDual :
    ∃ V : Rep.{0} ℂ (Multiplicative (ZMod 3)), Nontrivial V ∧ V.IsSelfDual :=
  ⟨Rep.of (Representation.trivial ℂ (Multiplicative (ZMod 3)) ℂ),
    inferInstanceAs (Nontrivial ℂ), isSelfDual_trivial ℂ (Multiplicative (ZMod 3))⟩

/-- Over `ℂ` and `Multiplicative (ZMod 3)`, there exists a nontrivial representation in
`Rep ℂ (Multiplicative (ZMod 3))` that is not self-dual. -/
theorem exists_nontrivial_not_isSelfDual :
    ∃ V : Rep.{0} ℂ (Multiplicative (ZMod 3)), Nontrivial V ∧ ¬ V.IsSelfDual := by
  let χ := FDRep.zmodThreeChar FDRep.cubeRootUnit FDRep.cubeRootUnit_pow_three
  refine ⟨Rep.of (Representation.ofLinearCharacter χ), inferInstanceAs (Nontrivial ℂ), fun ⟨e⟩ ↦
    FDRep.not_isSelfDual_ofLinearCharacter_zmodThree
      FDRep.cubeRootUnit_pow_three FDRep.cubeRootUnit_ne_one ?_⟩
  let eqv := Representation.equivOfIso e
  have heqv : Representation.Equiv
      (FDRep.of (Representation.dual (FDRep.ofLinearCharacter χ).ρ)).ρ
      (FDRep.ofLinearCharacter χ).ρ := by
    rw [FDRep.ofLinearCharacter_def, FDRep.of_ρ', FDRep.of_ρ']
    exact eqv
  exact ⟨heqv.toLinearEquiv.toFDRepIso fun g x ↦
    LinearMap.congr_fun (heqv.toIntertwiningMap.isIntertwining' g) x⟩

end Rep
