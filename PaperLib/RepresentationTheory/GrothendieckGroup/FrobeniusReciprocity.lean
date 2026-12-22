module

public import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Basic
public import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Induction
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtEuler

import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Artin
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Projective Projection Formulas, Contragredient Duality, and Frobenius Reciprocity

For a field `k`, finite group `G`, and subgroup `H ≤ G`, this module builds on
`PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal` to establish:

1. **Projective projection formulas**: semilinearity of `projResK0` and both Frobenius projection
   formulas `projIndK0 k H (resK0 k H.subtype x • w) = x • projIndK0 k H w` and
   `projIndK0 k H (y • projResK0 k H u) = indK0 k H y • u` on `K₀(proj k[G])`.
2. **Contragredient duality involutions**: the involutive ring automorphism `groupAlgebraDualK0`
   on `G₀(k[G])` and involutive additive equivalence `projDualK0` on `K₀(proj k[G])`, commuting
   with virtual dimension `finrankK0`, `cartanMap`, diagonal tensor action, restriction, and
   subgroup induction.
3. **Hom-Euler adjunctions and Frobenius reciprocity**: contragredient invariance
   `χ_G(u^*, x^*) = χ_G(u, x)`, tensor-dual adjunction `χ_G(y • u, x) = χ_G(u, y^* * x)`, and both
   left and right Frobenius reciprocity identities for `TauCeti.projectiveExtEuler`.

## Main declarations

- `TauCeti.projResK0_smul`, `TauCeti.projIndK0_resK0_smul`, `TauCeti.projIndK0_smul_resK0`
- `TauCeti.groupAlgebraDualK0`, `TauCeti.projDualObj`, `TauCeti.projDualK0`,
  `TauCeti.finrankK0_groupAlgebraDualK0`, `TauCeti.cartanMap_projDualK0`,
  `TauCeti.projDualK0_smul`, `TauCeti.resK0_groupAlgebraDualK0`, `TauCeti.projResK0_projDualK0`,
  `TauCeti.indK0_groupAlgebraDualK0`, `TauCeti.projIndK0_projDualK0`
- `TauCeti.projectiveExtEuler_projIndK0_left`, `TauCeti.projectiveExtEuler_indK0_right`,
  `TauCeti.projectiveExtEuler_smul_left`, `TauCeti.projectiveExtEuler_projDualK0_groupAlgebraDualK0`
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

/-! ### Projective projection formulas, contragredient duality, and Frobenius reciprocity -/

section DualityAndFrobeniusReciprocity

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- Subgroup restriction on `K₀(proj k[G])` is semilinear over `resK0 k H.subtype`. -/
@[simp, grind =]
theorem projResK0_smul (H : Subgroup G) (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projResK0 k H (x • u) = resK0 k H.subtype x • projResK0 k H u := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := H)
  rw [cartanMap_projResK0, cartanMap_smul, resK0_mul, cartanMap_smul, cartanMap_projResK0]

/-- **First projective projection formula**: `Ind_H^G (Res_H^G(x) • w) = x • Ind_H^G(w)`. -/
@[simp, grind =]
theorem projIndK0_resK0_smul (H : Subgroup G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H])) :
    projIndK0 k H (resK0 k H.subtype x • w) = x • projIndK0 k H w := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projIndK0, cartanMap_smul, mul_comm (resK0 k H.subtype x), indK0_mul_resK0,
    mul_comm, cartanMap_smul, cartanMap_projIndK0]

/-- **Second projective projection formula**: `Ind_H^G (y • Res_H^G(u)) = Ind_H^G(y) • u`. -/
@[simp, grind =]
theorem projIndK0_smul_resK0 (H : Subgroup G)
    (y : ExactK0.{u} (finiteModulesExactStructure k[H]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projIndK0 k H (y • projResK0 k H u) = indK0 k H y • u := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projIndK0, cartanMap_smul, cartanMap_projResK0, indK0_mul_resK0, cartanMap_smul]

private theorem hom_ext_fdRep_of {H : Type u} [Group H] [Finite H] {A : Type*} [AddCommGroup A]
    {f g : ExactK0.{u} (finiteModulesExactStructure k[H]) →+ A}
    (h : ∀ V : FDRep k H,
      f (fdRepK0RingEquiv k H (ExactK0.of.{u} V)) = g (fdRepK0RingEquiv k H (ExactK0.of.{u} V))) :
    f = g :=
  hom_ext_fdRep fun V ↦ by simpa only [← fdRepK0RingEquiv_of] using h V

private noncomputable def fdRepIsoOfReprEquiv {H : Type u} [Group H]
    {V W : FDRep k H} (e : _root_.Representation.Equiv V.ρ W.ρ) : V ≅ W :=
  (eqToIso (FDRep.of_ρ_eq_self V)).symm.trans <|
    (fdRepIsoOfAsModuleLinearEquiv (TauCeti.Representation.asModuleLinearEquivOfEquiv e)).trans
      (eqToIso (FDRep.of_ρ_eq_self W))

private noncomputable def fdRepDualObj (V : FDRep k G) : FDRep k G :=
  FDRep.of (_root_.Representation.dual V.ρ)

private noncomputable def reprEvalEquiv {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : _root_.Representation k G V) : ρ.Equiv ρ.dual.dual :=
  .mk (Module.evalEquiv k V) fun g ↦ LinearMap.ext fun v ↦ LinearMap.ext fun f ↦ by
    simp [_root_.Representation.dual_apply, Module.Dual.transpose_apply]

private theorem shortExact_dual_linearMap {X₁ X₂ X₃ : Type u}
    [AddCommGroup X₁] [Module k X₁] [AddCommGroup X₂] [Module k X₂]
    [AddCommGroup X₃] [Module k X₃]
    {f : X₁ →ₗ[k] X₂} {g : X₂ →ₗ[k] X₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Function.Injective (Module.Dual.transpose (R := k) g) ∧
      Function.Surjective (Module.Dual.transpose (R := k) f) ∧
      Function.Exact (Module.Dual.transpose (R := k) g) (Module.Dual.transpose (R := k) f) :=
  ⟨LinearMap.dualMap_injective_of_surjective hg, LinearMap.dualMap_surjective_of_injective hf,
    LinearMap.exact_iff.mpr <| by
      simp only [← LinearMap.dualMap_def]
      rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range,
        LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.exact_iff.mp hfg]⟩

omit [Finite G] in
private theorem shortExact_fdRepDual {S : ShortComplex (FDRep k G)} (hS : S.ShortExact) :
    ∃ T : ShortComplex (FDRep k G),
      T.X₁ = fdRepDualObj S.X₃ ∧ T.X₂ = fdRepDualObj S.X₂ ∧ T.X₃ = fdRepDualObj S.X₁ ∧
        T.ShortExact := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  have hfg_ex : Function.Exact S.f.hom.hom.hom S.g.hom.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSF.exact
  obtain ⟨hginj, hfsurj, hex⟩ := shortExact_dual_linearMap
    hSF.moduleCat_injective_f hSF.moduleCat_surjective_g hfg_ex
  let mkDual {A B : FDRep k G} (h : A ⟶ B) : fdRepDualObj B ⟶ fdRepDualObj A :=
    FDRep.forget₂HomLinearEquiv _ _ <| Rep.ofHom
      ({ toLinearMap := Module.Dual.transpose (R := k) h.hom.hom.hom
         isIntertwining' := fun x ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
           simpa [_root_.Representation.dual_apply, Module.Dual.transpose_apply] using
             (congrArg φ (LinearMap.congr_fun (FDRep.hom_hom_hom_comm h x⁻¹) v)).symm } :
        (_root_.Representation.dual B.ρ).IntertwiningMap (_root_.Representation.dual A.ρ))
  let fDual := mkDual S.g
  let gDual := mkDual S.f
  have hzero : fDual ≫ gDual = 0 := by
    apply (FDRep.forget₂HomLinearEquiv _ _).symm.injective
    refine Rep.hom_ext (_root_.Representation.IntertwiningMap.ext
      (LinearMap.ext fun (φ : Module.Dual k S.X₃) ↦ LinearMap.ext fun (v : S.X₁) ↦ ?_))
    change φ (S.g.hom.hom.hom (S.f.hom.hom.hom v)) = 0
    rw [hfg_ex.apply_apply_eq_zero v, map_zero]
  exact ⟨ShortComplex.mk fDual gDual hzero, rfl, rfl, rfl,
    ShortExact.reflects_shortExact_of_faithful F
      (ModuleCat.shortComplex_shortExact _ hex hginj hfsurj)⟩

variable (k G) in
private noncomputable def groupAlgebraDualAddHom :
    ExactK0.{u} (finiteModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteModulesExactStructure k[G]) :=
  liftFDRepK0 (fun V ↦ fdRepK0RingEquiv k G (ExactK0.of.{u} (fdRepDualObj V)))
    fun {S} hS ↦ by
      obtain ⟨T, hX₁, hX₂, hX₃, hT⟩ := shortExact_fdRepDual hS
      have heq := congrArg (fdRepK0RingEquiv k G)
        (ExactK0.of_conflation.{u} ((ExactStructure.abelian_conflation T).mpr hT))
      rwa [map_add, hX₁, hX₂, hX₃, add_comm] at heq

private theorem groupAlgebraDualAddHom_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualAddHom k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (fdRepDualObj V)) := by
  rw [fdRepK0RingEquiv_of]; exact liftFDRepK0_of _ _ V

private theorem groupAlgebraDualAddHom_involutive :
    Function.Involutive (groupAlgebraDualAddHom k G) := fun x ↦
  DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (groupAlgebraDualAddHom k G).comp (groupAlgebraDualAddHom k G))
    (g := AddMonoidHom.id _) fun V ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
        groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
      exact congrArg (fdRepK0RingEquiv k G)
        (ExactK0.of_congr.{u} (fdRepIsoOfReprEquiv (reprEvalEquiv V.ρ).symm))) x

omit [Finite G] in
private noncomputable def dualDistribReprEquiv (V W : FDRep k G) :
    _root_.Representation.Equiv (fdRepDualObj V ⊗ fdRepDualObj W : FDRep k G).ρ
      (_root_.Representation.dual (V ⊗ W : FDRep k G).ρ) :=
  let ρV : _root_.Representation k G V := V.ρ
  let ρW : _root_.Representation k G W := W.ρ
  (_root_.Representation.TensorProduct.comm ρV.dual ρW.dual).trans
    ((_root_.Representation.dualTprodEquivDualDualTprod ρV.dual ρW).trans
      (_root_.Representation.Equiv.tprod (reprEvalEquiv ρV).symm (.refl ρW)).dual)

private theorem groupAlgebraDualAddHom_mul
    (x y : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualAddHom k G (x * y) =
      groupAlgebraDualAddHom k G x * groupAlgebraDualAddHom k G y := by
  refine (AddMonoidHom.map_mul_iff (groupAlgebraDualAddHom k G)).2
    (fdRepK0RingEquiv_hom_ext₂ fun V W ↦ ?_) x y
  simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.mul_apply, ← map_mul, ExactK0.of_mul_of,
    groupAlgebraDualAddHom_fdRepK0RingEquiv_of]
  exact congrArg (fdRepK0RingEquiv k G)
    (ExactK0.of_congr.{u} (fdRepIsoOfReprEquiv (dualDistribReprEquiv V W).symm))

variable (k G) in
/-- **Contragredient duality on `G₀(k[G])`**, bundled as an involutive ring automorphism sending
`[V]` to `[V^*]`. -/
noncomputable def groupAlgebraDualK0 :
    ExactK0.{u} (finiteModulesExactStructure k[G]) ≃+*
      ExactK0.{u} (finiteModulesExactStructure k[G]) where
  __ := AddEquiv.ofBijective (groupAlgebraDualAddHom k G)
    groupAlgebraDualAddHom_involutive.bijective
  map_mul' := groupAlgebraDualAddHom_mul

/-- Contragredient duality on `G₀(k[G])` sends `fdRepK0RingEquiv k G [V]` to the class of `V^*`. -/
theorem groupAlgebraDualK0_fdRepK0RingEquiv_of (V : FDRep k G) :
    groupAlgebraDualK0 k G (fdRepK0RingEquiv k G (ExactK0.of.{u} V)) =
      fdRepK0RingEquiv k G (ExactK0.of.{u} (FDRep.of (_root_.Representation.dual V.ρ))) :=
  groupAlgebraDualAddHom_fdRepK0RingEquiv_of V

/-- Evaluation of `groupAlgebraDualK0` on the group-algebra module class of a representation. -/
@[simp, grind =]
theorem groupAlgebraDualK0_of_asModule (V : FDRep k G)
    [Module.Finite k[G] (_root_.Representation.asModule V.ρ)]
    [Module.Finite k[G] (_root_.Representation.asModule (_root_.Representation.dual V.ρ))] :
    groupAlgebraDualK0 k G (ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule V.ρ))) =
      ExactK0.of.{u} (FGModuleCat.of k[G]
        (_root_.Representation.asModule (_root_.Representation.dual V.ρ))) := by
  rw [← fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of]; rfl

/-- Contragredient duality on `G₀(k[G])` is an involution. -/
theorem groupAlgebraDualK0_involutive : Function.Involutive (groupAlgebraDualK0 k G) :=
  groupAlgebraDualAddHom_involutive

/-- Double contragredient duality on `G₀(k[G])` is the identity. -/
@[simp, grind =]
theorem groupAlgebraDualK0_apply_apply (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    groupAlgebraDualK0 k G (groupAlgebraDualK0 k G x) = x :=
  groupAlgebraDualK0_involutive x

/-- `TauCeti.groupAlgebraDualK0` is self-inverse as a ring equivalence. -/
@[simp, grind =]
theorem groupAlgebraDualK0_symm : (groupAlgebraDualK0 k G).symm = groupAlgebraDualK0 k G :=
  RingEquiv.ext fun x ↦ (groupAlgebraDualK0 k G).injective
    (by rw [RingEquiv.apply_symm_apply, groupAlgebraDualK0_apply_apply])

/-- **Contragredient duality preserves virtual dimension on `G₀(k[G])`.** -/
@[simp, grind =]
theorem finrankK0_groupAlgebraDualK0 (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    finrankK0 k k[G] (groupAlgebraDualK0 k G x) = finrankK0 k k[G] x := by
  refine DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (finrankK0 k k[G]).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (g := finrankK0 k k[G]) fun V ↦ ?_) x
  change finrankK0 k k[G] (groupAlgebraDualK0 k G _) = finrankK0 k k[G] _
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, finrankK0_fdRepK0RingEquiv_of,
    finrankK0_fdRepK0RingEquiv_of]
  exact congrArg Nat.cast (Subspace.dual_finrank_eq (K := k) (V := V))

/-- **Restriction commutes with contragredient duality on `G₀`.** -/
@[simp, grind =]
theorem resK0_groupAlgebraDualK0 (H : Subgroup G)
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    resK0 k H.subtype (groupAlgebraDualK0 k G x) =
      groupAlgebraDualK0 k H (resK0 k H.subtype x) := by
  refine DFunLike.congr_fun (hom_ext_fdRep_of
    (f := (resK0 k H.subtype).comp (groupAlgebraDualK0 k G).toAddMonoidHom)
    (g := (groupAlgebraDualK0 k H).toAddMonoidHom.comp (resK0 k H.subtype)) fun V ↦ ?_) x
  change resK0 k H.subtype (groupAlgebraDualK0 k G _) =
    groupAlgebraDualK0 k H (resK0 k H.subtype _)
  rw [groupAlgebraDualK0_fdRepK0RingEquiv_of, resK0_fdRepK0RingEquiv_of,
    resK0_fdRepK0RingEquiv_of, groupAlgebraDualK0_fdRepK0RingEquiv_of]
  let Vres : FDRep k H := (Action.res (FGModuleCat k) H.subtype).obj V
  let W1 : FDRep k H :=
    (Action.res (FGModuleCat k) H.subtype).obj (FDRep.of (_root_.Representation.dual V.ρ))
  let W2 : FDRep k H := FDRep.of (_root_.Representation.dual Vres.ρ)
  let eDual : _root_.Representation.Equiv W1.ρ W2.ρ :=
    .mk (LinearEquiv.refl k (Module.Dual k V)) fun _ ↦
      LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  exact congrArg (fdRepK0RingEquiv k H) (ExactK0.of_congr.{u} (fdRepIsoOfReprEquiv eDual))

private theorem projective_asModule_dual {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : _root_.Representation k G V)
    [Module.Projective k[G] ρ.asModule] :
    Module.Projective k[G] ρ.dual.asModule := by
  have : Module.Finite k[G] ρ.asModule := Module.Finite.of_restrictScalars_finite k k[G] _
  have hdual : ρ.dual = _root_.Representation.linHom ρ (_root_.Representation.trivial k G k) := by
    ext; rfl
  rw [hdual]; infer_instance

private noncomputable def projObjToFDRepAsModuleEquiv {H : Type u} [Group H] [Finite H]
    (P : (finiteProjectiveModules k[H]).FullSubcategory) :
    _root_.Representation.asModule (projObjToFDRep P).ρ ≃ₗ[k[H]] P.obj :=
  let : Module k P.obj := Module.restrictScalars k k[H] P.obj
  have : IsScalarTower k k[H] P.obj := IsScalarTower.restrictScalars k k[H] P.obj
  TauCeti.Representation.ofModule'AsModuleEquiv P.obj

private noncomputable def projObjToFDRepIsoOfEquiv {H : Type u} [Group H] [Finite H]
    (P : (finiteProjectiveModules k[H]).FullSubcategory) (V : FDRep k H)
    (e : P.obj ≃ₗ[k[H]] _root_.Representation.asModule V.ρ) :
    projObjToFDRep P ≅ V :=
  let : Module k P.obj := Module.restrictScalars k k[H] P.obj
  have : IsScalarTower k k[H] P.obj := IsScalarTower.restrictScalars k k[H] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[H] P.obj
  (fdRepIsoOfAsModuleLinearEquiv ((projObjToFDRepAsModuleEquiv P).trans e)).trans
    (eqToIso (FDRep.of_ρ_eq_self V))

/-- Contragredient dual of a finitely generated projective `k[G]`-module `P`, bundled in
`finiteProjectiveModules` via `Representation.instProjectiveAsModuleLinHom`. -/
noncomputable def projDualObj (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (finiteProjectiveModules k[G]).FullSubcategory := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  let ρP := _root_.Representation.ofModule' (k := k) (G := G) P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  have : Module.Projective k[G] ρP.asModule :=
    Module.Projective.of_equiv (TauCeti.Representation.ofModule'AsModuleEquiv P.obj).symm
  exact ⟨ModuleCat.of k[G] ρP.dual.asModule, finiteProjectiveModules_iff.mpr
    ⟨Module.Finite.of_restrictScalars_finite k k[G] _, projective_asModule_dual ρP⟩⟩

/-- Underlying `k[G]`-module of the contragredient projective dual `TauCeti.projDualObj P`. -/
@[simp, grind =]
theorem projDualObj_obj (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    (projDualObj P).obj =
      (let : Module k P.obj := Module.restrictScalars k k[G] P.obj
      have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
      ModuleCat.of k[G]
        (_root_.Representation.dual
          (_root_.Representation.ofModule' (k := k) (G := G) P.obj)).asModule) := (rfl)

private noncomputable def projDualAdditiveInvariant :
    ExactK0.AdditiveInvariant (finiteProjectiveModulesExactStructure k[G])
      (ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) where
  obj P := ExactK0.of.{u} (projDualObj P)
  map_conflation {S} hS := by
    let : Module k S.X₁.obj := Module.restrictScalars k k[G] S.X₁.obj
    have : IsScalarTower k k[G] S.X₁.obj := IsScalarTower.restrictScalars k k[G] S.X₁.obj
    let : Module k S.X₂.obj := Module.restrictScalars k k[G] S.X₂.obj
    have : IsScalarTower k k[G] S.X₂.obj := IsScalarTower.restrictScalars k k[G] S.X₂.obj
    let : Module k S.X₃.obj := Module.restrictScalars k k[G] S.X₃.obj
    have : IsScalarTower k k[G] S.X₃.obj := IsScalarTower.restrictScalars k k[G] S.X₃.obj
    have hSE := (finiteProjectiveModulesExactStructure_conflation_iff k[G] S).mp hS
    have hfg_ex : Function.Exact (S.f.hom.hom.restrictScalars k)
        (S.g.hom.hom.restrictScalars k) :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSE.exact
    obtain ⟨hginj, hfsurj, hex⟩ := shortExact_dual_linearMap
      hSE.moduleCat_injective_f hSE.moduleCat_surjective_g hfg_ex
    let mkSub {A B : (finiteProjectiveModules k[G]).FullSubcategory} (h : A ⟶ B) :
        projDualObj B ⟶ projDualObj A :=
      let : Module k A.obj := Module.restrictScalars k k[G] A.obj
      have : IsScalarTower k k[G] A.obj := IsScalarTower.restrictScalars k k[G] A.obj
      let : Module k B.obj := Module.restrictScalars k k[G] B.obj
      have : IsScalarTower k k[G] B.obj := IsScalarTower.restrictScalars k k[G] B.obj
      ObjectProperty.homMk <| ModuleCat.ofHom <|
        _root_.Representation.IntertwiningMap.equivLinearMapAsModule
          (_root_.Representation.ofModule' (k := k) (G := G) B.obj).dual
          (_root_.Representation.ofModule' (k := k) (G := G) A.obj).dual
          { toLinearMap := Module.Dual.transpose (R := k) (h.hom.hom.restrictScalars k)
            isIntertwining' := fun x ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦ by
              simp [_root_.Representation.dual_apply, Module.Dual.transpose_apply,
                TauCeti.Representation.ofModule'_apply] }
    let fSub := mkSub S.g
    let gSub := mkSub S.f
    have hzero : fSub ≫ gSub = 0 := by
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_))
      let ρ₁ := _root_.Representation.ofModule' (k := k) (G := G) S.X₁.obj
      let ρ₃ := _root_.Representation.ofModule' (k := k) (G := G) S.X₃.obj
      apply ρ₁.dual.asModuleEquiv.injective; ext v
      have hLHS : (ρ₁.dual.asModuleEquiv ((fSub ≫ gSub).hom.hom φ)) v =
          (ρ₃.dual.asModuleEquiv φ) ((S.g.hom.hom.restrictScalars k)
            ((S.f.hom.hom.restrictScalars k) v)) := rfl
      have hRHS : (ρ₁.dual.asModuleEquiv ((0 : projDualObj S.X₃ ⟶ projDualObj S.X₁).hom.hom φ)) v =
          0 := rfl
      rw [hLHS, hRHS, hfg_ex.apply_apply_eq_zero v, map_zero]
    have hconf : (finiteProjectiveModulesExactStructure k[G]).Conflation
        (ShortComplex.mk fSub gSub hzero) :=
      (finiteProjectiveModulesExactStructure_conflation_iff k[G] _).mpr
        (ModuleCat.shortComplex_shortExact _ hex hginj hfsurj)
    simpa [add_comm] using ExactK0.of_conflation.{u} hconf

variable (k G) in
private noncomputable def projDualAddHom :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) →+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  ExactK0.lift.{u} (projDualAdditiveInvariant (k := k) (G := G))

private theorem cartanMap_projDualAddHom
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] (projDualAddHom k G u) = groupAlgebraDualK0 k G (cartanMap k[G] u) := by
  refine DFunLike.congr_fun (ExactK0.hom_ext
    (f := (cartanMap k[G]).comp (projDualAddHom k G))
    (g := (groupAlgebraDualK0 k G).toAddMonoidHom.comp (cartanMap k[G])) fun P ↦ ?_) u
  change cartanMap k[G] (projDualAddHom k G (ExactK0.of.{u} P)) =
    groupAlgebraDualK0 k G (cartanMap k[G] (ExactK0.of.{u} P))
  rw [projDualAddHom, ExactK0.lift_of, cartanMap_of_eq_fdRepK0RingEquiv_projObjToFDRep P,
    groupAlgebraDualK0_fdRepK0RingEquiv_of]
  change cartanMap k[G] (ExactK0.of.{u} (projDualObj P)) = _
  rw [cartanMap_of, fdRepK0RingEquiv_of]; rfl

private theorem projDualAddHom_involutive : Function.Involutive (projDualAddHom k G) := fun u ↦ by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projDualAddHom, cartanMap_projDualAddHom, groupAlgebraDualK0_apply_apply]

variable (k G) in
/-- **Contragredient duality on `K₀(proj k[G])`**, bundled as an involutive additive equivalence
sending `[P]` to `[P^*]`. -/
noncomputable def projDualK0 :
    ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) ≃+
      ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]) :=
  AddEquiv.ofBijective (projDualAddHom k G) projDualAddHom_involutive.bijective

/-- Evaluation of `TauCeti.projDualK0` on the class of a finitely generated projective
`k[G]`-module. -/
@[simp, grind =]
theorem projDualK0_of (P : (finiteProjectiveModules k[G]).FullSubcategory) :
    projDualK0 k G (ExactK0.of.{u} P) = ExactK0.of.{u} (projDualObj P) :=
  ExactK0.lift_of.{u} _ P

/-- Contragredient duality on `K₀(proj k[G])` is an involution. -/
theorem projDualK0_involutive : Function.Involutive (projDualK0 k G) := projDualAddHom_involutive

/-- Double contragredient duality on `K₀(proj k[G])` is the identity. -/
@[simp, grind =]
theorem projDualK0_apply_apply (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projDualK0 k G (projDualK0 k G u) = u := projDualK0_involutive u

/-- `TauCeti.projDualK0` is self-inverse as an additive equivalence. -/
@[simp, grind =]
theorem projDualK0_symm : (projDualK0 k G).symm = projDualK0 k G :=
  AddEquiv.ext fun u ↦ (projDualK0 k G).injective
    (by rw [AddEquiv.apply_symm_apply, projDualK0_apply_apply])

/-- **Contragredient duality commutes with `cartanMap`.** -/
@[simp, grind =]
theorem cartanMap_projDualK0 (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    cartanMap k[G] (projDualK0 k G u) = groupAlgebraDualK0 k G (cartanMap k[G] u) :=
  cartanMap_projDualAddHom u

/-- **Contragredient equivariance of the diagonal tensor action**: `(x • u)^* = x^* • u^*`. -/
@[simp, grind =]
theorem projDualK0_smul (x : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projDualK0 k G (x • u) = groupAlgebraDualK0 k G x • projDualK0 k G u := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projDualK0, cartanMap_smul, map_mul, cartanMap_smul, cartanMap_projDualK0]

/-- **Subgroup restriction commutes with contragredient duality on `K₀(proj)`.** -/
@[simp, grind =]
theorem projResK0_projDualK0 (H : Subgroup G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G])) :
    projResK0 k H (projDualK0 k G u) = projDualK0 k H (projResK0 k H u) := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := H)
  rw [cartanMap_projResK0, cartanMap_projDualK0, resK0_groupAlgebraDualK0, cartanMap_projDualK0,
    cartanMap_projResK0]

private theorem projectiveExtEuler_of_fdRepK0RingEquiv_of
    (P : (finiteProjectiveModules k[G]).FullSubcategory) (W : FDRep k G) :
    projectiveExtEuler k k[G] (ExactK0.of.{u} P) (fdRepK0RingEquiv k G (ExactK0.of.{u} W)) =
      (Module.finrank k (projObjToFDRep P ⟶ W) : ℤ) := by
  let VP : FDRep k G := projObjToFDRep P
  have : Module.Finite k[G] (_root_.Representation.asModule W.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let M_W : FGModuleCat.{u} k[G] := FGModuleCat.of k[G] (_root_.Representation.asModule W.ρ)
  rw [fdRepK0RingEquiv_of]
  change projectiveExtEuler k k[G] (ExactK0.of.{u} P) (ExactK0.of.{u} M_W) = _
  open scoped ModuleCat.Algebra in
  rw [projectiveExtEuler_of_of]
  let VP_rep := (forget₂ (FDRep k G) (Rep.{u} k G)).obj VP
  let W_rep := (forget₂ (FDRep k G) (Rep.{u} k G)).obj W
  let e1 : VP_rep.ρ.asModule ≃ₗ[k[G]] P.obj := projObjToFDRepAsModuleEquiv P
  let e234 : (VP_rep.ρ.asModule →ₗ[k[G]] W_rep.ρ.asModule) ≃ₗ[k] (VP ⟶ W) :=
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule VP_rep.ρ W_rep.ρ).symm.trans
      ((Rep.homLinearEquiv VP_rep W_rep).symm.trans (FDRep.forget₂HomLinearEquiv VP W))
  let : Module k M_W.obj := ModuleCat.moduleOfAlgebraModule M_W.obj
  have : IsScalarTower k k[G] M_W.obj := ModuleCat.isScalarTower_of_algebra_moduleCat M_W.obj
  let eW : M_W.obj ≃ₗ[k[G]] W_rep.ρ.asModule := LinearEquiv.refl k[G] _
  let ePre : (P.obj →ₗ[k[G]] M_W.obj) ≃ₗ[k] (VP_rep.ρ.asModule →ₗ[k[G]] W_rep.ρ.asModule) :=
    { toFun := fun φ ↦ eW.toLinearMap.comp (φ.comp e1.toLinearMap)
      invFun := fun ψ ↦ eW.symm.toLinearMap.comp (ψ.comp e1.symm.toLinearMap)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c φ ↦ LinearMap.ext fun x ↦ W_rep.ρ.asModuleEquiv.injective <| by
        have hL : eW ((c • φ) (e1 x)) = algebraMap k k[G] c • eW (φ (e1 x)) :=
          eW.map_smul (algebraMap k k[G] c) (φ (e1 x))
        change W_rep.ρ.asModuleEquiv (eW ((c • φ) (e1 x))) =
          W_rep.ρ.asModuleEquiv (c • eW (φ (e1 x)))
        rw [hL, _root_.Representation.asModuleEquiv_map_smul, W_rep.ρ.asAlgebraHom.commutes c]
        rfl
      left_inv := fun φ ↦ LinearMap.ext fun p ↦ congrArg φ (e1.apply_symm_apply p)
      right_inv := fun ψ ↦ LinearMap.ext fun x ↦ congrArg ψ (e1.symm_apply_apply x) }
  exact congrArg Nat.cast (ePre.trans e234).finrank_eq

private noncomputable def projExtEulerAddHom (A : Type u) [Ring A] [Algebra k A]
    [Module.Finite k A] :
    ExactK0.{u} (finiteProjectiveModulesExactStructure A) →+
      ExactK0.{u} (finiteModulesExactStructure A) →+ ℤ :=
  AddMonoidHom.mk' (fun u ↦ (projectiveExtEuler k A u).toAddMonoidHom) fun u₁ u₂ ↦
    AddMonoidHom.ext fun x ↦ by
      change projectiveExtEuler k A (u₁ + u₂) x =
        projectiveExtEuler k A u₁ x + projectiveExtEuler k A u₂ x
      rw [map_add, LinearMap.add_apply]

private theorem proj_fdRep_hom_ext₂ {H₁ H₂ : Type u} [Group H₁] [Group H₂] [Finite H₂]
    {f g : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H₁]) →+
      ExactK0.{u} (finiteModulesExactStructure k[H₂]) →+ ℤ}
    (h : ∀ (P : (finiteProjectiveModules k[H₁]).FullSubcategory) (W : FDRep k H₂),
      f (ExactK0.of.{u} P) (fdRepK0RingEquiv k H₂ (ExactK0.of.{u} W)) =
        g (ExactK0.of.{u} P) (fdRepK0RingEquiv k H₂ (ExactK0.of.{u} W))) :
    f = g :=
  ExactK0.hom_ext fun P ↦ hom_ext_fdRep_of (h P)

/-- **First Frobenius reciprocity for `projectiveExtEuler`**:
`χ_G(Ind_H^G w, x) = χ_H(w, Res_H^G x)`. -/
@[simp, grind =]
theorem projectiveExtEuler_projIndK0_left (H : Subgroup G)
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H]))
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    projectiveExtEuler k k[G] (projIndK0 k H w) x =
      projectiveExtEuler k k[H] w (resK0 k H.subtype x) := by
  refine AddMonoidHom.ext_iff₂.1
    (proj_fdRep_hom_ext₂
      (f := (projExtEulerAddHom (k := k) k[G]).comp (projIndK0 k H))
      (g := (projExtEulerAddHom (k := k) k[H]).compl₂ (resK0 k H.subtype))
      fun Q B ↦ ?_) w x
  change projectiveExtEuler k k[G] (projIndK0 k H (ExactK0.of.{u} Q)) _ =
    projectiveExtEuler k k[H] (ExactK0.of.{u} Q) (resK0 k H.subtype _)
  rw [projIndK0_of, resK0_fdRepK0RingEquiv_of, projectiveExtEuler_of_fdRepK0RingEquiv_of,
    projectiveExtEuler_of_fdRepK0RingEquiv_of]
  let : Module k Q.obj := Module.restrictScalars k k[H] Q.obj
  have : IsScalarTower k k[H] Q.obj := IsScalarTower.restrictScalars k k[H] Q.obj
  let VQ : FDRep k H := projObjToFDRep Q
  let Pind := (MonoidAlgebra.mapDomainRingHom k H.subtype
    ).finiteProjectiveModulesExtendScalars.obj Q
  let eForget : _root_.Representation.Equiv (indFDRep VQ).ρ
      (Rep.ind H.subtype ((forget₂ (FDRep k H) (Rep.{u} k H)).obj VQ)).ρ :=
    FDRep.forget₂_ρ (indFDRep VQ) ▸ indFDRepForgetEquiv VQ
  let iObj : Pind.obj ≅
      ModuleCat.of k[G] (BalancedExtension (MonoidAlgebra.mapDomainRingHom k H.subtype) Q.obj) :=
    eqToIso ((MonoidAlgebra.mapDomainRingHom k H.subtype
      ).finiteProjectiveModulesExtendScalars_obj_obj Q)
  let eMod : Pind.obj ≃ₗ[k[G]] _root_.Representation.asModule (indFDRep VQ).ρ :=
    iObj.toLinearEquiv.trans
      ((balancedExtensionEquivIndAsModule k Q.obj).trans
        (TauCeti.Representation.asModuleLinearEquivOfEquiv eForget.symm))
  have iFD : projObjToFDRep Pind ≅ indFDRep VQ := projObjToFDRepIsoOfEquiv Pind (indFDRep VQ) eMod
  rw [(Linear.homCongr k iFD (Iso.refl B)).finrank_eq, FDRep.finrank_hom_indFDRep VQ B]

/-- **Second Frobenius reciprocity for `projectiveExtEuler`**:
`χ_G(u, Ind_H^G y) = χ_H(Res_H^G u, y)`. -/
@[simp, grind =]
theorem projectiveExtEuler_indK0_right (H : Subgroup G)
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
    (y : ExactK0.{u} (finiteModulesExactStructure k[H])) :
    projectiveExtEuler k k[G] u (indK0 k H y) =
      projectiveExtEuler k k[H] (projResK0 k H u) y := by
  refine AddMonoidHom.ext_iff₂.1
    (proj_fdRep_hom_ext₂
      (f := (projExtEulerAddHom (k := k) k[G]).compl₂ (indK0 k H))
      (g := (projExtEulerAddHom (k := k) k[H]).comp (projResK0 k H))
      fun P A ↦ ?_) u y
  change projectiveExtEuler k k[G] (ExactK0.of.{u} P) (indK0 k H _) =
    projectiveExtEuler k k[H] (projResK0 k H (ExactK0.of.{u} P)) _
  rw [indK0_fdRepK0RingEquiv_of, projResK0_of, projectiveExtEuler_of_fdRepK0RingEquiv_of,
    projectiveExtEuler_of_fdRepK0RingEquiv_of]
  let VP : FDRep k G := projObjToFDRep P
  let eRes : ((ModuleCat.restrictScalars
      (MonoidAlgebra.mapDomainRingHom k H.subtype)).obj P.obj) ≃ₗ[k[H]]
      _root_.Representation.asModule (Subgroup.resFDRep H VP).ρ :=
    _root_.Representation.linearEquivAsModuleComp VP.ρ H.subtype
      (fun r x ↦ ModuleCat.restrictScalars.smul_def _ r x)
      (projObjToFDRepAsModuleEquiv P).symm
  let iRes : projObjToFDRep ((projResFunctor k H).obj P) ≅ Subgroup.resFDRep H VP :=
    projObjToFDRepIsoOfEquiv _ _ ((projResFunctorObjIso k H P).toLinearEquiv.trans eRes)
  rw [(Linear.homCongr k iRes (Iso.refl A)).finrank_eq, FDRep.finrank_hom_resFDRep A VP]

/-- **Tensor-dual adjunction for `projectiveExtEuler`**:
`χ_G(y • u, x) = χ_G(u, y^* * x)`. -/
theorem projectiveExtEuler_smul_left
    (y : ExactK0.{u} (finiteModulesExactStructure k[G]))
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    projectiveExtEuler k k[G] (y • u) x =
      projectiveExtEuler k k[G] u (groupAlgebraDualK0 k G y * x) := by
  refine AddMonoidHom.ext_iff₂.1
    (proj_fdRep_hom_ext₂
      (f := (projExtEulerAddHom (k := k) k[G]).comp (groupAlgebraProjSMulHom k G y))
      (g := (projExtEulerAddHom (k := k) k[G]).compl₂
        (AddMonoidHom.mul (groupAlgebraDualK0 k G y)))
      fun P X ↦ ?_) u x
  refine DFunLike.congr_fun (hom_ext_fdRep_of
    (f := ((projectiveExtEuler k k[G]).flip
      (fdRepK0RingEquiv k G (ExactK0.of.{u} X))).toAddMonoidHom.comp
        ((groupAlgebraProjSMulHom k G).flip (ExactK0.of.{u} P)))
    (g := (projectiveExtEuler k k[G] (ExactK0.of.{u} P)).toAddMonoidHom.comp
      (((AddMonoidHom.mul (R := ExactK0.{u} (finiteModulesExactStructure k[G]))).flip
        (fdRepK0RingEquiv k G (ExactK0.of.{u} X))).comp
          (groupAlgebraDualK0 k G).toAddMonoidHom))
    fun Y ↦ ?_) y
  change projectiveExtEuler k k[G] (fdRepK0RingEquiv k G (ExactK0.of.{u} Y) • ExactK0.of.{u} P) _ =
    projectiveExtEuler k k[G] (ExactK0.of.{u} P)
      (groupAlgebraDualK0 k G (fdRepK0RingEquiv k G (ExactK0.of.{u} Y)) * _)
  rw [fdRepK0RingEquiv_of_smul_of, groupAlgebraDualK0_fdRepK0RingEquiv_of, ← map_mul,
    ExactK0.of_mul_of, projectiveExtEuler_of_fdRepK0RingEquiv_of,
    projectiveExtEuler_of_fdRepK0RingEquiv_of]
  let VP : FDRep k G := projObjToFDRep P
  let YVP : FDRep k G := Y ⊗ VP
  have iYVP : projObjToFDRep (fdRepTensorProjObj Y P) ≅ YVP :=
    projObjToFDRepIsoOfEquiv _ _ (eqToIso (fdRepTensorProjObj_obj Y P)).toLinearEquiv
  rw [(Linear.homCongr k iYVP (Iso.refl X)).finrank_eq,
    ← FDRep.finrank_invariants_dual_tprod, ← FDRep.finrank_invariants_dual_tprod]
  let eDualSwap : (_root_.Representation.dual YVP.ρ).Equiv
      (fdRepDualObj VP ⊗ fdRepDualObj Y : FDRep k G).ρ :=
    (dualDistribReprEquiv Y VP).symm.trans
      (_root_.Representation.TensorProduct.comm (fdRepDualObj Y).ρ (fdRepDualObj VP).ρ)
  let eTot : (_root_.Representation.tprod (_root_.Representation.dual YVP.ρ) X.ρ).Equiv
      (_root_.Representation.tprod (_root_.Representation.dual VP.ρ)
        (_root_.Representation.tprod (_root_.Representation.dual Y.ρ) X.ρ)) :=
    (_root_.Representation.Equiv.tprod eDualSwap (.refl X.ρ)).trans
      (_root_.Representation.TensorProduct.assoc (fdRepDualObj VP).ρ (fdRepDualObj Y).ρ X.ρ)
  exact congrArg Nat.cast eTot.invariantsLinearEquiv.finrank_eq

private theorem finrank_invariants_dual_of_projective
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : _root_.Representation k G V) [Module.Projective k[G] ρ.asModule] :
    Module.finrank k ρ.dual.invariants = Module.finrank k ρ.invariants := by
  have hle : ∀ {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : _root_.Representation k G W) [Module.Projective k[G] σ.asModule],
      Module.finrank k σ.invariants ≤ Module.finrank k σ.dual.invariants := by
    intro W _ _ _ σ _
    let := Fintype.ofFinite G
    have hnorm_inv : ∀ g : G, σ.norm ∘ₗ σ g = σ.norm := fun g ↦
      LinearMap.ext fun w ↦ by
        simp only [LinearMap.comp_apply, _root_.Representation.norm, LinearMap.sum_apply]
        exact Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _
          fun x ↦ by simp [mul_apply_eq_comp]
    let ν : _root_.Representation.Coinvariants σ →ₗ[k] W :=
      _root_.Representation.Coinvariants.lift σ σ.norm hnorm_inv
    have hrange_ν : LinearMap.range ν = σ.invariants := by
      have hr : LinearMap.range ν = LinearMap.range σ.norm := by
        ext y; simp only [LinearMap.mem_range]
        exact ⟨fun ⟨q, hq⟩ ↦ by
          obtain ⟨w, rfl⟩ := _root_.Representation.Coinvariants.mk_surjective σ q; exact ⟨w, hq⟩,
          fun ⟨w, hw⟩ ↦ ⟨_root_.Representation.Coinvariants.mk σ w, hw⟩⟩
      rw [hr, _root_.Representation.range_norm_eq_invariants_of_projective σ]
    let eDual : Module.Dual k (_root_.Representation.Coinvariants σ) ≃ₗ[k] σ.dual.invariants :=
      { toFun := fun φ ↦
          ⟨φ ∘ₗ _root_.Representation.Coinvariants.mk σ,
            TauCeti.Representation.mem_invariants_dual_iff.mpr fun g u ↦ by
              simp [_root_.Representation.Coinvariants.mk_self_apply]⟩
        invFun := fun ψ ↦
          _root_.Representation.Coinvariants.lift σ ψ.val fun g ↦
            LinearMap.ext fun u ↦ TauCeti.Representation.apply_of_mem_invariants_dual ψ.property g u
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun φ ↦ LinearMap.ext fun q ↦ by
          obtain ⟨u, rfl⟩ := _root_.Representation.Coinvariants.mk_surjective σ q; rfl
        right_inv := fun ψ ↦ Subtype.ext (LinearMap.ext fun u ↦ rfl) }
    rw [← eDual.finrank_eq, Subspace.dual_finrank_eq, ← hrange_ν]
    exact ν.finrank_range_le
  have : Module.Projective k[G] ρ.dual.asModule := projective_asModule_dual ρ
  exact le_antisymm ((hle ρ.dual).trans_eq
    (reprEvalEquiv ρ).invariantsLinearEquiv.symm.finrank_eq) (hle ρ)

/-- **Contragredient invariance of `projectiveExtEuler`**: `χ_G(u^*, x^*) = χ_G(u, x)`. -/
@[simp, grind =]
theorem projectiveExtEuler_projDualK0_groupAlgebraDualK0
    (u : ExactK0.{u} (finiteProjectiveModulesExactStructure k[G]))
    (x : ExactK0.{u} (finiteModulesExactStructure k[G])) :
    projectiveExtEuler k k[G] (projDualK0 k G u) (groupAlgebraDualK0 k G x) =
      projectiveExtEuler k k[G] u x := by
  refine AddMonoidHom.ext_iff₂.1
    (proj_fdRep_hom_ext₂
      (f := ((projExtEulerAddHom (k := k) k[G]).comp
        (projDualK0 k G).toAddMonoidHom).compl₂ (groupAlgebraDualK0 k G).toAddMonoidHom)
      (g := projExtEulerAddHom (k := k) k[G])
      fun P X ↦ ?_) u x
  change projectiveExtEuler k k[G] (projDualK0 k G (ExactK0.of.{u} P))
    (groupAlgebraDualK0 k G _) = projectiveExtEuler k k[G] (ExactK0.of.{u} P) _
  rw [projDualK0_of, groupAlgebraDualK0_fdRepK0RingEquiv_of,
    projectiveExtEuler_of_fdRepK0RingEquiv_of, projectiveExtEuler_of_fdRepK0RingEquiv_of]
  let VP : FDRep k G := projObjToFDRep P
  let ρVP : _root_.Representation k G VP := VP.ρ
  let ρX : _root_.Representation k G X := X.ρ
  have iDualP : projObjToFDRep (projDualObj P) ≅ FDRep.of ρVP.dual :=
    projObjToFDRepIsoOfEquiv _ _ (eqToIso (projDualObj_obj P)).toLinearEquiv
  rw [(Linear.homCongr k iDualP (Iso.refl (FDRep.of ρX.dual))).finrank_eq,
    ← FDRep.finrank_invariants_dual_tprod, ← FDRep.finrank_invariants_dual_tprod]
  have : Module.Projective k[G] ρVP.asModule :=
    Module.Projective.of_equiv (projObjToFDRepAsModuleEquiv P).symm
  have : Module.Projective k[G] ρVP.dual.asModule := projective_asModule_dual ρVP
  let W : _root_.Representation k G (Module.Dual k VP ⊗[k] X) :=
    _root_.Representation.tprod ρVP.dual ρX
  have : Module.Projective k[G] W.asModule := inferInstance
  let eChain : (_root_.Representation.tprod ρVP.dual.dual ρX.dual).Equiv W.dual :=
    ((_root_.Representation.Equiv.tprod (reprEvalEquiv ρVP).symm (.refl ρX.dual)).trans
      (_root_.Representation.TensorProduct.comm ρVP ρX.dual)).trans
      (_root_.Representation.dualTprodEquivDualDualTprod ρVP ρX)
  have hLHS : ((_root_.Representation.dual (FDRep.of ρVP.dual).ρ).tprod
      (FDRep.of ρX.dual).ρ) = (_root_.Representation.tprod ρVP.dual.dual ρX.dual) := by
    rw [FDRep.of_ρ', FDRep.of_ρ']
  rw [hLHS, eChain.invariantsLinearEquiv.finrank_eq,
    finrank_invariants_dual_of_projective (V := Module.Dual k VP ⊗[k] X) W]

/-- **Subgroup induction commutes with contragredient duality on `G₀`.** -/
@[simp, grind =]
theorem indK0_groupAlgebraDualK0 (H : Subgroup G)
    (y : ExactK0.{u} (finiteModulesExactStructure k[H])) :
    indK0 k H (groupAlgebraDualK0 k H y) = groupAlgebraDualK0 k G (indK0 k H y) := by
  apply projectiveExtEuler_groupAlgebra_flip_injective (k := k) (G := G)
  ext u; simp only [LinearMap.flip_apply]
  calc projectiveExtEuler k k[G] u (indK0 k H (groupAlgebraDualK0 k H y))
      = projectiveExtEuler k k[H] (projResK0 k H u) (groupAlgebraDualK0 k H y) :=
        projectiveExtEuler_indK0_right H u _
    _ = projectiveExtEuler k k[H] (projResK0 k H (projDualK0 k G u)) y := by
        rw [← projectiveExtEuler_projDualK0_groupAlgebraDualK0, projResK0_projDualK0,
          groupAlgebraDualK0_apply_apply]
    _ = projectiveExtEuler k k[G] u (groupAlgebraDualK0 k G (indK0 k H y)) := by
        rw [← projectiveExtEuler_indK0_right, ← projectiveExtEuler_projDualK0_groupAlgebraDualK0,
          projDualK0_apply_apply]

/-- **Subgroup induction commutes with contragredient duality on `K₀(proj)`.** -/
@[simp, grind =]
theorem projIndK0_projDualK0 (H : Subgroup G)
    (w : ExactK0.{u} (finiteProjectiveModulesExactStructure k[H])) :
    projIndK0 k H (projDualK0 k H w) = projDualK0 k G (projIndK0 k H w) := by
  apply cartanMap_groupAlgebra_injective (k := k) (G := G)
  rw [cartanMap_projIndK0, cartanMap_projDualK0, indK0_groupAlgebraDualK0, cartanMap_projDualK0,
    cartanMap_projIndK0]

end DualityAndFrobeniusReciprocity

end TauCeti
