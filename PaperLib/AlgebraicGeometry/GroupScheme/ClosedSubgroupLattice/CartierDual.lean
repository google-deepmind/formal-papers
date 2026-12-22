module

public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree

import PaperLib.AlgebraicGeometry.GroupScheme.ClosedSubgroupLattice.Basic
import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Rank
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.RingTheory.Flat.Extensions

/-!
# Cartier-Dual Exactness for Finite Locally Free Commutative Affine Group Schemes

Over an affine base `Spec R` for any commutative ring `R`, the category
`TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has zero object
`trivialObj R` preserved by Cartier duality, automatic finiteness and local finite presentation of
all morphisms, finite locally free kernels `kerObj R f` of flat morphisms dualizing to categorical
cokernels, and exactness for faithfully flat surjections (isogenies): `f` is the cokernel of
`kerι R f`, its Cartier dual `(cartierDualFunctor R).map f.op` is both the categorical kernel of
`(cartierDualFunctor R).map (kerι R f).op` and a closed immersion on underlying schemes, and local
ranks multiply as `rk(G^D) = rk(H^D) * rk(K^D)`. Over `Spec ℤ`, the quotient homomorphism of
constant cyclic group schemes `ℤ/(2n)ℤ ↠ ℤ/nℤ` (`n ≥ 2`) provides a nontrivial degree-`2` isogeny
whose Cartier dual transports to a closed immersion `μ_n ↪ μ_{2n}` of rank `n` inside rank `2n`.

## Main declarations

* `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.forgetToGrp`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.trivialObj`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.kerObj`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.kerι`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isLimitKerFork`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isColimitCartierDualKerι`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isColimitCokernelCoforkOfFlatOfSurjective`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isLimitCartierDualKernelFork`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.isClosedImmersion_cartierDual_map`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.closedSubgroupCartierDual`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.finrank_cartierDual_eq_mul`,
  `TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat.constDoubleQuotHom`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Opposite ZeroObject
open scoped TensorProduct

namespace TauCeti

universe u

namespace FiniteLocallyFreeCommAffineGroupSchemeCat

/-! ### Cartier-dual exactness: faithfully flat cokernels and closed-immersion kernels -/

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat

section AlgebraicSplitDual

private lemma convDual_map_surjective_of_faithfullyFlat {R : Type u} [CommRing R]
    {A B : Type u} [CommRing A] [CommRing B] [HopfAlgebra R A] [HopfAlgebra R B]
    [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B]
    (p : A →ₐc[R] B) (hff : p.toAlgHom.toRingHom.FaithfullyFlat) :
    Function.Surjective (ConvolutionDual.map R p) := by
  let _ : Algebra A B := p.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' p.toAlgHom.comp_algebraMap.symm
  have : Module.FaithfullyFlat A B := hff
  let fA : A →ₗ[A] B := Algebra.linearMap A B
  let C := B ⧸ LinearMap.range fA
  have hC_flat_A : Module.Flat A C := by
    refine Module.Flat.of_exact_of_lTensor_quotient_injective fA
      (Submodule.mkQ (LinearMap.range fA))
      (LinearMap.exact_map_mkQ_range fA) (Submodule.mkQ_surjective _) ?_
    intro J _
    have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (A ⧸ J)
    have hcomp :
        (TensorProduct.comm A (A ⧸ J) B).toLinearMap ∘ₗ
          LinearMap.lTensor (A ⧸ J) fA ∘ₗ (TensorProduct.rid A (A ⧸ J)).symm.toLinearMap =
        TensorProduct.mk A B (A ⧸ J) 1 := by
      apply LinearMap.ext; intro q; simp [fA]
    have hinj2 : Function.Injective
        ((TensorProduct.comm A (A ⧸ J) B).toLinearMap ∘ₗ
          LinearMap.lTensor (A ⧸ J) fA ∘ₗ (TensorProduct.rid A (A ⧸ J)).symm.toLinearMap) := by
      rwa [hcomp]
    intro x y hxy
    apply (TensorProduct.rid A (A ⧸ J)).injective
    exact hinj2 (by simpa using congrArg (TensorProduct.comm A (A ⧸ J) B) hxy)
  have : Module.Flat R A := inferInstance
  have _ : Module.Flat R C := Module.Flat.trans R A C
  let pL : A →ₗ[R] B := p.toAlgHom.toLinearMap
  let CR := B ⧸ LinearMap.range pL
  have hrange : Submodule.restrictScalars R (LinearMap.range fA) = LinearMap.range pL := by
    ext b; simp only [Submodule.restrictScalars_mem, LinearMap.mem_range]; rfl
  let eC : C ≃ₗ[R] CR :=
    Submodule.Quotient.equiv (Submodule.restrictScalars R (LinearMap.range fA))
      (LinearMap.range pL) (LinearEquiv.refl R B) (by simpa using hrange)
  have : Module.Flat R CR := Module.Flat.of_linearEquiv eC.symm
  have : Module.FinitePresentation R B := Module.finitePresentation_of_projective R B
  have hfg : (LinearMap.range pL).FG := by
    rw [← Submodule.map_top]; exact (Module.finite_def.mp ‹Module.Finite R A›).map pL
  have : Module.FinitePresentation R CR :=
    Module.finitePresentation_of_surjective (Submodule.mkQ (LinearMap.range pL))
      (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact hfg)
  have : Module.Projective R CR := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Submodule.mkQ (LinearMap.range pL)) LinearMap.id (Submodule.mkQ_surjective _)
  have hp_inj : Function.Injective pL := hff.injective
  let projRange : B →ₗ[R] LinearMap.range pL :=
    { toFun := fun b ↦ ⟨b - s (Submodule.mkQ (LinearMap.range pL) b),
        (Submodule.Quotient.mk_eq_zero _).mp (by
          change Submodule.mkQ (LinearMap.range pL) _ = 0
          rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self])⟩
      map_add' := fun x y ↦ by ext; simp; abel
      map_smul' := fun r x ↦ by ext; simp [smul_sub] }
  let r : B →ₗ[R] A := (LinearEquiv.ofInjective pL hp_inj).symm.toLinearMap ∘ₗ projRange
  have hrp : ∀ a : A, r (p a) = a := fun a ↦ hp_inj <| by
    have hmem : Submodule.mkQ (LinearMap.range pL) (p a) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩
    have hval : (projRange (p a)).val = p a := by
      change p a - s (Submodule.mkQ (LinearMap.range pL) (p a)) = p a
      rw [hmem, map_zero, sub_zero]
    exact (congrArg Subtype.val
      (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective pL hp_inj)
        (projRange (p a)))).trans hval
  intro φ
  refine ⟨WithConv.toConv (φ.ofConv ∘ₗ r), WithConv.ofConv_injective <| by
    ext a; rw [ConvolutionDual.map_apply_apply]; exact congrArg φ.ofConv (hrp a)⟩

private noncomputable def equivOpIsColimitCokernelOfIsLimitKernel
    {C D : Type*} [Category* C] [HasZeroMorphisms C] [Category* D] [HasZeroMorphisms D]
    (e : Cᵒᵖ ≌ D) [e.functor.PreservesZeroMorphisms]
    {X Y K : C} {f : X ⟶ Y} {i : K ⟶ X} (w : i ≫ f = 0)
    (hlim : IsLimit (KernelFork.ofι i w))
    (hw : e.functor.map f.op ≫ e.functor.map i.op = 0) :
    IsColimit (CokernelCofork.ofπ (e.functor.map i.op) hw) := by
  have : Mono i := Fork.IsLimit.mono hlim
  have : e.functor.IsEquivalence := e.isEquivalence_functor
  have hff := e.fullyFaithfulFunctor
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {W} u hu ↦ ?_
  have hv : (hff.preimage (u ≫ (e.counitIso.app W).inv)).unop ≫ f = 0 := by
    apply Quiver.Hom.op_inj
    apply hff.map_injective
    rw [op_comp, e.functor.map_comp, Quiver.Hom.op_unop, hff.map_preimage,
      op_zero, e.functor.map_zero, ← Category.assoc, hu, zero_comp]
  let l := KernelFork.IsLimit.lift' hlim (hff.preimage (u ≫ (e.counitIso.app W).inv)).unop hv
  refine ⟨e.functor.map l.val.op ≫ (e.counitIso.app W).hom, ?_⟩
  change e.functor.map i.op ≫ e.functor.map l.val.op ≫ (e.counitIso.app W).hom = u
  rw [← Category.assoc, ← e.functor.map_comp, ← op_comp]
  have hl' : l.val ≫ i = (hff.preimage (u ≫ (e.counitIso.app W).inv)).unop := l.property
  rw [hl', Quiver.Hom.op_unop, hff.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private noncomputable def equivOpIsLimitKernelOfIsColimitCokernel
    {C D : Type*} [Category* C] [HasZeroMorphisms C] [Category* D] [HasZeroMorphisms D]
    (e : Cᵒᵖ ≌ D) [e.functor.PreservesZeroMorphisms]
    {K X Y : C} {i : K ⟶ X} {f : X ⟶ Y} (w : i ≫ f = 0)
    (hcolim : IsColimit (CokernelCofork.ofπ f w))
    (hw : e.functor.map f.op ≫ e.functor.map i.op = 0) :
    IsLimit (KernelFork.ofι (e.functor.map f.op) hw) := by
  have : Epi f := Cofork.IsColimit.epi hcolim
  have : e.functor.IsEquivalence := e.isEquivalence_functor
  have hff := e.fullyFaithfulFunctor
  refine KernelFork.IsLimit.ofι' _ _ fun {W} u hu ↦ ?_
  have hv : i ≫ (hff.preimage ((e.counitIso.app W).hom ≫ u)).unop = 0 := by
    apply Quiver.Hom.op_inj
    apply hff.map_injective
    rw [op_comp, e.functor.map_comp, Quiver.Hom.op_unop, hff.map_preimage,
      op_zero, e.functor.map_zero, Category.assoc, hu, comp_zero]
  let l := CokernelCofork.IsColimit.desc' hcolim
    (hff.preimage ((e.counitIso.app W).hom ≫ u)).unop hv
  refine ⟨(e.counitIso.app W).inv ≫ e.functor.map l.val.op, ?_⟩
  change ((e.counitIso.app W).inv ≫ e.functor.map l.val.op) ≫ e.functor.map f.op = u
  rw [Category.assoc, ← e.functor.map_comp, ← op_comp]
  have hl' : f ≫ l.val = (hff.preimage ((e.counitIso.app W).hom ≫ u)).unop := l.property
  rw [hl', Quiver.Hom.op_unop, hff.map_preimage, Iso.inv_hom_id_assoc]

end AlgebraicSplitDual

variable (R : Type u) [CommRing R]

/-- Canonical full and faithful forgetful functor from finite locally free commutative affine group
schemes over `Spec R` to `Grp (Over (Spec R))`. -/
noncomputable abbrev forgetToGrp :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) ⥤
      Grp (Over (Spec (CommRingCat.of R))) :=
  (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι ⋙
    (affineGroupSchemeProperty (CommRingCat.of R)).ι

/-- The trivial group scheme `Spec R` bundled as an object of
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
@[expose]
noncomputable def trivialObj :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  ⟨⟨Grp.trivial (Over (Spec (CommRingCat.of R))),
      (affineGroupSchemeProperty_iff _).mpr
        (inferInstanceAs (IsAffine (Spec (CommRingCat.of R))))⟩,
    (finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mpr
      ⟨inferInstanceAs (IsFinite (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (Flat (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec (CommRingCat.of R)))),
       inferInstanceAs (IsCommMonObj (𝟙_ (Over (Spec (CommRingCat.of R)))))⟩⟩

/-- The underlying group scheme of `trivialObj R` is `Grp.trivial (Over (Spec R))`. -/
@[simp]
theorem trivialObj_obj_obj :
    (trivialObj R).obj.obj = Grp.trivial (Over (Spec (CommRingCat.of R))) := rfl

/-- The forgetful image of `trivialObj R` is `Grp.trivial (Over (Spec R))`. -/
theorem forgetToGrp_trivialObj :
    (forgetToGrp R).obj (trivialObj R) = Grp.trivial (Over (Spec (CommRingCat.of R))) := rfl

/-- `trivialObj R` is a zero object of
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
theorem isZero_trivialObj : IsZero (trivialObj R) := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  refine ⟨fun Y ↦ ⟨⟨hff.preimage 0⟩,
      fun g ↦ hff.map_injective ((Grp.isZero_trivial _).eq_of_src _ _)⟩,
    fun Y ↦ ⟨⟨hff.preimage 0⟩,
      fun g ↦ hff.map_injective ((Grp.isZero_trivial _).eq_of_tgt _ _)⟩⟩

/-- `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has a zero object. -/
noncomputable instance instHasZeroObject :
    HasZeroObject (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :=
  ⟨trivialObj R, isZero_trivialObj R⟩

/-- `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has zero morphisms. -/
noncomputable instance instHasZeroMorphisms :
    HasZeroMorphisms (FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)) :=
  HasZeroObject.zeroMorphismsOfZeroObject

/-- `forgetToGrp R` preserves zero morphisms. -/
noncomputable instance instPreservesZeroMorphismsForgetToGrp :
    (forgetToGrp R).PreservesZeroMorphisms where
  map_zero X Y := by
    let Z : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) := 0
    have hZ : IsZero ((forgetToGrp R).obj Z) :=
      (Grp.isZero_trivial _).of_iso
        ((forgetToGrp R).mapIso ((isZero_zero _).iso (isZero_trivialObj R)))
    have h0 : (0 : X ⟶ Y) = (0 : X ⟶ Z) ≫ (0 : Z ⟶ Y) := by simp
    rw [h0, Functor.map_comp, hZ.eq_of_tgt ((forgetToGrp R).map (0 : X ⟶ Z)) 0, zero_comp]

/-- `cartierDualFunctor R` preserves zero morphisms. -/
noncomputable instance instPreservesZeroMorphismsCartierDualFunctor :
    (cartierDualFunctor R).PreservesZeroMorphisms := by
  have : (cartierDualFunctor R).IsEquivalence := (cartierDuality R).isEquivalence_functor
  infer_instance

/-- Cartier duality preserves the zero object `trivialObj R`. -/
theorem isZero_cartierDual_trivialObj : IsZero (cartierDual R (trivialObj R)) := by
  have : (cartierDualFunctor R).IsEquivalence := (cartierDuality R).isEquivalence_functor
  exact Functor.map_isZero (cartierDualFunctor R) (isZero_trivialObj R).op

section Morphisms

variable {R}
variable {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H)

/-- Every object of `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has commutative
underlying group object in `Over (Spec R)`. -/
instance isCommMonObj_forgetToGrp_obj : IsCommMonObj ((forgetToGrp R).obj G).X :=
  inferInstanceAs (IsCommMonObj G.obj.obj.X)

/-- Every object of `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has separated
structural morphism over `Spec R`. -/
instance isSeparated_forgetToGrp_obj_hom : IsSeparated ((forgetToGrp R).obj G).X.hom := by
  change IsSeparated G.obj.obj.X.hom
  have : IsAffineHom G.obj.obj.X.hom := isAffineHom_of_isAffine G.obj.obj.X.hom
  infer_instance

/-- Every morphism in `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has finite
underlying scheme morphism. -/
instance isFinite_forgetToGrp_map : IsFinite ((forgetToGrp R).map f).hom.hom.left := by
  have hcomp : ((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom = G.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map f).hom.hom
  have : IsFinite (((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom) := by
    rw [hcomp]; infer_instance
  exact IsFinite.of_comp ((forgetToGrp R).map f).hom.hom.left H.obj.obj.X.hom

/-- Every morphism in `FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has underlying
scheme morphism locally of finite presentation. -/
instance locallyOfFinitePresentation_forgetToGrp_map :
    LocallyOfFinitePresentation ((forgetToGrp R).map f).hom.hom.left := by
  have hcomp : ((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom = G.obj.obj.X.hom :=
    Over.w ((forgetToGrp R).map f).hom.hom
  have : LocallyOfFinitePresentation (((forgetToGrp R).map f).hom.hom.left ≫ H.obj.obj.X.hom) := by
    rw [hcomp]; infer_instance
  exact locallyOfFinitePresentation_of_comp ((forgetToGrp R).map f).hom.hom.left H.obj.obj.X.hom

end Morphisms

section FlatKernel

variable {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
  (f : G ⟶ H) [Flat ((forgetToGrp R).map f).hom.hom.left]

/-- For a flat morphism `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`, its scheme-theoretic kernel
`kernel ((forgetToGrp R).map f)` bundled in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
@[expose]
noncomputable def kerObj :
    FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R) :=
  let f' := (forgetToGrp R).map f
  have hfin : IsFinite (kernel f').X.hom := inferInstance
  have haff : IsAffine (kernel f').X.left := isAffine_of_isAffineHom (kernel f').X.hom
  have hcomm : IsCommMonObj (kernel f').X := GroupScheme.isCommMonObj_kernel f'
  ⟨⟨kernel f', (affineGroupSchemeProperty_iff _).mpr haff⟩,
    (finiteLocallyFreeCommAffineGroupSchemeProperty_iff _ _).mpr
      ⟨hfin, inferInstance, inferInstance, hcomm⟩⟩

/-- The underlying group scheme of `kerObj R f` is `kernel ((forgetToGrp R).map f)`. -/
@[simp]
theorem kerObj_obj_obj :
    (kerObj R f).obj.obj = kernel ((forgetToGrp R).map f) := rfl

/-- The forgetful image of `kerObj R f` is `kernel ((forgetToGrp R).map f)`. -/
theorem forgetToGrp_kerObj :
    (forgetToGrp R).obj (kerObj R f) = kernel ((forgetToGrp R).map f) := rfl

/-- The canonical kernel inclusion `kerObj R f ⟶ G` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
@[expose]
noncomputable def kerι : kerObj R f ⟶ G :=
  ObjectProperty.homMk (ObjectProperty.homMk (kernel.ι ((forgetToGrp R).map f)))

/-- The underlying group-scheme homomorphism of `kerι R f` is `kernel.ι f.hom.hom`. -/
@[simp]
theorem kerι_hom_hom : (kerι R f).hom.hom = kernel.ι f.hom.hom := rfl

/-- The forgetful image of `kerι R f` is `kernel.ι ((forgetToGrp R).map f)`. -/
theorem forgetToGrp_kerι : (forgetToGrp R).map (kerι R f) = kernel.ι ((forgetToGrp R).map f) :=
  rfl

/-- The kernel inclusion `kerι R f` is a closed immersion on underlying schemes. -/
instance isClosedImmersion_kerι :
    IsClosedImmersion ((forgetToGrp R).map (kerι R f)).hom.hom.left := by
  rw [forgetToGrp_kerι]
  exact ClosedSubgroupScheme.isClosedImmersion_kernel_ι_left ((forgetToGrp R).map f)

/-- The kernel inclusion `kerι R f` composes with `f` to `0`. -/
@[reassoc (attr := simp)]
theorem kerι_comp : kerι R f ≫ f = 0 := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  apply hff.map_injective
  rw [Functor.map_comp, Functor.map_zero, forgetToGrp_kerι]
  exact kernel.condition ((forgetToGrp R).map f)

/-- `(kerObj R f, kerι R f)` is the categorical kernel of `f` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)`. -/
noncomputable def isLimitKerFork :
    IsLimit (KernelFork.ofι (kerι R f) (kerι_comp R f)) := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  have hmono_ι : Mono (kernel.ι ((forgetToGrp R).map f)) := inferInstance
  have : Mono (kerι R f) := by
    apply (forgetToGrp R).mono_of_mono_map
    rwa [forgetToGrp_kerι]
  refine KernelFork.IsLimit.ofι' _ _ fun {W} u hu ↦ ?_
  have hu' : (forgetToGrp R).map u ≫ (forgetToGrp R).map f = 0 := by
    rw [← Functor.map_comp, hu, Functor.map_zero]
  let k : (forgetToGrp R).obj W ⟶ (forgetToGrp R).obj (kerObj R f) :=
    kernel.lift ((forgetToGrp R).map f) ((forgetToGrp R).map u) hu'
  refine ⟨hff.preimage k, hff.map_injective ?_⟩
  rw [Functor.map_comp, hff.map_preimage, forgetToGrp_kerι]
  exact kernel.lift_ι ((forgetToGrp R).map f) ((forgetToGrp R).map u) hu'

/-- The Cartier duals of `f` and `kerι R f` compose to `0`. -/
@[reassoc]
theorem cartierDual_map_comp_kerι :
    (cartierDualFunctor R).map f.op ≫ (cartierDualFunctor R).map (kerι R f).op = 0 := by
  rw [← Functor.map_comp, ← op_comp, kerι_comp, op_zero, Functor.map_zero]

/-- Cartier dualization carries the kernel `(kerObj R f, kerι R f)` of a flat morphism `f` to a
categorical cokernel cofork of `(cartierDualFunctor R).map f.op`. -/
noncomputable def isColimitCartierDualKerι :
    IsColimit (CokernelCofork.ofπ ((cartierDualFunctor R).map (kerι R f).op)
      (cartierDual_map_comp_kerι R f)) :=
  equivOpIsColimitCokernelOfIsLimitKernel (cartierDuality R) (kerι_comp R f)
    (isLimitKerFork R f) (cartierDual_map_comp_kerι R f)

end FlatKernel

private lemma hopfSpec_map_left_eq {A B : CommHopfAlgCat.{u} R} (g : A ⟶ B) :
    ((hopfSpec (CommRingCat.of R)).map g.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom g.hom.toAlgHom.toRingHom) := rfl

private lemma isClosedImmersion_hopfSpec_of_surjective {A B : CommHopfAlgCat.{u} R} (g : A ⟶ B)
    (hg : Function.Surjective g.hom) :
    IsClosedImmersion ((hopfSpec (CommRingCat.of R)).map g.op).hom.hom.left := by
  rw [hopfSpec_map_left_eq R g]
  exact (IsClosedImmersion.hasAffineProperty.SpecMap_iff_of_affineAnd
    RingHom.surjective_respectsIso (CommRingCat.ofHom g.hom.toAlgHom.toRingHom)).mpr hg

private lemma morphismProperty_functor_map_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {H K : (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)ᵒᵖ} (h : H ⟶ K) :
    P (((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).functor.map h).hom.hom.hom.hom.left) ↔
      P (((hopfSpec (CommRingCat.of R)).map h.unop.hom.op).hom.hom.left) := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let α := functorCompιIso R
  have hnat : (E.functor.map h).hom.hom.hom.hom.left ≫ (α.hom.app K).hom.hom.left =
      (α.hom.app H).hom.hom.left ≫ ((hopfSpec (CommRingCat.of R)).map h.unop.hom.op).hom.hom.left :=
    congrArg (fun k ↦ k.hom.hom.left) (α.hom.naturality h)
  have : IsIso (α.hom.app H).hom.hom.left := inferInstance
  have : IsIso (α.hom.app K).hom.hom.left := inferInstance
  rw [← P.cancel_right_of_respectsIso _ (α.hom.app K).hom.hom.left, hnat,
    P.cancel_left_of_respectsIso]

private lemma morphismProperty_inverse_map_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)} (f : G ⟶ H) :
    P ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
        R).functor.map
        ((finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat
          R).inverse.map f)).hom.hom.hom.hom.left ↔
      P f.hom.hom.hom.hom.left := by
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  have hcounit : (E.functor.map (E.inverse.map f)).hom.hom.hom.hom.left ≫
      (E.counitIso.hom.app H).hom.hom.hom.hom.left =
      (E.counitIso.hom.app G).hom.hom.hom.hom.left ≫ f.hom.hom.hom.hom.left :=
    congrArg (fun k ↦ k.hom.hom.hom.hom.left) (E.counitIso.hom.naturality f)
  have : IsIso (E.counitIso.hom.app G).hom.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((forgetToGrp R).map (E.counitIso.hom.app G)).hom.hom.left)
  have : IsIso (E.counitIso.hom.app H).hom.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((forgetToGrp R).map (E.counitIso.hom.app H)).hom.hom.left)
  rw [← P.cancel_right_of_respectsIso _ (E.counitIso.hom.app H).hom.hom.hom.hom.left,
    hcounit, P.cancel_left_of_respectsIso]

section FaithfullyFlatExact

variable {G H : FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)}
  (f : G ⟶ H) [Flat ((forgetToGrp R).map f).hom.hom.left]
  [Surjective ((forgetToGrp R).map f).hom.hom.left]

/-- A flat surjective morphism `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` is an isogeny on underlying group
schemes. -/
theorem isIsogeny_forgetToGrp_map : GroupScheme.IsIsogeny ((forgetToGrp R).map f) :=
  (GroupScheme.isIsogeny_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Faithfully flat cokernel exactness.** When `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` is flat and surjective, `f` is the
categorical cokernel of its kernel inclusion `kerι R f`. -/
noncomputable def isColimitCokernelCoforkOfFlatOfSurjective :
    IsColimit (CokernelCofork.ofπ f (kerι_comp R f)) := by
  have hff : (forgetToGrp R).FullyFaithful := .ofFullyFaithful _
  let hcolim := GroupScheme.isColimitKernelCofork ((forgetToGrp R).map f)
  have : Epi ((forgetToGrp R).map f) := Cofork.IsColimit.epi hcolim
  have : Epi f := Functor.epi_of_epi_map (forgetToGrp R) ‹_›
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {W} u hu ↦ ?_
  have hu' : kernel.ι ((forgetToGrp R).map f) ≫ (forgetToGrp R).map u = 0 := by
    have := congrArg (forgetToGrp R).map hu
    rwa [Functor.map_comp, Functor.map_zero, forgetToGrp_kerι] at this
  let l := CokernelCofork.IsColimit.desc' hcolim ((forgetToGrp R).map u) hu'
  refine ⟨hff.preimage l.val, hff.map_injective ?_⟩
  rw [Functor.map_comp, hff.map_preimage]
  exact l.property

/-- **Cartier-dual kernel exactness.** When `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` is flat and surjective, its Cartier
dual `(cartierDualFunctor R).map f.op : cartierDual R H ⟶ cartierDual R G` exhibits
`cartierDual R H` as the categorical kernel of `(cartierDualFunctor R).map (kerι R f).op`. -/
noncomputable def isLimitCartierDualKernelFork :
    IsLimit (KernelFork.ofι ((cartierDualFunctor R).map f.op)
      (cartierDual_map_comp_kerι R f)) :=
  equivOpIsLimitKernelOfIsColimitCokernel (cartierDuality R) (kerι_comp R f)
    (isColimitCokernelCoforkOfFlatOfSurjective R f) (cartierDual_map_comp_kerι R f)

/-- The Cartier dual of a flat surjective morphism in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` is a monomorphism. -/
instance mono_cartierDual_map : Mono ((cartierDualFunctor R).map f.op) :=
  Fork.IsLimit.mono (isLimitCartierDualKernelFork R f)

/-- **Cartier dual of a faithfully flat surjection is a closed immersion.** When `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` has flat and surjective underlying
scheme morphism, `(cartierDualFunctor R).map f.op` is a closed immersion on underlying schemes. -/
instance isClosedImmersion_cartierDual_map :
    IsClosedImmersion ((forgetToGrp R).map ((cartierDualFunctor R).map f.op)).hom.hom.left := by
  change IsClosedImmersion ((cartierDualFunctor R).map f.op).hom.hom.hom.hom.left
  let E :=
    finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R
  let p_cat := E.rightOp.inverse.map f.op
  have hf_spec : Flat (Spec.map (CommRingCat.ofHom p_cat.hom.hom.toAlgHom.toRingHom)) :=
    (morphismProperty_functor_map_iff R (@Flat) (E.inverse.map f)).mp
      ((morphismProperty_inverse_map_iff R (@Flat) f).mpr
        (inferInstanceAs (Flat ((forgetToGrp R).map f).hom.hom.left)))
  have hs_spec : Surjective (Spec.map (CommRingCat.ofHom p_cat.hom.hom.toAlgHom.toRingHom)) :=
    (morphismProperty_functor_map_iff R (@Surjective) (E.inverse.map f)).mp
      ((morphismProperty_inverse_map_iff R (@Surjective) f).mpr
        (inferInstanceAs (Surjective ((forgetToGrp R).map f).hom.hom.left)))
  have hff : p_cat.hom.hom.toAlgHom.toRingHom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff _).mp ⟨hf_spec, hs_spec⟩
  let q_cat := (FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)).map p_cat.op
  have hsurj_dual : Function.Surjective q_cat.hom.hom := by
    change Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom q_cat)
    rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualFunctor_map]
    exact convDual_map_surjective_of_faithfullyFlat p_cat.hom.hom hff
  exact (morphismProperty_functor_map_iff R (@IsClosedImmersion) q_cat.op).mpr
    (isClosedImmersion_hopfSpec_of_surjective R q_cat.hom hsurj_dual)

/-- The closed subgroup scheme of `(cartierDual R G).obj.obj` represented by the Cartier dual of a
flat surjective morphism `f : G ⟶ H`. -/
noncomputable def closedSubgroupCartierDual : ClosedSubgroupScheme (cartierDual R G).obj.obj :=
  ClosedSubgroupScheme.mk ((forgetToGrp R).map ((cartierDualFunctor R).map f.op))

/-- **Multiplicative rank formula on Cartier duals.** For a flat surjective morphism `f : G ⟶ H` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of R)` and any point
`x : Spec (CommRingCat.of R)`, `rk_x(G^D) = rk_x(H^D) * rk_x((ker f)^D)`. -/
theorem finrank_cartierDual_eq_mul (x : Spec (CommRingCat.of R)) :
    (cartierDual R G).obj.obj.X.hom.finrank x =
      (cartierDual R H).obj.obj.X.hom.finrank x *
        (cartierDual R (kerObj R f)).obj.obj.X.hom.finrank x := by
  rw [congrFun (finrank_cartierDual R G) x, congrFun (finrank_cartierDual R H) x,
    congrFun (finrank_cartierDual R (kerObj R f)) x]
  let f' := (forgetToGrp R).map f
  have hcomp : f'.hom.hom.left ≫ H.obj.obj.X.hom = G.obj.obj.X.hom := Over.w f'.hom.hom
  calc G.obj.obj.X.hom.finrank x
    _ = (f'.hom.hom.left ≫ H.obj.obj.X.hom).finrank x := by rw [hcomp]
    _ = GroupScheme.degree f' x * H.obj.obj.X.hom.finrank x := by
        refine Scheme.Hom.finrank_comp_of_fiber (n := GroupScheme.degree f' x) _ _ fun y hy ↦ ?_
        rw [GroupScheme.finrank_hom_hom_left f' y]
        exact congrArg (GroupScheme.degree f') hy
    _ = H.obj.obj.X.hom.finrank x * (kerObj R f).obj.obj.X.hom.finrank x := by
        rw [Nat.mul_comm, GroupScheme.degree_apply f' x]; rfl

end FaithfullyFlatExact

section ConstantWitness

/-! ### Constant and roots-of-unity Cartier-dual witness over `Spec ℤ` -/

private def zmodDoubleQuotMonoidHom (n : ℕ) :
    Multiplicative (ZMod (2 * n)) →* Multiplicative (ZMod n) where
  toFun x := Multiplicative.ofAdd (ZMod.castHom (dvd_mul_left n 2) (ZMod n) x.toAdd)
  map_one' := by simp
  map_mul' x y := by simp [toAdd_mul, ofAdd_add]

private lemma zmodDoubleQuotMonoidHom_surjective (n : ℕ) :
    Function.Surjective (zmodDoubleQuotMonoidHom n) := by
  intro y
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_mul_left n 2) y.toAdd
  refine ⟨Multiplicative.ofAdd a, ?_⟩
  change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_left n 2) (ZMod n) a) = y
  rw [ha, ofAdd_toAdd]

/-- Lifted quotient homomorphism `ℤ/(2n)ℤ ↠ ℤ/nℤ` in `FGCommGrpCat.{0}`. -/
noncomputable def charDoubleQuotHom (n : ℕ) :
    RootsOfUnityGroup.characterGroup.{0} (2 * n) ⟶ RootsOfUnityGroup.characterGroup.{0} n :=
  FGCommGrpCat.ofHom <|
    (MulEquiv.ulift.symm : Multiplicative (ZMod n) ≃*
      ULift.{0} (Multiplicative (ZMod n))).toMonoidHom.comp <|
      (zmodDoubleQuotMonoidHom n).comp
        (MulEquiv.ulift : ULift.{0} (Multiplicative (ZMod (2 * n))) ≃*
          Multiplicative (ZMod (2 * n))).toMonoidHom

/-- Surjectivity of `charDoubleQuotHom n`. -/
theorem charDoubleQuotHom_surjective (n : ℕ) :
    Function.Surjective (charDoubleQuotHom n).hom.hom := by
  intro y
  obtain ⟨x, hx⟩ := zmodDoubleQuotMonoidHom_surjective n y.down
  exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- For nonzero `n`, `RootsOfUnityGroup.characterGroup.{0} n` is finite. -/
instance instFiniteCharacterGroup (n : ℕ) [NeZero n] :
    Finite (RootsOfUnityGroup.characterGroup.{0} n) := by
  change Finite (ULift.{0} (Multiplicative (ZMod n))); infer_instance

private lemma surjective_constantGroupSchemeMap
    {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (q : G →* H) (hq : Function.Surjective q) :
    Surjective (ConstantGroup.groupSchemeMap R q).hom.hom.left := by
  rw [ConstantGroup.groupSchemeMap_hom_left,
    MorphismProperty.cancel_left_of_respectsIso (P := @Surjective),
    MorphismProperty.cancel_right_of_respectsIso (P := @Surjective)]
  let s : H → G := Function.surjInv hq
  let ret : (G → R) →+* (H → R) := RingHom.pi fun h ↦ Pi.evalRingHom (fun _ : G ↦ R) (s h)
  let sec : CommRingCat.of (ConstantGroup.coordinateRing R G) ⟶
      CommRingCat.of (ConstantGroup.coordinateRing R H) :=
    CommRingCat.ofHom <|
      (ConstantGroup.functionAlgEquiv R H).symm.toAlgHom.toRingHom.comp
        (ret.comp (ConstantGroup.functionAlgEquiv R G).toAlgHom.toRingHom)
  have hcomp : CommRingCat.ofHom (ConstantGroup.coordinateMap R G H q) ≫ sec = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply (ConstantGroup.functionAlgEquiv R H).injective
    ext h
    change (ConstantGroup.functionAlgEquiv R H)
      ((ConstantGroup.functionAlgEquiv R H).symm
        (ret ((ConstantGroup.functionAlgEquiv R G) (ConstantGroup.coordinateMap R G H q a)))) h =
      ConstantGroup.functionAlgEquiv R H a h
    rw [AlgEquiv.apply_symm_apply, RingHom.pi_apply, Pi.evalRingHom_apply,
      ConstantGroup.functionAlgEquiv_coordinateMap_apply, Function.surjInv_eq hq]
  have hspec : Spec.map sec ≫
      Spec.map (CommRingCat.ofHom (ConstantGroup.coordinateMap R G H q)) = 𝟙 _ := by
    rw [← Spec.map_comp, hcomp, Spec.map_id]
  refine ⟨fun x ↦ ⟨Spec.map sec x, ?_⟩⟩
  have hx := congrArg (fun k : Spec _ ⟶ Spec _ ↦ k x) hspec
  rw [Scheme.Hom.comp_apply] at hx
  exact hx

private lemma finrank_constantGroup_hom [Nontrivial R]
    (G : Type u) [Group G] [Finite G] (x : Spec (CommRingCat.of R)) :
    (ConstantGroup.groupScheme R G).X.hom.finrank x = Nat.card G := by
  classical
  cases nonempty_fintype G
  have : Module.Free R (ConstantGroup.coordinateRing R G) :=
    Module.Free.of_equiv (ConstantGroup.functionLinearEquiv R G).symm
  rw [ConstantGroup.groupScheme_def,
    finrank_hopfSpec R (CommHopfAlgCat.of R (ConstantGroup.coordinateRing R G)) x]
  change Module.rankAtStalk (R := R) (ConstantGroup.coordinateRing R G) x = Nat.card G
  rw [Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank R (ConstantGroup.coordinateRing R G) = Nat.card G
  rw [LinearEquiv.finrank_eq (ConstantGroup.functionLinearEquiv R G),
    Module.finrank_eq_nat_card_basis (Pi.basisFun R G)]

/-- The quotient homomorphism `ℤ/(2n)ℤ ↠ ℤ/nℤ` of finite constant group schemes over `Spec ℤ` in
`FiniteLocallyFreeCommAffineGroupSchemeCat (CommRingCat.of ℤ)` for any nonzero `n`. -/
noncomputable def constDoubleQuotHom (n : ℕ) [NeZero n] :
    ConstantGroup.finiteLocallyFreeGroupScheme ℤ (RootsOfUnityGroup.characterGroup.{0} (2 * n)) ⟶
      ConstantGroup.finiteLocallyFreeGroupScheme ℤ (RootsOfUnityGroup.characterGroup.{0} n) :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp ℤ)).preimage <|
    eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _) ≫
      ConstantGroup.groupSchemeMap ℤ (charDoubleQuotHom n).hom.hom ≫
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _).symm

/-- The underlying homomorphism of `constDoubleQuotHom n` in `Grp (Over (Spec ℤ))` is
`ConstantGroup.groupSchemeMap ℤ (charDoubleQuotHom n).hom.hom` conjugated by `eqToHom`. -/
@[simp]
theorem constDoubleQuotHom_hom_hom (n : ℕ) [NeZero n] :
    (constDoubleQuotHom n).hom.hom =
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _) ≫
        ConstantGroup.groupSchemeMap ℤ (charDoubleQuotHom n).hom.hom ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _).symm :=
  (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp ℤ)).map_preimage _

/-- The forgetful image of `constDoubleQuotHom n` in `Grp (Over (Spec ℤ))`. -/
theorem forgetToGrp_constDoubleQuotHom (n : ℕ) [NeZero n] :
    (forgetToGrp ℤ).map (constDoubleQuotHom n) =
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _) ≫
        ConstantGroup.groupSchemeMap ℤ (charDoubleQuotHom n).hom.hom ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj ℤ _).symm :=
  constDoubleQuotHom_hom_hom n

/-- For every `n ≥ 2`, the underlying scheme of the constant group scheme `ℤ/nℤ` over `Spec ℤ` is
nontrivial (hence both source and target of `constDoubleQuotHom n` are nontrivial). -/
theorem nontrivial_constGroup_zmod (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Nontrivial (ConstantGroup.finiteLocallyFreeGroupScheme ℤ
      (RootsOfUnityGroup.characterGroup.{0} n)).obj.obj.X.left := by
  have : Fact (1 < n) := ⟨by omega⟩
  rw [ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj, ConstantGroup.groupScheme_X_left]
  obtain ⟨pt0⟩ : Nonempty (Spec (.of ℤ)) := inferInstance
  let G := RootsOfUnityGroup.characterGroup.{0} n
  let e1 : ConstantGroup.coordinateRing ℤ G →ₐ[ℤ] ℤ := ConstantGroup.eval ℤ G 1
  let g1 : G := ULift.up (Multiplicative.ofAdd (1 : ZMod n))
  let eg : ConstantGroup.coordinateRing ℤ G →ₐ[ℤ] ℤ := ConstantGroup.eval ℤ G g1
  let x1 : Spec (.of (ConstantGroup.coordinateRing ℤ G)) :=
    Spec.map (CommRingCat.ofHom e1.toRingHom) pt0
  let xg : Spec (.of (ConstantGroup.coordinateRing ℤ G)) :=
    Spec.map (CommRingCat.ofHom eg.toRingHom) pt0
  refine ⟨⟨x1, xg, fun h ↦ ?_⟩⟩
  classical
  let d : ConstantGroup.coordinateRing ℤ G := ConstantGroup.delta ℤ G 1
  have hg1_ne : g1 ≠ 1 := fun heq ↦ one_ne_zero (ofAdd_eq_one.mp (congrArg ULift.down heq))
  have hd_g : d ∈ xg.asIdeal := by
    change eg d ∈ pt0.asIdeal
    rw [ConstantGroup.eval_apply, ConstantGroup.functionAlgEquiv_delta, Pi.single_eq_of_ne hg1_ne]
    exact pt0.asIdeal.zero_mem
  have hd_1 : d ∉ x1.asIdeal := by
    change e1 d ∉ pt0.asIdeal
    rw [ConstantGroup.eval_apply, ConstantGroup.functionAlgEquiv_delta, Pi.single_eq_same]
    exact fun hm ↦ pt0.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
  exact hd_1 (congrArg PrimeSpectrum.asIdeal h ▸ hd_g)

/-- For every nonzero `n`, `constDoubleQuotHom n` is flat on underlying schemes. -/
instance flat_constDoubleQuotHom (n : ℕ) [NeZero n] :
    Flat ((forgetToGrp ℤ).map (constDoubleQuotHom n)).hom.hom.left := by
  rw [forgetToGrp_constDoubleQuotHom]
  simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @Flat),
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat)]
  let q := (ConstantGroup.groupSchemeMap ℤ (charDoubleQuotHom n).hom.hom).hom.hom
  have : Etale (q.left ≫ (ConstantGroup.groupScheme ℤ
      (RootsOfUnityGroup.characterGroup.{0} n)).X.hom) := by
    rw [Over.w q]; infer_instance
  have : Etale q.left := Etale.of_comp q.left
    (ConstantGroup.groupScheme ℤ (RootsOfUnityGroup.characterGroup.{0} n)).X.hom
  infer_instance

/-- For every nonzero `n`, `constDoubleQuotHom n` is surjective on underlying schemes. -/
instance surjective_constDoubleQuotHom (n : ℕ) [NeZero n] :
    Surjective ((forgetToGrp ℤ).map (constDoubleQuotHom n)).hom.hom.left := by
  rw [forgetToGrp_constDoubleQuotHom]
  simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @Surjective),
    MorphismProperty.cancel_right_of_respectsIso (P := @Surjective)]
  exact surjective_constantGroupSchemeMap ℤ (charDoubleQuotHom n).hom.hom
    (charDoubleQuotHom_surjective n)

/-- For every nonzero `n`, `constDoubleQuotHom n` is a faithfully flat isogeny of constant degree
`2` over `Spec ℤ`. -/
theorem isogenyOfDegree_two_constDoubleQuotHom (n : ℕ) [NeZero n] :
    GroupScheme.IsogenyOfDegree ((forgetToGrp ℤ).map (constDoubleQuotHom n)) 2 where
  isIsogeny := isIsogeny_forgetToGrp_map ℤ (constDoubleQuotHom n)
  degree_eq x := by
    let C₁ := ConstantGroup.finiteLocallyFreeGroupScheme ℤ (RootsOfUnityGroup.characterGroup.{0} n)
    let C₂ :=
      ConstantGroup.finiteLocallyFreeGroupScheme ℤ (RootsOfUnityGroup.characterGroup.{0} (2 * n))
    let q := (forgetToGrp ℤ).map (constDoubleQuotHom n)
    have hcomp : q.hom.hom.left ≫ C₁.obj.obj.X.hom = C₂.obj.obj.X.hom := Over.w q.hom.hom
    have hrk : ∀ (m : ℕ) [NeZero m], (ConstantGroup.finiteLocallyFreeGroupScheme ℤ
        (RootsOfUnityGroup.characterGroup.{0} m)).obj.obj.X.hom.finrank x = m := fun m _ ↦ by
      rw [ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj, finrank_constantGroup_hom]
      exact (Nat.card_congr Equiv.ulift).trans
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod m))
    have hmul : GroupScheme.degree q x * n = 2 * n := by
      calc GroupScheme.degree q x * n
        _ = GroupScheme.degree q x * C₁.obj.obj.X.hom.finrank x := by rw [hrk n]
        _ = (q.hom.hom.left ≫ C₁.obj.obj.X.hom).finrank x := by
            symm
            refine Scheme.Hom.finrank_comp_of_fiber (n := GroupScheme.degree q x) _ _ fun y hy ↦ ?_
            rw [GroupScheme.finrank_hom_hom_left q y]
            exact congrArg (GroupScheme.degree q) hy
        _ = 2 * n := by rw [hcomp, hrk (2 * n)]
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne n)) hmul

/-- The Cartier dual of `constDoubleQuotHom n` is a closed immersion on underlying schemes. -/
theorem isClosedImmersion_cartierDual_constDoubleQuotHom (n : ℕ) [NeZero n] :
    IsClosedImmersion
      ((forgetToGrp ℤ).map ((cartierDualFunctor ℤ).map (constDoubleQuotHom n).op)).hom.hom.left :=
  isClosedImmersion_cartierDual_map ℤ (constDoubleQuotHom n)

/-- Transporting `(cartierDualFunctor ℤ).map (constDoubleQuotHom n).op` across the
constant--roots-of-unity Cartier-duality isomorphisms `ConstantGroup.cartierDualIso` yields a closed
subgroup immersion `μ_{n, ℤ} ↪ μ_{2n, ℤ}`. -/
theorem isClosedImmersion_rootsOfUnity_transported_constDoubleQuotHom (n : ℕ) [NeZero n] :
    IsClosedImmersion
      ((forgetToGrp ℤ).map
        ((ConstantGroup.cartierDualIso ℤ (RootsOfUnityGroup.characterGroup.{0} n)).inv ≫
          (cartierDualFunctor ℤ).map (constDoubleQuotHom n).op ≫
          (ConstantGroup.cartierDualIso ℤ
            (RootsOfUnityGroup.characterGroup.{0} (2 * n))).hom)).hom.hom.left := by
  rw [Functor.map_comp, Functor.map_comp]
  simp only [Grp.comp', Mon.comp_hom', Over.comp_left]
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion)]
  exact isClosedImmersion_cartierDual_constDoubleQuotHom n

/-- The source `μ_{n, ℤ}` of the transported Cartier-dual closed immersion has constant rank `n`
over `Spec ℤ`. -/
theorem finrank_rootsOfUnity_int_source (n : ℕ) [NeZero n] (x : Spec (CommRingCat.of ℤ)) :
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme ℤ
      (RootsOfUnityGroup.characterGroup.{0} n)).obj.obj.X.hom.finrank x = n := by
  rw [DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj]
  exact GroupScheme.finrank_rootsOfUnity_hom ℤ n x

/-- The target `μ_{2n, ℤ}` of the transported Cartier-dual closed immersion has constant rank
`2 * n` over `Spec ℤ`. -/
theorem finrank_rootsOfUnity_int_target (n : ℕ) [NeZero n] (x : Spec (CommRingCat.of ℤ)) :
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme ℤ
      (RootsOfUnityGroup.characterGroup.{0} (2 * n))).obj.obj.X.hom.finrank x = 2 * n := by
  rw [DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj]
  exact GroupScheme.finrank_rootsOfUnity_hom ℤ (2 * n) x

end ConstantWitness

end FiniteLocallyFreeCommAffineGroupSchemeCat

end TauCeti
