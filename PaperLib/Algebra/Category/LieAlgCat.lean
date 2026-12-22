module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Algebra.Lie.Abelianization
public import Mathlib.Algebra.Category.HopfAlgCat.Basic
public import Mathlib.Algebra.Lie.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.Algebra.Category.LieAlgCat.Basic
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Algebra.Lie.Pi.Ideals
public import TauCeti.Algebra.Lie.Pi.Subdirect

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-!
# Categories of Lie Algebras, Abelianization, and Enveloping Bialgebra Adjunctions

Over an arbitrary commutative ring `R`, this module develops the categorical theory of bundled
`R`-Lie algebras (`TauCeti.LieAlgCat R`), their small limits, the reflective full subcategory of
abelian `R`-Lie algebras (`abelianLieFunctor R` and `abelianizationFunctor R`), and the
characteristic-free universal enveloping algebra, bialgebra, and Hopf algebra functors and
adjunctions (`envelopingAlgAdj R`, `envelopingBialgAdj R`, `envelopingBialgFunctor_eq_comp`).

## Main declarations

* `TauCeti.LieAlgCat.instHasForgetToModule`, `TauCeti.LieAlgCat.isIso_iff_bijective`,
  `TauCeti.LieAlgCat.mono_iff_injective`, `TauCeti.LieAlgCat.instHasZeroMorphisms`,
  `TauCeti.LieAlgCat.isZero_iff_subsingleton`, `TauCeti.LieAlgCat.instHasZeroObject`.
* `TauCeti.LieAlgCat.sectionsLieSubalgebra`, `TauCeti.LieAlgCat.limitCone`,
  `TauCeti.LieAlgCat.limitConeIsLimit`, `TauCeti.LieAlgCat.instHasLimitsOfShape`,
  `TauCeti.LieAlgCat.instHasLimitsOfSize`, `TauCeti.LieAlgCat.instHasLimits`.
* `TauCeti.LieAlgCat.ofAbelianModule`, `TauCeti.LieAlgCat.ofAbelianLinearMap`,
  `TauCeti.LieAlgCat.abelianLieFunctor`, `TauCeti.LieAlgCat.abelianizationFunctor`,
  `TauCeti.LieAlgCat.abelianLieFunctor_comp_forget₂`, `TauCeti.LieAlgCat.abelianLieCompForget₂Iso`,
  `TauCeti.LieAlgCat.fullyFaithfulAbelianLieFunctor`, `TauCeti.LieAlgCat.abelianizationAdj`,
  `TauCeti.LieAlgCat.instReflectiveAbelianLieFunctor`,
  `TauCeti.LieAlgCat.not_isLeftAdjoint_abelianLieFunctor`.
* `TauCeti.LieAlgCat.commutatorLieFunctor`, `TauCeti.LieAlgCat.envelopingAlgFunctor`,
  `TauCeti.LieAlgCat.envelopingAlgAdj`, `TauCeti.LieAlgCat.envelopingBialgFunctor`,
  `TauCeti.LieAlgCat.envelopingHopfFunctor`, `TauCeti.LieAlgCat.primitiveLieFunctor`,
  `TauCeti.LieAlgCat.ιPrimitiveLieHom`, `TauCeti.LieAlgCat.liftPrimitiveBialgHom`,
  `TauCeti.LieAlgCat.envelopingBialgAdj`, `TauCeti.LieAlgCat.envelopingBialgFunctor_eq_comp`.
-/

public section

open CategoryTheory Limits

universe t v w u

/-! ### Lie algebra transfer instances for `Shrink` -/

namespace Shrink

section Lie

variable {R α : Type*} [Small.{w} α] [CommRing R] [LieRing α]
/-- Shrinking a small Lie ring to universe `w` transfers its `LieRing` structure. -/
noncomputable instance instLieRing : LieRing (Shrink.{w} α) :=
  (Shrink.linearEquiv ℤ α).toAddEquiv.lieRing

/-- Shrinking a small `R`-Lie algebra to universe `w` transfers its `LieAlgebra R` structure. -/
noncomputable instance instLieAlgebra [LieAlgebra R α] : LieAlgebra R (Shrink.{w} α) :=
  (Shrink.linearEquiv R α).lieAlgebra

variable (R α) in
/-- Canonical `R`-Lie algebra equivalence `Shrink.{w} α ≃ₗ⁅R⁆ α` induced by `Shrink.linearEquiv`. -/
@[expose] noncomputable def lieEquiv [LieAlgebra R α] : Shrink.{w} α ≃ₗ⁅R⁆ α :=
  { Shrink.linearEquiv R α with
    map_lie' := fun {x y} ↦ by
      change (Shrink.linearEquiv R α) ((Shrink.addEquiv (α := α)).symm
        ⁅Shrink.addEquiv (α := α) x, Shrink.addEquiv (α := α) y⁆) = _
      exact (equivShrink α).symm_apply_apply _ }

/-- Explicit underlying `LinearEquiv` of `Shrink.lieEquiv`. -/
theorem lieEquiv_toLinearEquiv [LieAlgebra R α] :
    (Shrink.lieEquiv R α).toLinearEquiv = Shrink.linearEquiv R α := rfl

/-- Evaluating `Shrink.lieEquiv R α` on `x` yields `(equivShrink α).symm x`. -/
@[simp, grind =] theorem lieEquiv_apply [LieAlgebra R α] (x : Shrink.{w} α) :
    Shrink.lieEquiv R α x = (equivShrink α).symm x := rfl

/-- Evaluating `(Shrink.lieEquiv R α).symm` on `x` yields `equivShrink α x`. -/
@[simp, grind =] theorem lieEquiv_symm_apply [LieAlgebra R α] (x : α) :
    (Shrink.lieEquiv R α).symm x = equivShrink α x := rfl

end Lie

end Shrink

namespace TauCeti.LieAlgCat

/-! ### Forgetful functor to `ModuleCat R`, isomorphisms, monomorphisms, and zero structure -/

section BasicAPI

variable {R : Type u} [CommRing R]
/-- Bijection `(L ⟶ K) ≃ (L →ₗ⁅R⁆ K)` between morphisms in `LieAlgCat R` and Lie homomorphisms. -/
@[expose] def homEquiv {L K : LieAlgCat.{v} R} : (L ⟶ K) ≃ (L →ₗ⁅R⁆ K) where
  toFun := Hom.hom
  invFun := ofHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Explicit projection formula for `TauCeti.LieAlgCat.homEquiv`. -/
@[simp, grind =]
theorem homEquiv_apply {L K : LieAlgCat.{v} R} (f : L ⟶ K) : homEquiv f = f.hom := rfl

/-- Inverse of `TauCeti.LieAlgCat.homEquiv` bundles a Lie homomorphism via `ofHom`. -/
@[simp, grind =] theorem homEquiv_symm_apply {L K : LieAlgCat.{v} R} (f : L →ₗ⁅R⁆ K) :
    homEquiv.symm f = ofHom f := rfl

/-- Concrete forgetful functor `LieAlgCat.{v} R ⥤ ModuleCat.{v} R` forgetting the Lie bracket. -/
instance instHasForgetToModule : HasForget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R) where
  forget₂ :=
    { obj := fun L ↦ ModuleCat.of R L
      map := fun f ↦ ModuleCat.ofHom f.hom.toLinearMap }

/-- On objects, `forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)` bundles the underlying `R`-module. -/
theorem forget₂_module_obj (L : LieAlgCat.{v} R) :
    (forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)).obj L = ModuleCat.of R L := rfl

/-- On morphisms, `forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)` forgets bracket preservation. -/
@[simp, grind =] theorem forget₂_module_map {L K : LieAlgCat.{v} R} (f : L ⟶ K) :
    (forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)).map f = ModuleCat.ofHom f.hom.toLinearMap := rfl

/-- The forgetful functor `forget (LieAlgCat.{v} R)` to types reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget (LieAlgCat.{v} R)).ReflectsIsomorphisms where
  reflects {L K} f _ := by
    let i := asIso ((forget (LieAlgCat.{v} R)).map f)
    let e : L ≃ₗ⁅R⁆ K := LieEquiv.ofBijective f.hom i.toEquiv.bijective
    have hf : f = e.toLieAlgCatIso.hom := by apply hom_ext; ext x; simp [e]
    rw [hf]
    exact e.toLieAlgCatIso.isIso_hom

/-- The forgetful functor `forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget₂Module :
    (forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)).ReflectsIsomorphisms where
  reflects {_ _} f _ := by
    have : IsIso ((forget (LieAlgCat.{v} R)).map f) := by
      change IsIso
        ((forget (ModuleCat.{v} R)).map ((forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R)).map f))
      infer_instance
    exact isIso_of_reflects_iso f (forget (LieAlgCat.{v} R))

/-- A morphism in `LieAlgCat.{v} R` is an isomorphism iff its underlying map is bijective. -/
theorem isIso_iff_bijective {L K : LieAlgCat.{v} R} (f : L ⟶ K) :
    IsIso f ↔ Function.Bijective f.hom :=
  ConcreteCategory.isIso_iff_bijective f

/-- A morphism in `LieAlgCat.{v} R` is a monomorphism iff its underlying map is injective. -/
theorem mono_iff_injective {L K : LieAlgCat.{v} R} (f : L ⟶ K) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ConcreteCategory.mono_of_injective f hf⟩
  rw [← LieHom.ker_eq_bot, eq_bot_iff]
  intro x hx
  let g₁ : of R f.hom.ker ⟶ L := ofHom f.hom.ker.incl
  let g₂ : of R f.hom.ker ⟶ L := ofHom (0 : f.hom.ker →ₗ⁅R⁆ L)
  have hcomp : g₁ ≫ f = g₂ ≫ f := by ext ⟨y, hy⟩; simpa [g₁, g₂, LieHom.mem_ker] using hy
  have heq := (cancel_mono f).mp hcomp
  simpa [g₁, g₂] using DFunLike.congr_fun (congrArg Hom.hom heq) ⟨x, hx⟩

/-- Zero morphism between two bundled `R`-Lie algebras. -/
instance instZeroHom (L K : LieAlgCat.{v} R) : Zero (L ⟶ K) := ⟨ofHom 0⟩

/-- Underlying Lie homomorphism of the zero morphism in `LieAlgCat.{v} R`. -/
@[simp, grind =] theorem hom_zero (L K : LieAlgCat.{v} R) : (0 : L ⟶ K).hom = 0 := rfl

/-- Bundling the zero Lie homomorphism via `ofHom` yields the zero morphism. -/
@[simp]
theorem ofHom_zero (L K : Type v) [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K] :
    ofHom (L := of R L) (K := of R K) (0 : L →ₗ⁅R⁆ K) = 0 := rfl

/-- `LieAlgCat.{v} R` has zero morphisms given by the zero Lie homomorphisms. -/
instance instHasZeroMorphisms : HasZeroMorphisms (LieAlgCat.{v} R) where
  comp_zero _ _ := by ext; simp
  zero_comp _ _ _ _ := by ext; simp

/-- Any subsingleton `R`-Lie algebra is a zero object in `LieAlgCat.{v} R`. -/
theorem isZero_of_subsingleton (L : LieAlgCat.{v} R) [Subsingleton L] : IsZero L where
  unique_to K := ⟨⟨⟨(0 : L ⟶ K)⟩, fun f ↦ by
    ext x; rw [Subsingleton.elim x (0 : L), map_zero]; rfl⟩⟩
  unique_from K := ⟨⟨⟨(0 : K ⟶ L)⟩, fun _ ↦ by ext; exact Subsingleton.elim _ _⟩⟩

/-- An object of `LieAlgCat.{v} R` is a zero object if and only if its carrier is subsingleton. -/
@[simp, grind =]
theorem isZero_iff_subsingleton {L : LieAlgCat.{v} R} : IsZero L ↔ Subsingleton L where
  mp h := subsingleton_of_forall_eq 0 fun x ↦ by
    simpa using DFunLike.congr_fun (congrArg Hom.hom (h.eq_of_src (𝟙 L) 0)) x
  mpr _ := isZero_of_subsingleton L
end BasicAPI

section ZeroAbelian

/-- The identically zero `LieRing` structure `⁅x, y⁆ = 0` on an additive commutative group `M`
(defined as a non-instance to avoid bracket diamonds on carriers with an existing bracket). -/
@[expose, instance_reducible]
def zeroLieRing (M : Type v) [AddCommGroup M] : LieRing M where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp

/-- The abelian `LieAlgebra R` structure over `zeroLieRing M` on an `R`-module `M`. -/
@[expose, instance_reducible]
def zeroLieAlgebra (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    @LieAlgebra R M _ (zeroLieRing M) :=
  @LieAlgebra.mk R M _ (zeroLieRing M) inferInstance fun _ _ _ ↦ (smul_zero _).symm

/-- Bundle an `R`-module `M` as an abelian `R`-Lie algebra in `LieAlgCat.{v} R` with the zero
Lie bracket `⁅m, m'⁆ = 0` directly on the carrier `M`. -/
@[expose] def ofAbelianModule (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    LieAlgCat.{v} R :=
  @LieAlgCat.mk R _ M (zeroLieRing M) (zeroLieAlgebra R M)

/-- Carrier-projection identity for `TauCeti.LieAlgCat.ofAbelianModule`. -/
theorem ofAbelianModule_carrier (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] : (ofAbelianModule R M : Type v) = M := rfl

/-- Every `ofAbelianModule R M` is an abelian Lie algebra (`IsLieAbelian`). -/
instance instIsLieAbelianOfAbelianModule (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] : IsLieAbelian (ofAbelianModule R M) where
  trivial _ _ := rfl

/-- The Lie bracket on `ofAbelianModule R M` is identically zero. -/
@[simp, grind =] theorem ofAbelianModule_bracket {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (x y : ofAbelianModule R M) : ⁅x, y⁆ = 0 := rfl

/-- `ofAbelianModule R M` inherits `Subsingleton` from `M`. -/
instance instSubsingletonOfAbelianModule (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] [Subsingleton M] : Subsingleton (ofAbelianModule R M) :=
  ‹Subsingleton M›

/-- `LieAlgCat.{v} R` has a zero object, realized by `ofAbelianModule R (ModuleCat.of R PUnit)`. -/
instance instHasZeroObject {R : Type u} [CommRing R] : HasZeroObject (LieAlgCat.{v} R) :=
  ⟨⟨ofAbelianModule R (ModuleCat.of R PUnit.{v + 1}), isZero_of_subsingleton _⟩⟩

/-- `LieAlgCat.{v} R` is inhabited by the zero `R`-Lie algebra on `PUnit`. -/
instance instInhabited {R : Type u} [CommRing R] : Inhabited (LieAlgCat.{v} R) :=
  ⟨ofAbelianModule R (ModuleCat.of R PUnit.{v + 1})⟩

end ZeroAbelian

/-! ### Section Lie subalgebra and small limits in `LieAlgCat R` -/

section Limits

variable {R : Type u} [CommRing R]
variable {J : Type v} [Category.{t} J] (F : J ⥤ LieAlgCat.{w} R)
/-- The `R`-Lie subalgebra `Γ_Lie(F) ⊆ ∀ j, F.obj j` of compatible sections of a diagram
`F : J ⥤ LieAlgCat.{w} R` under coordinatewise module operations and Lie bracket. -/
@[expose] def sectionsLieSubalgebra : LieSubalgebra R (∀ j, F.obj j) where
  carrier := {x : ∀ j, F.obj j | ∀ {j j' : J} (f : j ⟶ j'), (F.map f).hom (x j) = x j'}
  zero_mem' {_ _} f := map_zero (F.map f).hom
  add_mem' {x y} hx hy {_ _} f := by rw [Pi.add_apply, Pi.add_apply, map_add, hx f, hy f]
  smul_mem' r {x} hx {_ _} f := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx f]
  lie_mem' {x y} hx hy {j j'} f := by
    change (F.map f).hom ⁅x j, y j⁆ = ⁅x j', y j'⁆
    rw [LieHom.map_lie, hx f, hy f]

/-- Explicit underlying-set formula for `TauCeti.LieAlgCat.sectionsLieSubalgebra`. -/
theorem sectionsLieSubalgebra_def :
    (sectionsLieSubalgebra F : Set (∀ j, F.obj j)) =
      {x : ∀ j, F.obj j | ∀ {j j' : J} (f : j ⟶ j'), (F.map f).hom (x j) = x j'} := rfl

/-- Membership in `sectionsLieSubalgebra F` is compatibility along all morphisms of `J`. -/
@[grind =] theorem mem_sectionsLieSubalgebra_iff {x : ∀ j, F.obj j} :
    x ∈ sectionsLieSubalgebra F ↔ ∀ {j j' : J} (f : j ⟶ j'), (F.map f).hom (x j) = x j' :=
  Iff.rfl

section SmallSections

variable [Small.{w} (F ⋙ forget (LieAlgCat.{w} R)).sections]
private def sectionsEquiv :
    sectionsLieSubalgebra F ≃ (F ⋙ forget (LieAlgCat.{w} R)).sections where
  toFun x := ⟨x.val, fun f ↦ x.prop f⟩
  invFun x := ⟨x.val, fun f ↦ x.prop f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Small.{w}` instance on `sectionsLieSubalgebra F` inherited from the underlying sections. -/
instance instSmallSectionsLieSubalgebra : Small.{w} (sectionsLieSubalgebra F) :=
  small_map (sectionsEquiv F)

/-- Limit projection `Shrink (sectionsLieSubalgebra F) →ₗ⁅R⁆ F.obj j`. -/
@[expose]
noncomputable def limitπLieHom (j : J) : Shrink.{w} (sectionsLieSubalgebra F) →ₗ⁅R⁆ F.obj j where
  toLinearMap := ((LinearMap.proj j).comp (sectionsLieSubalgebra F).subtype).comp
    (Shrink.linearEquiv R (sectionsLieSubalgebra F)).toLinearMap
  map_lie' {x y} := by
    change ((equivShrink (sectionsLieSubalgebra F)).symm ⁅x, y⁆).val j =
      ⁅((equivShrink (sectionsLieSubalgebra F)).symm x).val j,
        ((equivShrink (sectionsLieSubalgebra F)).symm y).val j⁆
    exact congrArg (fun (u : sectionsLieSubalgebra F) ↦ u.val j)
      ((Shrink.lieEquiv R (sectionsLieSubalgebra F)).map_lie (x := x) (y := y))

/-- Explicit evaluation formula for `TauCeti.LieAlgCat.limitπLieHom`. -/
@[simp, grind =] theorem limitπLieHom_apply (j : J) (x : Shrink.{w} (sectionsLieSubalgebra F)) :
    limitπLieHom F j x = ((equivShrink (sectionsLieSubalgebra F)).symm x).val j := rfl

/-- Limit cone for `F : J ⥤ LieAlgCat.{w} R` on `Shrink.{w} (sectionsLieSubalgebra F)`. -/
@[expose] noncomputable def limitCone : Cone F where
  pt := of R (Shrink.{w} (sectionsLieSubalgebra F))
  π :=
    { app := fun j ↦ ofHom (limitπLieHom F j)
      naturality := fun _ _ f ↦
        hom_ext <| LieHom.ext fun x ↦ (((equivShrink
            (sectionsLieSubalgebra F)).symm x).property f).symm }

/-- Explicit cone-point formula for `TauCeti.LieAlgCat.limitCone`. -/
theorem limitCone_pt_def : (limitCone F).pt = of R (Shrink.{w} (sectionsLieSubalgebra F)) := rfl

/-- Projection component of `limitCone F` at an object `j : J`. -/
@[simp, grind =] theorem limitCone_π_app (j : J) :
    dsimp% (limitCone F).π.app j = ofHom (limitπLieHom F j) := rfl

private def liftToSections (s : Cone F) : s.pt →ₗ⁅R⁆ sectionsLieSubalgebra F where
  toFun x := ⟨fun j ↦ (s.π.app j).hom x, fun {_ _} f ↦
    DFunLike.congr_fun (congrArg Hom.hom (s.w f)) x⟩
  map_add' x y := Subtype.ext <| funext fun j ↦ map_add (s.π.app j).hom x y
  map_smul' r x := Subtype.ext <| funext fun j ↦ map_smul (s.π.app j).hom r x
  map_lie' {x y} := Subtype.ext <| funext fun j ↦ LieHom.map_lie (s.π.app j).hom x y

/-- `TauCeti.LieAlgCat.limitCone F` is a limit cone in `LieAlgCat.{w} R`. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone.{t, v, w, u} F) where
  lift s := ofHom (K := of R (Shrink.{w} (sectionsLieSubalgebra F)))
    ((Shrink.lieEquiv R (sectionsLieSubalgebra F)).symm.toLieHom.comp (liftToSections F s))
  fac s j := hom_ext <| LieHom.ext fun x ↦
    congrArg (fun (u : sectionsLieSubalgebra F) ↦ u.val j)
      (Equiv.symm_apply_apply (equivShrink (sectionsLieSubalgebra F)) (liftToSections F s x))
  uniq s _ hm := hom_ext <| LieHom.ext fun x ↦
    (equivShrink (sectionsLieSubalgebra F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦ DFunLike.congr_fun (congrArg Hom.hom (hm j)) x).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsLieSubalgebra F))
          (liftToSections F s x)).symm

private noncomputable def forgetIsLimit :
    IsLimit ((forget (LieAlgCat.{w} R)).mapCone (limitCone F)) :=
  Nonempty.some <| (Types.isLimit_iff_bijective_sectionOfCone _).mpr
    ⟨fun _ _ hxy ↦ (equivShrink (sectionsLieSubalgebra F)).symm.injective <|
        Subtype.ext <| funext fun j ↦ congrFun (congrArg Subtype.val hxy) j,
      fun s ↦ ⟨equivShrink
          (sectionsLieSubalgebra F) ⟨s.val, s.property⟩, Subtype.ext <| funext fun j ↦
        congrArg (fun (u : sectionsLieSubalgebra F) ↦ u.val j)
          (Equiv.symm_apply_apply (equivShrink (sectionsLieSubalgebra F)) ⟨s.val, s.property⟩)⟩⟩

private def liftSectionsLinearMap
    (s : Cone (F ⋙ forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R))) :
    s.pt →ₗ[R] sectionsLieSubalgebra F where
  toFun x := ⟨fun j ↦ (s.π.app j).hom x, fun {_ _} f ↦
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (s.w f)) x⟩
  map_add' x y := Subtype.ext <| funext fun j ↦ map_add (s.π.app j).hom x y
  map_smul' r x := Subtype.ext <| funext fun j ↦ map_smul (s.π.app j).hom r x

private noncomputable def forget₂ModuleIsLimit :
    IsLimit ((forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)).mapCone (limitCone F)) where
  lift s := ModuleCat.ofHom (Y := ModuleCat.of R (Shrink.{w} (sectionsLieSubalgebra F)))
    ((Shrink.linearEquiv R (sectionsLieSubalgebra F)).symm.toLinearMap.comp
      (liftSectionsLinearMap F s))
  fac s j := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    congrArg (fun (u : sectionsLieSubalgebra F) ↦ u.val j)
      (Equiv.symm_apply_apply (equivShrink (sectionsLieSubalgebra F))
        (liftSectionsLinearMap F s x))
  uniq s _ hm := ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (equivShrink (sectionsLieSubalgebra F)).symm.injective <|
      (Subtype.ext <| funext fun j ↦
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hm j)) x).trans
        (Equiv.symm_apply_apply (equivShrink (sectionsLieSubalgebra F))
          (liftSectionsLinearMap F s x)).symm

/-- `F : J ⥤ LieAlgCat.{w} R` has a limit whenever its section space is `w`-small. -/
instance instHasLimit : HasLimit F := HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` preserves the limit of `F`. -/
instance instPreservesLimitForget₂Module :
    PreservesLimit F (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (forget₂ModuleIsLimit F)

/-- `forget (LieAlgCat.{w} R)` preserves the limit of `F` when its sections are `w`-small. -/
instance instPreservesLimitForget : PreservesLimit F (forget (LieAlgCat.{w} R)) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (forgetIsLimit F)

end SmallSections

/-- `LieAlgCat.{w} R` has all limits of shape `J` whenever `J` is `w`-small. -/
instance instHasLimitsOfShape [Small.{w} J] : HasLimitsOfShape J (LieAlgCat.{w} R) where

/-- `LieAlgCat.{w} R` has limits of size `(t, v)` whenever `UnivLE.{v, w}`. -/
instance instHasLimitsOfSize [UnivLE.{v, w}] : HasLimitsOfSize.{t, v} (LieAlgCat.{w} R) where
  has_limits_of_shape _ := instHasLimitsOfShape

/-- `LieAlgCat.{w} R` has all small limits. -/
instance instHasLimits : HasLimits (LieAlgCat.{w} R) := instHasLimitsOfSize.{w, w, w, u}

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` preserves limits of `w`-small shape `J`. -/
instance instPreservesLimitsOfShapeForget₂Module [Small.{w} J] :
    PreservesLimitsOfShape J (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) where

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` preserves limits of size `(t, v)` whenever
`UnivLE.{v, w}`. -/
instance instPreservesLimitsOfSizeForget₂Module [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) where
  preservesLimitsOfShape := instPreservesLimitsOfShapeForget₂Module

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` preserves all small limits. -/
instance instPreservesLimitsForget₂Module :
    PreservesLimits (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) :=
  instPreservesLimitsOfSizeForget₂Module.{w, w}

/-- `forget (LieAlgCat.{w} R)` preserves limits of `w`-small shape `J`. -/
instance instPreservesLimitsOfShapeForget [Small.{w} J] :
    PreservesLimitsOfShape J (forget (LieAlgCat.{w} R)) where

/-- `forget (LieAlgCat.{w} R)` preserves limits of size `(t, v)` whenever `UnivLE.{v, w}`. -/
instance instPreservesLimitsOfSizeForget [UnivLE.{v, w}] :
    PreservesLimitsOfSize.{t, v} (forget (LieAlgCat.{w} R)) where
  preservesLimitsOfShape := instPreservesLimitsOfShapeForget

/-- `forget (LieAlgCat.{w} R)` preserves all small limits. -/
instance instPreservesLimitsForget : PreservesLimits (forget (LieAlgCat.{w} R)) :=
  instPreservesLimitsOfSizeForget.{w, w}

/-- `forget (LieAlgCat.{w} R)` reflects limits of every diagram `F`. -/
instance instReflectsLimitForget : ReflectsLimit F (forget (LieAlgCat.{w} R)) where
  reflects {_} hc := ⟨by
    have hlim : HasLimit (F ⋙ forget (LieAlgCat.{w} R)) := ⟨_, hc⟩
    have : Small.{w} (F ⋙ forget (LieAlgCat.{w} R)).sections :=
      (Types.hasLimit_iff_small_sections (F ⋙ forget (LieAlgCat.{w} R))).mp hlim
    have := reflectsLimit_of_reflectsIsomorphisms F (forget (LieAlgCat.{w} R))
    exact isLimitOfReflects (forget (LieAlgCat.{w} R)) hc⟩

/-- `forget (LieAlgCat.{w} R)` reflects limits of every shape `J`. -/
instance instReflectsLimitsOfShapeForget : ReflectsLimitsOfShape J (forget (LieAlgCat.{w} R)) where

/-- `forget (LieAlgCat.{w} R)` reflects limits of arbitrary size. -/
instance instReflectsLimitsOfSizeForget :
    ReflectsLimitsOfSize.{t, v} (forget (LieAlgCat.{w} R)) where

/-- `forget (LieAlgCat.{w} R)` reflects all small limits. -/
instance instReflectsLimitsForget : ReflectsLimits (forget (LieAlgCat.{w} R)) :=
  instReflectsLimitsOfSizeForget.{w, w}

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` reflects limits of `w`-small shape `J`. -/
instance instReflectsLimitsOfShapeForget₂Module [Small.{w} J] :
    ReflectsLimitsOfShape J (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) :=
  reflectsLimitsOfShape_of_reflectsIsomorphisms

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` reflects limits of size `(t, v)` whenever
`UnivLE.{v, w}`. -/
instance instReflectsLimitsOfSizeForget₂Module [UnivLE.{v, w}] :
    ReflectsLimitsOfSize.{t, v} (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) where
  reflectsLimitsOfShape := instReflectsLimitsOfShapeForget₂Module

/-- `forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)` reflects all small limits. -/
instance instReflectsLimitsForget₂Module :
    ReflectsLimits (forget₂ (LieAlgCat.{w} R) (ModuleCat.{w} R)) :=
  instReflectsLimitsOfSizeForget₂Module.{w, w}

end Limits

/-! ### Abelian Lie functor, abelianization adjunction, and non-left-adjointness -/

section Abelianization
/-- Promote an `R`-linear map `f : M →ₗ[R] N` to a Lie algebra homomorphism
`ofAbelianModule R M →ₗ⁅R⁆ ofAbelianModule R N`. -/
@[expose] def ofAbelianLinearMap {R : Type u} [CommRing R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : ofAbelianModule R M →ₗ⁅R⁆ ofAbelianModule R N where
  toLinearMap := f
  map_lie' {_ _} := map_zero f

/-- Explicit underlying linear map of `TauCeti.LieAlgCat.ofAbelianLinearMap`. -/
theorem ofAbelianLinearMap_def {R : Type u} [CommRing R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
    (ofAbelianLinearMap f).toLinearMap = f := rfl

/-- Pointwise evaluation of `ofAbelianLinearMap f`. -/
@[simp, grind =] theorem ofAbelianLinearMap_apply {R : Type u} [CommRing R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : ofAbelianModule R M) : ofAbelianLinearMap f m = f m := rfl

/-- The abelian Lie functor `(-)_ab : ModuleCat.{v} R ⥤ LieAlgCat.{v} R` equipping each `R`-module
with the identically zero bracket and viewing each `R`-linear map as a Lie homomorphism. -/
@[expose] def abelianLieFunctor (R : Type u) [CommRing R] : ModuleCat.{v} R ⥤ LieAlgCat.{v} R where
  obj M := ofAbelianModule R M
  map f := ofHom (ofAbelianLinearMap f.hom)

/-- Explicit object formula for `TauCeti.LieAlgCat.abelianLieFunctor`. -/
theorem abelianLieFunctor_obj_def (R : Type u) [CommRing R] (M : ModuleCat.{v} R) :
    (abelianLieFunctor R).obj M = ofAbelianModule R M := rfl

/-- Pointwise action of `(abelianLieFunctor R).map f`. -/
@[simp, grind =]
theorem abelianLieFunctor_map_hom_apply {R : Type u} [CommRing R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (x : (abelianLieFunctor R).obj M) :
    ((abelianLieFunctor R).map f).hom x = f.hom x := rfl

/-- For every `M : ModuleCat.{v} R`, `(abelianLieFunctor R).obj M` is an abelian Lie algebra. -/
instance instIsLieAbelianAbelianLieFunctorObj (R : Type u) [CommRing R] (M : ModuleCat.{v} R) :
    IsLieAbelian ((abelianLieFunctor R).obj M) :=
  instIsLieAbelianOfAbelianModule R M

/-- Forgetting the zero Lie bracket recovers the original `R`-module functorially on the nose:
`abelianLieFunctor R ⋙ forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R) = 𝟭 (ModuleCat.{v} R)`. -/
theorem abelianLieFunctor_comp_forget₂ (R : Type u) [CommRing R] :
    abelianLieFunctor.{v, u} R ⋙ forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R) =
      𝟭 (ModuleCat.{v} R) := rfl

/-- Canonical natural isomorphism `abelianLieFunctor R ⋙ forget₂ _ _ ≅ 𝟭 (ModuleCat.{v} R)`. -/
@[expose] def abelianLieCompForget₂Iso (R : Type u) [CommRing R] :
    abelianLieFunctor.{v, u} R ⋙ forget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R) ≅
      𝟭 (ModuleCat.{v} R) := Iso.refl _

/-- Explicit `Iso.refl` definition of `TauCeti.LieAlgCat.abelianLieCompForget₂Iso`. -/
theorem abelianLieCompForget₂Iso_def (R : Type u) [CommRing R] :
    abelianLieCompForget₂Iso.{v, u} R = Iso.refl _ := rfl

/-- Forward component of `abelianLieCompForget₂Iso R` at `M` is the identity morphism. -/
@[simp, grind =]
theorem abelianLieCompForget₂Iso_hom_app {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    (abelianLieCompForget₂Iso R).hom.app M = 𝟙 M := rfl

/-- Inverse component of `abelianLieCompForget₂Iso R` at `M` is the identity morphism. -/
@[simp, grind =]
theorem abelianLieCompForget₂Iso_inv_app {R : Type u} [CommRing R] (M : ModuleCat.{v} R) :
    (abelianLieCompForget₂Iso R).inv.app M = 𝟙 M := rfl

/-- `abelianLieFunctor R` is fully faithful: every Lie homomorphism between zero-bracket modules is
determined by its underlying `R`-linear map. -/
@[expose] def fullyFaithfulAbelianLieFunctor (R : Type u) [CommRing R] :
    (abelianLieFunctor.{v, u} R).FullyFaithful where
  preimage f := ModuleCat.ofHom f.hom.toLinearMap
  map_preimage _ := by ext; rfl
  preimage_map _ := by ext; rfl

/-- Preimage of a morphism under `fullyFaithfulAbelianLieFunctor R`. -/
@[simp, grind =] theorem fullyFaithfulAbelianLieFunctor_preimage {R : Type u} [CommRing R]
    {M N : ModuleCat.{v} R} (f : (abelianLieFunctor R).obj M ⟶ (abelianLieFunctor R).obj N) :
    (fullyFaithfulAbelianLieFunctor R).preimage f = ModuleCat.ofHom f.hom.toLinearMap := rfl

/-- `abelianLieFunctor R` is full. -/
instance instFullAbelianLieFunctor (R : Type u) [CommRing R] :
    (abelianLieFunctor.{v, u} R).Full :=
  (fullyFaithfulAbelianLieFunctor R).full

/-- `abelianLieFunctor R` is faithful. -/
instance instFaithfulAbelianLieFunctor (R : Type u) [CommRing R] :
    (abelianLieFunctor.{v, u} R).Faithful :=
  (fullyFaithfulAbelianLieFunctor R).faithful

/-- The abelianization functor `(-)^ab : LieAlgCat.{v} R ⥤ ModuleCat.{v} R` sending `L` to the
underlying `R`-module of `LieAlgebra.Abelianization R L = L ⧸ ⁅L, L⁆` and `φ` to
`(LieHom.abelianizationMap φ.hom).toLinearMap`. -/
@[expose]
def abelianizationFunctor (R : Type u) [CommRing R] : LieAlgCat.{v} R ⥤ ModuleCat.{v} R where
  obj L := ModuleCat.of R (LieAlgebra.Abelianization R L)
  map f := ModuleCat.ofHom (LieHom.abelianizationMap f.hom).toLinearMap
  map_id L := ModuleCat.hom_ext <| by
    ext x; change LieHom.abelianizationMap (LieHom.id : L →ₗ⁅R⁆ L) x = x; simp
  map_comp f g := ModuleCat.hom_ext <| by
    ext x; change LieHom.abelianizationMap (g.hom.comp f.hom) x = _
    simp [LieHom.abelianizationMap_comp]

/-- Explicit object formula for `TauCeti.LieAlgCat.abelianizationFunctor`. -/
theorem abelianizationFunctor_obj_def (R : Type u) [CommRing R] (L : LieAlgCat.{v} R) :
    (abelianizationFunctor R).obj L = ModuleCat.of R (LieAlgebra.Abelianization R L) := rfl

/-- Morphism action of `abelianizationFunctor R`. -/
@[simp, grind =]
theorem abelianizationFunctor_map {R : Type u} [CommRing R] {L K : LieAlgCat.{v} R} (f : L ⟶ K) :
    (abelianizationFunctor R).map f =
      ModuleCat.ofHom (LieHom.abelianizationMap f.hom).toLinearMap := rfl

private def mkAbelianModuleLieHom (R : Type u) [CommRing R] (L : Type v)
    [LieRing L] [LieAlgebra R L] :
    L →ₗ⁅R⁆ ofAbelianModule R (LieAlgebra.Abelianization R L) where
  toLinearMap := (LieAlgebra.Abelianization.mk R L).toLinearMap
  map_lie' {x y} := LieAlgebra.Abelianization.mk_lie x y

private def abelianizationCoreHomEquiv (R : Type u) [CommRing R] :
    Adjunction.CoreHomEquiv (abelianizationFunctor.{v, u} R) (abelianLieFunctor.{v, u} R) where
  homEquiv L M :=
    { toFun := fun f ↦ ofHom ((ofAbelianLinearMap f.hom).comp (mkAbelianModuleLieHom R L))
      invFun := fun g ↦ ModuleCat.ofHom (LieAlgebra.Abelianization.lift g.hom).toLinearMap
      left_inv := fun f ↦ ModuleCat.hom_ext <| by
        apply LieAlgebra.Abelianization.linearMap_ext; intro x
        exact LieAlgebra.Abelianization.lift_mk
          ((ofAbelianLinearMap f.hom).comp (mkAbelianModuleLieHom R L)) x
      right_inv := fun g ↦ by ext x; exact LieAlgebra.Abelianization.lift_mk g.hom x }
  homEquiv_naturality_left_symm {L' L M} f g := ModuleCat.hom_ext <| by
    apply LieAlgebra.Abelianization.linearMap_ext; intro x
    have h1 : LieAlgebra.Abelianization.lift (g.hom.comp f.hom)
        (LieAlgebra.Abelianization.mk R L' x) = g.hom (f.hom x) :=
      LieAlgebra.Abelianization.lift_mk (g.hom.comp f.hom) x
    have h2 : LieAlgebra.Abelianization.lift g.hom
        (LieHom.abelianizationMap f.hom (LieAlgebra.Abelianization.mk R L' x)) =
        g.hom (f.hom x) := by
      rw [LieHom.abelianizationMap_mk]; exact LieAlgebra.Abelianization.lift_mk g.hom (f.hom x)
    exact h1.trans h2.symm
  homEquiv_naturality_right {_ _ _} _ _ := by apply hom_ext; apply LieHom.ext; intro _; rfl

/-- The abelianization adjunction `(-)^ab ⊣ (-)_ab` between `LieAlgCat R` and `ModuleCat R`. -/
def abelianizationAdj (R : Type u) [CommRing R] :
    abelianizationFunctor.{v, u} R ⊣ abelianLieFunctor.{v, u} R :=
  Adjunction.mkOfHomEquiv (abelianizationCoreHomEquiv R)

/-- Forward hom-set bijection of `abelianizationAdj R` evaluated at `x : L`. -/
@[simp, grind =] theorem abelianizationAdj_homEquiv_apply_hom {R : Type u} [CommRing R]
    (L : LieAlgCat.{v} R) (M : ModuleCat.{v} R)
    (f : (abelianizationFunctor R).obj L ⟶ M) (x : L) :
    ((((abelianizationAdj R).homEquiv L M) f).hom : L → M) x =
      f.hom (LieAlgebra.Abelianization.mk R L x) := by
  have heq : (abelianizationAdj R).homEquiv L M = (abelianizationCoreHomEquiv R).homEquiv L M :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (abelianizationCoreHomEquiv R)) L) M
  rw [heq]; rfl

/-- Inverse hom-set bijection of `abelianizationAdj R` evaluated on `Abelianization.mk R L x`. -/
@[simp, grind =] theorem abelianizationAdj_homEquiv_symm_apply_mk {R : Type u} [CommRing R]
    (L : LieAlgCat.{v} R) (M : ModuleCat.{v} R)
    (g : L ⟶ (abelianLieFunctor R).obj M) (x : L) :
    (((abelianizationAdj R).homEquiv L M).symm g :
      ModuleCat.of R (LieAlgebra.Abelianization R L) ⟶ M).hom
      (LieAlgebra.Abelianization.mk R L x) = g.hom x := by
  have heq : (abelianizationAdj R).homEquiv L M = (abelianizationCoreHomEquiv R).homEquiv L M :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (abelianizationCoreHomEquiv R)) L) M
  rw [heq]; exact LieAlgebra.Abelianization.lift_mk g.hom x

/-- Explicit action of the unit of `abelianizationAdj R` on elements. -/
theorem abelianizationAdj_unit_app_hom_apply {R : Type u} [CommRing R]
    (L : LieAlgCat.{v} R) (x : L) :
    ((abelianizationAdj R).unit.app L).hom x = LieAlgebra.Abelianization.mk R L x := by
  have heq : (abelianizationAdj R).unit.app L =
      (abelianizationCoreHomEquiv R).homEquiv L _ (𝟙 _) :=
    Adjunction.mkOfHomEquiv_unit_app (abelianizationCoreHomEquiv R) L
  rw [heq]; rfl

/-- Explicit action of the counit of `abelianizationAdj R` on generators. -/
theorem abelianizationAdj_counit_app_hom_mk {R : Type u} [CommRing R]
    (M : ModuleCat.{v} R) (m : (abelianLieFunctor R).obj M) :
    ((abelianizationAdj R).counit.app M).hom
      (LieAlgebra.Abelianization.mk R ((abelianLieFunctor R).obj M) m) = m := by
  have heq : (abelianizationAdj R).counit.app M =
      ((abelianizationCoreHomEquiv R).homEquiv _ M).symm (𝟙 _) :=
    Adjunction.mkOfHomEquiv_counit_app (abelianizationCoreHomEquiv R) M
  rw [heq]
  exact LieAlgebra.Abelianization.lift_mk
    (LieHom.id : (abelianLieFunctor R).obj M →ₗ⁅R⁆ (abelianLieFunctor R).obj M) m

/-- `abelianLieFunctor R` exhibits `ModuleCat.{v} R` as a reflective subcategory of
`LieAlgCat.{v} R` with reflector `abelianizationFunctor R`. -/
instance instReflectiveAbelianLieFunctor (R : Type u) [CommRing R] :
    Reflective (abelianLieFunctor.{v, u} R) where
  L := abelianizationFunctor R
  adj := abelianizationAdj R

private instance instLieRingULift {L : Type u} [LieRing L] : LieRing (ULift.{v} L) :=
  Equiv.ulift.addEquiv.lieRing

private instance instLieAlgebraULift {R : Type u} [CommRing R] {L : Type u}
    [LieRing L] [LieAlgebra R L] : LieAlgebra R (ULift.{v} L) :=
  (ULift.moduleEquiv : ULift.{v} L ≃ₗ[R] L).lieAlgebra

private def uliftLieEquiv (R : Type u) [CommRing R] (L : Type u) [LieRing L] [LieAlgebra R L] :
    ULift.{v} L ≃ₗ⁅R⁆ L :=
  (ULift.moduleEquiv : ULift.{v} L ≃ₗ[R] L).lieEquiv R

private def spanAbelianLieHom {R : Type u} [CommRing R] {L : Type w} [LieRing L] [LieAlgebra R L]
    (v₀ : L) : ofAbelianModule R (ULift.{v} R) →ₗ⁅R⁆ L where
  toLinearMap :=
    (LinearMap.toSpanSingleton R L v₀).comp (ULift.moduleEquiv : ULift.{v} R ≃ₗ[R] R).toLinearMap
  map_lie' {x y} := by
    change (0 : R) • v₀ = ⁅x.down • v₀, y.down • v₀⁆
    rw [zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Whenever `R` is nontrivial, the abelian Lie functor
`abelianLieFunctor R : ModuleCat.{max u v} R ⥤ LieAlgCat.{max u v} R` does not admit a right
adjoint (it is not a left adjoint), because `(R ⊕ R)_ab` fails to satisfy the binary coproduct
universal property against the `3`-dimensional Heisenberg Lie algebra `TauCeti.heisenberg R`. -/
theorem not_isLeftAdjoint_abelianLieFunctor (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (abelianLieFunctor.{max u v, u} R).IsLeftAdjoint := by
  intro ⟨G, ⟨adj⟩⟩
  have : PreservesColimitsOfSize.{0, 0} (abelianLieFunctor.{max u v, u} R) :=
    adj.leftAdjoint_preservesColimits
  let M : ModuleCat.{max u v} R := ModuleCat.of R (ULift.{v} R)
  let c : BinaryCofan M M :=
    BinaryCofan.mk
      (ModuleCat.ofHom (LinearMap.inl R (ULift.{v} R) (ULift.{v} R)))
      (ModuleCat.ofHom (LinearMap.inr R (ULift.{v} R) (ULift.{v} R)))
  have hc : IsColimit c :=
    BinaryCofan.isColimitMk
      (fun s ↦ ModuleCat.ofHom (s.inl.hom.coprod s.inr.hom))
      (fun s ↦ ModuleCat.hom_ext <| LinearMap.coprod_inl s.inl.hom s.inr.hom)
      (fun s ↦ ModuleCat.hom_ext <| LinearMap.coprod_inr s.inl.hom s.inr.hom)
      (fun s m h1 h2 ↦ ModuleCat.hom_ext <| LinearMap.ext fun p ↦ by
        have hp : p = (p.1, 0) + (0, p.2) := by simp
        have hm : m.hom p = m.hom (p.1, 0) + m.hom (0, p.2) := by rw [← map_add, ← hp]
        have hx : m.hom (p.1, 0) = s.inl.hom p.1 :=
          DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h1) p.1
        have hy : m.hom (0, p.2) = s.inr.hom p.2 :=
          DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h2) p.2
        rw [hm, hx, hy, ModuleCat.hom_ofHom, LinearMap.coprod_apply])
  have map_hc : IsColimit ((abelianLieFunctor.{max u v, u} R).mapCocone c) :=
    isColimitOfPreserves (abelianLieFunctor.{max u v, u} R) hc
  let H : LieAlgCat.{max u v} R := of R (ULift.{v} (TauCeti.heisenberg R))
  let α₁ : (abelianLieFunctor.{max u v, u} R).obj M ⟶ H :=
    ofHom (spanAbelianLieHom
      ((uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergX R)))
  let α₂ : (abelianLieFunctor.{max u v, u} R).obj M ⟶ H :=
    ofHom (spanAbelianLieHom
      ((uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergY R)))
  let s : Cocone (pair M M ⋙ abelianLieFunctor.{max u v, u} R) :=
    { pt := H
      ι := { app := fun j ↦ Discrete.casesOn j fun w ↦ WalkingPair.casesOn w α₁ α₂
             naturality := by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩⟩ <;> simp } }
  let Φ : (abelianLieFunctor.{max u v, u} R).obj c.pt ⟶ H := map_hc.desc s
  let u₁ : (abelianLieFunctor.{max u v, u} R).obj c.pt := (ULift.up 1, 0)
  let u₂ : (abelianLieFunctor.{max u v, u} R).obj c.pt := (0, ULift.up 1)
  have he₁ : Φ.hom u₁ = (uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergX R) := by
    have h := DFunLike.congr_fun (congrArg Hom.hom (map_hc.fac s ⟨WalkingPair.left⟩)) (ULift.up 1)
    change Φ.hom ((ULift.up 1, 0) : ULift.{v} R × ULift.{v} R) =
      (1 : R) • (uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergX R) at h
    simpa [u₁] using h
  have he₂ : Φ.hom u₂ = (uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergY R) := by
    have h := DFunLike.congr_fun (congrArg Hom.hom (map_hc.fac s ⟨WalkingPair.right⟩)) (ULift.up 1)
    change Φ.hom ((0, ULift.up 1) : ULift.{v} R × ULift.{v} R) =
      (1 : R) • (uliftLieEquiv R (TauCeti.heisenberg R)).symm (TauCeti.heisenbergY R) at h
    simpa [u₂] using h
  have hlie : Φ.hom ⁅u₁, u₂⁆ = 0 := by rw [trivial_lie_zero _ _ u₁ u₂, map_zero]
  rw [LieHom.map_lie, he₁, he₂, ← LieEquiv.map_lie] at hlie
  exact TauCeti.heisenbergZ_ne_zero (by
    simpa [TauCeti.lie_heisenbergX_heisenbergY] using
      (uliftLieEquiv R (TauCeti.heisenberg R)).symm.injective
        (hlie.trans (map_zero (uliftLieEquiv R (TauCeti.heisenberg R)).symm).symm))

end Abelianization

/-! ### Commutator Lie functor, primitive Lie functor, and universal enveloping adjunctions -/

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The commutator Lie functor `(-)_Lie : AlgCat.{v} R ⥤ LieAlgCat.{v} R` equipping any associative
unital `R`-algebra `A` with the commutator bracket `⁅a, b⁆ = a * b - b * a`. -/
@[expose] def commutatorLieFunctor (R : Type u) [CommRing R] : AlgCat.{v} R ⥤ LieAlgCat.{v} R where
  obj A := of R A
  map f := ofHom f.hom.toLieHom

/-- Explicit object formula for `TauCeti.LieAlgCat.commutatorLieFunctor`. -/
theorem commutatorLieFunctor_obj_def (R : Type u) [CommRing R] (A : AlgCat.{v} R) :
    (commutatorLieFunctor R).obj A = of R A := rfl

/-- Morphism action of `commutatorLieFunctor R`. -/
@[simp, grind =]
theorem commutatorLieFunctor_map {R : Type u} [CommRing R] {A B : AlgCat.{v} R} (f : A ⟶ B) :
    (commutatorLieFunctor R).map f = ofHom f.hom.toLieHom := rfl

/-- The enveloping algebra functor `U : LieAlgCat.{max u v} R ⥤ AlgCat.{max u v} R`. -/
@[expose] noncomputable def envelopingAlgFunctor (R : Type u) [CommRing R] :
    LieAlgCat.{max u v} R ⥤ AlgCat.{max u v} R where
  obj L := AlgCat.of R (UniversalEnvelopingAlgebra R L)
  map f := AlgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.map R f.hom)
  map_id _ := AlgCat.hom_ext R <| TauCeti.UniversalEnvelopingAlgebra.map_id R
  map_comp f g := AlgCat.hom_ext R <| TauCeti.UniversalEnvelopingAlgebra.map_comp R f.hom g.hom

/-- Explicit object formula for `TauCeti.LieAlgCat.envelopingAlgFunctor`. -/
theorem envelopingAlgFunctor_obj_def (R : Type u) [CommRing R] (L : LieAlgCat.{max u v} R) :
    (envelopingAlgFunctor.{v, u} R).obj L = AlgCat.of R (UniversalEnvelopingAlgebra R L) := rfl

/-- Morphism action of `envelopingAlgFunctor R`. -/
@[simp, grind =]
theorem envelopingAlgFunctor_map {R : Type u} [CommRing R] {L K : LieAlgCat.{max u v} R}
    (f : L ⟶ K) :
    (envelopingAlgFunctor.{v, u} R).map f =
      AlgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.map R f.hom) := rfl

private noncomputable def envelopingAlgCoreHomEquiv (R : Type u) [CommRing R] :
    Adjunction.CoreHomEquiv (envelopingAlgFunctor.{v, u} R)
      (commutatorLieFunctor.{max u v, u} R) where
  homEquiv _ A :=
    { toFun := fun f ↦ ofHom ((UniversalEnvelopingAlgebra.lift R (A := A)).symm f.hom)
      invFun := fun g ↦ AlgCat.ofHom (UniversalEnvelopingAlgebra.lift R (A := A) g.hom)
      left_inv := fun f ↦ AlgCat.hom_ext R <|
        (UniversalEnvelopingAlgebra.lift R (A := A)).apply_symm_apply f.hom
      right_inv := fun g ↦ hom_ext <|
        (UniversalEnvelopingAlgebra.lift R (A := A)).symm_apply_apply g.hom }
  homEquiv_naturality_left_symm {_ L A} f g := by
    apply AlgCat.hom_ext; apply UniversalEnvelopingAlgebra.hom_ext; ext x
    have h1 : UniversalEnvelopingAlgebra.lift R (A := A) (g.hom.comp f.hom)
        (UniversalEnvelopingAlgebra.ι R x) = g.hom (f.hom x) :=
      UniversalEnvelopingAlgebra.lift_ι_apply R (A := A) (g.hom.comp f.hom) x
    have h2 : UniversalEnvelopingAlgebra.lift R (A := A) g.hom
        (TauCeti.UniversalEnvelopingAlgebra.map R f.hom (UniversalEnvelopingAlgebra.ι R x)) =
        g.hom (f.hom x) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      exact UniversalEnvelopingAlgebra.lift_ι_apply R (A := A) g.hom (f.hom x)
    exact h1.trans h2.symm
  homEquiv_naturality_right {_ _ _} _ _ := by apply hom_ext; apply LieHom.ext; intro _; rfl

/-- Canonical universal enveloping algebra adjunction
`U ⊣ (-)_Lie` (`envelopingAlgFunctor R ⊣ commutatorLieFunctor R`) over any commutative ring `R`. -/
noncomputable def envelopingAlgAdj (R : Type u) [CommRing R] :
    envelopingAlgFunctor.{v, u} R ⊣ commutatorLieFunctor.{max u v, u} R :=
  Adjunction.mkOfHomEquiv (envelopingAlgCoreHomEquiv R)

/-- Forward hom-set bijection of `envelopingAlgAdj R` evaluated at `x : L`. -/
@[simp, grind =] theorem envelopingAlgAdj_homEquiv_apply_hom {R : Type u} [CommRing R]
    (L : LieAlgCat.{max u v} R) (A : AlgCat.{max u v} R)
    (f : (envelopingAlgFunctor.{v, u} R).obj L ⟶ A) (x : L) :
    ((((envelopingAlgAdj.{v, u} R).homEquiv L A) f).hom : L → A) x =
      f.hom (UniversalEnvelopingAlgebra.ι R x) := by
  have heq : (envelopingAlgAdj.{v, u} R).homEquiv L A =
      (envelopingAlgCoreHomEquiv R).homEquiv L A :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingAlgCoreHomEquiv R)) L) A
  rw [heq]; rfl

/-- Inverse hom-set bijection of `envelopingAlgAdj R` equals `UniversalEnvelopingAlgebra.lift R`. -/
@[simp, grind =] theorem envelopingAlgAdj_homEquiv_symm_apply_hom {R : Type u} [CommRing R]
    (L : LieAlgCat.{max u v} R) (A : AlgCat.{max u v} R)
    (g : L ⟶ (commutatorLieFunctor.{max u v, u} R).obj A) :
    (((envelopingAlgAdj.{v, u} R).homEquiv L A).symm g :
      AlgCat.of R (UniversalEnvelopingAlgebra R L) ⟶ A).hom =
      UniversalEnvelopingAlgebra.lift R (A := A) g.hom := by
  have heq : (envelopingAlgAdj.{v, u} R).homEquiv L A =
      (envelopingAlgCoreHomEquiv R).homEquiv L A :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingAlgCoreHomEquiv R)) L) A
  rw [heq]; rfl

/-- The enveloping bialgebra functor `U_bialg : LieAlgCat.{max u v} R ⥤ BialgCat.{max u v} R`. -/
@[expose] noncomputable def envelopingBialgFunctor (R : Type u) [CommRing R] :
    LieAlgCat.{max u v} R ⥤ BialgCat.{max u v} R where
  obj L := BialgCat.of R (UniversalEnvelopingAlgebra R L)
  map f := BialgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R f.hom)
  map_id _ := BialgCat.hom_ext _ _ <| TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id R
  map_comp f g := BialgCat.hom_ext _ _ <|
    TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp R f.hom g.hom

/-- Explicit object formula for `TauCeti.LieAlgCat.envelopingBialgFunctor`. -/
theorem envelopingBialgFunctor_obj_def (R : Type u) [CommRing R] (L : LieAlgCat.{max u v} R) :
    (envelopingBialgFunctor.{v, u} R).obj L = BialgCat.of R (UniversalEnvelopingAlgebra R L) := rfl

/-- Morphism action of `envelopingBialgFunctor R`. -/
@[simp, grind =]
theorem envelopingBialgFunctor_map {R : Type u} [CommRing R] {L K : LieAlgCat.{max u v} R}
    (f : L ⟶ K) :
    (envelopingBialgFunctor.{v, u} R).map f =
      BialgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R f.hom) := rfl

/-- The enveloping Hopf functor `U_Hopf : LieAlgCat.{max u v} R ⥤ HopfAlgCat.{max u v} R`. -/
@[expose] noncomputable def envelopingHopfFunctor (R : Type u) [CommRing R] :
    LieAlgCat.{max u v} R ⥤ HopfAlgCat.{max u v} R where
  obj L := HopfAlgCat.of R (UniversalEnvelopingAlgebra R L)
  map f := HopfAlgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R f.hom)
  map_id _ := HopfAlgCat.hom_ext _ _ <| TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_id R
  map_comp f g := HopfAlgCat.hom_ext _ _ <|
    TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_comp R f.hom g.hom

/-- Explicit object formula for `TauCeti.LieAlgCat.envelopingHopfFunctor`. -/
theorem envelopingHopfFunctor_obj_def (R : Type u) [CommRing R] (L : LieAlgCat.{max u v} R) :
    (envelopingHopfFunctor.{v, u} R).obj L = HopfAlgCat.of R (UniversalEnvelopingAlgebra R L) := rfl

/-- Morphism action of `envelopingHopfFunctor R`. -/
@[simp, grind =]
theorem envelopingHopfFunctor_map {R : Type u} [CommRing R] {L K : LieAlgCat.{max u v} R}
    (f : L ⟶ K) :
    (envelopingHopfFunctor.{v, u} R).map f =
      HopfAlgCat.ofHom (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R f.hom) := rfl

/-- `U_bialg` factors strictly as `U_Hopf` followed by the forgetful functor
`HopfAlgCat R ⥤ BialgCat R`. -/
theorem envelopingBialgFunctor_eq_comp (R : Type u) [CommRing R] :
    envelopingBialgFunctor.{v, u} R =
      envelopingHopfFunctor.{v, u} R ⋙
        forget₂ (HopfAlgCat.{max u v} R) (BialgCat.{max u v} R) := rfl

/-- The primitive Lie functor `𝒫 : BialgCat.{v} R ⥤ LieAlgCat.{v} R` sending each `R`-bialgebra `B`
to its Lie subalgebra `Bialgebra.primitiveLieSubalgebra R B` of primitive elements under the
commutator bracket `⁅x, y⁆ = x * y - y * x`. -/
@[expose] def primitiveLieFunctor (R : Type u) [CommRing R] : BialgCat.{v} R ⥤ LieAlgCat.{v} R where
  obj B := of R (Bialgebra.primitiveLieSubalgebra R B)
  map f := ofHom (BialgHom.mapPrimitiveLieHom f.toBialgHom)
  map_id _ := hom_ext BialgHom.mapPrimitiveLieHom_id
  map_comp f g := hom_ext <| BialgHom.mapPrimitiveLieHom_comp g.toBialgHom f.toBialgHom

/-- Explicit object formula for `TauCeti.LieAlgCat.primitiveLieFunctor`. -/
theorem primitiveLieFunctor_obj_def (R : Type u) [CommRing R] (B : BialgCat.{v} R) :
    (primitiveLieFunctor R).obj B = of R (Bialgebra.primitiveLieSubalgebra R B) := rfl

/-- Morphism action of `primitiveLieFunctor R`. -/
@[simp, grind =]
theorem primitiveLieFunctor_map {R : Type u} [CommRing R] {B C : BialgCat.{v} R} (f : B ⟶ C) :
    (primitiveLieFunctor R).map f = ofHom (BialgHom.mapPrimitiveLieHom f.toBialgHom) := rfl

/-- Canonical Lie homomorphism `L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R (U(L))` corestricting
`UniversalEnvelopingAlgebra.ι R` to primitive elements. -/
@[expose] def ιPrimitiveLieHom (R : Type u) [CommRing R] (L : Type v) [LieRing L] [LieAlgebra R L] :
    L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R (UniversalEnvelopingAlgebra R L) where
  toFun x := ⟨UniversalEnvelopingAlgebra.ι R x,
    Bialgebra.mem_primitiveLieSubalgebra.mpr
      ⟨TauCeti.UniversalEnvelopingAlgebra.counit_ι R L x,
        (TauCeti.UniversalEnvelopingAlgebra.comul_ι R L x).trans (add_comm _ _)⟩⟩
  map_add' x y := Subtype.ext <| map_add (UniversalEnvelopingAlgebra.ι R) x y
  map_smul' r x := Subtype.ext <| map_smul (UniversalEnvelopingAlgebra.ι R) r x
  map_lie' {x y} := Subtype.ext <| LieHom.map_lie (UniversalEnvelopingAlgebra.ι R) x y

/-- Explicit coercion formula for `TauCeti.LieAlgCat.ιPrimitiveLieHom`. -/
@[simp, grind =] theorem coe_ιPrimitiveLieHom_apply {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] (x : L) :
    (ιPrimitiveLieHom R L x : UniversalEnvelopingAlgebra R L) =
      UniversalEnvelopingAlgebra.ι R x := rfl

/-- Characteristic-free universal bialgebra lift: any Lie homomorphism
`g : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B` lifts uniquely to an `R`-bialgebra homomorphism
`UniversalEnvelopingAlgebra R L →ₐc[R] B`. -/
@[expose] noncomputable def liftPrimitiveBialgHom {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {B : Type w} [Ring B] [Bialgebra R B]
    (g : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B) :
    UniversalEnvelopingAlgebra R L →ₐc[R] B :=
  BialgHom.ofAlgHom
    (UniversalEnvelopingAlgebra.lift R ((Bialgebra.primitiveLieSubalgebra R B).incl.comp g))
    (by
      apply UniversalEnvelopingAlgebra.hom_ext; ext x
      have hx : Bialgebra.IsPrimitiveElem R (g x : B) := (g x).prop
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply, Bialgebra.counitAlgHom_apply,
        TauCeti.UniversalEnvelopingAlgebra.counit_ι]
      exact hx.counit_eq_zero)
    (by
      apply UniversalEnvelopingAlgebra.hom_ext; ext x
      have hx : Bialgebra.IsPrimitiveElem R (g x : B) := (g x).prop
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply, Bialgebra.comulAlgHom_apply,
        TauCeti.UniversalEnvelopingAlgebra.comul_ι, map_add,
        Algebra.TensorProduct.map_tmul, map_one, LieSubalgebra.coe_incl]
      rw [hx.comul_eq_tmul_add_tmul, add_comm])

/-- Explicit underlying `AlgHom` of `TauCeti.LieAlgCat.liftPrimitiveBialgHom`. -/
theorem liftPrimitiveBialgHom_toAlgHom {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {B : Type w} [Ring B] [Bialgebra R B]
    (g : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B) :
    (liftPrimitiveBialgHom g : UniversalEnvelopingAlgebra R L →ₐ[R] B) =
      UniversalEnvelopingAlgebra.lift R ((Bialgebra.primitiveLieSubalgebra R B).incl.comp g) := rfl

/-- `liftPrimitiveBialgHom g` sends each canonical generator `ι R x` to `g x`. -/
theorem liftPrimitiveBialgHom_ι {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {B : Type w} [Ring B] [Bialgebra R B]
    (g : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B) (x : L) :
    liftPrimitiveBialgHom g (UniversalEnvelopingAlgebra.ι R x) = g x :=
  UniversalEnvelopingAlgebra.lift_ι_apply R
    ((Bialgebra.primitiveLieSubalgebra R B).incl.comp g) x

/-- Simp form of `liftPrimitiveBialgHom_ι` after unfolding `UniversalEnvelopingAlgebra.ι`. -/
@[simp] theorem liftPrimitiveBialgHom_ι' {R : Type u} [CommRing R] {L : Type v}
    [LieRing L] [LieAlgebra R L] {B : Type w} [Ring B] [Bialgebra R B]
    (g : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B) (x : L) :
    liftPrimitiveBialgHom g
      (UniversalEnvelopingAlgebra.mkAlgHom R L (TensorAlgebra.ι R x)) = g x := by
  simpa using liftPrimitiveBialgHom_ι g x

private noncomputable def envelopingBialgCoreHomEquiv (R : Type u) [CommRing R] :
    Adjunction.CoreHomEquiv (envelopingBialgFunctor.{v, u} R)
      (primitiveLieFunctor.{max u v, u} R) where
  homEquiv L B :=
    { toFun := fun ψ ↦
        ofHom ((BialgHom.mapPrimitiveLieHom ψ.toBialgHom).comp (ιPrimitiveLieHom R L))
      invFun := fun g ↦ BialgCat.ofHom (liftPrimitiveBialgHom (B := B) g.hom)
      left_inv := fun ψ ↦ by
        apply BialgCat.hom_ext; apply BialgHom.coe_toAlgHom_injective
        apply UniversalEnvelopingAlgebra.hom_ext; ext x
        exact liftPrimitiveBialgHom_ι (B := B)
          ((BialgHom.mapPrimitiveLieHom ψ.toBialgHom).comp (ιPrimitiveLieHom R L)) x
      right_inv := fun g ↦ by
        ext x; apply Subtype.ext; exact liftPrimitiveBialgHom_ι (B := B) g.hom x }
  homEquiv_naturality_left_symm {L' L B} f g := by
    let g' : L →ₗ⁅R⁆ Bialgebra.primitiveLieSubalgebra R B := g.hom
    change BialgCat.ofHom (liftPrimitiveBialgHom (B := B) (g'.comp f.hom)) =
      BialgCat.ofHom ((liftPrimitiveBialgHom (B := B) g').comp
        (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom R f.hom))
    apply congrArg BialgCat.ofHom; apply BialgHom.coe_toAlgHom_injective
    rw [BialgHom.comp_toAlgHom, TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_toAlgHom,
      liftPrimitiveBialgHom_toAlgHom, liftPrimitiveBialgHom_toAlgHom]
    apply UniversalEnvelopingAlgebra.hom_ext; ext x
    have h1 : UniversalEnvelopingAlgebra.lift R
        ((Bialgebra.primitiveLieSubalgebra R B).incl.comp (g.hom.comp f.hom))
        (UniversalEnvelopingAlgebra.ι R x) = Subtype.val (g.hom (f.hom x)) :=
      UniversalEnvelopingAlgebra.lift_ι_apply R
        ((Bialgebra.primitiveLieSubalgebra R B).incl.comp (g.hom.comp f.hom)) x
    have h2 : UniversalEnvelopingAlgebra.lift R
        ((Bialgebra.primitiveLieSubalgebra R B).incl.comp g.hom)
        (TauCeti.UniversalEnvelopingAlgebra.map R f.hom (UniversalEnvelopingAlgebra.ι R x)) =
        Subtype.val (g.hom (f.hom x)) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      exact UniversalEnvelopingAlgebra.lift_ι_apply R
        ((Bialgebra.primitiveLieSubalgebra R B).incl.comp g.hom) (f.hom x)
    exact h1.trans h2.symm
  homEquiv_naturality_right {_ _ _} _ _ := by apply hom_ext; apply LieHom.ext; intro _; rfl

/-- Characteristic-free enveloping bialgebra adjunction `U_bialg ⊣ 𝒫` over any `CommRing R`. -/
noncomputable def envelopingBialgAdj (R : Type u) [CommRing R] :
    envelopingBialgFunctor.{v, u} R ⊣ primitiveLieFunctor.{max u v, u} R :=
  Adjunction.mkOfHomEquiv (envelopingBialgCoreHomEquiv R)

/-- Forward hom-set bijection of `envelopingBialgAdj R`. -/
@[simp, grind =] theorem envelopingBialgAdj_homEquiv_apply_hom {R : Type u} [CommRing R]
    (L : LieAlgCat.{max u v} R) (B : BialgCat.{max u v} R)
    (ψ : (envelopingBialgFunctor.{v, u} R).obj L ⟶ B) :
    (((envelopingBialgAdj.{v, u} R).homEquiv L B) ψ :
      L ⟶ of R (Bialgebra.primitiveLieSubalgebra R B)).hom =
      (BialgHom.mapPrimitiveLieHom ψ.toBialgHom).comp (ιPrimitiveLieHom R L) := by
  have heq : (envelopingBialgAdj.{v, u} R).homEquiv L B =
      (envelopingBialgCoreHomEquiv R).homEquiv L B :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingBialgCoreHomEquiv R)) L) B
  rw [heq]; rfl

/-- Inverse hom-set bijection of `envelopingBialgAdj R` equals `liftPrimitiveBialgHom`. -/
@[simp, grind =] theorem envelopingBialgAdj_homEquiv_symm_toBialgHom {R : Type u} [CommRing R]
    (L : LieAlgCat.{max u v} R) (B : BialgCat.{max u v} R)
    (g : L ⟶ (primitiveLieFunctor.{max u v, u} R).obj B) :
    (((envelopingBialgAdj.{v, u} R).homEquiv L B).symm g :
      BialgCat.of R (UniversalEnvelopingAlgebra R L) ⟶ B).toBialgHom =
      liftPrimitiveBialgHom (B := B) g.hom := by
  have heq : (envelopingBialgAdj.{v, u} R).homEquiv L B =
      (envelopingBialgCoreHomEquiv R).homEquiv L B :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingBialgCoreHomEquiv R)) L) B
  rw [heq]; rfl

end Enveloping

/-! ### Domain-authentic `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing

private def spanSingletonAbelianLieHom (R : Type u) [CommRing R] (L : Type w)
    [LieRing L] [LieAlgebra R L] (v₀ : L) : ofAbelianModule R R →ₗ⁅R⁆ L where
  toLinearMap := LinearMap.toSpanSingleton R L v₀
  map_lie' {x y} := by
    let rx : R := x; let ry : R := y; change (0 : R) • v₀ = ⁅rx • v₀, ry • v₀⁆
    rw [zero_smul, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private def idAbelianToRingLieHom (R : Type u) [CommRing R] : ofAbelianModule R R →ₗ⁅R⁆ R where
  toLinearMap := LinearMap.id
  map_lie' {x y} := by
    let rx : R := x; let ry : R := y; change (0 : R) = rx * ry - ry * rx
    rw [mul_comm, sub_self]

/-- Over any nontrivial commutative ring `R`, `LieAlgCat R` contains both a nontrivial abelian
object (`ofAbelianModule R R`) and a nontrivial non-abelian object (`of R (TauCeti.heisenberg R)`),
witnessed by a monomorphism and a non-monomorphism out of the Heisenberg Lie algebra. -/
theorem exists_abelian_and_nonabelian_and_mono_separation (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (A H Q : LieAlgCat.{u} R) (f : A ⟶ H) (q : H ⟶ Q),
      Nontrivial A ∧ IsLieAbelian A ∧ Nontrivial H ∧ ¬ IsLieAbelian H ∧ Mono f ∧ ¬ Mono q := by
  let A : LieAlgCat.{u} R := ofAbelianModule R R; let H := of R (TauCeti.heisenberg R)
  let Q : LieAlgCat.{u} R := of R (LieAlgebra.Abelianization R (TauCeti.heisenberg R))
  let f : A ⟶ H :=
    ofHom (spanSingletonAbelianLieHom R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R))
  let q : H ⟶ Q := ofHom (LieAlgebra.Abelianization.mk R (TauCeti.heisenberg R))
  refine ⟨A, H, Q, f, q,
    inferInstanceAs (Nontrivial R), inferInstance,
    ⟨⟨TauCeti.heisenbergZ R, 0, TauCeti.heisenbergZ_ne_zero⟩⟩,
    TauCeti.not_isLieAbelian_heisenberg R, ?_, ?_⟩
  · rw [mono_iff_injective]
    change Function.Injective
      (LinearMap.toSpanSingleton R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R))
    intro r s hrs
    have hsub : (r - s) • TauCeti.heisenbergZ R = 0 := by simpa [sub_smul, sub_eq_zero] using hrs
    exact sub_eq_zero.mp (TauCeti.smul_heisenbergZ_eq_zero_iff.mp hsub)
  · rw [mono_iff_injective]
    exact TauCeti.not_injective_abelianization_mk_heisenberg R

/-- Over any nontrivial commutative ring `R`, the enveloping bialgebra `(envelopingBialgFunctor R)`
of the rank-one abelian Lie algebra `ofAbelianModule R R` contains both a nonzero primitive element
(`ι R 1`) and a non-primitive element (`1`). -/
theorem exists_primitive_ne_zero_and_not_primitive_in_envelopingBialg (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ x y : (envelopingBialgFunctor.{u, u} R).obj (ofAbelianModule R R),
      Bialgebra.IsPrimitiveElem R x ∧ x ≠ 0 ∧ ¬ Bialgebra.IsPrimitiveElem R y := by
  let L : LieAlgCat.{u} R := ofAbelianModule R R; let e : L := (1 : R)
  refine ⟨UniversalEnvelopingAlgebra.ι R e, (1 : UniversalEnvelopingAlgebra R L), ?_, ?_, ?_⟩
  · exact ⟨TauCeti.UniversalEnvelopingAlgebra.counit_ι R L e,
      (TauCeti.UniversalEnvelopingAlgebra.comul_ι R L e).trans (add_comm _ _)⟩
  · intro (h0 : UniversalEnvelopingAlgebra.ι R e = 0)
    have h1 : UniversalEnvelopingAlgebra.lift R (idAbelianToRingLieHom R)
        (UniversalEnvelopingAlgebra.ι R e) = 0 := by rw [h0, map_zero]
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h1
    exact one_ne_zero h1
  · exact fun h ↦ h.ne_one rfl

end Witnesses

end TauCeti.LieAlgCat
