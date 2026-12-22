module

public import PaperLib.AlgebraicTopology.Cobordism.TopologicalFieldTheory.DijkgraafWitten
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.CategoryTheory.Exact.Stable.Triangulated
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction

import PaperLib.CategoryTheory.Monoidal.ProjectiveIdeal
import Mathlib.CategoryTheory.Idempotents.KaroubiKaroubi
import TauCeti.Algebra.Category.FGModuleCat.Injective
import TauCeti.Algebra.Module.Injective.Frobenius
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Equivalence
import TauCeti.RepresentationTheory.Maschke

/-!
# Krull--Schmidt Structure, Frobenius Exactness, and Stable Triangulation of `FDRep`

This module establishes the characteristic-free decomposition, homological self-duality, and
Happel stable-triangulation theory of finite-dimensional representations `FDRep R G`:

- **Krull--Schmidt structure over Noetherian and Artinian commutative rings**
  (`FDRep.instHasFiniteBiproductsOfIsNoetherianRing`, `FDRep.instModuleFiniteHom`,
  `FDRep.instIsSemiperfectRingEnd`, `FDRep.instIsKrullSchmidt`,
  `FDRep.indecomposable_iff_isLocalRing_end`, `FDRep.exists_iso_biproduct_indecomposable`,
  `FDRep.exists_equiv_iso_of_biproduct_iso_indecomposable`): over a commutative Noetherian ring `R`,
  `FDRep R G` has all finite biproducts and finitely generated `R`-modules of morphisms; over a
  commutative Artinian ring `R`, every endomorphism ring `End V` is semiperfect, `FDRep R G` is an
  idempotent-complete Krull--Schmidt category, indecomposable objects coincide with objects having
  local endomorphism rings, and finite biproduct decompositions into indecomposables exist and are
  unique up to bijection and summand isomorphism.
- **Self-injectivity of finite group algebras** (`MonoidAlgebra.moduleInjective_self`,
  `MonoidAlgebra.moduleInjective_op_self`): for any finite group `G` over a field `k`, the
  identity-coefficient symmetric Frobenius functional `PaperLib.MonoidAlgebra.identityTrace k G`
  makes the group algebra `k[G]` both left and right self-injective.
- **Frobenius exact structure on `FDRep k G`** (`FDRep.projective_indFDRep_bot`,
  `FDRep.injective_indFDRep_bot`, `FDRep.instEnoughProjectives`, `FDRep.instEnoughInjectives`,
  `FDRep.projective_iff_injective`, `FDRep.projective_iff_moduleProjective`,
  `FDRep.injective_iff_moduleInjective`, `FDRep.abelian_isFrobenius`): across arbitrary universes
  `u, v`, induction `TauCeti.indFDRep` from the trivial subgroup `⊥ : Subgroup G` produces objects
  that are simultaneously projective and injective, the adjunction counit and unit furnish
  projective epimorphic covers and injective monomorphic hulls, projective and injective objects in
  `FDRep k G` coincide (and match projective and injective `k[G]`-modules when `k, G : Type u`),
  and `TauCeti.ExactStructure.abelian (FDRep k G)` is a Frobenius exact structure.
- **Stable representation category, Happel triangulation, and modular separation**
  (`FDRep.StableCategory`, `FDRep.stableFunctor`, `FDRep.stableFunctor_map_eq_zero_iff`,
  `FDRep.stableFunctor_map_eq_zero_iff_injective`, `FDRep.isZero_stableFunctor_obj_iff_projective`,
  `FDRep.isZero_stableFunctor_obj_iff_injective`, `FDRep.instHasShiftStableCategory`,
  `FDRep.instPretriangulatedStableCategory`, `FDRep.instIsTriangulatedStableCategory`,
  `FDRep.stableConflationTriangle_mem_distTriang`, `FDRep.isZero_stableFunctor_obj_of_neZero_card`,
  `FDRep.not_isZero_indFDRep_unit_zmod_two`, `FDRep.isZero_stableFunctor_indFDRep_unit_zmod_two`,
  `FDRep.not_isZero_stableFunctor_unit_zmod_two`): morphism and object vanishing criteria in the
  projective stable category `FDRep.StableCategory k G`, Happel's shift and triangulated structure
  with distinguished short-exact conflation triangles, complete collapse when `|G| ≠ 0` in `k`, and
  nontrivial modular survival of the trivial `C₂`-representation over `𝔽₂` alongside stable
  vanishing of the nonzero regular representation.

## Main declarations

- `FDRep.instHasFiniteBiproductsOfIsNoetherianRing`, `FDRep.instModuleFiniteHom`: finite biproducts
  and Hom-finiteness of `FDRep R G` over commutative Noetherian rings.
- `FDRep.instIsSemiperfectRingEnd`, `FDRep.instIsKrullSchmidt`,
  `FDRep.indecomposable_iff_isLocalRing_end`, `FDRep.exists_iso_biproduct_indecomposable`,
  `FDRep.exists_equiv_iso_of_biproduct_iso_indecomposable`,
  `FDRep.exists_equiv_iso_of_iso_biproduct_indecomposable`: semiperfect endomorphism rings and full
  Krull--Schmidt existence and uniqueness over commutative Artinian rings.
- `FDRep.StableCategory`, `FDRep.stableFunctor`: the projective stable representation category and
  its canonical additive quotient functor.
- `MonoidAlgebra.nakayamaAut_identityTrace`, `MonoidAlgebra.moduleInjective_self`,
  `MonoidAlgebra.moduleInjective_op_self`: triviality of the Nakayama automorphism of
  `PaperLib.MonoidAlgebra.identityTrace` and left and right
  self-injectivity of `k[G]` for a finite group `G` over a field `k`.
- `FDRep.projective_indFDRep_bot`, `FDRep.injective_indFDRep_bot`,
  `FDRep.epi_counit_indResFDRep_bot`, `FDRep.mono_unit_resIndFDRep_bot`,
  `FDRep.instEnoughProjectives`, `FDRep.instEnoughInjectives`, `FDRep.projective_iff_injective`,
  `FDRep.projective_iff_moduleProjective`, `FDRep.injective_iff_moduleInjective`,
  `FDRep.moduleProjective_iff_moduleInjective`, `FDRep.abelian_isFrobenius`: Frobenius exactness and
  projective--injective coincidence for `FDRep k G`.
- `FDRep.stableFunctor_map_eq_zero_iff`, `FDRep.stableFunctor_map_eq_zero_iff_injective`,
  `FDRep.isZero_stableFunctor_obj_iff_projective`, `FDRep.isZero_stableFunctor_obj_iff_injective`,
  `FDRep.instHasShiftStableCategory`, `FDRep.instAdditiveShiftFunctorStableCategory`,
  `FDRep.instPretriangulatedStableCategory`, `FDRep.instIsTriangulatedStableCategory`,
  `FDRep.stableConflationTriangle_mem_distTriang`, `FDRep.mk_distinguished_of_shortExact`: Happel's
  triangulated structure and stable vanishing characterizations on `FDRep.StableCategory k G`.
- `FDRep.projective_of_neZero_card`, `FDRep.isZero_stableFunctor_obj_of_neZero_card`,
  `FDRep.not_isZero_indFDRep_unit_zmod_two`, `FDRep.isZero_stableFunctor_indFDRep_unit_zmod_two`,
  `FDRep.not_isZero_leftRegular_zmod_two`, `FDRep.isZero_stableFunctor_leftRegular_zmod_two`,
  `FDRep.not_isZero_stableFunctor_unit_zmod_two`: semisimple collapse when `(Nat.card G : k) ≠ 0`
  versus nontrivial modular survival for `G = C₂` over `𝔽₂`.

## References

* Henry Harman, *The permutation dimension of the Klein 4-group*, arXiv:2507.11469 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated TauCeti

universe u v w

/-! ### Part 1: Hom-finiteness and Krull--Schmidt structure on `FDRep R G` -/

namespace FDRep

section Noetherian

variable {R : Type u} {G : Type v} [CommRing R] [IsNoetherianRing R] [Monoid G]

/-- Over a commutative Noetherian ring `R`, the abelian category `FDRep R G` has all finite
biproducts. -/
noncomputable instance instHasFiniteBiproductsOfIsNoetherianRing :
    HasFiniteBiproducts (FDRep R G) :=
  Abelian.hasFiniteBiproducts

/-- Over a commutative Noetherian ring `R`, the `R`-module of linear maps between two finitely
generated `R`-modules is finitely generated. -/
private theorem moduleFinite_linearMap {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N] :
    Module.Finite R (M →ₗ[R] N) := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R M
  exact Module.Finite.of_injective (LinearMap.lcomp R N p) fun f g hfg ↦
    LinearMap.ext <| hp.forall.mpr fun x ↦ LinearMap.congr_fun hfg x

/-- Over a commutative Noetherian ring `R`, every morphism space `V ⟶ W` in `FDRep R G` is a
finitely generated `R`-module. -/
instance instModuleFiniteHom (V W : FDRep R G) : Module.Finite R (V ⟶ W) := by
  have hlin : Module.Finite R (V →ₗ[R] W) := moduleFinite_linearMap
  have hfg : Module.Finite R
      ((forget₂ (FDRep R G) (FGModuleCat R)).obj V ⟶
        (forget₂ (FDRep R G) (FGModuleCat R)).obj W) :=
    hlin.equiv (ModuleCat.homLinearEquiv.symm.trans InducedCategory.homLinearEquiv.symm)
  exact Module.Finite.of_injective
    ((forget₂ (FDRep R G) (FGModuleCat R)).mapLinearMap R (X := V) (Y := W))
    (Functor.map_injective (forget₂ (FDRep R G) (FGModuleCat R)))

/-- Over a commutative Noetherian ring `R`, the endomorphism algebra `End V` of any object
`V : FDRep R G` is finitely generated as an `R`-module. -/
instance instModuleFiniteEnd (V : FDRep R G) : Module.Finite R (End V) :=
  Module.Finite.equiv End.linearEquiv.symm

end Noetherian

section Artinian

variable {R : Type u} {G : Type v} [CommRing R] [IsArtinianRing R] [Monoid G]

/-- Over a commutative Artinian ring `R`, the endomorphism ring `End V` of every object
`V : FDRep R G` is semiperfect. -/
instance instIsSemiperfectRingEnd (V : FDRep R G) : IsSemiperfectRing (End V) :=
  IsSemiperfectRing.of_finite R (End V)

/-- Over a commutative Artinian ring `R`, the category `FDRep R G` of finitely generated `R`-linear
representations of any monoid `G` is a Krull--Schmidt category. -/
instance instIsKrullSchmidt : IsKrullSchmidt (FDRep R G) :=
  isKrullSchmidt_of_module_finite R

/-- Over a commutative Artinian ring `R`, an object `V : FDRep R G` is indecomposable if and only if
its endomorphism ring `End V` is a local ring. -/
theorem indecomposable_iff_isLocalRing_end (V : FDRep R G) :
    Indecomposable V ↔ IsLocalRing (End V) :=
  IsKrullSchmidt.indecomposable_iff_isLocalRing_end V

/-- Over a commutative Artinian ring `R`, every object `V : FDRep R G` is isomorphic to a finite
biproduct of indecomposable representations whose endomorphism rings are local. -/
theorem exists_iso_biproduct_indecomposable (V : FDRep R G) :
    ∃ (n : ℕ) (P : Fin n → FDRep R G),
      (∀ i, Indecomposable (P i)) ∧ (∀ i, IsLocalRing (End (P i))) ∧ Nonempty (V ≅ ⨁ P) := by
  obtain ⟨n, P, hloc, hIso⟩ := IsKrullSchmidt.exists_iso_biproduct V
  exact ⟨n, P, fun i ↦ (indecomposable_iff_isLocalRing_end (P i)).mpr (hloc i), hloc, hIso⟩

/-- **Krull--Schmidt uniqueness in `FDRep R G`**: over a commutative Artinian ring `R`, any two
isomorphic finite biproducts of indecomposable objects in `FDRep R G` have index types related by a
bijection matching summands up to isomorphism. -/
theorem exists_equiv_iso_of_biproduct_iso_indecomposable {ι : Type w} {κ : Type*}
    [Finite ι] [Finite κ] (X : ι → FDRep R G) (Y : κ → FDRep R G)
    (hX : ∀ i, Indecomposable (X i)) (hY : ∀ j, Indecomposable (Y j)) (e : ⨁ X ≅ ⨁ Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) :=
  exists_equiv_iso_of_biproduct_iso_of_isLocalRing X Y
    (fun i ↦ (indecomposable_iff_isLocalRing_end (X i)).mp (hX i))
    (fun j ↦ (indecomposable_iff_isLocalRing_end (Y j)).mp (hY j)) e

/-- **Krull--Schmidt uniqueness for decompositions of a fixed representation**: if `V : FDRep R G`
over a commutative Artinian ring `R` is isomorphic to two finite biproducts `⨁ X` and `⨁ Y` of
indecomposable objects, there is an equivalence `σ : ι ≃ κ` with `X i ≅ Y (σ i)` for all `i`. -/
theorem exists_equiv_iso_of_iso_biproduct_indecomposable {V : FDRep R G} {ι : Type w} {κ : Type*}
    [Finite ι] [Finite κ] (X : ι → FDRep R G) (Y : κ → FDRep R G)
    (hX : ∀ i, Indecomposable (X i)) (hY : ∀ j, Indecomposable (Y j))
    (eX : V ≅ ⨁ X) (eY : V ≅ ⨁ Y) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (X i ≅ Y (σ i)) :=
  exists_equiv_iso_of_biproduct_iso_indecomposable X Y hX hY (eX.symm ≪≫ eY)

end Artinian

/-! ### Part 2: Stable representation category and general projective vanishing -/

section StableCategoryDef

variable (k : Type u) (G : Type v) [Field k] [Group G]

/-- The **projective stable representation category** $\underline{\mathrm{Rep}}_k^{\mathrm{fd}}(G)$
of a group `G` over a field `k`, defined as the additive quotient of the canonical abelian
exact structure on `FDRep k G` modulo morphisms factoring through projective objects. -/
noncomputable abbrev StableCategory : Type (max (u + 1) v) :=
  (ExactStructure.abelian (FDRep k G)).ProjectiveStableCategory

/-- The canonical additive quotient functor $Q_{k, G} : \mathrm{Rep}_k^{\mathrm{fd}}(G) \to
\underline{\mathrm{Rep}}_k^{\mathrm{fd}}(G)$ sending morphisms factoring through projectives to
zero. -/
noncomputable abbrev stableFunctor : FDRep k G ⥤ StableCategory k G :=
  (ExactStructure.abelian (FDRep k G)).projectiveStableFunctor

variable {k G}

/-- For any group `G` over a field `k`, a morphism `f : V ⟶ W` in `FDRep k G` maps to zero in
`FDRep.StableCategory k G` if and only if it factors through a projective object of `FDRep k G`. -/
theorem stableFunctor_map_eq_zero_iff {V W : FDRep k G} (f : V ⟶ W) :
    (stableFunctor k G).map f = 0 ↔
      ∃ P : FDRep k G, Projective P ∧ ∃ (i : V ⟶ P) (p : P ⟶ W), f = i ≫ p := by
  rw [ExactStructure.projectiveStableFunctor_map_eq_zero_iff, ObjectProperty.factorsThrough_iff]
  simp only [ExactStructure.abelian_isProjective_iff]

/-- For any group `G` over a field `k`, two morphisms `f, g : V ⟶ W` in `FDRep k G` become equal in
`FDRep.StableCategory k G` if and only if their difference `f - g` factors through a projective
object of `FDRep k G`. -/
theorem stableFunctor_map_eq_iff {V W : FDRep k G} (f g : V ⟶ W) :
    (stableFunctor k G).map f = (stableFunctor k G).map g ↔
      ∃ P : FDRep k G, Projective P ∧ ∃ (i : V ⟶ P) (p : P ⟶ W), f - g = i ≫ p := by
  rw [← sub_eq_zero, ← Functor.map_sub, stableFunctor_map_eq_zero_iff]

/-- For any group `G` over a field `k`, an object `V : FDRep k G` becomes zero in
`FDRep.StableCategory k G` if and only if `V` is projective in `FDRep k G`. -/
theorem isZero_stableFunctor_obj_iff_projective (V : FDRep k G) :
    IsZero ((stableFunctor k G).obj V) ↔ Projective V := by
  rw [ExactStructure.isZero_projectiveStableFunctor_obj_iff,
    ExactStructure.abelian_isProjective_iff]

end StableCategoryDef

end FDRep

/-! ### Part 3: Self-injectivity of finite group algebras -/

namespace MonoidAlgebra

open scoped MonoidAlgebra

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- Because `PaperLib.MonoidAlgebra.identityTrace k G` is a symmetric Frobenius functional
on `k[G]`, its Nakayama automorphism on the finite-dimensional group algebra `k[G]` is the
identity. -/
@[simp]
theorem nakayamaAut_identityTrace :
    (PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace (R := k) (G := G)).nakayamaAut =
      AlgEquiv.refl :=
  (PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace (R := k)
    (G := G)).nakayamaAut_eq_refl_iff.mpr PaperLib.MonoidAlgebra.identityTrace_mul_comm

/-- For a finite group `G` over a field `k`, the group algebra `k[G]` is left self-injective
(injective as a left `k[G]`-module) via its symmetric Frobenius identity-coefficient trace. -/
theorem moduleInjective_self : Module.Injective k[G] k[G] :=
  (PaperLib.MonoidAlgebra.isSymmetricFrobeniusFunctional_identityTrace (R := k)
    (G := G)).isFrobeniusFunctional.moduleInjective_self

/-- For a finite group `G` over a field `k`, the group algebra `k[G]` is right self-injective
(injective as a right `k[G]`-module, i.e., as a left `k[G]ᵐᵒᵖ`-module) via its symmetric Frobenius
identity-coefficient trace. -/
theorem moduleInjective_op_self : Module.Injective k[G]ᵐᵒᵖ k[G] :=
  (PaperLib.MonoidAlgebra.isSymmetricFrobeniusFunctional_identityTrace (R := k)
    (G := G)).isFrobeniusFunctional.moduleInjective_op_self

end MonoidAlgebra

/-! ### Part 4: Frobenius exactness and Happel triangulation of `FDRep k G` -/

namespace FDRep

section SubsingletonGroup

variable {k : Type u} {H : Type v} [Field k] [Group H] [Subsingleton H]

/-- Over a field `k`, every finite-dimensional representation of a subsingleton group `H` is
projective, since morphisms in `FDRep k H` reduce to `k`-linear maps in `FGModuleCat k`. -/
private theorem projective_of_subsingleton (W : FDRep k H) : Projective W where
  factors {E X} f e _ := by
    have hEpi : Epi e.hom := (Action.forget (FGModuleCat k) H).map_epi e
    have hW : Projective W.V := FGModuleCat.projective k W.V
    obtain ⟨g, hg⟩ := @Projective.factors _ _ W.V hW E.V X.V f.hom e.hom hEpi
    refine ⟨⟨g, fun h ↦ ?_⟩, Action.Hom.ext hg⟩
    obtain rfl : h = 1 := Subsingleton.elim h 1
    simp [Action.ρ_one]

/-- Over a field `k`, every finite-dimensional representation of a subsingleton group `H` is
injective, by rigid duality from `projective_of_subsingleton` applied to `Wᘁ`. -/
private theorem injective_of_subsingleton (W : FDRep k H) : Injective W := by
  have : Projective (Wᘁ) := projective_of_subsingleton (Wᘁ)
  exact PaperLib.CategoryTheory.injective_of_projective_rightDual W

end SubsingletonGroup

section FrobeniusExact

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- Induction from the trivial subgroup `⊥ : Subgroup G` sends every `W : FDRep k (⊥ : Subgroup G)`
to a projective object of `FDRep k G`. -/
theorem projective_indFDRep_bot (W : FDRep k (⊥ : Subgroup G)) :
    Projective (indFDRep W) := by
  have hW : Projective W := projective_of_subsingleton W
  have : (Action.res (FGModuleCat k) (⊥ : Subgroup G).subtype).PreservesEpimorphisms :=
    ⟨fun {X Y} f _ ↦ by
      have : Epi f.hom := (Action.forget (FGModuleCat k) G).map_epi f
      exact (Action.forget (FGModuleCat k) (⊥ : Subgroup G)).epi_of_epi_map this⟩
  have hF : Projective ((indFDRepFunctor (k := k) (S := (⊥ : Subgroup G))).obj W) :=
    indResFDRepAdjunction.map_projective W hW
  exact Projective.of_iso (eqToIso (indFDRepFunctor_obj W)) hF

/-- Induction from the trivial subgroup `⊥ : Subgroup G` sends every `W : FDRep k (⊥ : Subgroup G)`
to an injective object of `FDRep k G`. -/
theorem injective_indFDRep_bot (W : FDRep k (⊥ : Subgroup G)) :
    Injective (indFDRep W) := by
  have hW : Injective W := injective_of_subsingleton W
  have : (Action.res (FGModuleCat k) (⊥ : Subgroup G).subtype).PreservesMonomorphisms :=
    ⟨fun {X Y} f _ ↦ by
      have : Mono f.hom := (Action.forget (FGModuleCat k) G).map_mono f
      exact (Action.forget (FGModuleCat k) (⊥ : Subgroup G)).mono_of_mono_map this⟩
  have hF : Injective ((indFDRepFunctor (k := k) (S := (⊥ : Subgroup G))).obj W) :=
    resIndFDRepAdjunction.map_injective W hW
  exact Injective.of_iso (eqToIso (indFDRepFunctor_obj W)) hF

/-- For a finite group `G` over a field `k`, the counit component
`ε_V : Ind_⊥^G (Res_⊥^G V) ⟶ V` of `TauCeti.indResFDRepAdjunction` is an epimorphism in
`FDRep k G`, because its restriction to `⊥` admits a section by the triangle identity and
restriction reflects epimorphisms. -/
theorem epi_counit_indResFDRep_bot (V : FDRep k G) :
    Epi ((indResFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).counit.app V) := by
  let R := Action.res (FGModuleCat k) (⊥ : Subgroup G).subtype
  let adj := indResFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))
  have : IsSplitEpi (R.map (adj.counit.app V)) :=
    ⟨⟨adj.unit.app (R.obj V), adj.right_triangle_components V⟩⟩
  have hEpiFG : Epi (adj.counit.app V).hom :=
    (Action.forget (FGModuleCat k) (⊥ : Subgroup G)).map_epi (R.map (adj.counit.app V))
  exact (Action.forget (FGModuleCat k) G).epi_of_epi_map hEpiFG

/-- For a finite group `G` over a field `k`, the unit component
`η_V : V ⟶ Ind_⊥^G (Res_⊥^G V)` of `TauCeti.resIndFDRepAdjunction` is a monomorphism in
`FDRep k G`, because its restriction to `⊥` admits a retraction by the triangle identity and
restriction reflects monomorphisms. -/
theorem mono_unit_resIndFDRep_bot (V : FDRep k G) :
    Mono ((resIndFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).unit.app V) := by
  let R := Action.res (FGModuleCat k) (⊥ : Subgroup G).subtype
  let adj := resIndFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))
  have : IsSplitMono (R.map (adj.unit.app V)) :=
    ⟨⟨adj.counit.app (R.obj V), adj.left_triangle_components V⟩⟩
  have hMonoFG : Mono (adj.unit.app V).hom :=
    (Action.forget (FGModuleCat k) (⊥ : Subgroup G)).map_mono (R.map (adj.unit.app V))
  exact (Action.forget (FGModuleCat k) G).mono_of_mono_map hMonoFG

/-- For any finite group `G` over any field `k`, `FDRep k G` has enough projectives, presented via
the counit `Ind_⊥^G (Res_⊥^G V) ↠ V`. -/
instance instEnoughProjectives : EnoughProjectives (FDRep k G) where
  presentation V :=
    ⟨{ p := indFDRep (Subgroup.resFDRep (⊥ : Subgroup G) V)
       projective := projective_indFDRep_bot _
       f := eqToHom (indFDRepFunctor_obj _).symm ≫
         (indResFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).counit.app V
       epi := by
         have := epi_counit_indResFDRep_bot V
         infer_instance }⟩

/-- For any finite group `G` over any field `k`, `FDRep k G` has enough injectives, presented via
the unit `V ↪ Ind_⊥^G (Res_⊥^G V)`. -/
instance instEnoughInjectives : EnoughInjectives (FDRep k G) where
  presentation V :=
    ⟨{ J := indFDRep (Subgroup.resFDRep (⊥ : Subgroup G) V)
       injective := injective_indFDRep_bot _
       f := (resIndFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).unit.app V ≫
         eqToHom (indFDRepFunctor_obj _)
       mono := by
         have := mono_unit_resIndFDRep_bot V
         infer_instance }⟩

/-- For any finite group `G` over any field `k` (across arbitrary universes `u, v`), an object
`V : FDRep k G` is projective if and only if it is injective. -/
theorem projective_iff_injective (V : FDRep k G) :
    Projective V ↔ Injective V := by
  constructor
  · intro _
    let P := indFDRep (Subgroup.resFDRep (⊥ : Subgroup G) V)
    let π : P ⟶ V := eqToHom (indFDRepFunctor_obj _).symm ≫
      (indResFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).counit.app V
    have : Epi π := by
      have := epi_counit_indResFDRep_bot V
      infer_instance
    have : Injective P := injective_indFDRep_bot _
    exact Retract.injective ⟨Projective.factorThru (𝟙 V) π, π, Projective.factorThru_comp (𝟙 V) π⟩
  · intro _
    let J := indFDRep (Subgroup.resFDRep (⊥ : Subgroup G) V)
    let ι : V ⟶ J := (resIndFDRepAdjunction (k := k) (S := (⊥ : Subgroup G))).unit.app V ≫
      eqToHom (indFDRepFunctor_obj _)
    have : Mono ι := by
      have := mono_unit_resIndFDRep_bot V
      infer_instance
    have : Projective J := projective_indFDRep_bot _
    exact Retract.projective ⟨ι, Injective.factorThru (𝟙 V) ι, Injective.comp_factorThru (𝟙 V) ι⟩

/-- **Frobenius exactness of `FDRep k G`**: for any finite group `G` over any field `k`, the
canonical abelian exact structure on `FDRep k G` is a Frobenius exact structure. -/
theorem abelian_isFrobenius :
    (ExactStructure.abelian (FDRep k G)).IsFrobenius where
  enoughProjectives := ExactStructure.abelian_enoughProjectives
  enoughInjectives := ExactStructure.abelian_enoughInjectives
  projective_iff_injective V := by
    rw [ExactStructure.abelian_isProjective_iff, ExactStructure.abelian_isInjective_iff]
    exact projective_iff_injective V

end FrobeniusExact

section ModuleComparison

open scoped MonoidAlgebra

variable {k G : Type u} [Field k] [Group G] [Finite G]

/-- When `k` and `G` share a universe `u`, an object `V : FDRep k G` is projective in `FDRep k G` if
and only if its underlying group-algebra module `Representation.asModule V.ρ` is a projective
`k[G]`-module. -/
theorem projective_iff_moduleProjective (V : FDRep k G) :
    Projective V ↔ Module.Projective k[G] (Representation.asModule V.ρ) := by
  have : IsNoetherianRing k[G] := IsNoetherianRing.of_finite k k[G]
  let e := fdRepEquivalence k G
  have hF : (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (ExactStructure.abelian (FGModuleCat.{u} k[G])) e.functor :=
    ExactStructure.isConflationExact_abelian e.functor
  have hG : (ExactStructure.abelian (FGModuleCat.{u} k[G])).IsConflationExact
      (ExactStructure.abelian (FDRep k G)) e.inverse :=
    ExactStructure.isConflationExact_abelian e.inverse
  have h1 : Projective V ↔ Projective (e.functor.obj V) := by
    rw [← ExactStructure.abelian_isProjective_iff, ← ExactStructure.abelian_isProjective_iff]
    exact ((ExactStructure.abelian (FDRep k G)).isProjective_map_equivalence_iff
      (ExactStructure.abelian (FGModuleCat.{u} k[G])) e hF hG V).symm
  rw [h1]
  let eqIso : (e.functor.obj V).obj ≅ ModuleCat.of k[G] (Representation.asModule V.ρ) :=
    eqToIso (fdRepEquivalence_functor_obj_obj k G V)
  let linEq : (e.functor.obj V) ≃ₗ[k[G]] Representation.asModule V.ρ :=
    eqIso.toLinearEquiv
  constructor
  · intro _
    have : Module.Projective k[G] (e.functor.obj V) :=
      FGModuleCat.moduleProjective_of_projective (e.functor.obj V)
    exact Module.Projective.of_equiv linEq
  · intro _
    have : Module.Projective k[G] (e.functor.obj V) :=
      Module.Projective.of_equiv linEq.symm
    exact FGModuleCat.projective_of_moduleProjective k[G] (e.functor.obj V)

/-- When `k` and `G` share a universe `u`, an object `V : FDRep k G` is injective in `FDRep k G` if
and only if its underlying group-algebra module `Representation.asModule V.ρ` is an injective
`k[G]`-module. -/
theorem injective_iff_moduleInjective (V : FDRep k G) :
    Injective V ↔ Module.Injective k[G] (Representation.asModule V.ρ) := by
  have : IsNoetherianRing k[G] := IsNoetherianRing.of_finite k k[G]
  let e := fdRepEquivalence k G
  have hF : (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (ExactStructure.abelian (FGModuleCat.{u} k[G])) e.functor :=
    ExactStructure.isConflationExact_abelian e.functor
  have hG : (ExactStructure.abelian (FGModuleCat.{u} k[G])).IsConflationExact
      (ExactStructure.abelian (FDRep k G)) e.inverse :=
    ExactStructure.isConflationExact_abelian e.inverse
  let eqIso : (e.functor.obj V).obj ≅ ModuleCat.of k[G] (Representation.asModule V.ρ) :=
    eqToIso (fdRepEquivalence_functor_obj_obj k G V)
  let linEq : (e.functor.obj V) ≃ₗ[k[G]] Representation.asModule V.ρ :=
    eqIso.toLinearEquiv
  constructor
  · intro hIV
    have hPV : Projective V := (projective_iff_injective V).mpr hIV
    have : Module.Projective k[G] (Representation.asModule V.ρ) :=
      (projective_iff_moduleProjective V).mp hPV
    exact (PaperLib.MonoidAlgebra.isFrobeniusFunctional_identityTrace (R := k) (G := G))
      |>.moduleInjective_of_projective (Representation.asModule V.ρ)
  · intro _
    have : Module.Injective k[G] (e.functor.obj V) :=
      Module.Injective.of_ringEquiv (RingEquiv.refl k[G]) linEq.symm
    have hIe : Injective (e.functor.obj V) :=
      FGModuleCat.injective_of_moduleInjective (e.functor.obj V)
    rw [← ExactStructure.abelian_isInjective_iff] at hIe ⊢
    exact ((ExactStructure.abelian (FDRep k G)).isInjective_map_equivalence_iff
      (ExactStructure.abelian (FGModuleCat.{u} k[G])) e hF hG V).mp hIe

/-- For any finite group `G` over a field `k` in the same universe, the underlying `k[G]`-module of
`V : FDRep k G` is projective if and only if it is injective. -/
theorem moduleProjective_iff_moduleInjective (V : FDRep k G) :
    Module.Projective k[G] (Representation.asModule V.ρ) ↔
      Module.Injective k[G] (Representation.asModule V.ρ) := by
  rw [← projective_iff_moduleProjective, ← injective_iff_moduleInjective, projective_iff_injective]

end ModuleComparison

/-! ### Part 5: Injective stable characterizations and Happel's triangulated structure -/

section StableTriangulated

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

/-- For a finite group `G` over a field `k`, a morphism `f : V ⟶ W` in `FDRep k G` maps to zero in
`FDRep.StableCategory k G` if and only if it factors through an injective object of `FDRep k G`. -/
theorem stableFunctor_map_eq_zero_iff_injective {V W : FDRep k G} (f : V ⟶ W) :
    (stableFunctor k G).map f = 0 ↔
      ∃ I : FDRep k G, Injective I ∧ ∃ (i : V ⟶ I) (p : I ⟶ W), f = i ≫ p := by
  rw [stableFunctor_map_eq_zero_iff]
  simp only [projective_iff_injective]

/-- For a finite group `G` over a field `k`, an object `V : FDRep k G` becomes zero in
`FDRep.StableCategory k G` if and only if `V` is injective in `FDRep k G`. -/
theorem isZero_stableFunctor_obj_iff_injective (V : FDRep k G) :
    IsZero ((stableFunctor k G).obj V) ↔ Injective V := by
  rw [isZero_stableFunctor_obj_iff_projective, projective_iff_injective]

/-- **Happel's shift structure**: for a finite group `G` over a field `k`, the projective stable
category `FDRep.StableCategory k G` carries the `ℤ`-shift generated by stable suspension (cosyzygy
modulo injectives). -/
noncomputable instance instHasShiftStableCategory :
    HasShift (StableCategory k G) ℤ :=
  (abelian_isFrobenius (k := k) (G := G)).stableHasShift

/-- Every integral shift functor on `FDRep.StableCategory k G` is additive. -/
instance instAdditiveShiftFunctorStableCategory (n : ℤ) :
    (shiftFunctor (StableCategory k G) n).Additive :=
  (abelian_isFrobenius (k := k) (G := G)).stableShiftFunctor_additive n

/-- **Happel's pretriangulated structure**: `FDRep.StableCategory k G` is pretriangulated, with
distinguished triangles generated up to isomorphism by standard conflation triangles of short exact
sequences in `FDRep k G`. -/
noncomputable instance instPretriangulatedStableCategory :
    Pretriangulated (StableCategory k G) :=
  (abelian_isFrobenius (k := k) (G := G)).stablePretriangulated

/-- **Happel's theorem for `FDRep k G`**: for any finite group `G` over any field `k`, the
projective stable category `FDRep.StableCategory k G` is a triangulated category. -/
instance instIsTriangulatedStableCategory :
    IsTriangulated (StableCategory k G) :=
  (abelian_isFrobenius (k := k) (G := G)).stableIsTriangulated

/-- Every short exact sequence `S` in `FDRep k G` induces a distinguished triangle in
`FDRep.StableCategory k G` via Happel's conflation triangle construction. -/
theorem stableConflationTriangle_mem_distTriang (S : ShortComplex (FDRep k G))
    (hS : S.ShortExact) :
    (abelian_isFrobenius (k := k) (G := G)).stableConflationTriangle S
      ((ExactStructure.abelian_conflation S).mpr hS) ∈ distTriang (StableCategory k G) := by
  rw [ExactStructure.IsFrobenius.stablePretriangulated_distinguishedTriangles]
  exact (abelian_isFrobenius (k := k) (G := G)).stableConflationTriangle_mem S
    ((ExactStructure.abelian_conflation S).mpr hS)

/-- Written explicitly in terms of its three arrows, any short exact sequence
`0 → X → Y → Z → 0` in `FDRep k G` induces a distinguished triangle
`Q(X) ⟶ Q(Y) ⟶ Q(Z) ⟶ Q(X)⟦1⟧` in `FDRep.StableCategory k G`. -/
theorem mk_distinguished_of_shortExact {X Y Z : FDRep k G} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    Triangle.mk ((stableFunctor k G).map f) ((stableFunctor k G).map g)
      ((stableFunctor k G).map
        ((abelian_isFrobenius (k := k) (G := G)).connectingMap
          ((ExactStructure.abelian_conflation _).mpr hS)) ≫
        ((abelian_isFrobenius (k := k) (G := G)).stableSuspensionObjIsoShift X).hom) ∈
      distTriang (StableCategory k G) :=
  (abelian_isFrobenius (k := k) (G := G)).mk_distinguished_of_conflation
    ((ExactStructure.abelian_conflation _).mpr hS) rfl

end StableTriangulated

/-! ### Part 6: Semisimple collapse versus modular survival in `FDRep.StableCategory` -/

section SemisimpleAndModularSeparation

/-- When `|G|` is nonzero in `k` (`[NeZero (Nat.card G : k)]`), Maschke's theorem splits every short
exact sequence in `FDRep k G`, so every object `V : FDRep k G` is projective. -/
theorem projective_of_neZero_card {k : Type u} {G : Type v} [Field k] [Group G]
    [NeZero (Nat.card G : k)] (V : FDRep k G) :
    Projective V := by
  refine ⟨fun {E X} f e _ ↦ ?_⟩
  have hS : (ShortComplex.mk (kernel.ι e) e (kernel.condition e)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel e) inferInstance inferInstance
  obtain ⟨sp⟩ := TauCeti.FDRep.nonempty_splitting_of_shortExact hS
  exact ⟨f ≫ sp.s, by rw [Category.assoc, sp.s_g, Category.comp_id]⟩

/-- **Semisimple collapse of the stable category**: when `(Nat.card G : k) ≠ 0`, every object `V` of
`FDRep k G` maps to a zero object in `FDRep.StableCategory k G`. -/
theorem isZero_stableFunctor_obj_of_neZero_card {k : Type u} {G : Type v} [Field k] [Group G]
    [NeZero (Nat.card G : k)] (V : FDRep k G) :
    IsZero ((stableFunctor k G).obj V) :=
  (isZero_stableFunctor_obj_iff_projective V).mpr (projective_of_neZero_card V)

/-- For any finite group `G` over a field `k` in the same universe, the bundled left regular
representation `FDRep.of (Representation.leftRegular k G)` is projective in `FDRep k G`. -/
theorem projective_leftRegular {k G : Type u} [Field k] [Group G] [Finite G] :
    Projective (FDRep.of (Representation.leftRegular k G)) := by
  refine (forget₂ (FDRep k G) (_root_.Rep.{u} k G)).projective_of_map_projective ?_
  have hobj : (forget₂ (FDRep k G) (_root_.Rep.{u} k G)).obj
      (FDRep.of (Representation.leftRegular k G)) = _root_.Rep.leftRegular k G := rfl
  rw [hobj]
  infer_instance

/-- Over `k = ZMod 2` for `G = Multiplicative (ZMod 2)`, the representation
`TauCeti.indFDRep (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2)))))` induced from the
trivial subgroup is nonzero in `FDRep (ZMod 2) (Multiplicative (ZMod 2))` (having dimension `2`). -/
theorem not_isZero_indFDRep_unit_zmod_two :
    ¬ IsZero (indFDRep (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2)))))) := by
  intro hz
  let P := indFDRep (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2)))))
  have hfin : Module.finrank (ZMod 2) P = 2 := by
    rw [finrank_indFDRep, Subgroup.index_bot]
    have hunit : Module.finrank (ZMod 2)
        (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))))) = 1 :=
      Module.finrank_self (ZMod 2)
    have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hunit, hcard, mul_one]
  have hid : 𝟙 P = 0 := hz.eq_of_src _ _
  have hsub : Subsingleton P :=
    ⟨fun x y ↦ by
      have hx : x = 0 := congrArg (fun φ : P ⟶ P ↦ φ.hom.hom.hom x) hid
      have hy : y = 0 := congrArg (fun φ : P ⟶ P ↦ φ.hom.hom.hom y) hid
      exact hx.trans hy.symm⟩
  have hfin0 : Module.finrank (ZMod 2) P = 0 := Module.finrank_zero_of_subsingleton
  omega

/-- Over `k = ZMod 2` for `G = Multiplicative (ZMod 2)`, the nonzero induced representation
`TauCeti.indFDRep (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2)))))` maps to a zero
object in `FDRep.StableCategory (ZMod 2) (Multiplicative (ZMod 2))`. -/
theorem isZero_stableFunctor_indFDRep_unit_zmod_two :
    IsZero ((stableFunctor (ZMod 2) (Multiplicative (ZMod 2))).obj
      (indFDRep (𝟙_ (FDRep (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))))))) :=
  (isZero_stableFunctor_obj_iff_projective _).mpr (projective_indFDRep_bot _)

/-- Over `k = ZMod 2` for `G = Multiplicative (ZMod 2)`, the regular representation
`FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))` is nonzero in
`FDRep (ZMod 2) (Multiplicative (ZMod 2))`. -/
theorem not_isZero_leftRegular_zmod_two :
    ¬ IsZero (FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))) := by
  intro hz
  let R := FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))
  have hid : 𝟙 R = 0 := hz.eq_of_src _ _
  have h10 : (1 : MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))) = 0 :=
    congrArg (fun φ : R ⟶ R ↦ φ.hom.hom.hom 1) hid
  exact one_ne_zero h10

/-- Over `k = ZMod 2` for `G = Multiplicative (ZMod 2)`, the regular representation
`FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2)))` vanishes in the stable
category `FDRep.StableCategory (ZMod 2) (Multiplicative (ZMod 2))`. -/
theorem isZero_stableFunctor_leftRegular_zmod_two :
    IsZero ((stableFunctor (ZMod 2) (Multiplicative (ZMod 2))).obj
      (FDRep.of (Representation.leftRegular (ZMod 2) (Multiplicative (ZMod 2))))) :=
  (isZero_stableFunctor_obj_iff_projective _).mpr projective_leftRegular

/-- **Modular survival in the stable category**: over `k = ZMod 2` for
`G = Multiplicative (ZMod 2)`, the trivial representation `𝟙_` remains nonzero in
`FDRep.StableCategory (ZMod 2) (Multiplicative (ZMod 2))` because it is not projective. -/
theorem not_isZero_stableFunctor_unit_zmod_two :
    ¬ IsZero ((stableFunctor (ZMod 2) (Multiplicative (ZMod 2))).obj
      (𝟙_ (FDRep (ZMod 2) (Multiplicative (ZMod 2))))) := by
  rw [isZero_stableFunctor_obj_iff_projective]
  exact PaperLib.CategoryTheory.not_projective_unit_fdRep_zmod_two

end SemisimpleAndModularSeparation

end FDRep
