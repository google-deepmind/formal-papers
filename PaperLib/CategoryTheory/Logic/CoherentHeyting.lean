module


public import TauCeti.CategoryTheory.Subobject.Pullback
public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Descent
public import PaperLib.CategoryTheory.Closed.LocallyCartesianClosed.Over
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Order.Heyting.Hom
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Coherent Categories, Universal Subobject Quantification, and Heyting Categories

Subobject calculus of regular, coherent, and Heyting categories: the lax and exact existential
Beck–Chevalley theorems on `CategoryTheory.Subobject`, coherent categories and bounded
distributivity of subobject lattices, automatic coherence of regular finitary extensive categories,
universal subobject quantification `Subobject.forall` and its dual Beck–Chevalley law, Heyting
implication `Subobject.imp` with `GeneralizedHeytingAlgebra` and `HeytingAlgebra` instances on
`Subobject X` and pullback preservation of Heyting connectives in regular categories, realization of
universal subobject quantification from local Cartesian closure, thin bounded-lattice
characterizations, and three `[Nontrivial]` poset separation witnesses (`Fin 3`, `DiamondLattice`,
and `CofiniteOrFiniteSet`).

## Main declarations

- `CategoryTheory.CommSq.subobject_exists_pullback_le`,
  `CategoryTheory.IsPullback.subobject_pullback_exists`: lax and exact Beck–Chevalley laws.
- `CategoryTheory.IsCoherentCategory`, `CategoryTheory.isCoherentCategory_iff`,
  `CategoryTheory.IsCoherentCategory.pullback_bot`, `CategoryTheory.Subobject.pullback_sup`,
  `CategoryTheory.Subobject.pullbackBoundedLatticeHom`,
  `CategoryTheory.Subobject.exists_arrow_pullback_eq_inf`,
  `CategoryTheory.Subobject.distribLattice`,
  `CategoryTheory.instIsCoherentCategoryOfFinitaryExtensive`,
  `CategoryTheory.isCoherentCategory_of_finitaryExtensive`,
  `CategoryTheory.Types.isCoherentCategory`: coherent categories, distributivity, and extensivity.
- `CategoryTheory.HasUniversalSubobject`, `CategoryTheory.hasUniversalSubobject_iff`,
  `CategoryTheory.Subobject.forall`, `CategoryTheory.Subobject.pullbackForallAdj`,
  `CategoryTheory.Subobject.le_forall_iff`, `CategoryTheory.IsPullback.subobject_pullback_forall`:
  universal subobject quantification and dual Beck–Chevalley identity.
- `CategoryTheory.IsHeytingCategory`, `CategoryTheory.isHeytingCategory_iff`,
  `CategoryTheory.Subobject.imp`, `CategoryTheory.Subobject.le_imp_iff`,
  `CategoryTheory.Subobject.generalizedHeytingAlgebra`, `CategoryTheory.Subobject.heytingAlgebra`,
  `CategoryTheory.Subobject.pullback_imp`, `CategoryTheory.Subobject.pullback_himp`,
  `CategoryTheory.Subobject.pullback_compl`, `CategoryTheory.Subobject.pullbackHeytingHom`:
  Heyting categories, subobject Heyting algebras, and pullback Heyting homomorphisms.
- `CategoryTheory.ExponentiableMorphism.mono_pushforward_obj_hom`,
  `CategoryTheory.isLeftAdjoint_subobject_pullback_of_isExponentiable`,
  `CategoryTheory.Subobject.forall_obj_mk_eq_pushforward`,
  `CategoryTheory.hasUniversalSubobject_of_isLocallyCartesianClosed`,
  `CategoryTheory.isHeytingCategory_of_finitaryExtensive_of_isLocallyCartesianClosed`: locally
  Cartesian closed realization of universal subobject quantification and Heyting categories.
- `CategoryTheory.SemilatticeInf.instRegular`, `CategoryTheory.PartialOrder.subobjectOrderIsoIic`,
  `CategoryTheory.Lattice.isCoherentCategory_iff_inf_sup_left`,
  `CategoryTheory.DistribLattice.instIsCoherentCategory`,
  `CategoryTheory.DistribLattice.isHeytingCategory_iff_forall_heytingResidual_Iic`,
  `CategoryTheory.DistribLattice.forall_heytingResidual_of_isHeytingCategory`,
  `CategoryTheory.HeytingAlgebra.instIsHeytingCategory`, `CategoryTheory.isHeytingCategory_fin3`,
  `CategoryTheory.exists_subobject_sup_compl_ne_top_fin3`,
  `CategoryTheory.DiamondLattice.instBoundedOrder`,
  `CategoryTheory.not_isCoherentCategory_diamondLattice`, `CategoryTheory.CofiniteOrFiniteSet`,
  `CategoryTheory.isCoherentCategory_cofiniteOrFiniteSet`,
  `CategoryTheory.not_isHeytingCategory_cofiniteOrFiniteSet`: thin lattice characterizations and
  `[Nontrivial]` separation witnesses.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Category Limits
open scoped PaperLib.CategoryTheory

section ExistentialBeckChevalley

variable {C : Type u} [Category.{v} C]

namespace CommSq

/-- **Lax Existential Subobject Beck–Chevalley Inequality**: for any commutative square
`p₁ ≫ f = p₂ ≫ g` in a category with pullbacks and images and any `A : Subobject X`,
`(Subobject.exists p₂).obj ((Subobject.pullback p₁).obj A) ≤
  (Subobject.pullback g).obj ((Subobject.exists f).obj A)`. -/
theorem subobject_exists_pullback_le [HasPullbacks C] [HasImages C] {P X Y' Y : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : CommSq p₁ p₂ f g) (A : Subobject X) :
    (Subobject.exists p₂).obj ((Subobject.pullback p₁).obj A) ≤
      (Subobject.pullback g).obj ((Subobject.exists f).obj A) := by
  rw [(Subobject.existsPullbackAdj p₂).gc.le_iff_le,
    ← Subobject.pullback_comp p₂ g, ← sq.w, Subobject.pullback_comp p₁ f]
  exact (Subobject.pullback p₁).monotone (Subobject.le_pullback_exists f A)

end CommSq

namespace IsPullback

/-- **Existential Subobject Beck–Chevalley Theorem in Regular Categories**: for any pullback square
`h : IsPullback p₁ p₂ f g` in a regular category `C` and any subobject `A : Subobject X`,
`(Subobject.pullback g).obj ((Subobject.exists f).obj A) =
  (Subobject.exists p₂).obj ((Subobject.pullback p₁).obj A)`. -/
theorem subobject_pullback_exists [Regular C] {P X Y' Y : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback p₁ p₂ f g) (A : Subobject X) :
    (Subobject.pullback g).obj ((Subobject.exists f).obj A) =
      (Subobject.exists p₂).obj ((Subobject.pullback p₁).obj A) := by
  refine le_antisymm ?_ (h.toCommSq.subobject_exists_pullback_le A)
  let F := Regular.strongEpiMonoFactorisation (A.arrow ≫ f)
  have hB : (Subobject.exists f).obj A = Subobject.mk F.m := by
    rw [Subobject.exists_eq_imageSubobject, Subobject.mk_eq_imageSubobject_of_mono F.e F.m F.fac]
  rw [hB]
  let Q := (Subobject.pullback g).obj (Subobject.mk F.m)
  let g₁ : (Q : C) ⟶ F.I := Subobject.pullbackπ g (Subobject.mk F.m) ≫
    (Subobject.underlyingIso F.m).hom
  have hg₁ : g₁ ≫ F.m = Q.arrow ≫ g := by
    rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, (Subobject.isPullback g _).w]
  let a' : pullback F.e g₁ ⟶ (A : C) := pullback.fst F.e g₁
  let e' : pullback F.e g₁ ⟶ (Q : C) := pullback.snd F.e g₁
  have he'_reg : IsRegularEpi e' := inferInstance
  have he'_strong : StrongEpi e' := inferInstance
  have hcomm : (a' ≫ A.arrow) ≫ f = (e' ≫ Q.arrow) ≫ g :=
    calc
      (a' ≫ A.arrow) ≫ f = a' ≫ (A.arrow ≫ f) := assoc _ _ _
      _ = a' ≫ (F.e ≫ F.m) := (a' ≫= F.fac).symm
      _ = (a' ≫ F.e) ≫ F.m := (assoc _ _ _).symm
      _ = (e' ≫ g₁) ≫ F.m := by rw [pullback.condition]
      _ = e' ≫ (g₁ ≫ F.m) := assoc _ _ _
      _ = e' ≫ (Q.arrow ≫ g) := by rw [hg₁]
      _ = (e' ≫ Q.arrow) ≫ g := (assoc _ _ _).symm
  let l : pullback F.e g₁ ⟶ P := h.lift (a' ≫ A.arrow) (e' ≫ Q.arrow) hcomm
  have hl₁ : l ≫ p₁ = a' ≫ A.arrow := h.lift_fst _ _ _
  have hl₂ : l ≫ p₂ = e' ≫ Q.arrow := h.lift_snd _ _ _
  have hfac₁ : ((Subobject.pullback p₁).obj A).Factors l :=
    (pullback_factors_iff p₁ A l).mpr ((Subobject.factors_iff A (l ≫ p₁)).mpr ⟨a', hl₁.symm⟩)
  let u₀ : pullback F.e g₁ ⟶ ((Subobject.pullback p₁).obj A : C) :=
    ((Subobject.pullback p₁).obj A).factorThru l hfac₁
  have hu₀ : u₀ ≫ ((Subobject.pullback p₁).obj A).arrow = l :=
    ((Subobject.pullback p₁).obj A).factorThru_arrow l hfac₁
  let S := (Subobject.exists p₂).obj ((Subobject.pullback p₁).obj A)
  have hS_eq : S = imageSubobject (((Subobject.pullback p₁).obj A).arrow ≫ p₂) :=
    Subobject.exists_eq_imageSubobject p₂ ((Subobject.pullback p₁).obj A)
  let u : pullback F.e g₁ ⟶ (S : C) :=
    u₀ ≫ factorThruImageSubobject (((Subobject.pullback p₁).obj A).arrow ≫ p₂) ≫
      (Subobject.isoOfEq _ S hS_eq.symm).hom
  have hu : u ≫ S.arrow = e' ≫ Q.arrow := by
    dsimp [u]
    rw [assoc, assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow,
      imageSubobject_arrow_comp, ← assoc, hu₀, hl₂]
  have hlift : (⟨hu⟩ : CommSq u e' S.arrow Q.arrow).HasLift := (he'_strong.llp S.arrow).sq_hasLift _
  exact Subobject.le_of_comm hlift.exists_lift.some.l hlift.exists_lift.some.fac_right

end IsPullback

end ExistentialBeckChevalley

section CoherentCategory

/-- A regular category `C` with finite coproducts and monic initial morphisms is *coherent* if
for every morphism `f : X ⟶ Y`, the subobject pullback functor `Subobject.pullback f` preserves the
bottom subobject `⊥` and binary joins `⊔`. -/
class IsCoherentCategory (C : Type u) [Category.{v} C] [Regular C] [HasFiniteCoproducts C]
    [InitialMonoClass C] : Prop where
  /-- Subobject pullback along any morphism preserves `⊥`. -/
  pullback_bot : ∀ {X Y : C} (f : X ⟶ Y), (Subobject.pullback f).obj ⊥ = ⊥
  /-- Subobject pullback along any morphism preserves binary joins `⊔`. -/
  pullback_sup : ∀ {X Y : C} (f : X ⟶ Y) (P Q : Subobject Y),
    (Subobject.pullback f).obj (P ⊔ Q) =
      (Subobject.pullback f).obj P ⊔ (Subobject.pullback f).obj Q

attribute [simp, grind =] IsCoherentCategory.pullback_bot

/-- Characterization of `IsCoherentCategory C` by pullback preservation of `⊥` and `⊔`. -/
theorem isCoherentCategory_iff (C : Type u) [Category.{v} C] [Regular C] [HasFiniteCoproducts C]
    [InitialMonoClass C] :
    IsCoherentCategory C ↔
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), (Subobject.pullback f).obj ⊥ = ⊥) ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (P Q : Subobject Y),
          (Subobject.pullback f).obj (P ⊔ Q) =
            (Subobject.pullback f).obj P ⊔ (Subobject.pullback f).obj Q :=
  ⟨fun h ↦ ⟨fun _ _ f ↦ h.pullback_bot f, fun _ _ f P Q ↦ h.pullback_sup f P Q⟩,
    fun ⟨hb, hs⟩ ↦ ⟨fun f ↦ hb f, fun f P Q ↦ hs f P Q⟩⟩

namespace Subobject

section CoherentAPI

variable {C : Type u} [Category.{v} C]

/-- Existential quantification along the canonical monomorphism `P.arrow` of
`(Subobject.pullback P.arrow).obj Q` recovers the binary meet `P ⊓ Q`. -/
theorem exists_arrow_pullback_eq_inf [HasPullbacks C] [HasImages C] {X : C} (P Q : Subobject X) :
    (Subobject.exists P.arrow).obj ((Subobject.pullback P.arrow).obj Q) = P ⊓ Q := by
  rw [Subobject.exists_pullback_eq_inf_of_mono, Subobject.mk_arrow, inf_comm]

section Coherent

variable [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C] [IsCoherentCategory C]

/-- In a coherent category, subobject pullback along any morphism preserves binary joins `⊔`. -/
@[simp, grind =]
theorem pullback_sup {X Y : C} (f : X ⟶ Y) (P Q : Subobject Y) :
    (Subobject.pullback f).obj (P ⊔ Q) =
      (Subobject.pullback f).obj P ⊔ (Subobject.pullback f).obj Q :=
  IsCoherentCategory.pullback_sup f P Q

/-- Bundled `BoundedLatticeHom` induced by `Subobject.pullback f` in a coherent category. -/
noncomputable def pullbackBoundedLatticeHom {X Y : C} (f : X ⟶ Y) :
    BoundedLatticeHom (Subobject Y) (Subobject X) where
  toFun := (Subobject.pullback f).obj
  map_sup' := Subobject.pullback_sup f
  map_inf' := Subobject.inf_pullback f
  map_top' := Subobject.pullback_top f
  map_bot' := IsCoherentCategory.pullback_bot f

/-- Definitional unfolding of `Subobject.pullbackBoundedLatticeHom f`. -/
lemma pullbackBoundedLatticeHom_def {X Y : C} (f : X ⟶ Y) :
    pullbackBoundedLatticeHom f = BoundedLatticeHom.mk
      ⟨⟨(Subobject.pullback f).obj, Subobject.pullback_sup f⟩, Subobject.inf_pullback f⟩
      (Subobject.pullback_top f) (IsCoherentCategory.pullback_bot f) := rfl

/-- Evaluation of `Subobject.pullbackBoundedLatticeHom f` on a subobject `P : Subobject Y`. -/
@[simp, grind =]
lemma pullbackBoundedLatticeHom_apply {X Y : C} (f : X ⟶ Y) (P : Subobject Y) :
    pullbackBoundedLatticeHom f P = (Subobject.pullback f).obj P := rfl

/-- **Distributivity of Subobject Lattices in Coherent Categories**: in any coherent category `C`,
`Subobject X` is a distributive lattice for every object `X : C`. -/
noncomputable instance distribLattice (X : C) : DistribLattice (Subobject X) :=
  DistribLattice.ofInfSupLe fun P Q R ↦ by
    rw [← Subobject.exists_arrow_pullback_eq_inf P (Q ⊔ R), Subobject.pullback_sup,
      (Subobject.existsPullbackAdj P.arrow).gc.l_sup,
      Subobject.exists_arrow_pullback_eq_inf, Subobject.exists_arrow_pullback_eq_inf]

end Coherent

end CoherentAPI

end Subobject

section FinitaryExtensiveCoherence

variable {C : Type u} [Category.{v} C]

private lemma subobject_sup_eq_exists_coprodDesc_top [HasImages C] [HasBinaryCoproducts C]
    {X : C} (P Q : Subobject X) :
    P ⊔ Q = (Subobject.exists (coprod.desc P.arrow Q.arrow)).obj ⊤ := by
  rw [Subobject.sup_eq_imageSubobject, Subobject.top_eq_id,
    Subobject.exists_mk_eq_imageSubobject, id_comp]

private lemma isPullback_coprodMap_of_finitaryPreExtensive [HasPullbacks C] [FinitaryPreExtensive C]
    {X Y A B A' B' : C} {f : X ⟶ Y} {mA : A ⟶ Y} {mB : B ⟶ Y}
    {mA' : A' ⟶ X} {mB' : B' ⟶ X} {qA : A' ⟶ A} {qB : B' ⟶ B}
    (hA : IsPullback qA mA' mA f) (hB : IsPullback qB mB' mB f) :
    IsPullback (coprod.map qA qB) (coprod.desc mA' mB') (coprod.desc mA mB) f := by
  let c : BinaryCofan A B := BinaryCofan.mk coprod.inl coprod.inr
  have hu : IsUniversalColimit c := FinitaryPreExtensive.universal' c (coprodIsCoprod A B)
  let c₁ : BinaryCofan A' B' := BinaryCofan.mk coprod.inl coprod.inr
  have hc₁ : IsColimit c₁ := coprodIsCoprod A' B'
  let lA : A' ⟶ pullback (coprod.desc mA mB) f :=
    pullback.lift (qA ≫ coprod.inl) mA' (by rw [assoc, coprod.inl_desc, hA.w])
  let lB : B' ⟶ pullback (coprod.desc mA mB) f :=
    pullback.lift (qB ≫ coprod.inr) mB' (by rw [assoc, coprod.inr_desc, hB.w])
  let c₂ : BinaryCofan A' B' := BinaryCofan.mk lA lB
  have hα_comm : mapPair qA qB ≫ c.ι =
      c₂.ι ≫ (Functor.const (Discrete WalkingPair)).map (pullback.fst (coprod.desc mA mB) f) := by
    ext ⟨b⟩
    cases b <;> dsimp [c, c₂, lA, lB, mapPair] <;> simp
  have hc₂ : IsColimit c₂ := (hu c₂ (mapPair qA qB) (pullback.fst (coprod.desc mA mB) f)
    hα_comm (.of_discrete _) (fun ⟨b⟩ ↦ by
      cases b
      · dsimp [c, c₂, lA, mapPair]
        refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback (coprod.desc mA mB) f).flip
        simpa [lA] using hA.flip
      · dsimp [c, c₂, lB, mapPair]
        refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
          (IsPullback.of_hasPullback (coprod.desc mA mB) f).flip
        simpa [lB] using hB.flip)).some
  let e : A' ⨿ B' ≅ pullback (coprod.desc mA mB) f := hc₁.coconePointUniqueUpToIso hc₂
  have he_hom : e.hom = pullback.lift (coprod.map qA qB) (coprod.desc mA' mB') (by
      refine coprod.hom_ext ?_ ?_ <;> simp [hA.w, hB.w]) := by
    refine coprod.hom_ext ?_ ?_
    · have h1 := hc₁.comp_coconePointUniqueUpToIso_hom hc₂ ⟨WalkingPair.left⟩
      dsimp [e, c₁, c₂, lA] at h1 ⊢
      rw [h1]
      apply pullback.hom_ext <;> simp
    · have h2 := hc₁.comp_coconePointUniqueUpToIso_hom hc₂ ⟨WalkingPair.right⟩
      dsimp [e, c₁, c₂, lB] at h2 ⊢
      rw [h2]
      apply pullback.hom_ext <;> simp
  exact (IsPullback.of_hasPullback (coprod.desc mA mB) f).of_iso e.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.symm_hom, Iso.eq_inv_comp, he_hom]; simp)
    (by rw [Iso.symm_hom, Iso.eq_inv_comp, he_hom]; simp)
    (by simp) (by simp)

/-- **Coherence of Regular Finitary Extensive Categories**: every regular, finitary extensive
category is coherent. -/
instance instIsCoherentCategoryOfFinitaryExtensive [Regular C] [FinitaryExtensive C] :
    IsCoherentCategory C where
  pullback_bot {X Y} f := by
    rw [Subobject.bot_eq_initial_to,
      Subobject.pullback_obj_mk (IsPullback.of_hasPullback (initial.to Y) f)]
    have hI : IsInitial (pullback (initial.to Y) f) :=
      IsInitial.ofStrict (pullback.fst (initial.to Y) f) initialIsInitial
    exact le_antisymm (Subobject.mk_le_mk_of_comm (hI.to (⊥_ C)) (hI.hom_ext _ _)) bot_le
  pullback_sup {X Y} f P Q := by
    let P' := (Subobject.pullback f).obj P
    let Q' := (Subobject.pullback f).obj Q
    have hsq : IsPullback (coprod.map (Subobject.pullbackπ f P) (Subobject.pullbackπ f Q))
        (coprod.desc P'.arrow Q'.arrow) (coprod.desc P.arrow Q.arrow) f :=
      isPullback_coprodMap_of_finitaryPreExtensive
        (Subobject.isPullback f P) (Subobject.isPullback f Q)
    rw [subobject_sup_eq_exists_coprodDesc_top P Q,
      subobject_sup_eq_exists_coprodDesc_top P' Q',
      hsq.subobject_pullback_exists ⊤, Subobject.pullback_top]

/-- Named theorem form of coherence for regular finitary extensive categories. -/
theorem isCoherentCategory_of_finitaryExtensive (C : Type u) [Category.{v} C] [Regular C]
    [FinitaryExtensive C] : IsCoherentCategory C := inferInstance

namespace Types

/-- The category `Type u` of types is a coherent category. -/
theorem isCoherentCategory : IsCoherentCategory (Type u) := inferInstance

end Types

end FinitaryExtensiveCoherence

end CoherentCategory

section UniversalSubobjectAndHeyting

/-- A category `C` with pullbacks *has universal subobject quantification* if for every morphism
`f : X ⟶ Y`, the subobject pullback functor `Subobject.pullback f : Subobject Y ⥤ Subobject X`
admits a right adjoint. -/
class HasUniversalSubobject (C : Type u) [Category.{v} C] [HasPullbacks C] : Prop where
  /-- Every `Subobject.pullback f` is a left adjoint. -/
  isLeftAdjoint_pullback : ∀ {X Y : C} (f : X ⟶ Y), (Subobject.pullback f).IsLeftAdjoint

attribute [instance] HasUniversalSubobject.isLeftAdjoint_pullback

/-- Characterization of `HasUniversalSubobject C` by existence of right adjoints to all
`Subobject.pullback f`. -/
@[simp, grind =]
theorem hasUniversalSubobject_iff (C : Type u) [Category.{v} C] [HasPullbacks C] :
    HasUniversalSubobject C ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (Subobject.pullback f).IsLeftAdjoint :=
  ⟨fun h _ _ f ↦ h.isLeftAdjoint_pullback f, fun h ↦ ⟨fun f ↦ h f⟩⟩

/-- A coherent category `C` is a *Heyting category* if it has universal subobject quantification. -/
class IsHeytingCategory (C : Type u) [Category.{v} C] [Regular C] [HasFiniteCoproducts C]
    [InitialMonoClass C] : Prop extends IsCoherentCategory C, HasUniversalSubobject C

/-- Characterization of `IsHeytingCategory C` as the conjunction of `IsCoherentCategory C` and
`HasUniversalSubobject C`. -/
theorem isHeytingCategory_iff (C : Type u) [Category.{v} C] [Regular C] [HasFiniteCoproducts C]
    [InitialMonoClass C] :
    IsHeytingCategory C ↔ IsCoherentCategory C ∧ HasUniversalSubobject C :=
  ⟨fun h ↦ ⟨h.toIsCoherentCategory, h.toHasUniversalSubobject⟩, fun ⟨_, _⟩ ↦ { }⟩

namespace Subobject

section UniversalQuantification

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- The universal subobject quantification functor `∀_f : Subobject X ⥤ Subobject Y`, defined as
the right adjoint of `Subobject.pullback f` whenever `(Subobject.pullback f).IsLeftAdjoint`. -/
noncomputable def «forall» {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint] :
    Subobject X ⥤ Subobject Y :=
  (Subobject.pullback f).rightAdjoint

/-- Definitional unfolding of `Subobject.forall f` as `(Subobject.pullback f).rightAdjoint`. -/
lemma forall_def {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint] :
    Subobject.forall f = (Subobject.pullback f).rightAdjoint := rfl

/-- The fundamental adjunction `Subobject.pullback f ⊣ Subobject.forall f`. -/
noncomputable def pullbackForallAdj {X Y : C} (f : X ⟶ Y)
    [(Subobject.pullback f).IsLeftAdjoint] :
    Subobject.pullback f ⊣ Subobject.forall f :=
  Adjunction.ofIsLeftAdjoint (Subobject.pullback f)

/-- Definitional unfolding of `Subobject.pullbackForallAdj f`. -/
lemma pullbackForallAdj_def {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint] :
    pullbackForallAdj f = Adjunction.ofIsLeftAdjoint (Subobject.pullback f) := rfl

/-- Galois connection law `P ≤ (∀_f).obj Q ↔ f^* P ≤ Q` for universal subobject quantification. -/
@[simp, grind =]
theorem le_forall_iff {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint]
    (P : Subobject Y) (Q : Subobject X) :
    P ≤ (Subobject.forall f).obj Q ↔ (Subobject.pullback f).obj P ≤ Q :=
  ((pullbackForallAdj f).gc P Q).symm

/-- Counit inequality `f^* (∀_f Q) ≤ Q` of universal subobject quantification. -/
theorem pullback_forall_le {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint]
    (Q : Subobject X) :
    (Subobject.pullback f).obj ((Subobject.forall f).obj Q) ≤ Q :=
  (pullbackForallAdj f).gc.l_u_le Q

/-- Unit inequality `P ≤ ∀_f (f^* P)` of universal subobject quantification. -/
theorem le_forall_pullback {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint]
    (P : Subobject Y) :
    P ≤ (Subobject.forall f).obj ((Subobject.pullback f).obj P) :=
  (pullbackForallAdj f).gc.le_u_l P

/-- Monotonicity of `(Subobject.forall f).obj`. -/
theorem monotone_forall {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint] :
    Monotone (Subobject.forall f).obj :=
  (pullbackForallAdj f).gc.monotone_u

/-- Universal quantification preserves the top subobject `⊤`. -/
@[simp, grind =]
theorem forall_top {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint] :
    (Subobject.forall f).obj ⊤ = ⊤ :=
  top_unique ((le_forall_iff f ⊤ ⊤).mpr le_top)

/-- Universal quantification preserves binary meets `⊓`. -/
@[simp, grind =]
theorem forall_inf {X Y : C} (f : X ⟶ Y) [(Subobject.pullback f).IsLeftAdjoint]
    (Q₁ Q₂ : Subobject X) :
    (Subobject.forall f).obj (Q₁ ⊓ Q₂) =
      (Subobject.forall f).obj Q₁ ⊓ (Subobject.forall f).obj Q₂ :=
  (pullbackForallAdj f).gc.u_inf

/-- Universal quantification along the identity morphism is the identity on subobjects. -/
@[simp, grind =]
theorem forall_id {X : C} [(Subobject.pullback (𝟙 X)).IsLeftAdjoint] (Q : Subobject X) :
    (Subobject.forall (𝟙 X)).obj Q = Q := by
  refine le_antisymm ?_ ?_
  · have h := pullback_forall_le (𝟙 X) Q
    rwa [Subobject.pullback_id] at h
  · rw [le_forall_iff, Subobject.pullback_id]

/-- Covariant functoriality of universal subobject quantification under composition:
`∀_{f ≫ g} Q = ∀_g (∀_f Q)`. -/
theorem forall_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    [(Subobject.pullback f).IsLeftAdjoint] [(Subobject.pullback g).IsLeftAdjoint]
    [(Subobject.pullback (f ≫ g)).IsLeftAdjoint] (Q : Subobject X) :
    (Subobject.forall (f ≫ g)).obj Q = (Subobject.forall g).obj ((Subobject.forall f).obj Q) := by
  refine eq_of_forall_le_iff fun R ↦ ?_
  rw [le_forall_iff, Subobject.pullback_comp, ← le_forall_iff, ← le_forall_iff]

end UniversalQuantification

end Subobject

namespace IsPullback

/-- **Dual Universal Subobject Beck–Chevalley Theorem in Regular Categories**: for any pullback
square `h : IsPullback p₁ p₂ f g` in a regular category `C` such that `f` and `p₂` admit universal
subobject quantification, and any `A : Subobject X`,
`(Subobject.pullback g).obj ((Subobject.forall f).obj A) =
  (Subobject.forall p₂).obj ((Subobject.pullback p₁).obj A)`. -/
theorem subobject_pullback_forall {C : Type u} [Category.{v} C] [Regular C]
    {P X Y' Y : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : IsPullback p₁ p₂ f g) [(Subobject.pullback f).IsLeftAdjoint]
    [(Subobject.pullback p₂).IsLeftAdjoint] (A : Subobject X) :
    (Subobject.pullback g).obj ((Subobject.forall f).obj A) =
      (Subobject.forall p₂).obj ((Subobject.pullback p₁).obj A) := by
  refine eq_of_forall_le_iff fun B ↦ ?_
  rw [← (Subobject.existsPullbackAdj g).gc.le_iff_le, Subobject.le_forall_iff,
    h.flip.subobject_pullback_exists B, (Subobject.existsPullbackAdj p₁).gc.le_iff_le,
    ← Subobject.le_forall_iff]

end IsPullback

namespace Subobject

section HeytingStructure

variable {C : Type u} [Category.{v} C]

/-- Intrinsic Heyting implication `(P ⇒ Q) = ∀_{P.arrow} (P.arrow^* Q)` on `Subobject X` in any
category with pullbacks and universal subobject quantification. -/
noncomputable def imp [HasPullbacks C] [HasUniversalSubobject C] {X : C}
    (P Q : Subobject X) : Subobject X :=
  (Subobject.forall P.arrow).obj ((Subobject.pullback P.arrow).obj Q)

/-- Definitional unfolding of `Subobject.imp P Q`. -/
lemma imp_def [HasPullbacks C] [HasUniversalSubobject C] {X : C} (P Q : Subobject X) :
    Subobject.imp P Q = (Subobject.forall P.arrow).obj ((Subobject.pullback P.arrow).obj Q) := rfl

/-- Heyting residuation law `R ≤ Subobject.imp P Q ↔ R ⊓ P ≤ Q` on `Subobject X`. -/
theorem le_imp_iff [HasPullbacks C] [HasUniversalSubobject C] {X : C} (R P Q : Subobject X) :
    R ≤ Subobject.imp P Q ↔ R ⊓ P ≤ Q := by
  rw [Subobject.imp, Subobject.le_forall_iff, inf_comm, Subobject.inf_eq_map_pullback P R]
  exact ((Subobject.mapPullbackAdj P.arrow).gc ((Subobject.pullback P.arrow).obj R) Q).symm

/-- `GeneralizedHeytingAlgebra` structure on `Subobject X` in any category with pullbacks, images,
binary coproducts, and universal subobject quantification. -/
noncomputable instance generalizedHeytingAlgebra
    [HasPullbacks C] [HasImages C] [HasBinaryCoproducts C] [HasUniversalSubobject C] (X : C) :
    GeneralizedHeytingAlgebra (Subobject X) where
  himp := Subobject.imp
  le_himp_iff R P Q := Subobject.le_imp_iff R P Q

/-- `HeytingAlgebra` structure on `Subobject X` in any Heyting category `C`. -/
noncomputable instance heytingAlgebra [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C]
    [IsHeytingCategory C] (X : C) : HeytingAlgebra (Subobject X) where
  compl P := Subobject.imp P ⊥
  himp_bot _ := rfl

/-- In a regular category with universal subobject quantification, subobject pullback along any
morphism `f : W ⟶ X` preserves `Subobject.imp`. -/
@[simp, grind =]
theorem pullback_imp [Regular C] [HasUniversalSubobject C] {W X : C} (f : W ⟶ X)
    (P Q : Subobject X) :
    (Subobject.pullback f).obj (Subobject.imp P Q) =
      Subobject.imp ((Subobject.pullback f).obj P) ((Subobject.pullback f).obj Q) := by
  let P' := (Subobject.pullback f).obj P
  have hsq : IsPullback (Subobject.pullbackπ f P) P'.arrow P.arrow f := Subobject.isPullback f P
  rw [Subobject.imp, hsq.subobject_pullback_forall, ← Subobject.pullback_comp, hsq.w,
    Subobject.pullback_comp, Subobject.imp]

/-- In a regular category with binary coproducts and universal subobject quantification, subobject
pullback preserves Heyting implication `⇨`. -/
@[simp, grind =]
theorem pullback_himp [Regular C] [HasBinaryCoproducts C] [HasUniversalSubobject C]
    {W X : C} (f : W ⟶ X) (P Q : Subobject X) :
    (Subobject.pullback f).obj (P ⇨ Q) =
      (Subobject.pullback f).obj P ⇨ (Subobject.pullback f).obj Q :=
  pullback_imp f P Q

/-- In a Heyting category, subobject pullback preserves Heyting negation `ᶜ`. -/
@[simp, grind =]
theorem pullback_compl [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C]
    [IsHeytingCategory C] {W X : C} (f : W ⟶ X) (P : Subobject X) :
    (Subobject.pullback f).obj Pᶜ = ((Subobject.pullback f).obj P)ᶜ := by
  rw [← himp_bot, pullback_himp, IsCoherentCategory.pullback_bot, himp_bot]

/-- Bundled `HeytingHom` induced by `Subobject.pullback f` in a Heyting category. -/
noncomputable def pullbackHeytingHom [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C]
    [IsHeytingCategory C] {W X : C} (f : W ⟶ X) :
    HeytingHom (Subobject X) (Subobject W) where
  toFun := (Subobject.pullback f).obj
  map_sup' := Subobject.pullback_sup f
  map_inf' := Subobject.inf_pullback f
  map_bot' := IsCoherentCategory.pullback_bot f
  map_himp' := Subobject.pullback_himp f

/-- Definitional unfolding of `Subobject.pullbackHeytingHom f`. -/
lemma pullbackHeytingHom_def [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C]
    [IsHeytingCategory C] {W X : C} (f : W ⟶ X) :
    pullbackHeytingHom f = HeytingHom.mk
      ⟨⟨(Subobject.pullback f).obj, Subobject.pullback_sup f⟩, Subobject.inf_pullback f⟩
      (IsCoherentCategory.pullback_bot f) (Subobject.pullback_himp f) := rfl

/-- Evaluation of `Subobject.pullbackHeytingHom f` on a subobject `P : Subobject X`. -/
@[simp, grind =]
lemma pullbackHeytingHom_apply [Regular C] [HasFiniteCoproducts C] [InitialMonoClass C]
    [IsHeytingCategory C] {W X : C} (f : W ⟶ X) (P : Subobject X) :
    pullbackHeytingHom f P = (Subobject.pullback f).obj P := rfl

end HeytingStructure

end Subobject

end UniversalSubobjectAndHeyting

section LocallyCartesianClosedRealization

variable {C : Type u} [Category.{v} C]

private lemma mono_hom_of_overPullback_adj [HasPullbacks C] {X Y : C} (f : X ⟶ Y)
    {R : Over X ⥤ Over Y} (adj : Over.pullback f ⊣ R) {U : C} (m : U ⟶ X) [Mono m] :
    Mono (R.obj (Over.mk m)).hom where
  right_cancellation {Z} g₁ g₂ h := by
    let W : Over Y := Over.mk (g₁ ≫ (R.obj (Over.mk m)).hom)
    have hφ : (Over.homMk g₁ rfl : W ⟶ _) = Over.homMk g₂ h.symm := by
      apply (adj.homEquiv W (Over.mk m)).symm.injective; apply Over.OverMorphism.ext
      exact (cancel_mono m).mp <| (Over.w ((adj.homEquiv W (Over.mk m)).symm _)).trans
        (Over.w ((adj.homEquiv W (Over.mk m)).symm _)).symm
    exact congrArg CommaMorphism.left hφ

section ChosenPullbacks

variable [ChosenPullbacks C]

/-- In a category with chosen pullbacks, any exponentiable morphism `f : X ⟶ Y` induces a right
adjoint to `Subobject.pullback f : Subobject Y ⥤ Subobject X`. -/
theorem isLeftAdjoint_subobject_pullback_of_isExponentiable {X Y : C} (f : X ⟶ Y)
    (hf : IsExponentiable f) : (Subobject.pullback f).IsLeftAdjoint := by
  have : (ChosenPullbacksAlong.pullback f).IsLeftAdjoint := hf
  let adj₁ := (Adjunction.ofIsLeftAdjoint (ChosenPullbacksAlong.pullback f)).ofNatIsoLeft
    (ChosenPullbacksAlong.pullbackIsoOverPullback f)
  let R_mono := MonoOver.lift _ (fun P ↦ mono_hom_of_overPullback_adj f adj₁ P.arrow)
  exact ⟨Subobject.lower R_mono, ⟨Subobject.lowerAdjunction <|
    adj₁.restrictFullyFaithful (MonoOver.fullyFaithfulForget Y) (MonoOver.fullyFaithfulForget X)
      (Iso.refl _) (Iso.refl _)⟩⟩

namespace ExponentiableMorphism

/-- Dependent pushforward along an exponentiable morphism `f : X ⟶ Y` preserves monomorphisms in
slice categories (`Mono ((ExponentiableMorphism.pushforward f).obj (Over.mk m)).hom`). -/
instance mono_pushforward_obj_hom {X Y U : C} (f : X ⟶ Y)
    [ExponentiableMorphism f] (m : U ⟶ X) [Mono m] :
    Mono ((ExponentiableMorphism.pushforward f).obj (Over.mk m)).hom :=
  mono_hom_of_overPullback_adj f ((ExponentiableMorphism.pullbackPushforwardAdj f).ofNatIsoLeft
    (ChosenPullbacksAlong.pullbackIsoOverPullback f)) m

/-- `Subobject.pullback f` is a left adjoint for any exponentiable morphism `f : X ⟶ Y`. -/
instance instIsLeftAdjointSubobjectPullback {X Y : C} (f : X ⟶ Y)
    [ExponentiableMorphism f] : (Subobject.pullback f).IsLeftAdjoint :=
  isLeftAdjoint_subobject_pullback_of_isExponentiable f (ExponentiableMorphism.isExponentiable f)

end ExponentiableMorphism

/-- Dependent pushforward `ExponentiableMorphism.pushforward f : Over X ⥤ Over Y` descends on
`Subobject` to universal subobject quantification `Subobject.forall f`. -/
theorem Subobject.forall_obj_mk_eq_pushforward {X Y U : C} (f : X ⟶ Y)
    [ExponentiableMorphism f] (m : U ⟶ X) [Mono m] :
    (Subobject.forall f).obj (Subobject.mk m) =
      Subobject.mk ((ExponentiableMorphism.pushforward f).obj (Over.mk m)).hom := by
  let adj₁ := (ExponentiableMorphism.pullbackPushforwardAdj f).ofNatIsoLeft
    (ChosenPullbacksAlong.pullbackIsoOverPullback f)
  let R_mono := MonoOver.lift (ExponentiableMorphism.pushforward f)
    (fun P ↦ ExponentiableMorphism.mono_pushforward_obj_hom f P.arrow)
  let adj_sub : Subobject.pullback f ⊣ Subobject.lower R_mono :=
    Subobject.lowerAdjunction (adj₁.restrictFullyFaithful
      (MonoOver.fullyFaithfulForget Y) (MonoOver.fullyFaithfulForget X) (Iso.refl _) (Iso.refl _))
  refine eq_of_forall_le_iff fun P ↦ ?_
  rw [Subobject.le_forall_iff, adj_sub.gc P (Subobject.mk m)]; rfl

/-- **Locally Cartesian Closed Realization of Universal Subobject Quantification**: every category
with chosen pullbacks satisfying `IsLocallyCartesianClosed C` has universal subobject
quantification. -/
theorem hasUniversalSubobject_of_isLocallyCartesianClosed
    (h : PaperLib.CategoryTheory.IsLocallyCartesianClosed C) :
    HasUniversalSubobject C :=
  ⟨fun f ↦ isLeftAdjoint_subobject_pullback_of_isExponentiable f
    (PaperLib.CategoryTheory.isLocallyCartesianClosed_iff.mp h f)⟩

/-- Every regular, finitary extensive category with chosen pullbacks that is locally Cartesian
closed is a Heyting category. -/
theorem isHeytingCategory_of_finitaryExtensive_of_isLocallyCartesianClosed [Regular C]
    [FinitaryExtensive C] (h : PaperLib.CategoryTheory.IsLocallyCartesianClosed C) :
    IsHeytingCategory C :=
  have := hasUniversalSubobject_of_isLocallyCartesianClosed h
  { }

end ChosenPullbacks

end LocallyCartesianClosedRealization

section PosetAndSeparationWitnesses

namespace SemilatticeInf

/-- Every bounded-above meet-semilattice `L`, viewed as a thin category, is a regular category. -/
instance instRegular {L : Type u} [SemilatticeInf L] [OrderTop L] : Regular L where
  hasCoequalizer_of_isKernelPair {x _ _ _ g₁ g₂} _ := by
    obtain rfl : g₁ = g₂ := Subsingleton.elim _ _
    exact ⟨⟨⟨Cofork.ofπ (𝟙 x) rfl, Cofork.IsColimit.mk _ (fun s ↦ Cofork.π s) (fun _ ↦ id_comp _)
      (fun _ m hm ↦ (id_comp m).symm.trans hm)⟩⟩⟩
  regularEpiIsStableUnderBaseChange :=
    { of_isPullback := fun {P A B X f g _ p₂} hsq hg ↦ by
        obtain ⟨r⟩ := hg.regularEpi
        obtain rfl : A = X := le_antisymm (leOfHom g) (leOfHom <|
          Cofork.IsColimit.desc r.isColimit (𝟙 A) (by rw [Subsingleton.elim r.left r.right]))
        obtain rfl : B = P := le_antisymm (leOfHom p₂)
          (leOfHom (hsq.lift f (𝟙 P) (Subsingleton.elim _ _)))
        obtain rfl : p₂ = 𝟙 B := Subsingleton.elim _ _
        change IsRegularEpi (𝟙 B); infer_instance }

end SemilatticeInf

namespace PartialOrder

/-- Order isomorphism between `Subobject x` in a partial order `L` (viewed as a thin category) and
the principal ideal `Set.Iic x = {z : L | z ≤ x}`. -/
noncomputable def subobjectOrderIsoIic {L : Type u} [PartialOrder L] (x : L) :
    Subobject x ≃o Set.Iic x where
  toFun P := ⟨(P : L), leOfHom P.arrow⟩
  invFun z := Subobject.mk (homOfLE z.property)
  left_inv P := Subobject.mk_eq_of_comm (homOfLE (leOfHom P.arrow)) (Iso.refl _)
    (Subsingleton.elim _ _)
  right_inv z := Subtype.ext (le_antisymm
    (leOfHom (Subobject.underlyingIso (homOfLE z.property)).hom)
    (leOfHom (Subobject.underlyingIso (homOfLE z.property)).inv))
  map_rel_iff' {P Q} :=
    ⟨fun h ↦ Subobject.le_of_comm (homOfLE (Subtype.mk_le_mk.mp h)) (Subsingleton.elim _ _),
      fun h ↦ Subtype.mk_le_mk.mpr (leOfHom (Subobject.ofLE P Q h))⟩

/-- Underlying element of `PartialOrder.subobjectOrderIsoIic x P` in `L`. -/
@[simp, grind =]
lemma subobjectOrderIsoIic_apply_coe {L : Type u} [PartialOrder L] (x : L) (P : Subobject x) :
    ((subobjectOrderIsoIic x P : Set.Iic x) : L) = (P : L) := rfl

/-- Evaluation of the inverse of `PartialOrder.subobjectOrderIsoIic x` on `z : Set.Iic x`. -/
@[simp, grind =]
lemma subobjectOrderIsoIic_symm_apply {L : Type u} [PartialOrder L] (x : L) (z : Set.Iic x) :
    (subobjectOrderIsoIic x).symm z = Subobject.mk (homOfLE z.property) := rfl

end PartialOrder

private noncomputable def subobjectOrderIsoTop {L : Type u} [PartialOrder L] [OrderTop L] :
    Subobject (⊤ : L) ≃o L :=
  (PartialOrder.subobjectOrderIsoIic (⊤ : L)).trans
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, le_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

namespace SemilatticeInf

/-- In a bounded-above meet-semilattice `L`, subobject pullback along `f : u ⟶ v` acts on
principal-ideal representatives by `z ↦ z ⊓ u`. -/
lemma subobject_pullback_coe {L : Type u} [SemilatticeInf L] [OrderTop L]
    {u v : L} (f : u ⟶ v) (P : Subobject v) :
    (PartialOrder.subobjectOrderIsoIic u ((Subobject.pullback f).obj P) : L) = (P : L) ⊓ u := by
  have hsq : IsPullback (homOfLE (inf_le_left : (P : L) ⊓ u ≤ (P : L)))
      (homOfLE (inf_le_right : (P : L) ⊓ u ≤ u)) P.arrow f :=
    { w := Subsingleton.elim _ _
      isLimit' := ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ homOfLE (le_inf (leOfHom s.fst) (leOfHom s.snd)))
        (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
        (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩ }
  have hp : (Subobject.pullback f).obj P =
      (PartialOrder.subobjectOrderIsoIic u).symm ⟨(P : L) ⊓ u, inf_le_right⟩ := by
    have h1 := Subobject.pullback_obj_mk hsq
    rw [Subobject.mk_arrow] at h1
    exact h1
  rw [hp, OrderIso.apply_symm_apply]

end SemilatticeInf

namespace Lattice

/-- **Lattice Characterization of Coherent Thin Categories**: a bounded lattice `L`, viewed as a
thin category, is a coherent category if and only if `L` satisfies the distributive law
`∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem isCoherentCategory_iff_inf_sup_left {L : Type u} [Lattice L] [BoundedOrder L] :
    IsCoherentCategory L ↔ ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  constructor
  · intro _ a b c
    let e := subobjectOrderIsoTop (L := L)
    simpa [map_inf, map_sup] using congrArg e (inf_sup_left (e.symm a) (e.symm b) (e.symm c))
  · intro hdist
    refine ⟨fun {u v} f ↦ ?_, fun {u v} f P Q ↦ ?_⟩
    · apply (PartialOrder.subobjectOrderIsoIic u).injective
      ext1
      rw [SemilatticeInf.subobject_pullback_coe, map_bot]
      have hbv : (PartialOrder.subobjectOrderIsoIic v ⊥ : L) = ⊥ :=
        congrArg Subtype.val (map_bot (PartialOrder.subobjectOrderIsoIic v))
      change (PartialOrder.subobjectOrderIsoIic v ⊥ : L) ⊓ u = ⊥
      rw [hbv, bot_inf_eq]
    · apply (PartialOrder.subobjectOrderIsoIic u).injective
      ext1
      rw [SemilatticeInf.subobject_pullback_coe, map_sup]
      change (PartialOrder.subobjectOrderIsoIic v (P ⊔ Q) : L) ⊓ u =
        (PartialOrder.subobjectOrderIsoIic u ((Subobject.pullback f).obj P) : L) ⊔
        (PartialOrder.subobjectOrderIsoIic u ((Subobject.pullback f).obj Q) : L)
      rw [map_sup, SemilatticeInf.subobject_pullback_coe, SemilatticeInf.subobject_pullback_coe]
      change ((P : L) ⊔ (Q : L)) ⊓ u = (P : L) ⊓ u ⊔ (Q : L) ⊓ u
      rw [inf_comm, hdist, inf_comm u, inf_comm u]

end Lattice

namespace DistribLattice

/-- Every bounded distributive lattice `L`, viewed as a thin category, is a coherent category. -/
instance instIsCoherentCategory {L : Type u} [DistribLattice L] [BoundedOrder L] :
    IsCoherentCategory L := Lattice.isCoherentCategory_iff_inf_sup_left.mpr inf_sup_left

/-- **Lattice Characterization of Heyting Thin Categories**: a bounded distributive lattice `L`,
viewed as a thin category, is a Heyting category if and only if every principal ideal `Set.Iic x`
admits binary Heyting residuals (`r ≤ imp p q ↔ r ⊓ p ≤ q`). -/
theorem isHeytingCategory_iff_forall_heytingResidual_Iic
    {L : Type u} [DistribLattice L] [BoundedOrder L] :
    IsHeytingCategory L ↔
      ∀ x : L, ∃ imp : Set.Iic x → Set.Iic x → Set.Iic x,
        ∀ r p q : Set.Iic x, r ≤ imp p q ↔ r ⊓ p ≤ q := by
  constructor
  · intro _ x
    let e := PartialOrder.subobjectOrderIsoIic x
    refine ⟨fun p q ↦ e (e.symm p ⇨ e.symm q), fun r p q ↦ ?_⟩
    rw [← e.symm_apply_le, le_himp_iff, ← map_inf e.symm, e.symm.map_rel_iff]
  · intro h
    refine { isLeftAdjoint_pullback := fun {u v} f ↦ ?_ }
    obtain ⟨imp, himp⟩ := h v
    let eu := PartialOrder.subobjectOrderIsoIic u
    let ev := PartialOrder.subobjectOrderIsoIic v
    let u_v : Set.Iic v := ⟨u, Set.mem_Iic.mpr (leOfHom f)⟩
    let R : Subobject u ⥤ Subobject v :=
      { obj := fun Q ↦ ev.symm (imp u_v
          ⟨(Q : L), Set.mem_Iic.mpr ((leOfHom Q.arrow).trans (leOfHom f))⟩)
        map := fun {Q₁ Q₂} hQ ↦ homOfLE (by
          rw [← ev.map_rel_iff, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, himp]
          have h1 : imp u_v ⟨(Q₁ : L), Set.mem_Iic.mpr ((leOfHom Q₁.arrow).trans (leOfHom f))⟩ ⊓
              u_v ≤ ⟨(Q₁ : L), Set.mem_Iic.mpr ((leOfHom Q₁.arrow).trans (leOfHom f))⟩ :=
            (himp _ _ _).mp le_rfl
          exact h1.trans (Subtype.mk_le_mk.mpr (leOfHom (Subobject.ofLE Q₁ Q₂ (leOfHom hQ))))) }
    refine ⟨R, ⟨Adjunction.mkOfHomEquiv
      { homEquiv := fun P Q ↦
          { toFun := fun hPQ ↦ homOfLE (by
              dsimp [R]
              rw [← ev.map_rel_iff, OrderIso.apply_symm_apply, himp]
              apply Subtype.mk_le_mk.mpr
              change (P : L) ⊓ u ≤ (Q : L)
              rw [← SemilatticeInf.subobject_pullback_coe f P]
              exact leOfHom (Subobject.ofLE _ Q (leOfHom hPQ)))
            invFun := fun hPR ↦ homOfLE (by
              dsimp [R] at hPR
              have hle : ev P ≤ imp u_v
                  ⟨(Q : L), Set.mem_Iic.mpr ((leOfHom Q.arrow).trans (leOfHom f))⟩ := by
                simpa using ev.map_rel_iff.mpr (leOfHom hPR)
              have h2 : (P : L) ⊓ u ≤ (Q : L) := Subtype.mk_le_mk.mp ((himp _ _ _).mp hle)
              rw [← eu.map_rel_iff]
              apply Subtype.mk_le_mk.mpr
              change (eu ((Subobject.pullback f).obj P) : L) ≤ (Q : L)
              rwa [SemilatticeInf.subobject_pullback_coe f P])
            left_inv := fun _ ↦ Subsingleton.elim _ _
            right_inv := fun _ ↦ Subsingleton.elim _ _ } }⟩⟩

/-- If a bounded distributive lattice `L` is a Heyting category as a thin category, then `L` itself
admits binary Heyting residuals (`∀ p q : L, ∃ h : L, ∀ r : L, r ⊓ p ≤ q ↔ r ≤ h`), making `L` a
Heyting algebra via `HeytingAlgebra.ofHImp`. -/
theorem forall_heytingResidual_of_isHeytingCategory
    {L : Type u} [DistribLattice L] [BoundedOrder L] [IsHeytingCategory L] (p q : L) :
    ∃ h : L, ∀ r : L, r ⊓ p ≤ q ↔ r ≤ h := by
  let e := subobjectOrderIsoTop (L := L)
  refine ⟨e (e.symm p ⇨ e.symm q), fun r ↦ ?_⟩
  rw [← e.symm_apply_le, le_himp_iff, ← map_inf e.symm, e.symm.map_rel_iff]

end DistribLattice

namespace HeytingAlgebra

/-- Every Heyting algebra `H`, viewed as a thin category, is a Heyting category. -/
instance instIsHeytingCategory {H : Type u} [HeytingAlgebra H] :
    IsHeytingCategory H :=
  DistribLattice.isHeytingCategory_iff_forall_heytingResidual_Iic.mpr fun x ↦
    ⟨fun p q ↦ ⟨(p.val ⇨ q.val) ⊓ x, Set.mem_Iic.mpr inf_le_right⟩, fun r p q ↦ by
      change (r : H) ≤ ((p : H) ⇨ (q : H)) ⊓ x ↔ (r : H) ⊓ (p : H) ≤ (q : H)
      rw [le_inf_iff, le_himp_iff]
      exact and_iff_left (Set.mem_Iic.mp r.property)⟩

end HeytingAlgebra

/-- **Separation Witness (a)**: the nontrivial three-element chain `Fin 3` is a Heyting category. -/
theorem isHeytingCategory_fin3 : IsHeytingCategory (Fin 3) := inferInstance

/-- **Separation Witness (a, non-Booleanness)**: in the Heyting category `Fin 3`
(`[Nontrivial (Fin 3)]`), the subobject Heyting algebra `Subobject (2 : Fin 3)` fails the law of
excluded middle: `∃ P : Subobject (2 : Fin 3), P ⊔ Pᶜ ≠ ⊤`. -/
theorem exists_subobject_sup_compl_ne_top_fin3 :
    ∃ P : Subobject (2 : Fin 3), P ⊔ Pᶜ ≠ ⊤ := by
  let e := subobjectOrderIsoTop (L := Fin 3)
  refine ⟨e.symm 1, fun h ↦ ?_⟩
  have hcompl : (e.symm 1)ᶜ ≤ e.symm 1 := by
    rcases le_total (e (e.symm 1)ᶜ) 1 with hle | hle
    · exact e.le_symm_apply.mpr hle
    · have hbot : e.symm 1 ≤ ⊥ := (inf_eq_left.mpr (e.symm_apply_le.mpr hle)).symm.trans_le
        (inf_compl_eq_bot (a := e.symm 1)).le
      exact absurd (e.map_rel_iff.mpr hbot) (by rw [e.apply_symm_apply, map_bot]; decide)
  rw [sup_eq_left.mpr hcompl] at h
  exact absurd (congrArg e h) (by rw [e.apply_symm_apply, map_top]; decide)

namespace DiamondLattice

/-- `BoundedOrder` structure on the five-element modular diamond lattice `DiamondLattice` ($M_3$),
making it a regular category with finite coproducts and monic initial morphisms. -/
instance instBoundedOrder : BoundedOrder PaperLib.CategoryTheory.DiamondLattice where
  top := .top
  le_top x := sup_eq_right.mp (by cases x <;> rfl)
  bot := .bot
  bot_le x := inf_eq_left.mp (by cases x <;> rfl)

end DiamondLattice

/-- **Separation Witness (b)**: the nontrivial five-element modular diamond lattice `DiamondLattice`
($M_3$) is regular with finite coproducts and monic initial morphisms, yet is not a coherent
category (`a ⊓ (b ⊔ c) = a ≠ bot = (a ⊓ b) ⊔ (a ⊓ c)`). -/
theorem not_isCoherentCategory_diamondLattice :
    ¬ IsCoherentCategory PaperLib.CategoryTheory.DiamondLattice := by
  rw [Lattice.isCoherentCategory_iff_inf_sup_left]
  intro h
  exact absurd (h .a .b .c) (by decide)

/-- The lattice $\mathcal{F}(\mathbb{N}_\infty) = \{C \subseteq \mathrm{Option}\,\mathbb{N} \mid
\mathrm{none} \in C \vee C\text{ is finite}\}$ of closed subsets of the one-point compactification
of $\mathbb{N}$. -/
def CofiniteOrFiniteSet : Type :=
  {C : Set (Option ℕ) // none ∈ C ∨ C.Finite}

/-- Definitional unfolding of `CofiniteOrFiniteSet`. -/
lemma cofiniteOrFiniteSet_def :
    CofiniteOrFiniteSet = {C : Set (Option ℕ) // none ∈ C ∨ C.Finite} := rfl

namespace CofiniteOrFiniteSet

/-- `SetLike` coercion of `CofiniteOrFiniteSet` to `Set (Option ℕ)`. -/
instance instSetLike : SetLike CofiniteOrFiniteSet (Option ℕ) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

/-- Extensionality for `CofiniteOrFiniteSet`: two elements are equal if they have the same
members. -/
@[ext]
theorem ext {A B : CofiniteOrFiniteSet} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

/-- `CofiniteOrFiniteSet` is nontrivial (`∅ ≠ univ`). -/
instance instNontrivial : Nontrivial CofiniteOrFiniteSet where
  exists_pair_ne := ⟨⟨∅, .inr Set.finite_empty⟩, ⟨Set.univ, .inl trivial⟩,
    fun h ↦ Set.empty_ne_univ (congrArg Subtype.val h)⟩

/-- `Lattice` structure on `CofiniteOrFiniteSet` under binary union and intersection. -/
instance instLattice : Lattice CofiniteOrFiniteSet :=
  Subtype.lattice
    (fun {_ _} h₁ h₂ ↦ h₁.elim (fun h ↦ .inl (Set.mem_union_left _ h)) fun f₁ ↦
      h₂.elim (fun h ↦ .inl (Set.mem_union_right _ h)) fun f₂ ↦ .inr (f₁.union f₂))
    (fun {_ _} h₁ h₂ ↦ h₁.elim
      (fun m₁ ↦ h₂.elim (fun m₂ ↦ .inl ⟨m₁, m₂⟩) fun f₂ ↦ .inr (f₂.subset Set.inter_subset_right))
      fun f₁ ↦ .inr (f₁.subset Set.inter_subset_left))

/-- `DistribLattice` structure on `CofiniteOrFiniteSet` inherited from `Set (Option ℕ)`. -/
instance instDistribLattice : DistribLattice CofiniteOrFiniteSet where
  le_sup_inf a b c := show (a.val ⊔ b.val) ⊓ (a.val ⊔ c.val) ≤ a.val ⊔ b.val ⊓ c.val from le_sup_inf

/-- `BoundedOrder` structure on `CofiniteOrFiniteSet` with bottom `∅` and top `Set.univ`. -/
instance instBoundedOrder : BoundedOrder CofiniteOrFiniteSet where
  top := ⟨Set.univ, .inl trivial⟩
  le_top a := Set.subset_univ a.val
  bot := ⟨∅, .inr Set.finite_empty⟩
  bot_le a := Set.empty_subset a.val

/-- Underlying set of the bottom element `⊥ : CofiniteOrFiniteSet`. -/
@[simp, grind =]
lemma val_bot : (⊥ : CofiniteOrFiniteSet).val = ∅ := rfl

/-- Underlying set of the top element `⊤ : CofiniteOrFiniteSet`. -/
@[simp, grind =]
lemma val_top : (⊤ : CofiniteOrFiniteSet).val = Set.univ := rfl

/-- Underlying set of the join `A ⊔ B` in `CofiniteOrFiniteSet`. -/
@[simp, grind =]
lemma val_sup (A B : CofiniteOrFiniteSet) : (A ⊔ B).val = A.val ∪ B.val := rfl

/-- Underlying set of the meet `A ⊓ B` in `CofiniteOrFiniteSet`. -/
@[simp, grind =]
lemma val_inf (A B : CofiniteOrFiniteSet) : (A ⊓ B).val = A.val ∩ B.val := rfl

end CofiniteOrFiniteSet

/-- **Separation Witness (c, coherence)**: `CofiniteOrFiniteSet` is a coherent category. -/
theorem isCoherentCategory_cofiniteOrFiniteSet : IsCoherentCategory CofiniteOrFiniteSet :=
  DistribLattice.instIsCoherentCategory

/-- In `CofiniteOrFiniteSet`, the pair `({none}, ∅)` admits no Heyting residual. -/
theorem not_exists_heytingResidual_cofiniteOrFiniteSet :
    ¬ ∃ H : CofiniteOrFiniteSet,
      ∀ R : CofiniteOrFiniteSet,
        R ⊓ ⟨{none}, .inl (Set.mem_singleton none)⟩ ≤ ⊥ ↔ R ≤ H := by
  rintro ⟨H, hH⟩
  have hsingle (n : ℕ) :
      (⟨{some n}, .inr (Set.finite_singleton _)⟩ : CofiniteOrFiniteSet) ≤ H := by
    refine (hH ⟨{some n}, .inr (Set.finite_singleton _)⟩).mp ?_
    rintro x ⟨hx₁, hx₂⟩
    rw [Set.mem_singleton_iff] at hx₁ hx₂
    cases hx₁.symm.trans hx₂
  have hinf : (Set.range (some : ℕ → Option ℕ)).Infinite :=
    Set.infinite_range_of_injective (Option.some_injective ℕ)
  have hsub : Set.range (some : ℕ → Option ℕ) ⊆ H.val := by
    rintro _ ⟨n, rfl⟩
    exact hsingle n (Set.mem_singleton _)
  have hnone : none ∈ H.val := by
    rcases H.property with hnone | hfin
    · exact hnone
    · exact False.elim (hinf (hfin.subset hsub))
  have hbot : H ⊓ ⟨{none}, .inl (Set.mem_singleton none)⟩ ≤ ⊥ := (hH H).mpr le_rfl
  exact hbot ⟨hnone, Set.mem_singleton none⟩

/-- **Separation Witness (c, failure of Heyting structure)**: the nontrivial coherent category
`CofiniteOrFiniteSet` is *not* a Heyting category. -/
theorem not_isHeytingCategory_cofiniteOrFiniteSet : ¬ IsHeytingCategory CofiniteOrFiniteSet := by
  intro h
  have : IsHeytingCategory CofiniteOrFiniteSet := h
  exact not_exists_heytingResidual_cofiniteOrFiniteSet
    (DistribLattice.forall_heytingResidual_of_isHeytingCategory (L := CofiniteOrFiniteSet)
      ⟨{none}, .inl (Set.mem_singleton none)⟩ ⊥)

end PosetAndSeparationWitnesses

end CategoryTheory
