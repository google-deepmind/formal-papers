module

public import PaperLib.CategoryTheory.Enriched.Representable
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Enriched Monomorphisms, Epimorphisms, Conical Limits, and Conical Pullbacks

Building on `PaperLib.CategoryTheory.Enriched.Representable`, this module develops enriched
monomorphisms, epimorphisms, conical limits and colimits, conical pullbacks, and conical kernel
pairs in a `V`-enriched ordinary category `B`:

1. **`V`-monomorphisms and `V`-epimorphisms** (`CategoryTheory.Enriched.IsEnrichedMono`,
   `CategoryTheory.Enriched.IsEnrichedEpi`, `CategoryTheory.Enriched.enrichedMono`,
   `CategoryTheory.Enriched.enrichedEpi`): braided opposite duality, descent to ordinary
   monomorphisms and epimorphisms, and equivalence with `Mono` and `Epi` when `V` is well-pointed
   (`CategoryTheory.IsWellPointed`).
2. **Conical limits, conical colimits, conical pullbacks, and conical kernel pairs**
   (`CategoryTheory.Enriched.IsConicalLimit`, `CategoryTheory.Enriched.IsConicalColimit`,
   `CategoryTheory.Enriched.IsConicalPullback`, `CategoryTheory.Enriched.IsConicalKernelPair`):
   descent to ordinary limits, colimits, and pullbacks, limit-preservation criteria connecting to
   Mathlib's `CategoryTheory.Enriched.HasConicalLimit` and
   `CategoryTheory.Enriched.HasConicalPullback`, braided opposite duality via
   `CategoryTheory.Enriched.eCoyonedaOpIsoYoneda`, and the conical kernel-pair characterization of
   `V`-monomorphisms.
3. **Concrete `ℤ` witnesses over `Type 0`**: non-vacuity and non-tautology witnesses for
   `IsEnrichedMono`, `IsEnrichedEpi`, `IsConicalLimit`, `IsConicalColimit`, `IsConicalKernelPair`,
   and `IsConicalPullback`.

## Main declarations

- `CategoryTheory.Enriched.IsEnrichedMono`, `CategoryTheory.Enriched.IsEnrichedEpi`,
  `CategoryTheory.Enriched.enrichedMono`, `CategoryTheory.Enriched.enrichedEpi`,
  `CategoryTheory.Enriched.isEnrichedMono_iff_mono_of_isWellPointed`,
  `CategoryTheory.Enriched.isEnrichedEpi_iff_epi_of_isWellPointed`
- `CategoryTheory.Enriched.IsConicalLimit`, `CategoryTheory.Enriched.IsConicalLimit.isLimit`,
  `CategoryTheory.Enriched.isConicalLimit_iff_isLimit_and_preservesLimit`,
  `CategoryTheory.Enriched.hasConicalLimit_iff_exists_isConicalLimit`
- `CategoryTheory.Enriched.IsConicalColimit`, `CategoryTheory.Enriched.IsConicalColimit.isColimit`,
  `CategoryTheory.Enriched.eCoyonedaOpIsoYoneda`,
  `CategoryTheory.Enriched.isConicalColimit_iff_isConicalLimit_op`
- `CategoryTheory.Enriched.IsConicalPullback`,
  `CategoryTheory.Enriched.IsConicalPullback.isPullback`,
  `CategoryTheory.Enriched.hasConicalPullback_iff_exists_isConicalPullback`,
  `CategoryTheory.Enriched.IsConicalKernelPair`,
  `CategoryTheory.Enriched.isEnrichedMono_iff_exists_isConicalKernelPair_eq`

## References

* Robert R. Bruner, Daniel C. Isaksen, *Jeff Smith's Theory of Ideals*, arXiv:2208.07941 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Enriched

open CategoryTheory MonoidalCategory Limits Opposite
open scoped MonoidalClosed

section EnrichedMonosAndEpis

universe v' v u u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- A morphism `m : B₁ ⟶ B₂` in a `V`-enriched ordinary category `B` is a *`V`-monomorphism* if
`eHomWhiskerLeft V A m` is a monomorphism in `V` for every `A : B`. -/
def IsEnrichedMono {B₁ B₂ : B} (m : B₁ ⟶ B₂) : Prop :=
  ∀ A : B, Mono (eHomWhiskerLeft V A m)

/-- Definitional characterization of `IsEnrichedMono V m`. -/
@[grind =] lemma isEnrichedMono_iff {B₁ B₂ : B} (m : B₁ ⟶ B₂) :
    IsEnrichedMono V m ↔ ∀ A : B, Mono (eHomWhiskerLeft V A m) := Iff.rfl

/-- A morphism `e : A₁ ⟶ A₂` in a `V`-enriched ordinary category `B` is a *`V`-epimorphism* if
`eHomWhiskerRight V e C` is a monomorphism in `V` for every `C : B`. -/
def IsEnrichedEpi {A₁ A₂ : B} (e : A₁ ⟶ A₂) : Prop :=
  ∀ C : B, Mono (eHomWhiskerRight V e C)

/-- Definitional characterization of `IsEnrichedEpi V e`. -/
@[grind =] lemma isEnrichedEpi_iff {A₁ A₂ : B} (e : A₁ ⟶ A₂) :
    IsEnrichedEpi V e ↔ ∀ C : B, Mono (eHomWhiskerRight V e C) := Iff.rfl

/-- Over a braided monoidal base `V`, `e` is a `V`-epimorphism in `B` if and only if `e.op` is a
`V`-monomorphism in `Bᵒᵖ`. -/
lemma isEnrichedEpi_iff_isEnrichedMono_op [BraidedCategory V] {A₁ A₂ : B} (e : A₁ ⟶ A₂) :
    IsEnrichedEpi V e ↔ IsEnrichedMono V e.op :=
  ⟨fun h A ↦ by rw [eHomWhiskerLeft_op]; exact h A.unop,
   fun h C ↦ by rw [← eHomWhiskerLeft_op]; exact h (op C)⟩

/-- Over a braided monoidal base `V`, `m` is a `V`-monomorphism in `B` if and only if `m.op` is a
`V`-epimorphism in `Bᵒᵖ`. -/
lemma isEnrichedMono_iff_isEnrichedEpi_op [BraidedCategory V] {B₁ B₂ : B} (m : B₁ ⟶ B₂) :
    IsEnrichedMono V m ↔ IsEnrichedEpi V m.op :=
  ⟨fun h C ↦ by rw [eHomWhiskerRight_op]; exact h C.unop,
   fun h A ↦ by rw [← eHomWhiskerRight_op]; exact h (op A)⟩

variable (B) in
/-- The `MorphismProperty` on `B` consisting of all `V`-monomorphisms. -/
def enrichedMono : MorphismProperty B := fun _ _ m ↦ IsEnrichedMono V m

variable (B) in
/-- Definitional formula for `enrichedMono V B`. -/
lemma enrichedMono_def : enrichedMono V B = fun _ _ m ↦ IsEnrichedMono V m := rfl

/-- Membership characterization for `enrichedMono V B`. -/
@[grind =] lemma enrichedMono_iff {B₁ B₂ : B} (m : B₁ ⟶ B₂) :
    enrichedMono V B m ↔ ∀ A : B, Mono (eHomWhiskerLeft V A m) := Iff.rfl

variable (B) in
/-- The `MorphismProperty` on `B` consisting of all `V`-epimorphisms. -/
def enrichedEpi : MorphismProperty B := fun _ _ e ↦ IsEnrichedEpi V e

variable (B) in
/-- Definitional formula for `enrichedEpi V B`. -/
lemma enrichedEpi_def : enrichedEpi V B = fun _ _ e ↦ IsEnrichedEpi V e := rfl

/-- Membership characterization for `enrichedEpi V B`. -/
@[grind =] lemma enrichedEpi_iff {A₁ A₂ : B} (e : A₁ ⟶ A₂) :
    enrichedEpi V B e ↔ ∀ C : B, Mono (eHomWhiskerRight V e C) := Iff.rfl

variable {V}

/-- Every `V`-monomorphism in `B` is an ordinary monomorphism in `B`. -/
lemma IsEnrichedMono.mono {B₁ B₂ : B} {m : B₁ ⟶ B₂} (hm : IsEnrichedMono V m) : Mono m :=
  ⟨fun {Z} f g hfg ↦ (eHomEquiv V).injective (by
    have := hm Z
    rw [← cancel_mono (eHomWhiskerLeft V Z m), eHomEquiv_comp_eHomWhiskerLeft,
      eHomEquiv_comp_eHomWhiskerLeft, hfg])⟩

/-- Every `V`-epimorphism in `B` is an ordinary epimorphism in `B`. -/
lemma IsEnrichedEpi.epi {A₁ A₂ : B} {e : A₁ ⟶ A₂} (he : IsEnrichedEpi V e) : Epi e :=
  ⟨fun {Z} f g hfg ↦ (eHomEquiv V).injective (by
    have := he Z
    rw [← cancel_mono (eHomWhiskerRight V e Z), eHomEquiv_comp_eHomWhiskerRight,
      eHomEquiv_comp_eHomWhiskerRight, hfg])⟩

/-- When `V` is well-pointed, every ordinary monomorphism in `B` is a `V`-monomorphism. -/
lemma isEnrichedMono_of_mono_of_isWellPointed (hV : IsWellPointed V) {B₁ B₂ : B} (m : B₁ ⟶ B₂)
    [Mono m] : IsEnrichedMono V m := by
  intro A
  refine ⟨fun u v huv ↦ hV.hom_ext fun x ↦ ?_⟩
  apply (eHomEquiv V).symm.injective
  rw [← cancel_mono m]
  apply (eHomEquiv V).injective
  rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerLeft,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, huv]

/-- When `V` is well-pointed, a morphism in `B` is a `V`-monomorphism if and only if it is an
ordinary monomorphism. -/
lemma isEnrichedMono_iff_mono_of_isWellPointed (hV : IsWellPointed V) {B₁ B₂ : B} (m : B₁ ⟶ B₂) :
    IsEnrichedMono V m ↔ Mono m :=
  ⟨IsEnrichedMono.mono, fun _ ↦ isEnrichedMono_of_mono_of_isWellPointed hV m⟩

/-- When `V` is well-pointed, every ordinary epimorphism in `B` is a `V`-epimorphism. -/
lemma isEnrichedEpi_of_epi_of_isWellPointed (hV : IsWellPointed V) {A₁ A₂ : B} (e : A₁ ⟶ A₂)
    [Epi e] : IsEnrichedEpi V e := by
  intro C
  refine ⟨fun u v huv ↦ hV.hom_ext fun x ↦ ?_⟩
  apply (eHomEquiv V).symm.injective
  rw [← cancel_epi e]
  apply (eHomEquiv V).injective
  rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerRight,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, huv]

/-- When `V` is well-pointed, a morphism in `B` is a `V`-epimorphism if and only if it is an
ordinary epimorphism. -/
lemma isEnrichedEpi_iff_epi_of_isWellPointed (hV : IsWellPointed V) {A₁ A₂ : B} (e : A₁ ⟶ A₂) :
    IsEnrichedEpi V e ↔ Epi e :=
  ⟨IsEnrichedEpi.epi, fun _ ↦ isEnrichedEpi_of_epi_of_isWellPointed hV e⟩

end EnrichedMonosAndEpis

section ConicalLimitsAndColimits

universe v₁ u₁ v' v u u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]
variable {J : Type u₁} [Category.{v₁} J]

/-- A cone `c` over `D : J ⥤ B` in a `V`-enriched ordinary category `B` is a *conical limit* cone
if `(eCoyoneda V A).mapCone c` is a limit cone in `V` for every `A : B`. -/
def IsConicalLimit {D : J ⥤ B} (c : Cone D) : Prop :=
  ∀ A : B, Nonempty (IsLimit ((eCoyoneda V A).mapCone c))

/-- Definitional characterization of `IsConicalLimit V c`. -/
@[grind =] lemma isConicalLimit_iff {D : J ⥤ B} (c : Cone D) :
    IsConicalLimit V c ↔ ∀ A : B, Nonempty (IsLimit ((eCoyoneda V A).mapCone c)) := Iff.rfl

variable {V} in
/-- Extract the `IsLimit` witness for `(eCoyoneda V A).mapCone c` from `IsConicalLimit V c`. -/
noncomputable def IsConicalLimit.isLimitMapCone {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) (A : B) : IsLimit ((eCoyoneda V A).mapCone c) := (hc A).some

/-- Auxiliary cone in `V` over `D ⋙ eCoyoneda V s.pt` with vertex `𝟙_ V` induced by `s : Cone D`. -/
@[simps]
def coneMapCoyonedaOfCone {D : J ⥤ B} (s : Cone D) : Cone (D ⋙ eCoyoneda V s.pt) where
  pt := 𝟙_ V
  π :=
    { app j := eHomEquiv V (s.π.app j)
      naturality j j' u :=
        (Category.id_comp (eHomEquiv V (s.π.app j'))).trans
          ((congrArg (eHomEquiv V) (s.w u).symm).trans
            (eHomEquiv_comp_eHomWhiskerLeft V (s.π.app j) (D.map u)).symm) }

attribute [grind =] coneMapCoyonedaOfCone_pt coneMapCoyonedaOfCone_π_app

variable {V} in
/-- Enriched global element `𝟙_ V ⟶ (s.pt ⟶[V] c.pt)` mediating the universal cone lift into a
conical limit cone `c`. -/
noncomputable def IsConicalLimit.liftHom {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) (s : Cone D) : 𝟙_ V ⟶ (s.pt ⟶[V] c.pt) :=
  (hc.isLimitMapCone s.pt).lift (coneMapCoyonedaOfCone V s)

variable {V} in
/-- Lifting `coneMapCoyonedaOfCone V s` along `hc.isLimitMapCone s.pt` yields `hc.liftHom s`. -/
@[simp, grind =] lemma IsConicalLimit.isLimitMapCone_lift_coneMapCoyonedaOfCone
    {D : J ⥤ B} {c : Cone D} (hc : IsConicalLimit V c) (s : Cone D) :
    (hc.isLimitMapCone s.pt).lift (coneMapCoyonedaOfCone V s) = hc.liftHom s := rfl

variable {V} in
/-- Post-composing `hc.liftHom s` with `eHomWhiskerLeft V s.pt (c.π.app j)` recovers
`eHomEquiv V (s.π.app j)`. -/
@[reassoc (attr := simp)]
lemma IsConicalLimit.liftHom_comp_eHomWhiskerLeft {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) (s : Cone D) (j : J) :
    hc.liftHom s ≫ eHomWhiskerLeft V s.pt (c.π.app j) = eHomEquiv V (s.π.app j) :=
  (hc.isLimitMapCone s.pt).fac (coneMapCoyonedaOfCone V s) j

attribute [grind =] IsConicalLimit.liftHom_comp_eHomWhiskerLeft
  IsConicalLimit.liftHom_comp_eHomWhiskerLeft_assoc

variable {V} in
/-- Every conical limit cone in `B` is an ordinary limit cone (`IsLimit`) in `B`. -/
noncomputable def IsConicalLimit.isLimit {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) : IsLimit c where
  lift s := (eHomEquiv V).symm (hc.liftHom s)
  fac s j := (eHomEquiv V).injective <| by rw [← eHomEquiv_comp_eHomWhiskerLeft]; simp
  uniq s m hm := (eHomEquiv V).injective <|
    ((hc.isLimitMapCone s.pt).uniq (coneMapCoyonedaOfCone V s) (eHomEquiv V m) fun j ↦
      (eHomEquiv_comp_eHomWhiskerLeft V m (c.π.app j)).trans
        (congrArg (eHomEquiv V) (hm j))).trans ((eHomEquiv V).apply_symm_apply _).symm

variable {V} in
/-- The mediating lift of `hc.isLimit` on `s` is `(eHomEquiv V).symm (hc.liftHom s)`. -/
@[simp, grind =] lemma IsConicalLimit.isLimit_lift {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) (s : Cone D) :
    hc.isLimit.lift s = (eHomEquiv V).symm (hc.liftHom s) := rfl

variable {V} in
/-- Applying `eHomEquiv V` to `hc.isLimit.lift s` recovers `hc.liftHom s`. -/
@[grind =] lemma IsConicalLimit.eHomEquiv_isLimit_lift {D : J ⥤ B} {c : Cone D}
    (hc : IsConicalLimit V c) (s : Cone D) :
    eHomEquiv V (hc.isLimit.lift s) = hc.liftHom s :=
  (eHomEquiv V).apply_symm_apply (hc.liftHom s)

/-- A cone `c` over `D : J ⥤ B` is a conical limit cone if and only if `c` is an ordinary limit
cone preserved by `eCoyoneda V A` for every `A : B`. -/
lemma isConicalLimit_iff_isLimit_and_preservesLimit {D : J ⥤ B} (c : Cone D) :
    IsConicalLimit V c ↔ Nonempty (IsLimit c) ∧ ∀ A : B, PreservesLimit D (eCoyoneda V A) := by
  refine ⟨fun hc ↦ ⟨⟨hc.isLimit⟩, fun A ↦
    preservesLimit_of_preserves_limit_cone hc.isLimit (hc.isLimitMapCone A)⟩, ?_⟩
  rintro ⟨⟨hlim⟩, hpres⟩ A
  have := hpres A
  exact ⟨isLimitOfPreserves (eCoyoneda V A) hlim⟩

/-- A diagram `D : J ⥤ B` satisfies `HasConicalLimit V D` if and only if there exists a conical
limit cone over `D`. -/
lemma hasConicalLimit_iff_exists_isConicalLimit (D : J ⥤ B) :
    HasConicalLimit V D ↔ ∃ c : Cone D, IsConicalLimit V c := by
  refine ⟨fun _ ↦ ⟨limit.cone D, fun A ↦ ⟨isLimitOfPreserves (eCoyoneda V A) (limit.isLimit D)⟩⟩,
    ?_⟩
  rintro ⟨c, hc⟩
  rw [isConicalLimit_iff_isLimit_and_preservesLimit] at hc
  obtain ⟨⟨hlim⟩, hpres⟩ := hc
  have : HasLimit D := ⟨⟨⟨c, hlim⟩⟩⟩
  exact ⟨hpres⟩

/-- A cocone `c` under `D : J ⥤ B` in a `V`-enriched ordinary category `B` is a *conical colimit*
cocone if `(eYoneda V C).mapCone c.op` is a limit cone in `V` for every `C : B`. -/
def IsConicalColimit {D : J ⥤ B} (c : Cocone D) : Prop :=
  ∀ C : B, Nonempty (IsLimit ((eYoneda V C).mapCone c.op))

/-- Definitional characterization of `IsConicalColimit V c`. -/
@[grind =] lemma isConicalColimit_iff {D : J ⥤ B} (c : Cocone D) :
    IsConicalColimit V c ↔ ∀ C : B, Nonempty (IsLimit ((eYoneda V C).mapCone c.op)) := Iff.rfl

variable {V} in
/-- Extract the `IsLimit` witness for `(eYoneda V C).mapCone c.op` from `IsConicalColimit V c`. -/
noncomputable def IsConicalColimit.isLimitMapConeOp {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) (C : B) : IsLimit ((eYoneda V C).mapCone c.op) := (hc C).some

/-- Auxiliary cone in `V` over `D.op ⋙ eYoneda V s.pt` with vertex `𝟙_ V` induced by
`s : Cocone D`. -/
@[simps]
def coneMapYonedaOfCocone {D : J ⥤ B} (s : Cocone D) : Cone (D.op ⋙ eYoneda V s.pt) where
  pt := 𝟙_ V
  π :=
    { app j := eHomEquiv V (s.ι.app j.unop)
      naturality j j' u :=
        (Category.id_comp (eHomEquiv V (s.ι.app j'.unop))).trans
          ((congrArg (eHomEquiv V) (s.w u.unop).symm).trans
            (eHomEquiv_comp_eHomWhiskerRight V (D.map u.unop) (s.ι.app j.unop)).symm) }

attribute [grind =] coneMapYonedaOfCocone_pt coneMapYonedaOfCocone_π_app

variable {V} in
/-- Enriched global element `𝟙_ V ⟶ (c.pt ⟶[V] s.pt)` mediating the universal cocone morphism out
of a conical colimit cocone `c`. -/
noncomputable def IsConicalColimit.descHom {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) (s : Cocone D) : 𝟙_ V ⟶ (c.pt ⟶[V] s.pt) :=
  (hc.isLimitMapConeOp s.pt).lift (coneMapYonedaOfCocone V s)

variable {V} in
/-- Lifting `coneMapYonedaOfCocone V s` along `hc.isLimitMapConeOp s.pt` yields `hc.descHom s`. -/
@[simp, grind =] lemma IsConicalColimit.isLimitMapConeOp_lift_coneMapYonedaOfCocone
    {D : J ⥤ B} {c : Cocone D} (hc : IsConicalColimit V c) (s : Cocone D) :
    (hc.isLimitMapConeOp s.pt).lift (coneMapYonedaOfCocone V s) = hc.descHom s := rfl

variable {V} in
/-- Post-composing `hc.descHom s` with `eHomWhiskerRight V (c.ι.app j) s.pt` recovers
`eHomEquiv V (s.ι.app j)`. -/
@[reassoc (attr := simp)]
lemma IsConicalColimit.descHom_comp_eHomWhiskerRight {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) (s : Cocone D) (j : J) :
    hc.descHom s ≫ eHomWhiskerRight V (c.ι.app j) s.pt = eHomEquiv V (s.ι.app j) :=
  (hc.isLimitMapConeOp s.pt).fac (coneMapYonedaOfCocone V s) (op j)

attribute [grind =] IsConicalColimit.descHom_comp_eHomWhiskerRight
  IsConicalColimit.descHom_comp_eHomWhiskerRight_assoc

variable {V} in
/-- Every conical colimit cocone in `B` is an ordinary colimit cocone (`IsColimit`) in `B`. -/
noncomputable def IsConicalColimit.isColimit {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) : IsColimit c where
  desc s := (eHomEquiv V).symm (hc.descHom s)
  fac s j := (eHomEquiv V).injective <| by rw [← eHomEquiv_comp_eHomWhiskerRight]; simp
  uniq s m hm := (eHomEquiv V).injective <|
    ((hc.isLimitMapConeOp s.pt).uniq (coneMapYonedaOfCocone V s) (eHomEquiv V m) fun j ↦
      (eHomEquiv_comp_eHomWhiskerRight V (c.ι.app j.unop) m).trans
        (congrArg (eHomEquiv V) (hm j.unop))).trans ((eHomEquiv V).apply_symm_apply _).symm

variable {V} in
/-- The mediating desc morphism of `hc.isColimit` on `s` is `(eHomEquiv V).symm (hc.descHom s)`. -/
@[simp, grind =] lemma IsConicalColimit.isColimit_desc {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) (s : Cocone D) :
    hc.isColimit.desc s = (eHomEquiv V).symm (hc.descHom s) := rfl

variable {V} in
/-- Applying `eHomEquiv V` to `hc.isColimit.desc s` recovers `hc.descHom s`. -/
@[grind =] lemma IsConicalColimit.eHomEquiv_isColimit_desc {D : J ⥤ B} {c : Cocone D}
    (hc : IsConicalColimit V c) (s : Cocone D) :
    eHomEquiv V (hc.isColimit.desc s) = hc.descHom s :=
  (eHomEquiv V).apply_symm_apply (hc.descHom s)

/-- A cocone `c` under `D : J ⥤ B` is a conical colimit cocone if and only if `c` is an ordinary
colimit cocone whose opposite cone `c.op` is preserved by `eYoneda V C` for every `C : B`. -/
lemma isConicalColimit_iff_isColimit_and_preservesLimit {D : J ⥤ B} (c : Cocone D) :
    IsConicalColimit V c ↔
      Nonempty (IsColimit c) ∧ ∀ C : B, PreservesLimit D.op (eYoneda V C) := by
  refine ⟨fun hc ↦ ⟨⟨hc.isColimit⟩, fun C ↦
    preservesLimit_of_preserves_limit_cone hc.isColimit.op (hc.isLimitMapConeOp C)⟩, ?_⟩
  rintro ⟨⟨hcolim⟩, hpres⟩ C
  have := hpres C
  exact ⟨isLimitOfPreserves (eYoneda V C) hcolim.op⟩

/-- Over a braided monoidal base `V`, `eCoyoneda V (op C)` on `Bᵒᵖ` is naturally isomorphic to
`eYoneda V C` on `B`. -/
def eCoyonedaOpIsoYoneda [BraidedCategory V] (C : B) : eCoyoneda V (op C) ≅ eYoneda V C :=
  NatIso.ofComponents (fun A ↦ Iso.refl (A.unop ⟶[V] C)) fun f ↦ by
    have hf : f = f.unop.op := rfl
    rw [hf, eCoyoneda_map, eYoneda_map, eHomWhiskerLeft_op]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The forward component of `eCoyonedaOpIsoYoneda V C` at `A` is the identity. -/
@[simp, grind =] lemma eCoyonedaOpIsoYoneda_hom_app [BraidedCategory V] (C : B) (A : Bᵒᵖ) :
    (eCoyonedaOpIsoYoneda V C).hom.app A = 𝟙 (A.unop ⟶[V] C) := rfl

/-- The inverse component of `eCoyonedaOpIsoYoneda V C` at `A` is the identity. -/
@[simp, grind =] lemma eCoyonedaOpIsoYoneda_inv_app [BraidedCategory V] (C : B) (A : Bᵒᵖ) :
    (eCoyonedaOpIsoYoneda V C).inv.app A = 𝟙 (A.unop ⟶[V] C) := rfl

/-- Over a braided monoidal base `V`, a cocone `c` under `D : J ⥤ B` is a conical colimit cocone if
and only if `c.op` is a conical limit cone over `D.op : Jᵒᵖ ⥤ Bᵒᵖ`. -/
lemma isConicalColimit_iff_isConicalLimit_op [BraidedCategory V] {D : J ⥤ B} (c : Cocone D) :
    IsConicalColimit V c ↔ IsConicalLimit V c.op :=
  ⟨fun h A ↦ ⟨IsLimit.mapConeEquiv (eCoyonedaOpIsoYoneda V A.unop).symm (h A.unop).some⟩,
   fun h C ↦ ⟨IsLimit.mapConeEquiv (eCoyonedaOpIsoYoneda V C) (h (op C)).some⟩⟩

/-- A square `(fst, snd, f, g)` in `B` is a *conical pullback* if its image under `eCoyoneda V A`
is a pullback square (`IsPullback`) in `V` for every `A : B`. -/
def IsConicalPullback {P X Y Z : B} (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∀ A : B, IsPullback (eHomWhiskerLeft V A fst) (eHomWhiskerLeft V A snd)
    (eHomWhiskerLeft V A f) (eHomWhiskerLeft V A g)

/-- Definitional characterization of `IsConicalPullback V fst snd f g`. -/
@[grind =] lemma isConicalPullback_iff {P X Y Z : B}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsConicalPullback V fst snd f g ↔
      ∀ A : B, IsPullback (eHomWhiskerLeft V A fst) (eHomWhiskerLeft V A snd)
        (eHomWhiskerLeft V A f) (eHomWhiskerLeft V A g) := Iff.rfl

variable {V} in
/-- Every conical pullback square in `B` commutes in `B`. -/
lemma IsConicalPullback.w {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hpb : IsConicalPullback V fst snd f g) : fst ≫ f = snd ≫ g := by
  apply (eHomEquiv V).injective
  have hw := congrArg (eHomEquiv V (𝟙 P) ≫ ·) (hpb P).w
  rw [← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_comp,
    eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerLeft,
    Category.id_comp, Category.id_comp] at hw
  exact hw

variable {V} in
/-- Every conical pullback square in `B` is an ordinary pullback square (`IsPullback`) in `B`. -/
lemma IsConicalPullback.isPullback {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsConicalPullback V fst snd f g) :
    IsPullback fst snd f g where
  w := hpb.w
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk hpb.w
      (fun s ↦ (eHomEquiv V).symm
        ((hpb s.pt).lift (eHomEquiv V s.fst) (eHomEquiv V s.snd) (by
          rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerLeft, s.condition])))
      (fun s ↦ (eHomEquiv V).injective (by
        rw [← eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply, IsPullback.lift_fst]))
      (fun s ↦ (eHomEquiv V).injective (by
        rw [← eHomEquiv_comp_eHomWhiskerLeft, Equiv.apply_symm_apply, IsPullback.lift_snd]))
      (fun s m h₁ h₂ ↦ (eHomEquiv V).injective (by
        rw [Equiv.apply_symm_apply]
        refine (hpb s.pt).hom_ext ?_ ?_
        · rw [eHomEquiv_comp_eHomWhiskerLeft, h₁, IsPullback.lift_fst]
        · rw [eHomEquiv_comp_eHomWhiskerLeft, h₂, IsPullback.lift_snd]))⟩

/-- Two morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` satisfy `HasConicalPullback V f g` if and only if
there exists a conical pullback `(fst, snd, f, g)`. -/
lemma hasConicalPullback_iff_exists_isConicalPullback {X Y Z : B} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasConicalPullback V f g ↔
      ∃ (P : B) (fst : P ⟶ X) (snd : P ⟶ Y), IsConicalPullback V fst snd f g := by
  refine ⟨fun _ ↦ ⟨pullback f g, pullback.fst f g, pullback.snd f g, fun A ↦
    (eCoyoneda V A).map_isPullback (IsPullback.of_hasPullback f g)⟩, ?_⟩
  rintro ⟨P, fst, snd, hpb⟩
  have hpb₀ : IsPullback fst snd f g := hpb.isPullback
  have : HasPullback f g := hpb₀.hasPullback
  refine ⟨fun A ↦ preservesLimit_of_preserves_limit_cone hpb₀.isLimit ?_⟩
  exact (Limits.isLimitMapConePullbackConeEquiv (eCoyoneda V A) hpb₀.w).symm (hpb A).isLimit

/-- A pair `π₁, π₂ : P ⟶ B₁` is a *conical kernel pair* of `m : B₁ ⟶ B₂` if `(π₁, π₂, m, m)` is a
conical pullback. -/
def IsConicalKernelPair {P B₁ B₂ : B} (π₁ π₂ : P ⟶ B₁) (m : B₁ ⟶ B₂) : Prop :=
  IsConicalPullback V π₁ π₂ m m

/-- Definitional characterization of `IsConicalKernelPair V π₁ π₂ m`. -/
@[grind =] lemma isConicalKernelPair_iff {P B₁ B₂ : B} (π₁ π₂ : P ⟶ B₁) (m : B₁ ⟶ B₂) :
    IsConicalKernelPair V π₁ π₂ m ↔
      ∀ A : B, IsPullback (eHomWhiskerLeft V A π₁) (eHomWhiskerLeft V A π₂)
        (eHomWhiskerLeft V A m) (eHomWhiskerLeft V A m) := Iff.rfl

/-- `IsConicalKernelPair V π₁ π₂ m` is equivalent to `IsConicalPullback V π₁ π₂ m m`. -/
@[grind =] lemma isConicalKernelPair_iff_isConicalPullback {P B₁ B₂ : B}
    (π₁ π₂ : P ⟶ B₁) (m : B₁ ⟶ B₂) :
    IsConicalKernelPair V π₁ π₂ m ↔ IsConicalPullback V π₁ π₂ m m := Iff.rfl

variable {V} in
/-- Every conical kernel pair `(π₁, π₂)` of `m` is a conical pullback `(π₁, π₂, m, m)`. -/
lemma IsConicalKernelPair.isConicalPullback {P B₁ B₂ : B} {π₁ π₂ : P ⟶ B₁} {m : B₁ ⟶ B₂}
    (hkp : IsConicalKernelPair V π₁ π₂ m) : IsConicalPullback V π₁ π₂ m m := hkp

variable {V} in
/-- If `m : B₁ ⟶ B₂` is a `V`-monomorphism, then `(𝟙 B₁, 𝟙 B₁)` is a conical kernel pair of `m`. -/
lemma IsEnrichedMono.isConicalKernelPair_id {B₁ B₂ : B} {m : B₁ ⟶ B₂}
    (hm : IsEnrichedMono V m) : IsConicalKernelPair V (𝟙 B₁) (𝟙 B₁) m := by
  intro A
  have : Mono (eHomWhiskerLeft V A m) := hm A
  rw [eHomWhiskerLeft_id]
  exact IsPullback.of_horiz_isIso_mono ⟨rfl⟩

variable {V} in
/-- If `m : B₁ ⟶ B₂` admits a conical kernel pair `π₁, π₂ : P ⟶ B₁` with `π₁ = π₂`, then `m` is a
`V`-monomorphism. -/
lemma IsEnrichedMono.of_isConicalKernelPair_eq {P B₁ B₂ : B} {π₁ π₂ : P ⟶ B₁} {m : B₁ ⟶ B₂}
    (hkp : IsConicalKernelPair V π₁ π₂ m) (heq : π₁ = π₂) : IsEnrichedMono V m := by
  subst heq
  intro A
  refine ⟨fun u v huv ↦ ?_⟩
  exact ((hkp A).lift_fst u v huv).symm.trans ((hkp A).lift_snd u v huv)

/-- A morphism `m : B₁ ⟶ B₂` in `B` is a `V`-monomorphism if and only if `m` admits a conical
kernel pair `(π₁, π₂)` with `π₁ = π₂`. -/
lemma isEnrichedMono_iff_exists_isConicalKernelPair_eq {B₁ B₂ : B} (m : B₁ ⟶ B₂) :
    IsEnrichedMono V m ↔
      ∃ (P : B) (π₁ π₂ : P ⟶ B₁), IsConicalKernelPair V π₁ π₂ m ∧ π₁ = π₂ :=
  ⟨fun hm ↦ ⟨B₁, 𝟙 B₁, 𝟙 B₁, hm.isConicalKernelPair_id, rfl⟩,
   fun ⟨_, _, _, hkp, heq⟩ ↦ IsEnrichedMono.of_isConicalKernelPair_eq hkp heq⟩

end ConicalLimitsAndColimits

section TypeWitnesses

private def eCoyonedaTypeIsoIhom (A : Type 0) : eCoyoneda (Type 0) A ≅ ihom A :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl

/-- Non-vacuity of `IsEnrichedMono`: integer negation `n ↦ -n` is a non-identity `(Type 0)`-enriched
monomorphism on `ℤ`. -/
lemma exists_isEnrichedMono_type :
    ∃ f : (ℤ : Type 0) ⟶ ℤ, f ≠ 𝟙 ℤ ∧ IsEnrichedMono (Type 0) f := by
  refine ⟨intNegIso.hom, fun h ↦ ?_, ?_⟩
  · have h1 := ConcreteCategory.congr_hom h (1 : ℤ); simp at h1
  · rw [isEnrichedMono_iff_mono_of_isWellPointed isWellPointed_type]; infer_instance

/-- Non-tautology of `IsEnrichedMono`: `n ↦ n % 2` on `ℤ` is not a `(Type 0)`-enriched
monomorphism. -/
lemma exists_not_isEnrichedMono_type : ∃ f : (ℤ : Type 0) ⟶ ℤ, ¬ IsEnrichedMono (Type 0) f := by
  refine ⟨↾fun n : ℤ ↦ n % 2, fun hf ↦ ?_⟩
  have : Mono (↾fun n : ℤ ↦ n % 2) := hf.mono
  have h_eq : (↾fun n : ℤ ↦ 2 * n) = (↾fun n : ℤ ↦ -2 * n) := by
    rw [← cancel_mono (↾fun n : ℤ ↦ n % 2)]; ext n
    simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]; omega
  have h1 : (2 : ℤ) * 1 = -2 * 1 := congrArg (fun g : (ℤ : Type 0) ⟶ ℤ ↦ g 1) h_eq
  omega

/-- Non-vacuity of `IsEnrichedEpi`: integer negation `n ↦ -n` is a non-identity `(Type 0)`-enriched
epimorphism on `ℤ`. -/
lemma exists_isEnrichedEpi_type :
    ∃ f : (ℤ : Type 0) ⟶ ℤ, f ≠ 𝟙 ℤ ∧ IsEnrichedEpi (Type 0) f := by
  refine ⟨intNegIso.hom, fun h ↦ ?_, ?_⟩
  · have h1 := ConcreteCategory.congr_hom h (1 : ℤ); simp at h1
  · rw [isEnrichedEpi_iff_epi_of_isWellPointed isWellPointed_type]; infer_instance

/-- Non-tautology of `IsEnrichedEpi`: `n ↦ 2 * n` on `ℤ` is not a `(Type 0)`-enriched
epimorphism. -/
lemma exists_not_isEnrichedEpi_type : ∃ f : (ℤ : Type 0) ⟶ ℤ, ¬ IsEnrichedEpi (Type 0) f := by
  refine ⟨↾fun n : ℤ ↦ 2 * n, fun hf ↦ ?_⟩
  have : Epi (↾fun n : ℤ ↦ 2 * n) := hf.epi
  have h_eq : (↾fun n : ℤ ↦ n % 2) = (↾fun n : ℤ ↦ -(n % 2)) := by
    rw [← cancel_epi (↾fun n : ℤ ↦ 2 * n)]; ext n
    simp only [TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]; omega
  have h1 : (1 : ℤ) % 2 = -((1 : ℤ) % 2) := congrArg (fun g : (ℤ : Type 0) ⟶ ℤ ↦ g 1) h_eq
  omega

/-- Non-vacuity of `IsConicalLimit`: the binary product cone `ℤ × ℤ` over `pair ℤ ℤ` is a
`(Type 0)`-conical limit cone. -/
lemma exists_isConicalLimit_type : ∃ c : Cone (pair (ℤ : Type 0) ℤ), IsConicalLimit (Type 0) c := by
  let c : BinaryFan (ℤ : Type 0) ℤ := BinaryFan.mk (↾fun p : ℤ × ℤ ↦ p.1) (↾fun p : ℤ × ℤ ↦ p.2)
  have hlim : IsLimit c := BinaryFan.IsLimit.mk c (fun f g ↦ ↾fun t ↦ (f t, g t))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun f g m h₁ h₂ ↦ by
      ext t
      exact _root_.Prod.ext (by simpa [c] using ConcreteCategory.congr_hom h₁ t)
        (by simpa [c] using ConcreteCategory.congr_hom h₂ t)
  exact ⟨c, (isConicalLimit_iff_isLimit_and_preservesLimit (Type 0) c).mpr
    ⟨⟨hlim⟩, fun A ↦ preservesLimit_of_natIso (pair ℤ ℤ) (eCoyonedaTypeIsoIhom A).symm⟩⟩

/-- Non-tautology of `IsConicalLimit`: the diagonal cone `(𝟙 ℤ, 𝟙 ℤ)` over `pair ℤ ℤ` is not a
`(Type 0)`-conical limit cone. -/
lemma exists_not_isConicalLimit_type :
    ∃ c : Cone (pair (ℤ : Type 0) ℤ), ¬ IsConicalLimit (Type 0) c := by
  let c : BinaryFan (ℤ : Type 0) ℤ := BinaryFan.mk (𝟙 ℤ) (𝟙 ℤ)
  refine ⟨c, fun hc ↦ ?_⟩
  let s : BinaryFan (ℤ : Type 0) ℤ := BinaryFan.mk (↾fun n : ℤ ↦ n) (↾fun n : ℤ ↦ -n)
  have h₁ := ConcreteCategory.congr_hom (hc.isLimit.fac s ⟨WalkingPair.left⟩) (1 : ℤ)
  have h₂ := ConcreteCategory.congr_hom (hc.isLimit.fac s ⟨WalkingPair.right⟩) (1 : ℤ)
  dsimp [c, s] at h₁ h₂; omega

/-- Non-vacuity of `IsConicalColimit`: the binary coproduct cocone `ℤ ⊕ ℤ` under `pair ℤ ℤ` is a
`(Type 0)`-conical colimit cocone. -/
lemma exists_isConicalColimit_type :
    ∃ c : Cocone (pair (ℤ : Type 0) ℤ), IsConicalColimit (Type 0) c := by
  let c : BinaryCofan (ℤ : Type 0) ℤ := BinaryCofan.mk (↾Sum.inl) (↾Sum.inr)
  have hcolim : IsColimit c := BinaryCofan.IsColimit.mk c (fun f g ↦ ↾Sum.elim f g)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun f g m h₁ h₂ ↦ by
      ext (n | n)
      · exact ConcreteCategory.congr_hom h₁ n
      · exact ConcreteCategory.congr_hom h₂ n
  refine ⟨c, (isConicalColimit_iff_isColimit_and_preservesLimit (Type 0) c).mpr ⟨⟨hcolim⟩,
    fun C ↦ ?_⟩⟩
  let hIso : eYoneda (Type 0) C ≅ yoneda.obj C :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl
  exact preservesLimit_of_natIso (pair ℤ ℤ).op hIso.symm

/-- Non-tautology of `IsConicalColimit`: the codiagonal cocone `(𝟙 ℤ, 𝟙 ℤ)` under `pair ℤ ℤ` is not
a `(Type 0)`-conical colimit cocone. -/
lemma exists_not_isConicalColimit_type :
    ∃ c : Cocone (pair (ℤ : Type 0) ℤ), ¬ IsConicalColimit (Type 0) c := by
  let c : BinaryCofan (ℤ : Type 0) ℤ := BinaryCofan.mk (𝟙 ℤ) (𝟙 ℤ)
  refine ⟨c, fun hc ↦ ?_⟩
  let s : BinaryCofan (ℤ : Type 0) ℤ := BinaryCofan.mk (↾fun n : ℤ ↦ n) (↾fun n : ℤ ↦ -n)
  have h₁ := ConcreteCategory.congr_hom (hc.isColimit.fac s ⟨WalkingPair.left⟩) (1 : ℤ)
  have h₂ := ConcreteCategory.congr_hom (hc.isColimit.fac s ⟨WalkingPair.right⟩) (1 : ℤ)
  dsimp [c, s] at h₁ h₂; omega

/-- Non-vacuity of `IsConicalKernelPair`: `(a, k) ↦ a` and `(a, k) ↦ a + 2 * k` on `ℤ × ℤ` form a
`(Type 0)`-conical kernel pair of `n ↦ n % 2` with distinct projections. -/
lemma exists_isConicalKernelPair_type :
    ∃ (π₁ π₂ : (ℤ × ℤ : Type 0) ⟶ ℤ) (m : (ℤ : Type 0) ⟶ ℤ),
      π₁ ≠ π₂ ∧ IsConicalKernelPair (Type 0) π₁ π₂ m := by
  let π₁ : (ℤ × ℤ : Type 0) ⟶ ℤ := ↾fun p ↦ p.1
  let π₂ : (ℤ × ℤ : Type 0) ⟶ ℤ := ↾fun p ↦ p.1 + 2 * p.2
  let m : (ℤ : Type 0) ⟶ ℤ := ↾fun n ↦ n % 2
  have hne : π₁ ≠ π₂ := fun h ↦ by
    have h01 : (0 : ℤ) = 0 + 2 * 1 := congrArg (fun f : (ℤ × ℤ : Type 0) ⟶ ℤ ↦ f (0, 1)) h
    omega
  have hw : π₁ ≫ m = π₂ ≫ m := by
    ext ⟨a, k⟩
    simp only [π₁, π₂, m, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]
    omega
  have hpb : IsPullback π₁ π₂ m m :=
    ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
      (fun s ↦ ↾fun t ↦ (s.fst t, (s.snd t - s.fst t) / 2))
      (fun _ ↦ rfl)
      (fun s ↦ by
        ext t
        have hcond := ConcreteCategory.congr_hom s.condition t
        simp only [m, π₂, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
          TypeCat.Fun.coe_mk] at hcond ⊢
        omega)
      (fun s l h₁ h₂ ↦ by
        ext t
        · simpa [π₁] using ConcreteCategory.congr_hom h₁ t
        · have hf₁ : (l t).1 = s.fst t := by simpa [π₁] using ConcreteCategory.congr_hom h₁ t
          have hf₂ : (l t).1 + 2 * (l t).2 = s.snd t := by
            simpa [π₂] using ConcreteCategory.congr_hom h₂ t
          simp only [TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
          omega)⟩⟩
  refine ⟨π₁, π₂, m, hne, fun A ↦ ?_⟩
  have : PreservesLimit (cospan m m) (eCoyoneda (Type 0) A) :=
    preservesLimit_of_natIso (cospan m m) (eCoyonedaTypeIsoIhom A).symm
  exact (eCoyoneda (Type 0) A).map_isPullback hpb

/-- Non-tautology of `IsConicalKernelPair`: `(𝟙 ℤ, 𝟙 ℤ)` is not a `(Type 0)`-conical kernel pair of
`n ↦ n % 2`. -/
lemma exists_not_isConicalKernelPair_type :
    ∃ π₁ π₂ m : (ℤ : Type 0) ⟶ ℤ, ¬ IsConicalKernelPair (Type 0) π₁ π₂ m := by
  obtain ⟨m, hm⟩ := exists_not_isEnrichedMono_type
  exact ⟨𝟙 ℤ, 𝟙 ℤ, m, fun hkp ↦ hm (IsEnrichedMono.of_isConicalKernelPair_eq hkp rfl)⟩

/-- Non-vacuity of `IsConicalPullback`: there exists a `(Type 0)`-conical pullback square on `ℤ`
with distinct projections. -/
lemma exists_isConicalPullback_type :
    ∃ (fst snd : (ℤ × ℤ : Type 0) ⟶ ℤ) (f g : (ℤ : Type 0) ⟶ ℤ),
      fst ≠ snd ∧ IsConicalPullback (Type 0) fst snd f g := by
  obtain ⟨π₁, π₂, m, hne, hkp⟩ := exists_isConicalKernelPair_type
  exact ⟨π₁, π₂, m, m, hne, hkp.isConicalPullback⟩

/-- Non-tautology of `IsConicalPullback`: there exists a square on `ℤ` that is not a
`(Type 0)`-conical pullback. -/
lemma exists_not_isConicalPullback_type :
    ∃ fst snd f g : (ℤ : Type 0) ⟶ ℤ, ¬ IsConicalPullback (Type 0) fst snd f g := by
  obtain ⟨π₁, π₂, m, hkp⟩ := exists_not_isConicalKernelPair_type
  exact ⟨π₁, π₂, m, m, fun hpb ↦ hkp hpb⟩

end TypeWitnesses

end CategoryTheory.Enriched
