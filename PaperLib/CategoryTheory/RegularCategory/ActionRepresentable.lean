module

public import PaperLib.CategoryTheory.RegularCategory.InternalAction
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-!
# Action Representability, Action Accessibility, and Weak Action Representability

This module develops Borceux--Janelidze--Kelly action representability, Bourn--Janelidze action
accessibility, Janelidze weak action representability, and Gray's amalgamation obstruction on the
canonical split-extension categories `SplitExtCat`, `SplitExtOverCat`, `SplExtObj`, and
`splExtFunctor` from `PaperLib.CategoryTheory.RegularCategory.InternalAction`, together with
concrete realizations for abelian categories (actor `0`) and `GrpCat` (actor `MulAut X` and
holomorph `X ⋊ MulAut X`).

## Main declarations
- `CategoryTheory.IsSubterminalObj`, `CategoryTheory.IsAccessibleObj`: subterminal (faithful) and
  accessible objects in a category.
- `CategoryTheory.SplitExtOverCat.map`, `CategoryTheory.SplExtObj.map`: functorial transport of
  fixed-kernel split extensions along zero- and kernel-preserving functors.
- `CategoryTheory.ActorRep`, `CategoryTheory.HasActorObj`, `CategoryTheory.IsActionRepresentable`,
  `CategoryTheory.hasActorObj_iff_exists_universal`, `CategoryTheory.hasActorObj_iff_hasTerminal`,
  `CategoryTheory.isActionRepresentable_iff_forall_hasTerminal`: actors and terminal extensions.
- `CategoryTheory.IsActionAccessible`, `CategoryTheory.WeakActorRep`,
  `CategoryTheory.WeakActorRep.IsActingHom`, `CategoryTheory.HasWeakActorObj`,
  `CategoryTheory.IsWeaklyActionRepresentable`: action accessibility and weak representability.
- `CategoryTheory.WeakActorRep.isSubterminalObj_of_mono_τ`,
  `CategoryTheory.WeakActorRep.isActingHom_of_comp_regularEpi`,
  `CategoryTheory.IsWeaklyActionRepresentable.isActionAccessible`: Janelidze's theorem.
- `CategoryTheory.HasAmalgam`, `CategoryTheory.not_hasWeakActorObj_of_not_hasAmalgam`,
  `CategoryTheory.ObjectProperty.not_isWeaklyActionRepresentable_of_not_hasAmalgam`: Gray's
  amalgamation obstruction.
- `CategoryTheory.actorRepOfPreadditive`, `CategoryTheory.isActionRepresentable_of_abelian`,
  `GrpCat.actorRep`, `GrpCat.isActionRepresentable`, `GrpCat.isTerminalHolomorphSplitExt`:
  abelian and group actors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite ZeroObject

namespace CategoryTheory
universe v u v₁ u₁ v₂ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

section SubterminalAndAccessible
variable {D : Type u} [Category.{v} D]

/-- An object `Y` of `D` is subterminal (or faithful) if every `X : D` admits at most one
morphism `X ⟶ Y`. -/
def IsSubterminalObj (Y : D) : Prop := ∀ X : D, Subsingleton (X ⟶ Y)

@[simp, grind =]
lemma isSubterminalObj_iff (Y : D) : IsSubterminalObj Y ↔ ∀ X : D, Subsingleton (X ⟶ Y) := Iff.rfl

/-- Any two parallel morphisms into a subterminal object coincide. -/
lemma IsSubterminalObj.hom_ext {Y : D} (hY : IsSubterminalObj Y) {X : D} (f g : X ⟶ Y) : f = g :=
  (hY X).elim f g

/-- Every terminal object in a category is subterminal. -/
lemma IsSubterminalObj.of_isTerminal {T : D} (hT : IsTerminal T) : IsSubterminalObj T :=
  fun _ ↦ ⟨fun f g ↦ hT.hom_ext f g⟩

/-- Subterminality is invariant under isomorphism. -/
lemma IsSubterminalObj.of_iso {Y₁ Y₂ : D} (e : Y₁ ≅ Y₂) (h : IsSubterminalObj Y₁) :
    IsSubterminalObj Y₂ := fun _ ↦
  ⟨fun f g ↦ by simpa [assoc] using (h.hom_ext (f ≫ e.inv) (g ≫ e.inv)) =≫ e.hom⟩

/-- An object `X` of `D` is accessible if it admits a morphism into some subterminal object. -/
def IsAccessibleObj (X : D) : Prop := ∃ Y : D, IsSubterminalObj Y ∧ Nonempty (X ⟶ Y)

@[simp, grind =]
lemma isAccessibleObj_iff (X : D) :
    IsAccessibleObj X ↔ ∃ Y : D, IsSubterminalObj Y ∧ Nonempty (X ⟶ Y) := Iff.rfl

/-- Every subterminal object is accessible via its identity morphism. -/
lemma IsSubterminalObj.isAccessibleObj {Y : D} (hY : IsSubterminalObj Y) : IsAccessibleObj Y :=
  ⟨Y, hY, ⟨𝟙 Y⟩⟩

/-- If `T : D` is terminal, then every object of `D` is accessible. -/
lemma IsAccessibleObj.of_isTerminal {T : D} (hT : IsTerminal T) (X : D) : IsAccessibleObj X :=
  ⟨T, .of_isTerminal hT, ⟨hT.from X⟩⟩

/-- In a category with a terminal object, every object is accessible. -/
lemma IsAccessibleObj.of_hasTerminal [HasTerminal D] (X : D) : IsAccessibleObj X :=
  .of_isTerminal terminalIsTerminal X

/-- Accessibility pulls back along morphisms. -/
lemma IsAccessibleObj.of_hom {X Y : D} (f : X ⟶ Y) (hY : IsAccessibleObj Y) : IsAccessibleObj X :=
  let ⟨Z, hZ, ⟨g⟩⟩ := hY; ⟨Z, hZ, ⟨f ≫ g⟩⟩

end SubterminalAndAccessible

section FunctorialSplitExtTransport
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Transport `E : SplitExtOverCat B X` along a zero- and kernel-preserving functor `J`. -/
noncomputable abbrev SplitExtOverCat.map {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D]
    (J : C ⥤ D) [J.PreservesZeroMorphisms] {B X : C} (E : SplitExtOverCat B X)
    [PreservesLimit (parallelPair E.α 0) J] : SplitExtOverCat (J.obj B) (J.obj X) :=
  let hc := isLimitOfPreserves J E.isKernel
  let mkCone {W : D} (u : W ⟶ J.obj E.A) (hu : u ≫ J.map E.α = 0) :
      Cone (parallelPair E.α 0 ⋙ J) :=
    ⟨W, ⟨fun j ↦ match j with | .zero => u | .one => 0, fun _ _ f ↦ by cases f <;> simp [hu]⟩⟩
  ⟨J.obj E.A, J.map E.k, J.map E.α, J.map E.β, by rw [← J.map_comp, E.w, J.map_zero],
    KernelFork.IsLimit.ofι (J.map E.k) (by rw [← J.map_comp, E.w, J.map_zero])
      (fun u hu ↦ hc.lift (mkCone u hu)) (fun u hu ↦ hc.fac (mkCone u hu) .zero)
      (fun u hu m hm ↦ hc.uniq (mkCone u hu) m fun j ↦ by
        cases j with
        | zero => exact hm
        | one => change m ≫ J.map (E.k ≫ E.α) = 0; rw [E.w, J.map_zero, comp_zero]),
    by rw [← J.map_comp, E.sec, J.map_id]⟩

namespace SplExtObj

/-- Functorial transport `SplExtObj B X → SplExtObj (J.obj B) (J.obj X)` along a functor
`J : C ⥤ D` preserving zero morphisms and kernels. -/
noncomputable def map {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D]
    (J : C ⥤ D) [J.PreservesZeroMorphisms]
    (hKer : ∀ ⦃A B : C⦄ (f : A ⟶ B), PreservesLimit (parallelPair f 0) J)
    {B X : C} : SplExtObj B X → SplExtObj (J.obj B) (J.obj X) :=
  @Quotient.lift _ _ (splitExtOverSetoid B X) (fun E ↦ let _ := hKer E.α; mk (E.map J))
    fun E₁ E₂ ⟨e⟩ ↦ by
      have := hKer E₁.α; have := hKer E₂.α
      have h1 : e.hom.θ ≫ e.inv.θ = 𝟙 E₁.A := congr_arg SplitExtOverCat.Hom.θ e.hom_inv_id
      have h2 : e.inv.θ ≫ e.hom.θ = 𝟙 E₂.A := congr_arg SplitExtOverCat.Hom.θ e.inv_hom_id
      exact mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk
        ⟨J.map e.hom.θ, J.map e.inv.θ, by rw [← J.map_comp, h1, J.map_id],
          by rw [← J.map_comp, h2, J.map_id]⟩
        (by dsimp; rw [← J.map_comp, e.hom.comm_k])
        (by dsimp; rw [← J.map_comp, e.hom.comm_α])
        (by dsimp; rw [← J.map_comp, e.hom.comm_β])⟩

@[simp, grind =]
lemma map_mk {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D]
    (J : C ⥤ D) [J.PreservesZeroMorphisms]
    (hKer : ∀ ⦃A B : C⦄ (f : A ⟶ B), PreservesLimit (parallelPair f 0) J)
    {B X : C} (E : SplitExtOverCat B X) :
    map J hKer (mk E) = let _ := hKer E.α; mk (E.map J) := rfl

/-- A fully faithful zero- and kernel-preserving functor induces an injective map on split
extension classes. -/
lemma map_injective {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D]
    (J : C ⥤ D) [J.Full] [J.Faithful] [J.PreservesZeroMorphisms]
    (hKer : ∀ ⦃A B : C⦄ (f : A ⟶ B), PreservesLimit (parallelPair f 0) J)
    {B X : C} : Function.Injective (map J hKer (B := B) (X := X)) := fun x₁ x₂ h ↦ by
  induction x₁ using ind with | h E₁ =>
  induction x₂ using ind with | h E₂ =>
  have := hKer E₁.α; have := hKer E₂.α
  obtain ⟨e⟩ := mk_eq_mk_iff.mp h
  have : IsIso e.hom.θ := ⟨⟨e.inv.θ, congr_arg SplitExtOverCat.Hom.θ e.hom_inv_id,
    congr_arg SplitExtOverCat.Hom.θ e.inv_hom_id⟩⟩
  let eA : E₁.A ≅ E₂.A := J.preimageIso (asIso e.hom.θ)
  have heA : J.map eA.hom = e.hom.θ := J.map_preimage e.hom.θ
  exact mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk eA
    (J.map_injective (by rw [J.map_comp, heA]; exact e.hom.comm_k))
    (J.map_injective (by rw [J.map_comp, heA]; exact e.hom.comm_α))
    (J.map_injective (by rw [J.map_comp, heA]; exact e.hom.comm_β))⟩

/-- A zero-, kernel-, and pullback-preserving functor commutes with pullback change of base on
`SplExtObj`. -/
lemma map_pullbackMap [HasPullbacks C] {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D]
    [HasPullbacks D] (J : C ⥤ D) [J.PreservesZeroMorphisms]
    [PreservesLimitsOfShape WalkingCospan J]
    (hKer : ∀ ⦃A B : C⦄ (f : A ⟶ B), PreservesLimit (parallelPair f 0) J)
    {B' B X : C} (f : B' ⟶ B) (x : SplExtObj B X) :
    map J hKer (pullbackMap f X x) = pullbackMap (J.map f) (J.obj X) (map J hKer x) := by
  induction x using ind with | h E =>
  have := hKer E.α; have := hKer (SplitExtOverCat.pullbackObj f E).α
  rw [pullbackMap_mk, map_mk, map_mk, pullbackMap_mk, mk_eq_mk_iff]
  have sq₁ := (IsPullback.of_hasPullback E.α f).map J
  have sq₂ := IsPullback.of_hasPullback (J.map E.α) (J.map f)
  exact ⟨SplitExtOverCat.isoMk ⟨sq₂.lift _ _ sq₁.w, sq₁.lift _ _ sq₂.w,
      sq₁.hom_ext (by simp) (by simp), sq₂.hom_ext (by simp) (by simp)⟩
    (pullback.hom_ext
      (by rw [assoc, sq₂.lift_fst, ← J.map_comp, pullback.lift_fst, pullback.lift_fst])
      (by rw [assoc, sq₂.lift_snd, ← J.map_comp, pullback.lift_snd, J.map_zero, pullback.lift_snd]))
    (sq₂.lift_snd _ _ sq₁.w)
    (pullback.hom_ext
      (by rw [assoc, sq₂.lift_fst, ← J.map_comp, pullback.lift_fst, J.map_comp, pullback.lift_fst])
      (by rw [assoc, sq₂.lift_snd, ← J.map_comp, pullback.lift_snd, J.map_id, pullback.lift_snd]))⟩

end SplExtObj
end FunctorialSplitExtTransport

section ActionRepresentability
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C]

/-- An actor representation of `X : C` consists of an actor object `actor : C` and a natural
bijection `SplExtObj B X ≃ (B ⟶ actor)` compatible with pullback change of base. -/
structure ActorRep (X : C) where
  /-- The actor object $[X]$ representing split extensions with kernel `X`. -/
  actor : C
  /-- Natural bijection $\mathrm{SplExt}(B, X) \simeq \mathrm{Hom}_C(B, [X])$. -/
  equiv : ∀ B : C, SplExtObj B X ≃ (B ⟶ actor)
  /-- Naturality with respect to pullback change of base along `f : B' ⟶ B`. -/
  equiv_pullback : ∀ {B' B : C} (f : B' ⟶ B) (x : SplExtObj B X),
    equiv B' (SplExtObj.pullbackMap f X x) = f ≫ equiv B x

attribute [simp] ActorRep.equiv_pullback

namespace ActorRep

/-- An `ActorRep X` yields a natural isomorphism `splExtFunctor X ≅ yoneda.obj R.actor ⋙
uliftFunctor`. -/
noncomputable def toNatIso {X : C} (R : ActorRep X) :
    splExtFunctor X ≅ yoneda.obj R.actor ⋙ uliftFunctor.{u, v} :=
  NatIso.ofComponents
    (fun B ↦ ⟨TypeCat.ofHom (fun x ↦ ULift.up (R.equiv (unop B) x)),
      TypeCat.ofHom (fun y ↦ (R.equiv (unop B)).symm y.down),
      by ext x; exact (R.equiv (unop B)).symm_apply_apply x,
      by ext ⟨y⟩; exact congr_arg ULift.up ((R.equiv (unop B)).apply_symm_apply y)⟩)
    (fun f ↦ by ext x; exact congr_arg ULift.up (R.equiv_pullback f.unop x))

/-- The universal split-extension class over `R.actor` corresponding to `𝟙 R.actor`. -/
noncomputable def universalClass {X : C} (R : ActorRep X) : SplExtObj R.actor X :=
  (R.equiv R.actor).symm (𝟙 R.actor)

@[simp]
lemma equiv_universalClass {X : C} (R : ActorRep X) :
    R.equiv R.actor R.universalClass = 𝟙 R.actor :=
  (R.equiv R.actor).apply_symm_apply (𝟙 R.actor)

/-- A chosen representative split extension over `R.actor` for `R.universalClass`. -/
noncomputable abbrev universalExt {X : C} (R : ActorRep X) : SplitExtCat X :=
  (Quotient.out R.universalClass).toSplitExtCat

@[simp]
lemma ofSplitExtCat_universalExt {X : C} (R : ActorRep X) :
    SplExtObj.ofSplitExtCat R.universalExt = R.universalClass :=
  Quotient.out_eq R.universalClass

/-- Every `E : SplitExtCat X` admits a morphism `φ : E ⟶ R.universalExt` over
`R.equiv E.B (SplExtObj.ofSplitExtCat E)`. -/
lemma exists_hom_to_universalExt {X : C} (R : ActorRep X) (E : SplitExtCat X) :
    ∃ φ : E ⟶ R.universalExt, φ.g = R.equiv E.B (SplExtObj.ofSplitExtCat E) := by
  let b : E.B ⟶ R.actor := R.equiv E.B (SplExtObj.ofSplitExtCat E)
  obtain ⟨e⟩ := SplExtObj.mk_eq_mk_iff.mp ((R.equiv E.B).injective (by
    have hout : SplExtObj.mk (Quotient.out R.universalClass) = R.universalClass :=
      Quotient.out_eq R.universalClass
    rw [R.equiv_pullback, hout, R.equiv_universalClass, comp_id]) :
    SplExtObj.ofSplitExtCat E =
      SplExtObj.pullbackMap b X (SplExtObj.mk (Quotient.out R.universalClass)))
  exact ⟨e.hom.toSplitExtCatHom ≫
    SplitExtOverCat.pullbackToSplitExtCatHom b (Quotient.out R.universalClass), id_comp b⟩

/-- In a pointed-protomodular category with pullbacks and equalizers, `R.universalExt` is a
terminal object of `SplitExtCat X`. -/
noncomputable def isTerminalUniversalExt [HasEqualizers C] (hC : IsProtomodular C)
    {X : C} (R : ActorRep X) : IsTerminal R.universalExt :=
  IsTerminal.ofUniqueHom (fun E ↦ (R.exists_hom_to_universalExt E).choose) fun E φ ↦
    SplitExtCat.Hom.ext_of_isProtomodular hC <| by
      have h1 : SplExtObj.ofSplitExtCat E =
          SplExtObj.pullbackMap φ.g X R.universalClass := by
        rw [← R.ofSplitExtCat_universalExt]
        exact (SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hC
          (Quotient.out R.universalClass) φ.g).mpr ⟨φ, rfl⟩
      exact (by rw [h1, R.equiv_pullback, R.equiv_universalClass, comp_id] :
        φ.g = R.equiv E.B (SplExtObj.ofSplitExtCat E)).trans
        (R.exists_hom_to_universalExt E).choose_spec.symm

end ActorRep

/-- An object `X : C` admits an actor if `splExtFunctor X` is representable. -/
def HasActorObj (X : C) : Prop := Nonempty (ActorRep X)

@[simp, grind =]
lemma hasActorObj_iff (X : C) : HasActorObj X ↔ Nonempty (ActorRep X) := Iff.rfl

variable (C) in
/-- A category `C` with zero morphisms and pullbacks is action representable if every object
admits an actor. -/
def IsActionRepresentable : Prop := ∀ X : C, HasActorObj X

@[simp, grind =]
lemma isActionRepresentable_iff : IsActionRepresentable C ↔ ∀ X : C, HasActorObj X := Iff.rfl

/-- **Borceux--Janelidze--Kelly universal-property characterization of actors**: in a
pointed-protomodular category with pullbacks, `X : C` admits an actor if and only if there exists
`T : SplitExtCat X` such that every `E : SplitExtCat X` admits a unique base morphism
`b : E.B ⟶ T.B` lifting to a morphism `E ⟶ T` in `SplitExtCat X`. -/
theorem hasActorObj_iff_exists_universal (hC : IsProtomodular C) (X : C) :
    HasActorObj X ↔
      ∃ T : SplitExtCat X, ∀ E : SplitExtCat X,
        ∃! b : E.B ⟶ T.B, ∃ θ : E.A ⟶ T.A,
          E.k ≫ θ = T.k ∧ θ ≫ T.α = E.α ≫ b ∧ b ≫ T.β = E.β ≫ θ := by
  refine ⟨fun ⟨R⟩ ↦ ⟨R.universalExt, fun E ↦ ?_⟩, fun ⟨T, hT⟩ ↦ ?_⟩
  · obtain ⟨φ₀, hφ₀⟩ := R.exists_hom_to_universalExt E
    refine ⟨φ₀.g, ⟨φ₀.θ, φ₀.comm_k, φ₀.comm_α, φ₀.comm_β⟩, fun b ⟨θ, hk, hα, hβ⟩ ↦ ?_⟩
    have hcls : SplExtObj.ofSplitExtCat E =
        SplExtObj.pullbackMap b X R.universalClass := by
      rw [← R.ofSplitExtCat_universalExt]
      exact (SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hC
        (Quotient.out R.universalClass) b).mpr ⟨⟨θ, b, hk, hα, hβ⟩, rfl⟩
    exact (by rw [hcls, R.equiv_pullback, R.equiv_universalClass, comp_id] :
      b = R.equiv E.B (SplExtObj.ofSplitExtCat E)).trans hφ₀.symm
  · have hExist (E : SplitExtCat X) : ∃ b : E.B ⟶ T.B, ∃ φ : E ⟶ T, φ.g = b :=
      let ⟨b, ⟨θ, hk, hα, hβ⟩, _⟩ := hT E; ⟨b, ⟨θ, b, hk, hα, hβ⟩, rfl⟩
    have hUniq {E : SplitExtCat X} {φ₁ φ₂ : E ⟶ T} : φ₁.g = φ₂.g :=
      let ⟨_, _, hU⟩ := hT E
      (hU φ₁.g ⟨φ₁.θ, φ₁.comm_k, φ₁.comm_α, φ₁.comm_β⟩).trans
        (hU φ₂.g ⟨φ₂.θ, φ₂.comm_k, φ₂.comm_α, φ₂.comm_β⟩).symm
    let toB {B : C} (E : SplitExtOverCat B X) : B ⟶ T.B := (hExist E.toSplitExtCat).choose
    have htoB_hom {B : C} (E : SplitExtOverCat B X) :
        ∃ φ : E.toSplitExtCat ⟶ T, φ.g = toB E := (hExist E.toSplitExtCat).choose_spec
    have htoB_eq {B : C} {E : SplitExtOverCat B X} (φ : E.toSplitExtCat ⟶ T) :
        toB E = φ.g := let ⟨_, hφ₀⟩ := htoB_hom E; hφ₀.symm.trans hUniq
    refine ⟨⟨T.B, fun B ↦ ⟨@Quotient.lift _ _ (splitExtOverSetoid B X) toB fun _ E₂ ⟨e⟩ ↦ by
        obtain ⟨φ₂, hφ₂⟩ := htoB_hom E₂; simpa [hφ₂] using htoB_eq (e.hom.toSplitExtCatHom ≫ φ₂),
      fun b ↦ SplExtObj.pullbackMap b X (SplExtObj.ofSplitExtCat T),
      fun x ↦ SplExtObj.ind (fun E ↦ by
        obtain ⟨φ, hφ⟩ := htoB_hom E
        exact ((SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hC
          (SplitExtOverCat.ofSplitExtCat T) (toB E)).mpr ⟨φ, hφ⟩).symm) x,
      fun b ↦ htoB_eq (SplitExtOverCat.pullbackToSplitExtCatHom b
        (SplitExtOverCat.ofSplitExtCat T))⟩,
      fun f x ↦ SplExtObj.ind (fun E ↦ by
        obtain ⟨φ, hφ⟩ := htoB_hom E
        change toB (SplitExtOverCat.pullbackObj f E) = f ≫ toB E
        rw [htoB_eq (SplitExtOverCat.pullbackToSplitExtCatHom f E ≫ φ)]; simp [hφ]) x⟩⟩

/-- **Borceux--Janelidze--Kelly Terminal-Object Theorem**: in a pointed-protomodular category with
pullbacks and equalizers, `X : C` admits an actor if and only if `SplitExtCat X` has a terminal
object. -/
theorem hasActorObj_iff_hasTerminal [HasEqualizers C] (hC : IsProtomodular C) (X : C) :
    HasActorObj X ↔ HasTerminal (SplitExtCat X) := by
  refine ⟨fun ⟨R⟩ ↦ R.isTerminalUniversalExt hC |>.hasTerminal, fun _ ↦ ?_⟩
  rw [hasActorObj_iff_exists_universal hC]
  refine ⟨⊤_ SplitExtCat X, fun E ↦ ?_⟩
  let φ₀ : E ⟶ ⊤_ SplitExtCat X := terminal.from E
  exact ⟨φ₀.g, ⟨φ₀.θ, φ₀.comm_k, φ₀.comm_α, φ₀.comm_β⟩, fun b ⟨θ, hk, hα, hβ⟩ ↦
    congr_arg SplitExtCat.Hom.g
      (terminal.hom_ext (⟨θ, b, hk, hα, hβ⟩ : E ⟶ ⊤_ SplitExtCat X) φ₀)⟩

/-- In a pointed-protomodular category with pullbacks and equalizers, `C` is action representable
if and only if `SplitExtCat X` has a terminal object for every `X : C`. -/
theorem isActionRepresentable_iff_forall_hasTerminal [HasEqualizers C] (hC : IsProtomodular C) :
    IsActionRepresentable C ↔ ∀ X : C, HasTerminal (SplitExtCat X) :=
  forall_congr' (hasActorObj_iff_hasTerminal hC)

end ActionRepresentability

section ActionAccessibilityAndWeakRepresentability
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

variable (C) in
/-- A category `C` with zero morphisms is action accessible if every object of `SplitExtCat X`
is accessible for every `X : C`. -/
def IsActionAccessible : Prop := ∀ (X : C) (E : SplitExtCat X), IsAccessibleObj E

@[simp, grind =]
lemma isActionAccessible_iff :
    IsActionAccessible C ↔ ∀ (X : C) (E : SplitExtCat X), IsAccessibleObj E := Iff.rfl

/-- Every action representable pointed-protomodular category with pullbacks and equalizers is
action accessible. -/
theorem IsActionRepresentable.isActionAccessible [HasPullbacks C] [HasEqualizers C]
    (hC : IsProtomodular C) (hAR : IsActionRepresentable C) : IsActionAccessible C := fun X E ↦ by
  have : HasTerminal (SplitExtCat X) := (hasActorObj_iff_hasTerminal hC X).mp (hAR X)
  exact IsAccessibleObj.of_hasTerminal E

variable [HasPullbacks C]

/-- A weak representation `(T, τ)` of `splExtFunctor X` consists of a natural monomorphism
`τ : SplExtObj B X → (B ⟶ T)` compatible with pullback change of base. -/
structure WeakActorRep (X T : C) where
  /-- Component injections $\tau_B : \mathrm{SplExt}(B, X) \hookrightarrow \mathrm{Hom}_C(B, T)$. -/
  τ : ∀ B : C, SplExtObj B X → (B ⟶ T)
  /-- Each component $\tau_B$ is injective. -/
  τ_injective : ∀ B : C, Function.Injective (τ B)
  /-- Naturality with respect to pullback change of base along `f : B' ⟶ B`. -/
  τ_pullback : ∀ {B' B : C} (f : B' ⟶ B) (x : SplExtObj B X),
    τ B' (SplExtObj.pullbackMap f X x) = f ≫ τ B x

attribute [simp] WeakActorRep.τ_pullback

namespace WeakActorRep

/-- A morphism `φ : B ⟶ T` is an acting morphism for `W : WeakActorRep X T` if it lies in the
image of `W.τ B`. -/
def IsActingHom {X T B : C} (W : WeakActorRep X T) (φ : B ⟶ T) : Prop :=
  ∃ x : SplExtObj B X, W.τ B x = φ

@[simp, grind =]
lemma isActingHom_iff {X T B : C} (W : WeakActorRep X T) (φ : B ⟶ T) :
    W.IsActingHom φ ↔ ∃ x : SplExtObj B X, W.τ B x = φ := Iff.rfl

/-- Postcomposing a weak representation with a monomorphism yields another weak representation. -/
def postComp {X T T' : C} (W : WeakActorRep X T) (i : T ⟶ T') [Mono i] : WeakActorRep X T' :=
  ⟨fun B x ↦ W.τ B x ≫ i, fun B _ _ h ↦ W.τ_injective B ((cancel_mono i).mp h),
    fun f x ↦ by rw [W.τ_pullback, assoc]⟩

@[simp, grind =]
lemma postComp_τ {X T T' : C} (W : WeakActorRep X T) (i : T ⟶ T') [Mono i]
    (B : C) (x : SplExtObj B X) : (W.postComp i).τ B x = W.τ B x ≫ i := rfl

/-- In a pointed-protomodular category with pullbacks, any morphism `φ : E₁ ⟶ E₂` in
`SplitExtCat X` satisfies `τ(E₁) = φ.g ≫ τ(E₂)`. -/
lemma τ_eq_comp_of_hom (hC : IsProtomodular C) {X T : C} (W : WeakActorRep X T)
    {E₁ E₂ : SplitExtCat X} (φ : E₁ ⟶ E₂) :
    W.τ E₁.B (SplExtObj.ofSplitExtCat E₁) =
      φ.g ≫ W.τ E₂.B (SplExtObj.ofSplitExtCat E₂) := by
  rw [(SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hC
    (SplitExtOverCat.ofSplitExtCat E₂) φ.g).mpr ⟨φ, rfl⟩, W.τ_pullback]; rfl

end WeakActorRep

/-- Every actor representation `R : ActorRep X` defines a weak representation over `R.actor`. -/
def ActorRep.toWeakActorRep {X : C} (R : ActorRep X) : WeakActorRep X R.actor :=
  ⟨fun B ↦ R.equiv B, fun B ↦ (R.equiv B).injective, R.equiv_pullback⟩

@[simp, grind =]
lemma ActorRep.toWeakActorRep_τ {X : C} (R : ActorRep X) (B : C) (x : SplExtObj B X) :
    R.toWeakActorRep.τ B x = R.equiv B x := rfl

/-- For an actor representation, every morphism into `R.actor` is an acting morphism. -/
lemma ActorRep.toWeakActorRep_isActingHom {X B : C} (R : ActorRep X) (φ : B ⟶ R.actor) :
    R.toWeakActorRep.IsActingHom φ := ⟨(R.equiv B).symm φ, (R.equiv B).apply_symm_apply φ⟩

/-- An object `X : C` admits a weak representation if there exists `T` with `WeakActorRep X T`. -/
def HasWeakActorObj (X : C) : Prop := ∃ T : C, Nonempty (WeakActorRep X T)

@[simp, grind =]
lemma hasWeakActorObj_iff (X : C) : HasWeakActorObj X ↔ ∃ T : C, Nonempty (WeakActorRep X T) :=
  Iff.rfl

variable (C) in
/-- A category `C` with zero morphisms and pullbacks is weakly action representable if every
object admits a weak representation. -/
def IsWeaklyActionRepresentable : Prop := ∀ X : C, HasWeakActorObj X

@[simp, grind =]
lemma isWeaklyActionRepresentable_iff :
    IsWeaklyActionRepresentable C ↔ ∀ X : C, HasWeakActorObj X := Iff.rfl

/-- Every action representable category is weakly action representable. -/
lemma IsActionRepresentable.isWeaklyActionRepresentable (hAR : IsActionRepresentable C) :
    IsWeaklyActionRepresentable C := fun X ↦ let ⟨R⟩ := hAR X; ⟨R.actor, ⟨R.toWeakActorRep⟩⟩

end ActionAccessibilityAndWeakRepresentability

section JanelidzeWRAImpliesAA
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C]

/-- If the acting morphism of `E : SplitExtCat X` is a monomorphism, then `E` is subterminal
(faithful) in `SplitExtCat X`. -/
lemma WeakActorRep.isSubterminalObj_of_mono_τ [HasEqualizers C] (hC : IsProtomodular C)
    {X T : C} (W : WeakActorRep X T) (E : SplitExtCat X)
    [Mono (W.τ E.B (SplExtObj.ofSplitExtCat E))] : IsSubterminalObj E := fun _ ↦ ⟨fun φ₁ φ₂ ↦
  SplitExtCat.Hom.ext_of_isProtomodular hC
    ((cancel_mono (W.τ E.B (SplExtObj.ofSplitExtCat E))).mp
      ((W.τ_eq_comp_of_hom hC φ₁).symm.trans (W.τ_eq_comp_of_hom hC φ₂)))⟩

private lemma descent_isInternalEqRel [HasEqualizers C] (hProt : IsProtomodular C)
    {B B' X : C} (f : B ⟶ B') (E : SplitExtOverCat B X)
    (e : SplitExtOverCat.pullbackObj (pullback.fst f f) E ≅
      SplitExtOverCat.pullbackObj (pullback.snd f f) E) :
    IsInternalEqRel (pullback.fst E.α (pullback.fst f f))
      (e.hom.θ ≫ pullback.fst E.α (pullback.snd f f)) := by
  let p₁ := pullback.fst f f; let p₂ := pullback.snd f f
  let E₁ := SplitExtOverCat.pullbackObj p₁ E
  let φ₁ : E₁.toSplitExtCat ⟶ E.toSplitExtCat :=
    SplitExtOverCat.pullbackToSplitExtCatHom p₁ E
  let φ₂ : E₁.toSplitExtCat ⟶ E.toSplitExtCat :=
    e.hom.toSplitExtCatHom ≫ SplitExtOverCat.pullbackToSplitExtCatHom p₂ E
  have hφ₂_g : φ₂.g = p₂ := id_comp p₂
  let δB : B ⟶ pullback f f := pullback.lift (𝟙 B) (𝟙 B) rfl
  let d := SplitExtCat.pullbackLift (𝟙 E.toSplitExtCat) p₁ δB (by simp [δB, p₁])
  have hd_φ₂ : d ≫ φ₂ = 𝟙 E.toSplitExtCat := SplitExtCat.Hom.ext_of_isProtomodular hProt
    (by change δB ≫ φ₂.g = 𝟙 B; rw [hφ₂_g]; exact pullback.lift_snd _ _ _)
  let σB : pullback f f ⟶ pullback f f := pullback.lift p₂ p₁ pullback.condition.symm
  let s := SplitExtCat.pullbackLift φ₂ p₁ σB
    (by rw [hφ₂_g]; exact (pullback.lift_fst _ _ _).symm)
  have hs_φ₂ : s ≫ φ₂ = φ₁ := SplitExtCat.Hom.ext_of_isProtomodular hProt
    (by change σB ≫ φ₂.g = p₁; rw [hφ₂_g]; exact pullback.lift_snd _ _ _)
  have hr₂ : (e.hom.θ ≫ pullback.fst E.α p₂) ≫ E.α = pullback.snd E.α p₁ ≫ p₂ := by
    rw [assoc, pullback.condition, ← assoc, e.hom.comm_α]
  rw [isInternalEqRel_iff]
  refine ⟨fun W u v h₁ h₂ ↦ pullback.hom_ext h₁ (pullback.hom_ext
      (by rw [assoc, ← pullback.condition, ← assoc, h₁, assoc, pullback.condition, assoc])
      (by rw [assoc, ← hr₂, ← assoc, h₂, assoc, hr₂, assoc])),
    ⟨d.θ, congr_arg SplitExtCat.Hom.θ
      (SplitExtCat.pullbackLift_comp_pullbackHom (𝟙 E.toSplitExtCat) p₁ δB _),
      congr_arg SplitExtCat.Hom.θ hd_φ₂⟩,
    ⟨s.θ, congr_arg SplitExtCat.Hom.θ
      (SplitExtCat.pullbackLift_comp_pullbackHom φ₂ p₁ σB _),
      congr_arg SplitExtCat.Hom.θ hs_φ₂⟩, fun W a b hab ↦ ?_⟩
  let E₂ := E₁.toSplitExtCat.pullbackAlong (pullback.fst p₂ p₁)
  let u₁ : E₂ ⟶ E₁.toSplitExtCat := E₁.toSplitExtCat.pullbackHom (pullback.fst p₂ p₁)
  let u₂ := SplitExtCat.pullbackLift (u₁ ≫ φ₂) p₁ (pullback.snd p₂ p₁)
    (by change pullback.fst p₂ p₁ ≫ φ₂.g = _; rw [hφ₂_g]; exact pullback.condition)
  have hu₂_φ₁ : u₂ ≫ φ₁ = u₁ ≫ φ₂ :=
    SplitExtCat.pullbackLift_comp_pullbackHom (u₁ ≫ φ₂) p₁ (pullback.snd p₂ p₁) _
  let tK : pullback p₂ p₁ ⟶ pullback f f :=
    pullback.lift (pullback.fst p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₂) (by
      rw [assoc, pullback.condition, ← assoc, pullback.condition, assoc, pullback.condition, assoc])
  let v := SplitExtCat.pullbackLift (u₁ ≫ φ₁) p₁ tK
    (by change pullback.fst p₂ p₁ ≫ p₁ = _; exact (pullback.lift_fst _ _ _).symm)
  have hv₁ : v.θ ≫ φ₁.θ = u₁.θ ≫ φ₁.θ :=
    congr_arg SplitExtCat.Hom.θ (SplitExtCat.pullbackLift_comp_pullbackHom (u₁ ≫ φ₁) p₁ tK _)
  have hv_φ₂ : v ≫ φ₂ = u₂ ≫ φ₂ := SplitExtCat.Hom.ext_of_isProtomodular hProt
    (by change tK ≫ φ₂.g = pullback.snd p₂ p₁ ≫ φ₂.g; rw [hφ₂_g]; exact pullback.lift_snd _ _ _)
  have hv₂ : v.θ ≫ φ₂.θ = u₂.θ ≫ φ₂.θ := congr_arg SplitExtCat.Hom.θ hv_φ₂
  let wK : W ⟶ pullback p₂ p₁ := pullback.lift (a ≫ pullback.snd E.α p₁) (b ≫ pullback.snd E.α p₁)
    (by rw [assoc, ← hr₂, ← assoc, hab, assoc, pullback.condition, assoc])
  let w : W ⟶ E₂.A := pullback.lift a wK (pullback.lift_fst _ _ _).symm
  have hw_u₁ : w ≫ u₁.θ = a := pullback.lift_fst _ _ _
  have hu₂θ : u₂.θ ≫ φ₁.θ = u₁.θ ≫ φ₂.θ := congr_arg SplitExtCat.Hom.θ hu₂_φ₁
  have hw_u₂ : w ≫ u₂.θ = b := pullback.hom_ext
    ((Category.assoc w u₂.θ φ₁.θ).trans ((w ≫= hu₂θ).trans
      ((Category.assoc w u₁.θ φ₂.θ).symm.trans ((hw_u₁ =≫ φ₂.θ).trans hab))))
    ((Category.assoc w u₂.θ (pullback.snd E.α p₁)).trans
      ((w ≫= u₂.comm_α).trans ((Category.assoc w _ (pullback.snd p₂ p₁)).symm.trans
        (((pullback.lift_snd a wK _) =≫ _).trans (pullback.lift_snd _ _ _)))))
  exact ⟨w ≫ v.θ,
    (Category.assoc w v.θ φ₁.θ).trans ((w ≫= hv₁).trans
      ((Category.assoc w u₁.θ φ₁.θ).symm.trans (hw_u₁ =≫ φ₁.θ))),
    (Category.assoc w v.θ φ₂.θ).trans ((w ≫= hv₂).trans
      ((Category.assoc w u₂.θ φ₂.θ).symm.trans (hw_u₂ =≫ φ₂.θ)))⟩

/-- In a pointed-protomodular Barr-exact category, if `f : B ⟶ B'` is a regular epimorphism and
`W.τ B x = f ≫ φ'`, then there exists `x' : SplExtObj B' X` with `W.τ B' x' = φ'` and
`SplExtObj.pullbackMap f X x' = x`. -/
theorem WeakActorRep.exists_pullback_eq_of_comp_regularEpi (hProt : IsProtomodular C)
    (hBarr : IsBarrExact C) {X T B B' : C} (W : WeakActorRep X T) (f : B ⟶ B') [IsRegularEpi f]
    (φ' : B' ⟶ T) {x : SplExtObj B X} (hx : W.τ B x = f ≫ φ') :
    ∃ x' : SplExtObj B' X, W.τ B' x' = φ' ∧ SplExtObj.pullbackMap f X x' = x := by
  have : Regular C := hBarr.regular
  induction x using SplExtObj.ind with | h E =>
  let p₁ := pullback.fst f f; let p₂ := pullback.snd f f
  obtain ⟨e⟩ := SplExtObj.mk_eq_mk_iff.mp (W.τ_injective _ (by
    rw [W.τ_pullback, W.τ_pullback, hx, ← assoc, pullback.condition, assoc]) :
    SplExtObj.pullbackMap p₁ X (SplExtObj.mk E) =
      SplExtObj.pullbackMap p₂ X (SplExtObj.mk E))
  let r₁ : pullback E.α p₁ ⟶ E.A := pullback.fst E.α p₁
  let r₂ : pullback E.α p₁ ⟶ E.A := e.hom.θ ≫ pullback.fst E.α p₂
  let q := pullback.snd E.α p₁
  have hr₁_α : r₁ ≫ E.α = q ≫ p₁ := pullback.condition
  have hr₂_α : r₂ ≫ E.α = q ≫ p₂ := by
    dsimp [r₂, q]; rw [assoc, pullback.condition, ← assoc, e.hom.comm_α]
  have hRel : IsInternalEqRel r₁ r₂ := descent_isInternalEqRel hProt f E e
  obtain ⟨_, g₀, hkp₀⟩ := hBarr.exists_isKernelPair hRel
  have : HasCoequalizer r₁ r₂ := Regular.hasCoequalizer_of_isKernelPair hkp₀
  let π : E.A ⟶ coequalizer r₁ r₂ := coequalizer.π r₁ r₂
  have : IsRegularEpi π := ⟨⟨coequalizerRegular r₁ r₂⟩⟩
  have hkp_π : IsKernelPair π r₁ r₂ := by
    rw [← coequalizer.π_desc g₀ hkp₀.w] at hkp₀; exact hkp₀.cancel_right (coequalizer.condition _ _)
  let α' : coequalizer r₁ r₂ ⟶ B' := coequalizer.desc (E.α ≫ f)
    (by rw [← assoc, hr₁_α, ← assoc, hr₂_α, assoc, assoc, pullback.condition])
  have hπα' : π ≫ α' = E.α ≫ f := coequalizer.π_desc _ _
  let hc_f : IsColimit (Cofork.ofπ f (pullback.condition (f := f) (g := f))) :=
    (effectiveEpiStructOfRegularEpi (IsRegularEpi.getStruct f)).isColimitCoforkOfIsPullback
      (IsKernelPair.of_hasPullback f)
  let β' : B' ⟶ coequalizer r₁ r₂ := hc_f.desc (Cofork.ofπ (E.β ≫ π) (by
    have hr₁_β : (SplitExtOverCat.pullbackObj p₁ E).β ≫ r₁ = p₁ ≫ E.β := pullback.lift_fst _ _ _
    have hr₂_β : (SplitExtOverCat.pullbackObj p₁ E).β ≫ r₂ = p₂ ≫ E.β := by
      dsimp [r₂]; rw [← assoc, e.hom.comm_β, pullback.lift_fst]
    rw [← assoc, ← hr₁_β, ← assoc, ← hr₂_β, assoc, assoc, coequalizer.condition]))
  have hfβ' : f ≫ β' = E.β ≫ π := Cofork.IsColimit.π_desc hc_f
  have : Epi f := (IsRegularEpi.getStruct f).epi
  let h : E.A ⟶ pullback α' f := pullback.lift π E.α hπα'
  have : Mono h := ⟨fun u v huv ↦ by
    obtain ⟨w, hw₁, hw₂⟩ := hkp_π.lift' u v (by simpa [h] using huv =≫ pullback.fst α' f)
    have hα : u ≫ E.α = v ≫ E.α := by simpa [h] using huv =≫ pullback.snd α' f
    obtain ⟨δ, hδ₁, hδ₂⟩ := hRel.refl
    have hw_eq : w = u ≫ δ := pullback.hom_ext (by rw [hw₁, assoc, hδ₁, comp_id])
      (pullback.hom_ext
        (calc (w ≫ q) ≫ p₁ = w ≫ r₁ ≫ E.α := by rw [assoc, ← hr₁_α]
          _ = u ≫ E.α := by rw [← assoc, hw₁]
          _ = (u ≫ δ) ≫ r₁ ≫ E.α := by rw [assoc, ← assoc δ, hδ₁, id_comp]
          _ = ((u ≫ δ) ≫ q) ≫ p₁ := by rw [hr₁_α, ← assoc])
        (calc (w ≫ q) ≫ p₂ = w ≫ r₂ ≫ E.α := by rw [assoc, ← hr₂_α]
          _ = u ≫ E.α := by rw [← assoc, hw₂, hα]
          _ = (u ≫ δ) ≫ r₂ ≫ E.α := by rw [assoc, ← assoc δ, hδ₂, id_comp]
          _ = ((u ≫ δ) ≫ q) ≫ p₂ := by rw [hr₂_α, ← assoc]))
    rw [← hw₂, hw_eq, assoc, hδ₂, comp_id]⟩
  have : StrongEpi h := by
    let t₁ := pullback.fst π (pullback.fst α' f); let t₂ := pullback.snd π (pullback.fst α' f)
    have : IsRegularEpi t₂ := inferInstance
    let z : pullback π (pullback.fst α' f) ⟶ pullback f f :=
      pullback.lift (t₁ ≫ E.α) (t₂ ≫ pullback.snd α' f)
        (by rw [assoc, ← hπα', ← assoc, pullback.condition, assoc, pullback.condition, assoc])
    let y : pullback π (pullback.fst α' f) ⟶ pullback E.α p₁ := pullback.lift t₁ z (by simp [z, p₁])
    have hyh : (y ≫ r₂) ≫ h = t₂ := pullback.hom_ext
      (by rw [assoc, pullback.lift_fst, assoc, ← coequalizer.condition, ← assoc]
          exact (pullback.lift_fst t₁ z _ =≫ π).trans pullback.condition)
      (by rw [assoc, pullback.lift_snd, assoc, hr₂_α, ← assoc]
          exact (pullback.lift_snd t₁ z _ =≫ p₂).trans (pullback.lift_snd _ _ _))
    have : StrongEpi ((y ≫ r₂) ≫ h) := by rw [hyh]; infer_instance
    exact strongEpi_of_strongEpi (y ≫ r₂) h
  have : IsIso h := isIso_of_mono_of_strongEpi h
  have hpb : IsPullback π E.α α' f :=
    IsPullback.of_iso_pullback ⟨hπα'⟩ (asIso h) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hw' : (E.k ≫ π) ≫ α' = 0 := by rw [assoc, hπα', E.w_assoc, zero_comp]
  let E' : SplitExtOverCat B' X :=
    ⟨coequalizer r₁ r₂, E.k ≫ π, α', β', hw',
      KernelFork.IsLimit.ofι _ hw'
        (fun u hu ↦ E.toSplitExtCat.lift
          (hpb.lift u 0 (by rw [hu, zero_comp])) (hpb.lift_snd u 0 (by rw [hu, zero_comp])))
        (fun u hu ↦ by rw [← assoc, SplitExtCat.lift_k, hpb.lift_fst])
        (fun u hu m hm ↦ E.toSplitExtCat.hom_ext_k (by
          rw [SplitExtCat.lift_k]
          exact hpb.hom_ext (by rw [assoc, hm, hpb.lift_fst])
            (by rw [assoc, E.w, comp_zero, hpb.lift_snd]))),
      (cancel_epi f).mp (by rw [← assoc, hfβ', assoc, hπα', E.sec_assoc, comp_id])⟩
  let ψ' : E.toSplitExtCat ⟶ E'.toSplitExtCat := ⟨π, f, rfl, hπα', hfβ'⟩
  have hpull : SplExtObj.pullbackMap f X (SplExtObj.mk E') = SplExtObj.mk E :=
    ((SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hProt E' f).mpr
      ⟨ψ', rfl⟩).symm
  exact ⟨SplExtObj.mk E', (cancel_epi f).mp (by rw [← W.τ_pullback, hpull, hx]), hpull⟩

/-- **Janelidze's Lemma**: in a semi-abelian category, if `f : B ⟶ B'` is a regular epimorphism
and `f ≫ φ'` is an acting morphism, then `φ'` is an acting morphism. -/
theorem WeakActorRep.isActingHom_of_comp_regularEpi (hC : IsSemiAbelian C)
    {X T B B' : C} (W : WeakActorRep X T) (f : B ⟶ B') [IsRegularEpi f] (φ' : B' ⟶ T)
    (hact : W.IsActingHom (f ≫ φ')) : W.IsActingHom φ' :=
  let ⟨_, hx⟩ := hact
  let ⟨x', hx', _⟩ := W.exists_pullback_eq_of_comp_regularEpi hC.isProtomodular hC.isBarrExact
    f φ' hx
  ⟨x', hx'⟩

/-- **Janelidze's Theorem** (Barr-exact protomodular generality): every weakly action representable
pointed-protomodular Barr-exact category is action accessible. -/
theorem IsWeaklyActionRepresentable.isActionAccessible_of_isBarrExact (hProt : IsProtomodular C)
    (hBarr : IsBarrExact C) (hWRA : IsWeaklyActionRepresentable C) : IsActionAccessible C := by
  have : Regular C := hBarr.regular
  intro X E
  obtain ⟨T, ⟨W⟩⟩ := hWRA X
  let F := Regular.strongEpiMonoFactorisation (W.τ E.B (SplExtObj.ofSplitExtCat E))
  have : IsRegularEpi F.e := isRegularEpi_of_strongEpi F.e
  obtain ⟨x', hx', hpull⟩ := W.exists_pullback_eq_of_comp_regularEpi hProt hBarr F.e F.m F.fac.symm
  induction x' using SplExtObj.ind with | h E' =>
  obtain ⟨ψ, _⟩ :=
    (SplExtObj.ofSplitExtCat_eq_pullbackMap_mk_iff_of_isProtomodular hProt E' F.e).mp
      hpull.symm
  have : Mono (W.τ F.I (SplExtObj.ofSplitExtCat E'.toSplitExtCat)) := by
    change Mono (W.τ F.I (SplExtObj.mk E')); rw [hx']; exact F.m_mono
  exact ⟨E'.toSplitExtCat, W.isSubterminalObj_of_mono_τ hProt E'.toSplitExtCat, ⟨ψ⟩⟩

/-- **Janelidze's Theorem**: every weakly action representable semi-abelian category is action
accessible. -/
theorem IsWeaklyActionRepresentable.isActionAccessible (hC : IsSemiAbelian C)
    (hWRA : IsWeaklyActionRepresentable C) : IsActionAccessible C :=
  hWRA.isActionAccessible_of_isBarrExact hC.isProtomodular hC.isBarrExact

end JanelidzeWRAImpliesAA

section GrayAmalgamationObstruction

/-- A span `m : S ⟶ B`, `m' : S ⟶ B'` in `C` admits an amalgam if there exist `D : C` and
monomorphisms `u : B ⟶ D`, `u' : B' ⟶ D` with `m ≫ u = m' ≫ u'`. -/
def HasAmalgam {C : Type u} [Category.{v} C] {S B B' : C} (m : S ⟶ B) (m' : S ⟶ B') : Prop :=
  ∃ (D : C) (u : B ⟶ D) (u' : B' ⟶ D), Mono u ∧ Mono u' ∧ m ≫ u = m' ≫ u'

@[simp, grind =]
lemma hasAmalgam_iff {C : Type u} [Category.{v} C] {S B B' : C} (m : S ⟶ B) (m' : S ⟶ B') :
    HasAmalgam m m' ↔
      ∃ (D : C) (u : B ⟶ D) (u' : B' ⟶ D), Mono u ∧ Mono u' ∧ m ≫ u = m' ≫ u' := Iff.rfl

section GeneralGray
variable {D : Type u₁} [Category.{v₁} D] [HasZeroMorphisms D] [HasPullbacks D]
  {C : Type u₂} [Category.{v₂} C] [HasZeroMorphisms C] [HasPullbacks C]
  (J : D ⥤ C) [J.Full] [J.Faithful] [J.PreservesZeroMorphisms]
  [PreservesLimitsOfShape WalkingCospan J]
  (hKer : ∀ ⦃A B : D⦄ (f : A ⟶ B), PreservesLimit (parallelPair f 0) J)
  {X S B B' : D} (R : ActorRep (J.obj X)) (m : S ⟶ B) (m' : S ⟶ B')
  {D₀ : C} (u : J.obj B ⟶ D₀) (u' : J.obj B' ⟶ D₀) (v : D₀ ⟶ R.actor) [Mono u] [Mono u'] [Mono v]

/-- **Gray's Amalgamation Obstruction** (object-level): if `m, m'` have no amalgam in `D` yet
amalgamate via monomorphisms `u, u'` into a subobject `v : D₀ ⟶ R.actor` whose induced split
extensions over `B` and `B'` lift along `J`, then `X` admits no weak representation in `D`. -/
theorem not_hasWeakActorObj_of_not_hasAmalgam (hno : ¬ HasAmalgam m m')
    (hcomm : J.map m ≫ u = J.map m' ≫ u')
    (hB : ∃ xB : SplExtObj B X,
      SplExtObj.map J hKer xB = (R.equiv (J.obj B)).symm (u ≫ v))
    (hB' : ∃ xB' : SplExtObj B' X,
      SplExtObj.map J hKer xB' = (R.equiv (J.obj B')).symm (u' ≫ v)) :
    ¬ HasWeakActorObj X := by
  rintro ⟨T, ⟨W⟩⟩
  obtain ⟨xB, hxB⟩ := hB; obtain ⟨xB', hxB'⟩ := hB'
  have hmono_of {Y : D} (w : J.obj Y ⟶ D₀) [Mono w] (xY : SplExtObj Y X)
      (hxY : SplExtObj.map J hKer xY = (R.equiv (J.obj Y)).symm (w ≫ v)) :
      Mono (W.τ Y xY) := by
    let ψ := W.τ Y xY
    have hmap := congr_arg (SplExtObj.map J hKer) (W.τ_injective _
      (by rw [W.τ_pullback, W.τ_pullback]; exact pullback.condition) :
      SplExtObj.pullbackMap (pullback.fst ψ ψ) X xY =
        SplExtObj.pullbackMap (pullback.snd ψ ψ) X xY)
    rw [SplExtObj.map_pullbackMap, SplExtObj.map_pullbackMap, hxY] at hmap
    have heq := congr_arg (R.equiv (J.obj (pullback ψ ψ))) hmap
    rw [R.equiv_pullback, R.equiv_pullback, Equiv.apply_symm_apply] at heq
    exact (IsKernelPair.of_hasPullback ψ).mono_of_eq_fst_snd
      (J.map_injective ((cancel_mono w).mp ((cancel_mono v).mp (by simpa [assoc] using heq))))
  have hpbS : SplExtObj.pullbackMap m X xB = SplExtObj.pullbackMap m' X xB' :=
    SplExtObj.map_injective J hKer <| (R.equiv (J.obj S)).injective <| by
      rw [SplExtObj.map_pullbackMap, SplExtObj.map_pullbackMap, hxB, hxB',
        R.equiv_pullback, R.equiv_pullback, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← assoc, ← assoc, hcomm]
  exact hno ⟨T, W.τ B xB, W.τ B' xB', hmono_of u xB hxB, hmono_of u' xB' hxB',
    by rw [← W.τ_pullback, ← W.τ_pullback, hpbS]⟩

/-- **Gray's Amalgamation Obstruction** (category-level): under the hypotheses of
`not_hasWeakActorObj_of_not_hasAmalgam`, `D` is not weakly action representable. -/
theorem not_isWeaklyActionRepresentable_of_not_hasAmalgam (hno : ¬ HasAmalgam m m')
    (hcomm : J.map m ≫ u = J.map m' ≫ u')
    (hB : ∃ xB : SplExtObj B X,
      SplExtObj.map J hKer xB = (R.equiv (J.obj B)).symm (u ≫ v))
    (hB' : ∃ xB' : SplExtObj B' X,
      SplExtObj.map J hKer xB' = (R.equiv (J.obj B')).symm (u' ≫ v)) :
    ¬ IsWeaklyActionRepresentable D :=
  fun hWRA ↦ not_hasWeakActorObj_of_not_hasAmalgam J hKer R m m' u u' v hno hcomm hB hB' (hWRA X)

end GeneralGray

section FullSubcategoryGray
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
  (P : ObjectProperty C) [P.IsClosedUnderKernels] [P.IsClosedUnderLimitsOfShape WalkingCospan]
  {X S B B' : P.FullSubcategory} (R : ActorRep X.obj) (m : S ⟶ B) (m' : S ⟶ B')
  {D₀ : C} (u : B.obj ⟶ D₀) (u' : B'.obj ⟶ D₀) (v : D₀ ⟶ R.actor) [Mono u] [Mono u'] [Mono v]

/-- **Gray's Amalgamation Obstruction** for a full subcategory `P.FullSubcategory` closed under
kernels and pullbacks: object-level obstruction to weak representations. -/
theorem ObjectProperty.not_hasWeakActorObj_of_not_hasAmalgam (hno : ¬ HasAmalgam m m')
    (hcomm : m.hom ≫ u = m'.hom ≫ u')
    (hB : ∃ xB : SplExtObj B X,
      SplExtObj.map P.ι P.preservesKernels_ι xB = (R.equiv B.obj).symm (u ≫ v))
    (hB' : ∃ xB' : SplExtObj B' X,
      SplExtObj.map P.ι P.preservesKernels_ι xB' = (R.equiv B'.obj).symm (u' ≫ v)) :
    ¬ HasWeakActorObj X :=
  CategoryTheory.not_hasWeakActorObj_of_not_hasAmalgam P.ι P.preservesKernels_ι R m m' u u' v
    hno hcomm hB hB'

/-- **Gray's Amalgamation Obstruction** for a full subcategory `P.FullSubcategory` closed under
kernels and pullbacks: category-level obstruction to weak action representability. -/
theorem ObjectProperty.not_isWeaklyActionRepresentable_of_not_hasAmalgam (hno : ¬ HasAmalgam m m')
    (hcomm : m.hom ≫ u = m'.hom ≫ u')
    (hB : ∃ xB : SplExtObj B X,
      SplExtObj.map P.ι P.preservesKernels_ι xB = (R.equiv B.obj).symm (u ≫ v))
    (hB' : ∃ xB' : SplExtObj B' X,
      SplExtObj.map P.ι P.preservesKernels_ι xB' = (R.equiv B'.obj).symm (u' ≫ v)) :
    ¬ IsWeaklyActionRepresentable P.FullSubcategory :=
  fun hWRA ↦ P.not_hasWeakActorObj_of_not_hasAmalgam R m m' u u' v hno hcomm hB hB' (hWRA X)

end FullSubcategoryGray
end GrayAmalgamationObstruction

section AbelianActionRepresentable
variable {C : Type u} [Category.{v} C]

/-- The direct-sum split extension $0 \to X \to B \oplus X \rightleftarrows B \to 0$. -/
noncomputable abbrev SplitExtOverCat.biproduct [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (B X : C) : SplitExtOverCat B X :=
  ⟨B ⊞ X, biprod.inr, biprod.fst, biprod.inl, biprod.inr_fst,
    KernelFork.IsLimit.ofι biprod.inr biprod.inr_fst (fun g _ ↦ g ≫ biprod.snd)
      (fun g hg ↦ biprod.hom_ext _ _ (by simp [hg]) (by simp))
      (fun _ _ _ hm ↦ by simpa using hm =≫ biprod.snd), biprod.inl_fst⟩

/-- In any preadditive category with a zero object, binary biproducts, and pullbacks, every object
`X` has trivial actor `0`. -/
noncomputable def actorRepOfPreadditive [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasPullbacks C] (X : C) : ActorRep X :=
  have hSub (B : C) : Subsingleton (SplExtObj B X) := ⟨fun x₁ x₂ ↦ by
    induction x₁ using SplExtObj.ind with | h E₁ =>
    induction x₂ using SplExtObj.ind with | h E₂ =>
    have hIso (E : SplitExtOverCat B X) :
        SplExtObj.mk (SplitExtOverCat.biproduct B X) = SplExtObj.mk E := by
      rw [SplExtObj.mk_eq_mk_iff_nonempty_hom_of_isProtomodular
        (isProtomodular_of_preadditive C)]
      exact ⟨⟨biprod.desc E.β E.k, by simp, biprod.hom_ext' _ _ (by simp) (by simp), by simp⟩⟩
    exact (hIso E₁).symm.trans (hIso E₂)⟩
  ⟨0, fun B ↦ ⟨fun _ ↦ 0, fun _ ↦ SplExtObj.mk (SplitExtOverCat.biproduct B X),
    fun _ ↦ (hSub B).elim _ _, fun _ ↦ (isZero_zero C).eq_of_tgt _ _⟩,
    fun _ _ ↦ (isZero_zero C).eq_of_tgt _ _⟩

variable (C) in
/-- Every abelian category is action representable (with actor `0` for every object). -/
theorem isActionRepresentable_of_abelian [Abelian C] : IsActionRepresentable C :=
  fun X ↦ ⟨actorRepOfPreadditive X⟩

variable (C) in
/-- Every abelian category is action accessible. -/
theorem isActionAccessible_of_abelian [Abelian C] : IsActionAccessible C :=
  (isActionRepresentable_of_abelian C).isActionAccessible (isProtomodular_of_abelian C)

end AbelianActionRepresentable
end CategoryTheory

section GrpActionRepresentable
universe u

namespace GrpCat

/-- Semidirect product split extension `1 → X → X ⋊[φ] B ⇄ B → 1` associated to
`φ : B ⟶ GrpCat.of (MulAut X)`. -/
noncomputable abbrev semidirectSplitExtOverCat {B X : GrpCat.{u}}
    (φ : B ⟶ of (MulAut X)) : SplitExtOverCat B X :=
  ⟨of (X ⋊[φ.hom] B), ofHom SemidirectProduct.inl, ofHom SemidirectProduct.rightHom,
    ofHom SemidirectProduct.inr, rfl, (semidirectSplitShortExact φ.hom).isKernel, rfl⟩

/-- The holomorph split extension $1 \to X \to X \rtimes \mathrm{Aut}(X) \rightleftarrows
\mathrm{Aut}(X) \to 1$ in `GrpCat`. -/
noncomputable abbrev holomorphSplitExt (X : GrpCat.{u}) : SplitExtCat X :=
  (semidirectSplitExtOverCat (𝟙 (of (MulAut X)))).toSplitExtCat

/-- Every element in a group split extension conjugates the kernel into itself. -/
lemma exists_conj_ker_grp {B X : GrpCat.{u}} (E : SplitExtOverCat B X) (b : B) (x : X) :
    ∃ y : X, E.k y = E.β b * E.k x * (E.β b)⁻¹ := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' E.isKernel (ofHom E.α.hom.ker.subtype)
    (ConcreteCategory.hom_ext _ _ fun ⟨_, hy⟩ ↦ hy)
  have hmem : E.β b * E.k x * (E.β b)⁻¹ ∈ E.α.hom.ker := by
    change E.α (E.β b * E.k x * (E.β b)⁻¹) = 1
    have hs : E.α (E.β b) = b := ConcreteCategory.congr_hom E.sec b
    have hw : E.α (E.k x) = 1 := ConcreteCategory.congr_hom E.w x
    rw [map_mul, map_mul, map_inv, hs, hw, mul_one, mul_inv_cancel]
  exact ⟨l ⟨_, hmem⟩, ConcreteCategory.congr_hom hl ⟨_, hmem⟩⟩

/-- Extract the conjugation action `B ⟶ GrpCat.of (MulAut X)` of a group split extension. -/
noncomputable def splitExtToAut {B X : GrpCat.{u}} (E : SplitExtOverCat B X) :
    B ⟶ of (MulAut X) :=
  have hk_inj : Function.Injective E.k := (mono_iff_injective E.k).mp E.toSplitExtCat.mono_k
  let actFun (b : B) (x : X) : X := (exists_conj_ker_grp E b x).choose
  have hspec (b : B) (x : X) : E.k (actFun b x) = E.β b * E.k x * (E.β b)⁻¹ :=
    (exists_conj_ker_grp E b x).choose_spec
  ofHom
    { toFun b :=
        { toFun := actFun b, invFun := actFun b⁻¹
          left_inv x := hk_inj (by
            rw [hspec b⁻¹, hspec b, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
              one_mul, inv_mul_cancel_right])
          right_inv x := hk_inj (by
            rw [hspec b, hspec b⁻¹, map_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
              one_mul, mul_inv_cancel_right])
          map_mul' x y := hk_inj (by
            rw [hspec b (x * y), map_mul, map_mul, hspec b x, hspec b y]
            simp only [mul_assoc, inv_mul_cancel_left]) }
      map_one' := MulEquiv.ext fun x ↦ hk_inj (by
        change E.k (actFun 1 x) = E.k x; rw [hspec 1 x, map_one, one_mul, inv_one, mul_one])
      map_mul' b₁ b₂ := MulEquiv.ext fun x ↦ hk_inj (by
        change E.k (actFun (b₁ * b₂) x) = E.k (actFun b₁ (actFun b₂ x))
        rw [hspec (b₁ * b₂) x, hspec b₁ (actFun b₂ x), hspec b₂ x, map_mul, mul_inv_rev]
        simp only [mul_assoc]) }

/-- Conjugation specification of `GrpCat.splitExtToAut`. -/
lemma splitExtToAut_spec {B X : GrpCat.{u}} (E : SplitExtOverCat B X) (b : B) (x : X) :
    E.k (((splitExtToAut E).hom b) x) = E.β b * E.k x * (E.β b)⁻¹ :=
  (exists_conj_ker_grp E b x).choose_spec

private lemma splitExtToAut_eq_comp_of_hom {X : GrpCat.{u}} {E₁ E₂ : SplitExtCat X}
    (φ : E₁ ⟶ E₂) :
    splitExtToAut (SplitExtOverCat.ofSplitExtCat E₁) =
      φ.g ≫ splitExtToAut (SplitExtOverCat.ofSplitExtCat E₂) :=
  ConcreteCategory.hom_ext _ _ fun b ↦ MulEquiv.ext fun x ↦
    ((mono_iff_injective E₂.k).mp E₂.mono_k) <| by
      have h1 : E₂.k (((splitExtToAut (SplitExtOverCat.ofSplitExtCat E₁)).hom b) x) =
          φ.θ (E₁.k (((splitExtToAut (SplitExtOverCat.ofSplitExtCat E₁)).hom b) x)) :=
        (ConcreteCategory.congr_hom φ.comm_k _).symm
      have h2 : φ.θ (E₁.β b) = E₂.β (φ.g b) := (ConcreteCategory.congr_hom φ.comm_β b).symm
      have h3 : φ.θ (E₁.k x) = E₂.k x := ConcreteCategory.congr_hom φ.comm_k x
      calc E₂.k (((splitExtToAut (SplitExtOverCat.ofSplitExtCat E₁)).hom b) x)
        _ = φ.θ (E₁.β b * E₁.k x * (E₁.β b)⁻¹) := by
            rw [h1, splitExtToAut_spec (SplitExtOverCat.ofSplitExtCat E₁)]
        _ = E₂.β (φ.g b) * E₂.k x * (E₂.β (φ.g b))⁻¹ := by rw [map_mul, map_mul, map_inv, h2, h3]
        _ = E₂.k (((splitExtToAut (SplitExtOverCat.ofSplitExtCat E₂)).hom (φ.g b)) x) :=
            (splitExtToAut_spec (SplitExtOverCat.ofSplitExtCat E₂) (φ.g b) x).symm

/-- Canonical actor representation of `X : GrpCat.{u}` with actor `GrpCat.of (MulAut X)`. -/
noncomputable abbrev actorRep (X : GrpCat.{u}) : ActorRep X where
  actor := of (MulAut X)
  equiv B :=
    { toFun := @Quotient.lift _ _ (splitExtOverSetoid B X) splitExtToAut
        (fun _ _ ⟨e⟩ ↦ by simpa using splitExtToAut_eq_comp_of_hom e.hom.toSplitExtCatHom)
      invFun φ := SplExtObj.mk (semidirectSplitExtOverCat φ)
      left_inv x := by
        induction x using SplExtObj.ind with | h E =>
        let θHom : (X ⋊[(splitExtToAut E).hom] B) →* E.A :=
          { toFun p := E.k p.left * E.β p.right, map_one' := by simp
            map_mul' p q := by
              simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
                splitExtToAut_spec E p.right q.left]
              simp only [mul_assoc, inv_mul_cancel_left] }
        let ψ : semidirectSplitExtOverCat (splitExtToAut E) ⟶ E :=
          ⟨ofHom θHom,
            ConcreteCategory.hom_ext _ _ fun x ↦ by change E.k x * E.β 1 = E.k x; simp,
            ConcreteCategory.hom_ext _ _ fun p ↦ by
              change E.α (E.k p.left * E.β p.right) = p.right
              have hw : E.α (E.k p.left) = 1 := ConcreteCategory.congr_hom E.w p.left
              have hs : E.α (E.β p.right) = p.right := ConcreteCategory.congr_hom E.sec p.right
              rw [map_mul, hw, one_mul, hs],
            ConcreteCategory.hom_ext _ _ fun b ↦ by change E.k 1 * E.β b = E.β b; simp⟩
        exact (SplExtObj.mk_eq_mk_iff_nonempty_hom_of_isProtomodular GrpCat.isProtomodular).mpr
          ⟨ψ⟩
      right_inv φ := ConcreteCategory.hom_ext _ _ fun b ↦ MulEquiv.ext fun x ↦ by
        have h := congr_arg SemidirectProduct.left
          (splitExtToAut_spec (semidirectSplitExtOverCat φ) b x)
        change (((splitExtToAut (semidirectSplitExtOverCat φ)).hom b) x) = (φ.hom b) x
        simpa using h }
  equiv_pullback f x := by
    induction x using SplExtObj.ind with | h E =>
    exact splitExtToAut_eq_comp_of_hom (SplitExtOverCat.pullbackToSplitExtCatHom f E)

/-- The category `GrpCat` of groups is action representable, with actor `MulAut X`. -/
theorem isActionRepresentable : IsActionRepresentable GrpCat.{u} := fun X ↦ ⟨actorRep X⟩

/-- The category `GrpCat` of groups is weakly action representable. -/
theorem isWeaklyActionRepresentable : IsWeaklyActionRepresentable GrpCat.{u} :=
  isActionRepresentable.isWeaklyActionRepresentable

/-- The category `GrpCat` of groups is action accessible. -/
theorem isActionAccessible : IsActionAccessible GrpCat.{u} :=
  isActionRepresentable.isActionAccessible GrpCat.isProtomodular

/-- The holomorph split extension `holomorphSplitExt X` is terminal in `SplitExtCat X`. -/
noncomputable def isTerminalHolomorphSplitExt (X : GrpCat.{u}) :
    IsTerminal (holomorphSplitExt X) := by
  have heq : SplExtObj.mk (semidirectSplitExtOverCat (𝟙 (of (MulAut X)))) =
      SplExtObj.mk (Quotient.out (actorRep X).universalClass) :=
    (Quotient.out_eq (actorRep X).universalClass).symm
  let e := (SplExtObj.mk_eq_mk_iff.mp heq).some
  let eExt : holomorphSplitExt X ≅ (actorRep X).universalExt :=
    { hom := e.hom.toSplitExtCatHom, inv := e.inv.toSplitExtCatHom
      hom_inv_id := SplitExtCat.Hom.ext (congr_arg SplitExtOverCat.Hom.θ e.hom_inv_id) (comp_id _)
      inv_hom_id := SplitExtCat.Hom.ext (congr_arg SplitExtOverCat.Hom.θ e.inv_hom_id) (comp_id _) }
  exact ((actorRep X).isTerminalUniversalExt GrpCat.isProtomodular).ofIso eExt.symm

end GrpCat
end GrpActionRepresentable

namespace CategoryTheory
section ActionRepresentableWitnesses

private def intNegAut : MulAut (Multiplicative ℤ) :=
  { toFun x := x⁻¹, invFun x := x⁻¹, left_inv := inv_inv, right_inv := inv_inv
    map_mul' _ _ := by rw [mul_inv_rev, mul_comm] }

private lemma nontrivial_mulAut_int : Nontrivial (MulAut (Multiplicative ℤ)) :=
  ⟨1, intNegAut, fun h ↦ by
    have h2 : (1 : ℤ) = -1 := by
      simpa [intNegAut] using
        congr_arg Multiplicative.toAdd (MulEquiv.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
    omega⟩

/-- Positive `[Nontrivial]` witness: the holomorph split extension of `Multiplicative ℤ` is
subterminal in `SplitExtCat (GrpCat.of (Multiplicative ℤ))` with nontrivial base `MulAut ℤ`. -/
lemma exists_nontrivial_isSubterminalObj :
    ∃ (X : GrpCat.{0}) (_ : Nontrivial X) (E : SplitExtCat X) (_ : Nontrivial E.B),
      IsSubterminalObj E :=
  ⟨GrpCat.of (Multiplicative ℤ), inferInstance,
    GrpCat.holomorphSplitExt (GrpCat.of (Multiplicative ℤ)), nontrivial_mulAut_int,
    .of_isTerminal (GrpCat.isTerminalHolomorphSplitExt _)⟩

/-- Negative `[Nontrivial]` witness: the trivial split extension of `ℤ` by `ℤ` in `GrpCat.{0}` is
not subterminal in `SplitExtCat (GrpCat.of (Multiplicative ℤ))`. -/
lemma exists_nontrivial_not_isSubterminalObj :
    ∃ (X : GrpCat.{0}) (_ : Nontrivial X) (E : SplitExtCat X) (_ : Nontrivial E.B),
      ¬ IsSubterminalObj E := by
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  let E : SplitExtCat Z := (GrpCat.semidirectSplitExtOverCat (0 : Z ⟶ _)).toSplitExtCat
  refine ⟨Z, inferInstance, E, inferInstance, fun hSub ↦ ?_⟩
  let φ0 : E ⟶ E :=
    ⟨GrpCat.ofHom ⟨⟨fun p ↦ ⟨p.left, 1⟩, rfl⟩, fun _ _ ↦ by apply SemidirectProduct.ext <;> simp⟩,
      0, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl,
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
  have heq : (𝟙 E : E ⟶ E).g = φ0.g := congr_arg SplitExtCat.Hom.g (hSub.hom_ext (𝟙 E) φ0)
  have h1 : (1 : ℤ) = 0 :=
    congr_arg Multiplicative.toAdd (ConcreteCategory.congr_hom heq (Multiplicative.ofAdd (1 : ℤ)))
  omega

/-- Positive `[Nontrivial]` witness: the trivial split extension of `ℤ` by `ℤ` is accessible. -/
lemma exists_nontrivial_isAccessibleObj :
    ∃ (X : GrpCat.{0}) (_ : Nontrivial X) (E : SplitExtCat X) (_ : Nontrivial E.B),
      IsAccessibleObj E :=
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  ⟨Z, inferInstance, (GrpCat.semidirectSplitExtOverCat (0 : Z ⟶ _)).toSplitExtCat,
    inferInstance, GrpCat.isActionAccessible Z _⟩

/-- Negative `[Nontrivial]` witness: a nontrivial category with hom-sets `Bool` under `xor` has
no subterminal objects and hence no accessible objects. -/
lemma exists_nontrivial_not_isAccessibleObj :
    ∃ (D : Type) (_ : SmallCategory D) (_ : Nontrivial D) (X : D), ¬ IsAccessibleObj X := by
  let instCat : SmallCategory Bool :=
    { Hom _ _ := Bool, id _ := false, comp := xor
      id_comp a := by cases a <;> rfl, comp_id a := by cases a <;> rfl
      assoc a b c := by cases a <;> cases b <;> cases c <;> rfl }
  exact ⟨Bool, instCat, inferInstance, false, fun ⟨Y, hSub, _⟩ ↦
    Bool.noConfusion (@IsSubterminalObj.hom_ext Bool instCat Y hSub Y false true)⟩

/-- Positive `[Nontrivial]` witness: `𝟙 (MulAut (Multiplicative ℤ))` is a nonzero acting morphism
for `GrpCat.actorRep (GrpCat.of (Multiplicative ℤ))`. -/
lemma exists_nontrivial_isActingHom :
    ∃ (X T B : GrpCat.{0}) (_ : Nontrivial X) (_ : Nontrivial T) (W : WeakActorRep X T)
      (φ : B ⟶ T) (_ : φ ≠ 0), W.IsActingHom φ := by
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  let A : GrpCat.{0} := GrpCat.of (MulAut (Multiplicative ℤ))
  refine ⟨Z, A, A, inferInstance, nontrivial_mulAut_int, (GrpCat.actorRep Z).toWeakActorRep, 𝟙 A,
    fun h ↦ ?_, (GrpCat.actorRep Z).toWeakActorRep_isActingHom (𝟙 A)⟩
  have h2 : intNegAut = 1 := by simpa using ConcreteCategory.congr_hom h intNegAut
  have h4 : (-1 : ℤ) = 1 :=
    congr_arg Multiplicative.toAdd (MulEquiv.congr_fun h2 (Multiplicative.ofAdd (1 : ℤ)))
  omega

/-- Negative `[Nontrivial]` witness: embedding `MulAut ℤ` into `MulAut ℤ × ℤ` via `inl` yields a
weak representation for which `inr` is not an acting morphism. -/
lemma exists_nontrivial_not_isActingHom :
    ∃ (X T B : GrpCat.{0}) (_ : Nontrivial X) (_ : Nontrivial T) (W : WeakActorRep X T)
      (φ : B ⟶ T), ¬ W.IsActingHom φ := by
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  let T : GrpCat.{0} := GrpCat.of (MulAut (Multiplicative ℤ) × Multiplicative ℤ)
  let i : (GrpCat.actorRep Z).actor ⟶ T := GrpCat.ofHom (MonoidHom.inl _ _)
  have : Mono i := (GrpCat.mono_iff_injective i).mpr fun x y h ↦
    (Prod.mk.inj (show (x, (1 : Multiplicative ℤ)) = (y, 1) from h)).1
  have hntT : Nontrivial T := ⟨(1, Multiplicative.ofAdd 0), (1, Multiplicative.ofAdd 1), fun h ↦ by
    have h01 : (0 : ℤ) = 1 := congr_arg (fun p : T ↦ Multiplicative.toAdd p.2) h; omega⟩
  refine ⟨Z, T, Z, inferInstance, hntT, (GrpCat.actorRep Z).toWeakActorRep.postComp i,
    GrpCat.ofHom (MonoidHom.inr _ _), fun ⟨_, hx⟩ ↦ ?_⟩
  have h1 := congr_arg _root_.Prod.snd
    (ConcreteCategory.congr_hom hx (Multiplicative.ofAdd (1 : ℤ)))
  change (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) at h1
  have h01 : (0 : ℤ) = 1 := congr_arg Multiplicative.toAdd h1
  omega

/-- Positive `[Nontrivial]` witness: the identity span on `Multiplicative ℤ` in `GrpCat.{0}`
admits an amalgam. -/
lemma exists_nontrivial_hasAmalgam :
    ∃ (S B B' : GrpCat.{0}) (_ : Nontrivial S) (m : S ⟶ B) (m' : S ⟶ B'),
      Mono m ∧ Mono m' ∧ HasAmalgam m m' :=
  let Z : GrpCat.{0} := GrpCat.of (Multiplicative ℤ)
  ⟨Z, Z, Z, inferInstance, 𝟙 Z, 𝟙 Z, inferInstance, inferInstance,
    ⟨Z, 𝟙 Z, 𝟙 Z, inferInstance, inferInstance, rfl⟩⟩

/-- Negative `[Nontrivial]` witness: the generating monomorphisms in `WalkingSpan` admit no
amalgam. -/
lemma exists_nontrivial_not_hasAmalgam :
    ∃ (S B B' : WalkingSpan) (m : S ⟶ B) (m' : S ⟶ B'),
      Mono m ∧ Mono m' ∧ ¬ HasAmalgam m m' := by
  refine ⟨WalkingSpan.zero, WalkingSpan.left, WalkingSpan.right, WalkingSpan.Hom.fst,
    WalkingSpan.Hom.snd, ⟨fun f g _ ↦ by cases f; cases g; rfl⟩,
    ⟨fun f g _ ↦ by cases f; cases g; rfl⟩, fun ⟨D, u, u', _, _, _⟩ ↦ ?_⟩
  cases D with
  | none => cases u
  | some p => cases p with | left => cases u' | right => cases u

/-- Positive `[Nontrivial]` witness: `GrpCat.{0}` is a nontrivial non-abelian action representable
category. -/
lemma exists_nontrivial_isActionRepresentable :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroMorphisms C) (_ : HasPullbacks C)
      (_ : Nontrivial C), IsActionRepresentable C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, inferInstance, inferInstance,
    GrpCat.isActionRepresentable⟩

/-- Pullbacks in `Pointed` exist via fiber products of pointed sets. -/
theorem pointedHasPullbacks : HasPullbacks Pointed.{0} := by
  have : ∀ {X Y Z : Pointed.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {X Y Z} {f} {g} ↦
      let P : Pointed.{0} := ⟨{ p : X.X × Y.X // f.toFun p.1 = g.toFun p.2 },
        ⟨(X.point, Y.point), f.map_point.trans g.map_point.symm⟩⟩
      have w : (⟨fun p ↦ p.val.1, rfl⟩ : P ⟶ X) ≫ f = (⟨fun p ↦ p.val.2, rfl⟩ : P ⟶ Y) ≫ g :=
        Pointed.Hom.ext (funext fun p ↦ p.property)
      HasLimit.mk ⟨PullbackCone.mk _ _ w, PullbackCone.IsLimit.mk w
        (fun s ↦ ⟨fun x ↦ ⟨(s.fst.toFun x, s.snd.toFun x),
            congr_fun (congr_arg Pointed.Hom.toFun s.condition) x⟩,
          Subtype.ext (Prod.ext s.fst.map_point s.snd.map_point)⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl) fun _ _ hm₁ hm₂ ↦ Pointed.Hom.ext (funext fun x ↦
          Subtype.ext (Prod.ext (congr_fun (congr_arg Pointed.Hom.toFun hm₁) x)
            (congr_fun (congr_arg Pointed.Hom.toFun hm₂) x)))⟩
  exact hasPullbacks_of_hasLimit_cospan Pointed.{0}

section PointedWitnesses
attribute [local instance] pointedHasZeroMorphisms pointedHasPullbacks

/-- Negative `[Nontrivial]` witness: in `Pointed.{0}`, `Pointed.of PUnit.unit` admits no actor (by
a Cantor cardinality obstruction on split-extension fibers over `Bool`). -/
lemma not_hasActorObj_pointed_punit : ¬ HasActorObj (Pointed.of PUnit.unit) := by
  rintro ⟨R⟩
  let X : Pointed.{0} := Pointed.of PUnit.unit; let B : Pointed.{0} := Pointed.of false
  let U : SplitExtOverCat R.actor X := Quotient.out R.universalClass
  let A_E : Pointed.{0} := Pointed.of (none : Option (Option (Set U.A.X)))
  let kE : X ⟶ A_E := ⟨fun _ ↦ none, rfl⟩; let αE : A_E ⟶ B := ⟨fun o ↦ o.isSome, rfl⟩
  let hwE : kE ≫ αE = 0 := Pointed.Hom.ext (funext fun _ ↦ rfl)
  let E : SplitExtOverCat B X :=
    ⟨A_E, kE, αE, ⟨fun b ↦ if b then some none else none, rfl⟩, hwE,
      KernelFork.IsLimit.ofι kE hwE (fun _ _ ↦ ⟨fun _ ↦ PUnit.unit, rfl⟩)
        (fun u hu ↦ Pointed.Hom.ext (funext fun w ↦ by
          have hw : (u.toFun w).isSome = false := congr_fun (congr_arg Pointed.Hom.toFun hu) w
          cases h : u.toFun w with | none => rfl | some _ => simp [h] at hw))
        (fun _ _ _ _ ↦ Pointed.Hom.ext (funext fun _ ↦ rfl)),
      Pointed.Hom.ext (funext fun b ↦ by cases b <;> rfl)⟩
  let b : B ⟶ R.actor := R.equiv B (SplExtObj.mk E)
  obtain ⟨e⟩ := SplExtObj.mk_eq_mk_iff.mp ((R.equiv B).injective (by
    have hout : SplExtObj.mk U = R.universalClass := Quotient.out_eq R.universalClass
    rw [R.equiv_pullback, hout, R.equiv_universalClass, comp_id]) :
    SplExtObj.mk E = SplExtObj.pullbackMap b X (SplExtObj.mk U))
  refine Function.cantor_injective
    (fun s : Set U.A.X ↦ (pullback.fst U.α b).toFun (e.hom.θ.toFun (some (some s))))
    fun s₁ s₂ hs ↦ ?_
  let p (s : Set U.A.X) : B ⟶ pullback U.α b :=
    ⟨fun x ↦ if x then e.hom.θ.toFun (some (some s)) else (pullback U.α b).point, rfl⟩
  have hp : p s₁ = p s₂ := pullback.hom_ext
    (Pointed.Hom.ext (funext fun x ↦ by cases x with | false => rfl | true => exact hs))
    (Pointed.Hom.ext (funext fun x ↦ by
      cases x
      · exact rfl
      · exact (congr_fun (congr_arg Pointed.Hom.toFun e.hom.comm_α) (some (some s₁))).trans
          (congr_fun (congr_arg Pointed.Hom.toFun e.hom.comm_α) (some (some s₂))).symm))
  have hθ : e.hom.θ.toFun (some (some s₁)) = e.hom.θ.toFun (some (some s₂)) :=
    congr_fun (congr_arg Pointed.Hom.toFun hp) true
  have hL (s : Set U.A.X) : e.inv.θ.toFun (e.hom.θ.toFun (some (some s))) = some (some s) :=
    congr_fun (congr_arg Pointed.Hom.toFun (congr_arg SplitExtOverCat.Hom.θ e.hom_inv_id))
      (some (some s))
  exact Option.some.inj (Option.some.inj (by rw [← hL s₁, ← hL s₂, hθ]))

/-- Negative `[Nontrivial]` witness: `Pointed.{0}` is not action representable. -/
lemma not_isActionRepresentable_pointed : ¬ IsActionRepresentable Pointed.{0} :=
  fun h ↦ not_hasActorObj_pointed_punit (h (Pointed.of PUnit.unit))

end PointedWitnesses
end ActionRepresentableWitnesses
end CategoryTheory
