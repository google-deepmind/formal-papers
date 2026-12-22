module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.Order.UpperLower.Basic
public import PaperLib.CategoryTheory.FiberedCategory.InternalDiscreteFibration

/-!
# Grothendieck Opfibrations and Poset Opfibrations

This module develops Grothendieck opfibrations (cocartesian fibrations) on Mathlib's
`Functor.IsCocartesian` and `Functor.IsStronglyCocartesian`, mirroring
`Mathlib.CategoryTheory.FiberedCategory.Fibered`, together with opposite-category duality,
cocartesian functors, the bridge from discrete opfibrations, and the order-theoretic theory of
opfibrations between preorders and posets.

## Main declarations

- `CategoryTheory.Functor.IsPreOpfibered`, `CategoryTheory.Functor.IsPreOpfibered.pushforwardObj`,
  `CategoryTheory.Functor.IsPreOpfibered.pushforwardMap`: pre-opfibered functors and chosen
  cocartesian pushforwards.
- `CategoryTheory.Functor.IsOpfibered`,
  `CategoryTheory.Functor.IsOpfibered.isStronglyCocartesian_of_isCocartesian`,
  `CategoryTheory.Functor.IsOpfibered.of_exists_isStronglyCocartesian`,
  `CategoryTheory.Functor.IsOpfibered.of_isDiscreteOpfibration`,
  `CategoryTheory.Functor.IsOpfibered.instIsOpfiberedId`,
  `CategoryTheory.Functor.IsOpfibered.instIsOpfiberedComp`: Grothendieck opfibrations, equivalence
  of cocartesian and strongly cocartesian morphisms, closure under identities and composition, and
  bridge from discrete opfibrations.
- `CategoryTheory.Functor.isOpfibered_iff_isFibered_op`,
  `CategoryTheory.Functor.IsCocartesianFunctor`: duality with Grothendieck fibrations and
  cocartesian functors.
- `OrderHom.IsOpfibration`, `OrderHom.IsOpfibration.lift`,
  `OrderHom.isOpfibration_iff_isOpfibered_functor`,
  `OrderHom.isOpfibration_iff_reflects_le_and_isUpperSet_range`,
  `OrderHom.isOpfibration_orderEmbedding_iff`, `OrderHom.IsOpfibration.image_Ici_eq`,
  `OrderHom.IsOpfibration.restrictPreimage`, `OrderHom.IsOpfibration.subtype_preimage`,
  `OrderHom.IsOpfibration.of_comp_injective`: preorder/poset opfibrations, exact bridge to
  categorical opfibrations, cosieve/upper-set characterizations, restriction to preimages, and
  factorization through injective monotone maps.

## References

* Guido Boccali, Andrea Laretto, Fosco Loregian, Stefano Luneia, *Bicategories of Automata,
  Automata in Bicategories*, arXiv:2303.03865 (2023) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2303.03865):
  https://github.com/iwilare/agda-categories/blob/mealy/src.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Functor Category IsHomLift Opposite

section GrothendieckOpfibration

variable {𝒮 𝒳 𝒴 𝒯 𝒵 𝒲 : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒴]
  [Category* 𝒯] [Category* 𝒵] [Category* 𝒲]

/-- A functor `p : 𝒳 ⥤ 𝒮` is *pre-opfibered* if every base morphism `f : p.obj a ⟶ S` admits a
`p`-cocartesian lift `φ : a ⟶ b`. -/
class Functor.IsPreOpfibered (p : 𝒳 ⥤ 𝒮) : Prop where
  /-- Every base morphism out of `p.obj a` admits a `p`-cocartesian lift out of `a`. -/
  exists_isCocartesian' {a : 𝒳} {S : 𝒮} (f : p.obj a ⟶ S) :
    ∃ (b : 𝒳) (φ : a ⟶ b), IsCocartesian p f φ

/-- Explicit characterization of `Functor.IsPreOpfibered`. -/
@[grind =]
lemma Functor.isPreOpfibered_iff (p : 𝒳 ⥤ 𝒮) :
    p.IsPreOpfibered ↔
      ∀ ⦃a : 𝒳⦄ ⦃S : 𝒮⦄ (f : p.obj a ⟶ S), ∃ (b : 𝒳) (φ : a ⟶ b), IsCocartesian p f φ :=
  ⟨fun h _ _ f ↦ h.exists_isCocartesian' f, fun h ↦ ⟨fun f ↦ h f⟩⟩

namespace Functor.IsPreOpfibered

/-- Existence of a `p`-cocartesian lift along a base morphism `f : R ⟶ S` with a non-definitional
domain equality `ha : p.obj a = R`. -/
protected lemma exists_isCocartesian (p : 𝒳 ⥤ 𝒮) [p.IsPreOpfibered] {a : 𝒳} {R S : 𝒮}
    (ha : p.obj a = R) (f : R ⟶ S) : ∃ (b : 𝒳) (φ : a ⟶ b), IsCocartesian p f φ := by
  subst ha; exact IsPreOpfibered.exists_isCocartesian' f

variable {p : 𝒳 ⥤ 𝒮} [IsPreOpfibered p] {R S : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S)

/-- Chosen codomain object of a `p`-cocartesian lift of `f : R ⟶ S` starting at `a` over `R`. -/
noncomputable def pushforwardObj : 𝒳 :=
  Classical.choose (IsPreOpfibered.exists_isCocartesian p ha f)

/-- Definitional expansion of `pushforwardObj`. -/
lemma pushforwardObj_def :
    pushforwardObj ha f = Classical.choose (IsPreOpfibered.exists_isCocartesian p ha f) := rfl

/-- Chosen `p`-cocartesian lift `a ⟶ pushforwardObj ha f` of `f : R ⟶ S`. -/
noncomputable def pushforwardMap : a ⟶ pushforwardObj ha f :=
  Classical.choose (Classical.choose_spec (IsPreOpfibered.exists_isCocartesian p ha f))

/-- Definitional expansion of `pushforwardMap`. -/
lemma pushforwardMap_def :
    pushforwardMap ha f =
      Classical.choose (Classical.choose_spec (IsPreOpfibered.exists_isCocartesian p ha f)) := rfl

/-- The chosen pushforward morphism `pushforwardMap ha f` is `p`-cocartesian over `f`. -/
instance pushforwardMap_isCocartesian : IsCocartesian p f (pushforwardMap ha f) :=
  Classical.choose_spec (Classical.choose_spec (IsPreOpfibered.exists_isCocartesian p ha f))

/-- The chosen pushforward object `pushforwardObj ha f` lies strictly over `S`. -/
@[simp, grind =]
lemma pushforwardObj_proj : p.obj (pushforwardObj ha f) = S :=
  codomain_eq p f (pushforwardMap ha f)

end Functor.IsPreOpfibered

/-- A functor `p : 𝒳 ⥤ 𝒮` is a *Grothendieck opfibration* (`IsOpfibered`) if it is pre-opfibered
and `p`-cocartesian morphisms are closed under composition. -/
class Functor.IsOpfibered (p : 𝒳 ⥤ 𝒮) : Prop extends IsPreOpfibered p where
  /-- Closure of `p`-cocartesian morphisms under composition. -/
  comp {R S T : 𝒮} (f : R ⟶ S) (g : S ⟶ T) {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c)
    [IsCocartesian p f φ] [IsCocartesian p g ψ] : IsCocartesian p (f ≫ g) (φ ≫ ψ)

/-- In a Grothendieck opfibration, the composite of two cocartesian morphisms is cocartesian. -/
instance Functor.instIsCocartesianComp (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] {R S T : 𝒮}
    (f : R ⟶ S) (g : S ⟶ T) {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c)
    [IsCocartesian p f φ] [IsCocartesian p g ψ] : IsCocartesian p (f ≫ g) (φ ≫ ψ) :=
  IsOpfibered.comp f g φ ψ

namespace Functor.IsOpfibered

open IsCocartesian Functor.IsPreOpfibered

/-- In a Grothendieck opfibration, every `p`-cocartesian morphism is strongly `p`-cocartesian. -/
instance isStronglyCocartesian_of_isCocartesian (p : 𝒳 ⥤ 𝒮) [p.IsOpfibered] {R S : 𝒮}
    (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [p.IsCocartesian f φ] : p.IsStronglyCocartesian f φ where
  universal_property' g φ' hφ' := by
    let ψ := pushforwardMap (codomain_eq p f φ) g
    let τ := IsCocartesian.map p (f ≫ g) (φ ≫ ψ) φ'
    refine ⟨ψ ≫ τ, ⟨inferInstance, by simp only [← assoc, IsCocartesian.fac, τ]⟩, ?_⟩
    intro π ⟨hπ, hπ_comp⟩
    rw [← fac p g ψ π]
    congr 1
    apply map_uniq
    rwa [assoc, IsCocartesian.fac]

/-- If every base arrow out of `p.obj a` admits a strongly `p`-cocartesian lift, then every
`p`-cocartesian morphism is strongly `p`-cocartesian. -/
lemma isStronglyCocartesian_of_exists_isStronglyCocartesian (p : 𝒳 ⥤ 𝒮)
    (h : ∀ (a : 𝒳) (S : 𝒮) (f : p.obj a ⟶ S),
      ∃ (b : 𝒳) (φ : a ⟶ b), IsStronglyCocartesian p f φ)
    {R S : 𝒮} (f : R ⟶ S) {a b : 𝒳} (φ : a ⟶ b) [p.IsCocartesian f φ] :
    p.IsStronglyCocartesian f φ := by
  constructor
  intro b' g φ' hφ'
  subst_hom_lift p f φ
  clear a b R S
  obtain ⟨b₁, ψ, hψ⟩ := h _ _ (p.map φ)
  let τ' := IsStronglyCocartesian.map p (p.map φ) ψ (g := g) (f' := p.map φ ≫ g) rfl φ'
  let χ₀ := IsCocartesian.map p (p.map φ) φ ψ
  let χ₁ := IsCocartesian.map p (p.map φ) ψ φ
  have hχ₀₁ : χ₀ ≫ χ₁ = 𝟙 _ := by
    apply IsCocartesian.ext p (p.map φ) φ
    rw [← assoc, IsCocartesian.fac, IsCocartesian.fac, comp_id]
  refine ⟨χ₀ ≫ τ', ⟨inferInstance, ?_⟩, ?_⟩
  · rw [← assoc, IsCocartesian.fac, IsStronglyCocartesian.fac]
  · intro π ⟨hπ, hπ_comp⟩
    have hχ₁π : χ₁ ≫ π = τ' := by
      apply IsStronglyCocartesian.map_uniq p (p.map φ) ψ (g := g) rfl φ'
      rw [← assoc, IsCocartesian.fac, hπ_comp]
    rw [← hχ₁π, ← assoc, hχ₀₁, id_comp]

/-- Alternate constructor for `Functor.IsOpfibered`: if every base morphism `f : p.obj a ⟶ S`
admits a strongly `p`-cocartesian lift `a ⟶ b`, then `p` is a Grothendieck opfibration. -/
lemma of_exists_isStronglyCocartesian {p : 𝒳 ⥤ 𝒮}
    (h : ∀ (a : 𝒳) (S : 𝒮) (f : p.obj a ⟶ S),
      ∃ (b : 𝒳) (φ : a ⟶ b), IsStronglyCocartesian p f φ) :
    IsOpfibered p where
  exists_isCocartesian' := by
    intro a S f
    obtain ⟨b, φ, hφ⟩ := h a S f
    exact ⟨b, φ, inferInstance⟩
  comp := fun {R S T} f g {a b c} φ ψ _ _ ↦
    have : p.IsStronglyCocartesian f φ :=
      isStronglyCocartesian_of_exists_isStronglyCocartesian p h f φ
    have : p.IsStronglyCocartesian g ψ :=
      isStronglyCocartesian_of_exists_isStronglyCocartesian p h g ψ
    inferInstance

/-- Canonical isomorphism between pushing forward along a composite `f ≫ g` and pushing forward
successively along `f` then `g`. -/
noncomputable def pushforwardPushforwardIso {p : 𝒳 ⥤ 𝒮} [IsOpfibered p]
    {R S T : 𝒮} {a : 𝒳} (ha : p.obj a = R) (f : R ⟶ S) (g : S ⟶ T) :
    pushforwardObj ha (f ≫ g) ≅ pushforwardObj (pushforwardObj_proj ha f) g :=
  codomainUniqueUpToIso p (f ≫ g) (pushforwardMap ha (f ≫ g))
    (pushforwardMap ha f ≫ pushforwardMap (pushforwardObj_proj ha f) g)

/-- Every covariant discrete opfibration is a Grothendieck opfibration. -/
theorem of_isDiscreteOpfibration (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] : p.IsOpfibered :=
  of_exists_isStronglyCocartesian fun a _ f ↦
    ⟨IsDiscreteOpfibration.liftObj p a f, IsDiscreteOpfibration.liftHom p a f, inferInstance⟩

/-- Grothendieck opfibration instance for any covariant discrete opfibration. -/
instance instIsOpfiberedOfIsDiscreteOpfibration (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] :
    p.IsOpfibered :=
  of_isDiscreteOpfibration p

/-- The identity functor `𝟭 𝒮` is a Grothendieck opfibration. -/
theorem id (𝒮 : Type*) [Category* 𝒮] : (𝟭 𝒮).IsOpfibered :=
  of_isDiscreteOpfibration (𝟭 𝒮)

/-- Grothendieck opfibration instance for the identity functor `𝟭 𝒮`. -/
instance instIsOpfiberedId (𝒮 : Type*) [Category* 𝒮] : (𝟭 𝒮).IsOpfibered :=
  id 𝒮

private lemma isHomLift_comp_functor_iff (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒴) {x y : 𝒳} {R T : 𝒴}
    (w : R ⟶ T) (φ : x ⟶ y) :
    (p ⋙ q).IsHomLift w φ ↔ q.IsHomLift w (p.map φ) where
  mp h := by subst_hom_lift (p ⋙ q) w φ; exact IsHomLift.map (p := q) (p.map φ)
  mpr h := by subst_hom_lift q w (p.map φ); exact IsHomLift.map (p := p ⋙ q) φ

private lemma isStronglyCocartesian_comp_functor (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒴)
    {R T : 𝒴} {a b : 𝒳} (w : R ⟶ T) (φ : a ⟶ b)
    [p.IsStronglyCocartesian (p.map φ) φ] [q.IsStronglyCocartesian w (p.map φ)] :
    (p ⋙ q).IsStronglyCocartesian w φ where
  toIsHomLift := (isHomLift_comp_functor_iff p q w φ).mpr inferInstance
  universal_property' {b'} v φ' hφ' := by
    have hqφ' : q.IsHomLift (w ≫ v) (p.map φ') := (isHomLift_comp_functor_iff p q (w ≫ v) φ').mp hφ'
    let g : p.obj b ⟶ p.obj b' := IsStronglyCocartesian.map q w (p.map φ) (g := v) rfl (p.map φ')
    have hg_fac : p.map φ ≫ g = p.map φ' :=
      IsStronglyCocartesian.fac q w (p.map φ) (g := v) rfl (p.map φ')
    let χ : b ⟶ b' := IsStronglyCocartesian.map p (p.map φ) φ (g := g) hg_fac.symm φ'
    have hχ_p : p.IsHomLift g χ :=
      IsStronglyCocartesian.map_isHomLift p (p.map φ) φ (g := g) hg_fac.symm φ'
    have hχ_map : p.map χ = g := (IsHomLift.eq_of_isHomLift p g χ).symm
    have hχ_pq : (p ⋙ q).IsHomLift v χ := by
      rw [isHomLift_comp_functor_iff, hχ_map]
      exact IsStronglyCocartesian.map_isHomLift q w (p.map φ) (g := v) rfl (p.map φ')
    refine ⟨χ, ⟨hχ_pq, IsStronglyCocartesian.fac p (p.map φ) φ (g := g) hg_fac.symm φ'⟩, ?_⟩
    rintro χ' ⟨hχ'_lift, hχ'_fac⟩
    have hqχ' : q.IsHomLift v (p.map χ') := (isHomLift_comp_functor_iff p q v χ').mp hχ'_lift
    have hpmap : p.map χ' = g := by
      apply IsStronglyCocartesian.map_uniq q w (p.map φ) (g := v) rfl (p.map φ')
      rw [← p.map_comp, hχ'_fac]
    have hpχ' : p.IsHomLift g χ' := by rw [← hpmap]; exact IsHomLift.map (p := p) χ'
    exact IsStronglyCocartesian.map_uniq p (p.map φ) φ (g := g) hg_fac.symm φ' χ' hχ'_fac

/-- Grothendieck opfibrations are closed under composition of functors. -/
theorem comp_functor (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒴) [p.IsOpfibered] [q.IsOpfibered] :
    (p ⋙ q).IsOpfibered := by
  refine of_exists_isStronglyCocartesian fun a T w ↦ ?_
  obtain ⟨S, u, hu⟩ := IsPreOpfibered.exists_isCocartesian' (p := q) w
  have hu_strong : q.IsStronglyCocartesian w u := inferInstance
  obtain ⟨b, φ, hφ⟩ := IsPreOpfibered.exists_isCocartesian' (p := p) u
  have hφ_strong : p.IsStronglyCocartesian u φ := inferInstance
  have hcod : p.obj b = S := IsHomLift.codomain_eq p u φ
  subst hcod
  have hu_eq : p.map φ = u := by simpa using IsHomLift.fac' p u φ
  rw [← hu_eq] at hφ_strong hu_strong
  exact ⟨b, φ, isStronglyCocartesian_comp_functor p q w φ⟩

/-- Grothendieck opfibration instance for the composite `p ⋙ q` of two opfibrations. -/
instance instIsOpfiberedComp (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒴) [p.IsOpfibered] [q.IsOpfibered] :
    (p ⋙ q).IsOpfibered :=
  comp_functor p q

end Functor.IsOpfibered

section DualityAndCocartesianFunctor

namespace Functor

/-- Functorial hom-lifts dualize cleanly under taking opposite categories and opposite functors. -/
lemma isHomLift_op_iff (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ where
  mp h := by
    have ha : p.obj a = R := op_injective (IsHomLift.codomain_eq p.op f.op φ.op)
    have hb : p.obj b = S := op_injective (IsHomLift.domain_eq p.op f.op φ.op)
    refine IsHomLift.of_fac p f φ ha hb ?_
    have hfac := IsHomLift.fac p.op f.op φ.op
    apply Quiver.Hom.op_inj
    simpa [op_comp, eqToHom_op] using hfac
  mpr h := by
    subst_hom_lift p f φ
    exact IsHomLift.map (p := p.op) φ.op

/-- A morphism `φ` is `p`-cocartesian over `f` if and only if `φ.op` is `p.op`-cartesian over
`f.op`. -/
lemma isCocartesian_iff_isCartesian_op (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    p.IsCocartesian f φ ↔ p.op.IsCartesian f.op φ.op where
  mp h :=
    { toIsHomLift := (isHomLift_op_iff p f φ).mpr h.toIsHomLift
      universal_property := fun {b'} ψ' hψ' ↦ by
        have hψ'_unop : p.IsHomLift f ψ'.unop :=
          (isHomLift_op_iff p f ψ'.unop).mp (by simpa using hψ')
        obtain ⟨χ, ⟨hχ_lift, hχ_fac⟩, hχ_uniq⟩ := h.universal_property ψ'.unop
        refine ⟨χ.op, ⟨(isHomLift_op_iff p (𝟙 S) χ).mpr hχ_lift, ?_⟩, ?_⟩
        · apply Quiver.Hom.unop_inj
          simpa using hχ_fac
        · rintro τ ⟨hτ_lift, hτ_fac⟩
          have hτ_unop : p.IsHomLift (𝟙 S) τ.unop :=
            (isHomLift_op_iff p (𝟙 S) τ.unop).mp (by simpa using hτ_lift)
          have heq : τ.unop = χ := hχ_uniq τ.unop ⟨hτ_unop, by
            have := congrArg Quiver.Hom.unop hτ_fac
            simpa using this⟩
          exact Quiver.Hom.unop_inj heq }
  mpr h :=
    { toIsHomLift := (isHomLift_op_iff p f φ).mp h.toIsHomLift
      universal_property := fun {b'} φ' hφ' ↦ by
        have hφ'_op : p.op.IsHomLift f.op φ'.op := (isHomLift_op_iff p f φ').mpr hφ'
        obtain ⟨τ, ⟨hτ_lift, hτ_fac⟩, hτ_uniq⟩ := h.universal_property φ'.op
        refine ⟨τ.unop, ⟨(isHomLift_op_iff p (𝟙 S) τ.unop).mp (by simpa using hτ_lift), ?_⟩, ?_⟩
        · apply Quiver.Hom.op_inj
          simpa using hτ_fac
        · rintro χ ⟨hχ_lift, hχ_fac⟩
          have hχ_op : p.op.IsHomLift (𝟙 (op S)) χ.op := (isHomLift_op_iff p (𝟙 S) χ).mpr hχ_lift
          have heq : χ.op = τ := hτ_uniq χ.op ⟨hχ_op, by
            have := congrArg Quiver.Hom.op hχ_fac
            simpa using this⟩
          exact Quiver.Hom.op_inj heq }

/-- A functor `p : 𝒳 ⥤ 𝒮` is pre-opfibered if and only if `p.op : 𝒳ᵒᵖ ⥤ 𝒮ᵒᵖ` is prefibered. -/
theorem isPreOpfibered_iff_isPreFibered_op (p : 𝒳 ⥤ 𝒮) :
    p.IsPreOpfibered ↔ p.op.IsPreFibered where
  mp h :=
    { exists_isCartesian' := fun {a} {R} f ↦ by
        obtain ⟨b, φ, hφ⟩ := h.exists_isCocartesian' f.unop
        exact ⟨op b, φ.op, (isCocartesian_iff_isCartesian_op p f.unop φ).mp hφ⟩ }
  mpr h :=
    { exists_isCocartesian' := fun {a} {S} f ↦ by
        obtain ⟨b, ψ, hψ⟩ := h.exists_isCartesian' f.op
        exact ⟨b.unop, ψ.unop,
          (isCocartesian_iff_isCartesian_op p f ψ.unop).mpr (by simpa using hψ)⟩ }

/-- A functor `p : 𝒳 ⥤ 𝒮` is a Grothendieck opfibration if and only if `p.op : 𝒳ᵒᵖ ⥤ 𝒮ᵒᵖ` is a
Grothendieck fibration. -/
theorem isOpfibered_iff_isFibered_op (p : 𝒳 ⥤ 𝒮) :
    p.IsOpfibered ↔ p.op.IsFibered where
  mp h :=
    { toIsPreFibered := (isPreOpfibered_iff_isPreFibered_op p).mp h.toIsPreOpfibered
      comp := fun {R S T} f g {a b c} φ ψ hφ hψ ↦ by
        have hψ' : p.IsCocartesian g.unop ψ.unop :=
          (isCocartesian_iff_isCartesian_op p g.unop ψ.unop).mpr (by simpa using hψ)
        have hφ' : p.IsCocartesian f.unop φ.unop :=
          (isCocartesian_iff_isCartesian_op p f.unop φ.unop).mpr (by simpa using hφ)
        have hcomp : p.IsCocartesian (g.unop ≫ f.unop) (ψ.unop ≫ φ.unop) :=
          IsOpfibered.comp g.unop f.unop ψ.unop φ.unop
        simpa using (isCocartesian_iff_isCartesian_op p (g.unop ≫ f.unop) (ψ.unop ≫ φ.unop)).mp
          hcomp }
  mpr h :=
    { toIsPreOpfibered := (isPreOpfibered_iff_isPreFibered_op p).mpr h.toIsPreFibered
      comp := fun {R S T} f g {a b c} φ ψ hφ hψ ↦ by
        have hφ' : p.op.IsCartesian f.op φ.op := (isCocartesian_iff_isCartesian_op p f φ).mp hφ
        have hψ' : p.op.IsCartesian g.op ψ.op := (isCocartesian_iff_isCartesian_op p g ψ).mp hψ
        have hcomp : p.op.IsCartesian (g.op ≫ f.op) (ψ.op ≫ φ.op) :=
          IsFibered.comp g.op f.op ψ.op φ.op
        exact (isCocartesian_iff_isCartesian_op p (f ≫ g) (φ ≫ ψ)).mpr hcomp }

/-- Given projections `p : 𝒳 ⥤ 𝒮` and `q : 𝒴 ⥤ 𝒯`, a functor `F : 𝒳 ⥤ 𝒴` is *cocartesian* (with
respect to `p` and `q`) if it maps every `p`-cocartesian morphism in `𝒳` to a `q`-cocartesian
morphism in `𝒴`. -/
def IsCocartesianFunctor (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴) : Prop :=
  ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b),
    p.IsCocartesian (p.map φ) φ → q.IsCocartesian (q.map (F.map φ)) (F.map φ)

/-- Unfolded characterization of `IsCocartesianFunctor p q F`. -/
@[grind =]
lemma isCocartesianFunctor_iff (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴) :
    IsCocartesianFunctor p q F ↔
      ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b),
        p.IsCocartesian (p.map φ) φ → q.IsCocartesian (q.map (F.map φ)) (F.map φ) := Iff.rfl

/-- The identity functor on `𝒳` is cocartesian with respect to any functor `p : 𝒳 ⥤ 𝒮`. -/
theorem IsCocartesianFunctor.id (p : 𝒳 ⥤ 𝒮) : IsCocartesianFunctor p p (𝟭 𝒳) :=
  fun _ _ _ hφ ↦ hφ

/-- Cocartesian functors are closed under composition. -/
theorem IsCocartesianFunctor.comp {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {r : 𝒵 ⥤ 𝒲}
    {F : 𝒳 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒵}
    (hF : IsCocartesianFunctor p q F) (hG : IsCocartesianFunctor q r G) :
    IsCocartesianFunctor p r (F ⋙ G) :=
  fun _ _ φ hφ ↦ hG (F.map φ) (hF φ hφ)

/-- Any functor into the total category of a covariant discrete opfibration is automatically
cocartesian. -/
theorem IsCocartesianFunctor.of_isDiscreteOpfibration (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯)
    [q.IsDiscreteOpfibration] (F : 𝒳 ⥤ 𝒴) : IsCocartesianFunctor p q F :=
  fun _ _ φ _ ↦ IsDiscreteOpfibration.isCocartesian q (q.map (F.map φ)) (F.map φ)

end Functor

end DualityAndCocartesianFunctor

end GrothendieckOpfibration

end CategoryTheory

namespace OrderHom

section PreorderOpfibration

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- A monotone map `f : α →o β` between preorders is an *opfibration* if for every `x : α` and
`y : β` with `f x ≤ y`, there exists a least element `x' ≥ x` with `f x' = y` in the sense that
`x' ≤ z` for every `z ≥ x` satisfying `y ≤ f z`. -/
def IsOpfibration (f : α →o β) : Prop :=
  ∀ (x : α) (y : β), f x ≤ y →
    ∃ x' : α, x ≤ x' ∧ f x' = y ∧ ∀ z : α, x ≤ z → y ≤ f z → x' ≤ z

/-- Explicit characterization of `OrderHom.IsOpfibration`. -/
@[simp, grind =]
lemma isOpfibration_iff (f : α →o β) :
    f.IsOpfibration ↔
      ∀ (x : α) (y : β), f x ≤ y →
        ∃ x' : α, x ≤ x' ∧ f x' = y ∧ ∀ z : α, x ≤ z → y ≤ f z → x' ≤ z :=
  Iff.rfl

/-- The identity order homomorphism `OrderHom.id` is an opfibration. -/
theorem IsOpfibration.id : (OrderHom.id : α →o α).IsOpfibration :=
  fun _ y h ↦ ⟨y, h, rfl, fun _ _ hyz ↦ hyz⟩

/-- Order-homomorphism opfibrations are closed under composition. -/
theorem IsOpfibration.comp {f : α →o β} {g : β →o γ}
    (hg : g.IsOpfibration) (hf : f.IsOpfibration) : (g.comp f).IsOpfibration := by
  intro x z hxz
  obtain ⟨y, hxy, hgy, hy_min⟩ := hg (f x) z hxz
  obtain ⟨x', hxx', hfx', hx'_min⟩ := hf x y hxy
  refine ⟨x', hxx', by simp [hfx', hgy], fun u hxu hzu ↦ ?_⟩
  exact hx'_min u hxu (hy_min (f u) (f.monotone hxu) hzu)

/-- The first projection `OrderHom.fst : α × β →o α` is an opfibration. -/
theorem isOpfibration_fst : (OrderHom.fst : α × β →o α).IsOpfibration :=
  fun x a h ↦ ⟨(a, x.2), ⟨h, le_rfl⟩, rfl, fun _ hxz haz ↦ ⟨haz, hxz.2⟩⟩

/-- The second projection `OrderHom.snd : α × β →o β` is an opfibration. -/
theorem isOpfibration_snd : (OrderHom.snd : α × β →o β).IsOpfibration :=
  fun x b h ↦ ⟨(x.1, b), ⟨le_rfl, h⟩, rfl, fun _ hxz hbz ↦ ⟨hxz.1, hbz⟩⟩

namespace IsOpfibration

/-- Chosen cocartesian lift of `y ≥ f x` along a preorder opfibration `f : α →o β`. -/
noncomputable def lift {f : α →o β} (hf : f.IsOpfibration) (x : α) (y : β) (h : f x ≤ y) : α :=
  Classical.choose (hf x y h)

/-- Definitional expansion of `OrderHom.IsOpfibration.lift`. -/
lemma lift_def {f : α →o β} (hf : f.IsOpfibration) (x : α) (y : β) (h : f x ≤ y) :
    hf.lift x y h = Classical.choose (hf x y h) := rfl

/-- The chosen lift `hf.lift x y h` lies above `x`. -/
lemma le_lift {f : α →o β} (hf : f.IsOpfibration) (x : α) (y : β) (h : f x ≤ y) :
    x ≤ hf.lift x y h :=
  (Classical.choose_spec (hf x y h)).1

/-- The chosen lift `hf.lift x y h` projects strictly to `y`. -/
@[simp, grind =]
lemma map_lift {f : α →o β} (hf : f.IsOpfibration) (x : α) (y : β) (h : f x ≤ y) :
    f (hf.lift x y h) = y :=
  (Classical.choose_spec (hf x y h)).2.1

/-- Universal minimality of the chosen lift `hf.lift x y h`. -/
lemma lift_le {f : α →o β} (hf : f.IsOpfibration) {x z : α} {y : β} (h : f x ≤ y)
    (hxz : x ≤ z) (hyz : y ≤ f z) : hf.lift x y h ≤ z :=
  (Classical.choose_spec (hf x y h)).2.2 z hxz hyz

/-- Monotonicity of `OrderHom.IsOpfibration.lift` in both arguments. -/
lemma lift_mono {f : α →o β} (hf : f.IsOpfibration) {x₁ x₂ : α} {y₁ y₂ : β}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (h₁ : f x₁ ≤ y₁) (h₂ : f x₂ ≤ y₂) :
    hf.lift x₁ y₁ h₁ ≤ hf.lift x₂ y₂ h₂ :=
  hf.lift_le h₁ (hx.trans (hf.le_lift x₂ y₂ h₂)) (by rw [hf.map_lift]; exact hy)

/-- For any opfibration `f : α →o β` and `x : α`, the image of the principal upper set `Set.Ici x`
under `f` equals `Set.Ici (f x)`. -/
theorem image_Ici_eq {f : α →o β} (hf : f.IsOpfibration) (x : α) :
    f '' Set.Ici x = Set.Ici (f x) := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    exact f.monotone hx'
  · intro hxy
    exact ⟨hf.lift x y hxy, hf.le_lift x y hxy, hf.map_lift x y hxy⟩

/-- The range of an order opfibration is an upper set. -/
theorem isUpperSet_range {f : α →o β} (hf : f.IsOpfibration) : IsUpperSet (Set.range f) := by
  rintro _ y hxy ⟨x, rfl⟩
  exact ⟨hf.lift x y hxy, hf.map_lift x y hxy⟩

/-- The image of any upper set under an order opfibration is an upper set. -/
theorem isUpperSet_image {f : α →o β} (hf : f.IsOpfibration) {s : Set α} (hs : IsUpperSet s) :
    IsUpperSet (f '' s) := by
  rintro _ y hxy ⟨x, hxs, rfl⟩
  exact ⟨hf.lift x y hxy, hs (hf.le_lift x y hxy) hxs, hf.map_lift x y hxy⟩

end IsOpfibration

section PartialOrderLift

variable {α' : Type*} [PartialOrder α']

/-- In a partial order domain, any element satisfying the cocartesian lift property equals
`hf.lift x y h`. -/
lemma IsOpfibration.lift_unique {f : α' →o β} (hf : f.IsOpfibration)
    {x x' : α'} {y : β} (h : f x ≤ y) (hx : x ≤ x') (hfx' : f x' = y)
    (hmin : ∀ z : α', x ≤ z → y ≤ f z → x' ≤ z) : hf.lift x y h = x' :=
  le_antisymm (hf.lift_le h hx (le_of_eq hfx'.symm))
    (hmin (hf.lift x y h) (hf.le_lift x y h) (le_of_eq (hf.map_lift x y h).symm))

/-- Lifting along the trivial inequality `f x ≤ f x` recovers `x` in a partial order. -/
@[simp, grind =]
lemma IsOpfibration.lift_self {f : α' →o β} (hf : f.IsOpfibration) (x : α') :
    hf.lift x (f x) le_rfl = x :=
  le_antisymm (hf.lift_le le_rfl le_rfl le_rfl) (hf.le_lift x (f x) le_rfl)

/-- Transitivity of cocartesian lifts along `f x ≤ y₁ ≤ y₂` in a partial order. -/
lemma IsOpfibration.lift_comp {f : α' →o β} (hf : f.IsOpfibration)
    (x : α') {y₁ y₂ : β} (h₁ : f x ≤ y₁) (h₂ : y₁ ≤ y₂) (h₂' : f (hf.lift x y₁ h₁) ≤ y₂) :
    hf.lift (hf.lift x y₁ h₁) y₂ h₂' = hf.lift x y₂ (h₁.trans h₂) := by
  apply le_antisymm
  · refine hf.lift_le h₂' ?_ (by rw [hf.map_lift])
    exact hf.lift_le h₁ (hf.le_lift x y₂ (h₁.trans h₂)) (by rw [hf.map_lift]; exact h₂)
  · exact hf.lift_le (h₁.trans h₂)
      ((hf.le_lift x y₁ h₁).trans (hf.le_lift (hf.lift x y₁ h₁) y₂ h₂'))
      (by rw [hf.map_lift])

/-- Chosen lifts along a composite opfibration `g.comp f` agree with iterated lifts along `g`
and `f` in a partial order domain. -/
lemma IsOpfibration.comp_lift {f : α' →o β} {g : β →o γ}
    (hg : g.IsOpfibration) (hf : f.IsOpfibration) (x : α') (z : γ) (h : g (f x) ≤ z) :
    (hg.comp hf).lift x z h = hf.lift x (hg.lift (f x) z h) (hg.le_lift (f x) z h) := by
  apply le_antisymm
  · refine (hg.comp hf).lift_le h (hf.le_lift _ _ _) ?_
    change z ≤ g (f (hf.lift x (hg.lift (f x) z h) (hg.le_lift (f x) z h)))
    rw [hf.map_lift, hg.map_lift]
  · refine hf.lift_le (hg.le_lift (f x) z h) ((hg.comp hf).le_lift x z h) ?_
    exact hg.lift_le h (f.monotone ((hg.comp hf).le_lift x z h))
      (le_of_eq ((hg.comp hf).map_lift x z h).symm)

end PartialOrderLift

section CategoricalBridge

open CategoryTheory

private lemma preorder_isHomLift_of_eq {f : α →o β} {x x' : α} {y y' : β}
    (u : y ⟶ y') (φ : x ⟶ x') (hx : f x = y) (hx' : f x' = y') :
    f.monotone.functor.IsHomLift u φ :=
  IsHomLift.of_fac f.monotone.functor u φ hx hx' (Subsingleton.elim _ _)

/-- Exact bridge theorem: a monotone map `f : α →o β` between preorders (in particular, between
partial orders) is an order opfibration if and only if its induced functor
`f.monotone.functor : α ⥤ β` is a Grothendieck opfibration. -/
theorem isOpfibration_iff_isOpfibered_functor (f : α →o β) :
    f.IsOpfibration ↔ f.monotone.functor.IsOpfibered where
  mp hf := by
    refine Functor.IsOpfibered.of_exists_isStronglyCocartesian fun x y u ↦ ?_
    obtain ⟨x', hxx', hfx', hmin⟩ := hf x y u.le
    refine ⟨x', homOfLE hxx', ?_⟩
    have hlift : f.monotone.functor.IsHomLift u (homOfLE hxx') :=
      preorder_isHomLift_of_eq u (homOfLE hxx') rfl hfx'
    refine
      { toIsHomLift := hlift
        universal_property' := fun {z} g φ' _ ↦ ?_ }
    have hx'z : x' ≤ z := hmin z φ'.le g.le
    refine ⟨homOfLE hx'z,
      ⟨preorder_isHomLift_of_eq g (homOfLE hx'z) hfx' rfl, Subsingleton.elim _ _⟩,
      fun χ _ ↦ Subsingleton.elim _ _⟩
  mpr hf := by
    intro x y hxy
    obtain ⟨x', φ, hφ⟩ := Functor.IsPreOpfibered.exists_isCocartesian'
      (p := f.monotone.functor) (homOfLE hxy)
    have hstrong : f.monotone.functor.IsStronglyCocartesian (homOfLE hxy) φ :=
      Functor.IsOpfibered.isStronglyCocartesian_of_isCocartesian f.monotone.functor
        (homOfLE hxy) φ
    have hfx' : f x' = y := IsHomLift.codomain_eq f.monotone.functor (homOfLE hxy) φ
    refine ⟨x', φ.le, hfx', fun z hxz hyz ↦ ?_⟩
    have hφ' : f.monotone.functor.IsHomLift (homOfLE hxy ≫ homOfLE hyz) (homOfLE hxz) :=
      preorder_isHomLift_of_eq (homOfLE hxy ≫ homOfLE hyz) (homOfLE hxz) rfl rfl
    obtain ⟨χ, _, _⟩ := hstrong.universal_property' (homOfLE hyz) (homOfLE hxz)
    exact χ.le

end CategoricalBridge

section CosieveAndFactorization

/-- Cosieve characterization: an injective monotone map `f : α →o β` is an opfibration if and only
if it reflects the order (`f x₁ ≤ f x₂ → x₁ ≤ x₂`) and its range is an upper set. -/
theorem isOpfibration_iff_reflects_le_and_isUpperSet_range {f : α →o β}
    (hf_inj : Function.Injective f) :
    f.IsOpfibration ↔ (∀ x₁ x₂ : α, f x₁ ≤ f x₂ → x₁ ≤ x₂) ∧ IsUpperSet (Set.range f) where
  mp hf := by
    refine ⟨fun x₁ x₂ h ↦ ?_, hf.isUpperSet_range⟩
    obtain ⟨x', hx₁, hfx', _⟩ := hf x₁ (f x₂) h
    rwa [hf_inj hfx'] at hx₁
  mpr := by
    rintro ⟨hrefl, hupper⟩ x y hxy
    obtain ⟨x', hfx'⟩ := hupper hxy ⟨x, rfl⟩
    refine ⟨x', hrefl x x' (by rwa [hfx']), hfx', fun z _ hyz ↦ hrefl x' z (by rwa [hfx'])⟩

/-- An order embedding `e : α ↪o β` is an opfibration if and only if its range is an upper set. -/
theorem isOpfibration_orderEmbedding_iff (e : α ↪o β) :
    e.toOrderHom.IsOpfibration ↔ IsUpperSet (Set.range e) := by
  rw [isOpfibration_iff_reflects_le_and_isUpperSet_range e.injective]
  exact and_iff_right fun _ _ h ↦ e.le_iff_le.mp h

/-- Restriction of a monotone map `f : α →o β` to the preimage subtype `{x : α // f x ∈ s}` into
`s`. -/
def restrictPreimage (f : α →o β) (s : Set β) : {x : α // f x ∈ s} →o s where
  toFun x := ⟨f x.val, x.property⟩
  monotone' _ _ h := f.monotone h

/-- Definitional expansion of `OrderHom.restrictPreimage`. -/
lemma restrictPreimage_def (f : α →o β) (s : Set β) :
    f.restrictPreimage s = ⟨fun x ↦ ⟨f x.val, x.property⟩, fun _ _ h ↦ f.monotone h⟩ := rfl

/-- Evaluation of `OrderHom.restrictPreimage`. -/
@[simp, grind =]
lemma restrictPreimage_apply (f : α →o β) (s : Set β) (x : {x : α // f x ∈ s}) :
    f.restrictPreimage s x = ⟨f x.val, x.property⟩ := rfl

/-- Restricting an order opfibration `f : α →o β` to the preimage of any subset `s : Set β`
(in particular, any upper set) yields an opfibration `{x : α // f x ∈ s} →o s`. -/
theorem IsOpfibration.restrictPreimage {f : α →o β} (hf : f.IsOpfibration) (s : Set β) :
    (f.restrictPreimage s).IsOpfibration := by
  rintro ⟨x, hxs⟩ ⟨y, hys⟩ hxy
  obtain ⟨x', hxx', hfx', hmin⟩ := hf x y hxy
  refine ⟨⟨x', hfx'.symm ▸ hys⟩, hxx', Subtype.ext hfx', fun ⟨z, hzs⟩ hxz hyz ↦ hmin z hxz hyz⟩

/-- For any monotone map `f : α →o β` and upper set `s : Set β`, the subtype inclusion
`{x : α // f x ∈ s} →o α` is an injective order opfibration. -/
theorem IsOpfibration.subtype_preimage (f : α →o β) {s : Set β} (hs : IsUpperSet s) :
    (OrderEmbedding.subtype (fun x : α ↦ f x ∈ s)).toOrderHom.IsOpfibration := by
  rw [isOpfibration_orderEmbedding_iff]
  rintro x x' hxx' ⟨⟨a, has⟩, rfl⟩
  exact ⟨⟨x', hs (f.monotone hxx') has⟩, rfl⟩

/-- Factorization through an injective monotone map (in particular, a cosieve inclusion): if
`f : α →o β` is an opfibration, `g : γ →o β` is injective, and `g.comp m = f`, then `m : α →o γ`
is an opfibration. -/
theorem IsOpfibration.of_comp_injective {f : α →o β} {g : γ →o β} {m : α →o γ}
    (hf : f.IsOpfibration) (hg_inj : Function.Injective g) (hm : g.comp m = f) :
    m.IsOpfibration := by
  intro x c hxc
  have hgm : ∀ a : α, g (m a) = f a := fun a ↦ DFunLike.congr_fun hm a
  have hfx : f x ≤ g c := by rw [← hgm x]; exact g.monotone hxc
  obtain ⟨x', hxx', hfx', hmin⟩ := hf x (g c) hfx
  refine ⟨x', hxx', hg_inj ((hgm x').trans hfx'), fun z hxz hcz ↦ ?_⟩
  exact hmin z hxz (by rw [← hgm z]; exact g.monotone hcz)

end CosieveAndFactorization

end PreorderOpfibration

section OrderOpfibrationWitnesses

/-- Nontrivial positive witness for `OrderHom.IsOpfibration`: `OrderHom.id` on `ℤ`. -/
theorem isOpfibration_id_int : (OrderHom.id : ℤ →o ℤ).IsOpfibration :=
  OrderHom.IsOpfibration.id

/-- Nontrivial non-injective positive witness for `OrderHom.IsOpfibration`: `OrderHom.fst` on
`ℤ × ℤ`. -/
theorem isOpfibration_fst_int :
    (OrderHom.fst : ℤ × ℤ →o ℤ).IsOpfibration ∧
      ¬ Function.Injective (OrderHom.fst : ℤ × ℤ →o ℤ) := by
  refine ⟨OrderHom.isOpfibration_fst, fun hinj ↦ ?_⟩
  have heq : ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) := hinj rfl
  exact Int.zero_ne_one (congrArg Prod.snd heq)

/-- Nontrivial negative witness for `OrderHom.IsOpfibration`: the constant map `0` on `ℤ` is not
an opfibration. -/
theorem not_isOpfibration_const_int : ¬ (OrderHom.const ℤ (0 : ℤ)).IsOpfibration := by
  intro h
  obtain ⟨_, _, h01, _⟩ := h (0 : ℤ) 1 (by decide)
  exact Int.zero_ne_one h01

end OrderOpfibrationWitnesses

end OrderHom

namespace CategoryTheory

section OpfibrationWitnesses

/-- Nontrivial positive witness for `Functor.IsOpfibered` (and `Functor.IsPreOpfibered`) with a
non-injective object assignment: `OrderHom.fst.monotone.functor : ℤ × ℤ ⥤ ℤ`. -/
theorem exists_nontrivial_isOpfibered :
    ∃ (𝒮 𝒳 : Type) (_ : Nontrivial 𝒮) (_ : Nontrivial 𝒳) (_ : SmallCategory 𝒮)
      (_ : SmallCategory 𝒳) (p : 𝒳 ⥤ 𝒮),
      ¬ Function.Injective p.obj ∧ p.IsOpfibered :=
  ⟨ℤ, ℤ × ℤ, inferInstance, inferInstance, Preorder.smallCategory ℤ,
    Preorder.smallCategory (ℤ × ℤ),
    (OrderHom.fst : ℤ × ℤ →o ℤ).monotone.functor,
    OrderHom.isOpfibration_fst_int.2,
    (OrderHom.isOpfibration_iff_isOpfibered_functor (OrderHom.fst : ℤ × ℤ →o ℤ)).mp
      OrderHom.isOpfibration_fst⟩

/-- Nontrivial negative witness for `Functor.IsPreOpfibered` (and hence `Functor.IsOpfibered`):
the constant functor `(OrderHom.const ℤ (0 : ℤ)).monotone.functor : ℤ ⥤ ℤ` has no cocartesian lift
of `0 ≤ 1`. -/
theorem exists_nontrivial_not_isPreOpfibered :
    ∃ (𝒮 𝒳 : Type) (_ : Nontrivial 𝒮) (_ : Nontrivial 𝒳) (_ : SmallCategory 𝒮)
      (_ : SmallCategory 𝒳) (p : 𝒳 ⥤ 𝒮), ¬ p.IsPreOpfibered := by
  let c : ℤ ⥤ ℤ := (OrderHom.const ℤ (0 : ℤ)).monotone.functor
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, Preorder.smallCategory ℤ,
    Preorder.smallCategory ℤ, c, fun h ↦ ?_⟩
  let u : c.obj 0 ⟶ (1 : ℤ) := homOfLE (by decide : (0 : ℤ) ≤ 1)
  obtain ⟨b, φ, hφ⟩ := h.exists_isCocartesian' u
  have hb : (0 : ℤ) = 1 := @IsHomLift.codomain_eq _ _ _ _ c _ _ _ _ u φ hφ.toIsHomLift
  exact Int.zero_ne_one hb

/-- Nontrivial positive witness for `Functor.IsCocartesianFunctor`: the projection
`OrderHom.fst.monotone.functor : ℤ × ℤ ⥤ ℤ` into `𝟭 ℤ`. -/
theorem exists_nontrivial_isCocartesianFunctor :
    ∃ (𝒳 𝒴 𝒮 𝒯 : Type) (_ : Nontrivial 𝒳) (_ : Nontrivial 𝒴) (_ : SmallCategory 𝒳)
      (_ : SmallCategory 𝒴) (_ : SmallCategory 𝒮) (_ : SmallCategory 𝒯)
      (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴), Functor.IsCocartesianFunctor p q F :=
  let p := (OrderHom.fst : ℤ × ℤ →o ℤ).monotone.functor
  ⟨ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance,
    Preorder.smallCategory (ℤ × ℤ), Preorder.smallCategory ℤ,
    Preorder.smallCategory ℤ, Preorder.smallCategory ℤ, p, 𝟭 ℤ, p,
    @Functor.IsCocartesianFunctor.of_isDiscreteOpfibration _ _ _ _
      (Preorder.smallCategory ℤ) (Preorder.smallCategory (ℤ × ℤ))
      (Preorder.smallCategory ℤ) (Preorder.smallCategory ℤ) p (𝟭 ℤ) inferInstance p⟩

/-- Nontrivial negative witness for `Functor.IsCocartesianFunctor`: the identity functor `𝟭 ℤ`
from `𝟭 ℤ` to the constant functor `ℤ ⥤ ℤ` at `0` sends the cocartesian morphism `0 ≤ 1` to a
non-cocartesian morphism over `𝟙 0`. -/
theorem exists_nontrivial_not_isCocartesianFunctor :
    ∃ (𝒳 𝒴 𝒮 𝒯 : Type) (_ : Nontrivial 𝒳) (_ : Nontrivial 𝒴) (_ : SmallCategory 𝒳)
      (_ : SmallCategory 𝒴) (_ : SmallCategory 𝒮) (_ : SmallCategory 𝒯)
      (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴), ¬ Functor.IsCocartesianFunctor p q F := by
  let q : ℤ ⥤ ℤ := (OrderHom.const ℤ (0 : ℤ)).monotone.functor
  refine ⟨ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, Preorder.smallCategory ℤ,
    Preorder.smallCategory ℤ, Preorder.smallCategory ℤ, Preorder.smallCategory ℤ,
    𝟭 ℤ, q, 𝟭 ℤ, fun hF ↦ ?_⟩
  let φ : (0 : ℤ) ⟶ 1 := homOfLE (by decide : (0 : ℤ) ≤ 1)
  have hφ : (𝟭 ℤ).IsCocartesian ((𝟭 ℤ).map φ) φ :=
    Functor.IsDiscreteOpfibration.isCocartesian (𝟭 ℤ) ((𝟭 ℤ).map φ) φ
  have hqφ : q.IsCocartesian (q.map φ) φ := hF φ hφ
  have h0 : q.IsHomLift (q.map φ) (𝟙 (0 : ℤ)) :=
    IsHomLift.of_fac q (q.map φ) (𝟙 (0 : ℤ)) rfl rfl (Subsingleton.elim _ _)
  obtain ⟨χ, _, _⟩ := hqφ.universal_property (𝟙 (0 : ℤ))
  exact (by decide : ¬ (1 : ℤ) ≤ 0) χ.le

end OpfibrationWitnesses

end CategoryTheory
