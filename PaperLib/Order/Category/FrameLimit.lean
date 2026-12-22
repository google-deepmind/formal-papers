module

public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Order.Category.CompleteLat
public import Mathlib.Topology.Category.Locale

import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Limits in Categories of Complete Lattices and Frames, Colimits of Locales, and Initial Frames

Develops isomorphism reflection, explicit section-carrier limit cones, small completeness, and
forgetful limit preservation for the categories `CompleteLat` of complete lattices and `Frm` of
frames, deduces small cocompleteness of the opposite category `Locale` of locales, and characterizes
the terminal and initial objects of `Frm` together with the resulting obstruction to preservation of
empty colimits by `forget Frm` and `forget CompleteLat`.

## Main declarations

- `CompleteLat.orderIsoOfBijective`, `CompleteLat.instReflectsIsomorphismsForget`,
  `CompleteLat.isIso_iff_bijective`: bijective complete lattice morphisms are order isomorphisms and
  isomorphisms in `CompleteLat`.
- `CompleteLat.CompleteLatLimitCarrier`, `CompleteLat.completeLatLimitCone`,
  `CompleteLat.isLimitCompleteLatLimitCone`, `CompleteLat.instHasLimitsOfShape`,
  `CompleteLat.instHasLimits`, `CompleteLat.instPreservesLimitsOfShapeForget`,
  `CompleteLat.instPreservesLimitsForget`: compatible-section limit carrier with coordinatewise
  suprema and infima, limit cones, small completeness of `CompleteLat`, and preservation of limits
  by `forget CompleteLat`.
- `Frm.instHasForgetToBddDistLat`, `Frm.forget_bddDistLat_lat_eq_forget_lat`,
  `Frm.orderIsoOfBijective`, `Frm.instReflectsIsomorphismsForget`, `Frm.isIso_iff_bijective`:
  forgetful functor `Frm ⥤ BddDistLat` compatible with `Frm ⥤ Lat`, and reflection of isomorphisms
  by `forget Frm`.
- `Frm.FrmLimitCarrier`, `Frm.frmLimitCone`, `Frm.isLimitFrmLimitCone`, `Frm.instHasLimitsOfShape`,
  `Frm.instHasLimits`, `Frm.instPreservesLimitsOfShapeForget`, `Frm.instPreservesLimitsForget`:
  compatible-section frame limit carrier with coordinatewise finite meets and arbitrary joins (and
  infima given by suprema of lower bounds in the carrier), limit cones, small completeness of `Frm`,
  and preservation of limits by `forget Frm`.
- `Locale.instHasColimitsOfShape`, `Locale.instHasColimits`: small cocompleteness of `Locale` by
  duality from `Frm`.
- `ULift.instHImp`, `ULift.instFrame`, `Frm.toTerminalHom`, `Frm.isTerminalPUnit`,
  `Frm.fromInitialFrameHom`, `Frm.frameHom_ulift_prop_ext`, `Frm.fromInitialHom`,
  `Frm.isInitialProp`, `Frm.instNontrivialProp`, `Frm.isEmpty_isInitial_forget_prop`,
  `Frm.not_preservesColimitsOfShape_empty_forget`: universe-lifted frame instances, terminal frame
  `PUnit`, initial two-element frame `ULift Prop`, nontriviality of the initial frame, and failure
  of `forget Frm` to preserve empty colimits.

## References

* Partha Pratim Ghosh, *Internal Neighbourhood Structures III: Finite Sum of Subobjects*,
  arXiv:2012.03125 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite Order

/-! ### Isomorphisms and limits in `CompleteLat` -/

namespace CompleteLat

section Isomorphisms

/-- A bijective morphism in `CompleteLat` induces an order isomorphism on underlying complete
lattices. -/
noncomputable def orderIsoOfBijective {X Y : CompleteLat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : X ≃o Y where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {x y} := by
    calc f x ≤ f y ↔ f x ⊓ f y = f x := inf_eq_left.symm
      _ ↔ f (x ⊓ y) = f x := by rw [map_inf]
      _ ↔ x ⊓ y = x := hf.injective.eq_iff
      _ ↔ x ≤ y := inf_eq_left

/-- Unfolding equation for `CompleteLat.orderIsoOfBijective` as a function. -/
theorem orderIsoOfBijective_def {X Y : CompleteLat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : ⇑(orderIsoOfBijective f hf) = ⇑f := rfl

@[simp, grind =]
lemma orderIsoOfBijective_apply {X Y : CompleteLat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) :
    orderIsoOfBijective f hf x = f x := rfl

@[simp, grind =]
lemma orderIsoOfBijective_symm_apply {X Y : CompleteLat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) :
    (orderIsoOfBijective f hf).symm (f x) = x :=
  (orderIsoOfBijective f hf).symm_apply_apply x

@[simp, grind =]
lemma apply_orderIsoOfBijective_symm {X Y : CompleteLat.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (y : Y) :
    f ((orderIsoOfBijective f hf).symm y) = y :=
  (orderIsoOfBijective f hf).apply_symm_apply y

/-- The forgetful functor `forget CompleteLat` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget CompleteLat.{u}).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [CategoryTheory.isIso_iff_bijective] at hf
    have hhom : (Iso.mk (orderIsoOfBijective f hf)).hom = f := by ext x; rfl
    exact hhom ▸ (Iso.mk (orderIsoOfBijective f hf)).isIso_hom

/-- A morphism in `CompleteLat` is an isomorphism if and only if its underlying function is
bijective. -/
theorem isIso_iff_bijective {X Y : CompleteLat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f := by
  rw [← isIso_iff_of_reflects_iso f (forget CompleteLat.{u}), CategoryTheory.isIso_iff_bijective]
  rfl

/-- Preimage under Boolean negation on the four-element complete lattice `Set Bool` is a
non-identity isomorphism in `CompleteLat`. -/
theorem isIso_setPreimage_not :
    IsIso (ConcreteCategory.ofHom (CompleteLatticeHom.setPreimage (!·)) :
      CompleteLat.of (Set Bool) ⟶ CompleteLat.of (Set Bool)) :=
  (isIso_iff_bijective _).mpr
    (Function.Involutive.bijective fun S ↦ by ext b; cases b <;> simp)

/-- Preimage under a constant map on the nontrivial four-element complete lattice `Set Bool` is not
an isomorphism in `CompleteLat`. -/
theorem not_isIso_setPreimage_const :
    ¬ IsIso (ConcreteCategory.ofHom (CompleteLatticeHom.setPreimage (fun _ : Bool ↦ true)) :
      CompleteLat.of (Set Bool) ⟶ CompleteLat.of (Set Bool)) := by
  rw [isIso_iff_bijective]
  intro hf
  have heq : ({true} : Set Bool) = Set.univ :=
    hf.injective (by ext b; simp)
  have hmem : false ∈ ({true} : Set Bool) := heq.symm ▸ Set.mem_univ false
  simp at hmem

end Isomorphisms

section Limits

/-- Carrier of the limit cone of a diagram `D : J ⥤ CompleteLat`, consisting of compatible
sections across the vertices of `J`. -/
structure CompleteLatLimitCarrier {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{u}) : Type (max v u) where
  /-- Coordinate family of elements at each vertex `j : J`. -/
  val : ∀ j : J, D.obj j
  /-- Compatibility of the section along every morphism in `J`. -/
  prop : ∀ {i j : J} (f : i ⟶ j), D.map f (val i) = val j

namespace CompleteLatLimitCarrier

variable {J : Type v} [Category.{w} J] {D : J ⥤ CompleteLat.{u}}

/-- Two compatible sections in `CompleteLatLimitCarrier D` are equal if all coordinates agree. -/
@[ext]
lemma ext {x y : CompleteLatLimitCarrier D} (h : ∀ j, x.val j = y.val j) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

/-- Coordinatewise complete lattice structure on `CompleteLatLimitCarrier D`, using the fact that
transition morphisms in `CompleteLat` preserve arbitrary suprema and infima. -/
instance instCompleteLattice : CompleteLattice (CompleteLatLimitCarrier D) where
  le x y := ∀ j, x.val j ≤ y.val j
  le_refl x j := le_refl (x.val j)
  le_trans _ _ _ hxy hyz j := (hxy j).trans (hyz j)
  le_antisymm _ _ hxy hyx := ext fun j ↦ le_antisymm (hxy j) (hyx j)
  top := ⟨fun _ ↦ ⊤, fun _ ↦ map_top _⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ ⊥, fun _ ↦ map_bot _⟩
  bot_le _ _ := bot_le
  sup x y := ⟨fun j ↦ x.val j ⊔ y.val j, fun f ↦ by rw [map_sup, x.prop f, y.prop f]⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hxz hyz j := sup_le (hxz j) (hyz j)
  inf x y := ⟨fun j ↦ x.val j ⊓ y.val j, fun f ↦ by rw [map_inf, x.prop f, y.prop f]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hzx hzy j := le_inf (hzx j) (hzy j)
  sSup S := ⟨fun j ↦ sSup ((fun x : CompleteLatLimitCarrier D ↦ x.val j) '' S), fun f ↦ by
    rw [map_sSup, Set.image_image]
    simp_rw [fun x : CompleteLatLimitCarrier D ↦ x.prop f]⟩
  isLUB_sSup S := ⟨fun x hx j ↦ le_sSup ⟨x, hx, rfl⟩,
    fun b hb j ↦ sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact hb hx j⟩
  sInf S := ⟨fun j ↦ sInf ((fun x : CompleteLatLimitCarrier D ↦ x.val j) '' S), fun f ↦ by
    rw [map_sInf, Set.image_image]
    simp_rw [fun x : CompleteLatLimitCarrier D ↦ x.prop f]⟩
  isGLB_sInf S := ⟨fun x hx j ↦ sInf_le ⟨x, hx, rfl⟩,
    fun b hb j ↦ le_sInf <| by rintro _ ⟨x, hx, rfl⟩; exact hb hx j⟩

/-- Pointwise characterization of the partial order on `CompleteLatLimitCarrier D`. -/
theorem le_def {x y : CompleteLatLimitCarrier D} :
    x ≤ y ↔ ∀ j, x.val j ≤ y.val j := Iff.rfl

@[simp, grind =]
lemma val_top (j : J) : (⊤ : CompleteLatLimitCarrier D).val j = ⊤ := rfl

@[simp, grind =]
lemma val_bot (j : J) : (⊥ : CompleteLatLimitCarrier D).val j = ⊥ := rfl

@[simp, grind =]
lemma val_sup (x y : CompleteLatLimitCarrier D) (j : J) :
    (x ⊔ y).val j = x.val j ⊔ y.val j := rfl

@[simp, grind =]
lemma val_inf (x y : CompleteLatLimitCarrier D) (j : J) :
    (x ⊓ y).val j = x.val j ⊓ y.val j := rfl

@[simp, grind =]
lemma val_sSup (S : Set (CompleteLatLimitCarrier D)) (j : J) :
    (sSup S).val j = sSup ((fun x ↦ x.val j) '' S) := rfl

@[simp, grind =]
lemma val_sInf (S : Set (CompleteLatLimitCarrier D)) (j : J) :
    (sInf S).val j = sInf ((fun x ↦ x.val j) '' S) := rfl

@[simp, grind =]
lemma val_iSup {ι : Sort*} (g : ι → CompleteLatLimitCarrier D) (j : J) :
    (⨆ i, g i).val j = ⨆ i, (g i).val j := by
  rw [iSup, val_sSup, ← Set.range_comp, ← iSup]
  rfl

@[simp, grind =]
lemma val_iInf {ι : Sort*} (g : ι → CompleteLatLimitCarrier D) (j : J) :
    (⨅ i, g i).val j = ⨅ i, (g i).val j := by
  rw [iInf, val_sInf, ← Set.range_comp, ← iInf]
  rfl

/-- Evaluation at vertex `j : J` as a `CompleteLatticeHom` on `CompleteLatLimitCarrier D`. -/
def πHom (j : J) : CompleteLatticeHom (CompleteLatLimitCarrier D) (D.obj j) where
  toFun x := x.val j
  map_sSup' _ := rfl
  map_sInf' _ := rfl

/-- Unfolding equation for `CompleteLatLimitCarrier.πHom`. -/
theorem πHom_def (j : J) :
    ⇑(πHom (D := D) j) = fun x : CompleteLatLimitCarrier D ↦ x.val j := rfl

@[simp, grind =]
lemma πHom_apply (j : J) (x : CompleteLatLimitCarrier D) :
    πHom j x = x.val j := rfl

end CompleteLatLimitCarrier

/-- Explicit limit cone of a diagram `D : J ⥤ CompleteLat` with apex `CompleteLatLimitCarrier D`. -/
@[simps]
def completeLatLimitCone {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{max v u}) : Cone D where
  pt := CompleteLat.of (CompleteLatLimitCarrier D)
  π :=
    { app j := ConcreteCategory.ofHom (CompleteLatLimitCarrier.πHom j)
      naturality _ _ f := by ext x; exact (x.prop f).symm }

/-- Universal complete lattice homomorphism from the apex of a cone `c : Cone D` into
`CompleteLatLimitCarrier D`. -/
def completeLatConeLiftHom {J : Type v} [Category.{w} J] {D : J ⥤ CompleteLat.{max v u}}
    (c : Cone D) : CompleteLatticeHom c.pt (CompleteLatLimitCarrier D) where
  toFun x := ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩
  map_sSup' S := by
    ext j
    simp only [CompleteLatLimitCarrier.val_sSup, map_sSup, Set.image_image]
  map_sInf' S := by
    ext j
    simp only [CompleteLatLimitCarrier.val_sInf, map_sInf, Set.image_image]

/-- Unfolding equation for `CompleteLat.completeLatConeLiftHom`. -/
theorem completeLatConeLiftHom_def {J : Type v} [Category.{w} J] {D : J ⥤ CompleteLat.{max v u}}
    (c : Cone D) (x : c.pt) :
    completeLatConeLiftHom c x =
      ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ := rfl

@[simp, grind =]
lemma completeLatConeLiftHom_apply_val {J : Type v} [Category.{w} J]
    {D : J ⥤ CompleteLat.{max v u}} (c : Cone D) (x : c.pt) (j : J) :
    (completeLatConeLiftHom c x).val j = c.π.app j x := rfl

/-- The compatible-section cone `completeLatLimitCone D` is a limit cone in `CompleteLat`. -/
def isLimitCompleteLatLimitCone {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{max v u}) : IsLimit (completeLatLimitCone D) where
  lift c := ConcreteCategory.ofHom (completeLatConeLiftHom c)
  fac _ _ := CompleteLatticeHom.ext fun _ ↦ rfl
  uniq _ _ hm :=
    ConcreteCategory.hom_ext _ _ fun x ↦
      CompleteLatLimitCarrier.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

@[simp]
lemma isLimitCompleteLatLimitCone_lift {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{max v u}) (c : Cone D) :
    (isLimitCompleteLatLimitCone D).lift c =
      ConcreteCategory.ofHom (completeLatConeLiftHom c) := rfl

private instance instHasLimitsOfShapeSameUniv (J : Type u) [Category.{w} J] :
    HasLimitsOfShape J CompleteLat.{u} where
  has_limit D := ⟨completeLatLimitCone D, isLimitCompleteLatLimitCone D⟩

/-- The category `CompleteLat.{u}` has limits of every `u`-small diagram shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J CompleteLat.{u} :=
  hasLimitsOfShape_of_equivalence (Shrink.equivalence.{u} J).symm

/-- The category `CompleteLat.{u}` has all small limits. -/
instance instHasLimits : HasLimits CompleteLat.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- The image of `completeLatLimitCone D` under `forget CompleteLat` is a limit cone in `Type`. -/
def isLimitForgetMapCone {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{max v u}) :
    IsLimit ((forget CompleteLat).mapCone (completeLatLimitCone D)) where
  lift c := TypeCat.ofHom fun x ↦
    (⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ :
      CompleteLatLimitCarrier D)
  fac _ _ := rfl
  uniq _ m hm := by
    ext x
    exact CompleteLatLimitCarrier.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

/-- Coordinate evaluation of the universal lift for `isLimitForgetMapCone` in `CompleteLat`. -/
theorem isLimitForgetMapCone_lift_apply_val {J : Type v} [Category.{w} J]
    (D : J ⥤ CompleteLat.{max v u})
    (c : Cone (D ⋙ forget CompleteLat)) (x : c.pt) (j : J) :
    CompleteLatLimitCarrier.val ((isLimitForgetMapCone D).lift c x) j = c.π.app j x := rfl

private noncomputable instance instPreservesLimitsOfShapeForgetSameUniv
    (J : Type u) [Category.{w} J] :
    PreservesLimitsOfShape J (forget CompleteLat.{u}) where
  preservesLimit {D} :=
    preservesLimit_of_preserves_limit_cone
      (isLimitCompleteLatLimitCone D) (isLimitForgetMapCone D)

/-- The forgetful functor `forget CompleteLat.{u}` preserves limits of every `u`-small shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForget
    (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesLimitsOfShape J (forget CompleteLat.{u}) :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget CompleteLat.{u})

/-- The forgetful functor `forget CompleteLat.{u}` preserves all small limits. -/
noncomputable instance instPreservesLimitsForget :
    PreservesLimits (forget CompleteLat.{u}) where
  preservesLimitsOfShape := inferInstance

/-- Unique complete lattice homomorphism from `ULift.{u} Prop` into any complete lattice `L`,
sending `p` to `⨆ (_ : p.down), ⊤`. -/
def fromInitialCompleteLatticeHom (L : Type*) [CompleteLattice L] :
    CompleteLatticeHom (ULift.{u} Prop) L where
  toFun p := ⨆ (_ : p.down), ⊤
  map_sSup' S := by
    by_cases h : ∃ p ∈ S, p.down
    · obtain ⟨p, hpS, hp⟩ := h
      have hs : (sSup S).down := by
        rw [ULift.down_sSup, sSup_Prop_eq]
        exact ⟨p.down, hpS, hp⟩
      rw [iSup_pos hs, eq_comm, eq_top_iff]
      exact le_sSup ⟨p, hpS, by simp [hp]⟩
    · push Not at h
      have hs : ¬ (sSup S).down := by
        rw [ULift.down_sSup, sSup_Prop_eq]
        rintro ⟨q, hqS, hq⟩
        exact h ⟨q⟩ hqS hq
      rw [iSup_neg hs, eq_comm, eq_bot_iff]
      refine sSup_le ?_
      rintro _ ⟨p, hpS, rfl⟩
      simp [h p hpS]
  map_sInf' S := by
    by_cases h : ∀ p ∈ S, p.down
    · have hs : (sInf S).down := by
        rw [ULift.down_sInf, sInf_Prop_eq]
        exact fun q hqS ↦ h ⟨q⟩ hqS
      rw [iSup_pos hs, eq_comm, eq_top_iff]
      refine le_sInf ?_
      rintro _ ⟨p, hpS, rfl⟩
      simp [h p hpS]
    · push Not at h
      obtain ⟨p, hpS, hp⟩ := h
      have hs : ¬ (sInf S).down := by
        rw [ULift.down_sInf, sInf_Prop_eq]
        intro hall
        exact hp (hall p.down hpS)
      rw [iSup_neg hs, eq_comm, eq_bot_iff]
      exact sInf_le ⟨p, hpS, by simp [hp]⟩

/-- Unfolding equation for `CompleteLat.fromInitialCompleteLatticeHom`. -/
theorem fromInitialCompleteLatticeHom_def (L : Type*) [CompleteLattice L] (p : ULift.{u} Prop) :
    fromInitialCompleteLatticeHom L p = ⨆ (_ : p.down), ⊤ := rfl

@[simp, grind =]
lemma fromInitialCompleteLatticeHom_apply (L : Type*) [CompleteLattice L] (p : ULift.{u} Prop) :
    fromInitialCompleteLatticeHom L p = ⨆ (_ : p.down), ⊤ := rfl

/-- Any two complete lattice homomorphisms out of `ULift.{u} Prop` are equal. -/
theorem completeLatticeHom_ulift_prop_ext {L : Type*} [CompleteLattice L]
    (f g : CompleteLatticeHom (ULift.{u} Prop) L) : f = g := by
  ext p
  by_cases hp : p.down
  · have htop : p = ⊤ := ULift.ext (eq_true hp)
    rw [htop, map_top, map_top]
  · have hbot : p = ⊥ := ULift.ext (eq_false hp)
    rw [hbot, map_bot, map_bot]

/-- Unique morphism in `CompleteLat.{u}` from `CompleteLat.of (ULift.{u} Prop)` to `X`. -/
def fromInitialHom (X : CompleteLat.{u}) : CompleteLat.of (ULift.{u} Prop) ⟶ X :=
  ConcreteCategory.ofHom (fromInitialCompleteLatticeHom X)

/-- Unfolding equation for `CompleteLat.fromInitialHom`. -/
theorem fromInitialHom_def (X : CompleteLat.{u}) :
    fromInitialHom X = ConcreteCategory.ofHom (fromInitialCompleteLatticeHom X) := rfl

@[simp, grind =]
lemma fromInitialHom_apply (X : CompleteLat.{u}) (p : ULift.{u} Prop) :
    fromInitialHom X p = ⨆ (_ : p.down), ⊤ := rfl

/-- The lifted two-element lattice `CompleteLat.of (ULift.{u} Prop)` is initial in
`CompleteLat.{u}`. -/
def isInitialProp : IsInitial (CompleteLat.of (ULift.{u} Prop)) :=
  IsInitial.ofUniqueHom fromInitialHom fun _ _ ↦ completeLatticeHom_ulift_prop_ext _ _

/-- The forgetful functor `forget CompleteLat.{u}` does not preserve colimits over any empty index
category `J`. -/
theorem not_preservesColimitsOfShape_empty_forget (J : Type v) [Category.{w} J] [IsEmpty J] :
    ¬ PreservesColimitsOfShape J (forget CompleteLat.{u}) := by
  intro hPres
  let E : J ⥤ CompleteLat.{u} :=
    { obj := fun i ↦ False.elim (IsEmpty.false i)
      map := fun {i} _ _ ↦ False.elim (IsEmpty.false i)
      map_id := fun i ↦ False.elim (IsEmpty.false i)
      map_comp := fun {i} _ _ _ _ ↦ False.elim (IsEmpty.false i) }
  let c : Cocone E :=
    { pt := CompleteLat.of (ULift.{u} Prop)
      ι :=
        { app := fun i ↦ False.elim (IsEmpty.false i)
          naturality := fun i _ _ ↦ False.elim (IsEmpty.false i) } }
  let hc : IsColimit c :=
    { desc := fun s ↦ fromInitialHom s.pt
      fac := fun _ j ↦ False.elim (IsEmpty.false j)
      uniq := fun _ _ _ ↦ completeLatticeHom_ulift_prop_ext _ _ }
  let hc' : IsColimit ((forget CompleteLat.{u}).mapCocone c) :=
    (hPres.preservesColimit.preserves hc).some
  let s : Cocone (E ⋙ forget CompleteLat.{u}) :=
    { pt := PEmpty.{u + 1}
      ι :=
        { app := fun i ↦ False.elim (IsEmpty.false i)
          naturality := fun i _ _ ↦ False.elim (IsEmpty.false i) } }
  exact PEmpty.elim (hc'.desc s (.up True))

end Limits

end CompleteLat

/-! ### Forgetful functor, isomorphisms, and limits in `Frm` -/

namespace Frm

section Isomorphisms

/-- Forgetful functor from `Frm` to `BddDistLat`, forgetting infinite joins while retaining the
bounded distributive lattice structure. -/
instance instHasForgetToBddDistLat : HasForget₂ Frm.{u} BddDistLat.{u} where
  forget₂.obj X := BddDistLat.of X
  forget₂.map f := BddDistLat.ofHom (BoundedLatticeHom.ofClass f.hom)

/-- Forgetting from `Frm` to `BddDistLat` and then through `BddLat` to `Lat` agrees with the direct
forgetful functor `forget₂ Frm Lat`. -/
theorem forget_bddDistLat_lat_eq_forget_lat :
    forget₂ Frm.{u} BddDistLat.{u} ⋙ forget₂ BddDistLat.{u} BddLat.{u} ⋙
        forget₂ BddLat.{u} Lat.{u} =
      forget₂ Frm.{u} Lat.{u} :=
  rfl

/-- A bijective morphism in `Frm` induces an order isomorphism on underlying frames. -/
noncomputable def orderIsoOfBijective {X Y : Frm.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : X ≃o Y where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {x y} := by
    calc f x ≤ f y ↔ f x ⊓ f y = f x := inf_eq_left.symm
      _ ↔ f.hom (x ⊓ y) = f.hom x := by rw [← map_inf]
      _ ↔ x ⊓ y = x := hf.injective.eq_iff
      _ ↔ x ≤ y := inf_eq_left

/-- Unfolding equation for `Frm.orderIsoOfBijective` as a function. -/
theorem orderIsoOfBijective_def {X Y : Frm.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) : ⇑(orderIsoOfBijective f hf) = ⇑f := rfl

@[simp, grind =]
lemma orderIsoOfBijective_apply {X Y : Frm.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) :
    orderIsoOfBijective f hf x = f x := rfl

@[simp, grind =]
lemma orderIsoOfBijective_symm_apply {X Y : Frm.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (x : X) :
    (orderIsoOfBijective f hf).symm (f x) = x :=
  (orderIsoOfBijective f hf).symm_apply_apply x

@[simp, grind =]
lemma apply_orderIsoOfBijective_symm {X Y : Frm.{u}} (f : X ⟶ Y)
    (hf : Function.Bijective f) (y : Y) :
    f ((orderIsoOfBijective f hf).symm y) = y :=
  (orderIsoOfBijective f hf).apply_symm_apply y

/-- The forgetful functor `forget Frm` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget Frm.{u}).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [CategoryTheory.isIso_iff_bijective] at hf
    have hhom : (Iso.mk (orderIsoOfBijective f hf)).hom = f := by ext x; rfl
    exact hhom ▸ (Iso.mk (orderIsoOfBijective f hf)).isIso_hom

/-- A morphism in `Frm` is an isomorphism if and only if its underlying function is bijective. -/
theorem isIso_iff_bijective {X Y : Frm.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f := by
  rw [← isIso_iff_of_reflects_iso f (forget Frm.{u}), CategoryTheory.isIso_iff_bijective]
  rfl

/-- Preimage under Boolean negation on the four-element Boolean frame `Set Bool` is a non-identity
isomorphism in `Frm`. -/
theorem isIso_setPreimage_not :
    IsIso (Frm.ofHom (FrameHom.ofClass (CompleteLatticeHom.setPreimage (!·)))) :=
  (isIso_iff_bijective _).mpr
    (Function.Involutive.bijective fun S ↦ by ext b; cases b <;> simp)

/-- Preimage under a constant map on the nontrivial four-element frame `Set Bool` is not an
isomorphism in `Frm`. -/
theorem not_isIso_setPreimage_const :
    ¬ IsIso (Frm.ofHom (FrameHom.ofClass
      (CompleteLatticeHom.setPreimage (fun _ : Bool ↦ true)))) := by
  rw [isIso_iff_bijective]
  intro hf
  have heq : ({true} : Set Bool) = Set.univ :=
    hf.injective (by ext b; simp)
  have hmem : false ∈ ({true} : Set Bool) := heq.symm ▸ Set.mem_univ false
  simp at hmem

end Isomorphisms

section Limits

/-- Carrier of the limit cone of a diagram `D : J ⥤ Frm`, consisting of sections across the
vertices of `J` compatible with every frame homomorphism `D.map f`. -/
structure FrmLimitCarrier {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{u}) : Type (max v u) where
  /-- Coordinate family of frame elements at each vertex `j : J`. -/
  val : ∀ j : J, D.obj j
  /-- Compatibility of the section along every morphism in `J`. -/
  prop : ∀ {i j : J} (f : i ⟶ j), D.map f (val i) = val j

namespace FrmLimitCarrier

variable {J : Type v} [Category.{w} J] {D : J ⥤ Frm.{u}}

/-- Two compatible sections in `FrmLimitCarrier D` are equal if all coordinates agree. -/
@[ext]
lemma ext {x y : FrmLimitCarrier D} (h : ∀ j, x.val j = y.val j) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

/-- Complete lattice structure on `FrmLimitCarrier D` with coordinatewise `sSup`, `⊔`, `⊓`, `⊤`,
and `⊥`, and with `sInf` given by the supremum of lower bounds inside `FrmLimitCarrier D`. -/
instance instCompleteLattice : CompleteLattice (FrmLimitCarrier D) where
  le x y := ∀ j, x.val j ≤ y.val j
  le_refl x j := le_refl (x.val j)
  le_trans _ _ _ hxy hyz j := (hxy j).trans (hyz j)
  le_antisymm _ _ hxy hyx := ext fun j ↦ le_antisymm (hxy j) (hyx j)
  top := ⟨fun _ ↦ ⊤, fun f ↦ map_top (D.map f).hom⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ ⊥, fun f ↦ map_bot (D.map f).hom⟩
  bot_le _ _ := bot_le
  sup x y := ⟨fun j ↦ x.val j ⊔ y.val j, fun f ↦ by
    change (D.map f).hom (x.val _ ⊔ y.val _) = _
    rw [map_sup, ← x.prop f, ← y.prop f]⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ hxz hyz j := sup_le (hxz j) (hyz j)
  inf x y := ⟨fun j ↦ x.val j ⊓ y.val j, fun f ↦ by
    change (D.map f).hom (x.val _ ⊓ y.val _) = _
    rw [map_inf, ← x.prop f, ← y.prop f]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ hzx hzy j := le_inf (hzx j) (hzy j)
  sSup S := ⟨fun j ↦ sSup ((fun x : FrmLimitCarrier D ↦ x.val j) '' S), fun f ↦ by
    change (D.map f).hom (sSup ((fun x : FrmLimitCarrier D ↦ x.val _) '' S)) = _
    rw [map_sSup, Set.image_image]
    simp_rw [fun x : FrmLimitCarrier D ↦ x.prop f]⟩
  isLUB_sSup S := ⟨fun x hx j ↦ le_sSup ⟨x, hx, rfl⟩,
    fun b hb j ↦ sSup_le <| by rintro _ ⟨x, hx, rfl⟩; exact hb hx j⟩
  sInf S := ⟨fun j ↦ sSup ((fun x : FrmLimitCarrier D ↦ x.val j) ''
      { b : FrmLimitCarrier D | ∀ y ∈ S, ∀ k, b.val k ≤ y.val k }),
    fun f ↦ by
      change (D.map f).hom (sSup ((fun x : FrmLimitCarrier D ↦ x.val _) '' _)) = _
      rw [map_sSup, Set.image_image]
      simp_rw [fun x : FrmLimitCarrier D ↦ x.prop f]⟩
  isGLB_sInf S :=
    ⟨fun y hy j ↦ sSup_le <| by rintro _ ⟨b, hb, rfl⟩; exact hb y hy j,
      fun b hb j ↦ le_sSup ⟨b, hb, rfl⟩⟩

/-- Pointwise characterization of the partial order on `FrmLimitCarrier D`. -/
theorem le_def {x y : FrmLimitCarrier D} :
    x ≤ y ↔ ∀ j, x.val j ≤ y.val j := Iff.rfl

/-- Characterization of `sInf` on `FrmLimitCarrier D` as the supremum of lower bounds in
`FrmLimitCarrier D`. -/
theorem sInf_def (S : Set (FrmLimitCarrier D)) :
    sInf S = sSup (lowerBounds S) := rfl

@[simp, grind =]
lemma val_top (j : J) : (⊤ : FrmLimitCarrier D).val j = ⊤ := rfl

@[simp, grind =]
lemma val_bot (j : J) : (⊥ : FrmLimitCarrier D).val j = ⊥ := rfl

@[simp, grind =]
lemma val_sup (x y : FrmLimitCarrier D) (j : J) :
    (x ⊔ y).val j = x.val j ⊔ y.val j := rfl

@[simp, grind =]
lemma val_inf (x y : FrmLimitCarrier D) (j : J) :
    (x ⊓ y).val j = x.val j ⊓ y.val j := rfl

@[simp, grind =]
lemma val_sSup (S : Set (FrmLimitCarrier D)) (j : J) :
    (sSup S).val j = sSup ((fun x ↦ x.val j) '' S) := rfl

@[simp, grind =]
lemma val_iSup {ι : Sort*} (g : ι → FrmLimitCarrier D) (j : J) :
    (⨆ i, g i).val j = ⨆ i, (g i).val j := by
  rw [iSup, val_sSup, ← Set.range_comp, ← iSup]
  rfl

/-- Frame structure on `FrmLimitCarrier D`, inherited from coordinatewise binary meets and
arbitrary joins. -/
instance instFrame : Order.Frame (FrmLimitCarrier D) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a S j ↦ by
        change a.val j ⊓ sSup ((fun x : FrmLimitCarrier D ↦ x.val j) '' S) ≤
          (⨆ b ∈ S, a ⊓ b).val j
        rw [inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨b, hb, rfl⟩
        exact le_def.mp (le_biSup (fun c ↦ a ⊓ c) hb) j }

/-- Evaluation at vertex `j : J` as a `FrameHom` on `FrmLimitCarrier D`. -/
def πHom (j : J) : FrameHom (FrmLimitCarrier D) (D.obj j) where
  toFun x := x.val j
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' _ := rfl

/-- Unfolding equation for `FrmLimitCarrier.πHom`. -/
theorem πHom_def (j : J) :
    ⇑(πHom (D := D) j) = fun x : FrmLimitCarrier D ↦ x.val j := rfl

@[simp, grind =]
lemma πHom_apply (j : J) (x : FrmLimitCarrier D) :
    πHom j x = x.val j := rfl

end FrmLimitCarrier

/-- Explicit limit cone of a diagram `D : J ⥤ Frm` with apex `FrmLimitCarrier D`. -/
@[simps]
def frmLimitCone {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{max v u}) : Cone D where
  pt := Frm.of (FrmLimitCarrier D)
  π :=
    { app j := Frm.ofHom (FrmLimitCarrier.πHom j)
      naturality _ _ f := by ext x; exact (x.prop f).symm }

/-- Universal frame homomorphism from the apex of a cone `c : Cone D` into `FrmLimitCarrier D`. -/
def frmConeLiftHom {J : Type v} [Category.{w} J] {D : J ⥤ Frm.{max v u}}
    (c : Cone D) : FrameHom c.pt (FrmLimitCarrier D) where
  toFun x := ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩
  map_inf' x y := by
    ext j
    exact ((c.π.app j).hom : FrameHom c.pt (D.obj j)).map_inf' x y
  map_top' := by
    ext j
    exact map_top (c.π.app j).hom
  map_sSup' S := by
    ext j
    change (c.π.app j).hom (sSup S) = _
    rw [map_sSup, FrmLimitCarrier.val_sSup, Set.image_image]
    rfl

/-- Unfolding equation for `Frm.frmConeLiftHom`. -/
theorem frmConeLiftHom_def {J : Type v} [Category.{w} J] {D : J ⥤ Frm.{max v u}}
    (c : Cone D) (x : c.pt) :
    frmConeLiftHom c x =
      ⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ := rfl

@[simp, grind =]
lemma frmConeLiftHom_apply_val {J : Type v} [Category.{w} J]
    {D : J ⥤ Frm.{max v u}} (c : Cone D) (x : c.pt) (j : J) :
    (frmConeLiftHom c x).val j = c.π.app j x := rfl

/-- The compatible-section cone `frmLimitCone D` is a limit cone in `Frm`. -/
def isLimitFrmLimitCone {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{max v u}) : IsLimit (frmLimitCone D) where
  lift c := Frm.ofHom (frmConeLiftHom c)
  fac _ _ := Frm.ext fun _ ↦ rfl
  uniq _ _ hm :=
    Frm.ext fun x ↦
      FrmLimitCarrier.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

@[simp]
lemma isLimitFrmLimitCone_lift {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{max v u}) (c : Cone D) :
    (isLimitFrmLimitCone D).lift c = Frm.ofHom (frmConeLiftHom c) := rfl

private instance instHasLimitsOfShapeSameUniv (J : Type u) [Category.{w} J] :
    HasLimitsOfShape J Frm.{u} where
  has_limit D := ⟨frmLimitCone D, isLimitFrmLimitCone D⟩

/-- The category `Frm.{u}` has limits of every `u`-small diagram shape `J`. -/
instance instHasLimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasLimitsOfShape J Frm.{u} :=
  hasLimitsOfShape_of_equivalence (Shrink.equivalence.{u} J).symm

/-- The category `Frm.{u}` has all small limits. -/
instance instHasLimits : HasLimits Frm.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- The image of `frmLimitCone D` under `forget Frm` is a limit cone in `Type`. -/
def isLimitForgetMapCone {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{max v u}) :
    IsLimit ((forget Frm).mapCone (frmLimitCone D)) where
  lift c := TypeCat.ofHom fun x ↦
    (⟨fun j ↦ c.π.app j x, fun f ↦ ConcreteCategory.congr_hom (c.w f) x⟩ :
      FrmLimitCarrier D)
  fac _ _ := rfl
  uniq _ m hm := by
    ext x
    exact FrmLimitCarrier.ext fun j ↦ ConcreteCategory.congr_hom (hm j) x

/-- Coordinate evaluation of the universal lift for `isLimitForgetMapCone` in `Frm`. -/
theorem isLimitForgetMapCone_lift_apply_val {J : Type v} [Category.{w} J]
    (D : J ⥤ Frm.{max v u})
    (c : Cone (D ⋙ forget Frm)) (x : c.pt) (j : J) :
    FrmLimitCarrier.val ((isLimitForgetMapCone D).lift c x) j = c.π.app j x := rfl

private noncomputable instance instPreservesLimitsOfShapeForgetSameUniv
    (J : Type u) [Category.{w} J] :
    PreservesLimitsOfShape J (forget Frm.{u}) where
  preservesLimit {D} :=
    preservesLimit_of_preserves_limit_cone (isLimitFrmLimitCone D) (isLimitForgetMapCone D)

/-- The forgetful functor `forget Frm.{u}` preserves limits of every `u`-small shape `J`. -/
noncomputable instance instPreservesLimitsOfShapeForget
    (J : Type v) [Category.{w} J] [Small.{u} J] :
    PreservesLimitsOfShape J (forget Frm.{u}) :=
  preservesLimitsOfShape_of_equiv (Shrink.equivalence.{u} J).symm (forget Frm.{u})

/-- The forgetful functor `forget Frm.{u}` preserves all small limits. -/
noncomputable instance instPreservesLimitsForget :
    PreservesLimits (forget Frm.{u}) where
  preservesLimitsOfShape := inferInstance

end Limits

end Frm

/-! ### Colimits in `Locale` -/

namespace Locale

/-- The category `Locale.{u}` of locales has colimits of every `u`-small diagram shape `J`, dual to
limits in `Frm.{u}`. -/
instance instHasColimitsOfShape (J : Type v) [Category.{w} J] [Small.{u} J] :
    HasColimitsOfShape J Locale.{u} :=
  hasColimitsOfShape_op_of_hasLimitsOfShape

/-- The category `Locale.{u}` of locales has all small colimits. -/
instance instHasColimits : HasColimits Locale.{u} where
  has_colimits_of_shape _ _ := inferInstance

end Locale

/-! ### Universe-lifted frame instances -/

namespace ULift

/-- Coordinatewise Heyting implication on universe-lifted types `ULift.{u} α`. -/
instance instHImp {α : Type v} [HImp α] : HImp (ULift.{u} α) where
  himp x y := .up (x.down ⇨ y.down)

@[simp, grind =]
lemma up_himp {α : Type v} [HImp α] (a b : α) :
    ULift.up.{u} (a ⇨ b) = ULift.up a ⇨ ULift.up b := rfl

@[simp, grind =]
lemma down_himp {α : Type v} [HImp α] (a b : ULift.{u} α) :
    (a ⇨ b).down = a.down ⇨ b.down := rfl

/-- Universe lift `ULift.{u} α` of a frame `α` inherits an `Order.Frame` structure agreeing with
`ULift.instCompleteLattice` and `ULift` complementation. -/
instance instFrame {α : Type v} [Order.Frame α] : Order.Frame (ULift.{u} α) where
  __ := ULift.instCompleteLattice
  le_himp_iff _ _ _ := le_himp_iff
  himp_bot a := ULift.ext (himp_bot a.down)

end ULift

/-! ### Terminal and initial objects of `Frm` and empty-colimit obstruction -/

namespace Frm

/-- Unique morphism in `Frm.{u}` from `X` to the one-element frame `Frm.of PUnit.{u + 1}`. -/
def toTerminalHom (X : Frm.{u}) : X ⟶ Frm.of PUnit.{u + 1} :=
  Frm.ofHom
    { toFun := fun _ ↦ PUnit.unit
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_sSup' := fun _ ↦ rfl }

/-- Unfolding equation for `Frm.toTerminalHom`. -/
theorem toTerminalHom_def (X : Frm.{u}) (x : X) :
    toTerminalHom X x = PUnit.unit := rfl

@[simp, grind =]
lemma toTerminalHom_apply (X : Frm.{u}) (x : X) :
    toTerminalHom X x = PUnit.unit := rfl

/-- The one-element frame `Frm.of PUnit.{u + 1}` is terminal in `Frm.{u}`. -/
def isTerminalPUnit : IsTerminal (Frm.of PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom toTerminalHom fun _ _ ↦ by ext

@[simp]
lemma isTerminalPUnit_from (X : Frm.{u}) :
    isTerminalPUnit.from X = toTerminalHom X := rfl

/-- Unique frame homomorphism from `ULift.{u} Prop` into any complete lattice `L`, sending `p` to
`⨆ (_ : p.down), ⊤`. -/
def fromInitialFrameHom (L : Type*) [CompleteLattice L] :
    FrameHom (ULift.{u} Prop) L where
  toFun p := ⨆ (_ : p.down), ⊤
  map_inf' p q := by
    change (⨆ (_ : p.down ∧ q.down), (⊤ : L)) = (⨆ (_ : p.down), ⊤) ⊓ (⨆ (_ : q.down), ⊤)
    by_cases hp : p.down <;> by_cases hq : q.down <;> simp [hp, hq]
  map_top' := iSup_pos trivial
  map_sSup' S := (CompleteLat.fromInitialCompleteLatticeHom.{u} L).map_sSup' S

/-- Unfolding equation for `Frm.fromInitialFrameHom`. -/
theorem fromInitialFrameHom_def (L : Type*) [CompleteLattice L] (p : ULift.{u} Prop) :
    fromInitialFrameHom L p = ⨆ (_ : p.down), ⊤ := rfl

@[simp, grind =]
lemma fromInitialFrameHom_apply (L : Type*) [CompleteLattice L] (p : ULift.{u} Prop) :
    fromInitialFrameHom L p = ⨆ (_ : p.down), ⊤ := rfl

/-- Any two frame homomorphisms out of `ULift.{u} Prop` into a complete lattice `L` are equal. -/
theorem frameHom_ulift_prop_ext {L : Type*} [CompleteLattice L]
    (f g : FrameHom (ULift.{u} Prop) L) : f = g := by
  ext p
  by_cases hp : p.down
  · have htop : p = ⊤ := ULift.ext (eq_true hp)
    rw [htop, map_top, map_top]
  · have hbot : p = ⊥ := ULift.ext (eq_false hp)
    rw [hbot, map_bot, map_bot]

/-- Unique morphism in `Frm.{u}` from `Frm.of (ULift.{u} Prop)` to `X`. -/
def fromInitialHom (X : Frm.{u}) : Frm.of (ULift.{u} Prop) ⟶ X :=
  Frm.ofHom (fromInitialFrameHom X)

/-- Unfolding equation for `Frm.fromInitialHom`. -/
theorem fromInitialHom_def (X : Frm.{u}) :
    fromInitialHom X = Frm.ofHom (fromInitialFrameHom X) := rfl

@[simp, grind =]
lemma fromInitialHom_hom (X : Frm.{u}) :
    (fromInitialHom X).hom = fromInitialFrameHom X := rfl

@[simp, grind =]
lemma fromInitialHom_apply (X : Frm.{u}) (p : ULift.{u} Prop) :
    fromInitialHom X p = ⨆ (_ : p.down), ⊤ := rfl

/-- The lifted two-element frame `Frm.of (ULift.{u} Prop)` is initial in `Frm.{u}`. -/
def isInitialProp : IsInitial (Frm.of (ULift.{u} Prop)) :=
  IsInitial.ofUniqueHom fromInitialHom fun _ _ ↦ Frm.hom_ext (frameHom_ulift_prop_ext _ _)

@[simp]
lemma isInitialProp_to (X : Frm.{u}) :
    isInitialProp.to X = fromInitialHom X := rfl

/-- The initial frame `Frm.of (ULift.{u} Prop)` is nontrivial, witnessed by `.up False` and
`.up True`. -/
scoped instance instNontrivialProp : Nontrivial (Frm.of (ULift.{u} Prop)) :=
  ⟨⟨.up False, .up True, fun h ↦ False.elim (by simpa using congrArg ULift.down h)⟩⟩

/-- The underlying type `(forget Frm).obj (Frm.of (ULift.{u} Prop))` of the initial frame admits no
initial-object witness in `Type u`. -/
theorem isEmpty_isInitial_forget_prop :
    IsEmpty (IsInitial ((forget Frm.{u}).obj (Frm.of (ULift.{u} Prop)))) :=
  ⟨fun h ↦ PEmpty.elim (h.to PEmpty.{u + 1} (.up True))⟩

/-- The forgetful functor `forget Frm.{u}` does not preserve colimits over any empty index category
`J`. -/
theorem not_preservesColimitsOfShape_empty_forget (J : Type v) [Category.{w} J] [IsEmpty J] :
    ¬ PreservesColimitsOfShape J (forget Frm.{u}) := by
  intro hPres
  let E : J ⥤ Frm.{u} :=
    { obj := fun i ↦ False.elim (IsEmpty.false i)
      map := fun {i} _ _ ↦ False.elim (IsEmpty.false i)
      map_id := fun i ↦ False.elim (IsEmpty.false i)
      map_comp := fun {i} _ _ _ _ ↦ False.elim (IsEmpty.false i) }
  let c : Cocone E :=
    { pt := Frm.of (ULift.{u} Prop)
      ι :=
        { app := fun i ↦ False.elim (IsEmpty.false i)
          naturality := fun i _ _ ↦ False.elim (IsEmpty.false i) } }
  let hc : IsColimit c :=
    { desc := fun s ↦ fromInitialHom s.pt
      fac := fun _ j ↦ False.elim (IsEmpty.false j)
      uniq := fun _ _ _ ↦ Frm.hom_ext (frameHom_ulift_prop_ext _ _) }
  let hc' : IsColimit ((forget Frm.{u}).mapCocone c) :=
    (hPres.preservesColimit.preserves hc).some
  let s : Cocone (E ⋙ forget Frm.{u}) :=
    { pt := PEmpty.{u + 1}
      ι :=
        { app := fun i ↦ False.elim (IsEmpty.false i)
          naturality := fun i _ _ ↦ False.elim (IsEmpty.false i) } }
  exact PEmpty.elim (hc'.desc s (.up True))

/-- The forgetful functor `forget Frm.{u}` does not preserve all small colimits. -/
theorem not_preservesColimits_forget :
    ¬ PreservesColimits (forget Frm.{u}) :=
  fun hPres ↦ not_preservesColimitsOfShape_empty_forget
    (Discrete.{u} PEmpty.{u + 1}) hPres.preservesColimitsOfShape

end Frm
