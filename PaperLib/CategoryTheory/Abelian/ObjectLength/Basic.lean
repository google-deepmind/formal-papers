module

public import PaperLib.CategoryTheory.Abelian.NoetherianObject
public import PaperLib.Order.Lattice.ModularIntervalLength

/-!
# Subobject Modularity and Jordan–Hölder Object Length

In an abelian category `C`, binary meets and joins equip `Subobject X` with a bounded modular
lattice structure. This module develops finitary supremum and infimum attainment under chain
conditions, Dedekind modularity of `Subobject X`, interval order isomorphisms along monomorphisms
and epimorphisms, finite-length objects `IsFiniteLengthObject`, Jordan–Hölder object length
`objectLength`, short exact additivity, the Serre class instance, and Grassmann modularity.
Categorical socle, radical, uniserial/local/colocal objects, and subobject-closed classes live in
`PaperLib.CategoryTheory.Abelian.ObjectLength.Socle`, and `ModuleCat` bridges and concrete
separating witnesses live in `PaperLib.CategoryTheory.Abelian.ObjectLength.ModuleBridge`.

## Main declarations

* `WellFoundedGT.exists_finset_isLUB`, `WellFoundedLT.exists_finset_isGLB`: finitary supremum and
  infimum attainment under ascending and descending chain conditions.
* `CategoryTheory.instIsModularLatticeSubobject`, `CategoryTheory.Subobject.mapOrderIsoIcc`,
  `CategoryTheory.Subobject.pullbackOrderIsoIcc`: modularity of `Subobject X` and monomorphic and
  epimorphic interval order isomorphisms preserving covering relations.
* `CategoryTheory.IsFiniteLengthObject`, `CategoryTheory.isFiniteLengthObject`,
  `CategoryTheory.objectLength`, `CategoryTheory.ShortComplex.ShortExact.objectLength_eq_add`,
  `CategoryTheory.instIsSerreClassIsFiniteLengthObject`, `CategoryTheory.objectLength_biprod`,
  `CategoryTheory.Subobject.objectLength_sup_add_objectLength_inf`: finite-length objects,
  Jordan–Hölder object length, short exact additivity, Serre class instance, and Grassmann
  modularity.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ZeroObject

/-! ### Finitary supremum and infimum attainment under chain conditions -/

section ChainAttainment

namespace WellFoundedGT

/-- In a join-semilattice with bottom element `⊥` satisfying `WellFoundedGT`, every subset `S`
admits a finite subset `F ⊆ S` whose finitary supremum `F.sup id` is a least upper bound of `S`. -/
theorem exists_finset_isLUB {α : Type*} [SemilatticeSup α] [OrderBot α]
    [WellFoundedGT α] (S : Set α) :
    ∃ F : Finset α, ↑F ⊆ S ∧ IsLUB S (F.sup id) := by
  classical
  let P : Set α := {x | ∃ F : Finset α, ↑F ⊆ S ∧ F.sup id = x}
  have hne : P.Nonempty := ⟨⊥, ∅, by simp, Finset.sup_empty⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_wellFoundedGT (· ∈ P) hne
  obtain ⟨F₀, hF₀S, rfl⟩ := hm.1
  refine ⟨F₀, hF₀S, fun s hs ↦ ?_, fun b hb ↦ Finset.sup_le fun x hx ↦ hb (hF₀S hx)⟩
  have hmem : (insert s F₀).sup id ∈ P :=
    ⟨insert s F₀, by simp [Set.insert_subset_iff, hs, hF₀S], rfl⟩
  rw [Finset.sup_insert, id_eq] at hmem
  exact le_sup_left.trans (hm.eq_of_ge hmem le_sup_right).le

end WellFoundedGT

namespace WellFoundedLT

/-- In a meet-semilattice with top element `⊤` satisfying `WellFoundedLT`, every subset `S` admits
a finite subset `F ⊆ S` whose finitary infimum `F.inf id` is a greatest lower bound of `S`. -/
theorem exists_finset_isGLB {α : Type*} [SemilatticeInf α] [OrderTop α]
    [WellFoundedLT α] (S : Set α) :
    ∃ F : Finset α, ↑F ⊆ S ∧ IsGLB S (F.inf id) :=
  WellFoundedGT.exists_finset_isLUB (α := αᵒᵈ) S

end WellFoundedLT

end ChainAttainment

namespace CategoryTheory

/-! ### Modularity of `Subobject X` and monomorphism and epimorphism interval isomorphisms -/

section ModularAndIntervals

variable {C : Type*} [Category* C] [Abelian C]

/- Global instance: `IsModularLattice` on `Subobject X` is a `Prop`-valued mixin class on the
subobject lattice in an abelian category and cannot create instance diamonds. -/
/-- In an abelian category `C`, the subobject lattice `Subobject X` of every object `X` is a
modular lattice. -/
instance instIsModularLatticeSubobject (X : C) : IsModularLattice (Subobject X) where
  sup_inf_le_assoc_of_le {U} V {W} hUW := by
    have hle : U ⊔ (V ⊓ W) ≤ (U ⊔ V) ⊓ W :=
      le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hUW inf_le_right)
    refine (Subobject.eq_of_le_of_inf_kernelSubobject_eq_of_imageSubobject_eq hle
      (cokernel.π V.arrow) ?_ ?_).ge
    · rw [Subobject.kernelSubobject_cokernel_π]
      refine le_antisymm (inf_le_inf_right V hle) ?_
      exact le_inf ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans le_sup_right)
        inf_le_right
    · have hle_im : imageSubobject ((U ⊔ (V ⊓ W)).arrow ≫ cokernel.π V.arrow) ≤
          imageSubobject (((U ⊔ V) ⊓ W).arrow ≫ cokernel.π V.arrow) := by
        simpa only [Subobject.ofLE_arrow_assoc] using
          imageSubobject_comp_le (Subobject.ofLE (U ⊔ (V ⊓ W)) ((U ⊔ V) ⊓ W) hle)
            (((U ⊔ V) ⊓ W).arrow ≫ cokernel.π V.arrow)
      refine le_antisymm hle_im ?_
      calc
        imageSubobject (((U ⊔ V) ⊓ W).arrow ≫ cokernel.π V.arrow)
            ≤ imageSubobject ((U ⊔ V).arrow ≫ cokernel.π V.arrow) := by
              simpa only [Subobject.ofLE_arrow_assoc] using
                imageSubobject_comp_le (Subobject.ofLE ((U ⊔ V) ⊓ W) (U ⊔ V) inf_le_left)
                  ((U ⊔ V).arrow ≫ cokernel.π V.arrow)
        _ = imageSubobject (U.arrow ≫ cokernel.π V.arrow) :=
              Subobject.imageSubobject_sup_arrow_comp_cokernel_π U V
        _ ≤ imageSubobject ((U ⊔ (V ⊓ W)).arrow ≫ cokernel.π V.arrow) := by
              simpa only [Subobject.ofLE_arrow_assoc] using
                imageSubobject_comp_le (Subobject.ofLE U (U ⊔ (V ⊓ W)) le_sup_left)
                  ((U ⊔ (V ⊓ W)).arrow ≫ cokernel.π V.arrow)

/-- For a monomorphism `f : X ⟶ Y` in an abelian category, covariant pushforward
`(Subobject.map f).obj` defines an order isomorphism `Subobject X ≃o Set.Icc ⊥ (Subobject.mk f)`
with inverse `(Subobject.pullback f).obj`. -/
@[simps]
noncomputable def Subobject.mapOrderIsoIcc {X Y : C} (f : X ⟶ Y) [Mono f] :
    Subobject X ≃o Set.Icc (⊥ : Subobject Y) (Subobject.mk f) where
  toFun S := ⟨(Subobject.map f).obj S, bot_le, by
    rw [← Subobject.exists_iso_map, Subobject.exists_eq_mk_of_mono]
    exact Subobject.mk_le_mk_of_comm S.arrow rfl⟩
  invFun V := (Subobject.pullback f).obj V.val
  left_inv S := Subobject.pullback_map_self f S
  right_inv V := Subtype.ext <| by
    change (Subobject.map f).obj ((Subobject.pullback f).obj V.val) = V.val
    rw [← Subobject.exists_iso_map, Subobject.exists_pullback_eq_inf_of_mono,
      inf_eq_left.mpr V.property.2]
  map_rel_iff' {S₁ S₂} := by
    change (Subobject.map f).obj S₁ ≤ (Subobject.map f).obj S₂ ↔ S₁ ≤ S₂
    rw [← Subobject.exists_iso_map, Subobject.exists_le_exists_iff_of_mono]

/-- Covariant subobject pushforward along a monomorphism `f : X ⟶ Y` in an abelian category
preserves covering relations (`CovBy`). -/
theorem Subobject.map_covBy {X Y : C} (f : X ⟶ Y) [Mono f] {S₁ S₂ : Subobject X}
    (h : S₁ ⋖ S₂) : (Subobject.map f).obj S₁ ⋖ (Subobject.map f).obj S₂ := by
  have hcov := (apply_covBy_apply_iff (Subobject.mapOrderIsoIcc f)).mpr h
  exact ⟨hcov.lt, fun Z h₁ h₂ ↦
    hcov.2 (c := ⟨Z, bot_le, h₂.le.trans (Subobject.mapOrderIsoIcc f S₂).property.2⟩) h₁ h₂⟩

/-- For an epimorphism `g : X ⟶ Y` in an abelian category, contravariant pullback
`(Subobject.pullback g).obj` defines an order isomorphism
`Subobject Y ≃o Set.Icc (kernelSubobject g) ⊤` with inverse `U ↦ imageSubobject (U.1.arrow ≫ g)`. -/
@[simps]
noncomputable def Subobject.pullbackOrderIsoIcc {X Y : C} (g : X ⟶ Y) [Epi g] :
    Subobject Y ≃o Set.Icc (kernelSubobject g) (⊤ : Subobject X) where
  toFun T := ⟨(Subobject.pullback g).obj T,
    Subobject.le_pullback_of_comm g 0 (by simp), le_top⟩
  invFun U := imageSubobject (U.val.arrow ≫ g)
  left_inv T := Subobject.imageSubobject_pullback_arrow_comp_of_epi g T
  right_inv U := Subtype.ext <| by
    symm
    have hle : U.val ≤ (Subobject.pullback g).obj (imageSubobject (U.val.arrow ≫ g)) :=
      Subobject.le_pullback_of_comm g (factorThruImageSubobject (U.val.arrow ≫ g))
        (imageSubobject_arrow_comp (U.val.arrow ≫ g))
    refine Subobject.eq_of_le_of_inf_kernelSubobject_eq_of_imageSubobject_eq hle g ?_
      (Subobject.imageSubobject_pullback_arrow_comp_of_epi g _).symm
    rw [inf_eq_right.mpr U.property.1, inf_eq_right.mpr (U.property.1.trans hle)]
  map_rel_iff' {T₁ T₂} := by
    change (Subobject.pullback g).obj T₁ ≤ (Subobject.pullback g).obj T₂ ↔ T₁ ≤ T₂
    refine ⟨fun h ↦ ?_, fun h ↦ (Subobject.pullback g).monotone h⟩
    rw [← Subobject.imageSubobject_pullback_arrow_comp_of_epi g T₁,
      ← Subobject.imageSubobject_pullback_arrow_comp_of_epi g T₂]
    simpa only [Subobject.ofLE_arrow_assoc] using
      imageSubobject_comp_le (Subobject.ofLE _ _ h) (((Subobject.pullback g).obj T₂).arrow ≫ g)

/-- Contravariant subobject pullback along an epimorphism `g : X ⟶ Y` in an abelian category
preserves covering relations (`CovBy`). -/
theorem Subobject.pullback_covBy {X Y : C} (g : X ⟶ Y) [Epi g] {T₁ T₂ : Subobject Y}
    (h : T₁ ⋖ T₂) : (Subobject.pullback g).obj T₁ ⋖ (Subobject.pullback g).obj T₂ := by
  have hcov := (apply_covBy_apply_iff (Subobject.pullbackOrderIsoIcc g)).mpr h
  exact ⟨hcov.lt, fun Z h₁ h₂ ↦
    hcov.2 (c := ⟨Z, (Subobject.pullbackOrderIsoIcc g T₁).property.1.trans h₁.le, le_top⟩) h₁ h₂⟩

end ModularAndIntervals

/-! ### Finite-length objects and Jordan–Hölder object length -/

section ObjectLengthGeneral

variable {C : Type*} [Category* C]

/-- An object `X` of a category `C` has finite length if it is both Artinian and Noetherian. -/
@[mk_iff]
class IsFiniteLengthObject (X : C) : Prop where
  /-- `X` satisfies the descending chain condition on subobjects. -/
  isArtinianObject : IsArtinianObject X
  /-- `X` satisfies the ascending chain condition on subobjects. -/
  isNoetherianObject : IsNoetherianObject X

attribute [instance] IsFiniteLengthObject.isArtinianObject IsFiniteLengthObject.isNoetherianObject

/-- The object property of finite-length objects in `C`. -/
def isFiniteLengthObject : ObjectProperty C :=
  fun X ↦ IsFiniteLengthObject X

/-- Membership in `isFiniteLengthObject` is equivalent to `IsFiniteLengthObject`. -/
@[simp, grind =]
theorem mem_isFiniteLengthObject_iff (X : C) :
    isFiniteLengthObject X ↔ IsFiniteLengthObject X :=
  Iff.rfl

/-- `isFiniteLengthObject` is the intersection `isArtinianObject ⊓ isNoetherianObject`. -/
theorem isFiniteLengthObject_eq_inf :
    (isFiniteLengthObject : ObjectProperty C) = isArtinianObject ⊓ isNoetherianObject := by
  ext X
  simp [isFiniteLengthObject, isFiniteLengthObject_iff, IsArtinianObject, IsNoetherianObject,
    ObjectProperty.is_iff]

/-- The Jordan–Hölder object length `objectLength X : ℕ∞` of an object `X : C`, defined as the
order Krull dimension of `Subobject X`. -/
noncomputable def objectLength (X : C) : ℕ∞ :=
  (Order.krullDim (Subobject X)).unbotD 0

/-- Definitional formula for `objectLength X`. -/
theorem objectLength_def (X : C) :
    objectLength X = (Order.krullDim (Subobject X)).unbotD 0 :=
  rfl

/-- Coercing `objectLength X` to `WithBot ℕ∞` recovers `Order.krullDim (Subobject X)`. -/
theorem coe_objectLength (X : C) :
    (objectLength X : WithBot ℕ∞) = Order.krullDim (Subobject X) := by
  have hne : Order.krullDim (Subobject X) ≠ ⊥ := by simp [Order.krullDim_eq_bot_iff]
  cases hk : Order.krullDim (Subobject X) with
  | bot => exact (hne hk).elim
  | coe n => simp [objectLength, hk]

/-- When `Subobject X` has a bottom element `⊥`, `objectLength X` coincides with the closed
interval length `Order.intervalLength (⊥ : Subobject X) ⊤`. -/
theorem objectLength_eq_intervalLength (X : C) [HasZeroObject C] :
    objectLength X = Order.intervalLength (⊥ : Subobject X) ⊤ := by
  apply WithBot.coe_injective
  rw [coe_objectLength, Order.coe_intervalLength bot_le]
  exact Order.krullDim_eq_of_orderIso
    { toFun S := ⟨S, bot_le, le_top⟩, invFun S := S.val,
      left_inv _ := rfl, right_inv _ := rfl, map_rel_iff' := Iff.rfl }

/-- For any subobject `U : Subobject X`, `objectLength (U : C)` equals `Order.height U`. -/
theorem Subobject.objectLength_eq_height {X : C} (U : Subobject X) :
    objectLength (U : C) = Order.height U := by
  apply WithBot.coe_injective
  rw [coe_objectLength, Order.height_eq_krullDim_Iic]
  exact Order.krullDim_eq_of_orderIso (Subobject.subobjectOrderIso U)

end ObjectLengthGeneral

section ObjectLengthAbelian

variable {C : Type*} [Category* C] [Abelian C]

/-- In an abelian category, `X` has finite length if and only if `Subobject X` admits a finite
composition series from `⊥` to `⊤`. -/
theorem isFiniteLengthObject_iff_exists_compositionSeries (X : C) :
    IsFiniteLengthObject X ↔
      ∃ s : CompositionSeries (Subobject X), s.head = ⊥ ∧ s.last = ⊤ := by
  rw [isFiniteLengthObject_iff]
  constructor
  · rintro ⟨_, _⟩
    have : WellFoundedLT (Subobject X) := isArtinianObject.prop_of_is X
    have : WellFoundedGT (Subobject X) := isNoetherianObject.prop_of_is X
    obtain ⟨f, f0, n, hn⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subobject X)
    exact ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.isLt⟩, f0.eq_bot, hn.1.eq_top⟩
  · rintro ⟨s, hs₁, hs₂⟩
    exact ⟨(isArtinianObject.is_iff X).mpr
        (ModularLattice.wellFoundedLT_of_compositionSeries s hs₁ hs₂),
      (isNoetherianObject.is_iff X).mpr
        (ModularLattice.wellFoundedGT_of_compositionSeries s hs₁ hs₂)⟩

/-- In an abelian category, `X` has finite length if and only if `objectLength X ≠ ⊤`. -/
theorem isFiniteLengthObject_iff_objectLength_ne_top (X : C) :
    IsFiniteLengthObject X ↔ objectLength X ≠ ⊤ := by
  rw [isFiniteLengthObject_iff_exists_compositionSeries]
  constructor
  · rintro ⟨s, hs₁, hs₂⟩ htop
    have hk : ((s.length : ℕ∞) : WithBot ℕ∞) = (⊤ : WithBot ℕ∞) := by
      have h₁ := ModularLattice.krullDim_compositionSeries s hs₁ hs₂
      rwa [← coe_objectLength, htop, WithBot.coe_top] at h₁
    exact ENat.natCast_ne_top s.length (WithBot.coe_eq_top.mp hk)
  · intro hne
    refine ModularLattice.exists_compositionSeries_of_krullDim_ne_top ?_
    rwa [← coe_objectLength, ne_eq, WithBot.coe_eq_top]

/-- In an abelian category, `X` has finite length if and only if `objectLength X < ⊤`. -/
theorem isFiniteLengthObject_iff_objectLength_lt_top (X : C) :
    IsFiniteLengthObject X ↔ objectLength X < ⊤ := by
  rw [isFiniteLengthObject_iff_objectLength_ne_top, lt_top_iff_ne_top]

/-- For every monomorphism `f : X ⟶ Y` in an abelian category, `objectLength X` equals
`Order.intervalLength (⊥ : Subobject Y) (Subobject.mk f)`. -/
theorem objectLength_eq_intervalLength_mk_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    objectLength X = Order.intervalLength (⊥ : Subobject Y) (Subobject.mk f) := by
  apply WithBot.coe_injective
  rw [coe_objectLength, Order.coe_intervalLength bot_le]
  exact Order.krullDim_eq_of_orderIso (Subobject.mapOrderIsoIcc f)

/-- For every epimorphism `g : X ⟶ Y` in an abelian category, `objectLength Y` equals
`Order.intervalLength (kernelSubobject g) (⊤ : Subobject X)`. -/
theorem objectLength_eq_intervalLength_kernelSubobject_of_epi {X Y : C} (g : X ⟶ Y) [Epi g] :
    objectLength Y = Order.intervalLength (kernelSubobject g) (⊤ : Subobject X) := by
  apply WithBot.coe_injective
  rw [coe_objectLength, Order.coe_intervalLength le_top]
  exact Order.krullDim_eq_of_orderIso (Subobject.pullbackOrderIsoIcc g)

/-- **Short exact additivity of Jordan–Hölder object length**: for every short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, `objectLength S.X₂ = objectLength S.X₁ +
objectLength S.X₃` in `ℕ∞`. -/
theorem ShortComplex.ShortExact.objectLength_eq_add {S : ShortComplex C} (hS : S.ShortExact) :
    objectLength S.X₂ = objectLength S.X₁ + objectLength S.X₃ := by
  have := hS.mono_f
  have := hS.epi_g
  have hker : Subobject.mk S.f = kernelSubobject S.g := by
    refine le_antisymm (Subobject.mk_le_of_comm (kernelSubobject S.g |>.factorThru S.f
        ((kernelSubobject_factors_iff S.g S.f).mpr S.zero)) (Subobject.factorThru_arrow _ _ _)) ?_
    obtain ⟨u, hu⟩ := KernelFork.IsLimit.lift' hS.fIsKernel (kernelSubobject S.g).arrow
      (kernelSubobject_arrow_comp S.g)
    exact Subobject.le_mk_of_comm u hu
  rw [objectLength_eq_intervalLength S.X₂,
    objectLength_eq_intervalLength_mk_of_mono S.f, hker,
    objectLength_eq_intervalLength_kernelSubobject_of_epi S.g,
    Order.intervalLength_eq_add bot_le le_top]

/-- Finite-length objects form a Serre subcategory (`IsSerreClass`) of any abelian category. -/
instance instIsSerreClassIsFiniteLengthObject :
    (isFiniteLengthObject (C := C)).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, ⟨isArtinianObject_of_isZero (isZero_zero C),
    isNoetherianObject_of_isZero (isZero_zero C)⟩⟩
  prop_of_mono f _ hY := by
    obtain ⟨_, _⟩ := hY
    exact ⟨isArtinianObject_of_mono f, isNoetherianObject_of_mono f⟩
  prop_of_epi g _ hX := by
    obtain ⟨_, _⟩ := hX
    exact ⟨isArtinianObject_of_epi g, isNoetherianObject_of_epi g⟩
  prop_X₂_of_shortExact hS h₁ h₃ := by
    obtain ⟨_, _⟩ := h₁; obtain ⟨_, _⟩ := h₃
    exact ⟨hS.isArtinianObject_X₂, hS.isNoetherianObject_X₂⟩

/-- Along a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in an abelian category, `X₂` has finite
length if and only if both `X₁` and `X₃` have finite length. -/
theorem ShortComplex.ShortExact.isFiniteLengthObject_X₂_iff {S : ShortComplex C}
    (hS : S.ShortExact) :
    IsFiniteLengthObject S.X₂ ↔ IsFiniteLengthObject S.X₁ ∧ IsFiniteLengthObject S.X₃ :=
  (isFiniteLengthObject (C := C)).prop_iff_of_shortExact hS

/-- Finite natural-number short exact additivity of `objectLength` when `S.X₂` has finite length. -/
theorem ShortComplex.ShortExact.toNat_objectLength_eq_add {S : ShortComplex C}
    (hS : S.ShortExact) [IsFiniteLengthObject S.X₂] :
    (objectLength S.X₂).toNat = (objectLength S.X₁).toNat + (objectLength S.X₃).toNat := by
  have ⟨h₁, h₃⟩ := hS.isFiniteLengthObject_X₂_iff.mp inferInstance
  rw [hS.objectLength_eq_add, ENat.toNat_add
    ((isFiniteLengthObject_iff_objectLength_ne_top S.X₁).mp h₁)
    ((isFiniteLengthObject_iff_objectLength_ne_top S.X₃).mp h₃)]

/-- Jordan–Hölder object length is additive across binary biproducts. -/
@[simp, grind =]
theorem objectLength_biprod (X Y : C) :
    objectLength (X ⊞ Y) = objectLength X + objectLength Y :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact.objectLength_eq_add

/-- **Grassmann modularity identity for `objectLength`** on subobjects `U, V : Subobject X`. -/
theorem Subobject.objectLength_sup_add_objectLength_inf {X : C} (U V : Subobject X) :
    objectLength ((U ⊔ V : Subobject X) : C) + objectLength ((U ⊓ V : Subobject X) : C) =
      objectLength (U : C) + objectLength (V : C) := by
  simp only [Subobject.objectLength_eq_height]
  exact Order.height_sup_add_height_inf U V

end ObjectLengthAbelian

end CategoryTheory
