module

public import PaperLib.Algebra.Order.UnitalPOGroup.Defs
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Coequalizers, Coproducts, and Cocompleteness of Unital Partially Ordered Abelian Groups

This module constructs explicit coequalizers (`Order.POGUnitCat.coequalizerObj`,
`Order.POGUnitCat.coequalizerCofork`, `Order.POGUnitCat.isColimitCoequalizerCofork`,
`Order.POGUnitCat.instHasCoequalizers`), small coproducts (`Order.POGUnitCat.coprodObj`,
`Order.POGUnitCat.inl`, `Order.POGUnitCat.desc`, `Order.POGUnitCat.coprodCofan`,
`Order.POGUnitCat.isColimitCoprodCofan`, `Order.POGUnitCat.instHasCoproducts`), and arbitrary
small cocompleteness (`Order.POGUnitCat.instHasColimits`) in the category `Order.POGUnitCat` of
unital partially ordered abelian groups.

## Main declarations

- `Order.POGUnitCat.coequalizerObj`, `Order.POGUnitCat.coequalizerπ`,
  `Order.POGUnitCat.coequalizerπ_surjective`, `Order.POGUnitCat.coequalizerπ_comp`,
  `Order.POGUnitCat.coequalizerObj_nonneg_iff`, `Order.POGUnitCat.coequalizerLiftOrderHom`,
  `Order.POGUnitCat.coequalizerLift`, `Order.POGUnitCat.coequalizerLift_comp`,
  `Order.POGUnitCat.coequalizerLift_unique`: explicit quotient-cone construction and universal
  property of coequalizers of unital homomorphisms.
- `Order.POGUnitCat.coequalizerCofork`, `Order.POGUnitCat.isColimitCoequalizerCofork`,
  `Order.POGUnitCat.instHasCoequalizers`: categorical coequalizers in `Order.POGUnitCat.{u}`.
- `Order.POGUnitCat.coprodObj`, `Order.POGUnitCat.inl`,
  `Order.POGUnitCat.coprodObj_closure_eq_top`, `Order.POGUnitCat.eq_of_eq_on_unit_and_inl`,
  `Order.POGUnitCat.coprodObj_nonneg_iff`, `Order.POGUnitCat.descOrderHom`,
  `Order.POGUnitCat.desc`, `Order.POGUnitCat.desc_inl`, `Order.POGUnitCat.desc_unique`:
  explicit amalgamated-unit direct-sum construction and universal property of small coproducts.
- `Order.POGUnitCat.coprodCofan`, `Order.POGUnitCat.isColimitCoprodCofan`,
  `Order.POGUnitCat.instHasCoproducts`, `Order.POGUnitCat.instHasColimits`: categorical small
  coproducts and cocompleteness in `Order.POGUnitCat.{u}`, together with empty-index and
  equal-pair identifications and binary coproduct separation.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open CategoryTheory

universe u v

namespace POGUnitCat

section PointedKernel

private def pointedKer {G : Type u} [AddCommGroup G] (W : AddSubmonoid G) : AddSubgroup G where
  carrier := { z : G | z ∈ W ∧ -z ∈ W }
  zero_mem' := ⟨W.zero_mem, by simp⟩
  add_mem' := fun {a b} ⟨ha, hna⟩ ⟨hb, hnb⟩ ↦
    ⟨W.add_mem ha hb, by rw [neg_add]; exact W.add_mem hna hnb⟩
  neg_mem' := fun {a} ⟨ha, hna⟩ ↦ ⟨hna, by simpa using ha⟩

private def pointedCone {G : Type u} [AddCommGroup G] (W : AddSubmonoid G) :
    AddSubmonoid (G ⧸ pointedKer W) :=
  W.map (QuotientAddGroup.mk' (pointedKer W))

private lemma isPointed_pointedCone {G : Type u} [AddCommGroup G] (W : AddSubmonoid G) :
    (pointedCone W).IsPointed := by
  rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hz_eq⟩
  have hsum_zero : QuotientAddGroup.mk' (pointedKer W) (z₁ + z₂) = 0 := by
    rw [map_add, show QuotientAddGroup.mk' (pointedKer W) z₂ =
      -QuotientAddGroup.mk' (pointedKer W) z₁ from hz_eq, add_neg_cancel]
  have hsum_mem : z₁ + z₂ ∈ pointedKer W :=
    (QuotientAddGroup.eq_zero_iff (N := pointedKer W) (z₁ + z₂)).mp hsum_zero
  have hz₁_neg : -z₁ ∈ W := by
    have heq : -z₁ = z₂ + -(z₁ + z₂) := by abel
    rw [heq]
    exact W.add_mem hz₂ hsum_mem.2
  exact (QuotientAddGroup.eq_zero_iff (N := pointedKer W) z₁).mpr ⟨hz₁, hz₁_neg⟩

private instance instFactIsPointedPointedCone {G : Type u} [AddCommGroup G]
    (W : AddSubmonoid G) : Fact (pointedCone W).IsPointed :=
  ⟨isPointed_pointedCone W⟩

private def liftPointedCone {G : Type u} [AddCommGroup G] (W : AddSubmonoid G)
    {T : Type v} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (φ₁ : G →+ T) (hφ₁ : ∀ z ∈ W, 0 ≤ φ₁ z) : Order.WithCone (pointedCone W) →+o T :=
  let hker : pointedKer W ≤ φ₁.ker := fun z ⟨hz, hnz⟩ ↦ by
    rw [AddMonoidHom.mem_ker]
    exact le_antisymm (neg_nonneg.mp (by rw [← map_neg]; exact hφ₁ (-z) hnz)) (hφ₁ z hz)
  let φ₂ : (G ⧸ pointedKer W) →+ T := QuotientAddGroup.lift (pointedKer W) φ₁ hker
  { toAddMonoidHom := φ₂.comp (Order.WithCone.ofCone (pointedCone W)).toAddMonoidHom
    monotone' := fun x y hxy ↦ by
      rw [Order.WithCone.le_iff_sub_mem] at hxy
      rcases hxy with ⟨z, hz, hz_eq⟩
      rw [← sub_nonneg]
      change 0 ≤ φ₂ (Order.WithCone.ofCone (pointedCone W) y) -
        φ₂ (Order.WithCone.ofCone (pointedCone W) x)
      rw [← map_sub, ← hz_eq]
      exact hφ₁ z hz }

end PointedKernel

/-! ### Coequalizers in `Order.POGUnitCat` -/

section Coequalizers

private def coeqRel {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) : AddSubgroup B :=
  AddSubgroup.closure { z : B | ∃ a : A, z = f a - g a }

private abbrev CoeqQuot₁ {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) : Type u :=
  B ⧸ coeqRel f g

private def coeqWedge {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    AddSubmonoid (CoeqQuot₁ f g) :=
  (AddSubmonoid.nonneg B).map (QuotientAddGroup.mk' (coeqRel f g))

private abbrev CoeqCarrier {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) : Type u :=
  Order.WithCone (pointedCone (coeqWedge f g))

private def coeqπAux {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    B →+o CoeqCarrier f g where
  toAddMonoidHom :=
    (Order.WithCone.toCone (pointedCone (coeqWedge f g))).toAddMonoidHom.comp
      ((QuotientAddGroup.mk' (pointedKer (coeqWedge f g))).comp
        (QuotientAddGroup.mk' (coeqRel f g)))
  monotone' b₁ b₂ hb := by
    rw [Order.WithCone.le_iff_sub_mem]
    refine ⟨QuotientAddGroup.mk' (coeqRel f g) (b₂ - b₁), ?_, by simp [map_sub]⟩
    exact ⟨b₂ - b₁, sub_nonneg.mpr hb, rfl⟩

private lemma coeqπAux_surjective {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    Function.Surjective (coeqπAux f g) :=
  (Order.WithCone.toCone _).surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _))

private lemma isOrderUnit_coeqUnit {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    Order.IsOrderUnit (coeqπAux f g B.unit) := by
  refine ⟨by simpa using OrderHomClass.mono (coeqπAux f g) B.isOrderUnit_unit.nonneg,
    fun x ↦ ?_⟩
  obtain ⟨b, rfl⟩ := coeqπAux_surjective f g x
  obtain ⟨n, hlo, hhi⟩ := B.isOrderUnit_unit.2 b
  refine ⟨n, ?_, ?_⟩
  · simpa [map_neg, map_nsmul] using OrderHomClass.mono (coeqπAux f g) hlo
  · simpa [map_nsmul] using OrderHomClass.mono (coeqπAux f g) hhi

private lemma coeqCarrier_nonneg_iff {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B)
    {x : CoeqCarrier f g} : 0 ≤ x ↔ ∃ b : B, 0 ≤ b ∧ coeqπAux f g b = x := by
  rw [Order.WithCone.nonneg_iff_mem]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hbx⟩
    exact ⟨b, hb, (Order.WithCone.ofCone _).injective
      ((Order.WithCone.ofCone_toCone _ _).trans hbx)⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨QuotientAddGroup.mk' (coeqRel f g) b, ⟨b, hb, rfl⟩, rfl⟩

private def coeqLiftAux {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B)
    {T : Type v} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (h : B →+o T) (hfg : ∀ a : A, h (f a) = h (g a)) : CoeqCarrier f g →+o T :=
  let hker : coeqRel f g ≤ h.toAddMonoidHom.ker := by
    rw [coeqRel, AddSubgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr (hfg a)
  let φ₁ : CoeqQuot₁ f g →+ T := QuotientAddGroup.lift (coeqRel f g) h.toAddMonoidHom hker
  have hwedge : ∀ z ∈ coeqWedge f g, 0 ≤ φ₁ z := by
    rintro _ ⟨b, hb, rfl⟩
    change 0 ≤ h b
    simpa using OrderHomClass.mono h hb
  liftPointedCone (coeqWedge f g) φ₁ hwedge

/-- The coequalizer of two parallel morphisms `f, g : UnitalPOGroupHom A B` in
`Order.POGUnitCat`. -/
def coequalizerObj {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    UnitalPOGroup.{u} where
  carrier := CoeqCarrier f g
  unit := coeqπAux f g B.unit
  isOrderUnit_unit := isOrderUnit_coeqUnit f g

/-- The canonical quotient morphism `B → coequalizerObj f g` in `UnitalPOGroupHom`. -/
def coequalizerπ {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    UnitalPOGroupHom B (coequalizerObj f g) where
  toOrderAddMonoidHom := coeqπAux f g
  map_unit' := rfl

/-- The canonical coequalizer projection `coequalizerπ f g` is surjective. -/
theorem coequalizerπ_surjective {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    Function.Surjective (coequalizerπ f g) :=
  coeqπAux_surjective f g

/-- Pointwise coequalization `(coequalizerπ f g) (f a) = (coequalizerπ f g) (g a)`. -/
theorem coequalizerπ_apply_eq {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) (a : A) :
    coequalizerπ f g (f a) = coequalizerπ f g (g a) := by
  have hmem : f a - g a ∈ coeqRel f g := AddSubgroup.subset_closure ⟨a, rfl⟩
  have hq : QuotientAddGroup.mk' (coeqRel f g) (f a - g a) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  have heq : QuotientAddGroup.mk' (coeqRel f g) (f a) =
      QuotientAddGroup.mk' (coeqRel f g) (g a) :=
    sub_eq_zero.mp (by simpa [map_sub] using hq)
  exact congrArg (Order.WithCone.toCone (pointedCone (coeqWedge f g)))
    (congrArg (QuotientAddGroup.mk' (pointedKer (coeqWedge f g))) heq)

/-- Categorical coequalization `(coequalizerπ f g).comp f = (coequalizerπ f g).comp g`. -/
theorem coequalizerπ_comp {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B) :
    (coequalizerπ f g).comp f = (coequalizerπ f g).comp g :=
  UnitalPOGroupHom.ext (coequalizerπ_apply_eq f g)

/-- Nonnegativity in `coequalizerObj f g` is the image of the nonnegative cone of `B`. -/
theorem coequalizerObj_nonneg_iff {A B : UnitalPOGroup.{u}} (f g : UnitalPOGroupHom A B)
    {x : coequalizerObj f g} : 0 ≤ x ↔ ∃ b : B, 0 ≤ b ∧ coequalizerπ f g b = x :=
  coeqCarrier_nonneg_iff f g

/-- Universe-polymorphic universal factorization of a coequalizing monotone homomorphism
`h : B →+o T` out of `coequalizerObj f g` into any ordered abelian group `T : Type v`. -/
def coequalizerLiftOrderHom {A B : UnitalPOGroup.{u}} {f g : UnitalPOGroupHom A B}
    {T : Type v} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (h : B →+o T) (hfg : ∀ a : A, h (f a) = h (g a)) : coequalizerObj f g →+o T :=
  coeqLiftAux f g h hfg

@[simp, grind =] theorem coequalizerLiftOrderHom_apply {A B : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom A B} {T : Type v} [AddCommGroup T] [PartialOrder T]
    [IsOrderedAddMonoid T] (h : B →+o T) (hfg : ∀ a : A, h (f a) = h (g a)) (b : B) :
    coequalizerLiftOrderHom h hfg (coequalizerπ f g b) = h b := by rfl

/-- Uniqueness of any map out of `coequalizerObj f g` factoring `h` through
`coequalizerπ f g`. -/
theorem coequalizerLiftOrderHom_unique {A B : UnitalPOGroup.{u}} {f g : UnitalPOGroupHom A B}
    {T : Type v} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (h : B →+o T) (hfg : ∀ a : A, h (f a) = h (g a)) (m : coequalizerObj f g →+o T)
    (hm : ∀ b : B, m (coequalizerπ f g b) = h b) : m = coequalizerLiftOrderHom h hfg := by
  ext x
  obtain ⟨b, rfl⟩ := coequalizerπ_surjective f g x
  exact (hm b).trans (coequalizerLiftOrderHom_apply h hfg b).symm

/-- Universal factorization `coequalizerObj f g → T` in `UnitalPOGroupHom` of a morphism
`h : UnitalPOGroupHom B T` satisfying `h.comp f = h.comp g`. -/
def coequalizerLift {A B T : UnitalPOGroup.{u}} {f g : UnitalPOGroupHom A B}
    (h : UnitalPOGroupHom B T) (hfg : h.comp f = h.comp g) :
    UnitalPOGroupHom (coequalizerObj f g) T where
  toOrderAddMonoidHom :=
    coequalizerLiftOrderHom h.toOrderAddMonoidHom (fun a ↦ DFunLike.congr_fun hfg a)
  map_unit' :=
    (coequalizerLiftOrderHom_apply h.toOrderAddMonoidHom
      (fun a ↦ DFunLike.congr_fun hfg a) B.unit).trans h.map_unit

@[simp, grind =] theorem coequalizerLift_apply {A B T : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom A B} (h : UnitalPOGroupHom B T) (hfg : h.comp f = h.comp g)
    (b : B) :
    coequalizerLift h hfg (coequalizerπ f g b) = h b := by rfl

@[simp, grind =] theorem coequalizerLift_comp {A B T : UnitalPOGroup.{u}}
    {f g : UnitalPOGroupHom A B} (h : UnitalPOGroupHom B T) (hfg : h.comp f = h.comp g) :
    (coequalizerLift h hfg).comp (coequalizerπ f g) = h :=
  UnitalPOGroupHom.ext (coequalizerLift_apply h hfg)

/-- Uniqueness of the universal coequalizer lift `coequalizerLift h hfg`. -/
theorem coequalizerLift_unique {A B T : UnitalPOGroup.{u}} {f g : UnitalPOGroupHom A B}
    (h : UnitalPOGroupHom B T) (hfg : h.comp f = h.comp g)
    (m : UnitalPOGroupHom (coequalizerObj f g) T) (hm : m.comp (coequalizerπ f g) = h) :
    m = coequalizerLift h hfg := by
  ext x
  obtain ⟨b, rfl⟩ := coequalizerπ_surjective f g x
  exact (DFunLike.congr_fun hm b).trans (coequalizerLift_apply h hfg b).symm

/-- Explicit coequalizer cofork for `f, g : A ⟶ B` in `Order.POGUnitCat.{u}`. -/
@[expose] def coequalizerCofork {A B : POGUnitCat.{u}} (f g : A ⟶ B) : Limits.Cofork f g :=
  Limits.Cofork.ofπ (ofHom (coequalizerπ f.hom g.hom))
    (by ext a; exact coequalizerπ_apply_eq f.hom g.hom a)

/-- The cocone point of `coequalizerCofork f g` is `coequalizerObj f.hom g.hom`. -/
theorem coequalizerCofork_pt {A B : POGUnitCat.{u}} (f g : A ⟶ B) :
    (coequalizerCofork f g).pt = coequalizerObj f.hom g.hom := rfl

@[simp, grind =] theorem coequalizerCofork_π {A B : POGUnitCat.{u}} (f g : A ⟶ B) :
    (coequalizerCofork f g).π = ofHom (coequalizerπ f.hom g.hom) := rfl

/-- `Order.POGUnitCat.coequalizerCofork f g` is a colimit cocone in `Order.POGUnitCat.{u}`. -/
def isColimitCoequalizerCofork {A B : POGUnitCat.{u}} (f g : A ⟶ B) :
    Limits.IsColimit (coequalizerCofork f g) :=
  Limits.Cofork.IsColimit.mk (coequalizerCofork f g)
    (fun s ↦ ofHom (coequalizerLift s.π.hom (by simpa using congrArg Hom.hom s.condition)))
    (fun s ↦ Hom.ext
      (coequalizerLift_comp s.π.hom (by simpa using congrArg Hom.hom s.condition)))
    (fun s m hm ↦ Hom.ext (coequalizerLift_unique s.π.hom
      (by simpa using congrArg Hom.hom s.condition) m.hom (congrArg Hom.hom hm)))

private instance instHasColimitParallelPair {A B : POGUnitCat.{u}} (f g : A ⟶ B) :
    Limits.HasColimit (Limits.parallelPair f g) :=
  Limits.HasColimit.mk ⟨coequalizerCofork f g, isColimitCoequalizerCofork f g⟩

/-- `Order.POGUnitCat.{u}` admits all coequalizers. -/
instance instHasCoequalizers : Limits.HasCoequalizers POGUnitCat.{u} :=
  Limits.hasCoequalizers_of_hasColimit_parallelPair POGUnitCat.{u}

end Coequalizers

/-! ### Small Coproducts in `Order.POGUnitCat` -/

section Coproducts

open scoped DirectSum

private abbrev CoprodBase {ι : Type u} (A : ι → UnitalPOGroup.{u}) : Type u :=
  ULift.{u} ℤ × (⨁ i : ι, (A i : Type u))

private noncomputable def coprodOf {ι : Type u} (A : ι → UnitalPOGroup.{u}) (i : ι) :
    A i →+ ⨁ j : ι, (A j : Type u) :=
  let _ := Classical.decEq ι
  DirectSum.of (fun j ↦ (A j : Type u)) i

private lemma toAddMonoid_coprodOf {ι : Type u} [DecidableEq ι] (A : ι → UnitalPOGroup.{u})
    {G : Type v} [AddCommMonoid G] (φ : ∀ i : ι, A i →+ G) (i : ι) (a : A i) :
    DirectSum.toAddMonoid φ (coprodOf A i a) = φ i a := by
  dsimp only [coprodOf]
  convert DirectSum.toAddMonoid_of φ i a

private noncomputable def coprodRel {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    AddSubgroup (CoprodBase A) :=
  AddSubgroup.closure
    { z : CoprodBase A | ∃ i : ι, z = (ULift.up 1, -(coprodOf A i (A i).unit)) }

private abbrev CoprodQuot₁ {ι : Type u} (A : ι → UnitalPOGroup.{u}) : Type u :=
  CoprodBase A ⧸ coprodRel A

private noncomputable def coprodWedge {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    AddSubmonoid (CoprodQuot₁ A) :=
  AddSubmonoid.closure
    ({ QuotientAddGroup.mk' (coprodRel A) (ULift.up 1, 0) } ∪
      { z : CoprodQuot₁ A | ∃ (i : ι) (a : A i),
        0 ≤ a ∧ z = QuotientAddGroup.mk' (coprodRel A) (0, coprodOf A i a) })

private abbrev CoprodCarrier {ι : Type u} (A : ι → UnitalPOGroup.{u}) : Type u :=
  Order.WithCone (pointedCone (coprodWedge A))

private noncomputable def coprodπAux {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    CoprodBase A →+ CoprodCarrier A :=
  (Order.WithCone.toCone (pointedCone (coprodWedge A))).toAddMonoidHom.comp
    ((QuotientAddGroup.mk' (pointedKer (coprodWedge A))).comp
      (QuotientAddGroup.mk' (coprodRel A)))

private lemma coprodπAux_surjective {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    Function.Surjective (coprodπAux A) :=
  (Order.WithCone.toCone _).surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective _))

private lemma coprodπAux_unit_nonneg {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    0 ≤ coprodπAux A (ULift.up 1, 0) := by
  rw [Order.WithCone.nonneg_iff_mem]
  refine ⟨QuotientAddGroup.mk' (coprodRel A) (ULift.up 1, 0), ?_, rfl⟩
  exact AddSubmonoid.subset_closure (Or.inl rfl)

private lemma coprodπAux_of_nonneg {ι : Type u} (A : ι → UnitalPOGroup.{u})
    (i : ι) {a : A i} (ha : 0 ≤ a) :
    0 ≤ coprodπAux A (0, coprodOf A i a) := by
  rw [Order.WithCone.nonneg_iff_mem]
  refine ⟨QuotientAddGroup.mk' (coprodRel A) (0, coprodOf A i a), ?_, rfl⟩
  exact AddSubmonoid.subset_closure (Or.inr ⟨i, a, ha, rfl⟩)

private lemma coprodπAux_of_unit {ι : Type u} (A : ι → UnitalPOGroup.{u}) (i : ι) :
    coprodπAux A (0, coprodOf A i (A i).unit) = coprodπAux A (ULift.up 1, 0) := by
  have hmem : (ULift.up (1 : ℤ), -(coprodOf A i (A i).unit)) ∈ coprodRel A :=
    AddSubgroup.subset_closure ⟨i, rfl⟩
  have hq : QuotientAddGroup.mk' (coprodRel A) (ULift.up 1, 0) -
      QuotientAddGroup.mk' (coprodRel A) (0, coprodOf A i (A i).unit) = 0 := by
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (by simpa using hmem)
  have heq : QuotientAddGroup.mk' (coprodRel A) (0, coprodOf A i (A i).unit) =
      QuotientAddGroup.mk' (coprodRel A) (ULift.up 1, 0) :=
    (sub_eq_zero.mp hq).symm
  exact congrArg (Order.WithCone.toCone (pointedCone (coprodWedge A)))
    (congrArg (QuotientAddGroup.mk' (pointedKer (coprodWedge A))) heq)

private lemma isOrderUnit_coprodUnit {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    Order.IsOrderUnit (coprodπAux A (ULift.up 1, 0)) := by
  let _ := Classical.decEq ι
  have hu_nn : 0 ≤ coprodπAux A (ULift.up 1, 0) := coprodπAux_unit_nonneg A
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul hu_nn fun x ↦ ?_
  obtain ⟨⟨k, d⟩, rfl⟩ := coprodπAux_surjective A x
  have hk_bound : coprodπAux A (k, 0) ≤ k.down.natAbs • coprodπAux A (ULift.up 1, 0) := by
    have hk_eq : (k, (0 : ⨁ j : ι, (A j : Type u))) = k.down • (ULift.up 1, 0) := by
      ext <;> simp
    rw [hk_eq, map_zsmul, ← sub_nonneg]
    have hdiff :
        0 ≤ (((k.down.natAbs : ℤ) - k.down).toNat : ℤ) • coprodπAux A (ULift.up 1, 0) := by
      rw [natCast_zsmul]
      exact nsmul_nonneg hu_nn _
    rw [Int.toNat_of_nonneg (by omega), sub_zsmul, natCast_zsmul, ← sub_eq_add_neg] at hdiff
    exact hdiff
  have hd_bound : ∃ n : ℕ, coprodπAux A (0, d) ≤ n • coprodπAux A (ULift.up 1, 0) := by
    induction d using DirectSum.induction_on with
    | zero => exact ⟨0, by rw [← Prod.zero_eq_mk, map_zero, zero_nsmul]⟩
    | of i a =>
      obtain ⟨n, -, ha_hi⟩ := (A i).isOrderUnit_unit.2 a
      refine ⟨n, ?_⟩
      have hdiff_nn : 0 ≤ coprodπAux A (0, coprodOf A i (n • (A i).unit - a)) :=
        coprodπAux_of_nonneg A i (sub_nonneg.mpr ha_hi)
      have hdiff_eq : coprodπAux A (0, coprodOf A i (n • (A i).unit - a)) =
          n • coprodπAux A (ULift.up 1, 0) - coprodπAux A (0, coprodOf A i a) := by
        have hsub : coprodOf A i (n • (A i).unit - a) =
            n • coprodOf A i (A i).unit - coprodOf A i a := by rw [map_sub, map_nsmul]
        rw [hsub]
        have hpair : ((0 : ULift.{u} ℤ), n • coprodOf A i (A i).unit - coprodOf A i a) =
            n • ((0 : ULift.{u} ℤ), coprodOf A i (A i).unit) - (0, coprodOf A i a) := by
          ext <;> simp
        rw [hpair, map_sub, map_nsmul, coprodπAux_of_unit]
      rw [hdiff_eq, sub_nonneg] at hdiff_nn
      exact hdiff_nn
    | add d₁ d₂ ih₁ ih₂ =>
      obtain ⟨n₁, hn₁⟩ := ih₁
      obtain ⟨n₂, hn₂⟩ := ih₂
      refine ⟨n₁ + n₂, ?_⟩
      have hadd : (0, d₁ + d₂) = ((0, d₁) : CoprodBase A) + (0, d₂) := by simp
      rw [hadd, map_add, add_nsmul]
      exact add_le_add hn₁ hn₂
  obtain ⟨n, hn⟩ := hd_bound
  refine ⟨k.down.natAbs + n, ?_⟩
  have hkd : (k, d) = ((k, 0) : CoprodBase A) + (0, d) := by simp
  rw [hkd, map_add, add_nsmul]
  exact add_le_add hk_bound hn

private noncomputable def coprodInlAux {ι : Type u} (A : ι → UnitalPOGroup.{u}) (i : ι) :
    A i →+o CoprodCarrier A where
  toAddMonoidHom := (coprodπAux A).comp
    { toFun := fun a ↦ (0, coprodOf A i a)
      map_zero' := by simp
      map_add' := fun a₁ a₂ ↦ by simp }
  monotone' a₁ a₂ ha := by
    rw [← sub_nonneg]
    change 0 ≤ coprodπAux A (0, coprodOf A i a₂) - coprodπAux A (0, coprodOf A i a₁)
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, ← map_sub]
    exact coprodπAux_of_nonneg A i (sub_nonneg.mpr ha)

private noncomputable def coprodDescAux {ι : Type u} (A : ι → UnitalPOGroup.{u})
    {T : Type v} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
    (uT : T) (huT : 0 ≤ uT) (h : ∀ i : ι, A i →+o T) (hunit : ∀ i : ι, h i (A i).unit = uT) :
    CoprodCarrier A →+o T :=
  let _ := Classical.decEq ι
  let dsHom : (⨁ i : ι, (A i : Type u)) →+ T :=
    DirectSum.toAddMonoid fun i ↦ (h i).toAddMonoidHom
  let φ₀ : CoprodBase A →+ T :=
    { toFun := fun p ↦ p.1.down • uT + dsHom p.2
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, ULift.add_down, add_zsmul, map_add]
        abel }
  have hrel : coprodRel A ≤ φ₀.ker := by
    rw [coprodRel, AddSubgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    change (1 : ℤ) • uT + dsHom (-(coprodOf A i (A i).unit)) = 0
    rw [one_zsmul, map_neg]
    have hds : dsHom (coprodOf A i (A i).unit) = h i (A i).unit :=
      toAddMonoid_coprodOf A (fun j ↦ (h j).toAddMonoidHom) i (A i).unit
    rw [hds, hunit i, add_neg_cancel]
  let φ₁ : CoprodQuot₁ A →+ T := QuotientAddGroup.lift (coprodRel A) φ₀ hrel
  have hwedge : ∀ z ∈ coprodWedge A, 0 ≤ φ₁ z := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨i, a, ha, rfl⟩
      · change 0 ≤ (1 : ℤ) • uT + dsHom 0
        simpa using huT
      · change 0 ≤ (0 : ℤ) • uT + dsHom (coprodOf A i a)
        have hds : dsHom (coprodOf A i a) = h i a :=
          toAddMonoid_coprodOf A (fun j ↦ (h j).toAddMonoidHom) i a
        rw [zero_zsmul, zero_add, hds]
        simpa using OrderHomClass.mono (h i) ha
    | zero => rw [map_zero]
    | add _ _ _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  liftPointedCone (coprodWedge A) φ₁ hwedge

/-- The small coproduct of a family `A : ι → UnitalPOGroup.{u}` (`ι : Type u`) in
`Order.POGUnitCat.{u}`, obtained by amalgamating all component order units with a `ℤ`-copy of
the unit and quotienting by the pointedness kernel. -/
noncomputable def coprodObj {ι : Type u} (A : ι → UnitalPOGroup.{u}) : UnitalPOGroup.{u} where
  carrier := CoprodCarrier A
  unit := coprodπAux A (ULift.up 1, 0)
  isOrderUnit_unit := isOrderUnit_coprodUnit A

/-- Canonical `i`-th coproduct inclusion `A i → coprodObj A` in `UnitalPOGroupHom`. -/
noncomputable def inl {ι : Type u} {A : ι → UnitalPOGroup.{u}} (i : ι) :
    UnitalPOGroupHom (A i) (coprodObj A) where
  toOrderAddMonoidHom := coprodInlAux A i
  map_unit' := coprodπAux_of_unit A i

private noncomputable def coprodπ {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    CoprodBase A →+ coprodObj A :=
  coprodπAux A

private lemma coprodπ_surjective {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    Function.Surjective (coprodπ A) :=
  coprodπAux_surjective A

private lemma coprodπ_unit {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    coprodπ A (ULift.up 1, 0) = (coprodObj A).unit := by rfl

private lemma coprodπ_of {ι : Type u} (A : ι → UnitalPOGroup.{u}) (i : ι) (a : A i) :
    coprodπ A (0, coprodOf A i a) = inl i a := by rfl

/-- The subgroup generated by `(coprodObj A).unit` and the images of all inclusions `inl i`
is the entire group `coprodObj A`. -/
theorem coprodObj_closure_eq_top {ι : Type u} (A : ι → UnitalPOGroup.{u}) :
    AddSubgroup.closure
        ({ (coprodObj A).unit } ∪ ⋃ i : ι, Set.range (inl (A := A) i)) = ⊤ := by
  let _ := Classical.decEq ι
  let S := AddSubgroup.closure
    ({ (coprodObj A).unit } ∪ ⋃ i : ι, Set.range (inl (A := A) i))
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨⟨k, d⟩, rfl⟩ := coprodπ_surjective A x
  have hd_mem : ∀ d' : ⨁ i : ι, (A i : Type u), coprodπ A (0, d') ∈ S := by
    intro d'
    induction d' using DirectSum.induction_on with
    | zero =>
      rw [← Prod.zero_eq_mk, map_zero]
      exact S.zero_mem
    | of i a =>
      change coprodπ A (0, coprodOf A i a) ∈ S
      rw [coprodπ_of]
      exact AddSubgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a, rfl⟩⟩))
    | add d₁ d₂ ih₁ ih₂ =>
      have hadd : (0, d₁ + d₂) = ((0, d₁) : CoprodBase A) + (0, d₂) := by simp
      rw [hadd, map_add]
      exact S.add_mem ih₁ ih₂
  have hkd : (k, d) = k.down • ((ULift.up 1, 0) : CoprodBase A) + (0, d) := by ext <;> simp
  rw [hkd, map_add, map_zsmul, coprodπ_unit]
  exact S.add_mem (S.zsmul_mem (AddSubgroup.subset_closure (Or.inl rfl)) k.down) (hd_mem d)

/-- Pointwise extensionality on `(coprodObj A).unit` and the inclusions `inl i` for additive
homomorphisms out of `coprodObj A`. -/
theorem eq_of_eq_on_unit_and_inl {ι : Type u} {A : ι → UnitalPOGroup.{u}}
    {F₁ F₂ G : Type*} [AddGroup G]
    [FunLike F₁ (coprodObj A) G] [AddMonoidHomClass F₁ (coprodObj A) G]
    [FunLike F₂ (coprodObj A) G] [AddMonoidHomClass F₂ (coprodObj A) G]
    (g₁ : F₁) (g₂ : F₂) (hu : g₁ (coprodObj A).unit = g₂ (coprodObj A).unit)
    (hi : ∀ (i : ι) (a : A i), g₁ (inl i a) = g₂ (inl i a)) (x : coprodObj A) :
    g₁ x = g₂ x := by
  let m₁ : coprodObj A →+ G := AddMonoidHom.ofClass g₁
  let m₂ : coprodObj A →+ G := AddMonoidHom.ofClass g₂
  have hloc : AddSubgroup.closure
      ({ (coprodObj A).unit } ∪ ⋃ i : ι, Set.range (inl (A := A) i)) ≤
      AddMonoidHom.eqLocus m₁ m₂ := by
    rw [AddSubgroup.closure_le]
    rintro _ (rfl | hy)
    · exact hu
    · obtain ⟨i, ⟨a, rfl⟩⟩ := Set.mem_iUnion.mp hy
      exact hi i a
  rw [coprodObj_closure_eq_top A, top_le_iff] at hloc
  have hx : x ∈ AddMonoidHom.eqLocus m₁ m₂ := by rw [hloc]; trivial
  exact hx

private lemma coprodCarrier_nonneg_iff {ι : Type u} (A : ι → UnitalPOGroup.{u})
    {x : CoprodCarrier A} :
    0 ≤ x ↔ x ∈ AddSubmonoid.closure
      ({ coprodπAux A (ULift.up 1, 0) } ∪
        { z : CoprodCarrier A | ∃ (i : ι) (a : A i), 0 ≤ a ∧ z = coprodInlAux A i a }) := by
  let P := AddSubmonoid.closure
    ({ coprodπAux A (ULift.up 1, 0) } ∪
      { z : CoprodCarrier A | ∃ (i : ι) (a : A i), 0 ≤ a ∧ z = coprodInlAux A i a })
  constructor
  · intro hx
    rw [Order.WithCone.nonneg_iff_mem] at hx
    rcases hx with ⟨z, hz, hzx⟩
    have hx_eq : x = Order.WithCone.toCone (pointedCone (coprodWedge A))
        (QuotientAddGroup.mk' (pointedKer (coprodWedge A)) z) :=
      (Order.WithCone.ofCone _).injective (by simpa using hzx.symm)
    rw [hx_eq]
    clear hzx hx_eq
    induction hz using AddSubmonoid.closure_induction with
    | mem _ hy =>
      rcases hy with rfl | ⟨i, a, ha, rfl⟩
      · exact AddSubmonoid.subset_closure (Or.inl rfl)
      · exact AddSubmonoid.subset_closure (Or.inr ⟨i, a, ha, rfl⟩)
    | zero => rw [map_zero, map_zero]; exact P.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add]; exact P.add_mem ih₁ ih₂
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem _ hy =>
      rcases hy with rfl | ⟨i, a, ha, rfl⟩
      · exact coprodπAux_unit_nonneg A
      · simpa using OrderHomClass.mono (coprodInlAux A i) ha
    | zero => exact le_rfl
    | add _ _ _ _ hx₁ hx₂ => exact add_nonneg hx₁ hx₂

/-- Nonnegativity in `coprodObj A` characterizes the submonoid generated by the unit and the
images of the nonnegative cones `(A i)⁺`. -/
theorem coprodObj_nonneg_iff {ι : Type u} (A : ι → UnitalPOGroup.{u}) {x : coprodObj A} :
    0 ≤ x ↔ x ∈ AddSubmonoid.closure
      ({ (coprodObj A).unit } ∪
        { z : coprodObj A | ∃ (i : ι) (a : A i), 0 ≤ a ∧ z = inl i a }) :=
  coprodCarrier_nonneg_iff A

/-- Universe-polymorphic universal coproduct descender into any `T : UnitalPOGroup.{v}` for a
family of unit-preserving monotone homomorphisms `h i : A i →+o T`. -/
noncomputable def descOrderHom {ι : Type u} {A : ι → UnitalPOGroup.{u}} {T : UnitalPOGroup.{v}}
    (h : ∀ i : ι, A i →+o T) (hunit : ∀ i : ι, h i (A i).unit = T.unit) :
    coprodObj A →+o T :=
  coprodDescAux A T.unit T.isOrderUnit_unit.nonneg h hunit

@[simp, grind =] theorem descOrderHom_unit {ι : Type u} {A : ι → UnitalPOGroup.{u}}
    {T : UnitalPOGroup.{v}} (h : ∀ i : ι, A i →+o T)
    (hunit : ∀ i : ι, h i (A i).unit = T.unit) :
    descOrderHom h hunit (coprodObj A).unit = T.unit := by
  let _ := Classical.decEq ι
  change (1 : ℤ) • T.unit +
    DirectSum.toAddMonoid (fun i ↦ (h i).toAddMonoidHom) 0 = T.unit
  simp

@[simp, grind =] theorem descOrderHom_inl {ι : Type u} {A : ι → UnitalPOGroup.{u}}
    {T : UnitalPOGroup.{v}} (h : ∀ i : ι, A i →+o T)
    (hunit : ∀ i : ι, h i (A i).unit = T.unit) (i : ι) (a : A i) :
    descOrderHom h hunit (inl i a) = h i a := by
  let _ := Classical.decEq ι
  change (0 : ℤ) • T.unit +
    DirectSum.toAddMonoid (fun j ↦ (h j).toAddMonoidHom) (coprodOf A i a) = h i a
  rw [zero_zsmul, zero_add]
  exact toAddMonoid_coprodOf A (fun j ↦ (h j).toAddMonoidHom) i a

/-- Uniqueness of `descOrderHom` among unit-preserving monotone homomorphisms out of
`coprodObj A`. -/
theorem descOrderHom_unique {ι : Type u} {A : ι → UnitalPOGroup.{u}} {T : UnitalPOGroup.{v}}
    (h : ∀ i : ι, A i →+o T) (hunit : ∀ i : ι, h i (A i).unit = T.unit)
    (g : coprodObj A →+o T) (gu : g (coprodObj A).unit = T.unit)
    (hg : ∀ (i : ι) (a : A i), g (inl i a) = h i a) :
    g = descOrderHom h hunit :=
  OrderAddMonoidHom.ext <| eq_of_eq_on_unit_and_inl g (descOrderHom h hunit)
    (gu.trans (descOrderHom_unit h hunit).symm)
    (fun i a ↦ (hg i a).trans (descOrderHom_inl h hunit i a).symm)

/-- Universal coproduct descender `coprodObj A → T` in `UnitalPOGroupHom` induced by a family
`h : ∀ i, UnitalPOGroupHom (A i) T`. -/
noncomputable def desc {ι : Type u} {A : ι → UnitalPOGroup.{u}} {T : UnitalPOGroup.{u}}
    (h : ∀ i : ι, UnitalPOGroupHom (A i) T) : UnitalPOGroupHom (coprodObj A) T where
  toOrderAddMonoidHom :=
    descOrderHom (fun i ↦ (h i).toOrderAddMonoidHom) (fun i ↦ (h i).map_unit)
  map_unit' := descOrderHom_unit (fun i ↦ (h i).toOrderAddMonoidHom) (fun i ↦ (h i).map_unit)

@[simp, grind =] theorem desc_inl_apply {ι : Type u} {A : ι → UnitalPOGroup.{u}}
    {T : UnitalPOGroup.{u}} (h : ∀ i : ι, UnitalPOGroupHom (A i) T) (i : ι) (a : A i) :
    desc h (inl i a) = h i a :=
  descOrderHom_inl (fun j ↦ (h j).toOrderAddMonoidHom) (fun j ↦ (h j).map_unit) i a

@[simp, grind =] theorem desc_inl {ι : Type u} {A : ι → UnitalPOGroup.{u}}
    {T : UnitalPOGroup.{u}} (h : ∀ i : ι, UnitalPOGroupHom (A i) T) (i : ι) :
    (desc h).comp (inl i) = h i :=
  UnitalPOGroupHom.ext (desc_inl_apply h i)

/-- Uniqueness of the universal coproduct morphism `desc h`. -/
theorem desc_unique {ι : Type u} {A : ι → UnitalPOGroup.{u}} {T : UnitalPOGroup.{u}}
    (h : ∀ i : ι, UnitalPOGroupHom (A i) T) (g : UnitalPOGroupHom (coprodObj A) T)
    (hg : ∀ i : ι, g.comp (inl i) = h i) : g = desc h :=
  UnitalPOGroupHom.ext <| eq_of_eq_on_unit_and_inl g (desc h)
    (g.map_unit.trans (desc h).map_unit.symm)
    (fun i a ↦ (DFunLike.congr_fun (hg i) a).trans (desc_inl_apply h i a).symm)

/-- Explicit coproduct cofan for `A : ι → POGUnitCat.{u}` in `Order.POGUnitCat.{u}`. -/
@[expose] noncomputable def coprodCofan {ι : Type u} (A : ι → POGUnitCat.{u}) :
    Limits.Cofan A :=
  Limits.Cofan.mk (coprodObj A) (fun i ↦ ofHom (inl i))

/-- The cocone point of `coprodCofan A` is `coprodObj A`. -/
theorem coprodCofan_pt {ι : Type u} (A : ι → POGUnitCat.{u}) :
    (coprodCofan A).pt = coprodObj A := rfl

@[simp, grind =] theorem coprodCofan_inj {ι : Type u} (A : ι → POGUnitCat.{u}) (i : ι) :
    (coprodCofan A).inj i = ofHom (inl i) := rfl

/-- `Order.POGUnitCat.coprodCofan A` is a colimit cocone in `Order.POGUnitCat.{u}`. -/
noncomputable def isColimitCoprodCofan {ι : Type u} (A : ι → POGUnitCat.{u}) :
    Limits.IsColimit (coprodCofan A) :=
  Limits.Cofan.IsColimit.mk (coprodCofan A)
    (fun s ↦ ofHom (desc fun i ↦ (s.inj i).hom))
    (fun s i ↦ by ext a; exact desc_inl_apply (fun j ↦ (s.inj j).hom) i a)
    (fun s m hm ↦ Hom.ext (desc_unique (fun j ↦ (s.inj j).hom) m.hom
      (fun i ↦ congrArg Hom.hom (hm i))))

/-- `Order.POGUnitCat.{u}` admits all small coproducts indexed by `Type u`. -/
instance instHasCoproducts : Limits.HasCoproducts.{u} POGUnitCat.{u} :=
  Limits.hasCoproducts_of_colimit_cofans coprodCofan isColimitCoprodCofan

end Coproducts

/-! ### Cocompleteness and Special Cases -/

section Cocompleteness

/-- `Order.POGUnitCat.{u}` is cocomplete: it admits all small colimits indexed by
categories with objects and morphisms in `Type u`. -/
instance instHasColimits : Limits.HasColimits POGUnitCat.{u} :=
  Limits.has_colimits_of_hasCoequalizers_and_coproducts

/-- Empty-indexed coproduct in `Order.POGUnitCat.{u}` is canonically isomorphic to the initial
object `Order.uliftIntUnitalPOGroup.{u}`. -/
noncomputable def coprodEmptyIso :
    (coprodObj (PEmpty.elim : PEmpty.{u + 1} → UnitalPOGroup.{u}) : POGUnitCat.{u}) ≅
      uliftIntUnitalPOGroup.{u} where
  hom := ofHom (desc (fun i ↦ PEmpty.elim i))
  inv := ofHom (UnitalPOGroupHom.uliftIntHom _)
  hom_inv_id := Hom.ext
    ((desc_unique (fun i ↦ PEmpty.elim i) _ (fun i ↦ PEmpty.elim i)).trans
      (desc_unique (fun i ↦ PEmpty.elim i) _ (fun i ↦ PEmpty.elim i)).symm)
  inv_hom_id := uliftIntInitial.hom_ext _ _

/-- Coequalizer of equal morphisms `f, f : UnitalPOGroupHom A B` is canonically isomorphic to
`B`. -/
def coequalizerSelfIso {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    (B : POGUnitCat.{u}) ≅ coequalizerObj f f where
  hom := ofHom (coequalizerπ f f)
  inv := ofHom (coequalizerLift (UnitalPOGroupHom.id B) rfl)
  hom_inv_id := by ext b; exact coequalizerLift_apply (UnitalPOGroupHom.id B) rfl b
  inv_hom_id := by
    refine Hom.ext (UnitalPOGroupHom.ext fun x ↦ ?_)
    obtain ⟨b, rfl⟩ := coequalizerπ_surjective f f x
    change coequalizerπ f f (coequalizerLift (UnitalPOGroupHom.id B) rfl (coequalizerπ f f b)) =
      coequalizerπ f f b
    rw [coequalizerLift_apply]
    rfl

/-- In `(ℤ², (1, 1)) ⨿ (ℤ², (1, 1))`, the two summand copies of `(1, 0)` are distinct. -/
theorem inl_bool_ne_pi_int :
    inl (A := fun _ : Bool ↦
      UnitalPOGroup.of (Fin 2 → ℤ) (fun _ ↦ 1) (Order.isOrderUnit_pi_one 2))
      true (fun j ↦ if j = 0 then 1 else 0) ≠
    inl (A := fun _ : Bool ↦
      UnitalPOGroup.of (Fin 2 → ℤ) (fun _ ↦ 1) (Order.isOrderUnit_pi_one 2))
      false (fun j ↦ if j = 0 then 1 else 0) := by
  let eval0 : UnitalPOGroupHom
      (UnitalPOGroup.of (Fin 2 → ℤ) (fun _ ↦ 1) (Order.isOrderUnit_pi_one 2))
      intUnitalPOGroup :=
    { toOrderAddMonoidHom :=
        { toFun := fun v ↦ v 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          monotone' := fun _ _ h ↦ h 0 }
      map_unit' := rfl }
  let eval1 : UnitalPOGroupHom
      (UnitalPOGroup.of (Fin 2 → ℤ) (fun _ ↦ 1) (Order.isOrderUnit_pi_one 2))
      intUnitalPOGroup :=
    { toOrderAddMonoidHom :=
        { toFun := fun v ↦ v 1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
          monotone' := fun _ _ h ↦ h 1 }
      map_unit' := rfl }
  intro heq
  have hval := congrArg (desc (fun b : Bool ↦ if b then eval0 else eval1)) heq
  rw [desc_inl_apply, desc_inl_apply] at hval
  change (1 : ℤ) = 0 at hval
  omega

end Cocompleteness

end POGUnitCat

end Order
