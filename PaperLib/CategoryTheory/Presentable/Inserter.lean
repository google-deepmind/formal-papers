module

public import PaperLib.CategoryTheory.Limits.LaxEqualizer
public import PaperLib.CategoryTheory.Presentable.InserterColimits
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable

import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Accessibility of Inserter and Lax-Equalizer Categories

Given a parallel pair of functors `F G : K ⥤ L`, Mathlib's `CategoryTheory.Inserter F G`
(equivalently `CategoryTheory.LaxEqualizer F G` via `LaxEqualizer.equivInserter`) has objects
`(X, φ)` with `X : K` and `φ : F.obj X ⟶ G.obj X`, and morphisms `f : X ⟶ Y` in `K` satisfying
`F.map f ≫ ψ = φ ≫ G.map f`.

Building on colimit creation and presentability criteria in
`PaperLib.CategoryTheory.Presentable.InserterColimits`, we establish:
1. Positselski's asymmetric Inserter Accessibility Theorem: if `κ` is a regular cardinal, `μ < κ`
   is an infinite cardinal, `K` is a `κ`-accessible category admitting colimits of
   `μ.ord.ToType`-indexed chains, `L` is locally `w`-small, `F` and `G` are `κ`-accessible, and
   `F` preserves `μ.ord.ToType`-chain colimits and sends `κ`-presentable objects to
   `κ`-presentable objects (with **no** accessibility or chain-colimit hypothesis on `L`, and
   **no** `μ`-chain or `κ`-presentable preservation assumed for `G`), then `Inserter F G` and
   `LaxEqualizer F G` are `κ`-accessible, and an object `(X, φ)` is `κ`-presentable if and only
   if `X` is `κ`-presentable in `K`.
2. Concrete `[Nontrivial]` witnesses on `Type 0`, including an endofunctor coalgebra witness and
   a sharpness witness when `F` fails to preserve binary coproducts.

## Main declarations

- `CategoryTheory.Inserter.locallySmall`: local `w`-smallness of `Inserter F G` whenever `K`
  is locally `w`-small.
- `CategoryTheory.Inserter.isCardinalAccessibleCategory`,
  `CategoryTheory.Inserter.isCardinalPresentable_iff`: Positselski's asymmetric Inserter
  Accessibility Theorem on `Inserter F G`.
- `CategoryTheory.LaxEqualizer.isCardinalAccessibleCategory`,
  `CategoryTheory.LaxEqualizer.isCardinalPresentable_iff`: transferred statements for
  `LaxEqualizer F G`.
- `CategoryTheory.Inserter.nat_succ_isCardinalAccessible_and_presentable_witness`,
  `CategoryTheory.Inserter.not_unique_coproduct_lift_when_F_fails`: concrete `[Nontrivial]`
  positive and sharpness witnesses on `Type 0`.

## References

* Leonid Positselski, *The categories of corings and coalgebras over a ring are locally
  countably presentable*, arXiv:2401.02928 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

universe w v₁ v₂ u₁ u₂

namespace Inserter

section Helpers

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]

/-- Object property of objects in `Inserter F G` whose underlying object in `K` is `κ`-presentable.
-/
private abbrev objPresentable (F G : K ⥤ L) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ObjectProperty (Inserter F G) :=
  fun E ↦ IsCardinalPresentable E.obj κ

/-- Helper abbreviation for the slice category of `κ`-presentable objects over `X.obj`. -/
private abbrev baseArrow {F G : K ⥤ L} (X : Inserter F G) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Type (max u₁ v₁) :=
  CostructuredArrow (isCardinalPresentable K κ).ι X.obj

/-- Projection on objects from `CostructuredArrow (objPresentable F G κ).ι X` to
`baseArrow X κ`. -/
private abbrev baseObj {F G : K ⥤ L} {κ : Cardinal.{w}} [Fact κ.IsRegular] {X : Inserter F G}
    (d : CostructuredArrow (objPresentable F G κ).ι X) : baseArrow X κ :=
  CostructuredArrow.mk (S := (isCardinalPresentable K κ).ι) (T := X.obj)
    (Y := (⟨d.left.obj.obj, d.left.property⟩ : (isCardinalPresentable K κ).FullSubcategory))
    d.hom.hom

end Helpers

section Accessibility

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
variable {F G : K ⥤ L}
variable {κ : Cardinal.{w}} [hκ : Fact κ.IsRegular]
variable {μ : Cardinal.{w}}

/-- Helper: cardinality of arrows in a thin category `A` of cardinality `< κ` is `< κ`. -/
private lemma hasCardinalLT_arrow_of_isThin {A : Type w} [SmallCategory A] [Quiver.IsThin A]
    (hA : HasCardinalLT A κ) : HasCardinalLT (Arrow A) κ := by
  have hinj : Function.Injective (fun a : Arrow A ↦ (a.left, a.right)) := by
    intro a b hab
    cases a; cases b
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    congr 1
    exact Subsingleton.elim _ _
  have hprod : HasCardinalLT (A × A) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hA ⊢
    rw [Cardinal.mk_prod]
    simpa only [Cardinal.lift_id] using Cardinal.mul_lt_of_lt hκ.out.aleph0_le hA hA
  exact hprod.of_injective _ hinj

omit hκ in
/-- Helper: initial segment `Set.Iio j` of `μ.ord.ToType` has cardinality `< κ` when `μ < κ`. -/
private lemma hasCardinalLT_Iio_ord {j : μ.ord.ToType} (hμκ : μ < κ) :
    HasCardinalLT (Set.Iio j) κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  refine lt_of_le_of_lt (Cardinal.mk_subtype_le _) ?_
  simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hμκ

omit hκ in
/-- Helper: `μ.ord.ToType` itself has cardinality `< κ` when `μ < κ`. -/
private lemma hasCardinalLT_ord (hμκ : μ < κ) :
    HasCardinalLT μ.ord.ToType κ := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  simpa only [Cardinal.mk_toType, Cardinal.card_ord] using hμκ

/-- Helper: `μ.ord.ToType` has `OrderBot` when `μ` is infinite. -/
@[instance_reducible]
private noncomputable def orderBotOrdToType (hμ_inf : Cardinal.aleph0 ≤ μ) :
    OrderBot μ.ord.ToType := by
  have : Nonempty μ.ord.ToType :=
    Cardinal.nonempty_ord_toType (Cardinal.aleph0_pos.trans_le hμ_inf).ne'
  exact WellFoundedLT.toOrderBot _

/-- Canonical dense colimit cocone for `(isCardinalPresentable K κ).ι` at `X : K`. -/
private noncomputable def denseColimitCocone [IsCardinalAccessibleCategory.{w} K κ] (X : K) :
    IsColimit ((Functor.LeftExtension.mk (𝟭 K)
      (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X) :=
  (Functor.IsDense.isDenseAt (F := (isCardinalPresentable K κ).ι) X).some

/-- Helper morphism in `Set.Iic j` from `a ≤ b`. -/
private abbrev homIic {α : Type*} [Preorder α] {j a b : α}
    (ha : a ≤ j) (hb : b ≤ j) (hab : a ≤ b) :
    (⟨a, Set.mem_Iic.2 ha⟩ : Set.Iic j) ⟶ ⟨b, Set.mem_Iic.2 hb⟩ :=
  homOfLE (Subtype.mk_le_mk.2 hab)

/-- Helper: functoriality of `H` along composition of `CostructuredArrow` morphisms. -/
private lemma map_comp2_left_hom {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (H : K ⥤ L) {P : ObjectProperty K} {X : K} {A B C : CostructuredArrow P.ι X}
    (p : A ⟶ B) (q : B ⟶ C) :
    H.map (p ≫ q).left.hom = H.map p.left.hom ≫ H.map q.left.hom := by
  rw [CostructuredArrow.comp_left, InducedCategory.comp_hom, H.map_comp]

/-- Helper: functorial composition of `eqToHom` arrows inside `CostructuredArrow`. -/
private lemma map_eqToHom_trans {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (H : K ⥤ L) {P : ObjectProperty K} {X : K} {A B C : CostructuredArrow P.ι X}
    (h1 : A = B) (h2 : B = C) :
    H.map (eqToHom h1).left.hom ≫ H.map (eqToHom h2).left.hom =
      H.map (eqToHom (h1.trans h2)).left.hom := by
  rw [← map_comp2_left_hom, eqToHom_trans]

/-- Helper: functorial cancellation of inverse `eqToHom` arrows inside `CostructuredArrow`. -/
private lemma map_eqToHom_symm_comp {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]
    (H : K ⥤ L) {P : ObjectProperty K} {X : K} {A B : CostructuredArrow P.ι X} (h : A = B) :
    H.map (eqToHom h.symm).left.hom ≫ H.map (eqToHom h).left.hom = 𝟙 _ := by
  rw [map_eqToHom_trans, eqToHom_refl]; simp

/-- Transport `PartialChain.phi_compat` across object equalities in `baseArrow X κ`. -/
private lemma phi_compat_transport
    {X : Inserter F G}
    {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : baseArrow X κ}
    (hA1 : A₁ = A₁') (hA2 : A₂ = A₂') (hB1 : B₁ = B₁') (hB2 : B₂ = B₂')
    {φ_a : F.obj A₁.left.obj ⟶ G.obj A₂.left.obj}
    {φ_b : F.obj B₁.left.obj ⟶ G.obj B₂.left.obj}
    {φ_a0 : F.obj A₁'.left.obj ⟶ G.obj A₂'.left.obj}
    {φ_b0 : F.obj B₁'.left.obj ⟶ G.obj B₂'.left.obj}
    {m1 : B₁ ⟶ A₁} {m2 : B₂ ⟶ A₂} {m1_0 : B₁' ⟶ A₁'} {m2_0 : B₂' ⟶ A₂'}
    (hpa : φ_a = F.map (eqToHom hA1).left.hom ≫ φ_a0 ≫ G.map (eqToHom hA2.symm).left.hom)
    (hpb : φ_b = F.map (eqToHom hB1).left.hom ≫ φ_b0 ≫ G.map (eqToHom hB2.symm).left.hom)
    (hm1 : m1 = eqToHom hB1 ≫ m1_0 ≫ eqToHom hA1.symm)
    (hm2 : m2 = eqToHom hB2 ≫ m2_0 ≫ eqToHom hA2.symm)
    (hcompat : F.map m1_0.left.hom ≫ φ_a0 = φ_b0 ≫ G.map m2_0.left.hom) :
    F.map m1.left.hom ≫ φ_a = φ_b ≫ G.map m2.left.hom := by
  subst hA1; subst hA2; subst hB1; subst hB2
  rw [hpa, hpb, hm1, hm2]
  simp [hcompat]

/-- Transport `PartialChain.phi_over` across object equalities in `baseArrow X κ`. -/
private lemma phi_over_transport {X : Inserter F G}
    {A B A' B' : baseArrow X κ} (hA : A = A') (hB : B = B')
    {φ₀ : F.obj A'.left.obj ⟶ G.obj B'.left.obj}
    (hpo : φ₀ ≫ G.map B'.hom = F.map A'.hom ≫ X.hom) :
    (F.map (eqToHom hA).left.hom ≫ φ₀ ≫ G.map (eqToHom hB.symm).left.hom) ≫ G.map B.hom =
      F.map A.hom ≫ X.hom := by
  subst hA; subst hB; simp [hpo]

/-- Transport base-compatibility equations across object equalities in `baseArrow X κ`. -/
private lemma baseOK_transport
    {X : Inserter F G}
    {S₀ D₀ D₁ B₀ B₁ m_i : baseArrow X κ}
    (m_left : m_i ⟶ S₀) (d_hom : F.obj m_i.left.obj ⟶ G.obj m_i.left.obj)
    (h0' : D₀ = S₀) (h0 : B₀ = S₀) (hdb : D₀ = B₀) (hdsb : D₁ = B₁)
    {phi' : F.obj D₀.left.obj ⟶ G.obj D₁.left.obj}
    {phi_mid : F.obj B₀.left.obj ⟶ G.obj B₁.left.obj}
    {map_bot : D₀ ⟶ D₁} {map_mid : B₀ ⟶ B₁}
    (hpb : phi' = F.map (eqToHom hdb).left.hom ≫ phi_mid ≫ G.map (eqToHom hdsb.symm).left.hom)
    (hm : map_bot = eqToHom hdb ≫ map_mid ≫ eqToHom hdsb.symm)
    (hbase : F.map m_left.left.hom ≫ F.map (eqToHom h0.symm).left.hom ≫ phi_mid =
      d_hom ≫ G.map (m_left.left.hom ≫ (eqToHom h0.symm ≫ map_mid).left.hom)) :
    F.map m_left.left.hom ≫ F.map (eqToHom h0'.symm).left.hom ≫ phi' =
      d_hom ≫ G.map (m_left.left.hom ≫ (eqToHom h0'.symm ≫ map_bot).left.hom) := by
  subst h0; subst hdb; subst hdsb
  rw [hpb, hm]
  simpa using hbase

/-- Shared extension of a diagram `D : S ⥤ C` on a downward-closed subset `S : Set μ.ord.ToType`
of `Set.Iic k` by adjoining a vertex `T` via compatible transition morphisms `ι`. -/
private noncomputable def extendDiag {C : Type*} [Category C]
    (k : μ.ord.ToType) (S : Set μ.ord.ToType) [DecidablePred (· ∈ S)]
    (hS_le : ∀ {x y : μ.ord.ToType}, x ≤ y → y ∈ S → x ∈ S)
    (D : S ⥤ C) (T : C)
    (ι : ∀ x (hx : x ∈ S), D.obj ⟨x, hx⟩ ⟶ T)
    (hι : ∀ x y (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y),
      D.map (homOfLE (x := (⟨x, hx⟩ : S)) (y := ⟨y, hy⟩)
        (Subtype.mk_le_mk.2 hxy)) ≫ ι y hy = ι x hx) :
    Set.Iic k ⥤ C where
  obj x := if hx : x.val ∈ S then D.obj ⟨x.val, hx⟩ else T
  map {x y} f := by
    by_cases hx : x.val ∈ S
    · by_cases hy : y.val ∈ S
      · exact eqToHom (by simp [hx]) ≫
          D.map (homOfLE (x := (⟨x.val, hx⟩ : S)) (y := ⟨y.val, hy⟩)
            (Subtype.mk_le_mk.2 (leOfHom f))) ≫
          eqToHom (by simp [hy])
      · exact eqToHom (by simp [hx]) ≫ ι x.val hx ≫ eqToHom (by simp [hy])
    · have hy : ¬ y.val ∈ S := fun h ↦ hx (hS_le (leOfHom f) h)
      exact eqToHom (by simp [hx]) ≫ 𝟙 T ≫ eqToHom (by simp [hy])
  map_id x := by
    by_cases hx : x.val ∈ S <;> simp [hx]
  map_comp {x y z} f g := by
    by_cases hx : x.val ∈ S
    · by_cases hy : y.val ∈ S
      · by_cases hz : z.val ∈ S
        · simp only [hx, hy, hz, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Functor.map_comp_assoc]; rfl
        · simp only [hx, hy, hz, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (D.map _), hι x.val y.val hx hy (leOfHom f)]
      · have hz : ¬ z.val ∈ S := fun h ↦ hy (hS_le (leOfHom g) h)
        simp [hx, hy, hz]
    · have hy : ¬ y.val ∈ S := fun h ↦ hx (hS_le (leOfHom f) h)
      have hz : ¬ z.val ∈ S := fun h ↦ hy (hS_le (leOfHom g) h)
      simp [hx, hy, hz]

private lemma extendDiag_obj_pos {C : Type*} [Category C]
    {k : μ.ord.ToType} {S : Set μ.ord.ToType} [DecidablePred (· ∈ S)]
    {hS_le : ∀ {x y : μ.ord.ToType}, x ≤ y → y ∈ S → x ∈ S}
    {D : S ⥤ C} {T : C}
    {ι : ∀ x (hx : x ∈ S), D.obj ⟨x, hx⟩ ⟶ T}
    {hι : ∀ x y (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y),
      D.map (homOfLE (x := (⟨x, hx⟩ : S)) (y := ⟨y, hy⟩)
        (Subtype.mk_le_mk.2 hxy)) ≫ ι y hy = ι x hx}
    {a : μ.ord.ToType} (ha : a ≤ k) (hpa : a ∈ S) :
    (extendDiag k S hS_le D T ι hι).obj ⟨a, Set.mem_Iic.2 ha⟩ = D.obj ⟨a, hpa⟩ :=
  dite_eq_left hpa

private lemma extendDiag_obj_neg {C : Type*} [Category C]
    {k : μ.ord.ToType} {S : Set μ.ord.ToType} [DecidablePred (· ∈ S)]
    {hS_le : ∀ {x y : μ.ord.ToType}, x ≤ y → y ∈ S → x ∈ S}
    {D : S ⥤ C} {T : C}
    {ι : ∀ x (hx : x ∈ S), D.obj ⟨x, hx⟩ ⟶ T}
    {hι : ∀ x y (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y),
      D.map (homOfLE (x := (⟨x, hx⟩ : S)) (y := ⟨y, hy⟩)
        (Subtype.mk_le_mk.2 hxy)) ≫ ι y hy = ι x hx}
    {a : μ.ord.ToType} (ha : a ≤ k) (hpa : a ∉ S) :
    (extendDiag k S hS_le D T ι hι).obj ⟨a, Set.mem_Iic.2 ha⟩ = T :=
  dite_eq_right hpa

/-- A partial chain of length `≤ j` in `baseArrow X κ` together with lifted step morphisms
`phi a : F(diag a) ⟶ G(diag (succ a))` for every `a < j` intertwining `X.hom` and compatible with
every earlier `b < a`. -/
private structure PartialChain (X : Inserter F G) (j : μ.ord.ToType) where
  diag : Set.Iic j ⥤ baseArrow X κ
  phi : ∀ (a : μ.ord.ToType) (ha : a < j) (hsa : Order.succ a ≤ j),
    F.obj (diag.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ⟶
      G.obj (diag.obj ⟨Order.succ a, Set.mem_Iic.2 hsa⟩).left.obj
  phi_over : ∀ (a : μ.ord.ToType) (ha : a < j) (hsa : Order.succ a ≤ j),
    phi a ha hsa ≫ G.map (diag.obj ⟨Order.succ a, Set.mem_Iic.2 hsa⟩).hom =
      F.map (diag.obj ⟨a, Set.mem_Iic.2 ha.le⟩).hom ≫ X.hom
  phi_compat : ∀ (b a : μ.ord.ToType) (hba : b < a) (ha : a < j)
      (hsb : Order.succ b ≤ j) (hsa : Order.succ a ≤ j),
    F.map (diag.map (homIic (hba.trans ha).le ha.le hba.le)).left.hom ≫ phi a ha hsa =
      phi b (hba.trans ha) hsb ≫
        G.map (diag.map (homIic hsb hsa (Order.succ_le_succ hba.le))).left.hom

/-- Extensionality for `PartialChain` when the underlying diagrams and step maps match up to
`eqToHom`. -/
private lemma PartialChain.ext_heq {X : Inserter F G}
    {j : μ.ord.ToType} {c₁ c₂ : PartialChain (κ := κ) X j}
    (hdiag : c₁.diag = c₂.diag)
    (hphi : ∀ (a : μ.ord.ToType) (ha : a < j) (hsa : Order.succ a ≤ j),
      F.map (eqToHom (congrFun (congrArg Functor.obj hdiag)
          ⟨a, Set.mem_Iic.2 ha.le⟩)).left.hom ≫ c₂.phi a ha hsa =
        c₁.phi a ha hsa ≫
          G.map (eqToHom (congrFun (congrArg Functor.obj hdiag)
            ⟨Order.succ a, Set.mem_Iic.2 hsa⟩)).left.hom) :
    c₁ = c₂ := by
  cases c₁ with
  | mk d₁ p₁ po₁ pc₁ =>
    cases c₂ with
    | mk d₂ p₂ po₂ pc₂ =>
      dsimp only at hdiag
      subst hdiag
      have hp : p₁ = p₂ := by
        funext a ha hsa
        have h := hphi a ha hsa
        simpa using h.symm
      subst hp
      rfl

/-- Restriction of a `PartialChain` along `i ≤ j`. -/
private noncomputable def PartialChain.restrict
    {X : Inserter F G} {i j : μ.ord.ToType} (hij : i ≤ j) (c : PartialChain (κ := κ) X j) :
    PartialChain (κ := κ) X i where
  diag := Monotone.functor (f :=
    fun x : Set.Iic i ↦ (⟨x.val, Set.mem_Iic.2 (x.property.trans hij)⟩ :
      Set.Iic j)) (fun _ _ h ↦ h) ⋙ c.diag
  phi a ha hsa := c.phi a (lt_of_lt_of_le ha hij) (hsa.trans hij)
  phi_over a ha hsa := c.phi_over a (lt_of_lt_of_le ha hij) (hsa.trans hij)
  phi_compat b a hba ha hsb hsa :=
    c.phi_compat b a hba (lt_of_lt_of_le ha hij) (hsb.trans hij) (hsa.trans hij)

/-- Transport step morphisms across `PartialChain.restrict`. -/
private lemma phi_restrict_eq {X : Inserter F G}
    {a k : μ.ord.ToType} (hak : a < k) (hsak : Order.succ a ≤ k) (ha_nmax : ¬ IsMax a)
    {c : PartialChain (κ := κ) X k} {cs : PartialChain (κ := κ) X (Order.succ a)}
    (hcs : c.restrict hsak = cs) {A B : baseArrow X κ}
    (h1 : A = cs.diag.obj ⟨a, Set.mem_Iic.2 (Order.le_succ a)⟩)
    (h2 : B = cs.diag.obj ⟨Order.succ a, Set.mem_Iic.2 le_rfl⟩)
    (h3 : A = c.diag.obj ⟨a, Set.mem_Iic.2 hak.le⟩)
    (h4 : B = c.diag.obj ⟨Order.succ a, Set.mem_Iic.2 hsak⟩) :
    F.map (eqToHom h1).left.hom ≫
      cs.phi a (Order.lt_succ_of_not_isMax ha_nmax) le_rfl ≫
      G.map (eqToHom h2.symm).left.hom =
    F.map (eqToHom h3).left.hom ≫ c.phi a hak hsak ≫ G.map (eqToHom h4.symm).left.hom := by
  subst hcs; rfl

/-- Identity restriction on `PartialChain`. -/
private lemma PartialChain.restrict_id {X : Inserter F G} {i : μ.ord.ToType}
    (c : PartialChain (κ := κ) X i) : c.restrict le_rfl = c := by
  have hdiag : (c.restrict le_rfl).diag = c.diag :=
    Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change c.diag.map _ = 𝟙 _ ≫ c.diag.map _ ≫ 𝟙 _
      simp)
  refine PartialChain.ext_heq hdiag (fun a ha hsa ↦ ?_)
  change F.map (eqToHom (rfl : (c.diag.obj ⟨a, Set.mem_Iic.2 ha.le⟩) = _)).left.hom ≫
      c.phi a ha hsa =
    c.phi a ha hsa ≫
      G.map (eqToHom (rfl : (c.diag.obj ⟨Order.succ a, Set.mem_Iic.2 hsa⟩) = _)).left.hom
  simp

/-- Functoriality of restriction on `PartialChain`. -/
private lemma PartialChain.restrict_comp {X : Inserter F G} {i j k : μ.ord.ToType}
    (hij : i ≤ j) (hjk : j ≤ k) (c : PartialChain (κ := κ) X k) :
    (c.restrict hjk).restrict hij = c.restrict (hij.trans hjk) := by
  have hdiag : ((c.restrict hjk).restrict hij).diag = (c.restrict (hij.trans hjk)).diag :=
    Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
      change c.diag.map _ = 𝟙 _ ≫ c.diag.map _ ≫ 𝟙 _
      simp; rfl)
  refine PartialChain.ext_heq hdiag (fun a ha hsa ↦ ?_)
  change F.map (eqToHom (rfl : ((c.restrict (hij.trans hjk)).diag.obj
      ⟨a, Set.mem_Iic.2 ha.le⟩) = _)).left.hom ≫ (c.restrict (hij.trans hjk)).phi a ha hsa =
    (c.restrict (hij.trans hjk)).phi a ha hsa ≫
      G.map (eqToHom (rfl : ((c.restrict (hij.trans hjk)).diag.obj
        ⟨Order.succ a, Set.mem_Iic.2 hsa⟩) = _)).left.hom
  simp

/-- Gluing a compatible family of `PartialChain`s along an order-preserving index `ι → μ.ord.ToType`
into a single functor `ι ⥤ baseArrow X κ`. -/
private noncomputable def gluePartialChains {X : Inserter F G}
    {ι : Type*} [Preorder ι] (idx : ι → μ.ord.ToType) (hmono : Monotone idx)
    (ch : ∀ x : ι, PartialChain (κ := κ) X (idx x))
    (hcompat : ∀ {x y : ι} (hxy : x ≤ y), (ch y).restrict (hmono hxy) = ch x) :
    ι ⥤ baseArrow X κ where
  obj x := (ch x).diag.obj ⟨idx x, Set.mem_Iic.2 le_rfl⟩
  map {x y} f :=
    eqToHom (by rw [← hcompat (leOfHom f)]; rfl) ≫
      (ch y).diag.map (homIic (hmono (leOfHom f)) le_rfl (hmono (leOfHom f)))
  map_id x := by simp
  map_comp {x y z} f g := by
    have hxy : x ≤ y := leOfHom f
    have hyz : y ≤ z := leOfHom g
    have hxz : x ≤ z := hxy.trans hyz
    have hobj_xy : (ch x).diag.obj ⟨idx x, Set.mem_Iic.2 le_rfl⟩ =
        (ch y).diag.obj ⟨idx x, Set.mem_Iic.2 (hmono hxy)⟩ := by rw [← hcompat hxy]; rfl
    have hobj_yz : (ch y).diag.obj ⟨idx y, Set.mem_Iic.2 le_rfl⟩ =
        (ch z).diag.obj ⟨idx y, Set.mem_Iic.2 (hmono hyz)⟩ := by rw [← hcompat hyz]; rfl
    have hobj_xz : (ch x).diag.obj ⟨idx x, Set.mem_Iic.2 le_rfl⟩ =
        (ch z).diag.obj ⟨idx x, Set.mem_Iic.2 (hmono hxz)⟩ := by rw [← hcompat hxz]; rfl
    have hmap : ∀ (cy : PartialChain (κ := κ) X (idx y))
        (hcy : (ch z).restrict (hmono hyz) = cy)
        (h1 : (ch x).diag.obj ⟨idx x, Set.mem_Iic.2 le_rfl⟩ =
          cy.diag.obj ⟨idx x, Set.mem_Iic.2 (hmono hxy)⟩)
        (h2 : cy.diag.obj ⟨idx y, Set.mem_Iic.2 le_rfl⟩ =
          (ch z).diag.obj ⟨idx y, Set.mem_Iic.2 (hmono hyz)⟩),
        eqToHom h1 ≫ cy.diag.map (homIic (hmono hxy) le_rfl (hmono hxy)) =
        eqToHom hobj_xz ≫ (ch z).diag.map (homIic (hmono hxz) (hmono hyz) (hmono hxy)) ≫
          eqToHom h2.symm := by
      rintro _ rfl h1 h2
      change eqToHom hobj_xz ≫
          ((ch z).restrict (hmono hyz)).diag.map (homIic (hmono hxy) le_rfl (hmono hxy)) =
        eqToHom hobj_xz ≫ (ch z).diag.map (homIic (hmono hxz) (hmono hyz) (hmono hxy)) ≫ 𝟙 _
      rw [Category.comp_id]
      rfl
    change eqToHom hobj_xz ≫ _ = (eqToHom hobj_xy ≫ _) ≫ (eqToHom hobj_yz ≫ _)
    rw [hmap (ch y) (hcompat hyz) hobj_xy hobj_yz, Category.assoc, Category.assoc]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp]
    rfl

/-- Object lookup inside `gluePartialChains`. -/
private lemma gluePartialChains_obj {X : Inserter F G}
    {ι : Type*} [Preorder ι] (idx : ι → μ.ord.ToType) (hmono : Monotone idx)
    (ch : ∀ x : ι, PartialChain (κ := κ) X (idx x))
    (hcompat : ∀ {x y : ι} (hxy : x ≤ y), (ch y).restrict (hmono hxy) = ch x)
    {a k : ι} (hak : a ≤ k) :
    (gluePartialChains idx hmono ch hcompat).obj a =
      (ch k).diag.obj ⟨idx a, Set.mem_Iic.2 (hmono hak)⟩ := by
  have hc : (ch k).restrict (hmono hak) = ch a := hcompat hak
  change (ch a).diag.obj ⟨idx a, Set.mem_Iic.2 le_rfl⟩ = _
  rw [← hc]
  rfl

/-- Morphism lookup inside `gluePartialChains`. -/
private lemma gluePartialChains_map {X : Inserter F G}
    {ι : Type*} [Preorder ι] (idx : ι → μ.ord.ToType) (hmono : Monotone idx)
    (ch : ∀ x : ι, PartialChain (κ := κ) X (idx x))
    (hcompat : ∀ {x y : ι} (hxy : x ≤ y), (ch y).restrict (hmono hxy) = ch x)
    {a b k : ι} (hab : a ≤ b) (hbk : b ≤ k) :
    (gluePartialChains idx hmono ch hcompat).map (homOfLE hab) =
      eqToHom (gluePartialChains_obj idx hmono ch hcompat (hab.trans hbk)) ≫
      (ch k).diag.map (homIic (hmono (hab.trans hbk)) (hmono hbk) (hmono hab)) ≫
      eqToHom (gluePartialChains_obj idx hmono ch hcompat hbk).symm := by
  have hcb : (ch k).restrict (hmono hbk) = ch b := hcompat hbk
  have hsub : ∀ (cb : PartialChain (κ := κ) X (idx b))
      (hcb' : (ch k).restrict (hmono hbk) = cb)
      (h1 : (ch a).diag.obj ⟨idx a, Set.mem_Iic.2 le_rfl⟩ =
        cb.diag.obj ⟨idx a, Set.mem_Iic.2 (hmono hab)⟩),
      eqToHom h1 ≫ cb.diag.map (homIic (hmono hab) le_rfl (hmono hab)) =
      eqToHom (gluePartialChains_obj idx hmono ch hcompat (hab.trans hbk)) ≫
      (ch k).diag.map (homIic (hmono (hab.trans hbk)) (hmono hbk) (hmono hab)) ≫
      eqToHom (show cb.diag.obj ⟨idx b, Set.mem_Iic.2 le_rfl⟩ =
        (ch k).diag.obj ⟨idx b, Set.mem_Iic.2 (hmono hbk)⟩ by rw [← hcb']; rfl).symm := by
    rintro _ rfl h1
    change eqToHom (gluePartialChains_obj idx hmono ch hcompat (hab.trans hbk)) ≫
        ((ch k).restrict (hmono hbk)).diag.map (homIic (hmono hab) le_rfl (hmono hab)) =
      eqToHom (gluePartialChains_obj idx hmono ch hcompat (hab.trans hbk)) ≫
        (ch k).diag.map (homIic (hmono (hab.trans hbk)) (hmono hbk) (hmono hab)) ≫ 𝟙 _
    rw [Category.comp_id]
    rfl
  exact hsub (ch b) hcb _

/-- Single wide-span lifting step in `baseArrow X κ`: given `Sj : baseArrow X κ` and a `< κ`-sized
family of pairs `(A i, B i)` over `Sj` with connecting morphisms `ψ i : F(A i) ⟶ G(B i)` over
`X.hom`, lift `F(Sj) ⟶ F(X) ⟶ G(X)` to `φ : F(Sj) ⟶ G(T)` for some `u : Sj ⟶ T` simultaneously
commuting with every `ψ i`. Used for both the base step and every successor step. -/
private lemma exists_inserter_lift_step
    [IsCardinalAccessibleCategory.{w} K κ]
    [Functor.IsCardinalAccessible G κ]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    {X : Inserter F G} (Sj : baseArrow X κ)
    {α : Type*} (hα : HasCardinalLT α κ)
    (A B : α → baseArrow X κ) (m : ∀ i : α, A i ⟶ Sj) (n : ∀ i : α, B i ⟶ Sj)
    (ψ : ∀ i : α, F.obj (A i).left.obj ⟶ G.obj (B i).left.obj)
    (hψ_over : ∀ i : α, ψ i ≫ G.map (B i).hom = F.map (A i).hom ≫ X.hom) :
    ∃ (T : baseArrow X κ) (u : Sj ⟶ T) (φ : F.obj Sj.left.obj ⟶ G.obj T.left.obj),
      φ ≫ G.map T.hom = F.map Sj.hom ≫ X.hom ∧
      ∀ i : α, F.map (m i).left.hom ≫ φ = ψ i ≫ G.map ((n i).left.hom ≫ u.left.hom) := by
  have hJ_filt : IsCardinalFiltered (baseArrow X κ) κ := inferInstance
  have hJ_ord : IsFiltered (baseArrow X κ) := isFiltered_of_isCardinalFiltered (baseArrow X κ) κ
  have hJ_ess : EssentiallySmall.{w} (baseArrow X κ) := inferInstance
  let cX := (Functor.LeftExtension.mk (𝟭 K)
    (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X.obj
  have hcX : IsColimit cX := denseColimitCocone X.obj
  have hG_pres : PreservesColimitsOfShape (baseArrow X κ) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ (baseArrow X κ)
  have hcGX : IsColimit (G.mapCocone cX) := isColimitOfPreserves G hcX
  have hFSj : IsCardinalPresentable (F.obj Sj.left.obj) κ := hF_pres Sj.left.obj Sj.left.property
  have hFSj' : IsCardinalPresentable (F.obj ((isCardinalPresentable K κ).ι.obj Sj.left)) κ := hFSj
  obtain ⟨T₀, φ₀, hφ₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcGX
    (F.map Sj.hom ≫ X.hom)
  have hφ₀' : φ₀ ≫ G.map T₀.hom = F.map Sj.hom ≫ X.hom := by
    simpa [cX, Functor.LeftExtension.coconeAt] using hφ₀
  let T₁ : baseArrow X κ := IsFiltered.max Sj T₀
  let u₁ : Sj ⟶ T₁ := IsFiltered.leftToMax Sj T₀
  let v₁ : T₀ ⟶ T₁ := IsFiltered.rightToMax Sj T₀
  let φ₁ : F.obj Sj.left.obj ⟶ G.obj T₁.left.obj := φ₀ ≫ G.map v₁.left.hom
  have hφ₁ : φ₁ ≫ G.map T₁.hom = F.map Sj.hom ≫ X.hom := by
    dsimp [φ₁]
    have hv : v₁.left.hom ≫ T₁.hom = T₀.hom := CostructuredArrow.w v₁
    rw [Category.assoc, ← G.map_comp, hv]
    exact hφ₀'
  have heq_i : ∀ i : α,
      ∃ (Ti : baseArrow X κ) (ai : T₁ ⟶ Ti),
        (F.map (m i).left.hom ≫ φ₁) ≫ G.map ai.left.hom =
        (ψ i ≫ G.map ((n i).left.hom ≫ u₁.left.hom)) ≫ G.map ai.left.hom := by
    intro i
    have hFAi : IsCardinalPresentable (F.obj (A i).left.obj) κ :=
      hF_pres (A i).left.obj (A i).left.property
    have hcolim_eq :
        (F.map (m i).left.hom ≫ φ₁) ≫ (G.mapCocone cX).ι.app T₁ =
        (ψ i ≫ G.map ((n i).left.hom ≫ u₁.left.hom)) ≫ (G.mapCocone cX).ι.app T₁ := by
      dsimp [cX, Functor.LeftExtension.coconeAt]
      have hwm : (m i).left.hom ≫ Sj.hom = (A i).hom := CostructuredArrow.w (m i)
      have hwn : (n i).left.hom ≫ Sj.hom = (B i).hom := CostructuredArrow.w (n i)
      have hwu : u₁.left.hom ≫ T₁.hom = Sj.hom := CostructuredArrow.w u₁
      rw [Category.id_comp, Category.assoc, hφ₁, ← F.map_comp_assoc, hwm,
        Category.assoc, ← G.map_comp, Category.assoc, hwu, hwn, hψ_over i]
    exact IsCardinalPresentable.exists_eq_of_isColimit' κ hcGX _ _ hcolim_eq
  let Ti (i : α) : baseArrow X κ := (heq_i i).choose
  let ai (i : α) : T₁ ⟶ Ti i := (heq_i i).choose_spec.choose
  have hai (i : α) :
      (F.map (m i).left.hom ≫ φ₁) ≫ G.map (ai i).left.hom =
      (ψ i ≫ G.map ((n i).left.hom ≫ u₁.left.hom)) ≫ G.map (ai i).left.hom :=
    (heq_i i).choose_spec.choose_spec
  obtain ⟨T, w_i, w_all, hw⟩ := IsCardinalFiltered.wideSpan (κ := κ) ai hα
  refine ⟨T, u₁ ≫ w_all, φ₁ ≫ G.map w_all.left.hom, ?_, fun i ↦ ?_⟩
  · have hww : w_all.left.hom ≫ T.hom = T₁.hom := CostructuredArrow.w w_all
    rw [Category.assoc, ← G.map_comp, hww, hφ₁]
  · have hcomp : w_all.left.hom = (ai i).left.hom ≫ (w_i i).left.hom := by
      rw [← hw i]; rfl
    rw [← Category.assoc, hcomp, G.map_comp, ← Category.assoc, hai i]
    rw [CostructuredArrow.comp_left, InducedCategory.comp_hom, hcomp]
    simp only [Category.assoc, G.map_comp]

/-- Compatibility predicate for `PartialChain`s starting at `S₀` and extending `d`. -/
private def baseOK [OrderBot μ.ord.ToType] {X : Inserter F G}
    {α : Type*} (d : α → CostructuredArrow (objPresentable F G κ).ι X)
    (S₀ : baseArrow X κ) (m : ∀ i : α, baseObj (d i) ⟶ S₀)
    (j : μ.ord.ToType) (c : PartialChain (κ := κ) X j) : Prop :=
  ∃ (h0 : c.diag.obj ⟨⊥, Set.mem_Iic.2 bot_le⟩ = S₀),
    ∀ (hbot : ⊥ < j) (hsb : Order.succ ⊥ ≤ j) (i : α),
      F.map (m i).left.hom ≫
        F.map (eqToHom h0.symm).left.hom ≫ c.phi ⊥ hbot hsb =
      (d i).left.obj.hom ≫
        G.map ((m i).left.hom ≫
          (eqToHom h0.symm ≫ c.diag.map (homIic bot_le hsb (Order.le_succ ⊥))).left.hom)

/-- Presheaf of `baseOK`-compatible partial chains along `μ.ord.ToType`. -/
private noncomputable def chainPresheaf [OrderBot μ.ord.ToType] {X : Inserter F G}
    {α : Type*} (d : α → CostructuredArrow (objPresentable F G κ).ι X)
    (S₀ : baseArrow X κ) (m : ∀ i : α, baseObj (d i) ⟶ S₀) :
    (μ.ord.ToType)ᵒᵖ ⥤ Type (max w u₁ v₁ v₂) where
  obj j := { c : PartialChain (κ := κ) X j.unop // baseOK d S₀ m j.unop c }
  map {j i} f := TypeCat.ofHom fun c ↦
    ⟨c.val.restrict (leOfHom f.unop), by
      obtain ⟨h0, hcompat⟩ := c.property
      exact ⟨h0, fun hbot hsb k ↦ hcompat (lt_of_lt_of_le hbot (leOfHom f.unop))
        (hsb.trans (leOfHom f.unop)) k⟩⟩
  map_id _ := by
    ext c
    dsimp
    exact PartialChain.restrict_id c.val
  map_comp _ _ := by
    ext c
    dsimp
    exact (PartialChain.restrict_comp _ _ c.val).symm

/-- Successor step for the transfinite induction in `exists_inserter_lift_from_base`. -/
private lemma partialChain_succ_step
    [IsCardinalAccessibleCategory.{w} K κ] [Functor.IsCardinalAccessible G κ]
    [OrderBot μ.ord.ToType] [NoMaxOrder μ.ord.ToType]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμκ : μ < κ)
    (X : Inserter F G) {α : Type*} (d : α → CostructuredArrow (objPresentable F G κ).ι X)
    (S₀ S₁ : baseArrow X κ) (m : ∀ i : α, baseObj (d i) ⟶ S₀)
    (step₀ : S₀ ⟶ S₁) (φ_base : F.obj S₀.left.obj ⟶ G.obj S₁.left.obj)
    (hφ_base_over : φ_base ≫ G.map S₁.hom = F.map S₀.hom ≫ X.hom)
    (hφ_base_i : ∀ i : α, F.map (m i).left.hom ≫ φ_base =
      (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫ step₀.left.hom))
    (j : μ.ord.ToType) (hj : ¬ IsMax j)
    (c : (chainPresheaf d S₀ m).obj (op j)) :
    ∃ (c' : (chainPresheaf d S₀ m).obj (op (Order.succ j))),
      (chainPresheaf d S₀ m).map (homOfLE (Order.le_succ j)).op c' = c := by
  let c' : PartialChain (κ := κ) X j := c.val
  obtain ⟨h0, hbase⟩ := c.property
  have hstep :
      ∃ (T : baseArrow X κ) (u : c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩ ⟶ T)
        (φ_j : F.obj (c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩).left.obj ⟶ G.obj T.left.obj),
        φ_j ≫ G.map T.hom = F.map (c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩).hom ≫ X.hom ∧
        (∀ (b : μ.ord.ToType) (hb : b < j) (hsb : Order.succ b ≤ j),
          F.map (c'.diag.map (homIic hb.le le_rfl hb.le)).left.hom ≫ φ_j =
          c'.phi b hb hsb ≫ G.map ((c'.diag.map (homIic hsb le_rfl hsb)).left.hom ≫
            u.left.hom)) ∧
        (∀ (hjb : j = ⊥) (i : α),
          F.map (m i).left.hom ≫
            F.map (eqToHom (show S₀ = c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩ by
              subst hjb; exact h0.symm)).left.hom ≫ φ_j =
          (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫
            (eqToHom (show S₀ = c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩ by
              subst hjb; exact h0.symm) ≫ u).left.hom)) := by
    by_cases hjb : j = ⊥
    · subst hjb
      refine ⟨S₁, eqToHom h0 ≫ step₀, F.map (eqToHom h0).left.hom ≫ φ_base, ?_,
        fun _ hb _ ↦ False.elim (not_lt_bot hb), fun _ i ↦ ?_⟩
      · have hwe : (eqToHom h0).left.hom ≫ S₀.hom =
            (c'.diag.obj ⟨⊥, Set.mem_Iic.2 le_rfl⟩).hom := CostructuredArrow.w (eqToHom h0)
        rw [Category.assoc, hφ_base_over, ← F.map_comp_assoc, hwe]
      · rw [← Category.assoc (F.map (eqToHom h0.symm).left.hom),
          map_eqToHom_symm_comp F h0, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        exact hφ_base_i i
    · obtain ⟨T, u, φ_j, h1, h2⟩ := exists_inserter_lift_step hF_pres
        (c'.diag.obj ⟨j, Set.mem_Iic.2 le_rfl⟩) (hasCardinalLT_Iio_ord hμκ)
        (fun b : Set.Iio j ↦ c'.diag.obj ⟨b.val, Set.mem_Iic.2 b.property.le⟩)
        (fun b : Set.Iio j ↦ c'.diag.obj ⟨Order.succ b.val,
          Set.mem_Iic.2 (Order.succ_le_of_lt b.property)⟩)
        (fun b : Set.Iio j ↦ c'.diag.map (homIic b.property.le le_rfl b.property.le))
        (fun b : Set.Iio j ↦ c'.diag.map (homIic (Order.succ_le_of_lt b.property) le_rfl
          (Order.succ_le_of_lt b.property)))
        (fun b : Set.Iio j ↦ c'.phi b.val b.property (Order.succ_le_of_lt b.property))
        (fun b : Set.Iio j ↦ c'.phi_over b.val b.property (Order.succ_le_of_lt b.property))
      exact ⟨T, u, φ_j, h1, fun b hb _ ↦ h2 ⟨b, hb⟩, fun hbad _ ↦ False.elim (hjb hbad)⟩
  obtain ⟨T, u, φ_j, h_over, h_compat, h_bot⟩ := hstep
  let diag' : Set.Iic (Order.succ j) ⥤ baseArrow X κ :=
    extendDiag (Order.succ j) (Set.Iic j) (fun hxy hy ↦ hxy.trans hy) c'.diag T
      (fun x hx ↦ c'.diag.map (homIic hx le_rfl hx) ≫ u)
      (fun x y hx hy hxy ↦ by
        rw [← Category.assoc, ← Functor.map_comp]; rfl)
  have hdiag'_le : ∀ (a : μ.ord.ToType) (ha : a ≤ Order.succ j) (haj : a ≤ j),
      diag'.obj ⟨a, Set.mem_Iic.2 ha⟩ = c'.diag.obj ⟨a, Set.mem_Iic.2 haj⟩ :=
    fun _ ha haj ↦ extendDiag_obj_pos ha haj
  have hdiag'_gt : ∀ (a : μ.ord.ToType) (ha : a ≤ Order.succ j) (haj : ¬ a ≤ j),
      diag'.obj ⟨a, Set.mem_Iic.2 ha⟩ = T :=
    fun _ ha haj ↦ extendDiag_obj_neg ha haj
  let phi' : ∀ (a : μ.ord.ToType) (ha : a < Order.succ j)
      (hsa : Order.succ a ≤ Order.succ j),
      F.obj (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ⟶
        G.obj (diag'.obj ⟨Order.succ a, Set.mem_Iic.2 hsa⟩).left.obj := fun a ha hsa ↦ by
    have haj : a ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 ha
    by_cases hlt : a < j
    · have hsaj : Order.succ a ≤ j := Order.succ_le_of_lt hlt
      exact F.map (eqToHom (hdiag'_le a ha.le hlt.le)).left.hom ≫
        c'.phi a hlt hsaj ≫ G.map (eqToHom (hdiag'_le (Order.succ a) hsa hsaj).symm).left.hom
    · have heq : a = j := le_antisymm haj (not_lt.1 hlt)
      subst heq
      have hns : ¬ Order.succ a ≤ a := not_le.2 (Order.lt_succ_of_not_isMax hj)
      exact F.map (eqToHom (hdiag'_le a ha.le le_rfl)).left.hom ≫ φ_j ≫
        G.map (eqToHom (hdiag'_gt (Order.succ a) hsa hns).symm).left.hom
  have hphi'_lt : ∀ (a : μ.ord.ToType) (ha : a < Order.succ j)
      (hsa : Order.succ a ≤ Order.succ j) (hlt : a < j),
      phi' a ha hsa =
        F.map (eqToHom (hdiag'_le a ha.le hlt.le)).left.hom ≫
          c'.phi a hlt (Order.succ_le_of_lt hlt) ≫
          G.map (eqToHom (hdiag'_le (Order.succ a) hsa
            (Order.succ_le_of_lt hlt)).symm).left.hom := fun a ha hsa hlt ↦ by
    dsimp only [phi']
    exact dite_eq_left hlt
  have hphi'_eq : ∀ (ha : j < Order.succ j) (hsa : Order.succ j ≤ Order.succ j),
      phi' j ha hsa =
        F.map (eqToHom (hdiag'_le j ha.le le_rfl)).left.hom ≫ φ_j ≫
          G.map (eqToHom (hdiag'_gt (Order.succ j) hsa
            (not_le.2 (Order.lt_succ_of_not_isMax hj))).symm).left.hom := fun ha hsa ↦ by
    dsimp only [phi']
    exact dite_eq_right (lt_irrefl j)
  let pc' : PartialChain (κ := κ) X (Order.succ j) :=
    { diag := diag'
      phi := phi'
      phi_over := fun a ha hsa ↦ by
        have haj : a ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 ha
        by_cases hlt : a < j
        · rw [hphi'_lt a ha hsa hlt]
          exact phi_over_transport (hdiag'_le a ha.le hlt.le)
            (hdiag'_le (Order.succ a) hsa (Order.succ_le_of_lt hlt))
            (c'.phi_over a hlt (Order.succ_le_of_lt hlt))
        · have heq : a = j := le_antisymm haj (not_lt.1 hlt)
          subst heq
          rw [hphi'_eq ha hsa]
          exact phi_over_transport (hdiag'_le a ha.le le_rfl)
            (hdiag'_gt (Order.succ a) hsa (not_le.2 (Order.lt_succ_of_not_isMax hj))) h_over
      phi_compat := fun b a hba ha hsb hsa ↦ by
        have haj : a ≤ j := (Order.lt_succ_iff_of_not_isMax hj).1 ha
        have hbj : b < j := lt_of_lt_of_le hba haj
        have hsbj : Order.succ b ≤ j := Order.succ_le_of_lt hbj
        have hdb := hdiag'_le b (hba.trans ha).le hbj.le
        have hdsb := hdiag'_le (Order.succ b) hsb hsbj
        have hpb := hphi'_lt b (hba.trans ha) hsb hbj
        by_cases halt : a < j
        · have hsaj : Order.succ a ≤ j := Order.succ_le_of_lt halt
          have hda := hdiag'_le a ha.le halt.le
          have hdsa := hdiag'_le (Order.succ a) hsa hsaj
          have hm1 : diag'.map (homIic (hba.trans ha).le ha.le hba.le) =
              eqToHom hdb ≫ c'.diag.map (homIic hbj.le halt.le hba.le) ≫ eqToHom hda.symm := by
            simp [diag', extendDiag, hbj.le, halt.le]
          have hm2 : diag'.map (homIic hsb hsa (Order.succ_le_succ hba.le)) = eqToHom hdsb ≫
              c'.diag.map (homIic hsbj hsaj (Order.succ_le_succ hba.le)) ≫ eqToHom hdsa.symm := by
            simp [diag', extendDiag, hsbj, hsaj]
          exact phi_compat_transport hda hdsa hdb hdsb (hphi'_lt a ha hsa halt) hpb hm1 hm2
            (c'.phi_compat b a hba halt hsbj hsaj)
        · have heq : a = j := le_antisymm haj (not_lt.1 halt)
          subst heq
          have hns : ¬ Order.succ a ≤ a := not_le.2 (Order.lt_succ_of_not_isMax hj)
          have hda := hdiag'_le a ha.le le_rfl
          have hdsa := hdiag'_gt (Order.succ a) hsa hns
          have hm1 : diag'.map (homIic (hba.trans ha).le ha.le hba.le) =
              eqToHom hdb ≫ c'.diag.map (homIic hbj.le le_rfl hba.le) ≫ eqToHom hda.symm := by
            simp [diag', extendDiag, hbj.le]
          have hm2 : diag'.map (homIic hsb hsa (Order.succ_le_succ hba.le)) = eqToHom hdsb ≫
              (c'.diag.map (homIic hsbj le_rfl hsbj) ≫ u) ≫ eqToHom hdsa.symm := by
            simp [diag', extendDiag, hsbj, hns]
          have hc' : F.map (c'.diag.map (homIic hbj.le le_rfl hba.le)).left.hom ≫ φ_j =
              c'.phi b hbj hsbj ≫ G.map (c'.diag.map (homIic hsbj le_rfl hsbj) ≫ u).left.hom := by
            rw [h_compat b hbj hsbj, map_comp2_left_hom, G.map_comp]
          exact phi_compat_transport hda hdsa hdb hdsb (hphi'_eq ha hsa) hpb hm1 hm2 hc' }
  have hpc'_base : baseOK d S₀ m (Order.succ j) pc' := by
    have h0' : diag'.obj ⟨⊥, Set.mem_Iic.2 bot_le⟩ = S₀ := (hdiag'_le ⊥ bot_le bot_le).trans h0
    refine ⟨h0', fun hbot hsb i ↦ ?_⟩
    by_cases hjb : j = ⊥
    · subst hjb
      have hns : ¬ Order.succ (⊥ : μ.ord.ToType) ≤ ⊥ := not_le.2 (Order.lt_succ_of_not_isMax hj)
      have hdb := hdiag'_le ⊥ bot_le le_rfl
      have hdsb := hdiag'_gt (Order.succ ⊥) hsb hns
      have hm : diag'.map (homIic bot_le hsb (Order.le_succ ⊥)) =
          eqToHom hdb ≫ u ≫ eqToHom hdsb.symm := by simp [diag', extendDiag]
      exact baseOK_transport (m i) (d i).left.obj.hom h0' h0 hdb hdsb
        (hphi'_eq hbot hsb) hm (h_bot rfl i)
    · have hbot_j : ⊥ < j := bot_lt_iff_ne_bot.2 hjb
      have hsb_j : Order.succ (⊥ : μ.ord.ToType) ≤ j := Order.succ_le_of_lt hbot_j
      have hdb := hdiag'_le ⊥ bot_le bot_le
      have hdsb := hdiag'_le (Order.succ ⊥) hsb hsb_j
      have hm : diag'.map (homIic bot_le hsb (Order.le_succ ⊥)) = eqToHom hdb ≫
          c'.diag.map (homIic bot_le hsb_j (Order.le_succ ⊥)) ≫ eqToHom hdsb.symm := by
        simp [diag', extendDiag, hsb_j]
      exact baseOK_transport (m i) (d i).left.obj.hom h0' h0 hdb hdsb
        (hphi'_lt ⊥ hbot hsb hbot_j) hm (hbase hbot_j hsb_j i)
  refine ⟨⟨pc', hpc'_base⟩, Subtype.ext ?_⟩
  change pc'.restrict (Order.le_succ j) = c'
  have hdiag_eq : (pc'.restrict (Order.le_succ j)).diag = c'.diag := by
    refine Functor.ext (fun x ↦
      hdiag'_le x.val (x.property.trans (Order.le_succ j)) (Set.mem_Iic.1 x.property))
      (fun x y f ↦ ?_)
    have hx : x.val ≤ j := Set.mem_Iic.1 x.property
    have hy : y.val ≤ j := Set.mem_Iic.1 y.property
    change diag'.map (homIic (hx.trans (Order.le_succ j)) (hy.trans (Order.le_succ j))
      (leOfHom f)) = _
    simp [diag', extendDiag]
    rfl
  refine PartialChain.ext_heq hdiag_eq (fun a ha hsa ↦ ?_)
  have hda := hdiag'_le a (ha.le.trans (Order.le_succ j)) ha.le
  have hdsa := hdiag'_le (Order.succ a) (hsa.trans (Order.le_succ j)) hsa
  change F.map (eqToHom hda).left.hom ≫ c'.phi a ha hsa =
    phi' a (lt_of_lt_of_le ha (Order.le_succ j)) (hsa.trans (Order.le_succ j)) ≫
      G.map (eqToHom hdsa).left.hom
  rw [hphi'_lt a (lt_of_lt_of_le ha (Order.le_succ j)) (hsa.trans (Order.le_succ j)) ha,
    Category.assoc, Category.assoc, map_eqToHom_symm_comp G hdsa, Category.comp_id]

/-- Limit step for the transfinite induction in `exists_inserter_lift_from_base`. -/
private lemma partialChain_limit_step
    [IsCardinalAccessibleCategory.{w} K κ]
    [OrderBot μ.ord.ToType] [NoMaxOrder μ.ord.ToType] (hμκ : μ < κ)
    (X : Inserter F G) {α : Type*} (d : α → CostructuredArrow (objPresentable F G κ).ι X)
    (S₀ : baseArrow X κ) (m : ∀ i : α, baseObj (d i) ⟶ S₀)
    (j : μ.ord.ToType) (hj : Order.IsSuccLimit j)
    (s : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙
      chainPresheaf d S₀ m).sections) :
    ∃ y : (chainPresheaf d S₀ m).obj (op j),
      ∀ (i : μ.ord.ToType) (hi : i < j),
        (chainPresheaf d S₀ m).map (homOfLE hi.le).op y = s.val (op ⟨i, hi⟩) := by
  have hJ_filt : IsCardinalFiltered (baseArrow X κ) κ := inferInstance
  let sx (x : Set.Iio j) : PartialChain (κ := κ) X x.val := (s.val (op x)).val
  have hsx {x y : Set.Iio j} (hxy : x.val ≤ y.val) : (sx y).restrict hxy = sx x :=
    congrArg Subtype.val (s.property (homOfLE (x := x) (y := y) (Subtype.mk_le_mk.2 hxy)).op)
  have hIio : HasCardinalLT (Arrow (Set.Iio j)) κ :=
    hasCardinalLT_arrow_of_isThin (hasCardinalLT_Iio_ord hμκ)
  let D_Iio : Set.Iio j ⥤ baseArrow X κ :=
    gluePartialChains (fun x : Set.Iio j ↦ x.val) (fun _ _ h ↦ h) sx (fun h ↦ hsx h)
  let coc : Cocone D_Iio := IsCardinalFiltered.cocone (κ := κ) D_Iio hIio
  let diag' : Set.Iic j ⥤ baseArrow X κ :=
    extendDiag j (Set.Iio j) (fun hxy hy ↦ lt_of_le_of_lt hxy hy) D_Iio coc.pt
      (fun x hx ↦ coc.ι.app ⟨x, hx⟩) (fun x y hx hy hxy ↦ coc.w _)
  have hobj_lt : ∀ (k : μ.ord.ToType) (hk : k < j) (a : μ.ord.ToType) (hak : a ≤ k),
      diag'.obj ⟨a, Set.mem_Iic.2 (hak.trans hk.le)⟩ =
        (sx ⟨k, hk⟩).diag.obj ⟨a, Set.mem_Iic.2 hak⟩ := fun k hk a hak ↦ by
    have haj : a < j := lt_of_le_of_lt hak hk
    exact (extendDiag_obj_pos (hak.trans hk.le) haj).trans
      (gluePartialChains_obj (fun x : Set.Iio j ↦ x.val) (fun _ _ h ↦ h) sx (fun h ↦ hsx h)
        (a := ⟨a, haj⟩) (k := ⟨k, hk⟩) hak)
  have hmap_lt : ∀ (k : μ.ord.ToType) (hk : k < j) (a b : μ.ord.ToType)
      (hab : a ≤ b) (hbk : b ≤ k),
      diag'.map (homIic ((hab.trans hbk).trans hk.le) (hbk.trans hk.le) hab) =
      eqToHom (hobj_lt k hk a (hab.trans hbk)) ≫
      (sx ⟨k, hk⟩).diag.map (homIic (hab.trans hbk) hbk hab) ≫
      eqToHom (hobj_lt k hk b hbk).symm := by
    intro k hk a b hab hbk
    have haj : a < j := lt_of_le_of_lt (hab.trans hbk) hk
    have hbj : b < j := lt_of_le_of_lt hbk hk
    have hstep : diag'.map (homIic ((hab.trans hbk).trans hk.le) (hbk.trans hk.le) hab) =
        eqToHom (extendDiag_obj_pos ((hab.trans hbk).trans hk.le) haj) ≫
        D_Iio.map (homOfLE (x := (⟨a, haj⟩ : Set.Iio j)) (y := ⟨b, hbj⟩)
          (Subtype.mk_le_mk.2 hab)) ≫
        eqToHom (extendDiag_obj_pos (hbk.trans hk.le) hbj).symm := by
      simp [diag', extendDiag, haj, hbj]
    rw [hstep, gluePartialChains_map (fun x : Set.Iio j ↦ x.val) (fun _ _ h ↦ h) sx
      (fun h ↦ hsx h) (a := ⟨a, haj⟩) (b := ⟨b, hbj⟩) (k := ⟨k, hk⟩) hab hbk]
    simp
  have hphi_lt : ∀ (k : μ.ord.ToType) (hk : k < j) (a : μ.ord.ToType)
      (hak : a < k) (hsak : Order.succ a ≤ k),
      let hsaj : Order.succ a < j :=
        (Order.IsSuccLimit.succ_lt_iff hj).2 (lt_of_lt_of_le hak hk.le)
      F.map (eqToHom (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))).left.hom ≫
        (sx ⟨Order.succ a, hsaj⟩).phi a (Order.lt_succ_of_not_isMax (not_isMax a)) le_rfl ≫
        G.map (eqToHom (hobj_lt (Order.succ a) hsaj (Order.succ a) le_rfl).symm).left.hom =
      F.map (eqToHom (hobj_lt k hk a hak.le)).left.hom ≫
        (sx ⟨k, hk⟩).phi a hak hsak ≫
        G.map (eqToHom (hobj_lt k hk (Order.succ a) hsak).symm).left.hom := by
    intro k hk a hak hsak
    have hsaj : Order.succ a < j :=
      (Order.IsSuccLimit.succ_lt_iff hj).2 (lt_of_lt_of_le hak hk.le)
    have hcompat : (sx ⟨k, hk⟩).restrict hsak = sx ⟨Order.succ a, hsaj⟩ :=
      hsx (x := ⟨Order.succ a, hsaj⟩) (y := ⟨k, hk⟩) hsak
    exact phi_restrict_eq hak hsak (not_isMax a) hcompat
      (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))
      (hobj_lt (Order.succ a) hsaj (Order.succ a) le_rfl)
      (hobj_lt k hk a hak.le) (hobj_lt k hk (Order.succ a) hsak)
  let phi' : ∀ (a : μ.ord.ToType) (ha : a < j) (hsa : Order.succ a ≤ j),
      F.obj (diag'.obj ⟨a, Set.mem_Iic.2 ha.le⟩).left.obj ⟶
        G.obj (diag'.obj ⟨Order.succ a, Set.mem_Iic.2 hsa⟩).left.obj := fun a ha _ ↦
    let hsaj : Order.succ a < j := (Order.IsSuccLimit.succ_lt_iff hj).2 ha
    F.map (eqToHom (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))).left.hom ≫
      (sx ⟨Order.succ a, hsaj⟩).phi a (Order.lt_succ_of_not_isMax (not_isMax a)) le_rfl ≫
      G.map (eqToHom (hobj_lt (Order.succ a) hsaj (Order.succ a) le_rfl).symm).left.hom
  let pc' : PartialChain (κ := κ) X j :=
    { diag := diag'
      phi := phi'
      phi_over := fun a ha hsa ↦ by
        have hsaj : Order.succ a < j := (Order.IsSuccLimit.succ_lt_iff hj).2 ha
        exact phi_over_transport (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))
          (hobj_lt (Order.succ a) hsaj (Order.succ a) le_rfl)
          ((sx ⟨Order.succ a, hsaj⟩).phi_over a (Order.lt_succ_of_not_isMax (not_isMax a))
            le_rfl)
      phi_compat := fun b a hba ha hsb hsa ↦ by
        have hsaj : Order.succ a < j := (Order.IsSuccLimit.succ_lt_iff hj).2 ha
        have hbk : b < Order.succ a := lt_of_lt_of_le hba (Order.le_succ a)
        have hsbk : Order.succ b ≤ Order.succ a := Order.succ_le_succ hba.le
        have hpb := hphi_lt (Order.succ a) hsaj b hbk hsbk
        have hpa : phi' a ha hsa =
            F.map (eqToHom (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))).left.hom ≫
              (sx ⟨Order.succ a, hsaj⟩).phi a (Order.lt_succ_of_not_isMax (not_isMax a)) le_rfl ≫
              G.map (eqToHom (hobj_lt (Order.succ a) hsaj (Order.succ a)
                le_rfl).symm).left.hom := rfl
        have hm1 := hmap_lt (Order.succ a) hsaj b a hba.le (Order.le_succ a)
        have hm2 := hmap_lt (Order.succ a) hsaj (Order.succ b) (Order.succ a) hsbk le_rfl
        exact phi_compat_transport
          (hobj_lt (Order.succ a) hsaj a (Order.le_succ a))
          (hobj_lt (Order.succ a) hsaj (Order.succ a) le_rfl)
          (hobj_lt (Order.succ a) hsaj b hbk.le)
          (hobj_lt (Order.succ a) hsaj (Order.succ b) hsbk)
          hpa hpb hm1 hm2
          ((sx ⟨Order.succ a, hsaj⟩).phi_compat b a hba
            (Order.lt_succ_of_not_isMax (not_isMax a)) hsbk le_rfl) }
  have hpc'_base : baseOK d S₀ m j pc' := by
    have hbot_j : ⊥ < j := bot_lt_iff_ne_bot.2 hj.ne_bot
    have hsbot_j : Order.succ (⊥ : μ.ord.ToType) < j :=
      (Order.IsSuccLimit.succ_lt_iff hj).2 hbot_j
    obtain ⟨h0_s, hcompat_s⟩ := (s.val (op ⟨Order.succ ⊥, hsbot_j⟩)).property
    have h0' : diag'.obj ⟨⊥, Set.mem_Iic.2 bot_le⟩ = S₀ :=
      (hobj_lt (Order.succ ⊥) hsbot_j ⊥ (Order.le_succ ⊥)).trans h0_s
    refine ⟨h0', fun hbot hsb i ↦ ?_⟩
    have hm := hmap_lt (Order.succ ⊥) hsbot_j ⊥ (Order.succ ⊥) (Order.le_succ ⊥) le_rfl
    exact baseOK_transport (m i) (d i).left.obj.hom h0' h0_s
      (hobj_lt (Order.succ ⊥) hsbot_j ⊥ (Order.le_succ ⊥))
      (hobj_lt (Order.succ ⊥) hsbot_j (Order.succ ⊥) le_rfl)
      rfl hm (hcompat_s (Order.lt_succ_of_not_isMax (not_isMax ⊥)) le_rfl i)
  refine ⟨⟨pc', hpc'_base⟩, fun i hi ↦ ?_⟩
  apply Subtype.ext
  change pc'.restrict hi.le = sx ⟨i, hi⟩
  have hdiag_eq : (pc'.restrict hi.le).diag = (sx ⟨i, hi⟩).diag :=
    Functor.ext (fun x ↦ hobj_lt i hi x.val x.property)
      (fun x y f ↦ hmap_lt i hi x.val y.val (leOfHom f) y.property)
  refine PartialChain.ext_heq hdiag_eq (fun a ha hsa ↦ ?_)
  change F.map (eqToHom (hobj_lt i hi a ha.le)).left.hom ≫ (sx ⟨i, hi⟩).phi a ha hsa =
    phi' a (lt_of_lt_of_le ha hi.le) (hsa.trans hi.le) ≫
      G.map (eqToHom (hobj_lt i hi (Order.succ a) hsa)).left.hom
  dsimp only [phi']
  rw [hphi_lt i hi a ha hsa, Category.assoc, Category.assoc,
    map_eqToHom_symm_comp G _, Category.comp_id]

/-- Core closing-up lemma for `Inserter F G`: given any `X : Inserter F G`, any `< κ`-family of
objects `d : α → CostructuredArrow (objPresentable F G κ).ι X`, a starting object
`S₀ : baseArrow X κ`, and morphisms `m i : baseObj (d i) ⟶ S₀` in `baseArrow X κ`, there exists
a lift `E : Inserter F G` with `IsCardinalPresentable E.obj κ`, a morphism `f : E ⟶ X`, and a
morphism `g : S₀.left.obj ⟶ E.obj` over `X.obj` such that every `m i ≫ g` intertwines
`(d i).left.obj.hom` and `E.hom`. -/
private lemma exists_inserter_lift_from_base
    [IsCardinalAccessibleCategory.{w} K κ] [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (X : Inserter F G)
    {α : Type*} (hα : HasCardinalLT α κ)
    (d : α → CostructuredArrow (objPresentable F G κ).ι X)
    (S₀ : baseArrow X κ)
    (m : ∀ i : α, baseObj (d i) ⟶ S₀) :
    ∃ (E : Inserter F G), IsCardinalPresentable E.obj κ ∧
      ∃ (f : E ⟶ X) (g : S₀.left.obj ⟶ E.obj),
        g ≫ f.hom = S₀.hom ∧
        ∀ i : α,
          F.map ((m i).left.hom ≫ g) ≫ E.hom =
            (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫ g) := by
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_inf
  let _ : OrderBot μ.ord.ToType := orderBotOrdToType hμ_inf
  obtain ⟨S₁, step₀, φ_base, hφ_base_over, hφ_base_i⟩ :=
    exists_inserter_lift_step hF_pres S₀ hα (fun i ↦ baseObj (d i)) (fun i ↦ baseObj (d i))
      m m (fun i ↦ (d i).left.obj.hom) (fun i ↦ ((d i).hom).comm.symm)
  let M : (μ.ord.ToType)ᵒᵖ ⥤ Type (max w u₁ v₁ v₂) := chainPresheaf d S₀ m
  let d_ind : M.WellOrderInductionData := Functor.WellOrderInductionData.ofExists
    (partialChain_succ_step hF_pres hμκ X d S₀ S₁ m step₀ φ_base hφ_base_over hφ_base_i)
    (partialChain_limit_step hμκ X d S₀ m)
  let val₀ : M.obj (op ⊥) :=
    ⟨{ diag := (Functor.const (Set.Iic (⊥ : μ.ord.ToType))).obj S₀
       phi := fun _ ha _ ↦ False.elim (not_lt_bot ha)
       phi_over := fun _ ha _ ↦ False.elim (not_lt_bot ha)
       phi_compat := fun _ _ _ ha _ _ ↦ False.elim (not_lt_bot ha) },
      ⟨rfl, fun hbot _ _ ↦ False.elim (not_lt_bot hbot)⟩⟩
  let sec : M.sections := d_ind.sectionsMk val₀
  let seci (i : μ.ord.ToType) : PartialChain (κ := κ) X i := (sec.val (op i)).val
  have hsec {i j : μ.ord.ToType} (hij : i ≤ j) : (seci j).restrict hij = seci i :=
    congrArg Subtype.val (sec.property (homOfLE hij).op)
  let D : μ.ord.ToType ⥤ baseArrow X κ :=
    gluePartialChains (fun i : μ.ord.ToType ↦ i) (fun _ _ h ↦ h) seci (fun h ↦ hsec h)
  have hD_obj : ∀ {a k : μ.ord.ToType} (hak : a ≤ k),
      D.obj a = (seci k).diag.obj ⟨a, Set.mem_Iic.2 hak⟩ := fun hak ↦
    gluePartialChains_obj (fun i : μ.ord.ToType ↦ i) (fun _ _ h ↦ h) seci (fun h ↦ hsec h) hak
  have hD_map : ∀ {a b k : μ.ord.ToType} (hab : a ≤ b) (hbk : b ≤ k),
      D.map (homOfLE hab) =
        eqToHom (hD_obj (hab.trans hbk)) ≫
        (seci k).diag.map (homIic (hab.trans hbk) hbk hab) ≫
        eqToHom (hD_obj hbk).symm := fun hab hbk ↦
    gluePartialChains_map (fun i : μ.ord.ToType ↦ i) (fun _ _ h ↦ h) seci (fun h ↦ hsec h) hab hbk
  let D_K : μ.ord.ToType ⥤ K :=
    D ⋙ CostructuredArrow.proj (isCardinalPresentable K κ).ι X.obj ⋙
      (isCardinalPresentable K κ).ι
  let cE : Cocone D_K := colimit.cocone D_K
  have hcE : IsColimit cE := colimit.isColimit D_K
  have hcFE : IsColimit (F.mapCocone cE) := isColimitOfPreserves F hcE
  have hE_pres : IsCardinalPresentable cE.pt κ := by
    have hArrow : HasCardinalLT (Arrow μ.ord.ToType) κ :=
      hasCardinalLT_arrow_of_isThin (hasCardinalLT_ord hμκ)
    have (i : μ.ord.ToType) : IsCardinalPresentable (D_K.obj i) κ := (D.obj i).left.property
    exact isCardinalPresentable_of_isColimit cE hcE κ hArrow
  let φ_step (a : μ.ord.ToType) : F.obj (D_K.obj a) ⟶ G.obj (D_K.obj (Order.succ a)) :=
    F.map (eqToHom (hD_obj (Order.le_succ a))).left.hom ≫
      (seci (Order.succ a)).phi a (Order.lt_succ_of_not_isMax (not_isMax a)) le_rfl ≫
      G.map (eqToHom (hD_obj (a := Order.succ a) (k := Order.succ a) le_rfl).symm).left.hom
  have hφ_step_eq : ∀ {a k : μ.ord.ToType} (hak : a < k) (hsak : Order.succ a ≤ k),
      φ_step a =
        F.map (eqToHom (hD_obj hak.le)).left.hom ≫
          (seci k).phi a hak hsak ≫
          G.map (eqToHom (hD_obj hsak).symm).left.hom := by
    intro a k hak hsak
    exact phi_restrict_eq hak hsak (not_isMax a) (hsec hsak)
      (hD_obj (Order.le_succ a)) (hD_obj (a := Order.succ a) (k := Order.succ a) le_rfl)
      (hD_obj hak.le) (hD_obj hsak)
  have hφ_step_nat : ∀ {b a : μ.ord.ToType} (hba : b ≤ a),
      F.map (D_K.map (homOfLE hba)) ≫ φ_step a =
        φ_step b ≫ G.map (D_K.map (homOfLE (Order.succ_le_succ hba))) := by
    intro b a hba
    rcases hba.lt_or_eq with hlt | rfl
    · have hbk : b < Order.succ a := lt_of_lt_of_le hlt (Order.le_succ a)
      have hsbk : Order.succ b ≤ Order.succ a := Order.succ_le_succ hlt.le
      exact phi_compat_transport
        (hD_obj (Order.le_succ a))
        (hD_obj (a := Order.succ a) (k := Order.succ a) le_rfl)
        (hD_obj hbk.le)
        (hD_obj hsbk)
        rfl
        (hφ_step_eq hbk hsbk)
        (hD_map hlt.le (Order.le_succ a))
        (hD_map hsbk (le_rfl (a := Order.succ a)))
        ((seci (Order.succ a)).phi_compat b a hlt
          (Order.lt_succ_of_not_isMax (not_isMax a)) hsbk le_rfl)
    · simp
  let cPhi : Cocone (D_K ⋙ F) :=
    { pt := G.obj cE.pt
      ι :=
        { app := fun a ↦ φ_step a ≫ G.map (cE.ι.app (Order.succ a))
          naturality := fun b a u ↦ by
            have hba : b ≤ a := leOfHom u
            have hu : u = homOfLE hba := Subsingleton.elim _ _
            subst hu
            dsimp
            rw [Category.comp_id, ← Category.assoc, hφ_step_nat hba, Category.assoc, ← G.map_comp]
            have hw : D_K.map (homOfLE (Order.succ_le_succ hba)) ≫ cE.ι.app (Order.succ a) =
                cE.ι.app (Order.succ b) := cE.w (homOfLE (Order.succ_le_succ hba))
            rw [hw] } }
  let eHom : F.obj cE.pt ⟶ G.obj cE.pt := hcFE.desc cPhi
  let E : Inserter F G := { obj := cE.pt, hom := eHom }
  let cToX : Cocone D_K :=
    { pt := X.obj
      ι :=
        { app := fun a ↦ (D.obj a).hom
          naturality := fun a b u ↦ by
            dsimp [D_K]
            rw [Category.comp_id]
            exact CostructuredArrow.w (D.map u) } }
  let f_hom : cE.pt ⟶ X.obj := hcE.desc cToX
  have hf_comm : F.map f_hom ≫ X.hom = E.hom ≫ G.map f_hom := by
    refine hcFE.hom_ext fun a ↦ ?_
    dsimp [Functor.mapCocone, E, eHom]
    rw [← F.map_comp_assoc, hcE.fac cToX a]
    have hfac : F.map (cE.ι.app a) ≫ hcFE.desc cPhi = cPhi.ι.app a := hcFE.fac cPhi a
    rw [← Category.assoc, hfac]
    dsimp [cPhi, φ_step, cToX]
    rw [Category.assoc, Category.assoc, ← G.map_comp, hcE.fac cToX (Order.succ a)]
    simpa only [Category.assoc] using (phi_over_transport (hD_obj (Order.le_succ a))
      (hD_obj (a := Order.succ a) (k := Order.succ a) le_rfl)
      ((seci (Order.succ a)).phi_over a (Order.lt_succ_of_not_isMax (not_isMax a))
        le_rfl)).symm
  have hbot : D.obj ⊥ = S₀ := by
    have h0 : sec.val (op ⊥) = val₀ := d_ind.sectionsMk_val_op_bot val₀
    change (seci ⊥).diag.obj ⟨⊥, Set.mem_Iic.2 le_rfl⟩ = S₀
    have h0' : seci ⊥ = val₀.val := congrArg Subtype.val h0
    rw [h0']; rfl
  let g_hom : S₀.left.obj ⟶ E.obj := (eqToHom hbot.symm).left.hom ≫ cE.ι.app ⊥
  refine ⟨E, hE_pres, ⟨f_hom, hf_comm⟩, g_hom, ?_, fun i ↦ ?_⟩
  · change ((eqToHom hbot.symm).left.hom ≫ cE.ι.app ⊥) ≫ f_hom = S₀.hom
    rw [Category.assoc, hcE.fac cToX ⊥]
    exact CostructuredArrow.w (eqToHom hbot.symm)
  · obtain ⟨h0_1, hbase_1⟩ := (sec.val (op (Order.succ (⊥ : μ.ord.ToType)))).property
    have h1 : F.map (m i).left.hom ≫ F.map (eqToHom h0_1.symm).left.hom ≫
          (seci (Order.succ ⊥)).phi ⊥ (Order.lt_succ_of_not_isMax (not_isMax ⊥)) le_rfl =
        (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫ (eqToHom h0_1.symm ≫
          (seci (Order.succ ⊥)).diag.map (homIic bot_le le_rfl (Order.le_succ ⊥))).left.hom) :=
      hbase_1 (Order.lt_succ_of_not_isMax (not_isMax ⊥)) le_rfl i
    have hFtr : F.map (eqToHom hbot.symm).left.hom ≫ φ_step ⊥ =
        (F.map (eqToHom h0_1.symm).left.hom ≫
          (seci (Order.succ ⊥)).phi ⊥ (Order.lt_succ_of_not_isMax (not_isMax ⊥)) le_rfl) ≫
        G.map (eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm).left.hom := by
      dsimp only [φ_step]
      rw [← Category.assoc, map_eqToHom_trans F hbot.symm (hD_obj (Order.le_succ ⊥)),
        Category.assoc]
    have hmap_bot : (eqToHom h0_1.symm ≫
        (seci (Order.succ ⊥)).diag.map (homIic bot_le le_rfl (Order.le_succ ⊥))).left.hom ≫
        (eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm).left.hom =
        (eqToHom hbot.symm).left.hom ≫ D_K.map (homOfLE (Order.le_succ ⊥)) := by
      have heq : (eqToHom h0_1.symm ≫
          (seci (Order.succ ⊥)).diag.map (homIic bot_le le_rfl (Order.le_succ ⊥))) ≫
          eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm =
          eqToHom hbot.symm ≫ D.map (homOfLE (Order.le_succ ⊥)) := by
        rw [hD_map (Order.le_succ ⊥) le_rfl, Category.assoc, eqToHom_trans_assoc]
      simpa [D_K, CostructuredArrow.comp_left, InducedCategory.comp_hom] using
        congrArg (fun m ↦ m.left.hom) heq
    have hstepG :
        G.map ((m i).left.hom ≫ (eqToHom h0_1.symm ≫
          (seci (Order.succ ⊥)).diag.map (homIic bot_le le_rfl (Order.le_succ ⊥))).left.hom) ≫
        G.map (eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm).left.hom ≫
        G.map (cE.ι.app (Order.succ ⊥)) = G.map ((m i).left.hom ≫ g_hom) := by
      rw [G.map_comp, Category.assoc, ← G.map_comp_assoc ((eqToHom h0_1.symm ≫ _).left.hom),
        hmap_bot, G.map_comp_assoc, ← G.map_comp (D_K.map _),
        cE.w (homOfLE (Order.le_succ ⊥)), ← G.map_comp]
      dsimp only [g_hom]; rw [← G.map_comp]
    have hfac_bot : F.map (cE.ι.app ⊥) ≫ E.hom = φ_step ⊥ ≫ G.map (cE.ι.app (Order.succ ⊥)) :=
      hcFE.fac cPhi ⊥
    calc F.map ((m i).left.hom ≫ g_hom) ≫ E.hom
        = F.map (m i).left.hom ≫ F.map (eqToHom hbot.symm).left.hom ≫
            (F.map (cE.ι.app ⊥) ≫ E.hom) := by
          dsimp only [g_hom]; rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc]
      _ = F.map (m i).left.hom ≫ (F.map (eqToHom hbot.symm).left.hom ≫ φ_step ⊥) ≫
            G.map (cE.ι.app (Order.succ ⊥)) := by
          rw [hfac_bot]; simp only [Category.assoc]
      _ = (F.map (m i).left.hom ≫ F.map (eqToHom h0_1.symm).left.hom ≫
            (seci (Order.succ ⊥)).phi ⊥ (Order.lt_succ_of_not_isMax (not_isMax ⊥)) le_rfl) ≫
            G.map (eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm).left.hom ≫
            G.map (cE.ι.app (Order.succ ⊥)) := by
          rw [hFtr]; simp only [Category.assoc]
      _ = (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫ (eqToHom h0_1.symm ≫
            (seci (Order.succ ⊥)).diag.map (homIic bot_le le_rfl (Order.le_succ ⊥))).left.hom) ≫
            G.map (eqToHom (hD_obj (a := Order.succ ⊥) (k := Order.succ ⊥) le_rfl).symm).left.hom ≫
            G.map (cE.ι.app (Order.succ ⊥)) := by
          rw [h1]; simp only [Category.assoc]
      _ = (d i).left.obj.hom ≫ G.map ((m i).left.hom ≫ g_hom) := by rw [hstepG]

/-- `Inserter F G` is locally `w`-small whenever `K` is locally `w`-small. -/
theorem locallySmall [LocallySmall.{w} K] : LocallySmall.{w} (Inserter F G) where
  hom_small A B := small_of_injective (f := fun m : A ⟶ B ↦ m.hom) (fun _ _ h ↦ Inserter.hom_ext h)

/-- Essential `w`-smallness of the `κ`-presentable object property on `Inserter F G`. -/
private lemma isCardinalFilteredGenerator_ess_small
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L] :
    ObjectProperty.EssentiallySmall.{w}
      (fun E : Inserter F G ↦ IsCardinalPresentable E.obj κ) := by
  have _ := locallySmall (F := F) (G := G)
  let P : ObjectProperty (Inserter F G) := fun E ↦ IsCardinalPresentable E.obj κ
  have hlocK : LocallySmall.{w} K := inferInstance
  have hP_ess_cat : EssentiallySmall.{w} P.FullSubcategory := by
    let S_K := SmallModel.{w} (isCardinalPresentable K κ).FullSubcategory
    let eK := equivSmallModel.{w} (isCardinalPresentable K κ).FullSubcategory
    let objSet : Type w := Σ (s : S_K), Shrink.{w} (F.obj (eK.inverse.obj s).obj ⟶
      G.obj (eK.inverse.obj s).obj)
    let toObj : objSet → P.FullSubcategory := fun p ↦
      ⟨{ obj := (eK.inverse.obj p.1).obj
         hom := (equivShrink _).symm p.2 }, (eK.inverse.obj p.1).property⟩
    have hsurj : ∀ E : P.FullSubcategory, ∃ p : objSet, Nonempty (toObj p ≅ E) := by
      intro E
      let s : S_K := eK.functor.obj ⟨E.obj.obj, E.property⟩
      let isoK : (eK.inverse.obj s).obj ≅ E.obj.obj :=
        (isCardinalPresentable K κ).ι.mapIso (eK.unitIso.symm.app ⟨E.obj.obj, E.property⟩)
      let φ' : F.obj (eK.inverse.obj s).obj ⟶ G.obj (eK.inverse.obj s).obj :=
        F.map isoK.hom ≫ E.obj.hom ≫ G.map isoK.inv
      refine ⟨⟨s, equivShrink _ φ'⟩, ⟨ObjectProperty.isoMk P (Inserter.mkIso isoK (by
        change F.map isoK.hom ≫ E.obj.hom =
          (equivShrink _).symm (equivShrink _ φ') ≫ G.map isoK.hom
        rw [Equiv.symm_apply_apply]
        dsimp [φ']
        rw [Category.assoc, Category.assoc, ← G.map_comp, isoK.inv_hom_id, G.map_id,
          Category.comp_id]))⟩⟩
    let _ : Category.{v₁} (InducedCategory P.FullSubcategory toObj) := inferInstance
    let incl : InducedCategory P.FullSubcategory toObj ⥤ P.FullSubcategory := inducedFunctor toObj
    have : incl.Full := { map_surjective := fun f ↦ ⟨InducedCategory.homMk f, rfl⟩ }
    have : incl.Faithful := { map_injective := fun h ↦ InducedCategory.hom_ext h }
    have : incl.EssSurj := ⟨fun E ↦ ⟨(hsurj E).choose, (hsurj E).choose_spec⟩⟩
    have : incl.IsEquivalence := {}
    have : Small.{w} (InducedCategory P.FullSubcategory toObj) := small_self objSet
    have : LocallySmall.{w} (InducedCategory P.FullSubcategory toObj) :=
      ⟨fun X Y ↦ small_of_injective (f := fun m : X ⟶ Y ↦ m.hom.hom.hom)
        (fun _ _ h ↦ InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Inserter.hom_ext h)))⟩
    have : EssentiallySmall.{w} (InducedCategory P.FullSubcategory toObj) :=
      essentiallySmall_of_small_of_locallySmall (InducedCategory P.FullSubcategory toObj)
    exact (essentiallySmall_congr incl.asEquivalence).1 this
  exact (ObjectProperty.exists_equivalence_iff.{w, w} P).1
    ⟨SmallModel.{w} P.FullSubcategory, inferInstance, ⟨equivSmallModel.{w} P.FullSubcategory⟩⟩

/-- The property of objects in `Inserter F G` whose underlying object in `K` is `κ`-presentable
is essentially `w`-small and forms a `κ`-filtered generator of `Inserter F G`. -/
private lemma isCardinalFilteredGenerator_inserter
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    let P : ObjectProperty (Inserter F G) := fun E ↦ IsCardinalPresentable E.obj κ
    ObjectProperty.EssentiallySmall.{w} P ∧ P.IsCardinalFilteredGenerator κ := by
  have _ := locallySmall (F := F) (G := G)
  let P : ObjectProperty (Inserter F G) := fun E ↦ IsCardinalPresentable E.obj κ
  have hP_ess : ObjectProperty.EssentiallySmall.{w} P := isCardinalFilteredGenerator_ess_small
  have hP_gen : P.IsCardinalFilteredGenerator κ := by
    refine ObjectProperty.IsCardinalFilteredGenerator.mk'.{max u₁ v₁ v₂, v₁} ?_ ?_
    · intro E hE
      have : IsCardinalPresentable E.obj κ := hE
      have : IsCardinalPresentable (F.obj E.obj) κ := hF_pres E.obj hE
      exact isCardinalPresentable_of_obj κ E
    · intro X
      let J_E := CostructuredArrow P.ι X
      let π : J_E ⥤ baseArrow X κ :=
        { obj := fun d ↦ baseObj d
          map := fun f ↦ CostructuredArrow.homMk (ObjectProperty.homMk f.left.hom.hom)
            (congrArg Inserter.Hom.hom (CostructuredArrow.w f)) }
      -- `J_E` is `κ`-filtered.
      have hJE_filt : IsCardinalFiltered J_E κ :=
        { nonempty_cocone := fun {A _} diag hA ↦ by
            let cocC : Cocone (diag ⋙ π) := IsCardinalFiltered.cocone (κ := κ) (diag ⋙ π) hA
            have hA_obj : HasCardinalLT A κ := by
              have hinj : Function.Injective (fun a : A ↦ Arrow.mk (𝟙 a)) := fun a b h ↦ by
                simpa using congrArg Arrow.left h
              exact hA.of_injective _ hinj
            obtain ⟨E, hE_pres, f, g, hgf, hcompat⟩ :=
              exists_inserter_lift_from_base hF_pres hμ_inf hμκ X hA_obj
                diag.obj cocC.pt cocC.ι.app
            let dE : J_E := CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f
            let cocE : Cocone diag :=
              { pt := dE
                ι :=
                  { app := fun a ↦
                      CostructuredArrow.homMk
                        (ObjectProperty.homMk ⟨(cocC.ι.app a).left.hom ≫ g, hcompat a⟩)
                        (Inserter.hom_ext (by
                          dsimp [dE]; rw [Category.assoc, hgf]
                          exact CostructuredArrow.w (cocC.ι.app a)))
                    naturality := fun a b u ↦ by
                      ext
                      change (diag.map u).left.hom.hom ≫ ((cocC.ι.app b).left.hom ≫ g) =
                        ((cocC.ι.app a).left.hom ≫ g) ≫ 𝟙 E.obj
                      rw [Category.comp_id, ← Category.assoc]
                      have hw := congrArg (fun m ↦ m.left.hom) (cocC.w u)
                      change (diag.map u).left.hom.hom ≫ (cocC.ι.app b).left.hom =
                        (cocC.ι.app a).left.hom at hw
                      rw [hw] } }
            exact ⟨cocE⟩ }
      have hJE_ord : IsFiltered J_E := isFiltered_of_isCardinalFiltered J_E κ
      have hJC_ord : IsFiltered (baseArrow X κ) := isFiltered_of_isCardinalFiltered _ κ
      have hπ_final : π.Final := by
        rw [Functor.final_iff_of_isFiltered]
        refine ⟨fun S₀ ↦ ?_, fun {S₀ d} g₁ g₂ ↦ ?_⟩
        · have hEmpty : HasCardinalLT PEmpty.{w + 1} κ := by
            rw [hasCardinalLT_iff_cardinal_mk_lt]; simpa using hκ.out.pos
          obtain ⟨E, hE_pres, f, g, hgf, _⟩ := exists_inserter_lift_from_base hF_pres hμ_inf hμκ X
            hEmpty PEmpty.elim S₀ (fun i ↦ PEmpty.elim i)
          exact ⟨CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f,
            ⟨CostructuredArrow.homMk (ObjectProperty.homMk g) hgf⟩⟩
        · let S_coeq : baseArrow X κ := IsFiltered.coeq g₁ g₂
          let h_coeq : π.obj d ⟶ S_coeq := IsFiltered.coeqHom g₁ g₂
          have hUnit : HasCardinalLT PUnit.{w + 1} κ := by
            rw [hasCardinalLT_iff_cardinal_mk_lt]
            simpa using Cardinal.one_lt_aleph0.trans_le hκ.out.aleph0_le
          obtain ⟨E, hE_pres, f, g, hgf, hcompat⟩ := exists_inserter_lift_from_base hF_pres hμ_inf
            hμκ X hUnit (fun _ ↦ d) S_coeq (fun _ ↦ h_coeq)
          let dE : J_E := CostructuredArrow.mk (Y := (⟨E, hE_pres⟩ : P.FullSubcategory)) f
          let u : d ⟶ dE := CostructuredArrow.homMk
            (ObjectProperty.homMk ⟨h_coeq.left.hom ≫ g, hcompat PUnit.unit⟩)
            (Inserter.hom_ext (by
              dsimp [dE]; rw [Category.assoc, hgf]; exact CostructuredArrow.w h_coeq))
          refine ⟨dE, u, ?_⟩
          ext
          change g₁.left.hom ≫ (h_coeq.left.hom ≫ g) = g₂.left.hom ≫ (h_coeq.left.hom ≫ g)
          rw [← Category.assoc, ← Category.assoc]
          have hcond := congrArg (fun m ↦ m.left.hom) (IsFiltered.coeq_condition g₁ g₂)
          change g₁.left.hom ≫ h_coeq.left.hom = g₂.left.hom ≫ h_coeq.left.hom at hcond
          rw [hcond]
      have hJE_ess : EssentiallySmall.{w} J_E := inferInstance
      let cX_C := (Functor.LeftExtension.mk (𝟭 K)
        (isCardinalPresentable K κ).ι.rightUnitor.inv).coconeAt X.obj
      have hcX_C : IsColimit cX_C := denseColimitCocone X.obj
      have hcX_wh : IsColimit (cX_C.whisker π) :=
        (Functor.Final.isColimitWhiskerEquiv π cX_C).symm hcX_C
      let cX_E := (Functor.LeftExtension.mk (𝟭 (Inserter F G))
        P.ι.rightUnitor.inv).coconeAt X
      have hcX_E : IsColimit cX_E := by
        have hF_J : PreservesColimitsOfShape J_E F :=
          F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ J_E
        let _ := createsColimitsOfShapeProj (F := F) (G := G) (J := J_E)
        let hnat : (CostructuredArrow.proj P.ι X ⋙ P.ι) ⋙ proj F G ≅
            π ⋙ (CostructuredArrow.proj (isCardinalPresentable K κ).ι X.obj ⋙
              (isCardinalPresentable K κ).ι ⋙ 𝟭 K) :=
          NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by dsimp [π]; simp)
        have hpre : IsColimit ((Cocone.precompose hnat.hom).obj (cX_C.whisker π)) :=
          (IsColimit.precomposeHomEquiv hnat _).symm hcX_wh
        have hcX_E_proj : IsColimit ((proj F G).mapCocone cX_E) := by
          refine IsColimit.ofIsoColimit hpre (Cocone.ext (Iso.refl _) fun d ↦ ?_)
          dsimp [hnat, π, cX_C, cX_E, Functor.LeftExtension.coconeAt]; simp
        exact isColimitOfReflects (proj F G) hcX_E_proj
      exact ⟨J_E, inferInstance, hJE_ess, hJE_filt,
        ⟨⟨⟨CostructuredArrow.proj P.ι X ⋙ P.ι ⋙ 𝟭 (Inserter F G), cX_E.ι, hcX_E⟩,
          fun d ↦ d.left.property⟩⟩⟩
  exact ⟨hP_ess, hP_gen⟩

end Accessibility

section

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]

/-- Positselski's Asymmetric Inserter Accessibility Theorem: if `κ` is a regular cardinal,
`μ < κ` is an infinite cardinal, `K` is a `κ`-accessible category admitting colimits of
`μ.ord.ToType`-indexed chains, `L` is locally `w`-small, `F` and `G` are `κ`-accessible, and
`F` preserves `μ.ord.ToType`-chain colimits and sends `κ`-presentable objects to `κ`-presentable
objects, then `Inserter F G` is `κ`-accessible (with **no** accessibility or chain-colimit
hypothesis required on `L`, and **no** `μ`-chain or `κ`-presentable preservation required for
`G`). -/
theorem isCardinalAccessibleCategory
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (Inserter F G) κ := by
  have _ := locallySmall (F := F) (G := G)
  have _ := Inserter.hasCardinalFilteredColimits (F := F) (G := G) κ
  obtain ⟨hP_ess, hP_gen⟩ :=
    isCardinalFilteredGenerator_inserter (F := F) (G := G) hF_pres hμ_inf hμκ
  exact { exists_generator := ⟨_, hP_ess, hP_gen⟩ }

/-- Characterization of `κ`-presentable objects in `Inserter F G`: under the hypotheses of the
asymmetric Inserter Accessibility Theorem, an object `E : Inserter F G` is `κ`-presentable in
`Inserter F G` if and only if its underlying object `E.obj` is `κ`-presentable in `K`. -/
theorem isCardinalPresentable_iff
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (E : Inserter F G) :
    IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj κ := by
  constructor
  · intro hE
    obtain ⟨_, hP_gen⟩ :=
      isCardinalFilteredGenerator_inserter (F := F) (G := G) hF_pres hμ_inf hμκ
    let P : ObjectProperty (Inserter F G) := fun Z ↦ IsCardinalPresentable Z.obj κ
    have hP_retract : P.IsStableUnderRetracts :=
      { of_retract := fun {Y Z} r hZ ↦
          have : IsCardinalPresentable ((proj F G).obj Z) κ := hZ
          (r.map (proj F G)).isCardinalPresentable κ }
    have hmem : (isCardinalPresentable (Inserter F G) κ) E := hE
    rw [hP_gen.isPresentable_eq_retractClosure, ObjectProperty.retractClosure_eq_self] at hmem
    exact hmem
  · intro hE
    have : IsCardinalPresentable (F.obj E.obj) κ := hF_pres E.obj hE
    exact isCardinalPresentable_of_obj κ E

end

end Inserter

namespace LaxEqualizer

section Accessibility

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]

/-- Positselski's Asymmetric Inserter Accessibility Theorem transferred to `LaxEqualizer F G`
via `LaxEqualizer.equivInserter`. -/
theorem isCardinalAccessibleCategory
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ) :
    IsCardinalAccessibleCategory.{w} (LaxEqualizer F G) κ := by
  have : IsCardinalAccessibleCategory.{w} (Inserter F G) κ :=
    Inserter.isCardinalAccessibleCategory (F := F) (G := G) hF_pres hμ_inf hμκ
  exact (equivInserter F G).symm.isCardinalAccessibleCategory κ

/-- Characterization of `κ`-presentable objects in `LaxEqualizer F G`. -/
theorem isCardinalPresentable_iff
    (F G : K ⥤ L) {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} K κ] [LocallySmall.{w} L]
    [HasColimitsOfShape μ.ord.ToType K]
    [Functor.IsCardinalAccessible F κ] [Functor.IsCardinalAccessible G κ]
    [PreservesColimitsOfShape μ.ord.ToType F]
    (hF_pres : ∀ (S : K), IsCardinalPresentable S κ → IsCardinalPresentable (F.obj S) κ)
    (hμ_inf : Cardinal.aleph0 ≤ μ) (hμκ : μ < κ)
    (E : LaxEqualizer F G) :
    IsCardinalPresentable E κ ↔ IsCardinalPresentable E.obj κ := by
  have _ := Inserter.hasCardinalFilteredColimits (F := F) (G := G) κ
  have h1 : IsCardinalPresentable E κ ↔
      IsCardinalPresentable ((equivInserter F G).functor.obj E) κ :=
    (isCardinalPresentable_iff_of_isEquivalence E κ (equivInserter F G).functor).symm
  exact h1.trans (Inserter.isCardinalPresentable_iff (F := F) (G := G) hF_pres hμ_inf hμκ _)

end Accessibility

end LaxEqualizer

section Witnesses

namespace Inserter

/-- Concrete positive witness: for `F = 𝟭 (Type 0)` and `G = 𝟭 (Type 0)` (dynamical systems
`(X, f : X → X)`), `Inserter (𝟭 (Type 0)) (𝟭 (Type 0))` is `ℵ₁`-accessible and
`(ℕ, Nat.succ)` is `ℵ₁`-presentable. -/
theorem nat_succ_isCardinalAccessible_and_presentable_witness :
    let F : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
    let _ : Fact (Order.succ Cardinal.aleph0.{0}).IsRegular :=
      ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
    IsCardinalAccessibleCategory.{0} (Inserter F F) (Order.succ Cardinal.aleph0.{0}) ∧
      IsCardinalPresentable
        (Inserter.mk (F := F) (G := F) (obj := (ℕ : Type 0)) (TypeCat.ofHom Nat.succ))
        (Order.succ Cardinal.aleph0.{0}) := by
  let F : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
  let κ : Cardinal.{0} := Order.succ Cardinal.aleph0.{0}
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_refl Cardinal.aleph0.{0})⟩
  have hμκ : Cardinal.aleph0.{0} < κ := Order.lt_succ _
  have hacc : IsCardinalAccessibleCategory.{0} (Inserter F F) κ :=
    isCardinalAccessibleCategory (F := F) (G := F) (μ := Cardinal.aleph0.{0})
      (fun _ h ↦ h) le_rfl hμκ
  have hnat : IsCardinalPresentable (ℕ : Type 0) κ := by
    rw [Types.isCardinalPresentable_iff, hasCardinalLT_iff_cardinal_mk_lt]
    simpa using hμκ
  refine ⟨hacc, (isCardinalPresentable_iff (F := F) (G := F) (μ := Cardinal.aleph0.{0})
    (fun _ h ↦ h) le_rfl hμκ
    (Inserter.mk (F := F) (G := F) (obj := (ℕ : Type 0)) (TypeCat.ofHom Nat.succ))).2 hnat⟩

/-- Sharpness witness: when `F` does not preserve binary coproducts (`F(X) = X × X`,
`G(X) = X` on `Type 0`, i.e. magmas `(X, X × X → X)`), the forgetful functor `Inserter.proj F G`
does **not** preserve binary coproducts — two magmas on `PUnit` have distinct multiplications on
`PUnit ⊕ PUnit` extending them (e.g. left projection vs right projection), so the underlying
coproduct `PUnit ⊕ PUnit` admits no unique magma structure making the inclusions homomorphisms.
-/
theorem not_unique_coproduct_lift_when_F_fails :
    ∃ (F G : Type 0 ⥤ Type 0) (A : Inserter F G)
      (μ₁ μ₂ : F.obj (A.obj ⊕ A.obj) ⟶ G.obj (A.obj ⊕ A.obj)),
      μ₁ ≠ μ₂ ∧
      F.map (TypeCat.ofHom Sum.inl) ≫ μ₁ = A.hom ≫ G.map (TypeCat.ofHom Sum.inl) ∧
      F.map (TypeCat.ofHom Sum.inr) ≫ μ₁ = A.hom ≫ G.map (TypeCat.ofHom Sum.inr) ∧
      F.map (TypeCat.ofHom Sum.inl) ≫ μ₂ = A.hom ≫ G.map (TypeCat.ofHom Sum.inl) ∧
      F.map (TypeCat.ofHom Sum.inr) ≫ μ₂ = A.hom ≫ G.map (TypeCat.ofHom Sum.inr) := by
  let F : Type 0 ⥤ Type 0 :=
    { obj := fun X ↦ X × X
      map := fun f ↦ TypeCat.ofHom fun p ↦ (f p.1, f p.2) }
  let G : Type 0 ⥤ Type 0 := 𝟭 (Type 0)
  let A : Inserter F G := { obj := PUnit.{1}, hom := TypeCat.ofHom fun _ ↦ PUnit.unit }
  let μ₁ : F.obj (A.obj ⊕ A.obj) ⟶ G.obj (A.obj ⊕ A.obj) := TypeCat.ofHom fun p ↦ p.1
  let μ₂ : F.obj (A.obj ⊕ A.obj) ⟶ G.obj (A.obj ⊕ A.obj) := TypeCat.ofHom fun p ↦ p.2
  refine ⟨F, G, A, μ₁, μ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun f ↦ f (Sum.inl PUnit.unit, Sum.inr PUnit.unit)) h
    exact Sum.inl_ne_inr h1
  · ext ⟨⟨⟩, ⟨⟩⟩; rfl
  · ext ⟨⟨⟩, ⟨⟩⟩; rfl
  · ext ⟨⟨⟩, ⟨⟩⟩; rfl
  · ext ⟨⟨⟩, ⟨⟩⟩; rfl

end Inserter

end Witnesses

end CategoryTheory
