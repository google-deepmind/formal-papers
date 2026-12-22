module

public import PaperLib.Order.Domain.Algebraic
public import PaperLib.Order.Domain.ChainContinuous
public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Domain Bases, Interpolation, L-Domains, and Domain Categories

This module develops the theory of domain-theoretic bases (`Order.IsDomainBasis`), the
Abramsky--Jung finite-set basis interpolation law (`Order.IsDomainBasis.exists_between_finset`),
pointed and unpointed L-domains (`Order.IsLDomain`, `Order.IsUnpointedLDomain`), and the
categories of continuous domains, algebraic domains, pointed domains, and pointed algebraic
domains (`Order.DomainCat`, `Order.AlgebraicDomainCat`, `Order.PointedDomainCat`,
`Order.PointedAlgebraicDomainCat`) as full subcategories of `Order.DcpoCat`.

## Main declarations

- `Order.WayBelow.trans`, `Order.WayBelow.of_le_of_isCompactElement`: transitivity of
  `Order.WayBelow` and compact-element comparison in preorders.
- `Order.isDomainBasis_iff_exists_directed_subset`, `Order.IsDomainBasis.isContinuousPreorder`,
  `Order.IsContinuousPreorder.isDomainBasis_univ`,
  `Order.IsAlgebraicPreorder.isDomainBasis_compact`, `Order.IsDomainBasis.subset_compact`,
  `Order.IsDomainBasis.exists_between_finset`: basis characterizations, universal and compact
  bases, inclusion of compact elements in every basis, and finite-set basis interpolation.
- `Order.IsUnpointedLDomain`, `Order.IsLDomain`: L-domains in the unpointed (Gierz et al.) and
  pointed (Jung) conventions, with `@[simp, grind =]` characterizations and separating
  `[Nontrivial]` witnesses (`Bool`, `Set ℕ`, and the incomparable pair in `Bool × Bool`).
- `Order.continuousDcpoProperty`, `Order.DomainCat`, `Order.algebraicDomainProperty`,
  `Order.AlgebraicDomainCat`, `Order.pointedDomainProperty`, `Order.PointedDomainCat`,
  `Order.algebraicPointedDomainProperty`, `Order.PointedAlgebraicDomainCat`: universe-polymorphic
  categories of domains and Scott-continuous functions.

## References

* Dieter Spreen, *Domains, Information Frames, Rough Sets: An Equivalence of Categories*,
  arXiv:2502.20991 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

open CategoryTheory Set

namespace Order

/-! ### Way-Below Properties and Domain Bases -/

section WayBelowProps

variable {P : Type*} [Preorder P]

/-- `Order.WayBelow` is transitive on any preorder `P`. -/
theorem WayBelow.trans {x y z : P} (hxy : WayBelow x y) (hyz : WayBelow y z) :
    WayBelow x z :=
  hyz.mono hxy.le_of_preorder le_rfl

/-- If `x ≤ y` and `y` is compact (`IsCompactElement y`), then `WayBelow x y`. -/
theorem WayBelow.of_le_of_isCompactElement {x y : P} (hxy : x ≤ y) (hy : IsCompactElement y) :
    WayBelow x y :=
  Order.WayBelow.mono hxy hy le_rfl

end WayBelowProps

section DomainBasisAPI

/-- A subset `B` of a preorder `P` satisfies `Order.IsDomainBasis B` if and only if for every
`x : P`, the set `{u ∈ B | WayBelow u x}` contains a nonempty upward-directed subset with least
upper bound `x`. -/
theorem isDomainBasis_iff_exists_directed_subset {P : Type*} [Preorder P] {B : Set P} :
    IsDomainBasis B ↔
      ∀ x : P, ∃ S : Set P,
        S ⊆ B ∩ {u : P | WayBelow u x} ∧ S.Nonempty ∧ DirectedOn (· ≤ ·) S ∧ IsLUB S x := by
  rw [isDomainBasis_iff]
  refine ⟨fun h x ↦ ⟨B ∩ {u : P | WayBelow u x}, Subset.rfl, h x⟩, fun h x ↦ ?_⟩
  obtain ⟨S, hSB, hSne, hSdir, hSlub⟩ := h x
  have hne : (B ∩ {u : P | WayBelow u x}).Nonempty := hSne.mono hSB
  have hdir : DirectedOn (· ≤ ·) (B ∩ {u : P | WayBelow u x}) := by
    rintro u₁ hu₁ u₂ hu₂
    obtain ⟨s₁, hs₁, hu₁s₁⟩ := (wayBelow_iff.mp hu₁.2) x hSne hSdir hSlub le_rfl
    obtain ⟨s₂, hs₂, hu₂s₂⟩ := (wayBelow_iff.mp hu₂.2) x hSne hSdir hSlub le_rfl
    obtain ⟨s, hsS, hs₁s, hs₂s⟩ := hSdir s₁ hs₁ s₂ hs₂
    exact ⟨s, hSB hsS, hu₁s₁.trans hs₁s, hu₂s₂.trans hs₂s⟩
  have hlub : IsLUB (B ∩ {u : P | WayBelow u x}) x :=
    ⟨fun _ hu ↦ hu.2.le_of_preorder, fun b hb ↦ hSlub.2 fun s hs ↦ hb (hSB hs)⟩
  exact ⟨hne, hdir, hlub⟩

/-- Every preorder possessing a domain basis `B` is continuous (`Order.IsContinuousPreorder`). -/
theorem IsDomainBasis.isContinuousPreorder {P : Type*} [Preorder P] {B : Set P}
    (hB : IsDomainBasis B) : IsContinuousPreorder P := by
  refine ⟨fun a ↦ ?_, fun a x₁ hx₁ x₂ hx₂ ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (hB a).1
    exact ⟨b, hb.2⟩
  · obtain ⟨_, hdir, hlub⟩ := hB a
    have hne := (hB a).1
    obtain ⟨b₁, hb₁, hx₁b₁⟩ := (wayBelow_iff.mp hx₁) a hne hdir hlub le_rfl
    obtain ⟨b₂, hb₂, hx₂b₂⟩ := (wayBelow_iff.mp hx₂) a hne hdir hlub le_rfl
    obtain ⟨b, hb, hb₁b, hb₂b⟩ := hdir b₁ hb₁ b₂ hb₂
    exact ⟨b, hb.2, hx₁b₁.trans hb₁b, hx₂b₂.trans hb₂b⟩
  · exact ⟨fun _ hx ↦ hx.le_of_preorder,
      fun b hb ↦ (hB a).2.2.2 fun u hu ↦ hb hu.2⟩

/-- In any continuous preorder `P`, `Set.univ` is a domain basis. -/
theorem IsContinuousPreorder.isDomainBasis_univ {P : Type*} [Preorder P]
    [IsContinuousPreorder P] : IsDomainBasis (Set.univ : Set P) := by
  intro y
  simpa only [univ_inter] using
    ⟨IsContinuousPreorder.nonempty_wayBelow y,
     IsContinuousPreorder.directedOn_wayBelow y,
     IsContinuousPreorder.isLUB_wayBelow y⟩

/-- In any algebraic preorder `P`, the set of compact elements forms a domain basis. -/
theorem IsAlgebraicPreorder.isDomainBasis_compact {P : Type*} [Preorder P]
    [IsAlgebraicPreorder P] : IsDomainBasis {k : P | IsCompactElement k} := by
  intro y
  exact ⟨IsAlgebraicPreorder.nonempty_compact_wayBelow y,
    IsAlgebraicPreorder.directedOn_compact_wayBelow y,
    IsAlgebraicPreorder.isLUB_compact_wayBelow y⟩

/-- In a poset `P`, every compact element belongs to every domain basis `B`. -/
theorem IsDomainBasis.subset_compact {P : Type*} [PartialOrder P] {B : Set P}
    (hB : IsDomainBasis B) {k : P} (hk : IsCompactElement k) : k ∈ B := by
  obtain ⟨hne, hdir, hlub⟩ := hB k
  obtain ⟨u, ⟨huB, huk⟩, hku⟩ := (wayBelow_iff.mp hk) k hne hdir hlub le_rfl
  exact le_antisymm huk.le_of_preorder hku ▸ huB

/-- **Finite-Set Basis Interpolation Law** (Abramsky--Jung Lemma 2.2.5): in a continuous poset or
preorder `P` with domain basis `B`, if `M : Finset P` satisfies `∀ m ∈ M, WayBelow m x`, then
there exists a basis element `v ∈ B` with `∀ m ∈ M, WayBelow m v` and `WayBelow v x`. -/
theorem IsDomainBasis.exists_between_finset {P : Type*} [Preorder P] {B : Set P}
    (hB : IsDomainBasis B) {M : Finset P} {x : P} (hMx : ∀ m ∈ M, WayBelow m x) :
    ∃ v ∈ B, (∀ m ∈ M, WayBelow m v) ∧ WayBelow v x := by
  let : IsContinuousPreorder P := hB.isContinuousPreorder
  obtain ⟨hne, hdir, hlub⟩ := hB x
  have hbound : ∃ v ∈ B ∩ {u : P | WayBelow u x}, ∀ m ∈ M, WayBelow m v := by
    classical
    induction M using Finset.induction_on with
    | empty =>
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, fun _ hm ↦ False.elim (Finset.notMem_empty _ hm)⟩
    | @insert a M' ha ih =>
      obtain ⟨v₁, hv₁, hv₁_m⟩ := ih fun m hm ↦ hMx m (Finset.mem_insert_of_mem hm)
      obtain ⟨u, hau, hux⟩ := (hMx a (Finset.mem_insert_self a M')).exists_between
      obtain ⟨b, hb, hub⟩ := (wayBelow_iff.mp hux) x hne hdir hlub le_rfl
      obtain ⟨v, hv, hv₁v, hbv⟩ := hdir v₁ hv₁ b hb
      refine ⟨v, hv, fun m hm ↦ ?_⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact hau.mono le_rfl (hub.trans hbv)
      · exact (hv₁_m m hm').mono le_rfl hv₁v
  obtain ⟨v, ⟨hvB, hvx⟩, hv_bound⟩ := hbound
  exact ⟨v, hvB, hv_bound, hvx⟩

end DomainBasisAPI

/-! ### L-Domains -/

section LDomains

/-- An *unpointed L-domain* (in the sense of Gierz et al.) is a continuous directed-complete
partial order in which every pair `x, y ≤ z` admits a least upper bound inside the principal ideal
`Set.Iic z`. -/
class IsUnpointedLDomain (P : Type*) [PartialOrder P] : Prop
    extends IsDirectedComplete P, IsContinuousPreorder P where
  /-- Every pair bounded above by `z` has a least upper bound in `Set.Iic z`. -/
  exists_isLUB_below :
    ∀ ⦃x y z : P⦄, x ≤ z → y ≤ z →
      ∃ u : P, x ≤ u ∧ y ≤ u ∧ u ≤ z ∧ ∀ w : P, w ≤ z → x ≤ w → y ≤ w → u ≤ w

/-- Unfolding characterization of `Order.IsUnpointedLDomain`. -/
@[simp, grind =]
theorem isUnpointedLDomain_iff {P : Type*} [PartialOrder P] :
    IsUnpointedLDomain P ↔
      IsDirectedComplete P ∧ IsContinuousPreorder P ∧
        ∀ ⦃x y z : P⦄, x ≤ z → y ≤ z →
          ∃ u : P, x ≤ u ∧ y ≤ u ∧ u ≤ z ∧ ∀ w : P, w ≤ z → x ≤ w → y ≤ w → u ≤ w :=
  ⟨fun h ↦ ⟨h.toIsDirectedComplete, h.toIsContinuousPreorder, h.exists_isLUB_below⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦
     { toIsDirectedComplete := h₁
       toIsContinuousPreorder := h₂
       exists_isLUB_below := h₃ }⟩

/-- Characterization of `Order.IsUnpointedLDomain` via `IsLUB` in the subtype `Set.Iic z`. -/
theorem isUnpointedLDomain_iff_isLUB_Iic {P : Type*} [PartialOrder P] :
    IsUnpointedLDomain P ↔
      IsDirectedComplete P ∧ IsContinuousPreorder P ∧
        ∀ ⦃x y z : P⦄ (hxz : x ≤ z) (hyz : y ≤ z),
          ∃ u : Set.Iic z,
            IsLUB ({(⟨x, hxz⟩ : Set.Iic z), ⟨y, hyz⟩} : Set (Set.Iic z)) u := by
  rw [isUnpointedLDomain_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y z hxz hyz
    obtain ⟨u, hxu, hyu, huz, hmin⟩ := h hxz hyz
    refine ⟨⟨u, huz⟩, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rcases hw with rfl | rfl
      · exact hxu
      · exact hyu
    · exact hmin w.val w.property (hw (Or.inl rfl)) (hw (Or.inr rfl))
  · intro h x y z hxz hyz
    obtain ⟨⟨u, huz⟩, hlub⟩ := h hxz hyz
    refine ⟨u, hlub.1 (Or.inl rfl), hlub.1 (Or.inr rfl), huz, fun w hwz hxw hyw ↦ ?_⟩
    exact (hlub.2 (fun v hv ↦ by
      rcases hv with rfl | rfl
      · exact hxw
      · exact hyw : (⟨w, hwz⟩ : Set.Iic z) ∈
          upperBounds ({(⟨x, hxz⟩ : Set.Iic z), ⟨y, hyz⟩} : Set (Set.Iic z))) :
      (⟨u, huz⟩ : Set.Iic z) ≤ ⟨w, hwz⟩)

/-- A *(pointed) L-domain* (in the sense of Jung) is a pointed continuous directed-complete partial
order in which every pair `x, y ≤ z` admits a least upper bound in `Set.Iic z`. -/
class IsLDomain (P : Type*) [PartialOrder P] : Prop extends IsUnpointedLDomain P where
  /-- The domain is pointed (admits a least element). -/
  exists_bot : ∃ b : P, IsBot b

/-- Unfolding characterization of `Order.IsLDomain`. -/
@[simp, grind =]
theorem isLDomain_iff {P : Type*} [PartialOrder P] :
    IsLDomain P ↔ IsUnpointedLDomain P ∧ ∃ b : P, IsBot b :=
  ⟨fun h ↦ ⟨h.toIsUnpointedLDomain, h.exists_bot⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsUnpointedLDomain := h₁, exists_bot := h₂ }⟩

/-- Positive `[Nontrivial]` witness: `Bool` is a (pointed) L-domain. -/
theorem isLDomain_bool : IsLDomain Bool where
  exists_isLUB := IsDirectedComplete.exists_isLUB
  nonempty_wayBelow := IsContinuousPreorder.nonempty_wayBelow
  directedOn_wayBelow := IsContinuousPreorder.directedOn_wayBelow
  isLUB_wayBelow := IsContinuousPreorder.isLUB_wayBelow
  exists_isLUB_below x y _ hxz hyz :=
    ⟨x ⊔ y, le_sup_left, le_sup_right, sup_le hxz hyz, fun _ _ hxw hyw ↦ sup_le hxw hyw⟩
  exists_bot := ⟨false, fun _ ↦ Bool.false_le _⟩

/-- Separating `[Nontrivial]` witness: the two-element discrete antichain
`{(true, false), (false, true)} ⊆ Bool × Bool` is a nontrivial unpointed L-domain that fails to be
pointed (and hence is not a pointed `Order.IsLDomain`). -/
theorem exists_nontrivial_unpointedLDomain_not_isLDomain :
    ∃ (P : Type) (_ : PartialOrder P), Nontrivial P ∧ IsUnpointedLDomain P ∧ ¬ IsLDomain P := by
  let P := {p : Bool × Bool // p = (true, false) ∨ p = (false, true)}
  have hle : ∀ a b : P, a ≤ b → a = b := by
    rintro ⟨⟨a₁, a₂⟩, ha⟩ ⟨⟨b₁, b₂⟩, hb⟩ hab
    simp only [Prod.mk.injEq] at ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h1 : (true : Bool) ≤ false := hab.1
      exact absurd h1 (by decide)
    · have h2 : (true : Bool) ≤ false := hab.2
      exact absurd h2 (by decide)
    · rfl
  have hne : Nontrivial P :=
    ⟨⟨⟨(true, false), Or.inl rfl⟩, ⟨(false, true), Or.inr rfl⟩, by decide⟩⟩
  have hdc : IsDirectedComplete P := by
    refine ⟨fun D ⟨d, hdD⟩ hdir ↦ ⟨d, fun x hx ↦ ?_, fun b hb ↦ hb hdD⟩⟩
    obtain ⟨u, _, hdu, hxu⟩ := hdir d hdD x hx
    rw [hle d u hdu, hle x u hxu]
  have hwb : ∀ a : P, WayBelow a a := fun a D u hDne _ hDlub hau ↦ by
    obtain ⟨d, hdD⟩ := hDne
    have hdu : d = u := hle d u (hDlub.1 hdD)
    subst hdu
    exact ⟨d, hdD, (hle a d hau).le⟩
  have hcp : IsContinuousPreorder P := by
    refine ⟨fun a ↦ ⟨a, hwb a⟩, fun a x hx y hy ↦ ⟨a, hwb a, ?_, ?_⟩, fun a ↦ ?_⟩
    · exact (hle x a hx.le_of_preorder).le
    · exact (hle y a hy.le_of_preorder).le
    · exact ⟨fun x hx ↦ hx.le_of_preorder, fun b hb ↦ hb (hwb a)⟩
  have hul : IsUnpointedLDomain P := by
    refine ⟨fun x y z hxz hyz ↦ ?_⟩
    rw [hle x z hxz, hle y z hyz]
    exact ⟨z, le_rfl, le_rfl, le_rfl, fun w hw _ _ ↦ (hle w z hw).ge⟩
  have hnbot : ¬ IsLDomain P := by
    intro h
    obtain ⟨b, hb⟩ := h.exists_bot
    have h1 := hle b ⟨(true, false), Or.inl rfl⟩ (hb _)
    have h2 := hle b ⟨(false, true), Or.inr rfl⟩ (hb _)
    have : (⟨(true, false), Or.inl rfl⟩ : P) = ⟨(false, true), Or.inr rfl⟩ := h1.symm.trans h2
    exact absurd this (by decide)
  exact ⟨P, inferInstance, hne, hul, hnbot⟩

end LDomains

/-! ### Categories of Domains -/

section DomainCategories

/-- Object property on `Order.DcpoCat.{u}` cutting out the *continuous dcpos* (*domains*). -/
@[expose]
def continuousDcpoProperty : ObjectProperty Order.DcpoCat.{u} :=
  fun P ↦ IsContinuousPreorder P

theorem continuousDcpoProperty_def (P : Order.DcpoCat.{u}) :
    continuousDcpoProperty P = IsContinuousPreorder P :=
  rfl

@[simp, grind =]
theorem continuousDcpoProperty_apply (P : Order.DcpoCat.{u}) :
    continuousDcpoProperty P ↔ IsContinuousPreorder P :=
  Iff.rfl

/-- The category $\mathbf{DOM}$ of continuous domains and Scott-continuous functions. -/
abbrev DomainCat : Type (u + 1) :=
  continuousDcpoProperty.{u}.FullSubcategory

namespace DomainCat

/-- Bundle a continuous dcpo `P` as an object of `Order.DomainCat.{u}`. -/
@[expose]
def of (P : Type u) [PartialOrder P] [IsDirectedComplete P] [IsContinuousPreorder P] :
    DomainCat.{u} :=
  ⟨Order.DcpoCat.of P, ‹_›⟩

@[simp]
theorem of_obj (P : Type u) [PartialOrder P] [IsDirectedComplete P] [IsContinuousPreorder P] :
    (of P).obj = Order.DcpoCat.of P :=
  rfl

/-- Construct a morphism in `Order.DomainCat` from a `ScottContinuousHom`. -/
@[expose]
def ofHom {P Q : DomainCat.{u}} (f : ScottContinuousHom P.obj Q.obj) : P ⟶ Q :=
  ObjectProperty.homMk (Order.DcpoCat.ofHom f)

@[simp]
theorem ofHom_apply {P Q : DomainCat.{u}} (f : ScottContinuousHom P.obj Q.obj) (x : P.obj) :
    (ofHom f).hom x = f x :=
  rfl

@[ext]
theorem hom_ext {P Q : DomainCat.{u}} {f g : P ⟶ Q} (h : ∀ x : P.obj, f.hom x = g.hom x) :
    f = g :=
  ObjectProperty.hom_ext _ (Order.DcpoCat.hom_ext h)

/-- Construct an isomorphism in `Order.DomainCat` from an order isomorphism on carriers. -/
@[expose]
def isoMk {P Q : DomainCat.{u}} (e : P.obj ≃o Q.obj) : P ≅ Q :=
  ObjectProperty.isoMk (P := continuousDcpoProperty.{u}) (Order.DcpoCat.isoMk e)

/-- `Bool` provides a nontrivial inhabitant of `Order.DomainCat.{0}`. -/
def boolObj : DomainCat.{0} :=
  of Bool

end DomainCat

/-- Object property on `Order.DomainCat.{u}` cutting out the *algebraic domains*. -/
@[expose]
def algebraicDomainProperty : ObjectProperty DomainCat.{u} :=
  fun P ↦ IsAlgebraicPreorder P.obj

theorem algebraicDomainProperty_def (P : DomainCat.{u}) :
    algebraicDomainProperty P = IsAlgebraicPreorder P.obj :=
  rfl

@[simp, grind =]
theorem algebraicDomainProperty_apply (P : DomainCat.{u}) :
    algebraicDomainProperty P ↔ IsAlgebraicPreorder P.obj :=
  Iff.rfl

/-- The full subcategory $\mathbf{aDOM}$ of algebraic domains. -/
abbrev AlgebraicDomainCat : Type (u + 1) :=
  algebraicDomainProperty.{u}.FullSubcategory

/-- Object property on `Order.DomainCat.{u}` cutting out the *pointed domains*. -/
@[expose]
def pointedDomainProperty : ObjectProperty DomainCat.{u} :=
  fun P ↦ ∃ b : P.obj, IsBot b

theorem pointedDomainProperty_def (P : DomainCat.{u}) :
    pointedDomainProperty P = ∃ b : P.obj, IsBot b :=
  rfl

@[simp, grind =]
theorem pointedDomainProperty_apply (P : DomainCat.{u}) :
    pointedDomainProperty P ↔ ∃ b : P.obj, IsBot b :=
  Iff.rfl

/-- The full subcategory $\mathbf{DOM}_\bot$ of pointed domains. -/
abbrev PointedDomainCat : Type (u + 1) :=
  pointedDomainProperty.{u}.FullSubcategory

/-- Object property on `Order.DomainCat.{u}` cutting out the *pointed algebraic domains*. -/
@[expose]
def algebraicPointedDomainProperty : ObjectProperty DomainCat.{u} :=
  fun P ↦ IsAlgebraicPreorder P.obj ∧ ∃ b : P.obj, IsBot b

theorem algebraicPointedDomainProperty_def (P : DomainCat.{u}) :
    algebraicPointedDomainProperty P = (IsAlgebraicPreorder P.obj ∧ ∃ b : P.obj, IsBot b) :=
  rfl

@[simp, grind =]
theorem algebraicPointedDomainProperty_apply (P : DomainCat.{u}) :
    algebraicPointedDomainProperty P ↔ IsAlgebraicPreorder P.obj ∧ ∃ b : P.obj, IsBot b :=
  Iff.rfl

/-- The full subcategory $\mathbf{aDOM}_\bot$ of pointed algebraic domains. -/
abbrev PointedAlgebraicDomainCat : Type (u + 1) :=
  algebraicPointedDomainProperty.{u}.FullSubcategory

/-- Positive `[Nontrivial]` witness: `Set ℕ` inhabits `Order.PointedAlgebraicDomainCat.{0}`. -/
def setNatPointedAlgebraicObj : PointedAlgebraicDomainCat.{0} :=
  ⟨DomainCat.of (Set ℕ), Order.isAlgebraicPreorder_set_nat, (∅ : Set ℕ), fun _ ↦ Set.empty_subset _⟩

end DomainCategories

end Order
