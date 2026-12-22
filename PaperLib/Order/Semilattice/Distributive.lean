module

public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Semilattice.Subfit
public import Mathlib.Order.PFilter
public import Mathlib.Topology.Spectral.Prespectral

/-!
# Distributive Semilattices, Directed Subfit Elements, and Grätzer–Stone Representation

This module develops Riesz-interpolation distributivity on join- and meet-semilattices,
absorption-distributivity on multiplicative magmas and semigroups, hereditary and directed closure
laws for subfit elements, the algebraic spatial ideal frame of a distributive join-semilattice with
bottom, and the Grätzer–Stone representation of bounded distributive join-semilattices via compact
open subsets of sober prespectral spaces.

## Main declarations

- `Semigroup.Absorbs`, `Semigroup.IsAbsorptionDistrib`, `MulEquiv.isAbsorptionDistrib_iff`:
  multiplicative absorption `x * y = x`, absorption-distributivity on multiplicative carriers, and
  invariance under multiplicative isomorphisms.
- `Order.IsDistribSup`, `Order.IsDistribInf`,
  `Order.exists_finset_le_and_sup_eq_of_le_finsetSup`,
  `Order.isAbsorptionDistrib_supSemigroup_iff`, `Order.isAbsorptionDistrib_meetSemigroup_iff`,
  `DistribLattice.ofIsDistribSup`, `DistribLattice.ofIsDistribInf`,
  `Order.isDistribSup_iff_isDistribInf`, `Order.distribLatticeOfFiniteIsDistribSup`,
  `Order.boundedOrderOfFiniteSemilatticeSup`:
  distributive join- and meet-semilattices, iterated finite-join interpolation, semigroup bridges,
  duality, principal cone inheritance, equivalence with lattice distributivity, and canonical
  bounded distributive lattice upgrade on finite distributive join-semilattices with bottom.
- `Order.IsJoinSubfitElem.mono`, `Order.isLowerSet_isJoinSubfitElem`,
  `Order.IsMeetSubfitElem.mono`, `Order.isUpperSet_isMeetSubfitElem`,
  `Order.IsJoinSubfitElem.sup`, `Order.IsMeetSubfitElem.inf`,
  `Order.isIdeal_isJoinSubfitElem`, `Order.joinSubfitIdeal`,
  `Order.isPFilter_isMeetSubfitElem`, `Order.meetSubfitPFilter`,
  `Order.isIdeal_isJoinSubfitElem_of_finite`: order-hereditary and binary join/meet stability laws
  for join-subfit and meet-subfit elements.
- `Order.NonDistribSixElem`, `Order.not_isDistribSup_nonDistribSixElem`,
  `Order.isJoinSubfitElem_elemA`, `Order.isJoinSubfitElem_elemB`,
  `Order.not_isJoinSubfitElem_elemA_sup_elemB`: six-element non-distributive bounded lattice
  witnessing sharpness of distributivity for binary join stability of join-subfit elements.
- `Order.Ideal.inf_sSup_eq_of_isDistribSup`, `Order.Ideal.instFrameOfIsDistribSup`,
  `Order.Ideal.isCompactElement_principal_of_isDistribSup`,
  `Order.Ideal.isCompactElement_iff_exists_principal_of_isDistribSup`,
  `Order.Ideal.isCompactlyGenerated_of_isDistribSup`,
  `Order.Ideal.principalOrderIsoCompactOfIsDistribSup`,
  `Order.Ideal.exists_infPrime_ge_and_notMem`, `Order.Ideal.instIsSpatialOfIsDistribSup`,
  `Order.Ideal.isYosidaFrame_iff_isJoinSubfit_of_isDistribSup`: algebraic spatial frame structure,
  compact-element isomorphism, Zorn meet-prime separation, and Yosida characterization on
  `Order.Ideal A`.
- `Order.GratzerStoneSpace`, `Order.gratzerStoneSpace_t0Space`,
  `Order.gratzerStoneSpace_quasiSober`, `Order.instPrespectralSpaceGratzerStoneSpace`,
  `Order.instCompactSpaceGratzerStoneSpace`, `Order.gratzerStoneCompactOpensIso`: the Grätzer–Stone
  localic point space `Locale.PT (Order.Ideal A)`, its compact sober prespectral topology, and the
  canonical order isomorphism `A ≃o TopologicalSpace.CompactOpens (Order.GratzerStoneSpace A)`.

## References

* Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland,
  *Subfitness in distributive (semi)lattices*, arXiv:2404.06071 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

/-! ### Absorption distributivity on multiplicative types -/

namespace Semigroup
section Absorbs
variable {G : Type*} [Mul G]

/-- In a multiplicative type `G`, an element `x` *absorbs* `y` if `x * y = x`. -/
def Absorbs (x y : G) : Prop := x * y = x

/-- Unfolding equation for `Semigroup.Absorbs`. -/
theorem absorbs_def (x y : G) : Absorbs x y = (x * y = x) := rfl

@[simp, grind =] theorem absorbs_iff {x y : G} : Absorbs x y ↔ x * y = x := Iff.rfl
end Absorbs

/-- A multiplicative type `G` is *absorption-distributive* if whenever `a * b` absorbs `c`, there
exist `a'` absorbed by `a` and `b'` absorbed by `b` such that `a' * b' = c`. -/
class IsAbsorptionDistrib (G : Type*) [Mul G] : Prop where
  /-- Multiplicative factor interpolation for elements absorbed by `a * b`. -/
  exists_mul_eq :
    ∀ ⦃a b c : G⦄, Absorbs (a * b) c → ∃ a' b' : G, Absorbs a a' ∧ Absorbs b b' ∧ a' * b' = c

section IsAbsorptionDistrib
variable {G : Type*} [Mul G]

@[grind =] theorem isAbsorptionDistrib_iff :
    IsAbsorptionDistrib G ↔
      ∀ ⦃a b c : G⦄, Absorbs (a * b) c → ∃ a' b' : G, Absorbs a a' ∧ Absorbs b b' ∧ a' * b' = c :=
  ⟨fun h ↦ h.exists_mul_eq, fun h ↦ ⟨h⟩⟩

/-- Every subsingleton multiplicative type is absorption-distributive. -/
instance instIsAbsorptionDistribOfSubsingleton [Subsingleton G] : IsAbsorptionDistrib G where
  exists_mul_eq a b _ _ :=
    ⟨a, b, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
end IsAbsorptionDistrib
end Semigroup

namespace MulEquiv
section AbsorptionTransfer
/-- Multiplicative isomorphisms preserve `Semigroup.Absorbs`. -/
@[grind =] theorem absorbs_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {x y : G} :
    Semigroup.Absorbs (e x) (e y) ↔ Semigroup.Absorbs x y := by
  rw [Semigroup.absorbs_iff, Semigroup.absorbs_iff, ← map_mul, e.injective.eq_iff]

private lemma isAbsorptionDistrib_of_mulEquiv {G H : Type*} [Mul G] [Mul H] (e : G ≃* H)
    [Semigroup.IsAbsorptionDistrib G] : Semigroup.IsAbsorptionDistrib H where
  exists_mul_eq a b c habc := by
    have habc' : Semigroup.Absorbs (e.symm a * e.symm b) (e.symm c) := by
      rw [← map_mul, e.symm.absorbs_iff]
      exact habc
    obtain ⟨a', b', ha', hb', heq⟩ := Semigroup.IsAbsorptionDistrib.exists_mul_eq habc'
    refine ⟨e a', e b', ?_, ?_, ?_⟩
    · rw [← e.symm.absorbs_iff, e.symm_apply_apply]; exact ha'
    · rw [← e.symm.absorbs_iff, e.symm_apply_apply]; exact hb'
    · rw [← map_mul, heq, e.apply_symm_apply]

/-- Multiplicative isomorphisms preserve `Semigroup.IsAbsorptionDistrib`. -/
theorem isAbsorptionDistrib_iff {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) :
    Semigroup.IsAbsorptionDistrib G ↔ Semigroup.IsAbsorptionDistrib H :=
  ⟨fun h ↦ @isAbsorptionDistrib_of_mulEquiv G H _ _ e h,
    fun h ↦ @isAbsorptionDistrib_of_mulEquiv H G _ _ e.symm h⟩
end AbsorptionTransfer
end MulEquiv

/-! ### Distributive join- and meet-semilattices -/

namespace Order

open PaperLib.Order

section DistribSemilatticeClasses
/-- A join-semilattice `A` is *join-distributive* if whenever `c ≤ a ⊔ b`, there exist `a' ≤ a` and
`b' ≤ b` such that `c = a' ⊔ b'`. -/
class IsDistribSup (A : Type*) [SemilatticeSup A] : Prop where
  /-- Riesz join-interpolation witness for `c ≤ a ⊔ b`. -/
  exists_sup_eq_of_le_sup : ∀ ⦃a b c : A⦄, c ≤ a ⊔ b → ∃ a' b' : A, a' ≤ a ∧ b' ≤ b ∧ c = a' ⊔ b'

/-- A meet-semilattice `A` is *meet-distributive* if whenever `a ⊓ b ≤ c`, there exist `a ≤ a'` and
`b ≤ b'` such that `c = a' ⊓ b'`. -/
class IsDistribInf (A : Type*) [SemilatticeInf A] : Prop where
  /-- Riesz meet-interpolation witness for `a ⊓ b ≤ c`. -/
  exists_inf_eq_of_inf_le : ∀ ⦃a b c : A⦄, a ⊓ b ≤ c → ∃ a' b' : A, a ≤ a' ∧ b ≤ b' ∧ c = a' ⊓ b'
end DistribSemilatticeClasses

section DistribSupCalculus
variable {A : Type*} [SemilatticeSup A]

@[grind =] theorem isDistribSup_iff :
    IsDistribSup A ↔ ∀ ⦃a b c : A⦄, c ≤ a ⊔ b → ∃ a' b' : A, a' ≤ a ∧ b' ≤ b ∧ c = a' ⊔ b' :=
  ⟨fun h ↦ h.exists_sup_eq_of_le_sup, fun h ↦ ⟨h⟩⟩

/-- Witness extraction for `Order.IsDistribSup`: any `c ≤ a ⊔ b` decomposes as `c = a' ⊔ b'` with
`a' ≤ a` and `b' ≤ b`. -/
theorem IsDistribSup.exists_le_and_sup_eq [IsDistribSup A] {a b c : A} (h : c ≤ a ⊔ b) :
    ∃ a' b' : A, a' ≤ a ∧ b' ≤ b ∧ c = a' ⊔ b' :=
  IsDistribSup.exists_sup_eq_of_le_sup h

/-- Every subsingleton join-semilattice is join-distributive. -/
instance instIsDistribSupOfSubsingleton [Subsingleton A] : IsDistribSup A where
  exists_sup_eq_of_le_sup a b _ _ := ⟨a, b, le_rfl, le_rfl, Subsingleton.elim _ _⟩
end DistribSupCalculus

section DistribInfCalculus
variable {A : Type*} [SemilatticeInf A]

@[grind =] theorem isDistribInf_iff :
    IsDistribInf A ↔ ∀ ⦃a b c : A⦄, a ⊓ b ≤ c → ∃ a' b' : A, a ≤ a' ∧ b ≤ b' ∧ c = a' ⊓ b' :=
  ⟨fun h ↦ h.exists_inf_eq_of_inf_le, fun h ↦ ⟨h⟩⟩

/-- Witness extraction for `Order.IsDistribInf`: any `c` with `a ⊓ b ≤ c` decomposes as
`c = a' ⊓ b'` with `a ≤ a'` and `b ≤ b'`. -/
theorem IsDistribInf.exists_le_and_inf_eq [IsDistribInf A] {a b c : A} (h : a ⊓ b ≤ c) :
    ∃ a' b' : A, a ≤ a' ∧ b ≤ b' ∧ c = a' ⊓ b' :=
  IsDistribInf.exists_inf_eq_of_inf_le h

/-- Every subsingleton meet-semilattice is meet-distributive. -/
instance instIsDistribInfOfSubsingleton [Subsingleton A] : IsDistribInf A where
  exists_inf_eq_of_inf_le a b _ _ := ⟨a, b, le_rfl, le_rfl, Subsingleton.elim _ _⟩
end DistribInfCalculus

section FinsetSupInterpolation
/-- Iterated Riesz join-interpolation over a `Finset`: in a distributive join-semilattice `A` with
`⊥`, whenever `c ≤ s.sup f`, there exists a family `g : ι → A` satisfying `g i ≤ f i` for every
`i ∈ s` and `c = s.sup g`. -/
theorem exists_finset_le_and_sup_eq_of_le_finsetSup {A ι : Type*} [SemilatticeSup A] [OrderBot A]
    [IsDistribSup A] {s : Finset ι} {f : ι → A} {c : A} (hc : c ≤ s.sup f) :
    ∃ g : ι → A, (∀ i ∈ s, g i ≤ f i) ∧ c = s.sup g := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.sup_empty, le_bot_iff] at hc
    exact ⟨fun _ ↦ ⊥, by simp, by simp [hc]⟩
  | insert i₀ t hi₀ ih =>
    rw [Finset.sup_insert] at hc
    obtain ⟨a', y, ha', hy, rfl⟩ := IsDistribSup.exists_sup_eq_of_le_sup hc
    obtain ⟨g₀, hg₀, rfl⟩ := ih hy
    refine ⟨Function.update g₀ i₀ a', fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa only [Function.update_self] using ha'
      · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hit)
        simpa only [Function.update_of_ne hne] using hg₀ i hit
    · rw [Finset.sup_insert, Function.update_self]
      congr 1
      exact Finset.sup_congr rfl fun i hit ↦
        (Function.update_of_ne (fun h : i = i₀ ↦ hi₀ (h ▸ hit)) a' g₀).symm
end FinsetSupInterpolation

section SemigroupBridges
/-- In `PaperLib.Order.SupSemigroup A`, `x` absorbs `y` if and only if `y.val ≤ x.val`. -/
@[grind =] theorem SupSemigroup.absorbs_iff {A : Type*} [SemilatticeSup A]
    {x y : SupSemigroup A} :
    Semigroup.Absorbs x y ↔ y.val ≤ x.val := by
  rw [Semigroup.absorbs_iff, PaperLib.Order.SupSemigroup.ext_iff,
    PaperLib.Order.SupSemigroup.mul_val, sup_eq_left]

/-- In `PaperLib.Order.MeetSemigroup A`, `x` absorbs `y` if and only if `x.val ≤ y.val`. -/
@[grind =] theorem MeetSemigroup.absorbs_iff {A : Type*} [SemilatticeInf A]
    {x y : MeetSemigroup A} :
    Semigroup.Absorbs x y ↔ x.val ≤ y.val := by
  rw [Semigroup.absorbs_iff, PaperLib.Order.MeetSemigroup.ext_iff,
    PaperLib.Order.MeetSemigroup.mul_val, inf_eq_left]

/-- If `A` is a distributive join-semilattice, `PaperLib.Order.SupSemigroup A` is
absorption-distributive. -/
instance instIsAbsorptionDistribSupSemigroup {A : Type*} [SemilatticeSup A] [IsDistribSup A] :
    Semigroup.IsAbsorptionDistrib (SupSemigroup A) where
  exists_mul_eq a b c habc := by
    rw [SupSemigroup.absorbs_iff, PaperLib.Order.SupSemigroup.mul_val] at habc
    obtain ⟨a', b', ha', hb', hcab⟩ := IsDistribSup.exists_sup_eq_of_le_sup habc
    exact ⟨⟨a'⟩, ⟨b'⟩, SupSemigroup.absorbs_iff.mpr ha', SupSemigroup.absorbs_iff.mpr hb',
      PaperLib.Order.SupSemigroup.ext hcab.symm⟩

/-- If `A` is a distributive meet-semilattice, `PaperLib.Order.MeetSemigroup A` is
absorption-distributive. -/
instance instIsAbsorptionDistribMeetSemigroup {A : Type*} [SemilatticeInf A] [IsDistribInf A] :
    Semigroup.IsAbsorptionDistrib (MeetSemigroup A) where
  exists_mul_eq a b c habc := by
    rw [MeetSemigroup.absorbs_iff, PaperLib.Order.MeetSemigroup.mul_val] at habc
    obtain ⟨a', b', ha', hb', hcab⟩ := IsDistribInf.exists_inf_eq_of_inf_le habc
    exact ⟨⟨a'⟩, ⟨b'⟩, MeetSemigroup.absorbs_iff.mpr ha', MeetSemigroup.absorbs_iff.mpr hb',
      PaperLib.Order.MeetSemigroup.ext hcab.symm⟩

/-- `PaperLib.Order.SupSemigroup A` is absorption-distributive if and only if `A` is
join-distributive. -/
@[simp, grind =] theorem isAbsorptionDistrib_supSemigroup_iff {A : Type*} [SemilatticeSup A] :
    Semigroup.IsAbsorptionDistrib (SupSemigroup A) ↔ IsDistribSup A := by
  refine ⟨fun h ↦ ⟨fun a b c hle ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have habs : Semigroup.Absorbs ((⟨a⟩ : SupSemigroup A) * ⟨b⟩) ⟨c⟩ :=
    SupSemigroup.absorbs_iff.mpr hle
  obtain ⟨⟨a'⟩, ⟨b'⟩, ha', hb', heq⟩ := Semigroup.IsAbsorptionDistrib.exists_mul_eq habs
  exact ⟨a', b', SupSemigroup.absorbs_iff.mp ha', SupSemigroup.absorbs_iff.mp hb',
    (congrArg PaperLib.Order.SupSemigroup.val heq).symm⟩

/-- `PaperLib.Order.MeetSemigroup A` is absorption-distributive if and only if `A` is
meet-distributive. -/
@[simp, grind =] theorem isAbsorptionDistrib_meetSemigroup_iff {A : Type*} [SemilatticeInf A] :
    Semigroup.IsAbsorptionDistrib (MeetSemigroup A) ↔ IsDistribInf A := by
  refine ⟨fun h ↦ ⟨fun a b c hle ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have habs : Semigroup.Absorbs ((⟨a⟩ : MeetSemigroup A) * ⟨b⟩) ⟨c⟩ :=
    MeetSemigroup.absorbs_iff.mpr hle
  obtain ⟨⟨a'⟩, ⟨b'⟩, ha', hb', heq⟩ := Semigroup.IsAbsorptionDistrib.exists_mul_eq habs
  exact ⟨a', b', MeetSemigroup.absorbs_iff.mp ha', MeetSemigroup.absorbs_iff.mp hb',
    (congrArg PaperLib.Order.MeetSemigroup.val heq).symm⟩
end SemigroupBridges

section DualityOrderIsoAndIntervals
/-- The order dual `Aᵒᵈ` of a distributive join-semilattice is a distributive meet-semilattice. -/
instance instIsDistribInfOrderDual {A : Type*} [SemilatticeSup A] [IsDistribSup A] :
    IsDistribInf Aᵒᵈ where
  exists_inf_eq_of_inf_le a b c h := by
    obtain ⟨a', b', ha', hb', heq⟩ :=
      IsDistribSup.exists_sup_eq_of_le_sup (A := A)
        (a := OrderDual.ofDual a) (b := OrderDual.ofDual b) (c := OrderDual.ofDual c) h
    exact ⟨OrderDual.toDual a', OrderDual.toDual b', ha', hb', congrArg OrderDual.toDual heq⟩

/-- The order dual `Aᵒᵈ` of a distributive meet-semilattice is a distributive join-semilattice. -/
instance instIsDistribSupOrderDual {A : Type*} [SemilatticeInf A] [IsDistribInf A] :
    IsDistribSup Aᵒᵈ where
  exists_sup_eq_of_le_sup a b c h := by
    obtain ⟨a', b', ha', hb', heq⟩ :=
      IsDistribInf.exists_inf_eq_of_inf_le (A := A)
        (a := OrderDual.ofDual a) (b := OrderDual.ofDual b) (c := OrderDual.ofDual c) h
    exact ⟨OrderDual.toDual a', OrderDual.toDual b', ha', hb', congrArg OrderDual.toDual heq⟩

/-- `Aᵒᵈ` is meet-distributive if and only if `A` is join-distributive. -/
@[simp] theorem isDistribInf_orderDual_iff {A : Type*} [SemilatticeSup A] :
    IsDistribInf Aᵒᵈ ↔ IsDistribSup A := by
  refine ⟨fun h ↦ ⟨fun a b c hle ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨a', b', ha', hb', heq⟩ :=
    @IsDistribInf.exists_inf_eq_of_inf_le Aᵒᵈ _ h
      (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) hle
  exact ⟨OrderDual.ofDual a', OrderDual.ofDual b', ha', hb', congrArg OrderDual.ofDual heq⟩

/-- `Aᵒᵈ` is join-distributive if and only if `A` is meet-distributive. -/
@[simp] theorem isDistribSup_orderDual_iff {A : Type*} [SemilatticeInf A] :
    IsDistribSup Aᵒᵈ ↔ IsDistribInf A := by
  refine ⟨fun h ↦ ⟨fun a b c hle ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨a', b', ha', hb', heq⟩ :=
    @IsDistribSup.exists_sup_eq_of_le_sup Aᵒᵈ _ h
      (OrderDual.toDual a) (OrderDual.toDual b) (OrderDual.toDual c) hle
  exact ⟨OrderDual.ofDual a', OrderDual.ofDual b', ha', hb', congrArg OrderDual.ofDual heq⟩

private lemma isDistribSup_of_orderIso {A B : Type*} [SemilatticeSup A] [SemilatticeSup B]
    (e : A ≃o B) [IsDistribSup A] : IsDistribSup B where
  exists_sup_eq_of_le_sup a b c h := by
    have h' : e.symm c ≤ e.symm a ⊔ e.symm b := by
      rw [← map_sup]
      exact e.symm.monotone h
    obtain ⟨a', b', ha', hb', heq⟩ := IsDistribSup.exists_sup_eq_of_le_sup h'
    refine ⟨e a', e b', e.le_symm_apply.mp ha', e.le_symm_apply.mp hb', ?_⟩
    rw [← map_sup, ← heq, e.apply_symm_apply]

/-- Order isomorphisms preserve `Order.IsDistribSup`. -/
theorem _root_.OrderIso.isDistribSup_iff {A B : Type*} [SemilatticeSup A] [SemilatticeSup B]
    (e : A ≃o B) :
    IsDistribSup A ↔ IsDistribSup B :=
  ⟨fun h ↦ @isDistribSup_of_orderIso A B _ _ e h,
    fun h ↦ @isDistribSup_of_orderIso B A _ _ e.symm h⟩

/-- Order isomorphisms preserve `Order.IsDistribInf`. -/
theorem _root_.OrderIso.isDistribInf_iff {A B : Type*} [SemilatticeInf A] [SemilatticeInf B]
    (e : A ≃o B) :
    IsDistribInf A ↔ IsDistribInf B := by
  rw [← isDistribSup_orderDual_iff, ← isDistribSup_orderDual_iff (A := B)]
  exact e.dual.isDistribSup_iff

/-- Every principal downset `Set.Iic a` in a distributive join-semilattice inherits
`Order.IsDistribSup`. -/
instance instIsDistribSupIic {A : Type*} [SemilatticeSup A] [IsDistribSup A] (a : A) :
    IsDistribSup (Set.Iic a) where
  exists_sup_eq_of_le_sup x y z h := by
    obtain ⟨x', y', hx', hy', heq⟩ := IsDistribSup.exists_sup_eq_of_le_sup (A := A) h
    exact ⟨⟨x', hx'.trans x.property⟩, ⟨y', hy'.trans y.property⟩, hx', hy', Subtype.ext heq⟩

/-- Every principal upset `Set.Ici a` in a distributive join-semilattice inherits
`Order.IsDistribSup`. -/
instance instIsDistribSupIci {A : Type*} [SemilatticeSup A] [IsDistribSup A] (a : A) :
    IsDistribSup (Set.Ici a) where
  exists_sup_eq_of_le_sup x y z h := by
    obtain ⟨x₀, y₀, hx₀, hy₀, heq⟩ := IsDistribSup.exists_sup_eq_of_le_sup (A := A) h
    refine ⟨⟨a ⊔ x₀, le_sup_left⟩, ⟨a ⊔ y₀, le_sup_left⟩,
      sup_le x.property hx₀, sup_le y.property hy₀, Subtype.ext ?_⟩
    change z.val = (a ⊔ x₀) ⊔ (a ⊔ y₀)
    calc z.val = a ⊔ z.val := (sup_eq_right.mpr z.property).symm
      _ = a ⊔ (x₀ ⊔ y₀) := by rw [heq]
      _ = (a ⊔ x₀) ⊔ (a ⊔ y₀) := by ac_rfl

/-- Every principal upset `Set.Ici a` in a distributive meet-semilattice inherits
`Order.IsDistribInf`. -/
instance instIsDistribInfIci {A : Type*} [SemilatticeInf A] [IsDistribInf A] (a : A) :
    IsDistribInf (Set.Ici a) where
  exists_inf_eq_of_inf_le x y z h := by
    obtain ⟨x', y', hx', hy', heq⟩ := IsDistribInf.exists_inf_eq_of_inf_le (A := A) h
    exact ⟨⟨x', x.property.trans hx'⟩, ⟨y', y.property.trans hy'⟩, hx', hy', Subtype.ext heq⟩

/-- Every principal downset `Set.Iic a` in a distributive meet-semilattice inherits
`Order.IsDistribInf`. -/
instance instIsDistribInfIic {A : Type*} [SemilatticeInf A] [IsDistribInf A] (a : A) :
    IsDistribInf (Set.Iic a) where
  exists_inf_eq_of_inf_le x y z h := by
    obtain ⟨x₀, y₀, hx₀, hy₀, heq⟩ := IsDistribInf.exists_inf_eq_of_inf_le (A := A) h
    refine ⟨⟨a ⊓ x₀, inf_le_left⟩, ⟨a ⊓ y₀, inf_le_left⟩,
      le_inf x.property hx₀, le_inf y.property hy₀, Subtype.ext ?_⟩
    change z.val = (a ⊓ x₀) ⊓ (a ⊓ y₀)
    calc z.val = a ⊓ z.val := (inf_eq_right.mpr z.property).symm
      _ = a ⊓ (x₀ ⊓ y₀) := by rw [heq]
      _ = (a ⊓ x₀) ⊓ (a ⊓ y₀) := by ac_rfl
end DualityOrderIsoAndIntervals

section LatticeEquivalences
/-- Every distributive lattice is a distributive join-semilattice. -/
instance instIsDistribSupOfDistribLattice {L : Type*} [DistribLattice L] : IsDistribSup L where
  exists_sup_eq_of_le_sup a b c hc :=
    ⟨c ⊓ a, c ⊓ b, inf_le_right, inf_le_right,
      ((inf_eq_left.mpr hc).symm.trans (inf_sup_left c a b))⟩

/-- Every distributive lattice is a distributive meet-semilattice. -/
instance instIsDistribInfOfDistribLattice {L : Type*} [DistribLattice L] : IsDistribInf L :=
  isDistribSup_orderDual_iff.mp inferInstance

/-- Positive `[Nontrivial]` witness: `Bool` is a distributive join-semilattice. -/
theorem isDistribSup_bool : IsDistribSup Bool := inferInstance

/-- Positive `[Nontrivial]` witness: `Bool` is a distributive meet-semilattice. -/
theorem isDistribInf_bool : IsDistribInf Bool := inferInstance

/-- Construct a `DistribLattice` structure on a lattice `L` from `Order.IsDistribSup L`, with
underlying `Lattice` definitionally equal to the ambient one. -/
@[reducible] def _root_.DistribLattice.ofIsDistribSup (L : Type*) [Lattice L] [IsDistribSup L] :
    DistribLattice L :=
  DistribLattice.ofInfSupLe fun x a b ↦ by
    obtain ⟨a', b', ha', hb', heq⟩ :=
      IsDistribSup.exists_sup_eq_of_le_sup (inf_le_right : x ⊓ (a ⊔ b) ≤ a ⊔ b)
    have hxa : a' ≤ x := le_sup_left.trans (heq ▸ inf_le_left)
    have hxb : b' ≤ x := le_sup_right.trans (heq ▸ inf_le_left)
    exact heq ▸ sup_le_sup (le_inf hxa ha') (le_inf hxb hb')

/-- Construct a `DistribLattice` structure on a lattice `L` from `Order.IsDistribInf L`, with
underlying `Lattice` definitionally equal to the ambient one. -/
@[reducible] def _root_.DistribLattice.ofIsDistribInf (L : Type*) [Lattice L] [IsDistribInf L] :
    DistribLattice L :=
  DistribLattice.ofInfSupLe fun x a b ↦ by
    have hdual : ∀ u v w : L, (u ⊔ v) ⊓ (u ⊔ w) ≤ u ⊔ (v ⊓ w) := fun u v w ↦ by
      obtain ⟨v', w', hv', hw', heq⟩ :=
        IsDistribInf.exists_inf_eq_of_inf_le (le_sup_right : v ⊓ w ≤ u ⊔ (v ⊓ w))
      have huv : u ≤ v' := (le_sup_left.trans_eq heq).trans inf_le_left
      have huw : u ≤ w' := (le_sup_left.trans_eq heq).trans inf_le_right
      exact (inf_le_inf (sup_le huv hv') (sup_le huw hw')).trans_eq heq.symm
    have h1 : x ⊓ (a ⊔ b) ≤ b ⊔ (x ⊓ a) :=
      (inf_le_inf (le_sup_right : x ≤ b ⊔ x) (sup_comm a b).le).trans (hdual b x a)
    have hx : (x ⊓ a) ⊔ x = x := sup_eq_right.mpr inf_le_left
    calc x ⊓ (a ⊔ b) ≤ x ⊓ (b ⊔ (x ⊓ a)) := le_inf inf_le_left h1
      _ = ((x ⊓ a) ⊔ x) ⊓ ((x ⊓ a) ⊔ b) := congrArg₂ (· ⊓ ·) hx.symm (sup_comm b (x ⊓ a))
      _ ≤ (x ⊓ a) ⊔ (x ⊓ b) := hdual (x ⊓ a) x b

/-- On any lattice `L`, join-distributivity coincides with meet-distributivity. -/
theorem isDistribSup_iff_isDistribInf {L : Type*} [Lattice L] :
    IsDistribSup L ↔ IsDistribInf L :=
  ⟨fun h ↦ @instIsDistribInfOfDistribLattice L (@DistribLattice.ofIsDistribSup L _ h),
    fun h ↦ @instIsDistribSupOfDistribLattice L (@DistribLattice.ofIsDistribInf L _ h)⟩
end LatticeEquivalences

section FiniteDistribSemilattice
/-- Every finite join-semilattice `A` with bottom element `⊥` admits a top element `univ.sup id`,
upgrading `A` to a `BoundedOrder` whose `OrderBot` agrees definitionally with `A`. -/
@[reducible] noncomputable def boundedOrderOfFiniteSemilatticeSup (A : Type*) [SemilatticeSup A]
    [OrderBot A] [Finite A] : BoundedOrder A :=
  { ‹OrderBot A› with
    top := (Fintype.ofFinite A).elems.sup id
    le_top := fun a ↦ Finset.le_sup (f := id) ((Fintype.ofFinite A).complete a) }

/-- Every finite distributive join-semilattice `A` with bottom element `⊥` admits binary meets
given by `x ⊓ y = sup {z : A | z ≤ x ∧ z ≤ y}`, upgrading `A` to a `DistribLattice` whose
underlying `SemilatticeSup` and `PartialOrder` agree definitionally with `A`. -/
@[reducible] noncomputable def distribLatticeOfFiniteIsDistribSup (A : Type*) [SemilatticeSup A]
    [OrderBot A] [Finite A] [IsDistribSup A] : DistribLattice A :=
  let dec (x y : A) : DecidablePred (fun z : A ↦ z ≤ x ∧ z ≤ y) :=
    fun _ ↦ Classical.propDecidable _
  let lowerFinset (x y : A) : Finset A :=
    @Finset.filter A (fun z ↦ z ≤ x ∧ z ≤ y) (dec x y) (Fintype.ofFinite A).elems
  let lat : Lattice A :=
    { ‹SemilatticeSup A› with
      inf := fun x y ↦ (lowerFinset x y).sup id
      inf_le_left := fun x y ↦
        Finset.sup_le fun z hz ↦
          ((@Finset.mem_filter A (fun w ↦ w ≤ x ∧ w ≤ y) (dec x y)
            (Fintype.ofFinite A).elems z).mp hz).2.1
      inf_le_right := fun x y ↦
        Finset.sup_le fun z hz ↦
          ((@Finset.mem_filter A (fun w ↦ w ≤ x ∧ w ≤ y) (dec x y)
            (Fintype.ofFinite A).elems z).mp hz).2.2
      le_inf := fun z x y hzx hzy ↦
        Finset.le_sup (f := id)
          ((@Finset.mem_filter A (fun w ↦ w ≤ x ∧ w ≤ y) (dec x y)
            (Fintype.ofFinite A).elems z).mpr
            ⟨(Fintype.ofFinite A).complete z, hzx, hzy⟩) }
  @DistribLattice.ofIsDistribSup A lat ‹IsDistribSup A›
end FiniteDistribSemilattice

/-! ### Hereditary and directed closure laws for subfit elements -/

section SubfitElemCalculus
/-- Order-hereditary law: in a distributive join-semilattice, every element below a join-subfit
element is itself join-subfit. -/
theorem IsJoinSubfitElem.mono {A : Type*} [SemilatticeSup A] [IsDistribSup A] {a b : A}
    (hab : a ≤ b) (hb : IsJoinSubfitElem b) : IsJoinSubfitElem a := by
  rw [isJoinSubfitElem_iff] at hb ⊢
  intro u v hu hv huv
  obtain ⟨c, hcb, huc, hvc⟩ := hb (hu.trans hab) (hv.trans hab) huv
  obtain ⟨u', c', hu', hc', ha_eq⟩ :=
    IsDistribSup.exists_sup_eq_of_le_sup (huc ▸ hab : a ≤ u ⊔ c)
  have hc'a : c' ≤ a := ha_eq ▸ le_sup_right
  refine ⟨c', hc'a, le_antisymm (sup_le hu hc'a) (ha_eq ▸ sup_le_sup_right hu' c'),
    lt_of_le_of_ne (sup_le hv hc'a) fun heq ↦ ?_⟩
  have hub : b ≤ v ⊔ c := by
    calc b = u ⊔ c := huc.symm
      _ ≤ a ⊔ c := sup_le_sup_right hu c
      _ = (v ⊔ c') ⊔ c := by rw [← heq]
      _ ≤ (v ⊔ c) ⊔ c := sup_le_sup_right (sup_le_sup_left hc' v) c
      _ = v ⊔ c := by rw [sup_assoc, sup_idem]
  exact hvc.not_ge hub

/-- In any distributive join-semilattice `A`, the set `{a : A | IsJoinSubfitElem a}` is a lower
set. -/
theorem isLowerSet_isJoinSubfitElem (A : Type*) [SemilatticeSup A] [IsDistribSup A] :
    IsLowerSet {a : A | IsJoinSubfitElem a} :=
  fun _ _ hba hb ↦ IsJoinSubfitElem.mono hba hb

/-- Dual order-hereditary law: in a distributive meet-semilattice, every element above a
meet-subfit element is itself meet-subfit. -/
theorem IsMeetSubfitElem.mono {A : Type*} [SemilatticeInf A] [IsDistribInf A] {a b : A}
    (hab : b ≤ a) (hb : IsMeetSubfitElem b) : IsMeetSubfitElem a := by
  rw [← isJoinSubfitElem_toDual_iff] at hb ⊢
  exact IsJoinSubfitElem.mono hab hb

/-- In any distributive meet-semilattice `A`, the set `{a : A | IsMeetSubfitElem a}` is an upper
set. -/
theorem isUpperSet_isMeetSubfitElem (A : Type*) [SemilatticeInf A] [IsDistribInf A] :
    IsUpperSet {a : A | IsMeetSubfitElem a} :=
  fun _ _ hba hb ↦ IsMeetSubfitElem.mono hba hb

private lemma exists_sup_eq_of_not_inf_le {L : Type*} [DistribLattice L] {a b u v : L}
    (ha : IsJoinSubfitElem a) (hb : IsJoinSubfitElem b) (hu : u ≤ a ⊔ b) (hv : v ≤ a ⊔ b)
    (hua : ¬ u ⊓ a ≤ v) :
    ∃ c ≤ a ⊔ b, u ⊔ c = a ⊔ b ∧ v ⊔ c < a ⊔ b := by
  have huav : ¬ u ⊓ a ≤ v ⊓ a := fun h ↦ hua (h.trans inf_le_left)
  obtain ⟨d₀, hd₀a, hud₀, hvd₀⟩ :=
    isJoinSubfitElem_iff.mp ha inf_le_right inf_le_right huav
  let d : L := (v ⊓ a) ⊔ d₀
  have hd_lt : d < a := hvd₀
  have hd_le : d ≤ a := hd_lt.le
  have hud : a ≤ u ⊔ d := by
    calc a = (u ⊓ a) ⊔ d₀ := hud₀.symm
      _ ≤ u ⊔ d := sup_le_sup inf_le_left le_sup_right
  have hvda : (v ⊔ d) ⊓ a = d := by
    calc (v ⊔ d) ⊓ a = (v ⊓ a) ⊔ (d ⊓ a) := inf_sup_right v d a
      _ = (v ⊓ a) ⊔ d := by rw [inf_eq_left.mpr hd_le]
      _ = d := by dsimp [d]; rw [← sup_assoc, sup_idem]
  by_cases habd : a ⊓ b ≤ d
  · refine ⟨d ⊔ b, sup_le_sup hd_le le_rfl, ?_, ?_⟩
    · refine le_antisymm (sup_le hu (sup_le_sup hd_le le_rfl)) ?_
      rw [← sup_assoc]
      exact sup_le_sup_right hud b
    · refine lt_of_le_of_ne (sup_le hv (sup_le_sup hd_le le_rfl)) fun heq ↦ hd_lt.ne ?_
      have hmeet := congrArg (· ⊓ a) heq
      rw [← sup_assoc, inf_sup_right, hvda, inf_comm b a, sup_eq_left.mpr habd,
        inf_eq_right.mpr le_sup_left] at hmeet
      exact hmeet
  · have habv : ¬ a ⊓ b ≤ (v ⊔ d) ⊓ b :=
      fun h ↦ habd (hvda ▸ le_inf (h.trans inf_le_left) inf_le_left)
    obtain ⟨e, heb, haeb, hveb⟩ :=
      isJoinSubfitElem_iff.mp hb inf_le_right inf_le_right habv
    refine ⟨d ⊔ e, sup_le_sup hd_le heb, ?_, ?_⟩
    · refine le_antisymm (sup_le hu (sup_le_sup hd_le heb)) (sup_le ?_ ?_)
      · exact hud.trans (sup_le_sup_left le_sup_left u)
      · calc b = (a ⊓ b) ⊔ e := haeb.symm
          _ ≤ a ⊔ e := sup_le_sup_right inf_le_left e
          _ ≤ (u ⊔ d) ⊔ e := sup_le_sup_right hud e
          _ = u ⊔ (d ⊔ e) := sup_assoc u d e
    · refine lt_of_le_of_ne (sup_le hv (sup_le_sup hd_le heb)) fun heq ↦ hveb.ne ?_
      calc ((v ⊔ d) ⊓ b) ⊔ e = ((v ⊔ d) ⊓ b) ⊔ (e ⊓ b) := by rw [inf_eq_left.mpr heb]
        _ = ((v ⊔ d) ⊔ e) ⊓ b := (inf_sup_right (v ⊔ d) e b).symm
        _ = (v ⊔ (d ⊔ e)) ⊓ b := by rw [sup_assoc]
        _ = (a ⊔ b) ⊓ b := by rw [heq]
        _ = b := inf_eq_right.mpr le_sup_right

/-- Constructive binary join stability: in any distributive lattice `L`, the join `a ⊔ b` of two
join-subfit elements `a` and `b` is join-subfit. -/
theorem IsJoinSubfitElem.sup {L : Type*} [DistribLattice L] {a b : L}
    (ha : IsJoinSubfitElem a) (hb : IsJoinSubfitElem b) : IsJoinSubfitElem (a ⊔ b) := by
  rw [isJoinSubfitElem_iff]
  intro u v hu hv huv
  have hdecomp : u = (u ⊓ a) ⊔ (u ⊓ b) := (inf_eq_left.mpr hu).symm.trans (inf_sup_left u a b)
  by_cases hua : u ⊓ a ≤ v
  · have hub : ¬ u ⊓ b ≤ v := fun h ↦ huv (hdecomp ▸ sup_le hua h)
    obtain ⟨c, hc, huc, hvc⟩ :=
      exists_sup_eq_of_not_inf_le hb ha (sup_comm a b ▸ hu) (sup_comm a b ▸ hv) hub
    exact ⟨c, sup_comm b a ▸ hc, sup_comm b a ▸ huc, sup_comm b a ▸ hvc⟩
  · exact exists_sup_eq_of_not_inf_le ha hb hu hv hua

/-- Dual binary meet stability: in any distributive lattice `L`, the meet `a ⊓ b` of two
meet-subfit elements `a` and `b` is meet-subfit. -/
theorem IsMeetSubfitElem.inf {L : Type*} [DistribLattice L] {a b : L}
    (ha : IsMeetSubfitElem a) (hb : IsMeetSubfitElem b) : IsMeetSubfitElem (a ⊓ b) := by
  rw [← isJoinSubfitElem_toDual_iff] at ha hb ⊢
  exact IsJoinSubfitElem.sup ha hb

/-- In any distributive lattice `L` with bottom element `⊥`, the join-subfit elements form an order
ideal (`Order.IsIdeal`). -/
theorem isIdeal_isJoinSubfitElem (L : Type*) [DistribLattice L] [OrderBot L] :
    Order.IsIdeal {a : L | IsJoinSubfitElem a} where
  IsLowerSet := isLowerSet_isJoinSubfitElem L
  Nonempty := ⟨⊥, isJoinSubfitElem_bot⟩
  Directed _ ha _ hb := ⟨_, IsJoinSubfitElem.sup ha hb, le_sup_left, le_sup_right⟩

/-- Bundled `Order.Ideal L` of join-subfit elements of a distributive lattice `L` with `⊥`. -/
def joinSubfitIdeal (L : Type*) [DistribLattice L] [OrderBot L] : Order.Ideal L :=
  (isIdeal_isJoinSubfitElem L).toIdeal

/-- Unfolding equation for `Order.joinSubfitIdeal`. -/
theorem joinSubfitIdeal_def (L : Type*) [DistribLattice L] [OrderBot L] :
    joinSubfitIdeal L = (isIdeal_isJoinSubfitElem L).toIdeal := rfl

@[simp, norm_cast] theorem coe_joinSubfitIdeal (L : Type*) [DistribLattice L] [OrderBot L] :
    (joinSubfitIdeal L : Set L) = {a : L | IsJoinSubfitElem a} := rfl

@[simp, grind =] theorem mem_joinSubfitIdeal_iff {L : Type*} [DistribLattice L] [OrderBot L]
    {x : L} :
    x ∈ joinSubfitIdeal L ↔ IsJoinSubfitElem x := Iff.rfl

/-- In any distributive lattice `L` with top element `⊤`, the meet-subfit elements form an order
filter (`Order.IsPFilter`). -/
theorem isPFilter_isMeetSubfitElem (L : Type*) [DistribLattice L] [OrderTop L] :
    Order.IsPFilter {a : L | IsMeetSubfitElem a} :=
  Order.IsPFilter.of_def ⟨⊤, isMeetSubfitElem_top⟩
    (fun _ ha _ hb ↦ ⟨_, IsMeetSubfitElem.inf ha hb, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ IsMeetSubfitElem.mono hxy hx)

/-- Bundled `Order.PFilter L` of meet-subfit elements of a distributive lattice `L` with `⊤`. -/
def meetSubfitPFilter (L : Type*) [DistribLattice L] [OrderTop L] : Order.PFilter L :=
  (isPFilter_isMeetSubfitElem L).toPFilter

/-- Unfolding equation for `Order.meetSubfitPFilter`. -/
theorem meetSubfitPFilter_def (L : Type*) [DistribLattice L] [OrderTop L] :
    meetSubfitPFilter L = (isPFilter_isMeetSubfitElem L).toPFilter := rfl

@[simp, norm_cast] theorem coe_meetSubfitPFilter (L : Type*) [DistribLattice L] [OrderTop L] :
    (meetSubfitPFilter L : Set L) = {a : L | IsMeetSubfitElem a} := rfl

@[simp, grind =] theorem mem_meetSubfitPFilter_iff {L : Type*} [DistribLattice L] [OrderTop L]
    {x : L} :
    x ∈ meetSubfitPFilter L ↔ IsMeetSubfitElem x := Iff.rfl

/-- In any finite distributive join-semilattice `A` with bottom element `⊥`, the join-subfit
elements form an order ideal. -/
theorem isIdeal_isJoinSubfitElem_of_finite (A : Type*) [SemilatticeSup A] [OrderBot A] [Finite A]
    [IsDistribSup A] : Order.IsIdeal {a : A | IsJoinSubfitElem a} :=
  @isIdeal_isJoinSubfitElem A (distribLatticeOfFiniteIsDistribSup A) ‹OrderBot A›
end SubfitElemCalculus

/-! ### Six-element non-distributive lattice counterexample -/

section NonDistribCounterexample
/-- Six-element non-distributive bounded lattice `M = {bot, elemT, elemS, elemA, elemB, top}` with
strict chains `bot < elemT < elemS < top`, `bot < elemA < top`, and `bot < elemB < top` and
pairwise incomparable `{elemA}`, `{elemB}`, `{elemT, elemS}`. -/
inductive NonDistribSixElem
  /-- Least element `0`. -/
  | bot
  /-- Lower chain element `t`. -/
  | elemT
  /-- Upper chain element `s` (`t < s`). -/
  | elemS
  /-- First incomparable atom-coatom `a`. -/
  | elemA
  /-- Second incomparable atom-coatom `b`. -/
  | elemB
  /-- Greatest element `1`. -/
  | top
  deriving DecidableEq

namespace NonDistribSixElem

/-- Finite enumeration of `Order.NonDistribSixElem`. -/
instance instFintype : Fintype NonDistribSixElem where
  elems := {.bot, .elemT, .elemS, .elemA, .elemB, .top}
  complete x := by cases x <;> decide

/-- `Order.NonDistribSixElem` is nontrivial. -/
instance instNontrivial : Nontrivial NonDistribSixElem := ⟨⟨.bot, .top, by decide⟩⟩

/-- Boolean decision function for the partial order on `Order.NonDistribSixElem`. -/
def leBool : NonDistribSixElem → NonDistribSixElem → Bool
  | .bot, _ | _, .top | .elemT, .elemT | .elemT, .elemS
  | .elemS, .elemS | .elemA, .elemA | .elemB, .elemB => true
  | _, _ => false

/-- Unfolding equation for `Order.NonDistribSixElem.leBool`. -/
theorem leBool_def (x y : NonDistribSixElem) :
    leBool x y =
      match x, y with
      | .bot, _ | _, .top | .elemT, .elemT | .elemT, .elemS
      | .elemS, .elemS | .elemA, .elemA | .elemB, .elemB => true
      | _, _ => false := rfl

/-- Binary join operation on `Order.NonDistribSixElem`. -/
def supOp : NonDistribSixElem → NonDistribSixElem → NonDistribSixElem
  | .bot, z | z, .bot => z
  | .top, _ | _, .top => .top
  | .elemT, .elemT => .elemT
  | .elemT, .elemS | .elemS, .elemT | .elemS, .elemS => .elemS
  | .elemA, .elemA => .elemA
  | .elemB, .elemB => .elemB
  | _, _ => .top

/-- Unfolding equation for `Order.NonDistribSixElem.supOp`. -/
theorem supOp_def (x y : NonDistribSixElem) :
    supOp x y =
      match x, y with
      | .bot, z | z, .bot => z
      | .top, _ | _, .top => .top
      | .elemT, .elemT => .elemT
      | .elemT, .elemS | .elemS, .elemT | .elemS, .elemS => .elemS
      | .elemA, .elemA => .elemA
      | .elemB, .elemB => .elemB
      | _, _ => .top := rfl

/-- Binary meet operation on `Order.NonDistribSixElem`. -/
def infOp : NonDistribSixElem → NonDistribSixElem → NonDistribSixElem
  | .top, z | z, .top => z
  | .bot, _ | _, .bot => .bot
  | .elemS, .elemS => .elemS
  | .elemT, .elemS | .elemS, .elemT | .elemT, .elemT => .elemT
  | .elemA, .elemA => .elemA
  | .elemB, .elemB => .elemB
  | _, _ => .bot

/-- Unfolding equation for `Order.NonDistribSixElem.infOp`. -/
theorem infOp_def (x y : NonDistribSixElem) :
    infOp x y =
      match x, y with
      | .top, z | z, .top => z
      | .bot, _ | _, .bot => .bot
      | .elemS, .elemS => .elemS
      | .elemT, .elemS | .elemS, .elemT | .elemT, .elemT => .elemT
      | .elemA, .elemA => .elemA
      | .elemB, .elemB => .elemB
      | _, _ => .bot := rfl

/-- Lattice structure on `Order.NonDistribSixElem`. -/
instance instLattice : Lattice NonDistribSixElem where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> intro h₁ h₂ <;>
      first | rfl | exact False.elim (Bool.false_ne_true h₁) |
        exact False.elim (Bool.false_ne_true h₂)
  le_antisymm x y := by
    cases x <;> cases y <;> intro h₁ h₂ <;>
      first | rfl | exact False.elim (Bool.false_ne_true h₁) |
        exact False.elim (Bool.false_ne_true h₂)
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> rfl
  le_sup_right x y := by cases x <;> cases y <;> rfl
  sup_le x y z := by
    cases x <;> cases y <;> cases z <;> intro h₁ h₂ <;>
      first | rfl | exact False.elim (Bool.false_ne_true h₁) |
        exact False.elim (Bool.false_ne_true h₂)
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> rfl
  inf_le_right x y := by cases x <;> cases y <;> rfl
  le_inf x y z := by
    cases x <;> cases y <;> cases z <;> intro h₁ h₂ <;>
      first | rfl | exact False.elim (Bool.false_ne_true h₁) |
        exact False.elim (Bool.false_ne_true h₂)

/-- Decidable `≤` relation on `Order.NonDistribSixElem`. -/
instance instDecidableLE : DecidableRel (· ≤ · : NonDistribSixElem → NonDistribSixElem → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `Order.NonDistribSixElem` with bottom `.bot` and top `.top`. -/
instance instBoundedOrder : BoundedOrder NonDistribSixElem where
  top := .top
  le_top x := by cases x <;> rfl
  bot := .bot
  bot_le x := by cases x <;> rfl

@[simp, grind =] theorem elemA_sup_elemB :
    (elemA : NonDistribSixElem) ⊔ elemB = top := rfl

end NonDistribSixElem

/-- `Order.NonDistribSixElem` is not a distributive join-semilattice. -/
theorem not_isDistribSup_nonDistribSixElem : ¬ IsDistribSup NonDistribSixElem := by
  intro h
  have hle : NonDistribSixElem.elemS ≤ NonDistribSixElem.elemT ⊔ NonDistribSixElem.elemA := by
    decide
  obtain ⟨x, y, hx, hy, heq⟩ := IsDistribSup.exists_sup_eq_of_le_sup hle
  revert hx hy heq
  cases x <;> cases y <;> decide

/-- `Order.NonDistribSixElem` is not a distributive meet-semilattice. -/
theorem not_isDistribInf_nonDistribSixElem : ¬ IsDistribInf NonDistribSixElem := by
  rw [← isDistribSup_iff_isDistribInf]
  exact not_isDistribSup_nonDistribSixElem

private lemma isJoinSubfitElem_of_atom_nonDistribSixElem {e : NonDistribSixElem}
    (he : ∀ u : NonDistribSixElem, u ≤ e → u = .bot ∨ u = e) (hne : e ≠ .bot) :
    IsJoinSubfitElem e := by
  rw [isJoinSubfitElem_iff_forall_le]
  intro u v hu hv hab
  rcases he u hu with rfl | rfl
  · exact bot_le
  · rcases he v hv with rfl | hve
    · have hbot : NonDistribSixElem.bot ⊔ NonDistribSixElem.bot = .bot := rfl
      exact False.elim (hne (hbot ▸ (hab .bot bot_le (sup_bot_eq u)).symm))
    · exact hve.symm.le

/-- `NonDistribSixElem.elemA` is a join-subfit element of `Order.NonDistribSixElem`. -/
theorem isJoinSubfitElem_elemA : IsJoinSubfitElem NonDistribSixElem.elemA :=
  isJoinSubfitElem_of_atom_nonDistribSixElem (fun u ↦ by cases u <;> decide) (by decide)

/-- `NonDistribSixElem.elemB` is a join-subfit element of `Order.NonDistribSixElem`. -/
theorem isJoinSubfitElem_elemB : IsJoinSubfitElem NonDistribSixElem.elemB :=
  isJoinSubfitElem_of_atom_nonDistribSixElem (fun u ↦ by cases u <;> decide) (by decide)

/-- `Order.NonDistribSixElem` is not globally join-subfit (`elemS` and `elemT` join to `⊤` with the
same complements `{elemA, elemB, top}`). -/
theorem not_isJoinSubfit_nonDistribSixElem : ¬ IsJoinSubfit NonDistribSixElem := by
  intro h
  have hle : NonDistribSixElem.elemS ≤ NonDistribSixElem.elemT :=
    IsJoinSubfit.le_of_forall_sup_eq_top fun c hc ↦ by
      cases c <;> first | exact absurd hc (by decide) | decide
  exact absurd hle (by decide)

/-- Sharpness of distributivity in `Order.IsJoinSubfitElem.sup`: in `Order.NonDistribSixElem`, both
`elemA` and `elemB` are join-subfit elements, whereas their binary join `elemA ⊔ elemB = top` is
not join-subfit. -/
theorem not_isJoinSubfitElem_elemA_sup_elemB :
    ¬ IsJoinSubfitElem (NonDistribSixElem.elemA ⊔ NonDistribSixElem.elemB) := by
  rw [NonDistribSixElem.elemA_sup_elemB]
  change ¬ IsJoinSubfitElem (⊤ : NonDistribSixElem)
  rw [isJoinSubfitElem_top_iff]
  exact not_isJoinSubfit_nonDistribSixElem
end NonDistribCounterexample

/-! ### Ideal frames, spatiality, and the Grätzer–Stone representation -/

namespace Ideal
section SemilatticeSupOrderBot
variable {A : Type*} [SemilatticeSup A] [OrderBot A]

private def idealSpanUnionOfSemilatticeSup (𝒮 : Set (Order.Ideal A)) : Order.Ideal A where
  carrier := {x : A | ∃ s : Finset A, (∀ a ∈ s, ∃ I ∈ 𝒮, a ∈ I) ∧ x ≤ s.sup id}
  lower' := by
    rintro x y hyx ⟨s, hs, hxs⟩
    exact ⟨s, hs, hyx.trans hxs⟩
  nonempty' := ⟨⊥, ∅, by simp, by simp⟩
  directed' := by
    classical
    rintro x ⟨s₁, hs₁, hx⟩ y ⟨s₂, hs₂, hy⟩
    refine ⟨x ⊔ y, ⟨s₁ ∪ s₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (hs₁ a) (hs₂ a)
    · rw [Finset.sup_union]
      exact sup_le_sup hx hy

private lemma sSup_eq_idealSpanUnionOfSemilatticeSup (𝒮 : Set (Order.Ideal A)) :
    sSup 𝒮 = idealSpanUnionOfSemilatticeSup 𝒮 := by
  refine le_antisymm (sSup_le fun I hI x hx ↦ ⟨{x}, ?_, by simp⟩) ?_
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨I, hI, hx⟩
  · rintro x ⟨s, hs, hxs⟩
    have hmem : s.sup id ∈ sSup 𝒮 := by
      rw [Order.Ideal.finsetSup_mem_iff]
      intro a ha
      obtain ⟨I, hI, haI⟩ := hs a ha
      exact le_sSup hI haI
    exact (sSup 𝒮).lower hxs hmem

/-- Every order ideal `I` of a join-semilattice `A` with `⊥` is the supremum of the principal
ideals of its elements. -/
theorem eq_biSup_principal (I : Order.Ideal A) :
    I = ⨆ a ∈ I, Order.Ideal.principal a :=
  le_antisymm
    (fun x hx ↦
      le_iSup₂ (f := fun (a : A) (_ : a ∈ I) ↦ Order.Ideal.principal a)
        x hx Order.Ideal.mem_principal_self)
    (iSup₂_le fun _ ha ↦ Order.Ideal.principal_le_iff.mpr ha)

/-- Frame distributivity law on `Order.Ideal A` for a distributive join-semilattice `A` with `⊥`. -/
theorem inf_sSup_eq_of_isDistribSup [IsDistribSup A] (I : Order.Ideal A)
    (S : Set (Order.Ideal A)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun J hJ ↦ inf_le_inf_left I (le_sSup hJ))
  rcases hx with ⟨hxI, hxS⟩
  rw [sSup_eq_idealSpanUnionOfSemilatticeSup] at hxS
  obtain ⟨s, hs, hxs⟩ := hxS
  obtain ⟨g, hg, rfl⟩ := Order.exists_finset_le_and_sup_eq_of_le_finsetSup hxs
  change s.sup g ∈ ⨆ J ∈ S, I ⊓ J
  rw [Order.Ideal.finsetSup_mem_iff]
  intro a ha
  obtain ⟨J, hJS, haJ⟩ := hs a ha
  have hgaI : g a ∈ I := I.lower (Finset.le_sup (f := g) ha) hxI
  have hgaJ : g a ∈ J := J.lower (hg a ha) haJ
  exact le_biSup (fun K ↦ I ⊓ K) hJS ⟨hgaI, hgaJ⟩

/-- For any distributive join-semilattice `A` with `⊥`, `Order.Ideal A` is a frame (whose
data fields agree definitionally with `Order.Ideal.instFrame` when `A` is a bounded distributive
lattice). -/
instance instFrameOfIsDistribSup [IsDistribSup A] : Order.Frame (Order.Ideal A) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun I S ↦ (inf_sSup_eq_of_isDistribSup I S).le }

private def sUnionDirectedIdeal {𝒮 : Set (Order.Ideal A)} (hne : 𝒮.Nonempty)
    (hdir : DirectedOn (· ≤ ·) 𝒮) : Order.Ideal A where
  carrier := ⋃ I ∈ 𝒮, (I : Set A)
  lower' := by
    rintro x y hyx hx
    rcases Set.mem_iUnion₂.mp hx with ⟨I, hI, hxI⟩
    exact Set.mem_iUnion₂.mpr ⟨I, hI, I.lower hyx hxI⟩
  nonempty' := let ⟨I, hI⟩ := hne; ⟨⊥, Set.mem_iUnion₂.mpr ⟨I, hI, I.bot_mem⟩⟩
  directed' := by
    rintro x hx y hy
    rcases Set.mem_iUnion₂.mp hx with ⟨I₁, hI₁, hx₁⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨I₂, hI₂, hy₂⟩
    obtain ⟨I, hI, h₁, h₂⟩ := hdir I₁ hI₁ I₂ hI₂
    exact ⟨x ⊔ y, Set.mem_iUnion₂.mpr ⟨I, hI, I.sup_mem (h₁ hx₁) (h₂ hy₂)⟩,
      le_sup_left, le_sup_right⟩

/-- Every principal ideal `Order.Ideal.principal a` in `Order.Ideal A` is a compact element. -/
theorem isCompactElement_principal_of_isDistribSup (a : A) :
    IsCompactElement (Order.Ideal.principal a) := by
  intro 𝒮 U hne hdir hlub haU
  have hle : U ≤ sUnionDirectedIdeal hne hdir :=
    hlub.2 fun I hI _ hx ↦ Set.mem_iUnion₂.mpr ⟨I, hI, hx⟩
  have ha_mem : a ∈ (sUnionDirectedIdeal hne hdir : Set A) :=
    hle (Order.Ideal.principal_le_iff.mp haU)
  rcases Set.mem_iUnion₂.mp ha_mem with ⟨I, hI, haI⟩
  exact ⟨I, hI, Order.Ideal.principal_le_iff.mpr haI⟩

/-- An ideal `I : Order.Ideal A` is a compact element if and only if `I` is principal. -/
theorem isCompactElement_iff_exists_principal_of_isDistribSup {I : Order.Ideal A} :
    IsCompactElement I ↔ ∃ a : A, I = Order.Ideal.principal a := by
  refine ⟨fun hI ↦ ?_, ?_⟩
  · let 𝒟 : Set (Order.Ideal A) := {Order.Ideal.principal a | a ∈ I}
    have hne : 𝒟.Nonempty := ⟨Order.Ideal.principal ⊥, ⊥, I.bot_mem, rfl⟩
    have hdir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
      exact ⟨Order.Ideal.principal (a₁ ⊔ a₂), ⟨a₁ ⊔ a₂, I.sup_mem ha₁ ha₂, rfl⟩,
        by simp [le_sup_left], by simp [le_sup_right]⟩
    have hsup : I ≤ sSup 𝒟 := fun x hx ↦
      le_sSup (s := 𝒟) ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self
    obtain ⟨_, ⟨a, haI, rfl⟩, hIJ⟩ := hI 𝒟 (sSup 𝒟) hne hdir (isLUB_sSup 𝒟) hsup
    exact ⟨a, le_antisymm hIJ (Order.Ideal.principal_le_iff.mpr haI)⟩
  · rintro ⟨a, rfl⟩
    exact isCompactElement_principal_of_isDistribSup a

/-- For any join-semilattice `A` with `⊥`, `Order.Ideal A` is compactly generated (algebraic). -/
private instance instIsCompactlyGenerated : IsCompactlyGenerated (Order.Ideal A) where
  exists_isLUB I :=
    ⟨{Order.Ideal.principal a | a ∈ I},
      by rintro _ ⟨a, _, rfl⟩; exact isCompactElement_principal_of_isDistribSup a,
      ⟨by rintro _ ⟨a, ha, rfl⟩; exact Order.Ideal.principal_le_iff.mpr ha,
        fun J hJ x hx ↦ hJ ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self⟩⟩

/-- Algebraic (compactly generated) property of `Order.Ideal A`. -/
theorem isCompactlyGenerated_of_isDistribSup : IsCompactlyGenerated (Order.Ideal A) :=
  inferInstance

variable (A) in
/-- Order isomorphism between a join-semilattice `A` with `⊥` and the compact elements
`Order.CompactElements (Order.Ideal A)` of its ideal lattice, sending `a ↦ ↓a`. -/
noncomputable def principalOrderIsoCompactOfIsDistribSup :
    A ≃o CompactElements (Order.Ideal A) where
  toFun a := .ofIsCompactElement (Order.Ideal.principal a)
    (isCompactElement_principal_of_isDistribSup a)
  invFun I := (isCompactElement_iff_exists_principal_of_isDistribSup.mp I.isCompactElement).choose
  left_inv a := by
    have hc : Order.Ideal.principal a = Order.Ideal.principal
        (isCompactElement_iff_exists_principal_of_isDistribSup.mp
          (isCompactElement_principal_of_isDistribSup a)).choose :=
      (isCompactElement_iff_exists_principal_of_isDistribSup.mp
        (isCompactElement_principal_of_isDistribSup a)).choose_spec
    exact le_antisymm
      (Order.Ideal.mem_principal.mp (hc.symm ▸ Order.Ideal.mem_principal_self))
      (Order.Ideal.mem_principal.mp (hc ▸ Order.Ideal.mem_principal_self))
  right_inv I := CompactElements.ext <| by
    rw [CompactElements.coe_ofIsCompactElement]
    exact
      (isCompactElement_iff_exists_principal_of_isDistribSup.mp I.isCompactElement).choose_spec.symm
  map_rel_iff' {a b} := by
    change (CompactElements.ofIsCompactElement (Order.Ideal.principal a) _ :
        CompactElements (Order.Ideal A)) ≤
      CompactElements.ofIsCompactElement (Order.Ideal.principal b) _ ↔ a ≤ b
    rw [← CompactElements.coe_le_coe, CompactElements.coe_ofIsCompactElement,
      CompactElements.coe_ofIsCompactElement, Order.Ideal.principal_le_iff,
      Order.Ideal.mem_principal]

/-- Unfolding equation for `Order.Ideal.principalOrderIsoCompactOfIsDistribSup`. -/
theorem principalOrderIsoCompactOfIsDistribSup_def :
    ⇑(principalOrderIsoCompactOfIsDistribSup A) =
      fun a : A ↦ CompactElements.ofIsCompactElement (Order.Ideal.principal a)
        (isCompactElement_principal_of_isDistribSup a) := rfl

@[simp, norm_cast, grind =] theorem coe_principalOrderIsoCompactOfIsDistribSup_apply (a : A) :
    ((principalOrderIsoCompactOfIsDistribSup A a :
        CompactElements (Order.Ideal A)) : Order.Ideal A) =
      Order.Ideal.principal a := rfl

@[simp, grind =] theorem principal_principalOrderIsoCompactOfIsDistribSup_symm_apply
    (I : CompactElements (Order.Ideal A)) :
    Order.Ideal.principal ((principalOrderIsoCompactOfIsDistribSup A).symm I) =
      (I : Order.Ideal A) :=
  (isCompactElement_iff_exists_principal_of_isDistribSup.mp I.isCompactElement).choose_spec.symm

/-- Zorn meet-prime separation: in `Order.Ideal A` over a distributive join-semilattice `A` with
`⊥`, if `a ∉ I`, there exists a meet-prime ideal `P : Order.Ideal A` (`InfPrime P`) such that
`I ≤ P` and `a ∉ P`. -/
theorem exists_infPrime_ge_and_notMem [IsDistribSup A] (I : Order.Ideal A) {a : A} (ha : a ∉ I) :
    ∃ P : Order.Ideal A, InfPrime P ∧ I ≤ P ∧ a ∉ P := by
  let 𝒮 : Set (Order.Ideal A) := {K : Order.Ideal A | I ≤ K ∧ a ∉ K}
  obtain ⟨P, hPmax⟩ := zorn_le₀ 𝒮 fun c hc_sub hc_chain ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
    · exact ⟨I, ⟨le_rfl, ha⟩, by simp⟩
    · let U := sUnionDirectedIdeal ⟨K₀, hK₀⟩ hc_chain.directedOn
      have hIU : I ≤ U :=
        (hc_sub hK₀).1.trans fun z hz ↦ Set.mem_iUnion₂.mpr ⟨K₀, hK₀, hz⟩
      have haU : a ∉ U := fun ha_mem ↦ by
        rcases Set.mem_iUnion₂.mp ha_mem with ⟨K, hKc, haK⟩
        exact (hc_sub hKc).2 haK
      exact ⟨U, ⟨hIU, haU⟩, fun K hKc z hz ↦ Set.mem_iUnion₂.mpr ⟨K, hKc, hz⟩⟩
  rcases hPmax.prop with ⟨hIP, haP⟩
  refine ⟨P, ⟨?_, fun K₁ K₂ hK12 ↦ ?_⟩, hIP, haP⟩
  · intro hmax
    exact haP (hmax le_top (Set.mem_univ a))
  · by_contra! hnot
    rcases hnot with ⟨hK₁, hK₂⟩
    have ha₁ : a ∈ P ⊔ K₁ := by
      by_contra ha₁'
      have heq : P = P ⊔ K₁ :=
        hPmax.eq_of_le (y := P ⊔ K₁) ⟨hIP.trans le_sup_left, ha₁'⟩ le_sup_left
      exact hK₁ (le_sup_right.trans_eq heq.symm)
    have ha₂ : a ∈ P ⊔ K₂ := by
      by_contra ha₂'
      have heq : P = P ⊔ K₂ :=
        hPmax.eq_of_le (y := P ⊔ K₂) ⟨hIP.trans le_sup_left, ha₂'⟩ le_sup_left
      exact hK₂ (le_sup_right.trans_eq heq.symm)
    have ha_inter : a ∈ (P ⊔ K₁) ⊓ (P ⊔ K₂) := ⟨ha₁, ha₂⟩
    rw [← sup_inf_left] at ha_inter
    have hleP : P ⊔ (K₁ ⊓ K₂) ≤ P := sup_le le_rfl hK12
    exact haP (hleP ha_inter)

/-- Meet-prime ideal separation of non-comparable ideals `¬ J ≤ I` in `Order.Ideal A`. -/
theorem exists_infPrime_of_not_le [IsDistribSup A] {J I : Order.Ideal A} (hJI : ¬ J ≤ I) :
    ∃ P : Order.Ideal A, InfPrime P ∧ I ≤ P ∧ ¬ J ≤ P := by
  rw [← Order.Ideal.coe_subset_coe, Set.not_subset] at hJI
  obtain ⟨a, haJ, haI⟩ := hJI
  obtain ⟨P, hP, hIP, haP⟩ := exists_infPrime_ge_and_notMem I haI
  exact ⟨P, hP, hIP, fun hJP ↦ haP (hJP haJ)⟩

/-- For any distributive join-semilattice `A` with `⊥`, the ideal frame `Order.Ideal A` is
spatial. -/
instance instIsSpatialOfIsDistribSup [IsDistribSup A] : Order.IsSpatial (Order.Ideal A) where
  exists_pt_of_not_le {_ _} hnot := by
    obtain ⟨P, hP, hIP, hJP⟩ := exists_infPrime_of_not_le hnot
    exact ⟨Locale.PT.ofInfPrime hP, hJP, Classical.not_not.mpr hIP⟩

/-- For any distributive join-semilattice `A` with `⊥`, `Order.Ideal A` is a Yosida frame if and
only if `A` is ideally subfit. -/
@[grind =] theorem isYosidaFrame_iff_isIdeallySubfit_of_isDistribSup [IsDistribSup A] :
    IsYosidaFrame (Order.Ideal A) ↔ IsIdeallySubfit A := by
  rw [isYosidaFrame_iff]
  exact ⟨fun h ↦
      (PaperLib.OrderIso.isIdeallySubfit_iff (principalOrderIsoCompactOfIsDistribSup A)).mpr h.2,
    fun h ↦ ⟨inferInstance,
      (PaperLib.OrderIso.isIdeallySubfit_iff (principalOrderIsoCompactOfIsDistribSup A)).mp h⟩⟩
end SemilatticeSupOrderBot

section BoundedDistribSemilattice
variable {A : Type*} [SemilatticeSup A] [BoundedOrder A]

/-- In a bounded join-semilattice `A`, the top ideal `⊤ : Order.Ideal A` is compact. -/
theorem isCompactElement_top_of_boundedOrder : IsCompactElement (⊤ : Order.Ideal A) := by
  rw [← Order.Ideal.principal_top (P := A)]
  exact isCompactElement_principal_of_isDistribSup ⊤

/-- For any bounded distributive join-semilattice `A`, `Order.Ideal A` is a Yosida frame if and
only if `A` is join-subfit. -/
@[grind =] theorem isYosidaFrame_iff_isJoinSubfit_of_isDistribSup [IsDistribSup A] :
    IsYosidaFrame (Order.Ideal A) ↔ IsJoinSubfit A := by
  rw [isYosidaFrame_iff_isIdeallySubfit_of_isDistribSup, isIdeallySubfit_iff_isJoinSubfit]
end BoundedDistribSemilattice
end Ideal

section GratzerStoneRepresentation
/-- Three-way Yosida equivalence bridge: for a bounded distributive join-semilattice `A`, `A` is
join-subfit if and only if `Order.Ideal A` is a Yosida frame (and by
`PaperLib.Order.isIdeallySubfit_iff_isJoinSubfit`, if and only if `A` is ideally subfit). -/
theorem isJoinSubfit_iff_isYosidaFrame_ideal {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    [IsDistribSup A] :
    IsJoinSubfit A ↔ IsYosidaFrame (Order.Ideal A) :=
  Ideal.isYosidaFrame_iff_isJoinSubfit_of_isDistribSup.symm

/-- The Grätzer–Stone localic point space `pt(Idl(A))` of a join-semilattice `A` with bottom
element `⊥`, defined as `Locale.PT (Order.Ideal A)`. -/
abbrev GratzerStoneSpace (A : Type*) [SemilatticeSup A] [OrderBot A] : Type _ :=
  Locale.PT (Order.Ideal A)

/-- Unfolding equation for `Order.GratzerStoneSpace`. -/
theorem gratzerStoneSpace_def (A : Type*) [SemilatticeSup A] [OrderBot A] :
    GratzerStoneSpace A = Locale.PT (Order.Ideal A) := rfl

/-- The Grätzer–Stone space `Order.GratzerStoneSpace A` is a `T₀` space. -/
theorem gratzerStoneSpace_t0Space (A : Type*) [SemilatticeSup A] [OrderBot A] :
    T0Space (GratzerStoneSpace A) :=
  inferInstance

/-- The Grätzer–Stone space `Order.GratzerStoneSpace A` is quasi-sober (hence sober). -/
theorem gratzerStoneSpace_quasiSober (A : Type*) [SemilatticeSup A] [OrderBot A] :
    QuasiSober (GratzerStoneSpace A) :=
  inferInstance

/-- Order isomorphism identifying `Order.CompactElements (TopologicalSpace.Opens X)` with
`TopologicalSpace.CompactOpens X` on any topological space `X`. -/
def compactElementsOpensOrderIso (X : Type*) [TopologicalSpace X] :
    CompactElements (TopologicalSpace.Opens X) ≃o TopologicalSpace.CompactOpens X where
  toFun U := ⟨⟨(U : TopologicalSpace.Opens X),
    (TopologicalSpace.Opens.isCompactElement_iff _).mp U.isCompactElement⟩,
    (U : TopologicalSpace.Opens X).isOpen⟩
  invFun K := CompactElements.ofIsCompactElement K.toOpens
    ((TopologicalSpace.Opens.isCompactElement_iff K.toOpens).mpr K.isCompact)
  left_inv _ := CompactElements.ext (TopologicalSpace.Opens.ext rfl)
  right_inv _ := TopologicalSpace.CompactOpens.ext rfl
  map_rel_iff' := Iff.rfl

/-- Unfolding equation for `Order.compactElementsOpensOrderIso`. -/
theorem compactElementsOpensOrderIso_def (X : Type*) [TopologicalSpace X]
    (U : CompactElements (TopologicalSpace.Opens X)) :
    ((compactElementsOpensOrderIso X U : TopologicalSpace.CompactOpens X) : Set X) =
      ((U : TopologicalSpace.Opens X) : Set X) := rfl

@[simp] theorem coe_compactElementsOpensOrderIso_apply {X : Type*} [TopologicalSpace X]
    (U : CompactElements (TopologicalSpace.Opens X)) :
    ((compactElementsOpensOrderIso X U : TopologicalSpace.CompactOpens X) : Set X) =
      ((U : TopologicalSpace.Opens X) : Set X) := rfl

private lemma isCompact_spatialOpen_principal {A : Type*} [SemilatticeSup A] [OrderBot A]
    [IsDistribSup A] (a : A) :
    IsCompact
      ((Locale.spatialOpenHom (Order.Ideal A) (Order.Ideal.principal a) :
          TopologicalSpace.Opens (GratzerStoneSpace A)) :
        Set (GratzerStoneSpace A)) := by
  rw [← TopologicalSpace.Opens.isCompactElement_iff]
  have hcomp : IsCompactElement
      (Locale.spatialOpenOrderIso (Order.Ideal A) (Order.Ideal.principal a)) :=
    PaperLib.IsCompactElement.map_orderIso
      (Ideal.isCompactElement_principal_of_isDistribSup a)
      (Locale.spatialOpenOrderIso (Order.Ideal A))
  exact hcomp

/-- For any distributive join-semilattice `A` with `⊥`, the Grätzer–Stone space
`Order.GratzerStoneSpace A` is prespectral (compact open subsets form a topological basis). -/
instance instPrespectralSpaceGratzerStoneSpace {A : Type*} [SemilatticeSup A] [OrderBot A]
    [IsDistribSup A] : PrespectralSpace (GratzerStoneSpace A) where
  isTopologicalBasis :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hU ↦ hU.1) fun ξ W hξW hW ↦ by
        obtain ⟨I, hI⟩ := Locale.spatialOpenHom_surjective (L := Order.Ideal A) ⟨W, hW⟩
        have hξI : ξ I := by
          have hmem : ξ ∈ (⟨W, hW⟩ : TopologicalSpace.Opens (GratzerStoneSpace A)) := hξW
          rw [← hI] at hmem
          exact hmem
        let 𝒟 : Set (Order.Ideal A) := {Order.Ideal.principal a | a ∈ I}
        have hsup : I = sSup 𝒟 := by
          refine le_antisymm
            (fun x hx ↦ le_sSup (s := 𝒟) ⟨x, hx, rfl⟩ Order.Ideal.mem_principal_self)
            (sSup_le ?_)
          rintro _ ⟨a, haI, rfl⟩
          exact Order.Ideal.principal_le_iff.mpr haI
        have hξ_sup : ξ (sSup 𝒟) := hsup ▸ hξI
        rw [map_sSup, sSup_Prop_eq] at hξ_sup
        rcases hξ_sup with ⟨_, ⟨J, ⟨a, haI, rfl⟩, hJ⟩, htrue⟩
        have hξa : ξ (Order.Ideal.principal a) := hJ.symm ▸ htrue
        let Ua := Locale.spatialOpenHom (Order.Ideal A) (Order.Ideal.principal a)
        refine ⟨(Ua : Set (GratzerStoneSpace A)),
          ⟨Ua.isOpen, isCompact_spatialOpen_principal a⟩, hξa, ?_⟩
        have hle : Ua ≤ ⟨W, hW⟩ :=
          hI ▸ OrderHomClass.mono (Locale.spatialOpenHom (Order.Ideal A))
            (Order.Ideal.principal_le_iff.mpr haI)
        exact hle

/-- Compact open subsets form a topological basis of `Order.GratzerStoneSpace A`. -/
theorem isTopologicalBasis_isCompact_isOpen_gratzerStoneSpace (A : Type*) [SemilatticeSup A]
    [OrderBot A] [IsDistribSup A] :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (GratzerStoneSpace A) | IsOpen U ∧ IsCompact U} :=
  PrespectralSpace.isTopologicalBasis

/-- For any bounded distributive join-semilattice `A`, `Order.GratzerStoneSpace A` is compact. -/
instance instCompactSpaceGratzerStoneSpace {A : Type*} [SemilatticeSup A] [BoundedOrder A]
    [IsDistribSup A] : CompactSpace (GratzerStoneSpace A) := by
  rw [← isCompact_univ_iff]
  have huniv :
      (Set.univ : Set (GratzerStoneSpace A)) =
        ((Locale.spatialOpenHom (Order.Ideal A) (Order.Ideal.principal (⊤ : A)) :
            TopologicalSpace.Opens (GratzerStoneSpace A)) :
          Set (GratzerStoneSpace A)) := by
    rw [Order.Ideal.principal_top, map_top]
    rfl
  rw [huniv]
  exact isCompact_spatialOpen_principal (⊤ : A)

/-- Grätzer–Stone representation: every bounded distributive join-semilattice `A` is
order-isomorphic (hence `(⊔, ⊥, ⊤)`-isomorphic) to the bounded join-semilattice
`TopologicalSpace.CompactOpens (Order.GratzerStoneSpace A)` of compact open subsets of its sober
prespectral point space `Order.GratzerStoneSpace A`, sending `a` to
`{ξ : GratzerStoneSpace A | ξ (Order.Ideal.principal a)}`. -/
noncomputable def gratzerStoneCompactOpensIso (A : Type*) [SemilatticeSup A] [BoundedOrder A]
    [IsDistribSup A] :
    A ≃o TopologicalSpace.CompactOpens (GratzerStoneSpace A) :=
  (Ideal.principalOrderIsoCompactOfIsDistribSup A).trans <|
    (PaperLib.Order.CompactElements.mapOrderIso (Locale.spatialOpenOrderIso (Order.Ideal A))).trans
      (compactElementsOpensOrderIso (GratzerStoneSpace A))

/-- Underlying carrier set of `Order.gratzerStoneCompactOpensIso A a`. -/
theorem gratzerStoneCompactOpensIso_def (A : Type*) [SemilatticeSup A] [BoundedOrder A]
    [IsDistribSup A] (a : A) :
    ((gratzerStoneCompactOpensIso A a :
        TopologicalSpace.CompactOpens (GratzerStoneSpace A)) :
      Set (GratzerStoneSpace A)) =
      {ξ : GratzerStoneSpace A | ξ (Order.Ideal.principal a)} := rfl

@[simp, norm_cast] theorem coe_gratzerStoneCompactOpensIso_apply {A : Type*} [SemilatticeSup A]
    [BoundedOrder A] [IsDistribSup A] (a : A) :
    ((gratzerStoneCompactOpensIso A a :
        TopologicalSpace.CompactOpens (GratzerStoneSpace A)) :
      Set (GratzerStoneSpace A)) =
      {ξ : GratzerStoneSpace A | ξ (Order.Ideal.principal a)} := rfl

@[simp, grind =] theorem mem_gratzerStoneCompactOpensIso_iff {A : Type*} [SemilatticeSup A]
    [BoundedOrder A] [IsDistribSup A] {a : A} {ξ : GratzerStoneSpace A} :
    ξ ∈ gratzerStoneCompactOpensIso A a ↔ ξ (Order.Ideal.principal a) := Iff.rfl

end GratzerStoneRepresentation

end Order
