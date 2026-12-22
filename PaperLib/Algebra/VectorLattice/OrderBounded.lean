module

public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Order-Bounded and Regular Linear Maps

This module (`PaperLib.Algebra.VectorLattice.OrderBounded`) develops order-bounded
(`PaperLib.LinearMap.IsOrderBounded`, `PaperLib.OrderBoundedLinearMap`) and regular
(`PaperLib.LinearMap.IsRegular`) linear maps between ordered modules, proves reduction to upper
bounds on nonnegative order intervals `[0, x]`, establishes additive subgroup, lattice-ordered ring
submodule, and composition closure, proves automatic order-boundedness of arbitrary linear maps
out of finitely supported free modules `I →₀ R`, and constructs the infinite-dimensional Riesz
space `PaperLib.EventuallyConstSeq` of eventually constant real sequences together with the
explicit unbounded, non-regular real linear functional `PaperLib.eventuallyConstTailSum`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.LinearMap.IsOrderBounded`, `PaperLib.LinearMap.orderBoundedAddSubgroup`,
  `PaperLib.LinearMap.orderBoundedSubmodule`: order-bounded `R`-linear maps and their additive
  subgroup and submodule structures.
- `PaperLib.LinearMap.IsRegular`: regular `R`-linear maps as differences of positive linear maps.
- `PaperLib.OrderBoundedLinearMap`, `PaperLib.OrderBoundedLinearMap.ofPositiveLinearMap`,
  `PaperLib.OrderBoundedLinearMap.comp`: bundled order-bounded `R`-linear maps.
- `PaperLib.eventuallyConstSubmodule`, `PaperLib.EventuallyConstSeq`,
  `PaperLib.EventuallyConstSeq.equivProdFinsupp`, `PaperLib.eventuallyConstTailSum`:
  eventually constant real sequences and an unbounded real linear functional.

## Main results

- `PaperLib.LinearMap.isOrderBounded_iff_bddAbove_Icc_zero`,
  `PaperLib.LinearMap.isOrderBounded_finsupp`: positive-cone reduction and automatic
  order-boundedness on `I →₀ R`.
- `PaperLib.LinearMap.IsRegular.isOrderBounded`, `PaperLib.PositiveLinearMap.isOrderBounded`,
  `PaperLib.PositiveLinearMap.isRegular`: inclusion of positive and regular maps in order-bounded
  maps.
- `PaperLib.exists_mem_Icc_eventuallyConstTailSum_eq_nat`,
  `PaperLib.not_isOrderBounded_eventuallyConstTailSum`,
  `PaperLib.not_isRegular_eventuallyConstTailSum`: separation counterexample on
  `PaperLib.EventuallyConstSeq`.

## References

- Charalambos D. Aliprantis and Owen Burkinshaw, *Positive Operators*, Springer Netherlands, 2006,
  DOI: 10.1007/978-1-4020-5008-4, ISBN: 9781402050077.
- Peter Meyer-Nieberg, *Banach Lattices*, Universitext, Springer Berlin Heidelberg, 1991,
  DOI: 10.1007/978-3-642-76724-1, ISBN: 9783540542018.
- Kenneth Goodearl, *Partially Ordered Abelian Groups with Interpolation*, Mathematical Surveys and
  Monographs, American Mathematical Society, 2010, DOI: 10.1090/surv/020, ISBN: 9780821849804.
* Eduard Emelyanov, Svetlana Gorokhova, *On automatic continuity of operators from ordered to
  topological vector spaces*, arXiv:2601.00283 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Order-Bounded and Regular Linear Maps -/

namespace LinearMap

section OrderBoundedPreorder
variable {R E F G : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommMonoid F] [Preorder F] [Module R F] [AddCommMonoid G] [Preorder G] [Module R G]

/-- An `R`-linear map `T : E →ₗ[R] F` between preordered `R`-modules is *order-bounded* if every
order interval `[a, b]` (`a ≤ b`) maps to a subset of `F` bounded both below and above. -/
def IsOrderBounded (T : E →ₗ[R] F) : Prop :=
  ∀ ⦃a b : E⦄, a ≤ b → BddBelow (T '' Set.Icc a b) ∧ BddAbove (T '' Set.Icc a b)

/-- Characterization unfolding `PaperLib.LinearMap.IsOrderBounded`. -/
@[grind =] lemma isOrderBounded_iff {T : E →ₗ[R] F} : IsOrderBounded T ↔
    ∀ ⦃a b : E⦄, a ≤ b → BddBelow (T '' Set.Icc a b) ∧ BddAbove (T '' Set.Icc a b) := Iff.rfl

/-- An order-bounded linear map sends `[a, b]` (`a ≤ b`) to a set bounded below in `F`. -/
theorem IsOrderBounded.bddBelow_image_Icc {T : E →ₗ[R] F} (hT : IsOrderBounded T) {a b : E}
    (hab : a ≤ b) : BddBelow (T '' Set.Icc a b) := (hT hab).1

/-- An order-bounded linear map sends `[a, b]` (`a ≤ b`) to a set bounded above in `F`. -/
theorem IsOrderBounded.bddAbove_image_Icc {T : E →ₗ[R] F} (hT : IsOrderBounded T) {a b : E}
    (hab : a ≤ b) : BddAbove (T '' Set.Icc a b) := (hT hab).2

/-- Every monotone `R`-linear map between preordered `R`-modules is order-bounded. -/
theorem IsOrderBounded.of_monotone {T : E →ₗ[R] F} (hT : Monotone T) : IsOrderBounded T :=
  fun a b _ ↦ ⟨⟨T a, by rintro _ ⟨y, hy, rfl⟩; exact hT hy.1⟩,
    ⟨T b, by rintro _ ⟨y, hy, rfl⟩; exact hT hy.2⟩⟩

/-- The identity linear map on a preordered module is order-bounded. -/
theorem isOrderBounded_id : IsOrderBounded (_root_.LinearMap.id : E →ₗ[R] E) :=
  .of_monotone monotone_id

/-- The zero linear map between preordered modules is order-bounded. -/
theorem isOrderBounded_zero : IsOrderBounded (0 : E →ₗ[R] F) := fun _ _ _ ↦
  ⟨⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩, ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩⟩

/-- Order-bounded `R`-linear maps are closed under composition. -/
theorem IsOrderBounded.comp {S : F →ₗ[R] G} {T : E →ₗ[R] F} (hS : IsOrderBounded S)
    (hT : IsOrderBounded T) : IsOrderBounded (S.comp T) := fun a b hab ↦
  let ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := hT hab
  let ⟨⟨l', hl'⟩, ⟨u', hu'⟩⟩ := hS ((hl ⟨a, ⟨le_rfl, hab⟩, rfl⟩).trans (hu ⟨a, ⟨le_rfl, hab⟩, rfl⟩))
  ⟨⟨l', by rintro _ ⟨y, hy, rfl⟩; exact hl' ⟨T y, ⟨hl ⟨y, hy, rfl⟩, hu ⟨y, hy, rfl⟩⟩, rfl⟩⟩,
   ⟨u', by rintro _ ⟨y, hy, rfl⟩; exact hu' ⟨T y, ⟨hl ⟨y, hy, rfl⟩, hu ⟨y, hy, rfl⟩⟩, rfl⟩⟩⟩
end OrderBoundedPreorder

end LinearMap

namespace PositiveLinearMap

section OrderBounded
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [PartialOrder E] [Module R E]
  [AddCommMonoid F] [PartialOrder F] [Module R F]

/-- Every positive `R`-linear map `T : E →ₚ[R] F` is order-bounded. -/
theorem isOrderBounded (T : E →ₚ[R] F) : LinearMap.IsOrderBounded T.toLinearMap :=
  LinearMap.IsOrderBounded.of_monotone (OrderHomClass.mono T)
end OrderBounded

end PositiveLinearMap

namespace LinearMap

section OrderBoundedAddMonoid
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommMonoid F] [Preorder F] [IsOrderedAddMonoid F] [Module R F]

/-- Pointwise sum of two order-bounded `R`-linear maps is order-bounded. -/
theorem IsOrderBounded.add {S T : E →ₗ[R] F} (hS : IsOrderBounded S) (hT : IsOrderBounded T) :
    IsOrderBounded (S + T) := fun _ _ hab ↦
  let ⟨⟨lS, hlS⟩, ⟨uS, huS⟩⟩ := hS hab; let ⟨⟨lT, hlT⟩, ⟨uT, huT⟩⟩ := hT hab
  ⟨⟨lS + lT, by rintro _ ⟨y, hy, rfl⟩; exact add_le_add (hlS ⟨y, hy, rfl⟩) (hlT ⟨y, hy, rfl⟩)⟩,
   ⟨uS + uT, by rintro _ ⟨y, hy, rfl⟩; exact add_le_add (huS ⟨y, hy, rfl⟩) (huT ⟨y, hy, rfl⟩)⟩⟩

/-- Natural-number scalar multiple of an order-bounded `R`-linear map is order-bounded. -/
theorem IsOrderBounded.nsmul {T : E →ₗ[R] F} (n : ℕ) (hT : IsOrderBounded T) :
    IsOrderBounded (n • T) := fun _ _ hab ↦
  let ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := hT hab
  ⟨⟨n • l, by rintro _ ⟨y, hy, rfl⟩; exact nsmul_le_nsmul_right (hl ⟨y, hy, rfl⟩) n⟩,
   ⟨n • u, by rintro _ ⟨y, hy, rfl⟩; exact nsmul_le_nsmul_right (hu ⟨y, hy, rfl⟩) n⟩⟩
end OrderBoundedAddMonoid

section OrderBoundedAddGroupCodomain
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F]

/-- Negation of an order-bounded `R`-linear map into an ordered abelian group is order-bounded. -/
theorem IsOrderBounded.neg {T : E →ₗ[R] F} (hT : IsOrderBounded T) : IsOrderBounded (-T) :=
  fun _ _ hab ↦ let ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := hT hab
    ⟨⟨-u, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hu ⟨y, hy, rfl⟩)⟩,
     ⟨-l, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hl ⟨y, hy, rfl⟩)⟩⟩

/-- Difference of two order-bounded `R`-linear maps into an ordered abelian group is
order-bounded. -/
theorem IsOrderBounded.sub {S T : E →ₗ[R] F} (hS : IsOrderBounded S) (hT : IsOrderBounded T) :
    IsOrderBounded (S - T) := sub_eq_add_neg S T ▸ hS.add hT.neg

/-- Integer scalar multiple of an order-bounded `R`-linear map is order-bounded. -/
theorem IsOrderBounded.zsmul {T : E →ₗ[R] F} (z : ℤ) (hT : IsOrderBounded T) :
    IsOrderBounded (z • T) := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz; simpa only [natCast_zsmul] using hT.nsmul z
  · lift -z to ℕ using (Int.neg_pos_of_neg hz).le with m hm
    rw [show z = -(m : ℤ) by omega, neg_zsmul, natCast_zsmul]; exact (hT.nsmul m).neg

variable (R E F) in
/-- Additive subgroup `𝓛_b(E, F) ≤ (E →ₗ[R] F)` of order-bounded `R`-linear maps into `F`. -/
@[expose] def orderBoundedAddSubgroup : AddSubgroup (E →ₗ[R] F) where
  carrier := {T | IsOrderBounded T}; zero_mem' := isOrderBounded_zero
  add_mem' hS hT := hS.add hT; neg_mem' hT := hT.neg

/-- Underlying carrier set of `PaperLib.LinearMap.orderBoundedAddSubgroup`. -/
lemma orderBoundedAddSubgroup_def :
    (orderBoundedAddSubgroup R E F : Set (E →ₗ[R] F)) = {T | IsOrderBounded T} := rfl

/-- Membership in `orderBoundedAddSubgroup` is equivalent to
`PaperLib.LinearMap.IsOrderBounded`. -/
@[simp, grind =] lemma mem_orderBoundedAddSubgroup {T : E →ₗ[R] F} :
    T ∈ orderBoundedAddSubgroup R E F ↔ IsOrderBounded T := Iff.rfl
end OrderBoundedAddGroupCodomain

section RegularDefs
variable {R E F : Type*} [Semiring R] [AddCommGroup E] [PartialOrder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [Module R F]

/-- An `R`-linear map `T : E →ₗ[R] F` is *regular* if `T = T₁ - T₂` for some positive linear maps
`T₁, T₂ : E →ₚ[R] F`. -/
def IsRegular (T : E →ₗ[R] F) : Prop := ∃ T₁ T₂ : E →ₚ[R] F, T = T₁.toLinearMap - T₂.toLinearMap

/-- Characterization unfolding `PaperLib.LinearMap.IsRegular`. -/
@[grind =] lemma isRegular_iff {T : E →ₗ[R] F} :
    IsRegular T ↔ ∃ T₁ T₂ : E →ₚ[R] F, T = T₁.toLinearMap - T₂.toLinearMap := Iff.rfl

/-- Every regular `R`-linear map into a partially ordered abelian group `F` is order-bounded. -/
theorem IsRegular.isOrderBounded [IsOrderedAddMonoid F] {T : E →ₗ[R] F} (hT : IsRegular T) :
    IsOrderBounded T := by
  obtain ⟨T₁, T₂, rfl⟩ := hT
  exact (PositiveLinearMap.isOrderBounded T₁).sub (PositiveLinearMap.isOrderBounded T₂)
end RegularDefs

end LinearMap

namespace PositiveLinearMap

section Regular
variable {R E F : Type*} [Semiring R] [AddCommGroup E] [PartialOrder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [Module R F]

/-- Every positive `R`-linear map `T : E →ₚ[R] F` is regular (`T = T - 0`). -/
theorem isRegular (T : E →ₚ[R] F) : LinearMap.IsRegular T.toLinearMap :=
  ⟨T, 0, (sub_zero T.toLinearMap).symm⟩
end Regular

end PositiveLinearMap

namespace LinearMap

section PositiveConeReduction
variable {R E F : Type*} [Semiring R] [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module R E] [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F]

/-- **Positive-cone reduction**: `T : E →ₗ[R] F` is order-bounded iff `T '' Set.Icc 0 x` is bounded
above in `F` for every `0 ≤ x` in `E`. -/
theorem isOrderBounded_iff_bddAbove_Icc_zero {T : E →ₗ[R] F} :
    IsOrderBounded T ↔ ∀ ⦃x : E⦄, 0 ≤ x → BddAbove (T '' Set.Icc 0 x) := by
  refine ⟨fun hT x hx ↦ (hT hx).2, fun h a b hab ↦ ?_⟩; obtain ⟨M, hM⟩ := h (sub_nonneg.mpr hab)
  refine ⟨⟨T b - M, ?_⟩, ⟨T a + M, ?_⟩⟩
  · rintro _ ⟨y, ⟨hay, hyb⟩, rfl⟩
    have hle : T (b - y) ≤ M := hM ⟨b - y, ⟨sub_nonneg.mpr hyb, sub_le_sub_left hay b⟩, rfl⟩
    rwa [map_sub, sub_le_comm] at hle
  · rintro _ ⟨y, ⟨hay, hyb⟩, rfl⟩
    have hle : T (y - a) ≤ M := hM ⟨y - a, ⟨sub_nonneg.mpr hay, sub_le_sub_right hyb a⟩, rfl⟩
    exact (show T y = T a + T (y - a) by rw [← map_add, add_sub_cancel]).trans_le
      (add_le_add_right hle (T a))
end PositiveConeReduction

section OrderBoundedSubmodule
variable {R S E F : Type*} [Semiring R] [Ring S] [Lattice S] [IsOrderedRing S]
  [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F] [Module S F]
  [SMulCommClass R S F] [PosSMulMono S F]

/-- Over a lattice-ordered ring `S`, scalar multiplication preserves
`PaperLib.LinearMap.IsOrderBounded`. -/
theorem IsOrderBounded.smul {T : E →ₗ[R] F} (hT : IsOrderBounded T) (s : S) :
    IsOrderBounded (s • T) := by
  intro a b hab; obtain ⟨⟨l, hl⟩, ⟨u, hu⟩⟩ := hT hab
  have hs : ∀ y, (s • T) y = s⁺ • T y - s⁻ • T y := fun y ↦ by
    rw [← sub_smul, posPart_sub_negPart]; rfl
  exact ⟨⟨s⁺ • l - s⁻ • u, by
      rintro _ ⟨y, hy, rfl⟩; exact hs y ▸ sub_le_sub
        (smul_le_smul_of_nonneg_left (hl ⟨y, hy, rfl⟩) (posPart_nonneg s))
        (smul_le_smul_of_nonneg_left (hu ⟨y, hy, rfl⟩) (negPart_nonneg s))⟩,
    ⟨s⁺ • u - s⁻ • l, by
      rintro _ ⟨y, hy, rfl⟩; exact hs y ▸ sub_le_sub
        (smul_le_smul_of_nonneg_left (hu ⟨y, hy, rfl⟩) (posPart_nonneg s))
        (smul_le_smul_of_nonneg_left (hl ⟨y, hy, rfl⟩) (negPart_nonneg s))⟩⟩

variable (R S E F) in
/-- `S`-submodule `𝓛_b(E, F) ≤ (E →ₗ[R] F)` over a lattice-ordered ring `S`. -/
@[expose] def orderBoundedSubmodule : Submodule S (E →ₗ[R] F) where
  carrier := {T | IsOrderBounded T}; zero_mem' := isOrderBounded_zero
  add_mem' hS hT := hS.add hT; smul_mem' s _ hT := hT.smul s

/-- Underlying carrier set of `PaperLib.LinearMap.orderBoundedSubmodule`. -/
lemma orderBoundedSubmodule_def :
    (orderBoundedSubmodule R S E F : Set (E →ₗ[R] F)) = {T | IsOrderBounded T} := rfl

/-- Membership in `PaperLib.LinearMap.orderBoundedSubmodule` is equivalent to
`PaperLib.LinearMap.IsOrderBounded`. -/
@[simp, grind =] lemma mem_orderBoundedSubmodule {T : E →ₗ[R] F} :
    T ∈ orderBoundedSubmodule R S E F ↔ IsOrderBounded T := Iff.rfl
end OrderBoundedSubmodule

section FinsuppBounded
variable {R F I : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module R F] [PosSMulMono R F]

/-- **Automatic order-boundedness on finitely supported free modules**: every `R`-linear map
`T : (I →₀ R) →ₗ[R] F` into a lattice-ordered `R`-module `F` is order-bounded. -/
theorem isOrderBounded_finsupp (T : (I →₀ R) →ₗ[R] F) : IsOrderBounded T := by
  rw [isOrderBounded_iff_bddAbove_Icc_zero]; intro x _
  refine ⟨x.sum fun i r ↦ r • |T (Finsupp.single i 1)|, ?_⟩; rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩
  have hy_supp : y.support ⊆ x.support := fun i hi ↦ by
    rw [Finsupp.mem_support_iff] at hi ⊢
    exact fun hxi ↦ hi (le_antisymm ((hyx i).trans_eq hxi) (hy0 i))
  have hTy : T y = ∑ i ∈ x.support, y i • T (Finsupp.single i 1) := by
    conv_lhs => rw [← Finsupp.sum_single y]
    rw [Finsupp.sum_of_support_subset y hy_supp _ (fun i _ ↦ Finsupp.single_zero i), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finsupp.smul_single_one i (y i), map_smul]
  rw [hTy, Finsupp.sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (smul_le_smul_of_nonneg_left (le_abs_self _) (hy0 i)).trans
    (smul_le_smul_of_nonneg_right (hyx i) (abs_nonneg _))
end FinsuppBounded
end LinearMap

/-! ### Bundled Order-Bounded Linear Maps `𝓛_b(E, F)` -/

/-- Bundled order-bounded `R`-linear maps `𝓛_b(E, F)` between preordered `R`-modules `E` and `F`. -/
structure OrderBoundedLinearMap (R E F : Type*) [Semiring R]
    [AddCommMonoid E] [Preorder E] [Module R E]
    [AddCommMonoid F] [Preorder F] [Module R F] extends E →ₗ[R] F where
  /-- Every order interval `[a, b]` (`a ≤ b`) maps to a bounded-below and bounded-above set. -/
  isOrderBounded' : LinearMap.IsOrderBounded toLinearMap

/-- Underlying `LinearMap` of an `OrderBoundedLinearMap`. -/
add_decl_doc OrderBoundedLinearMap.toLinearMap

namespace OrderBoundedLinearMap
section Basic
variable {R E F G : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommMonoid F] [Preorder F] [Module R F] [AddCommMonoid G] [Preorder G] [Module R G]

/-- Function-like coercion for bundled `OrderBoundedLinearMap`s. -/
instance instFunLike : FunLike (OrderBoundedLinearMap R E F) E F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `OrderBoundedLinearMap R E F` is a `LinearMapClass`. -/
@[expose] instance instLinearMapClass :
    LinearMapClass (OrderBoundedLinearMap R E F) R E F where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul'

/-- Extensionality for bundled `OrderBoundedLinearMap`s by pointwise evaluation. -/
@[ext] theorem ext {S T : OrderBoundedLinearMap R E F} (h : ∀ x, S x = T x) : S = T :=
  DFunLike.ext S T h

/-- The `toFun` field of an `OrderBoundedLinearMap` equals its function coercion. -/
@[simp, grind =] lemma toFun_eq_coe (T : OrderBoundedLinearMap R E F) : T.toFun = T := rfl

/-- Coercion of `T.toLinearMap` to a function agrees with `T`. -/
@[simp, grind =] lemma coe_toLinearMap (T : OrderBoundedLinearMap R E F) : ⇑T.toLinearMap = T := rfl

/-- Function coercion of `OrderBoundedLinearMap.mk T hT` agrees with `T`. -/
@[simp, grind =] lemma coe_mk (T : E →ₗ[R] F) (hT) : ⇑(mk T hT) = T := rfl

/-- Evaluating `OrderBoundedLinearMap.mk T hT` at `x` gives `T x`. -/
@[simp, grind =] lemma mk_apply (T : E →ₗ[R] F) (hT) (x : E) : mk T hT x = T x := rfl

/-- Injectivity of `OrderBoundedLinearMap.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_inj {S T : OrderBoundedLinearMap R E F} :
    S.toLinearMap = T.toLinearMap ↔ S = T :=
  ⟨fun h ↦ ext fun x ↦ DFunLike.congr_fun h x, congr_arg toLinearMap⟩

/-- The underlying `LinearMap` of any bundled `OrderBoundedLinearMap` satisfies
`PaperLib.LinearMap.IsOrderBounded`. -/
theorem isOrderBounded (T : OrderBoundedLinearMap R E F) :
    LinearMap.IsOrderBounded T.toLinearMap :=
  T.isOrderBounded'

/-- Zero bundled order-bounded `R`-linear map. -/
instance instZero : Zero (OrderBoundedLinearMap R E F) :=
  ⟨⟨0, LinearMap.isOrderBounded_zero⟩⟩

/-- Pointwise evaluation of `0 : OrderBoundedLinearMap R E F` at `x` is `0`. -/
instance instIsZeroApply : IsZeroApply (OrderBoundedLinearMap R E F) where

/-- `OrderBoundedLinearMap R E F` is inhabited by `0`. -/
instance instInhabited : Inhabited (OrderBoundedLinearMap R E F) := ⟨0⟩

/-- The underlying linear map of `0 : OrderBoundedLinearMap R E F` is `0`. -/
@[simp, grind =] lemma toLinearMap_zero : (0 : OrderBoundedLinearMap R E F).toLinearMap = 0 := rfl

/-- Composition of bundled order-bounded `R`-linear maps. -/
@[expose] def comp (S : OrderBoundedLinearMap R F G) (T : OrderBoundedLinearMap R E F) :
    OrderBoundedLinearMap R E G :=
  ⟨S.toLinearMap.comp T.toLinearMap, S.isOrderBounded'.comp T.isOrderBounded'⟩

/-- Definitional unfolding of `OrderBoundedLinearMap.comp`. -/
lemma comp_def (S : OrderBoundedLinearMap R F G) (T : OrderBoundedLinearMap R E F) :
    S.comp T = ⟨S.toLinearMap.comp T.toLinearMap, S.isOrderBounded'.comp T.isOrderBounded'⟩ := rfl

/-- Function coercion of `S.comp T` is function composition `S ∘ T`. -/
@[simp, grind =] lemma coe_comp (S : OrderBoundedLinearMap R F G)
    (T : OrderBoundedLinearMap R E F) : ⇑(S.comp T) = S ∘ T := rfl

/-- Evaluating `S.comp T` at `x` gives `S (T x)`. -/
@[simp, grind =] lemma comp_apply (S : OrderBoundedLinearMap R F G)
    (T : OrderBoundedLinearMap R E F) (x : E) : S.comp T x = S (T x) := rfl

/-- The underlying linear map of `S.comp T` is `S.toLinearMap.comp T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_comp (S : OrderBoundedLinearMap R F G)
    (T : OrderBoundedLinearMap R E F) :
    (S.comp T).toLinearMap = S.toLinearMap.comp T.toLinearMap := rfl
end Basic

section OfPositive
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [PartialOrder E] [Module R E]
  [AddCommMonoid F] [PartialOrder F] [Module R F]

/-- Canonical embedding of a bundled `PositiveLinearMap` into `OrderBoundedLinearMap`. -/
@[expose] def ofPositiveLinearMap (T : E →ₚ[R] F) : OrderBoundedLinearMap R E F :=
  ⟨T.toLinearMap, PositiveLinearMap.isOrderBounded T⟩

/-- Definitional unfolding of `OrderBoundedLinearMap.ofPositiveLinearMap`. -/
lemma ofPositiveLinearMap_def (T : E →ₚ[R] F) :
    ofPositiveLinearMap T = ⟨T.toLinearMap, PositiveLinearMap.isOrderBounded T⟩ := rfl

/-- Function coercion of `ofPositiveLinearMap T` agrees with `T`. -/
@[simp, grind =] lemma coe_ofPositiveLinearMap (T : E →ₚ[R] F) : ⇑(ofPositiveLinearMap T) = T := rfl

/-- Evaluating `ofPositiveLinearMap T` at `x` gives `T x`. -/
@[simp, grind =] lemma ofPositiveLinearMap_apply (T : E →ₚ[R] F) (x : E) :
    ofPositiveLinearMap T x = T x := rfl

/-- The underlying linear map of `ofPositiveLinearMap T` is `T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_ofPositiveLinearMap (T : E →ₚ[R] F) :
    (ofPositiveLinearMap T).toLinearMap = T.toLinearMap := rfl
end OfPositive

section AddCommMonoid
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommMonoid F] [Preorder F] [IsOrderedAddMonoid F] [Module R F]

/-- Pointwise addition of bundled order-bounded `R`-linear maps. -/
instance instAdd : Add (OrderBoundedLinearMap R E F) :=
  ⟨fun S T ↦ ⟨S.toLinearMap + T.toLinearMap, S.isOrderBounded'.add T.isOrderBounded'⟩⟩

/-- Pointwise evaluation compatibility for addition on `OrderBoundedLinearMap R E F`. -/
instance instIsAddApply : IsAddApply (OrderBoundedLinearMap R E F) where

/-- Natural-number scalar action on `OrderBoundedLinearMap R E F`. -/
instance instSMulNat : SMul ℕ (OrderBoundedLinearMap R E F) :=
  ⟨fun n T ↦ ⟨n • T.toLinearMap, T.isOrderBounded'.nsmul n⟩⟩

/-- Pointwise evaluation compatibility for `ℕ`-scalar multiplication on `OrderBoundedLinearMap`. -/
instance instIsSMulApplyNat : IsSMulApply ℕ (OrderBoundedLinearMap R E F) where

/-- Additive commutative monoid structure on `OrderBoundedLinearMap R E F`. -/
instance instAddCommMonoid : AddCommMonoid (OrderBoundedLinearMap R E F) :=
  FunLike.addCommMonoid

/-- The underlying linear map of `S + T` is `S.toLinearMap + T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_add (S T : OrderBoundedLinearMap R E F) :
    (S + T).toLinearMap = S.toLinearMap + T.toLinearMap := rfl

/-- The underlying linear map of `n • T` is `n • T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_nsmul (n : ℕ) (T : OrderBoundedLinearMap R E F) :
    (n • T).toLinearMap = n • T.toLinearMap := rfl
end AddCommMonoid

section AddCommGroup
variable {R E F : Type*} [Semiring R] [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F]

/-- Pointwise negation on `OrderBoundedLinearMap R E F`. -/
instance instNeg : Neg (OrderBoundedLinearMap R E F) :=
  ⟨fun T ↦ ⟨-T.toLinearMap, T.isOrderBounded'.neg⟩⟩

/-- Pointwise evaluation compatibility for negation on `OrderBoundedLinearMap R E F`. -/
instance instIsNegApply : IsNegApply (OrderBoundedLinearMap R E F) where

/-- Pointwise subtraction on `OrderBoundedLinearMap R E F`. -/
instance instSub : Sub (OrderBoundedLinearMap R E F) :=
  ⟨fun S T ↦ ⟨S.toLinearMap - T.toLinearMap, S.isOrderBounded'.sub T.isOrderBounded'⟩⟩

/-- Pointwise evaluation compatibility for subtraction on `OrderBoundedLinearMap R E F`. -/
instance instIsSubApply : IsSubApply (OrderBoundedLinearMap R E F) where

/-- Integer scalar action on `OrderBoundedLinearMap R E F`. -/
instance instSMulInt : SMul ℤ (OrderBoundedLinearMap R E F) :=
  ⟨fun z T ↦ ⟨z • T.toLinearMap, T.isOrderBounded'.zsmul z⟩⟩

/-- Pointwise evaluation compatibility for `ℤ`-scalar multiplication on `OrderBoundedLinearMap`. -/
instance instIsSMulApplyInt : IsSMulApply ℤ (OrderBoundedLinearMap R E F) where

/-- Additive commutative group structure on `OrderBoundedLinearMap R E F`. -/
instance instAddCommGroup : AddCommGroup (OrderBoundedLinearMap R E F) :=
  FunLike.addCommGroup

/-- The underlying linear map of `-T` is `-T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_neg (T : OrderBoundedLinearMap R E F) :
    (-T).toLinearMap = -T.toLinearMap := rfl

/-- The underlying linear map of `S - T` is `S.toLinearMap - T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_sub (S T : OrderBoundedLinearMap R E F) :
    (S - T).toLinearMap = S.toLinearMap - T.toLinearMap := rfl

/-- The underlying linear map of `z • T` is `z • T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_zsmul (z : ℤ) (T : OrderBoundedLinearMap R E F) :
    (z • T).toLinearMap = z • T.toLinearMap := rfl
end AddCommGroup

section Module
variable {R S E F : Type*} [Semiring R] [Ring S] [Lattice S] [IsOrderedRing S]
  [AddCommMonoid E] [Preorder E] [Module R E]
  [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module R F] [Module S F]
  [SMulCommClass R S F] [PosSMulMono S F]

/-- Scalar multiplication by a lattice-ordered ring `S` on `OrderBoundedLinearMap R E F`. -/
instance instSMul : SMul S (OrderBoundedLinearMap R E F) :=
  ⟨fun s T ↦ ⟨s • T.toLinearMap, T.isOrderBounded'.smul s⟩⟩

/-- Pointwise evaluation compatibility for `S`-scalar multiplication on `OrderBoundedLinearMap`. -/
instance instIsSMulApply : IsSMulApply S (OrderBoundedLinearMap R E F) where

/-- `S`-module structure on `OrderBoundedLinearMap R E F` over a lattice-ordered ring `S`. -/
instance instModule : Module S (OrderBoundedLinearMap R E F) := FunLike.module

/-- The underlying linear map of `s • T` is `s • T.toLinearMap`. -/
@[simp, grind =] lemma toLinearMap_smul (s : S) (T : OrderBoundedLinearMap R E F) :
    (s • T).toLinearMap = s • T.toLinearMap := rfl
end Module
end OrderBoundedLinearMap

/-! ### Infinite-Dimensional Counterexample `EventuallyConstSeq` -/

/-- Real submodule of eventually constant real sequences `f : ℕ → ℝ`. -/
@[expose] def eventuallyConstSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := {f | ∃ c : ℝ, {n : ℕ | f n ≠ c}.Finite}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨cf, hcf⟩ ⟨cg, hcg⟩ ↦ ⟨cf + cg, (hcf.union hcg).subset fun n hn ↦ by
    by_contra hnot; exact hn (congrArg₂ (· + ·)
      (by_contra fun h ↦ hnot (Or.inl h)) (by_contra fun h ↦ hnot (Or.inr h)))⟩
  smul_mem' r {_} := fun ⟨cf, hcf⟩ ↦ ⟨r * cf, hcf.subset fun _ hn heq ↦ hn (congr_arg (r * ·) heq)⟩

/-- Characterization of membership in `eventuallyConstSubmodule`. -/
@[simp, grind =] lemma mem_eventuallyConstSubmodule {f : ℕ → ℝ} :
    f ∈ eventuallyConstSubmodule ↔ ∃ c : ℝ, {n : ℕ | f n ≠ c}.Finite := Iff.rfl

/-- The Riesz space `E_ec ≅ ℝ ⊕ ℝ^(ℕ)` of eventually constant real sequences. -/
abbrev EventuallyConstSeq : Type := eventuallyConstSubmodule

namespace EventuallyConstSeq

/-- Constant sequence in `EventuallyConstSeq`. -/
@[expose] def const (c : ℝ) : EventuallyConstSeq := ⟨fun _ ↦ c, c, by simp⟩

/-- Pointwise evaluation of `EventuallyConstSeq.const c`. -/
@[simp, grind =] lemma coe_const (c : ℝ) (n : ℕ) : (const c : ℕ → ℝ) n = c := rfl

/-- Embedding of finitely supported real sequences `ℕ →₀ ℝ` into `EventuallyConstSeq`. -/
@[expose] def ofFinsupp (u : ℕ →₀ ℝ) : EventuallyConstSeq :=
  ⟨u, 0, u.support.finite_toSet.subset fun _ hn ↦ Finsupp.mem_support_iff.mpr hn⟩

/-- Pointwise evaluation of `EventuallyConstSeq.ofFinsupp u`. -/
@[simp, grind =] lemma coe_ofFinsupp (u : ℕ →₀ ℝ) (n : ℕ) : (ofFinsupp u : ℕ → ℝ) n = u n := rfl

/-- Constant-`1` sequence as `1 : EventuallyConstSeq`. -/
instance instOne : One EventuallyConstSeq := ⟨const 1⟩

/-- Pointwise evaluation of `1 : EventuallyConstSeq` is `1`. -/
@[simp, grind =] lemma coe_one (n : ℕ) : ((1 : EventuallyConstSeq) : ℕ → ℝ) n = 1 := rfl

/-- `EventuallyConstSeq` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial EventuallyConstSeq :=
  ⟨0, 1, fun h ↦ zero_ne_one (congr_fun (congr_arg Subtype.val h) 0)⟩

/-- Coordinatewise binary operations preserve eventual constancy. -/
lemma binary_mem (op : ℝ → ℝ → ℝ) (f g : EventuallyConstSeq) :
    (fun n ↦ op (f.val n) (g.val n)) ∈ eventuallyConstSubmodule := by
  obtain ⟨cf, hcf⟩ := f.property; obtain ⟨cg, hcg⟩ := g.property
  refine ⟨op cf cg, (hcf.union hcg).subset fun n hn ↦ ?_⟩; by_contra hnot
  exact hn (congrArg₂ op (by_contra fun h ↦ hnot (Or.inl h)) (by_contra fun h ↦ hnot (Or.inr h)))

/-- Coordinatewise lattice structure on `EventuallyConstSeq`. -/
instance instLattice : Lattice EventuallyConstSeq where
  sup f g := ⟨fun n ↦ f.val n ⊔ g.val n, binary_mem (· ⊔ ·) f g⟩
  le_sup_left _ _ _ := le_sup_left; le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 n := sup_le (h1 n) (h2 n)
  inf f g := ⟨fun n ↦ f.val n ⊓ g.val n, binary_mem (· ⊓ ·) f g⟩
  inf_le_left _ _ _ := inf_le_left; inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 n := le_inf (h1 n) (h2 n)

/-- Pointwise evaluation of binary joins in `EventuallyConstSeq`. -/
@[simp, grind =] lemma coe_sup (f g : EventuallyConstSeq) (n : ℕ) :
    ((f ⊔ g : EventuallyConstSeq) : ℕ → ℝ) n = f.val n ⊔ g.val n := rfl

/-- Pointwise evaluation of binary meets in `EventuallyConstSeq`. -/
@[simp, grind =] lemma coe_inf (f g : EventuallyConstSeq) (n : ℕ) :
    ((f ⊓ g : EventuallyConstSeq) : ℕ → ℝ) n = f.val n ⊓ g.val n := rfl

/-- Translation-invariant ordered additive monoid structure on `EventuallyConstSeq`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid EventuallyConstSeq where
  add_le_add_left _ _ h c n := add_le_add_left (h n) (c.val n)

/-- Nonnegative real scalar monotonicity on `EventuallyConstSeq`. -/
instance instPosSMulMono : PosSMulMono ℝ EventuallyConstSeq where
  smul_le_smul_of_nonneg_left _ hr _ _ hab n := mul_le_mul_of_nonneg_left (hab n) hr

/-- Every eventually constant real sequence admits a unique eventual constant value. -/
lemma existsUnique_eventualLimit (f : EventuallyConstSeq) :
    ∃! c : ℝ, {n : ℕ | f.val n ≠ c}.Finite := by
  obtain ⟨c, hc⟩ := f.property; refine ⟨c, hc, fun c' hc' ↦ ?_⟩; by_contra hne
  exact Set.infinite_univ <| (hc.union hc').subset fun n _ ↦ by
    by_contra hnot
    exact hne ((by_contra fun h ↦ hnot (Or.inr h)).symm.trans (by_contra fun h ↦ hnot (Or.inl h)))

/-- The unique eventual constant value `c : ℝ` of `f : EventuallyConstSeq`. -/
noncomputable def eventualLimit (f : EventuallyConstSeq) : ℝ := f.existsUnique_eventualLimit.choose

/-- The set of indices where `f` differs from `f.eventualLimit` is finite. -/
lemma eventualLimit_spec (f : EventuallyConstSeq) : {n : ℕ | f.val n ≠ f.eventualLimit}.Finite :=
  f.existsUnique_eventualLimit.choose_spec.1

/-- Uniqueness of `EventuallyConstSeq.eventualLimit` from eventual equality to `c`. -/
lemma eq_eventualLimit_of_finite {f : EventuallyConstSeq} {c : ℝ}
    (hc : {n : ℕ | f.val n ≠ c}.Finite) : c = f.eventualLimit :=
  f.existsUnique_eventualLimit.choose_spec.2 c hc

/-- Residual finitely supported sequence `n ↦ f n - f.eventualLimit` in `ℕ →₀ ℝ`. -/
@[expose] noncomputable def residualFinsupp (f : EventuallyConstSeq) : ℕ →₀ ℝ :=
  ⟨f.eventualLimit_spec.toFinset, fun n ↦ f.val n - f.eventualLimit, fun _ ↦ by simp [sub_ne_zero]⟩

/-- Pointwise evaluation of `f.residualFinsupp` at `n` gives `f.1 n - f.eventualLimit`. -/
@[simp, grind =] lemma residualFinsupp_apply (f : EventuallyConstSeq) (n : ℕ) :
    f.residualFinsupp n = f.val n - f.eventualLimit := rfl

/-- The eventual limit of `c • 1 + ofFinsupp u` is `c`. -/
@[simp] lemma eventualLimit_decomp (c : ℝ) (u : ℕ →₀ ℝ) :
    (c • (1 : EventuallyConstSeq) + ofFinsupp u).eventualLimit = c :=
  (eq_eventualLimit_of_finite <| u.support.finite_toSet.subset fun n hn ↦ by
    change (c • (1 : EventuallyConstSeq) + ofFinsupp u).val n ≠ c at hn
    simpa [Finsupp.mem_support_iff] using hn).symm

/-- The finitely supported residual of `c • 1 + ofFinsupp u` is `u`. -/
@[simp] lemma residualFinsupp_decomp (c : ℝ) (u : ℕ →₀ ℝ) :
    (c • (1 : EventuallyConstSeq) + ofFinsupp u).residualFinsupp = u := by ext n; simp

/-- Explicit `ℝ`-linear equivalence `(ℝ × (ℕ →₀ ℝ)) ≃ₗ[ℝ] EventuallyConstSeq` sending `(c, u)` to
`c • 1 + ofFinsupp u`. -/
@[expose] noncomputable def equivProdFinsupp : (ℝ × (ℕ →₀ ℝ)) ≃ₗ[ℝ] EventuallyConstSeq where
  toFun p := p.1 • 1 + ofFinsupp p.2; invFun f := (f.eventualLimit, f.residualFinsupp)
  map_add' p q := by ext n; simp [add_assoc, add_left_comm]
  map_smul' r p := by ext n; simp
  left_inv p := by ext <;> simp
  right_inv f := by ext n; simp

/-- Forward evaluation of `EventuallyConstSeq.equivProdFinsupp`. -/
@[simp, grind =] lemma equivProdFinsupp_apply (p : ℝ × (ℕ →₀ ℝ)) :
    equivProdFinsupp p = p.1 • 1 + ofFinsupp p.2 := rfl

/-- Inverse evaluation of `EventuallyConstSeq.equivProdFinsupp`. -/
@[simp, grind =] lemma equivProdFinsupp_symm_apply (f : EventuallyConstSeq) :
    equivProdFinsupp.symm f = (f.eventualLimit, f.residualFinsupp) := rfl
end EventuallyConstSeq

/-- Explicit `ℝ`-linear functional `T : EventuallyConstSeq →ₗ[ℝ] ℝ` sending
`f = c • 1 + u` (`c : ℝ`, `u : ℕ →₀ ℝ`) to `∑ n ∈ u.support, u n`. -/
@[expose] noncomputable def eventuallyConstTailSum : EventuallyConstSeq →ₗ[ℝ] ℝ :=
  _root_.LinearMap.comp
    { toFun := fun u : ℕ →₀ ℝ ↦ ∑ n ∈ u.support, u n
      map_add' := fun u v ↦ Finsupp.sum_add_index' (f := u) (g := v)
        (h := fun _ r ↦ r) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      map_smul' := fun r u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact (Finsupp.sum_smul_index' (g := u) (b := r) (h := fun _ x ↦ x)
          (fun _ ↦ rfl)).trans (Finset.mul_sum _ _ _).symm }
    ((_root_.LinearMap.snd ℝ ℝ (ℕ →₀ ℝ)).comp
      EventuallyConstSeq.equivProdFinsupp.symm.toLinearMap)

/-- Evaluating `eventuallyConstTailSum` at `f` sums the residual values over its support. -/
@[simp, grind =] lemma eventuallyConstTailSum_apply (f : EventuallyConstSeq) :
    eventuallyConstTailSum f = ∑ n ∈ f.residualFinsupp.support, f.residualFinsupp n := rfl

/-- Evaluating `eventuallyConstTailSum` on `c • 1 + ofFinsupp u` sums the finite residual `u`. -/
theorem eventuallyConstTailSum_apply_decomp (c : ℝ) (u : ℕ →₀ ℝ) :
    eventuallyConstTailSum (c • 1 + EventuallyConstSeq.ofFinsupp u) = ∑ n ∈ u.support, u n := by
  rw [eventuallyConstTailSum_apply, EventuallyConstSeq.residualFinsupp_decomp]

/-- On `[0, 1]` in `EventuallyConstSeq`, `eventuallyConstTailSum` attains every `N : ℕ`. -/
theorem exists_mem_Icc_eventuallyConstTailSum_eq_nat (N : ℕ) :
    ∃ g ∈ Set.Icc (0 : EventuallyConstSeq) 1, eventuallyConstTailSum g = N := by
  let u : ℕ →₀ ℝ := ⟨Finset.range N, fun k ↦ if k < N then 1 else 0, fun _ ↦ by simp⟩
  refine ⟨EventuallyConstSeq.ofFinsupp u, ⟨fun n ↦ ?_, fun n ↦ ?_⟩, ?_⟩
  · change 0 ≤ if n < N then (1 : ℝ) else 0; split_ifs <;> norm_num
  · change (if n < N then (1 : ℝ) else 0) ≤ 1; split_ifs <;> norm_num
  · rw [show EventuallyConstSeq.ofFinsupp u = (0 : ℝ) • 1 + EventuallyConstSeq.ofFinsupp u by
        ext n; simp, eventuallyConstTailSum_apply_decomp,
      show ∑ n ∈ u.support, u n = ∑ _ ∈ Finset.range N, (1 : ℝ) from
        Finset.sum_congr rfl fun n hn ↦ by
          change (if n < N then (1 : ℝ) else 0) = 1; simp [Finset.mem_range.mp hn],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- `eventuallyConstTailSum : EventuallyConstSeq →ₗ[ℝ] ℝ` is not order-bounded. -/
theorem not_isOrderBounded_eventuallyConstTailSum :
    ¬ LinearMap.IsOrderBounded eventuallyConstTailSum := by
  intro hT
  obtain ⟨M, hM⟩ := (hT (show (0 : EventuallyConstSeq) ≤ 1 from fun _ ↦ zero_le_one)).2
  obtain ⟨N, hNM⟩ := exists_nat_gt M
  obtain ⟨g, hg, hgN⟩ := exists_mem_Icc_eventuallyConstTailSum_eq_nat N
  exact hNM.not_ge (hgN ▸ hM ⟨g, hg, rfl⟩)

/-- `eventuallyConstTailSum : EventuallyConstSeq →ₗ[ℝ] ℝ` is not regular. -/
theorem not_isRegular_eventuallyConstTailSum : ¬ LinearMap.IsRegular eventuallyConstTailSum :=
  fun hReg ↦ not_isOrderBounded_eventuallyConstTailSum hReg.isOrderBounded

namespace LinearMap

/-- Nontrivial positive witness: `LinearMap.id` on `ℝ` is nonzero and order-bounded. -/
theorem exists_nontrivial_isOrderBounded :
    ∃ T : ℝ →ₗ[ℝ] ℝ, T ≠ 0 ∧ IsOrderBounded T :=
  ⟨.id, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using _root_.LinearMap.congr_fun h (1 : ℝ)),
    isOrderBounded_id⟩

/-- Nontrivial negative witness: `eventuallyConstTailSum` on `EventuallyConstSeq` is not
order-bounded. -/
theorem exists_nontrivial_not_isOrderBounded :
    ∃ T : EventuallyConstSeq →ₗ[ℝ] ℝ, ¬ IsOrderBounded T :=
  ⟨eventuallyConstTailSum, not_isOrderBounded_eventuallyConstTailSum⟩

/-- Nontrivial positive witness: `LinearMap.id` on `ℝ` is nonzero and regular. -/
theorem exists_nontrivial_isRegular : ∃ T : ℝ →ₗ[ℝ] ℝ, T ≠ 0 ∧ IsRegular T :=
  ⟨.id, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using _root_.LinearMap.congr_fun h (1 : ℝ)),
    PositiveLinearMap.isRegular (_root_.PositiveLinearMap.id ℝ ℝ)⟩

/-- Nontrivial negative witness: `eventuallyConstTailSum` on `EventuallyConstSeq` is not regular. -/
theorem exists_nontrivial_not_isRegular : ∃ T : EventuallyConstSeq →ₗ[ℝ] ℝ, ¬ IsRegular T :=
  ⟨eventuallyConstTailSum, not_isRegular_eventuallyConstTailSum⟩

end LinearMap

end PaperLib

end
