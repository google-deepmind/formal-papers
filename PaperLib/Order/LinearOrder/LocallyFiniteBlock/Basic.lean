module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Set.Infinite

/-!
# Locally Finite Blocks in Linear Orders

Given a subset `D` of a linear order `α`, two points `a, b : α` satisfy the finite-interval
relation `PaperLib.Order.FiniteIntervalRel D a b` when `Set.uIcc a b ∩ D` is finite. This relation
defines an equivalence relation `PaperLib.Order.finiteIntervalSetoid D` on `↥D`, partitioning `D`
into convex locally finite equivalence classes called `D`-blocks (`PaperLib.Order.dBlockOf`,
`PaperLib.Order.IsDBlock`).

This module establishes the equivalence relation, block partition and relative convexity, strict
order comparison between distinct blocks, infinite separation across non-equivalent points and
distinct blocks (even after removing any finite set `S : Finset α`), existence of immediate
successors and predecessors in `D` and `D \ S`, persistence of least and greatest elements of an
infinite `D`-block under removal of a finite set `S`, order-isomorphism invariance, and
non-vacuity witnesses on `ℤ` and `ℚ`.

## Main declarations

- `PaperLib.Order.FiniteIntervalRel`, `PaperLib.Order.finiteIntervalRel_def`,
  `PaperLib.Order.finiteIntervalRel_iff`, `PaperLib.Order.finiteIntervalRel_iff_Icc`,
  `PaperLib.Order.finiteIntervalRel_iff_Ioo`, `PaperLib.Order.finiteIntervalRel_refl`,
  `PaperLib.Order.finiteIntervalRel_symm`, `PaperLib.Order.finiteIntervalRel_comm`,
  `PaperLib.Order.finiteIntervalRel_trans`, `PaperLib.Order.finiteIntervalRel_mono`,
  `PaperLib.Order.finiteIntervalRel_of_finite`: finite-interval relation and equivalence
  properties.
- `PaperLib.Order.finiteIntervalSetoid`, `PaperLib.Order.finiteIntervalSetoid_def`,
  `PaperLib.Order.finiteIntervalSetoid_iff`: setoid on `↥D` induced by
  `PaperLib.Order.FiniteIntervalRel`.
- `PaperLib.Order.dBlockOf`, `PaperLib.Order.dBlockOf_def`, `PaperLib.Order.mem_dBlockOf_iff`,
  `PaperLib.Order.dBlockOf_subset`, `PaperLib.Order.mem_dBlockOf_self`,
  `PaperLib.Order.dBlockOf_eq_of_mem`, `PaperLib.Order.dBlockOf_eq_or_disjoint`: equivalence
  classes of `PaperLib.Order.FiniteIntervalRel` in `D`.
- `PaperLib.Order.IsDBlock`, `PaperLib.Order.isDBlock_def`, `PaperLib.Order.isDBlock_dBlockOf`,
  `PaperLib.Order.IsDBlock.nonempty`, `PaperLib.Order.not_isDBlock_empty`,
  `PaperLib.Order.IsDBlock.subset`, `PaperLib.Order.IsDBlock.eq_dBlockOf`,
  `PaperLib.Order.IsDBlock.finiteIntervalRel`, `PaperLib.Order.IsDBlock.eq_or_disjoint`,
  `PaperLib.Order.IsDBlock.ordConnected_rel`, `PaperLib.Order.IsDBlock.lt_or_gt_of_ne`: `D`-block
  predicate, relative convexity, and strict linear separation of distinct blocks.
- `PaperLib.Order.infinite_Ioo_inter_of_not_finiteIntervalRel`,
  `PaperLib.Order.infinite_Ioo_inter_sdiff_of_not_finiteIntervalRel`,
  `PaperLib.Order.exists_mem_sdiff_between_of_not_finiteIntervalRel`,
  `PaperLib.Order.IsDBlock.infinite_Ioo_inter_sdiff_of_ne`,
  `PaperLib.Order.IsDBlock.exists_mem_sdiff_between_of_ne`: infinite separation between
  non-equivalent elements and distinct `D`-blocks avoiding any finite set.
- `PaperLib.Order.IsDBlock.finite_Icc_inter`, `PaperLib.Order.IsDBlock.finite_Ioo_inter`,
  `PaperLib.Order.IsDBlock.finite_Icc_inter_self`, `PaperLib.Order.IsDBlock.exists_succ_in_sdiff`,
  `PaperLib.Order.IsDBlock.exists_succ`, `PaperLib.Order.IsDBlock.exists_pred_in_sdiff`,
  `PaperLib.Order.IsDBlock.exists_pred`: interval finiteness and immediate
  successors/predecessors.
- `PaperLib.Order.IsDBlock.exists_isLeast_sdiff_iff`,
  `PaperLib.Order.IsDBlock.exists_isGreatest_sdiff_iff`: persistence of extrema of an infinite
  `D`-block under finite deletions.
- `PaperLib.Order.finiteIntervalRel_map_iff`, `PaperLib.Order.isDBlock_image_iff`,
  `PaperLib.Order.IsDBlock.image_orderIso`, `PaperLib.Order.finiteIntervalRel_orderIso_iff`,
  `PaperLib.Order.isDBlock_orderIso_image_iff`: order-isomorphism invariance of
  `PaperLib.Order.FiniteIntervalRel` and `PaperLib.Order.IsDBlock`.
- `PaperLib.Order.exists_isDBlock_finite`, `PaperLib.Order.exists_isDBlock_infinite`,
  `PaperLib.Order.exists_not_isDBlock`, `PaperLib.Order.exists_not_finiteIntervalRel`:
  non-vacuity and non-tautology witnesses on `ℤ` and `ℚ`.

## References

- Felix Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Mathematische Annalen 65
  (1908), 435–505, `doi:10.1007/bf01451165`.
- Roland Fraïssé, *Theory of Relations*, Studies in Logic and the Foundations of Mathematics,
  vol. 118, North-Holland, Amsterdam, 1986.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
- Richard P. Stanley, *Enumerative Combinatorics*, Cambridge University Press, 2012.
- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN 978-3-540-44085-7.
-/

public section

namespace PaperLib.Order

section Basic

variable {α : Type*} [LinearOrder α]

/-- Two points `a` and `b` in a linear order satisfy the finite-interval relation relative to
`D : Set α` when the closed interval between them meets `D` in a finite set. -/
@[expose]
def FiniteIntervalRel (D : Set α) (a b : α) : Prop :=
  (Set.uIcc a b ∩ D).Finite

/-- Definitional expansion of `PaperLib.Order.FiniteIntervalRel`. -/
theorem finiteIntervalRel_def (D : Set α) (a b : α) :
    FiniteIntervalRel D a b ↔ (Set.uIcc a b ∩ D).Finite :=
  Iff.rfl

@[simp, grind =]
theorem finiteIntervalRel_iff {D : Set α} {a b : α} :
    FiniteIntervalRel D a b ↔ (Set.uIcc a b ∩ D).Finite :=
  Iff.rfl

/-- When `a ≤ b`, `PaperLib.Order.FiniteIntervalRel D a b` holds iff `Set.Icc a b ∩ D` is
finite. -/
theorem finiteIntervalRel_iff_Icc {D : Set α} {a b : α} (hab : a ≤ b) :
    FiniteIntervalRel D a b ↔ (Set.Icc a b ∩ D).Finite := by
  rw [finiteIntervalRel_iff, Set.uIcc_of_le hab]

/-- When `a ≤ b`, `PaperLib.Order.FiniteIntervalRel D a b` holds iff `Set.Ioo a b ∩ D` is
finite. -/
theorem finiteIntervalRel_iff_Ioo {D : Set α} {a b : α} (hab : a ≤ b) :
    FiniteIntervalRel D a b ↔ (Set.Ioo a b ∩ D).Finite := by
  rw [finiteIntervalRel_iff_Icc hab]
  refine ⟨fun h ↦ h.subset (Set.inter_subset_inter_left D Set.Ioo_subset_Icc_self), fun h ↦ ?_⟩
  refine (h.union (Set.toFinite ({a, b} : Set α))).subset ?_
  intro x ⟨hx, hxD⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact Or.inr (Set.mem_insert _ _)
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact Or.inl ⟨⟨hax, hxb⟩, hxD⟩

/-- `PaperLib.Order.FiniteIntervalRel D` is reflexive. -/
theorem finiteIntervalRel_refl (D : Set α) (a : α) : FiniteIntervalRel D a a := by
  rw [finiteIntervalRel_iff, Set.uIcc_self]
  exact (Set.finite_singleton a).subset Set.inter_subset_left

/-- `PaperLib.Order.FiniteIntervalRel D` is symmetric. -/
theorem finiteIntervalRel_symm {D : Set α} {a b : α} (h : FiniteIntervalRel D a b) :
    FiniteIntervalRel D b a := by
  rwa [finiteIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `PaperLib.Order.FiniteIntervalRel D` as a biconditional. -/
theorem finiteIntervalRel_comm {D : Set α} {a b : α} :
    FiniteIntervalRel D a b ↔ FiniteIntervalRel D b a :=
  ⟨finiteIntervalRel_symm, finiteIntervalRel_symm⟩

/-- `PaperLib.Order.FiniteIntervalRel D` is transitive. -/
theorem finiteIntervalRel_trans {D : Set α} {a b c : α}
    (hab : FiniteIntervalRel D a b) (hbc : FiniteIntervalRel D b c) :
    FiniteIntervalRel D a c := by
  rw [finiteIntervalRel_iff] at hab hbc ⊢
  refine (hab.union hbc).subset ?_
  intro x ⟨hx, hxD⟩
  rw [Set.mem_uIcc] at hx
  rcases le_total x b with hxb | hbx
  · rcases hx with ⟨hax, _⟩ | ⟨hcx, _⟩
    · exact Or.inl ⟨Set.mem_uIcc.mpr (Or.inl ⟨hax, hxb⟩), hxD⟩
    · exact Or.inr ⟨Set.mem_uIcc.mpr (Or.inr ⟨hcx, hxb⟩), hxD⟩
  · rcases hx with ⟨_, hxc⟩ | ⟨_, hxa⟩
    · exact Or.inr ⟨Set.mem_uIcc.mpr (Or.inl ⟨hbx, hxc⟩), hxD⟩
    · exact Or.inl ⟨Set.mem_uIcc.mpr (Or.inr ⟨hbx, hxa⟩), hxD⟩

/-- Shrinking the reference set `D` preserves `PaperLib.Order.FiniteIntervalRel`. -/
theorem finiteIntervalRel_mono {D₁ D₂ : Set α} (hD : D₁ ⊆ D₂) {a b : α}
    (h : FiniteIntervalRel D₂ a b) : FiniteIntervalRel D₁ a b :=
  h.subset (Set.inter_subset_inter_right _ hD)

/-- Any two elements satisfy `PaperLib.Order.FiniteIntervalRel D` when `D` is finite. -/
theorem finiteIntervalRel_of_finite {D : Set α} (hD : D.Finite) (a b : α) :
    FiniteIntervalRel D a b :=
  hD.subset Set.inter_subset_right

/-- The equivalence relation on `↥D` identifying elements whose closed interval meets `D`
finitely. -/
@[expose]
def finiteIntervalSetoid (D : Set α) : Setoid D where
  r a b := FiniteIntervalRel D a.val b.val
  iseqv :=
    ⟨fun a ↦ finiteIntervalRel_refl D a.val,
     fun h ↦ finiteIntervalRel_symm h,
     fun h₁ h₂ ↦ finiteIntervalRel_trans h₁ h₂⟩

/-- Definitional expansion of `(PaperLib.Order.finiteIntervalSetoid D).r`. -/
theorem finiteIntervalSetoid_def (D : Set α) (a b : D) :
    (finiteIntervalSetoid D).r a b ↔ FiniteIntervalRel D a.val b.val :=
  Iff.rfl

@[simp, grind =]
theorem finiteIntervalSetoid_iff {D : Set α} {a b : D} :
    (finiteIntervalSetoid D).r a b ↔ FiniteIntervalRel D a.val b.val :=
  Iff.rfl

/-- The `D`-block containing `a`, defined as the set of elements `b ∈ D` with finitely many
elements of `D` between `a` and `b`. -/
@[expose]
def dBlockOf (D : Set α) (a : α) : Set α :=
  {b ∈ D | FiniteIntervalRel D a b}

/-- Definitional expansion of `PaperLib.Order.dBlockOf`. -/
theorem dBlockOf_def (D : Set α) (a : α) :
    dBlockOf D a = {b ∈ D | FiniteIntervalRel D a b} :=
  rfl

@[simp, grind =]
theorem mem_dBlockOf_iff {D : Set α} {a b : α} :
    b ∈ dBlockOf D a ↔ b ∈ D ∧ FiniteIntervalRel D a b :=
  Iff.rfl

/-- Every `D`-block `PaperLib.Order.dBlockOf D a` is contained in `D`. -/
theorem dBlockOf_subset (D : Set α) (a : α) : dBlockOf D a ⊆ D :=
  fun _ hb ↦ hb.1

/-- An element `a ∈ D` belongs to its own `D`-block `PaperLib.Order.dBlockOf D a`. -/
theorem mem_dBlockOf_self {D : Set α} {a : α} (ha : a ∈ D) : a ∈ dBlockOf D a :=
  ⟨ha, finiteIntervalRel_refl D a⟩

/-- Any element `b` of `PaperLib.Order.dBlockOf D a` generates the same `D`-block. -/
theorem dBlockOf_eq_of_mem {D : Set α} {a b : α} (hb : b ∈ dBlockOf D a) :
    dBlockOf D b = dBlockOf D a := by
  ext c
  simp only [mem_dBlockOf_iff]
  exact ⟨fun ⟨hc, hbc⟩ ↦ ⟨hc, finiteIntervalRel_trans hb.2 hbc⟩,
    fun ⟨hc, hac⟩ ↦ ⟨hc, finiteIntervalRel_trans (finiteIntervalRel_symm hb.2) hac⟩⟩

/-- Two blocks `PaperLib.Order.dBlockOf D a` and `PaperLib.Order.dBlockOf D b` are either equal or
disjoint. -/
theorem dBlockOf_eq_or_disjoint (D : Set α) (a b : α) :
    dBlockOf D a = dBlockOf D b ∨ Disjoint (dBlockOf D a) (dBlockOf D b) := by
  by_cases h : (dBlockOf D a ∩ dBlockOf D b).Nonempty
  · rcases h with ⟨c, hca, hcb⟩
    exact Or.inl ((dBlockOf_eq_of_mem hca).symm.trans (dBlockOf_eq_of_mem hcb))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- A subset `B ⊆ α` is a `D`-block (or locally finite block of `D`) if
`B = PaperLib.Order.dBlockOf D a` for some `a ∈ D`. -/
@[expose]
def IsDBlock (D B : Set α) : Prop :=
  ∃ a ∈ D, B = dBlockOf D a

/-- Definitional expansion of `PaperLib.Order.IsDBlock`. -/
theorem isDBlock_def (D B : Set α) : IsDBlock D B ↔ ∃ a ∈ D, B = dBlockOf D a :=
  Iff.rfl

/-- For every `a ∈ D`, the set `PaperLib.Order.dBlockOf D a` is a `D`-block. -/
theorem isDBlock_dBlockOf {D : Set α} {a : α} (ha : a ∈ D) : IsDBlock D (dBlockOf D a) :=
  ⟨a, ha, rfl⟩

/-- Every `D`-block is nonempty. -/
theorem IsDBlock.nonempty {D B : Set α} (hB : IsDBlock D B) : B.Nonempty := by
  rcases hB with ⟨a, ha, rfl⟩
  exact ⟨a, mem_dBlockOf_self ha⟩

/-- The empty set is never a `D`-block. -/
@[simp]
theorem not_isDBlock_empty (D : Set α) : ¬ IsDBlock D ∅ :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Every `D`-block is a subset of `D`. -/
theorem IsDBlock.subset {D B : Set α} (hB : IsDBlock D B) : B ⊆ D := by
  rcases hB with ⟨a, _, rfl⟩
  exact dBlockOf_subset D a

/-- A `D`-block equals `PaperLib.Order.dBlockOf D a` for any of its elements `a`. -/
theorem IsDBlock.eq_dBlockOf {D B : Set α} (hB : IsDBlock D B) {a : α} (ha : a ∈ B) :
    B = dBlockOf D a := by
  rcases hB with ⟨x, _, rfl⟩
  exact (dBlockOf_eq_of_mem ha).symm

/-- Any two elements of the same `D`-block satisfy `PaperLib.Order.FiniteIntervalRel D`. -/
theorem IsDBlock.finiteIntervalRel {D B : Set α} (hB : IsDBlock D B) {a b : α}
    (ha : a ∈ B) (hb : b ∈ B) : FiniteIntervalRel D a b := by
  rw [hB.eq_dBlockOf ha] at hb
  exact hb.2

/-- Two `D`-blocks are either equal or disjoint. -/
theorem IsDBlock.eq_or_disjoint {D B₁ B₂ : Set α} (h₁ : IsDBlock D B₁) (h₂ : IsDBlock D B₂) :
    B₁ = B₂ ∨ Disjoint B₁ B₂ := by
  rcases h₁ with ⟨a, _, rfl⟩
  rcases h₂ with ⟨b, _, rfl⟩
  exact dBlockOf_eq_or_disjoint D a b

/-- Every `D`-block is order-convex relative to `D`: any `z ∈ D` lying between two elements of `B`
belongs to `B`. -/
theorem IsDBlock.ordConnected_rel {D B : Set α} (hB : IsDBlock D B) {x y z : α}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ D) (hxz : x ≤ z) (hzy : z ≤ y) : z ∈ B := by
  rw [hB.eq_dBlockOf hx, mem_dBlockOf_iff]
  refine ⟨hz, ?_⟩
  rw [finiteIntervalRel_iff_Icc hxz]
  have hxy : FiniteIntervalRel D x y := hB.finiteIntervalRel hx hy
  rw [finiteIntervalRel_iff_Icc (hxz.trans hzy)] at hxy
  exact hxy.subset (Set.inter_subset_inter_left D (Set.Icc_subset_Icc_right hzy))

/-- Distinct `D`-blocks are strictly ordered: either every element of `B₁` precedes every element
of `B₂`, or vice versa. -/
theorem IsDBlock.lt_or_gt_of_ne {D B₁ B₂ : Set α} (h₁ : IsDBlock D B₁) (h₂ : IsDBlock D B₂)
    (hne : B₁ ≠ B₂) :
    (∀ x ∈ B₁, ∀ y ∈ B₂, x < y) ∨ (∀ x ∈ B₁, ∀ y ∈ B₂, y < x) := by
  have hdisj : Disjoint B₁ B₂ := (h₁.eq_or_disjoint h₂).resolve_left hne
  rcases h₁.nonempty with ⟨x₀, hx₀⟩
  rcases h₂.nonempty with ⟨y₀, hy₀⟩
  have hne₀ : x₀ ≠ y₀ := fun h ↦ Set.disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  rcases _root_.lt_or_gt_of_ne hne₀ with hlt | hgt
  · left
    intro x hx y hy
    by_contra hxy
    have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy)
      (fun h ↦ Set.disjoint_left.mp hdisj hx (h ▸ hy))
    rcases le_or_gt x₀ y with hx₀y | hyx₀
    · exact Set.disjoint_left.mp hdisj
        (h₁.ordConnected_rel hx₀ hx (h₂.subset hy) hx₀y hyx.le) hy
    · exact Set.disjoint_left.mp hdisj hx₀
        (h₂.ordConnected_rel hy hy₀ (h₁.subset hx₀) hyx₀.le hlt.le)
  · right
    intro x hx y hy
    by_contra hyx
    have hxy : x < y := lt_of_le_of_ne (not_lt.mp hyx)
      (fun h ↦ Set.disjoint_left.mp hdisj hx (h ▸ hy))
    rcases le_or_gt y₀ x with hy₀x | hxy₀
    · exact Set.disjoint_left.mp hdisj hx
        (h₂.ordConnected_rel hy₀ hy (h₁.subset hx) hy₀x hxy.le)
    · exact Set.disjoint_left.mp hdisj
        (h₁.ordConnected_rel hx hx₀ (h₂.subset hy₀) hxy₀.le hgt.le) hy₀

/-- If `a < b` fail `PaperLib.Order.FiniteIntervalRel D`, then infinitely many elements of `D` lie
strictly between `a` and `b`. -/
theorem infinite_Ioo_inter_of_not_finiteIntervalRel {D : Set α} {a b : α}
    (hab : a < b) (hnot : ¬ FiniteIntervalRel D a b) : (Set.Ioo a b ∩ D).Infinite := by
  intro hfin
  exact hnot ((finiteIntervalRel_iff_Ioo hab.le).mpr hfin)

/-- If `a < b` fail `PaperLib.Order.FiniteIntervalRel D`, then for any finite `S : Finset α`,
infinitely many elements of `D \ S` lie strictly between `a` and `b`. -/
theorem infinite_Ioo_inter_sdiff_of_not_finiteIntervalRel {D : Set α} {a b : α}
    (hab : a < b) (hnot : ¬ FiniteIntervalRel D a b) (S : Finset α) :
    (Set.Ioo a b ∩ (D \ (S : Set α))).Infinite := by
  have hinf : (Set.Ioo a b ∩ D).Infinite :=
    infinite_Ioo_inter_of_not_finiteIntervalRel hab hnot
  have heq : Set.Ioo a b ∩ (D \ (S : Set α)) = (Set.Ioo a b ∩ D) \ (S : Set α) := by
    ext x
    simp [and_assoc]
  rw [heq]
  exact hinf.sdiff S.finite_toSet

/-- If `a < b` fail `PaperLib.Order.FiniteIntervalRel D`, then for any finite `S : Finset α`,
there exists an element of `D \ S` strictly between `a` and `b`. -/
theorem exists_mem_sdiff_between_of_not_finiteIntervalRel {D : Set α} {a b : α}
    (hab : a < b) (hnot : ¬ FiniteIntervalRel D a b) (S : Finset α) :
    ∃ c ∈ D \ (S : Set α), a < c ∧ c < b := by
  rcases (infinite_Ioo_inter_sdiff_of_not_finiteIntervalRel hab hnot S).nonempty with
    ⟨c, ⟨hc₁, hc₂⟩, hcD⟩
  exact ⟨c, hcD, hc₁, hc₂⟩

/-- Between elements `x < y` of distinct `D`-blocks, infinitely many elements of `D \ S` lie
strictly between `x` and `y` for every finite `S : Finset α`. -/
theorem IsDBlock.infinite_Ioo_inter_sdiff_of_ne {D B₁ B₂ : Set α}
    (h₁ : IsDBlock D B₁) (h₂ : IsDBlock D B₂) (hne : B₁ ≠ B₂)
    {x y : α} (hx : x ∈ B₁) (hy : y ∈ B₂) (hxy : x < y) (S : Finset α) :
    (Set.Ioo x y ∩ (D \ (S : Set α))).Infinite := by
  refine infinite_Ioo_inter_sdiff_of_not_finiteIntervalRel hxy ?_ S
  intro hrel
  have hdisj : Disjoint B₁ B₂ := (h₁.eq_or_disjoint h₂).resolve_left hne
  have hy₁ : y ∈ B₁ := by
    rw [h₁.eq_dBlockOf hx, mem_dBlockOf_iff]
    exact ⟨h₂.subset hy, hrel⟩
  exact Set.disjoint_left.mp hdisj hy₁ hy

/-- Between elements `x < y` of distinct `D`-blocks, there exists an element of `D \ S` strictly
between `x` and `y` for every finite `S : Finset α`. -/
theorem IsDBlock.exists_mem_sdiff_between_of_ne {D B₁ B₂ : Set α}
    (h₁ : IsDBlock D B₁) (h₂ : IsDBlock D B₂) (hne : B₁ ≠ B₂)
    {x y : α} (hx : x ∈ B₁) (hy : y ∈ B₂) (hxy : x < y) (S : Finset α) :
    ∃ c ∈ D \ (S : Set α), x < c ∧ c < y := by
  rcases (h₁.infinite_Ioo_inter_sdiff_of_ne h₂ hne hx hy hxy S).nonempty with
    ⟨c, ⟨hc₁, hc₂⟩, hcD⟩
  exact ⟨c, hcD, hc₁, hc₂⟩

/-- For any two elements `a, b` of a `D`-block `B`, the intersection `Set.Icc a b ∩ D` is finite. -/
theorem IsDBlock.finite_Icc_inter {D B : Set α} (hB : IsDBlock D B) {a b : α}
    (ha : a ∈ B) (hb : b ∈ B) : (Set.Icc a b ∩ D).Finite := by
  rcases le_or_gt a b with hab | hba
  · exact (finiteIntervalRel_iff_Icc hab).mp (hB.finiteIntervalRel ha hb)
  · simp [Set.Icc_eq_empty_of_lt hba]

/-- For any two elements `a, b` of a `D`-block `B`, the intersection `Set.Ioo a b ∩ D` is finite. -/
theorem IsDBlock.finite_Ioo_inter {D B : Set α} (hB : IsDBlock D B) {a b : α}
    (ha : a ∈ B) (hb : b ∈ B) : (Set.Ioo a b ∩ D).Finite :=
  (hB.finite_Icc_inter ha hb).subset (Set.inter_subset_inter_left D Set.Ioo_subset_Icc_self)

/-- For any two elements `a, b` of a `D`-block `B`, the intersection `Set.Icc a b ∩ B` is finite. -/
theorem IsDBlock.finite_Icc_inter_self {D B : Set α} (hB : IsDBlock D B) {a b : α}
    (ha : a ∈ B) (hb : b ∈ B) : (Set.Icc a b ∩ B).Finite :=
  (hB.finite_Icc_inter ha hb).subset (Set.inter_subset_inter_right _ hB.subset)

/-- If `a` belongs to a `D`-block `B` and `B \ S` has an element strictly greater than `a`, then
`a` has an immediate successor in `D \ S`, which belongs to `B \ S`. -/
theorem IsDBlock.exists_succ_in_sdiff {D B : Set α} (hB : IsDBlock D B) (S : Finset α)
    {a : α} (ha : a ∈ B) (hgt : ∃ b ∈ B \ (S : Set α), a < b) :
    ∃ y ∈ B \ (S : Set α), a < y ∧ ∀ z ∈ D \ (S : Set α), a < z → y ≤ z := by
  rcases hgt with ⟨b, ⟨hbB, hbS⟩, hab⟩
  let T : Set α := Set.Ioc a b ∩ (D \ (S : Set α))
  have hTfin : T.Finite := (hB.finite_Icc_inter ha hbB).subset
    (fun x hx ↦ ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2.1⟩)
  have hbT : b ∈ T := ⟨⟨hab, le_rfl⟩, hB.subset hbB, hbS⟩
  have hTne : hTfin.toFinset.Nonempty := ⟨b, hTfin.mem_toFinset.mpr hbT⟩
  let y : α := hTfin.toFinset.min' hTne
  have hyT : y ∈ T := hTfin.mem_toFinset.mp (Finset.min'_mem _ hTne)
  have hyB : y ∈ B := hB.ordConnected_rel ha hbB hyT.2.1 hyT.1.1.le hyT.1.2
  refine ⟨y, ⟨hyB, hyT.2.2⟩, hyT.1.1, fun z hz haz ↦ ?_⟩
  rcases le_or_gt z b with hzb | hbz
  · exact Finset.min'_le _ _ (hTfin.mem_toFinset.mpr ⟨⟨haz, hzb⟩, hz⟩)
  · exact hyT.1.2.trans hbz.le

/-- If `a` belongs to a `D`-block `B` and is not maximal in `B`, then `a` has an immediate
successor in `D`, which belongs to `B`. -/
theorem IsDBlock.exists_succ {D B : Set α} (hB : IsDBlock D B)
    {a : α} (ha : a ∈ B) (hgt : ∃ b ∈ B, a < b) :
    ∃ y ∈ B, a < y ∧ ∀ z ∈ D, a < z → y ≤ z := by
  have hgt' : ∃ b ∈ B \ ((∅ : Finset α) : Set α), a < b := by
    simpa using hgt
  simpa using hB.exists_succ_in_sdiff ∅ ha hgt'

/-- If `a` belongs to a `D`-block `B` and `B \ S` has an element strictly smaller than `a`, then
`a` has an immediate predecessor in `D \ S`, which belongs to `B \ S`. -/
theorem IsDBlock.exists_pred_in_sdiff {D B : Set α} (hB : IsDBlock D B) (S : Finset α)
    {a : α} (ha : a ∈ B) (hlt : ∃ b ∈ B \ (S : Set α), b < a) :
    ∃ y ∈ B \ (S : Set α), y < a ∧ ∀ z ∈ D \ (S : Set α), z < a → z ≤ y := by
  rcases hlt with ⟨b, ⟨hbB, hbS⟩, hba⟩
  let T : Set α := Set.Ico b a ∩ (D \ (S : Set α))
  have hTfin : T.Finite := (hB.finite_Icc_inter hbB ha).subset
    (fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2.1⟩)
  have hbT : b ∈ T := ⟨⟨le_rfl, hba⟩, hB.subset hbB, hbS⟩
  have hTne : hTfin.toFinset.Nonempty := ⟨b, hTfin.mem_toFinset.mpr hbT⟩
  let y : α := hTfin.toFinset.max' hTne
  have hyT : y ∈ T := hTfin.mem_toFinset.mp (Finset.max'_mem _ hTne)
  have hyB : y ∈ B := hB.ordConnected_rel hbB ha hyT.2.1 hyT.1.1 hyT.1.2.le
  refine ⟨y, ⟨hyB, hyT.2.2⟩, hyT.1.2, fun z hz hza ↦ ?_⟩
  rcases le_or_gt b z with hbz | hzb
  · exact Finset.le_max' _ _ (hTfin.mem_toFinset.mpr ⟨⟨hbz, hza⟩, hz⟩)
  · exact hzb.le.trans hyT.1.1

/-- If `a` belongs to a `D`-block `B` and is not minimal in `B`, then `a` has an immediate
predecessor in `D`, which belongs to `B`. -/
theorem IsDBlock.exists_pred {D B : Set α} (hB : IsDBlock D B)
    {a : α} (ha : a ∈ B) (hlt : ∃ b ∈ B, b < a) :
    ∃ y ∈ B, y < a ∧ ∀ z ∈ D, z < a → z ≤ y := by
  have hlt' : ∃ b ∈ B \ ((∅ : Finset α) : Set α), b < a := by
    simpa using hlt
  simpa using hB.exists_pred_in_sdiff ∅ ha hlt'

/-- For an infinite `D`-block `B` and any finite `S : Finset α`, `B` has a least element if and
only if `B \ S` has a least element. -/
theorem IsDBlock.exists_isLeast_sdiff_iff {D B : Set α} (hB : IsDBlock D B)
    (hinf : B.Infinite) (S : Finset α) :
    (∃ m, IsLeast B m) ↔ (∃ m, IsLeast (B \ (S : Set α)) m) := by
  constructor
  · rintro ⟨m, hmB, hmle⟩
    rcases (hinf.sdiff S.finite_toSet).nonempty with ⟨b, hbB, hbS⟩
    let T : Set α := Set.Icc m b ∩ (B \ (S : Set α))
    have hTfin : T.Finite := (hB.finite_Icc_inter_self hmB hbB).subset
      (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    have hbT : b ∈ T := ⟨⟨hmle hbB, le_rfl⟩, hbB, hbS⟩
    have hTne : hTfin.toFinset.Nonempty := ⟨b, hTfin.mem_toFinset.mpr hbT⟩
    let m' : α := hTfin.toFinset.min' hTne
    have hm'T : m' ∈ T := hTfin.mem_toFinset.mp (Finset.min'_mem _ hTne)
    refine ⟨m', hm'T.2, fun x hx ↦ ?_⟩
    rcases le_or_gt x b with hxb | hbx
    · exact Finset.min'_le _ _ (hTfin.mem_toFinset.mpr ⟨⟨hmle hx.1, hxb⟩, hx⟩)
    · exact hm'T.1.2.trans hbx.le
  · rintro ⟨m', hm'B, hm'le⟩
    let U : Set α := {m'} ∪ (B ∩ (S : Set α))
    have hUfin : U.Finite := (Set.finite_singleton m').union
      (S.finite_toSet.subset Set.inter_subset_right)
    have hm'U : m' ∈ U := Or.inl rfl
    have hUne : hUfin.toFinset.Nonempty := ⟨m', hUfin.mem_toFinset.mpr hm'U⟩
    let m : α := hUfin.toFinset.min' hUne
    have hmU : m ∈ U := hUfin.mem_toFinset.mp (Finset.min'_mem _ hUne)
    have hmB : m ∈ B := by
      rcases hmU with hmEq | ⟨hxB, _⟩
      · rw [Set.mem_singleton_iff.mp hmEq]
        exact hm'B.1
      · exact hxB
    have hmm' : m ≤ m' := Finset.min'_le _ _ (hUfin.mem_toFinset.mpr hm'U)
    refine ⟨m, hmB, fun x hxB ↦ ?_⟩
    by_cases hxS : x ∈ (S : Set α)
    · exact Finset.min'_le _ _ (hUfin.mem_toFinset.mpr (Or.inr ⟨hxB, hxS⟩))
    · exact hmm'.trans (hm'le ⟨hxB, hxS⟩)

/-- For an infinite `D`-block `B` and any finite `S : Finset α`, `B` has a greatest element if and
only if `B \ S` has a greatest element. -/
theorem IsDBlock.exists_isGreatest_sdiff_iff {D B : Set α} (hB : IsDBlock D B)
    (hinf : B.Infinite) (S : Finset α) :
    (∃ M, IsGreatest B M) ↔ (∃ M, IsGreatest (B \ (S : Set α)) M) := by
  constructor
  · rintro ⟨M, hMB, hMge⟩
    rcases (hinf.sdiff S.finite_toSet).nonempty with ⟨b, hbB, hbS⟩
    let T : Set α := Set.Icc b M ∩ (B \ (S : Set α))
    have hTfin : T.Finite := (hB.finite_Icc_inter_self hbB hMB).subset
      (fun x hx ↦ ⟨hx.1, hx.2.1⟩)
    have hbT : b ∈ T := ⟨⟨le_rfl, hMge hbB⟩, hbB, hbS⟩
    have hTne : hTfin.toFinset.Nonempty := ⟨b, hTfin.mem_toFinset.mpr hbT⟩
    let M' : α := hTfin.toFinset.max' hTne
    have hM'T : M' ∈ T := hTfin.mem_toFinset.mp (Finset.max'_mem _ hTne)
    refine ⟨M', hM'T.2, fun x hx ↦ ?_⟩
    rcases le_or_gt b x with hbx | hxb
    · exact Finset.le_max' _ _ (hTfin.mem_toFinset.mpr ⟨⟨hbx, hMge hx.1⟩, hx⟩)
    · exact hxb.le.trans hM'T.1.1
  · rintro ⟨M', hM'B, hM'ge⟩
    let U : Set α := {M'} ∪ (B ∩ (S : Set α))
    have hUfin : U.Finite := (Set.finite_singleton M').union
      (S.finite_toSet.subset Set.inter_subset_right)
    have hM'U : M' ∈ U := Or.inl rfl
    have hUne : hUfin.toFinset.Nonempty := ⟨M', hUfin.mem_toFinset.mpr hM'U⟩
    let M : α := hUfin.toFinset.max' hUne
    have hMU : M ∈ U := hUfin.mem_toFinset.mp (Finset.max'_mem _ hUne)
    have hMB : M ∈ B := by
      rcases hMU with hMEq | ⟨hxB, _⟩
      · rw [Set.mem_singleton_iff.mp hMEq]
        exact hM'B.1
      · exact hxB
    have hM'M : M' ≤ M := Finset.le_max' _ _ (hUfin.mem_toFinset.mpr hM'U)
    refine ⟨M, hMB, fun x hxB ↦ ?_⟩
    by_cases hxS : x ∈ (S : Set α)
    · exact Finset.le_max' _ _ (hUfin.mem_toFinset.mpr (Or.inr ⟨hxB, hxS⟩))
    · exact (hM'ge ⟨hxB, hxS⟩).trans hM'M

end Basic

section OrderIso

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private lemma finite_uIcc_inter_iff_subtype {D : Set α} (a b : ↥D) :
    (Set.uIcc a.val b.val ∩ D).Finite ↔ (Set.uIcc a b : Set ↥D).Finite := by
  have heq : (Subtype.val : ↥D → α) '' (Set.uIcc a b : Set ↥D) = Set.uIcc a.val b.val ∩ D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa [Set.mem_uIcc] using hy, y.property⟩
    · rintro ⟨hx, hxD⟩
      refine ⟨⟨x, hxD⟩, ?_, rfl⟩
      rw [Set.mem_uIcc] at hx ⊢
      exact hx
  rw [← heq]
  exact Set.finite_image_iff Subtype.val_injective.injOn

/-- An order isomorphism `e : ↥D₁ ≃o ↥D₂` preserves and reflects
`PaperLib.Order.FiniteIntervalRel`. -/
theorem finiteIntervalRel_map_iff {D₁ : Set α} {D₂ : Set β} (e : ↥D₁ ≃o ↥D₂) (a b : ↥D₁) :
    FiniteIntervalRel D₂ (e a).val (e b).val ↔ FiniteIntervalRel D₁ a.val b.val := by
  rw [finiteIntervalRel_iff, finiteIntervalRel_iff,
    finite_uIcc_inter_iff_subtype, finite_uIcc_inter_iff_subtype]
  have heq : (e '' (Set.uIcc a b : Set ↥D₁)) = Set.uIcc (e a) (e b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Set.mem_uIcc] using hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa [Set.mem_uIcc, OrderIso.le_symm_apply, OrderIso.symm_apply_le] using hy
  rw [← heq]
  exact Set.finite_image_iff e.injective.injOn

private lemma isDBlock_image_of_isDBlock {D₁ : Set α} {D₂ : Set β} (e : ↥D₁ ≃o ↥D₂)
    {B : Set ↥D₁} (hB : IsDBlock D₁ ((Subtype.val : ↥D₁ → α) '' B)) :
    IsDBlock D₂ ((Subtype.val : ↥D₂ → β) '' (e '' B)) := by
  rcases hB with ⟨a, haD, ha⟩
  refine ⟨(e ⟨a, haD⟩).val, (e ⟨a, haD⟩).property, ?_⟩
  ext y
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    have hu' : u.val ∈ dBlockOf D₁ a := ha ▸ ⟨u, hu, rfl⟩
    exact ⟨(e u).property, (finiteIntervalRel_map_iff e ⟨a, haD⟩ u).mpr hu'.2⟩
  · rintro ⟨hyD, hrel⟩
    let u : ↥D₁ := e.symm ⟨y, hyD⟩
    have hrel' : FiniteIntervalRel D₁ a u.val :=
      (finiteIntervalRel_map_iff e ⟨a, haD⟩ u).mp (by simpa [u] using hrel)
    rcases (ha.symm ▸ ⟨u.property, hrel'⟩ : u.val ∈ (Subtype.val : ↥D₁ → α) '' B) with ⟨w, hw, hwu⟩
    exact ⟨e w, ⟨w, hw, rfl⟩, by simp [Subtype.ext hwu, u]⟩

/-- An order isomorphism `e : ↥D₁ ≃o ↥D₂` preserves and reflects the property of being a block. -/
theorem isDBlock_image_iff {D₁ : Set α} {D₂ : Set β} (e : ↥D₁ ≃o ↥D₂) (B : Set ↥D₁) :
    IsDBlock D₂ ((Subtype.val : ↥D₂ → β) '' (e '' B)) ↔
      IsDBlock D₁ ((Subtype.val : ↥D₁ → α) '' B) := by
  refine ⟨fun h ↦ ?_, isDBlock_image_of_isDBlock e⟩
  have heq : e.symm '' (e '' B) = B := by
    ext u
    simp
  simpa [heq] using isDBlock_image_of_isDBlock e.symm h

/-- The image of a `D₁`-block under an order isomorphism `e : ↥D₁ ≃o ↥D₂` is a `D₂`-block. -/
theorem IsDBlock.image_orderIso {D₁ : Set α} {D₂ : Set β} {B : Set α}
    (hB : IsDBlock D₁ B) (e : ↥D₁ ≃o ↥D₂) :
    IsDBlock D₂ ((Subtype.val : ↥D₂ → β) '' (e '' ((Subtype.val : ↥D₁ → α) ⁻¹' B))) := by
  rw [isDBlock_image_iff e, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hB.subset]
  exact hB

/-- An ambient order isomorphism `e : α ≃o β` preserves and reflects
`PaperLib.Order.FiniteIntervalRel`. -/
theorem finiteIntervalRel_orderIso_iff (e : α ≃o β) (D : Set α) (a b : α) :
    FiniteIntervalRel (e '' D) (e a) (e b) ↔ FiniteIntervalRel D a b := by
  rw [finiteIntervalRel_iff, finiteIntervalRel_iff]
  have heq : e '' (Set.uIcc a b ∩ D) = Set.uIcc (e a) (e b) ∩ e '' D := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
      exact ⟨by simpa [Set.mem_uIcc] using hx, x, hxD, rfl⟩
    · rintro ⟨hy, x, hxD, rfl⟩
      exact ⟨x, ⟨by simpa [Set.mem_uIcc] using hy, hxD⟩, rfl⟩
  rw [← heq]
  exact Set.finite_image_iff e.injective.injOn

/-- An ambient order isomorphism `e : α ≃o β` preserves and reflects `PaperLib.Order.IsDBlock`. -/
theorem isDBlock_orderIso_image_iff (e : α ≃o β) (D B : Set α) :
    IsDBlock (e '' D) (e '' B) ↔ IsDBlock D B := by
  have hd : ∀ a : α, e '' dBlockOf D a = dBlockOf (e '' D) (e a) := by
    intro a
    ext y
    constructor
    · rintro ⟨x, ⟨hxD, hrel⟩, rfl⟩
      exact ⟨⟨x, hxD, rfl⟩, (finiteIntervalRel_orderIso_iff e D a x).mpr hrel⟩
    · rintro ⟨⟨x, hxD, rfl⟩, hrel⟩
      exact ⟨x, ⟨hxD, (finiteIntervalRel_orderIso_iff e D a x).mp hrel⟩, rfl⟩
  constructor
  · rintro ⟨b, ⟨a, haD, rfl⟩, hB⟩
    refine ⟨a, haD, e.injective.image_injective ?_⟩
    rw [hB, hd a]
  · rintro ⟨a, haD, rfl⟩
    exact ⟨e a, ⟨a, haD, rfl⟩, hd a⟩

end OrderIso

section Witnesses

/-- Non-vacuity witness: there exists a finite `D`-block in `ℤ`. -/
theorem exists_isDBlock_finite : ∃ D B : Set ℤ, IsDBlock D B ∧ B.Finite := by
  refine ⟨({0, 1} : Set ℤ), ({0, 1} : Set ℤ), ⟨0, Set.mem_insert 0 {1}, ?_⟩,
    Set.toFinite ({0, 1} : Set ℤ)⟩
  ext x
  simp only [mem_dBlockOf_iff, iff_self_and]
  intro _
  exact finiteIntervalRel_of_finite (Set.toFinite ({0, 1} : Set ℤ)) 0 x

/-- Non-vacuity witness: there exists an infinite `D`-block in `ℤ`. -/
theorem exists_isDBlock_infinite : ∃ D B : Set ℤ, IsDBlock D B ∧ B.Infinite := by
  refine ⟨Set.univ, Set.univ, ⟨0, trivial, ?_⟩, Set.infinite_univ⟩
  ext x
  simp only [Set.mem_univ, mem_dBlockOf_iff, true_and, true_iff, finiteIntervalRel_iff,
    Set.inter_univ]
  exact Set.finite_Icc (min 0 x) (max 0 x)

/-- Non-tautology witness: there exists a nonempty subset `B ⊆ D` in `ℤ` that is not a
`D`-block. -/
theorem exists_not_isDBlock : ∃ D B : Set ℤ, B.Nonempty ∧ B ⊆ D ∧ ¬ IsDBlock D B := by
  refine ⟨Set.univ, {0}, Set.singleton_nonempty 0, Set.subset_univ _, ?_⟩
  intro hB
  have h1 : (1 : ℤ) ∈ ({0} : Set ℤ) := by
    rw [hB.eq_dBlockOf (Set.mem_singleton (0 : ℤ)), mem_dBlockOf_iff]
    refine ⟨trivial, ?_⟩
    rw [finiteIntervalRel_iff, Set.inter_univ]
    exact Set.finite_Icc (min (0 : ℤ) 1) (max (0 : ℤ) 1)
  exact one_ne_zero (Set.mem_singleton_iff.mp h1)

/-- Non-tautology witness: `PaperLib.Order.FiniteIntervalRel` fails for `0 < 1` in
`Set.univ : Set ℚ`. -/
theorem exists_not_finiteIntervalRel :
    ∃ D : Set ℚ, ∃ a b : ℚ, a ∈ D ∧ b ∈ D ∧ a < b ∧ ¬ FiniteIntervalRel D a b := by
  refine ⟨Set.univ, 0, 1, trivial, trivial, zero_lt_one, ?_⟩
  rw [finiteIntervalRel_iff_Icc zero_le_one, Set.inter_univ]
  exact Set.Icc_infinite zero_lt_one

end Witnesses

end PaperLib.Order
