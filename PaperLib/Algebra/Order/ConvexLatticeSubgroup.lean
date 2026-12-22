module

public import PaperLib.Algebra.Order.LatticeGroup.Basic
public import PaperLib.Algebra.Order.LatticeGroup.Hom
public import PaperLib.Algebra.Order.LatticeGroup.Product
public import TauCeti.Algebra.Order.Group.ConvexSubgroup.Basic

import Mathlib.Order.Zorn

/-!
# Convex $\ell$-Subgroups, Polars, Holland's Coset-Lattice Theorem, and Prime $\ell$-Ideals

This module develops the subgroup, ideal, polar, quotient, and prime-ideal theory of
not-necessarily-commutative additive lattice-ordered groups
(`[AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]`):
- Convex $\ell$-subgroups (`AddSubgroup.IsConvexLatticeSubgroup`), solidness (`|x| ≤ |y|`),
  bridges to `LatticeOrderedAddCommGroup.IsSolid`, `Set.OrdConnected`, and
  `TauCeti.ConvexSubgroup`, plus the antidiagonal counterexample `AddSubgroup.antiDiagInt` on
  `ℤ × ℤ` separating `OrdConnected` from `IsConvexLatticeSubgroup`;
- $\ell$-ideals (`AddSubgroup.IsLatticeIdeal`), kernels and ranges of `LatticeAddMonoidHom`,
  polars (`AddSubgroup.polar`), intersections and directed suprema, and principal $\ell$-ideals
  (`AddSubgroup.principalLatticeIdeal`) characterizing `Order.IsStrongOrderUnit`;
- Holland's coset-lattice theorem (`QuotientAddGroup.instLattice`), quotient $\ell$-groups modulo
  $\ell$-ideals, universal lifting, and the First Isomorphism Theorem
  (`LatticeAddMonoidHom.quotientKerEquivRange`);
- Prime $\ell$-ideals (`AddSubgroup.IsPrimeLatticeIdeal`), total-order quotient characterization,
  non-commutative Zorn avoidance, and prime separation in commutative $\ell$-groups.

## Main declarations

- `AddSubgroup.IsConvexLatticeSubgroup`, `AddSubgroup.IsLatticeIdeal`,
  `AddSubgroup.isConvexLatticeSubgroup_iff_abs_le`,
  `AddSubgroup.isConvexLatticeSubgroup_iff_isSolid`,
  `AddSubgroup.IsConvexLatticeSubgroup.toConvexSubgroup`,
  `AddSubgroup.antiDiagInt`.
- `AddSubgroup.polar`, `AddSubgroup.polar_polar_polar`, `AddSubgroup.principalLatticeIdeal`,
  `Order.isStrongOrderUnit_iff_principalLatticeIdeal_eq_top`.
- `QuotientAddGroup.instLattice`, `LatticeAddMonoidHom.mkQ`, `LatticeAddMonoidHom.quotientLift`,
  `LatticeAddMonoidHom.quotientKerEquivRange`.
- `AddSubgroup.IsPrimeLatticeIdeal`, `QuotientAddGroup.isTotal_iff`,
  `AddSubgroup.isLatticeIdeal_prime_tfae`, `AddSubgroup.exists_maximal_isLatticeIdeal_notMem`,
  `AddSubgroup.exists_isPrimeLatticeIdeal_notMem`, `AddSubgroup.sInf_isPrimeLatticeIdeal_eq_bot`.

## References

* Ivan Emelyanenkov, Eduard Emelyanov, *Relative uniform convergence and Archimedean property in
  pre-ordered vector spaces and Abelian groups*, arXiv:2602.16419 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace AddSubgroup
section ConvexLatticeSubgroupDefs
/-- An additive subgroup `H` of a lattice-ordered group `G` is a *convex $\ell$-subgroup* if it is
closed under `⊔` and order-convex on nonnegative elements (`0 ≤ x ≤ y → y ∈ H → x ∈ H`). -/
class IsConvexLatticeSubgroup (G : Type*) [AddGroup G] [Lattice G] (H : AddSubgroup G) : Prop where
  /-- Closure under binary suprema. -/
  sup_mem' : ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a ⊔ b ∈ H
  /-- Convexity on nonnegative elements. -/
  mem_of_nonneg_of_le' : ∀ ⦃x y : G⦄, 0 ≤ x → x ≤ y → y ∈ H → x ∈ H

/-- Unfolding characterization of `AddSubgroup.IsConvexLatticeSubgroup`. -/
@[simp, grind =]
theorem isConvexLatticeSubgroup_iff {G : Type*} [AddGroup G] [Lattice G] {H : AddSubgroup G} :
    IsConvexLatticeSubgroup G H ↔
      (∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a ⊔ b ∈ H) ∧
      (∀ ⦃x y : G⦄, 0 ≤ x → x ≤ y → y ∈ H → x ∈ H) :=
  ⟨fun h ↦ ⟨h.sup_mem', h.mem_of_nonneg_of_le'⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- An additive subgroup `I` of `G` is an *$\ell$-ideal* if it is normal and a convex
$\ell$-subgroup. -/
class IsLatticeIdeal (G : Type*) [AddGroup G] [Lattice G] (I : AddSubgroup G) : Prop
    extends I.Normal, IsConvexLatticeSubgroup G I

/-- Unfolding characterization of `AddSubgroup.IsLatticeIdeal`. -/
@[simp, grind =]
theorem isLatticeIdeal_iff {G : Type*} [AddGroup G] [Lattice G] {I : AddSubgroup G} :
    IsLatticeIdeal G I ↔ I.Normal ∧ IsConvexLatticeSubgroup G I :=
  ⟨fun h ↦ ⟨h.toNormal, h.toIsConvexLatticeSubgroup⟩,
   fun ⟨hn, hc⟩ ↦ { toNormal := hn, __ := hc }⟩

/-- `⊤` is a convex $\ell$-subgroup. -/
instance instIsConvexLatticeSubgroupTop (G : Type*) [AddGroup G] [Lattice G] :
    IsConvexLatticeSubgroup G (⊤ : AddSubgroup G) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

/-- `⊤` is an $\ell$-ideal. -/
instance instIsLatticeIdealTop (G : Type*) [AddGroup G] [Lattice G] :
    IsLatticeIdeal G (⊤ : AddSubgroup G) where

/-- `⊥` is a convex $\ell$-subgroup. -/
instance instIsConvexLatticeSubgroupBot (G : Type*) [AddGroup G] [Lattice G] :
    IsConvexLatticeSubgroup G (⊥ : AddSubgroup G) where
  sup_mem' a b ha hb := by rw [mem_bot] at ha hb ⊢; rw [ha, hb, sup_idem]
  mem_of_nonneg_of_le' _ _ hx hxy hy := by
    rw [mem_bot] at hy ⊢; exact le_antisymm (hxy.trans hy.le) hx

/-- `⊥` is an $\ell$-ideal. -/
instance instIsLatticeIdealBot (G : Type*) [AddGroup G] [Lattice G] :
    IsLatticeIdeal G (⊥ : AddSubgroup G) where

/-- In a commutative lattice-ordered group, every convex $\ell$-subgroup is an $\ell$-ideal. -/
theorem IsConvexLatticeSubgroup.toIsLatticeIdeal {A : Type*} [AddCommGroup A] [Lattice A]
    (I : AddSubgroup A) [IsConvexLatticeSubgroup A I] : IsLatticeIdeal A I where
  conj_mem n hn g := by simpa [add_comm g n] using hn

/-- An $\ell$-ideal is invariant under conjugation `-g + x + g`. -/
theorem IsLatticeIdeal.conj_neg_add_mem {G : Type*} [AddGroup G] [Lattice G] {I : AddSubgroup G}
    [hI : IsLatticeIdeal G I] (g : G) {x : G} (hx : x ∈ I) : -g + x + g ∈ I := by
  simpa using hI.toNormal.conj_mem x hx (-g)

/-- The even integers `2ℤ` do not form a convex $\ell$-subgroup of `ℤ`. -/
theorem not_isConvexLatticeSubgroup_zmultiples_two_int :
    ¬ IsConvexLatticeSubgroup ℤ (zmultiples (2 : ℤ)) := by
  intro h
  have h1 : (1 : ℤ) ∈ zmultiples (2 : ℤ) :=
    h.mem_of_nonneg_of_le' (x := 1) (y := 2) (by decide) (by decide) (mem_zmultiples 2)
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp h1
  rw [zsmul_eq_mul] at hk; omega

/-- The even integers `2ℤ` do not form an $\ell$-ideal of `ℤ`. -/
theorem not_isLatticeIdeal_zmultiples_two_int :
    ¬ IsLatticeIdeal ℤ (zmultiples (2 : ℤ)) :=
  fun h ↦ not_isConvexLatticeSubgroup_zmultiples_two_int h.toIsConvexLatticeSubgroup

namespace IsConvexLatticeSubgroup
variable {G : Type*} [AddGroup G] [Lattice G] {H : AddSubgroup G} [IsConvexLatticeSubgroup G H]
/-- A convex $\ell$-subgroup is closed under binary suprema. -/
theorem sup_mem {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a ⊔ b ∈ H := sup_mem' ha hb

/-- A convex $\ell$-subgroup is order-convex on the nonnegative cone. -/
theorem mem_of_nonneg_of_le {x y : G} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ H) : x ∈ H :=
  mem_of_nonneg_of_le' hx hxy hy

/-- A convex $\ell$-subgroup is closed under positive parts. -/
theorem posPart_mem {a : G} (ha : a ∈ H) : a⁺ ∈ H := sup_mem ha H.zero_mem

/-- A convex $\ell$-subgroup is closed under negative parts. -/
theorem negPart_mem {a : G} (ha : a ∈ H) : a⁻ ∈ H := sup_mem (H.neg_mem ha) H.zero_mem

/-- A convex $\ell$-subgroup is closed under absolute values. -/
theorem abs_mem {a : G} (ha : a ∈ H) : |a| ∈ H := sup_mem ha (H.neg_mem ha)
end IsConvexLatticeSubgroup
end ConvexLatticeSubgroupDefs

section OrdConnectedBridge
variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G]
namespace IsConvexLatticeSubgroup
/-- Every convex $\ell$-subgroup of a left-monotone lattice-ordered group is `OrdConnected`. -/
theorem ordConnected (H : AddSubgroup G) [IsConvexLatticeSubgroup G H] :
    (H : Set G).OrdConnected := by
  refine ⟨fun a ha b hb x ⟨hax, hxb⟩ ↦ ?_⟩
  have h0 : 0 ≤ -a + x := by simpa using add_le_add_right hax (-a)
  have hmem : -a + x ∈ H := IsConvexLatticeSubgroup.mem_of_nonneg_of_le h0
    (add_le_add_right hxb (-a)) (H.add_mem (H.neg_mem ha) hb)
  simpa [add_assoc] using H.add_mem ha hmem

/-- View a convex $\ell$-subgroup `H` of `G` as a `TauCeti.ConvexSubgroup (Multiplicative G)`. -/
def toConvexSubgroup (H : AddSubgroup G) [IsConvexLatticeSubgroup G H] :
    TauCeti.ConvexSubgroup (Multiplicative G) :=
  ⟨AddSubgroup.toSubgroup H,
    ⟨fun _ ha _ hb _ hz ↦ (ordConnected H).out ha hb hz⟩⟩

/-- Definitional unfolding of `AddSubgroup.IsConvexLatticeSubgroup.toConvexSubgroup`. -/
lemma toConvexSubgroup_def (H : AddSubgroup G) [IsConvexLatticeSubgroup G H] :
    toConvexSubgroup H = ⟨AddSubgroup.toSubgroup H,
      ⟨fun _ ha _ hb _ hz ↦ (ordConnected H).out ha hb hz⟩⟩ := rfl

/-- Membership characterization for `AddSubgroup.IsConvexLatticeSubgroup.toConvexSubgroup`. -/
@[simp, grind =] lemma mem_toConvexSubgroup_iff (H : AddSubgroup G) [IsConvexLatticeSubgroup G H]
    {x : Multiplicative G} : x ∈ toConvexSubgroup H ↔ Multiplicative.toAdd x ∈ H := Iff.rfl
end IsConvexLatticeSubgroup
end OrdConnectedBridge

section SolidnessAndCounterexample
variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
namespace IsConvexLatticeSubgroup
/-- A convex $\ell$-subgroup of an $\ell$-group is closed under binary infima. -/
theorem inf_mem {H : AddSubgroup G} [IsConvexLatticeSubgroup G H] {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a ⊓ b ∈ H := by
  have h : -((-a) ⊔ (-b)) ∈ H := H.neg_mem (sup_mem (H.neg_mem ha) (H.neg_mem hb))
  rwa [← neg_inf, neg_neg] at h

/-- Solidness of a convex $\ell$-subgroup: `|x| ≤ |y|` and `y ∈ H` imply `x ∈ H`. -/
theorem mem_of_abs_le {H : AddSubgroup G} [IsConvexLatticeSubgroup G H] {x y : G}
    (hxy : |x| ≤ |y|) (hy : y ∈ H) : x ∈ H := by
  have hy_abs : |y| ∈ H := abs_mem hy
  have hx_pos : x⁺ ∈ H := mem_of_nonneg_of_le (posPart_nonneg x)
    ((sup_le (le_abs_self x) (abs_nonneg x)).trans hxy) hy_abs
  have hx_neg : x⁻ ∈ H := mem_of_nonneg_of_le (negPart_nonneg x)
    ((sup_le (neg_le_abs x) (abs_nonneg x)).trans hxy) hy_abs
  rw [← posPart_sub_negPart x]; exact H.sub_mem hx_pos hx_neg

/-- An element belongs to a convex $\ell$-subgroup iff its absolute value does. -/
@[simp] theorem abs_mem_iff {H : AddSubgroup G} [IsConvexLatticeSubgroup G H] {a : G} :
    |a| ∈ H ↔ a ∈ H := ⟨fun ha ↦ mem_of_abs_le (by rw [abs_abs]) ha, abs_mem⟩

/-- Every convex $\ell$-subgroup of a commutative $\ell$-group satisfies `IsSolid`. -/
theorem isSolid {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (H : AddSubgroup A) [IsConvexLatticeSubgroup A H] :
    LatticeOrderedAddCommGroup.IsSolid (H : Set A) := fun _ hx _ hyx ↦ mem_of_abs_le hyx hx
end IsConvexLatticeSubgroup

/-- Solidness characterization: `IsConvexLatticeSubgroup G H ↔ ∀ x y, |x| ≤ |y| → y ∈ H → x ∈ H`. -/
theorem isConvexLatticeSubgroup_iff_abs_le {H : AddSubgroup G} :
    IsConvexLatticeSubgroup G H ↔ ∀ ⦃x y : G⦄, |x| ≤ |y| → y ∈ H → x ∈ H := by
  refine ⟨fun _ _ _ hxy hy ↦ IsConvexLatticeSubgroup.mem_of_abs_le hxy hy, fun hsolid ↦ ?_⟩
  refine ⟨fun a b ha hb ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have ha' : |a| ∈ H := hsolid (by rw [abs_abs]) ha
    have hb' : |b| ∈ H := hsolid (by rw [abs_abs]) hb
    have hab_bound : |a ⊔ b| ≤ |(|a| + |b|)| := by
      refine (sup_le ?_ ?_).trans (le_abs_self (|a| + |b|))
      · exact sup_le ((le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b)))
          ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a)))
      · rw [neg_sup]
        exact inf_le_left.trans ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg b)))
    exact hsolid hab_bound (H.add_mem ha' hb')
  · exact hsolid ((abs_of_nonneg hx).trans_le (hxy.trans (le_abs_self y))) hy

/-- Bridge to `LatticeOrderedAddCommGroup.IsSolid` for commutative $\ell$-groups. -/
theorem isConvexLatticeSubgroup_iff_isSolid {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {H : AddSubgroup A} :
    IsConvexLatticeSubgroup A H ↔ LatticeOrderedAddCommGroup.IsSolid (H : Set A) :=
  isConvexLatticeSubgroup_iff_abs_le.trans
    ⟨fun h _ hx _ hyx ↦ h hyx hx, fun h _ _ hxy hy ↦ h hy hxy⟩

/-- Antidiagonal subgroup `Δ = {(n, -n) | n ∈ ℤ} = {p : ℤ × ℤ | p.1 + p.2 = 0}` on `ℤ × ℤ`. -/
def antiDiagInt : AddSubgroup (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | p.1 + p.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} (ha : a.1 + a.2 = 0) (hb : b.1 + b.2 = 0) :=
    show (a.1 + b.1) + (a.2 + b.2) = 0 by omega
  neg_mem' {a} (ha : a.1 + a.2 = 0) := show -a.1 + -a.2 = 0 by omega

/-- Definitional unfolding of `AddSubgroup.antiDiagInt`. -/
lemma antiDiagInt_def : antiDiagInt =
    ⟨⟨⟨{p : ℤ × ℤ | p.1 + p.2 = 0}, antiDiagInt.add_mem'⟩, rfl⟩, antiDiagInt.neg_mem'⟩ := rfl

/-- Membership characterization of `AddSubgroup.antiDiagInt`. -/
@[simp, grind =] theorem mem_antiDiagInt_iff {p : ℤ × ℤ} :
    p ∈ antiDiagInt ↔ p.1 + p.2 = 0 := Iff.rfl

/-- `AddSubgroup.antiDiagInt` is order-connected (`OrdConnected`) on `ℤ × ℤ`. -/
theorem ordConnected_antiDiagInt : (antiDiagInt : Set (ℤ × ℤ)).OrdConnected := by
  refine ⟨fun a ha b hb x ⟨hax, hxb⟩ ↦ ?_⟩
  simp only [SetLike.mem_coe, mem_antiDiagInt_iff] at ha hb ⊢
  have h1 := hax.1; have h2 := hax.2; have h3 := hxb.1; have h4 := hxb.2; omega

/-- `AddSubgroup.antiDiagInt` is not a convex $\ell$-subgroup of `ℤ × ℤ` because
`(1, -1) ⊔ (0, 0) = (1, 0) ∉ antiDiagInt`. -/
theorem not_isConvexLatticeSubgroup_antiDiagInt :
    ¬ IsConvexLatticeSubgroup (ℤ × ℤ) antiDiagInt := by
  intro h
  have hmem : ((1, -1) : ℤ × ℤ) ⊔ (0, 0) ∈ antiDiagInt :=
    h.sup_mem' (mem_antiDiagInt_iff.mpr rfl) (mem_antiDiagInt_iff.mpr rfl)
  rw [mem_antiDiagInt_iff] at hmem; revert hmem; decide
end SolidnessAndCounterexample
end AddSubgroup

namespace LatticeAddMonoidHom
section KerAndRange
variable {G H : Type*} [AddGroup G] [Lattice G] [AddGroup H] [Lattice H]
/-- The kernel `(f : G →+ H).ker` of a `LatticeAddMonoidHom` is a convex $\ell$-subgroup. -/
instance instIsConvexLatticeSubgroupKer (f : LatticeAddMonoidHom G H) :
    AddSubgroup.IsConvexLatticeSubgroup G (f : G →+ H).ker where
  sup_mem' a b ha hb := by
    rw [AddMonoidHom.mem_ker] at ha hb ⊢; change f (a ⊔ b) = 0
    rw [map_sup, show f a = 0 from ha, show f b = 0 from hb, sup_idem]
  mem_of_nonneg_of_le' x y hx hxy hy := by
    rw [AddMonoidHom.mem_ker] at hy ⊢; change f x = 0
    refine le_antisymm ?_ (by simpa using OrderHomClass.mono f hx)
    have hfy : f y = 0 := hy
    simpa [hfy] using OrderHomClass.mono f hxy

/-- The kernel `(f : G →+ H).ker` of a `LatticeAddMonoidHom` is an $\ell$-ideal. -/
instance instIsLatticeIdealKer (f : LatticeAddMonoidHom G H) :
    AddSubgroup.IsLatticeIdeal G (f : G →+ H).ker where
  toNormal := (f : G →+ H).normal_ker

/-- Induced sublattice structure on the additive range `(f : G →+ H).range`. -/
instance instLatticeRange (f : LatticeAddMonoidHom G H) : Lattice (f : G →+ H).range where
  sup a b := ⟨a.val ⊔ b.val, by
    obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
    exact ⟨x ⊔ y, by change f (x ⊔ y) = _; rw [map_sup]; exact congrArg₂ (· ⊔ ·) hx hy⟩⟩
  inf a b := ⟨a.val ⊓ b.val, by
    obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
    exact ⟨x ⊓ y, by change f (x ⊓ y) = _; rw [map_inf]; exact congrArg₂ (· ⊓ ·) hx hy⟩⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

/-- Coercion of a binary supremum in `(f : G →+ H).range` to `H`. -/
@[simp, grind =] lemma coe_sup_range (f : LatticeAddMonoidHom G H) (a b : (f : G →+ H).range) :
    ((a ⊔ b : (f : G →+ H).range) : H) = (a : H) ⊔ (b : H) := rfl

/-- Coercion of a binary infimum in `(f : G →+ H).range` to `H`. -/
@[simp, grind =] lemma coe_inf_range (f : LatticeAddMonoidHom G H) (a b : (f : G →+ H).range) :
    ((a ⊓ b : (f : G →+ H).range) : H) = (a : H) ⊓ (b : H) := rfl

/-- Left translation monotonicity on `(f : G →+ H).range`. -/
instance instAddLeftMonoRange [AddLeftMono H] (f : LatticeAddMonoidHom G H) :
    AddLeftMono (f : G →+ H).range where
  elim a _ _ h := add_le_add_right (Subtype.coe_le_coe.mpr h) (a : H)

/-- Right translation monotonicity on `(f : G →+ H).range`. -/
instance instAddRightMonoRange [AddRightMono H] (f : LatticeAddMonoidHom G H) :
    AddRightMono (f : G →+ H).range where
  elim a _ _ h := add_le_add_left (Subtype.coe_le_coe.mpr h) (a : H)
end KerAndRange
end LatticeAddMonoidHom

namespace AddSubgroup
section PolarsAndCompleteness
variable {G : Type*} [AddGroup G] [Lattice G]
/-- Arbitrary intersection (`sInf`) of convex $\ell$-subgroups is a convex $\ell$-subgroup. -/
theorem isConvexLatticeSubgroup_sInf {S : Set (AddSubgroup G)}
    (hS : ∀ H ∈ S, IsConvexLatticeSubgroup G H) : IsConvexLatticeSubgroup G (sInf S) where
  sup_mem' a b ha hb := by
    rw [mem_sInf] at ha hb ⊢; exact fun H hH ↦ (hS H hH).sup_mem' (ha H hH) (hb H hH)
  mem_of_nonneg_of_le' x y hx hxy hy := by
    rw [mem_sInf] at hy ⊢; exact fun H hH ↦ (hS H hH).mem_of_nonneg_of_le' hx hxy (hy H hH)

/-- Arbitrary intersection (`sInf`) of $\ell$-ideals is an $\ell$-ideal. -/
theorem isLatticeIdeal_sInf {S : Set (AddSubgroup G)} (hS : ∀ I ∈ S, IsLatticeIdeal G I) :
    IsLatticeIdeal G (sInf S) :=
  { __ := isConvexLatticeSubgroup_sInf fun I hI ↦ (hS I hI).toIsConvexLatticeSubgroup
    conj_mem := fun {n} hn g ↦ mem_sInf.mpr fun I hI ↦
      @(hS I hI).conj_mem n (mem_sInf.mp hn I hI) g }

/-- Directed supremum (`sSup`) of a nonempty directed family of convex $\ell$-subgroups is a convex
$\ell$-subgroup. -/
theorem isConvexLatticeSubgroup_sSup_of_directedOn {S : Set (AddSubgroup G)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (hS : ∀ H ∈ S, IsConvexLatticeSubgroup G H) :
    IsConvexLatticeSubgroup G (sSup S) where
  sup_mem' a b ha hb := by
    rw [mem_sSup_of_directedOn hne hdir] at ha hb ⊢
    obtain ⟨H₁, hH₁, ha₁⟩ := ha; obtain ⟨H₂, hH₂, hb₂⟩ := hb
    obtain ⟨K, hK, hle₁, hle₂⟩ := hdir H₁ hH₁ H₂ hH₂
    exact ⟨K, hK, (hS K hK).sup_mem' (hle₁ ha₁) (hle₂ hb₂)⟩
  mem_of_nonneg_of_le' x y hx hxy hy := by
    rw [mem_sSup_of_directedOn hne hdir] at hy ⊢
    obtain ⟨H, hH, hyH⟩ := hy; exact ⟨H, hH, (hS H hH).mem_of_nonneg_of_le' hx hxy hyH⟩

/-- Directed supremum (`sSup`) of a nonempty directed family of $\ell$-ideals is an $\ell$-ideal. -/
theorem isLatticeIdeal_sSup_of_directedOn {S : Set (AddSubgroup G)} (hne : S.Nonempty)
    (hdir : DirectedOn (· ≤ ·) S) (hS : ∀ I ∈ S, IsLatticeIdeal G I) :
    IsLatticeIdeal G (sSup S) :=
  { __ := isConvexLatticeSubgroup_sSup_of_directedOn hne hdir
      fun I hI ↦ (hS I hI).toIsConvexLatticeSubgroup
    conj_mem := fun {n} hn g ↦ by
      rw [mem_sSup_of_directedOn hne hdir] at hn ⊢
      obtain ⟨I, hI, hnI⟩ := hn; exact ⟨I, hI, @(hS I hI).conj_mem n hnI g⟩ }

section Polars
variable [AddLeftMono G] [AddRightMono G]
/-- Polar subgroup `s⊥ = {g : G | ∀ x ∈ s, |g| ⊓ |x| = 0}` of a subset `s : Set G`. -/
def polar (s : Set G) : AddSubgroup G where
  carrier := {g : G | ∀ x ∈ s, |g| ⊓ |x| = 0}
  zero_mem' x _ := by simp [abs_nonneg x]
  add_mem' {a b} ha hb x hx := by
    refine le_antisymm ?_ (le_inf (abs_nonneg (a + b)) (abs_nonneg x))
    have h1 := inf_le_inf_right |x| (abs_add_le_triple a b)
    have h2 := inf_add_le_add_inf (add_nonneg (abs_nonneg a) (abs_nonneg b))
      (abs_nonneg a) (abs_nonneg x)
    have h3 := inf_add_le_add_inf (abs_nonneg a) (abs_nonneg b) (abs_nonneg x)
    calc |a + b| ⊓ |x| ≤ ((|a| + |b|) ⊓ |x|) + (|a| ⊓ |x|) := h1.trans h2
      _ ≤ (|a| ⊓ |x|) + (|b| ⊓ |x|) + (|a| ⊓ |x|) := add_le_add_left h3 _
      _ = 0 := by rw [ha x hx, hb x hx, add_zero, add_zero]
  neg_mem' {a} ha x hx := by simpa [abs_neg] using ha x hx

/-- Membership characterization of `AddSubgroup.polar s`. -/
@[simp, grind =] theorem mem_polar_iff {s : Set G} {g : G} :
    g ∈ polar s ↔ ∀ x ∈ s, |g| ⊓ |x| = 0 := Iff.rfl

/-- Definitional unfolding of `AddSubgroup.polar s`. -/
lemma polar_def (s : Set G) : polar s =
    ⟨⟨⟨{g : G | ∀ x ∈ s, |g| ⊓ |x| = 0}, (polar s).add_mem'⟩, (polar s).zero_mem'⟩,
      (polar s).neg_mem'⟩ := rfl

/-- Every polar `AddSubgroup.polar s` is a convex $\ell$-subgroup of `G`. -/
instance instIsConvexLatticeSubgroupPolar (s : Set G) : IsConvexLatticeSubgroup G (polar s) := by
  rw [isConvexLatticeSubgroup_iff_abs_le]
  exact fun x _ hxy hy z hz ↦ le_antisymm ((inf_le_inf_right |z| hxy).trans_eq (hy z hz))
    (le_inf (abs_nonneg x) (abs_nonneg z))

/-- In a commutative $\ell$-group `A`, every polar `AddSubgroup.polar s` is an $\ell$-ideal. -/
instance instIsLatticeIdealPolar {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (s : Set A) : IsLatticeIdeal A (polar s) :=
  IsConvexLatticeSubgroup.toIsLatticeIdeal (polar s)

/-- `AddSubgroup.polar` is antitone (`s ⊆ t → polar t ≤ polar s`). -/
theorem polar_anti : Antitone (polar (G := G)) := fun _ _ hst _ hg x hx ↦ hg x (hst hx)

/-- Every subset `s ⊆ G` is contained in its double polar `polar (polar s)`. -/
theorem subset_polar_polar (s : Set G) : s ⊆ (polar (polar s : Set G) : Set G) :=
  fun x hx y hy ↦ (inf_comm |x| |y|).trans (hy x hx)

/-- Triple-polar law: `polar (polar (polar s)) = polar s` for every `s : Set G`. -/
@[simp] theorem polar_polar_polar (s : Set G) :
    polar (polar (polar s : Set G) : Set G) = polar s :=
  le_antisymm (polar_anti (subset_polar_polar s)) (subset_polar_polar (polar s : Set G))
end Polars

section PrincipalLatticeIdeal
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
/-- Principal $\ell$-ideal `{x : A | ∃ n : ℕ, |x| ≤ n • |a|}` generated by `a` in a commutative
$\ell$-group `A`. -/
def principalLatticeIdeal (a : A) : AddSubgroup A where
  carrier := {x : A | ∃ n : ℕ, |x| ≤ n • |a|}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {x y} := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, (abs_add_le x y).trans ((add_le_add hm hn).trans_eq (add_nsmul |a| m n).symm)⟩
  neg_mem' {x} := by rintro ⟨n, hn⟩; exact ⟨n, by simpa [abs_neg] using hn⟩

/-- Membership characterization of `AddSubgroup.principalLatticeIdeal a`. -/
@[simp, grind =] theorem mem_principalLatticeIdeal_iff {a x : A} :
    x ∈ principalLatticeIdeal a ↔ ∃ n : ℕ, |x| ≤ n • |a| := Iff.rfl

/-- Definitional unfolding of `AddSubgroup.principalLatticeIdeal a`. -/
lemma principalLatticeIdeal_def (a : A) : principalLatticeIdeal a =
    ⟨⟨⟨{x : A | ∃ n : ℕ, |x| ≤ n • |a|}, (principalLatticeIdeal a).add_mem'⟩,
      (principalLatticeIdeal a).zero_mem'⟩, (principalLatticeIdeal a).neg_mem'⟩ := rfl

/-- `AddSubgroup.principalLatticeIdeal a` is a convex $\ell$-subgroup of `A`. -/
instance instIsConvexLatticeSubgroupPrincipalLatticeIdeal (a : A) :
    IsConvexLatticeSubgroup A (principalLatticeIdeal a) := by
  rw [isConvexLatticeSubgroup_iff_abs_le]; rintro x y hxy ⟨n, hn⟩; exact ⟨n, hxy.trans hn⟩

/-- `AddSubgroup.principalLatticeIdeal a` is an $\ell$-ideal of `A`. -/
instance instIsLatticeIdealPrincipalLatticeIdeal (a : A) :
    IsLatticeIdeal A (principalLatticeIdeal a) :=
  IsConvexLatticeSubgroup.toIsLatticeIdeal (principalLatticeIdeal a)

/-- Every element belongs to the principal $\ell$-ideal it generates. -/
theorem mem_principalLatticeIdeal_self (a : A) : a ∈ principalLatticeIdeal a :=
  ⟨1, by rw [one_nsmul]⟩

/-- Minimality universal property: `principalLatticeIdeal a ≤ H ↔ a ∈ H` for any convex
$\ell$-subgroup `H` of `A`. -/
@[simp] theorem principalLatticeIdeal_le_iff {a : A} {H : AddSubgroup A}
    [IsConvexLatticeSubgroup A H] : principalLatticeIdeal a ≤ H ↔ a ∈ H :=
  ⟨fun h ↦ h (mem_principalLatticeIdeal_self a), fun ha _ ⟨n, hn⟩ ↦
    IsConvexLatticeSubgroup.mem_of_abs_le (hn.trans (le_abs_self _))
      (H.nsmul_mem (IsConvexLatticeSubgroup.abs_mem ha) n)⟩
end PrincipalLatticeIdeal
end PolarsAndCompleteness
end AddSubgroup

/-- Strong order unit characterization via principal $\ell$-ideals in a commutative $\ell$-group:
`Order.IsStrongOrderUnit u ↔ 0 ≤ u ∧ AddSubgroup.principalLatticeIdeal u = ⊤`. -/
theorem Order.isStrongOrderUnit_iff_principalLatticeIdeal_eq_top {A : Type*} [AddCommGroup A]
    [Lattice A] [IsOrderedAddMonoid A] {u : A} :
    Order.IsStrongOrderUnit u ↔ 0 ≤ u ∧ AddSubgroup.principalLatticeIdeal u = ⊤ := by
  rw [Order.isStrongOrderUnit_iff]
  refine ⟨fun ⟨hu0, h⟩ ↦ ⟨hu0, eq_top_iff.mpr fun g _ ↦ ?_⟩, fun ⟨hu0, htop⟩ ↦ ⟨hu0, fun g ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h g; exact ⟨n, by rwa [abs_of_nonneg hu0]⟩
  · have hg : g ∈ AddSubgroup.principalLatticeIdeal u := by rw [htop]; trivial
    obtain ⟨n, hn⟩ := AddSubgroup.mem_principalLatticeIdeal_iff.mp hg
    exact ⟨n, by rwa [abs_of_nonneg hu0] at hn⟩

section HollandQuotientLattice
variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
namespace AddSubgroup.IsConvexLatticeSubgroup
omit [AddRightMono G] in
private lemma exists_leftRel_bounds {H : AddSubgroup G} [AddSubgroup.IsConvexLatticeSubgroup G H]
    {a₁ a₂ b₁ b₂ : G} (ha : -a₁ + a₂ ∈ H) (hb : -b₁ + b₂ ∈ H) :
    ∃ u ∈ H, a₂ ≤ a₁ + u ∧ b₂ ≤ b₁ + u ∧ a₁ ≤ a₂ + u ∧ b₁ ≤ b₂ + u := by
  let u := |-a₁ + a₂| ⊔ |-b₁ + b₂|
  have h_le : ∀ {x y : G}, |-x + y| ≤ u → y ≤ x + u ∧ x ≤ y + u := fun {x y} hxy ↦ by
    have h1 := add_le_add_right ((le_abs_self (-x + y)).trans hxy) x
    rw [add_neg_cancel_left] at h1
    have hneg : -(-x + y) = -y + x := by rw [neg_add_rev, neg_neg]
    have h2 := add_le_add_right (hneg ▸ (neg_le_abs (-x + y)).trans hxy) y
    rw [add_neg_cancel_left] at h2; exact ⟨h1, h2⟩
  obtain ⟨ha_le, ha_ge⟩ := h_le (le_sup_left : |-a₁ + a₂| ≤ u)
  obtain ⟨hb_le, hb_ge⟩ := h_le (le_sup_right : |-b₁ + b₂| ≤ u)
  exact ⟨u, sup_mem (abs_mem ha) (abs_mem hb), ha_le, hb_le, ha_ge, hb_ge⟩

private lemma leftRel_mem_of_le_add {H : AddSubgroup G} [AddSubgroup.IsConvexLatticeSubgroup G H]
    {x y u : G} (hu : u ∈ H) (h1 : y ≤ x + u) (h2 : x ≤ y + u) : -x + y ∈ H := by
  have hd1 : -x + y ≤ u := by simpa [neg_add_cancel_left] using add_le_add_right h1 (-x)
  have hd2 : -(-x + y) ≤ u := by
    rw [neg_add_rev, neg_neg]; simpa [neg_add_cancel_left] using add_le_add_right h2 (-y)
  exact mem_of_abs_le ((sup_le hd1 hd2).trans (le_abs_self u)) hu

/-- Holland's left-coset join congruence modulo a convex $\ell$-subgroup `H`. -/
theorem sup_leftRel {H : AddSubgroup G} [AddSubgroup.IsConvexLatticeSubgroup G H] {a₁ a₂ b₁ b₂ : G}
    (ha : -a₁ + a₂ ∈ H) (hb : -b₁ + b₂ ∈ H) : -(a₁ ⊔ b₁) + (a₂ ⊔ b₂) ∈ H := by
  obtain ⟨u, hu, ha_le, hb_le, ha_ge, hb_ge⟩ := exists_leftRel_bounds ha hb
  refine leftRel_mem_of_le_add hu
    (sup_le (ha_le.trans (add_le_add_left le_sup_left u))
      (hb_le.trans (add_le_add_left le_sup_right u)))
    (sup_le (ha_ge.trans (add_le_add_left le_sup_left u))
      (hb_ge.trans (add_le_add_left le_sup_right u)))

/-- Holland's left-coset meet congruence modulo a convex $\ell$-subgroup `H`. -/
theorem inf_leftRel {H : AddSubgroup G} [AddSubgroup.IsConvexLatticeSubgroup G H] {a₁ a₂ b₁ b₂ : G}
    (ha : -a₁ + a₂ ∈ H) (hb : -b₁ + b₂ ∈ H) : -(a₁ ⊓ b₁) + (a₂ ⊓ b₂) ∈ H := by
  obtain ⟨u, hu, ha_le, hb_le, ha_ge, hb_ge⟩ := exists_leftRel_bounds ha hb
  refine leftRel_mem_of_le_add hu ?_ ?_
  · rw [inf_add]; exact le_inf (inf_le_left.trans ha_le) (inf_le_right.trans hb_le)
  · rw [inf_add]; exact le_inf (inf_le_left.trans ha_ge) (inf_le_right.trans hb_ge)
end AddSubgroup.IsConvexLatticeSubgroup

namespace QuotientAddGroup
/-- **Holland's Coset-Lattice Theorem**: for any convex $\ell$-subgroup `H` of `G`, the left coset
space `G ⧸ H` inherits a canonical `Lattice` structure with `(↑a) ⊔ (↑b) = ↑(a ⊔ b)` and
`(↑a) ⊓ (↑b) = ↑(a ⊓ b)`. -/
instance instLattice (H : AddSubgroup G) [AddSubgroup.IsConvexLatticeSubgroup G H] :
    Lattice (G ⧸ H) :=
  let _ : Max (G ⧸ H) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ ha _ _ hb ↦
    QuotientAddGroup.leftRel_apply.mpr (AddSubgroup.IsConvexLatticeSubgroup.sup_leftRel
      (QuotientAddGroup.leftRel_apply.mp ha) (QuotientAddGroup.leftRel_apply.mp hb))⟩
  let _ : Min (G ⧸ H) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ ha _ _ hb ↦
    QuotientAddGroup.leftRel_apply.mpr (AddSubgroup.IsConvexLatticeSubgroup.inf_leftRel
      (QuotientAddGroup.leftRel_apply.mp ha) (QuotientAddGroup.leftRel_apply.mp hb))⟩
  Lattice.mk'
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ congrArg (mk (s := H)) (sup_comm a b))
    (fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦ congrArg (mk (s := H)) (sup_assoc a b c))
    (fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ congrArg (mk (s := H)) (inf_comm a b))
    (fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦ congrArg (mk (s := H)) (inf_assoc a b c))
    (fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ congrArg (mk (s := H)) sup_inf_self)
    (fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ congrArg (mk (s := H)) inf_sup_self)

/-- Coset projection preserves binary suprema modulo any convex $\ell$-subgroup `H`. -/
@[simp] theorem mk_sup (H : AddSubgroup G) [AddSubgroup.IsConvexLatticeSubgroup G H] (a b : G) :
    ((a ⊔ b : G) : G ⧸ H) = (a : G ⧸ H) ⊔ (b : G ⧸ H) := rfl

/-- Coset projection preserves binary infima modulo any convex $\ell$-subgroup `H`. -/
@[simp] theorem mk_inf (H : AddSubgroup G) [AddSubgroup.IsConvexLatticeSubgroup G H] (a b : G) :
    ((a ⊓ b : G) : G ⧸ H) = (a : G ⧸ H) ⊓ (b : G ⧸ H) := rfl

/-- Left addition is monotone on `G ⧸ I` modulo an $\ell$-ideal `I`. -/
instance instAddLeftMono (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    AddLeftMono (G ⧸ I) where
  elim c x y := QuotientAddGroup.induction_on c fun a ↦
    QuotientAddGroup.induction_on x fun b ↦ QuotientAddGroup.induction_on y fun d hbd ↦ by
      dsimp only at hbd ⊢
      rw [← sup_eq_right] at hbd ⊢
      rw [← mk_add, ← mk_add, ← mk_sup, ← add_sup, mk_add, mk_sup, hbd, mk_add]

/-- Right addition is monotone on `G ⧸ I` modulo an $\ell$-ideal `I`. -/
instance instAddRightMono (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    AddRightMono (G ⧸ I) where
  elim c x y := QuotientAddGroup.induction_on c fun a ↦
    QuotientAddGroup.induction_on x fun b ↦ QuotientAddGroup.induction_on y fun d hbd ↦ by
      dsimp only at hbd ⊢
      rw [← sup_eq_right] at hbd ⊢
      change ((b : G ⧸ I) + (a : G ⧸ I)) ⊔ ((d : G ⧸ I) + (a : G ⧸ I)) = (d : G ⧸ I) + (a : G ⧸ I)
      rw [← mk_add, ← mk_add, ← mk_sup, ← sup_add, mk_add, mk_sup, hbd, mk_add]

/-- For a commutative $\ell$-group `A` and an $\ell$-ideal `I`, `A ⧸ I` is an
`IsOrderedAddMonoid`. -/
instance instIsOrderedAddMonoid {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
    (I : AddSubgroup A) [AddSubgroup.IsLatticeIdeal A I] : IsOrderedAddMonoid (A ⧸ I) where
  add_le_add_left _ _ hab c := add_le_add_left hab c

/-- Nonnegativity of a coset in `G ⧸ I` is equivalent to `a⁻ ∈ I`. -/
theorem nonneg_iff_negPart_mem (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] {a : G} :
    (0 : G ⧸ I) ≤ (a : G ⧸ I) ↔ a⁻ ∈ I := by
  rw [← sup_eq_right, ← mk_zero, ← mk_sup, QuotientAddGroup.eq]
  have hid : -(0 ⊔ a) + a = -a⁻ :=
    calc -(0 ⊔ a) + a = (0 ⊓ -a) + a := by rw [neg_sup, neg_zero]
      _ = a ⊓ 0 := by rw [inf_add, zero_add, neg_add_cancel, inf_comm]
      _ = -a⁻ := by rw [negPart_eq_neg_inf_zero, neg_neg]
  rw [hid, neg_mem_iff]
end QuotientAddGroup

namespace LatticeAddMonoidHom
/-- Canonical quotient `LatticeAddMonoidHom` projection `G → G ⧸ I` modulo an $\ell$-ideal `I`. -/
def mkQ (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] : LatticeAddMonoidHom G (G ⧸ I) :=
  ⟨QuotientAddGroup.mk' I, QuotientAddGroup.mk_sup I, QuotientAddGroup.mk_inf I⟩

/-- Definitional unfolding of `LatticeAddMonoidHom.mkQ I`. -/
lemma mkQ_def (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    mkQ I = ⟨QuotientAddGroup.mk' I, QuotientAddGroup.mk_sup I, QuotientAddGroup.mk_inf I⟩ := rfl

/-- Evaluation of the quotient projection `LatticeAddMonoidHom.mkQ I`. -/
@[simp, grind =] theorem mkQ_apply (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] (x : G) :
    mkQ I x = (x : G ⧸ I) := rfl

/-- `LatticeAddMonoidHom.mkQ I` is surjective. -/
theorem mkQ_surjective (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    Function.Surjective (mkQ I) := QuotientAddGroup.mk_surjective

/-- The kernel of `LatticeAddMonoidHom.mkQ I` is `I`. -/
@[simp, grind =] theorem ker_mkQ (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    (mkQ I : G →+ G ⧸ I).ker = I := QuotientAddGroup.ker_mk' I

/-- Universal quotient lift of a `LatticeAddMonoidHom` with `I ≤ (f : G →+ H).ker`. -/
def quotientLift {H : Type*} [AddGroup H] [Lattice H] (I : AddSubgroup G)
    [AddSubgroup.IsLatticeIdeal G I] (f : LatticeAddMonoidHom G H)
    (hI : I ≤ (f : G →+ H).ker) : LatticeAddMonoidHom (G ⧸ I) H where
  toAddMonoidHom := QuotientAddGroup.lift I (f : G →+ H) hI
  map_sup' x y := QuotientAddGroup.induction_on x fun a ↦
    QuotientAddGroup.induction_on y fun b ↦ by
      change QuotientAddGroup.lift I (f : G →+ H) hI ((a : G ⧸ I) ⊔ (b : G ⧸ I)) =
        QuotientAddGroup.lift I (f : G →+ H) hI (a : G ⧸ I) ⊔
          QuotientAddGroup.lift I (f : G →+ H) hI (b : G ⧸ I)
      rw [← QuotientAddGroup.mk_sup, QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk,
        QuotientAddGroup.lift_mk]
      exact map_sup f a b
  map_inf' x y := QuotientAddGroup.induction_on x fun a ↦
    QuotientAddGroup.induction_on y fun b ↦ by
      change QuotientAddGroup.lift I (f : G →+ H) hI ((a : G ⧸ I) ⊓ (b : G ⧸ I)) =
        QuotientAddGroup.lift I (f : G →+ H) hI (a : G ⧸ I) ⊓
          QuotientAddGroup.lift I (f : G →+ H) hI (b : G ⧸ I)
      rw [← QuotientAddGroup.mk_inf, QuotientAddGroup.lift_mk, QuotientAddGroup.lift_mk,
        QuotientAddGroup.lift_mk]
      exact map_inf f a b

/-- Definitional unfolding of `LatticeAddMonoidHom.quotientLift`. -/
lemma quotientLift_def {H : Type*} [AddGroup H] [Lattice H] (I : AddSubgroup G)
    [AddSubgroup.IsLatticeIdeal G I] (f : LatticeAddMonoidHom G H)
    (hI : I ≤ (f : G →+ H).ker) :
    f.quotientLift I hI = ⟨QuotientAddGroup.lift I (f : G →+ H) hI,
      (f.quotientLift I hI).map_sup', (f.quotientLift I hI).map_inf'⟩ := rfl

/-- Evaluation of `f.quotientLift I hI` on a coset `(x : G ⧸ I)`. -/
@[simp, grind =] theorem quotientLift_mk {H : Type*} [AddGroup H] [Lattice H] (I : AddSubgroup G)
    [AddSubgroup.IsLatticeIdeal G I] (f : LatticeAddMonoidHom G H)
    (hI : I ≤ (f : G →+ H).ker) (x : G) :
    f.quotientLift I hI (x : G ⧸ I) = f x := rfl

/-- Composing `f.quotientLift I hI` with `mkQ I` recovers `f`. -/
@[simp, grind =] theorem quotientLift_comp_mkQ {H : Type*} [AddGroup H] [Lattice H]
    (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] (f : LatticeAddMonoidHom G H)
    (hI : I ≤ (f : G →+ H).ker) :
    (f.quotientLift I hI).comp (mkQ I) = f := ext fun _ ↦ rfl

/-- Uniqueness in the universal property of `G ⧸ I`. -/
theorem quotientLift_unique {H : Type*} [AddGroup H] [Lattice H] (I : AddSubgroup G)
    [AddSubgroup.IsLatticeIdeal G I] (f : LatticeAddMonoidHom G H)
    (hI : I ≤ (f : G →+ H).ker) {g : LatticeAddMonoidHom (G ⧸ I) H}
    (hg : g.comp (mkQ I) = f) : g = f.quotientLift I hI :=
  ext fun q ↦ QuotientAddGroup.induction_on q fun x ↦ DFunLike.congr_fun hg x

/-- **First Isomorphism Theorem for $\ell$-Groups**:
`G ⧸ (f : G →+ H).ker ≃+o (f : G →+ H).range`. -/
noncomputable def quotientKerEquivRange {H : Type*} [AddGroup H] [Lattice H]
    (f : LatticeAddMonoidHom G H) :
    (G ⧸ (f : G →+ H).ker) ≃+o (f : G →+ H).range :=
  let fRange : LatticeAddMonoidHom G (f : G →+ H).range :=
    ⟨(f : G →+ H).rangeRestrict, fun a b ↦ Subtype.ext (map_sup f a b),
      fun a b ↦ Subtype.ext (map_inf f a b)⟩
  (fRange.quotientLift (f : G →+ H).ker fun _ hx ↦ Subtype.ext hx).toOrderAddMonoidIso
    ⟨fun x y ↦ QuotientAddGroup.induction_on x fun a ↦ QuotientAddGroup.induction_on y fun b h ↦
        (QuotientAddGroup.eq (s := (f : G →+ H).ker)).mpr (by
          have hab : f a = f b := congrArg Subtype.val h
          rw [AddMonoidHom.mem_ker]; change f (-a + b) = 0
          rw [map_add, map_neg, hab, neg_add_cancel]),
     fun ⟨_, x, hx⟩ ↦ ⟨(x : G ⧸ (f : G →+ H).ker), Subtype.ext hx⟩⟩

/-- Forward evaluation of `f.quotientKerEquivRange` on a coset `(x : G ⧸ ker f)`. -/
@[simp, grind =] theorem quotientKerEquivRange_mk {H : Type*} [AddGroup H] [Lattice H]
    (f : LatticeAddMonoidHom G H) (x : G) :
    f.quotientKerEquivRange (x : G ⧸ (f : G →+ H).ker) = ⟨f x, x, rfl⟩ := rfl

/-- Inverse evaluation of `f.quotientKerEquivRange` on an image element `⟨f x, x, rfl⟩`. -/
@[simp, grind =] theorem quotientKerEquivRange_symm_apply {H : Type*} [AddGroup H] [Lattice H]
    (f : LatticeAddMonoidHom G H) (x : G) :
    f.quotientKerEquivRange.symm ⟨f x, x, rfl⟩ = (x : G ⧸ (f : G →+ H).ker) :=
  f.quotientKerEquivRange.symm_apply_apply (x : G ⧸ (f : G →+ H).ker)
end LatticeAddMonoidHom
end HollandQuotientLattice

section PrimeLatticeIdeals
namespace AddSubgroup
/-- An $\ell$-ideal `P` of `G` is a *prime $\ell$-ideal* if `P ≠ ⊤` and
`a ⊓ b = 0 → a ∈ P ∨ b ∈ P`. -/
class IsPrimeLatticeIdeal (G : Type*) [AddGroup G] [Lattice G] (P : AddSubgroup G) : Prop
    extends IsLatticeIdeal G P where
  /-- Properness `P ≠ ⊤`. -/
  ne_top : P ≠ ⊤
  /-- Primality on orthogonal elements `a ⊓ b = 0`. -/
  mem_or_mem_of_inf_eq_zero : ∀ ⦃a b : G⦄, a ⊓ b = 0 → a ∈ P ∨ b ∈ P

/-- Unfolding characterization of `AddSubgroup.IsPrimeLatticeIdeal`. -/
@[simp, grind =] theorem isPrimeLatticeIdeal_iff {G : Type*} [AddGroup G] [Lattice G]
    {P : AddSubgroup G} :
    IsPrimeLatticeIdeal G P ↔
      IsLatticeIdeal G P ∧ P ≠ ⊤ ∧ ∀ ⦃a b : G⦄, a ⊓ b = 0 → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.toIsLatticeIdeal, h.ne_top, h.mem_or_mem_of_inf_eq_zero⟩,
   fun ⟨hI, hne, hp⟩ ↦ { toIsLatticeIdeal := hI, ne_top := hne, mem_or_mem_of_inf_eq_zero := hp }⟩

/-- The improper subgroup `⊤` is never a prime $\ell$-ideal. -/
theorem not_isPrimeLatticeIdeal_top (G : Type*) [AddGroup G] [Lattice G] :
    ¬ IsPrimeLatticeIdeal G (⊤ : AddSubgroup G) := fun h ↦ h.ne_top rfl

/-- **Non-Commutative Zorn Avoidance Lemma**: in any lattice-ordered group `G`, if `I` is an
$\ell$-ideal and `g ∉ I`, there exists an $\ell$-ideal `P` maximal among $\ell$-ideals containing
`I` and avoiding `g`. -/
theorem exists_maximal_isLatticeIdeal_notMem {G : Type*} [AddGroup G] [Lattice G]
    {I : AddSubgroup G} [IsLatticeIdeal G I] {g : G} (hg : g ∉ I) :
    ∃ P : AddSubgroup G,
      Maximal (fun J : AddSubgroup G ↦ IsLatticeIdeal G J ∧ I ≤ J ∧ g ∉ J) P := by
  let S : Set (AddSubgroup G) := {J | IsLatticeIdeal G J ∧ I ≤ J ∧ g ∉ J}
  refine zorn_le₀ S fun C hCS hchain ↦ ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨I, ⟨inferInstance, le_rfl, hg⟩, fun _ h ↦ False.elim h⟩
  · refine ⟨sSup C, ?_, fun _ hJ ↦ le_sSup hJ⟩
    have hdir : DirectedOn (· ≤ ·) C := hchain.directedOn
    obtain ⟨J₀, hJ₀⟩ := hne
    refine ⟨isLatticeIdeal_sSup_of_directedOn ⟨J₀, hJ₀⟩ hdir fun J hJ ↦ (hCS hJ).1,
      (hCS hJ₀).2.1.trans (le_sSup hJ₀), ?_⟩
    rw [mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hdir]
    rintro ⟨J, hJ, hgJ⟩; exact (hCS hJ).2.2 hgJ

/-- Any $\ell$-ideal `J` strictly above an $\ell$-ideal `P` maximal avoiding `g` contains `g`. -/
theorem mem_of_maximal_isLatticeIdeal_notMem_of_lt {G : Type*} [AddGroup G] [Lattice G]
    {I P J : AddSubgroup G} {g : G}
    (hP : Maximal (fun K : AddSubgroup G ↦ IsLatticeIdeal G K ∧ I ≤ K ∧ g ∉ K) P)
    [IsLatticeIdeal G J] (hPJ : P < J) : g ∈ J := by
  by_contra hgJ
  exact hPJ.not_ge (hP.le_of_ge ⟨inferInstance, hP.prop.2.1.trans hPJ.le, hgJ⟩ hPJ.le)
end AddSubgroup

section Characterizations
variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
/-- Total-order criterion on quotient $\ell$-groups: `G ⧸ I` satisfies `Std.Total (· ≤ ·)` iff
`a ⊓ b = 0 → a ∈ I ∨ b ∈ I`. -/
theorem QuotientAddGroup.isTotal_iff (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    Std.Total (α := G ⧸ I) (· ≤ ·) ↔ ∀ ⦃a b : G⦄, a ⊓ b = 0 → a ∈ I ∨ b ∈ I := by
  constructor
  · intro htot a b hab
    have hzero : (a : G ⧸ I) ⊓ (b : G ⧸ I) = 0 := by
      rw [← QuotientAddGroup.mk_inf, hab, QuotientAddGroup.mk_zero]
    rcases htot.total (a : G ⧸ I) (b : G ⧸ I) with hle | hle
    · exact Or.inl ((QuotientAddGroup.eq_zero_iff a).mp ((inf_eq_left.mpr hle).symm.trans hzero))
    · exact Or.inr ((QuotientAddGroup.eq_zero_iff b).mp ((inf_eq_right.mpr hle).symm.trans hzero))
  · intro hprime
    refine ⟨fun x y ↦ QuotientAddGroup.induction_on x fun a ↦
      QuotientAddGroup.induction_on y fun b ↦ ?_⟩
    set d := -b + a
    rcases hprime (posPart_inf_negPart_eq_zero d) with hpos | hneg
    · left
      have hge : (0 : G ⧸ I) ≤ ((-d : G) : G ⧸ I) := by
        rw [QuotientAddGroup.nonneg_iff_negPart_mem, negPart_neg]; exact hpos
      have hle : (d : G ⧸ I) ≤ 0 := neg_nonneg.mp (by rwa [QuotientAddGroup.mk_neg] at hge)
      have hadd := add_le_add_right hle (b : G ⧸ I)
      rwa [add_zero, ← QuotientAddGroup.mk_add, add_neg_cancel_left] at hadd
    · right
      have hge : (0 : G ⧸ I) ≤ (d : G ⧸ I) := (QuotientAddGroup.nonneg_iff_negPart_mem I).mpr hneg
      have hadd := add_le_add_right hge (b : G ⧸ I)
      rwa [add_zero, ← QuotientAddGroup.mk_add, add_neg_cancel_left] at hadd

/-- Four-way equivalence of primality conditions on an $\ell$-ideal `I` of `G`. -/
theorem AddSubgroup.isLatticeIdeal_prime_tfae (I : AddSubgroup G) [AddSubgroup.IsLatticeIdeal G I] :
    [∀ ⦃a b : G⦄, a ⊓ b = 0 → a ∈ I ∨ b ∈ I,
     ∀ ⦃a b : G⦄, 0 ≤ a → 0 ≤ b → a ⊓ b ∈ I → a ∈ I ∨ b ∈ I,
     ∀ ⦃a b : G⦄, |a| ⊓ |b| ∈ I → a ∈ I ∨ b ∈ I,
     Std.Total (α := G ⧸ I) (· ≤ ·)].TFAE := by
  tfae_have 1 → 2 := by
    intro h1 a b _ _ hab
    have h0 : (-(a ⊓ b) + a) ⊓ (-(a ⊓ b) + b) = 0 := by rw [← add_inf, neg_add_cancel]
    rcases h1 h0 with hu | hv
    · exact Or.inl (by simpa [add_assoc] using I.add_mem hab hu)
    · exact Or.inr (by simpa [add_assoc] using I.add_mem hab hv)
  tfae_have 2 → 3 := fun h2 a b hab ↦
    (h2 (abs_nonneg a) (abs_nonneg b) hab).imp
      AddSubgroup.IsConvexLatticeSubgroup.abs_mem_iff.mp
      AddSubgroup.IsConvexLatticeSubgroup.abs_mem_iff.mp
  tfae_have 3 → 1 := fun h3 a b hab ↦ by
    have ha0 : 0 ≤ a := hab ▸ inf_le_left; have hb0 : 0 ≤ b := hab ▸ inf_le_right
    exact h3 (by rw [abs_of_nonneg ha0, abs_of_nonneg hb0, hab]; exact I.zero_mem)
  tfae_have 4 ↔ 1 := QuotientAddGroup.isTotal_iff I
  tfae_finish

/-- Characterization of `AddSubgroup.IsPrimeLatticeIdeal` via nonnegative meets `a ⊓ b ∈ P`. -/
theorem AddSubgroup.isPrimeLatticeIdeal_iff_nonneg_inf_mem {P : AddSubgroup G}
    [hP : AddSubgroup.IsLatticeIdeal G P] :
    AddSubgroup.IsPrimeLatticeIdeal G P ↔
      P ≠ ⊤ ∧ ∀ ⦃a b : G⦄, 0 ≤ a → 0 ≤ b → a ⊓ b ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top,
      ((AddSubgroup.isLatticeIdeal_prime_tfae P).out 1 2).mp h.mem_or_mem_of_inf_eq_zero⟩,
   fun ⟨hne, h⟩ ↦ AddSubgroup.isPrimeLatticeIdeal_iff.mpr
     ⟨hP, hne, ((AddSubgroup.isLatticeIdeal_prime_tfae P).out 2 1).mp h⟩⟩

/-- Characterization of `AddSubgroup.IsPrimeLatticeIdeal` via `|a| ⊓ |b| ∈ P`. -/
theorem AddSubgroup.isPrimeLatticeIdeal_iff_abs_inf_mem {P : AddSubgroup G}
    [hP : AddSubgroup.IsLatticeIdeal G P] :
    AddSubgroup.IsPrimeLatticeIdeal G P ↔
      P ≠ ⊤ ∧ ∀ ⦃a b : G⦄, |a| ⊓ |b| ∈ P → a ∈ P ∨ b ∈ P :=
  ⟨fun h ↦ ⟨h.ne_top,
      ((AddSubgroup.isLatticeIdeal_prime_tfae P).out 1 3).mp h.mem_or_mem_of_inf_eq_zero⟩,
   fun ⟨hne, h⟩ ↦ AddSubgroup.isPrimeLatticeIdeal_iff.mpr
     ⟨hP, hne, ((AddSubgroup.isLatticeIdeal_prime_tfae P).out 3 1).mp h⟩⟩

/-- An $\ell$-ideal `I ≠ ⊤` is prime iff `G ⧸ I` satisfies `Std.Total (· ≤ ·)`. -/
theorem AddSubgroup.isPrimeLatticeIdeal_iff_isTotal_quotient {I : AddSubgroup G}
    [hI_ideal : AddSubgroup.IsLatticeIdeal G I] (hI : I ≠ ⊤) :
    AddSubgroup.IsPrimeLatticeIdeal G I ↔ Std.Total (α := G ⧸ I) (· ≤ ·) :=
  ⟨fun h ↦ (QuotientAddGroup.isTotal_iff I).mpr h.mem_or_mem_of_inf_eq_zero,
   fun htot ↦ AddSubgroup.isPrimeLatticeIdeal_iff.mpr
     ⟨hI_ideal, hI, (QuotientAddGroup.isTotal_iff I).mp htot⟩⟩

namespace QuotientAddGroup

/-- `G ⧸ P` modulo a prime $\ell$-ideal `P` is nontrivial. -/
instance nontrivial_of_isPrimeLatticeIdeal (P : AddSubgroup G)
    [hP : AddSubgroup.IsPrimeLatticeIdeal G P] : Nontrivial (G ⧸ P) :=
  QuotientAddGroup.nontrivial_iff.mpr hP.ne_top

/-- `G ⧸ P` modulo a prime $\ell$-ideal `P` satisfies `Std.Total (· ≤ ·)`. -/
instance instIsTotalOfIsPrimeLatticeIdeal (P : AddSubgroup G)
    [hP : AddSubgroup.IsPrimeLatticeIdeal G P] : Std.Total (α := G ⧸ P) (· ≤ ·) :=
  (QuotientAddGroup.isTotal_iff P).mpr hP.mem_or_mem_of_inf_eq_zero

end QuotientAddGroup
end Characterizations

section CommutativePrimeSeparation
variable {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A]
private def supNonnegIdeal (P : AddSubgroup A) (a : A) : AddSubgroup A where
  carrier := {z : A | ∃ p ∈ P, 0 ≤ p ∧ ∃ n : ℕ, |z| ≤ p + n • a}
  zero_mem' := ⟨0, P.zero_mem, le_rfl, 0, by simp⟩
  add_mem' {x y} := by
    rintro ⟨p₁, hp₁, hp₁0, m, hm⟩ ⟨p₂, hp₂, hp₂0, n, hn⟩
    refine ⟨p₁ + p₂, P.add_mem hp₁ hp₂, add_nonneg hp₁0 hp₂0, m + n, ?_⟩
    calc |x + y| ≤ |x| + |y| := abs_add_le x y
      _ ≤ (p₁ + m • a) + (p₂ + n • a) := add_le_add hm hn
      _ = (p₁ + p₂) + (m + n) • a := by rw [add_nsmul]; ac_rfl
  neg_mem' {x} := by rintro ⟨p, hp, hp0, n, hn⟩; exact ⟨p, hp, hp0, n, by simpa [abs_neg] using hn⟩

private theorem isLatticeIdeal_supNonnegIdeal (P : AddSubgroup A) (a : A) :
    AddSubgroup.IsLatticeIdeal A (supNonnegIdeal P a) := by
  have hconv : AddSubgroup.IsConvexLatticeSubgroup A (supNonnegIdeal P a) := by
    rw [AddSubgroup.isConvexLatticeSubgroup_iff_abs_le]
    rintro x y hxy ⟨p, hp, hp0, n, hn⟩; exact ⟨p, hp, hp0, n, hxy.trans hn⟩
  exact hconv.toIsLatticeIdeal (supNonnegIdeal P a)

/-- In a commutative $\ell$-group `A`, any $\ell$-ideal `P` maximal among $\ell$-ideals containing
`I` and avoiding `g` is a prime $\ell$-ideal. -/
theorem AddSubgroup.isPrimeLatticeIdeal_of_maximal_notMem {I P : AddSubgroup A} {g : A}
    (hPmax : Maximal (fun J : AddSubgroup A ↦ AddSubgroup.IsLatticeIdeal A J ∧ I ≤ J ∧ g ∉ J) P) :
    AddSubgroup.IsPrimeLatticeIdeal A P := by
  obtain ⟨hPideal, _, hgP⟩ := hPmax.prop
  let _ : AddSubgroup.IsLatticeIdeal A P := hPideal
  refine AddSubgroup.isPrimeLatticeIdeal_iff.mpr ⟨hPideal, fun htop ↦ hgP (htop ▸ trivial), ?_⟩
  intro a b hab
  by_contra hnor; push Not at hnor; obtain ⟨haP, hbP⟩ := hnor
  have ha0 : 0 ≤ a := hab ▸ inf_le_left
  have hb0 : 0 ≤ b := hab ▸ inf_le_right
  let Ja := supNonnegIdeal P a; let Jb := supNonnegIdeal P b
  let _ : AddSubgroup.IsLatticeIdeal A Ja := isLatticeIdeal_supNonnegIdeal P a
  let _ : AddSubgroup.IsLatticeIdeal A Jb := isLatticeIdeal_supNonnegIdeal P b
  have hPJa : P < Ja := lt_of_le_not_ge
    (fun x hx ↦ ⟨|x|, AddSubgroup.IsConvexLatticeSubgroup.abs_mem hx, abs_nonneg x, 0, by simp⟩)
    (fun hle ↦ haP (hle ⟨0, P.zero_mem, le_rfl, 1, by simp [one_nsmul, abs_of_nonneg ha0]⟩))
  have hPJb : P < Jb := lt_of_le_not_ge
    (fun x hx ↦ ⟨|x|, AddSubgroup.IsConvexLatticeSubgroup.abs_mem hx, abs_nonneg x, 0, by simp⟩)
    (fun hle ↦ hbP (hle ⟨0, P.zero_mem, le_rfl, 1, by simp [one_nsmul, abs_of_nonneg hb0]⟩))
  obtain ⟨p, hp, _, n, hgp⟩ := AddSubgroup.mem_of_maximal_isLatticeIdeal_notMem_of_lt hPmax hPJa
  obtain ⟨q, hq, _, m, hgq⟩ := AddSubgroup.mem_of_maximal_isLatticeIdeal_notMem_of_lt hPmax hPJb
  set r := p ⊔ q
  have hrP : r ∈ P := AddSubgroup.IsConvexLatticeSubgroup.sup_mem hp hq
  have hbound : |g| ≤ r :=
    calc |g| = |g| ⊓ |g| := (inf_idem |g|).symm
      _ ≤ (p + n • a) ⊓ (q + m • b) := inf_le_inf hgp hgq
      _ ≤ (r + n • a) ⊓ (r + m • b) :=
          inf_le_inf (add_le_add_left (le_sup_left : p ≤ r) _)
            (add_le_add_left (le_sup_right : q ≤ r) _)
      _ = r + ((n • a) ⊓ (m • b)) := (add_inf (n • a) (m • b) r).symm
      _ = r := by rw [nsmul_inf_nsmul_eq_zero hab n m, add_zero]
  exact hgP (AddSubgroup.IsConvexLatticeSubgroup.mem_of_abs_le (hbound.trans (le_abs_self r)) hrP)

/-- **Prime Separation in Commutative $\ell$-Groups**: for `g ∉ I`, there exists a prime
$\ell$-ideal `P` with `I ≤ P` and `g ∉ P`. -/
theorem AddSubgroup.exists_isPrimeLatticeIdeal_notMem {I : AddSubgroup A}
    [AddSubgroup.IsLatticeIdeal A I] {g : A} (hg : g ∉ I) :
    ∃ P : AddSubgroup A, AddSubgroup.IsPrimeLatticeIdeal A P ∧ I ≤ P ∧ g ∉ P := by
  obtain ⟨P, hPmax⟩ := AddSubgroup.exists_maximal_isLatticeIdeal_notMem hg
  exact ⟨P, AddSubgroup.isPrimeLatticeIdeal_of_maximal_notMem hPmax, hPmax.prop.2.1,
    hPmax.prop.2.2⟩

/-- In any commutative $\ell$-group `A`, the intersection of all prime $\ell$-ideals is `⊥`. -/
theorem AddSubgroup.sInf_isPrimeLatticeIdeal_eq_bot :
    sInf {P : AddSubgroup A | AddSubgroup.IsPrimeLatticeIdeal A P} = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ AddSubgroup.mem_bot.mpr ?_
  by_contra hg0
  have hgbot : g ∉ (⊥ : AddSubgroup A) := by rwa [AddSubgroup.mem_bot]
  obtain ⟨P, hP, _, hgP⟩ := AddSubgroup.exists_isPrimeLatticeIdeal_notMem hgbot
  exact hgP (AddSubgroup.mem_sInf.mp hg P hP)
end CommutativePrimeSeparation

section PrimeWitnesses
/-- The kernel of `fst : ℤ × ℤ → ℤ` is a prime $\ell$-ideal of `ℤ × ℤ`. -/
theorem AddSubgroup.isPrimeLatticeIdeal_ker_fst_int :
    AddSubgroup.IsPrimeLatticeIdeal (ℤ × ℤ)
      (LatticeAddMonoidHom.fst ℤ ℤ : ℤ × ℤ →+ ℤ).ker where
  ne_top h := by
    have hmem : ((1, 0) : ℤ × ℤ) ∈ (⊤ : AddSubgroup (ℤ × ℤ)) := trivial
    rw [← h, AddMonoidHom.mem_ker] at hmem; change (1 : ℤ) = 0 at hmem; omega
  mem_or_mem_of_inf_eq_zero a b hab := by
    have hab1 : a.1 ⊓ b.1 = 0 := congrArg Prod.fst hab
    rcases le_total a.1 b.1 with hle | hle
    · exact Or.inl ((inf_eq_left.mpr hle).symm.trans hab1)
    · exact Or.inr ((inf_eq_right.mpr hle).symm.trans hab1)

/-- On `ℤ × ℤ`, `⊥` is an $\ell$-ideal that is not prime (`(1, 0) ⊓ (0, 1) = (0, 0)`). -/
theorem AddSubgroup.not_isPrimeLatticeIdeal_bot_int_prod :
    ¬ AddSubgroup.IsPrimeLatticeIdeal (ℤ × ℤ) (⊥ : AddSubgroup (ℤ × ℤ)) := by
  intro h
  rcases h.mem_or_mem_of_inf_eq_zero (a := (1, 0)) (b := (0, 1)) (by decide) with ha | hb
  · rw [AddSubgroup.mem_bot] at ha; revert ha; decide
  · rw [AddSubgroup.mem_bot] at hb; revert hb; decide
end PrimeWitnesses
end PrimeLatticeIdeals
