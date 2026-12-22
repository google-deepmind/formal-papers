module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Ring.CentroidHom
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Product Ideals, Non-Unital Simple Ring Dichotomy, and Schur's Centroid Theorem

This module develops the product-ideal dichotomy for (possibly non-unital, possibly
non-associative) simple rings, classifies zero-multiplication simple rings as prime-order cyclic
abelian groups equipped with identically zero multiplication, establishes vanishing total
annihilators, principal double-multiplication generation, and zero-ideal primality for idempotent
associative simple rings, and proves Schur's theorem that the centroid `CentroidHom R` of *any*
simple ring `R` is a field.

## Main declarations

* `TwoSidedIdeal.productIdeal`: the two-sided product ideal `R²` generated as an additive subgroup
  by all pairwise products `{z : R | ∃ x y : R, x * y = z}`, with `productIdeal_eq_top_mul_top`,
  `productIdeal_eq_bot_iff`, and `productIdeal_ne_bot_iff`.
* `CentroidHom.ker`, `CentroidHom.range`: kernel and image of a centroid homomorphism bundled as
  two-sided ideals of `R`, with `ker_eq_bot_iff` and `range_eq_top_iff`.
* `IsSimpleRing.productIdeal_eq_bot_or_eq_top`,
  `IsSimpleRing.forall_mul_eq_zero_or_productIdeal_eq_top`,
  `IsSimpleRing.productIdeal_eq_top_iff_exists_mul_ne_zero`: fundamental product dichotomy for
  possibly non-unital, possibly non-associative simple rings.
* `TwoSidedIdeal.addSubgroupOrderIsoOfMulEqZero`,
  `isSimpleAddGroup_iff_exists_prime_addEquiv_zmod`,
  `TwoSidedIdeal.isSimpleRing_iff_isSimpleAddGroup_of_mul_eq_zero`,
  `TwoSidedIdeal.isSimpleRing_iff_exists_prime_addEquiv_zmod_of_mul_eq_zero`: lattice isomorphism
  `AddSubgroup R ≃o TwoSidedIdeal R` and prime-cyclic classification of zero-multiplication simple
  rings.
* `IsSimpleRing.eq_zero_of_forall_mul_right_eq_zero`,
  `IsSimpleRing.eq_zero_of_forall_mul_left_eq_zero`,
  `IsSimpleRing.closure_mul_mul_eq_top_iff_ne_zero`,
  `IsSimpleRing.isPrime_bot_of_exists_mul_ne_zero`,
  `IsSimpleRing.isPrimeRing_of_exists_mul_ne_zero`,
  `IsSimpleRing.eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero`: vanishing left/right total
  annihilators, double-sided additive generation `⟨R a R⟩₊ = R`, and primality of `⊥` in idempotent
  associative simple rings (together with `productIdeal R = ⊤` counterparts).
* `ZeroMul`, `ZeroMul.instNonUnitalCommRing`, `ZeroMul.toAddEquiv`, `ZeroMul.instModule`,
  `ZeroMul.toLinearEquiv`, `ZeroMul.isSimpleRing_zmod_two`, `ZeroMul.not_isPrimeRing_zmod_two`,
  `IsSimpleRing.productIdeal_rat`, `IsSimpleRing.isPrimeRing_rat`: zero-multiplication ring and
  module carrier, canonical additive and linear equivalences, and `[Nontrivial]` separating
  witnesses (`ZeroMul (ZMod 2)` vs `ℚ`).
* `CentroidHom.mul_apply_mul`, `CentroidHom.mul_apply_mul_comm`,
  `CentroidHom.mul_comm_of_productIdeal_eq_top`, `CentroidHom.commRingOfProductIdealEqTop`,
  `CentroidHom.subringCenterRingEquiv`: commutativity of `CentroidHom R` on idempotent rings and
  explicit ring isomorphism `Subring.center R ≃+* CentroidHom R` for unital associative rings.
* `CentroidHom.zero_ne_one`, `CentroidHom.instNontrivial`, `CentroidHom.bijective_of_ne_zero`,
  `CentroidHom.invOfBijective`, `CentroidHom.mul_comm_of_isSimpleRing`,
  `CentroidHom.instCommRingOfIsSimpleRing`, `CentroidHom.isField`,
  `CentroidHom.instFieldOfIsSimpleRing`: Schur's theorem that the centroid of every simple ring is
  a field.

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Product ideal and centroid kernel / range ideals -/

namespace TwoSidedIdeal

section ProductIdeal

variable {R : Type*} [NonUnitalNonAssocRing R]

private lemma mul_left_mem_closure_mul (r : R) {w : R}
    (hw : w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * y = z}) :
    r * w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * y = z} := by
  have hmap : r * w ∈ AddSubgroup.closure (AddMonoidHom.mulLeft r ''
      {z : R | ∃ x y : R, x * y = z}) :=
    (AddMonoidHom.mulLeft r).map_closure {z : R | ∃ x y : R, x * y = z} ▸
      AddSubgroup.mem_map_of_mem (AddMonoidHom.mulLeft r) hw
  refine AddSubgroup.closure_mono ?_ hmap
  rintro - ⟨z, ⟨x, y, rfl⟩, rfl⟩
  exact ⟨r, x * y, rfl⟩

private lemma mul_right_mem_closure_mul (r : R) {w : R}
    (hw : w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * y = z}) :
    w * r ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * y = z} := by
  have hmap : w * r ∈ AddSubgroup.closure (AddMonoidHom.mulRight r ''
      {z : R | ∃ x y : R, x * y = z}) :=
    (AddMonoidHom.mulRight r).map_closure {z : R | ∃ x y : R, x * y = z} ▸
      AddSubgroup.mem_map_of_mem (AddMonoidHom.mulRight r) hw
  refine AddSubgroup.closure_mono ?_ hmap
  rintro - ⟨z, ⟨x, y, rfl⟩, rfl⟩
  exact ⟨x * y, r, rfl⟩

variable (R) in
/-- The **product ideal** `R²` of a (possibly non-unital, possibly non-associative) ring `R`,
defined directly as the two-sided ideal whose underlying carrier is the additive subgroup
`AddSubgroup.closure {z : R | ∃ x y : R, x * y = z}` generated by all pairwise products in `R`. -/
def productIdeal : TwoSidedIdeal R :=
  mk' (AddSubgroup.closure {z : R | ∃ x y : R, x * y = z})
    (AddSubgroup.zero_mem _)
    (fun hx hy ↦ AddSubgroup.add_mem _ hx hy)
    (fun hx ↦ AddSubgroup.neg_mem _ hx)
    (fun {r _} hw ↦ mul_left_mem_closure_mul r hw)
    (fun {_ r} hw ↦ mul_right_mem_closure_mul r hw)

variable (R) in
/-- Definitional carrier expansion of `TwoSidedIdeal.productIdeal R` as the additive subgroup
generated by all pairwise products in `R`. -/
theorem productIdeal_def :
    (productIdeal R : Set R) =
      (AddSubgroup.closure {z : R | ∃ x y : R, x * y = z} : Set R) :=
  coe_mk' _ _ _ _ _ _

/-- Membership criterion for `TwoSidedIdeal.productIdeal R`. -/
@[simp, grind =]
theorem mem_productIdeal_iff {z : R} :
    z ∈ productIdeal R ↔ z ∈ AddSubgroup.closure {w : R | ∃ x y : R, x * y = w} :=
  mem_mk' _ _ _ _ _ _ z

/-- Every pairwise product `x * y` belongs to `TwoSidedIdeal.productIdeal R`. -/
theorem mul_mem_productIdeal (x y : R) : x * y ∈ productIdeal R :=
  mem_productIdeal_iff.mpr (AddSubgroup.subset_closure ⟨x, y, rfl⟩)

/-- The product ideal `productIdeal R` vanishes (`= ⊥`) if and only if `x * y = 0` for all
`x, y : R`. -/
@[simp, grind =]
theorem productIdeal_eq_bot_iff : productIdeal R = ⊥ ↔ ∀ x y : R, x * y = 0 := by
  refine ⟨fun h x y ↦ (mem_bot R).mp (h ▸ mul_mem_productIdeal x y),
    fun h ↦ le_bot_iff.mp fun z hz ↦ ?_⟩
  rw [mem_bot R]
  replace hz : z ∈ AddSubgroup.closure {w : R | ∃ x y : R, x * y = w} :=
    mem_productIdeal_iff.mp hz
  induction hz using AddSubgroup.closure_induction with
  | mem w hw => obtain ⟨x, y, rfl⟩ := hw; exact h x y
  | zero => rfl
  | add _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]
  | neg _ _ ih => rw [ih, neg_zero]

/-- The product ideal `productIdeal R` is nonzero (`≠ ⊥`) if and only if there exist `x, y : R`
with `x * y ≠ 0`. -/
theorem productIdeal_ne_bot_iff : productIdeal R ≠ ⊥ ↔ ∃ x y : R, x * y ≠ 0 := by
  rw [ne_eq, productIdeal_eq_bot_iff]
  push Not
  rfl

/-- `TwoSidedIdeal.productIdeal R` coincides with the ideal product `(⊤ : TwoSidedIdeal R) * ⊤`. -/
theorem productIdeal_eq_top_mul_top : productIdeal R = (⊤ : TwoSidedIdeal R) * ⊤ := by
  refine le_antisymm (fun z hz ↦ ?_) (mul_le.mpr fun x _ y _ ↦ mul_mem_productIdeal x y)
  replace hz : z ∈ AddSubgroup.closure {w : R | ∃ x y : R, x * y = w} :=
    mem_productIdeal_iff.mp hz
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    exact mul_mem_mul (mem_top R) (mem_top R)
  | zero => exact ((⊤ : TwoSidedIdeal R) * ⊤).zero_mem
  | add _ _ _ _ ih₁ ih₂ => exact ((⊤ : TwoSidedIdeal R) * ⊤).add_mem ih₁ ih₂
  | neg _ _ ih => exact ((⊤ : TwoSidedIdeal R) * ⊤).neg_mem ih

end ProductIdeal

end TwoSidedIdeal

namespace CentroidHom

section KerAndRange

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The kernel `{x : R | φ x = 0}` of a centroid homomorphism `φ : CentroidHom R`, bundled as a
two-sided ideal of `R`. -/
def ker (φ : CentroidHom R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | φ x = 0}
    (map_zero φ)
    (fun {x y} (hx : φ x = 0) (hy : φ y = 0) ↦ by
      change φ (x + y) = 0; rw [map_add, hx, hy, add_zero])
    (fun {x} (hx : φ x = 0) ↦ by
      change φ (-x) = 0; rw [map_neg, hx, neg_zero])
    (fun {r x} (hx : φ x = 0) ↦ by
      change φ (r * x) = 0; rw [map_mul_left, hx, mul_zero])
    (fun {x r} (hx : φ x = 0) ↦ by
      change φ (x * r) = 0; rw [map_mul_right, hx, zero_mul])

/-- Definitional carrier expansion of `CentroidHom.ker`. -/
theorem ker_def (φ : CentroidHom R) : (φ.ker : Set R) = {x : R | φ x = 0} :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for `CentroidHom.ker`: `x ∈ φ.ker ↔ φ x = 0`. -/
@[simp, grind =]
theorem mem_ker_iff {φ : CentroidHom R} {x : R} : x ∈ φ.ker ↔ φ x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-- The kernel ideal `φ.ker` equals `⊥` if and only if `φ` is injective. -/
theorem ker_eq_bot_iff {φ : CentroidHom R} : φ.ker = ⊥ ↔ Function.Injective φ := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ le_bot_iff.mp fun x hx ↦ ?_⟩
  · have hsub : x - y ∈ φ.ker := mem_ker_iff.mpr (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp ((TwoSidedIdeal.mem_bot R).mp (h ▸ hsub))
  · exact (TwoSidedIdeal.mem_bot R).mpr (h ((mem_ker_iff.mp hx).trans (map_zero φ).symm))

/-- The image `Set.range φ` of a centroid homomorphism `φ : CentroidHom R`, bundled as a two-sided
ideal of `R`. -/
def range (φ : CentroidHom R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' (Set.range φ)
    ⟨0, map_zero φ⟩
    (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by rw [map_add, hx, hy]⟩)
    (fun ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx]⟩)
    (fun {r _} ⟨x, hx⟩ ↦ ⟨r * x, by rw [map_mul_left, hx]⟩)
    (fun {_ r} ⟨x, hx⟩ ↦ ⟨x * r, by rw [map_mul_right, hx]⟩)

/-- Definitional carrier expansion of `CentroidHom.range`. -/
theorem range_def (φ : CentroidHom R) : (φ.range : Set R) = Set.range φ :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership criterion for `CentroidHom.range`: `y ∈ φ.range ↔ ∃ x : R, φ x = y`. -/
@[simp, grind =]
theorem mem_range_iff {φ : CentroidHom R} {y : R} : y ∈ φ.range ↔ ∃ x : R, φ x = y :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y

/-- The image ideal `φ.range` equals `⊤` if and only if `φ` is surjective. -/
theorem range_eq_top_iff {φ : CentroidHom R} : φ.range = ⊤ ↔ Function.Surjective φ :=
  ⟨fun h y ↦ mem_range_iff.mp (h.symm ▸ (TwoSidedIdeal.mem_top R (x := y))),
    fun h ↦ eq_top_iff.mpr fun y _ ↦ mem_range_iff.mpr (h y)⟩

end KerAndRange

end CentroidHom

/-! ### 2. Non-unital simple ring product dichotomy and zero-multiplication classification -/

namespace IsSimpleRing

section Dichotomy

variable (R : Type*) [NonUnitalNonAssocRing R] [IsSimpleRing R]

/-- **Fundamental product dichotomy**: in any (possibly non-unital, possibly non-associative)
simple ring `R`, the product ideal `R²` is either `⊥` or `⊤`. -/
theorem productIdeal_eq_bot_or_eq_top :
    TwoSidedIdeal.productIdeal R = ⊥ ∨ TwoSidedIdeal.productIdeal R = ⊤ :=
  eq_bot_or_eq_top (TwoSidedIdeal.productIdeal R)

/-- In any (possibly non-unital, possibly non-associative) simple ring `R`, either multiplication
is identically zero (`∀ x y : R, x * y = 0`) or `TwoSidedIdeal.productIdeal R = ⊤`. -/
theorem forall_mul_eq_zero_or_productIdeal_eq_top :
    (∀ x y : R, x * y = 0) ∨ TwoSidedIdeal.productIdeal R = ⊤ :=
  (productIdeal_eq_bot_or_eq_top R).imp TwoSidedIdeal.productIdeal_eq_bot_iff.mp id

variable {R}

/-- In a (possibly non-unital, possibly non-associative) simple ring `R`,
`TwoSidedIdeal.productIdeal R = ⊤` if and only if there exist `x, y : R` with `x * y ≠ 0`. -/
theorem productIdeal_eq_top_iff_exists_mul_ne_zero :
    TwoSidedIdeal.productIdeal R = ⊤ ↔ ∃ x y : R, x * y ≠ 0 := by
  rw [← TwoSidedIdeal.productIdeal_ne_bot_iff]
  exact ⟨fun h ↦ h ▸ bot_ne_top.symm,
    fun h ↦ (productIdeal_eq_bot_or_eq_top R).resolve_left h⟩

end Dichotomy

end IsSimpleRing

section SimpleAddGroup

/-- An abelian group `A` is a simple additive group (`IsSimpleAddGroup A`) if and only if there
exists a prime number `p` such that `ZMod p` is additively isomorphic to `A`. -/
theorem isSimpleAddGroup_iff_exists_prime_addEquiv_zmod {A : Type*} [AddCommGroup A] :
    IsSimpleAddGroup A ↔ ∃ p : ℕ, Nat.Prime p ∧ Nonempty (ZMod p ≃+ A) := by
  refine ⟨fun _ ↦ ?_, fun ⟨p, hp, ⟨e⟩⟩ ↦ ?_⟩
  · have hp : (Nat.card A).Prime := IsSimpleAddGroup.prime_card (α := A)
    have hcyc : IsAddCyclic A := inferInstance
    exact ⟨Nat.card A, hp, ⟨zmodAddCyclicAddEquiv hcyc⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    have hZ : IsSimpleAddGroup (ZMod p) := isSimpleAddGroup_of_prime_card (Nat.card_zmod p)
    exact (AddEquiv.isSimpleAddGroup_congr e).mp hZ

end SimpleAddGroup

namespace TwoSidedIdeal

section MulEqZero

variable {R : Type*} [NonUnitalNonAssocRing R]

private def ofAddSubgroupOfMulEqZero (hmul : ∀ x y : R, x * y = 0)
    (H : AddSubgroup R) : TwoSidedIdeal R :=
  mk' H H.zero_mem H.add_mem H.neg_mem
    (fun {_ _} _ ↦ by rw [hmul]; exact H.zero_mem)
    (fun {_ _} _ ↦ by rw [hmul]; exact H.zero_mem)

private lemma mem_ofAddSubgroupOfMulEqZero_iff (hmul : ∀ x y : R, x * y = 0)
    (H : AddSubgroup R) (x : R) :
    x ∈ ofAddSubgroupOfMulEqZero hmul H ↔ x ∈ H :=
  mem_mk' _ _ _ _ _ _ x

/-- When multiplication on `R` is identically zero (`∀ x y : R, x * y = 0`), every additive
subgroup of `R` absorbs multiplication on both sides, inducing an explicit order isomorphism
`AddSubgroup R ≃o TwoSidedIdeal R`. -/
def addSubgroupOrderIsoOfMulEqZero (hmul : ∀ x y : R, x * y = 0) :
    AddSubgroup R ≃o TwoSidedIdeal R where
  toFun := ofAddSubgroupOfMulEqZero hmul
  invFun I :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      neg_mem' := I.neg_mem }
  left_inv H := SetLike.ext fun x ↦ mem_ofAddSubgroupOfMulEqZero_iff hmul H x
  right_inv _ := SetLike.ext fun x ↦ mem_ofAddSubgroupOfMulEqZero_iff hmul _ x
  map_rel_iff' {H₁ H₂} :=
    ⟨fun h x hx ↦ (mem_ofAddSubgroupOfMulEqZero_iff hmul H₂ x).mp
      (h ((mem_ofAddSubgroupOfMulEqZero_iff hmul H₁ x).mpr hx)),
     fun h x hx ↦ (mem_ofAddSubgroupOfMulEqZero_iff hmul H₂ x).mpr
      (h ((mem_ofAddSubgroupOfMulEqZero_iff hmul H₁ x).mp hx))⟩

/-- Underlying carrier of `TwoSidedIdeal.addSubgroupOrderIsoOfMulEqZero hmul H`. -/
@[simp, grind =]
theorem coe_addSubgroupOrderIsoOfMulEqZero_apply (hmul : ∀ x y : R, x * y = 0)
    (H : AddSubgroup R) :
    (addSubgroupOrderIsoOfMulEqZero hmul H : Set R) = (H : Set R) :=
  Set.ext (mem_ofAddSubgroupOfMulEqZero_iff hmul H)

/-- Membership in `TwoSidedIdeal.addSubgroupOrderIsoOfMulEqZero hmul H` coincides with membership
in `H`. -/
@[simp, grind =]
theorem mem_addSubgroupOrderIsoOfMulEqZero_iff (hmul : ∀ x y : R, x * y = 0)
    (H : AddSubgroup R) (x : R) :
    x ∈ addSubgroupOrderIsoOfMulEqZero hmul H ↔ x ∈ H :=
  mem_ofAddSubgroupOfMulEqZero_iff hmul H x

/-- Membership in `(TwoSidedIdeal.addSubgroupOrderIsoOfMulEqZero hmul).symm I` coincides with
membership in `I`. -/
@[simp, grind =]
theorem mem_addSubgroupOrderIsoOfMulEqZero_symm_iff (hmul : ∀ x y : R, x * y = 0)
    (I : TwoSidedIdeal R) (x : R) :
    x ∈ (addSubgroupOrderIsoOfMulEqZero hmul).symm I ↔ x ∈ I :=
  Iff.rfl

/-- Underlying carrier of `(TwoSidedIdeal.addSubgroupOrderIsoOfMulEqZero hmul).symm I`. -/
@[simp, grind =]
theorem coe_addSubgroupOrderIsoOfMulEqZero_symm_apply (hmul : ∀ x y : R, x * y = 0)
    (I : TwoSidedIdeal R) :
    ((addSubgroupOrderIsoOfMulEqZero hmul).symm I : Set R) = (I : Set R) :=
  Set.ext (mem_addSubgroupOrderIsoOfMulEqZero_symm_iff hmul I)

/-- A ring `R` with identically zero multiplication (`∀ x y : R, x * y = 0`) is a simple ring if
and only if its underlying additive group `(R, +)` is a simple abelian group. -/
theorem isSimpleRing_iff_isSimpleAddGroup_of_mul_eq_zero (hmul : ∀ x y : R, x * y = 0) :
    IsSimpleRing R ↔ IsSimpleAddGroup R := by
  rw [isSimpleRing_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ (addSubgroupOrderIsoOfMulEqZero hmul).isSimpleOrder_iff.mp
    inferInstance⟩
  have : IsSimpleOrder (AddSubgroup R) :=
    (addSubgroupOrderIsoOfMulEqZero hmul).isSimpleOrder_iff.mpr h
  exact IsSimpleAddGroup.of_isSimpleOrder

/-- **Classification of zero-multiplication simple rings**: a ring `R` with `∀ x y : R, x * y = 0`
is simple if and only if there exists a prime number `p` such that `ZMod p ≃+ R`. -/
theorem isSimpleRing_iff_exists_prime_addEquiv_zmod_of_mul_eq_zero
    (hmul : ∀ x y : R, x * y = 0) :
    IsSimpleRing R ↔ ∃ p : ℕ, Nat.Prime p ∧ Nonempty (ZMod p ≃+ R) :=
  (isSimpleRing_iff_isSimpleAddGroup_of_mul_eq_zero hmul).trans
    isSimpleAddGroup_iff_exists_prime_addEquiv_zmod

end MulEqZero

end TwoSidedIdeal

/-! ### 3. Idempotent associative simple rings: annihilators, double span, and primality -/

namespace IsSimpleRing

section SandwichHelpers

variable {R : Type*} [NonUnitalRing R]

private lemma mul_left_mem_closure_sandwich (a r : R) {w : R}
    (hw : w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z}) :
    r * w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} := by
  have hmap : r * w ∈ AddSubgroup.closure (AddMonoidHom.mulLeft r ''
      {z : R | ∃ x y : R, x * a * y = z}) :=
    (AddMonoidHom.mulLeft r).map_closure {z : R | ∃ x y : R, x * a * y = z} ▸
      AddSubgroup.mem_map_of_mem (AddMonoidHom.mulLeft r) hw
  refine AddSubgroup.closure_mono ?_ hmap
  rintro - ⟨z, ⟨x, y, rfl⟩, rfl⟩
  exact ⟨r * x, y, by change r * x * a * y = r * (x * a * y); simp only [mul_assoc]⟩

private lemma mul_right_mem_closure_sandwich (a r : R) {w : R}
    (hw : w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z}) :
    w * r ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} := by
  have hmap : w * r ∈ AddSubgroup.closure (AddMonoidHom.mulRight r ''
      {z : R | ∃ x y : R, x * a * y = z}) :=
    (AddMonoidHom.mulRight r).map_closure {z : R | ∃ x y : R, x * a * y = z} ▸
      AddSubgroup.mem_map_of_mem (AddMonoidHom.mulRight r) hw
  refine AddSubgroup.closure_mono ?_ hmap
  rintro - ⟨z, ⟨x, y, rfl⟩, rfl⟩
  exact ⟨x, y * r, by change x * a * (y * r) = x * a * y * r; simp only [mul_assoc]⟩

end SandwichHelpers

section IdempotentAssociative

variable {R : Type*} [NonUnitalRing R] [IsSimpleRing R]

/-- In an associative (possibly non-unital) simple ring `R` with `productIdeal R = ⊤`, the total
left annihilator vanishes: `(∀ x : R, a * x = 0) → a = 0`. -/
theorem eq_zero_of_forall_mul_right_eq_zero_of_productIdeal_eq_top
    (htop : TwoSidedIdeal.productIdeal R = ⊤) {a : R} (ha : ∀ x : R, a * x = 0) : a = 0 := by
  let L₀ : TwoSidedIdeal R := TwoSidedIdeal.mk' {b : R | ∀ x : R, b * x = 0}
    (fun x ↦ zero_mul x)
    (fun {b₁ b₂} (h₁ : ∀ x, b₁ * x = 0) (h₂ : ∀ x, b₂ * x = 0) x ↦ by
      rw [add_mul, h₁ x, h₂ x, add_zero])
    (fun {b} (hb : ∀ x, b * x = 0) x ↦ by rw [neg_mul, hb x, neg_zero])
    (fun {r b} (hb : ∀ x, b * x = 0) x ↦ by rw [mul_assoc, hb x, mul_zero])
    (fun {b r} (hb : ∀ x, b * x = 0) x ↦ by rw [mul_assoc, hb (r * x)])
  have hmem_L₀ : ∀ b : R, b ∈ L₀ ↔ ∀ x : R, b * x = 0 :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _
  have hne_top : L₀ ≠ ⊤ := fun hL ↦ by
    have hmul0 : ∀ u v : R, u * v = 0 := fun u v ↦
      (hmem_L₀ u).mp (hL ▸ TwoSidedIdeal.mem_top R) v
    exact bot_ne_top ((TwoSidedIdeal.productIdeal_eq_bot_iff.mpr hmul0).symm.trans htop)
  have hbot : L₀ = ⊥ := (eq_bot_or_eq_top L₀).resolve_right hne_top
  exact (TwoSidedIdeal.mem_bot R).mp (hbot ▸ (hmem_L₀ a).mpr ha)

/-- In an associative (possibly non-unital) simple ring `R` with nonzero multiplication
(`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`), `(∀ x : R, a * x = 0) → a = 0`. -/
theorem eq_zero_of_forall_mul_right_eq_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) {a : R}
    (ha : ∀ x : R, a * x = 0) : a = 0 :=
  eq_zero_of_forall_mul_right_eq_zero_of_productIdeal_eq_top
    (productIdeal_eq_top_iff_exists_mul_ne_zero.mpr hmul) ha

/-- In an associative (possibly non-unital) simple ring `R` with `productIdeal R = ⊤`, the total
right annihilator vanishes: `(∀ x : R, x * a = 0) → a = 0`. -/
theorem eq_zero_of_forall_mul_left_eq_zero_of_productIdeal_eq_top
    (htop : TwoSidedIdeal.productIdeal R = ⊤) {a : R} (ha : ∀ x : R, x * a = 0) : a = 0 := by
  let R₀ : TwoSidedIdeal R := TwoSidedIdeal.mk' {b : R | ∀ x : R, x * b = 0}
    (fun x ↦ mul_zero x)
    (fun {b₁ b₂} (h₁ : ∀ x, x * b₁ = 0) (h₂ : ∀ x, x * b₂ = 0) x ↦ by
      rw [mul_add, h₁ x, h₂ x, add_zero])
    (fun {b} (hb : ∀ x, x * b = 0) x ↦ by rw [mul_neg, hb x, neg_zero])
    (fun {r b} (hb : ∀ x, x * b = 0) x ↦ by rw [← mul_assoc, hb (x * r)])
    (fun {b r} (hb : ∀ x, x * b = 0) x ↦ by rw [← mul_assoc, hb x, zero_mul])
  have hmem_R₀ : ∀ b : R, b ∈ R₀ ↔ ∀ x : R, x * b = 0 :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _
  have hne_top : R₀ ≠ ⊤ := fun hR ↦ by
    have hmul0 : ∀ u v : R, u * v = 0 := fun u v ↦
      (hmem_R₀ v).mp (hR ▸ TwoSidedIdeal.mem_top R) u
    exact bot_ne_top ((TwoSidedIdeal.productIdeal_eq_bot_iff.mpr hmul0).symm.trans htop)
  have hbot : R₀ = ⊥ := (eq_bot_or_eq_top R₀).resolve_right hne_top
  exact (TwoSidedIdeal.mem_bot R).mp (hbot ▸ (hmem_R₀ a).mpr ha)

/-- In an associative (possibly non-unital) simple ring `R` with nonzero multiplication
(`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`), `(∀ x : R, x * a = 0) → a = 0`. -/
theorem eq_zero_of_forall_mul_left_eq_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) {a : R}
    (ha : ∀ x : R, x * a = 0) : a = 0 :=
  eq_zero_of_forall_mul_left_eq_zero_of_productIdeal_eq_top
    (productIdeal_eq_top_iff_exists_mul_ne_zero.mpr hmul) ha

/-- In an associative (possibly non-unital) simple ring `R` with `productIdeal R = ⊤`, an element
`a : R` is nonzero if and only if the additive subgroup generated by `{x * a * y | x, y : R}`
equals `⊤`. -/
theorem ne_zero_iff_closure_mul_mul_eq_top_of_productIdeal_eq_top
    (htop : TwoSidedIdeal.productIdeal R = ⊤) (a : R) :
    a ≠ 0 ↔ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} = ⊤ := by
  refine ⟨fun ha ↦ ?_, fun hcl ↦ ?_⟩
  · have ⟨x₁, hx₁⟩ : ∃ x₁ : R, x₁ * a ≠ 0 := by
      by_contra! h0
      exact ha (eq_zero_of_forall_mul_left_eq_zero_of_productIdeal_eq_top htop h0)
    have ⟨y₁, hy₁⟩ : ∃ y₁ : R, x₁ * a * y₁ ≠ 0 := by
      by_contra! h0
      exact hx₁ (eq_zero_of_forall_mul_right_eq_zero_of_productIdeal_eq_top htop h0)
    let Hₐ : TwoSidedIdeal R :=
      TwoSidedIdeal.mk' (AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z})
        (AddSubgroup.zero_mem _)
        (fun hx hy ↦ AddSubgroup.add_mem _ hx hy)
        (fun hx ↦ AddSubgroup.neg_mem _ hx)
        (fun {r _} hw ↦ mul_left_mem_closure_sandwich a r hw)
        (fun {_ r} hw ↦ mul_right_mem_closure_sandwich a r hw)
    have hmem : ∀ w : R, w ∈ Hₐ ↔
        w ∈ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} :=
      TwoSidedIdeal.mem_mk' _ _ _ _ _ _
    have hne_bot : Hₐ ≠ ⊥ := fun hbot ↦
      hy₁ ((TwoSidedIdeal.mem_bot R).mp
        (hbot ▸ (hmem (x₁ * a * y₁)).mpr (AddSubgroup.subset_closure ⟨x₁, y₁, rfl⟩)))
    have hHtop : Hₐ = ⊤ := (eq_bot_or_eq_top Hₐ).resolve_left hne_bot
    exact eq_top_iff.mpr fun z _ ↦ (hmem z).mp (hHtop ▸ TwoSidedIdeal.mem_top R)
  · rintro rfl
    obtain ⟨z, hz⟩ := exists_ne (0 : R)
    have hbot : AddSubgroup.closure {w : R | ∃ x y : R, x * (0 : R) * y = w} = ⊥ :=
      AddSubgroup.closure_eq_bot_iff.mpr fun w ⟨x, y, hw⟩ ↦ by simp [← hw]
    exact hz (AddSubgroup.mem_bot.mp (hbot ▸ hcl ▸ AddSubgroup.mem_top z))

/-- In an associative (possibly non-unital) simple ring `R` with nonzero multiplication
(`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`), `a ≠ 0 ↔ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} = ⊤`.
-/
theorem ne_zero_iff_closure_mul_mul_eq_top (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) (a : R) :
    a ≠ 0 ↔ AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} = ⊤ :=
  ne_zero_iff_closure_mul_mul_eq_top_of_productIdeal_eq_top
    (productIdeal_eq_top_iff_exists_mul_ne_zero.mpr hmul) a

/-- Symmetric orientation of `ne_zero_iff_closure_mul_mul_eq_top`. -/
theorem closure_mul_mul_eq_top_iff_ne_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) (a : R) :
    AddSubgroup.closure {z : R | ∃ x y : R, x * a * y = z} = ⊤ ↔ a ≠ 0 :=
  (ne_zero_iff_closure_mul_mul_eq_top hmul a).symm

/-- In an associative (possibly non-unital) simple ring `R` with `productIdeal R = ⊤`, the zero
two-sided ideal `(⊥ : TwoSidedIdeal R)` is prime. -/
theorem isPrime_bot_of_productIdeal_eq_top (htop : TwoSidedIdeal.productIdeal R = ⊤) :
    (⊥ : TwoSidedIdeal R).IsPrime where
  ne_top' := bot_ne_top
  le_or_le' {I J} hIJ := by
    rcases eq_bot_or_eq_top I with rfl | rfl
    · exact Or.inl le_rfl
    · rcases eq_bot_or_eq_top J with rfl | rfl
      · exact Or.inr le_rfl
      · rw [← TwoSidedIdeal.productIdeal_eq_top_mul_top, htop] at hIJ
        exact False.elim (bot_ne_top (le_bot_iff.mp hIJ).symm)

/-- In an associative (possibly non-unital) simple ring `R` with nonzero multiplication
(`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`), `(⊥ : TwoSidedIdeal R)` is a prime two-sided ideal. -/
theorem isPrime_bot_of_exists_mul_ne_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) :
    (⊥ : TwoSidedIdeal R).IsPrime :=
  isPrime_bot_of_productIdeal_eq_top (productIdeal_eq_top_iff_exists_mul_ne_zero.mpr hmul)

/-- Every associative (possibly non-unital) simple ring `R` with `productIdeal R = ⊤` is a prime
ring (`IsPrimeRing R`). -/
theorem isPrimeRing_of_productIdeal_eq_top (htop : TwoSidedIdeal.productIdeal R = ⊤) :
    IsPrimeRing R :=
  ⟨isPrime_bot_of_productIdeal_eq_top htop⟩

/-- Every associative (possibly non-unital) simple ring `R` with nonzero multiplication
(`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`) is a prime ring (`IsPrimeRing R`). -/
theorem isPrimeRing_of_exists_mul_ne_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0) :
    IsPrimeRing R :=
  ⟨isPrime_bot_of_exists_mul_ne_zero hmul⟩

/-- Explicit ideal-product elimination for idempotent associative simple rings: if
`I * J = ⊥`, then `I = ⊥` or `J = ⊥`. -/
theorem eq_bot_or_eq_bot_of_mul_eq_bot (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0)
    {I J : TwoSidedIdeal R} (hIJ : I * J = ⊥) : I = ⊥ ∨ J = ⊥ :=
  ((isPrime_bot_of_exists_mul_ne_zero hmul).le_or_le hIJ.le).imp le_bot_iff.mp le_bot_iff.mp

/-- Elementwise primality in an associative (possibly non-unital) simple ring `R` with
`productIdeal R = ⊤`: if `∀ r : R, a * r * b = 0`, then `a = 0` or `b = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_of_productIdeal_eq_top
    (htop : TwoSidedIdeal.productIdeal R = ⊤) {a b : R} (hab : ∀ r : R, a * r * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hcl := (ne_zero_iff_closure_mul_mul_eq_top_of_productIdeal_eq_top htop a).mp ha
    refine eq_zero_of_forall_mul_left_eq_zero_of_productIdeal_eq_top htop fun z ↦ ?_
    have hz : z ∈ AddSubgroup.closure {w : R | ∃ x y : R, x * a * y = w} :=
      hcl ▸ AddSubgroup.mem_top z
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨x, r, rfl⟩ := hw
      rw [mul_assoc, mul_assoc, ← mul_assoc a r b, hab r, mul_zero]
    | zero => exact zero_mul b
    | add _ _ _ _ ih₁ ih₂ => rw [add_mul, ih₁, ih₂, add_zero]
    | neg _ _ ih => rw [neg_mul, ih, neg_zero]

/-- Elementwise primality in an associative (possibly non-unital) simple ring `R` with nonzero
multiplication (`∃ x₀ y₀ : R, x₀ * y₀ ≠ 0`): `(∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero (hmul : ∃ x₀ y₀ : R, x₀ * y₀ ≠ 0)
    {a b : R} (hab : ∀ r : R, a * r * b = 0) : a = 0 ∨ b = 0 :=
  eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero_of_productIdeal_eq_top
    (productIdeal_eq_top_iff_exists_mul_ne_zero.mpr hmul) hab

end IdempotentAssociative

end IsSimpleRing

/-! ### 4. Zero-multiplication carrier `ZeroMul A` and `[Nontrivial]` separating witnesses -/

/-- Type wrapper equipping any additive commutative group `A` with identically zero multiplication
`x * y = 0`, producing a commutative non-unital ring `ZeroMul A` additively isomorphic to `A`. -/
structure ZeroMul (A : Type*) where
  /-- Wrap an element of `A` into `ZeroMul A`. -/
  ofAdd ::
  /-- Underlying element of `A`. -/
  toAdd : A

namespace ZeroMul

/-- Extensionality for `ZeroMul A`: two elements are equal iff their underlying values agree. -/
@[ext]
theorem ext {A : Type*} {x y : ZeroMul A} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; congr

/-- `ZeroMul A` inherits nontriviality from `A`. -/
instance instNontrivial {A : Type*} [Nontrivial A] : Nontrivial (ZeroMul A) :=
  let ⟨x, y, hxy⟩ := exists_pair_ne A
  ⟨⟨ofAdd x, ofAdd y, fun h ↦ hxy (congrArg toAdd h)⟩⟩

section AddCommGroup

variable {A : Type*} [AddCommGroup A]

/-- Zero element of `ZeroMul A`. -/
instance instZero : Zero (ZeroMul A) := ⟨⟨0⟩⟩

/-- Pointwise addition on `ZeroMul A`. -/
instance instAdd : Add (ZeroMul A) := ⟨fun x y ↦ ⟨x.toAdd + y.toAdd⟩⟩

/-- Additive negation on `ZeroMul A`. -/
instance instNeg : Neg (ZeroMul A) := ⟨fun x ↦ ⟨-x.toAdd⟩⟩

/-- Subtraction on `ZeroMul A`. -/
instance instSub : Sub (ZeroMul A) := ⟨fun x y ↦ ⟨x.toAdd - y.toAdd⟩⟩

/-- Natural scalar multiplication on `ZeroMul A`. -/
instance instSMulNat : SMul ℕ (ZeroMul A) := ⟨fun n x ↦ ⟨n • x.toAdd⟩⟩

/-- Integer scalar multiplication on `ZeroMul A`. -/
instance instSMulInt : SMul ℤ (ZeroMul A) := ⟨fun n x ↦ ⟨n • x.toAdd⟩⟩

/-- Identically zero multiplication `x * y = 0` on `ZeroMul A`. -/
instance instMul : Mul (ZeroMul A) := ⟨fun _ _ ↦ ⟨0⟩⟩

/-- Unwrapping `0 : ZeroMul A` gives `0 : A`. -/
@[simp, grind =] theorem toAdd_zero : (0 : ZeroMul A).toAdd = 0 := rfl

/-- Unwrapping a sum in `ZeroMul A` distributes over addition. -/
@[simp, grind =] theorem toAdd_add (x y : ZeroMul A) : (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Unwrapping negation in `ZeroMul A` distributes over negation. -/
@[simp, grind =] theorem toAdd_neg (x : ZeroMul A) : (-x).toAdd = -x.toAdd := rfl

/-- Unwrapping subtraction in `ZeroMul A` distributes over subtraction. -/
@[simp, grind =] theorem toAdd_sub (x y : ZeroMul A) : (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Unwrapping natural scalar multiplication in `ZeroMul A`. -/
@[simp, grind =] theorem toAdd_nsmul (n : ℕ) (x : ZeroMul A) : (n • x).toAdd = n • x.toAdd := rfl

/-- Unwrapping integer scalar multiplication in `ZeroMul A`. -/
@[simp, grind =] theorem toAdd_zsmul (n : ℤ) (x : ZeroMul A) : (n • x).toAdd = n • x.toAdd := rfl

/-- Wrapping `0 : A` gives `0 : ZeroMul A`. -/
@[simp, grind =] theorem ofAdd_zero : ofAdd (0 : A) = 0 := rfl

/-- Wrapping a sum in `A` distributes over addition in `ZeroMul A`. -/
@[simp, grind =] theorem ofAdd_add (a b : A) : ofAdd (a + b) = ofAdd a + ofAdd b := rfl

/-- Wrapping a negation in `A` distributes over negation in `ZeroMul A`. -/
@[simp, grind =] theorem ofAdd_neg (a : A) : ofAdd (-a) = -ofAdd a := rfl

/-- Every product in `ZeroMul A` equals `0`. -/
@[simp, grind =] theorem mul_eq_zero (x y : ZeroMul A) : x * y = 0 := rfl

/-- Equipping an abelian group `A` with identically zero multiplication produces a commutative
non-unital ring (`NonUnitalCommRing (ZeroMul A)`). -/
instance instNonUnitalCommRing : NonUnitalCommRing (ZeroMul A) where
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  nsmul := (· • ·)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  zsmul := (· • ·)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)
  add_comm x y := ext (add_comm x.toAdd y.toAdd)
  left_distrib _ _ _ := ext (zero_add 0).symm
  right_distrib _ _ _ := ext (zero_add 0).symm
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl

variable (A) in
/-- Canonical additive isomorphism `ZeroMul A ≃+ A` unwrapping `ZeroMul.toAdd`. -/
def toAddEquiv : ZeroMul A ≃+ A where
  toFun := toAdd
  invFun := ofAdd
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (A) in
/-- Definitional expansion of `ZeroMul.toAddEquiv`. -/
theorem toAddEquiv_def : (toAddEquiv A : ZeroMul A → A) = toAdd := by rfl

/-- Forward evaluation of `ZeroMul.toAddEquiv A`. -/
@[simp, grind =]
theorem toAddEquiv_apply (x : ZeroMul A) : toAddEquiv A x = x.toAdd := by rfl

/-- Inverse evaluation of `ZeroMul.toAddEquiv A`. -/
@[simp, grind =]
theorem toAddEquiv_symm_apply (a : A) : (toAddEquiv A).symm a = ofAdd a := by rfl

variable (A) in
/-- The product ideal of `ZeroMul A` is always `⊥`. -/
@[simp]
theorem productIdeal_eq_bot : TwoSidedIdeal.productIdeal (ZeroMul A) = ⊥ :=
  TwoSidedIdeal.productIdeal_eq_bot_iff.mpr mul_eq_zero

end AddCommGroup

section Module

variable {R A : Type*} [Semiring R] [AddCommGroup A] [Module R A]

/-- Scalar multiplication by `R` on `ZeroMul A`. -/
instance instSMul : SMul R (ZeroMul A) := ⟨fun r x ↦ ⟨r • x.toAdd⟩⟩

/-- Unwrapping scalar multiplication in `ZeroMul A` distributes over `ZeroMul.toAdd`. -/
@[simp, grind =]
theorem toAdd_smul (r : R) (x : ZeroMul A) : (r • x).toAdd = r • x.toAdd := by rfl

/-- Wrapping scalar multiplication in `A` commutes with `ZeroMul.ofAdd`. -/
@[simp, grind =]
theorem ofAdd_smul (r : R) (a : A) : ofAdd (r • a) = r • ofAdd a := by rfl

/-- `R`-module structure on `ZeroMul A` inherited from `A`. -/
instance instModule : Module R (ZeroMul A) where
  one_smul x := ext (one_smul R x.toAdd)
  mul_smul r s x := ext (mul_smul r s x.toAdd)
  smul_zero r := ext (smul_zero r)
  smul_add r x y := ext (smul_add r x.toAdd y.toAdd)
  add_smul r s x := ext (add_smul r s x.toAdd)
  zero_smul x := ext (zero_smul R x.toAdd)

/-- Trivial `IsScalarTower` instance on `ZeroMul A` since all products vanish. -/
instance instIsScalarTower : IsScalarTower R (ZeroMul A) (ZeroMul A) :=
  ⟨fun r _ _ ↦ ext (smul_zero r).symm⟩

/-- Trivial `SMulCommClass` instance on `ZeroMul A` since all products vanish. -/
instance instSMulCommClass : SMulCommClass R (ZeroMul A) (ZeroMul A) :=
  ⟨fun r _ _ ↦ ext (smul_zero r)⟩

variable (R A) in
/-- Canonical `R`-linear isomorphism `ZeroMul A ≃ₗ[R] A` unwrapping `ZeroMul.toAdd`. -/
def toLinearEquiv : ZeroMul A ≃ₗ[R] A where
  toFun := toAdd
  invFun := ofAdd
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R A) in
/-- Definitional expansion of `ZeroMul.toLinearEquiv`. -/
theorem toLinearEquiv_def : (toLinearEquiv R A : ZeroMul A → A) = toAdd := by rfl

/-- Forward evaluation of `ZeroMul.toLinearEquiv R A`. -/
@[simp, grind =]
theorem toLinearEquiv_apply (x : ZeroMul A) : toLinearEquiv R A x = x.toAdd := by rfl

/-- Inverse evaluation of `ZeroMul.toLinearEquiv R A`. -/
@[simp, grind =]
theorem toLinearEquiv_symm_apply (a : A) : (toLinearEquiv R A).symm a = ofAdd a := by rfl

end Module

section Witnesses

/-- `ZeroMul (ZMod 2)` is a commutative non-unital simple ring. -/
theorem isSimpleRing_zmod_two : IsSimpleRing (ZeroMul (ZMod 2)) :=
  (TwoSidedIdeal.isSimpleRing_iff_exists_prime_addEquiv_zmod_of_mul_eq_zero mul_eq_zero).mpr
    ⟨2, Nat.prime_two, ⟨(toAddEquiv (ZMod 2)).symm⟩⟩

/-- Typeclass instance registering `IsSimpleRing (ZeroMul (ZMod 2))`. -/
instance instIsSimpleRingZModTwo : IsSimpleRing (ZeroMul (ZMod 2)) :=
  isSimpleRing_zmod_two

/-- In `ZeroMul (ZMod 2)`, the product ideal is `⊥`. -/
theorem productIdeal_zmod_two : TwoSidedIdeal.productIdeal (ZeroMul (ZMod 2)) = ⊥ :=
  productIdeal_eq_bot (ZMod 2)

/-- In `ZeroMul (ZMod 2)`, the zero two-sided ideal `⊥` is *not* prime (`⊤ * ⊤ = ⊥` while
`⊤ ≠ ⊥`). -/
theorem not_isPrime_bot_zmod_two : ¬ (⊥ : TwoSidedIdeal (ZeroMul (ZMod 2))).IsPrime := by
  intro hP
  have hprod : (⊤ : TwoSidedIdeal (ZeroMul (ZMod 2))) * ⊤ ≤ ⊥ := by
    rw [← TwoSidedIdeal.productIdeal_eq_top_mul_top, productIdeal_zmod_two]
  rcases hP.le_or_le hprod with h | h <;> exact top_ne_bot (le_bot_iff.mp h)

/-- `ZeroMul (ZMod 2)` is *not* a prime ring, separating general non-unital simple rings from
prime rings. -/
theorem not_isPrimeRing_zmod_two : ¬ IsPrimeRing (ZeroMul (ZMod 2)) :=
  fun h ↦ not_isPrime_bot_zmod_two h.isPrime_bot

end Witnesses

end ZeroMul

namespace IsSimpleRing

section SeparatingWitnesses

/-- The field `ℚ` of rational numbers is an associative simple ring. -/
theorem isSimpleRing_rat : IsSimpleRing ℚ :=
  DivisionRing.isSimpleRing ℚ

/-- In `ℚ`, the product ideal equals `⊤`. -/
theorem productIdeal_rat : TwoSidedIdeal.productIdeal ℚ = ⊤ :=
  productIdeal_eq_top_iff_exists_mul_ne_zero.mpr ⟨1, 1, by norm_num⟩

/-- `ℚ` is a prime ring (`IsPrimeRing ℚ`). -/
theorem isPrimeRing_rat : IsPrimeRing ℚ :=
  inferInstance

/-- Separating `[Nontrivial]` negative witness: there exists a nontrivial commutative non-unital
simple ring (`ZeroMul (ZMod 2)`) whose product ideal is `⊥` and which is not a prime ring. -/
theorem exists_nontrivial_isSimpleRing_not_isPrimeRing :
    ∃ (R : Type) (instR : NonUnitalCommRing R),
      @Nontrivial R ∧ @IsSimpleRing R instR.toNonUnitalNonAssocRing ∧
        @TwoSidedIdeal.productIdeal R instR.toNonUnitalNonAssocRing = ⊥ ∧
        ¬ @IsPrimeRing R instR.toNonUnitalRing :=
  ⟨ZeroMul (ZMod 2), inferInstance, inferInstance, ZeroMul.isSimpleRing_zmod_two,
    ZeroMul.productIdeal_zmod_two, ZeroMul.not_isPrimeRing_zmod_two⟩

/-- Separating `[Nontrivial]` positive witness: there exists a nontrivial associative simple ring
(`ℚ`) whose product ideal is `⊤` and which is a prime ring. -/
theorem exists_nontrivial_isSimpleRing_isPrimeRing :
    ∃ (R : Type) (instR : NonUnitalRing R),
      @Nontrivial R ∧ @IsSimpleRing R instR.toNonUnitalNonAssocRing ∧
        @TwoSidedIdeal.productIdeal R instR.toNonUnitalNonAssocRing = ⊤ ∧
        @IsPrimeRing R instR :=
  ⟨ℚ, inferInstance, inferInstance, isSimpleRing_rat, productIdeal_rat, isPrimeRing_rat⟩

end SeparatingWitnesses

end IsSimpleRing

/-! ### 5. Centroid commutativity, unital center isomorphism, and Schur's centroid theorem -/

namespace CentroidHom

section IdempotentCommutativity

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- For centroid homomorphisms `φ, ψ : CentroidHom R` and elements `x, y : R`,
`(φ * ψ) (x * y) = φ x * ψ y`. -/
theorem mul_apply_mul (φ ψ : CentroidHom R) (x y : R) :
    (φ * ψ) (x * y) = φ x * ψ y := by
  rw [mul_apply, map_mul_left, map_mul_right]

/-- Any two centroid homomorphisms `φ, ψ : CentroidHom R` commute on every pairwise product:
`(φ * ψ) (x * y) = (ψ * φ) (x * y)`. -/
theorem mul_apply_mul_comm (φ ψ : CentroidHom R) (x y : R) :
    (φ * ψ) (x * y) = (ψ * φ) (x * y) :=
  comp_mul_comm φ ψ x y

/-- Whenever `TwoSidedIdeal.productIdeal R = ⊤`, the centroid `CentroidHom R` is commutative:
`φ * ψ = ψ * φ` for all `φ, ψ : CentroidHom R`. -/
theorem mul_comm_of_productIdeal_eq_top (h : TwoSidedIdeal.productIdeal R = ⊤)
    (φ ψ : CentroidHom R) : φ * ψ = ψ * φ := by
  ext z
  have hz : z ∈ AddSubgroup.closure {w : R | ∃ x y : R, x * y = w} :=
    TwoSidedIdeal.mem_productIdeal_iff.mp (h.symm ▸ TwoSidedIdeal.mem_top R)
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    exact mul_apply_mul_comm φ ψ x y
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | neg _ _ ih => rw [map_neg, map_neg, ih]

/-- Commutative ring structure on `CentroidHom R` for any (possibly non-unital, possibly
non-associative) idempotent ring (`TwoSidedIdeal.productIdeal R = ⊤`). -/
@[instance_reducible]
def commRingOfProductIdealEqTop (h : TwoSidedIdeal.productIdeal R = ⊤) :
    CommRing (CentroidHom R) where
  __ := instRing
  mul_comm := mul_comm_of_productIdeal_eq_top h

end IdempotentCommutativity

section UnitalCenter

/-- Explicit ring isomorphism `Subring.center R ≃+* CentroidHom R` for an associative unital ring
`R`, sending `c ∈ Subring.center R` to left multiplication `x ↦ c * x` with inverse `φ ↦ φ 1`. -/
def subringCenterRingEquiv (R : Type*) [Ring R] : Subring.center R ≃+* CentroidHom R where
  toFun c :=
    { toFun := fun x ↦ (c : R) * x
      map_zero' := mul_zero (c : R)
      map_add' := mul_add (c : R)
      map_mul_left' := fun a b ↦ by
        change (c : R) * (a * b) = a * ((c : R) * b)
        rw [← mul_assoc, (Subring.mem_center_iff.mp c.property a).symm, mul_assoc]
      map_mul_right' := fun a b ↦ (mul_assoc (c : R) a b).symm }
  invFun φ :=
    ⟨φ 1, Subring.mem_center_iff.mpr fun x ↦ by
      have h1 : φ x = φ 1 * x := by simpa only [one_mul] using map_mul_right φ 1 x
      have h2 : φ x = x * φ 1 := by simpa only [mul_one] using map_mul_left φ x 1
      exact h2.symm.trans h1⟩
  left_inv c := Subtype.ext (mul_one (c : R))
  right_inv φ := ext fun x ↦ by
    change φ 1 * x = φ x
    simpa only [one_mul] using (map_mul_right φ 1 x).symm
  map_mul' c₁ c₂ := ext fun x ↦ mul_assoc (c₁ : R) (c₂ : R) x
  map_add' c₁ c₂ := ext fun x ↦ add_mul (c₁ : R) (c₂ : R) x

/-- Forward evaluation of `CentroidHom.subringCenterRingEquiv R`: central `c` acts as left
multiplication `x ↦ c * x`. -/
@[simp, grind =]
theorem subringCenterRingEquiv_apply {R : Type*} [Ring R] (c : Subring.center R) (x : R) :
    subringCenterRingEquiv R c x = (c : R) * x := by rfl

/-- Underlying ring element of `(CentroidHom.subringCenterRingEquiv R).symm φ` is `φ 1`. -/
@[simp, grind =]
theorem coe_subringCenterRingEquiv_symm_apply {R : Type*} [Ring R] (φ : CentroidHom R) :
    ((subringCenterRingEquiv R).symm φ : R) = φ 1 := by rfl

end UnitalCenter

section BijectiveInverse

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The inverse of a bijective centroid homomorphism `φ : CentroidHom R` is again a centroid
homomorphism. -/
noncomputable def invOfBijective (φ : CentroidHom R) (hφ : Function.Bijective φ) :
    CentroidHom R where
  __ := (AddEquiv.ofBijective (φ : R →+ R) hφ).symm.toAddMonoidHom
  map_mul_left' a b := by
    let e := AddEquiv.ofBijective (φ : R →+ R) hφ
    have he : ∀ x : R, φ (e.symm x) = x := e.apply_symm_apply
    apply hφ.1
    change φ (e.symm (a * b)) = φ (a * e.symm b)
    rw [he, map_mul_left, he]
  map_mul_right' a b := by
    let e := AddEquiv.ofBijective (φ : R →+ R) hφ
    have he : ∀ x : R, φ (e.symm x) = x := e.apply_symm_apply
    apply hφ.1
    change φ (e.symm (a * b)) = φ (e.symm a * b)
    rw [he, map_mul_right, he]

/-- Underlying additive monoid homomorphism of `CentroidHom.invOfBijective`. -/
theorem invOfBijective_def (φ : CentroidHom R) (hφ : Function.Bijective φ) :
    (φ.invOfBijective hφ : R →+ R) = (AddEquiv.ofBijective (φ : R →+ R) hφ).symm.toAddMonoidHom :=
  by rfl

/-- Left-inverse cancellation for `CentroidHom.invOfBijective`. -/
@[simp, grind =]
theorem invOfBijective_apply (φ : CentroidHom R) (hφ : Function.Bijective φ) (x : R) :
    φ.invOfBijective hφ (φ x) = x :=
  (AddEquiv.ofBijective (φ : R →+ R) hφ).symm_apply_apply x

/-- Right-inverse cancellation for `CentroidHom.invOfBijective`. -/
@[simp, grind =]
theorem apply_invOfBijective (φ : CentroidHom R) (hφ : Function.Bijective φ) (y : R) :
    φ (φ.invOfBijective hφ y) = y :=
  (AddEquiv.ofBijective (φ : R →+ R) hφ).apply_symm_apply y

/-- Right-multiplicative inverse law `φ * φ.invOfBijective hφ = 1` in `CentroidHom R`. -/
@[simp, grind =]
theorem mul_invOfBijective (φ : CentroidHom R) (hφ : Function.Bijective φ) :
    φ * φ.invOfBijective hφ = 1 :=
  ext (apply_invOfBijective φ hφ)

/-- Left-multiplicative inverse law `φ.invOfBijective hφ * φ = 1` in `CentroidHom R`. -/
@[simp, grind =]
theorem invOfBijective_mul (φ : CentroidHom R) (hφ : Function.Bijective φ) :
    φ.invOfBijective hφ * φ = 1 :=
  ext (invOfBijective_apply φ hφ)

end BijectiveInverse

section SchurSimpleRing

variable {R : Type*} [NonUnitalNonAssocRing R] [IsSimpleRing R]

/-- Over a simple ring `R`, `0 ≠ 1` in `CentroidHom R`. -/
theorem zero_ne_one : (0 : CentroidHom R) ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : R)
  exact fun h ↦ hx (by simpa using congr($h x).symm)

/-- The centroid `CentroidHom R` of any simple ring `R` is nontrivial. -/
instance instNontrivial : Nontrivial (CentroidHom R) :=
  ⟨⟨0, 1, zero_ne_one⟩⟩

/-- **Schur's lemma for the centroid**: every nonzero centroid homomorphism `φ : CentroidHom R` of
a (possibly non-unital, possibly non-associative) simple ring `R` is bijective. -/
theorem bijective_of_ne_zero {φ : CentroidHom R} (hφ : φ ≠ 0) : Function.Bijective φ := by
  have ⟨a, ha⟩ : ∃ a : R, φ a ≠ 0 := by
    by_contra! h0
    exact hφ (ext h0)
  have hker_ne_top : φ.ker ≠ ⊤ := fun htop ↦
    ha (mem_ker_iff.mp (htop ▸ TwoSidedIdeal.mem_top R))
  have hrange_ne_bot : φ.range ≠ ⊥ := fun hbot ↦
    ha ((TwoSidedIdeal.mem_bot R).mp (hbot ▸ mem_range_iff.mpr ⟨a, rfl⟩))
  exact ⟨ker_eq_bot_iff.mp ((eq_bot_or_eq_top φ.ker).resolve_right hker_ne_top),
    range_eq_top_iff.mp ((eq_bot_or_eq_top φ.range).resolve_left hrange_ne_bot)⟩

/-- Commutativity of the centroid `CentroidHom R` of any (possibly non-unital, possibly
non-associative) simple ring `R`, valid across both the zero-multiplication (`R² = ⊥`) and
idempotent (`R² = ⊤`) branches of the product dichotomy. -/
theorem mul_comm_of_isSimpleRing (φ ψ : CentroidHom R) : φ * ψ = ψ * φ := by
  rcases IsSimpleRing.forall_mul_eq_zero_or_productIdeal_eq_top R with hmul | htop
  · have : IsSimpleAddGroup R :=
      (TwoSidedIdeal.isSimpleRing_iff_isSimpleAddGroup_of_mul_eq_zero hmul).mp inferInstance
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := R)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (φ g))
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (ψ g))
    ext x
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg x)
    have h₁ : (φ * ψ) (k • g) = (k * n * m) • g := by
      rw [mul_apply, map_zsmul, map_zsmul, ← hn, map_zsmul, ← hm, smul_smul, smul_smul, mul_assoc]
    have h₂ : (ψ * φ) (k • g) = (k * m * n) • g := by
      rw [mul_apply, map_zsmul, map_zsmul, ← hm, map_zsmul, ← hn, smul_smul, smul_smul, mul_assoc]
    rw [h₁, h₂]
    congr 1
    ring
  · exact mul_comm_of_productIdeal_eq_top htop φ ψ

/-- Commutative ring instance on `CentroidHom R` for any simple ring `R`. -/
instance instCommRingOfIsSimpleRing : CommRing (CentroidHom R) where
  __ := instRing
  mul_comm := mul_comm_of_isSimpleRing

/-- **Schur's Theorem for the Centroid** (`IsField` form): for any (possibly non-unital, possibly
non-associative) simple ring `R`, `CentroidHom R` is a field. -/
theorem isField : IsField (CentroidHom R) where
  exists_pair_ne := ⟨0, 1, zero_ne_one⟩
  mul_comm := mul_comm_of_isSimpleRing
  mul_inv_cancel {φ} hφ :=
    ⟨φ.invOfBijective (bijective_of_ne_zero hφ),
      mul_invOfBijective φ (bijective_of_ne_zero hφ)⟩

/-- **Schur's Theorem for the Centroid** (`Field` instance): the centroid `CentroidHom R` of any
(possibly non-unital, possibly non-associative) simple ring `R` carries a canonical `Field`
structure extending `instCommRingOfIsSimpleRing`. -/
noncomputable instance instFieldOfIsSimpleRing : Field (CentroidHom R) :=
  isField.toField

end SchurSimpleRing

end CentroidHom
