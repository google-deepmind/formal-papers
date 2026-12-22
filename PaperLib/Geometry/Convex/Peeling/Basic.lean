/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Extreme

/-!
# Convex-Hull Peeling Sequences, Minimum Peeling Numbers, and Partition Bounds

This module develops the combinatorial convex-geometry theory of finite-set extreme points,
convex-hull peeling sequences, the peeling number $\pi(P)$, the minimum peeling number
$g_d(n)$ over general-position $n$-point configurations in `EuclideanSpace ℝ (Fin d)`, and the
Dumitrescu–Tóth partition upper bound:

1. **Finite-set convex-hull extreme-point criteria**:
   `PaperLib.Convex.mem_extremePoints_convexHull_finset_iff`,
   `PaperLib.Convex.mem_extremePoints_convexHull_of_lt`,
   `PaperLib.Convex.extremePoints_convexHull_map_affineEquiv`, and
   `PaperLib.Convex.extremePoints_convexHull_affineIndependent`.
2. **Peeling sequences and peeling number**:
   `PaperLib.Convex.IsPeelingSeq`, duplicate-freeness, permutation membership, affine-equivalence
   invariance, subset restriction `PaperLib.Convex.IsPeelingSeq.filter_mem`,
   `PaperLib.Convex.peelingSeqs`, and `PaperLib.Convex.peelingNumber` (with empty, singleton,
   pair, affine-independent, factorial, and positivity results).
3. **Minimum peeling number $g_d(n)$**:
   `PaperLib.EuclideanSpace.minPeelingNumber`, attainment via
   `PaperLib.EuclideanSpace.momentCurveFinset`, positivity, factorial upper bound, exact small-$n$
   evaluations, and dimension-$0$ sharpness.
4. **Dumitrescu–Tóth partition bound**:
   `PaperLib.Convex.peelingNumber_partition_le_multinomial`,
   `PaperLib.Convex.peelingNumber_partition_le_pow`, and
   `PaperLib.Convex.peelingNumber_partition_fin_le`.
5. **Concrete witnesses**:
   singletons ($1$), distinct pairs ($2$), affinely independent triples ($6$), and
   `PaperLib.EuclideanSpace.nonConvexWitness4` $= \{(0, 0), (3, 0), (0, 3), (1, 1)\}$ satisfying
   $\pi(P) = 18 < 24 = 4!$ and $g_2(4) \le 18$.

## Main declarations

* `PaperLib.Convex.extremePoints_image_affineEquiv`,
  `PaperLib.Convex.mem_extremePoints_convexHull_finset_iff`,
  `PaperLib.Convex.mem_extremePoints_convexHull_of_lt`,
  `PaperLib.Convex.extremePoints_convexHull_map_affineEquiv`,
  `PaperLib.Convex.extremePoints_convexHull_affineIndependent`
* `PaperLib.Convex.IsPeelingSeq`, `PaperLib.Convex.isPeelingSeq_empty_iff`,
  `PaperLib.Convex.isPeelingSeq_nil_iff`, `PaperLib.Convex.isPeelingSeq_cons_iff`,
  `PaperLib.Convex.IsPeelingSeq.nodup`, `PaperLib.Convex.IsPeelingSeq.toFinset_eq`,
  `PaperLib.Convex.IsPeelingSeq.length_eq`, `PaperLib.Convex.IsPeelingSeq.mem_permutations`,
  `PaperLib.Convex.isPeelingSeq_map_affineEquiv_iff`, `PaperLib.Convex.IsPeelingSeq.filter_mem`
* `PaperLib.Convex.peelingSeqs`, `PaperLib.Convex.mem_peelingSeqs_iff`,
  `PaperLib.Convex.peelingNumber`, `PaperLib.Convex.peelingNumber_def`,
  `PaperLib.Convex.peelingNumber_eq_ncard`, `PaperLib.Convex.peelingNumber_empty`,
  `PaperLib.Convex.peelingNumber_singleton`, `PaperLib.Convex.peelingNumber_pair`,
  `PaperLib.Convex.peelingNumber_map_affineEquiv`, `PaperLib.Convex.peelingNumber_le_factorial`,
  `PaperLib.Convex.peelingNumber_eq_sum_erase`,
  `PaperLib.Convex.peelingNumber_eq_factorial_of_affineIndependent`,
  `PaperLib.Convex.peelingNumber_three_of_affineIndependent`, `PaperLib.Convex.peelingNumber_pos`
* `PaperLib.EuclideanSpace.minPeelingNumber`, `PaperLib.EuclideanSpace.minPeelingNumber_def`,
  `PaperLib.EuclideanSpace.minPeelingNumber_le_of_isInGeneralPositionSet`,
  `PaperLib.EuclideanSpace.exists_eq_minPeelingNumber`,
  `PaperLib.EuclideanSpace.minPeelingNumber_pos`,
  `PaperLib.EuclideanSpace.minPeelingNumber_le_factorial`,
  `PaperLib.EuclideanSpace.minPeelingNumber_zero_right`,
  `PaperLib.EuclideanSpace.minPeelingNumber_one_right`,
  `PaperLib.EuclideanSpace.minPeelingNumber_eq_factorial_of_le`,
  `PaperLib.EuclideanSpace.minPeelingNumber_zero_dim_of_two_le`
* `PaperLib.Convex.peelingNumber_partition_le_multinomial`,
`PaperLib.Convex.peelingNumber_partition_le_pow`, `PaperLib.Convex.peelingNumber_partition_fin_le`
* `PaperLib.EuclideanSpace.nonConvexWitness4`, `PaperLib.EuclideanSpace.card_nonConvexWitness4`,
  `PaperLib.EuclideanSpace.isInGeneralPositionSet_nonConvexWitness4`,
  `PaperLib.EuclideanSpace.not_mem_extremePoints_nonConvexWitness4`,
  `PaperLib.EuclideanSpace.extremePoints_convexHull_nonConvexWitness4`,
  `PaperLib.EuclideanSpace.peelingNumber_nonConvexWitness4`,
  `PaperLib.EuclideanSpace.peelingNumber_nonConvexWitness4_lt_factorial`,
  `PaperLib.EuclideanSpace.minPeelingNumber_two_four_le`

## References

* André Hisatsuga, Griffin Johnston, Rafael Miyazaki, *A base-$8$ upper bound for planar peeling
  sequences*, arXiv:2609.13122 (2026) (CC BY 4.0).
-/

namespace PaperLib

public section

open scoped Nat

namespace Convex

section ExtremePoints

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine equivalence maps extreme points of a set `S` onto extreme points of `T '' S`. -/
theorem extremePoints_image_affineEquiv (T : E ≃ᵃ[ℝ] F) (S : Set E) :
    (T '' S).extremePoints ℝ = T '' S.extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := T.surjective y
  have hseg : ∀ a b : E, T '' openSegment ℝ a b = openSegment ℝ (T a) (T b) :=
    fun a b ↦ image_openSegment ℝ T.toAffineMap a b
  rw [T.injective.mem_set_image]
  simp only [_root_.mem_extremePoints, T.injective.mem_set_image, T.surjective.forall,
    T.injective.eq_iff, ← hseg]

/-- A point `x` is an extreme point of `convexHull ℝ (P : Set E)` for a finite set `P` if and
only if `x ∈ P` and `x` does not lie in the convex hull of `P.erase x`. -/
theorem mem_extremePoints_convexHull_finset_iff [DecidableEq E] {P : Finset E} {x : E} :
    x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ ↔
      x ∈ P ∧ x ∉ convexHull ℝ ((P.erase x : Finset E) : Set E) := by
  constructor
  · intro hx
    refine ⟨extremePoints_convexHull_subset hx, fun hmem ↦ ?_⟩
    have hnot := ((convex_convexHull ℝ (P : Set E)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff
      ).mp hx
    have hsub : ((P.erase x : Finset E) : Set E) ⊆ convexHull ℝ (P : Set E) \ {x} := by
      rw [Finset.coe_erase]
      exact Set.sdiff_subset_sdiff_left (subset_convexHull ℝ (P : Set E))
    exact hnot.2 (convexHull_mono hsub hmem)
  · rintro ⟨hxP, hxnot⟩
    rcases (P.erase x).eq_empty_or_nonempty with hemp | hne
    · have hP : P = {x} := by
        rw [← Finset.insert_erase hxP, hemp]
        rfl
      rw [hP, Finset.coe_singleton, convexHull_singleton, _root_.extremePoints_singleton]
      exact Set.mem_singleton x
    · have hPset : (P : Set E) = insert x ((P.erase x : Finset E) : Set E) := by
        rw [← Finset.coe_insert, Finset.insert_erase hxP]
      have hjoin : convexHull ℝ (P : Set E) =
          convexJoin ℝ {x} (convexHull ℝ ((P.erase x : Finset E) : Set E)) := by
        rw [hPset]
        exact convexHull_insert hne
      refine _root_.mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hxP, ?_⟩
      intro x₁ hx₁ x₂ hx₂ hxseg
      rw [hjoin] at hx₁ hx₂
      rcases _root_.mem_convexJoin.mp hx₁ with ⟨u₁, hu₁, y₁, hy₁, hx₁seg⟩
      rcases _root_.mem_convexJoin.mp hx₂ with ⟨u₂, hu₂, y₂, hy₂, hx₂seg⟩
      rcases hx₁seg with ⟨s₁, t₁, hs₁, ht₁, hst₁, hx₁eq⟩
      rcases hx₂seg with ⟨s₂, t₂, hs₂, ht₂, hst₂, hx₂eq⟩
      rw [Set.mem_singleton_iff.mp hu₁] at hx₁eq
      rw [Set.mem_singleton_iff.mp hu₂] at hx₂eq
      rcases hxseg with ⟨a, b, ha, hb, hab, hmix⟩
      let w : ℝ := a * t₁ + b * t₂
      have hw_nonneg : 0 ≤ w := by positivity
      have hcomb : w • x = (a * t₁) • y₁ + (b * t₂) • y₂ := by
        have h1 : x = (a * s₁ + b * s₂) • x + ((a * t₁) • y₁ + (b * t₂) • y₂) := by
          calc x = a • x₁ + b • x₂ := hmix.symm
            _ = a • (s₁ • x + t₁ • y₁) + b • (s₂ • x + t₂ • y₂) := by rw [hx₁eq, hx₂eq]
            _ = (a * s₁ + b * s₂) • x + ((a * t₁) • y₁ + (b * t₂) • y₂) := by module
        have hw1 : w = 1 - (a * s₁ + b * s₂) := by
          dsimp [w]
          nlinarith
        rw [hw1, sub_smul, one_smul]
        exact sub_eq_of_eq_add' h1
      rcases hw_nonneg.eq_or_lt with hw0 | hwpos
      · have hat1 : a * t₁ = 0 := by
          have hbt2 : 0 ≤ b * t₂ := mul_nonneg hb.le ht₂
          dsimp [w] at hw0
          linarith [mul_nonneg ha.le ht₁]
        have ht10 : t₁ = 0 := (mul_eq_zero.mp hat1).resolve_left ha.ne'
        have hs11 : s₁ = 1 := by linarith
        rw [← hx₁eq, ht10, hs11, one_smul, zero_smul, add_zero]
      · exfalso
        have hdiv : (a * t₁ / w) • y₁ + (b * t₂ / w) • y₂ = x := by
          calc (a * t₁ / w) • y₁ + (b * t₂ / w) • y₂
              = w⁻¹ • ((a * t₁) • y₁ + (b * t₂) • y₂) := by
                  simp only [div_eq_inv_mul, ← smul_smul, smul_add]
            _ = w⁻¹ • (w • x) := by rw [← hcomb]
            _ = x := inv_smul_smul₀ hwpos.ne' x
        have hmem : (a * t₁ / w) • y₁ + (b * t₂ / w) • y₂ ∈
            convexHull ℝ ((P.erase x : Finset E) : Set E) :=
          (convex_iff_add_mem.mp (convex_convexHull ℝ _)) hy₁ hy₂
            (div_nonneg (mul_nonneg ha.le ht₁) hwpos.le)
            (div_nonneg (mul_nonneg hb.le ht₂) hwpos.le)
            (by rw [← add_div]; exact div_self hwpos.ne')
        exact hxnot (by rwa [hdiv] at hmem)

/-- If `x ∈ P` strictly maximizes a linear functional `ℓ : E →ₗ[ℝ] ℝ` among all points of `P`,
then `x` is an extreme point of `convexHull ℝ (P : Set E)`. -/
theorem mem_extremePoints_convexHull_of_lt {P : Finset E} {x : E} (ℓ : E →ₗ[ℝ] ℝ)
    (hx : x ∈ P) (hℓ : ∀ y ∈ P, y ≠ x → ℓ y < ℓ x) :
    x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ :=
  TauCeti.mem_extremePoints_convexHull_of_strict_max (Finset.mem_coe.mpr hx) ℓ
    fun y hy hne ↦ hℓ y (Finset.mem_coe.mp hy) hne

/-- Taking extreme points of the convex hull of a finite set commutes with mapping by any affine
equivalence `T : E ≃ᵃ[ℝ] F`. -/
theorem extremePoints_convexHull_map_affineEquiv (T : E ≃ᵃ[ℝ] F) (P : Finset E) :
    (convexHull ℝ ((P.map T.toEquiv.toEmbedding : Finset F) : Set F)).extremePoints ℝ =
      T '' (convexHull ℝ (P : Set E)).extremePoints ℝ := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  have himg : ((T.toEquiv : E → F) '' (P : Set E)) = (T.toAffineMap '' (P : Set E)) := rfl
  rw [himg, ← T.toAffineMap.image_convexHull (P : Set E)]
  exact extremePoints_image_affineEquiv T (convexHull ℝ (P : Set E))

/-- Every point of an affinely independent finite set `P` is an extreme point of
`convexHull ℝ (P : Set E)`. -/
theorem extremePoints_convexHull_affineIndependent {P : Finset E}
    (hP : AffineIndependent ℝ ((↑) : P → E)) :
    (convexHull ℝ (P : Set E)).extremePoints ℝ = (P : Set E) := by
  classical
  refine Set.Subset.antisymm extremePoints_convexHull_subset fun x hx ↦ ?_
  rw [mem_extremePoints_convexHull_finset_iff]
  refine ⟨hx, fun hmem ↦ ?_⟩
  have hspan : x ∈ affineSpan ℝ ((P.erase x : Finset E) : Set E) :=
    convexHull_subset_affineSpan _ hmem
  have himg : ((↑) : P → E) '' (Set.univ \ {⟨x, hx⟩}) =
      ((P.erase x : Finset E) : Set E) := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      Subtype.exists, ne_eq, Subtype.mk.injEq, Finset.mem_coe, Finset.mem_erase]
    exact ⟨fun ⟨z, hzP, hzx, hzy⟩ ↦ ⟨hzy ▸ hzx, hzy ▸ hzP⟩,
      fun ⟨hyx, hyP⟩ ↦ ⟨y, hyP, hyx, rfl⟩⟩
  rw [← himg] at hspan
  exact hP.notMem_affineSpan_sdiff ⟨x, hx⟩ Set.univ hspan

end ExtremePoints

section PeelingSequences

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

omit [AddCommGroup E] [Module ℝ E] in
private lemma erase_eq_classical [d : DecidableEq E] (P : Finset E) (x : E) :
    P.erase x = @Finset.erase E (Classical.decEq E) P x := by
  ext y
  simp [@Finset.mem_erase E d, @Finset.mem_erase E (Classical.decEq E)]

/-- A list `L : List E` is a convex-hull peeling sequence of a finite set `P : Finset E` if `L` is
built by repeatedly choosing an extreme point of the convex hull of the remaining set and removing
it until the set is empty. -/
inductive IsPeelingSeq : Finset E → List E → Prop
  | nil : IsPeelingSeq ∅ []
  | cons {P : Finset E} {x : E} {xs : List E} :
      x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ →
      IsPeelingSeq (@Finset.erase E (Classical.decEq E) P x) xs →
      IsPeelingSeq P (x :: xs)

/-- A list `L` is a peeling sequence of `∅` if and only if `L = []`. -/
@[simp, grind =]
theorem isPeelingSeq_empty_iff {L : List E} :
    IsPeelingSeq (∅ : Finset E) L ↔ L = [] := by
  constructor
  · intro h
    cases h with
    | nil => rfl
    | cons hx _ => exact absurd (extremePoints_convexHull_subset hx) (by simp)
  · rintro rfl
    exact .nil

/-- The empty list `[]` is a peeling sequence of `P` if and only if `P = ∅`. -/
@[simp, grind =]
theorem isPeelingSeq_nil_iff {P : Finset E} :
    IsPeelingSeq P [] ↔ P = ∅ := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

/-- Cons characterization of `PaperLib.Convex.IsPeelingSeq`: `x :: xs` is a peeling sequence of `P`
iff `x` is an extreme point of `convexHull ℝ (P : Set E)` and `xs` is a peeling sequence of
`P.erase x`. -/
@[simp, grind =]
theorem isPeelingSeq_cons_iff [DecidableEq E] {P : Finset E} {x : E} {xs : List E} :
    IsPeelingSeq P (x :: xs) ↔
      x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ ∧ IsPeelingSeq (P.erase x) xs := by
  constructor
  · intro h
    cases h with
    | cons hx hxs =>
      refine ⟨hx, ?_⟩
      rwa [erase_eq_classical]
  · rintro ⟨hx, hxs⟩
    refine IsPeelingSeq.cons hx ?_
    rwa [← erase_eq_classical]

/-- Membership in a peeling sequence `L` of `P` coincides with membership in `P`. -/
theorem IsPeelingSeq.mem_iff {P : Finset E} {L : List E} (h : IsPeelingSeq P L) {y : E} :
    y ∈ L ↔ y ∈ P := by
  classical
  induction h with
  | nil => simp
  | cons hx hxs ih =>
    rename_i P x xs
    have hxP : x ∈ P := extremePoints_convexHull_subset hx
    rw [List.mem_cons, ih, ← erase_eq_classical, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨-, hyP⟩) <;> assumption
    · intro hyP
      rcases eq_or_ne y x with rfl | hyx
      · exact Or.inl rfl
      · exact Or.inr ⟨hyx, hyP⟩

/-- Every peeling sequence `L` of `P` is duplicate-free. -/
theorem IsPeelingSeq.nodup {P : Finset E} {L : List E} (h : IsPeelingSeq P L) : L.Nodup := by
  classical
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hxs ih =>
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih⟩
    have hmem' := hxs.mem_iff.mp hmem
    rw [← erase_eq_classical] at hmem'
    exact Finset.notMem_erase _ _ hmem'

/-- The elements of any peeling sequence of `P` form `P` itself. -/
theorem IsPeelingSeq.toFinset_eq [DecidableEq E] {P : Finset E} {L : List E}
    (h : IsPeelingSeq P L) : L.toFinset = P :=
  Finset.ext fun y ↦ by rw [List.mem_toFinset, h.mem_iff]

/-- Every peeling sequence of `P` has length `P.card`. -/
theorem IsPeelingSeq.length_eq {P : Finset E} {L : List E} (h : IsPeelingSeq P L) :
    L.length = P.card := by
  classical
  induction h with
  | nil => rfl
  | @cons P x xs hx hxs ih =>
    have hxP : x ∈ P := extremePoints_convexHull_subset hx
    rw [List.length_cons, ih, ← erase_eq_classical, Finset.card_erase_of_mem hxP]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hxP⟩)

/-- Every peeling sequence of `P` is a permutation of `P.toList`. -/
theorem IsPeelingSeq.mem_permutations {P : Finset E} {L : List E} (h : IsPeelingSeq P L) :
    L ∈ P.toList.permutations := by
  rw [List.mem_permutations, List.perm_ext_iff_of_nodup h.nodup P.nodup_toList]
  intro y
  rw [h.mem_iff, Finset.mem_toList]

/-- Peeling sequences are invariant under mapping by any affine equivalence `T : E ≃ᵃ[ℝ] F`. -/
theorem isPeelingSeq_map_affineEquiv_iff (T : E ≃ᵃ[ℝ] F) (P : Finset E) (L : List E) :
    IsPeelingSeq (P.map T.toEquiv.toEmbedding) (L.map T) ↔ IsPeelingSeq P L := by
  classical
  induction L generalizing P with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, isPeelingSeq_cons_iff, isPeelingSeq_cons_iff]
    have hpt : T x ∈
        (convexHull ℝ ((P.map T.toEquiv.toEmbedding : Finset F) : Set F)).extremePoints ℝ ↔
        x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ := by
      rw [extremePoints_convexHull_map_affineEquiv, T.injective.mem_set_image]
    have herase : (P.map T.toEquiv.toEmbedding).erase (T x) =
        (P.erase x).map T.toEquiv.toEmbedding := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨hyTx, z, hzP, rfl⟩
        exact ⟨z, ⟨fun hzx ↦ hyTx (congrArg T hzx), hzP⟩, rfl⟩
      · rintro ⟨z, ⟨hzx, hzP⟩, rfl⟩
        exact ⟨fun h ↦ hzx (T.injective h), z, hzP, rfl⟩
    rw [hpt, herase, ih (P.erase x)]

/-- Filtering a peeling sequence of `P` to any subset `Q ⊆ P` produces a peeling sequence of `Q`. -/
theorem IsPeelingSeq.filter_mem [DecidableEq E] {P Q : Finset E} {L : List E}
    (h : IsPeelingSeq P L) (hQP : Q ⊆ P) : IsPeelingSeq Q (L.filter (· ∈ Q)) := by
  induction h generalizing Q with
  | nil =>
    have hQ : Q = ∅ := Finset.subset_empty.mp hQP
    simp [hQ]
  | cons hx hxs ih =>
    rename_i P x xs
    by_cases hxQ : x ∈ Q
    · rw [List.filter_cons_of_pos (by simp [hxQ]), isPeelingSeq_cons_iff]
      refine ⟨?_, ?_⟩
      · exact inter_extremePoints_subset_extremePoints_of_subset
          (convexHull_mono (Finset.coe_subset.mpr hQP)) ⟨subset_convexHull ℝ _ hxQ, hx⟩
      · have hfilt : xs.filter (· ∈ Q) = xs.filter (· ∈ Q.erase x) := by
          refine List.filter_congr fun y hy ↦ ?_
          have hy_erase := hxs.mem_iff.mp hy
          rw [← erase_eq_classical] at hy_erase
          have hyx : y ≠ x := (Finset.mem_erase.mp hy_erase).1
          simp [Finset.mem_erase, hyx]
        rw [hfilt]
        refine ih (fun y hy ↦ ?_)
        rw [← erase_eq_classical]
        exact Finset.erase_subset_erase x hQP hy
    · rw [List.filter_cons_of_neg (by simp [hxQ])]
      refine ih (fun y hy ↦ ?_)
      rw [← erase_eq_classical]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hxQ (h ▸ hy), hQP hy⟩

/-- The finite set of all convex-hull peeling sequences of `P : Finset E`. -/
noncomputable def peelingSeqs (P : Finset E) : Finset (List E) := by
  classical
  exact P.toList.permutations.toFinset.filter (IsPeelingSeq P)

/-- Definitional unfolding of `PaperLib.Convex.peelingSeqs`. -/
theorem peelingSeqs_def (P : Finset E) :
    peelingSeqs P = by
      classical exact
        P.toList.permutations.toFinset.filter (IsPeelingSeq P) := by
  rfl

/-- Membership characterization for `PaperLib.Convex.peelingSeqs`:
`L ∈ peelingSeqs P ↔ IsPeelingSeq P L`. -/
@[simp, grind =]
theorem mem_peelingSeqs_iff {P : Finset E} {L : List E} :
    L ∈ peelingSeqs P ↔ IsPeelingSeq P L := by
  classical
  rw [peelingSeqs_def]
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem_permutations, h⟩⟩

/-- `peelingSeqs ∅` equals `{[]}`. -/
@[simp]
theorem peelingSeqs_empty : peelingSeqs (∅ : Finset E) = {[]} := by
  ext L; simp

/-- `peelingSeqs {x}` equals `{[x]}`. -/
@[simp]
theorem peelingSeqs_singleton (x : E) : peelingSeqs ({x} : Finset E) = {[x]} := by
  classical
  ext L
  rw [mem_peelingSeqs_iff, Finset.mem_singleton]
  cases L with
  | nil => simp
  | cons y ys =>
    rw [isPeelingSeq_cons_iff]
    constructor
    · rintro ⟨hy, hys⟩
      have hyx : y = x := by
        simpa using extremePoints_convexHull_subset hy
      subst hyx
      have herase : ({y} : Finset E).erase y = ∅ := Finset.erase_singleton y
      rw [herase, isPeelingSeq_empty_iff] at hys
      rw [hys]
    · rintro h; cases h; exact ⟨by simp, by simp⟩

/-- The **peeling number** $\pi(P)$ of a finite set `P : Finset E`, defined as the number of
convex-hull peeling sequences of `P`. -/
noncomputable def peelingNumber (P : Finset E) : ℕ :=
  (peelingSeqs P).card

/-- Definitional unfolding of `PaperLib.Convex.peelingNumber`. -/
theorem peelingNumber_def (P : Finset E) :
    peelingNumber P = (peelingSeqs P).card := by
  rfl

/-- `peelingNumber P` equals the set cardinality `Set.ncard {L | IsPeelingSeq P L}`. -/
theorem peelingNumber_eq_ncard (P : Finset E) :
    peelingNumber P = ({L : List E | IsPeelingSeq P L}).ncard := by
  have hset :
      ({L : List E | IsPeelingSeq P L} : Set (List E)) = (peelingSeqs P : Set (List E)) := by
    ext L; simp
  rw [hset, Set.ncard_coe_finset, peelingNumber_def]

/-- The empty point set has peeling number `1`. -/
@[simp]
theorem peelingNumber_empty : peelingNumber (∅ : Finset E) = 1 := by
  simp [peelingNumber_def]

/-- Every singleton point set has peeling number `1`. -/
@[simp]
theorem peelingNumber_singleton (x : E) : peelingNumber ({x} : Finset E) = 1 := by
  simp [peelingNumber_def]

/-- Every two-point set `{x, y}` with `x ≠ y` has peeling number `2`. -/
theorem peelingNumber_pair [DecidableEq E] {x y : E} (hxy : x ≠ y) :
    peelingNumber ({x, y} : Finset E) = 2 := by
  have hseqs : peelingSeqs ({x, y} : Finset E) = {[x, y], [y, x]} := by
    ext L
    rw [mem_peelingSeqs_iff]
    cases L with
    | nil => simp
    | cons a as =>
      rw [isPeelingSeq_cons_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq]
      constructor
      · rintro ⟨ha, has⟩
        have ha_mem : a ∈ ({x, y} : Finset E) := extremePoints_convexHull_subset ha
        rcases Finset.mem_insert.mp ha_mem with rfl | hay
        · have herase : ({a, y} : Finset E).erase a = {y} := by
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hza, h⟩ ↦ h.resolve_left hza, fun h ↦ ⟨h ▸ hxy.symm, Or.inr h⟩⟩
          rw [herase] at has
          have hmem : as ∈ peelingSeqs {y} := mem_peelingSeqs_iff.mpr has
          rw [peelingSeqs_singleton, Finset.mem_singleton] at hmem
          exact Or.inl ⟨rfl, hmem⟩
        · obtain rfl : a = y := Finset.mem_singleton.mp hay
          have herase : ({x, a} : Finset E).erase a = {x} := by
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hza, h⟩ ↦ h.resolve_right hza, fun h ↦ ⟨h ▸ hxy, Or.inl h⟩⟩
          rw [herase] at has
          have hmem : as ∈ peelingSeqs {x} := mem_peelingSeqs_iff.mpr has
          rw [peelingSeqs_singleton, Finset.mem_singleton] at hmem
          exact Or.inr ⟨rfl, hmem⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have herase : ({a, y} : Finset E).erase a = {y} := by
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hza, h⟩ ↦ h.resolve_left hza, fun h ↦ ⟨h ▸ hxy.symm, Or.inr h⟩⟩
          refine ⟨?_, ?_⟩
          · rw [mem_extremePoints_convexHull_finset_iff]
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            rw [herase, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
            exact hxy
          · rw [herase, ← mem_peelingSeqs_iff, peelingSeqs_singleton, Finset.mem_singleton]
        · have herase : ({x, a} : Finset E).erase a = {x} := by
            ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hza, h⟩ ↦ h.resolve_right hza, fun h ↦ ⟨h ▸ hxy, Or.inl h⟩⟩
          refine ⟨?_, ?_⟩
          · rw [mem_extremePoints_convexHull_finset_iff]
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
            rw [herase, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff]
            exact hxy.symm
          · rw [herase, ← mem_peelingSeqs_iff, peelingSeqs_singleton, Finset.mem_singleton]
  rw [peelingNumber_def, hseqs, Finset.card_pair]
  intro h; exact hxy (List.cons.inj h).1

/-- The peeling number is invariant under any affine equivalence `T : E ≃ᵃ[ℝ] F`. -/
theorem peelingNumber_map_affineEquiv (T : E ≃ᵃ[ℝ] F) (P : Finset E) :
    peelingNumber (P.map T.toEquiv.toEmbedding) = peelingNumber P := by
  have hinj : Function.Injective (List.map T) := List.map_injective_iff.mpr T.injective
  have himg : peelingSeqs (P.map T.toEquiv.toEmbedding) =
      (peelingSeqs P).map ⟨List.map T, hinj⟩ := by
    ext L'
    simp only [mem_peelingSeqs_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hL'
      let L : List E := L'.map T.symm
      have hmap : L.map T = L' := by simp [L, List.map_map, Function.comp_def]
      refine ⟨L, (isPeelingSeq_map_affineEquiv_iff T P L).mp (hmap ▸ hL'), hmap⟩
    · rintro ⟨L, hL, rfl⟩
      exact (isPeelingSeq_map_affineEquiv_iff T P L).mpr hL
  rw [peelingNumber_def, peelingNumber_def, himg, Finset.card_map]

/-- Every finite point set `P` satisfies `peelingNumber P ≤ P.card !`. -/
theorem peelingNumber_le_factorial (P : Finset E) :
    peelingNumber P ≤ P.card ! := by
  classical
  calc peelingNumber P
      = (peelingSeqs P).card := peelingNumber_def P
    _ ≤ P.toList.permutations.toFinset.card := by
        refine Finset.card_le_card fun L hL ↦ ?_
        rw [mem_peelingSeqs_iff] at hL
        exact List.mem_toFinset.mpr hL.mem_permutations
    _ ≤ P.toList.permutations.length := List.toFinset_card_le _
    _ = P.toList.length ! := List.length_permutations P.toList
    _ = P.card ! := by rw [Finset.length_toList]

/-- First-step peeling recurrence: for any nonempty `P : Finset E`, `peelingNumber P` equals the sum
of `peelingNumber (P.erase x)` over all extreme points `x ∈ P` of `convexHull ℝ (P : Set E)`. -/
theorem peelingNumber_eq_sum_erase [DecidableEq E] {P : Finset E} (hP : P.Nonempty) :
    peelingNumber P = ∑ x ∈ by
      classical exact P.filter (fun x ↦ x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ),
        peelingNumber (P.erase x) := by
  classical
  let extP : Finset E := P.filter (fun x ↦ x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ)
  have hbij : (peelingSeqs P).card = (extP.sigma fun x ↦ peelingSeqs (P.erase x)).card := by
    refine (Finset.card_bij (fun (p : Σ x : E, List E) _ ↦ p.1 :: p.2) ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hx, hxs⟩
      rw [Finset.mem_filter] at hx
      rw [mem_peelingSeqs_iff] at hxs ⊢
      exact isPeelingSeq_cons_iff.mpr ⟨hx.2, hxs⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨x₁, xs₁⟩; rcases p₂ with ⟨x₂, xs₂⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
    · intro L hL
      rw [mem_peelingSeqs_iff] at hL
      cases L with
      | nil => rw [isPeelingSeq_nil_iff] at hL; exact absurd hL hP.ne_empty
      | cons x xs =>
        rw [isPeelingSeq_cons_iff] at hL
        refine ⟨⟨x, xs⟩, Finset.mem_sigma.mpr ⟨?_, mem_peelingSeqs_iff.mpr hL.2⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨extremePoints_convexHull_subset hL.1, hL.1⟩
  rw [peelingNumber_def, hbij, Finset.card_sigma]
  refine Finset.sum_congr ?_ fun x _ ↦ rfl
  ext x; simp [extP]

/-- Every affinely independent finite set `P` has peeling number `P.card !`. -/
theorem peelingNumber_eq_factorial_of_affineIndependent {P : Finset E}
    (hP : AffineIndependent ℝ ((↑) : P → E)) :
    peelingNumber P = P.card ! := by
  classical
  have hmem_all : ∀ L ∈ P.toList.permutations, IsPeelingSeq P L := by
    intro L hL
    rw [List.mem_permutations] at hL
    induction L generalizing P with
    | nil =>
      have hlen := hL.length_eq
      simp only [List.length_nil, Finset.length_toList] at hlen
      rw [Finset.card_eq_zero.mp hlen.symm]
      exact .nil
    | cons x xs ih =>
      rw [isPeelingSeq_cons_iff]
      have hxP : x ∈ P := Finset.mem_toList.mp (hL.subset List.mem_cons_self)
      have hx_ext : x ∈ (convexHull ℝ (P : Set E)).extremePoints ℝ := by
        rwa [extremePoints_convexHull_affineIndependent hP]
      refine ⟨hx_ext, ih ?_ ?_⟩
      · let emb : (P.erase x : Finset E) ↪ P :=
          ⟨fun y ↦ ⟨y.val, Finset.erase_subset x P y.property⟩,
            fun y₁ y₂ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        exact hP.comp_embedding emb
      · have hperm : List.Perm (x :: (P.erase x).toList) P.toList := by
          rw [List.perm_ext_iff_of_nodup]
          · intro y
            simp only [List.mem_cons, Finset.mem_toList, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨-, hyP⟩) <;> assumption
            · intro hyP
              rcases eq_or_ne y x with rfl | hyx
              · exact Or.inl rfl
              · exact Or.inr ⟨hyx, hyP⟩
          · exact List.nodup_cons.mpr ⟨by simp, (P.erase x).nodup_toList⟩
          · exact P.nodup_toList
        exact (hL.trans hperm.symm).cons_inv
  have hseqs : peelingSeqs P = P.toList.permutations.toFinset := by
    ext L; rw [mem_peelingSeqs_iff, List.mem_toFinset]
    exact ⟨IsPeelingSeq.mem_permutations, hmem_all L⟩
  rw [peelingNumber_def, hseqs,
    List.toFinset_card_of_nodup (List.nodup_permutations _ P.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- Any three affinely independent points `{a, b, c}` have peeling number `6`. -/
theorem peelingNumber_three_of_affineIndependent [DecidableEq E] {a b c : E}
    (h : AffineIndependent ℝ ![a, b, c]) :
    peelingNumber ({a, b, c} : Finset E) = 6 := by
  let P : Finset E := {a, b, c}
  have hab : a ≠ b := h.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hac : a ≠ c := h.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc : b ≠ c := h.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hcard : P.card = 3 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  let f : P → Fin 3 := fun x ↦ if x.val = a then 0 else if x.val = b then 1 else 2
  have hf_val : ∀ x : P, ![a, b, c] (f x) = x.val := by
    intro x
    rcases Finset.mem_insert.mp x.property with hxa | hbc_mem
    · simp [f, hxa]
    · rcases Finset.mem_insert.mp hbc_mem with hxb | hxc
      · have hxa : x.val ≠ a := hxb ▸ hab.symm
        simp only [f, ite_eq_right hxa, ite_eq_left hxb]
        exact hxb.symm
      · have hxc' : x.val = c := Finset.mem_singleton.mp hxc
        have hxa : x.val ≠ a := hxc' ▸ hac.symm
        have hxb : x.val ≠ b := hxc' ▸ hbc.symm
        simp only [f, ite_eq_right hxa, ite_eq_right hxb]
        exact hxc'.symm
  let emb : P ↪ Fin 3 := ⟨f, fun x y hxy ↦ Subtype.ext (by rw [← hf_val x, ← hf_val y, hxy])⟩
  have hcomp : ![a, b, c] ∘ emb = ((↑) : P → E) := funext hf_val
  have hP : AffineIndependent ℝ ((↑) : P → E) := hcomp ▸ h.comp_embedding emb
  have hfact := peelingNumber_eq_factorial_of_affineIndependent hP
  change peelingNumber P = 6
  rw [hfact, hcard]; decide

end PeelingSequences

section PeelingPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In any finite-dimensional real normed space, every finite set `P` admits at least one peeling
sequence (`0 < peelingNumber P`). -/
theorem peelingNumber_pos (P : Finset E) :
    0 < peelingNumber P := by
  classical
  suffices h : ∀ n : ℕ, ∀ Q : Finset E, Q.card = n → 0 < peelingNumber Q from h P.card P rfl
  intro n
  induction n with
  | zero => intro Q hQ; rw [Finset.card_eq_zero.mp hQ, peelingNumber_empty]; exact Nat.one_pos
  | succ n ih =>
    intro Q hQ
    have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let K : Set E := convexHull ℝ (Q : Set E)
    have hK_comp : IsCompact K := Q.finite_toSet.isCompact_convexHull ℝ
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (Q : Set E)
    have hK_ne : K.Nonempty := Set.Nonempty.convexHull hQne
    have hK_ext_ne : (K.extremePoints ℝ).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have heq := hK_comp.convexHull_extremePoints hK_conv
      rw [hemp, convexHull_empty] at heq
      exact hK_ne.ne_empty heq.symm
    obtain ⟨x, hx⟩ := hK_ext_ne
    have hxQ : x ∈ Q := extremePoints_convexHull_subset hx
    have hpos_erase : 0 < peelingNumber (Q.erase x) :=
      ih (Q.erase x) (by rw [Finset.card_erase_of_mem hxQ, hQ]; omega)
    obtain ⟨xs, hxs⟩ := Finset.card_pos.mp hpos_erase
    rw [peelingNumber_def, Finset.card_pos]
    refine ⟨x :: xs, mem_peelingSeqs_iff.mpr (isPeelingSeq_cons_iff.mpr ⟨hx, ?_⟩)⟩
    exact mem_peelingSeqs_iff.mp hxs

end PeelingPos

end Convex

namespace EuclideanSpace

section MinPeelingNumber

open _root_.PaperLib.Convex

/-- The minimum convex-hull peeling number $g_d(n)$ over all `n`-point configurations in general
position in `EuclideanSpace ℝ (Fin d)` (defaulting to `0` via `sInf ∅` when no such configuration
exists, namely for `d = 0` and `n ≥ 2`). -/
noncomputable def minPeelingNumber (d n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
    P.card = n ∧ IsInGeneralPositionSet P ∧ Convex.peelingNumber P = k}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.minPeelingNumber`. -/
lemma minPeelingNumber_def (d n : ℕ) :
    minPeelingNumber d n = sInf {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ IsInGeneralPositionSet P ∧ Convex.peelingNumber P = k} := by
  rfl

/-- Any general-position finite set `P` in `EuclideanSpace ℝ (Fin d)` witnesses an upper bound
`minPeelingNumber d P.card ≤ Convex.peelingNumber P`. -/
theorem minPeelingNumber_le_of_isInGeneralPositionSet {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : IsInGeneralPositionSet P) :
    minPeelingNumber d P.card ≤ Convex.peelingNumber P :=
  Nat.sInf_le ⟨P, rfl, hP, rfl⟩

/-- For `0 < d`, every `n : ℕ` admits an `n`-point general-position configuration in
`EuclideanSpace ℝ (Fin d)` achieving `minPeelingNumber d n`. -/
theorem exists_eq_minPeelingNumber {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ IsInGeneralPositionSet P ∧
        Convex.peelingNumber P = minPeelingNumber d n := by
  have hne : ({k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ IsInGeneralPositionSet P ∧ Convex.peelingNumber P = k}).Nonempty :=
    ⟨Convex.peelingNumber (momentCurveFinset d n), momentCurveFinset d n,
      card_momentCurveFinset hd n, isInGeneralPositionSet_momentCurveFinset d n, rfl⟩
  exact Nat.sInf_mem hne

/-- For `0 < d`, `0 < minPeelingNumber d n`. -/
theorem minPeelingNumber_pos {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 < minPeelingNumber d n := by
  obtain ⟨P, -, -, hP⟩ := exists_eq_minPeelingNumber hd n
  rw [← hP]
  exact Convex.peelingNumber_pos P

/-- For `0 < d`, `minPeelingNumber d n ≤ n !`. -/
theorem minPeelingNumber_le_factorial {d : ℕ} (hd : 0 < d) (n : ℕ) :
    minPeelingNumber d n ≤ n ! := by
  obtain ⟨P, hcard, -, hP⟩ := exists_eq_minPeelingNumber hd n
  rw [← hP, ← hcard]
  exact Convex.peelingNumber_le_factorial P

/-- For every `d : ℕ`, `minPeelingNumber d 0 = 1`. -/
@[simp]
theorem minPeelingNumber_zero_right (d : ℕ) :
    minPeelingNumber d 0 = 1 := by
  have hgp0 : IsInGeneralPositionSet (∅ : Finset (EuclideanSpace ℝ (Fin d))) :=
    isInGeneralPositionSet_iff.mpr fun s hs _ ↦ by
      have hsub : Subsingleton s :=
          ⟨fun a b ↦ False.elim (Finset.notMem_empty a.val (hs a.property))⟩
      exact affineIndependent_of_subsingleton ℝ _
  apply le_antisymm
  · exact Nat.sInf_le ⟨∅, Finset.card_empty, hgp0, Convex.peelingNumber_empty⟩
  · refine le_csInf ⟨1, ∅, Finset.card_empty, hgp0, Convex.peelingNumber_empty⟩ ?_
    rintro k ⟨P, hcard, -, rfl⟩
    rw [Finset.card_eq_zero.mp hcard, Convex.peelingNumber_empty]

/-- For every `d : ℕ`, `minPeelingNumber d 1 = 1`. -/
@[simp]
theorem minPeelingNumber_one_right (d : ℕ) :
    minPeelingNumber d 1 = 1 := by
  classical
  have hgp1 : IsInGeneralPositionSet ({(0 : EuclideanSpace ℝ (Fin d))} : Finset _) :=
    isInGeneralPositionSet_iff.mpr fun s hs _ ↦ by
      have hle : s.card ≤ 1 := (Finset.card_le_card hs).trans_eq (Finset.card_singleton 0)
      have hsub : Subsingleton s :=
        Fintype.card_le_one_iff_subsingleton.mp (by simpa using hle)
      exact affineIndependent_of_subsingleton ℝ _
  apply le_antisymm
  · exact Nat.sInf_le ⟨{(0 : EuclideanSpace ℝ (Fin d))}, Finset.card_singleton 0, hgp1,
      Convex.peelingNumber_singleton 0⟩
  · refine le_csInf ⟨1, {(0 : EuclideanSpace ℝ (Fin d))}, Finset.card_singleton 0, hgp1,
      Convex.peelingNumber_singleton 0⟩ ?_
    rintro k ⟨P, hcard, -, rfl⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Convex.peelingNumber_singleton]

/-- Whenever `n ≤ d + 1`, every general-position `n`-point set in `EuclideanSpace ℝ (Fin d)` is
affinely independent, so `minPeelingNumber d n = n !`. -/
theorem minPeelingNumber_eq_factorial_of_le {d n : ℕ} (hn : n ≤ d + 1) :
    minPeelingNumber d n = n ! := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl <;> simp
  · refine le_antisymm (minPeelingNumber_le_factorial hd n) ?_
    obtain ⟨P, hcard, hPgp, hPeq⟩ := exists_eq_minPeelingNumber hd n
    have hPaff : AffineIndependent ℝ ((↑) : P → EuclideanSpace ℝ (Fin d)) :=
      isInGeneralPositionSet_iff.mp hPgp P Set.Subset.rfl (hcard ▸ hn)
    rw [← hPeq, peelingNumber_eq_factorial_of_affineIndependent hPaff, hcard]

/-- Sharpness of `0 < d`: in degenerate dimension `d = 0`, no set has cardinality `n ≥ 2`, so
`minPeelingNumber 0 n = 0`. -/
theorem minPeelingNumber_zero_dim_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    minPeelingNumber 0 n = 0 := by
  have hemp : {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 0)),
      P.card = n ∧ IsInGeneralPositionSet P ∧ Convex.peelingNumber P = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P hcard _ _
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      (EuclideanSpace.equiv (Fin 0) ℝ).toEquiv.subsingleton
    have hle : P.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ hsub.elim a b
    omega
  rw [minPeelingNumber_def, hemp, Nat.sInf_empty]

end MinPeelingNumber

end EuclideanSpace

namespace Convex

section DumitrescuTothPartition

private lemma count_fin_eq_filter_length {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter fun k : Fin L.length ↦ p L[k.val]).card = (L.filter p).length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, Finset.card_filter] at ih ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih, List.filter_cons]
    by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]

private lemma card_fiber_partition_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) :
    ((Finset.univ : Finset (Fin (∑ i ∈ s, f i) → ι)).filter fun g ↦
      (∀ k, g k ∈ s) ∧ ∀ i ∈ s, (Finset.univ.filter fun k ↦ g k = i).card = f i).card =
      Nat.multinomial s f := by
  induction s using Finset.cons_induction generalizing f with
  | empty =>
    have hfilt : ((Finset.univ : Finset (Fin (∑ i ∈ (∅ : Finset ι), f i) → ι)).filter fun g ↦
        (∀ k, g k ∈ (∅ : Finset ι)) ∧
          ∀ i ∈ (∅ : Finset ι), (Finset.univ.filter fun k ↦ g k = i).card = f i) =
        Finset.univ := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨fun k ↦ ?_, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
      exfalso
      have hk := k.isLt
      simp at hk
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Finset.sum_empty, pow_zero,
      Nat.multinomial_empty]
  | cons a s ha ih =>
    let M : ℕ := ∑ i ∈ s, f i
    let N : ℕ := f a + M
    have hsum_eq : ∑ i ∈ s.cons a ha, f i = N := Finset.sum_cons ha
    let S := (Finset.univ : Finset (Fin N → ι)).filter fun g ↦
      (∀ k, g k ∈ s.cons a ha) ∧ ∀ i ∈ s.cons a ha, (Finset.univ.filter fun k ↦ g k = i).card = f i
    let T := (Finset.univ : Finset (Fin M → ι)).filter fun g ↦
      (∀ k, g k ∈ s) ∧ ∀ i ∈ s, (Finset.univ.filter fun k ↦ g k = i).card = f i
    have hbij : S.card = ((Finset.univ : Finset (Fin N)).powersetCard (f a) ×ˢ T).card := by
      refine Finset.card_bij (fun (g : Fin N → ι) hg ↦
        let A := Finset.univ.filter fun k : Fin N ↦ g k = a
        have hAc : Aᶜ.card = M := by
          have hg' := (Finset.mem_filter.mp hg).2
          have hA : A.card = f a := hg'.2 a (Finset.mem_cons_self a s)
          rw [Finset.card_compl, Fintype.card_fin, hA]; dsimp [N]; omega
        (A, fun j : Fin M ↦ g (Aᶜ.orderEmbOfFin hAc j))) ?_ ?_ ?_
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hgmem, hgf⟩
        let A := Finset.univ.filter fun k : Fin N ↦ g k = a
        have hA : A.card = f a := hgf a (Finset.mem_cons_self a s)
        have hAc : Aᶜ.card = M := by
          rw [Finset.card_compl, Fintype.card_fin, hA]; dsimp [N]; omega
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_, fun i hi ↦ ?_⟩
        · have hj_mem : Aᶜ.orderEmbOfFin hAc j ∈ Aᶜ := Finset.orderEmbOfFin_mem Aᶜ hAc j
          have hne : g (Aᶜ.orderEmbOfFin hAc j) ≠ a := fun heq ↦
            (Finset.mem_compl.mp hj_mem) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact (Finset.mem_cons.mp (hgmem _)).resolve_left hne
        · have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
          have hcard_i : (Finset.univ.filter fun j : Fin M ↦ g (Aᶜ.orderEmbOfFin hAc j) = i).card =
              (Finset.univ.filter fun k : Fin N ↦ g k = i).card := by
            refine Finset.card_bij (fun j _ ↦ Aᶜ.orderEmbOfFin hAc j) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hj.2⟩
            · intro j₁ _ j₂ _ h; exact (Aᶜ.orderEmbOfFin hAc).injective h
            · intro k hk
              rw [Finset.mem_filter] at hk
              have hkAc : k ∈ Aᶜ := by
                rw [Finset.mem_compl, Finset.mem_filter]
                intro ⟨_, hka⟩; exact hia (hk.2.symm.trans hka)
              let iso := Aᶜ.orderIsoOfFin hAc
              refine ⟨iso.symm ⟨k, hkAc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change g (iso (iso.symm ⟨k, hkAc⟩)).val = i; simpa using hk.2
              · change (iso (iso.symm ⟨k, hkAc⟩)).val = k; simp
          rw [hcard_i, hgf i (Finset.mem_cons_of_mem hi)]
      · intro g₁ hg₁ g₂ hg₂ h
        have h1 : (Finset.univ.filter fun k : Fin N ↦ g₁ k = a) =
            Finset.univ.filter fun k : Fin N ↦ g₂ k = a := (Prod.mk.inj h).1
        have h2 := (Prod.mk.inj h).2
        funext k
        by_cases hk₁ : g₁ k = a
        · have hkmem : k ∈ Finset.univ.filter fun k : Fin N ↦ g₂ k = a := by
            rw [← h1, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk₁⟩
          exact hk₁.trans (Finset.mem_filter.mp hkmem).2.symm
        · have hkmem₁ : k ∈ (Finset.univ.filter fun k : Fin N ↦ g₁ k = a)ᶜ := by simp [hk₁]
          have hg₁c : (Finset.univ.filter fun k : Fin N ↦ g₁ k = a).card = f a :=
            (Finset.mem_filter.mp hg₁).2.2 a (Finset.mem_cons_self a s)
          have hg₂c : (Finset.univ.filter fun k : Fin N ↦ g₂ k = a).card = f a :=
            (Finset.mem_filter.mp hg₂).2.2 a (Finset.mem_cons_self a s)
          have hAc₁ : (Finset.univ.filter fun k : Fin N ↦ g₁ k = a)ᶜ.card = M := by
            rw [Finset.card_compl, Fintype.card_fin, hg₁c]; dsimp [N]; omega
          have hAc₂ : (Finset.univ.filter fun k : Fin N ↦ g₂ k = a)ᶜ.card = M := by
            rw [Finset.card_compl, Fintype.card_fin, hg₂c]; dsimp [N]; omega
          let iso₁ := (Finset.univ.filter fun k : Fin N ↦ g₁ k = a)ᶜ.orderIsoOfFin hAc₁
          let j : Fin M := iso₁.symm ⟨k, hkmem₁⟩
          have hj₁ : (Finset.univ.filter fun k : Fin N ↦ g₁ k = a)ᶜ.orderEmbOfFin hAc₁ j = k := by
            change (iso₁ (iso₁.symm ⟨k, hkmem₁⟩)).val = k; simp
          have hj₂ : (Finset.univ.filter fun k : Fin N ↦ g₂ k = a)ᶜ.orderEmbOfFin hAc₂ j = k := by
            have hfun : (Finset.univ.filter fun k : Fin N ↦ g₂ k = a)ᶜ.orderEmbOfFin hAc₂ =
                (Finset.univ.filter fun k : Fin N ↦ g₁ k = a)ᶜ.orderEmbOfFin hAc₁ := by
              refine (Finset.orderEmbOfFin_unique' hAc₂ ?_).symm
              intro i; rw [← h1]; exact Finset.orderEmbOfFin_mem _ _ i
            rw [congrArg (fun e ↦ e j) hfun, hj₁]
          have h2j := congrFun h2 j
          rw [hj₁, hj₂] at h2j; exact h2j
      · rintro ⟨A, g'⟩ hAg'
        rcases Finset.mem_product.mp hAg' with ⟨hA, hg'⟩
        rw [Finset.mem_powersetCard] at hA; rw [Finset.mem_filter] at hg'
        have hAc : Aᶜ.card = M := by
          rw [Finset.card_compl, Fintype.card_fin, hA.2]; dsimp [N]; omega
        let iso := Aᶜ.orderIsoOfFin hAc
        let g : Fin N → ι := fun k ↦
          if hk : k ∈ A then a else g' (iso.symm ⟨k, Finset.mem_compl.mpr hk⟩)
        have hfiltA : Finset.univ.filter (fun k : Fin N ↦ g k = a) = A := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          split_ifs with hk
          · exact ⟨fun _ ↦ hk, fun _ ↦ rfl⟩
          · refine ⟨fun heq ↦ False.elim (ha (heq ▸ hg'.2.1 _)), fun hk' ↦ absurd hk' hk⟩
        have hgS : g ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_, fun i hi ↦ ?_⟩
          · dsimp only [g]; split_ifs
            · exact Finset.mem_cons_self a s
            · exact Finset.mem_cons_of_mem (hg'.2.1 _)
          · rcases Finset.mem_cons.mp hi with rfl | his
            · rw [hfiltA, hA.2]
            · have hia : i ≠ a := ne_of_mem_of_not_mem his ha
              have hcard_i : (Finset.univ.filter fun k : Fin N ↦ g k = i).card =
                  (Finset.univ.filter fun j : Fin M ↦ g' j = i).card := by
                refine (Finset.card_bij (fun j _ ↦ (iso j).val) ?_ ?_ ?_).symm
                · intro j hj; rw [Finset.mem_filter] at hj ⊢
                  have hnotin : (iso j).val ∉ A := Finset.mem_compl.mp (iso j).property
                  exact ⟨Finset.mem_univ _, by simpa [g, hnotin] using hj.2⟩
                · intro j₁ _ j₂ _ h; exact iso.toEquiv.injective (Subtype.ext h)
                · intro k hk
                  rw [Finset.mem_filter] at hk
                  have hkA : k ∉ A := by
                    intro hkA; have hga : g k = a := by simp [g, hkA]
                    exact hia (hk.2.symm.trans hga)
                  refine ⟨iso.symm ⟨k, Finset.mem_compl.mpr hkA⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · simpa [g, hkA] using hk.2
                  · simp
              rw [hcard_i, hg'.2.2 i his]
        refine ⟨g, hgS, Prod.ext hfiltA (funext fun j ↦ ?_)⟩
        have hAc_g : (Finset.univ.filter fun k : Fin N ↦ g k = a)ᶜ.card = M := by
          rw [hfiltA]; exact hAc
        change g ((Finset.univ.filter fun k : Fin N ↦ g k = a)ᶜ.orderEmbOfFin hAc_g j) = g' j
        have harg : ∀ (B : Finset (Fin N)) (hBc : Bᶜ.card = M), B = A →
            Bᶜ.orderEmbOfFin hBc j = Aᶜ.orderEmbOfFin hAc j := by
          rintro _ _ rfl; rfl
        rw [harg _ hAc_g hfiltA]
        have hjA : Aᶜ.orderEmbOfFin hAc j ∉ A :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ hAc j)
        simp only [g, hjA, ↓reduceDIte]
        exact congrArg g' (iso.symm_apply_apply j)
    have hcard_prod : ((Finset.univ : Finset (Fin N)).powersetCard (f a) ×ˢ T).card =
        N.choose (f a) * T.card := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hrecast : ((Finset.univ : Finset (Fin (∑ i ∈ s.cons a ha, f i) → ι)).filter fun g ↦
        (∀ k, g k ∈ s.cons a ha) ∧
          ∀ i ∈ s.cons a ha, (Finset.univ.filter fun k ↦ g k = i).card = f i).card = S.card := by
      refine Finset.card_bij (fun g _ ↦ g ∘ Fin.cast hsum_eq.symm) ?_ ?_ ?_
      · intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨hg1, hg2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hg1 _, fun i hi ↦ ?_⟩
        rw [← hg2 i hi]
        refine Finset.card_bij (fun k _ ↦ Fin.cast hsum_eq.symm k) ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hk.2⟩
        · intro k₁ _ k₂ _ h; exact Fin.cast_injective hsum_eq.symm h
        · intro k hk; rw [Finset.mem_filter] at hk
          exact ⟨Fin.cast hsum_eq k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk.2⟩,
            by simp⟩
      · intro g₁ _ g₂ _ h; funext k; simpa using congrFun h (Fin.cast hsum_eq k)
      · intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨hg1, hg2⟩
        refine ⟨g ∘ Fin.cast hsum_eq,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hg1 _, fun i hi ↦ ?_⟩, ?_⟩
        · rw [← hg2 i hi]
          refine Finset.card_bij (fun k _ ↦ Fin.cast hsum_eq k) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hk.2⟩
          · intro k₁ _ k₂ _ h; exact Fin.cast_injective hsum_eq h
          · intro k hk; rw [Finset.mem_filter] at hk
            exact ⟨Fin.cast hsum_eq.symm k,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk.2⟩, by simp⟩
        · funext k; simp
    rw [hrecast, hbij, hcard_prod, ih f, Nat.multinomial_cons ha f]

private lemma multinomial_univ_le_card_pow {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    Nat.multinomial Finset.univ f ≤ (Fintype.card ι) ^ (∑ i : ι, f i) := by
  classical
  have hmem : f ∈ Finset.piAntidiag (Finset.univ : Finset ι) (∑ i : ι, f i) :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun i _ ↦ Finset.mem_univ i⟩
  have hle := Finset.single_le_sum
    (f := fun k : ι → ℕ ↦ Nat.multinomial Finset.univ k * ∏ i : ι, (1 : ℕ) ^ k i)
    (fun _ _ ↦ Nat.zero_le _) hmem
  calc Nat.multinomial Finset.univ f
      = Nat.multinomial Finset.univ f * ∏ i : ι, (1 : ℕ) ^ f i := by simp
    _ ≤ ∑ k ∈ Finset.piAntidiag Finset.univ (∑ i : ι, f i),
          Nat.multinomial Finset.univ k * ∏ i : ι, (1 : ℕ) ^ k i := hle
    _ = (∑ _i : ι, (1 : ℕ)) ^ (∑ i : ι, f i) :=
        (Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ ↦ (1 : ℕ)) _).symm
    _ = (Fintype.card ι) ^ (∑ i : ι, f i) := by simp

/-- **Dumitrescu–Tóth Partition Bound (Multinomial Form)**: if a finite set `P` is partitioned
into pairwise disjoint subsets `B i` (`i : ι`), then
`peelingNumber P ≤ Nat.multinomial Finset.univ (fun i ↦ (B i).card) * ∏ i, peelingNumber (B i)`. -/
theorem peelingNumber_partition_le_multinomial {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] [Fintype ι] {P : Finset E} {B : ι → Finset E}
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : Finset.univ.biUnion B = P) :
    peelingNumber P ≤
      Nat.multinomial Finset.univ (fun i ↦ (B i).card) * ∏ i, peelingNumber (B i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have hP : P = ∅ := by rw [← hcov, Finset.univ_eq_empty, Finset.biUnion_empty]
    simp [hP]
  · let part : E → ι := fun x ↦ if h : ∃ i : ι, x ∈ B i then h.choose else i₀
    have hpart_of_mem : ∀ {x : E} {i : ι}, x ∈ B i → part x = i := by
      intro x i hxi
      have hex : ∃ j : ι, x ∈ B j := ⟨i, hxi⟩
      have hpart_eq : part x = hex.choose := dite_eq_left hex
      rw [hpart_eq]
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hex.choose_spec hxi
    have hmem_of_part : ∀ {x : E} {i : ι}, x ∈ P → part x = i → x ∈ B i := by
      intro x i hxP hpi
      have hx_uni : x ∈ Finset.univ.biUnion B := hcov ▸ hxP
      rcases Finset.mem_biUnion.mp hx_uni with ⟨j, -, hxj⟩
      rw [hpart_of_mem hxj] at hpi
      rwa [← hpi]
    have hPcard : P.card = ∑ i : ι, (B i).card := by
      rw [← hcov, Finset.card_biUnion]
      intro i _ j _ hij; exact hdisj hij
    let G := Finset.univ.filter fun g : Fin (∑ i : ι, (B i).card) → ι ↦
      (∀ k, g k ∈ (Finset.univ : Finset ι)) ∧
        ∀ i ∈ (Finset.univ : Finset ι), (Finset.univ.filter fun k ↦ g k = i).card = (B i).card
    let ProdSeqs := Finset.univ.pi fun i : ι ↦ peelingSeqs (B i)
    have hGcard : G.card = Nat.multinomial Finset.univ (fun i ↦ (B i).card) :=
      card_fiber_partition_eq_multinomial Finset.univ (fun i ↦ (B i).card)
    have hProdCard : ProdSeqs.card = ∏ i : ι, peelingNumber (B i) := by
      rw [Finset.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ (peelingNumber_def (B i)).symm
    have hle : (peelingSeqs P).card ≤ (G ×ˢ ProdSeqs).card := by
      refine Finset.card_le_card_of_injOn
        (fun L ↦
          (fun k : Fin (∑ i : ι, (B i).card) ↦
            if hk : k.val < L.length then part L[k.val] else i₀,
          fun i _ ↦ L.filter (· ∈ B i))) ?_ ?_
      · intro L hL
        rw [Finset.mem_coe, mem_peelingSeqs_iff] at hL
        have hlen : L.length = ∑ i : ι, (B i).card := hL.length_eq.trans hPcard
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Finset.mem_univ _, fun i _ ↦ ?_⟩
          have hL_sub : L.filter (· ∈ B i) ∈ peelingSeqs (B i) := by
            rw [mem_peelingSeqs_iff]
            exact hL.filter_mem (hcov ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i))
          have hlen_Bi : (L.filter (· ∈ B i)).length = (B i).card :=
            (mem_peelingSeqs_iff.mp hL_sub).length_eq
          have hfilt_eq : L.filter (fun x ↦ decide (part x = i)) = L.filter (· ∈ B i) := by
            refine List.filter_congr fun x hx ↦ ?_
            have hxP : x ∈ P := hL.mem_iff.mp hx
            exact decide_eq_decide.mpr ⟨hmem_of_part hxP, hpart_of_mem⟩
          have hcard_fin : (Finset.univ.filter fun k : Fin (∑ i : ι, (B i).card) ↦
              (if hk : k.val < L.length then part L[k.val] else i₀) = i).card =
              (Finset.univ.filter fun k : Fin L.length ↦ part L[k.val] = i).card := by
            refine Finset.card_bij (fun k _ ↦ Fin.cast hlen.symm k) ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_filter] at hk ⊢
              have hklt : k.val < L.length := by omega
              exact ⟨Finset.mem_univ _, by simpa [hklt] using hk.2⟩
            · intro k₁ _ k₂ _ h; exact Fin.cast_injective hlen.symm h
            · intro k hk
              rw [Finset.mem_filter] at hk
              refine ⟨Fin.cast hlen k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
              have hklt : (Fin.cast hlen k).val < L.length := k.isLt
              simpa [hklt] using hk.2
          rw [hcard_fin]
          simpa [hlen_Bi, hfilt_eq] using
            count_fin_eq_filter_length L (fun x ↦ decide (part x = i))
        · refine Finset.mem_pi.mpr fun i _ ↦ mem_peelingSeqs_iff.mpr ?_
          exact hL.filter_mem (hcov ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i))
      · intro L₁ hL₁ L₂ hL₂ heq
        rw [Finset.mem_coe, mem_peelingSeqs_iff] at hL₁ hL₂
        have hlen₁ : L₁.length = ∑ i : ι, (B i).card := hL₁.length_eq.trans hPcard
        have hlen₂ : L₂.length = ∑ i : ι, (B i).card := hL₂.length_eq.trans hPcard
        have hmap_part : L₁.map part = L₂.map part := by
          refine List.ext_getElem (by rw [List.length_map, List.length_map, hlen₁, hlen₂]) ?_
          intro n hn₁ hn₂
          simp only [List.getElem_map]
          have hn_sum : n < ∑ i : ι, (B i).card := by
            rw [List.length_map] at hn₁; omega
          have hfun := congrFun (Prod.mk.inj heq).1 ⟨n, hn_sum⟩
          have hn₁' : n < L₁.length := hlen₁ ▸ hn_sum
          have hn₂' : n < L₂.length := hlen₂ ▸ hn_sum
          simpa [hn₁', hn₂'] using hfun
        have hfilt : ∀ i : ι, L₁.filter (· ∈ B i) = L₂.filter (· ∈ B i) :=
          fun i ↦ congrFun (congrFun (Prod.mk.inj heq).2 i) (Finset.mem_univ i)
        have hsub₁ : ∀ x ∈ L₁, x ∈ P := fun x hx ↦ hL₁.mem_iff.mp hx
        have hsub₂ : ∀ x ∈ L₂, x ∈ P := fun x hx ↦ hL₂.mem_iff.mp hx
        clear hL₁ hL₂ hlen₁ hlen₂ heq
        induction L₁ generalizing L₂ with
        | nil => cases L₂ with | nil => rfl | cons b t₂ => simp at hmap_part
        | cons a t₁ ih =>
          cases L₂ with
          | nil => simp at hmap_part
          | cons b t₂ =>
            simp only [List.map_cons, List.cons.injEq] at hmap_part
            rcases hmap_part with ⟨hab_part, htail_part⟩
            have haP : a ∈ P := hsub₁ a List.mem_cons_self
            have hbP : b ∈ P := hsub₂ b List.mem_cons_self
            let i : ι := part a
            have haBi : a ∈ B i := hmem_of_part haP rfl
            have hbBi : b ∈ B i := hmem_of_part hbP hab_part.symm
            have hfi := hfilt i
            rw [List.filter_cons_of_pos (by simp [haBi]),
              List.filter_cons_of_pos (by simp [hbBi])] at hfi
            obtain ⟨rfl, htail_i⟩ := List.cons.inj hfi
            have htail_filt : ∀ j : ι, t₁.filter (· ∈ B j) = t₂.filter (· ∈ B j) := by
              intro j
              by_cases hji : j = i
              · rwa [hji]
              · have haBj : a ∉ B j := Finset.disjoint_left.mp (hdisj (Ne.symm hji)) haBi
                have hfj := hfilt j
                rwa [List.filter_cons_of_neg (by simp [haBj]),
                  List.filter_cons_of_neg (by simp [haBj])] at hfj
            have ht₁P : ∀ x ∈ t₁, x ∈ P := fun x hx ↦ hsub₁ x (List.mem_cons_of_mem _ hx)
            have ht₂P : ∀ x ∈ t₂, x ∈ P := fun x hx ↦ hsub₂ x (List.mem_cons_of_mem _ hx)
            exact congrArg (a :: ·) (ih htail_part htail_filt ht₁P ht₂P)
    rw [peelingNumber_def, ← hGcard, ← hProdCard, ← Finset.card_product]
    exact hle

/-- **Dumitrescu–Tóth Partition Bound (Exponential Form)**: if a finite set `P` is partitioned
into pairwise disjoint subsets `B i` (`i : ι`), then
`peelingNumber P ≤ (Fintype.card ι) ^ P.card * ∏ i, peelingNumber (B i)`. -/
theorem peelingNumber_partition_le_pow {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] [Fintype ι] {P : Finset E} {B : ι → Finset E}
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : Finset.univ.biUnion B = P) :
    peelingNumber P ≤ (Fintype.card ι) ^ P.card * ∏ i, peelingNumber (B i) := by
  classical
  have hPcard : P.card = ∑ i : ι, (B i).card := by
    rw [← hcov, Finset.card_biUnion]
    intro i _ j _ hij; exact hdisj hij
  refine (peelingNumber_partition_le_multinomial hdisj hcov).trans ?_
  rw [hPcard]
  exact Nat.mul_le_mul_right _ (multinomial_univ_le_card_pow fun i ↦ (B i).card)

/-- `Fin s` specialization of the Dumitrescu–Tóth partition bound on general-position point sets in
`EuclideanSpace ℝ (Fin d)`: every part `B i` inherits general position, and `peelingNumber P` is
bounded by both the multinomial partition bound and `s ^ P.card * ∏ i, peelingNumber (B i)`. -/
theorem peelingNumber_partition_fin_le {d s : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {P : Finset (EuclideanSpace ℝ (Fin d))} {B : Fin s → Finset (EuclideanSpace ℝ (Fin d))}
    (hP : PaperLib.EuclideanSpace.IsInGeneralPositionSet P)
    (hdisj : Pairwise (Function.onFun Disjoint B)) (hcov : Finset.univ.biUnion B = P) :
    (∀ i : Fin s, PaperLib.EuclideanSpace.IsInGeneralPositionSet (B i)) ∧
      peelingNumber P ≤
        Nat.multinomial Finset.univ (fun i ↦ (B i).card) * ∏ i, peelingNumber (B i) ∧
      Nat.multinomial Finset.univ (fun i ↦ (B i).card) * ∏ i, peelingNumber (B i) ≤
        s ^ P.card * ∏ i, peelingNumber (B i) := by
  have hPcard : P.card = ∑ i : Fin s, (B i).card := by
    rw [← hcov, Finset.card_biUnion]
    intro i _ j _ hij; exact hdisj hij
  refine ⟨fun i ↦ hP.subset (hcov ▸ Finset.subset_biUnion_of_mem B (Finset.mem_univ i)),
    peelingNumber_partition_le_multinomial hdisj hcov, ?_⟩
  have hpow : Nat.multinomial Finset.univ (fun i : Fin s ↦ (B i).card) ≤ s ^ P.card := by
    rw [hPcard]; simpa using multinomial_univ_le_card_pow (fun i : Fin s ↦ (B i).card)
  exact Nat.mul_le_mul_right _ hpow

end DumitrescuTothPartition

end Convex

namespace EuclideanSpace

section ConcreteWitnesses

open _root_.PaperLib.Convex

/-- Concrete planar 4-point non-convex general-position configuration
`{(0, 0), (3, 0), (0, 3), (1, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonConvexWitness4 : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact {!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 3], !₂[(1 : ℝ), 1]}

/-- Definitional unfolding of `PaperLib.EuclideanSpace.nonConvexWitness4`. -/
lemma nonConvexWitness4_def :
    nonConvexWitness4 = by
      classical
      exact {!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 3], !₂[(1 : ℝ), 1]} := by
  rfl

private lemma fin_two_ne_of_coord {x y : EuclideanSpace ℝ (Fin 2)} (i : Fin 2) (h : x i ≠ y i) :
    x ≠ y :=
  fun hxy ↦ h (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hxy)

/-- `PaperLib.EuclideanSpace.nonConvexWitness4` has cardinality `4`. -/
@[simp]
theorem card_nonConvexWitness4 : nonConvexWitness4.card = 4 := by
  classical
  have h01 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[3, 0] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h02 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 3] :=
    fin_two_ne_of_coord 1 (by norm_num)
  have h03 : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h12 : (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 3] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h13 : (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  have h23 : (!₂[(0 : ℝ), 3] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 1] :=
    fin_two_ne_of_coord 0 (by norm_num)
  change ({!₂[(0 : ℝ), 0], !₂[3, 0], !₂[0, 3], !₂[1, 1]} : Finset _).card = 4
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- No three points of `PaperLib.EuclideanSpace.nonConvexWitness4` are collinear, so it is in
general position in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isInGeneralPositionSet_nonConvexWitness4 :
    IsInGeneralPositionSet nonConvexWitness4 := by
  classical
  rw [isInGeneralPositionSet_iff]
  intro s hs hscard
  rw [affineIndependent_iff_of_fintype]
  intro w hwsum hwcomb
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 3]
  let p₃ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have h01 : p₀ ≠ p₁ := fin_two_ne_of_coord 0 (by norm_num [p₀, p₁])
  have h02 : p₀ ≠ p₂ := fin_two_ne_of_coord 1 (by norm_num [p₀, p₂])
  have h03 : p₀ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₀, p₃])
  have h12 : p₁ ≠ p₂ := fin_two_ne_of_coord 0 (by norm_num [p₁, p₂])
  have h13 : p₁ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₁, p₃])
  have h23 : p₂ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₂, p₃])
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂, p₃}
  have hsU : s ⊆ U := fun x hx ↦ by
    simpa [nonConvexWitness4_def, U, p₀, p₁, p₂, p₃] using hs hx
  let w' : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ if h : x ∈ s then w ⟨x, h⟩ else 0
  have hsum_eval (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
      ∑ x : s, w x * g x.val =
        w' p₀ * g p₀ + w' p₁ * g p₁ + w' p₂ * g p₂ + w' p₃ * g p₃ := by
    have hU : ∑ x ∈ U, w' x * g x = ∑ x : s, w x * g x.val := by
      have hsub : ∑ x ∈ U, w' x * g x = ∑ x ∈ s, w' x * g x :=
        (Finset.sum_subset hsU fun x _ hxs ↦ by simp [w', hxs]).symm
      rw [hsub, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [w', x.property]
    rw [← hU]; dsimp [U]
    rw [Finset.sum_insert (by simp [h01, h02, h03]), Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    ring
  have heq_sum : w' p₀ + w' p₁ + w' p₂ + w' p₃ = 0 := by
    have h := hsum_eval (fun _ ↦ 1); simp only [mul_one] at h; linarith [hwsum]
  have hweighted := Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
    (Finset.univ : Finset s) w ((↑) : s → EuclideanSpace ℝ (Fin 2)) hwsum 0
  rw [hwcomb] at hweighted
  have heq0 : 3 * w' p₁ + w' p₃ = 0 := by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hweighted
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, PiLp.zero_apply] at hcoord
    have hcoord' : (∑ i : s, w i * (i.val 0)) = 0 := by simpa using hcoord.symm
    have hev := hsum_eval (fun x ↦ x 0)
    have hp0 : p₀ 0 = 0 := rfl; have hp1 : p₁ 0 = 3 := rfl
    have hp2 : p₂ 0 = 0 := rfl; have hp3 : p₃ 0 = 1 := rfl
    rw [hp0, hp1, hp2, hp3] at hev; linarith [hcoord', hev]
  have heq1 : 3 * w' p₂ + w' p₃ = 0 := by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hweighted
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero, PiLp.zero_apply] at hcoord
    have hcoord' : (∑ i : s, w i * (i.val 1)) = 0 := by simpa using hcoord.symm
    have hev := hsum_eval (fun x ↦ x 1)
    have hp0 : p₀ 1 = 0 := rfl; have hp1 : p₁ 1 = 0 := rfl
    have hp2 : p₂ 1 = 3 := rfl; have hp3 : p₃ 1 = 1 := rfl
    rw [hp0, hp1, hp2, hp3] at hev; linarith [hcoord', hev]
  have hmiss : p₀ ∉ s ∨ p₁ ∉ s ∨ p₂ ∉ s ∨ p₃ ∉ s := by
    by_contra h; push Not at h
    have hUs : U ⊆ s := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h.1
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h.2.1
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h.2.2.1
          · exact (Finset.mem_singleton.mp hx) ▸ h.2.2.2
    have h4 : nonConvexWitness4.card ≤ s.card := by
      refine Finset.card_le_card fun x hx ↦ hUs ?_
      simpa [nonConvexWitness4_def, U, p₀, p₁, p₂, p₃] using hx
    rw [card_nonConvexWitness4] at h4; omega
  have hw'0 : w' p₀ = 0 ∧ w' p₁ = 0 ∧ w' p₂ = 0 ∧ w' p₃ = 0 := by
    rcases hmiss with hp | hp | hp | hp
    · have hc : w' p₀ = 0 := dite_eq_right fun h ↦ absurd h hp
      exact ⟨hc, by linarith, by linarith, by linarith⟩
    · have hc : w' p₁ = 0 := dite_eq_right fun h ↦ absurd h hp
      exact ⟨by linarith, hc, by linarith, by linarith⟩
    · have hc : w' p₂ = 0 := dite_eq_right fun h ↦ absurd h hp
      exact ⟨by linarith, by linarith, hc, by linarith⟩
    · have hc : w' p₃ = 0 := dite_eq_right fun h ↦ absurd h hp
      exact ⟨by linarith, by linarith, by linarith, hc⟩
  intro x
  have hwx : w x = w' x.val := by simp [w', x.property]
  rw [hwx]
  have hxU : x.val ∈ U := hsU x.property
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
  rcases hxU with h | h | h | h
  · rw [h]; exact hw'0.1
  · rw [h]; exact hw'0.2.1
  · rw [h]; exact hw'0.2.2.1
  · rw [h]; exact hw'0.2.2.2

/-- The interior point `(1, 1)` is not an extreme point of the convex hull of
`PaperLib.EuclideanSpace.nonConvexWitness4`. -/
theorem not_mem_extremePoints_nonConvexWitness4 :
    !₂[(1 : ℝ), 1] ∉
      (convexHull ℝ
        (nonConvexWitness4 : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ := by
  classical
  rw [mem_extremePoints_convexHull_finset_iff]
  rintro ⟨_, hnot⟩; apply hnot
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 3]
  let p₃ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  have h01 : p₀ ≠ p₁ := fin_two_ne_of_coord 0 (by norm_num [p₀, p₁])
  have h02 : p₀ ≠ p₂ := fin_two_ne_of_coord 1 (by norm_num [p₀, p₂])
  have h12 : p₁ ≠ p₂ := fin_two_ne_of_coord 0 (by norm_num [p₁, p₂])
  have h03 : p₀ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₀, p₃])
  have h13 : p₁ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₁, p₃])
  have h23 : p₂ ≠ p₃ := fin_two_ne_of_coord 0 (by norm_num [p₂, p₃])
  let t : Finset (EuclideanSpace ℝ (Fin 2)) := {p₀, p₁, p₂}
  have ht_sub : (t : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      ((nonConvexWitness4.erase p₃ : Finset _) : Set _) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_erase, nonConvexWitness4_def, Finset.mem_insert,
      Finset.mem_singleton, t] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact ⟨h03, Or.inl rfl⟩
    · exact ⟨h13, Or.inr (Or.inl rfl)⟩
    · exact ⟨h23, Or.inr (Or.inr (Or.inl rfl))⟩
  have hcm : t.centerMass (fun _ ↦ (1 : ℝ)) id = p₃ := by
    have hsum : ∑ _x ∈ t, (1 : ℝ) = 3 := by
      dsimp [t]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      norm_num
    rw [Finset.centerMass, hsum]
    ext i
    fin_cases i
    · dsimp [t]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [p₀, p₁, p₂, p₃]
    · dsimp [t]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [p₀, p₁, p₂, p₃]
  refine convexHull_mono ht_sub ?_
  change p₃ ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull t (fun _ _ ↦ zero_le_one)
    (Finset.sum_pos (fun _ _ ↦ zero_lt_one) (Finset.insert_nonempty _ _)) (fun _ hx ↦ hx)

/-- The extreme points of the convex hull of `PaperLib.EuclideanSpace.nonConvexWitness4` are
exactly the three triangle vertices `{(0, 0), (3, 0), (0, 3)}`. -/
theorem extremePoints_convexHull_nonConvexWitness4 :
    (convexHull ℝ (nonConvexWitness4 : Set (EuclideanSpace ℝ (Fin 2)))).extremePoints ℝ =
      {!₂[(0 : ℝ), 0], !₂[(3 : ℝ), 0], !₂[(0 : ℝ), 3]} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hx_mem : x ∈ nonConvexWitness4 := extremePoints_convexHull_subset hx
    simp only [nonConvexWitness4_def, Finset.mem_insert, Finset.mem_singleton] at hx_mem
    rcases hx_mem with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact absurd hx not_mem_extremePoints_nonConvexWitness4
  · have hmem : ∀ y ∈ (nonConvexWitness4 : Set (EuclideanSpace ℝ (Fin 2))),
        y = !₂[(0 : ℝ), 0] ∨ y = !₂[3, 0] ∨ y = !₂[0, 3] ∨ y = !₂[1, 1] :=
      fun y hy ↦ by simpa [nonConvexWitness4_def] using hy
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine TauCeti.mem_extremePoints_convexHull_of_strict_max (by simp [nonConvexWitness4_def])
        (-(EuclideanSpace.proj 0).toLinearMap - (EuclideanSpace.proj 1).toLinearMap)
        fun y hy hne ↦ ?_
      rcases hmem y hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      all_goals norm_num
    · refine TauCeti.mem_extremePoints_convexHull_of_strict_max (by simp [nonConvexWitness4_def])
        (EuclideanSpace.proj 0).toLinearMap fun y hy hne ↦ ?_
      rcases hmem y hy with rfl | rfl | rfl | rfl
      · norm_num
      · exact absurd rfl hne
      all_goals norm_num
    · refine TauCeti.mem_extremePoints_convexHull_of_strict_max (by simp [nonConvexWitness4_def])
        (EuclideanSpace.proj 1).toLinearMap fun y hy hne ↦ ?_
      rcases hmem y hy with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact absurd rfl hne
      · norm_num

/-- Exact peeling number of `PaperLib.EuclideanSpace.nonConvexWitness4`:
`PaperLib.Convex.peelingNumber nonConvexWitness4 = 18`. -/
theorem peelingNumber_nonConvexWitness4 :
    Convex.peelingNumber nonConvexWitness4 = 18 := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ), 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 3]
  have h01 : p₀ ≠ p₁ := fin_two_ne_of_coord 0 (by norm_num [p₀, p₁])
  have h02 : p₀ ≠ p₂ := fin_two_ne_of_coord 1 (by norm_num [p₀, p₂])
  have h12 : p₁ ≠ p₂ := fin_two_ne_of_coord 0 (by norm_num [p₁, p₂])
  have hne : nonConvexWitness4.Nonempty := ⟨p₀, by simp [nonConvexWitness4_def, p₀]⟩
  rw [peelingNumber_eq_sum_erase hne]
  have hfilt : nonConvexWitness4.filter
      (fun x ↦ x ∈ (convexHull ℝ (nonConvexWitness4 : Set _)).extremePoints ℝ) =
      {p₀, p₁, p₂} := by
    ext x
    simp only [Finset.mem_filter, extremePoints_convexHull_nonConvexWitness4,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rcases h with rfl | rfl | rfl <;> simp [nonConvexWitness4_def, p₀, p₁, p₂]
  have hsub_sum : ∀ x ∈ ({p₀, p₁, p₂} : Finset (EuclideanSpace ℝ (Fin 2))),
      Convex.peelingNumber (nonConvexWitness4.erase x) = 6 := by
    intro x hx
    let W := nonConvexWitness4
    have hxW : x ∈ W := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [W, nonConvexWitness4_def, p₀]
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [W, nonConvexWitness4_def, p₁]
        · rw [Finset.mem_singleton.mp hx]; simp [W, nonConvexWitness4_def, p₂]
    have hcard : (W.erase x).card = 3 := by
      rw [Finset.card_erase_of_mem hxW, card_nonConvexWitness4]
    have haff : AffineIndependent ℝ ((↑) : ↥(W.erase x) → EuclideanSpace ℝ (Fin 2)) :=
      isInGeneralPositionSet_iff.mp isInGeneralPositionSet_nonConvexWitness4 _
        (Finset.erase_subset x W) (by rw [hcard])
    change Convex.peelingNumber (W.erase x) = 6
    rw [peelingNumber_eq_factorial_of_affineIndependent haff, hcard]
    decide
  have hcongr : ∀ x ∈ nonConvexWitness4.filter
      (fun x ↦ x ∈ (convexHull ℝ (nonConvexWitness4 : Set _)).extremePoints ℝ),
      Convex.peelingNumber (nonConvexWitness4.erase x) = 6 := by
    intro x hx; rw [hfilt] at hx; exact hsub_sum x hx
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfilt,
    Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  rfl

/-- `PaperLib.EuclideanSpace.nonConvexWitness4` strictly improves on `4! = 24`. -/
theorem peelingNumber_nonConvexWitness4_lt_factorial :
    Convex.peelingNumber nonConvexWitness4 < nonConvexWitness4.card ! := by
  rw [peelingNumber_nonConvexWitness4, card_nonConvexWitness4]; decide

/-- The planar 4-point witness yields `minPeelingNumber 2 4 ≤ 18`. -/
theorem minPeelingNumber_two_four_le :
    minPeelingNumber 2 4 ≤ 18 := by
  calc minPeelingNumber 2 4
      = minPeelingNumber 2 nonConvexWitness4.card := by rw [card_nonConvexWitness4]
    _ ≤ Convex.peelingNumber nonConvexWitness4 :=
        minPeelingNumber_le_of_isInGeneralPositionSet isInGeneralPositionSet_nonConvexWitness4
    _ = 18 := peelingNumber_nonConvexWitness4

end ConcreteWitnesses

end EuclideanSpace

end

end PaperLib
