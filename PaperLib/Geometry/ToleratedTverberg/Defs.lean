/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Geometry.Euclidean.OrderType.Defs

/-!
# Tolerant Tverberg Partitions, Set Tolerance, and Extremal Tolerances

This module develops the standard Lean axioms foundational definitions and structural API for
tolerant Tverberg
partitions of finite point sets and indexed point families in real vector spaces and in canonical
Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **Tolerant partitions of finite sets and indexed families**:
   `Convex.IsTolerantPartition`, `Convex.HasTolerantPartition`,
   `Convex.IsIndexedTolerantPartition`, `Convex.HasIndexedTolerantPartition`, part-cardinality and
   quotient upper bounds, monotonicity in tolerance `t` and supersets, the injective-embedding
   bridge from `HasIndexedTolerantPartition` to `HasTolerantPartition`, and part-merging
   monotonicity in the part count `r`.
2. **Set tolerance, affine invariance, and disjoint-union superadditivity**:
   `Convex.setTolerance`, `Convex.setTolerance_le_div`, invariance under real affine equivalences
   (`Convex.hasTolerantPartition_map_affineEquiv_iff`, `Convex.setTolerance_map_affineEquiv`), and
   superadditivity on disjoint unions (`Convex.setTolerance_union_ge_add_one`,
   `Convex.setTolerance_union_ge`).
3. **Extremal tolerances and the tolerated Tverberg number on `EuclideanSpace ℝ (Fin d)`**:
   `Convex.minTolerance`, `Convex.maxTolerance`, and `Convex.toleratedTverbergNumber`, together
   with attainability, monotonicity in `n`, `t`, and `r`, and quotient upper bounds in positive
   dimension `1 ≤ d`.

## Main declarations

* `Convex.IsTolerantPartition`, `Convex.HasTolerantPartition`
* `Convex.IsIndexedTolerantPartition`, `Convex.HasIndexedTolerantPartition`,
  `Convex.HasIndexedTolerantPartition.hasTolerantPartition_map`,
  `Convex.HasIndexedTolerantPartition.hasTolerantPartition_of_subset`
* `Convex.HasTolerantPartition.mono_part`, `Convex.HasIndexedTolerantPartition.mono_part`
* `Convex.setTolerance`, `Convex.setTolerance_le_div`, `Convex.setTolerance_anti_right`
* `Convex.hasTolerantPartition_map_affineEquiv_iff`, `Convex.setTolerance_map_affineEquiv`
* `Convex.setTolerance_union_ge_add_one`, `Convex.setTolerance_union_ge`
* `Convex.minTolerance`, `Convex.maxTolerance`, `Convex.toleratedTverbergNumber`,
  `Convex.minTolerance_le_setTolerance`, `Convex.setTolerance_le_maxTolerance`,
  `Convex.maxTolerance_le_div`
-/

@[expose] public section

namespace Convex

open Function

section TolerantPartitions

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {r r' t t₁ t₂ : ℕ}

/-- A family `A : Fin r → Finset E` is a `t`-tolerant `r`-partition of a finite set `X : Finset E`
if `A` is pairwise disjoint, covers `X`, and for every subset `Y ⊆ X` of cardinality at most `t`,
the convex hulls of the remaining parts `(A i : Set E) \ (Y : Set E)` have nonempty intersection. -/
def IsTolerantPartition (X : Finset E) (A : Fin r → Finset E) (t : ℕ) : Prop :=
  Pairwise (Disjoint on A) ∧ (∀ x : E, x ∈ X ↔ ∃ i : Fin r, x ∈ A i) ∧
    ∀ Y ⊆ X, Y.card ≤ t →
      (⋂ i : Fin r, convexHull ℝ ((A i : Set E) \ (Y : Set E))).Nonempty

/-- Definitional unfolding of `Convex.IsTolerantPartition`. -/
lemma isTolerantPartition_def (X : Finset E) (A : Fin r → Finset E) (t : ℕ) :
    IsTolerantPartition X A t =
      (Pairwise (Disjoint on A) ∧ (∀ x : E, x ∈ X ↔ ∃ i : Fin r, x ∈ A i) ∧
        ∀ Y ⊆ X, Y.card ≤ t →
          (⋂ i : Fin r, convexHull ℝ ((A i : Set E) \ (Y : Set E))).Nonempty) :=
  rfl

/-- Logical characterization of `Convex.IsTolerantPartition`. -/
@[grind =]
lemma isTolerantPartition_iff {X : Finset E} {A : Fin r → Finset E} {t : ℕ} :
    IsTolerantPartition X A t ↔
      Pairwise (Disjoint on A) ∧ (∀ x : E, x ∈ X ↔ ∃ i : Fin r, x ∈ A i) ∧
        ∀ Y ⊆ X, Y.card ≤ t →
          (⋂ i : Fin r, convexHull ℝ ((A i : Set E) \ (Y : Set E))).Nonempty :=
  Iff.rfl

/-- A finite set `X : Finset E` admits a `t`-tolerant `r`-partition if there exists a family
`A : Fin r → Finset E` satisfying `IsTolerantPartition X A t`. -/
def HasTolerantPartition (X : Finset E) (r t : ℕ) : Prop :=
  ∃ A : Fin r → Finset E, IsTolerantPartition X A t

/-- Definitional unfolding of `Convex.HasTolerantPartition`. -/
lemma hasTolerantPartition_def (X : Finset E) (r t : ℕ) :
    HasTolerantPartition X r t = (∃ A : Fin r → Finset E, IsTolerantPartition X A t) :=
  rfl

/-- Logical characterization of `Convex.HasTolerantPartition`. -/
@[grind =]
lemma hasTolerantPartition_iff {X : Finset E} {r t : ℕ} :
    HasTolerantPartition X r t ↔ ∃ A : Fin r → Finset E, IsTolerantPartition X A t :=
  Iff.rfl

/-- A family `P : Fin r → Finset I` is an indexed `t`-tolerant `r`-partition of an indexed point
family `f : I → E` if `P` is pairwise disjoint, covers `I`, and for every finite subset
`J : Finset I` of cardinality at most `t`, the image convex hulls
`convexHull ℝ (f '' ((P k : Set I) \ (J : Set I)))` have nonempty intersection. -/
def IsIndexedTolerantPartition {I : Type*} (f : I → E) (P : Fin r → Finset I) (t : ℕ) : Prop :=
  Pairwise (Disjoint on P) ∧ (∀ i : I, ∃ k : Fin r, i ∈ P k) ∧
    ∀ J : Finset I, J.card ≤ t →
      (⋂ k : Fin r, convexHull ℝ (f '' ((P k : Set I) \ (J : Set I)))).Nonempty

/-- Definitional unfolding of `Convex.IsIndexedTolerantPartition`. -/
lemma isIndexedTolerantPartition_def {I : Type*} (f : I → E) (P : Fin r → Finset I) (t : ℕ) :
    IsIndexedTolerantPartition f P t =
      (Pairwise (Disjoint on P) ∧ (∀ i : I, ∃ k : Fin r, i ∈ P k) ∧
        ∀ J : Finset I, J.card ≤ t →
          (⋂ k : Fin r, convexHull ℝ (f '' ((P k : Set I) \ (J : Set I)))).Nonempty) :=
  rfl

/-- Logical characterization of `Convex.IsIndexedTolerantPartition`. -/
@[grind =]
lemma isIndexedTolerantPartition_iff {I : Type*} {f : I → E} {P : Fin r → Finset I} {t : ℕ} :
    IsIndexedTolerantPartition f P t ↔
      Pairwise (Disjoint on P) ∧ (∀ i : I, ∃ k : Fin r, i ∈ P k) ∧
        ∀ J : Finset I, J.card ≤ t →
          (⋂ k : Fin r, convexHull ℝ (f '' ((P k : Set I) \ (J : Set I)))).Nonempty :=
  Iff.rfl

/-- An indexed family `f : I → E` admits an indexed `t`-tolerant `r`-partition if there exists
`P : Fin r → Finset I` satisfying `IsIndexedTolerantPartition f P t`. -/
def HasIndexedTolerantPartition {I : Type*} (f : I → E) (r t : ℕ) : Prop :=
  ∃ P : Fin r → Finset I, IsIndexedTolerantPartition f P t

/-- Definitional unfolding of `Convex.HasIndexedTolerantPartition`. -/
lemma hasIndexedTolerantPartition_def {I : Type*} (f : I → E) (r t : ℕ) :
    HasIndexedTolerantPartition f r t =
      (∃ P : Fin r → Finset I, IsIndexedTolerantPartition f P t) :=
  rfl

/-- Logical characterization of `Convex.HasIndexedTolerantPartition`. -/
@[grind =]
lemma hasIndexedTolerantPartition_iff {I : Type*} {f : I → E} {r t : ℕ} :
    HasIndexedTolerantPartition f r t ↔
      ∃ P : Fin r → Finset I, IsIndexedTolerantPartition f P t :=
  Iff.rfl

/-- The parts of a tolerant partition are pairwise disjoint. -/
lemma IsTolerantPartition.pairwise_disjoint {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) : Pairwise (Disjoint on A) :=
  h.1

/-- Membership in `X` is equivalent to membership in some part `A i` of a tolerant partition. -/
lemma IsTolerantPartition.mem_iff_exists {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) {x : E} : x ∈ X ↔ ∃ i : Fin r, x ∈ A i :=
  h.2.1 x

/-- The parts of a tolerant partition of `X` have union `X`. -/
lemma IsTolerantPartition.biUnion_eq [DecidableEq E] {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) : Finset.biUnion Finset.univ A = X := by
  ext x
  simp [h.mem_iff_exists]

/-- Each part of a tolerant partition of `X` is contained in `X`. -/
lemma IsTolerantPartition.subset {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) (i : Fin r) : A i ⊆ X :=
  fun _ hx ↦ h.mem_iff_exists.mpr ⟨i, hx⟩

/-- The sum of the part cardinalities of a tolerant partition of `X` equals `X.card`. -/
lemma IsTolerantPartition.sum_card_eq {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) : ∑ i : Fin r, (A i).card = X.card := by
  classical
  rw [← h.biUnion_eq, Finset.card_biUnion]
  exact fun _ _ _ _ hij ↦ h.pairwise_disjoint hij

/-- Deleting any `Y ⊆ X` with `Y.card ≤ t` leaves intersecting part convex hulls. -/
lemma IsTolerantPartition.inter_convexHull_sdiff_nonempty {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) {Y : Finset E} (hY : Y ⊆ X) (hcard : Y.card ≤ t) :
    (⋂ i : Fin r, convexHull ℝ ((A i : Set E) \ (Y : Set E))).Nonempty :=
  h.2.2 Y hY hcard

/-- Finset-difference form of `IsTolerantPartition.inter_convexHull_sdiff_nonempty`. -/
lemma IsTolerantPartition.inter_convexHull_finset_sdiff_nonempty [DecidableEq E]
    {X : Finset E} {A : Fin r → Finset E} (h : IsTolerantPartition X A t)
    {Y : Finset E} (hY : Y ⊆ X) (hcard : Y.card ≤ t) :
    (⋂ i : Fin r, convexHull ℝ ((A i \ Y : Finset E) : Set E)).Nonempty := by
  simpa only [Finset.coe_sdiff] using h.inter_convexHull_sdiff_nonempty hY hcard

/-- The undeleted part convex hulls of a tolerant partition have nonempty intersection. -/
lemma IsTolerantPartition.inter_convexHull_nonempty {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) : (⋂ i : Fin r, convexHull ℝ (A i : Set E)).Nonempty := by
  simpa using h.inter_convexHull_sdiff_nonempty (Finset.empty_subset X) (Nat.zero_le t)

/-- Every part `A i` of a `t`-tolerant partition has cardinality strictly greater than `t`. -/
theorem IsTolerantPartition.lt_card_part {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) (i : Fin r) : t < (A i).card := by
  by_contra! hle
  obtain ⟨_, hz⟩ := h.inter_convexHull_sdiff_nonempty (h.subset i) hle
  simpa using Set.mem_iInter.mp hz i

/-- Every part `A i` of a tolerant partition is nonempty. -/
lemma IsTolerantPartition.part_nonempty {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) (i : Fin r) : (A i).Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le t) (h.lt_card_part i))

/-- Any `t`-tolerant `r`-partition of `X` with `0 < r` satisfies `t < X.card / r`. -/
theorem IsTolerantPartition.lt_card_div {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) (hr : 0 < r) : t < X.card / r := by
  have hex : ∃ i : Fin r, (A i).card ≤ X.card / r := by
    by_contra! hgt
    have hsum_ge : ∑ _i : Fin r, (X.card / r + 1) ≤ ∑ i : Fin r, (A i).card :=
      Finset.sum_le_sum fun i _ ↦ hgt i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h.sum_card_eq] at hsum_ge
    have hdiv : X.card < r * (X.card / r + 1) := by
      rw [mul_add, mul_one, mul_comm]
      exact Nat.lt_div_mul_add hr
    omega
  obtain ⟨i, hi⟩ := hex
  exact lt_of_lt_of_le (h.lt_card_part i) hi

/-- Any `t`-tolerant `r`-partition of `X` with `0 < r` satisfies `t ≤ X.card / r`. -/
lemma IsTolerantPartition.le_card_div {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t) (hr : 0 < r) : t ≤ X.card / r :=
  (h.lt_card_div hr).le

/-- Downward monotonicity of `IsTolerantPartition` in the tolerance parameter `t`. -/
lemma IsTolerantPartition.mono_right {X : Finset E} {A : Fin r → Finset E}
    (h : IsTolerantPartition X A t₂) (ht : t₁ ≤ t₂) : IsTolerantPartition X A t₁ :=
  ⟨h.pairwise_disjoint, fun _ ↦ h.mem_iff_exists,
    fun _ hY hcard ↦ h.inter_convexHull_sdiff_nonempty hY (hcard.trans ht)⟩

/-- Extending a `t`-tolerant `r`-partition of `X₁` to a superset `X₂` by adjoining `X₂ \ X₁` to
part `0`. -/
lemma IsTolerantPartition.extend [DecidableEq E] {X₁ X₂ : Finset E} {A : Fin r → Finset E}
    (hr : 0 < r) (hsub : X₁ ⊆ X₂) (h : IsTolerantPartition X₁ A t) :
    IsTolerantPartition X₂ (fun i ↦ if i = ⟨0, hr⟩ then A i ∪ (X₂ \ X₁) else A i) t := by
  have hsub_part : ∀ i : Fin r, A i ⊆ if i = ⟨0, hr⟩ then A i ∪ (X₂ \ X₁) else A i := fun i ↦ by
    split_ifs <;> [exact Finset.subset_union_left; exact Finset.Subset.rfl]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp [Function.onFun]
    have hdisj_ij := h.pairwise_disjoint hij
    have hdisj_i : Disjoint (A i) (X₂ \ X₁) := Finset.disjoint_sdiff.mono_left (h.subset i)
    have hdisj_j : Disjoint (X₂ \ X₁) (A j) := (Finset.disjoint_sdiff.mono_left (h.subset j)).symm
    split_ifs with hi hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact Finset.disjoint_union_left.mpr ⟨hdisj_ij, hdisj_j⟩
    · exact Finset.disjoint_union_right.mpr ⟨hdisj_ij, hdisj_i⟩
    · exact hdisj_ij
  · intro x
    refine ⟨fun hx2 ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · by_cases hx1 : x ∈ X₁
      · obtain ⟨i, hAi⟩ := h.mem_iff_exists.mp hx1
        exact ⟨i, hsub_part i hAi⟩
      · exact ⟨⟨0, hr⟩, by simp [hx2, hx1]⟩
    · dsimp only at hi
      split_ifs at hi
      · exact (Finset.mem_union.mp hi).elim (fun hAi ↦ hsub (h.subset i hAi))
          (fun hx2 ↦ (Finset.mem_sdiff.mp hx2).1)
      · exact hsub (h.subset i hi)
  · intro Y _ hcard
    have hY1 : (Y ∩ X₁).card ≤ t := (Finset.card_le_card Finset.inter_subset_left).trans hcard
    obtain ⟨z, hz⟩ := h.inter_convexHull_sdiff_nonempty Finset.inter_subset_right hY1
    refine ⟨z, Set.mem_iInter.mpr fun i ↦ convexHull_mono ?_ (Set.mem_iInter.mp hz i)⟩
    intro x hx
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_inter, not_and] at hx ⊢
    exact ⟨hsub_part i hx.1, fun hxY ↦ hx.2 hxY (h.subset i hx.1)⟩

/-- If `HasTolerantPartition X r t` and `0 < r`, then `t < X.card / r`. -/
lemma HasTolerantPartition.lt_card_div {X : Finset E} (h : HasTolerantPartition X r t)
    (hr : 0 < r) : t < X.card / r :=
  let ⟨_, hA⟩ := h
  hA.lt_card_div hr

/-- If `HasTolerantPartition X r t` and `0 < r`, then `t ≤ X.card / r`. -/
lemma HasTolerantPartition.le_card_div {X : Finset E} (h : HasTolerantPartition X r t)
    (hr : 0 < r) : t ≤ X.card / r :=
  (h.lt_card_div hr).le

/-- Downward monotonicity of `HasTolerantPartition` in `t`. -/
lemma HasTolerantPartition.mono_right {X : Finset E}
    (h : HasTolerantPartition X r t₂) (ht : t₁ ≤ t₂) : HasTolerantPartition X r t₁ :=
  let ⟨A, hA⟩ := h
  ⟨A, hA.mono_right ht⟩

/-- Upward monotonicity of `HasTolerantPartition` in the finite set `X` when `0 < r`. -/
theorem HasTolerantPartition.mono_left {X₁ X₂ : Finset E} (hr : 0 < r) (hsub : X₁ ⊆ X₂)
    (h : HasTolerantPartition X₁ r t) : HasTolerantPartition X₂ r t := by
  classical
  rcases h with ⟨A, hA⟩
  exact ⟨_, hA.extend hr hsub⟩

/-- Every part `P k` of an indexed `t`-tolerant partition has cardinality strictly greater than
`t`. -/
theorem IsIndexedTolerantPartition.lt_card_part {I : Type*} {f : I → E} {P : Fin r → Finset I}
    (h : IsIndexedTolerantPartition f P t) (k : Fin r) : t < (P k).card := by
  by_contra! hle
  obtain ⟨_, hz⟩ := h.2.2 (P k) hle
  simpa using Set.mem_iInter.mp hz k

/-- Downward monotonicity of `IsIndexedTolerantPartition` in `t`. -/
lemma IsIndexedTolerantPartition.mono_right {I : Type*} {f : I → E} {P : Fin r → Finset I}
    (h : IsIndexedTolerantPartition f P t₂) (ht : t₁ ≤ t₂) :
    IsIndexedTolerantPartition f P t₁ :=
  ⟨h.1, h.2.1, fun J hJ ↦ h.2.2 J (hJ.trans ht)⟩

/-- Downward monotonicity of `HasIndexedTolerantPartition` in `t`. -/
lemma HasIndexedTolerantPartition.mono_right {I : Type*} {f : I → E}
    (h : HasIndexedTolerantPartition f r t₂) (ht : t₁ ≤ t₂) :
    HasIndexedTolerantPartition f r t₁ :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.mono_right ht⟩

/-- Precomposing an indexed `t`-tolerant `r`-partition with an equivalence `e : I' ≃ I`. -/
lemma HasIndexedTolerantPartition.comp_equiv {I I' : Type*} (e : I' ≃ I) {f : I → E}
    (h : HasIndexedTolerantPartition f r t) :
    HasIndexedTolerantPartition (f ∘ e) r t := by
  rcases h with ⟨P, hdisj, hcov, htol⟩
  refine ⟨fun k ↦ (P k).map e.symm.toEmbedding, ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact (Finset.disjoint_map e.symm.toEmbedding).mpr (hdisj hne)
  · intro a
    obtain ⟨k, hk⟩ := hcov (e a)
    exact ⟨k, Finset.mem_map.mpr ⟨e a, hk, by simp⟩⟩
  · intro J hJ
    obtain ⟨z, hz⟩ := htol (J.map e.toEmbedding) (by simpa using hJ)
    refine ⟨z, Set.mem_iInter.mpr fun k ↦ ?_⟩
    have himg : (f ∘ e) '' ((((P k).map e.symm.toEmbedding : Finset I') : Set I') \ (J : Set I')) =
        f '' ((P k : Set I) \ ((J.map e.toEmbedding : Finset I) : Set I)) := by
      ext x
      simp only [Set.mem_image, Set.mem_sdiff, Finset.mem_coe, Finset.mem_map,
        Equiv.coe_toEmbedding, Function.comp_apply]
      constructor
      · rintro ⟨a, ⟨⟨b, hbP, rfl⟩, haJ⟩, rfl⟩
        refine ⟨b, ⟨hbP, fun ⟨a', ha'J, hea'⟩ ↦ haJ ?_⟩, by simp⟩
        have ha' : a' = e.symm b := by simpa using congr_arg e.symm hea'
        exact ha' ▸ ha'J
      · rintro ⟨b, ⟨hbP, hbJ⟩, rfl⟩
        exact ⟨e.symm b, ⟨⟨b, hbP, rfl⟩, fun h ↦ hbJ ⟨e.symm b, h, by simp⟩⟩, by simp⟩
    rw [himg]
    exact Set.mem_iInter.mp hz k

/-- Reindexing invariance of `HasIndexedTolerantPartition` along an equivalence `e : I' ≃ I`. -/
theorem hasIndexedTolerantPartition_comp_equiv_iff {I I' : Type*} (e : I' ≃ I) (f : I → E)
    {r t : ℕ} :
    HasIndexedTolerantPartition (f ∘ e) r t ↔ HasIndexedTolerantPartition f r t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  have hback := h.comp_equiv e.symm
  have hid : (f ∘ e) ∘ e.symm = f := by
    ext i
    simp
  rwa [hid] at hback

/-- Pushing an indexed `t`-tolerant `r`-partition of an embedding `f : I ↪ E` on a finite type `I`
forward along `f` produces a `t`-tolerant `r`-partition of `Finset.univ.map f`. -/
theorem IsIndexedTolerantPartition.isTolerantPartition_map {I : Type*} [Fintype I]
    {f : I ↪ E} {P : Fin r → Finset I} (h : IsIndexedTolerantPartition f P t) :
    IsTolerantPartition (Finset.univ.map f) (fun k ↦ (P k).map f) t := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact (Finset.disjoint_map f).mpr (h.1 hne)
  · intro x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hfi⟩ ↦ let ⟨k, hik⟩ := h.2.1 i; ⟨k, i, hik, hfi⟩,
      fun ⟨_, i, _, hfi⟩ ↦ ⟨i, hfi⟩⟩
  · intro Y _ hY_card
    let J : Finset I := Finset.univ.filter (fun i : I ↦ f i ∈ Y)
    have hJ_card : J.card ≤ t := by
      have hsub : J.map f ⊆ Y := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      exact (Finset.card_map f ▸ Finset.card_le_card hsub).trans hY_card
    obtain ⟨z, hz⟩ := h.2.2 J hJ_card
    refine ⟨z, Set.mem_iInter.mpr fun k ↦ ?_⟩
    have hset : (((P k).map f : Finset E) : Set E) \ (Y : Set E) =
        f '' ((P k : Set I) \ (J : Set I)) := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_map, Set.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, J]
      constructor
      · rintro ⟨⟨i, hiP, rfl⟩, hxY⟩
        exact ⟨i, ⟨hiP, hxY⟩, rfl⟩
      · rintro ⟨i, ⟨hiP, hiY⟩, rfl⟩
        exact ⟨⟨i, hiP, rfl⟩, hiY⟩
    rw [hset]
    exact Set.mem_iInter.mp hz k

/-- Bridge from `HasIndexedTolerantPartition` on an injective embedding `f : I ↪ E` to
`HasTolerantPartition` on `Finset.univ.map f`. -/
theorem HasIndexedTolerantPartition.hasTolerantPartition_map {I : Type*} [Fintype I]
    {f : I ↪ E} (h : HasIndexedTolerantPartition f r t) :
    HasTolerantPartition (Finset.univ.map f) r t :=
  let ⟨P, hP⟩ := h
  ⟨fun k ↦ (P k).map f, hP.isTolerantPartition_map⟩

/-- Bridge from `HasIndexedTolerantPartition` on an embedding `f : I ↪ E` (such as
`f : Fin m ↪ E`) with `Finset.univ.map f ⊆ X` and `1 ≤ r` to `HasTolerantPartition X r t`. -/
theorem HasIndexedTolerantPartition.hasTolerantPartition_of_subset {I : Type*} [Fintype I]
    {f : I ↪ E} {X : Finset E} (hr : 1 ≤ r) (hsub : Finset.univ.map f ⊆ X)
    (h : HasIndexedTolerantPartition f r t) :
    HasTolerantPartition X r t :=
  h.hasTolerantPartition_map.mono_left hr hsub

/-- Part-merging monotonicity of `HasTolerantPartition` in `r`: if `1 ≤ r ≤ r'` and `X` admits a
`t`-tolerant `r'`-partition, merging parts `r - 1, …, r' - 1` into part `r - 1` yields a
`t`-tolerant `r`-partition of `X`. -/
theorem HasTolerantPartition.mono_part {X : Finset E} (hr : 1 ≤ r) (hrr' : r ≤ r')
    (h : HasTolerantPartition X r' t) :
    HasTolerantPartition X r t := by
  classical
  rcases h with ⟨A, hA⟩
  let φ : Fin r' → Fin r := fun k ↦ ⟨min k.val (r - 1), by omega⟩
  let B : Fin r → Finset E := fun i ↦ (Finset.univ.filter (fun k : Fin r' ↦ φ k = i)).biUnion A
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Finset.disjoint_biUnion_left]
    intro k₁ hk₁
    rw [Finset.disjoint_biUnion_right]
    intro k₂ hk₂
    have hk_ne : k₁ ≠ k₂ := fun heq ↦
      hne (((Finset.mem_filter.mp hk₁).2).symm.trans (heq ▸ (Finset.mem_filter.mp hk₂).2))
    exact hA.pairwise_disjoint hk_ne
  · intro x
    simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      hA.mem_iff_exists]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨φ k, k, rfl, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  · intro Y hY hcard
    obtain ⟨z, hz⟩ := hA.inter_convexHull_sdiff_nonempty hY hcard
    refine ⟨z, Set.mem_iInter.mpr fun i ↦ ?_⟩
    let k₀ : Fin r' := ⟨i.val, by omega⟩
    have hφ : φ k₀ = i := Fin.ext (Nat.min_eq_left (by dsimp [k₀]; have := i.isLt; omega))
    have hsub : ((A k₀ : Set E) \ (Y : Set E)) ⊆ ((B i : Set E) \ (Y : Set E)) := by
      intro x hx
      refine ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hφ⟩, hx.1⟩), hx.2⟩
    exact convexHull_mono hsub (Set.mem_iInter.mp hz k₀)

/-- Part-merging monotonicity of `HasIndexedTolerantPartition` in `r`: if `1 ≤ r ≤ r'`, merging
parts `r - 1, …, r' - 1` into part `r - 1` preserves tolerance `t`. -/
theorem HasIndexedTolerantPartition.mono_part {I : Type*} {f : I → E} (hr : 1 ≤ r)
    (hrr' : r ≤ r') (h : HasIndexedTolerantPartition f r' t) :
    HasIndexedTolerantPartition f r t := by
  classical
  rcases h with ⟨P, hdisj, hcov, htol⟩
  let φ : Fin r' → Fin r := fun k ↦ ⟨min k.val (r - 1), by omega⟩
  let Q : Fin r → Finset I := fun i ↦ (Finset.univ.filter (fun k : Fin r' ↦ φ k = i)).biUnion P
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    rw [Function.onFun, Finset.disjoint_biUnion_left]
    intro k₁ hk₁
    rw [Finset.disjoint_biUnion_right]
    intro k₂ hk₂
    have hk_ne : k₁ ≠ k₂ := fun heq ↦
      hne (((Finset.mem_filter.mp hk₁).2).symm.trans (heq ▸ (Finset.mem_filter.mp hk₂).2))
    exact hdisj hk_ne
  · intro j
    obtain ⟨k, hk⟩ := hcov j
    exact ⟨φ k, Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩, hk⟩⟩
  · intro J hJ
    obtain ⟨z, hz⟩ := htol J hJ
    refine ⟨z, Set.mem_iInter.mpr fun i ↦ ?_⟩
    let k₀ : Fin r' := ⟨i.val, by omega⟩
    have hφ : φ k₀ = i := Fin.ext (Nat.min_eq_left (by dsimp [k₀]; have := i.isLt; omega))
    have hsub : f '' ((P k₀ : Set I) \ (J : Set I)) ⊆ f '' ((Q i : Set I) \ (J : Set I)) := by
      refine Set.image_mono fun j hj ↦ ?_
      exact ⟨Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hφ⟩, hj.1⟩), hj.2⟩
    exact convexHull_mono hsub (Set.mem_iInter.mp hz k₀)

end TolerantPartitions


section SetToleranceAndAffineInvariance

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {r r' t t₁ t₂ : ℕ}

/-- The set tolerance `t(X, r)` of a finite set `X : Finset E`, defined as the supremum of all
`t : ℕ` such that `X` admits a `t`-tolerant `r`-partition. -/
noncomputable def setTolerance (X : Finset E) (r : ℕ) : ℕ :=
  sSup {t : ℕ | HasTolerantPartition X r t}

/-- Definitional unfolding of `Convex.setTolerance`. -/
lemma setTolerance_def (X : Finset E) (r : ℕ) :
    setTolerance X r = sSup {t : ℕ | HasTolerantPartition X r t} :=
  rfl

/-- For `0 < r`, the set of valid tolerances of `X` is bounded above by `X.card / r`. -/
lemma bddAbove_hasTolerantPartition (X : Finset E) (hr : 0 < r) :
    BddAbove {t : ℕ | HasTolerantPartition X r t} :=
  ⟨X.card / r, fun _ ht ↦ ht.le_card_div hr⟩

/-- If `HasTolerantPartition X r t` and `0 < r`, then `t ≤ setTolerance X r`. -/
lemma le_setTolerance {X : Finset E} (hr : 0 < r) (h : HasTolerantPartition X r t) :
    t ≤ setTolerance X r :=
  le_csSup (bddAbove_hasTolerantPartition X hr) h

/-- If `0 < r` and `HasTolerantPartition X r 0`, then `X` attains `setTolerance X r`. -/
lemma hasTolerantPartition_setTolerance {X : Finset E} (hr : 0 < r)
    (h0 : HasTolerantPartition X r 0) : HasTolerantPartition X r (setTolerance X r) :=
  Nat.sSup_mem ⟨0, h0⟩ (bddAbove_hasTolerantPartition X hr)

/-- If `0 < r` and `HasTolerantPartition X r 0`, then `HasTolerantPartition X r t` holds if and
only if `t ≤ setTolerance X r`. -/
lemma hasTolerantPartition_iff_le_setTolerance {X : Finset E} (hr : 0 < r)
    (h0 : HasTolerantPartition X r 0) : HasTolerantPartition X r t ↔ t ≤ setTolerance X r :=
  ⟨le_setTolerance hr, fun ht ↦ (hasTolerantPartition_setTolerance hr h0).mono_right ht⟩

/-- If `X` admits no `0`-tolerant `r`-partition, then `setTolerance X r = 0`. -/
lemma setTolerance_eq_zero_of_not_hasTolerantPartition_zero {X : Finset E}
    (h0 : ¬ HasTolerantPartition X r 0) : setTolerance X r = 0 := by
  have hemp : {t : ℕ | HasTolerantPartition X r t} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ht ↦ h0 (ht.mono_right (Nat.zero_le t))
  rw [setTolerance_def, hemp, csSup_empty]
  rfl

/-- If `0 < setTolerance X r`, then `X` admits a `0`-tolerant `r`-partition. -/
lemma hasTolerantPartition_zero_of_setTolerance_pos {X : Finset E}
    (hpos : 0 < setTolerance X r) : HasTolerantPartition X r 0 := by
  by_contra h0
  rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h0] at hpos
  exact lt_irrefl 0 hpos

/-- At `r = 0`, `setTolerance X 0 = 0` for every finite set `X`. -/
@[simp, grind =]
lemma setTolerance_zero_right (X : Finset E) : setTolerance X 0 = 0 := by
  by_cases hX : X = ∅
  · subst hX
    have huniv : {t : ℕ | HasTolerantPartition (∅ : Finset E) 0 t} = Set.univ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp,
        fun _ _ _ ↦ ⟨0, Set.mem_iInter.mpr fun i ↦ i.elim0⟩⟩
    rw [setTolerance_def, huniv, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  · refine setTolerance_eq_zero_of_not_hasTolerantPartition_zero ?_
    rintro ⟨A, _, hcov, _⟩
    apply hX
    ext x
    simpa [Finset.notMem_empty] using hcov x

/-- If `0 < r` and `HasTolerantPartition X r 0`, then `setTolerance X r < X.card / r`. -/
lemma setTolerance_lt_div {X : Finset E} (hr : 0 < r) (h0 : HasTolerantPartition X r 0) :
    setTolerance X r < X.card / r :=
  (hasTolerantPartition_setTolerance hr h0).lt_card_div hr

/-- Quotient upper bound: for every finite set `X : Finset E` and `r : ℕ`,
`setTolerance X r ≤ X.card / r`. -/
theorem setTolerance_le_div (X : Finset E) (r : ℕ) : setTolerance X r ≤ X.card / r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · by_cases h0 : HasTolerantPartition X r 0
    · exact (setTolerance_lt_div hr h0).le
    · rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h0]
      exact Nat.zero_le _

/-- Set-inclusion monotonicity of `setTolerance`. -/
theorem setTolerance_mono {X₁ X₂ : Finset E} (hsub : X₁ ⊆ X₂) (r : ℕ) :
    setTolerance X₁ r ≤ setTolerance X₂ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · by_cases h0 : HasTolerantPartition X₁ r 0
    · exact le_setTolerance hr ((hasTolerantPartition_setTolerance hr h0).mono_left hr hsub)
    · rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h0]
      exact Nat.zero_le _

/-- Part-merging antitonicity of `setTolerance`: if `1 ≤ r ≤ r'`, then
`setTolerance X r' ≤ setTolerance X r`. -/
theorem setTolerance_anti_right (X : Finset E) (hr : 1 ≤ r) (hrr' : r ≤ r') :
    setTolerance X r' ≤ setTolerance X r := by
  have hr'_pos : 0 < r' := by omega
  by_cases h0 : HasTolerantPartition X r' 0
  · exact le_setTolerance hr ((hasTolerantPartition_setTolerance hr'_pos h0).mono_part hr hrr')
  · rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h0]
    exact Nat.zero_le _

/-- Postcomposing an indexed `t`-tolerant `r`-partition with a real affine equivalence
`e : E ≃ᵃ[ℝ] F`. -/
lemma HasIndexedTolerantPartition.comp_affineEquiv {I : Type*} (e : E ≃ᵃ[ℝ] F) {f : I → E}
    (h : HasIndexedTolerantPartition f r t) :
    HasIndexedTolerantPartition (e ∘ f) r t := by
  rcases h with ⟨P, hdisj, hcov, htol⟩
  refine ⟨P, hdisj, hcov, fun J hJ ↦ ?_⟩
  obtain ⟨z, hz⟩ := htol J hJ
  refine ⟨e z, Set.mem_iInter.mpr fun k ↦ ?_⟩
  have himg : (e ∘ f) '' ((P k : Set I) \ (J : Set I)) =
      e.toAffineMap '' (f '' ((P k : Set I) \ (J : Set I))) := by
    rw [Set.image_comp]
    rfl
  rw [himg, ← e.toAffineMap.image_convexHull]
  exact ⟨z, Set.mem_iInter.mp hz k, rfl⟩

/-- Invariance of `HasIndexedTolerantPartition` under postcomposition with a real affine
equivalence `e : E ≃ᵃ[ℝ] F`. -/
@[simp, grind =]
theorem hasIndexedTolerantPartition_comp_affineEquiv_iff {I : Type*} (e : E ≃ᵃ[ℝ] F) (f : I → E)
    {r t : ℕ} :
    HasIndexedTolerantPartition (e ∘ f) r t ↔ HasIndexedTolerantPartition f r t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_affineEquiv e⟩
  have hback := h.comp_affineEquiv e.symm
  have hid : e.symm ∘ (e ∘ f) = f := by
    ext i
    simp
  rwa [hid] at hback

/-- Pushing a `t`-tolerant `r`-partition of `X : Finset E` forward along a real affine equivalence
`e : E ≃ᵃ[ℝ] F`. -/
lemma HasTolerantPartition.map_affineEquiv (e : E ≃ᵃ[ℝ] F) {X : Finset E}
    (h : HasTolerantPartition X r t) :
    HasTolerantPartition (X.map e.toEquiv.toEmbedding) r t := by
  rcases h with ⟨A, hdisj, hcov, htol⟩
  refine ⟨fun i ↦ (A i).map e.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne
    exact (Finset.disjoint_map e.toEquiv.toEmbedding).mpr (hdisj hne)
  · intro y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hxX, rfl⟩
      obtain ⟨i, hxA⟩ := (hcov x).mp hxX
      exact ⟨i, x, hxA, rfl⟩
    · rintro ⟨i, x, hxA, rfl⟩
      exact ⟨x, (hcov x).mpr ⟨i, hxA⟩, rfl⟩
  · intro Y hY hYcard
    let Y₀ : Finset E := Y.map e.symm.toEquiv.toEmbedding
    have hY₀_sub : Y₀ ⊆ X := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hyY, rfl⟩
      rcases Finset.mem_map.mp (hY hyY) with ⟨z, hzX, rfl⟩
      simpa using hzX
    have hY₀_card : Y₀.card ≤ t := by simpa [Y₀] using hYcard
    obtain ⟨z, hz⟩ := htol Y₀ hY₀_sub hY₀_card
    refine ⟨e z, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hset : (((A i).map e.toEquiv.toEmbedding : Finset F) : Set F) \ (Y : Set F) =
        e.toAffineMap '' ((A i : Set E) \ (Y₀ : Set E)) := by
      ext y
      simp only [Y₀, Set.mem_sdiff, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
        Set.mem_image, AffineEquiv.coe_toAffineMap]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, hyY⟩
        exact ⟨x, ⟨hxA, fun ⟨w, hwY, hew⟩ ↦ hyY (by
          have hxw : e x = w := by simpa using congr_arg e hew.symm
          exact hxw ▸ hwY)⟩, rfl⟩
      · rintro ⟨x, ⟨hxA, hxY₀⟩, rfl⟩
        exact ⟨⟨x, hxA, rfl⟩, fun heY ↦ hxY₀ ⟨e x, heY, by simp⟩⟩
    rw [hset, ← e.toAffineMap.image_convexHull]
    exact ⟨z, Set.mem_iInter.mp hz i, rfl⟩

/-- Invariance of `HasTolerantPartition` under mapping by a real affine equivalence
`e : E ≃ᵃ[ℝ] F`. -/
@[simp, grind =]
theorem hasTolerantPartition_map_affineEquiv_iff (e : E ≃ᵃ[ℝ] F) (X : Finset E) {r t : ℕ} :
    HasTolerantPartition (X.map e.toEquiv.toEmbedding) r t ↔ HasTolerantPartition X r t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_affineEquiv e⟩
  have hback := h.map_affineEquiv e.symm
  have hmap : (X.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = X := by
    ext x
    simp
  rwa [hmap] at hback

/-- Invariance of `setTolerance` under a real affine equivalence `e : E ≃ᵃ[ℝ] F`. -/
@[simp, grind =]
theorem setTolerance_map_affineEquiv (e : E ≃ᵃ[ℝ] F) (X : Finset E) (r : ℕ) :
    setTolerance (X.map e.toEquiv.toEmbedding) r = setTolerance X r := by
  simp only [setTolerance_def, hasTolerantPartition_map_affineEquiv_iff]

/-- Partwise disjoint union of a `t₁`-tolerant `r`-partition of `X₁` and a `t₂`-tolerant
`r`-partition of `X₂` has tolerance `t₁ + t₂ + 1`. -/
lemma IsTolerantPartition.disjUnion {X₁ X₂ : Finset E} {A₁ A₂ : Fin r → Finset E}
    (hdisj : Disjoint X₁ X₂) (h₁ : IsTolerantPartition X₁ A₁ t₁)
    (h₂ : IsTolerantPartition X₂ A₂ t₂) :
    IsTolerantPartition (X₁.disjUnion X₂ hdisj)
      (fun i ↦ (A₁ i).disjUnion (A₂ i) (hdisj.mono (h₁.subset i) (h₂.subset i)))
      (t₁ + t₂ + 1) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    dsimp [Function.onFun]
    rw [Finset.disjUnion_eq_union, Finset.disjUnion_eq_union]
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
          ⟨h₁.pairwise_disjoint hij, hdisj.mono (h₁.subset i) (h₂.subset j)⟩,
        Finset.disjoint_union_right.mpr
          ⟨hdisj.symm.mono (h₂.subset i) (h₁.subset j), h₂.pairwise_disjoint hij⟩⟩
  · intro x
    simp only [Finset.mem_disjUnion, h₁.mem_iff_exists, h₂.mem_iff_exists]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ ⟨i, Or.inl hi⟩) (fun ⟨i, hi⟩ ↦ ⟨i, Or.inr hi⟩),
      fun ⟨i, hi⟩ ↦ hi.imp (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨i, h⟩)⟩
  · intro Y hY hcard
    have hY' : Y ⊆ X₁ ∪ X₂ := by simpa [Finset.disjUnion_eq_union] using hY
    have hY_eq : Y = (Y ∩ X₁) ∪ (Y ∩ X₂) := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hY']
    have hY_disj : Disjoint (Y ∩ X₁) (Y ∩ X₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_sum : Y.card = (Y ∩ X₁).card + (Y ∩ X₂).card := by
      conv_lhs => rw [hY_eq]
      exact Finset.card_union_of_disjoint hY_disj
    have hor : (Y ∩ X₁).card ≤ t₁ ∨ (Y ∩ X₂).card ≤ t₂ := by omega
    rcases hor with hle1 | hle2
    · obtain ⟨z, hz⟩ := h₁.inter_convexHull_sdiff_nonempty Finset.inter_subset_right hle1
      refine ⟨z, Set.mem_iInter.mpr fun i ↦ convexHull_mono ?_ (Set.mem_iInter.mp hz i)⟩
      intro x hx
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_disjUnion, Finset.mem_inter,
        not_and] at hx ⊢
      exact ⟨Or.inl hx.1, fun hxY ↦ hx.2 hxY (h₁.subset i hx.1)⟩
    · obtain ⟨z, hz⟩ := h₂.inter_convexHull_sdiff_nonempty Finset.inter_subset_right hle2
      refine ⟨z, Set.mem_iInter.mpr fun i ↦ convexHull_mono ?_ (Set.mem_iInter.mp hz i)⟩
      intro x hx
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_disjUnion, Finset.mem_inter,
        not_and] at hx ⊢
      exact ⟨Or.inr hx.1, fun hxY ↦ hx.2 hxY (h₂.subset i hx.1)⟩

/-- Disjoint finite sets with tolerances `t₁` and `t₂` have disjoint-union tolerance at least
`t₁ + t₂ + 1`. -/
lemma HasTolerantPartition.disjUnion {X₁ X₂ : Finset E} (hdisj : Disjoint X₁ X₂)
    (h₁ : HasTolerantPartition X₁ r t₁) (h₂ : HasTolerantPartition X₂ r t₂) :
    HasTolerantPartition (X₁.disjUnion X₂ hdisj) r (t₁ + t₂ + 1) :=
  let ⟨_, hA₁⟩ := h₁
  let ⟨_, hA₂⟩ := h₂
  ⟨_, hA₁.disjUnion hdisj hA₂⟩

/-- Strict superadditivity on `Finset.disjUnion` when `0 < r` and both `X₁, X₂` admit `0`-tolerant
`r`-partitions. -/
lemma setTolerance_disjUnion_ge_add_one {X₁ X₂ : Finset E} (hr : 0 < r) (hdisj : Disjoint X₁ X₂)
    (h₁ : HasTolerantPartition X₁ r 0) (h₂ : HasTolerantPartition X₂ r 0) :
    setTolerance X₁ r + setTolerance X₂ r + 1 ≤ setTolerance (X₁.disjUnion X₂ hdisj) r :=
  le_setTolerance hr
    ((hasTolerantPartition_setTolerance hr h₁).disjUnion hdisj
      (hasTolerantPartition_setTolerance hr h₂))

/-- Superadditivity of `setTolerance` on `Finset.disjUnion`. -/
theorem setTolerance_disjUnion_ge {X₁ X₂ : Finset E} (hdisj : Disjoint X₁ X₂) (r : ℕ) :
    setTolerance X₁ r + setTolerance X₂ r ≤ setTolerance (X₁.disjUnion X₂ hdisj) r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · by_cases h₁ : HasTolerantPartition X₁ r 0
    · by_cases h₂ : HasTolerantPartition X₂ r 0
      · exact (Nat.le_succ _).trans (setTolerance_disjUnion_ge_add_one hr hdisj h₁ h₂)
      · rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h₂, add_zero]
        exact setTolerance_mono (fun _ hx ↦ Finset.mem_disjUnion.mpr (Or.inl hx)) r
    · rw [setTolerance_eq_zero_of_not_hasTolerantPartition_zero h₁, zero_add]
      exact setTolerance_mono (fun _ hx ↦ Finset.mem_disjUnion.mpr (Or.inr hx)) r

/-- Partwise union of tolerant partitions on disjoint finite sets `X₁` and `X₂`. -/
lemma IsTolerantPartition.union [DecidableEq E] {X₁ X₂ : Finset E} {A₁ A₂ : Fin r → Finset E}
    (hdisj : Disjoint X₁ X₂) (h₁ : IsTolerantPartition X₁ A₁ t₁)
    (h₂ : IsTolerantPartition X₂ A₂ t₂) :
    IsTolerantPartition (X₁ ∪ X₂) (fun i ↦ A₁ i ∪ A₂ i) (t₁ + t₂ + 1) := by
  simpa [Finset.disjUnion_eq_union] using h₁.disjUnion hdisj h₂

/-- Union of disjoint finite sets with tolerances `t₁` and `t₂` admits tolerance `t₁ + t₂ + 1`. -/
lemma HasTolerantPartition.union [DecidableEq E] {X₁ X₂ : Finset E} (hdisj : Disjoint X₁ X₂)
    (h₁ : HasTolerantPartition X₁ r t₁) (h₂ : HasTolerantPartition X₂ r t₂) :
    HasTolerantPartition (X₁ ∪ X₂) r (t₁ + t₂ + 1) := by
  simpa [Finset.disjUnion_eq_union] using h₁.disjUnion hdisj h₂

/-- When `0 < r` and both disjoint finite sets `X₁, X₂` admit `0`-tolerant `r`-partitions,
`setTolerance X₁ r + setTolerance X₂ r + 1 ≤ setTolerance (X₁ ∪ X₂) r`. -/
theorem setTolerance_union_ge_add_one [DecidableEq E] {X₁ X₂ : Finset E} (hr : 0 < r)
    (hdisj : Disjoint X₁ X₂) (h₁ : HasTolerantPartition X₁ r 0)
    (h₂ : HasTolerantPartition X₂ r 0) :
    setTolerance X₁ r + setTolerance X₂ r + 1 ≤ setTolerance (X₁ ∪ X₂) r := by
  simpa [Finset.disjUnion_eq_union] using setTolerance_disjUnion_ge_add_one hr hdisj h₁ h₂

/-- Superadditivity of set tolerance on disjoint unions:
`setTolerance X₁ r + setTolerance X₂ r ≤ setTolerance (X₁ ∪ X₂) r`. -/
theorem setTolerance_union_ge [DecidableEq E] {X₁ X₂ : Finset E} (hdisj : Disjoint X₁ X₂)
    (r : ℕ) : setTolerance X₁ r + setTolerance X₂ r ≤ setTolerance (X₁ ∪ X₂) r := by
  simpa [Finset.disjUnion_eq_union] using setTolerance_disjUnion_ge hdisj r

end SetToleranceAndAffineInvariance


section ExtremalTolerance

variable {n d r r' t t₁ t₂ : ℕ}

/-- Minimum tolerance `t(n, d, r)` over all `n`-element finite subsets of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def minTolerance (n d r : ℕ) : ℕ :=
  sInf {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)}

/-- Definitional unfolding of `Convex.minTolerance`. -/
lemma minTolerance_def (n d r : ℕ) :
    minTolerance n d r =
      sInf {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)} :=
  rfl

/-- Maximum tolerance `T(n, d, r)` over all `n`-element finite subsets of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def maxTolerance (n d r : ℕ) : ℕ :=
  sSup {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)}

/-- Definitional unfolding of `Convex.maxTolerance`. -/
lemma maxTolerance_def (n d r : ℕ) :
    maxTolerance n d r =
      sSup {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)} :=
  rfl

/-- The tolerated Tverberg number `N(d, t, r)` on `EuclideanSpace ℝ (Fin d)`, defined as the
smallest `N : ℕ` such that every finite subset `X` with `N ≤ X.card` admits a `t`-tolerant
`r`-partition. -/
noncomputable def toleratedTverbergNumber (d t r : ℕ) : ℕ :=
  sInf {N : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin d)), N ≤ X.card → HasTolerantPartition X r t}

/-- Definitional unfolding of `Convex.toleratedTverbergNumber`. -/
lemma toleratedTverbergNumber_def (d t r : ℕ) :
    toleratedTverbergNumber d t r =
      sInf {N : ℕ | ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
        N ≤ X.card → HasTolerantPartition X r t} :=
  rfl

private lemma exists_finset_card_eq_euclid (n : ℕ) (hd : 1 ≤ d) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)), X.card = n :=
  ⟨PaperLib.EuclideanSpace.momentCurveFinset d n,
    PaperLib.EuclideanSpace.card_momentCurveFinset hd n⟩

private lemma exists_superset_card_eq_euclid {X₁ : Finset (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hn : X₁.card ≤ n) :
    ∃ X₂ : Finset (EuclideanSpace ℝ (Fin d)), X₁ ⊆ X₂ ∧ X₂.card = n := by
  classical
  let U := PaperLib.EuclideanSpace.momentCurveFinset d (n + X₁.card) \ X₁
  have hU_card : n - X₁.card ≤ U.card := by
    have hle := Finset.le_card_sdiff X₁
      (PaperLib.EuclideanSpace.momentCurveFinset d (n + X₁.card))
    rw [PaperLib.EuclideanSpace.card_momentCurveFinset hd, Nat.add_sub_cancel] at hle
    exact (Nat.sub_le n X₁.card).trans hle
  obtain ⟨D, hDU, hD_card⟩ := Finset.exists_subset_card_eq hU_card
  refine ⟨X₁ ∪ D, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hDU), hD_card]
  omega

private lemma bddAbove_setTolerance_card_eq (n d r : ℕ) :
    BddAbove {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)} :=
  ⟨n / r, by rintro _ ⟨X, rfl, rfl⟩; exact setTolerance_le_div X r⟩

/-- For every `n`-element subset `X` of `EuclideanSpace ℝ (Fin d)`,
`minTolerance n d r ≤ setTolerance X r`. -/
theorem minTolerance_le_setTolerance {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.card = n) (r : ℕ) :
    minTolerance n d r ≤ setTolerance X r :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- For every `n`-element subset `X` of `EuclideanSpace ℝ (Fin d)`,
`setTolerance X r ≤ maxTolerance n d r`. -/
theorem setTolerance_le_maxTolerance {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : X.card = n) (r : ℕ) :
    setTolerance X r ≤ maxTolerance n d r :=
  le_csSup (bddAbove_setTolerance_card_eq n d r) ⟨X, hX, rfl⟩

/-- Quotient upper bound on `maxTolerance`: `maxTolerance n d r ≤ n / r`. -/
theorem maxTolerance_le_div (n d r : ℕ) : maxTolerance n d r ≤ n / r := by
  rw [maxTolerance_def]
  by_cases hne :
      {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)}.Nonempty
  · exact csSup_le hne (by rintro _ ⟨X, rfl, rfl⟩; exact setTolerance_le_div X r)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- For `1 ≤ d`, some `n`-element subset of `EuclideanSpace ℝ (Fin d)` attains
`minTolerance n d r`. -/
theorem exists_setTolerance_eq_minTolerance (n : ℕ) (hd : 1 ≤ d) (r : ℕ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = n ∧ setTolerance X r = minTolerance n d r := by
  obtain ⟨X₀, hX₀⟩ := exists_finset_card_eq_euclid n hd
  rcases Nat.sInf_mem
      (s := {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)})
      ⟨setTolerance X₀ r, X₀, hX₀, rfl⟩ with ⟨X, hX, htol⟩
  exact ⟨X, hX, htol⟩

/-- For `1 ≤ d`, some `n`-element subset of `EuclideanSpace ℝ (Fin d)` attains
`maxTolerance n d r`. -/
theorem exists_setTolerance_eq_maxTolerance (n : ℕ) (hd : 1 ≤ d) (r : ℕ) :
    ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
      X.card = n ∧ setTolerance X r = maxTolerance n d r := by
  obtain ⟨X₀, hX₀⟩ := exists_finset_card_eq_euclid n hd
  rcases Nat.sSup_mem
      (s := {setTolerance X r | (X : Finset (EuclideanSpace ℝ (Fin d))) (_ : X.card = n)})
      ⟨setTolerance X₀ r, X₀, hX₀, rfl⟩ (bddAbove_setTolerance_card_eq n d r) with ⟨X, hX, htol⟩
  exact ⟨X, hX, htol⟩

/-- For `1 ≤ d`, `minTolerance n d r ≤ maxTolerance n d r`. -/
theorem minTolerance_le_maxTolerance (n : ℕ) (hd : 1 ≤ d) (r : ℕ) :
    minTolerance n d r ≤ maxTolerance n d r := by
  obtain ⟨X, hX, _⟩ := exists_setTolerance_eq_minTolerance n hd r
  exact (minTolerance_le_setTolerance hX r).trans (setTolerance_le_maxTolerance hX r)

/-- Monotonicity of `minTolerance` in `n` when `1 ≤ d`. -/
theorem minTolerance_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hd : 1 ≤ d) (r : ℕ) :
    minTolerance n₁ d r ≤ minTolerance n₂ d r := by
  obtain ⟨X₂, hX₂, htol₂⟩ := exists_setTolerance_eq_minTolerance n₂ hd r
  obtain ⟨X₁, hsub, hX₁⟩ := Finset.exists_subset_card_eq (hX₂.ge.trans' hn)
  calc minTolerance n₁ d r ≤ setTolerance X₁ r := minTolerance_le_setTolerance hX₁ r
    _ ≤ setTolerance X₂ r := setTolerance_mono hsub r
    _ = minTolerance n₂ d r := htol₂

/-- Monotonicity of `maxTolerance` in `n` when `1 ≤ d`. -/
theorem maxTolerance_mono {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hd : 1 ≤ d) (r : ℕ) :
    maxTolerance n₁ d r ≤ maxTolerance n₂ d r := by
  obtain ⟨X₁, hX₁, htol₁⟩ := exists_setTolerance_eq_maxTolerance n₁ hd r
  obtain ⟨X₂, hsub, hX₂⟩ := exists_superset_card_eq_euclid hd (hX₁.le.trans hn)
  calc maxTolerance n₁ d r = setTolerance X₁ r := htol₁.symm
    _ ≤ setTolerance X₂ r := setTolerance_mono hsub r
    _ ≤ maxTolerance n₂ d r := setTolerance_le_maxTolerance hX₂ r

/-- Part-merging antitonicity of `minTolerance` in `r` when `1 ≤ d` and `1 ≤ r ≤ r'`. -/
theorem minTolerance_anti_right (n : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hrr' : r ≤ r') :
    minTolerance n d r' ≤ minTolerance n d r := by
  obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_minTolerance n hd r
  calc minTolerance n d r' ≤ setTolerance X r' := minTolerance_le_setTolerance hX r'
    _ ≤ setTolerance X r := setTolerance_anti_right X hr hrr'
    _ = minTolerance n d r := htol

/-- Part-merging antitonicity of `maxTolerance` in `r` when `1 ≤ d` and `1 ≤ r ≤ r'`. -/
theorem maxTolerance_anti_right (n : ℕ) (hd : 1 ≤ d) (hr : 1 ≤ r) (hrr' : r ≤ r') :
    maxTolerance n d r' ≤ maxTolerance n d r := by
  obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_maxTolerance n hd r'
  calc maxTolerance n d r' = setTolerance X r' := htol.symm
    _ ≤ setTolerance X r := setTolerance_anti_right X hr hrr'
    _ ≤ maxTolerance n d r := setTolerance_le_maxTolerance hX r

/-- Any valid universal threshold `M` bounds `toleratedTverbergNumber d t r`. -/
lemma toleratedTverbergNumber_le_of_forall {M : ℕ}
    (hM : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), M ≤ X.card → HasTolerantPartition X r t) :
    toleratedTverbergNumber d t r ≤ M :=
  Nat.sInf_le hM

/-- When a valid threshold `M` exists, `toleratedTverbergNumber d t r` itself is a valid
threshold. -/
lemma toleratedTverbergNumber_spec {M : ℕ}
    (hM : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), M ≤ X.card → HasTolerantPartition X r t)
    {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : toleratedTverbergNumber d t r ≤ X.card) :
    HasTolerantPartition X r t :=
  Nat.sInf_mem
    (s := {N : ℕ | ∀ Y : Finset (EuclideanSpace ℝ (Fin d)),
      N ≤ Y.card → HasTolerantPartition Y r t})
    ⟨M, hM⟩ X hX

/-- For `0 < r`, universal `t`-tolerant `r`-partitionability for `n ≤ X.card` is equivalent to
universal `t`-tolerant `r`-partitionability for `X.card = n`. -/
lemma forall_card_ge_hasTolerantPartition_iff_forall_card_eq (hr : 0 < r) :
    (∀ X : Finset (EuclideanSpace ℝ (Fin d)), n ≤ X.card → HasTolerantPartition X r t) ↔
      (∀ X : Finset (EuclideanSpace ℝ (Fin d)), X.card = n → HasTolerantPartition X r t) := by
  refine ⟨fun h X hX ↦ h X hX.ge, fun h X hX ↦ ?_⟩
  obtain ⟨X', hsub, hX'⟩ := Finset.exists_subset_card_eq hX
  exact (h X' hX').mono_left hr hsub

/-- When `1 ≤ d`, `0 < r`, and `0 < t`, every `n`-element set in `EuclideanSpace ℝ (Fin d)` admits
a `t`-tolerant `r`-partition if and only if `t ≤ minTolerance n d r`. -/
lemma forall_card_eq_hasTolerantPartition_iff_le_minTolerance (hd : 1 ≤ d) (hr : 0 < r)
    (ht : 0 < t) :
    (∀ X : Finset (EuclideanSpace ℝ (Fin d)), X.card = n → HasTolerantPartition X r t) ↔
      t ≤ minTolerance n d r := by
  refine ⟨fun h ↦ ?_, fun hle X hX ↦ ?_⟩
  · obtain ⟨X, hX, htol⟩ := exists_setTolerance_eq_minTolerance n hd r
    exact htol ▸ le_setTolerance hr (h X hX)
  · have htol : t ≤ setTolerance X r := hle.trans (minTolerance_le_setTolerance hX r)
    exact (hasTolerantPartition_iff_le_setTolerance hr
      (hasTolerantPartition_zero_of_setTolerance_pos (lt_of_lt_of_le ht htol))).mpr htol

/-- Conditional monotonicity of `toleratedTverbergNumber` in both `t` and `r` whenever a threshold
`M` exists for `(d, t₂, r')`. -/
lemma toleratedTverbergNumber_mono_of_exists (hr : 1 ≤ r) (hrr' : r ≤ r') (ht : t₁ ≤ t₂) {M : ℕ}
    (hM : ∀ X : Finset (EuclideanSpace ℝ (Fin d)), M ≤ X.card → HasTolerantPartition X r' t₂) :
    toleratedTverbergNumber d t₁ r ≤ toleratedTverbergNumber d t₂ r' :=
  toleratedTverbergNumber_le_of_forall fun _ hX ↦
    ((toleratedTverbergNumber_spec hM hX).mono_right ht).mono_part hr hrr'

end ExtremalTolerance

end Convex
