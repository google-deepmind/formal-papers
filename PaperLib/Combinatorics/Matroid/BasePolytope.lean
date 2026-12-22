/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology

import Mathlib.Analysis.Convex.Combination

/-!
# Matroid Base Polytopes, Direct Sums, and Graph 1-Sums

This module develops the theory of matroid base polytopes `Matroid.basePolytope` directly on
Mathlib's `Matroid α`, together with structural decompositions under matroid direct sums,
loops/coloops, embeddings/isomorphisms, and graph disjoint unions and 1-sums.

## Main declarations

* **Matroid base polytope**: `Matroid.basePolytope`, `Matroid.basePolytope_def`,
  `Matroid.indicator_mem_basePolytope`, `Matroid.convex_basePolytope`,
  `Matroid.basePolytope_nonempty`, `Matroid.mem_basePolytope_bounds`,
  `Matroid.isCompact_basePolytope`, `Matroid.isBounded_basePolytope`,
  `Matroid.sum_eq_rank_of_mem_basePolytope`, `Matroid.sum_subset_le_rk_of_mem_basePolytope`,
  `Matroid.basePolytope_subset_of_relax`.
* **Structural decompositions**: `Matroid.basePolytope_sum`, `Matroid.basePolytope_disjointSum`,
  `Matroid.basePolytope_disjointSum_eq_sum`, `Matroid.basePolytope_of_isLoop`,
  `Matroid.basePolytope_of_isColoop`, `Matroid.basePolytope_mapEmbedding`,
  `Matroid.basePolytope_mapEquiv`.
* **Graph disjoint unions & 1-sums**: `Graph.glueGraph`, `Graph.disjointUnion`,
  `Graph.cycleMatroid_disjointUnion`, `Graph.oneSumSetoid`, `Graph.oneSum`,
  `Graph.cycleMatroid_oneSum`, `Graph.basePolytope_cycleMatroid_disjointUnion`,
  `Graph.basePolytope_cycleMatroid_oneSum`.
* **Witness**: `Matroid.unif_one_two_basePolytope_witnesses`.

## References

* Xiangying Chen, *An axiomatization of matroids and oriented matroids as conditional
  independence models*, arXiv:2303.06668 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function
open scoped Graph

namespace Matroid

/-! ### 1. Matroid Base Polytope: Definition and Basic Properties -/

section BasePolytopeBasic

variable {α : Type*} {M : Matroid α} {B H : Set α} {x : α → ℝ} {e : α}

/-- The *matroid base polytope* `M.basePolytope` of a matroid `M : Matroid α`, defined as the real
convex hull of the indicator vectors `Set.indicator B (1 : α → ℝ)` of all bases `B` of `M`. -/
noncomputable def basePolytope (M : Matroid α) : Set (α → ℝ) :=
  convexHull ℝ ((fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B})

/-- Unfolded definition of `Matroid.basePolytope`. -/
lemma basePolytope_def (M : Matroid α) :
    M.basePolytope =
      convexHull ℝ ((fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B}) := rfl

/-- The indicator vector of every base of `M` belongs to `M.basePolytope`. -/
lemma indicator_mem_basePolytope (hB : M.IsBase B) :
    Set.indicator B (1 : α → ℝ) ∈ M.basePolytope :=
  subset_convexHull ℝ _ ⟨B, hB, rfl⟩

/-- The matroid base polytope `M.basePolytope` is convex over `ℝ`. -/
lemma convex_basePolytope (M : Matroid α) : Convex ℝ M.basePolytope :=
  convex_convexHull ℝ _

/-- Every matroid base polytope is unconditionally nonempty. -/
lemma basePolytope_nonempty (M : Matroid α) : M.basePolytope.Nonempty :=
  let ⟨B, hB⟩ := M.exists_isBase
  ⟨Set.indicator B (1 : α → ℝ), indicator_mem_basePolytope hB⟩

/-- Convex hull induction principle for `M.basePolytope`: any convex predicate holding on all base
indicator vectors of `M` holds throughout `M.basePolytope`. -/
lemma basePolytope_mem_of_convex (P : (α → ℝ) → Prop)
    (hB : ∀ B, M.IsBase B → P (Set.indicator B (1 : α → ℝ)))
    (hC : Convex ℝ {y : α → ℝ | P y}) (hx : x ∈ M.basePolytope) : P x :=
  (convexHull_min (by rintro _ ⟨B, h, rfl⟩; exact hB B h) hC) hx

/-- Linear upper bound principle for `M.basePolytope`: if a linear functional `f` is bounded above
by `c` on all base indicator vectors of `M`, then `f x ≤ c` for every `x ∈ M.basePolytope`. -/
lemma basePolytope_linear_le (f : (α → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hB : ∀ B, M.IsBase B → f (Set.indicator B (1 : α → ℝ)) ≤ c) (hx : x ∈ M.basePolytope) :
    f x ≤ c :=
  basePolytope_mem_of_convex (fun y ↦ f y ≤ c) hB (fun y hy z hz a b ha hb hab ↦ by
    change f (a • y + b • z) ≤ c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hy' : f y ≤ c := hy; have hz' : f z ≤ c := hz
    have h1 := mul_le_mul_of_nonneg_left hy' ha; have h2 := mul_le_mul_of_nonneg_left hz' hb
    linarith [show a * c + b * c = c by rw [← add_mul, hab, one_mul]]) hx

/-- Linear equality principle for `M.basePolytope`: if a linear functional `f` takes the constant
value `c` on all base indicator vectors of `M`, then `f x = c` for every `x ∈ M.basePolytope`. -/
lemma basePolytope_linear_eq (f : (α → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hB : ∀ B, M.IsBase B → f (Set.indicator B (1 : α → ℝ)) = c) (hx : x ∈ M.basePolytope) :
    f x = c :=
  le_antisymm (basePolytope_linear_le f c (fun B h ↦ (hB B h).le) hx)
    (by simpa using basePolytope_linear_le (-f) (-c) (fun B h ↦ by simp [hB B h]) hx)

private def finsetSumLM (S : Finset α) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun y := ∑ e ∈ S, y e
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a y := by simp [Finset.mul_sum]

/-- Every coordinate of a point in `M.basePolytope` is nonnegative. -/
lemma mem_basePolytope_nonneg (hx : x ∈ M.basePolytope) (e : α) : 0 ≤ x e := by
  simpa using basePolytope_linear_le (-LinearMap.proj (R := ℝ) e) 0 (fun B _ ↦ by
    change -(Set.indicator B (1 : α → ℝ) e) ≤ 0
    by_cases he : e ∈ B <;> simp [Set.indicator, he]) hx

/-- Every coordinate of a point in `M.basePolytope` is at most `1`. -/
lemma mem_basePolytope_le_one (hx : x ∈ M.basePolytope) (e : α) : x e ≤ 1 :=
  basePolytope_linear_le (LinearMap.proj (R := ℝ) e) 1 (fun B _ ↦ by
    change Set.indicator B (1 : α → ℝ) e ≤ 1
    by_cases he : e ∈ B <;> simp [Set.indicator, he]) hx

/-- Every point in `M.basePolytope` vanishes outside the ground set `M.E`. -/
lemma mem_basePolytope_eq_zero_of_notMem (hx : x ∈ M.basePolytope) (he : e ∉ M.E) : x e = 0 :=
  basePolytope_linear_eq (LinearMap.proj (R := ℝ) e) 0 (fun B hB ↦ by
    change Set.indicator B (1 : α → ℝ) e = 0
    simp [Set.indicator, show e ∉ B from fun h ↦ he (hB.subset_ground h)]) hx

/-- Coordinate bounds and support property of `M.basePolytope`: every `x ∈ M.basePolytope` lies in
`[0, 1]^α` and vanishes outside `M.E`. -/
theorem mem_basePolytope_bounds (hx : x ∈ M.basePolytope) :
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ e ∉ M.E, x e = 0 :=
  ⟨fun e ↦ ⟨mem_basePolytope_nonneg hx e, mem_basePolytope_le_one hx e⟩,
    fun _ he ↦ mem_basePolytope_eq_zero_of_notMem hx he⟩

/-- On a finite ambient type, `M.basePolytope` is compact. -/
theorem isCompact_basePolytope [Finite α] (M : Matroid α) : IsCompact M.basePolytope :=
  (Set.toFinite _).isCompact_convexHull ℝ

/-- Every matroid base polytope is unconditionally bounded in `α → ℝ`. -/
theorem isBounded_basePolytope (M : Matroid α) : Bornology.IsBounded M.basePolytope :=
  (Bornology.isBounded_pi.mpr (Or.inr fun _ ↦ Metric.isBounded_Icc (0 : ℝ) 1)).subset
    fun _ hx e _ ↦ (mem_basePolytope_bounds hx).1 e

/-- The sum of the indicator vector of `B` over a finite set `S` equals `(B ∩ S).ncard`. -/
lemma sum_indicator_eq_ncard_inter {R : Type*} [Semiring R] (S : Finset α) (B : Set α) :
    ∑ e ∈ S, Set.indicator B (1 : α → R) e = ((B ∩ (S : Set α)).ncard : R) := by
  classical
  have hfin : (B ∩ (S : Set α)).Finite := S.finite_toSet.subset Set.inter_subset_right
  rw [show (∑ e ∈ S, Set.indicator B (1 : α → R) e) = ∑ e ∈ S.filter (fun e ↦ e ∈ B), (1 : R) by
    rw [← Finset.sum_subset (Finset.filter_subset (fun e ↦ e ∈ B) S)]
    · exact Finset.sum_congr rfl fun e he ↦ by simp [Set.indicator, (Finset.mem_filter.mp he).2]
    · exact fun e heS heF ↦ by
        simp [Set.indicator, show e ∉ B from fun h ↦ heF (Finset.mem_filter.mpr ⟨heS, h⟩)]]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [Set.ncard_eq_toFinset_card _ hfin]; congr 1; ext e; simp [and_comm]

/-- On a finite ambient type, the coordinate sum of every point in `M.basePolytope` equals
`M.rank`. -/
theorem sum_eq_rank_of_mem_basePolytope [Fintype α] (hx : x ∈ M.basePolytope) :
    ∑ e : α, x e = (M.rank : ℝ) :=
  basePolytope_linear_eq (finsetSumLM Finset.univ) (M.rank : ℝ) (fun B hB ↦ by
    change ∑ e : α, Set.indicator B (1 : α → ℝ) e = (M.rank : ℝ)
    rw [sum_indicator_eq_ncard_inter Finset.univ B]; simp [hB.ncard_eq_rank]) hx

/-- Every point `x ∈ M.basePolytope` satisfies the rank inequality `∑ e ∈ S, x e ≤ M.rk S` for
every finite subset `S : Finset α`. -/
theorem sum_subset_le_rk_of_mem_basePolytope (S : Finset α) (hx : x ∈ M.basePolytope) :
    ∑ e ∈ S, x e ≤ (M.rk (S : Set α) : ℝ) :=
  basePolytope_linear_le (finsetSumLM S) (M.rk (S : Set α) : ℝ) (fun B hB ↦ by
    change ∑ e ∈ S, Set.indicator B (1 : α → ℝ) e ≤ (M.rk (S : Set α) : ℝ)
    rw [sum_indicator_eq_ncard_inter S B, ← (hB.indep.subset Set.inter_subset_left).rk_eq_ncard]
    exact_mod_cast M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite S.finite_toSet)
      Set.inter_subset_right) hx

/-- Circuit–hyperplane relaxation enlarges the matroid base polytope: if `H` is a
circuit–hyperplane of `M`, then `M.basePolytope ⊆ (M.relax H).basePolytope`. -/
theorem basePolytope_subset_of_relax (hH : M.IsCircuitHyperplane H) :
    M.basePolytope ⊆ (M.relax H).basePolytope :=
  convexHull_mono (Set.image_mono fun _ hB ↦ hH.relax_isBase_of_isBase hB)

end BasePolytopeBasic

/-! ### 2. Direct Sums, Loops, Coloops, Embeddings, and Isomorphisms -/

section BasePolytopeDecompositions

variable {α β : Type*} {M N : Matroid α} {P : Matroid β} {x : α → ℝ} {e : α}

/-- **Embedding Characterization**: pushing `M` forward along an embedding `f : α ↪ β` embeds
`M.basePolytope` into `β → ℝ` supported on `Set.range f`. -/
theorem basePolytope_mapEmbedding (M : Matroid α) (f : α ↪ β) :
    (M.mapEmbedding f).basePolytope =
      {x : β → ℝ | (x ∘ f) ∈ M.basePolytope ∧ ∀ b ∉ Set.range f, x b = 0} := by
  classical
  let L : (α → ℝ) →ₗ[ℝ] (β → ℝ) :=
    { toFun := fun y b ↦ if h : ∃ a, f a = b then y h.choose else 0
      map_add' := fun _ _ ↦ by ext b; by_cases h : ∃ a, f a = b <;> simp [h]
      map_smul' := fun _ _ ↦ by ext b; by_cases h : ∃ a, f a = b <;> simp [h] }
  have hLf : ∀ (y : α → ℝ) (a : α), L y (f a) = y a := fun y a ↦ by
    have h : ∃ a', f a' = f a := ⟨a, rfl⟩
    change (if h' : ∃ a', f a' = f a then y h'.choose else 0) = y a
    simp only [h, ↓reduceDIte]; exact congr_arg y (f.injective h.choose_spec)
  have hL0 : ∀ (y : α → ℝ) {b : β}, b ∉ Set.range f → L y b = 0 := fun y b hb ↦ by
    have h : ¬ ∃ a, f a = b := hb
    change (if h' : ∃ a', f a' = b then y h'.choose else 0) = 0; simp [h]
  have hLind : ∀ B : Set α, L (Set.indicator B (1 : α → ℝ)) =
      Set.indicator (f '' B) (1 : β → ℝ) := fun B ↦ by
    ext b; by_cases h : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := h; rw [hLf]
      by_cases ha : a ∈ B <;> simp [Set.indicator, ha, f.injective.eq_iff]
    · rw [hL0 _ h]; simp [Set.indicator, show b ∉ f '' B from fun ⟨a, _, ha⟩ ↦ h ⟨a, ha⟩]
  have himg : (M.mapEmbedding f).basePolytope = L '' M.basePolytope := by
    rw [basePolytope_def, basePolytope_def,
      show L '' convexHull ℝ ((fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B}) =
        convexHull ℝ (L '' ((fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B}))
        from AffineMap.image_convexHull L.toAffineMap _]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨B', hB', rfl⟩; rw [Matroid.mapEmbedding_isBase_iff] at hB'
      exact ⟨Set.indicator (f ⁻¹' B') 1, ⟨f ⁻¹' B', hB'.1, rfl⟩,
        by rw [hLind, Set.image_preimage_eq_iff.mpr hB'.2]⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨f '' B, Matroid.mapEmbedding_isBase_iff.mpr
        ⟨by rwa [Set.preimage_image_eq _ f.injective], Set.image_subset_range f B⟩, (hLind B).symm⟩
  rw [himg]; ext x
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ ⟨by rw [← hEq]; convert hy using 1; ext a; exact hLf y a,
      fun b hb ↦ by rw [← hEq]; exact hL0 y hb⟩,
    fun ⟨hxf, hx0⟩ ↦ ⟨x ∘ f, hxf, by
      ext b; by_cases h : ∃ a, f a = b
      · obtain ⟨a, rfl⟩ := h; exact hLf (x ∘ f) a
      · rw [hL0 _ h, hx0 b h]⟩⟩

/-- **Isomorphism Invariance**: permuting the ambient type by `e : α ≃ β` acts on `M.basePolytope`
by coordinate reindexing `x ↦ x ∘ e.symm`. -/
theorem basePolytope_mapEquiv (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).basePolytope = (fun x : α → ℝ ↦ x ∘ e.symm) '' M.basePolytope := by
  rw [show M.mapEquiv e = M.mapEmbedding e.toEmbedding from rfl,
    basePolytope_mapEmbedding M e.toEmbedding]; ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
  exact ⟨fun ⟨hy, _⟩ ↦ ⟨y ∘ e, hy, by ext b; simp⟩,
    fun ⟨x, hx, hEq⟩ ↦ ⟨by rw [← hEq]; convert hx using 1; ext a; simp,
      fun b hb ↦ (hb ⟨e.symm b, by simp⟩).elim⟩⟩

/-- Membership characterization for the base polytope of `M.mapEquiv e`. -/
@[simp] lemma mem_basePolytope_mapEquiv_iff (M : Matroid α) (e : α ≃ β) (x : β → ℝ) :
    x ∈ (M.mapEquiv e).basePolytope ↔ (x ∘ e) ∈ M.basePolytope := by
  rw [basePolytope_mapEquiv]
  exact ⟨fun ⟨y, hy, hEq⟩ ↦ by rw [← hEq]; convert hy using 1; ext a; simp,
    fun hx ↦ ⟨x ∘ e, hx, by ext b; simp⟩⟩

/-- **Direct-Sum Product Characterization**: the base polytope of `M.sum P` on `α ⊕ β` consists
precisely of those `x : α ⊕ β → ℝ` whose left and right restrictions lie in `M.basePolytope` and
`P.basePolytope`. -/
theorem basePolytope_sum (M : Matroid α) (P : Matroid β) :
    (M.sum P).basePolytope =
      {x : α ⊕ β → ℝ | (x ∘ Sum.inl) ∈ M.basePolytope ∧ (x ∘ Sum.inr) ∈ P.basePolytope} := by
  classical
  ext x; constructor
  · exact basePolytope_mem_of_convex
      (fun y : α ⊕ β → ℝ ↦ (y ∘ Sum.inl) ∈ M.basePolytope ∧ (y ∘ Sum.inr) ∈ P.basePolytope)
      (fun B hB ↦ let hB' := Matroid.sum_isBase_iff.mp hB
        ⟨by convert indicator_mem_basePolytope hB'.1 using 1
            ext a; by_cases ha : Sum.inl a ∈ B <;> simp [Set.indicator, ha],
         by convert indicator_mem_basePolytope hB'.2 using 1
            ext b; by_cases hb : Sum.inr b ∈ B <;> simp [Set.indicator, hb]⟩)
      (fun _ hy _ hz _ _ ha hb hab ↦
        ⟨convex_basePolytope M hy.1 hz.1 ha hb hab, convex_basePolytope P hy.2 hz.2 ha hb hab⟩)
  · rintro ⟨hxl, hxr⟩
    rw [basePolytope_def, mem_convexHull_iff_exists_fintype] at hxl hxr ⊢
    obtain ⟨ι₁, _, w₁, z₁, hw₁, hw₁s, hz₁, hxl_eq⟩ := hxl
    obtain ⟨ι₂, _, w₂, z₂, hw₂, hw₂s, hz₂, hxr_eq⟩ := hxr
    choose B₁ hB₁ hz₁_eq using fun i ↦ hz₁ i; choose B₂ hB₂ hz₂_eq using fun j ↦ hz₂ j
    refine ⟨ι₁ × ι₂, inferInstance, fun p ↦ w₁ p.1 * w₂ p.2,
      fun p ↦ Set.indicator (Sum.inl '' B₁ p.1 ∪ Sum.inr '' B₂ p.2) (1 : α ⊕ β → ℝ),
      fun p ↦ mul_nonneg (hw₁ p.1) (hw₂ p.2),
      by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hw₂s, mul_one]; exact hw₁s,
      fun p ↦ ⟨Sum.inl '' B₁ p.1 ∪ Sum.inr '' B₂ p.2, Matroid.sum_isBase_iff.mpr
        ⟨by rw [show Sum.inl ⁻¹' (Sum.inl '' B₁ p.1 ∪ Sum.inr '' B₂ p.2) = B₁ p.1 by ext a; simp]
            exact hB₁ p.1,
         by rw [show Sum.inr ⁻¹' (Sum.inl '' B₁ p.1 ∪ Sum.inr '' B₂ p.2) = B₂ p.2 by ext b; simp]
            exact hB₂ p.2⟩, rfl⟩,
      by ext u; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; cases u with
        | inl a =>
          rw [Fintype.sum_prod_type, show ∑ i, ∑ j, w₁ i * w₂ j *
              Set.indicator (Sum.inl '' B₁ i ∪ Sum.inr '' B₂ j) (1 : α ⊕ β → ℝ) (Sum.inl a) =
              ∑ i, (∑ j, w₂ j) * (w₁ i * z₁ i a) from Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← hz₁_eq i]; by_cases h : a ∈ B₁ i
                · simp [Set.indicator, h, mul_comm]
                · simp [Set.indicator, h]]
          simp_rw [hw₂s, one_mul]
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hxl_eq a
        | inr b =>
          rw [Fintype.sum_prod_type, Finset.sum_comm, show ∑ j, ∑ i, w₁ i * w₂ j *
              Set.indicator (Sum.inl '' B₁ i ∪ Sum.inr '' B₂ j) (1 : α ⊕ β → ℝ) (Sum.inr b) =
              ∑ j, (∑ i, w₁ i) * (w₂ j * z₂ j b) from Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← hz₂_eq j]; by_cases h : b ∈ B₂ j <;> simp [Set.indicator, h]]
          simp_rw [hw₁s, one_mul]
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hxr_eq b⟩

/-- Membership characterization for the base polytope of `M.sum P`. -/
@[simp] lemma mem_basePolytope_sum_iff {M : Matroid α} {P : Matroid β} {x : α ⊕ β → ℝ} :
    x ∈ (M.sum P).basePolytope ↔ (x ∘ Sum.inl) ∈ M.basePolytope ∧ (x ∘ Sum.inr) ∈ P.basePolytope :=
  by rw [basePolytope_sum]; rfl

private lemma basePolytope_restrictSubtype_ground (M : Matroid α) (x : α → ℝ) :
    (fun a : M.E ↦ x a.val) ∈ (M.restrictSubtype M.E).basePolytope ↔
      Set.indicator M.E x ∈ M.basePolytope := by
  classical
  let emb : M.E ↪ α := Function.Embedding.subtype (· ∈ M.E)
  have hM : (M.restrictSubtype M.E).mapEmbedding emb = M := by
    refine Matroid.ext_indep (by simp [emb]) fun I hIE ↦ ?_
    have hIE' : I ⊆ M.E := by simpa [emb] using hIE
    rw [Matroid.mapEmbedding_indep_iff, Matroid.restrictSubtype_indep_iff,
      show Subtype.val '' (emb ⁻¹' I) = I by
        ext a; simp only [Set.mem_image, Set.mem_preimage, emb, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨hIE' ha, ha⟩⟩]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simpa [emb] using hIE'⟩⟩
  have h1 := basePolytope_mapEmbedding (M.restrictSubtype M.E) emb; rw [hM] at h1
  have hmem : Set.indicator M.E x ∈ M.basePolytope ↔
      ((Set.indicator M.E x) ∘ emb) ∈ (M.restrictSubtype M.E).basePolytope ∧
        ∀ b ∉ Set.range emb, Set.indicator M.E x b = 0 := by rw [h1]; rfl
  rw [hmem, show (Set.indicator M.E x) ∘ emb = fun a : M.E ↦ x a.val by
      ext a; simp [Set.indicator, emb, a.property],
    and_iff_left fun b hb ↦ by simp [Set.indicator, show b ∉ M.E from fun h ↦ hb ⟨⟨b, h⟩, rfl⟩]]

/-- Coordinate-splitting characterization of the base polytope of a disjoint direct sum
`M.disjointSum N hd`. -/
theorem basePolytope_disjointSum (M N : Matroid α) (hd : Disjoint M.E N.E) :
    (M.disjointSum N hd).basePolytope =
      {x : α → ℝ | Set.indicator M.E x ∈ M.basePolytope ∧ Set.indicator N.E x ∈ N.basePolytope ∧
        ∀ e ∉ M.E ∪ N.E, x e = 0} := by
  have hrng : Set.range (Function.Embedding.sumSet hd) = M.E ∪ N.E := by
    ext a
    exact ⟨fun ⟨u, hu⟩ ↦ by cases u with
      | inl v => exact Or.inl (hu ▸ v.property)
      | inr v => exact Or.inr (hu ▸ v.property),
      fun h ↦ h.elim (fun ha ↦ ⟨Sum.inl ⟨a, ha⟩, rfl⟩) (fun ha ↦ ⟨Sum.inr ⟨a, ha⟩, rfl⟩)⟩
  rw [show M.disjointSum N hd = ((M.restrictSubtype M.E).sum (N.restrictSubtype N.E)).mapEmbedding
      (Function.Embedding.sumSet hd) from rfl, basePolytope_mapEmbedding]
  ext x; simp only [Set.mem_ofPred_eq, mem_basePolytope_sum_iff, hrng]
  rw [show (x ∘ Function.Embedding.sumSet hd) ∘ Sum.inl = fun a : M.E ↦ x a.val from rfl,
    show (x ∘ Function.Embedding.sumSet hd) ∘ Sum.inr = fun a : N.E ↦ x a.val from rfl,
    basePolytope_restrictSubtype_ground M x, basePolytope_restrictSubtype_ground N x, and_assoc]

/-- Membership characterization for the base polytope of `M.disjointSum N hd`. -/
lemma mem_basePolytope_disjointSum_iff {M N : Matroid α} {hd : Disjoint M.E N.E} {x : α → ℝ} :
    x ∈ (M.disjointSum N hd).basePolytope ↔
      Set.indicator M.E x ∈ M.basePolytope ∧ Set.indicator N.E x ∈ N.basePolytope ∧
        ∀ e ∉ M.E ∪ N.E, x e = 0 := by
  rw [basePolytope_disjointSum]; rfl

/-- Minkowski-sum characterization of the base polytope of a disjoint direct sum
`M.disjointSum N hd`. -/
theorem basePolytope_disjointSum_eq_sum (M N : Matroid α) (hd : Disjoint M.E N.E) :
    (M.disjointSum N hd).basePolytope =
      {x : α → ℝ | ∃ y ∈ M.basePolytope, ∃ z ∈ N.basePolytope, y + z = x} := by
  classical
  rw [basePolytope_disjointSum M N hd]; ext x; constructor
  · rintro ⟨hxM, hxN, hx0⟩
    refine ⟨Set.indicator M.E x, hxM, Set.indicator N.E x, hxN, ?_⟩
    ext a; by_cases haM : a ∈ M.E
    · simp [Set.indicator, haM, Set.disjoint_left.mp hd haM]
    · by_cases haN : a ∈ N.E
      · simp [Set.indicator, haM, haN]
      · simp [Set.indicator, haM, haN, hx0 a (by simp [haM, haN])]
  · rintro ⟨y, hy, z, hz, rfl⟩
    have hy_eq : Set.indicator M.E (y + z) = y := by
      ext a; by_cases haM : a ∈ M.E
      · simp [Set.indicator, haM,
          mem_basePolytope_eq_zero_of_notMem hz (Set.disjoint_left.mp hd haM)]
      · simp [Set.indicator, haM, mem_basePolytope_eq_zero_of_notMem hy haM]
    have hz_eq : Set.indicator N.E (y + z) = z := by
      ext a; by_cases haN : a ∈ N.E
      · simp [Set.indicator, haN,
          mem_basePolytope_eq_zero_of_notMem hy (Set.disjoint_right.mp hd haN)]
      · simp [Set.indicator, haN, mem_basePolytope_eq_zero_of_notMem hz haN]
    refine ⟨hy_eq.symm ▸ hy, hz_eq.symm ▸ hz, fun a ha ↦ ?_⟩
    simp [mem_basePolytope_eq_zero_of_notMem hy (fun h ↦ ha (Or.inl h)),
      mem_basePolytope_eq_zero_of_notMem hz (fun h ↦ ha (Or.inr h))]

/-- Every point in `M.basePolytope` has coordinate `0` at every loop `e` of `M`. -/
lemma mem_basePolytope_eq_zero_of_isLoop (he : M.IsLoop e) (hx : x ∈ M.basePolytope) : x e = 0 :=
  basePolytope_linear_eq (LinearMap.proj (R := ℝ) e) 0 (fun _ hB ↦ by
    change Set.indicator _ (1 : α → ℝ) e = 0; simp [Set.indicator, he.notMem_of_indep hB.indep]) hx

/-- Deleting a loop does not change the matroid base polytope. -/
theorem basePolytope_of_isLoop (he : M.IsLoop e) : M.basePolytope = (M ＼ {e}).basePolytope := by
  have hB : {B | M.IsBase B} = {B | (M ＼ {e}).IsBase B} := by
    ext B; simp only [Set.mem_ofPred_eq, isBase_iff_maximal_indep]
    exact ⟨fun h ↦ ⟨delete_indep_iff.mpr ⟨h.1, Set.disjoint_singleton_right.mpr
          (he.notMem_of_indep h.1)⟩, fun _ hI hBI ↦ h.2 (delete_indep_iff.mp hI).1 hBI⟩,
      fun h ↦ ⟨(delete_indep_iff.mp h.1).1, fun _ hI hBI ↦
        h.2 (delete_indep_iff.mpr ⟨hI, Set.disjoint_singleton_right.mpr
          (he.notMem_of_indep hI)⟩) hBI⟩⟩
  rw [basePolytope_def, basePolytope_def, hB]

/-- Coordinate characterization of `M.basePolytope` at a loop `e`. -/
lemma mem_basePolytope_of_isLoop_iff (he : M.IsLoop e) :
    x ∈ M.basePolytope ↔ x e = 0 ∧ Set.indicator ({e}ᶜ) x ∈ (M ＼ {e}).basePolytope := by
  classical
  have hind : x e = 0 → Set.indicator ({e}ᶜ) x = x := fun h0 ↦ by
    ext a; by_cases ha : a = e <;> simp [Set.indicator, ha, h0]
  exact ⟨fun hx ↦ let h0 := mem_basePolytope_eq_zero_of_isLoop he hx
      ⟨h0, by rw [hind h0, ← basePolytope_of_isLoop he]; exact hx⟩,
    fun ⟨h0, hx⟩ ↦ by rw [hind h0, ← basePolytope_of_isLoop he] at hx; exact hx⟩

/-- Every point in `M.basePolytope` has coordinate `1` at every coloop `e` of `M`. -/
lemma mem_basePolytope_eq_one_of_isColoop (he : M.IsColoop e) (hx : x ∈ M.basePolytope) :
    x e = 1 :=
  basePolytope_linear_eq (LinearMap.proj (R := ℝ) e) 1 (fun _ hB ↦ by
    change Set.indicator _ (1 : α → ℝ) e = 1; simp [Set.indicator, he.mem_of_isBase hB]) hx

/-- Deleting a coloop `e` translates `M.basePolytope` by `Set.indicator {e} 1`. -/
theorem basePolytope_of_isColoop (he : M.IsColoop e) :
    M.basePolytope =
      (fun y : α → ℝ ↦ y + Set.indicator {e} (1 : α → ℝ)) '' (M ＼ {e}).basePolytope := by
  classical
  let s : α → ℝ := Set.indicator {e} (1 : α → ℝ)
  let f : (α → ℝ) →ᵃ[ℝ] (α → ℝ) :=
    { toFun := fun y ↦ y + s, linear := LinearMap.id
      map_vadd' := fun p v ↦ by change (v + p) + s = v + (p + s); abel }
  rw [basePolytope_def, basePolytope_def,
    show (fun y : α → ℝ ↦ y + s) '' _ = convexHull ℝ ((fun y : α → ℝ ↦ y + s) '' _) from
      AffineMap.image_convexHull f _]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
  · rintro ⟨B, hB, rfl⟩; have heB : e ∈ B := he.mem_of_isBase hB
    have hdel : (M ＼ {e}).IsBase (B \ {e}) := by
      rw [isBase_iff_maximal_indep]
      refine ⟨delete_indep_iff.mpr ⟨hB.indep.sdiff {e}, Set.disjoint_singleton_right.mpr (·.2 rfl)⟩,
        fun I hI hsub ↦ ?_⟩
      obtain ⟨hI', hd⟩ := delete_indep_iff.mp hI
      rw [hB.eq_of_subset_indep (he.insert_indep_of_indep hI') fun a ha ↦
        (eq_or_ne a e).elim Or.inl fun h ↦ Or.inr (hsub ⟨ha, h⟩),
        Set.insert_sdiff_self_of_notMem (Set.disjoint_singleton_right.mp hd)]
    refine ⟨Set.indicator (B \ {e}) 1, ⟨B \ {e}, hdel, rfl⟩, ?_⟩
    ext a; by_cases hae : a = e
    · simp [s, Set.indicator, hae, heB]
    · by_cases haB : a ∈ B <;> simp [s, Set.indicator, hae, haB]
  · rintro ⟨_, ⟨B', hB', rfl⟩, rfl⟩; have heB' : e ∉ B' := fun h ↦ (hB'.subset_ground h).2 rfl
    have hB : M.IsBase (insert e B') := by
      rw [isBase_iff_maximal_indep]
      refine ⟨he.insert_indep_of_indep (delete_indep_iff.mp hB'.indep).1, fun I hI hsub ↦ ?_⟩
      rw [hB'.eq_of_subset_indep
        (delete_indep_iff.mpr ⟨hI.sdiff {e}, Set.disjoint_singleton_right.mpr (·.2 rfl)⟩)
        fun a ha ↦ ⟨hsub (Or.inr ha), fun h ↦ heB' (h ▸ ha)⟩,
        Set.insert_sdiff_singleton, Set.insert_eq_of_mem (hsub (Or.inl rfl))]
    refine ⟨insert e B', hB, ?_⟩
    ext a; by_cases hae : a = e
    · simp [s, Set.indicator, hae, heB']
    · by_cases haB' : a ∈ B' <;> simp [s, Set.indicator, hae, haB']

/-- Coordinate characterization of `M.basePolytope` at a coloop `e`. -/
lemma mem_basePolytope_of_isColoop_iff (he : M.IsColoop e) :
    x ∈ M.basePolytope ↔ x e = 1 ∧ Set.indicator ({e}ᶜ) x ∈ (M ＼ {e}).basePolytope := by
  classical
  rw [basePolytope_of_isColoop he]; constructor
  · rintro ⟨y, hy, rfl⟩; have hy0 : y e = 0 := mem_basePolytope_eq_zero_of_notMem hy (by simp)
    refine ⟨by simp [hy0], ?_⟩; convert hy using 1; ext a; by_cases ha : a = e <;>
      simp [Set.indicator, ha, hy0]
  · rintro ⟨h1, hupd⟩; refine ⟨Set.indicator ({e}ᶜ) x, hupd, ?_⟩
    ext a; by_cases ha : a = e <;> simp [Set.indicator, ha, h1]

end BasePolytopeDecompositions

/-! ### 3. Non-Vacuity and Non-Tautology Witness -/

section Witnesses

/-- Non-vacuity and non-tautology witness for `Matroid.basePolytope` on the nontrivial carrier
`Fin 2` via `unif 1 2`: both standard basis vectors lie in `(unif 1 2).basePolytope`, while `0`
and `1` do not. -/
theorem unif_one_two_basePolytope_witnesses :
    Set.indicator ({(0 : Fin 2)} : Set (Fin 2)) (1 : Fin 2 → ℝ) ∈ (unif 1 2).basePolytope ∧
    Set.indicator ({(1 : Fin 2)} : Set (Fin 2)) (1 : Fin 2 → ℝ) ∈ (unif 1 2).basePolytope ∧
    (0 : Fin 2 → ℝ) ∉ (unif 1 2).basePolytope ∧
    (1 : Fin 2 → ℝ) ∉ (unif 1 2).basePolytope := by
  have hb0 : (unif 1 2).IsBase {(0 : Fin 2)} := by rw [unif_isBase_iff (by omega : 1 ≤ 2)]; simp
  have hb1 : (unif 1 2).IsBase {(1 : Fin 2)} := by rw [unif_isBase_iff (by omega : 1 ≤ 2)]; simp
  have hrk : (unif 1 2).rank = 1 := unif_rank_eq 1 2
  refine ⟨indicator_mem_basePolytope hb0, indicator_mem_basePolytope hb1,
    fun h0 ↦ by have h := sum_eq_rank_of_mem_basePolytope h0; simp [hrk] at h,
    fun h1 ↦ by have h := sum_eq_rank_of_mem_basePolytope h1; simp [hrk] at h⟩

end Witnesses

end Matroid

/-! ### 4. Graph Disjoint Unions, 1-Sums, and Cycle Matroid Direct Sums -/

namespace Graph

section DisjointUnionAndOneSum

variable {V₁ V₂ E₁ E₂ : Type*}

/-- Vertex-gluing construction placing `G₁` and `G₂` on vertex type `Q` via `f₁ : V₁ → Q`,
`f₂ : V₂ → Q` and disjoint edge set `E₁ ⊕ E₂`. -/
def glueGraph {Q : Type*} (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (f₁ : V₁ → Q) (f₂ : V₂ → Q) : Graph Q (E₁ ⊕ E₂) where
  vertexSet := f₁ '' V(G₁) ∪ f₂ '' V(G₂)
  edgeSet := Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂)
  IsLink e x y := match e with
    | Sum.inl e₁ => ∃ u₁ w₁, x = f₁ u₁ ∧ y = f₁ w₁ ∧ G₁.IsLink e₁ u₁ w₁
    | Sum.inr e₂ => ∃ u₂ w₂, x = f₂ u₂ ∧ y = f₂ w₂ ∧ G₂.IsLink e₂ u₂ w₂
  isLink_symm e _ := match e with
    | Sum.inl _ | Sum.inr _ => ⟨fun _ _ ⟨u, w, hx, hy, hl⟩ ↦ ⟨w, u, hy, hx, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := match e with
    | Sum.inl _ => by
      rcases h₁ with ⟨_, _, rfl, rfl, hl₁⟩; rcases h₂ with ⟨_, _, rfl, rfl, hl₂⟩
      exact (hl₁.left_eq_or_eq hl₂).imp (congr_arg f₁) (congr_arg f₁)
    | Sum.inr _ => by
      rcases h₁ with ⟨_, _, rfl, rfl, hl₁⟩; rcases h₂ with ⟨_, _, rfl, rfl, hl₂⟩
      exact (hl₁.left_eq_or_eq hl₂).imp (congr_arg f₂) (congr_arg f₂)
  edge_mem_iff_exists_isLink e := match e with
    | Sum.inl e₁ => ⟨fun h ↦ by
        obtain ⟨u, w, huw⟩ := G₁.exists_isLink_of_mem_edgeSet
          (h.elim (fun ⟨_, h', hEq⟩ ↦ Sum.inl.inj hEq ▸ h') fun ⟨_, _, hEq⟩ ↦ by cases hEq)
        exact ⟨f₁ u, f₁ w, u, w, rfl, rfl, huw⟩,
      fun ⟨_, _, _, _, _, _, huw⟩ ↦ Or.inl ⟨e₁, huw.edge_mem, rfl⟩⟩
    | Sum.inr e₂ => ⟨fun h ↦ by
        obtain ⟨u, w, huw⟩ := G₂.exists_isLink_of_mem_edgeSet
          (h.elim (fun ⟨_, _, hEq⟩ ↦ by cases hEq) fun ⟨_, h', hEq⟩ ↦ Sum.inr.inj hEq ▸ h')
        exact ⟨f₂ u, f₂ w, u, w, rfl, rfl, huw⟩,
      fun ⟨_, _, _, _, _, _, huw⟩ ↦ Or.inr ⟨e₂, huw.edge_mem, rfl⟩⟩
  left_mem_of_isLink e _ _ h := match e with
    | Sum.inl _ => by rcases h with ⟨u, _, rfl, _, hl⟩; exact Or.inl ⟨u, hl.left_mem, rfl⟩
    | Sum.inr _ => by rcases h with ⟨u, _, rfl, _, hl⟩; exact Or.inr ⟨u, hl.left_mem, rfl⟩

/-- The *disjoint union* `G₁.disjointUnion G₂` of two multigraphs `G₁ : Graph V₁ E₁` and
`G₂ : Graph V₂ E₂`, on vertex type `V₁ ⊕ V₂` and edge type `E₁ ⊕ E₂`. -/
def disjointUnion (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) : Graph (V₁ ⊕ V₂) (E₁ ⊕ E₂) :=
  glueGraph G₁ G₂ Sum.inl Sum.inr

/-- Vertex set of `G₁.disjointUnion G₂`. -/
@[simp] lemma vertexSet_disjointUnion (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    V(G₁.disjointUnion G₂) = Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂) := rfl

/-- Edge set of `G₁.disjointUnion G₂`. -/
@[simp] lemma edgeSet_disjointUnion (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    E(G₁.disjointUnion G₂) = Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂) := rfl

/-- Left-edge incidence in `G₁.disjointUnion G₂`. -/
@[simp] lemma disjointUnion_isLink_inl (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (e₁ : E₁) (x y : V₁ ⊕ V₂) :
    (G₁.disjointUnion G₂).IsLink (Sum.inl e₁) x y ↔
      ∃ u₁ w₁, x = Sum.inl u₁ ∧ y = Sum.inl w₁ ∧ G₁.IsLink e₁ u₁ w₁ := Iff.rfl

/-- Right-edge incidence in `G₁.disjointUnion G₂`. -/
@[simp] lemma disjointUnion_isLink_inr (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (e₂ : E₂) (x y : V₁ ⊕ V₂) :
    (G₁.disjointUnion G₂).IsLink (Sum.inr e₂) x y ↔
      ∃ u₂ w₂, x = Sum.inr u₂ ∧ y = Sum.inr w₂ ∧ G₂.IsLink e₂ u₂ w₂ := Iff.rfl

/-- The equivalence relation on `V₁ ⊕ V₂` identifying `Sum.inl v₁` with `Sum.inr v₂`. -/
def oneSumSetoid (v₁ : V₁) (v₂ : V₂) : Setoid (V₁ ⊕ V₂) where
  r x y := x = y ∨ (x = Sum.inl v₁ ∧ y = Sum.inr v₂) ∨ (x = Sum.inr v₂ ∧ y = Sum.inl v₁)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      trans := by
        rintro _ _ _ (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all }

private lemma oneSumProj_inl_injective (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (fun u : V₁ ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u)) := by
  intro _ _ h; rcases Quotient.exact h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all

private lemma oneSumProj_inr_injective (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (fun u : V₂ ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u)) := by
  intro _ _ h; rcases Quotient.exact h with h | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all

private lemma oneSumProj_inl_eq_inr_iff (v₁ : V₁) (v₂ : V₂) (u₁ : V₁) (u₂ : V₂) :
    Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u₁) =
      Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u₂) ↔ u₁ = v₁ ∧ u₂ = v₂ :=
  ⟨fun h ↦ by rcases Quotient.exact h with h | ⟨h1, h2⟩ | ⟨h, _⟩ <;> simp_all,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- The *graph 1-sum* (vertex identification) `G₁.oneSum G₂ v₁ v₂` of two multigraphs `G₁` and
`G₂`, obtained by identifying vertex `v₁` of `G₁` with vertex `v₂` of `G₂` in `V₁ ⊕ V₂`. -/
def oneSum (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂) :
    Graph (Quotient (oneSumSetoid v₁ v₂)) (E₁ ⊕ E₂) :=
  glueGraph G₁ G₂ (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u))
    (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u))

/-- Vertex set of `G₁.oneSum G₂ v₁ v₂`. -/
@[simp] lemma vertexSet_oneSum (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂) :
    V(G₁.oneSum G₂ v₁ v₂) =
      (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u)) '' V(G₁) ∪
      (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u)) '' V(G₂) := rfl

/-- Edge set of `G₁.oneSum G₂ v₁ v₂`. -/
@[simp] lemma edgeSet_oneSum (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂) :
    E(G₁.oneSum G₂ v₁ v₂) = Sum.inl '' E(G₁) ∪ Sum.inr '' E(G₂) := rfl

/-- Left-edge incidence in `G₁.oneSum G₂ v₁ v₂`. -/
@[simp] lemma oneSum_isLink_inl (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂)
    (e₁ : E₁) (x y : Quotient (oneSumSetoid v₁ v₂)) :
    (G₁.oneSum G₂ v₁ v₂).IsLink (Sum.inl e₁) x y ↔
      ∃ u₁ w₁, x = Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u₁) ∧
        y = Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl w₁) ∧ G₁.IsLink e₁ u₁ w₁ := Iff.rfl

/-- Right-edge incidence in `G₁.oneSum G₂ v₁ v₂`. -/
@[simp] lemma oneSum_isLink_inr (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂)
    (e₂ : E₂) (x y : Quotient (oneSumSetoid v₁ v₂)) :
    (G₁.oneSum G₂ v₁ v₂).IsLink (Sum.inr e₂) x y ↔
      ∃ u₂ w₂, x = Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u₂) ∧
        y = Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr w₂) ∧ G₂.IsLink e₂ u₂ w₂ := Iff.rfl

private lemma walk_exists_first_edge {α β : Type*} {K : Graph α β} {a b : α}
    (q : K.Walk a b) (P : β → Prop) (h : ∃ e ∈ q.edges, P e) :
    ∃ (u v : α) (e : β) (he : K.IsLink e u v) (q₁ : K.Walk a u) (q₂ : K.Walk v b),
      q = q₁.append (.cons e he q₂) ∧ P e ∧ ∀ f ∈ q₁.edges, ¬ P f := by
  classical
  induction q with
  | nil => simp [Walk.edges_nil] at h
  | @cons a y b e₀ h₀ r ih =>
    by_cases hP : P e₀
    · exact ⟨a, y, e₀, h₀, .nil, r, (Walk.nil_append _).symm, hP, by simp [Walk.edges_nil]⟩
    · obtain ⟨u, v, e, he, q₁, q₂, hr_eq, hPe, hq₁⟩ := ih (by
        rcases h with ⟨e, he, hPe⟩; rw [Walk.edges_cons, List.mem_cons] at he
        exact ⟨e, he.resolve_left (fun hEq ↦ hP (hEq ▸ hPe)), hPe⟩)
      exact ⟨u, v, e, he, .cons e₀ h₀ q₁, q₂, by rw [Walk.cons_append, ← hr_eq], hPe, fun f hf ↦ by
        rw [Walk.edges_cons, List.mem_cons] at hf; exact hf.elim (fun hEq ↦ hEq ▸ hP) (hq₁ f)⟩

private lemma walk_support_tail_append {α β : Type*} {K : Graph α β} {a b c : α}
    (q₁ : K.Walk a b) (q₂ : K.Walk b c) :
    (q₁.append q₂).support.tail = q₁.support.tail ++ q₂.support.tail := by
  induction q₁ with
  | nil => simp [Walk.nil_append, Walk.support_nil]
  | @cons a y b e h r ih =>
    rw [Walk.cons_append, Walk.support_cons, Walk.support_cons, List.tail_cons, List.tail_cons]
    cases r with
    | nil =>
      rw [Walk.nil_append, Walk.support_nil, List.singleton_append]
      cases q₂ <;> simp [Walk.support_nil, Walk.support_cons]
    | cons _ _ _ =>
      have ih' := ih q₂
      rw [Walk.cons_append, Walk.support_cons, Walk.support_cons, List.tail_cons,
        List.tail_cons] at ih'
      rw [Walk.cons_append, Walk.support_cons, Walk.support_cons, List.cons_append, ih']

private lemma walk_end_of_all_edges {α β : Type*} {K : Graph α β} {S : Set α} {P : β → Prop}
    (hS : ∀ e u v, K.IsLink e u v → P e → u ∈ S ∧ v ∈ S)
    {a b : α} (q : K.Walk a b) (hne : ¬ q.Nil) (hall : ∀ e ∈ q.edges, P e) : b ∈ S := by
  induction q with
  | nil => exact (hne .nil).elim
  | @cons a y b e h r ih =>
    cases r with
    | nil => exact (hS e a y h (hall e (by simp [Walk.edges_cons]))).2
    | cons _ _ _ =>
      exact ih (by intro hc; cases hc) fun f hf ↦
        hall f (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr hf)

private lemma walk_lift_edges_support {α₁ α₂ β₁ β₂ : Type*}
    {K₁ : Graph α₁ β₁} {K₂ : Graph α₂ β₂}
    {fv : α₁ → α₂} (hfv : Function.Injective fv) {fe : β₁ → β₂}
    (hlift : ∀ e u v, K₂.IsLink e u v →
      ∃ e₁ u₁ v₁, e = fe e₁ ∧ u = fv u₁ ∧ v = fv v₁ ∧ K₁.IsLink e₁ u₁ v₁)
    {a b : α₂} (q : K₂.Walk a b) (hne : ¬ q.Nil) :
    ∃ a₁ b₁, a = fv a₁ ∧ b = fv b₁ ∧ ∃ q₁ : K₁.Walk a₁ b₁,
      q₁.edges.map fe = q.edges ∧ q₁.support.map fv = q.support := by
  induction q with
  | nil => exact (hne .nil).elim
  | @cons a y b e h r ih =>
    obtain ⟨e₁, a₁, y₁, rfl, rfl, rfl, h₁⟩ := hlift e a y h
    cases r with
    | nil => exact ⟨a₁, y₁, rfl, rfl, .cons e₁ h₁ .nil,
        by simp [Walk.edges_cons, Walk.edges_nil], by simp [Walk.support_cons, Walk.support_nil]⟩
    | cons _ _ _ =>
      obtain ⟨y₁', b₁, hy, hb, r₁, hr_e, hr_s⟩ := ih (by intro hc; cases hc)
      obtain rfl : y₁' = y₁ := (hfv hy).symm
      exact ⟨a₁, b₁, rfl, hb, .cons e₁ h₁ r₁,
        by rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hr_e],
        by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hr_s]⟩

private lemma isForest_push_side {α₁ α₂ β₁ β₂ : Type*}
    {K₁ : Graph α₁ β₁} {K₂ : Graph α₂ β₂}
    {fv : α₁ → α₂} (hfv : Function.Injective fv) {fe : β₁ → β₂} (hfe : Function.Injective fe)
    (hmap : ∀ e u v, K₁.IsLink e u v → K₂.IsLink (fe e) (fv u) (fv v))
    (hF : K₂.IsForest) : K₁.IsForest := by
  have hwalk : ∀ {a b : α₁} (q : K₁.Walk a b), ∃ q' : K₂.Walk (fv a) (fv b),
      q'.edges = q.edges.map fe ∧ q'.support = q.support.map fv := by
    intro a b q; induction q with
    | nil => exact ⟨.nil, by simp [Walk.edges_nil], by simp [Walk.support_nil]⟩
    | @cons a y b e h r ih =>
      obtain ⟨r', hr_e, hr_s⟩ := ih
      exact ⟨.cons (fe e) (hmap e a y h) r',
        by rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hr_e],
        by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hr_s]⟩
  rw [isForest_def] at hF ⊢; intro u p hp
  obtain ⟨p', hp_e, hp_s⟩ := hwalk p; refine hF p' ?_; rw [Walk.isCycle_def] at hp ⊢
  refine ⟨fun hnil ↦ ?_, by rw [hp_e]; exact hp.2.1.map hfe,
    by rw [hp_s, ← List.map_tail]; exact hp.2.2.map hfv⟩
  have hlen : p.edges.map fe = [] := by rw [← hp_e, hnil, Walk.edges_nil]
  cases p with | nil => exact hp.1 rfl | cons _ _ _ => simp [Walk.edges_cons] at hlen

private lemma cycle_no_mixed_edges {Q : Type*} {K : Graph Q (E₁ ⊕ E₂)} {L R : Set Q}
    (hL : ∀ e₁ u v, K.IsLink (Sum.inl e₁) u v → u ∈ L ∧ v ∈ L)
    (hR : ∀ e₂ u v, K.IsLink (Sum.inr e₂) u v → u ∈ R ∧ v ∈ R)
    (hLR : ∀ x ∈ L, x ∈ R → ∀ y ∈ L, y ∈ R → x = y)
    {x : Q} (p : K.Walk x x) (hp : p.IsCycle) :
    (∀ e ∈ p.edges, e.isLeft) ∨ (∀ e ∈ p.edges, e.isRight) := by
  have haux : ∀ {A B : Set Q} {tag : E₁ ⊕ E₂ → Bool}
      (hA : ∀ e u v, K.IsLink e u v → tag e = true → u ∈ A ∧ v ∈ A)
      (hB : ∀ e u v, K.IsLink e u v → tag e = false → u ∈ B ∧ v ∈ B)
      (hAB : ∀ a ∈ A, a ∈ B → ∀ b ∈ A, b ∈ B → a = b)
      {e₀ : E₁ ⊕ E₂} {y : Q} (h₀ : K.IsLink e₀ x y) (r : K.Walk y x)
      (hp' : (Walk.cons e₀ h₀ r).IsCycle) (ht₀ : tag e₀ = true)
      (hmix : ∃ e ∈ (Walk.cons e₀ h₀ r).edges, tag e = false), False := by
    intro A B tag hA hB hAB e₀ y h₀ r hp' ht₀ hmix
    obtain ⟨u, w, e₂, h₂, q₁, q₂, hp_eq, ht₂, hq₁⟩ :=
      walk_exists_first_edge (Walk.cons e₀ h₀ r) (fun e ↦ tag e = false) hmix
    have hq₁_ne : ¬ q₁.Nil := fun hnil ↦ by
      cases hnil; rw [Walk.nil_append] at hp_eq
      have heq : e₀ = e₂ := by injection hp_eq
      rw [heq, ht₂] at ht₀; cases ht₀
    have hu_A : u ∈ A :=
      walk_end_of_all_edges (P := fun e ↦ tag e = true) hA q₁ hq₁_ne fun f hf ↦ by
        cases htf : tag f with | false => exact (hq₁ f hf htf).elim | true => rfl
    have hu_tail : u ∈ q₁.support.tail := by
      cases q₁ with | nil => exact (hq₁_ne .nil).elim | cons _ _ r' =>
        rw [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support r'
    have hnodup : (q₁.support.tail ++ q₂.support).Nodup := by
      have hnd := ((Walk.isCycle_def _).mp hp').2.2
      rw [hp_eq, walk_support_tail_append, Walk.support_cons, List.tail_cons] at hnd; exact hnd
    have hendB : ∀ {z : Q} (s : K.Walk w z), (∀ f ∈ s.edges, tag f = false) → z ∈ B := fun s hs ↦
      match s with
      | .nil => (hB e₂ u w h₂ ht₂).2
      | .cons e' h' s' => walk_end_of_all_edges (P := fun e ↦ tag e = false) hB
          (.cons e' h' s') (by intro hc; cases hc) hs
    have hz : ∃ z ∈ q₂.support, z ∈ A ∧ z ∈ B := by
      by_cases hq₂_mix : ∃ e ∈ q₂.edges, tag e = true
      · obtain ⟨v, v', e₃, h₃, r₁, r₂, hq₂_eq, ht₃, hr₁⟩ :=
          walk_exists_first_edge q₂ (fun e ↦ tag e = true) hq₂_mix
        have hv_mem : v ∈ q₂.support := by
          rw [hq₂_eq]; cases r₁ with
          | nil => rw [Walk.nil_append]; exact Walk.start_mem_support _
          | cons e' h' r₁' =>
            exact List.mem_of_mem_tail (by
              rw [walk_support_tail_append, Walk.support_cons, List.tail_cons]
              exact List.mem_append_left _ (Walk.end_mem_support r₁'))
        exact ⟨v, hv_mem, (hA e₃ v v' h₃ ht₃).1, hendB r₁ fun f hf ↦ by
          cases htf : tag f with | false => rfl | true => exact (hr₁ f hf htf).elim⟩
      · exact ⟨x, Walk.end_mem_support q₂, (hA e₀ x y h₀ ht₀).1, hendB q₂ fun f hf ↦ by
          cases htf : tag f with | false => rfl | true => exact (hq₂_mix ⟨f, hf, htf⟩).elim⟩
    obtain ⟨z, hz_mem, hz_A, hz_B⟩ := hz
    exact List.disjoint_of_nodup_append hnodup hu_tail
      (hAB u hu_A (hB e₂ u w h₂ ht₂).1 z hz_A hz_B ▸ hz_mem)
  cases p with
  | nil => exact (((Walk.isCycle_def _).mp hp).1 rfl).elim
  | cons e₀ h₀ r =>
    cases e₀ with
    | inl e₁ =>
      left; intro e he; by_contra hnot
      exact haux (A := L) (B := R) (tag := Sum.isLeft)
        (fun e' u v hl ht ↦ by cases e' with | inl e₁' => exact hL e₁' u v hl | inr _ => cases ht)
        (fun e' u v hl ht ↦ by cases e' with | inl _ => cases ht | inr e₂' => exact hR e₂' u v hl)
        hLR h₀ r hp rfl ⟨e, he, by cases e <;> simp at hnot ⊢⟩
    | inr e₂ =>
      right; intro e he; by_contra hnot
      exact haux (A := R) (B := L) (tag := Sum.isRight)
        (fun e' u v hl ht ↦ by cases e' with | inl _ => cases ht | inr e₂' => exact hR e₂' u v hl)
        (fun e' u v hl ht ↦ by cases e' with | inl e₁' => exact hL e₁' u v hl | inr _ => cases ht)
        (fun a haR haL b hbR hbL ↦ hLR a haL haR b hbL hbR)
        h₀ r hp rfl ⟨e, he, by cases e <;> simp at hnot ⊢⟩

private lemma false_of_cycle_lift_side {Q V E : Type*}
    {H : Graph Q (E₁ ⊕ E₂)} {I : Set (E₁ ⊕ E₂)} {G : Graph V E}
    {fv : V → Q} (hfv : Function.Injective fv) {fe : E → E₁ ⊕ E₂}
    (hside : ∀ e x y, H.IsLink (fe e) x y ↔ ∃ u w, x = fv u ∧ y = fv w ∧ G.IsLink e u w)
    (hF : (G.restrict (fe ⁻¹' I)).IsForest)
    {x : Q} (p : (H.restrict I).Walk x x) (hp : p.IsCycle)
    (hall : ∀ e ∈ p.edges, e ∈ Set.range fe) : False := by
  let K : Graph Q (E₁ ⊕ E₂) := H.restrict (I ∩ Set.range fe)
  have hle : K ≤ H.restrict I := H.restrict_mono_right Set.inter_subset_left
  have hp_mem : ∀ e ∈ p.edges, e ∈ E(K) := fun e he ↦
    ⟨(p.edges_subset_edgeSet he).1, (p.edges_subset_edgeSet he).2, hall e he⟩
  obtain ⟨p', hp'_eq⟩ : ∃ p' : K.Walk x x, p' = p.transfer hle hp_mem := ⟨_, rfl⟩
  have hp'_cyc : p'.IsCycle := hp'_eq ▸ (Walk.isCycle_transfer hle p hp_mem).mpr hp
  have hp'_ne : ¬ p'.Nil := fun hnil ↦ by
    cases p' with | nil => exact ((Walk.isCycle_def _).mp hp'_cyc).1 rfl | cons _ _ _ => cases hnil
  obtain ⟨a₁, b₁, ha, hb, q₁, hq_e, hq_s⟩ := walk_lift_edges_support
    (K₁ := G.restrict (fe ⁻¹' I)) (K₂ := K) hfv (fe := fe) (fun e u v hl ↦ by
      rw [restrict_isLink] at hl; rcases hl with ⟨⟨heI, ⟨e₁, rfl⟩⟩, hlH⟩
      rcases (hside e₁ u v).mp hlH with ⟨u₁, w₁, rfl, rfl, hl₁⟩
      exact ⟨e₁, u₁, w₁, rfl, rfl, rfl, by rw [restrict_isLink]; exact ⟨heI, hl₁⟩⟩) p' hp'_ne
  obtain rfl : b₁ = a₁ := (hfv (ha.symm.trans hb)).symm
  refine isForest_def.mp hF q₁ ?_; rw [Walk.isCycle_def] at hp'_cyc ⊢
  refine ⟨fun hnil ↦ ?_, List.Nodup.of_map fe (hq_e.symm ▸ hp'_cyc.2.1),
    List.Nodup.of_map fv (by rw [List.map_tail, hq_s]; exact hp'_cyc.2.2)⟩
  rw [hnil, Walk.edges_nil, List.map_nil] at hq_e
  cases p' with | nil => exact hp'_cyc.1 rfl | cons _ _ _ => simp [Walk.edges_cons] at hq_e

private theorem cycleMatroid_glueGraph {Q : Type*}
    (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂)
    (f₁ : V₁ → Q) (hf₁ : Function.Injective f₁)
    (f₂ : V₂ → Q) (hf₂ : Function.Injective f₂)
    (hinter : ∀ x ∈ Set.range f₁, x ∈ Set.range f₂ →
      ∀ y ∈ Set.range f₁, y ∈ Set.range f₂ → x = y) :
    (glueGraph G₁ G₂ f₁ f₂).cycleMatroid = G₁.cycleMatroid.sum G₂.cycleMatroid := by
  refine Matroid.ext_indep (by simp [glueGraph]) fun I hIE ↦ ?_
  rw [Graph.cycleMatroid_ground] at hIE
  have hI₁ : Sum.inl ⁻¹' I ⊆ E(G₁) := fun _ he₁ ↦
    (hIE he₁).elim (fun ⟨_, h', hEq⟩ ↦ Sum.inl.inj hEq ▸ h') fun ⟨_, _, hEq⟩ ↦ by cases hEq
  have hI₂ : Sum.inr ⁻¹' I ⊆ E(G₂) := fun _ he₂ ↦
    (hIE he₂).elim (fun ⟨_, _, hEq⟩ ↦ by cases hEq) fun ⟨_, h', hEq⟩ ↦ Sum.inr.inj hEq ▸ h'
  rw [Matroid.sum_indep_iff, Graph.cycleMatroid_indep_iff, Graph.cycleMatroid_indep_iff,
    Graph.cycleMatroid_indep_iff, and_iff_right hIE, and_iff_right hI₁, and_iff_right hI₂]
  constructor
  · intro hF
    exact ⟨isForest_push_side hf₁ Sum.inl_injective (fun _ u w hl ↦ by
        rw [restrict_isLink] at hl ⊢; exact ⟨hl.1, ⟨u, w, rfl, rfl, hl.2⟩⟩) hF,
      isForest_push_side hf₂ Sum.inr_injective (fun _ u w hl ↦ by
        rw [restrict_isLink] at hl ⊢; exact ⟨hl.1, ⟨u, w, rfl, rfl, hl.2⟩⟩) hF⟩
  · rintro ⟨hF₁, hF₂⟩; rw [isForest_def]; intro x p hp
    rcases cycle_no_mixed_edges (L := Set.range f₁) (R := Set.range f₂)
      (fun _ _ _ hl ↦ by
        rw [restrict_isLink] at hl; rcases hl.2 with ⟨u₁, w₁, rfl, rfl, _⟩
        exact ⟨⟨u₁, rfl⟩, ⟨w₁, rfl⟩⟩)
      (fun _ _ _ hl ↦ by
        rw [restrict_isLink] at hl; rcases hl.2 with ⟨u₂, w₂, rfl, rfl, _⟩
        exact ⟨⟨u₂, rfl⟩, ⟨w₂, rfl⟩⟩)
      hinter p hp with hallL | hallR
    · exact false_of_cycle_lift_side hf₁ (fe := Sum.inl) (fun _ _ _ ↦ Iff.rfl) hF₁ p hp fun e he ↦
        by cases e with
          | inl e₁ => exact ⟨e₁, rfl⟩
          | inr e₂ => exact absurd (hallL (.inr e₂) he) (by simp)
    · exact false_of_cycle_lift_side hf₂ (fe := Sum.inr) (fun _ _ _ ↦ Iff.rfl) hF₂ p hp fun e he ↦
        by cases e with
          | inl e₁ => exact absurd (hallR (.inl e₁) he) (by simp)
          | inr e₂ => exact ⟨e₂, rfl⟩

/-- The cycle matroid of a disjoint union of multigraphs equals the matroid direct sum of their
cycle matroids. -/
theorem cycleMatroid_disjointUnion (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    (G₁.disjointUnion G₂).cycleMatroid = G₁.cycleMatroid.sum G₂.cycleMatroid :=
  cycleMatroid_glueGraph G₁ G₂ Sum.inl Sum.inl_injective Sum.inr Sum.inr_injective
    (fun _ ⟨_, h1⟩ ⟨_, h2⟩ _ _ _ ↦ by cases h1.trans h2.symm)

/-- The cycle matroid of a graph 1-sum (vertex identification at `v₁`, `v₂`) equals the matroid
direct sum of the component cycle matroids. -/
theorem cycleMatroid_oneSum (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).cycleMatroid = G₁.cycleMatroid.sum G₂.cycleMatroid :=
  cycleMatroid_glueGraph G₁ G₂
    (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inl u)) (oneSumProj_inl_injective v₁ v₂)
    (fun u ↦ Quotient.mk (oneSumSetoid v₁ v₂) (Sum.inr u)) (oneSumProj_inr_injective v₁ v₂)
    (fun _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ by
      have h1 := (oneSumProj_inl_eq_inr_iff v₁ v₂ u₁ u₂).mp (hu₁.trans hu₂.symm)
      have h2 := (oneSumProj_inl_eq_inr_iff v₁ v₂ w₁ w₂).mp (hw₁.trans hw₂.symm)
      rw [← hu₁, ← hw₁, h1.1, h2.1])

/-- Product decomposition of the base polytope of a disjoint union of multigraphs. -/
theorem basePolytope_cycleMatroid_disjointUnion (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) :
    (G₁.disjointUnion G₂).cycleMatroid.basePolytope =
      {x : E₁ ⊕ E₂ → ℝ | (x ∘ Sum.inl) ∈ G₁.cycleMatroid.basePolytope ∧
        (x ∘ Sum.inr) ∈ G₂.cycleMatroid.basePolytope} := by
  rw [cycleMatroid_disjointUnion, Matroid.basePolytope_sum]

/-- Product decomposition of the base polytope of a graph 1-sum. -/
theorem basePolytope_cycleMatroid_oneSum (G₁ : Graph V₁ E₁) (G₂ : Graph V₂ E₂) (v₁ : V₁) (v₂ : V₂) :
    (G₁.oneSum G₂ v₁ v₂).cycleMatroid.basePolytope =
      {x : E₁ ⊕ E₂ → ℝ | (x ∘ Sum.inl) ∈ G₁.cycleMatroid.basePolytope ∧
        (x ∘ Sum.inr) ∈ G₂.cycleMatroid.basePolytope} := by
  rw [cycleMatroid_oneSum, Matroid.basePolytope_sum]

end DisjointUnionAndOneSum

end Graph
