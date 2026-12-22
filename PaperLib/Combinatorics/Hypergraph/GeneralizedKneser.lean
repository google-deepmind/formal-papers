module

public import PaperLib.Combinatorics.Hypergraph.Kneser

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Generalized Kneser Hypergraphs and `s`-Colorability Defects

This module extends the hypergraph Kneser and colorability-defect library of
`PaperLib.Combinatorics.Hypergraph.Kneser` from disjointness (`s = 0`) to bounded intersection
parameter `s : ℕ`:

1. **`s`-Almost Subset Relation (`Set.AlmostSubset`)**: `A.AlmostSubset s B` holds when
   `(A \ B).encard ≤ (s : ℕ∞)`, generalizing `A ⊆ B` (`s = 0`) without totalized `ncard`
   degeneracy on infinite sets.
2. **Edge-Cardinality Threshold and Generalized Kneser Hypergraphs
   (`Hypergraph.HasEdgeEncardGt`, `Hypergraph.genKneserHypergraph`)**: the `r`-uniform hypergraph
   `KG^r(H, s)` on `E(H)` whose hyperedges are `r`-element subfamilies with pairwise intersections
   of `encard` at most `s`, specializing to `H.kneserHypergraph r` at `s = 0`.
3. **Generalized `s`-th `r`-Colorability and Equitable Colorability Defects
   (`Hypergraph.genColorabilityDefect`, `Hypergraph.genEquitableColorabilityDefect`)**: `cd^r(H, s)`
   and `ecd^r(H, s)`, together with `s = 0` bridges to `Hypergraph.colorabilityDefect` and
   `Hypergraph.equitableColorabilityDefect`, monotonicity in `s`, comparison `cd^r(H, s) ≤
   ecd^r(H, s)`, attainment witnesses, and pullback/clique chromatic evaluations.

## Main declarations

- `Set.AlmostSubset`, `Set.almostSubset_def`, `Set.almostSubset_iff`,
  `Set.almostSubset_zero_iff`, `Set.AlmostSubset.encard_inter_le_of_disjoint`: `s`-almost
  inclusion and disjoint-target intersection bound.
- `Hypergraph.HasEdgeEncardGt`, `Hypergraph.hasEdgeEncardGt_zero_iff`,
  `Hypergraph.genKneserHypergraph`, `Hypergraph.genKneserHypergraph_zero`,
  `Hypergraph.chromaticNumber_genKneserHypergraph_mono_right`,
  `Hypergraph.chromaticNumber_eq_of_vertexEquiv`,
  `Hypergraph.chromaticNumber_eq_ncard_of_all_pairs_edge`: generalized Kneser hypergraph
  `KG^r(H, s)` and chromatic evaluation lemmas.
- `Hypergraph.GenColorableAfter`, `Hypergraph.GenEquitablyColorableAfter`,
  `Hypergraph.genColorabilityDefect`, `Hypergraph.genEquitableColorabilityDefect`,
  `Hypergraph.genColorabilityDefect_zero`, `Hypergraph.genEquitableColorabilityDefect_zero`,
  `Hypergraph.genColorabilityDefect_le_genEquitableColorabilityDefect`,
  `Hypergraph.genColorabilityDefect_mono_right`,
  `Hypergraph.genEquitableColorabilityDefect_mono_right`: generalized colorability defects and
  monotone / equitable comparison inequalities.

## References

* Saeed Shaebani, *Regarding Equitable Colorability Defect of Hypergraphs*, arXiv:2212.01358
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Function Hypergraph

/-! ### 1. The `s`-Almost Subset Relation -/

namespace Set

section AlmostSubset

variable {α : Type*}

/-- A set `A : Set α` is *`s`-almost contained in* `B : Set α` (`A ⊆_s B`) if `A \ B` has
extended cardinality at most `s`. Using `Set.encard` guarantees equivalence with `A ⊆ B` at `s = 0`
and avoids `Set.ncard = 0` degeneracy on infinite differences. -/
def AlmostSubset (A : Set α) (s : ℕ) (B : Set α) : Prop :=
  (A \ B).encard ≤ (s : ℕ∞)

lemma almostSubset_def (A : Set α) (s : ℕ) (B : Set α) :
    A.AlmostSubset s B = ((A \ B).encard ≤ (s : ℕ∞)) := by rfl

/-- Characterization of `Set.AlmostSubset`. -/
@[grind =]
theorem almostSubset_iff {A B : Set α} {s : ℕ} :
    A.AlmostSubset s B ↔ (A \ B).encard ≤ (s : ℕ∞) := by rfl

/-- When `A \ B` is finite, `A.AlmostSubset s B` is equivalent to `(A \ B).ncard ≤ s`. -/
theorem almostSubset_iff_ncard_of_finite {A B : Set α} {s : ℕ} (hfin : (A \ B).Finite) :
    A.AlmostSubset s B ↔ (A \ B).ncard ≤ s := by
  rw [almostSubset_iff, ← hfin.cast_ncard_eq, Nat.cast_le]

/-- When `A` is finite, `A.AlmostSubset s B` is equivalent to `(A \ B).ncard ≤ s`. -/
theorem almostSubset_iff_ncard {A B : Set α} {s : ℕ} (hA : A.Finite) :
    A.AlmostSubset s B ↔ (A \ B).ncard ≤ s :=
  almostSubset_iff_ncard_of_finite hA.sdiff

/-- At `s = 0`, `A.AlmostSubset 0 B` is equivalent to `A ⊆ B`. -/
@[simp]
theorem almostSubset_zero_iff {A B : Set α} : A.AlmostSubset 0 B ↔ A ⊆ B := by
  simp [almostSubset_iff, Set.sdiff_eq_empty]

@[simp]
theorem almostSubset_empty_iff {A : Set α} {s : ℕ} :
    A.AlmostSubset s ∅ ↔ A.encard ≤ (s : ℕ∞) := by
  simp [almostSubset_iff]

@[simp]
theorem empty_almostSubset (s : ℕ) (B : Set α) : (∅ : Set α).AlmostSubset s B := by
  simp [almostSubset_iff]

/-- Monotonicity of `Set.AlmostSubset` in the threshold `s`. -/
theorem AlmostSubset.mono {A B : Set α} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (h : A.AlmostSubset s₁ B) :
    A.AlmostSubset s₂ B := by
  rw [almostSubset_iff] at h ⊢
  exact h.trans (Nat.cast_le.mpr hs)

/-- Antitonicity of `Set.AlmostSubset` in the left set argument. -/
theorem AlmostSubset.anti_left {A A' B : Set α} {s : ℕ} (hsub : A' ⊆ A)
    (h : A.AlmostSubset s B) : A'.AlmostSubset s B := by
  rw [almostSubset_iff] at h ⊢
  exact (Set.encard_le_encard (Set.sdiff_subset_sdiff_left hsub)).trans h

/-- Monotonicity of `Set.AlmostSubset` in the right set argument. -/
theorem AlmostSubset.mono_right {A B B' : Set α} {s : ℕ} (h : A.AlmostSubset s B)
    (hsub : B ⊆ B') : A.AlmostSubset s B' := by
  rw [almostSubset_iff] at h ⊢
  exact (Set.encard_le_encard (Set.sdiff_subset_sdiff_right hsub)).trans h

/-- If `B₁` and `B₂` are disjoint, `A₁ ⊆_{s₁} B₁`, and `A₂ ⊆_{s₂} B₂`, then
`(A₁ ∩ A₂).encard ≤ s₁ + s₂`. -/
theorem AlmostSubset.encard_inter_le_of_disjoint {A₁ A₂ B₁ B₂ : Set α} {s₁ s₂ : ℕ}
    (hdisj : Disjoint B₁ B₂) (h₁ : A₁.AlmostSubset s₁ B₁) (h₂ : A₂.AlmostSubset s₂ B₂) :
    (A₁ ∩ A₂).encard ≤ ((s₁ + s₂ : ℕ) : ℕ∞) := by
  rw [almostSubset_iff] at h₁ h₂
  have hsub : A₁ ∩ A₂ ⊆ (A₁ \ B₁) ∪ (A₂ \ B₂) := fun x ⟨hx₁, hx₂⟩ ↦ by
    by_cases hxB₁ : x ∈ B₁
    · exact Or.inr ⟨hx₂, fun hxB₂ ↦ Set.disjoint_left.mp hdisj hxB₁ hxB₂⟩
    · exact Or.inl ⟨hx₁, hxB₁⟩
  calc
    (A₁ ∩ A₂).encard ≤ ((A₁ \ B₁) ∪ (A₂ \ B₂)).encard := Set.encard_le_encard hsub
    _ ≤ (A₁ \ B₁).encard + (A₂ \ B₂).encard := Set.encard_union_le _ _
    _ ≤ (s₁ : ℕ∞) + (s₂ : ℕ∞) := add_le_add h₁ h₂
    _ = ((s₁ + s₂ : ℕ) : ℕ∞) := by simp

/-- Finite `ncard` version of `Set.AlmostSubset.encard_inter_le_of_disjoint`. -/
theorem AlmostSubset.ncard_inter_le_of_disjoint {A₁ A₂ B₁ B₂ : Set α} {s₁ s₂ : ℕ}
    (hfin : (A₁ ∩ A₂).Finite) (hdisj : Disjoint B₁ B₂) (h₁ : A₁.AlmostSubset s₁ B₁)
    (h₂ : A₂.AlmostSubset s₂ B₂) : (A₁ ∩ A₂).ncard ≤ s₁ + s₂ := by
  rw [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq]
  exact h₁.encard_inter_le_of_disjoint hdisj h₂

end AlmostSubset

end Set

/-! ### 2. Edge Thresholds, Generalized Kneser Hypergraphs, and Chromatic Tools -/

namespace Hypergraph

section EdgeThreshold

variable {V : Type*}

/-- Predicate expressing that every hyperedge `e ∈ E(H)` has extended cardinality strictly greater
than `s`. At `s = 0` this coincides with `H.HasNonemptyEdges`. -/
def HasEdgeEncardGt (H : Hypergraph V) (s : ℕ) : Prop :=
  ∀ e ∈ E(H), (s : ℕ∞) < e.encard

lemma hasEdgeEncardGt_def (H : Hypergraph V) (s : ℕ) :
    H.HasEdgeEncardGt s = ∀ e ∈ E(H), (s : ℕ∞) < e.encard := by rfl

@[grind =]
theorem hasEdgeEncardGt_iff {H : Hypergraph V} {s : ℕ} :
    H.HasEdgeEncardGt s ↔ ∀ e ∈ E(H), (s : ℕ∞) < e.encard := by rfl

@[simp]
theorem bot_hasEdgeEncardGt (s : ℕ) : (⊥ : Hypergraph V).HasEdgeEncardGt s := by
  simp [hasEdgeEncardGt_iff]

@[simp]
theorem trivialOn_hasEdgeEncardGt (X : Set V) (s : ℕ) : (trivialOn X).HasEdgeEncardGt s := by
  simp [hasEdgeEncardGt_iff]

/-- At `s = 0`, `H.HasEdgeEncardGt 0` coincides with `H.HasNonemptyEdges`. -/
@[simp]
theorem hasEdgeEncardGt_zero_iff {H : Hypergraph V} :
    H.HasEdgeEncardGt 0 ↔ H.HasNonemptyEdges := by
  rw [hasEdgeEncardGt_iff, hasNonemptyEdges_def]
  simp

/-- Every hypergraph with `H.HasEdgeEncardGt s` has nonempty hyperedges. -/
theorem HasEdgeEncardGt.hasNonemptyEdges {H : Hypergraph V} {s : ℕ}
    (h : H.HasEdgeEncardGt s) : H.HasNonemptyEdges := fun e he ↦
  Set.encard_pos.mp (lt_of_le_of_lt bot_le (h e he))

/-- Antitonicity of `Hypergraph.HasEdgeEncardGt` in `s`. -/
theorem HasEdgeEncardGt.anti {H : Hypergraph V} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : H.HasEdgeEncardGt s₂) : H.HasEdgeEncardGt s₁ := fun e he ↦
  lt_of_le_of_lt (Nat.cast_le.mpr hs) (h e he)

/-- Subhypergraph inheritance of `Hypergraph.HasEdgeEncardGt`. -/
theorem HasEdgeEncardGt.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {s : ℕ}
    (hsub : H₁.IsSubhypergraph H₂) (h : H₂.HasEdgeEncardGt s) : H₁.HasEdgeEncardGt s :=
  fun e he ↦ h e (hsub.2 he)

/-- Finite-edge `ncard` characterization of `Hypergraph.HasEdgeEncardGt`. -/
theorem hasEdgeEncardGt_iff_forall_lt_ncard {H : Hypergraph V} {s : ℕ}
    (hfin : ∀ e ∈ E(H), e.Finite) :
    H.HasEdgeEncardGt s ↔ ∀ e ∈ E(H), s < e.ncard := by
  rw [hasEdgeEncardGt_iff]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · have hlt := h e he
    rwa [← (hfin e he).cast_ncard_eq, Nat.cast_lt] at hlt
  · rw [← (hfin e he).cast_ncard_eq, Nat.cast_lt]
    exact h e he

/-- On an `r`-uniform hypergraph with at least one edge, `HasEdgeEncardGt s` reduces to `s < r`. -/
theorem IsUniform.hasEdgeEncardGt_iff {H : Hypergraph V} {r s : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : H.HasEdgeEncardGt s ↔ s < r := by
  rw [hasEdgeEncardGt_iff_forall_lt_ncard fun e he ↦ hu.finite_of_mem he]
  refine ⟨fun h ↦ ?_, fun h e he ↦ (hu.ncard_eq he).symm ▸ h⟩
  obtain ⟨e, he⟩ := hne
  exact (hu.ncard_eq he) ▸ h e he

end EdgeThreshold

section GeneralizedKneserHypergraph

variable {V : Type*}

/-- The *generalized `r`-uniform Kneser hypergraph* `KG^r(H, s)` of `H`, with vertex set `E(H)`
and hyperedges all `r`-element finite subfamilies `F ⊆ E(H)` whose members pairwise satisfy
`(e₁ ∩ e₂).encard ≤ s`. At `s = 0` this coincides with `H.kneserHypergraph r`. -/
def genKneserHypergraph (H : Hypergraph V) (r s : ℕ) : Hypergraph (Set V) where
  vertexSet := E(H)
  edgeSet := {F : Set (Set V) |
    F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧
      F.Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).encard ≤ (s : ℕ∞)}
  subset_vertexSet_of_mem_edgeSet' _ hF := hF.1

lemma genKneserHypergraph_def (H : Hypergraph V) (r s : ℕ) :
    H.genKneserHypergraph r s = ⟨E(H),
      {F : Set (Set V) |
        F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧
          F.Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).encard ≤ (s : ℕ∞)},
      fun _ hF ↦ hF.1⟩ := by rfl

@[simp]
theorem genKneserHypergraph_vertexSet (H : Hypergraph V) (r s : ℕ) :
    V(H.genKneserHypergraph r s) = E(H) := by rfl

/-- Explicit description of the hyperedge set of `H.genKneserHypergraph r s`. -/
theorem genKneserHypergraph_edgeSet (H : Hypergraph V) (r s : ℕ) :
    E(H.genKneserHypergraph r s) =
      {F : Set (Set V) |
        F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧
          F.Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).encard ≤ (s : ℕ∞)} := by rfl

@[simp, grind =]
theorem mem_genKneserHypergraph_edgeSet_iff {H : Hypergraph V} {r s : ℕ} {F : Set (Set V)} :
    F ∈ E(H.genKneserHypergraph r s) ↔
      F ⊆ E(H) ∧ F.Finite ∧ F.ncard = r ∧
        F.Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).encard ≤ (s : ℕ∞) := by rfl

/-- Every generalized Kneser hypergraph `H.genKneserHypergraph r s` is `r`-uniform. -/
theorem isUniform_genKneserHypergraph (H : Hypergraph V) (r s : ℕ) :
    (H.genKneserHypergraph r s).IsUniform r :=
  fun _ hF ↦ ⟨(mem_genKneserHypergraph_edgeSet_iff.mp hF).2.1,
    (mem_genKneserHypergraph_edgeSet_iff.mp hF).2.2.1⟩

/-- For `1 ≤ r`, `H.genKneserHypergraph r s` has nonempty hyperedges. -/
theorem hasNonemptyEdges_genKneserHypergraph (H : Hypergraph V) {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) : (H.genKneserHypergraph r s).HasNonemptyEdges :=
  (H.isUniform_genKneserHypergraph r s).hasNonemptyEdges hr

/-- At `s = 0`, `H.genKneserHypergraph r 0` equals `H.kneserHypergraph r`. -/
@[simp]
theorem genKneserHypergraph_zero (H : Hypergraph V) (r : ℕ) :
    H.genKneserHypergraph r 0 = H.kneserHypergraph r := by
  ext x
  · rfl
  · simp only [mem_genKneserHypergraph_edgeSet_iff, mem_kneserHypergraph_edgeSet_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    simp [Set.Pairwise, Set.disjoint_iff_inter_eq_empty]

/-- Symmetric bridge rewriting `H.kneserHypergraph r` as `H.genKneserHypergraph r 0`. -/
theorem kneserHypergraph_eq_genKneserHypergraph_zero (H : Hypergraph V) (r : ℕ) :
    H.kneserHypergraph r = H.genKneserHypergraph r 0 :=
  (H.genKneserHypergraph_zero r).symm

/-- Monotonicity of `H.genKneserHypergraph r s` in `s` as a subhypergraph. -/
theorem isSubhypergraph_genKneserHypergraph_of_le (H : Hypergraph V) (r : ℕ) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) :
    (H.genKneserHypergraph r s₁).IsSubhypergraph (H.genKneserHypergraph r s₂) := by
  rw [isSubhypergraph_iff]
  refine ⟨Set.Subset.rfl, fun F hF ↦ ?_⟩
  rw [mem_genKneserHypergraph_edgeSet_iff] at hF ⊢
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.mono' fun e₁ e₂ hle ↦ hle.trans (Nat.cast_le.mpr hs)⟩

/-- Monotonicity of `(H.genKneserHypergraph r s).chromaticNumber` in `s`. -/
theorem chromaticNumber_genKneserHypergraph_mono_right (H : Hypergraph V) (r : ℕ) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) :
    (H.genKneserHypergraph r s₁).chromaticNumber ≤
      (H.genKneserHypergraph r s₂).chromaticNumber :=
  (H.isSubhypergraph_genKneserHypergraph_of_le r hs).chromaticNumber_le

/-- For `2 ≤ r` and finite `E(H)`, `H.genKneserHypergraph r s` is colorable with `E(H).ncard`
colors. -/
theorem colorable_genKneserHypergraph_ncard_edgeSet {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (s : ℕ) (hE : E(H).Finite) : (H.genKneserHypergraph r s).Colorable E(H).ncard :=
  colorable_ncard_vertexSet_of_forall_two_le_ncard hE fun _ hF ↦
    (mem_genKneserHypergraph_edgeSet_iff.mp hF).2.2.1 ▸ hr

/-- For `2 ≤ r` and finite `E(H)`, `(H.genKneserHypergraph r s).chromaticNumber ≠ ⊤`. -/
theorem chromaticNumber_genKneserHypergraph_ne_top {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r)
    (s : ℕ) (hE : E(H).Finite) : (H.genKneserHypergraph r s).chromaticNumber ≠ ⊤ :=
  (colorable_genKneserHypergraph_ncard_edgeSet hr s hE).chromaticNumber_ne_top

/-- For `2 ≤ r` and finite `E(H)`, `↑((H.genKneserHypergraph r s).chromaticNum)` equals
`(H.genKneserHypergraph r s).chromaticNumber`. -/
theorem cast_chromaticNum_genKneserHypergraph {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (s : ℕ)
    (hE : E(H).Finite) :
    ((H.genKneserHypergraph r s).chromaticNum : ℕ∞) =
      (H.genKneserHypergraph r s).chromaticNumber :=
  (colorable_genKneserHypergraph_ncard_edgeSet hr s hE).cast_chromaticNum_eq

/-- For `1 ≤ r`, `(H.genKneserHypergraph r s).chromaticNumber = 0` iff `E(H) = ∅`. -/
theorem chromaticNumber_genKneserHypergraph_eq_zero_iff {H : Hypergraph V} {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) : (H.genKneserHypergraph r s).chromaticNumber = 0 ↔ E(H) = ∅ :=
  (H.hasNonemptyEdges_genKneserHypergraph hr s).chromaticNumber_eq_zero_iff

/-- `(H.genKneserHypergraph r s).chromaticNumber = 1` iff `E(H)` is nonempty and no `r`-element
subfamily has pairwise intersections of extended cardinality at most `s`. -/
theorem chromaticNumber_genKneserHypergraph_eq_one_iff {H : Hypergraph V} {r s : ℕ} :
    (H.genKneserHypergraph r s).chromaticNumber = 1 ↔
      E(H).Nonempty ∧ ∀ F ⊆ E(H), F.Finite → F.ncard = r →
        ¬ F.Pairwise fun e₁ e₂ ↦ (e₁ ∩ e₂).encard ≤ (s : ℕ∞) := by
  rw [chromaticNumber_eq_one_iff, genKneserHypergraph_vertexSet, Set.eq_empty_iff_forall_notMem]
  refine and_congr_right fun _ ↦ ?_
  simp only [mem_genKneserHypergraph_edgeSet_iff]
  exact ⟨fun h F hF hfin hcard hp ↦ h F ⟨hF, hfin, hcard, hp⟩,
    fun h F ⟨hF, hfin, hcard, hp⟩ ↦ h F hF hfin hcard hp⟩

end GeneralizedKneserHypergraph

section ChromaticTools

/-- Pulling back a proper `k`-coloring along a vertex map `φ : V(H₁) → V(H₂)` that sends every
hyperedge `e₁ ∈ E(H₁)` to a hyperedge `e₂ ∈ E(H₂)` supported on the image of `e₁`. -/
theorem Colorable.of_pullback {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂} {k : ℕ}
    (φ : V(H₁) → V(H₂))
    (hmap : ∀ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂),
      ∀ y : V(H₂), (y : V₂) ∈ e₂ → ∃ x : V(H₁), (x : V₁) ∈ e₁ ∧ φ x = y)
    (hc : H₂.Colorable k) : H₁.Colorable k := by
  rw [colorable_iff] at hc ⊢
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun x ↦ c (φ x), fun e₁ he₁ ↦ ?_⟩
  obtain ⟨e₂, he₂, hpre⟩ := hmap e₁ he₁
  obtain ⟨y₁, hy₁e₂, y₂, hy₂e₂, hyne⟩ := hc e₂ he₂
  obtain ⟨x₁, hx₁e₁, hφx₁⟩ := hpre y₁ hy₁e₂
  obtain ⟨x₂, hx₂e₁, hφx₂⟩ := hpre y₂ hy₂e₂
  exact ⟨x₁, hx₁e₁, x₂, hx₂e₁, by simpa [hφx₁, hφx₂] using hyne⟩

/-- Chromatic-number monotonicity along an edge-pullback map `φ : V(H₁) → V(H₂)`. -/
theorem chromaticNumber_le_of_pullback {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : V(H₁) → V(H₂))
    (hmap : ∀ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂),
      ∀ y : V(H₂), (y : V₂) ∈ e₂ → ∃ x : V(H₁), (x : V₁) ∈ e₁ ∧ φ x = y) :
    H₁.chromaticNumber ≤ H₂.chromaticNumber :=
  le_chromaticNumber_iff_colorable.mpr fun _ hc ↦ (hc.of_pullback φ hmap).chromaticNumber_le

/-- Chromatic-number invariance under a vertex equivalence `φ : V(H₁) ≃ V(H₂)` preserving
hyperedge images in both directions. -/
theorem chromaticNumber_eq_of_vertexEquiv {V₁ V₂ : Type*} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
    (φ : V(H₁) ≃ V(H₂))
    (hfwd : ∀ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂),
      ∀ y : V(H₂), (y : V₂) ∈ e₂ → ∃ x : V(H₁), (x : V₁) ∈ e₁ ∧ φ x = y)
    (hbwd : ∀ e₂ ∈ E(H₂), ∃ e₁ ∈ E(H₁),
      ∀ x : V(H₁), (x : V₁) ∈ e₁ → ∃ y : V(H₂), (y : V₂) ∈ e₂ ∧ φ.symm y = x) :
    H₁.chromaticNumber = H₂.chromaticNumber :=
  le_antisymm (chromaticNumber_le_of_pullback φ hfwd)
    (chromaticNumber_le_of_pullback φ.symm hbwd)

/-- Every `2`-uniform hypergraph `G` with finite vertex set `V(G)` in which all distinct vertices
form an edge `{u, v} ∈ E(G)` has extended chromatic number `V(G).ncard`. -/
theorem chromaticNumber_eq_ncard_of_all_pairs_edge {V : Type*} {G : Hypergraph V}
    (hV : V(G).Finite) (hu : G.IsUniform 2)
    (hall : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ({u, v} : Set V) ∈ E(G)) :
    G.chromaticNumber = (V(G).ncard : ℕ∞) := by
  have hcol : G.Colorable V(G).ncard :=
    colorable_ncard_vertexSet_of_forall_two_le_ncard hV fun e he ↦ (hu.ncard_eq he).ge
  refine le_antisymm hcol.chromaticNumber_le (le_chromaticNumber_iff_colorable.mpr fun k hck ↦ ?_)
  rw [Nat.cast_le]
  by_contra! hlt
  rw [colorable_iff] at hck
  obtain ⟨c, hc⟩ := hck
  let _ : Fintype V(G) := hV.fintype
  have hcard : Fintype.card (Fin k) < Fintype.card V(G) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hlt
  obtain ⟨u, v, huv, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
  have he : ({(u : V), (v : V)} : Set V) ∈ E(G) :=
    hall u.val u.property v.val v.property fun h ↦ huv (Subtype.ext h)
  obtain ⟨x, hx, y, hy, hxy⟩ := hc _ he
  have hcx : c x = c u := by
    rcases hx with hxu | hxv
    · exact congrArg c (Subtype.ext hxu)
    · rw [Set.mem_singleton_iff] at hxv
      exact (congrArg c (Subtype.ext hxv)).trans hceq.symm
  have hcy : c y = c u := by
    rcases hy with hyu | hyv
    · exact congrArg c (Subtype.ext hyu)
    · rw [Set.mem_singleton_iff] at hyv
      exact (congrArg c (Subtype.ext hyv)).trans hceq.symm
  exact hxy (hcx.trans hcy.symm)

/-- Natural-number chromatic number of a finite complete `2`-uniform hypergraph. -/
theorem chromaticNum_eq_ncard_of_all_pairs_edge {V : Type*} {G : Hypergraph V}
    (hV : V(G).Finite) (hu : G.IsUniform 2)
    (hall : ∀ u ∈ V(G), ∀ v ∈ V(G), u ≠ v → ({u, v} : Set V) ∈ E(G)) :
    G.chromaticNum = V(G).ncard := by
  have hcol : G.Colorable V(G).ncard :=
    colorable_ncard_vertexSet_of_forall_two_le_ncard hV fun e he ↦ (hu.ncard_eq he).ge
  rw [← Nat.cast_inj (R := ℕ∞), hcol.cast_chromaticNum_eq]
  exact chromaticNumber_eq_ncard_of_all_pairs_edge hV hu hall

end ChromaticTools

/-! ### 3. Generalized `s`-th `r`-Colorability and Equitable Defects -/

section GeneralizedDefects

variable {V : Type*}

/-- A subset `S ⊆ V(H)` admits an `(r, s)`-coloring partition on `V(H) \ S` if there exists a
partition `X : Fin r → Set V` of `V(H) \ S` (allowing empty parts) such that `¬ e.AlmostSubset s
(X i)` for every hyperedge `e ∈ E(H)` and every color `i : Fin r`. -/
def GenColorableAfter (H : Hypergraph V) (r s : ℕ) (S : Set V) : Prop :=
  ∃ X : Fin r → Set V,
    Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
      ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i)

lemma genColorableAfter_def (H : Hypergraph V) (r s : ℕ) (S : Set V) :
    H.GenColorableAfter r s S =
      (∃ X : Fin r → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
          ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i)) := by rfl

@[grind =]
theorem genColorableAfter_iff {H : Hypergraph V} {r s : ℕ} {S : Set V} :
    H.GenColorableAfter r s S ↔
      ∃ X : Fin r → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
          ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i) := by rfl

/-- A subset `S ⊆ V(H)` admits an *equitable* `(r, s)`-coloring partition on `V(H) \ S` if there
exists an `(r, s)`-coloring partition `X : Fin r → Set V` of `V(H) \ S` whose parts satisfy
`(X i).encard ≤ (X j).encard + 1` for all `i, j : Fin r`. -/
def GenEquitablyColorableAfter (H : Hypergraph V) (r s : ℕ) (S : Set V) : Prop :=
  ∃ X : Fin r → Set V,
    Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
      (∀ i j : Fin r, (X i).encard ≤ (X j).encard + 1) ∧
      ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i)

lemma genEquitablyColorableAfter_def (H : Hypergraph V) (r s : ℕ) (S : Set V) :
    H.GenEquitablyColorableAfter r s S =
      (∃ X : Fin r → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
          (∀ i j : Fin r, (X i).encard ≤ (X j).encard + 1) ∧
          ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i)) := by rfl

@[grind =]
theorem genEquitablyColorableAfter_iff {H : Hypergraph V} {r s : ℕ} {S : Set V} :
    H.GenEquitablyColorableAfter r s S ↔
      ∃ X : Fin r → Set V,
        Pairwise (Disjoint on X) ∧ (⋃ i : Fin r, X i) = V(H) \ S ∧
          (∀ i j : Fin r, (X i).encard ≤ (X j).encard + 1) ∧
          ∀ e ∈ E(H), ∀ i : Fin r, ¬ e.AlmostSubset s (X i) := by rfl

/-- Every equitable `(r, s)`-coloring partition after deleting `S` yields an `(r, s)`-coloring
partition after deleting `S`. -/
theorem GenEquitablyColorableAfter.genColorableAfter {H : Hypergraph V} {r s : ℕ} {S : Set V}
    (h : H.GenEquitablyColorableAfter r s S) : H.GenColorableAfter r s S := by
  rw [genEquitablyColorableAfter_iff] at h
  rw [genColorableAfter_iff]
  obtain ⟨X, hdisj, hunion, _, hno⟩ := h
  exact ⟨X, hdisj, hunion, hno⟩

/-- Antitonicity of `GenColorableAfter` in `s`. -/
theorem GenColorableAfter.anti_s {H : Hypergraph V} {r s₁ s₂ : ℕ} {S : Set V} (hs : s₁ ≤ s₂)
    (h : H.GenColorableAfter r s₂ S) : H.GenColorableAfter r s₁ S := by
  rw [genColorableAfter_iff] at h ⊢
  obtain ⟨X, hdisj, hunion, hno⟩ := h
  exact ⟨X, hdisj, hunion, fun e he i hsub ↦ hno e he i (hsub.mono hs)⟩

/-- Antitonicity of `GenEquitablyColorableAfter` in `s`. -/
theorem GenEquitablyColorableAfter.anti_s {H : Hypergraph V} {r s₁ s₂ : ℕ} {S : Set V}
    (hs : s₁ ≤ s₂) (h : H.GenEquitablyColorableAfter r s₂ S) :
    H.GenEquitablyColorableAfter r s₁ S := by
  rw [genEquitablyColorableAfter_iff] at h ⊢
  obtain ⟨X, hdisj, hunion, hbal, hno⟩ := h
  exact ⟨X, hdisj, hunion, hbal, fun e he i hsub ↦ hno e he i (hsub.mono hs)⟩

/-- When `H.HasEdgeEncardGt s`, deleting all of `V(H)` leaves empty parts witnessing
`GenEquitablyColorableAfter`. -/
theorem genEquitablyColorableAfter_self_of_hasEdgeEncardGt {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) : H.GenEquitablyColorableAfter r s V(H) := by
  rw [genEquitablyColorableAfter_iff]
  refine ⟨fun _ ↦ ∅, fun _ _ _ ↦ Set.disjoint_empty _, by simp, by simp, fun e he _ ↦ ?_⟩
  rw [Set.almostSubset_empty_iff, not_le]
  exact hgt e he

/-- When `H.HasEdgeEncardGt s`, deleting all of `V(H)` witnesses `GenColorableAfter`. -/
theorem genColorableAfter_self_of_hasEdgeEncardGt {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) : H.GenColorableAfter r s V(H) :=
  (genEquitablyColorableAfter_self_of_hasEdgeEncardGt hgt).genColorableAfter

/-- At `s = 0`, for nonempty hyperedges, `H.GenColorableAfter r 0 S` is equivalent to
`(H.deleteVertices S).Colorable r`. -/
theorem genColorableAfter_zero_iff {H : Hypergraph V} {r : ℕ} {S : Set V}
    (hne : H.HasNonemptyEdges) :
    H.GenColorableAfter r 0 S ↔ (H.deleteVertices S).Colorable r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [colorable_zero_iff, genColorableAfter_iff]
    constructor
    · rintro ⟨X, _, hunion, _⟩
      have hV0 : V(H) \ S = ∅ := by simpa using hunion.symm
      refine Hypergraph.ext ?_ ?_
      · simpa [deleteVertices_vertexSet] using hV0
      · simp only [bot_edgeSet, Set.eq_empty_iff_forall_notMem, mem_deleteVertices_edgeSet_iff]
        rintro e ⟨he, hdisj⟩
        obtain ⟨x, hxe⟩ := hne e he
        have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hxe
        have hxS : x ∉ S := Set.disjoint_left.mp hdisj hxe
        exact (Set.ext_iff.mp hV0 x).mp ⟨hxV, hxS⟩
    · intro hbot
      have hV0 : V(H) \ S = ∅ := by simpa [deleteVertices_vertexSet] using congrArg vertexSet hbot
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hV0], fun _ _ i ↦ i.elim0⟩
  · rw [genColorableAfter_iff, colorable_iff]
    constructor
    · rintro ⟨X, hdisj, hunion, hno⟩
      classical
      have hV_mem : ∀ v : V(H.deleteVertices S), (v : V) ∈ ⋃ i : Fin r, X i := fun v ↦ by
        rw [hunion]; exact v.property
      choose c hc using fun v : V(H.deleteVertices S) ↦ Set.mem_iUnion.mp (hV_mem v)
      have hc_iff : ∀ (v : V(H.deleteVertices S)) (i : Fin r), c v = i ↔ (v : V) ∈ X i :=
        fun v i ↦ ⟨fun h ↦ h ▸ hc v, fun hvi ↦ Classical.byContradiction fun hne_i ↦
          Set.disjoint_left.mp (hdisj hne_i) (hc v) hvi⟩
      refine ⟨c, fun e he ↦ ?_⟩
      obtain ⟨heH, hdisjS⟩ := mem_deleteVertices_edgeSet_iff.mp he
      have hne_sub : ¬ e ⊆ X ⟨0, hr⟩ := by simpa [Set.almostSubset_zero_iff] using hno e heH ⟨0, hr⟩
      obtain ⟨u₀, hu₀e, _⟩ := Set.not_subset.mp hne_sub
      have hu₀V : u₀ ∈ V(H.deleteVertices S) :=
        ⟨H.mem_vertexSet_of_mem_edgeSet heH hu₀e, Set.disjoint_left.mp hdisjS hu₀e⟩
      let u : V(H.deleteVertices S) := ⟨u₀, hu₀V⟩
      have hne_sub_cu : ¬ e ⊆ X (c u) := by
        simpa [Set.almostSubset_zero_iff] using hno e heH (c u)
      obtain ⟨v₀, hv₀e, hv₀n⟩ := Set.not_subset.mp hne_sub_cu
      have hv₀V : v₀ ∈ V(H.deleteVertices S) :=
        ⟨H.mem_vertexSet_of_mem_edgeSet heH hv₀e, Set.disjoint_left.mp hdisjS hv₀e⟩
      exact ⟨u, hu₀e, ⟨v₀, hv₀V⟩, hv₀e, fun hEq ↦ hv₀n ((hc_iff ⟨v₀, hv₀V⟩ (c u)).mp hEq.symm)⟩
    · rintro ⟨c, hc⟩
      let X : Fin r → Set V := fun i ↦ Subtype.val '' {v : V(H.deleteVertices S) | c v = i}
      refine ⟨X, ?_, ?_, fun e he i hsub ↦ ?_⟩
      · intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, huw⟩
        exact hij (hu.symm.trans ((Subtype.ext huw.symm : u = w) ▸ hw))
      · ext x
        simp only [Set.mem_iUnion, X, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
          deleteVertices_vertexSet]
        exact ⟨fun ⟨_, _, hx, _, rfl⟩ ↦ hx, fun hx ↦ ⟨c ⟨x, hx⟩, x, hx, rfl, rfl⟩⟩
      · rw [Set.almostSubset_zero_iff] at hsub
        have hdisjS : Disjoint e S := by
          rw [Set.disjoint_left]
          intro x hxe hxS
          obtain ⟨v, _, hvx⟩ := hsub hxe
          exact v.property.2 (hvx ▸ hxS)
        obtain ⟨u, hue, v, hve, hne_c⟩ := hc e (mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisjS⟩)
        obtain ⟨u', hu', hux⟩ := hsub hue
        obtain ⟨v', hv', hvx⟩ := hsub hve
        exact hne_c (((Subtype.ext hux : u' = u) ▸ hu').trans
          ((Subtype.ext hvx : v' = v) ▸ hv').symm)

private lemma encard_image_subtype_val_eq {W : Set V} (P : Set W) :
    (Subtype.val '' P).encard = P.encard :=
  Subtype.val_injective.encard_image P

/-- At `s = 0`, for nonempty hyperedges, `H.GenEquitablyColorableAfter r 0 S` is equivalent to
`(H.deleteVertices S).EquitablyColorable r`. -/
theorem genEquitablyColorableAfter_zero_iff {H : Hypergraph V} {r : ℕ} {S : Set V}
    (hne : H.HasNonemptyEdges) :
    H.GenEquitablyColorableAfter r 0 S ↔ (H.deleteVertices S).EquitablyColorable r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · constructor
    · intro h
      have hc : (H.deleteVertices S).Colorable 0 :=
        (genColorableAfter_zero_iff hne).mp h.genColorableAfter
      rw [colorable_zero_iff] at hc
      exact hc ▸ bot_equitablyColorable 0
    · intro heq
      have hc : (H.deleteVertices S).Colorable 0 := heq.colorable
      rw [colorable_zero_iff] at hc
      have hV0 : V(H) \ S = ∅ := by simpa [deleteVertices_vertexSet] using congrArg vertexSet hc
      rw [genEquitablyColorableAfter_iff]
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp [hV0], fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  · rw [genEquitablyColorableAfter_iff, equitablyColorable_iff]
    constructor
    · rintro ⟨X, hdisj, hunion, hbal, hno⟩
      classical
      have hV_mem : ∀ v : V(H.deleteVertices S), (v : V) ∈ ⋃ i : Fin r, X i := fun v ↦ by
        rw [hunion]; exact v.property
      choose c hc using fun v : V(H.deleteVertices S) ↦ Set.mem_iUnion.mp (hV_mem v)
      have hc_iff : ∀ (v : V(H.deleteVertices S)) (i : Fin r), c v = i ↔ (v : V) ∈ X i :=
        fun v i ↦ ⟨fun h ↦ h ▸ hc v, fun hvi ↦ Classical.byContradiction fun hne_i ↦
          Set.disjoint_left.mp (hdisj hne_i) (hc v) hvi⟩
      have hX_sub : ∀ i : Fin r, X i ⊆ V(H) \ S := fun i x hx ↦ by
        rw [← hunion]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
      have himg : ∀ i : Fin r, Subtype.val '' {v : V(H.deleteVertices S) | c v = i} = X i :=
        fun i ↦ by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, deleteVertices_vertexSet]
          exact ⟨fun ⟨_, _, hxc, rfl⟩ ↦ (hc_iff _ i).mp hxc,
            fun hxi ↦ ⟨x, hX_sub i hxi, (hc_iff _ i).mpr hxi, rfl⟩⟩
      refine ⟨c, ?_, fun i j ↦ ?_⟩
      · intro e he
        obtain ⟨heH, hdisjS⟩ := mem_deleteVertices_edgeSet_iff.mp he
        have hne_sub : ¬ e ⊆ X ⟨0, hr⟩ := by
          simpa [Set.almostSubset_zero_iff] using hno e heH ⟨0, hr⟩
        obtain ⟨u₀, hu₀e, _⟩ := Set.not_subset.mp hne_sub
        have hu₀V : u₀ ∈ V(H.deleteVertices S) :=
          ⟨H.mem_vertexSet_of_mem_edgeSet heH hu₀e, Set.disjoint_left.mp hdisjS hu₀e⟩
        let u : V(H.deleteVertices S) := ⟨u₀, hu₀V⟩
        have hne_sub_cu : ¬ e ⊆ X (c u) := by
          simpa [Set.almostSubset_zero_iff] using hno e heH (c u)
        obtain ⟨v₀, hv₀e, hv₀n⟩ := Set.not_subset.mp hne_sub_cu
        have hv₀V : v₀ ∈ V(H.deleteVertices S) :=
          ⟨H.mem_vertexSet_of_mem_edgeSet heH hv₀e, Set.disjoint_left.mp hdisjS hv₀e⟩
        exact ⟨u, hu₀e, ⟨v₀, hv₀V⟩, hv₀e, fun hEq ↦ hv₀n ((hc_iff ⟨v₀, hv₀V⟩ (c u)).mp hEq.symm)⟩
      · rw [← encard_image_subtype_val_eq, ← encard_image_subtype_val_eq, himg i, himg j]
        exact hbal i j
    · rintro ⟨c, hprop, hbal⟩
      let X : Fin r → Set V := fun i ↦ Subtype.val '' {v : V(H.deleteVertices S) | c v = i}
      refine ⟨X, ?_, ?_, fun i j ↦ ?_, fun e he i hsub ↦ ?_⟩
      · intro i j hij
        rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, huw⟩
        exact hij (hu.symm.trans ((Subtype.ext huw.symm : u = w) ▸ hw))
      · ext x
        simp only [Set.mem_iUnion, X, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
          deleteVertices_vertexSet]
        exact ⟨fun ⟨_, _, hx, _, rfl⟩ ↦ hx, fun hx ↦ ⟨c ⟨x, hx⟩, x, hx, rfl, rfl⟩⟩
      · rw [encard_image_subtype_val_eq, encard_image_subtype_val_eq]
        exact hbal i j
      · rw [Set.almostSubset_zero_iff] at hsub
        have hdisjS : Disjoint e S := by
          rw [Set.disjoint_left]
          intro x hxe hxS
          obtain ⟨v, _, hvx⟩ := hsub hxe
          exact v.property.2 (hvx ▸ hxS)
        obtain ⟨u, hue, v, hve, hne_c⟩ :=
          hprop e (mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisjS⟩)
        obtain ⟨u', hu', hux⟩ := hsub hue
        obtain ⟨v', hv', hvx⟩ := hsub hve
        exact hne_c (((Subtype.ext hux : u' = u) ▸ hu').trans
          ((Subtype.ext hvx : v' = v) ▸ hv').symm)

/-- The *$s$-th $r$-colorability defect* `cd^r(H, s)` of a hypergraph `H`: the minimum natural
cardinality of a vertex subset `S ⊆ V(H)` admitting an `(r, s)`-coloring partition of `V(H) \ S`.
At `s = 0` with `H.HasNonemptyEdges`, this equals `H.colorabilityDefect r`. -/
noncomputable def genColorabilityDefect (H : Hypergraph V) (r s : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenColorableAfter r s S}

lemma genColorabilityDefect_def (H : Hypergraph V) (r s : ℕ) :
    H.genColorabilityDefect r s =
      sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenColorableAfter r s S} := by rfl

/-- The *equitable $s$-th $r$-colorability defect* `ecd^r(H, s)` of a hypergraph `H`: the minimum
natural cardinality of a vertex subset `S ⊆ V(H)` admitting an equitable `(r, s)`-coloring
partition of `V(H) \ S`. At `s = 0` with `H.HasNonemptyEdges`, this equals
`H.equitableColorabilityDefect r`. -/
noncomputable def genEquitableColorabilityDefect (H : Hypergraph V) (r s : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenEquitablyColorableAfter r s S}

lemma genEquitableColorabilityDefect_def (H : Hypergraph V) (r s : ℕ) :
    H.genEquitableColorabilityDefect r s =
      sInf {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenEquitablyColorableAfter r s S} := by rfl

/-- At `s = 0`, `H.genColorabilityDefect r 0 = H.colorabilityDefect r` whenever
`H.HasNonemptyEdges`. -/
theorem genColorabilityDefect_zero {H : Hypergraph V} (hne : H.HasNonemptyEdges) (r : ℕ) :
    H.genColorabilityDefect r 0 = H.colorabilityDefect r := by
  rw [genColorabilityDefect_def, colorabilityDefect_def]
  congr 1; ext d
  exact exists_congr fun S ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ genColorableAfter_zero_iff hne

/-- At `s = 0`, `H.genEquitableColorabilityDefect r 0 = H.equitableColorabilityDefect r` whenever
`H.HasNonemptyEdges`. -/
theorem genEquitableColorabilityDefect_zero {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (r : ℕ) :
    H.genEquitableColorabilityDefect r 0 = H.equitableColorabilityDefect r := by
  rw [genEquitableColorabilityDefect_def, equitableColorabilityDefect_def]
  congr 1; ext d
  exact exists_congr fun S ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ genEquitablyColorableAfter_zero_iff hne

/-- Attainment of `H.genColorabilityDefect r s` when `H.HasEdgeEncardGt s`. -/
theorem exists_subset_ncard_eq_genColorabilityDefect {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) :
    ∃ S ⊆ V(H), S.ncard = H.genColorabilityDefect r s ∧ H.GenColorableAfter r s S := by
  rw [genColorabilityDefect_def]
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenColorableAfter r s S})
    ⟨V(H).ncard, V(H), Set.Subset.rfl, rfl, genColorableAfter_self_of_hasEdgeEncardGt hgt⟩

/-- Attainment of `H.genEquitableColorabilityDefect r s` when `H.HasEdgeEncardGt s`. -/
theorem exists_subset_ncard_eq_genEquitableColorabilityDefect {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) :
    ∃ S ⊆ V(H), S.ncard = H.genEquitableColorabilityDefect r s ∧
      H.GenEquitablyColorableAfter r s S := by
  rw [genEquitableColorabilityDefect_def]
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ S ⊆ V(H), S.ncard = d ∧ H.GenEquitablyColorableAfter r s S})
    ⟨V(H).ncard, V(H), Set.Subset.rfl, rfl, genEquitablyColorableAfter_self_of_hasEdgeEncardGt hgt⟩

/-- Upper bound on `H.genColorabilityDefect r s` from any witness `S ⊆ V(H)`. -/
theorem genColorabilityDefect_le_ncard {H : Hypergraph V} {r s : ℕ} {S : Set V}
    (hS : S ⊆ V(H)) (hc : H.GenColorableAfter r s S) :
    H.genColorabilityDefect r s ≤ S.ncard := by
  rw [genColorabilityDefect_def]
  exact Nat.sInf_le ⟨S, hS, rfl, hc⟩

/-- Upper bound on `H.genEquitableColorabilityDefect r s` from any equitable witness `S ⊆ V(H)`. -/
theorem genEquitableColorabilityDefect_le_ncard {H : Hypergraph V} {r s : ℕ} {S : Set V}
    (hS : S ⊆ V(H)) (hc : H.GenEquitablyColorableAfter r s S) :
    H.genEquitableColorabilityDefect r s ≤ S.ncard := by
  rw [genEquitableColorabilityDefect_def]
  exact Nat.sInf_le ⟨S, hS, rfl, hc⟩

/-- Lower bound on `H.genColorabilityDefect r s` when every witness `S ⊆ V(H)` has `d ≤ S.ncard`. -/
theorem le_genColorabilityDefect {H : Hypergraph V} {r s d : ℕ} (hgt : H.HasEdgeEncardGt s)
    (hle : ∀ S ⊆ V(H), H.GenColorableAfter r s S → d ≤ S.ncard) :
    d ≤ H.genColorabilityDefect r s := by
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_genColorabilityDefect (r := r) hgt
  exact hcard ▸ hle S hS hc

/-- Lower bound on `H.genEquitableColorabilityDefect r s` when every equitable witness `S ⊆ V(H)`
has `d ≤ S.ncard`. -/
theorem le_genEquitableColorabilityDefect {H : Hypergraph V} {r s d : ℕ}
    (hgt : H.HasEdgeEncardGt s)
    (hle : ∀ S ⊆ V(H), H.GenEquitablyColorableAfter r s S → d ≤ S.ncard) :
    d ≤ H.genEquitableColorabilityDefect r s := by
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_genEquitableColorabilityDefect (r := r) hgt
  exact hcard ▸ hle S hS hc

/-- If `H.HasEdgeEncardGt s`, then `H.genColorabilityDefect r s ≤ H.order`. -/
theorem genColorabilityDefect_le_order {H : Hypergraph V} {r s : ℕ} (hgt : H.HasEdgeEncardGt s) :
    H.genColorabilityDefect r s ≤ H.order :=
  genColorabilityDefect_le_ncard Set.Subset.rfl (genColorableAfter_self_of_hasEdgeEncardGt hgt)

/-- If `H.HasEdgeEncardGt s`, then `H.genEquitableColorabilityDefect r s ≤ H.order`. -/
theorem genEquitableColorabilityDefect_le_order {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) :
    H.genEquitableColorabilityDefect r s ≤ H.order :=
  genEquitableColorabilityDefect_le_ncard Set.Subset.rfl
    (genEquitablyColorableAfter_self_of_hasEdgeEncardGt hgt)

/-- For every hypergraph with `H.HasEdgeEncardGt s`, `cd^r(H, s) ≤ ecd^r(H, s)`. -/
theorem genColorabilityDefect_le_genEquitableColorabilityDefect {H : Hypergraph V} {r s : ℕ}
    (hgt : H.HasEdgeEncardGt s) :
    H.genColorabilityDefect r s ≤ H.genEquitableColorabilityDefect r s := by
  obtain ⟨S, hS, hcard, heq⟩ := exists_subset_ncard_eq_genEquitableColorabilityDefect (r := r) hgt
  exact hcard ▸ genColorabilityDefect_le_ncard hS heq.genColorableAfter

/-- Monotonicity of `H.genColorabilityDefect r s` in `s`: if `s₁ ≤ s₂` and `H.HasEdgeEncardGt s₂`,
then `cd^r(H, s₁) ≤ cd^r(H, s₂)`. -/
theorem genColorabilityDefect_mono_right {H : Hypergraph V} {r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (hgt : H.HasEdgeEncardGt s₂) :
    H.genColorabilityDefect r s₁ ≤ H.genColorabilityDefect r s₂ := by
  obtain ⟨S, hS, hcard, hc⟩ := exists_subset_ncard_eq_genColorabilityDefect (r := r) hgt
  exact hcard ▸ genColorabilityDefect_le_ncard hS (hc.anti_s hs)

/-- Monotonicity of `H.genEquitableColorabilityDefect r s` in `s`: if `s₁ ≤ s₂` and
`H.HasEdgeEncardGt s₂`, then `ecd^r(H, s₁) ≤ ecd^r(H, s₂)`. -/
theorem genEquitableColorabilityDefect_mono_right {H : Hypergraph V} {r s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (hgt : H.HasEdgeEncardGt s₂) :
    H.genEquitableColorabilityDefect r s₁ ≤ H.genEquitableColorabilityDefect r s₂ := by
  obtain ⟨S, hS, hcard, heq⟩ := exists_subset_ncard_eq_genEquitableColorabilityDefect (r := r) hgt
  exact hcard ▸ genEquitableColorabilityDefect_le_ncard hS (heq.anti_s hs)

/-- Antitonicity of `H.genColorabilityDefect r s` in the number of colors `r` when
`H.HasEdgeEncardGt s`. -/
theorem genColorabilityDefect_anti_left {H : Hypergraph V} {r₁ r₂ s : ℕ} (hr : r₁ ≤ r₂)
    (hgt : H.HasEdgeEncardGt s) :
    H.genColorabilityDefect r₂ s ≤ H.genColorabilityDefect r₁ s := by
  obtain ⟨S, hS, hcard, hgc⟩ := exists_subset_ncard_eq_genColorabilityDefect (r := r₁) hgt
  rw [genColorableAfter_iff] at hgc
  obtain ⟨X, hdisj, hunion, hno⟩ := hgc
  refine hcard ▸ genColorabilityDefect_le_ncard hS ?_
  rw [genColorableAfter_iff]
  classical
  let Y : Fin r₂ → Set V := fun j ↦ if h : j.val < r₁ then X ⟨j.val, h⟩ else ∅
  refine ⟨Y, fun j₁ j₂ hne ↦ ?_, ?_, fun e he j ↦ ?_⟩
  · dsimp only [Function.onFun, Y]
    split_ifs with h₁ h₂
    · exact hdisj (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
  · ext x
    simp only [Set.mem_iUnion, Y]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with h
      · rw [← hunion]; exact Set.mem_iUnion.mpr ⟨⟨j.val, h⟩, hj⟩
      · exact False.elim hj
    · intro hx
      rw [← hunion] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      refine ⟨Fin.castLE hr i, ?_⟩
      simpa [i.isLt] using hi
  · dsimp only [Y]
    split_ifs with h
    · exact hno e he ⟨j.val, h⟩
    · rw [Set.almostSubset_empty_iff, not_le]; exact hgt e he

@[simp]
theorem bot_genColorabilityDefect (r s : ℕ) : (⊥ : Hypergraph V).genColorabilityDefect r s = 0 :=
  Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    genColorabilityDefect_le_order (H := (⊥ : Hypergraph V)) (bot_hasEdgeEncardGt s))

@[simp]
theorem bot_genEquitableColorabilityDefect (r s : ℕ) :
    (⊥ : Hypergraph V).genEquitableColorabilityDefect r s = 0 :=
  Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    genEquitableColorabilityDefect_le_order (H := (⊥ : Hypergraph V)) (bot_hasEdgeEncardGt s))

@[simp]
theorem trivialOn_genColorabilityDefect (X : Set V) {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    (trivialOn X).genColorabilityDefect r s = 0 := by
  refine Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    genColorabilityDefect_le_ncard (Set.empty_subset _) ?_)
  rw [genColorableAfter_iff]
  refine ⟨fun i ↦ if i.val = 0 then X else ∅, fun i j hij ↦ ?_, ?_, fun _ he ↦ False.elim he⟩
  · dsimp only [Function.onFun]
    split_ifs with hi hj
    · exact (hij (Fin.ext (hi.trans hj.symm))).elim
    · exact Set.disjoint_empty _
    · exact Set.empty_disjoint _
    · exact Set.disjoint_empty _
  · ext x
    simp only [Set.mem_iUnion, trivialOn_vertexSet, Set.sdiff_empty]
    exact ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi with h; exacts [hi, False.elim hi],
      fun hx ↦ ⟨⟨0, hr⟩, by simpa using hx⟩⟩

@[simp]
theorem trivialOn_genEquitableColorabilityDefect {X : Set V} (hX : X.Finite) {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) : (trivialOn X).genEquitableColorabilityDefect r s = 0 := by
  refine Nat.eq_zero_of_le_zero ((Set.ncard_empty V) ▸
    genEquitableColorabilityDefect_le_ncard (Set.empty_subset _) ?_)
  have heq : ((trivialOn X).deleteVertices ∅).EquitablyColorable r := by
    simpa using trivialOn_equitablyColorable hX hr
  have hgen := (genEquitablyColorableAfter_zero_iff (H := trivialOn X) (S := ∅)
    (hasNonemptyEdges_iff_empty_notMem.mpr (by simp))).mpr heq
  rw [genEquitablyColorableAfter_iff] at hgen ⊢
  obtain ⟨Y, hdisj, hunion, hbal, _⟩ := hgen
  exact ⟨Y, hdisj, hunion, hbal, fun _ he ↦ False.elim he⟩

end GeneralizedDefects

/-! ### 4. Concrete Witnesses and Separation Guards -/

section Witnesses

/-- On `completeUniform (Fin 4) 3`, all pairs of distinct `3`-subsets intersect in `2` vertices, so
`KG^2(K_4^3, 2)` is a complete `2`-uniform hypergraph of chromatic number `4` while `KG^2(K_4^3, 1)`
has no edges and chromatic number `1`. -/
theorem completeUniform_fin_four_three_witness :
    (completeUniform (Fin 4) 3).HasEdgeEncardGt 2 ∧
    ((completeUniform (Fin 4) 3).genKneserHypergraph 2 1).chromaticNumber = 1 ∧
    ((completeUniform (Fin 4) 3).genKneserHypergraph 2 2).chromaticNumber = 4 := by
  let H := completeUniform (Fin 4) 3
  have h012_card : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · exact (isUniform_completeUniform (Fin 4) 3).hasEdgeEncardGt_iff
      ⟨{0, 1, 2}, mem_completeUniform_edgeSet_iff.mpr ⟨Set.toFinite _, h012_card⟩⟩ |>.mpr
        (by decide)
  · rw [chromaticNumber_genKneserHypergraph_eq_one_iff]
    refine ⟨⟨{0, 1, 2}, mem_completeUniform_edgeSet_iff.mpr ⟨Set.toFinite _, h012_card⟩⟩, ?_⟩
    rintro F hFE hFfin hFcard hp
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := (Set.one_lt_ncard hFfin).mp (by omega : 1 < F.ncard)
    have hpair := hp he₁ he₂ hne
    have h1 := mem_completeUniform_edgeSet_iff.mp (hFE he₁)
    have h2 := mem_completeUniform_edgeSet_iff.mp (hFE he₂)
    have hunion_le : (e₁ ∪ e₂).ncard ≤ 4 := by
      have := Set.ncard_le_ncard (Set.subset_univ (e₁ ∪ e₂)) (Set.toFinite _)
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using this
    have hinter_ge : 2 ≤ (e₁ ∩ e₂).ncard := by
      have hsum := Set.ncard_union_add_ncard_inter e₁ e₂ h1.1 h2.1
      omega
    have hinter_le : (e₁ ∩ e₂).ncard ≤ 1 := by
      rw [← Nat.cast_le (α := ℕ∞), (h1.1.inter_of_left e₂).cast_ncard_eq]
      exact hpair
    omega
  · have hVfin : V(H.genKneserHypergraph 2 2).Finite := Set.toFinite _
    have hall : ∀ e₁ ∈ V(H.genKneserHypergraph 2 2), ∀ e₂ ∈ V(H.genKneserHypergraph 2 2),
        e₁ ≠ e₂ → ({e₁, e₂} : Set (Set (Fin 4))) ∈ E(H.genKneserHypergraph 2 2) := by
      intro e₁ he₁ e₂ he₂ hne
      rw [mem_genKneserHypergraph_edgeSet_iff]
      refine ⟨Set.pair_subset he₁ he₂, Set.toFinite _, Set.ncard_pair hne, ?_⟩
      intro a ha b hb hab
      have ha1 := mem_completeUniform_edgeSet_iff.mp (Set.pair_subset he₁ he₂ ha)
      have hb1 := mem_completeUniform_edgeSet_iff.mp (Set.pair_subset he₁ he₂ hb)
      have hss : a ∩ b ⊂ a := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun hEq ↦ by
        have hsub : a ⊆ b := hEq ▸ Set.inter_subset_right
        exact hab (Set.eq_of_subset_of_ncard_le hsub (by rw [ha1.2, hb1.2]) hb1.1)⟩
      have hlt : (a ∩ b).ncard < a.ncard := Set.ncard_lt_ncard hss ha1.1
      rw [← (ha1.1.inter_of_left b).cast_ncard_eq, Nat.cast_le]
      omega
    have heq := chromaticNumber_eq_ncard_of_all_pairs_edge hVfin
      (H.isUniform_genKneserHypergraph 2 2) hall
    have hEcard : E(H).ncard = 4 := by
      let f : Finset (Fin 4) → Set (Fin 4) := fun s ↦ (s : Set (Fin 4))
      have hf_inj : Function.Injective f := fun s₁ s₂ hEq ↦ Finset.coe_injective hEq
      have hbij : E(H) = f '' (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) :
          Set (Finset (Fin 4))) := by
        ext e; simp only [H, completeUniform_edgeSet, Set.mem_ofPred_eq, Set.mem_image,
          Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and, f]
        refine ⟨fun ⟨hfin, hcard⟩ ↦ ⟨hfin.toFinset, ?_, by simp⟩,
          fun ⟨s, hs, hse⟩ ↦ hse ▸ ⟨s.finite_toSet, by simpa using hs⟩⟩
        simpa [← Set.ncard_eq_toFinset_card e hfin] using hcard
      rw [hbij, hf_inj.injOn.ncard_image, Set.ncard_coe_finset, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      decide
    rwa [genKneserHypergraph_vertexSet, hEcard] at heq

end Witnesses

end Hypergraph
