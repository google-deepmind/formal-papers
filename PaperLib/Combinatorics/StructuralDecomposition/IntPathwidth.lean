module

public import PaperLib.Combinatorics.StructuralDecomposition.Linewidth
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Real.Cardinality

/-!
# Integer-Indexed Path Decompositions, Nowhere-Null Pruning, and Line-Width Helpers

This module extends `PaperLib.Combinatorics.StructuralDecomposition.Linewidth` with:

1. **Nowhere-null line decompositions (`SimpleGraph.IsNowhereNullLineDecomposition`)**: pruning
   empty bags on nonempty graphs, order duality on `Tᵒᵈ`, and induced subgraph restriction.
2. **Integer-indexed path decompositions (`SimpleGraph.IsIntPathDecomposition`,
   `SimpleGraph.HasIntPathwidthLe`)**: line decompositions indexed by subsets of `ℤ`, equivalence
   with `SimpleGraph.HasPathwidthLe` on finite graphs, and induced-embedding monotonicity of
   `SimpleGraph.HasLinewidthLe`.
3. **Zero line-width, strict induced width drop, and walk separators**: characterization
   `SimpleGraph.hasLinewidthLe_zero_iff`, `SimpleGraph.IsLineDecompositionOfWidthLe.induce_pred`,
   `SimpleGraph.IsLineDecompositionOfWidthLe.hasLinewidthLe_induce_pred`,
   `SimpleGraph.IsLineDecomposition.exists_mem_support_mem_bag`, and separation benchmarks on
   `hasse ℤ` and `(⊥ : SimpleGraph ℝ)`.

## Main declarations

* `SimpleGraph.IsNowhereNullLineDecomposition`, `SimpleGraph.isNowhereNullLineDecomposition_def`,
  `SimpleGraph.isNowhereNullLineDecomposition_iff`,
  `SimpleGraph.IsNowhereNullLineDecomposition.isLineDecomposition`,
  `SimpleGraph.IsLineDecomposition.orderDual`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.orderDual`,
  `SimpleGraph.IsNowhereNullLineDecomposition.orderDual`,
  `SimpleGraph.IsLineDecomposition.induce`, `SimpleGraph.IsLineDecompositionOfWidthLe.induce`,
  `SimpleGraph.IsLineDecomposition.nonempty_nonemptyBag`,
  `SimpleGraph.IsLineDecomposition.restrictNonempty`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.restrictNonempty`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.exists_nowhereNull`,
  `SimpleGraph.HasLinewidthLe.exists_nowhereNull`.
* `SimpleGraph.IsIntPathDecomposition`, `SimpleGraph.isIntPathDecomposition_def`,
  `SimpleGraph.isIntPathDecomposition_iff`, `SimpleGraph.HasIntPathwidthLe`,
  `SimpleGraph.hasIntPathwidthLe_def`, `SimpleGraph.hasIntPathwidthLe_iff`,
  `SimpleGraph.HasPathwidthLe.hasIntPathwidthLe`, `SimpleGraph.HasIntPathwidthLe.hasLinewidthLe`,
  `SimpleGraph.HasIntPathwidthLe.countable`, `SimpleGraph.hasIntPathwidthLe_iff_hasPathwidthLe`,
  `SimpleGraph.HasLinewidthLe.induce`, `SimpleGraph.Hom.hasLinewidthLe_of_injective`,
  `SimpleGraph.Embedding.hasLinewidthLe`.
* `SimpleGraph.hasLinewidthLe_zero_iff`, `SimpleGraph.IsLineDecompositionOfWidthLe.induce_pred`,
  `SimpleGraph.IsLineDecompositionOfWidthLe.hasLinewidthLe_induce_pred`,
  `SimpleGraph.IsLineDecomposition.exists_mem_support_mem_bag`.
* `SimpleGraph.hasIntPathwidthLe_hasse_int`, `SimpleGraph.hasLinewidthLe_hasse_int`,
  `SimpleGraph.not_hasLinewidthLe_hasse_int_zero`, `SimpleGraph.hasLinewidthLe_bot_real_zero`,
  `SimpleGraph.not_hasIntPathwidthLe_real`, `SimpleGraph.not_hasIntPathwidthLe_bot_real_zero`.

## References

* Tung Nguyen, Alex Scott, Paul Seymour, *Asymptotic structure. II. Path-width and additive
  quasi-isometry*, arXiv:2509.09031 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v

/-! ### 1. Nowhere-null decompositions, duality, and induced restrictions -/

section NowhereNullAndDuality

variable {V W : Type*}

/-- A line decomposition `B : T → Set V` is *nowhere-null* if every bag `B t` is nonempty. -/
def IsNowhereNullLineDecomposition (G : SimpleGraph V) (T : Type*) [LinearOrder T] [Nonempty T]
    (B : T → Set V) : Prop :=
  G.IsLineDecomposition T B ∧ ∀ t : T, (B t).Nonempty

/-- Definitional unfolding of `SimpleGraph.IsNowhereNullLineDecomposition`. -/
lemma isNowhereNullLineDecomposition_def (G : SimpleGraph V) (T : Type*) [LinearOrder T]
    [Nonempty T] (B : T → Set V) :
    G.IsNowhereNullLineDecomposition T B =
      (G.IsLineDecomposition T B ∧ ∀ t : T, (B t).Nonempty) :=
  propext Iff.rfl

/-- Equivalence unfolding `SimpleGraph.IsNowhereNullLineDecomposition`. -/
lemma isNowhereNullLineDecomposition_iff {G : SimpleGraph V} {T : Type*} [LinearOrder T]
    [Nonempty T] {B : T → Set V} :
    G.IsNowhereNullLineDecomposition T B ↔
      G.IsLineDecomposition T B ∧ ∀ t : T, (B t).Nonempty := by
  rw [isNowhereNullLineDecomposition_def]

/-- Underlying line decomposition of a nowhere-null line decomposition. -/
theorem IsNowhereNullLineDecomposition.isLineDecomposition {G : SimpleGraph V} {T : Type*}
    [LinearOrder T] [Nonempty T] {B : T → Set V}
    (h : G.IsNowhereNullLineDecomposition T B) : G.IsLineDecomposition T B :=
  h.1

/-- Reversing the index linear order on `Tᵒᵈ` preserves line decompositions. -/
theorem IsLineDecomposition.orderDual {G : SimpleGraph V} {T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set V} (h : G.IsLineDecomposition T B) :
    G.IsLineDecomposition Tᵒᵈ (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) := by
  refine (isLineDecomposition_iff).mpr ⟨?_, fun u v hadj ↦ ?_, fun t₁ t₂ t₃ h12 h23 x ⟨hx1, hx3⟩ ↦
    h.inter_subset_of_le h23 h12 ⟨hx3, hx1⟩⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact let ⟨t, hvt⟩ := h.exists_mem_of_vertex v; ⟨OrderDual.toDual t, hvt⟩
  · exact let ⟨t, hut, hvt⟩ := h.exists_bag_of_adj hadj; ⟨OrderDual.toDual t, hut, hvt⟩

/-- Reversing the index linear order on `Tᵒᵈ` preserves width-`≤ k` line decompositions. -/
theorem IsLineDecompositionOfWidthLe.orderDual {G : SimpleGraph V} {T : Type*} [LinearOrder T]
    [Nonempty T] {B : T → Set V} {k : ℕ} (h : G.IsLineDecompositionOfWidthLe T B k) :
    G.IsLineDecompositionOfWidthLe Tᵒᵈ (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) k :=
  (isLineDecompositionOfWidthLe_iff).mpr ⟨h.isLineDecomposition.orderDual,
    fun t ↦ ⟨h.bag_finite (OrderDual.ofDual t), h.bag_ncard_le (OrderDual.ofDual t)⟩⟩

/-- Reversing the index linear order on `Tᵒᵈ` preserves nowhere-null line decompositions. -/
theorem IsNowhereNullLineDecomposition.orderDual {G : SimpleGraph V} {T : Type*} [LinearOrder T]
    [Nonempty T] {B : T → Set V} (h : G.IsNowhereNullLineDecomposition T B) :
    G.IsNowhereNullLineDecomposition Tᵒᵈ (fun t : Tᵒᵈ ↦ B (OrderDual.ofDual t)) :=
  (isNowhereNullLineDecomposition_iff).mpr
    ⟨h.1.orderDual, fun t ↦ h.2 (OrderDual.ofDual t)⟩

/-- Restricting every bag of a line decomposition of `G` to a vertex subset `S : Set V` yields a
line decomposition of `G.induce S`. -/
theorem IsLineDecomposition.induce {G : SimpleGraph V} {T : Type*} [LinearOrder T] [Nonempty T]
    {B : T → Set V} (h : G.IsLineDecomposition T B) (S : Set V) :
    (G.induce S).IsLineDecomposition T (fun t ↦ Subtype.val ⁻¹' B t) := by
  refine (isLineDecomposition_iff).mpr
    ⟨?_, fun u v hadj ↦ h.exists_bag_of_adj hadj,
     fun t₁ t₂ t₃ h12 h23 x hx ↦ h.inter_subset_of_le h12 h23 hx⟩
  ext x; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
  exact h.exists_mem_of_vertex x.val

/-- Restricting every bag to `S : Set V` preserves width-`≤ k` line decompositions on
`G.induce S`. -/
theorem IsLineDecompositionOfWidthLe.induce {G : SimpleGraph V} {T : Type*} [LinearOrder T]
    [Nonempty T] {B : T → Set V} {k : ℕ} (h : G.IsLineDecompositionOfWidthLe T B k) (S : Set V) :
    (G.induce S).IsLineDecompositionOfWidthLe T (fun t ↦ Subtype.val ⁻¹' B t) k := by
  refine (isLineDecompositionOfWidthLe_iff).mpr
    ⟨h.isLineDecomposition.induce S,
     fun t ↦ ⟨(h.bag_finite t).preimage Subtype.coe_injective.injOn, ?_⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset Subtype.val (B t))
    (h.bag_finite t)).trans (h.bag_ncard_le t)

/-- Every line decomposition of a nonempty graph has at least one nonempty bag. -/
theorem IsLineDecomposition.nonempty_nonemptyBag [Nonempty V] {G : SimpleGraph V} {T : Type*}
    [LinearOrder T] [Nonempty T] {B : T → Set V} (h : G.IsLineDecomposition T B) :
    Nonempty {t : T // (B t).Nonempty} :=
  let ⟨v₀⟩ := ‹Nonempty V›
  let ⟨t₀, ht₀⟩ := h.exists_mem_of_vertex v₀
  ⟨⟨t₀, v₀, ht₀⟩⟩

/-- Pruning empty bags from any line decomposition on a nonempty graph produces a nowhere-null
line decomposition over `{t : T // (B t).Nonempty}`. -/
theorem IsLineDecomposition.restrictNonempty [Nonempty V] {G : SimpleGraph V} {T : Type*}
    [LinearOrder T] [Nonempty T] {B : T → Set V} (h : G.IsLineDecomposition T B) :
    @IsNowhereNullLineDecomposition _ G {t : T // (B t).Nonempty} _ h.nonempty_nonemptyBag
      (fun t ↦ B t.val) := by
  have : Nonempty {t : T // (B t).Nonempty} := h.nonempty_nonemptyBag
  refine (isNowhereNullLineDecomposition_iff).mpr ⟨(isLineDecomposition_iff).mpr
    ⟨?_, fun u v hadj ↦ ?_, fun t₁ t₂ t₃ h12 h23 ↦ h.inter_subset_of_le h12 h23⟩, fun t ↦
        t.property⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact let ⟨t, hvt⟩ := h.exists_mem_of_vertex v; ⟨⟨t, v, hvt⟩, hvt⟩
  · exact let ⟨t, hut, hvt⟩ := h.exists_bag_of_adj hadj; ⟨⟨t, u, hut⟩, hut, hvt⟩

/-- Restricting to `{t : T // (B t).Nonempty}` preserves width-`≤ k` line decompositions on
nonempty graphs. -/
theorem IsLineDecompositionOfWidthLe.restrictNonempty [Nonempty V] {G : SimpleGraph V}
    {T : Type*} [LinearOrder T] [Nonempty T] {B : T → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe T B k) :
    let _ : Nonempty {t : T // (B t).Nonempty} := h.isLineDecomposition.nonempty_nonemptyBag
    G.IsLineDecompositionOfWidthLe {t : T // (B t).Nonempty} (fun t ↦ B t.val) k := by
  have : Nonempty {t : T // (B t).Nonempty} := h.isLineDecomposition.nonempty_nonemptyBag
  exact (isLineDecompositionOfWidthLe_iff).mpr
    ⟨h.isLineDecomposition.restrictNonempty.1, fun t ↦ ⟨h.bag_finite t.val, h.bag_ncard_le t.val⟩⟩

/-- Every width-`≤ k` line decomposition over `T : Type v` on a nonempty graph prunes to a
nowhere-null width-`≤ k` line decomposition in the same index universe `Type v`. -/
theorem IsLineDecompositionOfWidthLe.exists_nowhereNull [Nonempty V] {G : SimpleGraph V}
    {T : Type v} [LinearOrder T] [Nonempty T] {B : T → Set V} {k : ℕ}
    (h : G.IsLineDecompositionOfWidthLe T B k) :
    ∃ (T' : Type v) (_ : LinearOrder T') (_ : Nonempty T') (B' : T' → Set V),
      G.IsNowhereNullLineDecomposition T' B' ∧ G.IsLineDecompositionOfWidthLe T' B' k :=
  ⟨{t : T // (B t).Nonempty}, inferInstance, h.isLineDecomposition.nonempty_nonemptyBag,
    fun t ↦ B t.val, h.isLineDecomposition.restrictNonempty, h.restrictNonempty⟩

/-- Every nonempty graph with `G.HasLinewidthLe k` admits a nowhere-null width-`≤ k` line
decomposition indexed in the vertex universe `Type u`. -/
theorem HasLinewidthLe.exists_nowhereNull {V : Type u} [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasLinewidthLe k) :
    ∃ (T : Type u) (_ : LinearOrder T) (_ : Nonempty T) (B : T → Set V),
      G.IsNowhereNullLineDecomposition T B ∧ G.IsLineDecompositionOfWidthLe T B k :=
  let ⟨_, _, _, _, hB⟩ := (hasLinewidthLe_iff).mp h
  hB.exists_nowhereNull

end NowhereNullAndDuality

/-! ### 2. Integer path-width and induced monotonicity -/

section IntPathwidth

variable {V W : Type*}

/-- An *integer-indexed path decomposition* of `G` over a nonempty subset `T : Set ℤ` is a line
decomposition indexed by `T` with the induced linear order from `ℤ`. -/
def IsIntPathDecomposition (G : SimpleGraph V) (T : Set ℤ) [Nonempty T] (B : T → Set V) : Prop :=
  G.IsLineDecomposition T B

/-- Definitional unfolding of `SimpleGraph.IsIntPathDecomposition`. -/
lemma isIntPathDecomposition_def (G : SimpleGraph V) (T : Set ℤ) [Nonempty T] (B : T → Set V) :
    G.IsIntPathDecomposition T B = G.IsLineDecomposition T B :=
  propext Iff.rfl

/-- Equivalence unfolding `SimpleGraph.IsIntPathDecomposition`. -/
@[simp, grind =]
lemma isIntPathDecomposition_iff {G : SimpleGraph V} {T : Set ℤ} [Nonempty T] {B : T → Set V} :
    G.IsIntPathDecomposition T B ↔ G.IsLineDecomposition T B := by
  rw [isIntPathDecomposition_def]

/-- `G` *has integer path-width at most `k`* if it admits a width-`≤ k` line decomposition indexed
by some nonempty subset `T : Set ℤ`. -/
def HasIntPathwidthLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (T : Set ℤ) (_ : Nonempty T) (B : T → Set V), G.IsLineDecompositionOfWidthLe T B k

/-- Definitional unfolding of `SimpleGraph.HasIntPathwidthLe`. -/
lemma hasIntPathwidthLe_def (G : SimpleGraph V) (k : ℕ) :
    G.HasIntPathwidthLe k =
      ∃ (T : Set ℤ) (_ : Nonempty T) (B : T → Set V), G.IsLineDecompositionOfWidthLe T B k :=
  propext Iff.rfl

/-- Equivalence unfolding `SimpleGraph.HasIntPathwidthLe`. -/
lemma hasIntPathwidthLe_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasIntPathwidthLe k ↔
      ∃ (T : Set ℤ) (_ : Nonempty T) (B : T → Set V), G.IsLineDecompositionOfWidthLe T B k := by
  rw [hasIntPathwidthLe_def]

/-- Every graph of pathwidth at most `k` has integer path-width at most `k`. -/
theorem HasPathwidthLe.hasIntPathwidthLe {G : SimpleGraph V} {k : ℕ} (h : G.HasPathwidthLe k) :
    G.HasIntPathwidthLe k := by
  obtain ⟨m, X, hPDW⟩ := hasPathwidthLe_iff.mp h
  have hm : 1 ≤ m := hPDW.1.one_le
  let _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hLDW : G.IsLineDecompositionOfWidthLe (Fin m) X k :=
    IsPathDecompositionOfWidthLe.isLineDecompositionOfWidthLe hPDW
  let T : Set ℤ := {z : ℤ | 0 ≤ z ∧ z < (m : ℤ)}
  have hT_ne : Nonempty T := ⟨⟨0, le_rfl, by exact_mod_cast hm⟩⟩
  let e : T ≃o Fin m :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.val.toNat, by have := z.property.1; have := z.property.2; omega⟩
          invFun := fun i ↦ ⟨(i.val : ℤ), Int.natCast_nonneg i.val, Int.ofNat_lt.mpr i.isLt⟩
          left_inv := fun z ↦ Subtype.ext (Int.toNat_of_nonneg z.property.1)
          right_inv := fun i ↦ Fin.ext (Int.toNat_natCast i.val) }
      map_rel_iff' := by
        rintro ⟨a, ha, _⟩ ⟨b, hb, _⟩
        simp only [Equiv.coe_fn_mk, Fin.le_def, Subtype.mk_le_mk]; omega }
  exact (hasIntPathwidthLe_iff).mpr ⟨T, hT_ne, X ∘ e, hLDW.comap_orderIso e⟩

/-- Every graph of integer path-width at most `k` has line-width at most `k`. -/
theorem HasIntPathwidthLe.hasLinewidthLe {G : SimpleGraph V} {k : ℕ} (h : G.HasIntPathwidthLe k) :
    G.HasLinewidthLe k :=
  let ⟨_, _, _, hB⟩ := (hasIntPathwidthLe_iff).mp h
  HasLinewidthLe.of_isLineDecompositionOfWidthLe hB

/-- On a finite vertex type `V`, integer path-width at most `k` is equivalent to pathwidth at
most `k`. -/
theorem hasIntPathwidthLe_iff_hasPathwidthLe [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasIntPathwidthLe k ↔ G.HasPathwidthLe k :=
  ⟨fun h ↦ h.hasLinewidthLe.hasPathwidthLe, HasPathwidthLe.hasIntPathwidthLe⟩

/-- Hereditary closure of `SimpleGraph.HasLinewidthLe` under induced subgraphs. -/
theorem HasLinewidthLe.induce {G : SimpleGraph V} {k : ℕ} (h : G.HasLinewidthLe k) (S : Set V) :
    (G.induce S).HasLinewidthLe k :=
  let ⟨_, _, _, _, hB⟩ := (hasLinewidthLe_iff).mp h
  HasLinewidthLe.of_isLineDecompositionOfWidthLe (hB.induce S)

/-- Induced-embedding monotonicity of `SimpleGraph.HasLinewidthLe` across arbitrary universes. -/
theorem Embedding.hasLinewidthLe {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {k : ℕ}
    (hG : G.HasLinewidthLe k) : H.HasLinewidthLe k := by
  rcases (hasLinewidthLe_iff).mp hG with ⟨T, _, _, B, hB⟩
  have hLD : H.IsLineDecomposition T (fun t ↦ f ⁻¹' B t) := (isLineDecomposition_iff).mpr
    ⟨by ext w; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        exact hB.isLineDecomposition.exists_mem_of_vertex (f w),
      fun _ _ hadj ↦ hB.isLineDecomposition.exists_bag_of_adj (f.map_adj_iff.mpr hadj),
      fun _ _ _ h12 h23 _ hx ↦ hB.isLineDecomposition.inter_subset_of_le h12 h23 hx⟩
  refine HasLinewidthLe.of_isLineDecompositionOfWidthLe
    ((isLineDecompositionOfWidthLe_iff).mpr ⟨hLD, fun t ↦
      ⟨(hB.bag_finite t).preimage f.injective.injOn, ?_⟩⟩)
  rw [← Set.ncard_image_of_injective _ f.injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset f (B t))
    (hB.bag_finite t)).trans (hB.bag_ncard_le t)

end IntPathwidth

/-! ### 3. Zero line-width, strict induced width drop, and walk separators -/

section WidthDropAndSeparators

variable {V : Type*}

/-- A simple graph `G` on any vertex type `V` has line-width at most `0` if and only if `G = ⊥`. -/
theorem hasLinewidthLe_zero_iff {G : SimpleGraph V} : G.HasLinewidthLe 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun hbot ↦ ?_⟩
  · rcases (hasLinewidthLe_iff).mp h with ⟨T, _, _, B, hB⟩
    ext u v; simp only [bot_adj, iff_false]; intro hadj
    obtain ⟨t, hut, hvt⟩ := hB.isLineDecomposition.exists_bag_of_adj hadj
    have hsub : ({u, v} : Set V) ⊆ B t := by rintro x (rfl | rfl) <;> assumption
    have hcard : ({u, v} : Set V).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (hB.bag_finite t)).trans (hB.bag_ncard_le t)
    rw [Set.ncard_pair hadj.ne] at hcard; omega
  · subst hbot
    by_cases hne : Nonempty V
    · let lo : LinearOrder V := IsWellOrder.linearOrder (WellOrderingRel (α := V))
      refine (hasLinewidthLe_iff).mpr ⟨V, lo, hne, fun v ↦ {v},
        (isLineDecompositionOfWidthLe_iff).mpr ⟨(isLineDecomposition_iff).mpr
          ⟨by ext v; simp, fun _ _ hadj ↦ hadj.elim, fun v₁ v₂ v₃ h12 h23 x ⟨hx1, hx3⟩ ↦ ?_⟩,
          fun v ↦ ⟨Set.finite_singleton v, by rw [Set.ncard_singleton]⟩⟩⟩
      rw [Set.mem_singleton_iff] at hx1 hx3 ⊢
      exact hx1.trans (@le_antisymm V lo.toPartialOrder v₁ v₂ h12 ((hx1.symm.trans hx3) ▸ h23))
    · have hempty : IsEmpty V := not_nonempty_iff.mp hne
      have hfin : Finite V := inferInstance
      simpa using (⊥ : SimpleGraph V).hasLinewidthLe_natCard_sub_one

/-- If `1 ≤ k` and `S : Set V` omits at least one vertex from every bag of a width-`≤ k` line
decomposition `B` of `G`, then restricting `B` to `S` yields a width-`≤ k - 1` line decomposition
of `G.induce S`. -/
theorem IsLineDecompositionOfWidthLe.induce_pred {G : SimpleGraph V} {T : Type*} [LinearOrder T]
    [Nonempty T] {B : T → Set V} {k : ℕ} (hB : G.IsLineDecompositionOfWidthLe T B k) {S : Set V}
    (hmiss : ∀ t : T, ∃ v ∈ B t, v ∉ S) (hk : 1 ≤ k) :
    (G.induce S).IsLineDecompositionOfWidthLe T (fun t ↦ Subtype.val ⁻¹' B t) (k - 1) := by
  refine (isLineDecompositionOfWidthLe_iff).mpr ⟨hB.isLineDecomposition.induce S, fun t ↦ ?_⟩
  let U : Set S := Subtype.val ⁻¹' B t
  refine ⟨(hB.bag_finite t).preimage Subtype.coe_injective.injOn, ?_⟩
  have hcard_eq : U.ncard = (Subtype.val '' U).ncard :=
    (Set.ncard_image_of_injective U Subtype.coe_injective).symm
  obtain ⟨v, hvt, hvS⟩ := hmiss t
  have hssub : Subtype.val '' U ⊂ B t := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.image_preimage_subset Subtype.val (B t), fun heq ↦ ?_⟩
    rw [← heq] at hvt; rcases hvt with ⟨x, _, rfl⟩; exact hvS x.property
  have hlt : (Subtype.val '' U).ncard < (B t).ncard := Set.ncard_lt_ncard hssub (hB.bag_finite t)
  have hle : (B t).ncard ≤ k + 1 := hB.bag_ncard_le t
  change U.ncard ≤ k - 1 + 1; omega

/-- If `1 ≤ k` and `S : Set V` omits at least one vertex from every bag of a width-`≤ k` line
decomposition of `G`, then `G.induce S` has line-width at most `k - 1`. -/
theorem IsLineDecompositionOfWidthLe.hasLinewidthLe_induce_pred {G : SimpleGraph V} {T : Type*}
    [LinearOrder T] [Nonempty T] {B : T → Set V} {k : ℕ}
    (hB : G.IsLineDecompositionOfWidthLe T B k) {S : Set V}
    (hmiss : ∀ t : T, ∃ v ∈ B t, v ∉ S) (hk : 1 ≤ k) :
    (G.induce S).HasLinewidthLe (k - 1) :=
  HasLinewidthLe.of_isLineDecompositionOfWidthLe (hB.induce_pred hmiss hk)

/-- **Walk bag-separator theorem**: if `t₁ ≤ t₂ ≤ t₃` in a line decomposition `B` of `G`, then
every walk `p : G.Walk u v` from `u ∈ B t₁` to `v ∈ B t₃` meets `B t₂` in at least one vertex of
`p.support`. -/
theorem IsLineDecomposition.exists_mem_support_mem_bag {G : SimpleGraph V} {T : Type*}
    [LinearOrder T] [Nonempty T] {B : T → Set V} (hB : G.IsLineDecomposition T B) {t₁ t₂ t₃ : T}
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) {u v : V} (hu : u ∈ B t₁) (hv : v ∈ B t₃) (p : G.Walk u v) :
    ∃ w ∈ p.support, w ∈ B t₂ := by
  induction p generalizing t₁ with
  | nil => exact ⟨_, Walk.start_mem_support _, hB.inter_subset_of_le h12 h23 ⟨hu, hv⟩⟩
  | @cons u u' v hadj q ih =>
    obtain ⟨te, hute, hu'te⟩ := hB.exists_bag_of_adj hadj
    rcases le_total te t₂ with hle | hge
    · obtain ⟨w, hw_mem, hw_bag⟩ := ih hle hu'te hv
      exact ⟨w, List.mem_cons_of_mem u hw_mem, hw_bag⟩
    · exact ⟨u, List.mem_cons_self, hB.inter_subset_of_le h12 hge ⟨hu, hute⟩⟩

end WidthDropAndSeparators

/-! ### 4. Infinite and uncountable separation benchmarks -/

/-- The two-way infinite path `hasse ℤ` has integer path-width at most `1`, witnessed by the bags
`{n, n + 1}` indexed by `Set.univ : Set ℤ`. -/
theorem hasIntPathwidthLe_hasse_int : (hasse ℤ).HasIntPathwidthLe 1 := by
  refine (hasIntPathwidthLe_iff).mpr
    ⟨Set.univ, ⟨⟨0, trivial⟩⟩, fun n ↦ {n.val, n.val + 1},
     (isLineDecompositionOfWidthLe_iff).mpr ⟨(isLineDecomposition_iff).mpr ⟨?_, ?_, ?_⟩, fun n ↦
       ⟨(Set.finite_singleton _).insert _, (Set.ncard_insert_le _ _).trans (by simp)⟩⟩⟩
  · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨⟨z, trivial⟩, Set.mem_insert _ _⟩
  · intro u v hadj
    rcases hasse_adj.mp hadj with hcov | hcov
    · have hlt : u < v := hcov.lt
      have hv : v = u + 1 := by
        by_contra hne; exact hcov.2 (by omega : u < u + 1) (by omega : u + 1 < v)
      exact ⟨⟨u, trivial⟩, Set.mem_insert _ _,
        Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hv)⟩
    · have hlt : v < u := hcov.lt
      have hu : u = v + 1 := by
        by_contra hne; exact hcov.2 (by omega : v < v + 1) (by omega : v + 1 < u)
      exact ⟨⟨v, trivial⟩, Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hu),
        Set.mem_insert _ _⟩
  · intro t₁ t₂ t₃ h12 h23 x ⟨hx1, hx3⟩
    have h12' : t₁.val ≤ t₂.val := h12; have h23' : t₂.val ≤ t₃.val := h23
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx3 ⊢; omega

/-- The two-way infinite path `hasse ℤ` has line-width at most `1`. -/
theorem hasLinewidthLe_hasse_int : (hasse ℤ).HasLinewidthLe 1 :=
  hasIntPathwidthLe_hasse_int.hasLinewidthLe

/-- The two-way infinite path `hasse ℤ` does not have line-width `0`. -/
theorem not_hasLinewidthLe_hasse_int_zero : ¬ (hasse ℤ).HasLinewidthLe 0 := by
  rw [hasLinewidthLe_zero_iff]; intro hbot
  have hadj : (hasse ℤ).Adj 0 1 := hasse_adj.mpr (.inl ⟨by omega, fun _ _ _ ↦ by omega⟩)
  rwa [hbot] at hadj

/-- The edgeless graph `(⊥ : SimpleGraph ℝ)` on the continuum has line-width `0`. -/
theorem hasLinewidthLe_bot_real_zero : (⊥ : SimpleGraph ℝ).HasLinewidthLe 0 :=
  hasLinewidthLe_zero_iff.mpr rfl

/-- No simple graph on `ℝ` admits an integer-indexed path decomposition of finite width, because
any countable union of finite subsets of `ℝ` is countable whereas `ℝ` is uncountable. -/
theorem not_hasIntPathwidthLe_real (G : SimpleGraph ℝ) (k : ℕ) : ¬ G.HasIntPathwidthLe k := by
  rintro h
  obtain ⟨T, _, B, hB⟩ := (hasIntPathwidthLe_iff).mp h
  have hcnt : (⋃ t : T, B t).Countable :=
    Set.countable_iUnion fun t ↦ (hB.bag_finite t).countable
  rw [hB.isLineDecomposition.iUnion_eq_univ] at hcnt
  exact Cardinal.not_countable_real hcnt

/-- The edgeless graph `(⊥ : SimpleGraph ℝ)` does not have integer path-width `0`, strictly
separating `HasLinewidthLe` from `HasIntPathwidthLe` on uncountable vertex sets. -/
theorem not_hasIntPathwidthLe_bot_real_zero : ¬ (⊥ : SimpleGraph ℝ).HasIntPathwidthLe 0 :=
  not_hasIntPathwidthLe_real ⊥ 0

end SimpleGraph
