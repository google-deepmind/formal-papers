/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid

/-!
# Sparsity, `(k, ℓ)`-Count Matroids, and Laman Combinatorics

This module develops incident vertex spans (`Graph.edgeVertexSpan`), subset and graph-level
`(k, ℓ)`-sparsity and `(k, ℓ)`-tightness (`Graph.IsKLSparseSet`, `Graph.IsKLTightSet`,
`Graph.IsKLSparse`, `Graph.IsKLTight`), Laman sparsity and Laman graphs (`Graph.IsLamanSparse`,
`Graph.IsLamanGraph`), and Lee--Streinu `(k, ℓ)`-count matroids (`Graph.countMatroid`) on
multigraphs `G : Graph α β`.

## Main declarations

* `Graph.edgeVertexSpan`: incident vertex span `{x ∈ V(G) | ∃ e ∈ F, G.Inc e x}` of `F`.
* `Graph.IsKLSparseSet`, `Graph.IsKLTightSet`, `Graph.IsKLSparse`, `Graph.IsKLTight`,
  `Graph.IsLamanSparse`, `Graph.IsLamanGraph`: subset and graph-level `(k, ℓ)`-sparsity,
  `(k, ℓ)`-tightness, and Laman `(2, 3)` specializations.
* `Graph.ncard_edgeVertexSpan_union_add_inter_le`, `Graph.IsLamanSparse.simple`,
  `Graph.IsLamanGraph.two_le_degree`, `Graph.IsLamanGraph.exists_degree_bounds`: vertex-span
  submodularity, Laman simplicity, and sharp Laman degree bounds.
* `Graph.IsKLTightSet.union_and_inter_of_inter_nonempty`,
  `Graph.IsKLTightSet.union_of_two_le_ncard_inter`,
  `Graph.IsKLTightSet.union_of_le_of_inter_nonempty`: overlap closure of `(k, ℓ)`-tight subsets.
* `Graph.countMatroid`, `Graph.countMatroid_isLoop_iff`,
  `Graph.countMatroid_one_one_eq_cycleMatroid`, `Graph.IsKLTight.countMatroid_isBase_edgeSet`,
  `Graph.IsKLTight.countMatroid_rank_eq`: Lee--Streinu `(k, ℓ)`-count matroid, loop criterion,
  graphic cycle matroid equality at `(1, 1)`, and tight base/rank formulas.
* `Graph.completeThreeGraph`, `Graph.diamondFourGraph`, `Graph.cycleFourGraph`,
  `Graph.completeFourGraph`: concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`.
-/

public section

open Set Matroid
open scoped Graph Sym2

universe u v

namespace Graph

/-! ### Incident Vertex Span, `(k, ℓ)`-Sparsity, and `(k, ℓ)`-Tightness -/

section Definitions

variable {α : Type u} {β : Type v} {G : Graph α β} {k ℓ : ℕ} {F T : Set β} {x : α}

/-- The incident vertex span `V_G(F)` of an edge subset `F : Set β` in `G : Graph α β`, consisting
of all actual vertices of `G` incident with at least one edge in `F`. -/
def edgeVertexSpan (G : Graph α β) (F : Set β) : Set α := {x ∈ V(G) | ∃ e ∈ F, G.Inc e x}

/-- Definitional expansion of `Graph.edgeVertexSpan`. -/
theorem edgeVertexSpan_def (G : Graph α β) (F : Set β) :
    G.edgeVertexSpan F = {x ∈ V(G) | ∃ e ∈ F, G.Inc e x} := by rw [edgeVertexSpan]

/-- Membership characterization for `Graph.edgeVertexSpan`. -/
@[simp, grind =] theorem mem_edgeVertexSpan_iff :
    x ∈ G.edgeVertexSpan F ↔ x ∈ V(G) ∧ ∃ e ∈ F, G.Inc e x := by rw [edgeVertexSpan_def]; rfl

/-- Membership in `G.edgeVertexSpan F` is equivalent to incidence with some edge in `F`. -/
theorem mem_edgeVertexSpan_iff_exists_inc : x ∈ G.edgeVertexSpan F ↔ ∃ e ∈ F, G.Inc e x :=
  ⟨fun h ↦ (mem_edgeVertexSpan_iff.mp h).2,
    fun ⟨e, heF, hex⟩ ↦ mem_edgeVertexSpan_iff.mpr ⟨hex.vertex_mem, e, heF, hex⟩⟩

/-- Every vertex in `G.edgeVertexSpan F` is an actual vertex of `G`. -/
theorem edgeVertexSpan_subset_vertexSet (G : Graph α β) (F : Set β) :
    G.edgeVertexSpan F ⊆ V(G) := fun _ hx ↦ (mem_edgeVertexSpan_iff.mp hx).1

/-- Intersecting `F` with `E(G)` leaves `G.edgeVertexSpan` unchanged. -/
@[simp] theorem edgeVertexSpan_inter_edgeSet (G : Graph α β) (F : Set β) :
    G.edgeVertexSpan (F ∩ E(G)) = G.edgeVertexSpan F := by
  ext y; simp only [mem_edgeVertexSpan_iff_exists_inc, mem_inter_iff]
  exact ⟨fun ⟨e, ⟨heF, _⟩, hey⟩ ↦ ⟨e, heF, hey⟩, fun ⟨e, heF, hey⟩ ↦ ⟨e, ⟨heF, hey.edge_mem⟩, hey⟩⟩

/-- Intersecting `E(G)` with `F` on the left leaves `G.edgeVertexSpan` unchanged. -/
@[simp] theorem edgeVertexSpan_edgeSet_inter (G : Graph α β) (F : Set β) :
    G.edgeVertexSpan (E(G) ∩ F) = G.edgeVertexSpan F := by
  rw [inter_comm, edgeVertexSpan_inter_edgeSet]

/-- A subset `F : Set β` is `(k, ℓ)`-sparse in `G` if `F ⊆ E(G)`, `F` is finite, and every nonempty
subset `F' ⊆ F` satisfies `|F'| + ℓ ≤ k * |V_G(F')|`. -/
def IsKLSparseSet (G : Graph α β) (k ℓ : ℕ) (F : Set β) : Prop :=
  F ⊆ E(G) ∧ F.Finite ∧ ∀ F' ⊆ F, F'.Nonempty → F'.ncard + ℓ ≤ k * (G.edgeVertexSpan F').ncard

/-- Definitional expansion of `Graph.IsKLSparseSet`. -/
theorem isKLSparseSet_def (G : Graph α β) (k ℓ : ℕ) (F : Set β) :
    G.IsKLSparseSet k ℓ F = (F ⊆ E(G) ∧ F.Finite ∧
      ∀ F' ⊆ F, F'.Nonempty → F'.ncard + ℓ ≤ k * (G.edgeVertexSpan F').ncard) := by
  rw [IsKLSparseSet]

/-- Logical characterization of `Graph.IsKLSparseSet`. -/
@[simp, grind =] theorem isKLSparseSet_iff : G.IsKLSparseSet k ℓ F ↔ F ⊆ E(G) ∧ F.Finite ∧
    ∀ F' ⊆ F, F'.Nonempty → F'.ncard + ℓ ≤ k * (G.edgeVertexSpan F').ncard := by
  rw [isKLSparseSet_def]

/-- Every `(k, ℓ)`-sparse subset is contained in `E(G)`. -/
theorem IsKLSparseSet.subset_edgeSet (hF : G.IsKLSparseSet k ℓ F) : F ⊆ E(G) := hF.1

/-- Every `(k, ℓ)`-sparse subset is finite. -/
theorem IsKLSparseSet.finite (hF : G.IsKLSparseSet k ℓ F) : F.Finite := hF.2.1

/-- Every nonempty subset `F' ⊆ F` of a `(k, ℓ)`-sparse set satisfies `|F'| + ℓ ≤ k * |V_G(F')|`. -/
theorem IsKLSparseSet.ncard_add_le (hF : G.IsKLSparseSet k ℓ F) {F' : Set β}
    (hF' : F' ⊆ F) (hne : F'.Nonempty) : F'.ncard + ℓ ≤ k * (G.edgeVertexSpan F').ncard :=
  hF.2.2 F' hF' hne

/-- Any nonempty `(k, ℓ)`-sparse set `F` satisfies `|F| + ℓ ≤ k * |V_G(F)|`. -/
theorem IsKLSparseSet.self_ncard_add_le (hF : G.IsKLSparseSet k ℓ F) (hne : F.Nonempty) :
    F.ncard + ℓ ≤ k * (G.edgeVertexSpan F).ncard := hF.ncard_add_le Subset.rfl hne

/-- The empty edge set is `(k, ℓ)`-sparse in every multigraph `G` for all `k, ℓ : ℕ`. -/
theorem isKLSparseSet_empty (G : Graph α β) (k ℓ : ℕ) : G.IsKLSparseSet k ℓ ∅ :=
  ⟨empty_subset _, finite_empty,
    fun _ hsub hne ↦ (not_nonempty_empty (eq_empty_of_subset_empty hsub ▸ hne)).elim⟩

/-- A subset `T : Set β` is `(k, ℓ)`-tight in `G` if `T` is nonempty, `(k, ℓ)`-sparse in `G`, and
attains equality `|T| + ℓ = k * |V_G(T)|`. -/
def IsKLTightSet (G : Graph α β) (k ℓ : ℕ) (T : Set β) : Prop :=
  T.Nonempty ∧ G.IsKLSparseSet k ℓ T ∧ T.ncard + ℓ = k * (G.edgeVertexSpan T).ncard

/-- Definitional expansion of `Graph.IsKLTightSet`. -/
theorem isKLTightSet_def (G : Graph α β) (k ℓ : ℕ) (T : Set β) :
    G.IsKLTightSet k ℓ T =
      (T.Nonempty ∧ G.IsKLSparseSet k ℓ T ∧ T.ncard + ℓ = k * (G.edgeVertexSpan T).ncard) := by
  rw [IsKLTightSet]

/-- Logical characterization of `Graph.IsKLTightSet`. -/
@[simp, grind =] theorem isKLTightSet_iff : G.IsKLTightSet k ℓ T ↔
    T.Nonempty ∧ G.IsKLSparseSet k ℓ T ∧ T.ncard + ℓ = k * (G.edgeVertexSpan T).ncard := by
  rw [isKLTightSet_def]

/-- Every `(k, ℓ)`-tight subset is nonempty. -/
theorem IsKLTightSet.nonempty (hT : G.IsKLTightSet k ℓ T) : T.Nonempty := hT.1

/-- Every `(k, ℓ)`-tight subset is `(k, ℓ)`-sparse. -/
theorem IsKLTightSet.isKLSparseSet (hT : G.IsKLTightSet k ℓ T) : G.IsKLSparseSet k ℓ T := hT.2.1

/-- Tightness equality `|T| + ℓ = k * |V_G(T)|` for a `(k, ℓ)`-tight subset. -/
theorem IsKLTightSet.ncard_add_eq (hT : G.IsKLTightSet k ℓ T) :
    T.ncard + ℓ = k * (G.edgeVertexSpan T).ncard := hT.2.2

/-- Every `(k, ℓ)`-tight subset is finite. -/
theorem IsKLTightSet.finite (hT : G.IsKLTightSet k ℓ T) : T.Finite := hT.isKLSparseSet.finite

/-- A multigraph `G` is `(k, ℓ)`-sparse if `V(G)` is finite and `E(G)` is `(k, ℓ)`-sparse in `G`. -/
def IsKLSparse (G : Graph α β) (k ℓ : ℕ) : Prop := V(G).Finite ∧ G.IsKLSparseSet k ℓ E(G)

/-- Definitional expansion of `Graph.IsKLSparse`. -/
theorem isKLSparse_def (G : Graph α β) (k ℓ : ℕ) :
    G.IsKLSparse k ℓ = (V(G).Finite ∧ G.IsKLSparseSet k ℓ E(G)) := by rw [IsKLSparse]

/-- Logical characterization of `Graph.IsKLSparse`. -/
@[simp, grind =] theorem isKLSparse_iff :
    G.IsKLSparse k ℓ ↔ V(G).Finite ∧ G.IsKLSparseSet k ℓ E(G) := by rw [isKLSparse_def]

/-- Every `(k, ℓ)`-sparse multigraph has a finite vertex set. -/
theorem IsKLSparse.finite_vertexSet (hG : G.IsKLSparse k ℓ) : V(G).Finite := hG.1

/-- In a `(k, ℓ)`-sparse multigraph, `E(G)` is `(k, ℓ)`-sparse in `G`. -/
theorem IsKLSparse.isKLSparseSet_edgeSet (hG : G.IsKLSparse k ℓ) : G.IsKLSparseSet k ℓ E(G) := hG.2

/-- Every `(k, ℓ)`-sparse multigraph has a finite edge set. -/
theorem IsKLSparse.finite_edgeSet (hG : G.IsKLSparse k ℓ) : E(G).Finite := hG.2.finite

/-- A multigraph `G` is `(k, ℓ)`-tight if `G` is `(k, ℓ)`-sparse and `|E(G)| + ℓ = k * |V(G)|`. -/
def IsKLTight (G : Graph α β) (k ℓ : ℕ) : Prop := G.IsKLSparse k ℓ ∧ E(G).ncard + ℓ = k * V(G).ncard

/-- Definitional expansion of `Graph.IsKLTight`. -/
theorem isKLTight_def (G : Graph α β) (k ℓ : ℕ) :
    G.IsKLTight k ℓ = (G.IsKLSparse k ℓ ∧ E(G).ncard + ℓ = k * V(G).ncard) := by rw [IsKLTight]

/-- Logical characterization of `Graph.IsKLTight`. -/
@[simp, grind =] theorem isKLTight_iff :
    G.IsKLTight k ℓ ↔ G.IsKLSparse k ℓ ∧ E(G).ncard + ℓ = k * V(G).ncard := by rw [isKLTight_def]

/-- Every `(k, ℓ)`-tight multigraph is `(k, ℓ)`-sparse. -/
theorem IsKLTight.isKLSparse (hG : G.IsKLTight k ℓ) : G.IsKLSparse k ℓ := hG.1

/-- Tightness equality `|E(G)| + ℓ = k * |V(G)|` for a `(k, ℓ)`-tight multigraph. -/
theorem IsKLTight.ncard_edgeSet_add_eq (hG : G.IsKLTight k ℓ) : E(G).ncard + ℓ = k * V(G).ncard :=
  hG.2

/-- A finite multigraph `G` is Laman-sparse if it is `(2, 3)`-sparse. -/
def IsLamanSparse (G : Graph α β) : Prop := G.IsKLSparse 2 3

/-- Definitional expansion of `Graph.IsLamanSparse`. -/
theorem isLamanSparse_def (G : Graph α β) : G.IsLamanSparse = G.IsKLSparse 2 3 := by
  rw [IsLamanSparse]

/-- Logical characterization of `Graph.IsLamanSparse`. -/
@[simp, grind =] theorem isLamanSparse_iff : G.IsLamanSparse ↔ G.IsKLSparse 2 3 := by
  rw [isLamanSparse_def]

/-- Unpack `IsLamanSparse` as `IsKLSparse 2 3`. -/
theorem IsLamanSparse.isKLSparse (hG : G.IsLamanSparse) : G.IsKLSparse 2 3 := hG

/-- A finite multigraph `G` is a Laman graph if it is `(2, 3)`-tight. -/
def IsLamanGraph (G : Graph α β) : Prop := G.IsKLTight 2 3

/-- Definitional expansion of `Graph.IsLamanGraph`. -/
theorem isLamanGraph_def (G : Graph α β) : G.IsLamanGraph = G.IsKLTight 2 3 := by rw [IsLamanGraph]

/-- Logical characterization of `Graph.IsLamanGraph`. -/
@[simp, grind =] theorem isLamanGraph_iff : G.IsLamanGraph ↔ G.IsKLTight 2 3 := by
  rw [isLamanGraph_def]

/-- Unpack `IsLamanGraph` as `IsKLTight 2 3`. -/
theorem IsLamanGraph.isKLTight (hG : G.IsLamanGraph) : G.IsKLTight 2 3 := hG

/-- Every Laman graph is Laman-sparse. -/
theorem IsLamanGraph.isLamanSparse (hG : G.IsLamanGraph) : G.IsLamanSparse := hG.1

/-- Laman edge-count identity `|E(G)| + 3 = 2 * |V(G)|`. -/
theorem IsLamanGraph.ncard_edgeSet_add_three_eq (hG : G.IsLamanGraph) :
    E(G).ncard + 3 = 2 * V(G).ncard := hG.2

end Definitions

/-! ### Vertex-Span Submodularity, Multiplicity Bounds, and Laman Degree Laws -/

section VertexSpanAndLaman

variable {α : Type u} {β : Type v} {G : Graph α β} {k ℓ : ℕ} {A B F F₁ F₂ : Set β}

/-- The incident vertex span of the empty edge set is empty. -/
@[simp] theorem edgeVertexSpan_empty (G : Graph α β) : G.edgeVertexSpan ∅ = ∅ := by ext; simp

/-- Incident vertex span commutes with binary set union. -/
@[simp] theorem edgeVertexSpan_union (G : Graph α β) (A B : Set β) :
    G.edgeVertexSpan (A ∪ B) = G.edgeVertexSpan A ∪ G.edgeVertexSpan B := by
  ext x; simp only [mem_edgeVertexSpan_iff_exists_inc, mem_union]
  exact ⟨fun ⟨e, he, hx⟩ ↦ he.elim (fun h ↦ Or.inl ⟨e, h, hx⟩) (fun h ↦ Or.inr ⟨e, h, hx⟩),
    fun h ↦ h.elim (fun ⟨e, he, hx⟩ ↦ ⟨e, Or.inl he, hx⟩) (fun ⟨e, he, hx⟩ ↦ ⟨e, Or.inr he, hx⟩)⟩

/-- Incident vertex span of `insert e F` splits as `V_G({e}) ∪ V_G(F)`. -/
theorem edgeVertexSpan_insert (G : Graph α β) (e : β) (F : Set β) :
    G.edgeVertexSpan (insert e F) = G.edgeVertexSpan {e} ∪ G.edgeVertexSpan F := by
  rw [← singleton_union, edgeVertexSpan_union]

/-- Monotonicity of `Graph.edgeVertexSpan` with respect to edge inclusion. -/
@[gcongr] theorem edgeVertexSpan_mono (G : Graph α β) (hAB : A ⊆ B) :
    G.edgeVertexSpan A ⊆ G.edgeVertexSpan B := fun _ hx ↦ by
  obtain ⟨hxV, e, heA, hex⟩ := mem_edgeVertexSpan_iff.mp hx
  exact mem_edgeVertexSpan_iff.mpr ⟨hxV, e, hAB heA, hex⟩

/-- The vertex span of an intersection is contained in the intersection of vertex spans. -/
theorem edgeVertexSpan_inter_subset (G : Graph α β) (A B : Set β) :
    G.edgeVertexSpan (A ∩ B) ⊆ G.edgeVertexSpan A ∩ G.edgeVertexSpan B :=
  subset_inter (G.edgeVertexSpan_mono inter_subset_left) (G.edgeVertexSpan_mono inter_subset_right)

/-- An ambient label outside `E(G)` has empty singleton vertex span. -/
theorem edgeVertexSpan_singleton_eq_empty_of_notMem {e : β} (he : e ∉ E(G)) :
    G.edgeVertexSpan {e} = ∅ := by
  ext x; simp only [mem_edgeVertexSpan_iff_exists_inc, mem_singleton_iff, exists_eq_left,
    mem_empty_iff_false, iff_false]
  exact not_inc_of_notMem_edgeSet he

/-- If `e` links `x` and `y` in `G`, then `G.edgeVertexSpan {e} = {x, y}`. -/
theorem edgeVertexSpan_singleton_eq_pair {e : β} {x y : α} (h : G.IsLink e x y) :
    G.edgeVertexSpan {e} = {x, y} := by
  ext z; rw [mem_edgeVertexSpan_iff_exists_inc, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨f, hf, hfz⟩ ↦ ?_, fun h' ↦ h'.elim (fun hzx ↦ hzx ▸ ⟨e, rfl, h.inc_left⟩)
    (fun hzy ↦ hzy ▸ ⟨e, rfl, h.inc_right⟩)⟩
  rw [mem_singleton_iff] at hf; subst hf; exact hfz.eq_or_eq_of_isLink h

/-- If `e` is a loop at `x` in `G`, then `G.edgeVertexSpan {e} = {x}`. -/
theorem edgeVertexSpan_singleton_of_isLoopAt {e : β} {x : α} (h : G.IsLoopAt e x) :
    G.edgeVertexSpan {e} = {x} := by rw [G.edgeVertexSpan_singleton_eq_pair h, pair_eq_singleton]

private lemma finite_edgeVertexSpan_singleton (G : Graph α β) (e : β) :
    (G.edgeVertexSpan {e}).Finite := by
  by_cases he : e ∈ E(G)
  · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [G.edgeVertexSpan_singleton_eq_pair hxy]; exact (finite_singleton y).insert x
  · rw [G.edgeVertexSpan_singleton_eq_empty_of_notMem he]; exact finite_empty

/-- The incident vertex span of any finite edge set `F` is finite. -/
theorem finite_edgeVertexSpan {F : Set β} (hF : F.Finite) : (G.edgeVertexSpan F).Finite := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ ih =>
    rw [edgeVertexSpan_insert]; exact (G.finite_edgeVertexSpan_singleton _).union ih

/-- Every actual edge `e ∈ E(G)` spans at least `1` and at most `2` vertices. -/
theorem ncard_edgeVertexSpan_singleton_bounds {e : β} (he : e ∈ E(G)) :
    1 ≤ (G.edgeVertexSpan {e}).ncard ∧ (G.edgeVertexSpan {e}).ncard ≤ 2 := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  rw [G.edgeVertexSpan_singleton_eq_pair hxy]
  by_cases h : x = y
  · subst h; simp
  · rw [ncard_pair h]; omega

/-- For `e ∈ E(G)`, `|V_G({e})| = 1` holds if and only if `e` is a loop in `G`. -/
theorem ncard_edgeVertexSpan_singleton_eq_one_iff_isLoop {e : β} (he : e ∈ E(G)) :
    (G.edgeVertexSpan {e}).ncard = 1 ↔ ∃ x, G.IsLoopAt e x := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  rw [G.edgeVertexSpan_singleton_eq_pair hxy]
  by_cases h : x = y
  · subst h; simp only [pair_eq_singleton, ncard_singleton, true_iff]; exact ⟨x, hxy⟩
  · rw [ncard_pair h]
    exact ⟨by omega, fun ⟨z, hz⟩ ↦
      (h ((hz.eq_of_inc hxy.inc_left).symm.trans (hz.eq_of_inc hxy.inc_right))).elim⟩

/-- For `e ∈ E(G)`, `|V_G({e})| = 2` holds if and only if `e` is a nonloop edge of `G`. -/
theorem ncard_edgeVertexSpan_singleton_eq_two_iff_nonloop {e : β} (he : e ∈ E(G)) :
    (G.edgeVertexSpan {e}).ncard = 2 ↔ ∀ x, ¬ G.IsLoopAt e x := by
  have hb := G.ncard_edgeVertexSpan_singleton_bounds he
  have h1 := G.ncard_edgeVertexSpan_singleton_eq_one_iff_isLoop he
  refine ⟨fun _ x hx ↦ by have := h1.mpr ⟨x, hx⟩; omega, fun hnl ↦ ?_⟩
  have : (G.edgeVertexSpan {e}).ncard ≠ 1 := fun hc ↦ let ⟨x, hx⟩ := h1.mp hc; hnl x hx
  omega

private lemma ncard_edgeVertexSpan_singleton_le_two (G : Graph α β) (e : β) :
    (G.edgeVertexSpan {e}).ncard ≤ 2 := by
  by_cases he : e ∈ E(G)
  · exact (G.ncard_edgeVertexSpan_singleton_bounds he).2
  · rw [G.edgeVertexSpan_singleton_eq_empty_of_notMem he, ncard_empty]; omega

/-- For every finite set `F : Set β`, `|V_G(F)| ≤ 2 * |F|`. -/
theorem ncard_edgeVertexSpan_le_two_mul {F : Set β} (hF : F.Finite) :
    (G.edgeVertexSpan F).ncard ≤ 2 * F.ncard := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | @insert e s hes hs ih =>
    rw [edgeVertexSpan_insert, ncard_insert_of_notMem hes hs]
    have hunion := ncard_union_le (G.edgeVertexSpan {e}) (G.edgeVertexSpan s)
    have he := G.ncard_edgeVertexSpan_singleton_le_two e
    omega

/-- **Submodularity of Incident Vertex-Span Cardinality**: for finite `A, B : Set β`,
`|V_G(A ∪ B)| + |V_G(A ∩ B)| ≤ |V_G(A)| + |V_G(B)|`. -/
theorem ncard_edgeVertexSpan_union_add_inter_le (hA : A.Finite) (hB : B.Finite) :
    (G.edgeVertexSpan (A ∪ B)).ncard + (G.edgeVertexSpan (A ∩ B)).ncard ≤
      (G.edgeVertexSpan A).ncard + (G.edgeVertexSpan B).ncard := by
  have hVA := G.finite_edgeVertexSpan hA
  rw [edgeVertexSpan_union,
    ← ncard_union_add_ncard_inter (G.edgeVertexSpan A) (G.edgeVertexSpan B) hVA
      (G.finite_edgeVertexSpan hB)]
  exact Nat.add_le_add_left
    (ncard_le_ncard (G.edgeVertexSpan_inter_subset A B) (hVA.inter_of_left _)) _

/-- Strict vertex-span submodularity on overlapping vertex spans: if `V_G(A) ∩ V_G(B)` is
nonempty for finite `A, B : Set β`, then `|V_G(A ∪ B)| + 1 ≤ |V_G(A)| + |V_G(B)|`. -/
theorem ncard_edgeVertexSpan_union_add_one_le_of_inter_nonempty (hA : A.Finite) (hB : B.Finite)
    (hne : (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).Nonempty) :
    (G.edgeVertexSpan (A ∪ B)).ncard + 1 ≤
      (G.edgeVertexSpan A).ncard + (G.edgeVertexSpan B).ncard := by
  have hVA := G.finite_edgeVertexSpan hA
  have hident := ncard_union_add_ncard_inter (G.edgeVertexSpan A) (G.edgeVertexSpan B) hVA
    (G.finite_edgeVertexSpan hB)
  have hpos : 1 ≤ (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).ncard :=
    (ncard_pos (hVA.inter_of_left _)).mpr hne
  rw [edgeVertexSpan_union]; omega

/-- Subset `(k, ℓ)`-sparsity is hereditary under `F₁ ⊆ F₂`. -/
theorem IsKLSparseSet.subset (hF₂ : G.IsKLSparseSet k ℓ F₂) (hsub : F₁ ⊆ F₂) :
    G.IsKLSparseSet k ℓ F₁ :=
  ⟨hsub.trans hF₂.subset_edgeSet, hF₂.finite.subset hsub,
    fun _ hF' hne ↦ hF₂.ncard_add_le (hF'.trans hsub) hne⟩

/-- Any `(k, ℓ)`-sparse edge subset containing a loop forces `ℓ < k`. -/
theorem IsKLSparseSet.lt_of_isLoopAt {e : β} {x : α} (hF : G.IsKLSparseSet k ℓ F)
    (heF : e ∈ F) (hl : G.IsLoopAt e x) : ℓ < k := by
  have hle := hF.ncard_add_le (singleton_subset_iff.mpr heF) (singleton_nonempty e)
  rw [G.edgeVertexSpan_singleton_of_isLoopAt hl, ncard_singleton, ncard_singleton, mul_one] at hle
  omega

/-- When `k ≤ ℓ`, no edge of a `(k, ℓ)`-sparse subset `F` can be a loop in `G`. -/
theorem IsKLSparseSet.not_isLoopAt_of_le (hF : G.IsKLSparseSet k ℓ F) (hkℓ : k ≤ ℓ)
    {e : β} (heF : e ∈ F) (x : α) : ¬ G.IsLoopAt e x :=
  fun hl ↦ not_lt_of_ge hkℓ (hF.lt_of_isLoopAt heF hl)

/-- When `k ≤ ℓ`, restricting `G` to any `(k, ℓ)`-sparse subset `F` yields a loopless multigraph. -/
theorem IsKLSparseSet.loopless_restrict_of_le (hF : G.IsKLSparseSet k ℓ F) (hkℓ : k ≤ ℓ) :
    (G.restrict F).Loopless :=
  ⟨fun _ x hl ↦
    hF.not_isLoopAt_of_le hkℓ (restrict_isLoopAt.mp hl).2 x (restrict_isLoopAt.mp hl).1⟩

/-- Every `(k, ℓ)`-sparse multigraph with `k ≤ ℓ` is loopless. -/
theorem IsKLSparse.loopless_of_le (hG : G.IsKLSparse k ℓ) (hkℓ : k ≤ ℓ) : G.Loopless :=
  ⟨fun _ x hl ↦ hG.isKLSparseSet_edgeSet.not_isLoopAt_of_le hkℓ hl.edge_mem x hl⟩

/-- Non-truncating parallel-edge multiplicity bound: for `x ≠ y`, if `{e ∈ F | G.IsLink e x y}` is
nonempty inside a `(k, ℓ)`-sparse set `F`, then `{e ∈ F | G.IsLink e x y}.ncard + ℓ ≤ 2 * k`. -/
theorem IsKLSparseSet.ncard_parallel_add_le (hF : G.IsKLSparseSet k ℓ F) {x y : α} (hxy : x ≠ y)
    (hne : {e ∈ F | G.IsLink e x y}.Nonempty) :
    {e ∈ F | G.IsLink e x y}.ncard + ℓ ≤ 2 * k := by
  obtain ⟨e₀, he₀P⟩ := hne
  have hVP : G.edgeVertexSpan {e ∈ F | G.IsLink e x y} = {x, y} := by
    ext z; rw [mem_edgeVertexSpan_iff_exists_inc, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, heP, hez⟩ ↦ hez.eq_or_eq_of_isLink heP.2, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨e₀, he₀P, he₀P.2.inc_left⟩, ⟨e₀, he₀P, he₀P.2.inc_right⟩]
  have hle := hF.ncard_add_le (sep_subset _ _) ⟨e₀, he₀P⟩
  rw [hVP, ncard_pair hxy] at hle; omega

/-- Parallel-edge multiplicity bound: for distinct vertices `x ≠ y` and any `(k, ℓ)`-sparse set `F`,
at most `2 * k - ℓ` edges of `F` link `x` and `y` (sharp even for `2 * k ≤ ℓ`, where `P = ∅`). -/
theorem IsKLSparseSet.ncard_parallel_le (hF : G.IsKLSparseSet k ℓ F) {x y : α} (hxy : x ≠ y) :
    {e ∈ F | G.IsLink e x y}.ncard ≤ 2 * k - ℓ := by
  rcases {e ∈ F | G.IsLink e x y}.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  · have := hF.ncard_parallel_add_le hxy hne; omega

/-- Restricting `G` to any `(2, 3)`-sparse (Laman-sparse) subset `F` produces a simple multigraph.
-/
theorem IsKLSparseSet.simple_restrict (hF : G.IsKLSparseSet 2 3 F) : (G.restrict F).Simple := by
  have hloop : (G.restrict F).Loopless := hF.loopless_restrict_of_le (by omega)
  refine { toLoopless := hloop, eq_of_isLink := fun e f x y he hf ↦ ?_ }
  have hxy : x ≠ y := he.ne
  by_contra hef
  have hpair : ({e, f} : Set β) ⊆ {g ∈ F | G.IsLink g x y} := fun g hg ↦
    (mem_insert_iff.mp hg).elim (fun hge ↦ hge ▸ ⟨he.1, he.2⟩)
      (fun hg' ↦ (mem_singleton_iff.mp hg') ▸ ⟨hf.1, hf.2⟩)
  have hge2 : 2 ≤ {g ∈ F | G.IsLink g x y}.ncard := by
    simpa only [ncard_pair hef] using ncard_le_ncard hpair (hF.finite.subset (sep_subset _ _))
  have hle4 := hF.ncard_parallel_add_le hxy ⟨e, he.1, he.2⟩
  omega

/-- Every Laman-sparse (`(2, 3)`-sparse) multigraph is simple. -/
theorem IsLamanSparse.simple (hG : G.IsLamanSparse) : G.Simple :=
  G.restrict_self ▸ hG.isKLSparse.isKLSparseSet_edgeSet.simple_restrict

/-- Degenerate parameter regime: when `2 * k ≤ ℓ`, the only `(k, ℓ)`-sparse subset of `E(G)` is
`∅`. -/
theorem eq_empty_of_isKLSparseSet_of_two_mul_le (hℓ : 2 * k ≤ ℓ) (hF : G.IsKLSparseSet k ℓ F) :
    F = ∅ := by
  by_contra hne
  obtain ⟨e, heF⟩ := ne_empty_iff_nonempty.mp hne
  have hle := hF.ncard_add_le (singleton_subset_iff.mpr heF) (singleton_nonempty e)
  have hb := (G.ncard_edgeVertexSpan_singleton_bounds (hF.subset_edgeSet heF)).2
  have hmul := Nat.mul_le_mul_left k hb
  rw [ncard_singleton] at hle; omega

/-- Induced-subgraph edge bound from `(k, ℓ)`-sparsity of `E(G)`: for any finite vertex set `U`
whose induced subgraph `G.induce U` has at least one edge, `|E(G[U])| + ℓ ≤ k * |U|`. -/
theorem IsKLSparseSet.ncard_edgeSet_induce_add_le (hG : G.IsKLSparseSet k ℓ E(G)) {U : Set α}
    (hUfin : U.Finite) (hne : E(G.induce U).Nonempty) :
    E(G.induce U).ncard + ℓ ≤ k * U.ncard := by
  have hspanU : G.edgeVertexSpan E(G.induce U) ⊆ U := fun z hz ↦ by
    obtain ⟨-, e, ⟨x, y, hxy, hxU, hyU⟩, hez⟩ := mem_edgeVertexSpan_iff.mp hz
    exact (hez.eq_or_eq_of_isLink hxy).elim (· ▸ hxU) (· ▸ hyU)
  have hsubE : E(G.induce U) ⊆ E(G) := fun _ ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem
  exact (hG.ncard_add_le hsubE hne).trans
    (Nat.mul_le_mul_left k (ncard_le_ncard hspanU hUfin))

/-- Unconditional induced-subgraph edge bound when `ℓ ≤ 2 * k` and `2 ≤ U.ncard`: for any finite
vertex set `U` and `(k, ℓ)`-sparse `E(G)`, `|E(G[U])| + ℓ ≤ k * |U|`. -/
theorem IsKLSparseSet.ncard_edgeSet_induce_add_le_of_two_le (hG : G.IsKLSparseSet k ℓ E(G))
    {U : Set α} (hUfin : U.Finite) (hℓ : ℓ ≤ 2 * k) (hU : 2 ≤ U.ncard) :
    E(G.induce U).ncard + ℓ ≤ k * U.ncard := by
  rcases E(G.induce U).eq_empty_or_nonempty with h0 | hne
  · rw [h0, ncard_empty, zero_add]
    exact hℓ.trans (by simpa only [mul_comm 2 k] using Nat.mul_le_mul_left k hU)
  · exact hG.ncard_edgeSet_induce_add_le hUfin hne

/-- Graph-level induced-subgraph edge bound: if `G` is `(k, ℓ)`-sparse and `U ⊆ V(G)` satisfies
`E(G.induce U).Nonempty`, then `|E(G[U])| + ℓ ≤ k * |U|`. -/
theorem IsKLSparse.ncard_edgeSet_induce_add_le (hG : G.IsKLSparse k ℓ) {U : Set α}
    (hUV : U ⊆ V(G)) (hne : E(G.induce U).Nonempty) :
    E(G.induce U).ncard + ℓ ≤ k * U.ncard :=
  hG.isKLSparseSet_edgeSet.ncard_edgeSet_induce_add_le (hG.finite_vertexSet.subset hUV) hne

/-- Graph-level unconditional induced-subgraph edge bound: if `G` is `(k, ℓ)`-sparse with
`ℓ ≤ 2 * k`, then `|E(G[U])| + ℓ ≤ k * |U|` for every `U ⊆ V(G)` with `2 ≤ |U|`. -/
theorem IsKLSparse.ncard_edgeSet_induce_add_le_of_two_le (hG : G.IsKLSparse k ℓ) {U : Set α}
    (hUV : U ⊆ V(G)) (hℓ : ℓ ≤ 2 * k) (hU : 2 ≤ U.ncard) :
    E(G.induce U).ncard + ℓ ≤ k * U.ncard :=
  hG.isKLSparseSet_edgeSet.ncard_edgeSet_induce_add_le_of_two_le
    (hG.finite_vertexSet.subset hUV) hℓ hU

/-- Every Laman graph (`(2, 3)`-tight) automatically has at least `2` vertices. -/
theorem IsLamanGraph.two_le_ncard_vertexSet (hG : G.IsLamanGraph) : 2 ≤ V(G).ncard := by
  have := hG.ncard_edgeSet_add_three_eq; omega

/-- Every Laman graph automatically has at least `1` edge. -/
theorem IsLamanGraph.one_le_ncard_edgeSet (hG : G.IsLamanGraph) : 1 ≤ E(G).ncard := by
  have := hG.two_le_ncard_vertexSet; have := hG.ncard_edgeSet_add_three_eq; omega

/-- Every Laman graph is simple (loopless and without parallel edges). -/
theorem IsLamanGraph.simple (hG : G.IsLamanGraph) : G.Simple := hG.isLamanSparse.simple

/-- A Laman graph has no isolated vertices: every actual vertex `v ∈ V(G)` has degree at least `1`.
-/
theorem IsLamanGraph.one_le_degree (hG : G.IsLamanGraph) {v : α} (hv : v ∈ V(G)) :
    1 ≤ G.degree v := by
  by_contra hlt
  have hEfin := hG.isKLTight.isKLSparse.finite_edgeSet
  have hVfin := hG.isKLTight.isKLSparse.finite_vertexSet
  have : Finite E(G) := hEfin.to_subtype
  have hinc0 : G.incidenceSet v = ∅ :=
    (G.degree_eq_zero_iff (G.finite_incidenceSet v)).mp (by omega)
  have hspan : G.edgeVertexSpan E(G) ⊆ V(G) \ {v} := fun x hx ↦ by
    obtain ⟨hxV, e, -, hex⟩ := mem_edgeVertexSpan_iff.mp hx
    refine ⟨hxV, fun hxv ↦ ?_⟩
    have hmem : e ∈ G.incidenceSet v := mem_singleton_iff.mp hxv ▸ hex
    exact notMem_empty e (hinc0 ▸ hmem)
  have hVstep := ncard_sdiff_singleton_add_one hv hVfin
  have hspan_le := ncard_le_ncard hspan hVfin.sdiff
  have hEne : E(G).Nonempty := (ncard_pos hEfin).mp hG.one_le_ncard_edgeSet
  have hsparse := hG.isLamanSparse.isKLSparse.isKLSparseSet_edgeSet.self_ncard_add_le hEne
  have htight := hG.ncard_edgeSet_add_three_eq
  omega

/-- On `2` vertices, a Laman graph has `1` edge and every actual vertex has degree `1`. -/
theorem IsLamanGraph.ncard_edgeSet_eq_one_and_degree_eq_one (hG : G.IsLamanGraph)
    (hV : V(G).ncard = 2) : E(G).ncard = 1 ∧ ∀ v ∈ V(G), G.degree v = 1 := by
  have hE1 : E(G).ncard = 1 := by have := hG.ncard_edgeSet_add_three_eq; omega
  refine ⟨hE1, fun v hv ↦ ?_⟩
  have hge1 := hG.one_le_degree hv
  have : G.Loopless := hG.simple.toLoopless
  have hle1 : G.degree v ≤ 1 := by
    rw [G.degree_eq_incidenceCount, G.incidenceCount_def, ← hE1]
    exact ncard_le_ncard (G.incidenceSet_subset_edgeSet v) hG.isKLTight.isKLSparse.finite_edgeSet
  omega

/-- Every Laman graph on `3 ≤ V(G).ncard` vertices has minimum degree at least `2`. -/
theorem IsLamanGraph.two_le_degree (hG : G.IsLamanGraph) (hV : 3 ≤ V(G).ncard)
    {v : α} (hv : v ∈ V(G)) : 2 ≤ G.degree v := by
  have hge1 := hG.one_le_degree hv
  by_contra hlt
  have : G.Loopless := hG.simple.toLoopless
  have hinc_card : (G.incidenceSet v).ncard = 1 := by
    rw [← G.incidenceCount_def, ← G.degree_eq_incidenceCount]; omega
  obtain ⟨ev, hev_eq⟩ := ncard_eq_one.mp hinc_card
  have hevE : ev ∈ E(G) := G.incidenceSet_subset_edgeSet v (hev_eq.symm ▸ mem_singleton ev)
  have hEfin := hG.isKLTight.isKLSparse.finite_edgeSet
  have hVfin := hG.isKLTight.isKLSparse.finite_vertexSet
  have hF'step := ncard_sdiff_singleton_add_one hevE hEfin
  have htight := hG.ncard_edgeSet_add_three_eq
  have hF'ne : (E(G) \ {ev}).Nonempty := (ncard_pos hEfin.sdiff).mp (by omega)
  have hspan : G.edgeVertexSpan (E(G) \ {ev}) ⊆ V(G) \ {v} := fun x hx ↦ by
    obtain ⟨hxV, f, hfF', hfx⟩ := mem_edgeVertexSpan_iff.mp hx
    refine ⟨hxV, fun hxv ↦ hfF'.2 ?_⟩
    have hf_mem : f ∈ G.incidenceSet v := mem_singleton_iff.mp hxv ▸ hfx
    rwa [hev_eq] at hf_mem
  have hspan_le := ncard_le_ncard hspan hVfin.sdiff
  have hVstep := ncard_sdiff_singleton_add_one hv hVfin
  have hsparse :=
    hG.isLamanSparse.isKLSparse.isKLSparseSet_edgeSet.ncard_add_le sdiff_subset hF'ne
  omega

/-- **Laman Low-Degree Existence**: every Laman graph on `3 ≤ V(G).ncard` vertices contains an
actual vertex `v ∈ V(G)` satisfying `2 ≤ G.degree v ∧ G.degree v ≤ 3`. -/
theorem IsLamanGraph.exists_degree_bounds (hG : G.IsLamanGraph) (hV : 3 ≤ V(G).ncard) :
    ∃ v ∈ V(G), 2 ≤ G.degree v ∧ G.degree v ≤ 3 := by
  by_contra hall; push Not at hall
  have hfour : ∀ v ∈ V(G), 4 ≤ G.degree v := fun v hv ↦ by
    have := hall v hv (hG.two_le_degree hV hv); omega
  have : Finite V(G) := hG.isKLTight.isKLSparse.finite_vertexSet.to_subtype
  have : Finite E(G) := hG.isKLTight.isKLSparse.finite_edgeSet.to_subtype
  let VF : Finset α := (toFinite V(G)).toFinset
  have hge : ∑ _ ∈ VF, 4 ≤ ∑ v ∈ VF, G.degree v :=
    Finset.sum_le_sum fun v hv ↦ hfour v ((toFinite V(G)).mem_toFinset.mp hv)
  rw [Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card V(G) (toFinite V(G)),
    G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet] at hge
  have htight := hG.ncard_edgeSet_add_three_eq
  omega

end VertexSpanAndLaman

/-! ### Overlap Closure of Tight Subsets, Lee--Streinu Count Matroids, and Cycle Matroid Equality -/

section CountMatroid

variable {α : Type u} {β : Type v} {G : Graph α β} {k ℓ : ℕ}

/-- **Overlap Closure (Shared Edge)**: inside any `(k, ℓ)`-sparse set `I`, if `A, B ⊆ I` are
`(k, ℓ)`-tight and `(A ∩ B).Nonempty`, then both `A ∪ B` and `A ∩ B` are `(k, ℓ)`-tight. -/
theorem IsKLTightSet.union_and_inter_of_inter_nonempty {I A B : Set β}
    (hI : G.IsKLSparseSet k ℓ I) (hA : G.IsKLTightSet k ℓ A) (hB : G.IsKLTightSet k ℓ B)
    (hAI : A ⊆ I) (hBI : B ⊆ I) (hAB : (A ∩ B).Nonempty) :
    G.IsKLTightSet k ℓ (A ∪ B) ∧ G.IsKLTightSet k ℓ (A ∩ B) := by
  have hU_sp : G.IsKLSparseSet k ℓ (A ∪ B) := hI.subset (union_subset hAI hBI)
  have hI_sp : G.IsKLSparseSet k ℓ (A ∩ B) := hI.subset (inter_subset_left.trans hAI)
  have hUne : (A ∪ B).Nonempty := hA.nonempty.mono subset_union_left
  have hU_le := hU_sp.self_ncard_add_le hUne
  have hI_le := hI_sp.self_ncard_add_le hAB
  have hsubmod := Nat.mul_le_mul_left k
    (G.ncard_edgeVertexSpan_union_add_inter_le hA.finite hB.finite)
  rw [Nat.mul_add, Nat.mul_add, ← hA.ncard_add_eq, ← hB.ncard_add_eq] at hsubmod
  have hcard := ncard_union_add_ncard_inter A B hA.finite hB.finite
  exact ⟨⟨hUne, hU_sp, by omega⟩, ⟨hAB, hI_sp, by omega⟩⟩

/-- **Overlap Closure (Two Shared Vertices)**: for `ℓ < 2 * k`, if `A, B ⊆ I` are `(k, ℓ)`-tight
inside a `(k, ℓ)`-sparse set `I` and `2 ≤ |V_G(A) ∩ V_G(B)|`, then `A ∪ B` is `(k, ℓ)`-tight. -/
theorem IsKLTightSet.union_of_two_le_ncard_inter {I A B : Set β}
    (hI : G.IsKLSparseSet k ℓ I) (hA : G.IsKLTightSet k ℓ A) (hB : G.IsKLTightSet k ℓ B)
    (hAI : A ⊆ I) (hBI : B ⊆ I) (hℓ : ℓ < 2 * k)
    (hV : 2 ≤ (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).ncard) :
    G.IsKLTightSet k ℓ (A ∪ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with hdisj | hAB
  · have hU_sp := hI.subset (union_subset hAI hBI)
    have hUne : (A ∪ B).Nonempty := hA.nonempty.mono subset_union_left
    have hU_le := hU_sp.self_ncard_add_le hUne
    have hcard := ncard_union_eq (disjoint_iff_inter_eq_empty.mpr hdisj) hA.finite hB.finite
    have hVident := congrArg (k * ·) (ncard_union_add_ncard_inter
      (G.edgeVertexSpan A) (G.edgeVertexSpan B)
      (G.finite_edgeVertexSpan hA.finite) (G.finite_edgeVertexSpan hB.finite))
    rw [Nat.mul_add, Nat.mul_add, ← edgeVertexSpan_union,
      ← hA.ncard_add_eq, ← hB.ncard_add_eq] at hVident
    have hkt := Nat.mul_le_mul_left k hV
    omega
  · exact (hA.union_and_inter_of_inter_nonempty hI hB hAI hBI hAB).1

/-- **Overlap Closure (`ℓ ≤ k` and One Shared Vertex)**: for `ℓ ≤ k`, if `A, B ⊆ I` are
`(k, ℓ)`-tight inside a `(k, ℓ)`-sparse set `I` and `(V_G(A) ∩ V_G(B)).Nonempty`, then `A ∪ B` is
`(k, ℓ)`-tight. -/
theorem IsKLTightSet.union_of_le_of_inter_nonempty {I A B : Set β}
    (hI : G.IsKLSparseSet k ℓ I) (hA : G.IsKLTightSet k ℓ A) (hB : G.IsKLTightSet k ℓ B)
    (hAI : A ⊆ I) (hBI : B ⊆ I) (hℓk : ℓ ≤ k)
    (hV : (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).Nonempty) :
    G.IsKLTightSet k ℓ (A ∪ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with hdisj | hAB
  · have hU_sp := hI.subset (union_subset hAI hBI)
    have hUne : (A ∪ B).Nonempty := hA.nonempty.mono subset_union_left
    have hU_le := hU_sp.self_ncard_add_le hUne
    have hcard := ncard_union_eq (disjoint_iff_inter_eq_empty.mpr hdisj) hA.finite hB.finite
    have hVA := G.finite_edgeVertexSpan hA.finite
    have hVident := congrArg (k * ·) (ncard_union_add_ncard_inter
      (G.edgeVertexSpan A) (G.edgeVertexSpan B) hVA (G.finite_edgeVertexSpan hB.finite))
    rw [Nat.mul_add, Nat.mul_add, ← edgeVertexSpan_union,
      ← hA.ncard_add_eq, ← hB.ncard_add_eq] at hVident
    have ht : 1 ≤ (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).ncard :=
      (ncard_pos (hVA.inter_of_left _)).mpr hV
    have hℓ_le : ℓ ≤ k * (G.edgeVertexSpan A ∩ G.edgeVertexSpan B).ncard :=
      hℓk.trans (by simpa only [mul_one] using Nat.mul_le_mul_left k ht)
    exact ⟨hUne, hU_sp, by omega⟩
  · exact (hA.union_and_inter_of_inter_nonempty hI hB hAI hBI hAB).1

private lemma exists_isKLTightSet_subset_of_not_insert (hk : 1 ≤ k) {I J : Set β}
    (hI : G.IsKLSparseSet k ℓ I) (hJ : G.IsKLSparseSet k ℓ J) {e : β}
    (heJ : e ∈ J) (hnot : ¬ G.IsKLSparseSet k ℓ (insert e I)) :
    ∃ T ⊆ I, G.IsKLTightSet k ℓ T ∧ G.edgeVertexSpan {e} ⊆ G.edgeVertexSpan T := by
  have hinsE : insert e I ⊆ E(G) := insert_subset (hJ.subset_edgeSet heJ) hI.subset_edgeSet
  have hinsFin : (insert e I).Finite := hI.finite.insert e
  rw [isKLSparseSet_iff, and_iff_right hinsE, and_iff_right hinsFin] at hnot
  push Not at hnot
  obtain ⟨F', hF'sub, hF'ne, hF'lt⟩ := hnot
  have heF' : e ∈ F' := by
    by_contra he_not
    have hF'I : F' ⊆ I := fun f hf ↦
      (mem_insert_iff.mp (hF'sub hf)).resolve_left fun hfe ↦ he_not (hfe ▸ hf)
    exact not_le_of_gt hF'lt (hI.ncard_add_le hF'I hF'ne)
  let T : Set β := F' \ {e}
  have hTI : T ⊆ I := fun f ⟨hfF', hfe⟩ ↦ (mem_insert_iff.mp (hF'sub hfF')).resolve_left hfe
  have hTfin : T.Finite := hI.finite.subset hTI
  have hF'eq : F' = insert e T := by
    ext f; simp only [T, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    exact ⟨fun hf ↦ by_cases Or.inl fun hfe ↦ Or.inr ⟨hf, hfe⟩,
      fun h ↦ h.elim (fun hfe ↦ hfe ▸ heF') And.left⟩
  have hTne : T.Nonempty := by
    by_contra hTempty
    rw [hF'eq, not_nonempty_iff_eq_empty.mp hTempty, insert_empty_eq] at hF'lt
    have := (hJ.subset (singleton_subset_iff.mpr heJ)).self_ncard_add_le (singleton_nonempty e)
    omega
  have he_not_T : e ∉ T := fun h ↦ h.2 rfl
  have hF'card : F'.ncard = T.ncard + 1 := by rw [hF'eq, ncard_insert_of_notMem he_not_T hTfin]
  have hT_sp : G.IsKLSparseSet k ℓ T := hI.subset hTI
  have hT_le := hT_sp.self_ncard_add_le hTne
  have hVF'fin : (G.edgeVertexSpan F').Finite := G.finite_edgeVertexSpan (hinsFin.subset hF'sub)
  have hk_mono : k * (G.edgeVertexSpan T).ncard ≤ k * (G.edgeVertexSpan F').ncard :=
    Nat.mul_le_mul_left k (ncard_le_ncard (G.edgeVertexSpan_mono sdiff_subset) hVF'fin)
  have hTeq_tight : T.ncard + ℓ = k * (G.edgeVertexSpan T).ncard := by omega
  have hVcard_eq : (G.edgeVertexSpan T).ncard = (G.edgeVertexSpan F').ncard :=
    Nat.eq_of_mul_eq_mul_left (by omega) (by omega : k * _ = k * _)
  have hVeq : G.edgeVertexSpan T = G.edgeVertexSpan F' :=
    eq_of_subset_of_ncard_le (G.edgeVertexSpan_mono sdiff_subset) hVcard_eq.symm.le hVF'fin
  exact ⟨T, hTI, ⟨hTne, hT_sp, hTeq_tight⟩,
    hVeq ▸ G.edgeVertexSpan_mono (singleton_subset_iff.mpr heF')⟩

private lemma exists_maximal_isKLTightSet_subset {I T : Set β} (hIfin : I.Finite)
    (hTI : T ⊆ I) (hT : G.IsKLTightSet k ℓ T) :
    ∃ M, T ⊆ M ∧ Maximal (fun S ↦ S ⊆ I ∧ G.IsKLTightSet k ℓ S) M := by
  let s : Set (Set β) := {S | T ⊆ S ∧ S ⊆ I ∧ G.IsKLTightSet k ℓ S}
  obtain ⟨M, ⟨hTM, hMI, hMt⟩, hMmax⟩ :=
    Finite.exists_maximalFor id s (hIfin.finite_subsets.subset fun _ hS ↦ hS.2.1)
      ⟨T, Subset.rfl, hTI, hT⟩
  exact ⟨M, hTM, ⟨hMI, hMt⟩, fun S ⟨hSI, hSt⟩ hMS ↦ hMmax ⟨hTM.trans hMS, hSI, hSt⟩ hMS⟩

private lemma isKLSparseSet_augment (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) {I J : Set β}
    (hI : G.IsKLSparseSet k ℓ I) (hJ : G.IsKLSparseSet k ℓ J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ G.IsKLSparseSet k ℓ (insert e I) := by
  classical
  by_contra! hno
  let P : Set β → Prop := fun S ↦ S ⊆ I ∧ G.IsKLTightSet k ℓ S
  let Mset : Set (Set β) := {M | Maximal P M}
  have hMfin : Mset.Finite := hI.finite.finite_subsets.subset fun M hM ↦ hM.prop.1
  let spanEdges : Set β → Set β := fun M ↦
    {f ∈ I ∪ J | G.edgeVertexSpan {f} ⊆ G.edgeVertexSpan M}
  have hnot_union : ∀ {M₁ M₂}, M₁ ∈ Mset → M₂ ∈ Mset → M₁ ≠ M₂ →
      ¬ G.IsKLTightSet k ℓ (M₁ ∪ M₂) := fun {M₁ M₂} hM₁ hM₂ hne htight ↦ by
    have hPU : P (M₁ ∪ M₂) := ⟨union_subset hM₁.prop.1 hM₂.prop.1, htight⟩
    exact hne (Subset.antisymm (subset_union_left.trans (hM₂.2 hPU subset_union_right))
      (subset_union_right.trans (hM₁.2 hPU subset_union_left)))
  have hdisj_span : Mset.PairwiseDisjoint spanEdges := by
    intro M₁ hM₁ M₂ hM₂ hne; rw [Function.onFun, disjoint_left]; intro f hf₁ hf₂
    have hf_sp : G.IsKLSparseSet k ℓ {f} :=
      hf₁.1.elim (fun hfI ↦ hI.subset (singleton_subset_iff.mpr hfI))
        (fun hfJ ↦ hJ.subset (singleton_subset_iff.mpr hfJ))
    have hfE : f ∈ E(G) := hf_sp.subset_edgeSet (mem_singleton f)
    have hf_sub : G.edgeVertexSpan {f} ⊆ G.edgeVertexSpan M₁ ∩ G.edgeVertexSpan M₂ :=
      subset_inter hf₁.2 hf₂.2
    rcases le_or_gt ℓ k with hℓk | hkℓ
    · obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet hfE
      have hVne : (G.edgeVertexSpan M₁ ∩ G.edgeVertexSpan M₂).Nonempty :=
        ⟨x, hf_sub (mem_edgeVertexSpan_iff.mpr ⟨hxy.left_mem, f, mem_singleton f, hxy.inc_left⟩)⟩
      exact hnot_union hM₁ hM₂ hne
        (hM₁.prop.2.union_of_le_of_inter_nonempty hI hM₂.prop.2 hM₁.prop.1 hM₂.prop.1 hℓk hVne)
    · have hf2 := (G.ncard_edgeVertexSpan_singleton_eq_two_iff_nonloop hfE).mpr
        (hf_sp.not_isLoopAt_of_le hkℓ.le (mem_singleton f))
      have hV2 : 2 ≤ (G.edgeVertexSpan M₁ ∩ G.edgeVertexSpan M₂).ncard := hf2 ▸
        ncard_le_ncard hf_sub ((G.finite_edgeVertexSpan hM₁.prop.2.finite).inter_of_left _)
      exact hnot_union hM₁ hM₂ hne
        (hM₁.prop.2.union_of_two_le_ncard_inter hI hM₂.prop.2 hM₁.prop.1 hM₂.prop.1 hℓ hV2)
  have hJM_le_IM : ∀ M ∈ Mset, (J ∩ spanEdges M).ncard ≤ (I ∩ spanEdges M).ncard := fun M hM ↦ by
    have hM_le_IM : M.ncard ≤ (I ∩ spanEdges M).ncard := ncard_le_ncard
      (fun f hfM ↦ ⟨hM.prop.1 hfM, Or.inl (hM.prop.1 hfM),
        G.edgeVertexSpan_mono (singleton_subset_iff.mpr hfM)⟩) (hI.finite.inter_of_left _)
    rcases (J ∩ spanEdges M).eq_empty_or_nonempty with h0 | hJMne
    · rw [h0, ncard_empty]; exact Nat.zero_le _
    · have hJM_le := hJ.ncard_add_le inter_subset_left hJMne
      have hVJM : G.edgeVertexSpan (J ∩ spanEdges M) ⊆ G.edgeVertexSpan M := fun x hx ↦ by
        obtain ⟨hxV, f, ⟨_, _, hfsub⟩, hfx⟩ := mem_edgeVertexSpan_iff.mp hx
        exact hfsub (mem_edgeVertexSpan_iff.mpr ⟨hxV, f, mem_singleton f, hfx⟩)
      have hk_le := Nat.mul_le_mul_left k
        (ncard_le_ncard hVJM (G.finite_edgeVertexSpan hM.prop.2.finite))
      have hMt := hM.prop.2.ncard_add_eq
      omega
  let MF : Finset (Set β) := hMfin.toFinset
  let If : Finset β := hI.finite.toFinset
  let Jf : Finset β := hJ.finite.toFinset
  let Ef : Set β → Finset β := fun M ↦
    ((hI.finite.union hJ.finite).subset (sep_subset _ _) : (spanEdges M).Finite).toFinset
  have hEf_disj : (MF : Set (Set β)).PairwiseDisjoint Ef := fun M₁ hM₁ M₂ hM₂ hne ↦ by
    rw [Function.onFun, ← Finset.disjoint_coe]
    simpa [Ef] using hdisj_span (hMfin.mem_toFinset.mp hM₁) (hMfin.mem_toFinset.mp hM₂) hne
  have hJ_le_I_on_M : ∀ M ∈ MF, (Jf ∩ Ef M).card ≤ (If ∩ Ef M).card := fun M hM ↦ by
    have hle := hJM_le_IM M (hMfin.mem_toFinset.mp hM)
    have hJeq : (Jf ∩ Ef M).card = (J ∩ spanEdges M).ncard := by
      rw [← ncard_coe_finset, Finset.coe_inter]; simp [Jf, Ef]
    have hIeq : (If ∩ Ef M).card = (I ∩ spanEdges M).ncard := by
      rw [← ncard_coe_finset, Finset.coe_inter]; simp [If, Ef]
    omega
  have hsdiff_sub : Jf \ MF.biUnion Ef ⊆ If \ MF.biUnion Ef := fun e he ↦ by
    rw [Finset.mem_sdiff] at he ⊢
    refine ⟨?_, he.2⟩
    have heJ : e ∈ J := hJ.finite.mem_toFinset.mp he.1
    by_contra heI_fin
    have heI : e ∉ I := fun h ↦ heI_fin (hI.finite.mem_toFinset.mpr h)
    obtain ⟨T, hTI, hTt, heT⟩ :=
      exists_isKLTightSet_subset_of_not_insert hk hI hJ heJ (hno e heJ heI)
    obtain ⟨M, hTM, hM⟩ := exists_maximal_isKLTightSet_subset hI.finite hTI hTt
    refine he.2 (Finset.mem_biUnion.mpr ⟨M, hMfin.mem_toFinset.mpr hM, ?_⟩)
    simp only [Ef, Finite.mem_toFinset]
    exact ⟨Or.inr heJ, heT.trans (G.edgeVertexSpan_mono hTM)⟩
  have hsplit : ∀ K : Finset β, K.card = (∑ M ∈ MF, (K ∩ Ef M).card) + (K \ MF.biUnion Ef).card :=
    fun K ↦ by
      rw [← Finset.card_biUnion (fun M₁ h₁ M₂ h₂ hne ↦
          (hEf_disj h₁ h₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right),
        ← Finset.inter_biUnion, Finset.card_inter_add_card_sdiff]
  have hJcard := hsplit Jf
  have hIcard := hsplit If
  have hsum_le := Finset.sum_le_sum hJ_le_I_on_M
  have hsdiff_le := Finset.card_le_card hsdiff_sub
  rw [ncard_eq_toFinset_card I hI.finite, ncard_eq_toFinset_card J hJ.finite] at hlt
  change If.card < Jf.card at hlt; omega

private noncomputable def countIndepMatroid (G : Graph α β) [Finite E(G)] (k ℓ : ℕ)
    (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) : IndepMatroid β :=
  IndepMatroid.ofFinite (Set.toFinite E(G)) (G.IsKLSparseSet k ℓ) (G.isKLSparseSet_empty k ℓ)
    (fun _ _ hJ hIJ ↦ hJ.subset hIJ) (fun _ _ hI hJ hlt ↦ isKLSparseSet_augment hk hℓ hI hJ hlt)
    (fun _ hI ↦ hI.subset_edgeSet)

/-- **Lee--Streinu `(k, ℓ)`-Count Matroid**: for a multigraph `G` with finitely many edges and
parameters `1 ≤ k` and `ℓ < 2 * k`, the `(k, ℓ)`-sparse edge subsets form the independent sets of a
finite matroid on ground set `E(G)`. -/
noncomputable def countMatroid (G : Graph α β) [Finite E(G)] (k ℓ : ℕ)
    (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) : Matroid β :=
  (G.countIndepMatroid k ℓ hk hℓ).matroid

/-- The ground set of `G.countMatroid k ℓ hk hℓ` is `E(G)`. -/
@[simp, grind =]
theorem countMatroid_ground (G : Graph α β) [Finite E(G)] (k ℓ : ℕ) (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) :
    (G.countMatroid k ℓ hk hℓ).E = E(G) := by rw [countMatroid]; rfl

/-- Independence in `G.countMatroid k ℓ hk hℓ` is equivalent to `G.IsKLSparseSet k ℓ F`. -/
@[simp, grind =]
theorem countMatroid_indep_iff [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) {F : Set β} :
    (G.countMatroid k ℓ hk hℓ).Indep F ↔ G.IsKLSparseSet k ℓ F := by rw [countMatroid]; rfl

/-- `G.countMatroid k ℓ hk hℓ` is a finite matroid. -/
instance instFiniteCountMatroid (G : Graph α β) [Finite E(G)] (k ℓ : ℕ)
    (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) : (G.countMatroid k ℓ hk hℓ).Finite :=
  ⟨by rw [countMatroid_ground]; exact Set.toFinite E(G)⟩

/-- An edge `e` is a matroid loop of `G.countMatroid k ℓ hk hℓ` if and only if `e ∈ E(G)`, `e` is a
graph loop of `G`, and `k ≤ ℓ`. -/
@[simp, grind =]
theorem countMatroid_isLoop_iff [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) {e : β} :
    (G.countMatroid k ℓ hk hℓ).IsLoop e ↔ e ∈ E(G) ∧ (∃ x, G.IsLoopAt e x) ∧ k ≤ ℓ := by
  have htfae : (G.countMatroid k ℓ hk hℓ).IsLoop e ↔ (G.countMatroid k ℓ hk hℓ).Dep {e} :=
    ((G.countMatroid k ℓ hk hℓ).isLoop_tfae e).out 1 4
  rw [htfae, dep_iff, countMatroid_ground, countMatroid_indep_iff, singleton_subset_iff]
  by_cases he : e ∈ E(G)
  · simp only [he, and_true, true_and]
    have hsp : G.IsKLSparseSet k ℓ {e} ↔ 1 + ℓ ≤ k * (G.edgeVertexSpan {e}).ncard := by
      rw [isKLSparseSet_iff, singleton_subset_iff, and_iff_right he,
        and_iff_right (finite_singleton e)]
      refine ⟨fun h ↦ by simpa only [ncard_singleton] using h {e} Subset.rfl (singleton_nonempty e),
        fun h F' hF' ⟨f, hf⟩ ↦ ?_⟩
      have hEq : F' = {e} := Subset.antisymm hF'
        (singleton_subset_iff.mpr ((mem_singleton_iff.mp (hF' hf)) ▸ hf))
      subst hEq; simpa only [ncard_singleton] using h
    rw [hsp]
    by_cases hloop : ∃ x, G.IsLoopAt e x
    · have h1 : (G.edgeVertexSpan {e}).ncard = 1 :=
        (G.ncard_edgeVertexSpan_singleton_eq_one_iff_isLoop he).mpr hloop
      rw [h1, mul_one]
      exact ⟨fun _ ↦ ⟨hloop, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩
    · push Not at hloop
      have h2 : (G.edgeVertexSpan {e}).ncard = 2 :=
        (G.ncard_edgeVertexSpan_singleton_eq_two_iff_nonloop he).mpr hloop
      rw [h2]
      exact ⟨fun _ ↦ (by omega : False).elim, fun ⟨⟨x, hx⟩, _⟩ ↦ (hloop x hx).elim⟩
  · simp [he]

private lemma isKLSparseSet_one_one_iff_isForest [Finite E(G)] {F : Set β} (hFE : F ⊆ E(G)) :
    G.IsKLSparseSet 1 1 F ↔ (G.restrict F).IsForest := by
  refine ⟨fun hF ↦ isForest_def.mpr fun u c hc ↦ ?_, fun hfor ↦ ?_⟩
  · classical
    let C : Set β := {e | e ∈ c.edges}
    have hCF : C ⊆ F := fun e he ↦ (c.edges_subset_edgeSet he).2
    obtain ⟨e₁, he₁⟩ := c.edges.exists_mem_of_ne_nil (by simp [hc.not_nil])
    have hCcard : C.ncard = c.length := by
      have hCeq : C = (c.edges.toFinset : Set β) := by ext; simp [C]
      rw [hCeq, ncard_coe_finset, List.toFinset_card_of_nodup ((Walk.isTrail_def c).mp hc.isTrail),
        Walk.length_edges]
    have hspan_sub : G.edgeVertexSpan C ⊆ (c.support.tail.toFinset : Set α) := fun x hx ↦ by
      obtain ⟨-, e, heC, hex⟩ := mem_edgeVertexSpan_iff.mp hx
      obtain ⟨a, b, hab, q, r, hEq⟩ := Walk.mem_edges_iff_exists_append.mp heC
      have hx_supp : x ∈ c.support := (hex.eq_or_eq_of_isLink hab.2).elim
        (fun hxa ↦ by
          rw [hxa, hEq, Walk.support_append]; exact List.mem_append_left _ q.end_mem_support)
        (fun hxb ↦ by
          rw [hxb, hEq, Walk.support_append, Walk.support_cons, List.tail_cons]
          exact List.mem_append_right _ r.start_mem_support)
      rw [Finset.mem_coe, List.mem_toFinset]
      cases c with
      | nil => exact (hc.ne_nil rfl).elim
      | cons _ _ p =>
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons] at hx_supp ⊢
        exact hx_supp.elim (fun hxu ↦ hxu ▸ p.end_mem_support) id
    have htail_card : (c.support.tail.toFinset : Set α).ncard = c.length := by
      rw [ncard_coe_finset, List.toFinset_card_of_nodup hc.support_tail_nodup,
        List.length_tail, Walk.length_support]; omega
    have hV_le : (G.edgeVertexSpan C).ncard ≤ c.length :=
      htail_card ▸ ncard_le_ncard hspan_sub c.support.tail.toFinset.finite_toSet
    have hsp := hF.ncard_add_le hCF ⟨e₁, he₁⟩
    omega
  · refine ⟨hFE, (Set.toFinite E(G)).subset hFE, fun F' hF' ⟨e₀, he₀⟩ ↦ ?_⟩
    have hWfin := G.finite_edgeVertexSpan ((Set.toFinite E(G)).subset (hF'.trans hFE))
    let H : Graph α β := (G.restrict F').induce (G.edgeVertexSpan F')
    have hVHfin : Finite V(H) := hWfin.to_subtype
    have hHfor : H.IsForest := hfor.anti
      (((G.restrict F').induce_le (G.edgeVertexSpan_subset_vertexSet F')).trans
        (G.restrict_mono_right hF'))
    have hEH : E(H) = F' := by
      ext e; simp only [H, edgeSet_induce, restrict_isLink, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, ⟨heF', _⟩, _, _⟩ ↦ heF', fun heF' ↦ ?_⟩
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hFE (hF' heF'))
      exact ⟨x, y, ⟨heF', hxy⟩,
        mem_edgeVertexSpan_iff.mpr ⟨hxy.left_mem, e, heF', hxy.inc_left⟩,
        mem_edgeVertexSpan_iff.mpr ⟨hxy.right_mem, e, heF', hxy.inc_right⟩⟩
    obtain ⟨x₀, _, hx₀⟩ := G.exists_isLink_of_mem_edgeSet (hFE (hF' he₀))
    have hVH_ne : V(H) ≠ ∅ := ne_empty_iff_nonempty.mpr
      ⟨x₀, mem_edgeVertexSpan_iff.mpr ⟨hx₀.left_mem, e₀, he₀, hx₀.inc_left⟩⟩
    have hc_ne : H.componentCount ≠ 0 :=
      (@componentCount_eq_zero_iff _ _ H (by infer_instance)).not.mpr hVH_ne
    have hident := @IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount _ _ H hVHfin hHfor
    change (G.edgeVertexSpan F').ncard = E(H).ncard + H.componentCount at hident
    rw [hEH] at hident; omega

/-- **Graphic Cycle Matroid Specialization**: for every multigraph `G` with finitely many edges
(with loops and parallel edges permitted, and no finiteness assumption on `V(G)`), the `(1, 1)`
count matroid coincides with `G.cycleMatroid`. -/
theorem countMatroid_one_one_eq_cycleMatroid (G : Graph α β) [Finite E(G)] :
    G.countMatroid 1 1 le_rfl (by omega) = G.cycleMatroid := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  rw [countMatroid_ground] at hI
  rw [countMatroid_indep_iff, cycleMatroid_indep_iff, and_iff_right hI]
  exact isKLSparseSet_one_one_iff_isForest hI

/-- On a finite multigraph `G`, `(k, ℓ)`-tightness is equivalent to independence of `E(G)` in
`G.countMatroid k ℓ hk hℓ` together with `|E(G)| + ℓ = k * |V(G)|`. -/
theorem isKLTight_iff_countMatroid_indep_and_eq (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hk : 1 ≤ k) (hℓ : ℓ < 2 * k) :
    G.IsKLTight k ℓ ↔
      (G.countMatroid k ℓ hk hℓ).Indep E(G) ∧ E(G).ncard + ℓ = k * V(G).ncard := by
  rw [isKLTight_iff, isKLSparse_iff, countMatroid_indep_iff, and_iff_right (Set.toFinite V(G))]

/-- When `G` is `(k, ℓ)`-tight, its entire edge set `E(G)` is a base of `G.countMatroid k ℓ hk hℓ`.
-/
theorem IsKLTight.countMatroid_isBase_edgeSet [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k)
    (hG : G.IsKLTight k ℓ) : (G.countMatroid k ℓ hk hℓ).IsBase E(G) :=
  isBase_iff_maximal_indep.mpr
    ⟨(countMatroid_indep_iff hk hℓ).mpr hG.isKLSparse.isKLSparseSet_edgeSet,
      fun _ hJ _ ↦ ((countMatroid_indep_iff hk hℓ).mp hJ).subset_edgeSet⟩

/-- When `G` is `(k, ℓ)`-tight, `E(G)` is the unique base of `G.countMatroid k ℓ hk hℓ`. -/
theorem IsKLTight.countMatroid_isBase_iff [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k)
    (hG : G.IsKLTight k ℓ) {B : Set β} :
    (G.countMatroid k ℓ hk hℓ).IsBase B ↔ B = E(G) :=
  ⟨fun hB ↦ Subset.antisymm hB.subset_ground ((isBase_iff_maximal_indep.mp hB).2
    ((countMatroid_indep_iff hk hℓ).mpr hG.isKLSparse.isKLSparseSet_edgeSet) hB.subset_ground),
    fun hEq ↦ hEq ▸ hG.countMatroid_isBase_edgeSet hk hℓ⟩

/-- Non-truncating rank identity `(G.countMatroid k ℓ hk hℓ).rank + ℓ = k * V(G).ncard` for any
`(k, ℓ)`-tight multigraph `G`. -/
theorem IsKLTight.countMatroid_rank_add_eq [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k)
    (hG : G.IsKLTight k ℓ) : (G.countMatroid k ℓ hk hℓ).rank + ℓ = k * V(G).ncard := by
  rw [← (hG.countMatroid_isBase_edgeSet hk hℓ).ncard_eq_rank]; exact hG.ncard_edgeSet_add_eq

/-- When `G` is `(k, ℓ)`-tight, `(G.countMatroid k ℓ hk hℓ).rank = k * V(G).ncard - ℓ`. -/
theorem IsKLTight.countMatroid_rank_eq [Finite E(G)] (hk : 1 ≤ k) (hℓ : ℓ < 2 * k)
    (hG : G.IsKLTight k ℓ) : (G.countMatroid k ℓ hk hℓ).rank = k * V(G).ncard - ℓ := by
  have := hG.countMatroid_rank_add_eq hk hℓ; omega

end CountMatroid

/-! ### Non-Vacuity and Non-Tautology Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

private lemma simple_ofSimpleGraph {α : Type*} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).Simple where
  toLoopless := inferInstance
  eq_of_isLink _ _ _ _ he hf := he.1.trans hf.1.symm

private lemma simple_ncard_add_three_le_of_span_le_three {α β : Type*} {G : Graph α β}
    [G.Simple] {F' : Set β} (hF'E : F' ⊆ E(G)) (hF'fin : F'.Finite) (hF'ne : F'.Nonempty)
    (hspan3 : (G.edgeVertexSpan F').ncard ≤ 3) :
    F'.ncard + 3 ≤ 2 * (G.edgeVertexSpan F').ncard := by
  have hWfin : (G.edgeVertexSpan F').Finite := G.finite_edgeVertexSpan hF'fin
  obtain ⟨e₀, he₀⟩ := hF'ne
  have hspan2 : 2 ≤ (G.edgeVertexSpan F').ncard := by
    rw [← (G.ncard_edgeVertexSpan_singleton_eq_two_iff_nonloop (hF'E he₀)).mpr
      (fun x ↦ G.not_isLoopAt e₀ x)]
    exact ncard_le_ncard (G.edgeVertexSpan_mono (singleton_subset_iff.mpr he₀)) hWfin
  let H : Graph α β := G.induce (G.edgeVertexSpan F')
  have hHsimple : H.Simple := Simple.anti (G.induce_le (G.edgeVertexSpan_subset_vertexSet F'))
  have hHl : H.Loopless := hHsimple.toLoopless
  have hF'H : F' ⊆ E(H) := fun e he ↦ by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hF'E he)
    exact ⟨x, y, hxy, mem_edgeVertexSpan_iff.mpr ⟨hxy.left_mem, e, he, hxy.inc_left⟩,
      mem_edgeVertexSpan_iff.mpr ⟨hxy.right_mem, e, he, hxy.inc_right⟩⟩
  have hVHfin : Finite V(H) := hWfin.to_subtype
  have hEHfin : E(H).Finite := by
    choose u w huw using fun e : E(H) ↦ H.exists_isLink_of_mem_edgeSet e.property
    let g : E(H) → V(H) × V(H) := fun e ↦ (⟨u e, (huw e).left_mem⟩, ⟨w e, (huw e).right_mem⟩)
    have hg : Function.Injective g := fun e₁ e₂ h12 ↦ Subtype.ext (hHsimple.eq_of_isLink (huw e₁)
      ((congrArg (fun p ↦ p.1.val) h12 : u e₁ = u e₂) ▸
        (congrArg (fun p ↦ p.2.val) h12 : w e₁ = w e₂) ▸ huw e₂))
    exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
  have hdeg_le : ∀ v ∈ V(H), H.degree v ≤ (G.edgeVertexSpan F').ncard - 1 := fun v hv ↦ by
    rw [H.degree_eq_incidenceCount, H.incidenceCount_def]
    have hstep := ncard_sdiff_singleton_add_one hv hWfin
    change (V(H) \ {v}).ncard + 1 = (G.edgeVertexSpan F').ncard at hstep
    have hsubW : (V(H) \ {v}).ncard = (G.edgeVertexSpan F').ncard - 1 := by omega
    rw [← hsubW]
    have hinj : ∀ e : ↑(H.incidenceSet v), ∃ y ∈ V(H) \ {v}, H.IsLink e.val v y := fun e ↦
      let ⟨y, hy⟩ := e.property
      ⟨y, ⟨hy.right_mem, fun hyv ↦ hHl.not_isLoopAt e.val v (mem_singleton_iff.mp hyv ▸ hy)⟩, hy⟩
    choose f hf_mem hf_link using hinj
    have hf_inj : Function.Injective f := fun e₁ e₂ h12 ↦ Subtype.ext
      (hHsimple.eq_of_isLink (hf_link e₁) (h12 ▸ hf_link e₂))
    have himg : Set.range f ⊆ V(H) \ {v} := fun _ ⟨e, he⟩ ↦ he ▸ hf_mem e
    have hle := ncard_le_ncard himg hWfin.sdiff
    have : Finite ↑(H.incidenceSet v) :=
      (hEHfin.subset (H.incidenceSet_subset_edgeSet v)).to_subtype
    rwa [ncard_range_of_injective hf_inj, Nat.card_coe_set_eq] at hle
  have : Finite E(H) := hEHfin.to_subtype
  let VF : Finset α := (toFinite V(H)).toFinset
  have hsum_le : ∑ v ∈ VF, H.degree v ≤ ∑ _ ∈ VF, ((G.edgeVertexSpan F').ncard - 1) :=
    Finset.sum_le_sum fun v hv ↦ hdeg_le v ((toFinite V(H)).mem_toFinset.mp hv)
  rw [H.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet, Finset.sum_const, smul_eq_mul,
    ← ncard_eq_toFinset_card V(H) (toFinite V(H))] at hsum_le
  change 2 * E(H).ncard ≤
    (G.edgeVertexSpan F').ncard * ((G.edgeVertexSpan F').ncard - 1) at hsum_le
  have hF'_le : F'.ncard ≤ E(H).ncard := ncard_le_ncard hF'H hEHfin
  have hW_cases : (G.edgeVertexSpan F').ncard = 2 ∨ (G.edgeVertexSpan F').ncard = 3 := by omega
  rcases hW_cases with h2 | h3
  · rw [h2] at hsum_le ⊢; omega
  · rw [h3] at hsum_le ⊢; omega

private lemma isLamanSparse_of_simple_of_ncard_le {α β : Type*} {G : Graph α β} [G.Simple]
    (hVfin : V(G).Finite) (hEfin : E(G).Finite) (hV4 : V(G).ncard ≤ 4) (hE5 : E(G).ncard ≤ 5) :
    G.IsLamanSparse := by
  refine ⟨hVfin, Subset.rfl, hEfin, fun F' hF'E hF'ne ↦ ?_⟩
  have hspan_le_V := ncard_le_ncard (G.edgeVertexSpan_subset_vertexSet F') hVfin
  by_cases h3 : (G.edgeVertexSpan F').ncard ≤ 3
  · exact simple_ncard_add_three_le_of_span_le_three hF'E (hEfin.subset hF'E) hF'ne h3
  · have h4 : (G.edgeVertexSpan F').ncard = 4 := by omega
    have hF'5 : F'.ncard ≤ 5 := (ncard_le_ncard hF'E hEfin).trans hE5
    omega

/-- The complete multigraph `K₃` on `Fin 3` (`3` vertices, `3` edges). -/
def completeThreeGraph : Graph (Fin 3) (Sym2 (Fin 3)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))

/-- The `4`-vertex diamond multigraph `K₄ \ {s(0, 1)}` on `Fin 4` (`4` vertices, `5` edges). -/
def diamondFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).deleteEdges {s(0, 1)}

/-- The `4`-cycle multigraph `C₄ = K₄ \ {s(0, 2), s(1, 3)}` on `Fin 4` (`4` vertices, `4` edges). -/
def cycleFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).deleteEdges {s(0, 2), s(1, 3)}

/-- The complete multigraph `K₄` on `Fin 4` (`4` vertices, `6` edges). -/
def completeFourGraph : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))

private lemma ncard_edgeSet_completeThreeGraph : E(completeThreeGraph).ncard = 3 := by
  change (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3
  rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset]; decide

private lemma ncard_edgeSet_completeFourGraph : E(completeFourGraph).ncard = 6 := by
  change (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6
  rw [← SimpleGraph.coe_edgeFinset, ncard_coe_finset]; decide

/-- Positive witness on `Fin 3`: `K₃` (`Graph.completeThreeGraph`) is a Laman graph. -/
theorem isLamanGraph_completeThreeGraph : completeThreeGraph.IsLamanGraph := by
  have : completeThreeGraph.Simple := simple_ofSimpleGraph _
  have hV : V(completeThreeGraph).ncard = 3 := by change (Set.univ : Set (Fin 3)).ncard = 3; simp
  have hE := ncard_edgeSet_completeThreeGraph
  exact ⟨isLamanSparse_of_simple_of_ncard_le finite_univ (toFinite _) (by omega) (by omega),
    by omega⟩

/-- Positive witness on `Fin 4`: the diamond graph `K₄ \ {e}` (`Graph.diamondFourGraph`) is a
Laman graph. -/
theorem isLamanGraph_diamondFourGraph : diamondFourGraph.IsLamanGraph := by
  have : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Simple := simple_ofSimpleGraph _
  have : diamondFourGraph.Simple := Simple.anti deleteEdges_le
  have hV : V(diamondFourGraph).ncard = 4 := by
    change V(completeFourGraph.deleteEdges {s(0, 1)}).ncard = 4
    rw [vertexSet_deleteEdges]; change (Set.univ : Set (Fin 4)).ncard = 4; simp
  have he_mem : s((0 : Fin 4), 1) ∈ E(completeFourGraph) := by
    change (⊤ : SimpleGraph (Fin 4)).Adj 0 1; decide
  have hE : E(diamondFourGraph).ncard = 5 := by
    have hstep := ncard_sdiff_singleton_add_one he_mem (toFinite E(completeFourGraph))
    have h6 := ncard_edgeSet_completeFourGraph
    change (E(completeFourGraph) \ {s(0, 1)}).ncard = 5; omega
  exact ⟨isLamanSparse_of_simple_of_ncard_le (toFinite _) (toFinite _) (by omega) (by omega),
    by omega⟩

/-- Separation witness on `Fin 4`: `C₄` (`Graph.cycleFourGraph`) is Laman-sparse (`(2, 3)`-sparse)
but not a Laman graph (`|E(C₄)| = 4 < 5 = 2 * 4 - 3`). -/
theorem isLamanSparse_and_not_isLamanGraph_cycleFourGraph :
    cycleFourGraph.IsLamanSparse ∧ ¬ cycleFourGraph.IsLamanGraph := by
  have : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).Simple := simple_ofSimpleGraph _
  have : cycleFourGraph.Simple := Simple.anti deleteEdges_le
  have hV : V(cycleFourGraph).ncard = 4 := by
    change V(completeFourGraph.deleteEdges {s(0, 2), s(1, 3)}).ncard = 4
    rw [vertexSet_deleteEdges]; change (Set.univ : Set (Fin 4)).ncard = 4; simp
  have hsub : ({s((0 : Fin 4), 2), s(1, 3)} : Set (Sym2 (Fin 4))) ⊆ E(completeFourGraph) := by
    intro e he; rcases mem_insert_iff.mp he with rfl | he'
    · change (⊤ : SimpleGraph (Fin 4)).Adj 0 2; decide
    · rw [mem_singleton_iff] at he'; subst he'; change (⊤ : SimpleGraph (Fin 4)).Adj 1 3; decide
  have hE : E(cycleFourGraph).ncard = 4 := by
    have hstep := ncard_sdiff hsub
    rw [ncard_pair (by decide : s((0 : Fin 4), 2) ≠ s(1, 3)),
      ncard_edgeSet_completeFourGraph] at hstep
    exact hstep
  refine ⟨isLamanSparse_of_simple_of_ncard_le (toFinite _) (toFinite _) (by omega) (by omega),
    fun hL ↦ ?_⟩
  have := hL.ncard_edgeSet_add_three_eq; omega

/-- Negative witness on `Fin 4`: `K₄` (`Graph.completeFourGraph`) is not Laman-sparse because
`|E(K₄)| + 3 = 9 > 8 = 2 * |V(K₄)|`. -/
theorem not_isLamanSparse_completeFourGraph : ¬ completeFourGraph.IsLamanSparse := by
  intro hsp
  have hEne : E(completeFourGraph).Nonempty :=
    (ncard_pos (toFinite _)).mp (by rw [ncard_edgeSet_completeFourGraph]; omega)
  have hle := hsp.isKLSparse.isKLSparseSet_edgeSet.self_ncard_add_le hEne
  have hV : V(completeFourGraph).ncard = 4 := by change (Set.univ : Set (Fin 4)).ncard = 4; simp
  have hspan : (completeFourGraph.edgeVertexSpan E(completeFourGraph)).ncard ≤ 4 :=
    (ncard_le_ncard (completeFourGraph.edgeVertexSpan_subset_vertexSet _) (toFinite _)).trans_eq hV
  have h6 := ncard_edgeSet_completeFourGraph; omega

/-- Bundled `[Nontrivial]` witnesses on `Fin 3` and `Fin 4` separating `IsLamanGraph`,
`IsLamanSparse ∧ ¬ IsLamanGraph`, and `¬ IsLamanSparse`. -/
theorem exists_nontrivial_laman_witnesses :
    (∃ G : Graph (Fin 3) (Sym2 (Fin 3)), G.IsLamanGraph) ∧
      (∃ G : Graph (Fin 4) (Sym2 (Fin 4)), G.IsLamanGraph) ∧
      (∃ G : Graph (Fin 4) (Sym2 (Fin 4)), G.IsLamanSparse ∧ ¬ G.IsLamanGraph) ∧
      (∃ G : Graph (Fin 4) (Sym2 (Fin 4)), ¬ G.IsLamanSparse) :=
  ⟨⟨completeThreeGraph, isLamanGraph_completeThreeGraph⟩,
   ⟨diamondFourGraph, isLamanGraph_diamondFourGraph⟩,
   ⟨cycleFourGraph, isLamanSparse_and_not_isLamanGraph_cycleFourGraph⟩,
   ⟨completeFourGraph, not_isLamanSparse_completeFourGraph⟩⟩

end Witnesses

end Graph
