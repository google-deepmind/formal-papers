module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.TightPath

/-!
# Bounded and Tree-Like Hypergraphs

This module develops `s`-bounded hypergraphs (`Hypergraph.IsBounded`) and `s`-tree-like
hypergraphs (`Hypergraph.IsTreeLikeOrdering`, `Hypergraph.IsTreeLike`), together with single- and
multi-vertex inductive extension lemmas, canonical instances from finite trees and tight paths, and
non-vacuity and sharpness witnesses.

## Main declarations

- `Hypergraph.IsBounded`, `isBounded_def`, `isBounded_iff`, `IsBounded.finite_of_mem`,
  `IsBounded.ncard_le`, `IsBounded.mono`, `IsBounded.induce`, `IsBounded.of_isSubhypergraph`,
  `IsBounded.image`, `bot_isBounded`, `trivialOn_isBounded`, `IsUniform.isBounded`,
  `IsUniform.isBounded_of_le`: `s`-bounded hypergraphs and basic closure properties.
- `Hypergraph.IsTreeLikeOrdering`, `isTreeLikeOrdering_def`, `isTreeLikeOrdering_iff`,
  `IsTreeLikeOrdering.mono`, `Hypergraph.IsTreeLike`, `isTreeLike_def`, `isTreeLike_iff`,
  `IsTreeLike.pos`, `IsTreeLike.isBounded`, `IsTreeLike.finite_vertexSet`, `IsTreeLike.mono`,
  `isTreeLike_of_ncard_lt`, `bot_isTreeLike`, `trivialOn_isTreeLike_iff`,
  `IsTreeLike.image_of_injOn`, `IsTreeLike.image`: `s`-tree-like vertex orderings and hypergraphs.
- `Hypergraph.insertVertexEdge`, `Hypergraph.insertVertexEdges`, `IsTreeLike.insertVertexEdge`,
  `IsTreeLike.foldInsertVertexEdges`, `IsTreeLike.foldInsertVertexEdges_finset`: inductive
  vertex-edge extensions preserving `IsTreeLike`.
- `SimpleGraph.toHypergraph`, `SimpleGraph.toHypergraphMap`, `SimpleGraph.toHypergraph_isUniform`,
  `SimpleGraph.toHypergraphMap_isUniform`, `SimpleGraph.toUniformHypergraph_toHypergraph`,
  `SimpleGraph.IsTree.exists_isTreeLikeOrdering_last`, `SimpleGraph.IsTree.toHypergraph_isTreeLike`,
  `SimpleGraph.IsTree.toHypergraphMap_isTreeLike`, `SimpleGraph.pathGraph_toHypergraph_isTreeLike`,
  `Hypergraph.IsTreeLike.attachTree`, `TauCeti.UniformHypergraph.tightPath_isTreeLike`: canonical
  tree and tight-path instances.
- `Hypergraph.tightPath_three_five_isBounded_witness`,
  `TauCeti.UniformHypergraph.tightPath_three_five_isTreeLike`,
  `SimpleGraph.pathGraph_three_toHypergraph_isTreeLike`,
  `SimpleGraph.not_pathGraph_three_toHypergraph_isTreeLike_one`,
  `SimpleGraph.not_top_fin_three_toHypergraph_isTreeLike`,
  `TauCeti.UniformHypergraph.not_complete_two_fin_three_isTreeLike`: non-vacuity and sharpness
  witnesses.

## References

* Rebekah Herrman, Lorna Treffert, James Ostrowski, Phillip C. Lotshaw, Travis S. Humble, et
  al., *Globally optimizing QAOA circuit depth for constrained optimization problems*,
  arXiv:2108.03281 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### `s`-bounded hypergraphs -/

section Bounded

variable {V W : Type*}

/-- A hypergraph `H` is *`s`-bounded* (`s : ℕ`) if every hyperedge `e ∈ E(H)` is finite of
cardinality `e.ncard ≤ s`. -/
def IsBounded (H : Hypergraph V) (s : ℕ) : Prop :=
  ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ s

/-- Definitional unfolding of `Hypergraph.IsBounded`. -/
lemma isBounded_def (H : Hypergraph V) (s : ℕ) :
    H.IsBounded s ↔ ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ s := Iff.rfl

/-- Characterization of `Hypergraph.IsBounded`. -/
theorem isBounded_iff {H : Hypergraph V} {s : ℕ} :
    H.IsBounded s ↔ ∀ e ∈ E(H), e.Finite ∧ e.ncard ≤ s := Iff.rfl

/-- Every hyperedge of an `s`-bounded hypergraph is finite. -/
theorem IsBounded.finite_of_mem {H : Hypergraph V} {s : ℕ} (hb : H.IsBounded s) {e : Set V}
    (he : e ∈ E(H)) : e.Finite :=
  (hb e he).1

/-- Every hyperedge of an `s`-bounded hypergraph has natural cardinality at most `s`. -/
theorem IsBounded.ncard_le {H : Hypergraph V} {s : ℕ} (hb : H.IsBounded s) {e : Set V}
    (he : e ∈ E(H)) : e.ncard ≤ s :=
  (hb e he).2

/-- Monotonicity of `IsBounded` in the bound parameter `s`. -/
theorem IsBounded.mono {H : Hypergraph V} {s t : ℕ} (hb : H.IsBounded s) (hst : s ≤ t) :
    H.IsBounded t :=
  fun _ he ↦ ⟨hb.finite_of_mem he, (hb.ncard_le he).trans hst⟩

/-- Every vertex-induced subhypergraph of an `s`-bounded hypergraph is `s`-bounded. -/
theorem IsBounded.induce {H : Hypergraph V} {s : ℕ} (hb : H.IsBounded s) (X : Set V) :
    (H.induce X).IsBounded s :=
  fun _ he ↦ hb _ he.1

/-- Every subhypergraph of an `s`-bounded hypergraph is `s`-bounded. -/
theorem IsBounded.of_isSubhypergraph {H H' : Hypergraph V} {s : ℕ} (hb : H.IsBounded s)
    (hsub : H'.IsSubhypergraph H) : H'.IsBounded s :=
  fun _ he ↦ hb _ (hsub.2 he)

/-- Pushing forward an `s`-bounded hypergraph along any vertex map preserves `s`-boundedness. -/
theorem IsBounded.image {H : Hypergraph V} {s : ℕ} (hb : H.IsBounded s) (f : V → W) :
    (H.image f).IsBounded s := by
  rintro _ ⟨e, he, rfl⟩
  have hef := hb.finite_of_mem he
  exact ⟨hef.image f, (Set.ncard_image_le hef).trans (hb.ncard_le he)⟩

/-- The empty hypergraph `⊥` is `s`-bounded for every `s : ℕ`. -/
@[simp]
theorem bot_isBounded (s : ℕ) : (⊥ : Hypergraph V).IsBounded s := by
  simp [isBounded_def]

/-- The edgeless hypergraph `trivialOn X` is `s`-bounded for every `s : ℕ`. -/
@[simp]
theorem trivialOn_isBounded (X : Set V) (s : ℕ) : (trivialOn X).IsBounded s := by
  simp [isBounded_def]

/-- Every `r`-uniform hypergraph is `r`-bounded. -/
theorem IsUniform.isBounded {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) :
    H.IsBounded r :=
  fun _ he ↦ ⟨hu.finite_of_mem he, (hu.ncard_eq he).le⟩

/-- Every `r`-uniform hypergraph is `s`-bounded for all `s ≥ r`. -/
theorem IsUniform.isBounded_of_le {H : Hypergraph V} {r s : ℕ} (hu : H.IsUniform r)
    (hrs : r ≤ s) : H.IsBounded s :=
  hu.isBounded.mono hrs

end Bounded

/-! ### `s`-tree-like orderings and `s`-tree-like hypergraphs -/

section TreeLike

variable {V W : Type*}

/-- An enumeration `e : Fin n ≃ V(H)` is an *`s`-tree-like ordering* of `H` if `1 ≤ s`, `H` is
`s`-bounded, and for every `i : Fin n` with `i.1 + s ≤ n`, the vertex `e i` has degree `1` in the
subhypergraph of `H` induced on the suffix `{e j | i ≤ j}`. -/
def IsTreeLikeOrdering (H : Hypergraph V) (s : ℕ) {n : ℕ} (e : Fin n ≃ V(H)) : Prop :=
  1 ≤ s ∧ H.IsBounded s ∧
    ∀ i : Fin n, i.val + s ≤ n →
      (H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).degree (e i : V) = 1

/-- Definitional unfolding of `Hypergraph.IsTreeLikeOrdering`. -/
lemma isTreeLikeOrdering_def (H : Hypergraph V) (s : ℕ) {n : ℕ} (e : Fin n ≃ V(H)) :
    H.IsTreeLikeOrdering s e ↔
      1 ≤ s ∧ H.IsBounded s ∧
        ∀ i : Fin n, i.val + s ≤ n →
          (H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).degree (e i : V) = 1 :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsTreeLikeOrdering`. -/
theorem isTreeLikeOrdering_iff {H : Hypergraph V} {s n : ℕ} {e : Fin n ≃ V(H)} :
    H.IsTreeLikeOrdering s e ↔
      1 ≤ s ∧ H.IsBounded s ∧
        ∀ i : Fin n, i.val + s ≤ n →
          (H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).degree (e i : V) = 1 :=
  Iff.rfl

/-- An `s`-tree-like ordering requires `1 ≤ s`. -/
theorem IsTreeLikeOrdering.pos {H : Hypergraph V} {s n : ℕ} {e : Fin n ≃ V(H)}
    (h : H.IsTreeLikeOrdering s e) : 1 ≤ s :=
  h.1

/-- An `s`-tree-like ordering witnesses `H.IsBounded s`. -/
theorem IsTreeLikeOrdering.isBounded {H : Hypergraph V} {s n : ℕ} {e : Fin n ≃ V(H)}
    (h : H.IsTreeLikeOrdering s e) : H.IsBounded s :=
  h.2.1

/-- The suffix degree-`1` condition of an `s`-tree-like ordering. -/
theorem IsTreeLikeOrdering.degree_induce_eq_one {H : Hypergraph V} {s n : ℕ} {e : Fin n ≃ V(H)}
    (h : H.IsTreeLikeOrdering s e) {i : Fin n} (hi : i.val + s ≤ n) :
    (H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).degree (e i : V) = 1 :=
  h.2.2 i hi

/-- Monotonicity of `IsTreeLikeOrdering` in the bound parameter `s`. -/
theorem IsTreeLikeOrdering.mono {H : Hypergraph V} {s t n : ℕ} {e : Fin n ≃ V(H)}
    (h : H.IsTreeLikeOrdering s e) (hst : s ≤ t) : H.IsTreeLikeOrdering t e :=
  ⟨h.pos.trans hst, h.isBounded.mono hst, fun _ hi ↦ h.degree_induce_eq_one (by omega)⟩

/-- A hypergraph `H` is *`s`-tree-like* if `1 ≤ s`, `H` is `s`-bounded, `V(H)` is finite, and `H`
admits an `s`-tree-like vertex ordering. -/
def IsTreeLike (H : Hypergraph V) (s : ℕ) : Prop :=
  1 ≤ s ∧ H.IsBounded s ∧ V(H).Finite ∧ ∃ (n : ℕ) (e : Fin n ≃ V(H)), H.IsTreeLikeOrdering s e

/-- Definitional unfolding of `Hypergraph.IsTreeLike`. -/
lemma isTreeLike_def (H : Hypergraph V) (s : ℕ) :
    H.IsTreeLike s ↔
      1 ≤ s ∧ H.IsBounded s ∧ V(H).Finite ∧
        ∃ (n : ℕ) (e : Fin n ≃ V(H)), H.IsTreeLikeOrdering s e :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsTreeLike`. -/
theorem isTreeLike_iff {H : Hypergraph V} {s : ℕ} :
    H.IsTreeLike s ↔
      1 ≤ s ∧ H.IsBounded s ∧ V(H).Finite ∧
        ∃ (n : ℕ) (e : Fin n ≃ V(H)), H.IsTreeLikeOrdering s e :=
  Iff.rfl

/-- Every `s`-tree-like hypergraph satisfies `1 ≤ s`. -/
theorem IsTreeLike.pos {H : Hypergraph V} {s : ℕ} (h : H.IsTreeLike s) : 1 ≤ s :=
  h.1

/-- Every `s`-tree-like hypergraph is `s`-bounded. -/
theorem IsTreeLike.isBounded {H : Hypergraph V} {s : ℕ} (h : H.IsTreeLike s) : H.IsBounded s :=
  h.2.1

/-- Every `s`-tree-like hypergraph has a finite vertex set. -/
theorem IsTreeLike.finite_vertexSet {H : Hypergraph V} {s : ℕ} (h : H.IsTreeLike s) :
    V(H).Finite :=
  h.2.2.1

/-- Monotonicity of `IsTreeLike` in the bound parameter `s`. -/
theorem IsTreeLike.mono {H : Hypergraph V} {s t : ℕ} (h : H.IsTreeLike s) (hst : s ≤ t) :
    H.IsTreeLike t :=
  let ⟨n, e, he⟩ := h.2.2.2
  ⟨h.pos.trans hst, h.isBounded.mono hst, h.finite_vertexSet, n, e, he.mono hst⟩

/-- Any `s`-bounded hypergraph on a finite vertex set with fewer than `s` vertices is vacuously
`s`-tree-like. -/
theorem isTreeLike_of_ncard_lt {H : Hypergraph V} {s : ℕ} (hb : H.IsBounded s) (hV : V(H).Finite)
    (hlt : V(H).ncard < s) : H.IsTreeLike s := by
  have hs : 1 ≤ s := by omega
  have : Fintype V(H) := hV.fintype
  let e : Fin V(H).ncard ≃ V(H) :=
    (Fintype.equivFinOfCardEq (by simp [Set.ncard_def])).symm
  refine ⟨hs, hb, hV, V(H).ncard, e, hs, hb, fun i hi ↦ ?_⟩
  omega

/-- The empty hypergraph `⊥` is `s`-tree-like for every `s ≥ 1`. -/
@[simp]
theorem bot_isTreeLike {s : ℕ} (hs : 1 ≤ s) : (⊥ : Hypergraph V).IsTreeLike s :=
  isTreeLike_of_ncard_lt (bot_isBounded s) Set.finite_empty (by simp; omega)

/-- For `1 ≤ s`, the edgeless hypergraph `trivialOn X` is `s`-tree-like iff `X` is finite with
fewer than `s` vertices. -/
theorem trivialOn_isTreeLike_iff {X : Set V} {s : ℕ} (hs : 1 ≤ s) :
    (trivialOn X).IsTreeLike s ↔ X.Finite ∧ X.ncard < s := by
  refine ⟨fun h ↦ ⟨h.finite_vertexSet, ?_⟩,
    fun ⟨hX, hlt⟩ ↦ isTreeLike_of_ncard_lt (trivialOn_isBounded X s) hX hlt⟩
  rcases h with ⟨_, _, hV, n, e, _, _, hdeg⟩
  have hncard : X.ncard = n := by
    have : Fintype V(trivialOn X) := hV.fintype
    have hc : Fintype.card V(trivialOn X) = n := by simpa using Fintype.card_congr e.symm
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, trivialOn_vertexSet] at hc
    simpa [Set.ncard_def] using hc
  by_contra! hle
  have hn : 0 < n := by omega
  have h0 := hdeg ⟨0, hn⟩ (by simpa [hncard] using hle)
  have hzero : ((trivialOn X).induce
      {v : V | ∃ j : Fin n, (⟨0, hn⟩ : Fin n) ≤ j ∧ (e j : V) = v}).degree
      (e ⟨0, hn⟩ : V) = 0 := by
    simp [degree_def, incEdges_def]
  omega

/-- Pushing forward an `s`-tree-like hypergraph along a map injective on `V(H)` preserves
`s`-tree-likeness. -/
theorem IsTreeLike.image_of_injOn {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s) {f : V → W}
    (hf : Set.InjOn f V(H)) : (H.image f).IsTreeLike s := by
  rcases hH with ⟨hs, hb, hV, n, e, hord⟩
  let e' : Fin n ≃ V(H.image f) :=
    { toFun := fun j ↦ ⟨f (e j : V), Set.mem_image_of_mem f (e j).property⟩
      invFun := fun w ↦ e.symm ⟨Classical.choose w.property, (Classical.choose_spec w.property).1⟩
      left_inv := fun j ↦ by
        have hmem : Classical.choose (Set.mem_image_of_mem f (e j).property) = (e j : V) :=
          hf (Classical.choose_spec (Set.mem_image_of_mem f (e j).property)).1 (e j).property
            (Classical.choose_spec (Set.mem_image_of_mem f (e j).property)).2
        exact e.symm_apply_eq.mpr (Subtype.ext hmem)
      right_inv := fun w ↦ by
        apply Subtype.ext
        dsimp
        simp only [Equiv.apply_symm_apply]
        exact (Classical.choose_spec w.property).2 }
  refine ⟨hs, hb.image f, hV.image f, n, e', hs, hb.image f, fun i hi ↦ ?_⟩
  have hS_sub : {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v} ⊆ V(H) := by
    rintro v ⟨j, -, rfl⟩
    exact (e j).property
  have himg : {w : W | ∃ j : Fin n, i ≤ j ∧ (e' j : W) = w} =
      f '' {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v} := by
    ext w
    simp [e', eq_comm]
  have hdeg_eq :
      ((H.image f).induce {w : W | ∃ j : Fin n, i ≤ j ∧ (e' j : W) = w}).incEdges (e' i : W) =
        (Set.image f) ''
          ((H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).incEdges (e i : V)) := by
    rw [himg]
    change ((H.image f).induce (f '' {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v})).incEdges
        (f (e i : V)) = _
    ext g
    simp only [mem_incEdges_iff, mem_induce_edgeSet_iff, mem_edgeSet_image, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨a, ha, rfl⟩, haS⟩, hfa⟩
      have haV : a ⊆ V(H) := H.subset_vertexSet_of_mem_edgeSet ha
      have haS' : a ⊆ {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v} :=
        (hf.image_subset_image_iff haV hS_sub).mp haS
      have hei : (e i : V) ∈ a := (hf.mem_image_iff haV (e i).property).mp hfa
      exact ⟨a, ⟨⟨ha, haS'⟩, hei⟩, rfl⟩
    · rintro ⟨a, ⟨⟨ha, haS⟩, hei⟩, rfl⟩
      exact ⟨⟨⟨a, ha, rfl⟩, Set.image_mono haS⟩, Set.mem_image_of_mem f hei⟩
  have hinj_edges : Set.InjOn (Set.image f)
      ((H.induce {v : V | ∃ j : Fin n, i ≤ j ∧ (e j : V) = v}).incEdges (e i : V)) := by
    intro a ha b hb hab
    exact hf.image_eq_image_iff (H.subset_vertexSet_of_mem_edgeSet ha.1.1)
      (H.subset_vertexSet_of_mem_edgeSet hb.1.1) |>.mp hab
  rw [degree_def, hdeg_eq, hinj_edges.ncard_image]
  exact hord.degree_induce_eq_one hi

/-- Pushing forward an `s`-tree-like hypergraph along any injective map preserves
`s`-tree-likeness. -/
theorem IsTreeLike.image {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s) {f : V → W}
    (hf : Function.Injective f) : (H.image f).IsTreeLike s :=
  hH.image_of_injOn hf.injOn

end TreeLike

/-! ### Vertex-edge inductive extension -/

section InductiveExtension

variable {V : Type*}

/-- Insert a new vertex `y` and a single hyperedge `e ⊆ insert y V(H)` into a hypergraph `H`. -/
def insertVertexEdge (H : Hypergraph V) (y : V) (e : Set V) (heV : e ⊆ insert y V(H)) :
    Hypergraph V where
  vertexSet := insert y V(H)
  edgeSet := insert e E(H)
  subset_vertexSet_of_mem_edgeSet' _ hf := by
    rcases hf with rfl | hf
    · exact heV
    · exact (H.subset_vertexSet_of_mem_edgeSet hf).trans (Set.subset_insert y V(H))

@[simp]
theorem insertVertexEdge_vertexSet (H : Hypergraph V) (y : V) (e : Set V)
    (heV : e ⊆ insert y V(H)) :
    V(H.insertVertexEdge y e heV) = insert y V(H) := rfl

@[simp]
theorem insertVertexEdge_edgeSet (H : Hypergraph V) (y : V) (e : Set V)
    (heV : e ⊆ insert y V(H)) :
    E(H.insertVertexEdge y e heV) = insert e E(H) := rfl

/-- Adding a new vertex `y ∉ V(H)` together with one edge `e` containing `y` of size at most `s`
contained in `insert y V(H)` preserves `IsTreeLike s`. -/
theorem IsTreeLike.insertVertexEdge {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s)
    {y : V} {e : Set V} (hyV : y ∉ V(H)) (hye : y ∈ e) (heV : e ⊆ insert y V(H))
    (hef : e.Finite) (hec : e.ncard ≤ s) :
    (H.insertVertexEdge y e heV).IsTreeLike s := by
  classical
  rcases hH with ⟨hs, hb, hV, n, ord, hord⟩
  have hb' : (H.insertVertexEdge y e heV).IsBounded s := by
    rintro f (rfl | hf)
    · exact ⟨hef, hec⟩
    · exact hb f hf
  let ord' : Fin (n + 1) ≃ V(H.insertVertexEdge y e heV) :=
    { toFun := Fin.cases ⟨y, Set.mem_insert y V(H)⟩
        fun k ↦ ⟨(ord k : V), Set.mem_insert_of_mem y (ord k).property⟩
      invFun := fun v ↦
        if hv : (v : V) = y then 0
        else (ord.symm ⟨v.val, (Set.mem_insert_iff.mp v.property).resolve_left hv⟩).succ
      left_inv := fun j ↦ by
        refine Fin.cases ?_ ?_ j
        · simp
        · intro k
          have hne : (ord k : V) ≠ y := fun h ↦ hyV (h ▸ (ord k).property)
          simp [hne]
      right_inv := fun v ↦ by
        ext
        by_cases hv : (v : V) = y
        · simp [hv]
        · simp [hv] }
  refine ⟨hs, hb', hV.insert y, n + 1, ord', hs, hb', fun i hi ↦ ?_⟩
  cases i using Fin.cases with
  | zero =>
    have hS0 : {v : V | ∃ j : Fin (n + 1), (0 : Fin (n + 1)) ≤ j ∧ (ord' j : V) = v} =
        insert y V(H) := by
      ext v
      simp only [Set.mem_ofPred_eq, Fin.zero_le, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        exact (ord' j).property
      · intro hv
        exact ⟨ord'.symm ⟨v, hv⟩, congrArg Subtype.val (ord'.apply_symm_apply ⟨v, hv⟩)⟩
    have hinc :
        ((H.insertVertexEdge y e heV).induce
            {v : V | ∃ j : Fin (n + 1), (0 : Fin (n + 1)) ≤ j ∧ (ord' j : V) = v}).incEdges
          (ord' 0 : V) = {e} := by
      rw [hS0]
      ext f
      simp only [mem_incEdges_iff, mem_induce_edgeSet_iff, insertVertexEdge_edgeSet,
        Set.mem_insert_iff, Set.mem_singleton_iff, ord']
      constructor
      · rintro ⟨⟨rfl | hf, _⟩, hyf⟩
        · rfl
        · exact absurd (H.mem_vertexSet_of_mem_edgeSet hf hyf) hyV
      · rintro rfl
        exact ⟨⟨Or.inl rfl, heV⟩, hye⟩
    rw [degree_def, hinc, Set.ncard_singleton]
  | succ k =>
    have hk' : k.val + s ≤ n := by rw [Fin.val_succ] at hi; omega
    have hSk : {v : V | ∃ j : Fin (n + 1), k.succ ≤ j ∧ (ord' j : V) = v} =
        {v : V | ∃ j' : Fin n, k ≤ j' ∧ (ord j' : V) = v} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hjv⟩
        obtain ⟨j', rfl⟩ : ∃ j' : Fin n, j = j'.succ := by
          refine ⟨⟨j.val - 1, by omega⟩, Fin.ext (by
            have h0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le k.val) hj
            simp; omega)⟩
        exact ⟨j', Fin.succ_le_succ_iff.mp hj, hjv⟩
      · rintro ⟨j', hj', hjv⟩
        exact ⟨j'.succ, Fin.succ_le_succ_iff.mpr hj', hjv⟩
    have hySk : y ∉ {v : V | ∃ j' : Fin n, k ≤ j' ∧ (ord j' : V) = v} := by
      rintro ⟨j', -, hj'⟩
      exact hyV (hj' ▸ (ord j').property)
    have hinc :
        ((H.insertVertexEdge y e heV).induce
            {v : V | ∃ j : Fin (n + 1), k.succ ≤ j ∧ (ord' j : V) = v}).incEdges
          (ord' k.succ : V) =
          (H.induce {v : V | ∃ j' : Fin n, k ≤ j' ∧ (ord j' : V) = v}).incEdges (ord k : V) := by
      rw [hSk]
      ext f
      simp only [mem_incEdges_iff, mem_induce_edgeSet_iff, insertVertexEdge_edgeSet,
        Set.mem_insert_iff, ord']
      constructor
      · rintro ⟨⟨rfl | hf, hfS⟩, hmem⟩
        · exact absurd (hfS hye) hySk
        · exact ⟨⟨hf, hfS⟩, hmem⟩
      · rintro ⟨⟨hf, hfS⟩, hmem⟩
        exact ⟨⟨Or.inr hf, hfS⟩, hmem⟩
    rw [degree_def, hinc]
    exact hord.degree_induce_eq_one hk'

/-- Insert a finite set `D` of vertices and one hyperedge `e y ⊆ insert y V(H)` per vertex
`y ∈ D` into a hypergraph `H`. -/
def insertVertexEdges (H : Hypergraph V) (D : Finset V) (e : V → Set V)
    (heV : ∀ y ∈ D, e y ⊆ insert y V(H)) : Hypergraph V where
  vertexSet := V(H) ∪ (D : Set V)
  edgeSet := E(H) ∪ (e '' (D : Set V))
  subset_vertexSet_of_mem_edgeSet' _ hf := by
    rcases hf with hf | ⟨y, hyD, rfl⟩
    · exact (H.subset_vertexSet_of_mem_edgeSet hf).trans Set.subset_union_left
    · exact (heV y hyD).trans (Set.insert_subset (Or.inr hyD) Set.subset_union_left)

@[simp]
theorem insertVertexEdges_vertexSet (H : Hypergraph V) (D : Finset V) (e : V → Set V)
    (heV : ∀ y ∈ D, e y ⊆ insert y V(H)) :
    V(H.insertVertexEdges D e heV) = V(H) ∪ (D : Set V) := rfl

@[simp]
theorem insertVertexEdges_edgeSet (H : Hypergraph V) (D : Finset V) (e : V → Set V)
    (heV : ∀ y ∈ D, e y ⊆ insert y V(H)) :
    E(H.insertVertexEdges D e heV) = E(H) ∪ (e '' (D : Set V)) := rfl

/-- Adding a finite vertex set `D` disjoint from `V(H)` together with one chosen edge `e y` per
`y ∈ D` satisfying `y ∈ e y ⊆ insert y V(H)` and `(e y).ncard ≤ s` preserves `IsTreeLike s`. -/
theorem IsTreeLike.foldInsertVertexEdges {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s)
    (D : Finset V) (hdisj : ∀ y ∈ D, y ∉ V(H)) (e : V → Set V)
    (he_mem : ∀ y ∈ D, y ∈ e y) (heV : ∀ y ∈ D, e y ⊆ insert y V(H))
    (hef : ∀ y ∈ D, (e y).Finite) (hec : ∀ y ∈ D, (e y).ncard ≤ s) :
    (H.insertVertexEdges D e heV).IsTreeLike s := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    have heq : H.insertVertexEdges ∅ e heV = H := by
      ext <;> simp
    rw [heq]
    exact hH
  | @insert y D' hyD ih =>
    have hdisj' : ∀ z ∈ D', z ∉ V(H) := fun z hz ↦ hdisj z (Finset.mem_insert_of_mem hz)
    have he_mem' : ∀ z ∈ D', z ∈ e z := fun z hz ↦ he_mem z (Finset.mem_insert_of_mem hz)
    have heV' : ∀ z ∈ D', e z ⊆ insert z V(H) := fun z hz ↦ heV z (Finset.mem_insert_of_mem hz)
    have hef' : ∀ z ∈ D', (e z).Finite := fun z hz ↦ hef z (Finset.mem_insert_of_mem hz)
    have hec' : ∀ z ∈ D', (e z).ncard ≤ s := fun z hz ↦ hec z (Finset.mem_insert_of_mem hz)
    have hIH := ih hdisj' he_mem' heV' hef' hec'
    have hy_not_mem : y ∉ V(H.insertVertexEdges D' e heV') := by
      simp only [insertVertexEdges_vertexSet, Set.mem_union, Finset.mem_coe, not_or]
      exact ⟨hdisj y (Finset.mem_insert_self y D'), hyD⟩
    have hey_sub : e y ⊆ insert y V(H.insertVertexEdges D' e heV') :=
      (heV y (Finset.mem_insert_self y D')).trans
        (Set.insert_subset_insert Set.subset_union_left)
    have hstep := hIH.insertVertexEdge hy_not_mem (he_mem y (Finset.mem_insert_self y D')) hey_sub
      (hef y (Finset.mem_insert_self y D')) (hec y (Finset.mem_insert_self y D'))
    have heq : H.insertVertexEdges (insert y D') e heV =
        (H.insertVertexEdges D' e heV').insertVertexEdge y (e y) hey_sub := by
      ext x
      · simp only [insertVertexEdges_vertexSet, Finset.coe_insert, insertVertexEdge_vertexSet,
          Set.mem_union, Set.mem_insert_iff, Finset.mem_coe]
        tauto
      · simp only [insertVertexEdges_edgeSet, Finset.coe_insert, Set.image_insert_eq,
          insertVertexEdge_edgeSet, Set.mem_union, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe]
        tauto
    rw [heq]
    exact hstep

/-- `Finset`-edge specialization of `IsTreeLike.foldInsertVertexEdges`. -/
theorem IsTreeLike.foldInsertVertexEdges_finset {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s)
    (D : Finset V) (hdisj : ∀ y ∈ D, y ∉ V(H)) (e : V → Finset V)
    (he_mem : ∀ y ∈ D, y ∈ e y) (heV : ∀ y ∈ D, (e y : Set V) ⊆ insert y V(H))
    (hec : ∀ y ∈ D, #(e y) ≤ s) :
    (H.insertVertexEdges D (fun y ↦ (e y : Set V)) heV).IsTreeLike s :=
  hH.foldInsertVertexEdges D hdisj (fun y ↦ (e y : Set V))
    (fun y hy ↦ Finset.mem_coe.mpr (he_mem y hy)) heV
    (fun y _ ↦ (e y).finite_toSet) (fun y hy ↦ by simpa using hec y hy)

end InductiveExtension

end Hypergraph

/-! ### Canonical combinatorial instances: trees and tight paths -/

namespace SimpleGraph

open scoped Hypergraph

section ToHypergraph

variable {U V : Type*}

/-- View a simple graph `G : SimpleGraph U` as a `2`-uniform set-based hypergraph on `U` with
vertex set `Set.univ` and hyperedges `{{u, v} | G.Adj u v}`. -/
def toHypergraph (G : SimpleGraph U) : Hypergraph U where
  vertexSet := Set.univ
  edgeSet := {e : Set U | ∃ u v, G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp]
theorem toHypergraph_vertexSet (G : SimpleGraph U) : V(G.toHypergraph) = Set.univ := rfl

theorem toHypergraph_edgeSet (G : SimpleGraph U) :
    E(G.toHypergraph) = {e : Set U | ∃ u v, G.Adj u v ∧ e = {u, v}} := rfl

@[simp, grind =]
theorem pair_mem_toHypergraph_edgeSet_iff {G : SimpleGraph U} {u v : U} :
    ({u, v} : Set U) ∈ E(G.toHypergraph) ↔ G.Adj u v := by
  constructor
  · rintro ⟨a, b, hab, hEq⟩
    have ha : a ∈ ({u, v} : Set U) := hEq ▸ Set.mem_insert a {b}
    have hb : b ∈ ({u, v} : Set U) := hEq ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab.ne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hab.ne rfl).elim
  · intro huv
    exact ⟨u, v, huv, rfl⟩

/-- Every simple graph viewed as a `Hypergraph` is `2`-uniform. -/
theorem toHypergraph_isUniform (G : SimpleGraph U) : G.toHypergraph.IsUniform 2 := by
  rintro _ ⟨u, v, huv, rfl⟩
  exact ⟨(Set.finite_singleton v).insert u, Set.ncard_pair huv.ne⟩

/-- On a finite vertex type with decidable adjacency, `G.toUniformHypergraph.toHypergraph` agrees
with `G.toHypergraph`. -/
theorem toUniformHypergraph_toHypergraph [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    [DecidableRel G.Adj] :
    G.toUniformHypergraph.toHypergraph = G.toHypergraph := by
  ext x
  · simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet]
  · simp only [TauCeti.UniformHypergraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff, toHypergraph_edgeSet]
    constructor
    · rintro ⟨f, ⟨hfadj, hfcard⟩, rfl⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hfcard
      refine ⟨a, b, hfadj (by simp) (by simp) hab, by simp⟩
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨{u, v}, ⟨by simp [huv], Finset.card_pair huv.ne⟩, by simp⟩

/-- Embed a simple graph `G : SimpleGraph U` as a `2`-uniform hypergraph on `V` along an injection
`φ : U ↪ V`, with vertex set `Set.range φ` and hyperedges `{{φ u, φ v} | G.Adj u v}`. -/
def toHypergraphMap (G : SimpleGraph U) (φ : U ↪ V) : Hypergraph V where
  vertexSet := Set.range φ
  edgeSet := {e : Set V | ∃ u v, G.Adj u v ∧ e = {φ u, φ v}}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨u, v, -, rfl⟩ x (rfl | rfl) <;> exact Set.mem_range_self _

@[simp]
theorem toHypergraphMap_vertexSet (G : SimpleGraph U) (φ : U ↪ V) :
    V(G.toHypergraphMap φ) = Set.range φ := rfl

theorem toHypergraphMap_edgeSet (G : SimpleGraph U) (φ : U ↪ V) :
    E(G.toHypergraphMap φ) = {e : Set V | ∃ u v, G.Adj u v ∧ e = {φ u, φ v}} := rfl

/-- `G.toHypergraphMap φ` coincides with `G.toHypergraph.image φ`. -/
theorem toHypergraphMap_eq_image (G : SimpleGraph U) (φ : U ↪ V) :
    G.toHypergraphMap φ = G.toHypergraph.image φ := by
  ext x
  · simp
  · simp only [Hypergraph.mem_edgeSet_image, toHypergraphMap_edgeSet, toHypergraph_edgeSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, v, huv, rfl⟩
      exact ⟨{u, v}, ⟨u, v, huv, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨u, v, huv, by simp⟩

/-- Every `G.toHypergraphMap φ` is `2`-uniform. -/
theorem toHypergraphMap_isUniform (G : SimpleGraph U) (φ : U ↪ V) :
    (G.toHypergraphMap φ).IsUniform 2 := by
  rintro _ ⟨u, v, huv, rfl⟩
  exact ⟨(Set.finite_singleton (φ v)).insert (φ u), Set.ncard_pair (φ.injective.ne huv.ne)⟩

private lemma degree_induce_toHypergraph_eq {G : SimpleGraph U} {S : Set U}
    [Fintype ↥S] [DecidableRel (G.induce S).Adj] {x : U} (hxS : x ∈ S) :
    (G.toHypergraph.induce S).degree x = (G.induce S).degree ⟨x, hxS⟩ := by
  have hbij : (G.toHypergraph.induce S).incEdges x =
      (fun y : (G.induce S).neighborFinset ⟨x, hxS⟩ ↦ ({x, (y : U)} : Set U)) ''
        Set.univ := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, Hypergraph.mem_induce_edgeSet_iff,
      toHypergraph_edgeSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨u, v, huv, rfl⟩, huvS⟩, hxu⟩
      rcases hxu with rfl | rfl
      · have hvS : v ∈ S := huvS (Set.mem_insert_of_mem x (Set.mem_singleton v))
        exact ⟨⟨⟨v, hvS⟩, (mem_neighborFinset (G.induce S) ⟨x, hxS⟩ ⟨v, hvS⟩).mpr huv⟩, rfl⟩
      · have huS : u ∈ S := huvS (Set.mem_insert u {x})
        exact ⟨⟨⟨u, huS⟩, (mem_neighborFinset (G.induce S) ⟨x, hxS⟩ ⟨u, huS⟩).mpr huv.symm⟩,
          Set.pair_comm x u⟩
    · rintro ⟨⟨⟨y, hyS⟩, hy⟩, rfl⟩
      have hxy : G.Adj x y := (mem_neighborFinset (G.induce S) ⟨x, hxS⟩ ⟨y, hyS⟩).mp hy
      exact ⟨⟨⟨x, y, hxy, rfl⟩, Set.pair_subset hxS hyS⟩, Set.mem_insert x {y}⟩
  have hinj : Set.InjOn (fun y : (G.induce S).neighborFinset ⟨x, hxS⟩ ↦ ({x, (y : U)} : Set U))
      Set.univ := by
    rintro ⟨⟨y₁, hy₁S⟩, hy₁⟩ - ⟨⟨y₂, hy₂S⟩, hy₂⟩ - hEq
    have h1 : y₁ ≠ x := fun h ↦
      ((mem_neighborFinset (G.induce S) ⟨x, hxS⟩ ⟨y₁, hy₁S⟩).mp hy₁).ne (Subtype.ext h).symm
    have hy1mem : y₁ ∈ ({x, y₂} : Set U) :=
      (congrArg (y₁ ∈ ·) hEq).mp (Set.mem_insert_of_mem x (Set.mem_singleton y₁))
    rcases hy1mem with h1x | rfl
    · exact absurd h1x h1
    · rfl
  rw [Hypergraph.degree_def, hbij, hinj.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree]

private lemma isTree_induce_sdiff_singleton {T : SimpleGraph U} {S : Set U}
    (hTS : (T.induce S).IsTree) {x : U} (hxS : x ∈ S)
    [Fintype ↥((T.induce S).neighborSet ⟨x, hxS⟩)]
    (hxdeg : (T.induce S).degree ⟨x, hxS⟩ = 1) :
    (T.induce (S \ {x})).IsTree := by
  have hconn : ((T.induce S).induce ({(⟨x, hxS⟩ : ↥S)}ᶜ)).Connected :=
    hTS.connected.induce_compl_singleton_of_degree_eq_one hxdeg
  have hacyc : ((T.induce S).induce ({(⟨x, hxS⟩ : ↥S)}ᶜ)).IsAcyclic :=
    hTS.isAcyclic.induce _
  let iso : T.induce (S \ {x}) ≃g (T.induce S).induce ({(⟨x, hxS⟩ : ↥S)}ᶜ) :=
    { toFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun h ↦ y.property.2 (congrArg Subtype.val h)⟩
      invFun := fun z ↦ ⟨z.val.val, z.val.property, fun h ↦ z.property (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (iso.isTree_iff).mpr ⟨hconn, hacyc⟩

private lemma exists_ordering_induce_isTree_last {T : SimpleGraph U} :
    ∀ (n : ℕ) (hn : 1 ≤ n) (S : Set U), S.Finite → S.ncard = n →
      (T.induce S).IsTree → ∀ r : U, r ∈ S →
      ∃ e : Fin n ≃ S,
        (e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : U) = r ∧
        ∀ i : Fin n, i.val + 2 ≤ n →
          (T.toHypergraph.induce {v : U | ∃ j : Fin n, i ≤ j ∧ (e j : U) = v}).degree (e i : U) = 1
  | 0, hn, _, _, _, _, _, _ => by omega
  | 1, _, S, hS, hcard, _, r, hrS => by
    have hSr : S = {r} := Set.eq_singleton_iff_unique_mem.mpr ⟨hrS, fun z hz ↦ by
      by_contra hzr
      have h2 : ({r, z} : Set U).ncard ≤ S.ncard :=
        Set.ncard_le_ncard (Set.pair_subset hrS hz) hS
      rw [Set.ncard_pair (Ne.symm hzr), hcard] at h2
      omega⟩
    refine ⟨⟨fun _ ↦ ⟨r, hrS⟩, fun _ ↦ 0, fun i ↦ Fin.ext (by omega), fun x ↦ by
      ext; exact (Set.mem_singleton_iff.mp (hSr ▸ x.property)).symm⟩, rfl, fun i hi ↦ by omega⟩
  | m + 2, _, S, hS, hcard, hTS, r, hrS => by
    classical
    have : Fintype ↥S := hS.fintype
    have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by
      have hc : Fintype.card ↥S = S.ncard := by simp [Set.ncard_def]
      omega)
    obtain ⟨u, v, huv, hu, hv⟩ := hTS.exists_ne_and_degree_eq_one
    obtain ⟨⟨x, hxS⟩, hxr, hxdeg⟩ : ∃ w : ↥S, w.val ≠ r ∧ (T.induce S).degree w = 1 := by
      by_cases hur : u.val = r
      · exact ⟨v, fun hvr ↦ huv (Subtype.ext (hur.trans hvr.symm)), hv⟩
      · exact ⟨u, hur, hu⟩
    have hS' : (S \ {x}).Finite := hS.sdiff
    have hcard' : (S \ {x}).ncard = m + 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem hxS, hcard]
      omega
    have hTS' : (T.induce (S \ {x})).IsTree := isTree_induce_sdiff_singleton hTS hxS hxdeg
    have hrS' : r ∈ S \ {x} := ⟨hrS, fun h ↦ hxr (Set.mem_singleton_iff.mp h).symm⟩
    obtain ⟨e', he'r, he'deg⟩ :=
      exists_ordering_induce_isTree_last (m + 1) (by omega) (S \ {x}) hS' hcard' hTS' r hrS'
    let e : Fin (m + 2) ≃ S :=
      { toFun := Fin.cons ⟨x, hxS⟩ fun j ↦ ⟨(e' j).val, (e' j).property.1⟩
        invFun := fun w ↦
          if hw : (w : U) = x then 0
          else (e'.symm ⟨w.val, w.property, hw⟩).succ
        left_inv := fun j ↦ by
          refine Fin.cases ?_ ?_ j
          · simp
          · intro k
            have hne : (e' k : U) ≠ x := (e' k).property.2
            simp [hne]
        right_inv := fun w ↦ by
          ext
          by_cases hw : (w : U) = x
          · simp [hw]
          · simp [hw] }
    refine ⟨e, ?_, fun i hi ↦ ?_⟩
    · simpa [e, Fin.cons, show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) =
        (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).succ by ext; simp] using he'r
    · cases i using Fin.cases with
      | zero =>
        have hS0 : {v : U | ∃ j : Fin (m + 2), (0 : Fin (m + 2)) ≤ j ∧ (e j : U) = v} = S := by
          ext w
          simp only [Set.mem_ofPred_eq, Fin.zero_le, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property,
            fun hw ↦ ⟨e.symm ⟨w, hw⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩⟩
        rw [hS0]
        change (T.toHypergraph.induce S).degree x = 1
        rw [degree_induce_toHypergraph_eq hxS]
        exact hxdeg
      | succ k =>
        have hk : k.val + 2 ≤ m + 1 := by simpa using hi
        have hSk : {v : U | ∃ j : Fin (m + 2), k.succ ≤ j ∧ (e j : U) = v} =
            {v : U | ∃ j' : Fin (m + 1), k ≤ j' ∧ (e' j' : U) = v} := by
          ext w
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨j, hj, hjw⟩
            obtain ⟨j', rfl⟩ : ∃ j' : Fin (m + 1), j = j'.succ := by
              refine ⟨⟨j.val - 1, by omega⟩, Fin.ext (by
                have h0 : 0 < j.val := lt_of_le_of_lt (Nat.zero_le k.val) hj
                simp; omega)⟩
            exact ⟨j', Fin.succ_le_succ_iff.mp hj, hjw⟩
          · rintro ⟨j', hj', hjw⟩
            exact ⟨j'.succ, Fin.succ_le_succ_iff.mpr hj', hjw⟩
        rw [hSk]
        exact he'deg k hk

/-- Every finite tree `T : SimpleGraph U` admits a `2`-tree-like ordering of `T.toHypergraph`
whose last vertex is any prescribed root `r : U`. -/
theorem IsTree.exists_isTreeLikeOrdering_last [Finite U] {T : SimpleGraph U} (hT : T.IsTree)
    (r : U) :
    ∃ (n : ℕ) (hn : 1 ≤ n) (e : Fin n ≃ V(T.toHypergraph)),
      T.toHypergraph.IsTreeLikeOrdering 2 e ∧ (e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : U) = r := by
  have hUfin : (Set.univ : Set U).Finite := Set.finite_univ
  have hnpos : 1 ≤ (Set.univ : Set U).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos hUfin).mpr ⟨r, Set.mem_univ r⟩)
  let iso : T.induce (Set.univ : Set U) ≃g T :=
    { toFun := fun v ↦ v.val
      invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hTunv : (T.induce (Set.univ : Set U)).IsTree := iso.isTree_iff.mpr hT
  obtain ⟨e, her, hedeg⟩ := exists_ordering_induce_isTree_last (Set.univ : Set U).ncard hnpos
    Set.univ hUfin rfl hTunv r (Set.mem_univ r)
  let e' : Fin (Set.univ : Set U).ncard ≃ V(T.toHypergraph) :=
    { toFun := fun j ↦ ⟨(e j : U), by rw [toHypergraph_vertexSet]; exact Set.mem_univ _⟩
      invFun := fun v ↦ e.symm ⟨v.val, Set.mem_univ _⟩
      left_inv := fun j ↦ e.symm_apply_apply j
      right_inv := fun v ↦
        Subtype.ext (congrArg Subtype.val (e.apply_symm_apply ⟨v.val, Set.mem_univ _⟩)) }
  refine ⟨(Set.univ : Set U).ncard, hnpos, e',
    ⟨by decide, T.toHypergraph_isUniform.isBounded, fun i hi ↦ hedeg i hi⟩, her⟩

/-- Every finite tree viewed as a `2`-uniform hypergraph `T.toHypergraph` is `2`-tree-like. -/
theorem IsTree.toHypergraph_isTreeLike [Finite U] {T : SimpleGraph U} (hT : T.IsTree) :
    T.toHypergraph.IsTreeLike 2 := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨n, _, e, hord, _⟩ := hT.exists_isTreeLikeOrdering_last r
  exact ⟨by decide, T.toHypergraph_isUniform.isBounded, Set.finite_univ, n, e, hord⟩

/-- Every finite tree embedded into `V` along `φ : U ↪ V` via `T.toHypergraphMap φ` is
`2`-tree-like. -/
theorem IsTree.toHypergraphMap_isTreeLike [Finite U] {T : SimpleGraph U} (hT : T.IsTree)
    (φ : U ↪ V) : (T.toHypergraphMap φ).IsTreeLike 2 := by
  rw [toHypergraphMap_eq_image]
  exact hT.toHypergraph_isTreeLike.image φ.injective

/-- Every nonempty finite path graph `pathGraph n` (`n ≠ 0`) viewed as a `2`-uniform hypergraph is
`2`-tree-like. -/
theorem pathGraph_toHypergraph_isTreeLike {n : ℕ} (hn : n ≠ 0) :
    (pathGraph n).toHypergraph.IsTreeLike 2 :=
  (isTree_pathGraph.mpr hn).toHypergraph_isTreeLike

end ToHypergraph

end SimpleGraph

namespace Hypergraph

section AttachTree

variable {U V : Type*}

private lemma isTreeLike_attach_ordering {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s)
    (hs2 : 2 ≤ s) {T : SimpleGraph U} {n : ℕ} {e : Fin n ≃ V(T.toHypergraph)}
    (hord : T.toHypergraph.IsTreeLikeOrdering 2 e) {φ : U ↪ V}
    (hdisj : ∀ j : Fin n, j.val + 1 < n → φ (e j : U) ∉ V(H))
    (hlast : ∀ hn : 0 < n, φ (e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : U) ∈ V(H)) :
    ∀ k : ℕ, k ≤ n →
      ∃ Hk : Hypergraph V,
        V(Hk) = V(H) ∪ {v : V | ∃ j : Fin n, n - k ≤ j.val ∧ j.val + 1 < n ∧ φ (e j : U) = v} ∧
        E(Hk) = E(H) ∪ {f : Set V | ∃ (j : Fin n) (m : Fin n),
          n - k ≤ j.val ∧ j < m ∧ T.Adj (e j : U) (e m : U) ∧
            {φ (e j : U), φ (e m : U)} = f} ∧
        Hk.IsTreeLike s
  | 0, _ => by
    refine ⟨H, ?_, ?_, hH⟩
    · ext v
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hv ↦ Or.inl hv, fun hv ↦ hv.elim id fun ⟨j, hj1, hj2, _⟩ ↦ by omega⟩
    · ext f
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hf ↦ Or.inl hf, fun hf ↦ hf.elim id fun ⟨j, m, hj1, hjm, _, _⟩ ↦ by omega⟩
  | k + 1, hk => by
    by_cases hk0 : n - (k + 1) + 1 = n
    · obtain ⟨Hk, hVk, hEk, hTk⟩ := isTreeLike_attach_ordering hH hs2 hord hdisj hlast k (by omega)
      refine ⟨Hk, ?_, ?_, hTk⟩
      · rw [hVk]
        congr 1
        ext v
        simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨j, hj1, hj2, rfl⟩ <;> exact ⟨j, by omega, hj2, rfl⟩
      · rw [hEk]
        congr 1
        ext f
        simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨j, m, hj1, hjm, hadj, rfl⟩ <;>
          exact ⟨j, m, by omega, hjm, hadj, rfl⟩
    · obtain ⟨Hk, hVk, hEk, hTk⟩ := isTreeLike_attach_ordering hH hs2 hord hdisj hlast k (by omega)
      let i : Fin n := ⟨n - (k + 1), by omega⟩
      have hi2 : i.val + 2 ≤ n := by dsimp [i]; omega
      have hdeg1 := hord.degree_induce_eq_one hi2
      set S_i : Set U := {u : U | ∃ j : Fin n, i ≤ j ∧ (e j : U) = u}
      have hVfin : V(T.toHypergraph).Finite :=
        @Set.toFinite _ V(T.toHypergraph) ((Equiv.finite_iff e).mp inferInstance)
      have hinc_nonempty : ((T.toHypergraph.induce S_i).incEdges (e i : U)).Nonempty := by
        rw [← Set.ncard_pos ((T.toHypergraph.induce S_i).finite_incEdges
          (hVfin.inter_of_left S_i) _)]
        rw [← degree_def]
        omega
      obtain ⟨edge, hedge⟩ := hinc_nonempty
      have hinc_eq : (T.toHypergraph.induce S_i).incEdges (e i : U) = {edge} := by
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by rw [← degree_def]; exact hdeg1)
        rw [ha] at hedge ⊢
        rw [Set.mem_singleton_iff.mp hedge]
      rcases hedge with ⟨⟨⟨u, w, hadj_uw, rfl⟩, huwS⟩, hei_mem⟩
      obtain ⟨m, him, hm_eq⟩ : ∃ m : Fin n, i < m ∧ T.Adj (e i : U) (e m : U) ∧
          ({(e i : U), (e m : U)} : Set U) = {u, w} := by
        rcases hei_mem with h1 | h2
        · have hwS : w ∈ S_i := huwS (Set.mem_insert_of_mem u (Set.mem_singleton w))
          rcases hwS with ⟨m, him, hmw⟩
          have hne : i ≠ m := fun h ↦ hadj_uw.ne (by rw [← h1, ← hmw, h])
          exact ⟨m, lt_of_le_of_ne him hne, h1 ▸ hmw ▸ hadj_uw, by rw [h1, hmw]⟩
        · have huS : u ∈ S_i := huwS (Set.mem_insert u {w})
          rcases huS with ⟨m, him, hmu⟩
          have hne : i ≠ m := fun h ↦ hadj_uw.ne (by rw [← h2, ← hmu, h])
          exact ⟨m, lt_of_le_of_ne him hne, h2 ▸ hmu ▸ hadj_uw.symm, by rw [h2, hmu, Set.pair_comm]⟩
      have hy_not_mem : φ (e i : U) ∉ V(Hk) := by
        rw [hVk]
        rintro (hmem | ⟨j, hj1, hj2, hjv⟩)
        · exact hdisj i (by dsimp [i]; omega) hmem
        · have hij : i = j := e.injective (Subtype.ext (φ.injective hjv.symm))
          have : i.val = j.val := congrArg Fin.val hij
          dsimp [i] at this
          omega
      have hm_mem_Vk : φ (e m : U) ∈ V(Hk) := by
        rw [hVk]
        by_cases hmlast : m.val + 1 < n
        · right
          refine ⟨m, by have : i.val < m.val := him; dsimp [i] at this; omega, hmlast, rfl⟩
        · left
          have hm_eq_last : m = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hm_eq_last]
          exact hlast (by omega)
      have he_sub : ({φ (e i : U), φ (e m : U)} : Set V) ⊆ insert (φ (e i : U)) V(Hk) :=
        Set.pair_subset (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hm_mem_Vk)
      have he_fin : ({φ (e i : U), φ (e m : U)} : Set V).Finite :=
        (Set.finite_singleton _).insert _
      have he_card : ({φ (e i : U), φ (e m : U)} : Set V).ncard ≤ s :=
        (Set.ncard_pair (φ.injective.ne hm_eq.1.ne)).le.trans hs2
      have hstep := hTk.insertVertexEdge hy_not_mem (Set.mem_insert _ _) he_sub he_fin he_card
      refine ⟨Hk.insertVertexEdge (φ (e i : U)) {φ (e i : U), φ (e m : U)} he_sub, ?_, ?_, hstep⟩
      · rw [insertVertexEdge_vertexSet, hVk]
        ext v
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hv | ⟨j, hj1, hj2, rfl⟩)
          · exact Or.inr ⟨i, by simp [i], by dsimp [i]; omega, rfl⟩
          · exact Or.inl hv
          · exact Or.inr ⟨j, by omega, hj2, rfl⟩
        · rintro (hv | ⟨j, hj1, hj2, rfl⟩)
          · exact Or.inr (Or.inl hv)
          · by_cases hji : j = i
            · left; rw [hji]
            · have : i.val < j.val :=
                lt_of_le_of_ne (by dsimp [i]; omega) (fun h ↦ hji (Fin.ext h.symm))
              exact Or.inr (Or.inr ⟨j, by dsimp [i] at this; omega, hj2, rfl⟩)
      · rw [insertVertexEdge_edgeSet, hEk]
        ext f
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hf | ⟨j, p, hj1, hjp, hadj, rfl⟩)
          · exact Or.inr ⟨i, m, by simp [i], him, hm_eq.1, rfl⟩
          · exact Or.inl hf
          · exact Or.inr ⟨j, p, by omega, hjp, hadj, rfl⟩
        · rintro (hf | ⟨j, p, hj1, hjp, hadj, rfl⟩)
          · exact Or.inr (Or.inl hf)
          · by_cases hji : j = i
            · subst hji
              have hp_mem : ({(e i : U), (e p : U)} : Set U) ∈
                  (T.toHypergraph.induce S_i).incEdges (e i : U) := by
                refine ⟨⟨⟨(e i : U), (e p : U), hadj, rfl⟩, Set.pair_subset
                  ⟨i, le_rfl, rfl⟩ ⟨p, hjp.le, rfl⟩⟩, Set.mem_insert _ _⟩
              rw [hinc_eq, Set.mem_singleton_iff] at hp_mem
              have hpair : ({(e i : U), (e p : U)} : Set U) = {(e i : U), (e m : U)} :=
                hp_mem.trans hm_eq.2.symm
              have hp_eq : (e p : U) = (e m : U) := by
                have hmem : (e p : U) ∈ ({(e i : U), (e m : U)} : Set U) :=
                  hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
                rcases hmem with hpi | hpm
                · exact absurd hpi hadj.ne.symm
                · exact hpm
              left
              rw [hp_eq]
            · have : i.val < j.val :=
                lt_of_le_of_ne (by dsimp [i]; omega) (fun h ↦ hji (Fin.ext h.symm))
              exact Or.inr (Or.inr ⟨j, p, by dsimp [i] at this; omega, hjp, hadj, rfl⟩)

/-- Attaching a finite tree `T : SimpleGraph U` rooted at `r : U` onto an existing `s`-tree-like
hypergraph `H` (with `2 ≤ s`) along an embedding `φ : U ↪ V` sending `r` into `V(H)` and all
other vertices outside `V(H)` preserves `s`-tree-likeness. -/
theorem IsTreeLike.attachTree {H : Hypergraph V} {s : ℕ} (hH : H.IsTreeLike s) (hs2 : 2 ≤ s)
    {T : SimpleGraph U} [Finite U] (hT : T.IsTree) (r : U) (φ : U ↪ V)
    (hroot : φ r ∈ V(H)) (hdisj : ∀ u : U, u ≠ r → φ u ∉ V(H)) :
    ({ vertexSet := V(H) ∪ Set.range φ
       edgeSet := E(H) ∪ E(T.toHypergraphMap φ)
       subset_vertexSet_of_mem_edgeSet' := by
         rintro f (hf | hf)
         · exact (H.subset_vertexSet_of_mem_edgeSet hf).trans Set.subset_union_left
         · exact ((SimpleGraph.toHypergraphMap T φ).subset_vertexSet_of_mem_edgeSet hf).trans
             Set.subset_union_right } : Hypergraph V).IsTreeLike s := by
  obtain ⟨n, hn, e, hord, her⟩ := hT.exists_isTreeLikeOrdering_last r
  have hdisj' : ∀ j : Fin n, j.val + 1 < n → φ (e j : U) ∉ V(H) := by
    intro j hj
    apply hdisj (e j : U)
    intro heq
    have h1 : e j = e ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Subtype.ext (heq.trans her.symm)
    have h2 : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := e.injective h1
    have h3 : j.val = n - 1 := congrArg Fin.val h2
    omega
  have hlast' : ∀ hn0 : 0 < n, φ (e ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ : U) ∈ V(H) := by
    intro hn0
    rw [show (⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩ : Fin n) =
      ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from rfl, her]
    exact hroot
  obtain ⟨Hn, hVn, hEn, hTn⟩ := isTreeLike_attach_ordering hH hs2 hord hdisj' hlast' n le_rfl
  have he_mem : ∀ w : U, w ∈ V(T.toHypergraph) := fun w ↦ by
    rw [SimpleGraph.toHypergraph_vertexSet]; exact Set.mem_univ w
  have he_symm : ∀ w : U, (e (e.symm ⟨w, he_mem w⟩) : U) = w := fun w ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨w, he_mem w⟩)
  have heq : ({ vertexSet := V(H) ∪ Set.range φ
                edgeSet := E(H) ∪ E(T.toHypergraphMap φ)
                subset_vertexSet_of_mem_edgeSet' := by
                  rintro f (hf | hf)
                  · exact (H.subset_vertexSet_of_mem_edgeSet hf).trans Set.subset_union_left
                  · exact ((T.toHypergraphMap φ).subset_vertexSet_of_mem_edgeSet hf).trans
                      Set.subset_union_right } : Hypergraph V) = Hn := by
    ext x
    · rw [hVn]
      simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Nat.sub_self, Nat.zero_le,
        true_and]
      constructor
      · rintro (hx | ⟨u, rfl⟩)
        · exact Or.inl hx
        · let j := e.symm ⟨u, he_mem u⟩
          by_cases hj : j.val + 1 < n
          · exact Or.inr ⟨j, hj, by rw [he_symm]⟩
          · left
            have hj_eq : j = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
            have hu_eq : u = r := by
              rw [← he_symm u]
              exact congrArg (fun k ↦ (e k : U)) hj_eq |>.trans her
            rw [hu_eq]
            exact hroot
      · rintro (hx | ⟨j, -, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨(e j : U), rfl⟩
    · rw [hEn]
      simp only [Set.mem_union, SimpleGraph.toHypergraphMap_edgeSet, Set.mem_ofPred_eq,
        Nat.sub_self, Nat.zero_le, true_and]
      constructor
      · rintro (hx | ⟨u, v, hadj, rfl⟩)
        · exact Or.inl hx
        · let ju := e.symm ⟨u, he_mem u⟩
          let jv := e.symm ⟨v, he_mem v⟩
          have hne : ju ≠ jv := fun h ↦ hadj.ne (by
            have h1 := congrArg (fun k ↦ (e k : U)) h
            rwa [he_symm u, he_symm v] at h1)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨ju, jv, hlt, by rwa [he_symm u, he_symm v],
              by rw [he_symm u, he_symm v]⟩
          · exact Or.inr ⟨jv, ju, hgt, by rw [he_symm u, he_symm v]; exact hadj.symm,
              by rw [he_symm u, he_symm v, Set.pair_comm]⟩
      · rintro (hx | ⟨j, m, _, hadj, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨(e j : U), (e m : U), hadj, rfl⟩
  rw [heq]
  exact hTn

end AttachTree

end Hypergraph

namespace TauCeti.UniformHypergraph

open scoped Hypergraph

/-- Every `r`-uniform tight path `tightPath r l` with `1 ≤ r` is `r`-tree-like when viewed as a
`Hypergraph`. -/
theorem tightPath_isTreeLike {r l : ℕ} (hr : 1 ≤ r) :
    (tightPath r l).toHypergraph.IsTreeLike r := by
  by_cases hlr : l < r
  · refine Hypergraph.isTreeLike_of_ncard_lt (tightPath r l).isUniform_toHypergraph.isBounded
      (by rw [toHypergraph_vertexSet]; exact Set.finite_univ) ?_
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hlr
  · have hrl : r ≤ l := Nat.le_of_not_lt hlr
    let e : Fin l ≃ V((tightPath r l).toHypergraph) :=
      { toFun := fun j ↦ ⟨j, by rw [toHypergraph_vertexSet]; exact Set.mem_univ j⟩
        invFun := fun v ↦ v.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨hr, (tightPath r l).isUniform_toHypergraph.isBounded,
      by rw [toHypergraph_vertexSet]; exact Set.finite_univ, l, e,
      hr, (tightPath r l).isUniform_toHypergraph.isBounded, fun i hi ↦ ?_⟩
    have hinc :
        ((tightPath r l).toHypergraph.induce
            {v : Fin l | ∃ j : Fin l, i ≤ j ∧ (e j : Fin l) = v}).incEdges (e i : Fin l) =
          {(tightPathEdge r l i.val : Set (Fin l))} := by
      ext f
      simp only [Hypergraph.mem_incEdges_iff, Hypergraph.mem_induce_edgeSet_iff,
        toHypergraph_edgeSet, Set.mem_ofPred_eq, mem_tightPath_edges_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨⟨g, ⟨k, hk, rfl⟩, rfl⟩, hsub⟩, hik⟩
        have hki : k ≤ i.val := (mem_tightPathEdge_iff.mp (Finset.mem_coe.mp hik)).1
        have hk_mem : (⟨k, by omega⟩ : Fin l) ∈ tightPathEdge r l k :=
          mem_tightPathEdge_iff.mpr ⟨le_rfl, by dsimp; omega⟩
        obtain ⟨j, hij, hj_eq⟩ := hsub (Finset.mem_coe.mpr hk_mem)
        have hik_le : i.val ≤ k := by
          have : (e j : Fin l) = j := rfl
          rw [this] at hj_eq
          have hjk : j.val = k := congrArg Fin.val hj_eq
          exact hjk ▸ hij
        have hkeq : k = i.val := le_antisymm hki hik_le
        rw [hkeq]
      · rintro rfl
        refine ⟨⟨⟨tightPathEdge r l i.val, ⟨i.val, hi, rfl⟩, rfl⟩, fun v hv ↦ ?_⟩, ?_⟩
        · have hv' := mem_tightPathEdge_iff.mp (Finset.mem_coe.mp hv)
          exact ⟨v, hv'.1, rfl⟩
        · exact Finset.mem_coe.mpr (mem_tightPathEdge_iff.mpr (by
            change i.val ≤ i.val ∧ i.val < i.val + r
            omega))
    rw [Hypergraph.degree_def, hinc, Set.ncard_singleton]

end TauCeti.UniformHypergraph

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open scoped Hypergraph

/-- Positive and negative sharpness witness for `Hypergraph.IsBounded`:
`(tightPath 3 5).toHypergraph` is `3`-bounded and not `2`-bounded. -/
theorem Hypergraph.tightPath_three_five_isBounded_witness :
    (TauCeti.UniformHypergraph.tightPath 3 5).toHypergraph.IsBounded 3 ∧
      ¬ (TauCeti.UniformHypergraph.tightPath 3 5).toHypergraph.IsBounded 2 := by
  refine ⟨(TauCeti.UniformHypergraph.tightPath 3 5).isUniform_toHypergraph.isBounded, ?_⟩
  intro hb
  have he : (TauCeti.UniformHypergraph.tightPathEdge 3 5 0 : Set (Fin 5)) ∈
      E((TauCeti.UniformHypergraph.tightPath 3 5).toHypergraph) :=
    TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨0, by decide, rfl⟩)
  have hle := hb.ncard_le he
  rw [Set.ncard_coe_finset, TauCeti.UniformHypergraph.card_tightPathEdge (by decide)] at hle
  omega

/-- Positive witness: the `3`-uniform tight path `tightPath 3 5` is `3`-tree-like. -/
theorem TauCeti.UniformHypergraph.tightPath_three_five_isTreeLike :
    (tightPath 3 5).toHypergraph.IsTreeLike 3 :=
  tightPath_isTreeLike (by decide)

/-- Positive witness: the path graph `pathGraph 3` viewed as a hypergraph is `2`-tree-like. -/
theorem SimpleGraph.pathGraph_three_toHypergraph_isTreeLike :
    (pathGraph 3).toHypergraph.IsTreeLike 2 :=
  pathGraph_toHypergraph_isTreeLike (by decide)

/-- Sharpness witness: `pathGraph 3` viewed as a hypergraph is not `1`-tree-like. -/
theorem SimpleGraph.not_pathGraph_three_toHypergraph_isTreeLike_one :
    ¬ (pathGraph 3).toHypergraph.IsTreeLike 1 := by
  intro h
  have he : ({(0 : Fin 3), 1} : Set (Fin 3)) ∈ E((pathGraph 3).toHypergraph) :=
    pair_mem_toHypergraph_edgeSet_iff.mpr (by simp [pathGraph_adj])
  have hle := h.isBounded.ncard_le he
  rw [Set.ncard_pair (by decide)] at hle
  omega

/-- Negative witness: the complete graph `⊤` on `Fin 3` is not `2`-tree-like. -/
theorem SimpleGraph.not_top_fin_three_toHypergraph_isTreeLike :
    ¬ (⊤ : SimpleGraph (Fin 3)).toHypergraph.IsTreeLike 2 := by
  rintro ⟨_, _, _, n, e, hord⟩
  have hn : n = 3 := by
    have : Fintype V((⊤ : SimpleGraph (Fin 3)).toHypergraph) := Set.finite_univ.fintype
    have hc := (Fintype.card_congr e).symm
    simp only [Fintype.card_fin] at hc
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, toHypergraph_vertexSet,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
    exact hc.symm
  subst hn
  have hdeg := hord.degree_induce_eq_one (i := (0 : Fin 3)) (by decide)
  have hS0 : {v : Fin 3 | ∃ j : Fin 3, (0 : Fin 3) ≤ j ∧ (e j : Fin 3) = v} = Set.univ := by
    ext v
    simp only [Set.mem_ofPred_eq, Fin.zero_le, true_and, Set.mem_univ, iff_true]
    exact ⟨e.symm ⟨v, by simp⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨v, by simp [toHypergraph_vertexSet]⟩)⟩
  have hind : (⊤ : SimpleGraph (Fin 3)).toHypergraph.induce Set.univ =
      (⊤ : SimpleGraph (Fin 3)).toHypergraph := by
    ext <;> simp
  rw [hS0, hind] at hdeg
  have htwo : ∀ u : Fin 3, 2 ≤ (⊤ : SimpleGraph (Fin 3)).toHypergraph.degree u := by
    intro u
    have hfin := (⊤ : SimpleGraph (Fin 3)).toHypergraph.finite_incEdges Set.finite_univ u
    have hne : ({u, u + 1} : Set (Fin 3)) ≠ {u, u + 2} := by
      intro h
      have hmem : u + 1 ∈ ({u, u + 2} : Set (Fin 3)) := by
        rw [← h]
        simp
      fin_cases u <;> simp at hmem
    have h1 : ({u, u + 1} : Set (Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).toHypergraph.incEdges u := by
      refine ⟨pair_mem_toHypergraph_edgeSet_iff.mpr ?_, Set.mem_insert _ _⟩
      fin_cases u <;> decide
    have h2 : ({u, u + 2} : Set (Fin 3)) ∈ (⊤ : SimpleGraph (Fin 3)).toHypergraph.incEdges u := by
      refine ⟨pair_mem_toHypergraph_edgeSet_iff.mpr ?_, Set.mem_insert _ _⟩
      fin_cases u <;> decide
    calc 2 = ({({u, u + 1} : Set (Fin 3)), {u, u + 2}} : Set (Set (Fin 3))).ncard :=
          (Set.ncard_pair hne).symm
      _ ≤ ((⊤ : SimpleGraph (Fin 3)).toHypergraph.incEdges u).ncard :=
          Set.ncard_le_ncard (Set.pair_subset h1 h2) hfin
  have h2 := htwo (e 0 : Fin 3)
  omega

/-- Negative witness: the complete `2`-uniform hypergraph on `Fin 3` is not `2`-tree-like. -/
theorem TauCeti.UniformHypergraph.not_complete_two_fin_three_isTreeLike :
    ¬ (complete 2 (Fin 3)).toHypergraph.IsTreeLike 2 := by
  have heq : (complete 2 (Fin 3)).toHypergraph = (⊤ : SimpleGraph (Fin 3)).toHypergraph := by
    rw [← SimpleGraph.toUniformHypergraph_toHypergraph]
    congr 1
    ext f
    simp only [mem_edges_complete, SimpleGraph.mem_toUniformHypergraph_edges,
      SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, Finset.mem_coe, ne_eq,
      SimpleGraph.top_adj]
    exact ⟨fun hc ↦ ⟨fun _ _ _ _ h ↦ h, hc⟩, fun h ↦ h.2⟩
  rw [heq]
  exact SimpleGraph.not_top_fin_three_toHypergraph_isTreeLike

end Witnesses
