module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Vertex-Critical Graphs, Anti-Completeness, and Small Forbidden Induced Subgraphs

Reusable Layer-3 simple-graph infrastructure covering vertex-critical chromatic graphs,
anti-completeness between vertex subsets, bipartite triangle-freeness, vertex-transitive
induced-subgraph reductions, canonical small forbidden induced subgraphs (`K₃ + P₁`, `2K₂`,
`P₅`), and the independence-number order bound for vertex-critical graphs.

## Main declarations

- **Vertex-critical graphs**: `SimpleGraph.IsVertexCritical`, `SimpleGraph.isVertexCritical_def`,
  `SimpleGraph.isVertexCritical_iff`, `SimpleGraph.IsVertexCritical.chromaticNumber_eq`,
  `SimpleGraph.IsVertexCritical.chromaticNumber_induce_compl_singleton_lt`,
  `SimpleGraph.colorable_succ_of_colorable_induce_compl_singleton`,
  `SimpleGraph.isVertexCritical_succ_iff_colorable`, `SimpleGraph.isVertexCritical_zero_iff`,
  `SimpleGraph.isVertexCritical_one_iff`, `SimpleGraph.IsVertexCritical.of_iso`,
  `SimpleGraph.Iso.isVertexCritical_iff`,
  `SimpleGraph.isVertexCritical_succ_of_forall_exists_iso`,
  `SimpleGraph.IsVertexCritical.isInducedSubgraphFree_top_fin_of_lt_natCard`,
  `SimpleGraph.IsVertexCritical.isInducedSubgraphFree_top_fin_of_lt_card`,
  `SimpleGraph.isVertexCritical_top`, `SimpleGraph.isVertexCritical_cycleGraph_five`,
  `SimpleGraph.not_isVertexCritical_pathGraph_three`.
- **Anti-completeness and bipartite triangle-freeness**:
  `SimpleGraph.IsAntiCompleteBetween`, `SimpleGraph.isAntiCompleteBetween_def`,
  `SimpleGraph.isAntiCompleteBetween_iff`, `SimpleGraph.isAntiCompleteBetween_comm`,
  `SimpleGraph.IsAntiCompleteBetween.symm`, `SimpleGraph.isAntiCompleteBetween_self_iff`,
  `SimpleGraph.isCompleteBetween_compl_iff`, `SimpleGraph.isAntiCompleteBetween_pathGraph_three`,
  `SimpleGraph.not_isAntiCompleteBetween_pathGraph_three`,
  `SimpleGraph.IsIndepSet.isInducedSubgraphFree_top_fin_three_induce_union`.
- **Vertex-transitive embeddings and small forbidden induced subgraphs**:
  `SimpleGraph.not_isInducedSubgraphFree_iff_exists_embedding_apply_eq`,
  `SimpleGraph.k3PlusP1Graph`, `SimpleGraph.instDecidableRelK3PlusP1Graph`,
  `SimpleGraph.k3PlusP1Graph_def`, `SimpleGraph.k3PlusP1Graph_adj_inl`,
  `SimpleGraph.not_k3PlusP1Graph_adj_inr`, `SimpleGraph.not_k3PlusP1Graph_adj_inl_inr`,
  `SimpleGraph.not_k3PlusP1Graph_adj_inr_inl`, `SimpleGraph.k3PlusP1GraphEmbedding`,
  `SimpleGraph.twoK2GraphEmbedding`, `SimpleGraph.twoK2GraphIsoSumPathGraphTwo`,
  `SimpleGraph.twoK2GraphEmbeddingPathGraphFive`,
  `SimpleGraph.twoK2Graph_isIndContained_pathGraph_five`,
  `SimpleGraph.IsInducedSubgraphFree.pathGraph_five_of_twoK2Graph`.
- **Vertex-critical independence order bound**:
  `SimpleGraph.IsInducedSubgraphFree.card_le_of_isIndepSet`,
  `SimpleGraph.IsVertexCritical.natCard_le_mul_add_one_of_isInducedSubgraphFree_bot`,
  `SimpleGraph.IsVertexCritical.card_le_mul_add_one_of_isInducedSubgraphFree_bot`,
  `SimpleGraph.IsVertexCritical.card_le_mul_sub_one_add_one_of_isInducedSubgraphFree_bot`,
  `SimpleGraph.IsVertexCritical.card_le_mul_of_isInducedSubgraphFree_bot`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertex-Critical Graphs -/

section VertexCritical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **`k`-vertex-critical** if its chromatic number equals `k` and removing
any single vertex strictly lowers the chromatic number below `k`. -/
def IsVertexCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < k

/-- Definitional expansion of `SimpleGraph.IsVertexCritical`. -/
lemma isVertexCritical_def (G : SimpleGraph V) (k : ℕ) :
    G.IsVertexCritical k =
      (G.chromaticNumber = k ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < k) := rfl

-- `@[simp]` omitted on `isVertexCritical_iff` so `isVertexCritical_zero_iff`,
-- `isVertexCritical_one_iff`, and `isVertexCritical_top` remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsVertexCritical`. -/
@[grind =]
theorem isVertexCritical_iff {k : ℕ} :
    G.IsVertexCritical k ↔
      G.chromaticNumber = k ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < k :=
  Iff.rfl

/-- A `k`-vertex-critical graph has chromatic number equal to `k`. -/
theorem IsVertexCritical.chromaticNumber_eq {k : ℕ} (h : G.IsVertexCritical k) :
    G.chromaticNumber = k := h.1

/-- Removing any vertex from a `k`-vertex-critical graph yields an induced subgraph of chromatic
number strictly less than `k`. -/
theorem IsVertexCritical.chromaticNumber_induce_compl_singleton_lt {k : ℕ}
    (h : G.IsVertexCritical k) (v : V) :
    (G.induce ({v}ᶜ : Set V)).chromaticNumber < k := h.2 v

/-- If deleting a single vertex `v` leaves a `k`-colorable induced subgraph, then `G` is
`(k + 1)`-colorable (by assigning a fresh color to `v`). -/
theorem colorable_succ_of_colorable_induce_compl_singleton {v : V} {k : ℕ}
    (h : (G.induce ({v}ᶜ : Set V)).Colorable k) : G.Colorable (k + 1) := by
  classical
  obtain ⟨C⟩ := h
  refine ⟨Coloring.mk
    (fun x ↦ if hx : x = v then Fin.last k else (C ⟨x, hx⟩).castSucc) ?_⟩
  intro x y hxy
  split_ifs with hx hy hy
  · exact absurd (hx.trans hy.symm) (G.ne_of_adj hxy)
  · exact (Fin.castSucc_lt_last _).ne'
  · exact (Fin.castSucc_lt_last _).ne
  · exact Fin.castSucc_injective k |>.ne (C.valid hxy)

/-- For `k : ℕ`, a graph `G` is `(k + 1)`-vertex-critical if and only if `G` is not `k`-colorable
and every single-vertex deletion `G - v` is `k`-colorable. -/
theorem isVertexCritical_succ_iff_colorable {k : ℕ} :
    G.IsVertexCritical (k + 1) ↔
      ¬ G.Colorable k ∧ ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable k := by
  have hlt_iff : ∀ v : V,
      (G.induce ({v}ᶜ : Set V)).chromaticNumber < (k + 1 : ℕ) ↔
        (G.induce ({v}ᶜ : Set V)).Colorable k := fun v ↦ by
    rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable]
  constructor
  · intro h
    refine ⟨?_, fun v ↦ (hlt_iff v).mp (h.2 v)⟩
    have hch : G.chromaticNumber = k + 1 := by simpa using h.1
    exact (chromaticNumber_eq_iff_colorable_not_colorable.mp hch).2
  · rintro ⟨hnc, hc⟩
    have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty k)
    obtain ⟨v₀⟩ := hne
    have hc_succ : G.Colorable (k + 1) :=
      colorable_succ_of_colorable_induce_compl_singleton (hc v₀)
    refine ⟨?_, fun v ↦ (hlt_iff v).mpr (hc v)⟩
    simpa using chromaticNumber_eq_iff_colorable_not_colorable.mpr ⟨hc_succ, hnc⟩

/-- A graph is `0`-vertex-critical if and only if its vertex type is empty. -/
@[simp]
theorem isVertexCritical_zero_iff : G.IsVertexCritical 0 ↔ IsEmpty V := by
  rw [isVertexCritical_iff, Nat.cast_zero, chromaticNumber_eq_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v ↦ isEmptyElim v⟩⟩

/-- A graph is `1`-vertex-critical if and only if its vertex type has exactly one vertex
(`Nonempty V ∧ Subsingleton V`). -/
@[simp]
theorem isVertexCritical_one_iff : G.IsVertexCritical 1 ↔ Nonempty V ∧ Subsingleton V := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, isVertexCritical_succ_iff_colorable, colorable_zero_iff,
    not_isEmpty_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [colorable_zero_iff, isEmpty_subtype, Set.mem_compl_iff, Set.mem_singleton_iff, not_not]
  exact ⟨fun h ↦ ⟨fun a b ↦ h b a⟩, fun _ v w ↦ Subsingleton.elim w v⟩

private def isoInduceComplSingleton (e : G ≃g H) {v : V} {w : W} (hvw : e v = w) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({w}ᶜ : Set W) where
  toFun x := ⟨e x.val, fun h ↦ x.property (e.injective (h.trans hvw.symm))⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property <|
    (e.apply_symm_apply y.val).symm.trans ((congrArg e h).trans hvw)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff'

/-- Vertex-criticality transfers along a graph isomorphism. -/
theorem IsVertexCritical.of_iso {k : ℕ} (h : G.IsVertexCritical k) (e : G ≃g H) :
    H.IsVertexCritical k := by
  refine ⟨(chromaticNumber_congr e.symm).trans h.1, fun w ↦ ?_⟩
  rw [← chromaticNumber_congr (isoInduceComplSingleton e (e.apply_symm_apply w))]
  exact h.2 (e.symm w)

/-- Graph isomorphisms preserve `k`-vertex-criticality. -/
theorem Iso.isVertexCritical_iff {k : ℕ} (e : G ≃g H) :
    G.IsVertexCritical k ↔ H.IsVertexCritical k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Vertex-transitive criterion for `(k + 1)`-vertex-criticality: if `G` is not `k`-colorable,
some single-vertex deletion `G - v₀` is `k`-colorable, and every vertex maps to `v₀` under an
automorphism of `G`, then `G` is `(k + 1)`-vertex-critical. -/
theorem isVertexCritical_succ_of_forall_exists_iso {k : ℕ} (hnc : ¬ G.Colorable k) (v₀ : V)
    (hc : (G.induce ({v₀}ᶜ : Set V)).Colorable k)
    (htrans : ∀ v : V, ∃ φ : G ≃g G, φ v = v₀) : G.IsVertexCritical (k + 1) := by
  refine isVertexCritical_succ_iff_colorable.mpr ⟨hnc, fun v ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := htrans v
  exact (colorable_congr (isoInduceComplSingleton φ hφ)).mpr hc

/-- A `k`-vertex-critical graph with `k < Nat.card V` contains no `k`-clique
(it is induced-`K_k`-free). Note `k < Nat.card V` forces `V` to be finite (since `Nat.card V = 0`
for infinite `V`), so no explicit `[Finite V]` argument is needed. -/
theorem IsVertexCritical.isInducedSubgraphFree_top_fin_of_lt_natCard {k : ℕ}
    (hG : G.IsVertexCritical k) (hk : k < Nat.card V) :
    G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin k)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hnsurj : ¬ Function.Surjective f := fun hsurj ↦ by
    have hle : Nat.card V ≤ Nat.card (Fin k) := Nat.card_le_card_of_surjective f hsurj
    rw [Nat.card_fin] at hle
    exact hk.not_ge hle
  simp only [Function.Surjective, not_forall, not_exists] at hnsurj
  obtain ⟨v, hv⟩ := hnsurj
  let f' : (⊤ : SimpleGraph (Fin k)) ↪g G.induce ({v}ᶜ : Set V) :=
    { toFun := fun i ↦ ⟨f i, fun h ↦ hv i h⟩
      inj' := fun i j h ↦ f.injective (congrArg Subtype.val h)
      map_rel_iff' := fun {_ _} ↦ f.map_rel_iff' }
  have hle : (k : ℕ∞) ≤ (G.induce ({v}ᶜ : Set V)).chromaticNumber := by
    simpa [chromaticNumber_top] using chromaticNumber_mono_of_hom f'.toHom
  exact (hG.2 v).not_ge hle

/-- `Fintype.card` version of
`SimpleGraph.IsVertexCritical.isInducedSubgraphFree_top_fin_of_lt_natCard`: a `k`-vertex-critical
graph on a `Fintype` of cardinality strictly greater than `k` is induced-`K_k`-free. -/
theorem IsVertexCritical.isInducedSubgraphFree_top_fin_of_lt_card [Fintype V] {k : ℕ}
    (hG : G.IsVertexCritical k) (hk : k < Fintype.card V) :
    G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin k)) :=
  hG.isInducedSubgraphFree_top_fin_of_lt_natCard (Nat.card_eq_fintype_card (α := V) ▸ hk)

private lemma card_compl_singleton [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [← Set.toFinset_card, Set.toFinset_compl, Set.toFinset_singleton, Finset.card_compl,
    Finset.card_singleton]

/-- Every finite complete graph `⊤` on `V` is `Fintype.card V`-vertex-critical. -/
@[simp]
theorem isVertexCritical_top [Fintype V] :
    (⊤ : SimpleGraph V).IsVertexCritical (Fintype.card V) := by
  classical
  refine ⟨chromaticNumber_top, fun v ↦ ?_⟩
  rw [induce_top, chromaticNumber_top, card_compl_singleton, Nat.cast_lt]
  exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.zero_lt_one

/-- Nontrivial non-complete positive witness: the `5`-cycle `C₅` is `3`-vertex-critical. -/
theorem isVertexCritical_cycleGraph_five : (cycleGraph 5).IsVertexCritical 3 := by
  refine isVertexCritical_succ_of_forall_exists_iso ?_ (0 : Fin 5) ?_ ?_
  · intro hc
    have h3 : (cycleGraph 5).chromaticNumber = 3 :=
      chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
    exact absurd (h3 ▸ hc.chromaticNumber_le : (3 : ℕ∞) ≤ 2) (by decide)
  · have hcol : ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → (cycleGraph 5).Adj a b →
        a.val % 2 ≠ b.val % 2 := by decide
    refine ⟨Coloring.mk (fun x ↦ ⟨x.val.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab heq
    exact hcol a b ha hb hab (congrArg Fin.val heq)
  · intro v
    refine ⟨{ toEquiv := Equiv.subRight v, map_rel_iff' := fun {_ _} ↦ ?_ }, sub_self v⟩
    simp only [Equiv.subRight_apply, cycleGraph_adj, sub_sub_sub_cancel_right]

/-- Nontrivial negative witness on `Fin 3`: the `3`-vertex path `P₃` is not `2`-vertex-critical,
because deleting an endpoint leaves an edge of chromatic number `2`. -/
theorem not_isVertexCritical_pathGraph_three : ¬ (pathGraph 3).IsVertexCritical 2 := by
  intro h
  have hadj : ((pathGraph 3).induce ({(0 : Fin 3)}ᶜ : Set (Fin 3))).Adj
      ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    simp [pathGraph_adj]
  exact (h.2 0).not_ge (two_le_chromaticNumber_of_adj hadj)

end VertexCritical

/-! ### 2. Anti-Completeness and Bipartite Triangle-Freeness -/

section AntiComplete

variable {V : Type*} {G : SimpleGraph V}

/-- Two vertex subsets `s` and `t` are **anti-complete** in `G` if no vertex of `s` is adjacent in
`G` to any vertex of `t`. -/
def IsAntiCompleteBetween (G : SimpleGraph V) (s t : Set V) : Prop :=
  ∀ ⦃v₁⦄, v₁ ∈ s → ∀ ⦃v₂⦄, v₂ ∈ t → ¬ G.Adj v₁ v₂

/-- Definitional expansion of `SimpleGraph.IsAntiCompleteBetween`. -/
lemma isAntiCompleteBetween_def (G : SimpleGraph V) (s t : Set V) :
    G.IsAntiCompleteBetween s t =
      (∀ ⦃v₁⦄, v₁ ∈ s → ∀ ⦃v₂⦄, v₂ ∈ t → ¬ G.Adj v₁ v₂) := rfl

-- `@[simp]` omitted on `isAntiCompleteBetween_iff` so `isAntiCompleteBetween_self_iff` and the
-- empty-set simp lemmas stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsAntiCompleteBetween`. -/
@[grind =]
theorem isAntiCompleteBetween_iff {s t : Set V} :
    G.IsAntiCompleteBetween s t ↔
      ∀ ⦃v₁⦄, v₁ ∈ s → ∀ ⦃v₂⦄, v₂ ∈ t → ¬ G.Adj v₁ v₂ := Iff.rfl

/-- Anti-completeness between vertex subsets is symmetric in its two set arguments. -/
theorem isAntiCompleteBetween_comm {s t : Set V} :
    G.IsAntiCompleteBetween s t ↔ G.IsAntiCompleteBetween t s :=
  ⟨fun h _ hv₂ _ hv₁ hadj ↦ h hv₁ hv₂ hadj.symm,
    fun h _ hv₁ _ hv₂ hadj ↦ h hv₂ hv₁ hadj.symm⟩

/-- Symmetry of `SimpleGraph.IsAntiCompleteBetween`. -/
theorem IsAntiCompleteBetween.symm {s t : Set V} (h : G.IsAntiCompleteBetween s t) :
    G.IsAntiCompleteBetween t s :=
  isAntiCompleteBetween_comm.mp h

@[simp]
theorem isAntiCompleteBetween_empty_left (t : Set V) : G.IsAntiCompleteBetween ∅ t :=
  fun _ h ↦ False.elim h

@[simp]
theorem isAntiCompleteBetween_empty_right (s : Set V) : G.IsAntiCompleteBetween s ∅ :=
  fun _ _ _ h ↦ False.elim h

/-- Anti-completeness is downward monotone in both subset arguments. -/
theorem IsAntiCompleteBetween.mono {s₁ s₂ t₁ t₂ : Set V}
    (h : G.IsAntiCompleteBetween s₂ t₂) (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    G.IsAntiCompleteBetween s₁ t₁ :=
  fun _ hv₁ _ hv₂ ↦ h (hs hv₁) (ht hv₂)

/-- A subset `s` is anti-complete to itself if and only if `s` is an independent set in `G`. -/
@[simp]
theorem isAntiCompleteBetween_self_iff {s : Set V} :
    G.IsAntiCompleteBetween s s ↔ G.IsIndepSet s := by
  rw [isAntiCompleteBetween_iff, isIndepSet_iff]
  refine ⟨fun h _ hv₁ _ hv₂ _ ↦ h hv₁ hv₂,
    fun h _ hv₁ _ hv₂ hadj ↦ h hv₁ hv₂ (G.ne_of_adj hadj) hadj⟩

/-- Completeness between `s` and `t` in the complement graph `Gᶜ` holds if and only if `s` and `t`
are disjoint and anti-complete in `G`. -/
@[simp]
theorem isCompleteBetween_compl_iff {s t : Set V} :
    Gᶜ.IsCompleteBetween s t ↔ Disjoint s t ∧ G.IsAntiCompleteBetween s t := by
  constructor
  · intro h
    exact ⟨h.disjoint, fun _ hv₁ _ hv₂ ↦ (h hv₁ hv₂).2⟩
  · rintro ⟨hdisj, hanti⟩ v₁ hv₁ v₂ hv₂
    exact ⟨fun heq ↦ Set.disjoint_left.mp hdisj hv₁ (heq ▸ hv₂), hanti hv₁ hv₂⟩

/-- Positive nontrivial witness on `Fin 3`: in `pathGraph 3`, `{0}` and `{2}` are anti-complete. -/
theorem isAntiCompleteBetween_pathGraph_three :
    (pathGraph 3).IsAntiCompleteBetween {(0 : Fin 3)} {(2 : Fin 3)} := by
  intro v₁ hv₁ v₂ hv₂
  rw [Set.mem_singleton_iff] at hv₁ hv₂
  subst hv₁; subst hv₂
  decide

/-- Negative nontrivial witness on `Fin 3`: in `pathGraph 3`, `{0}` and `{1}` are not
anti-complete. -/
theorem not_isAntiCompleteBetween_pathGraph_three :
    ¬ (pathGraph 3).IsAntiCompleteBetween {(0 : Fin 3)} {(1 : Fin 3)} := by
  intro h
  exact h (Set.mem_singleton (0 : Fin 3)) (Set.mem_singleton (1 : Fin 3)) (by decide)

/-- The subgraph induced by the union of two independent sets is triangle-free
(induced-`K₃`-free). -/
theorem IsIndepSet.isInducedSubgraphFree_top_fin_three_induce_union {A B : Set V}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) :
    (G.induce (A ∪ B)).IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {i j : Fin 3}, i ≠ j → G.Adj (f i).val (f j).val := fun {i j} hij ↦
    f.map_rel_iff'.mpr hij
  have hcontra : ∀ {S : Set V}, G.IsIndepSet S → ∀ {i j : Fin 3}, i ≠ j →
      (f i).val ∈ S → (f j).val ∈ S → False := fun {_} hS {_ _} hij hi hj ↦
    hS hi hj (G.ne_of_adj (hadj hij)) (hadj hij)
  rcases (f 0).property with h0 | h0 <;> rcases (f 1).property with h1 | h1 <;> rcases
      (f 2).property with h2 | h2
  · exact hcontra hA (by decide : (0 : Fin 3) ≠ 1) h0 h1
  · exact hcontra hA (by decide : (0 : Fin 3) ≠ 1) h0 h1
  · exact hcontra hA (by decide : (0 : Fin 3) ≠ 2) h0 h2
  · exact hcontra hB (by decide : (1 : Fin 3) ≠ 2) h1 h2
  · exact hcontra hA (by decide : (1 : Fin 3) ≠ 2) h1 h2
  · exact hcontra hB (by decide : (0 : Fin 3) ≠ 2) h0 h2
  · exact hcontra hB (by decide : (0 : Fin 3) ≠ 1) h0 h1
  · exact hcontra hB (by decide : (0 : Fin 3) ≠ 1) h0 h1

end AntiComplete

/-! ### 3. Vertex-Transitive Reduction and Small Forbidden Induced Subgraphs -/

section SmallForbidden

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- In a vertex-transitive graph `G` (every vertex maps to `v₀` via an automorphism of `G`), `G`
fails to be induced-`H`-free if and only if there is an induced embedding `f : H ↪g G` sending a
chosen vertex `w₀` of `H` to `v₀`. -/
theorem not_isInducedSubgraphFree_iff_exists_embedding_apply_eq {v₀ : V}
    (htrans : ∀ v : V, ∃ φ : G ≃g G, φ v = v₀) (w₀ : W) :
    ¬ G.IsInducedSubgraphFree H ↔ ∃ f : H ↪g G, f w₀ = v₀ := by
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  constructor
  · rintro ⟨g⟩
    obtain ⟨φ, hφ⟩ := htrans (g w₀)
    exact ⟨φ.toEmbedding.comp g, hφ⟩
  · rintro ⟨f, _⟩
    exact ⟨f⟩

/-- The `4`-vertex graph `K₃ + P₁` (co-claw) consisting of a triangle disjoint from an isolated
vertex. -/
def k3PlusP1Graph : SimpleGraph (Fin 3 ⊕ Fin 1) :=
  (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))

/-- Decidable adjacency instance for `SimpleGraph.k3PlusP1Graph`. -/
instance instDecidableRelK3PlusP1Graph : DecidableRel k3PlusP1Graph.Adj
  | .inl u, .inl v => inferInstanceAs (Decidable ((⊤ : SimpleGraph (Fin 3)).Adj u v))
  | .inr _, .inr _ => isFalse (by simp [k3PlusP1Graph])
  | .inl _, .inr _ => isFalse (not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ not_adj_sum_inl_inr _ _ h.symm

/-- Definitional expansion of `SimpleGraph.k3PlusP1Graph`. -/
lemma k3PlusP1Graph_def :
    k3PlusP1Graph = ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))) := rfl

@[simp]
theorem k3PlusP1Graph_adj_inl {u v : Fin 3} :
    k3PlusP1Graph.Adj (.inl u) (.inl v) ↔ u ≠ v := by
  simp [k3PlusP1Graph_def]

@[simp]
theorem not_k3PlusP1Graph_adj_inr (u v : Fin 1) :
    ¬ k3PlusP1Graph.Adj (.inr u) (.inr v) := by
  simp [k3PlusP1Graph_def]

@[simp]
theorem not_k3PlusP1Graph_adj_inl_inr (u : Fin 3) (v : Fin 1) :
    ¬ k3PlusP1Graph.Adj (.inl u) (.inr v) :=
  not_adj_sum_inl_inr u v

@[simp]
theorem not_k3PlusP1Graph_adj_inr_inl (u : Fin 1) (v : Fin 3) :
    ¬ k3PlusP1Graph.Adj (.inr u) (.inl v) :=
  fun h ↦ not_adj_sum_inl_inr v u h.symm

/-- Construct an induced embedding `k3PlusP1Graph ↪g G` from a triangle `(v₀, v₁, v₂)` and a
vertex `v₃` non-adjacent to `v₀`, `v₁`, `v₂` (distinctness follows automatically). -/
def k3PlusP1GraphEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h12 : G.Adj v₁ v₂)
    (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) (h23 : ¬ G.Adj v₂ v₃) :
    k3PlusP1Graph ↪g G where
  toFun
    | .inl 0 => v₀
    | .inl 1 => v₁
    | .inl 2 => v₂
    | .inr 0 => v₃
  inj' := by
    have h03_ne : v₀ ≠ v₃ := fun h ↦ h13 (h ▸ h01.symm)
    have h13_ne : v₁ ≠ v₃ := fun h ↦ h03 (h ▸ h01)
    have h23_ne : v₂ ≠ v₃ := fun h ↦ h03 (h ▸ h02)
    rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;>
      first | rfl | exact absurd heq (by first
        | exact h01.ne | exact h01.ne.symm | exact h02.ne | exact h02.ne.symm
        | exact h12.ne | exact h12.ne.symm | exact h03_ne | exact h03_ne.symm
        | exact h13_ne | exact h13_ne.symm | exact h23_ne | exact h23_ne.symm)
  map_rel_iff' {x y} := by
    have h10 := h01.symm; have h20 := h02.symm; have h21 := h12.symm
    have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
    have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    have h32 : ¬ G.Adj v₃ v₂ := fun h ↦ h23 h.symm
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      simp [h01, h02, h12, h10, h20, h21, h03, h13, h23, h30, h31, h32]

section K3PlusP1Simp
variable {v₀ v₁ v₂ v₃ : V}
  (h01 : G.Adj v₀ v₁) (h02 : G.Adj v₀ v₂) (h12 : G.Adj v₁ v₂)
  (h03 : ¬ G.Adj v₀ v₃) (h13 : ¬ G.Adj v₁ v₃) (h23 : ¬ G.Adj v₂ v₃)

@[simp] theorem k3PlusP1GraphEmbedding_apply_inl_zero :
    k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23 (.inl 0) = v₀ := rfl

@[simp] theorem k3PlusP1GraphEmbedding_apply_inl_one :
    k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23 (.inl 1) = v₁ := rfl

@[simp] theorem k3PlusP1GraphEmbedding_apply_inl_two :
    k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23 (.inl 2) = v₂ := rfl

@[simp] theorem k3PlusP1GraphEmbedding_apply_inr_zero :
    k3PlusP1GraphEmbedding h01 h02 h12 h03 h13 h23 (.inr 0) = v₃ := rfl
end K3PlusP1Simp

/-- Construct an induced embedding `twoK2Graph ↪g G` from two edges `{v₀, v₁}`, `{v₂, v₃}`
with no cross-edges between them. -/
def twoK2GraphEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃)
    (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    twoK2Graph ↪g G where
  toFun
    | .inl 0 => v₀
    | .inl 1 => v₁
    | .inr 0 => v₂
    | .inr 1 => v₃
  inj' := by
    have h02_ne : v₀ ≠ v₂ := fun h ↦ h03 (h ▸ h23)
    have h03_ne : v₀ ≠ v₃ := fun h ↦ h02 (h ▸ h23.symm)
    have h12_ne : v₁ ≠ v₂ := fun h ↦ h13 (h ▸ h23)
    have h13_ne : v₁ ≠ v₃ := fun h ↦ h12 (h ▸ h23.symm)
    rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;>
      first | rfl | exact absurd heq (by first
        | exact h01.ne | exact h01.ne.symm | exact h23.ne | exact h23.ne.symm
        | exact h02_ne | exact h02_ne.symm | exact h03_ne | exact h03_ne.symm
        | exact h12_ne | exact h12_ne.symm | exact h13_ne | exact h13_ne.symm)
  map_rel_iff' {x y} := by
    have h10 := h01.symm; have h32 := h23.symm
    have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
    have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
    have h21 : ¬ G.Adj v₂ v₁ := fun h ↦ h12 h.symm
    have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      simp [h01, h23, h10, h32, h02, h03, h12, h13, h20, h30, h21, h31]

section TwoK2Simp
variable {v₀ v₁ v₂ v₃ : V} (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃)
  (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃)
  (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃)

@[simp] theorem twoK2GraphEmbedding_apply_inl_zero :
    twoK2GraphEmbedding h01 h23 h02 h03 h12 h13 (.inl 0) = v₀ := rfl

@[simp] theorem twoK2GraphEmbedding_apply_inl_one :
    twoK2GraphEmbedding h01 h23 h02 h03 h12 h13 (.inl 1) = v₁ := rfl

@[simp] theorem twoK2GraphEmbedding_apply_inr_zero :
    twoK2GraphEmbedding h01 h23 h02 h03 h12 h13 (.inr 0) = v₂ := rfl

@[simp] theorem twoK2GraphEmbedding_apply_inr_one :
    twoK2GraphEmbedding h01 h23 h02 h03 h12 h13 (.inr 1) = v₃ := rfl
end TwoK2Simp

/-- Canonical isomorphism identifying `twoK2Graph` with `pathGraph 2 ⊕g pathGraph 2`. -/
def twoK2GraphIsoSumPathGraphTwo : twoK2Graph ≃g (pathGraph 2 ⊕g pathGraph 2) where
  toEquiv := Equiv.refl (Fin 2 ⊕ Fin 2)
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;>
      simp [pathGraph_adj]

@[simp] theorem twoK2GraphIsoSumPathGraphTwo_apply (x : Fin 2 ⊕ Fin 2) :
    twoK2GraphIsoSumPathGraphTwo x = x := rfl

@[simp] theorem twoK2GraphIsoSumPathGraphTwo_symm_apply (x : Fin 2 ⊕ Fin 2) :
    twoK2GraphIsoSumPathGraphTwo.symm x = x := rfl

/-- Canonical induced embedding `twoK2Graph ↪g pathGraph 5` sending
`.inl 0 ↦ 0`, `.inl 1 ↦ 1`, `.inr 0 ↦ 3`, and `.inr 1 ↦ 4`. -/
def twoK2GraphEmbeddingPathGraphFive : twoK2Graph ↪g pathGraph 5 :=
  twoK2GraphEmbedding (G := pathGraph 5) (v₀ := 0) (v₁ := 1) (v₂ := 3) (v₃ := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem twoK2GraphEmbeddingPathGraphFive_apply_inl_zero :
    twoK2GraphEmbeddingPathGraphFive (.inl 0) = 0 := rfl

@[simp] theorem twoK2GraphEmbeddingPathGraphFive_apply_inl_one :
    twoK2GraphEmbeddingPathGraphFive (.inl 1) = 1 := rfl

@[simp] theorem twoK2GraphEmbeddingPathGraphFive_apply_inr_zero :
    twoK2GraphEmbeddingPathGraphFive (.inr 0) = 3 := rfl

@[simp] theorem twoK2GraphEmbeddingPathGraphFive_apply_inr_one :
    twoK2GraphEmbeddingPathGraphFive (.inr 1) = 4 := rfl

/-- `2K₂` is an induced subgraph of the `5`-vertex path `P₅`. -/
theorem twoK2Graph_isIndContained_pathGraph_five : twoK2Graph ⊴ pathGraph 5 :=
  ⟨twoK2GraphEmbeddingPathGraphFive⟩

/-- Every `2K₂`-free graph is also `P₅`-free. -/
theorem IsInducedSubgraphFree.pathGraph_five_of_twoK2Graph
    (h : G.IsInducedSubgraphFree twoK2Graph) : G.IsInducedSubgraphFree (pathGraph 5) :=
  h.mono_right twoK2Graph_isIndContained_pathGraph_five

end SmallForbidden

/-! ### 4. Vertex-Critical Independence Order Bound -/

section IndepOrderBound

variable {V : Type*} {G : SimpleGraph V}

/-- If `G` contains no independent set of size `s + 1` (i.e. is induced-`⊥_{Fin (s + 1)}`-free),
then every finite independent set `I` of `G` has cardinality at most `s`. -/
theorem IsInducedSubgraphFree.card_le_of_isIndepSet {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1)))) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) : I.card ≤ s := by
  by_contra hlt
  have hle : Fintype.card (Fin (s + 1)) ≤ Fintype.card I := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let f : (⊥ : SimpleGraph (Fin (s + 1))) ↪g G :=
    { toFun := fun i ↦ (e i).val
      inj' := Subtype.val_injective.comp e.injective
      map_rel_iff' := fun {i j} ↦ by
        simp only [bot_adj, iff_false]
        intro hadj
        exact hI (e i).property (e j).property (G.ne_of_adj hadj) hadj }
  exact (isInducedSubgraphFree_iff G _).mp hfree |>.false f

/-- Order bound for `(k + 1)`-vertex-critical graphs with bounded independence number: if `V` is
finite, `G` is `(k + 1)`-vertex-critical, and `G` is induced-`⊥_{Fin (s + 1)}`-free, then
`Nat.card V ≤ s * k + 1`. -/
theorem IsVertexCritical.natCard_le_mul_add_one_of_isInducedSubgraphFree_bot [Finite V] {k s : ℕ}
    (hG : G.IsVertexCritical (k + 1))
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1)))) :
    Nat.card V ≤ s * k + 1 := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hG
  have hne : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty k)
  obtain ⟨v₀⟩ := hne
  obtain ⟨C⟩ := hc v₀
  have hfree' :
      (G.induce ({v₀}ᶜ : Set V)).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1))) :=
    hfree.induce ({v₀}ᶜ : Set V)
  have hpart : Fintype.card ({v₀}ᶜ : Set V) =
      ∑ c : Fin k, (Finset.univ.filter fun u : ({v₀}ᶜ : Set V) ↦ C u = c).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hclass : ∀ c : Fin k,
      (Finset.univ.filter fun u : ({v₀}ᶜ : Set V) ↦ C u = c).card ≤ s := by
    intro c
    refine hfree'.card_le_of_isIndepSet ?_
    intro u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact C.valid hadj (hu.trans hv.symm)
  have hcompl_le : Fintype.card ({v₀}ᶜ : Set V) ≤ s * k := by
    calc Fintype.card ({v₀}ᶜ : Set V)
        = ∑ c : Fin k, (Finset.univ.filter fun u : ({v₀}ᶜ : Set V) ↦ C u = c).card := hpart
      _ ≤ ∑ _c : Fin k, s := Finset.sum_le_sum fun c _ ↦ hclass c
      _ = s * k := by simp [Nat.mul_comm]
  have hcard : Fintype.card ({v₀}ᶜ : Set V) = Fintype.card V - 1 := card_compl_singleton v₀
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

/-- `Fintype.card` version of
`SimpleGraph.IsVertexCritical.natCard_le_mul_add_one_of_isInducedSubgraphFree_bot`: if `G` is
`(k + 1)`-vertex-critical and induced-`⊥_{Fin (s + 1)}`-free on a `Fintype` `V`, then
`Fintype.card V ≤ s * k + 1`. -/
theorem IsVertexCritical.card_le_mul_add_one_of_isInducedSubgraphFree_bot [Fintype V] {k s : ℕ}
    (hG : G.IsVertexCritical (k + 1))
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1)))) :
    Fintype.card V ≤ s * k + 1 := by
  simpa [Nat.card_eq_fintype_card] using
    hG.natCard_le_mul_add_one_of_isInducedSubgraphFree_bot hfree

/-- For any `k ≥ 1`, a `k`-vertex-critical induced-`⊥_{Fin (s + 1)}`-free graph on a `Fintype`
`V` satisfies `Fintype.card V ≤ s * (k - 1) + 1`. -/
theorem IsVertexCritical.card_le_mul_sub_one_add_one_of_isInducedSubgraphFree_bot [Fintype V]
    {k s : ℕ} (hG : G.IsVertexCritical k) (hk : 1 ≤ k)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1)))) :
    Fintype.card V ≤ s * (k - 1) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using hG.card_le_mul_add_one_of_isInducedSubgraphFree_bot hfree

/-- Unconditional order bound for all `k, s : ℕ`: a `k`-vertex-critical
induced-`⊥_{Fin (s + 1)}`-free graph on a `Fintype` `V` satisfies `Fintype.card V ≤ s * k`. -/
theorem IsVertexCritical.card_le_mul_of_isInducedSubgraphFree_bot [Fintype V] {k s : ℕ}
    (hG : G.IsVertexCritical k)
    (hfree : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin (s + 1)))) :
    Fintype.card V ≤ s * k := by
  cases k with
  | zero =>
    have : IsEmpty V := isVertexCritical_zero_iff.mp hG
    simp
  | succ m =>
    cases s with
    | zero =>
      obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hG
      obtain ⟨v₀⟩ : Nonempty V := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty m)
      have hcard : ({v₀} : Finset V).card ≤ 0 :=
        hfree.card_le_of_isIndepSet (by simp [isIndepSet_iff])
      simp at hcard
    | succ t =>
      have h := hG.card_le_mul_add_one_of_isInducedSubgraphFree_bot hfree
      have : (t + 1) * m + 1 ≤ (t + 1) * (m + 1) := by
        rw [Nat.mul_add_one]
        omega
      omega

end IndepOrderBound

end SimpleGraph
