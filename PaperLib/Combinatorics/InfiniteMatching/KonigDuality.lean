module

public import PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath
public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Combinatorics.InfiniteMatroid.CountableIntersection

/-!
# König's Min-Max Duality for Finite and Infinite Bipartite Graphs

This module develops König's matching–vertex-cover duality on undirected simple graphs
`SimpleGraph V` under standard Lean axioms, connecting orthogonal König pairs `(M, C)` to
infinite matroid intersection between left and right vertex-star partition matroids on `Sym2 V`:

1. **Weak matching–cover duality and orthogonal König pairs**: for any matching `M : G.Subgraph`
   and vertex cover `C : Set V` of an arbitrary simple graph `G`, `#M.edgeSet ≤ #C`,
   `M.edgeSet.encard ≤ C.encard`, and `M.edgeSet.encard ≤ G.vertexCoverNum`. Whenever `C ⊆ M.verts`
   selects precisely one endpoint of every edge of `M` (`∀ ⦃u v⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)`),
   incident-edge assignment yields an equivalence `↥C ≃ ↥M.edgeSet` and certifies
   `G.vertexCoverNum = M.edgeSet.encard`.
2. **Vertex-star partition matroids**: given a proper `Bool`-coloring `c : G.Coloring Bool` and a
   color `b : Bool`, `SimpleGraph.Coloring.vertexStarMatroid c b` is the finitary partition matroid
   on `G.edgeSet` in which a set of edges is independent iff at most one edge is incident to each
   `b`-colored vertex. When every `b`-colored vertex has finite neighborhood in `G`, every cocircuit
   equals a finite incident edge star, making `c.vertexStarMatroid b` cofinitary; moreover,
   `Matroid.HasIntersectionProperty` for `(c.vertexStarMatroid false, c.vertexStarMatroid true)`
   produces an orthogonal König pair `(M, C)`.
3. **Countable, finite, and one-sided locally finite bipartite König theorems**: combining
   vertex-star partition matroids with Joó's countable finitary matroid intersection theorem yields
   the Podewski–Steffens countable bipartite König theorem (`G.edgeSet.Countable` or
   `[Countable V]`) and König's 1931 finite bipartite min–max theorem (`[Finite V]`), while mixed
   finitary–cofinitary matroid intersection yields infinite bipartite König duality on arbitrary
   vertex sets whenever one color class is locally finite.
4. **Non-bipartite sharpness counterexamples**: neither the finite triangle
   `⊤ : SimpleGraph (Fin 3)` (where every matching has size `≤ 1 < 2 = vertexCoverNum`) nor the
   countably infinite complete graph `⊤ : SimpleGraph ℕ` (which admits a perfect matching of size
   `ℵ₀` attaining `vertexCoverNum = ⊤`) admits an orthogonal König pair `(M, C)`.

## Main declarations

- `SimpleGraph.Subgraph.IsMatching.card_edgeSet_le_of_isVertexCover`,
  `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_of_isVertexCover`,
  `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_vertexCoverNum`,
  `SimpleGraph.Subgraph.IsMatching.nonempty_equiv_of_subset_verts_of_xor`,
  `SimpleGraph.Subgraph.IsMatching.card_eq_of_subset_verts_of_xor`,
  `SimpleGraph.Subgraph.IsMatching.encard_eq_of_subset_verts_of_xor`,
  `SimpleGraph.Subgraph.IsMatching.vertexCoverNum_eq_of_isVertexCover`: weak matching–cover duality
  and optimality of orthogonal König pairs.
- `SimpleGraph.Coloring.vertexStarMatroid`, `SimpleGraph.Coloring.instFinitaryVertexStarMatroid`,
  `SimpleGraph.Coloring.cofinitary_vertexStarMatroid_of_locallyFinite`,
  `SimpleGraph.Coloring.exists_isMatching_isVertexCover_of_hasIntersectionProperty`: vertex-star
  partition matroids and reduction of orthogonal König pairs to matroid intersection.
- `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_of_countable_edgeSet`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_of_countable`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_of_finite`,
  `SimpleGraph.IsBipartite.exists_maximum_isMatching_vertexCoverNum`,
  `SimpleGraph.Coloring.exists_isMatching_isVertexCover_of_locallyFinite_right`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_of_locallyFinite`: bipartite König
  duality in the countable, finite, and one-sided / two-sided locally finite regimes.
- `SimpleGraph.not_exists_konig_pair_top_fin_three`,
  `SimpleGraph.encard_edgeSet_le_one_of_isMatching_top_fin_three`,
  `SimpleGraph.vertexCoverNum_top_fin_three`,
  `SimpleGraph.not_exists_konig_pair_top_nat`,
  `SimpleGraph.exists_isPerfectMatching_top_nat`: non-bipartite sharpness witnesses on `K₃` and
  `K_ω`.

## References

* Marc Kaufmann, Dominic van der Zypen, *Heritability of K\H{o}nig's Property from finite edge
  sets*, arXiv:2406.12540 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Function Set

namespace SimpleGraph

universe u

/-! ### 1. Weak Matching–Cover Duality and Orthogonal König Pairs -/

section WeakDuality

private noncomputable def coverEndpointEmbedding {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hC : G.IsVertexCover C) :
    ↥M.edgeSet ↪ ↥C := by
  have hex : ∀ e : ↥M.edgeSet, ∃ x : ↥C, (x : V) ∈ (e : Sym2 V) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet] at he
      rcases hC (M.adj_sub he) with hu | hv
      · exact ⟨⟨u, hu⟩, Sym2.mem_mk_left u v⟩
      · exact ⟨⟨v, hv⟩, Sym2.mem_mk_right u v⟩
  let φ : ↥M.edgeSet → ↥C := fun e ↦ (hex e).choose
  refine ⟨φ, fun e₁ e₂ (h : φ e₁ = φ e₂) ↦ ?_⟩
  have hx₁ : (φ e₁ : V) ∈ (e₁ : Sym2 V) := (hex e₁).choose_spec
  have hx₂ : (φ e₁ : V) ∈ (e₂ : Sym2 V) := by
    rw [h]
    exact (hex e₂).choose_spec
  obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp hx₁
  obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp hx₂
  have hadj₁ : M.Adj (φ e₁ : V) y₁ := Subgraph.mem_edgeSet.mp (hy₁ ▸ e₁.property)
  have hadj₂ : M.Adj (φ e₁ : V) y₂ := Subgraph.mem_edgeSet.mp (hy₂ ▸ e₂.property)
  have hy : y₁ = y₂ := hM.eq_of_adj_left hadj₁ hadj₂
  exact Subtype.ext (by rw [hy₁, hy₂, hy])

/-- Weak matching–cover duality in cardinalities: in any simple graph `G`, the edge cardinality of
every matching `M` is at most the cardinality of every vertex cover `C` of `G`. -/
theorem Subgraph.IsMatching.card_edgeSet_le_of_isVertexCover {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hC : G.IsVertexCover C) :
    #M.edgeSet ≤ #C :=
  Cardinal.mk_le_of_injective (coverEndpointEmbedding hM hC).injective

/-- Weak matching–cover duality in `ℕ∞`-cardinalities: in any simple graph `G`, every matching `M`
and vertex cover `C` satisfy `M.edgeSet.encard ≤ C.encard`. -/
theorem Subgraph.IsMatching.encard_edgeSet_le_of_isVertexCover {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hC : G.IsVertexCover C) :
    M.edgeSet.encard ≤ C.encard :=
  (coverEndpointEmbedding hM hC).encard_le

/-- Weak matching–cover min–max bound: the extended cardinality of any matching `M` in `G` is at
most the vertex cover number `G.vertexCoverNum`. -/
theorem Subgraph.IsMatching.encard_edgeSet_le_vertexCoverNum {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.vertexCoverNum := by
  obtain ⟨C, hC_eq, hC⟩ := G.vertexCoverNum_exists
  rw [← hC_eq]
  exact hM.encard_edgeSet_le_of_isVertexCover hC

/-- If `M` is a matching in `G` and `C ⊆ M.verts` contains precisely one endpoint of every edge of
`M`, then `↥C` is in bijection with `↥M.edgeSet` via incident-edge assignment. -/
theorem Subgraph.IsMatching.nonempty_equiv_of_subset_verts_of_xor {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hCM : C ⊆ M.verts)
    (hxor : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    Nonempty (↥C ≃ ↥M.edgeSet) := by
  let f : ↥C → ↥M.edgeSet := fun x ↦ hM.toEdge ⟨x.val, hCM x.property⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x₁ x₂ (h : f x₁ = f x₂)
    obtain ⟨w₁, hw₁, -⟩ := hM (hCM x₁.property)
    have he₁ : f x₁ = ⟨s(x₁.val, w₁), hw₁⟩ := hM.toEdge_eq_of_adj hw₁
    have hmem₂ : x₂.val ∈ (f x₂ : Sym2 V) := hM.mem_coe_toEdge (hCM x₂.property)
    rw [← h, he₁] at hmem₂
    rcases Sym2.mem_iff.mp hmem₂ with hEq | hEq
    · exact Subtype.ext hEq.symm
    · exact False.elim (((hxor hw₁).mp x₁.property) (hEq ▸ x₂.property))
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Subgraph.mem_edgeSet] at he
      by_cases hu : u ∈ C
      · exact ⟨⟨u, hu⟩, hM.toEdge_eq_of_adj he⟩
      · have hv : v ∈ C := (hxor he.symm).mpr hu
        refine ⟨⟨v, hv⟩, ?_⟩
        change hM.toEdge ⟨v, hCM hv⟩ = ⟨s(u, v), _⟩
        rw [hM.toEdge_eq_of_adj he.symm]
        exact Subtype.ext Sym2.eq_swap

/-- Under the orthogonal selection condition `C ⊆ M.verts` and
`∀ ⦃u v⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)`, the cardinalities `#C` and `#M.edgeSet` coincide. -/
theorem Subgraph.IsMatching.card_eq_of_subset_verts_of_xor {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hCM : C ⊆ M.verts)
    (hxor : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    #C = #M.edgeSet := by
  obtain ⟨e⟩ := hM.nonempty_equiv_of_subset_verts_of_xor hCM hxor
  exact Cardinal.mk_congr e

/-- Under the orthogonal selection condition `C ⊆ M.verts` and
`∀ ⦃u v⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)`, `C.encard = M.edgeSet.encard`. -/
theorem Subgraph.IsMatching.encard_eq_of_subset_verts_of_xor {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hCM : C ⊆ M.verts)
    (hxor : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    C.encard = M.edgeSet.encard := by
  obtain ⟨e⟩ := hM.nonempty_equiv_of_subset_verts_of_xor hCM hxor
  exact Set.encard_congr e

/-- Complementary-slackness optimality: if `M` is a matching, `C` is a vertex cover of `G`,
`C ⊆ M.verts`, and every edge of `M` contains exactly one vertex of `C`, then
`G.vertexCoverNum = M.edgeSet.encard`. -/
theorem Subgraph.IsMatching.vertexCoverNum_eq_of_isVertexCover {V : Type u} {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) {C : Set V} (hC : G.IsVertexCover C)
    (hCM : C ⊆ M.verts) (hxor : ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C)) :
    G.vertexCoverNum = M.edgeSet.encard :=
  le_antisymm
    (hC.vertexCoverNum_le.trans_eq (hM.encard_eq_of_subset_verts_of_xor hCM hxor))
    hM.encard_edgeSet_le_vertexCoverNum

end WeakDuality

/-! ### 2. Vertex-Star Partition Matroids on `Sym2 V` -/

section PartitionMatroids

private lemma Coloring.existsUnique_mem_and_color_eq {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) {e : Sym2 V} (he : e ∈ G.edgeSet) (b : Bool) :
    ∃! v : V, v ∈ e ∧ c v = b := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at he
    have hne : c u ≠ c v := c.valid he
    by_cases hcu : c u = b
    · refine ⟨u, ⟨Sym2.mem_mk_left u v, hcu⟩, ?_⟩
      rintro w ⟨hw, hcw⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · rfl
      · exact False.elim (hne (hcu.trans hcw.symm))
    · have hcv : c v = b := by
        revert hcu hne
        cases c u <;> cases c v <;> cases b <;> decide
      refine ⟨v, ⟨Sym2.mem_mk_right u v, hcv⟩, ?_⟩
      rintro w ⟨hw, hcw⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact False.elim (hcu hcw)
      · rfl

private lemma vertexStarIndep_aug {V : Type u} {G : SimpleGraph V} (c : G.Coloring Bool) (b : Bool)
    {I J : Set (Sym2 V)}
    (hI : I ⊆ G.edgeSet ∧
      ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ I → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ I →
        v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
    (hIfin : I.Finite)
    (hJ : J ⊆ G.edgeSet ∧
      ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ J → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ J →
        v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
    (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧
      (insert e I ⊆ G.edgeSet ∧
        ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ insert e I → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ insert e I →
          v ∈ e₁ → v ∈ e₂ → e₁ = e₂) := by
  classical
  have hJne : J.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.zero_le _ |>.trans_lt hlt).ne'
  obtain ⟨e₀, he₀J⟩ := hJne
  obtain ⟨v₀, -, -⟩ := c.existsUnique_mem_and_color_eq (hJ.1 he₀J) b
  let ep : Sym2 V → V := fun e ↦
    if he : e ∈ G.edgeSet then (c.existsUnique_mem_and_color_eq he b).choose else v₀
  have hep_spec : ∀ {e : Sym2 V} (he : e ∈ G.edgeSet), ep e ∈ e ∧ c (ep e) = b := by
    intro e he
    simp only [ep, dite_eq_left_of_eq_true (eq_true he)]
    exact (c.existsUnique_mem_and_color_eq he b).choose_spec.1
  have hep_eq : ∀ {e : Sym2 V} (he : e ∈ G.edgeSet) {v : V}, v ∈ e → c v = b → v = ep e := by
    intro e he v hve hcv
    simp only [ep, dite_eq_left_of_eq_true (eq_true he)]
    exact (c.existsUnique_mem_and_color_eq he b).choose_spec.2 v ⟨hve, hcv⟩
  have hinjI : InjOn ep I := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ := hep_spec (hI.1 he₁)
    have h₂ := hep_spec (hI.1 he₂)
    exact hI.2 h₁.2 he₁ he₂ h₁.1 (heq ▸ h₂.1)
  have hinjJ : InjOn ep J := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ := hep_spec (hJ.1 he₁)
    have h₂ := hep_spec (hJ.1 he₂)
    exact hJ.2 h₁.2 he₁ he₂ h₁.1 (heq ▸ h₂.1)
  have hcard_lt : (ep '' I).ncard < (ep '' J).ncard := by
    rwa [hinjI.ncard_image, hinjJ.ncard_image]
  have hnot_sub : ¬ ep '' J ⊆ ep '' I := fun hsub ↦
    hcard_lt.not_ge (ncard_le_ncard hsub (hIfin.image ep))
  obtain ⟨w, ⟨e, heJ, rfl⟩, hwI⟩ := not_subset.mp hnot_sub
  have heI : e ∉ I := fun heI ↦ hwI (mem_image_of_mem ep heI)
  refine ⟨e, heJ, heI, insert_subset (hJ.1 heJ) hI.1, ?_⟩
  intro v hv e₁ he₁ e₂ he₂ hve₁ hve₂
  rcases mem_insert_iff.mp he₁ with rfl | he₁I <;> rcases mem_insert_iff.mp he₂ with rfl | he₂I
  · rfl
  · exfalso
    have hv₁ := hep_eq (hJ.1 heJ) hve₁ hv
    have hv₂ := hep_eq (hI.1 he₂I) hve₂ hv
    exact hwI ⟨e₂, he₂I, hv₂.symm.trans hv₁⟩
  · exfalso
    have hv₁ := hep_eq (hI.1 he₁I) hve₁ hv
    have hv₂ := hep_eq (hJ.1 heJ) hve₂ hv
    exact hwI ⟨e₁, he₁I, hv₁.symm.trans hv₂⟩
  · exact hI.2 hv he₁I he₂I hve₁ hve₂

/-- The vertex-star partition matroid on `G.edgeSet` associated to side `b : Bool` of a proper
`Bool`-coloring `c : G.Coloring Bool`: a subset `I ⊆ G.edgeSet` is independent iff at most one edge
in `I` is incident to each vertex `v` of color `c v = b`. -/
noncomputable def Coloring.vertexStarMatroid {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (b : Bool) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinitaryCardAugment G.edgeSet
    (fun I ↦ I ⊆ G.edgeSet ∧
      ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ I → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ I →
        v ∈ e₁ → v ∈ e₂ → e₁ = e₂)
    ⟨empty_subset _, fun _ _ _ he₁ ↦ False.elim he₁⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1,
      fun _ hv _ he₁ _ he₂ ↦ hJ.2 hv (hIJ he₁) (hIJ he₂)⟩)
    (fun {I J} hI hIfin hJ _ hlt ↦ by
      exact vertexStarIndep_aug c b hI hIfin hJ hlt)
    (fun _ hfin ↦
      ⟨fun e heI ↦ (hfin {e} (singleton_subset_iff.mpr heI) (finite_singleton e)).1 rfl,
       fun _ hv e₁ he₁ e₂ he₂ hve₁ hve₂ ↦
         (hfin {e₁, e₂} (insert_subset he₁ (singleton_subset_iff.mpr he₂))
           ((finite_singleton e₂).insert e₁)).2 hv (mem_insert _ _)
           (mem_insert_of_mem _ rfl) hve₁ hve₂⟩)
    (fun _ hI ↦ hI.1)).matroid

/-- Characterization of `SimpleGraph.Coloring.vertexStarMatroid` by its ground set and independence
predicate. -/
theorem Coloring.vertexStarMatroid_def {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (b : Bool) :
    (c.vertexStarMatroid b).E = G.edgeSet ∧
      ∀ I : Set (Sym2 V),
        (c.vertexStarMatroid b).Indep I ↔
          I ⊆ G.edgeSet ∧
            ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ I → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ I →
              v ∈ e₁ → v ∈ e₂ → e₁ = e₂ :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

@[simp, grind =]
theorem Coloring.vertexStarMatroid_ground {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (b : Bool) :
    (c.vertexStarMatroid b).E = G.edgeSet := rfl

@[simp, grind =]
theorem Coloring.vertexStarMatroid_indep_iff {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) {b : Bool} {I : Set (Sym2 V)} :
    (c.vertexStarMatroid b).Indep I ↔
      I ⊆ G.edgeSet ∧
        ∀ ⦃v : V⦄, c v = b → ∀ ⦃e₁ : Sym2 V⦄, e₁ ∈ I → ∀ ⦃e₂ : Sym2 V⦄, e₂ ∈ I →
          v ∈ e₁ → v ∈ e₂ → e₁ = e₂ := Iff.rfl

/-- Every vertex-star partition matroid `c.vertexStarMatroid b` is finitary. -/
instance Coloring.instFinitaryVertexStarMatroid {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (b : Bool) :
    (c.vertexStarMatroid b).Finitary := by
  refine ⟨fun I hfin ↦ c.vertexStarMatroid_indep_iff.mpr ⟨fun e heI ↦ ?_, fun v hv e₁ he₁ e₂ he₂
    hve₁ hve₂ ↦ ?_⟩⟩
  · exact (c.vertexStarMatroid_indep_iff.mp
      (hfin {e} (singleton_subset_iff.mpr heI) (finite_singleton e))).1 rfl
  · exact (c.vertexStarMatroid_indep_iff.mp
      (hfin {e₁, e₂} (insert_subset he₁ (singleton_subset_iff.mpr he₂))
        ((finite_singleton e₂).insert e₁))).2 hv (mem_insert _ _)
      (mem_insert_of_mem _ rfl) hve₁ hve₂

private lemma Coloring.exists_mem_of_mem_closure_vertexStarMatroid {V : Type u}
    {G : SimpleGraph V} (c : G.Coloring Bool) (b : Bool) {J : Set (Sym2 V)}
    (hJ : (c.vertexStarMatroid b).Indep J) {e : Sym2 V}
    (he : e ∈ (c.vertexStarMatroid b).closure J) {v : V} (hv : c v = b) (hve : v ∈ e) :
    ∃ f ∈ J, v ∈ f := by
  by_cases heJ : e ∈ J
  · exact ⟨e, heJ, hve⟩
  · have heE : e ∈ G.edgeSet := (c.vertexStarMatroid b).closure_subset_ground J he
    have hnot : ¬ (c.vertexStarMatroid b).Indep (insert e J) := fun hins ↦
      heJ (hJ.isBasis_closure.mem_of_insert_indep he hins)
    rw [c.vertexStarMatroid_indep_iff] at hnot hJ
    push Not at hnot
    obtain ⟨w, hwb, e₁, he₁, e₂, he₂, hwe₁, hwe₂, hne⟩ := hnot (insert_subset heE hJ.1)
    rcases mem_insert_iff.mp he₁ with rfl | he₁J <;> rcases mem_insert_iff.mp he₂ with rfl | he₂J
    · exact False.elim (hne rfl)
    · have hvw : v = w :=
        (c.existsUnique_mem_and_color_eq heE b).unique ⟨hve, hv⟩ ⟨hwe₁, hwb⟩
      exact ⟨e₂, he₂J, hvw ▸ hwe₂⟩
    · have hvw : v = w :=
        (c.existsUnique_mem_and_color_eq heE b).unique ⟨hve, hv⟩ ⟨hwe₂, hwb⟩
      exact ⟨e₁, he₁J, hvw ▸ hwe₁⟩
    · exact False.elim (hne (hJ.2 hwb he₁J he₂J hwe₁ hwe₂))

/-- If every vertex `v` of color `c v = b` has finite neighborhood in `G`, then the vertex-star
partition matroid `c.vertexStarMatroid b` is cofinitary. -/
theorem Coloring.cofinitary_vertexStarMatroid_of_locallyFinite {V : Type u} {G : SimpleGraph V}
    (c : G.Coloring Bool) (b : Bool) (hfin : ∀ v : V, c v = b → (G.neighborSet v).Finite) :
    (c.vertexStarMatroid b).Cofinitary := by
  let M := c.vertexStarMatroid b
  let star : V → Set (Sym2 V) := fun v ↦ {e ∈ G.edgeSet | v ∈ e}
  refine Matroid.cofinitary_iff_forall_isCocircuit_finite.mpr fun K hK ↦ ?_
  have hKE : K ⊆ G.edgeSet := by simpa [M] using hK.subset_ground
  have hex_star : ∃ v : V, c v = b ∧ (star v).Nonempty ∧ star v ⊆ K := by
    by_contra! hcon
    have hdiff : ∀ v : V, c v = b → (star v).Nonempty → (star v \ K).Nonempty := fun v hv hne ↦
      ne_empty_iff_nonempty.mp fun hemp ↦ hcon v hv hne (sdiff_eq_empty.mp hemp)
    let B : Set (Sym2 V) :=
      {e | ∃ (v : V) (hv : c v = b) (hne : (star v).Nonempty), e = (hdiff v hv hne).some}
    have hB_indep : M.Indep B := by
      rw [c.vertexStarMatroid_indep_iff]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, hv, hne, rfl⟩
        exact ((hdiff v hv hne).some_mem).1.1
      · rintro w hwb _ ⟨v₁, hv₁, hne₁, rfl⟩ _ ⟨v₂, hv₂, hne₂, rfl⟩ hw₁ hw₂
        have hm₁ := ((hdiff v₁ hv₁ hne₁).some_mem).1
        have hm₂ := ((hdiff v₂ hv₂ hne₂).some_mem).1
        have hv₁w : v₁ = w :=
          (c.existsUnique_mem_and_color_eq hm₁.1 b).unique ⟨hm₁.2, hv₁⟩ ⟨hw₁, hwb⟩
        have hv₂w : v₂ = w :=
          (c.existsUnique_mem_and_color_eq hm₂.1 b).unique ⟨hm₂.2, hv₂⟩ ⟨hw₂, hwb⟩
        have hv₁₂ : v₁ = v₂ := hv₁w.trans hv₂w.symm
        subst hv₁₂
        rfl
    have hB_base : M.IsBase B := by
      rw [Matroid.isBase_iff_maximal_indep]
      refine ⟨hB_indep, fun J hJ hBJ e heJ ↦ ?_⟩
      have heE : e ∈ G.edgeSet := (c.vertexStarMatroid_indep_iff.mp hJ).1 heJ
      obtain ⟨v, ⟨hve, hvb⟩, -⟩ := c.existsUnique_mem_and_color_eq heE b
      have hne : (star v).Nonempty := ⟨e, heE, hve⟩
      have hfB : (hdiff v hvb hne).some ∈ B := ⟨v, hvb, hne, rfl⟩
      have hf_mem := ((hdiff v hvb hne).some_mem).1
      have heq := (c.vertexStarMatroid_indep_iff.mp hJ).2 hvb heJ (hBJ hfB) hve hf_mem.2
      exact heq ▸ hfB
    have hKB : K ⊆ M.E \ B := by
      refine subset_sdiff.mpr ⟨hKE, Set.disjoint_left.mpr ?_⟩
      rintro _ heK ⟨v, hv, hne, rfl⟩
      exact ((hdiff v hv hne).some_mem).2 heK
    have hBaseDual : M✶.IsBase (M.E \ B) := by
      rw [Matroid.dual_isBase_iff sdiff_subset, Set.sdiff_sdiff_right_self,
        inf_eq_right.mpr hB_base.subset_ground]
      exact hB_base
    exact hK.not_indep (hBaseDual.indep.subset hKB)
  obtain ⟨v, hvb, ⟨e₀, he₀⟩, hstarK⟩ := hex_star
  have hstar_dep : M✶.Dep (star v) := by
    rw [Matroid.dep_iff]
    refine ⟨fun hind ↦ ?_, fun e he ↦ he.1⟩
    obtain ⟨B', hB', hsub⟩ := hind.exists_isBase_superset
    obtain ⟨hB, -⟩ := Matroid.dual_isBase_iff'.mp hB'
    have he₀_notB : e₀ ∉ M.E \ B' := fun hmem ↦ hmem.2 (hsub he₀)
    have hins : M.Indep (insert e₀ (M.E \ B')) := by
      rw [c.vertexStarMatroid_indep_iff]
      refine ⟨insert_subset he₀.1 sdiff_subset, ?_⟩
      intro w hwb e₁ he₁ e₂ he₂ hwe₁ hwe₂
      rcases mem_insert_iff.mp he₁ with rfl | he₁B <;>
        rcases mem_insert_iff.mp he₂ with rfl | he₂B
      · rfl
      · exfalso
        have hvw : v = w :=
          (c.existsUnique_mem_and_color_eq he₀.1 b).unique ⟨he₀.2, hvb⟩ ⟨hwe₁, hwb⟩
        exact he₂B.2 (hsub ⟨he₂B.1, hvw ▸ hwe₂⟩)
      · exfalso
        have hvw : v = w :=
          (c.existsUnique_mem_and_color_eq he₀.1 b).unique ⟨he₀.2, hvb⟩ ⟨hwe₂, hwb⟩
        exact he₁B.2 (hsub ⟨he₁B.1, hvw ▸ hwe₁⟩)
      · exact (c.vertexStarMatroid_indep_iff.mp hB.indep).2 hwb he₁B he₂B hwe₁ hwe₂
    exact he₀_notB (hB.mem_of_insert_indep hins)
  have hK_eq : star v = K := hK.eq_of_dep_subset hstar_dep hstarK
  have hstar_sub : star v ⊆ (fun w ↦ s(v, w)) '' G.neighborSet v := by
    intro e ⟨heE, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    exact ⟨w, G.mem_edgeSet.mp heE, rfl⟩
  exact hK_eq ▸ ((hfin v hvb).image (fun w ↦ s(v, w))).subset hstar_sub

/-- Whenever the vertex-star partition matroid pair
`(c.vertexStarMatroid false, c.vertexStarMatroid true)` satisfies
`Matroid.HasIntersectionProperty`, `G` admits an orthogonal König pair `(M, C)`. -/
theorem Coloring.exists_isMatching_isVertexCover_of_hasIntersectionProperty {V : Type u}
    {G : SimpleGraph V} (c : G.Coloring Bool)
    (hint : (c.vertexStarMatroid false).HasIntersectionProperty (c.vertexStarMatroid true)) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  rcases hint with ⟨_, I, E₀, E₁, hI₀, hI₁, hdj, hunion, hcl₀, hcl₁⟩
  rw [c.vertexStarMatroid_ground] at hunion
  have hIE : I ⊆ G.edgeSet := (c.vertexStarMatroid_indep_iff.mp hI₀).1
  let M : G.Subgraph :=
    { verts := {v : V | ∃ e ∈ I, v ∈ e}
      Adj := fun u v ↦ s(u, v) ∈ I
      adj_sub := fun huv ↦ G.mem_edgeSet.mp (hIE huv)
      edge_vert := fun {u v} huv ↦ ⟨s(u, v), huv, Sym2.mem_mk_left u v⟩
      symm := ⟨fun u v huv ↦ by rwa [Sym2.eq_swap]⟩ }
  have hM : M.IsMatching := by
    rintro v ⟨e, heI, hve⟩
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
    refine ⟨w, heI, fun y hy ↦ ?_⟩
    have heq : s(v, y) = s(v, w) := by
      cases hcv : c v
      · exact (c.vertexStarMatroid_indep_iff.mp hI₀).2 hcv hy heI
          (Sym2.mem_mk_left v y) (Sym2.mem_mk_left v w)
      · exact (c.vertexStarMatroid_indep_iff.mp hI₁).2 hcv hy heI
          (Sym2.mem_mk_left v y) (Sym2.mem_mk_left v w)
    rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  let C₀ : Set V := {v : V | c v = false ∧ ∃ f ∈ I ∩ E₀, v ∈ f}
  let C₁ : Set V := {v : V | c v = true ∧ ∃ f ∈ I ∩ E₁, v ∈ f}
  let C : Set V := C₀ ∪ C₁
  have hCM : C ⊆ M.verts := by
    rintro v (⟨-, f, ⟨hfI, -⟩, hvf⟩ | ⟨-, f, ⟨hfI, -⟩, hvf⟩) <;> exact ⟨f, hfI, hvf⟩
  have hC : G.IsVertexCover C := by
    intro u v huv
    have heE : s(u, v) ∈ E₀ ∪ E₁ := hunion ▸ G.mem_edgeSet.mpr huv
    rcases heE with he₀ | he₁
    · obtain ⟨x, ⟨hx_mem, hx_col⟩, -⟩ :=
        c.existsUnique_mem_and_color_eq (G.mem_edgeSet.mpr huv) false
      obtain ⟨f, hf, hxf⟩ := c.exists_mem_of_mem_closure_vertexStarMatroid false
        (hI₀.subset inter_subset_left) (hcl₀ he₀) hx_col hx_mem
      have hxC : x ∈ C := Or.inl ⟨hx_col, f, hf, hxf⟩
      rcases Sym2.mem_iff.mp hx_mem with rfl | rfl
      · exact Or.inl hxC
      · exact Or.inr hxC
    · obtain ⟨y, ⟨hy_mem, hy_col⟩, -⟩ :=
        c.existsUnique_mem_and_color_eq (G.mem_edgeSet.mpr huv) true
      obtain ⟨f, hf, hyf⟩ := c.exists_mem_of_mem_closure_vertexStarMatroid true
        (hI₁.subset inter_subset_left) (hcl₁ he₁) hy_col hy_mem
      have hyC : y ∈ C := Or.inr ⟨hy_col, f, hf, hyf⟩
      rcases Sym2.mem_iff.mp hy_mem with rfl | rfl
      · exact Or.inl hyC
      · exact Or.inr hyC
  refine ⟨M, C, hM, hC, hCM, fun u v huv ↦ ?_⟩
  have hadjG : G.Adj u v := M.adj_sub huv
  have hor : u ∈ C ∨ v ∈ C := hC hadjG
  have hnot_both : ¬ (u ∈ C ∧ v ∈ C) := by
    rintro ⟨huC, hvC⟩
    have hne_col : c u ≠ c v := c.valid hadjG
    cases hcu : c u
    · have hcv : c v = true := by revert hcu hne_col; cases c u <;> cases c v <;> decide
      have hu₀ : ∃ f ∈ I ∩ E₀, u ∈ f := by
        rcases huC with ⟨-, hf⟩ | ⟨hcu', -⟩
        · exact hf
        · exact False.elim (by rw [hcu] at hcu'; cases hcu')
      have hv₁ : ∃ f ∈ I ∩ E₁, v ∈ f := by
        rcases hvC with ⟨hcv', -⟩ | ⟨-, hf⟩
        · exact False.elim (by rw [hcv] at hcv'; cases hcv')
        · exact hf
      obtain ⟨f₀, ⟨hf₀I, hf₀E₀⟩, huf₀⟩ := hu₀
      obtain ⟨f₁, ⟨hf₁I, hf₁E₁⟩, hvf₁⟩ := hv₁
      have he₀ : s(u, v) = f₀ := (c.vertexStarMatroid_indep_iff.mp hI₀).2 hcu huv hf₀I
        (Sym2.mem_mk_left u v) huf₀
      have he₁ : s(u, v) = f₁ := (c.vertexStarMatroid_indep_iff.mp hI₁).2 hcv huv hf₁I
        (Sym2.mem_mk_right u v) hvf₁
      exact Set.disjoint_left.mp hdj (he₀.symm ▸ hf₀E₀) (he₁.symm ▸ hf₁E₁)
    · have hcv : c v = false := by revert hcu hne_col; cases c u <;> cases c v <;> decide
      have hu₁ : ∃ f ∈ I ∩ E₁, u ∈ f := by
        rcases huC with ⟨hcu', -⟩ | ⟨-, hf⟩
        · exact False.elim (by rw [hcu] at hcu'; cases hcu')
        · exact hf
      have hv₀ : ∃ f ∈ I ∩ E₀, v ∈ f := by
        rcases hvC with ⟨-, hf⟩ | ⟨hcv', -⟩
        · exact hf
        · exact False.elim (by rw [hcv] at hcv'; cases hcv')
      obtain ⟨f₁, ⟨hf₁I, hf₁E₁⟩, huf₁⟩ := hu₁
      obtain ⟨f₀, ⟨hf₀I, hf₀E₀⟩, hvf₀⟩ := hv₀
      have he₁ : s(u, v) = f₁ := (c.vertexStarMatroid_indep_iff.mp hI₁).2 hcu huv hf₁I
        (Sym2.mem_mk_left u v) huf₁
      have he₀ : s(u, v) = f₀ := (c.vertexStarMatroid_indep_iff.mp hI₀).2 hcv huv hf₀I
        (Sym2.mem_mk_right u v) hvf₀
      exact Set.disjoint_left.mp hdj (he₀.symm ▸ hf₀E₀) (he₁.symm ▸ hf₁E₁)
  exact ⟨fun hu hv ↦ hnot_both ⟨hu, hv⟩, fun hnv ↦ hor.resolve_right hnv⟩

end PartitionMatroids

/-! ### 3. Finite, Countable, and One-Sided Locally Finite Bipartite König Duality -/

section BipartiteKonig

private noncomputable def IsBipartite.toBoolColoring {V : Type u} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.Coloring Bool :=
  Coloring.mk (fun v ↦ decide (hbip.some v = 1)) fun {u v} huv hEq ↦ by
    have hne : hbip.some u ≠ hbip.some v := hbip.some.valid huv
    revert hne hEq
    generalize hbip.some u = a, hbip.some v = b
    decide +revert

/-- **Podewski–Steffens countable-edge bipartite König duality theorem**: every bipartite simple
graph `G` with a countable edge set admits an orthogonal König pair `(M, C)`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_of_countable_edgeSet {V : Type u}
    {G : SimpleGraph V} (hbip : G.IsBipartite) (hcnt : G.edgeSet.Countable) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  let c := hbip.toBoolColoring
  exact c.exists_isMatching_isVertexCover_of_hasIntersectionProperty
    (Matroid.HasIntersectionProperty.of_countable_finitary
      (by simp) (by simpa using hcnt))

/-- **Podewski–Steffens countable bipartite König duality theorem**: every bipartite simple graph
on a countable vertex type `[Countable V]` admits an orthogonal König pair `(M, C)`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_of_countable {V : Type u} [Countable V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) :=
  hbip.exists_isMatching_isVertexCover_of_countable_edgeSet (Set.to_countable G.edgeSet)

/-- **König's finite bipartite duality theorem** (orthogonal-pair form): every bipartite simple
graph on a finite vertex type `[Finite V]` admits an orthogonal König pair `(M, C)`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_of_finite {V : Type u} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) :=
  hbip.exists_isMatching_isVertexCover_of_countable

/-- **König's 1931 finite bipartite min–max theorem**: every bipartite simple graph `G` on a finite
vertex type `[Finite V]` admits a maximum-cardinality matching `M` and minimum-cardinality vertex
cover `C` with `C.encard = M.edgeSet.encard = G.vertexCoverNum`. -/
theorem IsBipartite.exists_maximum_isMatching_vertexCoverNum {V : Type u} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧
      (∀ M' : G.Subgraph, M'.IsMatching → M'.edgeSet.encard ≤ M.edgeSet.encard) ∧
      G.IsVertexCover C ∧ C.encard = M.edgeSet.encard ∧
      G.vertexCoverNum = M.edgeSet.encard := by
  obtain ⟨M, C, hM, hC, hCM, hxor⟩ := hbip.exists_isMatching_isVertexCover_of_finite
  have htau : G.vertexCoverNum = M.edgeSet.encard :=
    hM.vertexCoverNum_eq_of_isVertexCover hC hCM hxor
  refine ⟨M, C, hM, fun M' hM' ↦ htau ▸ hM'.encard_edgeSet_le_vertexCoverNum, hC,
    hM.encard_eq_of_subset_verts_of_xor hCM hxor, htau⟩

/-- **One-sided locally finite infinite bipartite König duality**: if `c : G.Coloring Bool` is a
proper `Bool`-coloring of `G` (on an arbitrary, possibly uncountable vertex type `V`) such that
every `true`-colored vertex has finite neighborhood in `G`, then `G` admits an orthogonal König pair
`(M, C)`. -/
theorem Coloring.exists_isMatching_isVertexCover_of_locallyFinite_right {V : Type u}
    {G : SimpleGraph V} (c : G.Coloring Bool)
    (hfin : ∀ v : V, c v = true → (G.neighborSet v).Finite) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  have hcofin : (c.vertexStarMatroid true).Cofinitary :=
    c.cofinitary_vertexStarMatroid_of_locallyFinite true hfin
  exact c.exists_isMatching_isVertexCover_of_hasIntersectionProperty
    (@Matroid.HasIntersectionProperty.of_finitary_cofinitary _
      (c.vertexStarMatroid false) (c.vertexStarMatroid true) inferInstance hcofin rfl)

/-- **Locally finite infinite bipartite König duality**: every locally finite bipartite simple graph
`G` on an arbitrary vertex type `V` admits an orthogonal König pair `(M, C)`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_of_locallyFinite {V : Type u}
    {G : SimpleGraph V} [G.LocallyFinite] (hbip : G.IsBipartite) :
    ∃ (M : G.Subgraph) (C : Set V), M.IsMatching ∧ G.IsVertexCover C ∧ C ⊆ M.verts ∧
      ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) :=
  hbip.toBoolColoring.exists_isMatching_isVertexCover_of_locallyFinite_right fun v _ ↦
    Set.toFinite (G.neighborSet v)

end BipartiteKonig

/-! ### 4. Non-Bipartite Sharpness Counterexamples (`K₃` and `K_ω`) -/

section NonBipartiteSharpness

private lemma not_exists_konig_pair_top_of_three_distinct {V : Type u}
    {v₀ v₁ v₂ : V} (h₀₁ : v₀ ≠ v₁) (h₀₂ : v₀ ≠ v₂) (h₁₂ : v₁ ≠ v₂) :
    ¬ ∃ (M : (⊤ : SimpleGraph V).Subgraph) (C : Set V),
      M.IsMatching ∧ (⊤ : SimpleGraph V).IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) := by
  rintro ⟨M, C, hM, hC, hCM, hxor⟩
  have hcompl_sub : ∀ {x y : V}, x ∉ C → y ∉ C → x = y := by
    intro x y hx hy
    by_contra hne
    rcases hC (show (⊤ : SimpleGraph V).Adj x y from hne) with hxC | hyC
    · exact hx hxC
    · exact hy hyC
  have hex_two : ∃ a b : V, a ≠ b ∧ a ∈ C ∧ b ∈ C := by
    by_cases hv₀ : v₀ ∈ C
    · by_cases hv₁ : v₁ ∈ C
      · exact ⟨v₀, v₁, h₀₁, hv₀, hv₁⟩
      · have hv₂ : v₂ ∈ C := by_contra fun hv₂ ↦ h₁₂ (hcompl_sub hv₁ hv₂)
        exact ⟨v₀, v₂, h₀₂, hv₀, hv₂⟩
    · have hv₁ : v₁ ∈ C := by_contra fun hv₁ ↦ h₀₁ (hcompl_sub hv₀ hv₁)
      have hv₂ : v₂ ∈ C := by_contra fun hv₂ ↦ h₀₂ (hcompl_sub hv₀ hv₂)
      exact ⟨v₁, v₂, h₁₂, hv₁, hv₂⟩
  obtain ⟨a, b, hab, haC, hbC⟩ := hex_two
  obtain ⟨wa, hwa, -⟩ := hM (hCM haC)
  obtain ⟨wb, hwb, -⟩ := hM (hCM hbC)
  have hwa_notC : wa ∉ C := (hxor hwa).mp haC
  have hwb_notC : wb ∉ C := (hxor hwb).mp hbC
  have hw_eq : wa = wb := hcompl_sub hwa_notC hwb_notC
  exact hab (hM.eq_of_adj_right hwa (hw_eq ▸ hwb))

/-- The finite triangle `K₃` (`⊤ : SimpleGraph (Fin 3)`) admits no orthogonal König pair
`(M, C)`. -/
theorem not_exists_konig_pair_top_fin_three :
    ¬ ∃ (M : (⊤ : SimpleGraph (Fin 3)).Subgraph) (C : Set (Fin 3)),
      M.IsMatching ∧ (⊤ : SimpleGraph (Fin 3)).IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : Fin 3⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) :=
  not_exists_konig_pair_top_of_three_distinct (v₀ := 0) (v₁ := 1) (v₂ := 2)
    (by decide) (by decide) (by decide)

/-- Every matching in the triangle `⊤ : SimpleGraph (Fin 3)` has at most one edge. -/
theorem encard_edgeSet_le_one_of_isMatching_top_fin_three
    {M : (⊤ : SimpleGraph (Fin 3)).Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ 1 := by
  by_contra! hlt
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := Set.one_lt_encard_iff.mp hlt
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      rw [Subgraph.mem_edgeSet] at he₁ he₂
      have hu₁v₁ : u₁ ≠ v₁ := M.adj_sub he₁
      have hu₂v₂ : u₂ ≠ v₂ := M.adj_sub he₂
      have hu₁u₂ : u₁ ≠ u₂ := fun h ↦ by
        subst h
        exact hne (congrArg (fun x ↦ s(u₁, x)) (hM.eq_of_adj_left he₁ he₂))
      have hu₁v₂ : u₁ ≠ v₂ := fun h ↦ by
        subst h
        exact hne ((congrArg (fun x ↦ s(u₁, x)) (hM.eq_of_adj_left he₁ he₂.symm)).trans
          Sym2.eq_swap)
      have hv₁u₂ : v₁ ≠ u₂ := fun h ↦ by
        subst h
        exact hne ((congrArg (fun x ↦ s(x, v₁)) (hM.eq_of_adj_right he₁ he₂.symm)).trans
          Sym2.eq_swap)
      have hv₁v₂ : v₁ ≠ v₂ := fun h ↦ by
        subst h
        exact hne (congrArg (fun x ↦ s(x, v₁)) (hM.eq_of_adj_right he₁ he₂))
      omega

/-- The vertex cover number of the triangle `⊤ : SimpleGraph (Fin 3)` equals `2`. -/
theorem vertexCoverNum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
  simp only [vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

/-- The countably infinite complete graph `K_ω` (`⊤ : SimpleGraph ℕ`) admits no orthogonal König
pair `(M, C)`. -/
theorem not_exists_konig_pair_top_nat :
    ¬ ∃ (M : (⊤ : SimpleGraph ℕ).Subgraph) (C : Set ℕ),
      M.IsMatching ∧ (⊤ : SimpleGraph ℕ).IsVertexCover C ∧ C ⊆ M.verts ∧
        ∀ ⦃u v : ℕ⦄, M.Adj u v → (u ∈ C ↔ v ∉ C) :=
  not_exists_konig_pair_top_of_three_distinct (v₀ := 0) (v₁ := 1) (v₂ := 2)
    (by decide) (by decide) (by decide)

/-- Although `⊤ : SimpleGraph ℕ` admits no orthogonal König pair, it admits a perfect matching `M`
whose edge set has infinite extended cardinality `M.edgeSet.encard = ⊤` equal to
`(⊤ : SimpleGraph ℕ).vertexCoverNum` (and cardinal `#M.edgeSet = ℵ₀`). -/
theorem exists_isPerfectMatching_top_nat :
    ∃ M : (⊤ : SimpleGraph ℕ).Subgraph,
      M.IsPerfectMatching ∧ M.edgeSet.encard = (⊤ : SimpleGraph ℕ).vertexCoverNum ∧
        #M.edgeSet = ℵ₀ := by
  let mate : ℕ → ℕ := fun n ↦ if n % 2 = 0 then n + 1 else n - 1
  have hmate_ne : ∀ n : ℕ, n ≠ mate n := by
    intro n
    dsimp only [mate]
    split_ifs <;> omega
  have hmate_inv : ∀ n : ℕ, mate (mate n) = n := by
    intro n
    dsimp only [mate]
    split_ifs <;> omega
  let M : (⊤ : SimpleGraph ℕ).Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ v = mate u
      adj_sub := fun {u v} huv ↦ huv ▸ hmate_ne u
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun u v huv ↦ by rw [huv, hmate_inv]⟩ }
  have hM_perf : M.IsPerfectMatching :=
    ⟨fun v _ ↦ ⟨mate v, rfl, fun _ hy ↦ hy⟩, fun _ ↦ Set.mem_univ _⟩
  have hmem : ∀ k : ℕ, s(2 * k, 2 * k + 1) ∈ M.edgeSet := by
    intro k
    rw [Subgraph.mem_edgeSet]
    change 2 * k + 1 = if (2 * k) % 2 = 0 then 2 * k + 1 else 2 * k - 1
    split_ifs <;> omega
  have hinj : Injective (fun k : ℕ ↦ (⟨s(2 * k, 2 * k + 1), hmem k⟩ : ↥M.edgeSet)) := by
    intro k₁ k₂ h
    have heq : s(2 * k₁, 2 * k₁ + 1) = s(2 * k₂, 2 * k₂ + 1) := Subtype.mk.inj h
    rcases Sym2.eq_iff.mp heq with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> omega
  have hinf : M.edgeSet.Infinite := by
    have : Infinite ↥M.edgeSet := Infinite.of_injective _ hinj
    exact Set.infinite_coe_iff.mp this
  have hcnt : #M.edgeSet ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have haleph : ℵ₀ ≤ #M.edgeSet := by
    rw [← Cardinal.mk_nat]
    exact Cardinal.mk_le_of_injective hinj
  have htau : (⊤ : SimpleGraph ℕ).vertexCoverNum = ⊤ := by
    simp [vertexCoverNum_top]
  exact ⟨M, hM_perf, by rw [hinf.encard_eq, htau], le_antisymm hcnt haleph⟩

end NonBipartiteSharpness

end SimpleGraph
