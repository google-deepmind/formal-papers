module

public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Matching Number and the Kőnig–Egerváry Theorem for Simple Graphs

This module develops the extended-natural matching number `SimpleGraph.matchingNum` (`ℕ∞`), weak
matching–vertex-cover duality, finite matching cardinality identities, the Kőnig–Egerváry min-max
theorem for finite bipartite graphs (bridged to and factored onto the canonical
`SimpleGraph.matchingNumber` in `PaperLib.Combinatorics.SimpleGraph.MatchingNumber`),
and sharpness witnesses on `C₄` and `K₃`:

1. **Subgraph edge finsets and matching number** (`SimpleGraph.Subgraph.edgeFinset`,
   `SimpleGraph.matchingNum`, `SimpleGraph.matchingNum_def`,
   `SimpleGraph.matchingNum_eq_matchingNumber`,
   `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_matchingNum`,
   `SimpleGraph.bot_matchingNum`, `SimpleGraph.IsContained.matchingNum_le_matchingNum`,
   `SimpleGraph.matchingNum_mono`, `SimpleGraph.matchingNum_congr`): extended cardinality
   supremum over matching subgraphs, finite bridge to `SimpleGraph.matchingNumber`, monotonicity
   under graph containment and subgraph ordering, and isomorphism invariance.
2. **Weak duality and finite matching cardinality**
   (`SimpleGraph.Subgraph.IsMatching.edgeSet_encard_le_of_isVertexCover`,
   `SimpleGraph.matchingNum_le_vertexCoverNum`,
   `SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover`,
   `SimpleGraph.Subgraph.IsMatching.card_edgeFinset_le_of_isVertexCover`,
   `SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet_eq_ncard_verts`): every matching has size
   at most every vertex cover, yielding `G.matchingNum ≤ G.vertexCoverNum`, and twice the edge
   count of a finite matching equals the number of matched vertices.
3. **Kőnig–Egerváry theorem**
   (`SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_card_eq`,
   `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_card_eq_finset`,
   `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_card_eq`,
   `SimpleGraph.IsBipartite.matchingNum_eq_vertexCoverNum`,
   `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_induce_card_eq`,
   `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_subgraph_card_eq`): every finite
   bipartite simple graph admits a matching and a vertex cover of equal finite cardinality,
   establishing `G.matchingNum = G.vertexCoverNum` and induced-subgraph minimum-cover helpers.
4. **Nontrivial base case and sharpness witness**
   (`SimpleGraph.matchingNum_cycleGraph_four`,
   `SimpleGraph.konigEgervary_base_cycleGraph_four`,
   `SimpleGraph.matchingNum_top_fin_three`,
   `SimpleGraph.konigEgervary_sharpness_top_fin_three`): `C₄` attains `ν(C₄) = τ(C₄) = 2`, while
   the non-bipartite triangle `K₃` satisfies `ν(K₃) = 1 < 2 = τ(K₃)`.

## Main declarations

- `SimpleGraph.Subgraph.edgeFinset`, `SimpleGraph.Subgraph.edgeFinset_def`,
  `SimpleGraph.Subgraph.coe_edgeFinset`, `SimpleGraph.Subgraph.mem_edgeFinset`,
  `SimpleGraph.Subgraph.edgeFinset_card`, `SimpleGraph.Subgraph.ncard_edgeSet_eq_card_edgeFinset`.
- `SimpleGraph.matchingNum`, `SimpleGraph.matchingNum_def`,
  `SimpleGraph.matchingNum_eq_matchingNumber`,
  `SimpleGraph.Subgraph.IsMatching.encard_edgeSet_le_matchingNum`, `SimpleGraph.bot_matchingNum`,
  `SimpleGraph.matchingNum_of_subsingleton`, `SimpleGraph.matchingNum_eq_zero`,
  `SimpleGraph.IsContained.matchingNum_le_matchingNum`, `SimpleGraph.matchingNum_mono`,
  `SimpleGraph.matchingNum_congr`.
- `SimpleGraph.Subgraph.IsMatching.edgeSet_encard_le_of_isVertexCover`,
  `SimpleGraph.matchingNum_le_vertexCoverNum`,
  `SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover_of_finite`,
  `SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover`,
  `SimpleGraph.Subgraph.IsMatching.card_edgeFinset_le_of_isVertexCover`,
  `SimpleGraph.Subgraph.IsMatching.two_mul_ncard_edgeSet_eq_ncard_verts`.
- `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_card_eq`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_card_eq_finset`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_card_eq`,
  `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_card_eq_finset`,
  `SimpleGraph.IsBipartiteWith.matchingNum_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartite.matchingNum_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_subgraph_card_eq`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_induce_card_eq`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_of_subgraph_card_eq`.
- `SimpleGraph.matchingNum_cycleGraph_four`,
  `SimpleGraph.konigEgervary_base_cycleGraph_four`,
  `SimpleGraph.matchingNum_top_fin_three`,
  `SimpleGraph.konigEgervary_sharpness_top_fin_three`.

## References

* Yiran Zhang, Yuejian Peng, *Monochromatic cycles in 2-edge-colored bipartite graphs with large
  minimum degree*, arXiv:2304.08003 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Subgraph Edge Finsets and Matching Number -/

section MatchingNum

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

namespace Subgraph

/-- The `edgeSet` of a subgraph as a `Finset (Sym2 V)` whenever `M.edgeSet` is a `Fintype`. -/
@[expose] def edgeFinset (M : G.Subgraph) [Fintype M.edgeSet] : Finset (Sym2 V) :=
  Set.toFinset M.edgeSet

/-- Definitional expansion of `SimpleGraph.Subgraph.edgeFinset`. -/
lemma edgeFinset_def (M : G.Subgraph) [Fintype M.edgeSet] :
    M.edgeFinset = Set.toFinset M.edgeSet :=
  rfl

/-- Coercion of `M.edgeFinset` to `Set (Sym2 V)` recovers `M.edgeSet`. -/
@[simp, norm_cast]
theorem coe_edgeFinset (M : G.Subgraph) [Fintype M.edgeSet] :
    (M.edgeFinset : Set (Sym2 V)) = M.edgeSet :=
  Set.coe_toFinset _

/-- Membership characterization for `SimpleGraph.Subgraph.edgeFinset`. -/
@[simp]
theorem mem_edgeFinset (M : G.Subgraph) [Fintype M.edgeSet] {e : Sym2 V} :
    e ∈ M.edgeFinset ↔ e ∈ M.edgeSet :=
  Set.mem_toFinset

/-- The cardinality of `M.edgeFinset` equals `Fintype.card M.edgeSet`. -/
theorem edgeFinset_card (M : G.Subgraph) [Fintype M.edgeSet] :
    #M.edgeFinset = Fintype.card M.edgeSet :=
  Set.toFinset_card _

/-- The `Set.ncard` of `M.edgeSet` equals `#M.edgeFinset`. -/
theorem ncard_edgeSet_eq_card_edgeFinset (M : G.Subgraph) [Fintype M.edgeSet] :
    M.edgeSet.ncard = #M.edgeFinset := by
  rw [← M.coe_edgeFinset, Set.ncard_coe_finset]

end Subgraph

/-- Low-priority `SimpleGraph`-scoped `Fintype` instance on `M.edgeSet` when `Sym2 V` is a
`Fintype`. -/
noncomputable scoped instance (priority := low) instFintypeEdgeSet
    [Fintype (Sym2 V)] (M : G.Subgraph) : Fintype M.edgeSet :=
  Fintype.ofFinite _

/-- The **matching number** of a simple graph `G`: the supremum in `ℕ∞` of `M.edgeSet.encard`
over all matching subgraphs `M` of `G`. -/
@[expose] noncomputable def matchingNum (G : SimpleGraph V) : ℕ∞ :=
  sSup ((fun M : G.Subgraph ↦ M.edgeSet.encard) '' {M : G.Subgraph | M.IsMatching})

/-- Definitional unfolding of `SimpleGraph.matchingNum`. -/
lemma matchingNum_def (G : SimpleGraph V) :
    G.matchingNum =
      sSup ((fun M : G.Subgraph ↦ M.edgeSet.encard) '' {M : G.Subgraph | M.IsMatching}) :=
  rfl

/-- Every matching subgraph `M` of `G` satisfies `M.edgeSet.encard ≤ G.matchingNum`. -/
theorem Subgraph.IsMatching.encard_edgeSet_le_matchingNum {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.encard ≤ G.matchingNum :=
  le_sSup ⟨M, hM, rfl⟩

/-- The edgeless graph `⊥` has matching number `0`. -/
@[simp]
theorem bot_matchingNum : (⊥ : SimpleGraph V).matchingNum = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨M, -, rfl⟩
  have hsub : M.edgeSet ⊆ (⊥ : SimpleGraph V).edgeSet := M.edgeSet_subset
  rw [edgeSet_bot, Set.subset_empty_iff] at hsub
  simp [hsub]

/-- Every graph on a `Subsingleton` vertex type has matching number `0`. -/
@[simp]
theorem matchingNum_of_subsingleton [Subsingleton V] : G.matchingNum = 0 := by
  rw [SimpleGraph.subsingleton_iff.mpr inferInstance |>.allEq G ⊥, bot_matchingNum]

/-- A simple graph has matching number `0` if and only if it is edgeless. -/
@[simp]
theorem matchingNum_eq_zero : G.matchingNum = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bot_matchingNum⟩
  rw [eq_bot_iff_forall_not_adj]
  intro u v huv
  have h1 : (1 : ℕ∞) ≤ G.matchingNum := by
    calc
      (1 : ℕ∞) = (G.subgraphOfAdj huv).edgeSet.encard := by
        rw [edgeSet_subgraphOfAdj, Set.encard_singleton]
      _ ≤ G.matchingNum := (Subgraph.IsMatching.subgraphOfAdj huv).encard_edgeSet_le_matchingNum
  rw [h] at h1
  exact absurd h1 (by decide)

/-- The matching number is monotone with respect to graph containment `G ⊑ H`. -/
theorem IsContained.matchingNum_le_matchingNum (h : G ⊑ H) :
    G.matchingNum ≤ H.matchingNum := by
  obtain ⟨f⟩ := h
  rw [matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  have hmap : (M.map f.toHom).IsMatching := hM.map f.toHom f.injective
  have heq : (M.map f.toHom).edgeSet.encard = M.edgeSet.encard := by
    rw [Subgraph.edgeSet_map]
    exact (Sym2.map.injective f.injective).encard_image M.edgeSet
  dsimp only
  exact heq ▸ hmap.encard_edgeSet_le_matchingNum

/-- The matching number is monotone with respect to the subgraph ordering `G ≤ G'`. -/
@[gcongr]
theorem matchingNum_mono (h : G ≤ G') : G.matchingNum ≤ G'.matchingNum :=
  (IsContained.of_le h).matchingNum_le_matchingNum

/-- Graph isomorphisms preserve the matching number. -/
theorem matchingNum_congr (f : G ≃g H) : G.matchingNum = H.matchingNum :=
  le_antisymm f.isContained.matchingNum_le_matchingNum
    f.symm.isContained.matchingNum_le_matchingNum

/-- Bridge between the extended-natural matching number `G.matchingNum : ℕ∞` and the canonical
natural-number matching number `G.matchingNumber : ℕ` on finite vertex types. -/
theorem matchingNum_eq_matchingNumber [Finite V] (G : SimpleGraph V) :
    G.matchingNum = G.matchingNumber := by
  refine le_antisymm ?_ ?_
  · rw [matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    dsimp only
    rw [← (Set.toFinite M.edgeSet).cast_ncard_eq, Nat.cast_le, ← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    exact hM.ncard_coe_edgeSet_le_matchingNumber
  · obtain ⟨M, hM, -, hcard⟩ :=
      cliqueUnion_two_isContained_iff_exists_isMatching.mp
        (cliqueUnion_two_isContained_matchingNumber G)
    have hedge : M.edgeSet.ncard = G.matchingNumber := by
      rw [← M.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
    rw [← hedge, (Set.toFinite M.edgeSet).cast_ncard_eq]
    exact hM.encard_edgeSet_le_matchingNum

end MatchingNum

/-! ### 2. Weak Duality and Finite Matching Cardinality -/

section WeakDuality

variable {V : Type*} {G : SimpleGraph V}

/-- **Weak duality (pointwise)**: every matching `M` and every vertex cover `S` of `G` satisfy
`M.edgeSet.encard ≤ S.encard`. -/
theorem Subgraph.IsMatching.edgeSet_encard_le_of_isVertexCover {M : G.Subgraph} (hM : M.IsMatching)
    {S : Set V} (hS : G.IsVertexCover S) : M.edgeSet.encard ≤ S.encard := by
  have hex : ∀ e : M.edgeSet, ∃ v : V, v ∈ S ∧ v ∈ (e : Sym2 V) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : M.Adj u v := (Subgraph.mem_edgeSet (G' := M)).mp he
      rcases hS (M.adj_sub huv) with hu | hv
      · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
      · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  let f : M.edgeSet → S := fun e ↦ ⟨(hex e).choose, (hex e).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro e₁ e₂ heq
    have hv1 : (f e₁ : V) ∈ (e₁ : Sym2 V) := (hex e₁).choose_spec.2
    have hv2 : (f e₁ : V) ∈ (e₂ : Sym2 V) := by
      have hval : (f e₁ : V) = (f e₂ : V) := congrArg Subtype.val heq
      rw [hval]
      exact (hex e₂).choose_spec.2
    let w1 := Sym2.Mem.other hv1
    let w2 := Sym2.Mem.other hv2
    have he1 : (e₁ : Sym2 V) = s((f e₁ : V), w1) := (Sym2.other_spec hv1).symm
    have he2 : (e₂ : Sym2 V) = s((f e₁ : V), w2) := (Sym2.other_spec hv2).symm
    have hadj1 : M.Adj (f e₁ : V) w1 := by
      rw [← Subgraph.mem_edgeSet, ← he1]
      exact e₁.property
    have hadj2 : M.Adj (f e₁ : V) w2 := by
      rw [← Subgraph.mem_edgeSet, ← he2]
      exact e₂.property
    have hw : w1 = w2 := hM.eq_of_adj_left hadj1 hadj2
    exact Subtype.ext (he1.trans (hw ▸ he2.symm))
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective hf_inj

/-- **Weak matching–vertex-cover duality**: `G.matchingNum ≤ G.vertexCoverNum`. -/
theorem matchingNum_le_vertexCoverNum (G : SimpleGraph V) :
    G.matchingNum ≤ G.vertexCoverNum := by
  rw [matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨S, hScard, hScov⟩ := G.vertexCoverNum_exists
  rw [← hScard]
  exact hM.edgeSet_encard_le_of_isVertexCover hScov

/-- Finite-cover weak duality in `Set.ncard`: if `S` is a finite vertex cover of `G` and `M` is
a matching of `G`, then `M.edgeSet.ncard ≤ S.ncard`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover_of_finite {M : G.Subgraph}
    (hM : M.IsMatching) {S : Set V} (hSfin : S.Finite) (hS : G.IsVertexCover S) :
    M.edgeSet.ncard ≤ S.ncard := by
  have hle : M.edgeSet.encard ≤ S.encard := hM.edgeSet_encard_le_of_isVertexCover hS
  have hMfin : M.edgeSet.Finite := Set.finite_of_encard_le_coe (hle.trans_eq hSfin.encard_eq_coe)
  rw [← hMfin.cast_ncard_eq, ← hSfin.cast_ncard_eq] at hle
  exact_mod_cast hle

/-- Finite-vertex weak duality in `Set.ncard`: on a finite vertex type `V`, any matching `M` and
vertex cover `S` satisfy `M.edgeSet.ncard ≤ S.ncard`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_le_of_isVertexCover [Finite V] {M : G.Subgraph}
    (hM : M.IsMatching) {S : Set V} (hS : G.IsVertexCover S) :
    M.edgeSet.ncard ≤ S.ncard :=
  hM.ncard_edgeSet_le_of_isVertexCover_of_finite (Set.toFinite S) hS

/-- Finite-set weak duality in `Finset.card`: for any matching `M` with `[Fintype M.edgeSet]` and
any `Finset V` vertex cover `S` of `G`, `#M.edgeFinset ≤ #S`. -/
theorem Subgraph.IsMatching.card_edgeFinset_le_of_isVertexCover {M : G.Subgraph}
    (hM : M.IsMatching) [Fintype M.edgeSet] {S : Finset V} (hS : G.IsVertexCover (S : Set V)) :
    #M.edgeFinset ≤ #S := by
  rw [← M.ncard_edgeSet_eq_card_edgeFinset, ← Set.ncard_coe_finset S]
  exact hM.ncard_edgeSet_le_of_isVertexCover_of_finite S.finite_toSet hS

/-- Every finite matching `M` satisfies `2 * M.edgeSet.ncard = M.verts.ncard`. -/
theorem Subgraph.IsMatching.two_mul_ncard_edgeSet_eq_ncard_verts {M : G.Subgraph}
    (hM : M.IsMatching) [Finite M.verts] :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have hftV : Fintype M.verts := Fintype.ofFinite M.verts
  have hdeg : ∀ (v : M.verts) [Fintype (M.coe.neighborSet v)], M.coe.degree v = 1 := by
    intro v _
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨w, hw, hwuniq⟩ := hM v.property
    exact ⟨⟨w, hw.snd_mem⟩, hw, fun u hu ↦ Subtype.ext (hwuniq u.val hu)⟩
  have hsum := M.coe.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
  have hverts : Fintype.card M.verts = M.verts.ncard := by
    rw [← Set.toFinset_card M.verts, ← Set.ncard_coe_finset M.verts.toFinset, Set.coe_toFinset]
  have hedge : #M.coe.edgeFinset = M.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset M.coe.edgeFinset, SimpleGraph.coe_edgeFinset,
      ← Subgraph.image_coe_edgeSet_coe M,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [hverts, hedge] at hsum
  exact hsum.symm

end WeakDuality

/-! ### 3. Kőnig–Egerváry Theorem -/

section KonigEgervary

variable {V : Type*} {G : SimpleGraph V}

private lemma IsBipartiteWith.induce {s t : Set V} (h : G.IsBipartiteWith s t) (U : Set V) :
    (G.induce U).IsBipartiteWith (Subtype.val ⁻¹' s) (Subtype.val ⁻¹' t) where
  disjoint := h.disjoint.preimage Subtype.val
  mem_of_adj _ _ hadj := h.mem_of_adj hadj

/-- **Kőnig–Egerváry theorem** (`IsBipartiteWith` witness form): every finite bipartite simple
graph with bipartition classes `(s, t)` admits a matching `M` and a finite vertex cover `S` with
`M.edgeSet.ncard = #S`. -/
theorem IsBipartiteWith.exists_isMatching_isVertexCover_card_eq [Finite V] {s t : Set V}
    (h : G.IsBipartiteWith s t) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ M.edgeSet.ncard = #S := by
  classical
  obtain ⟨M, hM, -, hMcard⟩ :=
    cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  let S : Finset V := (Set.toFinite C).toFinset
  have hS_cov : G.IsVertexCover (S : Set V) := by
    simpa only [S, Set.Finite.coe_toFinset] using hCcov
  have hS_enc : (#S : ℕ∞) = (G.matchingNumber : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard S]
    simpa only [S, Set.Finite.coe_toFinset] using
      hCenc.trans h.isBipartite.matchingNumber_eq_vertexCoverNum.symm
  have hM_edge : M.edgeSet.ncard = G.matchingNumber := by
    rw [← M.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hMcard]
  exact ⟨M, S, hM, hS_cov, hM_edge.trans (ENat.natCast_inj.mp hS_enc).symm⟩

/-- Finset-edge version of `SimpleGraph.IsBipartiteWith.exists_isMatching_isVertexCover_card_eq`. -/
theorem IsBipartiteWith.exists_isMatching_isVertexCover_card_eq_finset [Fintype V]
    {s t : Set V} (h : G.IsBipartiteWith s t) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ #M.edgeFinset = #S := by
  obtain ⟨M, S, hM, hS, hcard⟩ := h.exists_isMatching_isVertexCover_card_eq
  exact ⟨M, S, hM, hS, (M.ncard_edgeSet_eq_card_edgeFinset).symm.trans hcard⟩

/-- **Kőnig–Egerváry theorem** (`IsBipartite` witness form): every finite bipartite simple graph
admits a matching `M` and a finite vertex cover `S` with `M.edgeSet.ncard = #S`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_card_eq [Finite V] (h : G.IsBipartite) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ M.edgeSet.ncard = #S := by
  obtain ⟨s, t, hst⟩ := h.exists_isBipartiteWith
  exact hst.exists_isMatching_isVertexCover_card_eq

/-- Finset-edge version of `SimpleGraph.IsBipartite.exists_isMatching_isVertexCover_card_eq`. -/
theorem IsBipartite.exists_isMatching_isVertexCover_card_eq_finset [Fintype V]
    (h : G.IsBipartite) :
    ∃ (M : G.Subgraph) (S : Finset V),
      M.IsMatching ∧ G.IsVertexCover (S : Set V) ∧ #M.edgeFinset = #S := by
  obtain ⟨s, t, hst⟩ := h.exists_isBipartiteWith
  exact hst.exists_isMatching_isVertexCover_card_eq_finset

/-- **Kőnig–Egerváry theorem** (`ℕ∞` invariant form): in every finite bipartite simple graph `G`,
`G.matchingNum = G.vertexCoverNum`. -/
theorem IsBipartite.matchingNum_eq_vertexCoverNum [Finite V] (h : G.IsBipartite) :
    G.matchingNum = G.vertexCoverNum :=
  (matchingNum_eq_matchingNumber G).trans h.matchingNumber_eq_vertexCoverNum

/-- **Kőnig–Egerváry theorem** (`IsBipartiteWith` invariant form): if `G.IsBipartiteWith s t` on a
finite vertex type `V`, then `G.matchingNum = G.vertexCoverNum`. -/
theorem IsBipartiteWith.matchingNum_eq_vertexCoverNum [Finite V] {s t : Set V}
    (h : G.IsBipartiteWith s t) : G.matchingNum = G.vertexCoverNum :=
  h.isBipartite.matchingNum_eq_vertexCoverNum

/-- Induced-set Kőnig–Egerváry helper on an arbitrary finite vertex subset `U : Set V` (for instance
a finite connected component `c.supp`): produces a matching `M` supported inside `U` and a minimum
vertex cover `T ⊆ U` of the edges of `G` inside `U` with `M.edgeSet.ncard = #T`. -/
theorem IsBipartiteWith.exists_isMatching_isVertexCover_subgraph_card_eq {s t : Set V}
    (h : G.IsBipartiteWith s t) (U : Set V) [Finite U] :
    ∃ (M : G.Subgraph) (T : Finset V),
      M.IsMatching ∧ M.verts ⊆ U ∧ (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∈ T ∨ y ∈ T) ∧
        (T : Set V) ⊆ U ∧ M.edgeSet.ncard = #T ∧
        ∀ S : Finset V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∈ S ∨ y ∈ S) → #T ≤ #S := by
  classical
  obtain ⟨M₀, T₀, hM₀, hT₀, hcard₀⟩ := (h.induce U).exists_isMatching_isVertexCover_card_eq
  let M : G.Subgraph := M₀.map (Embedding.induce U).toHom
  let T : Finset V := T₀.image Subtype.val
  have hM : M.IsMatching := hM₀.map (Embedding.induce U).toHom Subtype.val_injective
  have hM_verts : M.verts ⊆ U := by
    change Subtype.val '' M₀.verts ⊆ U
    exact Subtype.coe_image_subset U M₀.verts
  have hT_sub : (T : Set V) ⊆ U := by
    rw [Finset.coe_image]
    exact Subtype.coe_image_subset U (T₀ : Set U)
  have hT_cov : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∈ T ∨ y ∈ T := by
    intro x hx y hy hadj
    rcases hT₀ (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj with hxT | hyT
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨x, hx⟩, hxT, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨⟨y, hy⟩, hyT, rfl⟩)
  have hcard : M.edgeSet.ncard = #T := by
    have hM_edge : M.edgeSet.ncard = M₀.edgeSet.ncard := by
      rw [Subgraph.edgeSet_map]
      exact Set.ncard_image_of_injective M₀.edgeSet (Sym2.map.injective Subtype.val_injective)
    rw [hM_edge, hcard₀]
    exact (Finset.card_image_of_injective T₀ Subtype.val_injective).symm
  have hmin : ∀ S : Finset V, (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → x ∈ S ∨ y ∈ S) → #T ≤ #S := by
    intro S hScov
    have hS_ind : (G.induce U).IsVertexCover (Subtype.val ⁻¹' (S : Set V)) := by
      intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
      exact hScov x hx y hy hadj
    have hle : M₀.edgeSet.ncard ≤ (Subtype.val ⁻¹' (S : Set V) : Set U).ncard :=
      hM₀.ncard_edgeSet_le_of_isVertexCover hS_ind
    have hpre : (Subtype.val ⁻¹' (S : Set V) : Set U).ncard ≤ #S := by
      rw [← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard_of_injOn (Subtype.val : U → V) (fun _ hx ↦ hx)
        (fun _ _ _ _ heq ↦ Subtype.ext heq) S.finite_toSet
    have hT_eq : #T = M₀.edgeSet.ncard := by
      rw [Finset.card_image_of_injective T₀ Subtype.val_injective, ← hcard₀]
    exact hT_eq ▸ (hle.trans hpre)
  exact ⟨M, T, hM, hM_verts, hT_cov, hT_sub, hcard, hmin⟩

/-- Finset induced-subgraph Kőnig–Egerváry helper: given `G.IsBipartiteWith s t` and
`U : Finset V`, produces a matching `M` supported in `U` and a minimum vertex cover `T ⊆ U` of
`G.induce (U : Set V)` with `#M.edgeFinset = #T`. -/
theorem IsBipartiteWith.exists_isMatching_isVertexCover_induce_card_eq {s t : Set V}
    (h : G.IsBipartiteWith s t) [Fintype V] (U : Finset V) :
    ∃ (M : G.Subgraph) (T : Finset V),
      M.IsMatching ∧ M.verts ⊆ (U : Set V) ∧ T ⊆ U ∧
        (G.induce (U : Set V)).IsVertexCover (Subtype.val ⁻¹' (T : Set V)) ∧
        #M.edgeFinset = #T ∧
        ∀ S : Finset V,
          (G.induce (U : Set V)).IsVertexCover (Subtype.val ⁻¹' (S : Set V)) → #T ≤ #S := by
  obtain ⟨M, T, hM, hM_verts, hT_cov, hT_sub, hcard, hmin⟩ :=
    h.exists_isMatching_isVertexCover_subgraph_card_eq (U : Set V)
  refine ⟨M, T, hM, hM_verts, Finset.coe_subset.mp hT_sub, ?_, ?_, ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    exact hT_cov x hx y hy hadj
  · exact (M.ncard_edgeSet_eq_card_edgeFinset).symm.trans hcard
  · intro S hS
    exact hmin S fun x hx y hy hadj ↦ hS (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj

/-- Subgraph Kőnig–Egerváry helper for an arbitrary finite subgraph `H : G.Subgraph`: produces a
matching `M ≤ H` and a minimum vertex cover `T ⊆ H.verts` of `H` with `M.edgeSet.ncard = #T`. -/
theorem IsBipartiteWith.exists_isMatching_isVertexCover_of_subgraph_card_eq {s t : Set V}
    (h : G.IsBipartiteWith s t) (H : G.Subgraph) [Finite H.verts] :
    ∃ (M : G.Subgraph) (T : Finset V),
      M.IsMatching ∧ M ≤ H ∧ (T : Set V) ⊆ H.verts ∧
        (∀ x y : V, H.Adj x y → x ∈ T ∨ y ∈ T) ∧
        M.edgeSet.ncard = #T ∧
        ∀ S : Finset V, (∀ x y : V, H.Adj x y → x ∈ S ∨ y ∈ S) → #T ≤ #S := by
  classical
  obtain ⟨M₀, T₀, hM₀, hT₀, hcard₀⟩ := (h.subgraph H).exists_isMatching_isVertexCover_card_eq
  let M : G.Subgraph := M₀.map H.hom
  let T : Finset V := T₀.image Subtype.val
  have hM : M.IsMatching := hM₀.map H.hom Subgraph.hom_injective
  have hMH : M ≤ H := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      exact v.property
    · rintro _ _ ⟨_, _, huv, rfl, rfl⟩
      exact M₀.adj_sub huv
  have hT_sub : (T : Set V) ⊆ H.verts := by
    rw [Finset.coe_image]
    exact Subtype.coe_image_subset H.verts (T₀ : Set H.verts)
  have hT_cov : ∀ x y : V, H.Adj x y → x ∈ T ∨ y ∈ T := by
    intro x y hadj
    rcases hT₀ (v := ⟨x, H.edge_vert hadj⟩) (w := ⟨y, H.edge_vert hadj.symm⟩) hadj with hxT | hyT
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨x, H.edge_vert hadj⟩, hxT, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨⟨y, H.edge_vert hadj.symm⟩, hyT, rfl⟩)
  have hcard : M.edgeSet.ncard = #T := by
    have hM_edge : M.edgeSet.ncard = M₀.edgeSet.ncard := by
      rw [Subgraph.edgeSet_map]
      exact Set.ncard_image_of_injective M₀.edgeSet (Sym2.map.injective Subgraph.hom_injective)
    rw [hM_edge, hcard₀]
    exact (Finset.card_image_of_injective T₀ Subtype.val_injective).symm
  have hmin : ∀ S : Finset V, (∀ x y : V, H.Adj x y → x ∈ S ∨ y ∈ S) → #T ≤ #S := by
    intro S hScov
    have hS_coe : H.coe.IsVertexCover (Subtype.val ⁻¹' (S : Set V)) := by
      intro x y hadj
      exact hScov x.val y.val hadj
    have hle : M₀.edgeSet.ncard ≤ (Subtype.val ⁻¹' (S : Set V) : Set H.verts).ncard :=
      hM₀.ncard_edgeSet_le_of_isVertexCover hS_coe
    have hpre : (Subtype.val ⁻¹' (S : Set V) : Set H.verts).ncard ≤ #S := by
      rw [← Set.ncard_coe_finset S]
      exact Set.ncard_le_ncard_of_injOn (Subtype.val : H.verts → V) (fun _ hx ↦ hx)
        (fun _ _ _ _ heq ↦ Subtype.ext heq) S.finite_toSet
    have hT_eq : #T = M₀.edgeSet.ncard := by
      rw [Finset.card_image_of_injective T₀ Subtype.val_injective, ← hcard₀]
    exact hT_eq ▸ (hle.trans hpre)
  exact ⟨M, T, hM, hMH, hT_sub, hT_cov, hcard, hmin⟩

end KonigEgervary

/-! ### 4. Nontrivial Base Case (`C₄`) and Sharpness Witness (`K₃`) -/

section Witnesses

private lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite := by
  refine IsBipartiteWith.isBipartite (s := {0, 2}) (t := {1, 3}) ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx
    fin_cases x <;> simp_all
  · intro v w hvw
    fin_cases v <;> fin_cases w <;> revert hvw <;> decide

/-- The matching number of `cycleGraph 4` equals `2`. -/
theorem matchingNum_cycleGraph_four : (cycleGraph 4).matchingNum = 2 := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  let M : (cycleGraph 4).Subgraph :=
    (cycleGraph 4).subgraphOfAdj h01 ⊔ (cycleGraph 4).subgraphOfAdj h23
  have hM : M.IsMatching := by
    refine (Subgraph.IsMatching.subgraphOfAdj h01).sup (Subgraph.IsMatching.subgraphOfAdj h23) ?_
    rw [support_subgraphOfAdj, support_subgraphOfAdj, Set.disjoint_left]
    intro x hx
    fin_cases x <;> simp_all
  have hlower : (2 : ℕ∞) ≤ (cycleGraph 4).matchingNum := by
    calc
      (2 : ℕ∞) = ({s(0, 1), s(2, 3)} : Set (Sym2 (Fin 4))).encard := by
        rw [Set.encard_pair (by decide)]
      _ = M.edgeSet.encard := by
        rw [Set.pair_comm s(0, 1) s(2, 3)]
        simp [M]
      _ ≤ (cycleGraph 4).matchingNum := hM.encard_edgeSet_le_matchingNum
  have hcov : (cycleGraph 4).IsVertexCover ({0, 2} : Set (Fin 4)) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp_all [cycleGraph_adj]
  have hupper : (cycleGraph 4).matchingNum ≤ 2 := by
    calc
      (cycleGraph 4).matchingNum ≤ (cycleGraph 4).vertexCoverNum := matchingNum_le_vertexCoverNum _
      _ ≤ ({0, 2} : Set (Fin 4)).encard := hcov.vertexCoverNum_le
      _ = 2 := Set.encard_pair (by decide)
  exact le_antisymm hupper hlower

private lemma vertexCoverNum_cycleGraph_four : (cycleGraph 4).vertexCoverNum = 2 := by
  rw [← isBipartite_cycleGraph_four.matchingNum_eq_vertexCoverNum, matchingNum_cycleGraph_four]

/-- Nontrivial bipartite base-case witness on `C₄`: `cycleGraph 4` is bipartite and satisfies
`ν(C₄) = 2` and `τ(C₄) = 2`. -/
theorem konigEgervary_base_cycleGraph_four :
    (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).matchingNum = 2 ∧ (cycleGraph 4).vertexCoverNum = 2 :=
  ⟨isBipartite_cycleGraph_four, matchingNum_cycleGraph_four, vertexCoverNum_cycleGraph_four⟩

/-- The matching number of `K₃` (`⊤ : SimpleGraph (Fin 3)`) equals `1`. -/
theorem matchingNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).matchingNum = 1 := by
  rw [matchingNum_eq_matchingNumber, matchingNumber_completeGraph_fin3]
  rfl

private lemma vertexCoverNum_top_fin_three : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
  rw [vertexCoverNum_top, ENat.card_eq_coe_natCard, Nat.card_fin]
  rfl

/-- Combined sharpness witness on `K₃`: `K₃` is non-bipartite and satisfies
`ν(K₃) < τ(K₃)`. -/
theorem konigEgervary_sharpness_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).matchingNum < (⊤ : SimpleGraph (Fin 3)).vertexCoverNum := by
  refine ⟨matchingNumber_lt_vertexCoverNum_completeGraph_fin3.2.2, ?_⟩
  rw [matchingNum_top_fin_three, vertexCoverNum_top_fin_three]
  decide

end Witnesses

end SimpleGraph
