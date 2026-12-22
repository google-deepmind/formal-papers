module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Kőnig–Egerváry Theorem for Simple Graphs

This module proves the Kőnig–Egerváry min-max theorem for finite bipartite simple graphs on
`SimpleGraph.maxMatchingSize` (from `PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph`)
by bridging `SimpleGraph.maxMatchingSize` onto the canonical `SimpleGraph.matchingNumber` from
`PaperLib.Combinatorics.SimpleGraph.MatchingNumber`:

1. **Matching-number bridge and finite vertex cover realizations**:
   `G.maxMatchingSize = G.matchingNumber` on finite vertex types,
   `(G.vertexCoverNum.toNat : ℕ∞) = G.vertexCoverNum`, and `G.vertexCoverNum.toNat` is attained
   by a `Finset V` vertex cover.
2. **Weak duality**: for an arbitrary simple graph, every finite matching `M : Finset (Sym2 V)`
   has cardinality at most `C.encard` for any vertex cover `C : Set V`; in particular, for finite
   graphs `G.maxMatchingSize ≤ G.vertexCoverNum.toNat`.
3. **Kőnig–Egerváry theorem**: for any finite bipartite simple graph `G`,
   `(G.maxMatchingSize : ℕ∞) = G.vertexCoverNum` and `G.maxMatchingSize = G.vertexCoverNum.toNat`,
   yielding both a `Finset V` vertex cover of cardinality `G.maxMatchingSize` and a matching/cover
   pair `(M, C)` with `M.card = C.card`.
4. **Sharpness witness**: the non-bipartite triangle `⊤ : SimpleGraph (Fin 3)` exhibits the gap
   `maxMatchingSize = 1 < 2 = vertexCoverNum.toNat`.

## Main declarations

- `SimpleGraph.maxMatchingSize_eq_matchingNumber`, `SimpleGraph.coe_toNat_vertexCoverNum`,
  `SimpleGraph.exists_finset_isVertexCover_card_eq_vertexCoverNum`.
- `SimpleGraph.IsMatchingSet.card_le_encard_of_isVertexCover`,
  `SimpleGraph.IsMatchingSet.card_le_card_of_isVertexCover`,
  `SimpleGraph.maxMatchingSize_le_vertexCoverNum`,
  `SimpleGraph.maxMatchingSize_le_toNat_vertexCoverNum`.
- `SimpleGraph.IsBipartite.maxMatchingSize_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartite.maxMatchingSize_eq_toNat_vertexCoverNum`,
  `SimpleGraph.IsBipartite.exists_finset_isVertexCover_card_eq_maxMatchingSize`,
  `SimpleGraph.IsBipartite.exists_isMatchingSet_and_isVertexCover_card_eq`.
- `SimpleGraph.completeGraph_fin_three_konig_sharpness`.

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *The geodesic transversal problem on some
  networks*, arXiv:2109.09372 (2021) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

section

variable {V : Type*}

/-- Bridge between `SimpleGraph.maxMatchingSize` (from `TriangleLinkGraph`) and the canonical
`SimpleGraph.matchingNumber` on finite simple graphs. -/
theorem maxMatchingSize_eq_matchingNumber [Fintype V] (G : SimpleGraph V) :
    G.maxMatchingSize = G.matchingNumber := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    let S : G.Subgraph :=
      { verts := (edgeMatchingVerts M : Set V)
        Adj := fun u v ↦ s(u, v) ∈ M
        adj_sub := fun {u v} h ↦ G.mem_edgeSet.mp (hM.1 h)
        edge_vert := fun {u v} h ↦ Finset.mem_coe.mpr
          (mem_edgeMatchingVerts_iff.mpr ⟨s(u, v), h, Sym2.mem_mk_left u v⟩)
        symm := ⟨fun {u v} h ↦ by rwa [Sym2.eq_swap]⟩ }
    have hS : S.IsMatching := by
      intro u hu
      obtain ⟨e, heM, hue⟩ := mem_edgeMatchingVerts_iff.mp (Finset.mem_coe.mp hu)
      induction e using Sym2.ind with | _ a b =>
      have hEx : ∃ w, S.Adj u w := by
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨b, heM⟩
        · exact ⟨a, by simpa [S, Sym2.eq_swap] using heM⟩
      obtain ⟨w, hw⟩ := hEx
      refine ⟨w, hw, fun z hz ↦ ?_⟩
      by_contra hne_wz
      have heq : s(u, w) = s(u, z) :=
        hM.eq_of_mem hw hz (Sym2.mem_mk_left u w) (Sym2.mem_mk_left u z)
      rcases Sym2.eq_iff.mp heq with ⟨_, hwz⟩ | ⟨huz, _⟩
      · exact hne_wz hwz.symm
      · exact G.ne_of_adj (S.adj_sub hz) huz
    have hS_edge : S.edgeSet = (M : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with | _ a b => rfl
    have hcoe : S.coe.edgeSet.ncard = S.edgeSet.ncard := by
      rw [← S.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    have hle := hS.ncard_coe_edgeSet_le_matchingNumber
    rw [hcoe, hS_edge, Set.ncard_coe_finset, hcard] at hle
    exact hle
  · obtain ⟨S, hS, -, hcard⟩ :=
      cliqueUnion_two_isContained_iff_exists_isMatching.mp
        (cliqueUnion_two_isContained_matchingNumber G)
    let M : Finset (Sym2 V) := S.edgeSet.toFinite.toFinset
    have hM : G.IsMatchingSet (M : Set (Sym2 V)) := by
      simpa only [M, Set.Finite.coe_toFinset] using hS.isMatchingSet_edgeSet
    have hMcard : M.card = G.matchingNumber := by
      rw [← Set.ncard_coe_finset M, Set.Finite.coe_toFinset, ← S.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hcard]
    exact hMcard ▸ hM.card_le_maxMatchingSize

/-- On a finite vertex type, casting `G.vertexCoverNum.toNat` back to `ℕ∞` recovers
`G.vertexCoverNum`. -/
theorem coe_toNat_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    (G.vertexCoverNum.toNat : ℕ∞) = G.vertexCoverNum :=
  ENat.natCast_toNat G.vertexCoverNum_ne_top_of_finite

/-- Every simple graph on a finite vertex type admits a `Finset V` vertex cover attaining
`G.vertexCoverNum.toNat`. -/
theorem exists_finset_isVertexCover_card_eq_vertexCoverNum [Finite V] (G : SimpleGraph V) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.vertexCoverNum.toNat := by
  obtain ⟨s, hsnum, hs⟩ := G.vertexCoverNum_exists
  refine ⟨s.toFinite.toFinset, ?_, ?_⟩
  · simpa only [Set.Finite.coe_toFinset] using hs
  · have hcoe : ((s.toFinite.toFinset.card : ℕ) : ℕ∞) = (G.vertexCoverNum.toNat : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hsnum,
        G.coe_toNat_vertexCoverNum]
    exact ENat.natCast_inj.mp hcoe

/-- Weak duality: every finite matching `M` of a simple graph `G` has cardinality at most
`C.encard` for any vertex cover `C` of `G`. -/
theorem IsMatchingSet.card_le_encard_of_isVertexCover {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {C : Set V} (hC : G.IsVertexCover C) :
    (M.card : ℕ∞) ≤ C.encard := by
  have hex : ∀ e : (M : Set (Sym2 V)), ∃ v ∈ C, v ∈ e.val := by
    rintro ⟨e, heM⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp (hM.1 heM)
    rcases hC huv with huC | hvC
    · exact ⟨u, huC, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hvC, Sym2.mem_mk_right u v⟩
  let f : (M : Set (Sym2 V)) ↪ C :=
    ⟨fun e ↦ ⟨(hex e).choose, (hex e).choose_spec.1⟩, fun e₁ e₂ heq ↦ by
      have hv : (hex e₁).choose = (hex e₂).choose := congrArg Subtype.val heq
      exact Subtype.ext (hM.eq_of_mem e₁.property e₂.property (hex e₁).choose_spec.2
        (hv ▸ (hex e₂).choose_spec.2))⟩
  exact (Set.encard_coe_eq_coe_finsetCard M).symm.trans_le f.encard_le

/-- Weak duality for finite vertex covers: every finite matching has cardinality at most that of
any finite vertex cover. -/
theorem IsMatchingSet.card_le_card_of_isVertexCover {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {C : Finset V} (hC : G.IsVertexCover (C : Set V)) :
    M.card ≤ C.card := by
  rw [← ENat.natCast_le_natCast]
  exact (hM.card_le_encard_of_isVertexCover hC).trans_eq (Set.encard_coe_eq_coe_finsetCard C)

/-- Weak duality in `ℕ∞`: the maximum matching size of a finite simple graph is at most its
vertex cover number. -/
theorem maxMatchingSize_le_vertexCoverNum [Fintype V] (G : SimpleGraph V) :
    (G.maxMatchingSize : ℕ∞) ≤ G.vertexCoverNum := by
  rw [maxMatchingSize_eq_matchingNumber]
  exact G.matchingNumber_le_vertexCoverNum

/-- Weak duality in `ℕ`: the maximum matching size of a finite simple graph is at most
`G.vertexCoverNum.toNat`. -/
theorem maxMatchingSize_le_toNat_vertexCoverNum [Fintype V] (G : SimpleGraph V) :
    G.maxMatchingSize ≤ G.vertexCoverNum.toNat := by
  rw [← ENat.natCast_le_natCast, G.coe_toNat_vertexCoverNum]
  exact G.maxMatchingSize_le_vertexCoverNum

/-- **Kőnig–Egerváry theorem** (in `ℕ∞`): for every finite bipartite simple graph `G`, the
maximum matching size equals the vertex cover number. -/
theorem IsBipartite.maxMatchingSize_eq_vertexCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : (G.maxMatchingSize : ℕ∞) = G.vertexCoverNum := by
  rw [maxMatchingSize_eq_matchingNumber]
  exact hG.matchingNumber_eq_vertexCoverNum

/-- **Kőnig–Egerváry theorem** (in `ℕ`): for every finite bipartite simple graph `G`,
`G.maxMatchingSize = G.vertexCoverNum.toNat`. -/
theorem IsBipartite.maxMatchingSize_eq_toNat_vertexCoverNum [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.maxMatchingSize = G.vertexCoverNum.toNat :=
  ENat.natCast_inj.mp (hG.maxMatchingSize_eq_vertexCoverNum.trans G.coe_toNat_vertexCoverNum.symm)

/-- Every finite bipartite simple graph admits a `Finset V` vertex cover whose cardinality equals
`G.maxMatchingSize`. -/
theorem IsBipartite.exists_finset_isVertexCover_card_eq_maxMatchingSize [Fintype V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧ C.card = G.maxMatchingSize := by
  obtain ⟨C, hC, hcard⟩ := G.exists_finset_isVertexCover_card_eq_vertexCoverNum
  exact ⟨C, hC, hcard.trans hG.maxMatchingSize_eq_toNat_vertexCoverNum.symm⟩

/-- Every finite bipartite simple graph admits a matching `M : Finset (Sym2 V)` and a vertex
cover `C : Finset V` of equal cardinality. -/
theorem IsBipartite.exists_isMatchingSet_and_isVertexCover_card_eq [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ (M : Finset (Sym2 V)) (C : Finset V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ G.IsVertexCover (C : Set V) ∧ M.card = C.card := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, hMcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  obtain ⟨C, hC, hCcard⟩ := hG.exists_finset_isVertexCover_card_eq_maxMatchingSize
  exact ⟨M, C, hM, hC, hMcard.trans hCcard.symm⟩

end

section Witnesses

/-- Non-vacuity witness on `cycleGraph 4`: the 4-cycle is bipartite and attains the
Kőnig–Egerváry equality `maxMatchingSize = 2 = vertexCoverNum.toNat`. -/
private theorem cycleGraph_four_konig_witness :
    (cycleGraph 4).IsBipartite ∧
      (cycleGraph 4).maxMatchingSize = 2 ∧
      (cycleGraph 4).vertexCoverNum.toNat = 2 ∧
      (cycleGraph 4).maxMatchingSize = (cycleGraph 4).vertexCoverNum.toNat := by
  have hbip : (cycleGraph 4).IsBipartite := IsBipartite.cycleGraph_of_even ⟨2, rfl⟩
  have hmatch : (cycleGraph 4).maxMatchingSize = 2 := maxMatchingSize_cycleGraph_four.1
  have hvc : (cycleGraph 4).vertexCoverNum.toNat = 2 :=
    hbip.maxMatchingSize_eq_toNat_vertexCoverNum.symm.trans hmatch
  exact ⟨hbip, hmatch, hvc, hbip.maxMatchingSize_eq_toNat_vertexCoverNum⟩

/-- Sharpness witness on `⊤ : SimpleGraph (Fin 3)` ($K_3$): non-bipartiteness allows a strict
gap `maxMatchingSize = 1 < 2 = vertexCoverNum.toNat`. -/
theorem completeGraph_fin_three_konig_sharpness :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).maxMatchingSize <
        (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat := by
  have hnbip : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite :=
    matchingNumber_lt_vertexCoverNum_completeGraph_fin3.2.2
  have hmatch : (⊤ : SimpleGraph (Fin 3)).maxMatchingSize = 1 := by
    apply le_antisymm
    · have hle := two_mul_maxMatchingSize_le_card (⊤ : SimpleGraph (Fin 3))
      simp only [Fintype.card_fin] at hle
      omega
    · refine le_maxMatchingSize_of_hasMatchingOfSize
        ⟨{s((0 : Fin 3), 1)}, ?_, Finset.card_singleton _⟩
      rw [isMatchingSet_iff]
      simp
  have hvc : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum.toNat = 2 := by
    have hnum : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = (2 : ℕ) := by
      rw [← completeGraph_eq_top, vertexCoverNum_top, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin, ← ENat.natCast_one, ← ENat.natCast_sub]
    rw [hnum, ENat.toNat_natCast]
  refine ⟨hnbip, hmatch, hvc, ?_⟩
  omega

end Witnesses

end SimpleGraph
