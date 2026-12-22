module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import TauCeti.Combinatorics.Graph.Bipartition
public import TauCeti.Combinatorics.Graph.Matching.VertexCover
public import TauCeti.Combinatorics.Graph.Simple

import Mathlib.Data.Set.Card

/-!
# Bipartite Matchings, König's Minimax Theorem, and Greedy Matching

This module bridges `TauCeti`'s multigraph König vertex-cover/matching theorem
(`Graph.IsBipartition.exists_isMatching_isVertexCover_card_eq`) to Mathlib's
`SimpleGraph` and `SimpleGraph.Subgraph.IsMatching` / `SimpleGraph.IsVertexCover`, develops an
induced bipartite matching–cover theorem for `SimpleGraph.between`, proves a greedy matching lemma
under linear degree growth, and records concrete positive and non-bipartite sharpness witnesses on
$K_{3,3}$ and $K_3$.

## Main declarations

- `SimpleGraph.Subgraph.IsMatching.ncard_edgeSet_eq_ncard_inter_left`: in a bipartite matching
  between disjoint sets `L` and `R`, the number of matching edges equals the number of matched
  vertices on each side.
- `SimpleGraph.IsBipartiteWith.exists_isMatching_and_isVertexCover_card_eq`: König's theorem for
  finite bipartite simple graphs on `L ∪ R = Finset.univ`, returning a matching `M : H.Subgraph`
  and a minimum vertex cover `X : Finset V` of equal cardinality matching `H.vertexCoverNum`.
- `SimpleGraph.exists_isMatching_and_isVertexCover_between`: König's theorem for edges of any
  finite simple graph `G` crossing between two disjoint finsets `L` and `R`.
- `SimpleGraph.exists_isMatching_between_of_le_ncard_neighborSet`: greedy bipartite matching
  covering an injective sequence `v : Fin m → V` outside `R` when `i + 1 ≤ |N(v_i) ∩ R|`.
- `SimpleGraph.exists_isMatching_and_isVertexCover_completeBipartite_fin3_3`: positive witness on
  $K_{3,3}$ with matching size and vertex cover number `3`.
- `SimpleGraph.not_exists_isMatching_ncard_edgeSet_eq_vertexCoverNum_top_fin3`: sharpness witness
  showing König's equality fails on the non-bipartite graph $K_3$.

## References

* Jan Corsten, Louis DeBiasio, Ander Lamaison, Richard Lang, *Upper density of monochromatic
  infinite paths*, arXiv:1808.03006 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section BipartiteMatching

variable {V : Type*}

/-- In a matching `M` of a graph `H` bipartite between `L` and `R`, the number of matching edges
equals the number of matched vertices in `L`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_eq_ncard_inter_left {H : SimpleGraph V}
    {L R : Set V} (hLR : H.IsBipartiteWith L R) {M : H.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard = (M.verts ∩ L).ncard := by
  classical
  let f : ↑(M.verts ∩ L) → ↑M.edgeSet :=
    fun v ↦ ⟨s(v.val, (hM v.property.1).choose), (hM v.property.1).choose_spec.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
    have hs : s(u, (hM hu.1).choose) = s(v, (hM hv.1).choose) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨huv, _⟩ | ⟨_, hcv⟩
    · exact Subtype.ext huv
    · have hadj : H.Adj u (hM hu.1).choose := M.adj_sub (hM hu.1).choose_spec.1
      have hR : (hM hu.1).choose ∈ R := hLR.mem_of_mem_adj hu.2 hadj
      have hL : (hM hu.1).choose ∈ L := hcv ▸ hv.2
      exact absurd hR (Set.disjoint_left.mp hLR.disjoint hL)
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : M.Adj u v := Subgraph.mem_edgeSet.mp he
      have huvH : H.Adj u v := M.adj_sub huv
      rcases hLR.mem_of_adj huvH with ⟨huL, _⟩ | ⟨_, hvL⟩
      · refine ⟨⟨u, huv.fst_mem, huL⟩, Subtype.ext ?_⟩
        have hch : (hM huv.fst_mem).choose = v :=
          ((hM huv.fst_mem).choose_spec.right v huv).symm
        dsimp [f]
        rw [hch]
      · refine ⟨⟨v, huv.snd_mem, hvL⟩, Subtype.ext ?_⟩
        have hch : (hM huv.snd_mem).choose = u :=
          ((hM huv.snd_mem).choose_spec.right u huv.symm).symm
        dsimp [f]
        rw [hch, Sym2.eq_swap]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- In a matching `M` of a graph `H` bipartite between `L` and `R`, the number of matching edges
equals the number of matched vertices in `R`. -/
theorem Subgraph.IsMatching.ncard_edgeSet_eq_ncard_inter_right {H : SimpleGraph V}
    {L R : Set V} (hLR : H.IsBipartiteWith L R) {M : H.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard = (M.verts ∩ R).ncard :=
  hM.ncard_edgeSet_eq_ncard_inter_left hLR.symm

/-- **König's theorem for finite bipartite simple graphs.** Given a finite simple graph `H` with
bipartition `(L, R)` covering `Finset.univ`, there exist a matching `M : H.Subgraph` and a minimum
vertex cover `X : Finset V` such that `M.edgeSet.ncard = X.card` (with `(X.card : ℕ∞) =
H.vertexCoverNum`), and every matching side intersection has size `X.card`. -/
theorem IsBipartiteWith.exists_isMatching_and_isVertexCover_card_eq [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {L R : Finset V} (hcov : L ∪ R = Finset.univ)
    (hbip : H.IsBipartiteWith (L : Set V) (R : Set V)) :
    ∃ (M : H.Subgraph) (X : Finset V), M.IsMatching ∧ H.IsVertexCover (X : Set V) ∧
      M.edgeSet.ncard = X.card ∧ (M.verts ∩ (L : Set V)).ncard = X.card ∧
      (M.verts ∩ (R : Set V)).ncard = X.card ∧ (X.card : ℕ∞) = H.vertexCoverNum ∧
      ∀ Y : Finset V, H.IsVertexCover (Y : Set V) → X.card ≤ Y.card := by
  classical
  let G := Graph.ofSimpleGraph H
  let incl : V → ↑G.vertexSet := fun x ↦ ⟨x, Set.mem_univ x⟩
  let emb : V ↪ ↑G.vertexSet := ⟨incl, fun a b h ↦ congrArg Subtype.val h⟩
  let L' : Finset ↑G.vertexSet := L.map emb
  let R' : Finset ↑G.vertexSet := R.map emb
  have hL'_img : Subtype.val '' (L' : Set ↑G.vertexSet) = (L : Set V) := by
    ext x
    simp only [L', Finset.coe_map, Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hax⟩ ↦ ?_, fun hx ↦ ⟨emb x, ⟨x, hx, rfl⟩, rfl⟩⟩
    change y = x at hax; exact hax ▸ hy
  have hR'_img : Subtype.val '' (R' : Set ↑G.vertexSet) = (R : Set V) := by
    ext x
    simp only [R', Finset.coe_map, Set.mem_image, Finset.mem_coe]
    refine ⟨fun ⟨_, ⟨y, hy, rfl⟩, hax⟩ ↦ ?_, fun hx ↦ ⟨emb x, ⟨x, hx, rfl⟩, rfl⟩⟩
    change y = x at hax; exact hax ▸ hy
  have hLR' : G.IsBipartition L' R' := by
    rw [SimpleGraph.isBipartition_ofSimpleGraph_iff, hL'_img, hR'_img]
    exact ⟨hbip, by simp [← Finset.coe_union, hcov]⟩
  obtain ⟨M_E, C, hME, hC, hcard⟩ := hLR'.exists_isMatching_isVertexCover_card_eq
  let M_sub : Set (Sym2 V) := Subtype.val '' (M_E : Set ↑G.edgeSet)
  have hM_sub_edges : M_sub ⊆ H.edgeSet := fun _ ⟨⟨_, he'⟩, _, rfl⟩ ↦ he'
  let M : H.Subgraph :=
    { verts := {v : V | ∃ e ∈ M_E, G.Inc e v}
      Adj := fun u v ↦ s(u, v) ∈ M_sub
      adj_sub := fun {u v} hadj ↦ H.mem_edgeSet.mp (hM_sub_edges hadj)
      edge_vert := fun {u v} hadj ↦ by
        obtain ⟨e, he, hse⟩ := hadj
        have hlink : G.IsLink e.val u v := ⟨hse, e.property⟩
        exact ⟨e, he, hlink.inc_left⟩
      symm := ⟨fun _ _ hadj ↦ by rwa [Sym2.eq_swap]⟩ }
  have hM_match : M.IsMatching := by
    intro v ⟨e, heM, w, hlink⟩
    refine ⟨w, ⟨e, heM, hlink.1⟩, fun y ⟨f, hfM, hsf⟩ ↦ ?_⟩
    have hfe : f = e := hME.eq_of_inc hfM heM ⟨y, ⟨hsf, f.property⟩⟩ ⟨w, hlink⟩
    subst hfe
    rcases Sym2.eq_iff.mp (hsf.symm.trans hlink.1) with ⟨_, hyw⟩ | ⟨hvy, _⟩
    · exact hyw
    · exact absurd hvy hlink.ne
  have hM_edges : M.edgeSet = M_sub := by
    ext e; induction e using Sym2.ind with | _ u v => simp [M, Subgraph.mem_edgeSet]
  have hM_card : M.edgeSet.ncard = C.card := by
    rw [hM_edges, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, hcard]
  let X : Finset V := C.image Subtype.val
  have hX_card : X.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
  have hXC : H.IsVertexCover (X : Set V) := by
    have hcoe : (X : Set V) = Subtype.val '' (C : Set ↑G.vertexSet) := by ext v; simp [X]
    rw [hcoe]; exact SimpleGraph.isVertexCover_ofSimpleGraph_image_iff.mpr hC
  have hvc_le : ∀ Y : Finset V, H.IsVertexCover (Y : Set V) → X.card ≤ Y.card := fun Y hY ↦ by
    have hY' : G.IsVertexCover (Subtype.val ⁻¹' (Y : Set V)) :=
      SimpleGraph.isVertexCover_ofSimpleGraph_preimage_iff.mpr hY
    let Y' : Finset ↑G.vertexSet := (Subtype.val ⁻¹' (Y : Set V)).toFinset
    have hY'coe : (Y' : Set ↑G.vertexSet) = Subtype.val ⁻¹' (Y : Set V) := Set.coe_toFinset _
    have hle : M_E.card ≤ Y'.card := hME.card_le_card_of_isVertexCover (hY'coe ▸ hY')
    rw [hX_card, ← hcard]
    refine hle.trans ?_
    have hsub : Y'.image Subtype.val ⊆ Y := fun v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv; simpa [Y'] using hw
    calc Y'.card = (Y'.image Subtype.val).card :=
          (Finset.card_image_of_injective Y' Subtype.val_injective).symm
      _ ≤ Y.card := Finset.card_le_card hsub
  have hvc_num : (X.card : ℕ∞) = H.vertexCoverNum := by
    refine le_antisymm ?_ (by simpa [Set.encard_coe_eq_coe_finsetCard] using hXC.vertexCoverNum_le)
    obtain ⟨S, hSnum, hScov⟩ := H.vertexCoverNum_exists
    have hSfin : S.Finite := Set.toFinite S
    calc (X.card : ℕ∞) ≤ (hSfin.toFinset.card : ℕ∞) :=
          Nat.cast_le.mpr (hvc_le hSfin.toFinset (by simpa using hScov))
      _ = S.encard := by rw [hSfin.encard_eq_coe_toFinset_card]
      _ = H.vertexCoverNum := hSnum
  refine ⟨M, X, hM_match, hXC, hM_card.trans hX_card.symm, ?_, ?_, hvc_num, hvc_le⟩
  · rw [← hM_match.ncard_edgeSet_eq_ncard_inter_left hbip, hM_card, hX_card]
  · rw [← hM_match.ncard_edgeSet_eq_ncard_inter_right hbip, hM_card, hX_card]

/-- **König's theorem for bipartite subgraphs between two disjoint sets.** Given a finite simple
graph `G` and disjoint finsets `L, R : Finset V`, there exist a matching `M` of `G`-edges between
`L` and `R` and a minimum vertex cover `X ⊆ L ∪ R` of all `G`-edges between `L` and `R` whose
cardinality equals `M.edgeSet.ncard`, `(M.verts ∩ L).ncard`, and `(M.verts ∩ R).ncard`. -/
theorem exists_isMatching_and_isVertexCover_between [Finite V] [DecidableEq V]
    (G : SimpleGraph V) {L R : Finset V} (hLR : Disjoint L R) :
    ∃ (M : (G.between (L : Set V) (R : Set V)).Subgraph) (X : Finset V),
      M.IsMatching ∧ X ⊆ L ∪ R ∧
      (∀ u ∈ L, ∀ v ∈ R, G.Adj u v → u ∈ X ∨ v ∈ X) ∧
      (M.verts ∩ (L : Set V)).ncard = X.card ∧
      (M.verts ∩ (R : Set V)).ncard = X.card ∧
      M.edgeSet.ncard = X.card ∧
      ∀ Y : Finset V, (∀ u ∈ L, ∀ v ∈ R, G.Adj u v → u ∈ Y ∨ v ∈ Y) → X.card ≤ Y.card := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let H := G.between (L : Set V) (R : Set V)
  let L₁ : Finset V := L ∪ (Finset.univ \ (L ∪ R))
  have hdisj₁ : Disjoint L₁ R := by
    rw [Finset.disjoint_union_left]
    refine ⟨hLR, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxR
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right L hxR)
  have hcov₁ : L₁ ∪ R = Finset.univ := by
    ext x
    simp only [L₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have hbip : H.IsBipartiteWith (L₁ : Set V) (R : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj₁, fun u v huv ↦ ?_⟩
    rw [SimpleGraph.between_adj] at huv
    rcases huv with ⟨-, ⟨huL, hvR⟩ | ⟨huR, hvL⟩⟩
    · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ huL), Finset.mem_coe.mpr hvR⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr huR, Finset.mem_coe.mpr (Finset.mem_union_left _ hvL)⟩
  obtain ⟨M, X₀, hM, hX₀cov, hMeq, hML, hMR, -, hmin⟩ :=
    hbip.exists_isMatching_and_isVertexCover_card_eq hcov₁
  let X : Finset V := X₀ ∩ (L ∪ R)
  have hXsub : X ⊆ L ∪ R := Finset.inter_subset_right
  have hXcov_between : ∀ u ∈ L, ∀ v ∈ R, G.Adj u v → u ∈ X ∨ v ∈ X := by
    intro u hu v hv huv
    have hadj : H.Adj u v :=
      SimpleGraph.between_adj.mpr ⟨huv, Or.inl ⟨hu, hv⟩⟩
    rcases hX₀cov hadj with huX₀ | hvX₀
    · exact Or.inl (Finset.mem_inter.mpr ⟨huX₀, Finset.mem_union_left _ hu⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hvX₀, Finset.mem_union_right _ hv⟩)
  have hXcov_H : H.IsVertexCover (X : Set V) := by
    intro u v huv
    rw [SimpleGraph.between_adj] at huv
    rcases huv with ⟨huv, ⟨huL, hvR⟩ | ⟨huR, hvL⟩⟩
    · exact hXcov_between u huL v hvR huv
    · exact (hXcov_between v hvL u huR huv.symm).symm
  have hX_eq_card : X.card = X₀.card :=
    le_antisymm (Finset.card_le_card Finset.inter_subset_left) (hmin X hXcov_H)
  have hM_verts_sub : M.verts ⊆ (L : Set V) ∪ (R : Set V) := by
    intro v hv
    obtain ⟨w, hw⟩ := hM hv
    have hadj : H.Adj v w := M.adj_sub hw.1
    rw [SimpleGraph.between_adj] at hadj
    rcases hadj.2 with ⟨hvL, _⟩ | ⟨hvR, _⟩
    · exact Or.inl hvL
    · exact Or.inr hvR
  have hML_eq : M.verts ∩ (L : Set V) = M.verts ∩ (L₁ : Set V) := by
    ext v
    refine ⟨fun ⟨hvM, hvL⟩ ↦ ⟨hvM, Finset.mem_coe.mpr (Finset.mem_union_left _ hvL)⟩,
      fun ⟨hvM, hvL₁⟩ ↦ ⟨hvM, ?_⟩⟩
    rcases hM_verts_sub hvM with hvL | hvR
    · exact hvL
    · exfalso
      exact Finset.disjoint_left.mp hdisj₁ (Finset.mem_coe.mp hvL₁) (Finset.mem_coe.mp hvR)
  refine ⟨M, X, hM, hXsub, hXcov_between, ?_, ?_, ?_, fun Y hY ↦ ?_⟩
  · rw [hML_eq, hML, hX_eq_card]
  · rw [hMR, hX_eq_card]
  · rw [hMeq, hX_eq_card]
  · have hY_H : H.IsVertexCover (Y : Set V) := by
      intro u v huv
      rw [SimpleGraph.between_adj] at huv
      rcases huv with ⟨huv, ⟨huL, hvR⟩ | ⟨huR, hvL⟩⟩
      · exact hY u huL v hvR huv
      · exact (hY v hvL u huR huv.symm).symm
    exact hX_eq_card ▸ hmin Y hY_H

/-- **Greedy bipartite matching lemma.** If an injective family of vertices `v : Fin m → V` outside
a finite set `R : Finset V` satisfies `i.val + 1 ≤ (G.neighborSet (v i) ∩ (R : Set V)).ncard` for
every `i : Fin m`, then there exists a matching `M : G.Subgraph` covering every `v i` and joining
each `v i` to a distinct vertex of `R`. -/
theorem exists_isMatching_between_of_le_ncard_neighborSet {G : SimpleGraph V} {R : Finset V} :
    ∀ {m : ℕ} (v : Fin m → V), Function.Injective v → (∀ i, v i ∉ R) →
      (∀ i : Fin m, i.val + 1 ≤ (G.neighborSet (v i) ∩ (R : Set V)).ncard) →
      ∃ M : G.Subgraph, M.IsMatching ∧
        (∀ u ∈ M.verts, u ∈ Set.range v ∨ u ∈ (R : Set V)) ∧
        (∀ i : Fin m, v i ∈ M.verts) ∧
        ∀ u w, M.Adj u w →
          (u ∈ Set.range v ∧ w ∈ (R : Set V)) ∨ (w ∈ Set.range v ∧ u ∈ (R : Set V))
  | 0, _, _, _, _ => by
    refine ⟨⊥, fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx, fun i ↦ Fin.elim0 i,
      fun _ _ h ↦ False.elim h⟩
  | m + 1, v, hv_inj, hv_disj, hdeg => by
    classical
    let v' : Fin m → V := fun i ↦ v i.castSucc
    have hv'_inj : Function.Injective v' := hv_inj.comp (@Fin.castSucc_injective m)
    have hv'_disj : ∀ i, v' i ∉ R := fun i ↦ hv_disj i.castSucc
    have hv'_deg : ∀ i : Fin m, i.val + 1 ≤ (G.neighborSet (v' i) ∩ (R : Set V)).ncard :=
      fun i ↦ hdeg i.castSucc
    obtain ⟨M₀, hM₀, hM₀_verts, hM₀_cov, hM₀_adj⟩ :=
      exists_isMatching_between_of_le_ncard_neighborSet v' hv'_inj hv'_disj hv'_deg
    let R_used : Finset V := R.filter (· ∈ M₀.verts)
    have hR_used_card : R_used.card ≤ m := by
      have hex : ∀ y : R_used, ∃ i : Fin m, M₀.Adj (v' i) y.val := by
        intro ⟨y, hy⟩
        have hyM : y ∈ M₀.verts := (Finset.mem_filter.mp hy).2
        have hyR : y ∈ (R : Set V) := Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1
        obtain ⟨u, huM, -⟩ := hM₀ hyM
        rcases hM₀_adj u y huM.symm with ⟨⟨i, rfl⟩, -⟩ | ⟨⟨i, hvi⟩, huR⟩
        · exact ⟨i, huM.symm⟩
        · exfalso
          exact hv'_disj i (Finset.mem_coe.mp (hvi ▸ hyR))
      let f : R_used → Fin m := fun y ↦ (hex y).choose
      have hf : Function.Injective f := by
        intro y₁ y₂ hyeq
        have h1 : M₀.Adj (v' (f y₁)) y₁.val := (hex y₁).choose_spec
        have h2 : M₀.Adj (v' (f y₂)) y₂.val := (hex y₂).choose_spec
        rw [hyeq] at h1
        exact Subtype.ext (hM₀.eq_of_adj_left h1 h2)
      calc R_used.card = Fintype.card R_used := (Fintype.card_coe R_used).symm
        _ ≤ Fintype.card (Fin m) := Fintype.card_le_of_injective f hf
        _ = m := Fintype.card_fin m
    let nbrR : Finset V := R.filter (G.Adj (v (Fin.last m)))
    have hnbrR_card : m + 1 ≤ nbrR.card := by
      have hset : G.neighborSet (v (Fin.last m)) ∩ (R : Set V) = (nbrR : Set V) := by
        ext w
        simp [nbrR, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, and_comm]
      have hlast := hdeg (Fin.last m)
      rw [hset, Set.ncard_coe_finset] at hlast
      simpa using hlast
    have hdiff : (nbrR \ R_used).Nonempty := by
      rw [← Finset.card_pos]
      have hle := Finset.card_sdiff_add_card_inter nbrR R_used
      have hinter : (nbrR ∩ R_used).card ≤ R_used.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨w, hw⟩ := hdiff
    obtain ⟨hw_nbr, hw_unused⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨hwR, hadj_vw⟩ := Finset.mem_filter.mp hw_nbr
    have hw_not_M₀ : w ∉ M₀.verts := fun hmem ↦
      hw_unused (Finset.mem_filter.mpr ⟨hwR, hmem⟩)
    have hlast_not_M₀ : v (Fin.last m) ∉ M₀.verts := by
      intro hmem
      rcases hM₀_verts (v (Fin.last m)) hmem with ⟨i, hi⟩ | hRmem
      · have heq : i.castSucc = Fin.last m := hv_inj hi
        exact Fin.castSucc_lt_last i |>.ne (Fin.ext (congrArg Fin.val heq))
      · exact hv_disj (Fin.last m) (Finset.mem_coe.mp hRmem)
    let M₁ : G.Subgraph := G.subgraphOfAdj hadj_vw
    have hM₁ : M₁.IsMatching := Subgraph.IsMatching.subgraphOfAdj hadj_vw
    have hdisj_supp : Disjoint M₀.support M₁.support := by
      rw [Set.disjoint_left]
      intro u hu0 hu1
      have huM0 := M₀.support_subset_verts hu0
      have huM1 := M₁.support_subset_verts hu1
      rw [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at huM1
      rcases huM1 with rfl | rfl
      · exact hlast_not_M₀ huM0
      · exact hw_not_M₀ huM0
    refine ⟨M₀ ⊔ M₁, hM₀.sup hM₁ hdisj_supp, ?_, ?_, ?_⟩
    · intro u hu
      rw [Subgraph.verts_sup, Set.mem_union] at hu
      rcases hu with hu0 | hu1
      · rcases hM₀_verts u hu0 with ⟨i, rfl⟩ | huR
        · exact Or.inl ⟨i.castSucc, rfl⟩
        · exact Or.inr huR
      · rw [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu1
        rcases hu1 with rfl | rfl
        · exact Or.inl ⟨Fin.last m, rfl⟩
        · exact Or.inr hwR
    · intro i
      rw [Subgraph.verts_sup, Set.mem_union]
      refine Fin.lastCases ?_ (fun j ↦ Or.inl (hM₀_cov j)) i
      exact Or.inr (by simp [M₁])
    · intro u z huz
      rw [Subgraph.sup_adj] at huz
      rcases huz with huz0 | huz1
      · rcases hM₀_adj u z huz0 with ⟨⟨i, rfl⟩, hzR⟩ | ⟨⟨i, rfl⟩, huR⟩
        · exact Or.inl ⟨⟨i.castSucc, rfl⟩, hzR⟩
        · exact Or.inr ⟨⟨i.castSucc, rfl⟩, huR⟩
      · rw [SimpleGraph.subgraphOfAdj_adj, Sym2.eq_iff] at huz1
        rcases huz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨⟨Fin.last m, rfl⟩, hwR⟩
        · exact Or.inr ⟨⟨Fin.last m, rfl⟩, hwR⟩

end BipartiteMatching

section Witnesses

/-- **Positive witness on $K_{3,3}$**: `completeBipartiteGraph (Fin 3) (Fin 3)` admits a matching
and a vertex cover of equal cardinality `3`, matching its `vertexCoverNum`. -/
theorem exists_isMatching_and_isVertexCover_completeBipartite_fin3_3 :
    ∃ (M : (completeBipartiteGraph (Fin 3) (Fin 3)).Subgraph)
      (X : Finset (Fin 3 ⊕ Fin 3)),
      M.IsMatching ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexCover (X : Set (Fin 3 ⊕ Fin 3)) ∧
      M.edgeSet.ncard = 3 ∧ X.card = 3 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).vertexCoverNum = 3 := by
  classical
  let G := completeBipartiteGraph (Fin 3) (Fin 3)
  let L : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
  let R : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inr
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxL
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hxR
    cases h
  have hcov : L ∪ R = Finset.univ := by
    ext x
    cases x with
    | inl a => simp [L]
    | inr b => simp [R]
  have hbip : G.IsBipartiteWith (L : Set (Fin 3 ⊕ Fin 3)) (R : Set (Fin 3 ⊕ Fin 3)) := by
    refine ⟨Finset.disjoint_coe.mpr hdisj, fun u v huv ↦ ?_⟩
    cases u with
    | inl a =>
      cases v with
      | inl a' => simp [G] at huv
      | inr b => exact Or.inl ⟨by simp [L], by simp [R]⟩
    | inr b =>
      cases v with
      | inl a => exact Or.inr ⟨by simp [R], by simp [L]⟩
      | inr b' => simp [G] at huv
  obtain ⟨M, X, hM, hX, hMeq, -, -, hvc, hmin⟩ :=
    hbip.exists_isMatching_and_isVertexCover_card_eq hcov
  have hXle : X.card ≤ 3 := by
    have hLcov : G.IsVertexCover (L : Set (Fin 3 ⊕ Fin 3)) := by
      intro u v huv
      rcases hbip.mem_of_adj huv with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact Or.inl hu
      · exact Or.inr hv
    have hle := hmin L hLcov
    have hLcard : L.card = 3 := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    omega
  have hXge : 3 ≤ X.card := by
    by_contra! hlt
    have hnL : ∃ a : Fin 3, Sum.inl a ∉ X := by
      by_contra! h
      have hsub : L ⊆ X := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact h a
      have hcard := Finset.card_le_card hsub
      have hLcard : L.card = 3 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hnR : ∃ b : Fin 3, Sum.inr b ∉ X := by
      by_contra! h
      have hsub : R ⊆ X := by
        intro x hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
        exact h b
      have hcard := Finset.card_le_card hsub
      have hRcard : R.card = 3 := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha⟩ := hnL
    obtain ⟨b, hb⟩ := hnR
    have hadj : G.Adj (Sum.inl a) (Sum.inr b) := by simp [G]
    rcases hX hadj with haX | hbX
    · exact ha haX
    · exact hb hbX
  have hXeq : X.card = 3 := le_antisymm hXle hXge
  refine ⟨M, X, hM, hX, hMeq.trans hXeq, hXeq, ?_⟩
  rw [← hvc, hXeq]
  simp

/-- **Sharpness witness on $K_3$**: the complete graph on `Fin 3` is non-bipartite, has
`vertexCoverNum = 2`, and admits no matching of cardinality `2`, demonstrating the necessity of
bipartiteness in König's theorem. -/
theorem not_exists_isMatching_ncard_edgeSet_eq_vertexCoverNum_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 ∧
      ¬∃ M : (⊤ : SimpleGraph (Fin 3)).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = 2 := by
  classical
  have hvc : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
    rw [SimpleGraph.vertexCoverNum_top]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_cast
  refine ⟨hvc, fun ⟨M, hM, hcard⟩ ↦ ?_⟩
  have hverts : M.verts.ncard = 2 * M.edgeSet.ncard := by
    let : Fintype M.verts := Fintype.ofFinite _
    let : Fintype M.edgeSet := Fintype.ofFinite _
    have hsum : ∑ e : M.edgeSet, (hM.toEdge ⁻¹' {e}).ncard = Fintype.card M.verts := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := hM.toEdge)
        (s := Finset.univ) (t := (Finset.univ : Finset M.edgeSet)) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hset : hM.toEdge ⁻¹' {e} =
          ((Finset.univ.filter (fun v ↦ hM.toEdge v = e)) : Set M.verts) := by
        ext v
        simp
      rw [hset, Set.ncard_coe_finset]
    have h2 : ∀ e : M.edgeSet, (hM.toEdge ⁻¹' {e}).ncard = 2 := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : M.Adj u v := Subgraph.mem_edgeSet.mp he
        rw [hM.toEdge_preimage_singleton huv]
        have hne : (⟨u, huv.fst_mem⟩ : M.verts) ≠ ⟨v, huv.snd_mem⟩ :=
          fun h ↦ huv.ne (congrArg Subtype.val h)
        rw [Set.ncard_pair hne]
    simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2] at hsum
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, hsum]
  have hle : M.verts.ncard ≤ 3 := by
    calc M.verts.ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 3 := by simp
  omega

end Witnesses

end SimpleGraph
