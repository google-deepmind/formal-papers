module

public import PaperLib.Combinatorics.ErdosHajnal.Basic

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# House-Hole-Domino-Free Graphs and the Hoàng–Khouzam Brittle Graph Theorem

This module defines the `5`-vertex house graph
(`PaperLib.SimpleGraph.houseGraph := (pathGraph 5)ᶜ`), the `6`-vertex domino graph
(`PaperLib.SimpleGraph.dominoGraph`), induced holes of length at least `5`
(`PaperLib.SimpleGraph.HasHole`, `PaperLib.SimpleGraph.IsHoleFree`), and the hereditary class
of house-hole-domino-free (*HHD-free*) graphs (`PaperLib.SimpleGraph.IsHHDFree`). It proves the
maximal complete-bipartite co-connected pair boundary-clique lemma and the unconditional
Hoàng–Khouzam theorem (*J. Graph Theory* 12 (1988), 391–404): every finite HHD-free graph `G` is
either complete (`G = ⊤`), admits a nontrivial proper module `H` whose complement induced subgraph
`Gᶜ.induce H` is connected, or possesses two distinct non-adjacent simplicial vertices
(i.e., HHD-free graphs with no homogeneous co-connected proper nontrivial set are brittle).

## Main declarations

- `PaperLib.SimpleGraph.houseGraph`, `PaperLib.SimpleGraph.houseGraph_adj`,
  `PaperLib.SimpleGraph.compl_houseGraph`, `PaperLib.SimpleGraph.houseGraphEmbeddingOfVertices`
- `PaperLib.SimpleGraph.dominoGraph`, `PaperLib.SimpleGraph.dominoGraph_adj`,
  `PaperLib.SimpleGraph.dominoGraphEmbeddingOfVertices`
- `PaperLib.SimpleGraph.HasHole`, `PaperLib.SimpleGraph.IsHoleFree`,
  `PaperLib.SimpleGraph.isHoleFree_iff_not_hasHole`,
  `PaperLib.SimpleGraph.isChordal_iff_isHoleFree_and_isInducedSubgraphFree_cycleGraph_four`
- `PaperLib.SimpleGraph.IsHHDFree`, `PaperLib.SimpleGraph.IsHHDFree.induce`,
  `PaperLib.SimpleGraph.IsHHDFree.of_embedding`, `PaperLib.SimpleGraph.Iso.isHHDFree_iff`,
  `PaperLib.SimpleGraph.IsChordal.isHHDFree`
- `PaperLib.SimpleGraph.IsHHDFree.exists_isClique_boundary_of_maximal_coConnected_pair`
- `IsHHDFree.eq_top_or_exists_isModule_connected_compl_or_exists_two_isSimplicial`
  (in `PaperLib.SimpleGraph`)
- `PaperLib.SimpleGraph.isHHDFree_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isHHDFree_houseGraph`,
  `PaperLib.SimpleGraph.not_isHHDFree_dominoGraph`,
  `PaperLib.SimpleGraph.not_isHHDFree_cycleGraph_five`

## References

- C. T. Hoàng and N. Khouzam, *On brittle graphs*, J. Graph Theory **12** (1988), 391–404.
* Manoj Belavadi, Chinh T. Hoang, *Structural description of (bull, house)-free graphs*,
  arXiv:2604.27594 (2026) (source licensed under CC BY 4.0).
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. House Graph, Domino Graph, Holes, and HHD-Free Graphs -/

section ForbiddenSubgraphs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The `5`-vertex **house graph** $\overline{P_5}$, defined as the complement `(pathGraph 5)ᶜ` on
`Fin 5` (forming a triangle `{2, 0, 4}` sharing edge `0 — 4` with the induced `4`-cycle
`0 — 3 — 1 — 4 — 0`). -/
@[expose] def houseGraph : SimpleGraph (Fin 5) := (pathGraph 5)ᶜ

/-- Definitional expansion of `PaperLib.SimpleGraph.houseGraph`. -/
lemma houseGraph_def : houseGraph = (pathGraph 5)ᶜ := rfl

/-- Decidable adjacency instance on `PaperLib.SimpleGraph.houseGraph`. -/
instance instDecidableRelHouseGraphAdj : DecidableRel houseGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((pathGraph 5)ᶜ.Adj i j))

/-- Adjacency characterization of `PaperLib.SimpleGraph.houseGraph` as the complement of
`pathGraph 5`. -/
@[simp, grind =]
theorem houseGraph_adj {i j : Fin 5} :
    houseGraph.Adj i j ↔ i ≠ j ∧ ¬ (pathGraph 5).Adj i j := Iff.rfl

/-- The complement of `PaperLib.SimpleGraph.houseGraph` is `pathGraph 5`. -/
@[simp]
theorem compl_houseGraph : houseGraphᶜ = pathGraph 5 := compl_compl (pathGraph 5)

/-- Construct an induced graph embedding `PaperLib.SimpleGraph.houseGraph ↪g G` (`0 ↦ c₁`,
`1 ↦ c₃`, `2 ↦ t`, `3 ↦ c₂`, `4 ↦ c₄`) from a roof triangle `{t, c₁, c₄}` sharing edge `c₁ — c₄`
with an induced `4`-cycle `c₁ — c₂ — c₃ — c₄ — c₁` and `t` non-adjacent to `c₂` and `c₃`.
Distinctness of the five vertices follows automatically from the adjacency and non-adjacency
hypotheses. -/
@[expose] def houseGraphEmbeddingOfVertices {t c₁ c₂ c₃ c₄ : V}
    (ht1 : G.Adj t c₁) (ht4 : G.Adj t c₄) (h14 : G.Adj c₁ c₄)
    (h12 : G.Adj c₁ c₂) (h23 : G.Adj c₂ c₃) (h34 : G.Adj c₃ c₄)
    (h13 : ¬ G.Adj c₁ c₃) (h24 : ¬ G.Adj c₂ c₄)
    (ht2 : ¬ G.Adj t c₂) (ht3 : ¬ G.Adj t c₃) :
    houseGraph ↪g G where
  toFun | 0 => c₁ | 1 => c₃ | 2 => t | 3 => c₂ | 4 => c₄
  inj' := by
    have hne13 : c₁ ≠ c₃ := fun h ↦ ht3 (h ▸ ht1)
    have hne24 : c₂ ≠ c₄ := fun h ↦ ht2 (h.symm ▸ ht4)
    have hnet2 : t ≠ c₂ := fun h ↦ h24 (h ▸ ht4)
    have hnet3 : t ≠ c₃ := fun h ↦ h13 (h ▸ ht1.symm)
    intro i j heq; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd heq (by first
        | exact ht1.ne | exact ht1.ne.symm | exact ht4.ne | exact ht4.ne.symm
        | exact h14.ne | exact h14.ne.symm | exact h12.ne | exact h12.ne.symm
        | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
        | exact hne13 | exact hne13.symm | exact hne24 | exact hne24.symm
        | exact hnet2 | exact hnet2.symm | exact hnet3 | exact hnet3.symm)
  map_rel_iff' {i j} := by
    have h1t := ht1.symm; have h4t := ht4.symm; have h41 := h14.symm
    have h21 := h12.symm; have h32 := h23.symm; have h43 := h34.symm
    have h31 : ¬ G.Adj c₃ c₁ := fun h ↦ h13 h.symm
    have h42 : ¬ G.Adj c₄ c₂ := fun h ↦ h24 h.symm
    have h2t : ¬ G.Adj c₂ t := fun h ↦ ht2 h.symm
    have h3t : ¬ G.Adj c₃ t := fun h ↦ ht3 h.symm
    fin_cases i <;> fin_cases j <;>
      simp [ht1, ht4, h14, h12, h23, h34, h1t, h4t, h41, h21, h32, h43,
        h13, h24, ht2, ht3, h31, h42, h2t, h3t, pathGraph_adj]

section HouseSimp
variable {t c₁ c₂ c₃ c₄ : V}
  (ht1 : G.Adj t c₁) (ht4 : G.Adj t c₄) (h14 : G.Adj c₁ c₄)
  (h12 : G.Adj c₁ c₂) (h23 : G.Adj c₂ c₃) (h34 : G.Adj c₃ c₄)
  (h13 : ¬ G.Adj c₁ c₃) (h24 : ¬ G.Adj c₂ c₄)
  (ht2 : ¬ G.Adj t c₂) (ht3 : ¬ G.Adj t c₃)

@[simp] theorem houseGraphEmbeddingOfVertices_apply_zero :
    houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3 0 = c₁ := rfl

@[simp] theorem houseGraphEmbeddingOfVertices_apply_one :
    houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3 1 = c₃ := rfl

@[simp] theorem houseGraphEmbeddingOfVertices_apply_two :
    houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3 2 = t := rfl

@[simp] theorem houseGraphEmbeddingOfVertices_apply_three :
    houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3 3 = c₂ := rfl

@[simp] theorem houseGraphEmbeddingOfVertices_apply_four :
    houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3 4 = c₄ := rfl
end HouseSimp

/-- The `6`-vertex **domino graph**, obtained from `cycleGraph 6` (`0 — 1 — 2 — 3 — 4 — 5 — 0`) by
adding the antipodal chord `2 — 5` so that two `4`-cycles share an edge. -/
@[expose] def dominoGraph : SimpleGraph (Fin 6) where
  Adj i j := (cycleGraph 6).Adj i j ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)
  symm.symm _ _ h := h.elim (fun hc ↦ Or.inl hc.symm)
    (fun hch ↦ Or.inr (hch.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)))
  loopless.irrefl i h := h.elim ((cycleGraph 6).loopless.irrefl i)
    (fun hch ↦ hch.elim (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))
      (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide)))

/-- Definitional expansion of adjacency in `PaperLib.SimpleGraph.dominoGraph`. -/
lemma dominoGraph_def :
    dominoGraph.Adj =
      fun i j ↦ (cycleGraph 6).Adj i j ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := rfl

/-- Decidable adjacency instance on `PaperLib.SimpleGraph.dominoGraph`. -/
instance instDecidableRelDominoGraphAdj : DecidableRel dominoGraph.Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable ((cycleGraph 6).Adj i j ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2)))

/-- Adjacency characterization of `PaperLib.SimpleGraph.dominoGraph`: edges of `cycleGraph 6`
together with the antipodal chord `2 — 5`. -/
@[simp, grind =]
theorem dominoGraph_adj {i j : Fin 6} :
    dominoGraph.Adj i j ↔ (cycleGraph 6).Adj i j ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) := Iff.rfl

/-- Construct an induced graph embedding `PaperLib.SimpleGraph.dominoGraph ↪g G` (`i ↦ v_i`) from a
`6`-cycle `v₀ — v₁ — v₂ — v₃ — v₄ — v₅ — v₀` with unique chord `v₂ — v₅`. Distinctness of the six
vertices follows automatically from the adjacency and non-adjacency hypotheses. -/
@[expose] def dominoGraphEmbeddingOfVertices {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) (h25 : G.Adj v₂ v₅)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h15 : ¬ G.Adj v₁ v₅)
    (h24 : ¬ G.Adj v₂ v₄) (h35 : ¬ G.Adj v₃ v₅) :
    dominoGraph ↪g G where
  toFun | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅
  inj' := by
    have hne02 : v₀ ≠ v₂ := fun h ↦ h03 (h ▸ h23)
    have hne03 : v₀ ≠ v₃ := fun h ↦ h13 (h ▸ h01.symm)
    have hne04 : v₀ ≠ v₄ := fun h ↦ h14 (h ▸ h01.symm)
    have hne13 : v₁ ≠ v₃ := fun h ↦ h03 (h ▸ h01)
    have hne14 : v₁ ≠ v₄ := fun h ↦ h04 (h ▸ h01)
    have hne15 : v₁ ≠ v₅ := fun h ↦ h14 (h.symm ▸ h45.symm)
    have hne24 : v₂ ≠ v₄ := fun h ↦ h14 (h ▸ h12)
    have hne35 : v₃ ≠ v₅ := fun h ↦ h03 (h.symm ▸ h50.symm)
    intro i j heq; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd heq (by first
        | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
        | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
        | exact h45.ne | exact h45.ne.symm | exact h50.ne | exact h50.ne.symm
        | exact h25.ne | exact h25.ne.symm
        | exact hne02 | exact hne02.symm | exact hne03 | exact hne03.symm
        | exact hne04 | exact hne04.symm | exact hne13 | exact hne13.symm
        | exact hne14 | exact hne14.symm | exact hne15 | exact hne15.symm
        | exact hne24 | exact hne24.symm | exact hne35 | exact hne35.symm)
  map_rel_iff' {i j} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have h43 := h34.symm; have h54 := h45.symm; have h05 := h50.symm; have h52 := h25.symm
    have h20 : ¬ G.Adj v₂ v₀ := fun h ↦ h02 h.symm
    have h30 : ¬ G.Adj v₃ v₀ := fun h ↦ h03 h.symm
    have h40 : ¬ G.Adj v₄ v₀ := fun h ↦ h04 h.symm
    have h31 : ¬ G.Adj v₃ v₁ := fun h ↦ h13 h.symm
    have h41 : ¬ G.Adj v₄ v₁ := fun h ↦ h14 h.symm
    have h51 : ¬ G.Adj v₅ v₁ := fun h ↦ h15 h.symm
    have h42 : ¬ G.Adj v₄ v₂ := fun h ↦ h24 h.symm
    have h53 : ¬ G.Adj v₅ v₃ := fun h ↦ h35 h.symm
    have h00 := G.loopless.irrefl v₀; have h11 := G.loopless.irrefl v₁
    have h22 := G.loopless.irrefl v₂; have h33 := G.loopless.irrefl v₃
    have h44 := G.loopless.irrefl v₄; have h55 := G.loopless.irrefl v₅
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)

section DominoSimp
variable {v₀ v₁ v₂ v₃ v₄ v₅ : V}
  (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
  (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) (h25 : G.Adj v₂ v₅)
  (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
  (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h15 : ¬ G.Adj v₁ v₅)
  (h24 : ¬ G.Adj v₂ v₄) (h35 : ¬ G.Adj v₃ v₅)

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_zero :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 0 = v₀ := rfl

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_one :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 1 = v₁ := rfl

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_two :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 2 = v₂ := rfl

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_three :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 3 = v₃ := rfl

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_four :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 4 = v₄ := rfl

@[simp] theorem dominoGraphEmbeddingOfVertices_apply_five :
    dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35 5 = v₅ := rfl
end DominoSimp

/-- A graph `G` **has a hole** if it contains an induced cycle `cycleGraph n` of length `n ≥ 5`. -/
@[expose] def HasHole (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G)

/-- Definitional expansion of `PaperLib.SimpleGraph.HasHole`. -/
lemma hasHole_def (G : SimpleGraph V) :
    HasHole G = ∃ n : ℕ, 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) := rfl

@[grind =]
theorem hasHole_iff :
    HasHole G ↔ ∃ n : ℕ, 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G) := Iff.rfl

/-- A graph `G` is **hole-free** if for every `n ≥ 5`, `G` contains no induced `cycleGraph n`. -/
@[expose] def IsHoleFree (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 5 ≤ n → G.IsInducedSubgraphFree (cycleGraph n)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHoleFree`. -/
lemma isHoleFree_def (G : SimpleGraph V) :
    IsHoleFree G = ∀ n : ℕ, 5 ≤ n → G.IsInducedSubgraphFree (cycleGraph n) := rfl

@[grind =]
theorem isHoleFree_iff :
    IsHoleFree G ↔ ∀ n : ℕ, 5 ≤ n → G.IsInducedSubgraphFree (cycleGraph n) := Iff.rfl

/-- A graph `G` is hole-free if and only if it has no hole. -/
theorem isHoleFree_iff_not_hasHole : IsHoleFree G ↔ ¬ HasHole G := by
  simp only [isHoleFree_iff, hasHole_iff, isInducedSubgraphFree_iff, not_exists, not_and,
    not_nonempty_iff]

/-- Hole-freeness pulls back along induced graph embeddings. -/
theorem IsHoleFree.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hG₂ : IsHoleFree G₂) (f : G₁ ↪g G₂) : IsHoleFree G₁ :=
  fun n hn ↦ (hG₂ n hn).of_embedding f

/-- Hole-freeness is hereditary: every induced subgraph of a hole-free graph is hole-free. -/
theorem IsHoleFree.induce (hG : IsHoleFree G) (s : Set V) : IsHoleFree (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- Hole-freeness is invariant under graph isomorphism. -/
theorem Iso.isHoleFree_iff (e : G ≃g H) : IsHoleFree G ↔ IsHoleFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A graph `G` is chordal if and only if it is hole-free and induced-`cycleGraph 4`-free. -/
theorem isChordal_iff_isHoleFree_and_isInducedSubgraphFree_cycleGraph_four :
    G.IsChordal ↔ IsHoleFree G ∧ G.IsInducedSubgraphFree (cycleGraph 4) := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding, isHoleFree_iff, isInducedSubgraphFree_iff]
  refine ⟨fun h ↦ ⟨fun n hn ↦ (isInducedSubgraphFree_iff _ _).mpr (h n (by omega)), h 4 (by omega)⟩,
    fun ⟨hhole, hc4⟩ m hm ↦ ?_⟩
  rcases eq_or_lt_of_le hm with rfl | h5
  · exact hc4
  · exact (isInducedSubgraphFree_iff _ _).mp (hhole m (by omega))

/-- A graph `G` is **HHD-free** (*house-hole-domino-free*) if it contains no induced
`PaperLib.SimpleGraph.houseGraph`, no induced `cycleGraph n` for `n ≥ 5`, and no induced
`PaperLib.SimpleGraph.dominoGraph`. -/
@[expose] def IsHHDFree (G : SimpleGraph V) : Prop :=
  G.IsInducedSubgraphFree houseGraph ∧ IsHoleFree G ∧ G.IsInducedSubgraphFree dominoGraph

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHHDFree`. -/
lemma isHHDFree_def (G : SimpleGraph V) :
    IsHHDFree G =
      (G.IsInducedSubgraphFree houseGraph ∧ IsHoleFree G ∧
        G.IsInducedSubgraphFree dominoGraph) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHHDFree`. -/
@[grind =]
theorem isHHDFree_iff :
    IsHHDFree G ↔
      G.IsInducedSubgraphFree houseGraph ∧ IsHoleFree G ∧
        G.IsInducedSubgraphFree dominoGraph := Iff.rfl

/-- HHD-freeness pulls back along induced graph embeddings. -/
theorem IsHHDFree.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hG₂ : IsHHDFree G₂) (f : G₁ ↪g G₂) : IsHHDFree G₁ :=
  ⟨hG₂.1.of_embedding f, hG₂.2.1.of_embedding f, hG₂.2.2.of_embedding f⟩

/-- HHD-freeness is hereditary: every induced subgraph of an HHD-free graph is HHD-free. -/
theorem IsHHDFree.induce (hG : IsHHDFree G) (s : Set V) : IsHHDFree (G.induce s) :=
  hG.of_embedding (Embedding.induce s)

/-- HHD-freeness is invariant under graph isomorphism. -/
theorem Iso.isHHDFree_iff (e : G ≃g H) : IsHHDFree G ↔ IsHHDFree H :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

private def cycleGraphFourEmbeddingHouseGraph : cycleGraph 4 ↪g houseGraph where
  toFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4
  inj' i j h := by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

private def cycleGraphFourEmbeddingDominoGraph : cycleGraph 4 ↪g dominoGraph where
  toFun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 5
  inj' i j h := by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- Every chordal graph is HHD-free, because `PaperLib.SimpleGraph.houseGraph`,
`PaperLib.SimpleGraph.dominoGraph`, and all holes contain induced cycles of length at least `4`. -/
theorem IsChordal.isHHDFree (hG : G.IsChordal) : IsHHDFree G := by
  obtain ⟨hhole, hc4⟩ :=
    (isChordal_iff_isHoleFree_and_isInducedSubgraphFree_cycleGraph_four (G := G)).mp hG
  exact ⟨hc4.mono_right ⟨cycleGraphFourEmbeddingHouseGraph⟩, hhole,
    hc4.mono_right ⟨cycleGraphFourEmbeddingDominoGraph⟩⟩

end ForbiddenSubgraphs

/-! ### 2. Shortest Connectors, Holes, and Maximal Co-Connected Pairs -/

section MaximalPairsAndHoangKhouzam

variable {V : Type*}

private lemma not_free_house {G : SimpleGraph V} (hG : IsHHDFree G) {t c₁ c₂ c₃ c₄ : V}
    (ht1 : G.Adj t c₁) (ht4 : G.Adj t c₄) (h14 : G.Adj c₁ c₄)
    (h12 : G.Adj c₁ c₂) (h23 : G.Adj c₂ c₃) (h34 : G.Adj c₃ c₄)
    (h13 : ¬ G.Adj c₁ c₃) (h24 : ¬ G.Adj c₂ c₄)
    (ht2 : ¬ G.Adj t c₂) (ht3 : ¬ G.Adj t c₃) : False :=
  ((isInducedSubgraphFree_iff _ _).mp hG.1).false
    (houseGraphEmbeddingOfVertices ht1 ht4 h14 h12 h23 h34 h13 h24 ht2 ht3)

private lemma not_free_domino {G : SimpleGraph V} (hG : IsHHDFree G) {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅) (h50 : G.Adj v₅ v₀) (h25 : G.Adj v₂ v₅)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃) (h04 : ¬ G.Adj v₀ v₄)
    (h13 : ¬ G.Adj v₁ v₃) (h14 : ¬ G.Adj v₁ v₄) (h15 : ¬ G.Adj v₁ v₅)
    (h24 : ¬ G.Adj v₂ v₄) (h35 : ¬ G.Adj v₃ v₅) : False :=
  ((isInducedSubgraphFree_iff _ _).mp hG.2.2).false
    (dominoGraphEmbeddingOfVertices h01 h12 h23 h34 h45 h50 h25
      h02 h03 h04 h13 h14 h15 h24 h35)

private lemma cycleGraph_adj_iff_of_lt {m : ℕ} (hm : 3 ≤ m) {a b : Fin m} (hab : a.val < b.val) :
    (cycleGraph m).Adj a b ↔ b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = m - 1) := by
  have : NeZero m := ⟨by omega⟩
  have add_one_val (x : Fin m) : (x + 1).val = (x.val + 1) % m := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  refine ⟨fun hc ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hc with hb | ha
    · have hval := congrArg Fin.val hb; rw [add_one_val] at hval
      by_cases hlt : a.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval; exact Or.inl hval
      · rw [show a.val + 1 = m by omega, Nat.mod_self] at hval; omega
    · have hval := congrArg Fin.val ha; rw [add_one_val] at hval
      by_cases hlt : b.val + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show b.val + 1 = m by omega, Nat.mod_self] at hval
        exact Or.inr ⟨hval, by omega⟩
  · rcases h with hb | ⟨ha0, hbm⟩
    · have hba : b = a + 1 := Fin.ext (by rw [add_one_val, Nat.mod_eq_of_lt (by omega), hb])
      exact hba ▸ TauCeti.cycleGraph_adj_add_one hm a
    · have hab' : a = b + 1 := Fin.ext (by
        rw [add_one_val, show b.val + 1 = m by omega, Nat.mod_self, ha0])
      exact hab' ▸ (TauCeti.cycleGraph_adj_add_one hm b).symm

private lemma hasHole_of_two_chordless_paths {G : SimpleGraph V}
    {d r : ℕ} (hm : 5 ≤ (d + 1) + (r + 1))
    (g : Fin (d + 1) → V) (h : Fin (r + 1) → V)
    (hg_inj : Function.Injective g) (hh_inj : Function.Injective h)
    (hg_adj : ∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1))
    (hh_adj : ∀ i j : Fin (r + 1), i.val < j.val → (G.Adj (h i) (h j) ↔ j.val = i.val + 1))
    (hdisj : ∀ i j, g i ≠ h j)
    (hcross : ∀ (i : Fin (d + 1)) (j : Fin (r + 1)),
      G.Adj (g i) (h j) ↔ (i.val = d ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = r)) :
    HasHole G := by
  let m := (d + 1) + (r + 1)
  let f : Fin m → V := fun k ↦
    if hk : k.val < d + 1 then g ⟨k.val, hk⟩ else h ⟨k.val - (d + 1), by omega⟩
  have hf_inj : Function.Injective f := fun a b heq ↦ by
    have := a.isLt; have := b.isLt
    dsimp only [f] at heq; split_ifs at heq with ha hb hb
    · exact Fin.ext (Fin.mk.inj (hg_inj heq))
    · exact (hdisj _ _ heq).elim
    · exact (hdisj _ _ heq.symm).elim
    · have hv : a.val - (d + 1) = b.val - (d + 1) := Fin.mk.inj (hh_inj heq)
      exact Fin.ext (by omega)
  have hf_lt {a b : Fin m} (hab : a.val < b.val) :
      G.Adj (f a) (f b) ↔ (cycleGraph m).Adj a b := by
    have := a.isLt; have := b.isLt
    rw [cycleGraph_adj_iff_of_lt (by omega) hab]; dsimp only [f]
    split_ifs with ha hb hb
    · rw [hg_adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab]; dsimp only; omega
    · rw [hcross ⟨a.val, ha⟩ ⟨b.val - (d + 1), by omega⟩]; dsimp only; omega
    · omega
    · rw [hh_adj ⟨a.val - (d + 1), by omega⟩ ⟨b.val - (d + 1), by omega⟩ (by dsimp only; omega)]
      dsimp only; omega
  refine hasHole_iff.mpr ⟨m, hm, ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩⟩
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact hf_lt hlt
  · rw [Fin.ext heq]; simp
  · rw [adj_comm, adj_comm (G := cycleGraph m)]; exact hf_lt hgt

private lemma hasHole_of_connector_one {G : SimpleGraph V} {d : ℕ} (hd : 3 ≤ d)
    (g : Fin (d + 1) → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1))
    {x₀ : V} (hx_disj : ∀ i, g i ≠ x₀)
    (hx_adj : ∀ i : Fin (d + 1), G.Adj (g i) x₀ ↔ i.val = d ∨ i.val = 0) :
    HasHole G :=
  hasHole_of_two_chordless_paths (r := 0) (by omega) g (fun _ ↦ x₀) hg_inj
    (fun i j _ ↦ Fin.ext (by omega)) hg_adj (fun i j h ↦ by omega)
    (fun i _ ↦ hx_disj i) (fun i j ↦ by
      have hj : j.val = 0 := by omega
      rw [hj, hx_adj]; simp)

private lemma hasHole_of_connector_two {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d)
    (g : Fin (d + 1) → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1))
    {x₀ x₁ : V} (h01 : G.Adj x₀ x₁) (hx_disj : ∀ i, g i ≠ x₀ ∧ g i ≠ x₁)
    (hx0 : ∀ i : Fin (d + 1), G.Adj (g i) x₀ ↔ i.val = d)
    (hx1 : ∀ i : Fin (d + 1), G.Adj (g i) x₁ ↔ i.val = 0) :
    HasHole G := by
  refine hasHole_of_two_chordless_paths (r := 1) (by omega) g ![x₀, x₁] hg_inj ?_ hg_adj ?_ ?_ ?_
  · intro i j heq; fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd heq (by first | exact h01.ne | exact h01.ne.symm)
  · intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact iff_of_true h01 (by decide)
  · intro i j; fin_cases j; exacts [(hx_disj i).1, (hx_disj i).2]
  · intro i j; fin_cases j <;> simp [hx0, hx1]

private lemma hasHole_of_connector_three {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d)
    (g : Fin (d + 1) → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1))
    {x₀ x₁ x₂ : V} (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h02 : ¬ G.Adj x₀ x₂) (hne02 : x₀ ≠ x₂)
    (hx_disj : ∀ i, g i ≠ x₀ ∧ g i ≠ x₁ ∧ g i ≠ x₂)
    (hx0 : ∀ i : Fin (d + 1), G.Adj (g i) x₀ ↔ i.val = d)
    (hx1 : ∀ i : Fin (d + 1), ¬ G.Adj (g i) x₁)
    (hx2 : ∀ i : Fin (d + 1), G.Adj (g i) x₂ ↔ i.val = 0) :
    HasHole G := by
  refine hasHole_of_two_chordless_paths (r := 2) (by omega) g ![x₀, x₁, x₂]
    hg_inj ?_ hg_adj ?_ ?_ ?_
  · intro i j heq; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd heq (by first
      | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
      | exact hne02 | exact hne02.symm)
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | exact absurd hij (by decide)
            | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)
  · intro i j; fin_cases j; exacts [(hx_disj i).1, (hx_disj i).2.1, (hx_disj i).2.2]
  · intro i j; fin_cases j <;> simp [hx0, hx1, hx2]

private lemma hasHole_of_connector_four {G : SimpleGraph V} {d : ℕ}
    (g : Fin (d + 1) → V) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1))
    {x₀ x₁ x₂ x₃ : V} (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h02 : ¬ G.Adj x₀ x₂) (h03 : ¬ G.Adj x₀ x₃) (h13 : ¬ G.Adj x₁ x₃)
    (hx_disj : ∀ i, g i ≠ x₀ ∧ g i ≠ x₁ ∧ g i ≠ x₂ ∧ g i ≠ x₃)
    (hx0 : ∀ i : Fin (d + 1), G.Adj (g i) x₀ ↔ i.val = d)
    (hx1 : ∀ i : Fin (d + 1), ¬ G.Adj (g i) x₁)
    (hx2 : ∀ i : Fin (d + 1), ¬ G.Adj (g i) x₂)
    (hx3 : ∀ i : Fin (d + 1), G.Adj (g i) x₃ ↔ i.val = 0) :
    HasHole G := by
  have hne02 : x₀ ≠ x₂ := fun h ↦ h03 (h ▸ h23)
  have hne03 : x₀ ≠ x₃ := fun h ↦ h02 (h ▸ h23.symm)
  have hne13 : x₁ ≠ x₃ := fun h ↦ h03 (h ▸ h01)
  refine hasHole_of_two_chordless_paths (r := 3) (by omega) g ![x₀, x₁, x₂, x₃]
    hg_inj ?_ hg_adj ?_ ?_ ?_
  · intro i j heq; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd heq (by first
      | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
      | exact h23.ne | exact h23.ne.symm | exact hne02 | exact hne02.symm
      | exact hne03 | exact hne03.symm | exact hne13 | exact hne13.symm)
  · intro i j hij; fin_cases i <;> fin_cases j <;> dsimp only <;>
      first | exact absurd hij (by decide)
            | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)
  · intro i j; fin_cases j
    exacts [(hx_disj i).1, (hx_disj i).2.1, (hx_disj i).2.2.1, (hx_disj i).2.2.2]
  · intro i j; fin_cases j <;> simp [hx0, hx1, hx2, hx3]

private lemma exists_shortest_connector_of_walk {G : SimpleGraph V} {C P₁ P₂ : Set V}
    (hex : ∃ (u v : V) (p : G.Walk u v), u ∈ P₁ ∧ v ∈ P₂ ∧ ∀ w ∈ p.support, w ∈ C) :
    ∃ (d : ℕ) (g : Fin (d + 1) → V),
      g 0 ∈ P₁ ∧ g (Fin.last d) ∈ P₂ ∧ (∀ i, g i ∈ C) ∧
      Function.Injective g ∧
      (∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1)) ∧
      (∀ i : Fin (d + 1), i.val ≠ 0 → g i ∉ P₁) ∧
      (∀ i : Fin (d + 1), i.val ≠ d → g i ∉ P₂) := by
  classical
  let Pred (n : ℕ) : Prop :=
    ∃ (u v : V) (p : G.Walk u v), u ∈ P₁ ∧ v ∈ P₂ ∧ p.length = n ∧ ∀ w ∈ p.support, w ∈ C
  obtain ⟨u₀, v₀, p₀, hu₀, hv₀, hp₀⟩ := hex
  have hPred : ∃ n, Pred n := ⟨p₀.length, u₀, v₀, p₀, hu₀, hv₀, rfl, hp₀⟩
  let d := Nat.find hPred
  obtain ⟨u, v, p, huP₁, hvP₂, hplen, hpsupp⟩ : Pred d := Nat.find_spec hPred
  have hmin {u' v' : V} (q : G.Walk u' v') (hu' : u' ∈ P₁) (hv' : v' ∈ P₂)
      (hq : ∀ w ∈ q.support, w ∈ C) : d ≤ q.length :=
    Nat.find_min' hPred ⟨u', v', q, hu', hv', rfl, hq⟩
  let g : Fin (d + 1) → V := fun i ↦ p.getVert i.val
  have hg0 : g 0 = u := p.getVert_zero
  have hgd : g (Fin.last d) = v := by simp [g, ← hplen]
  have hgsupp (i : Fin (d + 1)) : g i ∈ C := hpsupp _ (p.getVert_mem_support i.val)
  have htake_supp (k : ℕ) {w : V} (hw : w ∈ (p.take k).support) : w ∈ C :=
    hpsupp w ((p.isSubwalk_take k).support_subset hw)
  have hdrop_supp (k : ℕ) {w : V} (hw : w ∈ (p.drop k).support) : w ∈ C :=
    hpsupp w ((p.isSubwalk_drop k).support_subset hw)
  have hg_ne {i j : Fin (d + 1)} (hij : i.val < j.val) : g i ≠ g j := fun heq ↦ by
    let q : G.Walk u v := (p.take i.val).append ((p.drop j.val).copy heq.symm rfl)
    have hq_supp : ∀ w ∈ q.support, w ∈ C := fun w hw ↦ by
      rw [Walk.mem_support_append_iff] at hw
      exact hw.elim (htake_supp i.val) (fun h ↦ hdrop_supp j.val (by simpa using h))
    have hq_len : q.length < d := by
      simp only [q, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega
    exact absurd (hmin q huP₁ hvP₂ hq_supp) (by omega)
  refine ⟨d, g, hg0 ▸ huP₁, hgd ▸ hvP₂, hgsupp, fun i j heq ↦ ?_, fun i j hij ↦ ?_,
    fun i hi0 hiP₁ ↦ ?_, fun i hid hiP₂ ↦ ?_⟩
  · rcases lt_trichotomy i.val j.val with hlt | h | hgt
    exacts [(hg_ne hlt heq).elim, Fin.ext h, (hg_ne hgt heq.symm).elim]
  · refine ⟨fun hadj ↦ ?_, fun hsucc ↦ ?_⟩
    · by_contra hne1
      let q : G.Walk u v := (p.take i.val).append (Walk.cons hadj (p.drop j.val))
      have hq_supp : ∀ w ∈ q.support, w ∈ C := fun w hw ↦ by
        rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hw
        rcases hw with hw1 | rfl | hw2
        exacts [htake_supp i.val hw1, hgsupp i, hdrop_supp j.val hw2]
      have hq_len : q.length < d := by
        simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
        omega
      exact absurd (hmin q huP₁ hvP₂ hq_supp) (by omega)
    · change G.Adj (p.getVert i.val) (p.getVert j.val)
      rw [hsucc]; exact p.adj_getVert_succ (by omega)
  · have hq_len : (p.drop i.val).length < d := by rw [Walk.drop_length]; omega
    exact absurd (hmin (p.drop i.val) hiP₁ hvP₂ fun _ hw ↦ hdrop_supp i.val hw) (by omega)
  · have hq_len : (p.take i.val).length < d := by rw [Walk.take_length]; omega
    exact absurd (hmin (p.take i.val) huP₁ hiP₂ fun _ hw ↦ htake_supp i.val hw) (by omega)

private lemma exists_shortest_connector {G : SimpleGraph V} {C P₁ P₂ : Set V}
    (hconn : (G.induce C).Connected) (hP₁ : (P₁ ∩ C).Nonempty) (hP₂ : (P₂ ∩ C).Nonempty) :
    ∃ (d : ℕ) (g : Fin (d + 1) → V),
      g 0 ∈ P₁ ∧ g (Fin.last d) ∈ P₂ ∧ (∀ i, g i ∈ C) ∧
      Function.Injective g ∧
      (∀ i j : Fin (d + 1), i.val < j.val → (G.Adj (g i) (g j) ↔ j.val = i.val + 1)) ∧
      (∀ i : Fin (d + 1), i.val ≠ 0 → g i ∉ P₁) ∧
      (∀ i : Fin (d + 1), i.val ≠ d → g i ∉ P₂) := by
  obtain ⟨u, huP₁, huC⟩ := hP₁; obtain ⟨v, hvP₂, hvC⟩ := hP₂
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hconn.preconnected ⟨u, huC⟩ ⟨v, hvC⟩)
  exact exists_shortest_connector_of_walk ⟨u, v, p, huP₁, hvP₂, hp⟩

private lemma exists_adj_step_of_walk {α : Type*} {G' : SimpleGraph α} {P : α → Prop}
    {x y : α} (p : G'.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b : α, G'.Adj a b ∧ P a ∧ ¬ P b := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab _ ih =>
    by_cases hb : P b
    · exact ih hb hy
    · exact ⟨a, b, hab, hx, hb⟩

private lemma exists_compl_adj_distinguish {G : SimpleGraph V} {H : Set V}
    (hconn : (Gᶜ.induce H).Connected) {z u v : V} (hu : u ∈ H) (hv : v ∈ H)
    (hzu : G.Adj z u) (hzv : ¬ G.Adj z v) :
    ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ ¬ G.Adj h₁ h₂ ∧ G.Adj z h₁ ∧ ¬ G.Adj z h₂ := by
  obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨a, b, hab, hza, hzb⟩ := exists_adj_step_of_walk (P := fun x : H ↦ G.Adj z x.val) p hzu hzv
  exact ⟨a.val, a.property, b.val, b.property, hab.1, hab.2, hza, hzb⟩

private lemma connected_compl_induce_insert {G : SimpleGraph V} {A : Set V} {z a₀ : V}
    (hconn : (Gᶜ.induce A).Connected) (hzA : z ∉ A) (ha₀ : a₀ ∈ A) (hnadj : ¬ G.Adj z a₀) :
    (Gᶜ.induce (insert z A)).Connected := by
  have hadj_za : (Gᶜ.induce (insert z A)).Adj ⟨z, Set.mem_insert z A⟩
      ⟨a₀, Set.mem_insert_of_mem z ha₀⟩ := ⟨fun h : z = a₀ ↦ hzA (h ▸ ha₀), hnadj⟩
  let hom : Gᶜ.induce A →g Gᶜ.induce (insert z A) :=
    ⟨fun u ↦ ⟨u.val, Set.mem_insert_of_mem z u.property⟩, fun h ↦ h⟩
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨z, Set.mem_insert z A⟩⟩⟩
  suffices ∀ w : ↥(insert z A), (Gᶜ.induce (insert z A)).Reachable ⟨z, Set.mem_insert z A⟩ w from
    (this u).symm.trans (this v)
  rintro ⟨w, rfl | hwA⟩
  · exact .rfl
  · exact hadj_za.reachable.trans ((hconn.preconnected ⟨a₀, ha₀⟩ ⟨w, hwA⟩).map hom)

private lemma connected_compl_induce_union_insert {G : SimpleGraph V} {A B : Set V} {k₀ a₀ b₀ : V}
    (hA : (Gᶜ.induce A).Connected) (hB : (Gᶜ.induce B).Connected)
    (hkA : k₀ ∉ A) (hkB : k₀ ∉ B) (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (hna : ¬ G.Adj k₀ a₀) (hnb : ¬ G.Adj k₀ b₀) :
    (Gᶜ.induce (A ∪ B ∪ {k₀})).Connected := by
  let T : Set V := A ∪ B ∪ {k₀}
  have hkT : k₀ ∈ T := Or.inr rfl
  have hadjA : (Gᶜ.induce T).Adj ⟨k₀, hkT⟩ ⟨a₀, Or.inl (Or.inl ha₀)⟩ :=
    ⟨fun h : k₀ = a₀ ↦ hkA (h ▸ ha₀), hna⟩
  have hadjB : (Gᶜ.induce T).Adj ⟨k₀, hkT⟩ ⟨b₀, Or.inl (Or.inr hb₀)⟩ :=
    ⟨fun h : k₀ = b₀ ↦ hkB (h ▸ hb₀), hnb⟩
  let homA : Gᶜ.induce A →g Gᶜ.induce T := ⟨fun u ↦ ⟨u.val, Or.inl (Or.inl u.property)⟩, fun h ↦ h⟩
  let homB : Gᶜ.induce B →g Gᶜ.induce T := ⟨fun u ↦ ⟨u.val, Or.inl (Or.inr u.property)⟩, fun h ↦ h⟩
  rw [connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨k₀, hkT⟩⟩⟩
  suffices ∀ w : T, (Gᶜ.induce T).Reachable ⟨k₀, hkT⟩ w from (this u).symm.trans (this v)
  rintro ⟨w, (hwA | hwB) | rfl⟩
  · exact hadjA.reachable.trans ((hA.preconnected ⟨a₀, ha₀⟩ ⟨w, hwA⟩).map homA)
  · exact hadjB.reachable.trans ((hB.preconnected ⟨b₀, hb₀⟩ ⟨w, hwB⟩).map homB)
  · exact .rfl

private def compIn (G : SimpleGraph V) (X : Set V) (x₀ : V) (hx₀ : x₀ ∈ X) : Set V :=
  {z : V | ∃ hz : z ∈ X, (G.induce X).Reachable ⟨x₀, hx₀⟩ ⟨z, hz⟩}

private lemma mem_compIn_self {G : SimpleGraph V} {X : Set V} {x₀ : V} (hx₀ : x₀ ∈ X) :
    x₀ ∈ compIn G X x₀ hx₀ := ⟨hx₀, .rfl⟩

private lemma compIn_subset {G : SimpleGraph V} {X : Set V} {x₀ : V} (hx₀ : x₀ ∈ X) :
    compIn G X x₀ hx₀ ⊆ X := fun _ ⟨hz, _⟩ ↦ hz

private lemma connected_induce_compIn {G : SimpleGraph V} {X : Set V} {x₀ : V} (hx₀ : x₀ ∈ X) :
    (G.induce (compIn G X x₀ hx₀)).Connected := by
  rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨x₀, mem_compIn_self hx₀⟩⟩⟩
  obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hu.2.symm.trans hv.2)
  refine reachable_induce_iff.mpr ⟨p, fun w hw ↦ ⟨hp w hw, ?_⟩⟩
  have hmem : (⟨w, hp w hw⟩ : X) ∈ (p.induce X hp).support := by
    have h1 : w ∈ ((p.induce X hp).map (Embedding.induce X).toHom).support := by
      rwa [Walk.map_induce p hp]
    rw [Walk.support_map, List.mem_map] at h1
    obtain ⟨z, hz, rfl⟩ := h1; exact hz
  exact hu.2.trans (Walk.reachable_of_mem_support (p.induce X hp).start_mem_support hmem)

private lemma not_adj_of_mem_compIn_of_notMem {G : SimpleGraph V} {X : Set V} {x₀ : V}
    (hx₀ : x₀ ∈ X) {u v : V} (hu : u ∈ compIn G X x₀ hx₀) (hvX : v ∈ X)
    (hv : v ∉ compIn G X x₀ hx₀) : ¬ G.Adj u v :=
  fun hadj ↦ hv ⟨hvX, hu.2.trans (Adj.reachable (G := G.induce X) hadj)⟩

private def extN (G : SimpleGraph V) (K : Set V) : Set V :=
  {z : V | z ∉ K ∧ ∃ k ∈ K, G.Adj k z}

private def partU (G : SimpleGraph V) (A B : Set V) : Set V :=
  {z : V | z ∉ A ∪ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, G.Adj z b)}

private def partXA (G : SimpleGraph V) (A B : Set V) : Set V :=
  {z : V | z ∉ A ∪ B ∧ (∃ a ∈ A, G.Adj z a) ∧ (∃ a ∈ A, ¬ G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)}

private def partXB (G : SimpleGraph V) (A B : Set V) : Set V :=
  {z : V | z ∉ A ∪ B ∧ (∃ b ∈ B, G.Adj z b) ∧ (∃ b ∈ B, ¬ G.Adj z b) ∧ (∀ a ∈ A, ¬ G.Adj z a)}

private def partR (G : SimpleGraph V) (A B : Set V) : Set V :=
  {z : V | z ∉ A ∪ B ∧ (∀ a ∈ A, ¬ G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)}

private lemma maximal_pair_partition_and_no_walk [Finite V] {G : SimpleGraph V} (hG : IsHHDFree G)
    (hNoMod : ∀ H : Set V, G.IsModule H → H.Nontrivial → H ≠ Set.univ →
      ¬ (Gᶜ.induce H).Connected)
    {A B : Set V} (hA_nt : A.Nontrivial) (hB_nt : B.Nontrivial)
    (hA_conn : (Gᶜ.induce A).Connected) (hB_conn : (Gᶜ.induce B).Connected)
    (hAB : G.IsCompleteBetween A B)
    (hmax : ∀ A' B' : Set V, A'.Nontrivial → B'.Nontrivial →
      (Gᶜ.induce A').Connected → (Gᶜ.induce B').Connected →
      G.IsCompleteBetween A' B' → A'.ncard + B'.ncard ≤ A.ncard + B.ncard) :
    (∀ z : V, z ∉ A ∪ B →
      z ∈ partU G A B ∨ z ∈ partXA G A B ∨ z ∈ partXB G A B ∨ z ∈ partR G A B) ∧
    (partXA G A B).Nonempty ∧
    (∀ x ∈ partXA G A B, ∀ y ∈ partXB G A B, ∀ p : G.Walk x y,
      ¬ (∀ w ∈ p.support, w ∈ partXA G A B ∪ partXB G A B ∪ partR G A B)) := by
  have hHole : ¬ HasHole G := isHoleFree_iff_not_hasHole.mp hG.2.1
  have hdisjAB : Disjoint A B := hAB.disjoint
  have hpart (z : V) (hz : z ∉ A ∪ B) :
      z ∈ partU G A B ∨ z ∈ partXA G A B ∨ z ∈ partXB G A B ∨ z ∈ partR G A B := by
    have hzA : z ∉ A := fun h ↦ hz (Or.inl h)
    have hzB : z ∉ B := fun h ↦ hz (Or.inr h)
    have extA_bad (ha_nadj : ∃ a ∈ A, ¬ G.Adj z a) (hb_all : ∀ b ∈ B, G.Adj z b) : False := by
      obtain ⟨a₀, ha₀, hna₀⟩ := ha_nadj
      have hnt' : (insert z A).Nontrivial :=
        ⟨z, Set.mem_insert _ _, a₀, Set.mem_insert_of_mem _ ha₀, fun h ↦ hzA (h ▸ ha₀)⟩
      have hcomp' : G.IsCompleteBetween (insert z A) B := fun u hu b hb ↦
        (Set.mem_insert_iff.mp hu).elim (fun h ↦ h ▸ hb_all b hb) (fun huA ↦ hAB huA hb)
      have hle := hmax (insert z A) B hnt' hB_nt
        (connected_compl_induce_insert hA_conn hzA ha₀ hna₀) hB_conn hcomp'
      rw [Set.ncard_insert_of_notMem hzA A.toFinite] at hle; omega
    have extB_bad (ha_all : ∀ a ∈ A, G.Adj z a) (hb_nadj : ∃ b ∈ B, ¬ G.Adj z b) : False := by
      obtain ⟨b₀, hb₀, hnb₀⟩ := hb_nadj
      have hnt' : (insert z B).Nontrivial :=
        ⟨z, Set.mem_insert _ _, b₀, Set.mem_insert_of_mem _ hb₀, fun h ↦ hzB (h ▸ hb₀)⟩
      have hcomp' : G.IsCompleteBetween A (insert z B) := fun a ha v hv ↦
        (Set.mem_insert_iff.mp hv).elim (fun h ↦ h ▸ (ha_all a ha).symm) (fun hvB ↦ hAB ha hvB)
      have hle := hmax A (insert z B) hA_nt hnt' hA_conn
        (connected_compl_induce_insert hB_conn hzB hb₀ hnb₀) hcomp'
      rw [Set.ncard_insert_of_notMem hzB B.toFinite] at hle; omega
    by_cases ha_all : ∀ a ∈ A, G.Adj z a
    · by_cases hb_all : ∀ b ∈ B, G.Adj z b
      · exact Or.inl ⟨hz, ha_all, hb_all⟩
      · push Not at hb_all; exact (extB_bad ha_all hb_all).elim
    · push Not at ha_all
      by_cases ha_some : ∃ a ∈ A, G.Adj z a
      · have hb_none : ∀ b ∈ B, ¬ G.Adj z b := by
          by_contra hb_some; push Not at hb_some
          by_cases hb_all : ∀ b ∈ B, G.Adj z b
          · exact extA_bad ha_all hb_all
          · push Not at hb_all
            obtain ⟨uA, huA, hzuA⟩ := ha_some; obtain ⟨vA, hvA, hzvA⟩ := ha_all
            obtain ⟨a₁, ha₁, a₂, ha₂, _, ha12, hza₁, hza₂⟩ :=
              exists_compl_adj_distinguish hA_conn huA hvA hzuA hzvA
            obtain ⟨uB, huB, hzuB⟩ := hb_some; obtain ⟨vB, hvB, hzvB⟩ := hb_all
            obtain ⟨b₁, hb₁, b₂, hb₂, _, hb12, hzb₁, hzb₂⟩ :=
              exists_compl_adj_distinguish hB_conn huB hvB hzuB hzvB
            exact not_free_house hG hza₁ hzb₁ (hAB ha₁ hb₁) (hAB ha₁ hb₂) (hAB ha₂ hb₂).symm
              (hAB ha₂ hb₁) ha12 (fun h ↦ hb12 h.symm) hzb₂ hza₂
        exact Or.inr (Or.inl ⟨hz, ha_some, ha_all, hb_none⟩)
      · push Not at ha_some
        by_cases hb_some : ∃ b ∈ B, G.Adj z b
        · by_cases hb_all : ∀ b ∈ B, G.Adj z b
          · exact (extA_bad ⟨hA_nt.nonempty.some, hA_nt.nonempty.some_mem,
              ha_some _ hA_nt.nonempty.some_mem⟩ hb_all).elim
          · push Not at hb_all
            exact Or.inr (Or.inr (Or.inl ⟨hz, hb_some, hb_all, ha_some⟩))
        · push Not at hb_some
          exact Or.inr (Or.inr (Or.inr ⟨hz, ha_some, hb_some⟩))
  have hXA_ne : (partXA G A B).Nonempty := by
    by_contra hXA_emp; rw [Set.not_nonempty_iff_eq_empty] at hXA_emp
    have hA_univ : A ≠ Set.univ := fun hu ↦
      Set.disjoint_left.mp hdisjAB (hu ▸ Set.mem_univ hB_nt.nonempty.some) hB_nt.nonempty.some_mem
    refine hNoMod A (isModule_iff_forall_or_forall_not.mpr fun z hzA ↦ ?_) hA_nt hA_univ hA_conn
    by_cases hzB : z ∈ B
    · exact Or.inl fun a ha ↦ (hAB ha hzB).symm
    · rcases hpart z (fun h ↦ h.elim hzA hzB) with hzU | hzXA | hzXB | hzR
      · exact Or.inl hzU.2.1
      · rw [hXA_emp] at hzXA; exact hzXA.elim
      · exact Or.inr hzXB.2.2.2
      · exact Or.inr hzR.2.1
  have hno_edge {x y : V} (hx : x ∈ partXA G A B) (hy : y ∈ partXB G A B) : ¬ G.Adj x y := by
    intro hxy
    obtain ⟨uA, huA, hxuA⟩ := hx.2.1; obtain ⟨vA, hvA, hxvA⟩ := hx.2.2.1
    obtain ⟨a₁, ha₁, a₂, ha₂, _, ha12, hxa₁, hxa₂⟩ :=
      exists_compl_adj_distinguish hA_conn huA hvA hxuA hxvA
    obtain ⟨uB, huB, hyuB⟩ := hy.2.1; obtain ⟨vB, hvB, hyvB⟩ := hy.2.2.1
    obtain ⟨b₁, hb₁, b₂, hb₂, _, hb12, hyb₁, hyb₂⟩ :=
      exists_compl_adj_distinguish hB_conn huB hvB hyuB hyvB
    exact not_free_domino hG hxy hyb₁ (hAB ha₂ hb₁).symm (hAB ha₂ hb₂) (hAB ha₁ hb₂).symm
      hxa₁.symm (hAB ha₁ hb₁).symm (hx.2.2.2 b₁ hb₁) hxa₂ (hx.2.2.2 b₂ hb₂)
      (hy.2.2.2 a₂ ha₂) hyb₂ (hy.2.2.2 a₁ ha₁) hb12 (fun h ↦ ha12 h.symm)
  refine ⟨hpart, hXA_ne, fun x₀ hx₀ y₀ hy₀ p₀ hp₀ ↦ ?_⟩
  obtain ⟨d, g, hg0, hgd, hgsupp, hg_inj, hg_adj, hg_nXA, hg_nXB⟩ :=
    exists_shortest_connector_of_walk (C := partXA G A B ∪ partXB G A B ∪ partR G A B)
      ⟨x₀, y₀, p₀, hx₀, hy₀, hp₀⟩
  have hd_ge2 : 2 ≤ d := by
    rcases d with _ | _ | d
    · obtain ⟨b, hb, hgb⟩ := hgd.2.1; exact (hg0.2.2.2 b hb hgb).elim
    · exact (hno_edge hg0 hgd ((hg_adj 0 1 (by decide)).mpr rfl)).elim
    · omega
  have hg_int_R {i : Fin (d + 1)} (hi0 : i.val ≠ 0) (hid : i.val ≠ d) : g i ∈ partR G A B := by
    rcases hgsupp i with (hiXA | hiXB) | hiR
    exacts [(hg_nXA i hi0 hiXA).elim, (hg_nXB i hid hiXB).elim, hiR]
  obtain ⟨a₁, ha₁, hga₁⟩ := hg0.2.1; obtain ⟨b₁, hb₁, hgb₁⟩ := hgd.2.1
  have hg_notAB (i : Fin (d + 1)) : g i ∉ A ∪ B :=
    (hgsupp i).elim (fun h ↦ h.elim (·.1) (·.1)) (·.1)
  exact hHole <| hasHole_of_connector_two hd_ge2 g hg_inj hg_adj (hAB ha₁ hb₁).symm
    (fun i ↦ ⟨fun h ↦ hg_notAB i (Or.inr (h ▸ hb₁)), fun h ↦ hg_notAB i (Or.inl (h ▸ ha₁))⟩)
    (fun i ↦ ⟨fun hadj ↦ by
        by_contra hid
        by_cases hi0 : i.val = 0
        · exact hg0.2.2.2 b₁ hb₁ ((show i = 0 from Fin.ext hi0) ▸ hadj)
        · exact (hg_int_R hi0 hid).2.2 b₁ hb₁ hadj,
      fun hid ↦ (show i = Fin.last d from Fin.ext hid) ▸ hgb₁⟩)
    (fun i ↦ ⟨fun hadj ↦ by
        by_contra hi0
        by_cases hid : i.val = d
        · exact hgd.2.2.2 a₁ ha₁ ((show i = Fin.last d from Fin.ext hid) ▸ hadj)
        · exact (hg_int_R hi0 hid).2.1 a₁ ha₁ hadj,
      fun hi0 ↦ (show i = 0 from Fin.ext hi0) ▸ hga₁⟩)

private lemma no_distinguish_in_comp_of_compl_edge {G : SimpleGraph V} (hG : IsHHDFree G)
    {A B K₁ : Set V} {b₁ : V} (hb₁ : b₁ ∈ B) (hAB : G.IsCompleteBetween A B)
    (hK₁_sub : K₁ ⊆ partXA G A B ∪ partR G A B) (hK₁_conn : (G.induce K₁).Connected)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ A ∪ partU G A B) (hs₂ : s₂ ∈ A ∪ partU G A B)
    (hne_s : s₁ ≠ s₂) (hnadj_s : ¬ G.Adj s₁ s₂) (hs₂_ext : s₂ ∈ extN G K₁)
    {w : V} (hwK₁ : w ∈ K₁) (hws₁ : G.Adj w s₁) (hws₂ : ¬ G.Adj w s₂) : False := by
  have hHole : ¬ HasHole G := isHoleFree_iff_not_hasHole.mp hG.2.1
  have hb₁_AU {u : V} (hu : u ∈ A ∪ partU G A B) : G.Adj b₁ u :=
    hu.elim (fun huA ↦ (hAB huA hb₁).symm) (fun huU ↦ (huU.2.2 b₁ hb₁).symm)
  have hb₁_XAR {u : V} (hu : u ∈ partXA G A B ∪ partR G A B) : ¬ G.Adj b₁ u :=
    fun h ↦ hu.elim (fun huXA ↦ huXA.2.2.2 b₁ hb₁ h.symm) (fun huR ↦ huR.2.2 b₁ hb₁ h.symm)
  let P₁ : Set V := {k ∈ K₁ | G.Adj k s₁ ∧ ¬ G.Adj k s₂}
  let P₂ : Set V := {k ∈ K₁ | G.Adj k s₂}
  obtain ⟨k₂, hk₂K₁, hk₂s₂⟩ := hs₂_ext.2
  obtain ⟨L, g, hg0, hgL, hgK₁, hg_inj, hg_adj, hg_nP₁, hg_nP₂⟩ :=
    exists_shortest_connector hK₁_conn (P₁ := P₁) (P₂ := P₂)
      ⟨w, ⟨hwK₁, hws₁, hws₂⟩, hwK₁⟩ ⟨k₂, ⟨hk₂K₁, hk₂s₂⟩, hk₂K₁⟩
  have hL_pos : 1 ≤ L := by
    rcases L with _ | L
    · exact (hg0.2.2 hgL.2).elim
    · omega
  have hg_nadj_s₂ {i : Fin (L + 1)} (hiL : i.val ≠ L) : ¬ G.Adj (g i) s₂ :=
    fun hadj ↦ hg_nP₂ i hiL ⟨hgK₁ i, hadj⟩
  have hg_int_nadj_s₁ {i : Fin (L + 1)} (hi0 : i.val ≠ 0) (hiL : i.val ≠ L) : ¬ G.Adj (g i) s₁ :=
    fun hadj ↦ hg_nP₁ i hi0 ⟨hgK₁ i, hadj, hg_nadj_s₂ hiL⟩
  have hg_disj_AU {u : V} (hu : u ∈ A ∪ partU G A B) (i : Fin (L + 1)) : g i ≠ u := fun heq ↦ by
    rcases hK₁_sub (hgK₁ i) with hiXA | hiR <;> rcases hu with huA | huU
    · exact hiXA.1 (Or.inl (heq ▸ huA))
    · exact hiXA.2.2.2 b₁ hb₁ (heq ▸ huU.2.2 b₁ hb₁)
    · exact hiR.1 (Or.inl (heq ▸ huA))
    · exact hiR.2.2 b₁ hb₁ (heq ▸ huU.2.2 b₁ hb₁)
  have hg_ne_b₁ (i : Fin (L + 1)) : g i ≠ b₁ := fun heq ↦
    (hK₁_sub (hgK₁ i)).elim (fun h ↦ h.1 (Or.inr (heq ▸ hb₁))) (fun h ↦ h.1 (Or.inr (heq ▸ hb₁)))
  by_cases hgL_s₁ : G.Adj (g (Fin.last L)) s₁
  · rcases L with _ | _ | _ | L'
    · omega
    · exact not_free_house hG ((hg_adj 0 1 (by decide)).mpr rfl) hg0.2.1 hgL_s₁ hgL.2
        (hb₁_AU hs₂).symm (hb₁_AU hs₁) (fun h ↦ hb₁_XAR (hK₁_sub (hgK₁ 1)) h.symm)
        (fun h ↦ hnadj_s h.symm) hg0.2.2 (fun h ↦ hb₁_XAR (hK₁_sub (hgK₁ 0)) h.symm)
    · exact not_free_domino hG ((hg_adj 0 1 (by decide)).mpr rfl)
        ((hg_adj 1 2 (by decide)).mpr rfl) hgL.2 (hb₁_AU hs₂).symm (hb₁_AU hs₁) hg0.2.1.symm
        hgL_s₁ (fun h ↦ absurd ((hg_adj 0 2 (by decide)).mp h) (by decide)) hg0.2.2
        (fun h ↦ hb₁_XAR (hK₁_sub (hgK₁ 0)) h.symm) (hg_nadj_s₂ (i := 1) (by decide))
        (fun h ↦ hb₁_XAR (hK₁_sub (hgK₁ 1)) h.symm)
        (hg_int_nadj_s₁ (i := 1) (by decide) (by decide))
        (fun h ↦ hb₁_XAR (hK₁_sub (hgK₁ 2)) h.symm) (fun h ↦ hnadj_s h.symm)
    · exact hHole <| hasHole_of_connector_one (by omega) g hg_inj hg_adj (hg_disj_AU hs₁)
        (fun i ↦ ⟨fun hadj ↦ by
            by_contra hnot; push Not at hnot; exact hg_int_nadj_s₁ hnot.2 hnot.1 hadj,
          fun h ↦ h.elim (fun hL ↦ (show i = Fin.last _ from Fin.ext hL) ▸ hgL_s₁)
            (fun h0 ↦ (show i = 0 from Fin.ext h0) ▸ hg0.2.1)⟩)
  · exact hHole <| hasHole_of_connector_three hL_pos g hg_inj hg_adj
      (hb₁_AU hs₂).symm (hb₁_AU hs₁) (fun h ↦ hnadj_s h.symm) hne_s.symm
      (fun i ↦ ⟨hg_disj_AU hs₂ i, hg_ne_b₁ i, hg_disj_AU hs₁ i⟩)
      (fun i ↦ ⟨fun hadj ↦ by by_contra hiL; exact hg_nadj_s₂ hiL hadj,
        fun hiL ↦ (show i = Fin.last L from Fin.ext hiL) ▸ hgL.2⟩)
      (fun i h ↦ hb₁_XAR (hK₁_sub (hgK₁ i)) h.symm)
      (fun i ↦ ⟨fun hadj ↦ by
          by_contra hi0
          by_cases hiL : i.val = L
          · exact hgL_s₁ ((show i = Fin.last L from Fin.ext hiL) ▸ hadj)
          · exact hg_int_nadj_s₁ hi0 hiL hadj,
        fun hi0 ↦ (show i = 0 from Fin.ext hi0) ▸ hg0.2.1⟩)

private lemma ne_of_mem_XAR_of_mem_AU {G : SimpleGraph V} {A B : Set V} {b₁ u v : V}
    (hb₁ : b₁ ∈ B) (hx : u ∈ partXA G A B ∪ partR G A B) (hv : v ∈ A ∪ partU G A B) : u ≠ v := by
  intro heq; rcases hx with hxXA | hxR <;> rcases hv with hvA | hvU
  · exact hxXA.1 (Or.inl (heq ▸ hvA))
  · exact hxXA.2.2.2 b₁ hb₁ (heq ▸ hvU.2.2 b₁ hb₁)
  · exact hxR.1 (Or.inl (heq ▸ hvA))
  · exact hxR.2.2 b₁ hb₁ (heq ▸ hvU.2.2 b₁ hb₁)

private lemma not_sub_A_of_nontrivial_coComp_boundary [Finite V] {G : SimpleGraph V}
    (hG : IsHHDFree G)
    (hNoMod : ∀ H : Set V, G.IsModule H → H.Nontrivial → H ≠ Set.univ →
      ¬ (Gᶜ.induce H).Connected)
    {A B : Set V} (hAB : G.IsCompleteBetween A B)
    (hpart : ∀ z : V, z ∉ A ∪ B →
      z ∈ partU G A B ∨ z ∈ partXA G A B ∨ z ∈ partXB G A B ∨ z ∈ partR G A B)
    (hext_sub : ∀ {x : V} (hx : x ∈ partXA G A B),
      extN G (compIn G (partXA G A B ∪ partR G A B) x (Or.inl hx)) ⊆ A ∪ partU G A B)
    {x₀ b₁ k₀ : V} (hx₀ : x₀ ∈ partXA G A B) (hb₁ : b₁ ∈ B)
    (hS_min : ∀ {w : V} (hw : w ∈ partXA G A B),
      (extN G (compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀))).ncard ≤
        (extN G (compIn G (partXA G A B ∪ partR G A B) w (Or.inl hw))).ncard)
    {H : Set V} (hH_sub_S : H ⊆ extN G (compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀)))
    (hH_nt : H.Nontrivial) (hH_conn : (Gᶜ.induce H).Connected)
    (hH_comp_Sdiff : G.IsCompleteBetween H
      (extN G (compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀)) \ H))
    (hk₀K : k₀ ∈ compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀))
    (hk₀_H : ∀ {h : V}, h ∈ H → G.Adj k₀ h)
    (hH_sub_A : H ⊆ A) : False := by
  let K := compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀)
  let S := extN G K
  have hHole : ¬ HasHole G := isHoleFree_iff_not_hasHole.mp hG.2.1
  have hK_sub : K ⊆ partXA G A B ∪ partR G A B := compIn_subset (Or.inl hx₀)
  have hK_conn : (G.induce K).Connected := connected_induce_compIn (Or.inl hx₀)
  have hb₁_AU {u : V} (hu : u ∈ A ∪ partU G A B) : G.Adj b₁ u :=
    hu.elim (fun huA ↦ (hAB huA hb₁).symm) (fun huU ↦ (huU.2.2 b₁ hb₁).symm)
  have hb₁_XAR {u : V} (hu : u ∈ partXA G A B ∪ partR G A B) : ¬ G.Adj b₁ u :=
    fun h ↦ hu.elim (fun huXA ↦ huXA.2.2.2 b₁ hb₁ h.symm) (fun huR ↦ huR.2.2 b₁ hb₁ h.symm)
  have hH_univ : H ≠ Set.univ := fun hu ↦
    Set.disjoint_left.mp hAB.disjoint (hH_sub_A (hu ▸ Set.mem_univ b₁)) hb₁
  have hnotModH : ¬ G.IsModule H := fun hmod ↦ hNoMod H hmod hH_nt hH_univ hH_conn
  rw [isModule_iff_forall_or_forall_not] at hnotModH; push Not at hnotModH
  obtain ⟨w, hw_notH, ⟨vH, hvH, hwvH⟩, ⟨uH, huH, hwuH⟩⟩ := hnotModH
  obtain ⟨s₁, hs₁H, s₂, hs₂H, hne_s, hnadj_s, hws₁, hws₂⟩ :=
    exists_compl_adj_distinguish hH_conn huH hvH hwuH hwvH
  have hs₁S : s₁ ∈ S := hH_sub_S hs₁H; have hs₂S : s₂ ∈ S := hH_sub_S hs₂H
  have hw_notK : w ∉ K := fun hwK ↦ no_distinguish_in_comp_of_compl_edge hG hb₁ hAB hK_sub hK_conn
    (Or.inl (hH_sub_A hs₁H)) (Or.inl (hH_sub_A hs₂H)) hne_s hnadj_s hs₂S hwK hws₁ hws₂
  have hw_notS : w ∉ S := fun hwS ↦ hws₂ (hH_comp_Sdiff hs₂H ⟨hwS, hw_notH⟩).symm
  have hw_XA : w ∈ partXA G A B := by
    by_cases hwAB : w ∈ A ∪ B
    · rcases hwAB with hwA | hwB
      · exact (not_free_house hG hws₁ (hAB hwA hb₁) (hAB (hH_sub_A hs₁H) hb₁)
          (hk₀_H hs₁H).symm (hk₀_H hs₂H) (hAB (hH_sub_A hs₂H) hb₁) hnadj_s
          (fun h ↦ hb₁_XAR (hK_sub hk₀K) h.symm)
          (fun h ↦ hw_notS ⟨hw_notK, k₀, hk₀K, h.symm⟩) hws₂).elim
      · exact (hws₂ (hAB (hH_sub_A hs₂H) hwB).symm).elim
    · rcases hpart w hwAB with hwU | hwXA | hwXB | hwR
      · exact (not_free_house hG hws₁ (hwU.2.2 b₁ hb₁) (hAB (hH_sub_A hs₁H) hb₁)
          (hk₀_H hs₁H).symm (hk₀_H hs₂H) (hAB (hH_sub_A hs₂H) hb₁) hnadj_s
          (fun h ↦ hb₁_XAR (hK_sub hk₀K) h.symm)
          (fun h ↦ hw_notS ⟨hw_notK, k₀, hk₀K, h.symm⟩) hws₂).elim
      · exact hwXA
      · exact (hwXB.2.2.2 s₁ (hH_sub_A hs₁H) hws₁).elim
      · exact (hwR.2.1 s₁ (hH_sub_A hs₁H) hws₁).elim
  let K' : Set V := compIn G (partXA G A B ∪ partR G A B) w (Or.inl hw_XA)
  let S' : Set V := extN G K'
  have hK'_sub : K' ⊆ partXA G A B ∪ partR G A B := compIn_subset (Or.inl hw_XA)
  have hK'_conn : (G.induce K').Connected := connected_induce_compIn (Or.inl hw_XA)
  have hwK' : w ∈ K' := mem_compIn_self (Or.inl hw_XA)
  have hs₂_notS' : s₂ ∉ S' := fun hs₂S' ↦
    no_distinguish_in_comp_of_compl_edge hG hb₁ hAB hK'_sub hK'_conn
      (Or.inl (hH_sub_A hs₁H)) (Or.inl (hH_sub_A hs₂H)) hne_s hnadj_s hs₂S' hwK' hws₁ hws₂
  have hex_t : ∃ t ∈ S', t ∉ S := by
    by_contra hsub; push Not at hsub
    exact absurd (Set.ncard_lt_ncard ⟨hsub, fun hSS' ↦ hs₂_notS' (hSS' hs₂S)⟩ S.toFinite)
      (not_lt_of_ge (hS_min hw_XA))
  obtain ⟨t, htS', ht_notS⟩ := hex_t
  have ht_AU : t ∈ A ∪ partU G A B := hext_sub hw_XA htS'
  have ht_ne_s₁ : t ≠ s₁ := fun h ↦ ht_notS (h ▸ hs₁S)
  have hk₀_not_t : ¬ G.Adj k₀ t := fun hadj ↦
    ht_notS ⟨fun htK ↦ ne_of_mem_XAR_of_mem_AU hb₁ (hK_sub htK) ht_AU rfl, k₀, hk₀K, hadj⟩
  have hK'_disj_K {u : V} (huK' : u ∈ K') : u ∉ K ∧ ¬ G.Adj u k₀ :=
    have hu_notK : u ∉ K := fun huK ↦ hw_notK ⟨Or.inl hw_XA, huK.2.trans huK'.2.symm⟩
    ⟨hu_notK, fun hadj ↦ not_adj_of_mem_compIn_of_notMem (Or.inl hx₀) hk₀K (hK'_sub huK')
      hu_notK hadj.symm⟩
  obtain ⟨kt, hktK', hktt⟩ := htS'.2
  obtain ⟨d, g, hg0, hgd, hgK', hg_inj, hg_adj, hg_ns₁, hg_nt⟩ :=
    exists_shortest_connector hK'_conn (P₁ := ({u ∈ K' | G.Adj u s₁} : Set V))
      (P₂ := ({u ∈ K' | G.Adj u t} : Set V)) ⟨w, ⟨hwK', hws₁⟩, hwK'⟩ ⟨kt, ⟨hktK', hktt⟩, hktK'⟩
  have hg_nadj_s₂ (i : Fin (d + 1)) : ¬ G.Adj (g i) s₂ := fun hadj ↦
    hs₂_notS' ⟨fun hs₂K' ↦ ne_of_mem_XAR_of_mem_AU hb₁ (hK'_sub hs₂K')
      (Or.inl (hH_sub_A hs₂H)) rfl, g i, hgK' i, hadj⟩
  have hg_nadj_k₀ (i : Fin (d + 1)) : ¬ G.Adj (g i) k₀ := (hK'_disj_K (hgK' i)).2
  have hg_ne_k₀ (i : Fin (d + 1)) : g i ≠ k₀ := fun h ↦ (hK'_disj_K (hgK' i)).1 (h ▸ hk₀K)
  have hg_ne_AU {u : V} (hu : u ∈ A ∪ partU G A B) (i : Fin (d + 1)) : g i ≠ u :=
    ne_of_mem_XAR_of_mem_AU hb₁ (hK'_sub (hgK' i)) hu
  have hg_ne_b₁ (i : Fin (d + 1)) : g i ≠ b₁ := fun heq ↦
    (hK'_sub (hgK' i)).elim (fun h ↦ h.1 (Or.inr (heq ▸ hb₁))) (fun h ↦ h.1 (Or.inr (heq ▸ hb₁)))
  have hg_iff_s₁ (i : Fin (d + 1)) : G.Adj (g i) s₁ ↔ i.val = 0 :=
    ⟨fun hadj ↦ by by_contra hi0; exact hg_ns₁ i hi0 ⟨hgK' i, hadj⟩,
      fun hi0 ↦ (show i = 0 from Fin.ext hi0) ▸ hg0.2⟩
  have hg_iff_t (i : Fin (d + 1)) : G.Adj (g i) t ↔ i.val = d :=
    ⟨fun hadj ↦ by by_contra hid; exact hg_nt i hid ⟨hgK' i, hadj⟩,
      fun hid ↦ (show i = Fin.last d from Fin.ext hid) ▸ hgd.2⟩
  by_cases hs₁t : G.Adj s₁ t <;> by_cases hs₂t : G.Adj s₂ t
  · rcases d with _ | _ | d'
    · exact not_free_house hG hg0.2 hgd.2 hs₁t (hk₀_H hs₁H).symm (hk₀_H hs₂H) hs₂t
        hnadj_s hk₀_not_t (hg_nadj_k₀ 0) (hg_nadj_s₂ 0)
    · exact not_free_domino hG ((hg_adj 0 1 (by decide)).mpr rfl) hgd.2 hs₂t.symm
        (hk₀_H hs₂H).symm (hk₀_H hs₁H) hg0.2.symm hs₁t.symm
        (fun h ↦ absurd ((hg_iff_t 0).mp h) (by decide)) (hg_nadj_s₂ 0) (hg_nadj_k₀ 0)
        (hg_nadj_s₂ 1) (hg_nadj_k₀ 1) (fun h ↦ absurd ((hg_iff_s₁ 1).mp h) (by decide))
        (fun h ↦ hk₀_not_t h.symm) (fun h ↦ hnadj_s h.symm)
    · exact hHole <| hasHole_of_connector_two (by omega) g hg_inj hg_adj hs₁t.symm
        (fun i ↦ ⟨hg_ne_AU ht_AU i, hg_ne_AU (Or.inl (hH_sub_A hs₁H)) i⟩) hg_iff_t hg_iff_s₁
  · exact not_free_house hG hs₁t.symm (hb₁_AU ht_AU).symm (hb₁_AU (Or.inl (hH_sub_A hs₁H))).symm
      (hk₀_H hs₁H).symm (hk₀_H hs₂H) (hb₁_AU (Or.inl (hH_sub_A hs₂H))).symm hnadj_s
      (fun h ↦ hb₁_XAR (hK_sub hk₀K) h.symm) (fun h ↦ hk₀_not_t h.symm) (fun h ↦ hs₂t h.symm)
  · exact hHole <| hasHole_of_connector_four g hg_inj hg_adj hs₂t.symm (hk₀_H hs₂H).symm
      (hk₀_H hs₁H) (fun h ↦ hk₀_not_t h.symm) (fun h ↦ hs₁t h.symm) (fun h ↦ hnadj_s h.symm)
      (fun i ↦ ⟨hg_ne_AU ht_AU i, hg_ne_AU (Or.inl (hH_sub_A hs₂H)) i, hg_ne_k₀ i,
        hg_ne_AU (Or.inl (hH_sub_A hs₁H)) i⟩)
      hg_iff_t hg_nadj_s₂ hg_nadj_k₀ hg_iff_s₁
  · rcases d with _ | d'
    · exact not_free_domino hG (hk₀_H hs₂H) (hb₁_AU (Or.inl (hH_sub_A hs₂H))).symm
        (hb₁_AU ht_AU) hgd.2.symm hg0.2 (hk₀_H hs₁H).symm
        (hb₁_AU (Or.inl (hH_sub_A hs₁H))) (fun h ↦ hb₁_XAR (hK_sub hk₀K) h.symm) hk₀_not_t
        (fun h ↦ hg_nadj_k₀ 0 h.symm) hs₂t (fun h ↦ hg_nadj_s₂ 0 h.symm)
        (fun h ↦ hnadj_s h.symm) (hb₁_XAR (hK'_sub (hgK' 0))) (fun h ↦ hs₁t h.symm)
    · exact hHole <| hasHole_of_connector_three (by omega) g hg_inj hg_adj
        (hb₁_AU ht_AU).symm (hb₁_AU (Or.inl (hH_sub_A hs₁H))) (fun h ↦ hs₁t h.symm) ht_ne_s₁
        (fun i ↦ ⟨hg_ne_AU ht_AU i, hg_ne_b₁ i, hg_ne_AU (Or.inl (hH_sub_A hs₁H)) i⟩)
        hg_iff_t (fun i h ↦ hb₁_XAR (hK'_sub (hgK' i)) h.symm) hg_iff_s₁

/-- Maximal complete-bipartite co-connected pair boundary-clique theorem: in a finite HHD-free
graph without nontrivial proper co-connected modules, if `(A, B)` maximizes `A.ncard + B.ncard`
among pairs of nontrivial `Gᶜ`-connected sets with `G.IsCompleteBetween A B`, then no walk in
`X_A ∪ X_B ∪ R` connects `X_A` to `X_B`, and choosing a connected component `K` of
`G.induce (X_A ∪ R)` meeting `X_A` that minimizes the cardinality of its external neighborhood
yields a clique boundary inside `A ∪ U`. -/
theorem IsHHDFree.exists_isClique_boundary_of_maximal_coConnected_pair
    [Finite V] {G : SimpleGraph V} (hG : IsHHDFree G)
    (hNoMod : ∀ H : Set V, G.IsModule H → H.Nontrivial → H ≠ Set.univ →
      ¬ (Gᶜ.induce H).Connected)
    {A B : Set V} (hA_nt : A.Nontrivial) (hB_nt : B.Nontrivial)
    (hA_conn : (Gᶜ.induce A).Connected) (hB_conn : (Gᶜ.induce B).Connected)
    (hAB : G.IsCompleteBetween A B)
    (hmax : ∀ A' B' : Set V, A'.Nontrivial → B'.Nontrivial →
      (Gᶜ.induce A').Connected → (Gᶜ.induce B').Connected →
      G.IsCompleteBetween A' B' → A'.ncard + B'.ncard ≤ A.ncard + B.ncard) :
    let U := {z : V | z ∉ A ∪ B ∧ (∀ a ∈ A, G.Adj z a) ∧ (∀ b ∈ B, G.Adj z b)}
    let XA := {z : V | z ∉ A ∪ B ∧ (∃ a ∈ A, G.Adj z a) ∧ (∃ a ∈ A, ¬ G.Adj z a) ∧
      (∀ b ∈ B, ¬ G.Adj z b)}
    let XB := {z : V | z ∉ A ∪ B ∧ (∃ b ∈ B, G.Adj z b) ∧ (∃ b ∈ B, ¬ G.Adj z b) ∧
      (∀ a ∈ A, ¬ G.Adj z a)}
    let R := {z : V | z ∉ A ∪ B ∧ (∀ a ∈ A, ¬ G.Adj z a) ∧ (∀ b ∈ B, ¬ G.Adj z b)}
    (∀ x ∈ XA, ∀ y ∈ XB, ∀ p : G.Walk x y, ¬ (∀ w ∈ p.support, w ∈ XA ∪ XB ∪ R)) ∧
    ∃ K : Set V, K ⊆ XA ∪ R ∧ (K ∩ XA).Nonempty ∧ (G.induce K).Connected ∧
      {z : V | z ∉ K ∧ ∃ k ∈ K, G.Adj k z} ⊆ A ∪ U ∧
      G.IsClique {z : V | z ∉ K ∧ ∃ k ∈ K, G.Adj k z} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  change (∀ x ∈ partXA G A B, ∀ y ∈ partXB G A B, ∀ p : G.Walk x y,
      ¬ (∀ w ∈ p.support, w ∈ partXA G A B ∪ partXB G A B ∪ partR G A B)) ∧
    ∃ K : Set V, K ⊆ partXA G A B ∪ partR G A B ∧ (K ∩ partXA G A B).Nonempty ∧
      (G.induce K).Connected ∧ extN G K ⊆ A ∪ partU G A B ∧ G.IsClique (extN G K)
  have hdisjAB : Disjoint A B := hAB.disjoint
  obtain ⟨hpart, hXA_ne, hno_walk⟩ :=
    maximal_pair_partition_and_no_walk hG hNoMod hA_nt hB_nt hA_conn hB_conn hAB hmax
  refine ⟨hno_walk, ?_⟩
  have hext_sub {x : V} (hx : x ∈ partXA G A B) :
      extN G (compIn G (partXA G A B ∪ partR G A B) x (Or.inl hx)) ⊆ A ∪ partU G A B := by
    intro z ⟨hz_notK, k, hk, hkz⟩
    by_cases hzAB : z ∈ A ∪ B
    · exact hzAB.elim Or.inl fun hzB ↦
        (hk.1.elim (fun h ↦ h.2.2.2 z hzB hkz) (fun h ↦ h.2.2 z hzB hkz)).elim
    · rcases hpart z hzAB with hzU | hzXA | hzXB | hzR
      · exact Or.inr hzU
      · exact (not_adj_of_mem_compIn_of_notMem (Or.inl hx) hk (Or.inl hzXA) hz_notK hkz).elim
      · obtain ⟨p, hp⟩ := reachable_induce_iff.mp hk.2
        refine (hno_walk x hx z hzXB (p.append (Walk.cons hkz .nil)) fun w hw ↦ ?_).elim
        rw [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_nil] at hw
        rcases hw with hw1 | hw2
        · exact (hp w hw1).elim (Or.inl ∘ Or.inl) Or.inr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
          exact hw2.elim (fun h ↦ h ▸ hk.1.elim (Or.inl ∘ Or.inl) Or.inr)
            (fun h ↦ h ▸ Or.inl (Or.inr hzXB))
      · exact (not_adj_of_mem_compIn_of_notMem (Or.inl hx) hk (Or.inr hzR) hz_notK hkz).elim
  obtain ⟨x₀, hx₀_fin, hx₀_min⟩ := (partXA G A B).toFinset.exists_min_image
    (fun x ↦ if hx : x ∈ partXA G A B then
      (extN G (compIn G (partXA G A B ∪ partR G A B) x (Or.inl hx))).ncard else 0)
    (Set.toFinset_nonempty.mpr hXA_ne)
  have hx₀ : x₀ ∈ partXA G A B := Set.mem_toFinset.mp hx₀_fin
  let K : Set V := compIn G (partXA G A B ∪ partR G A B) x₀ (Or.inl hx₀)
  let S : Set V := extN G K
  have hK_sub : K ⊆ partXA G A B ∪ partR G A B := compIn_subset (Or.inl hx₀)
  have hK_conn : (G.induce K).Connected := connected_induce_compIn (Or.inl hx₀)
  have hS_sub : S ⊆ A ∪ partU G A B := hext_sub hx₀
  have hS_min {w : V} (hw : w ∈ partXA G A B) :
      S.ncard ≤ (extN G (compIn G (partXA G A B ∪ partR G A B) w (Or.inl hw))).ncard := by
    simpa [S, K, hx₀, hw] using hx₀_min w (Set.mem_toFinset.mpr hw)
  refine ⟨K, hK_sub, ⟨x₀, mem_compIn_self (Or.inl hx₀), hx₀⟩, hK_conn, hS_sub, ?_⟩
  obtain ⟨b₁, hb₁⟩ := hB_nt.nonempty
  have hb₁_XAR {u : V} (hu : u ∈ partXA G A B ∪ partR G A B) : ¬ G.Adj b₁ u :=
    fun h ↦ hu.elim (fun huXA ↦ huXA.2.2.2 b₁ hb₁ h.symm) (fun huR ↦ huR.2.2 b₁ hb₁ h.symm)
  intro u₀ hu₀ v₀ hv₀ huv₀; by_contra hnadj_uv₀
  let H : Set V := compIn Gᶜ S u₀ hu₀
  have hH_sub_S : H ⊆ S := compIn_subset hu₀
  have hH_conn : (Gᶜ.induce H).Connected := connected_induce_compIn hu₀
  have hu₀H : u₀ ∈ H := mem_compIn_self hu₀
  have hv₀H : v₀ ∈ H := ⟨hv₀, Adj.reachable (G := Gᶜ.induce S) (by exact ⟨huv₀, hnadj_uv₀⟩)⟩
  have hH_nt : H.Nontrivial := ⟨u₀, hu₀H, v₀, hv₀H, huv₀⟩
  have hH_comp_Sdiff : G.IsCompleteBetween H (S \ H) := fun h hh s hs ↦ by
    by_contra hnadj
    exact not_adj_of_mem_compIn_of_notMem (G := Gᶜ) hu₀ hh hs.1 hs.2
      ⟨fun heq ↦ hs.2 (heq ▸ hh), hnadj⟩
  have hH_A_or_U : H ⊆ A ∨ H ⊆ partU G A B := by
    have walk_in_A {x y : S} (p : (Gᶜ.induce S).Walk x y) : x.val ∈ A → y.val ∈ A := by
      induction p with
      | nil => exact id
      | @cons a b _ hab _ ih =>
        exact fun haA ↦ ih ((hS_sub b.property).resolve_right fun hbU ↦ hab.2
            (hbU.2.1 a.val haA).symm)
    rcases hS_sub hu₀ with hu₀A | hu₀U
    · exact Or.inl fun s ⟨_, hr⟩ ↦ by obtain ⟨p⟩ := hr; exact walk_in_A p hu₀A
    · refine Or.inr fun s ⟨hsS, hr⟩ ↦ (hS_sub hsS).resolve_left fun hsA ↦ ?_
      obtain ⟨p⟩ := hr.symm; exact hu₀U.1 (Or.inl (walk_in_A p hsA))
  obtain ⟨k₀, hk₀K, hk₀u₀⟩ := hu₀.2
  have hk₀_H {h : V} (hh : h ∈ H) : G.Adj k₀ h := by
    by_contra hnadj
    obtain ⟨s₁, hs₁, s₂, hs₂, hne_s, hnadj_s, hks₁, hks₂⟩ :=
      exists_compl_adj_distinguish hH_conn hu₀H hh hk₀u₀ hnadj
    exact no_distinguish_in_comp_of_compl_edge hG hb₁ hAB hK_sub hK_conn
      (hS_sub (hH_sub_S hs₁)) (hS_sub (hH_sub_S hs₂)) hne_s hnadj_s (hH_sub_S hs₂) hk₀K hks₁ hks₂
  rcases hH_A_or_U with hH_sub_A | hH_sub_U
  · exact not_sub_A_of_nontrivial_coComp_boundary hG hNoMod hAB hpart hext_sub hx₀ hb₁ hS_min
      hH_sub_S hH_nt hH_conn hH_comp_Sdiff hk₀K hk₀_H hH_sub_A
  · obtain ⟨a₀, ha₀, hka₀⟩ : ∃ a ∈ A, ¬ G.Adj k₀ a :=
      (hK_sub hk₀K).elim (·.2.2.1) fun hkR ↦
        ⟨hA_nt.nonempty.some, hA_nt.nonempty.some_mem, hkR.2.1 _ hA_nt.nonempty.some_mem⟩
    have hk₀_notAB : k₀ ∉ A ∪ B := (hK_sub hk₀K).elim (·.1) (·.1)
    let A' : Set V := A ∪ B ∪ {k₀}
    have hA'_nt : A'.Nontrivial := hA_nt.mono (Set.subset_union_left.trans Set.subset_union_left)
    have hA'_conn : (Gᶜ.induce A').Connected := connected_compl_induce_union_insert hA_conn hB_conn
      (fun h ↦ hk₀_notAB (Or.inl h)) (fun h ↦ hk₀_notAB (Or.inr h)) ha₀ hb₁ hka₀
      (fun h ↦ hb₁_XAR (hK_sub hk₀K) h.symm)
    have hA'H : G.IsCompleteBetween A' H := fun u hu h hh ↦ by
      rcases hu with (huA | huB) | rfl
      exacts [((hH_sub_U hh).2.1 u huA).symm, ((hH_sub_U hh).2.2 u huB).symm, hk₀_H hh]
    have hcardA' : A'.ncard = A.ncard + B.ncard + 1 := by
      dsimp only [A']
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hk₀_notAB (A ∪ B).toFinite,
        Set.ncard_union_eq hdisjAB A.toFinite B.toFinite]
    have hcardH : 2 ≤ H.ncard := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hH_nt
      exact Set.ncard_pair hxy ▸ Set.ncard_le_ncard (Set.pair_subset hx hy) H.toFinite
    have hle := hmax A' H hA'_nt hH_nt hA'_conn hH_conn hA'H; omega

/-! ### 3. The Hoàng–Khouzam Theorem (1988) -/

private lemma connected_compl_induce_image {G : SimpleGraph V} {W : Set V} {M : Set W}
    (hconn : ((G.induce W)ᶜ.induce M).Connected) :
    (Gᶜ.induce (Subtype.val '' M)).Connected := by
  let e : M ≃ ↥(Subtype.val '' M) := Equiv.Set.image Subtype.val M Subtype.val_injective
  let iso : (G.induce W)ᶜ.induce M ≃g Gᶜ.induce (Subtype.val '' M) :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [e, compl_adj, Subtype.coe_inj] }
  exact iso.connected_iff.mp hconn

private lemma not_connected_compl_of_isClique {G : SimpleGraph V} {M₀ : Set V}
    (hcl : G.IsClique M₀) (hnt : M₀.Nontrivial) : ¬ (Gᶜ.induce M₀).Connected := fun hconn ↦ by
  obtain ⟨u, hu, v, hv, huv⟩ := hnt
  obtain ⟨p⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ => exact hadj.2 (hcl hu w.property hadj.1)

private lemma exists_compl_neighbor_of_connected {G : SimpleGraph V} {M₀ : Set V}
    (hconn : (Gᶜ.induce M₀).Connected) (hnt : M₀.Nontrivial) {b₁ : V} (hb₁ : b₁ ∈ M₀) :
    ∃ m₁ ∈ M₀, m₁ ≠ b₁ ∧ ¬ G.Adj b₁ m₁ := by
  obtain ⟨y, hy, hyb⟩ := hnt.exists_ne b₁
  obtain ⟨p⟩ := hconn.preconnected ⟨b₁, hb₁⟩ ⟨y, hy⟩
  cases p with
  | nil => exact (hyb rfl).elim
  | @cons _ w _ hadj _ => exact ⟨w.val, w.property, Ne.symm hadj.1, hadj.2⟩

private lemma exists_edge_across_of_connected {G : SimpleGraph V} {K M₀ : Set V}
    (hconn : (G.induce K).Connected) {u v : V} (huK : u ∈ K) (huM : u ∈ M₀)
    (hvK : v ∈ K) (hvM : v ∉ M₀) :
    ∃ k₁ ∈ K ∩ M₀, ∃ k₂ ∈ K \ M₀, G.Adj k₂ k₁ := by
  obtain ⟨p⟩ := hconn.preconnected ⟨u, huK⟩ ⟨v, hvK⟩
  obtain ⟨a, b, hab, haM, hbM⟩ := exists_adj_step_of_walk (P := fun x : K ↦ x.val ∈ M₀) p huM hvM
  exact ⟨a.val, ⟨a.property, haM⟩, b.val, ⟨b.property, hbM⟩, hab.symm⟩

private lemma no_coConnected_module_induce_union {G : SimpleGraph V}
    (hNoMod : ∀ H : Set V, G.IsModule H → H.Nontrivial → H ≠ Set.univ →
      ¬ (Gᶜ.induce H).Connected)
    {K B : Set V} {b₁ : V} (hK_conn : (G.induce K).Connected) (hb₁ : b₁ ∈ B) (hb₁_notK : b₁ ∉ K)
    (hanti_KB : ∀ k ∈ K, ∀ b ∈ B, ¬ G.Adj k b)
    (hS_cl : G.IsClique (extN G K))
    (hB_comp_S : ∀ b ∈ B, ∀ s ∈ extN G K, G.Adj b s)
    {M : Set ↥(K ∪ (extN G K \ {s ∈ extN G K | ∀ k ∈ K, G.Adj k s}) ∪ {b₁})}
    (hM_mod : (G.induce (K ∪ (extN G K \ {s ∈ extN G K | ∀ k ∈ K, G.Adj k s}) ∪ {b₁})).IsModule M)
    (hM_nt : M.Nontrivial) (hM_ne_univ : M ≠ Set.univ)
    (hM_conn :
      ((G.induce (K ∪ (extN G K \ {s ∈ extN G K | ∀ k ∈ K, G.Adj k s}) ∪ {b₁}))ᶜ.induce
        M).Connected) : False := by
  let S := extN G K
  let S₁ : Set V := {s ∈ S | ∀ k ∈ K, G.Adj k s}
  let S₀ : Set V := S \ S₁
  let W : Set V := K ∪ S₀ ∪ {b₁}
  let M₀ : Set V := Subtype.val '' M
  obtain ⟨mx, hmx, my, hmy, hmxy⟩ := hM_nt
  have hM₀_nt : M₀.Nontrivial :=
    ⟨mx.val, ⟨mx, hmx, rfl⟩, my.val, ⟨my, hmy, rfl⟩, Subtype.coe_ne_coe.mpr hmxy⟩
  have hM₀_conn : (Gᶜ.induce M₀).Connected := connected_compl_induce_image hM_conn
  have hM₀_sub_W : M₀ ⊆ W := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hM_adj {w m₁ m₂ : V} (hwW : w ∈ W) (hwM : w ∉ M₀) (hm₁ : m₁ ∈ M₀) (hm₂ : m₂ ∈ M₀) :
      G.Adj w m₁ ↔ G.Adj w m₂ := by
    obtain ⟨x₁, hx₁, rfl⟩ := hm₁; obtain ⟨x₂, hx₂, rfl⟩ := hm₂
    exact hM_mod (x := ⟨w, hwW⟩) (fun h ↦ hwM ⟨⟨w, hwW⟩, h, rfl⟩) hx₁ hx₂
  have hb₁_notM₀ : b₁ ∉ M₀ := fun hb₁M₀ ↦ by
    obtain ⟨m₁, hm₁M₀, hm₁_ne_b₁, hnb₁m₁⟩ :=
      exists_compl_neighbor_of_connected hM₀_conn hM₀_nt hb₁M₀
    have hm₁K : m₁ ∈ K := by
      rcases hM₀_sub_W hm₁M₀ with (hm₁K | hm₁S₀) | hm₁_eq
      · exact hm₁K
      · exact (hnb₁m₁ (hB_comp_S b₁ hb₁ m₁ hm₁S₀.1)).elim
      · exact (hm₁_ne_b₁ (Set.mem_singleton_iff.mp hm₁_eq)).elim
    by_cases hK_sub_M₀ : K ⊆ M₀
    · obtain ⟨⟨w₀, hw₀W⟩, hw₀_notM⟩ := Set.nonempty_compl.mpr hM_ne_univ
      have hw₀_notM₀ : w₀ ∉ M₀ := fun ⟨x, hxM, hxw⟩ ↦
        hw₀_notM ((Subtype.ext hxw : x = ⟨w₀, hw₀W⟩) ▸ hxM)
      have hw₀S₀ : w₀ ∈ S₀ := by
        rcases hw₀W with (hw₀K | hw₀S₀) | hw₀_eq
        · exact (hw₀_notM₀ (hK_sub_M₀ hw₀K)).elim
        · exact hw₀S₀
        · exact (hw₀_notM₀ ((Set.mem_singleton_iff.mp hw₀_eq) ▸ hb₁M₀)).elim
      have hk_nadj : ∃ k ∈ K, ¬ G.Adj k w₀ := by
        by_contra hall; push Not at hall; exact hw₀S₀.2 ⟨hw₀S₀.1, hall⟩
      obtain ⟨k₃, hk₃K, hnk₃w₀⟩ := hk_nadj
      exact hnk₃w₀ ((hM_adj hw₀W hw₀_notM₀ hb₁M₀ (hK_sub_M₀ hk₃K)).mp
        (hB_comp_S b₁ hb₁ w₀ hw₀S₀.1).symm).symm
    · obtain ⟨k₃, hk₃K, hk₃_notM₀⟩ := Set.not_subset.mp hK_sub_M₀
      obtain ⟨k₁, ⟨_, hk₁M₀⟩, k₂, ⟨hk₂K, hk₂_notM₀⟩, hadj_21⟩ :=
        exists_edge_across_of_connected hK_conn hm₁K hm₁M₀ hk₃K hk₃_notM₀
      exact hanti_KB k₂ hk₂K b₁ hb₁
        ((hM_adj (Or.inl (Or.inl hk₂K)) hk₂_notM₀ hk₁M₀ hb₁M₀).mp hadj_21)
  have hM₀_sub_K : M₀ ⊆ K := by
    by_cases hmeet : ∃ s ∈ M₀, s ∈ S₀
    · obtain ⟨s₀, hs₀M₀, hs₀S₀⟩ := hmeet
      have hsub_S₀ : M₀ ⊆ S₀ := fun m hm ↦ by
        rcases hM₀_sub_W hm with (hmK | hmS₀) | hm_eq
        · exact (hanti_KB m hmK b₁ hb₁ ((hM_adj (Or.inr rfl) hb₁_notM₀ hs₀M₀ hm).mp
            (hB_comp_S b₁ hb₁ s₀ hs₀S₀.1)).symm).elim
        · exact hmS₀
        · exact (hb₁_notM₀ (Set.mem_singleton_iff.mp hm_eq ▸ hm)).elim
      exact (not_connected_compl_of_isClique
        (hS_cl.subset (hsub_S₀.trans Set.sdiff_subset)) hM₀_nt hM₀_conn).elim
    · push Not at hmeet; intro m hm
      rcases hM₀_sub_W hm with (hmK | hmS₀) | hm_eq
      exacts [hmK, (hmeet m hm hmS₀).elim,
        (hb₁_notM₀ (Set.mem_singleton_iff.mp hm_eq ▸ hm)).elim]
  have hM₀_modG : G.IsModule M₀ := fun z hzM₀ m₁ m₂ hm₁ hm₂ ↦ by
    by_cases hzK : z ∈ K
    · exact hM_adj (Or.inl (Or.inl hzK)) hzM₀ hm₁ hm₂
    · by_cases hzS : z ∈ S
      · by_cases hzS₁ : z ∈ S₁
        · exact iff_of_true (hzS₁.2 m₁ (hM₀_sub_K hm₁)).symm (hzS₁.2 m₂ (hM₀_sub_K hm₂)).symm
        · exact hM_adj (Or.inl (Or.inr ⟨hzS, hzS₁⟩)) hzM₀ hm₁ hm₂
      · exact iff_of_false (fun h ↦ hzS ⟨hzK, m₁, hM₀_sub_K hm₁, h.symm⟩)
          (fun h ↦ hzS ⟨hzK, m₂, hM₀_sub_K hm₂, h.symm⟩)
  exact hNoMod M₀ hM₀_modG hM₀_nt (fun hu ↦ hb₁_notK (hM₀_sub_K (hu ▸ Set.mem_univ b₁))) hM₀_conn

private lemma exists_simplicial_in_component {G : SimpleGraph V} [Finite V]
    (ih : ∀ (U : Type u_1) [Finite U] (H : SimpleGraph U), Nat.card U < Nat.card V →
      IsHHDFree H → H = ⊤ ∨
        (∃ M : Set U, H.IsModule M ∧ M.Nontrivial ∧ M ≠ Set.univ ∧ (Hᶜ.induce M).Connected) ∨
        (∃ u v : U, u ≠ v ∧ ¬ H.Adj u v ∧ H.IsSimplicial u ∧ H.IsSimplicial v))
    (hG : IsHHDFree G)
    (hNoMod : ∀ H : Set V, G.IsModule H → H.Nontrivial → H ≠ Set.univ →
      ¬ (Gᶜ.induce H).Connected)
    {K B : Set V} (hK_ne : K.Nonempty) (hK_conn : (G.induce K).Connected)
    (hB_nt : B.Nontrivial) (hdisj_KB : Disjoint K B)
    (hanti_KB : ∀ k ∈ K, ∀ b ∈ B, ¬ G.Adj k b)
    (hS_cl : G.IsClique (extN G K))
    (hB_comp_S : ∀ b ∈ B, ∀ s ∈ extN G K, G.Adj b s) :
    ∃ s ∈ K, G.IsSimplicial s := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := extN G K
  let S₁ : Set V := {s ∈ S | ∀ k ∈ K, G.Adj k s}
  let S₀ : Set V := S \ S₁
  have hN_K {k z : V} (hk : k ∈ K) (hadj : G.Adj k z) : z ∈ K ∪ S :=
    if hzK : z ∈ K then Or.inl hzK else Or.inr ⟨hzK, k, hk, hadj⟩
  have lift_simp {k : V} (hk : k ∈ K)
      (hsimp : (G.induce (K ∪ S₀)).IsSimplicial ⟨k, Or.inl hk⟩) : G.IsSimplicial k := by
    rw [isSimplicial_iff] at hsimp ⊢
    intro u hu v hv huv
    rcases hN_K hk hu with huK | huS <;> rcases hN_K hk hv with hvK | hvS
    · exact hsimp (x := ⟨u, Or.inl huK⟩) hu (y := ⟨v, Or.inl hvK⟩) hv (Subtype.coe_ne_coe.mp huv)
    · by_cases hvS₁ : v ∈ S₁
      · exact hvS₁.2 u huK
      · exact hsimp (x := ⟨u, Or.inl huK⟩) hu (y := ⟨v, Or.inr ⟨hvS, hvS₁⟩⟩) hv
          (Subtype.coe_ne_coe.mp huv)
    · by_cases huS₁ : u ∈ S₁
      · exact (huS₁.2 v hvK).symm
      · exact hsimp (x := ⟨u, Or.inr ⟨huS, huS₁⟩⟩) hu (y := ⟨v, Or.inl hvK⟩) hv
          (Subtype.coe_ne_coe.mp huv)
    · exact hS_cl huS hvS huv
  have card_lt_of_notMem {W : Set V} {z : V} (hz : z ∉ W) : Nat.card W < Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (by rwa [Subtype.range_coe])
  obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := hB_nt
  have hb₁_notK : b₁ ∉ K := Set.disjoint_right.mp hdisj_KB hb₁
  by_cases hS₀_emp : S₀ = ∅
  · have lift_K {k : V} (hk : k ∈ K) (hs : (G.induce K).IsSimplicial ⟨k, hk⟩) : G.IsSimplicial k :=
      lift_simp hk fun x hx y hy hxy ↦
        hs (x := ⟨x.val, x.property.resolve_right (by simp [hS₀_emp])⟩) hx
           (y := ⟨y.val, y.property.resolve_right (by simp [hS₀_emp])⟩) hy
           (fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h)))
    have hK_mod : G.IsModule K := isModule_iff_forall_or_forall_not.mpr fun z hzK ↦ by
      by_cases hzS : z ∈ S
      · have hzS₁ : z ∈ S₁ := by
          by_contra hznot; exact Set.eq_empty_iff_forall_notMem.mp hS₀_emp z ⟨hzS, hznot⟩
        exact Or.inl fun k hk ↦ (hzS₁.2 k hk).symm
      · exact Or.inr fun k hk hadj ↦ hzS ⟨hzK, k, hk, hadj.symm⟩
    rcases ih ↥K (G.induce K) (card_lt_of_notMem hb₁_notK) (hG.induce K) with
      htop | ⟨M, hM_mod, hM_nt, _, hM_conn⟩ | ⟨u, _, _, _, hu_simp, _⟩
    · obtain ⟨k₀, hk₀⟩ := hK_ne
      exact ⟨k₀, hk₀, lift_K hk₀ (htop ▸ isSimplicial_top _)⟩
    · let M₀ : Set V := Subtype.val '' M
      obtain ⟨mx, hmx, my, hmy, hmxy⟩ := hM_nt
      have hM₀_nt : M₀.Nontrivial :=
        ⟨mx.val, ⟨mx, hmx, rfl⟩, my.val, ⟨my, hmy, rfl⟩, Subtype.coe_ne_coe.mpr hmxy⟩
      have hM₀_mod : G.IsModule M₀ := (hK_mod.isModule_image_iff_induce M).mpr hM_mod
      have hM₀_univ : M₀ ≠ Set.univ := fun hu ↦ by
        obtain ⟨⟨x, hxK⟩, _, hxb⟩ := hu ▸ Set.mem_univ b₁; exact hb₁_notK (hxb ▸ hxK)
      exact (hNoMod M₀ hM₀_mod hM₀_nt hM₀_univ (connected_compl_induce_image hM_conn)).elim
    · exact ⟨u.val, u.property, lift_K u.property hu_simp⟩
  · let W : Set V := K ∪ S₀ ∪ {b₁}
    have hb₂_notW : b₂ ∉ W := by
      rintro ((hb₂K | hb₂S₀) | hb₂_eq)
      · exact Set.disjoint_right.mp hdisj_KB hb₂ hb₂K
      · exact G.loopless.irrefl b₂ (hB_comp_S b₂ hb₂ b₂ hb₂S₀.1)
      · exact hb12 (Set.mem_singleton_iff.mp hb₂_eq).symm
    obtain ⟨k₀, hk₀K⟩ := hK_ne
    have hW_ne_top : G.induce W ≠ ⊤ := fun htop ↦ by
      have hadj : (G.induce W).Adj ⟨k₀, Or.inl (Or.inl hk₀K)⟩ ⟨b₁, Or.inr rfl⟩ := by
        rw [htop, top_adj]; intro h; exact hb₁_notK ((Subtype.mk.inj h) ▸ hk₀K)
      exact hanti_KB k₀ hk₀K b₁ hb₁ hadj
    rcases ih ↥W (G.induce W) (card_lt_of_notMem hb₂_notW) (hG.induce W) with
      htop | ⟨M, hM_mod, hM_nt, hM_ne_univ, hM_conn⟩ | ⟨u, v, huv, hnadj_uv, hu_s, hv_s⟩
    · exact (hW_ne_top htop).elim
    · exact (no_coConnected_module_induce_union hNoMod hK_conn hb₁ hb₁_notK hanti_KB hS_cl
        hB_comp_S hM_mod hM_nt hM_ne_univ hM_conn).elim
    · have restrict_simp {w : W} (hwK : w.val ∈ K) (hws : (G.induce W).IsSimplicial w) :
          G.IsSimplicial w.val :=
        lift_simp hwK fun x hx y hy hxy ↦
          hws (x := ⟨x.val, Or.inl x.property⟩) hx (y := ⟨y.val, Or.inl y.property⟩) hy
            (fun h ↦ hxy (Subtype.ext (Subtype.mk.inj h)))
      by_cases huK : u.val ∈ K
      · exact ⟨u.val, huK, restrict_simp huK hu_s⟩
      · by_cases hvK : v.val ∈ K
        · exact ⟨v.val, hvK, restrict_simp hvK hv_s⟩
        · exfalso; apply hnadj_uv
          have hu' : u.val ∈ S₀ ∪ {b₁} :=
              u.property.elim (fun h ↦ Or.inl (h.resolve_left huK)) Or.inr
          have hv' : v.val ∈ S₀ ∪ {b₁} :=
              v.property.elim (fun h ↦ Or.inl (h.resolve_left hvK)) Or.inr
          have hne_val : u.val ≠ v.val := Subtype.coe_ne_coe.mpr huv
          change G.Adj u.val v.val
          rcases hu' with huS₀ | hu1 <;> rcases hv' with hvS₀ | hv1
          · exact hS_cl huS₀.1 hvS₀.1 hne_val
          · rw [Set.mem_singleton_iff.mp hv1]; exact (hB_comp_S b₁ hb₁ u.val huS₀.1).symm
          · rw [Set.mem_singleton_iff.mp hu1]; exact hB_comp_S b₁ hb₁ v.val hvS₀.1
          · exact (hne_val ((Set.mem_singleton_iff.mp hu1).trans
              (Set.mem_singleton_iff.mp hv1).symm)).elim

private lemma hoang_khouzam_aux :
    ∀ n : ℕ, ∀ (V : Type u_1) [Finite V] (G : SimpleGraph V), Nat.card V = n → IsHHDFree G →
      G = ⊤ ∨
        (∃ H : Set V, G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ ∧ (Gᶜ.induce H).Connected) ∨
        (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.IsSimplicial u ∧ G.IsSimplicial v) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G hn hG; classical
    let _ : Fintype V := Fintype.ofFinite V
    by_cases hc4 : G.IsInducedSubgraphFree (cycleGraph 4)
    · have hch : G.IsChordal :=
        (isChordal_iff_isHoleFree_and_isInducedSubgraphFree_cycleGraph_four (G := G)).mpr
          ⟨hG.2.1, hc4⟩
      exact (em (G = ⊤)).imp_right fun htop ↦
        Or.inr (hch.exists_two_not_adj_isSimplicial_of_ne_top htop)
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hc4; obtain ⟨f⟩ := hc4
    by_cases hMod : ∃ H : Set V, G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ ∧
        (Gᶜ.induce H).Connected
    · exact Or.inr (Or.inl hMod)
    push Not at hMod; refine Or.inr (Or.inr ?_)
    let IsGood (A B : Set V) : Prop :=
      A.Nontrivial ∧ B.Nontrivial ∧ (Gᶜ.induce A).Connected ∧ (Gᶜ.induce B).Connected ∧
        G.IsCompleteBetween A B
    have pair_coConn {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
        ({u, v} : Set V).Nontrivial ∧ (Gᶜ.induce ({u, v} : Set V)).Connected := by
      refine ⟨⟨u, by simp, v, by simp, hne⟩, ?_⟩
      have h1 : (Gᶜ.induce ({v} : Set V)).Connected := by
        rw [connected_iff]
        exact ⟨fun a b ↦ by rw [Subsingleton.elim a b], ⟨⟨v, rfl⟩⟩⟩
      exact connected_compl_induce_insert h1 (Set.notMem_singleton_iff.mpr hne)
        (Set.mem_singleton v) hnadj
    have hA₀ := pair_coConn (f.injective.ne (by decide : (0 : Fin 4) ≠ 2))
      (fun h ↦ absurd (f.map_adj_iff.mp h) (by decide))
    have hB₀ := pair_coConn (f.injective.ne (by decide : (1 : Fin 4) ≠ 3))
      (fun h ↦ absurd (f.map_adj_iff.mp h) (by decide))
    have hAB₀ : G.IsCompleteBetween ({f 0, f 2} : Set V) ({f 1, f 3} : Set V) := fun x hx y hy ↦ by
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        exact f.map_adj_iff.mpr (by decide)
    let goodFin : Finset (Finset V × Finset V) :=
      Finset.univ.filter fun p ↦ IsGood (p.1 : Set V) (p.2 : Set V)
    obtain ⟨⟨FA, FB⟩, hFAB_mem, hFAB_max⟩ := goodFin.exists_max_image (fun p ↦ p.1.card + p.2.card)
      ⟨({f 0, f 2}, {f 1, f 3}), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by
          simp only [IsGood, Finset.coe_insert, Finset.coe_singleton]
          exact ⟨hA₀.1, hB₀.1, hA₀.2, hB₀.2, hAB₀⟩⟩⟩
    let A : Set V := FA; let B : Set V := FB
    have hGoodAB : IsGood A B := (Finset.mem_filter.mp hFAB_mem).2
    have hmaxAB {A' B' : Set V} (hg : IsGood A' B') :
        A'.ncard + B'.ncard ≤ A.ncard + B.ncard := by
      simpa [A, B, Set.ncard_eq_toFinset_card'] using hFAB_max (A'.toFinset, B'.toFinset)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hg⟩)
    have ih' : ∀ (U : Type u_1) [Finite U] (H : SimpleGraph U), Nat.card U < Nat.card V →
        IsHHDFree H → H = ⊤ ∨
          (∃ M : Set U, H.IsModule M ∧ M.Nontrivial ∧ M ≠ Set.univ ∧ (Hᶜ.induce M).Connected) ∨
          (∃ u v : U, u ≠ v ∧ ¬ H.Adj u v ∧ H.IsSimplicial u ∧ H.IsSimplicial v) :=
      fun U _ H hlt hH ↦ ih (Nat.card U) (hn ▸ hlt) U H rfl hH
    have side_simplicial {P Q : Set V} (hPQ : IsGood P Q)
        (hmaxPQ : ∀ A' B' : Set V, IsGood A' B' → A'.ncard + B'.ncard ≤ P.ncard + Q.ncard) :
        (∀ x ∈ partXA G P Q, ∀ y ∈ partXB G P Q, ∀ p : G.Walk x y,
          ¬ (∀ w ∈ p.support, w ∈ partXA G P Q ∪ partXB G P Q ∪ partR G P Q)) ∧
        ∃ s : V, G.IsSimplicial s ∧ ∃ x ∈ partXA G P Q, ∃ p : G.Walk x s,
          ∀ w ∈ p.support, w ∈ partXA G P Q ∪ partR G P Q := by
      obtain ⟨hno_walk, K, hK_sub, ⟨x₀, hx₀K, hx₀XP⟩, hK_conn, hS_sub, hS_cl⟩ :=
        hG.exists_isClique_boundary_of_maximal_coConnected_pair hMod hPQ.1 hPQ.2.1 hPQ.2.2.1
          hPQ.2.2.2.1 hPQ.2.2.2.2 fun A' B' h1 h2 h3 h4 h5 ↦ hmaxPQ A' B' ⟨h1, h2, h3, h4, h5⟩
      have hdisj_KQ : Disjoint K Q := Set.disjoint_left.mpr fun z hzK hzQ ↦
        (hK_sub hzK).elim (fun h ↦ h.1 (Or.inr hzQ)) (fun h ↦ h.1 (Or.inr hzQ))
      have hanti_KQ : ∀ k ∈ K, ∀ q ∈ Q, ¬ G.Adj k q := fun k hk q hq ↦
        (hK_sub hk).elim (fun h ↦ h.2.2.2 q hq) (fun h ↦ h.2.2 q hq)
      have hQ_comp_S : ∀ q ∈ Q, ∀ s ∈ extN G K, G.Adj q s := fun q hq s hs ↦
        (hS_sub hs).elim (fun hsP ↦ (hPQ.2.2.2.2 hsP hq).symm) (fun hsU ↦ (hsU.2.2 q hq).symm)
      obtain ⟨s, hsK, hs_simp⟩ := exists_simplicial_in_component ih' hG hMod ⟨x₀, hx₀K⟩ hK_conn
        hPQ.2.1 hdisj_KQ hanti_KQ hS_cl hQ_comp_S
      obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hK_conn.preconnected ⟨x₀, hx₀K⟩ ⟨s, hsK⟩)
      exact ⟨hno_walk, s, hs_simp, x₀, hx₀XP, p, fun w hw ↦ hK_sub (hp w hw)⟩
    obtain ⟨hno_walk, sA, hsA_simp, xA, hxA, pA, hpA⟩ :=
      side_simplicial hGoodAB fun _ _ h ↦ hmaxAB h
    have hGoodBA : IsGood B A :=
      ⟨hGoodAB.2.1, hGoodAB.1, hGoodAB.2.2.2.1, hGoodAB.2.2.1, hGoodAB.2.2.2.2.symm⟩
    obtain ⟨_, sB, hsB_simp, yB, hyB, pB, hpB⟩ :=
      side_simplicial hGoodBA fun A' B' h ↦ by rw [Nat.add_comm B.ncard]; exact hmaxAB h
    have hyB' : yB ∈ partXB G A B := ⟨fun h ↦ hyB.1 h.symm, hyB.2.1, hyB.2.2.1, hyB.2.2.2⟩
    have hpA_sub {w : V} (hw : w ∈ pA.support) :
        w ∈ partXA G A B ∪ partXB G A B ∪ partR G A B :=
      (hpA w hw).elim (Or.inl ∘ Or.inl) Or.inr
    have hpB_sub {w : V} (hw : w ∈ pB.support) :
        w ∈ partXA G A B ∪ partXB G A B ∪ partR G A B :=
      (hpB w hw).elim (fun h ↦ Or.inl (Or.inr ⟨fun h' ↦ h.1 h'.symm, h.2.1, h.2.2.1, h.2.2.2⟩))
        (fun h ↦ Or.inr ⟨fun h' ↦ h.1 h'.symm, h.2.2, h.2.1⟩)
    refine ⟨sA, sB, fun heq ↦ ?_, fun hadj ↦ ?_, hsA_simp, hsB_simp⟩
    · subst heq
      exact hno_walk xA hxA yB hyB' (pA.append pB.reverse) fun w hw ↦ by
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
        exact hw.elim hpA_sub hpB_sub
    · exact hno_walk xA hxA yB hyB' (pA.append (Walk.cons hadj pB.reverse)) fun w hw ↦ by
        rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
          Walk.support_reverse, List.mem_reverse] at hw
        exact hw.elim hpA_sub fun h ↦ h.elim (fun heq ↦ hpA_sub (heq ▸ pA.end_mem_support)) hpB_sub

/-- **Hoàng–Khouzam Theorem (1988)** (*J. Graph Theory* 12 (1988), 391–404): every finite
house-hole-domino-free (`PaperLib.SimpleGraph.IsHHDFree`) simple graph `G` is either complete
(`G = ⊤`), contains a nontrivial proper module `H` whose complement induced subgraph `Gᶜ.induce H`
is connected, or possesses two distinct non-adjacent simplicial vertices. -/
theorem IsHHDFree.eq_top_or_exists_isModule_connected_compl_or_exists_two_isSimplicial
    [Finite V] {G : SimpleGraph V} (hG : IsHHDFree G) :
    G = ⊤ ∨
      (∃ H : Set V, G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ ∧ (Gᶜ.induce H).Connected) ∨
      (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.IsSimplicial u ∧ G.IsSimplicial v) :=
  hoang_khouzam_aux (Nat.card V) V G rfl hG

end MaximalPairsAndHoangKhouzam

/-! ### 4. Concrete Benchmark and Sharpness Witnesses -/

section Benchmarks

/-- The `4`-cycle `cycleGraph 4` is HHD-free (even though it is not chordal and has no simplicial
vertices, realizing the homogeneous co-connected module branch of the Hoàng–Khouzam theorem). -/
theorem isHHDFree_cycleGraph_four : IsHHDFree (cycleGraph 4) := by
  refine ⟨(isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩, fun n hn ↦ ?_,
    (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩⟩
  · exact absurd (Fintype.card_le_of_injective f f.injective) (by decide)
  · refine (isInducedSubgraphFree_iff _ _).mpr ⟨fun f ↦ ?_⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at hcard; omega
  · exact absurd (Fintype.card_le_of_injective f f.injective) (by decide)

/-- `PaperLib.SimpleGraph.houseGraph` is not HHD-free. -/
theorem not_isHHDFree_houseGraph : ¬ IsHHDFree houseGraph :=
  fun h ↦ ((isInducedSubgraphFree_iff _ _).mp h.1).false Embedding.refl

/-- `PaperLib.SimpleGraph.dominoGraph` is not HHD-free. -/
theorem not_isHHDFree_dominoGraph : ¬ IsHHDFree dominoGraph :=
  fun h ↦ ((isInducedSubgraphFree_iff _ _).mp h.2.2).false Embedding.refl

/-- The `5`-cycle `cycleGraph 5` is not HHD-free because it is itself a `5`-hole. -/
theorem not_isHHDFree_cycleGraph_five : ¬ IsHHDFree (cycleGraph 5) :=
  fun h ↦ ((isInducedSubgraphFree_iff _ _).mp (h.2.1 5 (by omega))).false Embedding.refl

end Benchmarks

end PaperLib.SimpleGraph
