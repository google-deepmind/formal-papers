module

public import PaperLib.Combinatorics.EdgeColoring.ModColoring

/-!
# Modular Edge Colorings: Compatibility Interface

This module preserves the `IsModularEdgeColoring`, `IsModularColorable`, and `modChromaticIndex`
compatibility interface factored directly onto the canonical $1 \bmod k$ edge-coloring definitions
(`SimpleGraph.EdgeLabeling.IsModEdgeColoring`, `SimpleGraph.IsModEdgeColorable`, and
`SimpleGraph.modEdgeChromaticIndex`) and `$0_k$-graph` theory in
`PaperLib.Combinatorics.EdgeColoring.ModColoring`, proved under standard Lean axioms.

## Main declarations

- `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`,
  `SimpleGraph.EdgeLabeling.isModularEdgeColoring_iff`,
  `SimpleGraph.EdgeLabeling.isModularEdgeColoring_iff_forall_degree`,
  `SimpleGraph.IsProperEdgeColoring.isModularEdgeColoring`,
  `SimpleGraph.EdgeLabeling.IsModularEdgeColoring.degree_modEq_colorDegree`,
  `SimpleGraph.EdgeLabeling.IsModularEdgeColoring.le_colorDegree_of_isZeroModGraph`
- `SimpleGraph.IsModularColorable`, `SimpleGraph.IsModularColorable.mono`,
  `SimpleGraph.isModularColorable_zero_iff`, `SimpleGraph.isModularColorable_ncard_edgeSet`,
  `SimpleGraph.modChromaticIndex`, `SimpleGraph.modChromaticIndex_le_iff_isModularColorable`,
  `SimpleGraph.modChromaticIndex_eq_zero_iff`, `SimpleGraph.modChromaticIndex_ne_top_of_finite`,
  `SimpleGraph.modChromaticIndex_le_chromaticNumber_lineGraph`,
  `SimpleGraph.le_modChromaticIndex_of_isZeroModGraph`
- `SimpleGraph.not_isModularColorable_top_fin_three_two_two`,
  `SimpleGraph.modChromaticIndex_top_fin_three_two`,
  `SimpleGraph.modChromaticIndex_starGraph_fin_four_two`

## References

- N. Alon, S. Friedland, and G. Kalai, *Every 4-regular graph plus an edge contains a 3-regular
  subgraph*, J. Combin. Theory Ser. B 37 (1984), 92–93, DOI:10.1016/0095-8956(84)90048-0.
- F. Botler, L. Colucci, and Y. Kohayakawa, *The mod-$k$ chromatic index of graphs is
  $O(k)$*, J. Graph Theory 102 (2023), 197–200.
- C. Thomassen, *Graph decomposition with applications to subdivisions and path systems modulo
  k*, J. Graph Theory 7 (1983), 261–271, DOI:10.1002/jgt.3190070215.
* Chunqiang Guo, Baoyindureng Wu, *Counterexamples to two conjectures on modular edge colorings
  of graphs*, arXiv:2608.10687 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Modular Edge Colorings and Color-Degree Congruence -/

namespace EdgeLabeling

section ModularEdgeColoring

variable {V W K K' : Type*} {G : SimpleGraph V} {k : ℕ}

/-- An edge labeling `C : G.EdgeLabeling K` is a **`k`-modular edge coloring** if every vertex
has finite color degree in each monochromatic subgraph `C.labelGraph c`, and every positive
monochromatic degree is congruent to `1` modulo `k` (factored onto `IsModEdgeColoring`). -/
@[expose] def IsModularEdgeColoring (C : G.EdgeLabeling K) (k : ℕ) : Prop :=
  C.IsModEdgeColoring k

/-- Logical characterization of `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`. -/
@[grind =]
theorem isModularEdgeColoring_iff {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsModularEdgeColoring k ↔
      ∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).Finite ∧
        (0 < ((C.labelGraph c).neighborSet v).ncard →
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k]) := by
  refine ⟨fun h c v ↦ ?_, fun h c v ⟨u, hu⟩ ↦ ?_⟩
  · by_cases hne : ((C.labelGraph c).neighborSet v).Nonempty
    · obtain ⟨hfin, hmod⟩ := h c v hne
      exact ⟨hfin, fun _ ↦ hmod⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · obtain ⟨hfin, hmod⟩ := h c v
    exact ⟨hfin, hmod ((Set.ncard_pos hfin).mpr ⟨u, hu⟩)⟩

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.IsModularEdgeColoring`. -/
lemma isModularEdgeColoring_def (C : G.EdgeLabeling K) (k : ℕ) :
    C.IsModularEdgeColoring k =
      (∀ (c : K) (v : V), ((C.labelGraph c).neighborSet v).Finite ∧
        (0 < ((C.labelGraph c).neighborSet v).ncard →
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k])) :=
  propext isModularEdgeColoring_iff

/-- In a `k`-modular edge coloring, every positive monochromatic degree `(C.labelGraph c).degree v`
is congruent to `1` modulo `k`. -/
theorem IsModularEdgeColoring.degree_modEq_one {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsModularEdgeColoring k) (c : K) (v : V) [Fintype ((C.labelGraph c).neighborSet v)]
    (hpos : 0 < (C.labelGraph c).degree v) : (C.labelGraph c).degree v ≡ 1 [MOD k] :=
  EdgeLabeling.IsModEdgeColoring.degree_modEq_one hC c v hpos

/-- On a finite graph with decidable adjacency and palette equality, `C.IsModularEdgeColoring k`
iff every positive monochromatic degree `(C.labelGraph c).degree v` satisfies `≡ 1 [MOD k]`. -/
theorem isModularEdgeColoring_iff_forall_degree [Fintype V] [DecidableRel G.Adj] [DecidableEq K]
    {C : G.EdgeLabeling K} {k : ℕ} :
    C.IsModularEdgeColoring k ↔
      ∀ (c : K) (v : V), 0 < (C.labelGraph c).degree v →
        (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  change C.IsModEdgeColoring k ↔ _
  rw [isModEdgeColoring_iff_degree]
  exact forall₂_congr fun _ _ ↦ imp_congr_left Nat.pos_iff_ne_zero.symm

/-- Every edge labeling of the edgeless graph `⊥` is a `k`-modular edge coloring. -/
@[simp]
theorem isModularEdgeColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling K) (k : ℕ) :
    C.IsModularEdgeColoring k :=
  isModEdgeColoring_bot C k

/-- Every edge labeling on a locally finite graph is `1`-modular. -/
theorem isModularEdgeColoring_one (C : G.EdgeLabeling K) [G.LocallyFinite] :
    C.IsModularEdgeColoring 1 :=
  isModEdgeColoring_one C

/-- Post-composing a `k`-modular edge coloring with an injective color map yields a `k`-modular
edge coloring. -/
theorem IsModularEdgeColoring.compRight_of_injective {C : G.EdgeLabeling K} {k : ℕ}
    (hC : C.IsModularEdgeColoring k) {f : K → K'} (hf : Function.Injective f) :
    (C.compRight f).IsModularEdgeColoring k :=
  EdgeLabeling.IsModEdgeColoring.compRight_of_injective hC hf

/-- Post-composing with an injective color map preserves and reflects `IsModularEdgeColoring`. -/
@[simp]
theorem isModularEdgeColoring_compRight_iff_of_injective {C : G.EdgeLabeling K} {k : ℕ}
    {f : K → K'} (hf : Function.Injective f) :
    (C.compRight f).IsModularEdgeColoring k ↔ C.IsModularEdgeColoring k :=
  isModEdgeColoring_compRight_iff_of_injective hf

/-- Graph isomorphisms preserve and reflect `IsModularEdgeColoring` under pullback. -/
theorem Iso.isModularEdgeColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (C : G'.EdgeLabeling K) (k : ℕ) :
    (C.pullback e.toHom).IsModularEdgeColoring k ↔ C.IsModularEdgeColoring k :=
  EdgeLabeling.Iso.isModEdgeColoring_pullback_iff e C k

/-- Any injective edge labeling is a `k`-modular edge coloring for every `k : ℕ`. -/
theorem isModularEdgeColoring_of_injective {C : G.EdgeLabeling K}
    (hC : Function.Injective C) (k : ℕ) : C.IsModularEdgeColoring k :=
  isModEdgeColoring_of_injective hC k

end ModularEdgeColoring

section Congruence

variable {V K : Type*} {G : SimpleGraph V}

/-- **Color-degree congruence**: in a `k`-modular edge coloring of a locally finite graph, the
graph degree of every vertex `v` is congruent modulo `k` to the number `C.colorDegree v` of
colors appearing at `v`. -/
theorem IsModularEdgeColoring.degree_modEq_colorDegree [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (v : V) :
    G.degree v ≡ C.colorDegree v [MOD k] :=
  EdgeLabeling.IsModEdgeColoring.degree_modEq_colorDegree hC v

/-- In a `k`-modular edge coloring of a locally finite `$0_k$-graph`, `k` divides `C.colorDegree v`
at every vertex `v`. -/
theorem IsModularEdgeColoring.dvd_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (hG : G.IsZeroModGraph k)
    (v : V) : k ∣ C.colorDegree v :=
  EdgeLabeling.IsModEdgeColoring.dvd_colorDegree_of_isZeroModGraph hC hG v

/-- In a `k`-modular edge coloring (`0 < k`) of a locally finite `$0_k$-graph`, every nonisolated
vertex sees at least `k` distinct colors (`k ≤ C.colorDegree v`). -/
theorem IsModularEdgeColoring.le_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModularEdgeColoring k) (hG : G.IsZeroModGraph k)
    {v : V} (hv : 0 < G.degree v) : k ≤ C.colorDegree v :=
  EdgeLabeling.IsModEdgeColoring.le_colorDegree_of_isZeroModGraph hC hG hv

end Congruence

end EdgeLabeling

/-- Every proper edge coloring is a `k`-modular edge coloring for every `k : ℕ`. -/
theorem IsProperEdgeColoring.isModularEdgeColoring {V K : Type*} {G : SimpleGraph V}
    {C : G.EdgeLabeling K} (hC : G.IsProperEdgeColoring C) (k : ℕ) :
    C.IsModularEdgeColoring k :=
  EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring hC k

/-! ### 2. Modular Colorability and the Mod-$k$ Chromatic Index -/

section ModChromaticIndex

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A simple graph `G` is **`(k, q)`-modularly edge-colorable** if it admits a `k`-modular edge
coloring with palette `Fin q` (factored onto `IsModEdgeColorable`). -/
@[expose] def IsModularColorable (G : SimpleGraph V) (k q : ℕ) : Prop :=
  G.IsModEdgeColorable k q

/-- Definitional expansion of `SimpleGraph.IsModularColorable`. -/
lemma isModularColorable_def (G : SimpleGraph V) (k q : ℕ) :
    G.IsModularColorable k q = ∃ C : G.EdgeLabeling (Fin q), C.IsModularEdgeColoring k :=
  rfl

/-- Logical characterization of `SimpleGraph.IsModularColorable`. -/
@[grind =]
theorem isModularColorable_iff {G : SimpleGraph V} {k q : ℕ} :
    G.IsModularColorable k q ↔ ∃ C : G.EdgeLabeling (Fin q), C.IsModularEdgeColoring k :=
  Iff.rfl

/-- Increasing the color budget preserves `IsModularColorable`. -/
theorem IsModularColorable.mono {q q' : ℕ} (hqq' : q ≤ q') (h : G.IsModularColorable k q) :
    G.IsModularColorable k q' :=
  IsModEdgeColorable.mono_colors h hqq'

/-- Any `k`-modular edge coloring with a finite palette `K` yields `(k, Fintype.card K)`-modular
colorability. -/
theorem EdgeLabeling.IsModularEdgeColoring.isModularColorable {K : Type*} [Fintype K]
    {C : G.EdgeLabeling K} (hC : C.IsModularEdgeColoring k) :
    G.IsModularColorable k (Fintype.card K) :=
  EdgeLabeling.IsModEdgeColoring.isModEdgeColorable hC

/-- A graph is `(k, 0)`-modularly colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isModularColorable_zero_iff : G.IsModularColorable k 0 ↔ G = ⊥ :=
  isModEdgeColorable_zero_iff

/-- Every proper edge coloring with `Fin q` induces `(k, q)`-modular colorability. -/
theorem isModularColorable_of_isProperEdgeColoring {q : ℕ} {C : G.EdgeLabeling (Fin q)}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : G.IsModularColorable k q :=
  isModEdgeColorable_of_isProperEdgeColoring hC k

/-- Every proper `q`-edge-colorable graph (`G.lineGraph.Colorable q`) is `(k, q)`-modularly
colorable for every `k : ℕ`. -/
theorem Colorable.isModularColorable {q : ℕ} (h : G.lineGraph.Colorable q) (k : ℕ) :
    G.IsModularColorable k q :=
  isModEdgeColorable_of_colorable_lineGraph h k

/-- Any finite graph is `(k, G.edgeSet.ncard)`-modularly colorable (by assigning distinct colors to
all edges). -/
theorem isModularColorable_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModularColorable k G.edgeSet.ncard :=
  isModEdgeColorable_ncard_edgeSet G k

/-- Graph isomorphisms preserve `IsModularColorable`. -/
theorem Iso.isModularColorable_iff {G' : SimpleGraph W} (e : G ≃g G') (k q : ℕ) :
    G.IsModularColorable k q ↔ G'.IsModularColorable k q :=
  Iso.isModEdgeColorable_iff e

/-- The **mod-$k$ chromatic index** $\chi_k'(G) \in \mathbb{N} \cup \{\infty\}$ of a simple graph
`G`, defined as the infimum of all `q : ℕ` such that `G` admits a `k`-modular edge coloring with
`q` colors (factored onto `modEdgeChromaticIndex`). -/
@[expose] noncomputable def modChromaticIndex (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  G.modEdgeChromaticIndex k

/-- Definitional expansion of `SimpleGraph.modChromaticIndex`. -/
lemma modChromaticIndex_def (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k = ⨅ q ∈ Set.ofPred (G.IsModularColorable k), (q : ℕ∞) := by
  simp [modChromaticIndex, modEdgeChromaticIndex_def, IsModularColorable]

/-- Characterization of `G.modChromaticIndex k = sInf {q | G.IsModularColorable k q}` whenever `G`
is `(k, q)`-modularly colorable for some `q`. -/
theorem IsModularColorable.modChromaticIndex_eq_sInf {q : ℕ} (hq : G.IsModularColorable k q) :
    G.modChromaticIndex k = sInf {n : ℕ | G.IsModularColorable k n} :=
  IsModEdgeColorable.modEdgeChromaticIndex_eq_sInf hq

/-- A `(k, q)`-modularly colorable graph satisfies `G.modChromaticIndex k ≤ q`. -/
theorem IsModularColorable.modChromaticIndex_le {q : ℕ} (hq : G.IsModularColorable k q) :
    G.modChromaticIndex k ≤ q :=
  IsModEdgeColorable.modEdgeChromaticIndex_le hq

/-- `G.modChromaticIndex k` is finite iff `G` is `(k, q)`-modularly colorable for some `q`. -/
theorem modChromaticIndex_ne_top_iff_exists :
    G.modChromaticIndex k ≠ ⊤ ↔ ∃ q : ℕ, G.IsModularColorable k q :=
  modEdgeChromaticIndex_ne_top_iff_exists

/-- Lower-bound characterization of `SimpleGraph.modChromaticIndex`. -/
theorem le_modChromaticIndex_iff {m : ℕ} :
    (m : ℕ∞) ≤ G.modChromaticIndex k ↔ ∀ q : ℕ, G.IsModularColorable k q → m ≤ q := by
  change (m : ℕ∞) ≤ G.modEdgeChromaticIndex k ↔ ∀ q : ℕ, G.IsModEdgeColorable k q → m ≤ q
  rw [le_modEdgeChromaticIndex_iff]
  exact ⟨fun h q hq ↦ by_contra fun hlt ↦ h q (Nat.lt_of_not_ge hlt) hq,
    fun h q hlt hq ↦ (Nat.not_le.mpr hlt) (h q hq)⟩

/-- Upper-bound threshold characterization: `G.modChromaticIndex k ≤ q` iff
`G.IsModularColorable k q`. -/
theorem modChromaticIndex_le_iff_isModularColorable {q : ℕ} :
    G.modChromaticIndex k ≤ q ↔ G.IsModularColorable k q :=
  modEdgeChromaticIndex_le_iff

/-- `G.modChromaticIndex k = q + 1` iff `G` is `(k, q + 1)`-modularly colorable and not
`(k, q)`-modularly colorable. -/
theorem modChromaticIndex_eq_add_one_iff {q : ℕ} :
    G.modChromaticIndex k = q + 1 ↔
      G.IsModularColorable k (q + 1) ∧ ¬ G.IsModularColorable k q :=
  modEdgeChromaticIndex_eq_add_one_iff

/-- `G.modChromaticIndex k = 0` iff `G = ⊥`. -/
@[simp]
theorem modChromaticIndex_eq_zero_iff : G.modChromaticIndex k = 0 ↔ G = ⊥ :=
  modEdgeChromaticIndex_eq_zero_iff

/-- The edgeless graph has mod-$k$ chromatic index `0`. -/
@[simp]
theorem modChromaticIndex_bot (V : Type*) (k : ℕ) : (⊥ : SimpleGraph V).modChromaticIndex k = 0 :=
  modEdgeChromaticIndex_bot k

/-- On any finite graph, `G.modChromaticIndex k ≤ G.edgeSet.ncard`. -/
theorem modChromaticIndex_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≤ G.edgeSet.ncard :=
  modEdgeChromaticIndex_le_ncard_edgeSet G k

/-- On any finite graph, `G.modChromaticIndex k ≠ ⊤`. -/
theorem modChromaticIndex_ne_top_of_finite [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≠ ⊤ :=
  modEdgeChromaticIndex_ne_top_of_finite G k

/-- On a finite graph, casting `(G.modChromaticIndex k).toNat` back to `ℕ∞` recovers
`G.modChromaticIndex k` without truncation loss. -/
@[simp]
theorem coe_toNat_modChromaticIndex [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ((G.modChromaticIndex k).toNat : ℕ∞) = G.modChromaticIndex k :=
  coe_toNat_modEdgeChromaticIndex G k

/-- Every finite graph admits an optimal `k`-modular edge coloring using
`(G.modChromaticIndex k).toNat` colors. -/
theorem exists_isModularEdgeColoring_toNat [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModularColorable k (G.modChromaticIndex k).toNat :=
  exists_isModEdgeColorable_toNat G k

/-- The mod-$k$ chromatic index is bounded above by the ordinary chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem modChromaticIndex_le_chromaticNumber_lineGraph (G : SimpleGraph V) (k : ℕ) :
    G.modChromaticIndex k ≤ G.lineGraph.chromaticNumber :=
  modEdgeChromaticIndex_le_chromaticNumber_lineGraph G k

/-- Graph isomorphisms preserve `modChromaticIndex`. -/
theorem Iso.modChromaticIndex_eq {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.modChromaticIndex k = G'.modChromaticIndex k :=
  Iso.modEdgeChromaticIndex_eq e k

/-- **Natural lower bound for `$0_k$-graphs`**: any nonempty finite `$0_k$-graph` (`G ≠ ⊥`)
satisfies `(k : ℕ∞) ≤ G.modChromaticIndex k`. -/
theorem le_modChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    (k : ℕ∞) ≤ G.modChromaticIndex k :=
  le_modEdgeChromaticIndex_of_isZeroModGraph hG hne

/-- Natural-number form of `SimpleGraph.le_modChromaticIndex_of_isZeroModGraph` for finite
graphs. -/
theorem le_toNat_modChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    k ≤ (G.modChromaticIndex k).toNat :=
  le_toNat_modEdgeChromaticIndex_of_isZeroModGraph hG hne

end ModChromaticIndex

/-! ### 3. Nontrivial Separation Witnesses -/

section Witnesses

/-- Exact evaluation `(⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = 3`, showing that even on
the smallest nontrivial `$0_2$-graph` $K_3$ the mod-$2$ chromatic index strictly exceeds `2`. -/
theorem modChromaticIndex_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).modChromaticIndex 2 = 3 :=
  modEdgeChromaticIndex_top_fin_three (by decide : 2 ≤ 2)

/-- $K_3$ admits no `2`-modular edge coloring with `2` colors
(`¬ IsModularColorable (⊤ : SimpleGraph (Fin 3)) 2 2`). -/
theorem not_isModularColorable_top_fin_three_two_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsModularColorable 2 2 := by
  have h := modEdgeChromaticIndex_top_fin_three (by decide : 2 ≤ 2)
  change (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex 2 = (2 : ℕ) + 1 at h
  exact (modEdgeChromaticIndex_eq_add_one_iff.mp h).2

/-- On the $4$-vertex star $K_{1,3}$ (`starGraph (0 : Fin 4)`), every vertex has odd degree (`3` at
`0` and `1` at the leaves), so a single color suffices:
`modChromaticIndex (starGraph (0 : Fin 4)) 2 = 1`. -/
theorem modChromaticIndex_starGraph_fin_four_two :
    (starGraph (0 : Fin 4)).modChromaticIndex 2 = 1 :=
  modEdgeChromaticIndex_starGraph_succ (by decide : 2 ≤ 2)

end Witnesses

end SimpleGraph
