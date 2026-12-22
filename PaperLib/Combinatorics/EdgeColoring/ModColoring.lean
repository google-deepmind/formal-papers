module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Nat.ModEq

import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FinCases

/-!
# Modular Edge Colorings (`1 mod k`), `$0_k$-Graphs`, and the Mod `k` Chromatic Index

This module develops `$0_k$-graphs` (`SimpleGraph.IsZeroModGraph`), $1 \bmod k$ edge colorings of
simple graphs (`SimpleGraph V`), the color-degree congruence, the mod-$k$ edge-chromatic index
$\chi'_k(G)$, structural closure and decomposition rules, vertex-partition degree-sum identities,
the Botler–Colucci–Kohayakawa additive-constant conjecture predicate, and concrete exact evaluations
including subgraph non-monotonicity, all proved under standard Lean axioms:

1. **`$0_k$-graphs` (`SimpleGraph.IsZeroModGraph`)**: graphs in which every vertex has finite
   neighborhood cardinality divisible by `k`, with degree, congruence, isomorphism, and disjoint
   union API.
2. **Modular edge colorings (`SimpleGraph.EdgeLabeling.IsModEdgeColoring`)**: an edge labeling
   `C : G.EdgeLabeling α` is a $1 \bmod k$ edge coloring if every vertex having at least one
   incident edge of color `c` has a finite color-`c` neighborhood of cardinality congruent to `1`
   modulo `k`. Provides finite-degree equivalence, proper-coloring and injective-labeling
   embeddings, injective palette relabeling, isomorphism pullback, constant-color sufficiency, and
   the fundamental color-degree congruence `G.degree v ≡ C.colorDegree v [MOD k]`.
3. **Mod-$k$ colorability and mod-$k$ chromatic index (`SimpleGraph.IsModEdgeColorable`,
   `SimpleGraph.modEdgeChromaticIndex`)**: the `ℕ∞`-valued infimum of `n : ℕ` for which `G` admits
   a $1 \bmod k$ edge coloring with palette `Fin n`. Establishes threshold characterizations,
   isomorphism invariance, Vizing and line-graph chromatic bounds, disjoint union / subgraph
   splitting (`isModEdgeColorable_of_sdiff`, `isModEdgeColorable_add_one_of_forall_modEq_one`),
   total edge-count bounds, finite attainment, and the local lower bound
   `(k : ℕ∞) ≤ G.modEdgeChromaticIndex k` for nonempty `$0_k$-graphs`.
4. **Vertex-partition degree-sum identities**: relating vertex-part degree sums in a finite graph
   to the bipartite cut `G.between X Y` and induced subgraphs `G.induce X`, `G.induce Y`.
5. **Conjecture predicate (`SimpleGraph.BotlerColucciKohayakawaConjecture`)**: canonical `Prop`
   stating existence of an absolute constant `C : ℕ` with `χ'_k(G) ≤ k + C` for all `k ≥ 2` and
   all finite graphs, with a universe-polymorphic characterization.
6. **Exact benchmarks and subgraph non-monotonicity**: exact evaluations $\chi'_k(K_2) = 1$,
   $\chi'_k(K_3) = 3$, $\chi'_k(K_{1,k}) = k$, and $\chi'_k(K_{1,k+1}) = 1$ for $k \ge 2$,
   witnessing that $\chi'_k$ is **not** monotone under induced or spanning subgraphs.

## Main declarations

- `SimpleGraph.IsZeroModGraph`, `SimpleGraph.isZeroModGraph_iff_forall_degree`,
  `SimpleGraph.Iso.isZeroModGraph_iff`, `SimpleGraph.IsZeroModGraph.sup_of_disjoint`
- `SimpleGraph.EdgeLabeling.IsModEdgeColoring`,
  `SimpleGraph.EdgeLabeling.isModEdgeColoring_iff_degree`,
  `SimpleGraph.EdgeLabeling.IsModEdgeColoring.degree_modEq_colorDegree`,
  `SimpleGraph.EdgeLabeling.IsModEdgeColoring.le_colorDegree_of_isZeroModGraph`
- `SimpleGraph.IsModEdgeColorable`, `SimpleGraph.isModEdgeColorable_of_sdiff`,
  `SimpleGraph.isModEdgeColorable_add_one_of_forall_modEq_one`
- `SimpleGraph.modEdgeChromaticIndex`, `SimpleGraph.modEdgeChromaticIndex_le_iff`,
  `SimpleGraph.modEdgeChromaticIndex_le_chromaticNumber_lineGraph`,
  `SimpleGraph.modEdgeChromaticIndex_le_maxDegree_add_one`,
  `SimpleGraph.le_modEdgeChromaticIndex_of_isZeroModGraph`
- `SimpleGraph.sum_degree_eq_card_edgeFinset_between_add_two_mul_induce`,
  `SimpleGraph.sum_degree_sub_sum_degree_eq_two_mul_induce`
- `SimpleGraph.BotlerColucciKohayakawaConjecture`,
  `SimpleGraph.botlerColucciKohayakawaConjecture_iff_forall_fintype`
- `SimpleGraph.modEdgeChromaticIndex_top_fin_two`,
  `SimpleGraph.modEdgeChromaticIndex_top_fin_three`, `SimpleGraph.modEdgeChromaticIndex_starGraph`,
  `SimpleGraph.modEdgeChromaticIndex_starGraph_succ`,
  `SimpleGraph.not_mono_modEdgeChromaticIndex`

## References

- N. Alon, S. Friedland, and G. Kalai, *Every 4-regular graph plus an edge contains a 3-regular
  subgraph*, J. Combin. Theory Ser. B 37 (1984), 92–93, DOI:10.1016/0095-8956(84)90048-0.
- F. Botler, L. Colucci, and Y. Kohayakawa, *The mod-$k$ chromatic index of graphs is
  $O(k)$*, J. Graph Theory 102 (2023), 197–200.
- C. Thomassen, *Graph decomposition with applications to subdivisions and path systems modulo
  k*, J. Graph Theory 7 (1983), 261–271, DOI:10.1002/jgt.3190070215.
* Oothan Nweit, Daqing Yang, *On the mod $k$ chromatic index of graphs*, arXiv:2403.03614 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Zero-Mod-$k$ Graphs -/

section ZeroModGraph

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A simple graph `G` is a **`$0_k$-graph`** (`IsZeroModGraph G k`) if every vertex has a finite
neighborhood whose cardinality is divisible by `k`. -/
@[expose] def IsZeroModGraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard

/-- Definitional expansion of `SimpleGraph.IsZeroModGraph`. -/
lemma isZeroModGraph_def (G : SimpleGraph V) (k : ℕ) :
    G.IsZeroModGraph k = ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  rfl

/-- Logical characterization of `SimpleGraph.IsZeroModGraph`. -/
@[grind =]
theorem isZeroModGraph_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsZeroModGraph k ↔ ∀ v : V, (G.neighborSet v).Finite ∧ k ∣ (G.neighborSet v).ncard :=
  Iff.rfl

/-- For a locally finite graph, `G.IsZeroModGraph k` iff `k ∣ G.degree v` at every vertex. -/
theorem isZeroModGraph_iff_forall_degree [G.LocallyFinite] :
    G.IsZeroModGraph k ↔ ∀ v : V, k ∣ G.degree v := by
  refine forall_congr' fun v ↦ ?_
  simp [Set.toFinite, SimpleGraph.ncard_neighborSet]

/-- For a locally finite graph, `G.IsZeroModGraph k` iff `G.degree v ≡ 0 [MOD k]` for all `v`. -/
theorem isZeroModGraph_iff_forall_modEq_zero [G.LocallyFinite] :
    G.IsZeroModGraph k ↔ ∀ v : V, G.degree v ≡ 0 [MOD k] := by
  rw [isZeroModGraph_iff_forall_degree]
  exact forall_congr' fun _ ↦ Nat.modEq_zero_iff_dvd.symm

/-- Every vertex degree in a locally finite `$0_k$-graph` is divisible by `k`. -/
theorem IsZeroModGraph.degree_dvd [G.LocallyFinite] (h : G.IsZeroModGraph k) (v : V) :
    k ∣ G.degree v :=
  (isZeroModGraph_iff_forall_degree.mp h) v

/-- Every vertex degree in a locally finite `$0_k$-graph` satisfies `G.degree v ≡ 0 [MOD k]`. -/
theorem IsZeroModGraph.modEq_zero [G.LocallyFinite] (h : G.IsZeroModGraph k) (v : V) :
    G.degree v ≡ 0 [MOD k] :=
  Nat.modEq_zero_iff_dvd.mpr (h.degree_dvd v)

/-- The edgeless graph `⊥` is a `$0_k$-graph` for every `k : ℕ`. -/
@[simp]
theorem isZeroModGraph_bot (V : Type*) (k : ℕ) : (⊥ : SimpleGraph V).IsZeroModGraph k := by
  intro v
  simp

/-- Every locally finite graph is a `$0_1$-graph`. -/
@[simp]
theorem isZeroModGraph_one (G : SimpleGraph V) [G.LocallyFinite] : G.IsZeroModGraph 1 :=
  isZeroModGraph_iff_forall_degree.mpr fun _ ↦ one_dvd _

/-- Graph isomorphisms preserve and reflect `IsZeroModGraph`. -/
theorem Iso.isZeroModGraph_iff {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.IsZeroModGraph k ↔ G'.IsZeroModGraph k := by
  have himg : ∀ v : V, e '' G.neighborSet v = G'.neighborSet (e v) := by
    intro v
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
    · intro hw
      refine ⟨e.symm w, e.map_rel_iff.mp ?_, e.apply_symm_apply w⟩
      simpa using hw
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := e.surjective w
    obtain ⟨hfin, hdvd⟩ := h v
    refine ⟨(himg v) ▸ hfin.image e, ?_⟩
    rw [← himg v, Set.ncard_image_of_injective _ e.injective]
    exact hdvd
  · intro h v
    obtain ⟨hfin, hdvd⟩ := h (e v)
    rw [← himg v] at hfin hdvd
    exact ⟨Set.Finite.of_finite_image hfin e.injective.injOn,
      by rwa [Set.ncard_image_of_injective _ e.injective] at hdvd⟩

/-- The edge-disjoint union of two `$0_k$-graphs` is a `$0_k$-graph`. -/
theorem IsZeroModGraph.sup_of_disjoint {G₁ G₂ : SimpleGraph V} (hdisj : Disjoint G₁ G₂)
    (h₁ : G₁.IsZeroModGraph k) (h₂ : G₂.IsZeroModGraph k) :
    (G₁ ⊔ G₂).IsZeroModGraph k := by
  intro v
  have hdisj_v : Disjoint (G₁.neighborSet v) (G₂.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hw1 hw2
    have hinf : (G₁ ⊓ G₂).Adj v w := ⟨hw1, hw2⟩
    rw [disjoint_iff.mp hdisj] at hinf
    exact hinf
  have hunion : (G₁ ⊔ G₂).neighborSet v = G₁.neighborSet v ∪ G₂.neighborSet v := by
    ext w
    simp [mem_neighborSet]
  rw [hunion, Set.ncard_union_eq hdisj_v (h₁ v).1 (h₂ v).1]
  exact ⟨(h₁ v).1.union (h₂ v).1, Nat.dvd_add (h₁ v).2 (h₂ v).2⟩

end ZeroModGraph

/-! ### 2. Modular Edge Colorings and Color-Degree Congruence -/

namespace EdgeLabeling

section Basic

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge labeling `C : G.EdgeLabeling α` is a *`1 mod k` edge coloring* of `G` if, in every
color class `C.labelGraph c`, every vertex incident to at least one edge of color `c` has a finite
neighborhood of cardinality congruent to `1` modulo `k`. -/
@[expose] def IsModEdgeColoring (C : G.EdgeLabeling α) (k : ℕ) : Prop :=
  ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
    ((C.labelGraph c).neighborSet v).Finite ∧ ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k]

/-- Definitional expansion of `EdgeLabeling.IsModEdgeColoring`. -/
lemma isModEdgeColoring_def (C : G.EdgeLabeling α) (k : ℕ) :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

/-- Characterization of `EdgeLabeling.IsModEdgeColoring`. -/
@[grind =]
theorem isModEdgeColoring_iff {C : G.EdgeLabeling α} {k : ℕ} :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), ((C.labelGraph c).neighborSet v).Nonempty →
        ((C.labelGraph c).neighborSet v).Finite ∧
          ((C.labelGraph c).neighborSet v).ncard ≡ 1 [MOD k] :=
  Iff.rfl

/-- On a finite simple graph with decidable adjacency and decidable palette equality, `C` is a
`1 mod k` edge coloring iff every nonzero degree in each color class `C.labelGraph c` satisfies
`(C.labelGraph c).degree v ≡ 1 [MOD k]`. -/
theorem isModEdgeColoring_iff_degree [Fintype V] [DecidableRel G.Adj] [DecidableEq α]
    {C : G.EdgeLabeling α} {k : ℕ} :
    C.IsModEdgeColoring k ↔
      ∀ (c : α) (v : V), (C.labelGraph c).degree v ≠ 0 →
        (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  have hncard : ∀ (c : α) (v : V),
      ((C.labelGraph c).neighborSet v).ncard = (C.labelGraph c).degree v := fun c v ↦ by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hne : ∀ (c : α) (v : V),
      ((C.labelGraph c).neighborSet v).Nonempty ↔ (C.labelGraph c).degree v ≠ 0 := fun c v ↦ by
    rw [← Nat.pos_iff_ne_zero, degree_pos_iff_exists_adj]
    exact Iff.rfl
  refine ⟨fun h c v hdeg ↦ ?_, fun h c v hne' ↦ ⟨Set.toFinite _, ?_⟩⟩
  · rw [← hncard c v]
    exact (h c v ((hne c v).mpr hdeg)).2
  · rw [hncard c v]
    exact h c v ((hne c v).mp hne')

/-- In a `1 mod k` edge coloring, every positive monochromatic degree `(C.labelGraph c).degree v`
is congruent to `1` modulo `k`. -/
theorem IsModEdgeColoring.degree_modEq_one {C : G.EdgeLabeling α} {k : ℕ}
    (hC : C.IsModEdgeColoring k) (c : α) (v : V) [Fintype ((C.labelGraph c).neighborSet v)]
    (hpos : 0 < (C.labelGraph c).degree v) : (C.labelGraph c).degree v ≡ 1 [MOD k] := by
  have hne : ((C.labelGraph c).neighborSet v).Nonempty := by
    rwa [← Set.ncard_pos (Set.toFinite _), SimpleGraph.ncard_neighborSet]
  have h := (hC c v hne).2
  rwa [SimpleGraph.ncard_neighborSet] at h

/-- Post-composing a `1 mod k` edge coloring with an injective map on colors preserves `1 mod k`
edge-colorings. -/
theorem IsModEdgeColoring.compRight_of_injective {C : G.EdgeLabeling α} {k : ℕ}
    (hC : C.IsModEdgeColoring k) {f : α → β} (hf : Function.Injective f) :
    (C.compRight f).IsModEdgeColoring k := by
  intro b v ⟨u, hu⟩
  obtain ⟨hvu, hcol⟩ := (labelGraph_adj v u).mp hu
  set a : α := C ⟨s(v, u), hvu⟩
  have hlg : (C.compRight f).labelGraph b = C.labelGraph a := by
    ext x y
    simp only [labelGraph_adj, compRight_apply, ← hcol, hf.eq_iff]
    rfl
  rw [hlg]
  exact hC a v ⟨u, (labelGraph_adj v u).mpr ⟨hvu, rfl⟩⟩

/-- Post-composing with an injective color map preserves and reflects `IsModEdgeColoring`. -/
@[simp]
theorem isModEdgeColoring_compRight_iff_of_injective {C : G.EdgeLabeling α} {k : ℕ}
    {f : α → β} (hf : Function.Injective f) :
    (C.compRight f).IsModEdgeColoring k ↔ C.IsModEdgeColoring k := by
  refine ⟨fun h c v hne ↦ ?_, fun h ↦ h.compRight_of_injective hf⟩
  have hgraph : (C.compRight f).labelGraph (f c) = C.labelGraph c := by
    ext x y
    simp [EdgeLabeling.labelGraph_adj, hf.eq_iff]
  simpa [hgraph] using h (f c) v (by simpa [hgraph] using hne)

private lemma labelGraph_pullback_neighborSet_eq_image {G' : SimpleGraph W}
    (e : G ≃g G') (C : G'.EdgeLabeling α) (c : α) (v : V) :
    e '' ((C.pullback e.toHom).labelGraph c).neighborSet v =
      (C.labelGraph c).neighborSet (e v) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at hu ⊢
    obtain ⟨huv, hcol⟩ := hu
    exact ⟨e.map_rel_iff.mpr huv, hcol⟩
  · intro hw
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at hw
    obtain ⟨hw', hcol⟩ := hw
    have huv : G.Adj v (e.symm w) := e.map_rel_iff.mp (by simpa using hw')
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_neighborSet, EdgeLabeling.labelGraph_adj]
    refine ⟨huv, ?_⟩
    change C ⟨s(e v, e (e.symm w)), e.map_rel_iff.mpr huv⟩ = c
    simpa [e.apply_symm_apply w] using hcol

/-- Pulling back a `1 mod k` edge coloring along a graph isomorphism yields a `1 mod k` edge
coloring. -/
theorem IsModEdgeColoring.pullback_of_iso {C : G.EdgeLabeling α} {k : ℕ}
    (hC : C.IsModEdgeColoring k) (φ : H ≃g G) :
    (C.pullback φ.toHom).IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  have himg := labelGraph_pullback_neighborSet_eq_image φ C c v
  obtain ⟨hvu, hcol⟩ := (labelGraph_adj v u).mp hu
  have hadjG : (C.labelGraph c).Adj (φ v) (φ u) :=
    (labelGraph_adj (φ v) (φ u)).mpr ⟨φ.map_rel_iff.mpr hvu, hcol⟩
  obtain ⟨hfin, hmod⟩ := hC c (φ v) ⟨φ u, hadjG⟩
  rw [← himg] at hfin hmod
  exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hfin,
    (Set.ncard_image_of_injective _ φ.injective) ▸ hmod⟩

/-- Graph isomorphisms preserve and reflect `IsModEdgeColoring` under pullback. -/
theorem Iso.isModEdgeColoring_pullback_iff {G' : SimpleGraph W} (e : G ≃g G')
    (C : G'.EdgeLabeling α) (k : ℕ) :
    (C.pullback e.toHom).IsModEdgeColoring k ↔ C.IsModEdgeColoring k := by
  constructor
  · intro h c w hne
    obtain ⟨v, rfl⟩ := e.surjective w
    have himg := labelGraph_pullback_neighborSet_eq_image e C c v
    have hne' : (((C.pullback e.toHom).labelGraph c).neighborSet v).Nonempty := by
      obtain ⟨u, hu⟩ := hne
      rw [← himg] at hu
      obtain ⟨z, hz, _⟩ := hu
      exact ⟨z, hz⟩
    obtain ⟨hfin, hmod⟩ := h c v hne'
    refine ⟨himg ▸ hfin.image e, ?_⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
    exact hmod
  · intro h
    exact h.pullback_of_iso e

/-- Every proper edge coloring is a `1 mod k` edge coloring for every modulus `k : ℕ`. -/
theorem isModEdgeColoring_of_isProperEdgeColoring {C : G.EdgeLabeling α}
    (hC : G.IsProperEdgeColoring C) (k : ℕ) : C.IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  obtain ⟨hvu, hucol⟩ := (labelGraph_adj v u).mp hu
  have hns : (C.labelGraph c).neighborSet v = {u} := by
    ext w
    simp only [mem_neighborSet, labelGraph_adj, Set.mem_singleton_iff]
    exact ⟨fun ⟨hvw, hwcol⟩ ↦ isProperEdgeColoring_iff_forall_adj.mp hC v w u hvw hvu
      (hwcol.trans hucol.symm), fun h ↦ h ▸ ⟨hvu, hucol⟩⟩
  rw [hns]
  exact ⟨Set.finite_singleton u, by rw [Set.ncard_singleton]⟩

/-- Any injective edge labeling is a `1 mod k` edge coloring for every modulus `k : ℕ`. -/
theorem isModEdgeColoring_of_injective {C : G.EdgeLabeling α}
    (hC : Function.Injective C) (k : ℕ) : C.IsModEdgeColoring k := by
  have hprop : G.IsProperEdgeColoring C := fun _ _ hadj heq ↦ hadj.ne (hC heq)
  exact isModEdgeColoring_of_isProperEdgeColoring hprop k

/-- Every edge labeling on the edgeless graph `⊥` is vacuously a `1 mod k` edge coloring. -/
@[simp]
theorem isModEdgeColoring_bot (C : (⊥ : SimpleGraph V).EdgeLabeling α) (k : ℕ) :
    C.IsModEdgeColoring k := by
  intro c v ⟨u, hu⟩
  exact False.elim (by simpa using C.labelGraph_le hu)

/-- Every edge labeling on a locally finite graph is a `1 mod 1` edge coloring. -/
theorem isModEdgeColoring_one (C : G.EdgeLabeling α) [G.LocallyFinite] :
    C.IsModEdgeColoring 1 := by
  intro c v _
  exact ⟨(Set.toFinite (G.neighborSet v)).subset (SimpleGraph.neighborSet_mono C.labelGraph_le v),
    Nat.modEq_one⟩

/-- A monochromatic edge labeling of `G` is a `1 mod k` edge coloring whenever every active vertex
of `G` has finite neighborhood of cardinality congruent to `1` modulo `k`. -/
theorem isModEdgeColoring_const_of_degree_modEq_one {k : ℕ} {a : α}
    (hG : ∀ v : V, (G.neighborSet v).Nonempty →
      (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≡ 1 [MOD k]) :
    EdgeLabeling.IsModEdgeColoring (fun _ : G.edgeSet ↦ a : G.EdgeLabeling α) k := by
  let C₀ : G.EdgeLabeling α := fun _ ↦ a
  change C₀.IsModEdgeColoring k
  intro c v ⟨u, hu⟩
  obtain ⟨hvu, hca⟩ := (labelGraph_adj v u).mp ((mem_neighborSet _ v u).mp hu)
  have hlg : C₀.labelGraph c = G := by
    ext x y
    rw [labelGraph_adj]
    exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, hca⟩⟩
  rw [hlg]
  exact hG v ⟨u, hvu⟩

end Basic

section Congruence

variable {V K : Type*} {G : SimpleGraph V}

/-- The monochromatic neighborhoods `(C.labelGraph c).neighborSet v` partition `G.neighborSet v`. -/
lemma iUnion_neighborSet_labelGraph (C : G.EdgeLabeling K) (v : V) :
    (⋃ c : K, (C.labelGraph c).neighborSet v) = G.neighborSet v := by
  ext u
  simp only [Set.mem_iUnion, mem_neighborSet, EdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨C ⟨s(v, u), h⟩, h, rfl⟩⟩

/-- Distinct colors yield disjoint monochromatic neighborhoods at every vertex. -/
lemma pairwiseDisjoint_neighborSet_labelGraph (C : G.EdgeLabeling K) (v : V) :
    Pairwise fun c₁ c₂ : K ↦
      Disjoint ((C.labelGraph c₁).neighborSet v) ((C.labelGraph c₂).neighborSet v) := by
  intro c₁ c₂ hne
  rw [Set.disjoint_left]
  intro u h1 h2
  rw [mem_neighborSet, EdgeLabeling.labelGraph_adj] at h1 h2
  exact hne (h1.2.symm.trans h2.2)

private lemma sum_ncard_neighborSet_incidentColorSet_eq_degree [G.LocallyFinite]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c ∈ (C.finite_incidentColorSet v).toFinset, ((C.labelGraph c).neighborSet v).ncard =
      G.degree v := by
  classical
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hfin : ∀ c : K, ((C.labelGraph c).neighborSet v).Finite := fun c ↦
    (Set.toFinite (G.neighborSet v)).subset (SimpleGraph.neighborSet_mono C.labelGraph_le v)
  have hsub : ∀ c : K, ((C.labelGraph c).neighborSet v).ncard =
      ((hfin c).toFinset : Finset V).card := fun c ↦ by
    rw [← Set.ncard_coe_finset, (hfin c).coe_toFinset]
  have hpart : G.neighborFinset v = S.biUnion fun c ↦ (hfin c).toFinset := by
    ext u
    simp only [mem_neighborFinset, Finset.mem_biUnion, Set.Finite.mem_toFinset,
      mem_neighborSet, EdgeLabeling.labelGraph_adj, S]
    constructor
    · intro huv
      exact ⟨C.get v u huv, C.mem_incidentColorSet_of_adj huv, huv, rfl⟩
    · rintro ⟨_, _, huv, _⟩
      exact huv
  have hdisj : (S : Set K).PairwiseDisjoint fun c ↦ (hfin c).toFinset := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact (Set.disjoint_left.mp (C.pairwiseDisjoint_neighborSet_labelGraph v hne)) h1 h2
  calc ∑ c ∈ S, ((C.labelGraph c).neighborSet v).ncard
      = ∑ c ∈ S, ((hfin c).toFinset : Finset V).card := Finset.sum_congr rfl fun c _ ↦ hsub c
    _ = (S.biUnion fun c ↦ (hfin c).toFinset).card := (Finset.card_biUnion hdisj).symm
    _ = (G.neighborFinset v).card := by rw [← hpart]
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- In a locally finite graph with a finite color palette, the sum of monochromatic neighborhood
cardinalities at `v` equals `G.degree v`. -/
theorem sum_ncard_neighborSet_labelGraph_eq_degree [G.LocallyFinite] [Fintype K]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c : K, ((C.labelGraph c).neighborSet v).ncard = G.degree v := by
  classical
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hzero : ∀ c ∈ Finset.univ, c ∉ S → ((C.labelGraph c).neighborSet v).ncard = 0 := by
    intro c _ hcS
    rw [Set.Finite.mem_toFinset, EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj,
      not_exists] at hcS
    have hemp : (C.labelGraph c).neighborSet v = ∅ := by
      ext u
      simp [hcS u]
    simp [hemp]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  exact C.sum_ncard_neighborSet_incidentColorSet_eq_degree v

/-- Decidable-degree form of `EdgeLabeling.sum_ncard_neighborSet_labelGraph_eq_degree`. -/
theorem sum_degree_labelGraph_eq_degree [Fintype V] [DecidableRel G.Adj] [Fintype K] [DecidableEq K]
    (C : G.EdgeLabeling K) (v : V) :
    ∑ c : K, (C.labelGraph c).degree v = G.degree v := by
  simpa [SimpleGraph.ncard_neighborSet] using C.sum_ncard_neighborSet_labelGraph_eq_degree v

private lemma sum_modEq_card_of_forall_modEq {ι : Type*} (s : Finset ι) {f : ι → ℕ} {k : ℕ}
    (hf : ∀ x ∈ s, f x ≡ 1 [MOD k]) : ∑ x ∈ s, f x ≡ s.card [MOD k] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm s.card 1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- **Color-degree congruence**: in a `1 mod k` edge coloring of a locally finite graph, the graph
degree of every vertex `v` is congruent modulo `k` to the number `C.colorDegree v` of colors
appearing at `v`. -/
theorem IsModEdgeColoring.degree_modEq_colorDegree [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModEdgeColoring k) (v : V) :
    G.degree v ≡ C.colorDegree v [MOD k] := by
  rw [← C.sum_ncard_neighborSet_incidentColorSet_eq_degree v]
  let S : Finset K := (C.finite_incidentColorSet v).toFinset
  have hmod : ∑ c ∈ S, ((C.labelGraph c).neighborSet v).ncard ≡ S.card [MOD k] := by
    refine sum_modEq_card_of_forall_modEq S fun c hc ↦ ?_
    have hc_inc : c ∈ C.incidentColorSet v := (C.finite_incidentColorSet v).mem_toFinset.mp hc
    obtain ⟨u, hu⟩ := EdgeLabeling.mem_incidentColorSet_iff_labelGraph_adj.mp hc_inc
    exact (hC c v ⟨u, hu⟩).2
  have hS_card : S.card = C.colorDegree v := by
    rw [EdgeLabeling.colorDegree_def, ← Set.ncard_coe_finset S,
      (C.finite_incidentColorSet v).coe_toFinset]
  rwa [hS_card] at hmod

/-- In a `1 mod k` edge coloring of a locally finite `$0_k$-graph`, `k` divides `C.colorDegree v`
at every vertex `v`. -/
theorem IsModEdgeColoring.dvd_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModEdgeColoring k) (hG : G.IsZeroModGraph k)
    (v : V) : k ∣ C.colorDegree v :=
  Nat.modEq_zero_iff_dvd.mp ((hC.degree_modEq_colorDegree v).symm.trans (hG.modEq_zero v))

/-- In a `1 mod k` edge coloring (`0 < k`) of a locally finite `$0_k$-graph`, every nonisolated
vertex sees at least `k` distinct colors (`k ≤ C.colorDegree v`). -/
theorem IsModEdgeColoring.le_colorDegree_of_isZeroModGraph [G.LocallyFinite]
    {C : G.EdgeLabeling K} {k : ℕ} (hC : C.IsModEdgeColoring k) (hG : G.IsZeroModGraph k)
    {v : V} (hv : 0 < G.degree v) : k ≤ C.colorDegree v := by
  have hdvd : k ∣ C.colorDegree v := hC.dvd_colorDegree_of_isZeroModGraph hG v
  have hpos : 0 < C.colorDegree v := by
    have hne : (G.neighborSet v).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : G.degree v = 0 := by rw [← SimpleGraph.ncard_neighborSet, hemp, Set.ncard_empty]
      omega
    obtain ⟨u, hu⟩ := hne
    exact (Set.ncard_pos (C.finite_incidentColorSet v)).mpr ⟨_, C.mem_incidentColorSet_of_adj hu⟩
  exact Nat.le_of_dvd hpos hdvd

end Congruence

end EdgeLabeling

/-! ### 3. Mod-$k$ Colorability and the Mod-$k$ Chromatic Index -/

section ColorableAndIndex

variable {V W : Type*}

/-- A simple graph `G` is *`1 mod k` `n`-edge-colorable* if it admits a `1 mod k` edge coloring
with color palette `Fin n`. -/
@[expose] def IsModEdgeColorable (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k

/-- Definitional expansion of `SimpleGraph.IsModEdgeColorable`. -/
lemma isModEdgeColorable_def (G : SimpleGraph V) (k n : ℕ) :
    G.IsModEdgeColorable k n ↔ ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsModEdgeColorable`. -/
@[grind =]
theorem isModEdgeColorable_iff {G : SimpleGraph V} {k n : ℕ} :
    G.IsModEdgeColorable k n ↔ ∃ C : G.EdgeLabeling (Fin n), C.IsModEdgeColoring k :=
  Iff.rfl

/-- Increasing the color budget preserves `IsModEdgeColorable`. -/
theorem IsModEdgeColorable.mono_colors {G : SimpleGraph V} {k m n : ℕ}
    (h : G.IsModEdgeColorable k m) (hmn : m ≤ n) : G.IsModEdgeColorable k n :=
  let ⟨C, hC⟩ := h
  ⟨C.compRight (Fin.castLE hmn), hC.compRight_of_injective (Fin.castLE_injective hmn)⟩

/-- Any `1 mod k` edge coloring with a finite palette `K` yields `1 mod k`
`(Fintype.card K)`-edge-colorability. -/
theorem EdgeLabeling.IsModEdgeColoring.isModEdgeColorable {G : SimpleGraph V} {K : Type*}
    [Fintype K] {k : ℕ} {C : G.EdgeLabeling K} (hC : C.IsModEdgeColoring k) :
    G.IsModEdgeColorable k (Fintype.card K) :=
  ⟨C.compRight (Fintype.equivFin K), hC.compRight_of_injective (Fintype.equivFin K).injective⟩

/-- A graph is `1 mod k` `0`-edge-colorable if and only if it is edgeless (`G = ⊥`). -/
@[simp]
theorem isModEdgeColorable_zero_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsModEdgeColorable k 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨C, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro huv
    exact Fin.elim0 (C ⟨s(u, v), huv⟩)
  · subst h
    exact ⟨fun e ↦ False.elim (by simpa using e.property), EdgeLabeling.isModEdgeColoring_bot _ k⟩

/-- Graph isomorphisms preserve and reflect `IsModEdgeColorable`. -/
theorem Iso.isModEdgeColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k n : ℕ} : G.IsModEdgeColorable k n ↔ H.IsModEdgeColorable k n :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.symm.toHom, hC.pullback_of_iso φ.symm⟩,
    fun ⟨C, hC⟩ ↦ ⟨C.pullback φ.toHom, hC.pullback_of_iso φ⟩⟩

/-- Every proper edge coloring with palette `Fin n` induces `1 mod k` `n`-edge-colorability. -/
theorem isModEdgeColorable_of_isProperEdgeColoring {G : SimpleGraph V} {n : ℕ}
    {C : G.EdgeLabeling (Fin n)} (hC : G.IsProperEdgeColoring C) (k : ℕ) :
    G.IsModEdgeColorable k n :=
  ⟨C, EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring hC k⟩

/-- Proper `n`-colorability of `G.lineGraph` implies `1 mod k` `n`-edge-colorability of `G`. -/
theorem isModEdgeColorable_of_colorable_lineGraph {G : SimpleGraph V} {n : ℕ}
    (h : G.lineGraph.Colorable n) (k : ℕ) : G.IsModEdgeColorable k n := by
  obtain ⟨C, hC⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp h
  exact ⟨C, EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring hC k⟩

/-- The edgeless graph `⊥` is `1 mod k` `0`-edge-colorable. -/
theorem isModEdgeColorable_bot (k : ℕ) : (⊥ : SimpleGraph V).IsModEdgeColorable k 0 :=
  ⟨fun e ↦ False.elim (by simpa using e.property), EdgeLabeling.isModEdgeColoring_bot _ k⟩

/-- By Vizing's theorem, every finite simple graph is `1 mod k` `(G.maxDegree + 1)`-edge-colorable.
-/
theorem isModEdgeColorable_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : G.IsModEdgeColorable k (G.maxDegree + 1) :=
  isModEdgeColorable_of_colorable_lineGraph G.colorable_lineGraph_maxDegree_add_one k

/-- Any finite simple graph is `1 mod k` `#G.edgeFinset`-edge-colorable (giving each edge its own
color). -/
theorem isModEdgeColorable_card_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : G.IsModEdgeColorable k #G.edgeFinset := by
  let e : G.edgeSet ≃ Fin #G.edgeFinset :=
    Fintype.equivFinOfCardEq (by simp [edgeFinset_card])
  exact ⟨(fun x ↦ e x : G.EdgeLabeling (Fin #G.edgeFinset)),
    EdgeLabeling.isModEdgeColoring_of_isProperEdgeColoring
      (fun _ _ hadj hcol ↦ hadj.ne (e.injective hcol)) k⟩

/-- Any finite graph is `1 mod k` `G.edgeSet.ncard`-edge-colorable (by assigning distinct colors
to all edges). -/
theorem isModEdgeColorable_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModEdgeColorable k G.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have heq : Fintype.card G.edgeSet = G.edgeSet.ncard := by
    rw [card_edgeSet, ← coe_edgeFinset, Set.ncard_coe_finset]
  let e : G.edgeSet ≃ Fin G.edgeSet.ncard := Fintype.equivFinOfCardEq heq
  exact ⟨(e : G.edgeSet → Fin G.edgeSet.ncard),
    EdgeLabeling.isModEdgeColoring_of_injective e.injective k⟩

/-- Every simple graph on a finite vertex type admits a `1 mod k` edge coloring with finitely many
colors. -/
theorem exists_isModEdgeColorable_of_finite [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ n : ℕ, G.IsModEdgeColorable k n := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨#G.edgeFinset, G.isModEdgeColorable_card_edgeFinset k⟩

private lemma mem_edgeSet_sdiff {G H : SimpleGraph V} {e : Sym2 V} :
    e ∈ (G \ H).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ H.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ x y => simp only [mem_edgeSet, sdiff_adj]

/-- **Disjoint-palette edge-coloring union**: if `H ≤ G`, `H` is `1 mod k` `n₁`-edge-colorable,
and `G \ H` is `1 mod k` `n₂`-edge-colorable, then `G` is `1 mod k` `(n₁ + n₂)`-edge-colorable. -/
theorem isModEdgeColorable_of_sdiff {H G : SimpleGraph V} {k n₁ n₂ : ℕ} (hHG : H ≤ G)
    (hH : H.IsModEdgeColorable k n₁) (hdiff : (G \ H).IsModEdgeColorable k n₂) :
    G.IsModEdgeColorable k (n₁ + n₂) := by
  classical
  obtain ⟨C₁, hC₁⟩ := hH
  obtain ⟨C₂, hC₂⟩ := hdiff
  let C : G.EdgeLabeling (Fin n₁ ⊕ Fin n₂) := fun e ↦
    if h : e.val ∈ H.edgeSet then Sum.inl (C₁ ⟨e.val, h⟩)
    else Sum.inr (C₂ ⟨e.val, mem_edgeSet_sdiff.mpr ⟨e.property, h⟩⟩)
  have hC : C.IsModEdgeColoring k := by
    intro c v ⟨u, hu⟩
    cases c with
    | inl a =>
      have hlg : C.labelGraph (Sum.inl a) = C₁.labelGraph a := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
        dsimp only [C]
        split_ifs with hxyH
        · exact ⟨fun ⟨_, ha⟩ ↦ ⟨hxyH, Sum.inl.inj ha⟩,
            fun ⟨_, ha⟩ ↦ ⟨hHG hxyH, congrArg Sum.inl ha⟩⟩
        · exact ⟨fun ⟨_, hbad⟩ ↦ hbad.elim, fun ⟨h1, _⟩ ↦ (hxyH h1).elim⟩
      rw [hlg]
      exact hC₁ a v ⟨u, hlg ▸ hu⟩
    | inr b =>
      have hlg : C.labelGraph (Sum.inr b) = C₂.labelGraph b := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
        dsimp only [C]
        split_ifs with hxyH
        · exact ⟨fun ⟨_, hbad⟩ ↦ hbad.elim, fun ⟨hdiff', _⟩ ↦ (hdiff'.2 hxyH).elim⟩
        · exact ⟨fun ⟨hxyG, hb⟩ ↦ ⟨⟨hxyG, hxyH⟩, Sum.inr.inj hb⟩,
            fun ⟨hdiff', hb⟩ ↦ ⟨hdiff'.1, congrArg Sum.inr hb⟩⟩
      rw [hlg]
      exact hC₂ b v ⟨u, hlg ▸ hu⟩
  exact ⟨C.compRight finSumFinEquiv, hC.compRight_of_injective finSumFinEquiv.injective⟩

/-- **Single-color subgraph absorption**: if `H ≤ G` has all active degrees congruent to `1` modulo
`k` and `G \ H` is `1 mod k` `n`-edge-colorable, then `G` is `1 mod k` `(n + 1)`-edge-colorable.
-/
theorem isModEdgeColorable_add_one_of_forall_modEq_one {H G : SimpleGraph V} {k n : ℕ}
    (hHG : H ≤ G)
    (hH : ∀ v : V, (H.neighborSet v).Nonempty →
      (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k])
    (hdiff : (G \ H).IsModEdgeColorable k n) :
    G.IsModEdgeColorable k (n + 1) := by
  have h1 : H.IsModEdgeColorable k 1 :=
    ⟨fun _ ↦ (0 : Fin 1), EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one hH⟩
  rw [Nat.add_comm]
  exact isModEdgeColorable_of_sdiff hHG h1 hdiff

/-- The *mod `k` edge-chromatic index* $\chi'_k(G) \in \mathbb{N} \cup \{\infty\}$ of a simple
graph `G`: the infimum of all `n : ℕ` for which `G` admits a `1 mod k` edge coloring with palette
`Fin n`. -/
@[expose] noncomputable def modEdgeChromaticIndex (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : G.IsModEdgeColorable k n), (n : ℕ∞)

/-- Definitional expansion of `SimpleGraph.modEdgeChromaticIndex`. -/
lemma modEdgeChromaticIndex_def (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k = ⨅ (n : ℕ) (_ : G.IsModEdgeColorable k n), (n : ℕ∞) :=
  rfl

/-- Characterization of `G.modEdgeChromaticIndex k = sInf {n | G.IsModEdgeColorable k n}` whenever
`G` is `1 mod k` `n`-edge-colorable for some `n`. -/
theorem IsModEdgeColorable.modEdgeChromaticIndex_eq_sInf {G : SimpleGraph V} {k n : ℕ}
    (hn : G.IsModEdgeColorable k n) :
    G.modEdgeChromaticIndex k = sInf {m : ℕ | G.IsModEdgeColorable k m} := by
  rw [ENat.natCast_sInf ⟨n, hn⟩, modEdgeChromaticIndex_def]
  simp only [Set.mem_ofPred_eq]

/-- Any `1 mod k` `n`-edge-coloring witnesses `G.modEdgeChromaticIndex k ≤ n`. -/
theorem IsModEdgeColorable.modEdgeChromaticIndex_le {G : SimpleGraph V} {k n : ℕ}
    (h : G.IsModEdgeColorable k n) : G.modEdgeChromaticIndex k ≤ n := by
  rw [modEdgeChromaticIndex_def]
  exact iInf₂_le n h

/-- `G.modEdgeChromaticIndex k` is finite iff `G` is `1 mod k` `n`-edge-colorable for some `n`. -/
theorem modEdgeChromaticIndex_ne_top_iff_exists {G : SimpleGraph V} {k : ℕ} :
    G.modEdgeChromaticIndex k ≠ ⊤ ↔ ∃ n : ℕ, G.IsModEdgeColorable k n := by
  simp [modEdgeChromaticIndex]

/-- Upper-bound threshold characterization: `G.modEdgeChromaticIndex k ≤ n` holds if and only if
`G` is `1 mod k` `n`-edge-colorable. -/
theorem modEdgeChromaticIndex_le_iff {G : SimpleGraph V} {k n : ℕ} :
    G.modEdgeChromaticIndex k ≤ n ↔ G.IsModEdgeColorable k n := by
  refine ⟨fun h ↦ ?_, IsModEdgeColorable.modEdgeChromaticIndex_le⟩
  have hex : ∃ m : ℕ, G.IsModEdgeColorable k m :=
    modEdgeChromaticIndex_ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  have hne : ({m : ℕ | G.IsModEdgeColorable k m} : Set ℕ).Nonempty := hex
  obtain ⟨m, hm⟩ := hex
  rw [hm.modEdgeChromaticIndex_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem hne).mono_colors h

/-- Lower-bound characterization of `SimpleGraph.modEdgeChromaticIndex`. -/
theorem le_modEdgeChromaticIndex_iff {G : SimpleGraph V} {k n : ℕ} :
    (n : ℕ∞) ≤ G.modEdgeChromaticIndex k ↔ ∀ m < n, ¬ G.IsModEdgeColorable k m := by
  refine ⟨fun h m hm hcol ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.trans hcol.modEdgeChromaticIndex_le
    norm_cast at h1
    omega
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm_eq, hm_lt⟩ : ∃ m : ℕ, (m : ℕ∞) = G.modEdgeChromaticIndex k ∧ m < n := by
      have hne : G.modEdgeChromaticIndex k ≠ ⊤ := (hlt.trans_le le_top).ne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      refine ⟨m, hm, ?_⟩
      rw [← hm] at hlt
      exact_mod_cast hlt
    exact h m hm_lt (modEdgeChromaticIndex_le_iff.mp hm_eq.ge)

/-- Exact natural-number evaluation criterion for `SimpleGraph.modEdgeChromaticIndex`. -/
theorem modEdgeChromaticIndex_eq_iff {G : SimpleGraph V} {k n : ℕ} :
    G.modEdgeChromaticIndex k = n ↔
      G.IsModEdgeColorable k n ∧ ∀ m < n, ¬ G.IsModEdgeColorable k m := by
  rw [le_antisymm_iff, modEdgeChromaticIndex_le_iff, le_modEdgeChromaticIndex_iff]

/-- `G.modEdgeChromaticIndex k = q + 1` iff `G` is `1 mod k` `(q + 1)`-edge-colorable and not
`1 mod k` `q`-edge-colorable. -/
theorem modEdgeChromaticIndex_eq_add_one_iff {G : SimpleGraph V} {k q : ℕ} :
    G.modEdgeChromaticIndex k = q + 1 ↔
      G.IsModEdgeColorable k (q + 1) ∧ ¬ G.IsModEdgeColorable k q := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top q), ← not_le,
    modEdgeChromaticIndex_le_iff, ← Nat.cast_add_one, modEdgeChromaticIndex_le_iff]

/-- `G.modEdgeChromaticIndex k = 0` iff `G = ⊥`. -/
@[simp]
theorem modEdgeChromaticIndex_eq_zero_iff {G : SimpleGraph V} {k : ℕ} :
    G.modEdgeChromaticIndex k = 0 ↔ G = ⊥ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, modEdgeChromaticIndex_le_iff,
    isModEdgeColorable_zero_iff]

/-- Graph isomorphisms preserve `SimpleGraph.modEdgeChromaticIndex`. -/
theorem Iso.modEdgeChromaticIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (k : ℕ) : G.modEdgeChromaticIndex k = H.modEdgeChromaticIndex k := by
  simp only [modEdgeChromaticIndex_def, φ.isModEdgeColorable_iff]

/-- The edgeless graph `⊥` has mod `k` edge-chromatic index `0`. -/
@[simp]
theorem modEdgeChromaticIndex_bot (k : ℕ) : (⊥ : SimpleGraph V).modEdgeChromaticIndex k = 0 :=
  modEdgeChromaticIndex_eq_zero_iff.mpr rfl

/-- On any finite graph, `G.modEdgeChromaticIndex k ≤ G.edgeSet.ncard`. -/
theorem modEdgeChromaticIndex_le_ncard_edgeSet [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k ≤ G.edgeSet.ncard :=
  (G.isModEdgeColorable_ncard_edgeSet k).modEdgeChromaticIndex_le

/-- On any finite graph, `G.modEdgeChromaticIndex k ≠ ⊤`. -/
theorem modEdgeChromaticIndex_ne_top_of_finite [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k ≠ ⊤ :=
  ((G.modEdgeChromaticIndex_le_ncard_edgeSet k).trans_lt (ENat.natCast_lt_top _)).ne

/-- On a finite graph, casting `(G.modEdgeChromaticIndex k).toNat` back to `ℕ∞` recovers
`G.modEdgeChromaticIndex k` without truncation loss. -/
@[simp]
theorem coe_toNat_modEdgeChromaticIndex [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ((G.modEdgeChromaticIndex k).toNat : ℕ∞) = G.modEdgeChromaticIndex k :=
  ENat.natCast_toNat (G.modEdgeChromaticIndex_ne_top_of_finite k)

/-- Every finite graph admits an optimal `1 mod k` edge coloring using
`(G.modEdgeChromaticIndex k).toNat` colors. -/
theorem exists_isModEdgeColorable_toNat [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.IsModEdgeColorable k (G.modEdgeChromaticIndex k).toNat := by
  rw [← modEdgeChromaticIndex_le_iff, G.coe_toNat_modEdgeChromaticIndex k]

/-- The mod `k` edge-chromatic index is bounded above by the ordinary chromatic index
`G.lineGraph.chromaticNumber`. -/
theorem modEdgeChromaticIndex_le_chromaticNumber_lineGraph (G : SimpleGraph V) (k : ℕ) :
    G.modEdgeChromaticIndex k ≤ G.lineGraph.chromaticNumber := by
  by_cases htop : G.lineGraph.chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hcol : G.lineGraph.Colorable n := chromaticNumber_le_iff_colorable.mp hn.symm.le
    exact (isModEdgeColorable_of_colorable_lineGraph hcol k).modEdgeChromaticIndex_le

/-- By Vizing's theorem, every finite simple graph satisfies
`G.modEdgeChromaticIndex k ≤ G.maxDegree + 1`. -/
theorem modEdgeChromaticIndex_le_maxDegree_add_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.modEdgeChromaticIndex k ≤ (G.maxDegree + 1 : ℕ) :=
  (G.isModEdgeColorable_maxDegree_add_one k).modEdgeChromaticIndex_le

/-- Disjoint-edge-set coloring bound: if `H ≤ G` has all active degrees `≡ 1 [MOD k]`, then
`G.modEdgeChromaticIndex k ≤ (G \ H).modEdgeChromaticIndex k + 1`. -/
theorem modEdgeChromaticIndex_le_add_one_of_sdiff {H G : SimpleGraph V} {k : ℕ} (hHG : H ≤ G)
    (hH : ∀ v : V, (H.neighborSet v).Nonempty →
      (H.neighborSet v).Finite ∧ (H.neighborSet v).ncard ≡ 1 [MOD k]) :
    G.modEdgeChromaticIndex k ≤ (G \ H).modEdgeChromaticIndex k + 1 := by
  by_cases htop : (G \ H).modEdgeChromaticIndex k = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hn]
    have hdiff : (G \ H).IsModEdgeColorable k n := modEdgeChromaticIndex_le_iff.mp hn.symm.le
    exact_mod_cast
      (isModEdgeColorable_add_one_of_forall_modEq_one hHG hH hdiff).modEdgeChromaticIndex_le

/-- **Natural lower bound for `$0_k$-graphs`**: any nonempty finite `$0_k$-graph` (`G ≠ ⊥`)
satisfies `(k : ℕ∞) ≤ G.modEdgeChromaticIndex k`. -/
theorem le_modEdgeChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    (k : ℕ∞) ≤ G.modEdgeChromaticIndex k := by
  classical
  have := Fintype.ofFinite V
  rw [le_modEdgeChromaticIndex_iff]
  intro m hm ⟨C, hC⟩
  have hedge : ∃ v w : V, G.Adj v w := by
    by_contra hno
    apply hne
    ext v w
    simpa only [bot_adj, iff_false] using fun h ↦ hno ⟨v, w, h⟩
  obtain ⟨v, w, hvw⟩ := hedge
  have hdeg : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr ⟨w, hvw⟩
  have hle : k ≤ C.colorDegree v := hC.le_colorDegree_of_isZeroModGraph hG hdeg
  have hcard : C.colorDegree v ≤ m := by
    simpa using C.colorDegree_le_card v
  omega

/-- Natural-number form of `SimpleGraph.le_modEdgeChromaticIndex_of_isZeroModGraph` for finite
graphs. -/
theorem le_toNat_modEdgeChromaticIndex_of_isZeroModGraph [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsZeroModGraph k) (hne : G ≠ ⊥) :
    k ≤ (G.modEdgeChromaticIndex k).toNat := by
  rw [← Nat.cast_le (α := ℕ∞), G.coe_toNat_modEdgeChromaticIndex k]
  exact le_modEdgeChromaticIndex_of_isZeroModGraph hG hne

end ColorableAndIndex

/-! ### 4. Vertex-Partition Degree-Sum Identities -/

section PartitionDegreeSum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Vertex-partition degree-sum identity**: in a finite graph `H` with vertex bipartition
`X ⊔ Y = Finset.univ`, the degree sum over `X` equals the number of edges crossing between `X`
and `Y` plus twice the number of edges inside `H.induce (X : Set V)`. -/
theorem sum_degree_eq_card_edgeFinset_between_add_two_mul_induce (H : SimpleGraph V)
    [DecidableRel H.Adj] (X Y : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    ∑ v ∈ X, H.degree v =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (X : Set V)).edgeFinset := by
  classical
  have hdeg_split : ∀ v ∈ X,
      H.degree v =
        (H.between (X : Set V) (Y : Set V)).degree v +
          if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0 := by
    intro v hvX
    have hvnotY : v ∉ Y := Finset.disjoint_left.mp hdisj hvX
    have heq_btw : (H.between (X : Set V) (Y : Set V)).neighborFinset v =
        H.neighborFinset v ∩ Y := by
      ext w
      simp only [mem_neighborFinset, between_adj, Finset.mem_inter, Finset.mem_coe]
      constructor
      · rintro ⟨hadj, ⟨_, hwY⟩ | ⟨hvY, _⟩⟩
        · exact ⟨hadj, hwY⟩
        · exact absurd hvY hvnotY
      · rintro ⟨hadj, hwY⟩
        exact ⟨hadj, Or.inl ⟨hvX, hwY⟩⟩
    have heq_ind :
        #(H.neighborFinset v ∩ X) = (H.induce (X : Set V)).degree ⟨v, hvX⟩ := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        simpa [mem_neighborFinset] using hw.1
      · intro w₁ _ w₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨w, hwX⟩ hw
        rw [mem_neighborFinset] at hw
        exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset H v w).mpr hw, hwX⟩, rfl⟩
    have hpart : H.neighborFinset v = (H.neighborFinset v ∩ Y) ∪ (H.neighborFinset v ∩ X) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      have hw_mem : w ∈ X ∨ w ∈ Y := by
        simpa [huniv] using Finset.mem_union.mp (huniv.symm ▸ Finset.mem_univ w)
      tauto
    have hdisj_v : Disjoint (H.neighborFinset v ∩ Y) (H.neighborFinset v ∩ X) :=
      Finset.disjoint_left.mpr fun w h1 h2 ↦
        Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj_v,
      ← heq_btw, card_neighborFinset_eq_degree, heq_ind]
    simp [hvX]
  calc ∑ v ∈ X, H.degree v
      = ∑ v ∈ X, ((H.between (X : Set V) (Y : Set V)).degree v +
          if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0) :=
          Finset.sum_congr rfl fun v hv ↦ hdeg_split v hv
    _ = ∑ v ∈ X, (H.between (X : Set V) (Y : Set V)).degree v +
          ∑ v ∈ X, (if hv : v ∈ X then (H.induce (X : Set V)).degree ⟨v, hv⟩ else 0) :=
        Finset.sum_add_distrib
    _ = #(H.between (X : Set V) (Y : Set V)).edgeFinset +
          2 * #(H.induce (X : Set V)).edgeFinset := by
        congr 1
        · exact isBipartiteWith_sum_degrees_eq_card_edges
            (between_isBipartiteWith (Finset.disjoint_coe.mpr hdisj))
        · rw [← (H.induce (X : Set V)).sum_degrees_eq_twice_card_edges]
          symm
          refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩)
            (fun x _ ↦ by simp)

/-- **Difference of part degree sums**: in a finite graph `H` with vertex partition
`X ⊔ Y = Finset.univ`, the difference of degree sums over `X` and `Y` equals twice the difference
of induced edge counts `e(H[X]) - e(H[Y])`. -/
theorem sum_degree_sub_sum_degree_eq_two_mul_induce (H : SimpleGraph V) [DecidableRel H.Adj]
    (X Y : Finset V) (hdisj : Disjoint X Y) (huniv : X ∪ Y = Finset.univ) :
    (∑ v ∈ X, (H.degree v : ℤ)) - ∑ v ∈ Y, (H.degree v : ℤ) =
      2 * ((#(H.induce (X : Set V)).edgeFinset : ℤ) -
        #(H.induce (Y : Set V)).edgeFinset) := by
  have hX := sum_degree_eq_card_edgeFinset_between_add_two_mul_induce H X Y hdisj huniv
  have hY := sum_degree_eq_card_edgeFinset_between_add_two_mul_induce H Y X hdisj.symm
    (Finset.union_comm X Y ▸ huniv)
  have hbtw : (H.between (Y : Set V) (X : Set V)).edgeFinset =
      (H.between (X : Set V) (Y : Set V)).edgeFinset := by
    simp [between_comm]
  have hX_z : ∑ v ∈ X, (H.degree v : ℤ) =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (X : Set V)).edgeFinset := by
    exact_mod_cast hX
  have hY_z : ∑ v ∈ Y, (H.degree v : ℤ) =
      #(H.between (X : Set V) (Y : Set V)).edgeFinset +
        2 * #(H.induce (Y : Set V)).edgeFinset := by
    rw [← hbtw]
    exact_mod_cast hY
  linarith

end PartitionDegreeSum

/-! ### 5. The Botler–Colucci–Kohayakawa Conjecture Predicate -/

section Conjecture

universe u

/-- **Botler–Colucci–Kohayakawa additive-constant conjecture** (*J. Graph Theory* 102 (2023),
197–200): the statement that there exists a universal constant `C : ℕ` such that every integer
`k ≥ 2` and every finite simple graph `G` satisfy `G.modEdgeChromaticIndex k ≤ k + C`. -/
@[expose] def BotlerColucciKohayakawaConjecture : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞)

/-- Definitional expansion of `SimpleGraph.BotlerColucciKohayakawaConjecture`. -/
lemma botlerColucciKohayakawaConjecture_def :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.BotlerColucciKohayakawaConjecture`. -/
@[grind =]
theorem botlerColucciKohayakawaConjecture_iff :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.BotlerColucciKohayakawaConjecture` over
all finite vertex types `V : Type u`. -/
theorem botlerColucciKohayakawaConjecture_iff_forall_fintype :
    BotlerColucciKohayakawaConjecture ↔
      ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.modEdgeChromaticIndex k ≤ ((k + C : ℕ) : ℕ∞) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun k hk V _ G ↦ ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun k hk n G ↦ ?_⟩⟩
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    rw [(Iso.map e G).modEdgeChromaticIndex_eq k]
    exact hC k hk (Fintype.card V) (G.map e.toEmbedding)
  · rw [(Iso.map Equiv.ulift.{u}.symm G).modEdgeChromaticIndex_eq k]
    exact hC k hk (ULift.{u} (Fin n)) (G.map Equiv.ulift.{u}.symm.toEmbedding)

end Conjecture

/-! ### 6. Exact Evaluations and Subgraph Non-Monotonicity -/

section Witnesses

private lemma degree_labelGraph_le {V α : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq α] (C : G.EdgeLabeling α) (c : α) (v : V) :
    (C.labelGraph c).degree v ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw ↦
    (mem_neighborFinset _ _ _).mpr (C.labelGraph_le ((mem_neighborFinset _ _ _).mp hw))

/-- The complete graph $K_3$ on `Fin 3` is a `$0_2$-graph`. -/
theorem isZeroModGraph_top_fin_three_two : (⊤ : SimpleGraph (Fin 3)).IsZeroModGraph 2 := by
  rw [isZeroModGraph_iff_forall_degree]
  intro v
  fin_cases v <;> decide

/-- On `K_2`, `χ'_k(K_2) = 1` for every modulus `k : ℕ`. -/
theorem modEdgeChromaticIndex_top_fin_two (k : ℕ) :
    (⊤ : SimpleGraph (Fin 2)).modEdgeChromaticIndex k = 1 := by
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, _⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one fun v _ ↦ ?_⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    have hdeg : (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by fin_cases v <;> decide
    rw [hdeg]
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Fin.elim0 (C ⟨s(0, 1), by decide⟩)

/-- On `K_3`, `χ'_k(K_3) = 3` for every `k ≥ 2`: three colors suffice by proper coloring, while
any `2`-coloring places two incident edges in the same color class, forcing degree `2 ≢ 1 [MOD k]`.
-/
theorem modEdgeChromaticIndex_top_fin_three {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : SimpleGraph (Fin 3)).modEdgeChromaticIndex k = 3 := by
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, hC⟩ ↦ ?_⟩
  · exact isModEdgeColorable_of_colorable_lineGraph
      (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
        ⟨topFinThreeEdgeColoring, isProperEdgeColoring_topFinThree⟩) k
  · obtain ⟨C', hC'⟩ := IsModEdgeColorable.mono_colors ⟨C, hC⟩ (Nat.le_of_lt_succ hm)
    let e : Fin 3 → (⊤ : SimpleGraph (Fin 3)).edgeSet
      | 0 => ⟨s(1, 2), by decide⟩
      | 1 => ⟨s(0, 2), by decide⟩
      | 2 => ⟨s(0, 1), by decide⟩
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C' ∘ e) (by decide :
      Fintype.card (Fin 2) < Fintype.card (Fin 3))
    let c : Fin 2 := C' (e i)
    have hex_v : ∃ v : Fin 3,
        v ∈ (e i).val ∧ v ∈ (e j).val ∧ (e i).val ≠ (e j).val := by
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact by decide
    obtain ⟨v, hvi, hvj, hij_edge⟩ := hex_v
    obtain ⟨w₁, hw₁⟩ := Sym2.mem_iff_exists.mp hvi
    obtain ⟨w₂, hw₂⟩ := Sym2.mem_iff_exists.mp hvj
    have hvw₁ : (C'.labelGraph c).Adj v w₁ := by
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj v w₁ := by
        have h := (e i).property
        rw [hw₁, mem_edgeSet] at h
        exact h
      refine (EdgeLabeling.labelGraph_adj v w₁).mpr ⟨hadj, ?_⟩
      change C' ⟨s(v, w₁), hadj⟩ = C' (e i)
      congr 1; exact Subtype.ext hw₁.symm
    have hvw₂ : (C'.labelGraph c).Adj v w₂ := by
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj v w₂ := by
        have h := (e j).property
        rw [hw₂, mem_edgeSet] at h
        exact h
      refine (EdgeLabeling.labelGraph_adj v w₂).mpr ⟨hadj, ?_⟩
      change C' ⟨s(v, w₂), hadj⟩ = C' (e i)
      exact (congrArg C' (Subtype.ext hw₂.symm)).trans hceq.symm
    have hw₁₂ : w₁ ≠ w₂ := fun heqw ↦ hij_edge (hw₁.trans (heqw ▸ hw₂.symm))
    have hdeg_ge : 2 ≤ (C'.labelGraph c).degree v := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_pair hw₁₂).symm.le.trans (Finset.card_le_card fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset _ _ _).mpr hvw₁
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_neighborFinset _ _ _).mpr hvw₂
    have hdeg_le : (C'.labelGraph c).degree v ≤ 2 := by
      have hsub := degree_labelGraph_le C' c v
      have htop2 : (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
        fin_cases v <;> decide
      omega
    have hdeg_eq : (C'.labelGraph c).degree v = 2 := le_antisymm hdeg_le hdeg_ge
    have hmod := (EdgeLabeling.isModEdgeColoring_iff_degree.mp hC') c v (by omega)
    rw [hdeg_eq, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    rcases eq_or_lt_of_le hk with rfl | hk3
    · omega
    · rw [Nat.mod_eq_of_lt hk3] at hmod
      omega

/-- Exact value on the `k`-leaf star graph: `χ'_k(K_{1,k}) = k` for `k ≥ 2`. -/
theorem modEdgeChromaticIndex_starGraph {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k = k := by
  let G := starGraph (0 : Fin (k + 1))
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, hC⟩ ↦ ?_⟩
  · have hcol : G.lineGraph.Colorable k := by
      rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
      let f : ∀ x y : Fin (k + 1), G.Adj x y → Fin k := fun x y h ↦
        if hx0 : x = 0 then ⟨y.val - 1, by
          have hy0 : y ≠ 0 := hx0 ▸ (starGraph_adj.mp h).1.symm
          have hypos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
          omega⟩
        else ⟨x.val - 1, by
          have hxpos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
          omega⟩
      have hf_symm : ∀ x y (h : G.Adj x y), f y x h.symm = f x y h := by
        intro x y h
        simp only [f]
        rcases (starGraph_adj.mp h).2 with rfl | rfl
        · have hy : y ≠ 0 := (starGraph_adj.mp h).1.symm
          simp [hy]
        · have hx : x ≠ 0 := (starGraph_adj.mp h).1
          simp [hx]
      refine ⟨EdgeLabeling.mk f hf_symm, ?_⟩
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ hcol
      simp only [f] at hcol
      rcases (starGraph_adj.mp h₁).2 with rfl | hw₁0
      · have hw₁ : w₁ ≠ 0 := (starGraph_adj.mp h₁).1.symm
        have hw₂ : w₂ ≠ 0 := (starGraph_adj.mp h₂).1.symm
        change f 0 w₁ h₁ = f 0 w₂ h₂ at hcol
        dsimp only [f] at hcol
        split_ifs at hcol with hv0
        · have hv1 : w₁.val - 1 = w₂.val - 1 := congrArg Fin.val hcol
          have hpos₁ : 0 < w₁.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw₁)
          have hpos₂ : 0 < w₂.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw₂)
          exact Fin.ext (by omega)
        · exact (hv0 rfl).elim
      · have hw₂0 : w₂ = 0 :=
          ((starGraph_adj.mp h₂).2).resolve_left (hw₁0 ▸ (starGraph_adj.mp h₁).1)
        exact hw₁0.trans hw₂0.symm
    exact isModEdgeColorable_of_colorable_lineGraph hcol k
  · let edgeOf : Fin k → G.edgeSet := fun i ↦
      ⟨s(0, i.succ), (starGraph_adj.mpr ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩)⟩
    have hlt : Fintype.card (Fin m) < Fintype.card (Fin k) := by simpa using hm
    obtain ⟨i, j, hij, hceq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C ∘ edgeOf) hlt
    set c : Fin m := C (edgeOf i)
    have hadj_i : (C.labelGraph c).Adj 0 i.succ :=
      (EdgeLabeling.labelGraph_adj 0 i.succ).mpr ⟨(edgeOf i).property, rfl⟩
    have hadj_j : (C.labelGraph c).Adj 0 j.succ :=
      (EdgeLabeling.labelGraph_adj 0 j.succ).mpr ⟨(edgeOf j).property, hceq.symm⟩
    have hmod := (EdgeLabeling.isModEdgeColoring_iff_degree.mp hC) c 0
      (Nat.pos_iff_ne_zero.mp ((degree_pos_iff_exists_adj (C.labelGraph c) 0).mpr
        ⟨i.succ, hadj_i⟩))
    have hdeg_ge : 2 ≤ (C.labelGraph c).degree 0 := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_pair (Fin.succ_injective k |>.ne hij)).symm.le.trans
        (Finset.card_le_card fun x hx ↦ ?_)
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset _ _ _).mpr hadj_i
      · rw [Finset.mem_singleton.mp hx']
        exact (mem_neighborFinset _ _ _).mpr hadj_j
    have hdeg_le : (C.labelGraph c).degree 0 ≤ k := by
      have hsub := degree_labelGraph_le C c 0
      rwa [degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel] at hsub
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < k)] at hmod
    rcases eq_or_lt_of_le hdeg_le with hkeq | hklt
    · rw [hkeq, Nat.mod_self] at hmod; omega
    · rw [Nat.mod_eq_of_lt hklt] at hmod; omega

/-- Adding one more leaf drops the mod `k` chromatic index to `1`: `χ'_k(K_{1, k + 1}) = 1` for
`k ≥ 2`, since every leaf has degree `1` and the center has degree `k + 1 ≡ 1 [MOD k]`. -/
theorem modEdgeChromaticIndex_starGraph_succ {k : ℕ} (hk : 2 ≤ k) :
    (starGraph (0 : Fin (k + 2))).modEdgeChromaticIndex k = 1 := by
  let G := starGraph (0 : Fin (k + 2))
  refine modEdgeChromaticIndex_eq_iff.mpr ⟨?_, fun m hm ⟨C, _⟩ ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, EdgeLabeling.isModEdgeColoring_const_of_degree_modEq_one fun v _ ↦ ?_⟩
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    by_cases hv : v = 0
    · subst hv
      rw [degree_starGraph_center, Fintype.card_fin, show k + 2 - 1 = k + 1 by omega]
      rw [Nat.ModEq, Nat.add_mod_left]
    · rw [degree_starGraph_of_ne_center hv]
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Fin.elim0 (C ⟨s(0, 1), starGraph_adj.mpr ⟨fun h ↦ by
      have := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at this, Or.inl rfl⟩⟩)

/-- **Subgraph non-monotonicity of `modEdgeChromaticIndex`**: `K_{1, k}` embeds as an induced
subgraph of `K_{1, k + 1}` via `Fin.castSucc`, yet for `k ≥ 2` we have
`χ'_k(K_{1, k + 1}) = 1 < k = χ'_k(K_{1, k})`. -/
theorem not_mono_modEdgeChromaticIndex {k : ℕ} (hk : 2 ≤ k) :
    ∃ (f : starGraph (0 : Fin (k + 1)) ↪g starGraph (0 : Fin (k + 2))),
      f (0 : Fin (k + 1)) = 0 ∧
        (starGraph (0 : Fin (k + 2))).modEdgeChromaticIndex k <
          (starGraph (0 : Fin (k + 1))).modEdgeChromaticIndex k := by
  refine ⟨⟨Fin.castSuccEmb, fun {a b} ↦ ?_⟩, rfl, ?_⟩
  · simp [starGraph_adj, Fin.castSucc_eq_zero_iff]
  · rw [modEdgeChromaticIndex_starGraph hk, modEdgeChromaticIndex_starGraph_succ hk]
    exact_mod_cast (by omega : 1 < k)

end Witnesses

end SimpleGraph
