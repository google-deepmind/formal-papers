/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.MinimalTransversal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The Edmonds–Fulkerson Bottleneck Theorem for Hypergraph Transversals

This module formalizes the Edmonds–Fulkerson bottleneck minimax theorem for undirected set-based
hypergraphs (`Hypergraph V`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): on any finite-vertex hypergraph `G` with a nonempty family of
nonempty hyperedges, for every vertex weight function `f : V → ℝ`, the minimum over hyperedges
`E ∈ E(G)` of `sSup (f '' E)` equals the maximum over inclusion-minimal transversals
(`G.IsMinimalVertexCover`) of `sInf (f '' T)` (and over all transversals when `V` is finite).

## Main definitions

- `Hypergraph.edgeMaxMin`, `Hypergraph.transversalMinMax`, `Hypergraph.vertexCoverMinMax`:
  the hyperedge minimax value `inf_{E ∈ E(G)} sup_{v ∈ E} f(v)`, the minimal-transversal maximin
  value `sup_{T ∈ MHS(G)} inf_{v ∈ T} f(v)`, and the full-transversal maximin value
  `sup_{T ∈ HS(G)} inf_{v ∈ T} f(v)`.

## Main results

- `Hypergraph.edgeMaxMin_def`, `Hypergraph.transversalMinMax_def`,
  `Hypergraph.vertexCoverMinMax_def`, `Hypergraph.edgeMaxMin_zero`,
  `Hypergraph.transversalMinMax_zero`, `Hypergraph.vertexCoverMinMax_zero`: definitional
  unfoldings and zero-weight evaluations.
- `Hypergraph.sInf_image_le_sSup_image_of_isVertexCover`,
  `Hypergraph.isVertexCover_setOf_le_iff`,
  `Hypergraph.transversalMinMax_le_edgeMaxMin`,
  `Hypergraph.transversalMinMax_le_vertexCoverMinMax`,
  `Hypergraph.vertexCoverMinMax_le_edgeMaxMin`: weak bottleneck duality and the superlevel-set
  transversal characterization.
- `Hypergraph.exists_isMinimalVertexCover_sInf_eq_edgeMaxMin`,
  `Hypergraph.edgeMaxMin_eq_transversalMinMax`,
  `Hypergraph.sInf_sSup_edgeSet_eq_sSup_sInf_isMinimalVertexCover`,
  `Hypergraph.edgeMaxMin_eq_vertexCoverMinMax`,
  `Hypergraph.sInf_sSup_edgeSet_eq_sSup_sInf_minimalVertexCoversFinset`,
  `Hypergraph.edgeMaxMin_starHypergraphFinThree`: attainment by an inclusion-minimal transversal,
  strong bottleneck duality across minimal and full transversals, `Finset` minimal-transversal
  bridge, and concrete evaluation on `starHypergraphFinThree`.

## References

* J. Edmonds and D. R. Fulkerson, *Bottleneck Extrema* (1970), J. Combinatorial Theory 8(3),
  299--306, Main Bottleneck Theorem, doi:10.1016/s0021-9800(70)80083-7.
* A. Bretto, *Hypergraph Theory: An Introduction* (2013), Mathematical Engineering, Ch. 2,
  doi:10.1007/978-3-319-00080-0, ISBN 978-3-319-00079-4.
* Hyun-Young Park, Si-Hyeon Lee, *Optimal Regret Exponents for Bayesian Statistical Decision
  Problems*, arXiv:2606.08895 (2026) (source licensed under CC BY 4.0).

## Tags

hypergraph, transversal, vertex cover, bottleneck theorem, minimax duality
-/

public section

namespace Hypergraph

section Definitions

variable {V : Type*}

/-- The *hyperedge minimax bottleneck value* $\inf_{E \in E(G)} \sup_{v \in E} f(v)$ of a vertex
weight function $f : V \to \mathbb{R}$ on a hypergraph $G$. -/
@[expose] noncomputable def edgeMaxMin (G : Hypergraph V) (f : V → ℝ) : ℝ :=
  sInf ((fun E : Set V ↦ sSup (f '' E)) '' E(G))

/-- Definitional unfolding of `Hypergraph.edgeMaxMin`. -/
lemma edgeMaxMin_def (G : Hypergraph V) (f : V → ℝ) :
    G.edgeMaxMin f = sInf ((fun E : Set V ↦ sSup (f '' E)) '' E(G)) := rfl

/-- The *minimal-transversal maximin bottleneck value*
$\sup_{T \in \mathcal{T}(G)} \inf_{v \in T} f(v)$ of a vertex weight function $f : V \to \mathbb{R}$
over all inclusion-minimal vertex covers (minimal transversals) $T$ of $G$. -/
@[expose] noncomputable def transversalMinMax (G : Hypergraph V) (f : V → ℝ) : ℝ :=
  sSup ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsMinimalVertexCover T})

/-- Definitional unfolding of `Hypergraph.transversalMinMax`. -/
lemma transversalMinMax_def (G : Hypergraph V) (f : V → ℝ) :
    G.transversalMinMax f =
      sSup ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsMinimalVertexCover T}) := rfl

/-- The *full-transversal maximin bottleneck value*
$\sup_{T \in \tilde{\mathcal{T}}(G)} \inf_{v \in T} f(v)$ of a vertex weight function
$f : V \to \mathbb{R}$ over all vertex covers (transversals) $T$ of $G$. -/
@[expose] noncomputable def vertexCoverMinMax (G : Hypergraph V) (f : V → ℝ) : ℝ :=
  sSup ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsVertexCover T})

/-- Definitional unfolding of `Hypergraph.vertexCoverMinMax`. -/
lemma vertexCoverMinMax_def (G : Hypergraph V) (f : V → ℝ) :
    G.vertexCoverMinMax f =
      sSup ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsVertexCover T}) := rfl

private lemma sSup_image_zero (S : Set V) : sSup ((0 : V → ℝ) '' S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · change sSup ((fun _ : V ↦ (0 : ℝ)) '' S) = 0
    rw [hS.image_const, csSup_singleton]

private lemma sInf_image_zero (S : Set V) : sInf ((0 : V → ℝ) '' S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · change sInf ((fun _ : V ↦ (0 : ℝ)) '' S) = 0
    rw [hS.image_const, csInf_singleton]

/-- The hyperedge minimax bottleneck value of the zero weight function vanishes. -/
@[simp]
theorem edgeMaxMin_zero (G : Hypergraph V) : G.edgeMaxMin 0 = 0 := by
  rw [edgeMaxMin_def]
  simp_rw [sSup_image_zero]
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · simp [hE]
  · rw [hE.image_const, csInf_singleton]

/-- The minimal-transversal maximin bottleneck value of the zero weight function vanishes. -/
@[simp]
theorem transversalMinMax_zero (G : Hypergraph V) : G.transversalMinMax 0 = 0 := by
  rw [transversalMinMax_def]
  simp_rw [sInf_image_zero]
  rcases {T : Set V | G.IsMinimalVertexCover T}.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  · rw [hT.image_const, csSup_singleton]

/-- The full-transversal maximin bottleneck value of the zero weight function vanishes. -/
@[simp]
theorem vertexCoverMinMax_zero (G : Hypergraph V) : G.vertexCoverMinMax 0 = 0 := by
  rw [vertexCoverMinMax_def]
  simp_rw [sInf_image_zero]
  rcases {T : Set V | G.IsVertexCover T}.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  · rw [hT.image_const, csSup_singleton]

end Definitions

section WeakDuality

variable {V : Type*}

/-- **Pointwise weak bottleneck inequality.** For every finite vertex cover `T` of `G`, every finite
hyperedge `E ∈ E(G)`, and every function `f : V → ℝ`, `sInf (f '' T) ≤ sSup (f '' E)`. -/
theorem sInf_image_le_sSup_image_of_isVertexCover {G : Hypergraph V} {T E : Set V}
    (hT : G.IsVertexCover T) (hE : E ∈ E(G)) (hTfin : T.Finite) (hEfin : E.Finite)
    (f : V → ℝ) :
    sInf (f '' T) ≤ sSup (f '' E) := by
  obtain ⟨v, hvE, hvT⟩ := hT E hE
  calc
    sInf (f '' T) ≤ f v := csInf_le (hTfin.image f).bddBelow (Set.mem_image_of_mem f hvT)
    _ ≤ sSup (f '' E) := le_csSup (hEfin.image f).bddAbove (Set.mem_image_of_mem f hvE)

/-- **Superlevel-set transversal criterion.** When every hyperedge `E ∈ E(G)` is finite and
nonempty, the superlevel set `{v : V | c ≤ f v}` is a vertex cover of `G` if and only if
`c ≤ sSup (f '' E)` for every `E ∈ E(G)`. -/
theorem isVertexCover_setOf_le_iff {G : Hypergraph V} (hfin : ∀ E ∈ E(G), E.Finite)
    (hne : G.HasNonemptyEdges) (f : V → ℝ) (c : ℝ) :
    G.IsVertexCover {v : V | c ≤ f v} ↔ ∀ E ∈ E(G), c ≤ sSup (f '' E) := by
  rw [isVertexCover_iff]
  refine forall₂_congr fun E hE ↦ ?_
  have hEf : (f '' E).Finite := (hfin E hE).image f
  have hEne : (f '' E).Nonempty := (hne E hE).image f
  constructor
  · rintro ⟨v, hvE, hcv⟩
    exact le_trans hcv (le_csSup hEf.bddAbove (Set.mem_image_of_mem f hvE))
  · intro hc
    obtain ⟨v, hvE, hfv⟩ := Set.Nonempty.csSup_mem hEne hEf
    exact ⟨v, hvE, hc.trans_eq hfv.symm⟩

private lemma nonempty_of_isVertexCover {G : Hypergraph V} {T : Set V}
    (hE : E(G).Nonempty) (hT : G.IsVertexCover T) : T.Nonempty := by
  obtain ⟨E, hEG⟩ := hE
  obtain ⟨v, -, hvT⟩ := hT E hEG
  exact ⟨v, hvT⟩

private lemma nonempty_image_isMinimalVertexCover {G : Hypergraph V}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (f : V → ℝ) :
    ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsMinimalVertexCover T}).Nonempty := by
  obtain ⟨T₀, -, hT₀min⟩ :=
    (G.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hne).exists_isMinimalVertexCover_subset
      (hV.subset Set.inter_subset_right)
  exact ⟨sInf (f '' T₀), T₀, hT₀min, rfl⟩

/-- **Weak bottleneck duality.** On a finite-vertex hypergraph `G` with a nonempty family of
nonempty hyperedges, `G.transversalMinMax f ≤ G.edgeMaxMin f`. -/
theorem transversalMinMax_le_edgeMaxMin {G : Hypergraph V}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    G.transversalMinMax f ≤ G.edgeMaxMin f := by
  rw [transversalMinMax_def, edgeMaxMin_def]
  have hne_min := nonempty_image_isMinimalVertexCover hV hne f
  refine le_csInf (hE.image _) ?_
  rintro _ ⟨E, hEG, rfl⟩
  have hEfin : E.Finite := G.finite_of_mem_edgeSet hV hEG
  refine csSup_le hne_min ?_
  rintro _ ⟨T, hTmin, rfl⟩
  have hTfin : T.Finite := hV.subset hTmin.satisfiesMurakamiUno.subset_vertexSet
  exact sInf_image_le_sSup_image_of_isVertexCover hTmin.isVertexCover hEG hTfin hEfin f

/-- On a finite ground type `V`, for any hypergraph `G` with a nonempty family of nonempty
hyperedges, `G.transversalMinMax f ≤ G.vertexCoverMinMax f`. -/
theorem transversalMinMax_le_vertexCoverMinMax [Finite V] {G : Hypergraph V}
    (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    G.transversalMinMax f ≤ G.vertexCoverMinMax f := by
  have hV : V(G).Finite := Set.toFinite V(G)
  rw [transversalMinMax_def, vertexCoverMinMax_def]
  have hne_min := nonempty_image_isMinimalVertexCover hV hne f
  refine csSup_le_csSup ?_ hne_min
    (Set.image_mono G.setOf_isMinimalVertexCover_subset_isVertexCover)
  obtain ⟨E₀, hE₀⟩ := hE
  refine ⟨sSup (f '' E₀), ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact sInf_image_le_sSup_image_of_isVertexCover hT hE₀ (Set.toFinite T) (Set.toFinite E₀) f

/-- On a finite ground type `V`, for any hypergraph `G` with a nonempty family of nonempty
hyperedges, `G.vertexCoverMinMax f ≤ G.edgeMaxMin f`. -/
theorem vertexCoverMinMax_le_edgeMaxMin [Finite V] {G : Hypergraph V}
    (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    G.vertexCoverMinMax f ≤ G.edgeMaxMin f := by
  rw [vertexCoverMinMax_def, edgeMaxMin_def]
  have hne_cov :
      ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsVertexCover T}).Nonempty :=
    ⟨sInf (f '' V(G)), V(G), G.isVertexCover_vertexSet_iff_hasNonemptyEdges.mpr hne, rfl⟩
  refine le_csInf (hE.image _) ?_
  rintro _ ⟨E, hEG, rfl⟩
  refine csSup_le hne_cov ?_
  rintro _ ⟨T, hT, rfl⟩
  exact sInf_image_le_sSup_image_of_isVertexCover hT hEG (Set.toFinite T) (Set.toFinite E) f

end WeakDuality

section StrongDuality

variable {V : Type*}

/-- **Attainment of the Edmonds–Fulkerson bottleneck value.** On a finite-vertex hypergraph `G` with
a nonempty family of nonempty hyperedges, for every `f : V → ℝ` there exists an inclusion-minimal
vertex cover `T` of `G` such that `sInf (f '' T) = G.edgeMaxMin f`. -/
theorem exists_isMinimalVertexCover_sInf_eq_edgeMaxMin {G : Hypergraph V}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    ∃ T, G.IsMinimalVertexCover T ∧ sInf (f '' T) = G.edgeMaxMin f := by
  let c : ℝ := G.edgeMaxMin f
  have hEfin_set : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet hV
  have hEfin : ∀ E ∈ E(G), E.Finite := fun E hEG ↦ G.finite_of_mem_edgeSet hV hEG
  have hc_le : ∀ E ∈ E(G), c ≤ sSup (f '' E) := fun E hEG ↦
    csInf_le ((hEfin_set.image _).bddBelow) (Set.mem_image_of_mem _ hEG)
  have hSc : G.IsVertexCover {v : V | c ≤ f v} :=
    (isVertexCover_setOf_le_iff hEfin hne f c).mpr hc_le
  have hScV : G.IsVertexCover ({v : V | c ≤ f v} ∩ V(G)) := hSc.inter_vertexSet
  obtain ⟨T, hTsub, hTmin⟩ :=
    hScV.exists_isMinimalVertexCover_subset (hV.subset Set.inter_subset_right)
  refine ⟨T, hTmin, le_antisymm ?_ ?_⟩
  · have hTfin : T.Finite := hV.subset hTmin.satisfiesMurakamiUno.subset_vertexSet
    rw [edgeMaxMin_def]
    refine le_csInf (hE.image _) ?_
    rintro _ ⟨E, hEG, rfl⟩
    exact sInf_image_le_sSup_image_of_isVertexCover hTmin.isVertexCover hEG hTfin (hEfin E hEG) f
  · have hTne : (f '' T).Nonempty := (nonempty_of_isVertexCover hE hTmin.isVertexCover).image f
    refine le_csInf hTne ?_
    rintro _ ⟨v, hvT, rfl⟩
    exact (hTsub hvT).1.1

/-- **Edmonds–Fulkerson Bottleneck Theorem (minimal transversals).** On a finite-vertex hypergraph
`G` with a nonempty family of nonempty hyperedges, for every `f : V → ℝ`,
`G.edgeMaxMin f = G.transversalMinMax f`. -/
theorem edgeMaxMin_eq_transversalMinMax {G : Hypergraph V}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    G.edgeMaxMin f = G.transversalMinMax f := by
  refine le_antisymm ?_ (transversalMinMax_le_edgeMaxMin hV hne hE f)
  obtain ⟨T, hTmin, hTeq⟩ := exists_isMinimalVertexCover_sInf_eq_edgeMaxMin hV hne hE f
  rw [← hTeq, transversalMinMax_def]
  have hfin_min : {T : Set V | G.IsMinimalVertexCover T}.Finite :=
    G.finite_setOf_isMinimalVertexCover hV
  exact le_csSup (hfin_min.image _).bddAbove (Set.mem_image_of_mem _ hTmin)

/-- **Edmonds–Fulkerson Bottleneck Theorem (explicit `sInf`/`sSup` form).** On a finite-vertex
hypergraph `G` with a nonempty family of nonempty hyperedges, for every `f : V → ℝ`,
`sInf ((fun E ↦ sSup (f '' E)) '' E(G)) =
  sSup ((fun T ↦ sInf (f '' T)) '' {T | G.IsMinimalVertexCover T})`. -/
theorem sInf_sSup_edgeSet_eq_sSup_sInf_isMinimalVertexCover {G : Hypergraph V}
    (hV : V(G).Finite) (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    sInf ((fun E : Set V ↦ sSup (f '' E)) '' E(G)) =
      sSup ((fun T : Set V ↦ sInf (f '' T)) '' {T : Set V | G.IsMinimalVertexCover T}) :=
  edgeMaxMin_eq_transversalMinMax hV hne hE f

/-- **Edmonds–Fulkerson Bottleneck Theorem (all vertex covers on a finite ground type).** On a
finite ground type `V`, for any hypergraph `G` with a nonempty family of nonempty hyperedges and any
`f : V → ℝ`, `G.edgeMaxMin f = G.vertexCoverMinMax f`. -/
theorem edgeMaxMin_eq_vertexCoverMinMax [Finite V] {G : Hypergraph V}
    (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    G.edgeMaxMin f = G.vertexCoverMinMax f := by
  have hV : V(G).Finite := Set.toFinite V(G)
  refine le_antisymm ?_ (vertexCoverMinMax_le_edgeMaxMin hne hE f)
  rw [edgeMaxMin_eq_transversalMinMax hV hne hE f]
  exact transversalMinMax_le_vertexCoverMinMax hne hE f

/-- **Edmonds–Fulkerson Bottleneck Theorem (`Finset` minimal-transversal family form).** On a finite
ground type `V`, for any hypergraph `G` with a nonempty family of nonempty hyperedges and any
`f : V → ℝ`, the hyperedge minimax equals the supremum over `T ∈ G.minimalVertexCoversFinset` of
`sInf (f '' (T : Set V))`. -/
theorem sInf_sSup_edgeSet_eq_sSup_sInf_minimalVertexCoversFinset [Fintype V] {G : Hypergraph V}
    (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    sInf ((fun E : Set V ↦ sSup (f '' E)) '' E(G)) =
      sSup ((fun T : Finset V ↦ sInf (f '' (T : Set V))) ''
        (G.minimalVertexCoversFinset : Set (Finset V))) := by
  rw [sInf_sSup_edgeSet_eq_sSup_sInf_isMinimalVertexCover (Set.toFinite V(G)) hne hE f]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_minimalVertexCoversFinset_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    let T₀ : Finset V := (Set.toFinite T).toFinset
    have hT₀ : (T₀ : Set V) = T := Set.Finite.coe_toFinset _
    exact ⟨T₀, hT₀.symm ▸ hT, by rw [hT₀]⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨(T : Set V), hT, rfl⟩

/-- **Concrete bottleneck evaluation on `starHypergraphFinThree`.** For the weight function
`f : Fin 3 → ℝ` given by `i ↦ (i : ℕ) + 1` on `starHypergraphFinThree` (whose hyperedges are
`{0, 1}` and `{0, 2}` and whose minimal transversals are `{0}` and `{1, 2}`), both the hyperedge
minimax and the minimal-transversal maximin equal `2`. -/
theorem edgeMaxMin_starHypergraphFinThree :
    starHypergraphFinThree.edgeMaxMin (fun i : Fin 3 ↦ ((i : ℕ) + 1 : ℝ)) = 2 ∧
      starHypergraphFinThree.transversalMinMax (fun i : Fin 3 ↦ ((i : ℕ) + 1 : ℝ)) = 2 := by
  let f : Fin 3 → ℝ := fun i : Fin 3 ↦ ((i : ℕ) + 1 : ℝ)
  have hne : starHypergraphFinThree.HasNonemptyEdges := by
    rw [hasNonemptyEdges_def]
    intro e he
    simp only [starHypergraphFinThree_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl <;> exact ⟨0, by simp⟩
  have hE : E(starHypergraphFinThree).Nonempty :=
    ⟨{0, 1}, by simp [starHypergraphFinThree_edgeSet]⟩
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = 2 := by norm_num [f]
  have hf2 : f 2 = 3 := by simp [f]; norm_num
  have h1 : sSup (f '' ({0, 1} : Set (Fin 3))) = 2 := by
    rw [Set.image_pair, hf0, hf1, sSup_pair, max_eq_right (by norm_num)]
  have h2 : sSup (f '' ({0, 2} : Set (Fin 3))) = 3 := by
    rw [Set.image_pair, hf0, hf2, sSup_pair, max_eq_right (by norm_num)]
  have hedge : starHypergraphFinThree.edgeMaxMin f = 2 := by
    rw [edgeMaxMin_def, starHypergraphFinThree_edgeSet, Set.image_pair, h1, h2, sInf_pair,
      min_eq_left (by norm_num)]
  refine ⟨hedge, ?_⟩
  rw [← edgeMaxMin_eq_transversalMinMax (Set.toFinite _) hne hE f, hedge]

end StrongDuality

end Hypergraph
