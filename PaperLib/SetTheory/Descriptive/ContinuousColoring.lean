/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.SetTheory.Descriptive.BernoulliFreePart

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Continuous Edge Colorings, Continuous Chromatic Index, and Schreier Edge Chromatic Number

This module develops continuous proper vertex and edge colorings, the continuous chromatic index
`PaperLib.SimpleGraph.contEdgeChromaticNumber`, and continuous perfect matchings on topological
simple graphs, together with local finiteness, shift-wise continuity characterizations, chromatic
index computation, continuous perfect matchings, and sharpness witnesses for Schreier graphs on the
free part $F(A^{\mathbb{Z}^n})$ of the additive Bernoulli shift. All results are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.IsContinuousProperColoring`: continuous proper vertex coloring of a
  topological simple graph.
- `PaperLib.SimpleGraph.IsContinuousProperEdgeColoring`: continuous proper edge coloring of a
  topological simple graph, defined via continuity on ordered adjacent pairs.
- `PaperLib.SimpleGraph.ContinuousEdgeColorable`: existence of a continuous proper edge coloring
  with discrete palette `Fin k`.
- `PaperLib.SimpleGraph.contEdgeChromaticNumber`: continuous chromatic index
  $\chi'_c(G) \in \mathbb{N}_\infty$.
- `PaperLib.SimpleGraph.IsContinuousPerfectMatching`: continuous fixed-point-free graph involution.
- `PaperLib.Descriptive.schreierGraphNeighbors`, `PaperLib.Descriptive.locallyFiniteSchreierGraph`:
  explicit finite neighbor sets and local finiteness for finite-generator Schreier graphs on
  $F(A^{\mathbb{Z}^n})$.

## Main results

- `PaperLib.SimpleGraph.isQuotientMap_sym2EdgeMk`,
  `PaperLib.SimpleGraph.isContinuousProperEdgeColoring_iff_quotient_sym2`: quotient-topology
  characterization of continuous proper edge colorings on `G.edgeSet`.
- `PaperLib.SimpleGraph.chromaticNumber_lineGraph_le_contEdgeChromaticNumber`: the ordinary
  chromatic index is bounded above by the continuous chromatic index.
- `PaperLib.SimpleGraph.contEdgeChromaticNumber_bot`,
  `PaperLib.SimpleGraph.contEdgeChromaticNumber_completeGraph_fin_two`: exact values
  $\chi'_c(\bot) = 0$ and $\chi'_c(K_2) = 1$.
- `PaperLib.Descriptive.schreierGraph_degree_eq`: exact vertex degree $|S|$ for symmetric
  $0$-free finite-generator Schreier graphs on $F(A^{\mathbb{Z}^n})$.
- `PaperLib.Descriptive.schreierGraph_isContinuousProperEdgeColoring_iff`: shift-wise continuity
  characterization of continuous proper edge colorings on Schreier graphs.
- `PaperLib.Descriptive.chromaticNumber_lineGraph_schreierGraph_le`,
  `PaperLib.Descriptive.chromaticNumber_lineGraph_schreierGraph`,
  `PaperLib.Descriptive.chromaticNumber_lineGraph_schreierGraph_bool`: exact ordinary chromatic
  index $|S|$ for symmetric $0$-free finite-generator Schreier graphs on $F(A^{\mathbb{Z}^n})$.
- `PaperLib.Descriptive.exists_isContinuousPerfectMatching_of_continuousEdgeColorable`: existence
  of a continuous perfect matching from a continuous $|S|$-edge-coloring.
- `PaperLib.Descriptive.exists_isProperEdgeColoring_not_continuous_stdSchreierGraph_bool_one`:
  existence of a proper $2$-edge-coloring of the standard degree-$2$ Schreier graph on
  $F(2^{\mathbb{Z}})$ that is not continuous.

## References

- S. Gao, S. Jackson, E. Krohne, and B. Seward, *Continuous Combinatorics of Abelian Group
  Actions*, Memoirs of the American Mathematical Society (2025), `doi:10.1090/memo/1573`.
- O. Pikhurko, *Borel combinatorics of locally finite graphs*, in *Surveys in Combinatorics 2021*,
  London Mathematical Society Lecture Note Series 470, Cambridge University Press (2021),
  `doi:10.1017/9781009036214.008`.
* Su Gao, Ruijun Wang, Tianhao Wang, *Continuous Edge Chromatic Numbers of Abelian Group
  Actions*, arXiv:2406.02825 (2024) (source licensed under CC BY 4.0).

## Tags

continuous coloring, continuous chromatic index, continuous perfect matching, Schreier graph,
Bernoulli shift, descriptive combinatorics
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ContinuousProperColoring

variable {V K L : Type*} [TopologicalSpace V] [TopologicalSpace K] [TopologicalSpace L]

/-- A vertex map `c : V → K` is a *continuous proper coloring* of a topological simple graph `G`
if `c` is continuous and assigns distinct colors to adjacent vertices. -/
@[expose]
def IsContinuousProperColoring (G : SimpleGraph V) (c : V → K) : Prop :=
  Continuous c ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsContinuousProperColoring`. -/
lemma isContinuousProperColoring_def (G : SimpleGraph V) (c : V → K) :
    IsContinuousProperColoring G c ↔ Continuous c ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsContinuousProperColoring`. -/
theorem isContinuousProperColoring_iff {G : SimpleGraph V} {c : V → K} :
    IsContinuousProperColoring G c ↔ Continuous c ∧ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- Every continuous proper vertex coloring is continuous. -/
lemma IsContinuousProperColoring.continuous {G : SimpleGraph V} {c : V → K}
    (hc : IsContinuousProperColoring G c) : Continuous c :=
  hc.1

/-- Adjacent vertices receive distinct colors under a continuous proper vertex coloring. -/
lemma IsContinuousProperColoring.ne_of_adj {G : SimpleGraph V} {c : V → K}
    (hc : IsContinuousProperColoring G c) {u v : V} (h : G.Adj u v) : c u ≠ c v :=
  hc.2 h

/-- A continuous proper vertex coloring of `G` remains a continuous proper vertex coloring of any
subgraph `H ≤ G`. -/
theorem IsContinuousProperColoring.anti {G H : SimpleGraph V} (h : H ≤ G) {c : V → K}
    (hc : IsContinuousProperColoring G c) : IsContinuousProperColoring H c :=
  ⟨hc.1, fun _ _ huv ↦ hc.2 (h huv)⟩

/-- Post-composing a continuous proper vertex coloring with a continuous injective map yields a
continuous proper vertex coloring. -/
theorem IsContinuousProperColoring.comp_injective {G : SimpleGraph V} {c : V → K}
    (hc : IsContinuousProperColoring G c) {f : K → L} (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) : IsContinuousProperColoring G (f ∘ c) :=
  ⟨hf_cont.comp hc.1, fun _ _ huv heq ↦ hc.2 huv (hf_inj heq)⟩

/-- Forget continuity to view a continuous proper vertex coloring as a `SimpleGraph.Coloring`. -/
@[expose]
def IsContinuousProperColoring.toColoring {G : SimpleGraph V} {c : V → K}
    (hc : IsContinuousProperColoring G c) : G.Coloring K :=
  Coloring.mk c fun h ↦ hc.2 h

/-- Evaluation of `PaperLib.SimpleGraph.IsContinuousProperColoring.toColoring`. -/
@[simp, grind =]
lemma IsContinuousProperColoring.toColoring_apply {G : SimpleGraph V} {c : V → K}
    (hc : IsContinuousProperColoring G c) (v : V) : hc.toColoring v = c v :=
  rfl

end ContinuousProperColoring

section ContinuousProperEdgeColoring

variable {V W K L : Type*} [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace K] [TopologicalSpace L]

/-- An edge labeling `c : G.EdgeLabeling K` is a *continuous proper edge coloring* of a topological
simple graph `G` if it is a proper edge coloring and the induced map on ordered adjacent pairs
`{p : V × V // G.Adj p.1 p.2} → K` is continuous. -/
@[expose]
def IsContinuousProperEdgeColoring (G : SimpleGraph V) (c : G.EdgeLabeling K) : Prop :=
  G.IsProperEdgeColoring c ∧
    Continuous (fun p : {p : V × V // G.Adj p.1 p.2} ↦ c ⟨s(p.val.1, p.val.2), p.property⟩)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsContinuousProperEdgeColoring`. -/
lemma isContinuousProperEdgeColoring_def (G : SimpleGraph V) (c : G.EdgeLabeling K) :
    IsContinuousProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧
        Continuous (fun p : {p : V × V // G.Adj p.1 p.2} ↦ c ⟨s(p.val.1, p.val.2), p.property⟩) :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsContinuousProperEdgeColoring`. -/
theorem isContinuousProperEdgeColoring_iff {G : SimpleGraph V} {c : G.EdgeLabeling K} :
    IsContinuousProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧
        Continuous (fun p : {p : V × V // G.Adj p.1 p.2} ↦ c ⟨s(p.val.1, p.val.2), p.property⟩) :=
  Iff.rfl

/-- Every continuous proper edge coloring is a proper edge coloring. -/
lemma IsContinuousProperEdgeColoring.isProperEdgeColoring {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsContinuousProperEdgeColoring G c) :
    G.IsProperEdgeColoring c :=
  hc.1

/-- Every continuous proper edge coloring is continuous on ordered adjacent vertex pairs. -/
lemma IsContinuousProperEdgeColoring.continuous_prod {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsContinuousProperEdgeColoring G c) :
    Continuous (fun p : {p : V × V // G.Adj p.1 p.2} ↦ c ⟨s(p.val.1, p.val.2), p.property⟩) :=
  hc.2

/-- Pulling back a continuous proper edge coloring along a continuous injective graph homomorphism
yields a continuous proper edge coloring. -/
theorem IsContinuousProperEdgeColoring.pullback_of_injective {G : SimpleGraph V}
    {G' : SimpleGraph W} {c : G.EdgeLabeling K} (hc : IsContinuousProperEdgeColoring G c)
    (f : G' →g G) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsContinuousProperEdgeColoring G' (c.pullback f) := by
  refine ⟨hc.1.pullback_of_injective f hf_inj, ?_⟩
  let φ : {p : W × W // G'.Adj p.1 p.2} → {p : V × V // G.Adj p.1 p.2} :=
    fun p ↦ ⟨(f p.val.1, f p.val.2), f.map_rel p.property⟩
  have hφ : Continuous φ :=
    ((hf_cont.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (hf_cont.comp (continuous_snd.comp continuous_subtypeVal))).subtype_mk _
  exact hc.2.comp hφ

/-- Restricting a continuous proper edge coloring of `G` to a subgraph `H ≤ G` yields a continuous
proper edge coloring of `H`. -/
theorem IsContinuousProperEdgeColoring.mono {G H : SimpleGraph V} (h : H ≤ G)
    {c : G.EdgeLabeling K} (hc : IsContinuousProperEdgeColoring G c) :
    IsContinuousProperEdgeColoring H (c.pullback (Hom.ofLE h)) :=
  hc.pullback_of_injective (Hom.ofLE h) continuous_id Function.injective_id

/-- Post-composing a continuous proper edge coloring with a continuous injective map on colors
yields a continuous proper edge coloring. -/
theorem IsContinuousProperEdgeColoring.compRight_of_injective {G : SimpleGraph V}
    {c : G.EdgeLabeling K} (hc : IsContinuousProperEdgeColoring G c) {f : K → L}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsContinuousProperEdgeColoring G (c.compRight f) :=
  ⟨hc.1.compRight_of_injective hf_inj, hf_cont.comp hc.2⟩

/-- The unordered-pair projection `{p : V × V // G.Adj p.1 p.2} → G.edgeSet` is a quotient map
when `G.edgeSet` carries the subspace topology induced from the quotient topology on `Sym2 V`. -/
theorem isQuotientMap_sym2EdgeMk (G : SimpleGraph V) :
    let τ : TopologicalSpace (Sym2 V) :=
      TopologicalSpace.coinduced (fun p : V × V ↦ s(p.1, p.2)) inferInstance
    let τEdge : TopologicalSpace G.edgeSet := TopologicalSpace.induced Subtype.val τ
    @Topology.IsQuotientMap {p : V × V // G.Adj p.1 p.2} G.edgeSet inferInstance τEdge
      (fun p ↦ ⟨s(p.val.1, p.val.2), p.property⟩) := by
  intro τ τEdge
  let q : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hq_surj : Function.Surjective q := fun e ↦ by
    induction e using Sym2.ind with | _ a b => exact ⟨(a, b), rfl⟩
  have hq_open : @IsOpenMap (V × V) (Sym2 V) inferInstance τ q := by
    intro U hU
    change IsOpen (q ⁻¹' (q '' U))
    have hpre : q ⁻¹' (q '' U) = U ∪ Prod.swap ⁻¹' U := by
      ext ⟨a, b⟩
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, Prod.swap_prod_mk, q]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, heq⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hxy
        · exact Or.inr hxy
      · rintro (hab | hba)
        · exact ⟨(a, b), hab, rfl⟩
        · exact ⟨(b, a), hba, Sym2.eq_swap⟩
    rw [hpre]
    exact hU.union (hU.preimage continuous_swap)
  have hq_oqm : @IsOpenQuotientMap (V × V) (Sym2 V) inferInstance τ q :=
    ⟨hq_surj, continuous_iff_coinduced_le.mpr le_rfl, hq_open⟩
  have hp_surj : Function.Surjective
      (fun p : {p : V × V // G.Adj p.1 p.2} ↦ (⟨s(p.val.1, p.val.2), p.property⟩ : G.edgeSet)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩
  have hsat : q ⁻¹' (q '' Set.range (Subtype.val : {p : V × V // G.Adj p.1 p.2} → V × V)) ⊆
      Set.range (Subtype.val : {p : V × V // G.Adj p.1 p.2} → V × V) := by
    rintro ⟨a, b⟩ ⟨_, ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩, heq⟩
    simp only [q, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨(x, y), hxy⟩, rfl⟩
    · exact ⟨⟨(y, x), hxy.symm⟩, rfl⟩
  exact @isQuotientMap_of_isOpenQuotientMap_of_isInducing
    {p : V × V // G.Adj p.1 p.2} (V × V) G.edgeSet (Sym2 V)
    inferInstance inferInstance τEdge τ
    Subtype.val Subtype.val (fun p ↦ ⟨s(p.val.1, p.val.2), p.property⟩) q
    rfl ⟨rfl⟩ hp_surj hq_oqm
    (@Topology.IsEmbedding.mk G.edgeSet (Sym2 V) τEdge τ Subtype.val ⟨rfl⟩ Subtype.val_injective)
    hsat

/-- An edge labeling `c : G.EdgeLabeling K` is a continuous proper edge coloring if and only if
it is a proper edge coloring and `c : G.edgeSet → K` is continuous with respect to the subspace
topology induced from the quotient topology on `Sym2 V`. -/
theorem isContinuousProperEdgeColoring_iff_quotient_sym2 (G : SimpleGraph V)
    (c : G.EdgeLabeling K) :
    let τ : TopologicalSpace (Sym2 V) :=
      TopologicalSpace.coinduced (fun p : V × V ↦ s(p.1, p.2)) inferInstance
    let τEdge : TopologicalSpace G.edgeSet := TopologicalSpace.induced Subtype.val τ
    IsContinuousProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧ @Continuous G.edgeSet K τEdge inferInstance c := by
  intro τ τEdge
  have hq : @Topology.IsQuotientMap {p : V × V // G.Adj p.1 p.2} G.edgeSet inferInstance τEdge
      (fun p ↦ ⟨s(p.val.1, p.val.2), p.property⟩) := isQuotientMap_sym2EdgeMk G
  rw [isContinuousProperEdgeColoring_iff]
  refine and_congr_right fun _ ↦ ?_
  exact hq.continuous_iff.symm

end ContinuousProperEdgeColoring

section ContinuousChromaticIndex

variable {V : Type*} [TopologicalSpace V]

/-- A topological simple graph `G` is *continuously `k`-edge-colorable* if it admits a continuous
proper edge coloring with discrete palette `Fin k`. -/
@[expose]
def ContinuousEdgeColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), IsContinuousProperEdgeColoring G c

/-- Definitional expansion of `PaperLib.SimpleGraph.ContinuousEdgeColorable`. -/
lemma continuousEdgeColorable_def (G : SimpleGraph V) (k : ℕ) :
    ContinuousEdgeColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsContinuousProperEdgeColoring G c :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.ContinuousEdgeColorable`. -/
theorem continuousEdgeColorable_iff {G : SimpleGraph V} {k : ℕ} :
    ContinuousEdgeColorable G k ↔
      ∃ c : G.EdgeLabeling (Fin k), IsContinuousProperEdgeColoring G c :=
  Iff.rfl

/-- Continuous `k`-edge-colorability is equivalent to admitting a continuous proper edge coloring
valued in any discrete finite palette `K` of cardinality `k`. -/
theorem continuousEdgeColorable_iff_exists_fintype {G : SimpleGraph V} {K : Type*}
    [Fintype K] [TopologicalSpace K] [DiscreteTopology K] {k : ℕ} (hcard : Fintype.card K = k) :
    ContinuousEdgeColorable G k ↔
      ∃ c : G.EdgeLabeling K, IsContinuousProperEdgeColoring G c := by
  have e : K ≃ Fin k := Fintype.equivFinOfCardEq hcard
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.compRight e.symm, hc.compRight_of_injective continuous_of_discreteTopology
      e.symm.injective⟩
  · rintro ⟨c, hc⟩
    exact ⟨c.compRight e, hc.compRight_of_injective continuous_of_discreteTopology e.injective⟩

/-- Continuous `k`-edge-colorability is monotone in the number of colors `k`. -/
theorem ContinuousEdgeColorable.mono_le {G : SimpleGraph V} {k m : ℕ} (hkm : k ≤ m)
    (hk : ContinuousEdgeColorable G k) : ContinuousEdgeColorable G m := by
  rcases hk with ⟨c, hc⟩
  exact ⟨c.compRight (Fin.castLE hkm),
    hc.compRight_of_injective continuous_of_discreteTopology (Fin.castLE_injective hkm)⟩

/-- Every continuously `k`-edge-colorable graph has a `k`-colorable line graph. -/
theorem ContinuousEdgeColorable.colorable_lineGraph {G : SimpleGraph V} {k : ℕ}
    (hk : ContinuousEdgeColorable G k) : G.lineGraph.Colorable k := by
  rcases hk with ⟨c, hc⟩
  exact colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, hc.1⟩

/-- The *continuous chromatic index* $\chi'_c(G) \in \mathbb{N}_\infty$ of a topological simple
graph `G`: the infimum of all `k : ℕ` for which `G` admits a continuous proper `k`-edge-coloring. -/
@[expose]
noncomputable def contEdgeChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | ContinuousEdgeColorable G k}, (k : ℕ∞)

/-- Definitional expansion of `PaperLib.SimpleGraph.contEdgeChromaticNumber`. -/
lemma contEdgeChromaticNumber_def (G : SimpleGraph V) :
    contEdgeChromaticNumber G = ⨅ k ∈ {k : ℕ | ContinuousEdgeColorable G k}, (k : ℕ∞) :=
  rfl

/-- Lower-bound characterization of `PaperLib.SimpleGraph.contEdgeChromaticNumber`. -/
theorem le_contEdgeChromaticNumber_iff {G : SimpleGraph V} {a : ℕ∞} :
    a ≤ contEdgeChromaticNumber G ↔ ∀ k : ℕ, ContinuousEdgeColorable G k → a ≤ (k : ℕ∞) := by
  rw [contEdgeChromaticNumber_def, le_iInf₂_iff]
  rfl

/-- A continuous proper `k`-edge-coloring witnesses `contEdgeChromaticNumber G ≤ k`. -/
theorem contEdgeChromaticNumber_le_of_isContinuousProperEdgeColoring {G : SimpleGraph V} {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} (hc : IsContinuousProperEdgeColoring G c) :
    contEdgeChromaticNumber G ≤ k :=
  iInf₂_le (f := fun n (_ : n ∈ {n : ℕ | ContinuousEdgeColorable G n}) ↦ (n : ℕ∞)) k ⟨c, hc⟩

/-- Continuous `k`-edge-colorability implies `contEdgeChromaticNumber G ≤ k`. -/
theorem ContinuousEdgeColorable.contEdgeChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (hk : ContinuousEdgeColorable G k) : contEdgeChromaticNumber G ≤ k := by
  rcases hk with ⟨c, hc⟩
  exact contEdgeChromaticNumber_le_of_isContinuousProperEdgeColoring hc

/-- The ordinary chromatic index `G.lineGraph.chromaticNumber` is bounded above by the continuous
chromatic index `contEdgeChromaticNumber G`. -/
theorem chromaticNumber_lineGraph_le_contEdgeChromaticNumber (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ contEdgeChromaticNumber G := by
  rw [le_contEdgeChromaticNumber_iff]
  intro k hk
  exact hk.colorable_lineGraph.chromaticNumber_le

end ContinuousChromaticIndex

section ContinuousPerfectMatching

variable {V : Type*} [TopologicalSpace V]

/-- A map `μ : V → V` is a *continuous perfect matching* of a topological simple graph `G` if `μ`
is continuous, maps every vertex to an adjacent vertex, and is an involution (`μ (μ x) = x`). -/
@[expose]
def IsContinuousPerfectMatching (G : SimpleGraph V) (μ : V → V) : Prop :=
  Continuous μ ∧ (∀ x : V, G.Adj x (μ x)) ∧ (∀ x : V, μ (μ x) = x)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsContinuousPerfectMatching`. -/
lemma isContinuousPerfectMatching_def (G : SimpleGraph V) (μ : V → V) :
    IsContinuousPerfectMatching G μ ↔
      Continuous μ ∧ (∀ x : V, G.Adj x (μ x)) ∧ (∀ x : V, μ (μ x) = x) :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsContinuousPerfectMatching`. -/
theorem isContinuousPerfectMatching_iff {G : SimpleGraph V} {μ : V → V} :
    IsContinuousPerfectMatching G μ ↔
      Continuous μ ∧ (∀ x : V, G.Adj x (μ x)) ∧ (∀ x : V, μ (μ x) = x) :=
  Iff.rfl

/-- Every continuous perfect matching is continuous. -/
lemma IsContinuousPerfectMatching.continuous {G : SimpleGraph V} {μ : V → V}
    (hμ : IsContinuousPerfectMatching G μ) : Continuous μ :=
  hμ.1

/-- Every vertex is adjacent to its image under a continuous perfect matching. -/
lemma IsContinuousPerfectMatching.adj {G : SimpleGraph V} {μ : V → V}
    (hμ : IsContinuousPerfectMatching G μ) (x : V) : G.Adj x (μ x) :=
  hμ.2.1 x

/-- Every continuous perfect matching is involutive. -/
lemma IsContinuousPerfectMatching.involutive {G : SimpleGraph V} {μ : V → V}
    (hμ : IsContinuousPerfectMatching G μ) : Function.Involutive μ :=
  hμ.2.2

end ContinuousPerfectMatching

section SimpleGraphWitnesses

/-- The edgeless graph `⊥` on any topological space has continuous chromatic index `0`. -/
theorem contEdgeChromaticNumber_bot {V : Type*} [TopologicalSpace V] :
    contEdgeChromaticNumber (⊥ : SimpleGraph V) = 0 := by
  refine le_antisymm ?_ bot_le
  have hempty : IsEmpty {p : V × V // (⊥ : SimpleGraph V).Adj p.1 p.2} :=
    ⟨fun p ↦ by simpa using p.property⟩
  have hc : IsContinuousProperEdgeColoring (⊥ : SimpleGraph V)
      (fun e : (⊥ : SimpleGraph V).edgeSet ↦ False.elim (by simpa using e.property) :
        (⊥ : SimpleGraph V).EdgeLabeling (Fin 0)) :=
    ⟨isProperEdgeColoring_bot _, continuous_of_discreteTopology⟩
  simpa using contEdgeChromaticNumber_le_of_isContinuousProperEdgeColoring hc

/-- The complete graph `⊤` on the discrete space `Fin 2` has continuous chromatic index `1`. -/
theorem contEdgeChromaticNumber_completeGraph_fin_two :
    contEdgeChromaticNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  refine le_antisymm ?_ ?_
  · let c : (⊤ : SimpleGraph (Fin 2)).EdgeLabeling (Fin 1) :=
      EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl)
    have hc : IsContinuousProperEdgeColoring (⊤ : SimpleGraph (Fin 2)) c := by
      refine ⟨?_, continuous_of_discreteTopology⟩
      rw [isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ _
      simp only [top_adj] at h₁ h₂
      fin_cases v <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all
    simpa using contEdgeChromaticNumber_le_of_isContinuousProperEdgeColoring hc
  · calc
      (1 : ℕ∞) = (⊤ : SimpleGraph (Fin 2)).lineGraph.chromaticNumber :=
        chromaticNumber_lineGraph_top_fin_two.symm
      _ ≤ contEdgeChromaticNumber (⊤ : SimpleGraph (Fin 2)) :=
        chromaticNumber_lineGraph_le_contEdgeChromaticNumber _

end SimpleGraphWitnesses

end PaperLib.SimpleGraph

namespace PaperLib.Descriptive

open _root_.Descriptive
open PaperLib.SimpleGraph

section SchreierNeighbors

variable {A : Type*} {n : ℕ}

/-- Explicit finite neighbor set of a vertex `x` in the Schreier graph generated by a finite set
`S : Finset (Fin n → ℤ)`. -/
@[expose]
noncomputable def schreierGraphNeighbors (S : Finset (Fin n → ℤ))
    (x : addFreePart A (Fin n → ℤ)) : Finset (addFreePart A (Fin n → ℤ)) := by
  classical
  exact (S.erase 0).image (fun s ↦ freeShift s x) ∪ (S.erase 0).image (fun s ↦ freeShift (-s) x)

/-- Definitional expansion of `PaperLib.Descriptive.schreierGraphNeighbors`. -/
lemma schreierGraphNeighbors_def (S : Finset (Fin n → ℤ)) (x : addFreePart A (Fin n → ℤ)) :
    schreierGraphNeighbors S x = by
      classical
      exact (S.erase 0).image (fun s ↦ freeShift s x) ∪
        (S.erase 0).image (fun s ↦ freeShift (-s) x) :=
  rfl

/-- Membership in `PaperLib.Descriptive.schreierGraphNeighbors S x` coincides with adjacency to `x`
in `Descriptive.schreierGraph (S : Set (Fin n → ℤ))`. -/
@[simp, grind =]
theorem mem_schreierGraphNeighbors (S : Finset (Fin n → ℤ)) (x y : addFreePart A (Fin n → ℤ)) :
    y ∈ schreierGraphNeighbors S x ↔ (schreierGraph (A := A) (S : Set (Fin n → ℤ))).Adj x y := by
  classical
  simp only [schreierGraphNeighbors, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
    schreierGraph_adj_iff, Finset.mem_coe]
  constructor
  · rintro (⟨s, ⟨hs0, hs⟩, rfl⟩ | ⟨s, ⟨hs0, hs⟩, rfl⟩)
    · exact ⟨fun h ↦ hs0 (eq_zero_of_freeShift_eq h.symm), s, hs, Or.inl rfl⟩
    · exact ⟨fun h ↦ hs0 (neg_eq_zero.mp (eq_zero_of_freeShift_eq h.symm)), s, hs, Or.inr rfl⟩
  · rintro ⟨hxy, s, hs, rfl | rfl⟩
    · exact Or.inl ⟨s, ⟨fun hs0 ↦ hxy (by simp [hs0]), hs⟩, rfl⟩
    · exact Or.inr ⟨s, ⟨fun hs0 ↦ hxy (by simp [hs0]), hs⟩, rfl⟩

/-- Every finite-generator Schreier graph on `Descriptive.addFreePart A (Fin n → ℤ)` is locally
finite. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteSchreierGraph (S : Finset (Fin n → ℤ)) :
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))).LocallyFinite :=
  fun x ↦ Fintype.ofFinset (schreierGraphNeighbors S x) (fun y ↦ mem_schreierGraphNeighbors S x y)

/-- In a Schreier graph generated by a finite symmetric set `S` not containing `0`, every vertex
has degree `S.card`. -/
theorem schreierGraph_degree_eq (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : Fin n → ℤ) ∉ S) (x : addFreePart A (Fin n → ℤ))
    [instF : Fintype ((schreierGraph (A := A) (S : Set (Fin n → ℤ))).neighborSet x)] :
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))).degree x = S.card := by
  classical
  have hneighbors : schreierGraphNeighbors S x = S.image (fun s ↦ freeShift s x) := by
    ext y
    simp only [mem_schreierGraphNeighbors, schreierGraph_adj_iff, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_, s, hs, rfl | rfl⟩
      · exact ⟨s, hs, rfl⟩
      · exact ⟨-s, hSymm s hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨fun h ↦ h0 (by simpa [eq_zero_of_freeShift_eq h.symm] using hs), s, hs, Or.inl rfl⟩
  have heq_inst : instF = locallyFiniteSchreierGraph S x := Subsingleton.elim _ _
  subst heq_inst
  have hcard :
      @Fintype.card ((schreierGraph (A := A) (S : Set (Fin n → ℤ))).neighborSet x)
        (locallyFiniteSchreierGraph S x) = (schreierGraphNeighbors S x).card :=
    Fintype.card_ofFinset (schreierGraphNeighbors S x) (fun y ↦ mem_schreierGraphNeighbors S x y)
  rw [← @_root_.SimpleGraph.card_neighborSet_eq_degree _
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))) x (locallyFiniteSchreierGraph S x),
    hcard, hneighbors]
  exact Finset.card_image_of_injective S fun s₁ s₂ hs ↦ freeShift_eq_iff_eq.mp hs

end SchreierNeighbors

section SchreierContinuousEdgeColoring

variable {A K : Type*} {n : ℕ}

private lemma schreierGraph_adj_freeShift {S : Finset (Fin n → ℤ)} (h0 : (0 : Fin n → ℤ) ∉ S)
    {s : Fin n → ℤ} (hs : s ∈ S) (x : addFreePart A (Fin n → ℤ)) :
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))).Adj x (freeShift s x) :=
  schreierGraph_adj_iff.mpr
    ⟨fun h ↦ h0 (by simpa [eq_zero_of_freeShift_eq h.symm] using hs), s, hs, Or.inl rfl⟩

private lemma exists_mem_freeShift_eq_of_schreierGraph_adj {S : Finset (Fin n → ℤ)}
    (hSymm : ∀ s ∈ S, -s ∈ S) {x y : addFreePart A (Fin n → ℤ)}
    (hadj : (schreierGraph (A := A) (S : Set (Fin n → ℤ))).Adj x y) :
    ∃ s ∈ S, freeShift s x = y := by
  rcases (schreierGraph_adj_iff.mp hadj).2 with ⟨s, hs, h1 | h2⟩
  · exact ⟨s, hs, h1⟩
  · exact ⟨-s, hSymm s hs, h2⟩

/-- For a Hausdorff alphabet `A`, discrete palette `K`, and finite symmetric generating set `S`
not containing `0`, an edge labeling of `Descriptive.schreierGraph (S : Set (Fin n → ℤ))` is a
continuous proper edge coloring if and only if it is proper and the color assigned to each
generator edge `{x, s · x}` depends continuously on `x`. -/
theorem schreierGraph_isContinuousProperEdgeColoring_iff [TopologicalSpace A] [T2Space A]
    [TopologicalSpace K] [DiscreteTopology K] (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S)
    (h0 : (0 : Fin n → ℤ) ∉ S)
    (c : (schreierGraph (A := A) (S : Set (Fin n → ℤ))).EdgeLabeling K) :
    IsContinuousProperEdgeColoring (schreierGraph (A := A) (S : Set (Fin n → ℤ))) c ↔
      (schreierGraph (A := A) (S : Set (Fin n → ℤ))).IsProperEdgeColoring c ∧
        ∀ s (hs : s ∈ S),
          Continuous (fun x : addFreePart A (Fin n → ℤ) ↦
            c.get x (freeShift s x)
              (schreierGraph_adj_iff.mpr
                ⟨fun h ↦ h0 (by simpa [eq_zero_of_freeShift_eq h.symm] using hs),
                  s, hs, Or.inl rfl⟩)) := by
  let G := schreierGraph (A := A) (S : Set (Fin n → ℤ))
  rw [isContinuousProperEdgeColoring_iff]
  refine and_congr_right fun _ ↦ ⟨fun hcont s hs ↦ ?_, fun hgen ↦ ?_⟩
  · exact hcont.comp ((continuous_id.prodMk (continuous_freeShift s)).subtype_mk
      fun x ↦ schreierGraph_adj_freeShift h0 hs x)
  · rw [continuous_iff_continuousAt]
    rintro ⟨⟨x₀, y₀⟩, hadj₀⟩
    -- Step 1: Isolate the unique generator `s₀ ∈ S` with `s₀ · x₀ = y₀` on an open neighborhood.
    rcases exists_mem_freeShift_eq_of_schreierGraph_adj hSymm hadj₀ with ⟨s₀, hs₀, hy₀⟩
    let U : Set (addFreePart A (Fin n → ℤ) × addFreePart A (Fin n → ℤ)) :=
      ⋂ t ∈ (S.erase s₀ : Set (Fin n → ℤ)),
        {p : addFreePart A (Fin n → ℤ) × addFreePart A (Fin n → ℤ) | freeShift t p.1 ≠ p.2}
    have hU_open : IsOpen U :=
      (S.erase s₀).finite_toSet.isOpen_biInter fun t _ ↦
        isOpen_ne_fun ((continuous_freeShift t).comp continuous_fst) continuous_snd
    have hp₀U : (x₀, y₀) ∈ U := by
      simp only [U, Set.mem_iInter, Finset.mem_coe, Finset.mem_erase, Set.mem_ofPred_eq]
      intro t ⟨hts, _⟩ ht_eq
      exact hts (freeShift_eq_iff_eq.mp (ht_eq.trans hy₀.symm))
    -- Step 2: Intersect with the clopen fiber of the `s₀`-edge color at `x₀`.
    let V : Set (addFreePart A (Fin n → ℤ)) :=
      (fun x ↦ c.get x (freeShift s₀ x) (schreierGraph_adj_freeShift h0 hs₀ x)) ⁻¹'
        {c.get x₀ (freeShift s₀ x₀) (schreierGraph_adj_freeShift h0 hs₀ x₀)}
    have hV_open : IsOpen V := (isOpen_discrete _).preimage (hgen s₀ hs₀)
    let W : Set {p : addFreePart A (Fin n → ℤ) × addFreePart A (Fin n → ℤ) // G.Adj p.1 p.2} :=
      Subtype.val ⁻¹' (U ∩ Prod.fst ⁻¹' V)
    have hW_open : IsOpen W :=
      (hU_open.inter (hV_open.preimage continuous_fst)).preimage continuous_subtypeVal
    intro T hT
    rw [mem_nhds_discrete] at hT
    have hp₀W : (⟨(x₀, y₀), hadj₀⟩ :
        {p : addFreePart A (Fin n → ℤ) × addFreePart A (Fin n → ℤ) // G.Adj p.1 p.2}) ∈ W :=
      ⟨hp₀U, rfl⟩
    refine Filter.mem_map.mpr (Filter.mem_of_superset (hW_open.mem_nhds hp₀W) ?_)
    rintro ⟨⟨x, y⟩, hadj⟩ ⟨hpU, hxV⟩
    have hy_eq : freeShift s₀ x = y := by
      rcases exists_mem_freeShift_eq_of_schreierGraph_adj hSymm hadj with ⟨s, hs, hsy⟩
      by_cases hss₀ : s = s₀
      · rwa [hss₀] at hsy
      · exact ((Set.mem_iInter₂.mp hpU) s (Finset.mem_erase.mpr ⟨hss₀, hs⟩) hsy).elim
    have hxV' : c.get x (freeShift s₀ x) (schreierGraph_adj_freeShift h0 hs₀ x) =
        c.get x₀ (freeShift s₀ x₀) (schreierGraph_adj_freeShift h0 hs₀ x₀) := hxV
    simp only [_root_.SimpleGraph.EdgeLabeling.get_eq, hy_eq, hy₀] at hxV'
    simpa [Set.mem_preimage, hxV'] using hT

end SchreierContinuousEdgeColoring

section SchreierChromaticIndex

variable {A : Type*} {n : ℕ}

private noncomputable def zmultiplesCosetRep (s g : Fin n → ℤ) : Fin n → ℤ :=
  Quotient.out (QuotientAddGroup.mk (s := AddSubgroup.zmultiples s) g)

private lemma zmultiplesCosetRep_add (s g : Fin n → ℤ) :
    zmultiplesCosetRep s (g + s) = zmultiplesCosetRep s g := by
  have hq : (QuotientAddGroup.mk (s := AddSubgroup.zmultiples s) (g + s) :
      (Fin n → ℤ) ⧸ AddSubgroup.zmultiples s) =
      QuotientAddGroup.mk (s := AddSubgroup.zmultiples s) g := by
    rw [QuotientAddGroup.eq, show -(g + s) + g = -s by abel]
    exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples s)
  simp only [zmultiplesCosetRep, hq]

private lemma exists_zmultiplesCosetIdx (s g : Fin n → ℤ) :
    ∃ k : ℤ, g = zmultiplesCosetRep s g + k • s := by
  have hq : (QuotientAddGroup.mk (s := AddSubgroup.zmultiples s) (zmultiplesCosetRep s g) :
      (Fin n → ℤ) ⧸ AddSubgroup.zmultiples s) =
      QuotientAddGroup.mk (s := AddSubgroup.zmultiples s) g := Quotient.out_eq _
  rw [QuotientAddGroup.eq, ← sub_eq_neg_add] at hq
  rcases AddSubgroup.mem_zmultiples_iff.mp hq with ⟨k, hk⟩
  exact ⟨k, by rw [hk, add_sub_cancel]⟩

private noncomputable def zmultiplesCosetIdx (s g : Fin n → ℤ) : ℤ :=
  (exists_zmultiplesCosetIdx s g).choose

private lemma zmultiplesCosetIdx_add {s : Fin n → ℤ} (hs0 : s ≠ 0) (g : Fin n → ℤ) :
    zmultiplesCosetIdx s (g + s) = zmultiplesCosetIdx s g + 1 := by
  have h1 : g + s = zmultiplesCosetRep s (g + s) + zmultiplesCosetIdx s (g + s) • s :=
    (exists_zmultiplesCosetIdx s (g + s)).choose_spec
  have h2 : g = zmultiplesCosetRep s g + zmultiplesCosetIdx s g • s :=
    (exists_zmultiplesCosetIdx s g).choose_spec
  rw [zmultiplesCosetRep_add s g] at h1
  have h3 : zmultiplesCosetRep s g + zmultiplesCosetIdx s (g + s) • s =
      zmultiplesCosetRep s g + (zmultiplesCosetIdx s g + 1) • s := by
    rw [← h1, add_zsmul, one_zsmul, ← add_assoc, ← h2]
  have h4 := add_left_cancel h3
  have hs_ex : ∃ i : Fin n, s i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hs0 (funext hall)
  rcases hs_ex with ⟨i, hi⟩
  have hci := congr_fun h4 i
  simp only [Pi.smul_apply, zsmul_eq_mul] at hci
  exact mul_right_cancel₀ hi hci

private lemma not_even_iff_zmultiplesCosetIdx_add {s g : Fin n → ℤ} (hs0 : s ≠ 0)
    (h : Even (zmultiplesCosetIdx s (g + s)) ↔ Even (zmultiplesCosetIdx s g)) : False := by
  rw [zmultiplesCosetIdx_add hs0, Int.even_add_one] at h
  exact iff_not_self h.symm

/-- Every symmetric loopless finite-generator Schreier graph on `Descriptive.addFreePart A
(Fin n → ℤ)` admits a proper `S.card`-edge-coloring (hence has chromatic index at most `S.card`). -/
theorem chromaticNumber_lineGraph_schreierGraph_le (S : Finset (Fin n → ℤ))
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S) :
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber ≤ S.card := by
  classical
  let G := schreierGraph (A := A) (S : Set (Fin n → ℤ))
  -- Step 1: Partition `S = Spos ⊔ (-Spos)` via an injection `emb : (Fin n → ℤ) ↪ ℕ`.
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat (Fin n → ℤ)
  let Spos : Finset (Fin n → ℤ) := S.filter fun s ↦ emb s < emb (-s)
  have hne_neg : ∀ s ∈ S, s ≠ -s := fun s hs heq ↦ by
    have hs0 : s = 0 := by
      ext i
      have hi := congr_fun heq i
      simp only [Pi.neg_apply] at hi
      simp only [Pi.zero_apply]
      omega
    exact h0 (hs0 ▸ hs)
  have hS_union : S = Spos ∪ Spos.image Neg.neg := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Spos]
    constructor
    · intro hs
      rcases lt_or_gt_of_ne (fun h ↦ hne_neg s hs (hemb h)) with hlt | hgt
      · exact Or.inl ⟨hs, hlt⟩
      · exact Or.inr ⟨-s, ⟨hSymm s hs, by simpa using hgt⟩, neg_neg s⟩
    · rintro (⟨hs, _⟩ | ⟨t, ⟨ht, _⟩, rfl⟩)
      · exact hs
      · exact hSymm t ht
  have hS_disj : Disjoint Spos (Spos.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Spos] at hs1
    rcases Finset.mem_image.mp hs2 with ⟨t, ht, rfl⟩
    simp only [Finset.mem_filter, Spos] at ht
    have : emb (-t) < emb t := by simpa using hs1.2
    omega
  have hcard_eq : Fintype.card (↥Spos × Bool) = S.card := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool]
    have h1 : S.card = Spos.card + (Spos.image Neg.neg).card := by
      conv_lhs => rw [hS_union]
      exact Finset.card_union_of_disjoint hS_disj
    have h2 : (Spos.image Neg.neg).card = Spos.card :=
      Finset.card_image_of_injective Spos neg_injective
    omega
  -- Step 2: Fix an orbit transversal and shift-equivariant integer coordinates `coord`.
  let orbSetoid : Setoid (addFreePart A (Fin n → ℤ)) := ⟨SameOrbit, equivalence_sameOrbit⟩
  let orbRep (x : addFreePart A (Fin n → ℤ)) : addFreePart A (Fin n → ℤ) :=
    Quotient.out (Quotient.mk orbSetoid x)
  have horbRep_same : ∀ x, SameOrbit (orbRep x) x := fun x ↦
    @Quotient.exact _ orbSetoid _ _ (Quotient.out_eq (Quotient.mk orbSetoid x))
  let coord (x : addFreePart A (Fin n → ℤ)) : Fin n → ℤ := (horbRep_same x).choose
  have hcoord_freeShift : ∀ g x, coord (freeShift g x) = g + coord x := fun g x ↦ by
    have hrep : orbRep (freeShift g x) = orbRep x := by
      simp only [orbRep, @Quotient.sound _ orbSetoid _ _ (SameOrbit.symm ⟨g, rfl⟩)]
    have h1 : freeShift (coord (freeShift g x)) (orbRep x) = freeShift g x := by
      rw [← hrep]
      exact (horbRep_same (freeShift g x)).choose_spec
    exact freeShift_eq_iff_eq.mp (h1.trans (by rw [freeShift_add, (horbRep_same x).choose_spec]))
  -- Step 3: Color each edge by its unique `s ∈ Spos` and the parity of `zmultiplesCosetIdx`.
  have hedge_dir : ∀ {x y : addFreePart A (Fin n → ℤ)}, G.Adj x y →
      ∃ s : ↥Spos, freeShift s.val x = y ∨ freeShift s.val y = x := by
    intro x y hadj
    rcases (schreierGraph_adj_iff.mp hadj).2 with ⟨s, hs, hxy | hxy⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hne_neg s hs (hemb h)) with hlt | hgt
      · exact ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩, Or.inl hxy⟩
      · exact ⟨⟨-s, Finset.mem_filter.mpr ⟨hSymm s hs, by simpa using hgt⟩⟩,
          Or.inr (by rw [← hxy, freeShift_neg_add])⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hne_neg s hs (hemb h)) with hlt | hgt
      · exact ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hlt⟩⟩,
          Or.inr (by rw [← hxy, freeShift_add_neg])⟩
      · exact ⟨⟨-s, Finset.mem_filter.mpr ⟨hSymm s hs, by simpa using hgt⟩⟩, Or.inl hxy⟩
  let rawColor (x y : addFreePart A (Fin n → ℤ)) (h : G.Adj x y) : ↥Spos × Bool :=
    let s : ↥Spos := (hedge_dir h).choose
    if freeShift s.val x = y then (s, decide (Even (zmultiplesCosetIdx s.val (coord x))))
    else (s, decide (Even (zmultiplesCosetIdx s.val (coord y))))
  have hrawColor_eq : ∀ {x y : addFreePart A (Fin n → ℤ)} (h : G.Adj x y) (s : ↥Spos),
      (freeShift s.val x = y →
        rawColor x y h = (s, decide (Even (zmultiplesCosetIdx s.val (coord x))))) ∧
      (freeShift s.val y = x →
        rawColor x y h = (s, decide (Even (zmultiplesCosetIdx s.val (coord y))))) := by
    intro x y h s
    have hspec := (hedge_dir h).choose_spec
    set t : ↥Spos := (hedge_dir h).choose
    have htlt : emb t.val < emb (-t.val) := (Finset.mem_filter.mp t.property).2
    have hslt : emb s.val < emb (-s.val) := (Finset.mem_filter.mp s.property).2
    constructor
    · intro hsxy
      have hteq : t = s := by
        rcases hspec with htxy | htyx
        · exact Subtype.ext (freeShift_eq_iff_eq.mp (htxy.trans hsxy.symm))
        · have htyx' : freeShift (-t.val) x = y := by rw [← htyx, freeShift_neg_add]
          have heq : -t.val = s.val := freeShift_eq_iff_eq.mp (htyx'.trans hsxy.symm)
          rw [← heq, neg_neg] at hslt; omega
      simp only [rawColor, show (hedge_dir h).choose = t from rfl, hteq, hsxy, ↓reduceIte]
    · intro hsyx
      have hteq : t = s := by
        rcases hspec with htxy | htyx
        · have htxy' : freeShift (-t.val) y = x := by rw [← htxy, freeShift_neg_add]
          have heq : -t.val = s.val := freeShift_eq_iff_eq.mp (htxy'.trans hsyx.symm)
          rw [← heq, neg_neg] at hslt; omega
        · exact Subtype.ext (freeShift_eq_iff_eq.mp (htyx.trans hsyx.symm))
      have hnot : freeShift s.val x ≠ y := fun hsxy ↦
        hne_neg s.val (Finset.mem_filter.mp s.property).1
          (eq_neg_of_add_eq_zero_left
            (eq_zero_of_freeShift_eq (by rw [freeShift_add, hsyx, hsxy])))
      simp only [rawColor, show (hedge_dir h).choose = t from rfl, hteq, hnot, ↓reduceIte]
  let c : G.EdgeLabeling (↥Spos × Bool) :=
    _root_.SimpleGraph.EdgeLabeling.mk rawColor fun x y h ↦ by
    rcases hedge_dir h with ⟨s, hsxy | hsyx⟩
    · rw [(hrawColor_eq h.symm s).2 hsxy, (hrawColor_eq h s).1 hsxy]
    · rw [(hrawColor_eq h.symm s).1 hsyx, (hrawColor_eq h s).2 hsyx]
  -- Step 4: Verify properness and transfer the palette `↥Spos × Bool` to `Fin S.card`.
  have hc_proper : G.IsProperEdgeColoring c := by
    rw [_root_.SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change rawColor v w₁ h₁ = rawColor v w₂ h₂ at hcol
    rcases hedge_dir h₁ with ⟨s₁, hs₁ | hs₁⟩ <;> rcases hedge_dir h₂ with ⟨s₂, hs₂ | hs₂⟩
    · rw [(hrawColor_eq h₁ s₁).1 hs₁, (hrawColor_eq h₂ s₂).1 hs₂] at hcol
      have hs : s₁ = s₂ := congrArg Prod.fst hcol
      rw [← hs₁, ← hs₂, hs]
    · rw [(hrawColor_eq h₁ s₁).1 hs₁, (hrawColor_eq h₂ s₂).2 hs₂] at hcol
      obtain ⟨rfl, hbool⟩ := Prod.mk.inj hcol
      have hev : Even (zmultiplesCosetIdx s₁.val (coord v)) ↔
          Even (zmultiplesCosetIdx s₁.val (coord w₂)) := by simpa using hbool
      have hs₁0 : s₁.val ≠ 0 := fun h0' ↦ h0 (h0' ▸ (Finset.mem_filter.mp s₁.property).1)
      rw [← hs₂, hcoord_freeShift, add_comm] at hev
      exact False.elim (not_even_iff_zmultiplesCosetIdx_add hs₁0 hev)
    · rw [(hrawColor_eq h₁ s₁).2 hs₁, (hrawColor_eq h₂ s₂).1 hs₂] at hcol
      obtain ⟨rfl, hbool⟩ := Prod.mk.inj hcol
      have hev : Even (zmultiplesCosetIdx s₁.val (coord w₁)) ↔
          Even (zmultiplesCosetIdx s₁.val (coord v)) := by simpa using hbool
      have hs₁0 : s₁.val ≠ 0 := fun h0' ↦ h0 (h0' ▸ (Finset.mem_filter.mp s₁.property).1)
      rw [← hs₁, hcoord_freeShift, add_comm] at hev
      exact False.elim (not_even_iff_zmultiplesCosetIdx_add hs₁0 hev.symm)
    · rw [(hrawColor_eq h₁ s₁).2 hs₁, (hrawColor_eq h₂ s₂).2 hs₂] at hcol
      have hs : s₁ = s₂ := congrArg Prod.fst hcol
      rw [hs] at hs₁
      exact freeShift_injective s₂.val (hs₁.trans hs₂.symm)
  let eFin : (↥Spos × Bool) ≃ Fin S.card := Fintype.equivFinOfCardEq hcard_eq
  exact (_root_.SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr
    ⟨c.compRight eFin, hc_proper.compRight_of_injective eFin.injective⟩).chromaticNumber_le

/-- When `Descriptive.addFreePart A (Fin n → ℤ)` is nonempty, the chromatic index of any
symmetric loopless finite-generator Schreier graph equals `S.card`. -/
theorem chromaticNumber_lineGraph_schreierGraph [Nonempty (addFreePart A (Fin n → ℤ))]
    (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S) :
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber = S.card := by
  refine le_antisymm (chromaticNumber_lineGraph_schreierGraph_le S hSymm h0) ?_
  obtain ⟨x⟩ := ‹Nonempty (addFreePart A (Fin n → ℤ))›
  have instF : Fintype ((schreierGraph (A := A) (S : Set (Fin n → ℤ))).neighborSet x) :=
    locallyFiniteSchreierGraph S x
  have hdeg := _root_.SimpleGraph.degree_le_chromaticNumber_lineGraph
    (schreierGraph (A := A) (S : Set (Fin n → ℤ))) x
  rwa [schreierGraph_degree_eq S hSymm h0 x] at hdeg

/-- On the binary free part `Descriptive.addFreePart Bool (Fin n → ℤ)`, the chromatic index of any
symmetric loopless finite-generator Schreier graph equals `S.card`. -/
theorem chromaticNumber_lineGraph_schreierGraph_bool (S : Finset (Fin n → ℤ))
    (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S) :
    (schreierGraph (A := Bool) (S : Set (Fin n → ℤ))).lineGraph.chromaticNumber = S.card := by
  have hne : Nonempty (addFreePart Bool (Fin n → ℤ)) :=
    (nontrivial_addFreePart_bool_intVec n).to_nonempty
  exact chromaticNumber_lineGraph_schreierGraph S hSymm h0

end SchreierChromaticIndex

section SchreierPerfectMatching

variable {A : Type*} {n : ℕ}

/-- Every continuous `S.card`-edge-coloring of a symmetric loopless finite-generator Schreier graph
with nonempty generating set `S` induces a continuous perfect matching. -/
theorem exists_isContinuousPerfectMatching_of_continuousEdgeColorable [TopologicalSpace A]
    [T2Space A] (S : Finset (Fin n → ℤ)) (hSymm : ∀ s ∈ S, -s ∈ S) (h0 : (0 : Fin n → ℤ) ∉ S)
    (hSne : S.Nonempty)
    (hcol : ContinuousEdgeColorable (schreierGraph (A := A) (S : Set (Fin n → ℤ))) S.card) :
    ∃ μ, IsContinuousPerfectMatching (schreierGraph (A := A) (S : Set (Fin n → ℤ))) μ := by
  classical
  rcases hcol with ⟨c, hc⟩
  have hgen_cont :=
    ((schreierGraph_isContinuousProperEdgeColoring_iff S hSymm h0 c).mp hc).2
  let k₀ : Fin S.card := ⟨0, Finset.card_pos.mpr hSne⟩
  -- Step 1: At each vertex `x`, extract the unique generator `dir x ∈ S` of color `k₀`.
  have hex_uniq : ∀ x : addFreePart A (Fin n → ℤ),
      ∃! s : ↥S, c.get x (freeShift s.val x) (schreierGraph_adj_freeShift h0 s.property x) =
          k₀ := by
    intro x
    let f : ↥S → Fin S.card :=
      fun s ↦ c.get x (freeShift s.val x) (schreierGraph_adj_freeShift h0 s.property x)
    have hf_inj : Function.Injective f := fun s₁ s₂ hfeq ↦
      Subtype.ext (freeShift_eq_iff_eq.mp
        (_root_.SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc.1 x
          (freeShift s₁.val x) (freeShift s₂.val x)
          (schreierGraph_adj_freeShift h0 s₁.property x)
              (schreierGraph_adj_freeShift h0 s₂.property x) hfeq))
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_coe, Fintype.card_fin]⟩
    rcases hf_bij.2 k₀ with ⟨s, hs⟩
    exact ⟨s, hs, fun t ht ↦ hf_inj (ht.trans hs.symm)⟩
  let dir (x : addFreePart A (Fin n → ℤ)) : ↥S := (hex_uniq x).choose
  have hdir_spec : ∀ x,
      c.get x (freeShift (dir x).val x) (schreierGraph_adj_freeShift h0 (dir x).property x) = k₀ :=
    fun x ↦ (hex_uniq x).choose_spec.1
  have hdir_uniq : ∀ x (s : ↥S),
      c.get x (freeShift s.val x) (schreierGraph_adj_freeShift h0 s.property x) = k₀ → s = dir x :=
    fun x s hs ↦ (hex_uniq x).choose_spec.2 s hs
  -- Step 2: Define `μ x = dir x · x` and verify continuity, adjacency, and involutivity.
  let μ (x : addFreePart A (Fin n → ℤ)) : addFreePart A (Fin n → ℤ) := freeShift (dir x).val x
  refine ⟨μ, ?_, fun x ↦ schreierGraph_adj_freeShift h0 (dir x).property x, fun x ↦ ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    let s₀ : ↥S := dir x₀
    let U : Set (addFreePart A (Fin n → ℤ)) :=
      (fun x ↦ c.get x (freeShift s₀.val x) (schreierGraph_adj_freeShift h0 s₀.property x)) ⁻¹' {k₀}
    have hU_open : IsOpen U := (isOpen_discrete _).preimage (hgen_cont s₀.val s₀.property)
    exact (continuous_freeShift s₀.val).continuousAt.congr
      (Filter.mem_of_superset (hU_open.mem_nhds (hdir_spec x₀)) fun x hx ↦ by
        have hdx : s₀ = dir x := hdir_uniq x s₀ hx
        change freeShift s₀.val x = freeShift (dir x).val x
        rw [hdx])
  · let s : ↥S := dir x
    let ns : ↥S := ⟨-s.val, hSymm s.val s.property⟩
    have hback : freeShift ns.val (μ x) = x := by simp only [μ, ns, s, freeShift_neg_add]
    have hcol_back :
        c.get (μ x) (freeShift ns.val (μ x)) (schreierGraph_adj_freeShift h0 ns.property
            (μ x)) = k₀ := by
      have hget : c.get (μ x) (freeShift ns.val (μ x))
          (schreierGraph_adj_freeShift h0 ns.property (μ x)) =
          c.get x (freeShift s.val x) (schreierGraph_adj_freeShift h0 s.property x) := by
        simp only [_root_.SimpleGraph.EdgeLabeling.get_eq, hback, μ, s, Sym2.eq_swap]
      rw [hget]
      exact hdir_spec x
    simp only [μ, ← hdir_uniq (μ x) ns hcol_back, ns, s, freeShift_neg_add]

end SchreierPerfectMatching

section SchreierWitnesses

private def diracFreeOne : addFreePart Bool (Fin 1 → ℤ) :=
  ⟨fun h ↦ decide (h = 0), fun g hg heq ↦ by
    have hval := congr_fun heq (-g)
    simp [SymbolicDynamics.FullShift.shift_apply, neg_ne_zero.mpr hg] at hval⟩

private lemma exists_outside_orbit_in_cylinder (N : ℕ) :
    ∃ y ∈ freeCylinder (supBallFinset 1 N) diracFreeOne.val, ¬ SameOrbit diracFreeOne y := by
  let w : Fin 1 → ℤ := fun _ ↦ (N : ℤ) + 2
  have hy_mem : (fun h : Fin 1 → ℤ ↦ decide (h = 0 ∨ h = w)) ∈ addFreePart Bool (Fin 1 → ℤ) := by
    intro g hg heq
    have h0' := congr_fun heq 0
    simp only [SymbolicDynamics.FullShift.shift_apply, add_zero, true_or, decide_true,
      decide_eq_true_eq] at h0'
    rcases h0' with hg0 | hgw
    · exact hg hg0
    · have hw' := congr_fun heq w
      simp only [SymbolicDynamics.FullShift.shift_apply, or_true, decide_true,
        decide_eq_true_eq] at hw'
      have hg0val : g 0 = (N : ℤ) + 2 := congr_fun hgw 0
      rcases hw' with h1 | h2
      · have h10 := congr_fun h1 0; simp only [Pi.add_apply, Pi.zero_apply, w] at h10; omega
      · have h20 := congr_fun h2 0; simp only [Pi.add_apply, w] at h20; omega
  let y : addFreePart Bool (Fin 1 → ℤ) := ⟨fun h ↦ decide (h = 0 ∨ h = w), hy_mem⟩
  refine ⟨y, fun h hh ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hh0 : (h 0).natAbs ≤ N :=
      (natAbs_le_intVecSupNorm h 0).trans (mem_supBallFinset_iff.mp hh)
    have hhw : h ≠ w := fun heq ↦ by have := congr_fun heq 0; simp only [w] at this; omega
    simp [y, diracFreeOne, hhw]
  · have h1 := congr_fun (congr_arg Subtype.val hg) 0
    have h2 := congr_fun (congr_arg Subtype.val hg) w
    simp only [val_freeShift, SymbolicDynamics.FullShift.shift_apply, add_zero, true_or, or_true,
      decide_true, decide_eq_true_eq, diracFreeOne, y] at h1 h2
    rw [h1, zero_add] at h2
    have hw0 := congr_fun h2 0
    simp only [Pi.zero_apply, w] at hw0
    omega

/-- Sharpness witness: on the standard Schreier graph `Descriptive.stdSchreierGraph Bool 1`
(generated by `{±e₀}` of degree `2`), there exists a proper `2`-edge-coloring that is not
continuous, distinguishing ordinary chromatic index from continuous chromatic index. -/
theorem exists_isProperEdgeColoring_not_continuous_stdSchreierGraph_bool_one :
    ∃ c : (stdSchreierGraph Bool 1).EdgeLabeling (Fin 2),
      (stdSchreierGraph Bool 1).IsProperEdgeColoring c ∧
        ¬ IsContinuousProperEdgeColoring (stdSchreierGraph Bool 1) c := by
  classical
  -- Step 1: Identify `stdSchreierGraph Bool 1` with the Schreier graph of `S = {±e₀}` and obtain
  -- a proper `2`-edge-coloring `c₀`.
  let e₀ : Fin 1 → ℤ := Combinatorics.Grid.stdBasisVec 1 0
  let S : Finset (Fin 1 → ℤ) := {e₀, -e₀}
  have hSymm : ∀ s ∈ S, -s ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg e₀)
  have h0 : (0 : Fin 1 → ℤ) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Combinatorics.Grid.stdBasisVec_ne_zero 0).symm,
      fun h ↦ Combinatorics.Grid.stdBasisVec_ne_zero 0 (neg_eq_zero.mp h.symm)⟩
  have hG_eq : stdSchreierGraph Bool 1 = schreierGraph (A := Bool) (S : Set (Fin 1 → ℤ)) := by
    ext x y
    simp only [stdSchreierGraph_adj_iff, schreierGraph_adj_iff, Finset.mem_coe, S,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, h⟩
      rw [Subsingleton.elim k 0] at h
      refine ⟨fun hxy ↦ ?_, e₀, Or.inl rfl, h⟩
      subst hxy
      rcases h with h1 | h2
      · exact Combinatorics.Grid.stdBasisVec_ne_zero 0 (eq_zero_of_freeShift_eq h1)
      · exact Combinatorics.Grid.stdBasisVec_ne_zero 0 (neg_eq_zero.mp (eq_zero_of_freeShift_eq h2))
    · rintro ⟨_, s, rfl | rfl, h1 | h2⟩
      · exact ⟨0, Or.inl h1⟩
      · exact ⟨0, Or.inr h2⟩
      · exact ⟨0, Or.inr h1⟩
      · exact ⟨0, Or.inl (by simpa using h2)⟩
  have hcard : S.card = 2 := by
    have hne : e₀ ≠ -e₀ := fun h ↦ by
      have h0' := congr_fun h 0
      simp [e₀, Combinatorics.Grid.stdBasisVec_self] at h0'
    simp [S, hne]
  have hcol2 : (stdSchreierGraph Bool 1).lineGraph.Colorable 2 :=
    _root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp <| by
      rw [hG_eq]
      simpa [hcard] using chromaticNumber_lineGraph_schreierGraph_le (A := Bool) S hSymm h0
  rcases _root_.SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol2
    with ⟨c₀, hc₀⟩
  -- Step 2: Flip colors on the single non-open orbit of `diracFreeOne` to break continuity.
  let flip : Fin 2 → Fin 2 := fun k ↦ if k = 0 then 1 else 0
  have hflip_inj : Function.Injective flip := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [flip]
  let c : (stdSchreierGraph Bool 1).EdgeLabeling (Fin 2) :=
    _root_.SimpleGraph.EdgeLabeling.mk
      (fun x y h ↦ if SameOrbit diracFreeOne x then flip (c₀.get x y h) else c₀.get x y h)
      (fun x y h ↦ by
        have hsame : SameOrbit diracFreeOne y ↔ SameOrbit diracFreeOne x :=
          ⟨fun hy ↦ hy.trans (sameOrbit_of_schreierGraph_adj h.symm),
            fun hx ↦ hx.trans (sameOrbit_of_schreierGraph_adj h)⟩
        by_cases hx : SameOrbit diracFreeOne x
        · simp [hx, hsame.mpr hx, _root_.SimpleGraph.EdgeLabeling.get_eq, Sym2.eq_swap]
        · simp [hx, mt hsame.mp hx, _root_.SimpleGraph.EdgeLabeling.get_eq, Sym2.eq_swap])
  have hc_proper : (stdSchreierGraph Bool 1).IsProperEdgeColoring c := by
    rw [_root_.SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    change (if SameOrbit diracFreeOne v then flip (c₀.get v w₁ h₁) else c₀.get v w₁ h₁) =
      (if SameOrbit diracFreeOne v then flip (c₀.get v w₂ h₂) else c₀.get v w₂ h₂) at hcol
    have hcol₀ : c₀.get v w₁ h₁ = c₀.get v w₂ h₂ := by
      by_cases hv : SameOrbit diracFreeOne v
      · simp only [hv, ↓reduceIte] at hcol
        exact hflip_inj hcol
      · simpa [hv] using hcol
    exact _root_.SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hc₀ v w₁ w₂ h₁ h₂ hcol₀
  by_cases hcont₀ : IsContinuousProperEdgeColoring (stdSchreierGraph Bool 1) c₀
  · refine ⟨c, hc_proper, fun hcont ↦ ?_⟩
    have hadj : ∀ x : addFreePart Bool (Fin 1 → ℤ),
        (stdSchreierGraph Bool 1).Adj x (freeShift e₀ x) :=
      fun x ↦ stdSchreierGraph_adj_iff.mpr ⟨0, Or.inl rfl⟩
    have hφ : Continuous (fun x : addFreePart Bool (Fin 1 → ℤ) ↦
        (⟨(x, freeShift e₀ x), hadj x⟩ :
          {p : addFreePart Bool (Fin 1 → ℤ) × addFreePart Bool (Fin 1 → ℤ) //
            (stdSchreierGraph Bool 1).Adj p.1 p.2})) :=
      (continuous_id.prodMk (continuous_freeShift e₀)).subtype_mk _
    have hU_open : IsOpen {x : addFreePart Bool (Fin 1 → ℤ) |
        c.get x (freeShift e₀ x) (hadj x) ≠ c₀.get x (freeShift e₀ x) (hadj x)} :=
      isOpen_ne_fun (hcont.2.comp hφ) (hcont₀.2.comp hφ)
    have hU_eq : {x : addFreePart Bool (Fin 1 → ℤ) |
        c.get x (freeShift e₀ x) (hadj x) ≠ c₀.get x (freeShift e₀ x) (hadj x)} =
        {x : addFreePart Bool (Fin 1 → ℤ) | SameOrbit diracFreeOne x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      change (if SameOrbit diracFreeOne x then flip (c₀.get x (freeShift e₀ x) (hadj x))
        else c₀.get x (freeShift e₀ x) (hadj x)) ≠ c₀.get x (freeShift e₀ x) (hadj x) ↔
          SameOrbit diracFreeOne x
      by_cases hx : SameOrbit diracFreeOne x
      · simp only [hx, ↓reduceIte, iff_true]
        generalize c₀.get x (freeShift e₀ x) (hadj x) = k
        fin_cases k <;> decide
      · simp [hx]
    rw [hU_eq] at hU_open
    rcases exists_freeCylinder_supBall_subset_of_isOpen hU_open (SameOrbit.refl diracFreeOne)
      with ⟨N, hN⟩
    rcases exists_outside_orbit_in_cylinder N with ⟨y, hy_cyl, hy_not⟩
    exact hy_not (hN hy_cyl)
  · exact ⟨c₀, hc₀, hcont₀⟩

end SchreierWitnesses

end PaperLib.Descriptive
