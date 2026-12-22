/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.SetTheory.Descriptive.BorelChromatic
public import TauCeti.Combinatorics.Graph.LineGraph

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import TauCeti.Topology.Bases

/-!
# Borel Edge Chromatic Numbers and Multigraph Edge Colorings

This module develops Borel proper edge colorings and Borel chromatic indices `χ'_B(G)` for simple
graphs (`SimpleGraph`) and multigraphs (`Graph`), formulates the two-ended Borel edge-coloring
(Borel Vizing) conjecture with its universe invariance over standard Borel spaces, and establishes
exact evaluations and non-measurability counterexamples. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SimpleGraph.IsBorelProperEdgeColoring`: a proper edge coloring of a simple graph whose
  ordered-pair preimages of measurable color sets are measurable.
* `PaperLib.SimpleGraph.borelEdgeChromaticSet`,
  `PaperLib.SimpleGraph.borelEdgeChromaticNumber`: the set of realized Polish-space palette
  cardinalities and the Borel edge chromatic number `χ'_B(G)` of a simple graph.
* `PaperLib.Graph.IsBorelGraph`: Borel multigraphs with measurable vertex set, edge set, and
  incidence link relation.
* `PaperLib.Graph.IsBorelEdgeColoring`, `PaperLib.Graph.borelEdgeChromaticSet`,
  `PaperLib.Graph.borelEdgeChromaticNumber`: Borel proper edge colorings and Borel edge chromatic
  number `χ'_B(G)` of a multigraph.
* `PaperLib.SimpleGraph.TwoEndedBorelEdgeChromaticConjectureFor`,
  `PaperLib.SimpleGraph.TwoEndedBorelEdgeChromaticConjecture`: the two-ended Borel Vizing
  conjecture over measurable and standard Borel spaces.

## Main results

* `PaperLib.SimpleGraph.IsBorelGraph.borelEdgeChromaticNumber_le_of_measurable_injective_hom`,
  `PaperLib.SimpleGraph.IsBorelGraph.borelEdgeChromaticNumber_mono`,
  `PaperLib.SimpleGraph.IsBorelGraph.borelEdgeChromaticNumber_induce_le`: monotonicity of `χ'_B(G)`
  under injective measurable homomorphisms, Borel subgraphs, and induced subgraphs.
* `PaperLib.SimpleGraph.borelEdgeChromaticNumber_le_natCast_iff`,
  `PaperLib.SimpleGraph.borelEdgeChromaticNumber_lt_aleph0_iff`,
  `PaperLib.SimpleGraph.borelEdgeChromaticNumber_le_aleph0_iff`: finite and countable palette
  characterizations for simple graphs.
* `PaperLib.Graph.borelEdgeChromaticNumber_mono`,
  `PaperLib.Graph.borelEdgeChromaticNumber_deleteEdges_le`,
  `PaperLib.Graph.borelEdgeChromaticNumber_le_natCast_iff`,
  `PaperLib.Graph.borelEdgeChromaticNumber_lt_aleph0_iff`,
  `PaperLib.Graph.borelEdgeChromaticNumber_le_aleph0_iff`: monotonicity, edge deletion, and
  finite/countable palette characterizations for multigraphs.
* `PaperLib.SimpleGraph.twoEndedBorelEdgeChromaticConjecture_iff_univ`: universe invariance of the
  two-ended Borel Vizing conjecture across all universes.
* `PaperLib.SimpleGraph.borelEdgeChromaticNumber_hasse_int`,
  `PaperLib.SimpleGraph.borelEdgeChromaticNumber_top_fin_three`,
  `PaperLib.Descriptive.borelEdgeChromaticNumber_matchingGraph`,
  `PaperLib.Graph.borelEdgeChromaticNumber_banana_fin`,
  `PaperLib.SimpleGraph.exists_isProperEdgeColoring_not_isBorelProperEdgeColoring`,
  `PaperLib.Graph.exists_edgeColoring_not_isBorelEdgeColoring`: exact evaluations and
  non-measurability separations.

## References

* A. S. Kechris, S. Solecki, and S. B. Todorčević, "Borel Chromatic Numbers",
  *Advances in Mathematics* **141** (1999), 1–44, DOI `10.1006/aima.1998.1771`.
* A. S. Marks, "A determinacy approach to Borel combinatorics",
  *Journal of the American Mathematical Society* **29** (2016), 579–600,
  DOI `10.1090/jams/836`.
* J. Grebík and O. Pikhurko, "Measurable versions of Vizing's theorem",
  *Advances in Mathematics* **374** (2020), 107378, DOI `10.1016/j.aim.2020.107378`.
* O. Pikhurko, "Borel combinatorics of locally finite graphs", in *Surveys in Combinatorics 2021*,
  Cambridge University Press, 2021, DOI `10.1017/9781009036214.008`.
* F. Weilacher, "Borel Vizing's Theorem for 2-Ended Groups", arXiv:`2101.12740` (2021).
* A. Bernshteyn and A. Dhawan, "Borel Vizing's theorem for graphs of subexponential growth",
  *Proceedings of the American Mathematical Society* **153** (2025), 881–892,
  DOI `10.1090/proc/17048`.

## Tags

descriptive set theory, Borel graph, Borel edge coloring, Borel chromatic index, Vizing theorem
-/

public section

open Cardinal MeasureTheory Set

private lemma le_of_lt_natCast_succ {κ : Cardinal.{0}} {n : ℕ}
    (h : κ < ((n + 1 : ℕ) : Cardinal.{0})) : κ ≤ (n : Cardinal.{0}) := by
  rcases Cardinal.lt_aleph0.mp (h.trans Cardinal.natCast_lt_aleph0) with ⟨m, rfl⟩
  exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast h)

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

section BorelEdgeColoring

variable {X : Type*} [MeasurableSpace X]

/-- An edge labeling `c : G.EdgeLabeling α` of `G : SimpleGraph X` is a **Borel proper edge
coloring** if `c` is proper and `{p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s}`
is measurable in `X × X` for every measurable `s : Set α`. -/
def IsBorelProperEdgeColoring (G : SimpleGraph X) {α : Type*} [MeasurableSpace α]
    (c : G.EdgeLabeling α) : Prop :=
  G.IsProperEdgeColoring c ∧
    ∀ ⦃s : Set α⦄, MeasurableSet s →
      MeasurableSet {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s}

/-- Unfolding equivalence for `PaperLib.SimpleGraph.IsBorelProperEdgeColoring`. -/
@[grind =]
lemma isBorelProperEdgeColoring_iff {G : SimpleGraph X} {α : Type*} [MeasurableSpace α]
    {c : G.EdgeLabeling α} :
    IsBorelProperEdgeColoring G c ↔
      G.IsProperEdgeColoring c ∧
        ∀ ⦃s : Set α⦄, MeasurableSet s →
          MeasurableSet {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s} :=
  Iff.rfl

/-- Every Borel proper edge coloring is a proper edge coloring. -/
lemma IsBorelProperEdgeColoring.isProperEdgeColoring {G : SimpleGraph X} {α : Type*}
    [MeasurableSpace α] {c : G.EdgeLabeling α} (hc : IsBorelProperEdgeColoring G c) :
    G.IsProperEdgeColoring c :=
  hc.1

/-- Ordered-pair preimages under a Borel proper edge coloring are measurable in `X × X`. -/
@[measurability]
lemma IsBorelProperEdgeColoring.measurableSet_pair_preimage {G : SimpleGraph X} {α : Type*}
    [MeasurableSpace α] {c : G.EdgeLabeling α} (hc : IsBorelProperEdgeColoring G c)
    {s : Set α} (hs : MeasurableSet s) :
    MeasurableSet {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s} :=
  hc.2 hs

/-- Every simple graph admitting a Borel proper edge coloring is a Borel graph. -/
theorem IsBorelProperEdgeColoring.isBorelGraph {G : SimpleGraph X} {α : Type*}
    [MeasurableSpace α] {c : G.EdgeLabeling α} (hc : IsBorelProperEdgeColoring G c) :
    G.IsBorelGraph := by
  rw [isBorelGraph_iff]
  have heq : {p : X × X | G.Adj p.1 p.2} =
      {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ (univ : Set α)} := by ext p; simp
  rw [heq]
  exact hc.measurableSet_pair_preimage MeasurableSet.univ

/-- Post-composing a Borel proper edge coloring with an injective measurable map stays Borel. -/
theorem IsBorelProperEdgeColoring.compRight_of_injective {G : SimpleGraph X} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {c : G.EdgeLabeling α}
    (hc : IsBorelProperEdgeColoring G c) {f : α → β} (hf_meas : Measurable f)
    (hf_inj : Function.Injective f) :
    IsBorelProperEdgeColoring G (c.compRight f) := by
  refine ⟨hc.isProperEdgeColoring.compRight_of_injective hf_inj, fun s hs ↦ ?_⟩
  simpa [EdgeLabeling.compRight_apply] using hc.measurableSet_pair_preimage (hf_meas hs)

/-- Pulling back a Borel proper edge coloring along an injective measurable graph homomorphism
from a Borel graph yields a Borel proper edge coloring. -/
theorem IsBorelProperEdgeColoring.pullback_of_injective {Y : Type*} [MeasurableSpace Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (hH : H.IsBorelGraph) {α : Type*}
    [MeasurableSpace α] {c : G.EdgeLabeling α} (hc : IsBorelProperEdgeColoring G c)
    (f : H →g G) (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    IsBorelProperEdgeColoring H (c.pullback f) := by
  refine ⟨hc.isProperEdgeColoring.pullback_of_injective f hf_inj, fun s hs ↦ ?_⟩
  have heq :
      {p : Y × Y | ∃ h : H.Adj p.1 p.2, (c.pullback f) ⟨s(p.1, p.2), h⟩ ∈ s} =
        {p : Y × Y | H.Adj p.1 p.2} ∩
          Prod.map f f ⁻¹' {q : X × X | ∃ h : G.Adj q.1 q.2, c ⟨s(q.1, q.2), h⟩ ∈ s} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, EdgeLabeling.pullback_apply]
    exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, f.map_rel h, hm⟩, fun ⟨h, _, hm⟩ ↦ ⟨h, hm⟩⟩
  rw [heq]
  exact hH.measurableSet_adj.inter
    ((hc.measurableSet_pair_preimage hs).preimage (hf_meas.prodMap hf_meas))

/-- Restricting a Borel proper edge coloring of `G` to a Borel subgraph `H ≤ G` stays Borel. -/
theorem IsBorelProperEdgeColoring.mono {G H : SimpleGraph X} (hH : H.IsBorelGraph)
    (hle : H ≤ G) {α : Type*} [MeasurableSpace α] {c : G.EdgeLabeling α}
    (hc : IsBorelProperEdgeColoring G c) :
    IsBorelProperEdgeColoring H (c.pullback (Hom.ofLE hle)) :=
  hc.pullback_of_injective hH (Hom.ofLE hle) measurable_id Function.injective_id

/-- A proper edge coloring `c` of a Borel graph `G` is Borel proper if it agrees on adjacent
pairs with a measurable map `cPair : X × X → α`. -/
theorem isBorelProperEdgeColoring_of_pairMap {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {α : Type*} [MeasurableSpace α] {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c)
    {cPair : X × X → α} (hcPair_meas : Measurable cPair)
    (hcPair_eq : ∀ ⦃x y : X⦄ (h : G.Adj x y), cPair (x, y) = c ⟨s(x, y), h⟩) :
    IsBorelProperEdgeColoring G c := by
  refine ⟨hc, fun s hs ↦ ?_⟩
  have heq : {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s} =
      {p : X × X | G.Adj p.1 p.2} ∩ cPair ⁻¹' s := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨h, hm⟩ ↦ ⟨h, (hcPair_eq h).symm ▸ hm⟩, fun ⟨h, hm⟩ ↦ ⟨h, (hcPair_eq h) ▸ hm⟩⟩
  rw [heq]
  exact hG.measurableSet_adj.inter (hcPair_meas hs)

/-- Every edge labeling on `⊥ : SimpleGraph X` is a Borel proper edge coloring. -/
@[simp]
theorem isBorelProperEdgeColoring_bot {α : Type*} [MeasurableSpace α]
    (c : (⊥ : SimpleGraph X).EdgeLabeling α) :
    IsBorelProperEdgeColoring (⊥ : SimpleGraph X) c := by
  refine ⟨isProperEdgeColoring_bot c, fun s _ ↦ ?_⟩
  have heq :
      {p : X × X | ∃ h : (⊥ : SimpleGraph X).Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ s} = ∅ := by
    ext p; simp
  rw [heq]
  exact MeasurableSet.empty

private lemma exists_isBorelProperEdgeColoring_of_cardinal_le {G : SimpleGraph X}
    {α Y : Type} [MeasurableSpace α] [Countable α] [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {c : G.EdgeLabeling Y}
    (hc : IsBorelProperEdgeColoring G c) (hcard : #(range c) ≤ #α) :
    ∃ c' : G.EdgeLabeling α, IsBorelProperEdgeColoring G c' := by
  obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def _ _).mp hcard
  let c' : G.EdgeLabeling α := fun edge ↦ e (rangeFactorization c edge)
  refine ⟨c', fun _ _ hadj hEq ↦ hc.isProperEdgeColoring hadj (congrArg Subtype.val (he hEq)),
    fun s _ ↦ ?_⟩
  have hS : {p : X × X | ∃ h : G.Adj p.1 p.2, c' ⟨s(p.1, p.2), h⟩ ∈ s} =
      ⋃ a : s, {p : X × X | ∃ h : G.Adj p.1 p.2, c' ⟨s(p.1, p.2), h⟩ = a.val} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨h, hm⟩ ↦ ⟨_, hm, h, rfl⟩, fun ⟨_, hm, h, hEq⟩ ↦ ⟨h, hEq ▸ hm⟩⟩
  rw [hS]
  refine MeasurableSet.iUnion fun a ↦ ?_
  by_cases ha : a.val ∈ range e
  · obtain ⟨⟨y, _⟩, hya⟩ := ha
    have heq : {p : X × X | ∃ h : G.Adj p.1 p.2, c' ⟨s(p.1, p.2), h⟩ = a.val} =
        {p : X × X | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ ({y} : Set Y)} := by
      rw [← hya]
      ext p
      simp only [mem_ofPred_eq, mem_singleton_iff, c']
      exact exists_congr fun h ↦ by rw [he.eq_iff, Subtype.ext_iff]; exact Iff.rfl
    rw [heq]
    exact hc.measurableSet_pair_preimage isClosed_singleton.measurableSet
  · have heq : {p : X × X | ∃ h : G.Adj p.1 p.2, c' ⟨s(p.1, p.2), h⟩ = a.val} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h, hEq⟩
      exact ha ⟨rangeFactorization c ⟨s(p.1, p.2), h⟩, hEq⟩
    rw [heq]
    exact MeasurableSet.empty

/-- The set of cardinalities `#(Set.range c)` of Borel proper edge colorings
`c : G.EdgeLabeling Y` into Polish Borel spaces `Y : Type`. -/
def borelEdgeChromaticSet (G : SimpleGraph X) : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : G.EdgeLabeling Y),
    IsBorelProperEdgeColoring G c ∧ #(range c) = κ}

/-- Membership characterization for `PaperLib.SimpleGraph.borelEdgeChromaticSet`. -/
@[grind =]
lemma mem_borelEdgeChromaticSet_iff {G : SimpleGraph X} {κ : Cardinal.{0}} :
    κ ∈ borelEdgeChromaticSet G ↔ ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : G.EdgeLabeling Y),
      IsBorelProperEdgeColoring G c ∧ #(range c) = κ :=
  Iff.rfl

/-- Palette cardinality `#(Set.range c)` of a Borel proper edge coloring lies in
`borelEdgeChromaticSet G`. -/
lemma mem_borelEdgeChromaticSet_of_isBorelProperEdgeColoring {G : SimpleGraph X} {Y : Type}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : G.EdgeLabeling Y} (hc : IsBorelProperEdgeColoring G c) :
    #(range c) ∈ borelEdgeChromaticSet G :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, c, hc, rfl⟩

/-- Every cardinal in `borelEdgeChromaticSet G` is at most `𝔠`. -/
lemma le_continuum_of_mem_borelEdgeChromaticSet {G : SimpleGraph X} {κ : Cardinal.{0}}
    (hκ : κ ∈ borelEdgeChromaticSet G) : κ ≤ 𝔠 := by
  obtain ⟨Y, _, _, _, _, c, _, rfl⟩ := hκ
  exact TauCeti.mk_le_continuum_of_secondCountableTopology (range c)

/-- The **Borel edge chromatic number** `χ'_B(G)` of a simple graph `G : SimpleGraph X`. -/
noncomputable def borelEdgeChromaticNumber (G : SimpleGraph X) : Cardinal.{0} := by
  classical exact if (borelEdgeChromaticSet G).Nonempty then sInf (borelEdgeChromaticSet G)
    else Order.succ 𝔠

/-- When `borelEdgeChromaticSet G` is nonempty, `borelEdgeChromaticNumber G` is its `sInf`. -/
lemma borelEdgeChromaticNumber_eq_sInf {G : SimpleGraph X}
    (h : (borelEdgeChromaticSet G).Nonempty) :
    borelEdgeChromaticNumber G = sInf (borelEdgeChromaticSet G) := by
  classical simp [borelEdgeChromaticNumber, h]

/-- When `borelEdgeChromaticSet G` is empty, `borelEdgeChromaticNumber G` is `Order.succ 𝔠`. -/
lemma borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty {G : SimpleGraph X}
    (h : ¬ (borelEdgeChromaticSet G).Nonempty) :
    borelEdgeChromaticNumber G = Order.succ 𝔠 := by
  classical simp [borelEdgeChromaticNumber, h]

/-- When `borelEdgeChromaticSet G` is nonempty, `χ'_B(G)` attains its minimum. -/
lemma borelEdgeChromaticNumber_mem_of_nonempty {G : SimpleGraph X}
    (h : (borelEdgeChromaticSet G).Nonempty) :
    borelEdgeChromaticNumber G ∈ borelEdgeChromaticSet G :=
  (borelEdgeChromaticNumber_eq_sInf h).symm ▸ csInf_mem h

/-- `borelEdgeChromaticNumber G` is at most every element of `borelEdgeChromaticSet G`. -/
lemma borelEdgeChromaticNumber_le_of_mem {G : SimpleGraph X} {κ : Cardinal.{0}}
    (hκ : κ ∈ borelEdgeChromaticSet G) : borelEdgeChromaticNumber G ≤ κ :=
  (borelEdgeChromaticNumber_eq_sInf ⟨κ, hκ⟩).symm ▸ csInf_le' hκ

/-- `borelEdgeChromaticNumber G ≤ #(Set.range c)` for any Borel proper edge coloring `c` into a
Polish Borel space. -/
theorem borelEdgeChromaticNumber_le_of_isBorelProperEdgeColoring {G : SimpleGraph X} {Y : Type}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : G.EdgeLabeling Y} (hc : IsBorelProperEdgeColoring G c) :
    borelEdgeChromaticNumber G ≤ #(range c) :=
  borelEdgeChromaticNumber_le_of_mem (mem_borelEdgeChromaticSet_of_isBorelProperEdgeColoring hc)

private lemma borelEdgeChromaticSet_nonempty_of_le_continuum {G : SimpleGraph X}
    (h : borelEdgeChromaticNumber G ≤ 𝔠) : (borelEdgeChromaticSet G).Nonempty := by
  by_contra hne
  rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne] at h
  exact (Order.lt_succ 𝔠).not_ge h

private lemma borelEdgeChromaticNumber_le_succ_continuum (G : SimpleGraph X) :
    borelEdgeChromaticNumber G ≤ Order.succ 𝔠 := by
  by_cases hne : (borelEdgeChromaticSet G).Nonempty
  · exact (le_continuum_of_mem_borelEdgeChromaticSet
      (borelEdgeChromaticNumber_mem_of_nonempty hne)).trans (Order.le_succ 𝔠)
  · rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne]

/-- `borelEdgeChromaticNumber G ≤ 𝔠` iff `borelEdgeChromaticSet G` is nonempty. -/
theorem borelEdgeChromaticNumber_le_continuum_iff (G : SimpleGraph X) :
    borelEdgeChromaticNumber G ≤ 𝔠 ↔ (borelEdgeChromaticSet G).Nonempty :=
  ⟨borelEdgeChromaticSet_nonempty_of_le_continuum, fun h ↦
    le_continuum_of_mem_borelEdgeChromaticSet (borelEdgeChromaticNumber_mem_of_nonempty h)⟩

/-- Every non-Borel simple graph has Borel edge chromatic number `Order.succ 𝔠`. -/
theorem borelEdgeChromaticNumber_eq_succ_continuum_of_not_isBorelGraph {G : SimpleGraph X}
    (hnot : ¬ G.IsBorelGraph) : borelEdgeChromaticNumber G = Order.succ 𝔠 :=
  borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty fun ⟨_, _, _, _, _, _, _, hc, _⟩ ↦
    hnot hc.isBorelGraph

/-- Monotonicity of `borelEdgeChromaticNumber` along injective measurable homomorphisms from a
Borel graph `H` into `G`. -/
theorem IsBorelGraph.borelEdgeChromaticNumber_le_of_measurable_injective_hom {Y : Type*}
    [MeasurableSpace Y] {H : SimpleGraph Y} (hH : H.IsBorelGraph) {G : SimpleGraph X}
    (f : H →g G) (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    borelEdgeChromaticNumber H ≤ borelEdgeChromaticNumber G := by
  by_cases hne : (borelEdgeChromaticSet G).Nonempty
  · obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty hne
    exact (borelEdgeChromaticNumber_le_of_isBorelProperEdgeColoring
      (hc.pullback_of_injective hH f hf_meas hf_inj)).trans
        ((Cardinal.mk_le_mk_of_subset (range_comp_subset_range f.mapEdgeSet c)).trans hcard.le)
  · rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne]
    exact borelEdgeChromaticNumber_le_succ_continuum H

/-- Monotonicity of `PaperLib.SimpleGraph.borelEdgeChromaticNumber` under Borel subgraph
`H ≤ G`. -/
@[gcongr]
theorem IsBorelGraph.borelEdgeChromaticNumber_mono {G H : SimpleGraph X} (hH : H.IsBorelGraph)
    (hle : H ≤ G) : borelEdgeChromaticNumber H ≤ borelEdgeChromaticNumber G :=
  IsBorelGraph.borelEdgeChromaticNumber_le_of_measurable_injective_hom hH (Hom.ofLE hle)
    measurable_id Function.injective_id

/-- Induced-subgraph monotonicity: `borelEdgeChromaticNumber (G.induce s) ≤
borelEdgeChromaticNumber G` when `G` is Borel. -/
theorem IsBorelGraph.borelEdgeChromaticNumber_induce_le {G : SimpleGraph X} (hG : G.IsBorelGraph)
    (s : Set X) : borelEdgeChromaticNumber (G.induce s) ≤ borelEdgeChromaticNumber G :=
  have hind : (G.induce s).IsBorelGraph :=
    hG.measurableSet_adj.preimage (measurable_subtypeVal.prodMap measurable_subtypeVal)
  IsBorelGraph.borelEdgeChromaticNumber_le_of_measurable_injective_hom hind
    (Hom.comap (Function.Embedding.subtype _) G) measurable_subtypeVal Subtype.coe_injective

/-- For `k : ℕ`, `borelEdgeChromaticNumber G ≤ k` iff `G` admits a `Fin k`-valued Borel proper
edge coloring. -/
theorem borelEdgeChromaticNumber_le_natCast_iff {G : SimpleGraph X} {k : ℕ} :
    borelEdgeChromaticNumber G ≤ (k : Cardinal.{0}) ↔
      ∃ c : G.EdgeLabeling (Fin k), IsBorelProperEdgeColoring G c := by
  constructor
  · intro hk
    have hle_cont : borelEdgeChromaticNumber G ≤ 𝔠 :=
      hk.trans ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans Cardinal.aleph0_le_continuum)
    obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty
      (borelEdgeChromaticSet_nonempty_of_le_continuum hle_cont)
    exact exists_isBorelProperEdgeColoring_of_cardinal_le hc
      (by rw [Cardinal.mk_fin, hcard]; exact hk)
  · rintro ⟨c, hc⟩
    exact (borelEdgeChromaticNumber_le_of_isBorelProperEdgeColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

/-- `borelEdgeChromaticNumber G < ℵ₀` iff `G` admits a finite Borel proper edge coloring. -/
theorem borelEdgeChromaticNumber_lt_aleph0_iff {G : SimpleGraph X} :
    borelEdgeChromaticNumber G < ℵ₀ ↔
      ∃ (k : ℕ) (c : G.EdgeLabeling (Fin k)), IsBorelProperEdgeColoring G c := by
  rw [Cardinal.lt_aleph0]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, borelEdgeChromaticNumber_le_natCast_iff.mp hk.le⟩,
    fun ⟨k, c, hc⟩ ↦ Cardinal.lt_aleph0.mp (lt_of_le_of_lt
      (borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc⟩) Cardinal.natCast_lt_aleph0)⟩

/-- `borelEdgeChromaticNumber G ≤ ℵ₀` iff `G` admits an `ℕ`-valued Borel proper edge coloring. -/
theorem borelEdgeChromaticNumber_le_aleph0_iff {G : SimpleGraph X} :
    borelEdgeChromaticNumber G ≤ ℵ₀ ↔
      ∃ c : G.EdgeLabeling ℕ, IsBorelProperEdgeColoring G c := by
  constructor
  · intro hk
    obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty
      (borelEdgeChromaticSet_nonempty_of_le_continuum (hk.trans Cardinal.aleph0_le_continuum))
    exact exists_isBorelProperEdgeColoring_of_cardinal_le hc
      (by rw [Cardinal.mk_nat, hcard]; exact hk)
  · rintro ⟨c, hc⟩
    exact (borelEdgeChromaticNumber_le_of_isBorelProperEdgeColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

/-- Any simple graph containing an edge satisfies `1 ≤ borelEdgeChromaticNumber G`. -/
theorem one_le_borelEdgeChromaticNumber_of_adj {G : SimpleGraph X} {x y : X} (hadj : G.Adj x y) :
    1 ≤ borelEdgeChromaticNumber G := by
  by_contra! hlt
  obtain ⟨c, -⟩ := borelEdgeChromaticNumber_le_natCast_iff.mp
    (le_of_lt_natCast_succ (n := 0) (by simpa using hlt))
  exact Fin.elim0 (c ⟨s(x, y), hadj⟩)

/-- Any simple graph with a vertex having two distinct neighbors satisfies
`2 ≤ borelEdgeChromaticNumber G`. -/
theorem two_le_borelEdgeChromaticNumber_of_two_adj {G : SimpleGraph X} {v w₁ w₂ : X}
    (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂) (hne : w₁ ≠ w₂) : 2 ≤ borelEdgeChromaticNumber G := by
  by_contra! hlt
  obtain ⟨c, hc⟩ := borelEdgeChromaticNumber_le_natCast_iff.mp
    (le_of_lt_natCast_succ (n := 1) (by simpa using hlt))
  exact hne ((isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring) v w₁ w₂ h₁ h₂
    (Subsingleton.elim _ _))

end BorelEdgeColoring

end SimpleGraph

namespace Graph

open _root_.Graph

section MultigraphBorelGraph

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A multigraph `G : Graph α β` is a **Borel multigraph** if `V(G)`, `E(G)`, and its link set
`{q : β × α × α | G.IsLink q.1 q.2.1 q.2.2}` are measurable. -/
def IsBorelGraph (G : Graph α β) : Prop :=
  MeasurableSet V(G) ∧ MeasurableSet E(G) ∧
    MeasurableSet {q : β × α × α | G.IsLink q.1 q.2.1 q.2.2}

/-- Unfolding equivalence for `PaperLib.Graph.IsBorelGraph`. -/
@[grind =]
lemma isBorelGraph_iff {G : Graph α β} : IsBorelGraph G ↔ MeasurableSet V(G) ∧
    MeasurableSet E(G) ∧ MeasurableSet {q : β × α × α | G.IsLink q.1 q.2.1 q.2.2} :=
  Iff.rfl

/-- The vertex set of a Borel multigraph is measurable. -/
@[measurability]
lemma IsBorelGraph.measurableSet_vertexSet {G : Graph α β} (hG : IsBorelGraph G) :
    MeasurableSet V(G) :=
  hG.1

/-- The edge set of a Borel multigraph is measurable. -/
@[measurability]
lemma IsBorelGraph.measurableSet_edgeSet {G : Graph α β} (hG : IsBorelGraph G) :
    MeasurableSet E(G) :=
  hG.2.1

/-- The incidence link set of a Borel multigraph is measurable in `β × α × α`. -/
@[measurability]
lemma IsBorelGraph.measurableSet_isLink {G : Graph α β} (hG : IsBorelGraph G) :
    MeasurableSet {q : β × α × α | G.IsLink q.1 q.2.1 q.2.2} :=
  hG.2.2

/-- The empty multigraph `⊥ : Graph α β` is a Borel multigraph. -/
@[simp, grind .]
lemma isBorelGraph_bot : IsBorelGraph (⊥ : Graph α β) := by
  refine ⟨by simp, by simp, ?_⟩
  have heq : {q : β × α × α | (⊥ : Graph α β).IsLink q.1 q.2.1 q.2.2} = ∅ := by
    ext q; simp [Graph.not_isLink_of_notMem_edgeSet]
  rw [heq]
  exact MeasurableSet.empty

/-- Deleting a measurable edge subset `F` from a Borel multigraph yields a Borel multigraph. -/
lemma IsBorelGraph.deleteEdges {G : Graph α β} (hG : IsBorelGraph G) {F : Set β}
    (hF : MeasurableSet F) : IsBorelGraph (G.deleteEdges F) := by
  refine ⟨by simpa using hG.measurableSet_vertexSet,
    by simpa using hG.measurableSet_edgeSet.diff hF, ?_⟩
  have heq : {q : β × α × α | (G.deleteEdges F).IsLink q.1 q.2.1 q.2.2} =
      {q : β × α × α | G.IsLink q.1 q.2.1 q.2.2} ∩ Prod.fst ⁻¹' Fᶜ := by
    ext ⟨e, x, y⟩; simp [Graph.deleteEdges_isLink]
  rw [heq]
  exact hG.measurableSet_isLink.inter (measurable_fst hF.compl)

end MultigraphBorelGraph

section MultigraphBorelEdgeColoring

variable {α β : Type*} [MeasurableSpace β]

/-- A proper edge coloring `c : G.EdgeColoring C` is a **Borel proper edge coloring** if
`c : E(G) → C` is measurable for the subspace σ-algebra on `E(G) ⊆ β`. -/
def IsBorelEdgeColoring {G : Graph α β} {C : Type*} [MeasurableSpace C]
    (c : G.EdgeColoring C) : Prop :=
  Measurable (c : E(G) → C)

/-- Unfolding equivalence for `PaperLib.Graph.IsBorelEdgeColoring`. -/
@[grind =]
lemma isBorelEdgeColoring_iff {G : Graph α β} {C : Type*} [MeasurableSpace C]
    {c : G.EdgeColoring C} : IsBorelEdgeColoring c ↔ Measurable (c : E(G) → C) :=
  Iff.rfl

/-- Every Borel proper edge coloring of a multigraph is measurable on `E(G)`. -/
@[fun_prop]
lemma IsBorelEdgeColoring.measurable {G : Graph α β} {C : Type*} [MeasurableSpace C]
    {c : G.EdgeColoring C} (hc : IsBorelEdgeColoring c) :
    Measurable (c : E(G) → C) :=
  hc

/-- Restricting a Borel proper edge coloring of `G` to a subgraph `H ≤ G` is Borel proper. -/
theorem IsBorelEdgeColoring.ofLE {H G : Graph α β} (hle : H ≤ G) {C : Type*} [MeasurableSpace C]
    {c : G.EdgeColoring C} (hc : IsBorelEdgeColoring c) :
    IsBorelEdgeColoring (c.ofLE hle) := by
  rw [isBorelEdgeColoring_iff,
    show (c.ofLE hle : E(H) → C) = c ∘ inclusion hle.edgeSet_mono from
      funext (EdgeColoring.ofLE_apply hle c)]
  exact hc.measurable.comp measurable_subtypeVal.subtype_mk

/-- Post-composing a Borel proper edge coloring of a multigraph with an injective measurable map
yields a Borel proper edge coloring. -/
theorem IsBorelEdgeColoring.comp_injective {G : Graph α β} {C D : Type*} [MeasurableSpace C]
    [MeasurableSpace D] {c : G.EdgeColoring C} (hc : IsBorelEdgeColoring c) {f : C → D}
    (hf_meas : Measurable f) (hf_inj : Function.Injective f) :
    IsBorelEdgeColoring (EdgeColoring.mk (f ∘ c)
      fun _ _ _ hef he hf hcol ↦ c.ne_of_inc hef he hf (hf_inj hcol)) := by
  rw [isBorelEdgeColoring_iff, EdgeColoring.coe_mk]
  exact hf_meas.comp hc.measurable

/-- The set of cardinalities `#(Set.range c)` of Borel proper edge colorings
`c : G.EdgeColoring Y` into Polish Borel spaces `Y : Type`. -/
def borelEdgeChromaticSet (G : Graph α β) : Set Cardinal.{0} :=
  {κ : Cardinal.{0} | ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : G.EdgeColoring Y),
    IsBorelEdgeColoring c ∧ #(range c) = κ}

/-- Membership characterization for `PaperLib.Graph.borelEdgeChromaticSet`. -/
@[grind =]
lemma mem_borelEdgeChromaticSet_iff {G : Graph α β} {κ : Cardinal.{0}} :
    κ ∈ borelEdgeChromaticSet G ↔ ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : PolishSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (c : G.EdgeColoring Y),
      IsBorelEdgeColoring c ∧ #(range c) = κ :=
  Iff.rfl

/-- Palette cardinality `#(Set.range c)` of a Borel proper edge coloring lies in
`borelEdgeChromaticSet G`. -/
lemma mem_borelEdgeChromaticSet_of_isBorelEdgeColoring {G : Graph α β} {Y : Type}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : G.EdgeColoring Y} (hc : IsBorelEdgeColoring c) :
    #(range c) ∈ borelEdgeChromaticSet G :=
  ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, c, hc, rfl⟩

/-- Every cardinal in `borelEdgeChromaticSet G` is at most `𝔠`. -/
lemma le_continuum_of_mem_borelEdgeChromaticSet {G : Graph α β} {κ : Cardinal.{0}}
    (hκ : κ ∈ borelEdgeChromaticSet G) : κ ≤ 𝔠 := by
  obtain ⟨Y, _, _, _, _, c, _, rfl⟩ := hκ
  exact TauCeti.mk_le_continuum_of_secondCountableTopology (range c)

/-- The **Borel edge chromatic number** `χ'_B(G)` of a multigraph `G : Graph α β`. -/
noncomputable def borelEdgeChromaticNumber (G : Graph α β) : Cardinal.{0} := by
  classical exact if (borelEdgeChromaticSet G).Nonempty then sInf (borelEdgeChromaticSet G)
    else Order.succ 𝔠

/-- When `borelEdgeChromaticSet G` is nonempty, `borelEdgeChromaticNumber G` is its `sInf`. -/
lemma borelEdgeChromaticNumber_eq_sInf {G : Graph α β} (h : (borelEdgeChromaticSet G).Nonempty) :
    borelEdgeChromaticNumber G = sInf (borelEdgeChromaticSet G) := by
  classical simp [borelEdgeChromaticNumber, h]

/-- When `borelEdgeChromaticSet G` is empty, `borelEdgeChromaticNumber G` is `Order.succ 𝔠`. -/
lemma borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty {G : Graph α β}
    (h : ¬ (borelEdgeChromaticSet G).Nonempty) : borelEdgeChromaticNumber G = Order.succ 𝔠 := by
  classical simp [borelEdgeChromaticNumber, h]

/-- When `borelEdgeChromaticSet G` is nonempty, `χ'_B(G)` attains its minimum. -/
lemma borelEdgeChromaticNumber_mem_of_nonempty {G : Graph α β}
    (h : (borelEdgeChromaticSet G).Nonempty) :
    borelEdgeChromaticNumber G ∈ borelEdgeChromaticSet G :=
  (borelEdgeChromaticNumber_eq_sInf h).symm ▸ csInf_mem h

/-- `borelEdgeChromaticNumber G` is at most every element of `borelEdgeChromaticSet G`. -/
lemma borelEdgeChromaticNumber_le_of_mem {G : Graph α β} {κ : Cardinal.{0}}
    (hκ : κ ∈ borelEdgeChromaticSet G) : borelEdgeChromaticNumber G ≤ κ :=
  (borelEdgeChromaticNumber_eq_sInf ⟨κ, hκ⟩).symm ▸ csInf_le' hκ

/-- `borelEdgeChromaticNumber G ≤ #(Set.range c)` for any Borel proper edge coloring `c` of `G`
into a Polish Borel space. -/
theorem borelEdgeChromaticNumber_le_of_isBorelEdgeColoring {G : Graph α β} {Y : Type}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : G.EdgeColoring Y} (hc : IsBorelEdgeColoring c) :
    borelEdgeChromaticNumber G ≤ #(range c) :=
  borelEdgeChromaticNumber_le_of_mem (mem_borelEdgeChromaticSet_of_isBorelEdgeColoring hc)

private lemma borelEdgeChromaticSet_nonempty_of_le_continuum {G : Graph α β}
    (h : borelEdgeChromaticNumber G ≤ 𝔠) : (borelEdgeChromaticSet G).Nonempty := by
  by_contra hne
  rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne] at h
  exact (Order.lt_succ 𝔠).not_ge h

private lemma borelEdgeChromaticNumber_le_succ_continuum (G : Graph α β) :
    borelEdgeChromaticNumber G ≤ Order.succ 𝔠 := by
  by_cases hne : (borelEdgeChromaticSet G).Nonempty
  · exact (le_continuum_of_mem_borelEdgeChromaticSet
      (borelEdgeChromaticNumber_mem_of_nonempty hne)).trans (Order.le_succ 𝔠)
  · rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne]

/-- `borelEdgeChromaticNumber G ≤ 𝔠` iff `borelEdgeChromaticSet G` is nonempty. -/
theorem borelEdgeChromaticNumber_le_continuum_iff (G : Graph α β) :
    borelEdgeChromaticNumber G ≤ 𝔠 ↔ (borelEdgeChromaticSet G).Nonempty :=
  ⟨borelEdgeChromaticSet_nonempty_of_le_continuum, fun h ↦
    le_continuum_of_mem_borelEdgeChromaticSet (borelEdgeChromaticNumber_mem_of_nonempty h)⟩

/-- Monotonicity of multigraph `PaperLib.Graph.borelEdgeChromaticNumber` under `H ≤ G`. -/
@[gcongr]
theorem borelEdgeChromaticNumber_mono {H G : Graph α β} (hle : H ≤ G) :
    borelEdgeChromaticNumber H ≤ borelEdgeChromaticNumber G := by
  by_cases hne : (borelEdgeChromaticSet G).Nonempty
  · obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty hne
    have hsub : range (c.ofLE hle) ⊆ range c := by
      rintro _ ⟨e, rfl⟩
      exact ⟨inclusion hle.edgeSet_mono e, (EdgeColoring.ofLE_apply hle c e).symm⟩
    exact (borelEdgeChromaticNumber_le_of_isBorelEdgeColoring (hc.ofLE hle)).trans
      ((Cardinal.mk_le_mk_of_subset hsub).trans hcard.le)
  · rw [borelEdgeChromaticNumber_eq_succ_continuum_of_not_nonempty hne]
    exact borelEdgeChromaticNumber_le_succ_continuum H

/-- Deleting edges `F` from a multigraph `G` does not increase `borelEdgeChromaticNumber G`. -/
theorem borelEdgeChromaticNumber_deleteEdges_le (G : Graph α β) (F : Set β) :
    borelEdgeChromaticNumber (G.deleteEdges F) ≤ borelEdgeChromaticNumber G :=
  borelEdgeChromaticNumber_mono (G.deleteEdges_le (F := F))

private lemma exists_isBorelEdgeColoring_of_cardinal_le {G : Graph α β} {C Y : Type}
    [MeasurableSpace C] [Countable C] [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {c : G.EdgeColoring Y}
    (hc : IsBorelEdgeColoring c) (hcard : #(range c) ≤ #C) :
    ∃ c' : G.EdgeColoring C, IsBorelEdgeColoring c' := by
  obtain ⟨⟨e, he⟩⟩ := (Cardinal.le_def _ _).mp hcard
  let c' : G.EdgeColoring C := EdgeColoring.mk (fun a ↦ e (rangeFactorization c a))
    fun _ _ _ hne ha₁ ha₂ hEq ↦ c.ne_of_inc hne ha₁ ha₂ (congrArg Subtype.val (he hEq))
  refine ⟨c', ?_⟩
  rw [isBorelEdgeColoring_iff, EdgeColoring.coe_mk]
  exact _root_.Descriptive.RelDigraph.measurable_comp_rangeFactorization_of_injective
    hc.measurable he

/-- For `k : ℕ`, `borelEdgeChromaticNumber G ≤ k` iff `G` admits a `Fin k`-valued Borel proper
edge coloring. -/
theorem borelEdgeChromaticNumber_le_natCast_iff {G : Graph α β} {k : ℕ} :
    borelEdgeChromaticNumber G ≤ (k : Cardinal.{0}) ↔
      ∃ c : G.EdgeColoring (Fin k), IsBorelEdgeColoring c := by
  constructor
  · intro hk
    obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty
      (borelEdgeChromaticSet_nonempty_of_le_continuum
        (hk.trans ((Cardinal.natCast_lt_aleph0 (n := k)).le.trans Cardinal.aleph0_le_continuum)))
    exact exists_isBorelEdgeColoring_of_cardinal_le hc (by rw [Cardinal.mk_fin, hcard]; exact hk)
  · rintro ⟨c, hc⟩
    exact (borelEdgeChromaticNumber_le_of_isBorelEdgeColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

/-- `borelEdgeChromaticNumber G < ℵ₀` iff `G` admits a finite Borel proper edge coloring. -/
theorem borelEdgeChromaticNumber_lt_aleph0_iff {G : Graph α β} :
    borelEdgeChromaticNumber G < ℵ₀ ↔
      ∃ (k : ℕ) (c : G.EdgeColoring (Fin k)), IsBorelEdgeColoring c := by
  rw [Cardinal.lt_aleph0]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, borelEdgeChromaticNumber_le_natCast_iff.mp hk.le⟩,
    fun ⟨k, c, hc⟩ ↦ Cardinal.lt_aleph0.mp (lt_of_le_of_lt
      (borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc⟩) Cardinal.natCast_lt_aleph0)⟩

/-- `borelEdgeChromaticNumber G ≤ ℵ₀` iff `G` admits an `ℕ`-valued Borel proper edge coloring. -/
theorem borelEdgeChromaticNumber_le_aleph0_iff {G : Graph α β} :
    borelEdgeChromaticNumber G ≤ ℵ₀ ↔ ∃ c : G.EdgeColoring ℕ, IsBorelEdgeColoring c := by
  constructor
  · intro hk
    obtain ⟨_, _, _, _, _, c, hc, hcard⟩ := borelEdgeChromaticNumber_mem_of_nonempty
      (borelEdgeChromaticSet_nonempty_of_le_continuum (hk.trans Cardinal.aleph0_le_continuum))
    exact exists_isBorelEdgeColoring_of_cardinal_le hc (by rw [Cardinal.mk_nat, hcard]; exact hk)
  · rintro ⟨c, hc⟩
    exact (borelEdgeChromaticNumber_le_of_isBorelEdgeColoring hc).trans
      ((Cardinal.mk_subtype_le (· ∈ range c)).trans (by simp))

end MultigraphBorelEdgeColoring

end Graph

namespace SimpleGraph

open _root_.SimpleGraph

section TwoEndedConjecture

/-- The **two-ended Borel Vizing conjecture** restricted to a measurable space `X`. -/
def TwoEndedBorelEdgeChromaticConjectureFor (X : Type*) [MeasurableSpace X] : Prop :=
  ∀ (G : SimpleGraph X) (d : ℕ), G.IsBorelGraph → G.HasBoundedDegree d →
    (∀ c : G.ConnectedComponent, (G.induce c.supp).endCount = 2) →
    borelEdgeChromaticNumber G ≤ (d + 1 : Cardinal.{0})

/-- Unfolding equivalence for `PaperLib.SimpleGraph.TwoEndedBorelEdgeChromaticConjectureFor`. -/
@[grind =]
lemma twoEndedBorelEdgeChromaticConjectureFor_iff {X : Type*} [MeasurableSpace X] :
    TwoEndedBorelEdgeChromaticConjectureFor X ↔ ∀ (G : SimpleGraph X) (d : ℕ), G.IsBorelGraph →
      G.HasBoundedDegree d → (∀ c : G.ConnectedComponent, (G.induce c.supp).endCount = 2) →
      borelEdgeChromaticNumber G ≤ (d + 1 : Cardinal.{0}) :=
  Iff.rfl

/-- The **two-ended Borel edge-coloring conjecture**: every bounded-degree two-ended Borel graph
on a standard Borel space has `χ'_B(G) ≤ d + 1`. -/
def TwoEndedBorelEdgeChromaticConjecture : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X],
    TwoEndedBorelEdgeChromaticConjectureFor X

/-- Unfolding equivalence for `PaperLib.SimpleGraph.TwoEndedBorelEdgeChromaticConjecture`. -/
@[grind =]
lemma twoEndedBorelEdgeChromaticConjecture_iff :
    TwoEndedBorelEdgeChromaticConjecture ↔ ∀ {X : Type} [MeasurableSpace X]
      [StandardBorelSpace X], TwoEndedBorelEdgeChromaticConjectureFor X :=
  Iff.rfl

private lemma twoEndedBorelEdgeChromaticConjectureFor_of_measurableEquiv
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y)
    (hY : TwoEndedBorelEdgeChromaticConjectureFor Y) :
    TwoEndedBorelEdgeChromaticConjectureFor X := by
  intro G d hG hd hend
  -- Step 1: Push `G` forward along `e.symm` to an isomorphic graph `H` on `Y`.
  let H : SimpleGraph Y := G.comap e.symm
  let φ : H ≃g G := { toEquiv := e.symm.toEquiv, map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  have hH : H.IsBorelGraph := by
    rw [isBorelGraph_iff]
    have heq : {q : Y × Y | H.Adj q.1 q.2} =
        Prod.map e.symm e.symm ⁻¹' {p : X × X | G.Adj p.1 p.2} := by ext q; rfl
    rw [heq]
    exact hG.measurableSet_adj.preimage (e.symm.measurable.prodMap e.symm.measurable)
  -- Step 2: Transfer bounded degree and two-endedness of connected components to `H`.
  have hHd : H.HasBoundedDegree d := by
    intro y
    have hnb : H.neighborSet y = e '' G.neighborSet (e.symm y) := by
      ext y'
      simp only [neighborSet_comap, mem_preimage, mem_image, H]
      exact ⟨fun hy' ↦ ⟨e.symm y', hy', e.apply_symm_apply y'⟩,
        fun ⟨x, hx, hxEq⟩ ↦ by simpa [← hxEq] using hx⟩
    rw [hnb, e.injective.encard_image]
    exact hd (e.symm y)
  have hHend : ∀ c' : H.ConnectedComponent, (H.induce c'.supp).endCount = 2 := by
    intro c'
    let iso : H.induce c'.supp ≃g G.induce (φ.connectedComponentEquiv c').supp :=
      { toEquiv := ConnectedComponent.isoEquivSupp φ c'
        map_rel_iff' := fun {_ _} ↦ φ.map_rel_iff }
    rw [iso.endCount_eq]
    exact hend (φ.connectedComponentEquiv c')
  -- Step 3: Pull the Borel edge-coloring bound back along `φ.symm`.
  exact (IsBorelGraph.borelEdgeChromaticNumber_le_of_measurable_injective_hom hG φ.symm.toHom
    e.measurable e.injective).trans (hY H d hH hHd hHend)

universe u

/-- **Universe invariance of `PaperLib.SimpleGraph.TwoEndedBorelEdgeChromaticConjecture`**: the
`Type 0` formulation is equivalent to the `Type u` formulation over standard Borel spaces. -/
theorem twoEndedBorelEdgeChromaticConjecture_iff_univ :
    TwoEndedBorelEdgeChromaticConjecture ↔
      ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X],
        TwoEndedBorelEdgeChromaticConjectureFor X := by
  constructor
  · intro h X _ _
    have hf := measurableEmbedding_embeddingReal X
    have _ : StandardBorelSpace (range (embeddingReal X)) := hf.measurableSet_range.standardBorel
    exact twoEndedBorelEdgeChromaticConjectureFor_of_measurableEquiv hf.equivRange h
  · intro h X _ _
    have _ : StandardBorelSpace (ULift.{u, 0} X) := by
      let _ := upgradeStandardBorel X
      exact ⟨ULift.topologicalSpace, inferInstance, Equiv.ulift.polishSpace_induced⟩
    exact twoEndedBorelEdgeChromaticConjectureFor_of_measurableEquiv MeasurableEquiv.ulift.symm
      (h (X := ULift.{u, 0} X))

/-- Apply `TwoEndedBorelEdgeChromaticConjecture` to any bounded-degree two-ended Borel graph on a
standard Borel space in an arbitrary universe. -/
theorem TwoEndedBorelEdgeChromaticConjecture.borelEdgeChromaticNumber_le
    (h : TwoEndedBorelEdgeChromaticConjecture) {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : G.HasBoundedDegree d)
    (hend : ∀ c : G.ConnectedComponent, (G.induce c.supp).endCount = 2) :
    borelEdgeChromaticNumber G ≤ (d + 1 : Cardinal.{0}) :=
  (twoEndedBorelEdgeChromaticConjecture_iff_univ.{_}.mp h) G d hG hd hend

end TwoEndedConjecture

/-- The edgeless simple graph `⊥ : SimpleGraph X` has Borel edge chromatic number `0`. -/
@[simp, grind =]
theorem borelEdgeChromaticNumber_bot {X : Type*} [MeasurableSpace X] :
    borelEdgeChromaticNumber (⊥ : SimpleGraph X) = 0 :=
  nonpos_iff_eq_zero.mp <| by
    simpa using borelEdgeChromaticNumber_le_natCast_iff.mpr
      ⟨(fun e ↦ False.elim (by simpa using e.property) : (⊥ : SimpleGraph X).edgeSet → Fin 0),
        isBorelProperEdgeColoring_bot _⟩

/-- The bi-infinite integer path `SimpleGraph.hasse ℤ` is a Borel graph on discrete `ℤ`. -/
lemma isBorelGraph_hasse_int : (hasse ℤ).IsBorelGraph := MeasurableSet.of_discrete

/-- The bi-infinite integer path `SimpleGraph.hasse ℤ` has bounded degree `2`. -/
lemma hasBoundedDegree_hasse_int : (hasse ℤ).HasBoundedDegree 2 := by
  rw [hasBoundedDegree_iff_finite_ncard_le]
  intro z
  have hsub : (hasse ℤ).neighborSet z ⊆ ({z + 1, z - 1} : Set ℤ) := by
    intro w hw
    rw [mem_neighborSet, adj_hasse_int_iff] at hw
    simp only [mem_insert_iff, mem_singleton_iff]
    omega
  have hfin : ({z + 1, z - 1} : Set ℤ).Finite := (finite_singleton _).insert _
  exact ⟨hfin.subset hsub,
    (ncard_le_ncard hsub hfin).trans ((ncard_insert_le _ _).trans (by simp))⟩

/-- Every connected component of `SimpleGraph.hasse ℤ` is two-ended. -/
theorem endCount_induce_connectedComponent_hasse_int (c : (hasse ℤ).ConnectedComponent) :
    ((hasse ℤ).induce c.supp).endCount = 2 := by
  have hpre : (hasse ℤ).Preconnected := preconnected_hasse_of_succOrder ℤ
  have hsupp : c.supp = Set.univ := by
    obtain ⟨v, rfl⟩ := c.exists_rep
    ext w
    simp only [mem_univ, iff_true]
    exact ConnectedComponent.sound (hpre w v)
  have hiso : (hasse ℤ).induce c.supp ≃g (hasse ℤ).induce Set.univ :=
    Iso.refl.induce (hsupp ▸ bijOn_id Set.univ)
  rw [hiso.endCount_eq, (induceUnivIso (hasse ℤ)).endCount_eq]
  exact endCount_hasse_int

/-- `SimpleGraph.hasse ℤ` admits a Borel proper `2`-edge-coloring (`χ'_B ≤ 2`). -/
theorem borelEdgeChromaticNumber_hasse_int_le : borelEdgeChromaticNumber (hasse ℤ) ≤ 2 := by
  let cPair : ℤ × ℤ → Fin 2 := fun p ↦ if min p.1 p.2 % 2 = 0 then 0 else 1
  let c : (hasse ℤ).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun m n _ ↦ cPair (m, n)) fun m n _ ↦ by simp only [cPair, min_comm]
  have hc_proper : (hasse ℤ).IsProperEdgeColoring c := by
    rw [isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hw₁ : w₁ = v + 1 ∨ w₁ = v - 1 := by rw [adj_hasse_int_iff] at h₁; omega
    have hw₂ : w₂ = v + 1 ∨ w₂ = v - 1 := by rw [adj_hasse_int_iff] at h₂; omega
    simp only [c, EdgeLabeling.mk, Sym2.fromRelNdrec_mk, cPair] at hcol
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
    · rfl
    · split_ifs at hcol with hm₁ hm₂ hm₂
      · omega
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · omega
    · split_ifs at hcol with hm₁ hm₂ hm₂
      · omega
      · exact absurd hcol (by decide)
      · exact absurd hcol (by decide)
      · omega
    · rfl
  have hc_borel : IsBorelProperEdgeColoring (hasse ℤ) c :=
    isBorelProperEdgeColoring_of_pairMap isBorelGraph_hasse_int hc_proper
      (measurable_of_countable cPair) fun _ _ _ ↦ rfl
  simpa using borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc_borel⟩

/-- The bi-infinite integer path `SimpleGraph.hasse ℤ` has Borel edge chromatic number `2`. -/
theorem borelEdgeChromaticNumber_hasse_int : borelEdgeChromaticNumber (hasse ℤ) = 2 :=
  le_antisymm borelEdgeChromaticNumber_hasse_int_le
    (two_le_borelEdgeChromaticNumber_of_two_adj
      (adj_hasse_int_iff.mpr (Or.inr rfl)) (adj_hasse_int_iff.mpr (Or.inl rfl))
      (by decide : (0 : ℤ) ≠ 2))

/-- No constant edge labeling on `SimpleGraph.hasse ℤ` is a Borel proper edge coloring. -/
theorem not_isBorelProperEdgeColoring_const_hasse_int {α : Type*} [MeasurableSpace α] (a : α) :
    ¬ IsBorelProperEdgeColoring (hasse ℤ) (fun _ ↦ a) := by
  intro hc
  have heq := (isProperEdgeColoring_iff_forall_adj.mp hc.isProperEdgeColoring)
    1 0 2 (adj_hasse_int_iff.mpr (Or.inr rfl)) (adj_hasse_int_iff.mpr (Or.inl rfl)) rfl
  omega

/-- No `Fin 2`-valued edge labeling on `K_3` is a Borel proper edge coloring. -/
theorem not_isBorelProperEdgeColoring_top_fin_three_fin_two
    (c : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 2)) :
    ¬ IsBorelProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) c := fun hc ↦
  not_colorable_lineGraph_top_fin_three_two
    (colorable_lineGraph_iff_exists_isProperEdgeColoring.mpr ⟨c, hc.isProperEdgeColoring⟩)

/-- The complete graph `K_3` (`⊤ : SimpleGraph (Fin 3)`) has Borel edge chromatic number `3`. -/
theorem borelEdgeChromaticNumber_top_fin_three :
    borelEdgeChromaticNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
  apply le_antisymm
  · have hc : IsBorelProperEdgeColoring (⊤ : SimpleGraph (Fin 3)) topFinThreeEdgeColoring :=
      isBorelProperEdgeColoring_of_pairMap isBorelGraph_top isProperEdgeColoring_topFinThree
        (measurable_of_countable (fun p : Fin 3 × Fin 3 ↦ -(p.1 + p.2))) fun _ _ _ ↦ rfl
    simpa using borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨topFinThreeEdgeColoring, hc⟩
  · by_contra! hlt
    obtain ⟨c, hc⟩ := borelEdgeChromaticNumber_le_natCast_iff.mp
      (le_of_lt_natCast_succ (n := 2) (by simpa using hlt))
    exact not_isBorelProperEdgeColoring_top_fin_three_fin_two c hc

/-- Negative measurability separation: there exist a Borel graph `G` (`K_{2,2}` on `Bool × Bool`
with the first-coordinate σ-algebra) and a proper `Fin 2`-edge coloring that is not Borel
proper. -/
theorem exists_isProperEdgeColoring_not_isBorelProperEdgeColoring :
    ∃ (X : Type) (_ : MeasurableSpace X) (G : SimpleGraph X) (c : G.EdgeLabeling (Fin 2)),
      G.IsBorelGraph ∧ G.IsProperEdgeColoring c ∧ ¬ IsBorelProperEdgeColoring G c := by
  let mX : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst inferInstance
  let G : SimpleGraph (Bool × Bool) :=
    { Adj := fun u v ↦ u.1 ≠ v.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  let c : G.EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u.2 = v.2 then 0 else 1) fun u v _ ↦ by simp [eq_comm]
  refine ⟨Bool × Bool, mX, G, c, ?_, ?_, ?_⟩
  -- Step 1: Adjacency depends only on first coordinates, so `G` is Borel for `mX`.
  · have h1 : @Measurable ((Bool × Bool) × (Bool × Bool)) Bool
        (@Prod.instMeasurableSpace _ _ mX mX) inferInstance (fun p ↦ p.1.1) :=
      (comap_measurable Prod.fst).comp (@measurable_fst _ _ mX mX)
    have h2 : @Measurable ((Bool × Bool) × (Bool × Bool)) Bool
        (@Prod.instMeasurableSpace _ _ mX mX) inferInstance (fun p ↦ p.2.1) :=
      (comap_measurable Prod.fst).comp (@measurable_snd _ _ mX mX)
    have hpair : {p : (Bool × Bool) × (Bool × Bool) | G.Adj p.1 p.2} =
        ((fun p ↦ p.1.1) ⁻¹' {false} ∩ (fun p ↦ p.2.1) ⁻¹' {true}) ∪
          ((fun p ↦ p.1.1) ⁻¹' {true} ∩ (fun p ↦ p.2.1) ⁻¹' {false}) := by
      ext ⟨⟨a, _⟩, ⟨b, _⟩⟩
      cases a <;> cases b <;> simp [G]
    rw [isBorelGraph_iff, hpair]
    exact ((h1 (measurableSet_singleton false)).inter (h2 (measurableSet_singleton true))).union
      ((h1 (measurableSet_singleton true)).inter (h2 (measurableSet_singleton false)))
  -- Step 2: `c` is a proper `Fin 2`-edge coloring of `K_{2,2}`.
  · rw [isProperEdgeColoring_iff_forall_adj]
    rintro ⟨v1, v2⟩ ⟨w11, w12⟩ ⟨w21, w22⟩ h₁ h₂ hcol
    dsimp [G] at h₁ h₂
    have heq1 : w11 = w21 := by cases v1 <;> cases w11 <;> cases w21 <;> simp_all
    simp only [c, EdgeLabeling.mk, Sym2.fromRelNdrec_mk] at hcol
    have heq2 : w12 = w22 := by cases v2 <;> cases w12 <;> cases w22 <;> simp_all
    exact Prod.ext heq1 heq2
  -- Step 3: The color-`0` pair preimage separates pairs with identical first coordinates.
  · intro hc_borel
    let A : Set ((Bool × Bool) × (Bool × Bool)) :=
      {p | ∃ h : G.Adj p.1 p.2, c ⟨s(p.1, p.2), h⟩ ∈ ({0} : Set (Fin 2))}
    have hm : @MeasurableSet _
        ((MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool)).prod
          (MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool))) A :=
      hc_borel.measurableSet_pair_preimage (measurableSet_singleton 0)
    rw [← MeasurableSpace.comap_prodMap] at hm
    obtain ⟨S, -, hS⟩ := MeasurableSpace.measurableSet_comap.mp hm
    have hmem1 : ((false, false), (true, false)) ∈ A := ⟨by decide, by simp [c, EdgeLabeling.mk]⟩
    have hmem2 : ((false, false), (true, true)) ∉ A := by
      rintro ⟨h, hc0⟩; simp [c, EdgeLabeling.mk] at hc0
    rw [← hS] at hmem1 hmem2
    exact hmem2 hmem1

end SimpleGraph

namespace Descriptive

open _root_.Descriptive

/-- The `1`-regular Borel matching graph `Descriptive.matchingGraph` has `χ'_B = 1`. -/
theorem borelEdgeChromaticNumber_matchingGraph :
    PaperLib.SimpleGraph.borelEdgeChromaticNumber matchingGraph = 1 := by
  apply le_antisymm
  · let c : matchingGraph.EdgeLabeling (Fin 1) := fun _ ↦ 0
    have hc_proper : matchingGraph.IsProperEdgeColoring c := by
      rw [_root_.SimpleGraph.isProperEdgeColoring_iff_forall_adj]
      intro v w₁ w₂ h₁ h₂ _
      rw [matchingGraph_adj] at h₁ h₂
      omega
    have hc_borel : PaperLib.SimpleGraph.IsBorelProperEdgeColoring matchingGraph c :=
      PaperLib.SimpleGraph.isBorelProperEdgeColoring_of_pairMap isBorelGraph_matchingGraph
        hc_proper measurable_const fun _ _ _ ↦ rfl
    simpa using PaperLib.SimpleGraph.borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc_borel⟩
  · exact PaperLib.SimpleGraph.one_le_borelEdgeChromaticNumber_of_adj (x := 0) (y := 1)
      (matchingGraph_adj.mpr ⟨by decide, by decide⟩)

end Descriptive

namespace Graph

open _root_.Graph

/-- The empty multigraph `⊥ : Graph α β` has Borel edge chromatic number `0`. -/
@[simp, grind =]
theorem borelEdgeChromaticNumber_bot {α β : Type*} [MeasurableSpace β] :
    borelEdgeChromaticNumber (⊥ : Graph α β) = 0 :=
  nonpos_iff_eq_zero.mp <| by
    have : IsEmpty E((⊥ : Graph α β)) := ⟨fun e ↦ by simpa using e.property⟩
    let c : (⊥ : Graph α β).EdgeColoring (Fin 0) :=
      EdgeColoring.mk isEmptyElim fun e _ _ ↦ isEmptyElim e
    have hc : IsBorelEdgeColoring c := by
      rw [isBorelEdgeColoring_iff, EdgeColoring.coe_mk]
      exact measurable_of_empty _
    simpa using borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc⟩

/-- Every banana multigraph `Graph.banana u v F` with measurable `F` on a
`MeasurableSingletonClass` vertex space is a Borel multigraph. -/
lemma isBorelGraph_banana {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (u v : α) {F : Set β} (hF : MeasurableSet F) :
    IsBorelGraph (banana u v F) := by
  refine ⟨(vertexSet_banana u v F).symm ▸ (measurableSet_singleton v).insert u,
    by simpa using hF, ?_⟩
  have heq : {q : β × α × α | (banana u v F).IsLink q.1 q.2.1 q.2.2} =
      F ×ˢ ({(u, v), (v, u)} : Set (α × α)) := by
    ext ⟨e, x, y⟩
    simp only [mem_ofPred_eq, banana_isLink, mem_prod, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
  rw [heq]
  exact hF.prod ((measurableSet_singleton (v, u)).insert (u, v))

/-- The `k`-edge banana multigraph has Borel edge chromatic number `k`. -/
theorem borelEdgeChromaticNumber_banana_fin (k : ℕ) :
    borelEdgeChromaticNumber (banana (0 : Fin 2) 1 (univ : Set (Fin k))) = k := by
  apply le_antisymm
  · let c : (banana (0 : Fin 2) 1 (univ : Set (Fin k))).EdgeColoring (Fin k) :=
      EdgeColoring.mk (fun e ↦ e.val) fun _ _ _ hne _ _ hEq ↦ hne (Subtype.ext hEq)
    have hc : IsBorelEdgeColoring c := by
      rw [isBorelEdgeColoring_iff, EdgeColoring.coe_mk]
      exact measurable_of_countable _
    exact borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc⟩
  · cases k with
    | zero => simp
    | succ m =>
      by_contra! hlt
      obtain ⟨c, _⟩ := borelEdgeChromaticNumber_le_natCast_iff.mp (le_of_lt_natCast_succ hlt)
      have hinj : Function.Injective (fun i : Fin (m + 1) ↦ c ⟨i, trivial⟩) := by
        intro i j hEq
        by_contra hij
        exact c.ne_of_inc (fun h ↦ hij (congrArg Subtype.val h)) (x := 0) (by simp) (by simp) hEq
      have hcard := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hcard
      omega

/-- No `Fin 2`-valued edge coloring of the `3`-edge banana multigraph is a Borel edge coloring. -/
theorem not_isBorelEdgeColoring_banana_fin_three_fin_two
    (c : (banana (0 : Fin 2) 1 (univ : Set (Fin 3))).EdgeColoring (Fin 2)) :
    ¬ IsBorelEdgeColoring c := fun hc ↦ by
  have hle := borelEdgeChromaticNumber_le_natCast_iff.mpr ⟨c, hc⟩
  rw [borelEdgeChromaticNumber_banana_fin 3] at hle
  have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast hle
  omega

/-- Negative measurability separation for multigraphs: there exists a Borel multigraph `G` with a
proper edge coloring `c : G.EdgeColoring (Fin 2)` that is not Borel measurable. -/
theorem exists_edgeColoring_not_isBorelEdgeColoring :
    ∃ (α β : Type) (_ : MeasurableSpace α) (_ : MeasurableSpace β) (G : Graph α β)
      (c : G.EdgeColoring (Fin 2)), IsBorelGraph G ∧ ¬ IsBorelEdgeColoring c := by
  let mα : MeasurableSpace (Fin 2) := inferInstance
  let mβ : MeasurableSpace Bool := ⊥
  let G : Graph (Fin 2) Bool := banana 0 1 univ
  let f : E(G) → Fin 2 := fun e ↦ if e.val then 1 else 0
  have hf_inj : Function.Injective f := by
    rintro ⟨a, _⟩ ⟨b, _⟩ hab
    cases a <;> cases b <;> simp [f] at hab ⊢
  let c : G.EdgeColoring (Fin 2) := EdgeColoring.mk f fun _ _ _ hne _ _ hEq ↦ hne (hf_inj hEq)
  refine ⟨Fin 2, Bool, mα, mβ, G, c, ⟨MeasurableSet.of_discrete, MeasurableSet.univ, ?_⟩, ?_⟩
  -- Step 1: The incidence link set is a measurable rectangle in `mβ × (mα × mα)`.
  · have heq : {q : Bool × Fin 2 × Fin 2 | G.IsLink q.1 q.2.1 q.2.2} =
        (univ : Set Bool) ×ˢ ({((0 : Fin 2), (1 : Fin 2)), (1, 0)} : Set (Fin 2 × Fin 2)) := by
      ext ⟨e, x, y⟩; simp [G, banana_isLink]
    rw [heq]
    exact @MeasurableSet.prod _ _ mβ (@Prod.instMeasurableSpace _ _ mα mα) _ _
      MeasurableSet.univ MeasurableSet.of_discrete
  -- Step 2: The preimage of color `0` is a proper nonempty subset, hence not measurable in `⊥`.
  · intro hc
    have hpre : @MeasurableSet E(G) (Subtype.instMeasurableSpace (m := mβ))
        (c ⁻¹' ({0} : Set (Fin 2))) := hc (measurableSet_singleton 0)
    rw [Subtype.instMeasurableSpace, MeasurableSpace.comap_bot] at hpre
    rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with hemp | huniv
    · have h0 : (⟨false, trivial⟩ : E(G)) ∈ c ⁻¹' ({0} : Set (Fin 2)) := by simp [c, f]
      rw [hemp] at h0
      exact notMem_empty _ h0
    · have h1 : (⟨true, trivial⟩ : E(G)) ∈ c ⁻¹' ({0} : Set (Fin 2)) := by
        rw [huniv]; exact mem_univ _
      simp [c, f] at h1

end Graph

end PaperLib
