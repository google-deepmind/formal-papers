module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Domination
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact

/-!
# Dichromatic Number, Compactness, Dipolar Sets, Criticality, and Long Cycles

This module develops general structural and extremal theory for acyclic vertex colorings
(dicolorings) and the dichromatic number (`Digraph.echromaticNumber`, `Digraph.chromaticNumber`) on
canonical `Digraph V` carriers:

1. **Bidirected equivalence and Neumann-Lara's planar conjecture**:
   exact agreement `(G.toDigraph).echromaticNumber = G.chromaticNumber` for bidirected simple
   graphs; transfer from proper colorings of the inclusive underlying graph; and the open
   Neumann-Lara planar two-color conjecture (`Digraph.NeumannLaraPlanarConjecture`).
2. **Strong-component acyclicity, disjoint-union, union-subadditivity, and dipolar-set reductions**:
   characterization of acyclicity via strongly connected components
   (`Digraph.isAcyclic_iff_forall_scc`), disjoint-sum formulas
   (`Digraph.acyclicColorable_sum_iff`, `Digraph.echromaticNumber_sum`), binary union
   subadditivity (`Digraph.acyclicColorable_of_union`), and dipolar vertex sets
   (`Digraph.IsDipolarSet`, `Digraph.acyclicColorable_of_isDipolarSet`).
3. **One-vertex extension, degree invariants, greedy dicoloring, and dicriticality**:
   the source/sink one-vertex extension principle
   (`Digraph.acyclicColorable_of_induce_compl_singleton`), vertex degree extrema
   (`Digraph.minVertexDegree`, `Digraph.maxVertexDegree`, `Digraph.maxMinDegree`,
   `Digraph.maxMaxDegree`, `Digraph.IsOutInRegular`), greedy upper bounds
   `D.chromaticNumber ≤ D.maxMinDegree + 1 ≤ D.maxMaxDegree + 1`, the connected non-regular bound
   `Digraph.acyclicColorable_of_preconnected_exists_minVertexDegree_lt`, and arc-dicritical /
   vertex-dicritical digraphs (`Digraph.IsDicritical`, `Digraph.IsVertexDicritical`) with minimum
   outdegree and indegree lower bounds.
4. **Directed cycles, De Bruijn–Erdős compactness, minimal critical subdigraphs, and long cycles**:
   directed-cycle / `TauCeti.ArrowWalk.IsCycle` bridges, De Bruijn–Erdős compactness for acyclic
   colorings (`Digraph.acyclicColorable_iff_forall_finset_induce`), minimal critical induced
   subdigraphs (`Digraph.exists_minimal_set_chromaticNumber_ge`), and directed cycles of length at
   least `k ≥ 2` when `D.chromaticNumber ≥ k` or `D.echromaticNumber ≥ k`.

## Main declarations

- `SimpleGraph.isAcyclicColoring_toDigraph_iff`, `SimpleGraph.acyclicColorable_toDigraph_iff`,
  `SimpleGraph.echromaticNumber_toDigraph`, `SimpleGraph.chromaticNumber_toDigraph`,
  `Digraph.acyclicColorable_of_toSimpleGraphInclusive_colorable`,
  `Digraph.IsOrientationOf.acyclicColorable_of_colorable`
- `Digraph.NeumannLaraPlanarConjecture`, `Digraph.NeumannLaraPlanarConjecture.acyclicColorable_two`,
  `Digraph.NeumannLaraPlanarConjecture.chromaticNumber_le_two`
- `Digraph.isAcyclic_iff_forall_scc`,
  `Digraph.acyclicColorable_sum_iff`, `Digraph.echromaticNumber_sum`,
  `Digraph.acyclicColorable_of_union`,
  `Digraph.IsDipolarSet`, `Digraph.acyclicColorable_of_isDipolarSet`
- `Digraph.acyclicColorable_of_induce_compl_singleton`, `Digraph.minVertexDegree`,
  `Digraph.maxVertexDegree`, `Digraph.maxMinDegree`, `Digraph.maxMaxDegree`,
  `Digraph.IsOutInRegular`, `Digraph.acyclicColorable_maxMinDegree_add_one`,
  `Digraph.chromaticNumber_le_maxMinDegree_add_one`,
  `Digraph.chromaticNumber_le_maxMaxDegree_add_one`,
  `Digraph.acyclicColorable_induce_compl_of_preconnected`,
  `Digraph.acyclicColorable_of_preconnected_exists_minVertexDegree_lt`,
  `Digraph.chromaticNumber_le_maxMaxDegree_of_not_isOutInRegular`
- `Digraph.IsDicritical`, `Digraph.IsVertexDicritical`,
  `Digraph.IsVertexDicritical.le_outDegree_add_one`,
  `Digraph.IsVertexDicritical.le_inDegree_add_one`
- `Digraph.IsDirectedCycle.exists_arrowWalk_isCycle`,
  `Digraph.exists_isDirectedCycle_of_arrowWalk_isCycle`,
  `Digraph.isAcyclic_iff_not_exists_isDirectedCycle`,
  `Digraph.acyclicColorable_iff_forall_finset_induce`,
  `Digraph.le_echromaticNumber_iff_exists_finset`,
  `Digraph.IsLoopless.le_echromaticNumber_iff_exists_finset_chromaticNumber`,
  `Digraph.exists_minimal_set_chromaticNumber_ge`,
  `Digraph.IsLoopless.exists_isDirectedCycle_length_ge_of_le_chromaticNumber`,
  `Digraph.IsLoopless.exists_isDirectedCycle_length_ge_of_le_echromaticNumber`,
  `Digraph.IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_chromaticNumber`,
  `Digraph.IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_echromaticNumber`
-/

public section

open Finset Function Relation

namespace SimpleGraph
section BidirectedDichromatic
variable {V : Type*}

/-- A vertex map `c : V → α` is an acyclic coloring of the bidirected digraph `G.toDigraph` if and
only if it assigns distinct colors to adjacent vertices of `G`. -/
theorem isAcyclicColoring_toDigraph_iff (G : SimpleGraph V) {α : Type*} (c : V → α) :
    G.toDigraph.IsAcyclicColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [Digraph.isAcyclicColoring_iff]
  constructor
  · intro hc u v hadj heq
    have h1 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨u, rfl⟩ ⟨v, heq.symm⟩ :=
      Digraph.induce_adj.mpr hadj
    have h2 : (G.toDigraph.induce (c ⁻¹' {c u})).Adj ⟨v, heq.symm⟩ ⟨u, rfl⟩ :=
      Digraph.induce_adj.mpr hadj.symm
    exact hc (c u) ⟨u, rfl⟩ (.tail (.single h1) h2)
  · intro hproper a
    have hbot : G.toDigraph.induce (c ⁻¹' {a}) = ⊥ := by
      ext x y
      simp only [Digraph.induce_adj, toDigraph_adj, Digraph.bot_adj, iff_false]
      exact fun hadj ↦ hproper hadj (x.property.trans y.property.symm)
    rw [hbot]
    exact Digraph.isAcyclic_bot

/-- The bidirected digraph `G.toDigraph` is `n`-acyclically colorable if and only if `G` is
properly `n`-colorable. -/
@[simp]
theorem acyclicColorable_toDigraph_iff (G : SimpleGraph V) (n : ℕ) :
    G.toDigraph.AcyclicColorable n ↔ G.Colorable n := by
  rw [Digraph.acyclicColorable_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun hadj ↦ (G.isAcyclicColoring_toDigraph_iff c).mp hc hadj⟩,
    fun ⟨c⟩ ↦ ⟨c, (G.isAcyclicColoring_toDigraph_iff c).mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

/-- The extended dichromatic number of `G.toDigraph` equals the chromatic number of `G`. -/
@[simp]
theorem echromaticNumber_toDigraph (G : SimpleGraph V) :
    G.toDigraph.echromaticNumber = G.chromaticNumber := by
  apply le_antisymm
  · by_cases htop : G.chromaticNumber = ⊤
    · exact htop ▸ le_top
    · have hcol := SimpleGraph.colorable_of_chromaticNumber_ne_top htop
      rw [← ENat.natCast_toNat htop, Digraph.echromaticNumber_le_iff_acyclicColorable,
        G.acyclicColorable_toDigraph_iff]
      exact hcol
  · refine Digraph.le_echromaticNumber_iff_acyclicColorable.mpr fun n hn ↦ ?_
    exact ((G.acyclicColorable_toDigraph_iff n).mp hn).chromaticNumber_le

/-- The `ℕ`-valued dichromatic number of `G.toDigraph` equals `G.chromaticNumber.toNat`. -/
@[simp]
theorem chromaticNumber_toDigraph (G : SimpleGraph V) :
    G.toDigraph.chromaticNumber = G.chromaticNumber.toNat := by
  rw [Digraph.chromaticNumber_def, echromaticNumber_toDigraph]

end BidirectedDichromatic
end SimpleGraph

namespace Digraph
section UnderlyingAndPlanarConjecture
variable {V : Type*}

/-- Every proper `n`-coloring of the inclusive underlying simple graph of a loopless digraph `D`
yields an `n`-acyclic coloring of `D`. -/
theorem acyclicColorable_of_toSimpleGraphInclusive_colorable {D : Digraph V} (hD : D.IsLoopless)
    {n : ℕ} (hcol : D.toSimpleGraphInclusive.Colorable n) : D.AcyclicColorable n := by
  have hle : D ≤ D.toSimpleGraphInclusive.toDigraph := by
    have hle' := (toSimpleGraphInclusive_le_iff (D := D) (G := D.toSimpleGraphInclusive)).mp le_rfl
    rwa [isLoopless_iff_loopless_eq.mp hD] at hle'
  exact ((D.toSimpleGraphInclusive.acyclicColorable_toDigraph_iff n).mpr hcol).anti hle

/-- Every orientation `D` of an `n`-colorable simple graph `G` is `n`-acyclically colorable. -/
theorem IsOrientationOf.acyclicColorable_of_colorable {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) {n : ℕ} (hcol : G.Colorable n) : D.AcyclicColorable n :=
  acyclicColorable_of_toSimpleGraphInclusive_colorable hD.isLoopless
    (hD.toSimpleGraphInclusive_eq.symm ▸ hcol)

/-- **Neumann-Lara's Planar Two-Color Conjecture** (Neumann-Lara 1982): every orientation of a
finite Wagner-planar simple graph has dichromatic number at most `2` (`AcyclicColorable 2`). -/
@[expose] def NeumannLaraPlanarConjecture : Prop :=
  ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
    G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2

lemma neumannLaraPlanarConjecture_def :
    NeumannLaraPlanarConjecture =
      ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
        G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2 := rfl

@[simp, grind =]
theorem neumannLaraPlanarConjecture_iff :
    NeumannLaraPlanarConjecture ↔
      ∀ (U : Type) [Finite U] (G : SimpleGraph U) (D : Digraph U),
        G.IsWagnerPlanar → D.IsOrientationOf G → D.AcyclicColorable 2 := .rfl

/-- Universe-polymorphic elimination of `Digraph.NeumannLaraPlanarConjecture` yielding
`D.AcyclicColorable 2` for any orientation `D` of a finite Wagner-planar graph `G`. -/
theorem NeumannLaraPlanarConjecture.acyclicColorable_two [Finite V]
    (hNL : NeumannLaraPlanarConjecture) {G : SimpleGraph V} {D : Digraph V}
    (hG : G.IsWagnerPlanar) (hD : D.IsOrientationOf G) : D.AcyclicColorable 2 := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  let D' : Digraph (Fin (Nat.card V)) := D.mapEquiv e
  have hisoG : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have hG' : G'.IsWagnerPlanar := by
    refine ⟨fun h5 ↦ hG.1 ((SimpleGraph.Iso.isMinor_congr_right hisoG).mp h5),
      fun h33 ↦ hG.2 ((SimpleGraph.Iso.isMinor_congr_right hisoG).mp h33)⟩
  have hD'_or : D'.IsOriented := (D.isoMapEquiv e).isOriented_iff.mp hD.isOriented
  have hD'_ug : D'.toSimpleGraphInclusive = G' := by
    ext x y
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D', G']
    rw [mapEquiv_adj, SimpleGraph.comap_adj]
    have hxy : e.symm x ≠ e.symm y ↔ x ≠ y := e.symm.injective.ne_iff
    rw [← hxy]
    exact (congrArg (fun H : SimpleGraph V ↦ H.Adj (e.symm x) (e.symm y))
      hD.toSimpleGraphInclusive_eq).to_iff
  have hcol' : D'.AcyclicColorable 2 := hNL (Fin (Nat.card V)) G' D' hG' ⟨hD'_or, hD'_ug⟩
  exact (D.isoMapEquiv e).acyclicColorable_iff.mpr hcol'

/-- Under `Digraph.NeumannLaraPlanarConjecture`, every orientation of a finite Wagner-planar graph
has dichromatic number at most `2`. -/
theorem NeumannLaraPlanarConjecture.chromaticNumber_le_two [Finite V]
    (hNL : NeumannLaraPlanarConjecture) {G : SimpleGraph V} {D : Digraph V}
    (hG : G.IsWagnerPlanar) (hD : D.IsOrientationOf G) : D.chromaticNumber ≤ 2 :=
  (chromaticNumber_le_iff_acyclicColorable hD.isLoopless).mpr (hNL.acyclicColorable_two hG hD)

end UnderlyingAndPlanarConjecture

section SCCSumAndDipolar
variable {V W : Type*}

private lemma not_transGen_self_of_forwardClosed {U : Type*} {H : Digraph U} {T : Set U}
    (hclosed : ∀ ⦃u v : U⦄, H.Adj u v → u ∈ T → v ∈ T)
    (hT : (H.induce T).IsAcyclic) {x : U} (hx : x ∈ T) : ¬ TransGen H.Adj x x := by
  intro htr
  have hlift : ∀ {b : U}, TransGen H.Adj x b →
      ∃ hb : b ∈ T, TransGen (H.induce T).Adj ⟨x, hx⟩ ⟨b, hb⟩ := by
    intro b h
    induction h with
    | single hadj => exact ⟨hclosed hadj hx, .single (induce_adj.mpr hadj)⟩
    | tail _ hadj ih =>
      obtain ⟨hy, hty⟩ := ih
      exact ⟨hclosed hadj hy, .tail hty (induce_adj.mpr hadj)⟩
  obtain ⟨_, htr'⟩ := hlift htr
  exact hT ⟨x, hx⟩ htr'

private lemma isAcyclic_of_forwardClosed_induce {U : Type*} {H : Digraph U} {T : Set U}
    (hclosed : ∀ ⦃u v : U⦄, H.Adj u v → u ∈ T → v ∈ T)
    (hT : (H.induce T).IsAcyclic) (hTc : (H.induce Tᶜ).IsAcyclic) : H.IsAcyclic := by
  intro x htr
  by_cases hx : x ∈ T
  · exact not_transGen_self_of_forwardClosed hclosed hT hx htr
  · have hclosed_rev : ∀ ⦃u v : U⦄, H.reverse.Adj u v → u ∈ Tᶜ → v ∈ Tᶜ :=
      fun _ _ hadj hu hv ↦ hu (hclosed hadj hv)
    have hTc_rev : (H.reverse.induce Tᶜ).IsAcyclic := by
      rw [← reverse_induce, isAcyclic_reverse_iff]; exact hTc
    exact not_transGen_self_of_forwardClosed hclosed_rev hTc_rev hx (transGen_reverse_iff.mpr htr)

/-- A digraph `D` is acyclic if and only if every strongly connected component of `D` induces an
acyclic subdigraph. -/
theorem isAcyclic_iff_forall_scc {D : Digraph V} :
    D.IsAcyclic ↔ ∀ C : D.SCC, (D.induce C.carrier).IsAcyclic := by
  simpa only [acyclicColorable_one_iff] using acyclicColorable_iff_forall_scc (D := D) (n := 1)

/-- A disjoint sum `D₁.sum D₂` is `n`-acyclically colorable if and only if both summands are
`n`-acyclically colorable. -/
@[simp]
theorem acyclicColorable_sum_iff {D₁ : Digraph V} {D₂ : Digraph W} {n : ℕ} :
    (D₁.sum D₂).AcyclicColorable n ↔ D₁.AcyclicColorable n ∧ D₂.AcyclicColorable n := by
  refine ⟨fun ⟨c, hc⟩ ↦
    ⟨⟨c ∘ Sum.inl, fun i ↦ by
        let φ : (D₁.induce ((c ∘ Sum.inl) ⁻¹' {i})).Hom ((D₁.sum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inl x.val, x.property⟩,
            fun {a b} hadj ↦ induce_adj.mpr ((sum_adj_inl_inl D₁ D₂ _ _).mpr (induce_adj.mp hadj))⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩,
     ⟨c ∘ Sum.inr, fun i ↦ by
        let φ : (D₂.induce ((c ∘ Sum.inr) ⁻¹' {i})).Hom ((D₁.sum D₂).induce (c ⁻¹' {i})) :=
          ⟨fun x ↦ ⟨.inr x.val, x.property⟩,
            fun {a b} hadj ↦ induce_adj.mpr ((sum_adj_inr_inr D₁ D₂ _ _).mpr (induce_adj.mp hadj))⟩
        exact φ.isAcyclic_of_codomain (hc i)⟩⟩,
    fun ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ ↦ ⟨Sum.elim c₁ c₂, fun i ↦ ?_⟩⟩
  let H := (D₁.sum D₂).induce (Sum.elim c₁ c₂ ⁻¹' {i})
  let T : Set (Sum.elim c₁ c₂ ⁻¹' {i}) := {x | Sum.isLeft x.val = true}
  refine isAcyclic_of_forwardClosed_induce (T := T)
    (fun x y hxy hx ↦ by
      rcases x with ⟨u | w, _⟩
      · rcases y with ⟨u' | w', _⟩
        · rfl
        · exact False.elim (sum_adj_inl_inr D₁ D₂ u w' (induce_adj.mp hxy))
      · simp [T] at hx) ?_ ?_
  · let φ : (H.induce T).Hom (D₁.induce (c₁ ⁻¹' {i})) :=
      ⟨fun z ↦ match h : z.val.val with
        | .inl u => ⟨u, by have hz : Sum.elim c₁ c₂ z.val.val = i :=
            z.val.property; rw [h] at hz; exact hz⟩
        | .inr w => False.elim (by
            have ht : Sum.isLeft z.val.val = true := z.property
            rw [h] at ht; cases ht),
        fun {a b} hadj ↦ by
          rcases a with ⟨⟨ua | wa, ha₁⟩, ha₂⟩
          · rcases b with ⟨⟨ub | wb, hb₁⟩, hb₂⟩
            · exact induce_adj.mpr ((sum_adj_inl_inl D₁ D₂ ua ub).mp
                (induce_adj.mp (induce_adj.mp hadj)))
            · simp [T] at hb₂
          · simp [T] at ha₂⟩
    exact φ.isAcyclic_of_codomain (hc₁ i)
  · let φ : (H.induce Tᶜ).Hom (D₂.induce (c₂ ⁻¹' {i})) :=
      ⟨fun z ↦ match h : z.val.val with
        | .inr w => ⟨w, by have hz : Sum.elim c₁ c₂ z.val.val = i :=
            z.val.property; rw [h] at hz; exact hz⟩
        | .inl u => False.elim (by
            have ht : ¬ Sum.isLeft z.val.val = true := z.property
            rw [h] at ht; exact ht rfl),
        fun {a b} hadj ↦ by
          rcases a with ⟨⟨ua | wa, ha₁⟩, ha₂⟩
          · simp [T] at ha₂
          · rcases b with ⟨⟨ub | wb, hb₁⟩, hb₂⟩
            · simp [T] at hb₂
            · exact induce_adj.mpr ((sum_adj_inr_inr D₁ D₂ wa wb).mp
                (induce_adj.mp (induce_adj.mp hadj)))⟩
    exact φ.isAcyclic_of_codomain (hc₂ i)

/-- The extended dichromatic number of a disjoint sum `D₁.sum D₂` is the maximum of the extended
dichromatic numbers of `D₁` and `D₂`. -/
@[simp]
theorem echromaticNumber_sum (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.sum D₂).echromaticNumber = max D₁.echromaticNumber D₂.echromaticNumber := by
  apply le_antisymm
  · by_cases htop : max D₁.echromaticNumber D₂.echromaticNumber = ⊤
    · exact htop ▸ le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn, echromaticNumber_le_iff_acyclicColorable, acyclicColorable_sum_iff]
      have h1 : D₁.echromaticNumber ≤ n := hn ▸ le_max_left _ _
      have h2 : D₂.echromaticNumber ≤ n := hn ▸ le_max_right _ _
      exact ⟨echromaticNumber_le_iff_acyclicColorable.mp h1,
        echromaticNumber_le_iff_acyclicColorable.mp h2⟩
  · refine max_le ?_ ?_ <;>
      refine le_echromaticNumber_iff_acyclicColorable.mpr fun n hn ↦
        echromaticNumber_le_iff_acyclicColorable.mpr ?_
    · exact (acyclicColorable_sum_iff.mp hn).1
    · exact (acyclicColorable_sum_iff.mp hn).2

/-- Subadditivity of acyclic colorability over a binary vertex cover `A ∪ B = Set.univ`. -/
theorem acyclicColorable_of_union {D : Digraph V} {A B : Set V} {a b : ℕ}
    (hcov : ∀ v : V, v ∈ A ∨ v ∈ B) (hA : (D.induce A).AcyclicColorable a)
    (hB : (D.induce B).AcyclicColorable b) : D.AcyclicColorable (a + b) := by
  have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr hcov
  let φ : D.Iso (D.induce (A ∪ B)) :=
    ⟨⟨fun v ↦ ⟨v, huniv ▸ Set.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      by intro a b; simp [induce_adj]⟩
  exact φ.acyclicColorable_iff.mpr (hA.union hB)

/-- A vertex subset `S : Set V` of a digraph `D` is **dipolar** (Aboulker–Charbit–Naserasr 2021) if
for every vertex `x ∈ S`, either `D.outNeighborSet x ⊆ S` or `D.inNeighborSet x ⊆ S`. -/
@[expose] def IsDipolarSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S

lemma isDipolarSet_def (D : Digraph V) (S : Set V) :
    D.IsDipolarSet S = ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S := rfl

@[simp, grind =]
theorem isDipolarSet_iff {D : Digraph V} {S : Set V} :
    D.IsDipolarSet S ↔ ∀ x ∈ S, D.outNeighborSet x ⊆ S ∨ D.inNeighborSet x ⊆ S := .rfl

/-- **Dipolar-set dicoloring extension** (Aboulker–Charbit–Naserasr 2021, Lemma 17): if `S` is a
dipolar set of `D` with `(D.induce S).AcyclicColorable c` and
`(D.induce Sᶜ).AcyclicColorable (2 * c)`, then `D.AcyclicColorable (2 * c)`. -/
theorem acyclicColorable_of_isDipolarSet {D : Digraph V} {S : Set V} {c : ℕ}
    (hS : D.IsDipolarSet S) (hcolS : (D.induce S).AcyclicColorable c)
    (hcolC : (D.induce Sᶜ).AcyclicColorable (2 * c)) : D.AcyclicColorable (2 * c) := by
  classical
  obtain ⟨fS, hfS⟩ := hcolS
  obtain ⟨fC, hfC⟩ := hcolC
  let S_in : Set V := {x ∈ S | D.inNeighborSet x ⊆ S}
  let g : V → Fin (2 * c) := fun v ↦
    if hv : v ∈ S then
      if v ∈ S_in then ⟨(fS ⟨v, hv⟩).val, by have := (fS ⟨v, hv⟩).isLt; omega⟩
      else ⟨c + (fS ⟨v, hv⟩).val, by have := (fS ⟨v, hv⟩).isLt; omega⟩
    else fC ⟨v, hv⟩
  refine ⟨g, fun k ↦ ?_⟩
  let H := D.induce (g ⁻¹' {k})
  by_cases hk : k.val < c
  · let T : Set (g ⁻¹' {k}) := {x | x.val ∉ S}
    refine isAcyclic_of_forwardClosed_induce (T := T)
      (fun u v huv hu hvS ↦ by
        have hvk : g v.val = k := v.property
        have hv_in : v.val ∈ S_in := by
          by_contra hnin
          simp only [g, hvS, ↓reduceDIte, hnin, ↓reduceIte] at hvk
          have hval := congrArg Fin.val hvk; dsimp at hval; omega
        exact hu (hv_in.2 (induce_adj.mp huv))) ?_ ?_
    · let φ : (H.induce T).Hom ((D.induce Sᶜ).induce (fC ⁻¹' {k})) :=
        ⟨fun z ↦ ⟨⟨z.val.val, z.property⟩, by
            change fC ⟨z.val.val, z.property⟩ = k
            have hgk : g z.val.val = k := z.val.property
            have hnz : z.val.val ∉ S := z.property
            simp only [g, hnz, ↓reduceDIte] at hgk
            exact hgk⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfC k)
    · let k₀ : Fin c := ⟨k.val, hk⟩
      let φ : (H.induce Tᶜ).Hom ((D.induce S).induce (fS ⁻¹' {k₀})) :=
        ⟨fun z ↦
          have hzS : z.val.val ∈ S := not_not.mp z.property
          ⟨⟨z.val.val, hzS⟩, by
            change fS ⟨z.val.val, hzS⟩ = k₀
            have hgk : g z.val.val = k := z.val.property
            by_cases hzin : z.val.val ∈ S_in
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval
              exact Fin.ext hval
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval; omega⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfS k₀)
  · have hk_lt : k.val < 2 * c := k.isLt
    let k₁ : Fin c := ⟨k.val - c, by omega⟩
    let T : Set (g ⁻¹' {k}) := {x | x.val ∈ S}
    refine isAcyclic_of_forwardClosed_induce (T := T)
      (fun u v huv huS ↦ by
        have huk : g u.val = k := u.property
        have huS' : u.val ∈ S := huS
        have hu_nin : u.val ∉ S_in := by
          intro huin
          simp only [g, huS', ↓reduceDIte, huin, ↓reduceIte] at huk
          have hlt := (fS ⟨u.val, huS'⟩).isLt
          have hval := congrArg Fin.val huk; dsimp at hval; omega
        exact ((hS u.val huS').resolve_right fun hin ↦ hu_nin ⟨huS', hin⟩)
            (induce_adj.mp huv)) ?_ ?_
    · let φ : (H.induce T).Hom ((D.induce S).induce (fS ⁻¹' {k₁})) :=
        ⟨fun z ↦ ⟨⟨z.val.val, z.property⟩, by
            change fS ⟨z.val.val, z.property⟩ = k₁
            have hgk : g z.val.val = k := z.val.property
            have hzS : z.val.val ∈ S := z.property
            by_cases hzin : z.val.val ∈ S_in
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hlt := (fS ⟨z.val.val, hzS⟩).isLt
              have hval := congrArg Fin.val hgk; dsimp at hval; omega
            · simp only [g, hzS, ↓reduceDIte, hzin, ↓reduceIte] at hgk
              have hval := congrArg Fin.val hgk; dsimp at hval
              exact Fin.ext (by dsimp only [k₁]; omega)⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfS k₁)
    · let φ : (H.induce Tᶜ).Hom ((D.induce Sᶜ).induce (fC ⁻¹' {k})) :=
        ⟨fun z ↦
          have hnz : z.val.val ∉ S := z.property
          ⟨⟨z.val.val, hnz⟩, by
            change fC ⟨z.val.val, hnz⟩ = k
            have hgk : g z.val.val = k := z.val.property
            simp only [g, hnz, ↓reduceDIte] at hgk
            exact hgk⟩,
          fun {a b} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
      exact φ.isAcyclic_of_codomain (hfC k)

end SCCSumAndDipolar

section GreedyDegreesAndCriticality
variable {V : Type*}

private lemma acyclicColorable_of_induce_compl_singleton_out {D : Digraph V} (hD : D.IsLoopless)
    {v₀ : V} {k : ℕ} (hcompl : (D.induce ({v₀}ᶜ : Set V)).AcyclicColorable k)
    (hfin_out : (D.outNeighborSet v₀).Finite) (hout_lt : (D.outNeighborSet v₀).ncard < k) :
    D.AcyclicColorable k := by
  classical
  obtain ⟨c', hc'⟩ := hcompl
  let N_sub : Set ({v₀}ᶜ : Set V) := {u | D.Adj v₀ u.val}
  have hfinN : N_sub.Finite := hfin_out.preimage Subtype.val_injective.injOn
  have hcardN : (c' '' N_sub).ncard < k := by
    refine (Set.ncard_image_le hfinN).trans_lt (lt_of_le_of_lt ?_ hout_lt)
    rw [← Set.ncard_image_of_injective N_sub Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact hu) hfin_out
  have hne_univ : (c' '' N_sub) ≠ Set.univ := by
    intro huniv
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcardN
    exact Nat.lt_irrefl k hcardN
  obtain ⟨a, ha_not⟩ := Set.nonempty_compl.mpr hne_univ
  let c : V → Fin k := fun v ↦ if hv : v = v₀ then a else c' ⟨v, hv⟩
  refine ⟨c, fun i ↦ ?_⟩
  let H := D.induce (c ⁻¹' {i})
  let T : Set (c ⁻¹' {i}) := {x | x.val = v₀}
  refine isAcyclic_of_forwardClosed_induce (T := T)
    (fun p q hpq hp ↦ by
      exfalso
      have hadj : D.Adj v₀ q.val := hp ▸ induce_adj.mp hpq
      have hneq : q.val ≠ v₀ := (hD.ne_of_adj hadj).symm
      have hpi : c v₀ = i := hp ▸ p.property
      simp only [c, ↓reduceDIte] at hpi
      have hqi : c q.val = i := q.property
      simp only [c, hneq, ↓reduceDIte] at hqi
      exact ha_not ⟨⟨q.val, hneq⟩, hadj, hqi.trans hpi.symm⟩) ?_ ?_
  · have hbot : H.induce T = ⊥ := by
      ext x y
      simp only [H, induce_adj, bot_adj, iff_false]
      intro hadj
      have hxy : x.val.val = y.val.val := x.property.trans y.property.symm
      exact hD.not_adj_self x.val.val (hxy ▸ hadj)
    rw [hbot]; exact isAcyclic_bot
  · let φ : (H.induce Tᶜ).Hom ((D.induce ({v₀}ᶜ : Set V)).induce (c' ⁻¹' {i})) :=
      ⟨fun z ↦
        have hnz : z.val.val ≠ v₀ := z.property
        ⟨⟨z.val.val, hnz⟩, by
          change c' ⟨z.val.val, hnz⟩ = i
          have hci : c z.val.val = i := z.val.property
          simp only [c, hnz, ↓reduceDIte] at hci
          exact hci⟩,
        fun {x y} hadj ↦ by simp only [H, induce_adj] at hadj ⊢; exact hadj⟩
    exact φ.isAcyclic_of_codomain (hc' i)

/-- **One-vertex source/sink extension lemma**: if `D` is loopless, `D.induce {v₀}ᶜ` is
`k`-acyclically colorable, and `v₀` has either strictly fewer than `k` finite out-neighbors or
strictly fewer than `k` finite in-neighbors in `D`, then `D` is `k`-acyclically colorable. -/
theorem acyclicColorable_of_induce_compl_singleton {D : Digraph V} (hD : D.IsLoopless) {v₀ : V}
    {k : ℕ} (hcompl : (D.induce ({v₀}ᶜ : Set V)).AcyclicColorable k)
    (hdeg : ((D.outNeighborSet v₀).Finite ∧ (D.outNeighborSet v₀).ncard < k) ∨
      ((D.inNeighborSet v₀).Finite ∧ (D.inNeighborSet v₀).ncard < k)) :
    D.AcyclicColorable k := by
  rcases hdeg with ⟨hfin_out, hout_lt⟩ | ⟨hfin_in, hin_lt⟩
  · exact acyclicColorable_of_induce_compl_singleton_out hD hcompl hfin_out hout_lt
  · rw [← acyclicColorable_reverse_iff]
    have hcompl_rev : (D.reverse.induce ({v₀}ᶜ : Set V)).AcyclicColorable k := by
      rw [← reverse_induce, acyclicColorable_reverse_iff]; exact hcompl
    exact acyclicColorable_of_induce_compl_singleton_out (isLoopless_reverse_iff.mpr hD)
      hcompl_rev hfin_in hin_lt

/-- The minimum of the outdegree and indegree of a vertex `v` in a finite digraph `D`:
`d_min(v) = min(d^+(v), d^-(v))`. -/
@[expose] noncomputable def minVertexDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  min (D.outDegree v) (D.inDegree v)

lemma minVertexDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v = min (D.outDegree v) (D.inDegree v) := rfl

@[simp]
theorem minVertexDegree_le_outDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.outDegree v := min_le_left _ _

@[simp]
theorem minVertexDegree_le_inDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.inDegree v := min_le_right _ _

/-- The maximum of the outdegree and indegree of a vertex `v` in a finite digraph `D`:
`d_max(v) = max(d^+(v), d^-(v))`. -/
@[expose] noncomputable def maxVertexDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  max (D.outDegree v) (D.inDegree v)

lemma maxVertexDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.maxVertexDegree v = max (D.outDegree v) (D.inDegree v) := rfl

@[simp]
theorem outDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ D.maxVertexDegree v := le_max_left _ _

@[simp]
theorem inDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v ≤ D.maxVertexDegree v := le_max_right _ _

theorem minVertexDegree_le_maxVertexDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.maxVertexDegree v :=
  (min_le_left _ _).trans (le_max_left _ _)

/-- Maximum vertex min-degree `Δ_min(D) = sup_{v ∈ V} min(d^+(v), d^-(v))` (`0` on empty `V`). -/
@[expose] noncomputable def maxMinDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.minVertexDegree

lemma maxMinDegree_def [Fintype V] (D : Digraph V) :
    D.maxMinDegree = Finset.univ.sup D.minVertexDegree := rfl

theorem minVertexDegree_le_maxMinDegree [Fintype V] (D : Digraph V) (v : V) :
    D.minVertexDegree v ≤ D.maxMinDegree :=
  Finset.le_sup (f := D.minVertexDegree) (Finset.mem_univ v)

/-- Maximum vertex max-degree `Δ_max(D) = sup_{v ∈ V} max(d^+(v), d^-(v))` (`0` on empty `V`). -/
@[expose] noncomputable def maxMaxDegree [Fintype V] (D : Digraph V) : ℕ :=
  Finset.univ.sup D.maxVertexDegree

lemma maxMaxDegree_def [Fintype V] (D : Digraph V) :
    D.maxMaxDegree = Finset.univ.sup D.maxVertexDegree := rfl

theorem maxVertexDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.maxVertexDegree v ≤ D.maxMaxDegree :=
  Finset.le_sup (f := D.maxVertexDegree) (Finset.mem_univ v)

theorem outDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v ≤ D.maxMaxDegree :=
  (D.outDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

theorem inDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v ≤ D.maxMaxDegree :=
  (D.inDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

theorem maxMinDegree_le_maxMaxDegree [Fintype V] (D : Digraph V) :
    D.maxMinDegree ≤ D.maxMaxDegree :=
  Finset.sup_le fun v _ ↦
    (D.minVertexDegree_le_maxVertexDegree v).trans (D.maxVertexDegree_le_maxMaxDegree v)

/-- A finite digraph `D` is `k`-out/in-regular (`d^+(v) = k` and `d^-(v) = k` for all `v`). -/
@[expose] def IsOutInRegular [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k

lemma isOutInRegular_def [Fintype V] (D : Digraph V) (k : ℕ) :
    D.IsOutInRegular k = ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k := rfl

@[simp, grind =]
theorem isOutInRegular_iff [Fintype V] {D : Digraph V} {k : ℕ} :
    D.IsOutInRegular k ↔ ∀ v : V, D.outDegree v = k ∧ D.inDegree v = k := .rfl

/-- Every finite loopless digraph in which every induced subdigraph has `min(d^+, d^-) < k` at
every vertex is `k`-acyclically colorable. -/
theorem acyclicColorable_of_forall_minVertexDegree_lt [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ}
    (hsub : ∀ S : Set V, ∀ x : S,
      min ((D.induce S).outNeighborSet x).ncard ((D.induce S).inNeighborSet x).ncard < k) :
    D.AcyclicColorable k := by
  classical
  cases nonempty_fintype V
  suffices ∀ (n : ℕ) (S : Finset V), S.card = n → (D.induce (S : Set V)).AcyclicColorable k by
    have huniv := this (Fintype.card V) Finset.univ Finset.card_univ
    let U₀ : Set V := (Finset.univ : Finset V)
    let φ : D.Iso (D.induce U₀) :=
      ⟨⟨fun v ↦ (⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩ : U₀), Subtype.val,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro a b; simp [induce_adj]⟩
    exact φ.acyclicColorable_iff.mpr huniv
  intro n
  induction n with
  | zero =>
    intro S hcard
    have hEmpty : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hEmpty
    have : IsEmpty (((∅ : Finset V) : Set V)) := by simp
    exact AcyclicColorable.of_isEmpty _ k
  | succ m ih =>
    intro S hcard
    have hpos : 0 < S.card := by omega
    obtain ⟨v₀, hv₀S⟩ := Finset.card_pos.mp hpos
    let S' : Finset V := S.erase v₀
    have hcard' : S'.card = m := by
      rw [Finset.card_erase_of_mem hv₀S, hcard]; rfl
    have hih : (D.induce (S' : Set V)).AcyclicColorable k := ih S' hcard'
    let x₀ : (S : Set V) := ⟨v₀, hv₀S⟩
    have hequiv : ((D.induce (S : Set V)).induce ({x₀}ᶜ : Set (S : Set V))).Iso
        (D.induce (S' : Set V)) :=
      ⟨⟨fun z ↦ ⟨z.val.val, Finset.mem_erase.mpr ⟨fun h ↦ z.property
          (Subtype.ext h), z.val.property⟩⟩,
        fun z ↦ ⟨⟨z.val, Finset.erase_subset v₀ S z.property⟩,
          fun h ↦ (Finset.mem_erase.mp z.property).1 (congrArg Subtype.val h)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro a b; simp [induce_adj]⟩
    have hcompl : ((D.induce (S : Set V)).induce ({x₀}ᶜ : Set (S : Set V))).AcyclicColorable k :=
      hequiv.acyclicColorable_iff.mpr hih
    have hlt := hsub (S : Set V) x₀
    have hdeg : (((D.induce (S : Set V)).outNeighborSet x₀).Finite ∧
        ((D.induce (S : Set V)).outNeighborSet x₀).ncard < k) ∨
        (((D.induce (S : Set V)).inNeighborSet x₀).Finite ∧
          ((D.induce (S : Set V)).inNeighborSet x₀).ncard < k) := by
      rcases min_lt_iff.mp hlt with h1 | h2
      · exact .inl ⟨Set.toFinite _, h1⟩
      · exact .inr ⟨Set.toFinite _, h2⟩
    exact acyclicColorable_of_induce_compl_singleton (hD.induce (S : Set V)) hcompl hdeg

/-- **Greedy min-degree bound**: every finite loopless digraph `D` is `(D.maxMinDegree + 1)`-
acyclically colorable. -/
theorem acyclicColorable_maxMinDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.AcyclicColorable (D.maxMinDegree + 1) := by
  refine acyclicColorable_of_forall_minVertexDegree_lt hD fun S x ↦ ?_
  have hout : ((D.induce S).outNeighborSet x).ncard ≤ D.outDegree x.val := by
    rw [outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact induce_adj.mp hy) (Set.toFinite _)
  have hin : ((D.induce S).inNeighborSet x).ncard ≤ D.inDegree x.val := by
    rw [inDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact induce_adj.mp hy) (Set.toFinite _)
  have hmin : min ((D.induce S).outNeighborSet x).ncard ((D.induce S).inNeighborSet x).ncard ≤
      D.minVertexDegree x.val := min_le_min hout hin
  exact Nat.lt_succ_of_le (hmin.trans (D.minVertexDegree_le_maxMinDegree x.val))

/-- Every finite loopless digraph satisfies `D.chromaticNumber ≤ D.maxMinDegree + 1`. -/
theorem chromaticNumber_le_maxMinDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ D.maxMinDegree + 1 :=
  (chromaticNumber_le_iff_acyclicColorable hD).mpr (acyclicColorable_maxMinDegree_add_one hD)

/-- Every finite loopless digraph satisfies `D.chromaticNumber ≤ D.maxMaxDegree + 1`. -/
theorem chromaticNumber_le_maxMaxDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ D.maxMaxDegree + 1 :=
  (chromaticNumber_le_maxMinDegree_add_one hD).trans
    (Nat.add_le_add_right D.maxMinDegree_le_maxMaxDegree 1)

/-- **Connected complement greedy lemma**: in any finite loopless weakly connected digraph `D` with
`D.maxVertexDegree v ≤ k`, deleting any nonempty vertex set `U` yields a `k`-acyclically colorable
induced subdigraph `D.induce Uᶜ`. -/
theorem acyclicColorable_induce_compl_of_preconnected [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected) {k : ℕ}
    (hmax : ∀ v : V, D.maxVertexDegree v ≤ k) {U : Set V} (hU : U.Nonempty) :
    (D.induce Uᶜ).AcyclicColorable k := by
  classical
  suffices ∀ (m : ℕ) (A : Finset V), A.Nonempty → (Finset.univ \ A).card = m →
      (D.induce ((A : Set V)ᶜ)).AcyclicColorable k by
    let A : Finset V := Finset.univ.filter (· ∈ U)
    have hA_coe : (A : Set V) = U := by ext v; simp [A]
    have hA_ne : A.Nonempty := by obtain ⟨u, hu⟩ := hU; exact ⟨u, by simp [A, hu]⟩
    have hres := this (Finset.univ \ A).card A hA_ne rfl
    rwa [hA_coe] at hres
  intro m
  induction m with
  | zero =>
    intro A _ hcard
    have hsdiff : Finset.univ \ A = ∅ := Finset.card_eq_zero.mp hcard
    have hcompl_empty : ((A : Set V)ᶜ) = ∅ := by
      ext v
      simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false, not_not]
      by_contra hvA
      have hv : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      rw [hsdiff] at hv
      exact Finset.notMem_empty v hv
    have : IsEmpty (((A : Set V)ᶜ : Set V)) :=
      hcompl_empty ▸ inferInstanceAs (IsEmpty (∅ : Set V))
    exact AcyclicColorable.of_isEmpty _ k
  | succ m ih =>
    intro A hA_ne hcard
    have hpos : 0 < (Finset.univ \ A).card := by omega
    have hne_univ : (A : Set V) ≠ Set.univ := by
      intro huniv
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ v))
    obtain ⟨w, hwA, v, hvA, hadj_wv⟩ :=
      exists_adj_mem_notMem_of_preconnected hconn (Finset.coe_nonempty.mpr hA_ne) hne_univ
    let A' : Finset V := insert v A
    have hv_sdiff : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
    have hsdiff_eq : Finset.univ \ A' = (Finset.univ \ A).erase v := by
      ext x; simp [A']
    have hcard' : (Finset.univ \ A').card = m := by
      rw [hsdiff_eq, Finset.card_erase_of_mem hv_sdiff, hcard]; rfl
    have hih : (D.induce ((A' : Set V)ᶜ)).AcyclicColorable k :=
      ih A' (Finset.insert_nonempty v A) hcard'
    let S₀ : Set V := (A : Set V)ᶜ
    let v₀ : S₀ := ⟨v, hvA⟩
    have hequiv : ((D.induce S₀).induce ({v₀}ᶜ : Set S₀)).Iso (D.induce ((A' : Set V)ᶜ)) :=
      ⟨⟨fun z ↦ ⟨z.val.val, by
          simp only [A', Finset.coe_insert, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
          exact ⟨fun h ↦ z.property (Subtype.ext h), z.val.property⟩⟩,
        fun z ↦ ⟨⟨z.val, fun hxA ↦ z.property (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxA))⟩,
          fun h ↦ z.property (Finset.mem_coe.mpr (by
            have hzv : z.val = v := congrArg (fun p : S₀ ↦ p.val) h
            exact hzv ▸ Finset.mem_insert_self v A))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩,
        by intro x y; simp [induce_adj]⟩
    have hcompl : ((D.induce S₀).induce ({v₀}ᶜ : Set S₀)).AcyclicColorable k :=
      hequiv.acyclicColorable_iff.mpr hih
    have hdeg : (((D.induce S₀).outNeighborSet v₀).Finite ∧
        ((D.induce S₀).outNeighborSet v₀).ncard < k) ∨
        (((D.induce S₀).inNeighborSet v₀).Finite ∧
          ((D.induce S₀).inNeighborSet v₀).ncard < k) := by
      rcases hadj_wv with hwv | hvw
      · right
        refine ⟨Set.toFinite _, ?_⟩
        have hsub : Subtype.val '' (D.induce S₀).inNeighborSet v₀ ⊆ D.inNeighborSet v \ {w} := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨induce_adj.mp hu, fun huw ↦ u.property (huw ▸ hwA)⟩
        have hlt : (D.inNeighborSet v \ {w}).ncard < D.inDegree v := by
          rw [inDegree_def]
          exact Set.ncard_sdiff_singleton_lt_of_mem hwv (Set.toFinite _)
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (lt_of_lt_of_le hlt ((D.inDegree_le_maxVertexDegree v).trans (hmax v)))
      · left
        refine ⟨Set.toFinite _, ?_⟩
        have hsub : Subtype.val '' (D.induce S₀).outNeighborSet v₀ ⊆ D.outNeighborSet v \ {w} := by
          rintro _ ⟨u, hu, rfl⟩
          exact ⟨induce_adj.mp hu, fun huw ↦ u.property (huw ▸ hwA)⟩
        have hlt : (D.outNeighborSet v \ {w}).ncard < D.outDegree v := by
          rw [outDegree_def]
          exact Set.ncard_sdiff_singleton_lt_of_mem hvw (Set.toFinite _)
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (lt_of_lt_of_le hlt ((D.outDegree_le_maxVertexDegree v).trans (hmax v)))
    exact acyclicColorable_of_induce_compl_singleton (hD.induce S₀) hcompl hdeg

/-- **Connected non-regular greedy bound**: if `D` is a finite loopless weakly connected digraph
satisfying `D.maxVertexDegree v ≤ k` for every `v` and `D.minVertexDegree u₀ < k` at some vertex
`u₀` (in particular whenever `D` is connected and not `Δ_max(D)`-regular), then `D` is
`k`-acyclically colorable (`D.chromaticNumber ≤ k`). -/
theorem acyclicColorable_of_preconnected_exists_minVertexDegree_lt [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected) {k : ℕ}
    (hmax : ∀ v : V, D.maxVertexDegree v ≤ k) {u₀ : V} (hu₀ : D.minVertexDegree u₀ < k) :
    D.AcyclicColorable k := by
  have hcompl : (D.induce ({u₀}ᶜ : Set V)).AcyclicColorable k :=
    acyclicColorable_induce_compl_of_preconnected hD hconn hmax ⟨u₀, Set.mem_singleton u₀⟩
  have hdeg : ((D.outNeighborSet u₀).Finite ∧ (D.outNeighborSet u₀).ncard < k) ∨
      ((D.inNeighborSet u₀).Finite ∧ (D.inNeighborSet u₀).ncard < k) := by
    rcases min_lt_iff.mp hu₀ with h1 | h2
    · exact .inl ⟨Set.toFinite _, outDegree_def D u₀ ▸ h1⟩
    · exact .inr ⟨Set.toFinite _, inDegree_def D u₀ ▸ h2⟩
  exact acyclicColorable_of_induce_compl_singleton hD hcompl hdeg

/-- If a finite loopless weakly connected digraph `D` is not `D.maxMaxDegree`-out/in-regular, then
`D.chromaticNumber ≤ D.maxMaxDegree`. -/
theorem chromaticNumber_le_maxMaxDegree_of_not_isOutInRegular [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) (hconn : D.toSimpleGraphInclusive.Preconnected)
    (hnreg : ¬ D.IsOutInRegular D.maxMaxDegree) :
    D.chromaticNumber ≤ D.maxMaxDegree := by
  rw [isOutInRegular_iff, not_forall] at hnreg
  obtain ⟨u₀, hu₀⟩ := hnreg
  have hlt : D.minVertexDegree u₀ < D.maxMaxDegree := by
    have hout := D.outDegree_le_maxMaxDegree u₀
    have hin := D.inDegree_le_maxMaxDegree u₀
    rw [minVertexDegree_def]
    by_contra hge
    have h1 : D.maxMaxDegree ≤ D.outDegree u₀ := (le_of_not_gt hge).trans (min_le_left _ _)
    have h2 : D.maxMaxDegree ≤ D.inDegree u₀ := (le_of_not_gt hge).trans (min_le_right _ _)
    exact hu₀ ⟨le_antisymm hout h1, le_antisymm hin h2⟩
  exact (chromaticNumber_le_iff_acyclicColorable hD).mpr
    (acyclicColorable_of_preconnected_exists_minVertexDegree_lt hD hconn
      D.maxVertexDegree_le_maxMaxDegree hlt)

/-- A digraph `D` is **`k`-dicritical** if `D.echromaticNumber = k`, every proper spanning
subdigraph `D' < D` satisfies `D'.echromaticNumber < k`, and every proper induced subdigraph
satisfies `(D.induce S).echromaticNumber < k`. -/
@[expose] def IsDicritical (D : Digraph V) (k : ℕ) : Prop :=
  D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
    ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k

lemma isDicritical_def (D : Digraph V) (k : ℕ) :
    D.IsDicritical k =
      (D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
        ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k) := rfl

@[simp, grind =]
theorem isDicritical_iff {D : Digraph V} {k : ℕ} :
    D.IsDicritical k ↔
      D.echromaticNumber = k ∧ (∀ ⦃D' : Digraph V⦄, D' < D → D'.echromaticNumber < k) ∧
        ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k := .rfl

/-- A digraph `D` is **`k`-vertex-dicritical** if `D.echromaticNumber = k` and every proper
induced subdigraph `D.induce S` (`S ≠ Set.univ`) has `echromaticNumber < k`. -/
@[expose] def IsVertexDicritical (D : Digraph V) (k : ℕ) : Prop :=
  D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k

lemma isVertexDicritical_def (D : Digraph V) (k : ℕ) :
    D.IsVertexDicritical k =
      (D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k) :=
  rfl

@[simp, grind =]
theorem isVertexDicritical_iff {D : Digraph V} {k : ℕ} :
    D.IsVertexDicritical k ↔
      D.echromaticNumber = k ∧ ∀ ⦃S : Set V⦄, S ≠ Set.univ → (D.induce S).echromaticNumber < k :=
  .rfl

theorem IsDicritical.isVertexDicritical {D : Digraph V} {k : ℕ} (h : D.IsDicritical k) :
    D.IsVertexDicritical k := ⟨h.1, h.2.2⟩

/-- In a finite loopless `k`-vertex-dicritical digraph `D`, every vertex satisfies
`k ≤ D.outDegree v + 1`. -/
theorem IsVertexDicritical.le_outDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hcrit : D.IsVertexDicritical k) (v : V) : k ≤ D.outDegree v + 1 := by
  rcases k with _ | m
  · exact Nat.zero_le _
  · by_contra hlt
    have hout : D.outDegree v < m := by omega
    have hne : ({v}ᶜ : Set V) ≠ Set.univ := fun huniv ↦
      (Set.mem_compl_singleton_iff.mp (huniv.symm ▸ Set.mem_univ v)) rfl
    have hlt_c : (D.induce ({v}ᶜ : Set V)).echromaticNumber < (m + 1 : ℕ) := hcrit.2 hne
    have hcol_c : (D.induce ({v}ᶜ : Set V)).AcyclicColorable m := by
      by_contra hn
      have hge : ((m + 1 : ℕ) : ℕ∞) ≤ (D.induce ({v}ᶜ : Set V)).echromaticNumber :=
        le_echromaticNumber_iff_acyclicColorable.mpr fun r hr ↦
          Nat.cast_le.mpr (by by_contra hrm; exact hn (hr.mono (by omega)))
      exact not_lt_of_ge hge hlt_c
    have hcolD : D.AcyclicColorable m :=
      acyclicColorable_of_induce_compl_singleton hD hcol_c
        (.inl ⟨Set.toFinite _, outDegree_def D v ▸ hout⟩)
    have hle := hcolD.echromaticNumber_le
    rw [hcrit.1] at hle
    norm_cast at hle
    omega

/-- In a finite loopless `k`-vertex-dicritical digraph `D`, every vertex satisfies
`k ≤ D.inDegree v + 1`. -/
theorem IsVertexDicritical.le_inDegree_add_one [Fintype V] {D : Digraph V} (hD : D.IsLoopless)
    {k : ℕ} (hcrit : D.IsVertexDicritical k) (v : V) : k ≤ D.inDegree v + 1 := by
  have hrev : D.reverse.IsVertexDicritical k := by
    refine ⟨by rw [echromaticNumber_reverse, hcrit.1], fun S hS ↦ ?_⟩
    rw [← reverse_induce, echromaticNumber_reverse]
    exact hcrit.2 hS
  simpa using hrev.le_outDegree_add_one (isLoopless_reverse_iff.mpr hD) v

/-- Concrete non-vacuity witness: the cyclic `3`-tournament `cycTournamentFinThree` is
`2`-vertex-dicritical (`echromaticNumber = 2`, while every proper subset of `Fin 3` has at most `2`
vertices and induces a transitive tournament of dichromatic number at most `1`). -/
theorem exists_fin_three_isVertexDicritical_two :
    cycTournamentFinThree.IsVertexDicritical 2 := by
  refine ⟨echromaticNumber_cycTournamentFinThree, fun S hS ↦ ?_⟩
  have hnot_all : ∃ i : Fin 3, i ∉ S := by
    by_contra hall; push Not at hall
    exact hS (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨i, hi⟩ := hnot_all
  have hacyc : (cycTournamentFinThree.induce S).IsAcyclic := by
    rw [(isTournament_cycTournamentFinThree.induce S).isAcyclic_iff_not_exists_isCyclicTriangle]
    rintro ⟨C', hC'⟩
    obtain ⟨u, v, w, huv, hvw, huw, hCeq, -, -, -⟩ :=
      isCyclicTriangle_iff.mp (isCyclicTriangle_induce_iff.mp hC')
    have huS : u ∈ S := by
      have : u ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.property
    have hvS : v ∈ S := by
      have : v ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.property
    have hwS : w ∈ S := by
      have : w ∈ Subtype.val '' C' := hCeq ▸ by simp
      obtain ⟨z, -, rfl⟩ := this; exact z.property
    have hui : u ≠ i := fun h ↦ hi (h ▸ huS)
    have hvi : v ≠ i := fun h ↦ hi (h ▸ hvS)
    have hwi : w ≠ i := fun h ↦ hi (h ▸ hwS)
    rcases u with ⟨u, hu_lt⟩; rcases v with ⟨v, hv_lt⟩
    rcases w with ⟨w, hw_lt⟩; rcases i with ⟨i, hi_lt⟩
    simp only [ne_eq, Fin.mk.injEq] at huv hvw huw hui hvi hwi
    omega
  calc
    (cycTournamentFinThree.induce S).echromaticNumber ≤ (1 : ℕ) :=
      echromaticNumber_le_iff_acyclicColorable.mpr (acyclicColorable_one_iff.mpr hacyc)
    _ < (2 : ℕ) := by norm_cast

end GreedyDegreesAndCriticality

section CycleAndCompactness
variable {V : Type*}

private def induceUnivIso (D : Digraph V) : (D.induce Set.univ).Iso D where
  toFun x := x.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := induce_adj.symm

private def induceInduceIso (D : Digraph V) (S : Set V) (T : Set S) :
    ((D.induce S).induce T).Iso (D.induce (Subtype.val '' T)) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨⟨y.val, y.property.choose_spec.2 ▸ y.property.choose.property⟩,
    (Subtype.ext y.property.choose_spec.2 :
      y.property.choose =
          ⟨y.val, y.property.choose_spec.2 ▸ y.property.choose.property⟩) ▸
              y.property.choose_spec.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := induce_adj.trans (induce_adj.trans induce_adj).symm

private lemma isAcyclic_induce_induce_of_map {D : Digraph V} {S₁ S₂ : Set V}
    {T₁ : Set S₁} {T₂ : Set S₂} (f : T₁ → T₂) (hf : ∀ x, (f x).val.val = x.val.val)
    (h₂ : ((D.induce S₂).induce T₂).IsAcyclic) : ((D.induce S₁).induce T₁).IsAcyclic :=
  Digraph.Hom.isAcyclic_of_codomain ⟨f, fun {a b} hab ↦ by
    have hadj : D.Adj a.val.val b.val.val := induce_adj.mp (induce_adj.mp hab)
    rw [← hf a, ← hf b] at hadj; exact induce_adj.mpr (induce_adj.mpr hadj)⟩ h₂

private lemma false_of_closed_walk_lift {D : Digraph V} {α : Type*} {E : Digraph α}
    (val : α → V) (hval : ∀ {u v : α}, E.Adj u v → D.Adj (val u) (val v))
    {S : Set V} {T : Set S} (hacyc : ((D.induce S).induce T).IsAcyclic)
    {x : α} (hxx : TransGen E.Adj x x)
    (hclosed : ∀ y : α, ReflTransGen E.Adj x y → ReflTransGen E.Adj y x →
      ∃ hS : val y ∈ S, (⟨val y, hS⟩ : S) ∈ T) : False := by
  obtain ⟨hxS, hxT⟩ := hclosed x .refl .refl
  have hlift : ∀ {w : α}, TransGen E.Adj x w → ReflTransGen E.Adj w x →
      ∀ (hwS : val w ∈ S) (hwT : (⟨val w, hwS⟩ : S) ∈ T),
        TransGen ((D.induce S).induce T).Adj ⟨⟨val x, hxS⟩, hxT⟩ ⟨⟨val w, hwS⟩, hwT⟩ := by
    intro w hxw hwx hwS hwT; induction hxw with
    | single hadj => exact .single (induce_adj.mpr (induce_adj.mpr (hval hadj)))
    | tail hxy hyw ih =>
      obtain ⟨hyS, hyT⟩ := hclosed _ hxy.to_reflTransGen (ReflTransGen.head hyw hwx)
      exact (ih (ReflTransGen.head hyw hwx) hyS hyT).tail
        (induce_adj.mpr (induce_adj.mpr (hval hyw)))
  exact (isAcyclic_iff.mp hacyc) ⟨⟨val x, hxS⟩, hxT⟩ (hlift hxx .refl hxS hxT)

private lemma isAcyclic_induce_singleton {D : Digraph V} (hD : D.IsLoopless) (v : V) :
    (D.induce ({v} : Set V)).IsAcyclic := by
  rw [isAcyclic_iff]; intro x hxx; obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp hxx
  have hadj : D.Adj x.val y.val := induce_adj.mp hxy
  rw [Set.mem_singleton_iff.mp x.property, Set.mem_singleton_iff.mp y.property] at hadj
  exact hD.not_adj_self v hadj

private lemma isDirectedCycle_lift_induce {D : Digraph V} {S : Set V} {C : List V}
    (hC : D.IsDirectedCycle C) (hS : ∀ v ∈ C, v ∈ S) :
    ∃ C' : List S, (D.induce S).IsDirectedCycle C' ∧ C'.map Subtype.val = C := by
  let C' : List S := C.attach.map fun v ↦ ⟨v.val, hS v.val v.property⟩
  have hne : C' ≠ [] := fun h ↦
    hC.ne_nil (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
  have hmap : C'.map Subtype.val = C := by simp [C', List.map_map, Function.comp_def]
  have hchain : C'.IsChain (D.induce S).Adj := by
    rw [List.isChain_iff_getElem]; intro i hi
    have hi_len : i + 1 < C.length := by simpa [C'] using hi
    have hi0 : i < C.length := by omega
    rw [induce_adj, show (C'[i]'(by simpa [C'] using hi0)).val = C[i] by simp [C'],
      show (C'[i + 1]'hi).val = C[i + 1] by simp [C']]
    exact List.isChain_iff_getElem.mp hC.isChain i hi_len
  have hclose : (D.induce S).Adj (C'.getLast hne) (C'.head hne) := by
    rw [induce_adj]; have hne_map : C'.map Subtype.val ≠ [] := by simp [hmap, hC.ne_nil]
    rw [show (C'.getLast hne).val = C.getLast hC.ne_nil by
        simpa [hmap] using (List.getLast_map hne_map (f := Subtype.val)).symm,
      show (C'.head hne).val = C.head hC.ne_nil by
        simpa [hmap] using (List.head_map hne_map (f := Subtype.val)).symm]
    exact hC.adj_getLast_head
  exact ⟨C', ⟨hne, (hmap ▸ hC.nodup).of_map Subtype.val, hchain, hclose⟩, hmap⟩

/-- Every directed cycle `C : List V` in `D` yields an `ArrowWalk.IsCycle` of the same length. -/
theorem IsDirectedCycle.exists_arrowWalk_isCycle {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ c.length = C.length := by
  let v := C.head hC.ne_nil; let u := C.getLast hC.ne_nil
  have hchain : C.IsChain fun x y ↦ Nonempty (D.AdjHom x y) := hC.isChain.imp fun _ _ h ↦ ⟨⟨h⟩⟩
  obtain ⟨p, hp⟩ := TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain
    (List.head?_eq_some_head hC.ne_nil) (List.getLast?_eq_some_getLast hC.ne_nil)
  let e : D.AdjHom u v := ⟨hC.adj_getLast_head⟩
  refine ⟨v, TauCeti.ArrowWalk.cons p e,
    ((TauCeti.ArrowWalk.isPath_def p).mpr (by rw [hp]; exact hC.nodup)).isCycle_cons e, ?_⟩
  have hlen : (TauCeti.ArrowWalk.vertices p).length = TauCeti.ArrowWalk.length p + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  exact hlen.symm.trans (congrArg List.length hp)

/-- Every `ArrowWalk.IsCycle` in `D` yields a directed cycle `C : List V` of the same length. -/
theorem exists_isDirectedCycle_of_arrowWalk_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = c.length := by
  let _ : Quiver V := ⟨D.AdjHom⟩; cases c with
  | nil => have hpos := ((TauCeti.ArrowWalk.isCycle_def _).mp hc).1; simp at hpos
  | @cons u _ p e =>
    have hc' := (TauCeti.ArrowWalk.isCycle_def _).mp hc
    let Vp := TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p
    have hp_vert :
        Vp = v :: (TauCeti.ArrowWalk.arrows (Q := D.AdjHom) p).map (fun a ↦ a.2.1) :=
      TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows (Q := D.AdjHom) p
    have hp_ne : Vp ≠ [] := by rw [hp_vert]; exact List.cons_ne_nil _ _
    have htail : (TauCeti.ArrowWalk.vertices (Q := D.AdjHom)
        (TauCeti.ArrowWalk.cons (Q := D.AdjHom) p e)).tail = Vp.tail ++ [v] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hp_ne]
    have hnd_p : Vp.Nodup := by
      have htail_nd : (Vp.tail ++ [v]).Nodup := htail ▸ hc'.2
      rw [hp_vert, List.nodup_cons]; rw [hp_vert, List.tail_cons, List.nodup_append] at htail_nd
      exact ⟨fun hv ↦ htail_nd.2.2 v hv v (List.mem_singleton_self v) rfl, htail_nd.1⟩
    have hlast : Vp.getLast hp_ne = u := Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hp_ne]
      exact TauCeti.ArrowWalk.vertices_getLast? (Q := D.AdjHom) p
    have hclose : D.Adj (Vp.getLast hp_ne) (Vp.head hp_ne) := by
      rw [hlast, show Vp.head hp_ne = v by simp [hp_vert]]; exact e.down
    have hlen_p : Vp.length = TauCeti.ArrowWalk.length (Q := D.AdjHom) p + 1 := by
      rw [hp_vert, List.length_cons, List.length_map]
      exact congrArg (· + 1) (TauCeti.ArrowWalk.length_arrows (Q := D.AdjHom) p)
    exact ⟨Vp, ⟨hp_ne, hnd_p, Digraph.isChain_vertices p, hclose⟩, hlen_p⟩

/-- A digraph is acyclic iff it contains no directed cycle (`Digraph.IsDirectedCycle`). -/
theorem isAcyclic_iff_not_exists_isDirectedCycle {D : Digraph V} :
    D.IsAcyclic ↔ ¬ ∃ C : List V, D.IsDirectedCycle C := by
  rw [isAcyclic_iff_not_exists_isCycle]
  exact ⟨fun h ⟨C, hC⟩ ↦ let ⟨v, c, hc, _⟩ := hC.exists_arrowWalk_isCycle; h ⟨v, c, hc⟩,
    fun h ⟨v, c, hc⟩ ↦ let ⟨C, hC, _⟩ := exists_isDirectedCycle_of_arrowWalk_isCycle hc; h ⟨C, hC⟩⟩

/-- **De Bruijn–Erdős compactness theorem for acyclic digraph colorings**: on an arbitrary vertex
type `V`, `D` is `k`-acyclically colorable iff every finite induced subdigraph is. -/
theorem acyclicColorable_iff_forall_finset_induce {D : Digraph V} {k : ℕ} :
    D.AcyclicColorable k ↔ ∀ S : Finset V, (D.induce (S : Set V)).AcyclicColorable k := by
  refine ⟨fun h S ↦ h.induce (S : Set V), fun hfin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [acyclicColorable_zero_iff]
    exact ⟨fun v ↦ (acyclicColorable_zero_iff.mp (hfin {v})).false ⟨v, by simp⟩⟩
  · classical
    let _instTop : TopologicalSpace (Fin k) := ⊥
    have : NeZero k := ⟨hk.ne'⟩; have : CompactSpace (Fin k) := Finite.compactSpace
    let K : Finset V → Set (V → Fin k) := fun S ↦
      {c : V → Fin k | (D.induce (S : Set V)).IsAcyclicColoring (fun x : S ↦ c x.val)}
    have hclosed : ∀ S : Finset V, IsClosed (K S) := fun S ↦ by
      let good := Finset.univ.filter fun f : S → Fin k ↦ (D.induce (S : Set V)).IsAcyclicColoring f
      have hEq : K S = ⋃ f ∈ good, ⋂ x : S, (fun c : V → Fin k ↦ c x.val) ⁻¹' {f x} := by
        ext c; simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, good, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hc ↦ ⟨_, hc, fun _ ↦ rfl⟩,
          fun ⟨f, hf, hcf⟩ ↦ (funext hcf : (fun x : S ↦ c x.val) = f) ▸ hf⟩
      rw [hEq]
      exact isClosed_biUnion_finset fun f _ ↦ isClosed_iInter fun x ↦
        (isOpen_compl_iff.mp trivial : IsClosed ({f x} : Set (Fin k))).preimage
          (continuous_apply x.val)
    have hfip : ∀ U : Finset (Finset V), (⋂ S ∈ U, K S).Nonempty := fun U ↦ by
      let S₀ : Finset V := U.biUnion id
      obtain ⟨f, hf⟩ := acyclicColorable_iff.mp (hfin S₀)
      let c : V → Fin k := fun v ↦ if hv : v ∈ S₀ then f ⟨v, hv⟩ else 0
      refine ⟨c, Set.mem_iInter₂.mpr fun S hSU a ↦ ?_⟩
      have hSS₀ : (S : Set V) ⊆ (S₀ : Set V) :=
        Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem id hSU)
      exact isAcyclic_induce_induce_of_map (fun x ↦ ⟨⟨x.val.val, hSS₀ x.val.property⟩, by
        have hx : c x.val.val = a := x.property; dsimp only [c] at hx
        split_ifs at hx with hv; · exact hx
        · exact absurd (hSS₀ x.val.property) hv⟩) (fun _ ↦ rfl) (hf a)
    obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hclosed hfip
    refine acyclicColorable_iff.mpr ⟨c, fun a ↦ isAcyclic_iff_not_exists_isDirectedCycle.mpr ?_⟩
    rintro ⟨C', hC'⟩
    let S : Finset V := (C'.map Subtype.val).toFinset
    obtain ⟨C_S, hCS_cyc, hmap_S⟩ :=
      isDirectedCycle_lift_induce hC'.map_subtypeVal (fun v hv ↦ List.mem_toFinset.mpr hv)
    have hcS := isAcyclic_iff_not_exists_isDirectedCycle.mp ((Set.mem_iInter.mp hc S) a)
    obtain ⟨C'', hC'', -⟩ := isDirectedCycle_lift_induce hCS_cyc
      (S := (fun x : S ↦ c x.val) ⁻¹' {a}) fun x hx ↦ by
      have hxC : x.val ∈ C_S.map Subtype.val := List.mem_map_of_mem (f := Subtype.val) hx
      rw [hmap_S] at hxC; obtain ⟨y, _, hy⟩ := List.mem_map.mp hxC
      change c x.val = a; rw [← hy]; exact y.property
    exact hcS ⟨C'', hC''⟩

/-- Compactness threshold for `Digraph.echromaticNumber` via finite induced subdigraphs. -/
theorem le_echromaticNumber_iff_exists_finset {D : Digraph V} {n : ℕ} :
    (n : ℕ∞) ≤ D.echromaticNumber ↔
      ∃ S : Finset V, (n : ℕ∞) ≤ (D.induce (S : Set V)).echromaticNumber := by
  refine ⟨fun hn ↦ ?_, fun ⟨S, hS⟩ ↦ hS.trans (echromaticNumber_induce_le D (S : Set V))⟩
  cases n with
  | zero => exact ⟨∅, by simp⟩
  | succ m =>
    have hnot : ¬ D.AcyclicColorable m := by
      rw [← echromaticNumber_le_iff_acyclicColorable, not_le]
      exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self m)).trans_le hn
    have hex : ∃ S : Finset V, ¬ (D.induce (S : Set V)).AcyclicColorable m := by
      by_contra hall; push Not at hall
      exact hnot (acyclicColorable_iff_forall_finset_induce.mpr hall)
    obtain ⟨S, hS⟩ := hex; rw [← echromaticNumber_le_iff_acyclicColorable, not_le] at hS
    exact ⟨S, by rwa [Nat.cast_add_one, ENat.add_one_le_iff (ENat.natCast_ne_top m)]⟩

/-- Compactness threshold via finite `chromaticNumber` for loopless digraphs. -/
theorem IsLoopless.le_echromaticNumber_iff_exists_finset_chromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {n : ℕ} :
    (n : ℕ∞) ≤ D.echromaticNumber ↔
      ∃ S : Finset V, n ≤ (D.induce (S : Set V)).chromaticNumber := by
  rw [le_echromaticNumber_iff_exists_finset]
  exact exists_congr fun S ↦ by
    rw [← natCast_chromaticNumber_eq_echromaticNumber (hD.induce (S : Set V)), Nat.cast_le]

end CycleAndCompactness

section MinimalCriticalAndLongCycles
variable {V : Type*}

/-- Every finite subset `S` with `(D.induce S).chromaticNumber ≥ k ≥ 1` in a loopless digraph `D`
contains a minimal nonempty strongly connected `Z ⊆ S` with `(D.induce Z).chromaticNumber = k`. -/
theorem exists_minimal_set_chromaticNumber_ge [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} {k : ℕ} (hk : 1 ≤ k) (hS : k ≤ (D.induce S).chromaticNumber) :
    ∃ Z ⊆ S, Z.Nonempty ∧ (D.induce Z).chromaticNumber = k ∧
      (D.induce Z).IsStronglyConnected ∧ ∀ T ⊂ Z, (D.induce T).chromaticNumber < k := by
  classical
  cases nonempty_fintype V; let S₀ : Finset V := S.toFinset
  let cands : Finset (Finset V) :=
    S₀.powerset.filter fun A ↦ k ≤ (D.induce (A : Set V)).chromaticNumber
  have hS₀_mem : S₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by dsimp only [S₀]; rwa [Set.coe_toFinset]⟩
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := cands.exists_min_image Finset.card ⟨S₀, hS₀_mem⟩
  simp only [cands, Finset.mem_filter, Finset.mem_powerset] at hA₀_mem
  let Z : Set V := (A₀ : Set V)
  have hZ_ge : k ≤ (D.induce Z).chromaticNumber := hA₀_mem.2
  have hZS : Z ⊆ S := fun v hv ↦ by simpa [S₀] using hA₀_mem.1 hv
  have hZ_ne : Z.Nonempty := by
    by_contra hemp
    have : IsEmpty Z := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp hemp)
    have hzero := chromaticNumber_of_isEmpty (D.induce Z); omega
  have hZ_prop : ∀ T ⊂ Z, (D.induce T).chromaticNumber < k := fun T hTZ ↦ by
    by_contra hge; push Not at hge
    let B : Finset V := T.toFinset; have hBT : (B : Set V) = T := Set.coe_toFinset T
    have hBA₀ : B ⊂ A₀ := Finset.coe_ssubset.mp (hBT ▸ hTZ)
    have hle := hA₀_min B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      fun v hv ↦ hA₀_mem.1 (hBA₀.subset hv), hBT.symm ▸ hge⟩)
    have hlt := Finset.card_lt_card hBA₀; omega
  have hZ_eq : (D.induce Z).chromaticNumber = k := by
    obtain ⟨z, hz⟩ := hZ_ne; have hT_lt := hZ_prop (Z \ {z}) (Set.sdiff_singleton_ssubset.mpr hz)
    have hsing : (D.induce ({z} : Set V)).chromaticNumber ≤ 1 :=
      (chromaticNumber_le_iff_acyclicColorable (hD.induce _)).mpr
        (acyclicColorable_one_iff.mpr (isAcyclic_induce_singleton hD z))
    have hins := (chromaticNumber_induce_union_le hD {z} (Z \ {z})).trans
      (Nat.add_le_add_right hsing _)
    rw [Set.singleton_union, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hz,
      Nat.add_comm 1] at hins
    omega
  have hZ_sc : (D.induce Z).IsStronglyConnected := by
    have : Nonempty Z := hZ_ne.to_subtype
    obtain ⟨C, hC⟩ := exists_scc_chromaticNumber_eq (hD.induce Z)
    have hTZ : Subtype.val '' C.carrier ⊆ Z := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
    have hT_eq : (D.induce (Subtype.val '' C.carrier)).chromaticNumber = k := by
      rw [← hZ_eq, ← hC]; exact (induceInduceIso D Z C.carrier).chromaticNumber_eq.symm
    have hTZ_eq : Subtype.val '' C.carrier = Z := by
      by_contra hne; have hlt := hZ_prop _ (ssubset_iff_subset_ne.mpr ⟨hTZ, hne⟩); omega
    have hC_univ : C.carrier = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨v, hv⟩ ↦ by
      obtain ⟨⟨w, hw⟩, hwC, rfl⟩ := (hTZ_eq.symm ▸ hv : v ∈ Subtype.val '' C.carrier); exact hwC
    exact (induceUnivIso (D.induce Z)).isStronglyConnected_iff.mp
      (hC_univ ▸ isStronglyConnected_induce_scc C)
  exact ⟨Z, hZS, hZ_ne, hZ_eq, hZ_sc, hZ_prop⟩

private lemma card_outNeighbors_ge_of_minimal [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {Z : Set V} {k : ℕ} (hZ_ge : k ≤ (D.induce Z).chromaticNumber)
    (hZ_min : ∀ T ⊂ Z, (D.induce T).chromaticNumber < k) {z : V} (hz : z ∈ Z) :
    ∃ f : Fin (k - 1) → V, Injective f ∧ ∀ a : Fin (k - 1), f a ∈ Z ∧ D.Adj z (f a) := by
  classical
  have hT_lt := hZ_min (Z \ {z}) (Set.sdiff_singleton_ssubset.mpr hz)
  have hcol : (D.induce (Z \ {z})).AcyclicColorable (k - 1) := by
    rw [← chromaticNumber_le_iff_acyclicColorable (hD.induce _)]; omega
  obtain ⟨c, hc⟩ := acyclicColorable_iff.mp hcol
  have hex : ∀ a : Fin (k - 1), ∃ w ∈ Z \ {z}, ∃ hw : w ∈ Z \ {z},
      c ⟨w, hw⟩ = a ∧ D.Adj z w := fun a ↦ by
    by_contra hnone; push Not at hnone
    let c' : Z → Fin (k - 1) := fun x ↦ if hx : x.val = z then a else c ⟨x.val, x.property, hx⟩
    have hc_of_ne : ∀ {b} (u : ↥(c' ⁻¹' {b})) (hu : u.val.val ≠ z),
        c ⟨u.val.val, u.val.property, hu⟩ = b := fun {b} u hu ↦ by
      have hcu : c' u.val = b := u.property; dsimp only [c'] at hcu
      split_ifs at hcu with huz; · exact absurd huz hu
      · exact hcu
    have hc' : (D.induce Z).IsAcyclicColoring c' := fun b ↦ by
      by_cases hba : b = a
      · subst hba; rw [isAcyclic_iff]; intro x hxx
        let E := (D.induce Z).induce (c' ⁻¹' {b})
        have hno_z : ∀ {u : ↥(c' ⁻¹' {b})}, (∃ w, E.Adj u w) → u.val.val ≠ z := by
          rintro u ⟨w, huw⟩ huz
          have hadj : D.Adj u.val.val w.val.val := induce_adj.mp (induce_adj.mp huw)
          have hne : w.val.val ≠ z := huz ▸ (hD.ne_of_adj hadj).symm
          exact hnone w.val.val ⟨w.val.property, hne⟩ ⟨w.val.property, hne⟩ (hc_of_ne w hne)
              (huz ▸ hadj)
        refine false_of_closed_walk_lift (D := D) (fun u : ↥(c' ⁻¹' {b}) ↦ u.val.val)
          (fun h ↦ induce_adj.mp (induce_adj.mp h)) (hc b) hxx fun y _ hyx ↦ ?_
        have hex_edge : ∃ w, E.Adj y w := by
          rcases hyx.cases_head with rfl | ⟨w, hyw, _⟩
          · obtain ⟨w, hxw, _⟩ := TransGen.head'_iff.mp hxx; exact ⟨w, hxw⟩
          · exact ⟨w, hyw⟩
        have hy_mem : y.val.val ∈ Z \ {z} := ⟨y.val.property, hno_z hex_edge⟩
        exact ⟨hy_mem, hc_of_ne y hy_mem.2⟩
      · have hne_z : ∀ u : ↥(c' ⁻¹' {b}), u.val.val ≠ z := fun u hu ↦ by
          have hcu : c' u.val = b := u.property; dsimp only [c'] at hcu
          split_ifs at hcu with huz; · exact hba hcu.symm
          · exact huz hu
        exact isAcyclic_induce_induce_of_map (S₂ := Z \ {z}) (T₂ := c ⁻¹' {b})
          (fun u ↦ ⟨⟨u.val.val, u.val.property, hne_z u⟩, hc_of_ne u (hne_z u)⟩) (fun _ ↦ rfl)
              (hc b)
    have hle : (D.induce Z).chromaticNumber ≤ k - 1 :=
      (chromaticNumber_le_iff_acyclicColorable (hD.induce Z)).mpr ⟨c', hc'⟩
    omega
  choose f hf_mem _ hf_col hf_adj using hex
  exact ⟨f, fun a b hab ↦ by rw [← hf_col a, ← hf_col b]; congr 1; exact Subtype.ext hab,
    fun a ↦ ⟨(hf_mem a).1, hf_adj a⟩⟩

/-- **Long directed cycle theorem (finite loopless case)**: every finite loopless digraph `D` with
`k ≤ D.chromaticNumber` (`2 ≤ k`) contains a directed cycle of length at least `k`. -/
theorem IsLoopless.exists_isDirectedCycle_length_ge_of_le_chromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : k ≤ D.chromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length := by
  classical
  cases nonempty_fintype V
  obtain ⟨Z, -, hZ_ne, hZ_eq, -, hZ_min⟩ := exists_minimal_set_chromaticNumber_ge hD
    (by omega : 1 ≤ k) ((induceUnivIso D).chromaticNumber_eq.symm ▸ hchi)
  obtain ⟨z₀, hz₀⟩ := hZ_ne; let Zfin : Finset V := Z.toFinset
  let lens : Finset ℕ := (Finset.range (Zfin.card + 1)).filter fun m ↦
    ∃ P : List V, D.IsDirectedPath P ∧ (∀ w ∈ P, w ∈ Z) ∧ P.length = m
  have h1_mem : 1 ∈ lens := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_pos.mpr ⟨z₀, Set.mem_toFinset.mpr hz₀⟩)),
      [z₀], isDirectedPath_singleton D z₀, fun _ hw ↦ (List.mem_singleton.mp hw) ▸ hz₀, rfl⟩
  obtain ⟨P, hP, hPZ, hPlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1_mem⟩)).2
  let v := P.getLast hP.ne_nil
  have hmax_adj : ∀ w ∈ Z, D.Adj v w → w ∈ P := fun w hwZ hvw ↦ by
    by_contra hwP; let P' := P ++ [w]
    have hP' : D.IsDirectedPath P' := ⟨List.append_ne_nil_of_left_ne_nil hP.ne_nil [w],
      hP.nodup.append (List.nodup_singleton w) (List.disjoint_singleton.mpr hwP), by
        rw [List.isChain_append]; refine ⟨hP.isChain, List.isChain_singleton w, fun x hx y hy ↦ ?_⟩
        rw [show x = v by simpa [v, List.getLast?_eq_some_getLast hP.ne_nil] using hx.symm,
          show y = w by simpa using hy.symm]; exact hvw⟩
    have hP'Z : ∀ u ∈ P', u ∈ Z := fun u hu ↦
      (List.mem_append.mp hu).elim (hPZ u) fun h ↦ (List.mem_singleton.mp h) ▸ hwZ
    have hP'len_le : P'.length ≤ Zfin.card := by
      rw [← List.toFinset_card_of_nodup hP'.nodup]
      exact Finset.card_le_card fun u hu ↦ Set.mem_toFinset.mpr (hP'Z u (List.mem_toFinset.mp hu))
    have hle := Finset.le_max' lens P'.length <| Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hP'len_le), P', hP', hP'Z, rfl⟩
    simp only [P', List.length_append, List.length_singleton, hPlen] at hle; omega
  obtain ⟨f, hfinj, hfprop⟩ :=
    card_outNeighbors_ge_of_minimal hD hZ_eq.ge hZ_min (hPZ v (List.getLast_mem hP.ne_nil))
  let N : Finset V := P.toFinset.filter fun w ↦ D.Adj v w
  have hN_card : k - 1 ≤ N.card := by
    have hsub : Finset.univ.image f ⊆ N := fun w hw ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (hmax_adj (f a) (hfprop a).1 (hfprop a).2), (hfprop a).2⟩
    simpa [Finset.card_image_of_injective _ hfinj] using Finset.card_le_card hsub
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    N.exists_min_image (fun w ↦ P.idxOf w) (Finset.card_pos.mp (by omega))
  let j := P.idxOf w₀
  have hj_lt : j < P.length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hw₀_mem).1)
  let C := P.drop j
  have hC_path : D.IsDirectedPath C := hP.drop hj_lt; have hC_ne := hC_path.ne_nil
  have hC_head : C.head hC_ne = w₀ := by
    rw [List.head_eq_getElem_zero]; simp only [C, List.getElem_drop, Nat.add_zero]
    exact List.getElem_idxOf hj_lt
  have hC_last : C.getLast hC_ne = v := by
    rw [List.getLast_eq_getElem]; simp only [C, List.length_drop, List.getElem_drop,
      show j + (P.length - j - 1) = P.length - 1 by omega]
    exact (List.getLast_eq_getElem hP.ne_nil).symm
  have hN_sub : insert v N ⊆ C.toFinset := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact List.mem_toFinset.mpr (hC_last ▸ List.getLast_mem hC_ne)
    · have hwP : w ∈ P := List.mem_toFinset.mp (Finset.mem_filter.mp hwN).1
      have hw_idx_lt : P.idxOf w < P.length := List.idxOf_lt_length_of_mem hwP
      have hj_le : j ≤ P.idxOf w := hw₀_min w hwN
      rw [← List.getElem_idxOf hw_idx_lt, List.mem_toFinset]
      refine List.mem_iff_getElem.mpr ⟨P.idxOf w - j, by simp [C]; omega, ?_⟩
      simp only [C, List.getElem_drop]; congr 1; omega
  have hC_len : k ≤ C.length := by
    have h1 := Finset.card_insert_of_notMem
      (fun hvN ↦ hD.not_adj_self v (Finset.mem_filter.mp hvN).2 : v ∉ N)
    have h2 := Finset.card_le_card hN_sub; have h3 := List.toFinset_card_le C; omega
  exact ⟨C, ⟨hC_ne, hC_path.nodup, hC_path.isChain,
    by rw [hC_last, hC_head]; exact (Finset.mem_filter.mp hw₀_mem).2⟩, hC_len⟩

/-- **Long directed cycle theorem (arbitrary loopless digraphs)**: every loopless digraph `D` with
`(k : ℕ∞) ≤ D.echromaticNumber` (`2 ≤ k`) contains a directed cycle of length at least `k`. -/
theorem IsLoopless.exists_isDirectedCycle_length_ge_of_le_echromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : (k : ℕ∞) ≤ D.echromaticNumber) :
    ∃ C : List V, D.IsDirectedCycle C ∧ k ≤ C.length := by
  obtain ⟨S, hS⟩ := hD.le_echromaticNumber_iff_exists_finset_chromaticNumber.mp hchi
  obtain ⟨C, hC, hlen⟩ :=
    (hD.induce (S : Set V)).exists_isDirectedCycle_length_ge_of_le_chromaticNumber hk hS
  exact ⟨C.map Subtype.val, hC.map_subtypeVal, by simpa using hlen⟩

/-- `ArrowWalk.IsCycle` variant of the finite long directed cycle theorem. -/
theorem IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_chromaticNumber [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : k ≤ D.chromaticNumber) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ k ≤ c.length := by
  obtain ⟨C, hC, hlen⟩ := hD.exists_isDirectedCycle_length_ge_of_le_chromaticNumber hk hchi
  obtain ⟨v, c, hc, hceq⟩ := hC.exists_arrowWalk_isCycle; exact ⟨v, c, hc, hceq ▸ hlen⟩

/-- `ArrowWalk.IsCycle` variant of the arbitrary-vertex long directed cycle theorem. -/
theorem IsLoopless.exists_arrowWalk_isCycle_length_ge_of_le_echromaticNumber {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hchi : (k : ℕ∞) ≤ D.echromaticNumber) :
    ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle ∧ k ≤ c.length := by
  obtain ⟨C, hC, hlen⟩ := hD.exists_isDirectedCycle_length_ge_of_le_echromaticNumber hk hchi
  obtain ⟨v, c, hc, hceq⟩ := hC.exists_arrowWalk_isCycle; exact ⟨v, c, hc, hceq ▸ hlen⟩

end MinimalCriticalAndLongCycles
end Digraph
