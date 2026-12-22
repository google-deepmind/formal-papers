/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.NowhereZeroFlow.Lifting
public import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProb

import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Modulo-$k$ Orientations, Nowhere-Zero $3$-Flows, and Configuration-Model Transfer

This module develops the theory of modulo-$k$ orientations of finite simple graphs, their
equivalence with nowhere-zero $3$-flows, the canonical open-conjecture predicates of
Tutte and Jaeger, the half-edge orientation equivalence on simple Bollobás pairings, and the
Bollobás–Wormald configuration-model-to-simple-graph asymptotic transfer theorem:

1. **Modulo-$k$ orientations of finite simple graphs**: `SimpleGraph.IsModuloOrientation`,
   `SimpleGraph.HasModuloOrientation`, reversal and isomorphism invariance, the vertex degree
   identity `SimpleGraph.inDegree_add_outDegree_eq_degree`, the in-degree characterization on
   `(4 * p + 1)`-regular graphs
   (`SimpleGraph.isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree`, specialized to
   `5`-regular and `9`-regular graphs), and the balance/evenness theorem
   (`SimpleGraph.card_inDegree_eq_card_outDegree_of_isModuloOrientation`).
2. **Nowhere-zero flows on simple graphs and Tutte/Jaeger predicates**:
   `SimpleGraph.HasNowhereZeroFlow`, `SimpleGraph.HasNowhereZeroIntKFlow`, the three-way
   equivalence between nowhere-zero integer `3`-flows, nowhere-zero `ZMod 3`-flows, and modulo-`3`
   orientations (`SimpleGraph.hasNowhereZeroFlow_zmod_three_iff_hasModuloOrientation_three`,
   `SimpleGraph.hasNowhereZeroIntKFlow_three_iff_hasModuloOrientation_three`), and the canonical
   conjecture predicates `SimpleGraph.TutteThreeFlowConjecture`,
   `SimpleGraph.TutteThreeFlowConjectureRegular`, and
   `SimpleGraph.JaegerModuloOrientationConjecture`.
3. **Half-edge orientations of pairings and exact bijection on simple pairings**:
   `SimpleGraph.IsPairingOrientation`, `SimpleGraph.pairingInDegree`,
   `SimpleGraph.IsModuloPairingOrientation`, the exact equivalence
   `SimpleGraph.pairingOrientationEquivDigraphOrientation` on simple pairings preserving vertex
   in-degrees, and the modulo-orientation transfer
   `SimpleGraph.exists_isModuloPairingOrientation_iff_hasModuloOrientation`.
4. **Configuration-model-to-simple-graph transfer**: the general Bollobás–Wormald transfer
   theorem `SimpleGraph.tendsto_uniformPrescribedDegreeMeasure_of_configPairingMeasure`, its
   automatic specialization to constant `d`-regular graphs
   `SimpleGraph.tendsto_uniformRegularMeasure_of_configPairingMeasure` using the McKay–Wormald
   simplicity lower bound, and conditional transfer onto asymptotically almost sure events such
   as `k`-edge-connectivity (`SimpleGraph.tendsto_cond_measure_real_of_tendsto_one`).
5. **Non-vacuity witnesses**: `K_{9, 9}` on `Bool × Fin 9` is `9`-regular, `9`-edge-connected
   (hence `8`-edge-connected), and admits an explicit modulo-`5` orientation; `K_2` on `Fin 2`
   admits no modulo-`3` orientation.

## Main declarations

* `SimpleGraph.IsModuloOrientation`, `SimpleGraph.HasModuloOrientation`,
  `SimpleGraph.isModuloOrientation_iff_zmod`, `SimpleGraph.IsModuloOrientation.reverse`,
  `SimpleGraph.Iso.hasModuloOrientation_iff`, `SimpleGraph.inDegree_add_outDegree_eq_degree`,
  `SimpleGraph.isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree`,
  `SimpleGraph.isModuloOrientation_three_iff_inDegree_one_or_four`,
  `SimpleGraph.isModuloOrientation_five_iff_inDegree_two_or_seven`,
  `SimpleGraph.card_inDegree_eq_card_outDegree_of_isModuloOrientation`.
* `SimpleGraph.HasNowhereZeroFlow`, `SimpleGraph.HasNowhereZeroIntKFlow`,
  `SimpleGraph.hasNowhereZeroFlow_zmod_three_iff_hasModuloOrientation_three`,
  `SimpleGraph.hasNowhereZeroIntKFlow_three_iff_hasModuloOrientation_three`,
  `SimpleGraph.TutteThreeFlowConjecture`, `SimpleGraph.TutteThreeFlowConjectureRegular`,
  `SimpleGraph.JaegerModuloOrientationConjecture`.
* `SimpleGraph.IsPairingOrientation`, `SimpleGraph.pairingInDegree`,
  `SimpleGraph.IsModuloPairingOrientation`,
  `SimpleGraph.pairingOrientationEquivDigraphOrientation`,
  `SimpleGraph.exists_isModuloPairingOrientation_iff_hasModuloOrientation`.
* `SimpleGraph.tendsto_uniformPrescribedDegreeMeasure_of_configPairingMeasure`,
  `SimpleGraph.tendsto_uniformRegularMeasure_of_configPairingMeasure`,
  `SimpleGraph.tendsto_cond_measure_real_of_tendsto_one`.
* `SimpleGraph.exists_nineRegular_eightEdgeConnected_hasModuloOrientation_five`,
  `SimpleGraph.not_hasModuloOrientation_three_top_fin_two`.

## References

* Michelle Delcourt, Reaz Huq, Pawel Pralat, *Almost all 9-regular graphs have a modulo-5
  orientation*, arXiv:2210.12103 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Graph ProbabilityTheory

namespace SimpleGraph

/-! ### 1. Modulo-$k$ Orientations of Finite Simple Graphs -/

section ModuloOrientation

variable {V W : Type*}

/-- A digraph `D` is a modulo-`k` orientation of a finite simple graph `G` if `D` is an
orientation of `G` and every vertex satisfies `D.inDegree v ≡ D.outDegree v [MOD k]`. -/
def IsModuloOrientation (G : SimpleGraph V) [Fintype V] (k : ℕ) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ ∀ v : V, D.inDegree v ≡ D.outDegree v [MOD k]

/-- Definitional unfolding of `SimpleGraph.IsModuloOrientation`. -/
lemma isModuloOrientation_def (G : SimpleGraph V) [Fintype V] (k : ℕ) (D : Digraph V) :
    G.IsModuloOrientation k D =
      (D.IsOrientationOf G ∧ ∀ v : V, D.inDegree v ≡ D.outDegree v [MOD k]) := rfl

/-- Characterization of `SimpleGraph.IsModuloOrientation`. -/
@[grind =]
theorem isModuloOrientation_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Digraph V} :
    G.IsModuloOrientation k D ↔
      D.IsOrientationOf G ∧ ∀ v : V, D.inDegree v ≡ D.outDegree v [MOD k] := Iff.rfl

/-- A finite simple graph `G` admits a modulo-`k` orientation if there exists a digraph `D`
satisfying `G.IsModuloOrientation k D`. -/
def HasModuloOrientation (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  ∃ D : Digraph V, G.IsModuloOrientation k D

/-- Definitional unfolding of `SimpleGraph.HasModuloOrientation`. -/
lemma hasModuloOrientation_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    G.HasModuloOrientation k = ∃ D : Digraph V, G.IsModuloOrientation k D := rfl

/-- Characterization of `SimpleGraph.HasModuloOrientation`. -/
@[grind =]
theorem hasModuloOrientation_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    G.HasModuloOrientation k ↔ ∃ D : Digraph V, G.IsModuloOrientation k D := Iff.rfl

/-- `ZMod k` characterization of modulo-`k` orientations: `D.inDegree v` and `D.outDegree v` have
equal images in `ZMod k` at every vertex `v`. -/
theorem isModuloOrientation_iff_zmod [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Digraph V} :
    G.IsModuloOrientation k D ↔
      D.IsOrientationOf G ∧ ∀ v : V, (D.inDegree v : ZMod k) = (D.outDegree v : ZMod k) := by
  simp only [isModuloOrientation_iff, ZMod.natCast_eq_natCast_iff]

/-- Reversing all arcs of a modulo-`k` orientation yields a modulo-`k` orientation. -/
theorem IsModuloOrientation.reverse [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Digraph V}
    (h : G.IsModuloOrientation k D) : G.IsModuloOrientation k D.reverse := by
  refine ⟨Digraph.isOrientationOf_reverse_iff.mpr h.1, fun v ↦ ?_⟩
  rw [Digraph.inDegree_reverse, Digraph.outDegree_reverse]
  exact (h.2 v).symm

/-- Reversing all arcs preserves and reflects being a modulo-`k` orientation. -/
@[simp]
theorem isModuloOrientation_reverse_iff [Fintype V] {G : SimpleGraph V} {k : ℕ} {D : Digraph V} :
    G.IsModuloOrientation k D.reverse ↔ G.IsModuloOrientation k D :=
  ⟨fun h ↦ by simpa using h.reverse, IsModuloOrientation.reverse⟩

/-- Transport a digraph along a vertex equivalence `e : V ≃ W`. -/
private def mapDigraph (e : V ≃ W) (D : Digraph V) : Digraph W where
  Adj u v := D.Adj (e.symm u) (e.symm v)

private def mapDigraphIso (e : V ≃ W) (D : Digraph V) : D.Iso (mapDigraph e D) where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    simp [mapDigraph]

/-- Transporting a modulo-`k` orientation along a simple-graph isomorphism `e : G ≃g H` preserves
being a modulo-`k` orientation. -/
theorem Iso.isModuloOrientation_map [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {D : Digraph V} (hD : G.IsModuloOrientation k D) :
    H.IsModuloOrientation k ⟨fun u v ↦ D.Adj (e.symm u) (e.symm v)⟩ := by
  let D' : Digraph W := mapDigraph e.toEquiv D
  let φ : D.Iso D' := mapDigraphIso e.toEquiv D
  change H.IsModuloOrientation k D'
  refine ⟨⟨φ.isOriented_iff.mp hD.1.isOriented, ?_⟩, fun w ↦ ?_⟩
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, D', mapDigraph]
    have hD_inc : ∀ x y : V, D.toSimpleGraphInclusive.Adj x y ↔ G.Adj x y := fun x y ↦ by
      rw [hD.1.toSimpleGraphInclusive_eq]
    have hxy := hD_inc (e.symm u) (e.symm v)
    simp only [Digraph.toSimpleGraphInclusive, fromRel_adj] at hxy
    rw [← e.symm.map_adj_iff, ← hxy]
    exact and_congr (by simp) Iff.rfl
  · obtain ⟨v, rfl⟩ := e.surjective w
    have hin : D'.inDegree (e v) = D.inDegree v := φ.inDegree_eq v
    have hout : D'.outDegree (e v) = D.outDegree v := φ.outDegree_eq v
    rw [hin, hout]
    exact hD.2 v

/-- Simple-graph isomorphisms preserve and reflect the existence of a modulo-`k` orientation. -/
theorem Iso.hasModuloOrientation_iff [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.HasModuloOrientation k ↔ H.HasModuloOrientation k :=
  ⟨fun ⟨_, hD⟩ ↦ ⟨_, e.isModuloOrientation_map hD⟩,
    fun ⟨_, hD⟩ ↦ ⟨_, e.symm.isModuloOrientation_map hD⟩⟩

/-- At every vertex of an orientation `D` of a finite simple graph `G`, in-degree plus out-degree
equals the undirected vertex degree `G.degree v`. -/
theorem inDegree_add_outDegree_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Digraph V} (hD : D.IsOrientationOf G) (v : V) :
    D.inDegree v + D.outDegree v = G.degree v := by
  rw [add_comm]
  exact hD.outDegree_add_inDegree v

/-- **In-degree characterization for `(4 * p + 1)`-regular graphs**: an orientation `D` of a
`(4 * p + 1)`-regular finite simple graph `G` is a modulo-`(2 * p + 1)` orientation if and only
if every vertex has in-degree `p` or `3 * p + 1`. -/
theorem isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : ℕ} (hreg : G.IsRegularOfDegree (4 * p + 1))
    {D : Digraph V} (hD : D.IsOrientationOf G) :
    G.IsModuloOrientation (2 * p + 1) D ↔
      ∀ v : V, D.inDegree v = p ∨ D.inDegree v = 3 * p + 1 := by
  rw [isModuloOrientation_iff, and_iff_right hD]
  refine forall_congr' fun v ↦ ?_
  have hsum : D.inDegree v + D.outDegree v = 4 * p + 1 :=
    (inDegree_add_outDegree_eq_degree hD v).trans (hreg.degree_eq v)
  constructor
  · intro hmod
    have h2 : 2 * D.inDegree v ≡ 4 * p + 1 [MOD 2 * p + 1] := by
      have hadd := hmod.add_left (D.inDegree v)
      rwa [← two_mul, hsum] at hadd
    have h4p1 : 4 * p + 1 ≡ 2 * p [MOD 2 * p + 1] := by
      rw [Nat.ModEq, show 4 * p + 1 = 2 * p + (2 * p + 1) by omega, Nat.add_mod_right]
    have h2' : 2 * D.inDegree v ≡ 2 * p [MOD 2 * p + 1] := h2.trans h4p1
    have hcop : Nat.Coprime 2 (2 * p + 1) := by
      rw [Nat.coprime_two_left]
      exact ⟨p, by omega⟩
    have hfin : D.inDegree v ≡ p [MOD 2 * p + 1] :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm h2'
    have hle : D.inDegree v ≤ 4 * p + 1 := by omega
    rw [Nat.ModEq] at hfin
    have hpm : p % (2 * p + 1) = p := Nat.mod_eq_of_lt (by omega)
    rw [hpm] at hfin
    have hq : D.inDegree v / (2 * p + 1) ≤ 1 := by
      have hdiv := Nat.div_add_mod (D.inDegree v) (2 * p + 1)
      rw [hfin] at hdiv
      by_contra hge
      have hge2 : 2 ≤ D.inDegree v / (2 * p + 1) := by omega
      have hmul : (2 * p + 1) * 2 ≤ (2 * p + 1) * (D.inDegree v / (2 * p + 1)) :=
        Nat.mul_le_mul_left _ hge2
      omega
    have hdiv := Nat.div_add_mod (D.inDegree v) (2 * p + 1)
    rw [hfin] at hdiv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with hq0 | hq1
    · left; rw [hq0] at hdiv; omega
    · right; rw [hq1] at hdiv; omega
  · rintro (h | h)
    · have hout : D.outDegree v = 3 * p + 1 := by omega
      rw [h, hout, Nat.ModEq, show 3 * p + 1 = p + (2 * p + 1) by omega, Nat.add_mod_right]
    · have hout : D.outDegree v = p := by omega
      rw [h, hout, Nat.ModEq, show 3 * p + 1 = p + (2 * p + 1) by omega, Nat.add_mod_right]

/-- Specialization to `5`-regular graphs: an orientation `D` is a modulo-`3` orientation iff
every vertex has in-degree `1` or `4`. -/
theorem isModuloOrientation_three_iff_inDegree_one_or_four [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5) {D : Digraph V}
    (hD : D.IsOrientationOf G) :
    G.IsModuloOrientation 3 D ↔ ∀ v : V, D.inDegree v = 1 ∨ D.inDegree v = 4 :=
  isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree (p := 1) hreg hD

/-- Specialization to `9`-regular graphs: an orientation `D` is a modulo-`5` orientation iff
every vertex has in-degree `2` or `7`. -/
theorem isModuloOrientation_five_iff_inDegree_two_or_seven [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 9) {D : Digraph V}
    (hD : D.IsOrientationOf G) :
    G.IsModuloOrientation 5 D ↔ ∀ v : V, D.inDegree v = 2 ∨ D.inDegree v = 7 :=
  isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree (p := 2) hreg hD

/-- **Balance and evenness lemma**: in any modulo-`(2 * p + 1)` orientation `D` of a
`(4 * p + 1)`-regular finite simple graph `G`, the number of vertices of in-degree `p` equals
the number of vertices of in-degree `3 * p + 1`, and consequently `Fintype.card V` is even. -/
theorem card_inDegree_eq_card_outDegree_of_isModuloOrientation [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {p : ℕ} (hreg : G.IsRegularOfDegree (4 * p + 1))
    {D : Digraph V} (hmod : G.IsModuloOrientation (2 * p + 1) D) :
    #{v : V | D.inDegree v = p} = #{v : V | D.inDegree v = 3 * p + 1} ∧
      Even (Fintype.card V) := by
  classical
  have hchar :=
    (isModuloOrientation_iff_inDegree_eq_of_isRegularOfDegree hreg hmod.1).mp hmod
  let A : Finset V := Finset.univ.filter fun v ↦ D.inDegree v = p
  let B : Finset V := Finset.univ.filter fun v ↦ D.inDegree v = 3 * p + 1
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hchar v
  have hcardV : Fintype.card V = #A + #B := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hsum_in : ∑ v : V, D.inDegree v = #A * p + #B * (3 * p + 1) := by
    rw [← hunion, Finset.sum_union hdisj]
    have hA : ∑ v ∈ A, D.inDegree v = #A * p := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul]
    have hB : ∑ v ∈ B, D.inDegree v = #B * (3 * p + 1) := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
        Finset.sum_const, smul_eq_mul]
    rw [hA, hB]
  have hsum_deg : ∑ v : V, (D.inDegree v + D.outDegree v) = Fintype.card V * (4 * p + 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ (inDegree_add_outDegree_eq_degree hmod.1 v).trans
      (hreg.degree_eq v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htwice : 2 * ∑ v : V, D.inDegree v = Fintype.card V * (4 * p + 1) := by
    have hbal := D.sum_outDegree_eq_sum_inDegree
    rw [Finset.sum_add_distrib, hbal] at hsum_deg
    omega
  rw [hsum_in, hcardV] at htwice
  have heq : #A = #B := by
    have hmul : #A * (2 * p + 1) = #B * (2 * p + 1) := by
      have : 2 * (#A * p + #B * (3 * p + 1)) = (#A + #B) * (4 * p + 1) := htwice
      nlinarith
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * p + 1) hmul
  refine ⟨?_, ⟨#A, by omega⟩⟩
  simpa only [A, B] using heq

end ModuloOrientation

/-! ### 2. Nowhere-Zero Flows on Simple Graphs and Tutte/Jaeger Conjecture Predicates -/

section NowhereZeroFlowsAndConjectures

variable {V : Type*}

/-- A finite simple graph `G` admits a nowhere-zero `A`-flow if `Graph.ofSimpleGraph G` admits an
orientation `o` and a nowhere-zero `A`-flow `f` under `o`. -/
def HasNowhereZeroFlow (G : SimpleGraph V) [Finite V] (A : Type*) [AddCommGroup A] : Prop :=
  ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → A),
    o.IsNowhereZeroFlow f

/-- Definitional unfolding of `SimpleGraph.HasNowhereZeroFlow`. -/
lemma hasNowhereZeroFlow_def (G : SimpleGraph V) [Finite V] (A : Type*) [AddCommGroup A] :
    G.HasNowhereZeroFlow A =
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → A),
        o.IsNowhereZeroFlow f := rfl

/-- Characterization of `SimpleGraph.HasNowhereZeroFlow`. -/
@[grind =]
theorem hasNowhereZeroFlow_iff [Finite V] {G : SimpleGraph V} {A : Type*} [AddCommGroup A] :
    G.HasNowhereZeroFlow A ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → A),
        o.IsNowhereZeroFlow f := Iff.rfl

/-- A finite simple graph `G` admits a nowhere-zero integer `k`-flow if `Graph.ofSimpleGraph G`
admits an orientation `o` and an integer `k`-flow `f` under `o`. -/
def HasNowhereZeroIntKFlow (G : SimpleGraph V) [Finite V] (k : ℕ) : Prop :=
  ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → ℤ),
    o.IsIntKFlow k f

/-- Definitional unfolding of `SimpleGraph.HasNowhereZeroIntKFlow`. -/
lemma hasNowhereZeroIntKFlow_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.HasNowhereZeroIntKFlow k =
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow k f := rfl

/-- Characterization of `SimpleGraph.HasNowhereZeroIntKFlow`. -/
@[grind =]
theorem hasNowhereZeroIntKFlow_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasNowhereZeroIntKFlow k ↔
      ∃ (o : (Graph.ofSimpleGraph G).Orientation) (f : E(Graph.ofSimpleGraph G) → ℤ),
        o.IsIntKFlow k f := Iff.rfl

/-- Helper: boundary of the constant-`1` assignment in `ZMod k` under an orientation `o` of
`Graph.ofSimpleGraph G` equals `inDegree v - outDegree v` in `ZMod k`. -/
private theorem boundary_const_one_eq_sub_zmod [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V) :
    o.boundary (fun _ ↦ (1 : ZMod k)) ⟨v, Set.mem_univ v⟩ =
      ((Digraph.ofGraphOrientation o).inDegree v : ZMod k) -
        ((Digraph.ofGraphOrientation o).outDegree v : ZMod k) := by
  classical
  have _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
  rw [o.boundary_eq_sum]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  · congr 1
    rw [Digraph.inDegree_eq_card_filter]
    refine Finset.card_bij (fun e _ ↦ (o.tail e).val) ?_ ?_ ?_
    · intro e he
      have hhead : (o.head e).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp he).2
      have hlink := (Graph.ofSimpleGraph_isLink G e.val (o.tail e).val (o.head e).val).mp
          (o.isLink e)
      have he_eq : e.val = s((o.tail e).val, v) := hlink.1.trans (by rw [hhead])
      have hadj : G.Adj (o.tail e).val v := (G.mem_edgeSet).mp (he_eq ▸ e.property)
      have hedge : (⟨s((o.tail e).val, v), (G.mem_edgeSet).mpr hadj⟩ : E(Graph.ofSimpleGraph G)) =
          e := Subtype.ext he_eq.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, by simp [hedge], by simp [hedge, hhead]⟩
    · intro e₁ h1 e₂ h2 htail
      have hh1 : (o.head e₁).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp h1).2
      have hh2 : (o.head e₂).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp h2).2
      have hl1 := (Graph.ofSimpleGraph_isLink G e₁.val (o.tail e₁).val (o.head e₁).val).mp
          (o.isLink e₁)
      have hl2 := (Graph.ofSimpleGraph_isLink G e₂.val (o.tail e₂).val (o.head e₂).val).mp
          (o.isLink e₂)
      exact Subtype.ext (hl1.1.trans (by rw [htail, hh1, ← hh2, ← hl2.1]))
    · intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨hadj, htail, hhead⟩
      refine ⟨⟨s(u, v), (G.mem_edgeSet).mpr hadj⟩, ?_, htail⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hhead⟩
  · congr 1
    rw [Digraph.outDegree_eq_card_filter]
    refine Finset.card_bij (fun e _ ↦ (o.head e).val) ?_ ?_ ?_
    · intro e he
      have htail : (o.tail e).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp he).2
      have hlink := (Graph.ofSimpleGraph_isLink G e.val (o.tail e).val (o.head e).val).mp
          (o.isLink e)
      have he_eq : e.val = s(v, (o.head e).val) := hlink.1.trans (by rw [htail])
      have hadj : G.Adj v (o.head e).val := (G.mem_edgeSet).mp (he_eq ▸ e.property)
      have hedge : (⟨s(v, (o.head e).val), (G.mem_edgeSet).mpr hadj⟩ : E(Graph.ofSimpleGraph G)) =
          e := Subtype.ext he_eq.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, by simp [hedge, htail], by simp [hedge]⟩
    · intro e₁ h1 e₂ h2 hhead
      have ht1 : (o.tail e₁).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp h1).2
      have ht2 : (o.tail e₂).val = v := Subtype.ext_iff.mp (Finset.mem_filter.mp h2).2
      have hl1 := (Graph.ofSimpleGraph_isLink G e₁.val (o.tail e₁).val (o.head e₁).val).mp
          (o.isLink e₁)
      have hl2 := (Graph.ofSimpleGraph_isLink G e₂.val (o.tail e₂).val (o.head e₂).val).mp
          (o.isLink e₂)
      exact Subtype.ext (hl1.1.trans (by rw [hhead, ht1, ← ht2, ← hl2.1]))
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hadj, htail, hhead⟩
      refine ⟨⟨s(v, w), (G.mem_edgeSet).mpr hadj⟩, ?_, hhead⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext htail⟩

/-- **Tutte's modulo-3 equivalence (`ZMod 3` form)**: a finite simple graph `G` admits a
nowhere-zero `ZMod 3`-flow if and only if it admits a modulo-`3` orientation. -/
theorem hasNowhereZeroFlow_zmod_three_iff_hasModuloOrientation_three [Fintype V]
    (G : SimpleGraph V) :
    G.HasNowhereZeroFlow (ZMod 3) ↔ G.HasModuloOrientation 3 := by
  classical
  constructor
  · rintro ⟨o, f, hf⟩
    obtain ⟨hflow, hnz⟩ := (o.isNowhereZeroFlow_def f).mp hf
    let o' : (Graph.ofSimpleGraph G).Orientation :=
      { tail := fun e ↦ if f e = 1 then o.tail e else o.head e
        head := fun e ↦ if f e = 1 then o.head e else o.tail e
        isLink := fun e ↦ by
          split_ifs
          · exact o.isLink e
          · exact (o.isLink e).symm }
    have htransport : o.transportFlow o' f = fun _ ↦ (1 : ZMod 3) := by
      funext e
      rw [Graph.Orientation.transportFlow_def, Graph.Orientation.relSign_def]
      have hne0 : f e ≠ 0 := hnz e
      have h12 : f e = 1 ∨ f e = 2 := by
        have hv : (f e).val < 3 := ZMod.val_lt (f e)
        have hv0 : (f e).val ≠ 0 := fun h0 ↦ hne0 ((ZMod.val_eq_zero (f e)).mp h0)
        rcases (show (f e).val = 1 ∨ (f e).val = 2 by omega) with h | h
        · left; rw [← ZMod.natCast_zmod_val (f e), h]; rfl
        · right; rw [← ZMod.natCast_zmod_val (f e), h]; rfl
      have hne_th : o.tail e ≠ o.head e := fun h ↦ by
        have hlink := o.isLink e
        rw [h] at hlink
        have hadj : G.Adj (o.head e).val (o.head e).val :=
          (G.mem_edgeSet).mp (hlink.1 ▸ hlink.2)
        exact G.loopless.irrefl _ hadj
      rcases h12 with h1 | h2
      · have ht : o.tail e = o'.tail e := by simp [o', h1]
        simp [ht, h1]
      · have hne1 : f e ≠ 1 := by rw [h2]; decide
        have ht : o.tail e ≠ o'.tail e := by simp [o', hne1, hne_th]
        rw [ite_eq_right ht, neg_one_zsmul, h2]
        decide
    have hflow1 : o'.IsFlow (fun _ ↦ (1 : ZMod 3)) := by
      rw [← htransport]
      exact (o.isFlow_transportFlow_iff o' f).mpr hflow
    refine ⟨Digraph.ofGraphOrientation o', isModuloOrientation_iff_zmod.mpr
      ⟨Digraph.isOrientationOf_ofGraphOrientation o', fun v ↦ ?_⟩⟩
    have hbd := (o'.isFlow_def _).mp hflow1 ⟨v, Set.mem_univ v⟩
    rw [boundary_const_one_eq_sub_zmod G 3 o' v, sub_eq_zero] at hbd
    exact hbd
  · rintro ⟨D, hD⟩
    let o : (Graph.ofSimpleGraph G).Orientation :=
      Digraph.orientationEquivGraphOrientation G ⟨D, hD.1⟩
    have hDo : Digraph.ofGraphOrientation o = D := by
      have h := (Digraph.orientationEquivGraphOrientation G).symm_apply_apply ⟨D, hD.1⟩
      exact congrArg Subtype.val h
    refine ⟨o, fun _ ↦ (1 : ZMod 3), (o.isNowhereZeroFlow_def _).mpr
      ⟨(o.isFlow_def _).mpr fun v ↦ ?_, fun _ ↦ by decide⟩⟩
    rw [boundary_const_one_eq_sub_zmod G 3 o v.val, hDo, sub_eq_zero]
    exact (isModuloOrientation_iff_zmod.mp hD).2 v.val

/-- **Tutte's modulo-3 equivalence (integer `3`-flow form)**: a finite simple graph `G` admits a
nowhere-zero integer `3`-flow if and only if it admits a modulo-`3` orientation. -/
theorem hasNowhereZeroIntKFlow_three_iff_hasModuloOrientation_three [Fintype V]
    (G : SimpleGraph V) :
    G.HasNowhereZeroIntKFlow 3 ↔ G.HasModuloOrientation 3 := by
  rw [← hasNowhereZeroFlow_zmod_three_iff_hasModuloOrientation_three G]
  constructor
  · rintro ⟨o, F, hF⟩
    exact ⟨o, fun e ↦ (F e : ZMod 3), o.isNowhereZeroFlow_cast_zmod (by omega) hF⟩
  · rintro ⟨o, f, hf⟩
    obtain ⟨F, hF⟩ := o.exists_intLift (by omega) hf
    exact ⟨o, F, hF.isIntKFlow⟩

/-- **Tutte's 3-Flow Conjecture** (W. T. Tutte, 1972): every finite `4`-edge-connected simple
graph admits a nowhere-zero integer `3`-flow. -/
def TutteThreeFlowConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 4 → G.HasNowhereZeroIntKFlow 3

/-- Definitional unfolding of `SimpleGraph.TutteThreeFlowConjecture`. -/
lemma tutteThreeFlowConjecture_def :
    TutteThreeFlowConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 4 → G.HasNowhereZeroIntKFlow 3 := rfl

/-- Characterization of `SimpleGraph.TutteThreeFlowConjecture`. -/
@[grind =]
theorem tutteThreeFlowConjecture_iff :
    TutteThreeFlowConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsEdgeConnected 4 → G.HasNowhereZeroIntKFlow 3 :=
  Iff.rfl

/-- **Tutte's 3-Flow Conjecture restricted to `5`-regular graphs**: every finite `5`-regular,
`4`-edge-connected simple graph admits a modulo-`3` orientation. -/
def TutteThreeFlowConjectureRegular : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 5 → G.IsEdgeConnected 4 → G.HasModuloOrientation 3

/-- Definitional unfolding of `SimpleGraph.TutteThreeFlowConjectureRegular`. -/
lemma tutteThreeFlowConjectureRegular_def :
    TutteThreeFlowConjectureRegular =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree 5 → G.IsEdgeConnected 4 → G.HasModuloOrientation 3 := rfl

/-- Characterization of `SimpleGraph.TutteThreeFlowConjectureRegular`. -/
@[grind =]
theorem tutteThreeFlowConjectureRegular_iff :
    TutteThreeFlowConjectureRegular ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree 5 → G.IsEdgeConnected 4 → G.HasModuloOrientation 3 := Iff.rfl

/-- **Jaeger's Modulo-Orientation Conjecture** (F. Jaeger, 1988, *Nowhere-zero flow problems*,
in *Selected Topics in Graph Theory 3*, Academic Press): for a parameter `p : ℕ`, every finite
`(4 * p + 1)`-regular, `(4 * p)`-edge-connected simple graph admits a modulo-`(2 * p + 1)`
orientation. Note that `p = 1` recovers `TutteThreeFlowConjectureRegular`, `p = 2` (the
`9`-regular modulo-`5` case) remains open, and `p ≥ 3` was disproved by Han–Li–Wu–Zhang (2018). -/
def JaegerModuloOrientationConjecture (p : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree (4 * p + 1) → G.IsEdgeConnected (4 * p) →
      G.HasModuloOrientation (2 * p + 1)

/-- Definitional unfolding of `SimpleGraph.JaegerModuloOrientationConjecture`. -/
lemma jaegerModuloOrientationConjecture_def (p : ℕ) :
    JaegerModuloOrientationConjecture p =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree (4 * p + 1) → G.IsEdgeConnected (4 * p) →
          G.HasModuloOrientation (2 * p + 1) := rfl

/-- Characterization of `SimpleGraph.JaegerModuloOrientationConjecture`. -/
@[grind =]
theorem jaegerModuloOrientationConjecture_iff (p : ℕ) :
    JaegerModuloOrientationConjecture p ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.IsRegularOfDegree (4 * p + 1) → G.IsEdgeConnected (4 * p) →
          G.HasModuloOrientation (2 * p + 1) := Iff.rfl

/-- `JaegerModuloOrientationConjecture 1` coincides definitionally with
`TutteThreeFlowConjectureRegular`. -/
theorem jaegerModuloOrientationConjecture_one_iff :
    JaegerModuloOrientationConjecture 1 ↔ TutteThreeFlowConjectureRegular := Iff.rfl

/-- `TutteThreeFlowConjecture` implies `TutteThreeFlowConjectureRegular`. -/
theorem tutteThreeFlowConjectureRegular_of_tutteThreeFlowConjecture
    (h : TutteThreeFlowConjecture) : TutteThreeFlowConjectureRegular := by
  intro n G _ _ hconn
  exact (hasNowhereZeroIntKFlow_three_iff_hasModuloOrientation_three G).mp (h n G hconn)

end NowhereZeroFlowsAndConjectures

/-! ### 3. Half-Edge Orientations of Pairings and Exact Bijection on Simple Pairings -/

section PairingOrientations

variable {V : Type*} {d : V → ℕ}

/-- A half-edge orientation `dir : HalfEdge d → Bool` of a permutation `σ : Equiv.Perm (HalfEdge d)`
assigns opposite directions to paired half-edges: `dir (σ x) = !dir x` for every `x`. Under this
convention `dir x = true` designates an in-point (head) and `dir x = false` an out-point (tail). -/
def IsPairingOrientation (σ : Equiv.Perm (HalfEdge d)) (dir : HalfEdge d → Bool) : Prop :=
  ∀ x : HalfEdge d, dir (σ x) = !dir x

/-- Definitional unfolding of `SimpleGraph.IsPairingOrientation`. -/
lemma isPairingOrientation_def (σ : Equiv.Perm (HalfEdge d)) (dir : HalfEdge d → Bool) :
    IsPairingOrientation σ dir = ∀ x : HalfEdge d, dir (σ x) = !dir x := rfl

/-- Characterization of `SimpleGraph.IsPairingOrientation`. -/
@[grind =]
theorem isPairingOrientation_iff {σ : Equiv.Perm (HalfEdge d)} {dir : HalfEdge d → Bool} :
    IsPairingOrientation σ dir ↔ ∀ x : HalfEdge d, dir (σ x) = !dir x := Iff.rfl

/-- The in-degree of vertex `v` induced by a half-edge orientation `dir : HalfEdge d → Bool`,
counting half-edges `⟨v, j⟩` labelled `true` (in-points). -/
def pairingInDegree (dir : HalfEdge d → Bool) (v : V) : ℕ :=
  #{j : Fin (d v) | dir ⟨v, j⟩ = true}

/-- Definitional unfolding of `SimpleGraph.pairingInDegree`. -/
lemma pairingInDegree_def (dir : HalfEdge d → Bool) (v : V) :
    pairingInDegree dir v = #{j : Fin (d v) | dir ⟨v, j⟩ = true} := rfl

/-- The number of in-points at `v` is at most `d v`. -/
theorem pairingInDegree_le (dir : HalfEdge d → Bool) (v : V) :
    pairingInDegree dir v ≤ d v := by
  rw [pairingInDegree_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A half-edge orientation `dir` of `σ` is a modulo-`k` pairing orientation if `dir` is a pairing
orientation of `σ` and every vertex `v` satisfies
`pairingInDegree dir v ≡ d v - pairingInDegree dir v [MOD k]`. -/
def IsModuloPairingOrientation (k : ℕ) (σ : Equiv.Perm (HalfEdge d))
    (dir : HalfEdge d → Bool) : Prop :=
  IsPairingOrientation σ dir ∧
    ∀ v : V, pairingInDegree dir v ≡ d v - pairingInDegree dir v [MOD k]

/-- Definitional unfolding of `SimpleGraph.IsModuloPairingOrientation`. -/
lemma isModuloPairingOrientation_def (k : ℕ) (σ : Equiv.Perm (HalfEdge d))
    (dir : HalfEdge d → Bool) :
    IsModuloPairingOrientation k σ dir =
      (IsPairingOrientation σ dir ∧
        ∀ v : V, pairingInDegree dir v ≡ d v - pairingInDegree dir v [MOD k]) := rfl

/-- Characterization of `SimpleGraph.IsModuloPairingOrientation`. -/
@[grind =]
theorem isModuloPairingOrientation_iff {k : ℕ} {σ : Equiv.Perm (HalfEdge d)}
    {dir : HalfEdge d → Bool} :
    IsModuloPairingOrientation k σ dir ↔
      IsPairingOrientation σ dir ∧
        ∀ v : V, pairingInDegree dir v ≡ d v - pairingInDegree dir v [MOD k] := Iff.rfl

/-- **Exact equivalence on simple pairings**: for any simple pairing `σ : Equiv.Perm (HalfEdge d)`,
half-edge orientations of `σ` are in canonical bijection with digraph orientations of
`pairingToSimpleGraph σ`. -/
noncomputable def pairingOrientationEquivDigraphOrientation {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) :
    {dir : HalfEdge d → Bool // IsPairingOrientation σ dir} ≃
      {D : Digraph V // D.IsOrientationOf (pairingToSimpleGraph σ)} := by
  classical
  refine
    { toFun := fun dir ↦ ⟨⟨fun u v ↦ ∃ i : Fin (d u), (σ ⟨u, i⟩).1 = v ∧ dir.val ⟨u, i⟩ = false⟩,
        by
          refine ⟨?_, ?_⟩
          · rintro u v ⟨i, hiu, hdi⟩ ⟨j, hjv, hdj⟩
            have h1 : σ ⟨v, j⟩ = ⟨u, i⟩ := hσ.eq_of_fst_eq hjv (by
              rw [hσ.isPairing.apply_apply]
              exact hiu.symm)
            have hdir' := dir.property ⟨v, j⟩
            rw [h1, hdi, hdj] at hdir'
            exact Bool.noConfusion hdir'
          · ext u v
            simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, hσ.pairingToSimpleGraph_adj]
            constructor
            · rintro ⟨_, ⟨i, hiu, _⟩ | ⟨j, hjv, _⟩⟩
              · exact ⟨i, hiu⟩
              · refine ⟨hjv ▸ (σ ⟨v, j⟩).2, ?_⟩
                have hsig : (⟨u, hjv ▸ (σ ⟨v, j⟩).2⟩ : HalfEdge d) = σ ⟨v, j⟩ := by
                  cases hjv; rfl
                rw [hsig, hσ.isPairing.apply_apply]
            · rintro ⟨i, hiu⟩
              refine ⟨fun huv ↦ hσ.fst_apply_ne ⟨u, i⟩ (hiu.trans huv.symm), ?_⟩
              cases hbi : dir.val ⟨u, i⟩ with
              | false => exact Or.inl ⟨i, hiu, hbi⟩
              | true =>
                right
                refine ⟨hiu ▸ (σ ⟨u, i⟩).2, ?_, ?_⟩
                · have hsig : (⟨v, hiu ▸ (σ ⟨u, i⟩).2⟩ : HalfEdge d) = σ ⟨u, i⟩ := by
                    cases hiu; rfl
                  rw [hsig, hσ.isPairing.apply_apply]
                · have hsig : (⟨v, hiu ▸ (σ ⟨u, i⟩).2⟩ : HalfEdge d) = σ ⟨u, i⟩ := by
                    cases hiu; rfl
                  rw [hsig, dir.property ⟨u, i⟩, hbi]
                  rfl⟩
      invFun := fun D ↦ ⟨fun x ↦ decide (D.val.Adj (σ x).1 x.1), by
        intro x
        simp only [hσ.isPairing.apply_apply]
        have hadj : (pairingToSimpleGraph σ).Adj x.1 (σ x).1 :=
          hσ.pairingToSimpleGraph_adj.mpr ⟨x.2, rfl⟩
        rcases D.property.adj_or_adj_of_adj hadj with h1 | h2
        · have hn2 : ¬ D.val.Adj (σ x).1 x.1 := D.property.isOriented.not_adj_symm h1
          simp [h1, hn2]
        · have hn1 : ¬ D.val.Adj x.1 (σ x).1 := D.property.isOriented.not_adj_symm h2
          simp [h2, hn1]⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨dir, hdir⟩
    refine Subtype.ext <| funext fun x ↦ ?_
    dsimp only
    cases hx : dir x with
    | true =>
      simp only [decide_eq_true_iff]
      refine ⟨(σ x).2, ?_, ?_⟩
      · have hsig : (⟨(σ x).1, (σ x).2⟩ : HalfEdge d) = σ x := rfl
        rw [hsig, hσ.isPairing.apply_apply]
      · have hsig : (⟨(σ x).1, (σ x).2⟩ : HalfEdge d) = σ x := rfl
        rw [hsig, hdir x, hx]
        rfl
    | false =>
      simp only [decide_eq_false_iff_not]
      rintro ⟨j, hj, hdj⟩
      have hEq : σ ⟨(σ x).1, j⟩ = x :=
        hσ.eq_of_fst_eq hj (by rw [hσ.isPairing.apply_apply])
      have h1 := hdir ⟨(σ x).1, j⟩
      rw [hEq, hx, hdj] at h1
      exact Bool.noConfusion h1
  · rintro ⟨D, hD⟩
    refine Subtype.ext <| ?_
    ext u v
    dsimp only
    constructor
    · rintro ⟨i, hiu, hdec⟩
      rw [decide_eq_false_iff_not, hiu] at hdec
      have hadj : (pairingToSimpleGraph σ).Adj u v := hσ.pairingToSimpleGraph_adj.mpr ⟨i, hiu⟩
      exact (hD.adj_or_adj_of_adj hadj).resolve_right hdec
    · intro huv
      obtain ⟨i, hiu⟩ := hσ.pairingToSimpleGraph_adj.mp (hD.adj_of_adj huv)
      refine ⟨i, hiu, ?_⟩
      rw [decide_eq_false_iff_not, hiu]
      exact hD.isOriented.not_adj_symm huv

/-- Adjacency characterization for `pairingOrientationEquivDigraphOrientation`. -/
@[simp, grind =]
theorem pairingOrientationEquivDigraphOrientation_adj {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) (dir : {dir : HalfEdge d → Bool // IsPairingOrientation σ dir})
    (u v : V) :
    (pairingOrientationEquivDigraphOrientation hσ dir).val.Adj u v ↔
      ∃ i : Fin (d u), (σ ⟨u, i⟩).1 = v ∧ dir.val ⟨u, i⟩ = false := by
  classical
  simp [pairingOrientationEquivDigraphOrientation]

/-- Evaluation of `(pairingOrientationEquivDigraphOrientation hσ).symm`. -/
@[simp]
theorem pairingOrientationEquivDigraphOrientation_symm_apply {σ : Equiv.Perm (HalfEdge d)}
    (hσ : IsSimplePairing σ) (D : {D : Digraph V // D.IsOrientationOf (pairingToSimpleGraph σ)})
    (x : HalfEdge d) :
    ((pairingOrientationEquivDigraphOrientation hσ).symm D).val x = true ↔
      D.val.Adj (σ x).1 x.1 := by
  classical
  simp [pairingOrientationEquivDigraphOrientation]

/-- On a simple pairing `σ`, `pairingOrientationEquivDigraphOrientation` preserves vertex
in-degrees: the digraph in-degree of `v` equals `pairingInDegree dir v`. -/
@[simp, grind =]
theorem inDegree_pairingOrientationEquivDigraphOrientation [Fintype V]
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ)
    (dir : {dir : HalfEdge d → Bool // IsPairingOrientation σ dir}) (v : V) :
    (pairingOrientationEquivDigraphOrientation hσ dir).val.inDegree v =
      pairingInDegree dir.val v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, pairingInDegree_def]
  refine (Finset.card_bij (fun j _ ↦ (σ ⟨v, j⟩).1) ?_ ?_ ?_).symm
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      pairingOrientationEquivDigraphOrientation_adj] at hj ⊢
    refine ⟨(σ ⟨v, j⟩).2, ?_, ?_⟩
    · have hsig : (⟨(σ ⟨v, j⟩).1, (σ ⟨v, j⟩).2⟩ : HalfEdge d) = σ ⟨v, j⟩ := rfl
      rw [hsig, hσ.isPairing.apply_apply]
    · have hsig : (⟨(σ ⟨v, j⟩).1, (σ ⟨v, j⟩).2⟩ : HalfEdge d) = σ ⟨v, j⟩ := rfl
      rw [hsig, dir.property ⟨v, j⟩, hj]
      rfl
  · intro j₁ _ j₂ _ heq
    exact hσ.fst_apply_inj v heq
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      pairingOrientationEquivDigraphOrientation_adj] at hu
    rcases hu with ⟨i, hiu, hdi⟩
    refine ⟨hiu ▸ (σ ⟨u, i⟩).2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsig : (⟨v, hiu ▸ (σ ⟨u, i⟩).2⟩ : HalfEdge d) = σ ⟨u, i⟩ := by cases hiu; rfl
      rw [hsig, dir.property ⟨u, i⟩, hdi]
      rfl
    · have hsig : (⟨v, hiu ▸ (σ ⟨u, i⟩).2⟩ : HalfEdge d) = σ ⟨u, i⟩ := by cases hiu; rfl
      rw [hsig, hσ.isPairing.apply_apply]

/-- On a simple pairing `σ`, the digraph orientation corresponding to `dir` is a modulo-`k`
orientation of `pairingToSimpleGraph σ` if and only if `dir` is a modulo-`k` pairing
orientation of `σ`. -/
theorem isModuloOrientation_pairingOrientationEquivDigraphOrientation_iff [Fintype V]
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ) (k : ℕ)
    (dir : {dir : HalfEdge d → Bool // IsPairingOrientation σ dir}) :
    (pairingToSimpleGraph σ).IsModuloOrientation k
        (pairingOrientationEquivDigraphOrientation hσ dir).val ↔
      IsModuloPairingOrientation k σ dir.val := by
  classical
  let D := pairingOrientationEquivDigraphOrientation hσ dir
  rw [isModuloOrientation_iff, isModuloPairingOrientation_iff, and_iff_right D.property,
    and_iff_right dir.property]
  refine forall_congr' fun v ↦ ?_
  have hin : D.val.inDegree v = pairingInDegree dir.val v :=
    inDegree_pairingOrientationEquivDigraphOrientation hσ dir v
  have hdeg : (pairingToSimpleGraph σ).degree v = d v := hσ.degree_pairingToSimpleGraph v
  have hsum : D.val.inDegree v + D.val.outDegree v = d v :=
    (inDegree_add_outDegree_eq_degree D.property v).trans hdeg
  have hout : D.val.outDegree v = d v - pairingInDegree dir.val v := by omega
  rw [hin, hout]

/-- **Modulo-orientation equivalence on simple pairings**: when `σ` is a simple pairing, `σ`
admits a modulo-`k` pairing orientation if and only if `pairingToSimpleGraph σ` admits a
modulo-`k` orientation. -/
theorem exists_isModuloPairingOrientation_iff_hasModuloOrientation [Fintype V]
    {σ : Equiv.Perm (HalfEdge d)} (hσ : IsSimplePairing σ) (k : ℕ) :
    (∃ dir : HalfEdge d → Bool, IsModuloPairingOrientation k σ dir) ↔
      (pairingToSimpleGraph σ).HasModuloOrientation k := by
  constructor
  · rintro ⟨dir, hdir⟩
    refine ⟨(pairingOrientationEquivDigraphOrientation hσ ⟨dir, hdir.1⟩).val, ?_⟩
    exact (isModuloOrientation_pairingOrientationEquivDigraphOrientation_iff hσ k
      ⟨dir, hdir.1⟩).mpr hdir
  · rintro ⟨D, hD⟩
    let dir := (pairingOrientationEquivDigraphOrientation hσ).symm ⟨D, hD.1⟩
    refine ⟨dir.val, ?_⟩
    rw [← isModuloOrientation_pairingOrientationEquivDigraphOrientation_iff hσ k dir]
    have hback : (pairingOrientationEquivDigraphOrientation hσ dir).val = D :=
      congrArg Subtype.val
        ((pairingOrientationEquivDigraphOrientation hσ).apply_symm_apply ⟨D, hD.1⟩)
    rwa [hback]

end PairingOrientations

/-! ### 4. Configuration-Model-to-Simple-Graph Transfer Theorems -/

section ConfigTransfer

/-- **General Bollobás–Wormald transfer theorem**: along a filter `l` of finite degree sequences
`d i : V i → ℕ` with eventually even total degree, suppose a pairing property `Q i` agrees with a
graph property `P i` on simple pairings, simplicity probability is eventually bounded below by
some constant `c > 0`, and `Q i` holds asymptotically almost surely under `configPairingMeasure`.
Then `P i` holds asymptotically almost surely under `uniformPrescribedDegreeMeasure`. -/
theorem tendsto_uniformPrescribedDegreeMeasure_of_configPairingMeasure
    {ι : Type*} {l : Filter ι}
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (d : ∀ i, V i → ℕ)
    [∀ i, MeasurableSpace (Equiv.Perm (HalfEdge (d i)))]
    [∀ i, MeasurableSingletonClass (Equiv.Perm (HalfEdge (d i)))]
    (P : ∀ i, SimpleGraph (V i) → Prop)
    (Q : ∀ i, Equiv.Perm (HalfEdge (d i)) → Prop)
    (heven : ∀ᶠ i in l, Even (∑ v : V i, d i v))
    (hagree : ∀ i σ, IsSimplePairing σ → (Q i σ ↔ P i (pairingToSimpleGraph σ)))
    (hc : ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in l, c ≤ (configPairingMeasure (d i)).real {σ | IsSimplePairing σ})
    (hQ : Tendsto (fun i ↦ (configPairingMeasure (d i)).real {σ | Q i σ}) l (𝓝 1)) :
    Tendsto (fun i ↦ (uniformPrescribedDegreeMeasure (d i)).real {G | P i G}) l (𝓝 1) := by
  rcases hc with ⟨c, hcpos, hclow⟩
  have hcomp_bound : ∀ᶠ i in l,
      1 - (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) / c ≤
        (uniformPrescribedDegreeMeasure (d i)).real {G | P i G} ∧
      (uniformPrescribedDegreeMeasure (d i)).real {G | P i G} ≤ 1 := by
    filter_upwards [heven, hclow] with i hi_even hi_c
    have _ : IsProbabilityMeasure (configPairingMeasure (d i)) :=
      isProbabilityMeasure_configPairingMeasure hi_even
    have hs_pos : 0 < (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} :=
      hcpos.trans_le hi_c
    have hs_ne0 : configPairingMeasure (d i) {σ | IsSimplePairing σ} ≠ 0 := fun h0 ↦ by
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at hs_pos
      exact lt_irrefl 0 hs_pos
    have _ : IsProbabilityMeasure
        ((configPairingMeasure (d i))[|{σ | IsSimplePairing σ}]) :=
      cond_isProbabilityMeasure hs_ne0
    have hmap := map_cond_isSimplePairing_configPairingMeasure (d i)
    have hmeas_map : Measurable (pairingToSimpleGraph (d := d i)) :=
      measurable_of_finite _
    have hmeasP : MeasurableSet {G : SimpleGraph (V i) | P i G} :=
      (Set.toFinite _).measurableSet
    have hmeasP_compl : MeasurableSet ({G : SimpleGraph (V i) | P i G}ᶜ) :=
      hmeasP.compl
    have hmeasS : MeasurableSet {σ : Equiv.Perm (HalfEdge (d i)) | IsSimplePairing σ} :=
      (Set.toFinite _).measurableSet
    have hmeasQ : MeasurableSet {σ : Equiv.Perm (HalfEdge (d i)) | Q i σ} :=
      (Set.toFinite _).measurableSet
    have _ : IsProbabilityMeasure (uniformPrescribedDegreeMeasure (d i)) := by
      rw [← hmap]
      exact (Measure.isProbabilityMeasure_map_iff hmeas_map.aemeasurable).mpr inferInstance
    have hP_le_one : (uniformPrescribedDegreeMeasure (d i)).real {G | P i G} ≤ 1 := by
      simp
    have hQ_le_one : (configPairingMeasure (d i)).real {σ | Q i σ} ≤ 1 := by
      simp
    have hcompl_eq :
        (uniformPrescribedDegreeMeasure (d i)).real ({G | P i G}ᶜ) =
          1 - (uniformPrescribedDegreeMeasure (d i)).real {G | P i G} :=
      probReal_compl_eq_one_sub hmeasP
    have hcompl_push :
        (uniformPrescribedDegreeMeasure (d i)).real ({G | P i G}ᶜ) =
          (configPairingMeasure (d i)).real
            ({σ | IsSimplePairing σ} ∩ pairingToSimpleGraph ⁻¹' ({G | P i G}ᶜ)) /
          (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} := by
      rw [← hmap, Measure.real_def, Measure.map_apply hmeas_map hmeasP_compl,
        cond_apply hmeasS, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real_def, ← Measure.real_def, div_eq_inv_mul]
    have hsub :
        {σ : Equiv.Perm (HalfEdge (d i)) | IsSimplePairing σ} ∩
          pairingToSimpleGraph ⁻¹' ({G | P i G}ᶜ) ⊆ ({σ | Q i σ}ᶜ) := by
      rintro σ ⟨hsimp, hnotP⟩ hQσ
      exact hnotP ((hagree i σ hsimp).mp hQσ)
    have hnum_le :
        (configPairingMeasure (d i)).real
            ({σ | IsSimplePairing σ} ∩ pairingToSimpleGraph ⁻¹' ({G | P i G}ᶜ)) ≤
          1 - (configPairingMeasure (d i)).real {σ | Q i σ} := by
      rw [← probReal_compl_eq_one_sub hmeasQ]
      exact measureReal_mono hsub
    have hcompl_le :
        (uniformPrescribedDegreeMeasure (d i)).real ({G | P i G}ᶜ) ≤
          (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) / c := by
      rw [hcompl_push]
      calc (configPairingMeasure (d i)).real
              ({σ | IsSimplePairing σ} ∩ pairingToSimpleGraph ⁻¹' ({G | P i G}ᶜ)) /
            (configPairingMeasure (d i)).real {σ | IsSimplePairing σ}
          ≤ (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) /
              (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} :=
            div_le_div_of_nonneg_right hnum_le hs_pos.le
        _ ≤ (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) / c :=
            div_le_div_of_nonneg_left (sub_nonneg.mpr hQ_le_one) hcpos hi_c
    exact ⟨by linarith, hP_le_one⟩
  have hlo : Tendsto (fun i ↦ 1 - (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) / c)
      l (𝓝 1) := by
    have h1 : Tendsto (fun i ↦ 1 - (configPairingMeasure (d i)).real {σ | Q i σ}) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hQ
    have h2 : Tendsto (fun i ↦ (1 - (configPairingMeasure (d i)).real {σ | Q i σ}) / c)
        l (𝓝 0) := by
      simpa using h1.div_const c
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hcomp_bound.mono fun _ h ↦ h.1) (hcomp_bound.mono fun _ h ↦ h.2)

/-- For a constant degree sequence `Function.const (Fin n) d` with `1 ≤ n` and `1 ≤ d`, the
McKay–Wormald parameter equals `(d - 1) / 2`. -/
private lemma configLambda_const_fin {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    configLambda (Function.const (Fin n) d) = ((d - 1 : ℕ) : ℝ) / 2 := by
  rw [configLambda_def, degFactorialTwo_def]
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hnR, hdR]

/-- **Bollobás–Wormald transfer for constant `d`-regular graphs**: for any fixed `d ≥ 1` and any
filter `l` on `ℕ` tending to `∞` along which `n * d` is eventually even, if a pairing property
`Q n` agrees with a graph property `P n` on simple pairings and holds asymptotically almost surely
under `configPairingMeasure (Function.const (Fin n) d)`, then `P n` holds asymptotically almost
surely under `uniformPrescribedDegreeMeasure (Function.const (Fin n) d)`. The uniform positive
lower bound on simplicity probability is supplied automatically from
`configPairingMeasure_real_isSimplePairing_bounds`. -/
theorem tendsto_uniformRegularMeasure_of_configPairingMeasure
    {l : Filter ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hl : l ≤ atTop)
    [∀ n, MeasurableSpace (Equiv.Perm (HalfEdge (Function.const (Fin n) d)))]
    [∀ n, MeasurableSingletonClass (Equiv.Perm (HalfEdge (Function.const (Fin n) d)))]
    (P : ∀ n, SimpleGraph (Fin n) → Prop)
    (Q : ∀ n, Equiv.Perm (HalfEdge (Function.const (Fin n) d)) → Prop)
    (heven : ∀ᶠ n in l, Even (n * d))
    (hagree : ∀ n σ, IsSimplePairing σ → (Q n σ ↔ P n (pairingToSimpleGraph σ)))
    (hQ : Tendsto (fun n ↦
      (configPairingMeasure (Function.const (Fin n) d)).real {σ | Q n σ}) l (𝓝 1)) :
    Tendsto (fun n ↦
      (uniformPrescribedDegreeMeasure (Function.const (Fin n) d)).real {G | P n G}) l (𝓝 1) := by
  have heven_sum : ∀ᶠ n in l, Even (∑ v : Fin n, Function.const (Fin n) d v) := by
    filter_upwards [heven] with n hn
    simpa [Function.const_apply, Finset.sum_const, smul_eq_mul] using hn
  let lam : ℝ := ((d - 1 : ℕ) : ℝ) / 2
  let c : ℝ := Real.exp (-lam - lam ^ 2 - 1)
  have hcpos : 0 < c := Real.exp_pos _
  have hlarge : ∀ᶠ n in l, max 1 (10000 * d ^ 3) ≤ n :=
    hl (eventually_ge_atTop (max 1 (10000 * d ^ 3)))
  have hclow : ∀ᶠ n in l,
      c ≤ (configPairingMeasure (Function.const (Fin n) d)).real {σ | IsSimplePairing σ} := by
    filter_upwards [heven_sum, hlarge] with n hn_even hn_big
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_big
    have hn_bound : 10000 * d ^ 3 ≤ n := (le_max_right _ _).trans hn_big
    have hsup : Finset.univ.sup (Function.const (Fin n) d) = d := by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
      exact Finset.sup_const hne d
    have hsum : ∑ v : Fin n, Function.const (Fin n) d v = n * d := by simp
    have hL : 10000 * (Finset.univ.sup (Function.const (Fin n) d)) ^ 4 ≤
        ∑ v : Fin n, Function.const (Fin n) d v := by
      rw [hsup, hsum]
      calc 10000 * d ^ 4 = (10000 * d ^ 3) * d := by ring
        _ ≤ n * d := Nat.mul_le_mul_right d hn_bound
    have hbd :=
      (configPairingMeasure_real_isSimplePairing_bounds (Function.const (Fin n) d) hn_even hL).1
    refine le_trans ?_ hbd
    apply Real.exp_le_exp.mpr
    rw [configLambda_const_fin hn1 hd, hsup, hsum]
    have hpos_nd : (0 : ℝ) < ((n * d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hdiv_le : 1200 * (d : ℝ) ^ 4 / ((n * d : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hpos_nd]
      have hL_R : (10000 : ℝ) * (d : ℝ) ^ 4 ≤ ((n * d : ℕ) : ℝ) := by
        exact_mod_cast (by rw [hsup, hsum] at hL; exact hL : 10000 * d ^ 4 ≤ n * d)
      have hd4_nn : (0 : ℝ) ≤ (d : ℝ) ^ 4 := by positivity
      linarith
    change -lam - lam ^ 2 - 1 ≤ -lam - lam ^ 2 - 1200 * (d : ℝ) ^ 4 / ((n * d : ℕ) : ℝ)
    linarith
  exact tendsto_uniformPrescribedDegreeMeasure_of_configPairingMeasure
    (fun n ↦ Fin n) (fun n ↦ Function.const (Fin n) d) P Q heven_sum hagree ⟨c, hcpos, hclow⟩ hQ

/-- **Conditional transfer onto an asymptotically almost sure event**: along a filter `l` of
probability spaces `(Ω i, μ i)`, if both `μ i (P i) → 1` and `μ i (E i) → 1`, then the
conditional probabilities `(μ i [| E i]) (P i)` converge to `1`. In particular, this transfers
asymptotically almost sure properties of uniform regular graphs onto `k`-edge-connected regular
graphs once `k`-edge-connectivity holds asymptotically almost surely. -/
theorem tendsto_cond_measure_real_of_tendsto_one
    {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i))
    (E P : ∀ i, Set (Ω i))
    (hprob : ∀ᶠ i in l, IsProbabilityMeasure (μ i))
    (hEm : ∀ i, MeasurableSet (E i))
    (hPm : ∀ i, MeasurableSet (P i))
    (hE : Tendsto (fun i ↦ (μ i).real (E i)) l (𝓝 1))
    (hP : Tendsto (fun i ↦ (μ i).real (P i)) l (𝓝 1)) :
    Tendsto (fun i ↦ ((μ i)[|E i]).real (P i)) l (𝓝 1) := by
  have hEhalf : ∀ᶠ i in l, (1 / 2 : ℝ) < (μ i).real (E i) :=
    hE.eventually (lt_mem_nhds (by norm_num))
  have hbounds : ∀ᶠ i in l,
      ((μ i).real (E i) + (μ i).real (P i) - 1) / (μ i).real (E i) ≤
        ((μ i)[|E i]).real (P i) ∧
      ((μ i)[|E i]).real (P i) ≤ 1 := by
    filter_upwards [hprob, hEhalf] with i hi_prob hi_half
    have hEpos : 0 < (μ i).real (E i) := by linarith
    have hEne0 : μ i (E i) ≠ 0 := fun h0 ↦ by
      rw [Measure.real_def, h0, ENNReal.toReal_zero] at hEpos
      exact lt_irrefl 0 hEpos
    have _ : IsProbabilityMeasure ((μ i)[|E i]) := cond_isProbabilityMeasure hEne0
    have hcond_eq : ((μ i)[|E i]).real (P i) =
        (μ i).real (E i ∩ P i) / (μ i).real (E i) := by
      rw [Measure.real_def, cond_apply (hEm i), ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← Measure.real_def, ← Measure.real_def, div_eq_inv_mul]
    have hinter_ge : (μ i).real (E i) + (μ i).real (P i) - 1 ≤ (μ i).real (E i ∩ P i) := by
      have hunion := measureReal_union_add_inter (μ := μ i) (s := E i) (hPm i)
      have hunion_le : (μ i).real (E i ∪ P i) ≤ 1 := by simp
      linarith
    have hcond_le_one : ((μ i)[|E i]).real (P i) ≤ 1 := by simp
    refine ⟨?_, hcond_le_one⟩
    rw [hcond_eq]
    exact div_le_div_of_nonneg_right hinter_ge hEpos.le
  have hlo : Tendsto (fun i ↦ ((μ i).real (E i) + (μ i).real (P i) - 1) / (μ i).real (E i))
      l (𝓝 1) := by
    have hnum : Tendsto (fun i ↦ (μ i).real (E i) + (μ i).real (P i) - 1) l (𝓝 1) := by
      simpa using (hE.add hP).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [Pi.div_def] using hnum.div hE one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end ConfigTransfer

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Complete bipartite graph `K_{9, 9}` on `Bool × Fin 9`: two vertices are adjacent iff they lie
on opposite sides of the bipartition. -/
private def completeBipartiteNine : SimpleGraph (Bool × Fin 9) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h rfl⟩

private instance instDecidableRelCompleteBipartiteNine :
    DecidableRel completeBipartiteNine.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

private lemma completeBipartiteNine_isRegular :
    completeBipartiteNine.IsRegularOfDegree 9 := by
  intro ⟨b, i⟩
  rw [← card_neighborFinset_eq_degree]
  have hnb : completeBipartiteNine.neighborFinset (b, i) =
      Finset.univ.map ⟨fun j : Fin 9 ↦ (!b, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨c, j⟩
    rw [mem_neighborFinset]
    change b ≠ c ↔ _
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    cases b <;> cases c <;> simp
  rw [hnb, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `K_{9, 9}` is `9`-edge-connected. -/
private lemma completeBipartiteNine_isEdgeConnected_nine :
    completeBipartiteNine.IsEdgeConnected 9 := by
  classical
  rw [isEdgeConnected_iff]
  intro s hs u v
  have hs_fin : s.Finite := Set.toFinite s
  let S : Finset (Sym2 (Bool × Fin 9)) := hs_fin.toFinset
  have hScard : #S < 9 := by
    have h1 : (#S : ℕ∞) = s.encard := by
      rw [← hs_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    rw [← h1] at hs
    exact Nat.cast_lt.mp hs
  have hnot_mem : ∀ e, e ∈ S ↔ e ∈ s := fun e ↦ hs_fin.mem_toFinset
  let G' := completeBipartiteNine.deleteEdges s
  by_contra hnot_reach
  let C : Finset (Bool × Fin 9) := Finset.univ.filter fun w ↦ G'.Reachable u w
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hvC : v ∉ C := fun hv ↦ hnot_reach (Finset.mem_filter.mp hv).2
  let a : ℕ := #(C.filter fun w ↦ w.1 = false)
  let b : ℕ := #(C.filter fun w ↦ w.1 = true)
  have hcard_side (c : Bool) : #(Finset.univ.filter fun w : Bool × Fin 9 ↦ w.1 = c) = 9 := by
    have hbij : #(Finset.univ.filter fun w : Bool × Fin 9 ↦ w.1 = c) =
        #(Finset.univ : Finset (Fin 9)) :=
      Finset.card_bij (fun w _ ↦ w.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨b₁, i₁⟩ h1 ⟨b₂, i₂⟩ h2 hi ↦ Prod.ext
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hi)
        (fun i _ ↦ ⟨(c, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have ha_le : a ≤ 9 := by
    calc a ≤ #(Finset.univ.filter fun w : Bool × Fin 9 ↦ w.1 = false) :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 9 := hcard_side false
  have hb_le : b ≤ 9 := by
    calc b ≤ #(Finset.univ.filter fun w : Bool × Fin 9 ↦ w.1 = true) :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ = 9 := hcard_side true
  have hC_card : #C = a + b := by
    have hdisj : Disjoint (C.filter fun w ↦ w.1 = false) (C.filter fun w ↦ w.1 = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by rw [h1] at h2; exact Bool.noConfusion h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext w
    simp only [Finset.mem_union, Finset.mem_filter]
    cases hw : w.1 <;> simp
  have hC_pos : 1 ≤ a + b := by
    rw [← hC_card]; exact Finset.card_pos.mpr ⟨u, huC⟩
  have hC_lt : a + b < 18 := by
    rw [← hC_card]
    have hlt : #C < #(Finset.univ : Finset (Bool × Fin 9)) :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ hvC (huniv ▸ Finset.mem_univ v))
    simpa [Fintype.card_prod] using hlt
  let X₁ := (C.filter fun w ↦ w.1 = false) ×ˢ
    ((Finset.univ \ C).filter fun w ↦ w.1 = true)
  let X₂ := (C.filter fun w ↦ w.1 = true) ×ˢ
    ((Finset.univ \ C).filter fun w ↦ w.1 = false)
  have hdisjX : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2
    rw [h1] at h2; exact Bool.noConfusion h2
  have hmaps : ∀ p ∈ X₁ ∪ X₂, s(p.1, p.2) ∈ S := by
    intro ⟨x, y⟩ hp
    rw [hnot_mem]
    have ⟨hxC, hyC, hne⟩ : x ∈ C ∧ y ∉ C ∧ x.1 ≠ y.1 := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · rcases Finset.mem_product.mp h1 with ⟨hx, hy⟩
        exact ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2,
          by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; decide⟩
      · rcases Finset.mem_product.mp h2 with ⟨hx, hy⟩
        exact ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2,
          by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]; decide⟩
    by_contra hns
    have hadj : G'.Adj x y := deleteEdges_adj.mpr ⟨hne, hns⟩
    exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      (Finset.mem_filter.mp hxC).2.trans hadj.reachable⟩)
  have hinj : Set.InjOn (fun p : (Bool × Fin 9) × (Bool × Fin 9) ↦ s(p.1, p.2))
      (X₁ ∪ X₂ : Finset _) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    have hx1C : x₁ ∈ C := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₁) with h | h <;>
        exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
    have hy1C : y₁ ∉ C := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₁) with h | h <;>
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1).2
    have hx2C : x₂ ∈ C := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₂) with h | h <;>
        exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx2C hy1C
  have hcut_le : #(X₁ ∪ X₂) ≤ #S :=
    Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2))
      (fun p hp ↦ hmaps p (Finset.mem_coe.mp hp)) hinj
  have hcompl_side (c : Bool) :
      #((Finset.univ \ C).filter fun w : Bool × Fin 9 ↦ w.1 = c) =
        9 - #(C.filter fun w ↦ w.1 = c) := by
    have hdisj : Disjoint (C.filter fun w ↦ w.1 = c)
        ((Finset.univ \ C).filter fun w ↦ w.1 = c) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw2).1).2 (Finset.mem_filter.mp hw1).1
    have hun : (C.filter fun w ↦ w.1 = c) ∪ ((Finset.univ \ C).filter fun w ↦ w.1 = c) =
        Finset.univ.filter fun w : Bool × Fin 9 ↦ w.1 = c := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    have := Finset.card_union_of_disjoint hdisj
    rw [hun, hcard_side c] at this
    omega
  have hcut_eq : #(X₁ ∪ X₂) = a * (9 - b) + b * (9 - a) := by
    rw [Finset.card_union_of_disjoint hdisjX, Finset.card_product, Finset.card_product,
      hcompl_side true, hcompl_side false]
  have hcut_ge9 : 9 ≤ a * (9 - b) + b * (9 - a) := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · rw [ha0]; have : 1 ≤ b := by omega
      nlinarith
    · rcases eq_or_lt_of_le ha_le with ha9 | ha_lt
      · rw [ha9]; have : 1 ≤ 9 - b := by omega
        nlinarith
      · rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
        · rw [hb0]; nlinarith
        · rcases eq_or_lt_of_le hb_le with hb9 | hb_lt
          · rw [hb9]; have : 1 ≤ 9 - a := by omega
            nlinarith
          · have h1 : 1 ≤ 9 - b := by omega
            have h2 : 1 ≤ 9 - a := by omega
            by_cases hab : a + b ≤ 9
            · have : 1 * (9 - b) ≤ a * (9 - b) := Nat.mul_le_mul_right _ ha_pos
              have : 1 * (9 - a) ≤ b * (9 - a) := Nat.mul_le_mul_right _ hb_pos
              omega
            · have hmul1 : a ≤ a * (9 - b) := Nat.le_mul_of_pos_right a h1
              have hmul2 : b ≤ b * (9 - a) := Nat.le_mul_of_pos_right b h2
              omega
  omega

/-- Explicit modulo-`5` orientation of `K_{9, 9}` on `Bool × Fin 9`: direct `(false, i) → (true, j)`
whenever `(j - i : Fin 9).val < 7` and `(true, j) → (false, i)` otherwise, giving in-degree `2` on
the `false` side and in-degree `7` on the `true` side. -/
private def completeBipartiteNineMod5Orient : Digraph (Bool × Fin 9) where
  Adj u v :=
    (u.1 = false ∧ v.1 = true ∧ (v.2 - u.2).val < 7) ∨
    (u.1 = true ∧ v.1 = false ∧ 7 ≤ (u.2 - v.2).val)

private instance instDecidableRelCompleteBipartiteNineMod5Orient :
    DecidableRel completeBipartiteNineMod5Orient.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u.1 = false ∧ v.1 = true ∧ (v.2 - u.2).val < 7) ∨
    (u.1 = true ∧ v.1 = false ∧ 7 ≤ (u.2 - v.2).val)))

/-- **Non-vacuity witness (`K_{9, 9}`)**: `K_{9, 9}` on `Bool × Fin 9` is `9`-regular,
`9`-edge-connected (and hence `8`-edge-connected), and admits an explicit modulo-`5` orientation
with in-degree `2` on one side and `7` on the other. -/
theorem exists_nineRegular_eightEdgeConnected_hasModuloOrientation_five :
    ∃ G : SimpleGraph (Bool × Fin 9), ∃ _ : DecidableRel G.Adj,
      G.IsRegularOfDegree 9 ∧ G.IsEdgeConnected 9 ∧ G.IsEdgeConnected 8 ∧
        G.HasModuloOrientation 5 := by
  refine ⟨completeBipartiteNine, instDecidableRelCompleteBipartiteNine,
    completeBipartiteNine_isRegular, completeBipartiteNine_isEdgeConnected_nine,
    fun u v ↦ (completeBipartiteNine_isEdgeConnected_nine u v).anti (by decide), ?_⟩
  have hD : completeBipartiteNineMod5Orient.IsOrientationOf completeBipartiteNine := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    constructor
    · ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Digraph.inf_adj, Digraph.reverse_adj, completeBipartiteNineMod5Orient,
        Digraph.bot_adj, iff_false, not_and]
      cases b₁ <;> cases b₂ <;> simp
    · ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Digraph.sup_adj, Digraph.reverse_adj, completeBipartiteNineMod5Orient,
        SimpleGraph.toDigraph_adj, completeBipartiteNine]
      cases b₁ <;> cases b₂
      · simp
      · simp only [true_and, Bool.false_eq_true, Bool.true_eq_false, false_and, and_self,
          or_false, false_or, ne_eq, not_false_eq_true, iff_true]
        exact lt_or_ge _ _
      · simp only [Bool.true_eq_false, Bool.false_eq_true, false_and, and_self, true_and,
          false_or, or_false, ne_eq, not_false_eq_true, iff_true]
        exact (lt_or_ge _ _).symm
      · simp
  refine ⟨completeBipartiteNineMod5Orient,
    (isModuloOrientation_five_iff_inDegree_two_or_seven
      completeBipartiteNine_isRegular hD).mpr ?_⟩
  intro ⟨b, i⟩
  rw [Digraph.inDegree_eq_card_filter]
  cases b
  · left
    have hbij : #{u : Bool × Fin 9 | completeBipartiteNineMod5Orient.Adj u (false, i)} =
        #{k : Fin 9 | 7 ≤ k.val} := by
      refine Finset.card_bij (fun u _ ↦ u.2 - i) ?_ ?_ ?_
      · intro ⟨c, j⟩ hu
        have hadj : completeBipartiteNineMod5Orient.Adj (c, j) (false, i) :=
          (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hadj with ⟨_, h0, _⟩ | ⟨_, _, h7⟩
        · exact Bool.noConfusion h0
        · exact h7
      · intro ⟨c₁, j₁⟩ h1 ⟨c₂, j₂⟩ h2 heq
        have ha1 : completeBipartiteNineMod5Orient.Adj (c₁, j₁) (false, i) :=
          (Finset.mem_filter.mp h1).2
        have ha2 : completeBipartiteNineMod5Orient.Adj (c₂, j₂) (false, i) :=
          (Finset.mem_filter.mp h2).2
        have hc1 : c₁ = true := by rcases ha1 with ⟨_, h0, _⟩ | ⟨hc, _, _⟩ <;> [cases h0; exact hc]
        have hc2 : c₂ = true := by rcases ha2 with ⟨_, h0, _⟩ | ⟨hc, _, _⟩ <;> [cases h0; exact hc]
        exact Prod.ext (hc1.trans hc2.symm) (sub_left_inj.mp heq)
      · intro k hk
        have hk7 : 7 ≤ k.val := (Finset.mem_filter.mp hk).2
        refine ⟨(true, k + i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨rfl, rfl, ?_⟩⟩,
          add_sub_cancel_right k i⟩
        simpa [add_sub_cancel_right] using hk7
    rw [hbij]
    decide
  · right
    have hbij : #{u : Bool × Fin 9 | completeBipartiteNineMod5Orient.Adj u (true, i)} =
        #{k : Fin 9 | k.val < 7} := by
      refine Finset.card_bij (fun u _ ↦ i - u.2) ?_ ?_ ?_
      · intro ⟨c, j⟩ hu
        have hadj : completeBipartiteNineMod5Orient.Adj (c, j) (true, i) :=
          (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hadj with ⟨_, _, h7⟩ | ⟨_, h0, _⟩
        · exact h7
        · exact Bool.noConfusion h0
      · intro ⟨c₁, j₁⟩ h1 ⟨c₂, j₂⟩ h2 heq
        have ha1 : completeBipartiteNineMod5Orient.Adj (c₁, j₁) (true, i) :=
          (Finset.mem_filter.mp h1).2
        have ha2 : completeBipartiteNineMod5Orient.Adj (c₂, j₂) (true, i) :=
          (Finset.mem_filter.mp h2).2
        have hc1 : c₁ = false := by rcases ha1 with ⟨hc, _, _⟩ | ⟨_, h0, _⟩ <;> [exact hc; cases h0]
        have hc2 : c₂ = false := by rcases ha2 with ⟨hc, _, _⟩ | ⟨_, h0, _⟩ <;> [exact hc; cases h0]
        exact Prod.ext (hc1.trans hc2.symm) (sub_right_inj.mp heq)
      · intro k hk
        have hk7 : k.val < 7 := (Finset.mem_filter.mp hk).2
        refine ⟨(false, i - k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl, ?_⟩⟩,
          sub_sub_cancel i k⟩
        simpa [sub_sub_cancel] using hk7
    rw [hbij]
    decide

/-- **Negative non-vacuity witness (`K_2`)**: the complete graph on `Fin 2` admits no modulo-`3`
orientation. -/
theorem not_hasModuloOrientation_three_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).HasModuloOrientation 3 := by
  rintro ⟨D, hD⟩
  have hsum : D.inDegree 0 + D.outDegree 0 = 1 := by
    rw [inDegree_add_outDegree_eq_degree hD.1 0]
    decide
  have hmod := hD.2 0
  rw [Nat.ModEq] at hmod
  omega

end Witnesses

end SimpleGraph
