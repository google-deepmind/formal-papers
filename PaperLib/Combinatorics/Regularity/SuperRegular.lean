module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
import PaperLib.Combinatorics.GaleRyser.BipartiteFlow
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Super-Regular Pairs, Diestel Regularity Lemma, and Spanning Regular Bipartite Subgraphs

This module develops the balanced non-strict `ε`-super-regularity framework around Diestel's
regularity lemma, the extraction of super-regular subpairs, and the Alon–Rödl–Ruciński
`k`-regular bipartite spanning subgraph theorem together with its interval edge-colorability
consequence:

1. **Balanced `(ε)`-super-regular pairs (`SimpleGraph.IsSuperRegularPair`)**: disjoint equal-sized
   vertex finsets `(X, Y)` that are `(ε, 1)`-regular (`SimpleGraph.IsSparseRegular G ε 1 X Y`)
   and satisfy the two-sided relative minimum-degree lower bound
   `(d_G(X, Y) - ε) * |X| ≤ |N_G(v) ∩ Y|` (and symmetrically for `Y` into `X`). We ship
   `isSuperRegularPair_def`, `isSuperRegularPair_iff`, symmetry, monotonicity in `ε`,
   nonnegativity of `ε`, and concrete positive/negative/sharpness witnesses on `Fin 4` and `Fin 8`.
2. **Diestel regularity lemma with garbage set `V₀`**: `SimpleGraph.DiestelRegularPartition`
   (indexed `parts : Fin k → Finset V` form matching Diestel's formulation) and
   `SimpleGraph.DiestelRegularFinsetPartition` (unindexed `Finset (Finset V)` form), together with
   `SimpleGraph.exists_diestelRegularPartition`, derived directly from Mathlib's
   `szemeredi_regularity` by trimming equipartition parts to uniform size `ℓ = |V| / k` and
   collecting leftovers into `V₀`.
3. **Lemma `super` (`SimpleGraph.exists_isSuperRegularPair_of_isSparseRegular`)**: every disjoint
   equal-sized `(ε, 1)`-regular pair `(X, Y)` of edge density `d_G(X, Y) > 4 * ε` (`0 < ε`)
   contains a balanced `(3 * ε)`-super-regular subpair `(X', Y')` of size `> (1 - ε) * |X|` and
   edge density at least `d_G(X, Y) - ε`.
4. **Lemma `ARR` (`SimpleGraph.exists_kRegular_spanning_subgraph_of_isSuperRegularPair`) and
   interval edge colorability (`SimpleGraph.isIntervalColorable_of_isRegular_bipartite`)**:
   via the 4-layer bipartite flow network (`PaperLib.Combinatorics.GaleRyser.BipartiteFlow`) and
   the integral max-flow/min-cut theorem (`TauCeti.Flow.exists_val_eq_arrowSum`), every
   `ε`-super-regular pair `(X, Y)` with `0 < ε` and `2 * ε < d_G(X, Y)` contains a bipartite
   spanning `k`-regular subgraph `H ≤ G` with `k = ⌈(d_G(X, Y) - 2 * ε) * |X|⌉`. Combining
   `IsBipartite.chromaticNumber_lineGraph_eq_maxDegree` and
   `IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree` yields
   `H.IsIntervalColorable`.

## Main declarations

* `SimpleGraph.IsSuperRegularPair`, `SimpleGraph.isSuperRegularPair_def`,
  `SimpleGraph.isSuperRegularPair_iff`, `SimpleGraph.IsSuperRegularPair.symm`,
  `SimpleGraph.isSuperRegularPair_comm`, `SimpleGraph.IsSuperRegularPair.mono_eps`,
  `SimpleGraph.IsSuperRegularPair.nonneg`.
* `SimpleGraph.diestelIrregularPairs`, `SimpleGraph.finsetIrregularPairs`,
  `SimpleGraph.DiestelRegularPartition`, `SimpleGraph.diestelRegularPartition_def`,
  `SimpleGraph.diestelRegularPartition_iff`, `SimpleGraph.DiestelRegularPartition.mono_eps`,
  `SimpleGraph.DiestelRegularFinsetPartition`,
  `SimpleGraph.DiestelRegularPartition.toFinsetPartition`,
  `SimpleGraph.exists_diestelRegularPartition_partition`,
  `SimpleGraph.exists_diestelRegularPartition`.
* `SimpleGraph.exists_isSuperRegularPair_of_isSparseRegular`.
* `SimpleGraph.exists_kRegular_spanning_subgraph_of_isSuperRegularPair`,
  `SimpleGraph.isIntervalColorable_of_isRegular_bipartite`,
  `SimpleGraph.exists_intervalColorable_kRegular_spanning_subgraph_of_isSuperRegularPair`.
* Concrete positive, negative, and sharpness witnesses on `Fin 4` and `Fin 8`.

## References

* Maria Axenovich, Michael Zheng, *Interval colorings of graphs -- coordinated and unstable
  no-wait schedules*, arXiv:2205.05947 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Balanced `(ε)`-Super-Regular Pairs -/

section SuperRegularPair

/-- Every `(ε, p)`-sparse-regular pair has `0 ≤ ε`. -/
theorem isSparseRegular_nonneg {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {ε p : ℝ}
    {X Y : Finset V} (h : G.IsSparseRegular ε p X Y) : 0 ≤ ε := by
  by_contra! hneg
  have h1 : ε ≤ 1 := hneg.le.trans zero_le_one
  have hX : ε * (X.card : ℝ) ≤ (X.card : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) h1
  have hY : ε * (Y.card : ℝ) ≤ (Y.card : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) h1
  have habs := isSparseRegular_iff.mp h X Subset.rfl Y Subset.rfl hX hY
  rw [sub_self, abs_zero] at habs
  linarith

variable {V : Type*} [DecidableEq V]

/-- A pair `(X, Y)` of finite vertex sets in `G` is **balanced `ε`-super-regular** if `X` and `Y`
are disjoint and of equal cardinality, `(X, Y)` is `(ε, 1)`-sparse-regular in `G`, and every
vertex in `X` (resp. `Y`) has at least `(d_G(X, Y) - ε) * |X|` neighbors in `Y` (resp.
`(d_G(X, Y) - ε) * |Y|` neighbors in `X`). -/
def IsSuperRegularPair (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    (ε : ℝ) (X Y : Finset V) : Prop :=
  Disjoint X Y ∧ X.card = Y.card ∧ G.IsSparseRegular ε 1 X Y ∧
    (∀ x ∈ X, ((G.edgeDensity X Y : ℝ) - ε) * (X.card : ℝ) ≤ (G.neighborFinset x ∩ Y).card) ∧
    (∀ y ∈ Y, ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ) ≤ (G.neighborFinset y ∩ X).card)

/-- Definitional equality unfolding `G.IsSuperRegularPair ε X Y`. -/
lemma isSuperRegularPair_def (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    (ε : ℝ) (X Y : Finset V) :
    G.IsSuperRegularPair ε X Y =
      (Disjoint X Y ∧ X.card = Y.card ∧ G.IsSparseRegular ε 1 X Y ∧
        (∀ x ∈ X, ((G.edgeDensity X Y : ℝ) - ε) * (X.card : ℝ) ≤
          (G.neighborFinset x ∩ Y).card) ∧
        (∀ y ∈ Y, ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ) ≤
          (G.neighborFinset y ∩ X).card)) := rfl

/-- Equivalence characterization of `G.IsSuperRegularPair ε X Y`. -/
@[simp, grind =]
lemma isSuperRegularPair_iff {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} :
    G.IsSuperRegularPair ε X Y ↔
      Disjoint X Y ∧ X.card = Y.card ∧ G.IsSparseRegular ε 1 X Y ∧
        (∀ x ∈ X, ((G.edgeDensity X Y : ℝ) - ε) * (X.card : ℝ) ≤
          (G.neighborFinset x ∩ Y).card) ∧
        (∀ y ∈ Y, ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ) ≤
          (G.neighborFinset y ∩ X).card) := Iff.rfl

/-- Symmetry of `G.IsSuperRegularPair ε X Y` in `X` and `Y`. -/
theorem IsSuperRegularPair.symm {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) :
    G.IsSuperRegularPair ε Y X := by
  rcases h with ⟨hdisj, hcard, hreg, hX, hY⟩
  refine ⟨hdisj.symm, hcard.symm, hreg.symm, ?_, ?_⟩
  · intro y hy; rw [G.edgeDensity_comm Y X]; exact hY y hy
  · intro x hx; rw [G.edgeDensity_comm Y X]; exact hX x hx

/-- Symmetry equivalence for `G.IsSuperRegularPair ε X Y`. -/
theorem isSuperRegularPair_comm (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite]
    (ε : ℝ) (X Y : Finset V) :
    G.IsSuperRegularPair ε X Y ↔ G.IsSuperRegularPair ε Y X :=
  ⟨IsSuperRegularPair.symm, IsSuperRegularPair.symm⟩

/-- Monotonicity of `G.IsSuperRegularPair ε X Y` in the tolerance parameter `ε`. -/
theorem IsSuperRegularPair.mono_eps {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε ε' : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) (hε : ε ≤ ε') :
    G.IsSuperRegularPair ε' X Y := by
  rcases h with ⟨hdisj, hcard, hreg, hX, hY⟩
  refine ⟨hdisj, hcard, hreg.mono_eps hε, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε _) (Nat.cast_nonneg _)).trans (hX x hx)
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hε _) (Nat.cast_nonneg _)).trans (hY y hy)

/-- The sets `X` and `Y` of a balanced `ε`-super-regular pair are disjoint. -/
theorem IsSuperRegularPair.disjoint {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) : Disjoint X Y := h.1

/-- The sets `X` and `Y` of a balanced `ε`-super-regular pair have equal cardinality. -/
theorem IsSuperRegularPair.card_eq {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) : X.card = Y.card := h.2.1

/-- A balanced `ε`-super-regular pair is `(ε, 1)`-sparse-regular. -/
theorem IsSuperRegularPair.isSparseRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    [G.LocallyFinite] {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) :
    G.IsSparseRegular ε 1 X Y := h.2.2.1

/-- Left relative minimum-degree bound of a balanced `ε`-super-regular pair. -/
theorem IsSuperRegularPair.deg_left {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) {x : V} (hx : x ∈ X) :
    ((G.edgeDensity X Y : ℝ) - ε) * (X.card : ℝ) ≤ (G.neighborFinset x ∩ Y).card :=
  h.2.2.2.1 x hx

/-- Right relative minimum-degree bound of a balanced `ε`-super-regular pair. -/
theorem IsSuperRegularPair.deg_right {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) {y : V} (hy : y ∈ Y) :
    ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ) ≤ (G.neighborFinset y ∩ X).card :=
  h.2.2.2.2 y hy

/-- Every balanced `ε`-super-regular pair has `0 ≤ ε`. -/
theorem IsSuperRegularPair.nonneg {G : SimpleGraph V} [DecidableRel G.Adj] [G.LocallyFinite]
    {ε : ℝ} {X Y : Finset V} (h : G.IsSuperRegularPair ε X Y) : 0 ≤ ε :=
  isSparseRegular_nonneg h.isSparseRegular

end SuperRegularPair

/-! ### Section 2: Diestel Regularity Lemma with Garbage Set `V₀` -/

section DiestelRegularity

/-- Ordered index pairs `(i, j)` with `i < j` whose parts fail `(ε, 1)`-sparse-regularity in `G`. -/
noncomputable def diestelIrregularPairs {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) {k : ℕ} (parts : Fin k → Finset V) : Finset (Fin k × Fin k) := by
  classical
  exact Finset.univ.filter fun p : Fin k × Fin k ↦
    p.1 < p.2 ∧ ¬ G.IsSparseRegular ε 1 (parts p.1) (parts p.2)

/-- Membership characterization of `G.diestelIrregularPairs ε parts`. -/
@[simp, grind =]
lemma mem_diestelIrregularPairs_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {k : ℕ} {parts : Fin k → Finset V} {p : Fin k × Fin k} :
    p ∈ G.diestelIrregularPairs ε parts ↔
      p.1 < p.2 ∧ ¬ G.IsSparseRegular ε 1 (parts p.1) (parts p.2) := by
  classical simp [diestelIrregularPairs]

/-- Off-diagonal pairs in `P.offDiag` failing `(ε, 1)`-sparse-regularity in `G`. -/
noncomputable def finsetIrregularPairs {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (P : Finset (Finset V)) : Finset (Finset V × Finset V) := by
  classical exact P.offDiag.filter fun p ↦ ¬ G.IsSparseRegular ε 1 p.1 p.2

/-- Membership characterization of `G.finsetIrregularPairs ε P`. -/
@[simp, grind =]
lemma mem_finsetIrregularPairs_iff {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε : ℝ} {P : Finset (Finset V)} {p : Finset V × Finset V} :
    p ∈ G.finsetIrregularPairs ε P ↔
      p ∈ P.offDiag ∧ ¬ G.IsSparseRegular ε 1 p.1 p.2 := by
  classical simp [finsetIrregularPairs]

/-- Indexed Diestel `ε`-regular partition of a finite vertex type `V`: a garbage set `V₀` and `k`
pairwise disjoint nonempty parts `parts : Fin k → Finset V` of common cardinality `ℓ` partitioning
`Finset.univ`, with `|V₀| ≤ ε * |V|` and at most `ε * k ^ 2` unordered pairs `i < j` failing
`(ε, 1)`-sparse-regularity. -/
def DiestelRegularPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) {k : ℕ}
    (V₀ : Finset V) (parts : Fin k → Finset V) : Prop :=
  Disjoint V₀ (Finset.univ.biUnion parts) ∧
  (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
  V₀ ∪ Finset.univ.biUnion parts = Finset.univ ∧ (∃ ℓ : ℕ, ∀ i, (parts i).card = ℓ) ∧
  (∀ i, (parts i).Nonempty) ∧ (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
  ((G.diestelIrregularPairs ε parts).card : ℝ) ≤ ε * (k : ℝ) ^ 2

/-- Definitional equality unfolding `G.DiestelRegularPartition ε V₀ parts`. -/
lemma diestelRegularPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) {k : ℕ}
    (V₀ : Finset V) (parts : Fin k → Finset V) :
    G.DiestelRegularPartition ε V₀ parts =
      (Disjoint V₀ (Finset.univ.biUnion parts) ∧
        (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
        V₀ ∪ Finset.univ.biUnion parts = Finset.univ ∧ (∃ ℓ : ℕ, ∀ i, (parts i).card = ℓ) ∧
        (∀ i, (parts i).Nonempty) ∧ (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
        ((G.diestelIrregularPairs ε parts).card : ℝ) ≤ ε * (k : ℝ) ^ 2) := rfl

/-- Equivalence characterization of `G.DiestelRegularPartition ε V₀ parts`. -/
@[simp, grind =]
lemma diestelRegularPartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {k : ℕ}
    {V₀ : Finset V} {parts : Fin k → Finset V} :
    G.DiestelRegularPartition ε V₀ parts ↔
      Disjoint V₀ (Finset.univ.biUnion parts) ∧ (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
      V₀ ∪ Finset.univ.biUnion parts = Finset.univ ∧ (∃ ℓ : ℕ, ∀ i, (parts i).card = ℓ) ∧
      (∀ i, (parts i).Nonempty) ∧ (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
      ((G.diestelIrregularPairs ε parts).card : ℝ) ≤ ε * (k : ℝ) ^ 2 := Iff.rfl

/-- Unindexed `Finset (Finset V)` formulation of a Diestel `ε`-regular partition with garbage set
`V₀`, bounding the number of `(ε, 1)`-irregular off-diagonal pairs in `P.offDiag` by
`2 * ε * (P.card : ℝ) ^ 2`. -/
def DiestelRegularFinsetPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (V₀ : Finset V)
    (P : Finset (Finset V)) : Prop :=
  (∀ U ∈ P, U.Nonempty) ∧ (∀ U ∈ P, Disjoint V₀ U) ∧ (P : Set (Finset V)).PairwiseDisjoint id ∧
  V₀ ∪ P.biUnion id = Finset.univ ∧ (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
  (∃ ℓ : ℕ, ∀ U ∈ P, U.card = ℓ) ∧
  ((G.finsetIrregularPairs ε P).card : ℝ) ≤ 2 * ε * (P.card : ℝ) ^ 2

/-- Definitional equality unfolding `G.DiestelRegularFinsetPartition ε V₀ P`. -/
lemma diestelRegularFinsetPartition_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (V₀ : Finset V) (P : Finset (Finset V)) :
    G.DiestelRegularFinsetPartition ε V₀ P =
      ((∀ U ∈ P, U.Nonempty) ∧ (∀ U ∈ P, Disjoint V₀ U) ∧
        (P : Set (Finset V)).PairwiseDisjoint id ∧ V₀ ∪ P.biUnion id = Finset.univ ∧
        (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ (∃ ℓ : ℕ, ∀ U ∈ P, U.card = ℓ) ∧
        ((G.finsetIrregularPairs ε P).card : ℝ) ≤ 2 * ε * (P.card : ℝ) ^ 2) := rfl

/-- Equivalence characterization of `G.DiestelRegularFinsetPartition ε V₀ P`. -/
@[simp, grind =]
lemma diestelRegularFinsetPartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {V₀ : Finset V} {P : Finset (Finset V)} :
    G.DiestelRegularFinsetPartition ε V₀ P ↔
      (∀ U ∈ P, U.Nonempty) ∧ (∀ U ∈ P, Disjoint V₀ U) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧ V₀ ∪ P.biUnion id = Finset.univ ∧
      (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧ (∃ ℓ : ℕ, ∀ U ∈ P, U.card = ℓ) ∧
      ((G.finsetIrregularPairs ε P).card : ℝ) ≤ 2 * ε * (P.card : ℝ) ^ 2 := Iff.rfl

/-- An indexed `DiestelRegularPartition` is monotone in `ε`. -/
theorem DiestelRegularPartition.mono_eps {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε ε' : ℝ} {k : ℕ}
    {V₀ : Finset V} {parts : Fin k → Finset V}
    (h : G.DiestelRegularPartition ε V₀ parts) (hε : ε ≤ ε') :
    G.DiestelRegularPartition ε' V₀ parts := by
  rcases h with ⟨hdisj0, hdisjp, hcov, hlen, hne, hV₀, hirr⟩
  refine ⟨hdisj0, hdisjp, hcov, hlen, hne,
    hV₀.trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)), ?_⟩
  have hsub : G.diestelIrregularPairs ε' parts ⊆ G.diestelIrregularPairs ε parts := fun p hp ↦ by
    rw [mem_diestelIrregularPairs_iff] at hp ⊢
    exact ⟨hp.1, fun hr ↦ hp.2 (hr.mono_eps hε)⟩
  have hcard_le : ((G.diestelIrregularPairs ε' parts).card : ℝ) ≤
      ((G.diestelIrregularPairs ε parts).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
  exact hcard_le.trans (hirr.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _)))

/-- An indexed `DiestelRegularPartition` induces an unindexed `DiestelRegularFinsetPartition` on
`Finset.univ.image parts` with `(Finset.univ.image parts).card = k`. -/
theorem DiestelRegularPartition.toFinsetPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ} {k : ℕ}
    {V₀ : Finset V} {parts : Fin k → Finset V}
    (h : G.DiestelRegularPartition ε V₀ parts) :
    G.DiestelRegularFinsetPartition ε V₀ (Finset.univ.image parts) ∧
      (Finset.univ.image parts).card = k := by
  classical
  rcases h with ⟨hdisj0, hdisjp, hcov, ⟨ℓ, hlen⟩, hne, hV₀, hirr⟩
  have hinj : Function.Injective parts := fun i j hij ↦ by
    by_contra hne_ij
    have hd := hdisjp i j hne_ij; rw [hij, disjoint_self] at hd; exact (hne j).ne_empty hd
  have hPcard : (Finset.univ.image parts).card = k := by
    rw [card_image_of_injective _ hinj, card_fin]
  refine ⟨⟨?_, ?_, ?_, ?_, hV₀, ⟨ℓ, ?_⟩, ?_⟩, hPcard⟩
  · intro U hU; rcases mem_image.mp hU with ⟨i, _, rfl⟩; exact hne i
  · intro U hU; rcases mem_image.mp hU with ⟨i, _, rfl⟩
    exact Finset.disjoint_of_subset_right (subset_biUnion_of_mem parts (mem_univ i)) hdisj0
  · intro U hU W hW hUW
    rcases mem_image.mp hU with ⟨i, _, rfl⟩; rcases mem_image.mp hW with ⟨j, _, rfl⟩
    exact hdisjp i j (fun hij ↦ hUW (congrArg parts hij))
  · ext v
    simp only [mem_union, mem_biUnion, mem_image, mem_univ, true_and, id_eq, exists_exists_eq_and,
      iff_true]
    have hv : v ∈ V₀ ∪ Finset.univ.biUnion parts := hcov ▸ mem_univ v
    simpa using hv
  · intro U hU; rcases mem_image.mp hU with ⟨i, _, rfl⟩; exact hlen i
  · let P := Finset.univ.image parts
    let Sirr := G.diestelIrregularPairs ε parts
    have hsub : G.finsetIrregularPairs ε P ⊆
        Sirr.image (fun p ↦ (parts p.1, parts p.2)) ∪
        Sirr.image (fun p ↦ (parts p.2, parts p.1)) := by
      rintro ⟨U, W⟩ hp; rw [mem_finsetIrregularPairs_iff, mem_offDiag] at hp
      rcases hp with ⟨⟨hU, hW, hUW⟩, hnot⟩
      rcases mem_image.mp hU with ⟨i, _, rfl⟩; rcases mem_image.mp hW with ⟨j, _, rfl⟩
      rcases lt_or_gt_of_ne (fun heq ↦ hUW (congrArg parts heq)) with hlt | hgt
      · exact mem_union_left _ (mem_image.mpr ⟨(i, j),
          mem_diestelIrregularPairs_iff.mpr ⟨hlt, hnot⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(j, i),
          mem_diestelIrregularPairs_iff.mpr ⟨hgt, fun hr ↦ hnot hr.symm⟩, rfl⟩)
    have hcard_le : (G.finsetIrregularPairs ε P).card ≤ 2 * Sirr.card := by
      calc (G.finsetIrregularPairs ε P).card
          ≤ (Sirr.image (fun p ↦ (parts p.1, parts p.2)) ∪
              Sirr.image (fun p ↦ (parts p.2, parts p.1))).card := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ Sirr.card + Sirr.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Sirr.card := (two_mul _).symm
    have hreal : ((G.finsetIrregularPairs ε P).card : ℝ) ≤ 2 * (Sirr.card : ℝ) := by
      exact_mod_cast hcard_le
    change ((G.finsetIrregularPairs ε P).card : ℝ) ≤ 2 * ε * (P.card : ℝ) ^ 2
    rw [hPcard]; nlinarith only [hreal, hirr]

private lemma isSparseRegular_singleton {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) (u v : V) : G.IsSparseRegular ε 1 {u} {v} := by
  rw [isSparseRegular_iff]; intro X' hX' Y' hY' hXc hYc
  rw [card_singleton, Nat.cast_one, mul_one] at hXc hYc
  rcases subset_singleton_iff.mp hX' with rfl | rfl
  · simp only [card_empty, Nat.cast_zero] at hXc; exact absurd hXc (not_le.mpr hε)
  rcases subset_singleton_iff.mp hY' with rfl | rfl
  · simp only [card_empty, Nat.cast_zero] at hYc; exact absurd hYc (not_le.mpr hε)
  simp [hε.le]

private lemma isSparseRegular_of_isUniform_subset {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε ε' : ℝ} {ℓ : ℕ} (hε : 0 < ε) (hℓ : 1 ≤ ℓ)
    (hε'1 : ε' ≤ ε / 2) (hε'2 : ε' ≤ 1 / 4)
    {U W U' W' : Finset V} (hU' : U' ⊆ U) (hW' : W' ⊆ W)
    (hUcard : #U ≤ ℓ + 1) (hWcard : #W ≤ ℓ + 1)
    (hU'card : #U' = ℓ) (hW'card : #W' = ℓ) (hunif : G.IsUniform ε' U W) :
    G.IsSparseRegular ε 1 U' W' := by
  have hℓpos : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hU_le : (#U : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast hUcard
  have hW_le : (#W : ℝ) ≤ (ℓ : ℝ) + 1 := by exact_mod_cast hWcard
  have hU'_eq : (#U' : ℝ) = (ℓ : ℝ) := by exact_mod_cast hU'card
  have hW'_eq : (#W' : ℝ) = (ℓ : ℝ) := by exact_mod_cast hW'card
  have hhalf : ∀ {S S' : Finset V}, (#S : ℝ) ≤ (ℓ : ℝ) + 1 → (#S' : ℝ) = (ℓ : ℝ) →
      (#S : ℝ) * ε' ≤ (#S' : ℝ) := fun {S S'} hS hS' ↦ by
    calc (#S : ℝ) * ε' ≤ ((ℓ : ℝ) + 1) * (1 / 4) := by gcongr; exact hunif.pos.le
      _ ≤ (ℓ : ℝ) := by linarith
      _ = (#S' : ℝ) := hS'.symm
  have hsub1 := hunif hU' hW' (hhalf hU_le hU'_eq) (hhalf hW_le hW'_eq)
  have hsub_side : ∀ {S S' A : Finset V}, (#S : ℝ) ≤ (ℓ : ℝ) + 1 → (#S' : ℝ) = (ℓ : ℝ) →
      ε * (#S' : ℝ) ≤ (#A : ℝ) → (#S : ℝ) * ε' ≤ (#A : ℝ) := fun {S S' A} hS hS' hA ↦
    calc (#S : ℝ) * ε' ≤ ((ℓ : ℝ) + 1) * (ε / 2) := by gcongr; exact hunif.pos.le
      _ ≤ (2 * (ℓ : ℝ)) * (ε / 2) := by gcongr; linarith
      _ = ε * (#S' : ℝ) := by rw [hS']; ring
      _ ≤ (#A : ℝ) := hA
  rw [isSparseRegular_iff]
  intro A hA B hB hAc hBc
  have hsub2 := hunif (hA.trans hU') (hB.trans hW')
    (hsub_side hU_le hU'_eq hAc) (hsub_side hW_le hW'_eq hBc)
  rw [G.sparseDensity_one, G.sparseDensity_one]
  have htri : |(G.edgeDensity A B : ℝ) - G.edgeDensity U' W'| ≤
      |(G.edgeDensity A B : ℝ) - G.edgeDensity U W| +
      |(G.edgeDensity U' W' : ℝ) - G.edgeDensity U W| := by
    calc |(G.edgeDensity A B : ℝ) - G.edgeDensity U' W'|
        = |((G.edgeDensity A B : ℝ) - G.edgeDensity U W) -
            ((G.edgeDensity U' W' : ℝ) - G.edgeDensity U W)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

/-- **Diestel Regularity Lemma** (indexed `DiestelRegularPartition` form, derived from Mathlib's
`szemeredi_regularity`): for every `ε > 0` and `m : ℕ`, there exists `M : ℕ` such that every
finite simple graph `G` on at least `m` vertices admits an indexed Diestel `ε`-regular partition
with `m ≤ k ≤ M` equal-sized nonempty parts and garbage set `V₀` of size at most `ε * |V|`. -/
theorem exists_diestelRegularPartition_partition {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m ≤ Fintype.card V →
        ∃ (k : ℕ) (ℓ : ℕ) (V₀ : Finset V) (parts : Fin k → Finset V),
          m ≤ k ∧ k ≤ M ∧ (∀ i, (parts i).card = ℓ) ∧
          G.DiestelRegularPartition ε V₀ parts := by
  classical
  let ε' : ℝ := min (ε / 2) (1 / 4)
  let l' : ℕ := max m 1
  let M₀ : ℕ := SzemerediRegularity.bound ε' l'
  let M : ℕ := max M₀ (Nat.ceil (4 * (M₀ : ℝ) / ε))
  have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' ≤ ε / 2 := min_le_left _ _
  have hε'2 : ε' ≤ 1 / 4 := min_le_right _ _
  refine ⟨M, fun {V} _ _ G _ hmV ↦ ?_⟩
  by_cases hsmall : Fintype.card V ≤ M
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let parts : Fin (Fintype.card V) → Finset V := fun i ↦ {e.symm i}
    refine ⟨Fintype.card V, 1, ∅, parts, hmV, hsmall, fun _ ↦ card_singleton _,
      disjoint_empty_left _, fun i j hij ↦ disjoint_singleton.mpr fun h ↦
        hij (e.symm.injective h), ?_, ⟨1, fun _ ↦ card_singleton _⟩,
      fun _ ↦ singleton_nonempty _, by simp only [card_empty, CharP.cast_eq_zero]; positivity, ?_⟩
    · ext v
      simp only [empty_union, mem_biUnion, mem_univ, mem_singleton, true_and, iff_true, parts]
      exact ⟨e v, (e.symm_apply_apply v).symm⟩
    · have hemp : G.diestelIrregularPairs ε parts = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro p hp; rw [mem_diestelIrregularPairs_iff] at hp
        exact hp.2 (isSparseRegular_singleton G hε _ _)
      rw [hemp, card_empty, Nat.cast_zero]; positivity
  · push Not at hsmall
    have hM₀_lt : M₀ < Fintype.card V := (le_max_left _ _).trans_lt hsmall
    have hceil_lt : Nat.ceil (4 * (M₀ : ℝ) / ε) < Fintype.card V :=
      (le_max_right _ _).trans_lt hsmall
    have hV_pos : 1 ≤ Fintype.card V :=
      Nat.succ_le_of_lt (lt_trans (SzemerediRegularity.bound_pos ε' l') hM₀_lt)
    obtain ⟨P, hPeq, hPl, hPM, hPu⟩ := szemeredi_regularity G hε' (max_le hmV hV_pos)
    let k : ℕ := #P.parts
    let ℓ : ℕ := Fintype.card V / k
    have hk_pos : 0 < k :=
      Nat.succ_le_of_lt (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right m 1).trans hPl))
    have hℓ_pos : 1 ≤ ℓ := Nat.div_pos (hPM.trans hM₀_lt.le) hk_pos
    let e : Fin k ≃ P.parts := P.parts.equivFin.symm
    have hsub_ex : ∀ i : Fin k, ∃ S : Finset V, S ⊆ (e i).val ∧ #S = ℓ := fun i ↦
      exists_subset_card_eq (by
        simpa only [ℓ, k, Finset.card_univ] using hPeq.average_le_card_part (e i).property)
    let parts : Fin k → Finset V := fun i ↦ (hsub_ex i).choose
    have hparts_sub : ∀ i, parts i ⊆ (e i).val := fun i ↦ (hsub_ex i).choose_spec.1
    have hparts_card : ∀ i, (parts i).card = ℓ := fun i ↦ (hsub_ex i).choose_spec.2
    let V₀ : Finset V := Finset.univ \ Finset.univ.biUnion parts
    have hdisj_parts : ∀ i j, i ≠ j → Disjoint (parts i) (parts j) := fun i j hij ↦
      Disjoint.mono (hparts_sub i) (hparts_sub j)
        (P.disjoint (e i).property (e j).property fun heq ↦ hij (e.injective (Subtype.ext heq)))
    have hcard_bi : #(Finset.univ.biUnion parts) = k * ℓ := by
      rw [card_biUnion (fun i _ j _ hij ↦ hdisj_parts i j hij)]
      simp [hparts_card, sum_const]
    have hV₀_card : V₀.card < k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard_bi]
      have hdiv := Nat.div_add_mod (Fintype.card V) k
      have hmod := Nat.mod_lt (Fintype.card V) hk_pos
      change k * ℓ + Fintype.card V % k = Fintype.card V at hdiv
      omega
    have hV₀_real : (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
      have h1 : (V₀.card : ℝ) < (M₀ : ℝ) := by exact_mod_cast lt_of_lt_of_le hV₀_card hPM
      have h2 : 4 * (M₀ : ℝ) / ε ≤ (Nat.ceil (4 * (M₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (4 * (M₀ : ℝ) / ε) : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast hceil_lt
      have h4 : 4 * (M₀ : ℝ) < ε * (Fintype.card V : ℝ) :=
        ((div_lt_iff₀ hε).mp (h2.trans_lt h3)).trans_eq (mul_comm _ _)
      linarith [show (0 : ℝ) ≤ (M₀ : ℝ) by positivity]
    let Sirr := G.diestelIrregularPairs ε parts
    have hmap_nonU : ∀ a b : Fin k, a ≠ b → ¬ G.IsSparseRegular ε 1 (parts a) (parts b) →
        ((e a).val, (e b).val) ∈ P.nonUniforms G ε' := by
      intro a b hab hnot
      rw [Finpartition.mk_mem_nonUniforms]
      refine ⟨(e a).property, (e b).property, fun heq ↦ hab (e.injective
          (Subtype.ext heq)), fun hu ↦ hnot ?_⟩
      exact isSparseRegular_of_isUniform_subset G hε hℓ_pos hε'1 hε'2
        (hparts_sub a) (hparts_sub b)
        (by simpa [card_univ] using hPeq.card_part_le_average_add_one (e a).property)
        (by simpa [card_univ] using hPeq.card_part_le_average_add_one (e b).property)
        (hparts_card a) (hparts_card b) hu
    let φ : (Fin k × Fin k) × Bool → Finset V × Finset V := fun x ↦
      if x.2 then ((e x.1.1).val, (e x.1.2).val) else ((e x.1.2).val, (e x.1.1).val)
    have h2S : 2 * Sirr.card ≤ #(P.nonUniforms G ε') := by
      have hprod : (Sirr ×ˢ ({false, true} : Finset Bool)).card = 2 * Sirr.card := by
        rw [card_product, show ({false, true} : Finset Bool).card = 2 by decide, mul_comm]
      rw [← hprod]
      refine card_le_card_of_injOn φ ?_ ?_
      · rintro ⟨⟨a, b⟩, s⟩ hs
        rcases mem_product.mp hs with ⟨hp, _⟩
        rw [mem_diestelIrregularPairs_iff] at hp
        cases s
        · exact hmap_nonU b a hp.1.ne' fun hr ↦ hp.2 hr.symm
        · exact hmap_nonU a b hp.1.ne hp.2
      · rintro ⟨⟨a₁, b₁⟩, s₁⟩ hs₁ ⟨⟨a₂, b₂⟩, s₂⟩ hs₂ hEq
        rcases mem_product.mp hs₁ with ⟨hp₁, _⟩
        rcases mem_product.mp hs₂ with ⟨hp₂, _⟩
        have hlt₁ : a₁ < b₁ := (mem_diestelIrregularPairs_iff.mp hp₁).1
        have hlt₂ : a₂ < b₂ := (mem_diestelIrregularPairs_iff.mp hp₂).1
        cases s₁ <;> cases s₂ <;> dsimp only [φ] at hEq <;>
          rcases Prod.ext_iff.mp hEq with ⟨h1, h2⟩ <;>
          have ha : _ := e.injective (Subtype.ext h1) <;>
          have hb : _ := e.injective (Subtype.ext h2)
        · subst ha hb; rfl
        · exact absurd (ha ▸ hb ▸ hlt₁) hlt₂.asymm
        · exact absurd (ha ▸ hb ▸ hlt₂) hlt₁.asymm
        · subst ha hb; rfl
    have hirr_real : (Sirr.card : ℝ) ≤ ε * (k : ℝ) ^ 2 := by
      have h2S_real : 2 * (Sirr.card : ℝ) ≤ (#(P.nonUniforms G ε') : ℝ) := by exact_mod_cast h2S
      have hk1 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Nat.mul_le_mul_left k (Nat.sub_le k 1)
      have hPu' : (#(P.nonUniforms G ε') : ℝ) ≤ (k : ℝ) ^ 2 * ε' :=
        hPu.trans (mul_le_mul_of_nonneg_right hk1 hε'.le)
      linarith [h2S_real, hPu', mul_le_mul_of_nonneg_left hε'1 (sq_nonneg (k : ℝ))]
    refine ⟨k, ℓ, V₀, parts, (le_max_left m 1).trans hPl, hPM.trans (le_max_left _ _),
      hparts_card, disjoint_sdiff_self_left, hdisj_parts,
      sdiff_union_of_subset (subset_univ _), ⟨ℓ, hparts_card⟩,
      fun i ↦ card_pos.mp (by rw [hparts_card i]; exact hℓ_pos), hV₀_real, hirr_real⟩

/-- **Diestel Regularity Lemma** (unpacked partition signature): for every `ε > 0` and `m : ℕ`,
there exists `M : ℕ` such that every finite simple graph `G` on at least `m` vertices admits a
garbage set `V₀` and `k` pairwise disjoint equal-sized parts `parts : Fin k → Finset V` with
`m ≤ k ≤ M`, `|V₀| ≤ ε * |V|`, and at most `ε * k ^ 2` unordered `(ε, 1)`-irregular pairs. -/
theorem exists_diestelRegularPartition {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m ≤ Fintype.card V →
        ∃ (k : ℕ) (ℓ : ℕ) (V₀ : Finset V) (parts : Fin k → Finset V),
          m ≤ k ∧ k ≤ M ∧ Disjoint V₀ (Finset.univ.biUnion parts) ∧
          (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
          V₀ ∪ Finset.univ.biUnion parts = Finset.univ ∧
          (∀ i, (parts i).card = ℓ) ∧
          (V₀.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ∧
          ((G.diestelIrregularPairs ε parts).card : ℝ) ≤ ε * (k : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_diestelRegularPartition_partition hε m
  refine ⟨M, fun G _ hmV ↦ ?_⟩
  obtain ⟨k, ℓ, V₀, parts, hmk, hkM, hcard, hdisj0, hdisjp, hcov, _, _, hV₀, hirr⟩ := hM G hmV
  exact ⟨k, ℓ, V₀, parts, hmk, hkM, hdisj0, hdisjp, hcov, hcard, hV₀, hirr⟩

end DiestelRegularity

/-! ### Section 3: Lemma `super` (Extracting Balanced Super-Regular Subpairs) -/

section LemmaSuper

private lemma card_interedges_eq_sum_neighborFinset_inter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(G.neighborFinset a ∩ B) := by
  have hbi : G.interedges A B = A.biUnion fun a ↦
      (G.neighborFinset a ∩ B).map ⟨(a, ·), Prod.mk_right_injective a⟩ := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, mem_biUnion, mem_map, mem_inter, mem_neighborFinset,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hadj, hb'⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨ha', hb', hadj⟩⟩
  rw [hbi, card_biUnion]
  · exact sum_congr rfl fun _ _ ↦ card_map _
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases mem_map.mp hx₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma card_badDegree_lt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε : ℝ} {X Y : Finset V}
    (hcard : X.card = Y.card) (hreg : G.IsSparseRegular ε 1 X Y)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hXne : X.Nonempty) :
    (#(X.filter fun x ↦
      (#(G.neighborFinset x ∩ Y) : ℝ) < ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ)) : ℝ) <
      ε * (X.card : ℝ) := by
  let BX := X.filter fun x ↦
    (#(G.neighborFinset x ∩ Y) : ℝ) < ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ)
  by_contra! hle
  have hBX_pos : (0 : ℝ) < (#BX : ℝ) :=
    (mul_pos hε (Nat.cast_pos.mpr hXne.card_pos)).trans_le hle
  have hBX_ne : BX.Nonempty := card_pos.mp (Nat.cast_pos.mp hBX_pos)
  have hY_pos : (0 : ℝ) < (Y.card : ℝ) := Nat.cast_pos.mpr (by rw [← hcard]; exact hXne.card_pos)
  have hYc : ε * (Y.card : ℝ) ≤ (Y.card : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hε1
  have hreg_app := isSparseRegular_iff.mp hreg BX (filter_subset _ _) Y Subset.rfl hle hYc
  rw [G.sparseDensity_one, G.sparseDensity_one] at hreg_app
  have hlow : (G.edgeDensity X Y : ℝ) - ε ≤ (G.edgeDensity BX Y : ℝ) := by
    linarith [(abs_le.mp hreg_app).1]
  have hsum_lt :
      ∑ x ∈ BX, (#(G.neighborFinset x ∩ Y) : ℝ) <
        ∑ _x ∈ BX, ((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ) :=
    sum_lt_sum_of_nonempty hBX_ne fun x hx ↦ (mem_filter.mp hx).2
  have hinter_lt :
      (#(G.interedges BX Y) : ℝ) < (#BX : ℝ) * (((G.edgeDensity X Y : ℝ) - ε) * (Y.card : ℝ)) := by
    rw [card_interedges_eq_sum_neighborFinset_inter]; push_cast
    simpa only [sum_const, nsmul_eq_mul] using hsum_lt
  have hdens_lt : (G.edgeDensity BX Y : ℝ) < (G.edgeDensity X Y : ℝ) - ε := by
    rw [edgeDensity_def]; push_cast; rw [div_lt_iff₀ (mul_pos hBX_pos hY_pos)]
    linarith only [hinter_lt]
  linarith

private lemma super_deg_drop_side {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε d : ℝ} {U W U' W' : Finset V}
    (hUW : U.card = W.card) (hU'U : U' ⊆ U) (hW'W : W' ⊆ W)
    (hW'_gt : (1 - ε) * (U.card : ℝ) < (W'.card : ℝ))
    (hd'_hi : (G.edgeDensity U' W' : ℝ) ≤ d + ε) (hd2 : 0 < d - 2 * ε)
    {u : V} (hdegW : (d - ε) * (W.card : ℝ) ≤ (#(G.neighborFinset u ∩ W) : ℝ)) :
    ((G.edgeDensity U' W' : ℝ) - 3 * ε) * (U'.card : ℝ) ≤ (#(G.neighborFinset u ∩ W') : ℝ) := by
  have hsub : G.neighborFinset u ∩ W ⊆ (G.neighborFinset u ∩ W') ∪ (W \ W') := fun w hw ↦ by
    rcases mem_inter.mp hw with ⟨hwN, hwW⟩
    by_cases hwW' : w ∈ W'
    · exact mem_union_left _ (mem_inter.mpr ⟨hwN, hwW'⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hwW, hwW'⟩)
  have hcard_sdiff : (#(W \ W') : ℝ) < ε * (U.card : ℝ) := by
    rw [card_sdiff_of_subset hW'W, Nat.cast_sub (card_le_card hW'W), ← hUW]; linarith
  have hreal : (#(G.neighborFinset u ∩ W) : ℝ) ≤
      (#(G.neighborFinset u ∩ W') : ℝ) + (#(W \ W') : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hdeg_drop : (d - 2 * ε) * (U.card : ℝ) < (#(G.neighborFinset u ∩ W') : ℝ) := by
    rw [← hUW] at hdegW; linarith
  have hU'le : (U'.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast card_le_card hU'U
  have hleft : ((G.edgeDensity U' W' : ℝ) - 3 * ε) * (U'.card : ℝ) ≤
      (d - 2 * ε) * (U.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hU'le hd2.le)
  exact hleft.trans hdeg_drop.le

/-- **Lemma `super` (balanced super-regular subpair extraction)**: if `(X, Y)` is a disjoint
equal-sized `(ε, 1)`-regular pair in `G` with `0 < ε` and `4 * ε < d_G(X, Y)`, then there exist
equal-sized subsets `X' ⊆ X` and `Y' ⊆ Y` with `|X'| > (1 - ε) * |X|`, edge density at least
`d_G(X, Y) - ε`, and `G.IsSuperRegularPair (3 * ε) X' Y'`. -/
theorem exists_isSuperRegularPair_of_isSparseRegular {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε : ℝ} {X Y : Finset V}
    (hdisj : Disjoint X Y) (hcard : X.card = Y.card) (hreg : G.IsSparseRegular ε 1 X Y)
    (hε : 0 < ε) (hd : 4 * ε < (G.edgeDensity X Y : ℝ)) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.card = Y'.card ∧ ((1 - ε) * (X.card : ℝ)) < X'.card ∧
      G.IsSuperRegularPair (3 * ε) X' Y' ∧
      (G.edgeDensity X Y : ℝ) - ε ≤ G.edgeDensity X' Y' := by
  have hd_pos : 0 < (G.edgeDensity X Y : ℝ) := by linarith
  have hd_le_one : (G.edgeDensity X Y : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one X Y
  have hε4 : ε < 1 / 4 := by linarith
  have hε1 : ε ≤ 1 := by linarith
  have hXne : X.Nonempty := by
    by_contra hXe; rw [not_nonempty_iff_eq_empty] at hXe; subst hXe; simp at hd_pos
  have hYne : Y.Nonempty := card_pos.mp (hcard ▸ hXne.card_pos)
  let d : ℝ := (G.edgeDensity X Y : ℝ)
  let BX := X.filter fun x ↦ (#(G.neighborFinset x ∩ Y) : ℝ) < (d - ε) * (Y.card : ℝ)
  let BY := Y.filter fun y ↦ (#(G.neighborFinset y ∩ X) : ℝ) < (d - ε) * (X.card : ℝ)
  have hBX_lt : (#BX : ℝ) < ε * (X.card : ℝ) := card_badDegree_lt G hcard hreg hε hε1 hXne
  have hBY_lt : (#BY : ℝ) < ε * (Y.card : ℝ) := by
    have hcomm : (G.edgeDensity Y X : ℝ) = d := by rw [G.edgeDensity_comm]
    simpa only [BY, hcomm] using card_badDegree_lt G hcard.symm hreg.symm hε hε1 hYne
  let m : ℕ := min (X \ BX).card (Y \ BY).card
  have hm_gt : (1 - ε) * (X.card : ℝ) < (m : ℝ) := by
    have h1 : (1 - ε) * (X.card : ℝ) < ((X \ BX).card : ℝ) := by
      rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_le_card (filter_subset _ _))]
      linarith
    have h2 : (1 - ε) * (X.card : ℝ) < ((Y \ BY).card : ℝ) := by
      rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_le_card (filter_subset _ _)),
        ← hcard]
      rw [← hcard] at hBY_lt; linarith
    rcases le_total (X \ BX).card (Y \ BY).card with hm | hm
    · rw [show m = (X \ BX).card from min_eq_left hm]; exact h1
    · rw [show m = (Y \ BY).card from min_eq_right hm]; exact h2
  obtain ⟨X', hX'sub, hX'card⟩ := exists_subset_card_eq (min_le_left (X \ BX).card (Y \ BY).card)
  obtain ⟨Y', hY'sub, hY'card⟩ := exists_subset_card_eq (min_le_right (X \ BX).card (Y \ BY).card)
  have hX'X : X' ⊆ X := hX'sub.trans sdiff_subset
  have hY'Y : Y' ⊆ Y := hY'sub.trans sdiff_subset
  have hm_eq : X'.card = Y'.card := hX'card.trans hY'card.symm
  have hm_gt' : (1 - ε) * (X.card : ℝ) < (X'.card : ℝ) := by rwa [hX'card]
  have hX'_eps : ε * (X.card : ℝ) ≤ (X'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hm_gt'.le
  have hY'_eps : ε * (Y.card : ℝ) ≤ (Y'.card : ℝ) := by rw [← hm_eq, ← hcard]; exact hX'_eps
  have hreg_pair := isSparseRegular_iff.mp hreg X' hX'X Y' hY'Y hX'_eps hY'_eps
  rw [G.sparseDensity_one, G.sparseDensity_one] at hreg_pair
  have hd'_lo : d - ε ≤ (G.edgeDensity X' Y' : ℝ) := by linarith [(abs_le.mp hreg_pair).1]
  have hd'_hi : (G.edgeDensity X' Y' : ℝ) ≤ d + ε := by linarith [(abs_le.mp hreg_pair).2]
  refine ⟨X', hX'X, Y', hY'Y, hm_eq, hm_gt', ⟨Disjoint.mono hX'X hY'Y hdisj, hm_eq, ?_, ?_, ?_⟩,
    hd'_lo⟩
  · rw [isSparseRegular_iff]; intro X'' hX'' Y'' hY'' hX''c hY''c
    have h13 : (1 : ℝ) ≤ 3 * (1 - ε) := by linarith
    have hsub_eps : ∀ {S S' S'' : Finset V}, S.card = X.card →
        (1 - ε) * (X.card : ℝ) < (S'.card : ℝ) → 3 * ε * (S'.card : ℝ) ≤ (S''.card : ℝ) →
        ε * (S.card : ℝ) ≤ (S''.card : ℝ) := fun {S S' S''} hS hS' hS'' ↦
      calc ε * (S.card : ℝ) = ε * (X.card : ℝ) := by rw [hS]
        _ ≤ (3 * (1 - ε)) * (ε * (X.card : ℝ)) := le_mul_of_one_le_left (by positivity) h13
        _ = 3 * ε * ((1 - ε) * (X.card : ℝ)) := by ring
        _ ≤ 3 * ε * (S'.card : ℝ) := by gcongr
        _ ≤ (S''.card : ℝ) := hS''
    have hreg'' := isSparseRegular_iff.mp hreg X'' (hX''.trans hX'X) Y'' (hY''.trans hY'Y)
      (hsub_eps rfl hm_gt' hX''c) (hsub_eps hcard.symm (by rwa [← hm_eq]) hY''c)
    rw [G.sparseDensity_one, G.sparseDensity_one] at hreg'' ⊢
    have htri : |(G.edgeDensity X'' Y'' : ℝ) - G.edgeDensity X' Y'| ≤
        |(G.edgeDensity X'' Y'' : ℝ) - d| + |(G.edgeDensity X' Y' : ℝ) - d| := by
      calc |(G.edgeDensity X'' Y'' : ℝ) - G.edgeDensity X' Y'|
          = |((G.edgeDensity X'' Y'' : ℝ) - d) - ((G.edgeDensity X' Y' : ℝ) - d)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    linarith
  · intro x hx
    have hx_good := mem_sdiff.mp (hX'sub hx)
    have hdegY : (d - ε) * (Y.card : ℝ) ≤ (#(G.neighborFinset x ∩ Y) : ℝ) := by
      by_contra! hlt; exact hx_good.2 (mem_filter.mpr ⟨hx_good.1, hlt⟩)
    exact super_deg_drop_side G hcard hX'X hY'Y (by rwa [← hm_eq]) hd'_hi (by linarith) hdegY
  · intro y hy
    have hy_good := mem_sdiff.mp (hY'sub hy)
    have hdegX : (d - ε) * (X.card : ℝ) ≤ (#(G.neighborFinset y ∩ X) : ℝ) := by
      by_contra! hlt; exact hy_good.2 (mem_filter.mpr ⟨hy_good.1, hlt⟩)
    rw [G.edgeDensity_comm X' Y']
    exact super_deg_drop_side G hcard.symm hY'Y hX'X (by rwa [← hcard])
      (by rw [G.edgeDensity_comm Y' X']; exact hd'_hi) (by linarith) hdegX

end LemmaSuper

/-! ### Section 4: Lemma `ARR` and Interval Edge Colorability -/

section LemmaARR

section ArrArrowSums

variable {m n : ℕ} {M : Type*} [AddCommMonoid M]

local notation "Arr" => Matrix.BipartiteFlowArrow m n

private lemma arr_sum_src_row (i : Fin m) (g : Arr .source (.row i) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

private lemma arr_sum_row_col (i : Fin m) (j : Fin n) (g : Arr (.row i) (.col j) → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

private lemma arr_sum_col_sink (j : Fin n) (g : Arr (.col j) .sink → M) :
    ∑ e, g e = g PUnit.unit := Fintype.sum_eq_single PUnit.unit fun ⟨⟩ h ↦ (h rfl).elim

private lemma arr_sum_src_col (j : Fin n) (g : Arr .source (.col j) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

private lemma arr_sum_src_sink (g : Arr .source .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

private lemma arr_sum_row_row (i i' : Fin m) (g : Arr (.row i) (.row i') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

private lemma arr_sum_row_sink (i : Fin m) (g : Arr (.row i) .sink → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

private lemma arr_sum_col_row (j : Fin n) (i : Fin m) (g : Arr (.col j) (.row i) → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

private lemma arr_sum_col_col (j j' : Fin n) (g : Arr (.col j) (.col j') → M) :
    ∑ e, g e = 0 := Fintype.sum_eq_zero g fun e ↦ nomatch e

end ArrArrowSums

private def arrCap {V : Type*} {X Y : Finset V} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (eX : Fin n ≃ {x // x ∈ X}) (eY : Fin n ≃ {y // y ∈ Y}) (k : ℕ) :
    TauCeti.Assignment (Matrix.BipartiteFlowArrow n n) ℤ := fun ⦃u v⦄ e ↦
  match u, v, e with
  | .source, .row _, _ => (k : ℤ)
  | .row i, .col j, _ => if G.Adj (eX i).val (eY j).val then 1 else 0
  | .col _, .sink, _ => (k : ℤ)

private lemma arrCap_nonneg {V : Type*} {X Y : Finset V} {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eX : Fin n ≃ {x // x ∈ X}) (eY : Fin n ≃ {y // y ∈ Y}) (k : ℕ) :
    0 ≤ arrCap G eX eY k := fun u v e ↦ by
  change 0 ≤ arrCap G eX eY k e
  cases u <;> cases v <;> cases e
  · exact Int.natCast_nonneg k
  · dsimp only [arrCap]; split_ifs <;> decide
  · exact Int.natCast_nonneg k

private lemma sum_ite_notMem_const {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (w : ℤ) : (∑ a : α, if a ∉ s then w else 0) = w * (sᶜ.card : ℤ) := by
  have hite (a : α) : (if a ∉ s then w else 0) = if a ∈ sᶜ then w else 0 := by
    by_cases ha : a ∈ s <;> simp [ha]
  simp_rw [hite, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

private lemma arrowSum_arrCap_cut {V : Type*} [DecidableEq V] {X Y : Finset V} {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eX : Fin n ≃ {x // x ∈ X}) (eY : Fin n ≃ {y // y ∈ Y}) (k : ℕ)
    (I J : Finset (Fin n)) :
    TauCeti.arrowSum (arrCap G eX eY k)
      (Matrix.bipartiteFlowCut I J) (Matrix.bipartiteFlowCut I J)ᶜ =
      (k : ℤ) * ((Iᶜ : Finset (Fin n)).card : ℤ) +
        (#(G.interedges (I.image fun i ↦ (eX i).val) (J.image fun j ↦ (eY j).val)) : ℤ) +
        (k : ℤ) * ((Jᶜ : Finset (Fin n)).card : ℤ) := by
  let A : Finset V := I.image fun i ↦ (eX i).val
  let B : Finset V := J.image fun j ↦ (eY j).val
  let Pij : Finset (Fin n × Fin n) := (I ×ˢ J).filter fun p ↦ G.Adj (eX p.1).val (eY p.2).val
  have hsum_Pij :
      (∑ i : Fin n, ∑ j : Fin n,
        if i ∈ I ∧ j ∈ J then (if G.Adj (eX i).val (eY j).val then (1 : ℤ) else 0) else 0) =
      (Pij.card : ℤ) := by
    rw [← Fintype.sum_prod_type']
    have hite (p : Fin n × Fin n) :
        (if p.1 ∈ I ∧ p.2 ∈ J then
          (if G.Adj (eX p.1).val (eY p.2).val then (1 : ℤ) else 0) else 0) =
        if p ∈ Pij then (1 : ℤ) else 0 := by
      simp only [Pij, mem_filter, mem_product]; split_ifs <;> simp_all
    simp_rw [hite, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hbij : Pij.card = #(G.interedges A B) := by
    refine Finset.card_bij (fun p _ ↦ ((eX p.1).val, (eY p.2).val)) ?_ ?_ ?_
    · intro p hp; rw [mem_filter, mem_product] at hp
      exact G.mem_interedges_iff.mpr
        ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2, hp.2⟩
    · intro _ _ _ _ hEq; rcases Prod.ext_iff.mp hEq with ⟨hx, hy⟩
      exact Prod.ext (eX.injective (Subtype.ext hx)) (eY.injective (Subtype.ext hy))
    · rintro ⟨u, v⟩ huv; rcases G.mem_interedges_iff.mp huv with ⟨huA, hvB, hadj⟩
      rcases mem_image.mp huA with ⟨i, hi, rfl⟩; rcases mem_image.mp hvB with ⟨j, hj, rfl⟩
      exact ⟨(i, j), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hadj⟩, rfl⟩
  have hmid :
      (∑ i : Fin n, ∑ j : Fin n,
        if i ∈ I ∧ ¬j ∉ J then arrCap G eX eY k (x := .row i) (y := .col j) .unit else 0) =
      (#(G.interedges A B) : ℤ) := by simpa only [not_not, arrCap, ← hbij] using hsum_Pij
  rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [Matrix.sum_bipartiteFlowVertex, mem_compl, Matrix.source_mem_bipartiteFlowCut,
    Matrix.sink_notMem_bipartiteFlowCut, Matrix.row_mem_bipartiteFlowCut,
    Matrix.col_mem_bipartiteFlowCut, not_true_eq_false, false_and, ↓reduceIte,
    not_false_eq_true, true_and, and_true, and_false, sum_const_zero, add_zero, zero_add,
    arr_sum_src_col, arr_sum_src_sink, arr_sum_row_row, arr_sum_row_sink, arr_sum_col_row,
    arr_sum_col_col, arr_sum_src_row, arr_sum_row_col, arr_sum_col_sink]
  have hsrc :
      (∑ i : Fin n, if i ∉ I then arrCap G eX eY k (x := .source) (y := .row i) .unit else 0) =
      (k : ℤ) * (Iᶜ.card : ℤ) := by
    simp_rw [arrCap]; exact sum_ite_notMem_const I (k : ℤ)
  have hsnk :
      (∑ j : Fin n, if j ∉ J then arrCap G eX eY k (x := .col j) (y := .sink) .unit else 0) =
      (k : ℤ) * (Jᶜ.card : ℤ) := by
    simp_rw [arrCap]; exact sum_ite_notMem_const J (k : ℤ)
  rw [hsrc, hsnk, hmid]

private lemma arr_small_side_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε d : ℝ} {k n : ℕ} {U W A B : Finset V}
    (hUW_eq : U.card = W.card) (hU_eq : U.card = n)
    (hdegU : ∀ u ∈ U, (d - ε) * (U.card : ℝ) ≤ (G.neighborFinset u ∩ W).card)
    (h2ε : 2 * ε < d) (hk_lt : (k : ℝ) < (d - ε) * (n : ℝ))
    (hAU : A ⊆ U) (hBW : B ⊆ W)
    (hsum : (n : ℝ) < (A.card : ℝ) + (B.card : ℝ)) (hAlt : (A.card : ℝ) < ε * (n : ℝ)) :
    (k : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤ (#(G.interedges A B) : ℝ) := by
  have hinter_ge :
      (A.card : ℝ) * ((d - ε) * (n : ℝ) - ((n : ℝ) - (B.card : ℝ))) ≤
        (#(G.interedges A B) : ℝ) := by
    rw [card_interedges_eq_sum_neighborFinset_inter]; push_cast
    have hpt : ∀ a ∈ A,
        (d - ε) * (n : ℝ) - ((n : ℝ) - (B.card : ℝ)) ≤
          (#(G.neighborFinset a ∩ B) : ℝ) := fun a ha ↦ by
      have hsub : G.neighborFinset a ∩ W ⊆ (G.neighborFinset a ∩ B) ∪ (W \ B) := fun w hw ↦ by
        rcases mem_inter.mp hw with ⟨hwN, hwW⟩
        by_cases hwB : w ∈ B
        · exact mem_union_left _ (mem_inter.mpr ⟨hwN, hwB⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwW, hwB⟩)
      have hcard_r : (#(G.neighborFinset a ∩ W) : ℝ) ≤
          (#(G.neighborFinset a ∩ B) : ℝ) + (#(W \ B) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      have hsdiff_r : (#(W \ B) : ℝ) = (n : ℝ) - (B.card : ℝ) := by
        rw [card_sdiff_of_subset hBW, Nat.cast_sub (card_le_card hBW), ← hUW_eq, hU_eq]
      have hda := hdegU a (hAU ha); rw [hU_eq] at hda; linarith
    calc (A.card : ℝ) * ((d - ε) * (n : ℝ) - ((n : ℝ) - (B.card : ℝ)))
        = ∑ _a ∈ A, ((d - ε) * (n : ℝ) - ((n : ℝ) - (B.card : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ A, (#(G.neighborFinset a ∩ B) : ℝ) := sum_le_sum hpt
  have hBle : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hU_eq ▸ hUW_eq ▸ card_le_card hBW)
  have hAn : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hA_lt_d : (A.card : ℝ) < (d - ε) * (n : ℝ) := by
    have : ε * (n : ℝ) ≤ (d - ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have halg : (k : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤
      (A.card : ℝ) * ((d - ε) * (n : ℝ) - ((n : ℝ) - (B.card : ℝ))) := by
    rcases le_or_gt (A.card : ℝ) (k : ℝ) with hAk | hkA <;> nlinarith
  exact halg.trans hinter_ge

private lemma arr_cut_real_ineq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] {ε : ℝ} {X Y : Finset V}
    (hSR : G.IsSuperRegularPair ε X Y) (hε : 0 < ε) (hd : 2 * ε < (G.edgeDensity X Y : ℝ))
    (hk_le_n : Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (X.card : ℝ)) ≤ X.card)
    {A B : Finset V} (hAX : A ⊆ X) (hBY : B ⊆ Y) :
    (Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (X.card : ℝ)) : ℝ) *
      ((A.card : ℝ) + (B.card : ℝ) - (X.card : ℝ)) ≤ (#(G.interedges A B) : ℝ) := by
  let k : ℕ := Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (X.card : ℝ))
  let n : ℕ := X.card
  let d : ℝ := (G.edgeDensity X Y : ℝ)
  change (k : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤ (#(G.interedges A B) : ℝ)
  have hAle_r : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast card_le_card hAX
  have hBle_r : (B.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hSR.card_eq ▸ card_le_card hBY)
  by_cases hab_le : (A.card : ℝ) + (B.card : ℝ) ≤ (n : ℝ)
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
      (Nat.cast_nonneg _)
  push Not at hab_le
  have hApos : 0 < A.card := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (A.card : ℝ))
  have hBpos : 0 < B.card := Nat.cast_pos.mp (by linarith : (0 : ℝ) < (B.card : ℝ))
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hApos (card_le_card hAX))
  by_cases hsmall : ε * (n : ℝ) < 1
  · have hadj_all : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
      have ha_eps : ε * (X.card : ℝ) ≤ ({a} : Finset V).card := by simpa using hsmall.le
      have hb_eps : ε * (Y.card : ℝ) ≤ ({b} : Finset V).card := by
        rw [← hSR.card_eq]; simpa using hsmall.le
      have hreg_ab := isSparseRegular_iff.mp hSR.isSparseRegular {a}
        (singleton_subset_iff.mpr (hAX ha)) {b} (singleton_subset_iff.mpr (hBY hb)) ha_eps hb_eps
      rw [G.sparseDensity_one, G.sparseDensity_one] at hreg_ab
      have hdens_pos : 0 < (G.edgeDensity {a} {b} : ℝ) := by
        have h1 : d - ε ≤ (G.edgeDensity {a} {b} : ℝ) := by linarith [(abs_le.mp hreg_ab).1]
        linarith
      by_contra hnot
      have hemp : G.interedges {a} {b} = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro ⟨u, v⟩ huv; rcases G.mem_interedges_iff.mp huv with ⟨hu, hv, hadj⟩
        rw [mem_singleton] at hu hv; exact hnot (hu ▸ hv ▸ hadj)
      simp [edgeDensity_def, hemp] at hdens_pos
    have hinter_eq : G.interedges A B = A ×ˢ B := by
      ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product]
      exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, hadj_all a ha b hb⟩⟩
    have hinter_r : (#(G.interedges A B) : ℝ) = (A.card : ℝ) * (B.card : ℝ) := by
      rw [hinter_eq, card_product, Nat.cast_mul]
    have hquad :
        (n : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      nlinarith
    have hk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hkn : (k : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤
        (n : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_r (by linarith)
    linarith
  · push Not at hsmall
    have hk_lt : (k : ℝ) < (d - ε) * (n : ℝ) := by
      have hceil_lt : (k : ℝ) < (d - 2 * ε) * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (by linarith) hn_pos_r.le)
      linarith
    by_cases hAlt : (A.card : ℝ) < ε * (n : ℝ)
    · exact arr_small_side_bound G hSR.card_eq rfl (fun u hu ↦ hSR.deg_left hu) hd hk_lt
        hAX hBY hab_le hAlt
    push Not at hAlt
    by_cases hBlt : (B.card : ℝ) < ε * (n : ℝ)
    · have : Std.Symm G.Adj := G.symm
      rw [show #(G.interedges A B) = #(G.interedges B A) by
        simpa only [SimpleGraph.interedges] using Rel.card_interedges_comm (r := G.Adj) A B,
        add_comm (A.card : ℝ) (B.card : ℝ)]
      exact arr_small_side_bound G hSR.card_eq.symm hSR.card_eq.symm
        (fun y hy ↦ hSR.deg_right hy) hd hk_lt hBY hAX (by linarith) hBlt
    push Not at hBlt
    have hB_eps : ε * (Y.card : ℝ) ≤ (B.card : ℝ) := by rwa [← hSR.card_eq]
    have hreg_AB := isSparseRegular_iff.mp hSR.isSparseRegular A hAX B hBY hAlt hB_eps
    rw [G.sparseDensity_one, G.sparseDensity_one] at hreg_AB
    have hd_AB : d - ε ≤ (G.edgeDensity A B : ℝ) := by linarith [(abs_le.mp hreg_AB).1]
    have hinter_r : (#(G.interedges A B) : ℝ) =
        (G.edgeDensity A B : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) := by
      rw [edgeDensity_def]; push_cast
      have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hApos) (Nat.cast_pos.mpr hBpos)
      field_simp [hpos.ne']
    have hquad :
        (n : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤ (A.card : ℝ) * (B.card : ℝ) := by
      nlinarith
    have h1 : (d - ε) * ((n : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ))) ≤
        (d - ε) * ((A.card : ℝ) * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hquad (by linarith)
    have h2 : (d - ε) * ((A.card : ℝ) * (B.card : ℝ)) ≤
        (G.edgeDensity A B : ℝ) * ((A.card : ℝ) * (B.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hd_AB (by positivity)
    have h3 : (k : ℝ) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) ≤
        ((d - ε) * (n : ℝ)) * ((A.card : ℝ) + (B.card : ℝ) - (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_lt.le (by linarith)
    linarith

private lemma sum_zero_one_eq_card_filter_eq_one {n : ℕ} (g : Fin n → ℤ)
    (hg : ∀ i, g i = 0 ∨ g i = 1) :
    ∑ i : Fin n, g i = ((Finset.univ.filter fun i ↦ g i = 1).card : ℤ) := by
  let S₁ := Finset.univ.filter fun i ↦ g i = 1
  rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun i ↦ g i = 1)]
  have h1 : ∑ i ∈ S₁, g i = (S₁.card : ℤ) := by
    calc ∑ i ∈ S₁, g i = ∑ _i ∈ S₁, (1 : ℤ) := sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      _ = (S₁.card : ℤ) := by simp
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ g i = 1), g i = 0 :=
    sum_eq_zero fun i hi ↦ (hg i).resolve_right (mem_filter.mp hi).2
  change (∑ i ∈ S₁, g i) + (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ g i = 1), g i) = (S₁.card : ℤ)
  rw [h1, h0, add_zero]

/-- **Lemma `ARR` (Alon–Rödl–Ruciński `k`-regular bipartite spanning subgraph)**: if
`G.IsSuperRegularPair ε X Y` holds with `0 < ε` and `2 * ε < d_G(X, Y)`, then for
`k = ⌈(d_G(X, Y) - 2 * ε) * |X|⌉`, `G` contains a spanning bipartite `k`-regular subgraph `H ≤ G`
supported between `X` and `Y` and isolated outside `X ∪ Y`. -/
theorem exists_kRegular_spanning_subgraph_of_isSuperRegularPair {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {X Y : Finset V}
    (hSR : G.IsSuperRegularPair ε X Y) (hε : 0 < ε) (hd : 2 * ε < (G.edgeDensity X Y : ℝ)) :
    let k := Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (X.card : ℝ))
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ (∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      (∀ v ∈ X ∪ Y, H.degree v = k) ∧ (∀ v ∉ X ∪ Y, H.IsIsolated v) := by
  intro k
  let n : ℕ := X.card
  let d : ℝ := (G.edgeDensity X Y : ℝ)
  have hd_pos : 0 < d := by linarith
  have hd_le_one : d ≤ 1 := by
    dsimp only [d]; exact (Rat.cast_le.mpr (G.edgeDensity_le_one X Y)).trans_eq Rat.cast_one
  have hk_le_n : k ≤ n := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  let eX : Fin n ≃ {x // x ∈ X} := X.equivFin.symm
  let eY : Fin n ≃ {y // y ∈ Y} := (Y.equivFin.trans (finCongr hSR.card_eq.symm)).symm
  let cap := arrCap G eX eY k
  obtain ⟨f, S, hs, ht, hfS⟩ := TauCeti.Flow.exists_val_eq_arrowSum
    (show (Matrix.BipartiteFlowVertex.source : Matrix.BipartiteFlowVertex n n) ≠ .sink from
      fun h ↦ nomatch h)
    (arrCap_nonneg G eX eY k)
  have hval_le : f.val ≤ (k : ℤ) * (n : ℤ) := by
    have hcut := f.val_le_arrowSum (S := Matrix.bipartiteFlowCut (∅ : Finset (Fin n)) univ)
      (Matrix.source_mem_bipartiteFlowCut _ _) (Matrix.sink_notMem_bipartiteFlowCut _ _)
    rw [arrowSum_arrCap_cut] at hcut; simpa [mul_comm] using hcut
  have hval_ge : (k : ℤ) * (n : ℤ) ≤ f.val := by
    set I : Finset (Fin n) := univ.filter fun i ↦ Matrix.BipartiteFlowVertex.row i ∈ S
    set J : Finset (Fin n) := univ.filter fun j ↦ Matrix.BipartiteFlowVertex.col j ∉ S
    rw [hfS, Matrix.eq_bipartiteFlowCut hs ht, arrowSum_arrCap_cut]
    let A : Finset V := I.image fun i ↦ (eX i).val
    let B : Finset V := J.image fun j ↦ (eY j).val
    have hAX : A ⊆ X := fun x hx ↦ by rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (eX i).property
    have hBY : B ⊆ Y := fun y hy ↦ by rcases mem_image.mp hy with ⟨j, _, rfl⟩; exact (eY j).property
    have hA_card : A.card = I.card :=
      card_image_of_injective I fun _ _ hEq ↦ eX.injective (Subtype.ext hEq)
    have hB_card : B.card = J.card :=
      card_image_of_injective J fun _ _ hEq ↦ eY.injective (Subtype.ext hEq)
    have hIc : (Iᶜ.card : ℝ) = (n : ℝ) - (A.card : ℝ) := by
      rw [card_compl, Fintype.card_fin, ← hA_card,
        Nat.cast_sub (hA_card ▸ (card_le_univ I).trans_eq (Fintype.card_fin n))]
    have hJc : (Jᶜ.card : ℝ) = (n : ℝ) - (B.card : ℝ) := by
      rw [card_compl, Fintype.card_fin, ← hB_card,
        Nat.cast_sub (hB_card ▸ (card_le_univ J).trans_eq (Fintype.card_fin n))]
    have hineq := arr_cut_real_ineq G hSR hε hd hk_le_n hAX hBY
    have hreal : ((k : ℤ) * (n : ℤ) : ℝ) ≤
        ((k : ℤ) * (Iᶜ.card : ℤ) + (#(G.interedges A B) : ℤ) + (k : ℤ) * (Jᶜ.card : ℤ) : ℝ) := by
      push_cast; rw [hIc, hJc]
      change (k : ℝ) * (n : ℝ) ≤
        (k : ℝ) * ((n : ℝ) - (A.card : ℝ)) + (#(G.interedges A B) : ℝ) +
        (k : ℝ) * ((n : ℝ) - (B.card : ℝ))
      linarith
    exact_mod_cast hreal
  have hval_eq : f.val = (k : ℤ) * (n : ℤ) := le_antisymm hval_le hval_ge
  have hval_src : f.val = ∑ i : Fin n, f.toFun (x := .source) (y := .row i) .unit := by
    have hsrc := f.excessAt_source; rw [Matrix.excessAt_bipartiteFlow_source] at hsrc
    exact neg_inj.mp hsrc.symm
  have hval_snk : f.val = ∑ j : Fin n, f.toFun (x := .col j) (y := .sink) .unit := by
    rw [TauCeti.BoundedFlow.val_def, Matrix.excessAt_bipartiteFlow_sink]
  have hsrc_sat : ∀ i : Fin n, f.toFun (x := .source) (y := .row i) .unit = (k : ℤ) := fun i ↦ by
    have hsum_k : (∑ _i : Fin n, (k : ℤ)) = (k : ℤ) * (n : ℤ) := by simp [sum_const, mul_comm]
    exact (sum_eq_sum_iff_of_le (s := univ) fun i' _ ↦
      f.le_upper (x := .source) (y := .row i') .unit).mp
      (hval_src.symm.trans (hval_eq.trans hsum_k.symm)) i (mem_univ i)
  have hsnk_sat : ∀ j : Fin n, f.toFun (x := .col j) (y := .sink) .unit = (k : ℤ) := fun j ↦ by
    have hsum_k : (∑ _j : Fin n, (k : ℤ)) = (k : ℤ) * (n : ℤ) := by simp [sum_const, mul_comm]
    exact (sum_eq_sum_iff_of_le (s := univ) fun j' _ ↦
      f.le_upper (x := .col j') (y := .sink) .unit).mp
      (hval_snk.symm.trans (hval_eq.trans hsum_k.symm)) j (mem_univ j)
  have hrow_sum : ∀ i : Fin n,
      ∑ j : Fin n, f.toFun (x := .row i) (y := .col j) .unit = (k : ℤ) := fun i ↦ by
    have hc := f.conserve (.row i) (by simp) (by simp)
    rw [Matrix.excessAt_bipartiteFlow_row, hsrc_sat i] at hc
    exact (sub_eq_zero.mp hc).symm
  have hcol_sum : ∀ j : Fin n,
      ∑ i : Fin n, f.toFun (x := .row i) (y := .col j) .unit = (k : ℤ) := fun j ↦ by
    have hc := f.conserve (.col j) (by simp) (by simp)
    rw [Matrix.excessAt_bipartiteFlow_col, hsnk_sat j] at hc
    exact sub_eq_zero.mp hc
  have hzero_one : ∀ i j : Fin n,
      f.toFun (x := .row i) (y := .col j) .unit = 0 ∨
      f.toFun (x := .row i) (y := .col j) .unit = 1 := fun i j ↦ by
    have hlo := f.nonneg (x := .row i) (y := .col j) .unit
    have hhi : f.toFun (x := .row i) (y := .col j) .unit ≤ 1 :=
      (f.le_upper (x := .row i) (y := .col j) .unit).trans
        (by dsimp only [cap, arrCap]; split_ifs <;> decide)
    omega
  let hasEdge : V → V → Prop := fun u v ↦
    if hu : u ∈ X then
      if hv : v ∈ Y then
        f.toFun (x := .row (eX.symm ⟨u, hu⟩)) (y := .col (eY.symm ⟨v, hv⟩)) .unit = 1
      else False
    else False
  have hasEdge_mem : ∀ {u v}, hasEdge u v → u ∈ X ∧ v ∈ Y := fun {u v} h ↦ by
    dsimp only [hasEdge] at h; split_ifs at h with hu hv; exact ⟨hu, hv⟩
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ hasEdge u v ∨ hasEdge v u
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by
        rcases h with h | h <;> obtain ⟨huX, huY⟩ := hasEdge_mem h <;>
          exact Finset.disjoint_left.mp hSR.disjoint huX huY⟩ }
  have : DecidableRel H.Adj := fun u v ↦ inferInstanceAs (Decidable (hasEdge u v ∨ hasEdge v u))
  refine ⟨H, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have hedge : ∀ {a b}, hasEdge a b → G.Adj a b := fun {a b} h ↦ by
      dsimp only [hasEdge] at h; split_ifs at h with ha hb
      have hhi := f.le_upper (x := .row (eX.symm ⟨a, ha⟩)) (y := .col (eY.symm ⟨b, hb⟩)) .unit
      rw [h] at hhi; dsimp only [cap, arrCap] at hhi
      have hXeq : (eX (eX.symm ⟨a, ha⟩)).val = a := by simp
      have hYeq : (eY (eY.symm ⟨b, hb⟩)).val = b := by simp
      rw [hXeq, hYeq] at hhi
      by_contra hnot; split_ifs at hhi with h
      · exact absurd h hnot
      · exact absurd hhi (by decide)
    rcases huv with h | h <;> [exact hedge h; exact (hedge h).symm]
  · intro u v huv; rcases huv with h | h <;>
      [exact Or.inl (hasEdge_mem h); exact Or.inr (hasEdge_mem h).symm]
  · intro v hv
    rcases mem_union.mp hv with hvX | hvY
    · have hvY : v ∉ Y := Finset.disjoint_left.mp hSR.disjoint hvX
      let i := eX.symm ⟨v, hvX⟩
      have hbij : (H.neighborFinset v).card =
          (Finset.univ.filter fun j : Fin n ↦
            f.toFun (x := .row i) (y := .col j) .unit = 1).card :=
        Finset.card_bij
          (fun w hw ↦ eY.symm ⟨w, by
            rcases (mem_neighborFinset _ _ _).mp hw with h | h
            · exact (hasEdge_mem h).2
            · exact False.elim (hvY (hasEdge_mem h).2)⟩)
          (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, by
            rcases (mem_neighborFinset _ _ _).mp hw with h | h
            · dsimp only [hasEdge] at h; split_ifs at h; exact h
            · exact False.elim (hvY (hasEdge_mem h).2)⟩)
          (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eY.symm.injective hEq))
          (fun j hj ↦ ⟨(eY j).val, (mem_neighborFinset _ _ _).mpr (Or.inl (by
            dsimp only [hasEdge]; simp only [hvX, (eY j).property, ↓reduceDIte]
            rw [Subtype.coe_eta, eY.symm_apply_apply]; exact (mem_filter.mp hj).2)), by simp⟩)
      rw [← card_neighborFinset_eq_degree, hbij]
      exact Nat.cast_injective (R := ℤ) ((sum_zero_one_eq_card_filter_eq_one
        (fun j ↦ f.toFun (x := .row i) (y := .col j) .unit) (hzero_one i)).symm.trans
        (hrow_sum i))
    · have hvX : v ∉ X := Finset.disjoint_right.mp hSR.disjoint hvY
      let j := eY.symm ⟨v, hvY⟩
      have hbij : (H.neighborFinset v).card =
          (Finset.univ.filter fun i : Fin n ↦
            f.toFun (x := .row i) (y := .col j) .unit = 1).card :=
        Finset.card_bij
          (fun w hw ↦ eX.symm ⟨w, by
            rcases (mem_neighborFinset _ _ _).mp hw with h | h
            · exact False.elim (hvX (hasEdge_mem h).1)
            · exact (hasEdge_mem h).1⟩)
          (fun w hw ↦ mem_filter.mpr ⟨mem_univ _, by
            rcases (mem_neighborFinset _ _ _).mp hw with h | h
            · exact False.elim (hvX (hasEdge_mem h).1)
            · dsimp only [hasEdge] at h; split_ifs at h; exact h⟩)
          (fun _ _ _ _ hEq ↦ congrArg Subtype.val (eX.symm.injective hEq))
          (fun i hi ↦ ⟨(eX i).val, (mem_neighborFinset _ _ _).mpr (Or.inr (by
            dsimp only [hasEdge]; simp only [(eX i).property, hvY, ↓reduceDIte]
            rw [Subtype.coe_eta, eX.symm_apply_apply]; exact (mem_filter.mp hi).2)), by simp⟩)
      rw [← card_neighborFinset_eq_degree, hbij]
      exact Nat.cast_injective (R := ℤ) ((sum_zero_one_eq_card_filter_eq_one
        (fun i ↦ f.toFun (x := .row i) (y := .col j) .unit)
        (fun i ↦ hzero_one i j)).symm.trans (hcol_sum j))
  · intro v hv w hw
    rcases hw with h | h <;> [exact hv (mem_union_left _ (hasEdge_mem h).1);
      exact hv (mem_union_right _ (hasEdge_mem h).2)]

/-- **Interval edge colorability of balanced regular bipartite subgraphs**: if `H : SimpleGraph V`
is bipartite on `(X, Y)`, `k`-regular on `X ∪ Y` with `0 < k` and `(X ∪ Y).Nonempty`, and
isolated outside `X ∪ Y`, then `H` is interval edge colorable (`H.IsIntervalColorable`), proved
by restricting to `H.induce (X ∪ Y)` via `IsBipartite.chromaticNumber_lineGraph_eq_maxDegree`
and `IsRegularOfDegree.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree`. -/
theorem isIntervalColorable_of_isRegular_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {X Y : Finset V} {k : ℕ}
    (hdisj : Disjoint X Y)
    (hbip : ∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    (hreg : ∀ v ∈ X ∪ Y, H.degree v = k) (hk : 0 < k) (hne : (X ∪ Y).Nonempty)
    (hiso : ∀ v ∉ X ∪ Y, H.IsIsolated v) :
    H.IsIntervalColorable := by
  classical
  let S : Set V := ((X ∪ Y : Finset V) : Set V)
  let H' : SimpleGraph S := H.induce S
  have : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hH'bw : H'.IsBipartiteWith {x : S | x.val ∈ X} {y : S | y.val ∈ Y} :=
    ⟨Set.disjoint_left.mpr fun _ hxX hxY ↦ Finset.disjoint_left.mp hdisj hxX hxY,
      fun {x y} hadj ↦ hbip x.val y.val hadj⟩
  have hH'bip : H'.IsBipartite := isBipartite_iff_exists_isBipartiteWith.mpr ⟨_, _, hH'bw⟩
  have hH'reg : H'.IsRegularOfDegree k := fun x ↦ by
    have hdeg_eq : H'.degree x = H.degree x.val := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.val)
        (fun y hy ↦ (mem_neighborFinset H x.val y.val).mpr ((mem_neighborFinset H' x y).mp hy))
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) fun w hw ↦ ?_
      rw [mem_neighborFinset] at hw
      have hwS : w ∈ S := by by_contra hwNot; exact hiso w hwNot x.val hw.symm
      exact ⟨⟨w, hwS⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩
    exact hdeg_eq.trans (hreg x.val x.property)
  obtain ⟨t, ht, C', hC'⟩ :=
    (hH'reg.isIntervalColorable_iff_chromaticNumber_lineGraph_eq_maxDegree hk).mpr
      hH'bip.chromaticNumber_lineGraph_eq_maxDegree
  let f : H' →g H := (Embedding.induce S).toHom
  have hadj_mem : ∀ {u v}, H.Adj u v → u ∈ S ∧ v ∈ S := fun {u v} huv ↦
    ⟨by by_contra hu; exact hiso u hu v huv, by by_contra hv; exact hiso v hv u huv.symm⟩
  have hbij : Function.Bijective f.mapEdgeSet := by
    refine ⟨?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ hEq
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have h' : s(u₁.val, v₁.val) = s(u₂.val, v₂.val) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu := Subtype.ext h1; have hv := Subtype.ext h2; subst hu hv; rfl
      · have hu := Subtype.ext h1; have hv := Subtype.ext h2; subst hu hv
        exact Subtype.ext Sym2.eq_swap
    · induction e using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := hadj_mem he; exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), he⟩, rfl⟩
  let eEquiv : H'.edgeSet ≃ H.edgeSet := Equiv.ofBijective f.mapEdgeSet hbij
  let C : H.EdgeLabeling ℕ := C' ∘ eEquiv.symm
  have hC_get : ∀ {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : H.Adj u v),
      C ⟨s(u, v), h⟩ = C' ⟨s(⟨u, hu⟩, ⟨v, hv⟩), h⟩ := fun {u v} hu hv h ↦ by
    have hmap : eEquiv ⟨s(⟨u, hu⟩, ⟨v, hv⟩), h⟩ = ⟨s(u, v), h⟩ := rfl
    change C' (eEquiv.symm ⟨s(u, v), h⟩) = C' ⟨s(⟨u, hu⟩, ⟨v, hv⟩), h⟩
    rw [← hmap, eEquiv.symm_apply_apply]
  have hproper : H.IsProperEdgeColoring C := by
    rw [isProperEdgeColoring_iff_forall_adj]; intro v w₁ w₂ h₁ h₂ hcol
    obtain ⟨hv, hw₁⟩ := hadj_mem h₁; obtain ⟨_, hw₂⟩ := hadj_mem h₂
    have hcol' : C' ⟨s(⟨v, hv⟩, ⟨w₁, hw₁⟩), h₁⟩ = C' ⟨s(⟨v, hv⟩, ⟨w₂, hw₂⟩), h₂⟩ := by
      rw [← hC_get hv hw₁ h₁, ← hC_get hv hw₂ h₂]; exact hcol
    exact congrArg Subtype.val (isProperEdgeColoring_iff_forall_adj.mp hC'.isProperEdgeColoring
      ⟨v, hv⟩ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h₁ h₂ hcol')
  have hrange : ∃ c₁ : ℕ, Set.range C = Set.Ico c₁ (c₁ + t) := by
    obtain ⟨c₁, hc₁⟩ := hC'.exists_range_eq_Ico
    exact ⟨c₁, hc₁ ▸ eEquiv.symm.surjective.range_comp C'⟩
  have hord : ∀ v : V, Set.OrdConnected (C.incidentColorSet v) := fun v ↦ by
    by_cases hv : v ∈ S
    · have hinc : C.incidentColorSet v = C'.incidentColorSet ⟨v, hv⟩ := by
        ext c; simp only [EdgeLabeling.mem_incidentColorSet_iff]; constructor
        · rintro ⟨w, hw, rfl⟩; have hwS := (hadj_mem hw).2
          exact ⟨⟨w, hwS⟩, hw, (hC_get hv hwS hw).symm⟩
        · rintro ⟨⟨w, hwS⟩, hw, rfl⟩; exact ⟨w, hw, hC_get hv hwS hw⟩
      rw [hinc]; exact hC'.ordConnected_incidentColorSet ⟨v, hv⟩
    · have hemp : C.incidentColorSet v = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]; rintro c ⟨w, hw, _⟩; exact hiso v hv w hw
      rw [hemp]; exact Set.ordConnected_empty
  exact ⟨t, ht, C, hproper, hrange, hord⟩

/-- Combined **ARR + interval edge-colorability corollary**: every balanced `ε`-super-regular pair
`(X, Y)` with `0 < ε` and `2 * ε < d_G(X, Y)` contains a spanning `k`-regular bipartite
subgraph `H ≤ G` with `k = ⌈(d_G(X, Y) - 2 * ε) * |X|⌉` that is interval edge colorable. -/
theorem exists_intervalColorable_kRegular_spanning_subgraph_of_isSuperRegularPair
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {X Y : Finset V} (hSR : G.IsSuperRegularPair ε X Y) (hε : 0 < ε)
    (hd : 2 * ε < (G.edgeDensity X Y : ℝ)) :
    let k := Nat.ceil (((G.edgeDensity X Y : ℝ) - 2 * ε) * (X.card : ℝ))
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ (∀ u v, H.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) ∧
      (∀ v ∈ X ∪ Y, H.degree v = k) ∧ (∀ v ∉ X ∪ Y, H.IsIsolated v) ∧
      H.IsIntervalColorable := by
  intro k
  obtain ⟨H, instH, hHG, hbip, hdeg, hiso⟩ :=
    exists_kRegular_spanning_subgraph_of_isSuperRegularPair G hSR hε hd
  have hd_pos : 0 < (G.edgeDensity X Y : ℝ) := by linarith
  have hXne : X.Nonempty := by
    by_contra hXe; rw [not_nonempty_iff_eq_empty] at hXe; subst hXe; simp at hd_pos
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos (by linarith) (Nat.cast_pos.mpr hXne.card_pos))
  exact ⟨H, instH, hHG, hbip, hdeg, hiso, isIntervalColorable_of_isRegular_bipartite
    hSR.disjoint hbip hdeg hk_pos (hXne.mono subset_union_left) hiso⟩

end LemmaARR

/-! ### Section 5: Non-Vacuity, Negative, and Sharpness Witnesses -/

section Witnesses

/-- Complete bipartite graph $K_{2, 2}$ on `Fin 4` between `{0, 1}` and `{2, 3}`. -/
def k22GraphFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u ∈ ({0, 1} : Finset (Fin 4)) ∧ v ∈ ({2, 3} : Finset (Fin 4))) ∨
    (v ∈ ({0, 1} : Finset (Fin 4)) ∧ u ∈ ({2, 3} : Finset (Fin 4)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> revert u <;> decide⟩

instance instDecidableRelK22GraphFin4 : DecidableRel k22GraphFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u ∈ ({0, 1} : Finset (Fin 4)) ∧ v ∈ ({2, 3} : Finset (Fin 4))) ∨
      (v ∈ ({0, 1} : Finset (Fin 4)) ∧ u ∈ ({2, 3} : Finset (Fin 4)))))

/-- $K_{2, 2}$ minus the edge `{1, 3}` on `Fin 4`. -/
def k22MinusEdgeFin4 : SimpleGraph (Fin 4) where
  Adj u v := k22GraphFin4.Adj u v ∧ s(u, v) ≠ s(1, 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun u h ↦ k22GraphFin4.loopless.irrefl u h.1⟩

instance instDecidableRelK22MinusEdgeFin4 : DecidableRel k22MinusEdgeFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (k22GraphFin4.Adj u v ∧ s(u, v) ≠ s(1, 3)))

private lemma edgeDensity_k22GraphFin4 :
    k22GraphFin4.edgeDensity ({0, 1} : Finset (Fin 4)) {2, 3} = 1 := by
  have hinter : k22GraphFin4.interedges ({0, 1} : Finset (Fin 4)) {2, 3} =
      ({0, 1} : Finset (Fin 4)) ×ˢ ({2, 3} : Finset (Fin 4)) := by
    ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product]
    exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, Or.inl ⟨ha, hb⟩⟩⟩
  rw [edgeDensity_def, hinter, card_product]; norm_num

/-- Positive witness: $K_{2, 2}$ on `Fin 4` is `(1 / 4)`-super-regular on `({0, 1}, {2, 3})`. -/
theorem isSuperRegularPair_k22GraphFin4 :
    Nontrivial (Fin 4) ∧
      k22GraphFin4.IsSuperRegularPair (1 / 4) ({0, 1} : Finset (Fin 4)) {2, 3} := by
  refine ⟨inferInstance, by decide, by decide, ?_, ?_, ?_⟩
  · rw [isSparseRegular_iff]; intro X' hX' Y' hY' hXc hYc
    have hne2 : ∀ {S T : Finset (Fin 4)}, T.card = 2 →
        (1 / 4 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) → S.Nonempty := fun hT hS ↦
      card_pos.mp (by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, hT] at hS; norm_num at hS)
    have hXne := hne2 (by decide : ({0, 1} : Finset (Fin 4)).card = 2) hXc
    have hYne := hne2 (by decide : ({2, 3} : Finset (Fin 4)).card = 2) hYc
    have hinter : k22GraphFin4.interedges X' Y' = X' ×ˢ Y' := by
      ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product]
      exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, Or.inl ⟨hX' ha, hY' hb⟩⟩⟩
    have hd1 : k22GraphFin4.edgeDensity X' Y' = 1 := by
      rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hXne.card_pos.ne')
        (Nat.cast_ne_zero.mpr hYne.card_pos.ne')
    rw [k22GraphFin4.sparseDensity_one, k22GraphFin4.sparseDensity_one,
      hd1, edgeDensity_k22GraphFin4, sub_self, abs_zero]; norm_num
  · intro x hx; rw [edgeDensity_k22GraphFin4]
    fin_cases x <;> simp at hx ⊢ <;> norm_num [k22GraphFin4]
  · intro y hy; rw [edgeDensity_k22GraphFin4]
    fin_cases y <;> simp at hy ⊢ <;> norm_num [k22GraphFin4]

/-- Negative witness: $K_{2, 2}$ minus one edge `{1, 3}` on `Fin 4` is not `(1 / 4)`-super-regular
on `({0, 1}, {2, 3})`. -/
theorem not_isSuperRegularPair_k22MinusEdgeFin4 :
    Nontrivial (Fin 4) ∧
      ¬ k22MinusEdgeFin4.IsSuperRegularPair (1 / 4) ({0, 1} : Finset (Fin 4)) {2, 3} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hreg := isSparseRegular_iff.mp h.isSparseRegular {1} (by decide) {3} (by decide)
    (by norm_num) (by norm_num)
  rw [k22MinusEdgeFin4.sparseDensity_one, k22MinusEdgeFin4.sparseDensity_one] at hreg
  have hd1 : k22MinusEdgeFin4.edgeDensity {1} {3} = 0 := by
    have hemp : k22MinusEdgeFin4.interedges {1} {3} = ∅ := by
      rw [eq_empty_iff_forall_notMem]; rintro ⟨a, b⟩ hab
      rcases k22MinusEdgeFin4.mem_interedges_iff.mp hab with ⟨ha, hb, hadj⟩
      rw [mem_singleton] at ha hb; subst ha; subst hb; exact hadj.2 rfl
    simp [edgeDensity_def, hemp]
  have hd2 : k22MinusEdgeFin4.edgeDensity {0, 1} {2, 3} = 3 / 4 := by
    have hinter : k22MinusEdgeFin4.interedges {0, 1} {2, 3} = {(0, 2), (0, 3), (1, 2)} := by
      ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_insert, mem_singleton, Prod.mk.injEq]
      fin_cases a <;> fin_cases b <;> decide
    rw [edgeDensity_def, hinter]; norm_num
  rw [hd1, hd2] at hreg; norm_num at hreg

/-- $K_{4, 4}$ on `Fin 8` between `{0, 1, 2, 3}` and `{4, 5, 6, 7}` minus all edges incident to
vertex `0`. -/
def k44MinusStarFin8 : SimpleGraph (Fin 8) where
  Adj u v :=
    ((u.val = 1 ∨ u.val = 2 ∨ u.val = 3) ∧ 4 ≤ v.val) ∨
    ((v.val = 1 ∨ v.val = 2 ∨ v.val = 3) ∧ 4 ≤ u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelK44MinusStarFin8 : DecidableRel k44MinusStarFin8.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (((u.val = 1 ∨ u.val = 2 ∨ u.val = 3) ∧ 4 ≤ v.val) ∨
      ((v.val = 1 ∨ v.val = 2 ∨ v.val = 3) ∧ 4 ≤ u.val)))

/-- Degree-condition sharpness witness: `k44MinusStarFin8` is `(1 / 3, 1)`-sparse-regular on
`({0, 1, 2, 3}, {4, 5, 6, 7})`, yet fails `IsSuperRegularPair (1 / 3)` at isolated vertex `0`. -/
theorem k44MinusStarFin8_sparseRegular_not_superRegular :
    Nontrivial (Fin 8) ∧
      k44MinusStarFin8.IsSparseRegular (1 / 3) 1
        ({0, 1, 2, 3} : Finset (Fin 8)) {4, 5, 6, 7} ∧
      ¬ k44MinusStarFin8.IsSuperRegularPair (1 / 3)
        ({0, 1, 2, 3} : Finset (Fin 8)) {4, 5, 6, 7} := by
  let X : Finset (Fin 8) := {0, 1, 2, 3}
  let Y : Finset (Fin 8) := {4, 5, 6, 7}
  have hdXY : k44MinusStarFin8.edgeDensity X Y = 3 / 4 := by
    have hinter : k44MinusStarFin8.interedges X Y = ({1, 2, 3} : Finset (Fin 8)) ×ˢ Y := by
      ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product, mem_insert, mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
    rw [edgeDensity_def, hinter, card_product]; norm_num [X, Y]
  refine ⟨inferInstance, ?_, fun h ↦ ?_⟩
  · rw [isSparseRegular_iff]; intro X' hX' Y' hY' hXc hYc
    have hge2 : ∀ {S T : Finset (Fin 8)}, T.card = 4 →
        (1 / 3 : ℝ) * (T.card : ℝ) ≤ (S.card : ℝ) → 2 ≤ S.card := fun {S _} hT hS ↦ by
      rw [hT] at hS; by_contra! hlt
      have : (S.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (by omega)
      norm_num at hS; linarith
    have hX2 := hge2 (by decide : X.card = 4) hXc
    have hY2 := hge2 (by decide : Y.card = 4) hYc
    have hinter_eq : k44MinusStarFin8.interedges X' Y' = (X' \ {0}) ×ˢ Y' := by
      ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_product, mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨ha, hb, hadj⟩; refine ⟨⟨ha, ?_⟩, hb⟩
        rintro rfl; rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact absurd h1 (by decide);
          exact absurd h2 (by decide)]
      · rintro ⟨⟨ha, _⟩, hb⟩; have haX := hX' ha; have hbY := hY' hb
        refine ⟨ha, hb, Or.inl ⟨by fin_cases a <;> simp_all [X], by fin_cases b <;> simp_all [Y]⟩⟩
    have hdens_lo : (1 / 2 : ℝ) ≤ (k44MinusStarFin8.edgeDensity X' Y' : ℝ) := by
      rw [edgeDensity_def, hinter_eq, card_product]; push_cast
      have hsdiff : (X'.card : ℝ) - 1 ≤ ((X' \ {0}).card : ℝ) := by
        have := card_sdiff_add_card_inter X' ({0} : Finset (Fin 8))
        have hle1 : (X' ∩ {0}).card ≤ 1 := (card_le_card inter_subset_right).trans_eq (by simp)
        have hX1 : 1 ≤ X'.card := by omega
        have hnat : X'.card - 1 ≤ (X' \ {0}).card := by omega
        rw [← Nat.cast_one, ← Nat.cast_sub hX1]; exact_mod_cast hnat
      have hX_pos : (0 : ℝ) < (X'.card : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hX2
      have hY_pos : (0 : ℝ) < (Y'.card : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hY2
      have hX_ge2 : (2 : ℝ) ≤ (X'.card : ℝ) := by exact_mod_cast hX2
      rw [le_div_iff₀ (mul_pos hX_pos hY_pos)]; nlinarith
    have hdens_hi : (k44MinusStarFin8.edgeDensity X' Y' : ℝ) ≤ 1 := by
      exact_mod_cast k44MinusStarFin8.edgeDensity_le_one X' Y'
    rw [k44MinusStarFin8.sparseDensity_one, k44MinusStarFin8.sparseDensity_one, hdXY, abs_le]
    constructor <;> norm_num at * <;> linarith
  · have hdeg0 := h.deg_left (by decide : (0 : Fin 8) ∈ X)
    have hemp : k44MinusStarFin8.neighborFinset 0 ∩ Y = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro y hy
      rcases mem_inter.mp hy with ⟨hyN, _⟩; rw [mem_neighborFinset] at hyN
      rcases hyN with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact absurd h1 (by decide);
        exact absurd h2 (by decide)]
    rw [hdXY, hemp, card_empty] at hdeg0; norm_num [X] at hdeg0

/-- Positive witness for `DiestelRegularPartition`: `⊤ : SimpleGraph (Fin 4)` with `k = 4`,
`V₀ = ∅`, and singleton parts satisfies `DiestelRegularPartition (1 / 4)`. -/
theorem diestelRegularPartition_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).DiestelRegularPartition (1 / 4) ∅ (fun i : Fin 4 ↦ {i}) := by
  refine ⟨disjoint_empty_left _, fun i j hij ↦ disjoint_singleton.mpr hij, ?_,
    ⟨1, fun _ ↦ card_singleton _⟩, fun i ↦ singleton_nonempty i,
    by simp only [card_empty, CharP.cast_eq_zero]; norm_num, ?_⟩
  · ext v; simp
  · have hemp : (⊤ : SimpleGraph (Fin 4)).diestelIrregularPairs (1 / 4) (fun i : Fin 4 ↦ {i}) =
        ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro p hp; rw [mem_diestelIrregularPairs_iff] at hp
      exact hp.2 (isSparseRegular_singleton (⊤ : SimpleGraph (Fin 4)) (by norm_num) p.1 p.2)
    rw [hemp, card_empty]; norm_num

/-- Negative witness for `DiestelRegularPartition`: the single-edge graph `{0, 2}` on `Fin 4`
fails `DiestelRegularPartition (1 / 5)` with `V₀ = ∅` and parts `![{0, 1}, {2, 3}]`. -/
theorem not_diestelRegularPartition_singleEdgeFin4 :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 2)}
    ∀ [DecidableRel G.Adj], ¬ G.DiestelRegularPartition (1 / 5) ∅ ![{0, 1}, {2, 3}] := by
  intro G _ hDP
  rcases hDP with ⟨_, _, _, _, _, _, hirr⟩
  have hnot : ¬ G.IsSparseRegular (1 / 5) 1 {0, 1} {2, 3} := by
    intro hreg
    have happ := isSparseRegular_iff.mp hreg {0} (by decide) {2} (by decide)
      (by norm_num) (by norm_num)
    rw [G.sparseDensity_one, G.sparseDensity_one] at happ
    have h02 : G.Adj 0 2 := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, by decide⟩
    have hd1 : G.edgeDensity {0} {2} = 1 := by
      have hinter : G.interedges {0} {2} = {(0, 2)} := by
        ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, ha ▸ hb ▸ h02⟩⟩
      rw [edgeDensity_def, hinter]; norm_num
    have hd2 : G.edgeDensity {0, 1} {2, 3} = 1 / 4 := by
      have hinter : G.interedges {0, 1} {2, 3} = {(0, 2)} := by
        ext ⟨a, b⟩; simp only [mem_interedges_iff, mem_insert, mem_singleton, Prod.mk.injEq]
        fin_cases a <;> fin_cases b <;> simp [G, SimpleGraph.fromEdgeSet_adj]
      rw [edgeDensity_def, hinter]; norm_num
    rw [hd1, hd2] at happ; norm_num at happ
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ G.diestelIrregularPairs (1 / 5) ![{0, 1}, {2, 3}] :=
    mem_diestelIrregularPairs_iff.mpr ⟨by decide, hnot⟩
  have h1 : (1 : ℝ) ≤ ((G.diestelIrregularPairs (1 / 5) ![{0, 1}, {2, 3}]).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨_, hmem⟩
  norm_num at hirr; linarith

/-- Positive witness for `ARR` and interval edge colorability: `k22GraphFin4` at `ε = 1 / 4`
admits a `1`-regular spanning bipartite interval-colorable subgraph `H ≤ k22GraphFin4`. -/
theorem exists_intervalColorable_k22GraphFin4 :
    ∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj),
      H ≤ k22GraphFin4 ∧
      (∀ u v, H.Adj u v → (u ∈ ({0, 1} : Finset (Fin 4)) ∧ v ∈ ({2, 3} : Finset (Fin 4))) ∨
        (u ∈ ({2, 3} : Finset (Fin 4)) ∧ v ∈ ({0, 1} : Finset (Fin 4)))) ∧
      (∀ v : Fin 4, H.degree v = 1) ∧ H.IsIntervalColorable := by
  have hd : 2 * (1 / 4 : ℝ) < (k22GraphFin4.edgeDensity ({0, 1} : Finset (Fin 4)) {2, 3} : ℝ) := by
    rw [edgeDensity_k22GraphFin4]; norm_num
  have hk_eq : Nat.ceil
      (((k22GraphFin4.edgeDensity ({0, 1} : Finset (Fin 4)) {2, 3} : ℝ) - 2 * (1 / 4)) *
        (({0, 1} : Finset (Fin 4)).card : ℝ)) = 1 := by
    rw [edgeDensity_k22GraphFin4, show ({0, 1} : Finset (Fin 4)).card = 2 by decide]; norm_num
  obtain ⟨H, instH, hHG, hbip, hdeg, _, hic⟩ :=
    exists_intervalColorable_kRegular_spanning_subgraph_of_isSuperRegularPair
      k22GraphFin4 isSuperRegularPair_k22GraphFin4.2 (by norm_num) hd
  have hmem : ∀ v : Fin 4, v ∈ ({0, 1} : Finset (Fin 4)) ∪ {2, 3} := by decide
  exact ⟨H, instH, hHG, hbip, fun v ↦ (hdeg v (hmem v)).trans hk_eq, hic⟩

end Witnesses

end SimpleGraph
