module

public import PaperLib.SetTheory.Descriptive.BorelGraph
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Graphings, Edge Measures, and Subgraphings

Foundational theory of bounded-degree Borel graphings on measurable and standard Borel spaces,
following Lovász (*Large Networks and Graph Limits*, AMS, 2012, Chapter 18):

1. **Graphings (`SimpleGraph.Graphing`)**: a bounded-degree Borel simple graph with a vertex
   probability measure satisfying `∫⁻ x in A, |N(x) ∩ B| dμ = ∫⁻ x in B, |N(x) ∩ A| dμ` for all
   measurable vertex sets `A, B`.
2. **Degrees and average degree**: restricted degree `Graphing.degIn`, vertex degree `Graphing.deg`,
   edge-relation out-degree `degEdge`, Lusin–Novikov measurability and integrability on standard
   Borel spaces, Bochner-integral measure preservation, and `Graphing.averageDegree`.
3. **Edge measures**: finite swap-invariant unnormalized edge measure `Graphing.unnormEdgeMeasure`
   via `Measure.ofMeasurable` and `Measure.ext_prod`, normalized `Graphing.edgeMeasure`, integral
   representations, and the unconditional scaling identity
   `Graphing.averageDegree_mul_edgeMeasure_toReal`.
4. **Symmetric Borel edge sets and subgraphings**: σ-algebra closure of `Graphing.IsBorelEdgeSet`,
   spanning subgraphs `Graphing.edgeSubgraph`, and Lovász's subgraphing construction
   `Graphing.subgraphing` with restricted and conditional edge measures.
5. **Finite graphings and witnesses**: uniform finite graphings `Graphing.ofFiniteGraph`, positive
   witnesses `completeTwoGraphing` (`K₂`) and `pathThreeGraphing` (`P₃`), and a negative witness
   showing non-uniform probability measure `(1 / 3) • δ₀ + (2 / 3) • δ₁` on `K₂` fails measure
   preservation.

## Main declarations

- `SimpleGraph.Graphing`, `SimpleGraph.Graphing.ext`,
  `SimpleGraph.Graphing.instIsProbabilityMeasure`,
  `SimpleGraph.Graphing.isLocallyFiniteBorelGraph`, `SimpleGraph.Graphing.finite_neighborSet`.
- `SimpleGraph.degEdge`, `SimpleGraph.Graphing.degIn`, `SimpleGraph.Graphing.deg`,
  `SimpleGraph.Graphing.measurable_degEdge`, `SimpleGraph.Graphing.integrable_degEdge`,
  `SimpleGraph.Graphing.measurable_degIn`, `SimpleGraph.Graphing.integrable_degIn`,
  `SimpleGraph.Graphing.measurable_deg`, `SimpleGraph.Graphing.integrable_deg`,
  `SimpleGraph.Graphing.measure_preserving_integral`, `SimpleGraph.Graphing.averageDegree`.
- `SimpleGraph.Graphing.unnormEdgeMeasure`, `SimpleGraph.Graphing.unnormEdgeMeasure_map_swap`,
  `SimpleGraph.Graphing.edgeMeasure`, `SimpleGraph.Graphing.isProbabilityMeasure_edgeMeasure`,
  `SimpleGraph.Graphing.averageDegree_mul_edgeMeasure_toReal`,
  `SimpleGraph.Graphing.edgeMeasure_prod_toReal`.
- `SimpleGraph.Graphing.IsBorelEdgeSet`, `SimpleGraph.Graphing.edgeSubgraph`,
  `SimpleGraph.Graphing.subgraphing`, `SimpleGraph.Graphing.unnormEdgeMeasure_subgraphing`,
  `SimpleGraph.Graphing.averageDegree_mul_edgeMeasure_subgraphing`,
  `SimpleGraph.Graphing.edgeMeasure_subgraphing`.
- `SimpleGraph.Graphing.ofFiniteGraph`, `SimpleGraph.completeTwoGraphing`,
  `SimpleGraph.pathThreeGraphing`, `SimpleGraph.not_measure_preserving_completeTwo_nonUniform`.

## References

* László Lovász, *The matroid of a graphing*, arXiv:2311.03868 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace SimpleGraph

/-! ### Graphings and edge-relation out-degrees -/

/-- A **graphing** on a measurable space `J` is a bounded-degree Borel simple graph equipped with a
probability measure satisfying measure preservation: for all measurable `A, B ⊆ J`, the integral
over `A` of the number of neighbors in `B` equals the integral over `B` of the number of neighbors
in `A`. -/
@[ext]
structure Graphing (J : Type*) [MeasurableSpace J] where
  /-- The underlying simple graph on the vertex space `J`. -/
  graph : SimpleGraph J
  /-- The vertex probability measure on `J`. -/
  measure : Measure J
  /-- Witness that `measure` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure measure
  /-- Witness that `graph` is a Borel graph on `J`. -/
  isBorelGraph : graph.IsBorelGraph
  /-- Witness that `graph` has uniformly bounded vertex degree. -/
  exists_hasBoundedDegree : ∃ D : ℕ, graph.HasBoundedDegree D
  /-- Measure-preservation condition for edges between measurable vertex sets `A` and `B`. -/
  measure_preserving :
    ∀ ⦃A B : Set J⦄, MeasurableSet A → MeasurableSet B →
      ∫⁻ x in A, (graph.neighborSet x ∩ B).encard.toENNReal ∂measure =
        ∫⁻ x in B, (graph.neighborSet x ∩ A).encard.toENNReal ∂measure

section EdgeDegree
variable {J : Type*}

/-- Out-degree of vertex `x` inside a relation `X ⊆ J × J`, defined as
`(Descriptive.verticalSection X x).ncard`. -/
noncomputable def degEdge (X : Set (J × J)) (x : J) : ℕ :=
  (Descriptive.verticalSection X x).ncard

theorem degEdge_def (X : Set (J × J)) (x : J) :
    degEdge X x = (Descriptive.verticalSection X x).ncard := rfl

@[simp, grind =] theorem degEdge_empty (x : J) : degEdge (∅ : Set (J × J)) x = 0 := by
  simp [degEdge_def]

@[simp, grind =] theorem degEdge_adjSet (G : SimpleGraph J) (x : J) :
    degEdge G.adjSet x = (G.neighborSet x).ncard := rfl

/-- Monotonicity of `degEdge` under relation inclusion for finite vertical sections. -/
theorem degEdge_le_of_subset {X Y : Set (J × J)} (hXY : X ⊆ Y) {x : J}
    (hfin : (Descriptive.verticalSection Y x).Finite) : degEdge X x ≤ degEdge Y x :=
  Set.ncard_le_ncard (fun _ hy ↦ hXY hy) hfin

end EdgeDegree

namespace Graphing

section Basic
variable {J : Type*} [MeasurableSpace J]

/-- Typeclass witness that the vertex measure `G.measure` of a graphing is a probability measure. -/
instance instIsProbabilityMeasure (G : Graphing J) : IsProbabilityMeasure G.measure :=
  G.isProbabilityMeasure

/-- The underlying graph of a graphing is a locally finite Borel graph. -/
theorem isLocallyFiniteBorelGraph (G : Graphing J) : G.graph.IsLocallyFiniteBorelGraph :=
  let ⟨_, hD⟩ := G.exists_hasBoundedDegree
  G.isBorelGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree hD

/-- Every vertex of a graphing has a finite neighbor set. -/
theorem finite_neighborSet (G : Graphing J) (x : J) : (G.graph.neighborSet x).Finite :=
  G.isLocallyFiniteBorelGraph.finite_neighborSet x

/-- Number of neighbors of `x` in `G` belonging to `B`. -/
noncomputable def degIn (G : Graphing J) (B : Set J) (x : J) : ℕ :=
  (G.graph.neighborSet x ∩ B).ncard

theorem degIn_def (G : Graphing J) (B : Set J) (x : J) :
    G.degIn B x = (G.graph.neighborSet x ∩ B).ncard := rfl

/-- Degree `(G.graph.neighborSet x).ncard` of a vertex `x` in a graphing `G`. -/
noncomputable def deg (G : Graphing J) (x : J) : ℕ := (G.graph.neighborSet x).ncard

theorem deg_def (G : Graphing J) (x : J) : G.deg x = (G.graph.neighborSet x).ncard := rfl

@[simp, grind =] theorem degIn_univ (G : Graphing J) (x : J) : G.degIn Set.univ x = G.deg x := by
  simp [degIn_def, deg_def]

@[simp, grind =] theorem degIn_empty (G : Graphing J) (x : J) : G.degIn ∅ x = 0 := by
  simp [degIn_def]

/-- Vertex degree equals the restricted degree into `Set.univ`. -/
theorem deg_eq_degIn_univ (G : Graphing J) (x : J) : G.deg x = G.degIn Set.univ x :=
  (G.degIn_univ x).symm

/-- Restricted degree into any subset `B` is at most the total vertex degree. -/
theorem degIn_le_deg (G : Graphing J) (B : Set J) (x : J) : G.degIn B x ≤ G.deg x :=
  Set.ncard_le_ncard Set.inter_subset_left (G.finite_neighborSet x)

/-- Any uniform degree bound `D` for `G.graph` bounds every restricted degree `G.degIn B x`. -/
theorem degIn_le_of_hasBoundedDegree (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (B : Set J) (x : J) : G.degIn B x ≤ D :=
  (G.degIn_le_deg B x).trans (hD.ncard_neighborSet_le x)

/-- Any uniform degree bound `D` for `G.graph` bounds every vertex degree `G.deg x`. -/
theorem deg_le_of_hasBoundedDegree (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (x : J) : G.deg x ≤ D := hD.ncard_neighborSet_le x

/-- The extended cardinality of `G.graph.neighborSet x ∩ B` equals the cast of `G.degIn B x`. -/
theorem encard_neighborSet_inter_eq_coe_degIn (G : Graphing J) (B : Set J) (x : J) :
    (G.graph.neighborSet x ∩ B).encard = G.degIn B x :=
  ((G.finite_neighborSet x).subset Set.inter_subset_left).cast_ncard_eq.symm

/-- The extended cardinality of `G.graph.neighborSet x` equals the cast of `G.deg x`. -/
theorem encard_neighborSet_eq_coe_deg (G : Graphing J) (x : J) :
    (G.graph.neighborSet x).encard = G.deg x := (G.finite_neighborSet x).cast_ncard_eq.symm

/-- For any edge subset `X ⊆ G.graph.adjSet`, the vertical section at `x` has extended cardinality
equal to the cast of `degEdge X x`. -/
theorem encard_verticalSection_eq_coe_degEdge (G : Graphing J) {X : Set (J × J)}
    (hXsub : X ⊆ G.graph.adjSet) (x : J) :
    (Descriptive.verticalSection X x).encard = degEdge X x :=
  ((G.finite_neighborSet x).subset fun _ hy ↦ hXsub hy).cast_ncard_eq.symm

/-- Average degree `∫ x, (G.deg x : ℝ) ∂G.measure` of a graphing `G`. -/
noncomputable def averageDegree (G : Graphing J) : ℝ := ∫ x, (G.deg x : ℝ) ∂G.measure

theorem averageDegree_def (G : Graphing J) :
    G.averageDegree = ∫ x, (G.deg x : ℝ) ∂G.measure := rfl

/-- The average degree of any graphing is nonnegative. -/
theorem averageDegree_nonneg (G : Graphing J) : 0 ≤ G.averageDegree :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

private lemma degIn_eq_degEdge (G : Graphing J) (B : Set J) :
    G.degIn B = degEdge (G.graph.adjSet ∩ (Set.univ ×ˢ B)) := by
  ext x; rw [degIn_def, degEdge_def]; congr 1; ext y
  simp [Descriptive.mem_verticalSection, SimpleGraph.mem_adjSet]

private lemma lintegral_verticalSection_inter_prod (G : Graphing J) {X : Set (J × J)}
    (hXsub : X ⊆ G.graph.adjSet) {A B : Set J} (hA : MeasurableSet A) :
    ∫⁻ x, (Descriptive.verticalSection ((X ∩ (A ×ˢ B)) ∩ G.graph.adjSet) x).encard.toENNReal
        ∂G.measure =
      ∫⁻ x in A, (Descriptive.verticalSection X x ∩ B).encard.toENNReal ∂G.measure := by
  rw [← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    congr 2; ext y
    simp only [Descriptive.mem_verticalSection, Set.mem_inter_iff, Set.mem_prod, hx, true_and]
    exact ⟨fun ⟨⟨hxy, hyB⟩, _⟩ ↦ ⟨hxy, hyB⟩, fun ⟨hxy, hyB⟩ ↦ ⟨⟨hxy, hyB⟩, hXsub hxy⟩⟩
  · rw [Set.indicator_of_notMem hx]
    have hemp : Descriptive.verticalSection ((X ∩ (A ×ˢ B)) ∩ G.graph.adjSet) x = ∅ := by
      ext y; simp [Descriptive.mem_verticalSection, hx]
    rw [hemp, Set.encard_empty, ENat.toENNReal_zero]

end Basic

/-! ### Measurability, integrability, and edge measures on standard Borel spaces -/

section StandardBorel
variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private lemma encard_iUnion_toENNReal {α : Type*} {t : ℕ → Set α}
    (ht : Pairwise (Disjoint on t)) :
    (⋃ i, t i).encard.toENNReal = ∑' i, (t i).encard.toENNReal := by
  let _ : MeasurableSpace α := ⊤
  simpa only [Measure.count_apply MeasurableSpace.measurableSet_top] using
    measure_iUnion (μ := @Measure.count α ⊤) ht (fun _ ↦ MeasurableSpace.measurableSet_top)

/-- On a standard Borel space, for any measurable `X ⊆ G.graph.adjSet`, the out-degree function
`degEdge X : J → ℕ` is measurable (via bounded-section Lusin–Novikov cardinality measurability). -/
theorem measurable_degEdge (G : Graphing J) {X : Set (J × J)}
    (hX : MeasurableSet X) (hXsub : X ⊆ G.graph.adjSet) : Measurable (degEdge X) := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hDsec : ∀ x : J, (Descriptive.verticalSection X x).encard ≤ D := fun x ↦
    (Set.encard_le_encard (show Descriptive.verticalSection X x ⊆ G.graph.neighborSet x from
      fun _ hy ↦ hXsub hy)).trans (hD.encard_neighborSet_le x)
  intro s _
  have hpre : degEdge X ⁻¹' s =
      ⋃ k ∈ s, {x : J | (Descriptive.verticalSection X x).encard = k} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨degEdge X x, hx, G.encard_verticalSection_eq_coe_degEdge hXsub x⟩
    · rintro ⟨k, hk, heq⟩
      have hkeq : degEdge X x = k :=
        ENat.natCast_inj.mp ((G.encard_verticalSection_eq_coe_degEdge hXsub x).symm.trans heq)
      exact hkeq ▸ hk
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦
    hX.setOf_encard_verticalSection_eq hDsec k

/-- On a standard Borel space, for any measurable `X ⊆ G.graph.adjSet`, the real-valued out-degree
`x ↦ (degEdge X x : ℝ)` is integrable with respect to `G.measure`. -/
theorem integrable_degEdge (G : Graphing J) {X : Set (J × J)}
    (hX : MeasurableSet X) (hXsub : X ⊆ G.graph.adjSet) :
    Integrable (fun x ↦ (degEdge X x : ℝ)) G.measure := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  refine Integrable.of_bound
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (G.measurable_degEdge hX hXsub)).aestronglyMeasurable (D : ℝ) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr
    ((degEdge_le_of_subset hXsub (G.finite_neighborSet x)).trans (hD.ncard_neighborSet_le x))

/-- On a standard Borel space, the restricted degree `G.degIn B : J → ℕ` is measurable for every
measurable vertex set `B`. -/
theorem measurable_degIn (G : Graphing J) {B : Set J} (hB : MeasurableSet B) :
    Measurable (G.degIn B) := by
  rw [G.degIn_eq_degEdge B]
  exact G.measurable_degEdge
    (G.isBorelGraph.measurableSet_adjSet.inter (MeasurableSet.univ.prod hB)) Set.inter_subset_left

/-- On a standard Borel space, the real-valued restricted degree `x ↦ (G.degIn B x : ℝ)` is
integrable with respect to `G.measure` for every measurable `B`. -/
theorem integrable_degIn (G : Graphing J) {B : Set J} (hB : MeasurableSet B) :
    Integrable (fun x ↦ (G.degIn B x : ℝ)) G.measure := by
  have heq : (fun x ↦ (G.degIn B x : ℝ)) =
      fun x ↦ (degEdge (G.graph.adjSet ∩ (Set.univ ×ˢ B)) x : ℝ) := by
    ext x; rw [G.degIn_eq_degEdge B]
  rw [heq]
  exact G.integrable_degEdge
    (G.isBorelGraph.measurableSet_adjSet.inter (MeasurableSet.univ.prod hB)) Set.inter_subset_left

/-- On a standard Borel space, the vertex degree `G.deg : J → ℕ` is measurable. -/
theorem measurable_deg (G : Graphing J) : Measurable G.deg := by
  have heq : G.deg = degEdge G.graph.adjSet := rfl
  rw [heq]
  exact G.measurable_degEdge G.isBorelGraph.measurableSet_adjSet Set.Subset.rfl

/-- On a standard Borel space, the real-valued vertex degree `x ↦ (G.deg x : ℝ)` is integrable with
respect to `G.measure`. -/
theorem integrable_deg (G : Graphing J) : Integrable (fun x ↦ (G.deg x : ℝ)) G.measure := by
  have heq : (fun x ↦ (G.deg x : ℝ)) = fun x ↦ (degEdge G.graph.adjSet x : ℝ) := rfl
  rw [heq]
  exact G.integrable_degEdge G.isBorelGraph.measurableSet_adjSet Set.Subset.rfl

private lemma setIntegral_degIn_eq_toReal_setLIntegral (G : Graphing J)
    {U V : Set J} (hV : MeasurableSet V) :
    ∫ x in U, (G.degIn V x : ℝ) ∂G.measure =
      (∫⁻ x in U, (G.graph.neighborSet x ∩ V).encard.toENNReal ∂G.measure).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (G.measurable_degIn hV)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_natCast, G.encard_neighborSet_inter_eq_coe_degIn V x, ENat.toENNReal_coe]

/-- Bochner-integral form of measure preservation for a graphing on a standard Borel space: for
measurable `A, B ⊆ J`, `∫ x in A, (G.degIn B x : ℝ) ∂G.measure` equals the swapped integral. -/
theorem measure_preserving_integral (G : Graphing J) {A B : Set J}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, (G.degIn B x : ℝ) ∂G.measure = ∫ x in B, (G.degIn A x : ℝ) ∂G.measure := by
  rw [G.setIntegral_degIn_eq_toReal_setLIntegral hB,
    G.setIntegral_degIn_eq_toReal_setLIntegral hA, G.measure_preserving hA hB]

/-- On a standard Borel space, any uniform degree bound `D` bounds `G.averageDegree`. -/
theorem averageDegree_le_of_hasBoundedDegree (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) : G.averageDegree ≤ D := by
  calc G.averageDegree = ∫ x, (G.deg x : ℝ) ∂G.measure := rfl
    _ ≤ ∫ _x, (D : ℝ) ∂G.measure :=
      integral_mono G.integrable_deg (integrable_const _) fun x ↦
        Nat.cast_le.mpr (G.deg_le_of_hasBoundedDegree hD x)
    _ = D := by rw [integral_const]; simp

private lemma measurable_encard_verticalSection_inter_adjSet (G : Graphing J)
    {S : Set (J × J)} (hS : MeasurableSet S) :
    Measurable fun x : J ↦
      (Descriptive.verticalSection (S ∩ G.graph.adjSet) x).encard.toENNReal := by
  have heq : (fun x : J ↦
      (Descriptive.verticalSection (S ∩ G.graph.adjSet) x).encard.toENNReal) =
      fun x : J ↦ (degEdge (S ∩ G.graph.adjSet) x : ℝ≥0∞) := by
    ext x
    rw [G.encard_verticalSection_eq_coe_degEdge Set.inter_subset_right x, ENat.toENNReal_coe]
  rw [heq]
  exact (measurable_from_top (f := (Nat.cast : ℕ → ℝ≥0∞))).comp
    (G.measurable_degEdge (hS.inter G.isBorelGraph.measurableSet_adjSet) Set.inter_subset_right)

/-- Unnormalized edge measure on `J × J` sending each measurable set `S` to
`∫⁻ x, |(S ∩ G.graph.adjSet)_x| ∂G.measure`. -/
noncomputable def unnormEdgeMeasure (G : Graphing J) : Measure (J × J) :=
  Measure.ofMeasurable
    (fun S _ ↦ ∫⁻ x, (Descriptive.verticalSection (S ∩ G.graph.adjSet) x).encard.toENNReal
      ∂G.measure)
    (by simp)
    (by
      intro f hf hd
      have hpt : ∀ x : J,
          (Descriptive.verticalSection ((⋃ i, f i) ∩ G.graph.adjSet) x).encard.toENNReal =
            ∑' i, (Descriptive.verticalSection (f i ∩ G.graph.adjSet) x).encard.toENNReal := by
        intro x
        have hunion : Descriptive.verticalSection ((⋃ i, f i) ∩ G.graph.adjSet) x =
            ⋃ i, Descriptive.verticalSection (f i ∩ G.graph.adjSet) x := by
          ext y; simp [Descriptive.mem_verticalSection]
        have hdisj : Pairwise (Disjoint on
            fun i ↦ Descriptive.verticalSection (f i ∩ G.graph.adjSet) x) :=
          fun i j hij ↦ Set.disjoint_left.mpr fun _ hyi hyj ↦
            Set.disjoint_left.mp (hd hij) hyi.1 hyj.1
        rw [hunion, encard_iUnion_toENNReal hdisj]
      simp_rw [hpt]
      exact lintegral_tsum fun i ↦
        (G.measurable_encard_verticalSection_inter_adjSet (hf i)).aemeasurable)

/-- Evaluation of `G.unnormEdgeMeasure` on a measurable subset `S ⊆ J × J`. -/
theorem unnormEdgeMeasure_apply (G : Graphing J) {S : Set (J × J)} (hS : MeasurableSet S) :
    G.unnormEdgeMeasure S =
      ∫⁻ x, (Descriptive.verticalSection (S ∩ G.graph.adjSet) x).encard.toENNReal ∂G.measure :=
  Measure.ofMeasurable_apply S hS

/-- On measurable rectangles `A ×ˢ B`, `G.unnormEdgeMeasure` equals the restricted-degree
Lebesgue integral `∫⁻ x in A, (G.graph.neighborSet x ∩ B).encard.toENNReal ∂G.measure`. -/
theorem unnormEdgeMeasure_prod (G : Graphing J) {A B : Set J}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    G.unnormEdgeMeasure (A ×ˢ B) =
      ∫⁻ x in A, (G.graph.neighborSet x ∩ B).encard.toENNReal ∂G.measure := by
  rw [G.unnormEdgeMeasure_apply (hA.prod hB)]
  have heq : (A ×ˢ B) ∩ G.graph.adjSet = (G.graph.adjSet ∩ (A ×ˢ B)) ∩ G.graph.adjSet := by
    ext p; simp only [Set.mem_inter_iff]; tauto
  rw [heq]
  simpa only [SimpleGraph.verticalSection_adjSet] using
    G.lintegral_verticalSection_inter_prod Set.Subset.rfl hA

private lemma unnormEdgeMeasure_eq_ofReal_integral_degEdge (G : Graphing J) {X : Set (J × J)}
    (hX : MeasurableSet X) (hXsub : X ⊆ G.graph.adjSet) :
    G.unnormEdgeMeasure X = ENNReal.ofReal (∫ x, (degEdge X x : ℝ) ∂G.measure) := by
  rw [G.unnormEdgeMeasure_apply hX, Set.inter_eq_left.mpr hXsub,
    ofReal_integral_eq_lintegral_ofReal (G.integrable_degEdge hX hXsub)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [G.encard_verticalSection_eq_coe_degEdge hXsub x, ENat.toENNReal_coe, ENNReal.ofReal_natCast]

/-- Total mass of `G.unnormEdgeMeasure` equals `ENNReal.ofReal G.averageDegree`. -/
theorem unnormEdgeMeasure_univ_eq_ofReal_averageDegree (G : Graphing J) :
    G.unnormEdgeMeasure Set.univ = ENNReal.ofReal G.averageDegree := by
  have heq : G.unnormEdgeMeasure Set.univ = G.unnormEdgeMeasure G.graph.adjSet := by
    rw [G.unnormEdgeMeasure_apply MeasurableSet.univ,
      G.unnormEdgeMeasure_apply G.isBorelGraph.measurableSet_adjSet,
      Set.univ_inter, Set.inter_self]
  have hdeg : (fun x ↦ (degEdge G.graph.adjSet x : ℝ)) = fun x ↦ (G.deg x : ℝ) := rfl
  rw [heq, G.unnormEdgeMeasure_eq_ofReal_integral_degEdge
    G.isBorelGraph.measurableSet_adjSet Set.Subset.rfl, hdeg, averageDegree_def]

/-- Real total mass `(G.unnormEdgeMeasure Set.univ).toReal` equals `G.averageDegree`. -/
theorem unnormEdgeMeasure_univ_toReal (G : Graphing J) :
    (G.unnormEdgeMeasure Set.univ).toReal = G.averageDegree := by
  rw [G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree,
    ENNReal.toReal_ofReal G.averageDegree_nonneg]

/-- `G.unnormEdgeMeasure` is a finite measure on `J × J`. -/
instance isFiniteMeasure_unnormEdgeMeasure (G : Graphing J) :
    IsFiniteMeasure G.unnormEdgeMeasure :=
  ⟨by rw [G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree]; exact ENNReal.ofReal_lt_top⟩

/-- `G.unnormEdgeMeasure` assigns measure zero to the complement of `G.graph.adjSet`. -/
@[simp] theorem unnormEdgeMeasure_compl_adjSet (G : Graphing J) :
    G.unnormEdgeMeasure G.graph.adjSetᶜ = 0 := by
  rw [G.unnormEdgeMeasure_apply G.isBorelGraph.measurableSet_adjSet.compl]; simp

/-- `G.unnormEdgeMeasure` is invariant under pushing forward along coordinate swap `Prod.swap`. -/
@[simp] theorem unnormEdgeMeasure_map_swap (G : Graphing J) :
    G.unnormEdgeMeasure.map Prod.swap = G.unnormEdgeMeasure := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    G.unnormEdgeMeasure_prod hB hA, G.unnormEdgeMeasure_prod hA hB]
  exact (G.measure_preserving hA hB).symm

/-- `G.unnormEdgeMeasure` is invariant under preimage by `Prod.swap` on measurable sets. -/
theorem unnormEdgeMeasure_preimage_swap (G : Graphing J) {S : Set (J × J)}
    (hS : MeasurableSet S) : G.unnormEdgeMeasure (Prod.swap ⁻¹' S) = G.unnormEdgeMeasure S := by
  rw [← Measure.map_apply measurable_swap hS, G.unnormEdgeMeasure_map_swap]

/-- For every measurable `X ⊆ G.graph.adjSet`, `(G.unnormEdgeMeasure X).toReal` equals the
Bochner integral `∫ x, (degEdge X x : ℝ) ∂G.measure`. -/
theorem unnormEdgeMeasure_toReal_eq_integral_degEdge (G : Graphing J) {X : Set (J × J)}
    (hX : MeasurableSet X) (hXsub : X ⊆ G.graph.adjSet) :
    (G.unnormEdgeMeasure X).toReal = ∫ x, (degEdge X x : ℝ) ∂G.measure := by
  rw [G.unnormEdgeMeasure_eq_ofReal_integral_degEdge hX hXsub,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _)]

/-- `G.unnormEdgeMeasure = 0` if and only if `G.averageDegree = 0`. -/
theorem unnormEdgeMeasure_eq_zero_iff_averageDegree_eq_zero (G : Graphing J) :
    G.unnormEdgeMeasure = 0 ↔ G.averageDegree = 0 := by
  rw [← Measure.measure_univ_eq_zero, G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ le_antisymm h G.averageDegree_nonneg, fun h ↦ h.le⟩

/-- Normalized edge measure on `J × J`: `(ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure`
when `G.averageDegree ≠ 0`, and `0` when `G.averageDegree = 0`. -/
noncomputable def edgeMeasure (G : Graphing J) : Measure (J × J) :=
  if G.averageDegree = 0 then 0 else (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure

theorem edgeMeasure_def (G : Graphing J) :
    G.edgeMeasure =
      if G.averageDegree = 0 then 0
      else (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := rfl

/-- `G.edgeMeasure` is a finite measure on `J × J`. -/
instance isFiniteMeasure_edgeMeasure (G : Graphing J) : IsFiniteMeasure G.edgeMeasure := by
  rw [edgeMeasure_def]
  split_ifs with h
  · exact ⟨by simp⟩
  · have hpos : 0 < G.averageDegree := lt_of_le_of_ne G.averageDegree_nonneg (Ne.symm h)
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul,
      G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree]
    rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top

/-- Whenever `0 < G.averageDegree`, `G.edgeMeasure` is a probability measure on `J × J`. -/
theorem isProbabilityMeasure_edgeMeasure (G : Graphing J) (hpos : 0 < G.averageDegree) :
    IsProbabilityMeasure G.edgeMeasure := by
  refine ⟨?_⟩
  rw [edgeMeasure_def]
  simp only [hpos.ne', ↓reduceIte, smul_apply, smul_eq_mul,
    G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- `G.edgeMeasure` is invariant under pushing forward along `Prod.swap`. -/
@[simp] theorem edgeMeasure_map_swap (G : Graphing J) :
    G.edgeMeasure.map Prod.swap = G.edgeMeasure := by
  rw [edgeMeasure_def]
  split_ifs with h
  · simp
  · rw [Measure.map_smul _ measurable_swap.aemeasurable, G.unnormEdgeMeasure_map_swap]

/-- `G.edgeMeasure` is invariant under preimage by `Prod.swap` on measurable sets. -/
theorem edgeMeasure_preimage_swap (G : Graphing J) {S : Set (J × J)} (hS : MeasurableSet S) :
    G.edgeMeasure (Prod.swap ⁻¹' S) = G.edgeMeasure S := by
  rw [← Measure.map_apply measurable_swap hS, G.edgeMeasure_map_swap]

/-- `G.edgeMeasure` assigns measure zero to the complement of `G.graph.adjSet`. -/
@[simp] theorem edgeMeasure_compl_adjSet (G : Graphing J) : G.edgeMeasure G.graph.adjSetᶜ = 0 := by
  rw [edgeMeasure_def]; split_ifs <;> simp

/-- Unconditional scaling law: for every subset `S ⊆ J × J` (even when `G.averageDegree = 0`),
`G.averageDegree * (G.edgeMeasure S).toReal = (G.unnormEdgeMeasure S).toReal`. -/
theorem averageDegree_mul_edgeMeasure_toReal (G : Graphing J) (S : Set (J × J)) :
    G.averageDegree * (G.edgeMeasure S).toReal = (G.unnormEdgeMeasure S).toReal := by
  by_cases h0 : G.averageDegree = 0
  · have hzero : G.unnormEdgeMeasure = 0 :=
      G.unnormEdgeMeasure_eq_zero_iff_averageDegree_eq_zero.mpr h0
    simp [h0, hzero]
  · rw [edgeMeasure_def]
    simp only [h0, ↓reduceIte, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal G.averageDegree_nonneg,
      mul_inv_cancel_left₀ h0]

/-- When `0 < G.averageDegree`, `(G.edgeMeasure X).toReal` equals
`G.averageDegree⁻¹ * ∫ x, (degEdge X x : ℝ) ∂G.measure` for measurable `X ⊆ G.graph.adjSet`. -/
theorem edgeMeasure_toReal_eq_inv_averageDegree_mul_integral (G : Graphing J)
    (hpos : 0 < G.averageDegree) {X : Set (J × J)}
    (hX : MeasurableSet X) (hXsub : X ⊆ G.graph.adjSet) :
    (G.edgeMeasure X).toReal = G.averageDegree⁻¹ * ∫ x, (degEdge X x : ℝ) ∂G.measure := by
  rw [← G.unnormEdgeMeasure_toReal_eq_integral_degEdge hX hXsub,
    ← G.averageDegree_mul_edgeMeasure_toReal X, inv_mul_cancel_left₀ hpos.ne']

/-- When `0 < G.averageDegree`, `(G.edgeMeasure (A ×ˢ B)).toReal` equals
`G.averageDegree⁻¹ * ∫ x in A, (G.degIn B x : ℝ) ∂G.measure` for all measurable `A, B ⊆ J`. -/
theorem edgeMeasure_prod_toReal (G : Graphing J) (hpos : 0 < G.averageDegree) {A B : Set J}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (G.edgeMeasure (A ×ˢ B)).toReal =
      G.averageDegree⁻¹ * ∫ x in A, (G.degIn B x : ℝ) ∂G.measure := by
  rw [G.setIntegral_degIn_eq_toReal_setLIntegral hB, ← G.unnormEdgeMeasure_prod hA hB,
    ← G.averageDegree_mul_edgeMeasure_toReal (A ×ˢ B), inv_mul_cancel_left₀ hpos.ne']

end StandardBorel

/-! ### Symmetric Borel edge sets and subgraphings -/

section BorelEdgeSet
variable {J : Type*} [MeasurableSpace J]

/-- A subset `X ⊆ J × J` is a **symmetric Borel edge set** of `G` if `X` is measurable in `J × J`,
contained in `G.graph.adjSet`, and invariant under `Prod.swap`. -/
def IsBorelEdgeSet (G : Graphing J) (X : Set (J × J)) : Prop :=
  MeasurableSet X ∧ X ⊆ G.graph.adjSet ∧ Prod.swap ⁻¹' X = X

theorem isBorelEdgeSet_def (G : Graphing J) (X : Set (J × J)) :
    G.IsBorelEdgeSet X = (MeasurableSet X ∧ X ⊆ G.graph.adjSet ∧ Prod.swap ⁻¹' X = X) := rfl

@[simp, grind =] theorem isBorelEdgeSet_iff {G : Graphing J} {X : Set (J × J)} :
    G.IsBorelEdgeSet X ↔ MeasurableSet X ∧ X ⊆ G.graph.adjSet ∧ Prod.swap ⁻¹' X = X := Iff.rfl

/-- A symmetric Borel edge set is measurable in `J × J`. -/
theorem IsBorelEdgeSet.measurableSet {G : Graphing J} {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : MeasurableSet X := hX.1

/-- A symmetric Borel edge set is contained in `G.graph.adjSet`. -/
theorem IsBorelEdgeSet.subset_adjSet {G : Graphing J} {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : X ⊆ G.graph.adjSet := hX.2.1

/-- A symmetric Borel edge set is invariant under preimage by `Prod.swap`. -/
theorem IsBorelEdgeSet.preimage_swap {G : Graphing J} {X : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) : Prod.swap ⁻¹' X = X := hX.2.2

/-- Symmetry of membership in a symmetric Borel edge set. -/
theorem IsBorelEdgeSet.symm {G : Graphing J} {X : Set (J × J)} (hX : G.IsBorelEdgeSet X)
    {x y : J} (hxy : (x, y) ∈ X) : (y, x) ∈ X :=
  show (x, y) ∈ Prod.swap ⁻¹' X from hX.preimage_swap.symm ▸ hxy

/-- The empty edge set is a symmetric Borel edge set of `G`. -/
theorem isBorelEdgeSet_empty (G : Graphing J) : G.IsBorelEdgeSet ∅ :=
  ⟨MeasurableSet.empty, Set.empty_subset _, by simp⟩

/-- The full adjacency set `G.graph.adjSet` is a symmetric Borel edge set of `G`. -/
theorem isBorelEdgeSet_adjSet (G : Graphing J) : G.IsBorelEdgeSet G.graph.adjSet :=
  ⟨G.isBorelGraph.measurableSet_adjSet, Set.Subset.rfl, by
    ext ⟨x, y⟩; exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩⟩

/-- Binary union of symmetric Borel edge sets is a symmetric Borel edge set. -/
theorem IsBorelEdgeSet.union {G : Graphing J} {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) : G.IsBorelEdgeSet (X ∪ Y) :=
  ⟨hX.measurableSet.union hY.measurableSet, Set.union_subset hX.subset_adjSet hY.subset_adjSet,
    by rw [Set.preimage_union, hX.preimage_swap, hY.preimage_swap]⟩

/-- Binary intersection of symmetric Borel edge sets is a symmetric Borel edge set. -/
theorem IsBorelEdgeSet.inter {G : Graphing J} {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) : G.IsBorelEdgeSet (X ∩ Y) :=
  ⟨hX.measurableSet.inter hY.measurableSet, Set.inter_subset_left.trans hX.subset_adjSet,
    by rw [Set.preimage_inter, hX.preimage_swap, hY.preimage_swap]⟩

/-- Set difference of symmetric Borel edge sets is a symmetric Borel edge set. -/
theorem IsBorelEdgeSet.sdiff {G : Graphing J} {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) : G.IsBorelEdgeSet (X \ Y) :=
  ⟨hX.measurableSet.diff hY.measurableSet, Set.sdiff_subset.trans hX.subset_adjSet,
    by rw [Set.preimage_sdiff, hX.preimage_swap, hY.preimage_swap]⟩

/-- Countable union of symmetric Borel edge sets is a symmetric Borel edge set. -/
theorem isBorelEdgeSet_iUnion (G : Graphing J) {ι : Type*} [Countable ι]
    {X : ι → Set (J × J)} (hX : ∀ i, G.IsBorelEdgeSet (X i)) :
    G.IsBorelEdgeSet (⋃ i, X i) :=
  ⟨MeasurableSet.iUnion fun i ↦ (hX i).measurableSet,
    Set.iUnion_subset fun i ↦ (hX i).subset_adjSet,
    by rw [Set.preimage_iUnion]; exact Set.iUnion_congr fun i ↦ (hX i).preimage_swap⟩

/-- Nonempty countable intersection of symmetric Borel edge sets is a symmetric Borel edge set. -/
theorem isBorelEdgeSet_iInter (G : Graphing J) {ι : Type*} [Countable ι] [Nonempty ι]
    {X : ι → Set (J × J)} (hX : ∀ i, G.IsBorelEdgeSet (X i)) :
    G.IsBorelEdgeSet (⋂ i, X i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨MeasurableSet.iInter fun i ↦ (hX i).measurableSet,
    (Set.iInter_subset X i₀).trans (hX i₀).subset_adjSet,
    by rw [Set.preimage_iInter]; exact Set.iInter_congr fun i ↦ (hX i).preimage_swap⟩

/-- Spanning simple subgraph of `G.graph` whose adjacency relation is a symmetric Borel edge set
`X ⊆ G.graph.adjSet`. -/
def edgeSubgraph (G : Graphing J) (X : Set (J × J)) (hX : G.IsBorelEdgeSet X) : SimpleGraph J where
  Adj x y := (x, y) ∈ X
  symm := ⟨fun _ _ h ↦ hX.symm h⟩
  loopless := ⟨fun x h ↦ G.graph.loopless.irrefl x (hX.subset_adjSet h)⟩

@[simp, grind =] theorem edgeSubgraph_adj (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) {x y : J} : (G.edgeSubgraph X hX).Adj x y ↔ (x, y) ∈ X := Iff.rfl

@[simp, grind =] theorem edgeSubgraph_adjSet (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) : (G.edgeSubgraph X hX).adjSet = X := rfl

/-- `G.edgeSubgraph X hX` is a spanning subgraph of `G.graph`. -/
theorem edgeSubgraph_le (G : Graphing J) (X : Set (J × J)) (hX : G.IsBorelEdgeSet X) :
    G.edgeSubgraph X hX ≤ G.graph := fun _ _ h ↦ hX.subset_adjSet h

/-- `G.edgeSubgraph X hX` is a Borel graph. -/
theorem edgeSubgraph_isBorelGraph (G : Graphing J) (X : Set (J × J)) (hX : G.IsBorelEdgeSet X) :
    (G.edgeSubgraph X hX).IsBorelGraph := hX.measurableSet

/-- `G.edgeSubgraph X hX` inherits any uniform degree bound `D` of `G.graph`. -/
theorem edgeSubgraph_hasBoundedDegree (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) {D : ℕ} (hD : G.graph.HasBoundedDegree D) :
    (G.edgeSubgraph X hX).HasBoundedDegree D := fun x ↦
  (Set.encard_le_encard (show (G.edgeSubgraph X hX).neighborSet x ⊆ G.graph.neighborSet x from
    fun _ hy ↦ hX.subset_adjSet hy)).trans (hD.encard_neighborSet_le x)

@[simp, grind =] theorem edgeSubgraph_empty (G : Graphing J) :
    G.edgeSubgraph ∅ G.isBorelEdgeSet_empty = ⊥ := by ext x y; simp

@[simp, grind =] theorem edgeSubgraph_adjSet_eq (G : Graphing J) :
    G.edgeSubgraph G.graph.adjSet G.isBorelEdgeSet_adjSet = G.graph := by ext x y; simp

/-- `edgeSubgraph` sends union of symmetric Borel edge sets to supremum of simple graphs. -/
theorem edgeSubgraph_union (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    G.edgeSubgraph (X ∪ Y) (hX.union hY) = G.edgeSubgraph X hX ⊔ G.edgeSubgraph Y hY := by
  ext x y; simp

/-- `edgeSubgraph` sends intersection of symmetric Borel edge sets to infimum of simple graphs. -/
theorem edgeSubgraph_inter (G : Graphing J) {X Y : Set (J × J)}
    (hX : G.IsBorelEdgeSet X) (hY : G.IsBorelEdgeSet Y) :
    G.edgeSubgraph (X ∩ Y) (hX.inter hY) = G.edgeSubgraph X hX ⊓ G.edgeSubgraph Y hY := by
  ext x y; simp

end BorelEdgeSet

section Subgraphing
variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Spanning subgraphing of `G` obtained by restricting edges to a symmetric Borel edge set `X`
(preserving the vertex measure `G.measure`). -/
noncomputable def subgraphing (G : Graphing J) (X : Set (J × J)) (hX : G.IsBorelEdgeSet X) :
    Graphing J where
  graph := G.edgeSubgraph X hX
  measure := G.measure
  isProbabilityMeasure := G.isProbabilityMeasure
  isBorelGraph := G.edgeSubgraph_isBorelGraph X hX
  exists_hasBoundedDegree :=
    let ⟨D, hD⟩ := G.exists_hasBoundedDegree
    ⟨D, G.edgeSubgraph_hasBoundedDegree X hX hD⟩
  measure_preserving := by
    intro A B hA hB
    have hsec : ∀ x : J, Descriptive.verticalSection X x = (G.edgeSubgraph X hX).neighborSet x :=
      fun _ ↦ rfl
    have hAB : G.unnormEdgeMeasure (X ∩ (A ×ˢ B)) =
        ∫⁻ x in A, ((G.edgeSubgraph X hX).neighborSet x ∩ B).encard.toENNReal ∂G.measure := by
      rw [G.unnormEdgeMeasure_apply (hX.measurableSet.inter (hA.prod hB)),
        G.lintegral_verticalSection_inter_prod hX.subset_adjSet hA]
      simp_rw [hsec]
    have hBA : G.unnormEdgeMeasure (X ∩ (B ×ˢ A)) =
        ∫⁻ x in B, ((G.edgeSubgraph X hX).neighborSet x ∩ A).encard.toENNReal ∂G.measure := by
      rw [G.unnormEdgeMeasure_apply (hX.measurableSet.inter (hB.prod hA)),
        G.lintegral_verticalSection_inter_prod hX.subset_adjSet hB]
      simp_rw [hsec]
    rw [← hAB, ← hBA, ← G.unnormEdgeMeasure_preimage_swap (hX.measurableSet.inter (hA.prod hB)),
      Set.preimage_inter, hX.preimage_swap, Set.preimage_swap_prod]

@[simp, grind =] theorem subgraphing_graph (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) : (G.subgraphing X hX).graph = G.edgeSubgraph X hX := rfl

@[simp, grind =] theorem subgraphing_measure (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) : (G.subgraphing X hX).measure = G.measure := rfl

/-- `G.subgraphing X hX` inherits any uniform degree bound `D` of `G.graph`. -/
theorem subgraphing_hasBoundedDegree (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) {D : ℕ} (hD : G.graph.HasBoundedDegree D) :
    (G.subgraphing X hX).graph.HasBoundedDegree D := G.edgeSubgraph_hasBoundedDegree X hX hD

/-- The unnormalized edge measure of `G.subgraphing X hX` is the restriction of
`G.unnormEdgeMeasure` to `X`. -/
theorem unnormEdgeMeasure_subgraphing_eq_restrict (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) :
    (G.subgraphing X hX).unnormEdgeMeasure = G.unnormEdgeMeasure.restrict X := by
  ext S hS
  rw [(G.subgraphing X hX).unnormEdgeMeasure_apply hS, Measure.restrict_apply hS,
    G.unnormEdgeMeasure_apply (hS.inter hX.measurableSet)]
  simp only [subgraphing_graph, subgraphing_measure, edgeSubgraph_adjSet]
  rw [Set.inter_assoc, Set.inter_eq_left.mpr hX.subset_adjSet]

/-- Evaluating the unnormalized edge measure of `G.subgraphing X hX` on any set `S ⊆ J × J` gives
`G.unnormEdgeMeasure (S ∩ X)`. -/
theorem unnormEdgeMeasure_subgraphing (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) (S : Set (J × J)) :
    (G.subgraphing X hX).unnormEdgeMeasure S = G.unnormEdgeMeasure (S ∩ X) := by
  rw [G.unnormEdgeMeasure_subgraphing_eq_restrict X hX, Measure.restrict_apply' hX.measurableSet]

/-- Unconditional normalized edge-measure scaling identity for a subgraphing: for every
`S ⊆ J × J`, multiplying the subgraphing's average degree by its normalized edge measure of `S`
equals `G.averageDegree * (G.edgeMeasure (S ∩ X)).toReal`. -/
theorem averageDegree_mul_edgeMeasure_subgraphing (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) (S : Set (J × J)) :
    (G.subgraphing X hX).averageDegree * ((G.subgraphing X hX).edgeMeasure S).toReal =
      G.averageDegree * (G.edgeMeasure (S ∩ X)).toReal := by
  rw [(G.subgraphing X hX).averageDegree_mul_edgeMeasure_toReal S,
    G.unnormEdgeMeasure_subgraphing X hX S,
    ← G.averageDegree_mul_edgeMeasure_toReal (S ∩ X)]

/-- Conditional edge-measure formula for a subgraphing with positive average degree: for every
`S ⊆ X`, `(G.subgraphing X hX).edgeMeasure S = G.edgeMeasure S / G.edgeMeasure X`. -/
theorem edgeMeasure_subgraphing (G : Graphing J) (X : Set (J × J)) (hX : G.IsBorelEdgeSet X)
    (hpos : 0 < (G.subgraphing X hX).averageDegree) {S : Set (J × J)} (hSX : S ⊆ X) :
    (G.subgraphing X hX).edgeMeasure S = G.edgeMeasure S / G.edgeMeasure X := by
  have hc' : ENNReal.ofReal (G.subgraphing X hX).averageDegree = G.unnormEdgeMeasure X := by
    rw [← (G.subgraphing X hX).unnormEdgeMeasure_univ_eq_ofReal_averageDegree,
      G.unnormEdgeMeasure_subgraphing X hX Set.univ, Set.univ_inter]
  have hc'_pos : 0 < G.unnormEdgeMeasure X := hc' ▸ ENNReal.ofReal_pos.mpr hpos
  have hc_pos : 0 < G.averageDegree := by
    have hle : G.unnormEdgeMeasure X ≤ ENNReal.ofReal G.averageDegree := by
      rw [← G.unnormEdgeMeasure_univ_eq_ofReal_averageDegree]
      exact measure_mono (Set.subset_univ X)
    exact ENNReal.ofReal_pos.mp (lt_of_lt_of_le hc'_pos hle)
  have hc_ne0 : ENNReal.ofReal G.averageDegree ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_netop : ENNReal.ofReal G.averageDegree ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [(G.subgraphing X hX).edgeMeasure_def, G.edgeMeasure_def]
  simp only [hpos.ne', hc_pos.ne', ↓reduceIte, smul_apply, smul_eq_mul,
    G.unnormEdgeMeasure_subgraphing X hX S, Set.inter_eq_left.mpr hSX, hc']
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hc_netop))
    (Or.inl (ENNReal.inv_ne_top.mpr hc_ne0)), inv_inv]
  calc (G.unnormEdgeMeasure X)⁻¹ * G.unnormEdgeMeasure S
      = ((ENNReal.ofReal G.averageDegree)⁻¹ * ENNReal.ofReal G.averageDegree) *
          ((G.unnormEdgeMeasure X)⁻¹ * G.unnormEdgeMeasure S) := by
        rw [ENNReal.inv_mul_cancel hc_ne0 hc_netop, one_mul]
    _ = (ENNReal.ofReal G.averageDegree)⁻¹ * G.unnormEdgeMeasure S *
          (ENNReal.ofReal G.averageDegree * (G.unnormEdgeMeasure X)⁻¹) := by ring

/-- Real-valued conditional edge-measure formula for a subgraphing with positive average degree. -/
theorem edgeMeasure_subgraphing_toReal (G : Graphing J) (X : Set (J × J))
    (hX : G.IsBorelEdgeSet X) (hpos : 0 < (G.subgraphing X hX).averageDegree)
    {S : Set (J × J)} (hSX : S ⊆ X) :
    ((G.subgraphing X hX).edgeMeasure S).toReal =
      (G.edgeMeasure S).toReal / (G.edgeMeasure X).toReal := by
  rw [G.edgeMeasure_subgraphing X hX hpos hSX, ENNReal.toReal_div]

end Subgraphing

/-! ### Finite graphings -/

section FiniteGraphing
variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Canonical uniform graphing associated to a finite simple graph `H` on a nonempty finite
discrete measurable space `V`, equipped with `(|V| : ℝ≥0∞)⁻¹ • Measure.count`. -/
noncomputable def ofFiniteGraph (H : SimpleGraph V) : Graphing V where
  graph := H
  measure := (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count
  isProbabilityMeasure := by
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul, Measure.count_apply MeasurableSet.univ,
      Set.encard_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  isBorelGraph := by rw [isBorelGraph_iff]; exact (Set.toFinite _).measurableSet
  exists_hasBoundedDegree :=
    ⟨Fintype.card V, fun x ↦ (Set.encard_le_encard (Set.subset_univ _)).trans
      (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card])⟩
  measure_preserving := by
    classical
    intro A B _ _
    simp only [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    congr 1
    have hsum : ∀ (U W : Set V),
        ∫⁻ x in U, (H.neighborSet x ∩ W).encard.toENNReal ∂Measure.count =
          ∑ x : V, ∑ y : V, if x ∈ U ∧ y ∈ W ∧ H.Adj x y then (1 : ℝ≥0∞) else 0 := by
      intro U W
      rw [← lintegral_indicator (MeasurableSet.of_discrete (s := U)), lintegral_count, tsum_fintype]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hcard : (H.neighborSet x ∩ W).encard.toENNReal =
            ((Finset.univ.filter fun y : V ↦ y ∈ W ∧ H.Adj x y).card : ℝ≥0∞) := by
          have heq : H.neighborSet x ∩ W =
              ((Finset.univ.filter fun y : V ↦ y ∈ W ∧ H.Adj x y : Finset V) : Set V) := by
            ext y; simp [SimpleGraph.mem_neighborSet, and_comm]
          rw [heq, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
        rw [hcard, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by simp [hx]
      · rw [Set.indicator_of_notMem hx]; simp [hx]
    rw [hsum A B, hsum B A, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    have hiff : (x ∈ A ∧ y ∈ B ∧ H.Adj x y) ↔ (y ∈ B ∧ x ∈ A ∧ H.Adj y x) := by tauto
    simp only [hiff]

@[simp, grind =] theorem ofFiniteGraph_graph (H : SimpleGraph V) : (ofFiniteGraph H).graph = H :=
  rfl

@[simp, grind =] theorem ofFiniteGraph_measure (H : SimpleGraph V) :
    (ofFiniteGraph H).measure = (Fintype.card V : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- The average degree of `Graphing.ofFiniteGraph H` is the arithmetic mean of vertex degrees
`(∑ x : V, ((H.neighborSet x).ncard : ℝ)) / Fintype.card V`. -/
theorem averageDegree_ofFiniteGraph (H : SimpleGraph V) :
    (ofFiniteGraph H).averageDegree =
      (∑ x : V, ((H.neighborSet x).ncard : ℝ)) / Fintype.card V := by
  rw [averageDegree_def, ofFiniteGraph_measure, integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul,
    deg_def, ofFiniteGraph_graph]

end FiniteGraphing

end Graphing

/-! ### Domain-authentic positive and negative witnesses -/

section Witnesses

/-- Positive witness: complete graph `K₂` on `Fin 2` as a uniform graphing. -/
noncomputable def completeTwoGraphing : Graphing (Fin 2) :=
  Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 2))

theorem completeTwoGraphing_def :
    completeTwoGraphing = Graphing.ofFiniteGraph (⊤ : SimpleGraph (Fin 2)) := rfl

/-- The `K₂` graphing has average degree `1`. -/
theorem averageDegree_completeTwoGraphing : completeTwoGraphing.averageDegree = 1 := by
  rw [completeTwoGraphing_def, Graphing.averageDegree_ofFiniteGraph, Fin.sum_univ_two]
  have h0 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0).ncard = 1 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 = {1} := by ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]
  have h1 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 1).ncard = 1 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).neighborSet 1 = {0} := by ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]
  rw [h0, h1]; norm_num

/-- The normalized edge measure of `K₂` is a probability measure. -/
theorem isProbabilityMeasure_edgeMeasure_completeTwoGraphing :
    IsProbabilityMeasure completeTwoGraphing.edgeMeasure :=
  completeTwoGraphing.isProbabilityMeasure_edgeMeasure
    (by rw [averageDegree_completeTwoGraphing]; norm_num)

/-- The normalized edge measure of `K₂` assigns full mass `1` to `adjSet`. -/
theorem edgeMeasure_adjSet_completeTwoGraphing :
    completeTwoGraphing.edgeMeasure completeTwoGraphing.graph.adjSet = 1 := by
  have _ : IsProbabilityMeasure completeTwoGraphing.edgeMeasure :=
    isProbabilityMeasure_edgeMeasure_completeTwoGraphing
  have hadd := measure_add_measure_compl (μ := completeTwoGraphing.edgeMeasure)
    completeTwoGraphing.isBorelGraph.measurableSet_adjSet
  rw [completeTwoGraphing.edgeMeasure_compl_adjSet, add_zero, measure_univ] at hadd
  exact hadd

namespace Graphing

/-- The `3`-vertex path graph `P₃` on `Fin 3` with edges `0 — 1 — 2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro i (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩

theorem pathThreeGraph_def :
    pathThreeGraph.Adj =
      fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  rfl

@[simp, grind =] theorem pathThreeGraph_adj {i j : Fin 3} :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

end Graphing

/-- Positive witness: `3`-vertex path `P₃` on `Fin 3` as a uniform graphing. -/
noncomputable def pathThreeGraphing : Graphing (Fin 3) :=
  Graphing.ofFiniteGraph Graphing.pathThreeGraph

theorem pathThreeGraphing_def :
    pathThreeGraphing = Graphing.ofFiniteGraph Graphing.pathThreeGraph := rfl

/-- The `P₃` graphing has average degree `4 / 3`. -/
theorem averageDegree_pathThreeGraphing : pathThreeGraphing.averageDegree = 4 / 3 := by
  rw [pathThreeGraphing_def, Graphing.averageDegree_ofFiniteGraph, Fin.sum_univ_three]
  have h0 : (Graphing.pathThreeGraph.neighborSet 0).ncard = 1 := by
    have heq : Graphing.pathThreeGraph.neighborSet 0 = {1} := by ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]
  have h1 : (Graphing.pathThreeGraph.neighborSet 1).ncard = 2 := by
    have heq : Graphing.pathThreeGraph.neighborSet 1 = {0, 2} := by ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
  have h2 : (Graphing.pathThreeGraph.neighborSet 2).ncard = 1 := by
    have heq : Graphing.pathThreeGraph.neighborSet 2 = {1} := by ext x; fin_cases x <;> simp
    rw [heq, Set.ncard_singleton]
  rw [h0, h1, h2]; norm_num

/-- Non-uniform probability measure `(1 / 3) • δ₀ + (2 / 3) • δ₁` on `Fin 2`. -/
noncomputable def nonUniformTwoMeasure : Measure (Fin 2) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1

theorem nonUniformTwoMeasure_def :
    nonUniformTwoMeasure =
      (1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (2 / 3 : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- `nonUniformTwoMeasure` is a genuine probability measure on `Fin 2`. -/
theorem isProbabilityMeasure_nonUniformTwoMeasure :
    IsProbabilityMeasure nonUniformTwoMeasure := by
  refine ⟨?_⟩
  rw [nonUniformTwoMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Negative witness: `K₂` on `Fin 2` with the non-uniform probability measure
`(1 / 3) • δ₀ + (2 / 3) • δ₁` violates the graphing measure-preservation equation. -/
theorem not_measure_preserving_completeTwo_nonUniform :
    ¬ ∀ ⦃A B : Set (Fin 2)⦄, MeasurableSet A → MeasurableSet B →
        ∫⁻ x in A, ((⊤ : SimpleGraph (Fin 2)).neighborSet x ∩ B).encard.toENNReal
            ∂nonUniformTwoMeasure =
          ∫⁻ x in B, ((⊤ : SimpleGraph (Fin 2)).neighborSet x ∩ A).encard.toENNReal
            ∂nonUniformTwoMeasure := by
  intro hmp
  have h := hmp (A := {(0 : Fin 2)}) (B := {(1 : Fin 2)})
    MeasurableSet.of_discrete MeasurableSet.of_discrete
  have h01 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 0 ∩ {1}).encard.toENNReal = 1 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).neighborSet 0 ∩ {1} = {1} := by
      ext x; fin_cases x <;> simp
    rw [heq, Set.encard_singleton, ENat.toENNReal_one]
  have h10 : ((⊤ : SimpleGraph (Fin 2)).neighborSet 1 ∩ {0}).encard.toENNReal = 1 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).neighborSet 1 ∩ {0} = {0} := by
      ext x; fin_cases x <;> simp
    rw [heq, Set.encard_singleton, ENat.toENNReal_one]
  have hm0 : nonUniformTwoMeasure {0} = 1 / 3 := by
    rw [nonUniformTwoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))]
    simp
  have hm1 : nonUniformTwoMeasure {1} = 2 / 3 := by
    rw [nonUniformTwoMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_notMem (by decide : (0 : Fin 2) ∉ ({1} : Set (Fin 2))),
      Set.indicator_of_mem (Set.mem_singleton _)]
    simp
  rw [lintegral_singleton, lintegral_singleton, h01, h10, one_mul, one_mul, hm0, hm1] at h
  have hmul := congrArg (· * (3 : ℝ≥0∞)) h
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hmul
  exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hmul

/-- Negative witness: there is no graphing on `Fin 2` with underlying graph `K₂` and vertex
measure `nonUniformTwoMeasure`. -/
theorem not_exists_graphing_completeTwo_nonUniform :
    ¬ ∃ G : Graphing (Fin 2), G.graph = ⊤ ∧ G.measure = nonUniformTwoMeasure := by
  rintro ⟨G, hG, hμ⟩
  refine not_measure_preserving_completeTwo_nonUniform fun A B hA hB ↦ ?_
  simpa only [hG, hμ] using G.measure_preserving hA hB

end Witnesses

end SimpleGraph
