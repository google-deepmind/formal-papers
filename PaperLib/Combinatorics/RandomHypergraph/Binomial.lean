module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Basic

/-!
# Binomial (Erdős–Rényi) Random Uniform Hypergraphs and Power-Form Chernoff Bounds

This module constructs the canonical measurable structure on `TauCeti.UniformHypergraph r V`, the
binomial (Erdős–Rényi) random `r`-uniform hypergraph probability measure
`TauCeti.UniformHypergraph.binomialRandomMeasure r V p` on any finite vertex type `V`, and
power-form multiplicative Chernoff inequalities:

1. **Measurable structure and edge-set constructor**:
   `TauCeti.UniformHypergraph.instMeasurableSpaceUniformHypergraph` (induced by hyperedge
   membership `e ∈ H.edges`),
   `TauCeti.UniformHypergraph.instMeasurableSingletonClassUniformHypergraph` on countable vertex
   types, `TauCeti.UniformHypergraph.ofEdgeSet`, and measurable equivalence relabellings
   `TauCeti.UniformHypergraph.measurableEquivCongr`.
2. **Binomial random `r`-uniform hypergraph measure**:
   `TauCeti.UniformHypergraph.binomialRandomMeasure r V p` defined as the pushforward of
   `ProbabilityTheory.setBernoulli {e : Finset V | e.card = r} p` along `ofEdgeSet r V`, boundary
   Dirac laws at `p = 0`, `p = 1`, and `Fintype.card V < r`, exact two-sided and one-sided cylinder
   probabilities, singleton masses, and injective vertex-embedding pullback functoriality along
   `TauCeti.UniformHypergraph.comapEmbedding`.
3. **Edge-indicator independence, disjoint-block independence, and binomial edge counts**:
   mutual independence (`ProbabilityTheory.iIndepFun`) of hyperedge indicators `e ∈ H.edges`,
   disjoint-block independence via `TauCeti.Probability.blockSigma`, exact `Bin(#S, p)` laws and
   expectations for `#(H.edges ∩ S)` and `#H.edges`, and power-form multiplicative Chernoff bounds
   `(exp 1 * μ₀ / t) ^ t` for independent `[0, 1]` sums and binomial variables.

## Main declarations

- `TauCeti.UniformHypergraph.instMeasurableSpaceUniformHypergraph`,
  `TauCeti.UniformHypergraph.measurable_iff_mem_edges`,
  `TauCeti.UniformHypergraph.measurable_mem_edges`,
  `TauCeti.UniformHypergraph.instMeasurableSingletonClassUniformHypergraph`,
  `TauCeti.UniformHypergraph.ofEdgeSet`, `TauCeti.UniformHypergraph.measurable_ofEdgeSet`,
  `TauCeti.UniformHypergraph.measurableEquivCongr`: measurable structure on `UniformHypergraph r V`.
- `TauCeti.UniformHypergraph.binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_zero`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_one`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_of_card_lt`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_subset_inter_disjoint`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_subset_inter_disjoint`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_subset`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_disjoint`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_mem_edge`,
  `TauCeti.UniformHypergraph.binomialRandomMeasure_real_singleton`,
  `TauCeti.UniformHypergraph.comapEmbedding`, `TauCeti.UniformHypergraph.mapEmbedding`,
  `TauCeti.UniformHypergraph.map_comapEmbedding_binomialRandomMeasure`: binomial random hypergraph
  measure, cylinder laws, and injective pullback functoriality.
- `TauCeti.UniformHypergraph.iIndepFun_mem_edges_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.iIndepFun_edges_inter_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.iIndepFun_induce_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.hasLaw_card_edges_inter_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.hasLaw_card_edges_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.integral_card_edges_inter_binomialRandomMeasure`,
  `TauCeti.UniformHypergraph.integral_card_edges_binomialRandomMeasure`: independence and binomial
  edge-count laws.
- `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_rpow_of_sum_integral_le`,
  `ProbabilityTheory.measureReal_ge_le_rpow_of_hasLaw_binomial`,
  `ProbabilityTheory.measureReal_gt_le_rpow_of_hasLaw_binomial`: power-form multiplicative Chernoff
  inequalities.

## References

* Huy Pham, Hoang Ta, *A Fast Hierarchical Splitting Approach for Non-Adaptive Learning of
  Random Hypergraphs*, arXiv:2605.09970 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace TauCeti.UniformHypergraph

/-! ### 1. Measurable structure and edge-set constructor on `UniformHypergraph r V` -/

section MeasurableStructure

variable {r : ℕ} {U V W : Type*}

/-- Canonical measurable space structure on `UniformHypergraph r V`, pulled back from the product
σ-algebra on `Finset V → Prop` along hyperedge membership `fun H e ↦ e ∈ H.edges`. -/
instance instMeasurableSpaceUniformHypergraph :
    MeasurableSpace (UniformHypergraph r V) :=
  MeasurableSpace.comap (fun H (e : Finset V) ↦ e ∈ H.edges) inferInstance

/-- A `UniformHypergraph r V`-valued map is measurable if and only if every hyperedge membership
predicate `ω ↦ e ∈ (H ω).edges` is measurable. -/
theorem measurable_iff_mem_edges {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Ω → UniformHypergraph r V} :
    Measurable H ↔ ∀ e : Finset V, Measurable fun ω ↦ e ∈ (H ω).edges := by
  simp [measurable_comap_iff, measurable_pi_iff]

/-- Hyperedge membership `H ↦ e ∈ H.edges` is measurable for every finite vertex subset `e`. -/
@[fun_prop]
theorem measurable_mem_edges (e : Finset V) :
    Measurable (fun H : UniformHypergraph r V ↦ e ∈ H.edges) :=
  measurable_iff_mem_edges.mp measurable_id e

/-- On a countable vertex type `V`, singleton hypergraphs `{H₀}` are measurable. -/
instance instMeasurableSingletonClassUniformHypergraph [Countable V] :
    MeasurableSingletonClass (UniformHypergraph r V) where
  measurableSet_singleton H₀ := by
    have hpre : ({H₀} : Set (UniformHypergraph r V)) =
        (fun H (e : Finset V) ↦ e ∈ H.edges) ⁻¹' {fun e : Finset V ↦ e ∈ H₀.edges} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_preimage, UniformHypergraph.ext_iff,
        Finset.ext_iff, funext_iff, eq_iff_iff]
    rw [hpre]
    exact (measurableSet_singleton _).preimage (comap_measurable _)

/-- Construct an `r`-uniform hypergraph on a finite vertex type `V` from an arbitrary set
`S : Set (Finset V)` by retaining all `r`-element subsets belonging to `S`. -/
noncomputable def ofEdgeSet (r : ℕ) (V : Type*) [Fintype V] (S : Set (Finset V)) :
    UniformHypergraph r V where
  edges := by classical exact Finset.univ.filter (fun e : Finset V ↦ e ∈ S ∧ e.card = r)
  edge_card e he := by classical exact (Finset.mem_filter.mp he).2.2

/-- Definitional unfolding of `ofEdgeSet r V S`. -/
lemma ofEdgeSet_def (r : ℕ) (V : Type*) [Fintype V] (S : Set (Finset V)) :
    ofEdgeSet r V S =
      ⟨by classical exact Finset.univ.filter (fun e : Finset V ↦ e ∈ S ∧ e.card = r),
       fun e he ↦ by classical exact (Finset.mem_filter.mp he).2.2⟩ := rfl

/-- Membership characterization for `(ofEdgeSet r V S).edges`. -/
@[simp, grind =]
lemma mem_ofEdgeSet_edges_iff [Fintype V] {S : Set (Finset V)} {e : Finset V} :
    e ∈ (ofEdgeSet r V S).edges ↔ e ∈ S ∧ e.card = r := by
  classical simp [ofEdgeSet_def]

/-- Applying `ofEdgeSet` to `(H.edges : Set (Finset V))` recovers `H`. -/
@[simp]
lemma ofEdgeSet_edges [Fintype V] (H : UniformHypergraph r V) :
    ofEdgeSet r V (H.edges : Set (Finset V)) = H := by
  ext e
  simp only [mem_ofEdgeSet_edges_iff, Finset.mem_coe, and_iff_left_iff_imp]
  exact H.edge_card e

/-- `ofEdgeSet r V ∅` is the empty `r`-uniform hypergraph. -/
@[simp]
lemma ofEdgeSet_empty [Fintype V] : ofEdgeSet r V ∅ = empty r V := by
  ext e; simp

/-- `ofEdgeSet r V Set.univ` is the complete `r`-uniform hypergraph. -/
@[simp]
lemma ofEdgeSet_univ [Fintype V] : ofEdgeSet r V Set.univ = complete r V := by
  ext e; simp

/-- `ofEdgeSet r V {e | e.card = r}` is the complete `r`-uniform hypergraph. -/
@[simp]
lemma ofEdgeSet_rSets [Fintype V] :
    ofEdgeSet r V {e : Finset V | e.card = r} = complete r V := by
  ext e; simp

/-- `ofEdgeSet r V` is measurable from `Set (Finset V)` to `UniformHypergraph r V`. -/
@[simp, fun_prop]
theorem measurable_ofEdgeSet (r : ℕ) (V : Type*) [Fintype V] :
    Measurable (ofEdgeSet r V) :=
  measurable_iff_mem_edges.mpr fun e ↦ by
    simp only [mem_ofEdgeSet_edges_iff]
    exact (by fun_prop : Measurable fun S : Set (Finset V) ↦ e ∈ S).and measurable_const

/-- Pushing forward along a bijection `φ : U ≃ V` is measurable. -/
@[fun_prop]
theorem measurable_mapEquiv (φ : U ≃ V) :
    Measurable (mapEquiv φ : UniformHypergraph r U → UniformHypergraph r V) :=
  measurable_iff_mem_edges.mpr fun e ↦ by
    simp only [mem_mapEquiv_edges_iff]
    exact measurable_mem_edges _

/-- Measurable isomorphism `UniformHypergraph r U ≃ᵐ UniformHypergraph r V` induced by a vertex
bijection `φ : U ≃ V`. -/
def measurableEquivCongr (φ : U ≃ V) : UniformHypergraph r U ≃ᵐ UniformHypergraph r V where
  toFun := mapEquiv φ
  invFun := mapEquiv φ.symm
  left_inv H := by simp [mapEquiv_trans]
  right_inv H := by simp [mapEquiv_trans]
  measurable_toFun := measurable_mapEquiv φ
  measurable_invFun := measurable_mapEquiv φ.symm

end MeasurableStructure

/-! ### 2. Binomial (Erdős–Rényi) random `r`-uniform hypergraph measure -/

section BinomialMeasure

variable {r : ℕ} {U V : Type*}

/-- The **binomial (Erdős–Rényi) random `r`-uniform hypergraph measure** `𝒢^(r)(V, p)` on a finite
vertex type `V` with edge probability `p : unitInterval`, defined as the pushforward of
`setBer({e : Finset V | e.card = r}, p)` along `ofEdgeSet r V`. -/
noncomputable def binomialRandomMeasure (r : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    Measure (UniformHypergraph r V) :=
  (ProbabilityTheory.setBernoulli {e : Finset V | e.card = r} p).map (ofEdgeSet r V)

/-- Definitional unfolding of `binomialRandomMeasure r V p`. -/
theorem binomialRandomMeasure_def (r : ℕ) (V : Type*) [Fintype V] (p : unitInterval) :
    binomialRandomMeasure r V p =
      (ProbabilityTheory.setBernoulli {e : Finset V | e.card = r} p).map (ofEdgeSet r V) := rfl

/-- Evaluation of `binomialRandomMeasure r V p` on a measurable hypergraph event `S`. -/
theorem binomialRandomMeasure_apply [Fintype V] (p : unitInterval)
    {S : Set (UniformHypergraph r V)} (hS : MeasurableSet S) :
    binomialRandomMeasure r V p S =
      ProbabilityTheory.setBernoulli {e : Finset V | e.card = r} p (ofEdgeSet r V ⁻¹' S) :=
  Measure.map_apply (measurable_ofEdgeSet r V) hS

/-- `binomialRandomMeasure r V p` is a probability measure for every finite vertex type `V` and
edge probability `p : unitInterval`. -/
instance instIsProbabilityMeasureBinomialRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : unitInterval) : IsProbabilityMeasure (binomialRandomMeasure r V p) :=
  ⟨by rw [binomialRandomMeasure_def, Measure.map_apply (measurable_ofEdgeSet r V) .univ,
        Set.preimage_univ, measure_univ]⟩

/-- At `p = 0`, `binomialRandomMeasure r V 0` is the Dirac point mass at `empty r V`. -/
@[simp, grind =]
theorem binomialRandomMeasure_zero (r : ℕ) (V : Type*) [Fintype V] :
    binomialRandomMeasure r V 0 = Measure.dirac (empty r V) := by
  simp [binomialRandomMeasure_def, Measure.map_dirac' (measurable_ofEdgeSet r V)]

/-- At `p = 1`, `binomialRandomMeasure r V 1` is the Dirac point mass at `complete r V`. -/
@[simp, grind =]
theorem binomialRandomMeasure_one (r : ℕ) (V : Type*) [Fintype V] :
    binomialRandomMeasure r V 1 = Measure.dirac (complete r V) := by
  simp [binomialRandomMeasure_def, Measure.map_dirac' (measurable_ofEdgeSet r V)]

/-- When `Fintype.card V < r`, no `r`-element subset exists and `binomialRandomMeasure r V p` is
the Dirac point mass at `empty r V`. -/
theorem binomialRandomMeasure_of_card_lt [Fintype V] (hr : Fintype.card V < r)
    (p : unitInterval) :
    binomialRandomMeasure r V p = Measure.dirac (empty r V) := by
  have hempty : ({e : Finset V | e.card = r} : Set (Finset V)) = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ((e.card_le_univ).trans_lt hr).ne
  rw [binomialRandomMeasure_def, hempty, ProbabilityTheory.setBernoulli_empty,
    Measure.map_dirac' (measurable_ofEdgeSet r V), ofEdgeSet_empty]

/-! ### 3. Cylinder probabilities, singleton masses, and injective pullback functoriality -/

/-- Exact `ℝ≥0∞` two-sided cylinder probability under `binomialRandomMeasure r V p`: for disjoint
finsets `B, C` of `r`-element subsets of `V`,
`ℙ[B ⊆ H.edges ∧ Disjoint C H.edges] = p ^ #B * (1 - p) ^ #C`. -/
theorem binomialRandomMeasure_subset_inter_disjoint [Fintype V] (p : unitInterval)
    {B C : Finset (Finset V)} (hB : ∀ e ∈ B, e.card = r) (hC : ∀ e ∈ C, e.card = r)
    (hBC : Disjoint B C) :
    binomialRandomMeasure r V p {H : UniformHypergraph r V | B ⊆ H.edges ∧ Disjoint C H.edges} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ #B *
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  have hcyl : {H : UniformHypergraph r V | B ⊆ H.edges ∧ Disjoint C H.edges} =
      (⋂ e ∈ B, {H : UniformHypergraph r V | e ∈ H.edges}) ∩
        (⋂ e ∈ C, {H : UniformHypergraph r V | e ∉ H.edges}) := by
    ext H
    simp [Finset.subset_iff, Finset.disjoint_left]
  have hm : MeasurableSet {H : UniformHypergraph r V | B ⊆ H.edges ∧ Disjoint C H.edges} := by
    rw [hcyl]
    refine MeasurableSet.inter
      (B.measurableSet_biInter fun e _ ↦ measurableSet_setOfPred.mpr (measurable_mem_edges e))
      (C.measurableSet_biInter fun e _ ↦
        (measurableSet_setOfPred.mpr (measurable_mem_edges e)).compl)
  rw [binomialRandomMeasure_apply p hm]
  have hpre : ofEdgeSet r V ⁻¹' {H : UniformHypergraph r V | B ⊆ H.edges ∧ Disjoint C H.edges} =
      {S : Set (Finset V) | (B : Set (Finset V)) ⊆ S ∧ Disjoint (C : Set (Finset V)) S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.subset_iff, mem_ofEdgeSet_edges_iff,
      Finset.disjoint_left, Set.subset_def, Finset.mem_coe, Set.disjoint_left]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ (h1 he).1, fun e he hS ↦ h2 he ⟨hS, hC e he⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun {e} he ↦ ⟨h1 e he, hB e he⟩, fun e he hS ↦ h2 he hS.1⟩⟩
  have hBu : (B : Set (Finset V)) ⊆ {e : Finset V | e.card = r} := fun e he ↦ hB e he
  have hCu : (C : Set (Finset V)) ⊆ {e : Finset V | e.card = r} := fun e he ↦ hC e he
  rw [hpre, ProbabilityTheory.setBernoulli_subset_inter_disjoint_finset p hBu hCu hBC]

/-- Exact real two-sided cylinder probability under `binomialRandomMeasure r V p`. -/
theorem binomialRandomMeasure_real_subset_inter_disjoint [Fintype V] (p : unitInterval)
    {B C : Finset (Finset V)} (hB : ∀ e ∈ B, e.card = r) (hC : ∀ e ∈ C, e.card = r)
    (hBC : Disjoint B C) :
    (binomialRandomMeasure r V p).real
        {H : UniformHypergraph r V | B ⊆ H.edges ∧ Disjoint C H.edges} =
      (p : ℝ) ^ #B * (1 - (p : ℝ)) ^ #C := by
  rw [measureReal_def, binomialRandomMeasure_subset_inter_disjoint p hB hC hBC]
  simp

/-- Exact `ℝ≥0∞` inclusion cylinder probability `ℙ[B ⊆ H.edges]` for a finite set `B` of
`r`-element subsets. -/
theorem binomialRandomMeasure_subset [Fintype V] (p : unitInterval)
    {B : Finset (Finset V)} (hB : ∀ e ∈ B, e.card = r) :
    binomialRandomMeasure r V p {H : UniformHypergraph r V | B ⊆ H.edges} =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ #B := by
  simpa using binomialRandomMeasure_subset_inter_disjoint p hB (C := ∅) (by simp) (by simp)

/-- Exact real inclusion cylinder probability `ℙ[B ⊆ H.edges]` for a finite set `B` of
`r`-element subsets. -/
theorem binomialRandomMeasure_real_subset [Fintype V] (p : unitInterval)
    {B : Finset (Finset V)} (hB : ∀ e ∈ B, e.card = r) :
    (binomialRandomMeasure r V p).real {H : UniformHypergraph r V | B ⊆ H.edges} =
      (p : ℝ) ^ #B := by
  rw [measureReal_def, binomialRandomMeasure_subset p hB]
  simp

/-- Exact `ℝ≥0∞` edge-avoidance cylinder probability `ℙ[Disjoint C H.edges]` for a finite set `C`
of `r`-element subsets. -/
theorem binomialRandomMeasure_disjoint [Fintype V] (p : unitInterval)
    {C : Finset (Finset V)} (hC : ∀ e ∈ C, e.card = r) :
    binomialRandomMeasure r V p {H : UniformHypergraph r V | Disjoint C H.edges} =
      (unitInterval.toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  simpa using binomialRandomMeasure_subset_inter_disjoint p (B := ∅) (by simp) hC (by simp)

/-- Exact real edge-avoidance cylinder probability `ℙ[Disjoint C H.edges]` for a finite set `C`
of `r`-element subsets. -/
theorem binomialRandomMeasure_real_disjoint [Fintype V] (p : unitInterval)
    {C : Finset (Finset V)} (hC : ∀ e ∈ C, e.card = r) :
    (binomialRandomMeasure r V p).real {H : UniformHypergraph r V | Disjoint C H.edges} =
      (1 - (p : ℝ)) ^ #C := by
  rw [measureReal_def, binomialRandomMeasure_disjoint p hC]
  simp

/-- Single-hyperedge inclusion probability `ℙ[e ∈ H.edges] = p` for any `r`-element subset `e`. -/
theorem binomialRandomMeasure_real_mem_edge [Fintype V] (p : unitInterval)
    {e : Finset V} (he : e.card = r) :
    (binomialRandomMeasure r V p).real {H : UniformHypergraph r V | e ∈ H.edges} = (p : ℝ) := by
  have heq : {H : UniformHypergraph r V | e ∈ H.edges} =
      {H : UniformHypergraph r V | ({e} : Finset (Finset V)) ⊆ H.edges} := by
    ext H; simp
  rw [heq, binomialRandomMeasure_real_subset p (by simpa using he)]
  simp

/-- Exact singleton mass `(binomialRandomMeasure r V p).real {H₀}` on a finite vertex type `V`. -/
theorem binomialRandomMeasure_real_singleton [Fintype V] (p : unitInterval)
    (H₀ : UniformHypergraph r V) :
    (binomialRandomMeasure r V p).real {H₀} =
      (p : ℝ) ^ #H₀.edges *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose r - #H₀.edges) := by
  classical
  let C : Finset (Finset V) := (complete r V).edges \ H₀.edges
  have hB : ∀ e ∈ H₀.edges, e.card = r := H₀.edge_card
  have hC : ∀ e ∈ C, e.card = r := fun e he ↦
    mem_edges_complete.mp (Finset.mem_sdiff.mp he).1
  have hdisj : Disjoint H₀.edges C :=
    Finset.disjoint_left.mpr fun e heH heC ↦ (Finset.mem_sdiff.mp heC).2 heH
  have heq : ({H₀} : Set (UniformHypergraph r V)) =
      {H : UniformHypergraph r V | H₀.edges ⊆ H.edges ∧ Disjoint C H.edges} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, UniformHypergraph.ext_iff, C]
    refine ⟨fun h ↦ by rw [h]; exact ⟨Finset.Subset.refl _, hdisj.symm⟩, fun ⟨hsub, hdj⟩ ↦ ?_⟩
    refine Finset.Subset.antisymm (fun e heH ↦ ?_) hsub
    by_contra heH₀
    have heC : e ∈ (complete r V).edges \ H₀.edges :=
      Finset.mem_sdiff.mpr ⟨mem_edges_complete.mpr (H.edge_card e heH), heH₀⟩
    exact Finset.disjoint_left.mp hdj heC heH
  have hcardC : #C = (Fintype.card V).choose r - #H₀.edges := by
    have hsub : H₀.edges ⊆ (complete r V).edges := fun e he ↦
      mem_edges_complete.mpr (H₀.edge_card e he)
    rw [Finset.card_sdiff_of_subset hsub, card_edges_complete]
  rw [heq, binomialRandomMeasure_real_subset_inter_disjoint p hB hC hdisj, hcardC]

/-- Pullback of an `r`-uniform hypergraph on `V` along a vertex embedding `ι : U ↪ V`. -/
noncomputable def comapEmbedding (ι : U ↪ V) (H : UniformHypergraph r V) :
    UniformHypergraph r U where
  edges := H.edges.preimage (Finset.mapEmbedding ι).toEmbedding
    (Finset.mapEmbedding ι).injective.injOn
  edge_card e he := by
    have hcard := H.edge_card _ (Finset.mem_preimage.mp he)
    simpa using hcard

/-- Membership characterization for `(comapEmbedding ι H).edges`. -/
@[simp, grind =]
lemma mem_comapEmbedding_edges_iff {ι : U ↪ V} {H : UniformHypergraph r V}
    {e : Finset U} :
    e ∈ (comapEmbedding ι H).edges ↔ e.map ι ∈ H.edges := by
  simp [comapEmbedding, Finset.mapEmbedding_apply]

/-- `comapEmbedding ι` is measurable for every vertex embedding `ι : U ↪ V`. -/
@[fun_prop]
theorem measurable_comapEmbedding (ι : U ↪ V) :
    Measurable (comapEmbedding (r := r) ι) :=
  measurable_iff_mem_edges.mpr fun e ↦ by
    simp only [mem_comapEmbedding_edges_iff]
    exact measurable_mem_edges _

/-- **Injective pullback functoriality**: for any vertex embedding `ι : U ↪ V`, pulling back
`binomialRandomMeasure r V p` along `comapEmbedding ι` yields `binomialRandomMeasure r U p`. -/
theorem map_comapEmbedding_binomialRandomMeasure [Fintype U] [Fintype V]
    (ι : U ↪ V) (p : unitInterval) :
    (binomialRandomMeasure r V p).map (comapEmbedding ι) = binomialRandomMeasure r U p := by
  rw [binomialRandomMeasure_def, binomialRandomMeasure_def,
    Measure.map_map (measurable_comapEmbedding ι) (measurable_ofEdgeSet r V)]
  have hcomp : comapEmbedding ι ∘ ofEdgeSet r V =
      ofEdgeSet r U ∘ Set.preimage (Finset.mapEmbedding ι) := by
    ext S e
    simp [Finset.mapEmbedding_apply]
  have hpre : (Finset.mapEmbedding ι) ⁻¹' {e : Finset V | e.card = r} =
      {e₀ : Finset U | e₀.card = r} := by
    ext e₀
    simp
  rw [hcomp, ← Measure.map_map (measurable_ofEdgeSet r U)
    (ProbabilityTheory.measurable_preimage_set (Finset.mapEmbedding ι)),
    ProbabilityTheory.map_preimage_setBernoulli_of_injective
      (Finset.mapEmbedding ι).injective, hpre]

/-- Pushforward of an `r`-uniform hypergraph on `U` along a vertex embedding `ι : U ↪ V`, padding
vertices outside `Set.range ι` as isolated vertices. -/
def mapEmbedding (ι : U ↪ V) (H : UniformHypergraph r U) : UniformHypergraph r V where
  edges := H.edges.map (Finset.mapEmbedding ι).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simpa using H.edge_card e₀ he₀

/-- Membership of mapped edges in `mapEmbedding ι H`. -/
@[simp, grind =]
lemma mem_mapEmbedding_edges_iff {ι : U ↪ V} {H : UniformHypergraph r U} {e : Finset U} :
    e.map ι ∈ (mapEmbedding ι H).edges ↔ e ∈ H.edges :=
  Finset.mem_map' _

/-- `mapEmbedding ι` preserves the number of hyperedges. -/
@[simp]
lemma card_edges_mapEmbedding (ι : U ↪ V) (H : UniformHypergraph r U) :
    #(mapEmbedding ι H).edges = #H.edges :=
  Finset.card_map _

/-- Pushing forward the pullback `comapEmbedding ι H` recovers a subhypergraph of `H`. -/
lemma mapEmbedding_comapEmbedding_edges_subset (ι : U ↪ V)
    (H : UniformHypergraph r V) :
    (mapEmbedding ι (comapEmbedding ι H)).edges ⊆ H.edges := by
  intro e he
  rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
  exact mem_comapEmbedding_edges_iff.mp he₀

end BinomialMeasure

/-! ### 4. Edge-indicator independence, disjoint-block independence, and binomial counts -/

section IndependenceAndCounts

variable {r : ℕ} {V : Type*}

/-- Under `binomialRandomMeasure r V p`, the hyperedge membership indicators `e ↦ (H ↦ e ∈ H.edges)`
are mutually independent across all finite vertex subsets `e : Finset V`. -/
theorem iIndepFun_mem_edges_binomialRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (e : Finset V) (H : UniformHypergraph r V) ↦ e ∈ H.edges)
      (binomialRandomMeasure r V p) := by
  let u : Set (Finset V) := {e : Finset V | e.card = r}
  let P₀ : Measure (Finset V → Prop) :=
    Measure.infinitePi fun e : Finset V ↦ Ber(e ∈ u, False, p)
  have hP₀_indep :
      ProbabilityTheory.iIndepFun (fun (e : Finset V) (q : Finset V → Prop) ↦ q e) P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  let g : Finset V → Prop → Prop := fun e b ↦ b ∧ e.card = r
  have hg_meas : ∀ e : Finset V, Measurable (g e) := fun _ ↦ .of_discrete
  have hP₀_comp :
      ProbabilityTheory.iIndepFun (fun e (q : Finset V → Prop) ↦ g e (q e)) P₀ :=
    hP₀_indep.comp g hg_meas
  have hmap_pi := hP₀_comp.map_fun_eq_pi_map (fun e ↦ (hg_meas e).comp (measurable_pi_apply e)
    |>.aemeasurable)
  have hber_eq : ProbabilityTheory.setBernoulli u p = P₀.map MeasurableEquiv.setOfPred := by
    rw [ProbabilityTheory.setBernoulli_eq_map]; rfl
  have hcomp_fun : (fun (H : UniformHypergraph r V) (e : Finset V) ↦ e ∈ H.edges) ∘
      ofEdgeSet r V ∘ MeasurableEquiv.setOfPred =
      fun (q : Finset V → Prop) (e : Finset V) ↦ g e (q e) := by
    ext q e; simp [g]
  have hcomp_eval : ∀ e : Finset V, (fun H : UniformHypergraph r V ↦ e ∈ H.edges) ∘
      ofEdgeSet r V ∘ MeasurableEquiv.setOfPred = fun q : Finset V → Prop ↦ g e (q e) := by
    intro e; ext q; simp [g]
  have hm_eval : ∀ e : Finset V,
      AEMeasurable (fun H : UniformHypergraph r V ↦ e ∈ H.edges) (binomialRandomMeasure r V p) :=
    fun e ↦ (measurable_mem_edges e).aemeasurable
  refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm_eval).mpr ?_
  change Measure.map (fun q e ↦ g e (q e)) P₀ =
    Measure.pi fun e ↦ Measure.map (fun q ↦ g e (q e)) P₀ at hmap_pi
  rw [binomialRandomMeasure_def, hber_eq,
    Measure.map_map (measurable_ofEdgeSet r V) MeasurableEquiv.setOfPred.measurable,
    Measure.map_map (measurable_pi_iff.mpr measurable_mem_edges)
      ((measurable_ofEdgeSet r V).comp MeasurableEquiv.setOfPred.measurable),
    hcomp_fun, hmap_pi]
  congr 1 with e
  rw [Measure.map_map (measurable_mem_edges e)
    ((measurable_ofEdgeSet r V).comp MeasurableEquiv.setOfPred.measurable), hcomp_eval e]

/-- **Disjoint-block `iIndepFun` criterion**: if `Z : ∀ i, Ω → α i` is mutually independent on
`(Ω, μ)` and `A : κ → Set ι` is a family of pairwise disjoint index sets, then any family
`f : ∀ k, Ω → β k` such that each `f k` is measurable with respect to `blockSigma Z (A k)` is
mutually independent. -/
theorem iIndepFun_of_measurable_blockSigma {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {Z : ∀ i, Ω → α i}
    (hZ : ProbabilityTheory.iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {A : κ → Set ι} (hA : Pairwise (Function.onFun Disjoint A))
    {β : κ → Type*} [∀ k, MeasurableSpace (β k)] {f : ∀ k, Ω → β k}
    (hf : ∀ k, Measurable[TauCeti.Probability.blockSigma Z (A k)] (f k)) :
    ProbabilityTheory.iIndepFun f μ := by
  classical
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  rw [ProbabilityTheory.iIndepFun_iff]
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro f' _; simp
  | @insert a s ha ih =>
      intro f' hf'
      have hbi : (⋂ i ∈ insert a s, f' i) = f' a ∩ ⋂ i ∈ s, f' i := by ext x; simp
      rw [hbi, Finset.prod_insert ha]
      have ha_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (A a)] (f' a) :=
        (hf a).comap_le _ (hf' a (Finset.mem_insert_self a s))
      have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ k ∈ s, A k)]
          (⋂ k ∈ s, f' k) := by
        refine MeasurableSet.biInter s.countable_toSet fun k hk ↦ ?_
        have hk_le : TauCeti.Probability.blockSigma Z (A k) ≤
            TauCeti.Probability.blockSigma Z (⋃ j ∈ s, A j) :=
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hk)
        exact hk_le _ ((hf k).comap_le _ (hf' k (Finset.mem_insert_of_mem hk)))
      have hdisj : Disjoint (A a) (⋃ k ∈ s, A k) :=
        Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hA fun hEq ↦ ha (hEq ▸ hk)
      have hind := (ProbabilityTheory.Indep_iff _ _ _).mp
        (TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj)
        (f' a) (⋂ k ∈ s, f' k) ha_meas hs_meas
      rw [hind, ih fun k hk ↦ hf' k (Finset.mem_insert_of_mem hk)]

/-- For pairwise disjoint finsets `S : κ → Finset (Finset V)` of candidate hyperedges, the
restricted edge sets `H ↦ H.edges ∩ S k` are mutually independent under
`binomialRandomMeasure r V p`. -/
theorem iIndepFun_edges_inter_binomialRandomMeasure [Fintype V] [DecidableEq V]
    (p : unitInterval) {κ : Type*} {S : κ → Finset (Finset V)}
    (hS : Pairwise (Function.onFun Disjoint S)) :
    ProbabilityTheory.iIndepFun
      (fun k (H : UniformHypergraph r V) ↦ H.edges ∩ S k)
      (binomialRandomMeasure r V p) := by
  let Z : Finset V → UniformHypergraph r V → Prop := fun e H ↦ e ∈ H.edges
  have hZ : ProbabilityTheory.iIndepFun Z (binomialRandomMeasure r V p) :=
    iIndepFun_mem_edges_binomialRandomMeasure r V p
  have hA : Pairwise (Function.onFun Disjoint fun k : κ ↦ (S k : Set (Finset V))) :=
    fun i j hij ↦ Finset.disjoint_coe.mpr (hS hij)
  refine iIndepFun_of_measurable_blockSigma hZ measurable_mem_edges hA fun k s _ ↦ ?_
  have hpre_s : (fun H : UniformHypergraph r V ↦ H.edges ∩ S k) ⁻¹' s =
      ⋃ F ∈ s, (fun H : UniformHypergraph r V ↦ H.edges ∩ S k) ⁻¹' {F} := by
    ext H; simp
  rw [hpre_s]
  refine MeasurableSet.biUnion (Set.to_countable s) fun F _ ↦ ?_
  by_cases hsub : F ⊆ S k
  · have hpre : (fun H : UniformHypergraph r V ↦ H.edges ∩ S k) ⁻¹' {F} =
        (⋂ e ∈ F, {H : UniformHypergraph r V | e ∈ H.edges}) ∩
          (⋂ e ∈ S k \ F, {H : UniformHypergraph r V | e ∉ H.edges}) := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_sdiff, Finset.ext_iff, Finset.mem_inter]
      refine ⟨fun h ↦ ⟨fun e heF ↦ ((h e).mpr heF).1,
        fun e ⟨heS, heF⟩ heH ↦ heF ((h e).mp ⟨heH, heS⟩)⟩,
        fun ⟨h1, h2⟩ e ↦ ⟨fun ⟨heH, heS⟩ ↦ by_contra fun heF ↦ h2 e ⟨heS, heF⟩ heH,
        fun heF ↦ ⟨h1 e heF, hsub heF⟩⟩⟩
    rw [hpre]
    refine MeasurableSet.inter
      (MeasurableSet.biInter F.countable_toSet fun e heF ↦ ?_)
      (MeasurableSet.biInter (S k \ F).countable_toSet fun e heS ↦ ?_)
    · have heq : {H : UniformHypergraph r V | e ∈ H.edges} = Z e ⁻¹' {True} := by ext H; simp [Z]
      rw [heq]
      exact (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := Z) (Finset.mem_coe.mpr (hsub heF))) (measurableSet_singleton True)
    · have heq : {H : UniformHypergraph r V | e ∉ H.edges} = (Z e ⁻¹' {True})ᶜ := by
        ext H; simp [Z]
      rw [heq]
      exact ((TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := Z) (Finset.mem_coe.mpr (Finset.mem_sdiff.mp heS).1))
        (measurableSet_singleton True)).compl
  · have hpre : (fun H : UniformHypergraph r V ↦ H.edges ∩ S k) ⁻¹' {F} = ∅ := by
      ext H
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hEq
      exact hsub (hEq ▸ Finset.inter_subset_right)
    rw [hpre]
    exact @MeasurableSet.empty (UniformHypergraph r V) (TauCeti.Probability.blockSigma Z ↑(S k))

/-- For `1 ≤ r` and pairwise disjoint vertex blocks `B : κ → Finset V`, the induced
subhypergraphs `H ↦ H.induce (B k)` are mutually independent under
`binomialRandomMeasure r V p`. -/
theorem iIndepFun_induce_binomialRandomMeasure [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    (p : unitInterval) {κ : Type*} {B : κ → Finset V} (hB : Pairwise (Function.onFun Disjoint B)) :
    ProbabilityTheory.iIndepFun
      (fun k (H : UniformHypergraph r V) ↦ H.induce (B k))
      (binomialRandomMeasure r V p) := by
  let S : κ → Finset (Finset V) := fun k ↦ (B k).powersetCard r
  have hS : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    obtain ⟨hsubi, hcardi⟩ := Finset.mem_powersetCard.mp hei
    obtain ⟨hsubj, _⟩ := Finset.mem_powersetCard.mp hej
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hcardi ▸ hr)
    exact Finset.disjoint_left.mp (hB hij) (hsubi hv) (hsubj hv)
  let mkSub : ∀ k : κ, Finset (Finset V) → UniformHypergraph r V := fun k E ↦
    { edges := E.filter (fun e ↦ e.card = r)
      edge_card := fun _ he ↦ (Finset.mem_filter.mp he).2 }
  have hcomp : (fun k (H : UniformHypergraph r V) ↦ H.induce (B k)) =
      fun k H ↦ mkSub k (H.edges ∩ S k) := by
    ext k H e
    simp only [mem_induce_edges_iff, mkSub, Finset.mem_filter, Finset.mem_inter, S,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨heH, heB⟩ ↦ ⟨⟨heH, heB, H.edge_card e heH⟩, H.edge_card e heH⟩,
      fun ⟨⟨heH, heB, _⟩, _⟩ ↦ ⟨heH, heB⟩⟩
  rw [hcomp]
  exact (iIndepFun_edges_inter_binomialRandomMeasure p hS).comp mkSub (fun _ ↦ .of_discrete)

/-- For any finite collection `S : Finset (Finset V)` of `r`-element subsets of `V`, the edge
count `H ↦ #(H.edges ∩ S)` has exact binomial distribution `Bin(#S, p)` under
`binomialRandomMeasure r V p`. -/
theorem hasLaw_card_edges_inter_binomialRandomMeasure [Fintype V] [DecidableEq V]
    (p : unitInterval) {S : Finset (Finset V)} (hS : ∀ e ∈ S, e.card = r) :
    ProbabilityTheory.HasLaw
      (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S))
      (ProbabilityTheory.binomial #S p)
      (binomialRandomMeasure r V p) := by
  have hm_card : Measurable (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S)) := by
    have heq : (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S)) =
        fun H ↦ ∑ e ∈ S, if e ∈ H.edges then (1 : ℕ) else 0 := by
      ext H
      have hfilt : H.edges ∩ S = S.filter (fun e ↦ e ∈ H.edges) := by
        ext e; simp [and_comm]
      rw [hfilt, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum S fun e _ ↦
      Measurable.ite (measurableSet_setOfPred.mpr (measurable_mem_edges e))
        measurable_const measurable_const
  refine ⟨hm_card.aemeasurable, ?_⟩
  let u : Set (Finset V) := {e : Finset V | e.card = r}
  have hcomp : (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S)) ∘ ofEdgeSet r V =
      Set.ncard ∘ (fun T : Set (Finset V) ↦ T ∩ (S : Set (Finset V))) := by
    ext T
    have hfin : (T ∩ (S : Set (Finset V))).Finite := (S.finite_toSet).inter_of_right T
    have heq : (hfin.toFinset : Set (Finset V)) =
        (((ofEdgeSet r V T).edges ∩ S : Finset (Finset V)) : Set (Finset V)) := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter,
        mem_ofEdgeSet_edges_iff]
      exact ⟨fun ⟨heT, heS⟩ ↦ ⟨⟨heT, hS e heS⟩, heS⟩, fun ⟨⟨heT, _⟩, heS⟩ ↦ ⟨heT, heS⟩⟩
    rw [Function.comp_apply, Function.comp_apply, ← Finset.coe_inj.mp heq,
      ← Set.ncard_coe_finset, hfin.coe_toFinset]
  have hinter_u : u ∩ (S : Set (Finset V)) = (S : Set (Finset V)) :=
    Set.inter_eq_right.mpr fun e he ↦ hS e he
  rw [binomialRandomMeasure_def, Measure.map_map hm_card (measurable_ofEdgeSet r V), hcomp,
    ← Measure.map_map (by fun_prop) (ProbabilityTheory.measurable_inter_const _),
    ProbabilityTheory.map_inter_setBernoulli u (S : Set (Finset V)) p, hinter_u]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [ProbabilityTheory.map_ncard_setBernoulli_singleton S.finite_toSet p k,
    ProbabilityTheory.binomial_singleton, Set.ncard_coe_finset]

/-- The total hyperedge count `H ↦ #H.edges` under `binomialRandomMeasure r V p` has exact
binomial distribution `Bin((Fintype.card V).choose r, p)`. -/
theorem hasLaw_card_edges_binomialRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : unitInterval) :
    ProbabilityTheory.HasLaw
      (fun H : UniformHypergraph r V ↦ #H.edges)
      (ProbabilityTheory.binomial ((Fintype.card V).choose r) p)
      (binomialRandomMeasure r V p) := by
  classical
  have hlaw := hasLaw_card_edges_inter_binomialRandomMeasure (r := r) (V := V) p
    (S := (complete r V).edges) (fun e he ↦ mem_edges_complete.mp he)
  have heq : (fun H : UniformHypergraph r V ↦ #(H.edges ∩ (complete r V).edges)) =
      fun H ↦ #H.edges := by
    ext H
    congr 1
    refine Finset.inter_eq_left.mpr fun e he ↦ ?_
    exact mem_edges_complete.mpr (H.edge_card e he)
  rwa [heq, card_edges_complete] at hlaw

/-- The expected number of hyperedges of `H` falling in `S` under `binomialRandomMeasure r V p`
equals `p * #S`. -/
theorem integral_card_edges_inter_binomialRandomMeasure [Fintype V] [DecidableEq V]
    (p : unitInterval) {S : Finset (Finset V)} (hS : ∀ e ∈ S, e.card = r) :
    ∫ H, (#(H.edges ∩ S) : ℝ) ∂(binomialRandomMeasure r V p) = (p : ℝ) * #S := by
  have hcast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, #S, p) Bin(#S, p) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial
    (hcast.fun_comp (hasLaw_card_edges_inter_binomialRandomMeasure p hS))

/-- The expected total number of hyperedges `∫ H, #H.edges` under `binomialRandomMeasure r V p`
equals `p * (Fintype.card V).choose r`. -/
theorem integral_card_edges_binomialRandomMeasure (r : ℕ) (V : Type*) [Fintype V]
    (p : unitInterval) :
    ∫ H, (#H.edges : ℝ) ∂(binomialRandomMeasure r V p) =
      (p : ℝ) * ((Fintype.card V).choose r : ℝ) := by
  have hcast : ProbabilityTheory.HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, (Fintype.card V).choose r, p) Bin((Fintype.card V).choose r, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  exact ProbabilityTheory.integral_of_hasLaw_binomial
    (hcast.fun_comp (hasLaw_card_edges_binomialRandomMeasure r V p))

end IndependenceAndCounts

end TauCeti.UniformHypergraph

/-! ### 5. Power-form multiplicative Chernoff inequalities -/

namespace ProbabilityTheory

open MeasureTheory Real Set
open scoped unitInterval

section PowerChernoff

private lemma exp_neg_mul_bennettRate_le_rpow {μ μ₀ t : ℝ} (hμ_pos : 0 < μ)
    (hμ₀ : μ ≤ μ₀) (ht : 0 < t) :
    Real.exp (-μ * bennettRate (t / μ - 1)) ≤ (Real.exp 1 * μ₀ / t) ^ t := by
  have h1d : 1 + (t / μ - 1) = t / μ := by ring
  have hdiv_pos : 0 < t / μ := div_pos ht hμ_pos
  have hexp_eq : -μ * bennettRate (t / μ - 1) = t * Real.log (Real.exp 1 * μ / t) - μ := by
    rw [bennettRate_def, h1d]
    have hmul : -μ * (t / μ * Real.log (t / μ) - (t / μ - 1)) =
        t * (1 - Real.log (t / μ)) - μ := by
      field_simp [hμ_pos.ne']
      ring
    have hlog1 : t * (1 - Real.log (t / μ)) - μ =
        t * (Real.log (Real.exp 1) - Real.log (t / μ)) - μ := by
      rw [Real.log_exp]
    have hinv : Real.exp 1 / (t / μ) = Real.exp 1 * μ / t := by
      field_simp [hμ_pos.ne', ht.ne']
    rw [hmul, hlog1, ← Real.log_div (Real.exp_pos 1).ne' hdiv_pos.ne', hinv]
  have hle1 : Real.exp (-μ * bennettRate (t / μ - 1)) ≤
      Real.exp (t * Real.log (Real.exp 1 * μ / t)) := by
    rw [hexp_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbase_pos : 0 < Real.exp 1 * μ / t := div_pos (mul_pos (Real.exp_pos 1) hμ_pos) ht
  have hrpow : Real.exp (t * Real.log (Real.exp 1 * μ / t)) = (Real.exp 1 * μ / t) ^ t := by
    rw [Real.rpow_def_of_pos hbase_pos, mul_comm]
  refine hle1.trans (hrpow.le.trans ?_)
  exact Real.rpow_le_rpow hbase_pos.le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ₀ (Real.exp_pos 1).le) ht.le) ht.le

/-- **Power-form multiplicative upper-tail Chernoff bound** for mutually independent `[0, 1]`-valued
random variables: if `∑ i ∈ s, μ[X i] ≤ μ₀ ≤ t` and `0 < t`, then
`μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ (exp 1 * μ₀ / t) ^ t`. -/
theorem iIndepFun.measureReal_sum_ge_le_rpow_of_sum_integral_le {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {μ₀ t : ℝ} (hμ₀ : ∑ i ∈ s, μ[X i] ≤ μ₀) (hμ₀t : μ₀ ≤ t) (ht : 0 < t) :
    μ.real {ω | t ≤ ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * μ₀ / t) ^ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm_nn : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hae_zero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 := by
      have hi_zero : ∀ i ∈ s, μ[X i] = 0 := by
        have hsum0 : ∑ i ∈ s, μ[X i] = 0 := hm0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)).mp hsum0
      have hi_ae : ∀ i ∈ s, X i =ᵐ[μ] 0 := fun i hi ↦ by
        have hint : Integrable (X i) μ := Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
        exact (integral_eq_zero_iff_of_nonneg_ae ((h01 i hi).mono fun _ hω ↦ hω.1) hint).mp
          (hi_zero i hi)
      filter_upwards [(Filter.eventually_all_finset s).mpr hi_ae] with ω hω
      exact Finset.sum_eq_zero fun i hi ↦ hω i hi
    have hnull : μ {ω | t ≤ ∑ i ∈ s, X i ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_zero)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le (hm_nn.trans hμ₀)) ht.le) t
  · set δ : ℝ := t / m - 1
    have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hm_pos).mpr (hμ₀.trans hμ₀t))
    have h1d : (1 + δ) * m = t := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hch := h_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate hX h01 hδ
    change μ.real {ω | (1 + δ) * m ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-m * bennettRate δ) at hch
    rw [h1d] at hch
    exact hch.trans (exp_neg_mul_bennettRate_le_rpow hm_pos hμ₀ ht)

/-- **Power-form multiplicative upper-tail Chernoff bound** (strict inequality) for mutually
independent `[0, 1]`-valued random variables: if `∑ i ∈ s, μ[X i] ≤ μ₀ ≤ t` and `0 < t`, then
`μ.real {ω | t < ∑ i ∈ s, X i ω} ≤ (exp 1 * μ₀ / t) ^ t`. -/
theorem iIndepFun.measureReal_sum_gt_le_rpow_of_sum_integral_le {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {μ₀ t : ℝ} (hμ₀ : ∑ i ∈ s, μ[X i] ≤ μ₀) (hμ₀t : μ₀ ≤ t) (ht : 0 < t) :
    μ.real {ω | t < ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * μ₀ / t) ^ t := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (h_indep.measureReal_sum_ge_le_rpow_of_sum_integral_le hX h01 hμ₀ hμ₀t ht)

/-- **Power-form multiplicative upper-tail Chernoff bound** for binomial random variables: if
`HasLaw X Bin(n, p) P` with `(p : ℝ) * n ≤ μ₀ ≤ t` and `0 < t`, then
`P.real {ω | t ≤ (X ω : ℝ)} ≤ (exp 1 * μ₀ / t) ^ t`. -/
theorem measureReal_ge_le_rpow_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) {μ₀ t : ℝ} (hμ₀ : (p : ℝ) * n ≤ μ₀) (hμ₀t : μ₀ ≤ t)
    (ht : 0 < t) :
    P.real {ω | t ≤ (X ω : ℝ)} ≤ (Real.exp 1 * μ₀ / t) ^ t := by
  set m : ℝ := (p : ℝ) * n
  have hm_nn : 0 ≤ m := mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg n)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hzero : Bin(n, p) = Measure.dirac 0 := by
      rcases mul_eq_zero.mp hm0.symm with hp0 | hn0
      · have hp : p = 0 := Subtype.ext hp0
        rw [hp]
        refine Measure.ext_of_singleton fun k ↦ ?_
        cases k with
        | zero => simp [binomial_singleton]
        | succ k => simp [binomial_singleton]
      · have hn : n = 0 := Nat.cast_eq_zero.mp hn0
        rw [hn, binomial_zero]
    have hlaw_dirac : HasLaw X (Measure.dirac 0) P := hzero ▸ hX
    have hmeas : MeasurableSet {k : ℕ | t ≤ (k : ℝ)} := .of_discrete
    have hnot : (0 : ℕ) ∉ {k : ℕ | t ≤ (k : ℝ)} := by
      simp [ht.not_ge]
    rw [hlaw_dirac.measureReal_eq hmeas, measureReal_def, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_notMem hnot]
    simp only [ENNReal.toReal_zero]
    exact Real.rpow_nonneg (div_nonneg (mul_nonneg (Real.exp_pos 1).le (hm_nn.trans hμ₀)) ht.le) t
  · set δ : ℝ := t / m - 1
    have hδ : 0 ≤ δ := sub_nonneg.mpr ((one_le_div hm_pos).mpr (hμ₀.trans hμ₀t))
    have h1d : (1 + δ) * m = t := by
      dsimp only [δ]
      field_simp [hm_pos.ne']
      ring
    have hch := measureReal_ge_one_add_mul_le_exp_bennettRate_of_hasLaw_binomial hX hδ
    change P.real {ω | (1 + δ) * m ≤ (X ω : ℝ)} ≤ Real.exp (-m * bennettRate δ) at hch
    rw [h1d] at hch
    exact hch.trans (exp_neg_mul_bennettRate_le_rpow hm_pos hμ₀ ht)

/-- **Power-form multiplicative upper-tail Chernoff bound** (strict inequality) for binomial
random variables: if `HasLaw X Bin(n, p) P` with `(p : ℝ) * n ≤ μ₀ ≤ t` and `0 < t`, then
`P.real {ω | t < (X ω : ℝ)} ≤ (exp 1 * μ₀ / t) ^ t`. -/
theorem measureReal_gt_le_rpow_of_hasLaw_binomial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) {μ₀ t : ℝ} (hμ₀ : (p : ℝ) * n ≤ μ₀) (hμ₀t : μ₀ ≤ t)
    (ht : 0 < t) :
    P.real {ω | t < (X ω : ℝ)} ≤ (Real.exp 1 * μ₀ / t) ^ t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
    (measureReal_ge_le_rpow_of_hasLaw_binomial hX hμ₀ hμ₀t ht)

end PowerChernoff

end ProbabilityTheory
