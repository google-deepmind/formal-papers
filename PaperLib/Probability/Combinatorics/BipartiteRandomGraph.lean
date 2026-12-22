module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Bipartite Binomial Random Graphs

This module constructs and develops the combinatorial probability theory of the bipartite binomial
random graph $G(A, B, p)$ on vertex parts `A` and `B` for arbitrary vertex types `A, B` and
cross-edge inclusion probability `p : unitInterval`:

1. **Definition, basic probability API, almost-sure bipartiteness, and part-swap symmetry**:
   pushforward `SimpleGraph.bipartiteRandom A B p` of
   `setBer((completeBipartiteGraph A B).edgeSet, p)` along `SimpleGraph.fromEdgeSet`, its
   probability measure instance, boundary Dirac laws at `p = 0` and `p = 1`, almost-sure
   containment in `completeBipartiteGraph A B` on countable vertex parts, and pushforward
   equivariance under swapping parts via `SimpleGraph.comap (Equiv.sumComm A B)`.
2. **Two-sided cross-edge cylinders, finite singleton masses, and empty crossings**:
   exact `ℝ≥0∞` and `ℝ` probabilities for two-sided finite cross-edge inclusion/avoidance
   cylinders under `bipartiteRandom A B p`, finite-part singleton masses, and exact probability
   `(1 - p) ^ (|X| * |Y|)` and exponential upper bound `exp (-p * |X| * |Y|)` for empty
   bipartite crossings between finite subsets `X ⊆ A` and `Y ⊆ B`.
3. **Disjoint-support event independence and multiplicative Chernoff bounds**:
   mutual independence of indicator random variables for events depending on pairwise disjoint
   finite sets of cross-edges
   (`SimpleGraph.iIndepFun_indicator_of_disjoint_edgeSupport_bipartiteRandom`), two-sided
   multiplicative Chernoff bounds for vertex degrees and common neighborhoods (codegrees) on both
   parts, and lower-tail multiplicative Chernoff bounds for unions of common neighborhoods.
4. **Concrete non-vacuity witness on `Fin 2 ⊕ Fin 2` at `p = 1 / 2`**:
   concrete verification of nontrivial vertex parts, almost-sure bipartiteness, positive bipartite
   and zero non-bipartite singleton masses, exact empty-crossing probability `1 / 16`, and positive
   common-neighborhood probability `1 / 4`.

## Main declarations

- `SimpleGraph.bipartiteRandom`, `SimpleGraph.bipartiteRandom_def`,
  `SimpleGraph.bipartiteRandom_apply`, `SimpleGraph.instIsProbabilityMeasureBipartiteRandom`,
  `SimpleGraph.bipartiteRandom_zero`, `SimpleGraph.bipartiteRandom_one`,
  `SimpleGraph.ae_le_completeBipartiteGraph_bipartiteRandom`,
  `SimpleGraph.bipartiteRandom_le_completeBipartiteGraph`,
  `SimpleGraph.bipartiteRandom_real_le_completeBipartiteGraph`,
  `SimpleGraph.map_comap_sumComm_bipartiteRandom`,
  `SimpleGraph.measurePreserving_comap_sumComm_bipartiteRandom`: bipartite random graph law,
  boundary Dirac laws, almost-sure bipartiteness, and part-swap symmetry.
- `SimpleGraph.bipartiteRandom_subset_inter_disjoint_finset`,
  `SimpleGraph.bipartiteRandom_real_subset_inter_disjoint_finset`,
  `SimpleGraph.bipartiteRandom_subset_edgeSet`, `SimpleGraph.bipartiteRandom_real_subset_edgeSet`,
  `SimpleGraph.bipartiteRandom_disjoint_edgeSet`,
  `SimpleGraph.bipartiteRandom_real_disjoint_edgeSet`,
  `SimpleGraph.bipartiteRandom_singleton_of_le`, `SimpleGraph.bipartiteRandom_singleton_of_not_le`,
  `SimpleGraph.bipartiteRandom_real_singleton_of_le`,
  `SimpleGraph.bipartiteRandom_real_singleton_of_not_le`,
  `SimpleGraph.bipartiteRandom_real_crossEdges_empty`,
  `SimpleGraph.bipartiteRandom_real_crossEdges_empty_le_exp`: two-sided cross-edge cylinders,
  finite singleton masses, and empty crossing probabilities.
- `SimpleGraph.measurableSet_of_edgeSupport_bipartiteRandom`,
  `SimpleGraph.measurable_indicator_of_edgeSupport_bipartiteRandom`,
  `SimpleGraph.iIndepSet_of_disjoint_edgeSupport_bipartiteRandom`,
  `SimpleGraph.iIndepFun_indicator_of_disjoint_edgeSupport_bipartiteRandom`,
  `SimpleGraph.bipartiteRandom_real_ncard_neighborSet_inl_le_mul`,
  `SimpleGraph.bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inl`,
  `SimpleGraph.bipartiteRandom_real_ncard_neighborSet_inr_le_mul`,
  `SimpleGraph.bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inr`,
  `SimpleGraph.bipartiteRandom_real_codegree_inl_le_mul`,
  `SimpleGraph.bipartiteRandom_real_one_add_mul_le_codegree_inl`,
  `SimpleGraph.bipartiteRandom_real_codegree_inr_le_mul`,
  `SimpleGraph.bipartiteRandom_real_one_add_mul_le_codegree_inr`,
  `SimpleGraph.bipartiteRandom_real_union_codegree_inl_le_mul`,
  `SimpleGraph.bipartiteRandom_real_union_codegree_inr_le_mul`: disjoint-edge-support indicator
  independence and multiplicative Chernoff tail bounds for degrees, codegrees, and unions of common
  neighborhoods.
- `SimpleGraph.exists_nontrivial_bipartiteRandom_witness`: concrete non-vacuity witness on
  `Fin 2 ⊕ Fin 2` at `p = 1 / 2`.

## References

* Xiao-Chuan Liu, Xu Yang, *Exact three-component covers in 2-coloured random bipartite graphs*,
  arXiv:2609.17567 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

private lemma countable_sym2 (V : Type*) [Countable V] : Countable (Sym2 V) :=
  Function.Surjective.countable (Quot.exists_rep (α := V × V) (r := Sym2.Rel V))

/-! ### 1. Definition, Basic Probability API, Support, and Part-Swap Symmetry -/

section DefinitionAndSymmetry

/-- The bipartite binomial random graph measure on `SimpleGraph (A ⊕ B)` with edge inclusion
probability `p : unitInterval`, defined as the pushforward of
`setBer((completeBipartiteGraph A B).edgeSet, p)` along `SimpleGraph.fromEdgeSet`. -/
noncomputable def bipartiteRandom (A B : Type*) (p : unitInterval) :
    Measure (SimpleGraph (A ⊕ B)) :=
  setBer((completeBipartiteGraph A B).edgeSet, p).map fromEdgeSet

/-- Definitional unfolding of `SimpleGraph.bipartiteRandom`. -/
theorem bipartiteRandom_def (A B : Type*) (p : unitInterval) :
    bipartiteRandom A B p = setBer((completeBipartiteGraph A B).edgeSet, p).map fromEdgeSet :=
  rfl

/-- Evaluation of `bipartiteRandom A B p` on a measurable graph event `S`. -/
theorem bipartiteRandom_apply {A B : Type*} (p : unitInterval)
    {S : Set (SimpleGraph (A ⊕ B))} (hS : MeasurableSet S) :
    bipartiteRandom A B p S =
      setBer((completeBipartiteGraph A B).edgeSet, p) (fromEdgeSet ⁻¹' S) :=
  Measure.map_apply measurable_fromEdgeSet hS

/-- `bipartiteRandom A B p` is a probability measure over any vertex part types `A` and `B`. -/
instance instIsProbabilityMeasureBipartiteRandom (A B : Type*) (p : unitInterval) :
    IsProbabilityMeasure (bipartiteRandom A B p) :=
  ⟨by rw [bipartiteRandom_def, Measure.map_apply measurable_fromEdgeSet .univ,
        Set.preimage_univ, measure_univ]⟩

/-- At `p = 0`, `bipartiteRandom A B 0` is the Dirac point mass at the edgeless graph `⊥`. -/
@[simp, grind =]
theorem bipartiteRandom_zero (A B : Type*) :
    bipartiteRandom A B 0 = Measure.dirac ⊥ := by
  rw [bipartiteRandom_def, setBernoulli_zero, Measure.map_dirac' measurable_fromEdgeSet,
    fromEdgeSet_empty]

/-- At `p = 1`, `bipartiteRandom A B 1` is the Dirac point mass at
`completeBipartiteGraph A B`. -/
@[simp, grind =]
theorem bipartiteRandom_one (A B : Type*) :
    bipartiteRandom A B 1 = Measure.dirac (completeBipartiteGraph A B) := by
  rw [bipartiteRandom_def, setBernoulli_one, Measure.map_dirac' measurable_fromEdgeSet,
    fromEdgeSet_edgeSet]

/-- On countable vertex parts `A` and `B`, a sample `G` from `bipartiteRandom A B p` is almost
surely a subgraph of `completeBipartiteGraph A B`. -/
theorem ae_le_completeBipartiteGraph_bipartiteRandom
    {A B : Type*} [Countable A] [Countable B] (p : unitInterval) :
    ∀ᵐ G ∂bipartiteRandom A B p, G ≤ completeBipartiteGraph A B := by
  have : Countable (Sym2 (A ⊕ B)) := countable_sym2 (A ⊕ B)
  rw [bipartiteRandom_def,
    ae_map_iff measurable_fromEdgeSet.aemeasurable (measurableSet_Iic (completeBipartiteGraph A B))]
  filter_upwards [setBernoulli_ae_subset (u := (completeBipartiteGraph A B).edgeSet) (p := p)]
    with S hS
  exact (fromEdgeSet_mono hS).trans_eq (fromEdgeSet_edgeSet _)

/-- On countable vertex parts `A` and `B`, `{G | G ≤ completeBipartiteGraph A B}` has measure `1`
under `bipartiteRandom A B p`. -/
theorem bipartiteRandom_le_completeBipartiteGraph
    {A B : Type*} [Countable A] [Countable B] (p : unitInterval) :
    bipartiteRandom A B p {G : SimpleGraph (A ⊕ B) | G ≤ completeBipartiteGraph A B} = 1 := by
  have hcompl :
      bipartiteRandom A B p {G : SimpleGraph (A ⊕ B) | G ≤ completeBipartiteGraph A B}ᶜ = 0 :=
    ae_iff.mp (ae_le_completeBipartiteGraph_bipartiteRandom p)
  have hadd := measure_add_measure_compl
    (show MeasurableSet {G : SimpleGraph (A ⊕ B) | G ≤ completeBipartiteGraph A B} from
      measurableSet_Iic (completeBipartiteGraph A B))
    (μ := bipartiteRandom A B p)
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

/-- On countable vertex parts `A` and `B`, `(bipartiteRandom A B p).real
{G | G ≤ completeBipartiteGraph A B} = 1`. -/
theorem bipartiteRandom_real_le_completeBipartiteGraph
    {A B : Type*} [Countable A] [Countable B] (p : unitInterval) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) | G ≤ completeBipartiteGraph A B} = 1 := by
  rw [measureReal_def, bipartiteRandom_le_completeBipartiteGraph p, ENNReal.toReal_one]

private lemma comap_fromEdgeSet_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (S : Set (Sym2 W)) :
    (fromEdgeSet S).comap f = fromEdgeSet (Sym2.map f ⁻¹' S) := by
  ext u v
  simp [fromEdgeSet_adj, hf.ne_iff]

/-- Swapping the two vertex parts via `SimpleGraph.comap (Equiv.sumComm A B)` pushes
`bipartiteRandom B A p` forward to `bipartiteRandom A B p`. -/
theorem map_comap_sumComm_bipartiteRandom {A B : Type*} (p : unitInterval) :
    (bipartiteRandom B A p).map (SimpleGraph.comap (Equiv.sumComm A B)) =
      bipartiteRandom A B p := by
  let f : A ⊕ B ≃ B ⊕ A := Equiv.sumComm A B
  rw [bipartiteRandom_def, bipartiteRandom_def,
    Measure.map_map (measurable_comap f) measurable_fromEdgeSet]
  have hcomp : SimpleGraph.comap f ∘ fromEdgeSet = fromEdgeSet ∘ Set.preimage (Sym2.map f) :=
    funext (comap_fromEdgeSet_of_injective f.injective)
  have hpre : Sym2.map f ⁻¹' (completeBipartiteGraph B A).edgeSet =
      (completeBipartiteGraph A B).edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    rcases u with a | b <;> rcases v with a' | b' <;> simp [f, or_comm]
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_preimage_set (Sym2.map f)),
    ProbabilityTheory.map_preimage_setBernoulli_of_injective (Sym2.map.injective f.injective), hpre]

/-- `SimpleGraph.comap (Equiv.sumComm A B)` is measure-preserving from `bipartiteRandom B A p` to
`bipartiteRandom A B p`. -/
theorem measurePreserving_comap_sumComm_bipartiteRandom {A B : Type*} (p : unitInterval) :
    MeasurePreserving (SimpleGraph.comap (Equiv.sumComm A B))
      (bipartiteRandom B A p) (bipartiteRandom A B p) :=
  ⟨measurable_comap (Equiv.sumComm A B), map_comap_sumComm_bipartiteRandom p⟩

end DefinitionAndSymmetry

/-! ### 2. Two-Sided Cross-Edge Cylinders, Singleton Masses, and Empty Crossings -/

section CylindersAndEmptyCrossings

private lemma measurableSet_subset_edgeSet {V : Type*} (E : Finset (Sym2 V)) :
    MeasurableSet {G : SimpleGraph V | (E : Set (Sym2 V)) ⊆ G.edgeSet} :=
  (ProbabilityTheory.measurableSet_subset_finset E).preimage measurable_edgeSet

private lemma measurableSet_disjoint_edgeSet {V : Type*} (E : Finset (Sym2 V)) :
    MeasurableSet {G : SimpleGraph V | Disjoint (E : Set (Sym2 V)) G.edgeSet} :=
  (ProbabilityTheory.measurableSet_disjoint_finset E).preimage measurable_edgeSet

private lemma not_isDiag_of_mem_completeBipartiteGraph_edgeSet {A B : Type*}
    {e : Sym2 (A ⊕ B)} (he : e ∈ (completeBipartiteGraph A B).edgeSet) : ¬ e.IsDiag :=
  (completeBipartiteGraph A B).not_isDiag_of_mem_edgeSet he

/-- Exact `ℝ≥0∞` two-sided finite cross-edge cylinder probability under `bipartiteRandom A B p`
over arbitrary vertex types `A` and `B`. -/
theorem bipartiteRandom_subset_inter_disjoint_finset {A B : Type*} (p : unitInterval)
    {E₁ E₂ : Finset (Sym2 (A ⊕ B))}
    (hE₁ : (E₁ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hE₂ : (E₂ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hdisj : Disjoint E₁ E₂) :
    bipartiteRandom A B p
        {G : SimpleGraph (A ⊕ B) |
          (E₁ : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet ∧
          Disjoint (E₂ : Set (Sym2 (A ⊕ B))) G.edgeSet} =
      (toNNReal p : ℝ≥0∞) ^ #E₁ * (toNNReal (σ p) : ℝ≥0∞) ^ #E₂ := by
  have hm : MeasurableSet
      {G : SimpleGraph (A ⊕ B) |
        (E₁ : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet ∧
        Disjoint (E₂ : Set (Sym2 (A ⊕ B))) G.edgeSet} :=
    (measurableSet_subset_edgeSet E₁).inter (measurableSet_disjoint_edgeSet E₂)
  have hpre :
      fromEdgeSet ⁻¹'
        {G : SimpleGraph (A ⊕ B) |
          (E₁ : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet ∧
          Disjoint (E₂ : Set (Sym2 (A ⊕ B))) G.edgeSet} =
      {S : Set (Sym2 (A ⊕ B)) |
        (E₁ : Set (Sym2 (A ⊕ B))) ⊆ S ∧ Disjoint (E₂ : Set (Sym2 (A ⊕ B))) S} := by
    ext S
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, edgeSet_fromEdgeSet, Set.subset_def,
      Set.mem_sdiff, Sym2.mem_diagSet, Set.disjoint_left, not_and, not_not]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ (h1 e he).1, fun e he heS ↦
      not_isDiag_of_mem_completeBipartiteGraph_edgeSet (hE₂ he) (h2 he heS)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦
        ⟨h1 e he, not_isDiag_of_mem_completeBipartiteGraph_edgeSet (hE₁ he)⟩,
        fun e he heS ↦ (h2 he heS).elim⟩⟩
  rw [bipartiteRandom_apply p hm, hpre,
    ProbabilityTheory.setBernoulli_subset_inter_disjoint_finset p hE₁ hE₂ hdisj]

/-- Exact real two-sided finite cross-edge cylinder probability under `bipartiteRandom A B p`
over arbitrary vertex types `A` and `B`. -/
theorem bipartiteRandom_real_subset_inter_disjoint_finset {A B : Type*} (p : unitInterval)
    {E₁ E₂ : Finset (Sym2 (A ⊕ B))}
    (hE₁ : (E₁ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hE₂ : (E₂ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hdisj : Disjoint E₁ E₂) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          (E₁ : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet ∧
          Disjoint (E₂ : Set (Sym2 (A ⊕ B))) G.edgeSet} =
      (p : ℝ) ^ #E₁ * (1 - (p : ℝ)) ^ #E₂ := by
  rw [measureReal_def, bipartiteRandom_subset_inter_disjoint_finset p hE₁ hE₂ hdisj]
  simp

/-- Exact `ℝ≥0∞` finite cross-edge inclusion probability under `bipartiteRandom A B p`. -/
@[simp]
theorem bipartiteRandom_subset_edgeSet {A B : Type*} (p : unitInterval)
    {E : Finset (Sym2 (A ⊕ B))}
    (hE : (E : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet) :
    bipartiteRandom A B p {G : SimpleGraph (A ⊕ B) | (E : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet} =
      (toNNReal p : ℝ≥0∞) ^ #E := by
  have hempty : ((∅ : Finset (Sym2 (A ⊕ B))) : Set (Sym2 (A ⊕ B))) ⊆
      (completeBipartiteGraph A B).edgeSet := by simp
  simpa using
    bipartiteRandom_subset_inter_disjoint_finset p hE hempty (Finset.disjoint_empty_right E)

/-- Exact real finite cross-edge inclusion probability under `bipartiteRandom A B p`. -/
@[simp]
theorem bipartiteRandom_real_subset_edgeSet {A B : Type*} (p : unitInterval)
    {E : Finset (Sym2 (A ⊕ B))}
    (hE : (E : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) | (E : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet} =
      (p : ℝ) ^ #E := by
  rw [measureReal_def, bipartiteRandom_subset_edgeSet p hE]
  simp

/-- Exact `ℝ≥0∞` finite cross-edge avoidance probability under `bipartiteRandom A B p`. -/
@[simp]
theorem bipartiteRandom_disjoint_edgeSet {A B : Type*} (p : unitInterval)
    {E : Finset (Sym2 (A ⊕ B))}
    (hE : (E : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet) :
    bipartiteRandom A B p
        {G : SimpleGraph (A ⊕ B) | Disjoint (E : Set (Sym2 (A ⊕ B))) G.edgeSet} =
      (toNNReal (σ p) : ℝ≥0∞) ^ #E := by
  have hempty : ((∅ : Finset (Sym2 (A ⊕ B))) : Set (Sym2 (A ⊕ B))) ⊆
      (completeBipartiteGraph A B).edgeSet := by simp
  simpa using
    bipartiteRandom_subset_inter_disjoint_finset p hempty hE (Finset.disjoint_empty_left E)

/-- Exact real finite cross-edge avoidance probability under `bipartiteRandom A B p`. -/
@[simp]
theorem bipartiteRandom_real_disjoint_edgeSet {A B : Type*} (p : unitInterval)
    {E : Finset (Sym2 (A ⊕ B))}
    (hE : (E : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) | Disjoint (E : Set (Sym2 (A ⊕ B))) G.edgeSet} =
      (1 - (p : ℝ)) ^ #E := by
  rw [measureReal_def, bipartiteRandom_disjoint_edgeSet p hE]
  simp

private def crossEdgeEmbedding (A B : Type*) : A × B ↪ Sym2 (A ⊕ B) where
  toFun xy := s(Sum.inl xy.1, Sum.inr xy.2)
  inj' xy₁ xy₂ h := by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1

private lemma mem_map_crossEdgeEmbedding_iff {A B : Type*} {X : Finset A} {Y : Finset B}
    {e : Sym2 (A ⊕ B)} :
    e ∈ (X ×ˢ Y).map (crossEdgeEmbedding A B) ↔
      ∃ x ∈ X, ∃ y ∈ Y, s(Sum.inl x, Sum.inr y) = e := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨⟨a, b⟩, hab, he⟩ ↦
    ⟨a, (Finset.mem_product.mp hab).1, b, (Finset.mem_product.mp hab).2, he⟩,
    fun ⟨a, ha, b, hb, he⟩ ↦ ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨ha, hb⟩, he⟩⟩

private lemma map_crossEdgeEmbedding_subset {A B : Type*} (X : Finset A) (Y : Finset B) :
    (((X ×ˢ Y).map (crossEdgeEmbedding A B) : Finset (Sym2 (A ⊕ B))) : Set (Sym2 (A ⊕ B))) ⊆
      (completeBipartiteGraph A B).edgeSet := by
  intro e he
  obtain ⟨x, _, y, _, rfl⟩ := mem_map_crossEdgeEmbedding_iff.mp (Finset.mem_coe.mp he)
  simp

private lemma completeBipartiteGraph_edgeSet_eq_coe {A B : Type*} [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).edgeSet =
      (((Finset.univ ×ˢ Finset.univ).map (crossEdgeEmbedding A B) :
        Finset (Sym2 (A ⊕ B))) : Set (Sym2 (A ⊕ B))) := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeSet, completeBipartiteGraph_adj, Finset.mem_coe,
    mem_map_crossEdgeEmbedding_iff, Finset.mem_univ, true_and]
  rcases u with a | b <;> rcases v with a' | b'
  · simp
  · exact iff_of_true (by simp) ⟨a, b', rfl⟩
  · exact iff_of_true (by simp) ⟨a', b, Sym2.eq_swap⟩
  · simp

/-- Singleton `ℝ≥0∞` point mass of `bipartiteRandom A B p` at a bipartite graph
`G₀ ≤ completeBipartiteGraph A B` on finite vertex parts `A` and `B`. -/
theorem bipartiteRandom_singleton_of_le {A B : Type*} [Fintype A] [Fintype B]
    (p : unitInterval) {G₀ : SimpleGraph (A ⊕ B)} (hG₀ : G₀ ≤ completeBipartiteGraph A B) :
    bipartiteRandom A B p {G₀} =
      (toNNReal p : ℝ≥0∞) ^ G₀.edgeSet.ncard *
        (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card A * Fintype.card B - G₀.edgeSet.ncard) := by
  classical
  let K : Finset (Sym2 (A ⊕ B)) := (Finset.univ ×ˢ Finset.univ).map (crossEdgeEmbedding A B)
  have hK_eq : (K : Set (Sym2 (A ⊕ B))) = (completeBipartiteGraph A B).edgeSet :=
    completeBipartiteGraph_edgeSet_eq_coe.symm
  let E₁ : Finset (Sym2 (A ⊕ B)) := G₀.edgeFinset
  let E₂ : Finset (Sym2 (A ⊕ B)) := K \ E₁
  have hE₁_sub : (E₁ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    simpa [E₁, coe_edgeFinset] using edgeSet_mono hG₀
  have hE₂_sub : (E₂ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    rw [← hK_eq]; exact Finset.coe_subset.mpr Finset.sdiff_subset
  have hae :
      ({G₀} : Set (SimpleGraph (A ⊕ B))) =ᵐ[bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) |
          (E₁ : Set (Sym2 (A ⊕ B))) ⊆ G.edgeSet ∧
          Disjoint (E₂ : Set (Sym2 (A ⊕ B))) G.edgeSet} := by
    filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
    simp only [Set.mem_singleton_iff, E₁, E₂, coe_edgeFinset, Finset.coe_sdiff, hK_eq,
      ← edgeSet_inj]
    refine ⟨fun h ↦ ⟨h.symm.le, h ▸ disjoint_sdiff_self_left⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    refine le_antisymm (fun e he ↦ ?_) h1
    by_contra he₀
    exact Set.disjoint_left.mp h2 ⟨edgeSet_mono hG he, he₀⟩ he
  have hcard₁ : #E₁ = G₀.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset E₁]
    simp [E₁, coe_edgeFinset]
  have hE₁_K : E₁ ⊆ K := by rw [← Finset.coe_subset, hK_eq]; exact hE₁_sub
  have hcard₂ : #E₂ = Fintype.card A * Fintype.card B - G₀.edgeSet.ncard := by
    rw [Finset.card_sdiff_of_subset hE₁_K, Finset.card_map, Finset.card_product,
      Finset.card_univ, Finset.card_univ, hcard₁]
  rw [measure_congr hae,
    bipartiteRandom_subset_inter_disjoint_finset p hE₁_sub hE₂_sub disjoint_sdiff_self_right,
    hcard₁, hcard₂]

/-- Singleton `ℝ≥0∞` point mass of `bipartiteRandom A B p` at a non-bipartite graph
`¬ G₀ ≤ completeBipartiteGraph A B` on countable vertex parts `A` and `B` is `0`. -/
theorem bipartiteRandom_singleton_of_not_le {A B : Type*} [Countable A] [Countable B]
    (p : unitInterval) {G₀ : SimpleGraph (A ⊕ B)} (hG₀ : ¬ G₀ ≤ completeBipartiteGraph A B) :
    bipartiteRandom A B p {G₀} = 0 :=
  measure_mono_null (Set.singleton_subset_iff.mpr hG₀)
    (ae_le_completeBipartiteGraph_bipartiteRandom p)

/-- Singleton real point mass of `bipartiteRandom A B p` at a bipartite graph
`G₀ ≤ completeBipartiteGraph A B` on finite vertex parts `A` and `B`. -/
theorem bipartiteRandom_real_singleton_of_le {A B : Type*} [Fintype A] [Fintype B]
    (p : unitInterval) {G₀ : SimpleGraph (A ⊕ B)} (hG₀ : G₀ ≤ completeBipartiteGraph A B) :
    (bipartiteRandom A B p).real {G₀} =
      (p : ℝ) ^ G₀.edgeSet.ncard *
        (1 - (p : ℝ)) ^ (Fintype.card A * Fintype.card B - G₀.edgeSet.ncard) := by
  rw [measureReal_def, bipartiteRandom_singleton_of_le p hG₀]
  simp

/-- Singleton real point mass of `bipartiteRandom A B p` at a non-bipartite graph
`¬ G₀ ≤ completeBipartiteGraph A B` on countable vertex parts `A` and `B` is `0`. -/
theorem bipartiteRandom_real_singleton_of_not_le {A B : Type*} [Countable A] [Countable B]
    (p : unitInterval) {G₀ : SimpleGraph (A ⊕ B)} (hG₀ : ¬ G₀ ≤ completeBipartiteGraph A B) :
    (bipartiteRandom A B p).real {G₀} = 0 := by
  rw [measureReal_def, bipartiteRandom_singleton_of_not_le p hG₀, ENNReal.toReal_zero]

/-- Exact probability that a sample from `bipartiteRandom A B p` has no cross-edges between
`X : Finset A` and `Y : Finset B`: `(1 - p) ^ (#X * #Y)`. -/
theorem bipartiteRandom_real_crossEdges_empty {A B : Type*} (p : unitInterval)
    (X : Finset A) (Y : Finset B) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) | ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj (Sum.inl x) (Sum.inr y)} =
      (1 - (p : ℝ)) ^ (#X * #Y) := by
  let E : Finset (Sym2 (A ⊕ B)) := (X ×ˢ Y).map (crossEdgeEmbedding A B)
  have heq :
      {G : SimpleGraph (A ⊕ B) | ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj (Sum.inl x) (Sum.inr y)} =
        {G : SimpleGraph (A ⊕ B) | Disjoint (E : Set (Sym2 (A ⊕ B))) G.edgeSet} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, E]
    refine ⟨fun h e he ↦ ?_, fun h x hx y hy ↦ ?_⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_map_crossEdgeEmbedding_iff.mp he
      exact h x hx y hy
    · exact h (mem_map_crossEdgeEmbedding_iff.mpr ⟨x, hx, y, hy, rfl⟩)
  rw [heq, bipartiteRandom_real_disjoint_edgeSet p (map_crossEdgeEmbedding_subset X Y)]
  simp

/-- Exponential upper bound on the probability that a sample from `bipartiteRandom A B p` has no
cross-edges between `X : Finset A` and `Y : Finset B`:
`≤ Real.exp (-(p : ℝ) * (#X * #Y : ℕ))`. -/
theorem bipartiteRandom_real_crossEdges_empty_le_exp {A B : Type*} (p : unitInterval)
    (X : Finset A) (Y : Finset B) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) | ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj (Sum.inl x) (Sum.inr y)} ≤
      Real.exp (-(p : ℝ) * (#X * #Y : ℕ)) := by
  rw [bipartiteRandom_real_crossEdges_empty p X Y]
  calc (1 - (p : ℝ)) ^ (#X * #Y)
      ≤ Real.exp (-(p : ℝ)) ^ (#X * #Y) :=
        pow_le_pow_left₀ (sub_nonneg.mpr p.property.2)
          (by linarith [Real.add_one_le_exp (-(p : ℝ))]) (#X * #Y)
    _ = Real.exp (-(p : ℝ) * (#X * #Y : ℕ)) := by
        rw [← Real.exp_natCast_mul, mul_comm]

end CylindersAndEmptyCrossings

/-! ### 3. Disjoint-Support Event Independence and Multiplicative Chernoff Bounds -/

section IndependenceAndChernoff

private def edgeCylinder {V : Type*} (E₁ E₂ : Finset (Sym2 V)) : Set (SimpleGraph V) :=
  {G : SimpleGraph V | (E₁ : Set (Sym2 V)) ⊆ G.edgeSet ∧ Disjoint (E₂ : Set (Sym2 V)) G.edgeSet}

private lemma measurableSet_edgeCylinder {V : Type*} (E₁ E₂ : Finset (Sym2 V)) :
    MeasurableSet (edgeCylinder E₁ E₂) :=
  (measurableSet_subset_edgeSet E₁).inter (measurableSet_disjoint_edgeSet E₂)

private lemma pairwiseDisjoint_edgeCylinder_sdiff {V : Type*} [DecidableEq V]
    (S : Finset (Sym2 V)) (F : Set (Finset (Sym2 V))) (hF : ∀ T ∈ F, T ⊆ S) :
    F.PairwiseDisjoint (fun T ↦ edgeCylinder T (S \ T)) := by
  intro T₁ hT₁ T₂ hT₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro G h1 h2
  apply hne
  ext e
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · by_contra he₂
    exact Set.disjoint_left.mp h2.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hF T₁ hT₁ he, he₂⟩))
      (h1.1 he)
  · by_contra he₁
    exact Set.disjoint_left.mp h1.2 (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hF T₂ hT₂ he, he₁⟩))
      (h2.1 he)

private lemma event_eq_biUnion_edgeCylinder {A B : Type*} [DecidableEq (A ⊕ B)]
    (S : Finset (Sym2 (A ⊕ B)))
    (hS : (S : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (Q : SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ G₁ G₂ : SimpleGraph (A ⊕ B),
      (∀ e ∈ S, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q G₁ ↔ Q G₂))
    [DecidablePred (fun T : Finset (Sym2 (A ⊕ B)) ↦ Q (fromEdgeSet (T : Set (Sym2 (A ⊕ B)))))] :
    {G : SimpleGraph (A ⊕ B) | Q G} =
      ⋃ T ∈ S.powerset.filter
        (fun T : Finset (Sym2 (A ⊕ B)) ↦ Q (fromEdgeSet (T : Set (Sym2 (A ⊕ B))))),
        edgeCylinder T (S \ T) := by
  classical
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, edgeCylinder, Set.subset_def,
    Finset.mem_coe, Set.disjoint_left]
  refine ⟨fun hQG ↦ ?_, fun ⟨T, hT, hsub, hdisj⟩ ↦ ?_⟩
  · refine ⟨S.filter (· ∈ G.edgeSet), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.filter_subset _ _), ?_⟩, fun e he ↦ (Finset.mem_filter.mp he).2,
      fun e he heG ↦ (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp he).1, heG⟩)⟩
    refine (hQ (fromEdgeSet ((S.filter (· ∈ G.edgeSet) : Finset _) : Set _)) G fun e heS ↦ ?_).mpr
      hQG
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Finset.mem_filter, Sym2.mem_diagSet]
    exact ⟨fun ⟨⟨_, heG⟩, _⟩ ↦ heG,
      fun heG ↦ ⟨⟨heS, heG⟩, not_isDiag_of_mem_completeBipartiteGraph_edgeSet (hS heS)⟩⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at hT
    refine (hQ G (fromEdgeSet (T : Set _)) fun e heS ↦ ?_).mpr hT.2
    rw [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
    refine ⟨fun heG ↦ ⟨?_, not_isDiag_of_mem_completeBipartiteGraph_edgeSet (hS heS)⟩,
      fun ⟨heT, _⟩ ↦ hsub e heT⟩
    by_contra heT
    exact hdisj (Finset.mem_sdiff.mpr ⟨heS, heT⟩) heG

/-- Any graph predicate `Q` depending only on the edges of `G` inside a finite subset `S` of
`(completeBipartiteGraph A B).edgeSet` defines a measurable event `{G | Q G}`. -/
theorem measurableSet_of_edgeSupport_bipartiteRandom
    {A B : Type*} (S : Finset (Sym2 (A ⊕ B)))
    (hS : (S : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (Q : SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ G₁ G₂ : SimpleGraph (A ⊕ B),
      (∀ e ∈ S, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q G₁ ↔ Q G₂)) :
    MeasurableSet {G : SimpleGraph (A ⊕ B) | Q G} := by
  classical
  rw [event_eq_biUnion_edgeCylinder S hS Q hQ]
  exact Finset.measurableSet_biUnion _ fun T _ ↦ measurableSet_edgeCylinder T (S \ T)

/-- Any `{0, 1}`-valued indicator of a graph predicate depending only on a finite subset `S` of
`(completeBipartiteGraph A B).edgeSet` is measurable. -/
theorem measurable_indicator_of_edgeSupport_bipartiteRandom
    {A B : Type*} (S : Finset (Sym2 (A ⊕ B)))
    (hS : (S : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (Q : SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ G₁ G₂ : SimpleGraph (A ⊕ B),
      (∀ e ∈ S, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q G₁ ↔ Q G₂)) :
    Measurable ({G : SimpleGraph (A ⊕ B) | Q G}.indicator (fun _ ↦ (1 : ℝ))) :=
  measurable_const.indicator (measurableSet_of_edgeSupport_bipartiteRandom S hS Q hQ)

/-- Events `(Q i)` depending on pairwise disjoint finite subsets `S i` of
`(completeBipartiteGraph A B).edgeSet` form an independent family of sets under
`bipartiteRandom A B p`. -/
theorem iIndepSet_of_disjoint_edgeSupport_bipartiteRandom
    {A B ι : Type*} (p : unitInterval) (S : ι → Finset (Sym2 (A ⊕ B)))
    (hS_sub : ∀ i, (S i : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (Q : ι → SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ i (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ S i, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q i G₁ ↔ Q i G₂)) :
    iIndepSet (fun i ↦ {G : SimpleGraph (A ⊕ B) | Q i G}) (bipartiteRandom A B p) := by
  classical
  rw [iIndepSet_iff_meas_biInter
    (fun i ↦ measurableSet_of_edgeSupport_bipartiteRandom (S i) (hS_sub i) (Q i) (hQ i))]
  intro J
  let F : ι → Finset (Finset (Sym2 (A ⊕ B))) :=
    fun i ↦ (S i).powerset.filter
      (fun T : Finset (Sym2 (A ⊕ B)) ↦ Q i (fromEdgeSet (T : Set (Sym2 (A ⊕ B)))))
  have hF_sub : ∀ i, ∀ T ∈ F i, T ⊆ S i :=
    fun i T hT ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hE_eq : ∀ i, {G : SimpleGraph (A ⊕ B) | Q i G} =
      ⋃ T ∈ F i, edgeCylinder T (S i \ T) :=
    fun i ↦ event_eq_biUnion_edgeCylinder (S i) (hS_sub i) (Q i) (hQ i)
  have hmeas_single : ∀ i, bipartiteRandom A B p {G : SimpleGraph (A ⊕ B) | Q i G} =
      ∑ T ∈ F i, bipartiteRandom A B p (edgeCylinder T (S i \ T)) := fun i ↦ by
    rw [hE_eq i, measure_biUnion_finset
      (pairwiseDisjoint_edgeCylinder_sdiff (S i) (F i : Set _) (hF_sub i))
      (fun T _ ↦ measurableSet_edgeCylinder T (S i \ T))]
  let FPi : Finset ((i : J) → Finset (Sym2 (A ⊕ B))) := Fintype.piFinset (fun i : J ↦ F i.val)
  have hinter_eq :
      (⋂ i ∈ J, {G : SimpleGraph (A ⊕ B) | Q i G}) =
        ⋃ f ∈ FPi, ⋂ i : J, edgeCylinder (f i) (S i.val \ f i) := by
    ext G
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop, FPi]
    refine ⟨fun hG ↦ ?_, fun ⟨f, hf, hG⟩ i hi ↦ ?_⟩
    · have hex : ∀ i : J, ∃ T ∈ F i.val, G ∈ edgeCylinder T (S i.val \ T) := fun i ↦ by
        have hGi : G ∈ {G' : SimpleGraph (A ⊕ B) | Q i.val G'} := hG i.val i.property
        rw [hE_eq i.val] at hGi
        simp only [Set.mem_iUnion, exists_prop] at hGi
        exact hGi
      choose f hf1 hf2 using hex
      exact ⟨f, Fintype.mem_piFinset.mpr hf1, hf2⟩
    · rw [hE_eq i]
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨f ⟨i, hi⟩, Fintype.mem_piFinset.mp hf ⟨i, hi⟩, hG ⟨i, hi⟩⟩
  have hdisj_FPi : (FPi : Set ((i : J) → Finset (Sym2 (A ⊕ B)))).PairwiseDisjoint
      (fun f ↦ ⋂ i : J, edgeCylinder (f i) (S i.val \ f i)) := by
    intro f₁ hf₁ f₂ hf₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro G h1 h2
    apply hne
    apply funext
    intro i
    have hdisj_i := pairwiseDisjoint_edgeCylinder_sdiff (S i.val) (F i.val : Set _) (hF_sub i.val)
      (Fintype.mem_piFinset.mp hf₁ i) (Fintype.mem_piFinset.mp hf₂ i)
    by_contra hne_i
    exact Set.disjoint_left.mp (hdisj_i hne_i) (Set.mem_iInter.mp h1 i) (Set.mem_iInter.mp h2 i)
  have hmeas_inter : ∀ f ∈ FPi,
      bipartiteRandom A B p (⋂ i : J, edgeCylinder (f i) (S i.val \ f i)) =
        ∏ i : J, bipartiteRandom A B p (edgeCylinder (f i) (S i.val \ f i)) := by
    intro f hf
    have hf_sub : ∀ i : J, f i ⊆ S i.val :=
        fun i ↦ hF_sub i.val (f i) (Fintype.mem_piFinset.mp hf i)
    let U₁ : Finset (Sym2 (A ⊕ B)) := Finset.univ.biUnion f
    let U₂ : Finset (Sym2 (A ⊕ B)) := Finset.univ.biUnion (fun i : J ↦ S i.val \ f i)
    have hcyl_eq : (⋂ i : J, edgeCylinder (f i) (S i.val \ f i)) = edgeCylinder U₁ U₂ := by
      ext G
      simp only [Set.mem_iInter, edgeCylinder, Set.mem_ofPred_eq, Finset.coe_biUnion,
        Finset.coe_univ, Set.biUnion_univ, Set.iUnion_subset_iff, Set.disjoint_iUnion_left,
        forall_and, U₁, U₂]
    have hU₁_sub : (U₁ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
      exact hS_sub i.val (hf_sub i hi)
    have hU₂_sub : (U₂ : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
      intro e he
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
      exact hS_sub i.val (Finset.sdiff_subset hi)
    have hU_disj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_biUnion_left]
      intro i _
      rw [Finset.disjoint_biUnion_right]
      intro j _
      rcases eq_or_ne i j with rfl | hij
      · exact disjoint_sdiff_self_right
      · exact Disjoint.mono (hf_sub i) Finset.sdiff_subset (hS_disj (Subtype.coe_ne_coe.mpr hij))
    have hcard₁ : #U₁ = ∑ i : J, #(f i) :=
      Finset.card_biUnion fun i _ j _ hij ↦
        Disjoint.mono (hf_sub i) (hf_sub j) (hS_disj (Subtype.coe_ne_coe.mpr hij))
    have hcard₂ : #U₂ = ∑ i : J, #(S i.val \ f i) :=
      Finset.card_biUnion fun i _ j _ hij ↦
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
          (hS_disj (Subtype.coe_ne_coe.mpr hij))
    rw [hcyl_eq]
    dsimp only [edgeCylinder]
    rw [bipartiteRandom_subset_inter_disjoint_finset p hU₁_sub hU₂_sub hU_disj,
      hcard₁, hcard₂, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (bipartiteRandom_subset_inter_disjoint_finset p
      ((Finset.coe_subset.mpr (hf_sub i)).trans (hS_sub i.val))
      ((Finset.coe_subset.mpr Finset.sdiff_subset).trans (hS_sub i.val))
      disjoint_sdiff_self_right).symm
  rw [hinter_eq, measure_biUnion_finset hdisj_FPi
    (fun f _ ↦ MeasurableSet.iInter fun i ↦ measurableSet_edgeCylinder (f i) (S i.val \ f i)),
    Finset.sum_congr rfl hmeas_inter]
  dsimp only [FPi]
  rw [← Finset.prod_univ_sum (t := fun i : J ↦ F i.val)
    (f := fun (i : J) (T : Finset (Sym2 (A ⊕ B))) ↦
      bipartiteRandom A B p (edgeCylinder T (S i.val \ T))),
    Finset.prod_coe_sort J
      (fun i ↦ ∑ T ∈ F i, bipartiteRandom A B p (edgeCylinder T (S i \ T)))]
  exact Finset.prod_congr rfl fun i _ ↦ (hmeas_single i).symm

/-- Indicators of events `(Q i)` depending on pairwise disjoint finite subsets `S i` of
`(completeBipartiteGraph A B).edgeSet` are mutually independent (`iIndepFun`) under
`bipartiteRandom A B p`. -/
theorem iIndepFun_indicator_of_disjoint_edgeSupport_bipartiteRandom
    {A B ι : Type*} (p : unitInterval) (S : ι → Finset (Sym2 (A ⊕ B)))
    (hS_sub : ∀ i, (S i : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (Q : ι → SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ i (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ S i, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q i G₁ ↔ Q i G₂)) :
    iIndepFun (fun i ↦ {G : SimpleGraph (A ⊕ B) | Q i G}.indicator (fun _ ↦ (1 : ℝ)))
      (bipartiteRandom A B p) :=
  (iIndepSet_of_disjoint_edgeSupport_bipartiteRandom p S hS_sub hS_disj Q hQ).iIndepFun_indicator

private lemma bipartiteRandom_real_sum_indicator_chernoff_aux
    {A B ι : Type*} (p : unitInterval) (S : ι → Finset (Sym2 (A ⊕ B)))
    (hS_sub : ∀ i, (S i : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet)
    (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (Q : ι → SimpleGraph (A ⊕ B) → Prop)
    (hQ : ∀ i (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ S i, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q i G₁ ↔ Q i G₂))
    (s : Finset ι) {q : ℝ}
    (hq : ∀ i ∈ s, (bipartiteRandom A B p).real {G : SimpleGraph (A ⊕ B) | Q i G} = q) :
    (∀ {δ : ℝ}, 0 ≤ δ →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            ∑ i ∈ s, {G' : SimpleGraph (A ⊕ B) | Q i G'}.indicator (fun _ ↦ (1 : ℝ)) G ≤
              (1 - δ) * (#s * q)} ≤
        Real.exp (-(#s * q) * δ ^ 2 / 2)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            (1 + δ) * (#s * q) ≤
              ∑ i ∈ s, {G' : SimpleGraph (A ⊕ B) | Q i G'}.indicator (fun _ ↦ (1 : ℝ)) G} ≤
        Real.exp (-(#s * q) * δ ^ 2 / 3)) := by
  let X : ι → SimpleGraph (A ⊕ B) → ℝ :=
    fun i ↦ {G : SimpleGraph (A ⊕ B) | Q i G}.indicator (fun _ ↦ (1 : ℝ))
  have hind := iIndepFun_indicator_of_disjoint_edgeSupport_bipartiteRandom p S hS_sub hS_disj Q hQ
  have hmeas : ∀ i ∈ s, AEMeasurable (X i) (bipartiteRandom A B p) :=
    fun i _ ↦ (measurable_indicator_of_edgeSupport_bipartiteRandom
      (S i) (hS_sub i) (Q i) (hQ i)).aemeasurable
  have h01 : ∀ i ∈ s, ∀ᵐ G ∂bipartiteRandom A B p, X i G ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ Filter.Eventually.of_forall fun G ↦ by
      by_cases hG : Q i G <;> simp [X, hG]
  have hsum_int : ∑ i ∈ s, (bipartiteRandom A B p)[X i] = #s * q := by
    have hterm : ∀ i ∈ s, (bipartiteRandom A B p)[X i] = q := fun i hi ↦ by
      change ∫ G, {G' : SimpleGraph (A ⊕ B) | Q i G'}.indicator (1 : SimpleGraph (A ⊕ B) → ℝ) G
        ∂bipartiteRandom A B p = q
      rw [integral_indicator_one
        (measurableSet_of_edgeSupport_bipartiteRandom (S i) (hS_sub i) (Q i) (hQ i)), hq i hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  refine ⟨fun {δ} hδ ↦ ?_, fun {δ} hδ0 hδ1 ↦ ?_⟩
  · have hbound := hind.measureReal_sum_le_one_sub_mul_le_exp hmeas h01 hδ
    rwa [hsum_int] at hbound
  · have hbound := hind.measureReal_sum_ge_one_add_mul_le_exp_div_three hmeas h01 hδ0 hδ1
    rwa [hsum_int] at hbound

private lemma ncard_image_inr_eq_sum_indicator {A B : Type*} [Fintype B]
    (P : B → SimpleGraph (A ⊕ B) → Prop) (G : SimpleGraph (A ⊕ B)) :
    ((Sum.inr '' {b : B | P b G} : Set (A ⊕ B)).ncard : ℝ) =
      ∑ b : B, {G' : SimpleGraph (A ⊕ B) | P b G'}.indicator (fun _ ↦ (1 : ℝ)) G := by
  classical
  rw [Set.ncard_image_of_injective _ Sum.inr_injective]
  have heq : {b : B | P b G} = ((Finset.univ.filter (fun b ↦ P b G) : Finset B) : Set B) := by
    ext b; simp
  rw [heq, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : P b G <;> simp [hb]

private lemma ncard_image_inl_eq_sum_indicator {A B : Type*} [Fintype A]
    (P : A → SimpleGraph (A ⊕ B) → Prop) (G : SimpleGraph (A ⊕ B)) :
    ((Sum.inl '' {a : A | P a G} : Set (A ⊕ B)).ncard : ℝ) =
      ∑ a : A, {G' : SimpleGraph (A ⊕ B) | P a G'}.indicator (fun _ ↦ (1 : ℝ)) G := by
  classical
  rw [Set.ncard_image_of_injective _ Sum.inl_injective]
  have heq : {a : A | P a G} = ((Finset.univ.filter (fun a ↦ P a G) : Finset A) : Set A) := by
    ext a; simp
  rw [heq, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : P a G <;> simp [ha]

private lemma comap_sumComm_le_completeBipartiteGraph {A B : Type*}
    {G : SimpleGraph (B ⊕ A)} (hG : G ≤ completeBipartiteGraph B A) :
    G.comap (Equiv.sumComm A B) ≤ completeBipartiteGraph A B := by
  intro u v huv
  have hK := hG huv
  rcases u with a | b <;> rcases v with a' | b' <;> simp at hK ⊢

private lemma neighborSet_comap_equiv {V W : Type*} (φ : V ≃ W) (G : SimpleGraph W) (v : V) :
    (G.comap φ).neighborSet v = φ.symm '' G.neighborSet (φ v) := by
  ext w
  simp only [mem_neighborSet, comap_adj, Set.mem_image]
  exact ⟨fun h ↦ ⟨φ w, h, φ.symm_apply_apply w⟩, fun ⟨u, hu, hwu⟩ ↦ hwu ▸ by simpa using hu⟩

private lemma bipartiteRandom_real_pred_of_comap_sumComm
    {A B : Type*} [Countable A] [Countable B] (p : unitInterval)
    {F₁ : SimpleGraph (A ⊕ B) → ℝ} {F₂ : SimpleGraph (B ⊕ A) → ℝ}
    {M : SimpleGraph (A ⊕ B) → ℝ} (hM : Measurable M)
    (h1 : ∀ G : SimpleGraph (A ⊕ B), G ≤ completeBipartiteGraph A B → F₁ G = M G)
    (h2 : ∀ G' : SimpleGraph (B ⊕ A), F₁ (G'.comap (Equiv.sumComm A B)) = F₂ G')
    {P : ℝ → Prop} (hP : MeasurableSet {x : ℝ | P x}) :
    (bipartiteRandom A B p).real {G : SimpleGraph (A ⊕ B) | P (F₁ G)} =
      (bipartiteRandom B A p).real {G' : SimpleGraph (B ⊕ A) | P (F₂ G')} := by
  have hae1 :
      {G : SimpleGraph (A ⊕ B) | P (F₁ G)} =ᵐ[bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) | P (M G)} := by
    filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
    simp only [h1 G hG]
  have hae2 :
      (SimpleGraph.comap (Equiv.sumComm A B) ⁻¹' {G : SimpleGraph (A ⊕ B) | P (M G)}) =ᵐ[
        bipartiteRandom B A p]
        {G' : SimpleGraph (B ⊕ A) | P (F₂ G')} := by
    filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := B) (B := A) p] with G' hG'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ← h1 _ (comap_sumComm_le_completeBipartiteGraph hG'), h2 G']
  have hpreM : MeasurableSet {G : SimpleGraph (A ⊕ B) | P (M G)} := hP.preimage hM
  rw [measureReal_congr hae1, ← map_comap_sumComm_bipartiteRandom (A := A) (B := B) p,
    map_measureReal_apply (measurable_comap (Equiv.sumComm A B)) hpreM,
    measureReal_congr hae2]

private lemma neighborSet_inl_eq_image_inr {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (a : A) :
    G.neighborSet (Sum.inl a) = Sum.inr '' {b : B | G.Adj (Sum.inl a) (Sum.inr b)} := by
  ext v
  simp only [mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hadj ↦ ?_, fun ⟨b, hb, hbv⟩ ↦ hbv ▸ hb⟩
  have hK := hG hadj
  rcases v with a' | b
  · simp at hK
  · exact ⟨b, hadj, rfl⟩

private lemma neighborSet_inr_eq_image_inl {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (b : B) :
    G.neighborSet (Sum.inr b) = Sum.inl '' {a : A | G.Adj (Sum.inl a) (Sum.inr b)} := by
  ext v
  simp only [mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hadj ↦ ?_, fun ⟨a, ha, hav⟩ ↦ hav ▸ ha.symm⟩
  have hK := hG hadj
  rcases v with a | b'
  · exact ⟨a, hadj.symm, rfl⟩
  · simp at hK

private lemma neighborSet_inr_measurable_sum_indicator {A B : Type*} [Fintype A] (b : B) :
    Measurable (fun G : SimpleGraph (A ⊕ B) ↦
      ∑ a : A, {G' : SimpleGraph (A ⊕ B) | G'.Adj (Sum.inl a) (Sum.inr b)}.indicator
        (fun _ ↦ (1 : ℝ)) G) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    measurable_indicator_of_edgeSupport_bipartiteRandom {s(Sum.inl a, Sum.inr b)} (by simp)
      (fun G ↦ G.Adj (Sum.inl a) (Sum.inr b))
      (fun G₁ G₂ h ↦ by simpa using h s(Sum.inl a, Sum.inr b) (by simp))

private lemma neighborSet_inl_chernoff_aux {A B : Type*} [Countable A] [Fintype B]
    (p : unitInterval) (a : A) :
    (∀ {δ : ℝ}, 0 ≤ δ →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            ((G.neighborSet (Sum.inl a)).ncard : ℝ) ≤
              (1 - δ) * (Fintype.card B * (p : ℝ))} ≤
        Real.exp (-(Fintype.card B * (p : ℝ)) * δ ^ 2 / 2)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            (1 + δ) * (Fintype.card B * (p : ℝ)) ≤
              ((G.neighborSet (Sum.inl a)).ncard : ℝ)} ≤
        Real.exp (-(Fintype.card B * (p : ℝ)) * δ ^ 2 / 3)) := by
  let S : B → Finset (Sym2 (A ⊕ B)) := fun b ↦ {s(Sum.inl a, Sum.inr b)}
  let Q : B → SimpleGraph (A ⊕ B) → Prop := fun b G ↦ G.Adj (Sum.inl a) (Sum.inr b)
  have hS_sub : ∀ b, (S b : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    intro b; simp [S]
  have hS_disj : Pairwise fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂) := by
    intro b₁ b₂ hne; simp [S, hne]
  have hQ : ∀ b (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ S b, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q b G₁ ↔ Q b G₂) := by
    intro b G₁ G₂ h; simpa [Q, S] using h s(Sum.inl a, Sum.inr b) (Finset.mem_singleton_self _)
  have hq : ∀ b ∈ (Finset.univ : Finset B),
      (bipartiteRandom A B p).real {G : SimpleGraph (A ⊕ B) | Q b G} = (p : ℝ) := by
    intro b _
    have heq : {G : SimpleGraph (A ⊕ B) | Q b G} =
        {G : SimpleGraph (A ⊕ B) | ((S b : Finset (Sym2 (A ⊕ B))) : Set _) ⊆ G.edgeSet} := by
      ext G; simp [Q, S]
    rw [heq, bipartiteRandom_real_subset_edgeSet p (hS_sub b)]
    simp [S]
  have haux := bipartiteRandom_real_sum_indicator_chernoff_aux
    p S hS_sub hS_disj Q hQ Finset.univ hq
  refine ⟨fun {δ} hδ ↦ ?_, fun {δ} hδ0 hδ1 ↦ ?_⟩
  · have hae :
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inl a)).ncard : ℝ) ≤ (1 - δ) * (Fintype.card B * (p : ℝ))} =ᵐ[
            bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) |
          ∑ b : B, {G' : SimpleGraph (A ⊕ B) | Q b G'}.indicator (fun _ ↦ (1 : ℝ)) G ≤
            (1 - δ) * ((Finset.univ : Finset B).card * (p : ℝ))} := by
      filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
      simp only [Finset.card_univ]
      rw [neighborSet_inl_eq_image_inr hG a, ncard_image_inr_eq_sum_indicator Q G]
    rw [measureReal_congr hae]
    simpa only [Finset.card_univ] using haux.1 hδ
  · have hae :
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card B * (p : ℝ)) ≤ ((G.neighborSet (Sum.inl a)).ncard : ℝ)} =ᵐ[
            bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * ((Finset.univ : Finset B).card * (p : ℝ)) ≤
            ∑ b : B, {G' : SimpleGraph (A ⊕ B) | Q b G'}.indicator (fun _ ↦ (1 : ℝ)) G} := by
      filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
      simp only [Finset.card_univ]
      rw [neighborSet_inl_eq_image_inr hG a, ncard_image_inr_eq_sum_indicator Q G]
    rw [measureReal_congr hae]
    simpa only [Finset.card_univ] using haux.2 hδ0 hδ1

/-- **Lower-tail multiplicative Chernoff bound for left-part vertex degree**: for `[Countable A]`,
`[Fintype B]`, `a : A`, and `0 ≤ δ`,
`(bipartiteRandom A B p).real {G | ((G.neighborSet (Sum.inl a)).ncard : ℝ) ≤ (1 - δ) * (|B| * p)} ≤
  Real.exp (-(|B| * p) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_ncard_neighborSet_inl_le_mul
    {A B : Type*} [Countable A] [Fintype B] (p : unitInterval) (a : A)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inl a)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card B * (p : ℝ))} ≤
      Real.exp (-(Fintype.card B * (p : ℝ)) * δ ^ 2 / 2) :=
  (neighborSet_inl_chernoff_aux p a).1 hδ

/-- **Upper-tail multiplicative Chernoff bound for left-part vertex degree**: for `[Countable A]`,
`[Fintype B]`, `a : A`, and `0 ≤ δ ≤ 1`,
`(bipartiteRandom A B p).real {G | (1 + δ) * (|B| * p) ≤ ((G.neighborSet (Sum.inl a)).ncard : ℝ)} ≤
  Real.exp (-(|B| * p) * δ ^ 2 / 3)`. -/
theorem bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inl
    {A B : Type*} [Countable A] [Fintype B] (p : unitInterval) (a : A)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card B * (p : ℝ)) ≤
            ((G.neighborSet (Sum.inl a)).ncard : ℝ)} ≤
      Real.exp (-(Fintype.card B * (p : ℝ)) * δ ^ 2 / 3) :=
  (neighborSet_inl_chernoff_aux p a).2 hδ0 hδ1

/-- **Lower-tail multiplicative Chernoff bound for right-part vertex degree**: for `[Fintype A]`,
`[Countable B]`, `b : B`, and `0 ≤ δ`,
`(bipartiteRandom A B p).real {G | ((G.neighborSet (Sum.inr b)).ncard : ℝ) ≤ (1 - δ) * (|A| * p)} ≤
  Real.exp (-(|A| * p) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_ncard_neighborSet_inr_le_mul
    {A B : Type*} [Fintype A] [Countable B] (p : unitInterval) (b : B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inr b)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card A * (p : ℝ))} ≤
      Real.exp (-(Fintype.card A * (p : ℝ)) * δ ^ 2 / 2) := by
  rw [bipartiteRandom_real_pred_of_comap_sumComm p (neighborSet_inr_measurable_sum_indicator b)
    (fun G hG ↦ by
      rw [neighborSet_inr_eq_image_inl hG b,
        ncard_image_inl_eq_sum_indicator (fun a G' ↦ G'.Adj (Sum.inl a) (Sum.inr b)) G])
    (fun G' ↦ by
      rw [neighborSet_comap_equiv (Equiv.sumComm A B) G' (Sum.inr b),
        Set.ncard_image_of_injective _ (Equiv.sumComm A B).symm.injective])
    _root_.measurableSet_Iic]
  exact bipartiteRandom_real_ncard_neighborSet_inl_le_mul p b hδ

/-- **Upper-tail multiplicative Chernoff bound for right-part vertex degree**: for `[Fintype A]`,
`[Countable B]`, `b : B`, and `0 ≤ δ ≤ 1`,
`(bipartiteRandom A B p).real {G | (1 + δ) * (|A| * p) ≤ ((G.neighborSet (Sum.inr b)).ncard : ℝ)} ≤
  Real.exp (-(|A| * p) * δ ^ 2 / 3)`. -/
theorem bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inr
    {A B : Type*} [Fintype A] [Countable B] (p : unitInterval) (b : B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card A * (p : ℝ)) ≤
            ((G.neighborSet (Sum.inr b)).ncard : ℝ)} ≤
      Real.exp (-(Fintype.card A * (p : ℝ)) * δ ^ 2 / 3) := by
  rw [bipartiteRandom_real_pred_of_comap_sumComm p (neighborSet_inr_measurable_sum_indicator b)
    (fun G hG ↦ by
      rw [neighborSet_inr_eq_image_inl hG b,
        ncard_image_inl_eq_sum_indicator (fun a G' ↦ G'.Adj (Sum.inl a) (Sum.inr b)) G])
    (fun G' ↦ by
      rw [neighborSet_comap_equiv (Equiv.sumComm A B) G' (Sum.inr b),
        Set.ncard_image_of_injective _ (Equiv.sumComm A B).symm.injective])
    measurableSet_Ici]
  exact bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inl p b hδ0 hδ1

private lemma codegree_inl_eq_image_inr {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (u v : A) :
    G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v) =
      Sum.inr '' {b : B | G.Adj (Sum.inl u) (Sum.inr b) ∧ G.Adj (Sum.inl v) (Sum.inr b)} := by
  ext w
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨b, ⟨hu, hv⟩, hbw⟩ ↦ hbw ▸ ⟨hu, hv⟩⟩
  have hK := hG hu
  rcases w with a | b
  · simp at hK
  · exact ⟨b, ⟨hu, hv⟩, rfl⟩

private lemma codegree_inr_eq_image_inl {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (u v : B) :
    G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v) =
      Sum.inl '' {a : A | G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v)} := by
  ext w
  simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, hv⟩ ↦ ?_, fun ⟨a, ⟨hu, hv⟩, haw⟩ ↦ haw ▸ ⟨hu.symm, hv.symm⟩⟩
  have hK := hG hu
  rcases w with a | b
  · exact ⟨a, ⟨hu.symm, hv.symm⟩, rfl⟩
  · simp at hK

private lemma ncard_codegree_inr_comap_sumComm {A B : Type*}
    (G : SimpleGraph (B ⊕ A)) (u v : B) :
    (((G.comap (Equiv.sumComm A B)).neighborSet (Sum.inr u) ∩
        (G.comap (Equiv.sumComm A B)).neighborSet (Sum.inr v)).ncard : ℝ) =
      ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) := by
  let φ : A ⊕ B ≃ B ⊕ A := Equiv.sumComm A B
  rw [neighborSet_comap_equiv φ G (Sum.inr u), neighborSet_comap_equiv φ G (Sum.inr v),
    ← Set.image_inter φ.symm.injective, Set.ncard_image_of_injective _ φ.symm.injective]
  rfl

private lemma codegree_inr_measurable_sum_indicator {A B : Type*} [Fintype A] (u v : B) :
    Measurable (fun G : SimpleGraph (A ⊕ B) ↦
      ∑ a : A, {G' : SimpleGraph (A ⊕ B) |
        G'.Adj (Sum.inl a) (Sum.inr u) ∧ G'.Adj (Sum.inl a) (Sum.inr v)}.indicator
        (fun _ ↦ (1 : ℝ)) G) := by
  classical
  refine Finset.measurable_sum Finset.univ fun a _ ↦
    measurable_indicator_of_edgeSupport_bipartiteRandom
      {s(Sum.inl a, Sum.inr u), s(Sum.inl a, Sum.inr v)} (by simp [Set.insert_subset_iff])
      (fun G ↦ G.Adj (Sum.inl a) (Sum.inr u) ∧ G.Adj (Sum.inl a) (Sum.inr v))
      (fun G₁ G₂ h ↦ and_congr
        (by simpa using h s(Sum.inl a, Sum.inr u) (by simp))
        (by simpa using h s(Sum.inl a, Sum.inr v) (by simp)))

private lemma pairwiseDisjoint_leftCrossEdge_image {A B : Type*} [DecidableEq A] [DecidableEq B]
    (T : Finset A) :
    Pairwise fun b₁ b₂ : B ↦
      Disjoint (T.image fun a ↦ s(Sum.inl a, Sum.inr b₁))
        (T.image fun a ↦ s(Sum.inl a, Sum.inr b₂)) := by
  intro b₁ b₂ hne
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp he₁
  obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp he₂
  rw [Sym2.eq_iff] at h2
  rcases h2 with ⟨_, hb⟩ | ⟨h', _⟩
  · exact hne (Sum.inr.inj hb).symm
  · cases h'

private lemma codegree_inl_chernoff_aux {A B : Type*} [Countable A] [Fintype B]
    (p : unitInterval) (u v : A) (huv : u ≠ v) :
    (∀ {δ : ℝ}, 0 ≤ δ →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
              (1 - δ) * (Fintype.card B * (p : ℝ) ^ 2)} ≤
        Real.exp (-(Fintype.card B * (p : ℝ) ^ 2) * δ ^ 2 / 2)) ∧
    (∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      (bipartiteRandom A B p).real
          {G : SimpleGraph (A ⊕ B) |
            (1 + δ) * (Fintype.card B * (p : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ)} ≤
        Real.exp (-(Fintype.card B * (p : ℝ) ^ 2) * δ ^ 2 / 3)) := by
  classical
  let S : B → Finset (Sym2 (A ⊕ B)) := fun b ↦ {s(Sum.inl u, Sum.inr b), s(Sum.inl v, Sum.inr b)}
  let Q : B → SimpleGraph (A ⊕ B) → Prop :=
    fun b G ↦ G.Adj (Sum.inl u) (Sum.inr b) ∧ G.Adj (Sum.inl v) (Sum.inr b)
  have hS_sub : ∀ b, (S b : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    intro b; simp [S, Set.insert_subset_iff]
  have hS_disj : Pairwise fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂) := by
    have hS_eq : ∀ b, S b = ({u, v} : Finset A).image fun a ↦ s(Sum.inl a, Sum.inr b) := by
      intro b; ext e; simp [S]
    simpa only [hS_eq] using pairwiseDisjoint_leftCrossEdge_image (B := B) ({u, v} : Finset A)
  have hQ : ∀ b (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ S b, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q b G₁ ↔ Q b G₂) := by
    intro b G₁ G₂ h
    exact and_congr
      (by simpa using h s(Sum.inl u, Sum.inr b) (by simp [S]))
      (by simpa using h s(Sum.inl v, Sum.inr b) (by simp [S]))
  have hq : ∀ b ∈ (Finset.univ : Finset B),
      (bipartiteRandom A B p).real {G : SimpleGraph (A ⊕ B) | Q b G} = (p : ℝ) ^ 2 := by
    intro b _
    have heq : {G : SimpleGraph (A ⊕ B) | Q b G} =
        {G : SimpleGraph (A ⊕ B) | ((S b : Finset (Sym2 (A ⊕ B))) : Set _) ⊆ G.edgeSet} := by
      ext G; simp [Q, S, Set.insert_subset_iff]
    have hne_edge : s(Sum.inl u, Sum.inr b) ≠ s(Sum.inl v, Sum.inr b) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv (Sum.inl.inj h1)
      · cases h1
    rw [heq, bipartiteRandom_real_subset_edgeSet p (hS_sub b), Finset.card_pair hne_edge]
  have haux := bipartiteRandom_real_sum_indicator_chernoff_aux
    p S hS_sub hS_disj Q hQ Finset.univ hq
  refine ⟨fun {δ} hδ ↦ ?_, fun {δ} hδ0 hδ1 ↦ ?_⟩
  · have hae :
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card B * (p : ℝ) ^ 2)} =ᵐ[bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) |
          ∑ b : B, {G' : SimpleGraph (A ⊕ B) | Q b G'}.indicator (fun _ ↦ (1 : ℝ)) G ≤
            (1 - δ) * ((Finset.univ : Finset B).card * (p : ℝ) ^ 2)} := by
      filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
      simp only [Finset.card_univ]
      rw [codegree_inl_eq_image_inr hG u v, ncard_image_inr_eq_sum_indicator Q G]
    rw [measureReal_congr hae]
    simpa only [Finset.card_univ] using haux.1 hδ
  · have hae :
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card B * (p : ℝ) ^ 2) ≤
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ)} =ᵐ[
              bipartiteRandom A B p]
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * ((Finset.univ : Finset B).card * (p : ℝ) ^ 2) ≤
            ∑ b : B, {G' : SimpleGraph (A ⊕ B) | Q b G'}.indicator (fun _ ↦ (1 : ℝ)) G} := by
      filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
      simp only [Finset.card_univ]
      rw [codegree_inl_eq_image_inr hG u v, ncard_image_inr_eq_sum_indicator Q G]
    rw [measureReal_congr hae]
    simpa only [Finset.card_univ] using haux.2 hδ0 hδ1

/-- **Lower-tail multiplicative Chernoff bound for left-part common neighborhood (codegree)**:
for `[Countable A]`, `[Fintype B]`, distinct `u, v : A`, and `0 ≤ δ`,
`(bipartiteRandom A B p).real
  {G | ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
    (1 - δ) * (|B| * p ^ 2)} ≤ Real.exp (-(|B| * p ^ 2) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_codegree_inl_le_mul
    {A B : Type*} [Countable A] [Fintype B] (p : unitInterval) (u v : A) (huv : u ≠ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card B * (p : ℝ) ^ 2)} ≤
      Real.exp (-(Fintype.card B * (p : ℝ) ^ 2) * δ ^ 2 / 2) :=
  (codegree_inl_chernoff_aux p u v huv).1 hδ

/-- **Upper-tail multiplicative Chernoff bound for left-part common neighborhood (codegree)**:
for `[Countable A]`, `[Fintype B]`, distinct `u, v : A`, and `0 ≤ δ ≤ 1`,
`(bipartiteRandom A B p).real
  {G | (1 + δ) * (|B| * p ^ 2) ≤
    ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ)} ≤
  Real.exp (-(|B| * p ^ 2) * δ ^ 2 / 3)`. -/
theorem bipartiteRandom_real_one_add_mul_le_codegree_inl
    {A B : Type*} [Countable A] [Fintype B] (p : unitInterval) (u v : A) (huv : u ≠ v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card B * (p : ℝ) ^ 2) ≤
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ)} ≤
      Real.exp (-(Fintype.card B * (p : ℝ) ^ 2) * δ ^ 2 / 3) :=
  (codegree_inl_chernoff_aux p u v huv).2 hδ0 hδ1

/-- **Lower-tail multiplicative Chernoff bound for right-part common neighborhood (codegree)**:
for `[Fintype A]`, `[Countable B]`, distinct `u, v : B`, and `0 ≤ δ`,
`(bipartiteRandom A B p).real
  {G | ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ≤
    (1 - δ) * (|A| * p ^ 2)} ≤ Real.exp (-(|A| * p ^ 2) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_codegree_inr_le_mul
    {A B : Type*} [Fintype A] [Countable B] (p : unitInterval) (u v : B) (huv : u ≠ v)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card A * (p : ℝ) ^ 2)} ≤
      Real.exp (-(Fintype.card A * (p : ℝ) ^ 2) * δ ^ 2 / 2) := by
  rw [bipartiteRandom_real_pred_of_comap_sumComm p (codegree_inr_measurable_sum_indicator u v)
    (fun G hG ↦ by
      rw [codegree_inr_eq_image_inl hG u v, ncard_image_inl_eq_sum_indicator
        (fun a G' ↦ G'.Adj (Sum.inl a) (Sum.inr u) ∧ G'.Adj (Sum.inl a) (Sum.inr v)) G])
    (fun G' ↦ ncard_codegree_inr_comap_sumComm G' u v) _root_.measurableSet_Iic]
  exact bipartiteRandom_real_codegree_inl_le_mul p u v huv hδ

/-- **Upper-tail multiplicative Chernoff bound for right-part common neighborhood (codegree)**:
for `[Fintype A]`, `[Countable B]`, distinct `u, v : B`, and `0 ≤ δ ≤ 1`,
`(bipartiteRandom A B p).real
  {G | (1 + δ) * (|A| * p ^ 2) ≤
    ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ)} ≤
  Real.exp (-(|A| * p ^ 2) * δ ^ 2 / 3)`. -/
theorem bipartiteRandom_real_one_add_mul_le_codegree_inr
    {A B : Type*} [Fintype A] [Countable B] (p : unitInterval) (u v : B) (huv : u ≠ v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          (1 + δ) * (Fintype.card A * (p : ℝ) ^ 2) ≤
            ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ)} ≤
      Real.exp (-(Fintype.card A * (p : ℝ) ^ 2) * δ ^ 2 / 3) := by
  rw [bipartiteRandom_real_pred_of_comap_sumComm p (codegree_inr_measurable_sum_indicator u v)
    (fun G hG ↦ by
      rw [codegree_inr_eq_image_inl hG u v, ncard_image_inl_eq_sum_indicator
        (fun a G' ↦ G'.Adj (Sum.inl a) (Sum.inr u) ∧ G'.Adj (Sum.inl a) (Sum.inr v)) G])
    (fun G' ↦ ncard_codegree_inr_comap_sumComm G' u v) measurableSet_Ici]
  exact bipartiteRandom_real_one_add_mul_le_codegree_inl p u v huv hδ0 hδ1

private lemma union_codegree_inl_eq_image_inr {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (x' : A) (S : Finset A) :
    (⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)) =
      Sum.inr ''
        {b : B | G.Adj (Sum.inl x') (Sum.inr b) ∧ ∃ x ∈ S, G.Adj (Sum.inl x) (Sum.inr b)} := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_neighborSet, exists_prop, Set.mem_image,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hx', hxw⟩ ↦ ?_, fun ⟨b, ⟨hx', x, hx, hxb⟩, hbw⟩ ↦ hbw ▸ ⟨x, hx, hx', hxb⟩⟩
  have hK := hG hx'
  rcases w with a | b
  · simp at hK
  · exact ⟨b, ⟨hx', x, hx, hxw⟩, rfl⟩

/-- **Lower-tail multiplicative Chernoff bound for a union of left-part common neighborhoods**:
for `[Countable A]`, `[Fintype B]`, `x' : A`, `S : Finset A` with `x' ∉ S`, and `0 ≤ δ`, letting
`q := (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card)`,
`(bipartiteRandom A B p).real
  {G | ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
    (1 - δ) * (|B| * q)} ≤ Real.exp (-(|B| * q) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_union_codegree_inl_le_mul
    {A B : Type*} [Countable A] [Fintype B] (p : unitInterval) (x' : A) (S : Finset A)
    (hx' : x' ∉ S) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card B * ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card)))} ≤
      Real.exp
        (-(Fintype.card B * ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card))) * δ ^ 2 / 2) := by
  classical
  let f : B → A → Sym2 (A ⊕ B) := fun b x ↦ s(Sum.inl x, Sum.inr b)
  have hf_inj : ∀ b, Function.Injective (f b) := fun b x₁ x₂ h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  let C : B → Finset (Sym2 (A ⊕ B)) := fun b ↦ S.image (f b)
  let E : B → Finset (Sym2 (A ⊕ B)) := fun b ↦ insert s(Sum.inl x', Sum.inr b) (C b)
  let Q : B → SimpleGraph (A ⊕ B) → Prop :=
    fun b G ↦ G.Adj (Sum.inl x') (Sum.inr b) ∧ ∃ x ∈ S, G.Adj (Sum.inl x) (Sum.inr b)
  have hC_sub : ∀ b, (C b : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    intro b e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    simp [f]
  have hE_sub : ∀ b, (E b : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    intro b e he
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | heC
    · simp
    · exact hC_sub b heC
  have hE_disj : Pairwise fun b₁ b₂ ↦ Disjoint (E b₁) (E b₂) := by
    have hE_eq : ∀ b, E b = (insert x' S).image fun a ↦ s(Sum.inl a, Sum.inr b) := by
      intro b; simp [E, C, f, Finset.image_insert]
    simpa only [hE_eq] using pairwiseDisjoint_leftCrossEdge_image (B := B) (insert x' S)
  have hQ : ∀ b (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ E b, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q b G₁ ↔ Q b G₂) := by
    intro b G₁ G₂ h
    refine and_congr
      (by simpa [E] using h _ (Finset.mem_insert_self _ _))
      (exists_congr fun x ↦ and_congr_right fun hx ↦ by
        simpa [E, C, f] using h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
  have hq : ∀ b ∈ (Finset.univ : Finset B),
      (bipartiteRandom A B p).real {G : SimpleGraph (A ⊕ B) | Q b G} =
        (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card) := by
    intro b _
    let e₀ : Sym2 (A ⊕ B) := s(Sum.inl x', Sum.inr b)
    have he₀_sub : (({e₀} : Finset (Sym2 (A ⊕ B))) : Set (Sym2 (A ⊕ B))) ⊆
        (completeBipartiteGraph A B).edgeSet := by
      simp [e₀]
    have he₀_notMem : e₀ ∉ C b := by
      intro hmem
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hmem
      exact hx' (hf_inj b hxeq ▸ hx)
    have hdisj_e₀C : Disjoint ({e₀} : Finset (Sym2 (A ⊕ B))) (C b) :=
      Finset.disjoint_singleton_left.mpr he₀_notMem
    let A₁ : Set (SimpleGraph (A ⊕ B)) :=
      {G : SimpleGraph (A ⊕ B) |
        (({e₀} : Finset (Sym2 (A ⊕ B))) : Set _) ⊆ G.edgeSet ∧
        Disjoint ((∅ : Finset (Sym2 (A ⊕ B))) : Set _) G.edgeSet}
    let A₂ : Set (SimpleGraph (A ⊕ B)) :=
      {G : SimpleGraph (A ⊕ B) |
        (({e₀} : Finset (Sym2 (A ⊕ B))) : Set _) ⊆ G.edgeSet ∧
        Disjoint ((C b : Finset (Sym2 (A ⊕ B))) : Set _) G.edgeSet}
    have hA₂_meas : MeasurableSet A₂ :=
      (measurableSet_subset_edgeSet {e₀}).inter (measurableSet_disjoint_edgeSet (C b))
    have hA₂_sub : A₂ ⊆ A₁ := fun G ⟨h1, _⟩ ↦ ⟨h1, by simp⟩
    have hsdiff : A₁ \ A₂ = {G : SimpleGraph (A ⊕ B) | Q b G} := by
      ext G
      by_cases h1 : G.Adj (Sum.inl x') (Sum.inr b) <;>
        simp [A₁, A₂, Q, C, e₀, f, h1, Set.disjoint_left]
    rw [← hsdiff, measureReal_sdiff hA₂_sub hA₂_meas,
      bipartiteRandom_real_subset_inter_disjoint_finset p he₀_sub (by simp)
        (Finset.disjoint_empty_right _),
      bipartiteRandom_real_subset_inter_disjoint_finset p he₀_sub (hC_sub b) hdisj_e₀C]
    simp only [Finset.card_singleton, pow_one, Finset.card_empty, pow_zero, mul_one,
      Finset.card_image_of_injective _ (hf_inj b), C]
    ring
  have hae :
      {G : SimpleGraph (A ⊕ B) |
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ) ≤
          (1 - δ) * (Fintype.card B * ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card)))} =ᵐ[
            bipartiteRandom A B p]
      {G : SimpleGraph (A ⊕ B) |
        ∑ b : B, {G' : SimpleGraph (A ⊕ B) | Q b G'}.indicator (fun _ ↦ (1 : ℝ)) G ≤
          (1 - δ) * ((Finset.univ : Finset B).card *
            ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card)))} := by
    filter_upwards [ae_le_completeBipartiteGraph_bipartiteRandom (A := A) (B := B) p] with G hG
    simp only [Finset.card_univ]
    rw [union_codegree_inl_eq_image_inr hG x' S, ncard_image_inr_eq_sum_indicator Q G]
  rw [measureReal_congr hae]
  simpa only [Finset.card_univ] using
    (bipartiteRandom_real_sum_indicator_chernoff_aux
      p E hE_sub hE_disj Q hQ Finset.univ hq).1 hδ

private lemma union_codegree_inr_eq_image_inl {A B : Type*}
    {G : SimpleGraph (A ⊕ B)} (hG : G ≤ completeBipartiteGraph A B) (y' : B) (T : Finset B) :
    (⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)) =
      Sum.inl ''
        {a : A | G.Adj (Sum.inl a) (Sum.inr y') ∧ ∃ y ∈ T, G.Adj (Sum.inl a) (Sum.inr y)} := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_neighborSet, exists_prop, Set.mem_image,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy, hy', hyw⟩ ↦ ?_,
    fun ⟨a, ⟨hy', y, hy, hay⟩, haw⟩ ↦ haw ▸ ⟨y, hy, hy'.symm, hay.symm⟩⟩
  have hK := hG hy'
  rcases w with a | b
  · exact ⟨a, ⟨hy'.symm, y, hy, hyw.symm⟩, rfl⟩
  · simp at hK

private lemma ncard_union_codegree_inr_comap_sumComm {A B : Type*}
    (G : SimpleGraph (B ⊕ A)) (y' : B) (T : Finset B) :
    ((⋃ y ∈ T, (G.comap (Equiv.sumComm A B)).neighborSet (Sum.inr y') ∩
        (G.comap (Equiv.sumComm A B)).neighborSet (Sum.inr y)).ncard : ℝ) =
      ((⋃ y ∈ T, G.neighborSet (Sum.inl y') ∩ G.neighborSet (Sum.inl y)).ncard : ℝ) := by
  let φ : A ⊕ B ≃ B ⊕ A := Equiv.sumComm A B
  have himg :
      (⋃ y ∈ T, (G.comap φ).neighborSet (Sum.inr y') ∩ (G.comap φ).neighborSet (Sum.inr y)) =
        φ.symm '' (⋃ y ∈ T, G.neighborSet (Sum.inl y') ∩ G.neighborSet (Sum.inl y)) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_inter_iff, neighborSet_comap_equiv φ G,
      ← Set.image_inter φ.symm.injective, exists_prop, Set.mem_image]
    exact ⟨fun ⟨y, hy, u, hu, hwu⟩ ↦ ⟨u, ⟨y, hy, hu⟩, hwu⟩,
      fun ⟨u, ⟨y, hy, hu⟩, hwu⟩ ↦ ⟨y, hy, u, hu, hwu⟩⟩
  rw [himg, Set.ncard_image_of_injective _ φ.symm.injective]

/-- **Lower-tail multiplicative Chernoff bound for a union of right-part common neighborhoods**:
for `[Fintype A]`, `[Countable B]`, `y' : B`, `T : Finset B` with `y' ∉ T`, and `0 ≤ δ`, letting
`q := (p : ℝ) * (1 - (1 - (p : ℝ)) ^ T.card)`,
`(bipartiteRandom A B p).real
  {G | ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ) ≤
    (1 - δ) * (|A| * q)} ≤ Real.exp (-(|A| * q) * δ ^ 2 / 2)`. -/
theorem bipartiteRandom_real_union_codegree_inr_le_mul
    {A B : Type*} [Fintype A] [Countable B] (p : unitInterval) (y' : B) (T : Finset B)
    (hy' : y' ∉ T) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bipartiteRandom A B p).real
        {G : SimpleGraph (A ⊕ B) |
          ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ) ≤
            (1 - δ) * (Fintype.card A * ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ T.card)))} ≤
      Real.exp
        (-(Fintype.card A * ((p : ℝ) * (1 - (1 - (p : ℝ)) ^ T.card))) * δ ^ 2 / 2) := by
  classical
  let E : A → Finset (Sym2 (A ⊕ B)) :=
    fun a ↦ (insert y' T).image fun y ↦ s(Sum.inl a, Sum.inr y)
  let Q : A → SimpleGraph (A ⊕ B) → Prop :=
    fun a G ↦ G.Adj (Sum.inl a) (Sum.inr y') ∧ ∃ y ∈ T, G.Adj (Sum.inl a) (Sum.inr y)
  have hE_sub : ∀ a, (E a : Set (Sym2 (A ⊕ B))) ⊆ (completeBipartiteGraph A B).edgeSet := by
    intro a e he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    simp
  have hQ : ∀ a (G₁ G₂ : SimpleGraph (A ⊕ B)),
      (∀ e ∈ E a, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → (Q a G₁ ↔ Q a G₂) := by
    intro a G₁ G₂ h
    refine and_congr
      (by simpa [E] using h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
      (exists_congr fun y ↦ and_congr_right fun hy ↦ by
        simpa [E] using h _ (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hy)))
  have hM : Measurable (fun G : SimpleGraph (A ⊕ B) ↦
      ∑ a : A, {G' : SimpleGraph (A ⊕ B) | Q a G'}.indicator (fun _ ↦ (1 : ℝ)) G) :=
    Finset.measurable_sum Finset.univ fun a _ ↦
      measurable_indicator_of_edgeSupport_bipartiteRandom (E a) (hE_sub a) (Q a) (hQ a)
  rw [bipartiteRandom_real_pred_of_comap_sumComm p hM
    (fun G hG ↦ by
      rw [union_codegree_inr_eq_image_inl hG y' T, ncard_image_inl_eq_sum_indicator Q G])
    (fun G' ↦ ncard_union_codegree_inr_comap_sumComm G' y' T) _root_.measurableSet_Iic]
  exact bipartiteRandom_real_union_codegree_inl_le_mul p y' T hy' hδ

end IndependenceAndChernoff

/-! ### 4. Concrete Non-Vacuity Witness on `Fin 2 ⊕ Fin 2` at `p = 1 / 2` -/

section Witnesses

/-- Concrete non-vacuity witness for `bipartiteRandom` on `Fin 2 ⊕ Fin 2` at `p = 1 / 2`:
`Fin 2` is nontrivial, `G ≤ completeBipartiteGraph (Fin 2) (Fin 2)` holds with probability `1`,
the single cross-edge bipartite graph `fromEdgeSet {s(Sum.inl 0, Sum.inr 0)}` has singleton mass
`1 / 16`, the non-bipartite complete graph `⊤` has singleton mass `0`, the empty-crossing event on
`Finset.univ ×ˢ Finset.univ` has probability `1 / 16`, and the common-neighborhood event
`G.Adj (Sum.inl 0) (Sum.inr 0) ∧ G.Adj (Sum.inl 1) (Sum.inr 0)` has probability `1 / 4`. -/
theorem exists_nontrivial_bipartiteRandom_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial (Fin 2) ∧
      (bipartiteRandom (Fin 2) (Fin 2) half).real
        {G : SimpleGraph (Fin 2 ⊕ Fin 2) | G ≤ completeBipartiteGraph (Fin 2) (Fin 2)} = 1 ∧
      (bipartiteRandom (Fin 2) (Fin 2) half).real
        {fromEdgeSet {s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2))}} = 1 / 16 ∧
      (bipartiteRandom (Fin 2) (Fin 2) half).real {(⊤ : SimpleGraph (Fin 2 ⊕ Fin 2))} = 0 ∧
      (bipartiteRandom (Fin 2) (Fin 2) half).real
        {G : SimpleGraph (Fin 2 ⊕ Fin 2) |
          ∀ x ∈ (Finset.univ : Finset (Fin 2)), ∀ y ∈ (Finset.univ : Finset (Fin 2)),
            ¬ G.Adj (Sum.inl x) (Sum.inr y)} = 1 / 16 ∧
      (bipartiteRandom (Fin 2) (Fin 2) half).real
        {G : SimpleGraph (Fin 2 ⊕ Fin 2) |
          G.Adj (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 2)) ∧
          G.Adj (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 2))} = 1 / 4 := by
  intro half
  let G₁ : SimpleGraph (Fin 2 ⊕ Fin 2) := fromEdgeSet {s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2))}
  have hG₁_le : G₁ ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    rcases huv with ⟨huv, _⟩
    simp only [Set.mem_singleton_iff] at huv
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hG₁_card : G₁.edgeSet.ncard = 1 := by
    have hdisj : Disjoint ({s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2))} :
        Set (Sym2 (Fin 2 ⊕ Fin 2))) Sym2.diagSet := by simp
    change (fromEdgeSet ({s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2))} :
      Set (Sym2 (Fin 2 ⊕ Fin 2)))).edgeSet.ncard = 1
    rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_singleton]
  have hnot_top : ¬ (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)) ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (Sum.inl 0) (Sum.inl 1) := by simp
    have hK := h hadj
    simp at hK
  refine ⟨inferInstance, bipartiteRandom_real_le_completeBipartiteGraph half, ?_, ?_, ?_, ?_⟩
  · rw [bipartiteRandom_real_singleton_of_le half hG₁_le, hG₁_card, Fintype.card_fin]
    norm_num [half]
  · exact bipartiteRandom_real_singleton_of_not_le half hnot_top
  · rw [bipartiteRandom_real_crossEdges_empty half Finset.univ Finset.univ, Finset.card_univ,
      Fintype.card_fin]
    norm_num [half]
  · let E : Finset (Sym2 (Fin 2 ⊕ Fin 2)) :=
      {s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)), s(Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 2))}
    have hE_sub : (E : Set (Sym2 (Fin 2 ⊕ Fin 2))) ⊆
        (completeBipartiteGraph (Fin 2) (Fin 2)).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he <;> simp_all [E]
    have heq :
        {G : SimpleGraph (Fin 2 ⊕ Fin 2) |
          G.Adj (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 2)) ∧
          G.Adj (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 2))} =
        {G : SimpleGraph (Fin 2 ⊕ Fin 2) |
          (E : Set (Sym2 (Fin 2 ⊕ Fin 2))) ⊆ G.edgeSet} := by
      ext G; simp [E, Set.insert_subset_iff]
    have hne : s(Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 2)) ≠
        s(Sum.inl (1 : Fin 2), Sum.inr (0 : Fin 2)) := by simp
    rw [heq, bipartiteRandom_real_subset_edgeSet half hE_sub, Finset.card_pair hne]
    norm_num [half]

end Witnesses

end SimpleGraph
