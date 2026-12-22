module

public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament
public import TauCeti.Probability.Distributions.Binomial.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Binomial Random Digraphs

This module constructs and develops the foundational probability theory of the binomial random
digraph $\mathcal{D}(V, p)$ on `Digraph V` for arbitrary vertex types `V` and arc-inclusion
probability `p : unitInterval`:

1. **Off-diagonal arcs, measurability, and `Digraph.binomialRandomMeasure`**:
   the off-diagonal pair set `Digraph.offDiagSet`, measurability bridges
   (`Digraph.measurable_iff_adj`, `Digraph.measurable_adj`, `Digraph.measurable_ofArcSet`,
   `Digraph.measurable_arcSet`, `Digraph.measurable_mapEquiv`) over the canonical measurable space
   `Digraph.instMeasurableSpace` (reused from
   `PaperLib.Probability.Combinatorics.ExtremalGraph.Tournament`), the pushforward probability
   measure `Digraph.binomialRandomMeasure V p` of `setBer(offDiagSet V, p)` along
   `Digraph.ofArcSet`, boundary Dirac laws at `p = 0`, `p = 1`, and `[Subsingleton V]`, and
   almost-sure looplessness on countable vertex types.
2. **Vertex-bijection equivariance, two-sided arc cylinders, and arc indicators**:
   pushforward invariance of `binomialRandomMeasure` along `Digraph.mapEquiv e` for arbitrary
   bijections `e : V ≃ W` without countability hypotheses, two-sided finite inclusion/avoidance
   cylinder probabilities, finite-vertex singleton masses, and mutual independence and
   `Ber(1, 0, p)` laws for the indicator families `Digraph.arcNatIndicator` and
   `Digraph.arcIndicator` on `{e : V × V // e.1 ≠ e.2}`.
3. **Triangular arc partitions and binomial laws for forward/backward counts**:
   for `[Fintype V] [LinearOrder V]`, the disjoint triangular partitions
   `Digraph.upperTriangularPairs` and `Digraph.lowerTriangularPairs` of cardinality
   `(Fintype.card V).choose 2`, decomposition of `D.forwardArcCount id` and `D.backwardArcCount id`
   into independent sums of `Ber(1, 0, p)` indicators, mutual independence of forward and backward
   arc counts, and exact `Bin((Fintype.card V).choose 2, p)` and
   `Bin(ℝ, (Fintype.card V).choose 2, p)` laws with mean and variance formulas.
4. **Non-vacuity witnesses on `Fin 2` and `Fin 3` at `p = 1 / 2`**:
   concrete verification of loopless and looped singleton masses, positive cyclic-digraph
   probability on `Fin 3`, and expected forward and backward arc counts.

## Main declarations

- `Digraph.offDiagSet`, `Digraph.measurable_iff_adj`, `Digraph.measurable_adj`,
  `Digraph.measurable_ofArcSet`, `Digraph.measurable_arcSet`, `Digraph.measurable_mapEquiv`,
  `Digraph.binomialRandomMeasure`, `Digraph.binomialRandomMeasure_zero`,
  `Digraph.binomialRandomMeasure_one`, `Digraph.binomialRandomMeasure_of_subsingleton`,
  `Digraph.ae_isLoopless_binomialRandomMeasure`, `Digraph.binomialRandomMeasure_isLoopless`,
  `Digraph.binomialRandomMeasure_real_isLoopless`: off-diagonal pairs, measurability, measure
  construction, boundary Dirac laws, and almost-sure looplessness.
- `Digraph.map_mapEquiv_binomialRandomMeasure`, `Digraph.map_mapEquiv_perm_binomialRandomMeasure`,
  `Digraph.measurePreserving_mapEquiv_binomialRandomMeasure`,
  `Digraph.binomialRandomMeasure_subset_inter_disjoint`,
  `Digraph.binomialRandomMeasure_real_subset_inter_disjoint`,
  `Digraph.binomialRandomMeasure_singleton_of_isLoopless`,
  `Digraph.binomialRandomMeasure_singleton_of_not_isLoopless`,
  `Digraph.binomialRandomMeasure_real_singleton_of_isLoopless`,
  `Digraph.binomialRandomMeasure_real_singleton_of_not_isLoopless`,
  `Digraph.arcNatIndicator`, `Digraph.arcIndicator`, `Digraph.arcIndicator_mem_Icc`,
  `Digraph.hasLaw_arcNatIndicator_bernoulli`, `Digraph.hasLaw_arcIndicator_bernoulli`,
  `Digraph.iIndepFun_arcNatIndicator`, `Digraph.iIndepFun_arcIndicator`: equivariance, two-sided
  finite cylinders, singleton point masses, and independent Bernoulli arc indicators.
- `Digraph.upperTriangularPairs`, `Digraph.lowerTriangularPairs`,
  `Digraph.card_upperTriangularPairs`, `Digraph.card_lowerTriangularPairs`,
  `Digraph.disjoint_upperTriangularPairs_lowerTriangularPairs`, `Digraph.two_mul_choose_two_eq`,
  `Digraph.forwardArcCount_id_eq_sum_arcNatIndicator`,
  `Digraph.backwardArcCount_id_eq_sum_arcNatIndicator`,
  `Digraph.cast_forwardArcCount_id_eq_sum_arcIndicator`,
  `Digraph.cast_backwardArcCount_id_eq_sum_arcIndicator`,
  `Digraph.indepFun_forwardArcCount_backwardArcCount`,
  `Digraph.indepFun_cast_forwardArcCount_backwardArcCount`,
  `Digraph.hasLaw_forwardArcCount_binomial`, `Digraph.hasLaw_backwardArcCount_binomial`,
  `Digraph.hasLaw_cast_forwardArcCount_binomial`, `Digraph.hasLaw_cast_backwardArcCount_binomial`,
  `Digraph.hasLaw_forwardArcCount_perm_binomial`, `Digraph.hasLaw_backwardArcCount_perm_binomial`,
  `Digraph.integral_forwardArcCount_binomialRandomMeasure`,
  `Digraph.integral_backwardArcCount_binomialRandomMeasure`: triangular partitions, count
  independence, and binomial laws with mean and variance formulas.
- `Digraph.exists_fin_two_binomialRandomMeasure_half_witness`,
  `Digraph.exists_fin_three_binomialRandomMeasure_half_witness`: concrete `Fin 2` and `Fin 3`
  non-vacuity witnesses at `p = 1 / 2`.

## References

* Harvey Diamond, Mark Kon, Louise Raphael, *Asymptotics of the Minimal Feedback Arc Set in
  Erd\H{o}s-R\'{e}nyi Graphs*, arXiv:2401.04187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Off-Diagonal Arcs, Measurability, and Binomial Random Digraph Measure -/

section MeasureFoundations

/-- The set of all non-diagonal ordered vertex pairs `(u, v)` with `u ≠ v` on `V`. -/
def offDiagSet (V : Type*) : Set (V × V) := {p : V × V | p.1 ≠ p.2}

/-- Definitional unfolding of `Digraph.offDiagSet`. -/
theorem offDiagSet_def (V : Type*) : offDiagSet V = {p : V × V | p.1 ≠ p.2} := rfl

/-- Membership characterization for `Digraph.offDiagSet`. -/
@[simp, grind =]
theorem mem_offDiagSet_iff {V : Type*} {p : V × V} : p ∈ offDiagSet V ↔ p.1 ≠ p.2 := .rfl

/-- On a subsingleton vertex type, `offDiagSet V` is empty. -/
@[simp]
theorem offDiagSet_of_subsingleton (V : Type*) [Subsingleton V] : offDiagSet V = ∅ := by
  ext ⟨u, v⟩; simp [Subsingleton.elim u v]

/-- Realizing `offDiagSet V` as a digraph yields the loopless complete digraph
`(⊤ : Digraph V).loopless`. -/
@[simp]
theorem ofArcSet_offDiagSet (V : Type*) : ofArcSet (offDiagSet V) = (⊤ : Digraph V).loopless := by
  ext u v; simp [ofArcSet_adj, loopless_adj]

/-- A map into `Digraph V` is measurable if and only if each coordinate adjacency predicate is
measurable. -/
theorem measurable_iff_adj {Ω V : Type*} {m : MeasurableSpace Ω} {D : Ω → Digraph V} :
    Measurable D ↔ ∀ u v, Measurable fun ω ↦ (D ω).Adj u v := by
  simp [measurable_comap_iff, measurable_pi_iff]

/-- Reading the adjacency relation `Digraph.Adj` on `Digraph V` is measurable. -/
@[fun_prop]
theorem measurable_adj {V : Type*} : Measurable (Adj : Digraph V → V → V → Prop) :=
  comap_measurable _

/-- For any fixed vertex pair `(u, v)`, the single-arc event `{D : Digraph V | D.Adj u v}` is
measurable. -/
theorem measurableSet_adj {V : Type*} (u v : V) : MeasurableSet {D : Digraph V | D.Adj u v} := by
  have hm : Measurable (fun D : Digraph V ↦ D.Adj u v) := measurable_iff_adj.mp measurable_id u v
  have heq : {D : Digraph V | D.Adj u v} = (fun D : Digraph V ↦ D.Adj u v) ⁻¹' {True} := by
    ext D; simp
  rw [heq]; exact hm MeasurableSet.of_discrete

/-- Realizing an arc set as a digraph via `Digraph.ofArcSet` is measurable. -/
@[fun_prop]
theorem measurable_ofArcSet {V : Type*} : Measurable (ofArcSet : Set (V × V) → Digraph V) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  simp only [ofArcSet_adj]; exact measurable_set_mem (u, v)

/-- Extracting the arc set `Digraph.arcSet` of a digraph is measurable. -/
@[fun_prop]
theorem measurable_arcSet {V : Type*} : Measurable (arcSet : Digraph V → Set (V × V)) := by
  refine measurable_set_iff.mpr fun ⟨u, v⟩ ↦ ?_
  simp only [mem_arcSet_iff]; exact measurable_iff_adj.mp measurable_id u v

/-- Transporting a digraph along a vertex bijection `e : V ≃ W` via `Digraph.mapEquiv` is
measurable. -/
@[fun_prop]
theorem measurable_mapEquiv {V W : Type*} (e : V ≃ W) :
    Measurable (fun D : Digraph V ↦ D.mapEquiv e) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  simp only [mapEquiv_adj]; exact measurable_iff_adj.mp measurable_id (e.symm u) (e.symm v)

/-- The binomial random digraph probability measure $\mathcal{D}(V, p)$ on `Digraph V` for an
arbitrary (possibly uncountable) vertex type `V` and arc probability `p : unitInterval`, defined as
the pushforward of `setBer(offDiagSet V, p)` along `Digraph.ofArcSet`. -/
noncomputable def binomialRandomMeasure (V : Type*) (p : unitInterval) : Measure (Digraph V) :=
  setBer(offDiagSet V, p).map ofArcSet

/-- Definitional unfolding of `Digraph.binomialRandomMeasure`. -/
theorem binomialRandomMeasure_def (V : Type*) (p : unitInterval) :
    binomialRandomMeasure V p = setBer(offDiagSet V, p).map ofArcSet := rfl

/-- Evaluation of `binomialRandomMeasure V p` on a measurable digraph event `S`. -/
theorem binomialRandomMeasure_apply {V : Type*} (p : unitInterval) {S : Set (Digraph V)}
    (hS : MeasurableSet S) :
    binomialRandomMeasure V p S = setBer(offDiagSet V, p) (ofArcSet ⁻¹' S) :=
  Measure.map_apply measurable_ofArcSet hS

/-- `binomialRandomMeasure V p` is a probability measure over any vertex type `V`. -/
instance instIsProbabilityMeasureBinomialRandomMeasure (V : Type*) (p : unitInterval) :
    IsProbabilityMeasure (binomialRandomMeasure V p) :=
  ⟨by rw [binomialRandomMeasure_def, Measure.map_apply measurable_ofArcSet .univ,
        Set.preimage_univ, measure_univ]⟩

/-- At `p = 0`, `binomialRandomMeasure V 0` is the Dirac point mass at the empty digraph `⊥`. -/
@[simp, grind =]
theorem binomialRandomMeasure_zero (V : Type*) :
    binomialRandomMeasure V 0 = Measure.dirac ⊥ := by
  rw [binomialRandomMeasure_def, setBernoulli_zero, Measure.map_dirac' measurable_ofArcSet,
    ofArcSet_empty]

/-- At `p = 1`, `binomialRandomMeasure V 1` is the Dirac point mass at `(⊤ : Digraph V).loopless`.
-/
@[simp, grind =]
theorem binomialRandomMeasure_one (V : Type*) :
    binomialRandomMeasure V 1 = Measure.dirac (⊤ : Digraph V).loopless := by
  rw [binomialRandomMeasure_def, setBernoulli_one, Measure.map_dirac' measurable_ofArcSet,
    ofArcSet_offDiagSet]

/-- When `V` has at most one vertex (`[Subsingleton V]`), `binomialRandomMeasure V p` is the Dirac
point mass at `⊥` for all `p : unitInterval`. -/
@[simp]
theorem binomialRandomMeasure_of_subsingleton (V : Type*) [Subsingleton V] (p : unitInterval) :
    binomialRandomMeasure V p = Measure.dirac ⊥ := by
  rw [binomialRandomMeasure_def, offDiagSet_of_subsingleton, setBernoulli_empty,
    Measure.map_dirac' measurable_ofArcSet, ofArcSet_empty]

/-- On a countable vertex type `V`, the loopless digraph event `{D : Digraph V | D.IsLoopless}` is
measurable. -/
theorem measurableSet_isLoopless {V : Type*} [Countable V] :
    MeasurableSet {D : Digraph V | D.IsLoopless} := by
  have heq : {D : Digraph V | D.IsLoopless} = ⋂ v : V, {D : Digraph V | D.Adj v v}ᶜ := by
    ext D
    simp [isLoopless_iff]
  rw [heq]
  exact MeasurableSet.iInter fun v ↦ (measurableSet_adj v v).compl

/-- On a countable vertex type `V`, a sample from `binomialRandomMeasure V p` is almost surely
loopless. -/
theorem ae_isLoopless_binomialRandomMeasure {V : Type*} [Countable V] (p : unitInterval) :
    ∀ᵐ D ∂binomialRandomMeasure V p, D.IsLoopless := by
  rw [binomialRandomMeasure_def,
    ae_map_iff measurable_ofArcSet.aemeasurable measurableSet_isLoopless]
  filter_upwards [setBernoulli_ae_subset (u := offDiagSet V) (p := p)] with E hE v hv
  exact hE (ofArcSet_adj E v v |>.mp hv) rfl

/-- On a countable vertex type `V`, `{D : Digraph V | D.IsLoopless}` has measure `1` under
`binomialRandomMeasure V p`. -/
theorem binomialRandomMeasure_isLoopless {V : Type*} [Countable V] (p : unitInterval) :
    binomialRandomMeasure V p {D : Digraph V | D.IsLoopless} = 1 := by
  have hcompl : binomialRandomMeasure V p {D : Digraph V | D.IsLoopless}ᶜ = 0 :=
    ae_iff.mp (ae_isLoopless_binomialRandomMeasure p)
  have hadd := measure_add_measure_compl measurableSet_isLoopless
    (μ := binomialRandomMeasure V p)
  rw [hcompl, add_zero, measure_univ] at hadd
  exact hadd

/-- Real-measure form of `Digraph.binomialRandomMeasure_isLoopless`. -/
theorem binomialRandomMeasure_real_isLoopless {V : Type*} [Countable V] (p : unitInterval) :
    (binomialRandomMeasure V p).real {D : Digraph V | D.IsLoopless} = 1 := by
  rw [measureReal_def, binomialRandomMeasure_isLoopless, ENNReal.toReal_one]

end MeasureFoundations

/-! ### 2. Equivariance, Two-Sided Finite Cylinders, and Independent Arc Indicators -/

section EquivarianceCylindersIndicators

private lemma mapEquiv_ofArcSet {V W : Type*} (e : V ≃ W) (S : Set (V × V)) :
    (ofArcSet S).mapEquiv e = ofArcSet (Prod.map e e '' S) := by
  ext x y
  simp only [mapEquiv_adj, ofArcSet_adj, Set.mem_image, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨e.symm x, e.symm y, h, e.apply_symm_apply x, e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨u, v, huv, rfl, rfl⟩
  simpa using huv

private lemma prodMap_image_offDiagSet {V W : Type*} (e : V ≃ W) :
    Prod.map e e '' offDiagSet V = offDiagSet W := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, mem_offDiagSet_iff, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨?_, fun hxy ↦ ⟨e.symm x, e.symm y, fun h ↦ hxy (by simpa using congrArg e h),
    e.apply_symm_apply x, e.apply_symm_apply y⟩⟩
  rintro ⟨u, v, huv, rfl, rfl⟩
  exact e.injective.ne huv

/-- **Vertex-bijection equivariance** (no countability required): pushing
`binomialRandomMeasure V p` forward along `fun D ↦ D.mapEquiv e` for `e : V ≃ W` yields
`binomialRandomMeasure W p`. -/
theorem map_mapEquiv_binomialRandomMeasure {V W : Type*} (e : V ≃ W) (p : unitInterval) :
    (binomialRandomMeasure V p).map (fun D ↦ D.mapEquiv e) = binomialRandomMeasure W p := by
  have hinj : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
  have hcomp : (fun D : Digraph V ↦ D.mapEquiv e) ∘ ofArcSet =
      ofArcSet ∘ Set.image (Prod.map e e) := funext (mapEquiv_ofArcSet e)
  rw [binomialRandomMeasure_def, binomialRandomMeasure_def,
    Measure.map_map (measurable_mapEquiv e) measurable_ofArcSet, hcomp,
    ← Measure.map_map measurable_ofArcSet (measurable_image_set_of_injective hinj),
    map_image_setBernoulli_of_injective hinj (offDiagSet V) p, prodMap_image_offDiagSet e]

/-- **Permutation invariance**: pushing `binomialRandomMeasure V p` forward along `D ↦ D.mapEquiv π`
for `π : Equiv.Perm V` leaves `binomialRandomMeasure V p` unchanged. -/
@[simp]
theorem map_mapEquiv_perm_binomialRandomMeasure {V : Type*} (π : Equiv.Perm V) (p : unitInterval) :
    (binomialRandomMeasure V p).map (fun D ↦ D.mapEquiv π) = binomialRandomMeasure V p :=
  map_mapEquiv_binomialRandomMeasure π p

/-- Any bijection `e : V ≃ W` makes `fun D ↦ D.mapEquiv e` measure-preserving from
`binomialRandomMeasure V p` to `binomialRandomMeasure W p`. -/
theorem measurePreserving_mapEquiv_binomialRandomMeasure {V W : Type*} (e : V ≃ W)
    (p : unitInterval) :
    MeasurePreserving (fun D : Digraph V ↦ D.mapEquiv e)
      (binomialRandomMeasure V p) (binomialRandomMeasure W p) :=
  ⟨measurable_mapEquiv e, map_mapEquiv_binomialRandomMeasure e p⟩

/-- For any finite pair set `B : Finset (V × V)`, the inclusion event `{D | (B : Set _) ⊆ D.arcSet}`
is measurable. -/
theorem measurableSet_subset_arcSet {V : Type*} (B : Finset (V × V)) :
    MeasurableSet {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet} :=
  (ProbabilityTheory.measurableSet_subset_finset B).preimage measurable_arcSet

/-- For any finite pair set `C : Finset (V × V)`, the avoidance event
`{D | Disjoint (C : Set _) D.arcSet}` is measurable. -/
theorem measurableSet_disjoint_arcSet {V : Type*} (C : Finset (V × V)) :
    MeasurableSet {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet} :=
  (ProbabilityTheory.measurableSet_disjoint_finset C).preimage measurable_arcSet

/-- Exact `ℝ≥0∞` two-sided finite arc cylinder probability under `binomialRandomMeasure V p` over
any vertex type `V`. -/
theorem binomialRandomMeasure_subset_inter_disjoint {V : Type*} (p : unitInterval)
    {B C : Finset (V × V)} (hB : (B : Set (V × V)) ⊆ offDiagSet V)
    (hC : (C : Set (V × V)) ⊆ offDiagSet V) (hBC : Disjoint B C) :
    binomialRandomMeasure V p
        {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet ∧ Disjoint (C : Set (V × V)) D.arcSet} =
      (toNNReal p : ℝ≥0∞) ^ #B * (toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  have hm : MeasurableSet
      {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet ∧ Disjoint (C : Set (V × V)) D.arcSet} :=
    (measurableSet_subset_arcSet B).inter (measurableSet_disjoint_arcSet C)
  rw [binomialRandomMeasure_apply p hm]
  exact ProbabilityTheory.setBernoulli_subset_inter_disjoint_finset p hB hC hBC

/-- Exact real two-sided finite arc cylinder probability under `binomialRandomMeasure V p` over any
vertex type `V`. -/
theorem binomialRandomMeasure_real_subset_inter_disjoint {V : Type*} (p : unitInterval)
    {B C : Finset (V × V)} (hB : (B : Set (V × V)) ⊆ offDiagSet V)
    (hC : (C : Set (V × V)) ⊆ offDiagSet V) (hBC : Disjoint B C) :
    (binomialRandomMeasure V p).real
        {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet ∧ Disjoint (C : Set (V × V)) D.arcSet} =
      (p : ℝ) ^ #B * (1 - (p : ℝ)) ^ #C := by
  rw [measureReal_def, binomialRandomMeasure_subset_inter_disjoint p hB hC hBC]
  simp

/-- Exact `ℝ≥0∞` finite arc-inclusion cylinder probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_subset_arcSet {V : Type*} (p : unitInterval) {B : Finset (V × V)}
    (hB : (B : Set (V × V)) ⊆ offDiagSet V) :
    binomialRandomMeasure V p {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet} =
      (toNNReal p : ℝ≥0∞) ^ #B := by
  have hC : ((∅ : Finset (V × V)) : Set (V × V)) ⊆ offDiagSet V := by simp
  simpa using binomialRandomMeasure_subset_inter_disjoint p hB hC (Finset.disjoint_empty_right B)

/-- Exact real finite arc-inclusion cylinder probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_real_subset_arcSet {V : Type*} (p : unitInterval)
    {B : Finset (V × V)} (hB : (B : Set (V × V)) ⊆ offDiagSet V) :
    (binomialRandomMeasure V p).real {D : Digraph V | (B : Set (V × V)) ⊆ D.arcSet} =
      (p : ℝ) ^ #B := by
  rw [measureReal_def, binomialRandomMeasure_subset_arcSet p hB]
  simp

/-- Exact `ℝ≥0∞` finite arc-avoidance cylinder probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_disjoint_arcSet {V : Type*} (p : unitInterval) {C : Finset (V × V)}
    (hC : (C : Set (V × V)) ⊆ offDiagSet V) :
    binomialRandomMeasure V p {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet} =
      (toNNReal (σ p) : ℝ≥0∞) ^ #C := by
  have hB : ((∅ : Finset (V × V)) : Set (V × V)) ⊆ offDiagSet V := by simp
  simpa using binomialRandomMeasure_subset_inter_disjoint p hB hC (Finset.disjoint_empty_left C)

/-- Exact real finite arc-avoidance cylinder probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_real_disjoint_arcSet {V : Type*} (p : unitInterval)
    {C : Finset (V × V)} (hC : (C : Set (V × V)) ⊆ offDiagSet V) :
    (binomialRandomMeasure V p).real {D : Digraph V | Disjoint (C : Set (V × V)) D.arcSet} =
      (1 - (p : ℝ)) ^ #C := by
  rw [measureReal_def, binomialRandomMeasure_disjoint_arcSet p hC]
  simp

private lemma preimage_ofArcSet_singleton {V : Type*} (D₀ : Digraph V) :
    (ofArcSet : Set (V × V) → Digraph V) ⁻¹' {D₀} = {D₀.arcSet} := by
  ext S
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h ▸ arcSet_ofArcSet S, fun h ↦ h.symm ▸ ofArcSet_arcSet D₀⟩

private lemma ncard_offDiagSet {V : Type*} [Fintype V] :
    (offDiagSet V).ncard = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have heq : offDiagSet V = ((Finset.univ : Finset V).offDiag : Set (V × V)) := by
    ext ⟨u, v⟩
    simp
  rw [heq, Set.ncard_coe_finset, Finset.offDiag_card, Finset.card_univ,
    Nat.mul_sub_left_distrib, mul_one]

private lemma arcSet_subset_offDiagSet_iff {V : Type*} {D : Digraph V} :
    D.arcSet ⊆ offDiagSet V ↔ D.IsLoopless := by
  simp only [Set.subset_def, mem_arcSet_iff, mem_offDiagSet_iff, isLoopless_iff]
  refine ⟨fun h v hv ↦ h (v, v) hv rfl, fun h ⟨u, v⟩ huv heq ↦ ?_⟩
  dsimp only at heq
  subst heq
  exact h u huv

/-- Singleton `ℝ≥0∞` point mass of a loopless digraph `D₀` under `binomialRandomMeasure V p` on a
finite vertex type `V`. -/
theorem binomialRandomMeasure_singleton_of_isLoopless {V : Type*} [Fintype V] (p : unitInterval)
    {D₀ : Digraph V} (hD : D₀.IsLoopless) :
    binomialRandomMeasure V p {D₀} =
      (toNNReal p : ℝ≥0∞) ^ D₀.arcCount *
        (toNNReal (σ p) : ℝ≥0∞) ^ (Fintype.card V * (Fintype.card V - 1) - D₀.arcCount) := by
  rw [binomialRandomMeasure_apply p (measurableSet_singleton D₀), preimage_ofArcSet_singleton]
  have hsub : D₀.arcSet ⊆ offDiagSet V := arcSet_subset_offDiagSet_iff.mpr hD
  rw [setBernoulli_singleton p hsub (Set.toFinite _), arcCount_def,
    Set.ncard_sdiff' hsub (Set.toFinite _), ncard_offDiagSet]

/-- Singleton `ℝ≥0∞` point mass of a non-loopless digraph `D₀` under `binomialRandomMeasure V p` on
a countable vertex type `V` vanishes. -/
theorem binomialRandomMeasure_singleton_of_not_isLoopless {V : Type*} [Countable V]
    (p : unitInterval) {D₀ : Digraph V} (hD : ¬ D₀.IsLoopless) :
    binomialRandomMeasure V p {D₀} = 0 := by
  rw [binomialRandomMeasure_apply p (measurableSet_singleton D₀), preimage_ofArcSet_singleton]
  exact setBernoulli_singleton_of_not_subset p (mt arcSet_subset_offDiagSet_iff.mp hD)

/-- Singleton real point mass of a loopless digraph `D₀` under `binomialRandomMeasure V p` on a
finite vertex type `V`. -/
theorem binomialRandomMeasure_real_singleton_of_isLoopless {V : Type*} [Fintype V]
    (p : unitInterval) {D₀ : Digraph V} (hD : D₀.IsLoopless) :
    (binomialRandomMeasure V p).real {D₀} =
      (p : ℝ) ^ D₀.arcCount *
        (1 - (p : ℝ)) ^ (Fintype.card V * (Fintype.card V - 1) - D₀.arcCount) := by
  rw [measureReal_def, binomialRandomMeasure_singleton_of_isLoopless p hD]
  simp

/-- Singleton real point mass of a non-loopless digraph `D₀` under `binomialRandomMeasure V p` on
a countable vertex type `V` vanishes. -/
theorem binomialRandomMeasure_real_singleton_of_not_isLoopless {V : Type*} [Countable V]
    (p : unitInterval) {D₀ : Digraph V} (hD : ¬ D₀.IsLoopless) :
    (binomialRandomMeasure V p).real {D₀} = 0 := by
  rw [measureReal_def, binomialRandomMeasure_singleton_of_not_isLoopless p hD, ENNReal.toReal_zero]

/-- Natural-number indicator of the directed arc `(e.1, e.2)` in `D`. -/
noncomputable def arcNatIndicator {V : Type*} (e : V × V) (D : Digraph V) : ℕ := by
  classical exact if D.Adj e.1 e.2 then 1 else 0

/-- Definitional unfolding of `Digraph.arcNatIndicator`. -/
theorem arcNatIndicator_def {V : Type*} (e : V × V) (D : Digraph V) :
    arcNatIndicator e D = by classical exact if D.Adj e.1 e.2 then 1 else 0 := rfl

/-- Evaluation of `arcNatIndicator e D` when `(e.1, e.2)` is an arc of `D`. -/
@[simp, grind =]
theorem arcNatIndicator_of_adj {V : Type*} {e : V × V} {D : Digraph V} (h : D.Adj e.1 e.2) :
    arcNatIndicator e D = 1 := by classical simp [arcNatIndicator_def, h]

/-- Evaluation of `arcNatIndicator e D` when `(e.1, e.2)` is not an arc of `D`. -/
@[simp, grind =]
theorem arcNatIndicator_of_not_adj {V : Type*} {e : V × V} {D : Digraph V} (h : ¬ D.Adj e.1 e.2) :
    arcNatIndicator e D = 0 := by classical simp [arcNatIndicator_def, h]

/-- `arcNatIndicator e` coincides with the set indicator of `{D : Digraph V | D.Adj e.1 e.2}`. -/
theorem arcNatIndicator_eq_indicator {V : Type*} (e : V × V) :
    arcNatIndicator e = {D : Digraph V | D.Adj e.1 e.2}.indicator (1 : Digraph V → ℕ) := by
  ext D; by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- `arcNatIndicator e D` is bounded above by `1`. -/
theorem arcNatIndicator_le_one {V : Type*} (e : V × V) (D : Digraph V) :
    arcNatIndicator e D ≤ 1 := by by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- `arcNatIndicator e` is measurable on `Digraph V`. -/
@[fun_prop]
theorem measurable_arcNatIndicator {V : Type*} (e : V × V) :
    Measurable (arcNatIndicator e : Digraph V → ℕ) := by
  rw [arcNatIndicator_eq_indicator]; exact measurable_const.indicator (measurableSet_adj e.1 e.2)

/-- Real-valued indicator of the directed arc `(e.1, e.2)` in `D`. -/
noncomputable def arcIndicator {V : Type*} (e : V × V) (D : Digraph V) : ℝ := by
  classical exact if D.Adj e.1 e.2 then 1 else 0

/-- Definitional unfolding of `Digraph.arcIndicator`. -/
theorem arcIndicator_def {V : Type*} (e : V × V) (D : Digraph V) :
    arcIndicator e D = by classical exact if D.Adj e.1 e.2 then 1 else 0 := rfl

/-- Evaluation of `arcIndicator e D` when `(e.1, e.2)` is an arc of `D`. -/
@[simp, grind =]
theorem arcIndicator_of_adj {V : Type*} {e : V × V} {D : Digraph V} (h : D.Adj e.1 e.2) :
    arcIndicator e D = 1 := by classical simp [arcIndicator_def, h]

/-- Evaluation of `arcIndicator e D` when `(e.1, e.2)` is not an arc of `D`. -/
@[simp, grind =]
theorem arcIndicator_of_not_adj {V : Type*} {e : V × V} {D : Digraph V} (h : ¬ D.Adj e.1 e.2) :
    arcIndicator e D = 0 := by classical simp [arcIndicator_def, h]

/-- `arcIndicator e` coincides with the set indicator of `{D : Digraph V | D.Adj e.1 e.2}`. -/
theorem arcIndicator_eq_indicator {V : Type*} (e : V × V) :
    arcIndicator e = {D : Digraph V | D.Adj e.1 e.2}.indicator (1 : Digraph V → ℝ) := by
  ext D; by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- Casting `arcNatIndicator e D` to `ℝ` equals `arcIndicator e D`. -/
@[simp]
theorem arcNatIndicator_cast {V : Type*} (e : V × V) (D : Digraph V) :
    (arcNatIndicator e D : ℝ) = arcIndicator e D := by by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- `arcIndicator e D` always lies in `[0, 1]`. -/
theorem arcIndicator_mem_Icc {V : Type*} (e : V × V) (D : Digraph V) :
    arcIndicator e D ∈ Set.Icc (0 : ℝ) 1 := by by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- `arcIndicator e` is measurable on `Digraph V`. -/
@[fun_prop]
theorem measurable_arcIndicator {V : Type*} (e : V × V) :
    Measurable (arcIndicator e : Digraph V → ℝ) := by
  rw [arcIndicator_eq_indicator]; exact measurable_one.indicator (measurableSet_adj e.1 e.2)

private lemma binomialRandomMeasure_eq_map_infinitePi (V : Type*) (p : unitInterval) :
    binomialRandomMeasure V p =
      (Measure.infinitePi fun e : V × V ↦ Ber(e ∈ offDiagSet V, False, p)).map
        (fun q : V × V → Prop ↦ ofArcSet {e | q e}) := by
  rw [binomialRandomMeasure_def, setBernoulli_eq_map,
    Measure.map_map measurable_ofArcSet measurable_setOfPred]
  rfl

/-- For every non-diagonal pair `e.1 ≠ e.2`, `arcNatIndicator e` follows `Ber(1, 0, p)` under
`binomialRandomMeasure V p` (no countability or finiteness required). -/
theorem hasLaw_arcNatIndicator_bernoulli {V : Type*} (p : unitInterval) {e : V × V}
    (he : e.1 ≠ e.2) :
    HasLaw (arcNatIndicator e) Ber((1 : ℕ), 0, p) (binomialRandomMeasure V p) := by
  classical
  let g : Prop → ℕ := fun b ↦ if b then 1 else 0
  let φ : (V × V → Prop) → Digraph V := fun q ↦ ofArcSet {x | q x}
  have hφ : Measurable φ := measurable_ofArcSet.comp measurable_setOfPred
  have hcomp : arcNatIndicator e ∘ φ = g ∘ (fun q : V × V → Prop ↦ q e) := by
    ext q
    change arcNatIndicator e (ofArcSet {x | q x}) = if q e then 1 else 0
    by_cases hq : q e <;> simp [hq]
  refine ⟨(measurable_arcNatIndicator e).aemeasurable, ?_⟩
  have hg : Measurable g := Measurable.of_discrete
  rw [binomialRandomMeasure_eq_map_infinitePi,
    Measure.map_map (measurable_arcNatIndicator e) hφ, hcomp,
    ← Measure.map_map hg (measurable_pi_apply e), Measure.infinitePi_map_eval]
  have he_mem : (e ∈ offDiagSet V) = True := eq_true he
  rw [he_mem, map_bernoulliMeasure' True False hg p]
  simp [g]

/-- For every non-diagonal pair `e.1 ≠ e.2`, `arcIndicator e` follows `Ber((1 : ℝ), 0, p)` under
`binomialRandomMeasure V p` (no countability or finiteness required). -/
theorem hasLaw_arcIndicator_bernoulli {V : Type*} (p : unitInterval) {e : V × V}
    (he : e.1 ≠ e.2) :
    HasLaw (arcIndicator e) Ber((1 : ℝ), 0, p) (binomialRandomMeasure V p) := by
  have hcast : (Nat.cast : ℕ → ℝ) ∘ arcNatIndicator e = arcIndicator e := by
    ext D; simp
  simpa only [hcast] using
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).comp
      (hasLaw_arcNatIndicator_bernoulli p he)

/-- **Mutual independence of off-diagonal arc indicators (`ℕ`-valued)**: on an arbitrary vertex
type `V`, the indicators `(arcNatIndicator e.1)_{e : {e : V × V // e.1 ≠ e.2}}` are mutually
independent under `binomialRandomMeasure V p`. -/
theorem iIndepFun_arcNatIndicator (V : Type*) (p : unitInterval) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) (D : Digraph V) ↦ arcNatIndicator e.val D)
      (binomialRandomMeasure V p) := by
  classical
  let μ : Measure (V × V → Prop) :=
    Measure.infinitePi fun e : V × V ↦ Ber(e ∈ offDiagSet V, False, p)
  let φ : (V × V → Prop) → Digraph V := fun q ↦ ofArcSet {x | q x}
  let g : Prop → ℕ := fun b ↦ if b then 1 else 0
  have hφ : Measurable φ := measurable_ofArcSet.comp measurable_setOfPred
  have hind_sub : iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) (q : V × V → Prop) ↦ g (q e.val))
      μ :=
    (iIndepFun_infinitePi (P := fun e : V × V ↦ Ber(e ∈ offDiagSet V, False, p))
      (X := fun _ ↦ g) (fun _ ↦ Measurable.of_discrete)).precomp Subtype.val_injective
  have hpre : ∀ (e : {e : V × V // e.1 ≠ e.2}) (s : Set ℕ),
      φ ⁻¹' (arcNatIndicator e.val ⁻¹' s) = (fun q : V × V → Prop ↦ g (q e.val)) ⁻¹' s := by
    intro e s
    ext q
    simp only [Set.mem_preimage, φ, g]
    by_cases hq : q e.val <;> simp [hq]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rw [binomialRandomMeasure_eq_map_infinitePi]
  change (μ.map φ) (⋂ e ∈ S, arcNatIndicator e.val ⁻¹' sets e) =
    ∏ e ∈ S, (μ.map φ) (arcNatIndicator e.val ⁻¹' sets e)
  rw [Measure.map_apply hφ (S.measurableSet_biInter fun e he ↦
      (measurable_arcNatIndicator e.val) (hsets e he)),
    Set.preimage_iInter₂]
  simp_rw [hpre]
  rw [hind_sub.measure_inter_preimage_eq_mul S (fun e _ ↦ hsets e ‹_›)]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [← hpre e (sets e),
    ← Measure.map_apply hφ ((measurable_arcNatIndicator e.val) (hsets e he))]

/-- **Mutual independence of off-diagonal arc indicators (`ℝ`-valued)**: on an arbitrary vertex
type `V`, the indicators `(arcIndicator e.1)_{e : {e : V × V // e.1 ≠ e.2}}` are mutually
independent under `binomialRandomMeasure V p`. -/
theorem iIndepFun_arcIndicator (V : Type*) (p : unitInterval) :
    iIndepFun (fun (e : {e : V × V // e.1 ≠ e.2}) (D : Digraph V) ↦ arcIndicator e.val D)
      (binomialRandomMeasure V p) := by
  simpa only [Function.comp_def, arcNatIndicator_cast] using
    (iIndepFun_arcNatIndicator V p).comp (fun _ ↦ (Nat.cast : ℕ → ℝ))
      (fun _ ↦ Measurable.of_discrete)

end EquivarianceCylindersIndicators

/-! ### 3. Triangular Arc Partitions and Binomial Laws for Forward/Backward Counts -/

section TriangularCounts

/-- Upper-triangular vertex pairs `{(u, v) | u < v}` on a finite linearly ordered vertex type `V`.
-/
def upperTriangularPairs (V : Type*) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter (fun e ↦ e.1 < e.2)

/-- Definitional unfolding of `Digraph.upperTriangularPairs`. -/
theorem upperTriangularPairs_def (V : Type*) [Fintype V] [LinearOrder V] :
    upperTriangularPairs V = (Finset.univ : Finset (V × V)).filter (fun e ↦ e.1 < e.2) := rfl

/-- Membership characterization for `Digraph.upperTriangularPairs`. -/
@[simp, grind =]
theorem mem_upperTriangularPairs_iff {V : Type*} [Fintype V] [LinearOrder V] {e : V × V} :
    e ∈ upperTriangularPairs V ↔ e.1 < e.2 := by simp [upperTriangularPairs_def]

/-- Lower-triangular vertex pairs `{(u, v) | v < u}` on a finite linearly ordered vertex type `V`.
-/
def lowerTriangularPairs (V : Type*) [Fintype V] [LinearOrder V] : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter (fun e ↦ e.2 < e.1)

/-- Definitional unfolding of `Digraph.lowerTriangularPairs`. -/
theorem lowerTriangularPairs_def (V : Type*) [Fintype V] [LinearOrder V] :
    lowerTriangularPairs V = (Finset.univ : Finset (V × V)).filter (fun e ↦ e.2 < e.1) := rfl

/-- Membership characterization for `Digraph.lowerTriangularPairs`. -/
@[simp, grind =]
theorem mem_lowerTriangularPairs_iff {V : Type*} [Fintype V] [LinearOrder V] {e : V × V} :
    e ∈ lowerTriangularPairs V ↔ e.2 < e.1 := by simp [lowerTriangularPairs_def]

/-- `upperTriangularPairs V` and `lowerTriangularPairs V` are disjoint. -/
theorem disjoint_upperTriangularPairs_lowerTriangularPairs (V : Type*) [Fintype V]
    [LinearOrder V] : Disjoint (upperTriangularPairs V) (lowerTriangularPairs V) :=
  Finset.disjoint_left.mpr fun _ hup hlo ↦
    lt_asymm (mem_upperTriangularPairs_iff.mp hup) (mem_lowerTriangularPairs_iff.mp hlo)

/-- `upperTriangularPairs V` and `lowerTriangularPairs V` partition `Finset.univ.offDiag`. -/
theorem upperTriangularPairs_union_lowerTriangularPairs (V : Type*) [Fintype V] [LinearOrder V] :
    upperTriangularPairs V ∪ lowerTriangularPairs V = (Finset.univ : Finset V).offDiag := by
  ext ⟨u, v⟩
  simp only [Finset.mem_union, mem_upperTriangularPairs_iff, mem_lowerTriangularPairs_iff,
    Finset.mem_offDiag, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim ne_of_lt (ne_of_gt ·), lt_or_gt_of_ne⟩

/-- Identity `2 * n.choose 2 = n * (n - 1)` for all `n : ℕ`. -/
theorem two_mul_choose_two_eq (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases k <;> simp [mul_add, add_mul, mul_comm]; ring

private lemma card_upperTriangularPairs_eq_card_lowerTriangularPairs (V : Type*) [Fintype V]
    [LinearOrder V] :
    #(upperTriangularPairs V) = #(lowerTriangularPairs V) := by
  refine Finset.card_bij (fun e _ ↦ e.swap) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
    fun e he ↦ ⟨e.swap, ?_, by simp⟩
  · simpa using mem_upperTriangularPairs_iff.mp he
  · simpa using mem_lowerTriangularPairs_iff.mp he

/-- The cardinality of `upperTriangularPairs V` equals `(Fintype.card V).choose 2`. -/
@[simp]
theorem card_upperTriangularPairs (V : Type*) [Fintype V] [LinearOrder V] :
    #(upperTriangularPairs V) = (Fintype.card V).choose 2 := by
  have hunion := congrArg Finset.card (upperTriangularPairs_union_lowerTriangularPairs V)
  have hsub : Fintype.card V * Fintype.card V - Fintype.card V =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [Finset.card_union_of_disjoint (disjoint_upperTriangularPairs_lowerTriangularPairs V),
    ← card_upperTriangularPairs_eq_card_lowerTriangularPairs V, ← two_mul, Finset.offDiag_card,
    Finset.card_univ, hsub, ← two_mul_choose_two_eq] at hunion
  omega

/-- The cardinality of `lowerTriangularPairs V` equals `(Fintype.card V).choose 2`. -/
@[simp]
theorem card_lowerTriangularPairs (V : Type*) [Fintype V] [LinearOrder V] :
    #(lowerTriangularPairs V) = (Fintype.card V).choose 2 := by
  rw [← card_upperTriangularPairs_eq_card_lowerTriangularPairs V, card_upperTriangularPairs]

private lemma sum_arcNatIndicator_eq_card_filter {V : Type*} (T : Finset (V × V))
    (D : Digraph V) :
    ∑ e ∈ T, arcNatIndicator e D = by classical exact #(T.filter fun e ↦ D.Adj e.1 e.2) := by
  classical
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : D.Adj e.1 e.2 <;> simp [h]

/-- Decomposition of `D.forwardArcCount id` as the sum of `arcNatIndicator e D` over
`upperTriangularPairs V`. -/
theorem forwardArcCount_id_eq_sum_arcNatIndicator {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    D.forwardArcCount id = ∑ e ∈ upperTriangularPairs V, arcNatIndicator e D := by
  classical
  rw [forwardArcCount_eq_card_filter, sum_arcNatIndicator_eq_card_filter]
  congr 1; ext ⟨u, v⟩; simp [and_comm]

/-- Decomposition of `D.backwardArcCount id` as the sum of `arcNatIndicator e D` over
`lowerTriangularPairs V`. -/
theorem backwardArcCount_id_eq_sum_arcNatIndicator {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    D.backwardArcCount id = ∑ e ∈ lowerTriangularPairs V, arcNatIndicator e D := by
  classical
  rw [backwardArcCount_eq_card_filter, sum_arcNatIndicator_eq_card_filter]
  congr 1; ext ⟨u, v⟩; simp [and_comm]

/-- Real-cast decomposition of `D.forwardArcCount id` as the sum of `arcIndicator e D` over
`upperTriangularPairs V`. -/
theorem cast_forwardArcCount_id_eq_sum_arcIndicator {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    (D.forwardArcCount id : ℝ) = ∑ e ∈ upperTriangularPairs V, arcIndicator e D := by
  rw [forwardArcCount_id_eq_sum_arcNatIndicator, Nat.cast_sum]
  simp only [arcNatIndicator_cast]

/-- Real-cast decomposition of `D.backwardArcCount id` as the sum of `arcIndicator e D` over
`lowerTriangularPairs V`. -/
theorem cast_backwardArcCount_id_eq_sum_arcIndicator {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) :
    (D.backwardArcCount id : ℝ) = ∑ e ∈ lowerTriangularPairs V, arcIndicator e D := by
  rw [backwardArcCount_id_eq_sum_arcNatIndicator, Nat.cast_sum]
  simp only [arcNatIndicator_cast]

/-- `fun D : Digraph V ↦ D.forwardArcCount id` is measurable on `Digraph V`. -/
@[fun_prop]
theorem measurable_forwardArcCount_id (V : Type*) [Finite V] [LinearOrder V] :
    Measurable (fun D : Digraph V ↦ D.forwardArcCount id) := by
  cases nonempty_fintype V
  simp_rw [forwardArcCount_id_eq_sum_arcNatIndicator]
  exact Finset.measurable_sum _ fun e _ ↦ measurable_arcNatIndicator e

/-- `fun D : Digraph V ↦ D.backwardArcCount id` is measurable on `Digraph V`. -/
@[fun_prop]
theorem measurable_backwardArcCount_id (V : Type*) [Finite V] [LinearOrder V] :
    Measurable (fun D : Digraph V ↦ D.backwardArcCount id) := by
  cases nonempty_fintype V
  simp_rw [backwardArcCount_id_eq_sum_arcNatIndicator]
  exact Finset.measurable_sum _ fun e _ ↦ measurable_arcNatIndicator e

private lemma sum_subtype_arcNatIndicator {V : Type*} [DecidableEq V] (T : Finset (V × V))
    (hT : (T : Set (V × V)) ⊆ offDiagSet V) (D : Digraph V) :
    (∑ e : (T.subtype (fun e : V × V ↦ e.1 ≠ e.2)), arcNatIndicator e.val.val D) =
      ∑ e ∈ T, arcNatIndicator e D := by
  rw [Finset.sum_coe_sort (T.subtype (fun e : V × V ↦ e.1 ≠ e.2))
    (fun e ↦ arcNatIndicator e.val D)]
  exact Finset.sum_bij (fun e _ ↦ e.val) (fun _ he ↦ Finset.mem_subtype.mp he)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, hT he⟩, Finset.mem_subtype.mpr he, rfl⟩) (fun _ _ ↦ rfl)

/-- **Independence of forward and backward arc counts (`ℕ`-valued)**: under
`binomialRandomMeasure V p` on `[Finite V] [LinearOrder V]`, `D.forwardArcCount id` and
`D.backwardArcCount id` are independent random variables. -/
theorem indepFun_forwardArcCount_backwardArcCount {V : Type*} [Finite V] [LinearOrder V]
    (p : unitInterval) :
    IndepFun (fun D : Digraph V ↦ D.forwardArcCount id)
      (fun D : Digraph V ↦ D.backwardArcCount id) (binomialRandomMeasure V p) := by
  classical
  cases nonempty_fintype V
  let S_up := (upperTriangularPairs V).subtype (fun e : V × V ↦ e.1 ≠ e.2)
  let S_lo := (lowerTriangularPairs V).subtype (fun e : V × V ↦ e.1 ≠ e.2)
  have hdisj : Disjoint S_up S_lo := Finset.disjoint_left.mpr fun e h1 h2 ↦
    Finset.disjoint_left.mp (disjoint_upperTriangularPairs_lowerTriangularPairs V)
      (Finset.mem_subtype.mp h1) (Finset.mem_subtype.mp h2)
  have hcomp := ((iIndepFun_arcNatIndicator V p).indepFun_finset S_up S_lo hdisj
    (fun e ↦ measurable_arcNatIndicator e.val)).comp
    (φ := fun z : S_up → ℕ ↦ ∑ e : S_up, z e) (ψ := fun z : S_lo → ℕ ↦ ∑ e : S_lo, z e)
    Measurable.of_discrete Measurable.of_discrete
  have hfwd : (fun z : S_up → ℕ ↦ ∑ e : S_up, z e) ∘
      (fun D (e : S_up) ↦ arcNatIndicator e.val.val D) = fun D ↦ D.forwardArcCount id := by
    ext D; rw [Function.comp_apply, sum_subtype_arcNatIndicator (upperTriangularPairs V)
      (fun _ he ↦ ne_of_lt (mem_upperTriangularPairs_iff.mp he)),
      forwardArcCount_id_eq_sum_arcNatIndicator]
  have hbwd : (fun z : S_lo → ℕ ↦ ∑ e : S_lo, z e) ∘
      (fun D (e : S_lo) ↦ arcNatIndicator e.val.val D) = fun D ↦ D.backwardArcCount id := by
    ext D; rw [Function.comp_apply, sum_subtype_arcNatIndicator (lowerTriangularPairs V)
      (fun _ he ↦ ne_of_gt (mem_lowerTriangularPairs_iff.mp he)),
      backwardArcCount_id_eq_sum_arcNatIndicator]
  rwa [hfwd, hbwd] at hcomp

/-- **Independence of forward and backward arc counts (`ℝ`-valued)**: under
`binomialRandomMeasure V p` on `[Finite V] [LinearOrder V]`, `(D.forwardArcCount id : ℝ)` and
`(D.backwardArcCount id : ℝ)` are independent random variables. -/
theorem indepFun_cast_forwardArcCount_backwardArcCount {V : Type*} [Finite V] [LinearOrder V]
    (p : unitInterval) :
    IndepFun (fun D : Digraph V ↦ (D.forwardArcCount id : ℝ))
      (fun D : Digraph V ↦ (D.backwardArcCount id : ℝ)) (binomialRandomMeasure V p) :=
  (indepFun_forwardArcCount_backwardArcCount p).comp
    Measurable.of_discrete Measurable.of_discrete

private lemma hasLaw_sum_arcNatIndicator_binomial {V : Type*} (p : unitInterval)
    (T : Finset (V × V)) (hT : (T : Set (V × V)) ⊆ offDiagSet V) :
    HasLaw (fun D : Digraph V ↦ ∑ e ∈ T, arcNatIndicator e D) Bin(#T, p)
      (binomialRandomMeasure V p) := by
  let ιT : T → {e : V × V // e.1 ≠ e.2} := fun e ↦ ⟨e.val, hT e.property⟩
  have hind := (iIndepFun_arcNatIndicator V p).precomp
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) : Function.Injective ιT)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind
    fun e : T ↦ hasLaw_arcNatIndicator_bernoulli p (hT e.property)
  have heq : (fun D : Digraph V ↦ ∑ e : T, arcNatIndicator e.val D) =
      fun D : Digraph V ↦ ∑ e ∈ T, arcNatIndicator e D := by
    ext D; exact Finset.sum_coe_sort T (fun e ↦ arcNatIndicator e D)
  rwa [heq, Fintype.card_coe] at hsum

/-- **Binomial law for forward arc count (`ℕ`-valued)**: under `binomialRandomMeasure V p` on
`[Fintype V] [LinearOrder V]`, `D.forwardArcCount id` follows `Bin((Fintype.card V).choose 2, p)`.
-/
theorem hasLaw_forwardArcCount_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ D.forwardArcCount id)
      Bin((Fintype.card V).choose 2, p) (binomialRandomMeasure V p) := by
  have h := hasLaw_sum_arcNatIndicator_binomial p (upperTriangularPairs V)
    fun _ he ↦ ne_of_lt (mem_upperTriangularPairs_iff.mp he)
  simp_rw [← forwardArcCount_id_eq_sum_arcNatIndicator, card_upperTriangularPairs] at h
  exact h

/-- **Binomial law for backward arc count (`ℕ`-valued)**: under `binomialRandomMeasure V p` on
`[Fintype V] [LinearOrder V]`, `D.backwardArcCount id` follows `Bin((Fintype.card V).choose 2, p)`.
-/
theorem hasLaw_backwardArcCount_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ D.backwardArcCount id)
      Bin((Fintype.card V).choose 2, p) (binomialRandomMeasure V p) := by
  have h := hasLaw_sum_arcNatIndicator_binomial p (lowerTriangularPairs V)
    fun _ he ↦ ne_of_gt (mem_lowerTriangularPairs_iff.mp he)
  simp_rw [← backwardArcCount_id_eq_sum_arcNatIndicator, card_lowerTriangularPairs] at h
  exact h

/-- **Binomial law for forward arc count (`ℝ`-valued)**: under `binomialRandomMeasure V p` on
`[Fintype V] [LinearOrder V]`, `(D.forwardArcCount id : ℝ)` follows
`Bin(ℝ, (Fintype.card V).choose 2, p)`. -/
theorem hasLaw_cast_forwardArcCount_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ (D.forwardArcCount id : ℝ))
      Bin(ℝ, (Fintype.card V).choose 2, p) (binomialRandomMeasure V p) :=
  HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩ (hasLaw_forwardArcCount_binomial p)

/-- **Binomial law for backward arc count (`ℝ`-valued)**: under `binomialRandomMeasure V p` on
`[Fintype V] [LinearOrder V]`, `(D.backwardArcCount id : ℝ)` follows
`Bin(ℝ, (Fintype.card V).choose 2, p)`. -/
theorem hasLaw_cast_backwardArcCount_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ (D.backwardArcCount id : ℝ))
      Bin(ℝ, (Fintype.card V).choose 2, p) (binomialRandomMeasure V p) :=
  HasLaw.comp ⟨Measurable.of_discrete.aemeasurable, rfl⟩ (hasLaw_backwardArcCount_binomial p)

/-- **Permutation binomial law for forward arc count (`ℕ`-valued)**: for any vertex permutation
`π : Equiv.Perm V`, `D.forwardArcCount π` follows `Bin((Fintype.card V).choose 2, p)` under
`binomialRandomMeasure V p`. -/
theorem hasLaw_forwardArcCount_perm_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (π : Equiv.Perm V) (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ D.forwardArcCount π)
      Bin((Fintype.card V).choose 2, p) (binomialRandomMeasure V p) := by
  simpa only [Function.comp_def, forwardArcCount_mapEquiv_id] using
    (hasLaw_forwardArcCount_binomial p).comp
      (measurePreserving_mapEquiv_binomialRandomMeasure π p).hasLaw

/-- **Permutation binomial law for backward arc count (`ℕ`-valued)**: for any vertex permutation
`π : Equiv.Perm V`, `D.backwardArcCount π` follows `Bin((Fintype.card V).choose 2, p)` under
`binomialRandomMeasure V p`. -/
theorem hasLaw_backwardArcCount_perm_binomial {V : Type*} [Fintype V] [LinearOrder V]
    (π : Equiv.Perm V) (p : unitInterval) :
    HasLaw (fun D : Digraph V ↦ D.backwardArcCount π)
      Bin((Fintype.card V).choose 2, p) (binomialRandomMeasure V p) := by
  simpa only [Function.comp_def, backwardArcCount_mapEquiv_id] using
    (hasLaw_backwardArcCount_binomial p).comp
      (measurePreserving_mapEquiv_binomialRandomMeasure π p).hasLaw

/-- Expected forward arc count under `binomialRandomMeasure V p` is
`p * ((Fintype.card V).choose 2 : ℝ)`. -/
theorem integral_forwardArcCount_binomialRandomMeasure {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    ∫ D, (D.forwardArcCount id : ℝ) ∂binomialRandomMeasure V p =
      (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) :=
  integral_of_hasLaw_binomial (hasLaw_cast_forwardArcCount_binomial p)

/-- Expected backward arc count under `binomialRandomMeasure V p` is
`p * ((Fintype.card V).choose 2 : ℝ)`. -/
theorem integral_backwardArcCount_binomialRandomMeasure {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    ∫ D, (D.backwardArcCount id : ℝ) ∂binomialRandomMeasure V p =
      (p : ℝ) * ((Fintype.card V).choose 2 : ℝ) :=
  integral_of_hasLaw_binomial (hasLaw_cast_backwardArcCount_binomial p)

/-- Variance of `D.forwardArcCount id` under `binomialRandomMeasure V p` is
`p * (1 - p) * ((Fintype.card V).choose 2 : ℝ)`. -/
theorem variance_forwardArcCount_binomialRandomMeasure {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    Var[fun D : Digraph V ↦ (D.forwardArcCount id : ℝ); binomialRandomMeasure V p] =
      (p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V).choose 2 : ℝ) :=
  TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_cast_forwardArcCount_binomial p)

/-- Variance of `D.backwardArcCount id` under `binomialRandomMeasure V p` is
`p * (1 - p) * ((Fintype.card V).choose 2 : ℝ)`. -/
theorem variance_backwardArcCount_binomialRandomMeasure {V : Type*} [Fintype V] [LinearOrder V]
    (p : unitInterval) :
    Var[fun D : Digraph V ↦ (D.backwardArcCount id : ℝ); binomialRandomMeasure V p] =
      (p : ℝ) * (1 - (p : ℝ)) * ((Fintype.card V).choose 2 : ℝ) :=
  TauCeti.Probability.variance_of_hasLaw_binomial (hasLaw_cast_backwardArcCount_binomial p)

end TriangularCounts

/-! ### 4. Concrete Non-Vacuity Witnesses on `Fin 2` and `Fin 3` at `p = 1 / 2` -/

section Witnesses

/-- Non-vacuity witness on `Fin 2` at `p = 1 / 2`: `Fin 2` is nontrivial, the single-arc loopless
digraph `ofArcSet {(0, 1)}` has singleton mass `1 / 4`, the looped complete digraph `⊤` has
singleton mass `0`, and both `forwardArcCount id` and `backwardArcCount id` have expectation
`1 / 2`. -/
theorem exists_fin_two_binomialRandomMeasure_half_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial (Fin 2) ∧
      (binomialRandomMeasure (Fin 2) half).real {ofArcSet {(0, 1)}} = 1 / 4 ∧
      (binomialRandomMeasure (Fin 2) half).real {(⊤ : Digraph (Fin 2))} = 0 ∧
      (∫ D, (D.forwardArcCount id : ℝ) ∂binomialRandomMeasure (Fin 2) half) = 1 / 2 ∧
      (∫ D, (D.backwardArcCount id : ℝ) ∂binomialRandomMeasure (Fin 2) half) = 1 / 2 := by
  intro half
  let D₁ : Digraph (Fin 2) := ofArcSet {(0, 1)}
  have hloop₁ : D₁.IsLoopless := by
    intro v hv
    fin_cases v <;> simp [D₁] at hv
  have harc₁ : D₁.arcCount = 1 := by
    rw [arcCount_def]
    change (ofArcSet ({(0, 1)} : Set (Fin 2 × Fin 2))).arcSet.ncard = 1
    rw [arcSet_ofArcSet, Set.ncard_singleton]
  have hnot_top : ¬ (⊤ : Digraph (Fin 2)).IsLoopless := fun h ↦ h 0 trivial
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [binomialRandomMeasure_real_singleton_of_isLoopless half hloop₁, harc₁, Fintype.card_fin]
    norm_num [half]
  · rw [binomialRandomMeasure_real_singleton_of_not_isLoopless half hnot_top]
  · rw [integral_forwardArcCount_binomialRandomMeasure, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · rw [integral_backwardArcCount_binomialRandomMeasure, Fintype.card_fin]
    norm_num [half, Nat.choose]

/-- Non-vacuity witness on `Fin 3` at `p = 1 / 2`: `Fin 3` is nontrivial, the directed 3-cycle
`C₃ = ofArcSet {(0, 1), (1, 2), (2, 0)}` has singleton mass `1 / 64`, cyclic digraphs have positive
probability (at least `1 / 8` from the 3-cycle cylinder and strictly positive even restricted to
loopless digraphs), and both `forwardArcCount id` and `backwardArcCount id` have expectation `3 / 2`
and variance `3 / 4`. -/
theorem exists_fin_three_binomialRandomMeasure_half_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial (Fin 3) ∧
      (binomialRandomMeasure (Fin 3) half).real {ofArcSet {(0, 1), (1, 2), (2, 0)}} = 1 / 64 ∧
      1 / 8 ≤ (binomialRandomMeasure (Fin 3) half).real {D : Digraph (Fin 3) | ¬ D.IsAcyclic} ∧
      0 < (binomialRandomMeasure (Fin 3) half).real
        {D : Digraph (Fin 3) | D.IsLoopless ∧ ¬ D.IsAcyclic} ∧
      (∫ D, (D.forwardArcCount id : ℝ) ∂binomialRandomMeasure (Fin 3) half) = 3 / 2 ∧
      (∫ D, (D.backwardArcCount id : ℝ) ∂binomialRandomMeasure (Fin 3) half) = 3 / 2 ∧
      Var[fun D : Digraph (Fin 3) ↦ (D.forwardArcCount id : ℝ);
        binomialRandomMeasure (Fin 3) half] = 3 / 4 := by
  intro half
  let B : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}
  let C₃ : Digraph (Fin 3) := ofArcSet (B : Set (Fin 3 × Fin 3))
  have hB_off : (B : Set (Fin 3 × Fin 3)) ⊆ offDiagSet (Fin 3) := by
    rintro ⟨u, v⟩ hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, B] at hmem
    rcases hmem with h | h | h <;> simp [h]
  have hC₃_eq : C₃ = ofArcSet {(0, 1), (1, 2), (2, 0)} := by dsimp only [C₃, B]; simp
  have hC₃_loop : C₃.IsLoopless := fun v hv ↦ hB_off (ofArcSet_adj _ v v |>.mp hv) rfl
  have hC₃_arc : C₃.arcCount = 3 := by
    rw [arcCount_def]; dsimp only [C₃]; rw [arcSet_ofArcSet, Set.ncard_coe_finset]; decide
  have hcyl_sub : {D : Digraph (Fin 3) | (B : Set (Fin 3 × Fin 3)) ⊆ D.arcSet} ⊆
      {D : Digraph (Fin 3) | ¬ D.IsAcyclic} := by
    intro D hD hacyc
    have h01 : D.Adj 0 1 := hD (show ((0, 1) : Fin 3 × Fin 3) ∈ (B : Set _) by simp [B])
    have h12 : D.Adj 1 2 := hD (show ((1, 2) : Fin 3 × Fin 3) ∈ (B : Set _) by simp [B])
    have h20 : D.Adj 2 0 := hD (show ((2, 0) : Fin 3 × Fin 3) ∈ (B : Set _) by simp [B])
    exact hacyc 0 (((Relation.TransGen.single h01).tail h12).tail h20)
  have hC₃_not_acyc : ¬ C₃.IsAcyclic := hcyl_sub (by simp [C₃])
  have hcardB : #B = 3 := by decide
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hC₃_eq, binomialRandomMeasure_real_singleton_of_isLoopless half hC₃_loop, hC₃_arc,
      Fintype.card_fin]
    norm_num [half]
  · calc (1 / 8 : ℝ)
        = (half : ℝ) ^ #B := by rw [hcardB]; norm_num [half]
      _ = (binomialRandomMeasure (Fin 3) half).real
            {D : Digraph (Fin 3) | (B : Set (Fin 3 × Fin 3)) ⊆ D.arcSet} :=
          (binomialRandomMeasure_real_subset_arcSet half hB_off).symm
      _ ≤ (binomialRandomMeasure (Fin 3) half).real {D : Digraph (Fin 3) | ¬ D.IsAcyclic} :=
          measureReal_mono hcyl_sub (measure_ne_top _ _)
  · have hsing_sub : {C₃} ⊆ {D : Digraph (Fin 3) | D.IsLoopless ∧ ¬ D.IsAcyclic} := by
      intro D hD; rw [Set.mem_singleton_iff] at hD; exact hD ▸ ⟨hC₃_loop, hC₃_not_acyc⟩
    have hsing_pos : 0 < (binomialRandomMeasure (Fin 3) half).real {C₃} := by
      rw [binomialRandomMeasure_real_singleton_of_isLoopless half hC₃_loop, hC₃_arc,
        Fintype.card_fin]
      norm_num [half]
    exact hsing_pos.trans_le (measureReal_mono hsing_sub (measure_ne_top _ _))
  · rw [integral_forwardArcCount_binomialRandomMeasure, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · rw [integral_backwardArcCount_binomialRandomMeasure, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · rw [variance_forwardArcCount_binomialRandomMeasure, Fintype.card_fin]
    norm_num [half, Nat.choose]

end Witnesses

end Digraph
