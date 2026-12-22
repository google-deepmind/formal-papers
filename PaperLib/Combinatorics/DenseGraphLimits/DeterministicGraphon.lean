module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Infinite

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.DenseGraphLimits.AEEqFun.Basic
import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Infinite.Sampling
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Deterministic Graphons and Graphon Representation by Symmetric Relations

A **deterministic** (or `0`-`1`-valued) graphon on a probability space `(Ω, μ)` is a graphon `W`
taking values in `{0, 1}` almost everywhere with respect to `μ.prod μ`. Every measurable
symmetric relation `E ⊆ Ω × Ω` defines a canonical `0`-`1`-valued graphon `Graphon.ofRel`, whose
infinite `W`-random graph law `infiniteSampleLaw` coincides with pushing forward the i.i.d.
vertex-sampling product measure `Measure.infinitePi (fun _ ↦ μ)` along the relation-graph map
`x ↦ SimpleGraph.fromRel (fun i j ↦ (x i, x j) ∈ E)`. Conversely, on a standard Borel space with
an atomless probability measure (`NullSingletonClass μ`), every deterministic graphon agrees
`(μ.prod μ)`-almost everywhere — and hence shares its infinite sampling law — with `Graphon.ofRel`
for an irreflexive, symmetric, measurable relation `E`.

## Main declarations

- `TauCeti.DenseGraphLimits.Graphon.ofRel`, `TauCeti.DenseGraphLimits.Graphon.ofRel_def`,
  `TauCeti.DenseGraphLimits.Graphon.ofRel_apply`,
  `TauCeti.DenseGraphLimits.Graphon.ofRel_eq_one_iff`,
  `TauCeti.DenseGraphLimits.Graphon.ofRel_eq_zero_iff`:
  indicator graphon of a measurable symmetric relation and its evaluation API.
- `TauCeti.DenseGraphLimits.Graphon.IsDeterministic`,
  `TauCeti.DenseGraphLimits.Graphon.isDeterministic_def`,
  `TauCeti.DenseGraphLimits.Graphon.isDeterministic_iff`,
  `TauCeti.DenseGraphLimits.Graphon.isDeterministic_ofRel`:
  almost-everywhere `{0, 1}`-valuedness predicate and verification for relation graphons.
- `SimpleGraph.measurable_fromRel_mem`,
  `TauCeti.DenseGraphLimits.sampleMass_ofRel`,
  `TauCeti.DenseGraphLimits.infiniteSampleLaw_ofRel_restrictFin_eq`,
  `TauCeti.DenseGraphLimits.infiniteSampleLaw_ofRel_eq_map_infinitePi`:
  cylinder probabilities and identification of the infinite sampling law of a relation graphon
  with the pushforward of `Measure.infinitePi (fun _ ↦ μ)` via `SimpleGraph.fromRel`.
- `TauCeti.DenseGraphLimits.infiniteSampleLaw_eq_of_ae_eq`,
  `TauCeti.DenseGraphLimits.Graphon.IsDeterministic.exists_rel_infiniteSampleLaw_eq`:
  almost-everywhere invariance of the infinite sampling law and representation of any
  deterministic graphon on an atomless standard Borel space by an irreflexive measurable symmetric
  relation.

## Source correspondence

- Literature references:
  - L. Lovász, *Large Networks and Graph Limits*, AMS Colloquium Publications 60 (2012), §§7, 10.
  - S. Janson, *Graphons, cut norm and distance, couplings and rearrangements*, NYJM Monographs 4
    (2013), §§6--7.

## References

* F. V. Petrov, A. M. Vershik, *Uncountable Graphs and Invariant Measures on the Set of
  Universal Countable Graphs*, arXiv:0804.3386 (2008) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory Set

open scoped ENNReal unitInterval

namespace TauCeti.DenseGraphLimits

/-! ### 1. Indicator graphon of a measurable symmetric relation -/

section OfRel

namespace Graphon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **deterministic indicator graphon** associated to a measurable symmetric relation
`E ⊆ Ω × Ω` on a probability space `(Ω, μ)`, evaluating to `1` on `E` and `0` off `E`. -/
def ofRel (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set (Ω × Ω)) (hEm : MeasurableSet E)
    (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) : Graphon Ω μ where
  toFun x y := E.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  symm' x y := by
    classical
    by_cases h : (x, y) ∈ E
    · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hEs x y h)]
    · have hyx : (y, x) ∉ E := fun h' ↦ h (hEs y x h')
      simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem hyx]
  meas' := measurable_const.indicator hEm
  bdd' := ⟨1, fun x y ↦ by
    classical
    by_cases h : (x, y) ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]⟩
  mem01' x y := by
    classical
    by_cases h : (x, y) ∈ E
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]

/-- Underlying-function characterization of `Graphon.ofRel`. -/
theorem ofRel_def {μ : Measure Ω} [IsProbabilityMeasure μ] (E : Set (Ω × Ω))
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) :
    ⇑(ofRel μ E hEm hEs) = fun x y ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, y) := by
  rfl

/-- Evaluating a relation graphon `Graphon.ofRel` gives the indicator of `E`. -/
@[simp, grind =]
theorem ofRel_apply {μ : Measure Ω} [IsProbabilityMeasure μ] (E : Set (Ω × Ω))
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) (x y : Ω) :
    ofRel μ E hEm hEs x y = E.indicator (fun _ ↦ (1 : ℝ)) (x, y) := by
  rfl

/-- Evaluating `Graphon.ofRel` at a pair in `E` yields `1`. -/
theorem ofRel_apply_of_mem {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Ω × Ω)}
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) {x y : Ω}
    (h : (x, y) ∈ E) : ofRel μ E hEm hEs x y = 1 := by
  rw [ofRel_apply, Set.indicator_of_mem h]

/-- Evaluating `Graphon.ofRel` at a pair outside `E` yields `0`. -/
theorem ofRel_apply_of_notMem {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Ω × Ω)}
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) {x y : Ω}
    (h : (x, y) ∉ E) : ofRel μ E hEm hEs x y = 0 := by
  rw [ofRel_apply, Set.indicator_of_notMem h]

/-- A relation graphon takes value `1` at `(x, y)` if and only if `(x, y) ∈ E`. -/
theorem ofRel_eq_one_iff {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Ω × Ω)}
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) (x y : Ω) :
    ofRel μ E hEm hEs x y = 1 ↔ (x, y) ∈ E := by
  classical
  by_cases h : (x, y) ∈ E
  · simp [ofRel_apply_of_mem hEm hEs h, h]
  · simp [ofRel_apply_of_notMem hEm hEs h, h]

/-- A relation graphon takes value `0` at `(x, y)` if and only if `(x, y) ∉ E`. -/
theorem ofRel_eq_zero_iff {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Ω × Ω)}
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) (x y : Ω) :
    ofRel μ E hEm hEs x y = 0 ↔ (x, y) ∉ E := by
  classical
  by_cases h : (x, y) ∈ E
  · simp [ofRel_apply_of_mem hEm hEs h, h]
  · simp [ofRel_apply_of_notMem hEm hEs h, h]

/-- Conditional-expression evaluation of `Graphon.ofRel` when membership in `E` is decidable. -/
theorem ofRel_apply_ite {μ : Measure Ω} [IsProbabilityMeasure μ] (E : Set (Ω × Ω))
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) (x y : Ω)
    [Decidable ((x, y) ∈ E)] :
    ofRel μ E hEm hEs x y = if (x, y) ∈ E then (1 : ℝ) else 0 := by
  by_cases h : (x, y) ∈ E
  · simp [ofRel_apply_of_mem hEm hEs h, h]
  · simp [ofRel_apply_of_notMem hEm hEs h, h]

end Graphon

end OfRel

/-! ### 2. Deterministic graphons -/

section DeterministicPred

namespace Graphon

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A graphon `W` on `(Ω, μ)` is **deterministic** if it takes values in `{0, 1}` almost
everywhere with respect to `μ.prod μ`. -/
def IsDeterministic (W : Graphon Ω μ) : Prop :=
  ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = 0 ∨ W p.1 p.2 = 1

/-- Definitional unfolding of `Graphon.IsDeterministic`. -/
theorem isDeterministic_def (W : Graphon Ω μ) :
    W.IsDeterministic = (∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = 0 ∨ W p.1 p.2 = 1) := by
  rfl

/-- A graphon is deterministic if and only if its values lie in `{0, 1}` `(μ.prod μ)`-almost
everywhere. -/
@[simp, grind =]
theorem isDeterministic_iff (W : Graphon Ω μ) :
    W.IsDeterministic ↔ ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = 0 ∨ W p.1 p.2 = 1 := by
  rfl

/-- Determinism is invariant under `(μ.prod μ)`-almost-everywhere equality. -/
theorem IsDeterministic.congr_ae {U W : Graphon Ω μ} (hU : U.IsDeterministic)
    (h : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 = W p.1 p.2) : W.IsDeterministic := by
  filter_upwards [hU, h] with p hpU hpeq
  simpa [hpeq] using hpU

end

/-- Every relation graphon `Graphon.ofRel` is deterministic (in fact `{0, 1}`-valued
everywhere). -/
theorem isDeterministic_ofRel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set (Ω × Ω)) (hEm : MeasurableSet E)
    (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) :
    (ofRel μ E hEm hEs).IsDeterministic := by
  classical
  refine Filter.Eventually.of_forall fun p ↦ ?_
  by_cases h : (p.1, p.2) ∈ E
  · exact Or.inr (ofRel_apply_of_mem hEm hEs h)
  · exact Or.inl (ofRel_apply_of_notMem hEm hEs h)

end Graphon

end DeterministicPred

/-! ### 3. Cylinder masses and infinite sampling of relation graphons -/

end TauCeti.DenseGraphLimits

namespace SimpleGraph

section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mapping an infinite vertex sequence `x : ℕ → Ω` to the simple graph induced by a measurable
relation `E ⊆ Ω × Ω` via `SimpleGraph.fromRel` is measurable. -/
theorem measurable_fromRel_mem (E : Set (Ω × Ω)) (hEm : MeasurableSet E) :
    Measurable fun x : ℕ → Ω ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E := by
  rw [measurable_iff_adj]
  intro i j
  refine measurableSet_setOfPred.mp ?_
  by_cases hij : i = j
  · simp [hij]
  · have h1 : MeasurableSet {x : ℕ → Ω | (x i, x j) ∈ E} :=
      hEm.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have h2 : MeasurableSet {x : ℕ → Ω | (x j, x i) ∈ E} :=
      hEm.preimage ((measurable_pi_apply j).prodMk (measurable_pi_apply i))
    have hset : {x : ℕ → Ω | (SimpleGraph.fromRel fun a b ↦ (x a, x b) ∈ E).Adj i j} =
        {x : ℕ → Ω | (x i, x j) ∈ E} ∪ {x : ℕ → Ω | (x j, x i) ∈ E} := by
      ext x
      simp [SimpleGraph.fromRel_adj, hij]
    rw [hset]
    exact h1.union h2

end

end SimpleGraph

namespace TauCeti.DenseGraphLimits

section SamplingOfRel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event on `Fin n → Ω` that `x` realizes the finite graph `A` along `E` is measurable. -/
private lemma measurableSet_rel_realize (E : Set (Ω × Ω)) (hEm : MeasurableSet E)
    {n : ℕ} (A : SimpleGraph (Fin n)) :
    MeasurableSet
      {x : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)} := by
  have hset :
      {x : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)} =
        ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j),
          {x : Fin n → Ω | A.Adj i j ↔ (x i, x j) ∈ E} := by
    ext x
    simp
  rw [hset]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ ?_
  by_cases hA : A.Adj i j
  · have heq : {x : Fin n → Ω | A.Adj i j ↔ (x i, x j) ∈ E} =
        (fun x : Fin n → Ω ↦ (x i, x j)) ⁻¹' E := by
      ext x
      simp [hA]
    rw [heq]
    exact hEm.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · have heq : {x : Fin n → Ω | A.Adj i j ↔ (x i, x j) ∈ E} =
        ((fun x : Fin n → Ω ↦ (x i, x j)) ⁻¹' E)ᶜ := by
      ext x
      simp [hA]
    rw [heq]
    exact (hEm.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).compl

/-- Pointwise evaluation of `sampleIntegrand` for a relation graphon `Graphon.ofRel`: the
integrand is the indicator of the set of vertex tuples realizing `A`. -/
private lemma sampleIntegrand_ofRel_eq_indicator (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (Ω × Ω)) (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E)
    {n : ℕ} (A : SimpleGraph (Fin n)) (x : Fin n → Ω) :
    sampleIntegrand (Graphon.ofRel μ E hEm hEs) A x =
      {y : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (y i, y j) ∈ E)}.indicator
        1 x := by
  classical
  rw [sampleIntegrand_eq_prod_edgeFinset_top]
  by_cases hx : ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)
  · have hxmem : x ∈ {y : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (y i, y j) ∈ E)} :=
      hx
    rw [Set.indicator_of_mem hxmem]
    refine Finset.prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa using he
      rw [edgeFactor_mk]
      split_ifs with heA
      · have hAij : A.Adj i j := by simpa using heA
        exact Graphon.ofRel_apply_of_mem hEm hEs ((hx i j hij).mp hAij)
      · have hAij : ¬ A.Adj i j := by simpa using heA
        have hnot : (x i, x j) ∉ E := fun hmem ↦ hAij ((hx i j hij).mpr hmem)
        rw [Graphon.ofRel_apply_of_notMem hEm hEs hnot, sub_zero]
  · have hxnot :
        x ∉ {y : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (y i, y j) ∈ E)} := hx
    rw [Set.indicator_of_notMem hxnot]
    push Not at hx
    obtain ⟨i, j, hij, hneq⟩ := hx
    have hemem : s(i, j) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      simpa using hij
    refine Finset.prod_eq_zero hemem ?_
    rw [edgeFactor_mk]
    split_ifs with heA
    · have hAij : A.Adj i j := by simpa using heA
      have hnot : (x i, x j) ∉ E := by
        rcases hneq with ⟨_, hnot⟩ | ⟨hnA, _⟩
        · exact hnot
        · exact False.elim (hnA hAij)
      exact Graphon.ofRel_apply_of_notMem hEm hEs hnot
    · have hAij : ¬ A.Adj i j := by simpa using heA
      have hmem : (x i, x j) ∈ E := by
        rcases hneq with ⟨hA, _⟩ | ⟨_, hmem⟩
        · exact False.elim (hAij hA)
        · exact hmem
      rw [Graphon.ofRel_apply_of_mem hEm hEs hmem, sub_self]

/-- **Cylinder measure formula for relation graphons**: the finite sampled mass `sampleMass` of a
graph `A` on `Fin n` under `Graphon.ofRel` equals the `(Measure.pi fun _ ↦ μ)`-measure of the
event that the `n` sampled points induce `A` via `E`. -/
theorem sampleMass_ofRel (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set (Ω × Ω))
    (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) {n : ℕ}
    (A : SimpleGraph (Fin n)) :
    ENNReal.ofReal (sampleMass (Graphon.ofRel μ E hEm hEs) A) =
      (Measure.pi fun _ : Fin n ↦ μ)
        {x : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)} := by
  let S : Set (Fin n → Ω) :=
    {x : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)}
  have hSm : MeasurableSet S := measurableSet_rel_realize E hEm A
  rw [sampleMass_def]
  have hint :
      (fun x : Fin n → Ω ↦ sampleIntegrand (Graphon.ofRel μ E hEm hEs) A x) =
        S.indicator 1 := by
    funext x
    exact sampleIntegrand_ofRel_eq_indicator μ E hEm hEs A x
  change ENNReal.ofReal (∫ x : Fin n → Ω,
      sampleIntegrand (Graphon.ofRel μ E hEm hEs) A x ∂Measure.pi fun _ ↦ μ) = _
  simp_rw [hint]
  rw [integral_indicator_one hSm, ofReal_measureReal]

/-- The probability that the initial `n`-vertex window of an infinite sample from
`Graphon.ofRel` equals `A` is the `(Measure.pi fun _ ↦ μ)`-measure of vertex tuples realizing `A`
along `E`. -/
theorem infiniteSampleLaw_ofRel_restrictFin_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (Ω × Ω)) (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E)
    {n : ℕ} (A : SimpleGraph (Fin n)) :
    (infiniteSampleLaw (Graphon.ofRel μ E hEm hEs))
        {G : SimpleGraph ℕ | G.restrictFin n = A} =
      (Measure.pi fun _ : Fin n ↦ μ)
        {x : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (x i, x j) ∈ E)} := by
  have hpre :
      {G : SimpleGraph ℕ | G.restrictFin n = A} =
        (fun G : SimpleGraph ℕ ↦ G.restrictFin n) ⁻¹' {A} := rfl
  rw [hpre, ← Measure.map_apply (SimpleGraph.measurable_restrictFin n) (measurableSet_singleton A),
    infiniteSampleLaw_map_restrictFin, sampleGraph_singleton, sampleMass_ofRel]

/-- **Sampling a relation graphon is pushing forward i.i.d. vertex coordinates.** For any
measurable symmetric relation `E ⊆ Ω × Ω` on a probability space `(Ω, μ)`, the infinite sampling
law `infiniteSampleLaw (Graphon.ofRel μ E hEm hEs)` equals the pushforward of
`Measure.infinitePi (fun _ : ℕ ↦ μ)` under `x ↦ SimpleGraph.fromRel (fun i j ↦ (x i, x j) ∈ E)`.

No atomlessness assumption on `μ` and no irreflexivity assumption on `E` are needed, because
`SimpleGraph.fromRel` enforces `i ≠ j` on vertex labels and `edgeFactor` only evaluates on distinct
label pairs. -/
theorem infiniteSampleLaw_ofRel_eq_map_infinitePi (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (Ω × Ω)) (hEm : MeasurableSet E) (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E) :
    infiniteSampleLaw (Graphon.ofRel μ E hEm hEs) =
      (Measure.infinitePi fun _ : ℕ ↦ μ).map
        fun x : ℕ → Ω ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E := by
  let φ : (ℕ → Ω) → SimpleGraph ℕ :=
    fun x ↦ SimpleGraph.fromRel fun i j ↦ (x i, x j) ∈ E
  have hφ : Measurable φ := SimpleGraph.measurable_fromRel_mem E hEm
  refine SimpleGraph.measure_ext_of_map_restrictFin fun n ↦ ?_
  refine Measure.ext_of_singleton fun A ↦ ?_
  have hA : MeasurableSet ({A} : Set (SimpleGraph (Fin n))) := measurableSet_singleton A
  have hpre :
      φ ⁻¹' ((fun G : SimpleGraph ℕ ↦ G.restrictFin n) ⁻¹' {A}) =
        (fun x : ℕ → Ω ↦ fun i : Fin n ↦ x (i : ℕ)) ⁻¹'
          {y : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (y i, y j) ∈ E)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, φ]
    rw [SimpleGraph.ext_iff]
    constructor
    · intro h i j hij
      have h' := congrFun (congrFun h i) j
      simp only [SimpleGraph.restrictFin_adj, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj, hij,
        not_false_eq_true, true_and, eq_iff_iff] at h'
      rw [← h']
      exact ⟨fun hmem ↦ hmem.elim id (fun hji ↦ hEs _ _ hji), Or.inl⟩
    · intro h
      funext i j
      simp only [SimpleGraph.restrictFin_adj, SimpleGraph.fromRel_adj, ne_eq, Fin.val_inj,
        eq_iff_iff]
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [hij, not_false_eq_true, true_and]
        rw [h i j hij]
        exact ⟨fun hmem ↦ hmem.elim id (fun hji ↦ hEs _ _ hji), Or.inl⟩
  have hproj : Measurable fun x : ℕ → Ω ↦ fun i : Fin n ↦ x (i : ℕ) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hSm : MeasurableSet
      {y : Fin n → Ω | ∀ i j : Fin n, i ≠ j → (A.Adj i j ↔ (y i, y j) ∈ E)} :=
    measurableSet_rel_realize E hEm A
  have hmap :
      (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x (i : Fin n) ↦ x (i : ℕ)) =
        Measure.pi fun _ : Fin n ↦ μ :=
    TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
      (⟨μ, inferInstance⟩ : ProbabilityMeasure Ω) n
  rw [infiniteSampleLaw_map_restrictFin, sampleGraph_singleton, sampleMass_ofRel,
    Measure.map_apply (SimpleGraph.measurable_restrictFin n) hA,
    Measure.map_apply hφ ((SimpleGraph.measurable_restrictFin n) hA),
    hpre, ← Measure.map_apply hproj hSm, hmap]

end SamplingOfRel

/-! ### 4. Almost-everywhere invariance and deterministic representation -/

section Representation

/-- **Almost-everywhere invariance of the infinite sampling law**: graphons on `(Ω, μ)` that
agree `(μ.prod μ)`-almost everywhere have the same infinite sampling law. -/
theorem infiniteSampleLaw_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U W : Graphon Ω μ}
    (h : ∀ᵐ p ∂(μ.prod μ), U p.1 p.2 = W p.1 p.2) :
    infiniteSampleLaw U = infiniteSampleLaw W :=
  infiniteSampleLaw_eq_of_cutDist_eq_zero U W (cutDist_eq_zero_of_aeEq h)

/-- Diagonal pairs have product measure zero when `μ` has no atoms and equality on `Ω` is
measurable. -/
private lemma ae_ne_prod_self {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ p ∂(μ.prod μ), p.1 ≠ p.2 := by
  have hdiag : MeasurableSet {p : Ω × Ω | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : (μ.prod μ) {p : Ω × Ω | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag]
    have hslice : ∀ x : Ω,
        μ ((Prod.mk x) ⁻¹' {p : Ω × Ω | p.1 = p.2}) = 0 := fun x ↦ by
      have heq : (Prod.mk x) ⁻¹' {p : Ω × Ω | p.1 = p.2} = {x} := by
        ext y
        simp [eq_comm]
      rw [heq, measure_singleton]
    simp_rw [hslice]
    simp
  rw [ae_iff]
  simpa using hnull

/-- Measurable-diagonal version of `Graphon.IsDeterministic.exists_rel_infiniteSampleLaw_eq`. -/
theorem Graphon.IsDeterministic.exists_rel_infiniteSampleLaw_eq_of_measurableEq
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableEq Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {W : Graphon Ω μ} (hW : W.IsDeterministic) :
    ∃ (E : Set (Ω × Ω)) (hEm : MeasurableSet E)
      (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E),
      (∀ x, (x, x) ∉ E) ∧
      (∀ᵐ p ∂(μ.prod μ), Graphon.ofRel μ E hEm hEs p.1 p.2 = W p.1 p.2) ∧
      infiniteSampleLaw (Graphon.ofRel μ E hEm hEs) = infiniteSampleLaw W := by
  let E : Set (Ω × Ω) := {p | p.1 ≠ p.2 ∧ W p.1 p.2 = 1}
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {p : Ω × Ω | p.1 ≠ p.2} :=
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
    have h2 : MeasurableSet {p : Ω × Ω | W p.1 p.2 = 1} :=
      (measurableSet_singleton (1 : ℝ)).preimage W.measurable
    exact h1.inter h2
  have hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E := by
    rintro x y ⟨hne, h1⟩
    exact ⟨hne.symm, by rw [W.symm]; exact h1⟩
  have hEirrefl : ∀ x, (x, x) ∉ E := fun x ⟨hne, _⟩ ↦ hne rfl
  have hae : ∀ᵐ p ∂(μ.prod μ), Graphon.ofRel μ E hEm hEs p.1 p.2 = W p.1 p.2 := by
    filter_upwards [hW, ae_ne_prod_self μ] with p hp hne
    rcases hp with h0 | h1
    · have hnot : (p.1, p.2) ∉ E := fun ⟨_, h1⟩ ↦ by linarith
      rw [Graphon.ofRel_apply_of_notMem hEm hEs hnot, h0]
    · have hmem : (p.1, p.2) ∈ E := ⟨hne, h1⟩
      rw [Graphon.ofRel_apply_of_mem hEm hEs hmem, h1]
  exact ⟨E, hEm, hEs, hEirrefl, hae, infiniteSampleLaw_eq_of_ae_eq hae⟩

/-- **Representation of deterministic graphons by symmetric relations**: on a standard Borel
space with an atomless probability measure, every deterministic graphon agrees
`(μ.prod μ)`-almost everywhere — and has the same infinite sampling law — as `Graphon.ofRel` for
some irreflexive, symmetric, measurable relation `E ⊆ Ω × Ω`. -/
theorem Graphon.IsDeterministic.exists_rel_infiniteSampleLaw_eq
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {W : Graphon Ω μ}
    (hW : W.IsDeterministic) :
    ∃ (E : Set (Ω × Ω)) (hEm : MeasurableSet E)
      (hEs : ∀ x y, (x, y) ∈ E → (y, x) ∈ E),
      (∀ x, (x, x) ∉ E) ∧
      (∀ᵐ p ∂(μ.prod μ), Graphon.ofRel μ E hEm hEs p.1 p.2 = W p.1 p.2) ∧
      infiniteSampleLaw (Graphon.ofRel μ E hEm hEs) = infiniteSampleLaw W :=
  hW.exists_rel_infiniteSampleLaw_eq_of_measurableEq

end Representation

/-! ### 5. Constant witnesses and non-vacuity -/

section Witnesses

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A constant graphon `Graphon.const μ p` is deterministic if and only if `p = 0` or `p = 1`. -/
theorem Graphon.isDeterministic_const_iff (p : I) :
    (Graphon.const μ p).IsDeterministic ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
  rw [Graphon.isDeterministic_iff]
  simp only [Graphon.const_apply]
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists
    exact hq
  · intro h
    exact Filter.Eventually.of_forall fun _ ↦ h

/-- The constant zero graphon is deterministic. -/
theorem Graphon.isDeterministic_const_zero :
    (Graphon.const μ 0).IsDeterministic :=
  (Graphon.isDeterministic_const_iff 0).mpr (Or.inl rfl)

/-- The constant one graphon is deterministic. -/
theorem Graphon.isDeterministic_const_one :
    (Graphon.const μ 1).IsDeterministic :=
  (Graphon.isDeterministic_const_iff 1).mpr (Or.inr rfl)

/-- The constant `1 / 2` graphon is not deterministic. -/
theorem Graphon.not_isDeterministic_const_half :
    ¬ (Graphon.const μ ⟨1 / 2, by norm_num⟩).IsDeterministic := by
  rw [Graphon.isDeterministic_const_iff]
  norm_num

end

/-- Every probability carrier admits a deterministic graphon. -/
theorem Graphon.exists_isDeterministic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ∃ W : Graphon Ω μ, W.IsDeterministic :=
  ⟨Graphon.const μ 0, Graphon.isDeterministic_const_zero⟩

/-- Every probability carrier admits a non-deterministic graphon. -/
theorem Graphon.exists_not_isDeterministic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ∃ W : Graphon Ω μ, ¬ W.IsDeterministic :=
  ⟨Graphon.const μ ⟨1 / 2, by norm_num⟩, Graphon.not_isDeterministic_const_half⟩

end Witnesses

end TauCeti.DenseGraphLimits
