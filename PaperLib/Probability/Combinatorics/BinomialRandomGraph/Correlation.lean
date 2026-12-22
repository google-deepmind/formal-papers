module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
public import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Data.Sym.Card

/-!
# Symmetries, Cylinders, Harris–FKG, and Conditioning Bridge for Random Graphs

This module develops structural symmetries, marginal cylinder laws, correlation inequalities, and
the exact conditioning/mixture bridge between the binomial random graph `G(V, p)` and the uniform
`m`-edge Erdős–Rényi model `SimpleGraph.uniformRandom V m`:

1. **Relabelling functoriality, complementation duality, cylinder formulas, and Harris–FKG**:
   injective pullback functoriality along `SimpleGraph.comap f`, isomorphism invariance via
   `SimpleGraph.measurableEquivCongr`, measurability and `1 - p` duality of graph complementation,
   two-sided finite subgraph cylinder probabilities, finite-vertex singleton masses and binomial
   edge-count probabilities, and Harris–FKG correlation inequalities on countable vertex sets.
2. **Conditioning equivalence and binomial mixture bridge**:
   positivity of `{G | G.edgeSet.ncard = m}` for `0 < p < 1` and `m ≤ (Fintype.card V).choose 2`,
   exact conditional measure identity `(G(V, p))[|{G | G.edgeSet.ncard = m}] = uniformRandom V m`,
   and unconditional measure, event, and expectation binomial mixture formulas over `p ∈ [0, 1]`.

## Main declarations

- `SimpleGraph.map_comap_binomialRandomMeasure`, `SimpleGraph.map_comap_binomialRandom`,
  `SimpleGraph.measurableEquivCongr`, `SimpleGraph.measurePreserving_comap_binomialRandomMeasure`,
  `SimpleGraph.measurePreserving_comap_binomialRandom`,
  `SimpleGraph.map_comap_perm_binomialRandomMeasure`, `SimpleGraph.map_comap_perm_binomialRandom`:
  injective pullback functoriality and isomorphism/permutation invariance.
- `SimpleGraph.map_compl_binomialRandomMeasure`, `SimpleGraph.map_compl_binomialRandom`:
  graph complementation `1 - p` duality.
- `SimpleGraph.binomialRandomMeasure_le_inter_disjoint`,
  `SimpleGraph.binomialRandomMeasure_real_le_inter_disjoint`,
  `SimpleGraph.binomialRandom_le_inter_disjoint`,
  `SimpleGraph.binomialRandom_real_le_inter_disjoint`, `SimpleGraph.binomialRandom_real_singleton`,
  `SimpleGraph.binomialRandom_edgeSet_ncard_eq`,
  `SimpleGraph.binomialRandom_real_edgeSet_ncard_eq`: subgraph cylinders and binomial edge-count
  marginals.
- `SimpleGraph.binomialRandom_real_mul_le_inter_of_isUpperSet`,
  `SimpleGraph.binomialRandom_real_mul_le_inter_of_isLowerSet`,
  `SimpleGraph.binomialRandom_real_inter_le_mul_of_isUpperSet_of_isLowerSet`:
  Harris–FKG positive and negative correlation inequalities on countable vertex sets.
- `SimpleGraph.binomialRandom_real_edgeSet_ncard_pos`,
  `SimpleGraph.cond_binomialRandom_edgeSet_ncard_eq`,
  `SimpleGraph.binomialRandom_eq_sum_uniformRandom`,
  `SimpleGraph.binomialRandom_real_apply_eq_sum_uniformRandom`,
  `SimpleGraph.integral_binomialRandom_eq_sum_uniformRandom`:
  exact conditioning equivalence and unconditional binomial mixture bridge.

## References

* Itai Benjamini, Maksim Zhukovskii, *A very sharp threshold for first order logic
  distinguishability of random graphs*, arXiv:2207.11593 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

private lemma countable_sym2 (V : Type*) [Countable V] : Countable (Sym2 V) :=
  Function.Surjective.countable (Quot.exists_rep (α := V × V) (r := Sym2.Rel V))

private lemma edgeSet_ncard_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  rw [← htop]
  exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)

/-! ### 1. Functoriality, complementation duality, cylinders, and Harris–FKG -/

section SymmetriesCylindersAndFKG

private lemma comap_fromEdgeSet_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (S : Set (Sym2 W)) :
    (fromEdgeSet S).comap f = fromEdgeSet (Sym2.map f ⁻¹' S) := by
  ext u v
  simp [fromEdgeSet_adj, hf.ne_iff]

/-- **Injective pullback functoriality** (arbitrary vertex sets): for any injective map
`f : V → W`, pulling graphs back along `SimpleGraph.comap f` pushes `binomialRandomMeasure W p`
forward to `binomialRandomMeasure V p`. -/
theorem map_comap_binomialRandomMeasure {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (p : unitInterval) :
    (binomialRandomMeasure W p).map (SimpleGraph.comap f) = binomialRandomMeasure V p := by
  rw [binomialRandomMeasure_def, binomialRandomMeasure_def,
    Measure.map_map (measurable_comap f) measurable_fromEdgeSet]
  have hcomp : SimpleGraph.comap f ∘ fromEdgeSet = fromEdgeSet ∘ Set.preimage (Sym2.map f) :=
    funext (comap_fromEdgeSet_of_injective hf)
  have hdiag : Sym2.map f ⁻¹' (Sym2.diagSetᶜ : Set (Sym2 W)) = Sym2.diagSetᶜ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [hf.eq_iff]
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_preimage_set (Sym2.map f)),
    ProbabilityTheory.map_preimage_setBernoulli_of_injective (Sym2.map.injective hf), hdiag]

/-- **Injective pullback functoriality** on countable vertex sets for Mathlib's `G(V, p)`. -/
theorem map_comap_binomialRandom {V W : Type*} [Countable V] [Countable W] {f : V → W}
    (hf : Function.Injective f) (p : unitInterval) :
    (G(W, p)).map (SimpleGraph.comap f) = G(V, p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom, ← binomialRandomMeasure_eq_binomialRandom]
  exact map_comap_binomialRandomMeasure hf p

/-- Measurable isomorphism `SimpleGraph V ≃ᵐ SimpleGraph W` induced by a bijection `φ : V ≃ W`. -/
def measurableEquivCongr {V W : Type*} (φ : V ≃ W) : SimpleGraph V ≃ᵐ SimpleGraph W where
  toFun := SimpleGraph.comap φ.symm
  invFun := SimpleGraph.comap φ
  left_inv G := by ext u v; simp
  right_inv G := by ext u v; simp
  measurable_toFun := measurable_comap φ.symm
  measurable_invFun := measurable_comap φ

/-- Forward action of `measurableEquivCongr φ`: pulling back along `φ.symm`. -/
@[simp]
theorem measurableEquivCongr_apply {V W : Type*} (φ : V ≃ W) (G : SimpleGraph V) :
    measurableEquivCongr φ G = G.comap φ.symm := rfl

/-- Inverse action of `measurableEquivCongr φ`: pulling back along `φ`. -/
@[simp]
theorem measurableEquivCongr_symm_apply {V W : Type*} (φ : V ≃ W) (G : SimpleGraph W) :
    (measurableEquivCongr φ).symm G = G.comap φ := rfl

/-- `measurableEquivCongr` sends `Equiv.refl V` to `MeasurableEquiv.refl (SimpleGraph V)`. -/
@[simp]
theorem measurableEquivCongr_refl (V : Type*) :
    measurableEquivCongr (Equiv.refl V) = MeasurableEquiv.refl (SimpleGraph V) := by
  ext G u v; rfl

/-- Functoriality of `measurableEquivCongr` with respect to composition of equivalences. -/
theorem measurableEquivCongr_trans {U V W : Type*} (φ₁ : U ≃ V) (φ₂ : V ≃ W) :
    measurableEquivCongr (φ₁.trans φ₂) =
      (measurableEquivCongr φ₁).trans (measurableEquivCongr φ₂) := by
  ext G u v; rfl

/-- Any bijection `φ : V ≃ W` makes `SimpleGraph.comap φ` measure-preserving from
`binomialRandomMeasure W p` to `binomialRandomMeasure V p`. -/
theorem measurePreserving_comap_binomialRandomMeasure {V W : Type*} (φ : V ≃ W)
    (p : unitInterval) :
    MeasurePreserving (SimpleGraph.comap φ)
      (binomialRandomMeasure W p) (binomialRandomMeasure V p) :=
  ⟨measurable_comap φ, map_comap_binomialRandomMeasure φ.injective p⟩

/-- Any bijection `φ : V ≃ W` between countable vertex types makes `SimpleGraph.comap φ`
measure-preserving from `G(W, p)` to `G(V, p)`. -/
theorem measurePreserving_comap_binomialRandom {V W : Type*} [Countable V] [Countable W]
    (φ : V ≃ W) (p : unitInterval) :
    MeasurePreserving (SimpleGraph.comap φ) G(W, p) G(V, p) :=
  ⟨measurable_comap φ, map_comap_binomialRandom φ.injective p⟩

/-- Permutation invariance of `binomialRandomMeasure V p` under `Equiv.Perm V`. -/
@[simp]
theorem map_comap_perm_binomialRandomMeasure {V : Type*} (π : Equiv.Perm V) (p : unitInterval) :
    (binomialRandomMeasure V p).map (SimpleGraph.comap π) = binomialRandomMeasure V p :=
  map_comap_binomialRandomMeasure π.injective p

/-- Permutation invariance of `G(V, p)` under `Equiv.Perm V` on countable vertex sets. -/
@[simp]
theorem map_comap_perm_binomialRandom {V : Type*} [Countable V] (π : Equiv.Perm V)
    (p : unitInterval) :
    (G(V, p)).map (SimpleGraph.comap π) = G(V, p) :=
  map_comap_binomialRandom π.injective p

/-- **Graph-complement duality** (arbitrary vertex sets): graph complementation pushes
`binomialRandomMeasure V p` forward to `binomialRandomMeasure V (σ p)`. -/
@[simp]
theorem map_compl_binomialRandomMeasure (V : Type*) (p : unitInterval) :
    (binomialRandomMeasure V p).map Compl.compl = binomialRandomMeasure V (σ p) := by
  have hm_sdiff : Measurable (fun S : Set (Sym2 V) ↦ (Sym2.diagSetᶜ : Set (Sym2 V)) \ S) :=
    measurable_const.sdiff measurable_id
  have hcomp : (Compl.compl : SimpleGraph V → SimpleGraph V) ∘ fromEdgeSet =
      fromEdgeSet ∘ fun S : Set (Sym2 V) ↦ Sym2.diagSetᶜ \ S := by
    ext S u v
    simp only [Function.comp_apply, compl_adj, fromEdgeSet_adj, Set.mem_sdiff, Set.mem_compl_iff,
      Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
    tauto
  rw [binomialRandomMeasure_def, binomialRandomMeasure_def,
    Measure.map_map measurable_compl measurable_fromEdgeSet, hcomp,
    ← Measure.map_map measurable_fromEdgeSet hm_sdiff,
    ProbabilityTheory.map_sdiff_setBernoulli]

/-- **Graph-complement duality** on countable vertex sets: graph complementation pushes `G(V, p)`
forward to `G(V, σ p)`. -/
@[simp]
theorem map_compl_binomialRandom (V : Type*) [Countable V] (p : unitInterval) :
    (G(V, p)).map Compl.compl = G(V, σ p) := by
  rw [← binomialRandomMeasure_eq_binomialRandom, ← binomialRandomMeasure_eq_binomialRandom,
    map_compl_binomialRandomMeasure]

/-- For any graph `H : SimpleGraph V` with finitely many edges, `{G | H ≤ G}` is measurable. -/
theorem measurableSet_le_of_finite {V : Type*} {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    MeasurableSet {G : SimpleGraph V | H ≤ G} := by
  have heq : {G : SimpleGraph V | H ≤ G} =
      edgeSet ⁻¹' {S : Set (Sym2 V) | (hH.toFinset : Set (Sym2 V)) ⊆ S} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.Finite.coe_toFinset, edgeSet_subset_edgeSet]
  rw [heq]
  exact (ProbabilityTheory.measurableSet_subset_finset hH.toFinset).preimage measurable_edgeSet

/-- For any graph `H : SimpleGraph V` with finitely many edges,
`{G | Disjoint H.edgeSet G.edgeSet}` is measurable. -/
theorem measurableSet_disjoint_edgeSet_of_finite {V : Type*} {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    MeasurableSet {G : SimpleGraph V | Disjoint H.edgeSet G.edgeSet} := by
  have heq : {G : SimpleGraph V | Disjoint H.edgeSet G.edgeSet} =
      edgeSet ⁻¹' {S : Set (Sym2 V) | Disjoint (hH.toFinset : Set (Sym2 V)) S} := by
    ext G; simp
  rw [heq]
  exact (ProbabilityTheory.measurableSet_disjoint_finset hH.toFinset).preimage measurable_edgeSet

/-- Exact `ℝ≥0∞` two-sided subgraph cylinder probability under `binomialRandomMeasure V p` over any
vertex type `V`. -/
theorem binomialRandomMeasure_le_inter_disjoint {V : Type*} (p : unitInterval)
    {H₁ H₂ : SimpleGraph V} (hH₁ : H₁.edgeSet.Finite) (hH₂ : H₂.edgeSet.Finite)
    (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    binomialRandomMeasure V p {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      (toNNReal p : ℝ≥0∞) ^ H₁.edgeSet.ncard * (toNNReal (σ p) : ℝ≥0∞) ^ H₂.edgeSet.ncard := by
  have hm : MeasurableSet {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} :=
    (measurableSet_le_of_finite hH₁).inter (measurableSet_disjoint_edgeSet_of_finite hH₂)
  rw [binomialRandomMeasure_apply p hm]
  have hpre : fromEdgeSet ⁻¹' {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      {S : Set (Sym2 V) |
        (hH₁.toFinset : Set (Sym2 V)) ⊆ S ∧ Disjoint (hH₂.toFinset : Set (Sym2 V)) S} := by
    ext S
    simp [Set.Finite.coe_toFinset, disjoint_edgeSet]
  have hsub₁ : (hH₁.toFinset : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by simp
  have hsub₂ : (hH₂.toFinset : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by simp
  have hdisjF : Disjoint hH₁.toFinset hH₂.toFinset :=
    (Set.Finite.disjoint_toFinset (hs := hH₁) (ht := hH₂)).mpr hdisj
  rw [hpre, ProbabilityTheory.setBernoulli_subset_inter_disjoint_finset p hsub₁ hsub₂ hdisjF,
    ← Set.ncard_eq_toFinset_card H₁.edgeSet hH₁, ← Set.ncard_eq_toFinset_card H₂.edgeSet hH₂]

/-- Exact real two-sided subgraph cylinder probability under `binomialRandomMeasure V p` over any
vertex type `V`. -/
theorem binomialRandomMeasure_real_le_inter_disjoint {V : Type*} (p : unitInterval)
    {H₁ H₂ : SimpleGraph V} (hH₁ : H₁.edgeSet.Finite) (hH₂ : H₂.edgeSet.Finite)
    (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    (binomialRandomMeasure V p).real
        {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      (p : ℝ) ^ H₁.edgeSet.ncard * (1 - (p : ℝ)) ^ H₂.edgeSet.ncard := by
  rw [measureReal_def, binomialRandomMeasure_le_inter_disjoint p hH₁ hH₂ hdisj]
  simp

/-- Exact `ℝ≥0∞` two-sided subgraph cylinder probability under `G(V, p)` on countable `V`. -/
theorem binomialRandom_le_inter_disjoint {V : Type*} [Countable V] (p : unitInterval)
    {H₁ H₂ : SimpleGraph V} (hH₁ : H₁.edgeSet.Finite) (hH₂ : H₂.edgeSet.Finite)
    (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    G(V, p) {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      (toNNReal p : ℝ≥0∞) ^ H₁.edgeSet.ncard * (toNNReal (σ p) : ℝ≥0∞) ^ H₂.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact binomialRandomMeasure_le_inter_disjoint p hH₁ hH₂ hdisj

/-- Exact real two-sided subgraph cylinder probability under `G(V, p)` on countable `V`. -/
theorem binomialRandom_real_le_inter_disjoint {V : Type*} [Countable V] (p : unitInterval)
    {H₁ H₂ : SimpleGraph V} (hH₁ : H₁.edgeSet.Finite) (hH₂ : H₂.edgeSet.Finite)
    (hdisj : Disjoint H₁.edgeSet H₂.edgeSet) :
    (G(V, p)).real {G : SimpleGraph V | H₁ ≤ G ∧ Disjoint H₂.edgeSet G.edgeSet} =
      (p : ℝ) ^ H₁.edgeSet.ncard * (1 - (p : ℝ)) ^ H₂.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom]
  exact binomialRandomMeasure_real_le_inter_disjoint p hH₁ hH₂ hdisj

/-- Exact `ℝ≥0∞` inclusion cylinder probability `binomialRandomMeasure V p {G | H ≤ G}`. -/
@[simp]
theorem binomialRandomMeasure_le {V : Type*} (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    binomialRandomMeasure V p {G : SimpleGraph V | H ≤ G} =
      (toNNReal p : ℝ≥0∞) ^ H.edgeSet.ncard := by
  simpa using binomialRandomMeasure_le_inter_disjoint p hH (H₂ := ⊥) (by simp) (by simp)

/-- Exact real inclusion cylinder probability `(binomialRandomMeasure V p).real {G | H ≤ G}`. -/
@[simp]
theorem binomialRandomMeasure_real_le {V : Type*} (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    (binomialRandomMeasure V p).real {G : SimpleGraph V | H ≤ G} = (p : ℝ) ^ H.edgeSet.ncard := by
  rw [measureReal_def, binomialRandomMeasure_le p hH]
  simp

/-- Exact `ℝ≥0∞` inclusion cylinder probability `G(V, p) {G | H ≤ G}` on countable `V`. -/
@[simp]
theorem binomialRandom_le {V : Type*} [Countable V] (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    G(V, p) {G : SimpleGraph V | H ≤ G} = (toNNReal p : ℝ≥0∞) ^ H.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_le p hH]

/-- Exact real inclusion cylinder probability `(G(V, p)).real {G | H ≤ G}` on countable `V`. -/
@[simp]
theorem binomialRandom_real_le {V : Type*} [Countable V] (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    (G(V, p)).real {G : SimpleGraph V | H ≤ G} = (p : ℝ) ^ H.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_real_le p hH]

/-- Exact `ℝ≥0∞` edge-avoidance probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_disjoint {V : Type*} (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    binomialRandomMeasure V p {G : SimpleGraph V | Disjoint H G} =
      (toNNReal (σ p) : ℝ≥0∞) ^ H.edgeSet.ncard := by
  simpa using binomialRandomMeasure_le_inter_disjoint p (H₁ := ⊥) (by simp) hH (by simp)

/-- Exact real edge-avoidance probability under `binomialRandomMeasure V p`. -/
@[simp]
theorem binomialRandomMeasure_real_disjoint {V : Type*} (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    (binomialRandomMeasure V p).real {G : SimpleGraph V | Disjoint H G} =
      (1 - (p : ℝ)) ^ H.edgeSet.ncard := by
  rw [measureReal_def, binomialRandomMeasure_disjoint p hH]
  simp

/-- Exact `ℝ≥0∞` edge-avoidance probability under `G(V, p)` on countable `V`. -/
@[simp]
theorem binomialRandom_disjoint {V : Type*} [Countable V] (p : unitInterval) {H : SimpleGraph V}
    (hH : H.edgeSet.Finite) :
    G(V, p) {G : SimpleGraph V | Disjoint H G} =
      (toNNReal (σ p) : ℝ≥0∞) ^ H.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_disjoint p hH]

/-- Exact real edge-avoidance probability under `G(V, p)` on countable `V`. -/
@[simp]
theorem binomialRandom_real_disjoint {V : Type*} [Countable V] (p : unitInterval)
    {H : SimpleGraph V} (hH : H.edgeSet.Finite) :
    (G(V, p)).real {G : SimpleGraph V | Disjoint H G} =
      (1 - (p : ℝ)) ^ H.edgeSet.ncard := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_real_disjoint p hH]

/-- Singleton real probability `(G(V, p)).real {G₀}` on a finite vertex type `V`. -/
@[simp]
theorem binomialRandom_real_singleton {V : Type*} [Fintype V] (p : unitInterval)
    (G₀ : SimpleGraph V) :
    (G(V, p)).real {G₀} =
      (p : ℝ) ^ G₀.edgeSet.ncard *
        (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - G₀.edgeSet.ncard) := by
  simp [measureReal_def, Nat.card_eq_fintype_card]

private lemma binomialRandom_inter_edgeSet_ncard_eq {V : Type*} [Fintype V] (p : unitInterval)
    (A : Set (SimpleGraph V)) (m : ℕ) :
    G(V, p) (A ∩ {G : SimpleGraph V | G.edgeSet.ncard = m}) =
      ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) *
        (toNNReal p : ℝ≥0∞) ^ m *
        (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m) := by
  classical
  let S : Set (SimpleGraph V) := {G ∈ A | G.edgeSet.ncard = m}
  have hfin : S.Finite := Set.toFinite S
  have heq : A ∩ {G : SimpleGraph V | G.edgeSet.ncard = m} =
      (hfin.toFinset : Set (SimpleGraph V)) := by
    ext G; simp [S]
  rw [heq, ← sum_measure_singleton]
  have hsum : ∑ G ∈ hfin.toFinset, G(V, p) {G} =
      ∑ _ ∈ hfin.toFinset,
        (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m) := by
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    have hmG : G.edgeSet.ncard = m := ((Set.Finite.mem_toFinset hfin).mp hG).2
    rw [binomialRandom_singleton, hmG, Nat.card_eq_fintype_card]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card S hfin, mul_assoc]

/-- Exact `ℝ≥0∞` binomial edge-count distribution of `G(V, p)` on a finite vertex type `V`. -/
theorem binomialRandom_edgeSet_ncard_eq {V : Type*} [Fintype V] (p : unitInterval) (m : ℕ) :
    G(V, p) {G : SimpleGraph V | G.edgeSet.ncard = m} =
      if m ≤ (Fintype.card V).choose 2 then
        (((Fintype.card V).choose 2).choose m : ℝ≥0∞) *
          (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m)
      else 0 := by
  have h := binomialRandom_inter_edgeSet_ncard_eq (V := V) p Set.univ m
  simp only [Set.univ_inter, Set.mem_univ, true_and, ncard_setOf_edgeSet_ncard_eq] at h
  rw [h]
  split_ifs with hm
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]

/-- Exact real binomial edge-count distribution of `G(V, p)` on a finite vertex type `V`. -/
theorem binomialRandom_real_edgeSet_ncard_eq {V : Type*} [Fintype V] (p : unitInterval) (m : ℕ) :
    (G(V, p)).real {G : SimpleGraph V | G.edgeSet.ncard = m} =
      if m ≤ (Fintype.card V).choose 2 then
        (((Fintype.card V).choose 2).choose m : ℝ) *
          (p : ℝ) ^ m * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - m)
      else 0 := by
  rw [measureReal_def, binomialRandom_edgeSet_ncard_eq]
  split_ifs <;> simp

private lemma binomialRandom_real_eq_setBernoulli_preimage {V : Type*} [Countable V]
    (p : unitInterval) {E : Set (SimpleGraph V)} (hmE : MeasurableSet E) :
    (G(V, p)).real E = (setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)).real (fromEdgeSet ⁻¹' E) := by
  rw [binomialRandom_eq_map, measureReal_def, Measure.map_apply measurable_fromEdgeSet hmE,
    ← measureReal_def]

private lemma monotone_fromEdgeSet (V : Type*) :
    Monotone (fromEdgeSet : Set (Sym2 V) → SimpleGraph V) :=
  fun _ _ h ↦ fromEdgeSet_mono h

/-- **Harris–FKG inequality for increasing graph properties** (`ℝ`-valued) on countable `V`. -/
theorem binomialRandom_real_mul_le_inter_of_isUpperSet {V : Type*} [Countable V] (p : unitInterval)
    {A B : Set (SimpleGraph V)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (G(V, p)).real A * (G(V, p)).real B ≤ (G(V, p)).real (A ∩ B) := by
  have : Countable (Sym2 V) := countable_sym2 V
  rw [binomialRandom_real_eq_setBernoulli_preimage p hmA,
    binomialRandom_real_eq_setBernoulli_preimage p hmB,
    binomialRandom_real_eq_setBernoulli_preimage p (hmA.inter hmB), Set.preimage_inter]
  exact ProbabilityTheory.setBernoulli_real_mul_le_inter_of_isUpperSet Sym2.diagSetᶜ p
    (hA.preimage (monotone_fromEdgeSet V)) (hB.preimage (monotone_fromEdgeSet V))
    (hmA.preimage measurable_fromEdgeSet) (hmB.preimage measurable_fromEdgeSet)

/-- **Harris–FKG inequality for increasing graph properties** (`ℝ≥0∞`-valued) on countable `V`. -/
theorem binomialRandom_mul_le_inter_of_isUpperSet {V : Type*} [Countable V] (p : unitInterval)
    {A B : Set (SimpleGraph V)} (hA : IsUpperSet A) (hB : IsUpperSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    G(V, p) A * G(V, p) B ≤ G(V, p) (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact binomialRandom_real_mul_le_inter_of_isUpperSet p hA hB hmA hmB

/-- **Harris–FKG inequality for decreasing graph properties** (`ℝ`-valued) on countable `V`. -/
theorem binomialRandom_real_mul_le_inter_of_isLowerSet {V : Type*} [Countable V] (p : unitInterval)
    {A B : Set (SimpleGraph V)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (G(V, p)).real A * (G(V, p)).real B ≤ (G(V, p)).real (A ∩ B) := by
  have : Countable (Sym2 V) := countable_sym2 V
  rw [binomialRandom_real_eq_setBernoulli_preimage p hmA,
    binomialRandom_real_eq_setBernoulli_preimage p hmB,
    binomialRandom_real_eq_setBernoulli_preimage p (hmA.inter hmB), Set.preimage_inter]
  exact ProbabilityTheory.setBernoulli_real_mul_le_inter_of_isLowerSet Sym2.diagSetᶜ p
    (hA.preimage (monotone_fromEdgeSet V)) (hB.preimage (monotone_fromEdgeSet V))
    (hmA.preimage measurable_fromEdgeSet) (hmB.preimage measurable_fromEdgeSet)

/-- **Harris–FKG inequality for decreasing graph properties** (`ℝ≥0∞`-valued) on countable `V`. -/
theorem binomialRandom_mul_le_inter_of_isLowerSet {V : Type*} [Countable V] (p : unitInterval)
    {A B : Set (SimpleGraph V)} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    G(V, p) A * G(V, p) B ≤ G(V, p) (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact binomialRandom_real_mul_le_inter_of_isLowerSet p hA hB hmA hmB

/-- **Harris–FKG negative correlation inequality** (`ℝ`-valued) on countable `V`. -/
theorem binomialRandom_real_inter_le_mul_of_isUpperSet_of_isLowerSet {V : Type*} [Countable V]
    (p : unitInterval) {A B : Set (SimpleGraph V)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    (G(V, p)).real (A ∩ B) ≤ (G(V, p)).real A * (G(V, p)).real B := by
  have : Countable (Sym2 V) := countable_sym2 V
  rw [binomialRandom_real_eq_setBernoulli_preimage p (hmA.inter hmB),
    binomialRandom_real_eq_setBernoulli_preimage p hmA,
    binomialRandom_real_eq_setBernoulli_preimage p hmB, Set.preimage_inter]
  exact ProbabilityTheory.setBernoulli_real_inter_le_mul_of_isUpperSet_of_isLowerSet Sym2.diagSetᶜ p
    (hA.preimage (monotone_fromEdgeSet V)) (hB.preimage (monotone_fromEdgeSet V))
    (hmA.preimage measurable_fromEdgeSet) (hmB.preimage measurable_fromEdgeSet)

/-- **Harris–FKG negative correlation inequality** (`ℝ≥0∞`-valued) on countable `V`. -/
theorem binomialRandom_inter_le_mul_of_isUpperSet_of_isLowerSet {V : Type*} [Countable V]
    (p : unitInterval) {A B : Set (SimpleGraph V)} (hA : IsUpperSet A) (hB : IsLowerSet B)
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) :
    G(V, p) (A ∩ B) ≤ G(V, p) A * G(V, p) B := by
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact binomialRandom_real_inter_le_mul_of_isUpperSet_of_isLowerSet p hA hB hmA hmB

end SymmetriesCylindersAndFKG

/-! ### 2. Conditioning equivalence and binomial mixture bridge -/

section ConditioningAndMixture

/-- For `0 < p < 1` and `m ≤ (Fintype.card V).choose 2`, the `m`-edge fiber has strictly positive
probability under `G(V, p)`. -/
theorem binomialRandom_real_edgeSet_ncard_pos {V : Type*} [Fintype V] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ≤ (Fintype.card V).choose 2) :
    0 < (G(V, p)).real {G : SimpleGraph V | G.edgeSet.ncard = m} := by
  rw [binomialRandom_real_edgeSet_ncard_eq, ite_eq_left hm]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hm)) (pow_pos hp0 m))
    (pow_pos (sub_pos.mpr hp1) _)

/-- `ℝ≥0∞` nonvanishing of `G(V, p) {G | G.edgeSet.ncard = m}` for `0 < p < 1` and
`m ≤ (Fintype.card V).choose 2`. -/
theorem binomialRandom_edgeSet_ncard_ne_zero {V : Type*} [Fintype V] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ≤ (Fintype.card V).choose 2) :
    G(V, p) {G : SimpleGraph V | G.edgeSet.ncard = m} ≠ 0 := by
  intro h0
  have hpos := binomialRandom_real_edgeSet_ncard_pos (V := V) hp0 hp1 hm
  simp [measureReal_def, h0] at hpos

/-- **Exact conditioning equivalence**: for `0 < p < 1` and `m ≤ (Fintype.card V).choose 2`,
conditioning `G(V, p)` on `{G | G.edgeSet.ncard = m}` recovers the uniform `m`-edge Erdős–Rényi
measure `uniformRandom V m`. -/
theorem cond_binomialRandom_edgeSet_ncard_eq {V : Type*} [Fintype V] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ≤ (Fintype.card V).choose 2) :
    (G(V, p))[|{G : SimpleGraph V | G.edgeSet.ncard = m}] = uniformRandom V m := by
  classical
  let E : Set (SimpleGraph V) := {G | G.edgeSet.ncard = m}
  have hmE : MeasurableSet E := (Set.toFinite E).measurableSet
  ext A
  rw [ProbabilityTheory.cond_apply hmE, Set.inter_comm, uniformRandom_apply]
  have hinter := binomialRandom_inter_edgeSet_ncard_eq p A m
  have hdenom := binomialRandom_edgeSet_ncard_eq (V := V) p m
  rw [ite_eq_left hm] at hdenom
  set w : ℝ≥0∞ :=
    (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m)
  have hw0 : w ≠ 0 := by
    have hp0' : (toNNReal p : ℝ≥0∞) ≠ 0 :=
      fun h ↦ hp0.ne' (by simpa using congrArg ENNReal.toReal h)
    have hp1' : (toNNReal (σ p) : ℝ≥0∞) ≠ 0 := by
      have hsub : (0 : ℝ) < 1 - (p : ℝ) := sub_pos.mpr hp1
      exact fun h ↦ hsub.ne' (by simpa [unitInterval.coe_symm_eq] using congrArg ENNReal.toReal h)
    exact mul_ne_zero (pow_ne_zero m hp0') (pow_ne_zero _ hp1')
  have hwtop : w ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  change (G(V, p) E)⁻¹ * G(V, p) (A ∩ E) = _
  rw [hdenom, hinter, mul_assoc (((Fintype.card V).choose 2).choose m : ℝ≥0∞),
    mul_assoc ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞), ENNReal.mul_inv (Or.inr hwtop)
    (Or.inr hw0)]
  calc
    ((((Fintype.card V).choose 2).choose m : ℝ≥0∞)⁻¹ * w⁻¹) *
        (({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) * w)
      = ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) *
          ((((Fintype.card V).choose 2).choose m : ℝ≥0∞)⁻¹ * (w⁻¹ * w)) := by ring
    _ = ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) /
          (((Fintype.card V).choose 2).choose m : ℝ≥0∞) := by
          rw [ENNReal.inv_mul_cancel hw0 hwtop, mul_one, div_eq_mul_inv]

/-- `ℝ≥0∞` event form of the conditioning equivalence between `G(V, p)` and `uniformRandom V m`. -/
theorem cond_binomialRandom_edgeSet_ncard_apply {V : Type*} [Fintype V] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ≤ (Fintype.card V).choose 2)
    (A : Set (SimpleGraph V)) :
    (G(V, p))[A | {G : SimpleGraph V | G.edgeSet.ncard = m}] = uniformRandom V m A := by
  rw [cond_binomialRandom_edgeSet_ncard_eq hp0 hp1 hm]

/-- Real event form of the conditioning equivalence between `G(V, p)` and `uniformRandom V m`. -/
theorem cond_binomialRandom_real_edgeSet_ncard_apply {V : Type*} [Fintype V] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {m : ℕ} (hm : m ≤ (Fintype.card V).choose 2)
    (A : Set (SimpleGraph V)) :
    ((G(V, p))[|{G : SimpleGraph V | G.edgeSet.ncard = m}]).real A =
      (uniformRandom V m).real A := by
  rw [cond_binomialRandom_edgeSet_ncard_eq hp0 hp1 hm]

/-- **Measure-level binomial mixture identity**: unconditionally for every `p : unitInterval`
(including `0` and `1`), `G(V, p)` is the binomial mixture of `uniformRandom V m` over
`0 ≤ m ≤ (Fintype.card V).choose 2`. -/
theorem binomialRandom_eq_sum_uniformRandom {V : Type*} [Fintype V] (p : unitInterval) :
    G(V, p) =
      ∑ m ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        ((((Fintype.card V).choose 2).choose m : ℝ≥0∞) *
          (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m)) • uniformRandom V m := by
  classical
  ext A
  rw [sum_apply]
  have hpart : A = ⋃ m ∈ Finset.range ((Fintype.card V).choose 2 + 1),
      A ∩ {G : SimpleGraph V | G.edgeSet.ncard = m} := by
    ext G
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hG ↦ ⟨G.edgeSet.ncard, Nat.lt_succ_of_le (edgeSet_ncard_le_choose_two G), hG, rfl⟩,
      fun ⟨_, _, hG, _⟩ ↦ hG⟩
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.range ((Fintype.card V).choose 2 + 1)) : Set ℕ)
      (fun m ↦ A ∩ {G : SimpleGraph V | G.edgeSet.ncard = m}) :=
    fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun G h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  conv_lhs => rw [hpart]
  rw [measure_biUnion_finset hdisj fun _ _ ↦ (Set.toFinite _).measurableSet]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ (Fintype.card V).choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hc0 : (((Fintype.card V).choose 2).choose m : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne'
  have hctop : (((Fintype.card V).choose 2).choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [smul_apply, smul_eq_mul, uniformRandom_apply, binomialRandom_inter_edgeSet_ncard_eq]
  set c : ℝ≥0∞ := (((Fintype.card V).choose 2).choose m : ℝ≥0∞)
  set w : ℝ≥0∞ :=
    (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m)
  calc
    ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) *
        (toNNReal p : ℝ≥0∞) ^ m * (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m)
      = w * (({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) * (c * c⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]; ring
    _ = c * (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m) *
          (({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) / c) := by
          rw [div_eq_mul_inv]; ring

/-- `ℝ≥0∞` event law of total probability expressing `G(V, p) A` as a binomial mixture of
`uniformRandom V m A` for all `p : unitInterval`. -/
theorem binomialRandom_apply_eq_sum_uniformRandom {V : Type*} [Fintype V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    G(V, p) A =
      ∑ m ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        (((Fintype.card V).choose 2).choose m : ℝ≥0∞) *
          (toNNReal p : ℝ≥0∞) ^ m *
          (toNNReal (σ p) : ℝ≥0∞) ^ ((Fintype.card V).choose 2 - m) *
          uniformRandom V m A := by
  conv_lhs => rw [binomialRandom_eq_sum_uniformRandom p]
  simp

/-- Real event law of total probability expressing `(G(V, p)).real A` as a binomial mixture of
`(uniformRandom V m).real A` unconditionally for all `p : unitInterval`. -/
theorem binomialRandom_real_apply_eq_sum_uniformRandom {V : Type*} [Fintype V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    (G(V, p)).real A =
      ∑ m ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        (((Fintype.card V).choose 2).choose m : ℝ) *
          (p : ℝ) ^ m * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - m) *
          (uniformRandom V m).real A := by
  rw [measureReal_def, binomialRandom_apply_eq_sum_uniformRandom, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [measureReal_def]
  · intro m hm
    have hm_le : m ≤ (Fintype.card V).choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have : IsProbabilityMeasure (uniformRandom V m) := isProbabilityMeasure_uniformRandom hm_le
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top ENNReal.coe_ne_top))
        (ENNReal.pow_ne_top ENNReal.coe_ne_top))
      (measure_ne_top _ _)

/-- **Expectation binomial mixture identity**: unconditionally for every `p : unitInterval` and
every observable `f : SimpleGraph V → ℝ`, the expectation under `G(V, p)` equals the binomial
mixture of expectations under `uniformRandom V m`. -/
theorem integral_binomialRandom_eq_sum_uniformRandom {V : Type*} [Fintype V] (p : unitInterval)
    (f : SimpleGraph V → ℝ) :
    ∫ G, f G ∂G(V, p) =
      ∑ m ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        (((Fintype.card V).choose 2).choose m : ℝ) *
          (p : ℝ) ^ m * (1 - (p : ℝ)) ^ ((Fintype.card V).choose 2 - m) *
          ∫ G, f G ∂uniformRandom V m := by
  classical
  rw [integral_fintype (f := f) Integrable.of_finite]
  simp_rw [smul_eq_mul, binomialRandom_real_apply_eq_sum_uniformRandom p, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ (Fintype.card V).choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have : IsProbabilityMeasure (uniformRandom V m) := isProbabilityMeasure_uniformRandom hm_le
  rw [integral_fintype (f := f) Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ ↦ by simp [smul_eq_mul, mul_assoc]

end ConditioningAndMixture

end SimpleGraph
