module

public import PaperLib.Combinatorics.Hypergraph.Hypergraphon

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Random Hypergraph Sampling from Hypergraphons

This module defines the canonical random `n`-vertex sample `𝔾(n, W)` (`sampleHypergraph`) of a
`k`-hypergraphon `W` on `SampleSpace k n = BoundedSubIdx (Fin n) k → ℝ` equipped with the product
unit-interval measure `sampleMeasure k n`, and proves the subgraph containment identity and
embedding union bound:

1. **Subgraph containment probability (`prob_edges_subset_sampleHypergraph`)**: for every
   `k`-uniform hypergraph `F` on `Fin n`, `ℙ[F.edges ⊆ E(𝔾(n, W))] = t(F, W)`.
2. **Embedding union bound (`prob_embeds_sampleHypergraph_le`)**: for every `k`-uniform hypergraph
   `F` on `Fin r`, `ℙ[F.Embeds 𝔾(n, W)] ≤ n! * t(F, W)`.

## Main declarations

* `UniformHypergraphon.SampleSpace`, `UniformHypergraphon.sampleMeasure`
* `UniformHypergraphon.sampleHypergraph`
* `UniformHypergraphon.mem_edges_sampleHypergraph_iff`
* `UniformHypergraphon.measurableSet_sampleHypergraph`
* `UniformHypergraphon.prob_edges_subset_sampleHypergraph`
* `UniformHypergraphon.prob_embeds_sampleHypergraph_le`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal

namespace UniformHypergraphon

/-! ### Canonical sample space and random `n`-sample `𝔾(n, W)` -/

section SampleDef

/-- Canonical probability sample space `[0, 1)^{r([n], k)}` for sampling a `k`-uniform
hypergraph on `Fin n` from a `k`-hypergraphon. -/
abbrev SampleSpace (k n : ℕ) : Type :=
  BoundedSubIdx (Fin n) k → ℝ

/-- Product unit-interval probability measure on `SampleSpace k n`. -/
noncomputable def sampleMeasure (k n : ℕ) : Measure (SampleSpace k n) :=
  Measure.pi fun _ : BoundedSubIdx (Fin n) k ↦ unitIntervalMeasure

/-- Definitional unfolding of `sampleMeasure`. -/
lemma sampleMeasure_def (k n : ℕ) :
    sampleMeasure k n = Measure.pi fun _ : BoundedSubIdx (Fin n) k ↦ unitIntervalMeasure := rfl

/-- Measure of a measurable cylinder in `sampleMeasure k n`. -/
@[simp]
lemma sampleMeasure_univ_pi (k n : ℕ) (s : BoundedSubIdx (Fin n) k → Set ℝ) :
    sampleMeasure k n (Set.univ.pi s) =
      ∏ i : BoundedSubIdx (Fin n) k, unitIntervalMeasure (s i) :=
  Measure.pi_pi (fun _ ↦ unitIntervalMeasure) s

instance instIsProbabilityMeasureSampleMeasure (k n : ℕ) :
    IsProbabilityMeasure (sampleMeasure k n) := by
  rw [sampleMeasure_def]
  infer_instance

/-- Random `k`-uniform hypergraph `𝔾(n, W)` on `Fin n` realized on `SampleSpace k n` (for `1 ≤ k`):
each `k`-subset `e ⊆ Fin n` is included as an edge iff its uniform coordinate `ω e` is strictly
less than `W(x|_{r_<(e)})`, where `x` restricts `ω` to `BoundedSubIdx (Fin n) (k - 1)`. -/
noncomputable def sampleHypergraph {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (n : ℕ)
    (ω : SampleSpace k n) : UniformHypergraph k (Fin n) where
  edges :=
    Finset.univ.filter fun e : Finset (Fin n) ↦
      ∃ he : #e = k, ω ⟨e, by omega, by omega⟩ <
        W.edgeEval e he (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩)
  edge_card e he := (Finset.mem_filter.mp he).2.choose

/-- Characterization of edge membership in `sampleHypergraph W hk n ω`. -/
lemma mem_edges_sampleHypergraph_iff {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (n : ℕ)
    (ω : SampleSpace k n) (e : Finset (Fin n)) (he : #e = k) :
    e ∈ (sampleHypergraph W hk n ω).edges ↔
      ω ⟨e, by omega, by omega⟩ < W.edgeEval e he (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩) := by
  simp only [sampleHypergraph, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he, h⟩⟩

/-- Every predicate on `sampleHypergraph W hk n ω` defines a Borel-measurable event on
`SampleSpace k n`. -/
lemma measurableSet_sampleHypergraph {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (n : ℕ)
    (P : UniformHypergraph k (Fin n) → Prop) :
    MeasurableSet {ω : SampleSpace k n | P (sampleHypergraph W hk n ω)} := by
  classical
  have hedge_meas : ∀ e : Finset (Fin n),
      MeasurableSet {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} := by
    intro e
    by_cases he : #e = k
    · have heq : {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} =
          {ω : SampleSpace k n |
            ω ⟨e, by omega, by omega⟩ <
              W.edgeEval e he (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩)} := by
        ext ω
        exact mem_edges_sampleHypergraph_iff W hk n ω e he
      rw [heq]
      have hm1 : Measurable (fun ω : SampleSpace k n ↦ ω ⟨e, by omega, by omega⟩) :=
        measurable_pi_apply _
      have hm2 : Measurable (fun ω : SampleSpace k n ↦
          W.edgeEval e he (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩)) :=
        (W.measurable_edgeEval e he).comp (measurable_pi_iff.mpr fun B ↦ measurable_pi_apply _)
      exact measurableSet_lt hm1 hm2
    · have hemp : {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact he ((sampleHypergraph W hk n ω).edge_card e h)
      rw [hemp]
      exact MeasurableSet.empty
  let toEdges : SampleSpace k n → Finset (Finset (Fin n)) :=
    fun ω ↦ (sampleHypergraph W hk n ω).edges
  have htoEdges_meas : Measurable toEdges := by
    intro S _
    rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable S) fun E _ ↦ ?_
    have heq : toEdges ⁻¹' ({E} : Set (Finset (Finset (Fin n)))) =
        (⋂ e ∈ E, {ω | e ∈ (sampleHypergraph W hk n ω).edges}) ∩
          (⋂ e ∈ (Finset.univ \ E), {ω | e ∉ (sampleHypergraph W hk n ω).edges}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, toEdges, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.ext_iff]
      exact ⟨fun h ↦ ⟨fun e he ↦ (h e).mpr he, fun e hnot he ↦ hnot ((h e).mp he)⟩,
        fun ⟨h1, h2⟩ e ↦ ⟨fun he ↦ by_contra fun hnot ↦ h2 e hnot he, h1 e⟩⟩
    rw [heq]
    exact (MeasurableSet.biInter (Finset.countable_toSet E) fun e _ ↦ hedge_meas e).inter
      (MeasurableSet.biInter (Finset.countable_toSet _) fun e _ ↦ (hedge_meas e).compl)
  let Q : Finset (Finset (Fin n)) → Prop := fun E ↦
    ∃ hE : ∀ e ∈ E, #e = k, P ⟨E, hE⟩
  have hQ_meas : MeasurableSet {E : Finset (Finset (Fin n)) | Q E} := by
    rw [← Set.biUnion_of_singleton {E : Finset (Finset (Fin n)) | Q E}]
    exact MeasurableSet.biUnion (Set.to_countable _) fun E _ ↦ measurableSet_singleton E
  have hset_eq : {ω : SampleSpace k n | P (sampleHypergraph W hk n ω)} = toEdges ⁻¹' {E | Q E} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, toEdges, Q]
    exact ⟨fun hP ↦ ⟨(sampleHypergraph W hk n ω).edge_card, hP⟩, fun ⟨_, hP⟩ ↦ hP⟩
  rw [hset_eq]
  exact htoEdges_meas hQ_meas

end SampleDef

/-! ### Edge-containment probability `ℙ[E(F) ⊆ E(𝔾(n, W))] = t(F, W)` -/

section SubgraphProb

private abbrev TopEdgeIdx (k n : ℕ) : Type :=
  {S : BoundedSubIdx (Fin n) k // #S.val = k}

private def splitSample {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    SampleSpace k n ≃ (BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ) where
  toFun ω := (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩, fun E ↦ ω E.val)
  invFun p S :=
    if hS : #S.val = k then p.2 ⟨S, hS⟩
    else p.1 ⟨S.val, S.property.1, by have := S.property.2; omega⟩
  left_inv ω := by
    funext S
    by_cases hS : #S.val = k
    · simp [hS]
    · simp [hS]
  right_inv p := by
    refine Prod.ext (funext fun B ↦ ?_) (funext fun E ↦ ?_)
    · have hne : #B.val ≠ k := by have := B.property.2; omega
      simp [hne]
    · simp [E.property]

private lemma measurePreserving_splitSample {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    MeasurePreserving (splitSample hk n) (sampleMeasure k n)
      ((Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure).prod
        (Measure.pi fun _ : TopEdgeIdx k n ↦ unitIntervalMeasure)) := by
  classical
  let μX := Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure
  let μY := Measure.pi fun _ : TopEdgeIdx k n ↦ unitIntervalMeasure
  let e : SampleSpace k n ≃ᵐ
      (BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ) :=
    { toEquiv := splitSample hk n
      measurable_toFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      measurable_invFun := measurable_pi_iff.mpr fun S ↦ by
        by_cases hS : #S.val = k
        · have heq : (fun p : (BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ) ↦
              (splitSample hk n).symm p S) = fun p ↦ p.2 ⟨S, hS⟩ := by
            ext p; simp [splitSample, hS]
          rw [heq]
          exact (measurable_pi_apply (⟨S, hS⟩ : TopEdgeIdx k n)).comp measurable_snd
        · have hle : #S.val ≤ k - 1 := by have := S.property.2; omega
          have heq : (fun p : (BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ) ↦
              (splitSample hk n).symm p S) = fun p ↦ p.1 ⟨S.val, S.property.1, hle⟩ := by
            ext p; simp [splitSample, hS]
          rw [heq]
          exact (measurable_pi_apply
            (⟨S.val, S.property.1, hle⟩ : BoundedSubIdx (Fin n) (k - 1))).comp
            measurable_fst }
  have hsymm : MeasurePreserving e.symm (μX.prod μY) (sampleMeasure k n) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
    let s₁ : BoundedSubIdx (Fin n) (k - 1) → Set ℝ := fun B ↦ s ⟨B.val, B.property.1, by omega⟩
    let s₂ : TopEdgeIdx k n → Set ℝ := fun E ↦ s E.val
    have hpre : e.symm ⁻¹' Set.univ.pi s = (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
      ext ⟨x, y⟩
      change (splitSample hk n).symm (x, y) ∈ Set.univ.pi s ↔
        (x, y) ∈ (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂)
      simp only [Set.mem_univ_pi, Set.mem_prod, s₁, s₂]
      constructor
      · intro h
        refine ⟨fun B ↦ ?_, fun E ↦ ?_⟩
        · have hne : #B.val ≠ k := by have := B.property.2; omega
          have hB := h ⟨B.val, B.property.1, by omega⟩
          dsimp only [splitSample, Equiv.coe_fn_symm_mk] at hB
          split_ifs at hB with hc
          · exact (hne hc).elim
          · exact hB
        · have hE := h E.val
          dsimp only [splitSample, Equiv.coe_fn_symm_mk] at hE
          split_ifs at hE with hc
          · exact hE
          · exact (hc E.property).elim
      · rintro ⟨hx, hy⟩ S
        dsimp only [splitSample, Equiv.coe_fn_symm_mk]
        split_ifs with hS
        · exact hy ⟨S, hS⟩
        · exact hx ⟨S.val, S.property.1, by have := S.property.2; omega⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi _ s₁, Measure.pi_pi _ s₂]
    conv_rhs =>
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun S : BoundedSubIdx (Fin n) k ↦ #S.val = k), mul_comm]
    congr 1
    · refine Finset.prod_bij (fun B _ ↦ (⟨B.val, B.property.1, by omega⟩ : BoundedSubIdx (Fin n) k))
        (fun B _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change #B.val ≠ k
          have := B.property.2; omega⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun u : BoundedSubIdx (Fin n) k ↦ u.val) h))
        (fun S hS ↦ by
          have hne : #S.val ≠ k := (Finset.mem_filter.mp hS).2
          have hle : #S.val ≤ k - 1 := by have := S.property.2; omega
          exact ⟨⟨S.val, S.property.1, hle⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.prod_bij (fun E _ ↦ E.val)
        (fun E _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, E.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
  exact hsymm.symm

/-- **Subgraph containment probability (`t(F, W) = ℙ[E(F) ⊆ E(𝔾(n, W))]`)**: for `1 ≤ k`, every
`k`-hypergraphon `W`, and every `k`-uniform hypergraph `F` on `Fin n`, the probability that
`F.edges ⊆ (sampleHypergraph W hk n ω).edges` equals `W.homDensity F`. -/
theorem prob_edges_subset_sampleHypergraph {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (n : ℕ)
    (F : UniformHypergraph k (Fin n)) :
    (sampleMeasure k n).real {ω | F.edges ⊆ (sampleHypergraph W hk n ω).edges} =
      W.homDensity F := by
  let μX := Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure
  let μY := Measure.pi fun _ : TopEdgeIdx k n ↦ unitIntervalMeasure
  have hmp := measurePreserving_splitSample hk n
  let event : Set ((BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ)) :=
    {p | ∀ e : F.edges, p.2 ⟨⟨e.val, by have := F.edge_card e.val e.property; omega,
      by have := F.edge_card e.val e.property; omega⟩, F.edge_card e.val e.property⟩ <
      W.edgeEval e.val (F.edge_card e.val e.property) p.1}
  have hpre : splitSample hk n ⁻¹' event = {ω | F.edges ⊆ (sampleHypergraph W hk n ω).edges} := by
    ext ω
    simp only [Set.mem_preimage, event, Set.mem_ofPred_eq, splitSample, Equiv.coe_fn_mk]
    constructor
    · intro h e he
      exact (mem_edges_sampleHypergraph_iff W hk n ω e (F.edge_card e he)).mpr (h ⟨e, he⟩)
    · intro h ⟨e, he⟩
      exact (mem_edges_sampleHypergraph_iff W hk n ω e (F.edge_card e he)).mp (h he)
  have hevent_meas : MeasurableSet event := by
    have heq : event = ⋂ e : F.edges,
        {p : (BoundedSubIdx (Fin n) (k - 1) → ℝ) × (TopEdgeIdx k n → ℝ) |
          p.2 ⟨⟨e.val, by have := F.edge_card e.val e.property; omega,
            by have := F.edge_card e.val e.property; omega⟩, F.edge_card e.val e.property⟩ <
          W.edgeEval e.val (F.edge_card e.val e.property) p.1} := by
      ext p; simp [event]
    rw [heq]
    refine MeasurableSet.iInter fun e ↦ measurableSet_lt ?_ ?_
    · exact (measurable_pi_apply _).comp measurable_snd
    · exact (W.measurable_edgeEval e.val (F.edge_card e.val e.property)).comp measurable_fst
  have hreal_eq : (sampleMeasure k n).real {ω | F.edges ⊆ (sampleHypergraph W hk n ω).edges} =
      (μX.prod μY).real event := by
    rw [← hpre, Measure.real_def, ← Measure.map_apply hmp.measurable hevent_meas, hmp.map_eq,
      Measure.real_def]
  rw [hreal_eq, Measure.real_def, Measure.prod_apply hevent_meas]
  have hslice : ∀ x : BoundedSubIdx (Fin n) (k - 1) → ℝ,
      μY (Prod.mk x ⁻¹' event) =
        ENNReal.ofReal
          (∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x) := by
    intro x
    let idxOf (e : F.edges) : TopEdgeIdx k n :=
      ⟨⟨e.val, by have := F.edge_card e.val e.property; omega,
        by have := F.edge_card e.val e.property; omega⟩, F.edge_card e.val e.property⟩
    have hidx_inj : Function.Injective idxOf := fun e₁ e₂ h ↦
      Subtype.ext (congrArg (fun u : TopEdgeIdx k n ↦ u.val.val) h)
    let s : TopEdgeIdx k n → Set ℝ := fun E ↦
      if h : ∃ e : F.edges, idxOf e = E then
        Set.Iio (W.edgeEval (Classical.choose h).val (F.edge_card (Classical.choose h).val
          (Classical.choose h).property) x)
      else Set.univ
    have hpre_x : Prod.mk x ⁻¹' event = Set.univ.pi s := by
      ext y
      simp only [Set.mem_preimage, event, Set.mem_ofPred_eq, Set.mem_univ_pi, s]
      constructor
      · intro hy E
        split_ifs with h
        · obtain ⟨e, rfl⟩ := h
          have hch : Classical.choose (⟨e, rfl⟩ : ∃ e', idxOf e' = idxOf e) = e :=
            hidx_inj (Classical.choose_spec (⟨e, rfl⟩ : ∃ e', idxOf e' = idxOf e))
          rw [hch]
          exact hy e
        · trivial
      · intro hy e
        have he := hy (idxOf e)
        have hex : ∃ e', idxOf e' = idxOf e := ⟨e, rfl⟩
        simp only [hex, ↓reduceDIte] at he
        have hch : Classical.choose hex = e := hidx_inj (Classical.choose_spec hex)
        rwa [hch] at he
    rw [hpre_x, Measure.pi_pi (fun _ : TopEdgeIdx k n ↦ unitIntervalMeasure) s]
    have hprod_sub : (∏ E : TopEdgeIdx k n, unitIntervalMeasure (s E)) =
        ∏ e ∈ F.edges.attach, unitIntervalMeasure (s (idxOf e)) := by
      rw [← Finset.prod_subset (Finset.subset_univ (F.edges.attach.image idxOf))]
      · exact Finset.prod_image fun a _ b _ h ↦ hidx_inj h
      · intro E _ hnot
        have hnot' : ¬ ∃ e : F.edges, idxOf e = E := fun ⟨e, he⟩ ↦
          hnot (Finset.mem_image.mpr ⟨e, Finset.mem_attach _ e, he⟩)
        dsimp only [s]
        simp [hnot']
    rw [hprod_sub]
    have hfac : ∀ e : F.edges,
        unitIntervalMeasure (s (idxOf e)) =
          ENNReal.ofReal (W.edgeEval e.val (F.edge_card e.val e.property) x) := fun e ↦ by
      have hex : ∃ e', idxOf e' = idxOf e := ⟨e, rfl⟩
      have hch : Classical.choose hex = e := hidx_inj (Classical.choose_spec hex)
      simp only [s, hex, ↓reduceDIte, hch]
      exact unitIntervalMeasure_Iio (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).2
    simp_rw [hfac]
    rw [ENNReal.ofReal_prod_of_nonneg fun e _ ↦
      (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1]
  simp_rw [hslice]
  have hint_nn : 0 ≤ ∫ x,
      ∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x ∂μX :=
    integral_nonneg fun x ↦ Finset.prod_nonneg fun e _ ↦
      (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1
  have hint_int : Integrable (fun x : BoundedSubIdx (Fin n) (k - 1) → ℝ ↦
      ∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) x) μX := by
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun e _ ↦
        (W.measurable_edgeEval e.val (F.edge_card e.val e.property)).aestronglyMeasurable)
      1 (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun e _ ↦
      (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1)]
    induction F.edges.attach using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have hprod_nn : 0 ≤ ∏ e ∈ t, W.edgeEval e.val (F.edge_card e.val e.property) x :=
        Finset.prod_nonneg fun e _ ↦ (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1
      calc W.edgeEval a.val (F.edge_card a.val a.property) x *
              ∏ e ∈ t, W.edgeEval e.val (F.edge_card e.val e.property) x
          ≤ 1 * ∏ e ∈ t, W.edgeEval e.val (F.edge_card e.val e.property) x :=
            mul_le_mul_of_nonneg_right
              (W.edgeEval_mem_Icc a.val (F.edge_card a.val a.property) x).2 hprod_nn
        _ = ∏ e ∈ t, W.edgeEval e.val (F.edge_card e.val e.property) x := one_mul _
        _ ≤ 1 := ih
  rw [← ofReal_integral_eq_lintegral_ofReal hint_int
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun e _ ↦
      (W.edgeEval_mem_Icc e.val (F.edge_card e.val e.property) x).1),
    ENNReal.toReal_ofReal hint_nn, Hypergraphon.homDensity_def]

private def embedHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r)) (φ : Fin r ↪ Fin n) :
    UniformHypergraph k (Fin n) where
  edges := F.edges.map (Finset.mapEmbedding φ).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simp [F.edge_card e₀ he₀]

private noncomputable def embedRangeHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r))
    (φ : Fin r ↪ Fin n) : UniformHypergraph k (Set.range φ) where
  edges := F.edges.map (Finset.mapEmbedding
    (Equiv.ofInjective φ φ.injective).toEmbedding).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simp [F.edge_card e₀ he₀]

private noncomputable def isoEmbedRangeHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r))
    (φ : Fin r ↪ Fin n) :
    F.Iso (embedRangeHypergraph F φ) where
  toEquiv := Equiv.ofInjective φ φ.injective
  mem_edges_iff {e} _ := by
    simp only [embedRangeHypergraph, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩,
      fun ⟨e₀, he₀, hEq⟩ ↦ (Finset.map_injective
        (Equiv.ofInjective φ φ.injective).toEmbedding hEq) ▸ he₀⟩

private lemma homDensity_embedHypergraph {k r n : ℕ} (W : Hypergraphon k)
    (F : UniformHypergraph k (Fin r)) (φ : Fin r ↪ Fin n) :
    W.homDensity (embedHypergraph F φ) = W.homDensity F := by
  have h1 : W.homDensity F = W.homDensity (embedRangeHypergraph F φ) :=
    W.homDensity_congr (isIso_iff.mpr ⟨isoEmbedRangeHypergraph F φ⟩)
  rw [h1, Hypergraphon.homDensity_def, Hypergraphon.homDensity_def]
  let inc : Set.range φ → Fin n := Subtype.val
  have hinc_inj : Function.Injective inc := Subtype.val_injective
  let μN := Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure
  let μR := Measure.pi fun _ : BoundedSubIdx (Set.range φ) (k - 1) ↦ unitIntervalMeasure
  let proj : (BoundedSubIdx (Fin n) (k - 1) → ℝ) → (BoundedSubIdx (Set.range φ) (k - 1) → ℝ) :=
    fun x S ↦ x ⟨S.val.map ⟨inc, hinc_inj⟩, by simp [S.property.1], by simp [S.property.2]⟩
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hproj_mp : MeasurePreserving proj μN μR := by
    refine ⟨hproj_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let liftIdx (S : BoundedSubIdx (Set.range φ) (k - 1)) : BoundedSubIdx (Fin n) (k - 1) :=
      ⟨S.val.map ⟨inc, hinc_inj⟩, by simp [S.property.1], by simp [S.property.2]⟩
    have hlift_inj : Function.Injective liftIdx := fun S₁ S₂ h ↦
      Subtype.ext (Finset.map_injective ⟨inc, hinc_inj⟩ (congrArg Subtype.val h))
    let sN : BoundedSubIdx (Fin n) (k - 1) → Set ℝ := fun T ↦
      if h : ∃ S, liftIdx S = T then s (Classical.choose h) else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi sN := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj, sN]
      constructor
      · intro hx T
        split_ifs with h
        · obtain ⟨S, rfl⟩ := h
          have hch : Classical.choose (⟨S, rfl⟩ : ∃ S', liftIdx S' = liftIdx S) = S :=
            hlift_inj (Classical.choose_spec (⟨S, rfl⟩ : ∃ S', liftIdx S' = liftIdx S))
          rw [hch]
          exact hx S
        · trivial
      · intro hx S
        have hS := hx (liftIdx S)
        have hex : ∃ S', liftIdx S' = liftIdx S := ⟨S, rfl⟩
        simp only [hex, ↓reduceDIte] at hS
        have hch : Classical.choose hex = S := hlift_inj (Classical.choose_spec hex)
        rwa [hch] at hS
    rw [hpre, Measure.pi_pi _ sN]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image liftIdx))]
    · rw [Finset.prod_image fun a _ b _ h ↦ hlift_inj h]
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      have hex : ∃ S', liftIdx S' = liftIdx S := ⟨S, rfl⟩
      have hch : Classical.choose hex = S := hlift_inj (Classical.choose_spec hex)
      dsimp only [sN]
      split_ifs
      rw [hch]
    · intro T _ hnot
      have hnot' : ¬ ∃ S, liftIdx S = T := fun ⟨S, hS⟩ ↦
        hnot (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, hS⟩)
      dsimp only [sN]
      split_ifs
      simp
  let gR : (BoundedSubIdx (Set.range φ) (k - 1) → ℝ) → ℝ := fun y ↦
    ∏ e ∈ (embedRangeHypergraph F φ).edges.attach,
      W.edgeEval e.val ((embedRangeHypergraph F φ).edge_card e.val e.property) y
  have hgR_meas : AEStronglyMeasurable gR μR :=
    (Finset.measurable_fun_prod Finset.univ fun e _ ↦
      W.measurable_edgeEval e.val
        ((embedRangeHypergraph F φ).edge_card e.val e.property)).aestronglyMeasurable
  change (∫ x, ∏ e ∈ (embedHypergraph F φ).edges.attach,
      W.edgeEval e.val ((embedHypergraph F φ).edge_card e.val e.property) x ∂μN) = ∫ y, gR y ∂μR
  rw [← hproj_mp.map_eq, integral_map hproj_meas.aemeasurable (hproj_mp.map_eq.symm ▸ hgR_meas)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gR, proj]
  let mapEdge (e : (embedRangeHypergraph F φ).edges) : (embedHypergraph F φ).edges :=
    ⟨e.val.map ⟨inc, hinc_inj⟩, by
      rcases Finset.mem_map.mp e.property with ⟨e₀, he₀, heq⟩
      refine Finset.mem_map.mpr ⟨e₀, he₀, ?_⟩
      rw [← heq]
      ext v
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
        Function.Embedding.coeFn_mk, inc]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨φ a, ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨⟨_, ⟨a, rfl⟩⟩, ⟨b, hb, hEq⟩, rfl⟩
        have hab : b = a := by
          have := congrArg Subtype.val hEq
          exact φ.injective this
        subst hab
        exact ⟨b, hb, rfl⟩⟩
  symm
  refine Finset.prod_bij (fun (e : (embedRangeHypergraph F φ).edges) _ ↦ mapEdge e)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Finset.map_injective ⟨inc, hinc_inj⟩ (congrArg Subtype.val h)))
    (fun e₂ _ ↦ by
      rcases Finset.mem_map.mp e₂.property with ⟨e₀, he₀, heq⟩
      let e₁ : (embedRangeHypergraph F φ).edges :=
        ⟨e₀.map (Equiv.ofInjective φ φ.injective).toEmbedding,
          Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
      refine ⟨e₁, Finset.mem_attach _ _, Subtype.ext ?_⟩
      dsimp only [mapEdge, e₁]
      rw [← heq]
      ext v
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
        Function.Embedding.coeFn_mk, inc]
      constructor
      · rintro ⟨⟨_, ⟨a, rfl⟩⟩, ⟨b, hb, hEq⟩, rfl⟩
        have hab : b = a := φ.injective (congrArg Subtype.val hEq)
        subst hab
        exact ⟨b, hb, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨φ a, ⟨a, rfl⟩⟩, ⟨a, ha, rfl⟩, rfl⟩)
    (fun e _ ↦ ?_)
  let φ₁ : Fin k ≃ e.val :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe e.val).trans
      ((embedRangeHypergraph F φ).edge_card e.val e.property))).symm
  let φ₂ : Fin k ≃ (mapEdge e).val := φ₁.trans
    { toFun := fun u ↦ ⟨inc u.val, Finset.mem_map_of_mem _ u.property⟩
      invFun := fun v ↦
        ⟨(Finset.mem_map.mp v.property).choose, (Finset.mem_map.mp v.property).choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (hinc_inj (Finset.mem_map.mp
        (Finset.mem_map_of_mem ⟨inc, hinc_inj⟩ u.property)).choose_spec.2)
      right_inv := fun v ↦ Subtype.ext (Finset.mem_map.mp v.property).choose_spec.2 }
  rw [W.edgeEval_eq_of_equiv (mapEdge e).val
    ((embedHypergraph F φ).edge_card (mapEdge e).val (mapEdge e).property) φ₂ x]
  rw [Hypergraphon.edgeEval_def]
  congr 1
  ext S
  refine congrArg x (Subtype.ext ?_)
  dsimp only [proj]
  ext v
  simp only [Finset.mem_map, Function.Embedding.trans_apply,
    Function.Embedding.coe_subtype, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩,
    fun ⟨a, ha, hEq⟩ ↦ ⟨(φ₁ a).val, ⟨a, ha, rfl⟩, hEq⟩⟩

/-- Union bound over injective embeddings: for any `F : UniformHypergraph k (Fin r)`, the
probability that `sampleHypergraph W hk n ω` contains a copy of `F` is at most `n! * t(F, W)`. -/
theorem prob_embeds_sampleHypergraph_le {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (r n : ℕ)
    (F : UniformHypergraph k (Fin r)) :
    (sampleMeasure k n).real {ω | F.Embeds (sampleHypergraph W hk n ω)} ≤
      (n.factorial : ℝ) * W.homDensity F := by
  classical
  have hsub : {ω : SampleSpace k n | F.Embeds (sampleHypergraph W hk n ω)} ⊆
      ⋃ φ : Fin r ↪ Fin n,
        {ω : SampleSpace k n |
          (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges} := by
    intro ω hEmb
    rcases F.embeds_iff.mp hEmb with ⟨f, hIsEmb⟩
    rcases F.isEmbed_iff.mp hIsEmb with ⟨hinj, hhom⟩
    let φ : Fin r ↪ Fin n := ⟨f, hinj⟩
    refine Set.mem_iUnion.mpr ⟨φ, ?_⟩
    intro e he
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hmap : (Finset.mapEmbedding φ).toEmbedding e₀ = e₀.image φ := by
      ext v
      simp
    rw [hmap]
    exact (isHom_iff.mp hhom) e₀ he₀
  have hmono : (sampleMeasure k n).real {ω | F.Embeds (sampleHypergraph W hk n ω)} ≤
      (sampleMeasure k n).real (⋃ φ : Fin r ↪ Fin n,
        {ω | (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges}) :=
    measureReal_mono hsub
  have hunion : (sampleMeasure k n).real (⋃ φ : Fin r ↪ Fin n,
        {ω | (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges}) ≤
      ∑ φ : Fin r ↪ Fin n, (sampleMeasure k n).real
        {ω | (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges} :=
    measureReal_iUnion_fintype_le _
  have hterm : ∀ φ : Fin r ↪ Fin n,
      (sampleMeasure k n).real
          {ω | (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges} =
        W.homDensity F := fun φ ↦ by
    rw [prob_edges_subset_sampleHypergraph W hk n (embedHypergraph F φ),
      homDensity_embedHypergraph]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul] at hunion
  have hdesc_le : (n.descFactorial r : ℝ) ≤ (n.factorial : ℝ) := by
    by_cases hrn : r ≤ n
    · have hmul : (n - r).factorial * n.descFactorial r = n.factorial :=
        Nat.factorial_mul_descFactorial hrn
      have hle : n.descFactorial r ≤ n.factorial := by
        calc n.descFactorial r = 1 * n.descFactorial r := (Nat.one_mul _).symm
          _ ≤ (n - r).factorial * n.descFactorial r :=
            Nat.mul_le_mul_right _ (Nat.factorial_pos _)
          _ = n.factorial := hmul
      exact_mod_cast hle
    · push Not at hrn
      rw [Nat.descFactorial_of_lt hrn, Nat.cast_zero]
      positivity
  calc (sampleMeasure k n).real {ω | F.Embeds (sampleHypergraph W hk n ω)}
      ≤ (n.descFactorial r : ℝ) * W.homDensity F := hmono.trans hunion
    _ ≤ (n.factorial : ℝ) * W.homDensity F :=
        mul_le_mul_of_nonneg_right hdesc_le (W.homDensity_nonneg F)

end SubgraphProb

end UniformHypergraphon
