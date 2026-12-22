module

public import PaperLib.Combinatorics.Graphing.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.SetTheory.Descriptive.BoundedDegreeColoring
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Circulations and Potentials on Graphings

Theory of $d$-regular graphings, essentially acyclic graphings (treeings), $L^1$ and $L^2$
circulations, potential gradients, and Lovász's potential-vs-circulation criterion on standard
Borel spaces, following Lovász (*Flows on measurable spaces*, GAFA 2021) and Kun–Tóth.

## Main declarations

* `SimpleGraph.Graphing.IsRegular`, `SimpleGraph.Graphing.cycleVertexSet`,
  `SimpleGraph.Graphing.IsTreeing`, `SimpleGraph.Graphing.gradPotential`,
  `SimpleGraph.Graphing.vertexSum`, `SimpleGraph.Graphing.IsCirculation`,
  `SimpleGraph.Graphing.circulationSubspace`.
* `SimpleGraph.Graphing.integral_unnormEdgeMeasure_eq_integral_vertexSum`: disintegration of edge
  integrals along `borelEdgeBijection`.
* `SimpleGraph.Graphing.isCirculation_iff_integral_mul_gradPotential_eq_zero`,
  `SimpleGraph.Graphing.mem_circulationSubspace_iff_inner_eq_zero`: Lovász's
  potential-vs-circulation criterion.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SimpleGraph

namespace Graphing

section RegularityAndTreeings

variable {J : Type*} [MeasurableSpace J]

/-- A graphing `G` is **a.e. `d`-regular** if `G.deg x = d` for `G.measure`-almost every vertex
`x : J`. -/
@[expose] def IsRegular (G : Graphing J) (d : ℕ) : Prop :=
  ∀ᵐ x ∂G.measure, G.deg x = d

lemma isRegular_def (G : Graphing J) (d : ℕ) :
    G.IsRegular d = (∀ᵐ x ∂G.measure, G.deg x = d) := rfl

lemma isRegular_iff {G : Graphing J} {d : ℕ} :
    G.IsRegular d ↔ ∀ᵐ x ∂G.measure, G.deg x = d := Iff.rfl

/-- Set of vertices lying on a simple cycle of `G.graph`. -/
@[expose] def cycleVertexSet (G : Graphing J) : Set J :=
  {x : J | ∃ c : G.graph.Walk x x, c.IsCycle}

lemma cycleVertexSet_def (G : Graphing J) :
    G.cycleVertexSet = {x : J | ∃ c : G.graph.Walk x x, c.IsCycle} := rfl

@[simp, grind =] lemma mem_cycleVertexSet_iff {G : Graphing J} {x : J} :
    x ∈ G.cycleVertexSet ↔ ∃ c : G.graph.Walk x x, c.IsCycle := Iff.rfl

/-- A graphing `G` is a **treeing** (essentially acyclic) if the set of vertices lying on a simple
cycle of `G.graph` has `G.measure` zero. -/
@[expose] def IsTreeing (G : Graphing J) : Prop :=
  G.measure G.cycleVertexSet = 0

lemma isTreeing_def (G : Graphing J) :
    G.IsTreeing = (G.measure G.cycleVertexSet = 0) := rfl

lemma isTreeing_iff {G : Graphing J} :
    G.IsTreeing ↔ G.measure G.cycleVertexSet = 0 := Iff.rfl

lemma isTreeing_iff_ae_not_isCycle {G : Graphing J} :
    G.IsTreeing ↔ ∀ᵐ x ∂G.measure, ∀ c : G.graph.Walk x x, ¬ c.IsCycle := by
  rw [isTreeing_iff, cycleVertexSet_def, ae_iff]
  simp only [not_forall, Classical.not_not]

lemma IsTreeing.of_isAcyclic {G : Graphing J} (hacyc : G.graph.IsAcyclic) : G.IsTreeing := by
  rw [isTreeing_iff]
  have hemp : G.cycleVertexSet = ∅ := by
    ext x
    simp only [mem_cycleVertexSet_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    intro c
    exact hacyc c
  rw [hemp, measure_empty]

end RegularityAndTreeings

section RegularityStandardBorel

variable {J : Type*} [MeasurableSpace J]

/-- An a.e. `d`-regular graphing has `G.averageDegree = d`. -/
theorem IsRegular.averageDegree_eq {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d) :
    G.averageDegree = d := by
  rw [G.averageDegree_def]
  have hae : (fun x ↦ (G.deg x : ℝ)) =ᵐ[G.measure] fun _ ↦ (d : ℝ) :=
    hreg.mono fun x hx ↦ by simp [hx]
  rw [integral_congr_ae hae, integral_const]
  simp

/-- When `0 < d`, an a.e. `d`-regular graphing has `0 < G.averageDegree`. -/
theorem IsRegular.averageDegree_pos {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d)
    (hd : 0 < d) : 0 < G.averageDegree := by
  rw [hreg.averageDegree_eq]
  exact Nat.cast_pos.mpr hd

variable [StandardBorelSpace J]

/-- When `0 < d`, `G.edgeMeasure` is a probability measure for any a.e. `d`-regular graphing. -/
theorem IsRegular.isProbabilityMeasure_edgeMeasure {G : Graphing J} {d : ℕ}
    (hreg : G.IsRegular d) (hd : 0 < d) : IsProbabilityMeasure G.edgeMeasure :=
  G.isProbabilityMeasure_edgeMeasure (hreg.averageDegree_pos hd)

/-- For an a.e. `d`-regular graphing with `0 < d`, `G.edgeMeasure` equals
`(ENNReal.ofReal d)⁻¹ • G.unnormEdgeMeasure`. -/
theorem IsRegular.edgeMeasure_eq {G : Graphing J} {d : ℕ} (hreg : G.IsRegular d)
    (hd : 0 < d) : G.edgeMeasure = (ENNReal.ofReal (d : ℝ))⁻¹ • G.unnormEdgeMeasure := by
  rw [G.edgeMeasure_def, ite_eq_right (hreg.averageDegree_pos hd).ne', hreg.averageDegree_eq]

end RegularityStandardBorel

section Potentials

variable {J : Type*}

/-- Gradient `gradPotential h (x, y) = h y - h x` of a vertex potential `h : J → ℝ`. -/
@[expose] def gradPotential (h : J → ℝ) : J × J → ℝ :=
  fun p ↦ h p.2 - h p.1

lemma gradPotential_def (h : J → ℝ) : gradPotential h = fun p ↦ h p.2 - h p.1 := rfl

@[simp, grind =] lemma gradPotential_apply (h : J → ℝ) (x y : J) :
    gradPotential h (x, y) = h y - h x := rfl

lemma gradPotential_swap (h : J → ℝ) (p : J × J) :
    gradPotential h p.swap = - gradPotential h p := by
  cases p
  simp

lemma bounded_gradPotential {h : J → ℝ} {C : ℝ} (hC : ∀ x, |h x| ≤ C) (p : J × J) :
    |gradPotential h p| ≤ 2 * C := by
  calc |h p.2 - h p.1| ≤ |h p.2| + |h p.1| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC p.2) (hC p.1)
    _ = 2 * C := by ring

lemma measurable_gradPotential [MeasurableSpace J] {h : J → ℝ} (hh : Measurable h) :
    Measurable (gradPotential h) :=
  (hh.comp measurable_snd).sub (hh.comp measurable_fst)

lemma memLp_gradPotential [MeasurableSpace J] [StandardBorelSpace J]
    {G : Graphing J} {h : J → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (p : ℝ≥0∞) :
    MemLp (gradPotential h) p G.edgeMeasure :=
  MemLp.of_bound (measurable_gradPotential hh).aestronglyMeasurable (2 * C)
    (ae_of_all _ fun x ↦ bounded_gradPotential hC x)

end Potentials

section Circulations

variable {J : Type*} [MeasurableSpace J]

/-- Net vertex outflow of an edge function `f : J × J → ℝ` at vertex `x`. -/
@[expose] noncomputable def vertexSum (G : Graphing J) (f : J × J → ℝ) (x : J) : ℝ :=
  ∑ y ∈ (G.finite_neighborSet x).toFinset, f (x, y)

lemma vertexSum_def (G : Graphing J) (f : J × J → ℝ) (x : J) :
    G.vertexSum f x = ∑ y ∈ (G.finite_neighborSet x).toFinset, f (x, y) := rfl

lemma vertexSum_add (G : Graphing J) (f g : J × J → ℝ) (x : J) :
    G.vertexSum (f + g) x = G.vertexSum f x + G.vertexSum g x := by
  simp only [vertexSum_def, Pi.add_apply, Finset.sum_add_distrib]

lemma vertexSum_smul (G : Graphing J) (c : ℝ) (f : J × J → ℝ) (x : J) :
    G.vertexSum (c • f) x = c * G.vertexSum f x := by
  simp only [vertexSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

@[simp] lemma vertexSum_zero (G : Graphing J) (x : J) : G.vertexSum 0 x = 0 := by
  simp [vertexSum_def]

variable [StandardBorelSpace J]

/-- A function `f : J × J → ℝ` is a **circulation** on `G` if it is `G.edgeMeasure`-integrable
(and `AEStronglyMeasurable`), `G.edgeMeasure`-a.e. antisymmetric, and satisfies the flow
condition `G.vertexSum f x = 0` for `G.measure`-a.e. `x : J`. -/
@[expose] def IsCirculation (G : Graphing J) (f : J × J → ℝ) : Prop :=
  AEStronglyMeasurable f G.edgeMeasure ∧
  Integrable f G.edgeMeasure ∧
  (∀ᵐ p ∂G.edgeMeasure, f p.swap = - f p) ∧
  (∀ᵐ x ∂G.measure, G.vertexSum f x = 0)

lemma isCirculation_def (G : Graphing J) (f : J × J → ℝ) :
    G.IsCirculation f =
      (AEStronglyMeasurable f G.edgeMeasure ∧
        Integrable f G.edgeMeasure ∧
        (∀ᵐ p ∂G.edgeMeasure, f p.swap = - f p) ∧
        (∀ᵐ x ∂G.measure, G.vertexSum f x = 0)) := rfl

lemma isCirculation_iff {G : Graphing J} {f : J × J → ℝ} :
    G.IsCirculation f ↔
      AEStronglyMeasurable f G.edgeMeasure ∧
      Integrable f G.edgeMeasure ∧
      (∀ᵐ p ∂G.edgeMeasure, f p.swap = - f p) ∧
      (∀ᵐ x ∂G.measure, G.vertexSum f x = 0) := Iff.rfl

end Circulations

section EdgeIntegralDisintegration

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private lemma measurableSet_graphOn_of_borel {φ : PartialEquiv J J}
    (hφ : Measurable φ) (hs : MeasurableSet φ.source) : MeasurableSet (φ.source.graphOn φ) := by
  have heq : φ.source.graphOn φ =
      (Prod.fst ⁻¹' φ.source) ∩ {p : J × J | φ p.1 = p.2} := by
    ext ⟨x, y⟩; simp [Set.mem_graphOn]
  rw [heq]
  exact (measurable_fst hs).inter
    ((hφ.comp measurable_fst).measurableSet_eq_of_standardBorel measurable_snd)

private lemma unnormEdgeMeasure_restrict_graphOn (G : Graphing J) {φ : PartialEquiv J J}
    (hφ : G.graph.IsBorelPartialBijection φ) :
    G.unnormEdgeMeasure.restrict (φ.source.graphOn φ) =
      (G.measure.restrict φ.source).map (fun x ↦ (x, φ x)) := by
  have hS : MeasurableSet (φ.source.graphOn φ) :=
    measurableSet_graphOn_of_borel hφ.measurable hφ.measurableSet_source
  have hSsub : φ.source.graphOn φ ⊆ G.graph.adjSet := by
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_graphOn] at hxy
    rw [SimpleGraph.mem_adjSet, ← hxy.2]
    exact hφ.adj hxy.1
  have hmap_meas : Measurable (fun x : J ↦ (x, φ x)) := measurable_id.prodMk hφ.measurable
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.restrict_apply hE, Measure.map_apply hmap_meas hE,
    G.unnormEdgeMeasure_apply (hE.inter hS)]
  have hpre_meas : MeasurableSet ((fun x ↦ (x, φ x)) ⁻¹' E ∩ φ.source) :=
    (hmap_meas hE).inter hφ.measurableSet_source
  rw [Measure.restrict_apply (hmap_meas hE)]
  have hsub : (E ∩ φ.source.graphOn φ) ∩ G.graph.adjSet = E ∩ φ.source.graphOn φ :=
    Set.inter_eq_left.mpr (Set.inter_subset_right.trans hSsub)
  rw [hsub]
  have heq :
      (fun x : J ↦ (Descriptive.verticalSection (E ∩ φ.source.graphOn φ) x).encard.toENNReal) =
      Set.indicator ((fun x ↦ (x, φ x)) ⁻¹' E ∩ φ.source) (fun _ ↦ 1) := by
    ext x
    by_cases hx : x ∈ (fun x ↦ (x, φ x)) ⁻¹' E ∩ φ.source
    · rw [Set.indicator_of_mem hx]
      have hsec : Descriptive.verticalSection (E ∩ φ.source.graphOn φ) x = {φ x} := by
        ext y
        simp only [Descriptive.mem_verticalSection, Set.mem_inter_iff, Set.mem_graphOn,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ?_⟩
        subst hy
        exact ⟨hx.1, hx.2, rfl⟩
      rw [hsec, Set.encard_singleton, ENat.toENNReal_one]
    · rw [Set.indicator_of_notMem hx]
      have hsec : Descriptive.verticalSection (E ∩ φ.source.graphOn φ) x = ∅ := by
        ext y
        simp only [Descriptive.mem_verticalSection, Set.mem_inter_iff, Set.mem_graphOn,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hyE, hxs, rfl⟩
        exact hx ⟨hyE, hxs⟩
      rw [hsec, Set.encard_empty, ENat.toENNReal_zero]
  rw [heq, lintegral_indicator hpre_meas, setLIntegral_one]

private lemma unnormEdgeMeasure_eq_sum_borelEdgeBijection (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) :
    G.unnormEdgeMeasure =
      Measure.sum fun k : Fin (D * D) ↦
        ((G.measure.restrict (G.graph.borelEdgeBijection D k).source).map
            (fun x ↦ (x, G.graph.borelEdgeBijection D k x)) +
         (G.measure.restrict (G.graph.borelEdgeBijection D k).target).map
            (fun x ↦ (x, (G.graph.borelEdgeBijection D k).symm x))) := by
  let φ := G.graph.borelEdgeBijection D
  have hpart := iUnion_graphOn_union_symm_borelEdgeBijection hD
  have hdisj := G.graph.pairwise_disjoint_borelEdgeBijection D
  have hmeas_adj : MeasurableSet G.graph.adjSet := G.isBorelGraph.measurableSet_adjSet
  have h_restr_adj : G.unnormEdgeMeasure = G.unnormEdgeMeasure.restrict G.graph.adjSet := by
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.restrict_apply hE]
    have h1 := measure_inter_add_sdiff E hmeas_adj (μ := G.unnormEdgeMeasure)
    have hzero : G.unnormEdgeMeasure (E \ G.graph.adjSet) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl (s := E) (t := G.graph.adjSet))
        G.unnormEdgeMeasure_compl_adjSet
    rw [hzero, add_zero] at h1
    exact h1.symm
  have h_src_meas : ∀ k : Fin (D * D),
      MeasurableSet ((φ k).source.graphOn (φ k)) := fun k ↦ by
    have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    exact measurableSet_graphOn_of_borel hB.measurable hB.measurableSet_source
  have h_tgt_meas : ∀ k : Fin (D * D),
      MeasurableSet ((φ k).target.graphOn (φ k).symm) := fun k ↦ by
    have hB := (G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k).symm
    exact measurableSet_graphOn_of_borel hB.measurable hB.measurableSet_source
  rw [h_restr_adj, ← hpart, Measure.restrict_iUnion_ae]
  · congr 1
    ext k
    have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    have hdisj_k : Disjoint ((φ k).source.graphOn (φ k)) ((φ k).target.graphOn (φ k).symm) :=
      G.graph.disjoint_graphOn_graphOn_symm_borelEdgeBijection D k k
    have h1 := unnormEdgeMeasure_restrict_graphOn G hB
    have h2 := unnormEdgeMeasure_restrict_graphOn G hB.symm
    simp only [PartialEquiv.symm_source] at h2
    rw [Measure.restrict_union hdisj_k (h_tgt_meas k), h1, h2]
  · exact hdisj.mono fun i j hij ↦ hij.aedisjoint
  · exact fun k ↦ ((h_src_meas k).union (h_tgt_meas k)).nullMeasurableSet

private lemma vertexSum_eq_sum_borelEdgeBijection (G : Graphing J) {D : ℕ}
    (hD : G.graph.HasBoundedDegree D) (f : J × J → ℝ) (x : J) :
    G.vertexSum f x =
      ∑ k : Fin (D * D),
        (@ite _ (x ∈ (G.graph.borelEdgeBijection D k).source) (Classical.propDecidable _)
          (f (x, G.graph.borelEdgeBijection D k x)) 0 +
         @ite _ (x ∈ (G.graph.borelEdgeBijection D k).target) (Classical.propDecidable _)
          (f (x, (G.graph.borelEdgeBijection D k).symm x)) 0) := by
  classical
  let φ := G.graph.borelEdgeBijection D
  have hpt : ∀ y ∈ (G.finite_neighborSet x).toFinset,
      ∃! kv : Fin (D * D) × Bool,
        (kv.2 = true ∧ x ∈ (φ kv.1).source ∧ φ kv.1 x = y) ∨
        (kv.2 = false ∧ x ∈ (φ kv.1).target ∧ (φ kv.1).symm x = y) := by
    intro y hy
    rw [(G.finite_neighborSet x).mem_toFinset] at hy
    have hmem : (x, y) ∈ G.graph.adjSet := hy
    rw [← iUnion_graphOn_union_symm_borelEdgeBijection hD, Set.mem_iUnion] at hmem
    rcases hmem with ⟨k, hfwd | hrev⟩
    · refine ⟨(k, true), Or.inl ⟨rfl, (Set.mem_graphOn.mp hfwd).1,
        (Set.mem_graphOn.mp hfwd).2⟩, ?_⟩
      rintro ⟨k', b'⟩ (⟨rfl, hx', hxy'⟩ | ⟨rfl, hx', hxy'⟩)
      · have h2 : (x, y) ∈ (φ k').source.graphOn (φ k') := Set.mem_graphOn.mpr ⟨hx', hxy'⟩
        by_cases hk : k = k'
        · subst hk; rfl
        · exact False.elim (Set.disjoint_iff.mp
            (G.graph.pairwise_disjoint_graphOn_borelEdgeBijection D hk) ⟨hfwd, h2⟩)
      · have h2 : (x, y) ∈ (φ k').target.graphOn (φ k').symm := Set.mem_graphOn.mpr ⟨hx', hxy'⟩
        exact False.elim (Set.disjoint_iff.mp
          (G.graph.disjoint_graphOn_graphOn_symm_borelEdgeBijection D k k') ⟨hfwd, h2⟩)
    · refine ⟨(k, false), Or.inr ⟨rfl, (Set.mem_graphOn.mp hrev).1,
        (Set.mem_graphOn.mp hrev).2⟩, ?_⟩
      rintro ⟨k', b'⟩ (⟨rfl, hx', hxy'⟩ | ⟨rfl, hx', hxy'⟩)
      · have h2 : (x, y) ∈ (φ k').source.graphOn (φ k') := Set.mem_graphOn.mpr ⟨hx', hxy'⟩
        exact False.elim (Set.disjoint_iff.mp
          (G.graph.disjoint_graphOn_graphOn_symm_borelEdgeBijection D k' k) ⟨h2, hrev⟩)
      · have h2 : (x, y) ∈ (φ k').target.graphOn (φ k').symm := Set.mem_graphOn.mpr ⟨hx', hxy'⟩
        by_cases hk : k = k'
        · subst hk; rfl
        · exact False.elim (Set.disjoint_iff.mp
            (G.graph.pairwise_disjoint_borelEdgeBijection D hk) ⟨Or.inr hrev, Or.inr h2⟩)
  rw [vertexSum_def]
  symm
  calc ∑ k : Fin (D * D),
        ((if x ∈ (φ k).source then f (x, φ k x) else 0) +
         (if x ∈ (φ k).target then f (x, (φ k).symm x) else 0))
      = ∑ kv : Fin (D * D) × Bool,
          if kv.2 then (if x ∈ (φ kv.1).source then f (x, φ kv.1 x) else 0)
          else (if x ∈ (φ kv.1).target then f (x, (φ kv.1).symm x) else 0) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
    _ = ∑ kv ∈ (Finset.univ.filter fun kv : Fin (D * D) × Bool ↦
            if kv.2 then x ∈ (φ kv.1).source else x ∈ (φ kv.1).target),
          if kv.2 then f (x, φ kv.1 x) else f (x, (φ kv.1).symm x) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun ⟨_, b⟩ _ ↦ by cases b <;> simp
    _ = ∑ y ∈ (G.finite_neighborSet x).toFinset, f (x, y) := by
        refine Finset.sum_bij' (fun kv _ ↦ if kv.2 then φ kv.1 x else (φ kv.1).symm x)
          (fun y hy ↦ (hpt y hy).choose) ?_ ?_ ?_ ?_ ?_
        · intro kv hkv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            (G.finite_neighborSet x).mem_toFinset] at hkv ⊢
          have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD kv.1
          cases hb : kv.2 with
          | true =>
            simp only [hb, ↓reduceIte, mem_neighborSet] at hkv ⊢
            exact hB.adj hkv
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, mem_neighborSet] at hkv ⊢
            exact hB.symm.adj hkv
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases (hpt y hy).choose_spec.1 with ⟨hb, hx, _⟩ | ⟨hb, hx, _⟩
          · rw [hb]; simpa using hx
          · rw [hb]; simpa using hx
        · intro kv hkv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkv
          have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD kv.1
          have hy : (if kv.2 then φ kv.1 x else (φ kv.1).symm x) ∈
              (G.finite_neighborSet x).toFinset := by
            rw [(G.finite_neighborSet x).mem_toFinset]
            cases hb : kv.2 with
            | true =>
              simp only [hb, ↓reduceIte, mem_neighborSet] at hkv ⊢
              exact hB.adj hkv
            | false =>
              simp only [hb, Bool.false_eq_true, ↓reduceIte, mem_neighborSet] at hkv ⊢
              exact hB.symm.adj hkv
          symm
          refine (hpt _ hy).choose_spec.2 kv ?_
          cases hb : kv.2 with
          | true =>
            simp only [hb, ↓reduceIte] at hkv
            exact Or.inl ⟨hb, hkv, rfl⟩
          | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte] at hkv
            exact Or.inr ⟨hb, hkv, rfl⟩
        · intro y hy
          rcases (hpt y hy).choose_spec.1 with ⟨hb, _, hxy⟩ | ⟨hb, _, hxy⟩
          · dsimp only; rw [hb]; simpa using hxy
          · dsimp only; rw [hb]; simpa using hxy
        · intro kv _
          cases kv.2 <;> rfl

omit [StandardBorelSpace J] in
private lemma measure_le_add_left' (μ₁ μ₂ : Measure (J × J)) : μ₁ ≤ μ₁ + μ₂ :=
  fun _s ↦ le_self_add

omit [StandardBorelSpace J] in
private lemma measure_le_add_right' (μ₁ μ₂ : Measure (J × J)) : μ₂ ≤ μ₁ + μ₂ :=
  fun _s ↦ le_add_self

/-- Disintegration of any `G.unnormEdgeMeasure`-integrable function `F : J × J → ℝ` into the
vertex integral of `G.vertexSum F x` against `G.measure`. -/
theorem integral_unnormEdgeMeasure_eq_integral_vertexSum (G : Graphing J) {F : J × J → ℝ}
    (hF : Integrable F G.unnormEdgeMeasure) :
    ∫ p, F p ∂G.unnormEdgeMeasure = ∫ x, G.vertexSum F x ∂G.measure := by
  classical
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hdec := unnormEdgeMeasure_eq_sum_borelEdgeBijection G hD
  let μk : Fin (D * D) → Measure (J × J) := fun k ↦
    (G.measure.restrict (G.graph.borelEdgeBijection D k).source).map
      (fun x ↦ (x, G.graph.borelEdgeBijection D k x)) +
    (G.measure.restrict (G.graph.borelEdgeBijection D k).target).map
      (fun x ↦ (x, (G.graph.borelEdgeBijection D k).symm x))
  have hF_sum : Integrable F (Measure.sum μk) := hdec ▸ hF
  have hsum_int : ∀ k : Fin (D * D),
      Integrable (fun x ↦ if x ∈ (G.graph.borelEdgeBijection D k).source then
        F (x, G.graph.borelEdgeBijection D k x) else 0) G.measure ∧
      Integrable (fun x ↦ if x ∈ (G.graph.borelEdgeBijection D k).target then
        F (x, (G.graph.borelEdgeBijection D k).symm x) else 0) G.measure := by
    intro k
    have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    have hFk : Integrable F (μk k) := hF_sum.mono_measure (Measure.le_sum μk k)
    have hF1 := hFk.mono_measure (measure_le_add_left' _ _)
    have hF2 := hFk.mono_measure (measure_le_add_right' _ _)
    have hm1 : AEMeasurable (fun x : J ↦ (x, G.graph.borelEdgeBijection D k x))
        (G.measure.restrict (G.graph.borelEdgeBijection D k).source) :=
      (measurable_id.prodMk hB.measurable).aemeasurable
    have hm2 : AEMeasurable (fun x : J ↦ (x, (G.graph.borelEdgeBijection D k).symm x))
        (G.measure.restrict (G.graph.borelEdgeBijection D k).target) :=
      (measurable_id.prodMk hB.symm.measurable).aemeasurable
    have hint1 := (integrable_map_measure hF1.aestronglyMeasurable hm1).mp hF1
    have hint2 := (integrable_map_measure hF2.aestronglyMeasurable hm2).mp hF2
    exact ⟨((integrable_indicator_iff hB.measurableSet_source).mpr hint1).congr
        (ae_of_all _ fun x ↦ by simp [Set.indicator]),
      ((integrable_indicator_iff hB.measurableSet_target).mpr hint2).congr
        (ae_of_all _ fun x ↦ by simp [Set.indicator])⟩
  have hLHS : ∫ p, F p ∂G.unnormEdgeMeasure =
      ∑ k : Fin (D * D),
        ∫ x, ((if x ∈ (G.graph.borelEdgeBijection D k).source then
            F (x, G.graph.borelEdgeBijection D k x) else 0) +
          (if x ∈ (G.graph.borelEdgeBijection D k).target then
            F (x, (G.graph.borelEdgeBijection D k).symm x) else 0)) ∂G.measure := by
    rw [hdec, integral_sum_measure hF_sum, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    have hFk : Integrable F (μk k) := hF_sum.mono_measure (Measure.le_sum μk k)
    have hF1 := hFk.mono_measure (measure_le_add_left' _ _)
    have hF2 := hFk.mono_measure (measure_le_add_right' _ _)
    rw [integral_add_measure hF1 hF2]
    have hm1 : AEMeasurable (fun x : J ↦ (x, G.graph.borelEdgeBijection D k x))
        (G.measure.restrict (G.graph.borelEdgeBijection D k).source) :=
      (measurable_id.prodMk hB.measurable).aemeasurable
    have hm2 : AEMeasurable (fun x : J ↦ (x, (G.graph.borelEdgeBijection D k).symm x))
        (G.measure.restrict (G.graph.borelEdgeBijection D k).target) :=
      (measurable_id.prodMk hB.symm.measurable).aemeasurable
    rw [integral_map hm1 hF1.aestronglyMeasurable, integral_map hm2 hF2.aestronglyMeasurable,
      ← integral_indicator hB.measurableSet_source, ← integral_indicator hB.measurableSet_target]
    simp_rw [Set.indicator_apply]
    exact (integral_add (hsum_int k).1 (hsum_int k).2).symm
  have hsum_k : ∀ k : Fin (D * D),
      Integrable (fun x ↦ (if x ∈ (G.graph.borelEdgeBijection D k).source then
          F (x, G.graph.borelEdgeBijection D k x) else 0) +
        (if x ∈ (G.graph.borelEdgeBijection D k).target then
          F (x, (G.graph.borelEdgeBijection D k).symm x) else 0)) G.measure :=
    fun k ↦ (hsum_int k).1.add (hsum_int k).2
  rw [hLHS, ← integral_finsetSum Finset.univ fun k _ ↦ hsum_k k]
  congr 1
  ext x
  rw [vertexSum_eq_sum_borelEdgeBijection G hD]

private lemma integrable_unnormEdgeMeasure_of_integrable_edgeMeasure (G : Graphing J)
    (hpos : 0 < G.averageDegree) {F : J × J → ℝ} (hF : Integrable F G.edgeMeasure) :
    Integrable F G.unnormEdgeMeasure := by
  have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
    rw [G.edgeMeasure_def, ite_eq_right hpos.ne']
  rw [hdef] at hF
  have hne0 : (ENNReal.ofReal G.averageDegree)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hntop : (ENNReal.ofReal G.averageDegree)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne'
  exact (integrable_smul_measure hne0 hntop).mp hF

private lemma integral_edgeMeasure_eq_mul_unnormEdgeMeasure (G : Graphing J)
    (hpos : 0 < G.averageDegree) (F : J × J → ℝ) :
    ∫ p, F p ∂G.edgeMeasure = G.averageDegree⁻¹ * ∫ p, F p ∂G.unnormEdgeMeasure := by
  have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
    rw [G.edgeMeasure_def, ite_eq_right hpos.ne']
  rw [hdef, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]

private lemma measurable_vertexSum (G : Graphing J) {f : J × J → ℝ} (hf : Measurable f) :
    Measurable (G.vertexSum f) := by
  classical
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hsum : G.vertexSum f = fun x ↦
      ∑ k : Fin (D * D),
        ((if x ∈ (G.graph.borelEdgeBijection D k).source then
            f (x, G.graph.borelEdgeBijection D k x) else 0) +
         (if x ∈ (G.graph.borelEdgeBijection D k).target then
            f (x, (G.graph.borelEdgeBijection D k).symm x) else 0)) :=
    funext fun x ↦ G.vertexSum_eq_sum_borelEdgeBijection hD f x
  rw [hsum]
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
  exact ((hf.comp (measurable_id.prodMk hB.measurable)).ite hB.measurableSet_source
    measurable_const).add
    ((hf.comp (measurable_id.prodMk hB.symm.measurable)).ite hB.measurableSet_target
      measurable_const)

private lemma integrable_vertexSum (G : Graphing J) {f : J × J → ℝ} (hf : Measurable f)
    (hint : Integrable f G.unnormEdgeMeasure) : Integrable (G.vertexSum f) G.measure := by
  classical
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hdec := unnormEdgeMeasure_eq_sum_borelEdgeBijection G hD
  let μk : Fin (D * D) → Measure (J × J) := fun k ↦
    (G.measure.restrict (G.graph.borelEdgeBijection D k).source).map
      (fun x ↦ (x, G.graph.borelEdgeBijection D k x)) +
    (G.measure.restrict (G.graph.borelEdgeBijection D k).target).map
      (fun x ↦ (x, (G.graph.borelEdgeBijection D k).symm x))
  have hF_abs : Integrable (fun p ↦ |f p|) (Measure.sum μk) := hdec ▸ hint.abs
  have hterm : ∀ k : Fin (D * D),
      Integrable (fun x ↦ if x ∈ (G.graph.borelEdgeBijection D k).source then
        |f (x, G.graph.borelEdgeBijection D k x)| else 0) G.measure ∧
      Integrable (fun x ↦ if x ∈ (G.graph.borelEdgeBijection D k).target then
        |f (x, (G.graph.borelEdgeBijection D k).symm x)| else 0) G.measure := by
    intro k
    have hB := G.isBorelGraph.isBorelPartialBijection_borelEdgeBijection hD k
    have hFk := hF_abs.mono_measure (Measure.le_sum μk k)
    have hF1 := hFk.mono_measure (measure_le_add_left' _ _)
    have hF2 := hFk.mono_measure (measure_le_add_right' _ _)
    have hint1 := (integrable_map_measure hF1.aestronglyMeasurable
      (measurable_id.prodMk hB.measurable).aemeasurable).mp hF1
    have hint2 := (integrable_map_measure hF2.aestronglyMeasurable
      (measurable_id.prodMk hB.symm.measurable).aemeasurable).mp hF2
    exact ⟨((integrable_indicator_iff hB.measurableSet_source).mpr hint1).congr
        (ae_of_all _ fun x ↦ by simp [Set.indicator]),
      ((integrable_indicator_iff hB.measurableSet_target).mpr hint2).congr
        (ae_of_all _ fun x ↦ by simp [Set.indicator])⟩
  have hbound : Integrable (G.vertexSum fun p ↦ |f p|) G.measure := by
    have hsum_int : Integrable (fun x ↦ ∑ k : Fin (D * D),
        ((if x ∈ (G.graph.borelEdgeBijection D k).source then
            |f (x, G.graph.borelEdgeBijection D k x)| else 0) +
         (if x ∈ (G.graph.borelEdgeBijection D k).target then
            |f (x, (G.graph.borelEdgeBijection D k).symm x)| else 0))) G.measure :=
      integrable_finsetSum Finset.univ fun k _ ↦ (hterm k).1.add (hterm k).2
    refine hsum_int.congr (ae_of_all _ fun x ↦ ?_)
    exact (G.vertexSum_eq_sum_borelEdgeBijection hD (fun p ↦ |f p|) x).symm
  refine hbound.mono' (measurable_vertexSum G hf).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, vertexSum_def, vertexSum_def]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma vertexSum_ae_eq_zero_of_averageDegree_eq_zero (G : Graphing J)
    (h0 : G.averageDegree = 0) (f : J × J → ℝ) :
    ∀ᵐ x ∂G.measure, G.vertexSum f x = 0 := by
  have hae : (fun x ↦ (G.deg x : ℝ)) =ᵐ[G.measure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      G.integrable_deg).mp h0
  refine hae.mono fun x hx ↦ ?_
  have hdeg0 : G.deg x = 0 := Nat.cast_eq_zero.mp hx
  have hemp : (G.finite_neighborSet x).toFinset = ∅ := by
    rw [← Finset.card_eq_zero, ← Set.ncard_coe_finset, (G.finite_neighborSet x).coe_toFinset]
    exact hdeg0
  rw [vertexSum_def, hemp, Finset.sum_empty]

private lemma vertexSum_ae_eq_of_ae_eq_unnormEdgeMeasure (G : Graphing J) {f₁ f₂ : J × J → ℝ}
    (hae : f₁ =ᵐ[G.unnormEdgeMeasure] f₂) :
    ∀ᵐ x ∂G.measure, G.vertexSum f₁ x = G.vertexSum f₂ x := by
  obtain ⟨S, hNsub, hSmeas, hSzero⟩ := exists_measurable_superset_of_null hae
  let g : J × J → ℝ := (S ∩ G.graph.adjSet).indicator (fun _ ↦ 1)
  have hg_meas : Measurable g :=
    measurable_const.indicator (hSmeas.inter G.isBorelGraph.measurableSet_adjSet)
  have hg_zero : G.unnormEdgeMeasure (S ∩ G.graph.adjSet) = 0 :=
    measure_mono_null Set.inter_subset_left hSzero
  have hg_int : Integrable g G.unnormEdgeMeasure :=
    integrable_const _ |>.indicator (hSmeas.inter G.isBorelGraph.measurableSet_adjSet)
  have hg_int_zero : ∫ p, g p ∂G.unnormEdgeMeasure = 0 := by
    rw [integral_indicator (hSmeas.inter G.isBorelGraph.measurableSet_adjSet),
      Measure.restrict_eq_zero.mpr hg_zero, integral_zero_measure]
  have hsum_zero : ∫ x, G.vertexSum g x ∂G.measure = 0 := by
    rw [← integral_unnormEdgeMeasure_eq_integral_vertexSum G hg_int, hg_int_zero]
  have hg_nonneg : ∀ x, 0 ≤ G.vertexSum g x := fun x ↦ by
    rw [vertexSum_def]
    exact Finset.sum_nonneg fun y _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hae_sum : G.vertexSum g =ᵐ[G.measure] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nonneg)
      (integrable_vertexSum G hg_meas hg_int)).mp hsum_zero
  refine hae_sum.mono fun x hx ↦ ?_
  rw [Pi.zero_apply, vertexSum_def] at hx
  have hpt_zero : ∀ y ∈ (G.finite_neighborSet x).toFinset, g (x, y) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _] at hx
    exact hx
  rw [vertexSum_def, vertexSum_def]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy_adj : (x, y) ∈ G.graph.adjSet := (G.finite_neighborSet x).mem_toFinset.mp hy
  have hgx := hpt_zero y hy
  by_contra hne
  have hmem : (x, y) ∈ S ∩ G.graph.adjSet := ⟨hNsub hne, hy_adj⟩
  have h1 : g (x, y) = 1 := Set.indicator_of_mem hmem (fun _ ↦ 1)
  exact one_ne_zero (h1.symm.trans hgx)

/-- If two edge functions agree `G.edgeMeasure`-a.e., their vertex sums agree `G.measure`-a.e. -/
theorem vertexSum_congr_ae_edgeMeasure (G : Graphing J) {f₁ f₂ : J × J → ℝ}
    (hae : f₁ =ᵐ[G.edgeMeasure] f₂) :
    ∀ᵐ x ∂G.measure, G.vertexSum f₁ x = G.vertexSum f₂ x := by
  by_cases h0 : G.averageDegree = 0
  · filter_upwards [vertexSum_ae_eq_zero_of_averageDegree_eq_zero G h0 f₁,
      vertexSum_ae_eq_zero_of_averageDegree_eq_zero G h0 f₂] with x h1 h2
    exact h1.trans h2.symm
  · have hpos : 0 < G.averageDegree := lt_of_le_of_ne G.averageDegree_nonneg (Ne.symm h0)
    have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
      rw [G.edgeMeasure_def, ite_eq_right hpos.ne']
    have hc0 : (ENNReal.ofReal G.averageDegree)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    rw [hdef, Filter.EventuallyEq, Measure.ae_ennreal_smul_measure_iff hc0] at hae
    exact vertexSum_ae_eq_of_ae_eq_unnormEdgeMeasure G hae

end EdgeIntegralDisintegration

section LovaszCriterion

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

private lemma integrable_mul_comp_fst (G : Graphing J) {f : J × J → ℝ}
    (hf : Integrable f G.unnormEdgeMeasure) {h : J → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) :
    Integrable (fun p : J × J ↦ f p * h p.1) G.unnormEdgeMeasure := by
  refine (hf.norm.const_mul (max C 0)).mono'
    (hf.aestronglyMeasurable.mul (hh.comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc |f p| * |h p.1| ≤ |f p| * C := mul_le_mul_of_nonneg_left (hC p.1) (abs_nonneg _)
    _ ≤ |f p| * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    _ = max C 0 * |f p| := mul_comm _ _

private lemma integrable_mul_comp_snd (G : Graphing J) {f : J × J → ℝ}
    (hf : Integrable f G.unnormEdgeMeasure) {h : J → ℝ} (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) :
    Integrable (fun p : J × J ↦ f p * h p.2) G.unnormEdgeMeasure := by
  refine (hf.norm.const_mul (max C 0)).mono'
    (hf.aestronglyMeasurable.mul (hh.comp measurable_snd).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  calc |f p| * |h p.2| ≤ |f p| * C := mul_le_mul_of_nonneg_left (hC p.2) (abs_nonneg _)
    _ ≤ |f p| * max C 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
    _ = max C 0 * |f p| := mul_comm _ _

private lemma integral_unnormEdgeMeasure_mul_gradPotential (G : Graphing J) {f : J × J → ℝ}
    (hf : Integrable f G.unnormEdgeMeasure)
    (hanti : ∀ᵐ p ∂G.unnormEdgeMeasure, f p.swap = -f p)
    {h : J → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∫ p, f p * gradPotential h p ∂G.unnormEdgeMeasure =
      -2 * ∫ x, h x * G.vertexSum f x ∂G.measure := by
  have hint1 := integrable_mul_comp_fst G hf hh hC
  have hint2 := integrable_mul_comp_snd G hf hh hC
  have hgrad_eq : (fun p : J × J ↦ f p * gradPotential h p) =
      fun p ↦ f p * h p.2 - f p * h p.1 := by
    ext ⟨x, y⟩; simp only [gradPotential_apply]; ring
  have hswap : ∫ p, f p * h p.2 ∂G.unnormEdgeMeasure =
      -∫ p, f p * h p.1 ∂G.unnormEdgeMeasure := by
    have hmap : Measure.map Prod.swap G.unnormEdgeMeasure = G.unnormEdgeMeasure :=
      G.unnormEdgeMeasure_map_swap
    have hsnd : ∫ p, f p * h p.2 ∂G.unnormEdgeMeasure =
        ∫ p, f p.swap * h p.1 ∂G.unnormEdgeMeasure := by
      have hm_snd : AEStronglyMeasurable (fun p : J × J ↦ f p * h p.2)
          (Measure.map Prod.swap G.unnormEdgeMeasure) := by
        rw [hmap]
        exact hint2.aestronglyMeasurable
      conv_lhs => rw [← hmap]
      rw [integral_map measurable_swap.aemeasurable hm_snd]
      rfl
    have hae : (fun p : J × J ↦ f p.swap * h p.1) =ᵐ[G.unnormEdgeMeasure]
        fun p ↦ -(f p * h p.1) :=
      hanti.mono fun p hp ↦ by dsimp only; rw [hp, neg_mul]
    rw [hsnd, integral_congr_ae hae, integral_neg]
  have hdisint : ∫ p, f p * h p.1 ∂G.unnormEdgeMeasure =
      ∫ x, h x * G.vertexSum f x ∂G.measure := by
    rw [integral_unnormEdgeMeasure_eq_integral_vertexSum G hint1]
    congr 1; ext x
    rw [vertexSum_def, vertexSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  rw [hgrad_eq, integral_sub hint2 hint1, hswap, hdisint]
  ring

/-- **Lovász's potential-vs-circulation criterion**:
an integrable, a.e. antisymmetric edge function `f` is a circulation on `G` if and only if
`f` is orthogonal to `gradPotential h` in `L^2(G.edgeMeasure)` for every bounded measurable
potential `h: J → ℝ`. -/
theorem isCirculation_iff_integral_mul_gradPotential_eq_zero (G : Graphing J) {f : J × J → ℝ}
    (hf_meas : AEStronglyMeasurable f G.edgeMeasure) (hf_int : Integrable f G.edgeMeasure)
    (hf_anti : ∀ᵐ p ∂G.edgeMeasure, f p.swap = -f p) :
    G.IsCirculation f ↔
      ∀ h : J → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
        ∫ p, f p * gradPotential h p ∂G.edgeMeasure = 0 := by
  by_cases h0 : G.averageDegree = 0
  · have hdeg0 := vertexSum_ae_eq_zero_of_averageDegree_eq_zero G h0 f
    have hemp : G.edgeMeasure = 0 := by rw [G.edgeMeasure_def, ite_eq_left h0]
    refine ⟨fun _ h _ _ ↦ by simp [hemp], fun _ ↦ ⟨hf_meas, hf_int, hf_anti, hdeg0⟩⟩
  · have hpos : 0 < G.averageDegree := lt_of_le_of_ne G.averageDegree_nonneg (Ne.symm h0)
    have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
      rw [G.edgeMeasure_def, ite_eq_right hpos.ne']
    have hc0 : (ENNReal.ofReal G.averageDegree)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
    let f' : J × J → ℝ := hf_meas.mk f
    have hae_edge : f =ᵐ[G.edgeMeasure] f' := hf_meas.ae_eq_mk
    have hae_unnorm : f =ᵐ[G.unnormEdgeMeasure] f' := by
      rwa [Filter.EventuallyEq, hdef, Measure.ae_ennreal_smul_measure_iff hc0] at hae_edge
    have hf'_meas : Measurable f' := hf_meas.stronglyMeasurable_mk.measurable
    have hf'_int : Integrable f' G.unnormEdgeMeasure :=
      (integrable_unnormEdgeMeasure_of_integrable_edgeMeasure G hpos hf_int).congr hae_unnorm
    have hf'_anti : ∀ᵐ p ∂G.unnormEdgeMeasure, f' p.swap = -f' p := by
      have hmp : MeasurePreserving Prod.swap G.unnormEdgeMeasure G.unnormEdgeMeasure :=
        ⟨measurable_swap, G.unnormEdgeMeasure_map_swap⟩
      have hae_swap : (fun p : J × J ↦ f p.swap) =ᵐ[G.unnormEdgeMeasure] fun p ↦ f' p.swap :=
        hmp.quasiMeasurePreserving.ae_eq_comp hae_unnorm
      have hf_anti_unnorm : ∀ᵐ p ∂G.unnormEdgeMeasure, f p.swap = -f p := by
        rw [hdef, Measure.ae_ennreal_smul_measure_iff hc0] at hf_anti
        exact hf_anti
      filter_upwards [hae_unnorm, hae_swap, hf_anti_unnorm] with p hp1 hp2 hp3
      rw [← hp2, hp3, hp1]
    have h_eq : ∀ {h : J → ℝ}, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
        ∫ p, f p * gradPotential h p ∂G.edgeMeasure =
          G.averageDegree⁻¹ * (-2 * ∫ x, h x * G.vertexSum f' x ∂G.measure) := by
      intro h hh ⟨C, hC⟩
      have hae_grad : (fun p : J × J ↦ f p * gradPotential h p) =ᵐ[G.edgeMeasure]
          fun p ↦ f' p * gradPotential h p :=
        hae_edge.mono fun p hp ↦ by dsimp only; rw [hp]
      rw [integral_congr_ae hae_grad,
        integral_edgeMeasure_eq_mul_unnormEdgeMeasure G hpos,
        integral_unnormEdgeMeasure_mul_gradPotential G hf'_int hf'_anti hh hC]
    have hsum_eq : ∀ᵐ x ∂G.measure, G.vertexSum f x = G.vertexSum f' x :=
      vertexSum_congr_ae_edgeMeasure G hae_edge
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, hcirc⟩ h hh ⟨C, hC⟩
      rw [h_eq hh ⟨C, hC⟩]
      have hf'_zero : G.vertexSum f' =ᵐ[G.measure] 0 := by
        filter_upwards [hcirc, hsum_eq] with x hx1 hx2
        exact hx2.symm.trans hx1
      have hmul_zero : (fun x ↦ h x * G.vertexSum f' x) =ᵐ[G.measure] 0 :=
        hf'_zero.mono fun x hx ↦ by simp [hx]
      rw [integral_congr_ae hmul_zero]
      simp
    · intro horth
      refine ⟨hf_meas, hf_int, hf_anti, ?_⟩
      let h : J → ℝ := fun x ↦ if 0 ≤ G.vertexSum f' x then 1 else -1
      have hh_meas : Measurable h :=
        measurable_const.ite (measurableSet_le measurable_const (measurable_vertexSum G hf'_meas))
          measurable_const
      have hh_bdd : ∃ C : ℝ, ∀ x, |h x| ≤ C := ⟨1, fun x ↦ by dsimp [h]; split_ifs <;> norm_num⟩
      have hint_zero := horth h hh_meas hh_bdd
      rw [h_eq hh_meas hh_bdd] at hint_zero
      have hcoeff_ne : G.averageDegree⁻¹ * (-2 : ℝ) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hpos.ne') (by norm_num)
      have habs_int : ∫ x, h x * G.vertexSum f' x ∂G.measure = 0 := by
        have hm : (G.averageDegree⁻¹ * (-2 : ℝ)) * ∫ x, h x * G.vertexSum f' x ∂G.measure = 0 := by
          linarith
        exact (mul_eq_zero.mp hm).resolve_left hcoeff_ne
      have habs_eq : (fun x ↦ h x * G.vertexSum f' x) = fun x ↦ |G.vertexSum f' x| := by
        ext x
        dsimp [h]
        split_ifs with hx
        · rw [one_mul, abs_of_nonneg hx]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]
      rw [habs_eq] at habs_int
      have h_int_abs : Integrable (fun x ↦ |G.vertexSum f' x|) G.measure :=
        (integrable_vertexSum G hf'_meas hf'_int).abs
      have hae_abs : (fun x ↦ |G.vertexSum f' x|) =ᵐ[G.measure] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) h_int_abs).mp
          habs_int
      filter_upwards [hae_abs, hsum_eq] with x hx1 hx2
      exact hx2.trans (abs_eq_zero.mp hx1)

/-- The closed linear subspace of $L^2(G.\mathrm{edgeMeasure})$ consisting of circulations on `G`.
-/
@[expose] noncomputable def circulationSubspace (G : Graphing J) :
    Submodule ℝ (Lp ℝ 2 G.edgeMeasure) where
  carrier := {f : Lp ℝ 2 G.edgeMeasure | G.IsCirculation (f : J × J → ℝ)}
  zero_mem' := by
    refine ⟨(Lp.aestronglyMeasurable 0), (Lp.memLp 0).integrable one_le_two, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 G.edgeMeasure,
        (MeasurePreserving.quasiMeasurePreserving
          ⟨measurable_swap, G.edgeMeasure_map_swap⟩).ae_eq_comp
          (Lp.coeFn_zero ℝ 2 G.edgeMeasure)] with p hp1 hp2
      change (0 : Lp ℝ 2 G.edgeMeasure) p.swap = -(0 : Lp ℝ 2 G.edgeMeasure) p
      simp only [Function.comp_apply] at hp2
      rw [hp1, hp2]; simp
    · filter_upwards [vertexSum_congr_ae_edgeMeasure G (Lp.coeFn_zero ℝ 2 G.edgeMeasure)] with x hx
      simpa using hx
  add_mem' {f g} hf hg := by
    have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
      ⟨measurable_swap, G.edgeMeasure_map_swap⟩
    refine ⟨(Lp.aestronglyMeasurable _), (Lp.memLp _).integrable one_le_two, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add f g, hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f g),
        hf.2.2.1, hg.2.2.1] with p hp1 hp2 hfa hga
      change (f + g) p.swap = -((f + g) p)
      simp only [Function.comp_apply] at hp2
      rw [hp1, hp2, Pi.add_apply, Pi.add_apply, hfa, hga]
      ring
    · filter_upwards [vertexSum_congr_ae_edgeMeasure G (Lp.coeFn_add f g),
        hf.2.2.2, hg.2.2.2] with x hx hfx hgx
      rw [hx, vertexSum_add, hfx, hgx, add_zero]
  smul_mem' c {f} hf := by
    have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
      ⟨measurable_swap, G.edgeMeasure_map_swap⟩
    refine ⟨(Lp.aestronglyMeasurable _), (Lp.memLp _).integrable one_le_two, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c f,
        hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f), hf.2.2.1] with p hp1 hp2 hfa
      change (c • f) p.swap = -((c • f) p)
      simp only [Function.comp_apply] at hp2
      rw [hp1, hp2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hfa]
      ring
    · filter_upwards [vertexSum_congr_ae_edgeMeasure G (Lp.coeFn_smul c f), hf.2.2.2] with x hx hfx
      rw [hx, vertexSum_smul, hfx, mul_zero]

@[simp, grind =] lemma mem_circulationSubspace_iff (G : Graphing J)
    {f : Lp ℝ 2 G.edgeMeasure} :
    f ∈ G.circulationSubspace ↔ G.IsCirculation (f : J × J → ℝ) := Iff.rfl

/-- Hilbert-space characterization of `G.circulationSubspace`: an `f : Lp ℝ 2 G.edgeMeasure` is
a circulation iff it is a.e. antisymmetric and orthogonal to every bounded measurable potential
gradient `(memLp_gradPotential hh hC 2).toLp (gradPotential h)`. -/
theorem mem_circulationSubspace_iff_inner_eq_zero (G : Graphing J)
    {f : Lp ℝ 2 G.edgeMeasure} :
    f ∈ G.circulationSubspace ↔
      (∀ᵐ p ∂G.edgeMeasure, f p.swap = -f p) ∧
      ∀ (h : J → ℝ) (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C),
        @inner ℝ (Lp ℝ 2 G.edgeMeasure) _ f
          ((memLp_gradPotential hh hC 2).toLp (gradPotential h)) = 0 := by
  rw [mem_circulationSubspace_iff]
  have hf_meas : AEStronglyMeasurable (f : J × J → ℝ) G.edgeMeasure := Lp.aestronglyMeasurable f
  have hf_int : Integrable (f : J × J → ℝ) G.edgeMeasure := (Lp.memLp f).integrable one_le_two
  have hinner : ∀ (h : J → ℝ) (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C),
      @inner ℝ (Lp ℝ 2 G.edgeMeasure) _ f
        ((memLp_gradPotential hh hC 2).toLp (gradPotential h)) =
      ∫ p, f p * gradPotential h p ∂G.edgeMeasure := by
    intro h hh C hC
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_gradPotential hh hC 2).coeFn_toLp] with p hp
    rw [RCLike.inner_apply, conj_trivial, hp, mul_comm]
  refine ⟨fun hcirc ↦ ⟨hcirc.2.2.1, fun h hh C hC ↦ ?_⟩, fun ⟨hanti, horth⟩ ↦ ?_⟩
  · rw [hinner h hh hC]
    exact (isCirculation_iff_integral_mul_gradPotential_eq_zero G hf_meas hf_int hcirc.2.2.1).mp
      hcirc h hh ⟨C, hC⟩
  · exact (isCirculation_iff_integral_mul_gradPotential_eq_zero G hf_meas hf_int hanti).mpr
      fun h hh ⟨C, hC⟩ ↦ by rw [← hinner h hh hC]; exact horth h hh hC

end LovaszCriterion

end Graphing

end SimpleGraph
