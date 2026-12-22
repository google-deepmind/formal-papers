module

public import PaperLib.Combinatorics.Graphing.CycleObstruction

import PaperLib.Combinatorics.Graphing.MassTransport
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Balanced Orientations on Graphs and Borel Graphings

Balanced orientations on simple graphs and bounded-degree Borel graphings, edge-measure vs.
vertex-measure almost-everywhere equivalence, component-invariant saturation of conull vertex
sets, $L^2$-circulation embeddings, regularity degree-splitting, finite-graph bridges, and
$K_2$/$K_3$ witnesses, following Lovász (*Flows on measurable spaces*, GAFA 2021) and Kun–Tóth.

## Main declarations

* `SimpleGraph.Graphing.ae_edgeMeasure_iff_ae_forall_adj`,
  `SimpleGraph.Graphing.ae_forall_neighbor_of_ae_edgeMeasure`,
  `SimpleGraph.Graphing.ae_edgeMeasure_of_ae_forall_neighbor`,
  `SimpleGraph.Graphing.saturate_conull_graph_invariant`:
  edge-measure to vertex-measure a.e. correspondence and component-invariant conull saturation.
* `SimpleGraph.IsBalancedOrientation`, `SimpleGraph.isBalancedOrientation_iff_locallyFinite`:
  balanced orientations on simple graphs and locally finite characterization.
* `SimpleGraph.Graphing.IsBalancedOrientation`,
  `SimpleGraph.Graphing.IsBalancedOrientation.toLp_mem_circulationSubspace`,
  `SimpleGraph.Graphing.IsBalancedOrientation.toLp_norm_sq`,
  `SimpleGraph.Graphing.IsBalancedOrientation.card_pos_eq`:
  balanced orientations on Borel graphings, $L^2$ norm-one circulations, and `d`/`d` edge
  balance on a.e. `(2 * d)`-regular graphings.
* `SimpleGraph.IsBalancedOrientation.ofFiniteGraph`,
  `SimpleGraph.ofFiniteGraph_isBalancedOrientation_iff`,
  `SimpleGraph.not_isBalancedOrientation_completeTwo`,
  `SimpleGraph.isBalancedOrientation_cycleThreeCirc`,
  `SimpleGraph.isBalancedOrientation_cycleThreeGraphing`:
  finite-graph bridges and $K_2$ / $K_3$ witnesses.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace SimpleGraph

section FiniteBalancedOrientation

variable {V : Type*}

/-- A function `o : V × V → ℝ` is a **balanced orientation** on a simple graph `H` if it is
antisymmetric, takes values in `{1, -1}` on edges of `H`, and sums to `0` at every vertex. -/
@[expose] def IsBalancedOrientation (H : SimpleGraph V) (o : V × V → ℝ) : Prop :=
  (∀ x y : V, o (y, x) = -o (x, y)) ∧
  (∀ x y : V, H.Adj x y → o (x, y) = 1 ∨ o (x, y) = -1) ∧
  (∀ x : V, ∃ hfin : (H.neighborSet x).Finite, ∑ y ∈ hfin.toFinset, o (x, y) = 0)

/-- Unfolding lemma for `SimpleGraph.IsBalancedOrientation`. -/
lemma isBalancedOrientation_def (H : SimpleGraph V) (o : V × V → ℝ) :
    H.IsBalancedOrientation o =
      ((∀ x y : V, o (y, x) = -o (x, y)) ∧
        (∀ x y : V, H.Adj x y → o (x, y) = 1 ∨ o (x, y) = -1) ∧
        (∀ x : V, ∃ hfin : (H.neighborSet x).Finite, ∑ y ∈ hfin.toFinset, o (x, y) = 0)) := rfl

/-- Characterization of `SimpleGraph.IsBalancedOrientation`. -/
@[simp, grind =] lemma isBalancedOrientation_iff {H : SimpleGraph V} {o : V × V → ℝ} :
    H.IsBalancedOrientation o ↔
      (∀ x y : V, o (y, x) = -o (x, y)) ∧
      (∀ x y : V, H.Adj x y → o (x, y) = 1 ∨ o (x, y) = -1) ∧
      (∀ x : V, ∃ hfin : (H.neighborSet x).Finite, ∑ y ∈ hfin.toFinset, o (x, y) = 0) := Iff.rfl

/-- On a locally finite simple graph `H`, a balanced orientation sums to `0` over
`H.neighborFinset x` at every vertex `x`. -/
theorem isBalancedOrientation_iff_locallyFinite (H : SimpleGraph V) [H.LocallyFinite]
    (o : V × V → ℝ) :
    H.IsBalancedOrientation o ↔
      (∀ x y : V, o (y, x) = -o (x, y)) ∧
      (∀ x y : V, H.Adj x y → o (x, y) = 1 ∨ o (x, y) = -1) ∧
      (∀ x : V, ∑ y ∈ H.neighborFinset x, o (x, y) = 0) := by
  rw [isBalancedOrientation_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨hfin, hsum⟩ := h x
    rwa [show hfin.toFinset = H.neighborFinset x by ext y; simp [H.mem_neighborFinset]] at hsum
  · exact ⟨Set.toFinite _, by
      rw [show (Set.toFinite (H.neighborSet x)).toFinset = H.neighborFinset x by
        ext y; simp [H.mem_neighborFinset]]
      exact h x⟩

end FiniteBalancedOrientation

namespace Graphing

section EdgeVertexAE

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- If an edge property `P` holds `G.edgeMeasure`-a.e., then for `G.measure`-a.e. vertex `x`,
`P (x, y)` holds for every neighbor `y` of `x`. -/
theorem ae_forall_neighbor_of_ae_edgeMeasure (G : Graphing J) {P : J × J → Prop}
    (hP : ∀ᵐ p ∂G.edgeMeasure, P p) :
    ∀ᵐ x ∂G.measure, ∀ y : J, G.graph.Adj x y → P (x, y) := by
  by_cases h0 : G.averageDegree = 0
  · refine ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        G.integrable_deg).mp h0).mono fun x hx y hadj ↦ ?_
    have hdeg0 : G.deg x = 0 := Nat.cast_eq_zero.mp hx
    rw [G.deg_def, Set.ncard_eq_zero (G.finite_neighborSet x)] at hdeg0
    have hy : y ∈ G.graph.neighborSet x := hadj
    rw [hdeg0] at hy
    exact False.elim (Set.notMem_empty y hy)
  · have hpos : 0 < G.averageDegree := lt_of_le_of_ne G.averageDegree_nonneg (Ne.symm h0)
    have hdef : G.edgeMeasure = (ENNReal.ofReal G.averageDegree)⁻¹ • G.unnormEdgeMeasure := by
      rw [G.edgeMeasure_def, ite_eq_right hpos.ne']
    obtain ⟨S, hNsub, hSmeas, hSzero⟩ := exists_measurable_superset_of_null
      (by rwa [hdef, Measure.ae_ennreal_smul_measure_iff
        (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hP)
    let E := S ∩ G.graph.adjSet
    have hEmeas : MeasurableSet E := hSmeas.inter G.isBorelGraph.measurableSet_adjSet
    have hint0 : ∫ x, (degEdge E x : ℝ) ∂G.measure = 0 := by
      rw [← G.unnormEdgeMeasure_toReal_eq_integral_degEdge hEmeas Set.inter_subset_right,
        measure_mono_null Set.inter_subset_left hSzero, ENNReal.toReal_zero]
    refine ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
        (G.integrable_degEdge hEmeas Set.inter_subset_right)).mp hint0).mono fun x hx y hadj ↦ ?_
    have hdeg0 : degEdge E x = 0 := Nat.cast_eq_zero.mp hx
    have hEfin : (Descriptive.verticalSection E x).Finite :=
      (G.finite_neighborSet x).subset fun _ hy ↦ (Descriptive.mem_verticalSection.mp hy).2
    rw [degEdge_def, Set.ncard_eq_zero hEfin] at hdeg0
    by_contra hnotP
    have hmem : y ∈ Descriptive.verticalSection E x := ⟨hNsub hnotP, hadj⟩
    rw [hdeg0] at hmem
    exact Set.notMem_empty y hmem

/-- If for `G.measure`-a.e. vertex `x`, `P (x, y)` holds for every neighbor `y` of `x`, then `P`
holds `G.edgeMeasure`-a.e. -/
theorem ae_edgeMeasure_of_ae_forall_neighbor (G : Graphing J) {P : J × J → Prop}
    (hP : ∀ᵐ x ∂G.measure, ∀ y : J, G.graph.Adj x y → P (x, y)) :
    ∀ᵐ p ∂G.edgeMeasure, P p := by
  by_cases h0 : G.averageDegree = 0
  · simp [G.edgeMeasure_def, ite_eq_left h0]
  · obtain ⟨N, hBsub, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hP
    have hNe : G.edgeMeasure (N ×ˢ Set.univ) = 0 := by
      rw [G.edgeMeasure_def, ite_eq_right h0, smul_apply, smul_eq_mul,
        G.unnormEdgeMeasure_prod hNmeas MeasurableSet.univ, Measure.restrict_eq_zero.mpr hNzero,
        lintegral_zero_measure, mul_zero]
    refine measure_mono_null ?_ (measure_union_null hNe G.edgeMeasure_compl_adjSet)
    rintro ⟨x, y⟩ hp
    by_cases hadj : G.graph.Adj x y
    · exact Or.inl ⟨hBsub fun hx ↦ hp (hx y hadj), Set.mem_univ y⟩
    · exact Or.inr hadj

/-- An edge property `P` holds `G.edgeMeasure`-a.e. if and only if for `G.measure`-a.e. vertex
`x`, `P (x, y)` holds for all neighbors `y` of `x`. -/
theorem ae_edgeMeasure_iff_ae_forall_adj (G : Graphing J) (P : J × J → Prop) :
    (∀ᵐ p ∂G.edgeMeasure, P p) ↔
      ∀ᵐ x ∂G.measure, ∀ y : J, G.graph.Adj x y → P (x, y) :=
  ⟨ae_forall_neighbor_of_ae_edgeMeasure G, ae_edgeMeasure_of_ae_forall_neighbor G⟩

/-- Any `G.measure`-almost-everywhere vertex property `P` admits a measurable, `G.measure`-conull,
`G.graph`-component-invariant subset `X₀` on which `P` holds everywhere. -/
theorem saturate_conull_graph_invariant (G : Graphing J) {P : J → Prop}
    (hP : ∀ᵐ x ∂G.measure, P x) :
    ∃ X₀ : Set J, MeasurableSet X₀ ∧ G.measure X₀ᶜ = 0 ∧
      (∀ x ∈ X₀, P x) ∧ (∀ ⦃x y : J⦄, G.graph.Adj x y → x ∈ X₀ → y ∈ X₀) := by
  obtain ⟨B₀, hPB₀, hB₀meas, hB₀zero⟩ := exists_measurable_superset_of_null hP
  obtain ⟨θ, hθ_meas, hθ_mp, _, hθ_eq⟩ := G.exists_equivRelSet_partition
  let C : ℕ → Set J := fun n ↦ (θ n).source ∩ (θ n) ⁻¹' B₀
  have hC_meas : ∀ n, MeasurableSet (C n) :=
    fun n ↦ (hθ_meas n).1.inter ((hθ_meas n).2.2.1 hB₀meas)
  have hC_zero : ∀ n, G.measure (C n) = 0 := fun n ↦ by
    rw [← hθ_mp n (hC_meas n) Set.inter_subset_left]
    exact measure_mono_null (by rintro y ⟨x, hx, rfl⟩; exact hx.2) hB₀zero
  refine ⟨(⋃ n : ℕ, C n)ᶜ, (MeasurableSet.iUnion hC_meas).compl,
    by simpa only [compl_compl] using measure_iUnion_null hC_zero, ?_, ?_⟩
  · intro x hx
    by_contra hnotP
    have hmem : (x, x) ∈ G.graph.equivRelSet := Reachable.refl x
    rw [← hθ_eq, Set.mem_iUnion] at hmem
    obtain ⟨n, hn⟩ := hmem
    rw [Set.mem_graphOn] at hn
    exact hx (Set.mem_iUnion.mpr ⟨n, hn.1, by simpa [hn.2] using hPB₀ hnotP⟩)
  · intro x y hadj hx hyB
    obtain ⟨n, hysrc, hyB₀⟩ := Set.mem_iUnion.mp hyB
    have hyθ : G.graph.Reachable y (θ n y) := by
      change (y, θ n y) ∈ G.graph.equivRelSet
      rw [← hθ_eq]
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_graphOn.mpr ⟨hysrc, rfl⟩⟩
    have hxθ : (x, θ n y) ∈ G.graph.equivRelSet := hadj.reachable.trans hyθ
    rw [← hθ_eq, Set.mem_iUnion] at hxθ
    obtain ⟨m, hm⟩ := hxθ
    rw [Set.mem_graphOn] at hm
    exact hx (Set.mem_iUnion.mpr ⟨m, hm.1, by simpa [hm.2] using hyB₀⟩)

end EdgeVertexAE

section BalancedOrientations

variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- A function `o : J × J → ℝ` is a **balanced orientation** on a graphing `G` if `o` is a
circulation on `G` taking values in `{1, -1}` `G.edgeMeasure`-almost everywhere. -/
@[expose] def IsBalancedOrientation (G : Graphing J) (o : J × J → ℝ) : Prop :=
  G.IsCirculation o ∧ ∀ᵐ p ∂G.edgeMeasure, o p = 1 ∨ o p = -1

/-- Unfolding lemma for `SimpleGraph.Graphing.IsBalancedOrientation`. -/
lemma isBalancedOrientation_def (G : Graphing J) (o : J × J → ℝ) :
    G.IsBalancedOrientation o =
      (G.IsCirculation o ∧ ∀ᵐ p ∂G.edgeMeasure, o p = 1 ∨ o p = -1) := rfl

/-- Characterization of `SimpleGraph.Graphing.IsBalancedOrientation`. -/
@[simp, grind =] lemma isBalancedOrientation_iff {G : Graphing J} {o : J × J → ℝ} :
    G.IsBalancedOrientation o ↔
      G.IsCirculation o ∧ ∀ᵐ p ∂G.edgeMeasure, o p = 1 ∨ o p = -1 := Iff.rfl

/-- Every balanced orientation on `G` is a circulation on `G`. -/
theorem IsBalancedOrientation.isCirculation {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) : G.IsCirculation o := ho.1

/-- Every balanced orientation on `G` takes values in `{1, -1}` `G.edgeMeasure`-a.e. -/
theorem IsBalancedOrientation.ae_eq_one_or_neg_one {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) : ∀ᵐ p ∂G.edgeMeasure, o p = 1 ∨ o p = -1 := ho.2

/-- Balanced orientations are preserved under `G.edgeMeasure`-almost-everywhere equality. -/
theorem IsBalancedOrientation.congr_ae {G : Graphing J} {o o' : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) (hae : o =ᵐ[G.edgeMeasure] o') :
    G.IsBalancedOrientation o' := by
  have hmp : MeasurePreserving Prod.swap G.edgeMeasure G.edgeMeasure :=
    ⟨measurable_swap, G.edgeMeasure_map_swap⟩
  refine ⟨⟨ho.1.1.congr hae, ho.1.2.1.congr hae, ?_, ?_⟩,
    by filter_upwards [hae, ho.2] with p h1 h2; rwa [← h1]⟩
  · filter_upwards [hae, hmp.quasiMeasurePreserving.ae_eq_comp hae, ho.1.2.2.1] with p h1 h2 h3
    simp only [Function.comp_apply] at h2; rw [← h2, ← h1, h3]
  · filter_upwards [vertexSum_congr_ae_edgeMeasure G hae, ho.1.2.2.2] with x hx1 hx2
    rw [← hx1, hx2]

/-- Every balanced orientation on `G` belongs to `L²(G.edgeMeasure)`. -/
theorem IsBalancedOrientation.memLp {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) : MemLp o 2 G.edgeMeasure := by
  refine MemLp.of_bound ho.1.1 (1 : ℝ) ?_
  filter_upwards [ho.2] with p hp
  rw [Real.norm_eq_abs]
  rcases hp with hp | hp <;> simp [hp]

/-- The $L^2$ class of a balanced orientation belongs to `G.circulationSubspace`. -/
theorem IsBalancedOrientation.toLp_mem_circulationSubspace {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) : ho.memLp.toLp o ∈ G.circulationSubspace := by
  rw [mem_circulationSubspace_iff]
  exact (ho.congr_ae ho.memLp.coeFn_toLp.symm).1

/-- When `0 < G.averageDegree`, every balanced orientation has $L^2$ norm squared equal to `1`. -/
theorem IsBalancedOrientation.toLp_norm_sq {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) (hpos : 0 < G.averageDegree) :
    ‖ho.memLp.toLp o‖ ^ 2 = 1 := by
  have _ : IsProbabilityMeasure G.edgeMeasure := G.isProbabilityMeasure_edgeMeasure hpos
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, L2.inner_def]
  have hae : (fun p : J × J ↦ @inner ℝ ℝ _ (ho.memLp.toLp o p) (ho.memLp.toLp o p)) =ᵐ[
      G.edgeMeasure] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ho.memLp.coeFn_toLp, ho.2] with p h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1]
    rcases h2 with h2 | h2 <;> norm_num [h2]
  rw [integral_congr_ae hae, integral_const]
  simp

/-- For an a.e. `d`-regular graphing with `0 < d`, every balanced orientation has $L^2$ norm
squared equal to `1`. -/
theorem IsBalancedOrientation.toLp_norm_sq_of_isRegular {G : Graphing J} {d : ℕ}
    (hreg : G.IsRegular d) (hd : 0 < d) {o : J × J → ℝ} (ho : G.IsBalancedOrientation o) :
    ‖ho.memLp.toLp o‖ ^ 2 = 1 := ho.toLp_norm_sq (hreg.averageDegree_pos hd)

/-- When `0 < G.averageDegree`, the $L^2$ class of a balanced orientation is nonzero. -/
theorem IsBalancedOrientation.toLp_ne_zero {G : Graphing J} {o : J × J → ℝ}
    (ho : G.IsBalancedOrientation o) (hpos : 0 < G.averageDegree) :
    ho.memLp.toLp o ≠ 0 := fun h0 ↦ by
  have hnorm := ho.toLp_norm_sq hpos
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- On an a.e. `(2 * d)`-regular graphing, any balanced orientation assigns value `1` to exactly
`d` incident edges and `-1` to exactly `d` incident edges at `G.measure`-a.e. vertex. -/
theorem IsBalancedOrientation.card_pos_eq {G : Graphing J} {d : ℕ} (hreg : G.IsRegular (2 * d))
    {o : J × J → ℝ} (ho : G.IsBalancedOrientation o) :
    ∀ᵐ x ∂G.measure,
      ({y ∈ G.graph.neighborSet x | o (x, y) = 1}).ncard = d ∧
      ({y ∈ G.graph.neighborSet x | o (x, y) = -1}).ncard = d := by
  classical
  filter_upwards [hreg, ho.1.2.2.2, ae_forall_neighbor_of_ae_edgeMeasure G ho.2]
    with x hxdeg hxsum hxval
  let S := (G.finite_neighborSet x).toFinset
  let Spos := S.filter fun y ↦ o (x, y) = 1
  let Sneg := S.filter fun y ↦ o (x, y) = -1
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by norm_num [h1] at h2
  have hunion : Spos ∪ Sneg = S := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Spos, Sneg, S,
      (G.finite_neighborSet x).mem_toFinset]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun hy ↦
      (hxval y hy).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)⟩
  have hcard_sum : Spos.card + Sneg.card = 2 * d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, ← Set.ncard_coe_finset,
      (G.finite_neighborSet x).coe_toFinset]
    exact hxdeg
  have hsum_eq : (Spos.card : ℝ) - Sneg.card = 0 := by
    have h0 : ∑ y ∈ S, o (x, y) = 0 := hxsum
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2,
      Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2] at h0
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one] at h0
    exact h0
  have hcard_eq : Spos.card = Sneg.card := by exact_mod_cast sub_eq_zero.mp hsum_eq
  rw [show ({y ∈ G.graph.neighborSet x | o (x, y) = 1} : Set J) = Spos by
      ext y; simp [Spos, S, (G.finite_neighborSet x).mem_toFinset],
    show ({y ∈ G.graph.neighborSet x | o (x, y) = -1} : Set J) = Sneg by
      ext y; simp [Sneg, S, (G.finite_neighborSet x).mem_toFinset],
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  omega

end BalancedOrientations

end Graphing

section FiniteBalancedBridges

variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- Any balanced orientation on a finite simple graph `H` induces a balanced orientation on
`Graphing.ofFiniteGraph H`. -/
theorem IsBalancedOrientation.ofFiniteGraph {H : SimpleGraph V} {o : V × V → ℝ}
    (ho : H.IsBalancedOrientation o) : (Graphing.ofFiniteGraph H).IsBalancedOrientation o := by
  refine ⟨⟨(measurable_of_countable o).aestronglyMeasurable, Integrable.of_finite,
    ae_of_all _ fun ⟨x, y⟩ ↦ ho.1 x y, ae_of_all _ fun x ↦ ?_⟩,
    Graphing.ae_edgeMeasure_of_ae_forall_neighbor (Graphing.ofFiniteGraph H)
      (ae_of_all _ fun x y hadj ↦ ho.2.1 x y hadj)⟩
  obtain ⟨hfin, hsum⟩ := ho.2.2 x
  rwa [Graphing.vertexSum_def,
    show ((Graphing.ofFiniteGraph H).finite_neighborSet x).toFinset = hfin.toFinset by
      ext y; simp [Graphing.ofFiniteGraph_graph]]

private lemma ofFiniteGraph_measure_singleton_pos (H : SimpleGraph V) (x : V) :
    0 < (Graphing.ofFiniteGraph H).measure {x} := by
  rw [Graphing.ofFiniteGraph_measure, smul_apply, smul_eq_mul,
    Measure.count_apply MeasurableSet.of_discrete, Set.encard_singleton,
    ENat.toENNReal_one, mul_one, ENNReal.inv_pos]
  exact ENNReal.natCast_ne_top _

private lemma ofFiniteGraph_edgeMeasure_singleton_pos {H : SimpleGraph V} {x y : V}
    (hadj : H.Adj x y) : 0 < (Graphing.ofFiniteGraph H).edgeMeasure {(x, y)} := by
  let G := Graphing.ofFiniteGraph H
  have hpos : 0 < G.averageDegree := by
    rw [Graphing.averageDegree_ofFiniteGraph]
    exact div_pos (Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
      ⟨x, Finset.mem_univ x, by rw [Nat.cast_pos, Set.ncard_pos]; exact ⟨y, hadj⟩⟩)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have hunnorm : 0 < G.unnormEdgeMeasure {(x, y)} := by
    rw [G.unnormEdgeMeasure_apply MeasurableSet.of_discrete]
    have hval :
        (Descriptive.verticalSection ({(x, y)} ∩ G.graph.adjSet) x).encard.toENNReal = 1 := by
      rw [show Descriptive.verticalSection ({(x, y)} ∩ G.graph.adjSet) x = {y} by
        ext z; simp [G, Descriptive.mem_verticalSection, hadj],
        Set.encard_singleton, ENat.toENNReal_one]
    calc 0 < G.measure {x} := ofFiniteGraph_measure_singleton_pos H x
      _ = ∫⁻ z in {x}, (1 : ℝ≥0∞) ∂G.measure := by rw [setLIntegral_one]
      _ ≤ _ := by
        rw [← lintegral_indicator MeasurableSet.of_discrete]
        refine lintegral_mono fun z ↦ ?_
        by_cases hzx : z = x
        · subst hzx; simp [hval]
        · simp [hzx]
  rw [G.edgeMeasure_def, ite_eq_right hpos.ne', smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hunnorm.ne'

/-- For an everywhere antisymmetric function `o : V × V → ℝ`, `o` is a balanced orientation on
`Graphing.ofFiniteGraph H` if and only if `o` is a balanced orientation on `H`. -/
theorem ofFiniteGraph_isBalancedOrientation_iff_of_antisymm (H : SimpleGraph V)
    {o : V × V → ℝ} (hanti : ∀ x y : V, o (y, x) = -o (x, y)) :
    (Graphing.ofFiniteGraph H).IsBalancedOrientation o ↔ H.IsBalancedOrientation o := by
  refine ⟨fun ho ↦ ⟨hanti, fun x y hadj ↦ ?_, fun x ↦ ⟨Set.toFinite (H.neighborSet x), ?_⟩⟩,
    fun ho ↦ ho.ofFiniteGraph⟩
  · by_contra hnot
    exact (ofFiniteGraph_edgeMeasure_singleton_pos hadj).ne'
      (measure_mono_null (Set.singleton_subset_iff.mpr hnot) ho.2)
  · have hsum0 : (Graphing.ofFiniteGraph H).vertexSum o x = 0 := by
      by_contra hnot
      exact (ofFiniteGraph_measure_singleton_pos H x).ne'
        (measure_mono_null (Set.singleton_subset_iff.mpr hnot) ho.1.2.2.2)
    rwa [Graphing.vertexSum_def,
      show ((Graphing.ofFiniteGraph H).finite_neighborSet x).toFinset =
        (Set.toFinite (H.neighborSet x)).toFinset by
          ext y; simp [Graphing.ofFiniteGraph_graph]] at hsum0

/-- A function `o : V × V → ℝ` is a balanced orientation on `Graphing.ofFiniteGraph H` if and
only if it agrees on all edges of `H` with a balanced orientation `o'` on `H`. -/
theorem ofFiniteGraph_isBalancedOrientation_iff (H : SimpleGraph V) (o : V × V → ℝ) :
    (Graphing.ofFiniteGraph H).IsBalancedOrientation o ↔
      ∃ o' : V × V → ℝ, H.IsBalancedOrientation o' ∧
        ∀ x y : V, H.Adj x y → o' (x, y) = o (x, y) := by
  classical
  refine ⟨fun ho ↦ ?_, fun ⟨o', ho', heq⟩ ↦ ho'.ofFiniteGraph.congr_ae
    (Graphing.ae_edgeMeasure_of_ae_forall_neighbor (Graphing.ofFiniteGraph H)
      (ae_of_all _ fun x y hadj ↦ heq x y hadj))⟩
  let o' : V × V → ℝ := fun p ↦ if H.Adj p.1 p.2 then o p else 0
  have hanti' : ∀ x y : V, o' (y, x) = -o' (x, y) := fun x y ↦ by
    by_cases hadj : H.Adj x y
    · have hswap : o (y, x) = -o (x, y) := by
        by_contra hnot
        exact (ofFiniteGraph_edgeMeasure_singleton_pos hadj).ne'
          (measure_mono_null (Set.singleton_subset_iff.mpr hnot) ho.1.2.2.1)
      simp [o', hadj, hadj.symm, hswap]
    · simp [o', hadj, mt SimpleGraph.Adj.symm hadj]
  have ho'_eq : o' =ᵐ[(Graphing.ofFiniteGraph H).edgeMeasure] o :=
    Graphing.ae_edgeMeasure_of_ae_forall_neighbor (Graphing.ofFiniteGraph H)
      (ae_of_all _ fun x y hadj ↦ by have h : H.Adj x y := hadj; simp [o', h])
  exact ⟨o', (ofFiniteGraph_isBalancedOrientation_iff_of_antisymm H hanti').mp
    (ho.congr_ae ho'_eq.symm), fun x y hadj ↦ by simp [o', hadj]⟩

/-- Negative witness: `K₂` on `Fin 2` admits no balanced orientation. -/
theorem not_isBalancedOrientation_completeTwo (o : Fin 2 × Fin 2 → ℝ) :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsBalancedOrientation o := fun ho ↦ by
  obtain ⟨_, hval, hsum⟩ := ho
  obtain ⟨hfin, h0⟩ := hsum 0
  rw [show hfin.toFinset = {1} by ext y; fin_cases y <;> simp, Finset.sum_singleton] at h0
  rcases hval 0 1 (by decide) with h1 | h1 <;> linarith

/-- Positive witness: `cycleThreeCirc` is a balanced orientation on `K₃`. -/
theorem isBalancedOrientation_cycleThreeCirc :
    (⊤ : SimpleGraph (Fin 3)).IsBalancedOrientation Graphing.cycleThreeCirc := by
  refine ⟨?_, ?_, fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [Graphing.cycleThreeCirc_def]
  · intro x y hadj; fin_cases x <;> fin_cases y <;> simp_all [Graphing.cycleThreeCirc_def]
  · rw [show (Set.toFinite ((⊤ : SimpleGraph (Fin 3)).neighborSet x)).toFinset =
      Finset.univ.erase x by ext y; simp [ne_comm]]
    fin_cases x <;> norm_num [Finset.sum_erase_eq_sub, Fin.sum_univ_three,
      Graphing.cycleThreeCirc_def]

/-- Positive witness: `cycleThreeCirc` is a balanced orientation on `cycleThreeGraphing`. -/
theorem isBalancedOrientation_cycleThreeGraphing :
    Graphing.cycleThreeGraphing.IsBalancedOrientation Graphing.cycleThreeCirc :=
  isBalancedOrientation_cycleThreeCirc.ofFiniteGraph

end FiniteBalancedBridges

end SimpleGraph
