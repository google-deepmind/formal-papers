module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeIndependence
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Walk Expectations and Degree-Factorization Bounds for Inhomogeneous Random Graphs

This module builds finite-graph walk-expectation identities and upper/lower bounds for powers of
the Moore--Penrose symmetric normalized adjacency matrix `SimpleGraph.moorePenroseSymmAdj` under
`SimpleGraph.inhomogeneousRandomMeasure`:

1. **External incident edge sets and expected external degrees**: `SimpleGraph.extIncidentEdges`
   and `SimpleGraph.extExpectedDeg` isolate edges connecting a vertex `u ∈ U` to the complement
   `V \ U`, yielding pairwise disjoint edge supports across `U`, degree lower bounds from internal
   neighbors, and the damped-inverse monotonicity inequality
   `SimpleGraph.inv_sub_inv_sq_mul_one_sub_exp_le_ratio_mul`.
2. **Exact `r = 2` diagonal expectation and bounds**: the exact factorized identity
   `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_eq`, together with its Poisson--binomial
   upper bound `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_le` and Cauchy--Schwarz
   lower bound `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_ge`.
3. **Injective simple-path bounds**: `SimpleGraph.integral_path_inv_deg_le` and its corollary
   `SimpleGraph.integral_path_inv_deg_le_inv_sqrt`, factoring the path-edge event from the
   external incident edge sets of endpoints (degree `≥ X_u + 1`) and interior vertices (degree
   `≥ X_u + 2`).
4. **Walk incidence and arbitrary-walk Poisson comparison bounds**: `SimpleGraph.walkIncidence`,
   its total-incidence identity `2 * r`, positivity on visited vertices, the restricted edge-event
   bound `SimpleGraph.integral_walk_prod_on_edgeEvent_le`, and the full walk-product expectation
   bound `SimpleGraph.integral_walk_prod_le`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `SimpleGraph.extIncidentEdges`, `SimpleGraph.extIncidentEdges_def`,
  `SimpleGraph.mem_extIncidentEdges_iff`, `SimpleGraph.extIncidentEdges_subset_nonDiag`,
  `SimpleGraph.pairwiseDisjoint_extIncidentEdges`,
  `SimpleGraph.disjoint_extIncidentEdges_of_subset`,
  `SimpleGraph.ncard_inter_extIncidentEdges_add_le_degree`,
  `SimpleGraph.extExpectedDeg`, `SimpleGraph.extExpectedDeg_def`,
  `SimpleGraph.extExpectedDeg_nonneg`, `SimpleGraph.extExpectedDeg_eq_sum`,
  `SimpleGraph.extExpectedDeg_add_sum_eq_expectedDegreeVec`,
  `SimpleGraph.extExpectedDeg_le_expectedDegreeVec`,
  `SimpleGraph.inv_sub_inv_sq_mul_one_sub_exp_le_ratio_mul`.
- `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_eq`,
  `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_le`,
  `SimpleGraph.integral_pow_moorePenroseSymmAdj_two_diag_ge`.
- `SimpleGraph.integral_path_inv_deg_le`, `SimpleGraph.integral_path_inv_deg_le_inv_sqrt`.
- `SimpleGraph.walkIncidence`, `SimpleGraph.walkIncidence_def`, `SimpleGraph.sum_walkIncidence`,
  `SimpleGraph.walkIncidence_pos_of_mem`, `SimpleGraph.integral_walk_prod_on_edgeEvent_le`,
  `SimpleGraph.integral_walk_prod_le`.

## Formalization notes

None.

## References

* Jonathan Rubin, Sahil Loomba, Nick S. Jones, *Limits of message passing for node
  classification: How class-bottlenecks restrict signal-to-noise ratio*, arXiv:2508.17822 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators ENNReal Finset Nat NNReal

/-! ### 1. External incident edges, expected external degrees, and damped inverse monotonicity -/

section ExternalEdges

/-- The finset of unordered vertex pairs connecting `u` to vertices outside `U`. -/
def extIncidentEdges {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (u : V) :
    Finset (Sym2 V) :=
  (Finset.univ.filter (fun x : V ↦ x ∉ U)).image (fun x ↦ s(u, x))

/-- Definitional unfolding of `SimpleGraph.extIncidentEdges`. -/
theorem extIncidentEdges_def {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (u : V) :
    extIncidentEdges U u = (Finset.univ.filter (fun x : V ↦ x ∉ U)).image (fun x ↦ s(u, x)) := by
  unfold extIncidentEdges
  rfl

/-- Membership characterization for `SimpleGraph.extIncidentEdges`. -/
@[simp]
theorem mem_extIncidentEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {u : V} {e : Sym2 V} :
    e ∈ extIncidentEdges U u ↔ ∃ x : V, x ∉ U ∧ s(u, x) = e := by
  simp [extIncidentEdges_def]

/-- Whenever `u ∈ U`, every pair in `extIncidentEdges U u` is non-diagonal. -/
theorem extIncidentEdges_subset_nonDiag {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {u : V} (hu : u ∈ U) :
    extIncidentEdges U u ⊆ nonDiagSym2Finset V := by
  intro e he
  obtain ⟨x, hxU, rfl⟩ := mem_extIncidentEdges_iff.mp he
  refine mem_nonDiagSym2Finset_iff.mpr ?_
  simpa using fun h : u = x ↦ hxU (h ▸ hu)

/-- For distinct vertices in `U`, their external incident edge sets are disjoint. -/
theorem pairwiseDisjoint_extIncidentEdges {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Set.PairwiseDisjoint (U : Set V) (extIncidentEdges U) := by
  intro u₁ hu₁ u₂ hu₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
  obtain ⟨x₁, hx₁, rfl⟩ := mem_extIncidentEdges_iff.mp he₁
  obtain ⟨x₂, hx₂, hEq⟩ := mem_extIncidentEdges_iff.mp he₂
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hne rfl
  · exact hx₁ hu₂

/-- Any finset `B` of pairs whose endpoints lie in `U` is disjoint from `extIncidentEdges U u`. -/
theorem disjoint_extIncidentEdges_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {u : V} {B : Finset (Sym2 V)}
    (hB : ∀ e ∈ B, ∀ x ∈ e, x ∈ U) :
    Disjoint B (extIncidentEdges U u) := by
  refine Finset.disjoint_left.mpr fun e heB heExt ↦ ?_
  obtain ⟨x, hxU, rfl⟩ := mem_extIncidentEdges_iff.mp heExt
  exact hxU (hB s(u, x) heB x (by simp))

private lemma sym2_mk_injective_right {V : Type*} (u : V) :
    Function.Injective (fun x : V ↦ s(u, x)) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · rfl

private lemma ncard_inter_extIncidentEdges_eq_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) :
    (G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V))).ncard =
      (G.neighborFinset u \ U).card := by
  classical
  have hset : G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V)) =
      (((G.neighborFinset u \ U).image (fun x ↦ s(u, x)) : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_extIncidentEdges_iff, Finset.mem_image,
      Finset.mem_sdiff, mem_neighborFinset]
    constructor
    · rintro ⟨heG, x, hxU, rfl⟩
      exact ⟨x, ⟨(SimpleGraph.mem_edgeSet (G := G)).mp heG, hxU⟩, rfl⟩
    · rintro ⟨x, ⟨hadj, hxU⟩, rfl⟩
      exact ⟨(SimpleGraph.mem_edgeSet (G := G)).mpr hadj, x, hxU, rfl⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (sym2_mk_injective_right u)]

/-- The external edge count at `u` plus any lower bound `k` on the number of neighbors of `u`
inside `U` is at most `G.degree u`. -/
theorem ncard_inter_extIncidentEdges_add_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {u : V} {k : ℕ}
    (hk : k ≤ (G.neighborFinset u ∩ U).card) :
    (G.edgeSet ∩ (extIncidentEdges U u : Set (Sym2 V))).ncard + k ≤ G.degree u := by
  rw [ncard_inter_extIncidentEdges_eq_card_sdiff, ← G.card_neighborFinset_eq_degree,
    ← Finset.card_sdiff_add_card_inter (G.neighborFinset u) U]
  exact Nat.add_le_add_left hk _

/-- Expected number of edges connecting `u` to vertices outside `U` under edge probabilities `p`. -/
noncomputable def extExpectedDeg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) (u : V) : ℝ :=
  ∑ e ∈ extIncidentEdges U u, (p e : ℝ)

/-- Definitional unfolding of `SimpleGraph.extExpectedDeg`. -/
theorem extExpectedDeg_def {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) (u : V) :
    extExpectedDeg p U u = ∑ e ∈ extIncidentEdges U u, (p e : ℝ) := by
  unfold extExpectedDeg
  rfl

/-- External expected degrees are nonnegative. -/
theorem extExpectedDeg_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (U : Finset V) (u : V) :
    0 ≤ extExpectedDeg p U u := by
  rw [extExpectedDeg_def]
  exact Finset.sum_nonneg fun e _ ↦ (p e).property.1

/-- Vertex-sum expression for `SimpleGraph.extExpectedDeg` when `u ∈ U`. -/
theorem extExpectedDeg_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {U : Finset V} {u : V} (hu : u ∈ U) :
    extExpectedDeg p U u =
      ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ U), expectedAdjMatrix p u x := by
  rw [extExpectedDeg_def, extIncidentEdges_def,
    Finset.sum_image (fun x _ y _ h ↦ sym2_mk_injective_right u h)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxU : x ∉ U := (Finset.mem_filter.mp hx).2
  have hne : u ≠ x := fun h ↦ hxU (h ▸ hu)
  simp [hne]

/-- Decomposition of `expectedDegreeVec p u` into external and internal expected degrees. -/
theorem extExpectedDeg_add_sum_eq_expectedDegreeVec {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {U : Finset V} {u : V} (hu : u ∈ U) :
    extExpectedDeg p U u + ∑ x ∈ U, expectedAdjMatrix p u x = expectedDegreeVec p u := by
  rw [extExpectedDeg_eq_sum p hu, expectedDegreeVec_apply, add_comm]
  have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun x : V ↦ x ∈ U) (f := fun x : V ↦ expectedAdjMatrix p u x)
  have hU : Finset.univ.filter (fun x : V ↦ x ∈ U) = U := by
    ext x
    simp
  rw [hU] at hpart
  exact hpart

/-- The external expected degree at `u ∈ U` is bounded above by `expectedDegreeVec p u`. -/
theorem extExpectedDeg_le_expectedDegreeVec {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {U : Finset V} {u : V} (hu : u ∈ U) :
    extExpectedDeg p U u ≤ expectedDegreeVec p u := by
  rw [← extExpectedDeg_add_sum_eq_expectedDegreeVec p hu]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ expectedAdjMatrix_nonneg p u x)

/-- Monotonicity of `x ↦ x * (x⁻¹ - x⁻¹ ^ 2 * (1 - exp (-x))) = 1 - (1 - exp (-x)) / x` on
`(0, ∞)`, expressed in ratio form. -/
theorem inv_sub_inv_sq_mul_one_sub_exp_le_ratio_mul {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    x₁⁻¹ - x₁⁻¹ ^ 2 * (1 - Real.exp (-x₁)) ≤
      (x₂ / x₁) * (x₂⁻¹ - x₂⁻¹ ^ 2 * (1 - Real.exp (-x₂))) := by
  have hx₂ : 0 < x₂ := lt_of_lt_of_le hx₁ hle
  let g : ℝ → ℝ := fun x ↦ (1 - Real.exp (-x)) / x
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((Real.exp (-x) * (x + 1) - 1) / x ^ 2) x := by
    intro x hx
    have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y)) (Real.exp (-x)) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      simpa using hexp.const_sub (1 : ℝ)
    have hq := hnum.div (hasDerivAt_id' x) (Set.mem_Ioi.mp hx).ne'
    have hval : (Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2 =
        (Real.exp (-x) * (x + 1) - 1) / x ^ 2 := by
      ring
    rw [← hval]
    exact hq
  have hanti : AntitoneOn g (Set.Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hx0 : 0 < x := interior_subset hx
    rw [(hderiv x hx0).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg x)
    have hmul : Real.exp (-x) * (x + 1) ≤ Real.exp (-x) * Real.exp x :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hg : g x₂ ≤ g x₁ := hanti hx₁ hx₂ hle
  have hdiff : 1 - g x₁ ≤ 1 - g x₂ := by linarith
  have hdiv : (1 - g x₁) / x₁ ≤ (1 - g x₂) / x₁ := div_le_div_of_nonneg_right hdiff hx₁.le
  refine (le_trans ?_ (hdiv.trans ?_))
  · apply le_of_eq
    dsimp [g]
    field_simp [hx₁.ne']
  · apply le_of_eq
    dsimp [g]
    field_simp [hx₁.ne', hx₂.ne']

end ExternalEdges

/-! ### 2. Exact `r = 2` diagonal expectation identity, upper bound, and lower bound -/

section TwoStepDiagonal

private lemma edgeSupport_ncard_inter {V : Type*} (S : Finset (Sym2 V))
    (f : ℕ → ℝ) :
    ∀ G₁ G₂ : SimpleGraph V, (∀ e ∈ S, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
      f (G₁.edgeSet ∩ (S : Set (Sym2 V))).ncard = f (G₂.edgeSet ∩ (S : Set (Sym2 V))).ncard := by
  intro G₁ G₂ hEq
  congr 2
  ext e
  simp only [Set.mem_inter_iff, Finset.mem_coe]
  exact ⟨fun ⟨heG, heS⟩ ↦ ⟨(hEq e heS).mp heG, heS⟩, fun ⟨heG, heS⟩ ↦ ⟨(hEq e heS).mpr heG, heS⟩⟩

private lemma integral_indicator_edgeEvent {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) {B : Finset (Sym2 V)} (hB : ∀ e ∈ B, ¬ e.IsDiag)
    [∀ G : SimpleGraph V, Decidable (∀ e ∈ B, e ∈ G.edgeSet)] :
    ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0)
        ∂(inhomogeneousRandomMeasure V p) =
      ∏ e ∈ B, (p e : ℝ) := by
  let E : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet}
  have hind : (fun G : SimpleGraph V ↦ if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) =
      E.indicator (1 : SimpleGraph V → ℝ) := by
    funext G
    by_cases hG : ∀ e ∈ B, e ∈ G.edgeSet
    · rw [Set.indicator_of_mem (show G ∈ E from hG), Pi.one_apply, ite_eq_left_iff]
      exact fun h ↦ (h hG).elim
    · rw [Set.indicator_of_notMem (show G ∉ E from hG), ite_eq_right_iff]
      exact fun h ↦ (hG h).elim
  rw [hind, integral_indicator_one (Set.toFinite E).measurableSet, measureReal_def]
  have hcyl := inhomogeneousRandomMeasure_cylinder (V := V) p (A := B) (B := ∅)
    hB (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right B)
  have hE : {G : SimpleGraph V | (∀ e ∈ B, e ∈ G.edgeSet) ∧ ∀ e ∈ (∅ : Finset (Sym2 V)),
      e ∉ G.edgeSet} = E := by
    ext G
    simp [E]
  rw [hE, Finset.prod_empty, mul_one] at hcyl
  rw [hcyl, ENNReal.toReal_ofReal (Finset.prod_nonneg fun e _ ↦ (p e).property.1)]

private lemma degree_eq_ncard_extIncidentEdges_pair_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (hadj : G.Adj i j) :
    G.degree i = (G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard + 1 := by
  rw [ncard_inter_extIncidentEdges_eq_card_sdiff, ← G.card_neighborFinset_eq_degree,
    ← Finset.card_sdiff_add_card_inter (G.neighborFinset i) {i, j}]
  congr 1
  have hinter : G.neighborFinset i ∩ {i, j} = {j} := by
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact (G.ne_of_adj hx rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hadj, Or.inr rfl⟩
  rw [hinter, Finset.card_singleton]

/-- Exact factorized formula for the diagonal entry of `E[(G.moorePenroseSymmAdj ^ 2) i i]`
under `inhomogeneousRandomMeasure V p`. -/
theorem integral_pow_moorePenroseSymmAdj_two_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i : V) :
    ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) =
      ∑ j ∈ Finset.univ.filter (· ≠ i),
        expectedAdjMatrix p i j *
          (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
            ∂(inhomogeneousRandomMeasure V p)) *
          (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
            ∂(inhomogeneousRandomMeasure V p)) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  have hpoint : ∀ G : SimpleGraph V,
      (G.moorePenroseSymmAdj ^ 2) i i =
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          ((if s(i, j) ∈ G.edgeSet then (1 : ℝ) else 0) *
            ((((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹ *
              (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹)) := by
    intro G
    rw [sq, Matrix.mul_apply]
    have hfilt : ∑ j : V, G.moorePenroseSymmAdj i j * G.moorePenroseSymmAdj j i =
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          G.moorePenroseSymmAdj i j * G.moorePenroseSymmAdj j i := by
      rw [← Finset.sum_subset (Finset.filter_subset (· ≠ i) Finset.univ)]
      intro j _ hj
      have hji : j = i := by
        simpa using hj
      subst hji
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [moorePenroseSymmAdj_apply, moorePenroseSymmAdj_apply]
    by_cases hadj : G.Adj i j
    · have hadj' : G.Adj j i := hadj.symm
      have hmem : s(i, j) ∈ G.edgeSet := (SimpleGraph.mem_edgeSet (G := G)).mpr hadj
      have hdi : G.degree i =
          (G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard + 1 :=
        degree_eq_ncard_extIncidentEdges_pair_add_one G hadj
      have hdj : G.degree j =
          (G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard + 1 := by
        have hpair : ({j, i} : Finset V) = {i, j} := Finset.pair_comm j i
        simpa [hpair] using degree_eq_ncard_extIncidentEdges_pair_add_one G hadj'
      simp only [hadj, hadj', hmem, ↓reduceIte, one_mul]
      rw [mul_comm (G.degree j : ℝ) (G.degree i : ℝ), ← sq, inv_pow,
        Real.sq_sqrt (by positivity), mul_inv, hdi, hdj]
      push_cast
      rfl
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      have hmem : s(i, j) ∉ G.edgeSet := by
        simpa [SimpleGraph.mem_edgeSet] using hadj
      simp [hadj, hadj', hmem]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  have hij : i ≠ j := hji.symm
  let S₀ : Finset (Sym2 V) := {s(i, j)}
  let S₁ : Finset (Sym2 V) := extIncidentEdges {i, j} i
  let S₂ : Finset (Sym2 V) := extIncidentEdges {i, j} j
  have hS₀ : ∀ e ∈ S₀, ¬ e.IsDiag := by
    intro e he
    rw [Finset.mem_singleton.mp he]
    simpa using hij
  have hS₁ : ∀ e ∈ S₁, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hS₂ : ∀ e ∈ S₂, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hS₀in : ∀ e ∈ S₀, ∀ x ∈ e, x ∈ ({i, j} : Finset V) := by
    intro e he x hx
    rw [Finset.mem_singleton.mp he, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> simp
  have hdisj₁₂ : Disjoint S₁ S₂ :=
    pairwiseDisjoint_extIncidentEdges ({i, j} : Finset V) (by simp) (by simp) hij
  have hdisj₀ : Disjoint S₀ (S₁ ∪ S₂) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_extIncidentEdges_of_subset hS₀in,
        disjoint_extIncidentEdges_of_subset hS₀in⟩
  have hS₁₂ : ∀ e ∈ S₁ ∪ S₂, ¬ e.IsDiag := fun e he ↦
    (Finset.mem_union.mp he).elim (hS₁ e) (hS₂ e)
  have hfac₁ := integral_mul_of_disjoint_edgeSupport p hS₀ hS₁₂ hdisj₀
    (f := fun G ↦ if s(i, j) ∈ G.edgeSet then (1 : ℝ) else 0)
    (g := fun G ↦
      (((G.edgeSet ∩ (S₁ : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹ *
        (((G.edgeSet ∩ (S₂ : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹)
    (fun G₁ G₂ hEq ↦ by simp [hEq s(i, j) (Finset.mem_singleton_self _)])
    (fun G₁ G₂ hEq ↦ by
      congr 1
      · exact edgeSupport_ncard_inter S₁ (fun n ↦ ((n : ℝ) + 1)⁻¹) G₁ G₂
          fun e he ↦ hEq e (Finset.mem_union_left S₂ he)
      · exact edgeSupport_ncard_inter S₂ (fun n ↦ ((n : ℝ) + 1)⁻¹) G₁ G₂
          fun e he ↦ hEq e (Finset.mem_union_right S₁ he))
  have hfac₂ := integral_mul_of_disjoint_edgeSupport p hS₁ hS₂ hdisj₁₂
    (f := fun G ↦ (((G.edgeSet ∩ (S₁ : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹)
    (g := fun G ↦ (((G.edgeSet ∩ (S₂ : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹)
    (edgeSupport_ncard_inter S₁ (fun n ↦ ((n : ℝ) + 1)⁻¹))
    (edgeSupport_ncard_inter S₂ (fun n ↦ ((n : ℝ) + 1)⁻¹))
  have hE₀ : ∫ G, (if s(i, j) ∈ G.edgeSet then (1 : ℝ) else 0) ∂μ = expectedAdjMatrix p i j := by
    have h0 := integral_indicator_edgeEvent p (B := S₀) hS₀
    have hiff : ∀ G : SimpleGraph V, (∀ e ∈ S₀, e ∈ G.edgeSet) ↔ s(i, j) ∈ G.edgeSet :=
      fun G ↦ by simp [S₀]
    simp_rw [hiff] at h0
    rw [h0, Finset.prod_singleton, expectedAdjMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  rw [hfac₁, hfac₂, hE₀, mul_assoc]

/-- Upper bound for `E[(G.moorePenroseSymmAdj ^ 2) i i]` via external expected degrees. -/
theorem integral_pow_moorePenroseSymmAdj_two_diag_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i : V)
    (hpos : ∀ j : V, j ≠ i → 0 < extExpectedDeg p {i, j} i ∧ 0 < extExpectedDeg p {i, j} j) :
    ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) ≤
      ∑ j ∈ Finset.univ.filter (· ≠ i),
        expectedAdjMatrix p i j *
          ((1 - Real.exp (-extExpectedDeg p {i, j} i)) / extExpectedDeg p {i, j} i) *
          ((1 - Real.exp (-extExpectedDeg p {i, j} j)) / extExpectedDeg p {i, j} j) := by
  rw [integral_pow_moorePenroseSymmAdj_two_diag_eq]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  obtain ⟨hpos_i, hpos_j⟩ := hpos j hji
  have hSi : ∀ e ∈ extIncidentEdges {i, j} i, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hSj : ∀ e ∈ extIncidentEdges {i, j} j, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hle_i := integral_inv_add_one_ncard_le p hSi (by simpa [extExpectedDeg_def] using hpos_i)
  have hle_j := integral_inv_add_one_ncard_le p hSj (by simpa [extExpectedDeg_def] using hpos_j)
  rw [← extExpectedDeg_def] at hle_i hle_j
  have hnonneg_i : 0 ≤ ∫ G,
      (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := integral_nonneg fun _ ↦ by positivity
  have hnonneg_j : 0 ≤ ∫ G,
      (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := integral_nonneg fun _ ↦ by positivity
  have hbound_i : 0 ≤ (1 - Real.exp (-extExpectedDeg p {i, j} i)) / extExpectedDeg p {i, j} i :=
    le_trans hnonneg_i hle_i
  have hmul :
      (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) *
        (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) ≤
        ((1 - Real.exp (-extExpectedDeg p {i, j} i)) / extExpectedDeg p {i, j} i) *
          ((1 - Real.exp (-extExpectedDeg p {i, j} j)) / extExpectedDeg p {i, j} j) :=
    mul_le_mul hle_i hle_j hnonneg_j hbound_i
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (expectedAdjMatrix_nonneg p i j)

/-- Lower bound for `E[(G.moorePenroseSymmAdj ^ 2) i i]` in terms of `expectedDegreeVec`. -/
theorem integral_pow_moorePenroseSymmAdj_two_diag_ge {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (i : V) :
    ∑ j ∈ Finset.univ.filter (· ≠ i),
        expectedAdjMatrix p i j *
          (expectedDegreeVec p i + 1)⁻¹ * (expectedDegreeVec p j + 1)⁻¹ ≤
      ∫ G, (G.moorePenroseSymmAdj ^ 2) i i ∂(inhomogeneousRandomMeasure V p) := by
  rw [integral_pow_moorePenroseSymmAdj_two_diag_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hSi : ∀ e ∈ extIncidentEdges {i, j} i, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hSj : ∀ e ∈ extIncidentEdges {i, j} j, ¬ e.IsDiag := fun e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (by simp) he)
  have hge_i : (expectedDegreeVec p i + 1)⁻¹ ≤
      ∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := by
    have h1 : (expectedDegreeVec p i + 1)⁻¹ ≤ (extExpectedDeg p {i, j} i + 1)⁻¹ :=
      inv_anti₀ (by linarith [extExpectedDeg_nonneg p {i, j} i])
        (by linarith [extExpectedDeg_le_expectedDegreeVec p (U := {i, j}) (u := i) (by simp)])
    have h2 := inv_add_one_le_integral_inv_add_one_ncard p hSi
    rw [← extExpectedDeg_def] at h2
    exact h1.trans h2
  have hge_j : (expectedDegreeVec p j + 1)⁻¹ ≤
      ∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := by
    have h1 : (expectedDegreeVec p j + 1)⁻¹ ≤ (extExpectedDeg p {i, j} j + 1)⁻¹ :=
      inv_anti₀ (by linarith [extExpectedDeg_nonneg p {i, j} j])
        (by linarith [extExpectedDeg_le_expectedDegreeVec p (U := {i, j}) (u := j) (by simp)])
    have h2 := inv_add_one_le_integral_inv_add_one_ncard p hSj
    rw [← extExpectedDeg_def] at h2
    exact h1.trans h2
  have hnonneg_j : 0 ≤ (expectedDegreeVec p j + 1)⁻¹ :=
    inv_nonneg.mpr (by linarith [expectedDegreeVec_nonneg p j])
  have hnonneg_int_i : 0 ≤ ∫ G,
      (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
        ∂(inhomogeneousRandomMeasure V p) := integral_nonneg fun _ ↦ by positivity
  have hmul : (expectedDegreeVec p i + 1)⁻¹ * (expectedDegreeVec p j + 1)⁻¹ ≤
      (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} i : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) *
        (∫ G, (((G.edgeSet ∩ (extIncidentEdges {i, j} j : Set (Sym2 V))).ncard : ℝ) + 1)⁻¹
          ∂(inhomogeneousRandomMeasure V p)) :=
    mul_le_mul hge_i hge_j hnonneg_j hnonneg_int_i
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (expectedAdjMatrix_nonneg p i j)

end TwoStepDiagonal

/-! ### 3. Exact injective simple-path upper bound -/

section InjectivePathBound

private lemma prod_fin_add_two {m : ℕ} (h : Fin (m + 2) → ℝ) :
    ∏ t : Fin (m + 2), h t = (h 0 * h (Fin.last (m + 1))) * ∏ s : Fin m, h s.castSucc.succ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
    ext
    simp
  rw [hlast]
  ring

private lemma path_edges_injective {V : Type*} {i j : V} {m : ℕ} {f : Fin m → V}
    (hinj : Function.Injective (pathVertices i j f)) :
    Function.Injective (fun l : Fin (m + 1) ↦
      s(pathVertices i j f l.castSucc, pathVertices i j f l.succ)) := by
  intro l₁ l₂ hEq
  rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hcs := hinj h1
    exact Fin.ext (by simpa using congrArg Fin.val hcs)
  · have h1' := congrArg Fin.val (hinj h1)
    have h2' := congrArg Fin.val (hinj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

private lemma prod_walkEdgeFinset_pathVertices {V : Type*} [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} {f : Fin m → V}
    (hinj : Function.Injective (pathVertices i j f)) :
    ∏ e ∈ walkEdgeFinset (pathVertices i j f), (p e : ℝ) =
      pathExpectedEdgeProd p (i := i) (j := j) f := by
  rw [walkEdgeFinset_def, pathExpectedEdgeProd_def,
    Finset.prod_image (fun l₁ _ l₂ _ h ↦ path_edges_injective hinj h)]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hne : pathVertices i j f l.castSucc ≠ pathVertices i j f l.succ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h)
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  simp [hne]

/-- Upper bound for the inverse-degree path functional integrated over `pathEdgeEvent f` along an
injective simple path `pathVertices i j f`. -/
theorem integral_path_inv_deg_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} {f : Fin m → V}
    (hinj : Function.Injective (pathVertices i j f))
    (hpos : ∀ u ∈ walkVertexFinset (pathVertices i j f),
      0 < extExpectedDeg p (walkVertexFinset (pathVertices i j f)) u) :
    ∫ G in pathEdgeEvent (i := i) (j := j) f,
        (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      pathExpectedEdgeProd p (i := i) (j := j) f *
        (Real.sqrt ((1 - Real.exp (-extExpectedDeg p (walkVertexFinset (pathVertices i j f)) i)) /
            extExpectedDeg p (walkVertexFinset (pathVertices i j f)) i) *
          Real.sqrt ((1 - Real.exp (-extExpectedDeg p (walkVertexFinset (pathVertices i j f)) j)) /
            extExpectedDeg p (walkVertexFinset (pathVertices i j f)) j)) *
        ∏ s : Fin m,
          ((extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s))⁻¹ -
            (extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s))⁻¹ ^ 2 *
              (1 - Real.exp
                (-extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s)))) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  let v : Fin (m + 2) → V := pathVertices i j f
  let U : Finset V := walkVertexFinset v
  let B : Finset (Sym2 V) := walkEdgeFinset v
  let E : Set (SimpleGraph V) := pathEdgeEvent (i := i) (j := j) f
  have hv_mem : ∀ t : Fin (m + 2), v t ∈ U := fun t ↦
    (mem_walkVertexFinset_iff v).mpr ⟨t, rfl⟩
  have hE_iff : ∀ G : SimpleGraph V, G ∈ E ↔ ∀ e ∈ B, e ∈ G.edgeSet := by
    intro G
    simp only [E, pathEdgeEvent_def, Set.mem_ofPred_eq, B, mem_walkEdgeFinset_iff]
    constructor
    · rintro hG e ⟨l, rfl⟩
      exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hG l)
    · intro hG l
      exact (SimpleGraph.mem_edgeSet (G := G)).mp (hG _ ⟨l, rfl⟩)
  have hB_nd : ∀ e ∈ B, ¬ e.IsDiag := by
    intro e he
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    have hne : v l.castSucc ≠ v l.succ := fun h ↦ by
      have hv := congrArg Fin.val (hinj h)
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    simpa using hne
  have hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U := by
    intro e he x hx
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hv_mem l.castSucc
    · exact hv_mem l.succ
  let T : Fin (m + 2) → Finset (Sym2 V) := fun t ↦ extIncidentEdges U (v t)
  have hT_nd : ∀ t ∈ (Finset.univ : Finset (Fin (m + 2))), ∀ e ∈ T t, ¬ e.IsDiag :=
    fun t _ e he ↦ mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (hv_mem t) he)
  have hT_disj : Set.Pairwise ((Finset.univ : Finset (Fin (m + 2))) : Set (Fin (m + 2)))
      (fun t₁ t₂ ↦ Disjoint (T t₁) (T t₂)) := fun t₁ _ t₂ _ hne ↦
    pairwiseDisjoint_extIncidentEdges U (hv_mem t₁) (hv_mem t₂) (fun h ↦ hne (hinj h))
  let g : Fin (m + 2) → SimpleGraph V → ℝ := fun t G ↦
    if t = 0 ∨ t = Fin.last (m + 1) then
      (Real.sqrt (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹
    else
      (((G.edgeSet ∩ (T t : Set (Sym2 V))).ncard : ℝ) + 2)⁻¹
  have hg_zero : ∀ G : SimpleGraph V, g 0 G =
      (Real.sqrt (((G.edgeSet ∩ (extIncidentEdges U i : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹ := by
    intro G
    simp [g, T, v, pathVertices_zero]
  have hg_last : ∀ G : SimpleGraph V, g (Fin.last (m + 1)) G =
      (Real.sqrt (((G.edgeSet ∩ (extIncidentEdges U j : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹ := by
    intro G
    simp [g, T, v, pathVertices_last]
  have hg_inner : ∀ (s : Fin m) (G : SimpleGraph V), g s.castSucc.succ G =
      (((G.edgeSet ∩ (extIncidentEdges U (f s) : Set (Sym2 V))).ncard : ℝ) + 2)⁻¹ := by
    intro s G
    have h0 : s.castSucc.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have hlast : s.castSucc.succ ≠ Fin.last (m + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
      omega
    simp [g, h0, hlast, T, v, pathVertices_inner]
  have hpoint : ∀ G : SimpleGraph V,
      E.indicator (fun G' ↦
          (Real.sqrt (((G'.neighborSet i).ncard : ℝ) * (G'.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G'.neighborSet (f s)).ncard : ℝ)⁻¹) G ≤
        (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ t : Fin (m + 2), g t G := by
    intro G
    by_cases hG : G ∈ E
    · have hGB : ∀ e ∈ B, e ∈ G.edgeSet := (hE_iff G).mp hG
      have hGadj : ∀ l : Fin (m + 1), G.Adj (v l.castSucc) (v l.succ) := by
        simpa [E, pathEdgeEvent_def, v] using hG
      rw [Set.indicator_of_mem hG, ite_eq_left_iff.mpr fun h ↦ (h hGB).elim, one_mul,
        prod_fin_add_two]
      have hncard_deg : ∀ u : V, (G.neighborSet u).ncard = G.degree u := fun u ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      have hdi : (G.edgeSet ∩ (extIncidentEdges U i : Set (Sym2 V))).ncard + 1 ≤ G.degree i := by
        refine ncard_inter_extIncidentEdges_add_le_degree G ?_
        have hmem : v (0 : Fin (m + 1)).succ ∈ G.neighborFinset i ∩ U := by
          refine Finset.mem_inter.mpr ⟨?_, hv_mem _⟩
          have hadj0 := hGadj 0
          simpa [mem_neighborFinset, v, pathVertices_zero] using hadj0
        exact Finset.one_le_card.mpr ⟨_, hmem⟩
      have hdj : (G.edgeSet ∩ (extIncidentEdges U j : Set (Sym2 V))).ncard + 1 ≤ G.degree j := by
        refine ncard_inter_extIncidentEdges_add_le_degree G ?_
        have hmem : v (Fin.last m).castSucc ∈ G.neighborFinset j ∩ U := by
          refine Finset.mem_inter.mpr ⟨?_, hv_mem _⟩
          have hadjl := (hGadj (Fin.last m)).symm
          have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hlast_eq] at hadjl
          simpa [mem_neighborFinset, v, pathVertices_last] using hadjl
        exact Finset.one_le_card.mpr ⟨_, hmem⟩
      have hdf : ∀ s : Fin m,
          (G.edgeSet ∩ (extIncidentEdges U (f s) : Set (Sym2 V))).ncard + 2 ≤ G.degree (f s) := by
        intro s
        refine ncard_inter_extIncidentEdges_add_le_degree G ?_
        have ha₁ : G.Adj (f s) (v s.castSucc.castSucc) := by
          simpa [v, pathVertices_inner] using (hGadj s.castSucc).symm
        have ha₂ : G.Adj (f s) (v s.succ.succ) := by
          have hcs : s.succ.castSucc = s.castSucc.succ := by ext; simp
          have h := hGadj s.succ
          rw [hcs] at h
          simpa [v, pathVertices_inner] using h
        have hne : v s.castSucc.castSucc ≠ v s.succ.succ := fun h ↦ by
          have hv := congrArg Fin.val (hinj h)
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          omega
        have hsub : ({v s.castSucc.castSucc, v s.succ.succ} : Finset V) ⊆
            G.neighborFinset (f s) ∩ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha₁, hv_mem _⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G _ _).mpr ha₂, hv_mem _⟩
        calc
          2 = ({v s.castSucc.castSucc, v s.succ.succ} : Finset V).card :=
            (Finset.card_pair hne).symm
          _ ≤ (G.neighborFinset (f s) ∩ U).card := Finset.card_le_card hsub
      have hend_le :
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ ≤
            g 0 G * g (Fin.last (m + 1)) G := by
        rw [hncard_deg i, hncard_deg j, hg_zero, hg_last, Real.sqrt_mul (Nat.cast_nonneg _),
          mul_inv]
        have hi' : (Real.sqrt (G.degree i : ℝ))⁻¹ ≤
            (Real.sqrt (((G.edgeSet ∩ (extIncidentEdges U i : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by exact_mod_cast hdi))
        have hj' : (Real.sqrt (G.degree j : ℝ))⁻¹ ≤
            (Real.sqrt (((G.edgeSet ∩ (extIncidentEdges U j : Set (Sym2 V))).ncard : ℝ) + 1))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by exact_mod_cast hdj))
        exact mul_le_mul hi' hj' (by positivity) (by positivity)
      have hmid_le :
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ≤
            ∏ s : Fin m, g s.castSucc.succ G := by
        refine Finset.prod_le_prod₀ (fun s _ ↦ by positivity) fun s _ ↦ ?_
        rw [hncard_deg (f s), hg_inner]
        exact inv_anti₀ (by positivity) (by exact_mod_cast hdf s)
      exact mul_le_mul hend_le hmid_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
        (mul_nonneg (by rw [hg_zero]; positivity) (by rw [hg_last]; positivity))
    · have hGB : ¬ ∀ e ∈ B, e ∈ G.edgeSet := fun h ↦ hG ((hE_iff G).mpr h)
      rw [Set.indicator_of_notMem hG, ite_eq_right_iff.mpr fun h ↦ (hGB h).elim, zero_mul]
  have hstep1 :
      ∫ G in E,
          (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
            ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹ ∂μ ≤
        ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ t : Fin (m + 2), g t G ∂μ := by
    rw [← integral_indicator (Set.toFinite E).measurableSet]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hg_supp : ∀ t ∈ (Finset.univ : Finset (Fin (m + 2))),
      ∀ G₁ G₂ : SimpleGraph V, (∀ e ∈ T t, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) →
        g t G₁ = g t G₂ := by
    intro t _ G₁ G₂ hEq
    by_cases ht : t = 0 ∨ t = Fin.last (m + 1)
    · simp only [g, ht, ↓reduceIte]
      exact edgeSupport_ncard_inter (T t) (fun n ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) G₁ G₂ hEq
    · simp only [g, ht, ↓reduceIte]
      exact edgeSupport_ncard_inter (T t) (fun n ↦ ((n : ℝ) + 2)⁻¹) G₁ G₂ hEq
  have hbiU_nd : ∀ e ∈ (Finset.univ : Finset (Fin (m + 2))).biUnion T, ¬ e.IsDiag := by
    intro e he
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact hT_nd t ht e het
  have hdisj_B : Disjoint B ((Finset.univ : Finset (Fin (m + 2))).biUnion T) :=
    Finset.disjoint_left.mpr fun e heB heU ↦ by
      obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp heU
      exact Finset.disjoint_left.mp (disjoint_extIncidentEdges_of_subset hB_in) heB het
  have hfac1 :
      ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ t : Fin (m + 2), g t G ∂μ =
        (∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) ∂μ) *
          (∫ G, ∏ t : Fin (m + 2), g t G ∂μ) :=
    integral_mul_of_disjoint_edgeSupport p hB_nd hbiU_nd hdisj_B
      (fun G₁ G₂ hEq ↦ by
        have hiff : (∀ e ∈ B, e ∈ G₁.edgeSet) ↔ (∀ e ∈ B, e ∈ G₂.edgeSet) :=
          ⟨fun h e he ↦ (hEq e he).mp (h e he), fun h e he ↦ (hEq e he).mpr (h e he)⟩
        simp [hiff])
      (fun G₁ G₂ hEq ↦ Finset.prod_congr rfl fun t ht ↦
        hg_supp t ht G₁ G₂ fun e he ↦ hEq e (Finset.mem_biUnion.mpr ⟨t, ht, he⟩))
  have hfac2 :
      ∫ G, ∏ t : Fin (m + 2), g t G ∂μ = ∏ t : Fin (m + 2), ∫ G, g t G ∂μ :=
    integral_finset_prod_of_pairwise_disjoint_edgeSupport p Finset.univ T g hT_nd hT_disj hg_supp
  have hB_int :
      ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) ∂μ =
        pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [integral_indicator_edgeEvent p hB_nd]
    exact prod_walkEdgeFinset_pathVertices p hinj
  have hi_bound :
      ∫ G, g 0 G ∂μ ≤
        Real.sqrt ((1 - Real.exp (-extExpectedDeg p U i)) / extExpectedDeg p U i) := by
    simp_rw [hg_zero]
    have hiU : i ∈ U := by simpa [v, pathVertices_zero] using hv_mem 0
    have hSi : ∀ e ∈ extIncidentEdges U i, ¬ e.IsDiag := fun e he ↦
      mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag hiU he)
    have h := integral_inv_sqrt_add_one_ncard_le p hSi
      (by simpa [extExpectedDeg_def] using hpos i hiU)
    rwa [← extExpectedDeg_def] at h
  have hj_bound :
      ∫ G, g (Fin.last (m + 1)) G ∂μ ≤
        Real.sqrt ((1 - Real.exp (-extExpectedDeg p U j)) / extExpectedDeg p U j) := by
    simp_rw [hg_last]
    have hjU : j ∈ U := by simpa [v, pathVertices_last] using hv_mem (Fin.last (m + 1))
    have hSj : ∀ e ∈ extIncidentEdges U j, ¬ e.IsDiag := fun e he ↦
      mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag hjU he)
    have h := integral_inv_sqrt_add_one_ncard_le p hSj
      (by simpa [extExpectedDeg_def] using hpos j hjU)
    rwa [← extExpectedDeg_def] at h
  have hmid_bound :
      ∏ s : Fin m, ∫ G, g s.castSucc.succ G ∂μ ≤
        ∏ s : Fin m,
          ((extExpectedDeg p U (f s))⁻¹ -
            (extExpectedDeg p U (f s))⁻¹ ^ 2 * (1 - Real.exp (-extExpectedDeg p U (f s)))) := by
    refine Finset.prod_le_prod₀ (fun s _ ↦ ?_) fun s _ ↦ ?_
    · simp_rw [hg_inner]
      exact integral_nonneg fun _ ↦ by positivity
    · simp_rw [hg_inner]
      have hfU : f s ∈ U := by simpa [v, pathVertices_inner] using hv_mem s.castSucc.succ
      have hSf : ∀ e ∈ extIncidentEdges U (f s), ¬ e.IsDiag := fun e he ↦
        mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag hfU he)
      have h := integral_inv_add_two_ncard_le_inv_sub p hSf
        (by simpa [extExpectedDeg_def] using hpos (f s) hfU)
      rw [← extExpectedDeg_def] at h
      refine h.trans_eq ?_
      rw [inv_pow, div_eq_mul_inv, mul_comm]
  have hprod_nonneg : 0 ≤ pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [pathExpectedEdgeProd_def]
    exact Finset.prod_nonneg fun _ _ ↦ expectedAdjMatrix_nonneg p _ _
  have hgi_nonneg : 0 ≤ ∫ G, g 0 G ∂μ := by
    simp_rw [hg_zero]
    exact integral_nonneg fun _ ↦ by positivity
  have hgj_nonneg : 0 ≤ ∫ G, g (Fin.last (m + 1)) G ∂μ := by
    simp_rw [hg_last]
    exact integral_nonneg fun _ ↦ by positivity
  have hmid_nonneg : 0 ≤ ∏ s : Fin m, ∫ G, g s.castSucc.succ G ∂μ :=
    Finset.prod_nonneg fun s _ ↦ by
      simp_rw [hg_inner]
      exact integral_nonneg fun _ ↦ by positivity
  refine hstep1.trans ?_
  rw [hfac1, hfac2, hB_int, prod_fin_add_two, ← mul_assoc]
  refine mul_le_mul ?_ hmid_bound hmid_nonneg ?_
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul hi_bound hj_bound hgj_nonneg (Real.sqrt_nonneg _)) hprod_nonneg
  · exact mul_nonneg hprod_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Simplified corollary of `SimpleGraph.integral_path_inv_deg_le` replacing the endpoint damping
factors `√((1 - exp (-μ)) / μ)` with `(√(μ_i * μ_j))⁻¹`. -/
theorem integral_path_inv_deg_le_inv_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {i j : V} {m : ℕ} {f : Fin m → V}
    (hinj : Function.Injective (pathVertices i j f))
    (hpos : ∀ u ∈ walkVertexFinset (pathVertices i j f),
      0 < extExpectedDeg p (walkVertexFinset (pathVertices i j f)) u) :
    ∫ G in pathEdgeEvent (i := i) (j := j) f,
        (Real.sqrt (((G.neighborSet i).ncard : ℝ) * (G.neighborSet j).ncard))⁻¹ *
          ∏ s : Fin m, ((G.neighborSet (f s)).ncard : ℝ)⁻¹
        ∂(inhomogeneousRandomMeasure V p) ≤
      pathExpectedEdgeProd p (i := i) (j := j) f *
        (Real.sqrt (extExpectedDeg p (walkVertexFinset (pathVertices i j f)) i *
          extExpectedDeg p (walkVertexFinset (pathVertices i j f)) j))⁻¹ *
        ∏ s : Fin m,
          ((extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s))⁻¹ -
            (extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s))⁻¹ ^ 2 *
              (1 - Real.exp
                (-extExpectedDeg p (walkVertexFinset (pathVertices i j f)) (f s)))) := by
  let U := walkVertexFinset (pathVertices i j f)
  have hiU : i ∈ U := (mem_walkVertexFinset_iff _).mpr ⟨0, pathVertices_zero i j f⟩
  have hjU : j ∈ U := (mem_walkVertexFinset_iff _).mpr ⟨Fin.last (m + 1), pathVertices_last i j f⟩
  have hμi : 0 < extExpectedDeg p U i := hpos i hiU
  have hμj : 0 < extExpectedDeg p U j := hpos j hjU
  have hsqrt_le : ∀ {μ : ℝ}, 0 < μ →
      Real.sqrt ((1 - Real.exp (-μ)) / μ) ≤ (Real.sqrt μ)⁻¹ := fun {μ} hμ ↦ by
    have h1 : (1 - Real.exp (-μ)) / μ ≤ μ⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-μ)]) hμ.le
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_inv μ)
  have hend :
      Real.sqrt ((1 - Real.exp (-extExpectedDeg p U i)) / extExpectedDeg p U i) *
        Real.sqrt ((1 - Real.exp (-extExpectedDeg p U j)) / extExpectedDeg p U j) ≤
        (Real.sqrt (extExpectedDeg p U i * extExpectedDeg p U j))⁻¹ := by
    rw [Real.sqrt_mul hμi.le, mul_inv]
    exact mul_le_mul (hsqrt_le hμi) (hsqrt_le hμj) (Real.sqrt_nonneg _) (by positivity)
  have hprod_nonneg : 0 ≤ pathExpectedEdgeProd p (i := i) (j := j) f := by
    rw [pathExpectedEdgeProd_def]
    exact Finset.prod_nonneg fun _ _ ↦ expectedAdjMatrix_nonneg p _ _
  have hmid_nonneg : 0 ≤ ∏ s : Fin m,
      ((extExpectedDeg p U (f s))⁻¹ -
        (extExpectedDeg p U (f s))⁻¹ ^ 2 * (1 - Real.exp (-extExpectedDeg p U (f s)))) := by
    refine Finset.prod_nonneg fun s _ ↦ ?_
    have hfU : f s ∈ U :=
      (mem_walkVertexFinset_iff _).mpr ⟨s.castSucc.succ, pathVertices_inner i j f s⟩
    have hμ : 0 < extExpectedDeg p U (f s) := hpos (f s) hfU
    have hexp : 1 - Real.exp (-extExpectedDeg p U (f s)) ≤ extExpectedDeg p U (f s) := by
      linarith [Real.add_one_le_exp (-extExpectedDeg p U (f s))]
    have hle : (extExpectedDeg p U (f s))⁻¹ ^ 2 * (1 - Real.exp (-extExpectedDeg p U (f s))) ≤
        (extExpectedDeg p U (f s))⁻¹ := by
      have := mul_le_mul_of_nonneg_left hexp (sq_nonneg (extExpectedDeg p U (f s))⁻¹)
      refine this.trans_eq ?_
      field_simp [hμ.ne']
    linarith
  refine (integral_path_inv_deg_le p hinj hpos).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hend hprod_nonneg) hmid_nonneg

end InjectivePathBound

/-! ### 4. Walk incidence and arbitrary-walk expectation bound -/

section ArbitraryWalkBound

/-- Total number of half-edge incidences of vertex `u` along the walk sequence
`v : Fin (r + 1) → α`. -/
def walkIncidence {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) (u : α) : ℕ :=
  ∑ l : Fin r, ((if v l.castSucc = u then 1 else 0) + (if v l.succ = u then 1 else 0))

/-- Definitional unfolding of `SimpleGraph.walkIncidence`. -/
theorem walkIncidence_def {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) (u : α) :
    walkIncidence v u =
      ∑ l : Fin r, ((if v l.castSucc = u then 1 else 0) + (if v l.succ = u then 1 else 0)) := by
  unfold walkIncidence
  rfl

/-- The sum of `walkIncidence v u` over all visited vertices equals `2 * r`. -/
theorem sum_walkIncidence {α : Type*} [DecidableEq α] {r : ℕ} (v : Fin (r + 1) → α) :
    ∑ u ∈ walkVertexFinset v, walkIncidence v u = 2 * r := by
  simp_rw [walkIncidence_def]
  rw [Finset.sum_comm]
  have hstep : ∀ l : Fin r,
      ∑ u ∈ walkVertexFinset v,
        ((if v l.castSucc = u then 1 else 0) + (if v l.succ = u then 1 else 0)) = 2 := by
    intro l
    rw [Finset.sum_add_distrib]
    have h1 : ∑ u ∈ walkVertexFinset v, (if v l.castSucc = u then 1 else 0) = 1 := by
      have hm : v l.castSucc ∈ walkVertexFinset v :=
        (mem_walkVertexFinset_iff v).mpr ⟨l.castSucc, rfl⟩
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    have h2 : ∑ u ∈ walkVertexFinset v, (if v l.succ = u then 1 else 0) = 1 := by
      have hm : v l.succ ∈ walkVertexFinset v := (mem_walkVertexFinset_iff v).mpr ⟨l.succ, rfl⟩
      rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    rw [h1, h2]
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Every vertex visited by a walk of length `r ≥ 1` has `walkIncidence v u ≥ 1`. -/
theorem walkIncidence_pos_of_mem {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (r + 1) → α) {u : α} (hu : u ∈ walkVertexFinset v) :
    1 ≤ walkIncidence v u := by
  obtain ⟨t, rfl⟩ := (mem_walkVertexFinset_iff v).mp hu
  rw [walkIncidence_def]
  by_cases ht : t.val < r
  · let l : Fin r := ⟨t.val, ht⟩
    have hl : l.castSucc = t := Fin.ext rfl
    have hterm : 1 ≤ (if v l.castSucc = v t then 1 else 0) + (if v l.succ = v t then 1 else 0) := by
      simp [hl]
    exact hterm.trans (Finset.single_le_sum (f := fun l : Fin r ↦
      (if v l.castSucc = v t then 1 else 0) + (if v l.succ = v t then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))
  · let l : Fin r := ⟨r - 1, by omega⟩
    have hl : l.succ = t := Fin.ext (by dsimp [l]; omega)
    have hterm : 1 ≤ (if v l.castSucc = v t then 1 else 0) + (if v l.succ = v t then 1 else 0) := by
      simp [hl]
    exact hterm.trans (Finset.single_le_sum (f := fun l : Fin r ↦
      (if v l.castSucc = v t then 1 else 0) + (if v l.succ = v t then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))

private lemma prod_walk_pair_eq_prod_pow_walkIncidence {α : Type*} [DecidableEq α] {r : ℕ}
    (v : Fin (r + 1) → α) (a : α → ℝ) :
    ∏ l : Fin r, (a (v l.castSucc) * a (v l.succ)) =
      ∏ u ∈ walkVertexFinset v, a u ^ walkIncidence v u := by
  have hrhs : ∏ u ∈ walkVertexFinset v, a u ^ walkIncidence v u =
      ∏ u ∈ walkVertexFinset v, ∏ l : Fin r,
        (a u ^ (if v l.castSucc = u then 1 else 0) * a u ^ (if v l.succ = u then 1 else 0)) := by
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [walkIncidence_def, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [pow_add]
  rw [hrhs, Finset.prod_comm]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ u ∈ walkVertexFinset v, a u ^ (if v l.castSucc = u then 1 else 0) =
      a (v l.castSucc) := by
    rw [Finset.prod_eq_single (v l.castSucc)]
    · simp
    · intro u _ hne
      simp [hne.symm]
    · intro hnot
      exact (hnot ((mem_walkVertexFinset_iff v).mpr ⟨l.castSucc, rfl⟩)).elim
  have h2 : ∏ u ∈ walkVertexFinset v, a u ^ (if v l.succ = u then 1 else 0) = a (v l.succ) := by
    rw [Finset.prod_eq_single (v l.succ)]
    · simp
    · intro u _ hne
      simp [hne.symm]
    · intro hnot
      exact (hnot ((mem_walkVertexFinset_iff v).mpr ⟨l.succ, rfl⟩)).elim
  rw [h1, h2]

private lemma sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, Real.sqrt x ^ k = Real.sqrt (x ^ k)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ, sqrt_pow_of_nonneg hx k, ← Real.sqrt_mul (pow_nonneg hx k)]

/-- Poisson-comparison upper bound for the product of `G.moorePenroseSymmAdj` entries along an
arbitrary walk `v : Fin (r + 1) → V` restricted to a containing edge-presence event `B`. -/
theorem integral_walk_prod_on_edgeEvent_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → V)
    {U : Finset V} (hU : walkVertexFinset v ⊆ U)
    {B : Finset (Sym2 V)} (hB_sub : walkEdgeFinset v ⊆ B)
    (hB_nd : B ⊆ nonDiagSym2Finset V) (hB_in : ∀ e ∈ B, ∀ x ∈ e, x ∈ U) :
    ∫ G in {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet},
        (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ))
        ∂(inhomogeneousRandomMeasure V p) ≤
      (∏ e ∈ B, (p e : ℝ)) *
        ∏ u ∈ walkVertexFinset v,
          Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ walkIncidence v u)⁻¹
            ∂(poissonMeasure (extExpectedDeg p U u).toNNReal)) := by
  classical
  let μ := inhomogeneousRandomMeasure V p
  let E : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ B, e ∈ G.edgeSet}
  let Vw : Finset V := walkVertexFinset v
  let T : V → Finset (Sym2 V) := extIncidentEdges U
  let g : V → SimpleGraph V → ℝ := fun u G ↦
    (Real.sqrt ((((G.edgeSet ∩ (T u : Set (Sym2 V))).ncard : ℝ) + 1) ^ walkIncidence v u))⁻¹
  have hB_diag : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ mem_nonDiagSym2Finset_iff.mp (hB_nd he)
  have hT_nd : ∀ u ∈ Vw, ∀ e ∈ T u, ¬ e.IsDiag := fun u hu e he ↦
    mem_nonDiagSym2Finset_iff.mp (extIncidentEdges_subset_nonDiag (hU hu) he)
  have hT_disj : Set.Pairwise (Vw : Set V) (fun u₁ u₂ ↦ Disjoint (T u₁) (T u₂)) :=
    (pairwiseDisjoint_extIncidentEdges U).subset (Finset.coe_subset.mpr hU)
  have hpoint : ∀ G : SimpleGraph V,
      E.indicator (fun G' ↦ ∏ l : Fin r, G'.moorePenroseSymmAdj (v l.castSucc) (v l.succ)) G ≤
        (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ u ∈ Vw, g u G := by
    intro G
    by_cases hG : G ∈ E
    · have hGB : ∀ e ∈ B, e ∈ G.edgeSet := hG
      have hGadj : ∀ l : Fin r, G.Adj (v l.castSucc) (v l.succ) := fun l ↦
        (SimpleGraph.mem_edgeSet (G := G)).mp
          (hGB _ (hB_sub ((mem_walkEdgeFinset_iff v).mpr ⟨l, rfl⟩)))
      rw [Set.indicator_of_mem hG, ite_eq_left_iff.mpr fun h ↦ (h hGB).elim, one_mul]
      have hprod_eq :
          ∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ) =
            ∏ u ∈ Vw, (Real.sqrt ((G.degree u : ℝ) ^ walkIncidence v u))⁻¹ := by
        have hstep : ∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ) =
            ∏ l : Fin r, ((Real.sqrt (G.degree (v l.castSucc) : ℝ))⁻¹ *
              (Real.sqrt (G.degree (v l.succ) : ℝ))⁻¹) := by
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [moorePenroseSymmAdj_apply, ite_eq_left_iff.mpr fun h ↦ (h (hGadj l)).elim,
            Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
        rw [hstep, prod_walk_pair_eq_prod_pow_walkIncidence v
          (fun u ↦ (Real.sqrt (G.degree u : ℝ))⁻¹)]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [inv_pow, sqrt_pow_of_nonneg (Nat.cast_nonneg _)]
      rw [hprod_eq]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun u hu ↦ ?_
      have hdeg_le : (G.edgeSet ∩ (T u : Set (Sym2 V))).ncard + 1 ≤ G.degree u := by
        refine ncard_inter_extIncidentEdges_add_le_degree G ?_
        obtain ⟨t, rfl⟩ := (mem_walkVertexFinset_iff v).mp hu
        by_cases ht : t.val < r
        · let l : Fin r := ⟨t.val, ht⟩
          have hl : l.castSucc = t := Fin.ext rfl
          have hmem : v l.succ ∈ G.neighborFinset (v t) ∩ U := by
            refine Finset.mem_inter.mpr ⟨?_, hU ((mem_walkVertexFinset_iff v).mpr ⟨l.succ, rfl⟩)⟩
            simpa [mem_neighborFinset, hl] using hGadj l
          exact Finset.one_le_card.mpr ⟨_, hmem⟩
        · let l : Fin r := ⟨r - 1, by omega⟩
          have hl : l.succ = t := Fin.ext (by dsimp [l]; omega)
          have hmem : v l.castSucc ∈ G.neighborFinset (v t) ∩ U := by
            refine Finset.mem_inter.mpr
              ⟨?_, hU ((mem_walkVertexFinset_iff v).mpr ⟨l.castSucc, rfl⟩)⟩
            simpa [mem_neighborFinset, hl] using (hGadj l).symm
          exact Finset.one_le_card.mpr ⟨_, hmem⟩
      refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt ?_)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdeg_le) _
    · have hGB : ¬ ∀ e ∈ B, e ∈ G.edgeSet := hG
      rw [Set.indicator_of_notMem hG, ite_eq_right_iff.mpr fun h ↦ (hGB h).elim, zero_mul]
  have hstep1 :
      ∫ G in E, (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ)) ∂μ ≤
        ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ u ∈ Vw, g u G ∂μ := by
    rw [← integral_indicator (Set.toFinite E).measurableSet]
    exact integral_mono Integrable.of_finite Integrable.of_finite hpoint
  have hg_supp : ∀ u ∈ Vw, ∀ G₁ G₂ : SimpleGraph V,
      (∀ e ∈ T u, e ∈ G₁.edgeSet ↔ e ∈ G₂.edgeSet) → g u G₁ = g u G₂ := fun u _ ↦
    edgeSupport_ncard_inter (T u)
      (fun n ↦ (Real.sqrt (((n : ℝ) + 1) ^ walkIncidence v u))⁻¹)
  have hbiU_nd : ∀ e ∈ Vw.biUnion T, ¬ e.IsDiag := by
    intro e he
    obtain ⟨u, hu, heu⟩ := Finset.mem_biUnion.mp he
    exact hT_nd u hu e heu
  have hdisj_B : Disjoint B (Vw.biUnion T) :=
    Finset.disjoint_left.mpr fun e heB heU ↦ by
      obtain ⟨u, _, heu⟩ := Finset.mem_biUnion.mp heU
      exact Finset.disjoint_left.mp (disjoint_extIncidentEdges_of_subset hB_in) heB heu
  have hfac1 :
      ∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) * ∏ u ∈ Vw, g u G ∂μ =
        (∫ G, (if ∀ e ∈ B, e ∈ G.edgeSet then (1 : ℝ) else 0) ∂μ) *
          (∫ G, ∏ u ∈ Vw, g u G ∂μ) :=
    integral_mul_of_disjoint_edgeSupport p hB_diag hbiU_nd hdisj_B
      (fun G₁ G₂ hEq ↦ by
        have hiff : (∀ e ∈ B, e ∈ G₁.edgeSet) ↔ (∀ e ∈ B, e ∈ G₂.edgeSet) :=
          ⟨fun h e he ↦ (hEq e he).mp (h e he), fun h e he ↦ (hEq e he).mpr (h e he)⟩
        simp [hiff])
      (fun G₁ G₂ hEq ↦ Finset.prod_congr rfl fun u hu ↦
        hg_supp u hu G₁ G₂ fun e he ↦ hEq e (Finset.mem_biUnion.mpr ⟨u, hu, he⟩))
  have hfac2 : ∫ G, ∏ u ∈ Vw, g u G ∂μ = ∏ u ∈ Vw, ∫ G, g u G ∂μ :=
    integral_finset_prod_of_pairwise_disjoint_edgeSupport p Vw T g hT_nd hT_disj hg_supp
  refine hstep1.trans ?_
  rw [hfac1, hfac2, integral_indicator_edgeEvent p hB_diag]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun e _ ↦ (p e).property.1)
  refine Finset.prod_le_prod₀
    (fun u _ ↦ integral_nonneg fun _ ↦ by dsimp [g]; positivity) fun u hu ↦ ?_
  have hpo := integral_inv_sqrt_add_one_pow_ncard_le_poisson p (hT_nd u hu)
    (walkIncidence_pos_of_mem hr v hu)
  simpa [g, T, extExpectedDeg_def] using hpo

/-- Full expectation upper bound for the product of `G.moorePenroseSymmAdj` entries along an
arbitrary non-looping walk `v : Fin (r + 1) → V` of length `r ≥ 1`. -/
theorem integral_walk_prod_le {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → V)
    (hne : ∀ l : Fin r, v l.castSucc ≠ v l.succ) :
    ∫ G, (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ))
        ∂(inhomogeneousRandomMeasure V p) ≤
      (∏ e ∈ walkEdgeFinset v, (p e : ℝ)) *
        ∏ u ∈ walkVertexFinset v,
          Real.sqrt (∫ n : ℕ, (((n : ℝ) + 1) ^ walkIncidence v u)⁻¹
            ∂(poissonMeasure (extExpectedDeg p (walkVertexFinset v) u).toNNReal)) := by
  classical
  let E : Set (SimpleGraph V) := {G : SimpleGraph V | ∀ e ∈ walkEdgeFinset v, e ∈ G.edgeSet}
  have hfull :
      ∫ G, (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ))
          ∂(inhomogeneousRandomMeasure V p) =
        ∫ G in E, (∏ l : Fin r, G.moorePenroseSymmAdj (v l.castSucc) (v l.succ))
          ∂(inhomogeneousRandomMeasure V p) := by
    rw [← integral_indicator (Set.toFinite E).measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun G ↦ ?_)
    by_cases hG : G ∈ E
    · rw [Set.indicator_of_mem hG]
    · rw [Set.indicator_of_notMem hG]
      have hex : ∃ l : Fin r, ¬ G.Adj (v l.castSucc) (v l.succ) := by
        by_contra hall
        push Not at hall
        apply hG
        intro e he
        obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
        exact (SimpleGraph.mem_edgeSet (G := G)).mpr (hall l)
      obtain ⟨l, hl⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [moorePenroseSymmAdj_apply, hl])
  have hB_nd : walkEdgeFinset v ⊆ nonDiagSym2Finset V := by
    intro e he
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    exact mem_nonDiagSym2Finset_iff.mpr (by simpa using hne l)
  have hB_in : ∀ e ∈ walkEdgeFinset v, ∀ x ∈ e, x ∈ walkVertexFinset v := by
    intro e he x hx
    obtain ⟨l, rfl⟩ := (mem_walkEdgeFinset_iff v).mp he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (mem_walkVertexFinset_iff v).mpr ⟨l.castSucc, rfl⟩
    · exact (mem_walkVertexFinset_iff v).mpr ⟨l.succ, rfl⟩
  rw [hfull]
  exact integral_walk_prod_on_edgeEvent_le p hr v
    Finset.Subset.rfl Finset.Subset.rfl hB_nd hB_in

end ArbitraryWalkBound

end SimpleGraph
