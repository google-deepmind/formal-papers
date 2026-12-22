module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Ollivier–Ricci Curvature on Simple Graphs

Ollivier–Ricci curvature on locally finite simple graphs built on
`Mathlib.Combinatorics.SimpleGraph.Metric` and `TauCeti.MeasureTheory.OptimalTransport`:
extended shortest-path metric wrapper `WithGraphMetric G`, uniform neighbor laws
`neighborUniformMeasure` / `neighborUniformPMF`, Ollivier–Ricci curvature `ollivierRicci` and
`edgeOllivierRicci` with primal `TauCeti.TransportMatrix` and Kantorovich–Rubinstein duality,
Jost–Liu degree lower bound and exact evaluations on acyclic and complete graphs, and concrete
non-vacuity witnesses on `Fin 3`, `Fin 4`, and `Fin 5`.

Lin–Lu–Yau curvature and Jost–Münch weighted augmented Forman duality are developed in
`PaperLib.Combinatorics.GraphCurvature.WeightedForman`.

## Main declarations

- `SimpleGraph.WithGraphMetric`, `SimpleGraph.toGraphMetric`, `SimpleGraph.ofGraphMetric`,
  `SimpleGraph.instEMetricSpaceWithGraphMetric`,
  `SimpleGraph.lipschitzWith_one_withGraphMetric_iff`, `SimpleGraph.graphInfPotential`,
  `SimpleGraph.lipschitz_graphInfPotential`.
- `SimpleGraph.neighborUniformMeasure`, `SimpleGraph.neighborUniformMeasure_singleton`,
  `SimpleGraph.neighborUniformMeasure_apply_eq_ite`,
  `SimpleGraph.isProbabilityMeasure_neighborUniformMeasure`,
  `SimpleGraph.neighborUniformMeasure_eq_zero_of_degree_eq_zero`,
  `SimpleGraph.neighborUniformPMF`, `SimpleGraph.neighborUniformPMF_apply_eq_ite`,
  `SimpleGraph.neighborUniformPMF_map_toMeasure`.
- `SimpleGraph.ollivierRicci`, `SimpleGraph.ollivierRicci_comm`, `SimpleGraph.edgeOllivierRicci`,
  `SimpleGraph.edgeOllivierRicci_mk`, `SimpleGraph.ollivierRicci_of_adj`,
  `SimpleGraph.wassersteinEDist_neighborUniformMeasure_le_three`,
  `SimpleGraph.wassersteinEDist_neighborUniformMeasure_toReal_eq_sInf_transportMatrix`,
  `SimpleGraph.wassersteinEDist_neighborUniformMeasure_toReal_eq_sSup_lipschitz`,
  `SimpleGraph.jostLiu_lower_bound`, `SimpleGraph.neg_two_le_ollivierRicci_of_adj`,
  `SimpleGraph.ollivierRicci_le_one_of_adj`.
- `SimpleGraph.ollivierRicci_of_isAcyclic`, `SimpleGraph.ollivierRicci_top`.
- `SimpleGraph.exists_pos_ollivierRicci_finThree`,
  `SimpleGraph.exists_zero_ollivierRicci_finThree`, `SimpleGraph.ollivierRicci_top_finFour`,
  `SimpleGraph.exists_neg_ollivierRicci_finFive`.

## References

* Micaletto & Nigrelli (2026), From Proxy to Certificate: Two-Sided Ollivier-Ricci Bounds from
  Balanced Forman Curvature, arXiv:2603.13535 / https://github.com/GiorgioMB/BF-OR-Lean, prior
  Lean 4 + Mathlib mechanization of Ollivier-Ricci curvature on graphs.
* Ollivier (2009), Ricci curvature of Markov chains on metric spaces, J. Funct. Anal. 256(3),
  foundational definition of Ollivier-Ricci curvature.
* Jost & Liu (2014), Ollivier's Ricci curvature, local clustering and curvature-dimension
  inequalities on graphs, Discrete Comput. Geom. 51(2), source of jostLiu_lower_bound.
* Prior mechanization — Lean 4 + Mathlib: Giorgio Micaletto & Tebe Nigrelli, BF-OR-Lean
  (https://github.com/GiorgioMB/BF-OR-Lean, arXiv:2603.13535)
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace SimpleGraph

/-! ### 1. Canonical Graph Extended Metric Wrapper -/

section WithGraphMetric

variable {V : Type*} (G : SimpleGraph V)

/-- Vertex type `V` equipped with the shortest-path extended metric `(G.edist x y).toENNReal`
and the discrete measurable structure. -/
def WithGraphMetric (_G : SimpleGraph V) : Type _ := V

/-- Canonical equivalence sending vertices of `G` into `WithGraphMetric G`. -/
def toGraphMetric : V ≃ WithGraphMetric G := Equiv.refl V

/-- Canonical equivalence reading vertices back from `WithGraphMetric G`. -/
def ofGraphMetric : WithGraphMetric G ≃ V := (toGraphMetric G).symm

/-- `ofGraphMetric` is left inverse to `toGraphMetric`. -/
@[simp, grind =]
theorem ofGraphMetric_toGraphMetric (v : V) : ofGraphMetric G (toGraphMetric G v) = v := rfl

/-- `toGraphMetric` is left inverse to `ofGraphMetric`. -/
@[simp, grind =]
theorem toGraphMetric_ofGraphMetric (x : WithGraphMetric G) :
    toGraphMetric G (ofGraphMetric G x) = x := rfl

/-- Symmetry of `toGraphMetric` equals `ofGraphMetric`. -/
@[simp] theorem toGraphMetric_symm_eq : (toGraphMetric G).symm = ofGraphMetric G := rfl

/-- Symmetry of `ofGraphMetric` equals `toGraphMetric`. -/
@[simp] theorem ofGraphMetric_symm_eq : (ofGraphMetric G).symm = toGraphMetric G := rfl

/-- Canonical `EMetricSpace` structure on `WithGraphMetric G` induced by `SimpleGraph.edist`. -/
noncomputable instance instEMetricSpaceWithGraphMetric : EMetricSpace (WithGraphMetric G) :=
  { PseudoEMetricSpace.ofEDist
      (fun x y : WithGraphMetric G ↦ (G.edist (ofGraphMetric G x) (ofGraphMetric G y)).toENNReal)
      (fun _ ↦ by simp) (fun _ _ ↦ by simp [SimpleGraph.edist_comm])
      (fun x y z ↦ (ENat.toENNReal_mono SimpleGraph.edist_triangle).trans_eq
        (ENat.toENNReal_add _ _)) with
    eq_of_edist_eq_zero {x y} h := (ofGraphMetric G).injective
      (SimpleGraph.edist_eq_zero_iff.1 (ENat.toENNReal_eq_zero.1 h)) }

/-- The extended distance on `WithGraphMetric G` equals `(G.edist _ _).toENNReal`. -/
@[simp, grind =]
theorem edist_withGraphMetric (x y : WithGraphMetric G) :
    EDist.edist x y = (G.edist (ofGraphMetric G x) (ofGraphMetric G y)).toENNReal := rfl

/-- The discrete measurable space on `WithGraphMetric G`. -/
instance instMeasurableSpaceWithGraphMetric : MeasurableSpace (WithGraphMetric G) := ⊤

/-- Every set is measurable on `WithGraphMetric G`. -/
instance instDiscreteMeasurableSpaceWithGraphMetric :
    DiscreteMeasurableSpace (WithGraphMetric G) := ⟨fun _ ↦ trivial⟩

/-- Finiteness transfers from `V` to `WithGraphMetric G`. -/
instance instFintypeWithGraphMetric [Fintype V] : Fintype (WithGraphMetric G) :=
  Fintype.ofEquiv V (toGraphMetric G)

/-- A function varying by at most `1` on edges varies by at most the walk length. -/
theorem abs_sub_le_walk_length_of_adj_bound {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have h := (abs_add_le (f a - f b) (f b - f c)).trans (add_le_add (hf a b hab) ih)
    simp only [sub_add_sub_cancel] at h
    simpa [add_comm] using h

/-- A real function on `WithGraphMetric G` is `1`-Lipschitz iff adjacent values differ by `≤ 1`. -/
theorem lipschitzWith_one_withGraphMetric_iff {f : WithGraphMetric G → ℝ} :
    LipschitzWith 1 f ↔
      ∀ x y, G.Adj x y → |f (toGraphMetric G x) - f (toGraphMetric G y)| ≤ 1 := by
  constructor
  · intro hf x y hxy
    have h := hf.edist_le_mul (toGraphMetric G x) (toGraphMetric G y)
    rw [ENNReal.coe_one, one_mul, edist_withGraphMetric, ofGraphMetric_toGraphMetric,
      ofGraphMetric_toGraphMetric, SimpleGraph.edist_eq_one_iff_adj.2 hxy, ENat.toENNReal_one,
      edist_dist, Real.dist_eq] at h
    exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).1 (by simpa using h)
  · intro hf x y
    rw [ENNReal.coe_one, one_mul, edist_withGraphMetric, edist_dist, Real.dist_eq]
    by_cases hr : G.Reachable (ofGraphMetric G x) (ofGraphMetric G y)
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      rw [← hp, ENat.toENNReal_coe]
      exact (ENNReal.ofReal_le_ofReal
        (by simpa using abs_sub_le_walk_length_of_adj_bound G hf p)).trans (by simp)
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr, ENat.toENNReal_top]; exact le_top

/-- Any neighbor of `u` and any neighbor of `v` across `G.Adj u v` have `edist ≤ 3`. -/
theorem edist_le_three_of_adj_of_adj {u v x y : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) : G.edist x y ≤ 3 :=
  (Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))).edist_le.trans_eq (by simp)

/-- Any neighbor of `u` and any neighbor of `v` across `G.Adj u v` have `dist ≤ 3`. -/
theorem dist_le_three_of_adj_of_adj {u v x y : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) : G.dist x y ≤ 3 :=
  (G.dist_le (Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil)))).trans_eq (by simp)

/-- Any neighbor of `u` and any neighbor of `v` across `G.Adj u v` are reachable. -/
theorem reachable_of_adj_of_adj {u v x y : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) : G.Reachable x y :=
  (Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))).reachable

/-- Graph infimal-convolution `1`-Lipschitz extension of `ψ : S → ℝ` on the component of `u`. -/
noncomputable def graphInfPotential {S : Finset V} (hS : S.Nonempty) (u : V)
    (ψ : S → ℝ) (z : V) : ℝ := by
  classical
  exact if G.Reachable u z then
    (Finset.univ : Finset S).inf' (Finset.univ_nonempty_iff.2 ⟨⟨hS.choose, hS.choose_spec⟩⟩)
      fun y ↦ (G.dist z y.val : ℝ) - ψ y
  else 0

/-- Evaluation of `graphInfPotential` at any vertex reachable from `u`. -/
theorem graphInfPotential_of_reachable {S : Finset V} (hS : S.Nonempty) (u : V)
    (ψ : S → ℝ) {z : V} (hz : G.Reachable u z) :
    G.graphInfPotential hS u ψ z =
      (Finset.univ : Finset S).inf' (Finset.univ_nonempty_iff.2 ⟨⟨hS.choose, hS.choose_spec⟩⟩)
        fun y ↦ (G.dist z y.val : ℝ) - ψ y := by
  classical simp [graphInfPotential, hz]

/-- `graphInfPotential` is `1`-Lipschitz on every edge of `G`. -/
theorem lipschitz_graphInfPotential {S : Finset V} (hS : S.Nonempty) (u : V) (ψ : S → ℝ) :
    ∀ a b, G.Adj a b → |G.graphInfPotential hS u ψ a - G.graphInfPotential hS u ψ b| ≤ 1 := by
  classical
  have hne : (Finset.univ : Finset S).Nonempty :=
    Finset.univ_nonempty_iff.2 ⟨⟨hS.choose, hS.choose_spec⟩⟩
  intro a b hab
  have hreq : G.Reachable u a ↔ G.Reachable u b :=
    ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩
  by_cases ha : G.Reachable u a
  · have hsub : ∀ p q : V, G.Reachable u p → G.Reachable u q → G.Adj p q →
        G.graphInfPotential hS u ψ p - G.graphInfPotential hS u ψ q ≤ 1 := fun p q hp hq hpq ↦ by
      rw [G.graphInfPotential_of_reachable hS u ψ hp, G.graphInfPotential_of_reachable hS u ψ hq,
        sub_le_iff_le_add]
      obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' hne (fun y : S ↦ (G.dist q y.val : ℝ) - ψ y)
      rw [hy₀]
      refine (Finset.inf'_le (fun y : S ↦ (G.dist p y.val : ℝ) - ψ y) (Finset.mem_univ y₀)).trans ?_
      have htri := hpq.reachable.dist_triangle_left y₀.val
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hpq] at htri
      have : (G.dist p y₀.val : ℝ) ≤ 1 + (G.dist q y₀.val : ℝ) := by exact_mod_cast htri
      linarith
    exact abs_le.2 ⟨by linarith [hsub b a (hreq.1 ha) ha hab.symm], hsub a b ha (hreq.1 ha) hab⟩
  · simp [graphInfPotential, ha, show ¬ G.Reachable u b from fun h ↦ ha (hreq.2 h)]

end WithGraphMetric

/-! ### 2. Uniform Neighbor Probability Measures and PMFs -/

section NeighborUniform

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- An adjacent vertex has strictly positive degree. -/
theorem degree_pos_of_adj {u v : V} (huv : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.2 ⟨v, (G.mem_neighborFinset u v).2 huv⟩

/-- Uniform probability measure on neighbors of `v` in `WithGraphMetric G` (zero if isolated). -/
noncomputable def neighborUniformMeasure (v : V) : Measure (WithGraphMetric G) :=
  (G.degree v : ℝ≥0∞)⁻¹ • ∑ w ∈ G.neighborFinset v, Measure.dirac (toGraphMetric G w)

/-- Definitional equation for `SimpleGraph.neighborUniformMeasure`. -/
theorem neighborUniformMeasure_def (v : V) :
    G.neighborUniformMeasure v =
      (G.degree v : ℝ≥0∞)⁻¹ • ∑ w ∈ G.neighborFinset v, Measure.dirac (toGraphMetric G w) := rfl

/-- At an isolated vertex, the uniform neighbor measure is `0`. -/
theorem neighborUniformMeasure_eq_zero_of_degree_eq_zero {v : V} (hv : G.degree v = 0) :
    G.neighborUniformMeasure v = 0 := by
  have hempty : G.neighborFinset v = ∅ :=
    Finset.card_eq_zero.1 (by rwa [G.card_neighborFinset_eq_degree])
  simp [neighborUniformMeasure_def, hempty]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Evaluation of `neighborUniformMeasure` on a singleton `{toGraphMetric G w}`. -/
theorem neighborUniformMeasure_singleton (v w : V) [Decidable (G.Adj v w)] :
    G.neighborUniformMeasure v {toGraphMetric G w} =
      if G.Adj v w then (G.degree v : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [neighborUniformMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  have hterm : ∀ x ∈ G.neighborFinset v,
      (Measure.dirac (toGraphMetric G x)) {toGraphMetric G w} = if x = w then 1 else 0 :=
    fun x _ ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      by_cases hxw : x = w <;> simp [Set.indicator, hxw, (toGraphMetric G).injective.eq_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ w]
  by_cases hvw : G.Adj v w
  · simp [hvw, (G.mem_neighborFinset v w).2 hvw]
  · simp [hvw, show w ∉ G.neighborFinset v from fun h ↦ hvw ((G.mem_neighborFinset v w).1 h)]

/-- Evaluation of `neighborUniformMeasure` on any singleton `{x}` in `WithGraphMetric G`. -/
theorem neighborUniformMeasure_apply_eq_ite (v : V) (x : WithGraphMetric G)
    [Decidable (G.Adj v (ofGraphMetric G x))] :
    G.neighborUniformMeasure v {x} =
      if G.Adj v (ofGraphMetric G x) then (G.degree v : ℝ≥0∞)⁻¹ else 0 := by
  simpa using G.neighborUniformMeasure_singleton v (ofGraphMetric G x)

/-- At any vertex of positive degree, `neighborUniformMeasure` is a probability measure. -/
theorem isProbabilityMeasure_neighborUniformMeasure {v : V} (hpos : 0 < G.degree v) :
    IsProbabilityMeasure (G.neighborUniformMeasure v) := by
  refine ⟨?_⟩
  rw [neighborUniformMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)

private lemma neighborUniformMeasure_eq_finiteProbMeasure {v : V} (hpos : 0 < G.degree v) :
    G.neighborUniformMeasure v =
      MeasureTheory.finiteProbMeasure
        (fun w : G.neighborFinset v ↦ toGraphMetric G w.val) (fun _ ↦ (G.degree v : ℝ)⁻¹) := by
  rw [neighborUniformMeasure_def, MeasureTheory.finiteProbMeasure_def, Finset.smul_sum,
    ← Finset.sum_coe_sort (G.neighborFinset v)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hpos), ENNReal.ofReal_natCast]

/-- Every real function on `WithGraphMetric G` is integrable against `neighborUniformMeasure v`. -/
theorem integrable_neighborUniformMeasure (v : V) (f : WithGraphMetric G → ℝ) :
    Integrable f (G.neighborUniformMeasure v) := by
  by_cases h0 : G.degree v = 0
  · rw [G.neighborUniformMeasure_eq_zero_of_degree_eq_zero h0]; exact integrable_zero_measure
  · rw [G.neighborUniformMeasure_eq_finiteProbMeasure (Nat.pos_of_ne_zero h0)]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _

/-- Integration against `neighborUniformMeasure v` averages `f` over `G.neighborFinset v`. -/
theorem integral_neighborUniformMeasure (v : V) (f : WithGraphMetric G → ℝ) :
    ∫ x, f x ∂(G.neighborUniformMeasure v) =
      (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f (toGraphMetric G w) := by
  by_cases h0 : G.degree v = 0
  · rw [G.neighborUniformMeasure_eq_zero_of_degree_eq_zero h0, integral_zero_measure, h0]; simp
  · rw [G.neighborUniformMeasure_eq_finiteProbMeasure (Nat.pos_of_ne_zero h0),
      MeasureTheory.integral_finiteProbMeasure (hw := fun _ ↦ by positivity), Finset.mul_sum,
      ← Finset.sum_coe_sort (G.neighborFinset v)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]

/-- The uniform neighbor probability mass function on `V` at a vertex `v` of positive degree. -/
noncomputable def neighborUniformPMF (v : V) (hpos : 0 < G.degree v) : PMF V :=
  ⟨fun w ↦ Set.indicator (G.neighborSet v) (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) w, by
    have hfin : HasSum
        (fun w ↦ Set.indicator (G.neighborSet v) (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) w)
        (∑ w ∈ G.neighborFinset v,
          Set.indicator (G.neighborSet v) (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) w) :=
      hasSum_sum_of_ne_finset_zero fun w hw ↦ by
        simp [Set.indicator, show w ∉ G.neighborSet v from fun h ↦
          hw ((G.mem_neighborFinset v w).2 h)]
    have hval : (∑ w ∈ G.neighborFinset v,
        Set.indicator (G.neighborSet v) (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) w) = 1 := by
      rw [Finset.sum_congr rfl
          (fun w hw ↦ Set.indicator_of_mem ((G.mem_neighborFinset v w).1 hw) _),
        Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)
    rwa [hval] at hfin⟩

/-- Evaluation of `neighborUniformPMF` at any vertex `w`. -/
theorem neighborUniformPMF_apply_eq_ite (v : V) (hpos : 0 < G.degree v) (w : V)
    [Decidable (G.Adj v w)] :
    G.neighborUniformPMF v hpos w = if G.Adj v w then (G.degree v : ℝ≥0∞)⁻¹ else 0 := by
  change Set.indicator (G.neighborSet v) (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) w = _
  by_cases hvw : G.Adj v w <;> simp [Set.indicator, hvw]

/-- Pushing `neighborUniformPMF v hpos` forward along `toGraphMetric G` recovers
`neighborUniformMeasure v`. -/
theorem neighborUniformPMF_map_toMeasure (v : V) (hpos : 0 < G.degree v) :
    ((G.neighborUniformPMF v hpos).map (toGraphMetric G)).toMeasure =
      G.neighborUniformMeasure v := by
  classical
  ext s _
  rw [PMF.toMeasure_apply_eq_tsum]
  have hterm : ∀ x : WithGraphMetric G,
      ((G.neighborUniformPMF v hpos).map (toGraphMetric G)) x =
        G.neighborUniformMeasure v {x} := fun x ↦ by
    rw [PMF.map_apply, tsum_eq_single (ofGraphMetric G x)]
    · simp [G.neighborUniformPMF_apply_eq_ite, G.neighborUniformMeasure_apply_eq_ite]
    · intro b hb; exact ite_eq_right (fun h ↦ hb (by simp [h]))
  have htsum : (∑' x : WithGraphMetric G,
        s.indicator ((G.neighborUniformPMF v hpos).map (toGraphMetric G)) x) =
      ∑ w ∈ G.neighborFinset v,
        s.indicator (fun y ↦ G.neighborUniformMeasure v {y}) (toGraphMetric G w) := by
    rw [show (fun x ↦ s.indicator ((G.neighborUniformPMF v hpos).map (toGraphMetric G)) x) =
        fun x ↦ s.indicator (fun y ↦ G.neighborUniformMeasure v {y}) x by
          ext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx, hterm],
      tsum_eq_sum (s := (G.neighborFinset v).image (toGraphMetric G))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (toGraphMetric G).injective h]
    · intro x hx
      have hn : ¬ G.Adj v (ofGraphMetric G x) := fun h ↦ hx <| Finset.mem_image.2
        ⟨ofGraphMetric G x, (G.mem_neighborFinset v _).2 h, toGraphMetric_ofGraphMetric G x⟩
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs, G.neighborUniformMeasure_apply_eq_ite, ite_eq_right hn]
      · exact Set.indicator_of_notMem hxs _
  rw [htsum]
  conv_rhs => rw [neighborUniformMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  by_cases hs : toGraphMetric G w ∈ s <;>
    simp [Set.indicator, hs, G.neighborUniformMeasure_singleton, (G.mem_neighborFinset v w).1 hw,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]

end NeighborUniform

/-! ### 3. Ollivier–Ricci Curvature, Primal Transport, and Kantorovich–Rubinstein Duality -/

section OllivierRicci

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Ollivier–Ricci curvature** between vertices `u` and `v`:
`κ(u, v) = 1 - W₁(μ_u, μ_v) / d(u, v)`. -/
noncomputable def ollivierRicci (u v : V) : ℝ :=
  1 - (TauCeti.wassersteinEDist 1
      (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal / (G.dist u v : ℝ)

/-- Definitional equation for `SimpleGraph.ollivierRicci`. -/
theorem ollivierRicci_def (u v : V) :
    G.ollivierRicci u v =
      1 - (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal / (G.dist u v : ℝ) :=
  rfl

private lemma isWeightVec_neighborUniform {v : V} (hpos : 0 < G.degree v) :
    MeasureTheory.IsWeightVec (fun _ : G.neighborFinset v ↦ (G.degree v : ℝ)⁻¹) :=
  ⟨fun _ ↦ by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hpos.ne')⟩

private lemma wasserstein_comm_of_zero_pos {u v : V} (hu : G.degree u = 0) (hv : 0 < G.degree v) :
    TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure u) (G.neighborUniformMeasure v) =
      TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure v) (G.neighborUniformMeasure u) := by
  have := G.isProbabilityMeasure_neighborUniformMeasure hv
  have hno1 : ¬ ∃ π, TauCeti.IsCoupling π (G.neighborUniformMeasure u)
      (G.neighborUniformMeasure v) := by
    rintro ⟨π, hπ⟩
    have h1 : π Set.univ = 0 := by
      rw [← Set.univ_prod_univ, hπ.measure_prod_univ MeasurableSet.univ,
        G.neighborUniformMeasure_eq_zero_of_degree_eq_zero hu]; rfl
    have h2 : π Set.univ = 1 := by
      rw [← Set.univ_prod_univ, hπ.measure_univ_prod MeasurableSet.univ, measure_univ]
    exact zero_ne_one (h1.symm.trans h2)
  have hno2 : ¬ ∃ π, TauCeti.IsCoupling π (G.neighborUniformMeasure v)
      (G.neighborUniformMeasure u) := fun ⟨π, hπ⟩ ↦
    hno1 ⟨π.map Prod.swap, TauCeti.isCoupling_map_swap_iff.2 hπ⟩
  rw [TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno1,
    TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno2]

/-- Symmetry of `W₁` between uniform neighbor measures (valid without countability on `V`). -/
theorem wassersteinEDist_neighborUniformMeasure_comm (u v : V) :
    TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure u) (G.neighborUniformMeasure v) =
      TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure v) (G.neighborUniformMeasure u) := by
  by_cases hu : G.degree u = 0
  · by_cases hv : G.degree v = 0
    · rw [G.neighborUniformMeasure_eq_zero_of_degree_eq_zero hu,
        G.neighborUniformMeasure_eq_zero_of_degree_eq_zero hv]
    · exact G.wasserstein_comm_of_zero_pos hu (Nat.pos_of_ne_zero hv)
  · by_cases hv : G.degree v = 0
    · exact (G.wasserstein_comm_of_zero_pos hv (Nat.pos_of_ne_zero hu)).symm
    · have key : ∀ {a b : V} (ha : 0 < G.degree a) (hb : 0 < G.degree b),
          TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure b) (G.neighborUniformMeasure a) ≤
            TauCeti.wassersteinEDist 1
              (G.neighborUniformMeasure a) (G.neighborUniformMeasure b) := fun {a b} ha hb ↦ by
        rw [G.neighborUniformMeasure_eq_finiteProbMeasure ha,
          G.neighborUniformMeasure_eq_finiteProbMeasure hb]
        obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
          (p := 1) one_ne_zero ENNReal.one_ne_top
          (fun x : G.neighborFinset a ↦ toGraphMetric G x.val)
          (fun y : G.neighborFinset b ↦ toGraphMetric G y.val)
          (G.isWeightVec_neighborUniform ha) (G.isWeightVec_neighborUniform hb)
        have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
          (p := 1) one_ne_zero ENNReal.one_ne_top
          (fun y : G.neighborFinset b ↦ toGraphMetric G y.val)
          (fun x : G.neighborFinset a ↦ toGraphMetric G x.val)
          (MeasureTheory.isDiscreteCoupling_symm hW)
        simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq hle
        rw [hWeq]
        refine hle.trans_eq ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [PseudoEMetricSpace.edist_comm]
      exact le_antisymm (key (Nat.pos_of_ne_zero hv) (Nat.pos_of_ne_zero hu))
        (key (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv))

/-- Ollivier–Ricci curvature is symmetric in its two vertices. -/
theorem ollivierRicci_comm (u v : V) : G.ollivierRicci u v = G.ollivierRicci v u := by
  simp only [ollivierRicci_def, G.wassersteinEDist_neighborUniformMeasure_comm,
    SimpleGraph.dist_comm]

/-- Edge-level Ollivier–Ricci curvature `Sym2 V → ℝ` obtained by lifting `ollivierRicci`. -/
noncomputable def edgeOllivierRicci (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨G.ollivierRicci, G.ollivierRicci_comm⟩ e

/-- Definitional equation for `SimpleGraph.edgeOllivierRicci`. -/
theorem edgeOllivierRicci_def (e : Sym2 V) :
    G.edgeOllivierRicci e = Sym2.lift ⟨G.ollivierRicci, G.ollivierRicci_comm⟩ e := rfl

/-- Evaluation of `edgeOllivierRicci` on `s(u, v)` equals `ollivierRicci u v`. -/
@[simp, grind =]
theorem edgeOllivierRicci_mk (u v : V) : G.edgeOllivierRicci s(u, v) = G.ollivierRicci u v := rfl

/-- On an edge `G.Adj u v`, `κ(u, v) = 1 - W₁(μ_u, μ_v).toReal`. -/
theorem ollivierRicci_of_adj {u v : V} (huv : G.Adj u v) :
    G.ollivierRicci u v =
      1 - (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal := by
  rw [ollivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.2 huv, Nat.cast_one, div_one]

/-- Across any edge `G.Adj u v`, `W₁(μ_u, μ_v) ≤ 3`. -/
theorem wassersteinEDist_neighborUniformMeasure_le_three {u v : V} (huv : G.Adj u v) :
    TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure u) (G.neighborUniformMeasure v) ≤ 3 := by
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  rw [G.neighborUniformMeasure_eq_finiteProbMeasure hu,
    G.neighborUniformMeasure_eq_finiteProbMeasure hv]
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun x : G.neighborFinset u ↦ toGraphMetric G x.val)
    (fun y : G.neighborFinset v ↦ toGraphMetric G y.val)
    (MeasureTheory.isDiscreteCoupling_mul
      (G.isWeightVec_neighborUniform hu) (G.isWeightVec_neighborUniform hv))
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans ?_
  have hnn : (0 : ℝ) ≤ (G.degree u : ℝ)⁻¹ * (G.degree v : ℝ)⁻¹ := by positivity
  calc (∑ x : G.neighborFinset u, ∑ y : G.neighborFinset v,
          ENNReal.ofReal ((G.degree u : ℝ)⁻¹ * (G.degree v : ℝ)⁻¹) *
            EDist.edist (toGraphMetric G x.val) (toGraphMetric G y.val))
      ≤ ∑ _x : G.neighborFinset u, ∑ _y : G.neighborFinset v,
          ENNReal.ofReal ((G.degree u : ℝ)⁻¹ * (G.degree v : ℝ)⁻¹) * 3 :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          gcongr; rw [edist_withGraphMetric, ofGraphMetric_toGraphMetric,
            ofGraphMetric_toGraphMetric]
          exact (ENat.toENNReal_mono (G.edist_le_three_of_adj_of_adj huv
            ((G.mem_neighborFinset u x.val).1 x.property)
                ((G.mem_neighborFinset v y.val).1 y.property))).trans_eq
            (by simp)
    _ = ENNReal.ofReal (∑ _x : G.neighborFinset u, ∑ _y : G.neighborFinset v,
          (G.degree u : ℝ)⁻¹ * (G.degree v : ℝ)⁻¹) * 3 := by
        simp only [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hnn),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn)]
    _ = 3 := by
        have hsum : (∑ _x : G.neighborFinset u, ∑ _y : G.neighborFinset v,
            (G.degree u : ℝ)⁻¹ * (G.degree v : ℝ)⁻¹) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            G.card_neighborFinset_eq_degree, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.2 hu.ne', Nat.cast_ne_zero.2 hv.ne']
        rw [hsum, ENNReal.ofReal_one, one_mul]

/-- Across any edge `G.Adj u v`, `W₁(μ_u, μ_v) ≠ ⊤`. -/
theorem wassersteinEDist_neighborUniformMeasure_ne_top {u v : V} (huv : G.Adj u v) :
    TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure u) (G.neighborUniformMeasure v) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (G.wassersteinEDist_neighborUniformMeasure_le_three huv)

/-! #### Primal transport and Kantorovich–Rubinstein duality on edges -/

private noncomputable def neighborSubPMF {v : V} (hpos : 0 < G.degree v) :
    PMF (G.neighborFinset v) :=
  PMF.ofFintype (fun _ ↦ (G.degree v : ℝ≥0∞)⁻¹) <| by
    simp [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)]

private lemma neighborSubPMF_toReal {v : V} (hpos : 0 < G.degree v) (x : G.neighborFinset v) :
    (G.neighborSubPMF hpos x).toReal = (G.degree v : ℝ)⁻¹ := by simp [neighborSubPMF]

private lemma sum_ofReal_mul_edist_eq_ofReal_cost {u v : V} (huv : G.Adj u v)
    (W : G.neighborFinset u → G.neighborFinset v → ℝ) (hW : ∀ x y, 0 ≤ W x y) :
    (∑ x : G.neighborFinset u, ∑ y : G.neighborFinset v,
      ENNReal.ofReal (W x y) * EDist.edist (toGraphMetric G x.val) (toGraphMetric G y.val)) =
      ENNReal.ofReal (∑ x : G.neighborFinset u, ∑ y : G.neighborFinset v,
        (G.dist x.val y.val : ℝ) * W x y) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (Nat.cast_nonneg _) (hW x y))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW x y))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hr := G.reachable_of_adj_of_adj huv ((G.mem_neighborFinset u x.val).1 x.property)
    ((G.mem_neighborFinset v y.val).1 y.property)
  rw [edist_withGraphMetric, ofGraphMetric_toGraphMetric, ofGraphMetric_toGraphMetric,
    ← hr.coe_dist_eq_edist, ENat.toENNReal_coe, mul_comm (G.dist x.val y.val : ℝ),
    ENNReal.ofReal_mul (hW x y), ENNReal.ofReal_natCast]

private lemma wassersteinEDist_toReal_le_subTransport_cost {u v : V} (huv : G.Adj u v)
    (A : TauCeti.TransportMatrix
      (G.neighborSubPMF (G.degree_pos_of_adj huv))
      (G.neighborSubPMF (G.degree_pos_of_adj huv.symm))) :
    (TauCeti.wassersteinEDist 1 (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal ≤
      A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) := by
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun x : G.neighborFinset u ↦ toGraphMetric G x.val)
    (fun y : G.neighborFinset v ↦ toGraphMetric G y.val)
    (W := fun x y ↦ A.toRealFun (x, y))
    ⟨fun x y ↦ A.toRealFun_nonneg (x, y),
      fun x ↦ by simpa [neighborSubPMF_toReal] using A.sum_toRealFun_row x,
      fun y ↦ by simpa [neighborSubPMF_toReal] using A.sum_toRealFun_col y⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [← G.neighborUniformMeasure_eq_finiteProbMeasure hu,
    ← G.neighborUniformMeasure_eq_finiteProbMeasure hv,
    G.sum_ofReal_mul_edist_eq_ofReal_cost huv _ (fun x y ↦ A.toRealFun_nonneg (x, y)),
    show (∑ x : G.neighborFinset u, ∑ y : G.neighborFinset v,
        (G.dist x.val y.val : ℝ) * A.toRealFun (x, y)) =
            A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) by
      rw [A.cost_def, Fintype.sum_prod_type]] at hle
  have hnn : 0 ≤ A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) := by
    rw [A.cost_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (A.toRealFun_nonneg q)
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private lemma exists_subTransport_cost_eq_wassersteinEDist {u v : V} (huv : G.Adj u v) :
    ∃ A : TauCeti.TransportMatrix
        (G.neighborSubPMF (G.degree_pos_of_adj huv))
        (G.neighborSubPMF (G.degree_pos_of_adj huv.symm)),
      A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) =
        (TauCeti.wassersteinEDist 1
          (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal := by
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    (p := 1) one_ne_zero ENNReal.one_ne_top
    (fun x : G.neighborFinset u ↦ toGraphMetric G x.val)
    (fun y : G.neighborFinset v ↦ toGraphMetric G y.val)
    (G.isWeightVec_neighborUniform hu) (G.isWeightVec_neighborUniform hv)
  let A := TauCeti.TransportMatrix.ofRealFun (μ := G.neighborSubPMF hu) (ν := G.neighborSubPMF hv)
    (f := fun p ↦ W p.1 p.2) ⟨fun p ↦ hW.nonneg p.1 p.2,
      fun x ↦ by simpa [neighborSubPMF_toReal] using hW.sum_snd x,
      fun y ↦ by simpa [neighborSubPMF_toReal] using hW.sum_fst y⟩
  refine ⟨A, ?_⟩
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← G.neighborUniformMeasure_eq_finiteProbMeasure hu,
    ← G.neighborUniformMeasure_eq_finiteProbMeasure hv,
    G.sum_ofReal_mul_edist_eq_ofReal_cost huv W hW.nonneg,
    show (∑ x : G.neighborFinset u, ∑ y : G.neighborFinset v, (G.dist x.val y.val : ℝ) * W x y) =
      A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) by
        rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type]] at hWeq
  have hnn : 0 ≤ A.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) := by
    rw [TauCeti.TransportMatrix.cost_ofRealFun]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW.nonneg q.1 q.2)
  rw [hWeq, ENNReal.toReal_ofReal hnn]

/-- **Weak Kantorovich–Rubinstein duality on edges.** For every `1`-Lipschitz real function `f` on
`G`, the neighbor-average difference across `G.Adj u v` is at most `W₁(μ_u, μ_v).toReal`. -/
theorem avg_sub_avg_le_wassersteinEDist_toReal {u v : V} (huv : G.Adj u v) {f : V → ℝ}
    (hf : ∀ x y, G.Adj x y → |f x - f y| ≤ 1) :
    (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, f x -
      (G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, f y ≤
      (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal := by
  have hlip : LipschitzWith 1 (fun z : WithGraphMetric G ↦ f (ofGraphMetric G z)) :=
    (G.lipschitzWith_one_withGraphMetric_iff).2 (by simpa using hf)
  have hkr := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
    (G.integrable_neighborUniformMeasure u _) (G.integrable_neighborUniformMeasure v _)
  rw [G.integral_neighborUniformMeasure, G.integral_neighborUniformMeasure] at hkr
  simp only [ofGraphMetric_toGraphMetric] at hkr
  exact (ENNReal.ofReal_le_iff_le_toReal
    (G.wassersteinEDist_neighborUniformMeasure_ne_top huv)).1 hkr

/-- **Kantorovich–Rubinstein dual attainment on edges.** Across any edge `G.Adj u v`, some
`1`-Lipschitz `f : V → ℝ` attains `W₁(μ_u, μ_v).toReal`. -/
theorem exists_lipschitz_avg_sub_avg_eq_wassersteinEDist_toReal {u v : V} (huv : G.Adj u v) :
    ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
      (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, f x -
        (G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, f y =
        (TauCeti.wassersteinEDist 1
          (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  let c : G.neighborFinset u × G.neighborFinset v → ℝ := fun p ↦ (G.dist p.1.val p.2.val : ℝ)
  obtain ⟨A, φ, ψ, hAmin, hfeas, heq⟩ :=
    TauCeti.exists_cost_eq_finiteDualValue c (G.neighborSubPMF hu) (G.neighborSubPMF hv)
  obtain ⟨Aopt, hAopt⟩ := G.exists_subTransport_cost_eq_wassersteinEDist huv
  have hcost_eq : A.cost c = (TauCeti.wassersteinEDist 1
      (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal :=
    le_antisymm (hAopt ▸ hAmin Aopt) (G.wassersteinEDist_toReal_le_subTransport_cost huv A)
  have hS : (G.neighborFinset v).Nonempty := ⟨u, (G.mem_neighborFinset v u).2 huv.symm⟩
  let f : V → ℝ := G.graphInfPotential hS u ψ
  have hlip := G.lipschitz_graphInfPotential hS u ψ
  refine ⟨f, hlip, le_antisymm (G.avg_sub_avg_le_wassersteinEDist_toReal huv hlip) ?_⟩
  rw [← hcost_eq, heq, TauCeti.finiteDualValue_def]
  have h1 : (∑ x : G.neighborFinset u, (G.neighborSubPMF hu x).toReal * φ x) ≤
      (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, f x := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (G.neighborFinset u)]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [neighborSubPMF_toReal]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [f]
    rw [G.graphInfPotential_of_reachable hS u ψ
        ((G.mem_neighborFinset u x.val).1 x.property).reachable]
    exact Finset.le_inf' _ _ fun y _ ↦ by linarith [hfeas x y]
  have h2 : (∑ y : G.neighborFinset v, (G.neighborSubPMF hv y).toReal * ψ y) ≤
      -((G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, f y) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_coe_sort (G.neighborFinset v)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [neighborSubPMF_toReal, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [f]
    rw [G.graphInfPotential_of_reachable hS u ψ
      (huv.reachable.trans ((G.mem_neighborFinset v y.val).1 y.property).reachable)]
    have hle := Finset.inf'_le (fun z : G.neighborFinset v ↦ (G.dist y.val z.val : ℝ) - ψ z)
      (Finset.mem_univ y)
    simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hle; linarith
  linarith

/-- **Kantorovich–Rubinstein duality on edges.** -/
theorem wassersteinEDist_neighborUniformMeasure_toReal_eq_sSup_lipschitz {u v : V}
    (huv : G.Adj u v) :
    (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal =
      sSup { r : ℝ | ∃ f : V → ℝ, (∀ x y, G.Adj x y → |f x - f y| ≤ 1) ∧
        r = (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, f x -
          (G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, f y } := by
  obtain ⟨f, hlip, hf⟩ := G.exists_lipschitz_avg_sub_avg_eq_wassersteinEDist_toReal huv
  symm
  refine IsGreatest.csSup_eq ⟨⟨f, hlip, hf.symm⟩, ?_⟩
  rintro r ⟨g, hglip, rfl⟩
  exact G.avg_sub_avg_le_wassersteinEDist_toReal huv hglip

private lemma cost_eq_sub_cost_of_vanish [Fintype V] {u v : V}
    {μ : PMF V} {ν : PMF V} {μ' : PMF (G.neighborFinset u)} {ν' : PMF (G.neighborFinset v)}
    (A : TauCeti.TransportMatrix μ ν) (A' : TauCeti.TransportMatrix μ' ν')
    (hL : ∀ x y, x ∉ G.neighborFinset u → A x y = 0)
    (hR : ∀ x y, y ∉ G.neighborFinset v → A x y = 0)
    (hEq : ∀ (x : G.neighborFinset u) (y : G.neighborFinset v), A x.val y.val = A' x y) :
    A.cost (fun p ↦ (G.dist p.1 p.2 : ℝ)) = A'.cost (fun p ↦ (G.dist p.1.val p.2.val : ℝ)) := by
  rw [TauCeti.TransportMatrix.cost_def, TauCeti.TransportMatrix.cost_def,
    Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)) (fun x _ hx ↦
      Finset.sum_eq_zero fun y _ ↦ by simp [TauCeti.TransportMatrix.toRealFun_apply, hL x y hx]),
    ← Finset.sum_coe_sort (G.neighborFinset u)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v)) (fun y _ hy ↦ by
      simp [TauCeti.TransportMatrix.toRealFun_apply, hR x.val y hy]),
    ← Finset.sum_coe_sort (G.neighborFinset v)]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [TauCeti.TransportMatrix.toRealFun_apply, hEq x y]

/-- **Finite primal transport characterization on edges.** On a finite graph, `W₁(μ_u, μ_v).toReal`
equals the infimum of `TauCeti.TransportMatrix.cost` over transportation matrices between
`neighborUniformPMF u` and `neighborUniformPMF v` with cost `(G.dist x y : ℝ)`. -/
theorem wassersteinEDist_neighborUniformMeasure_toReal_eq_sInf_transportMatrix [Fintype V]
    {u v : V} (huv : G.Adj u v) :
    (TauCeti.wassersteinEDist 1
        (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal =
      sInf { r : ℝ | ∃ A : TauCeti.TransportMatrix
          (G.neighborUniformPMF u (G.degree_pos_of_adj huv))
          (G.neighborUniformPMF v (G.degree_pos_of_adj huv.symm)),
        A.cost (fun p ↦ (G.dist p.1 p.2 : ℝ)) = r } := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  obtain ⟨Asub, hAsub⟩ := G.exists_subTransport_cost_eq_wassersteinEDist huv
  let mat : V → V → ℝ≥0∞ := fun x y ↦
    if hx : x ∈ G.neighborFinset u then
      if hy : y ∈ G.neighborFinset v then Asub ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else 0
  have hmat_pos : ∀ (x : G.neighborFinset u) (y : G.neighborFinset v), mat x.val y.val = Asub x y :=
    fun x y ↦ by dsimp only [mat]; rw [dite_eq_left x.property, dite_eq_left y.property]
  have hmat_zL : ∀ x y, x ∉ G.neighborFinset u → mat x y = 0 := fun x y hx ↦ by
    dsimp only [mat]; rw [dite_eq_right hx]
  have hmat_zR : ∀ x y, y ∉ G.neighborFinset v → mat x y = 0 := fun x y hy ↦ by
    dsimp only [mat]; by_cases hx : x ∈ G.neighborFinset u <;> simp [hx, hy]
  let Afull : TauCeti.TransportMatrix (G.neighborUniformPMF u hu) (G.neighborUniformPMF v hv) :=
    { matrix := mat
      row_sum x := by
        rw [G.neighborUniformPMF_apply_eq_ite]
        by_cases hx : x ∈ G.neighborFinset u
        · rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))
              (fun y _ hy ↦ hmat_zR x y hy), ← Finset.sum_coe_sort (G.neighborFinset v),
            Finset.sum_congr rfl (fun y _ ↦ hmat_pos ⟨x, hx⟩ y), Asub.row_sum,
            ite_eq_left ((G.mem_neighborFinset u x).1 hx)]; rfl
        · rw [ite_eq_right (fun h ↦ hx ((G.mem_neighborFinset u x).2 h))]
          exact Finset.sum_eq_zero fun y _ ↦ hmat_zL x y hx
      col_sum y := by
        rw [G.neighborUniformPMF_apply_eq_ite]
        by_cases hy : y ∈ G.neighborFinset v
        · rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u))
              (fun x _ hx ↦ hmat_zL x y hx), ← Finset.sum_coe_sort (G.neighborFinset u),
            Finset.sum_congr rfl (fun x _ ↦ hmat_pos x ⟨y, hy⟩), Asub.col_sum,
            ite_eq_left ((G.mem_neighborFinset v y).1 hy)]; rfl
        · rw [ite_eq_right (fun h ↦ hy ((G.mem_neighborFinset v y).2 h))]
          exact Finset.sum_eq_zero fun x _ ↦ hmat_zR x y hy }
  symm
  refine IsLeast.csInf_eq
    ⟨⟨Afull, (G.cost_eq_sub_cost_of_vanish Afull Asub hmat_zL hmat_zR hmat_pos).trans hAsub⟩, ?_⟩
  rintro r ⟨B, rfl⟩
  have hBzL : ∀ x y, x ∉ G.neighborFinset u → B x y = 0 := fun x y hx ↦ by
    have hle := B.apply_le_row x y
    rw [G.neighborUniformPMF_apply_eq_ite,
      ite_eq_right (fun h ↦ hx ((G.mem_neighborFinset u x).2 h))] at hle
    exact le_antisymm hle zero_le
  have hBzR : ∀ x y, y ∉ G.neighborFinset v → B x y = 0 := fun x y hy ↦ by
    have hle := B.apply_le_col x y
    rw [G.neighborUniformPMF_apply_eq_ite,
      ite_eq_right (fun h ↦ hy ((G.mem_neighborFinset v y).2 h))] at hle
    exact le_antisymm hle zero_le
  let Bsub : TauCeti.TransportMatrix (G.neighborSubPMF hu) (G.neighborSubPMF hv) :=
    { matrix x y := B x.val y.val
      row_sum x := by
        rw [show (∑ y : G.neighborFinset v, B x.val y.val) = ∑ y : V, B x.val y by
            rw [Finset.sum_coe_sort (G.neighborFinset v) (fun y ↦ B x.val y)]
            exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hBzR x.val y hy,
          B.row_sum, G.neighborUniformPMF_apply_eq_ite]
        simp [(G.mem_neighborFinset u x.val).1 x.property, neighborSubPMF]
      col_sum y := by
        rw [show (∑ x : G.neighborFinset u, B x.val y.val) = ∑ x : V, B x y.val by
            rw [Finset.sum_coe_sort (G.neighborFinset u) (fun x ↦ B x y.val)]
            exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ hBzL x y.val hx,
          B.col_sum, G.neighborUniformPMF_apply_eq_ite]
        simp [(G.mem_neighborFinset v y.val).1 y.property, neighborSubPMF] }
  rw [G.cost_eq_sub_cost_of_vanish B Bsub hBzL hBzR (fun _ _ ↦ rfl)]
  exact G.wassersteinEDist_toReal_le_subTransport_cost huv Bsub

/-- **Jost–Liu degree lower bound.** For every edge `G.Adj u v`,
`-2 * max 0 (1 - (deg u)⁻¹ - (deg v)⁻¹) ≤ κ(u, v)`. -/
theorem jostLiu_lower_bound {u v : V} (huv : G.Adj u v) :
    -2 * max 0 (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) ≤ G.ollivierRicci u v := by
  classical
  rw [G.ollivierRicci_of_adj huv]
  obtain ⟨f, hlip, hf⟩ := G.exists_lipschitz_avg_sub_avg_eq_wassersteinEDist_toReal huv
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  have hvR : (0 : ℝ) < G.degree v := Nat.cast_pos.2 hv
  have hvu : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 huv
  have huv' : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 huv.symm
  set t : ℝ := f u - f v
  have ht_bounds : -1 ≤ t ∧ t ≤ 1 := abs_le.1 (hlip u v huv)
  have hcardE : ∀ {a b : V} (hab : G.Adj a b),
      (((G.neighborFinset a).erase b).card : ℝ) = (G.degree a : ℝ) - 1 := fun {a b} hab ↦ by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a b).2 hab),
      G.card_neighborFinset_eq_degree, Nat.cast_sub (G.degree_pos_of_adj hab), Nat.cast_one]
  have hsu : (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, (f x - f v) ≤
      (1 - (G.degree u : ℝ)⁻¹) * (1 + t) := by
    rw [← Finset.add_sum_erase _ _ hvu, sub_self, zero_add]
    have hterm : ∑ x ∈ (G.neighborFinset u).erase v, (f x - f v) ≤
        ((G.degree u : ℝ) - 1) * (1 + t) := by
      calc ∑ x ∈ (G.neighborFinset u).erase v, (f x - f v)
          ≤ ∑ _x ∈ (G.neighborFinset u).erase v, (1 + t) :=
            Finset.sum_le_sum fun x hx ↦ by linarith [(abs_le.1 (hlip x u
              ((G.mem_neighborFinset u x).1 (Finset.mem_of_mem_erase hx)).symm)).2]
        _ = ((G.degree u : ℝ) - 1) * (1 + t) := by rw [Finset.sum_const, nsmul_eq_mul, hcardE huv]
    calc (G.degree u : ℝ)⁻¹ * ∑ x ∈ (G.neighborFinset u).erase v, (f x - f v)
        ≤ (G.degree u : ℝ)⁻¹ * (((G.degree u : ℝ) - 1) * (1 + t)) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (1 - (G.degree u : ℝ)⁻¹) * (1 + t) := by field_simp [huR.ne']
  have hsv : (G.degree v : ℝ)⁻¹ * t - (1 - (G.degree v : ℝ)⁻¹) ≤
      (G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, (f y - f v) := by
    rw [← Finset.add_sum_erase _ _ huv']
    have hterm : -((G.degree v : ℝ) - 1) ≤ ∑ y ∈ (G.neighborFinset v).erase u, (f y - f v) := by
      calc -((G.degree v : ℝ) - 1) = ∑ _y ∈ (G.neighborFinset v).erase u, (-1 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardE huv.symm]; ring
        _ ≤ ∑ y ∈ (G.neighborFinset v).erase u, (f y - f v) :=
            Finset.sum_le_sum fun y hy ↦ by linarith [(abs_le.1 (hlip y v
              ((G.mem_neighborFinset v y).1 (Finset.mem_of_mem_erase hy)).symm)).1]
    calc (G.degree v : ℝ)⁻¹ * t - (1 - (G.degree v : ℝ)⁻¹)
        = (G.degree v : ℝ)⁻¹ * (t + -((G.degree v : ℝ) - 1)) := by field_simp [hvR.ne']; ring
      _ ≤ (G.degree v : ℝ)⁻¹ * ((f u - f v) + ∑ y ∈ (G.neighborFinset v).erase u, (f y - f v)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hshift : ∀ w : V, 0 < G.degree w →
      (G.degree w : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset w, (f x - f v) =
        (G.degree w : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset w, f x - f v := fun w hw ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hw.ne'), one_mul]
  have hWle : (TauCeti.wassersteinEDist 1
      (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal ≤
      1 + (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) * (1 + t) := by
    rw [← hf]; linarith [hshift u hu, hshift v hv]
  rcases le_total 0 (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h, mul_zero]; nlinarith

/-- Every edge has Ollivier–Ricci curvature at least `-2`. -/
theorem neg_two_le_ollivierRicci_of_adj {u v : V} (huv : G.Adj u v) :
    -2 ≤ G.ollivierRicci u v := by
  have hu : (0 : ℝ) ≤ (G.degree u : ℝ)⁻¹ := by positivity
  have hv : (0 : ℝ) ≤ (G.degree v : ℝ)⁻¹ := by positivity
  linarith [G.jostLiu_lower_bound huv,
    max_le zero_le_one (show 1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹ ≤ 1 by linarith)]

/-- Every edge has Ollivier–Ricci curvature at most `1`. -/
theorem ollivierRicci_le_one_of_adj {u v : V} (huv : G.Adj u v) :
    G.ollivierRicci u v ≤ 1 := by
  rw [G.ollivierRicci_of_adj huv]
  linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1
    (G.neighborUniformMeasure u) (G.neighborUniformMeasure v))]

end OllivierRicci

/-! ### 4. Exact Evaluations on Canonical Graph Families -/

section CanonicalFamilies

variable {V : Type*}

/-- In the complete graph `⊤`, the neighbor finset of `w` is `Finset.univ.erase w`. -/
theorem top_neighborFinset_eq_erase [Fintype V] [DecidableEq V]
    [(⊤ : SimpleGraph V).LocallyFinite] (w : V) :
    (⊤ : SimpleGraph V).neighborFinset w = Finset.univ.erase w := by
  ext x; simp [SimpleGraph.mem_neighborFinset, ne_comm]

/-- In the complete graph `⊤` on a nonempty finite type, every vertex has degree `|V| - 1`. -/
theorem top_degree_real [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    (hcard : 1 ≤ Fintype.card V) (w : V) :
    ((⊤ : SimpleGraph V).degree w : ℝ) = (Fintype.card V : ℝ) - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, top_neighborFinset_eq_erase,
    Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ,
    Nat.cast_sub hcard, Nat.cast_one]

private lemma not_adj_and_adj_of_isAcyclic {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
  have hc : (Walk.cons huv (Walk.cons hvw (Walk.cons huw.symm Walk.nil))).IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp, by simp [hvw.ne, huw.ne.symm, huv.ne.symm]⟩
    rw [Walk.isTrail_def]; simp [huv.ne, hvw.ne, huw.ne, huv.ne.symm, huw.ne.symm]
  exact hacyc _ hc

/-- Bridge potential witnessing sharp lower curvature bounds on an edge of an acyclic graph. -/
theorem exists_bridge_potential_of_isAcyclic {G : SimpleGraph V} [G.LocallyFinite]
    (hacyc : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f u - f v = 1 ∧
      (G.degree u : ℝ)⁻¹ * ∑ x ∈ G.neighborFinset u, f x -
        (G.degree v : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset v, f y =
        1 + 2 * (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) := by
  classical
  have hu := G.degree_pos_of_adj huv
  have hv := G.degree_pos_of_adj huv.symm
  have huR : (0 : ℝ) < G.degree u := Nat.cast_pos.2 hu
  have hvR : (0 : ℝ) < G.degree v := Nat.cast_pos.2 hv
  let H : SimpleGraph V := G.deleteEdges {s(u, v)}
  let f : V → ℝ := fun w ↦
    if H.Reachable u w then (if w = u then 1 else 2)
    else if H.Reachable v w then (if w = v then 0 else -1)
    else 0
  have hnot_uv : ¬ H.Reachable u v :=
    isBridge_iff.1 ((isAcyclic_iff_forall_adj_isBridge.1 hacyc) huv)
  refine ⟨f, ?_, by simp [f, hnot_uv], ?_⟩
  · intro a b hab
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f, hnot_uv]
    · have habH : H.Adj a b := SimpleGraph.deleteEdges_adj.2 ⟨hab, by simpa using he⟩
      have hreqU : H.Reachable u a ↔ H.Reachable u b :=
        ⟨fun h ↦ h.trans habH.reachable, fun h ↦ h.trans habH.symm.reachable⟩
      have hreqV : H.Reachable v a ↔ H.Reachable v b :=
        ⟨fun h ↦ h.trans habH.reachable, fun h ↦ h.trans habH.symm.reachable⟩
      by_cases hua : H.Reachable u a
      · simp only [f, hua, hreqU.1 hua, ite_true]; split_ifs <;> norm_num
      · have hub : ¬ H.Reachable u b := fun h ↦ hua (hreqU.2 h)
        by_cases hva : H.Reachable v a
        · simp only [f, hua, hub, hva, hreqV.1 hva, ite_false, ite_true]; split_ifs <;> norm_num
        · simp [f, hua, hub, hva, show ¬ H.Reachable v b from fun h ↦ hva (hreqV.2 h)]
  · have hsum_ite : ∀ {a b : V} (hab : G.Adj a b) (c₁ c₂ : ℝ)
        (_ : ∀ x ∈ G.neighborFinset a, f x = if x = b then c₁ else c₂),
        ∑ x ∈ G.neighborFinset a, f x = c₁ + ((G.degree a : ℝ) - 1) * c₂ :=
      fun {a b} hab c₁ c₂ ht ↦ by
        have hm : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).2 hab
        rw [Finset.sum_congr rfl ht, ← Finset.add_sum_erase _ _ hm, ite_eq_left rfl,
          Finset.sum_congr rfl (fun _ hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)),
          Finset.sum_const, Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree,
          nsmul_eq_mul, Nat.cast_sub (G.degree_pos_of_adj hab), Nat.cast_one]
    have hf_u := hsum_ite huv 0 2 fun x hx ↦ by
      by_cases hxv : x = v
      · subst hxv; simp [f, hnot_uv]
      · have hux := (G.mem_neighborFinset u x).1 hx
        have huxH : H.Adj u x := SimpleGraph.deleteEdges_adj.2 ⟨hux, fun hm ↦ by
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hm) with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hxv h2
          · exact huv.ne h1⟩
        simp [f, huxH.reachable, hux.ne.symm, hxv]
    have hf_v := hsum_ite huv.symm 1 (-1) fun y hy ↦ by
      by_cases hyu : y = u
      · subst hyu; simp [f]
      · have hvy := (G.mem_neighborFinset v y).1 hy
        have hvyH : H.Adj v y := SimpleGraph.deleteEdges_adj.2 ⟨hvy, fun hm ↦ by
          rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hm) with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact huv.ne.symm h1
          · exact hyu h2⟩
        have hnot_uy : ¬ H.Reachable u y := fun h ↦ hnot_uv (h.trans hvyH.symm.reachable)
        simp [f, hnot_uy, hvyH.reachable, hvy.ne.symm, hyu]
    rw [hf_u, hf_v]; field_simp [huR.ne', hvR.ne']; ring

/-- **Exact Ollivier–Ricci curvature on acyclic graphs (trees and forests).** For every edge
`G.Adj u v`, `κ(u, v) = -2 * max 0 (1 - (deg u)⁻¹ - (deg v)⁻¹)`. -/
theorem ollivierRicci_of_isAcyclic {G : SimpleGraph V} [G.LocallyFinite]
    (hacyc : G.IsAcyclic) {u v : V} (huv : G.Adj u v) :
    G.ollivierRicci u v = -2 * max 0 (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) := by
  refine le_antisymm ?_ (G.jostLiu_lower_bound huv)
  rw [G.ollivierRicci_of_adj huv]
  have hW_ge_one : 1 ≤ (TauCeti.wassersteinEDist 1
      (G.neighborUniformMeasure u) (G.neighborUniformMeasure v)).toReal := by
    obtain ⟨A, hA⟩ := G.exists_subTransport_cost_eq_wassersteinEDist huv
    rw [← hA, A.cost_def]
    calc (1 : ℝ) = ∑ q : G.neighborFinset u × G.neighborFinset v, 1 * A.toRealFun q := by
          simp only [one_mul]; exact A.sum_toRealFun.symm
      _ ≤ ∑ q : G.neighborFinset u × G.neighborFinset v,
          (G.dist q.1.val q.2.val : ℝ) * A.toRealFun q :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (by
          have hne : q.1.val ≠ q.2.val := fun h ↦ not_adj_and_adj_of_isAcyclic hacyc huv
            ((G.mem_neighborFinset u q.1.val).1 q.1.property) (h ▸
                (G.mem_neighborFinset v q.2.val).1 q.2.property)
          exact_mod_cast (G.reachable_of_adj_of_adj huv
              ((G.mem_neighborFinset u q.1.val).1 q.1.property)
            ((G.mem_neighborFinset v q.2.val).1 q.2.property)).pos_dist_of_ne hne)
                (A.toRealFun_nonneg q)
  obtain ⟨f, hlip, _, hval⟩ := exists_bridge_potential_of_isAcyclic hacyc huv
  have hW_ge_two := hval ▸ G.avg_sub_avg_le_wassersteinEDist_toReal huv hlip
  rcases le_total 0 (1 - (G.degree u : ℝ)⁻¹ - (G.degree v : ℝ)⁻¹) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, mul_zero]; linarith

/-- **Exact Ollivier–Ricci curvature on complete graphs.** On `⊤ : SimpleGraph V` with
`2 ≤ Fintype.card V`, every pair of distinct vertices `u ≠ v` has
`κ(u, v) = (|V| - 2) / (|V| - 1)`. -/
theorem ollivierRicci_top [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) :
    (⊤ : SimpleGraph V).ollivierRicci u v =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
  classical
  have huv : (⊤ : SimpleGraph V).Adj u v := hne
  rw [(⊤ : SimpleGraph V).ollivierRicci_of_adj huv]
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hdiff : ∀ f : V → ℝ,
      ((⊤ : SimpleGraph V).degree u : ℝ)⁻¹ * ∑ x ∈ (⊤ : SimpleGraph V).neighborFinset u, f x -
        ((⊤ : SimpleGraph V).degree v : ℝ)⁻¹ * ∑ y ∈ (⊤ : SimpleGraph V).neighborFinset v, f y =
        ((Fintype.card V : ℝ) - 1)⁻¹ * (f v - f u) := fun f ↦ by
    rw [top_degree_real (by omega) u, top_degree_real (by omega) v,
      top_neighborFinset_eq_erase u, top_neighborFinset_eq_erase v, ← mul_sub]
    congr 1
    linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u),
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
  have hW_ge : ((Fintype.card V : ℝ) - 1)⁻¹ ≤ (TauCeti.wassersteinEDist 1
      ((⊤ : SimpleGraph V).neighborUniformMeasure u)
      ((⊤ : SimpleGraph V).neighborUniformMeasure v)).toReal := by
    let f : V → ℝ := fun w ↦ if w = v then 1 else 0
    have hle := (⊤ : SimpleGraph V).avg_sub_avg_le_wassersteinEDist_toReal huv
      (f := f) fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
    rw [hdiff f] at hle; simpa [f, hne] using hle
  have hW_le : (TauCeti.wassersteinEDist 1
      ((⊤ : SimpleGraph V).neighborUniformMeasure u)
      ((⊤ : SimpleGraph V).neighborUniformMeasure v)).toReal ≤ ((Fintype.card V : ℝ) - 1)⁻¹ := by
    obtain ⟨f, hlip, hf⟩ :=
      (⊤ : SimpleGraph V).exists_lipschitz_avg_sub_avg_eq_wassersteinEDist_toReal huv
    rw [← hf, hdiff f]
    exact (mul_le_mul_of_nonneg_left (abs_le.1 (hlip v u huv.symm)).2 (by positivity)).trans_eq
      (mul_one _)
  rw [le_antisymm hW_le hW_ge]; field_simp [hn1.ne']; ring

end CanonicalFamilies

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Positive Ollivier–Ricci curvature witness on `Fin 3` (`K₃`): `κ(0, 1) = 1 / 2 > 0`. -/
theorem exists_pos_ollivierRicci_finThree :
    ∃ (G : SimpleGraph (Fin 3)) (_ : G.LocallyFinite) (u v : Fin 3),
      G.Adj u v ∧ 0 < G.ollivierRicci u v := by
  refine ⟨⊤, inferInstance, 0, 1, by decide, ?_⟩
  rw [ollivierRicci_top (by simp) (by decide)]; norm_num

/-- Zero Ollivier–Ricci curvature witness on `Fin 3` (path `P₃` with edges `0–1–2`):
`κ(0, 1) = 0`. -/
theorem exists_zero_ollivierRicci_finThree :
    ∃ (G : SimpleGraph (Fin 3)) (_ : G.LocallyFinite) (u v : Fin 3),
      G.Adj u v ∧ G.ollivierRicci u v = 0 := by
  let P3 : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)
  have hacyc : P3.IsAcyclic := fun v p hp ↦ by
    have hlen : p.length = 3 := by
      have := hp.three_le_length; have h2 : p.support.tail.length ≤ 3 := by
        simpa using hp.support_nodup.length_le_card
      have : p.support.tail.length = p.length := by simp
      omega
    have h1 := p.adj_getVert_succ (by omega : 0 < p.length)
    have h2 := p.adj_getVert_succ (by omega : 1 < p.length)
    have h3 := p.adj_getVert_succ (by omega : 2 < p.length)
    rw [Walk.getVert_zero] at h1
    rw [show p.getVert 3 = v by simpa [hlen] using Walk.getVert_length p] at h3
    have hno3 : ∀ x y z : Fin 3, P3.Adj x y → P3.Adj y z → P3.Adj z x → False := fun x y z ↦ by
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [P3, SimpleGraph.fromRel]
    exact hno3 v (p.getVert 1) (p.getVert 2) h1 h2 h3
  have h01 : P3.Adj 0 1 := by simp [P3, SimpleGraph.fromRel]
  have hd0 : P3.degree 0 = 1 := by
    rw [← P3.card_neighborFinset_eq_degree, show P3.neighborFinset 0 = {1} by
      ext x; rw [SimpleGraph.mem_neighborFinset]; fin_cases x <;> simp [P3, SimpleGraph.fromRel]]
    simp
  refine ⟨P3, inferInstance, 0, 1, h01, ?_⟩
  rw [ollivierRicci_of_isAcyclic hacyc h01, hd0, Nat.cast_one]
  have hle : 1 - (1 : ℝ)⁻¹ - (P3.degree 1 : ℝ)⁻¹ ≤ 0 := by
    have : (0 : ℝ) ≤ (P3.degree 1 : ℝ)⁻¹ := by positivity
    linarith [inv_one (G := ℝ)]
  rw [max_eq_left hle, mul_zero]

/-- Positive Ollivier–Ricci curvature witness on `Fin 4` (`K₄`): `κ(0, 1) = 2 / 3`. -/
theorem ollivierRicci_top_finFour :
    (⊤ : SimpleGraph (Fin 4)).ollivierRicci 0 1 = 2 / 3 := by
  rw [ollivierRicci_top (by simp) (by decide)]; norm_num

/-- Negative Ollivier–Ricci curvature witness on `Fin 5` (tree with `deg 0 = 2, deg 1 = 3`, the
minimum vertex count admitting negative Ollivier–Ricci curvature): `κ(0, 1) = -1 / 3 < 0`. -/
theorem exists_neg_ollivierRicci_finFive :
    ∃ (G : SimpleGraph (Fin 5)) (_ : G.LocallyFinite) (u v : Fin 5),
      G.Adj u v ∧ G.ollivierRicci u v < 0 := by
  let T : SimpleGraph (Fin 5) :=
    SimpleGraph.fromRel fun a b : Fin 5 ↦
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 4)
  have hdeg_eq : ∀ (v : Fin 5) (s : Finset (Fin 5)),
      (∀ x : Fin 5, T.Adj v x ↔ x ∈ s) → T.degree v = s.card := fun v s hs ↦ by
    rw [← T.card_neighborFinset_eq_degree, show T.neighborFinset v = s by
      ext x; rw [SimpleGraph.mem_neighborFinset, hs]]
  have hdeg_le : ∀ w : Fin 5, w ≠ 0 → w ≠ 1 → T.degree w = 1 := fun w h0 h1 ↦ by
    fin_cases w
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact hdeg_eq 2 {0} fun x ↦ by fin_cases x <;> simp [T, SimpleGraph.fromRel]
    · exact hdeg_eq 3 {1} fun x ↦ by fin_cases x <;> simp [T, SimpleGraph.fromRel]
    · exact hdeg_eq 4 {1} fun x ↦ by fin_cases x <;> simp [T, SimpleGraph.fromRel]
  have hacyc : T.IsAcyclic := fun _ p hp ↦ by
    have hnot_deg1 : ∀ w ∈ p.support, 2 ≤ T.degree w := fun w hw ↦ by
      let r := p.rotate w hw; have hr : r.IsCycle := hp.rotate hw
      have h1 := r.adj_getVert_succ (by have := hr.three_le_length; omega : 0 < r.length)
      have h2 := r.adj_getVert_succ (by have := hr.three_le_length; omega : r.length - 1 < r.length)
      rw [Walk.getVert_zero] at h1
      rw [show r.length - 1 + 1 = r.length by have := hr.three_le_length; omega,
        Walk.getVert_length] at h2
      have hne : r.getVert 1 ≠ r.getVert (r.length - 1) := fun heq ↦ by
        have hlt := hr.three_le_length
        have := hr.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ heq; omega
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.2 ⟨r.getVert 1, (T.mem_neighborFinset _ _).2 h1,
        r.getVert (r.length - 1), (T.mem_neighborFinset _ _).2 h2.symm, hne⟩
    have hsub : p.support.tail.toFinset ⊆ ({0, 1} : Finset (Fin 5)) := fun w hw ↦ by
      have h01 : w = 0 ∨ w = 1 := by
        by_contra h; push Not at h
        have := hnot_deg1 w (List.mem_of_mem_tail (List.mem_toFinset.1 hw))
        have := hdeg_le w h.1 h.2; omega
      rcases h01 with rfl | rfl <;> simp
    have hcard := (Finset.card_le_card hsub).trans (by decide : ({0, 1} : Finset (Fin 5)).card ≤ 2)
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel] at hcard
    have := hp.three_le_length; omega
  have h01 : T.Adj 0 1 := by simp [T, SimpleGraph.fromRel]
  have hd0 : T.degree 0 = 2 := hdeg_eq 0 {1, 2} fun x ↦ by
    fin_cases x <;> simp [T, SimpleGraph.fromRel]
  have hd1 : T.degree 1 = 3 := hdeg_eq 1 {0, 3, 4} fun x ↦ by
    fin_cases x <;> simp [T, SimpleGraph.fromRel]
  refine ⟨T, inferInstance, 0, 1, h01, ?_⟩
  rw [ollivierRicci_of_isAcyclic hacyc h01, hd0, hd1]; norm_num

end Witnesses

end SimpleGraph
