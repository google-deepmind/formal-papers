module

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Kernel.PMF

/-!
# Ollivier–Ricci Curvature for Finite-State Markov Chains on Simple Graphs

This module develops Ollivier–Ricci curvature for Markov transition kernels `P : Kernel V V`
evaluated against the shortest-path metric of an underlying simple graph `G : SimpleGraph V`.

Given a Markov kernel `P` on `V`, pushing `P x` forward along `SimpleGraph.toGraphMetric G`
produces the one-step graph law `stepGraphMeasure G P x` on `SimpleGraph.WithGraphMetric G`.
Measuring transport between `stepGraphMeasure G P x` and `stepGraphMeasure G P y` via
`TauCeti.wassersteinEDist 1` yields the extended `1`-Wasserstein graph distance
`wassersteinGraphEDist G P x y`, the pairwise curvature `pairOllivierRicci G P x y`, and the
global curvature `ollivierRicci G P : WithTop ℝ`.

## Main declarations

- `ProbabilityTheory.Kernel.stepGraphMeasure`, `ProbabilityTheory.Kernel.stepGraphMeasure_def`,
  `ProbabilityTheory.Kernel.stepGraphMeasure_apply`,
  `ProbabilityTheory.Kernel.instIsProbabilityMeasureStepGraphMeasure`: one-step transition laws on
  `SimpleGraph.WithGraphMetric G`.
- `ProbabilityTheory.Kernel.wassersteinGraphEDist`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_def`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_self`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_comm`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_triangle`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_ne_top_of_reachable`: `1`-Wasserstein graph
  distance between one-step transition laws and its metric and finiteness properties.
- `ProbabilityTheory.Kernel.pairOllivierRicci`, `ProbabilityTheory.Kernel.pairOllivierRicci_def`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_comm`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_of_adj`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_le_one`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_ge_iff`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_ge_iff_wassersteinGraphEDist_le`,
  `ProbabilityTheory.Kernel.ollivierRicci`, `ProbabilityTheory.Kernel.ollivierRicci_def`,
  `ProbabilityTheory.Kernel.ollivierRicci_eq_top_of_forall_not_adj`,
  `ProbabilityTheory.Kernel.ollivierRicci_le_pairOllivierRicci`,
  `ProbabilityTheory.Kernel.ollivierRicci_le_pairOllivierRicci_of_adj`,
  `ProbabilityTheory.Kernel.coe_le_ollivierRicci_iff`,
  `ProbabilityTheory.Kernel.coe_le_ollivierRicci_iff_forall_wasserstein`,
  `ProbabilityTheory.Kernel.coe_le_ollivierRicci_iff_forall_wassersteinGraphEDist`,
  `ProbabilityTheory.Kernel.coe_le_ollivierRicci_iff_forall_adj`,
  `ProbabilityTheory.Kernel.ollivierRicci_eq_sInf_adj`,
  `ProbabilityTheory.Kernel.isGreatest_setOf_forall_wasserstein_of_adj`: pairwise and global
  Ollivier–Ricci curvature, Lipschitz contraction characterizations, `⊤` collapse on edgeless
  graphs, reduction to adjacent pairs, and greatest-element attainment.
- `ProbabilityTheory.Kernel.wassersteinGraphEDist_le_lintegral_of_isCoupling`,
  `ProbabilityTheory.Kernel.wassersteinGraphEDist_toReal_le_of_weight`,
  `ProbabilityTheory.Kernel.le_pairOllivierRicci_of_adj_of_weight`,
  `ProbabilityTheory.Kernel.le_sum_mul_dist_of_isCoupling`,
  `ProbabilityTheory.Kernel.exists_isCoupling_wassersteinGraphEDist_eq`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_le_of_adj_of_forall_isCoupling`: primal coupling
  upper bounds, discrete coupling attainment, and coupling lower bounds on pairwise curvature.
- `ProbabilityTheory.Kernel.stepGraphMeasure_srwKernel`,
  `ProbabilityTheory.Kernel.pairOllivierRicci_srwKernel`,
  `ProbabilityTheory.Kernel.exists_pos_ollivierRicci_finThree`,
  `ProbabilityTheory.Kernel.doubleStar6`,
  `ProbabilityTheory.Kernel.doubleStar6_degree_pos`,
  `ProbabilityTheory.Kernel.exists_neg_ollivierRicci_finSix`: simple random walk bridge and
  nontrivial positive (`κ = 1 / 2`) and negative (`κ ≤ -2 / 3`) curvature examples.

## References

* Isabel Detherage, *Curvature of basis exchange walks*, arXiv:2509.18510 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory.Kernel

private instance instCountableWithGraphMetric {V : Type*} [Countable V] (G : SimpleGraph V) :
    Countable (SimpleGraph.WithGraphMetric G) :=
  (SimpleGraph.ofGraphMetric G).injective.countable

/-! ### 1. One-Step Graph Laws and 1-Wasserstein Graph Distance -/

section StepGraphMeasure

variable {V : Type*} [MeasurableSpace V]

/-- The one-step transition measure of a kernel `P` from state `x`, pushed forward to
`SimpleGraph.WithGraphMetric G`. -/
noncomputable def stepGraphMeasure (G : SimpleGraph V) (P : Kernel V V) (x : V) :
    Measure (SimpleGraph.WithGraphMetric G) :=
  (P x).map (SimpleGraph.toGraphMetric G)

/-- Definitional equation for `ProbabilityTheory.Kernel.stepGraphMeasure`. -/
theorem stepGraphMeasure_def (G : SimpleGraph V) (P : Kernel V V) (x : V) :
    stepGraphMeasure G P x = (P x).map (SimpleGraph.toGraphMetric G) := by
  rfl

/-- Set evaluation of `ProbabilityTheory.Kernel.stepGraphMeasure`. -/
@[simp, grind =]
theorem stepGraphMeasure_apply [Countable V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) (x : V) (s : Set (SimpleGraph.WithGraphMetric G)) :
    stepGraphMeasure G P x s = P x (SimpleGraph.toGraphMetric G ⁻¹' s) :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

/-- Singleton evaluation of `ProbabilityTheory.Kernel.stepGraphMeasure`. -/
theorem stepGraphMeasure_singleton [Countable V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) (x : V) (y : SimpleGraph.WithGraphMetric G) :
    stepGraphMeasure G P x {y} = P x {SimpleGraph.ofGraphMetric G y} := by
  rw [stepGraphMeasure_apply]
  congr 1

/-- For a Markov kernel `P` on a countable space with measurable singletons,
`stepGraphMeasure G P x` is a probability measure. -/
instance instIsProbabilityMeasureStepGraphMeasure [Countable V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P] (x : V) :
    IsProbabilityMeasure (stepGraphMeasure G P x) :=
  ⟨by simp⟩

/-- The `1`-Wasserstein extended distance between the one-step transition laws of `P` at `x` and
`y` with respect to the shortest-path metric on `G`. -/
noncomputable def wassersteinGraphEDist (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    ℝ≥0∞ :=
  TauCeti.wassersteinEDist 1 (stepGraphMeasure G P x) (stepGraphMeasure G P y)

/-- Definitional equation for `ProbabilityTheory.Kernel.wassersteinGraphEDist`. -/
theorem wassersteinGraphEDist_def (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    wassersteinGraphEDist G P x y =
      TauCeti.wassersteinEDist 1 (stepGraphMeasure G P x) (stepGraphMeasure G P y) := by
  rfl

/-- The `1`-Wasserstein graph distance from a state to itself vanishes. -/
@[simp, grind =]
theorem wassersteinGraphEDist_self [Countable V] (G : SimpleGraph V) (P : Kernel V V) (x : V) :
    wassersteinGraphEDist G P x x = 0 :=
  TauCeti.wassersteinEDist_self_of_measurable_edist (measurable_of_countable _) 1
    (stepGraphMeasure G P x)

/-- Symmetry of `ProbabilityTheory.Kernel.wassersteinGraphEDist`. -/
theorem wassersteinGraphEDist_comm [Countable V] (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    wassersteinGraphEDist G P x y = wassersteinGraphEDist G P y x :=
  TauCeti.wassersteinEDist_comm (measurable_of_countable _) 1
    (stepGraphMeasure G P x) (stepGraphMeasure G P y)

/-- Triangle inequality for `ProbabilityTheory.Kernel.wassersteinGraphEDist`. -/
theorem wassersteinGraphEDist_triangle [Countable V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P] (x y z : V) :
    wassersteinGraphEDist G P x z ≤
      wassersteinGraphEDist G P x y + wassersteinGraphEDist G P y z :=
  TauCeti.wassersteinEDist_triangle (measurable_of_countable _) le_rfl
    (stepGraphMeasure G P x) (stepGraphMeasure G P y) (stepGraphMeasure G P z)

/-- Finiteness of `wassersteinGraphEDist G P x y` for reachable pairs `(x, y)` on a finite graph
when positive-probability transitions of `P` stay within connected components of `G`. -/
theorem wassersteinGraphEDist_ne_top_of_reachable [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) {x y : V} (hxy : G.Reachable x y) :
    wassersteinGraphEDist G P x y ≠ ⊤ := by
  let _ := Fintype.ofFinite V
  have hπ := TauCeti.isCoupling_prod (stepGraphMeasure G P x) (stepGraphMeasure G P y)
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_of_countable _)
    one_ne_zero ENNReal.one_ne_top hπ
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_fintype]
  refine (ENNReal.sum_lt_top.2 fun z _ ↦ ?_).ne
  let u : V := SimpleGraph.ofGraphMetric G z.1
  let v : V := SimpleGraph.ofGraphMetric G z.2
  have hz_eq : z = (SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v) := by
    ext <;> simp [u, v]
  have hmeas : ((stepGraphMeasure G P x).prod (stepGraphMeasure G P y)) {z} =
      P x {u} * P y {v} := by
    rw [hz_eq, ← Set.singleton_prod_singleton, Measure.prod_prod,
      stepGraphMeasure_singleton, stepGraphMeasure_singleton]
    simp [u, v]
  rw [hmeas]
  by_cases hxu0 : P x {u} = 0
  · simp [hxu0]
  · by_cases hyv0 : P y {v} = 0
    · simp [hyv0]
    · have hreach : G.Reachable u v :=
        (hP x u hxu0).symm.trans (hxy.trans (hP y v hyv0))
      have hed : edist z.1 z.2 = (G.dist u v : ℝ≥0∞) := by
        rw [SimpleGraph.edist_withGraphMetric, ← hreach.coe_dist_eq_edist, ENat.toENNReal_coe]
      rw [hed]
      exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (measure_ne_top (P x) _) (measure_ne_top (P y) _))).lt_top

/-- Finiteness of `wassersteinGraphEDist G P x y` for every pair of vertices on a preconnected
finite graph. -/
theorem wassersteinGraphEDist_ne_top_of_preconnected [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (hconn : G.Preconnected) (P : Kernel V V) [IsMarkovKernel P] (x y : V) :
    wassersteinGraphEDist G P x y ≠ ⊤ :=
  wassersteinGraphEDist_ne_top_of_reachable G P (fun u v _ ↦ hconn u v) (hconn x y)

end StepGraphMeasure

/-! ### 2. Pairwise and Global Ollivier–Ricci Curvature -/

section OllivierRicci

variable {V : Type*} [MeasurableSpace V]

/-- **Pairwise Ollivier–Ricci curvature** between vertices `x` and `y` for a Markov kernel `P`
with respect to the graph metric on `G`: `κ(x, y) = 1 - W₁(P_x, P_y) / d_G(x, y)`.

Because this definition uses `(wassersteinGraphEDist G P x y).toReal`, it is intended for pairs
with finite `1`-Wasserstein graph distance (for instance, reachable pairs on a finite graph when
`P` preserves connected components; see `wassersteinGraphEDist_ne_top_of_reachable`). -/
noncomputable def pairOllivierRicci (G : SimpleGraph V) (P : Kernel V V) (x y : V) : ℝ :=
  1 - (wassersteinGraphEDist G P x y).toReal / (G.dist x y : ℝ)

/-- Definitional equation for `ProbabilityTheory.Kernel.pairOllivierRicci`. -/
theorem pairOllivierRicci_def (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    pairOllivierRicci G P x y =
      1 - (wassersteinGraphEDist G P x y).toReal / (G.dist x y : ℝ) := by
  rfl

/-- Symmetry of `ProbabilityTheory.Kernel.pairOllivierRicci`. -/
theorem pairOllivierRicci_comm [Countable V] (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    pairOllivierRicci G P x y = pairOllivierRicci G P y x := by
  simp only [pairOllivierRicci_def, wassersteinGraphEDist_comm, SimpleGraph.dist_comm]

/-- Across an edge `G.Adj x y`, `pairOllivierRicci G P x y = 1 - W₁(P_x, P_y).toReal`. -/
theorem pairOllivierRicci_of_adj (G : SimpleGraph V) (P : Kernel V V) {x y : V}
    (hxy : G.Adj x y) :
    pairOllivierRicci G P x y = 1 - (wassersteinGraphEDist G P x y).toReal := by
  rw [pairOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one, div_one]

/-- Every vertex pair has Ollivier–Ricci curvature at most `1`. -/
theorem pairOllivierRicci_le_one (G : SimpleGraph V) (P : Kernel V V) (x y : V) :
    pairOllivierRicci G P x y ≤ 1 := by
  rw [pairOllivierRicci_def]
  have hnonneg : 0 ≤ (wassersteinGraphEDist G P x y).toReal / (G.dist x y : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  linarith

/-- For any distinct reachable pair `x ≠ y`, a real lower bound `c ≤ pairOllivierRicci G P x y`
is equivalent to the real-valued contraction bound
`(wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * d_G(x, y)`. See
`pairOllivierRicci_ge_iff_wassersteinGraphEDist_le` for the `ℝ≥0∞` formulation assuming
finiteness of `wassersteinGraphEDist G P x y`. -/
theorem pairOllivierRicci_ge_iff (G : SimpleGraph V) (P : Kernel V V) {x y : V}
    (hxy : G.Reachable x y) (hne : x ≠ y) (c : ℝ) :
    c ≤ pairOllivierRicci G P x y ↔
      (wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * (G.dist x y : ℝ) := by
  have hd : (0 : ℝ) < G.dist x y := Nat.cast_pos.2 (hxy.pos_dist_of_ne hne)
  rw [pairOllivierRicci_def, le_sub_comm, div_le_iff₀ hd]

/-- For a distinct reachable pair `x ≠ y` with finite `1`-Wasserstein graph distance and `c ≤ 1`,
a real lower bound `c ≤ pairOllivierRicci G P x y` is equivalent to the `ℝ≥0∞` Lipschitz
contraction bound `wassersteinGraphEDist G P x y ≤ ENNReal.ofReal ((1 - c) * d_G(x, y))`. -/
theorem pairOllivierRicci_ge_iff_wassersteinGraphEDist_le (G : SimpleGraph V) (P : Kernel V V)
    {x y : V} (hxy : G.Reachable x y) (hne : x ≠ y)
    (hfin : wassersteinGraphEDist G P x y ≠ ⊤) {c : ℝ} (hc : c ≤ 1) :
    c ≤ pairOllivierRicci G P x y ↔
      wassersteinGraphEDist G P x y ≤ ENNReal.ofReal ((1 - c) * (G.dist x y : ℝ)) := by
  rw [pairOllivierRicci_ge_iff G P hxy hne c]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal h
  · have hnn : 0 ≤ (1 - c) * (G.dist x y : ℝ) :=
      mul_nonneg (sub_nonneg.2 hc) (Nat.cast_nonneg _)
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal hnn] at hmono

/-- **Global Ollivier–Ricci curvature** of a Markov kernel `P` on `G`, defined as the infimum in
`WithTop ℝ` of `pairOllivierRicci G P x y` over all distinct reachable vertex pairs `x ≠ y`
(taking the value `⊤` when `G` has no edges). Intended for finite graphs `[Finite V]`, where the
set of pairwise curvatures is finite and hence bounded below in `WithTop ℝ`. -/
noncomputable def ollivierRicci (G : SimpleGraph V) (P : Kernel V V) : WithTop ℝ :=
  sInf { r : WithTop ℝ | ∃ x y : V, G.Reachable x y ∧ x ≠ y ∧
    r = (pairOllivierRicci G P x y : WithTop ℝ) }

/-- Definitional equation for `ProbabilityTheory.Kernel.ollivierRicci`. -/
theorem ollivierRicci_def (G : SimpleGraph V) (P : Kernel V V) :
    ollivierRicci G P = sInf { r : WithTop ℝ | ∃ x y : V, G.Reachable x y ∧ x ≠ y ∧
      r = (pairOllivierRicci G P x y : WithTop ℝ) } := by
  rfl

/-- On an edgeless graph (in particular on any single-vertex graph), `ollivierRicci G P = ⊤`. -/
theorem ollivierRicci_eq_top_of_forall_not_adj (G : SimpleGraph V) (P : Kernel V V)
    (h : ∀ x y : V, ¬ G.Adj x y) :
    ollivierRicci G P = ⊤ := by
  rw [ollivierRicci_def]
  have hempty : { r : WithTop ℝ | ∃ x y : V, G.Reachable x y ∧ x ≠ y ∧
      r = (pairOllivierRicci G P x y : WithTop ℝ) } = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x y hxy hne _
    obtain ⟨w⟩ := hxy
    cases w with
    | nil => exact hne rfl
    | @cons _ z _ hadj _ => exact h x z hadj
  rw [hempty]
  simp

/-- On a subsingleton vertex type (empty or 1-vertex graph), `ollivierRicci G P = ⊤`. -/
theorem ollivierRicci_eq_top_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (P : Kernel V V) :
    ollivierRicci G P = ⊤ :=
  ollivierRicci_eq_top_of_forall_not_adj G P fun x y hxy ↦ hxy.ne (Subsingleton.elim x y)

private lemma bddBelow_ollivierRicciSet [Finite V] (G : SimpleGraph V) (P : Kernel V V) :
    BddBelow { r : WithTop ℝ | ∃ x y : V, G.Reachable x y ∧ x ≠ y ∧
      r = (pairOllivierRicci G P x y : WithTop ℝ) } := by
  refine (Set.finite_range (fun p : V × V ↦
    (pairOllivierRicci G P p.1 p.2 : WithTop ℝ))).subset ?_ |>.bddBelow
  rintro r ⟨x, y, _, _, rfl⟩
  exact ⟨(x, y), rfl⟩

private lemma bddBelow_ollivierRicciAdjSet [Finite V] (G : SimpleGraph V) (P : Kernel V V) :
    BddBelow { r : WithTop ℝ | ∃ x y : V, G.Adj x y ∧
      r = (pairOllivierRicci G P x y : WithTop ℝ) } := by
  refine (Set.finite_range (fun p : V × V ↦
    (pairOllivierRicci G P p.1 p.2 : WithTop ℝ))).subset ?_ |>.bddBelow
  rintro r ⟨x, y, _, rfl⟩
  exact ⟨(x, y), rfl⟩

/-- Global Ollivier–Ricci curvature bounds every distinct reachable pair from below. -/
theorem ollivierRicci_le_pairOllivierRicci [Finite V] (G : SimpleGraph V) (P : Kernel V V)
    {x y : V} (hxy : G.Reachable x y) (hne : x ≠ y) :
    ollivierRicci G P ≤ pairOllivierRicci G P x y :=
  csInf_le (bddBelow_ollivierRicciSet G P) ⟨x, y, hxy, hne, rfl⟩

/-- Global Ollivier–Ricci curvature bounds every adjacent pair from below. -/
theorem ollivierRicci_le_pairOllivierRicci_of_adj [Finite V] (G : SimpleGraph V) (P : Kernel V V)
    {x y : V} (hxy : G.Adj x y) :
    ollivierRicci G P ≤ pairOllivierRicci G P x y :=
  ollivierRicci_le_pairOllivierRicci G P hxy.reachable hxy.ne

/-- Characterization of real lower bounds on `ollivierRicci G P` over distinct reachable pairs. -/
theorem coe_le_ollivierRicci_iff [Finite V] (G : SimpleGraph V) (P : Kernel V V) (c : ℝ) :
    (c : WithTop ℝ) ≤ ollivierRicci G P ↔
      ∀ x y : V, G.Reachable x y → x ≠ y → c ≤ pairOllivierRicci G P x y := by
  constructor
  · intro h x y hxy hne
    exact WithTop.coe_le_coe.1 (h.trans (ollivierRicci_le_pairOllivierRicci G P hxy hne))
  · intro h
    rw [ollivierRicci_def]
    by_cases hne : { r : WithTop ℝ | ∃ x y : V, G.Reachable x y ∧ x ≠ y ∧
        r = (pairOllivierRicci G P x y : WithTop ℝ) }.Nonempty
    · refine le_csInf hne ?_
      rintro r ⟨x, y, hxy, hne', rfl⟩
      exact WithTop.coe_le_coe.2 (h x y hxy hne')
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      simp

/-- **Lipschitz-contraction characterization of global Ollivier–Ricci lower bounds.** On a finite
graph, `(c : WithTop ℝ) ≤ ollivierRicci G P` holds if and only if
`(wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * d_G(x, y)` for every reachable pair
`x, y : V`. See `coe_le_ollivierRicci_iff_forall_wassersteinGraphEDist` for the `ℝ≥0∞` version
under component preservation. -/
theorem coe_le_ollivierRicci_iff_forall_wasserstein [Finite V] (G : SimpleGraph V)
    (P : Kernel V V) (c : ℝ) :
    (c : WithTop ℝ) ≤ ollivierRicci G P ↔
      ∀ x y : V, G.Reachable x y →
        (wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * (G.dist x y : ℝ) := by
  rw [coe_le_ollivierRicci_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy hne ↦
    (pairOllivierRicci_ge_iff G P hxy hne c).2 (h x y hxy)⟩
  rcases eq_or_ne x y with rfl | hne
  · simp
  · exact (pairOllivierRicci_ge_iff G P hxy hne c).1 (h x y hxy hne)

/-- **Extended-distance Lipschitz-contraction characterization of global Ollivier–Ricci lower
bounds.** On a finite graph, if positive-probability transitions of `P` stay within connected
components of `G` and `c ≤ 1`, then `(c : WithTop ℝ) ≤ ollivierRicci G P` holds if and only if
`wassersteinGraphEDist G P x y ≤ ENNReal.ofReal ((1 - c) * d_G(x, y))` for every reachable pair
`x, y : V`. -/
theorem coe_le_ollivierRicci_iff_forall_wassersteinGraphEDist [Finite V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) {c : ℝ} (hc : c ≤ 1) :
    (c : WithTop ℝ) ≤ ollivierRicci G P ↔
      ∀ x y : V, G.Reachable x y →
        wassersteinGraphEDist G P x y ≤ ENNReal.ofReal ((1 - c) * (G.dist x y : ℝ)) := by
  rw [coe_le_ollivierRicci_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy hne ↦ ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · have hfin := wassersteinGraphEDist_ne_top_of_reachable G P hP hxy
      exact (pairOllivierRicci_ge_iff_wassersteinGraphEDist_le G P hxy hne hfin hc).1
        (h x y hxy hne)
  · have hfin := wassersteinGraphEDist_ne_top_of_reachable G P hP hxy
    exact (pairOllivierRicci_ge_iff_wassersteinGraphEDist_le G P hxy hne hfin hc).2
      (h x y hxy)

private lemma wassersteinGraphEDist_le_walk_length_mul [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) {c : ℝ} (hc1 : 0 ≤ 1 - c)
    (hadj : ∀ u v : V, G.Adj u v → c ≤ pairOllivierRicci G P u v)
    {x y : V} (q : G.Walk x y) :
    wassersteinGraphEDist G P x y ≤ ENNReal.ofReal ((q.length : ℝ) * (1 - c)) := by
  induction q with
  | nil => simp
  | @cons a b d hab q' ih =>
    have hstep_real : (wassersteinGraphEDist G P a b).toReal ≤ 1 - c := by
      have h1 := hadj a b hab
      rw [pairOllivierRicci_of_adj G P hab] at h1
      linarith
    have hstep_ne_top : wassersteinGraphEDist G P a b ≠ ⊤ :=
      wassersteinGraphEDist_ne_top_of_reachable G P hP hab.reachable
    have hstep : wassersteinGraphEDist G P a b ≤ ENNReal.ofReal (1 - c) := by
      rw [← ENNReal.ofReal_toReal hstep_ne_top]
      exact ENNReal.ofReal_le_ofReal hstep_real
    calc wassersteinGraphEDist G P a d
        ≤ wassersteinGraphEDist G P a b + wassersteinGraphEDist G P b d :=
          wassersteinGraphEDist_triangle G P a b d
      _ ≤ ENNReal.ofReal (1 - c) + ENNReal.ofReal ((q'.length : ℝ) * (1 - c)) :=
          add_le_add hstep ih
      _ = ENNReal.ofReal ((1 - c) + (q'.length : ℝ) * (1 - c)) :=
          (ENNReal.ofReal_add hc1 (mul_nonneg (Nat.cast_nonneg _) hc1)).symm
      _ = ENNReal.ofReal (((q'.length + 1 : ℕ) : ℝ) * (1 - c)) := by
          congr 1; push_cast; ring

/-- **Edge reduction for Ollivier–Ricci curvature lower bounds.** A real constant `c` bounds
`ollivierRicci G P` from below if and only if `c ≤ pairOllivierRicci G P x y` for every edge
`G.Adj x y`. -/
theorem coe_le_ollivierRicci_iff_forall_adj [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) (c : ℝ) :
    (c : WithTop ℝ) ≤ ollivierRicci G P ↔
      ∀ x y : V, G.Adj x y → c ≤ pairOllivierRicci G P x y := by
  rw [coe_le_ollivierRicci_iff]
  refine ⟨fun h x y hxy ↦ h x y hxy.reachable hxy.ne, fun hadj x y hxy hne ↦ ?_⟩
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_edist
  have hp_len : p.length = G.dist x y := by
    rw [← hxy.coe_dist_eq_edist, Nat.cast_inj] at hp
    exact hp
  have hpos : 0 < p.length := hp_len ▸ hxy.pos_dist_of_ne hne
  have hc1 : 0 ≤ 1 - c := by
    have h01 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ hpos
    linarith [hadj _ _ h01, pairOllivierRicci_le_one G P (p.getVert 0) (p.getVert 1)]
  have hW := wassersteinGraphEDist_le_walk_length_mul G P hP hc1 hadj p
  rw [hp_len] at hW
  have hW_real : (wassersteinGraphEDist G P x y).toReal ≤ (G.dist x y : ℝ) * (1 - c) := by
    have hnn : 0 ≤ (G.dist x y : ℝ) * (1 - c) := mul_nonneg (Nat.cast_nonneg _) hc1
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rwa [ENNReal.toReal_ofReal hnn] at hmono
  exact (pairOllivierRicci_ge_iff G P hxy hne c).2 (by linarith)

/-- **Adjacent-edge infimum characterization.** On a finite graph, `ollivierRicci G P` equals the
infimum of `pairOllivierRicci G P x y` restricted to adjacent pairs `G.Adj x y`. -/
theorem ollivierRicci_eq_sInf_adj [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) :
    ollivierRicci G P =
      sInf { r : WithTop ℝ | ∃ x y : V, G.Adj x y ∧
        r = (pairOllivierRicci G P x y : WithTop ℝ) } := by
  set S_adj : Set (WithTop ℝ) :=
    { r : WithTop ℝ | ∃ x y : V, G.Adj x y ∧ r = (pairOllivierRicci G P x y : WithTop ℝ) }
  by_cases hne : S_adj.Nonempty
  · refine le_antisymm ?_ ?_
    · refine le_csInf hne ?_
      rintro r ⟨x, y, hxy, rfl⟩
      exact ollivierRicci_le_pairOllivierRicci_of_adj G P hxy
    · obtain ⟨r₀, hr₀⟩ := hne
      have hne_top : sInf S_adj ≠ ⊤ := by
        obtain ⟨x₀, y₀, hxy₀, rfl⟩ := hr₀
        exact ne_top_of_le_ne_top WithTop.coe_ne_top
          (csInf_le (bddBelow_ollivierRicciAdjSet G P) ⟨x₀, y₀, hxy₀, rfl⟩)
      obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 hne_top
      rw [← hc]
      refine (coe_le_ollivierRicci_iff_forall_adj G P hP c).2 fun x y hxy ↦ ?_
      exact WithTop.coe_le_coe.1 (hc.symm ▸
        csInf_le (bddBelow_ollivierRicciAdjSet G P) ⟨x, y, hxy, rfl⟩)
  · have hno : ∀ x y : V, ¬ G.Adj x y := fun x y hxy ↦
      hne ⟨_, x, y, hxy, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.1 hne, ollivierRicci_eq_top_of_forall_not_adj G P hno]
    simp

/-- **Greatest-element characterization of global Ollivier–Ricci curvature.** On a finite graph
with at least one edge, if positive-probability transitions of `P` stay within connected
components of `G`, then `ollivierRicci G P` is a finite real number `κ₀` that is the greatest
constant `c : ℝ` satisfying `W₁(P_x, P_y) ≤ (1 - c) * d_G(x, y)` for all reachable `x, y : V`,
while the set of such constants is not bounded below. -/
theorem isGreatest_setOf_forall_wasserstein_of_adj [Finite V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ u v, P u {v} ≠ 0 → G.Reachable u v) (hadj : ∃ x y : V, G.Adj x y) :
    ∃ κ₀ : ℝ, ollivierRicci G P = (κ₀ : WithTop ℝ) ∧
      IsGreatest { c : ℝ | ∀ x y : V, G.Reachable x y →
        (wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * (G.dist x y : ℝ) } κ₀ ∧
      ¬ BddBelow { c : ℝ | ∀ x y : V, G.Reachable x y →
        (wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * (G.dist x y : ℝ) } := by
  obtain ⟨x₀, y₀, hxy₀⟩ := hadj
  have hne_top : ollivierRicci G P ≠ ⊤ := by
    rw [ollivierRicci_eq_sInf_adj G P hP]
    exact ne_top_of_le_ne_top WithTop.coe_ne_top
      (csInf_le (bddBelow_ollivierRicciAdjSet G P) ⟨x₀, y₀, hxy₀, rfl⟩)
  obtain ⟨κ₀, hκ₀⟩ := WithTop.ne_top_iff_exists.1 hne_top
  have hc : ∀ c : ℝ,
      (∀ x y : V, G.Reachable x y →
        (wassersteinGraphEDist G P x y).toReal ≤ (1 - c) * (G.dist x y : ℝ)) ↔ c ≤ κ₀ := by
    intro c
    rw [← coe_le_ollivierRicci_iff_forall_wasserstein, ← hκ₀, WithTop.coe_le_coe]
  refine ⟨κ₀, hκ₀.symm, ⟨(hc κ₀).2 le_rfl, fun c hcS ↦ (hc c).1 hcS⟩, ?_⟩
  rintro ⟨b, hb⟩
  linarith [hb ((hc (min b κ₀ - 1)).2 (by linarith [min_le_right b κ₀])), min_le_left b κ₀]

end OllivierRicci

/-! ### 3. Primal Coupling Upper Bounds, Attainment, and Coupling Lower Bounds -/

section Couplings

variable {V : Type*} [MeasurableSpace V]

/-- Rewrites `stepGraphMeasure G P x` on a finite space as a `MeasureTheory.finiteProbMeasure`. -/
theorem stepGraphMeasure_eq_finiteProbMeasure [Fintype V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P] (x : V) :
    stepGraphMeasure G P x =
      MeasureTheory.finiteProbMeasure
        (SimpleGraph.toGraphMetric G) (fun u ↦ (P x {u}).toReal) := by
  classical
  refine Measure.ext_of_singleton fun y ↦ ?_
  let u₀ : V := SimpleGraph.ofGraphMetric G y
  have hy_eq : y = SimpleGraph.toGraphMetric G u₀ :=
    (SimpleGraph.toGraphMetric_ofGraphMetric G y).symm
  rw [stepGraphMeasure_singleton, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  have hterm : ∀ u ∈ (Finset.univ : Finset V), ENNReal.ofReal (P x {u}).toReal *
      ({y} : Set (SimpleGraph.WithGraphMetric G)).indicator 1 (SimpleGraph.toGraphMetric G u) =
      if u = u₀ then P x {u₀} else 0 := fun u _ ↦ by
    by_cases hu : u = u₀
    · rw [hu, ← hy_eq]
      simp [ENNReal.ofReal_toReal (measure_ne_top (P x) _)]
    · have hne : SimpleGraph.toGraphMetric G u ≠ y := fun h ↦
        hu ((SimpleGraph.toGraphMetric G).injective (h.trans hy_eq))
      simp [hu, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ u₀]
  simp [u₀]

private lemma isWeightVec_step [Fintype V] [MeasurableSingletonClass V]
    (P : Kernel V V) [IsMarkovKernel P] (x : V) :
    MeasureTheory.IsWeightVec (fun u ↦ (P x {u}).toReal) := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top (P x) _)]
  have huniv : ∑ u : V, P x {u} = P x Set.univ := by
    have hdisj : PairwiseDisjoint (Finset.univ : Finset V) (fun u : V ↦ ({u} : Set V)) :=
      fun _ _ _ _ hne ↦ by simp [hne]
    have hunion : (⋃ u ∈ (Finset.univ : Finset V), ({u} : Set V)) = Set.univ := by
      ext; simp
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _), hunion]
  rw [huniv, measure_univ, ENNReal.toReal_one]

/-- Any pair `(u, v)` receiving positive mass under a discrete coupling of `P x` and `P y` is
graph-reachable whenever `G.Reachable x y` and `P` preserves connected components. -/
theorem isDiscreteCoupling_reachable [Fintype V]
    (G : SimpleGraph V) (P : Kernel V V)
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Reachable x y)
    {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun u ↦ (P x {u}).toReal) (fun v ↦ (P y {v}).toReal) W)
    {u v : V} (huv : W u v ≠ 0) :
    G.Reachable u v := by
  have hpos : 0 < W u v := lt_of_le_of_ne (hW.nonneg u v) huv.symm
  have hxu : P x {u} ≠ 0 := (ENNReal.toReal_pos_iff.1 (hpos.trans_le (hW.le_left u v))).1.ne'
  have hyv : P y {v} ≠ 0 := (ENNReal.toReal_pos_iff.1 (hpos.trans_le (hW.le_right u v))).1.ne'
  exact (hP x u hxu).symm.trans (hxy.trans (hP y v hyv))

/-- **Measure-coupling upper bound on `1`-Wasserstein graph distance.** -/
theorem wassersteinGraphEDist_le_lintegral_of_isCoupling [Countable V]
    (G : SimpleGraph V) (P : Kernel V V) (x y : V)
    {π : Measure (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G)}
    (hπ : TauCeti.IsCoupling π (stepGraphMeasure G P x) (stepGraphMeasure G P y)) :
    wassersteinGraphEDist G P x y ≤ ∫⁻ z, edist z.1 z.2 ∂π := by
  simpa [wassersteinGraphEDist_def] using
    TauCeti.wassersteinEDist_rpow_le_lintegral (measurable_of_countable _)
      one_ne_zero ENNReal.one_ne_top hπ

omit [MeasurableSpace V] in
private lemma sum_ofReal_mul_edist_eq_ofReal_dist [Fintype V] (G : SimpleGraph V)
    {W : V → V → ℝ} (hW : ∀ u v, 0 ≤ W u v) (hW_reach : ∀ u v, W u v ≠ 0 → G.Reachable u v) :
    (∑ u : V, ∑ v : V, ENNReal.ofReal (W u v) *
        edist (SimpleGraph.toGraphMetric G u) (SimpleGraph.toGraphMetric G v)) =
      ENNReal.ofReal (∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ)) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hW u v) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ mul_nonneg (hW u v) (Nat.cast_nonneg _))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : W u v = 0
  · simp [huv]
  · have hr : G.Reachable u v := hW_reach u v huv
    rw [SimpleGraph.edist_withGraphMetric, SimpleGraph.ofGraphMetric_toGraphMetric,
      SimpleGraph.ofGraphMetric_toGraphMetric, ← hr.coe_dist_eq_edist, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hW u v)]

/-- **Discrete coupling upper bound on real `1`-Wasserstein graph distance.** -/
theorem wassersteinGraphEDist_toReal_le_of_weight [Fintype V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P] (x y : V)
    {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun u ↦ (P x {u}).toReal) (fun v ↦ (P y {v}).toReal) W)
    (hW_reach : ∀ u v, W u v ≠ 0 → G.Reachable u v) :
    (wassersteinGraphEDist G P x y).toReal ≤
      ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) := by
  rw [wassersteinGraphEDist_def, stepGraphMeasure_eq_finiteProbMeasure,
    stepGraphMeasure_eq_finiteProbMeasure]
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    one_ne_zero ENNReal.one_ne_top (SimpleGraph.toGraphMetric G) (SimpleGraph.toGraphMetric G) hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [sum_ofReal_mul_edist_eq_ofReal_dist G hW.nonneg hW_reach] at hle
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (hW.nonneg u v) (Nat.cast_nonneg _)
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hnn] at hmono

/-- **Coupling lower bound on edge Ollivier–Ricci curvature.** Any discrete coupling `W` of `P x`
and `P y` supported on graph-reachable pairs certifies
`1 - ∑ u, ∑ v, W u v * d_G(u, v) ≤ pairOllivierRicci G P x y`. -/
theorem le_pairOllivierRicci_of_adj_of_weight [Fintype V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P] {x y : V} (hxy : G.Adj x y)
    {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun u ↦ (P x {u}).toReal) (fun v ↦ (P y {v}).toReal) W)
    (hW_reach : ∀ u v, W u v ≠ 0 → G.Reachable u v) :
    1 - ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) ≤ pairOllivierRicci G P x y := by
  rw [pairOllivierRicci_of_adj G P hxy]
  linarith [wassersteinGraphEDist_toReal_le_of_weight G P x y hW hW_reach]

/-- **General expected-distance lower bound over all measure couplings.** For every coupling `π`
of `stepGraphMeasure G P x` and `stepGraphMeasure G P y`, the expected graph distance under `π` is
at least `wassersteinGraphEDist G P x y`. -/
theorem le_sum_mul_dist_of_isCoupling [Fintype V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Reachable x y)
    {π : Measure (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G)}
    (hπ : TauCeti.IsCoupling π (stepGraphMeasure G P x) (stepGraphMeasure G P y)) :
    (wassersteinGraphEDist G P x y).toReal ≤
      ∑ u : V, ∑ v : V,
        (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
          (G.dist u v : ℝ) := by
  have := hπ.isProbabilityMeasure
  have hle := wassersteinGraphEDist_le_lintegral_of_isCoupling G P x y hπ
  rw [lintegral_fintype] at hle
  let e : V × V ≃ SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G :=
    Equiv.prodCongr (SimpleGraph.toGraphMetric G) (SimpleGraph.toGraphMetric G)
  have hsum_eq : (∑ z : SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G,
      edist z.1 z.2 * π {z}) =
      ENNReal.ofReal (∑ u : V, ∑ v : V,
        (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
          (G.dist u v : ℝ)) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hW : ∀ u v : V, 0 ≤
        (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal :=
      fun _ _ ↦ ENNReal.toReal_nonneg
    have hW_reach : ∀ u v : V,
        (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal ≠ 0 →
          G.Reachable u v := fun u v huv ↦ by
      have hne0 : π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)} ≠ 0 :=
        (ENNReal.toReal_pos_iff.1 (lt_of_le_of_ne ENNReal.toReal_nonneg huv.symm)).1.ne'
      have hxu : P x {u} ≠ 0 := fun h0 ↦ hne0 (nonpos_iff_eq_zero.1 <| calc
        π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}
            ≤ π ({SimpleGraph.toGraphMetric G u} ×ˢ Set.univ) :=
              measure_mono (fun z hz ↦ by simp_all)
        _ = stepGraphMeasure G P x {SimpleGraph.toGraphMetric G u} :=
              hπ.measure_prod_univ (measurableSet_singleton _)
        _ = P x {u} := by rw [stepGraphMeasure_singleton]; simp
        _ = 0 := h0)
      have hyv : P y {v} ≠ 0 := fun h0 ↦ hne0 (nonpos_iff_eq_zero.1 <| calc
        π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}
            ≤ π (Set.univ ×ˢ {SimpleGraph.toGraphMetric G v}) :=
              measure_mono (fun z hz ↦ by simp_all)
        _ = stepGraphMeasure G P y {SimpleGraph.toGraphMetric G v} :=
              hπ.measure_univ_prod (measurableSet_singleton _)
        _ = P y {v} := by rw [stepGraphMeasure_singleton]; simp
        _ = 0 := h0)
      exact (hP x u hxu).symm.trans (hxy.trans (hP y v hyv))
    rw [← sum_ofReal_mul_edist_eq_ofReal_dist G hW hW_reach]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [e, Equiv.prodCongr_apply, Prod.map_apply]
    rw [mul_comm, ENNReal.ofReal_toReal (measure_ne_top π _)]
  rw [hsum_eq] at hle
  have hnn : 0 ≤ ∑ u : V, ∑ v : V,
      (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
        (G.dist u v : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hnn] at hmono

private lemma exists_isDiscreteCoupling_wassersteinGraphEDist_toReal_eq [Fintype V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Reachable x y) :
    ∃ W : V → V → ℝ,
      MeasureTheory.IsDiscreteCoupling
        (fun u ↦ (P x {u}).toReal) (fun v ↦ (P y {v}).toReal) W ∧
      (wassersteinGraphEDist G P x y).toReal =
        ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) := by
  classical
  obtain ⟨W, hW, hWeq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    one_ne_zero ENNReal.one_ne_top (SimpleGraph.toGraphMetric G) (SimpleGraph.toGraphMetric G)
    (isWeightVec_step P x) (isWeightVec_step P y)
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hWeq
  rw [← stepGraphMeasure_eq_finiteProbMeasure, ← stepGraphMeasure_eq_finiteProbMeasure] at hWeq
  have hreach : ∀ u v, W u v ≠ 0 → G.Reachable u v :=
    fun u v huv ↦ isDiscreteCoupling_reachable G P hP hxy hW huv
  rw [sum_ofReal_mul_edist_eq_ofReal_dist G hW.nonneg hreach] at hWeq
  have hnn : 0 ≤ ∑ u : V, ∑ v : V, W u v * (G.dist u v : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hW.nonneg _ _) (Nat.cast_nonneg _)
  exact ⟨W, hW, by rw [wassersteinGraphEDist_def, hWeq, ENNReal.toReal_ofReal hnn]⟩

/-- **Attainment of `1`-Wasserstein graph distance by a measure coupling.** On a finite graph,
there exists a coupling `π` of `stepGraphMeasure G P x` and `stepGraphMeasure G P y` attaining
`wassersteinGraphEDist G P x y` as its expected graph distance. -/
theorem exists_isCoupling_wassersteinGraphEDist_eq [Fintype V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Reachable x y) :
    ∃ π : Measure (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G),
      TauCeti.IsCoupling π (stepGraphMeasure G P x) (stepGraphMeasure G P y) ∧
        ∑ u : V, ∑ v : V,
          (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
            (G.dist u v : ℝ) =
          (wassersteinGraphEDist G P x y).toReal := by
  classical
  obtain ⟨W, hW, hreal⟩ := exists_isDiscreteCoupling_wassersteinGraphEDist_toReal_eq G P hP hxy
  let π := MeasureTheory.discreteCouplingMeasure
    (SimpleGraph.toGraphMetric G) (SimpleGraph.toGraphMetric G) W
  refine ⟨π, ?_, ?_⟩
  · have hc := MeasureTheory.isCoupling_discreteCouplingMeasure
      (SimpleGraph.toGraphMetric G) (SimpleGraph.toGraphMetric G) hW
    rwa [← stepGraphMeasure_eq_finiteProbMeasure, ← stepGraphMeasure_eq_finiteProbMeasure] at hc
  · rw [hreal]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    have hsing : π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)} =
        ENNReal.ofReal (W u v) := by
      dsimp only [π]
      rw [MeasureTheory.discreteCouplingMeasure_def]
      simp_rw [sum_apply]
      have hinner : ∀ u' v' : V,
          (ENNReal.ofReal (W u' v') •
            Measure.dirac (SimpleGraph.toGraphMetric G u', SimpleGraph.toGraphMetric G v'))
            {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)} =
          if u' = u then (if v' = v then ENNReal.ofReal (W u v) else 0) else 0 := fun u' v' ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
        by_cases hu' : u' = u <;> by_cases hv' : v' = v
        · subst hu' hv'; simp
        · simp [hu', hv', (SimpleGraph.toGraphMetric G).injective.ne hv']
        · simp [hu', (SimpleGraph.toGraphMetric G).injective.ne hu']
        · simp [hu', (SimpleGraph.toGraphMetric G).injective.ne hu']
      simp_rw [hinner, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq' Finset.univ]
      simp
    rw [hsing, ENNReal.toReal_ofReal (hW.nonneg u v)]

/-- **Coupling upper bound on edge Ollivier–Ricci curvature.** If every coupling `π` of
`stepGraphMeasure G P x` and `stepGraphMeasure G P y` has `1 - E_π[d_G] ≤ c`, then
`pairOllivierRicci G P x y ≤ c`. -/
theorem pairOllivierRicci_le_of_adj_of_forall_isCoupling [Fintype V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Adj x y) (c : ℝ)
    (hc : ∀ π : Measure (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G),
      TauCeti.IsCoupling π (stepGraphMeasure G P x) (stepGraphMeasure G P y) →
        1 - ∑ u : V, ∑ v : V,
          (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
            (G.dist u v : ℝ) ≤ c) :
    pairOllivierRicci G P x y ≤ c := by
  obtain ⟨π, hπ, heq⟩ := exists_isCoupling_wassersteinGraphEDist_eq G P hP hxy.reachable
  rw [pairOllivierRicci_of_adj G P hxy, ← heq]
  exact hc π hπ

/-- **Expected-distance lower bound form for edge Ollivier–Ricci curvature.** If every coupling
`π` of `stepGraphMeasure G P x` and `stepGraphMeasure G P y` has expected graph distance at least
`L`, then `pairOllivierRicci G P x y ≤ 1 - L`. -/
theorem pairOllivierRicci_le_one_sub_of_adj_of_forall_isCoupling [Fintype V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (P : Kernel V V) [IsMarkovKernel P]
    (hP : ∀ a b, P a {b} ≠ 0 → G.Reachable a b) {x y : V} (hxy : G.Adj x y) (L : ℝ)
    (hL : ∀ π : Measure (SimpleGraph.WithGraphMetric G × SimpleGraph.WithGraphMetric G),
      TauCeti.IsCoupling π (stepGraphMeasure G P x) (stepGraphMeasure G P y) →
        L ≤ ∑ u : V, ∑ v : V,
          (π {(SimpleGraph.toGraphMetric G u, SimpleGraph.toGraphMetric G v)}).toReal *
            (G.dist u v : ℝ)) :
    pairOllivierRicci G P x y ≤ 1 - L :=
  pairOllivierRicci_le_of_adj_of_forall_isCoupling G P hP hxy (1 - L) fun π hπ ↦ by
    linarith [hL π hπ]

end Couplings

/-! ### 4. Simple Random Walk Bridge and Curvature Examples -/

section SimpleRandomWalkAndWitnesses

/-- Pushing `Kernel.ofPMF p` forward along `SimpleGraph.toGraphMetric G` agrees with the measure of
the mapped PMF. -/
theorem stepGraphMeasure_ofPMF {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (p : V → PMF V) (x : V) :
    stepGraphMeasure G (Kernel.ofPMF p) x =
      ((p x).map (SimpleGraph.toGraphMetric G)).toMeasure := by
  rw [stepGraphMeasure_def, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ (measurable_of_countable _)]

/-- For a locally finite simple graph `G` with positive degrees, `stepGraphMeasure` of
`G.srwKernel hdeg` agrees with `G.neighborUniformMeasure`. -/
theorem stepGraphMeasure_srwKernel {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (x : V) :
    stepGraphMeasure G (G.srwKernel hdeg) x = G.neighborUniformMeasure x := by
  rw [SimpleGraph.srwKernel_def, stepGraphMeasure_ofPMF]
  have hpmf : G.srwPMF hdeg x = G.neighborUniformPMF x (hdeg x) := by
    ext y
    classical
    rw [SimpleGraph.srwPMF_apply, SimpleGraph.neighborUniformPMF_apply_eq_ite]
  rw [hpmf, SimpleGraph.neighborUniformPMF_map_toMeasure]

/-- Pairwise Ollivier–Ricci curvature of `G.srwKernel hdeg` coincides with
`SimpleGraph.ollivierRicci`. -/
theorem pairOllivierRicci_srwKernel {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (x y : V) :
    pairOllivierRicci G (G.srwKernel hdeg) x y = G.ollivierRicci x y := by
  rw [pairOllivierRicci_def, wassersteinGraphEDist_def, stepGraphMeasure_srwKernel,
    stepGraphMeasure_srwKernel, SimpleGraph.ollivierRicci_def]

/-- Positive-probability transitions of `G.srwKernel hdeg` traverse edges of `G`. -/
theorem srwKernel_reachable {V : Type*} [MeasurableSpace V] [Countable V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {u v : V} (huv : G.srwKernel hdeg u {v} ≠ 0) :
    G.Reachable u v := by
  classical
  rw [SimpleGraph.srwKernel_apply_singleton, SimpleGraph.srwPMF_apply] at huv
  have hadj : G.Adj u v := by
    by_contra hnot
    exact huv (ite_eq_right hnot)
  exact hadj.reachable

/-- Exact global Ollivier–Ricci curvature `κ = 1 / 2` for the simple random walk on `K₃`
(`⊤ : SimpleGraph (Fin 3)`). -/
theorem ollivierRicci_top_finThree_srwKernel :
    let _ : MeasurableSpace (Fin 3) := ⊤
    ollivierRicci (⊤ : SimpleGraph (Fin 3))
      ((⊤ : SimpleGraph (Fin 3)).srwKernel
        (by decide : ∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v)) =
      ((1 / 2 : ℝ) : WithTop ℝ) := by
  intro _
  have hdeg : ∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v := by decide
  have hpair : ∀ x y : Fin 3, x ≠ y →
      pairOllivierRicci (⊤ : SimpleGraph (Fin 3))
        ((⊤ : SimpleGraph (Fin 3)).srwKernel hdeg) x y = (1 / 2 : ℝ) :=
    fun x y hne ↦ by
      rw [pairOllivierRicci_srwKernel, SimpleGraph.ollivierRicci_top (by decide) hne]
      norm_num
  refine le_antisymm ?_ ?_
  · refine (ollivierRicci_le_pairOllivierRicci_of_adj (⊤ : SimpleGraph (Fin 3))
      ((⊤ : SimpleGraph (Fin 3)).srwKernel hdeg)
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)).trans_eq ?_
    rw [hpair 0 1 (by decide)]
  · rw [coe_le_ollivierRicci_iff]
    intro x y _ hne
    rw [hpair x y hne]

/-- **Positive curvature example:** the simple random walk on `⊤ : SimpleGraph (Fin 3)` has global
Ollivier–Ricci curvature `κ = 1 / 2 > 0` on a nontrivial finite graph. -/
theorem exists_pos_ollivierRicci_finThree :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (_ : MeasurableSpace V)
      (_ : MeasurableSingletonClass V) (G : SimpleGraph V) (P : Kernel V V)
      (_ : IsMarkovKernel P),
      ollivierRicci G P = ((1 / 2 : ℝ) : WithTop ℝ) ∧ (0 : WithTop ℝ) < ollivierRicci G P := by
  let _ : MeasurableSpace (Fin 3) := ⊤
  refine ⟨Fin 3, inferInstance, inferInstance, ⊤, inferInstance, (⊤ : SimpleGraph (Fin 3)),
    (⊤ : SimpleGraph (Fin 3)).srwKernel
      (by decide : ∀ v : Fin 3, 0 < (⊤ : SimpleGraph (Fin 3)).degree v),
    inferInstance, ollivierRicci_top_finThree_srwKernel, ?_⟩
  rw [ollivierRicci_top_finThree_srwKernel]
  exact WithTop.coe_lt_coe.2 (by norm_num)

/-- The 6-vertex double star graph on `Fin 6`: centers `0` and `1` joined by an edge, leaves
`2, 3` adjacent to `0`, and leaves `4, 5` adjacent to `1`. -/
def doubleStar6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b : Fin 6 ↦
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5)

/-- Definitional equation for `ProbabilityTheory.Kernel.doubleStar6`. -/
theorem doubleStar6_def :
    doubleStar6 = SimpleGraph.fromRel fun a b : Fin 6 ↦
      (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5) := by
  rfl

instance instDecidableRelDoubleStar6Adj : DecidableRel doubleStar6.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧
    (((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 4) ∨ (a = 1 ∧ b = 5)) ∨
     ((b = 0 ∧ a = 1) ∨ (b = 0 ∧ a = 2) ∨ (b = 0 ∧ a = 3) ∨
      (b = 1 ∧ a = 4) ∨ (b = 1 ∧ a = 5)))))

/-- Every vertex of `doubleStar6` has strictly positive degree (`3` at centers, `1` at leaves). -/
theorem doubleStar6_degree_pos : ∀ v : Fin 6, 0 < doubleStar6.degree v := by
  decide

private lemma doubleStar6_reachable (u v : Fin 6) : doubleStar6.Reachable u v := by
  have h0 : ∀ x : Fin 6, doubleStar6.Reachable x 0 := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.refl _
    · exact (by decide : doubleStar6.Adj 1 0).reachable
    · exact (by decide : doubleStar6.Adj 2 0).reachable
    · exact (by decide : doubleStar6.Adj 3 0).reachable
    · exact ((by decide : doubleStar6.Adj 4 1).reachable).trans
        (by decide : doubleStar6.Adj 1 0).reachable
    · exact ((by decide : doubleStar6.Adj 5 1).reachable).trans
        (by decide : doubleStar6.Adj 1 0).reachable
  exact (h0 u).trans (h0 v).symm

private lemma doubleStar6_three_le_dist {u v : Fin 6}
    (hu : u ∈ ({2, 3} : Finset (Fin 6))) (hv : v ∈ ({4, 5} : Finset (Fin 6))) :
    3 ≤ doubleStar6.dist u v := by
  have hreach := doubleStar6_reachable u v
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
  rw [← hreach.coe_dist_eq_edist, Nat.cast_inj] at hp
  rw [← hp]
  by_contra hlt
  rcases Nat.lt_trichotomy p.length 1 with h0 | h1 | hgt1
  · obtain rfl := p.eq_of_length_eq_zero (by omega)
    exact (by decide : ∀ x : Fin 6,
      x ∈ ({2, 3} : Finset (Fin 6)) → x ∈ ({4, 5} : Finset (Fin 6)) → False) u hu hv
  · have h := p.adj_getVert_succ (by omega : 0 < p.length)
    rw [SimpleGraph.Walk.getVert_zero,
      show p.getVert 1 = v by simpa [h1] using SimpleGraph.Walk.getVert_length p] at h
    exact (by decide : ∀ a b : Fin 6, a ∈ ({2, 3} : Finset (Fin 6)) →
      b ∈ ({4, 5} : Finset (Fin 6)) → doubleStar6.Adj a b → False) u v hu hv h
  · have hp2 : p.length = 2 := by omega
    have h1 := p.adj_getVert_succ (by omega : 0 < p.length)
    have h2 := p.adj_getVert_succ (by omega : 1 < p.length)
    rw [SimpleGraph.Walk.getVert_zero] at h1
    rw [show p.getVert 2 = v by simpa [hp2] using SimpleGraph.Walk.getVert_length p] at h2
    exact (by decide : ∀ a b w : Fin 6, a ∈ ({2, 3} : Finset (Fin 6)) →
      b ∈ ({4, 5} : Finset (Fin 6)) →
      doubleStar6.Adj a w → doubleStar6.Adj w b → False) u v (p.getVert 1) hu hv h1 h2

/-- Global Ollivier–Ricci curvature of the simple random walk on `doubleStar6` satisfies
`κ ≤ -2 / 3`. -/
theorem ollivierRicci_doubleStar6_srwKernel_le :
    let _ : MeasurableSpace (Fin 6) := ⊤
    let P := doubleStar6.srwKernel doubleStar6_degree_pos
    ollivierRicci doubleStar6 P ≤ ((-2 / 3 : ℝ) : WithTop ℝ) := by
  classical
  intro _ P
  have h01 : doubleStar6.Adj 0 1 := by decide
  refine (ollivierRicci_le_pairOllivierRicci_of_adj doubleStar6 P h01).trans
    (WithTop.coe_le_coe.2 ?_)
  rw [pairOllivierRicci_of_adj doubleStar6 P h01]
  obtain ⟨w, hw, hweq⟩ := exists_isDiscreteCoupling_wassersteinGraphEDist_toReal_eq doubleStar6 P
    (fun _ _ h ↦ srwKernel_reachable doubleStar6 doubleStar6_degree_pos h) h01.reachable
  rw [hweq]
  let U : Finset (Fin 6) := {1, 2, 3}
  let V' : Finset (Fin 6) := {0, 4, 5}
  let A : Finset (Fin 6) := {2, 3}
  let B : Finset (Fin 6) := {4, 5}
  have hp0 : ∀ u : Fin 6, (P 0 {u}).toReal = if u ∈ U then 1 / 3 else 0 := fun u ↦ by
    have hiff : doubleStar6.Adj 0 u ↔ u ∈ U := by revert u; decide
    rw [SimpleGraph.srwKernel_apply_singleton, SimpleGraph.srwPMF_apply,
      (by decide : doubleStar6.degree 0 = 3)]
    simp only [hiff]; split_ifs <;> norm_num
  have hp1 : ∀ v : Fin 6, (P 1 {v}).toReal = if v ∈ V' then 1 / 3 else 0 := fun v ↦ by
    have hiff : doubleStar6.Adj 1 v ↔ v ∈ V' := by revert v; decide
    rw [SimpleGraph.srwKernel_apply_singleton, SimpleGraph.srwPMF_apply,
      (by decide : doubleStar6.degree 1 = 3)]
    simp only [hiff]; split_ifs <;> norm_num
  have hw_zero_left : ∀ u v : Fin 6, u ∉ U → w u v = 0 := fun u v hu ↦ by
    have hsum0 : ∑ v' : Fin 6, w u v' = 0 := by rw [hw.sum_snd u, hp0 u, ite_eq_right hu]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun v' _ ↦ hw.nonneg u v').1 hsum0 v
      (Finset.mem_univ v)
  have hw_zero_right : ∀ u v : Fin 6, v ∉ V' → w u v = 0 := fun u v hv ↦ by
    have hsum0 : ∑ u' : Fin 6, w u' v = 0 := by rw [hw.sum_fst v, hp1 v, ite_eq_right hv]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦ hw.nonneg u' v).1 hsum0 u
      (Finset.mem_univ u)
  have hsum_restrict : (∑ u : Fin 6, ∑ v : Fin 6, w u v * (doubleStar6.dist u v : ℝ)) =
      ∑ u ∈ U, ∑ v ∈ V', w u v * (doubleStar6.dist u v : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ U) fun u _ hu ↦
      Finset.sum_eq_zero fun v _ ↦ by simp [hw_zero_left u v hu]]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_subset (Finset.subset_univ V') fun v _ hv ↦
      by simp [hw_zero_right u v hv]).symm
  have hterm_ge : ∀ u ∈ U, ∀ v ∈ V',
      w u v + (if u ∈ A ∧ v ∈ B then 2 * w u v else 0) ≤ w u v * (doubleStar6.dist u v : ℝ) := by
    intro u hu v hv
    have hne : u ≠ v := fun h ↦
      (by decide : ∀ x : Fin 6, x ∈ U → x ∈ V' → False) u hu (h ▸ hv)
    have hdist1 : (1 : ℝ) ≤ doubleStar6.dist u v := by
      exact_mod_cast (doubleStar6_reachable u v).pos_dist_of_ne hne
    by_cases hab : u ∈ A ∧ v ∈ B
    · have hdist3 : (3 : ℝ) ≤ doubleStar6.dist u v :=
        Nat.cast_le.2 (doubleStar6_three_le_dist hab.1 hab.2)
      rw [ite_eq_left hab]; nlinarith [hw.nonneg u v]
    · rw [ite_eq_right hab, add_zero]; nlinarith [hw.nonneg u v]
  have hrow_U : ∀ u ∈ U, ∑ v ∈ V', w u v = 1 / 3 := fun u hu ↦ by
    rw [Finset.sum_subset (Finset.subset_univ V') fun v _ hv ↦ hw_zero_right u v hv,
      hw.sum_snd u, hp0 u, ite_eq_left hu]
  have hsum_one : ∑ u ∈ U, ∑ v ∈ V', w u v = 1 := by
    rw [Finset.sum_congr rfl hrow_U, Finset.sum_const, (by decide : U.card = 3), nsmul_eq_mul]
    norm_num
  have hAB_ge : (1 / 3 : ℝ) ≤ ∑ u ∈ A, ∑ v ∈ B, w u v := by
    have hA_total : ∑ u ∈ A, ∑ v ∈ V', w u v = 2 / 3 := by
      rw [Finset.sum_congr rfl fun u hu ↦ hrow_U u ((by decide : A ⊆ U) hu),
        Finset.sum_const, (by decide : A.card = 2), nsmul_eq_mul]
      norm_num
    have h0B : (0 : Fin 6) ∉ B := by decide
    have hsplit : ∑ u ∈ A, ∑ v ∈ V', w u v =
        (∑ u ∈ A, w u 0) + ∑ u ∈ A, ∑ v ∈ B, w u v := by
      change ∑ u ∈ A, ∑ v ∈ insert 0 B, w u v = _
      simp_rw [Finset.sum_insert h0B, Finset.sum_add_distrib]
    have hcol0 : ∑ u ∈ A, w u 0 ≤ 1 / 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        fun u _ _ ↦ hw.nonneg u 0).trans_eq
        (by rw [hw.sum_fst 0, hp1 0, ite_eq_left (by decide : (0 : Fin 6) ∈ V')])
    linarith
  have hbonus_ge : (2 / 3 : ℝ) ≤
      ∑ u ∈ U, ∑ v ∈ V', (if u ∈ A ∧ v ∈ B then 2 * w u v else 0) := by
    have hrew : (∑ u ∈ U, ∑ v ∈ V', (if u ∈ A ∧ v ∈ B then 2 * w u v else 0)) =
        2 * ∑ u ∈ A, ∑ v ∈ B, w u v := by
      rw [← Finset.sum_subset (by decide : A ⊆ U) fun u _ hu ↦
        Finset.sum_eq_zero fun v _ ↦ ite_eq_right fun h ↦ hu h.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_subset (by decide : B ⊆ V') fun v _ hv ↦ ite_eq_right fun h ↦ hv h.2,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ ite_eq_left ⟨hu, hv⟩
    linarith
  have hS_ge : (5 / 3 : ℝ) ≤ ∑ u : Fin 6, ∑ v : Fin 6, w u v * (doubleStar6.dist u v : ℝ) := by
    have hsum_le := Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hterm_ge u hu v hv
    simp_rw [Finset.sum_add_distrib] at hsum_le
    linarith [hsum_restrict]
  linarith

/-- **Negative curvature example:** the simple random walk on the 6-vertex double star
`doubleStar6` has global Ollivier–Ricci curvature `κ ≤ -2 / 3 < 0` on a nontrivial finite
graph. -/
theorem exists_neg_ollivierRicci_finSix :
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (_ : MeasurableSpace V)
      (_ : MeasurableSingletonClass V) (G : SimpleGraph V) (P : Kernel V V)
      (_ : IsMarkovKernel P),
      ollivierRicci G P ≤ ((-2 / 3 : ℝ) : WithTop ℝ) ∧ ollivierRicci G P < 0 := by
  let _ : MeasurableSpace (Fin 6) := ⊤
  refine ⟨Fin 6, inferInstance, inferInstance, ⊤, inferInstance, doubleStar6,
    doubleStar6.srwKernel doubleStar6_degree_pos, inferInstance,
    ollivierRicci_doubleStar6_srwKernel_le, ?_⟩
  exact lt_of_le_of_lt ollivierRicci_doubleStar6_srwKernel_le
    (WithTop.coe_lt_coe.2 (by norm_num))

end SimpleRandomWalkAndWitnesses

end ProbabilityTheory.Kernel
