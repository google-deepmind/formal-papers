module

public import PaperLib.Combinatorics.GraphCurvature.WeightedForman
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.OrderClosed
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Weighted Lin–Lu–Yau Ricci Curvature on Simple Graphs

Normalized edge-weighted Lin–Lu–Yau Ricci curvature on locally finite simple graphs in the
framework of Münch and Wojciechowski (2019), *Adv. Math.* 356, 106759, together with Lin, Lu, and
Yau (2011), *Tohoku Math. J.* 63(4), 605–627, and Bourne, Cushing, Liu, Münch, and Peyerimhoff
(2018), *SIAM J. Discrete Math.* 32(2), 1408–1424.

## Main declarations

* `SimpleGraph.IsPosEdgeSetWeight`, `SimpleGraph.edgeWeightFun`, `SimpleGraph.edgeWeightedDegree`,
  `SimpleGraph.normWeightedLaplacian`: edge-set weights, weighted degrees, and normalized Laplacian.
* `SimpleGraph.weightedLazyWalk`, `SimpleGraph.IsFiniteGraphCoupling`,
  `SimpleGraph.graphKantorovichDist`, `SimpleGraph.weightedIdlenessRicci`,
  `SimpleGraph.weightedLinLuYau`, `SimpleGraph.edgeWeightedLinLuYau`: primal `α`-lazy walk,
  `1`-Wasserstein distance, idleness curvature, and weighted Lin–Lu–Yau curvature.
* `SimpleGraph.weightedIdlenessRicci_div_eq_sInf`,
  `SimpleGraph.tendsto_weightedIdlenessRicci_div_nhdsWithin`,
  `SimpleGraph.weightedLinLuYau_eq_sInf_adj`, `SimpleGraph.weightedLinLuYau_eq_sInf_dist`,
  `SimpleGraph.exists_optimal_potential_weightedLinLuYau`, `SimpleGraph.weightedLinLuYau_const_one`:
  Münch–Wojciechowski limit-free duality and agreement with `SimpleGraph.linLuYauRicci`.
* `SimpleGraph.weightedLinLuYau_smul`, `SimpleGraph.edgeWeightedLinLuYau_smul`,
  `SimpleGraph.Iso.weightedLinLuYau_eq`, `SimpleGraph.Iso.edgeWeightedLinLuYau_eq`,
  `SimpleGraph.locallyLipschitzOn_edgeWeightedLinLuYau`,
  `SimpleGraph.continuousOn_edgeWeightedLinLuYau`: scale/isomorphism invariance and regularity.

## References

* Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*,
  arXiv:2609.12125 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators NNReal ENNReal

namespace SimpleGraph

/-! ### 1. Positive Edge-Set Weights, Weighted Degrees, and Normalized Weighted Laplacian -/

section EdgeSetWeights

variable {V : Type*}

/-- A real-valued weight `w : G.edgeSet → ℝ` on the undirected edges of `G` is positive if
`0 < w e` for every edge `e : G.edgeSet`. -/
def IsPosEdgeSetWeight (G : SimpleGraph V) (w : G.edgeSet → ℝ) : Prop := ∀ e : G.edgeSet, 0 < w e

lemma isPosEdgeSetWeight_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    G.IsPosEdgeSetWeight w = ∀ e : G.edgeSet, 0 < w e := by rfl

@[simp, grind =] lemma isPosEdgeSetWeight_iff (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    G.IsPosEdgeSetWeight w ↔ ∀ e : G.edgeSet, 0 < w e := Iff.rfl

lemma IsPosEdgeSetWeight.pos {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (e : G.edgeSet) : 0 < w e := hw e

lemma IsPosEdgeSetWeight.nonneg {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (e : G.edgeSet) : 0 ≤ w e := (hw e).le

/-- Any strictly positive constant function on `G.edgeSet` is a positive edge-set weight. -/
theorem isPosEdgeSetWeight_const (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) :
    G.IsPosEdgeSetWeight (fun _ ↦ c) := fun _ ↦ hc

/-- Scaling a positive edge-set weight by a positive scalar yields a positive edge-set weight. -/
theorem IsPosEdgeSetWeight.smul {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) {c : ℝ} (hc : 0 < c) : G.IsPosEdgeSetWeight (c • w) :=
  fun e ↦ mul_pos hc (hw e)

/-- The symmetric adjacency weight function `V → V → ℝ` induced by `w : G.edgeSet → ℝ`, equal
to `w ⟨s(x, y), h⟩` when `G.Adj x y` and `0` otherwise. -/
noncomputable def edgeWeightFun (G : SimpleGraph V) (w : G.edgeSet → ℝ) (x y : V) : ℝ :=
  @dite ℝ (G.Adj x y) (Classical.propDecidable _) (fun h ↦ w ⟨s(x, y), h⟩) (fun _ ↦ 0)

lemma edgeWeightFun_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (x y : V) :
    G.edgeWeightFun w x y =
      @dite ℝ (G.Adj x y) (Classical.propDecidable _) (fun h ↦ w ⟨s(x, y), h⟩) (fun _ ↦ 0) := by
  rfl

@[simp, grind =] lemma edgeWeightFun_of_adj (G : SimpleGraph V) (w : G.edgeSet → ℝ) {x y : V}
    (h : G.Adj x y) : G.edgeWeightFun w x y = w ⟨s(x, y), h⟩ := by simp [edgeWeightFun, h]

@[simp, grind =] lemma edgeWeightFun_of_not_adj (G : SimpleGraph V) (w : G.edgeSet → ℝ) {x y : V}
    (h : ¬ G.Adj x y) : G.edgeWeightFun w x y = 0 := by simp [edgeWeightFun, h]

lemma edgeWeightFun_self (G : SimpleGraph V) (w : G.edgeSet → ℝ) (x : V) :
    G.edgeWeightFun w x x = 0 := G.edgeWeightFun_of_not_adj w (G.loopless.irrefl x)

lemma edgeWeightFun_symm (G : SimpleGraph V) (w : G.edgeSet → ℝ) (x y : V) :
    G.edgeWeightFun w x y = G.edgeWeightFun w y x := by
  by_cases h : G.Adj x y
  · rw [G.edgeWeightFun_of_adj w h, G.edgeWeightFun_of_adj w h.symm]; congr 1
    exact Subtype.ext Sym2.eq_swap
  · rw [G.edgeWeightFun_of_not_adj w h, G.edgeWeightFun_of_not_adj w (fun hyx ↦ h hyx.symm)]

lemma edgeWeightFun_smul (G : SimpleGraph V) (c : ℝ) (w : G.edgeSet → ℝ) (x y : V) :
    G.edgeWeightFun (c • w) x y = c * G.edgeWeightFun w x y := by
  by_cases h : G.Adj x y <;> simp [h]

lemma edgeWeightFun_const_one (G : SimpleGraph V) {x y : V} (h : G.Adj x y) :
    G.edgeWeightFun (fun _ ↦ 1) x y = 1 := by simp [h]

lemma edgeWeightFun_pos {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) {x y : V} (h : G.Adj x y) : 0 < G.edgeWeightFun w x y := by
  rw [G.edgeWeightFun_of_adj w h]; exact hw ⟨s(x, y), h⟩

lemma edgeWeightFun_nonneg {G : SimpleGraph V} {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (x y : V) : 0 ≤ G.edgeWeightFun w x y := by
  by_cases h : G.Adj x y
  · exact (edgeWeightFun_pos hw h).le
  · simp [h]

/-- `G.edgeWeightFun w` is a positive symmetric edge weight in the sense of
`SimpleGraph.IsPosEdgeWeight` if and only if `w` is a positive edge-set weight. -/
theorem isPosEdgeWeight_edgeWeightFun_iff (G : SimpleGraph V) (w : G.edgeSet → ℝ) :
    G.IsPosEdgeWeight (G.edgeWeightFun w) ↔ G.IsPosEdgeSetWeight w := by
  rw [isPosEdgeWeight_iff, isPosEdgeSetWeight_iff]
  refine ⟨fun h ⟨e, he⟩ ↦ ?_,
    fun h ↦ ⟨fun x y hxy ↦ by rw [G.edgeWeightFun_of_adj w hxy]; exact h _,
      G.edgeWeightFun_symm w⟩⟩
  induction e using Sym2.ind with | _ x y => simpa [G.edgeWeightFun_of_adj w he] using h.1 x y he

/-- The weighted degree `d_x^w = ∑_{y ∈ N_G(x)} w(x, y)` of a vertex `x`. -/
noncomputable def edgeWeightedDegree (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (x : V) : ℝ := ∑ y ∈ G.neighborFinset x, G.edgeWeightFun w x y

lemma edgeWeightedDegree_def (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) (x : V) :
    G.edgeWeightedDegree w x = ∑ y ∈ G.neighborFinset x, G.edgeWeightFun w x y := by rfl

lemma edgeWeightedDegree_nonneg {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) (x : V) : 0 ≤ G.edgeWeightedDegree w x :=
  Finset.sum_nonneg fun y _ ↦ edgeWeightFun_nonneg hw x y

lemma edgeWeightFun_le_edgeWeightedDegree {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (h : G.Adj x y) :
    G.edgeWeightFun w x y ≤ G.edgeWeightedDegree w x :=
  Finset.single_le_sum (fun z _ ↦ edgeWeightFun_nonneg hw x z) ((G.mem_neighborFinset x y).2 h)

lemma edgeWeightedDegree_pos_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (h : G.Adj x y) :
    0 < G.edgeWeightedDegree w x :=
  lt_of_lt_of_le (edgeWeightFun_pos hw h) (edgeWeightFun_le_edgeWeightedDegree hw h)

lemma edgeWeightedDegree_pos_of_degree_pos {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x : V} (hdeg : 0 < G.degree x) :
    0 < G.edgeWeightedDegree w x := by
  obtain ⟨y, hy⟩ : (G.neighborFinset x).Nonempty := by
    rwa [← Finset.card_pos, G.card_neighborFinset_eq_degree]
  exact edgeWeightedDegree_pos_of_adj hw ((G.mem_neighborFinset x y).1 hy)

lemma edgeWeightedDegree_smul (G : SimpleGraph V) [G.LocallyFinite] (c : ℝ) (w : G.edgeSet → ℝ)
    (x : V) : G.edgeWeightedDegree (c • w) x = c * G.edgeWeightedDegree w x := by
  simp only [edgeWeightedDegree_def, edgeWeightFun_smul, Finset.mul_sum]

lemma edgeWeightedDegree_const_one (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    G.edgeWeightedDegree (fun _ ↦ 1) x = (G.degree x : ℝ) := by
  rw [edgeWeightedDegree_def, ← G.card_neighborFinset_eq_degree]
  exact (Finset.sum_congr rfl fun y hy ↦
    G.edgeWeightFun_const_one ((G.mem_neighborFinset x y).1 hy)).trans (by simp)

/-- The normalized weighted graph Laplacian
`Δ_w f(x) = (d_x^w)⁻¹ ∑_{z ∈ N_G(x)} w(x, z) (f(z) - f(x))`. -/
noncomputable def normWeightedLaplacian (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (G.edgeWeightedDegree w x)⁻¹ * ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * (f z - f x)

lemma normWeightedLaplacian_def (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (f : V → ℝ) (x : V) :
    G.normWeightedLaplacian w f x =
      (G.edgeWeightedDegree w x)⁻¹ *
        ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * (f z - f x) := by rfl

lemma normWeightedLaplacian_smul (G : SimpleGraph V) [G.LocallyFinite]
    {c : ℝ} (hc : c ≠ 0) (w : G.edgeSet → ℝ) (f : V → ℝ) (x : V) :
    G.normWeightedLaplacian (c • w) f x = G.normWeightedLaplacian w f x := by
  set S := ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * (f z - f x)
  rw [normWeightedLaplacian_def, normWeightedLaplacian_def, edgeWeightedDegree_smul, mul_inv_rev,
    show ∑ z ∈ G.neighborFinset x, G.edgeWeightFun (c • w) x z * (f z - f x) = c * S by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [edgeWeightFun_smul, mul_assoc],
    show (G.edgeWeightedDegree w x)⁻¹ * c⁻¹ * (c * S) =
      (G.edgeWeightedDegree w x)⁻¹ * ((c⁻¹ * c) * S) by ring, inv_mul_cancel₀ hc, one_mul]

lemma normWeightedLaplacian_const_one (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) (x : V) :
    G.normWeightedLaplacian (fun _ ↦ 1) f x = G.rwDriftLaplacian f x := by
  rw [normWeightedLaplacian_def, rwDriftLaplacian_def, edgeWeightedDegree_const_one]
  congr 1; exact Finset.sum_congr rfl fun z hz ↦ by
    rw [G.edgeWeightFun_const_one ((G.mem_neighborFinset x z).1 hz), one_mul]

lemma normWeightedLaplacian_add_const (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (f : V → ℝ) (c : ℝ) (x : V) :
    G.normWeightedLaplacian w (fun z ↦ f z + c) x = G.normWeightedLaplacian w f x := by
  simp only [normWeightedLaplacian_def, add_sub_add_right_eq_sub]

lemma normWeightedLaplacian_neg (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (f : V → ℝ) (x : V) :
    G.normWeightedLaplacian w (-f) x = -G.normWeightedLaplacian w f x := by
  simp only [normWeightedLaplacian_def, Pi.neg_apply]; rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma normWeightedLaplacian_eq_avg_sub {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (f : V → ℝ) {x : V} (hd : G.edgeWeightedDegree w x ≠ 0) :
    G.normWeightedLaplacian w f x =
      (G.edgeWeightedDegree w x)⁻¹ *
        (∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * f z) - f x := by
  rw [normWeightedLaplacian_def,
    show ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * (f z - f x) =
      (∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * f z) - G.edgeWeightedDegree w x * f x by
      rw [edgeWeightedDegree_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

end EdgeSetWeights

/-! ### 2. Weighted `α`-Lazy Walk, `1`-Wasserstein Distance, and Weighted Lin–Lu–Yau Curvature -/

section PrimalCurvature

variable {V : Type*}

/-- The weighted `α`-lazy random walk `μ_x^{α, w}` centered at `x`. -/
noncomputable def weightedLazyWalk (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x z : V) : ℝ :=
  @dite ℝ (z = x) (Classical.propDecidable _) (fun _ ↦ α) fun _ ↦
    @dite ℝ (G.Adj x z) (Classical.propDecidable _)
      (fun _ ↦ (1 - α) * G.edgeWeightFun w x z / G.edgeWeightedDegree w x) (fun _ ↦ 0)

lemma weightedLazyWalk_def (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x z : V) :
    G.weightedLazyWalk w α x z =
      @dite ℝ (z = x) (Classical.propDecidable _) (fun _ ↦ α) fun _ ↦
        @dite ℝ (G.Adj x z) (Classical.propDecidable _)
          (fun _ ↦ (1 - α) * G.edgeWeightFun w x z / G.edgeWeightedDegree w x) (fun _ ↦ 0) := by
  rfl

@[simp, grind =] lemma weightedLazyWalk_self (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x : V) : G.weightedLazyWalk w α x x = α := by
  simp [weightedLazyWalk]

@[simp, grind =] lemma weightedLazyWalk_of_adj (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) {x z : V} (h : G.Adj x z) :
    G.weightedLazyWalk w α x z = (1 - α) * G.edgeWeightFun w x z / G.edgeWeightedDegree w x := by
  simp [weightedLazyWalk, h, h.ne.symm]

@[simp, grind =] lemma weightedLazyWalk_of_ne_of_not_adj (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) {x z : V} (hne : z ≠ x) (hnadj : ¬ G.Adj x z) :
    G.weightedLazyWalk w α x z = 0 := by simp [weightedLazyWalk, hne, hnadj]

lemma weightedLazyWalk_eq_zero_of_notMem (G : SimpleGraph V) [G.LocallyFinite] [DecidableEq V]
    (w : G.edgeSet → ℝ) (α : ℝ) (x z : V) (hz : z ∉ insert x (G.neighborFinset x)) :
    G.weightedLazyWalk w α x z = 0 := by
  simp only [Finset.mem_insert, G.mem_neighborFinset, not_or] at hz
  exact G.weightedLazyWalk_of_ne_of_not_adj w α hz.1 hz.2

lemma weightedLazyWalk_nonneg {G : SimpleGraph V} [G.LocallyFinite] {w : G.edgeSet → ℝ}
    (hw : G.IsPosEdgeSetWeight w) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x z : V) :
    0 ≤ G.weightedLazyWalk w α x z := by
  by_cases hzx : z = x
  · subst hzx; simpa using hα.1
  · by_cases hadj : G.Adj x z
    · rw [G.weightedLazyWalk_of_adj w α hadj]
      exact div_nonneg (mul_nonneg (sub_nonneg.2 hα.2) (edgeWeightFun_nonneg hw x z))
        (edgeWeightedDegree_nonneg hw x)
    · rw [G.weightedLazyWalk_of_ne_of_not_adj w α hzx hadj]

lemma sum_weightedLazyWalk_insert_neighborFinset {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) (α : ℝ) {x : V}
    (hdeg : 0 < G.degree x) :
    ∑ z ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x z = 1 := by
  have hd := (edgeWeightedDegree_pos_of_degree_pos hw hdeg).ne'
  rw [Finset.sum_insert (by simp), weightedLazyWalk_self,
    show ∑ z ∈ G.neighborFinset x, G.weightedLazyWalk w α x z = 1 - α by
      rw [show ∑ z ∈ G.neighborFinset x, G.weightedLazyWalk w α x z =
        (1 - α) * (∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z) / G.edgeWeightedDegree w x by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun z hz ↦
          G.weightedLazyWalk_of_adj w α ((G.mem_neighborFinset x z).1 hz),
        ← edgeWeightedDegree_def, mul_div_cancel_right₀ _ hd]]
  ring

lemma weightedLazyWalk_smul (G : SimpleGraph V) [G.LocallyFinite]
    {c : ℝ} (hc : c ≠ 0) (w : G.edgeSet → ℝ) (α : ℝ) (x z : V) :
    G.weightedLazyWalk (c • w) α x z = G.weightedLazyWalk w α x z := by
  by_cases hzx : z = x
  · subst hzx; simp
  · by_cases hadj : G.Adj x z
    · rw [G.weightedLazyWalk_of_adj (c • w) α hadj, G.weightedLazyWalk_of_adj w α hadj,
        edgeWeightFun_smul, edgeWeightedDegree_smul, mul_left_comm, mul_div_mul_left _ _ hc]
    · rw [G.weightedLazyWalk_of_ne_of_not_adj (c • w) α hzx hadj,
        G.weightedLazyWalk_of_ne_of_not_adj w α hzx hadj]

/-- A finitely supported transport coupling `π : V → V → ℝ` with marginals `μ, ν : V → ℝ`. -/
structure IsFiniteGraphCoupling (μ ν : V → ℝ) (π : V → V → ℝ) : Prop where
  /-- Pointwise nonnegativity of transport weights. -/
  nonneg : ∀ u v, 0 ≤ π u v
  /-- Row sums reproduce `μ`. -/
  row_sum : ∀ u, HasSum (fun v ↦ π u v) (μ u)
  /-- Column sums reproduce `ν`. -/
  col_sum : ∀ v, HasSum (fun u ↦ π u v) (ν v)
  /-- Finite support on `V × V`. -/
  finite_support : (Function.support (Function.uncurry π)).Finite

@[simp, grind =] lemma isFiniteGraphCoupling_iff (μ ν : V → ℝ) (π : V → V → ℝ) :
    IsFiniteGraphCoupling μ ν π ↔
      (∀ u v, 0 ≤ π u v) ∧ (∀ u, HasSum (fun v ↦ π u v) (μ u)) ∧
      (∀ v, HasSum (fun u ↦ π u v) (ν v)) ∧ (Function.support (Function.uncurry π)).Finite :=
  ⟨fun h ↦ ⟨h.nonneg, h.row_sum, h.col_sum, h.finite_support⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

private lemma IsFiniteGraphCoupling.symm {μ ν : V → ℝ} {π : V → V → ℝ}
    (h : IsFiniteGraphCoupling μ ν π) : IsFiniteGraphCoupling ν μ (fun v u ↦ π u v) :=
  ⟨fun _ _ ↦ h.nonneg _ _, h.col_sum, h.row_sum,
    (h.finite_support.image Prod.swap).subset fun p hp ↦ ⟨(p.2, p.1), hp, rfl⟩⟩

/-- The `1`-Wasserstein transport distance between `μ, ν : V → ℝ` for `G.dist`. -/
noncomputable def graphKantorovichDist (G : SimpleGraph V) (μ ν : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ π : V → V → ℝ, IsFiniteGraphCoupling μ ν π ∧
    r = ∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2}

lemma graphKantorovichDist_def (G : SimpleGraph V) (μ ν : V → ℝ) :
    G.graphKantorovichDist μ ν =
      sInf {r : ℝ | ∃ π : V → V → ℝ, IsFiniteGraphCoupling μ ν π ∧
        r = ∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2} := by rfl

lemma graphKantorovichDist_comm (G : SimpleGraph V) (μ ν : V → ℝ) :
    G.graphKantorovichDist μ ν = G.graphKantorovichDist ν μ := by
  have hsub (a b : V → ℝ) :
      {r : ℝ | ∃ π, IsFiniteGraphCoupling a b π ∧
        r = ∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2} ⊆
      {r : ℝ | ∃ π, IsFiniteGraphCoupling b a π ∧
        r = ∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2} := by
    rintro _ ⟨π, hπ, rfl⟩
    refine ⟨fun v u ↦ π u v, hπ.symm, ?_⟩
    rw [← (Equiv.prodComm V V).tsum_eq]; congr 1; ext p; simp [G.dist_comm]
  rw [graphKantorovichDist_def, graphKantorovichDist_def,
    Set.Subset.antisymm (hsub μ ν) (hsub ν μ)]

/-- The weighted `α`-idleness Ollivier–Ricci curvature
`κ_α^w(x, y) = 1 - W_1(μ_x^{α, w}, μ_y^{α, w})`. -/
noncomputable def weightedIdlenessRicci (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x y : V) : ℝ :=
  1 - G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y)

lemma weightedIdlenessRicci_def (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x y : V) :
    G.weightedIdlenessRicci w α x y =
      1 - G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) := by rfl

lemma weightedIdlenessRicci_comm (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (α : ℝ) (x y : V) :
    G.weightedIdlenessRicci w α x y = G.weightedIdlenessRicci w α y x := by
  rw [weightedIdlenessRicci_def, weightedIdlenessRicci_def, graphKantorovichDist_comm]

lemma weightedIdlenessRicci_smul (G : SimpleGraph V) [G.LocallyFinite]
    {c : ℝ} (hc : c ≠ 0) (w : G.edgeSet → ℝ) (α : ℝ) (x y : V) :
    G.weightedIdlenessRicci (c • w) α x y = G.weightedIdlenessRicci w α x y := by
  simp only [weightedIdlenessRicci_def, funext (G.weightedLazyWalk_smul hc w α x),
    funext (G.weightedLazyWalk_smul hc w α y)]

/-- The weighted Lin–Lu–Yau curvature
`κ_LLY^w(x, y) = lim_{α → 1⁻} κ_α^w(x, y) / (1 - α)`. -/
noncomputable def weightedLinLuYau (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (x y : V) : ℝ :=
  Filter.limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
    (fun α ↦ G.weightedIdlenessRicci w α x y / (1 - α))

lemma weightedLinLuYau_def (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (x y : V) :
    G.weightedLinLuYau w x y = Filter.limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (fun α ↦ G.weightedIdlenessRicci w α x y / (1 - α)) := by rfl

/-- Symmetry of weighted Lin–Lu–Yau curvature in its two vertex arguments. -/
theorem weightedLinLuYau_comm (G : SimpleGraph V) [G.LocallyFinite] (w : G.edgeSet → ℝ) (x y : V) :
    G.weightedLinLuYau w x y = G.weightedLinLuYau w y x := by
  simp only [weightedLinLuYau_def, weightedIdlenessRicci_comm]

/-- Weighted Lin–Lu–Yau curvature evaluated on an undirected edge `e : G.edgeSet`. -/
noncomputable def edgeWeightedLinLuYau (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (e : G.edgeSet) : ℝ :=
  Sym2.lift ⟨G.weightedLinLuYau w, fun x y ↦ G.weightedLinLuYau_comm w x y⟩ e.val

lemma edgeWeightedLinLuYau_def (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) (e : G.edgeSet) :
    G.edgeWeightedLinLuYau w e =
      Sym2.lift ⟨G.weightedLinLuYau w, fun x y ↦ G.weightedLinLuYau_comm w x y⟩ e.val := by rfl

@[simp, grind =] lemma edgeWeightedLinLuYau_mk (G : SimpleGraph V) [G.LocallyFinite]
    (w : G.edgeSet → ℝ) {x y : V} (h : G.Adj x y) :
    G.edgeWeightedLinLuYau w ⟨s(x, y), h⟩ = G.weightedLinLuYau w x y := by rfl

/-- Scale invariance of weighted Lin–Lu–Yau curvature on vertex pairs. -/
theorem weightedLinLuYau_smul (G : SimpleGraph V) [G.LocallyFinite]
    {c : ℝ} (hc : c ≠ 0) (w : G.edgeSet → ℝ) (x y : V) :
    G.weightedLinLuYau (c • w) x y = G.weightedLinLuYau w x y := by
  simp only [weightedLinLuYau_def, weightedIdlenessRicci_smul G hc]

/-- Scale invariance of weighted Lin–Lu–Yau curvature on undirected edges. -/
theorem edgeWeightedLinLuYau_smul (G : SimpleGraph V) [G.LocallyFinite]
    {c : ℝ} (hc : c ≠ 0) (w : G.edgeSet → ℝ) (e : G.edgeSet) :
    G.edgeWeightedLinLuYau (c • w) e = G.edgeWeightedLinLuYau w e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y => exact G.weightedLinLuYau_smul hc w x y

end PrimalCurvature

/-! ### 3. Münch–Wojciechowski Limit-Free Duality -/

section Duality

variable {V : Type*}

private lemma coupling_eq_zero_left {μ ν : V → ℝ} {π : V → V → ℝ}
    (hπ : IsFiniteGraphCoupling μ ν π) {u : V} (hu : μ u = 0) (v : V) : π u v = 0 := by
  classical
  have hs := hπ.row_sum u; rw [hu] at hs
  exact le_antisymm
    (hasSum_le (f := fun z ↦ if z = v then π u v else 0) (g := fun z ↦ π u z)
      (fun z ↦ by by_cases h : z = v <;> simp [h, hπ.nonneg]) (hasSum_ite_eq v _) hs)
    (hπ.nonneg u v)

private lemma coupling_row_sum {μ ν : V → ℝ} {π : V → V → ℝ} {S₂ : Finset V}
    (hπ : IsFiniteGraphCoupling μ ν π) (h₂ : ∀ v, v ∉ S₂ → ν v = 0) (u : V) :
    ∑ v ∈ S₂, π u v = μ u :=
  (hasSum_sum_of_ne_finset_zero fun v hv ↦
    coupling_eq_zero_left hπ.symm (h₂ v hv) u).unique (hπ.row_sum u)

private lemma tsum_coupling_eq_finset_sum {μ ν : V → ℝ} {π : V → V → ℝ} {S₁ S₂ : Finset V}
    (hπ : IsFiniteGraphCoupling μ ν π) (h₁ : ∀ u, u ∉ S₁ → μ u = 0)
    (h₂ : ∀ v, v ∉ S₂ → ν v = 0) (F : V → V → ℝ) :
    (∑' p : V × V, F p.1 p.2 * π p.1 p.2) = ∑ u ∈ S₁, ∑ v ∈ S₂, F u v * π u v := by
  rw [tsum_eq_sum (s := S₁ ×ˢ S₂), Finset.sum_product]
  intro p hp
  rcases not_and_or.1 (Finset.mem_product.not.1 hp) with h | h
  · simp [coupling_eq_zero_left hπ (h₁ p.1 h) p.2]
  · simp [coupling_eq_zero_left hπ.symm (h₂ p.2 h) p.1]

private lemma exists_optimal_coupling_lazyWalk {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x y : V} (hxy : G.Adj x y) :
    let S₁ := insert x (G.neighborFinset x)
    let S₂ := insert y (G.neighborFinset y)
    ∃ (π : V → V → ℝ) (φ : S₁ → ℝ) (ψ : S₂ → ℝ),
      IsFiniteGraphCoupling (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) π ∧
      (∀ u : S₁, ∀ v : S₂, φ u + ψ v ≤ (G.dist u.val v.val : ℝ)) ∧
      (∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2) =
        G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) ∧
      G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) =
        ∑ u : S₁, G.weightedLazyWalk w α x u.val * φ u +
          ∑ v : S₂, G.weightedLazyWalk w α y v.val * ψ v := by
  intro S₁ S₂
  set μ := G.weightedLazyWalk w α x; set ν := G.weightedLazyWalk w α y
  have h₁_nn := G.weightedLazyWalk_nonneg hw hα x; have h₂_nn := G.weightedLazyWalk_nonneg hw hα y
  have h₁_z := G.weightedLazyWalk_eq_zero_of_notMem w α x
  have h₂_z := G.weightedLazyWalk_eq_zero_of_notMem w α y
  have h₁_s := G.sum_weightedLazyWalk_insert_neighborFinset hw α (G.degree_pos_of_adj hxy)
  have h₂_s := G.sum_weightedLazyWalk_insert_neighborFinset hw α (G.degree_pos_of_adj hxy.symm)
  let mkP (S : Finset V) (ρ : V → ℝ) (hnn : ∀ u, 0 ≤ ρ u) (hs : ∑ u ∈ S, ρ u = 1) : PMF S :=
    PMF.ofFintype (fun u : S ↦ ENNReal.ofReal (ρ u.val)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hnn u.val, Finset.sum_coe_sort S, hs,
        ENNReal.ofReal_one]
  let p₁ := mkP S₁ μ h₁_nn h₁_s; let p₂ := mkP S₂ ν h₂_nn h₂_s
  have hp₁ (u : S₁) : (p₁ u).toReal = μ u.val := ENNReal.toReal_ofReal (h₁_nn u.val)
  have hp₂ (v : S₂) : (p₂ v).toReal = ν v.val := ENNReal.toReal_ofReal (h₂_nn v.val)
  let c : S₁ × S₂ → ℝ := fun q ↦ (G.dist q.1.val q.2.val : ℝ)
  obtain ⟨A, φ, ψ, hAmin, hfeas, hduality⟩ := TauCeti.exists_cost_eq_finiteDualValue c p₁ p₂
  let πopt : V → V → ℝ := fun u v ↦
    if hu : u ∈ S₁ then if hv : v ∈ S₂ then A.toRealFun (⟨u, hu⟩, ⟨v, hv⟩) else 0 else 0
  have hπopt : IsFiniteGraphCoupling μ ν πopt := by
    refine ⟨fun u v ↦ by dsimp only [πopt]; split_ifs <;> [exact A.toRealFun_nonneg _; rfl; rfl],
      fun u ↦ ?_, fun v ↦ ?_, (S₁ ×ˢ S₂).finite_toSet.subset fun p hp ↦ ?_⟩
    · by_cases hu : u ∈ S₁
      · rw [← show ∑ v ∈ S₂, πopt u v = μ u by
          rw [← Finset.sum_coe_sort S₂, ← hp₁ ⟨u, hu⟩, ← A.sum_toRealFun_row ⟨u, hu⟩]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [πopt, hu, v.property]]
        exact hasSum_sum_of_ne_finset_zero fun v hv ↦ by simp [πopt, hu, hv]
      · rw [show μ u = 0 from h₁_z u hu]; convert hasSum_zero with v; simp [πopt, hu]
    · by_cases hv : v ∈ S₂
      · rw [← show ∑ u ∈ S₁, πopt u v = ν v by
          rw [← Finset.sum_coe_sort S₁, ← hp₂ ⟨v, hv⟩, ← A.sum_toRealFun_col ⟨v, hv⟩]
          exact Finset.sum_congr rfl fun u _ ↦ by simp [πopt, u.property, hv]]
        exact hasSum_sum_of_ne_finset_zero fun u hu ↦ by simp [πopt, hu]
      · rw [show ν v = 0 from h₂_z v hv]; convert hasSum_zero with u
        by_cases hu : u ∈ S₁ <;> simp [πopt, hu, hv]
    · simp only [Function.mem_support, Function.uncurry, πopt] at hp
      rw [Finset.mem_coe, Finset.mem_product]; by_contra h
      rcases not_and_or.1 h with h1 | h2
      · simp [h1] at hp
      · by_cases hu : p.1 ∈ S₁ <;> simp [hu, h2] at hp
  have hcost : (∑' p : V × V, (G.dist p.1 p.2 : ℝ) * πopt p.1 p.2) = A.cost c := by
    rw [tsum_coupling_eq_finset_sum hπopt h₁_z h₂_z (fun u v ↦ (G.dist u v : ℝ)),
      A.cost_def, Fintype.sum_prod_type, ← Finset.sum_coe_sort S₁]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.sum_coe_sort S₂]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [πopt, c, u.property, v.property]
  have hW : G.graphKantorovichDist μ ν = A.cost c := IsLeast.csInf_eq
    ⟨⟨πopt, hπopt, hcost.symm⟩, fun _ ⟨π, hπ, hr⟩ ↦ by
      subst hr
      have hmem : (fun q : S₁ × S₂ ↦ π q.1.val q.2.val) ∈ TauCeti.RealPlans p₁ p₂ :=
        ⟨fun q ↦ hπ.nonneg q.1.val q.2.val,
          fun u ↦ by rw [hp₁ u, Finset.sum_coe_sort S₂ (π u.val)]; exact coupling_row_sum hπ h₂_z _,
          fun v ↦ by
            rw [hp₂ v, Finset.sum_coe_sort S₁ (π · v.val)]; exact coupling_row_sum hπ.symm h₁_z _⟩
      have hB := hAmin (TauCeti.TransportMatrix.ofRealFun hmem)
      rw [TauCeti.TransportMatrix.cost_ofRealFun, Fintype.sum_prod_type] at hB
      rw [tsum_coupling_eq_finset_sum hπ h₁_z h₂_z (fun u v ↦ (G.dist u v : ℝ))]
      refine hB.trans_eq ?_
      rw [← Finset.sum_coe_sort S₁]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_coe_sort S₂]⟩
  exact ⟨πopt, φ, ψ, hπopt, hfeas, hcost.trans hW.symm, by
    rw [hW, hduality, TauCeti.finiteDualValue_def]; simp only [hp₁, hp₂]⟩

private lemma abs_sub_le_walk_length {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hab _ ih =>
    have htri : |f a - f c| ≤ |f a - f b| + |f b - f c| := by
      rw [show f a - f c = (f a - f b) + (f b - f c) by ring]; exact abs_add_le _ _
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hf a b hab]

private lemma abs_sub_le_dist_of_reachable {G : SimpleGraph V} {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {u v : V} (hr : G.Reachable u v) :
    |f u - f v| ≤ (G.dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist; exact hp ▸ abs_sub_le_walk_length hf p

private lemma sum_weightedLazyWalk_mul_eq {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) (α : ℝ) (f : V → ℝ) {x : V}
    (hdeg : 0 < G.degree x) :
    ∑ z ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x z * f z =
      f x + (1 - α) * G.normWeightedLaplacian w f x := by
  rw [Finset.sum_insert (by simp), weightedLazyWalk_self,
    normWeightedLaplacian_eq_avg_sub f (edgeWeightedDegree_pos_of_degree_pos hw hdeg).ne',
    show ∑ z ∈ G.neighborFinset x, G.weightedLazyWalk w α x z * f z =
      (1 - α) * ((G.edgeWeightedDegree w x)⁻¹ *
        ∑ z ∈ G.neighborFinset x, G.edgeWeightFun w x z * f z) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun z hz ↦ by
        rw [G.weightedLazyWalk_of_adj w α ((G.mem_neighborFinset x z).1 hz), div_eq_inv_mul]; ring]
  ring

private lemma weak_duality_weightedLazyWalk {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x y : V} (hxy : G.Adj x y) {f : V → ℝ} (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) :
    (∑ v ∈ insert y (G.neighborFinset y), G.weightedLazyWalk w α y v * f v) -
      (∑ u ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x u * f u) ≤
      G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) := by
  obtain ⟨π, _, _, hπ, _, hcost, _⟩ := exists_optimal_coupling_lazyWalk hw hα hxy
  rw [← hcost, tsum_coupling_eq_finset_sum hπ (G.weightedLazyWalk_eq_zero_of_notMem w α x)
    (G.weightedLazyWalk_eq_zero_of_notMem w α y) (fun u v ↦ (G.dist u v : ℝ)),
    show ∑ u ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x u * f u =
      ∑ u ∈ insert x (G.neighborFinset x), ∑ v ∈ insert y (G.neighborFinset y), π u v * f u from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_mul, coupling_row_sum hπ (G.weightedLazyWalk_eq_zero_of_notMem w α y)],
    show ∑ v ∈ insert y (G.neighborFinset y), G.weightedLazyWalk w α y v * f v =
      ∑ u ∈ insert x (G.neighborFinset x), ∑ v ∈ insert y (G.neighborFinset y), π u v * f v by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_mul,
          coupling_row_sum hπ.symm (G.weightedLazyWalk_eq_zero_of_notMem w α x)],
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun u hu ↦ (Finset.sum_sub_distrib ..).symm.le.trans <|
    Finset.sum_le_sum fun v hv ↦ ?_
  have hru : G.Reachable x u := by
    simp only [Finset.mem_insert, G.mem_neighborFinset] at hu
    rcases hu with h | h; · rw [h]
    · exact h.reachable
  have hrv : G.Reachable x v := by
    simp only [Finset.mem_insert, G.mem_neighborFinset] at hv
    rcases hv with h | h; · rw [h]; exact hxy.reachable
    · exact hxy.reachable.trans h.reachable
  have hlip : f v - f u ≤ (G.dist u v : ℝ) := by
    have := abs_sub_le_dist_of_reachable hf (hru.symm.trans hrv)
    rw [abs_sub_comm] at this; exact (le_abs_self _).trans this
  rw [← mul_sub, mul_comm (G.dist u v : ℝ)]
  exact mul_le_mul_of_nonneg_left hlip (hπ.nonneg u v)

private lemma exists_kr_maximizer {G : SimpleGraph V} [G.LocallyFinite] [DecidableEq V]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x y : V} (hxy : G.Adj x y) :
    ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧
      (∑ v ∈ insert y (G.neighborFinset y), G.weightedLazyWalk w α y v * f v) -
        (∑ u ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x u * f u) =
        G.graphKantorovichDist (G.weightedLazyWalk w α x) (G.weightedLazyWalk w α y) := by
  let S₁ := insert x (G.neighborFinset x); let S₂ := insert y (G.neighborFinset y)
  obtain ⟨_, φ, ψ, _, hfeas, _, hdual⟩ := exists_optimal_coupling_lazyWalk hw hα hxy
  have hS₂_ne : (Finset.univ : Finset S₂).Nonempty := ⟨⟨y, Finset.mem_insert_self y _⟩, by simp⟩
  let g : V → ℝ := fun z ↦ @dite ℝ (G.Reachable x z) (Classical.propDecidable _)
    (fun _ ↦ (Finset.univ : Finset S₂).inf' hS₂_ne fun v ↦ (G.dist z v.val : ℝ) - ψ v) (fun _ ↦ 0)
  have hg_pos {z : V} (hz : G.Reachable x z) :
      g z = (Finset.univ : Finset S₂).inf' hS₂_ne fun v ↦ (G.dist z v.val : ℝ) - ψ v :=
    dite_eq_left hz
  have hreach_S₂ (v : S₂) : G.Reachable x v.val := by
    have hv := v.property; simp only [S₂, Finset.mem_insert, G.mem_neighborFinset] at hv
    rcases hv with h | h; exacts [h ▸ hxy.reachable, hxy.reachable.trans h.reachable]
  have hg_lip : ∀ a b, G.Adj a b → |g a - g b| ≤ 1 := fun a b hab ↦ by
    by_cases ha : G.Reachable x a
    · have hb := ha.trans hab.reachable
      have hle (u₁ u₂ : V) (hu₁ : G.Reachable x u₁) (hu₂ : G.Reachable x u₂) (h12 : G.Adj u₁ u₂) :
          g u₁ - g u₂ ≤ 1 := by
        obtain ⟨v₀, _, hv₀⟩ :=
          Finset.exists_mem_eq_inf' hS₂_ne (fun v : S₂ ↦ (G.dist u₂ v.val : ℝ) - ψ v)
        have hinf : g u₁ ≤ (G.dist u₁ v₀.val : ℝ) - ψ v₀ := by
          rw [hg_pos hu₁]; exact Finset.inf'_le _ (Finset.mem_univ v₀)
        have htri := h12.reachable.dist_triangle_left v₀.val; have h1 := G.dist_eq_one_iff_adj.2 h12
        have htriR : (G.dist u₁ v₀.val : ℝ) ≤ 1 + (G.dist u₂ v₀.val : ℝ) := by
          exact_mod_cast (by omega)
        linarith [hg_pos hu₂ ▸ hv₀]
      exact abs_le.2 ⟨by linarith [hle b a hb ha hab.symm], hle a b ha hb hab⟩
    · have hb : ¬ G.Reachable x b := fun hb ↦ ha (hb.trans hab.symm.reachable)
      have hga : g a = 0 := dite_eq_right ha
      have hgb : g b = 0 := dite_eq_right hb
      simp [hga, hgb]
  have hneg_lip : ∀ a b, G.Adj a b → |(-g) a - (-g) b| ≤ 1 := fun a b hab ↦ by
    have hdiff : (-g) a - (-g) b = -(g a - g b) := by simp only [Pi.neg_apply]; ring
    rw [hdiff, abs_neg]; exact hg_lip a b hab
  refine ⟨-g, hneg_lip, le_antisymm (weak_duality_weightedLazyWalk hw hα hxy hneg_lip) ?_⟩
  rw [hdual]
  have hφ : ∑ u : S₁, G.weightedLazyWalk w α x u.val * φ u ≤
      -(∑ u ∈ S₁, G.weightedLazyWalk w α x u * (-g) u) := by
    rw [← Finset.sum_coe_sort S₁, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hru : G.Reachable x u.val := by
      have hu := u.property; simp only [S₁, Finset.mem_insert, G.mem_neighborFinset] at hu
      rcases hu with h | h; · rw [h]
      · exact h.reachable
    have hle : φ u ≤ g u.val := by
      rw [hg_pos hru]; exact Finset.le_inf' hS₂_ne _ fun v _ ↦ by linarith [hfeas u v]
    simp only [Pi.neg_apply]; nlinarith [G.weightedLazyWalk_nonneg hw hα x u.val]
  have hψ : ∑ v : S₂, G.weightedLazyWalk w α y v.val * ψ v ≤
      ∑ v ∈ S₂, G.weightedLazyWalk w α y v * (-g) v := by
    rw [← Finset.sum_coe_sort S₂]; refine Finset.sum_le_sum fun v _ ↦ ?_
    have hle : g v.val ≤ (G.dist v.val v.val : ℝ) - ψ v := by
      rw [hg_pos (hreach_S₂ v)]; exact Finset.inf'_le _ (Finset.mem_univ v)
    rw [G.dist_self, Nat.cast_zero, zero_sub] at hle
    simp only [Pi.neg_apply]; nlinarith [G.weightedLazyWalk_nonneg hw hα y v.val]
  linarith

private lemma isLeast_dualSet {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w)
    {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {x y : V} (hxy : G.Adj x y) :
    IsLeast {r : ℝ | ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f y - f x = 1 ∧
        r = G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y}
      (G.weightedIdlenessRicci w α x y / (1 - α)) := by
  classical
  have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.1], hα.2.le⟩
  refine ⟨?_, fun _ ⟨f, hf_lip, hf_diff, hr⟩ ↦ by
    subst hr
    have hweak := weak_duality_weightedLazyWalk hw hαIcc hxy hf_lip
    rw [sum_weightedLazyWalk_mul_eq hw α f (G.degree_pos_of_adj hxy.symm),
      sum_weightedLazyWalk_mul_eq hw α f (G.degree_pos_of_adj hxy)] at hweak
    rw [weightedIdlenessRicci_def, div_le_iff₀ (sub_pos.2 hα.2)]; linarith⟩
  obtain ⟨f₀, hf₀_lip, hf₀_eq⟩ := exists_kr_maximizer hw hαIcc hxy
  let f : V → ℝ := fun z ↦ @dite ℝ (G.Reachable y z) (Classical.propDecidable _)
    (fun _ ↦ max (f₀ z) (f₀ x + 1 - (G.dist y z : ℝ))) (fun _ ↦ f₀ z)
  have hf_pos {z : V} (hz : G.Reachable y z) : f z = max (f₀ z) (f₀ x + 1 - (G.dist y z : ℝ)) :=
    dite_eq_left hz
  have hf_neg {z : V} (hz : ¬ G.Reachable y z) : f z = f₀ z := dite_eq_right hz
  have hf_lip : ∀ a b, G.Adj a b → |f a - f b| ≤ 1 := fun a b hab ↦ by
    by_cases ha : G.Reachable y a
    · have hb := ha.trans hab.reachable; rw [hf_pos ha, hf_pos hb]
      have h2 : |(f₀ x + 1 - (G.dist y a : ℝ)) - (f₀ x + 1 - (G.dist y b : ℝ))| ≤ 1 := by
        have htr1 := hab.symm.reachable.dist_triangle_right y
        have htr2 := hab.reachable.dist_triangle_right y
        have hd1 := G.dist_eq_one_iff_adj.2 hab; have hd2 := G.dist_eq_one_iff_adj.2 hab.symm
        have hR1 : (G.dist y a : ℝ) ≤ (G.dist y b : ℝ) + 1 := by exact_mod_cast (by omega)
        have hR2 : (G.dist y b : ℝ) ≤ (G.dist y a : ℝ) + 1 := by exact_mod_cast (by omega)
        rw [abs_le]; constructor <;> linarith
      exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hf₀_lip a b hab) h2)
    · rw [hf_neg ha, hf_neg (fun hb ↦ ha (hb.trans hab.symm.reachable))]; exact hf₀_lip a b hab
  have hfx : f x = f₀ x := by
    have hdx : (G.dist y x : ℝ) = 1 := by exact_mod_cast G.dist_eq_one_iff_adj.2 hxy.symm
    rw [hf_pos hxy.symm.reachable, hdx]; simp
  have hfy : f y = f₀ x + 1 := by
    rw [hf_pos (Reachable.refl y), G.dist_self, Nat.cast_zero, sub_zero,
      max_eq_right (by linarith [(abs_le.1 (hf₀_lip y x hxy.symm)).2])]
  set δ : ℝ := f₀ x + 1 - f₀ y
  have hδ_nn : 0 ≤ δ := by linarith [(abs_le.1 (hf₀_lip y x hxy.symm)).2]
  have hh_nn (z : V) : 0 ≤ f z - f₀ z := by
    by_cases hz : G.Reachable y z
    · rw [hf_pos hz]; exact sub_nonneg.2 (le_max_left _ _)
    · rw [hf_neg hz, sub_self]
  have hh_le (z : V) : f z - f₀ z ≤ δ := by
    by_cases hz : G.Reachable y z
    · rw [hf_pos hz]; refine sub_le_iff_le_add.2 (max_le (by linarith) ?_)
      linarith [(abs_le.1 (abs_sub_le_dist_of_reachable hf₀_lip hz)).2]
    · rw [hf_neg hz, sub_self]; exact hδ_nn
  have hJ_ge :
      (∑ v ∈ insert y (G.neighborFinset y), G.weightedLazyWalk w α y v * f₀ v) -
        (∑ u ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x u * f₀ u) ≤
      (∑ v ∈ insert y (G.neighborFinset y), G.weightedLazyWalk w α y v * f v) -
        (∑ u ∈ insert x (G.neighborFinset x), G.weightedLazyWalk w α x u * f u) := by
    have hdy : α * δ ≤ ∑ v ∈ insert y (G.neighborFinset y),
        G.weightedLazyWalk w α y v * (f v - f₀ v) := by
      rw [Finset.sum_insert (by simp), weightedLazyWalk_self, hfy]
      linarith [Finset.sum_nonneg (s := G.neighborFinset y) fun v _ ↦
        mul_nonneg (G.weightedLazyWalk_nonneg hw hαIcc y v) (hh_nn v)]
    have hdx : ∑ u ∈ insert x (G.neighborFinset x),
        G.weightedLazyWalk w α x u * (f u - f₀ u) ≤ (1 - α) * δ := by
      rw [Finset.sum_insert (by simp), weightedLazyWalk_self, hfx, sub_self, mul_zero, zero_add]
      have h1 := G.sum_weightedLazyWalk_insert_neighborFinset hw α (G.degree_pos_of_adj hxy)
      rw [Finset.sum_insert (by simp), weightedLazyWalk_self] at h1
      calc
        ∑ u ∈ G.neighborFinset x, G.weightedLazyWalk w α x u * (f u - f₀ u)
          ≤ (∑ u ∈ G.neighborFinset x, G.weightedLazyWalk w α x u) * δ := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left (hh_le u) (G.weightedLazyWalk_nonneg hw hαIcc x u)
        _ = (1 - α) * δ := by
          rw [show ∑ u ∈ G.neighborFinset x, G.weightedLazyWalk w α x u = 1 - α by linarith]
    have hsub (z : V) :
        (∑ u ∈ insert z (G.neighborFinset z), G.weightedLazyWalk w α z u * f u) -
          (∑ u ∈ insert z (G.neighborFinset z), G.weightedLazyWalk w α z u * f₀ u) =
        ∑ u ∈ insert z (G.neighborFinset z), G.weightedLazyWalk w α z u * (f u - f₀ u) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hsub y, hsub x, mul_le_mul_of_nonneg_right (by linarith [hα.1] : 1 - α ≤ α) hδ_nn]
  have hW_eq := le_antisymm (hf₀_eq ▸ hJ_ge) (weak_duality_weightedLazyWalk hw hαIcc hxy hf_lip)
  refine ⟨f, hf_lip, by rw [hfx, hfy]; ring, ?_⟩
  rw [weightedIdlenessRicci_def, hW_eq,
    sum_weightedLazyWalk_mul_eq hw α f (G.degree_pos_of_adj hxy.symm),
    sum_weightedLazyWalk_mul_eq hw α f (G.degree_pos_of_adj hxy),
    show 1 - (f y + (1 - α) * G.normWeightedLaplacian w f y -
      (f x + (1 - α) * G.normWeightedLaplacian w f x)) =
      (1 - α) * (G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y) by linarith,
    mul_div_cancel_left₀ _ (sub_pos.2 hα.2).ne']

/-- **Münch–Wojciechowski constant-idleness duality**: for every `α ∈ [1/2, 1)`, positive
edge-set weight `w`, and edge `G.Adj x y`, `κ_α^w(x, y) / (1 - α)` equals the dual infimum of
Laplacian differences over edge-`1`-Lipschitz potentials normalized by `f y - f x = 1`. -/
theorem weightedIdlenessRicci_div_eq_sInf {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w)
    {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) {x y : V} (hxy : G.Adj x y) :
    G.weightedIdlenessRicci w α x y / (1 - α) =
      sInf {r : ℝ | ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f y - f x = 1 ∧
        r = G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y} :=
  (isLeast_dualSet hw hα hxy).csInf_eq.symm

/-- **Münch–Wojciechowski limit-free formula (edge-Lipschitz form)**: for every positive edge-set
weight `w` and adjacent vertices `x ∼ y`,
`κ_LLY^w(x, y) = inf { Δ_w f(x) - Δ_w f(y) | f is edge-1-Lipschitz, f(y) - f(x) = 1 }`. -/
theorem weightedLinLuYau_eq_sInf_adj {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y) :
    G.weightedLinLuYau w x y =
      sInf {r : ℝ | ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f y - f x = 1 ∧
        r = G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y} := by
  have hev : (fun α ↦ G.weightedIdlenessRicci w α x y / (1 - α)) =ᶠ[nhdsWithin (1 : ℝ) (Set.Iio 1)]
      fun _ ↦ sInf {r : ℝ | ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f y - f x = 1 ∧
        r = G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y} := by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with α hα
    exact weightedIdlenessRicci_div_eq_sInf hw ⟨hα.1.le, hα.2⟩ hxy
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-- **Convergence of the weighted Lin–Lu–Yau limit**: as `α → 1⁻`, `κ_α^w(x, y) / (1 - α)`
converges to `G.weightedLinLuYau w x y`. -/
theorem tendsto_weightedIdlenessRicci_div_nhdsWithin {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y) :
    Tendsto (fun α ↦ G.weightedIdlenessRicci w α x y / (1 - α))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (G.weightedLinLuYau w x y)) := by
  rw [weightedLinLuYau_eq_sInf_adj hw hxy]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with α hα
  exact (weightedIdlenessRicci_div_eq_sInf hw ⟨hα.1.le, hα.2⟩ hxy).symm

/-- **Münch–Wojciechowski limit-free formula (graph-distance Lipschitz form)**: on a connected
locally finite graph `G`,
`κ_LLY^w(x, y) = inf { Δ_w f(x) - Δ_w f(y) | |f(u) - f(v)| ≤ d(u, v), f(y) - f(x) = 1 }`. -/
theorem weightedLinLuYau_eq_sInf_dist {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w)
    {x y : V} (hxy : G.Adj x y) :
    G.weightedLinLuYau w x y =
      sInf {r : ℝ | ∃ f : V → ℝ, (∀ u v, |f u - f v| ≤ (G.dist u v : ℝ)) ∧ f y - f x = 1 ∧
        r = G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y} := by
  rw [weightedLinLuYau_eq_sInf_adj hw hxy]; congr 1; ext r
  have hiff (f : V → ℝ) : (∀ u v, |f u - f v| ≤ (G.dist u v : ℝ)) ↔
      (∀ a b, G.Adj a b → |f a - f b| ≤ 1) :=
    ⟨fun h a b hab ↦ by
        have h1 : (G.dist a b : ℝ) = 1 := by exact_mod_cast G.dist_eq_one_iff_adj.2 hab
        simpa [h1] using h a b,
      fun h u v ↦ abs_sub_le_dist_of_reachable h (hG u v)⟩
  simp_rw [hiff]

/-- Attainment of the dual infimum for `G.weightedLinLuYau w x y`. -/
theorem exists_optimal_potential_weightedLinLuYau {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y) :
    ∃ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) ∧ f y - f x = 1 ∧
      G.weightedLinLuYau w x y =
        G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [weightedLinLuYau_eq_sInf_adj hw hxy, ← weightedIdlenessRicci_div_eq_sInf hw hα hxy]
  exact (isLeast_dualSet hw hα hxy).1

/-- Upper bound: any edge-`1`-Lipschitz potential `f` with `f y - f x = 1` satisfies
`κ_LLY^w(x, y) ≤ Δ_w f(x) - Δ_w f(y)`. -/
theorem weightedLinLuYau_le_of_potential {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y)
    {f : V → ℝ} (hf_lip : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) (hf_diff : f y - f x = 1) :
    G.weightedLinLuYau w x y ≤
      G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y := by
  have hα : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [weightedLinLuYau_eq_sInf_adj hw hxy, ← weightedIdlenessRicci_div_eq_sInf hw hα hxy]
  exact (isLeast_dualSet hw hα hxy).2 ⟨f, hf_lip, hf_diff, rfl⟩

/-- Lower bound from a uniform lower bound on `Δ_w f(x) - Δ_w f(y)` over normalized
edge-`1`-Lipschitz potentials. -/
theorem le_weightedLinLuYau_of_forall_potential {G : SimpleGraph V} [G.LocallyFinite]
    {w : G.edgeSet → ℝ} (hw : G.IsPosEdgeSetWeight w) {x y : V} (hxy : G.Adj x y) {c : ℝ}
    (h : ∀ f : V → ℝ, (∀ a b, G.Adj a b → |f a - f b| ≤ 1) → f y - f x = 1 →
      c ≤ G.normWeightedLaplacian w f x - G.normWeightedLaplacian w f y) :
    c ≤ G.weightedLinLuYau w x y := by
  obtain ⟨f, hlip, hdiff, heq⟩ := exists_optimal_potential_weightedLinLuYau hw hxy
  rw [heq]; exact h f hlip hdiff

/-- Under the unit edge weight `w ≡ 1`, `SimpleGraph.weightedLinLuYau` agrees with the unweighted
Lin–Lu–Yau curvature `SimpleGraph.linLuYauRicci`. -/
theorem weightedLinLuYau_const_one {G : SimpleGraph V} [G.LocallyFinite]
    {x y : V} (hxy : G.Adj x y) : G.weightedLinLuYau (fun _ ↦ 1) x y = G.linLuYauRicci x y := by
  rw [weightedLinLuYau_eq_sInf_adj (G.isPosEdgeSetWeight_const zero_lt_one) hxy, linLuYauRicci_def]
  congr 1; ext r
  have hneg {f : V → ℝ} (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) :
      ∀ a b, G.Adj a b → |(-f) a - (-f) b| ≤ 1 := fun a b hab ↦ by
    have hdiff : (-f) a - (-f) b = -(f a - f b) := by simp only [Pi.neg_apply]; ring
    rw [hdiff, abs_neg]; exact hf a b hab
  refine ⟨fun ⟨f, hlip, hdiff, hr⟩ ↦ ⟨-f, hneg hlip, by simp; linarith, ?_⟩,
    fun ⟨f, hlip, hdiff, hr⟩ ↦ ⟨-f, hneg hlip, by simp; linarith, ?_⟩⟩ <;>
    (rw [hr]; simp only [← normWeightedLaplacian_const_one, normWeightedLaplacian_neg]; ring)

end Duality

/-! ### 4. Isomorphism Invariance and Local Lipschitz Continuity -/

section InvarianceAndContinuity

variable {V W : Type*}

/-- Graph isomorphisms preserve positivity of pulled-back edge-set weights. -/
theorem Iso.isPosEdgeSetWeight_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) : G.IsPosEdgeSetWeight (w ∘ φ.mapEdgeSet) ↔ H.IsPosEdgeSetWeight w :=
  ⟨fun h e ↦ by
      have h1 := h (φ.mapEdgeSet.symm e)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h1,
   fun h e ↦ h (φ.mapEdgeSet e)⟩

lemma Iso.edgeWeightFun_comp {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : H.edgeSet → ℝ) (x y : V) :
    G.edgeWeightFun (w ∘ φ.mapEdgeSet) x y = H.edgeWeightFun w (φ x) (φ y) := by
  by_cases h : G.Adj x y
  · rw [G.edgeWeightFun_of_adj _ h, H.edgeWeightFun_of_adj _ (φ.map_adj_iff.2 h)]; rfl
  · rw [G.edgeWeightFun_of_not_adj _ h,
      H.edgeWeightFun_of_not_adj _ (fun h' ↦ h (φ.map_adj_iff.1 h'))]

lemma Iso.edgeWeightedDegree_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (x : V) :
    G.edgeWeightedDegree (w ∘ φ.mapEdgeSet) x = H.edgeWeightedDegree w (φ x) := by
  rw [edgeWeightedDegree_def, edgeWeightedDegree_def]
  exact Finset.sum_bij (fun y _ ↦ φ y)
    (fun y hy ↦ (H.mem_neighborFinset _ _).2 (φ.map_adj_iff.2 ((G.mem_neighborFinset _ _).1 hy)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun z hz ↦ ⟨φ.symm z, (G.mem_neighborFinset _ _).2
      (φ.map_adj_iff.1 (by simpa using (H.mem_neighborFinset _ _).1 hz)), φ.apply_symm_apply z⟩)
    (fun y _ ↦ φ.edgeWeightFun_comp w x y)

lemma Iso.weightedLazyWalk_comp {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (α : ℝ) (x z : V) :
    G.weightedLazyWalk (w ∘ φ.mapEdgeSet) α x z = H.weightedLazyWalk w α (φ x) (φ z) := by
  by_cases hzx : z = x
  · subst hzx; simp
  · have hzx' : φ z ≠ φ x := fun h ↦ hzx (φ.injective h)
    by_cases hadj : G.Adj x z
    · rw [G.weightedLazyWalk_of_adj _ α hadj, H.weightedLazyWalk_of_adj _ α (φ.map_adj_iff.2 hadj),
        φ.edgeWeightFun_comp, φ.edgeWeightedDegree_comp]
    · rw [G.weightedLazyWalk_of_ne_of_not_adj _ α hzx hadj,
        H.weightedLazyWalk_of_ne_of_not_adj _ α hzx' (fun h ↦ hadj (φ.map_adj_iff.1 h))]

private lemma Iso.kantorovichSet_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (μ ν : W → ℝ) :
    {r : ℝ | ∃ π, IsFiniteGraphCoupling μ ν π ∧
      r = ∑' p : W × W, (H.dist p.1 p.2 : ℝ) * π p.1 p.2} ⊆
    {r : ℝ | ∃ π, IsFiniteGraphCoupling (μ ∘ φ) (ν ∘ φ) π ∧
      r = ∑' p : V × V, (G.dist p.1 p.2 : ℝ) * π p.1 p.2} := by
  rintro _ ⟨π, hπ, rfl⟩
  refine ⟨fun u v ↦ π (φ u) (φ v), ⟨fun _ _ ↦ hπ.nonneg _ _,
    fun u ↦ (φ.toEquiv.hasSum_iff (f := fun b ↦ π (φ u) b)).2 (hπ.row_sum (φ u)),
    fun v ↦ (φ.toEquiv.hasSum_iff (f := fun a ↦ π a (φ v))).2 (hπ.col_sum (φ v)),
    (hπ.finite_support.image (Prod.map φ.symm φ.symm)).subset fun p hp ↦
      ⟨(φ p.1, φ p.2), hp, by ext <;> simp⟩⟩, ?_⟩
  rw [← (Equiv.prodCongr φ.toEquiv φ.toEquiv).tsum_eq]; congr 1; ext p; simp [φ.dist_eq]

private lemma Iso.graphKantorovichDist_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (μ ν : W → ℝ) :
    G.graphKantorovichDist (μ ∘ φ) (ν ∘ φ) = H.graphKantorovichDist μ ν := by
  have h1 := φ.kantorovichSet_subset μ ν
  have h2 := φ.symm.kantorovichSet_subset (μ ∘ φ) (ν ∘ φ)
  have hμ : (μ ∘ φ) ∘ φ.symm = μ := funext fun a ↦ by simp
  have hν : (ν ∘ φ) ∘ φ.symm = ν := funext fun a ↦ by simp
  rw [hμ, hν] at h2
  rw [graphKantorovichDist_def, graphKantorovichDist_def, Set.Subset.antisymm h2 h1]

/-- Isomorphism invariance of weighted Lin–Lu–Yau curvature on vertex pairs. -/
theorem Iso.weightedLinLuYau_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (x y : V) :
    G.weightedLinLuYau (w ∘ φ.mapEdgeSet) x y = H.weightedLinLuYau w (φ x) (φ y) := by
  have hid (α : ℝ) : G.weightedIdlenessRicci (w ∘ φ.mapEdgeSet) α x y =
      H.weightedIdlenessRicci w α (φ x) (φ y) := by
    rw [weightedIdlenessRicci_def, weightedIdlenessRicci_def,
      show G.weightedLazyWalk (w ∘ φ.mapEdgeSet) α x = H.weightedLazyWalk w α (φ x) ∘ φ from
        funext (φ.weightedLazyWalk_comp w α x),
      show G.weightedLazyWalk (w ∘ φ.mapEdgeSet) α y = H.weightedLazyWalk w α (φ y) ∘ φ from
        funext (φ.weightedLazyWalk_comp w α y), φ.graphKantorovichDist_comp]
  simp only [weightedLinLuYau_def, hid]

/-- Isomorphism invariance of weighted Lin–Lu–Yau curvature on undirected edges. -/
theorem Iso.edgeWeightedLinLuYau_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [G.LocallyFinite] [H.LocallyFinite] (φ : G ≃g H) (w : H.edgeSet → ℝ) (e : G.edgeSet) :
    G.edgeWeightedLinLuYau (w ∘ φ.mapEdgeSet) e = H.edgeWeightedLinLuYau w (φ.mapEdgeSet e) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y => exact φ.weightedLinLuYau_eq w x y

private lemma abs_normWeightedLaplacian_sub_le {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {w₁ w₂ : G.edgeSet → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hw₁ : ∀ e, ε ≤ w₁ e) (hw₂ : ∀ e, ε ≤ w₂ e)
    {f : V → ℝ} (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {x : V} (hdeg : 0 < G.degree x) :
    |G.normWeightedLaplacian w₁ f x - G.normWeightedLaplacian w₂ f x| ≤
      (2 / ε) * Dist.dist w₁ w₂ := by
  have hpos₁ : G.IsPosEdgeSetWeight w₁ := fun e ↦ lt_of_lt_of_le hε (hw₁ e)
  have hpos₂ : G.IsPosEdgeSetWeight w₂ := fun e ↦ lt_of_lt_of_le hε (hw₂ e)
  have hd₁ := edgeWeightedDegree_pos_of_degree_pos hpos₁ hdeg
  have hd₂ := edgeWeightedDegree_pos_of_degree_pos hpos₂ hdeg
  have hd₁_lb : (G.degree x : ℝ) * ε ≤ G.edgeWeightedDegree w₁ x := by
    rw [edgeWeightedDegree_def, ← G.card_neighborFinset_eq_degree, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun z hz ↦ by
      rw [G.edgeWeightFun_of_adj w₁ ((G.mem_neighborFinset x z).1 hz)]; exact hw₁ _
  have hw_dist (z : V) (hz : z ∈ G.neighborFinset x) :
      |G.edgeWeightFun w₁ x z - G.edgeWeightFun w₂ x z| ≤ Dist.dist w₁ w₂ := by
    have hadj := (G.mem_neighborFinset x z).1 hz
    rw [G.edgeWeightFun_of_adj w₁ hadj, G.edgeWeightFun_of_adj w₂ hadj, ← Real.dist_eq]
    exact dist_le_pi_dist w₁ w₂ ⟨s(x, z), hadj⟩
  have hsum_dist : ∑ z ∈ G.neighborFinset x, |G.edgeWeightFun w₁ x z - G.edgeWeightFun w₂ x z| ≤
      (G.degree x : ℝ) * Dist.dist w₁ w₂ := by
    rw [← G.card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hw_dist
  have hdeg_diff : |G.edgeWeightedDegree w₂ x - G.edgeWeightedDegree w₁ x| ≤
      (G.degree x : ℝ) * Dist.dist w₁ w₂ := by
    rw [edgeWeightedDegree_def, edgeWeightedDegree_def, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ by rw [abs_sub_comm]).trans hsum_dist
  rw [show G.normWeightedLaplacian w₁ f x - G.normWeightedLaplacian w₂ f x =
    ∑ z ∈ G.neighborFinset x, (G.edgeWeightFun w₁ x z / G.edgeWeightedDegree w₁ x -
      G.edgeWeightFun w₂ x z / G.edgeWeightedDegree w₂ x) * (f z - f x) by
    simp only [normWeightedLaplacian_def, Finset.mul_sum, ← Finset.sum_sub_distrib, div_eq_inv_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  calc
    |∑ z ∈ G.neighborFinset x, (G.edgeWeightFun w₁ x z / G.edgeWeightedDegree w₁ x -
        G.edgeWeightFun w₂ x z / G.edgeWeightedDegree w₂ x) * (f z - f x)|
      ≤ ∑ z ∈ G.neighborFinset x, |G.edgeWeightFun w₁ x z / G.edgeWeightedDegree w₁ x -
          G.edgeWeightFun w₂ x z / G.edgeWeightedDegree w₂ x| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf z x ((G.mem_neighborFinset x z).1 hz).symm))
    _ ≤ ∑ z ∈ G.neighborFinset x,
          (|G.edgeWeightFun w₁ x z - G.edgeWeightFun w₂ x z| / G.edgeWeightedDegree w₁ x +
            G.edgeWeightFun w₂ x z / (G.edgeWeightedDegree w₁ x * G.edgeWeightedDegree w₂ x) *
              |G.edgeWeightedDegree w₂ x - G.edgeWeightedDegree w₁ x|) :=
      Finset.sum_le_sum fun z _ ↦ by
        rw [show G.edgeWeightFun w₁ x z / G.edgeWeightedDegree w₁ x -
            G.edgeWeightFun w₂ x z / G.edgeWeightedDegree w₂ x =
            (G.edgeWeightFun w₁ x z - G.edgeWeightFun w₂ x z) / G.edgeWeightedDegree w₁ x +
              G.edgeWeightFun w₂ x z / (G.edgeWeightedDegree w₁ x * G.edgeWeightedDegree w₂ x) *
                (G.edgeWeightedDegree w₂ x - G.edgeWeightedDegree w₁ x) by
            field_simp [hd₁.ne', hd₂.ne']; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos hd₁, abs_mul,
          abs_of_nonneg (div_nonneg (edgeWeightFun_nonneg hpos₂ x z) (mul_nonneg hd₁.le hd₂.le))]
    _ = (∑ z ∈ G.neighborFinset x, |G.edgeWeightFun w₁ x z - G.edgeWeightFun w₂ x z|) /
          G.edgeWeightedDegree w₁ x +
        |G.edgeWeightedDegree w₂ x - G.edgeWeightedDegree w₁ x| / G.edgeWeightedDegree w₁ x := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        ← edgeWeightedDegree_def]; field_simp [hd₁.ne', hd₂.ne']
    _ ≤ 2 * ((G.degree x : ℝ) * Dist.dist w₁ w₂) / G.edgeWeightedDegree w₁ x :=
      (add_le_add (div_le_div_of_nonneg_right hsum_dist hd₁.le)
        (div_le_div_of_nonneg_right hdeg_diff hd₁.le)).trans_eq (by ring)
    _ ≤ (2 / ε) * Dist.dist w₁ w₂ := by
      rw [div_le_iff₀ hd₁]
      exact (show 2 * ((G.degree x : ℝ) * Dist.dist w₁ w₂) =
        (2 / ε * Dist.dist w₁ w₂) * ((G.degree x : ℝ) * ε) by field_simp [hε.ne']).le.trans
        (mul_le_mul_of_nonneg_left hd₁_lb (mul_nonneg (by positivity) dist_nonneg))

private lemma abs_weightedLinLuYau_sub_le {G : SimpleGraph V} [G.LocallyFinite]
    [Fintype G.edgeSet] {w₁ w₂ : G.edgeSet → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hw₁ : ∀ e, ε ≤ w₁ e) (hw₂ : ∀ e, ε ≤ w₂ e) {x y : V} (hxy : G.Adj x y) :
    |G.weightedLinLuYau w₁ x y - G.weightedLinLuYau w₂ x y| ≤ (4 / ε) * Dist.dist w₁ w₂ := by
  have hone {u₁ u₂ : G.edgeSet → ℝ} (hu₁ : ∀ e, ε ≤ u₁ e) (hu₂ : ∀ e, ε ≤ u₂ e) :
      G.weightedLinLuYau u₁ x y - G.weightedLinLuYau u₂ x y ≤ (4 / ε) * Dist.dist u₁ u₂ := by
    obtain ⟨f, hlip, hdiff, heq⟩ := exists_optimal_potential_weightedLinLuYau
      (fun e ↦ lt_of_lt_of_le hε (hu₂ e)) hxy
    have hle := weightedLinLuYau_le_of_potential (fun e ↦ lt_of_lt_of_le hε (hu₁ e)) hxy hlip hdiff
    have hx := (abs_le.1 (abs_normWeightedLaplacian_sub_le hε hu₁ hu₂ hlip
      (G.degree_pos_of_adj hxy))).2
    have hy := (abs_le.1 (abs_normWeightedLaplacian_sub_le hε hu₁ hu₂ hlip
      (G.degree_pos_of_adj hxy.symm))).1
    have h4 : 2 / ε * Dist.dist u₁ u₂ + 2 / ε * Dist.dist u₁ u₂ = 4 / ε * Dist.dist u₁ u₂ := by ring
    linarith
  have hsym := hone hw₂ hw₁
  rw [_root_.dist_comm] at hsym
  exact abs_le.2 ⟨by linarith, hone hw₁ hw₂⟩

/-- **Local Lipschitz continuity** of `w ↦ (κ_LLY^w(e))_{e ∈ E(G)}` on the positive orthant
`{w | G.IsPosEdgeSetWeight w}` when `G.edgeSet` is finite. -/
theorem locallyLipschitzOn_edgeWeightedLinLuYau (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype G.edgeSet] :
    LocallyLipschitzOn {w : G.edgeSet → ℝ | G.IsPosEdgeSetWeight w} G.edgeWeightedLinLuYau := by
  intro w₀ hw₀
  by_cases hne : (Finset.univ : Finset G.edgeSet).Nonempty
  · set m : ℝ := (Finset.univ : Finset G.edgeSet).inf' hne w₀
    have hm_pos : 0 < m := by
      obtain ⟨e₀, _, he₀⟩ := Finset.exists_mem_eq_inf' hne w₀
      dsimp only [m]; rw [he₀]; exact hw₀ e₀
    set r : ℝ := m / 2; have hr_pos : 0 < r := half_pos hm_pos
    let K : ℝ≥0 := ⟨4 / r, by positivity⟩
    refine ⟨K, Metric.ball w₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds w₀ hr_pos), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro w₁ hw₁ w₂ hw₂
    have hlb (w : G.edgeSet → ℝ) (hw : w ∈ Metric.ball w₀ r) (e : G.edgeSet) : r ≤ w e := by
      have hdist : |w e - w₀ e| < r := by
        rw [← Real.dist_eq]; exact (dist_le_pi_dist w w₀ e).trans_lt (Metric.mem_ball.1 hw)
      have hr : r = m / 2 := rfl; have hme : m ≤ w₀ e := Finset.inf'_le w₀ (Finset.mem_univ e)
      linarith [(abs_lt.1 hdist).1]
    rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [Real.dist_eq, edgeWeightedLinLuYau_mk G w₁ he, edgeWeightedLinLuYau_mk G w₂ he]
      exact abs_weightedLinLuYau_sub_le hr_pos (hlb w₁ hw₁) (hlb w₂ hw₂) he
  · refine ⟨0, Set.univ, Filter.univ_mem, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]; intro _ _ _ _; rw [dist_pi_le_iff (by simp)]
    exact fun e ↦ False.elim (hne ⟨e, Finset.mem_univ e⟩)

/-- Continuity of `w ↦ (κ_LLY^w(e))_{e ∈ E(G)}` on `{w | G.IsPosEdgeSetWeight w}` when
`G.edgeSet` is finite. -/
theorem continuousOn_edgeWeightedLinLuYau (G : SimpleGraph V) [G.LocallyFinite]
    [Finite G.edgeSet] :
    ContinuousOn G.edgeWeightedLinLuYau {w : G.edgeSet → ℝ | G.IsPosEdgeSetWeight w} := by
  have := Fintype.ofFinite G.edgeSet
  exact (locallyLipschitzOn_edgeWeightedLinLuYau G).continuousOn

end InvarianceAndContinuity

end SimpleGraph
