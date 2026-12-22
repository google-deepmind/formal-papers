module

public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Recurrence of Infinite Locally Finite Graphs, Rayleigh Monotonicity, and Quasi-Isometry to `ℤ`

Develops the electrical-network recurrence theory for connected simple graphs `G : SimpleGraph V`
via `G.unitConductance` and `ProbabilityTheory.effectiveConductanceInf`:

1. **Simple-graph electrical bridge and `SimpleGraph.IsRecurrentGraph`**: proves
   `isLocallyFiniteConductance_unitConductance`, `infVertexConductance_unitConductance`, and
   `conductanceSupportGraph_unitConductance`; defines `SimpleGraph.IsRecurrentGraph`; proves
   basepoint independence, Markov-chain equivalence (`infConductanceKernel` and
   `¬ IsTransientChain G.srwMatrix`), finite-graph recurrence, and `[0, 1]`-clamped / multi-point
   variational characterizations.
2. **Rayleigh monotonicity and isomorphism invariance**: proves `Iso.isRecurrentGraph_iff`,
   `IsRecurrentGraph.mono_connected`, `IsRecurrentGraph.of_adj_injective`,
   `Subgraph.isRecurrentGraph_coe`, and `IsRecurrentGraph.induce`.
3. **Ball volume growth, linear-growth recurrence, and quasi-isometry to `ℤ`**: proves
   `(d + 1) ^ R` ball bounds, linear-growth recurrence, and recurrence for bounded-degree
   connected graphs quasi-isometrically embedded into `ℝ` or quasi-isometric to `ℤ`.
4. **Concrete recurrence, transience, and sharpness witnesses**: verifies recurrence on
   `latticeGraph 1` and `latticeGraph 2`, transience on `latticeGraph 3`, and constructs a
   locally finite connected transient graph quasi-isometric to `ℤ` with unbounded degrees.

## Main declarations

- `SimpleGraph.support_unitConductance`, `SimpleGraph.isLocallyFiniteConductance_unitConductance`,
  `SimpleGraph.infVertexConductance_unitConductance`,
  `SimpleGraph.conductanceSupportGraph_unitConductance`.
- `SimpleGraph.IsRecurrentGraph`, `SimpleGraph.isRecurrentGraph_def`,
  `SimpleGraph.isRecurrentGraph_iff`, `SimpleGraph.IsRecurrentGraph.connected`,
  `SimpleGraph.IsLocallyFiniteRecurrentGraph`, `SimpleGraph.isLocallyFiniteRecurrentGraph_def`,
  `SimpleGraph.isLocallyFiniteRecurrentGraph_iff`,
  `SimpleGraph.Connected.isRecurrentGraph_of_finite`,
  `SimpleGraph.isRecurrentGraph_iff_exists_effectiveConductanceInf_eq_zero`,
  `SimpleGraph.isRecurrentGraph_iff_forall_isRecurrent`,
  `SimpleGraph.isRecurrentGraph_iff_exists_isRecurrent`,
  `SimpleGraph.infConductanceKernel_unitConductance_eq_transitionKernelOfMatrix_srwMatrix`,
  `SimpleGraph.isRecurrentGraph_iff_not_isTransientChain_srwMatrix`,
  `ProbabilityTheory.infNetworkEnergy_clamp_le`,
  `SimpleGraph.isRecurrentGraph_iff_forall_pos_exists_potential`,
  `SimpleGraph.IsRecurrentGraph.exists_finset_potential_eq_one`.
- `SimpleGraph.Iso.isRecurrentGraph_iff`, `SimpleGraph.Iso.isLocallyFiniteRecurrentGraph_iff`,
  `SimpleGraph.IsRecurrentGraph.mono_connected`,
  `SimpleGraph.IsRecurrentGraph.of_adj_injective`,
  `SimpleGraph.IsLocallyFiniteRecurrentGraph.of_adj_injective`,
  `SimpleGraph.Subgraph.isRecurrentGraph_coe`, `SimpleGraph.IsRecurrentGraph.induce`.
- `SimpleGraph.ncard_dist_le_pow_maxDegree`,
  `SimpleGraph.isRecurrentGraph_of_linear_ball_growth`,
  `SimpleGraph.isRecurrentGraph_of_isQuasiIsometricEmbedding_real`,
  `SimpleGraph.isRecurrentGraph_of_isQuasiIsometric_int`.
- Witnesses: `SimpleGraph.isRecurrentGraph_latticeGraph_one`,
  `SimpleGraph.isRecurrentGraph_latticeGraph_two`,
  `SimpleGraph.not_isRecurrentGraph_latticeGraph_three`,
  `SimpleGraph.exists_locallyFinite_isQuasiIsometric_int_not_isRecurrentGraph`.

## References

* Nóra Gabriella Szőke, *Topological full groups of line-like minimal group actions are
  amenable*, arXiv:2101.02042 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal BigOperators

/-! ### 1. Dirichlet Clamping and Simple-Graph Electrical Bridge -/

namespace ProbabilityTheory

private lemma abs_max_zero_sub_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rw [abs_le]; constructor <;>
    (simp only [max_def]; split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)])

private lemma abs_clamp01_sub_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  refine (abs_max_zero_sub_le (min 1 x) (min 1 y)).trans ?_
  rw [abs_le]; constructor <;>
    (simp only [min_def]; split_ifs <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)])

/-- Clamping a finitely supported potential `f : V → ℝ` to `[0, 1]` does not increase its
Dirichlet energy on a locally finite conductance network `c`. -/
theorem infNetworkEnergy_clamp_le {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {f : V → ℝ} (hfin : (Function.support f).Finite) :
    infNetworkEnergy c (fun x ↦ max 0 (min 1 (f x))) ≤ infNetworkEnergy c f := by
  classical
  let g : V → ℝ := fun x ↦ max 0 (min 1 (f x))
  have hg_sub : Function.support g ⊆ Function.support f := fun x hx ↦ by
    simp only [Function.mem_support, ne_eq, g] at hx ⊢; intro h0; apply hx; simp [h0]
  let S : Finset V :=
    hfin.toFinset ∪ hfin.toFinset.biUnion fun x ↦ (hc.finite_support x).toFinset
  have hSf : Function.support f ⊆ (S : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx))
  have hnbf : ∀ x ∈ Function.support f, Function.support (c x) ⊆ (S : Set V) := fun x hx y hy ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hfin.mem_toFinset.mpr hx, (hc.finite_support x).mem_toFinset.mpr hy⟩))
  rw [infNetworkEnergy_eq_half_sum_of_support_subset hc (hg_sub.trans hSf)
      (fun x hx ↦ hnbf x (hg_sub hx)),
    infNetworkEnergy_eq_half_sum_of_support_subset hc hSf hnbf]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_clamp01_sub_le (f x) (f y)))
      (NNReal.coe_nonneg _)) (by positivity)

end ProbabilityTheory

namespace SimpleGraph

section UnitConductanceBridge

variable {V : Type*} (G : SimpleGraph V)

/-- The support of `G.unitConductance x` coincides with `G.neighborSet x`. -/
@[simp, grind =]
theorem support_unitConductance (x : V) :
    Function.support (G.unitConductance x) = G.neighborSet x := by
  ext y; simp only [Function.mem_support, ne_eq, mem_neighborSet]
  by_cases h : G.Adj x y <;> simp [h]

/-- On a locally finite simple graph `G`, `G.unitConductance` is a locally finite conductance
network. -/
theorem isLocallyFiniteConductance_unitConductance [G.LocallyFinite] :
    IsLocallyFiniteConductance G.unitConductance := by
  rw [isLocallyFiniteConductance_iff]
  refine ⟨G.isConductanceNetwork_unitConductance, fun x ↦ ?_⟩
  rw [G.support_unitConductance x, ← G.coe_neighborFinset x]
  exact (G.neighborFinset x).finite_toSet

/-- On a locally finite simple graph `G`, `infVertexConductance G.unitConductance x` equals the
degree `(G.degree x : ℝ)`. -/
@[simp, grind =]
theorem infVertexConductance_unitConductance [G.LocallyFinite] (x : V) :
    infVertexConductance G.unitConductance x = (G.degree x : ℝ) := by
  have hsub : Function.support (G.unitConductance x) ⊆ (G.neighborFinset x : Set V) := by
    rw [G.support_unitConductance x, G.coe_neighborFinset x]
  rw [infVertexConductance_eq_sum G.unitConductance x hsub,
    Finset.sum_congr rfl fun y hy ↦ by
      rw [G.unitConductance_of_adj ((G.mem_neighborFinset x y).mp hy), NNReal.coe_one],
    Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_one]

/-- The conductance support graph of `G.unitConductance` is `G` itself. -/
@[simp, grind =]
theorem conductanceSupportGraph_unitConductance :
    conductanceSupportGraph G.unitConductance = G := by
  ext x y; rw [conductanceSupportGraph_adj]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hadj ↦ ⟨hadj.ne, Or.inl (by simp [hadj])⟩⟩
  rcases hpos with h | h
  · by_contra hnot; simp [G.unitConductance_of_not_adj hnot] at h
  · by_contra hnot; simp [G.unitConductance_of_not_adj (fun hyx ↦ hnot hyx.symm)] at h

end UnitConductanceBridge

section IsRecurrentGraphAPI

/-- A simple graph `G : SimpleGraph V` is **recurrent** if it is connected and its unit-conductance
network has zero effective conductance to infinity from every vertex `a : V`. -/
@[expose] def IsRecurrentGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ a : V, effectiveConductanceInf G.unitConductance a = 0

/-- Definitional unfolding of `SimpleGraph.IsRecurrentGraph`. -/
theorem isRecurrentGraph_def {V : Type*} (G : SimpleGraph V) :
    G.IsRecurrentGraph =
      (G.Connected ∧ ∀ a : V, effectiveConductanceInf G.unitConductance a = 0) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsRecurrentGraph`. -/
@[simp, grind =]
theorem isRecurrentGraph_iff {V : Type*} {G : SimpleGraph V} :
    G.IsRecurrentGraph ↔
      G.Connected ∧ ∀ a : V, effectiveConductanceInf G.unitConductance a = 0 :=
  Iff.rfl

/-- A recurrent graph is connected. -/
theorem IsRecurrentGraph.connected {V : Type*} {G : SimpleGraph V} (h : G.IsRecurrentGraph) :
    G.Connected :=
  h.1

/-- Every finite connected simple graph is recurrent. -/
theorem Connected.isRecurrentGraph_of_finite {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.IsRecurrentGraph := by
  refine ⟨hconn, fun a ↦ le_antisymm ?_ (effectiveConductanceInf_nonneg _ a)⟩
  have h0 : infNetworkEnergy G.unitConductance (fun _ : V ↦ (1 : ℝ)) = 0 := by
    rw [infNetworkEnergy_def]; simp
  exact h0 ▸ effectiveConductanceInf_le_infNetworkEnergy G.unitConductance rfl (Set.toFinite _)

private lemma exists_potential_lt_of_effectiveConductanceInf_lt {V : Type*} (G : SimpleGraph V)
    {a : V} {δ : ℝ} (hδ : effectiveConductanceInf G.unitConductance a < δ) :
    ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      infNetworkEnergy G.unitConductance f < δ := by
  classical
  rw [effectiveConductanceInf_def] at hδ
  have hne : {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      e = infNetworkEnergy G.unitConductance f}.Nonempty := by
    refine ⟨_, fun x ↦ if x = a then 1 else 0, by simp,
      (Set.finite_singleton a).subset fun x hx ↦ ?_, rfl⟩
    simp only [Function.mem_support, ne_eq] at hx; by_cases hxa : x = a <;> simp_all
  obtain ⟨_, ⟨f, hfa, hfin, rfl⟩, he⟩ := (csInf_lt_iff
    ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact infNetworkEnergy_nonneg _ g⟩ hne).mp hδ
  exact ⟨f, hfa, hfin, he⟩

private lemma infNetworkEnergy_smul {V : Type*} {c : V → V → ℝ≥0}
    (hc : IsLocallyFiniteConductance c) {f : V → ℝ} (hfin : (Function.support f).Finite)
    (r : ℝ) :
    infNetworkEnergy c (r • f) = r ^ 2 * infNetworkEnergy c f := by
  classical
  by_cases hr : r = 0
  · subst hr; have h0 : (0 : ℝ) • f = 0 := by ext x; simp
    rw [h0, infNetworkEnergy_def]; simp
  have hsupp : Function.support (r • f) = Function.support f := by
    ext x; simp [Function.mem_support, Pi.smul_apply, smul_eq_mul, hr]
  let S : Finset V :=
    hfin.toFinset ∪ hfin.toFinset.biUnion fun x ↦ (hc.finite_support x).toFinset
  have hSf : Function.support f ⊆ (S : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx))
  have hnbf : ∀ x ∈ Function.support f, Function.support (c x) ⊆ (S : Set V) := fun x hx y hy ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hfin.mem_toFinset.mpr hx, (hc.finite_support x).mem_toFinset.mpr hy⟩))
  rw [infNetworkEnergy_eq_half_sum_of_support_subset hc (hsupp ▸ hSf) (hsupp ▸ hnbf),
    infNetworkEnergy_eq_half_sum_of_support_subset hc hSf hnbf]
  have hsum : ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * ((r • f) x - (r • f) y) ^ 2 =
      r ^ 2 * ∑ x ∈ S, ∑ y ∈ S, (c x y : ℝ) * (f x - f y) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; ring

private lemma sq_sub_le_infNetworkEnergy_of_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {a b : V} (hadj : G.Adj a b) {f : V → ℝ} (hfin : (Function.support f).Finite) :
    (f a - f b) ^ 2 ≤ infNetworkEnergy G.unitConductance f := by
  classical
  let hc := G.isLocallyFiniteConductance_unitConductance
  let A : Finset V := insert a (insert b hfin.toFinset)
  let S : Finset V := A ∪ A.biUnion fun x ↦ G.neighborFinset x
  have haS : a ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self a _)
  have hbS : b ∈ S :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have hSf : Function.support f ⊆ (S : Set V) := fun x hx ↦ Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (hfin.mem_toFinset.mpr hx))))
  have hnbf : ∀ x ∈ Function.support f, Function.support (G.unitConductance x) ⊆ (S : Set V) :=
    fun x hx y hy ↦ by
    rw [G.support_unitConductance x, ← G.coe_neighborFinset x] at hy
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx)),
      Finset.mem_coe.mp hy⟩))
  rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hSf hnbf]
  have hpair : ∑ x ∈ ({a, b} : Finset V), ∑ y ∈ S, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2 ≤
      ∑ x ∈ S, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset haS (Finset.singleton_subset_iff.mpr hbS))
      fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  rw [Finset.sum_pair hadj.ne] at hpair
  have ha_term : (G.unitConductance a b : ℝ) * (f a - f b) ^ 2 ≤
      ∑ y ∈ S, (G.unitConductance a y : ℝ) * (f a - f y) ^ 2 :=
    Finset.single_le_sum (f := fun y ↦ (G.unitConductance a y : ℝ) * (f a - f y) ^ 2)
      (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) hbS
  have hb_term : (G.unitConductance b a : ℝ) * (f b - f a) ^ 2 ≤
      ∑ y ∈ S, (G.unitConductance b y : ℝ) * (f b - f y) ^ 2 :=
    Finset.single_le_sum (f := fun y ↦ (G.unitConductance b y : ℝ) * (f b - f y) ^ 2)
      (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) haS
  rw [G.unitConductance_of_adj hadj] at ha_term
  rw [G.unitConductance_of_adj hadj.symm] at hb_term
  rw [NNReal.coe_one, one_mul] at ha_term hb_term
  linarith [show (f b - f a) ^ 2 = (f a - f b) ^ 2 by ring]

private lemma effectiveConductanceInf_eq_zero_of_adj {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {a b : V} (hadj : G.Adj a b)
    (ha : effectiveConductanceInf G.unitConductance a = 0) :
    effectiveConductanceInf G.unitConductance b = 0 := by
  let hc := G.isLocallyFiniteConductance_unitConductance
  refine le_antisymm ?_ (effectiveConductanceInf_nonneg _ b)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨f, hfa, hfin, he⟩ := exists_potential_lt_of_effectiveConductanceInf_lt G
    (by rw [ha]; exact lt_min (by norm_num) (by linarith) :
      effectiveConductanceInf G.unitConductance a < min (1 / 4 : ℝ) (ε / 4))
  have hsq : (f a - f b) ^ 2 < 1 / 4 :=
    (sq_sub_le_infNetworkEnergy_of_adj hadj hfin).trans_lt (lt_of_lt_of_le he (min_le_left _ _))
  rw [hfa] at hsq
  have hfb_gt : 1 / 2 < f b := by
    by_contra hle; push Not at hle
    have : 1 / 4 ≤ (1 - f b) ^ 2 := by nlinarith [show 1 / 2 ≤ 1 - f b by linarith]
    linarith
  have hfb_pos : 0 < f b := by linarith
  let g : V → ℝ := (f b)⁻¹ • f
  have hgb : g b = 1 := by simp [g, inv_mul_cancel₀ hfb_pos.ne']
  have hgin : (Function.support g).Finite := hfin.subset fun x hx ↦ by
    simp only [Function.mem_support, ne_eq, g, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      not_or] at hx ⊢; exact hx.2
  have he_g : infNetworkEnergy G.unitConductance g < ε := by
    rw [infNetworkEnergy_smul hc hfin (f b)⁻¹]
    have hinv_lt : (f b)⁻¹ < 2 := by
      rw [inv_lt_comm₀ hfb_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hinv_sq : (f b)⁻¹ ^ 2 < 4 := by
      have hinv_nn : 0 ≤ (f b)⁻¹ := inv_nonneg.mpr hfb_pos.le; nlinarith
    have he_ε : infNetworkEnergy G.unitConductance f < ε / 4 :=
      lt_of_lt_of_le he (min_le_right _ _)
    have he_nn : 0 ≤ infNetworkEnergy G.unitConductance f := infNetworkEnergy_nonneg _ f
    nlinarith
  exact (effectiveConductanceInf_le_infNetworkEnergy G.unitConductance hgb hgin).trans he_g.le

private lemma effectiveConductanceInf_eq_zero_of_walk {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {a b : V} (w : G.Walk a b)
    (ha : effectiveConductanceInf G.unitConductance a = 0) :
    effectiveConductanceInf G.unitConductance b = 0 := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (effectiveConductanceInf_eq_zero_of_adj hadj ha)

/-- On a connected locally finite simple graph `G`, `G.IsRecurrentGraph` holds if and only if
`effectiveConductanceInf G.unitConductance a = 0` at some vertex `a : V`. -/
theorem isRecurrentGraph_iff_exists_effectiveConductanceInf_eq_zero {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) :
    G.IsRecurrentGraph ↔ ∃ a : V, effectiveConductanceInf G.unitConductance a = 0 := by
  refine ⟨fun h ↦ let ⟨a⟩ := hconn.nonempty; ⟨a, h.2 a⟩, fun ⟨a, ha⟩ ↦ ⟨hconn, fun b ↦ ?_⟩⟩
  obtain ⟨w⟩ := hconn a b; exact effectiveConductanceInf_eq_zero_of_walk w ha

/-- **Markov-chain recurrence equivalence (universal).** On a countable connected locally finite
graph `G`, `G.IsRecurrentGraph` holds if and only if every vertex is recurrent for
`infConductanceKernel G.unitConductance`. -/
theorem isRecurrentGraph_iff_forall_isRecurrent {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) :
    G.IsRecurrentGraph ↔
      ∀ a : V, (infConductanceKernel G.unitConductance).IsRecurrent a := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine ⟨fun _ a ↦ ?_, fun _ ↦ hconn.isRecurrentGraph_of_finite⟩
    rw [Kernel.isRecurrent_iff_tsum_eq_top]
    have huniv : ∀ n : ℕ, ((infConductanceKernel G.unitConductance ^ n) a) {a} = 1 := fun n ↦ by
      rw [Set.eq_univ_of_forall fun y ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim y a)]
      exact measure_univ
    simp_rw [huniv]; exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · have hc := G.isLocallyFiniteConductance_unitConductance
    have hconn' : (conductanceSupportGraph G.unitConductance).Connected := by
      rwa [G.conductanceSupportGraph_unitConductance]
    simp_rw [isRecurrentGraph_iff,
      isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn']
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hconn, h⟩⟩

/-- **Markov-chain recurrence equivalence (existential).** On a countable connected locally finite
graph `G`, `G.IsRecurrentGraph` holds if and only if some vertex is recurrent for
`infConductanceKernel G.unitConductance`. -/
theorem isRecurrentGraph_iff_exists_isRecurrent {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) :
    G.IsRecurrentGraph ↔
      ∃ a : V, (infConductanceKernel G.unitConductance).IsRecurrent a := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · obtain ⟨a⟩ := hconn.nonempty
    exact ⟨fun _ ↦ ⟨a, (isRecurrentGraph_iff_forall_isRecurrent hconn).mp
      hconn.isRecurrentGraph_of_finite a⟩, fun _ ↦ hconn.isRecurrentGraph_of_finite⟩
  · have hc := G.isLocallyFiniteConductance_unitConductance
    have hconn' : (conductanceSupportGraph G.unitConductance).Connected := by
      rwa [G.conductanceSupportGraph_unitConductance]
    simp_rw [isRecurrent_infConductanceKernel_iff_effectiveConductanceInf_eq_zero hc hconn']
    exact isRecurrentGraph_iff_exists_effectiveConductanceInf_eq_zero hconn

/-- Kernel identification: on a countable locally finite simple graph `G` in which every vertex has
positive degree, `infConductanceKernel G.unitConductance` equals
`transitionKernelOfMatrix G.srwMatrix`. -/
theorem infConductanceKernel_unitConductance_eq_transitionKernelOfMatrix_srwMatrix
    {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ x : V, 0 < G.degree x) :
    infConductanceKernel G.unitConductance = transitionKernelOfMatrix G.srwMatrix := by
  ext x : 1; apply Measure.ext_iff_singleton.mpr; intro y
  have hc := G.isLocallyFiniteConductance_unitConductance
  have hpos : 0 < infVertexConductance G.unitConductance x := by
    rw [G.infVertexConductance_unitConductance x]; exact Nat.cast_pos.mpr (hdeg x)
  rw [infConductanceKernel_apply_singleton_of_pos (hc.finite_support x) hpos,
    transitionKernelOfMatrix_apply_singleton, G.infVertexConductance_unitConductance x]
  by_cases hadj : G.Adj x y
  · rw [G.unitConductance_of_adj hadj, G.srwMatrix_of_adj hadj, NNReal.coe_one, one_div]
  · rw [G.unitConductance_of_not_adj hadj, G.srwMatrix_of_not_adj hadj, NNReal.coe_zero, zero_div]

/-- On a countable nontrivial connected locally finite simple graph `G`, `G.IsRecurrentGraph` holds
if and only if `G.srwMatrix` is not a transient stochastic matrix. -/
theorem isRecurrentGraph_iff_not_isTransientChain_srwMatrix
    {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] [Nontrivial V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) :
    G.IsRecurrentGraph ↔ ¬ IsTransientChain G.srwMatrix := by
  have hdeg : ∀ x : V, 0 < G.degree x := fun x ↦ hconn.preconnected.degree_pos_of_nontrivial x
  have hP : IsStochasticMatrix G.srwMatrix := G.isStochasticMatrix_srwMatrix hdeg
  have _ : IsMarkovKernel (transitionKernelOfMatrix G.srwMatrix) :=
    isMarkovKernel_transitionKernelOfMatrix hP
  have hker := G.infConductanceKernel_unitConductance_eq_transitionKernelOfMatrix_srwMatrix hdeg
  rw [isRecurrentGraph_iff_exists_isRecurrent hconn, isTransientChain_iff_forall_isTransient]
  simp_rw [Kernel.isTransient_iff, Kernel.isRecurrent_iff_tsum_eq_top, hker]; push Not; rfl

/-- **Dirichlet `[0, 1]`-clamped variational characterization.** On a locally finite connected
simple graph `G` with base vertex `a : V`, `G.IsRecurrentGraph` holds if and only if for every
`ε > 0` there is a finitely supported potential `f : V → [0, 1]` with `f a = 1` and Dirichlet
energy `< ε`. -/
theorem isRecurrentGraph_iff_forall_pos_exists_potential {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (a : V) :
    G.IsRecurrentGraph ↔
      ∀ ε : ℝ, 0 < ε → ∃ f : V → ℝ, (Function.support f).Finite ∧ f a = 1 ∧
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ infNetworkEnergy G.unitConductance f < ε := by
  have hc := G.isLocallyFiniteConductance_unitConductance
  constructor
  · intro hrec ε hε
    obtain ⟨f₀, hfa, hfin₀, he⟩ := exists_potential_lt_of_effectiveConductanceInf_lt G
      (by rw [hrec.2 a]; exact hε)
    let f : V → ℝ := fun x ↦ max 0 (min 1 (f₀ x))
    refine ⟨f, hfin₀.subset fun x hx ↦ ?_, by simp [f, hfa],
      fun x ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
      (infNetworkEnergy_clamp_le hc hfin₀).trans_lt he⟩
    simp only [Function.mem_support, ne_eq, f] at hx ⊢; intro h0; apply hx; simp [h0]
  · intro hpot
    refine (isRecurrentGraph_iff_exists_effectiveConductanceInf_eq_zero hconn).mpr ⟨a, ?_⟩
    refine le_antisymm ?_ (effectiveConductanceInf_nonneg _ a)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    obtain ⟨f, hfin, hfa, -, he⟩ := hpot ε hε
    exact (effectiveConductanceInf_le_infNetworkEnergy G.unitConductance hfa hfin).trans he.le

/-- **Multi-point clamped potential lemma.** On a locally finite recurrent graph `G`, for any
finite set of vertices `E : Finset V` and `ε > 0`, there is a finitely supported potential
`f : V → [0, 1]` equal to `1` on `E` with Dirichlet energy `< ε`. -/
theorem IsRecurrentGraph.exists_finset_potential_eq_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hrec : G.IsRecurrentGraph) (E : Finset V) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : V → ℝ, (Function.support f).Finite ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ E, f x = 1) ∧ infNetworkEnergy G.unitConductance f < ε := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hE
  · refine ⟨fun _ ↦ 0, by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ hx ↦ by simp at hx, ?_⟩
    simpa [infNetworkEnergy_def] using hε
  · have hc := G.isLocallyFiniteConductance_unitConductance
    have hk_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    choose g hg_fin hg_a hg_bdd hg_en using fun a : V ↦
      (isRecurrentGraph_iff_forall_pos_exists_potential hrec.connected a).mp hrec
        (ε / (E.card : ℝ)) (div_pos hε hk_pos)
    let f : V → ℝ := fun x ↦ E.sup' hE (fun a ↦ g a x)
    have hf_fin : (Function.support f).Finite :=
      (E.finite_toSet.biUnion fun a _ ↦ hg_fin a).subset fun x hx ↦ by
        simp only [Function.mem_support, ne_eq, f] at hx
        obtain ⟨a, haE, ha_eq⟩ := E.exists_mem_eq_sup' hE (fun a ↦ g a x)
        exact Set.mem_iUnion₂.mpr ⟨a, haE, by simpa [Function.mem_support, ha_eq] using hx⟩
    have hf_bdd : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦
      let ⟨a₀, ha₀⟩ := hE
      ⟨(hg_bdd a₀ x).1.trans (Finset.le_sup' (fun a ↦ g a x) ha₀),
        Finset.sup'_le hE (fun a ↦ g a x) fun a _ ↦ (hg_bdd a x).2⟩
    have hf_one : ∀ x ∈ E, f x = 1 := fun x hx ↦
      le_antisymm (hf_bdd x).2 (by simpa [hg_a x] using Finset.le_sup' (fun a ↦ g a x) hx)
    have hf_sq : ∀ x y : V, (f x - f y) ^ 2 ≤ ∑ a ∈ E, (g a x - g a y) ^ 2 := fun x y ↦ by
      rcases le_total (f y) (f x) with hyx | hxy
      · obtain ⟨a, haE, ha_eq⟩ := E.exists_mem_eq_sup' hE (fun a ↦ g a x)
        have hay : g a y ≤ f y := Finset.le_sup' (fun b ↦ g b y) haE
        have hdiff : f x - f y ≤ g a x - g a y := by dsimp only [f]; rw [ha_eq]; linarith
        exact (sq_le_sq' (by linarith) hdiff).trans
          (Finset.single_le_sum (f := fun b ↦ (g b x - g b y) ^ 2) (fun _ _ ↦ sq_nonneg _) haE)
      · obtain ⟨a, haE, ha_eq⟩ := E.exists_mem_eq_sup' hE (fun a ↦ g a y)
        have hax : g a x ≤ f x := Finset.le_sup' (fun b ↦ g b x) haE
        have hdiff : f y - f x ≤ g a y - g a x := by dsimp only [f]; rw [ha_eq]; linarith
        have hsq' : (f x - f y) ^ 2 ≤ (g a x - g a y) ^ 2 := by
          have := sq_le_sq' (by linarith) hdiff
          linarith [show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring,
            show (g a x - g a y) ^ 2 = (g a y - g a x) ^ 2 by ring]
        exact hsq'.trans
          (Finset.single_le_sum (f := fun b ↦ (g b x - g b y) ^ 2) (fun _ _ ↦ sq_nonneg _) haE)
    let A : Finset V := hf_fin.toFinset ∪ E.biUnion fun a ↦ (hg_fin a).toFinset
    let S : Finset V := A ∪ A.biUnion fun x ↦ G.neighborFinset x
    have hA_sub : ∀ {h : V → ℝ} (hh : (Function.support h).Finite),
        (hh.toFinset ⊆ A) → Function.support h ⊆ (S : Set V) ∧
          ∀ x ∈ Function.support h, Function.support (G.unitConductance x) ⊆ (S : Set V) :=
      fun hh hsub ↦ ⟨fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
          (hsub (hh.mem_toFinset.mpr hx))), fun x hx y hy ↦ by
        rw [G.support_unitConductance x, ← G.coe_neighborFinset x] at hy
        exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, hsub (hh.mem_toFinset.mpr hx), Finset.mem_coe.mp hy⟩))⟩
    have hfS := hA_sub hf_fin Finset.subset_union_left
    have hgS : ∀ a ∈ E, Function.support (g a) ⊆ (S : Set V) ∧
        ∀ x ∈ Function.support (g a), Function.support (G.unitConductance x) ⊆ (S : Set V) :=
      fun a ha ↦ hA_sub (hg_fin a)
        ((Finset.subset_biUnion_of_mem (fun b ↦ (hg_fin b).toFinset) ha).trans
          Finset.subset_union_right)
    have hEa : ∀ a ∈ E, infNetworkEnergy G.unitConductance (g a) =
        (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (g a x - g a y) ^ 2 :=
      fun a ha ↦ infNetworkEnergy_eq_half_sum_of_support_subset hc (hgS a ha).1 (hgS a ha).2
    have hle_sum : infNetworkEnergy G.unitConductance f ≤
        ∑ a ∈ E, infNetworkEnergy G.unitConductance (g a) := by
      rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hfS.1 hfS.2,
        Finset.sum_congr rfl hEa, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ x ∈ S, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2
          ≤ ∑ x ∈ S, ∑ y ∈ S,
              ∑ a ∈ E, (G.unitConductance x y : ℝ) * (g a x - g a y) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (hf_sq x y) (NNReal.coe_nonneg _)
        _ = ∑ x ∈ S, ∑ a ∈ E, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (g a x - g a y) ^ 2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a ∈ E, ∑ x ∈ S, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (g a x - g a y) ^ 2 :=
            Finset.sum_comm
    have hsum_lt : ∑ a ∈ E, infNetworkEnergy G.unitConductance (g a) < ε :=
      (Finset.sum_lt_sum_of_nonempty hE fun a _ ↦ hg_en a).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hk_pos.ne'])
    exact ⟨f, hf_fin, hf_bdd, hf_one, hle_sum.trans_lt hsum_lt⟩

end IsRecurrentGraphAPI

/-! ### 2. Rayleigh Monotonicity and Graph Isomorphism Invariance -/

section RayleighAndIso

private lemma effectiveConductanceInf_iso_le {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (a : V) :
    effectiveConductanceInf H.unitConductance (e a) ≤
      effectiveConductanceInf G.unitConductance a := by
  classical
  rw [effectiveConductanceInf_def, effectiveConductanceInf_def]
  refine le_csInf ⟨_, fun x ↦ if x = a then 1 else 0, by simp,
    (Set.finite_singleton a).subset fun x hx ↦ ?_, rfl⟩ ?_
  · simp only [Function.mem_support, ne_eq] at hx; by_cases hxa : x = a <;> simp_all
  rintro _ ⟨f, hfa, hfin, rfl⟩
  let g : W → ℝ := fun y ↦ f (e.symm y)
  have hg_fin : (Function.support g).Finite := by
    rw [show Function.support g = e '' Function.support f from by
      ext y; simp only [Function.mem_support, ne_eq, Set.mem_image, g]
      exact ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩]
    exact hfin.image e
  have h_en : infNetworkEnergy H.unitConductance g = infNetworkEnergy G.unitConductance f := by
    rw [infNetworkEnergy_def, infNetworkEnergy_def]; congr 1
    rw [← finsum_comp_equiv e.toEquiv]; refine finsum_congr fun x ↦ ?_
    rw [← finsum_comp_equiv e.toEquiv]; refine finsum_congr fun y ↦ ?_
    have hadj : H.Adj (e x) (e y) ↔ G.Adj x y := e.map_rel_iff
    have hc : H.unitConductance (e x) (e y) = G.unitConductance x y := by
      by_cases h : G.Adj x y
      · rw [H.unitConductance_of_adj (hadj.mpr h), G.unitConductance_of_adj h]
      · rw [H.unitConductance_of_not_adj (fun hh ↦ h (hadj.mp hh)), G.unitConductance_of_not_adj h]
    simp [g, hc]
  rw [← h_en, ← effectiveConductanceInf_def]
  exact effectiveConductanceInf_le_infNetworkEnergy H.unitConductance (by simp [g, hfa]) hg_fin

/-- Graph isomorphism invariance of `SimpleGraph.IsRecurrentGraph`. -/
theorem Iso.isRecurrentGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsRecurrentGraph ↔ H.IsRecurrentGraph := by
  have heff : ∀ a : V, effectiveConductanceInf H.unitConductance (e a) =
      effectiveConductanceInf G.unitConductance a :=
    fun a ↦ le_antisymm (effectiveConductanceInf_iso_le e a) (by
      have h := effectiveConductanceInf_iso_le e.symm (e a); simpa using h)
  constructor
  · intro hG
    have : Nonempty W := let ⟨v⟩ := hG.connected.nonempty; ⟨e v⟩
    refine ⟨⟨fun u v ↦ (e.symm.reachable_iff).mp (hG.connected (e.symm u) (e.symm v))⟩,
      fun b ↦ ?_⟩
    rw [← e.apply_symm_apply b, heff (e.symm b)]; exact hG.2 (e.symm b)
  · intro hH
    have : Nonempty V := let ⟨w⟩ := hH.connected.nonempty; ⟨e.symm w⟩
    refine ⟨⟨fun u v ↦ (e.reachable_iff).mp (hH.connected (e u) (e v))⟩, fun a ↦ ?_⟩
    rw [← heff a]; exact hH.2 (e a)

/-- **General Rayleigh monotonicity along injective graph homomorphisms.** If `ι : W → V` is
injective and maps `H`-edges to `G`-edges, `[G.LocallyFinite]`, `H.Connected`, and
`G.IsRecurrentGraph`, then `H.IsRecurrentGraph`. -/
theorem IsRecurrentGraph.of_adj_injective {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [G.LocallyFinite] {ι : W → V} (hι : Function.Injective ι)
    (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (ι u) (ι v))
    (hH : H.Connected) (hG : G.IsRecurrentGraph) :
    H.IsRecurrentGraph := by
  classical
  have hH_loc : H.LocallyFinite := fun u ↦
    Fintype.ofInjective
      (fun v : H.neighborSet u ↦ (⟨ι v.val, hadj v.property⟩ : G.neighborSet (ι u)))
      fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))
  let hcG := G.isLocallyFiniteConductance_unitConductance
  let hcH := H.isLocallyFiniteConductance_unitConductance
  refine ⟨hH, fun a ↦ le_antisymm ?_ (effectiveConductanceInf_nonneg _ a)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨f, hfa, hfin, he⟩ := exists_potential_lt_of_effectiveConductanceInf_lt G
    (by rw [hG.2 (ι a)]; exact hε)
  let g : W → ℝ := fun u ↦ f (ι u)
  have hg_fin : (Function.support g).Finite := hfin.preimage hι.injOn
  let T : Finset W := hg_fin.toFinset ∪ hg_fin.toFinset.biUnion fun u ↦ H.neighborFinset u
  let S : Finset V :=
    T.image ι ∪ (hfin.toFinset ∪ hfin.toFinset.biUnion fun x ↦ G.neighborFinset x)
  have hTg : Function.support g ⊆ (T : Set W) := fun u hu ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hg_fin.mem_toFinset.mpr hu))
  have hTnb : ∀ u ∈ Function.support g, Function.support (H.unitConductance u) ⊆ (T : Set W) :=
    fun u hu v hv ↦ by
    rw [H.support_unitConductance u, ← H.coe_neighborFinset u] at hv
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨u, hg_fin.mem_toFinset.mpr hu, Finset.mem_coe.mp hv⟩))
  have hSf : Function.support f ⊆ (S : Set V) := fun x hx ↦ Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hx)))
  have hSnb : ∀ x ∈ Function.support f, Function.support (G.unitConductance x) ⊆ (S : Set V) :=
    fun x hx y hy ↦ by
    rw [G.support_unitConductance x, ← G.coe_neighborFinset x] at hy
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hfin.mem_toFinset.mpr hx, Finset.mem_coe.mp hy⟩)))
  have h_energy : infNetworkEnergy H.unitConductance g ≤ infNetworkEnergy G.unitConductance f := by
    rw [infNetworkEnergy_eq_half_sum_of_support_subset hcH hTg hTnb,
      infNetworkEnergy_eq_half_sum_of_support_subset hcG hSf hSnb]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hstep1 : ∑ u ∈ T, ∑ v ∈ T, (H.unitConductance u v : ℝ) * (g u - g v) ^ 2 ≤
        ∑ u ∈ T, ∑ v ∈ T, (G.unitConductance (ι u) (ι v) : ℝ) * (f (ι u) - f (ι v)) ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (by
          by_cases hHuv : H.Adj u v
          · rw [H.unitConductance_of_adj hHuv, G.unitConductance_of_adj (hadj hHuv)]
          · rw [H.unitConductance_of_not_adj hHuv, NNReal.coe_zero]; exact NNReal.coe_nonneg _)
          (sq_nonneg _)
    have hstep2 : ∑ u ∈ T, ∑ v ∈ T, (G.unitConductance (ι u) (ι v) : ℝ) * (f (ι u) - f (ι v)) ^ 2 =
        ∑ x ∈ T.image ι, ∑ y ∈ T.image ι, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2 := by
      rw [Finset.sum_congr rfl fun u _ ↦ (Finset.sum_image (f := fun y ↦
          (G.unitConductance (ι u) y : ℝ) * (f (ι u) - f y) ^ 2) fun _ _ _ _ hv ↦ hι hv).symm]
      exact (Finset.sum_image (f := fun x ↦ ∑ y ∈ T.image ι,
        (G.unitConductance x y : ℝ) * (f x - f y) ^ 2) fun _ _ _ _ huv ↦ hι huv).symm
    have hstep3 : ∑ x ∈ T.image ι, ∑ y ∈ T.image ι, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2 ≤
        ∑ x ∈ S, ∑ y ∈ S, (G.unitConductance x y : ℝ) * (f x - f y) ^ 2 :=
      (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left fun _ _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _))
    exact hstep1.trans (hstep2.le.trans hstep3)
  exact (effectiveConductanceInf_le_infNetworkEnergy H.unitConductance hfa hg_fin).trans
    (h_energy.trans_lt he).le

/-- **Rayleigh monotonicity for connected subgraphs.** If `H ≤ G`, `[G.LocallyFinite]`,
`H.Connected`, and `G.IsRecurrentGraph`, then `H.IsRecurrentGraph`. -/
theorem IsRecurrentGraph.mono_connected {V : Type*} {G H : SimpleGraph V} [G.LocallyFinite]
    (hle : H ≤ G) (hH : H.Connected) (hG : G.IsRecurrentGraph) : H.IsRecurrentGraph :=
  hG.of_adj_injective Function.injective_id (fun _ _ h ↦ hle h) hH

/-- Connected subgraphs (`H : G.Subgraph`) of a locally finite recurrent graph are recurrent. -/
theorem Subgraph.isRecurrentGraph_coe {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {H : G.Subgraph} (hH : H.coe.Connected) (hG : G.IsRecurrentGraph) : H.coe.IsRecurrentGraph :=
  hG.of_adj_injective Subtype.coe_injective (fun _ _ h ↦ H.adj_sub h) hH

/-- Connected vertex-induced subgraphs of a locally finite recurrent graph are recurrent. -/
theorem IsRecurrentGraph.induce {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {s : Set V}
    (hs : (G.induce s).Connected) (hG : G.IsRecurrentGraph) : (G.induce s).IsRecurrentGraph :=
  hG.of_adj_injective Subtype.coe_injective (fun _ _ h ↦ h) hs

end RayleighAndIso

/-! ### 3. Ball Growth, Linear-Growth Recurrence, and Quasi-Isometry Invariance to `ℤ` -/

section GrowthAndQuasiIsometry

private lemma edist_ball_succ_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (x : V) {R : ℕ} (hfin : {y : V | G.edist x y ≤ (R : ℕ∞)}.Finite) :
    {y : V | G.edist x y ≤ ((R + 1 : ℕ) : ℕ∞)} ⊆
      ((hfin.toFinset.biUnion fun u ↦ insert u (G.neighborFinset u)) : Set V) := by
  intro y hy; simp only [Set.mem_ofPred_eq] at hy
  rw [Finset.mem_coe, Finset.mem_biUnion]
  by_cases hyR : G.edist x y ≤ (R : ℕ∞)
  · exact ⟨y, hfin.mem_toFinset.mpr hyR, Finset.mem_insert_self y _⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy)
    have hp_len : p.length = R + 1 := by
      have h1 : p.length ≤ R + 1 := ENat.natCast_le_natCast.mp (by simpa [hp] using hy)
      have h2 : ¬ p.length ≤ R := fun h ↦ hyR (by simpa [hp] using ENat.natCast_le_natCast.mpr h)
      omega
    cases hq : p.reverse with
    | nil => have h0 : p.reverse.length = 0 := by rw [hq]; rfl
             rw [Walk.length_reverse, hp_len] at h0; omega
    | @cons _ u _ hadj q' =>
      have hqu : q'.length = R := by
        have hlen : (Walk.cons hadj q').length = p.reverse.length := by rw [hq]
        simp only [Walk.length_cons, Walk.length_reverse, hp_len] at hlen; omega
      have hu_edist : G.edist x u ≤ (R : ℕ∞) := by
        rw [edist_comm]; simpa [hqu] using q'.edist_le
      exact ⟨u, hfin.mem_toFinset.mpr hu_edist,
        Finset.mem_insert_of_mem ((G.mem_neighborFinset u y).mpr hadj.symm)⟩

private lemma edist_le_zero_eq_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    {y : V | G.edist x y ≤ ((0 : ℕ) : ℕ∞)} = {x} := by
  ext y; simp only [Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero,
    edist_eq_zero_iff, Set.mem_singleton_iff]; exact eq_comm

private lemma finite_edist_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (x : V) :
    ∀ R : ℕ, {y : V | G.edist x y ≤ (R : ℕ∞)}.Finite
  | 0 => by rw [edist_le_zero_eq_singleton]; exact Set.finite_singleton x
  | R + 1 => by
    classical
    exact (Finset.finite_toSet _).subset (edist_ball_succ_subset G x (finite_edist_le G x R))

private lemma ncard_edist_le_pow {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) (x : V) :
    ∀ R : ℕ, {y : V | G.edist x y ≤ (R : ℕ∞)}.ncard ≤ (d + 1) ^ R
  | 0 => by rw [edist_le_zero_eq_singleton]; simp
  | R + 1 => by
    classical
    have ih_fin := finite_edist_le G x R
    let BR : Finset V := ih_fin.toFinset
    let U : Finset V := BR.biUnion fun u ↦ insert u (G.neighborFinset u)
    have hcard_le : {y : V | G.edist x y ≤ ((R + 1 : ℕ) : ℕ∞)}.ncard ≤ U.card := by
      rw [← Set.ncard_coe_finset U]
      exact Set.ncard_le_ncard (edist_ball_succ_subset G x ih_fin) U.finite_toSet
    have hU_card : U.card ≤ BR.card * (d + 1) := by
      calc U.card ≤ ∑ u ∈ BR, (insert u (G.neighborFinset u)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ BR, (d + 1) := Finset.sum_le_sum fun u _ ↦ by
            have h1 := Finset.card_insert_le u (G.neighborFinset u)
            rw [G.card_neighborFinset_eq_degree] at h1; have := hdeg u; omega
        _ = BR.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hBR_eq : BR.card = {y : V | G.edist x y ≤ (R : ℕ∞)}.ncard := by
      rw [← Set.ncard_coe_finset BR, ih_fin.coe_toFinset]
    calc {y : V | G.edist x y ≤ ((R + 1 : ℕ) : ℕ∞)}.ncard ≤ U.card := hcard_le
      _ ≤ BR.card * (d + 1) := hU_card
      _ ≤ (d + 1) ^ R * (d + 1) := by
          rw [hBR_eq]; exact Nat.mul_le_mul_right _ (ncard_edist_le_pow G hdeg x R)
      _ = (d + 1) ^ (R + 1) := by rw [pow_succ]

private lemma dist_ball_eq_edist_ball {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x : V) (R : ℕ) : {y : V | G.dist x y ≤ R} = {y : V | G.edist x y ≤ (R : ℕ∞)} := by
  ext y; simp only [Set.mem_ofPred_eq, ← (hconn x y).coe_dist_eq_edist, ENat.natCast_le_natCast]

private lemma finite_dist_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (x : V) (R : ℕ) : {y : V | G.dist x y ≤ R}.Finite := by
  rw [dist_ball_eq_edist_ball hconn x R]; exact finite_edist_le G x R

/-- In a locally finite connected simple graph of bounded degree `∀ v, G.degree v ≤ d`, every
metric ball `{y | G.dist x y ≤ R}` has cardinality at most `(d + 1) ^ R`. -/
theorem ncard_dist_le_pow_maxDegree {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) (x : V) (R : ℕ) :
    {y : V | G.dist x y ≤ R}.ncard ≤ (d + 1) ^ R := by
  rw [dist_ball_eq_edist_ball hconn x R]; exact ncard_edist_le_pow G hdeg x R

/-- **Linear-ball-growth recurrence criterion.** A locally finite connected graph `G` with bounded
degree and linear ball volume growth around some base vertex `o : V` is recurrent. -/
theorem isRecurrentGraph_of_linear_ball_growth {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hconn : G.Connected) {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (hgrowth : ∃ o : V, ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ({v : V | G.dist o v ≤ N}.ncard : ℝ) ≤ C * N) :
    G.IsRecurrentGraph := by
  classical
  obtain ⟨o, C, hC⟩ := hgrowth
  have hc := G.isLocallyFiniteConductance_unitConductance
  refine (isRecurrentGraph_iff_exists_effectiveConductanceInf_eq_zero hconn).mpr ⟨o, ?_⟩
  let f : ℕ → V → ℝ := fun n x ↦ max 0 (1 - (G.dist o x : ℝ) / ((n + 1 : ℕ) : ℝ))
  have hfa : ∀ n : ℕ, f n o = 1 := fun n ↦ by simp [f]
  have hsupp_lt : ∀ (n : ℕ) (x : V), x ∈ Function.support (f n) → G.dist o x < n + 1 :=
    fun n x hx ↦ by
      by_contra hge; rw [not_lt] at hge
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h1 : 1 ≤ (G.dist o x : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        (one_le_div hpos).mpr (by exact_mod_cast hge)
      simp only [Function.mem_support, ne_eq, f] at hx; exact hx (max_eq_left (by linarith))
  have hfin : ∀ n : ℕ, (Function.support (f n)).Finite := fun n ↦
    (finite_dist_le hconn o (n + 1)).subset fun x hx ↦ (hsupp_lt n x hx).le
  have henergy : ∀ n : ℕ, infNetworkEnergy G.unitConductance (f n) ≤
      ((C * (d : ℝ)) / 2) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    let N : ℕ := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let B : Finset V := (finite_dist_le hconn o N).toFinset
    have hSB : Function.support (f n) ⊆ (B : Set V) := fun x hx ↦ by
      rw [(finite_dist_le hconn o N).coe_toFinset]; exact (hsupp_lt n x hx).le
    have hnbB : ∀ x ∈ Function.support (f n),
        Function.support (G.unitConductance x) ⊆ (B : Set V) := fun x hx y hy ↦ by
      rw [(finite_dist_le hconn o N).coe_toFinset]
      rw [G.support_unitConductance x, mem_neighborSet] at hy
      have htri := hconn.dist_triangle (u := o) (v := x) (w := y)
      rw [dist_eq_one_iff_adj.mpr hy] at htri
      have := hsupp_lt n x hx; exact show G.dist o y ≤ N by omega
    rw [infNetworkEnergy_eq_half_sum_of_support_subset hc hSB hnbB]
    have hdiff : ∀ x y : V, G.Adj x y → (f n x - f n y) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 :=
      fun x y hadj ↦ by
      have h1 : G.dist o x ≤ G.dist o y + 1 := by
        simpa [dist_eq_one_iff_adj.mpr hadj.symm] using
          hconn.dist_triangle (u := o) (v := y) (w := x)
      have h2 : G.dist o y ≤ G.dist o x + 1 := by
        simpa [dist_eq_one_iff_adj.mpr hadj] using hconn.dist_triangle (u := o) (v := x) (w := y)
      have habs_dist : |(G.dist o x : ℝ) - (G.dist o y : ℝ)| ≤ 1 := by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [show (G.dist o x : ℝ) ≤ (G.dist o y : ℝ) + 1 by exact_mod_cast h1],
          by linarith [show (G.dist o y : ℝ) ≤ (G.dist o x : ℝ) + 1 by exact_mod_cast h2]⟩
      have habs_f : |f n x - f n y| ≤ 1 / (N : ℝ) := by
        have hmax := abs_max_zero_sub_le (1 - (G.dist o x : ℝ) / (N : ℝ))
          (1 - (G.dist o y : ℝ) / (N : ℝ))
        have heq : |(1 - (G.dist o x : ℝ) / (N : ℝ)) - (1 - (G.dist o y : ℝ) / (N : ℝ))| =
            |(G.dist o x : ℝ) - (G.dist o y : ℝ)| / (N : ℝ) := by
          rw [show (1 - (G.dist o x : ℝ) / (N : ℝ)) - (1 - (G.dist o y : ℝ) / (N : ℝ)) =
            -((G.dist o x : ℝ) - (G.dist o y : ℝ)) / (N : ℝ) by ring,
            abs_div, abs_neg, abs_of_pos hN_pos]
        exact (hmax.trans_eq heq).trans (div_le_div_of_nonneg_right habs_dist hN_pos.le)
      exact sq_le_sq' (by linarith [abs_nonneg (f n x - f n y), abs_le.mp habs_f])
        (abs_le.mp habs_f).2
    have hrow : ∀ x ∈ B, ∑ y ∈ B, (G.unitConductance x y : ℝ) * (f n x - f n y) ^ 2 ≤
        (d : ℝ) * (1 / (N : ℝ)) ^ 2 := fun x _ ↦ by
      calc ∑ y ∈ B, (G.unitConductance x y : ℝ) * (f n x - f n y) ^ 2
          ≤ ∑ y ∈ B, (G.unitConductance x y : ℝ) * (1 / (N : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun y _ ↦ by
              by_cases hadj : G.Adj x y
              · exact mul_le_mul_of_nonneg_left (hdiff x y hadj) (NNReal.coe_nonneg _)
              · simp [G.unitConductance_of_not_adj hadj]
        _ = (∑ y ∈ B, (G.unitConductance x y : ℝ)) * (1 / (N : ℝ)) ^ 2 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (G.degree x : ℝ) * (1 / (N : ℝ)) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← G.infVertexConductance_unitConductance x,
              infVertexConductance_eq_sum G.unitConductance x
                (by rw [G.support_unitConductance x, G.coe_neighborFinset x])]
            have hle_supp := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun y ↦ (G.unitConductance x y : ℝ))
              (Finset.subset_union_left (s₁ := B) (s₂ := G.neighborFinset x))
              fun _ _ _ ↦ NNReal.coe_nonneg _
            have heq_supp : ∑ y ∈ B ∪ G.neighborFinset x, (G.unitConductance x y : ℝ) =
                ∑ y ∈ G.neighborFinset x, (G.unitConductance x y : ℝ) := by
              rw [Finset.sum_subset
                (Finset.subset_union_right (s₁ := B) (s₂ := G.neighborFinset x))]
              intro y _ hy; rw [G.mem_neighborFinset] at hy; simp [G.unitConductance_of_not_adj hy]
            linarith [hle_supp, heq_supp]
        _ ≤ (d : ℝ) * (1 / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdeg x)) (sq_nonneg _)
    have hcard_le : (B.card : ℝ) ≤ C * (N : ℝ) := by
      rw [show (B.card : ℝ) = ({v : V | G.dist o v ≤ N}.ncard : ℝ) by
        rw [← Set.ncard_coe_finset B, (finite_dist_le hconn o N).coe_toFinset]]
      exact hC N (by omega)
    calc (1 / 2 : ℝ) * ∑ x ∈ B, ∑ y ∈ B, (G.unitConductance x y : ℝ) * (f n x - f n y) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ _x ∈ B, ((d : ℝ) * (1 / (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow) (by positivity)
      _ = (1 / 2 : ℝ) * ((B.card : ℝ) * ((d : ℝ) * (1 / (N : ℝ)) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 2 : ℝ) * ((C * (N : ℝ)) * ((d : ℝ) * (1 / (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity))
            (by positivity)
      _ = ((C * (d : ℝ)) / 2) / (N : ℝ) := by field_simp [hN_pos.ne']
  have h1 := tendsto_const_div_atTop_nhds_zero_nat ((C * (d : ℝ)) / 2)
  have hcomp : (fun n : ℕ ↦ ((C * (d : ℝ)) / 2) / ((n + 1 : ℕ) : ℝ)) =
      (fun n : ℕ ↦ ((C * (d : ℝ)) / 2) / (n : ℝ)) ∘ (fun n : ℕ ↦ n + 1) := rfl
  exact effectiveConductanceInf_eq_zero_of_tendsto G.unitConductance hfa hfin
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hcomp ▸ h1.comp (tendsto_add_atTop_nat 1))
      (fun n ↦ infNetworkEnergy_nonneg _ (f n)) henergy)

/-- **Quasi-isometric embedding into `ℝ` implies recurrence under bounded degree.** If `G` is a
locally finite connected graph with bounded degree and admits a quasi-isometric embedding
`G.WithGraphDist → ℝ`, then `G.IsRecurrentGraph`. -/
theorem isRecurrentGraph_of_isQuasiIsometricEmbedding_real {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [hconn : Fact G.Connected] (hdeg : ∃ d : ℕ, ∀ v : V, G.degree v ≤ d)
    {L C : ℝ} {f : G.WithGraphDist → ℝ} (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    G.IsRecurrentGraph := by
  classical
  obtain ⟨d, hd⟩ := hdeg
  obtain ⟨o⟩ := hconn.out.nonempty
  let R₀ : ℕ := Nat.floor (L * (1 + C))
  have hunit_interval : ∀ a : ℝ,
      {x : V | f (.ofVert x) ∈ Set.Icc a (a + 1)}.Finite ∧
      {x : V | f (.ofVert x) ∈ Set.Icc a (a + 1)}.ncard ≤ (d + 1) ^ R₀ := fun a ↦ by
    let U : Set V := {x : V | f (.ofVert x) ∈ Set.Icc a (a + 1)}
    rcases U.eq_empty_or_nonempty with hU | ⟨x₀, hx₀⟩
    · have hU' : {x : V | a ≤ f (.ofVert x) ∧ f (.ofVert x) ≤ a + 1} = ∅ := hU; simp [hU']
    · have hsub : U ⊆ {x : V | G.dist x₀ x ≤ R₀} := fun x hx ↦ by
        have hdist_f : Dist.dist (f (.ofVert x)) (f (.ofVert x₀)) ≤ 1 := by
          rw [Real.dist_eq, abs_le]
          have h1 : a ≤ f (.ofVert x) ∧ f (.ofVert x) ≤ a + 1 := hx
          have h2 : a ≤ f (.ofVert x₀) ∧ f (.ofVert x₀) ≤ a + 1 := hx₀
          exact ⟨by linarith, by linarith⟩
        have hlo := hf.le_dist (.ofVert x) (.ofVert x₀)
        rw [dist_withGraphDist, realDist_def] at hlo; dsimp only at hlo
        have hdist_le : (G.dist x₀ x : ℝ) ≤ L * (1 + C) := by
          rw [dist_comm]
          have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * (G.dist x x₀ : ℝ) ≤ 1 + C by linarith)
            hf.pos.le
          rwa [mul_inv_cancel_left₀ hf.pos.ne'] at hmul
        exact Nat.le_floor hdist_le
      have hfin_ball := finite_dist_le hconn.out x₀ R₀
      exact ⟨hfin_ball.subset hsub, (Set.ncard_le_ncard hsub hfin_ball).trans
        (G.ncard_dist_le_pow_maxDegree hconn.out hd x₀ R₀)⟩
  refine isRecurrentGraph_of_linear_ball_growth G hconn.out hd
    ⟨o, (2 * L + 2 * C + 3) * (((d + 1) ^ R₀ : ℕ) : ℝ), fun N hN ↦ ?_⟩
  let M : ℕ := Nat.ceil (L * (N : ℝ) + C)
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcover : {v : V | G.dist o v ≤ N} ⊆
      ⋃ m ∈ I, {v : V | f (.ofVert v) ∈
        Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)} := fun v hv ↦ by
    have hhi := hf.dist_le (.ofVert o) (.ofVert v)
    rw [dist_withGraphDist, realDist_def, Real.dist_eq] at hhi; dsimp only at hhi
    have hbound : |f (.ofVert o) - f (.ofVert v)| ≤ (M : ℝ) := by
      have h1 : L * (G.dist o v : ℝ) + C ≤ L * (N : ℝ) + C := by
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hf.pos.le]
      exact hhi.trans (h1.trans (Nat.le_ceil _))
    let t : ℝ := f (.ofVert v) - f (.ofVert o)
    let m : ℤ := ⌊t⌋
    have ht_lo : -(M : ℝ) ≤ t := by have := (abs_le.mp hbound).2; dsimp only [t]; linarith
    have ht_hi : t ≤ (M : ℝ) := by have := (abs_le.mp hbound).1; dsimp only [t]; linarith
    refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr
      ⟨Int.le_floor.mpr (by exact_mod_cast ht_lo),
        by exact_mod_cast (Int.floor_le t).trans ht_hi⟩, ?_⟩
    exact ⟨by linarith [Int.floor_le t], by linarith [(Int.lt_floor_add_one t).le]⟩
  have hfin_u : (⋃ m ∈ I, {v : V | f (.ofVert v) ∈
      Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)}).Finite :=
    I.finite_toSet.biUnion fun m _ ↦ (hunit_interval (f (.ofVert o) + (m : ℝ))).1
  have hncard_le : {v : V | G.dist o v ≤ N}.ncard ≤
      ∑ m ∈ I, {v : V | f (.ofVert v) ∈
        Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)}.ncard := by
    refine (Set.ncard_le_ncard hcover hfin_u).trans ?_
    let Ufin : Finset V := I.biUnion fun m ↦ (hunit_interval (f (.ofVert o) + (m : ℝ))).1.toFinset
    have hUeq : (⋃ m ∈ I, {v : V | f (.ofVert v) ∈
        Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)}) = (Ufin : Set V) := by
      ext v; simp [Ufin]
    rw [hUeq, Set.ncard_coe_finset]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum_nat : (∑ m ∈ I, {v : V | f (.ofVert v) ∈
      Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)}.ncard) ≤
      I.card * (d + 1) ^ R₀ := by
    calc ∑ m ∈ I, {v : V | f (.ofVert v) ∈
          Set.Icc (f (.ofVert o) + (m : ℝ)) (f (.ofVert o) + (m : ℝ) + 1)}.ncard
        ≤ ∑ _m ∈ I, (d + 1) ^ R₀ :=
          Finset.sum_le_sum fun m _ ↦ (hunit_interval (f (.ofVert o) + (m : ℝ))).2
      _ = I.card * (d + 1) ^ R₀ := by rw [Finset.sum_const, smul_eq_mul]
  have hI_card : (I.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by
    have hcard : I.card = 2 * M + 1 := by rw [Int.card_Icc]; omega
    exact_mod_cast hcard.le
  have hM_le : (M : ℝ) ≤ L * (N : ℝ) + C + 1 :=
    (Nat.ceil_lt_add_one (by positivity [hf.pos, hf.nonneg])).le
  have hI_lin : (I.card : ℝ) ≤ (2 * L + 2 * C + 3) * (N : ℝ) := by
    have h1_N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (I.card : ℝ) ≤ 2 * (L * (N : ℝ) + C + 1) + 1 := by linarith
      _ = 2 * L * (N : ℝ) + 2 * C + 3 := by ring
      _ ≤ 2 * L * (N : ℝ) + 2 * (C * (N : ℝ)) + 3 * (N : ℝ) := by nlinarith [hf.nonneg]
      _ = (2 * L + 2 * C + 3) * (N : ℝ) := by ring
  have hpow_nn : (0 : ℝ) ≤ (((d + 1) ^ R₀ : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ({v : V | G.dist o v ≤ N}.ncard : ℝ)
      ≤ ((I.card * (d + 1) ^ R₀ : ℕ) : ℝ) := by exact_mod_cast hncard_le.trans hsum_nat
    _ = (I.card : ℝ) * (((d + 1) ^ R₀ : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((2 * L + 2 * C + 3) * (N : ℝ)) * (((d + 1) ^ R₀ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hI_lin hpow_nn
    _ = (2 * L + 2 * C + 3) * (((d + 1) ^ R₀ : ℕ) : ℝ) * (N : ℝ) := by ring

/-- **Quasi-isometry to `ℤ` implies recurrence under bounded degree.** If `G` is a locally finite
connected graph with bounded degree such that `G.WithGraphDist` is quasi-isometric to `ℤ`, then
`G.IsRecurrentGraph`. -/
theorem isRecurrentGraph_of_isQuasiIsometric_int {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [Fact G.Connected] (hdeg : ∃ d : ℕ, ∀ v : V, G.degree v ≤ d)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℤ) :
    G.IsRecurrentGraph := by
  obtain ⟨L, C, f, hf⟩ := hqi
  exact isRecurrentGraph_of_isQuasiIsometricEmbedding_real G hdeg
    ((Metric.isQuasiIsometry_intCast_real.isQuasiIsometricEmbedding).comp
      hf.isQuasiIsometricEmbedding)

end GrowthAndQuasiIsometry

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

private lemma latticeGraph_one_dist_le_natAbs (x y : Fin 1 → ℤ) :
    (latticeGraph 1).dist x y ≤ (x 0 - y 0).natAbs := by
  suffices h : ∀ (k : ℕ) (a b : Fin 1 → ℤ), (a 0 - b 0).natAbs = k →
      (latticeGraph 1).dist a b ≤ k from h _ x y rfl
  intro k; induction k with
  | zero =>
    intro a b hk
    have h0 : a 0 = b 0 := Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    rw [show a = b from funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h0]; simp
  | succ k ih =>
    intro a b hk
    rcases le_or_gt (a 0) (b 0) with hab | hba
    · let a' : Fin 1 → ℤ := fun _ ↦ a 0 + 1
      have hadj : (latticeGraph 1).Adj a a' :=
        ⟨(0, true), funext fun i ↦ by fin_cases i; simp [a']⟩
      have htri := (connected_latticeGraph 1).dist_triangle (u := a) (v := a') (w := b)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      exact htri.trans (by linarith [ih a' b (by dsimp [a']; omega)])
    · let a' : Fin 1 → ℤ := fun _ ↦ a 0 - 1
      have hadj : (latticeGraph 1).Adj a a' :=
        ⟨(0, false), funext fun i ↦ by fin_cases i; simp [a', sub_eq_add_neg]⟩
      have htri := (connected_latticeGraph 1).dist_triangle (u := a) (v := a') (w := b)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      exact htri.trans (by linarith [ih a' b (by dsimp [a']; omega)])

private lemma natAbs_le_walk_length_latticeGraph_one :
    ∀ {x y : Fin 1 → ℤ} (p : (latticeGraph 1).Walk x y), (x 0 - y 0).natAbs ≤ p.length
  | x, _, .nil => by simp
  | x, y, .cons (v := u) hadj q => by
    have h1 : |x 0 - u 0| = 1 := by
      simpa using (latticeGraph_adj_iff_sum_abs_sub_eq_one 1 x u).mp hadj
    have hstep : (x 0 - u 0).natAbs = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1 with h | h <;> rw [h] <;> decide
    have ih := natAbs_le_walk_length_latticeGraph_one q
    simp only [Walk.length_cons]; omega

/-- **Positive `[Nontrivial]` witness (`d = 1`).** The one-dimensional integer lattice
`SimpleGraph.latticeGraph 1` is isometric to `ℤ` and therefore recurrent. -/
theorem isRecurrentGraph_latticeGraph_one : (latticeGraph 1).IsRecurrentGraph := by
  have : Fact (latticeGraph 1).Connected := ⟨connected_latticeGraph 1⟩
  let e : (latticeGraph 1).WithGraphDist ≃ᵢ ℤ :=
    { toFun := fun x ↦ x.toVert 0
      invFun := fun n ↦ .ofVert (fun _ ↦ n)
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        obtain ⟨p, hp⟩ := (connected_latticeGraph 1).exists_walk_length_eq_dist x.toVert y.toVert
        have hdist_eq : (latticeGraph 1).dist x.toVert y.toVert =
            (x.toVert 0 - y.toVert 0).natAbs :=
          le_antisymm (latticeGraph_one_dist_le_natAbs x.toVert y.toVert)
            (hp ▸ natAbs_le_walk_length_latticeGraph_one p)
        rw [Int.dist_eq, dist_withGraphDist, realDist_def, hdist_eq,
          ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub] }
  exact isRecurrentGraph_of_isQuasiIsometric_int (latticeGraph 1)
    ⟨2, fun x ↦ by rw [degree_latticeGraph]⟩ e.isQuasiIsometric

/-- **Positive `[Nontrivial]` witness (`d = 2`).** The two-dimensional integer lattice
`SimpleGraph.latticeGraph 2` is recurrent. -/
theorem isRecurrentGraph_latticeGraph_two : (latticeGraph 2).IsRecurrentGraph := by
  rw [isRecurrentGraph_iff_not_isTransientChain_srwMatrix (connected_latticeGraph 2)]
  exact not_isTransientChain_srwMatrix_latticeGraph_two

/-- **Negative `[Nontrivial]` witness (`d = 3`).** The three-dimensional integer lattice
`SimpleGraph.latticeGraph 3` is connected and `6`-regular, yet not recurrent. -/
theorem not_isRecurrentGraph_latticeGraph_three : ¬ (latticeGraph 3).IsRecurrentGraph := by
  rw [isRecurrentGraph_iff_not_isTransientChain_srwMatrix (connected_latticeGraph 3), not_not]
  exact isTransientChain_srwMatrix_latticeGraph_three

private abbrev ExpChainVert : Type := {p : ℤ × ℕ // p.2 ≤ 2 ^ p.1.natAbs}

private def expBackbone (n : ℤ) : ExpChainVert := ⟨(n, 0), Nat.zero_le _⟩

private def expBranch (n : ℤ) (k : Fin (2 ^ n.natAbs)) : ExpChainVert := ⟨(n, k.val + 1), k.isLt⟩

private lemma expBranch_inj (n : ℤ) : Function.Injective (expBranch n) := fun _ _ h ↦
  Fin.ext (by have := congrArg (fun z : ExpChainVert ↦ z.val.2) h; dsimp [expBranch] at this; omega)

private def expParallelChainGraph : SimpleGraph ExpChainVert where
  Adj u v :=
    (u.val.2 = 0 ∧ 0 < v.val.2 ∧ (v.val.1 = u.val.1 ∨ u.val.1 = v.val.1 + 1)) ∨
    (v.val.2 = 0 ∧ 0 < u.val.2 ∧ (u.val.1 = v.val.1 ∨ v.val.1 = u.val.1 + 1))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

@[instance_reducible]
private noncomputable def expParallelChainGraph_locallyFinite :
    expParallelChainGraph.LocallyFinite := by
  intro u
  by_cases hu0 : u.val.2 = 0
  · let S : Set ExpChainVert := Set.range (expBranch u.val.1) ∪ Set.range (expBranch (u.val.1 - 1))
    have hS_fin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
    have hsub : expParallelChainGraph.neighborSet u ⊆ S := fun v hv ↦ by
      rcases hv with ⟨_, hvpos, hv1 | hv1⟩ | ⟨hv0, _, _⟩
      · have hv2 : v.val.2 ≤ 2 ^ v.val.1.natAbs := v.property; rw [hv1] at hv2
        exact Or.inl ⟨⟨v.val.2 - 1, by omega⟩,
          Subtype.ext (Prod.ext hv1.symm (by dsimp [expBranch]; omega))⟩
      · have hv2 : v.val.2 ≤ 2 ^ v.val.1.natAbs := v.property
        have h1 : v.val.1 = u.val.1 - 1 := by omega
        rw [h1] at hv2
        exact Or.inr ⟨⟨v.val.2 - 1, by omega⟩,
          Subtype.ext (Prod.ext h1.symm (by dsimp [expBranch]; omega))⟩
      · omega
    exact (hS_fin.subset hsub).fintype
  · let S : Set ExpChainVert := {expBackbone u.val.1, expBackbone (u.val.1 + 1)}
    have hS_fin : S.Finite := (Set.finite_singleton _).insert _
    have hsub : expParallelChainGraph.neighborSet u ⊆ S := fun v hv ↦ by
      rcases hv with ⟨hu0', _, _⟩ | ⟨hv0, _, hu1 | hu1⟩
      · exact absurd hu0' hu0
      · left; exact Subtype.ext (Prod.ext hu1.symm hv0)
      · right; exact Subtype.ext (Prod.ext hu1 hv0)
    exact (hS_fin.subset hsub).fintype

private lemma expParallelChainGraph_adj_backbone (n : ℤ) :
    let v₀ : ExpChainVert := ⟨(n, 1), Nat.one_le_two_pow⟩
    expParallelChainGraph.Adj (expBackbone n) v₀ ∧
    expParallelChainGraph.Adj v₀ (expBackbone (n + 1)) :=
  ⟨Or.inl ⟨rfl, zero_lt_one, Or.inl rfl⟩, Or.inr ⟨rfl, zero_lt_one, Or.inr rfl⟩⟩

private lemma expParallelChainGraph_connected : expParallelChainGraph.Connected := by
  have : Nonempty ExpChainVert := ⟨expBackbone 0⟩
  have hstep : ∀ n : ℤ, expParallelChainGraph.Reachable (expBackbone n) (expBackbone (n + 1)) :=
    fun n ↦ (expParallelChainGraph_adj_backbone n).1.reachable.trans
      (expParallelChainGraph_adj_backbone n).2.reachable
  have hpos : ∀ m : ℕ, expParallelChainGraph.Reachable (expBackbone 0) (expBackbone m) := by
    intro m; induction m with
    | zero => exact Reachable.refl _
    | succ m ih => exact ih.trans (by simpa [Nat.cast_add, Nat.cast_one] using hstep (m : ℤ))
  have hneg : ∀ m : ℕ, expParallelChainGraph.Reachable (expBackbone (-m)) (expBackbone 0) := by
    intro m; induction m with
    | zero => exact Reachable.refl _
    | succ m ih =>
      have h1 := hstep (-(m + 1 : ℕ))
      rw [show -(m + 1 : ℕ) + 1 = (-m : ℤ) by omega] at h1; exact h1.trans ih
  have h0_none : ∀ n : ℤ, expParallelChainGraph.Reachable (expBackbone 0) (expBackbone n) :=
    fun n ↦ by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact hpos m
    · exact (hneg m).symm
  refine ⟨fun u v ↦ ?_⟩
  have hback : ∀ w : ExpChainVert, expParallelChainGraph.Reachable w (expBackbone w.val.1) :=
    fun w ↦ by
    by_cases hw0 : w.val.2 = 0
    · have hw : w = expBackbone w.val.1 := Subtype.ext (Prod.ext rfl hw0)
      conv_lhs => rw [hw]
    · exact Adj.reachable (Or.inr ⟨rfl, Nat.pos_of_ne_zero hw0, Or.inl rfl⟩)
  exact (hback u).trans (((h0_none u.val.1).symm.trans (h0_none v.val.1)).trans (hback v).symm)

private def expChainProj (u : ExpChainVert) : ℤ := 2 * u.val.1 + if u.val.2 = 0 then 0 else 1

private lemma expChainProj_walk_le :
    ∀ {u v : ExpChainVert} (p : expParallelChainGraph.Walk u v),
      |expChainProj u - expChainProj v| ≤ (p.length : ℤ)
  | u, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    have hstep : |expChainProj u - expChainProj w| ≤ 1 := by
      dsimp only [expChainProj]; rw [abs_le]
      rcases hadj with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> split_ifs <;>
        constructor <;> omega
    have htri := abs_sub_le (expChainProj u) (expChainProj w) (expChainProj v)
    have ih := expChainProj_walk_le q; simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private lemma expParallelChainGraph_dist_none_le (m n : ℤ) :
    expParallelChainGraph.dist (expBackbone m) (expBackbone n) ≤ 2 * (m - n).natAbs := by
  suffices h : ∀ (k : ℕ) (a b : ℤ), (a - b).natAbs = k →
      expParallelChainGraph.dist (expBackbone a) (expBackbone b) ≤ 2 * k from h _ m n rfl
  intro k; induction k with
  | zero =>
    intro a b hk
    have hab : a = b := by omega
    rw [hab, dist_self]
  | succ k ih =>
    intro a b hk
    have hstep_fwd : ∀ z : ℤ,
        expParallelChainGraph.dist (expBackbone z) (expBackbone (z + 1)) ≤ 2 := fun z ↦ by
      have hadj := expParallelChainGraph_adj_backbone z
      exact (dist_le (Walk.cons hadj.1 (Walk.cons hadj.2 .nil))).trans (by simp)
    rcases le_or_gt a b with hab | hba
    · have htri := expParallelChainGraph_connected.dist_triangle
        (u := expBackbone a) (v := expBackbone (a + 1)) (w := expBackbone b)
      have ih' := ih (a + 1) b (by omega); linarith [hstep_fwd a]
    · have htri := expParallelChainGraph_connected.dist_triangle
        (u := expBackbone a) (v := expBackbone (a - 1)) (w := expBackbone b)
      have hback : expParallelChainGraph.dist (expBackbone a) (expBackbone (a - 1)) ≤ 2 := by
        rw [dist_comm]; have hf := hstep_fwd (a - 1); rwa [show a - 1 + 1 = a by omega] at hf
      have ih' := ih (a - 1) b (by omega); linarith

private lemma expParallelChainGraph_isQuasiIsometric_int :
    let : Fact expParallelChainGraph.Connected := ⟨expParallelChainGraph_connected⟩
    Metric.IsQuasiIsometric expParallelChainGraph.WithGraphDist ℤ := by
  let : Fact expParallelChainGraph.Connected := ⟨expParallelChainGraph_connected⟩
  refine ⟨1, 2, fun x ↦ 2 * x.toVert.val.1, Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, fun z ↦ ?_⟩
  · simp only [inv_one, one_mul, Int.dist_eq, dist_withGraphDist, realDist_def]
    obtain ⟨p, hp⟩ := expParallelChainGraph_connected.exists_walk_length_eq_dist x.toVert y.toVert
    have h1 : |expChainProj x.toVert - expChainProj y.toVert| ≤
        (expParallelChainGraph.dist x.toVert y.toVert : ℤ) := hp ▸ expChainProj_walk_le p
    have hx_diff : |expChainProj x.toVert - 2 * x.toVert.val.1| ≤ 1 := by
      dsimp only [expChainProj]; split_ifs <;> norm_num
    have hy_diff : |expChainProj y.toVert - 2 * y.toVert.val.1| ≤ 1 := by
      dsimp only [expChainProj]; split_ifs <;> norm_num
    have hlo_int : |2 * x.toVert.val.1 - 2 * y.toVert.val.1| - 2 ≤
        (expParallelChainGraph.dist x.toVert y.toVert : ℤ) := by
      have hx := abs_sub_le (2 * x.toVert.val.1) (expChainProj x.toVert) (2 * y.toVert.val.1)
      have hy := abs_sub_le (expChainProj x.toVert) (expChainProj y.toVert) (2 * y.toVert.val.1)
      rw [abs_sub_comm (2 * x.toVert.val.1) (expChainProj x.toVert)] at hx; linarith
    have hux : expParallelChainGraph.dist x.toVert (expBackbone x.toVert.val.1) ≤ 1 := by
      by_cases hx0 : x.toVert.val.2 = 0
      · have hx_eq : x.toVert = expBackbone x.toVert.val.1 := Subtype.ext (Prod.ext rfl hx0)
        exact le_trans (by conv_lhs => rw [hx_eq]; exact dist_self) zero_le_one
      · exact (dist_eq_one_iff_adj.mpr (Or.inr ⟨rfl, Nat.pos_of_ne_zero hx0, Or.inl rfl⟩)).le
    have hvy : expParallelChainGraph.dist (expBackbone y.toVert.val.1) y.toVert ≤ 1 := by
      by_cases hy0 : y.toVert.val.2 = 0
      · have hy_eq : expBackbone y.toVert.val.1 = y.toVert := Subtype.ext (Prod.ext rfl hy0.symm)
        exact le_trans (by conv_lhs => rw [hy_eq]; exact dist_self) zero_le_one
      · exact (dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, Nat.pos_of_ne_zero hy0, Or.inl rfl⟩)).le
    have htri1 := expParallelChainGraph_connected.dist_triangle
      (u := x.toVert) (v := expBackbone x.toVert.val.1) (w := y.toVert)
    have htri2 := expParallelChainGraph_connected.dist_triangle
      (u := expBackbone x.toVert.val.1) (v := expBackbone y.toVert.val.1) (w := y.toVert)
    have hmid := expParallelChainGraph_dist_none_le x.toVert.val.1 y.toVert.val.1
    have hhi_int : (expParallelChainGraph.dist x.toVert y.toVert : ℤ) ≤
        |2 * x.toVert.val.1 - 2 * y.toVert.val.1| + 2 := by
      have habs_nat : (2 * (x.toVert.val.1 - y.toVert.val.1).natAbs : ℤ) =
          |2 * x.toVert.val.1 - 2 * y.toVert.val.1| := by
        rw [show 2 * x.toVert.val.1 - 2 * y.toVert.val.1 =
              2 * (x.toVert.val.1 - y.toVert.val.1) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), Int.abs_eq_natAbs]
      have hhi' : (expParallelChainGraph.dist x.toVert y.toVert : ℤ) ≤
          2 * (x.toVert.val.1 - y.toVert.val.1).natAbs + 2 := by
        exact_mod_cast (by omega : expParallelChainGraph.dist x.toVert y.toVert ≤
          2 * (x.toVert.val.1 - y.toVert.val.1).natAbs + 2)
      linarith
    have hlo_r : ((|2 * x.toVert.val.1 - 2 * y.toVert.val.1| - 2 : ℤ) : ℝ) ≤
        (expParallelChainGraph.dist x.toVert y.toVert : ℝ) := by exact_mod_cast hlo_int
    have hhi_r : (expParallelChainGraph.dist x.toVert y.toVert : ℝ) ≤
        ((|2 * x.toVert.val.1 - 2 * y.toVert.val.1| + 2 : ℤ) : ℝ) := by exact_mod_cast hhi_int
    push_cast at hlo_r hhi_r ⊢; exact ⟨by linarith, by linarith⟩
  · refine ⟨.ofVert (expBackbone (z / 2)), ?_⟩
    rw [Int.dist_eq]
    have hmod : |2 * (z / 2) - z| ≤ 1 := by rw [abs_le]; constructor <;> omega
    have : ((|2 * (z / 2) - z| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hmod.trans (by norm_num)
    simpa [expBackbone] using this

private noncomputable def expHalfFlow (u v : ExpChainVert) : ℝ :=
  if 0 ≤ u.val.1 ∧ ((u.val.2 = 0 ∧ v.val.1 = u.val.1 ∧ 0 < v.val.2) ∨
      (0 < u.val.2 ∧ v.val = (u.val.1 + 1, 0))) then
    1 / (2 : ℝ) ^ u.val.1.natAbs
  else 0

private noncomputable def expChainFlow (u v : ExpChainVert) : ℝ := expHalfFlow u v - expHalfFlow v u

private lemma expHalfFlow_zero_of_neg {u v : ExpChainVert} (h : ¬ 0 ≤ u.val.1) :
    expHalfFlow u v = 0 := by
  dsimp only [expHalfFlow]; rw [ite_eq_right_iff]; exact fun c ↦ absurd c.1 h

private lemma expHalfFlow_adj {u v : ExpChainVert} (h : expHalfFlow u v ≠ 0) :
    expParallelChainGraph.Adj u v := by
  dsimp only [expHalfFlow] at h; split_ifs at h with cond
  · rcases cond.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h3, Or.inl h2⟩
    · exact Or.inr ⟨congrArg Prod.snd h2, h1, Or.inr (congrArg Prod.fst h2)⟩
  · exact absurd rfl h

private lemma expHalfFlow_anti_zero {u v : ExpChainVert} (h : expHalfFlow u v ≠ 0) :
    expHalfFlow v u = 0 := by
  dsimp only [expHalfFlow] at h ⊢; split_ifs at h with c1
  · rw [ite_eq_right_iff]; intro c2
    rcases c1.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases c2.2 with ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
    · omega
    · have := congrArg Prod.fst g2; omega
    · have := congrArg Prod.fst h2; omega
    · have := congrArg Prod.snd h2; omega
  · exact absurd rfl h

private lemma expChainFlow_anti (u v : ExpChainVert) : expChainFlow u v = -expChainFlow v u := by
  simp only [expChainFlow]; ring

private lemma expChainFlow_supp (u v : ExpChainVert)
    (hc : expParallelChainGraph.unitConductance u v = 0) : expChainFlow u v = 0 := by
  have hnadj : ¬ expParallelChainGraph.Adj u v := fun hadj ↦ by
    simp [expParallelChainGraph.unitConductance_of_adj hadj] at hc
  have h1 : expHalfFlow u v = 0 := by by_contra h; exact hnadj (expHalfFlow_adj h)
  have h2 : expHalfFlow v u = 0 := by by_contra h; exact hnadj (expHalfFlow_adj h).symm
  simp [expChainFlow, h1, h2]

private lemma expChainFlow_div_zero :
    ∑ᶠ v : ExpChainVert, expChainFlow (expBackbone 0) v = 1 := by
  let v₀ : ExpChainVert := ⟨(0, 1), Nat.one_le_two_pow⟩
  rw [finsum_eq_single _ v₀]
  · have h1 : expHalfFlow (expBackbone 0) v₀ = 1 := by
      dsimp only [expHalfFlow, expBackbone, v₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨le_rfl, Or.inl ⟨rfl, rfl, zero_lt_one⟩⟩ h]; simp
    simp [expChainFlow, h1, expHalfFlow_anti_zero (by rw [h1]; exact one_ne_zero)]
  · intro v hne
    have h1 : expHalfFlow (expBackbone 0) v = 0 := by
      dsimp only [expHalfFlow, expBackbone]; rw [ite_eq_right_iff]
      rintro ⟨_, ⟨_, hv1, hvpos⟩ | ⟨h0, _⟩⟩
      · have hv2 : v.val.2 ≤ 2 ^ v.val.1.natAbs := v.property; rw [hv1] at hv2; simp at hv2
        exact absurd (Subtype.ext (Prod.ext hv1 (by dsimp [v₀]; omega))) hne
      · omega
    have h2 : expHalfFlow v (expBackbone 0) = 0 := by
      dsimp only [expHalfFlow, expBackbone]; rw [ite_eq_right_iff]
      rintro ⟨_, ⟨_, h0, _⟩ | ⟨_, h2⟩⟩
      · omega
      · have := congrArg Prod.fst h2; omega
    simp [expChainFlow, h1, h2]

private lemma expChainFlow_div_ne {u : ExpChainVert} (hu : u ≠ expBackbone 0) :
    ∑ᶠ v : ExpChainVert, expChainFlow u v = 0 := by
  classical
  let : expParallelChainGraph.LocallyFinite := expParallelChainGraph_locallyFinite
  have hsub : Function.support (expChainFlow u) ⊆
      (expParallelChainGraph.neighborFinset u : Set ExpChainVert) := fun v hv ↦ by
    rw [Finset.mem_coe, expParallelChainGraph.mem_neighborFinset]; by_contra hnadj
    exact hv (expChainFlow_supp u v (expParallelChainGraph.unitConductance_of_not_adj hnadj))
  rw [finsum_eq_sum_of_support_subset _ hsub]
  by_cases hu0 : u.val.2 = 0
  · by_cases hn0 : u.val.1 ≤ 0
    · have hnlt : u.val.1 < 0 := lt_of_le_of_ne hn0 fun h ↦ hu (Subtype.ext (Prod.ext h hu0))
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have h2 : expHalfFlow v u = 0 := by
        dsimp only [expHalfFlow]; rw [ite_eq_right_iff]
        rintro ⟨_, ⟨_, hu1, _⟩ | ⟨_, hu2⟩⟩
        · omega
        · exact absurd (congrArg Prod.fst hu2) (by omega)
      simp [expChainFlow, expHalfFlow_zero_of_neg (not_le.mpr hnlt), h2]
    · have hnpos : 0 < u.val.1 := by omega
      let S₁ : Finset ExpChainVert := Finset.univ.map ⟨expBranch u.val.1, expBranch_inj _⟩
      let S₂ : Finset ExpChainVert := Finset.univ.map ⟨expBranch (u.val.1 - 1), expBranch_inj _⟩
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        rcases Finset.mem_map.mp hv1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hv2 with ⟨_, _, h2⟩
        have := congrArg (fun z : ExpChainVert ↦ z.val.1) h2; dsimp [expBranch] at this; omega
      have hnb_eq : expParallelChainGraph.neighborFinset u = S₁ ∪ S₂ := by
        ext v; rw [expParallelChainGraph.mem_neighborFinset, Finset.mem_union]
        constructor
        · rintro (⟨_, hvpos, hv1 | hv1⟩ | ⟨hv0, _, _⟩)
          · have hv2 : v.val.2 ≤ 2 ^ v.val.1.natAbs := v.property; rw [hv1] at hv2
            exact Or.inl (Finset.mem_map.mpr ⟨⟨v.val.2 - 1, by omega⟩,
              Finset.mem_univ _, Subtype.ext (Prod.ext hv1.symm (by dsimp [expBranch]; omega))⟩)
          · have hv2 : v.val.2 ≤ 2 ^ v.val.1.natAbs := v.property
            have h1 : v.val.1 = u.val.1 - 1 := by omega
            rw [h1] at hv2
            exact Or.inr (Finset.mem_map.mpr ⟨⟨v.val.2 - 1, by omega⟩,
              Finset.mem_univ _, Subtype.ext (Prod.ext h1.symm (by dsimp [expBranch]; omega))⟩)
          · omega
        · rintro (h | h) <;> rcases Finset.mem_map.mp h with ⟨_, _, rfl⟩
          · exact Or.inl ⟨hu0, Nat.succ_pos _, Or.inl rfl⟩
          · exact Or.inl ⟨hu0, Nat.succ_pos _,
              Or.inr (by change u.val.1 = (u.val.1 - 1) + 1; omega)⟩
      rw [hnb_eq, Finset.sum_union hdisj]
      have hs1 : ∑ v ∈ S₁, expChainFlow u v = 1 := by
        rw [Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
        have hterm : ∀ k : Fin (2 ^ u.val.1.natAbs),
            expChainFlow u (expBranch u.val.1 k) = 1 / (2 : ℝ) ^ u.val.1.natAbs := fun k ↦ by
          have hf1 : expHalfFlow u (expBranch u.val.1 k) = 1 / (2 : ℝ) ^ u.val.1.natAbs := by
            dsimp only [expHalfFlow, expBranch]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hnpos.le, Or.inl ⟨hu0, rfl, Nat.succ_pos _⟩⟩ h]
          have hne0 : (1 / (2 : ℝ) ^ u.val.1.natAbs) ≠ 0 := by positivity
          rw [expChainFlow, hf1, expHalfFlow_anti_zero (hf1.symm ▸ hne0), sub_zero]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; exact mul_one_div_cancel (by positivity)
      have hs2 : ∑ v ∈ S₂, expChainFlow u v = -1 := by
        rw [Finset.sum_map]; dsimp only [Function.Embedding.coeFn_mk]
        have hterm : ∀ k : Fin (2 ^ (u.val.1 - 1).natAbs),
            expChainFlow u (expBranch (u.val.1 - 1) k) =
              -(1 / (2 : ℝ) ^ (u.val.1 - 1).natAbs) := fun k ↦ by
          have hf2 : expHalfFlow (expBranch (u.val.1 - 1) k) u =
              1 / (2 : ℝ) ^ (u.val.1 - 1).natAbs := by
            dsimp only [expHalfFlow, expBranch]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, Or.inr ⟨Nat.succ_pos _,
              Prod.ext (by change u.val.1 = (u.val.1 - 1) + 1; omega) hu0⟩⟩ h]
          have hne0 : (1 / (2 : ℝ) ^ (u.val.1 - 1).natAbs) ≠ 0 := by positivity
          rw [expChainFlow, hf2, expHalfFlow_anti_zero (hf2.symm ▸ hne0), zero_sub]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [mul_neg, mul_one_div_cancel (by positivity)]
      rw [hs1, hs2, add_neg_cancel]
  · have hne : expBackbone u.val.1 ≠ expBackbone (u.val.1 + 1) := fun h ↦ by
      have := congrArg (fun z : ExpChainVert ↦ z.val.1) h; dsimp [expBackbone] at this; omega
    have hnb_eq : expParallelChainGraph.neighborFinset u =
        {expBackbone u.val.1, expBackbone (u.val.1 + 1)} := by
      ext v; rw [expParallelChainGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, _, _⟩ | ⟨hv0, _, hu1 | hu1⟩)
        · exact absurd h1 hu0
        · left; exact Subtype.ext (Prod.ext hu1.symm hv0)
        · right; exact Subtype.ext (Prod.ext hu1 hv0)
      · rintro (rfl | rfl) <;> [exact Or.inr ⟨rfl, Nat.pos_of_ne_zero hu0, Or.inl rfl⟩;
          exact Or.inr ⟨rfl, Nat.pos_of_ne_zero hu0, Or.inr rfl⟩]
    rw [hnb_eq, Finset.sum_pair hne]
    by_cases hn0 : 0 ≤ u.val.1
    · have hf1 : expHalfFlow (expBackbone u.val.1) u = 1 / (2 : ℝ) ^ u.val.1.natAbs := by
        dsimp only [expHalfFlow, expBackbone]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn0, Or.inl ⟨rfl, rfl, Nat.pos_of_ne_zero hu0⟩⟩ h]
      have hf2 : expHalfFlow u (expBackbone (u.val.1 + 1)) = 1 / (2 : ℝ) ^ u.val.1.natAbs := by
        dsimp only [expHalfFlow, expBackbone]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn0, Or.inr ⟨Nat.pos_of_ne_zero hu0, rfl⟩⟩ h]
      have hne0 : (1 / (2 : ℝ) ^ u.val.1.natAbs) ≠ 0 := by positivity
      simp [expChainFlow, hf1, hf2, expHalfFlow_anti_zero (hf1.symm ▸ hne0),
        expHalfFlow_anti_zero (hf2.symm ▸ hne0)]
    · have h0b : expHalfFlow (expBackbone u.val.1) u = 0 :=
        expHalfFlow_zero_of_neg (by dsimp [expBackbone]; exact hn0)
      have h0d : expHalfFlow (expBackbone (u.val.1 + 1)) u = 0 := by
        dsimp only [expHalfFlow, expBackbone]; rw [ite_eq_right_iff]
        rintro ⟨_, ⟨_, hu1, _⟩ | ⟨h0, _⟩⟩ <;> omega
      simp [expChainFlow, expHalfFlow_zero_of_neg hn0, h0b, h0d]

private lemma expChainFlow_energy_le :
    flowEnergy expParallelChainGraph.unitConductance expChainFlow ≤ ENNReal.ofReal 4 := by
  rw [flowEnergy_def]
  let g : ExpChainVert × ExpChainVert → ℝ≥0∞ := fun p ↦
    if (expParallelChainGraph.unitConductance p.1 p.2 : ℝ) = 0 then 0
    else ENNReal.ofReal ((expChainFlow p.1 p.2) ^ 2 /
      (expParallelChainGraph.unitConductance p.1 p.2 : ℝ))
  change (1 / 2 : ℝ≥0∞) * ∑' p : ExpChainVert × ExpChainVert, g p ≤ ENNReal.ofReal 4
  let ι := Σ n : ℕ, (Bool × Bool) × Fin (2 ^ n)
  let φ : ι → ExpChainVert × ExpChainVert := fun ⟨n, ⟨dir, rev⟩, k⟩ ↦
    let v := expBranch n k
    let p := if dir then (expBackbone n, v) else (v, expBackbone (n + 1))
    if rev then (p.2, p.1) else p
  let inv : ExpChainVert × ExpChainVert → ℕ × Bool × Bool × ℕ := fun p ↦
    if p.1.val.2 = 0 ∧ p.1.val.1 = p.2.val.1 then
      (p.1.val.1.natAbs, true, false, p.2.val.2 - 1)
    else if p.2.val.2 = 0 ∧ p.1.val.1 = p.2.val.1 then
      (p.2.val.1.natAbs, true, true, p.1.val.2 - 1)
    else if p.2.val.2 = 0 then (p.1.val.1.natAbs, false, false, p.1.val.2 - 1)
    else (p.2.val.1.natAbs, false, true, p.2.val.2 - 1)
  have hinv_φ : ∀ x : ι, inv (φ x) = (x.fst, x.snd.1.1, x.snd.1.2, x.snd.2.val) := by
    rintro ⟨n, ⟨d, r⟩, k⟩; cases d <;> cases r <;> simp [φ, inv, expBackbone, expBranch,
      show (n : ℤ) ≠ (n : ℤ) + 1 by omega, show (n : ℤ) + 1 ≠ (n : ℤ) by omega]
  have hφ_inj : Function.Injective φ := fun ⟨n₁, b₁, k₁⟩ ⟨n₂, b₂, k₂⟩ h ↦ by
    have hi := congrArg inv h; rw [hinv_φ ⟨n₁, b₁, k₁⟩, hinv_φ ⟨n₂, b₂, k₂⟩] at hi
    simp only [Prod.mk.injEq] at hi; rcases hi with ⟨rfl, hd, hr, hk⟩
    rcases b₁ with ⟨d₁, r₁⟩; rcases b₂ with ⟨d₂, r₂⟩
    dsimp only at hd hr; subst hd; subst hr; have hk' : k₁ = k₂ := Fin.ext hk; subst hk'; rfl
  have hin_range_fwd : ∀ {a b : ExpChainVert}, expHalfFlow a b ≠ 0 →
      (∃ m : ℕ, ∃ d : Bool, ∃ k : Fin (2 ^ m), φ ⟨m, ⟨d, false⟩, k⟩ = (a, b)) := by
    intro a b h; dsimp only [expHalfFlow] at h; split_ifs at h with cond
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le cond.1
      rcases cond.2 with ⟨ha0, hba, hbpos⟩ | ⟨hapos, hbv⟩
      · have hbu : b.val.2 - 1 < 2 ^ m := by
          have := b.property; rw [hba, hm, Int.natAbs_natCast] at this; omega
        exact ⟨m, true, ⟨b.val.2 - 1, hbu⟩, Prod.ext (Subtype.ext (Prod.ext hm.symm ha0.symm))
          (Subtype.ext (Prod.ext (by dsimp [φ, expBranch]; omega)
            (by dsimp [φ, expBranch]; omega)))⟩
      · have hau : a.val.2 - 1 < 2 ^ m := by
          have := a.property; rw [hm, Int.natAbs_natCast] at this; omega
        exact ⟨m, false, ⟨a.val.2 - 1, hau⟩, Prod.ext
          (Subtype.ext (Prod.ext hm.symm (by dsimp [φ, expBranch]; omega)))
          (Subtype.ext (Prod.ext (by have := congrArg Prod.fst hbv; dsimp [φ, expBackbone]; omega)
            (congrArg Prod.snd hbv).symm))⟩
    · exact absurd rfl h
  have hg_out : ∀ p : ExpChainVert × ExpChainVert, p ∉ Set.range φ → g p = 0 := fun p hp ↦ by
    dsimp only [g]; split_ifs with hc0
    · rfl
    · have hfl : expChainFlow p.1 p.2 = 0 := by
        have h1 : expHalfFlow p.1 p.2 = 0 := by
          by_contra h; obtain ⟨m, d, k, hmk⟩ := hin_range_fwd h; exact hp ⟨⟨m, ⟨d, false⟩, k⟩, hmk⟩
        have h2 : expHalfFlow p.2 p.1 = 0 := by
          by_contra h; obtain ⟨m, d, k, hmk⟩ := hin_range_fwd h
          refine hp ⟨⟨m, ⟨d, true⟩, k⟩, ?_⟩
          have hrev : φ ⟨m, ⟨d, true⟩, k⟩ = ((φ ⟨m, ⟨d, false⟩, k⟩).2,
              (φ ⟨m, ⟨d, false⟩, k⟩).1) := by cases d <;> rfl
          rw [hrev, hmk]
        simp [expChainFlow, h1, h2]
      simp [hfl]
  have htsum_eq : ∑' p : ExpChainVert × ExpChainVert, g p = ∑' i : ι, g (φ i) :=
    (hφ_inj.tsum_eq fun p hp ↦ by by_contra hnot; exact hp (hg_out p hnot)).symm
  have hterm_val : ∀ (n : ℕ) (b : Bool × Bool) (k : Fin (2 ^ n)),
      g (φ ⟨n, b, k⟩) = ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ 2) := fun n ⟨d, r⟩ k ↦ by
    let v := expBranch n k
    have hadj : expParallelChainGraph.Adj (φ ⟨n, ⟨d, r⟩, k⟩).1 (φ ⟨n, ⟨d, r⟩, k⟩).2 := by
      cases d <;> cases r <;> dsimp only [φ, expBackbone, expBranch, v] <;>
        [exact Or.inr ⟨rfl, Nat.succ_pos _, Or.inr rfl⟩;
         exact Or.inl ⟨rfl, Nat.succ_pos _, Or.inr rfl⟩;
         exact Or.inl ⟨rfl, Nat.succ_pos _, Or.inl rfl⟩;
         exact Or.inr ⟨rfl, Nat.succ_pos _, Or.inl rfl⟩]
    have hc1 : (expParallelChainGraph.unitConductance (φ ⟨n, ⟨d, r⟩, k⟩).1
        (φ ⟨n, ⟨d, r⟩, k⟩).2 : ℝ) = 1 := by
      rw [expParallelChainGraph.unitConductance_of_adj hadj, NNReal.coe_one]
    have hfl_f : expHalfFlow v (expBackbone ((n : ℤ) + 1)) = 1 / (2 : ℝ) ^ n := by
      dsimp only [expHalfFlow, expBackbone, expBranch, v]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨Int.natCast_nonneg n, Or.inr ⟨Nat.succ_pos _, rfl⟩⟩ h]
      simp
    have hfl_t : expHalfFlow (expBackbone n) v = 1 / (2 : ℝ) ^ n := by
      dsimp only [expHalfFlow, expBackbone, expBranch, v]; simp
    have hne0 : (1 / (2 : ℝ) ^ n) ≠ 0 := by positivity
    have hfl_sq : (expChainFlow (φ ⟨n, ⟨d, r⟩, k⟩).1 (φ ⟨n, ⟨d, r⟩, k⟩).2) ^ 2 =
        (1 / (2 : ℝ) ^ n) ^ 2 := by
      cases d <;> cases r <;>
        simp [φ, v, expChainFlow, hfl_f, hfl_t, expHalfFlow_anti_zero (hfl_f.symm ▸ hne0),
          expHalfFlow_anti_zero (hfl_t.symm ▸ hne0)]
    dsimp only [g]; rw [hc1, ite_eq_right one_ne_zero, div_one, hfl_sq]
  have hlevel : ∀ n : ℕ, ∑' x : (Bool × Bool) × Fin (2 ^ n), g (φ ⟨n, x.1, x.2⟩) =
      ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ n) := fun n ↦ by
    rw [tsum_fintype, Finset.sum_congr rfl fun x _ ↦ hterm_val n x.1 x.2, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [mul_assoc, show (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n by
      rw [one_div, one_div, inv_pow, sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h2, one_mul,
        inv_pow]]
  rw [htsum_eq, tsum_sigma' (fun p : ι ↦ g (φ p))]; simp_rw [hlevel]
  have hsumm : Summable fun n : ℕ ↦ 4 * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num), one_div,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp [one_div],
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Sharpness witness for the uniform degree bound.** There exists a locally finite connected
simple graph `G` such that `G.WithGraphDist` is quasi-isometric to `ℤ` yet `¬ G.IsRecurrentGraph`.
-/
theorem exists_locallyFinite_isQuasiIsometric_int_not_isRecurrentGraph :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (_ : Fact G.Connected),
      Metric.IsQuasiIsometric G.WithGraphDist ℤ ∧ ¬ G.IsRecurrentGraph := by
  refine ⟨ExpChainVert, expParallelChainGraph, expParallelChainGraph_locallyFinite,
    ⟨expParallelChainGraph_connected⟩, expParallelChainGraph_isQuasiIsometric_int, fun hrec ↦ ?_⟩
  let _ : expParallelChainGraph.LocallyFinite := expParallelChainGraph_locallyFinite
  have hunit : IsUnitFlowToInf expParallelChainGraph.unitConductance (expBackbone 0)
      expChainFlow := isUnitFlowToInf_iff.mpr ⟨expChainFlow_anti, expChainFlow_supp,
    expChainFlow_div_zero, fun _ hu ↦ expChainFlow_div_ne hu⟩
  have hlb := inv_le_effectiveConductanceInf_of_isUnitFlowToInf
    expParallelChainGraph.isLocallyFiniteConductance_unitConductance
    hunit (by norm_num : (0 : ℝ) < 4) expChainFlow_energy_le
  rw [hrec.2 (expBackbone 0)] at hlb; norm_num at hlb

end Witnesses

end SimpleGraph

end
