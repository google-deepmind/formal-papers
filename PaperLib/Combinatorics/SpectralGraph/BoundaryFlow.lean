module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Boundary Flows, Vertex Congestion, and Strong Convex Flow–Metric Duality

This module develops boundary flows on finite simple graphs, vertex $p$-congestion, randomized
integral rounding, endpoint congestion lower bounds, and vertex-weight shortest-path pseudometrics
together with their strong convex duality with vertex $2$-congestion.

## Main declarations

* `SimpleGraph.BoundaryFlow`, `SimpleGraph.indicatorBoundaryFlow`, `SimpleGraph.vertexCongestion`,
  `SimpleGraph.flowCongestionOne`, `SimpleGraph.flowCongestionTwo`, `SimpleGraph.flowCongestion`,
  `SimpleGraph.IsUnitHBoundaryFlow`, `SimpleGraph.IsIntegralHBoundaryFlow`,
  `SimpleGraph.IsUnitCompleteBoundaryFlow`, `SimpleGraph.IsIntegralCompleteBoundaryFlow`,
  `SimpleGraph.isIntegralHBoundaryFlow_iff_exists_choice`,
  `SimpleGraph.card_sub_one_le_vertexCongestion`,
  `SimpleGraph.card_mul_sq_sub_one_le_sq_flowCongestionTwo`,
  `SimpleGraph.exists_isIntegralCompleteBoundaryFlow_and_not_fin2`.
* `SimpleGraph.exists_isIntegralHBoundaryFlow_flowCongestionTwo_le`,
  `SimpleGraph.exists_isIntegralHBoundaryFlow_flowCongestionTwo_le_of_card_ge`.
* `SimpleGraph.pathWeight`, `SimpleGraph.vertexWeightDist`, `SimpleGraph.lambdaRatio`,
  `SimpleGraph.sum_boundary_vertexWeightDist_eq_two_mul`,
  `SimpleGraph.lambdaRatio_le_flowCongestionTwo`,
  `SimpleGraph.exists_optimal_flow_and_weight_eq`,
  `SimpleGraph.sInf_flowCongestionTwo_eq_sSup_lambdaRatio`.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

/-! ### 1. Boundary Flows and Vertex $p$-Congestion -/

section BoundaryFlowsDef

variable {V : Type*} [DecidableEq V]

/-- A real-valued boundary flow on `G` with boundary `B : Finset V` and demand graph
`H : SimpleGraph B`, assigning a weight to every simple path between the canonical endpoints of
each demand edge `e : H.edgeFinset`. -/
abbrev BoundaryFlow (G : SimpleGraph V) (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] :=
  ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V) → ℝ

/-- The integral boundary flow determined by selecting one simple path `choice e` for each demand
edge `e : H.edgeFinset`. -/
noncomputable def indicatorBoundaryFlow (G : SimpleGraph V) (B : Finset V) (H : SimpleGraph B)
    [Fintype H.edgeSet] (choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) :
    BoundaryFlow G B H :=
  fun e p ↦ if p = choice e then 1 else 0

@[simp]
lemma indicatorBoundaryFlow_apply (G : SimpleGraph V) (B : Finset V) (H : SimpleGraph B)
    [Fintype H.edgeSet] (choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V))
    (e : H.edgeFinset) (p : G.Path (e.val.out.1 : V) (e.val.out.2 : V)) :
    indicatorBoundaryFlow G B H choice e p = if p = choice e then 1 else 0 := rfl

end BoundaryFlowsDef

section BoundaryFlows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex congestion $C_F(v) = \sum_{e \in E(H)} \sum_{p \in \mathcal{P}_e : v \in p} F(e, p)$
of a boundary flow `F` at a vertex `v : V`. -/
noncomputable def vertexCongestion (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) (v : V) : ℝ :=
  ∑ e : H.edgeFinset, ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V),
    if v ∈ p.val.support then F e p else 0

lemma vertexCongestion_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) (v : V) :
    vertexCongestion G B H F v = ∑ e : H.edgeFinset,
      ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), if v ∈ p.val.support then F e p else 0 :=
        rfl

/-- The vertex $1$-congestion $\mathrm{con}_1(F) = \sum_{v \in V} C_F(v)$. -/
noncomputable def flowCongestionOne (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) : ℝ :=
  ∑ v : V, vertexCongestion G B H F v

lemma flowCongestionOne_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    flowCongestionOne G B H F = ∑ v : V, vertexCongestion G B H F v := rfl

/-- The vertex $2$-congestion $\mathrm{con}_2(F) = \sqrt{\sum_{v \in V} C_F(v)^2}$. -/
noncomputable def flowCongestionTwo (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) : ℝ :=
  Real.sqrt (∑ v : V, vertexCongestion G B H F v ^ 2)

lemma flowCongestionTwo_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    flowCongestionTwo G B H F = Real.sqrt (∑ v : V, vertexCongestion G B H F v ^ 2) := rfl

/-- The vertex $p$-congestion $\mathrm{con}_p(F) = (\sum_{v \in V} C_F(v)^p)^{1/p}$. -/
noncomputable def flowCongestion (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (H : SimpleGraph B) [Fintype H.edgeSet] (p : ℝ) (F : BoundaryFlow G B H) : ℝ :=
  (∑ v : V, vertexCongestion G B H F v ^ p) ^ (1 / p)

lemma flowCongestion_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (H : SimpleGraph B) [Fintype H.edgeSet] (p : ℝ) (F : BoundaryFlow G B H) :
    flowCongestion G B H p F = (∑ v : V, vertexCongestion G B H F v ^ p) ^ (1 / p) := rfl

/-- A boundary flow `F` is a **unit $H$-boundary flow** if every path weight is nonnegative and
the total flow routed across each demand edge `e ∈ E(H)` equals `1`. -/
def IsUnitHBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) : Prop :=
  (∀ e p, 0 ≤ F e p) ∧ ∀ e, ∑ p, F e p = 1

lemma isUnitHBoundaryFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    IsUnitHBoundaryFlow G B H F = ((∀ e p, 0 ≤ F e p) ∧ ∀ e, ∑ p, F e p = 1) := rfl

@[simp, grind =]
lemma isUnitHBoundaryFlow_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    IsUnitHBoundaryFlow G B H F ↔ (∀ e p, 0 ≤ F e p) ∧ ∀ e, ∑ p, F e p = 1 := Iff.rfl

/-- An **integral $H$-boundary flow** is a unit $H$-boundary flow taking values in `{0, 1}`. -/
def IsIntegralHBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) : Prop :=
  IsUnitHBoundaryFlow G B H F ∧ ∀ e p, F e p = 0 ∨ F e p = 1

lemma isIntegralHBoundaryFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    IsIntegralHBoundaryFlow G B H F =
      (IsUnitHBoundaryFlow G B H F ∧ ∀ e p, F e p = 0 ∨ F e p = 1) := rfl

@[simp, grind =]
lemma isIntegralHBoundaryFlow_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    IsIntegralHBoundaryFlow G B H F ↔
      IsUnitHBoundaryFlow G B H F ∧ ∀ e p, F e p = 0 ∨ F e p = 1 := Iff.rfl

/-- A unit complete boundary flow routes one unit of flow across every edge of $K_B$ (`H = ⊤`). -/
def IsUnitCompleteBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (F : BoundaryFlow G B ⊤) : Prop := IsUnitHBoundaryFlow G B ⊤ F

@[simp, grind =]
lemma isUnitCompleteBoundaryFlow_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (F : BoundaryFlow G B ⊤) :
    IsUnitCompleteBoundaryFlow G B F ↔ IsUnitHBoundaryFlow G B ⊤ F := Iff.rfl

/-- An integral complete boundary flow routes one unit path across every edge of $K_B$. -/
def IsIntegralCompleteBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (F : BoundaryFlow G B ⊤) : Prop := IsIntegralHBoundaryFlow G B ⊤ F

@[simp, grind =]
lemma isIntegralCompleteBoundaryFlow_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (F : BoundaryFlow G B ⊤) :
    IsIntegralCompleteBoundaryFlow G B F ↔ IsIntegralHBoundaryFlow G B ⊤ F := Iff.rfl

lemma isIntegralHBoundaryFlow_indicatorBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    (choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) :
    IsIntegralHBoundaryFlow G B H (indicatorBoundaryFlow G B H choice) :=
  ⟨⟨fun _ _ ↦ by simp [indicatorBoundaryFlow]; split_ifs <;> norm_num,
    fun _ ↦ by simp [indicatorBoundaryFlow]⟩,
   fun _ _ ↦ by simp only [indicatorBoundaryFlow]; split_ifs <;> simp⟩

lemma vertexCongestion_indicatorBoundaryFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    (choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) (v : V) :
    vertexCongestion G B H (indicatorBoundaryFlow G B H choice) v =
      ∑ e : H.edgeFinset, if v ∈ (choice e).val.support then (1 : ℝ) else 0 := by
  rw [vertexCongestion_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_eq_single (choice e)]
  · simp [indicatorBoundaryFlow_apply]
  · intro p _ hne; simp [indicatorBoundaryFlow_apply, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- An integral $H$-boundary flow is equivalently an indicator flow of one path per demand edge. -/
theorem isIntegralHBoundaryFlow_iff_exists_choice (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    IsIntegralHBoundaryFlow G B H F ↔
      ∃ choice : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
        F = indicatorBoundaryFlow G B H choice := by
  refine ⟨fun ⟨⟨hnn, hsum⟩, hint⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸
    isIntegralHBoundaryFlow_indicatorBoundaryFlow G B H c⟩
  have hex : ∀ e : H.edgeFinset, ∃ p, F e p = 1 := fun e ↦ by
    by_contra h; push Not at h
    have := hsum e; simp [fun p ↦ (hint e p).resolve_right (h p)] at this
  choose choice hchoice using hex
  refine ⟨choice, funext fun e ↦ funext fun p ↦ ?_⟩
  simp only [indicatorBoundaryFlow_apply]; split_ifs with hp
  · rw [hp, hchoice e]
  · by_contra hne
    have hp1 : F e p = 1 := (hint e p).resolve_left hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({choice e, p} : Finset _)) fun q _ _ ↦ hnn e q
    rw [Finset.sum_pair (Ne.symm hp)] at hle; linarith [hsum e, hchoice e]

lemma vertexCongestion_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H}
    (hnn : ∀ e p, 0 ≤ F e p) (v : V) : 0 ≤ vertexCongestion G B H F v :=
  Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun p _ ↦ by
    split_ifs <;> [exact hnn e p; exact le_rfl]

lemma flowCongestionOne_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H}
    (hnn : ∀ e p, 0 ≤ F e p) : 0 ≤ flowCongestionOne G B H F :=
  Finset.sum_nonneg fun v _ ↦ vertexCongestion_nonneg hnn v

lemma flowCongestionTwo_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    0 ≤ flowCongestionTwo G B H F := Real.sqrt_nonneg _

lemma flowCongestionTwo_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    flowCongestionTwo G B H F ^ 2 = ∑ v : V, vertexCongestion G B H F v ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
lemma flowCongestion_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    flowCongestion G B H 1 F = flowCongestionOne G B H F := by
  simp [flowCongestion_def, flowCongestionOne_def]

@[simp]
lemma flowCongestion_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet] (F : BoundaryFlow G B H) :
    flowCongestion G B H 2 F = flowCongestionTwo G B H F := by
  rw [flowCongestion_def, flowCongestionTwo_def, Real.sqrt_eq_rpow]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Real.rpow_two _

/-- Nontrivial separation witness on `Fin 2`: `K_2` admits both an integral complete boundary flow
and a non-unit boundary flow. -/
theorem exists_isIntegralCompleteBoundaryFlow_and_not_fin2 :
    (∃ F : BoundaryFlow (⊤ : SimpleGraph (Fin 2)) Finset.univ ⊤,
      IsIntegralCompleteBoundaryFlow (⊤ : SimpleGraph (Fin 2)) Finset.univ F) ∧
    (∃ F : BoundaryFlow (⊤ : SimpleGraph (Fin 2)) Finset.univ ⊤,
      ¬ IsUnitCompleteBoundaryFlow (⊤ : SimpleGraph (Fin 2)) Finset.univ F) := by
  refine ⟨?_, ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩⟩
  · have hpath : ∀ e : (⊤ : SimpleGraph (Finset.univ : Finset (Fin 2))).edgeFinset,
        (⊤ : SimpleGraph (Fin 2)).Path (e.val.out.1 : Fin 2) (e.val.out.2 : Fin 2) := fun e ↦ by
      have hmem := mem_edgeFinset.mp e.property; rw [← Sym2.mk_fst_out_snd_out e.val,
        mem_edgeSet] at hmem
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e.val.out.1 : Fin 2) (e.val.out.2 : Fin 2) :=
        fun h ↦ hmem (Subtype.ext h)
      exact ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])⟩
    exact ⟨indicatorBoundaryFlow _ _ _ hpath,
      isIntegralHBoundaryFlow_indicatorBoundaryFlow _ _ _ hpath⟩
  · have he : s(⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩) ∈
        (⊤ : SimpleGraph (Finset.univ : Finset (Fin 2))).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]; decide
    have := h.2 ⟨_, he⟩; simp at this

end BoundaryFlows

/-! ### 2. Randomized Integral Rounding of Boundary Flows -/

section RandomizedRounding

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_prod_choice_eq_one {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H} (hsum : ∀ e, ∑ p, F e p = 1) :
    (∑ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      ∏ e : H.edgeFinset, F e (c e)) = 1 := by
  simpa only [hsum, Finset.prod_const_one] using
    (Fintype.prod_sum (fun (e : H.edgeFinset) p ↦ F e p)).symm

private lemma sum_prod_choice_indicator_single {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H}
    (hsum : ∀ e, ∑ p, F e p = 1) (e₀ : H.edgeFinset) (v : V) :
    (∑ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * (if v ∈ (c e₀).val.support then (1 : ℝ) else 0)) =
      ∑ p : G.Path (e₀.val.out.1 : V) (e₀.val.out.2 : V),
        if v ∈ p.val.support then F e₀ p else 0 := by
  let g : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V) → ℝ :=
    fun e p ↦ if e = e₀ then (if v ∈ p.val.support then F e p else 0) else F e p
  have hne_g : ∀ {e : H.edgeFinset} (he : e ≠ e₀) p, g e p = F e p :=
    fun he p ↦ ite_eq_right_iff.mpr fun h ↦ (he h).elim
  have hpoint : ∀ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * (if v ∈ (c e₀).val.support then (1 : ℝ) else 0) =
        ∏ e : H.edgeFinset, g e (c e) := fun c ↦ by
    have hprod_eq : ∏ e ∈ Finset.univ.erase e₀, F e (c e) =
        ∏ e ∈ Finset.univ.erase e₀, g e (c e) :=
      Finset.prod_congr rfl fun e he ↦ (hne_g (Finset.ne_of_mem_erase he) (c e)).symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₀),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ e₀), hprod_eq, mul_assoc]
    congr 1; simp only [g, ↓reduceIte]; split_ifs <;> ring
  simp_rw [hpoint, ← Fintype.prod_sum]
  have hprod1 : ∏ e ∈ Finset.univ.erase e₀, (∑ p, g e p) = 1 :=
    Finset.prod_eq_one fun e he ↦ by simp_rw [hne_g (Finset.ne_of_mem_erase he)]; exact hsum e
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₀), hprod1, one_mul]; simp [g]

private lemma sum_prod_choice_indicator_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {H : SimpleGraph B} [Fintype H.edgeSet] {F : BoundaryFlow G B H}
    (hsum : ∀ e, ∑ p, F e p = 1) {e₁ e₂ : H.edgeFinset} (hne : e₁ ≠ e₂) (v : V) :
    (∑ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * ((if v ∈ (c e₁).val.support then (1 : ℝ) else 0) *
        (if v ∈ (c e₂).val.support then (1 : ℝ) else 0))) =
      (∑ p, if v ∈ p.val.support then F e₁ p else 0) *
        (∑ p, if v ∈ p.val.support then F e₂ p else 0) := by
  let g : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V) → ℝ :=
    fun e p ↦ if e = e₁ ∨ e = e₂ then (if v ∈ p.val.support then F e p else 0) else F e p
  have hne_g : ∀ {e : H.edgeFinset} (h1 : e ≠ e₁) (h2 : e ≠ e₂) p, g e p = F e p :=
    fun h1 h2 p ↦ ite_eq_right_iff.mpr fun h ↦ (h.elim h1 h2).elim
  have he₂_mem : e₂ ∈ Finset.univ.erase e₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hpoint : ∀ c : ∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V),
      (∏ e : H.edgeFinset, F e (c e)) * ((if v ∈ (c e₁).val.support then (1 : ℝ) else 0) *
        (if v ∈ (c e₂).val.support then (1 : ℝ) else 0)) = ∏ e : H.edgeFinset, g e (c e) :=
          fun c ↦ by
    have hprod_eq : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, F e (c e) =
        ∏ e ∈ (Finset.univ.erase e₁).erase e₂, g e (c e) :=
      Finset.prod_congr rfl fun e he ↦ (hne_g (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
        (Finset.mem_erase.mp he).1 (c e)).symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
      ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod_eq]
    simp only [g, true_or, or_true, ↓reduceIte]; split_ifs <;> ring
  simp_rw [hpoint, ← Fintype.prod_sum]
  have hprod1 : ∏ e ∈ (Finset.univ.erase e₁).erase e₂, (∑ p, g e p) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      simp_rw [hne_g (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1 (Finset.mem_erase.mp he).1]
      exact hsum e
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e₁),
    ← Finset.prod_erase_mul (Finset.univ.erase e₁) _ he₂_mem, hprod1, one_mul, mul_comm]
  simp [g]

/-- **Randomized integral rounding of unit $H$-boundary flows.** Every unit $H$-boundary flow `F`
admits an integral $H$-boundary flow `F^*` with
$\mathrm{con}_2(F^*) \le \mathrm{con}_2(F) + \sqrt{\mathrm{con}_1(F)}$. -/
theorem exists_isIntegralHBoundaryFlow_flowCongestionTwo_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    {F : BoundaryFlow G B H} (hF : IsUnitHBoundaryFlow G B H F) :
    ∃ Fstar : BoundaryFlow G B H, IsIntegralHBoundaryFlow G B H Fstar ∧
      flowCongestionTwo G B H Fstar ≤
        flowCongestionTwo G B H F + Real.sqrt (flowCongestionOne G B H F) := by
  obtain ⟨hnn, hsum⟩ := hF
  let w : (∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) → ℝ :=
    fun c ↦ ∏ e : H.edgeFinset, F e (c e)
  have hw_nn : ∀ c, 0 ≤ w c := fun c ↦ Finset.prod_nonneg fun e _ ↦ hnn e (c e)
  have hw_sum : ∑ c, w c = 1 := sum_prod_choice_eq_one hsum
  have hexp_v : ∀ v : V,
      (∑ c, w c * vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2) ≤
        vertexCongestion G B H F v + vertexCongestion G B H F v ^ 2 := fun v ↦ by
    let ind : (∀ e : H.edgeFinset, G.Path (e.val.out.1 : V) (e.val.out.2 : V)) →
        H.edgeFinset → ℝ := fun c e ↦ if v ∈ (c e).val.support then 1 else 0
    let fv : H.edgeFinset → ℝ := fun e ↦ ∑ p, if v ∈ p.val.support then F e p else 0
    have hfv_nn : ∀ e, 0 ≤ fv e := fun e ↦ Finset.sum_nonneg fun p _ ↦ by
      split_ifs <;> [exact hnn e p; exact le_rfl]
    have hexpand : (∑ c, w c * vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2) =
        ∑ e₁ : H.edgeFinset, ∑ e₂ : H.edgeFinset, ∑ c, w c * (ind c e₁ * ind c e₂) := by
      trans (∑ c, ∑ e₁, ∑ e₂, w c * (ind c e₁ * ind c e₂))
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [vertexCongestion_indicatorBoundaryFlow, sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hexpand, show vertexCongestion G B H F v = ∑ e, fv e from rfl, sq, Finset.sum_mul_sum]
    have hterm : ∀ e₁ e₂ : H.edgeFinset, (∑ c, w c * (ind c e₁ * ind c e₂)) ≤
        (if e₁ = e₂ then fv e₁ else 0) + fv e₁ * fv e₂ := fun e₁ e₂ ↦ by
      by_cases heq : e₁ = e₂
      · subst heq; simp only [↓reduceIte]
        have hind_sq : ∀ c, ind c e₁ * ind c e₁ = ind c e₁ := fun c ↦ by
          dsimp only [ind]; split_ifs <;> norm_num
        simp_rw [hind_sq]
        have hsingle : (∑ c, w c * ind c e₁) = fv e₁ := sum_prod_choice_indicator_single hsum e₁ v
        linarith [mul_nonneg (hfv_nn e₁) (hfv_nn e₁)]
      · simp only [heq, ↓reduceIte, zero_add]
        exact le_of_eq (sum_prod_choice_indicator_pair hsum heq v)
    calc (∑ e₁, ∑ e₂, ∑ c, w c * (ind c e₁ * ind c e₂))
      _ ≤ ∑ e₁, ∑ e₂, ((if e₁ = e₂ then fv e₁ else 0) + fv e₁ * fv e₂) :=
          Finset.sum_le_sum fun e₁ _ ↦ Finset.sum_le_sum fun e₂ _ ↦ hterm e₁ e₂
      _ = (∑ e₁, fv e₁) + ∑ e₁, ∑ e₂, fv e₁ * fv e₂ := by simp_rw [Finset.sum_add_distrib]; simp
  have hexp_tot : (∑ c, w c * flowCongestionTwo G B H (indicatorBoundaryFlow G B H c) ^ 2) ≤
      flowCongestionOne G B H F + flowCongestionTwo G B H F ^ 2 := by
    calc (∑ c, w c * flowCongestionTwo G B H (indicatorBoundaryFlow G B H c) ^ 2)
      _ = ∑ v : V, ∑ c, w c * vertexCongestion G B H (indicatorBoundaryFlow G B H c) v ^ 2 := by
          simp_rw [flowCongestionTwo_sq, Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ v : V, (vertexCongestion G B H F v + vertexCongestion G B H F v ^ 2) :=
          Finset.sum_le_sum fun v _ ↦ hexp_v v
      _ = flowCongestionOne G B H F + flowCongestionTwo G B H F ^ 2 := by
          rw [Finset.sum_add_distrib, ← flowCongestionOne_def, ← flowCongestionTwo_sq]
  let rhs := flowCongestionOne G B H F + flowCongestionTwo G B H F ^ 2
  obtain ⟨c, hc⟩ : ∃ c, flowCongestionTwo G B H (indicatorBoundaryFlow G B H c) ^ 2 ≤ rhs := by
    by_contra hall; push Not at hall
    obtain ⟨c₀, hc₀⟩ : ∃ c, 0 < w c := by
      by_contra h0; push Not at h0
      simp [fun c ↦ le_antisymm (h0 c) (hw_nn c)] at hw_sum
    have hgt := Finset.sum_lt_sum (s := Finset.univ)
      (fun c _ ↦ mul_le_mul_of_nonneg_left (hall c).le (hw_nn c))
      ⟨c₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall c₀) hc₀⟩
    rw [← Finset.sum_mul, hw_sum, one_mul] at hgt; linarith
  refine ⟨indicatorBoundaryFlow G B H c, isIntegralHBoundaryFlow_indicatorBoundaryFlow G B H c, ?_⟩
  have hc1_nn := flowCongestionOne_nonneg hnn; have hc2_nn := flowCongestionTwo_nonneg G B H F
  refine le_of_sq_le_sq ?_ (add_nonneg hc2_nn (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hc1_nn,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc2_nn)
      (Real.sqrt_nonneg (flowCongestionOne G B H F))]

/-- **Polynomial-boundary integral rounding bound.** When $|B| \ge |V|^{1/4 + \varepsilon}$ for
$\varepsilon > 0$, every unit $H$-boundary flow `F` admits an integral $H$-boundary flow `F^*` with
$\mathrm{con}_2(F^*) \le 2\,\mathrm{con}_2(F) + |B|^{2 / (1 + 4\varepsilon)}$. -/
theorem exists_isIntegralHBoundaryFlow_flowCongestionTwo_le_of_card_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (H : SimpleGraph B) [Fintype H.edgeSet]
    {F : BoundaryFlow G B H} (hF : IsUnitHBoundaryFlow G B H F) {ε : ℝ} (hε : 0 < ε)
    (hB : (Fintype.card V : ℝ) ^ (1 / 4 + ε) ≤ (B.card : ℝ)) :
    ∃ Fstar : BoundaryFlow G B H, IsIntegralHBoundaryFlow G B H Fstar ∧
      flowCongestionTwo G B H Fstar ≤
        2 * flowCongestionTwo G B H F + (B.card : ℝ) ^ (2 / (1 + 4 * ε)) := by
  obtain ⟨Fstar, hInt, hbound⟩ := exists_isIntegralHBoundaryFlow_flowCongestionTwo_le G B H hF
  refine ⟨Fstar, hInt, ?_⟩
  classical
  let T : Finset V := Finset.univ.filter (fun v ↦ 1 ≤ vertexCongestion G B H F v)
  let Tc : Finset V := Finset.univ.filter (fun v ↦ ¬ 1 ≤ vertexCongestion G B H F v)
  have hsplit : flowCongestionOne G B H F =
      (∑ v ∈ T, vertexCongestion G B H F v) + (∑ v ∈ Tc, vertexCongestion G B H F v) := by
    rw [flowCongestionOne_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ 1 ≤ vertexCongestion G B H F v)]
  have hT_le : ∑ v ∈ T, vertexCongestion G B H F v ≤ flowCongestionTwo G B H F ^ 2 := by
    rw [flowCongestionTwo_sq]
    exact (Finset.sum_le_sum fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; nlinarith).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ ↦ sq_nonneg _)
  have hTc_le : ∑ v ∈ Tc, vertexCongestion G B H F v ≤ (Fintype.card V : ℝ) :=
    (Finset.sum_le_sum fun v hv ↦ by have := (Finset.mem_filter.mp hv).2; linarith :
      ∑ v ∈ Tc, vertexCongestion G B H F v ≤ ∑ _ ∈ Tc, (1 : ℝ)).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Tc.card_le_univ)
  have hc2_nn := flowCongestionTwo_nonneg G B H F
  have hcard_nn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hsqrt_add : Real.sqrt (flowCongestionOne G B H F) ≤
      flowCongestionTwo G B H F + Real.sqrt (Fintype.card V : ℝ) := by
    refine (Real.sqrt_le_sqrt (by linarith :
      flowCongestionOne G B H F ≤ flowCongestionTwo G B H F ^ 2 + Fintype.card V)).trans ?_
    rw [← Real.sqrt_sq (add_nonneg hc2_nn (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sq_sqrt hcard_nn,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc2_nn)
        (Real.sqrt_nonneg (Fintype.card V : ℝ))]
  have hV_rpow : Real.sqrt (Fintype.card V : ℝ) ≤ (B.card : ℝ) ^ (2 / (1 + 4 * ε)) := by
    rw [Real.sqrt_eq_rpow]
    have heq_exp : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) =
        ((Fintype.card V : ℝ) ^ (1 / 4 + ε)) ^ (2 / (1 + 4 * ε)) := by
      rw [← Real.rpow_mul hcard_nn]; congr 1
      have hden : 1 + 4 * ε ≠ 0 := by linarith
      field_simp [hden]; ring
    rw [heq_exp]; exact Real.rpow_le_rpow (Real.rpow_nonneg hcard_nn _) hB (by positivity)
  linarith

end RandomizedRounding

/-! ### 3. Vertex-Weight Pseudometric, $\Lambda_s(G, B)$, and Strong Convex Duality -/

section PathWeight

variable {V : Type*} [DecidableEq V]

/-- The vertex weight $\sum_{x \in p} s(x)$ of a simple path `p : G.Path u v` under `s : V → ℝ`. -/
def pathWeight {G : SimpleGraph V} (s : V → ℝ) {u v : V} (p : G.Path u v) : ℝ :=
  ∑ x ∈ p.val.support.toFinset, s x

/-- Definitional expansion of `SimpleGraph.pathWeight`. -/
lemma pathWeight_def {G : SimpleGraph V} (s : V → ℝ) {u v : V} (p : G.Path u v) :
    pathWeight s p = ∑ x ∈ p.val.support.toFinset, s x := rfl

lemma pathWeight_eq_sum_map {G : SimpleGraph V} (s : V → ℝ) {u v : V} (p : G.Path u v) :
    pathWeight s p = (p.val.support.map s).sum := by
  rw [pathWeight_def, List.sum_toFinset _ p.property.support_nodup]

lemma pathWeight_nonneg {G : SimpleGraph V} {s : V → ℝ} (hs : ∀ v, 0 ≤ s v)
    {u v : V} (p : G.Path u v) : 0 ≤ pathWeight s p :=
  Finset.sum_nonneg fun x _ ↦ hs x

@[simp]
lemma pathWeight_reverse {G : SimpleGraph V} (s : V → ℝ) {u v : V} (p : G.Path u v) :
    pathWeight s p.reverse = pathWeight s p := by
  rw [pathWeight_def, pathWeight_def]; congr 1; ext x; simp [Walk.support_reverse]

end PathWeight

section VertexWeightDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pathWeight_eq_sum_univ {G : SimpleGraph V} (s : V → ℝ) {u v : V} (p : G.Path u v) :
    pathWeight s p = ∑ x : V, if x ∈ p.val.support then s x else 0 := by
  rw [pathWeight_def, ← Finset.sum_filter]; congr 1; ext x; simp

/-- The vertex-weight shortest-path pseudometric $d_s(u, v)$, equal to `0` on the diagonal `u = v`
and to $\min_{p \in \mathcal{P}_{uv}} \sum_{x \in p} s(x)$ for distinct reachable vertices
(defaulting to `0` when unreachable). -/
noncomputable def vertexWeightDist (G : SimpleGraph V) (s : V → ℝ) (u v : V) : ℝ := by
  classical
  exact if u = v then 0 else if h : Nonempty (G.Path u v) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr h) (pathWeight s) else 0

@[simp]
lemma vertexWeightDist_self (G : SimpleGraph V) (s : V → ℝ) (u : V) :
    G.vertexWeightDist s u u = 0 := by classical simp [vertexWeightDist]

lemma vertexWeightDist_le_pathWeight (G : SimpleGraph V) {s : V → ℝ} (hs : ∀ x, 0 ≤ s x)
    {u v : V} (p : G.Path u v) : G.vertexWeightDist s u v ≤ pathWeight s p := by
  classical
  unfold vertexWeightDist; split_ifs with huv hne
  · exact pathWeight_nonneg hs p
  · exact Finset.inf'_le (pathWeight s) (Finset.mem_univ p)
  · exact (hne ⟨p⟩).elim

lemma exists_path_pathWeight_eq_vertexWeightDist (G : SimpleGraph V) (s : V → ℝ)
    {u v : V} (hne : u ≠ v) (hreach : G.Reachable u v) :
    ∃ p : G.Path u v, pathWeight s p = G.vertexWeightDist s u v := by
  classical
  obtain ⟨w⟩ := hreach; have hne_path : Nonempty (G.Path u v) := ⟨⟨w.bypass, w.bypass_isPath⟩⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr hne_path)
    (pathWeight s)
  exact ⟨p, by unfold vertexWeightDist; simp [hne, hne_path, hp]⟩

lemma vertexWeightDist_nonneg (G : SimpleGraph V) {s : V → ℝ} (hs : ∀ x, 0 ≤ s x) (u v : V) :
    0 ≤ G.vertexWeightDist s u v := by
  classical
  unfold vertexWeightDist; split_ifs with huv hne
  · exact le_rfl
  · exact Finset.le_inf' _ _ fun p _ ↦ pathWeight_nonneg hs p
  · exact le_rfl

lemma vertexWeightDist_symm (G : SimpleGraph V) (s : V → ℝ) (u v : V) :
    G.vertexWeightDist s u v = G.vertexWeightDist s v u := by
  classical
  by_cases huv : u = v
  · subst huv; rfl
  have hvu : v ≠ u := Ne.symm huv
  by_cases hne : Nonempty (G.Path u v)
  · have hne' : Nonempty (G.Path v u) := let ⟨p⟩ := hne; ⟨p.reverse⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨q, hq⟩ := exists_path_pathWeight_eq_vertexWeightDist G s hvu (let ⟨p⟩ :=
      hne'; ⟨p.val⟩)
      rw [← hq, ← pathWeight_reverse]; unfold vertexWeightDist
      simp only [huv, ↓reduceIte, hne, ↓reduceDIte]
      exact Finset.inf'_le (pathWeight s) (Finset.mem_univ q.reverse)
    · obtain ⟨p, hp⟩ := exists_path_pathWeight_eq_vertexWeightDist G s huv (let ⟨p⟩ := hne; ⟨p.val⟩)
      rw [← hp, ← pathWeight_reverse]; unfold vertexWeightDist
      simp only [hvu, ↓reduceIte, hne', ↓reduceDIte]
      exact Finset.inf'_le (pathWeight s) (Finset.mem_univ p.reverse)
  · have hne' : ¬ Nonempty (G.Path v u) := fun ⟨q⟩ ↦ hne ⟨q.reverse⟩
    unfold vertexWeightDist; simp [huv, hvu, hne, hne']

/-- Triangle inequality for `SimpleGraph.vertexWeightDist` on pairwise reachable vertices under
nonnegative weights. -/
theorem vertexWeightDist_triangle (G : SimpleGraph V) {s : V → ℝ} (hs : ∀ x, 0 ≤ s x)
    {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.vertexWeightDist s u w ≤ G.vertexWeightDist s u v + G.vertexWeightDist s v w := by
  by_cases huw : u = w
  · rw [huw, vertexWeightDist_self]
    exact add_nonneg (G.vertexWeightDist_nonneg hs w v) (G.vertexWeightDist_nonneg hs v w)
  by_cases huv_eq : u = v; · subst huv_eq; simp
  by_cases hvw_eq : v = w; · subst hvw_eq; simp
  obtain ⟨p₁, hp₁⟩ := exists_path_pathWeight_eq_vertexWeightDist G s huv_eq huv
  obtain ⟨p₂, hp₂⟩ := exists_path_pathWeight_eq_vertexWeightDist G s hvw_eq hvw
  let q : G.Path u w := ⟨(p₁.val.append p₂.val).bypass, (p₁.val.append p₂.val).bypass_isPath⟩
  calc G.vertexWeightDist s u w ≤ pathWeight s q := G.vertexWeightDist_le_pathWeight hs q
    _ ≤ pathWeight s p₁ + pathWeight s p₂ := by
        rw [pathWeight_def, pathWeight_def, pathWeight_def]
        have hsub : q.val.support.toFinset ⊆ p₁.val.support.toFinset ∪ p₂.val.support.toFinset := by
          intro x hx; rw [List.mem_toFinset] at hx
          have hx' := (p₁.val.append p₂.val).support_bypass_subset_support hx
          rw [Walk.mem_support_append_iff] at hx'; simp [List.mem_toFinset, hx']
        linarith [Finset.sum_nonneg (s := p₁.val.support.toFinset ∩ p₂.val.support.toFinset)
          fun x _ ↦ hs x, Finset.sum_union_inter (s₁ := p₁.val.support.toFinset)
          (s₂ := p₂.val.support.toFinset) (f := s),
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hs x]
    _ = G.vertexWeightDist s u v + G.vertexWeightDist s v w := by rw [hp₁, hp₂]

/-- Adjacent vertices have `vertexWeightDist` bounded by the sum of their endpoint weights. -/
theorem vertexWeightDist_le_of_adj (G : SimpleGraph V) {s : V → ℝ} (hs : ∀ x, 0 ≤ s x)
    {u v : V} (hadj : G.Adj u v) : G.vertexWeightDist s u v ≤ s u + s v := by
  let p : G.Path u v :=
    ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])⟩
  refine (G.vertexWeightDist_le_pathWeight hs p).trans ?_
  rw [pathWeight_def, show p.val.support.toFinset = {u, v} by ext x; simp [p],
    Finset.sum_pair hadj.ne]

/-- Scaling invariance of `vertexWeightDist` for nonnegative scalars `c ≥ 0`. -/
lemma vertexWeightDist_smul (G : SimpleGraph V) {s : V → ℝ} (hs : ∀ x, 0 ≤ s x)
    {c : ℝ} (hc : 0 ≤ c) (u v : V) :
    G.vertexWeightDist (fun x ↦ c * s x) u v = c * G.vertexWeightDist s u v := by
  classical
  by_cases huv : u = v; · subst huv; simp
  by_cases hne : Nonempty (G.Path u v)
  · have hreach : G.Reachable u v := let ⟨p⟩ := hne; ⟨p.val⟩
    have hpw : ∀ p : G.Path u v, pathWeight (fun x ↦ c * s x) p = c * pathWeight s p := fun p ↦ by
      rw [pathWeight_def, pathWeight_def, Finset.mul_sum]
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := exists_path_pathWeight_eq_vertexWeightDist G s huv hreach
      rw [← hp, ← hpw p]; exact G.vertexWeightDist_le_pathWeight (fun x ↦ mul_nonneg hc (hs x)) p
    · obtain ⟨q, hq⟩ := exists_path_pathWeight_eq_vertexWeightDist G (fun x ↦ c * s x) huv hreach
      rw [← hq, hpw q]; exact mul_le_mul_of_nonneg_left (G.vertexWeightDist_le_pathWeight hs q) hc
  · unfold vertexWeightDist; simp [huv, hne]

/-- The dual distance-to-$\ell_2$-weight ratio
$\Lambda_s(G, B) = \frac{\sum_{\{u, v\} \in \binom{B}{2}} d_s(u, v)}{\sqrt{\sum_{v \in V} s(v)^2}}$
summed over unordered pairs of distinct boundary vertices. -/
noncomputable def lambdaRatio (G : SimpleGraph V) (B : Finset V) (s : V → ℝ) : ℝ :=
  (∑ e : (⊤ : SimpleGraph B).edgeFinset,
    G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V)) / Real.sqrt (∑ v : V, s v ^ 2)

lemma lambdaRatio_def (G : SimpleGraph V) (B : Finset V) (s : V → ℝ) :
    G.lambdaRatio B s = (∑ e : (⊤ : SimpleGraph B).edgeFinset,
      G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V)) / Real.sqrt (∑ v : V, s v ^ 2) :=
        rfl

/-- Ordered-vs-unordered boundary distance identity: summing $d_s(u, v)$ over all ordered pairs
$(u, v) \in B \times B$ equals twice the sum over unordered pairs $e \in E(K_B)$. -/
theorem sum_boundary_vertexWeightDist_eq_two_mul (G : SimpleGraph V) (B : Finset V) (s : V → ℝ) :
    (∑ u ∈ B, ∑ v ∈ B, G.vertexWeightDist s u v) =
      2 * ∑ e : (⊤ : SimpleGraph B).edgeFinset,
        G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V) := by
  let offDiag : Finset (B × B) := Finset.univ.filter (fun x : B × B ↦ x.1 ≠ x.2)
  have h1 : (∑ u ∈ B, ∑ v ∈ B, G.vertexWeightDist s u v) =
      ∑ x ∈ offDiag, G.vertexWeightDist s (x.1 : V) (x.2 : V) := by
    rw [← Finset.sum_coe_sort B]
    trans (∑ u : B, ∑ v : B, G.vertexWeightDist s (u : V) (v : V))
    · exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_coe_sort B _).symm
    have hdiag : (∑ x ∈ Finset.univ.filter (fun x : B × B ↦ ¬ x.1 ≠ x.2),
        G.vertexWeightDist s (x.1 : V) (x.2 : V)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [congrArg Subtype.val (not_not.mp (Finset.mem_filter.mp hx).2), vertexWeightDist_self]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : B × B ↦ x.1 ≠ x.2), hdiag, add_zero]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ s(x.1, x.2))
    (t := (⊤ : SimpleGraph B).edgeFinset) (fun x hx ↦ by
      rw [mem_edgeFinset, mem_edgeSet]; exact (Finset.mem_filter.mp hx).2),
    Finset.mul_sum, ← Finset.sum_coe_sort (⊤ : SimpleGraph B).edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let a : B := e.val.out.1; let b : B := e.val.out.2
  have hab_edge : s(a, b) = e.val := Sym2.mk_fst_out_snd_out e.val
  have hab_ne : a ≠ b := by
    have hmem := mem_edgeFinset.mp e.property; rw [← hab_edge, mem_edgeSet] at hmem; exact hmem
  have hfib : offDiag.filter (fun x : B × B ↦ s(x.1, x.2) = e.val) = {(a, b), (b, a)} := by
    ext ⟨x₁, x₂⟩
    simp only [offDiag, Finset.mem_filter, Finset.mem_univ, true_and, ← hab_edge, Sym2.eq_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl ⟨rfl, rfl⟩;
      exact Or.inr ⟨rfl, rfl⟩],
      by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨hab_ne, Or.inl ⟨rfl, rfl⟩⟩;
      exact ⟨hab_ne.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
  rw [hfib, Finset.sum_pair (fun h ↦ hab_ne (Prod.mk.inj h).1)]
  dsimp only [a, b]; rw [G.vertexWeightDist_symm s (e.val.out.2 : V) (e.val.out.1 : V)]; ring

/-- **Weak flow–metric duality.** For every unit $K_{|B|}$-boundary flow `F` and nonnegative
vertex weight `s`, $\Lambda_s(G, B) \le \mathrm{con}_2(F)$. -/
theorem lambdaRatio_le_flowCongestionTwo (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {F : BoundaryFlow G B ⊤} (hF : IsUnitCompleteBoundaryFlow G B F)
    {s : V → ℝ} (hs : ∀ v, 0 ≤ s v) :
    G.lambdaRatio B s ≤ flowCongestionTwo G B ⊤ F := by
  obtain ⟨hnn, hsum⟩ := hF; rw [lambdaRatio_def]
  by_cases hnorm : Real.sqrt (∑ v : V, s v ^ 2) = 0
  · rw [hnorm, div_zero]; exact flowCongestionTwo_nonneg G B ⊤ F
  rw [div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnorm))]
  have hedge_le : ∀ e : (⊤ : SimpleGraph B).edgeFinset,
      G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V) ≤
        ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), F e p * pathWeight s p := fun e ↦ by
    calc G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V)
      _ = ∑ p, F e p * G.vertexWeightDist s (e.val.out.1 : V) (e.val.out.2 : V) := by
          rw [← Finset.sum_mul, hsum e, one_mul]
      _ ≤ ∑ p, F e p * pathWeight s p := Finset.sum_le_sum fun p _ ↦
          mul_le_mul_of_nonneg_left (G.vertexWeightDist_le_pathWeight hs p) (hnn e p)
  have hbilin : (∑ e : (⊤ : SimpleGraph B).edgeFinset,
      ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), F e p * pathWeight s p) =
        ∑ v : V, vertexCongestion G B ⊤ F v * s v := by
    calc (∑ e, ∑ p, F e p * pathWeight s p)
      _ = ∑ e, ∑ p, ∑ v : V, (if v ∈ p.val.support then F e p else 0) * s v :=
          Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p _ ↦ by
            rw [pathWeight_eq_sum_univ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      _ = ∑ v : V, ∑ e, ∑ p, (if v ∈ p.val.support then F e p else 0) * s v := by
          trans (∑ e, ∑ v : V, ∑ p, (if v ∈ p.val.support then F e p else 0) * s v)
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ v : V, vertexCongestion G B ⊤ F v * s v := Finset.sum_congr rfl fun v _ ↦ by
          rw [vertexCongestion_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul _ _ _).symm
  have hcs : (∑ v : V, vertexCongestion G B ⊤ F v * s v) ≤
      flowCongestionTwo G B ⊤ F * Real.sqrt (∑ v : V, s v ^ 2) := by
    rw [flowCongestionTwo_def, ← Real.sqrt_mul (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦
      sq_nonneg (vertexCongestion G B ⊤ F v)) (∑ v : V, s v ^ 2),
      ← Real.sqrt_sq (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (vertexCongestion_nonneg hnn v) (hs v))]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun v ↦ vertexCongestion G B ⊤ F v) s)
  exact (Finset.sum_le_sum fun e _ ↦ hedge_le e).trans (hbilin.le.trans hcs)

private lemma continuous_finsetSum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Strong convex flow–metric duality (attainment form).** When all vertices in `B` (`2 ≤ #B`)
are pairwise reachable in `G`, there exist an optimal unit $K_{|B|}$-boundary flow `F^*` and a
nonnegative weight `s^* : V → ℝ` (namely $s^*(v) = C_{F^*}(v)$) attaining equality:
$\mathrm{con}_2(F^*) = \Lambda_{s^*}(G, B)$, minimizing $\mathrm{con}_2$ over all unit complete
boundary flows and maximizing $\Lambda_s$ over all nonnegative vertex weights. -/
theorem exists_optimal_flow_and_weight_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : 2 ≤ B.card) (hreach : ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v) :
    ∃ (Fstar : BoundaryFlow G B ⊤) (sstar : V → ℝ),
      IsUnitCompleteBoundaryFlow G B Fstar ∧ (∀ v, 0 ≤ sstar v) ∧
      flowCongestionTwo G B ⊤ Fstar = G.lambdaRatio B sstar ∧
      (∀ F, IsUnitCompleteBoundaryFlow G B F →
        flowCongestionTwo G B ⊤ Fstar ≤ flowCongestionTwo G B ⊤ F) ∧
      (∀ s, (∀ v, 0 ≤ s v) → G.lambdaRatio B s ≤ G.lambdaRatio B sstar) := by
  let S : Set (BoundaryFlow G B ⊤) := {F | IsUnitCompleteBoundaryFlow G B F}
  let K : Set (BoundaryFlow G B ⊤) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hS_sub : S ⊆ K := fun F hF e _ p _ ↦ ⟨hF.1 e p, by
    have := Finset.single_le_sum (fun q _ ↦ hF.1 e q) (Finset.mem_univ p); linarith [hF.2 e]⟩
  have hS_closed : IsClosed S := by
    have hS_eq : S =
        (⋂ (e : (⊤ : SimpleGraph B).edgeFinset) (p : G.Path (e.val.out.1 : V) (e.val.out.2 : V)),
          {F : BoundaryFlow G B ⊤ | 0 ≤ F e p}) ∩
        (⋂ e : (⊤ : SimpleGraph B).edgeFinset, {F : BoundaryFlow G B ⊤ | ∑ p, F e p = 1}) := by
      ext F; simp [S, IsUnitCompleteBoundaryFlow, IsUnitHBoundaryFlow]
    rw [hS_eq]; exact IsClosed.inter
      (isClosed_iInter fun e ↦ isClosed_iInter fun p ↦
        isClosed_le continuous_const ((continuous_apply p).comp (continuous_apply e)))
      (isClosed_iInter fun e ↦ isClosed_eq
        (continuous_finsetSum_real _ _ fun p _ ↦ (continuous_apply p).comp (continuous_apply e))
        continuous_const)
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hpath_ex : ∀ e : (⊤ : SimpleGraph B).edgeFinset,
      ∃ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), True := fun e ↦
    let ⟨w⟩ := hreach _ e.val.out.1.property _ e.val.out.2.property; ⟨⟨w.bypass, w.bypass_isPath⟩,
      trivial⟩
  choose c₀ _ using hpath_ex
  have hS_ne : S.Nonempty := ⟨indicatorBoundaryFlow G B ⊤ c₀,
    (isIntegralHBoundaryFlow_indicatorBoundaryFlow G B ⊤ c₀).1⟩
  let Φ : BoundaryFlow G B ⊤ → ℝ := fun F ↦ ∑ v : V, vertexCongestion G B ⊤ F v ^ 2
  have hΦ_cont : Continuous Φ := continuous_finsetSum_real _ _ fun v _ ↦ Continuous.pow
    (continuous_finsetSum_real _ _ fun e _ ↦ continuous_finsetSum_real _ _ fun p _ ↦ by
      by_cases hv : v ∈ p.val.support <;> simp only [hv, ↓reduceIte]
      · exact (continuous_apply p).comp (continuous_apply e)
      · exact continuous_const) 2
  obtain ⟨Fstar, hFstar_S, hmin⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hFstar : IsUnitCompleteBoundaryFlow G B Fstar := hFstar_S
  let sstar : V → ℝ := vertexCongestion G B ⊤ Fstar
  have hsstar_nn : ∀ v, 0 ≤ sstar v := vertexCongestion_nonneg hFstar.1
  have hdir : ∀ (e₀ : (⊤ : SimpleGraph B).edgeFinset)
      (q₀ : G.Path (e₀.val.out.1 : V) (e₀.val.out.2 : V)),
      (∑ p, Fstar e₀ p * pathWeight sstar p) ≤ pathWeight sstar q₀ := fun e₀ q₀ ↦ by
    let F₁ : BoundaryFlow G B ⊤ := fun e p ↦
      if h : e = e₀ then (if p = h ▸ q₀ then 1 else 0) else Fstar e p
    have hF₁ : IsUnitCompleteBoundaryFlow G B F₁ := ⟨fun e p ↦ by
      dsimp only [F₁]; split_ifs <;> [norm_num; norm_num; exact hFstar.1 e p], fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp [F₁]
      · simp only [F₁, he, ↓reduceDIte]; exact hFstar.2 e⟩
    let d : V → ℝ := fun v ↦ vertexCongestion G B ⊤ F₁ v - sstar v
    have hsum_d : ∑ v : V, sstar v * d v =
        pathWeight sstar q₀ - ∑ p, Fstar e₀ p * pathWeight sstar p := by
      have hd_eq : ∀ v : V, d v = (if v ∈ q₀.val.support then (1 : ℝ) else 0) -
          ∑ p, if v ∈ p.val.support then Fstar e₀ p else 0 := fun v ↦ by
        dsimp only [d, sstar]
        rw [vertexCongestion_def, vertexCongestion_def, ← Finset.sum_sub_distrib,
          Finset.sum_eq_single e₀]
        · simp only [F₁, ↓reduceDIte]; congr 1
          rw [Finset.sum_eq_single q₀]
          · simp
          · intro p _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro e _ hne; simp [F₁, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      calc ∑ v : V, sstar v * d v
        _ = (∑ v : V, if v ∈ q₀.val.support then sstar v else 0) -
              ∑ v : V, ∑ p, (if v ∈ p.val.support then Fstar e₀ p else 0) * sstar v := by
            simp_rw [hd_eq, mul_sub, Finset.sum_sub_distrib]; congr 1
            · exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
            · refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
        _ = pathWeight sstar q₀ - ∑ p, Fstar e₀ p * pathWeight sstar p := by
            rw [← pathWeight_eq_sum_univ, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [pathWeight_eq_sum_univ, Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    by_contra hlt; push Not at hlt
    let A : ℝ := ∑ v : V, d v ^ 2; let B_lin : ℝ := ∑ v : V, sstar v * d v
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let t : ℝ := min (1 / 2) (-B_lin / (A + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let Ft : BoundaryFlow G B ⊤ := fun e p ↦ (1 - t) * Fstar e p + t * F₁ e p
    have hFt_unit : IsUnitCompleteBoundaryFlow G B Ft :=
      ⟨fun e p ↦ add_nonneg (mul_nonneg (by linarith) (hFstar.1 e p))
        (mul_nonneg ht_pos.le (hF₁.1 e p)), fun e ↦ by
        simp_rw [Ft, Finset.sum_add_distrib, ← Finset.mul_sum, hFstar.2 e, hF₁.2 e]; ring⟩
    have hFt_cong : ∀ v : V, vertexCongestion G B ⊤ Ft v = sstar v + t * d v := fun v ↦ by
      dsimp only [Ft, d, sstar]
      rw [vertexCongestion_def, vertexCongestion_def, vertexCongestion_def]
      calc ∑ e, ∑ p, (if v ∈ p.val.support then (1 - t) * Fstar e p + t * F₁ e p else 0)
        _ = (1 - t) * (∑ e, ∑ p, if v ∈ p.val.support then Fstar e p else 0) +
              t * (∑ e, ∑ p, if v ∈ p.val.support then F₁ e p else 0) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p _ ↦ by
              split_ifs <;> ring
        _ = _ := by ring
    have hΦ_Ft : Φ Ft = Φ Fstar + 2 * t * B_lin + t ^ 2 * A := by
      dsimp only [Φ, B_lin, A, sstar]; simp_rw [hFt_cong]
      calc ∑ v : V, (vertexCongestion G B ⊤ Fstar v + t * d v) ^ 2
        _ = ∑ v : V, (vertexCongestion G B ⊤ Fstar v ^ 2 +
              2 * t * (vertexCongestion G B ⊤ Fstar v * d v) + t ^ 2 * d v ^ 2) :=
            Finset.sum_congr rfl fun v _ ↦ by ring
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht_bound : t * (A + 1) ≤ -B_lin := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hstrict : Φ Ft < Φ Fstar := by
      have htA : t * A < -2 * B_lin := by nlinarith
      have hquad : 2 * t * B_lin + t ^ 2 * A < 0 := by nlinarith
      linarith
    exact not_le_of_gt hstrict (hmin hFt_unit)
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < B.card)
  let e_wit : (⊤ : SimpleGraph B).edgeFinset := ⟨s(⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩), by
    rw [mem_edgeFinset, mem_edgeSet]; exact fun h ↦ huv₀ (congrArg Subtype.val h)⟩
  have hcong_pos : 0 < ∑ v : V, sstar v ^ 2 := by
    have hsum1 : 0 < ∑ v : V, sstar v := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = ∑ p, Fstar e_wit p := (hFstar.2 e_wit).symm
        _ ≤ ∑ p, ∑ v : V, if v ∈ p.val.support then Fstar e_wit p else 0 :=
            Finset.sum_le_sum fun p _ ↦ by
              have hmem_u : (e_wit.val.out.1 : V) ∈ p.val.support := Walk.start_mem_support p.val
              simpa [hmem_u] using Finset.single_le_sum
                (f := fun v : V ↦ if v ∈ p.val.support then Fstar e_wit p else 0)
                (fun v _ ↦ by split_ifs <;> [exact hFstar.1 e_wit p; exact le_rfl])
                (Finset.mem_univ (e_wit.val.out.1 : V))
        _ = ∑ v : V, ∑ p, if v ∈ p.val.support then Fstar e_wit p else 0 := Finset.sum_comm
        _ ≤ ∑ v : V, sstar v := Finset.sum_le_sum fun v _ ↦ by
            dsimp only [sstar]; rw [vertexCongestion_def]
            exact Finset.single_le_sum
              (f := fun e : (⊤ : SimpleGraph B).edgeFinset ↦
                ∑ p, if v ∈ p.val.support then Fstar e p else 0)
              (fun e _ ↦ Finset.sum_nonneg fun p _ ↦ by
                split_ifs <;> [exact hFstar.1 e p; exact le_rfl]) (Finset.mem_univ e_wit)
    by_contra hle; push Not at hle
    have hall0 : ∀ v : V, sstar v = 0 := fun v ↦ sq_eq_zero_iff.mp (le_antisymm
      (by have := Finset.single_le_sum (fun x _ ↦ sq_nonneg (sstar x)) (Finset.mem_univ v)
          linarith) (sq_nonneg _))
    simp [hall0] at hsum1
  have hsqrt_pos : 0 < Real.sqrt (∑ v : V, sstar v ^ 2) := Real.sqrt_pos.mpr hcong_pos
  have heq_dual : flowCongestionTwo G B ⊤ Fstar = G.lambdaRatio B sstar := by
    refine le_antisymm ?_ (G.lambdaRatio_le_flowCongestionTwo B hFstar hsstar_nn)
    rw [lambdaRatio_def, le_div_iff₀ hsqrt_pos, flowCongestionTwo_def,
      show (∑ v : V, vertexCongestion G B ⊤ Fstar v ^ 2) = ∑ v : V, sstar v ^ 2 from rfl,
      Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hedge_eq : ∀ e : (⊤ : SimpleGraph B).edgeFinset,
        (∑ p, Fstar e p * pathWeight sstar p) ≤
          G.vertexWeightDist sstar (e.val.out.1 : V) (e.val.out.2 : V) := fun e ↦ by
      have hm := mem_edgeFinset.mp e.property; rw [← Sym2.mk_fst_out_snd_out e.val,
        mem_edgeSet] at hm
      obtain ⟨q, hq⟩ := exists_path_pathWeight_eq_vertexWeightDist G sstar
        (fun h ↦ hm (Subtype.ext h)) (hreach _ e.val.out.1.property _ e.val.out.2.property)
      rw [← hq]; exact hdir e q
    have hbilin : ∑ v : V, sstar v ^ 2 =
        ∑ e : (⊤ : SimpleGraph B).edgeFinset, ∑ p, Fstar e p * pathWeight sstar p := by
      calc ∑ v : V, sstar v ^ 2
        _ = ∑ v : V, (∑ e, ∑ p, if v ∈ p.val.support then Fstar e p else 0) * sstar v :=
            Finset.sum_congr rfl fun v _ ↦ by rw [sq]; rfl
        _ = ∑ e, ∑ p, ∑ v : V, (if v ∈ p.val.support then Fstar e p else 0) * sstar v := by
            trans (∑ v : V, ∑ e, ∑ p, (if v ∈ p.val.support then Fstar e p else 0) * sstar v)
            · refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_mul _ _ _
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ e, ∑ p, Fstar e p * pathWeight sstar p :=
            Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p _ ↦ by
              rw [pathWeight_eq_sum_univ, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hbilin]; exact Finset.sum_le_sum fun e _ ↦ hedge_eq e
  refine ⟨Fstar, sstar, hFstar, hsstar_nn, heq_dual,
    fun F hF ↦ Real.sqrt_le_sqrt (hmin hF), fun s hs ↦ ?_⟩
  rw [← heq_dual]; exact G.lambdaRatio_le_flowCongestionTwo B hFstar hs

/-- **Strong convex flow–metric duality (extrema identity).** Under pairwise reachability of `B`
with `2 ≤ #B`, $\inf_{F} \mathrm{con}_2(F) = \sup_{s \ge 0} \Lambda_s(G, B)$. -/
theorem sInf_flowCongestionTwo_eq_sSup_lambdaRatio (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB : 2 ≤ B.card) (hreach : ∀ u ∈ B, ∀ v ∈ B, G.Reachable u v) :
    sInf (flowCongestionTwo G B ⊤ '' {F | IsUnitCompleteBoundaryFlow G B F}) =
      sSup (G.lambdaRatio B '' {s : V → ℝ | ∀ v, 0 ≤ s v}) := by
  obtain ⟨Fstar, sstar, hFstar, hsstar, heq, hmin, hmax⟩ :=
    G.exists_optimal_flow_and_weight_eq B hB hreach
  have hInf : sInf (flowCongestionTwo G B ⊤ '' {F | IsUnitCompleteBoundaryFlow G B F}) =
      flowCongestionTwo G B ⊤ Fstar := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨F, _, rfl⟩; exact flowCongestionTwo_nonneg G B ⊤ F⟩
      ⟨Fstar, hFstar, rfl⟩)
    (le_csInf ⟨_, Fstar, hFstar, rfl⟩ (by rintro _ ⟨F, hF, rfl⟩; exact hmin F hF))
  have hSup : sSup (G.lambdaRatio B '' {s : V → ℝ | ∀ v, 0 ≤ s v}) = G.lambdaRatio B sstar :=
    le_antisymm (csSup_le ⟨_, sstar, hsstar, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hmax s hs))
      (le_csSup ⟨G.lambdaRatio B sstar, by rintro _ ⟨s, hs, rfl⟩; exact hmax s hs⟩
        ⟨sstar, hsstar, rfl⟩)
  rw [hInf, hSup, heq]

end VertexWeightDuality


section EndpointCongestion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every boundary vertex `b ∈ B` carries vertex congestion at least `#B - 1` under any unit
complete boundary flow on `(G, B)`. -/
theorem card_sub_one_le_vertexCongestion {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {F : BoundaryFlow G B ⊤} (hF : IsUnitCompleteBoundaryFlow G B F)
    {b : V} (hb : b ∈ B) : ((B.card : ℝ) - 1) ≤ vertexCongestion G B ⊤ F b := by
  classical
  have hmem : ∀ e : (⊤ : SimpleGraph B).edgeFinset, (⟨b, hb⟩ : B) ∈ e.val →
      (∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), if b ∈ p.val.support then F e p else 0) =
        1 := by
    intro e hbe
    have hpt : ∀ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), b ∈ p.val.support := fun p ↦ by
      have hsub : (⟨b, hb⟩ : B) = e.val.out.1 ∨ (⟨b, hb⟩ : B) = e.val.out.2 := by
        have h' : (⟨b, hb⟩ : B) ∈ s(e.val.out.1, e.val.out.2) := by rwa [Sym2.mk_fst_out_snd_out]
        exact Sym2.mem_iff.mp h'
      rcases hsub with h1 | h2
      · have h1' : b = (e.val.out.1 : V) := congrArg Subtype.val h1
        rw [h1']; exact p.val.start_mem_support
      · have h2' : b = (e.val.out.2 : V) := congrArg Subtype.val h2
        rw [h2']; exact p.val.end_mem_support
    calc (∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), if b ∈ p.val.support then F e p else 0)
      _ = ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V), F e p :=
          Finset.sum_congr rfl fun p _ ↦ by simp [hpt p]
      _ = 1 := hF.2 e
  let inc : Finset (⊤ : SimpleGraph B).edgeFinset :=
    Finset.univ.filter fun e ↦ (⟨b, hb⟩ : B) ∈ e.val
  have hge : (inc.card : ℝ) ≤ vertexCongestion G B ⊤ F b := by
    rw [vertexCongestion_def]
    calc (inc.card : ℝ)
      _ = ∑ _e ∈ inc, (1 : ℝ) := by simp
      _ = ∑ e ∈ inc, ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V),
            if b ∈ p.val.support then F e p else 0 :=
          Finset.sum_congr rfl fun e he ↦ (hmem e (Finset.mem_filter.mp he).2).symm
      _ ≤ ∑ e : (⊤ : SimpleGraph B).edgeFinset,
            ∑ p : G.Path (e.val.out.1 : V) (e.val.out.2 : V),
              if b ∈ p.val.support then F e p else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun e ↦
            Finset.sum_nonneg fun p _ ↦ by split_ifs; exacts [hF.1 e p, le_rfl]
  have hinc_card : inc.card = B.card - 1 := by
    let f : {x : B // x ≠ ⟨b, hb⟩} → inc := fun x ↦
      ⟨⟨s(⟨b, hb⟩, x.val), mem_edgeFinset.mpr x.property.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left _ _⟩⟩
    have hbij : Function.Bijective f := ⟨fun x y hxy ↦ Subtype.ext (by
        have heq : s((⟨b, hb⟩ : B), x.val) = s((⟨b, hb⟩ : B), y.val) :=
          congrArg (fun z : inc ↦ z.val.val) hxy
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact (y.property h.symm).elim), fun z ↦ by
        obtain ⟨e, he_in⟩ := z
        have hbe : (⟨b, hb⟩ : B) ∈ e.val := (Finset.mem_filter.mp he_in).2
        obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hbe
        have hne : y ≠ ⟨b, hb⟩ := fun h ↦ by
          have hadj : (⊤ : SimpleGraph B).Adj ⟨b, hb⟩ y := by
            have := mem_edgeFinset.mp e.property; rwa [hy] at this
          exact hadj h.symm
        refine ⟨⟨y, hne⟩, Subtype.ext (Subtype.ext hy.symm)⟩⟩
    have hc1 := Fintype.card_of_bijective hbij
    rw [Fintype.card_coe] at hc1
    rw [← hc1, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
  by_cases hB1 : 1 ≤ B.card
  · rw [hinc_card, Nat.cast_sub hB1, Nat.cast_one] at hge; exact hge
  · have hB0 : B.card = 0 := by omega
    exact (Finset.card_ne_zero_of_mem hb hB0).elim

/-- Universal endpoint-congestion lower bound: for any unit complete boundary flow `F` on `(G, B)`
with `1 ≤ #B`, $|B|(|B| - 1)^2 \le \mathrm{con}_2(F)^2$. -/
theorem card_mul_sq_sub_one_le_sq_flowCongestionTwo {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {F : BoundaryFlow G B ⊤} (hF : IsUnitCompleteBoundaryFlow G B F)
    (hB : 1 ≤ B.card) :
    (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2 ≤ flowCongestionTwo G B ⊤ F ^ 2 := by
  rw [flowCongestionTwo_sq]
  have h1 : (0 : ℝ) ≤ (B.card : ℝ) - 1 := by
    have : (1 : ℝ) ≤ B.card := by exact_mod_cast hB
    linarith
  calc (B.card : ℝ) * ((B.card : ℝ) - 1) ^ 2
    _ = ∑ _b ∈ B, ((B.card : ℝ) - 1) ^ 2 := by simp
    _ ≤ ∑ b ∈ B, vertexCongestion G B ⊤ F b ^ 2 :=
        Finset.sum_le_sum fun b hb ↦
          pow_le_pow_left₀ h1 (card_sub_one_le_vertexCongestion hF hb) 2
    _ ≤ ∑ v : V, vertexCongestion G B ⊤ F v ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

end EndpointCongestion

end SimpleGraph
