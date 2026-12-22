module

public import PaperLib.Combinatorics.Graph.Modularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Linearized Chord Diagram Preferential Attachment Multigraphs

This module formalizes the two-phase preferential attachment multigraph model (`T_M` and `G_n^h`)
of Bollobás, Riordan, Spencer, and Tusnády (*Random Structures & Algorithms* 18, 279–290, 2001),
Bollobás and Riordan (*Combinatorica* 24, 5–34, 2004), and van der Hofstad (*Random Graphs and
Complex Networks*, Vol. 1, Cambridge University Press, 2017), together with the modularity scaling
conjecture of Prokhorenkova, Prałat, and Raigorodskii (*Internet Mathematics*, 2017), under
standard Lean axioms.

## Main declarations
* `ProbabilityTheory.PATrajectory`, `ProbabilityTheory.paPrefixProj`, `ProbabilityTheory.paPrefix`,
  `ProbabilityTheory.paTrajectoryExtend`, `ProbabilityTheory.paTrajectorySuccEquiv`: trajectories,
  prefix restrictions, and step equivalence.
* `ProbabilityTheory.paTree`, `ProbabilityTheory.paStepWeight`, `ProbabilityTheory.paStepPMF`,
  `ProbabilityTheory.paTreePMF`, `ProbabilityTheory.paTreeMeasure`: Phase-1 mini-vertex multigraph,
  one-step recursions, and projective trajectory law.
* `ProbabilityTheory.paMiniToVertex`, `ProbabilityTheory.paMiniVertices`,
  `ProbabilityTheory.paGraph`: Phase-2 block quotient and exact invariant lifts to `paTree`.
* `ProbabilityTheory.PreferentialAttachmentModularityThetaConjecture`,
  `ProbabilityTheory.PreferentialAttachmentModularityThetaConjecture.exists_upper_bound`,
  `ProbabilityTheory.paTreePMF_two_witness`: modularity scaling conjecture and `M = 2` witness.

## References

* Katarzyna Rybarczyk, Małgorzata Sulkowska, *Modularity of preferential attachment graphs*,
  arXiv:2501.06771 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function MeasureTheory
open scoped ENNReal Graph

namespace ProbabilityTheory

/-! ### Sequential Attachment Trajectories -/
section Trajectories

/-- Space of `M`-step attachment trajectories `∀ t : Fin M, Fin (t.1 + 1)`. -/
abbrev PATrajectory (M : ℕ) : Type := ∀ t : Fin M, Fin (t.val + 1)

/-- Prefix restriction of an `M`-step attachment trajectory to its first `t ≤ M` steps. -/
def paPrefixProj {M : ℕ} (t : ℕ) (h : t ≤ M) (ω : PATrajectory M) : PATrajectory t :=
  fun s ↦ ω ⟨s.val, lt_of_lt_of_le s.isLt h⟩

theorem paPrefixProj_def {M : ℕ} (t : ℕ) (h : t ≤ M) (ω : PATrajectory M) :
    paPrefixProj t h ω = fun s : Fin t ↦ ω ⟨s.val, lt_of_lt_of_le s.isLt h⟩ := funext fun _ ↦ by
  rw [paPrefixProj]

@[simp, grind =] theorem paPrefixProj_apply {M : ℕ} (t : ℕ) (h : t ≤ M) (ω : PATrajectory M)
    (s : Fin t) : paPrefixProj t h ω s = ω ⟨s.val, lt_of_lt_of_le s.isLt h⟩ := by rw [paPrefixProj]

@[simp, grind =] theorem paPrefixProj_refl {M : ℕ} (ω : PATrajectory M) :
    paPrefixProj M le_rfl ω = ω := funext fun ⟨_, _⟩ ↦ by simp

@[simp, grind =] theorem paPrefixProj_trans {M t s : ℕ} (hs : s ≤ t) (ht : t ≤ M)
    (ω : PATrajectory M) : paPrefixProj s hs (paPrefixProj t ht ω) =
      paPrefixProj s (hs.trans ht) ω := funext fun _ ↦ by simp

/-- Total prefix restriction of an `M`-step trajectory to `min t M` steps. -/
def paPrefix {M : ℕ} (t : ℕ) (ω : PATrajectory M) : PATrajectory (min t M) :=
  paPrefixProj (min t M) (Nat.min_le_right t M) ω

theorem paPrefix_def {M : ℕ} (t : ℕ) (ω : PATrajectory M) :
    paPrefix t ω = paPrefixProj (min t M) (Nat.min_le_right t M) ω := by rw [paPrefix]

@[simp, grind =] theorem paPrefix_apply {M : ℕ} (t : ℕ) (ω : PATrajectory M) (s : Fin (min t M)) :
    paPrefix t ω s = ω ⟨s.val, lt_of_lt_of_le s.isLt (Nat.min_le_right t M)⟩ := by
  rw [paPrefix, paPrefixProj_apply]

/-- Append a final attachment choice `a : Fin (t + 1)` to a `t`-step trajectory `ω`. -/
def paTrajectoryExtend {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) : PATrajectory (t + 1) :=
  fun s ↦ if hs : s.val < t then ω ⟨s.val, hs⟩ else a.cast (by omega)

theorem paTrajectoryExtend_def {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) :
    paTrajectoryExtend ω a = fun s : Fin (t + 1) ↦
      if hs : s.val < t then ω ⟨s.val, hs⟩ else a.cast (by omega) := funext fun _ ↦ by
  rw [paTrajectoryExtend]

@[simp, grind =] theorem paTrajectoryExtend_of_lt {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1))
    {s : Fin (t + 1)} (hs : s.val < t) : paTrajectoryExtend ω a s = ω ⟨s.val, hs⟩ := by
  rw [paTrajectoryExtend]; exact dite_eq_left_of_eq_true (eq_true hs)

@[grind =] theorem paTrajectoryExtend_castSucc {t : ℕ} (ω : PATrajectory t)
    (a : Fin (t + 1)) (i : Fin t) : (paTrajectoryExtend ω a i.castSucc).val = (ω i).val := by
  have hi : (i.castSucc).val < t := i.isLt; rw [paTrajectoryExtend_of_lt ω a hi]; rfl

@[simp, grind =] theorem paTrajectoryExtend_last {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) :
    paTrajectoryExtend ω a ⟨t, Nat.lt_succ_self t⟩ = a := by
  rw [paTrajectoryExtend]; exact dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl t))

@[simp, grind =] theorem paPrefixProj_paTrajectoryExtend {t : ℕ} (ω : PATrajectory t)
    (a : Fin (t + 1)) : paPrefixProj t (Nat.le_succ t) (paTrajectoryExtend ω a) = ω :=
  funext fun s ↦ by simp [s.isLt]

/-- Projecting `paTrajectoryExtend ω a` to `k ≤ t` steps agrees with projecting `ω`. -/
theorem paPrefixProj_paTrajectoryExtend_of_le {t k : ℕ} (hk : k ≤ t) (ω : PATrajectory t)
    (a : Fin (t + 1)) :
    paPrefixProj k (hk.trans (Nat.le_succ t)) (paTrajectoryExtend ω a) = paPrefixProj k hk ω := by
  rw [← paPrefixProj_trans hk (Nat.le_succ t), paPrefixProj_paTrajectoryExtend]

@[simp, grind =] theorem paTrajectoryExtend_prefixProj_last {t : ℕ} (ω : PATrajectory (t + 1)) :
    paTrajectoryExtend (paPrefixProj t (Nat.le_succ t) ω) (ω ⟨t, Nat.lt_succ_self t⟩) = ω := by
  funext ⟨s, hs⟩; by_cases hlt : s < t <;> [simp [hlt]; {obtain rfl : s = t := (by omega); simp}]

/-- Injectivity of `paTrajectoryExtend ω` in the final choice `a`. -/
theorem paTrajectoryExtend_injective {t : ℕ} (ω : PATrajectory t) :
    Function.Injective (paTrajectoryExtend ω) := fun _ _ h ↦ by
  simpa using congrFun h ⟨t, Nat.lt_succ_self t⟩

@[simp] theorem paTrajectoryExtend_inj {t : ℕ} {ω₁ ω₂ : PATrajectory t} {a₁ a₂ : Fin (t + 1)} :
    paTrajectoryExtend ω₁ a₁ = paTrajectoryExtend ω₂ a₂ ↔ ω₁ = ω₂ ∧ a₁ = a₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (paPrefixProj t (Nat.le_succ t)) h,
    by simpa using congrFun h ⟨t, Nat.lt_succ_self t⟩⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩

/-- Equivalence splitting a `(t + 1)`-step trajectory into its `t`-prefix and last step. -/
def paTrajectorySuccEquiv (t : ℕ) : PATrajectory (t + 1) ≃ PATrajectory t × Fin (t + 1) where
  toFun ω := (paPrefixProj t (Nat.le_succ t) ω, ω ⟨t, Nat.lt_succ_self t⟩)
  invFun p := paTrajectoryExtend p.1 p.2
  left_inv := paTrajectoryExtend_prefixProj_last
  right_inv p := by ext <;> simp

@[simp, grind =] theorem paTrajectorySuccEquiv_apply (t : ℕ) (ω : PATrajectory (t + 1)) :
    paTrajectorySuccEquiv t ω = (paPrefixProj t (Nat.le_succ t) ω, ω ⟨t, Nat.lt_succ_self t⟩) := by
  rw [paTrajectorySuccEquiv]; rfl

@[simp, grind =] theorem paTrajectorySuccEquiv_symm_apply (t : ℕ)
    (p : PATrajectory t × Fin (t + 1)) :
    (paTrajectorySuccEquiv t).symm p = paTrajectoryExtend p.1 p.2 := by
  rw [paTrajectorySuccEquiv]; rfl
end Trajectories

/-! ### Private Edge-Indexed Multigraph Kernel -/
section EdgeIndexedKernel
private theorem ite_one_zero_congr {P Q : Prop} {dp : Decidable P} {dq : Decidable Q}
    (h : P ↔ Q) : @ite ℕ P dp 1 0 = @ite ℕ Q dq 1 0 := by cases dp <;> cases dq <;> simp_all

private theorem cIte_eq_one {P : Prop} {dp : Decidable P} (h : P) : @ite ℕ P dp 1 0 = 1 := by
  cases dp <;> simp_all

private theorem cIte_eq_zero {P : Prop} {dp : Decidable P} (h : ¬ P) : @ite ℕ P dp 1 0 = 0 := by
  cases dp <;> simp_all

private def edgeIdxGraph (V : Set ℕ) (M : ℕ) (u v : Fin M → ℕ) (hu : ∀ k, u k ∈ V)
    (hv : ∀ k, v k ∈ V) : Graph ℕ ℕ where
  vertexSet := V
  edgeSet := Set.Icc 1 M
  IsLink e x y := ∃ k : Fin M, e = k.val + 1 ∧ ((x = u k ∧ y = v k) ∨ (x = v k ∧ y = u k))
  isLink_symm _ _ := ⟨fun _ _ ⟨k, he, hxy⟩ ↦ ⟨k, he, by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩]⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ := fun ⟨k₁, he₁, h₁⟩ ⟨k₂, he₂, h₂⟩ ↦ by
    obtain rfl : k₁ = k₂ := Fin.ext (by omega)
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  edge_mem_iff_exists_isLink e := by
    simp only [mem_Icc]; refine ⟨fun ⟨h1, hM⟩ ↦ ⟨_, _, ⟨e - 1, by omega⟩, by dsimp; omega,
      Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, k, hk, _⟩ ↦ ⟨by omega, by omega⟩⟩
  left_mem_of_isLink _ _ _ := fun ⟨k, _, hxy⟩ ↦ by
    rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hu k, hv k]

private theorem finSuccInj (M : ℕ) : Function.Injective (fun k : Fin M ↦ k.val + 1) :=
  fun _ _ h ↦ Fin.ext (by dsimp at h; omega)

private theorem ncard_Icc_one (M : ℕ) : (Set.Icc 1 M).ncard = M := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega

private theorem ncard_succ_setOf {M : ℕ} (p : Fin M → Prop) :
    ((fun k : Fin M ↦ k.val + 1) '' {k | p k}).ncard =
      ∑ k : Fin M, @ite ℕ (p k) (Classical.propDecidable _) 1 0 := by classical
  rw [show {k : Fin M | p k} = ↑(Finset.univ.filter p) by ext k; simp,
    Set.ncard_image_of_injective _ (finSuccInj M), Set.ncard_coe_finset, Finset.card_filter]

private theorem edgeIdxGraph_degree_eq_sum {V : Set ℕ} {M : ℕ} {u v : Fin M → ℕ}
    (hu : ∀ k, u k ∈ V) (hv : ∀ k, v k ∈ V) (x : ℕ) : (edgeIdxGraph V M u v hu hv).degree x =
      ∑ k : Fin M, ((if u k = x then 1 else 0) + (if v k = x then 1 else 0)) := by
  let G := edgeIdxGraph V M u v hu hv; have _ : Finite E(G) := (Set.finite_Icc 1 M).to_subtype
  have hinc : G.incidenceSet x = (fun k : Fin M ↦ k.val + 1) '' {k | u k = x ∨ v k = x} := by
    ext e; simp only [Graph.mem_incidenceSet, Graph.Inc, G, edgeIdxGraph, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨_, k, he, hxy⟩ ↦ ⟨k, ?_, he.symm⟩, fun ⟨k, hk, he⟩ ↦ ?_⟩
    · rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [Or.inl rfl, Or.inr rfl]
    · rcases hk with rfl | rfl
      exacts [⟨v k, k, he.symm, Or.inl ⟨rfl, rfl⟩⟩, ⟨u k, k, he.symm, Or.inr ⟨rfl, rfl⟩⟩]
  have hloop : G.loopSet x = (fun k : Fin M ↦ k.val + 1) '' {k | u k = x ∧ v k = x} := by
    ext e; simp only [Graph.mem_loopSet, Graph.IsLoopAt, G, edgeIdxGraph, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨k, he, hxy⟩ ↦ ⟨k, ?_, he.symm⟩,
      fun ⟨k, ⟨huk, hvk⟩, he⟩ ↦ ⟨k, he.symm, Or.inl ⟨huk.symm, hvk.symm⟩⟩⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [⟨h1.symm, h2.symm⟩, ⟨h2.symm, h1.symm⟩]
  rw [G.degree_eq_ncard_add_ncard_of_finite, hinc, hloop, ncard_succ_setOf, ncard_succ_setOf,
    ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h1 : u k = x <;> by_cases h2 : v k = x
  · rw [cIte_eq_one (Or.inl h1), cIte_eq_one ⟨h1, h2⟩]; simp [h1, h2]
  · rw [cIte_eq_one (Or.inl h1), cIte_eq_zero (by simp [h2])]; simp [h1, h2]
  · rw [cIte_eq_one (Or.inr h2), cIte_eq_zero (by simp [h1])]; simp [h1, h2]
  · rw [cIte_eq_zero (by simp [h1, h2]), cIte_eq_zero (by simp [h1])]; simp [h1, h2]

private theorem edgeIdxGraph_volume_eq_sum {V : Set ℕ} (hV : V.Finite) {M : ℕ} {u v : Fin M → ℕ}
    (hu : ∀ k, u k ∈ V) (hv : ∀ k, v k ∈ V) (S : Set ℕ) : (edgeIdxGraph V M u v hu hv).volume S =
      ∑ k : Fin M, (@ite ℕ (u k ∈ S) (Classical.propDecidable _) 1 0 +
        @ite ℕ (v k ∈ S) (Classical.propDecidable _) 1 0) := by
  have hfin : (S ∩ V(edgeIdxGraph V M u v hu hv)).Finite := hV.subset inter_subset_right
  rw [(edgeIdxGraph V M u v hu hv).volume_eq_sum_toFinset hfin]
  simp_rw [edgeIdxGraph_degree_eq_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_ind : ∀ w ∈ V, (∑ x ∈ hfin.toFinset, if w = x then 1 else 0) =
      @ite ℕ (w ∈ S) (Classical.propDecidable _) 1 0 := fun w hw ↦ by
    by_cases hwS : w ∈ S
    · rw [Finset.sum_eq_single w (fun x _ hxw ↦ ite_eq_right_iff.mpr fun h ↦ (hxw h.symm).elim)
        fun hm ↦ (hm (hfin.mem_toFinset.mpr ⟨hwS, hw⟩)).elim]
      exact ite_one_zero_congr ⟨fun _ ↦ hwS, fun _ ↦ rfl⟩
    · rw [cIte_eq_zero hwS]; exact Finset.sum_eq_zero fun x hx ↦
        ite_eq_right_iff.mpr fun hwx ↦ (hwS (hwx.symm ▸ (hfin.mem_toFinset.mp hx).1)).elim
  rw [Finset.sum_add_distrib, hsum_ind (u k) (hu k), hsum_ind (v k) (hv k)]

private theorem edgeIdxGraph_innerEdges_eq_sum {V : Set ℕ} {M : ℕ} {u v : Fin M → ℕ}
    (hu : ∀ k, u k ∈ V) (hv : ∀ k, v k ∈ V) (S : Set ℕ) :
    (edgeIdxGraph V M u v hu hv).innerEdges S =
      ∑ k : Fin M, @ite ℕ (u k ∈ S ∧ v k ∈ S) (Classical.propDecidable _) 1 0 := by
  have hset : E((edgeIdxGraph V M u v hu hv).induce S) =
      (fun k : Fin M ↦ k.val + 1) '' {k | u k ∈ S ∧ v k ∈ S} := by
    ext e; simp only [Graph.edgeSet_induce, edgeIdxGraph, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, ⟨k, he, hxy⟩, hxS, hyS⟩ ↦ ⟨k, ?_, he.symm⟩,
      fun ⟨k, ⟨huS, hvS⟩, he⟩ ↦ ⟨u k, v k, ⟨k, he.symm, Or.inl ⟨rfl, rfl⟩⟩, huS, hvS⟩⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hxS, hyS⟩, ⟨hyS, hxS⟩]
  rw [Graph.innerEdges_def, hset, ncard_succ_setOf]

private theorem edgeIdxGraph_edgesBetween_eq_sum {V : Set ℕ} {M : ℕ} {u v : Fin M → ℕ}
    (hu : ∀ k, u k ∈ V) (hv : ∀ k, v k ∈ V) (S U : Set ℕ) :
    (edgeIdxGraph V M u v hu hv).edgesBetween S U = ∑ k : Fin M,
      @ite ℕ ((u k ∈ S ∨ v k ∈ S) ∧ (u k ∈ U ∨ v k ∈ U)) (Classical.propDecidable _) 1 0 := by
  let G := edgeIdxGraph V M u v hu hv
  have hset : {e ∈ E(G) | (∃ x ∈ S, G.Inc e x) ∧ (∃ y ∈ U, G.Inc e y)} =
      (fun k : Fin M ↦ k.val + 1) '' {k | (u k ∈ S ∨ v k ∈ S) ∧ (u k ∈ U ∨ v k ∈ U)} := by
    ext e; simp only [mem_ofPred_eq, Graph.Inc, G, edgeIdxGraph, mem_image]
    refine ⟨fun ⟨_, ⟨x, hxS, _, k₁, he₁, h₁⟩, ⟨y, hyU, _, k₂, he₂, h₂⟩⟩ ↦ ?_,
      fun ⟨k, ⟨hS, hU⟩, he⟩ ↦ ⟨⟨by omega, by omega⟩, ?_, ?_⟩⟩
    · obtain rfl : k₁ = k₂ := Fin.ext (by omega)
      exact ⟨k₁, ⟨by rcases h₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto,
        by rcases h₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> tauto⟩, he₁.symm⟩
    · rcases hS with huS | hvS; exacts [⟨u k, huS, v k, k, he.symm, Or.inl ⟨rfl, rfl⟩⟩,
        ⟨v k, hvS, u k, k, he.symm, Or.inr ⟨rfl, rfl⟩⟩]
    · rcases hU with huU | hvU; exacts [⟨u k, huU, v k, k, he.symm, Or.inl ⟨rfl, rfl⟩⟩,
        ⟨v k, hvU, u k, k, he.symm, Or.inr ⟨rfl, rfl⟩⟩]
  rw [G.edgesBetween_def, hset, ncard_succ_setOf]
end EdgeIndexedKernel

/-! ### Phase 1: Preferential Attachment Mini-Vertex Multigraph and Law -/
section PATree
private theorem paStepEndpoints_mem (M : ℕ) (ω : PATrajectory M) (k : Fin M) :
    k.val + 1 ∈ Set.Icc 1 M ∧ (ω k).val + 1 ∈ Set.Icc 1 M :=
  ⟨⟨by omega, by omega⟩, ⟨by omega, by have := (ω k).isLt; have := k.isLt; omega⟩⟩

/-- Phase-1 preferential attachment looped multigraph `T_M` on mini-vertices `{1, …, M}`. -/
def paTree (M : ℕ) (ω : PATrajectory M) : Graph ℕ ℕ :=
  edgeIdxGraph (Set.Icc 1 M) M (fun t ↦ t.val + 1) (fun t ↦ (ω t).val + 1)
    (fun t ↦ (paStepEndpoints_mem M ω t).1) (fun t ↦ (paStepEndpoints_mem M ω t).2)

@[simp, grind =] theorem vertexSet_paTree (M : ℕ) (ω : PATrajectory M) :
    V(paTree M ω) = Set.Icc 1 M := by rw [paTree]; rfl

@[simp, grind =] theorem edgeSet_paTree (M : ℕ) (ω : PATrajectory M) :
    E(paTree M ω) = Set.Icc 1 M := by rw [paTree]; rfl

@[simp, grind =] theorem isLink_paTree_iff (M : ℕ) (ω : PATrajectory M) (e x y : ℕ) :
    (paTree M ω).IsLink e x y ↔ ∃ t : Fin M, e = t.val + 1 ∧
      ((x = t.val + 1 ∧ y = (ω t).val + 1) ∨ (x = (ω t).val + 1 ∧ y = t.val + 1)) := by
          rw [paTree]; rfl

/-- Finiteness of the vertex set of `paTree M ω`. -/
instance instFiniteVertexSetPATree (M : ℕ) (ω : PATrajectory M) : Finite V(paTree M ω) := by
  rw [vertexSet_paTree]; exact (Set.finite_Icc 1 M).to_subtype

/-- Finiteness of the edge set of `paTree M ω`. -/
instance instFiniteEdgeSetPATree (M : ℕ) (ω : PATrajectory M) : Finite E(paTree M ω) := by
  rw [edgeSet_paTree]; exact (Set.finite_Icc 1 M).to_subtype

@[grind =] theorem ncard_vertexSet_paTree (M : ℕ) (ω : PATrajectory M) :
    V(paTree M ω).ncard = M := by rw [vertexSet_paTree, ncard_Icc_one]

/-- `paTree M ω` has `M` edges. -/
@[simp, grind =] theorem edgeCount_paTree (M : ℕ) (ω : PATrajectory M) :
    (paTree M ω).edgeCount = M := by rw [Graph.edgeCount_def, edgeSet_paTree, ncard_Icc_one]

/-- Total volume of `paTree M ω` is `2 * M`. -/
@[grind =] theorem graphVolume_paTree (M : ℕ) (ω : PATrajectory M) :
    (paTree M ω).graphVolume = 2 * M := by
  rw [Graph.graphVolume_eq_two_mul_edgeCount, edgeCount_paTree]

/-- Subgraph of `paTree M ω` induced on `{1, …, t}` (`t ≤ M`) equals `paTree t` on `t`-prefix. -/
theorem induce_paTree_Icc {M : ℕ} (t : ℕ) (h : t ≤ M) (ω : PATrajectory M) :
    (paTree M ω).induce (Set.Icc 1 t) = paTree t (paPrefixProj t h ω) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.induce_isLink, isLink_paTree_iff, paPrefixProj_apply, mem_Icc]
  refine ⟨fun ⟨⟨k, he, hxy⟩, hx, hy⟩ ↦
      ⟨⟨k.val, by rcases hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> omega⟩, he, hxy⟩, fun ⟨k, he, hxy⟩ ↦ ?_⟩
  have hw := (ω ⟨k.val, lt_of_lt_of_le k.isLt h⟩).isLt; refine ⟨⟨⟨k.val, lt_of_lt_of_le k.isLt h⟩,
      he, hxy⟩, ?_⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem degree_paTree_eq_sum (M : ℕ) (ω : PATrajectory M) (s : ℕ) : (paTree M ω).degree s =
    ∑ k : Fin M, ((if k.val + 1 = s then 1 else 0) + (if (ω k).val + 1 = s then 1 else 0)) := by
  rw [paTree]; exact edgeIdxGraph_degree_eq_sum _ _ s

private theorem volume_paTree_eq_sum (M : ℕ) (ω : PATrajectory M) (S : Set ℕ) :
    (paTree M ω).volume S = ∑ k : Fin M, (@ite ℕ (k.val + 1 ∈ S) (Classical.propDecidable _) 1 0 +
      @ite ℕ ((ω k).val + 1 ∈ S) (Classical.propDecidable _) 1 0) := by
  rw [paTree]; exact edgeIdxGraph_volume_eq_sum (Set.finite_Icc 1 M) _ _ S

private theorem innerEdges_paTree_eq_sum (M : ℕ) (ω : PATrajectory M) (S : Set ℕ) :
    (paTree M ω).innerEdges S =
      ∑ k : Fin M, @ite ℕ (k.val + 1 ∈ S ∧ (ω k).val + 1 ∈ S) (Classical.propDecidable _) 1 0 := by
  rw [paTree]; exact edgeIdxGraph_innerEdges_eq_sum _ _ S

private theorem edgesBetween_paTree_eq_sum (M : ℕ) (ω : PATrajectory M) (S U : Set ℕ) :
    (paTree M ω).edgesBetween S U = ∑ k : Fin M,
      @ite ℕ ((k.val + 1 ∈ S ∨ (ω k).val + 1 ∈ S) ∧ (k.val + 1 ∈ U ∨ (ω k).val + 1 ∈ U))
        (Classical.propDecidable _) 1 0 := by
  rw [paTree]; exact edgeIdxGraph_edgesBetween_eq_sum _ _ S U

/-- Initial base tree `paTree 1 ω` has a single loop at mini-vertex `1` of degree `2`. -/
@[simp, grind =] theorem paTree_one_degree (ω : PATrajectory 1) : (paTree 1 ω).degree 1 = 2 := by
  have h0 : (ω 0).val = 0 := by have := (ω 0).isLt; omega
  rw [degree_paTree_eq_sum, Fin.sum_univ_one]; dsimp; rw [h0]; rfl

/-- One-step degree recursion at an existing mini-vertex `s ∈ {1, …, t}`. -/
theorem degree_paTree_extend_of_mem_Icc {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) {s : ℕ}
    (hs : s ∈ Set.Icc 1 t) : (paTree (t + 1) (paTrajectoryExtend ω a)).degree s =
      (paTree t ω).degree s + (if a.val + 1 = s then 1 else 0) := by
  rw [degree_paTree_eq_sum, Fin.sum_univ_castSucc, degree_paTree_eq_sum]
  have hne : t + 1 ≠ s := by simp only [mem_Icc] at hs; omega
  have hpre : ∑ i : Fin t, ((if (i.castSucc).val + 1 = s then 1 else 0) +
        (if (paTrajectoryExtend ω a i.castSucc).val + 1 = s then 1 else 0)) =
      ∑ i : Fin t, ((if i.val + 1 = s then 1 else 0) + (if (ω i).val + 1 = s then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [paTrajectoryExtend_castSucc, Fin.val_castSucc]
  rw [hpre]; simp [Fin.last, hne]

/-- Degree of the newly added mini-vertex `t + 1` in `paTree (t + 1) (paTrajectoryExtend ω a)`. -/
theorem degree_paTree_extend_succ {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) :
    (paTree (t + 1) (paTrajectoryExtend ω a)).degree (t + 1) = 1 + (if a.val =
        t then 1 else 0) := by
  rw [degree_paTree_eq_sum, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ by
    have := i.isLt; have := (ω i).isLt; rw [paTrajectoryExtend_castSucc, Fin.val_castSucc]
    split_ifs <;> omega, zero_add]; simp [Fin.last]

/-- Every mini-vertex `s ∈ {1, …, M}` has degree at least `1` in `paTree M ω`. -/
theorem one_le_degree_paTree {M : ℕ} (ω : PATrajectory M) {s : ℕ} (hs : s ∈ Set.Icc 1 M) :
    1 ≤ (paTree M ω).degree s := by
  simp only [mem_Icc] at hs; rw [degree_paTree_eq_sum]
  exact le_trans (by dsimp; split_ifs <;> omega)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨s - 1, by omega⟩ : Fin M)))

private theorem mem_inter_Icc_succ_iff {x t : ℕ} (h1 : 1 ≤ x) (ht : x ≤ t) (A : Set ℕ) :
    x ∈ A ∩ Set.Icc 1 (t + 1) ↔ x ∈ A ∩ Set.Icc 1 t :=
  ⟨fun ⟨hA, _⟩ ↦ ⟨hA, h1, ht⟩, fun ⟨hA, _⟩ ↦ ⟨hA, h1, by omega⟩⟩

/-- One-step subset volume recursion on `paTree (t + 1) (paTrajectoryExtend ω a)`. -/
theorem volume_paTree_extend {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) (S : Set ℕ) :
    (paTree (t + 1) (paTrajectoryExtend ω a)).volume (S ∩ Set.Icc 1 (t + 1)) =
      (paTree t ω).volume (S ∩ Set.Icc 1 t) + @ite ℕ (t + 1 ∈ S) (Classical.propDecidable _) 1 0 +
        @ite ℕ (a.val + 1 ∈ S ∩ Set.Icc 1 (t + 1)) (Classical.propDecidable _) 1 0 := by
  rw [volume_paTree_eq_sum, Fin.sum_univ_castSucc, volume_paTree_eq_sum, add_assoc]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; have hi := i.isLt; have hω := (ω i).isLt; congr 1
    · exact ite_one_zero_congr (by
        rw [Fin.val_castSucc]; exact mem_inter_Icc_succ_iff (by omega) (by omega) S)
    · exact ite_one_zero_congr (by
        rw [paTrajectoryExtend_castSucc]; exact mem_inter_Icc_succ_iff (by omega) (by omega) S)
  · congr 1 <;> [exact ite_one_zero_congr (by
        dsimp [Fin.last]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega, le_rfl⟩⟩);
      exact ite_one_zero_congr (by simp [Fin.last])]

/-- One-step internal-edge recursion on `paTree (t + 1) (paTrajectoryExtend ω a)`. -/
theorem innerEdges_paTree_extend {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) (S : Set ℕ) :
    (paTree (t + 1) (paTrajectoryExtend ω a)).innerEdges (S ∩ Set.Icc 1 (t + 1)) =
      (paTree t ω).innerEdges (S ∩ Set.Icc 1 t) +
        @ite ℕ (t + 1 ∈ S ∧ a.val + 1 ∈ S ∩ Set.Icc 1 (t + 1)) (Classical.propDecidable _) 1 0 := by
  rw [innerEdges_paTree_eq_sum, Fin.sum_univ_castSucc, innerEdges_paTree_eq_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
    have hi := i.isLt; have hω := (ω i).isLt; rw [paTrajectoryExtend_castSucc, Fin.val_castSucc,
      mem_inter_Icc_succ_iff (by omega) (by omega) S,
      mem_inter_Icc_succ_iff (by omega) (by omega) S]
  · refine ite_one_zero_congr ?_
    rw [show paTrajectoryExtend ω a (Fin.last t) = a from paTrajectoryExtend_last _ _]
    dsimp [Fin.last]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega, le_rfl⟩, h2⟩⟩

/-- One-step disjoint inter-set edge recursion on `paTree (t + 1) (paTrajectoryExtend ω a)`. -/
theorem edgesBetween_paTree_extend_of_disjoint {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1))
    {S U : Set ℕ} (hSU : Disjoint S U) : (paTree (t + 1) (paTrajectoryExtend ω a)).edgesBetween
        (S ∩ Set.Icc 1 (t + 1)) (U ∩ Set.Icc 1 (t + 1)) =
      (paTree t ω).edgesBetween (S ∩ Set.Icc 1 t) (U ∩ Set.Icc 1 t) +
        @ite ℕ ((t + 1 ∈ S ∧ a.val + 1 ∈ U ∩ Set.Icc 1 t) ∨
          (t + 1 ∈ U ∧ a.val + 1 ∈ S ∩ Set.Icc 1 t)) (Classical.propDecidable _) 1 0 := by
  rw [edgesBetween_paTree_eq_sum, Fin.sum_univ_castSucc, edgesBetween_paTree_eq_sum]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ite_one_zero_congr ?_
    have hi := i.isLt; have hω := (ω i).isLt; rw [paTrajectoryExtend_castSucc, Fin.val_castSucc,
      mem_inter_Icc_succ_iff (x := i.val + 1) (by omega) (by omega),
      mem_inter_Icc_succ_iff (x := (ω i).val + 1) (by omega) (by omega),
      mem_inter_Icc_succ_iff (x := i.val + 1) (by omega) (by omega),
      mem_inter_Icc_succ_iff (x := (ω i).val + 1) (by omega) (by omega)]
  · refine ite_one_zero_congr ?_
    rw [show paTrajectoryExtend ω a (Fin.last t) = a from paTrajectoryExtend_last _ _]
    dsimp [Fin.last]; have := a.isLt; simp only [mem_inter_iff, mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h1 with ⟨htS, _⟩ | ⟨haS, _⟩ <;> rcases h2 with ⟨htU, _⟩ | ⟨haU, _⟩
      · exact (disjoint_left.mp hSU htS htU).elim
      · have : a.val + 1 ≠ t + 1 := fun hEq ↦ disjoint_left.mp hSU htS (hEq ▸ haU)
        exact Or.inl ⟨htS, haU, by omega, by omega⟩
      · have : a.val + 1 ≠ t + 1 := fun hEq ↦ disjoint_left.mp hSU (hEq ▸ haS) htU
        exact Or.inr ⟨htU, haS, by omega, by omega⟩
      · exact (disjoint_left.mp hSU haS haU).elim
    · rcases h with ⟨htS, haU, _, _⟩ | ⟨htU, haS, _, _⟩
      exacts [⟨Or.inl ⟨htS, by omega, le_rfl⟩, Or.inr ⟨haU, by omega, by omega⟩⟩,
        ⟨Or.inr ⟨haS, by omega, by omega⟩, Or.inl ⟨htU, by omega, le_rfl⟩⟩]

/-- Unnormalized attachment weight at step `t`: degree at `a.1 + 1` for `a.1 < t`, else `1`. -/
noncomputable def paStepWeight (t : ℕ) (ω : PATrajectory t) (a : Fin (t + 1)) : ℕ :=
  if a.val < t then (paTree t ω).degree (a.val + 1) else 1

theorem paStepWeight_def (t : ℕ) (ω : PATrajectory t) (a : Fin (t + 1)) :
    paStepWeight t ω a = if a.val < t then (paTree t ω).degree (a.val + 1) else 1 := by
  rw [paStepWeight]

@[simp, grind =] theorem paStepWeight_of_lt {t : ℕ} (ω : PATrajectory t) {a : Fin (t + 1)}
    (ha : a.val < t) : paStepWeight t ω a = (paTree t ω).degree (a.val + 1) := by
  rw [paStepWeight_def]; split_ifs; rfl

@[simp, grind =] theorem paStepWeight_last (t : ℕ) (ω : PATrajectory t) :
    paStepWeight t ω (Fin.last t) = 1 := by
  rw [paStepWeight_def]; split_ifs with h <;> [simp [Fin.last] at h; rfl]

/-- Total attachment weight across `Fin (t + 1)` equals `2 * t + 1`. -/
@[simp, grind =] theorem sum_paStepWeight (t : ℕ) (ω : PATrajectory t) :
    ∑ a : Fin (t + 1), paStepWeight t ω a = 2 * t + 1 := by
  rw [Fin.sum_univ_castSucc, paStepWeight_last]; congr 1
  have hfin : (Set.Icc 1 t ∩ V(paTree t ω)).Finite := Set.toFinite _
  have hcongr : ∑ i : Fin t, paStepWeight t ω i.castSucc =
      ∑ i : Fin t, (paTree t ω).degree (i.val + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [paStepWeight_of_lt ω i.isLt, Fin.val_castSucc]
  rw [hcongr, show ∑ i : Fin t, (paTree t ω).degree (i.val + 1) =
        ∑ v ∈ hfin.toFinset, (paTree t ω).degree v from Finset.sum_bij (fun i _ ↦ i.val + 1)
      (fun i _ ↦ by rw [hfin.mem_toFinset, vertexSet_paTree, inter_self, mem_Icc]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun v hv ↦ by
        rw [hfin.mem_toFinset, vertexSet_paTree, inter_self, mem_Icc] at hv
        exact ⟨⟨v - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩) (fun _ _ ↦ rfl),
    ← Graph.volume_eq_sum_toFinset hfin, ← vertexSet_paTree t ω, ← Graph.graphVolume_def,
    graphVolume_paTree]

/-- Conditional attachment PMF on `Fin (t + 1)` given the `t`-step trajectory `ω`. -/
noncomputable def paStepPMF (t : ℕ) (ω : PATrajectory t) : PMF (Fin (t + 1)) :=
  PMF.ofFintype (fun a ↦ (paStepWeight t ω a : ℝ≥0∞) / (2 * (t : ℝ≥0∞) + 1)) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, sum_paStepWeight]; push_cast
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness))

@[simp, grind =] theorem paStepPMF_apply (t : ℕ) (ω : PATrajectory t) (a : Fin (t + 1)) :
    paStepPMF t ω a = (paStepWeight t ω a : ℝ≥0∞) / (2 * (t : ℝ≥0∞) + 1) := by
  rw [paStepPMF, PMF.ofFintype_apply]

/-- Joint preferential attachment probability mass function on `PATrajectory M`. -/
noncomputable def paTreePMF : (M : ℕ) → PMF (PATrajectory M)
  | 0 => PMF.pure default
  | t + 1 => (paTreePMF t).bind fun ω ↦ (paStepPMF t ω).map (paTrajectoryExtend ω)

@[simp, grind =] theorem paTreePMF_zero : paTreePMF 0 = PMF.pure default := by rw [paTreePMF]

/-- Recursive bind step for `paTreePMF (t + 1)`. -/
theorem paTreePMF_succ (t : ℕ) :
    paTreePMF (t + 1) = (paTreePMF t).bind fun ω ↦ (paStepPMF t ω).map (paTrajectoryExtend ω) := by
  rw [paTreePMF]

@[grind =] theorem paTreePMF_zero_apply (ω : PATrajectory 0) : paTreePMF 0 ω = 1 := by
  rw [paTreePMF_zero, Subsingleton.elim ω default, PMF.pure_apply_self]

/-- Chain-rule factorization of `paTreePMF (t + 1)` on `paTrajectoryExtend ω a`. -/
@[simp, grind =] theorem paTreePMF_succ_extend {t : ℕ} (ω : PATrajectory t) (a : Fin (t + 1)) :
    paTreePMF (t + 1) (paTrajectoryExtend ω a) = paTreePMF t ω * paStepPMF t ω a := by
  rw [paTreePMF_succ, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ω]
  · congr 1; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a
      (fun b _ hba ↦ by simp [hba.symm]) fun hm ↦ (hm (Finset.mem_univ a)).elim]; simp
  · intro ω' _ hω'
    suffices ((paStepPMF t ω').map (paTrajectoryExtend ω')) (paTrajectoryExtend ω a) = 0 by
      rw [this, mul_zero]
    rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun b _ ↦ by simp [hω'.symm]
  · intro hm; exact (hm (Finset.mem_univ ω)).elim

/-- Projective marginal consistency: pushing `paTreePMF M` forward along `paPrefixProj t h`. -/
theorem paTreePMF_map_prefixProj {M : ℕ} (t : ℕ) (h : t ≤ M) :
    (paTreePMF M).map (paPrefixProj t h) = paTreePMF t := by induction M with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero h
            rw [show paPrefixProj 0 h = id from funext paPrefixProj_refl, PMF.map_id]
  | succ k ih =>
    rcases Nat.of_le_succ h with hk | rfl
    · have hstep : (paTreePMF (k + 1)).map (paPrefixProj k (Nat.le_succ k)) = paTreePMF k := by
        rw [paTreePMF_succ, PMF.map_bind]; simp_rw [PMF.map_comp, show ∀ ω : PATrajectory k,
          paPrefixProj k (Nat.le_succ k) ∘ paTrajectoryExtend ω = Function.const (Fin (k + 1)) ω
            from fun ω ↦ funext (paPrefixProj_paTrajectoryExtend ω), PMF.map_const]
        exact PMF.bind_pure _
      rw [show paPrefixProj t h = paPrefixProj t hk ∘ paPrefixProj k (Nat.le_succ k) from
        funext fun ω ↦ (paPrefixProj_trans hk (Nat.le_succ k) ω).symm, ← PMF.map_comp, hstep, ih hk]
    · rw [show paPrefixProj (k + 1) h = id from funext paPrefixProj_refl, PMF.map_id]

/-- Probability measure on `PATrajectory M` induced by `paTreePMF M`. -/
noncomputable def paTreeMeasure (M : ℕ) : Measure (PATrajectory M) := (paTreePMF M).toMeasure

theorem paTreeMeasure_def (M : ℕ) : paTreeMeasure M = (paTreePMF M).toMeasure := by
  rw [paTreeMeasure]

/-- `paTreeMeasure M` is a probability measure for every `M : ℕ`. -/
instance instIsProbabilityMeasurePATreeMeasure (M : ℕ) :
    IsProbabilityMeasure (paTreeMeasure M) := by rw [paTreeMeasure_def]; infer_instance

@[simp, grind =] theorem paTreeMeasure_singleton (M : ℕ) (ω : PATrajectory M) :
    paTreeMeasure M {ω} = paTreePMF M ω := by
  rw [paTreeMeasure_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]

/-- Finite-sum evaluation of `paTreeMeasure M` on any event `A : Set (PATrajectory M)`. -/
theorem paTreeMeasure_apply (M : ℕ) (A : Set (PATrajectory M)) :
    paTreeMeasure M A = ∑ ω : PATrajectory M, A.indicator (paTreePMF M) ω := by
  rw [paTreeMeasure_def, PMF.toMeasure_apply _ (MeasurableSet.of_discrete), tsum_fintype]

/-- Marginal consistency of `paTreeMeasure` under `paPrefixProj`. -/
theorem paTreeMeasure_map_prefixProj {M : ℕ} (t : ℕ) (h : t ≤ M) :
    (paTreeMeasure M).map (paPrefixProj t h) = paTreeMeasure t := by
  rw [paTreeMeasure_def, paTreeMeasure_def,
    PMF.toMeasure_map (paPrefixProj t h) (paTreePMF M) (measurable_of_finite _),
    paTreePMF_map_prefixProj]
end PATree

/-! ### Phase 2: Block-Merged Preferential Attachment Multigraph -/
section PAGraph
/-- Quotient map grouping mini-vertices `{h (i - 1) + 1, …, h i}` into vertex `i` (`1`-indexed). -/
def paMiniToVertex (h u : ℕ) : ℕ := (u - 1) / h + 1

theorem paMiniToVertex_def (h u : ℕ) : paMiniToVertex h u = (u - 1) / h + 1 := by
  rw [paMiniToVertex]

private theorem paMiniToVertex_le_iff {h u i : ℕ} (hh : 1 ≤ h) (hu : 1 ≤ u) :
    paMiniToVertex h u ≤ i ↔ u ≤ h * i := by
  rw [paMiniToVertex_def]; rcases Nat.eq_zero_or_pos i with rfl | _ <;> [simp; skip]
  · omega
  · rw [show (u - 1) / h + 1 ≤ i ↔ (u - 1) / h < i from ⟨by omega, by omega⟩,
      Nat.div_lt_iff_lt_mul (by omega), mul_comm i h]; omega

private theorem paMiniToVertex_eq_iff {h u i : ℕ} (hh : 1 ≤ h) (hu : 1 ≤ u) (hi : 1 ≤ i) :
    paMiniToVertex h u = i ↔ u ∈ Set.Icc (h * (i - 1) + 1) (h * i) := by
  rw [mem_Icc, le_antisymm_iff, paMiniToVertex_le_iff hh hu, paMiniToVertex_def,
    show i ≤ (u - 1) / h + 1 ↔ i - 1 ≤ (u - 1) / h from ⟨by omega, by omega⟩,
    Nat.le_div_iff_mul_le (by omega), mul_comm (i - 1) h, and_comm]
  exact and_congr_left' ⟨by omega, by omega⟩

/-- For `1 ≤ h`, `paMiniToVertex h` maps `{1, …, h * n}` into `{1, …, n}`. -/
theorem paMiniToVertex_mem_Icc {h n u : ℕ} (hh : 1 ≤ h) (hu : u ∈ Set.Icc 1 (h * n)) :
    paMiniToVertex h u ∈ Set.Icc 1 n := by
  simp only [mem_Icc] at hu ⊢; exact ⟨by rw [paMiniToVertex_def]; exact Nat.le_add_left 1 _,
    (paMiniToVertex_le_iff hh hu.1).mpr hu.2⟩

/-- Preimage in `{1, …, h * n}` of a vertex subset `S` under `paMiniToVertex h`. -/
def paMiniVertices (h n : ℕ) (S : Set ℕ) : Set ℕ :=
  {u ∈ Set.Icc 1 (h * n) | paMiniToVertex h u ∈ S}

theorem paMiniVertices_def (h n : ℕ) (S : Set ℕ) :
    paMiniVertices h n S = {u ∈ Set.Icc 1 (h * n) | paMiniToVertex h u ∈ S} := by
  rw [paMiniVertices]

@[simp, grind =] theorem mem_paMiniVertices_iff (h n : ℕ) (S : Set ℕ) (u : ℕ) :
    u ∈ paMiniVertices h n S ↔ u ∈ Set.Icc 1 (h * n) ∧ paMiniToVertex h u ∈ S := by
  rw [paMiniVertices]; rfl

private theorem paMiniVertices_subset_Icc (h n : ℕ) (S : Set ℕ) :
    paMiniVertices h n S ⊆ Set.Icc 1 (h * n) :=
  fun _ hu ↦ ((mem_paMiniVertices_iff h n S _).mp hu).1

/-- Fiber of `i ∈ {1, …, n}` in `{1, …, h * n}` is `{h * (i - 1) + 1, …, h * i}`. -/
theorem paMiniVertices_singleton {h n i : ℕ} (hh : 1 ≤ h) (hi : i ∈ Set.Icc 1 n) :
    paMiniVertices h n {i} = Set.Icc (h * (i - 1) + 1) (h * i) := by
  simp only [mem_Icc] at hi; ext u; simp only [mem_paMiniVertices_iff, mem_singleton_iff, mem_Icc]
  exact ⟨fun ⟨⟨hu1, _⟩, heq⟩ ↦ (paMiniToVertex_eq_iff hh hu1 hi.1).mp heq,
    fun ⟨hl, hr⟩ ↦ ⟨⟨by omega, le_trans hr (Nat.mul_le_mul_left h hi.2)⟩,
      (paMiniToVertex_eq_iff hh (by omega) hi.1).mpr ⟨hl, hr⟩⟩⟩

/-- Each vertex `i ∈ {1, …, n}` has `h` mini-vertices in `{1, …, h * n}`. -/
theorem ncard_paMiniVertices_singleton {h n i : ℕ} (hh : 1 ≤ h) (hi : i ∈ Set.Icc 1 n) :
    (paMiniVertices h n {i}).ncard = h := by
  simp only [mem_Icc] at hi; rw [paMiniVertices_singleton hh hi, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  have : h * i - h * (i - 1) = h := by
    rw [← Nat.mul_sub_left_distrib, show i - (i - 1) = 1 by omega, mul_one]
  omega

/-- For `1 ≤ h` and `S ⊆ {1, …, n}`, `(paMiniVertices h n S).ncard = h * S.ncard`. -/
theorem ncard_paMiniVertices {h n : ℕ} (hh : 1 ≤ h) {S : Set ℕ} (hS : S ⊆ Set.Icc 1 n) :
    (paMiniVertices h n S).ncard = h * S.ncard := by
  have hSfin : S.Finite := (Set.finite_Icc 1 n).subset hS
  let B : ℕ → Finset ℕ := fun i ↦ Finset.Icc (h * (i - 1) + 1) (h * i)
  have hset : paMiniVertices h n S = ↑(hSfin.toFinset.biUnion B) := by
    ext u; simp only [mem_paMiniVertices_iff, Finset.mem_coe, Finset.mem_biUnion,
      hSfin.mem_toFinset, B, Finset.mem_Icc]
    refine ⟨fun ⟨hu, huS⟩ ↦ ⟨paMiniToVertex h u, huS, ?_⟩, fun ⟨i, hiS, hl, hr⟩ ↦ ?_⟩
    · have hi := hS huS; simp only [mem_Icc] at hu hi
      exact (paMiniToVertex_eq_iff hh hu.1 hi.1).mp rfl
    · have hi := hS hiS; simp only [mem_Icc] at hi
      exact ⟨⟨by omega, le_trans hr (Nat.mul_le_mul_left h hi.2)⟩,
        (paMiniToVertex_eq_iff hh (by omega) hi.1).mpr ⟨hl, hr⟩ ▸ hiS⟩
  have hdisj : (hSfin.toFinset : Set ℕ).PairwiseDisjoint B := fun i hi j hj hij ↦ by
    change Disjoint (B i) (B j); rw [Finset.disjoint_left]; intro u hui huj
    have hi' := (hS (hSfin.mem_toFinset.mp hi)).1; have hj' := (hS (hSfin.mem_toFinset.mp hj)).1
    rw [Finset.mem_Icc] at hui huj
    exact hij (((paMiniToVertex_eq_iff hh (by omega) hi').mpr hui).symm.trans
      ((paMiniToVertex_eq_iff hh (by omega) hj').mpr huj))
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i hi ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_Icc,
        ← paMiniVertices_singleton hh (hS (hSfin.mem_toFinset.mp hi)),
        ncard_paMiniVertices_singleton hh (hS (hSfin.mem_toFinset.mp hi))],
    Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card S hSfin]

/-- Prefix intersection compatibility of `paMiniVertices` for `1 ≤ h`. -/
theorem paMiniVertices_inter_Icc {h n i : ℕ} (hh : 1 ≤ h) (S : Set ℕ) :
    paMiniVertices h n (S ∩ Set.Icc 1 i) = paMiniVertices h n S ∩ Set.Icc 1 (h * i) := by
  ext u; simp only [mem_paMiniVertices_iff, mem_inter_iff, mem_Icc]
  exact ⟨fun ⟨⟨hu1, hun⟩, huS, _, hui⟩ ↦
      ⟨⟨⟨hu1, hun⟩, huS⟩, hu1, (paMiniToVertex_le_iff hh hu1).mp hui⟩,
    fun ⟨⟨⟨hu1, hun⟩, huS⟩, _, hui⟩ ↦ ⟨⟨hu1, hun⟩, huS,
      by rw [paMiniToVertex_def]; exact Nat.le_add_left 1 _,
      (paMiniToVertex_le_iff hh hu1).mpr hui⟩⟩

private theorem paMiniVertices_inter_Icc_eq {h n i : ℕ} (hi : i ≤ n) (S : Set ℕ) :
    paMiniVertices h n S ∩ Set.Icc 1 (h * i) = paMiniVertices h i S := by
  ext u; simp only [mem_inter_iff, mem_paMiniVertices_iff, mem_Icc]
  exact ⟨fun ⟨⟨_, huS⟩, hu1, hui⟩ ↦ ⟨⟨hu1, hui⟩, huS⟩,
    fun ⟨⟨hu1, hui⟩, huS⟩ ↦ ⟨⟨⟨hu1, le_trans hui (Nat.mul_le_mul_left h hi)⟩, huS⟩, hu1, hui⟩⟩

/-- Complement compatibility of `paMiniVertices` on `{1, …, n} \ S`. -/
theorem paMiniVertices_sdiff (h n : ℕ) (S : Set ℕ) :
    paMiniVertices h n (Set.Icc 1 n \ S) = Set.Icc 1 (h * n) \ paMiniVertices h n S := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · ext u; simp
  · ext u; simp only [mem_paMiniVertices_iff, mem_sdiff]
    exact ⟨fun ⟨hu, _, huS⟩ ↦ ⟨hu, fun ⟨_, huS'⟩ ↦ huS huS'⟩,
      fun ⟨hu, hnmem⟩ ↦ ⟨hu, paMiniToVertex_mem_Icc hh hu, fun huS ↦ hnmem ⟨hu, huS⟩⟩⟩

private def paGraphCore {h : ℕ} (hh : 1 ≤ h) (n : ℕ) (ω : PATrajectory (h * n)) : Graph ℕ ℕ :=
  edgeIdxGraph (Set.Icc 1 n) (h * n)
    (fun k ↦ paMiniToVertex h (k.val + 1)) (fun k ↦ paMiniToVertex h ((ω k).val + 1))
    (fun k ↦ paMiniToVertex_mem_Icc hh (paStepEndpoints_mem (h * n) ω k).1)
    (fun k ↦ paMiniToVertex_mem_Icc hh (paStepEndpoints_mem (h * n) ω k).2)

/-- Phase-2 preferential attachment multigraph `G_n^h` on `{1, …, n}` (`⊥` when `h = 0`). -/
def paGraph (h n : ℕ) (ω : PATrajectory (h * n)) : Graph ℕ ℕ :=
  if hh : 1 ≤ h then paGraphCore hh n ω else ⊥

private theorem paGraph_eq_core {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    paGraph h n ω = paGraphCore hh n ω := by rw [paGraph]; split_ifs; rfl

@[simp, grind =] theorem paGraph_zero_left (n : ℕ) (ω : PATrajectory (0 * n)) :
    paGraph 0 n ω = ⊥ := by rw [paGraph]; simp

/-- Vertex set of `paGraph h n ω` for `1 ≤ h` is `{1, …, n}`. -/
theorem vertexSet_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    V(paGraph h n ω) = Set.Icc 1 n := by rw [paGraph_eq_core hh]; rfl

/-- Edge set of `paGraph h n ω` for `1 ≤ h` is `{1, …, h * n}`. -/
theorem edgeSet_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    E(paGraph h n ω) = Set.Icc 1 (h * n) := by rw [paGraph_eq_core hh]; rfl

/-- Link relation of `paGraph h n ω` for `1 ≤ h` as the quotient of `paTree (h * n) ω`. -/
theorem isLink_paGraph_iff {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) (e x y : ℕ) :
    (paGraph h n ω).IsLink e x y ↔ ∃ u v, (paTree (h * n) ω).IsLink e u v ∧
      x = paMiniToVertex h u ∧ y = paMiniToVertex h v := by
  rw [paGraph_eq_core hh]; simp only [paGraphCore, edgeIdxGraph, isLink_paTree_iff]
  refine ⟨fun ⟨k, he, hxy⟩ ↦ ?_, fun ⟨u, v, ⟨k, he, hxy⟩, hxu, hyv⟩ ↦ ⟨k, he, ?_⟩⟩
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨k.val + 1, (ω k).val + 1, ⟨k, he, Or.inl ⟨rfl, rfl⟩⟩, rfl, rfl⟩,
      ⟨(ω k).val + 1, k.val + 1, ⟨k, he, Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl⟩]
  · subst hxu hyv; rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩]

/-- Finiteness of the vertex set of `paGraph h n ω`. -/
instance instFiniteVertexSetPAGraph (h n : ℕ) (ω : PATrajectory (h * n)) :
    Finite V(paGraph h n ω) := by
  by_cases hh : 1 ≤ h <;> [exact (vertexSet_paGraph hh ω) ▸ (Set.finite_Icc 1 n).to_subtype;
    {obtain rfl : h = 0 := (by omega); rw [paGraph_zero_left]; exact Set.finite_empty.to_subtype}]

/-- Finiteness of the edge set of `paGraph h n ω`. -/
instance instFiniteEdgeSetPAGraph (h n : ℕ) (ω : PATrajectory (h * n)) :
    Finite E(paGraph h n ω) := by
  by_cases hh : 1 ≤ h <;> [exact (edgeSet_paGraph hh ω) ▸ (Set.finite_Icc 1 (h * n)).to_subtype;
    {obtain rfl : h = 0 := (by omega); rw [paGraph_zero_left]; exact Set.finite_empty.to_subtype}]

/-- For `1 ≤ h`, `paGraph h n ω` has `n` vertices. -/
theorem ncard_vertexSet_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    V(paGraph h n ω).ncard = n := by rw [vertexSet_paGraph hh, ncard_Icc_one]

/-- For `1 ≤ h`, `paGraph h n ω` has `h * n` edges. -/
theorem edgeCount_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    (paGraph h n ω).edgeCount = h * n := by
  rw [Graph.edgeCount_def, edgeSet_paGraph hh, ncard_Icc_one]

/-- For `1 ≤ h`, `paGraph h n ω` has total volume `2 * (h * n)`. -/
theorem graphVolume_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) :
    (paGraph h n ω).graphVolume = 2 * (h * n) := by
  rw [Graph.graphVolume_eq_two_mul_edgeCount, edgeCount_paGraph hh]

/-- Volume of `S` in `paGraph h n ω` (`1 ≤ h`) equals volume of `paMiniVertices h n S` in `T`. -/
theorem volume_paGraph_eq_paTree {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) (S : Set ℕ) :
    (paGraph h n ω).volume S = (paTree (h * n) ω).volume (paMiniVertices h n S) := by
  rw [paGraph_eq_core hh, paGraphCore, edgeIdxGraph_volume_eq_sum (Set.finite_Icc 1 n),
    volume_paTree_eq_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨hk1, hk2⟩ := paStepEndpoints_mem (h * n) ω k
  congr 1 <;> [exact ite_one_zero_congr (by simp [mem_paMiniVertices_iff, hk1]);
    exact ite_one_zero_congr (by simp [mem_paMiniVertices_iff, hk2])]

/-- Internal edges of `S` in `paGraph h n ω` (`1 ≤ h`) lift to `paMiniVertices h n S` in `T`. -/
theorem innerEdges_paGraph_eq_paTree {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n))
    (S : Set ℕ) : (paGraph h n ω).innerEdges S =
      (paTree (h * n) ω).innerEdges (paMiniVertices h n S) := by
  rw [paGraph_eq_core hh, paGraphCore, edgeIdxGraph_innerEdges_eq_sum, innerEdges_paTree_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; obtain ⟨hk1, hk2⟩ := paStepEndpoints_mem (h * n) ω k
  exact ite_one_zero_congr (by simp [mem_paMiniVertices_iff, hk1, hk2])

/-- Inter-set edges in `paGraph h n ω` (`1 ≤ h`) lift to `paMiniVertices` in `paTree`. -/
theorem edgesBetween_paGraph_eq_paTree {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n))
    (S U : Set ℕ) : (paGraph h n ω).edgesBetween S U =
      (paTree (h * n) ω).edgesBetween (paMiniVertices h n S) (paMiniVertices h n U) := by
  rw [paGraph_eq_core hh, paGraphCore, edgeIdxGraph_edgesBetween_eq_sum, edgesBetween_paTree_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; obtain ⟨hk1, hk2⟩ := paStepEndpoints_mem (h * n) ω k
  exact ite_one_zero_congr (by simp [mem_paMiniVertices_iff, hk1, hk2])

/-- Degree of `v ∈ {1, …, n}` in `paGraph h n ω` (`1 ≤ h`) sums `paTree` mini-vertex degrees. -/
theorem degree_paGraph_eq_sum {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) {v : ℕ}
    (hv : v ∈ Set.Icc 1 n) : (paGraph h n ω).degree v =
      ∑ u ∈ Finset.Icc (h * (v - 1) + 1) (h * v), (paTree (h * n) ω).degree u := by
  have hvV : {v} ⊆ V(paGraph h n ω) := by
    rw [vertexSet_paGraph hh]; exact singleton_subset_iff.mpr hv
  have hsub : Set.Icc (h * (v - 1) + 1) (h * v) ⊆ V(paTree (h * n) ω) := by
    rw [vertexSet_paTree, ← paMiniVertices_singleton hh hv]; exact paMiniVertices_subset_Icc h n {v}
  have hvol := volume_paGraph_eq_paTree hh ω {v}
  rw [Graph.volume_eq_finsum_of_subset hvV, finsum_mem_singleton, paMiniVertices_singleton hh hv,
    Graph.volume_eq_finsum_of_subset hsub, ← Finset.coe_Icc, finsum_mem_coe_finset] at hvol
  exact hvol

/-- Every vertex of `paGraph h n ω` (`1 ≤ h`) has degree at least `h`. -/
theorem le_degree_paGraph {h n : ℕ} (hh : 1 ≤ h) (ω : PATrajectory (h * n)) {v : ℕ}
    (hv : v ∈ V(paGraph h n ω)) : h ≤ (paGraph h n ω).degree v := by
  rw [vertexSet_paGraph hh] at hv; rw [degree_paGraph_eq_sum hh ω hv]; calc
    h = ∑ _ ∈ Finset.Icc (h * (v - 1) + 1) (h * v), 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset, Finset.coe_Icc,
        ← paMiniVertices_singleton hh hv, ncard_paMiniVertices_singleton hh hv]
    _ ≤ ∑ u ∈ Finset.Icc (h * (v - 1) + 1) (h * v), (paTree (h * n) ω).degree u :=
      Finset.sum_le_sum fun u hu ↦ one_le_degree_paTree ω (paMiniVertices_subset_Icc h n {v}
        ((paMiniVertices_singleton hh hv).symm ▸ Finset.mem_Icc.mp hu))

/-- Subgraph of `paGraph h n ω` induced on `{1, …, i}` (`1 ≤ h`, `i ≤ n`) equals `paGraph h i`. -/
theorem induce_paGraph_Icc {h n i : ℕ} (hh : 1 ≤ h) (hi : i ≤ n) (ω : PATrajectory (h * n)) :
    (paGraph h n ω).induce (Set.Icc 1 i) =
      paGraph h i (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi) ω) := by
  refine Graph.ext (by simp [vertexSet_paGraph hh]) fun e x y ↦ ?_
  simp only [Graph.induce_isLink, isLink_paGraph_iff hh, isLink_paTree_iff, paPrefixProj_apply,
    mem_Icc]; refine ⟨fun ⟨⟨u, v, ⟨k, he, hxy⟩, hxu, hyv⟩, hx, hy⟩ ↦ ?_,
      fun ⟨u, v, ⟨k, he, hxy⟩, hxu, hyv⟩ ↦ ?_⟩
  · subst hxu hyv; refine ⟨u, v, ⟨⟨k.val, ?_⟩, he, hxy⟩, rfl, rfl⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := (paMiniToVertex_le_iff hh (by omega)).mp hx.2; omega
    · have := (paMiniToVertex_le_iff hh (by omega)).mp hy.2; omega
  · subst hxu hyv; let k' : Fin (h * n) := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.mul_le_mul_left h hi)⟩
    have := (ω k').isLt; have hu : u ∈ Set.Icc 1 (h * i) := by
      rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by omega, by omega⟩
    have hv : v ∈ Set.Icc 1 (h * i) := by
      rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by omega, by omega⟩
    exact ⟨⟨u, v, ⟨k', he, hxy⟩, rfl, rfl⟩, paMiniToVertex_mem_Icc hh hu,
      paMiniToVertex_mem_Icc hh hv⟩

/-- Internal edges of `S ∩ {1, …, i}` in `paGraph h n ω` lift to the `(h * i)`-prefix `paTree`. -/
theorem innerEdges_paGraph_inter_Icc_eq_paTree {h n i : ℕ} (hh : 1 ≤ h) (hi : i ≤ n)
    (ω : PATrajectory (h * n)) (S : Set ℕ) : (paGraph h n ω).innerEdges (S ∩ Set.Icc 1 i) =
      (paTree (h * i) (paPrefixProj (h * i) (Nat.mul_le_mul_left h hi) ω)).innerEdges
        (paMiniVertices h n S ∩ Set.Icc 1 (h * i)) := by
  have hE : E((paGraph h n ω).induce (S ∩ Set.Icc 1 i)) =
      E(((paGraph h n ω).induce (Set.Icc 1 i)).induce S) := by
    ext e; simp only [Graph.edgeSet_induce, Graph.induce_isLink, mem_inter_iff]
    exact ⟨fun ⟨x, y, hxy, ⟨hxS, hxi⟩, ⟨hyS, hyi⟩⟩ ↦ ⟨x, y, ⟨hxy, hxi, hyi⟩, hxS, hyS⟩,
      fun ⟨x, y, ⟨hxy, hxi, hyi⟩, hxS, hyS⟩ ↦ ⟨x, y, hxy, ⟨hxS, hxi⟩, ⟨hyS, hyi⟩⟩⟩
  rw [Graph.innerEdges_def, hE, induce_paGraph_Icc hh hi ω, ← Graph.innerEdges_def,
    innerEdges_paGraph_eq_paTree hh, paMiniVertices_inter_Icc_eq hi]
end PAGraph

/-! ### Open Conjecture on Modularity Scaling and `M = 2` Witness -/
section ConjectureAndWitness
/-- **Prokhorenkova–Prałat–Raigorodskii Modularity Scaling Conjecture** (*Internet Mathematics*,
2017): there exist `c₁, c₂ > 0` such that for all `h ≥ 1`, `(paGraph h n ω).modularity` lies in
`[c₁ / √h, c₂ / √h]` with probability tending to `1` as `n → ∞`. -/
def PreferentialAttachmentModularityThetaConjecture : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃h : ℕ⦄, 1 ≤ h → Filter.Tendsto (fun n : ℕ ↦ (paTreeMeasure (h * n)).real
    {ω | c₁ / Real.sqrt h ≤ (paGraph h n ω).modularity ∧
      (paGraph h n ω).modularity ≤ c₂ / Real.sqrt h}) Filter.atTop (nhds 1)

theorem preferentialAttachmentModularityThetaConjecture_def :
    PreferentialAttachmentModularityThetaConjecture =
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃h : ℕ⦄, 1 ≤ h → Filter.Tendsto (fun n : ℕ ↦
        (paTreeMeasure (h * n)).real {ω | c₁ / Real.sqrt h ≤ (paGraph h n ω).modularity ∧
          (paGraph h n ω).modularity ≤ c₂ / Real.sqrt h}) Filter.atTop (nhds 1) := by
  rw [PreferentialAttachmentModularityThetaConjecture]

@[simp, grind =] theorem preferentialAttachmentModularityThetaConjecture_iff :
    PreferentialAttachmentModularityThetaConjecture ↔
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃h : ℕ⦄, 1 ≤ h → Filter.Tendsto (fun n : ℕ ↦
        (paTreeMeasure (h * n)).real {ω | c₁ / Real.sqrt h ≤ (paGraph h n ω).modularity ∧
          (paGraph h n ω).modularity ≤ c₂ / Real.sqrt h}) Filter.atTop (nhds 1) := by
  rw [preferentialAttachmentModularityThetaConjecture_def]

/-- Conditional projection of `PreferentialAttachmentModularityThetaConjecture` onto its
`O(1 / √h)` high-probability upper bound. -/
theorem PreferentialAttachmentModularityThetaConjecture.exists_upper_bound
    (hconj : PreferentialAttachmentModularityThetaConjecture) :
    ∃ c₂ > 0, ∀ ⦃h : ℕ⦄, 1 ≤ h → Filter.Tendsto (fun n : ℕ ↦
      (paTreeMeasure (h * n)).real {ω | (paGraph h n ω).modularity ≤ c₂ / Real.sqrt h})
      Filter.atTop (nhds 1) := by
  obtain ⟨_, _, c₂, hc₂, hlim⟩ := hconj; exact ⟨c₂, hc₂, fun _ hh ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim hh) tendsto_const_nhds
      (fun _ ↦ measureReal_mono fun _ hω ↦ hω.2) (fun _ ↦ measureReal_le_one)⟩

/-- Exact two-step evaluation (`M = 2`): the two trajectories in `PATrajectory 2` have laws `2 / 3`
and `1 / 3`, and `paGraph 1 2` achieves modularity score `1 / 2` on `{{1}, {2}}` on two loops. -/
theorem paTreePMF_two_witness :
    let ω₁ : PATrajectory 1 := paTrajectoryExtend default 0
    let ω₂₀ : PATrajectory 2 := paTrajectoryExtend ω₁ 0
    let ω₂₁ : PATrajectory 2 := paTrajectoryExtend ω₁ 1
    ω₂₀ ≠ ω₂₁ ∧ paTreePMF 2 ω₂₀ = 2 / 3 ∧ paTreePMF 2 ω₂₁ = 1 / 3 ∧
      (paTreeMeasure 2).real {ω₂₀} = 2 / 3 ∧ (paTreeMeasure 2).real {ω₂₁} = 1 / 3 ∧
      (paGraph 1 2 ω₂₁).modularityScore {{1}, {2}} = 1 / 2 := by
  dsimp only; let ω₁ : PATrajectory 1 := paTrajectoryExtend default 0
  let ω₂₀ : PATrajectory 2 := paTrajectoryExtend ω₁ 0
  let ω₂₁ : PATrajectory 2 := paTrajectoryExtend ω₁ 1
  have hne : ω₂₀ ≠ ω₂₁ := fun h ↦ absurd (paTrajectoryExtend_inj.mp h).2 (by decide)
  have hpmf1 : paTreePMF 1 ω₁ = 1 := by
    rw [paTreePMF_succ_extend, paTreePMF_zero_apply, show (0 : Fin 1) = Fin.last 0 from rfl,
      paStepPMF_apply, paStepWeight_last]; norm_num
  have hp₀ : paTreePMF 2 ω₂₀ = 2 / 3 := by
    have hd : (paTree 1 ω₁).degree ((0 : Fin 2).val + 1) = 2 := paTree_one_degree ω₁
    rw [paTreePMF_succ_extend, hpmf1, one_mul, paStepPMF_apply,
      paStepWeight_of_lt ω₁ (by decide : (0 : Fin 2).val < 1), hd]; norm_num
  have hp₁ : paTreePMF 2 ω₂₁ = 1 / 3 := by
    rw [paTreePMF_succ_extend, hpmf1, one_mul, show (1 : Fin 2) = Fin.last 1 from rfl,
      paStepPMF_apply, paStepWeight_last]; norm_num
  have hcompl : V(paGraph 1 2 ω₂₁) \ ({1} : Set ℕ) = {2} := by
    rw [vertexSet_paGraph le_rfl]; ext x; simp only [mem_sdiff, mem_Icc, mem_singleton_iff]; omega
  have hmini1 : paMiniVertices 1 2 {1} = {1} := by
    rw [paMiniVertices_singleton le_rfl ⟨le_rfl, by decide⟩]
    ext x; simp only [mem_Icc, mem_singleton_iff]; omega
  have h00 : (ω₂₁ 0).val = 0 := by
    have h : ω₂₁ 0 = ω₁ 0 := paTrajectoryExtend_of_lt ω₁ 1 (s := 0) (by decide)
    rw [h]; exact congrArg Fin.val (paTrajectoryExtend_last default 0)
  have h11 : (ω₂₁ 1).val = 1 := congrArg Fin.val (paTrajectoryExtend_last ω₁ 1)
  have hinner1 : (paGraph 1 2 ω₂₁).innerEdges {1} = 1 := by
    rw [innerEdges_paGraph_eq_paTree le_rfl, hmini1, innerEdges_paTree_eq_sum, Fin.sum_univ_two]
    dsimp; rw [h00, h11, cIte_eq_one (by simp), cIte_eq_zero (by simp)]
  have hvol1 : (paGraph 1 2 ω₂₁).volume {1} = 2 := by
    rw [volume_paGraph_eq_paTree le_rfl, hmini1, volume_paTree_eq_sum, Fin.sum_univ_two]
    dsimp; rw [h00, h11, cIte_eq_one (by simp), cIte_eq_zero (by simp)]
  refine ⟨hne, hp₀, hp₁, ?_, ?_, ?_⟩
  · rw [Measure.real_def, paTreeMeasure_singleton, hp₀, ENNReal.toReal_div]; norm_num
  · rw [Measure.real_def, paTreeMeasure_singleton, hp₁, ENNReal.toReal_div]; norm_num
  · rw [← hcompl, Graph.modularityScore_pair_compl (singleton_nonempty 1), hinner1, hvol1,
      edgeCount_paGraph le_rfl, graphVolume_paGraph le_rfl]; norm_num
end ConjectureAndWitness
end ProbabilityTheory
