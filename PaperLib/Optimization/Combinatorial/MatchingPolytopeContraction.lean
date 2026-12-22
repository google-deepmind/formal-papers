/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Odd-Set Contraction and Gluing for Multigraph Matching Polytopes

Polyhedral and combinatorial infrastructure for Schrijver's inductive proof (1983) of Edmonds'
Matching Polytope Theorem on finite loopless multigraphs `ends : E → Sym2 V`:

1. Multigraph matching polytope (`Optimization.multigraphMatchingPolytope`), incidence/inner/cut
   sums, convexity, compactness, and active-kernel triviality at extreme points.
2. Tree bipartition (`Optimization.exists_bipartition_of_tree`) and even $2$-regular alternating
   kernel (`Optimization.exists_nonzero_kernel_of_two_regular_even`).
3. Induced restriction (`Optimization.inducedEnds`), odd-set contraction
   (`Optimization.contractEnds`), and Schrijver's probabilistic gluing
   (`Optimization.mem_convexHull_of_tight_oddSet`).

## References

* Aleksey Bolotnikov, *On a matching arrangement of a graph and LP-orientations of a matching
  polyhedron*, arXiv:2212.13749 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped BigOperators

namespace Optimization

universe u

section Definitions

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Edges of `ends : E → Sym2 V` incident to vertex `v`. -/
def multigraphIncEdges (ends : E → Sym2 V) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ v ∈ ends e

omit [Fintype V] in
/-- Definitional unfolding of `Optimization.multigraphIncEdges`. -/
theorem multigraphIncEdges_def (ends : E → Sym2 V) (v : V) :
    multigraphIncEdges ends v = Finset.univ.filter (fun e ↦ v ∈ ends e) := by rfl

omit [Fintype V] in
/-- Membership characterization of `Optimization.multigraphIncEdges`. -/
@[simp, grind =]
theorem mem_multigraphIncEdges_iff {ends : E → Sym2 V} {v : V} {e : E} :
    e ∈ multigraphIncEdges ends v ↔ v ∈ ends e := by
  simp [multigraphIncEdges]

/-- Edges of `ends : E → Sym2 V` with both endpoints in `S`. -/
def multigraphInnerEdges (ends : E → Sym2 V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ ∀ u ∈ ends e, u ∈ S

/-- Definitional unfolding of `Optimization.multigraphInnerEdges`. -/
theorem multigraphInnerEdges_def (ends : E → Sym2 V) (S : Finset V) :
    multigraphInnerEdges ends S = Finset.univ.filter (fun e ↦ ∀ u ∈ ends e, u ∈ S) := by rfl

/-- Membership characterization of `Optimization.multigraphInnerEdges`. -/
@[simp, grind =]
theorem mem_multigraphInnerEdges_iff {ends : E → Sym2 V} {S : Finset V} {e : E} :
    e ∈ multigraphInnerEdges ends S ↔ ∀ u ∈ ends e, u ∈ S := by
  simp [multigraphInnerEdges]

/-- Cut edges of `ends : E → Sym2 V` crossing `S` (one endpoint in `S`, one outside `S`). -/
def multigraphCutEdges (ends : E → Sym2 V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (∃ u ∈ ends e, u ∈ S) ∧ ¬(∀ u ∈ ends e, u ∈ S)

/-- Definitional unfolding of `Optimization.multigraphCutEdges`. -/
theorem multigraphCutEdges_def (ends : E → Sym2 V) (S : Finset V) :
    multigraphCutEdges ends S =
      Finset.univ.filter (fun e ↦ (∃ u ∈ ends e, u ∈ S) ∧ ¬(∀ u ∈ ends e, u ∈ S)) := by rfl

/-- Membership characterization of `Optimization.multigraphCutEdges`. -/
@[simp, grind =]
theorem mem_multigraphCutEdges_iff {ends : E → Sym2 V} {S : Finset V} {e : E} :
    e ∈ multigraphCutEdges ends S ↔ (∃ u ∈ ends e, u ∈ S) ∧ ¬(∀ u ∈ ends e, u ∈ S) := by
  simp [multigraphCutEdges]

/-- An edge finset `M : Finset E` is a **matching** of `ends : E → Sym2 V` if every vertex is
incident to at most one edge in `M`. -/
def IsMultigraphMatching (ends : E → Sym2 V) (M : Finset E) : Prop :=
  ∀ v : V, (M.filter fun e ↦ v ∈ ends e).card ≤ 1

omit [Fintype V] [Fintype E] in
/-- Definitional unfolding of `Optimization.IsMultigraphMatching`. -/
theorem isMultigraphMatching_def (ends : E → Sym2 V) (M : Finset E) :
    IsMultigraphMatching ends M = ∀ v : V, (M.filter fun e ↦ v ∈ ends e).card ≤ 1 := by rfl

omit [Fintype V] [Fintype E] in
/-- Characterization of `Optimization.IsMultigraphMatching`. -/
@[simp, grind =]
theorem isMultigraphMatching_iff {ends : E → Sym2 V} {M : Finset E} :
    IsMultigraphMatching ends M ↔ ∀ v : V, (M.filter fun e ↦ v ∈ ends e).card ≤ 1 := by rfl

/-- Decidability of `Optimization.IsMultigraphMatching`. -/
instance instDecidablePredIsMultigraphMatching (ends : E → Sym2 V) :
    DecidablePred (IsMultigraphMatching ends) := fun M ↦
  decidable_of_iff (∀ v : V, (M.filter fun e ↦ v ∈ ends e).card ≤ 1) isMultigraphMatching_iff.symm

/-- The finset of all matchings of `ends : E → Sym2 V`. -/
def multigraphMatchings (ends : E → Sym2 V) : Finset (Finset E) :=
  Finset.univ.filter (IsMultigraphMatching ends)

/-- Membership characterization of `Optimization.multigraphMatchings`. -/
@[simp, grind =]
theorem mem_multigraphMatchings_iff {ends : E → Sym2 V} {M : Finset E} :
    M ∈ multigraphMatchings ends ↔ IsMultigraphMatching ends M := by
  simp [multigraphMatchings]

/-- Characteristic indicator vector in `E → ℝ` of an edge finset `M : Finset E`. -/
def multigraphMatchingIndicator [DecidableEq E] (M : Finset E) : E → ℝ :=
  fun e ↦ if e ∈ M then 1 else 0

omit [Fintype E] in
/-- Evaluation of `Optimization.multigraphMatchingIndicator`. -/
@[simp, grind =]
theorem multigraphMatchingIndicator_apply [DecidableEq E] (M : Finset E) (e : E) :
    multigraphMatchingIndicator M e = if e ∈ M then 1 else 0 := by rfl

/-- Set of characteristic vectors of all matchings of `ends : E → Sym2 V`. -/
def multigraphMatchingIndicatorSet [DecidableEq E] (ends : E → Sym2 V) : Set (E → ℝ) :=
  multigraphMatchingIndicator '' (multigraphMatchings ends : Set (Finset E))

/-- Membership characterization of `Optimization.multigraphMatchingIndicatorSet`. -/
@[simp, grind =]
theorem mem_multigraphMatchingIndicatorSet_iff [DecidableEq E] {ends : E → Sym2 V} {x : E → ℝ} :
    x ∈ multigraphMatchingIndicatorSet ends ↔
      ∃ M : Finset E, IsMultigraphMatching ends M ∧ multigraphMatchingIndicator M = x := by
  simp [multigraphMatchingIndicatorSet]

/-- Edmonds' matching polyhedron for a finite multigraph `ends : E → Sym2 V`. -/
def multigraphMatchingPolytope (ends : E → Sym2 V) : Set (E → ℝ) :=
  {x : E → ℝ |
    (∀ e : E, 0 ≤ x e) ∧
    (∀ v : V, ∑ e ∈ multigraphIncEdges ends v, x e ≤ 1) ∧
    (∀ S : Finset V, Odd S.card →
      ∑ e ∈ multigraphInnerEdges ends S, x e ≤ (((S.card - 1) / 2 : ℕ) : ℝ))}

/-- Membership characterization of `Optimization.multigraphMatchingPolytope`. -/
@[simp, grind =]
theorem mem_multigraphMatchingPolytope_iff {ends : E → Sym2 V} {x : E → ℝ} :
    x ∈ multigraphMatchingPolytope ends ↔
      (∀ e : E, 0 ≤ x e) ∧
      (∀ v : V, ∑ e ∈ multigraphIncEdges ends v, x e ≤ 1) ∧
      (∀ S : Finset V, Odd S.card →
        ∑ e ∈ multigraphInnerEdges ends S, x e ≤ (((S.card - 1) / 2 : ℕ) : ℝ)) := by rfl

/-- Underlying simple graph of a loopless multigraph `ends : E → Sym2 V`. -/
def multigraphSimpleGraph (ends : E → Sym2 V) (hloop : ∀ e, ¬(ends e).IsDiag) : SimpleGraph V where
  Adj u v := ∃ e : E, ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, by rw [he, Sym2.eq_swap]⟩⟩
  loopless := ⟨fun v ⟨e, he⟩ ↦ hloop e (by rw [he]; simp)⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Adjacency characterization in `Optimization.multigraphSimpleGraph`. -/
@[simp, grind =]
theorem multigraphSimpleGraph_adj {ends : E → Sym2 V} {hloop : ∀ e, ¬(ends e).IsDiag} {u v : V} :
    (multigraphSimpleGraph ends hloop).Adj u v ↔ ∃ e : E, ends e = s(u, v) := by rfl

end Definitions

/-! ### Basic Polyhedral Properties and Handshaking Identities -/

section BasicProperties

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

private lemma sum_indicator_filter [DecidableEq E] (M : Finset E) (p : E → Prop) [DecidablePred p] :
    ∑ e ∈ Finset.univ.filter p, multigraphMatchingIndicator M e = ((M.filter p).card : ℝ) := by
  calc ∑ e ∈ Finset.univ.filter p, multigraphMatchingIndicator M e
      = ∑ e ∈ (Finset.univ.filter p).filter (· ∈ M), (1 : ℝ) := by
        simp only [multigraphMatchingIndicator_apply, Finset.sum_filter]
    _ = ((M.filter p).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]; congr 2; ext e; simp [and_comm]

omit [Fintype E] in
/-- `multigraphMatchingIndicator` is injective on edge finsets. -/
theorem multigraphMatchingIndicator_injective [DecidableEq E] :
    Function.Injective (multigraphMatchingIndicator (E := E)) := by
  intro A B hEq; ext e
  have h := congrFun hEq e; simp only [multigraphMatchingIndicator_apply] at h
  by_cases hA : e ∈ A <;> by_cases hB : e ∈ B <;> simp_all

/-- Every non-diagonal unordered pair has cardinality $2$ as a vertex finset. -/
theorem sym2_card_eq_two {e : Sym2 V} (h : ¬e.IsDiag) :
    (Finset.univ.filter fun v : V ↦ v ∈ e).card = 2 := by
  induction e with
  | mk a b =>
    have hab : a ≠ b := by simpa using h
    have hset : (Finset.univ.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
      ext v; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair hab]

private lemma sym2_filter_inter_card {e : Sym2 V} (h : ¬e.IsDiag) (S : Finset V) :
    (S.filter fun v : V ↦ v ∈ e).card =
      if ∀ u ∈ e, u ∈ S then 2 else if ∃ u ∈ e, u ∈ S then 1 else 0 := by
  induction e with
  | mk a b =>
    have hab : a ≠ b := by simpa using h
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · have hset : (S.filter fun v : V ↦ v ∈ s(a, b)) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h'.elim (· ▸ ha) (· ▸ hb), h'⟩⟩
      have hall : ∀ u ∈ s(a, b), u ∈ S := fun u hu ↦ by
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      rw [hset, Finset.card_pair hab]; simp only [eq_true hall, ↓reduceIte]
    · have hset : (S.filter fun v : V ↦ v ∈ s(a, b)) = {a} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        exact ⟨fun ⟨hv, h'⟩ ↦ h'.elim id (fun hv' ↦ (hb (hv' ▸ hv)).elim),
          fun h' ↦ ⟨h' ▸ ha, Or.inl h'⟩⟩
      have hna : ¬∀ u ∈ s(a, b), u ∈ S := fun h' ↦ hb (h' b (by simp))
      have hex : ∃ u ∈ s(a, b), u ∈ S := ⟨a, by simp, ha⟩
      rw [hset, Finset.card_singleton]; simp only [hna, hex, ↓reduceIte]
    · have hset : (S.filter fun v : V ↦ v ∈ s(a, b)) = {b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        exact ⟨fun ⟨hv, h'⟩ ↦ h'.elim (fun hv' ↦ (ha (hv' ▸ hv)).elim) id,
          fun h' ↦ ⟨h' ▸ hb, Or.inr h'⟩⟩
      have hna : ¬∀ u ∈ s(a, b), u ∈ S := fun h' ↦ ha (h' a (by simp))
      have hex : ∃ u ∈ s(a, b), u ∈ S := ⟨b, by simp, hb⟩
      rw [hset, Finset.card_singleton]; simp only [hna, hex, ↓reduceIte]
    · have hset : (S.filter fun v : V ↦ v ∈ s(a, b)) = ∅ := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl) <;> contradiction
      have hna : ¬∀ u ∈ s(a, b), u ∈ S := fun h' ↦ ha (h' a (by simp))
      have hne : ¬∃ u ∈ s(a, b), u ∈ S := by
        rintro ⟨u, hu, huS⟩; rcases Sym2.mem_iff.mp hu with rfl | rfl <;> contradiction
      rw [hset, Finset.card_empty]; simp only [hna, hne, ↓reduceIte]

/-- Weighted cut-handshaking identity on a vertex subset `S`. -/
theorem sum_multigraphIncEdges_over_finset {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (S : Finset V) (x : E → ℝ) :
    ∑ v ∈ S, ∑ e ∈ multigraphIncEdges ends v, x e =
      2 * ∑ e ∈ multigraphInnerEdges ends S, x e + ∑ e ∈ multigraphCutEdges ends S, x e := by
  have h1 : ∑ v ∈ S, ∑ e ∈ multigraphIncEdges ends v, x e =
      ∑ e : E, ((S.filter fun v ↦ v ∈ ends e).card : ℝ) * x e := by
    simp only [multigraphIncEdges, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.mul_sum]; simp only [multigraphInnerEdges, multigraphCutEdges, Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sym2_filter_inter_card (hloop e) S]
  by_cases hall : ∀ u ∈ ends e, u ∈ S
  · simp only [eq_true hall, ↓reduceIte, not_true_eq_false, and_false, add_zero, Nat.cast_ofNat]
  · by_cases hex : ∃ u ∈ ends e, u ∈ S
    · simp only [hall, hex, ↓reduceIte, not_false_eq_true, and_self, Nat.cast_one, one_mul,
        zero_add]
    · simp only [hall, hex, ↓reduceIte, false_and, Nat.cast_zero, zero_mul, add_zero]

/-- Weighted handshaking identity over all vertices of a loopless multigraph. -/
theorem sum_multigraphIncEdges_univ {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (x : E → ℝ) :
    ∑ v : V, ∑ e ∈ multigraphIncEdges ends v, x e = 2 * ∑ e : E, x e := by
  have h := sum_multigraphIncEdges_over_finset hloop Finset.univ x
  have h1 : multigraphInnerEdges ends Finset.univ = Finset.univ := by ext e; simp
  have h2 : multigraphCutEdges ends Finset.univ = ∅ := by ext e; simp
  rw [h1, h2, Finset.sum_empty, add_zero] at h; exact h

/-- Every matching indicator vector of a loopless multigraph lies in
`multigraphMatchingPolytope`. -/
theorem multigraphMatchingIndicator_mem_polytope [DecidableEq E] {ends : E → Sym2 V}
    (hloop : ∀ e, ¬(ends e).IsDiag) {M : Finset E} (hM : IsMultigraphMatching ends M) :
    multigraphMatchingIndicator M ∈ multigraphMatchingPolytope ends := by
  refine ⟨fun e ↦ by simp only [multigraphMatchingIndicator_apply]; split_ifs <;> norm_num,
    fun v ↦ ?_, fun S hS ↦ ?_⟩
  · rw [multigraphIncEdges, sum_indicator_filter]; exact_mod_cast hM v
  · rw [multigraphInnerEdges, sum_indicator_filter]
    have hsum := sum_multigraphIncEdges_over_finset hloop S (multigraphMatchingIndicator M)
    have hle : ∑ v ∈ S, ∑ e ∈ multigraphIncEdges ends v, multigraphMatchingIndicator M e ≤
        (S.card : ℝ) := by
      calc ∑ v ∈ S, ∑ e ∈ multigraphIncEdges ends v, multigraphMatchingIndicator M e
          ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
            rw [multigraphIncEdges, sum_indicator_filter]; exact_mod_cast hM v
        _ = (S.card : ℝ) := by simp
    have hcut_nn : 0 ≤ ∑ e ∈ multigraphCutEdges ends S, multigraphMatchingIndicator M e :=
      Finset.sum_nonneg fun e _ ↦ by
        simp only [multigraphMatchingIndicator_apply]; split_ifs <;> norm_num
    rw [multigraphInnerEdges, sum_indicator_filter] at hsum
    have h2 : 2 * (M.filter fun e ↦ ∀ u ∈ ends e, u ∈ S).card ≤ S.card := by
      exact_mod_cast (show 2 * ((M.filter fun e ↦ ∀ u ∈ ends e, u ∈ S).card : ℝ) ≤ (S.card : ℝ)
        by linarith)
    obtain ⟨k, hk⟩ := hS; have hdiv : (S.card - 1) / 2 = k := by omega
    rw [hdiv]; exact_mod_cast (show (M.filter fun e ↦ ∀ u ∈ ends e, u ∈ S).card ≤ k by omega)

/-- `multigraphMatchingPolytope ends` is convex. -/
theorem convex_multigraphMatchingPolytope (ends : E → Sym2 V) :
    Convex ℝ (multigraphMatchingPolytope ends) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ by simp; nlinarith [hx.1 e, hy.1 e], fun v ↦ ?_, fun S hS ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2.1 v, hy.2.1 v]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2.2 S hS, hy.2.2 S hS]

/-- Every coordinate of a point in `multigraphMatchingPolytope ends` is at most $1$. -/
theorem le_one_of_mem_multigraphMatchingPolytope {ends : E → Sym2 V} {x : E → ℝ}
    (hx : x ∈ multigraphMatchingPolytope ends) (e : E) : x e ≤ 1 := by
  obtain ⟨v, hv⟩ : ∃ v : V, v ∈ ends e := by
    cases h : ends e with | mk a _ => exact ⟨a, by simp⟩
  exact le_trans (Finset.single_le_sum (fun f _ ↦ hx.1 f)
    (mem_multigraphIncEdges_iff.mpr hv)) (hx.2.1 v)

/-- `multigraphMatchingPolytope ends` is compact in `E → ℝ`. -/
theorem isCompact_multigraphMatchingPolytope (ends : E → Sym2 V) :
    IsCompact (multigraphMatchingPolytope ends) := by
  have hcont : ∀ s : Finset E, Continuous (fun x : E → ℝ ↦ ∑ e ∈ s, x e) := fun s ↦ by
    classical
    refine Finset.induction_on s continuous_const fun a t ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]; exact (continuous_apply a).add ih
  have hclosed : IsClosed (multigraphMatchingPolytope ends) := by
    have heq : multigraphMatchingPolytope ends =
        (⋂ e : E, {x : E → ℝ | 0 ≤ x e}) ∩
        ((⋂ v : V, {x : E → ℝ | ∑ e ∈ multigraphIncEdges ends v, x e ≤ 1}) ∩
        (⋂ S : Finset V, ⋂ (_ : Odd S.card),
          {x : E → ℝ |
            ∑ e ∈ multigraphInnerEdges ends S, x e ≤ (((S.card - 1) / 2 : ℕ) : ℝ)})) := by
      ext x; simp [multigraphMatchingPolytope]
    rw [heq]
    exact (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter
      ((isClosed_iInter fun v ↦ isClosed_le (hcont _) continuous_const).inter
      (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_le (hcont _) continuous_const))
  refine (isCompact_closedBall (0 : E → ℝ) 1).of_isClosed_subset hclosed fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro e; rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hx.1 e)]
  exact le_one_of_mem_multigraphMatchingPolytope hx e

/-- At any extreme point `x` of `multigraphMatchingPolytope ends`, the tight constraint
functionals have trivial common kernel. -/
theorem extremePoint_multigraphMatchingPolytope_kernel_trivial {ends : E → Sym2 V} {x : E → ℝ}
    (hx : x ∈ (multigraphMatchingPolytope ends).extremePoints ℝ) (w : E → ℝ)
    (h1 : ∀ e, x e = 0 → w e = 0)
    (h2 : ∀ v, ∑ e ∈ multigraphIncEdges ends v, x e = 1 → ∑ e ∈ multigraphIncEdges ends v, w e = 0)
    (h3 : ∀ S, Odd S.card →
      ∑ e ∈ multigraphInnerEdges ends S, x e = (((S.card - 1) / 2 : ℕ) : ℝ) →
      ∑ e ∈ multigraphInnerEdges ends S, w e = 0) : w = 0 := by
  let ι := E ⊕ V ⊕ {S : Finset V // Odd S.card}
  let f : ι → Module.Dual ℝ (E → ℝ) := fun j ↦ match j with
    | Sum.inl e => LinearMap.proj e
    | Sum.inr (Sum.inl v) =>
      { toFun := fun y ↦ -∑ e ∈ multigraphIncEdges ends v, y e
        map_add' := fun y z ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun r y ↦ by simp [← Finset.mul_sum] }
    | Sum.inr (Sum.inr S) =>
      { toFun := fun y ↦ -∑ e ∈ multigraphInnerEdges ends S.val, y e
        map_add' := fun y z ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun r y ↦ by simp [← Finset.mul_sum] }
  let c : ι → ℝ := fun j ↦ match j with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr S) => -(((S.val.card - 1) / 2 : ℕ) : ℝ)
  have hP : multigraphMatchingPolytope ends = TauCeti.polyhedron f c := by
    ext y; rw [TauCeti.mem_polyhedron]
    refine ⟨fun ⟨ha, hb, hc⟩ j ↦ ?_, fun h ↦ ⟨fun e ↦ h (Sum.inl e), fun v ↦ ?_, fun S hS ↦ ?_⟩⟩
    · rcases j with e | v | ⟨S, hS⟩
      · exact ha e
      · exact neg_le_neg (hb v)
      · exact neg_le_neg (hc S hS)
    · have hv : -1 ≤ -∑ e ∈ multigraphIncEdges ends v, y e := h (Sum.inr (Sum.inl v)); linarith
    · have hSv : -(((S.card - 1) / 2 : ℕ) : ℝ) ≤ -∑ e ∈ multigraphInnerEdges ends S, y e :=
        h (Sum.inr (Sum.inr ⟨S, hS⟩))
      linarith
  rw [hP, TauCeti.mem_extremePoints_polyhedron_iff] at hx
  refine hx.2 w fun j hj ↦ ?_
  rw [TauCeti.mem_activeSet] at hj
  rcases j with e | v | ⟨S, hS⟩
  · exact h1 e hj
  · change -∑ e ∈ multigraphIncEdges ends v, x e = -1 at hj
    change -∑ e ∈ multigraphIncEdges ends v, w e = 0
    rw [neg_eq_zero]; exact h2 v (by linarith)
  · change -∑ e ∈ multigraphInnerEdges ends S, x e = -(((S.card - 1) / 2 : ℕ) : ℝ) at hj
    change -∑ e ∈ multigraphInnerEdges ends S, w e = 0
    rw [neg_eq_zero]; exact h3 S hS (by linarith)

/-! ### Tree Bipartition and Even $2$-Regular Kernel Lemmas -/

omit [DecidableEq V] in
/-- A connected finite loopless multigraph has at least $|V| - 1$ edges. -/
theorem card_sub_one_le_edges_of_connected {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (hconn : (multigraphSimpleGraph ends hloop).Connected) :
    Fintype.card V - 1 ≤ Fintype.card E := by
  classical
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard := hT.card_edgeFinset
  have hle : T.edgeFinset.card ≤ Fintype.card E := by
    have hinj : ∀ e : T.edgeFinset, ∃ f : E, ends f = e.val := fun ⟨e, he⟩ ↦ by
      cases e with | mk u v => exact hTG (SimpleGraph.mem_edgeFinset.mp he)
    let φ : T.edgeFinset → E := fun e ↦ (hinj e).choose
    have hφ : Function.Injective φ := fun e₁ e₂ hEq ↦ Subtype.ext <|
      (hinj e₁).choose_spec.symm.trans (congrArg ends hEq |>.trans (hinj e₂).choose_spec)
    have hcard := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_coe] at hcard; exact hcard
  omega

omit [DecidableEq V] in
/-- Every connected finite loopless multigraph with $|E| = |V| - 1$ is $2$-colorable. -/
theorem exists_bipartition_of_tree {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (hconn : (multigraphSimpleGraph ends hloop).Connected)
    (hE : Fintype.card E = Fintype.card V - 1) :
    ∃ col : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → col u ≠ col v := by
  classical
  let H := multigraphSimpleGraph ends hloop
  obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
  have hTcard := hT.card_edgeFinset
  have hGcard_le : H.edgeFinset.card ≤ Fintype.card E := by
    have hex : ∀ e : H.edgeFinset, ∃ f : E, ends f = e.val := fun ⟨e, he⟩ ↦ by
      cases e with | mk u v => exact SimpleGraph.mem_edgeFinset.mp he
    let φ : H.edgeFinset → E := fun e ↦ (hex e).choose
    have hφ : Function.Injective φ := fun e₁ e₂ hEq ↦ Subtype.ext <|
      (hex e₁).choose_spec.symm.trans (congrArg ends hEq |>.trans (hex e₂).choose_spec)
    have hcard := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_coe] at hcard; exact hcard
  have hTeqH : T = H := by
    have hEqFin : T.edgeFinset = H.edgeFinset :=
      Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hTG) (by omega)
    ext u v
    simpa [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp hEqFin s(u, v)
  have hHtree : H.IsTree := hTeqH ▸ hT
  obtain ⟨v₀⟩ := hconn.nonempty
  have huniq : ∀ v : V, ∃! p : H.Walk v₀ v, p.IsPath :=
    (SimpleGraph.isTree_iff_existsUnique_path.mp hHtree).2 v₀
  let col : V → Bool := fun v ↦ decide (Odd (huniq v).exists.choose.length)
  refine ⟨col, fun e u v he ↦ ?_⟩
  have huv : H.Adj u v := ⟨e, he⟩
  set pu := (huniq u).exists.choose
  set pv := (huniq v).exists.choose
  have hpu : pu.IsPath := (huniq u).exists.choose_spec
  have hpv : pv.IsPath := (huniq v).exists.choose_spec
  by_cases hv : v ∈ pu.support
  · have hsub_eq : pu.takeUntil v hv = pv := (huniq v).unique (hpu.takeUntil hv) hpv
    have h1_path : (SimpleGraph.Walk.cons huv.symm .nil).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [huv.ne']
    have h1 : pu.dropUntil v hv = SimpleGraph.Walk.cons huv.symm .nil :=
      ((SimpleGraph.isTree_iff_existsUnique_path.mp hHtree).2 v u).unique
        (hpu.dropUntil hv) h1_path
    have hlen : pu.length = pv.length + 1 := by
      have hsp := SimpleGraph.Walk.take_spec pu hv
      have := congrArg SimpleGraph.Walk.length hsp
      rw [SimpleGraph.Walk.length_append, hsub_eq, h1] at this
      simpa using this.symm
    dsimp [col]; rw [hlen]; cases h : decide (Odd pv.length) <;> simp_all [Nat.odd_add_one]
  · have heq : pu.concat huv = pv := (huniq v).unique (hpu.concat hv huv) hpv
    have hlen : pv.length = pu.length + 1 := by rw [← heq, SimpleGraph.Walk.length_concat]
    dsimp [col]; rw [hlen]; cases h : decide (Odd pu.length) <;> simp_all [Nat.odd_add_one]

/-- Every connected $2$-regular finite loopless multigraph on an even number of vertices admits
a nonzero edge weighting with zero sum at every vertex. -/
theorem exists_nonzero_kernel_of_two_regular_even {ends : E → Sym2 V}
    (hloop : ∀ e, ¬(ends e).IsDiag)
    (hconn : (multigraphSimpleGraph ends hloop).Connected)
    (hreg : ∀ v : V, (multigraphIncEdges ends v).card = 2)
    (heven : Even (Fintype.card V)) :
    ∃ w : E → ℝ, w ≠ 0 ∧ ∀ v : V, ∑ e ∈ multigraphIncEdges ends v, w e = 0 := by
  classical
  let Dart := {p : V × E // p.1 ∈ ends p.2}
  have otherVert : ∀ (v : V) (e : E), v ∈ ends e → {u : V // ends e = s(v, u) ∧ u ≠ v} :=
    fun v e hv ↦ by
      have hex : ∃ u : V, ends e = s(v, u) ∧ u ≠ v := by
        cases h : ends e with
        | mk a b =>
          have hab : a ≠ b := by have := hloop e; rw [h] at this; simpa using this
          rw [h, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · exact ⟨b, rfl, hab.symm⟩
          · exact ⟨a, Sym2.eq_swap, hab⟩
      exact ⟨hex.choose, hex.choose_spec⟩
  have otherEdge : ∀ (v : V) (e : E), v ∈ ends e →
      {e' : E // e' ∈ multigraphIncEdges ends v ∧ e' ≠ e} := fun v e hv ↦ by
    have hex : ∃ e' : E, e' ∈ multigraphIncEdges ends v ∧ e' ≠ e := by
      have he_mem : e ∈ multigraphIncEdges ends v := mem_multigraphIncEdges_iff.mpr hv
      obtain ⟨e', he'⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem he_mem, hreg v]; omega)
      exact ⟨e', (Finset.mem_erase.mp he').2, (Finset.mem_erase.mp he').1⟩
    exact ⟨hex.choose, hex.choose_spec⟩
  have incEdges_pair : ∀ (v : V) (e₁ e₂ : E),
      e₁ ∈ multigraphIncEdges ends v → e₂ ∈ multigraphIncEdges ends v → e₁ ≠ e₂ →
      multigraphIncEdges ends v = {e₁, e₂} := fun v e₁ e₂ h1 h2 hne ↦
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h1 (Finset.singleton_subset_iff.mpr h2))
      (by rw [Finset.card_pair hne, hreg v])).symm
  let step : Dart → Dart := fun d ↦
    let u := otherVert d.val.1 d.val.2 d.property
    let hu_mem : u.val ∈ ends d.val.2 := by obtain ⟨u, hu1, _⟩ := u; dsimp only; rw [hu1]; simp
    let e' := otherEdge u.val d.val.2 hu_mem
    ⟨(u.val, e'.val), mem_multigraphIncEdges_iff.mp e'.property.1⟩
  have hstep_ends : ∀ d : Dart, ends d.val.2 = s(d.val.1, (step d).val.1) := fun d ↦
    (otherVert d.val.1 d.val.2 d.property).property.1
  have hstep_edge_ne : ∀ d : Dart, (step d).val.2 ≠ d.val.2 := fun d ↦
    (otherEdge _ d.val.2 _).property.2
  have hstep_inj : Function.Injective step := by
    intro d₁ d₂ hEq
    have hu_eq : (step d₁).val.1 = (step d₂).val.1 := congrArg (fun d : Dart ↦ d.val.1) hEq
    have he'_eq : (step d₁).val.2 = (step d₂).val.2 := congrArg (fun d : Dart ↦ d.val.2) hEq
    let u := (step d₁).val.1
    have h1_inc : d₁.val.2 ∈ multigraphIncEdges ends u := mem_multigraphIncEdges_iff.mpr
      (by dsimp [u]; rw [hstep_ends d₁]; simp)
    have h2_inc : d₂.val.2 ∈ multigraphIncEdges ends u := mem_multigraphIncEdges_iff.mpr
      (by dsimp [u]; rw [hu_eq, hstep_ends d₂]; simp)
    have h1_ne : d₁.val.2 ≠ (step d₁).val.2 := (hstep_edge_ne d₁).symm
    have h2_ne : d₂.val.2 ≠ (step d₁).val.2 := he'_eq ▸ (hstep_edge_ne d₂).symm
    have he_eq : d₁.val.2 = d₂.val.2 := by
      have hpair := incEdges_pair u (step d₁).val.2 d₁.val.2
        (mem_multigraphIncEdges_iff.mpr (step d₁).property) h1_inc h1_ne.symm
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at h2_inc
      exact (h2_inc.resolve_left h2_ne).symm
    have hv_eq : d₁.val.1 = d₂.val.1 := by
      have h1 := hstep_ends d₁; have h2 := hstep_ends d₂
      rw [← hu_eq, ← he_eq] at h2
      have h3 := h1.symm.trans h2; rw [Sym2.eq_iff] at h3
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hloop d₁.val.2 (by rw [h1, h]; simp)).elim
    exact Subtype.ext (Prod.ext hv_eq he_eq)
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : E, v₀ ∈ ends e₀ := by
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hreg v₀]; omega)
    exact ⟨e₀, mem_multigraphIncEdges_iff.mp he₀⟩
  let d₀ : Dart := ⟨(v₀, e₀), he₀⟩
  let seq : ℕ → Dart := fun k ↦ step^[k] d₀
  have hseq_succ : ∀ k, seq (k + 1) = step (seq k) := fun k ↦ Function.iterate_succ_apply' step k d₀
  have hstep_adj : ∀ k, ends (seq k).val.2 = s((seq k).val.1, (seq (k + 1)).val.1) := fun k ↦ by
    rw [hseq_succ]; exact hstep_ends (seq k)
  have hstep_ne : ∀ k, (seq (k + 1)).val.2 ≠ (seq k).val.2 := fun k ↦ by
    rw [hseq_succ]; exact hstep_edge_ne (seq k)
  have : Fintype Dart := Subtype.fintype _
  have hper : ∃ p : ℕ, 0 < p ∧ seq p = d₀ := by
    obtain ⟨i, j, hlt, hEq⟩ : ∃ i j : ℕ, i < j ∧ seq i = seq j := by
      by_contra hno; push Not at hno
      have hinj : Function.Injective seq := fun a b hab ↦ by
        rcases lt_trichotomy a b with h | h | h
        · exact (hno a b h hab).elim
        · exact h
        · exact (hno b a h hab.symm).elim
      exact absurd (Finite.of_injective seq hinj) (not_finite_iff_infinite.mpr inferInstance)
    refine ⟨j - i, by omega, hstep_inj.iterate i ?_⟩
    change step^[i] (step^[j - i] d₀) = step^[i] d₀
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact hEq.symm
  let p := Nat.find hper
  have hp_pos : 0 < p := (Nat.find_spec hper).1
  have hp_eq : seq p = d₀ := (Nat.find_spec hper).2
  have hp_min : ∀ k, 0 < k → k < p → seq k ≠ d₀ := fun k hk1 hk2 h ↦
    Nat.find_min hper hk2 ⟨hk1, h⟩
  have hseq_add_p : ∀ k, seq (k + p) = seq k := fun k ↦ by
    change step^[k + p] d₀ = step^[k] d₀
    rw [Function.iterate_add_apply]; exact congrArg (step^[k]) hp_eq
  let orbitV : Set V := {v : V | ∃ k, (seq k).val.1 = v}
  have horbit_closed : ∀ u v : V, u ∈ orbitV →
      (multigraphSimpleGraph ends hloop).Adj u v → v ∈ orbitV := by
    rintro u v ⟨k, rfl⟩ ⟨e, he⟩
    let kprev := if k = 0 then p - 1 else k - 1
    have hprev_succ : seq (kprev + 1) = seq k := by
      dsimp [kprev]; split_ifs with hk
      · rw [Nat.sub_add_cancel hp_pos, hk, hp_eq]; rfl
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
    have hpair := incEdges_pair (seq k).val.1 (seq k).val.2 (seq kprev).val.2
      (mem_multigraphIncEdges_iff.mpr (seq k).property)
      (mem_multigraphIncEdges_iff.mpr ((hprev_succ ▸ hstep_adj kprev).symm ▸ Sym2.mem_mk_right _ _))
      (hprev_succ ▸ hstep_ne kprev)
    have he_inc : e ∈ multigraphIncEdges ends (seq k).val.1 :=
      mem_multigraphIncEdges_iff.mpr (by rw [he]; simp)
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at he_inc
    rcases he_inc with rfl | rfl
    · have h1 := hstep_adj k; have hpair' := he.symm.trans h1; rw [Sym2.eq_iff] at hpair'
      rcases hpair' with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨k + 1, h.symm⟩
      · exact (hloop (seq k).val.2 (by rw [h1, h]; simp)).elim
    · have h1 := hstep_adj kprev; rw [hprev_succ] at h1
      have hpair' := he.symm.trans h1; rw [Sym2.eq_iff] at hpair'
      rcases hpair' with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hloop (seq kprev).val.2 (by rw [h1, h]; simp)).elim
      · exact ⟨kprev, h.symm⟩
  have horbit_all : ∀ v : V, v ∈ orbitV := fun v ↦ by
    obtain ⟨w⟩ := hconn v₀ v
    have hreach : ∀ {a b : V} (q : (multigraphSimpleGraph ends hloop).Walk a b),
        a ∈ orbitV → b ∈ orbitV := fun q ↦ by
      induction q with
      | nil => exact id
      | cons hab _ ihq => intro ha; exact ihq (horbit_closed _ _ ha hab)
    exact hreach w ⟨0, rfl⟩
  have hno_rev : ∀ j : ℕ, (seq j).val.2 ≠ (seq (j + 1)).val.2 := fun j ↦ (hstep_ne j).symm
  have hv_inj : ∀ i j : ℕ, i < j → j < p → (seq i).val.1 ≠ (seq j).val.1 := by
    intro i j hij hjp hveq
    let iprev := if i = 0 then p - 1 else i - 1
    have hiprev_succ : seq (iprev + 1) = seq i := by
      dsimp [iprev]; split_ifs with hi
      · rw [Nat.sub_add_cancel hp_pos, hi, hp_eq]; rfl
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
    have hpair := incEdges_pair (seq i).val.1 (seq i).val.2 (seq iprev).val.2
      (mem_multigraphIncEdges_iff.mpr (seq i).property)
      (mem_multigraphIncEdges_iff.mpr
        ((hiprev_succ ▸ hstep_adj iprev).symm ▸ Sym2.mem_mk_right _ _))
      (hiprev_succ ▸ hstep_ne iprev)
    have hj_inc : (seq j).val.2 ∈ multigraphIncEdges ends (seq i).val.1 :=
      mem_multigraphIncEdges_iff.mpr (hveq ▸ (seq j).property)
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hj_inc
    rcases hj_inc with he_eq | he_rev
    · have hd_eq : seq j = seq i := Subtype.ext (Prod.ext hveq.symm he_eq)
      have hpow : step^[i] (seq (j - i)) = step^[i] d₀ := by
        change step^[i] (step^[j - i] d₀) = step^[i] d₀
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hij)]; exact hd_eq
      exact hp_min (j - i) (by omega) (by omega) (hstep_inj.iterate i hpow)
    · have hrev_imp : ∀ d a b : ℕ, b = a + d →
          (seq b).val.2 = (seq a).val.2 ∧ (seq b).val.1 = (seq (a + 1)).val.1 → False := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ihd =>
          intro a b hba ⟨heq_e, heq_v⟩
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · rw [Nat.add_zero] at hba; subst hba
            exact hloop (seq b).val.2 (by rw [hstep_adj b, ← heq_v]; simp)
          · by_cases hd1 : d = 1
            · subst hd1; subst hba; exact hno_rev a heq_e.symm
            · have hb1 : b = (b - 1) + 1 := by omega
              have h_eb : (seq (b - 1)).val.2 ∈ multigraphIncEdges ends (seq (a + 1)).val.1 :=
                mem_multigraphIncEdges_iff.mpr (by
                  have := hstep_adj (b - 1); rw [← hb1, heq_v] at this; rw [this]; simp)
              have hpair' := incEdges_pair (seq (a + 1)).val.1 (seq a).val.2 (seq (a + 1)).val.2
                (mem_multigraphIncEdges_iff.mpr (by rw [hstep_adj a]; simp))
                (mem_multigraphIncEdges_iff.mpr (seq (a + 1)).property) (hno_rev a)
              rw [hpair', Finset.mem_insert, Finset.mem_singleton] at h_eb
              have h_ne_eb : (seq (b - 1)).val.2 ≠ (seq a).val.2 := by
                rw [← heq_e]; have := hstep_ne (b - 1); rw [← hb1] at this; exact this.symm
              have he_next : (seq (b - 1)).val.2 = (seq (a + 1)).val.2 := h_eb.resolve_left h_ne_eb
              have hv_next : (seq (b - 1)).val.1 = (seq (a + 2)).val.1 := by
                have h1 := hstep_adj (b - 1); rw [← hb1, heq_v, he_next] at h1
                have h2 := hstep_adj (a + 1)
                have h3 := h1.symm.trans h2; rw [Sym2.eq_iff] at h3
                rcases h3 with ⟨h, _⟩ | ⟨h, _⟩
                · exact (hloop (seq (a + 1)).val.2 (by rw [h1, h]; simp)).elim
                · exact h
              exact ihd (d - 2) (by omega) (a + 1) (b - 1) (by omega) ⟨he_next, hv_next⟩
      by_cases hi0 : i = 0
      · subst hi0; have hiprev_eq : iprev = p - 1 := by simp [iprev]
        rw [hiprev_eq] at he_rev
        refine hrev_imp (j + 1) (p - 1) (j + p) (by omega) ⟨by rw [hseq_add_p]; exact he_rev, ?_⟩
        rw [hseq_add_p, Nat.sub_add_cancel hp_pos, hp_eq]; exact hveq.symm
      · have hiprev_eq : iprev = i - 1 := by simp [iprev, hi0]
        rw [hiprev_eq] at he_rev
        refine hrev_imp (j - (i - 1)) (i - 1) j (by omega) ⟨he_rev, ?_⟩
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]; exact hveq.symm
  have hbijV : Function.Bijective (fun k : Fin p ↦ (seq k.val).val.1) := by
    refine ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩
    · rcases lt_trichotomy a.val b.val with h | h | h
      · exact (hv_inj a.val b.val h b.isLt hab).elim
      · exact Fin.ext h
      · exact (hv_inj b.val a.val h a.isLt hab.symm).elim
    · obtain ⟨k, rfl⟩ := horbit_all v
      have hseq_mod : ∀ m, seq (m % p) = seq m := fun m ↦ by
        have hq : ∀ q, seq (m % p + q * p) = seq (m % p) := fun q ↦ by
          induction q with
          | zero => simp
          | succ q ihq => rw [Nat.succ_mul, ← Nat.add_assoc, hseq_add_p]; exact ihq
        conv_rhs => rw [← Nat.mod_add_div m p, mul_comm]
        exact (hq (m / p)).symm
      exact ⟨⟨k % p, Nat.mod_lt k hp_pos⟩, congrArg (fun d : Dart ↦ d.val.1) (hseq_mod k)⟩
  have hp_card : p = Fintype.card V := by
    have := Fintype.card_of_bijective hbijV; rw [Fintype.card_fin] at this; exact this
  have hp_even : Even p := hp_card ▸ heven
  have he_inj : ∀ i j : ℕ, i < j → j < p → (seq i).val.2 ≠ (seq j).val.2 := by
    intro i j hij hjp he_eq
    have hpair := (he_eq ▸ hstep_adj i).symm.trans (hstep_adj j); rw [Sym2.eq_iff] at hpair
    rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hv_inj i j hij hjp h1
    · by_cases hjp1 : j + 1 < p
      · exact hv_inj i (j + 1) (by omega) hjp1 h1
      · have hj_last : j = p - 1 := by omega
        have hj1_eq : seq (j + 1) = d₀ := by rw [hj_last, Nat.sub_add_cancel hp_pos, hp_eq]
        rw [hj1_eq] at h1
        have hi0 : i = 0 := by
          by_contra hne; exact hv_inj 0 i (Nat.pos_of_ne_zero hne) (by omega) h1.symm
        subst hi0
        have := hstep_ne (p - 1); rw [Nat.sub_add_cancel hp_pos, hp_eq] at this
        exact this (hj_last ▸ he_eq)
  let w : E → ℝ := fun e ↦
    if h : ∃ k : Fin p, (seq k.val).val.2 = e then (-1 : ℝ) ^ h.choose.val else 0
  have hw_eval : ∀ k : Fin p, w (seq k.val).val.2 = (-1 : ℝ) ^ k.val := fun k ↦ by
    have hex : ∃ m : Fin p, (seq m.val).val.2 = (seq k.val).val.2 := ⟨k, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    have hmk : hex.choose = k := by
      rcases lt_trichotomy hex.choose.val k.val with h | h | h
      · exact (he_inj hex.choose.val k.val h k.isLt hex.choose_spec).elim
      · exact Fin.ext h
      · exact (he_inj k.val hex.choose.val h hex.choose.isLt hex.choose_spec.symm).elim
    rw [hmk]
  refine ⟨w, fun hw0 ↦ by
      have := congrFun hw0 (seq 0).val.2; rw [hw_eval ⟨0, hp_pos⟩] at this; norm_num at this,
    fun v ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hbijV.2 v
  let kprev : Fin p := ⟨if k.val = 0 then p - 1 else k.val - 1, by split_ifs <;> omega⟩
  have hprev_succ : seq (kprev.val + 1) = seq k.val := by
    dsimp [kprev]; split_ifs with hk
    · rw [Nat.sub_add_cancel hp_pos, hk, hp_eq]; rfl
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  have hne : (seq kprev.val).val.2 ≠ (seq k.val).val.2 := (hprev_succ ▸ hstep_ne kprev.val).symm
  rw [incEdges_pair _ _ _ (mem_multigraphIncEdges_iff.mpr (seq k.val).property)
      (mem_multigraphIncEdges_iff.mpr
        ((hprev_succ ▸ hstep_adj kprev.val).symm ▸ Sym2.mem_mk_right _ _))
      hne.symm,
    Finset.sum_pair hne.symm, hw_eval k, hw_eval kprev]
  dsimp [kprev]
  split_ifs with hk
  · rw [hk, pow_zero]
    obtain ⟨m, hm⟩ := hp_even
    have hodd : Odd (p - 1) := ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow]; ring
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hr, Nat.succ_sub_one, pow_succ]; ring

end BasicProperties

/-! ### Induced Subgraphs, Odd-Set Contraction, and Schrijver Gluing -/

section ContractionAndGluing

variable {V E : Type u} [Fintype V] [Fintype E] [DecidableEq V]

private lemma sum_subtype_map {α : Type*} {p : α → Prop} (s : Finset {a : α // p a}) (x : α → ℝ) :
    ∑ e ∈ s, x e.val = ∑ e ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, x e := by
  rw [Finset.sum_map]; rfl

/-- Induced multigraph endpoint map on `{v : V // P v}` and `{e : E // ∀ u ∈ ends e, P u}`. -/
noncomputable def inducedEnds (ends : E → Sym2 V) (P : V → Prop) :
    {e : E // ∀ u ∈ ends e, P u} → Sym2 {v : V // P v} := fun e ↦
  have h : ∃ a b : {v : V // P v}, ends e.val = s(a.val, b.val) := by
    cases he : ends e.val with
    | mk a b =>
      exact ⟨⟨a, e.property a (by rw [he]; simp)⟩, ⟨b, e.property b (by rw [he]; simp)⟩, rfl⟩
  s(h.choose, h.choose_spec.choose)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private lemma inducedEnds_spec (ends : E → Sym2 V) (P : V → Prop)
    (e : {e : E // ∀ u ∈ ends e, P u}) :
    ∃ a b : {v : V // P v}, inducedEnds ends P e = s(a, b) ∧ ends e.val = s(a.val, b.val) := by
  have h : ∃ a b : {v : V // P v}, ends e.val = s(a.val, b.val) := by
    cases he : ends e.val with
    | mk a b =>
      exact ⟨⟨a, e.property a (by rw [he]; simp)⟩, ⟨b, e.property b (by rw [he]; simp)⟩, rfl⟩
  exact ⟨h.choose, h.choose_spec.choose, rfl, h.choose_spec.choose_spec⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Induced multigraph of a loopless multigraph is loopless. -/
theorem inducedEnds_loopless {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (P : V → Prop) (e : {e : E // ∀ u ∈ ends e, P u}) :
    ¬(inducedEnds ends P e).IsDiag := fun hdiag ↦ by
  obtain ⟨a, b, hind, hends⟩ := inducedEnds_spec ends P e
  rw [hind, Sym2.mk_isDiag_iff] at hdiag
  exact hloop e.val (by rw [hends, hdiag]; simp)

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Incidence membership in `inducedEnds`. -/
@[simp]
theorem mem_inducedEnds_iff (ends : E → Sym2 V) (P : V → Prop)
    (e : {e : E // ∀ u ∈ ends e, P u}) (v : {v : V // P v}) :
    v ∈ inducedEnds ends P e ↔ v.val ∈ ends e.val := by
  obtain ⟨a, b, hind, hends⟩ := inducedEnds_spec ends P e
  rw [hind, hends, Sym2.mem_iff, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff]

/-- Restriction of a matching-polytope point to an induced sub-multigraph stays in its polytope. -/
theorem restrict_mem_induced_multigraphMatchingPolytope {ends : E → Sym2 V}
    (P : V → Prop) [DecidablePred P] {x : E → ℝ} (hx : x ∈ multigraphMatchingPolytope ends) :
    (fun e : {e : E // ∀ u ∈ ends e, P u} ↦ x e.val) ∈
      multigraphMatchingPolytope (inducedEnds ends P) := by
  refine ⟨fun e ↦ hx.1 e.val, fun v ↦ ?_, fun S hS ↦ ?_⟩
  · have hinj : (multigraphIncEdges (inducedEnds ends P) v).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multigraphIncEdges ends v.val := by
      intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      exact mem_multigraphIncEdges_iff.mpr ((mem_inducedEnds_iff ends P e' v).mp
        (mem_multigraphIncEdges_iff.mp he'))
    rw [sum_subtype_map]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx.1 e).trans (hx.2.1 v.val)
  · let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hinj : (multigraphInnerEdges (inducedEnds ends P) S).map
        ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multigraphInnerEdges ends S' := by
      intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      refine mem_multigraphInnerEdges_iff.mpr fun u hu ↦ Finset.mem_map.mpr
        ⟨⟨u, e'.property u hu⟩, (mem_multigraphInnerEdges_iff.mp he') _
          ((mem_inducedEnds_iff ends P e' _).mpr hu), rfl⟩
    calc ∑ e ∈ multigraphInnerEdges (inducedEnds ends P) S, x e.val
        = ∑ e ∈ (multigraphInnerEdges (inducedEnds ends P) S).map
            ⟨Subtype.val, Subtype.val_injective⟩, x e := sum_subtype_map _ x
      _ ≤ ∑ e ∈ multigraphInnerEdges ends S', x e :=
          Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx.1 e
      _ ≤ (((S'.card - 1) / 2 : ℕ) : ℝ) := hx.2.2 S' (by rw [Finset.card_map]; exact hS)
      _ = (((S.card - 1) / 2 : ℕ) : ℝ) := by rw [Finset.card_map]

/-- Contracted multigraph endpoint map `G / S` collapsing `S` to `none`. -/
def contractEnds (ends : E → Sym2 V) (S : Finset V) :
    {e : E // ¬∀ u ∈ ends e, u ∈ S} → Sym2 (Option {v : V // v ∉ S}) := fun e ↦
  Sym2.map (fun v ↦ if hv : v ∈ S then none else some ⟨v, hv⟩) (ends e.val)

omit [Fintype V] [Fintype E] in
/-- Contracting `S` in a loopless multigraph yields a loopless multigraph. -/
theorem contractEnds_loopless {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag) (S : Finset V)
    (e : {e : E // ¬∀ u ∈ ends e, u ∈ S}) : ¬(contractEnds ends S e).IsDiag := fun hdiag ↦ by
  cases h : ends e.val with
  | mk a b =>
    have hab : a ≠ b := by have := hloop e.val; rw [h] at this; simpa using this
    rw [contractEnds, h, Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact e.property fun u hu ↦ by
        rcases Sym2.mem_iff.mp (h ▸ hu) with rfl | rfl <;> assumption
    · simp [ha, hb] at hdiag
    · simp [ha, hb] at hdiag
    · simp only [ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hdiag
      exact hab hdiag

/-- Incidence at the contracted vertex `none` equals membership in `multigraphCutEdges`. -/
@[simp]
theorem mem_contractEnds_none_iff (ends : E → Sym2 V) (S : Finset V)
    (e : {e : E // ¬∀ u ∈ ends e, u ∈ S}) :
    none ∈ contractEnds ends S e ↔ e.val ∈ multigraphCutEdges ends S := by
  simp only [contractEnds, Sym2.mem_map, mem_multigraphCutEdges_iff]
  refine ⟨fun ⟨u, hu, hpu⟩ ↦ ⟨⟨u, hu, by by_contra h; simp [h] at hpu⟩, e.property⟩,
    fun ⟨⟨u, hu, huS⟩, _⟩ ↦ ⟨u, hu, by simp [huS]⟩⟩

omit [Fintype V] [Fintype E] in
/-- Incidence at an uncontracted vertex `some v` is unchanged. -/
@[simp]
theorem mem_contractEnds_some_iff (ends : E → Sym2 V) (S : Finset V)
    (e : {e : E // ¬∀ u ∈ ends e, u ∈ S}) (v : {v : V // v ∉ S}) :
    some v ∈ contractEnds ends S e ↔ v.val ∈ ends e.val := by
  simp only [contractEnds, Sym2.mem_map]
  refine ⟨fun ⟨u, hu, hpu⟩ ↦ ?_, fun hv ↦ ⟨v.val, hv, by simp [v.property]⟩⟩
  split_ifs at hpu with huS
  cases Option.some.inj hpu; exact hu

/-- When odd set `S` is tight for `x ∈ multigraphMatchingPolytope ends`, the restriction of `x`
to `G / S` belongs to `multigraphMatchingPolytope (contractEnds ends S)`. -/
theorem restrict_mem_contract_multigraphMatchingPolytope {ends : E → Sym2 V}
    (hloop : ∀ e, ¬(ends e).IsDiag) (S : Finset V) (hS_odd : Odd S.card) {x : E → ℝ}
    (hx : x ∈ multigraphMatchingPolytope ends)
    (hS_tight : ∑ e ∈ multigraphInnerEdges ends S, x e = (((S.card - 1) / 2 : ℕ) : ℝ)) :
    (fun e : {e : E // ¬∀ u ∈ ends e, u ∈ S} ↦ x e.val) ∈
      multigraphMatchingPolytope (contractEnds ends S) := by
  classical
  refine ⟨fun e ↦ hx.1 e.val, fun v ↦ ?_, fun T hT ↦ ?_⟩
  · cases v with
    | none =>
      have hmap : (multigraphIncEdges (contractEnds ends S) none).map
          ⟨Subtype.val, Subtype.val_injective⟩ = multigraphCutEdges ends S := by
        ext e; simp only [Finset.mem_map, mem_multigraphIncEdges_iff, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨e', he', hEq⟩ ↦ hEq ▸ (mem_contractEnds_none_iff ends S e').mp he',
          fun he ↦ ⟨⟨e, (mem_multigraphCutEdges_iff.mp he).2⟩,
            (mem_contractEnds_none_iff ends S _).mpr he, rfl⟩⟩
      have hcut : ∑ e ∈ multigraphCutEdges ends S, x e ≤ 1 := by
        have hsum := sum_multigraphIncEdges_over_finset hloop S x
        have hle : ∑ u ∈ S, ∑ e ∈ multigraphIncEdges ends u, x e ≤ (S.card : ℝ) :=
          (Finset.sum_le_sum fun u _ ↦ hx.2.1 u).trans (by simp)
        obtain ⟨k, hk⟩ := hS_odd; have hdiv : (S.card - 1) / 2 = k := by omega
        rw [hS_tight, hdiv] at hsum
        have hkR : (S.card : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        linarith
      rw [sum_subtype_map, hmap]; exact hcut
    | some v =>
      have hinj : (multigraphIncEdges (contractEnds ends S) (some v)).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multigraphIncEdges ends v.val := by
        intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        exact mem_multigraphIncEdges_iff.mpr ((mem_contractEnds_some_iff ends S e' v).mp
          (mem_multigraphIncEdges_iff.mp he'))
      rw [sum_subtype_map]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx.1 e).trans (hx.2.1 v.val)
  · let liftOut : Finset (Option {v : V // v ∉ S}) → Finset V := fun U ↦
      U.biUnion fun o ↦ match o with | none => ∅ | some v => {v.val}
    have hcard_out : ∀ U : Finset (Option {v : V // v ∉ S}), none ∉ U →
        (liftOut U).card = U.card := by
      intro U hU
      have hbij : liftOut U = U.attach.image fun o ↦
          match ho : o.val with
          | none => absurd (ho ▸ o.property) hU
          | some v => v.val := by
        ext u; simp only [liftOut, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists]
        refine ⟨fun ⟨o, ho, huo⟩ ↦ ?_, fun ⟨o, ho, hu⟩ ↦ ?_⟩
        · cases o with
          | none => simp at huo
          | some v =>
            simp only [Finset.mem_singleton] at huo
            exact ⟨some v, ho, huo.symm⟩
        · cases o with
          | none => exact absurd ho hU
          | some v => exact ⟨some v, ho, by simp [← hu]⟩
      rw [hbij, Finset.card_image_of_injective, Finset.card_attach]
      intro ⟨o₁, ho₁⟩ ⟨o₂, ho₂⟩ hEq
      cases o₁ with
      | none => exact absurd ho₁ hU
      | some v₁ =>
        cases o₂ with
        | none => exact absurd ho₂ hU
        | some v₂ => exact Subtype.ext (congrArg some (Subtype.ext hEq))
    by_cases hnone : none ∈ T
    · let T_out := liftOut (T.erase none)
      have hdisj : Disjoint S T_out := Finset.disjoint_left.mpr fun u huS huT ↦ by
        obtain ⟨o, _, huo⟩ := Finset.mem_biUnion.mp huT
        cases o with
        | none => simp at huo
        | some v => simp only [Finset.mem_singleton] at huo; exact v.property (huo ▸ huS)
      let T' : Finset V := S ∪ T_out
      have hT'_card : T'.card = S.card + T.card - 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hcard_out _ (Finset.notMem_erase _ _),
          Finset.card_erase_of_mem hnone]
        have : 1 ≤ T.card := Finset.card_pos.mpr ⟨none, hnone⟩
        omega
      have hT'_odd : Odd T'.card := by
        obtain ⟨k₁, hk₁⟩ := hS_odd; obtain ⟨k₂, hk₂⟩ := hT; exact ⟨k₁ + k₂, by omega⟩
      have hmap_sub : (multigraphInnerEdges (contractEnds ends S) T).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multigraphInnerEdges ends T' := by
        intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        refine mem_multigraphInnerEdges_iff.mpr fun u hu ↦ ?_
        by_cases huS : u ∈ S
        · exact Finset.mem_union_left _ huS
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨some ⟨u, huS⟩,
            Finset.mem_erase.mpr ⟨by simp,
              (mem_multigraphInnerEdges_iff.mp he') _
                ((mem_contractEnds_some_iff ends S e' ⟨u, huS⟩).mpr hu)⟩, by simp⟩)
      have hS_sub : multigraphInnerEdges ends S ⊆ multigraphInnerEdges ends T' := fun e he ↦
        mem_multigraphInnerEdges_iff.mpr fun u hu ↦
          Finset.mem_union_left _ ((mem_multigraphInnerEdges_iff.mp he) u hu)
      have hdisj_e : Disjoint (multigraphInnerEdges ends S)
          ((multigraphInnerEdges (contractEnds ends S) T).map
            ⟨Subtype.val, Subtype.val_injective⟩) :=
        Finset.disjoint_left.mpr fun e heS heT ↦ by
          obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp heT
          exact e'.property (mem_multigraphInnerEdges_iff.mp heS)
      have hsum_le : ∑ e ∈ multigraphInnerEdges ends S, x e +
          ∑ e ∈ multigraphInnerEdges (contractEnds ends S) T, x e.val ≤
          ∑ e ∈ multigraphInnerEdges ends T', x e := by
        rw [sum_subtype_map, ← Finset.sum_union hdisj_e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS_sub hmap_sub)
          fun e _ _ ↦ hx.1 e
      have hT'_le := hx.2.2 T' hT'_odd
      obtain ⟨k₁, hk₁⟩ := hS_odd; obtain ⟨k₂, hk₂⟩ := hT
      have h1 : (S.card - 1) / 2 = k₁ := by omega
      have h2 : (T.card - 1) / 2 = k₂ := by omega
      have h3 : (T'.card - 1) / 2 = k₁ + k₂ := by omega
      rw [hS_tight, h1] at hsum_le; rw [h3, Nat.cast_add] at hT'_le; rw [h2]; linarith
    · let T' := liftOut T
      have hT'_card : T'.card = T.card := hcard_out T hnone
      have hinj : (multigraphInnerEdges (contractEnds ends S) T).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ multigraphInnerEdges ends T' := by
        intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        refine mem_multigraphInnerEdges_iff.mpr fun u hu ↦ ?_
        have huS : u ∉ S := fun hS' ↦ hnone ((mem_multigraphInnerEdges_iff.mp he') none
          ((mem_contractEnds_none_iff ends S e').mpr
            (mem_multigraphCutEdges_iff.mpr ⟨⟨u, hu, hS'⟩, e'.property⟩)))
        exact Finset.mem_biUnion.mpr ⟨some ⟨u, huS⟩,
          (mem_multigraphInnerEdges_iff.mp he') _
            ((mem_contractEnds_some_iff ends S e' ⟨u, huS⟩).mpr hu), by simp⟩
      calc ∑ e ∈ multigraphInnerEdges (contractEnds ends S) T, x e.val
          = ∑ e ∈ (multigraphInnerEdges (contractEnds ends S) T).map
              ⟨Subtype.val, Subtype.val_injective⟩, x e := sum_subtype_map _ x
        _ ≤ ∑ e ∈ multigraphInnerEdges ends T', x e :=
            Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx.1 e
        _ ≤ (((T'.card - 1) / 2 : ℕ) : ℝ) := hx.2.2 T' (hT'_card ▸ hT)
        _ = (((T.card - 1) / 2 : ℕ) : ℝ) := by rw [hT'_card]

variable [DecidableEq E]

/-- **Schrijver's odd-set gluing theorem (1983)**: if `S` is a tight odd set for
`x ∈ multigraphMatchingPolytope ends` and the restrictions of `x` to `G[S]` and `G / S` lie in
their respective matching convex hulls, then `x` lies in `convexHull ℝ` of matchings of `G`. -/
theorem mem_convexHull_of_tight_oddSet {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag)
    (S : Finset V) (hS_odd : Odd S.card) {x : E → ℝ} (hx : x ∈ multigraphMatchingPolytope ends)
    (hS_tight : ∑ e ∈ multigraphInnerEdges ends S, x e = (((S.card - 1) / 2 : ℕ) : ℝ))
    (hx₁_hull : (fun e : {e : E // ∀ u ∈ ends e, u ∈ S} ↦ x e.val) ∈
      convexHull ℝ (multigraphMatchingIndicatorSet (inducedEnds ends (· ∈ S))))
    (hx₂_hull : (fun e : {e : E // ¬∀ u ∈ ends e, u ∈ S} ↦ x e.val) ∈
      convexHull ℝ (multigraphMatchingIndicatorSet (contractEnds ends S))) :
    x ∈ convexHull ℝ (multigraphMatchingIndicatorSet ends) := by
  let V₁ := {v : V // v ∈ S}; let E₁ := {e : E // ∀ u ∈ ends e, u ∈ S}
  let E₂ := {e : E // ¬∀ u ∈ ends e, u ∈ S}
  let e₁ := inducedEnds ends (· ∈ S); let e₂ := contractEnds ends S
  let hloop₁ := inducedEnds_loopless hloop (· ∈ S)
  let x₁ : E₁ → ℝ := fun e ↦ x e.val; let x₂ : E₂ → ℝ := fun e ↦ x e.val
  rw [show multigraphMatchingIndicatorSet e₁ =
      ((multigraphMatchings e₁).image multigraphMatchingIndicator : Set (E₁ → ℝ)) from by
    ext; simp [multigraphMatchingIndicatorSet], Finset.mem_convexHull'] at hx₁_hull
  rw [show multigraphMatchingIndicatorSet e₂ =
      ((multigraphMatchings e₂).image multigraphMatchingIndicator : Set (E₂ → ℝ)) from by
    ext; simp [multigraphMatchingIndicatorSet], Finset.mem_convexHull'] at hx₂_hull
  obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_eq⟩ := hx₁_hull
  obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_eq⟩ := hx₂_hull
  let lam : Finset E₁ → ℝ := fun M ↦ w₁ (multigraphMatchingIndicator M)
  let mu : Finset E₂ → ℝ := fun N ↦ w₂ (multigraphMatchingIndicator N)
  have hlam_nn : ∀ M ∈ multigraphMatchings e₁, 0 ≤ lam M := fun M hM ↦
    hw₁_nn _ (Finset.mem_image_of_mem _ hM)
  have hmu_nn : ∀ N ∈ multigraphMatchings e₂, 0 ≤ mu N := fun N hN ↦
    hw₂_nn _ (Finset.mem_image_of_mem _ hN)
  have hlam_sum : ∑ M ∈ multigraphMatchings e₁, lam M = 1 := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ multigraphMatchingIndicator_injective h)]; exact hw₁_sum
  have hmu_sum : ∑ N ∈ multigraphMatchings e₂, mu N = 1 := by
    rw [← Finset.sum_image (fun a _ b _ h ↦ multigraphMatchingIndicator_injective h)]; exact hw₂_sum
  have hlam_x : ∀ e : E₁, ∑ M ∈ multigraphMatchings e₁,
      lam M * multigraphMatchingIndicator M e = x₁ e := fun e ↦ by
    have := congrFun hw₁_eq e; rw [Finset.sum_apply] at this
    simpa only [Finset.sum_image (fun a _ b _ h ↦ multigraphMatchingIndicator_injective h),
      Pi.smul_apply, smul_eq_mul] using this
  have hmu_x : ∀ e : E₂, ∑ N ∈ multigraphMatchings e₂,
      mu N * multigraphMatchingIndicator N e = x₂ e := fun e ↦ by
    have := congrFun hw₂_eq e; rw [Finset.sum_apply] at this
    simpa only [Finset.sum_image (fun a _ b _ h ↦ multigraphMatchingIndicator_injective h),
      Pi.smul_apply, smul_eq_mul] using this
  have hM_card_le : ∀ M ∈ multigraphMatchings e₁, M.card ≤ (S.card - 1) / 2 := fun M hM ↦ by
    have h3 := (multigraphMatchingIndicator_mem_polytope hloop₁
      (mem_multigraphMatchings_iff.mp hM)).2.2 Finset.univ
      (by rw [Finset.card_univ, Fintype.card_coe]; exact hS_odd)
    have hinner : multigraphInnerEdges e₁ Finset.univ = Finset.univ := by ext e; simp
    rw [hinner, Finset.card_univ, Fintype.card_coe,
      show ∑ e : E₁, multigraphMatchingIndicator M e = (M.card : ℝ) by
        simp [multigraphMatchingIndicator]] at h3
    exact_mod_cast h3
  have hM_card_eq : ∀ M ∈ multigraphMatchings e₁, 0 < lam M → M.card = (S.card - 1) / 2 := by
    intro M hM hpos
    have htot : ∑ M' ∈ multigraphMatchings e₁, lam M' * (M'.card : ℝ) =
        (((S.card - 1) / 2 : ℕ) : ℝ) := by
      have h1 : ∑ M' ∈ multigraphMatchings e₁, lam M' * (M'.card : ℝ) = ∑ e : E₁, x₁ e := by
        have hci : ∀ M' : Finset E₁, (M'.card : ℝ) = ∑ e : E₁, multigraphMatchingIndicator M' e :=
          fun M' ↦ by simp [multigraphMatchingIndicator]
        simp_rw [hci, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ ↦ hlam_x e
      have hmap : (Finset.univ : Finset E₁).map ⟨Subtype.val, Subtype.val_injective⟩ =
          multigraphInnerEdges ends S := by ext e; simp
      rw [h1]; change ∑ e ∈ (Finset.univ : Finset E₁), x e.val = _
      rw [sum_subtype_map, hmap, hS_tight]
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun M' hM' ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hM_card_le M' hM')) (hlam_nn M' hM'))
      ⟨M, hM, mul_lt_mul_of_pos_left
        (Nat.cast_lt.mpr (lt_of_le_of_ne (hM_card_le M hM) hne)) hpos⟩
    rw [← Finset.sum_mul, hlam_sum, one_mul] at hlt; linarith
  have hexposed_uniq : ∀ M ∈ multigraphMatchings e₁, M.card = (S.card - 1) / 2 →
      ∃! u : V₁, ∀ e ∈ M, u ∉ e₁ e := by
    intro M hM hcard
    have hM' : IsMultigraphMatching e₁ M := mem_multigraphMatchings_iff.mp hM
    let cov : Finset V₁ := Finset.univ.filter fun u ↦ ∃ e ∈ M, u ∈ e₁ e
    have hcov_card : cov.card = 2 * M.card := by
      have h1 := sum_multigraphIncEdges_univ hloop₁ (multigraphMatchingIndicator M)
      have hleft : ∑ v : V₁, ∑ e ∈ multigraphIncEdges e₁ v, multigraphMatchingIndicator M e =
          (cov.card : ℝ) := by
        have hterm : ∀ v : V₁, ∑ e ∈ multigraphIncEdges e₁ v, multigraphMatchingIndicator M e =
            if v ∈ cov then (1 : ℝ) else 0 := fun v ↦ by
          rw [multigraphIncEdges, sum_indicator_filter]
          by_cases hv : v ∈ cov
          · simp only [hv, ↓reduceIte]; obtain ⟨e, heM, hve⟩ := (Finset.mem_filter.mp hv).2
            exact_mod_cast le_antisymm (hM' v)
              (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hve⟩⟩)
          · simp only [hv, ↓reduceIte]
            have hempty : M.filter (fun e ↦ v ∈ e₁ e) = ∅ := by
              ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨heM, hve⟩; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hve⟩)
            simp [hempty]
        simp_rw [hterm]; simp
      rw [hleft, show ∑ e : E₁, multigraphMatchingIndicator M e = (M.card : ℝ) by
        simp [multigraphMatchingIndicator]] at h1
      exact_mod_cast h1
    have huncov : (Finset.univ \ cov).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_coe,
        hcov_card, hcard]
      obtain ⟨k, hk⟩ := hS_odd; omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp huncov
    refine ⟨u, fun e heM hue ↦ (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, heM, hue⟩), fun w hw ↦ ?_⟩
    have hw_mem : w ∈ Finset.univ \ cov := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      obtain ⟨e, heM, hwe⟩ := (Finset.mem_filter.mp h).2; exact hw e heM hwe⟩
    exact Finset.mem_singleton.mp (hu_eq ▸ hw_mem)
  have hN_touch : ∀ N ∈ multigraphMatchings e₂,
      (∀ e ∈ N, none ∉ e₂ e) ∨ ∃! u : V₁, ∃ e ∈ N, u.val ∈ ends e.val := by
    intro N hN; have hN' : IsMultigraphMatching e₂ N := mem_multigraphMatchings_iff.mp hN
    by_cases hnone : ∃ e ∈ N, none ∈ e₂ e
    · right; obtain ⟨e₀, he₀N, he₀_none⟩ := hnone
      obtain ⟨u₀, hu₀_e, hu₀_S⟩ :=
        (mem_multigraphCutEdges_iff.mp ((mem_contractEnds_none_iff ends S e₀).mp he₀_none)).1
      refine ⟨⟨u₀, hu₀_S⟩, ⟨e₀, he₀N, hu₀_e⟩, fun u ⟨e, heN, hue⟩ ↦ ?_⟩
      have he_none : none ∈ e₂ e := (mem_contractEnds_none_iff ends S e).mpr
        (mem_multigraphCutEdges_iff.mpr ⟨⟨u.val, hue, u.property⟩, e.property⟩)
      have he_eq : e = e₀ := Finset.card_le_one.mp (hN' none) e
        (Finset.mem_filter.mpr ⟨heN, he_none⟩) e₀ (Finset.mem_filter.mpr ⟨he₀N, he₀_none⟩)
      rw [he_eq] at hue; by_contra hne; have hval_ne : u.val ≠ u₀ := fun h ↦ hne (Subtype.ext h)
      cases h : ends e₀.val with
      | mk a b =>
        rw [h, Sym2.mem_iff] at hue hu₀_e
        exact e₀.property fun w hw ↦ by
          rw [h, Sym2.mem_iff] at hw
          rcases hue with rfl | rfl <;> rcases hu₀_e with rfl | rfl
          · exact (hval_ne rfl).elim
          · rcases hw with rfl | rfl <;> [exact u.property; exact hu₀_S]
          · rcases hw with rfl | rfl <;> [exact hu₀_S; exact u.property]
          · exact (hval_ne rfl).elim
    · left; push Not at hnone; exact hnone
  let M_pos := (multigraphMatchings e₁).filter fun M ↦ 0 < lam M
  let N_pos := (multigraphMatchings e₂).filter fun N ↦ 0 < mu N
  have hexp_ex : ∀ M : Finset E₁, M ∈ M_pos → ∃ u : V₁, ∀ e ∈ M, u ∉ e₁ e := fun M hM ↦
    (hexposed_uniq M (Finset.mem_filter.mp hM).1
      (hM_card_eq M (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2)).exists
  let expV : (M : Finset E₁) → M ∈ M_pos → V₁ := fun M hM ↦ (hexp_ex M hM).choose
  have hexpV_spec : ∀ M (hM : M ∈ M_pos), ∀ e ∈ M, expV M hM ∉ e₁ e :=
    fun M hM ↦ (hexp_ex M hM).choose_spec
  have hexpV_iff : ∀ M (hM : M ∈ M_pos) (u : V₁), expV M hM = u ↔ ∀ e ∈ M, u ∉ e₁ e :=
    fun M hM u ↦ ⟨fun h ↦ h ▸ hexpV_spec M hM, fun hu ↦
      (hexposed_uniq M (Finset.mem_filter.mp hM).1
        (hM_card_eq M (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2)).unique
        (hexpV_spec M hM) hu⟩
  let p : V₁ → ℝ := fun u ↦ ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property = u), lam M.val
  let q : V₁ → ℝ := fun u ↦ ∑ N ∈ N_pos.filter (fun N ↦ ∃ e ∈ N, u.val ∈ ends e.val), mu N
  let q₀ : ℝ := ∑ N ∈ N_pos.filter (fun N ↦ ∀ e ∈ N, none ∉ e₂ e), mu N
  have hsum_Mpos : ∀ f : Finset E₁ → ℝ, (∀ M ∈ multigraphMatchings e₁, lam M = 0 → f M = 0) →
      ∑ M ∈ M_pos, f M = ∑ M ∈ multigraphMatchings e₁, f M := fun f hf ↦
    Finset.sum_subset (Finset.filter_subset _ _) fun M hM hnot ↦
      hf M hM (le_antisymm (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hM, h⟩)) (hlam_nn M hM))
  have hsum_Npos : ∀ f : Finset E₂ → ℝ, (∀ N ∈ multigraphMatchings e₂, mu N = 0 → f N = 0) →
      ∑ N ∈ N_pos, f N = ∑ N ∈ multigraphMatchings e₂, f N := fun f hf ↦
    Finset.sum_subset (Finset.filter_subset _ _) fun N hN hnot ↦
      hf N hN (le_antisymm (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hN, h⟩)) (hmu_nn N hN))
  have hp_eq : ∀ u : V₁, p u = 1 - ∑ e ∈ multigraphIncEdges e₁ u, x₁ e := fun u ↦ by
    have h1 : ∑ e ∈ multigraphIncEdges e₁ u, x₁ e =
        ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property ≠ u), lam M.val := by
      simp_rw [← hlam_x]; rw [Finset.sum_comm, ← hsum_Mpos _ (fun M _ h0 ↦ by simp [h0]),
        ← Finset.sum_attach M_pos, Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← Finset.mul_sum, multigraphIncEdges, sum_indicator_filter]
      have hM' : IsMultigraphMatching e₁ M.val :=
        mem_multigraphMatchings_iff.mp (Finset.mem_filter.mp M.property).1
      by_cases hexp : expV M.val M.property = u
      · simp only [hexp, ne_eq, not_true_eq_false, ↓reduceIte]
        have hempty : M.val.filter (fun e ↦ u ∈ e₁ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨heM, hue⟩; exact ((hexpV_iff M.val M.property u).mp hexp) e heM hue
        simp [hempty]
      · simp only [hexp, ne_eq, not_false_eq_true, ↓reduceIte]
        have ⟨e, heM, hue⟩ : ∃ e ∈ M.val, u ∈ e₁ e := by
          by_contra hno; push Not at hno; exact hexp ((hexpV_iff M.val M.property u).mpr hno)
        rw [le_antisymm (hM' u) (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, hue⟩⟩)]; simp
    have htot : p u + ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property ≠ u), lam M.val =
      1 := by
      dsimp [p]; rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_attach M_pos (fun M ↦ lam M),
        hsum_Mpos _ (fun _ _ h ↦ h), hlam_sum]
    linarith
  have hq_eq : ∀ u : V₁,
      q u = ∑ e ∈ multigraphIncEdges ends u.val \ multigraphInnerEdges ends S, x e :=
    fun u ↦ by
      have hmap : (Finset.univ.filter (fun e : E₂ ↦ u.val ∈ ends e.val)).map
          ⟨Subtype.val, Subtype.val_injective⟩ =
          multigraphIncEdges ends u.val \ multigraphInnerEdges ends S := by
        ext e; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_sdiff, mem_multigraphIncEdges_iff,
          mem_multigraphInnerEdges_iff]
        constructor
        · rintro ⟨e', he', rfl⟩; exact ⟨he', e'.property⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨e, h2⟩, h1, rfl⟩
      rw [← hmap, Finset.sum_map]
      change q u = ∑ e ∈ Finset.univ.filter (fun e : E₂ ↦ u.val ∈ ends e.val), x₂ e
      simp_rw [← hmu_x]; rw [Finset.sum_comm, ← hsum_Npos _ (fun N _ h0 ↦ by simp [h0])]
      dsimp [q]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun N hN ↦ ?_
      rw [← Finset.mul_sum, sum_indicator_filter]
      have hN' : IsMultigraphMatching e₂ N :=
        mem_multigraphMatchings_iff.mp (Finset.mem_filter.mp hN).1
      by_cases hex : ∃ e ∈ N, u.val ∈ ends e.val
      · simp only [hex, ↓reduceIte]; obtain ⟨e₀, he₀N, hu₀⟩ := hex
        have hsub : N.filter (fun e ↦ u.val ∈ ends e.val) ⊆ N.filter (fun e ↦ none ∈ e₂ e) :=
          fun e he ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,
            (mem_contractEnds_none_iff ends S e).mpr
              (mem_multigraphCutEdges_iff.mpr ⟨⟨u.val, (Finset.mem_filter.mp he).2, u.property⟩,
                e.property⟩)⟩
        rw [le_antisymm ((Finset.card_le_card hsub).trans (hN' none))
          (Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀N, hu₀⟩⟩)]; simp
      · simp only [hex, ↓reduceIte]
        have hempty : N.filter (fun e ↦ u.val ∈ ends e.val) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨heN, hue⟩; exact hex ⟨e, heN, hue⟩
        simp [hempty]
  have hq_le_p : ∀ u : V₁, q u ≤ p u := fun u ↦ by
    rw [hq_eq u, hp_eq u]
    have hmap : (multigraphIncEdges e₁ u).map ⟨Subtype.val, Subtype.val_injective⟩ =
        multigraphIncEdges ends u.val ∩ multigraphInnerEdges ends S := by
      ext e; simp only [Finset.mem_map, mem_multigraphIncEdges_iff, mem_multigraphInnerEdges_iff,
        Finset.mem_inter, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨e', he', rfl⟩; exact ⟨(mem_inducedEnds_iff ends (· ∈ S) e' u).mp he', e'.property⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨e, h2⟩, (mem_inducedEnds_iff ends (· ∈ S) ⟨e, h2⟩ u).mpr h1, rfl⟩
    have hsum_split : ∑ e ∈ multigraphIncEdges ends u.val \ multigraphInnerEdges ends S, x e +
        ∑ e ∈ multigraphIncEdges e₁ u, x₁ e = ∑ e ∈ multigraphIncEdges ends u.val, x e := by
      rw [show ∑ e ∈ multigraphIncEdges e₁ u, x₁ e =
          ∑ e ∈ multigraphIncEdges ends u.val ∩ multigraphInnerEdges ends S, x e from by
        rw [← hmap, Finset.sum_map]; rfl,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    linarith [hx.2.1 u.val]
  have hp_sum : ∑ u : V₁, p u = 1 := by
    dsimp [p]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := M_pos.attach) (t := (Finset.univ : Finset V₁))
      (g := fun M : {M // M ∈ M_pos} ↦ expV M.val M.property) (f :=
        fun M : {M // M ∈ M_pos} ↦ lam M.val)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib, Finset.sum_attach M_pos (fun M ↦ lam M), hsum_Mpos _ (fun _ _ h ↦ h), hlam_sum]
  have hq₀_eq : q₀ = ∑ u : V₁, (p u - q u) := by
    have h1 : ∑ u : V₁, q u + q₀ = 1 := by
      have hpart : ∑ u : V₁, q u =
          ∑ N ∈ N_pos.filter (fun N ↦ ¬∀ e ∈ N, none ∉ e₂ e), mu N := by
        dsimp [q]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun N hN ↦ ?_
        rcases hN_touch N (Finset.mem_filter.mp hN).1 with hno | ⟨u₀, hu₀, huniq⟩
        · simp only [eq_true hno, not_true_eq_false, ↓reduceIte]
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          have hnu : ¬∃ e ∈ N, u.val ∈ ends e.val := fun ⟨e, heN, hue⟩ ↦ hno e heN
            ((mem_contractEnds_none_iff ends S e).mpr
              (mem_multigraphCutEdges_iff.mpr ⟨⟨u.val, hue, u.property⟩, e.property⟩))
          simp only [hnu, ↓reduceIte]
        · obtain ⟨e₀, he₀N, hu₀e⟩ := hu₀
          have hna : ¬∀ e ∈ N, none ∉ e₂ e := fun hall ↦ hall e₀ he₀N
            ((mem_contractEnds_none_iff ends S e₀).mpr
              (mem_multigraphCutEdges_iff.mpr ⟨⟨u₀.val, hu₀e, u₀.property⟩, e₀.property⟩))
          rw [show (if ¬∀ e ∈ N, none ∉ e₂ e then mu N else 0) = mu N from by split_ifs; rfl]
          rw [Finset.sum_eq_single u₀ (fun u _ hne ↦ by
              have hnu : ¬∃ e ∈ N, u.val ∈ ends e.val := fun hu ↦ hne (huniq u hu)
              simp only [hnu, ↓reduceIte])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          have hex₀ : ∃ e ∈ N, u₀.val ∈ ends e.val := ⟨e₀, he₀N, hu₀e⟩
          simp only [hex₀, ↓reduceIte]
      rw [hpart, add_comm, Finset.sum_filter_add_sum_filter_not,
        hsum_Npos _ (fun _ _ h ↦ h), hmu_sum]
    rw [Finset.sum_sub_distrib, hp_sum]; linarith
  let c : {M // M ∈ M_pos} × Finset E₂ → ℝ := fun ⟨M, N⟩ ↦
    let u := expV M.val M.property
    if ∀ e ∈ N, none ∉ e₂ e then
      if q₀ = 0 then 0 else ((p u - q u) / q₀) * (lam M.val / p u) * mu N
    else if ∃ e ∈ N, u.val ∈ ends e.val then (lam M.val / p u) * mu N else 0
  have hc_no : ∀ (M : {M // M ∈ M_pos}) (N : Finset E₂), (∀ e ∈ N, none ∉ e₂ e) →
      c (M, N) = if q₀ = 0 then 0 else
        ((p (expV M.val M.property) -
          q (expV M.val M.property)) / q₀) * (lam M.val / p (expV M.val M.property)) * mu N :=
    fun M N h ↦ by dsimp [c]; split_ifs <;> rfl
  have hc_touch : ∀ (M : {M // M ∈ M_pos}) (N : Finset E₂), (¬∀ e ∈ N, none ∉ e₂ e) →
      (∃ e ∈ N, (expV M.val M.property).val ∈ ends e.val) →
        c (M, N) = (lam M.val / p (expV M.val M.property)) * mu N :=
    fun M N h1 h2 ↦ by dsimp [c]; split_ifs; rfl
  have hc_miss : ∀ (M : {M // M ∈ M_pos}) (N : Finset E₂), (¬∀ e ∈ N, none ∉ e₂ e) →
      (¬∃ e ∈ N, (expV M.val M.property).val ∈ ends e.val) → c (M, N) = 0 :=
    fun M N h1 h2 ↦ by dsimp [c]; split_ifs; rfl
  have hp_pos : ∀ M : {M // M ∈ M_pos}, 0 < p (expV M.val M.property) := fun M ↦ by
    dsimp [p]
    refine lt_of_lt_of_le (Finset.mem_filter.mp M.property).2
      (Finset.single_le_sum (f := fun M' : {M // M ∈ M_pos} ↦ lam M'.val)
        (fun M' _ ↦ (Finset.mem_filter.mp M'.property).2.le)
        (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩))
  have hq₀_nn : 0 ≤ q₀ := Finset.sum_nonneg fun N hN ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hN).1).2.le
  have hc_nn : ∀ P ∈ M_pos.attach ×ˢ N_pos, 0 ≤ c P := by
    rintro ⟨M, N⟩ hP
    have hlam := (Finset.mem_filter.mp M.property).2.le
    have hmu := (Finset.mem_filter.mp (Finset.mem_product.mp hP).2).2.le
    dsimp [c]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr (hq_le_p _)) hq₀_nn)
        (div_nonneg hlam (hp_pos M).le)) hmu
    · exact mul_nonneg (div_nonneg hlam (hp_pos M).le) hmu
    · exact le_rfl
  have hc_margN : ∀ N ∈ N_pos, ∑ M ∈ M_pos.attach, c (M, N) = mu N := fun N hN ↦ by
    have hmu_pos : 0 < mu N := (Finset.mem_filter.mp hN).2
    rcases hN_touch N (Finset.mem_filter.mp hN).1 with hno | ⟨u₀, hu₀, huniq⟩
    · have hq₀_pos : 0 < q₀ := lt_of_lt_of_le hmu_pos (Finset.single_le_sum
        (fun N' hN' ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hN').1).2.le)
        (Finset.mem_filter.mpr ⟨hN, hno⟩))
      rw [← Finset.sum_fiberwise_of_maps_to (s := M_pos.attach) (t := (Finset.univ : Finset V₁))
        (g := fun M : {M // M ∈ M_pos} ↦ expV M.val M.property) (fun _ _ ↦ Finset.mem_univ _)]
      have hterm : ∀ u : V₁, ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property =
        u), c (M, N) =
          ((p u - q u) / q₀) * mu N := fun u ↦ by
        by_cases hpu : p u = 0
        · have hqu : q u = 0 := le_antisymm (hpu ▸ hq_le_p u) (Finset.sum_nonneg fun N' hN' ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hN').1).2.le)
          rw [hpu, hqu, sub_self, zero_div, zero_mul]
          refine Finset.sum_eq_zero fun M hM ↦ ?_
          have := hp_pos M; rw [(Finset.mem_filter.mp hM).2, hpu] at this; linarith
        · calc ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property = u), c (M, N)
              = (((p u - q u) / q₀) * mu N / p u) *
                  ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property = u), lam M.val := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M hM ↦ ?_
                rw [hc_no M N hno, (Finset.mem_filter.mp hM).2]; simp only [hq₀_pos.ne', ↓reduceIte]
                ring
            _ = ((p u - q u) / q₀) * mu N := div_mul_cancel₀ _ hpu
      simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul]
      rw [← hq₀_eq, mul_inv_cancel₀ hq₀_pos.ne', one_mul]
    · obtain ⟨e₀, he₀N, hu₀e⟩ := hu₀
      have hnotall : ¬∀ e ∈ N, none ∉ e₂ e := fun hall ↦ hall e₀ he₀N
        ((mem_contractEnds_none_iff ends S e₀).mpr
          (mem_multigraphCutEdges_iff.mpr ⟨⟨u₀.val, hu₀e, u₀.property⟩, e₀.property⟩))
      have hp_pos₀ : 0 < p u₀ := lt_of_lt_of_le (lt_of_lt_of_le hmu_pos (Finset.single_le_sum
        (fun N' hN' ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hN').1).2.le)
        (Finset.mem_filter.mpr ⟨hN, e₀, he₀N, hu₀e⟩))) (hq_le_p u₀)
      calc ∑ M ∈ M_pos.attach, c (M, N)
          = ∑ M ∈ M_pos.attach.filter (fun M ↦ expV M.val M.property =
            u₀), (lam M.val / p u₀) * mu N := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun M _ ↦ ?_
            by_cases hu : expV M.val M.property = u₀
            · simp only [hu, ↓reduceIte]
              rw [hc_touch M N hnotall ⟨e₀, he₀N, hu ▸ hu₀e⟩, hu]
            · simp only [hu, ↓reduceIte]
              exact hc_miss M N hnotall (fun h ↦ hu (huniq _ h))
        _ = (mu N / p u₀) * p u₀ := by
            dsimp [p]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ ↦ by ring
        _ = mu N := div_mul_cancel₀ _ hp_pos₀.ne'
  have hc_margM : ∀ M : {M // M ∈ M_pos}, ∑ N ∈ N_pos, c (M, N) = lam M.val := fun M ↦ by
    let u := expV M.val M.property
    rw [← Finset.sum_filter_add_sum_filter_not N_pos (fun N ↦ ∀ e ∈ N, none ∉ e₂ e)]
    have h1 : ∑ N ∈ N_pos.filter (fun N ↦ ∀ e ∈ N, none ∉ e₂ e), c (M, N) =
        (p u - q u) * (lam M.val / p u) := by
      by_cases hq0 : q₀ = 0
      · have hdiff0 : p u - q u = 0 := by
          have hle := Finset.single_le_sum
            (fun v _ ↦ sub_nonneg.mpr (hq_le_p v)) (Finset.mem_univ u)
          linarith [hq₀_eq, hq_le_p u]
        rw [hdiff0, zero_mul]
        exact Finset.sum_eq_zero fun N hN ↦ by
          rw [hc_no M N (Finset.mem_filter.mp hN).2]; simp only [hq0, ↓reduceIte]
      · calc ∑ N ∈ N_pos.filter (fun N ↦ ∀ e ∈ N, none ∉ e₂ e), c (M, N)
            = (((p u - q u) / q₀) * (lam M.val / p u)) * q₀ := by
              dsimp [q₀]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N hN ↦ ?_
              rw [hc_no M N (Finset.mem_filter.mp hN).2]; simp only [hq0, ↓reduceIte]; rfl
          _ = (p u - q u) * (lam M.val / p u) := by field_simp [hq0]
    have h2 : ∑ N ∈ N_pos.filter (fun N ↦ ¬∀ e ∈ N, none ∉ e₂ e), c (M, N) =
        q u * (lam M.val / p u) := by
      have hsub : N_pos.filter (fun N ↦ ∃ e ∈ N, u.val ∈ ends e.val) ⊆
          N_pos.filter (fun N ↦ ¬∀ e ∈ N, none ∉ e₂ e) := fun N hN ↦ by
        obtain ⟨hNp, e, heN, hue⟩ := Finset.mem_filter.mp hN
        exact Finset.mem_filter.mpr ⟨hNp, fun hall ↦ hall e heN
          ((mem_contractEnds_none_iff ends S e).mpr
            (mem_multigraphCutEdges_iff.mpr ⟨⟨u.val, hue, u.property⟩, e.property⟩))⟩
      calc ∑ N ∈ N_pos.filter (fun N ↦ ¬∀ e ∈ N, none ∉ e₂ e), c (M, N)
          = ∑ N ∈ N_pos.filter (fun N ↦ ∃ e ∈ N, u.val ∈ ends e.val), c (M, N) := by
            symm; refine Finset.sum_subset hsub fun N hN hnot ↦
              hc_miss M N (Finset.mem_filter.mp hN).2 fun hex ↦
                hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hN).1, hex⟩)
        _ = (lam M.val / p u) * q u := by
            dsimp [q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N hN ↦
              hc_touch M N (Finset.mem_filter.mp (hsub hN)).2 (Finset.mem_filter.mp hN).2
        _ = q u * (lam M.val / p u) := mul_comm _ _
    rw [h1, h2]; have hpp : p u ≠ 0 := (hp_pos M).ne'; field_simp [hpp]; ring
  let glue : {M // M ∈ M_pos} × Finset E₂ → Finset E := fun ⟨M, N⟩ ↦
    M.val.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ N.map ⟨Subtype.val, Subtype.val_injective⟩
  have hglue_m : ∀ P ∈ M_pos.attach ×ˢ N_pos, 0 < c P → IsMultigraphMatching ends (glue P) := by
    rintro ⟨M, N⟩ hP hcpos v
    have hN_mem := (Finset.mem_filter.mp (Finset.mem_product.mp hP).2).1
    have hM' : IsMultigraphMatching e₁ M.val :=
      mem_multigraphMatchings_iff.mp (Finset.mem_filter.mp M.property).1
    have hN' : IsMultigraphMatching e₂ N := mem_multigraphMatchings_iff.mp hN_mem
    by_cases hv : v ∈ S
    · by_cases hveq : (⟨v, hv⟩ : V₁) = expV M.val M.property
      · have hsub : (glue (M, N)).filter (fun e ↦ v ∈ ends e) ⊆
            (N.filter fun e ↦ none ∈ e₂ e).map ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro e he; obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heU with he1 | he2
          · obtain ⟨e₁', he₁M, rfl⟩ := Finset.mem_map.mp he1
            exact (hexpV_spec M.val M.property e₁' he₁M
              (hveq ▸ (mem_inducedEnds_iff ends (· ∈ S) e₁' ⟨v, hv⟩).mpr hve)).elim
          · obtain ⟨e₂', he₂N, rfl⟩ := Finset.mem_map.mp he2
            exact Finset.mem_map.mpr ⟨e₂', Finset.mem_filter.mpr ⟨he₂N,
              (mem_contractEnds_none_iff ends S e₂').mpr
                (mem_multigraphCutEdges_iff.mpr ⟨⟨v, hve, hv⟩, e₂'.property⟩)⟩, rfl⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact hN' none)
      · have hcase : (∀ e ∈ N, none ∉ e₂ e) ∨
        (∃ e ∈ N, (expV M.val M.property).val ∈ ends e.val) := by
          dsimp [c] at hcpos
          by_cases h1 : ∀ e ∈ N, none ∉ e₂ e
          · exact Or.inl h1
          · simp only [h1, ↓reduceIte] at hcpos
            by_cases h2 : ∃ e ∈ N, (expV M.val M.property).val ∈ ends e.val
            · exact Or.inr h2
            · simp only [h2, ↓reduceIte] at hcpos; linarith
        have hsub : (glue (M, N)).filter (fun e ↦ v ∈ ends e) ⊆
            (M.val.filter fun e ↦ (⟨v, hv⟩ : V₁) ∈ e₁ e).map
              ⟨Subtype.val, Subtype.val_injective⟩ := by
          intro e he; obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
          rcases Finset.mem_union.mp heU with he1 | he2
          · obtain ⟨e₁', he₁M, rfl⟩ := Finset.mem_map.mp he1
            exact Finset.mem_map.mpr ⟨e₁', Finset.mem_filter.mpr
              ⟨he₁M, (mem_inducedEnds_iff ends (· ∈ S) e₁' ⟨v, hv⟩).mpr hve⟩, rfl⟩
          · obtain ⟨e₂', he₂N, rfl⟩ := Finset.mem_map.mp he2
            exfalso; rcases hcase with hno | htouch
            · exact hno e₂' he₂N ((mem_contractEnds_none_iff ends S e₂').mpr
                (mem_multigraphCutEdges_iff.mpr ⟨⟨v, hve, hv⟩, e₂'.property⟩))
            · rcases hN_touch N hN_mem with hno | ⟨_, _, huniq⟩
              · exact hno e₂' he₂N ((mem_contractEnds_none_iff ends S e₂').mpr
                  (mem_multigraphCutEdges_iff.mpr ⟨⟨v, hve, hv⟩, e₂'.property⟩))
              · exact hveq ((huniq ⟨v, hv⟩ ⟨e₂', he₂N, hve⟩).trans
                  (huniq (expV M.val M.property) htouch).symm)
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact hM' ⟨v, hv⟩)
    · have hsub : (glue (M, N)).filter (fun e ↦ v ∈ ends e) ⊆
          (N.filter fun e ↦ some ⟨v, hv⟩ ∈ e₂ e).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        intro e he; obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
        rcases Finset.mem_union.mp heU with he1 | he2
        · obtain ⟨e₁', _, rfl⟩ := Finset.mem_map.mp he1; exact (hv (e₁'.property v hve)).elim
        · obtain ⟨e₂', he₂N, rfl⟩ := Finset.mem_map.mp he2
          exact Finset.mem_map.mpr ⟨e₂', Finset.mem_filter.mpr
            ⟨he₂N, (mem_contractEnds_some_iff ends S e₂' ⟨v, hv⟩).mpr hve⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; exact hN' (some ⟨v, hv⟩))
  let P_pos := (M_pos.attach ×ˢ N_pos).filter fun P ↦ 0 < c P
  have hc_sum : ∑ P ∈ P_pos, c P = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) (fun P hP hnot ↦
      le_antisymm (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hP, h⟩)) (hc_nn P hP)),
      Finset.sum_product, Finset.sum_comm]
    calc ∑ N ∈ N_pos, ∑ M ∈ M_pos.attach, c (M, N)
        = ∑ N ∈ N_pos, mu N := Finset.sum_congr rfl fun N hN ↦ hc_margN N hN
      _ = 1 := by rw [hsum_Npos _ (fun _ _ h ↦ h), hmu_sum]
  have hx_eq : x = ∑ P ∈ P_pos, c P • multigraphMatchingIndicator (glue P) := by
    ext e; rw [Finset.sum_apply]
    have h1 : ∑ P ∈ P_pos, (c P • multigraphMatchingIndicator (glue P)) e =
        ∑ P ∈ M_pos.attach ×ˢ N_pos, c P * multigraphMatchingIndicator (glue P) e :=
      Finset.sum_subset (Finset.filter_subset _ _) fun P hP hnot ↦ by
        have hc0 : c P = 0 := le_antisymm
          (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨hP, h⟩)) (hc_nn P hP)
        simp [hc0]
    rw [h1, Finset.sum_product]
    by_cases heS : ∀ u ∈ ends e, u ∈ S
    · have hind : ∀ (M : {M // M ∈ M_pos}) (N : Finset E₂),
          multigraphMatchingIndicator (glue (M, N)) e =
            multigraphMatchingIndicator M.val ⟨e, heS⟩ :=
        fun M N ↦ by
          have hiff : e ∈ glue (M, N) ↔ (⟨e, heS⟩ : E₁) ∈ M.val := by
            simp only [glue, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro (⟨e₁', he₁M, rfl⟩ | ⟨e₂', _, rfl⟩)
              · exact he₁M
              · exact (e₂'.property heS).elim
            · intro hM; exact Or.inl ⟨⟨e, heS⟩, hM, rfl⟩
          simp only [multigraphMatchingIndicator_apply, hiff]
      simp_rw [hind, ← Finset.sum_mul]
      calc x e = ∑ M ∈ multigraphMatchings e₁,
              lam M * multigraphMatchingIndicator M ⟨e, heS⟩ := (hlam_x ⟨e, heS⟩).symm
        _ = ∑ M ∈ M_pos, lam M * multigraphMatchingIndicator M ⟨e, heS⟩ :=
            (hsum_Mpos _ fun M _ h0 ↦ by simp [h0]).symm
        _ = ∑ M ∈ M_pos.attach,
              (∑ N ∈ N_pos, c (M, N)) * multigraphMatchingIndicator M.val ⟨e, heS⟩ := by
            rw [← Finset.sum_attach M_pos]
            exact Finset.sum_congr rfl fun M _ ↦ by rw [hc_margM M]
    · have hind : ∀ (M : {M // M ∈ M_pos}) (N : Finset E₂),
          multigraphMatchingIndicator (glue (M, N)) e = multigraphMatchingIndicator N ⟨e, heS⟩ :=
        fun M N ↦ by
          have hiff : e ∈ glue (M, N) ↔ (⟨e, heS⟩ : E₂) ∈ N := by
            simp only [glue, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro (⟨e₁', _, rfl⟩ | ⟨e₂', he₂N, rfl⟩)
              · exact (heS e₁'.property).elim
              · exact he₂N
            · intro hN; exact Or.inr ⟨⟨e, heS⟩, hN, rfl⟩
          simp only [multigraphMatchingIndicator_apply, hiff]
      rw [Finset.sum_comm]; simp_rw [hind, ← Finset.sum_mul]
      calc x e = ∑ N ∈ multigraphMatchings e₂,
              mu N * multigraphMatchingIndicator N ⟨e, heS⟩ := (hmu_x ⟨e, heS⟩).symm
        _ = ∑ N ∈ N_pos, mu N * multigraphMatchingIndicator N ⟨e, heS⟩ :=
            (hsum_Npos _ fun N _ h0 ↦ by simp [h0]).symm
        _ = ∑ N ∈ N_pos,
              (∑ M ∈ M_pos.attach, c (M, N)) * multigraphMatchingIndicator N ⟨e, heS⟩ :=
            Finset.sum_congr rfl fun N hN ↦ by rw [hc_margN N hN]
  rw [hx_eq]
  exact (convex_convexHull ℝ (multigraphMatchingIndicatorSet ends)).sum_mem
    (fun P hP ↦ (Finset.mem_filter.mp hP).2.le) hc_sum fun P hP ↦
    subset_convexHull ℝ _ (mem_multigraphMatchingIndicatorSet_iff.mpr
      ⟨glue P, hglue_m P (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2, rfl⟩)

end ContractionAndGluing

end Optimization
