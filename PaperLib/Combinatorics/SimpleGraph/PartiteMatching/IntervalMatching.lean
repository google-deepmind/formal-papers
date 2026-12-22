/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Graph.Bipartition
public import TauCeti.Combinatorics.Graph.Incidence.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigraph $(l, b)$-Matchings and Degree-Bounded Minimum-Cardinality Reduction

This module develops $(l, b)$-matchings (degree-constrained edge subsets) on multigraphs
`G : Graph α β`, proves weighted and cardinality attainment theorems, establishes the degree-bounded
minimum-cardinality refinement lemma via alternating trails, constructs the auxiliary parallel-edge
gadget reducing minimum-cardinality $(l, b)$-matching to maximum-cardinality $(l^*, b^*)$-matching,
and provides bridge lemmas embedding `SimpleGraph` into `Graph.ofSimpleGraph`.

## Main definitions

* `PaperLib.Graph.edgeIncCard`: number of edges in a finite edge subset `M : Finset E(G)` incident
  to `v`.
* `PaperLib.Graph.IsIntervalMatching`: predicate asserting
  `∀ v, l v ≤ edgeIncCard G M v ∧ edgeIncCard G M v ≤ b v`.
* `PaperLib.Graph.edgeWeightSum`, `PaperLib.Graph.minIntervalMatchingCard`,
  `PaperLib.Graph.maxIntervalMatchingCard`: total edge weight and extremal cardinalities of
  $(l, b)$-matchings.
* `PaperLib.Graph.auxCapGraph`, `PaperLib.Graph.auxCapLower`, `PaperLib.Graph.auxCapUpper`:
  auxiliary multigraph adjoining `b v - l v` parallel edges between each vertex `v` and a twin `v'`,
  together with the induced capacity bounds `(l^*, b^*)`.
* `PaperLib.Graph.toSimpleGraphEdgeFinset`, `PaperLib.Graph.ofSimpleGraphEdgeFinset`: bridge maps
  between edge subsets of `Graph.ofSimpleGraph G` and `Finset (Sym2 V)`.

## Main results

* `PaperLib.Graph.sum_edgeIncCard_eq_two_mul_card`: handshaking identity for finite edge subsets in
  loopless multigraphs.
* `PaperLib.Graph.exists_minWeight_isIntervalMatching`,
  `PaperLib.Graph.exists_maxWeight_isIntervalMatching`,
  `PaperLib.Graph.exists_minCard_isIntervalMatching`,
  `PaperLib.Graph.exists_maxCard_isIntervalMatching`: weighted and cardinality attainment over
  $(l, b)$-matchings.
* `PaperLib.Graph.exists_minCard_isIntervalMatching_degree_le`: every $(l, b)$-matching `M'` in a
  finite loopless multigraph dominates some minimum-cardinality $(l, b)$-matching `N'` pointwise in
  vertex degree (`∀ v, edgeIncCard G N' v ≤ edgeIncCard G M' v`).
* `PaperLib.Graph.IsBipartition.auxCapGraph`,
  `PaperLib.Graph.exists_isIntervalMatching_auxCapGraph_iff`,
  `PaperLib.Graph.minCard_intervalMatching_eq_maxCard`,
  `PaperLib.Graph.minIntervalMatchingCard_eq_sub_maxCard`: bipartiteness preservation, feasibility
  equivalence, and the reduction `|M^*| = (∑ v, b v) - |M|` on `auxCapGraph G l b`.
* `PaperLib.Graph.edgeIncCard_ofSimpleGraph`, `PaperLib.Graph.edgeWeightSum_ofSimpleGraph`,
  `PaperLib.Graph.exists_minCard_isIntervalMatching_degree_le_ofSimpleGraph`: bridge lemmas for
  `Graph.ofSimpleGraph`.

## References

* [J. A. Bondy and U. S. R. Murty, *Graph Theory*][bondy2007], Springer (2007),
  doi:10.1007/978-1-84628-970-5.
* [B. Bollobás, *Modern Graph Theory*][bollobas1998], Springer (1998),
  doi:10.1007/978-1-4612-0619-4.
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][edmonds1965],
  J. Res. Nat. Bur. Standards Sect. B **69B** (1965), 125–130, doi:10.6028/jres.069b.013.
* [W. T. Tutte, *The Factors of Graphs*][tutte1952], Canad. J. Math. **4** (1952), 314–328,
  doi:10.4153/cjm-1952-028-2.
* Katarzyna Paluch, Mateusz Wasylkiewicz, *Clique-free t-matchings in degree-bounded graphs*,
  arXiv:2405.00429 (2024) (CC BY 4.0).
-/

public section

open Finset Function
open _root_.Graph
open scoped Graph

universe u v

namespace PaperLib.Graph

section IncidenceCard

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The number of actual edges in `M : Finset E(G)` incident to the actual vertex `v : V(G)`. -/
noncomputable def edgeIncCard (G : Graph α β) (M : Finset E(G)) (v : V(G)) : ℕ := by
  classical
  exact (M.filter fun e ↦ G.Inc e.val v.val).card

theorem edgeIncCard_def (G : Graph α β) (M : Finset E(G)) (v : V(G))
    [DecidablePred fun e : E(G) ↦ G.Inc e.val v.val] :
    edgeIncCard G M v = (M.filter fun e ↦ G.Inc e.val v.val).card := by
  classical
  rw [edgeIncCard]
  exact congrArg Finset.card (Finset.filter_congr_decidable M _ _)

@[simp]
theorem edgeIncCard_empty (G : Graph α β) (v : V(G)) : edgeIncCard G ∅ v = 0 := by
  classical
  simp [edgeIncCard]

@[simp]
theorem edgeIncCard_singleton (G : Graph α β) (e : E(G)) (v : V(G))
    [Decidable (G.Inc e.val v.val)] :
    edgeIncCard G {e} v = if G.Inc e.val v.val then 1 else 0 := by
  rw [edgeIncCard, Finset.filter_singleton]
  by_cases h : G.Inc e.val v.val <;> simp [h]

theorem edgeIncCard_singleton_of_isLink [DecidableEq V(G)] [G.Loopless] {e : E(G)}
    {u w : V(G)} (hlink : G.IsLink e.val u.val w.val) (v : V(G)) :
    edgeIncCard G {e} v = (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
  have hne : u ≠ w := fun h ↦ hlink.ne (congrArg Subtype.val h)
  have hinc : G.Inc e.val v.val ↔ v = u ∨ v = w := by
    simp only [Subtype.ext_iff]
    exact ⟨fun hv ↦ hv.eq_or_eq_of_isLink hlink,
      fun hv ↦ hv.elim (fun h ↦ h ▸ hlink.inc_left) (fun h ↦ h ▸ hlink.inc_right)⟩
  by_cases h1 : v = u <;> by_cases h2 : v = w
  · exact absurd (h1.symm.trans h2) hne
  · subst h1
    have hv : G.Inc e.val v.val := hinc.2 (Or.inl rfl)
    rw [edgeIncCard, Finset.filter_singleton]
    simp [hv, hne]
  · subst h2
    have hv : G.Inc e.val v.val := hinc.2 (Or.inr rfl)
    rw [edgeIncCard, Finset.filter_singleton]
    simp [hv, hne.symm]
  · have hv : ¬ G.Inc e.val v.val := fun h ↦ (hinc.1 h).elim h1 h2
    rw [edgeIncCard, Finset.filter_singleton]
    simp [hv, h1, h2]

theorem edgeIncCard_insert_of_notMem [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) (v : V(G)) [Decidable (G.Inc e.val v.val)] :
    edgeIncCard G (insert e M) v = edgeIncCard G M v + if G.Inc e.val v.val then 1 else 0 := by
  classical
  simp only [edgeIncCard]
  by_cases hinc : G.Inc e.val v.val <;> simp [Finset.filter_insert, he, hinc]

theorem edgeIncCard_insert_of_notMem_of_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) {v : V(G)} (hv : G.Inc e.val v.val) :
    edgeIncCard G (insert e M) v = edgeIncCard G M v + 1 := by
  classical
  simp [edgeIncCard_insert_of_notMem he v, hv]

theorem edgeIncCard_insert_of_notMem_of_not_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∉ M) {v : V(G)} (hv : ¬ G.Inc e.val v.val) :
    edgeIncCard G (insert e M) v = edgeIncCard G M v := by
  classical
  simp [edgeIncCard_insert_of_notMem he v, hv]

theorem edgeIncCard_erase_of_mem [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) (v : V(G)) [Decidable (G.Inc e.val v.val)] :
    edgeIncCard G (M.erase e) v = edgeIncCard G M v - if G.Inc e.val v.val then 1 else 0 := by
  have hins := edgeIncCard_insert_of_notMem (Finset.notMem_erase e M) v
  rw [Finset.insert_erase he] at hins
  omega

theorem edgeIncCard_erase_of_mem_of_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) {v : V(G)} (hv : G.Inc e.val v.val) :
    edgeIncCard G (M.erase e) v + 1 = edgeIncCard G M v := by
  have hins := edgeIncCard_insert_of_notMem_of_inc (Finset.notMem_erase e M) hv
  rw [Finset.insert_erase he] at hins
  exact hins.symm

theorem edgeIncCard_erase_of_mem_of_not_inc [DecidableEq E(G)] {M : Finset E(G)} {e : E(G)}
    (he : e ∈ M) {v : V(G)} (hv : ¬ G.Inc e.val v.val) :
    edgeIncCard G (M.erase e) v = edgeIncCard G M v := by
  have hins := edgeIncCard_insert_of_notMem_of_not_inc (Finset.notMem_erase e M) hv
  rw [Finset.insert_erase he] at hins
  exact hins.symm

theorem edgeIncCard_union_of_disjoint [DecidableEq E(G)] {M N : Finset E(G)}
    (hMN : Disjoint M N) (v : V(G)) :
    edgeIncCard G (M ∪ N) v = edgeIncCard G M v + edgeIncCard G N v := by
  classical
  simp only [edgeIncCard]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hMN)]

theorem edgeIncCard_sdiff_add_of_subset [DecidableEq E(G)] {M N : Finset E(G)}
    (hNM : N ⊆ M) (v : V(G)) :
    edgeIncCard G (M \ N) v + edgeIncCard G N v = edgeIncCard G M v := by
  rw [← edgeIncCard_union_of_disjoint disjoint_sdiff_self_left, Finset.sdiff_union_of_subset hNM]

theorem edgeIncCard_sdiff_of_subset [DecidableEq E(G)] {M N : Finset E(G)}
    (hNM : N ⊆ M) (v : V(G)) :
    edgeIncCard G (M \ N) v = edgeIncCard G M v - edgeIncCard G N v := by
  have h := edgeIncCard_sdiff_add_of_subset hNM v
  omega

theorem edgeIncCard_mono {M N : Finset E(G)} (hMN : M ⊆ N) (v : V(G)) :
    edgeIncCard G M v ≤ edgeIncCard G N v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ hMN)

theorem edgeIncCard_eq_of_subset_of_forall {M N : Finset E(G)} (hNM : N ⊆ M)
    {v : V(G)} (hinc : ∀ e ∈ M, G.Inc e.val v.val → e ∈ N) :
    edgeIncCard G M v = edgeIncCard G N v := by
  classical
  simp only [edgeIncCard]
  refine congrArg Finset.card ?_
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨heM, hv⟩ ↦ ⟨hinc e heM hv, hv⟩, fun ⟨heN, hv⟩ ↦ ⟨hNM heN, hv⟩⟩

theorem edgeIncCard_le_card (G : Graph α β) (M : Finset E(G)) (v : V(G)) :
    edgeIncCard G M v ≤ M.card := by
  classical
  exact Finset.card_filter_le M _

@[simp]
theorem edgeIncCard_univ_eq_card_incidentEdges (G : Graph α β) [Fintype G.edgeSet] (v : V(G)) :
    edgeIncCard G Finset.univ v = (G.incidentEdges {v}).card := by
  classical
  rw [edgeIncCard]; refine congrArg Finset.card ?_
  ext e; simp [G.mem_incidentEdges]

/-- Handshaking identity for an edge subset `M` in a loopless multigraph: summing the `M`-degrees
over all actual vertices equals `2 * M.card`. -/
theorem sum_edgeIncCard_eq_two_mul_card [Fintype V(G)] [G.Loopless] (M : Finset E(G)) :
    ∑ v : V(G), edgeIncCard G M v = 2 * M.card := by
  classical
  have h_single (e : E(G)) : ∑ v : V(G), edgeIncCard G {e} v = 2 := by
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.property
    let u : V(G) := ⟨x, hxy.left_mem⟩; let w : V(G) := ⟨y, hxy.right_mem⟩
    have h_eq : ∀ v : V(G),
        edgeIncCard G {e} v = (if v = u then 1 else 0) + (if v = w then 1 else 0) :=
      fun v ↦ edgeIncCard_singleton_of_isLink hxy v
    simp_rw [h_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; simp
  have h_sum (v : V(G)) : edgeIncCard G M v = ∑ e ∈ M, edgeIncCard G {e} v := by
    rw [edgeIncCard_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [edgeIncCard_singleton]
  simp_rw [h_sum]; rw [Finset.sum_comm]
  simp_rw [h_single, Finset.sum_const, smul_eq_mul, mul_comm]

end IncidenceCard

section IntervalMatching

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- An `(l, b)`-matching (or interval matching) in `G` is a finite set `M` of actual edges such
that every actual vertex `v` is incident to between `l v` and `b v` edges of `M`. -/
def IsIntervalMatching (G : Graph α β) (l b : V(G) → ℕ) (M : Finset E(G)) : Prop :=
  ∀ v : V(G), l v ≤ edgeIncCard G M v ∧ edgeIncCard G M v ≤ b v

theorem isIntervalMatching_def (G : Graph α β) (l b : V(G) → ℕ) (M : Finset E(G)) :
    IsIntervalMatching G l b M ↔
      ∀ v : V(G), l v ≤ edgeIncCard G M v ∧ edgeIncCard G M v ≤ b v := Iff.rfl

theorem isIntervalMatching_mono_bounds {l l' b b' : V(G) → ℕ} {M : Finset E(G)}
    (hM : IsIntervalMatching G l b M) (hl : ∀ v, l' v ≤ l v) (hb : ∀ v, b v ≤ b' v) :
    IsIntervalMatching G l' b' M :=
  fun v ↦ ⟨(hl v).trans (hM v).1, (hM v).2.trans (hb v)⟩

@[simp]
theorem isIntervalMatching_zero_empty (G : Graph α β) (b : V(G) → ℕ) :
    IsIntervalMatching G 0 b ∅ := fun _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem IsIntervalMatching.le_bounds {l b : V(G) → ℕ} {M : Finset E(G)}
    (hM : IsIntervalMatching G l b M) (v : V(G)) : l v ≤ b v := (hM v).1.trans (hM v).2

theorem IsIntervalMatching.le_card_incidentEdges [Fintype G.edgeSet] {l b : V(G) → ℕ}
    {M : Finset E(G)} (hM : IsIntervalMatching G l b M) (v : V(G)) :
    l v ≤ (G.incidentEdges {v}).card := by
  rw [← edgeIncCard_univ_eq_card_incidentEdges]
  exact (hM v).1.trans (edgeIncCard_mono (Finset.subset_univ M) v)

/-- Necessary condition for the existence of an `(l, b)`-matching: every vertex `v` satisfies
`l v ≤ b v` and `l v ≤ (G.incidentEdges {v}).card`. -/
theorem forall_le_of_exists_isIntervalMatching [Fintype G.edgeSet] {l b : V(G) → ℕ}
    (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∀ v : V(G), l v ≤ b v ∧ l v ≤ (G.incidentEdges {v}).card :=
  fun v ↦ let ⟨_, hM⟩ := h; ⟨hM.le_bounds v, hM.le_card_incidentEdges v⟩

theorem isIntervalMatching_univ_iff (G : Graph α β) [Fintype G.edgeSet] (l b : V(G) → ℕ) :
    IsIntervalMatching G l b Finset.univ ↔
      ∀ v : V(G), l v ≤ (G.incidentEdges {v}).card ∧ (G.incidentEdges {v}).card ≤ b v := by
  simp [IsIntervalMatching]

/-- When upper bounds dominate vertex degrees, `G` admits an `(l, b)`-matching if and only if
`l v ≤ b v` and `l v ≤ (G.incidentEdges {v}).card` for every actual vertex `v`. -/
theorem exists_isIntervalMatching_iff_forall_le_of_card_le [Fintype G.edgeSet]
    {l b : V(G) → ℕ} (hb : ∀ v : V(G), (G.incidentEdges {v}).card ≤ b v) :
    (∃ M : Finset E(G), IsIntervalMatching G l b M) ↔
      ∀ v : V(G), l v ≤ b v ∧ l v ≤ (G.incidentEdges {v}).card := by
  refine ⟨forall_le_of_exists_isIntervalMatching, fun h ↦ ⟨Finset.univ, ?_⟩⟩
  exact (isIntervalMatching_univ_iff G l b).2 fun v ↦ ⟨(h v).2, hb v⟩

theorem IsIntervalMatching.sum_bounds_le [Fintype V(G)] [G.Loopless]
    {l b : V(G) → ℕ} {M : Finset E(G)} (hM : IsIntervalMatching G l b M) :
    ∑ v : V(G), l v ≤ 2 * M.card ∧ 2 * M.card ≤ ∑ v : V(G), b v := by
  rw [← sum_edgeIncCard_eq_two_mul_card]
  exact ⟨Finset.sum_le_sum fun v _ ↦ (hM v).1, Finset.sum_le_sum fun v _ ↦ (hM v).2⟩

/-- Decidability of `IsIntervalMatching G l b M` when vertex-edge incidence is decidable. -/
def decidableIsIntervalMatching [Fintype V(G)] [∀ e x, Decidable (G.Inc e x)]
    (l b : V(G) → ℕ) (M : Finset E(G)) : Decidable (IsIntervalMatching G l b M) :=
  decidable_of_iff
    (∀ v : V(G), l v ≤ (M.filter fun e ↦ G.Inc e.val v.val).card ∧
      (M.filter fun e ↦ G.Inc e.val v.val).card ≤ b v)
    (by simp only [IsIntervalMatching, edgeIncCard_def])

/-- Decidability of `(l, b)`-matching existence on finite graphs with decidable incidence. -/
def decidableExistsIsIntervalMatching [Fintype V(G)] [Fintype G.edgeSet]
    [∀ e x, Decidable (G.Inc e x)] (l b : V(G) → ℕ) :
    Decidable (∃ M : Finset E(G), IsIntervalMatching G l b M) :=
  let _ := decidableIsIntervalMatching (G := G) l b; Fintype.decidableExistsFintype

theorem finite_isIntervalMatching [Finite G.edgeSet] (l b : V(G) → ℕ) :
    {M : Finset E(G) | IsIntervalMatching G l b M}.Finite := by
  let _ := Fintype.ofFinite G.edgeSet; exact Set.finite_univ.subset (Set.subset_univ _)

end IntervalMatching

section Optimization

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Total real weight `∑ e ∈ M, w e` of a finite set of actual edges `M : Finset E(G)`. -/
def edgeWeightSum (G : Graph α β) (w : E(G) → ℝ) (M : Finset E(G)) : ℝ := ∑ e ∈ M, w e

theorem edgeWeightSum_def (G : Graph α β) (w : E(G) → ℝ) (M : Finset E(G)) :
    edgeWeightSum G w M = ∑ e ∈ M, w e := by rw [edgeWeightSum]

@[simp]
theorem edgeWeightSum_empty (G : Graph α β) (w : E(G) → ℝ) : edgeWeightSum G w ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem edgeWeightSum_singleton (G : Graph α β) (w : E(G) → ℝ) (e : E(G)) :
    edgeWeightSum G w {e} = w e := Finset.sum_singleton _ _

theorem edgeWeightSum_insert_of_notMem [DecidableEq E(G)] (w : E(G) → ℝ)
    {M : Finset E(G)} {e : E(G)} (he : e ∉ M) :
    edgeWeightSum G w (insert e M) = w e + edgeWeightSum G w M := Finset.sum_insert he

theorem edgeWeightSum_erase_of_mem [DecidableEq E(G)] (w : E(G) → ℝ)
    {M : Finset E(G)} {e : E(G)} (he : e ∈ M) :
    edgeWeightSum G w (M.erase e) = edgeWeightSum G w M - w e := Finset.sum_erase_eq_sub he

theorem edgeWeightSum_union_of_disjoint [DecidableEq E(G)] (w : E(G) → ℝ)
    {M N : Finset E(G)} (hMN : Disjoint M N) :
    edgeWeightSum G w (M ∪ N) = edgeWeightSum G w M + edgeWeightSum G w N := Finset.sum_union hMN

theorem edgeWeightSum_sdiff_of_subset [DecidableEq E(G)] (w : E(G) → ℝ)
    {M N : Finset E(G)} (hNM : N ⊆ M) :
    edgeWeightSum G w (M \ N) = edgeWeightSum G w M - edgeWeightSum G w N :=
  Finset.sum_sdiff_eq_sub hNM

theorem edgeWeightSum_const_one (G : Graph α β) (M : Finset E(G)) :
    edgeWeightSum G (fun _ ↦ 1) M = (M.card : ℝ) := by simp [edgeWeightSum]

private lemma exists_min_isIntervalMatching_image [Finite G.edgeSet] {γ : Type*} [LinearOrder γ]
    (l b : V(G) → ℕ) (f : Finset E(G) → γ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N → f M ≤ f N := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨M, hMS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun M ↦ IsIntervalMatching G l b M) f
    ⟨M₀, Finset.mem_filter.2 ⟨Finset.mem_univ M₀, hM₀⟩⟩
  exact ⟨M, (Finset.mem_filter.1 hMS).2,
    fun N hN ↦ hmin N (Finset.mem_filter.2 ⟨Finset.mem_univ N, hN⟩)⟩

private lemma exists_max_isIntervalMatching_image [Finite G.edgeSet] {γ : Type*} [LinearOrder γ]
    (l b : V(G) → ℕ) (f : Finset E(G) → γ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N → f N ≤ f M := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  obtain ⟨M₀, hM₀⟩ := h
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun M ↦ IsIntervalMatching G l b M) f
    ⟨M₀, Finset.mem_filter.2 ⟨Finset.mem_univ M₀, hM₀⟩⟩
  exact ⟨M, (Finset.mem_filter.1 hMS).2,
    fun N hN ↦ hmax N (Finset.mem_filter.2 ⟨Finset.mem_univ N, hN⟩)⟩

/-- Existence of a minimum-weight `(l, b)`-matching whenever at least one `(l, b)`-matching
exists. -/
theorem exists_minWeight_isIntervalMatching [Finite G.edgeSet]
    (l b : V(G) → ℕ) (w : E(G) → ℝ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N →
        edgeWeightSum G w M ≤ edgeWeightSum G w N :=
  exists_min_isIntervalMatching_image l b (edgeWeightSum G w) h

/-- Existence of a maximum-weight `(l, b)`-matching whenever at least one `(l, b)`-matching
exists. -/
theorem exists_maxWeight_isIntervalMatching [Finite G.edgeSet]
    (l b : V(G) → ℕ) (w : E(G) → ℝ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N →
        edgeWeightSum G w N ≤ edgeWeightSum G w M :=
  exists_max_isIntervalMatching_image l b (edgeWeightSum G w) h

/-- Existence of a minimum-cardinality `(l, b)`-matching whenever at least one `(l, b)`-matching
exists. -/
theorem exists_minCard_isIntervalMatching [Finite G.edgeSet]
    (l b : V(G) → ℕ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N → M.card ≤ N.card :=
  exists_min_isIntervalMatching_image l b Finset.card h

/-- Existence of a maximum-cardinality `(l, b)`-matching whenever at least one `(l, b)`-matching
exists. -/
theorem exists_maxCard_isIntervalMatching [Finite G.edgeSet]
    (l b : V(G) → ℕ) (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      ∀ N : Finset E(G), IsIntervalMatching G l b N → N.card ≤ M.card :=
  exists_max_isIntervalMatching_image l b Finset.card h

/-- Minimum cardinality of an `(l, b)`-matching in `G` (defaults to `0` if none exists). -/
noncomputable def minIntervalMatchingCard (G : Graph α β) (l b : V(G) → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = k}

/-- Maximum cardinality of an `(l, b)`-matching in `G` (defaults to `0` if none exists). -/
noncomputable def maxIntervalMatchingCard (G : Graph α β) (l b : V(G) → ℕ) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = k}

theorem minIntervalMatchingCard_def (G : Graph α β) (l b : V(G) → ℕ) :
    minIntervalMatchingCard G l b =
      sInf {k : ℕ | ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = k} := by
  rw [minIntervalMatchingCard]

theorem maxIntervalMatchingCard_def (G : Graph α β) (l b : V(G) → ℕ) :
    maxIntervalMatchingCard G l b =
      sSup {k : ℕ | ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = k} := by
  rw [maxIntervalMatchingCard]

theorem IsIntervalMatching.minIntervalMatchingCard_le {l b : V(G) → ℕ} {M : Finset E(G)}
    (hM : IsIntervalMatching G l b M) : minIntervalMatchingCard G l b ≤ M.card :=
  Nat.sInf_le ⟨M, hM, rfl⟩

theorem IsIntervalMatching.le_maxIntervalMatchingCard [Finite G.edgeSet] {l b : V(G) → ℕ}
    {M : Finset E(G)} (hM : IsIntervalMatching G l b M) :
    M.card ≤ maxIntervalMatchingCard G l b := by
  let _ := Fintype.ofFinite G.edgeSet
  exact le_csSup ⟨Fintype.card E(G), fun _ ⟨N, _, hk⟩ ↦ hk ▸ Finset.card_le_univ N⟩ ⟨M, hM, rfl⟩

theorem minIntervalMatchingCard_eq_card_iff {l b : V(G) → ℕ} {M : Finset E(G)}
    (hM : IsIntervalMatching G l b M) :
    minIntervalMatchingCard G l b = M.card ↔
      ∀ N : Finset E(G), IsIntervalMatching G l b N → M.card ≤ N.card := by
  refine ⟨fun heq N hN ↦ heq ▸ hN.minIntervalMatchingCard_le, fun hmin ↦ ?_⟩
  exact le_antisymm hM.minIntervalMatchingCard_le
    (le_csInf ⟨M.card, M, hM, rfl⟩ fun _ ⟨N, hN, hk⟩ ↦ hk ▸ hmin N hN)

theorem maxIntervalMatchingCard_eq_card_iff [Finite G.edgeSet] {l b : V(G) → ℕ}
    {M : Finset E(G)} (hM : IsIntervalMatching G l b M) :
    maxIntervalMatchingCard G l b = M.card ↔
      ∀ N : Finset E(G), IsIntervalMatching G l b N → N.card ≤ M.card := by
  refine ⟨fun heq N hN ↦ heq ▸ hN.le_maxIntervalMatchingCard, fun hmax ↦ ?_⟩
  exact le_antisymm (csSup_le ⟨M.card, M, hM, rfl⟩ fun _ ⟨N, hN, hk⟩ ↦ hk ▸ hmax N hN)
    hM.le_maxIntervalMatchingCard

theorem exists_isIntervalMatching_card_eq_min [Finite G.edgeSet] {l b : V(G) → ℕ}
    (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = minIntervalMatchingCard G l b :=
  let ⟨M, hM, hmin⟩ := exists_minCard_isIntervalMatching l b h
  ⟨M, hM, ((minIntervalMatchingCard_eq_card_iff hM).2 hmin).symm⟩

theorem exists_isIntervalMatching_card_eq_max [Finite G.edgeSet] {l b : V(G) → ℕ}
    (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧ M.card = maxIntervalMatchingCard G l b :=
  let ⟨M, hM, hmax⟩ := exists_maxCard_isIntervalMatching l b h
  ⟨M, hM, ((maxIntervalMatchingCard_eq_card_iff hM).2 hmax).symm⟩

end Optimization

section BoundedDegreeMinCard

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- State of a non-empty `B`/`A`-alternating trail starting at `v₀`. -/
private structure AltTrailState {α : Type*} {β : Type*} (G : Graph α β) [DecidableEq V(G)]
    (B A : Finset E(G)) (v₀ : V(G)) where
  vEnd : V(G)
  lastInB : Bool
  edgesB : Finset E(G)
  edgesA : Finset E(G)
  edgesB_subset : edgesB ⊆ B
  edgesA_subset : edgesA ⊆ A
  edgesB_nonempty : edgesB.Nonempty
  card_eq : if lastInB then edgesB.card = edgesA.card + 1 else edgesB.card = edgesA.card
  incCard_sub : ∀ w : V(G),
    (edgeIncCard G edgesB w : ℤ) - (edgeIncCard G edgesA w : ℤ) =
      (if w = v₀ then 1 else 0) +
        if lastInB then (if w = vEnd then 1 else 0) else -(if w = vEnd then 1 else 0)

private noncomputable def AltTrailState.single [DecidableEq V(G)] [G.Loopless]
    {B A : Finset E(G)} {v₀ : V(G)} (e : E(G)) (heB : e ∈ B) (heInc : G.Inc e.val v₀.val) :
    AltTrailState G B A v₀ :=
  let v₁ : V(G) := ⟨heInc.other, heInc.inc_other.vertex_mem⟩
  { vEnd := v₁
    lastInB := true
    edgesB := {e}
    edgesA := ∅
    edgesB_subset := Finset.singleton_subset_iff.2 heB
    edgesA_subset := Finset.empty_subset _
    edgesB_nonempty := Finset.singleton_nonempty e
    card_eq := by simp
    incCard_sub := fun w ↦ by
      have hlink : G.IsLink e.val v₀.val v₁.val := heInc.isLink_other
      rw [edgeIncCard_singleton_of_isLink hlink w, edgeIncCard_empty]
      simp }

private noncomputable def AltTrailState.extendA [DecidableEq V(G)] [DecidableEq E(G)]
    [G.Loopless] {B A : Finset E(G)} {v₀ : V(G)} (s : AltTrailState G B A v₀)
    (hlast : s.lastInB = true) (e : E(G)) (heA : e ∈ A) (heNot : e ∉ s.edgesA)
    (heInc : G.Inc e.val s.vEnd.val) : AltTrailState G B A v₀ :=
  let u : V(G) := ⟨heInc.other, heInc.inc_other.vertex_mem⟩
  { vEnd := u
    lastInB := false
    edgesB := s.edgesB
    edgesA := insert e s.edgesA
    edgesB_subset := s.edgesB_subset
    edgesA_subset := Finset.insert_subset_iff.2 ⟨heA, s.edgesA_subset⟩
    edgesB_nonempty := s.edgesB_nonempty
    card_eq := by
      have hc := s.card_eq
      simp only [hlast, ↓reduceIte] at hc
      simp [Finset.card_insert_of_notMem heNot, hc]
    incCard_sub := fun w ↦ by
      have hlink : G.IsLink e.val s.vEnd.val u.val := heInc.isLink_other
      have hsub := s.incCard_sub w
      simp only [hlast, ↓reduceIte] at hsub
      have h_ins : edgeIncCard G (insert e s.edgesA) w =
          edgeIncCard G s.edgesA w +
            ((if w = s.vEnd then 1 else 0) + (if w = u then 1 else 0)) := by
        rw [← Finset.union_singleton,
          edgeIncCard_union_of_disjoint (Finset.disjoint_singleton_right.2 heNot) w,
          edgeIncCard_singleton_of_isLink hlink w]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h_ins]; push_cast; omega }

private noncomputable def AltTrailState.extendB [DecidableEq V(G)] [DecidableEq E(G)]
    [G.Loopless] {B A : Finset E(G)} {v₀ : V(G)} (s : AltTrailState G B A v₀)
    (hlast : s.lastInB = false) (e : E(G)) (heB : e ∈ B) (heNot : e ∉ s.edgesB)
    (heInc : G.Inc e.val s.vEnd.val) : AltTrailState G B A v₀ :=
  let u : V(G) := ⟨heInc.other, heInc.inc_other.vertex_mem⟩
  { vEnd := u
    lastInB := true
    edgesB := insert e s.edgesB
    edgesA := s.edgesA
    edgesB_subset := Finset.insert_subset_iff.2 ⟨heB, s.edgesB_subset⟩
    edgesA_subset := s.edgesA_subset
    edgesB_nonempty := ⟨e, Finset.mem_insert_self e s.edgesB⟩
    card_eq := by
      have hc := s.card_eq
      simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hc
      simp [Finset.card_insert_of_notMem heNot, hc]
    incCard_sub := fun w ↦ by
      have hlink : G.IsLink e.val s.vEnd.val u.val := heInc.isLink_other
      have hsub := s.incCard_sub w
      simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hsub
      have h_ins : edgeIncCard G (insert e s.edgesB) w =
          edgeIncCard G s.edgesB w +
            ((if w = s.vEnd then 1 else 0) + (if w = u then 1 else 0)) := by
        rw [← Finset.union_singleton,
          edgeIncCard_union_of_disjoint (Finset.disjoint_singleton_right.2 heNot) w,
          edgeIncCard_singleton_of_isLink hlink w]
      simp only [↓reduceIte]
      rw [h_ins]; push_cast; omega }

private lemma exists_maximal_altTrailState [DecidableEq V(G)] [G.Loopless]
    {B A : Finset E(G)} {v₀ : V(G)} (s : AltTrailState G B A v₀) :
    ∃ t : AltTrailState G B A v₀,
      (t.lastInB = true → ∀ e ∈ A, G.Inc e.val t.vEnd.val → e ∈ t.edgesA) ∧
      (t.lastInB = false → ∀ e ∈ B, G.Inc e.val t.vEnd.val → e ∈ t.edgesB) := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : AltTrailState G B A v₀,
      (B.card - s.edgesB.card) + (A.card - s.edgesA.card) = n →
      ∃ t : AltTrailState G B A v₀,
        (t.lastInB = true → ∀ e ∈ A, G.Inc e.val t.vEnd.val → e ∈ t.edgesA) ∧
        (t.lastInB = false → ∀ e ∈ B, G.Inc e.val t.vEnd.val → e ∈ t.edgesB) from
    h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hn
    cases hlast : s.lastInB
    · by_cases hex : ∃ e ∈ B, G.Inc e.val s.vEnd.val ∧ e ∉ s.edgesB
      · obtain ⟨e, heB, heInc, heNot⟩ := hex
        let s' := s.extendB hlast e heB heNot heInc
        have hcard : s'.edgesB.card = s.edgesB.card + 1 := Finset.card_insert_of_notMem heNot
        have hle : s'.edgesB.card ≤ B.card := Finset.card_le_card s'.edgesB_subset
        refine ih _ ?_ s' rfl
        change (B.card - s'.edgesB.card) + (A.card - s.edgesA.card) < n
        rw [hcard]; omega
      · push Not at hex
        exact ⟨s, fun h ↦ by simp [hlast] at h, fun _ e heB heInc ↦ hex e heB heInc⟩
    · by_cases hex : ∃ e ∈ A, G.Inc e.val s.vEnd.val ∧ e ∉ s.edgesA
      · obtain ⟨e, heA, heInc, heNot⟩ := hex
        let s' := s.extendA hlast e heA heNot heInc
        have hcard : s'.edgesA.card = s.edgesA.card + 1 := Finset.card_insert_of_notMem heNot
        have hle : s'.edgesA.card ≤ A.card := Finset.card_le_card s'.edgesA_subset
        refine ih _ ?_ s' rfl
        change (B.card - s.edgesB.card) + (A.card - s'.edgesA.card) < n
        rw [hcard]; omega
      · push Not at hex
        exact ⟨s, fun _ e heA heInc ↦ hex e heA heInc, fun h ↦ by simp [hlast] at h⟩

private lemma isIntervalMatching_sdiff_union [DecidableEq V(G)] {l b : V(G) → ℕ}
    {N M' N'' : Finset E(G)} (hN : IsIntervalMatching G l b N)
    (hM' : IsIntervalMatching G l b M') (v₀ vEnd : V(G)) (c : ℤ) (hc : c = 1 ∨ c = -1)
    (h_inc : ∀ w : V(G), (edgeIncCard G N'' w : ℤ) =
      (edgeIncCard G N w : ℤ) - ((if w = v₀ then 1 else 0) + c * (if w = vEnd then 1 else 0)))
    (h_v₀ : edgeIncCard G M' v₀ < edgeIncCard G N v₀)
    (h_end : c * ((edgeIncCard G N vEnd : ℤ) - (edgeIncCard G M' vEnd : ℤ)) ≥
      c * (if vEnd = v₀ then 1 else 0) + 1) :
    IsIntervalMatching G l b N'' := by
  intro w
  have hw := h_inc w; have hNw := hN w; have hM'w := hM' w
  rcases hc with rfl | rfl <;>
    by_cases hwv₀ : w = v₀ <;> by_cases hwend : w = vEnd
  · subst hwv₀; obtain rfl : vEnd = w := hwend.symm
    simp only [↓reduceIte] at hw h_end; omega
  · subst hwv₀
    simp only [↓reduceIte, hwend, Ne.symm hwend] at hw h_end; omega
  · obtain rfl : vEnd = w := hwend.symm
    simp only [hwv₀, ↓reduceIte] at hw h_end; omega
  · simp only [hwv₀, hwend, ↓reduceIte] at hw h_end; omega
  · subst hwv₀; obtain rfl : vEnd = w := hwend.symm
    simp only [↓reduceIte] at hw h_end; omega
  · subst hwv₀
    simp only [↓reduceIte, hwend, Ne.symm hwend] at hw h_end; omega
  · obtain rfl : vEnd = w := hwend.symm
    simp only [hwv₀, ↓reduceIte] at hw h_end; omega
  · simp only [hwv₀, hwend, ↓reduceIte] at hw h_end; omega

private lemma exists_minCard_isIntervalMatching_degree_le_aux [DecidableEq E(G)] [G.Loopless]
    {l b : V(G) → ℕ} {M' : Finset E(G)} (hM' : IsIntervalMatching G l b M') :
    ∀ k : ℕ, ∀ N : Finset E(G),
      IsIntervalMatching G l b N →
      (∀ K : Finset E(G), IsIntervalMatching G l b K → N.card ≤ K.card) →
      (N \ M').card = k →
      ∃ N' : Finset E(G), IsIntervalMatching G l b N' ∧
        (∀ K : Finset E(G), IsIntervalMatching G l b K → N'.card ≤ K.card) ∧
        ∀ v : V(G), edgeIncCard G N' v ≤ edgeIncCard G M' v := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N hN hN_min hk
    by_cases hdeg : ∀ v : V(G), edgeIncCard G N v ≤ edgeIncCard G M' v
    · exact ⟨N, hN, hN_min, hdeg⟩
    push Not at hdeg
    obtain ⟨v₀, hv₀⟩ := hdeg
    let A : Finset E(G) := M' \ N
    let B : Finset E(G) := N \ M'
    have h_diff (w : V(G)) :
        (edgeIncCard G N w : ℤ) - (edgeIncCard G M' w : ℤ) =
          (edgeIncCard G B w : ℤ) - (edgeIncCard G A w : ℤ) := by
      have hA := edgeIncCard_sdiff_add_of_subset (Finset.inter_subset_left (s₁ := M') (s₂ := N)) w
      have hB := edgeIncCard_sdiff_add_of_subset (Finset.inter_subset_left (s₁ := N) (s₂ := M')) w
      rw [Finset.sdiff_inter_self_left] at hA hB
      rw [Finset.inter_comm N M'] at hB
      change edgeIncCard G A w + edgeIncCard G (M' ∩ N) w = edgeIncCard G M' w at hA
      change edgeIncCard G B w + edgeIncCard G (M' ∩ N) w = edgeIncCard G N w at hB
      zify at hA hB; omega
    have hv₀B : 0 < edgeIncCard G B v₀ := by have h0 := h_diff v₀; omega
    have hexB : ∃ e ∈ B, G.Inc e.val v₀.val := by
      rw [edgeIncCard_def] at hv₀B
      obtain ⟨e, he⟩ := Finset.card_pos.1 hv₀B
      exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
    obtain ⟨e₁, he₁B, he₁Inc⟩ := hexB
    obtain ⟨t, htB, htA⟩ :=
      exists_maximal_altTrailState (AltTrailState.single (A := A) e₁ he₁B he₁Inc)
    let N'' : Finset E(G) := (N \ t.edgesB) ∪ t.edgesA
    have htB_sub_N : t.edgesB ⊆ N := t.edgesB_subset.trans Finset.sdiff_subset
    have hdisj : Disjoint (N \ t.edgesB) t.edgesA := Finset.disjoint_left.2 fun e he1 he2 ↦
      (Finset.mem_sdiff.1 (t.edgesA_subset he2)).2 (Finset.mem_sdiff.1 he1).1
    have h_inc_N'' (w : V(G)) :
        (edgeIncCard G N'' w : ℤ) = (edgeIncCard G N w : ℤ) -
          ((edgeIncCard G t.edgesB w : ℤ) - (edgeIncCard G t.edgesA w : ℤ)) := by
      have h1 := edgeIncCard_union_of_disjoint hdisj w
      have h2 := edgeIncCard_sdiff_add_of_subset htB_sub_N w
      change edgeIncCard G N'' w = edgeIncCard G (N \ t.edgesB) w + edgeIncCard G t.edgesA w at h1
      omega
    have h_card_N'' :
        (N''.card : ℤ) = (N.card : ℤ) - (t.edgesB.card : ℤ) + (t.edgesA.card : ℤ) := by
      have h1 : N''.card = (N \ t.edgesB).card + t.edgesA.card :=
        Finset.card_union_of_disjoint hdisj
      have h2 : (N \ t.edgesB).card + t.edgesB.card = N.card :=
        Finset.card_sdiff_add_card_eq_card htB_sub_N
      omega
    cases hlast : t.lastInB
    · have ht_card := t.card_eq
      simp only [hlast, Bool.false_eq_true, ↓reduceIte] at ht_card
      have hN''_card : N''.card = N.card := by omega
      have hB_end : edgeIncCard G B t.vEnd = edgeIncCard G t.edgesB t.vEnd :=
        edgeIncCard_eq_of_subset_of_forall t.edgesB_subset (htA hlast)
      have hA_end : edgeIncCard G t.edgesA t.vEnd ≤ edgeIncCard G A t.vEnd :=
        edgeIncCard_mono t.edgesA_subset t.vEnd
      have h_end_le : (-1 : ℤ) * ((edgeIncCard G N t.vEnd : ℤ) - (edgeIncCard G M' t.vEnd : ℤ)) ≥
          (-1 : ℤ) * (if t.vEnd = v₀ then 1 else 0) + 1 := by
        have h1 := h_diff t.vEnd; have h2 := t.incCard_sub t.vEnd
        simp only [hlast, Bool.false_eq_true, ↓reduceIte] at h2; omega
      have hN'' : IsIntervalMatching G l b N'' := by
        refine isIntervalMatching_sdiff_union hN hM' v₀ t.vEnd (-1) (Or.inr rfl) (fun w ↦ ?_)
          hv₀ h_end_le
        have hw1 := h_inc_N'' w; have hw2 := t.incCard_sub w
        simp only [hlast, Bool.false_eq_true, ↓reduceIte] at hw2; omega
      have h_sdiff : N'' \ M' = (N \ M') \ t.edgesB := by
        ext e; simp only [N'', Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h1, heM'⟩ ↦ h1.elim (fun ⟨heN, heB⟩ ↦ ⟨⟨heN, heM'⟩, heB⟩)
          (fun heA ↦ absurd (Finset.mem_sdiff.1 (t.edgesA_subset heA)).1 heM'),
          fun ⟨⟨heN, heM'⟩, heB⟩ ↦ ⟨Or.inl ⟨heN, heB⟩, heM'⟩⟩
      have h_lt : (N'' \ M').card < k := by
        rw [h_sdiff, Finset.card_sdiff_of_subset t.edgesB_subset]
        have hpos : 0 < t.edgesB.card := Finset.card_pos.2 t.edgesB_nonempty
        have hleB : t.edgesB.card ≤ B.card := Finset.card_le_card t.edgesB_subset
        have hBk : B.card = k := hk
        omega
      exact ih _ h_lt N'' hN'' (fun K hK ↦ hN''_card ▸ hN_min K hK) rfl
    · have ht_card := t.card_eq
      simp only [hlast, ↓reduceIte] at ht_card
      have hN''_card : N''.card < N.card := by omega
      have hA_end : edgeIncCard G A t.vEnd = edgeIncCard G t.edgesA t.vEnd :=
        edgeIncCard_eq_of_subset_of_forall t.edgesA_subset (htB hlast)
      have hB_end : edgeIncCard G t.edgesB t.vEnd ≤ edgeIncCard G B t.vEnd :=
        edgeIncCard_mono t.edgesB_subset t.vEnd
      have h_end_ge : (1 : ℤ) * ((edgeIncCard G N t.vEnd : ℤ) - (edgeIncCard G M' t.vEnd : ℤ)) ≥
          (1 : ℤ) * (if t.vEnd = v₀ then 1 else 0) + 1 := by
        have h1 := h_diff t.vEnd; have h2 := t.incCard_sub t.vEnd
        simp only [hlast, ↓reduceIte] at h2; omega
      have hN'' : IsIntervalMatching G l b N'' := by
        refine isIntervalMatching_sdiff_union hN hM' v₀ t.vEnd 1 (Or.inl rfl) (fun w ↦ ?_)
          hv₀ h_end_ge
        have hw1 := h_inc_N'' w; have hw2 := t.incCard_sub w
        simp only [hlast, ↓reduceIte] at hw2; omega
      exact absurd (hN_min N'' hN'') (Nat.not_le_of_gt hN''_card)

/-- Given any `(l, b)`-matching `M'` of a finite loopless multigraph `G`, there exists a
minimum-cardinality `(l, b)`-matching `N'` of `G` whose vertex degrees are pointwise bounded
above by those of `M'` (`∀ v, edgeIncCard G N' v ≤ edgeIncCard G M' v`). -/
theorem exists_minCard_isIntervalMatching_degree_le [Finite G.edgeSet] [G.Loopless]
    {l b : V(G) → ℕ} {M' : Finset E(G)} (hM' : IsIntervalMatching G l b M') :
    ∃ N' : Finset E(G), IsIntervalMatching G l b N' ∧
      (∀ K : Finset E(G), IsIntervalMatching G l b K → N'.card ≤ K.card) ∧
      ∀ v : V(G), edgeIncCard G N' v ≤ edgeIncCard G M' v := by
  classical
  obtain ⟨N, hN, hN_min⟩ := exists_minCard_isIntervalMatching l b ⟨M', hM'⟩
  exact exists_minCard_isIntervalMatching_degree_le_aux hM' (N \ M').card N hN hN_min rfl

end BoundedDegreeMinCard

section AuxCapReduction

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Auxiliary multigraph obtained from `G` by adjoining, for each actual vertex `v : V(G)`, an
auxiliary vertex `Sum.inr v` joined to `Sum.inl v` by `b v - l v` parallel edges. -/
@[expose] def auxCapGraph (G : Graph α β) (l b : V(G) → ℕ) :
    Graph (V(G) ⊕ V(G)) (E(G) ⊕ (v : V(G)) × Fin (b v - l v)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | .inl e₀ => ∃ u w : V(G), G.IsLink e₀.val u.val w.val ∧ x = .inl u ∧ y = .inl w
    | .inr ⟨v, _⟩ => (x = .inl v ∧ y = .inr v) ∨ (x = .inr v ∧ y = .inl v)
  isLink_symm e _ := ⟨fun x y h ↦ by
    cases e with
    | inl e₀ =>
      obtain ⟨u, w, hlink, rfl, rfl⟩ := h
      exact ⟨w, u, hlink.symm, rfl, rfl⟩
    | inr vi =>
      rcases vi with ⟨v, i⟩
      exact h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    cases e with
    | inl e₀ =>
      obtain ⟨_, _, h1, rfl, rfl⟩ := h1; obtain ⟨_, _, h2, rfl, rfl⟩ := h2
      exact (h1.left_eq_or_eq h2).elim (fun h ↦ Or.inl (congrArg Sum.inl (Subtype.ext h)))
        (fun h ↦ Or.inr (congrArg Sum.inl (Subtype.ext h)))
    | inr vi =>
      rcases vi with ⟨v, i⟩
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    cases e with
    | inl e₀ =>
      obtain ⟨u, w, hlink⟩ := G.exists_isLink_of_mem_edgeSet e₀.property
      exact ⟨.inl ⟨u, hlink.left_mem⟩, .inl ⟨w, hlink.right_mem⟩,
        ⟨u, hlink.left_mem⟩, ⟨w, hlink.right_mem⟩, hlink, rfl, rfl⟩
    | inr vi => exact ⟨.inl vi.1, .inr vi.1, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

private instance instFiniteEdgeSetAuxCapGraph [Finite V(G)] [Finite G.edgeSet]
    (l b : V(G) → ℕ) : Finite (auxCapGraph G l b).edgeSet :=
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite G.edgeSet; Subtype.finite

@[simp] theorem vertexSet_auxCapGraph (G : Graph α β) (l b : V(G) → ℕ) :
    V(auxCapGraph G l b) = Set.univ := rfl

@[simp] theorem edgeSet_auxCapGraph (G : Graph α β) (l b : V(G) → ℕ) :
    E(auxCapGraph G l b) = Set.univ := rfl

@[simp]
theorem auxCapGraph_isLink_inl (G : Graph α β) (l b : V(G) → ℕ)
    (e : E(G)) (x y : V(G) ⊕ V(G)) :
    (auxCapGraph G l b).IsLink (.inl e) x y ↔
      ∃ u w : V(G), G.IsLink e.val u.val w.val ∧ x = .inl u ∧ y = .inl w := Iff.rfl

@[simp]
theorem auxCapGraph_isLink_inr (G : Graph α β) (l b : V(G) → ℕ)
    (v : V(G)) (i : Fin (b v - l v)) (x y : V(G) ⊕ V(G)) :
    (auxCapGraph G l b).IsLink (.inr ⟨v, i⟩) x y ↔
      (x = .inl v ∧ y = .inr v) ∨ (x = .inr v ∧ y = .inl v) := Iff.rfl

@[simp]
theorem auxCapGraph_inc_inl_inl (G : Graph α β) (l b : V(G) → ℕ) (e : E(G)) (v : V(G)) :
    (auxCapGraph G l b).Inc (.inl e) (.inl v) ↔ G.Inc e.val v.val :=
  ⟨fun ⟨_, _, _, hlink, hvu, _⟩ ↦ (Sum.inl.inj hvu) ▸ hlink.inc_left,
   fun ⟨w, hlink⟩ ↦ ⟨.inl ⟨w, hlink.right_mem⟩, v, ⟨w, hlink.right_mem⟩, hlink, rfl, rfl⟩⟩

@[simp]
theorem auxCapGraph_inc_inl_inr (G : Graph α β) (l b : V(G) → ℕ) (e : E(G)) (v : V(G)) :
    ¬ (auxCapGraph G l b).Inc (.inl e) (.inr v) := fun ⟨_, _, _, _, h, _⟩ ↦ by cases h

@[simp]
theorem auxCapGraph_inc_inr_inl (G : Graph α β) (l b : V(G) → ℕ)
    (v u : V(G)) (i : Fin (b v - l v)) :
    (auxCapGraph G l b).Inc (.inr ⟨v, i⟩) (.inl u) ↔ u = v :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ Sum.inl.inj h1) (fun ⟨h1, _⟩ ↦ by cases h1),
   fun h ↦ by subst h; exact ⟨.inr _, Or.inl ⟨rfl, rfl⟩⟩⟩

@[simp]
theorem auxCapGraph_inc_inr_inr (G : Graph α β) (l b : V(G) → ℕ)
    (v u : V(G)) (i : Fin (b v - l v)) :
    (auxCapGraph G l b).Inc (.inr ⟨v, i⟩) (.inr u) ↔ u = v :=
  ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ by cases h1) (fun ⟨h1, _⟩ ↦ Sum.inr.inj h1),
   fun h ↦ by subst h; exact ⟨.inl _, Or.inr ⟨rfl, rfl⟩⟩⟩

instance instLooplessAuxCapGraph [G.Loopless] (l b : V(G) → ℕ) :
    (auxCapGraph G l b).Loopless where
  not_isLoopAt e x h := by
    cases e with
    | inl e₀ =>
      obtain ⟨u, w, hlink, rfl, hwu⟩ := h
      exact hlink.ne (congrArg Subtype.val (Sum.inl.inj hwu))
    | inr vi =>
      rcases vi with ⟨v, i⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact False.elim (by cases h1.symm.trans h2)

/-- Lower degree bound on `auxCapGraph G l b`: `b v` on original vertices and `0` on twin
vertices. -/
def auxCapLower (G : Graph α β) (l b : V(G) → ℕ) (x : V(auxCapGraph G l b)) : ℕ :=
  match x.val with | .inl v => b v | .inr _ => 0

/-- Upper degree bound on `auxCapGraph G l b`: `b v` on original vertices and `b v - l v` on twin
vertices. -/
def auxCapUpper (G : Graph α β) (l b : V(G) → ℕ) (x : V(auxCapGraph G l b)) : ℕ :=
  match x.val with | .inl v => b v | .inr v => b v - l v

@[simp]
theorem auxCapLower_inl (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapLower G l b ⟨.inl v, Set.mem_univ _⟩ = b v := by rw [auxCapLower]

@[simp]
theorem auxCapLower_inr (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapLower G l b ⟨.inr v, Set.mem_univ _⟩ = 0 := by rw [auxCapLower]

@[simp]
theorem auxCapUpper_inl (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapUpper G l b ⟨.inl v, Set.mem_univ _⟩ = b v := by rw [auxCapUpper]

@[simp]
theorem auxCapUpper_inr (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    auxCapUpper G l b ⟨.inr v, Set.mem_univ _⟩ = b v - l v := by rw [auxCapUpper]

/-- Bipartiteness is preserved by `auxCapGraph`: placing `Sum.inl '' L ∪ Sum.inr '' R` on the left
and `Sum.inl '' R ∪ Sum.inr '' L` on the right yields a bipartition of `auxCapGraph G l b`. -/
theorem IsBipartition.auxCapGraph [DecidableEq V(G)] {L R : Finset V(G)}
    (hLR : G.IsBipartition L R) (l b : V(G) → ℕ) :
    (PaperLib.Graph.auxCapGraph G l b).IsBipartition
      ((L.map ⟨fun v ↦ ⟨.inl v, Set.mem_univ _⟩,
        fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩) ∪
        (R.map ⟨fun v ↦ ⟨.inr v, Set.mem_univ _⟩,
          fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩))
      ((R.map ⟨fun v ↦ ⟨.inl v, Set.mem_univ _⟩,
        fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩) ∪
        (L.map ⟨fun v ↦ ⟨.inr v, Set.mem_univ _⟩,
          fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩)) := by
  let inlV : V(G) ↪ V(PaperLib.Graph.auxCapGraph G l b) :=
    ⟨fun v ↦ ⟨.inl v, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)⟩
  let inrV : V(G) ↪ V(PaperLib.Graph.auxCapGraph G l b) :=
    ⟨fun v ↦ ⟨.inr v, Set.mem_univ _⟩, fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h)⟩
  change (PaperLib.Graph.auxCapGraph G l b).IsBipartition
    ((L.map inlV) ∪ (R.map inrV)) ((R.map inlV) ∪ (L.map inrV))
  have hdisj_lr (A B : Finset V(G)) : Disjoint (A.map inlV) (B.map inrV) := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hx1
    obtain ⟨w, _, hw⟩ := Finset.mem_map.1 hx2
    have hw' := congrArg Subtype.val hw; cases hw'
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨(Finset.disjoint_map inlV).2 hLR.disjoint, (hdisj_lr R R).symm⟩,
      ⟨hdisj_lr L L, (Finset.disjoint_map inrV).2 hLR.disjoint.symm⟩⟩
  · rintro ⟨x, hx⟩
    rcases x with v | v <;> rcases hLR.mem_or_mem v with hv | hv
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩))
  · rintro e ⟨x, hx⟩ ⟨y, hy⟩ hxy
    cases e with
    | inl e₀ =>
      obtain ⟨u, w, hlink, rfl, rfl⟩ := hxy
      rcases hLR.isLink hlink with ⟨huL, hwR⟩ | ⟨huR, hwL⟩
      · exact Or.inl ⟨Finset.mem_union_left _ (Finset.mem_map.2 ⟨u, huL, rfl⟩),
          Finset.mem_union_left _ (Finset.mem_map.2 ⟨w, hwR, rfl⟩)⟩
      · exact Or.inr ⟨Finset.mem_union_left _ (Finset.mem_map.2 ⟨u, huR, rfl⟩),
          Finset.mem_union_left _ (Finset.mem_map.2 ⟨w, hwL, rfl⟩)⟩
    | inr vi =>
      rcases vi with ⟨v, i⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hLR.mem_or_mem v with hv | hv
      · exact Or.inl ⟨Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)⟩
      · exact Or.inr ⟨Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)⟩
      · exact Or.inr ⟨Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩),
          Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)⟩
      · exact Or.inl ⟨Finset.mem_union_right _ (Finset.mem_map.2 ⟨v, hv, rfl⟩),
          Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hv, rfl⟩)⟩

private def auxInlEdge (G : Graph α β) (l b : V(G) → ℕ) :
    E(G) ↪ E(auxCapGraph G l b) where
  toFun e := ⟨.inl e, Set.mem_univ _⟩
  inj' _ _ h := Sum.inl.inj (congrArg Subtype.val h)

private def auxInrEdge (G : Graph α β) (l b : V(G) → ℕ) (v : V(G)) :
    Fin (b v - l v) ↪ E(auxCapGraph G l b) where
  toFun i := ⟨.inr ⟨v, i⟩, Set.mem_univ _⟩
  inj' _ _ h := eq_of_heq (Sigma.ext_iff.1 (Sum.inr.inj (congrArg Subtype.val h))).2

private def auxMatchingOfPair [Fintype V(G)] [DecidableEq V(G)] [DecidableEq E(G)]
    (l b : V(G) → ℕ) (M : Finset E(G))
    (F : ∀ v : V(G), Finset (Fin (b v - l v))) :
    Finset E(auxCapGraph G l b) :=
  (M.map (auxInlEdge G l b)) ∪
    Finset.univ.biUnion fun v : V(G) ↦ (F v).map (auxInrEdge G l b v)

private lemma disjoint_auxInl_auxInr (l b : V(G) → ℕ) (S : Finset E(G))
    (v : V(G)) (T : Finset (Fin (b v - l v))) :
    Disjoint (S.map (auxInlEdge G l b)) (T.map (auxInrEdge G l b v)) :=
  Finset.disjoint_left.2 fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨_, _, h⟩ := Finset.mem_map.1 h2
    exact False.elim (by cases congrArg Subtype.val h)

private lemma mem_auxMatchingOfPair_inl [Fintype V(G)] [DecidableEq V(G)] [DecidableEq E(G)]
    {l b : V(G) → ℕ} {M : Finset E(G)} {F : ∀ v : V(G), Finset (Fin (b v - l v))}
    (e : E(G)) :
    (⟨.inl e, Set.mem_univ _⟩ : E(auxCapGraph G l b)) ∈ auxMatchingOfPair l b M F ↔
      e ∈ M := by
  rw [auxMatchingOfPair, Finset.mem_union, Finset.mem_map, Finset.mem_biUnion]
  refine ⟨?_, fun he ↦ Or.inl ⟨e, he, rfl⟩⟩
  rintro (⟨e₀, he₀, h⟩ | ⟨v, _, hv⟩)
  · obtain rfl : e₀ = e := Sum.inl.inj (congrArg Subtype.val h); exact he₀
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hv
    exact False.elim (by cases congrArg Subtype.val hi)

private lemma mem_auxMatchingOfPair_inr [Fintype V(G)] [DecidableEq V(G)] [DecidableEq E(G)]
    {l b : V(G) → ℕ} {M : Finset E(G)} {F : ∀ v : V(G), Finset (Fin (b v - l v))}
    (v : V(G)) (i : Fin (b v - l v)) :
    (⟨.inr ⟨v, i⟩, Set.mem_univ _⟩ : E(auxCapGraph G l b)) ∈ auxMatchingOfPair l b M F ↔
      i ∈ F v := by
  rw [auxMatchingOfPair, Finset.mem_union, Finset.mem_map, Finset.mem_biUnion]
  refine ⟨?_, fun hi ↦ Or.inr ⟨v, Finset.mem_univ v, Finset.mem_map.2 ⟨i, hi, rfl⟩⟩⟩
  rintro (⟨e₀, _, he₀⟩ | ⟨u, _, hu⟩)
  · exact False.elim (by cases congrArg Subtype.val he₀)
  · obtain ⟨j, hj, huj⟩ := Finset.mem_map.1 hu
    have h1 := Sum.inr.inj (congrArg Subtype.val huj)
    obtain rfl : u = v := congrArg Sigma.fst h1
    obtain rfl : j = i := eq_of_heq (Sigma.ext_iff.1 h1).2
    exact hj

private lemma card_auxMatchingOfPair [Fintype V(G)] [DecidableEq V(G)] [DecidableEq E(G)]
    (l b : V(G) → ℕ) (M : Finset E(G)) (F : ∀ v : V(G), Finset (Fin (b v - l v))) :
    (auxMatchingOfPair l b M F).card = M.card + ∑ v : V(G), (F v).card := by
  have hdisj : Disjoint (M.map (auxInlEdge G l b))
      (Finset.univ.biUnion fun v : V(G) ↦ (F v).map (auxInrEdge G l b v)) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr fun v _ ↦ disjoint_auxInl_auxInr l b M v (F v)
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset V(G))
      fun v : V(G) ↦ (F v).map (auxInrEdge G l b v) := by
    intro u _ w _ huw
    refine Finset.disjoint_left.2 fun e he1 he2 ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 he1
    obtain ⟨j, _, hj⟩ := Finset.mem_map.1 he2
    exact huw (congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val hj))).symm
  rw [auxMatchingOfPair, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    Finset.card_biUnion hpw]
  simp only [Finset.card_map]

private lemma edgeIncCard_auxMatchingOfPair_inl [Fintype V(G)] [DecidableEq V(G)]
    [DecidableEq E(G)] (l b : V(G) → ℕ) (M : Finset E(G))
    (F : ∀ v : V(G), Finset (Fin (b v - l v))) (v : V(G)) :
    edgeIncCard (auxCapGraph G l b) (auxMatchingOfPair l b M F) ⟨.inl v, Set.mem_univ _⟩ =
      edgeIncCard G M v + (F v).card := by
  classical
  let M' := auxMatchingOfPair l b M F
  have h_eq : M'.filter (fun e ↦ (auxCapGraph G l b).Inc e.val (.inl v)) =
      ((M.filter fun e ↦ G.Inc e.val v.val).map (auxInlEdge G l b)) ∪
        ((F v).map (auxInrEdge G l b v)) := by
    ext ⟨e, he⟩
    rcases e with e₀ | ⟨u, i⟩ <;>
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_map] <;>
      constructor
    · rintro ⟨hM', hinc⟩
      exact Or.inl ⟨e₀, Finset.mem_filter.2 ⟨(mem_auxMatchingOfPair_inl e₀).1 hM',
        (auxCapGraph_inc_inl_inl G l b e₀ v).1 hinc⟩, rfl⟩
    · rintro (⟨e₁, he₁, h⟩ | ⟨i, _, hi⟩)
      · obtain rfl : e₁ = e₀ := Sum.inl.inj (congrArg Subtype.val h)
        rw [Finset.mem_filter] at he₁
        exact ⟨(mem_auxMatchingOfPair_inl e₁).2 he₁.1,
          (auxCapGraph_inc_inl_inl G l b e₁ v).2 he₁.2⟩
      · exact False.elim (by cases congrArg Subtype.val hi)
    · rintro ⟨hM', hinc⟩
      obtain rfl : v = u := (auxCapGraph_inc_inr_inl G l b u v i).1 hinc
      exact Or.inr ⟨i, (mem_auxMatchingOfPair_inr v i).1 hM', rfl⟩
    · rintro (⟨e₀, _, he₀⟩ | ⟨j, hjF, huj⟩)
      · exact False.elim (by cases congrArg Subtype.val he₀)
      · have h1 := Sum.inr.inj (congrArg Subtype.val huj)
        obtain rfl : v = u := congrArg Sigma.fst h1
        obtain rfl : j = i := eq_of_heq (Sigma.ext_iff.1 h1).2
        exact ⟨(mem_auxMatchingOfPair_inr v j).2 hjF,
          (auxCapGraph_inc_inr_inl G l b v v j).2 rfl⟩
  rw [edgeIncCard_def, edgeIncCard_def, h_eq,
    Finset.card_union_of_disjoint (disjoint_auxInl_auxInr l b _ v (F v)),
    Finset.card_map, Finset.card_map]

private lemma edgeIncCard_auxMatchingOfPair_inr [Fintype V(G)] [DecidableEq V(G)]
    [DecidableEq E(G)] (l b : V(G) → ℕ) (M : Finset E(G))
    (F : ∀ v : V(G), Finset (Fin (b v - l v))) (v : V(G)) :
    edgeIncCard (auxCapGraph G l b) (auxMatchingOfPair l b M F) ⟨.inr v, Set.mem_univ _⟩ =
      (F v).card := by
  classical
  let M' := auxMatchingOfPair l b M F
  have h_eq : M'.filter (fun e ↦ (auxCapGraph G l b).Inc e.val (.inr v)) =
      (F v).map (auxInrEdge G l b v) := by
    ext ⟨e, he⟩
    rcases e with e₀ | ⟨u, i⟩ <;> rw [Finset.mem_filter, Finset.mem_map]
    · exact ⟨fun ⟨_, hinc⟩ ↦ False.elim (auxCapGraph_inc_inl_inr G l b e₀ v hinc),
        fun ⟨_, _, hi⟩ ↦ False.elim (by cases congrArg Subtype.val hi)⟩
    · refine ⟨fun ⟨hM', hinc⟩ ↦ ?_, fun ⟨j, hjF, huj⟩ ↦ ?_⟩
      · obtain rfl : v = u := (auxCapGraph_inc_inr_inr G l b u v i).1 hinc
        exact ⟨i, (mem_auxMatchingOfPair_inr v i).1 hM', rfl⟩
      · have h1 := Sum.inr.inj (congrArg Subtype.val huj)
        obtain rfl : v = u := congrArg Sigma.fst h1
        obtain rfl : j = i := eq_of_heq (Sigma.ext_iff.1 h1).2
        exact ⟨(mem_auxMatchingOfPair_inr v j).2 hjF,
          (auxCapGraph_inc_inr_inr G l b v v j).2 rfl⟩
  rw [edgeIncCard_def, h_eq, Finset.card_map]

private lemma auxMatchingOfPair_decompose [Fintype V(G)] [DecidableEq V(G)]
    [DecidableEq E(G)] (l b : V(G) → ℕ) (M' : Finset E(auxCapGraph G l b)) :
    ∃ (M : Finset E(G)) (F : ∀ v : V(G), Finset (Fin (b v - l v))),
      M' = auxMatchingOfPair l b M F := by
  let M : Finset E(G) := M'.biUnion fun e ↦ match e.val with | .inl e₀ => {e₀} | .inr _ => ∅
  let F : ∀ v : V(G), Finset (Fin (b v - l v)) := fun v ↦
    Finset.univ.filter fun i ↦ (⟨.inr ⟨v, i⟩, Set.mem_univ _⟩ : E(auxCapGraph G l b)) ∈ M'
  have hM_mem (e₀ : E(G)) :
      e₀ ∈ M ↔ (⟨.inl e₀, Set.mem_univ _⟩ : E(auxCapGraph G l b)) ∈ M' := by
    rw [Finset.mem_biUnion]
    refine ⟨?_, fun heM' ↦ ⟨⟨.inl e₀, Set.mem_univ _⟩, heM', Finset.mem_singleton_self e₀⟩⟩
    rintro ⟨⟨e, he⟩, heM', h⟩
    rcases e with e₁ | ⟨v, i⟩
    · obtain rfl : e₀ = e₁ := Finset.mem_singleton.1 h; exact heM'
    · exact False.elim (Finset.notMem_empty e₀ h)
  refine ⟨M, F, ?_⟩
  ext ⟨e, he⟩
  rcases e with e₀ | ⟨v, i⟩
  · have h_eq : (⟨.inl e₀, he⟩ : E(auxCapGraph G l b)) = ⟨.inl e₀, Set.mem_univ _⟩ := rfl
    rw [h_eq, mem_auxMatchingOfPair_inl, hM_mem]
  · have h_eq : (⟨.inr ⟨v, i⟩, he⟩ : E(auxCapGraph G l b)) = ⟨.inr ⟨v, i⟩, Set.mem_univ _⟩ := rfl
    rw [h_eq, mem_auxMatchingOfPair_inr]
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_add_card_eq_sum_upper [Fintype V(G)] [DecidableEq V(G)]
    [DecidableEq E(G)] [G.Loopless] {l b : V(G) → ℕ}
    (M : Finset E(G)) (F : ∀ v : V(G), Finset (Fin (b v - l v)))
    (hdeg : ∀ v : V(G), edgeIncCard G M v + (F v).card = b v) :
    (auxMatchingOfPair l b M F).card + M.card = ∑ v : V(G), b v := by
  calc (auxMatchingOfPair l b M F).card + M.card
      = (M.card + ∑ v : V(G), (F v).card) + M.card := by rw [card_auxMatchingOfPair]
    _ = 2 * M.card + ∑ v : V(G), (F v).card := by ring
    _ = (∑ v : V(G), edgeIncCard G M v) + ∑ v : V(G), (F v).card := by
      rw [sum_edgeIncCard_eq_two_mul_card]
    _ = ∑ v : V(G), (edgeIncCard G M v + (F v).card) := Finset.sum_add_distrib.symm
    _ = ∑ v : V(G), b v := Finset.sum_congr rfl fun v _ ↦ hdeg v

private lemma auxCapGraph_isIntervalMatching_iff_pair [Fintype V(G)] [DecidableEq V(G)]
    [DecidableEq E(G)] {l b : V(G) → ℕ} (hlb : ∀ v : V(G), l v ≤ b v)
    (M : Finset E(G)) (F : ∀ v : V(G), Finset (Fin (b v - l v))) :
    IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b)
        (auxMatchingOfPair l b M F) ↔
      ∀ v : V(G), edgeIncCard G M v + (F v).card = b v := by
  refine ⟨fun h v ↦ ?_, fun h ⟨x, _⟩ ↦ ?_⟩
  · have hv := h ⟨.inl v, Set.mem_univ _⟩
    rw [auxCapLower_inl, auxCapUpper_inl, edgeIncCard_auxMatchingOfPair_inl] at hv; omega
  · rcases x with v | v
    · rw [auxCapLower_inl, auxCapUpper_inl, edgeIncCard_auxMatchingOfPair_inl]
      exact ⟨(h v).ge, (h v).le⟩
    · rw [auxCapLower_inr, auxCapUpper_inr, edgeIncCard_auxMatchingOfPair_inr]
      have hcard : (F v).card ≤ b v - l v := by simpa using Finset.card_le_univ (F v)
      have _ := hlb v; exact ⟨Nat.zero_le _, hcard⟩

private lemma isIntervalMatching_of_auxCapGraph_pair {l b : V(G) → ℕ}
    (hlb : ∀ v : V(G), l v ≤ b v) (M : Finset E(G))
    (F : ∀ v : V(G), Finset (Fin (b v - l v)))
    (hdeg : ∀ v : V(G), edgeIncCard G M v + (F v).card = b v) :
    IsIntervalMatching G l b M := fun v ↦ by
  have hcard : (F v).card ≤ b v - l v := by simpa using Finset.card_le_univ (F v)
  have h1 := hdeg v; have h2 := hlb v; omega

private lemma exists_twinFinset_of_isIntervalMatching {l b : V(G) → ℕ} {M : Finset E(G)}
    (hM : IsIntervalMatching G l b M) :
    ∃ F : ∀ v : V(G), Finset (Fin (b v - l v)),
      ∀ v : V(G), edgeIncCard G M v + (F v).card = b v := by
  refine ⟨fun v ↦ (Finset.univ : Finset (Fin (b v - edgeIncCard G M v))).map
    ⟨Fin.castLE (Nat.sub_le_sub_left (hM v).1 (b v)), fun _ _ h ↦ Fin.castLE_inj.1 h⟩,
    fun v ↦ ?_⟩
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hv := (hM v).2; omega

/-- Feasibility equivalence for the auxiliary capacity graph: when `∀ v, l v ≤ b v`, `G` admits an
`(l, b)`-matching if and only if `auxCapGraph G l b` admits an `(l*, b*)`-matching. -/
theorem exists_isIntervalMatching_auxCapGraph_iff [Finite V(G)]
    {l b : V(G) → ℕ} (hlb : ∀ v : V(G), l v ≤ b v) :
    (∃ M : Finset E(G), IsIntervalMatching G l b M) ↔
      ∃ M' : Finset E(auxCapGraph G l b),
        IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) M' := by
  classical
  let _ := Fintype.ofFinite V(G)
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun ⟨M', hM'⟩ ↦ ?_⟩
  · obtain ⟨F, hdeg⟩ := exists_twinFinset_of_isIntervalMatching hM
    exact ⟨auxMatchingOfPair l b M F, (auxCapGraph_isIntervalMatching_iff_pair hlb M F).2 hdeg⟩
  · obtain ⟨M, F, rfl⟩ := auxMatchingOfPair_decompose l b M'
    exact ⟨M, isIntervalMatching_of_auxCapGraph_pair hlb M F
      ((auxCapGraph_isIntervalMatching_iff_pair hlb M F).1 hM')⟩

/-- Any minimum-cardinality `(l, b)`-matching `M` of a finite loopless multigraph `G` maps to a
maximum-cardinality `(l*, b*)`-matching `M'` of `auxCapGraph G l b` with
`M'.card = (∑ v, b v) - M.card`. -/
theorem exists_maxCard_isIntervalMatching_auxCapGraph [Fintype V(G)] [G.Loopless]
    {l b : V(G) → ℕ} {M : Finset E(G)} (hM : IsIntervalMatching G l b M)
    (hmin : ∀ N : Finset E(G), IsIntervalMatching G l b N → M.card ≤ N.card) :
    ∃ M' : Finset E(auxCapGraph G l b),
      IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) M' ∧
      (∀ N' : Finset E(auxCapGraph G l b),
        IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) N' →
          N'.card ≤ M'.card) ∧
      M'.card = (∑ v : V(G), b v) - M.card := by
  classical
  obtain ⟨F, hdeg⟩ := exists_twinFinset_of_isIntervalMatching hM
  let M' := auxMatchingOfPair l b M F
  have hlb : ∀ v : V(G), l v ≤ b v := fun v ↦ hM.le_bounds v
  have hsum : M'.card + M.card = ∑ v : V(G), b v := card_add_card_eq_sum_upper M F hdeg
  refine ⟨M', (auxCapGraph_isIntervalMatching_iff_pair hlb M F).2 hdeg, fun N' hN' ↦ ?_, by omega⟩
  obtain ⟨N, F_N, rfl⟩ := auxMatchingOfPair_decompose l b N'
  have hdegN := (auxCapGraph_isIntervalMatching_iff_pair hlb N F_N).1 hN'
  have hsumN := card_add_card_eq_sum_upper N F_N hdegN
  have hle := hmin N (isIntervalMatching_of_auxCapGraph_pair hlb N F_N hdegN); omega

/-- Any maximum-cardinality `(l*, b*)`-matching `M'` of `auxCapGraph G l b` (when `∀ v, l v ≤ b v`)
projects to a minimum-cardinality `(l, b)`-matching `M` of `G` with
`M'.card = (∑ v, b v) - M.card`. -/
theorem exists_minCard_isIntervalMatching_of_auxCapGraph [Fintype V(G)] [G.Loopless]
    {l b : V(G) → ℕ} (hlb : ∀ v : V(G), l v ≤ b v) {M' : Finset E(auxCapGraph G l b)}
    (hM' : IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) M')
    (hmax : ∀ N' : Finset E(auxCapGraph G l b),
      IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) N' →
        N'.card ≤ M'.card) :
    ∃ M : Finset E(G), IsIntervalMatching G l b M ∧
      (∀ N : Finset E(G), IsIntervalMatching G l b N → M.card ≤ N.card) ∧
      M'.card = (∑ v : V(G), b v) - M.card := by
  classical
  obtain ⟨M, F, rfl⟩ := auxMatchingOfPair_decompose l b M'
  have hdeg := (auxCapGraph_isIntervalMatching_iff_pair hlb M F).1 hM'
  have hsum := card_add_card_eq_sum_upper M F hdeg
  refine ⟨M, isIntervalMatching_of_auxCapGraph_pair hlb M F hdeg, fun N hN ↦ ?_, by omega⟩
  obtain ⟨F_N, hdegN⟩ := exists_twinFinset_of_isIntervalMatching hN
  have hsumN := card_add_card_eq_sum_upper N F_N hdegN
  have hle := hmax _ ((auxCapGraph_isIntervalMatching_iff_pair hlb N F_N).2 hdegN); omega

/-- Reduction of minimum-cardinality `(l, b)`-matching on `G` to maximum-cardinality
`(l*, b*)`-matching on `auxCapGraph G l b`: `|M^*| = (∑ v, b v) - |M|`. -/
theorem minCard_intervalMatching_eq_maxCard [Fintype V(G)] [Finite G.edgeSet] [G.Loopless]
    {l b : V(G) → ℕ} (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    maxIntervalMatchingCard (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) =
      (∑ v : V(G), b v) - minIntervalMatchingCard G l b := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_minCard_isIntervalMatching l b h
  obtain ⟨M', hM', hmax, hcard⟩ := exists_maxCard_isIntervalMatching_auxCapGraph hM hmin
  rw [(minIntervalMatchingCard_eq_card_iff hM).2 hmin,
    (maxIntervalMatchingCard_eq_card_iff hM').2 hmax, hcard]

/-- Equivalent form of `PaperLib.Graph.minCard_intervalMatching_eq_maxCard` expressing the minimum
`(l, b)`-matching cardinality as `(∑ v, b v) - |M^*|`. -/
theorem minIntervalMatchingCard_eq_sub_maxCard [Fintype V(G)] [Finite G.edgeSet] [G.Loopless]
    {l b : V(G) → ℕ} (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    minIntervalMatchingCard G l b =
      (∑ v : V(G), b v) -
        maxIntervalMatchingCard (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_minCard_isIntervalMatching l b h
  have h1 := (minIntervalMatchingCard_eq_card_iff hM).2 hmin
  have h2 := minCard_intervalMatching_eq_maxCard h
  have hsum := hM.sum_bounds_le.2
  omega

/-- Witness-level correspondence between minimum-cardinality `(l, b)`-matchings of `G` and
maximum-cardinality `(l*, b*)`-matchings of `auxCapGraph G l b`. -/
theorem exists_minCard_and_maxCard_auxCapGraph [Fintype V(G)] [Finite G.edgeSet] [G.Loopless]
    {l b : V(G) → ℕ} (h : ∃ M : Finset E(G), IsIntervalMatching G l b M) :
    ∃ (M : Finset E(G)) (M' : Finset E(auxCapGraph G l b)),
      (IsIntervalMatching G l b M ∧
        ∀ N : Finset E(G), IsIntervalMatching G l b N → M.card ≤ N.card) ∧
      (IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) M' ∧
        ∀ N' : Finset E(auxCapGraph G l b),
          IsIntervalMatching (auxCapGraph G l b) (auxCapLower G l b) (auxCapUpper G l b) N' →
            N'.card ≤ M'.card) ∧
      M'.card = (∑ v : V(G), b v) - M.card := by
  classical
  obtain ⟨M, hM, hmin⟩ := exists_minCard_isIntervalMatching l b h
  obtain ⟨M', hM', hmax, hcard⟩ := exists_maxCard_isIntervalMatching_auxCapGraph hM hmin
  exact ⟨M, M', ⟨hM, hmin⟩, ⟨hM', hmax⟩, hcard⟩

end AuxCapReduction

section SimpleGraphBridge

/-- View a finite edge subset of `Graph.ofSimpleGraph G` as a `Finset (Sym2 V)`. -/
def toSimpleGraphEdgeFinset {V : Type u} (G : SimpleGraph V)
    (M : Finset E(Graph.ofSimpleGraph G)) : Finset (Sym2 V) :=
  M.map ⟨Subtype.val, Subtype.val_injective⟩

/-- View a `Finset (Sym2 V)` contained in `G.edgeSet` as a finite edge subset of
`Graph.ofSimpleGraph G`. -/
def ofSimpleGraphEdgeFinset {V : Type u} (G : SimpleGraph V) {M : Finset (Sym2 V)}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet) : Finset E(Graph.ofSimpleGraph G) :=
  M.attach.map ⟨fun e ↦ ⟨e.val, hM e.val e.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

@[simp]
theorem toSimpleGraphEdgeFinset_ofSimpleGraphEdgeFinset {V : Type u} (G : SimpleGraph V)
    {M : Finset (Sym2 V)} (hM : ∀ e ∈ M, e ∈ G.edgeSet) :
    toSimpleGraphEdgeFinset G (ofSimpleGraphEdgeFinset G hM) = M := by
  ext e
  simp only [toSimpleGraphEdgeFinset, ofSimpleGraphEdgeFinset, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨b, _, hab⟩, hae⟩ ↦ hae ▸ (congrArg Subtype.val hab ▸ b.property),
    fun he ↦ ⟨⟨e, hM e he⟩, ⟨⟨e, he⟩, Finset.mem_attach M ⟨e, he⟩, rfl⟩, rfl⟩⟩

/-- Vertex incidence counts in `Graph.ofSimpleGraph G` match simple-graph edge incidence counts. -/
theorem edgeIncCard_ofSimpleGraph {V : Type u} (G : SimpleGraph V) [DecidableEq V]
    (M : Finset E(Graph.ofSimpleGraph G)) (v : V) :
    edgeIncCard (Graph.ofSimpleGraph G) M ⟨v, Set.mem_univ v⟩ =
      ((toSimpleGraphEdgeFinset G M).filter fun e ↦ v ∈ e).card := by
  classical
  rw [edgeIncCard_def, toSimpleGraphEdgeFinset, Finset.filter_map, Finset.card_map]
  refine congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)
  have he : e.val ∈ G.edgeSet := e.property
  rw [inc_ofSimpleGraph]; simp [he]

/-- Real edge weight sums in `Graph.ofSimpleGraph G` match simple-graph edge weight sums. -/
theorem edgeWeightSum_ofSimpleGraph {V : Type u} (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (M : Finset E(Graph.ofSimpleGraph G)) :
    edgeWeightSum (Graph.ofSimpleGraph G) (fun e ↦ w e.val) M =
      ∑ e ∈ toSimpleGraphEdgeFinset G M, w e := by
  rw [edgeWeightSum, toSimpleGraphEdgeFinset, Finset.sum_map]; rfl

theorem isIntervalMatching_ofSimpleGraph_iff {V : Type u} (G : SimpleGraph V) [DecidableEq V]
    (l b : V → ℕ) (M : Finset E(Graph.ofSimpleGraph G)) :
    IsIntervalMatching (Graph.ofSimpleGraph G) (fun v ↦ l v.val) (fun v ↦ b v.val) M ↔
      ∀ v : V, l v ≤ ((toSimpleGraphEdgeFinset G M).filter fun e ↦ v ∈ e).card ∧
        ((toSimpleGraphEdgeFinset G M).filter fun e ↦ v ∈ e).card ≤ b v :=
  ⟨fun h v ↦ by simpa [edgeIncCard_ofSimpleGraph] using h ⟨v, Set.mem_univ v⟩,
    fun h ⟨v, _⟩ ↦ by simpa [edgeIncCard_ofSimpleGraph] using h v⟩

private lemma isIntervalMatching_ofSimpleGraphEdgeFinset {V : Type u} (G : SimpleGraph V)
    [DecidableEq V] {l b : V → ℕ} {K : Finset (Sym2 V)} (hK : ∀ e ∈ K, e ∈ G.edgeSet)
    (hKdeg : ∀ v : V, l v ≤ (K.filter fun e ↦ v ∈ e).card ∧
      (K.filter fun e ↦ v ∈ e).card ≤ b v) :
    IsIntervalMatching (Graph.ofSimpleGraph G) (fun v ↦ l v.val) (fun v ↦ b v.val)
      (ofSimpleGraphEdgeFinset G hK) := by
  rw [isIntervalMatching_ofSimpleGraph_iff, toSimpleGraphEdgeFinset_ofSimpleGraphEdgeFinset]
  exact hKdeg

/-- Simple-graph specialization of `exists_minCard_isIntervalMatching_degree_le` via
`Graph.ofSimpleGraph G`. -/
theorem exists_minCard_isIntervalMatching_degree_le_ofSimpleGraph {V : Type u}
    (G : SimpleGraph V) [Finite V] [DecidableEq V] {l b : V → ℕ} {M : Finset (Sym2 V)}
    (hM : ∀ e ∈ M, e ∈ G.edgeSet)
    (hdeg : ∀ v : V, l v ≤ (M.filter fun e ↦ v ∈ e).card ∧
      (M.filter fun e ↦ v ∈ e).card ≤ b v) :
    ∃ N : Finset (Sym2 V),
      (∀ e ∈ N, e ∈ G.edgeSet) ∧
      (∀ v : V, l v ≤ (N.filter fun e ↦ v ∈ e).card ∧ (N.filter fun e ↦ v ∈ e).card ≤ b v) ∧
      (∀ K : Finset (Sym2 V), (∀ e ∈ K, e ∈ G.edgeSet) →
        (∀ v : V, l v ≤ (K.filter fun e ↦ v ∈ e).card ∧ (K.filter fun e ↦ v ∈ e).card ≤ b v) →
        N.card ≤ K.card) ∧
      ∀ v : V, (N.filter fun e ↦ v ∈ e).card ≤ (M.filter fun e ↦ v ∈ e).card := by
  have : Finite (Graph.ofSimpleGraph G).edgeSet := Subtype.finite
  obtain ⟨N', hN', hmin, hle⟩ := exists_minCard_isIntervalMatching_degree_le
    (isIntervalMatching_ofSimpleGraphEdgeFinset G hM hdeg)
  refine ⟨toSimpleGraphEdgeFinset G N', fun e he ↦ ?_,
    (isIntervalMatching_ofSimpleGraph_iff G l b N').1 hN', fun K hK hKdeg ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨e', _, rfl⟩ := Finset.mem_map.1 he; exact e'.property
  · simpa [toSimpleGraphEdgeFinset, ofSimpleGraphEdgeFinset] using
      hmin _ (isIntervalMatching_ofSimpleGraphEdgeFinset G hK hKdeg)
  · simpa [edgeIncCard_ofSimpleGraph] using hle ⟨v, Set.mem_univ v⟩

end SimpleGraphBridge

section Witness

/-- Concrete 4-vertex, 6-edge loopless multigraph with parallel edges: edges `0, 1` join `0` and
`1`; edge `2` joins `1` and `2`; edges `3, 4` join `2` and `3`; edge `5` joins `0` and `3`. -/
private def parallelSquareGraph : Graph (Fin 4) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := match e with
    | 0 | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
    | 3 | 4 => (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
    | 5 => (x = 0 ∧ y = 3) ∨ (x = 3 ∧ y = 0)
  isLink_symm e _ := ⟨fun x y h ↦ by fin_cases e <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e x y z w h1 h2 := by
    fin_cases e <;> rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by
    fin_cases e <;> first
      | exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨2, 3, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, 3, Or.inl ⟨rfl, rfl⟩⟩,
    fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Finiteness of vertices of `parallelSquareGraph`. -/
private instance instFintypeParallelSquareGraphVertex : Fintype V(parallelSquareGraph) :=
  Fintype.ofEquiv (Fin 4) (Equiv.Set.univ (Fin 4)).symm

private instance instLooplessParallelSquareGraph : parallelSquareGraph.Loopless where
  not_isLoopAt e x h := by
    fin_cases e <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)

/-- `parallelSquareGraph` has parallel edges (`0` and `1` both join `0` and `1`), so it is not a
simple graph. -/
private theorem not_simple_parallelSquareGraph : ¬ parallelSquareGraph.Simple := fun h ↦
  absurd ((by simp [parallelSquareGraph] : parallelSquareGraph.IsLink 0 0 1).eq
    (by simp [parallelSquareGraph] : parallelSquareGraph.IsLink 1 0 1)) (by decide)

private def parallelSquareIncBool (e : Fin 6) (x : Fin 4) : Bool := match e with
  | 0 | 1 => x == 0 || x == 1 | 2 => x == 1 || x == 2
  | 3 | 4 => x == 2 || x == 3 | 5 => x == 0 || x == 3

private lemma parallelSquareGraph_inc_iff (e : Fin 6) (x : Fin 4) :
    parallelSquareGraph.Inc e x ↔ parallelSquareIncBool e x = true := by
  fin_cases e <;> fin_cases x <;> simp [Graph.Inc, parallelSquareGraph, parallelSquareIncBool]

private lemma parallelSquareGraph_edgeIncCard_eq
    (M : Finset E(parallelSquareGraph)) (v : V(parallelSquareGraph)) :
    edgeIncCard parallelSquareGraph M v =
      (M.filter fun e ↦ parallelSquareIncBool e.val v.val = true).card := by
  classical
  rw [edgeIncCard_def]
  exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ parallelSquareGraph_inc_iff e.val v.val)

/-- Uniform lower degree bound `1` on `parallelSquareGraph`. -/
private def parallelSquareLower : V(parallelSquareGraph) → ℕ := fun _ ↦ 1

/-- Uniform upper degree bound `2` on `parallelSquareGraph`. -/
private def parallelSquareUpper : V(parallelSquareGraph) → ℕ := fun _ ↦ 2

/-- Edge weight assignment on `parallelSquareGraph` distinguishing parallel twins (`w(0) = 3`,
`w(1) = 1`, `w(3) = 4`, `w(4) = 1`). -/
private def parallelSquareWeight : E(parallelSquareGraph) → ℝ := fun e ↦ match e.val with
  | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 1 | 5 => 5

/-- A 4-edge `(1, 2)`-matching in `parallelSquareGraph` using both pairs of parallel edges. -/
private def parallelSquareSuboptMatching : Finset E(parallelSquareGraph) :=
  {⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩, ⟨3, Set.mem_univ _⟩, ⟨4, Set.mem_univ _⟩}

/-- A 2-edge `(1, 2)`-matching in `parallelSquareGraph` using the cheaper parallel edges `1, 4`. -/
private def parallelSquareMinMatching : Finset E(parallelSquareGraph) :=
  {⟨1, Set.mem_univ _⟩, ⟨4, Set.mem_univ _⟩}

private lemma sum_parallelSquareLower :
    ∑ v : V(parallelSquareGraph), parallelSquareLower v = 4 := by
  rw [@Fintype.sum_equiv V(parallelSquareGraph) (Fin 4) ℕ _ _ _
    (Equiv.Set.univ (Fin 4)) parallelSquareLower (fun _ ↦ 1) (fun _ ↦ rfl)]; decide

private lemma sum_parallelSquareUpper :
    ∑ v : V(parallelSquareGraph), parallelSquareUpper v = 8 := by
  rw [@Fintype.sum_equiv V(parallelSquareGraph) (Fin 4) ℕ _ _ _
    (Equiv.Set.univ (Fin 4)) parallelSquareUpper (fun _ ↦ 2) (fun _ ↦ rfl)]; decide

private lemma parallelSquare_two_le_card {N : Finset E(parallelSquareGraph)}
    (hN : IsIntervalMatching parallelSquareGraph parallelSquareLower parallelSquareUpper N) :
    2 ≤ N.card := by
  have hsum := hN.sum_bounds_le.1; rw [sum_parallelSquareLower] at hsum; omega

private lemma parallelSquare_forall_vertex (P : V(parallelSquareGraph) → Prop) :
    (∀ i : Fin 4, P ⟨i, Set.mem_univ _⟩) → ∀ v, P v := fun h ⟨v, _⟩ ↦ h v

private theorem parallelSquareSuboptMatching_isIntervalMatching :
    IsIntervalMatching parallelSquareGraph
      parallelSquareLower parallelSquareUpper parallelSquareSuboptMatching :=
  parallelSquare_forall_vertex _ fun i ↦ by
    fin_cases i <;> rw [parallelSquareGraph_edgeIncCard_eq] <;> decide

private theorem parallelSquareMinMatching_isIntervalMatching :
    IsIntervalMatching parallelSquareGraph
      parallelSquareLower parallelSquareUpper parallelSquareMinMatching :=
  parallelSquare_forall_vertex _ fun i ↦ by
    fin_cases i <;> rw [parallelSquareGraph_edgeIncCard_eq] <;> decide

/-- Verification of `exists_minWeight_isIntervalMatching` on `parallelSquareGraph`: the minimum
weight of a `(1, 2)`-matching is `2`, achieved on the cheaper parallel edges `{1, 4}`. -/
private theorem parallelSquare_exists_minWeight_isIntervalMatching :
    ∃ M : Finset E(parallelSquareGraph),
      IsIntervalMatching parallelSquareGraph parallelSquareLower parallelSquareUpper M ∧
      edgeWeightSum parallelSquareGraph parallelSquareWeight M = 2 ∧
      ∀ N : Finset E(parallelSquareGraph),
        IsIntervalMatching parallelSquareGraph parallelSquareLower parallelSquareUpper N →
          edgeWeightSum parallelSquareGraph parallelSquareWeight M ≤
            edgeWeightSum parallelSquareGraph parallelSquareWeight N := by
  obtain ⟨M, hM, hmin⟩ := exists_minWeight_isIntervalMatching
    parallelSquareLower parallelSquareUpper parallelSquareWeight
    ⟨parallelSquareMinMatching, parallelSquareMinMatching_isIntervalMatching⟩
  have h_min_w : edgeWeightSum parallelSquareGraph
      parallelSquareWeight parallelSquareMinMatching = 2 := by
    rw [edgeWeightSum, parallelSquareMinMatching, Finset.sum_pair (by decide)]
    norm_num [parallelSquareWeight]
  have h_ge_two : ∀ N : Finset E(parallelSquareGraph),
      IsIntervalMatching parallelSquareGraph parallelSquareLower parallelSquareUpper N →
        2 ≤ edgeWeightSum parallelSquareGraph parallelSquareWeight N := by
    intro N hN
    have hw1 : ∀ e ∈ N, (1 : ℝ) ≤ parallelSquareWeight e := by
      rintro ⟨e, _⟩ _; fin_cases e <;> norm_num [parallelSquareWeight]
    calc (2 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast parallelSquare_two_le_card hN
      _ = ∑ _e ∈ N, (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ N, parallelSquareWeight e := Finset.sum_le_sum hw1
      _ = edgeWeightSum parallelSquareGraph parallelSquareWeight N := rfl
  exact ⟨M, hM, le_antisymm (h_min_w ▸ hmin _ parallelSquareMinMatching_isIntervalMatching)
    (h_ge_two M hM), hmin⟩

/-- Verification of `exists_minCard_isIntervalMatching_degree_le` on `parallelSquareGraph`: the
4-edge matching `parallelSquareSuboptMatching` dominates a 2-edge minimum-cardinality
`(1, 2)`-matching pointwise in vertex degree. -/
private theorem parallelSquare_exists_minCard_isIntervalMatching_degree_le :
    ∃ N' : Finset E(parallelSquareGraph),
      IsIntervalMatching parallelSquareGraph parallelSquareLower parallelSquareUpper N' ∧
      N'.card = 2 ∧ N'.card < parallelSquareSuboptMatching.card ∧
      ∀ v : V(parallelSquareGraph),
        edgeIncCard parallelSquareGraph N' v ≤
          edgeIncCard parallelSquareGraph parallelSquareSuboptMatching v := by
  obtain ⟨N', hN', hmin, hdeg⟩ :=
    exists_minCard_isIntervalMatching_degree_le parallelSquareSuboptMatching_isIntervalMatching
  have h_le : N'.card ≤ 2 :=
    (by decide : parallelSquareMinMatching.card = 2) ▸
      hmin _ parallelSquareMinMatching_isIntervalMatching
  have h_ge : 2 ≤ N'.card := parallelSquare_two_le_card hN'
  have hsub : parallelSquareSuboptMatching.card = 4 := by decide
  exact ⟨N', hN', le_antisymm h_le h_ge, by omega, hdeg⟩

/-- Verification of `minCard_intervalMatching_eq_maxCard` on `parallelSquareGraph`: minimum
`(1, 2)`-matching cardinality `2` reduces to maximum `(l*, b*)`-matching cardinality
`8 - 2 = 6` on `auxCapGraph`. -/
private theorem parallelSquare_minCard_intervalMatching_eq_maxCard :
    minIntervalMatchingCard parallelSquareGraph parallelSquareLower parallelSquareUpper = 2 ∧
      maxIntervalMatchingCard
        (auxCapGraph parallelSquareGraph parallelSquareLower parallelSquareUpper)
        (auxCapLower parallelSquareGraph parallelSquareLower parallelSquareUpper)
        (auxCapUpper parallelSquareGraph parallelSquareLower parallelSquareUpper) = 6 := by
  have hmin : minIntervalMatchingCard parallelSquareGraph
      parallelSquareLower parallelSquareUpper = 2 :=
    (minIntervalMatchingCard_eq_card_iff parallelSquareMinMatching_isIntervalMatching).2
      fun N hN ↦ (by decide : parallelSquareMinMatching.card = 2).symm ▸
        parallelSquare_two_le_card hN
  have hmax := minCard_intervalMatching_eq_maxCard
    ⟨parallelSquareMinMatching, parallelSquareMinMatching_isIntervalMatching⟩
  rw [hmin, sum_parallelSquareUpper] at hmax
  exact ⟨hmin, hmax⟩

end Witness

end PaperLib.Graph
