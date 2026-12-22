/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Reliability.Basic

/-!
# Deletion--Contraction, Real Reliability Roots, and Root Sets

This module develops deletion--contraction recurrences for the all-terminal reliability polynomial
on finite-edge multigraphs `Graph α β`, proves the Brown--Colbourn real-root localization theorem
and the Brown--DeGagné sign theorem at `q = -1` for simple graphs, and introduces the complex
reliability root sets `Graph.reliabilityRootSetMulti` and `SimpleGraph.reliabilityRootSetSimple`
together with two canonical open conjectures.

## Main declarations

* `Graph.Reliability.instFiniteEdgeSetDeleteEdges`,
  `Graph.Reliability.instFiniteEdgeSetContractEdges`,
  `Graph.Reliability.finite_vertexSet_of_connected`, `Graph.Reliability.nonloopEdgeSet`,
  `Graph.Reliability.ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one`: edge finiteness under
  deletion/contraction, vertex finiteness from connectedness, and the nonloop edge bound
  `|V(G)| ≤ |E_nl(G)| + 1`.
* `Graph.reliabilityPoly_delete_contract_singleton`, `Graph.reliability_delete_contract_singleton`,
  `Graph.reliabilityPoly_parallelBundle`, `Graph.reliability_parallelBundle`,
  `Graph.reliability_neg_one_deleteEdges_pair`: single-edge and parallel-bundle
  deletion--contraction recurrences and parallel-pair cancellation at `q = -1`.
* `Graph.Connected.reliability_sign_gt_one`, `Graph.Connected.reliability_sign_lt_neg_one`,
  `Graph.Connected.reliability_real_root_mem`, `SimpleGraph.Connected.reliability_real_root_mem`,
  `Graph.Connected.reliability_two_ne_zero`: Brown--Colbourn real-root localization in
  `[-1, 0) ∪ {1}` and nonvanishing at `q = 2`.
* `Graph.Connected.reliability_neg_one_sign_of_simple`,
  `SimpleGraph.Connected.reliability_neg_one_sign`,
  `SimpleGraph.Connected.reliability_neg_one_ne_zero`: Brown--DeGagné strict sign theorem and
  nonvanishing at `q = -1` for connected finite simple graphs.
* `Graph.reliabilityRootSetMulti`, `SimpleGraph.reliabilityRootSetSimple`,
  `Graph.neg_one_mem_reliabilityRootSetMulti`,
  `SimpleGraph.neg_one_notMem_reliabilityRootSetSimple`,
  `SimpleGraph.reliabilityRootSetSimple_ssubset_multi`,
  `SimpleGraph.one_mem_reliabilityRootSetSimple`, `Graph.two_notMem_reliabilityRootSetMulti`,
  `Graph.reliabilityRootSetMulti_inter_ofReal_subset`,
  `SimpleGraph.reliabilityRootSetSimple_inter_ofReal_subset`: root-set API, separation at `-1`,
  and real-axis localization.
* `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk`,
  `SimpleGraph.ReliabilityRootClosureSimpleEqMulti`: canonical open conjecture predicates with
  complete `n = 1, 2, 3` base cases and conditional closure criterion.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Graph Graph.Reliability

universe u v

namespace Graph

section FinitenessAndNonloopEdges

variable {α : Type u} {β : Type v}

namespace Reliability

/-- Deleting edges from a finite-edge multigraph yields a finite-edge multigraph. -/
scoped instance instFiniteEdgeSetDeleteEdges (G : Graph α β) [Finite E(G)] (D : Set β) :
    Finite E(G.deleteEdges D) := by
  rw [edgeSet_deleteEdges]; exact ((Set.toFinite E(G)).subset sdiff_subset).to_subtype

/-- Contracting edges in a finite-edge multigraph yields a finite-edge multigraph. -/
scoped instance instFiniteEdgeSetContractEdges (G : Graph α β) [Finite E(G)] (C : Set β) :
    Finite E(G.contractEdges C) := by
  rw [edgeSet_contractEdges]; exact ((Set.toFinite E(G)).subset sdiff_subset).to_subtype

/-- Every connected finite-edge multigraph has finitely many actual vertices. -/
theorem finite_vertexSet_of_connected {G : Graph α β} [Finite E(G)] (hG : G.Connected) :
    Finite V(G) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  choose u v huv using fun e : E(G) ↦ G.exists_isLink_of_mem_edgeSet e.property
  have hsub : V(G) ⊆ insert x₀ (⋃ e : E(G), ({u e, v e} : Set α)) := by
    intro w hw
    by_cases hwx : w = x₀
    · subst hwx; exact mem_insert _ _
    · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hw hx₀)
      cases p with
      | nil => exact (hwx rfl).elim
      | @cons _ y _ e he _ =>
        refine mem_insert_of_mem x₀ (mem_iUnion.mpr ⟨⟨e, he.edge_mem⟩, ?_⟩)
        rcases he.inc_left.eq_or_eq_of_isLink (huv ⟨e, he.edge_mem⟩) with hw_eq | hw_eq
        · exact hw_eq ▸ mem_insert _ _
        · exact hw_eq ▸ mem_insert_of_mem _ (mem_singleton _)
  exact (((finite_iUnion fun e : E(G) ↦
    (finite_singleton (v e)).insert (u e)).insert x₀).subset hsub).to_subtype

/-- The set of nonloop edges of a multigraph `G`, i.e., actual edges linking two distinct
vertices. -/
def nonloopEdgeSet (G : Graph α β) : Set β :=
  {e ∈ E(G) | ∃ x y, x ≠ y ∧ G.IsLink e x y}

/-- Definitional unfolding of `Graph.Reliability.nonloopEdgeSet`. -/
theorem nonloopEdgeSet_def (G : Graph α β) :
    nonloopEdgeSet G = {e ∈ E(G) | ∃ x y, x ≠ y ∧ G.IsLink e x y} := by rw [nonloopEdgeSet]

/-- Every nonloop edge belongs to `E(G)`. -/
theorem nonloopEdgeSet_subset_edgeSet (G : Graph α β) : nonloopEdgeSet G ⊆ E(G) := fun _ he ↦ he.1

/-- Membership characterization for `Graph.Reliability.nonloopEdgeSet`. -/
theorem mem_nonloopEdgeSet_iff {G : Graph α β} {e : β} :
    e ∈ nonloopEdgeSet G ↔ ∃ x y, x ≠ y ∧ G.IsLink e x y :=
  ⟨fun h ↦ h.2, fun ⟨x, y, hxy, hlink⟩ ↦ ⟨hlink.edge_mem, x, y, hxy, hlink⟩⟩

/-- An edge lies in `nonloopEdgeSet G` if and only if it lies in `E(G)` and is not a loop at
any vertex. -/
theorem mem_nonloopEdgeSet_iff_not_isLoopAt {G : Graph α β} {e : β} :
    e ∈ nonloopEdgeSet G ↔ e ∈ E(G) ∧ ∀ x, ¬ G.IsLoopAt e x := by
  constructor
  · rintro ⟨heE, x, y, hxy, hlink⟩
    exact ⟨heE, fun z hz ↦ hxy ((hz.eq_of_inc hlink.inc_left).symm.trans
      (hz.eq_of_inc hlink.inc_right))⟩
  · rintro ⟨heE, hno⟩
    obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet heE
    exact ⟨heE, x, y, fun hxy ↦ hno x (isLink_self_iff.mp (hxy ▸ hlink)), hlink⟩

/-- On a loopless multigraph, `nonloopEdgeSet` coincides with `E(G)`. -/
@[simp]
theorem nonloopEdgeSet_eq_edgeSet_of_loopless (G : Graph α β) [G.Loopless] :
    nonloopEdgeSet G = E(G) := by
  ext e; rw [mem_nonloopEdgeSet_iff_not_isLoopAt]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x ↦ G.not_isLoopAt e x⟩⟩

/-- For every connected finite-edge multigraph `G`, `V(G).ncard ≤ (nonloopEdgeSet G).ncard + 1`.
-/
theorem ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) :
    V(G).ncard ≤ (nonloopEdgeSet G).ncard + 1 := by
  let L : Set β := E(G) \ nonloopEdgeSet G
  have hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x} := fun e ⟨heE, hnl⟩ ↦ by
    rw [mem_nonloopEdgeSet_iff_not_isLoopAt] at hnl; push Not at hnl; exact ⟨heE, hnl heE⟩
  let H : Graph α β := G.deleteEdges L
  have hHconn : H.Connected := (connected_deleteEdges_iff_of_subset_loops hL).mp hG
  have hVfin : Finite V(H) := by
    have : Finite V(G) := finite_vertexSet_of_connected hG
    simpa [H] using this
  have hbound := @ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _ H hVfin inferInstance
  have hVH : V(H) = V(G) := by simp [H]
  have hEH : E(H) = nonloopEdgeSet G := by
    ext e; simp only [H, L, edgeSet_deleteEdges, mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨heE, h⟩ ↦ h heE, fun he ↦ ⟨nonloopEdgeSet_subset_edgeSet G he, fun _ ↦ he⟩⟩
  have hcomp : H.componentCount = 1 := componentCount_eq_one_iff.mpr hHconn
  rwa [hVH, hEH, hcomp] at hbound

end Reliability

end FinitenessAndNonloopEdges

section DeletionContraction

variable {α : Type u} {β : Type v}

private lemma reliabilityPoly_congr {G₁ G₂ : Graph α β} [Finite E(G₁)] [Finite E(G₂)]
    (h : G₁ = G₂) : G₁.reliabilityPoly = G₂.reliabilityPoly := by subst h; rfl

private theorem connected_contractEdges {G : Graph α β} (hG : G.Connected) (C : Set β) :
    (G.contractEdges C).Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  refine ⟨⟨G.contractProj C x₀, by rw [vertexSet_contractEdges]; exact ⟨x₀, hx₀, rfl⟩⟩,
    fun u v hu hv ↦ ?_⟩
  rw [vertexSet_contractEdges] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable hx hy)
  have hwalk : ∀ {a b : α}, G.Walk a b → b ∈ V(G) →
      (G.contractEdges C).Reachable (G.contractProj C a) (G.contractProj C b) := by
    intro a b w hb
    induction w with
    | nil => exact Reachable.refl (by rw [vertexSet_contractEdges]; exact ⟨_, hb, rfl⟩)
    | @cons r s _ e he _ ih =>
      by_cases heC : e ∈ C
      · rw [(G.contractProj_eq_iff_reachable_restrict he.left_mem).mpr
          (IsLink.reachable ((restrict_isLink ..).mpr ⟨heC, he⟩))]
        exact ih hb
      · have hlink : (G.contractEdges C).IsLink e (G.contractProj C r) (G.contractProj C s) := by
          rw [contractEdges_isLink]; exact ⟨r, s, he, heC, rfl, rfl⟩
        exact hlink.reachable.trans (ih hb)
  exact hwalk p hy

/-- A disconnected (or empty) finite-edge multigraph has zero reliability polynomial. -/
theorem reliabilityPoly_eq_zero_of_not_connected {G : Graph α β} [Finite E(G)]
    (hG : ¬ G.Connected) :
    G.reliabilityPoly = 0 := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  rw [G.reliabilityPoly_eq_sum hE₀]
  have hfilt :
      (E₀.powerset.filter fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) = ∅ := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false,
      not_and]
    intro _ hSconn; apply hG; rw [connected_iff_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hSconn.nonempty
    exact ⟨⟨x₀, by simpa using hx₀⟩, fun x y hx hy ↦
      (hSconn.reachable (by simpa using hx) (by simpa using hy)).mono restrict_le⟩
  rw [hfilt, Finset.sum_empty]

/-- Evaluating the reliability polynomial of a disconnected multigraph yields `0`. -/
theorem reliability_eq_zero_of_not_connected {G : Graph α β} [Finite E(G)]
    (hG : ¬ G.Connected) {R : Type*} [CommRing R] (q : R) :
    G.reliability q = 0 := by
  rw [reliability_def, reliabilityPoly_eq_zero_of_not_connected hG, Polynomial.eval₂_zero]

private theorem connected_restrict_iff_contractEdges_restrict {G : Graph α β} {C R : Set β}
    (hbridge : ∀ a b : α, a ∈ V(G) → G.contractProj C a = G.contractProj C b →
      (G.restrict R).Reachable a b) :
    (G.restrict R).Connected ↔ ((G.contractEdges C).restrict (R \ C)).Connected := by
  let K := G.contractEdges C; let π := G.contractProj C
  constructor
  · intro hR; rw [connected_iff_forall_reachable]
    obtain ⟨x₀, hx₀⟩ := hR.nonempty; have hx₀G : x₀ ∈ V(G) := by simpa using hx₀
    refine ⟨⟨π x₀, by rw [vertexSet_restrict, vertexSet_contractEdges]; exact ⟨x₀, hx₀G, rfl⟩⟩,
      fun u v hu hv ↦ ?_⟩
    rw [vertexSet_restrict, vertexSet_contractEdges] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hR.reachable (by simpa using hx) (by simpa using hy))
    have hwalk : ∀ {a b : α}, (G.restrict R).Walk a b → b ∈ V(G) →
        (K.restrict (R \ C)).Reachable (π a) (π b) := by
      intro a b w hb
      induction w with
      | nil =>
        exact Reachable.refl
          (by rw [vertexSet_restrict, vertexSet_contractEdges]; exact ⟨_, hb, rfl⟩)
      | @cons r s _ e he _ ih =>
        obtain ⟨heR, heG⟩ := he
        by_cases heC : e ∈ C
        · dsimp only [π]
          rw [(G.contractProj_eq_iff_reachable_restrict heG.left_mem).mpr
            (IsLink.reachable ((restrict_isLink ..).mpr ⟨heC, heG⟩))]
          exact ih hb
        · have hlink : (K.restrict (R \ C)).IsLink e (π r) (π s) := by
            rw [restrict_isLink, contractEdges_isLink]
            exact ⟨⟨heR, heC⟩, r, s, heG, heC, rfl, rfl⟩
          exact hlink.reachable.trans (ih hb)
    exact hwalk p hy
  · intro hK; rw [connected_iff_forall_reachable]
    obtain ⟨u₀, hu₀⟩ := hK.nonempty; rw [vertexSet_restrict, vertexSet_contractEdges] at hu₀
    obtain ⟨x₀, hx₀, -⟩ := hu₀
    refine ⟨⟨x₀, by simpa using hx₀⟩, fun x y hx hy ↦ ?_⟩
    have hxG : x ∈ V(G) := by simpa using hx
    have hyG : y ∈ V(G) := by simpa using hy
    have hrx : π x ∈ V(K.restrict (R \ C)) := by
      rw [vertexSet_restrict, vertexSet_contractEdges]; exact ⟨x, hxG, rfl⟩
    have hry : π y ∈ V(K.restrict (R \ C)) := by
      rw [vertexSet_restrict, vertexSet_contractEdges]; exact ⟨y, hyG, rfl⟩
    obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hK.reachable hrx hry)
    have hlift : ∀ {u v} (w : (K.restrict (R \ C)).Walk u v) {a b : α},
        a ∈ V(G) → b ∈ V(G) → π a = u → π b = v → (G.restrict R).Reachable a b := by
      intro u v w
      induction w with
      | nil => intro a b ha _ hau hbv; exact hbridge a b ha (hau.trans hbv.symm)
      | @cons u m v f hf _ ih =>
        intro a b ha hb hau hbv
        rw [restrict_isLink] at hf; obtain ⟨⟨hfR, -⟩, hfK⟩ := hf
        rw [contractEdges_isLink] at hfK; obtain ⟨x₁, y₁, hx₁y₁, -, hx₁u, hy₁m⟩ := hfK
        exact (hbridge a x₁ ha (hau.trans hx₁u.symm)).trans
          ((IsLink.reachable ((restrict_isLink ..).mpr ⟨hfR, hx₁y₁⟩)).trans
            (ih hx₁y₁.right_mem hb hy₁m hbv))
    exact hlift q hxG hyG rfl rfl

private theorem reliabilityPoly_split_bundle {G : Graph α β} [Finite E(G)] {B : Set β}
    (hBE : B ⊆ E(G))
    (hcon : ∀ S : Set β, S ⊆ E(G) → (S ∩ B).Nonempty →
      ((G.restrict S).Connected ↔ ((G.contractEdges B).restrict (S \ B)).Connected)) :
    G.reliabilityPoly =
      Polynomial.X ^ B.ncard * (G.deleteEdges B).reliabilityPoly +
        (1 - Polynomial.X ^ B.ncard) * (G.contractEdges B).reliabilityPoly := by
  classical
  let term : ℕ → Finset β → Polynomial ℤ := fun m S ↦ (1 - X) ^ S.card * X ^ (m - S.card)
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  let B₀ : Finset β := E₀.filter (· ∈ B)
  have hB₀ : (B₀ : Set β) = B := by
    ext e; simp only [B₀, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun heB ↦ ⟨by rw [← Finset.mem_coe, hE₀]; exact hBE heB, heB⟩⟩
  have hB₀_sub : B₀ ⊆ E₀ := Finset.filter_subset _ _
  have hBcard : B₀.card = B.ncard := by rw [← Set.ncard_coe_finset, hB₀]
  let E₁ : Finset β := E₀ \ B₀
  have hdisj : Disjoint E₁ B₀ := disjoint_sdiff_self_left
  have hE₀_card : E₀.card = E₁.card + B₀.card := by
    rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_of_subset hB₀_sub]
  have hE₁_del : (E₁ : Set β) = E(G.deleteEdges B) := by ext e; simp [E₁, hE₀, hB₀]
  have hE₁_con : (E₁ : Set β) = E(G.contractEdges B) := by ext e; simp [E₁, hE₀, hB₀]
  rw [G.reliabilityPoly_eq_sum hE₀, (G.deleteEdges B).reliabilityPoly_eq_sum hE₁_del,
    (G.contractEdges B).reliabilityPoly_eq_sum hE₁_con]
  change (∑ S ∈ E₀.powerset.filter fun S : Finset β ↦ (G.restrict (S : Set β)).Connected,
      term E₀.card S) = _
  rw [← Finset.sum_filter_add_sum_filter_not
    (E₀.powerset.filter fun S : Finset β ↦ (G.restrict (S : Set β)).Connected)
    (fun S ↦ S ∩ B₀ = ∅)]
  have hdel_res : ∀ S : Finset β, Disjoint S B₀ →
      (G.deleteEdges B).restrict (S : Set β) = G.restrict (S : Set β) := fun S hSB ↦ by
    refine Graph.ext (by simp) fun f x y ↦ ?_; simp only [restrict_isLink, deleteEdges_isLink]
    exact ⟨fun ⟨hfS, hfl, _⟩ ↦ ⟨hfS, hfl⟩, fun ⟨hfS, hfl⟩ ↦ ⟨hfS, hfl, fun hfB ↦
      Finset.disjoint_left.mp hSB hfS (by rw [← Finset.mem_coe, hB₀]; exact hfB)⟩⟩
  have hdel_eq :
      (∑ S ∈ (E₀.powerset.filter fun S : Finset β ↦
          (G.restrict (S : Set β)).Connected).filter (fun S ↦ S ∩ B₀ = ∅), term E₀.card S) =
      Polynomial.X ^ B.ncard *
        ∑ S ∈ E₁.powerset.filter
            (fun S : Finset β ↦ ((G.deleteEdges B).restrict (S : Set β)).Connected),
          term E₁.card S := by
    rw [← hBcard, Finset.mul_sum]
    refine Finset.sum_nbij' (fun S ↦ S) (fun S ↦ S) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun S hS ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hdisjSB := Finset.disjoint_iff_inter_eq_empty.mpr hS.2
      exact ⟨Finset.subset_sdiff.mpr ⟨hS.1.1, hdisjSB⟩, by simpa [hdel_res S hdisjSB] using hS.1.2⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      have hdisjSB := Finset.disjoint_of_subset_left hS.1 hdisj
      exact ⟨⟨hS.1.trans Finset.sdiff_subset, by simpa [hdel_res S hdisjSB] using hS.2⟩,
        Finset.disjoint_iff_inter_eq_empty.mp hdisjSB⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hle : S.card ≤ E₁.card := Finset.card_le_card
        (Finset.subset_sdiff.mpr ⟨hS.1.1, Finset.disjoint_iff_inter_eq_empty.mpr hS.2⟩)
      dsimp only [term]
      rw [show E₀.card - S.card = B₀.card + (E₁.card - S.card) by omega, pow_add]; ring
  let P₁ := E₁.powerset.filter
    fun S₁ : Finset β ↦ ((G.contractEdges B).restrict (S₁ : Set β)).Connected
  let B₁ := B₀.powerset.erase ∅
  have hcon_eq :
      (∑ S ∈ (E₀.powerset.filter fun S : Finset β ↦
          (G.restrict (S : Set β)).Connected).filter (fun S ↦ ¬ S ∩ B₀ = ∅), term E₀.card S) =
      (1 - Polynomial.X ^ B.ncard) * ∑ S ∈ P₁, term E₁.card S := by
    have hbij :
        (∑ S ∈ (E₀.powerset.filter fun S : Finset β ↦
            (G.restrict (S : Set β)).Connected).filter (fun S ↦ ¬ S ∩ B₀ = ∅), term E₀.card S) =
        ∑ p ∈ P₁ ×ˢ B₁, term E₁.card p.1 * term B₀.card p.2 := by
      refine Finset.sum_nbij' (fun S ↦ (S \ B₀, S ∩ B₀)) (fun p ↦ p.1 ∪ p.2)
        (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ Finset.sdiff_union_inter S B₀)
        (fun p hp ↦ ?_) (fun S hS ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_product, Finset.mem_erase,
          P₁, B₁] at hS ⊢
        have hSB : ((S : Set β) ∩ B).Nonempty := by
          rw [← hB₀, ← Finset.coe_inter]
          exact Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp hS.2)
        refine ⟨⟨Finset.sdiff_subset_sdiff hS.1.1 Subset.rfl, ?_⟩,
          ⟨hS.2, Finset.inter_subset_right⟩⟩
        rw [show ((S \ B₀ : Finset β) : Set β) = (S : Set β) \ B by rw [Finset.coe_sdiff, hB₀]]
        exact (hcon _ (hE₀ ▸ Finset.coe_subset.mpr hS.1.1) hSB).mp hS.1.2
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
          P₁, B₁] at hp ⊢
        have hsub := Finset.union_subset (hp.1.1.trans Finset.sdiff_subset) (hp.2.2.trans hB₀_sub)
        have hdisj1 := Finset.disjoint_of_subset_left hp.1.1 hdisj
        have hinter : (p.1 ∪ p.2) ∩ B₀ = p.2 := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨he, heB⟩ ↦ he.resolve_left (Finset.disjoint_right.mp hdisj1 heB),
            fun he ↦ ⟨Or.inr he, hp.2.2 he⟩⟩
        have hdiff : ((p.1 ∪ p.2 : Finset β) : Set β) \ B = (p.1 : Set β) := by
          rw [← hB₀, ← Finset.coe_sdiff]; congr 1
          rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj1,
            Finset.sdiff_eq_empty_iff_subset.mpr hp.2.2, Finset.union_empty]
        have hSB : (((p.1 ∪ p.2 : Finset β) : Set β) ∩ B).Nonempty := by
          rw [← hB₀, ← Finset.coe_inter, hinter]
          exact Finset.coe_nonempty.mpr (Finset.ne_empty_iff_nonempty.mp hp.2.1)
        have hconn' := hp.1.2; rw [← hdiff] at hconn'
        exact ⟨⟨hsub, (hcon _ (hE₀ ▸ Finset.coe_subset.mpr hsub) hSB).mpr hconn'⟩,
          by rw [hinter]; exact hp.2.1⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase,
          P₁, B₁] at hp
        have hdisj1 := Finset.disjoint_of_subset_left hp.1.1 hdisj
        ext x
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_right fun hx2 ↦ hxB (hp.2.2 hx2),
            fun hx ↦ ⟨Or.inl hx, Finset.disjoint_left.mp hdisj1 hx⟩⟩
        · simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxB⟩ ↦ hx.resolve_left fun hx1 ↦ Finset.disjoint_left.mp hdisj1 hx1 hxB,
            fun hx ↦ ⟨Or.inr hx, hp.2.2 hx⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        have hcardS : S.card = (S \ B₀).card + (S ∩ B₀).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter S B₀),
            Finset.sdiff_union_inter]
        have hle₁ : (S \ B₀).card ≤ E₁.card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hS.1.1 Subset.rfl)
        have hle₂ : (S ∩ B₀).card ≤ B₀.card := Finset.card_le_card Finset.inter_subset_right
        dsimp only [term]
        rw [show E₀.card - S.card = (E₁.card - (S \ B₀).card) + (B₀.card - (S ∩ B₀).card) by omega,
          hcardS, pow_add, pow_add]; ring
    have hprod : (∑ p ∈ P₁ ×ˢ B₁, term E₁.card p.1 * term B₀.card p.2) =
        (∑ T ∈ B₁, term B₀.card T) * ∑ S₁ ∈ P₁, term E₁.card S₁ := by
      rw [Finset.sum_product, mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_; dsimp only; rw [← Finset.mul_sum]
    have hB₁_sum : (∑ T ∈ B₁, term B₀.card T) = 1 - (Polynomial.X : Polynomial ℤ) ^ B.ncard := by
      have hsum := Finset.sum_pow_mul_eq_add_pow (1 - (Polynomial.X : Polynomial ℤ)) Polynomial.X B₀
      have hadd_erase :=
        Finset.add_sum_erase B₀.powerset (term B₀.card) (Finset.empty_mem_powerset B₀)
      simp only [sub_add_cancel, one_pow] at hsum
      simp only [term, Finset.card_empty, pow_zero, Nat.sub_zero, one_mul] at hadd_erase
      rw [← hBcard]; exact eq_sub_of_add_eq' (hadd_erase.trans hsum)
    rw [hbij, hprod, hB₁_sum]
  rw [hdel_eq, hcon_eq]

/-- **Single-Edge Deletion--Contraction**: for any finite-edge multigraph `G` and any edge
`e ∈ E(G)`,
`R(G; X) = X * R(G \ {e}; X) + (1 - X) * R(G / {e}; X)`. -/
theorem reliabilityPoly_delete_contract_singleton {G : Graph α β} [Finite E(G)] {e : β}
    (he : e ∈ E(G)) :
    G.reliabilityPoly =
      Polynomial.X * (G.deleteEdges {e}).reliabilityPoly +
        (1 - Polynomial.X) * (G.contractEdges {e}).reliabilityPoly := by
  have hsplit := G.reliabilityPoly_split_bundle (singleton_subset_iff.mpr he) fun S _ hSB ↦ by
    have heS : e ∈ S := by obtain ⟨f, hfS, hf⟩ := hSB; rwa [mem_singleton_iff.mp hf] at hfS
    exact connected_restrict_iff_contractEdges_restrict fun a b ha hproj ↦
      ((G.contractProj_eq_iff_reachable_restrict ha).mp hproj).mono
        (G.restrict_mono_right (singleton_subset_iff.mpr heS))
  simpa using hsplit

/-- Ring-evaluation form of `Graph.reliabilityPoly_delete_contract_singleton`. -/
theorem reliability_delete_contract_singleton {G : Graph α β} [Finite E(G)] {e : β}
    (he : e ∈ E(G)) {R : Type*} [CommRing R] (q : R) :
    G.reliability q =
      q * (G.deleteEdges {e}).reliability q +
        (1 - q) * (G.contractEdges {e}).reliability q := by
  rw [reliability_def, reliabilityPoly_delete_contract_singleton he]; simp [reliability_def]

private theorem contractProj_eq_iff_of_parallelBundle {G : Graph α β} {u v : α}
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {e ∈ E(G) | G.IsLink e u v} x =
      G.contractProj {e ∈ E(G) | G.IsLink e u v} y ↔
      x = y ∨ (x ∈ ({u, v} : Set α) ∧ y ∈ ({u, v} : Set α)) := by
  let B : Set β := {e ∈ E(G) | G.IsLink e u v}
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  constructor
  · intro hr; obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    have hstep : ∀ {p q : α} (w : (G.restrict B).Walk p q),
        (p ∈ ({u, v} : Set α) ∧ q ∈ ({u, v} : Set α)) ∨ p = q := by
      intro p q w
      induction w with
      | nil => exact Or.inr rfl
      | @cons r s _ f hf _ ih' =>
        have hr_uv : r ∈ ({u, v} : Set α) := by
          rcases hf.2.eq_and_eq_or_eq_and_eq hf.1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        have hs_uv : s ∈ ({u, v} : Set α) := by
          rcases hf.2.eq_and_eq_or_eq_and_eq hf.1.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rcases ih' with ⟨_, ht⟩ | rfl; exacts [Or.inl ⟨hr_uv, ht⟩, Or.inl ⟨hr_uv, hs_uv⟩]
    rcases hstep p with h | rfl; exacts [Or.inr h, Or.inl rfl]
  · rintro (rfl | ⟨hx_uv, hy_uv⟩)
    · exact Reachable.refl (by simpa using hx)
    · obtain ⟨e₀, he₀E, he₀⟩ := hB
      simp only [mem_insert_iff, mem_singleton_iff] at hx_uv hy_uv
      rcases hx_uv with rfl | rfl <;> rcases hy_uv with rfl | rfl
      · exact Reachable.refl (by simpa using he₀.left_mem)
      · exact IsLink.reachable (e := e₀) ((restrict_isLink ..).mpr ⟨⟨he₀E, he₀⟩, he₀⟩)
      · exact IsLink.reachable (e := e₀) ((restrict_isLink ..).mpr ⟨⟨he₀E, he₀⟩, he₀.symm⟩)
      · exact Reachable.refl (by simpa using he₀.right_mem)

private theorem reachable_restrict_of_parallelBundle_nonempty {G : Graph α β} {u v : α}
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) {R : Set β}
    (hRB : (R ∩ {e ∈ E(G) | G.IsLink e u v}).Nonempty) {a b : α} (ha : a ∈ V(G))
    (hproj : G.contractProj {e ∈ E(G) | G.IsLink e u v} a =
      G.contractProj {e ∈ E(G) | G.IsLink e u v} b) :
    (G.restrict R).Reachable a b := by
  rcases (contractProj_eq_iff_of_parallelBundle hB ha).mp hproj with rfl | ⟨ha_uv, hb_uv⟩
  · exact Reachable.refl (by simpa using ha)
  · obtain ⟨e₀, he₀R, -, he₀⟩ := hRB
    simp only [mem_insert_iff, mem_singleton_iff] at ha_uv hb_uv
    rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
    · exact Reachable.refl (by simpa using he₀.left_mem)
    · exact IsLink.reachable (e := e₀) ((restrict_isLink ..).mpr ⟨he₀R, he₀⟩)
    · exact IsLink.reachable (e := e₀) ((restrict_isLink ..).mpr ⟨he₀R, he₀.symm⟩)
    · exact Reachable.refl (by simpa using he₀.right_mem)

/-- **Parallel-Bundle Deletion--Contraction**: for a finite-edge multigraph `G`, vertices
`u, v`, and nonempty parallel edge bundle `B := {e ∈ E(G) | G.IsLink e u v}`,
`R(G; X) = X ^ B.ncard * R(G \ B; X) + (1 - X ^ B.ncard) * R(G / B; X)`. -/
theorem reliabilityPoly_parallelBundle {G : Graph α β} [Finite E(G)] {u v : α}
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) :
    G.reliabilityPoly =
      Polynomial.X ^ ({e ∈ E(G) | G.IsLink e u v}).ncard *
        (G.deleteEdges {e ∈ E(G) | G.IsLink e u v}).reliabilityPoly +
      (1 - Polynomial.X ^ ({e ∈ E(G) | G.IsLink e u v}).ncard) *
        (G.contractEdges {e ∈ E(G) | G.IsLink e u v}).reliabilityPoly :=
  G.reliabilityPoly_split_bundle (fun _ he ↦ he.1) fun _ _ hSB ↦
    connected_restrict_iff_contractEdges_restrict fun _ _ ha hproj ↦
      reachable_restrict_of_parallelBundle_nonempty hB hSB ha hproj

/-- Ring-evaluation form of `Graph.reliabilityPoly_parallelBundle`. -/
theorem reliability_parallelBundle {G : Graph α β} [Finite E(G)] {u v : α}
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) {R : Type*} [CommRing R] (q : R) :
    G.reliability q =
      q ^ ({e ∈ E(G) | G.IsLink e u v}).ncard *
        (G.deleteEdges {e ∈ E(G) | G.IsLink e u v}).reliability q +
      (1 - q ^ ({e ∈ E(G) | G.IsLink e u v}).ncard) *
        (G.contractEdges {e ∈ E(G) | G.IsLink e u v}).reliability q := by
  rw [reliability_def, reliabilityPoly_parallelBundle hB]; simp [reliability_def]

private theorem contractProj_eq_iff_swap {G : Graph α β} {e₁ e₂ : β} {u v : α}
    (he₁ : G.IsLink e₁ u v) (he₂ : G.IsLink e₂ u v) {x y : α} (hx : x ∈ V(G)) :
    G.contractProj {e₂} x = G.contractProj {e₂} y ↔
      G.contractProj {e₁} x = G.contractProj {e₁} y := by
  have step : ∀ {f₁ f₂ : β}, G.IsLink f₁ u v → G.IsLink f₂ u v → ∀ {a b : α},
      (G.restrict {f₁}).Reachable a b → (G.restrict {f₂}).Reachable a b := by
    intro f₁ f₂ hf₁ hf₂ a b hr
    have hb : b ∈ V(G) := by simpa using hr.right_mem
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    have hwalk : ∀ {r s : α}, (G.restrict {f₁}).Walk r s → s ∈ V(G) →
        (G.restrict {f₂}).Reachable r s := by
      intro r s w hs
      induction w with
      | nil => exact Reachable.refl (by simpa using hs)
      | @cons a₁ b₁ _ f hf _ ih =>
        have hf2ab : G.IsLink f₂ a₁ b₁ := by
          rcases (mem_singleton_iff.mp hf.1 ▸ hf.2).eq_and_eq_or_eq_and_eq hf₁ with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hf₂, hf₂.symm]
        exact (IsLink.reachable ((restrict_isLink ..).mpr ⟨mem_singleton f₂, hf2ab⟩)).trans (ih hs)
    exact hwalk p hb
  rw [G.contractProj_eq_iff_reachable_restrict hx, G.contractProj_eq_iff_reachable_restrict hx]
  exact ⟨step he₂ he₁, step he₁ he₂⟩

private noncomputable def contractEdgesDeleteEdgesSwapIso (G : Graph α β) {e₁ e₂ : β} {u v : α}
    (he₁ : G.IsLink e₁ u v) (he₂ : G.IsLink e₂ u v) :
    Iso ((G.contractEdges {e₂}).deleteEdges {e₁}) ((G.contractEdges {e₁}).deleteEdges {e₂}) := by
  classical
  let K₂ := (G.contractEdges {e₂}).deleteEdges {e₁}
  let K₁ := (G.contractEdges {e₁}).deleteEdges {e₂}
  let swap (f₁ f₂ : β) :
      V((G.contractEdges {f₁}).deleteEdges {f₂}) → V((G.contractEdges {f₂}).deleteEdges {f₁}) :=
    fun w ↦ let hw : ∃ x ∈ V(G), G.contractProj {f₁} x = w.val := by simpa using w.property
      ⟨G.contractProj {f₂} (Classical.choose hw),
        by simpa using ⟨_, (Classical.choose_spec hw).1, rfl⟩⟩
  have hswap : ∀ {f₁ f₂ : β}
      (heq : ∀ {x y : α}, x ∈ V(G) →
        (G.contractProj {f₁} x = G.contractProj {f₁} y ↔
          G.contractProj {f₂} x = G.contractProj {f₂} y))
      {x : α} (hx : G.contractProj {f₁} x ∈ V((G.contractEdges {f₁}).deleteEdges {f₂})),
      (swap f₁ f₂ ⟨G.contractProj {f₁} x, hx⟩).val = G.contractProj {f₂} x := by
    intro f₁ f₂ heq x hx; dsimp only [swap]
    set hw : ∃ z ∈ V(G), G.contractProj {f₁} z = G.contractProj {f₁} x := by simpa using hx
    exact (heq (Classical.choose_spec hw).1).mp (Classical.choose_spec hw).2
  have hinv_law : ∀ {f₁ f₂ : β}
      (heq₁₂ : ∀ {x y : α}, x ∈ V(G) →
        (G.contractProj {f₁} x = G.contractProj {f₁} y ↔
          G.contractProj {f₂} x = G.contractProj {f₂} y))
      (w : V((G.contractEdges {f₁}).deleteEdges {f₂})), swap f₂ f₁ (swap f₁ f₂ w) = w := by
    intro f₁ f₂ heq₁₂ w
    obtain ⟨x, hxV, hxw⟩ := (by simpa using w.property : ∃ x ∈ V(G), G.contractProj {f₁} x = w.val)
    have h1 : G.contractProj {f₁} x ∈ V((G.contractEdges {f₁}).deleteEdges {f₂}) := hxw ▸ w.property
    have h2 : G.contractProj {f₂} x ∈ V((G.contractEdges {f₂}).deleteEdges {f₁}) := by
      simpa using ⟨x, hxV, rfl⟩
    rw [show w = ⟨G.contractProj {f₁} x, h1⟩ from Subtype.ext hxw.symm,
      show swap f₁ f₂ ⟨G.contractProj {f₁} x, h1⟩ = ⟨G.contractProj {f₂} x, h2⟩ from
        Subtype.ext (hswap heq₁₂ h1)]
    exact Subtype.ext (hswap (fun hx ↦ (heq₁₂ hx).symm) h2)
  have hleft := hinv_law (contractProj_eq_iff_swap he₁ he₂)
  have hright := hinv_law fun hx ↦ (contractProj_eq_iff_swap he₁ he₂ hx).symm
  refine
    { vertexEquiv := ⟨swap e₂ e₁, swap e₁ e₂, hleft, hright⟩
      edgeEquiv :=
        { toFun := fun e ↦ ⟨e.val, by
            have he := e.property
            simp only [edgeSet_deleteEdges, edgeSet_contractEdges, mem_sdiff] at he ⊢
            exact ⟨⟨he.1.1, he.2⟩, he.1.2⟩⟩
          invFun := fun e ↦ ⟨e.val, by
            have he := e.property
            simp only [edgeSet_deleteEdges, edgeSet_contractEdges, mem_sdiff] at he ⊢
            exact ⟨⟨he.1.1, he.2⟩, he.1.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_isLink_iff := fun e w₁ w₂ ↦ by
        simp only [Equiv.coe_fn_mk, deleteEdges_isLink, contractEdges_isLink]
        constructor
        · rintro ⟨⟨x, y, hxy, hne1, hxw₁, hyw₂⟩, hne2⟩
          have hback : ∀ (w : V(K₂)) {z : α},
              G.contractProj {e₁} z = (swap e₂ e₁ w).val → w.val = G.contractProj {e₂} z := by
            intro w z hz
            have hm : G.contractProj {e₁} z ∈ V(K₁) := by rw [hz]; exact (swap e₂ e₁ w).property
            have := congrArg Subtype.val (hleft w)
            rw [show swap e₂ e₁ w = ⟨G.contractProj {e₁} z, hm⟩ from Subtype.ext hz.symm,
              hswap (fun hx ↦ (contractProj_eq_iff_swap he₁ he₂ hx).symm) hm] at this
            exact this.symm
          exact ⟨⟨x, y, hxy, hne2, (hback w₁ hxw₁).symm, (hback w₂ hyw₂).symm⟩, hne1⟩
        · rintro ⟨⟨x, y, hxy, hne2, hxw₁, hyw₂⟩, hne1⟩
          have hfwd : ∀ (w : V(K₂)) {z : α},
              G.contractProj {e₂} z = w.val → (swap e₂ e₁ w).val = G.contractProj {e₁} z := by
            intro w z hz
            have hm : G.contractProj {e₂} z ∈ V(K₂) := by rw [hz]; exact w.property
            rw [show w = ⟨G.contractProj {e₂} z, hm⟩ from Subtype.ext hz.symm]
            exact hswap (contractProj_eq_iff_swap he₁ he₂) hm
          exact ⟨⟨x, y, hxy, hne1, (hfwd w₁ hxw₁).symm, (hfwd w₂ hyw₂).symm⟩, hne2⟩ }

/-- **Parallel-Pair Cancellation at `q = -1`**: deleting two distinct parallel edges
leaves reliability at `-1` unchanged in any commutative ring. -/
theorem reliability_neg_one_deleteEdges_pair {G : Graph α β} [Finite E(G)]
    {e₁ e₂ : β} {u v : α} (he₁₂ : e₁ ≠ e₂)
    (he₁ : G.IsLink e₁ u v) (he₂ : G.IsLink e₂ u v) {R : Type*} [CommRing R] :
    G.reliability (-1 : R) = (G.deleteEdges {e₁, e₂}).reliability (-1 : R) := by
  have he₂_del : e₂ ∈ E(G.deleteEdges {e₁}) := by
    rw [edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff]; exact ⟨he₂.edge_mem, he₁₂.symm⟩
  have h1 := G.reliabilityPoly_delete_contract_singleton he₁.edge_mem
  have h2 := (G.deleteEdges {e₁}).reliabilityPoly_delete_contract_singleton he₂_del
  have hdel_poly := reliabilityPoly_congr (show (G.deleteEdges {e₁}).deleteEdges {e₂} =
    G.deleteEdges {e₁, e₂} by rw [deleteEdges_deleteEdges]; rfl)
  have hloop : (G.contractEdges {e₁}).IsLoopAt e₂ (G.contractProj {e₁} u) := by
    rw [← isLink_self_iff, contractEdges_isLink]
    exact ⟨u, v, he₂, he₁₂.symm, rfl, ((G.contractProj_eq_iff_reachable_restrict he₁.left_mem).mpr
      (IsLink.reachable ((restrict_isLink ..).mpr ⟨mem_singleton e₁, he₁⟩))).symm⟩
  have hcon_eq := ((G.deleteEdgesContractEdgesIso (disjoint_singleton.mpr he₁₂.symm)).trans
    (contractEdgesDeleteEdgesSwapIso G he₁ he₂)).reliabilityPoly_eq.trans
      ((G.contractEdges {e₁}).reliabilityPoly_deleteEdges_singleton_of_isLoopAt hloop)
  rw [hdel_poly, hcon_eq] at h2; rw [h2] at h1
  have hpoly : G.reliabilityPoly =
      Polynomial.X ^ 2 * (G.deleteEdges {e₁, e₂}).reliabilityPoly +
        (1 - Polynomial.X ^ 2) * (G.contractEdges {e₁}).reliabilityPoly := by rw [h1]; ring
  rw [reliability_def, hpoly]; simp [reliability_def]

end DeletionContraction

section BrownColbourn

open Reliability
variable {α : Type u} {β : Type v}

private noncomputable def contractEdgesParallelVertexEquiv {G : Graph α β} {u v : α}
    (huv : u ≠ v) (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) :
    ↥(V(G) \ {v}) ≃ V(G.contractEdges {e ∈ E(G) | G.IsLink e u v}) := by
  classical
  let B : Set β := {e ∈ E(G) | G.IsLink e u v}
  have he₀ : G.IsLink hB.some u v := hB.some_mem.2
  let π := G.contractProj B
  have hinj : Function.Injective fun x : ↥(V(G) \ {v}) ↦
      (⟨π x.val, by rw [vertexSet_contractEdges]; exact ⟨x.val, x.property.1, rfl⟩⟩ :
        V(G.contractEdges B)) := by
    intro x y hxy
    rcases (contractProj_eq_iff_of_parallelBundle hB x.property.1).mp (Subtype.ext_iff.mp hxy) with
        h | ⟨hx, hy⟩
    · exact Subtype.ext h
    · simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      exact Subtype.ext ((hx.resolve_right x.property.2).trans (hy.resolve_right y.property.2).symm)
  have hsurj : Function.Surjective fun x : ↥(V(G) \ {v}) ↦
      (⟨π x.val, by rw [vertexSet_contractEdges]; exact ⟨x.val, x.property.1, rfl⟩⟩ :
        V(G.contractEdges B)) := by
    rintro ⟨w, hw⟩; rw [vertexSet_contractEdges] at hw; obtain ⟨x, hxV, rfl⟩ := hw
    by_cases hxv : x = v
    · refine ⟨⟨u, he₀.left_mem, huv⟩, Subtype.ext ?_⟩
      exact (contractProj_eq_iff_of_parallelBundle hB he₀.left_mem).mpr
        (Or.inr ⟨by simp, by simp [hxv]⟩)
    · exact ⟨⟨x, hxV, hxv⟩, rfl⟩
  exact Equiv.ofBijective _ ⟨hinj, hsurj⟩

private theorem ncard_vertexSet_contractEdges_parallelBundle {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) {u v : α} (huv : u ≠ v)
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) :
    V(G.contractEdges {e ∈ E(G) | G.IsLink e u v}).ncard + 1 = V(G).ncard := by
  have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
  have hvV : v ∈ V(G) := hB.some_mem.2.right_mem
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (contractEdgesParallelVertexEquiv huv hB),
    Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_singleton_add_one hvV (Set.toFinite V(G))

private theorem nonloopEdgeSet_deleteEdges_eq {G : Graph α β} (D : Set β) :
    nonloopEdgeSet (G.deleteEdges D) = nonloopEdgeSet G \ D := by
  ext e
  simp only [nonloopEdgeSet_def, edgeSet_deleteEdges, deleteEdges_isLink, mem_sdiff, mem_ofPred_eq]
  exact ⟨fun ⟨⟨heG, heD⟩, x, y, hxy, hlink, _⟩ ↦ ⟨⟨heG, x, y, hxy, hlink⟩, heD⟩,
    fun ⟨⟨heG, x, y, hxy, hlink⟩, heD⟩ ↦ ⟨⟨heG, heD⟩, x, y, hxy, hlink, heD⟩⟩

private theorem nonloopEdgeSet_contractEdges_parallelBundle_eq {G : Graph α β} {u v : α}
    (hB : ({e ∈ E(G) | G.IsLink e u v}).Nonempty) :
    nonloopEdgeSet (G.contractEdges {e ∈ E(G) | G.IsLink e u v}) =
      nonloopEdgeSet G \ {e ∈ E(G) | G.IsLink e u v} := by
  let B : Set β := {e ∈ E(G) | G.IsLink e u v}
  ext e; simp only [nonloopEdgeSet_def, edgeSet_contractEdges, contractEdges_isLink, mem_sdiff,
    mem_ofPred_eq]
  constructor
  · rintro ⟨⟨heG, heB⟩, w₁, w₂, hw, x, y, hlink, _, rfl, rfl⟩
    exact ⟨⟨heG, x, y, fun h ↦ hw (h ▸ rfl), hlink⟩, heB⟩
  · rintro ⟨⟨heG, x, y, hxy, hlink⟩, heB⟩
    refine ⟨⟨heG, heB⟩, G.contractProj B x, G.contractProj B y, fun hproj ↦ ?_,
      x, y, hlink, heB, rfl, rfl⟩
    rcases (contractProj_eq_iff_of_parallelBundle hB hlink.left_mem).mp hproj with rfl | ⟨hx, hy⟩
    · exact hxy rfl
    · apply heB; refine ⟨heG, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [(hxy rfl).elim, hlink, hlink.symm, (hxy rfl).elim]

private theorem reliabilityPoly_eq_one_of_nonloopEdgeSet_ncard_zero {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) (hnl : (nonloopEdgeSet G).ncard = 0) :
    G.reliabilityPoly = 1 := by
  have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
  have hle := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hG; rw [hnl] at hle
  have hpos : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : V(G).ncard = 1)
  have hnl_empty : nonloopEdgeSet G = ∅ :=
    (Set.ncard_eq_zero ((Set.toFinite E(G)).subset (nonloopEdgeSet_subset_edgeSet G))).mp hnl
  have hL : E(G) ⊆ {e ∈ E(G) | ∃ v, G.IsLoopAt e v} := fun e he ↦ by
    have henl : e ∉ nonloopEdgeSet G := by rw [hnl_empty]; exact notMem_empty e
    rw [mem_nonloopEdgeSet_iff_not_isLoopAt] at henl; push Not at henl; exact ⟨he, henl he⟩
  have hdel : G.deleteEdges E(G) = Graph.noEdge {x} β :=
    Graph.ext (by simp [hx]) fun _ _ _ ↦ by simp
  have : Finite E(Graph.noEdge {x} β) := by rw [edgeSet_noEdge]; exact Set.finite_empty.to_subtype
  have hdel_poly :=
    (reliabilityPoly_congr hdel).symm.trans (G.reliabilityPoly_deleteEdges_of_subset_loops hL)
  rw [reliabilityPoly_noEdge_singleton] at hdel_poly; exact hdel_poly.symm

private theorem reliability_sign_gt_one_and_lt_neg_one_aux :
    ∀ n : ℕ, ∀ {α : Type u} (G : Graph α β) [Finite E(G)],
      G.Connected → (nonloopEdgeSet G).ncard ≤ n →
        (∀ q : ℝ, 1 < q → 0 < (-1 : ℝ) ^ (V(G).ncard - 1) * G.reliability q) ∧
        (∀ q : ℝ, q < -1 →
          0 < (-1 : ℝ) ^ ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) * G.reliability q)
  | n, α, G, _, hG, hn => by
    by_cases hnl0 : (nonloopEdgeSet G).ncard = 0
    · have hpoly := reliabilityPoly_eq_one_of_nonloopEdgeSet_ncard_zero hG hnl0
      have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
      have hle := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hG
      have hpos : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
      have hV1 : V(G).ncard = 1 := by omega
      have hrel : ∀ q : ℝ, G.reliability q = 1 := fun q ↦ by
        rw [reliability_def, hpoly, Polynomial.eval₂_one]
      exact ⟨fun q _ ↦ by simp [hV1, hrel q], fun q _ ↦ by simp [hnl0, hV1, hrel q]⟩
    · have hnl_fin : (nonloopEdgeSet G).Finite :=
        (Set.toFinite E(G)).subset (nonloopEdgeSet_subset_edgeSet G)
      obtain ⟨e₀, he₀E, u, v, huv, he₀⟩ := (Set.ncard_pos hnl_fin).mp (by omega : 0 < _)
      let B : Set β := {e ∈ E(G) | G.IsLink e u v}
      have hB : B.Nonempty := ⟨e₀, he₀E, he₀⟩
      have hB_sub : B ⊆ nonloopEdgeSet G := fun e ⟨heE, he⟩ ↦ ⟨heE, u, v, huv, he⟩
      have hk_pos : 1 ≤ B.ncard := (Set.ncard_pos (hnl_fin.subset hB_sub)).mpr hB
      have hnl_step := Set.ncard_sdiff_add_ncard_of_subset hB_sub hnl_fin
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let K := G.contractEdges B; let D := G.deleteEdges B
      have hK_conn : K.Connected := connected_contractEdges hG B
      have hK_nl_card : (nonloopEdgeSet K).ncard + B.ncard = (nonloopEdgeSet G).ncard := by
        rw [nonloopEdgeSet_contractEdges_parallelBundle_eq hB]; exact hnl_step
      have hD_nl_card : (nonloopEdgeSet D).ncard + B.ncard = (nonloopEdgeSet G).ncard := by
        rw [nonloopEdgeSet_deleteEdges_eq B]; exact hnl_step
      have hKV : V(K).ncard + 1 = V(G).ncard :=
        ncard_vertexSet_contractEdges_parallelBundle hG huv hB
      have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
      have hV2 : 2 ≤ V(G).ncard := by
        have hsub : ({u, v} : Set α) ⊆ V(G) := fun z hz ↦ by
          rcases hz with rfl | rfl; exacts [he₀.left_mem, he₀.right_mem]
        simpa [Set.ncard_pair huv] using Set.ncard_le_ncard hsub (Set.toFinite V(G))
      have hDV : V(D).ncard = V(G).ncard := by simp [D]
      have hG_bound := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hG
      have hK_bound : V(K).ncard ≤ (nonloopEdgeSet K).ncard + 1 :=
        ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hK_conn
      have ihK := reliability_sign_gt_one_and_lt_neg_one_aux n' K hK_conn (by omega)
      constructor
      · intro q hq
        have hrec := G.reliability_parallelBundle hB q
        change G.reliability q = q ^ B.ncard * D.reliability q + (1 - q ^ B.ncard) * K.reliability q
          at hrec
        have h1qk : 0 < -(1 - q ^ B.ncard) := by linarith [one_lt_pow₀ hq (by omega : B.ncard ≠ 0)]
        have htermK : 0 < (-1 : ℝ) ^ (V(G).ncard - 1) * ((1 - q ^ B.ncard) * K.reliability q) := by
          have hp := mul_pos h1qk (ihK.1 q hq)
          rw [show V(G).ncard - 1 = (V(K).ncard - 1) + 1 by omega, pow_succ]; linarith
        have htermD : 0 ≤ (-1 : ℝ) ^ (V(G).ncard - 1) * (q ^ B.ncard * D.reliability q) := by
          by_cases hDc : D.Connected
          · have ihD := (reliability_sign_gt_one_and_lt_neg_one_aux n' D hDc (by omega)).1 q hq
            rw [hDV] at ihD
            have hp := mul_pos (pow_pos (by linarith : 0 < q) B.ncard) ihD
            linarith
          · rw [reliability_eq_zero_of_not_connected hDc q, mul_zero, mul_zero]
        rw [hrec, mul_add]; exact add_pos_of_nonneg_of_pos htermD htermK
      · intro q hq
        have hrec := G.reliability_parallelBundle hB q
        change G.reliability q = q ^ B.ncard * D.reliability q + (1 - q ^ B.ncard) * K.reliability q
          at hrec
        have hpow_negq : 1 < (-q) ^ B.ncard := one_lt_pow₀ (by linarith) (by omega)
        have hfactorK : 0 < (-1 : ℝ) ^ (B.ncard + 1) * (1 - q ^ B.ncard) := by
          have hle1 : (-1 : ℝ) ^ B.ncard ≤ 1 := by
            rw [neg_one_pow_eq_ite]; split_ifs <;> norm_num
          have hid : (-1 : ℝ) ^ (B.ncard + 1) * (1 - q ^ B.ncard) =
              (-q) ^ B.ncard - (-1 : ℝ) ^ B.ncard := by
            rw [pow_succ, show (-q) ^ B.ncard = (-1 : ℝ) ^ B.ncard * q ^ B.ncard by
              rw [← mul_pow, neg_one_mul]]; ring
          linarith
        have htermK : 0 < (-1 : ℝ) ^ ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) *
            ((1 - q ^ B.ncard) * K.reliability q) := by
          have hpow_eq : (-1 : ℝ) ^ ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) =
              (-1 : ℝ) ^ (B.ncard + 1) * (-1 : ℝ) ^ ((nonloopEdgeSet K).ncard + 1 - V(K).ncard) :=
            by rw [← pow_add, show (B.ncard + 1) + ((nonloopEdgeSet K).ncard + 1 - V(K).ncard) =
                ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) + 2 by omega, pow_add]; norm_num
          have hp := mul_pos hfactorK (ihK.2 q hq)
          rw [hpow_eq]; nlinarith
        have htermD : 0 ≤ (-1 : ℝ) ^ ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) *
            (q ^ B.ncard * D.reliability q) := by
          by_cases hDc : D.Connected
          · have ihD := (reliability_sign_gt_one_and_lt_neg_one_aux n' D hDc (by omega)).2 q hq
            have hD_bound := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hDc
            have hpowD : (-1 : ℝ) ^ ((nonloopEdgeSet G).ncard + 1 - V(G).ncard) =
                (-1 : ℝ) ^ B.ncard * (-1 : ℝ) ^ ((nonloopEdgeSet D).ncard + 1 - V(D).ncard) := by
              rw [← pow_add, show B.ncard + ((nonloopEdgeSet D).ncard + 1 - V(D).ncard) =
                (nonloopEdgeSet G).ncard + 1 - V(G).ncard by omega]
            have hfactorD : 0 < (-1 : ℝ) ^ B.ncard * q ^ B.ncard := by
              rw [← mul_pow, neg_one_mul]; linarith
            have hp := mul_pos hfactorD ihD
            rw [hpowD]; nlinarith
          · rw [reliability_eq_zero_of_not_connected hDc q, mul_zero, mul_zero]
        rw [hrec, mul_add]; exact add_pos_of_nonneg_of_pos htermD htermK

/-- **Brown--Colbourn Sign Theorem on `(1, ∞)`** (J. I. Brown and C. J. Colbourn, 1992):
for every connected finite-edge multigraph `G` and every real `q > 1`,
`(-1) ^ (|V(G)| - 1) * R(G; q) > 0`. -/
theorem Connected.reliability_sign_gt_one {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {q : ℝ} (hq : 1 < q) :
    0 < (-1 : ℝ) ^ (V(G).ncard - 1) * G.reliability q :=
  (reliability_sign_gt_one_and_lt_neg_one_aux (nonloopEdgeSet G).ncard G hG le_rfl).1 q hq

/-- **Brown--Colbourn Sign Theorem on `(-∞, -1)`** (J. I. Brown and C. J. Colbourn, 1992):
for every connected finite-edge multigraph `G` and every real `q < -1`,
`(-1) ^ (|E_nl(G)| + 1 - |V(G)|) * R(G; q) > 0`. -/
theorem Connected.reliability_sign_lt_neg_one {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {q : ℝ} (hq : q < -1) :
    0 < (-1 : ℝ) ^ ((Reliability.nonloopEdgeSet G).ncard + 1 - V(G).ncard) * G.reliability q :=
  (reliability_sign_gt_one_and_lt_neg_one_aux (nonloopEdgeSet G).ncard G hG le_rfl).2 q hq

/-- **Brown--Colbourn Real-Root Localization** (J. I. Brown and C. J. Colbourn, 1992): every real
root of the all-terminal reliability polynomial of a connected finite-edge multigraph lies in
`[-1, 0) ∪ {1}`. -/
theorem Connected.reliability_real_root_mem {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {q : ℝ} (hq : G.reliability q = 0) :
    q ∈ Set.Ico (-1 : ℝ) 0 ∪ {1} := by
  by_contra hnot
  rcases lt_trichotomy q 1 with hlt1 | rfl | hgt1
  · by_cases hq0 : 0 ≤ q
    · exact (hG.reliability_pos_of_mem_Ico hq0 hlt1).ne' hq
    · have hqlt_neg1 : q < -1 := by
        by_contra hge; exact hnot (Or.inl ⟨not_lt.mp hge, lt_of_not_ge hq0⟩)
      have hs := hG.reliability_sign_lt_neg_one hqlt_neg1
      rw [hq, mul_zero] at hs; exact lt_irrefl 0 hs
  · exact hnot (Or.inr rfl)
  · have hs := hG.reliability_sign_gt_one hgt1
    rw [hq, mul_zero] at hs; exact lt_irrefl 0 hs

/-- For every connected finite-edge multigraph `G`, `R(G; 2) ≠ 0` in `ℂ`. -/
theorem Connected.reliability_two_ne_zero {G : Graph α β} [Finite E(G)] (hG : G.Connected) :
    G.reliability (2 : ℂ) ≠ 0 := by
  intro hzero
  have hr : G.reliability (2 : ℝ) = 0 := by
    have h := G.reliability_ofReal 2
    rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, hzero] at h
    exact Complex.ofReal_eq_zero.mp h.symm
  have hs := hG.reliability_sign_gt_one (by norm_num : (1 : ℝ) < 2)
  rw [hr, mul_zero] at hs; exact lt_irrefl 0 hs

end BrownColbourn

section BrownDeGagne

open Reliability
variable {α : Type u} {β : Type v}

private theorem neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]; simp only [Nat.even_iff, h]

private theorem exists_simple_spanningSubgraph_reliability_neg_one_eq :
    ∀ n : ℕ, ∀ {γ : Type u} (H : Graph γ β) [H.Loopless] [Finite E(H)],
      E(H).ncard ≤ n →
        ∃ (H' : Graph γ β) (hH'fin : Finite E(H')),
          H' ≤s H ∧ H'.Simple ∧ E(H').ncard ≤ E(H).ncard ∧
            E(H').ncard % 2 = E(H).ncard % 2 ∧
              H.reliability (-1 : ℤ) = @Graph.reliability _ _ H' hH'fin ℤ _ (-1)
  | n, γ, H, hHloop, _, hn => by
    classical
    by_cases hHs : H.Simple
    · exact ⟨H, inferInstance, IsSpanningSubgraph.rfl, hHs, le_rfl, rfl, rfl⟩
    · have hex : ∃ f₁ f₂ a b, f₁ ≠ f₂ ∧ H.IsLink f₁ a b ∧ H.IsLink f₂ a b := by
        by_contra hall; push Not at hall
        refine hHs ⟨fun f₁ f₂ a b h1 h2 ↦ by_contra fun hne ↦ hall f₁ f₂ a b hne h1 h2⟩
      obtain ⟨f₁, f₂, a, b, hf₁₂, hf₁, hf₂⟩ := hex
      let H₁ := H.deleteEdges {f₁, f₂}
      have hH₁_span := H.deleteEdges_isSpanningSubgraph {f₁, f₂}
      have hH₁_loop : H₁.Loopless := Loopless.anti hH₁_span.le
      have hE_pair : ({f₁, f₂} : Set β) ⊆ E(H) := fun f hf ↦ by
        rcases hf with rfl | rfl; exacts [hf₁.edge_mem, hf₂.edge_mem]
      have hcard_step : E(H₁).ncard + 2 = E(H).ncard := by
        have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hE_pair (Set.toFinite E(H))
        rw [Set.ncard_pair hf₁₂] at hsdiff
        rwa [show E(H₁) = E(H) \ {f₁, f₂} from edgeSet_deleteEdges H {f₁, f₂}]
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨H', hH'fin, hH'1, hH's, hH'le, hH'mod, hH'rel⟩ :=
        @exists_simple_spanningSubgraph_reliability_neg_one_eq n' γ H₁ hH₁_loop _ (by omega)
      exact ⟨H', hH'fin, hH'1.trans hH₁_span, hH's, by omega, by omega,
        (H.reliability_neg_one_deleteEdges_pair hf₁₂ hf₁ hf₂).trans hH'rel⟩

private theorem contractEdges_singleton_loopless {G : Graph α β} [G.Simple] {e : β} {u v : α}
    (he : G.IsLink e u v) : (G.contractEdges {e}).Loopless := by
  have hB : ({f ∈ E(G) | G.IsLink f u v} : Set β) = {e} := by
    ext f; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, hf⟩ ↦ hf.eq he, fun h ↦ h ▸ ⟨he.edge_mem, he⟩⟩
  have hnl := nonloopEdgeSet_contractEdges_parallelBundle_eq (G := G) ⟨e, he.edge_mem, he⟩
  rw [hB, nonloopEdgeSet_eq_edgeSet_of_loopless G, ← edgeSet_contractEdges G {e}] at hnl
  refine ⟨fun f w hf ↦ ?_⟩
  have hfnl : f ∈ nonloopEdgeSet (G.contractEdges {e}) := by rw [hnl]; exact hf.edge_mem
  exact (mem_nonloopEdgeSet_iff_not_isLoopAt.mp hfnl).2 w hf

private theorem contractEdges_singleton_simple_of_not_connected_deleteEdges {G : Graph α β}
    [G.Simple] (hG : G.Connected) {e : β} {u v : α} (he : G.IsLink e u v)
    (hndel : ¬ (G.deleteEdges {e}).Connected) :
    (G.contractEdges {e}).Simple := by
  have hB : ({f ∈ E(G) | G.IsLink f u v} : Set β) = {e} := by
    ext f; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨_, hf⟩ ↦ hf.eq he, fun h ↦ h ▸ ⟨he.edge_mem, he⟩⟩
  have hBne : ({f ∈ E(G) | G.IsLink f u v} : Set β).Nonempty := ⟨e, he.edge_mem, he⟩
  have hnr_uv : ¬ (G.deleteEdges {e}).Reachable u v :=
    (hG.isBridge_iff_not_connected_deleteEdges.mpr hndel).not_reachable_deleteEdges he
  have hloop : (G.contractEdges {e}).Loopless := contractEdges_singleton_loopless he
  refine ⟨fun f₁ f₂ w₁ w₂ hf₁ hf₂ ↦ ?_⟩
  rw [contractEdges_isLink] at hf₁ hf₂
  obtain ⟨x₁, y₁, hx₁y₁, hf₁e, hx₁w, hy₁w⟩ := hf₁
  obtain ⟨x₂, y₂, hx₂y₂, hf₂e, hx₂w, hy₂w⟩ := hf₂
  by_cases hxy : x₁ = x₂ ∧ y₁ = y₂
  · exact hx₁y₁.eq (hxy.1 ▸ hxy.2 ▸ hx₂y₂)
  · exfalso
    have hcontra : ∀ {a₁ a₂ b : α} {g₁ g₂ : β}, g₁ ≠ e → g₂ ≠ e →
        G.IsLink g₁ a₁ b → G.IsLink g₂ a₂ b → a₁ ≠ a₂ →
        a₁ ∈ ({u, v} : Set α) → a₂ ∈ ({u, v} : Set α) → False := by
      intro a₁ a₂ b g₁ g₂ hg₁ hg₂ ha₁b ha₂b hne ha₁ ha₂
      have hr : (G.deleteEdges {e}).Reachable a₁ a₂ :=
        (IsLink.reachable (by rw [deleteEdges_isLink]; exact ⟨ha₁b, hg₁⟩)).trans
        (IsLink.reachable (by rw [deleteEdges_isLink]; exact ⟨ha₂b.symm, hg₂⟩))
      simp only [mem_insert_iff, mem_singleton_iff] at ha₁ ha₂
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
      exacts [hne rfl, hnr_uv hr, hnr_uv hr.symm, hne rfl]
    have hnot_both : ∀ {f a b}, G.IsLink f a b → f ≠ e →
        ¬ (a ∈ ({u, v} : Set α) ∧ b ∈ ({u, v} : Set α)) := by
      intro f a b hfab hfe ⟨ha, hb⟩
      simp only [mem_insert_iff, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [hfab.ne rfl, hfe (hfab.eq he), hfe (hfab.eq he.symm), hfab.ne rfl]
    have hproj_x : G.contractProj {e} x₁ = G.contractProj {e} x₂ := hx₁w.trans hx₂w.symm
    have hproj_y : G.contractProj {e} y₁ = G.contractProj {e} y₂ := hy₁w.trans hy₂w.symm
    rw [← hB] at hproj_x hproj_y
    rcases (contractProj_eq_iff_of_parallelBundle hBne hx₁y₁.left_mem).mp hproj_x with
        hx_eq | ⟨hx₁uv, hx₂uv⟩
    · rcases (contractProj_eq_iff_of_parallelBundle hBne hx₁y₁.right_mem).mp hproj_y with
          hy_eq | ⟨hy₁uv, hy₂uv⟩
      · exact hxy ⟨hx_eq, hy_eq⟩
      · exact hcontra hf₁e hf₂e hx₁y₁.symm (hx_eq ▸ hx₂y₂.symm)
          (fun h ↦ hxy ⟨hx_eq, h⟩) hy₁uv hy₂uv
    · have hy_eq : y₁ = y₂ := by
        rcases (contractProj_eq_iff_of_parallelBundle hBne hx₁y₁.right_mem).mp hproj_y with
            hy_eq | ⟨hy₁uv, -⟩
        exacts [hy_eq, (hnot_both hx₁y₁ hf₁e ⟨hx₁uv, hy₁uv⟩).elim]
      exact hcontra hf₁e hf₂e hx₁y₁ (hy_eq ▸ hx₂y₂) (fun h ↦ hxy ⟨h, hy_eq⟩) hx₁uv hx₂uv

private theorem reliability_neg_one_sign_of_simple_aux :
    ∀ m : ℕ, ∀ {α : Type u} (G : Graph α β) [G.Simple] [Finite E(G)],
      G.Connected → E(G).ncard ≤ m →
        0 < (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * G.reliability (-1 : ℤ)
  | m, α, G, hGsimp, _, hG, hm => by
    by_cases hE0 : E(G).ncard = 0
    · have hnl0 : (nonloopEdgeSet G).ncard = 0 := by rwa [nonloopEdgeSet_eq_edgeSet_of_loopless]
      have hpoly := reliabilityPoly_eq_one_of_nonloopEdgeSet_ncard_zero hG hnl0
      have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
      have hle := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hG
      have hpos : 0 < V(G).ncard := (Set.ncard_pos (Set.toFinite V(G))).mpr hG.nonempty
      have hV1 : V(G).ncard = 1 := by omega
      have hrel : G.reliability (-1 : ℤ) = 1 := by
        rw [reliability_def, hpoly, Polynomial.eval₂_one]
      simp [hE0, hV1, hrel]
    · obtain ⟨e, heE⟩ := (Set.ncard_pos (Set.toFinite E(G))).mp (by omega : 0 < E(G).ncard)
      obtain ⟨u, v, he⟩ := G.exists_isLink_of_mem_edgeSet heE
      have huv : u ≠ v := he.ne
      have hB : ({f ∈ E(G) | G.IsLink f u v} : Set β) = {e} := by
        ext f; simp only [mem_ofPred_eq, mem_singleton_iff]
        exact ⟨fun ⟨_, hf⟩ ↦ hf.eq he, fun h ↦ h ▸ ⟨heE, he⟩⟩
      let K := G.contractEdges {e}; let D := G.deleteEdges {e}
      have hK_conn : K.Connected := connected_contractEdges hG {e}
      have hK_loop : K.Loopless := contractEdges_singleton_loopless he
      have hD_simp : D.Simple := Simple.anti deleteEdges_le
      have hE_step_D : E(D).ncard + 1 = E(G).ncard := by
        rw [show E(D) = E(G) \ {e} from edgeSet_deleteEdges G {e}]
        exact Set.ncard_sdiff_singleton_add_one heE (Set.toFinite E(G))
      have hE_step_K : E(K).ncard + 1 = E(G).ncard := by
        rw [show E(K) = E(G) \ {e} from edgeSet_contractEdges G {e}]
        exact Set.ncard_sdiff_singleton_add_one heE (Set.toFinite E(G))
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hKV : V(K).ncard + 1 = V(G).ncard := by
        change V(G.contractEdges {e}).ncard + 1 = V(G).ncard; rw [← hB]
        exact ncard_vertexSet_contractEdges_parallelBundle hG huv ⟨e, heE, he⟩
      have hVfin : Finite V(G) := finite_vertexSet_of_connected hG
      have hV2 : 2 ≤ V(G).ncard := by
        have hsub : ({u, v} : Set α) ⊆ V(G) := fun z hz ↦ by
          rcases hz with rfl | rfl; exacts [he.left_mem, he.right_mem]
        simpa [Set.ncard_pair huv] using Set.ncard_le_ncard hsub (Set.toFinite V(G))
      have hDV : V(D).ncard = V(G).ncard := by simp [D]
      have hK_bound : V(K).ncard ≤ E(K).ncard + 1 := by
        have h := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hK_conn
        rwa [nonloopEdgeSet_eq_edgeSet_of_loopless] at h
      have hrec :
          G.reliability (-1 : ℤ) = -D.reliability (-1 : ℤ) + 2 * K.reliability (-1 : ℤ) := by
        linarith [G.reliability_delete_contract_singleton heE (R := ℤ) (-1)]
      by_cases hDc : D.Connected
      · have ihD := @reliability_neg_one_sign_of_simple_aux m' α D hD_simp _ hDc (by omega)
        have hD_bound : V(D).ncard ≤ E(D).ncard + 1 := by
          have h := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hDc
          rwa [nonloopEdgeSet_eq_edgeSet_of_loopless] at h
        have htermD :
            0 < (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * (-D.reliability (-1 : ℤ)) := by
          rw [show E(G).ncard + 1 - V(G).ncard = (E(D).ncard + 1 - V(D).ncard) + 1 by omega,
            pow_succ, show ((-1 : ℤ) ^ (E(D).ncard + 1 - V(D).ncard) * (-1)) *
              (-D.reliability (-1 : ℤ)) =
              (-1 : ℤ) ^ (E(D).ncard + 1 - V(D).ncard) * D.reliability (-1 : ℤ) by ring]
          exact ihD
        obtain ⟨H', hH'fin, hH'span, hH'simp, hH'le, hH'mod, hH'rel⟩ :=
          exists_simple_spanningSubgraph_reliability_neg_one_eq m' K (by omega)
        have htermK : 0 ≤ (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * K.reliability (-1 : ℤ) := by
          by_cases hH'c : H'.Connected
          · have ihH' := @reliability_neg_one_sign_of_simple_aux m' _ H' hH'simp hH'fin hH'c
              (by omega)
            have hH'_bound : V(H').ncard ≤ E(H').ncard + 1 := by
              have h := ncard_vertexSet_le_ncard_nonloopEdgeSet_add_one hH'c
              rwa [nonloopEdgeSet_eq_edgeSet_of_loopless] at h
            have hVH' : V(H').ncard = V(K).ncard := by rw [hH'span.vertexSet_eq]
            rw [neg_one_pow_eq_of_mod_two_eq (show (E(G).ncard + 1 - V(G).ncard) % 2 =
                (E(H').ncard + 1 - V(H').ncard) % 2 by omega), hH'rel]
            exact ihH'.le
          · rw [@reliability_eq_zero_of_not_connected _ _ H' hH'fin hH'c ℤ _ (-1)] at hH'rel
            rw [hH'rel, mul_zero]
        rw [hrec, mul_add]
        have : (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * (2 * K.reliability (-1 : ℤ)) =
            2 * ((-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * K.reliability (-1 : ℤ)) := by ring
        linarith
      · have hD0 := reliability_eq_zero_of_not_connected hDc (-1 : ℤ)
        have hK_simp := contractEdges_singleton_simple_of_not_connected_deleteEdges hG he hDc
        have ihK := @reliability_neg_one_sign_of_simple_aux m' _ K hK_simp _ hK_conn (by omega)
        rw [hrec, hD0, neg_zero, zero_add]
        have : (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * (2 * K.reliability (-1 : ℤ)) =
            2 * ((-1 : ℤ) ^ (E(K).ncard + 1 - V(K).ncard) * K.reliability (-1 : ℤ)) := by
          rw [show E(G).ncard + 1 - V(G).ncard = E(K).ncard + 1 - V(K).ncard by omega]; ring
        linarith

/-- **Brown--DeGagné Sign Theorem at `q = -1`** (J. I. Brown and B. DeGagné, 2020): for every
connected finite-edge simple multigraph `G`,
`(-1) ^ (|E(G)| + 1 - |V(G)|) * R(G; -1) > 0`. -/
theorem Connected.reliability_neg_one_sign_of_simple {G : Graph α β} [G.Simple] [Finite E(G)]
    (hG : G.Connected) :
    0 < (-1 : ℤ) ^ (E(G).ncard + 1 - V(G).ncard) * G.reliability (-1 : ℤ) :=
  reliability_neg_one_sign_of_simple_aux E(G).ncard G hG le_rfl

end BrownDeGagne

end Graph

namespace SimpleGraph

private theorem connected_ofSimpleGraph_iff {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
  rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
    SimpleGraph.card_connectedComponent_eq_one_iff]

/-- **Brown--Colbourn Real-Root Localization for Simple Graphs**: every real root of the
all-terminal reliability polynomial of a connected finite simple graph lies in `[-1, 0) ∪ {1}`. -/
theorem Connected.reliability_real_root_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℝ} (hq : G.reliability q = 0) :
    q ∈ Set.Ico (-1 : ℝ) 0 ∪ {1} := by
  rw [reliability_def] at hq
  exact ((connected_ofSimpleGraph_iff G).mpr hG).reliability_real_root_mem hq

/-- For every connected finite simple graph `G`, `R(G; 2) ≠ 0` in `ℂ`. -/
theorem Connected.reliability_two_ne_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.reliability (2 : ℂ) ≠ 0 := by
  rw [reliability_def]; exact ((connected_ofSimpleGraph_iff G).mpr hG).reliability_two_ne_zero

/-- **Brown--DeGagné Sign Theorem at `q = -1`** (J. I. Brown and B. DeGagné, 2020): for every
connected finite simple graph `G`, `(-1) ^ (|E(G)| + 1 - |V(G)|) * R(G; -1) > 0` in `ℝ`. -/
theorem Connected.reliability_neg_one_sign {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    0 < (-1 : ℝ) ^ (G.edgeSet.ncard + 1 - Nat.card V) * G.reliability (-1 : ℝ) := by
  have hint := ((connected_ofSimpleGraph_iff G).mpr hG).reliability_neg_one_sign_of_simple
  rw [Graph.edgeSet_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ] at hint
  have hcast : (0 : ℝ) <
      (((-1 : ℤ) ^ (G.edgeSet.ncard + 1 - Nat.card V) *
        (Graph.ofSimpleGraph G).reliability (-1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hint
  have hr₁ := (Graph.ofSimpleGraph G).reliability_intCast (R := ℝ) (-1)
  have hr₂ := (Graph.ofSimpleGraph G).reliability_intCast (R := ℤ) (-1)
  simp only [Int.cast_neg, Int.cast_one, Int.cast_id] at hr₁ hr₂
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hr₂, ← hr₁,
    ← reliability_def] at hcast
  exact hcast

/-- `Fintype` / `edgeFinset.card` variant of `SimpleGraph.Connected.reliability_neg_one_sign`. -/
theorem Connected.reliability_neg_one_sign_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) :
    0 < (-1 : ℝ) ^ (G.edgeFinset.card + 1 - Fintype.card V) * G.reliability (-1 : ℝ) := by
  have h := hG.reliability_neg_one_sign
  rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h

/-- **Brown--DeGagné Nonvanishing at `q = -1`**: for every connected finite simple graph `G` and
any characteristic-zero commutative ring `R` (including `ℝ` and `ℂ`), `R(G; -1) ≠ 0`. -/
theorem Connected.reliability_neg_one_ne_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {R : Type*} [CommRing R] [CharZero R] :
    G.reliability (-1 : R) ≠ 0 := by
  have hint := ((connected_ofSimpleGraph_iff G).mpr hG).reliability_neg_one_sign_of_simple
  have hne_int : (Graph.ofSimpleGraph G).reliability (-1 : ℤ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hint; exact lt_irrefl 0 hint
  have hr₁ := (Graph.ofSimpleGraph G).reliability_intCast (R := R) (-1)
  have hr₂ := (Graph.ofSimpleGraph G).reliability_intCast (R := ℤ) (-1)
  simp only [Int.cast_neg, Int.cast_one, Int.cast_id] at hr₁ hr₂
  rw [reliability_def, hr₁, ← hr₂]
  exact Int.cast_ne_zero.mpr hne_int

end SimpleGraph

section RootSetsAndOpenProblems

namespace Graph

/-- The complex reliability root set `Z_multi` of all connected finite-edge multigraphs. -/
def reliabilityRootSetMulti : Set ℂ :=
  {q : ℂ | ∃ (V E : Type) (_ : Finite E) (G : Graph V E), G.Connected ∧ G.reliability q = 0}

/-- Definitional unfolding of `Graph.reliabilityRootSetMulti`. -/
theorem reliabilityRootSetMulti_def :
    reliabilityRootSetMulti =
      {q : ℂ |
        ∃ (V E : Type) (_ : Finite E) (G : Graph V E), G.Connected ∧ G.reliability q = 0} := by
  rw [reliabilityRootSetMulti]

/-- Universe-polymorphic membership criterion for `Graph.reliabilityRootSetMulti`: any connected
finite-edge multigraph `G : Graph α β` with `G.reliability q = 0` witnesses
`q ∈ Graph.reliabilityRootSetMulti`. -/
theorem mem_reliabilityRootSetMulti_of_graph {α : Type u} {β : Type v} {G : Graph α β}
    [Finite E(G)] (hG : G.Connected) {q : ℂ} (hq : G.reliability q = 0) :
    q ∈ reliabilityRootSetMulti := by
  classical
  have hVfin : Finite V(G) := Reliability.finite_vertexSet_of_connected hG
  let _ := Fintype.ofFinite V(G); let _ := Fintype.ofFinite E(G)
  let n : ℕ := Fintype.card V(G); let m : ℕ := Fintype.card E(G)
  let eV : V(G) ≃ Fin n := Fintype.equivFin V(G); let eE : E(G) ≃ Fin m := Fintype.equivFin E(G)
  let G' : Graph (Fin n) (Fin m) :=
    { vertexSet := Set.univ, edgeSet := Set.univ
      IsLink e x y := G.IsLink (eE.symm e).val (eV.symm x).val (eV.symm y).val
      isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink e x₁ y₁ x₂ y₂ h₁ h₂ := by
        rcases h₁.left_eq_or_eq h₂ with hx | hx
        · exact Or.inl (eV.symm.injective (Subtype.ext hx))
        · exact Or.inr (eV.symm.injective (Subtype.ext hx))
      edge_mem_iff_exists_isLink e := by
        refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
        obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet (eE.symm e).property
        refine ⟨eV ⟨a, hab.left_mem⟩, eV ⟨b, hab.right_mem⟩, by simpa using hab⟩
      left_mem_of_isLink _ _ _ _ := mem_univ _ }
  let hiso : Iso G G' :=
    { vertexEquiv := eV.trans (Equiv.Set.univ (Fin n)).symm
      edgeEquiv := eE.trans (Equiv.Set.univ (Fin m)).symm
      map_isLink_iff := fun e x y ↦ by
        change G.IsLink (eE.symm (eE e)).val (eV.symm (eV x)).val (eV.symm (eV y)).val ↔
          G.IsLink e.val x.val y.val; simp }
  exact ⟨Fin n, Fin m, inferInstance, G', hiso.connected hG, (hiso.reliability_eq q).symm.trans hq⟩

/-- Every element of `Graph.reliabilityRootSetMulti` is witnessed by a connected loopless
finite-edge multigraph. -/
theorem mem_reliabilityRootSetMulti_iff_exists_loopless {q : ℂ} :
    q ∈ reliabilityRootSetMulti ↔
      ∃ (V E : Type) (_ : Finite E) (G : Graph V E),
        G.Loopless ∧ G.Connected ∧ G.reliability q = 0 := by
  constructor
  · rintro ⟨V, E, _, G, hG, hq⟩
    let L : Set E := {e ∈ E(G) | ∃ x, G.IsLoopAt e x}
    let G' : Graph V E := G.deleteEdges L
    have hL : L ⊆ {e ∈ E(G) | ∃ x, G.IsLoopAt e x} := Subset.rfl
    have hG'loop : G'.Loopless := ⟨fun e x hex ↦ by
      rw [← isLink_self_iff, deleteEdges_isLink] at hex
      exact hex.2 ⟨hex.1.edge_mem, x, isLink_self_iff.mpr hex.1⟩⟩
    have hG'conn : G'.Connected :=
      (Reliability.connected_deleteEdges_iff_of_subset_loops hL).mp hG
    have hG'rel : G'.reliability q = 0 := by
      rw [reliability_def, reliabilityPoly_deleteEdges_of_subset_loops hL, ← reliability_def, hq]
    exact ⟨V, E, inferInstance, G', hG'loop, hG'conn, hG'rel⟩
  · rintro ⟨V, E, hE, G, -, hG, hq⟩; exact ⟨V, E, hE, G, hG, hq⟩

/-- `-1` belongs to `Graph.reliabilityRootSetMulti`, witnessed by `K₂^{‖2}`. -/
@[simp]
theorem neg_one_mem_reliabilityRootSetMulti : (-1 : ℂ) ∈ reliabilityRootSetMulti := by
  let G : Graph (Fin 2) (Fin 2) := Graph.banana 0 1 ({0, 1} : Set (Fin 2))
  have hconn : G.Connected := componentCount_eq_one_iff.mp (componentCount_banana (by simp))
  have hpoly : G.reliabilityPoly = 1 - Polynomial.X ^ 2 := by
    have h := Graph.reliabilityPoly_banana (α := Fin 2) (β := Fin 2)
      (by decide : (0 : Fin 2) ≠ 1) (F := ({0, 1} : Set (Fin 2)))
    rwa [Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)] at h
  have hq : G.reliability (-1 : ℂ) = 0 := by rw [reliability_def, hpoly]; simp
  exact ⟨Fin 2, Fin 2, inferInstance, G, hconn, hq⟩

/-- `2` does not belong to `Graph.reliabilityRootSetMulti`. -/
@[simp]
theorem two_notMem_reliabilityRootSetMulti : (2 : ℂ) ∉ reliabilityRootSetMulti := by
  rintro ⟨V, E, _, G, hG, hq⟩; exact hG.reliability_two_ne_zero hq

/-- Real elements of `Graph.reliabilityRootSetMulti` lie in `[-1, 0) ∪ {1}`. -/
theorem reliabilityRootSetMulti_inter_ofReal_subset :
    reliabilityRootSetMulti ∩ Set.range Complex.ofReal ⊆
      Complex.ofReal '' (Set.Ico (-1 : ℝ) 0 ∪ {1}) := by
  rintro q ⟨hq, r, rfl⟩; obtain ⟨V, E, _, G, hG, hGq⟩ := hq
  rw [G.reliability_ofReal r] at hGq
  exact ⟨r, hG.reliability_real_root_mem (Complex.ofReal_eq_zero.mp hGq), rfl⟩

end Graph

namespace SimpleGraph

/-- The complex reliability root set `Z_simple` of all connected finite simple graphs. -/
def reliabilityRootSetSimple : Set ℂ :=
  {q : ℂ | ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ G.reliability q = 0}

/-- Definitional unfolding of `SimpleGraph.reliabilityRootSetSimple`. -/
theorem reliabilityRootSetSimple_def :
    reliabilityRootSetSimple =
      {q : ℂ |
        ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.Connected ∧ G.reliability q = 0} := by
  rw [reliabilityRootSetSimple]

/-- Universe-polymorphic membership criterion for `SimpleGraph.reliabilityRootSetSimple`. -/
theorem mem_reliabilityRootSetSimple_of_simpleGraph {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {q : ℂ} (hq : G.reliability q = 0) :
    q ∈ reliabilityRootSetSimple := by
  classical
  let _ := Fintype.ofFinite V; let n : ℕ := Fintype.card V
  let eV : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) :=
    { Adj x y := G.Adj (eV.symm x) (eV.symm y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl (eV.symm x) h⟩ }
  let hiso : G ≃g G' := { toEquiv := eV, map_rel_iff' := fun {a b} ↦ by simp [G'] }
  exact ⟨Fin n, inferInstance, G', hiso.connected_iff.mp hG, (hiso.reliability_eq q).symm.trans hq⟩

/-- Every simple-graph reliability root is a multigraph reliability root: `Z_simple ⊆ Z_multi`. -/
theorem reliabilityRootSetSimple_subset_multi :
    reliabilityRootSetSimple ⊆ Graph.reliabilityRootSetMulti := by
  rintro q ⟨V, _, G, hG, hq⟩; rw [reliability_def] at hq
  exact ⟨V, Sym2 V, inferInstance, Graph.ofSimpleGraph G,
    (connected_ofSimpleGraph_iff G).mpr hG, hq⟩

/-- `-1` does not belong to `SimpleGraph.reliabilityRootSetSimple`, by the Brown--DeGagné
theorem. -/
@[simp]
theorem neg_one_notMem_reliabilityRootSetSimple : (-1 : ℂ) ∉ reliabilityRootSetSimple := by
  rintro ⟨V, _, G, hG, hq⟩; exact hG.reliability_neg_one_ne_zero hq

/-- `SimpleGraph.reliabilityRootSetSimple` is a strict subset of `Graph.reliabilityRootSetMulti`. -/
theorem reliabilityRootSetSimple_ssubset_multi :
    reliabilityRootSetSimple ⊂ Graph.reliabilityRootSetMulti :=
  ⟨reliabilityRootSetSimple_subset_multi, fun hsub ↦
    neg_one_notMem_reliabilityRootSetSimple (hsub Graph.neg_one_mem_reliabilityRootSetMulti)⟩

/-- `1` belongs to `SimpleGraph.reliabilityRootSetSimple`, witnessed by `K₂`. -/
@[simp]
theorem one_mem_reliabilityRootSetSimple : (1 : ℂ) ∈ reliabilityRootSetSimple := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected :=
    SimpleGraph.Connected.mk fun x y ↦ by
      by_cases h : x = y; exacts [h ▸ SimpleGraph.Reachable.rfl, SimpleGraph.Adj.reachable h]
  have hq : (⊤ : SimpleGraph (Fin 2)).reliability (1 : ℂ) = 0 := by
    rw [reliability_def, Graph.reliability_def, ← reliabilityPoly_def,
      reliabilityPoly_completeGraph_two]; simp
  exact ⟨Fin 2, inferInstance, ⊤, hconn, hq⟩

/-- Real elements of `SimpleGraph.reliabilityRootSetSimple` lie in `(-1, 0) ∪ {1}`. -/
theorem reliabilityRootSetSimple_inter_ofReal_subset :
    reliabilityRootSetSimple ∩ Set.range Complex.ofReal ⊆
      Complex.ofReal '' (Set.Ioo (-1 : ℝ) 0 ∪ {1}) := by
  rintro q ⟨hq, r, rfl⟩
  have hmem : (r : ℂ) ∈ Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal :=
    ⟨reliabilityRootSetSimple_subset_multi hq, r, rfl⟩
  obtain ⟨r', hr', heq⟩ := Graph.reliabilityRootSetMulti_inter_ofReal_subset hmem
  have hrr : r' = r := Complex.ofReal_injective heq; subst hrr
  refine ⟨r', ?_, rfl⟩
  rcases hr' with ⟨hr1, hr0⟩ | rfl
  · refine Or.inl ⟨lt_of_le_of_ne hr1 ?_, hr0⟩
    rintro rfl
    exact neg_one_notMem_reliabilityRootSetSimple
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hq)
  · exact Or.inr rfl

/-- **Open Conjecture (Complete-Graph Reliability Roots in the Unit Disk)** (P. Buys, 2026):
for every integer `n ≥ 1`, every root `q ≠ 1` of the all-terminal reliability polynomial
`R(Kₙ; q)` lies strictly inside the open unit disk `‖q‖ < 1`. -/
def CompleteGraphReliabilityRootsInUnitDisk : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin n)).reliability q = 0 → ‖q‖ < 1

/-- Definitional unfolding of `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk`. -/
theorem completeGraphReliabilityRootsInUnitDisk_def :
    CompleteGraphReliabilityRootsInUnitDisk ↔
      ∀ n : ℕ, 1 ≤ n → ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin n)).reliability q = 0 → ‖q‖ < 1 :=
  Iff.rfl

/-- Characterization of `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk` using the open
unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem completeGraphReliabilityRootsInUnitDisk_iff :
    CompleteGraphReliabilityRootsInUnitDisk ↔
      ∀ n : ℕ, 1 ≤ n → ∀ q : ℂ, q ≠ 1 →
        (⊤ : SimpleGraph (Fin n)).reliability q = 0 → q ∈ Metric.ball (0 : ℂ) 1 := by
  simp [completeGraphReliabilityRootsInUnitDisk_def, Metric.mem_ball, dist_zero_right]

/-- The all-terminal reliability polynomial of `K₁` (`⊤ : SimpleGraph (Fin 1)`) is `1`. -/
@[simp]
theorem reliabilityPoly_completeGraph_one :
    (⊤ : SimpleGraph (Fin 1)).reliabilityPoly = 1 := by
  let G₁ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))
  have hconn : G₁.Connected :=
    (connected_ofSimpleGraph_iff (⊤ : SimpleGraph (Fin 1))).mpr
      (SimpleGraph.Connected.mk fun x y ↦ by fin_cases x; fin_cases y; exact Reachable.rfl)
  have hnl : (Graph.Reliability.nonloopEdgeSet G₁).ncard = 0 := by
    have hempty : Graph.Reliability.nonloopEdgeSet G₁ = ∅ := by
      ext e
      simp only [Graph.Reliability.mem_nonloopEdgeSet_iff, mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro x y hxy _; exact hxy (Subsingleton.elim x y)
    rw [hempty, Set.ncard_empty]
  rw [reliabilityPoly_def]
  exact Graph.reliabilityPoly_eq_one_of_nonloopEdgeSet_ncard_zero hconn hnl

private lemma completeGraph_three_connected_pair {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {S : Set (Sym2 (Fin 3))} (h1 : s(a, b) ∈ S) (h2 : s(b, c) ∈ S) :
    (fromEdgeSet S).Connected := by
  have hr : ∀ x : Fin 3, (fromEdgeSet S).Reachable x b := fun x ↦ by
    have hx : x = a ∨ x = b ∨ x = c := by fin_cases x <;> fin_cases a <;> fin_cases b <;>
      fin_cases c <;> first | exact (hab rfl).elim | exact (hbc rfl).elim |
        exact (hac rfl).elim | decide
    rcases hx with rfl | rfl | rfl
    · exact SimpleGraph.Adj.reachable (by simp [h1, hab])
    · exact Reachable.rfl
    · exact (SimpleGraph.Adj.reachable (by simp [h2, hbc])).symm
  exact SimpleGraph.Connected.mk fun x y ↦ (hr x).trans (hr y).symm

private lemma completeGraph_three_disconnected_of_isolated {x : Fin 3}
    {S : Finset (Sym2 (Fin 3))} (hno : ∀ e ∈ S, x ∉ e) :
    ¬ (fromEdgeSet (S : Set (Sym2 (Fin 3)))).Connected := by
  intro hc
  have hne : ∃ y : Fin 3, y ≠ x := by
    fin_cases x; exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  obtain ⟨y, hyx⟩ := hne; obtain ⟨p⟩ := hc x y
  cases p with
  | nil => exact hyx rfl
  | @cons _ z _ h _ => exact hno s(x, z) h.1 (by simp)

/-- The all-terminal reliability polynomial of `K₃` (`⊤ : SimpleGraph (Fin 3)`) is
`(1 - X) ^ 2 * (1 + 2 * X)`. -/
theorem reliabilityPoly_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).reliabilityPoly =
      (1 - Polynomial.X) ^ 2 * (1 + 2 * Polynomial.X) := by
  classical
  let e₀ : Sym2 (Fin 3) := s(0, 1); let e₁ : Sym2 (Fin 3) := s(1, 2)
  let e₂ : Sym2 (Fin 3) := s(0, 2)
  have hE : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {e₀, e₁, e₂} := by
    ext e; induction e with | mk a b =>
      simp only [mem_edgeFinset, mem_edgeSet, top_adj, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  rw [SimpleGraph.reliabilityPoly_eq_sum (⊤ : SimpleGraph (Fin 3)), hE]
  let term : Finset (Sym2 (Fin 3)) → Polynomial ℤ :=
    fun S ↦ if (fromEdgeSet (S : Set (Sym2 (Fin 3)))).Connected
      then (1 - Polynomial.X) ^ S.card * Polynomial.X ^ (({e₀, e₁, e₂} : Finset _).card - S.card)
      else 0
  rw [Finset.sum_filter]
  change ∑ S ∈ ({e₀, e₁, e₂} : Finset (Sym2 (Fin 3))).powerset, term S = _
  have hpow : ({e₀, e₁, e₂} : Finset (Sym2 (Fin 3))).powerset =
      {{e₀, e₁, e₂}, {e₀, e₁}, {e₀, e₂}, {e₁, e₂}, {e₀}, {e₁}, {e₂}, ∅} := by decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsing : ∀ (x : Fin 3) (e : Sym2 (Fin 3)), x ∉ e →
      ¬ (fromEdgeSet (({e} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Connected :=
    fun x e hx ↦ completeGraph_three_disconnected_of_isolated (x := x) (S := {e}) fun f hf ↦ by
      rwa [Finset.mem_singleton.mp hf]
  have hc012 := completeGraph_three_connected_pair (by decide) (by decide) (by decide)
    (a := 0) (b := 1) (c := 2) (S := ↑({e₀, e₁, e₂} : Finset (Sym2 (Fin 3))))
    (by simp [e₀]) (by simp [e₁])
  have hc01 := completeGraph_three_connected_pair (by decide) (by decide) (by decide)
    (a := 0) (b := 1) (c := 2) (S := ↑({e₀, e₁} : Finset (Sym2 (Fin 3))))
    (by simp [e₀]) (by simp [e₁])
  have hc02 := completeGraph_three_connected_pair (by decide) (by decide) (by decide)
    (a := 1) (b := 0) (c := 2) (S := ↑({e₀, e₂} : Finset (Sym2 (Fin 3))))
    (by simp [e₀, Sym2.eq_swap]) (by simp [e₂])
  have hc12 := completeGraph_three_connected_pair (by decide) (by decide) (by decide)
    (a := 1) (b := 2) (c := 0) (S := ↑({e₁, e₂} : Finset (Sym2 (Fin 3))))
    (by simp [e₁]) (by simp [e₂, Sym2.eq_swap])
  have hd0 := hsing 2 e₀ (by decide : (2 : Fin 3) ∉ s(0, 1))
  have hd1 := hsing 0 e₁ (by decide : (0 : Fin 3) ∉ s(1, 2))
  have hd2 := hsing 1 e₂ (by decide : (1 : Fin 3) ∉ s(0, 2))
  have hdE := completeGraph_three_disconnected_of_isolated (x := 0) (S := ∅)
    fun e he ↦ (Finset.notMem_empty e he).elim
  simp only [term, hc012, hc01, hc02, hc12, hd0, hd1, hd2, hdE, ite_true, ite_false, add_zero]
  rw [show ({e₀, e₁, e₂} : Finset (Sym2 (Fin 3))).card = 3 by decide,
    show ({e₀, e₁} : Finset (Sym2 (Fin 3))).card = 2 by decide,
    show ({e₀, e₂} : Finset (Sym2 (Fin 3))).card = 2 by decide,
    show ({e₁, e₂} : Finset (Sym2 (Fin 3))).card = 2 by decide]
  ring

/-- Base case `n = 1` of `CompleteGraphReliabilityRootsInUnitDisk`: `R(K₁; q) = 1` has no roots. -/
theorem completeGraphReliabilityRootsInUnitDisk_one :
    ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin 1)).reliability q = 0 → ‖q‖ < 1 := by
  intro q _ hq
  rw [reliability_def, Graph.reliability_def, ← reliabilityPoly_def,
    reliabilityPoly_completeGraph_one, Polynomial.eval₂_one] at hq
  exact (one_ne_zero hq).elim

/-- Base case `n = 2` of `CompleteGraphReliabilityRootsInUnitDisk`: `R(K₂; q) = 1 - q` vanishes
only at `q = 1`. -/
theorem completeGraphReliabilityRootsInUnitDisk_two :
    ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin 2)).reliability q = 0 → ‖q‖ < 1 := by
  intro q hq1 hq
  rw [reliability_def, Graph.reliability_def, ← reliabilityPoly_def,
    reliabilityPoly_completeGraph_two] at hq
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at hq
  exact (hq1 (sub_eq_zero.mp hq).symm).elim

/-- Base case `n = 3` of `CompleteGraphReliabilityRootsInUnitDisk`: `R(K₃; q) = (1 - q)²(1 + 2q)`
has unique root `q = -1 / 2 ≠ 1`, which satisfies `‖-1 / 2‖ = 1 / 2 < 1`. -/
theorem completeGraphReliabilityRootsInUnitDisk_three :
    ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin 3)).reliability q = 0 → ‖q‖ < 1 := by
  intro q hq1 hq
  rw [reliability_def, Graph.reliability_def, ← reliabilityPoly_def,
    reliabilityPoly_completeGraph_three] at hq
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X, Polynomial.eval₂_ofNat] at hq
  have hlin : 1 + 2 * q = 0 :=
    (mul_eq_zero.mp hq).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hq1.symm))
  rw [show q = -(1 / 2 : ℂ) by linear_combination hlin / 2]; norm_num

/-- Combined unconditional verification of `CompleteGraphReliabilityRootsInUnitDisk` for all
`1 ≤ n ≤ 3`. -/
theorem completeGraphReliabilityRootsInUnitDisk_of_le_three {n : ℕ} (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin n)).reliability q = 0 → ‖q‖ < 1 := by
  interval_cases n
  · exact completeGraphReliabilityRootsInUnitDisk_one
  · exact completeGraphReliabilityRootsInUnitDisk_two
  · exact completeGraphReliabilityRootsInUnitDisk_three

/-- Equivalent reduction of `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk` to `n ≥ 4`. -/
theorem completeGraphReliabilityRootsInUnitDisk_iff_four_le :
    CompleteGraphReliabilityRootsInUnitDisk ↔
      ∀ n : ℕ, 4 ≤ n → ∀ q : ℂ, q ≠ 1 → (⊤ : SimpleGraph (Fin n)).reliability q = 0 → ‖q‖ < 1 := by
  refine ⟨fun h n hn ↦ h n (by omega), fun h n hn1 q hq1 hq ↦ ?_⟩
  by_cases hn3 : n ≤ 3
  · exact completeGraphReliabilityRootsInUnitDisk_of_le_three hn1 hn3 q hq1 hq
  · exact h n (by omega) q hq1 hq

/-- **Open Conjecture (Closure Equality for Simple and Multigraph Reliability Roots)** (P. Buys,
2026): the topological closures of `SimpleGraph.reliabilityRootSetSimple` and
`Graph.reliabilityRootSetMulti` in `ℂ` coincide. -/
def ReliabilityRootClosureSimpleEqMulti : Prop :=
  closure reliabilityRootSetSimple = closure Graph.reliabilityRootSetMulti

/-- Definitional unfolding of `SimpleGraph.ReliabilityRootClosureSimpleEqMulti`. -/
theorem reliabilityRootClosureSimpleEqMulti_def :
    ReliabilityRootClosureSimpleEqMulti ↔
      closure reliabilityRootSetSimple = closure Graph.reliabilityRootSetMulti :=
  Iff.rfl

/-- Because `Z_simple ⊆ Z_multi`, closure equality holds if and only if
`closure Z_multi ⊆ closure Z_simple`. -/
theorem reliabilityRootClosureSimpleEqMulti_iff :
    ReliabilityRootClosureSimpleEqMulti ↔
      closure Graph.reliabilityRootSetMulti ⊆ closure reliabilityRootSetSimple :=
  ⟨fun h ↦ h.symm.subset,
    fun h ↦ Subset.antisymm (closure_mono reliabilityRootSetSimple_subset_multi) h⟩

/-- If both `Z_multi` and `Z_simple` are dense in `ℂ`, then `ReliabilityRootClosureSimpleEqMulti`
holds. -/
theorem reliabilityRootClosureSimpleEqMulti_of_closure_eq_univ
    (hmulti : closure Graph.reliabilityRootSetMulti = Set.univ)
    (hsimple : closure reliabilityRootSetSimple = Set.univ) :
    ReliabilityRootClosureSimpleEqMulti := by
  rw [reliabilityRootClosureSimpleEqMulti_def, hsimple, hmulti]

end SimpleGraph

end RootSetsAndOpenProblems

end
