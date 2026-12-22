/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Optimization.Combinatorial.MatchingPolytopeContraction

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Edmonds' Matching Polytope Theorem

Edmonds' polyhedral characterization of the matching polytope of finite loopless multigraphs and
finite simple graphs under standard Lean axioms, proved via Schrijver's inductive odd-set
contraction and gluing proof (1983).

## Main declarations

- `Optimization.multigraphMatchingPolytope_eq_convexHull`: Edmonds' Matching Polytope Theorem for
  finite loopless multigraphs (`ends : E → Sym2 V`).
- `SimpleGraph.matchingIndicator`, `SimpleGraph.matchingIndicatorSet`,
  `SimpleGraph.matchingIndicatorEquiv`: characteristic vectors of matchings in `G.edgeSet → ℝ`.
- `SimpleGraph.matchingPolytope`, `SimpleGraph.mem_matchingPolytope_iff`,
  `SimpleGraph.convex_matchingPolytope`, `SimpleGraph.isCompact_matchingPolytope`,
  `SimpleGraph.isPolytope_matchingPolytope`: Edmonds' linear inequality description of the
  matching polytope (nonnegativity, vertex degree constraints, and odd-set blossom constraints).
- `SimpleGraph.matchingPolytope_eq_convexHull`, `SimpleGraph.extremePoints_matchingPolytope`:
  Edmonds' Matching Polytope Theorem (1965) identifying `G.matchingPolytope` with the convex hull
  of matching indicator vectors and its extreme points with `G.matchingIndicatorSet`.
- `SimpleGraph.completeGraph_fin_three_half_notMem_matchingPolytope`,
  `SimpleGraph.completeGraph_fin_three_matchingIndicatorSet_card`: sharpness of odd-set
  constraints and concrete extreme-point witness on $K_3$.

## References

* Aleksey Bolotnikov, *On a matching arrangement of a graph and LP-orientations of a matching
  polyhedron*, arXiv:2212.13749 (2022) (source licensed under CC BY 4.0).
-/

public section

open Set Finset
open scoped BigOperators

namespace Optimization

universe u

private lemma sum_subtype_map' {α : Type*} {p : α → Prop}
    (s : Finset {a : α // p a}) (f : α → ℝ) :
    ∑ a ∈ s, f a.val = ∑ a ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩, f a := by
  rw [Finset.sum_map]; rfl

private lemma multigraphMatchingPolytope_subset_convexHull_aux :
    ∀ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → Sym2 V) (_ : ∀ e, ¬(ends e).IsDiag),
      Fintype.card V + Fintype.card E = N →
      multigraphMatchingPolytope ends ⊆ convexHull ℝ (multigraphMatchingIndicatorSet ends) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V E _ _ _ _ ends hloop hN
    have hsub_ext : (multigraphMatchingPolytope ends).extremePoints ℝ ⊆
        convexHull ℝ (multigraphMatchingIndicatorSet ends) := by
      intro x hx_ext
      have hx : x ∈ multigraphMatchingPolytope ends := hx_ext.1
      obtain ⟨hx_nn, hx_deg, hx_odd⟩ := mem_multigraphMatchingPolytope_iff.mp hx
      -- Case 0: `E` is empty
      by_cases hE_empty : IsEmpty E
      · rw [show x = multigraphMatchingIndicator (∅ : Finset E) from
            funext fun e ↦ (hE_empty.false e).elim]
        exact subset_convexHull ℝ _ (mem_multigraphMatchingIndicatorSet_iff.mpr
          ⟨∅, isMultigraphMatching_iff.mpr fun v ↦ by simp, rfl⟩)
      have hE_ne : Nonempty E := not_isEmpty_iff.mp hE_empty
      -- Case 1: `∃ e₀, x e₀ = 0`
      by_cases hzero : ∃ e₀ : E, x e₀ = 0
      · obtain ⟨e₀, he₀⟩ := hzero
        let E' := {e : E // e ≠ e₀}
        let ends' : E' → Sym2 V := fun e ↦ ends e.val
        have hloop' : ∀ e : E', ¬(ends' e).IsDiag := fun e ↦ hloop e.val
        have hx' : (fun e : E' ↦ x e.val) ∈ multigraphMatchingPolytope ends' := by
          refine mem_multigraphMatchingPolytope_iff.mpr ⟨fun e ↦ hx_nn e.val, fun v ↦ ?_,
            fun S hS ↦ ?_⟩
          · have hinj : (multigraphIncEdges ends' v).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                multigraphIncEdges ends v := by
              intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
              exact mem_multigraphIncEdges_iff.mpr
                ((mem_multigraphIncEdges_iff (ends := ends')).mp he')
            rw [sum_subtype_map']
            exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx_nn e).trans
              (hx_deg v)
          · have hinj : (multigraphInnerEdges ends' S).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                multigraphInnerEdges ends S := by
              intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
              exact mem_multigraphInnerEdges_iff.mpr
                ((mem_multigraphInnerEdges_iff (ends := ends')).mp he')
            rw [sum_subtype_map']
            exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx_nn e).trans
              (hx_odd S hS)
        have hlt : Fintype.card V + Fintype.card E' < N := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hE_ne; omega
        let extMap : (E' → ℝ) →ₗ[ℝ] (E → ℝ) :=
          { toFun := fun y e ↦ if h : e = e₀ then 0 else y ⟨e, h⟩
            map_add' := fun y z ↦ by ext e; dsimp; split_ifs <;> simp
            map_smul' := fun r y ↦ by ext e; dsimp; split_ifs <;> simp }
        have hmap_x : extMap (fun e : E' ↦ x e.val) = x := by
          ext e; dsimp [extMap]; split_ifs with h
          · rw [h, he₀]
          · rfl
        have hmap_set : extMap '' multigraphMatchingIndicatorSet ends' ⊆
            multigraphMatchingIndicatorSet ends := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨M', hM', rfl⟩ := mem_multigraphMatchingIndicatorSet_iff.mp hy
          refine mem_multigraphMatchingIndicatorSet_iff.mpr
            ⟨M'.map ⟨Subtype.val, Subtype.val_injective⟩,
              isMultigraphMatching_iff.mpr fun v ↦ by
                rw [Finset.filter_map, Finset.card_map]
                exact (isMultigraphMatching_iff.mp hM') v, ?_⟩
          ext e; dsimp [extMap]
          simp only [multigraphMatchingIndicator_apply]
          by_cases h : e = e₀
          · subst h; simp
          · simp [h]
        rw [← hmap_x]
        exact (convexHull_mono hmap_set) (by
          rw [← extMap.image_convexHull]
          exact Set.mem_image_of_mem extMap (ih _ hlt V E' ends' hloop' rfl hx'))
      push Not at hzero
      have hx_pos : ∀ e : E, 0 < x e := fun e ↦ lt_of_le_of_ne (hx_nn e) (Ne.symm (hzero e))
      -- Case 2: `∃ e₀, x e₀ = 1`
      by_cases hone : ∃ e₀ : E, x e₀ = 1
      · obtain ⟨e₀, he₀⟩ := hone
        have hdisj_e : ∀ e : E, e ≠ e₀ → ∀ v : V, v ∈ ends e₀ → v ∉ ends e := by
          intro e hene v hv0 hve
          have hpair : ({e₀, e} : Finset E) ⊆ multigraphIncEdges ends v := Finset.insert_subset
            (mem_multigraphIncEdges_iff.mpr hv0)
            (Finset.singleton_subset_iff.mpr (mem_multigraphIncEdges_iff.mpr hve))
          have h2 : x e₀ + x e ≤ ∑ f ∈ multigraphIncEdges ends v, x f := by
            rw [← Finset.sum_pair hene.symm]
            exact Finset.sum_le_sum_of_subset_of_nonneg hpair fun f _ _ ↦ hx_nn f
          linarith [hx_deg v, hx_pos e]
        let E' := {e : E // e ≠ e₀}
        let ends' : E' → Sym2 V := fun e ↦ ends e.val
        have hloop' : ∀ e : E', ¬(ends' e).IsDiag := fun e ↦ hloop e.val
        have hx' : (fun e : E' ↦ x e.val) ∈ multigraphMatchingPolytope ends' := by
          refine mem_multigraphMatchingPolytope_iff.mpr ⟨fun e ↦ hx_nn e.val, fun v ↦ ?_,
            fun S hS ↦ ?_⟩
          · have hinj : (multigraphIncEdges ends' v).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                multigraphIncEdges ends v := by
              intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
              exact mem_multigraphIncEdges_iff.mpr
                ((mem_multigraphIncEdges_iff (ends := ends')).mp he')
            rw [sum_subtype_map']
            exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx_nn e).trans
              (hx_deg v)
          · have hinj : (multigraphInnerEdges ends' S).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
                multigraphInnerEdges ends S := by
              intro e he; obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
              exact mem_multigraphInnerEdges_iff.mpr
                ((mem_multigraphInnerEdges_iff (ends := ends')).mp he')
            rw [sum_subtype_map']
            exact (Finset.sum_le_sum_of_subset_of_nonneg hinj fun e _ _ ↦ hx_nn e).trans
              (hx_odd S hS)
        have hlt : Fintype.card V + Fintype.card E' < N := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr hE_ne; omega
        let extAff : (E' → ℝ) →ᵃ[ℝ] (E → ℝ) :=
          { toFun := fun y e ↦ if h : e = e₀ then 1 else y ⟨e, h⟩
            linear :=
              { toFun := fun y e ↦ if h : e = e₀ then 0 else y ⟨e, h⟩
                map_add' := fun y z ↦ by ext e; dsimp; split_ifs <;> simp
                map_smul' := fun r y ↦ by ext e; dsimp; split_ifs <;> simp }
            map_vadd' := fun p v ↦ by ext e; dsimp; split_ifs <;> simp }
        have hmap_x : extAff (fun e : E' ↦ x e.val) = x := by
          ext e; dsimp [extAff]; split_ifs with h
          · rw [h, he₀]
          · rfl
        have hmap_set : extAff '' multigraphMatchingIndicatorSet ends' ⊆
            multigraphMatchingIndicatorSet ends := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨M', hM', rfl⟩ := mem_multigraphMatchingIndicatorSet_iff.mp hy
          let M : Finset E := insert e₀ (M'.map ⟨Subtype.val, Subtype.val_injective⟩)
          refine mem_multigraphMatchingIndicatorSet_iff.mpr
            ⟨M, isMultigraphMatching_iff.mpr fun v ↦ ?_, ?_⟩
          · by_cases hv : v ∈ ends e₀
            · have hsub : M.filter (fun e ↦ v ∈ ends e) ⊆ {e₀} := fun e he ↦ by
                rw [Finset.mem_singleton]; by_contra hene
                obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp
                  ((Finset.mem_insert.mp (Finset.mem_filter.mp he).1).resolve_left hene)
                exact hdisj_e e'.val e'.property v hv (Finset.mem_filter.mp he).2
              exact (Finset.card_le_card hsub).trans (by simp)
            · have heq : (M.filter fun e ↦ v ∈ ends e) =
                  (M'.filter fun e ↦ v ∈ ends' e).map ⟨Subtype.val, Subtype.val_injective⟩ := by
                ext e; simp only [M, ends', Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨rfl | ⟨e', he', rfl⟩, h2⟩
                  · exact (hv h2).elim
                  · exact ⟨e', ⟨he', h2⟩, rfl⟩
                · rintro ⟨e', ⟨he', h2⟩, rfl⟩; exact ⟨Or.inr ⟨e', he', rfl⟩, h2⟩
              rw [heq, Finset.card_map]; exact (isMultigraphMatching_iff.mp hM') v
          · ext e; dsimp [extAff, M]; simp only [multigraphMatchingIndicator_apply]
            by_cases h : e = e₀
            · subst h; simp
            · simp [h]
        rw [← hmap_x]
        exact (convexHull_mono hmap_set) (by
          rw [← extAff.image_convexHull]
          exact Set.mem_image_of_mem extAff (ih _ hlt V E' ends' hloop' rfl hx'))
      push Not at hone
      have hx_lt_one : ∀ e : E, x e < 1 := fun e ↦
        lt_of_le_of_ne (le_one_of_mem_multigraphMatchingPolytope hx e) (hone e)
      -- Case 3: Isolated vertex
      by_cases hiso : ∃ v₀ : V, multigraphIncEdges ends v₀ = ∅
      · obtain ⟨v₀, hv₀⟩ := hiso
        have he_not : ∀ e : E, ∀ u ∈ ends e, u ≠ v₀ := fun e u hu huv ↦
          Finset.notMem_empty e (hv₀ ▸ mem_multigraphIncEdges_iff.mpr (huv ▸ hu))
        let ends' := inducedEnds ends (· ≠ v₀)
        have hx' := restrict_mem_induced_multigraphMatchingPolytope (· ≠ v₀) hx
        let eEquiv : {e : E // ∀ u ∈ ends e, u ≠ v₀} ≃ E :=
          ⟨Subtype.val, fun e ↦ ⟨e, he_not e⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        have hlt : Fintype.card {v : V // v ≠ v₀} +
            Fintype.card {e : E // ∀ u ∈ ends e, u ≠ v₀} < N := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_congr eEquiv]
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩; omega
        let L : ({e : E // ∀ u ∈ ends e, u ≠ v₀} → ℝ) →ₗ[ℝ] (E → ℝ) :=
          (LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) eEquiv).toLinearMap
        have hL_x : L (fun e ↦ x e.val) = x := by ext e; rfl
        have hL_set : L '' multigraphMatchingIndicatorSet ends' ⊆
            multigraphMatchingIndicatorSet ends := by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨M', hM', rfl⟩ := mem_multigraphMatchingIndicatorSet_iff.mp hy
          refine mem_multigraphMatchingIndicatorSet_iff.mpr
            ⟨M'.map ⟨Subtype.val, Subtype.val_injective⟩,
              isMultigraphMatching_iff.mpr fun v ↦ ?_, ?_⟩
          · by_cases hv : v = v₀
            · subst hv
              have hempty : (M'.map ⟨Subtype.val, Subtype.val_injective⟩).filter
                  (fun e ↦ v ∈ ends e) = ∅ := by
                ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨_, h⟩; exact he_not e v h rfl
              rw [hempty]; simp
            · have heq : ((M'.map ⟨Subtype.val, Subtype.val_injective⟩).filter
                  fun e ↦ v ∈ ends e) =
                  (M'.filter fun e ↦ (⟨v, hv⟩ : {w : V // w ≠ v₀}) ∈ ends' e).map
                    ⟨Subtype.val, Subtype.val_injective⟩ := by
                ext e; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨⟨e', he', rfl⟩, hve⟩
                  exact ⟨e', ⟨he', (mem_inducedEnds_iff ends (· ≠ v₀) e' _).mpr hve⟩, rfl⟩
                · rintro ⟨e', ⟨he', hve⟩, rfl⟩
                  exact ⟨⟨e', he', rfl⟩, (mem_inducedEnds_iff ends (· ≠ v₀) e' _).mp hve⟩
              rw [heq, Finset.card_map]; exact (isMultigraphMatching_iff.mp hM') ⟨v, hv⟩
          · ext e
            change multigraphMatchingIndicator (M'.map ⟨Subtype.val, Subtype.val_injective⟩) e =
              multigraphMatchingIndicator M' ⟨e, he_not e⟩
            simp only [multigraphMatchingIndicator_apply, Finset.mem_map,
              Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
            exact if_congr ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨he_not e, h⟩⟩ rfl rfl
        rw [← hL_x]
        exact (convexHull_mono hL_set) (by
          rw [← L.image_convexHull]
          exact Set.mem_image_of_mem L
            (ih _ hlt _ _ ends' (inducedEnds_loopless hloop _) rfl hx'))
      push Not at hiso
      have hdeg_pos : ∀ v : V, 0 < (multigraphIncEdges ends v).card := fun v ↦
        Finset.card_pos.mpr (hiso v)
      have hV_ne : Nonempty V := by
        obtain ⟨e⟩ := hE_ne; cases h : ends e with | mk a _ => exact ⟨a⟩
      -- Case 4: Disconnected underlying graph
      by_cases hconn : ¬(multigraphSimpleGraph ends hloop).Connected
      · classical
        obtain ⟨v₀⟩ := hV_ne
        let H := multigraphSimpleGraph ends hloop
        let A : Finset V := Finset.univ.filter fun v ↦ H.Reachable v₀ v
        have hAne : A.Nonempty :=
          ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩⟩
        have hAcne : (Finset.univ \ A).Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
          apply hconn; refine { preconnected := fun u v ↦ ?_, nonempty := ⟨v₀⟩ }
          have hr : ∀ w : V, H.Reachable v₀ w := fun w ↦ by
            by_contra hw
            exact Finset.notMem_empty w
              (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [A, hw]⟩)
          exact (hr u).symm.trans (hr v)
        have hno_cross : ∀ e : E, (∀ u ∈ ends e, u ∈ A) ∨ (∀ u ∈ ends e, u ∉ A) := fun e ↦ by
          cases h : ends e with
          | mk a b =>
            have hab : H.Adj a b := multigraphSimpleGraph_adj.mpr ⟨e, h⟩
            by_cases ha : a ∈ A
            · left; intro u hu; rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact ha
              · exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hab.reachable⟩
            · right; intro u hu; rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact ha
              · exact fun hb ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (Finset.mem_filter.mp hb).2.trans hab.symm.reachable⟩)
        let e₁ := inducedEnds ends (· ∈ A); let e₂ := inducedEnds ends (· ∉ A)
        have hV1_lt : Fintype.card {v : V // v ∈ A} < Fintype.card V := by
          rw [Fintype.card_coe]; obtain ⟨w, hw⟩ := hAcne
          exact Finset.card_lt_card ⟨Finset.subset_univ A, fun hsub ↦
            (Finset.mem_sdiff.mp hw).2 (hsub (Finset.mem_univ w))⟩
        have hV2_lt : Fintype.card {v : V // v ∉ A} < Fintype.card V := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          have := Finset.card_pos.mpr hAne; omega
        have hx₁_hull := ih _
          (by have := Fintype.card_subtype_le (p := fun e : E ↦ ∀ u ∈ ends e, u ∈ A); omega)
          _ _ e₁ (inducedEnds_loopless hloop _) rfl
          (by convert restrict_mem_induced_multigraphMatchingPolytope (· ∈ A) hx)
        have hx₂_hull := ih _
          (by have := Fintype.card_subtype_le (p := fun e : E ↦ ∀ u ∈ ends e, u ∉ A); omega)
          _ _ e₂ (inducedEnds_loopless hloop _) rfl
          (by convert restrict_mem_induced_multigraphMatchingPolytope (· ∉ A) hx)
        rw [show multigraphMatchingIndicatorSet e₁ =
              ((multigraphMatchings e₁).image multigraphMatchingIndicator : Set _) from by
            ext; simp, Finset.mem_convexHull'] at hx₁_hull
        rw [show multigraphMatchingIndicatorSet e₂ =
              ((multigraphMatchings e₂).image multigraphMatchingIndicator : Set _) from by
            ext; simp, Finset.mem_convexHull'] at hx₂_hull
        obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_eq⟩ := hx₁_hull
        obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_eq⟩ := hx₂_hull
        let S₁ := (multigraphMatchings e₁).image multigraphMatchingIndicator
        let S₂ := (multigraphMatchings e₂).image multigraphMatchingIndicator
        have hS₁_sum : ∑ y₁ ∈ S₁, w₁ y₁ = 1 := hw₁_sum
        have hS₂_sum : ∑ y₂ ∈ S₂, w₂ y₂ = 1 := hw₂_sum
        have hx_eq : x = ∑ p ∈ S₁ ×ˢ S₂, (w₁ p.1 * w₂ p.2) •
            (fun e : E ↦ if h : ∀ u ∈ ends e, u ∈ A then p.1 ⟨e, h⟩
              else p.2 ⟨e, (hno_cross e).resolve_left h⟩) := by
          ext e; rw [Finset.sum_product, Finset.sum_apply]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs with h
          · calc x e = (∑ y₁ ∈ S₁, w₁ y₁ • y₁) ⟨e, h⟩ := (congrFun hw₁_eq ⟨e, h⟩).symm
              _ = ∑ y₁ ∈ S₁, w₁ y₁ * y₁ ⟨e, h⟩ * ∑ y₂ ∈ S₂, w₂ y₂ := by
                  simp [Finset.sum_apply, hS₂_sum]
              _ = ∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂, w₁ y₁ * w₂ y₂ * y₁ ⟨e, h⟩ :=
                  Finset.sum_congr rfl fun y₁ _ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · calc x e = (∑ y₂ ∈ S₂, w₂ y₂ • y₂) ⟨e, (hno_cross e).resolve_left h⟩ :=
                  (congrFun hw₂_eq ⟨e, (hno_cross e).resolve_left h⟩).symm
              _ = (∑ y₁ ∈ S₁, w₁ y₁) *
                    ∑ y₂ ∈ S₂, w₂ y₂ * y₂ ⟨e, (hno_cross e).resolve_left h⟩ := by
                  simp [Finset.sum_apply, hS₁_sum]
              _ = ∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂, w₁ y₁ * w₂ y₂ *
                    y₂ ⟨e, (hno_cross e).resolve_left h⟩ := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y₁ _ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hx_eq]
        refine (convex_convexHull ℝ (multigraphMatchingIndicatorSet ends)).sum_mem
          (fun p hp ↦ mul_nonneg (hw₁_nn p.1 (Finset.mem_product.mp hp).1)
            (hw₂_nn p.2 (Finset.mem_product.mp hp).2))
          (by rw [Finset.sum_product, ← Finset.sum_mul_sum, hw₁_sum, hw₂_sum, mul_one])
          fun p hp ↦ subset_convexHull ℝ _ ?_
        obtain ⟨M₁, hM₁, hM₁eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
        obtain ⟨M₂, hM₂, hM₂eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).2
        let M : Finset E :=
          M₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            M₂.map ⟨Subtype.val, Subtype.val_injective⟩
        refine mem_multigraphMatchingIndicatorSet_iff.mpr
          ⟨M, isMultigraphMatching_iff.mpr fun v ↦ ?_, ?_⟩
        · by_cases hv : v ∈ A
          · have heq : (M.filter fun e ↦ v ∈ ends e) =
                (M₁.filter fun e ↦ (⟨v, hv⟩ : {w : V // w ∈ A}) ∈ e₁ e).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
              ext e; simp only [M, Finset.mem_filter, Finset.mem_union, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨⟨e₁', he₁', rfl⟩ | ⟨e₂', _, rfl⟩, hve⟩
                · exact ⟨e₁', ⟨he₁', (mem_inducedEnds_iff ends (· ∈ A) e₁' _).mpr hve⟩, rfl⟩
                · exact (e₂'.property v hve hv).elim
              · rintro ⟨e₁', ⟨he₁', hve⟩, rfl⟩
                exact ⟨Or.inl ⟨e₁', he₁', rfl⟩, (mem_inducedEnds_iff ends (· ∈ A) e₁' _).mp hve⟩
            rw [heq, Finset.card_map]
            exact (isMultigraphMatching_iff.mp (mem_multigraphMatchings_iff.mp hM₁)) ⟨v, hv⟩
          · have heq : (M.filter fun e ↦ v ∈ ends e) =
                (M₂.filter fun e ↦ (⟨v, hv⟩ : {w : V // w ∉ A}) ∈ e₂ e).map
                  ⟨Subtype.val, Subtype.val_injective⟩ := by
              ext e; simp only [M, Finset.mem_filter, Finset.mem_union, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨⟨e₁', _, rfl⟩ | ⟨e₂', he₂', rfl⟩, hve⟩
                · exact (hv (e₁'.property v hve)).elim
                · exact ⟨e₂', ⟨he₂', (mem_inducedEnds_iff ends (· ∉ A) e₂' _).mpr hve⟩, rfl⟩
              · rintro ⟨e₂', ⟨he₂', hve⟩, rfl⟩
                exact ⟨Or.inr ⟨e₂', he₂', rfl⟩, (mem_inducedEnds_iff ends (· ∉ A) e₂' _).mp hve⟩
            rw [heq, Finset.card_map]
            exact (isMultigraphMatching_iff.mp (mem_multigraphMatchings_iff.mp hM₂)) ⟨v, hv⟩
        · rw [← hM₁eq, ← hM₂eq]; ext e
          split_ifs with h
          · have hiff : e ∈ M ↔ (⟨e, h⟩ : {f : E // ∀ u ∈ ends f, u ∈ A}) ∈ M₁ := by
              simp only [M, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · rintro (⟨e₁', he₁', rfl⟩ | ⟨e₂', _, rfl⟩)
                · exact he₁'
                · obtain ⟨u, hu⟩ : ∃ u : V, u ∈ ends e₂'.val := by
                    cases he : ends e₂'.val with | mk a _ => exact ⟨a, by simp⟩
                  exact (e₂'.property u hu (h u hu)).elim
              · intro h1; exact Or.inl ⟨⟨e, h⟩, h1, rfl⟩
            simp only [multigraphMatchingIndicator_apply, hiff]
          · have hiff : e ∈ M ↔
                (⟨e, (hno_cross e).resolve_left h⟩ : {f : E // ∀ u ∈ ends f, u ∉ A}) ∈ M₂ := by
              simp only [M, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
              constructor
              · rintro (⟨e₁', _, rfl⟩ | ⟨e₂', he₂', rfl⟩)
                · exact (h e₁'.property).elim
                · exact he₂'
              · intro h2; exact Or.inr ⟨⟨e, (hno_cross e).resolve_left h⟩, h2, rfl⟩
            simp only [multigraphMatchingIndicator_apply, hiff]
      push Not at hconn
      -- Case 5: Proper tight odd set `S` (`3 ≤ S.card < card V`)
      by_cases htightS : ∃ S : Finset V, Odd S.card ∧ 3 ≤ S.card ∧ S.card < Fintype.card V ∧
          ∑ e ∈ multigraphInnerEdges ends S, x e = (((S.card - 1) / 2 : ℕ) : ℝ)
      · obtain ⟨S, hS_odd, hS_ge3, hS_lt, hS_tight⟩ := htightS
        have hV1_lt : Fintype.card {v : V // v ∈ S} < Fintype.card V := by
          rw [Fintype.card_coe]; exact hS_lt
        have hV2_lt : Fintype.card (Option {v : V // v ∉ S}) < Fintype.card V := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]; omega
        have hx₁_hull := ih _
          (by have := Fintype.card_subtype_le (p := fun e : E ↦ ∀ u ∈ ends e, u ∈ S); omega)
          _ _ (inducedEnds ends (· ∈ S)) (inducedEnds_loopless hloop _) rfl
          (by convert restrict_mem_induced_multigraphMatchingPolytope (· ∈ S) hx)
        have hx₂_hull := ih _
          (by have := Fintype.card_subtype_le (p := fun e : E ↦ ¬∀ u ∈ ends e, u ∈ S); omega)
          _ _ (contractEnds ends S) (contractEnds_loopless hloop S) rfl
          (restrict_mem_contract_multigraphMatchingPolytope hloop S hS_odd hx hS_tight)
        exact mem_convexHull_of_tight_oddSet hloop S hS_odd hx hS_tight hx₁_hull hx₂_hull
      push Not at htightS
      -- Case 6 (Residual): connected, `0 < x e < 1`, no isolated vertex, no proper tight odd set
      exfalso
      let W : Finset V := Finset.univ.filter fun v ↦ ∑ e ∈ multigraphIncEdges ends v, x e = 1
      have hcard_conn : Fintype.card V - 1 ≤ Fintype.card E :=
        card_sub_one_le_edges_of_connected hloop hconn
      have hdeg_ge2_of_W : ∀ v ∈ W, 2 ≤ (multigraphIncEdges ends v).card := fun v hv ↦ by
        have hpos := hdeg_pos v; by_contra hlt2
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : (multigraphIncEdges ends v).card = 1)
        have hv1 := (Finset.mem_filter.mp hv).2; rw [he, Finset.sum_singleton] at hv1
        exact (hx_lt_one e).ne hv1
      have hinner_card1 : ∀ S : Finset V, S.card = 1 → multigraphInnerEdges ends S = ∅ :=
        fun S hS1 ↦ by
          ext e; simp only [mem_multigraphInnerEdges_iff, Finset.notMem_empty, iff_false]
          intro hall
          have h2 := sym2_card_eq_two (hloop e)
          have := Finset.card_le_card (show Finset.univ.filter (fun v ↦ v ∈ ends e) ⊆ S from
            fun v hv ↦ hall v (Finset.mem_filter.mp hv).2)
          omega
      by_cases huniv_tight : Odd (Fintype.card V) ∧ 3 ≤ Fintype.card V ∧
          ∑ e : E, x e = (((Fintype.card V - 1) / 2 : ℕ) : ℝ)
      · obtain ⟨hV_odd, hV_ge3, hV_tight⟩ := huniv_tight
        obtain ⟨k, hk⟩ := hV_odd; have hdiv : (Fintype.card V - 1) / 2 = k := by omega
        rw [hdiv] at hV_tight
        have hW_le : W.card ≤ Fintype.card V - 2 := by
          by_contra hgt
          have hsum_all : ∑ v : V, ∑ e ∈ multigraphIncEdges ends v, x e = 2 * (k : ℝ) := by
            rw [sum_multigraphIncEdges_univ hloop, hV_tight]
          have hW_sum : ∑ v ∈ W, ∑ e ∈ multigraphIncEdges ends v, x e = (W.card : ℝ) := by
            calc ∑ v ∈ W, ∑ e ∈ multigraphIncEdges ends v, x e = ∑ _v ∈ W, (1 : ℝ) :=
                  Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
              _ = (W.card : ℝ) := by simp
          have hW_lt_V : W.card < Fintype.card V := by
            by_contra hge
            have hWeq : W = Finset.univ := Finset.eq_univ_of_card W
              (le_antisymm (Finset.card_le_univ W) (not_lt.mp hge))
            rw [hWeq, Finset.card_univ] at hW_sum
            have hkR : (Fintype.card V : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
            linarith
          obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ W := by
            by_contra hall; push Not at hall
            have : W = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
            rw [this, Finset.card_univ] at hW_lt_V; omega
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hdeg_pos v₀)
          have hcompl_pos : 0 < ∑ v ∈ Finset.univ \ W, ∑ e ∈ multigraphIncEdges ends v, x e :=
            lt_of_lt_of_le
              (lt_of_lt_of_le (hx_pos e₀) (Finset.single_le_sum (fun e _ ↦ hx_nn e) he₀))
              (Finset.single_le_sum (fun v _ ↦ Finset.sum_nonneg fun e _ ↦ hx_nn e)
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv₀⟩))
          have hsplit : ∑ v ∈ W, ∑ e ∈ multigraphIncEdges ends v, x e +
              ∑ v ∈ Finset.univ \ W, ∑ e ∈ multigraphIncEdges ends v, x e =
              ∑ v : V, ∑ e ∈ multigraphIncEdges ends v, x e := by
            rw [add_comm, Finset.sum_sdiff (Finset.subset_univ W)]
          have hW_real : 2 * (k : ℝ) ≤ (W.card : ℝ) := by
            exact_mod_cast (show 2 * k ≤ W.card by omega)
          linarith
        let Φ : (E → ℝ) →ₗ[ℝ] (Option W → ℝ) :=
          { toFun := fun w o ↦ match o with
              | none => ∑ e : E, w e
              | some v => ∑ e ∈ multigraphIncEdges ends v.val, w e
            map_add' := fun w₁ w₂ ↦ by ext o; cases o <;> simp [Finset.sum_add_distrib]
            map_smul' := fun r w ↦ by ext o; cases o <;> simp [← Finset.mul_sum] }
        have hΦ_inj : Function.Injective Φ := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
          have hΦ0 : Φ w = 0 := LinearMap.mem_ker.mp hw
          refine extremePoint_multigraphMatchingPolytope_kernel_trivial hx_ext w
            (fun e he ↦ ((hx_pos e).ne' he).elim)
            (fun v hv ↦ congrFun hΦ0 (some ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩))
            (fun S hS hStight ↦ ?_)
          by_cases hS1 : S.card < 3
          · rw [hinner_card1 S (by obtain ⟨m, hm⟩ := hS; omega), Finset.sum_empty]
          · by_cases hSlt : S.card < Fintype.card V
            · exact (htightS S hS (by omega) hSlt hStight).elim
            · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S
                (le_antisymm (Finset.card_le_univ S) (not_lt.mp hSlt))
              rw [show multigraphInnerEdges ends S = Finset.univ by ext e; simp [hSuniv]]
              exact congrFun hΦ0 none
        have hE_le : Fintype.card E ≤ W.card + 1 := by
          have := LinearMap.finrank_le_finrank_of_injective hΦ_inj
          simpa [Module.finrank_pi, Fintype.card_option, Fintype.card_coe] using this
        have hE_eq : Fintype.card E = Fintype.card V - 1 := by omega
        obtain ⟨col, hcol⟩ := exists_bipartition_of_tree hloop hconn hE_eq
        let A₀ := Finset.univ.filter fun v : V ↦ col v = false
        let A₁ := Finset.univ.filter fun v : V ↦ col v = true
        have hpart_card : A₀.card + A₁.card = Fintype.card V := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun v ↦ col v = false)
          rw [show Finset.univ.filter (fun v : V ↦ ¬col v = false) = A₁ by ext v; simp [A₁],
            Finset.card_univ] at this; exact this
        have hcut_col : ∀ b : Bool, ∀ e : E,
            ((Finset.univ.filter fun v ↦ col v = b).filter fun v ↦ v ∈ ends e).card = 1 := by
          intro b e; cases h : ends e with
          | mk u v =>
            have hne := hcol e u v h
            have hfilt : ((Finset.univ.filter fun w ↦ col w = b).filter fun w ↦ w ∈ s(u, v)) =
                if col u = b then {u} else {v} := by
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff]
              by_cases hu : col u = b
              · have hv : col v ≠ b := fun hv' ↦ hne (hu.trans hv'.symm)
                simp only [hu, ↓reduceIte, Finset.mem_singleton]
                exact ⟨fun ⟨hw, h'⟩ ↦ h'.elim id (fun hwv ↦ (hv (hwv ▸ hw)).elim),
                  fun hw ↦ ⟨hw ▸ hu, Or.inl hw⟩⟩
              · have hv : col v = b := by
                  cases hcu : col u <;> cases hcv : col v <;> cases b <;> simp_all
                simp only [hu, ↓reduceIte, Finset.mem_singleton]
                exact ⟨fun ⟨hw, h'⟩ ↦ h'.elim (fun hwu ↦ (hu (hwu ▸ hw)).elim) id,
                  fun hw ↦ ⟨hw ▸ hv, Or.inr hw⟩⟩
            rw [hfilt]; split_ifs <;> simp
        obtain ⟨A, hA_le, hA_cut⟩ : ∃ A : Finset V, A.card ≤ k ∧
            ∀ e : E, (A.filter fun v ↦ v ∈ ends e).card = 1 :=
          if h0 : A₀.card ≤ k then ⟨A₀, h0, hcut_col false⟩ else ⟨A₁, by omega, hcut_col true⟩
        have hsum_A : ∀ y : E → ℝ,
            ∑ v ∈ A, ∑ e ∈ multigraphIncEdges ends v, y e = ∑ e : E, y e := fun y ↦ by
          simp only [multigraphIncEdges_def, Finset.sum_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, hA_cut e, one_nsmul]
        have hA_sub_W : A ⊆ W := fun v hvA ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          by_contra hne
          have hlt := Finset.sum_lt_sum (fun u _ ↦ hx_deg u)
            ⟨v, hvA, lt_of_le_of_ne (hx_deg v) hne⟩
          rw [hsum_A x, hV_tight, Finset.sum_const, nsmul_eq_mul, mul_one] at hlt
          have : (A.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hA_le
          linarith⟩
        let Ψ : (E → ℝ) →ₗ[ℝ] (W → ℝ) :=
          { toFun := fun w v ↦ ∑ e ∈ multigraphIncEdges ends v.val, w e
            map_add' := fun w₁ w₂ ↦ by ext v; simp [Finset.sum_add_distrib]
            map_smul' := fun r w ↦ by ext v; simp [← Finset.mul_sum] }
        have hΨ_inj : Function.Injective Ψ := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
          have hΨ0 : Ψ w = 0 := LinearMap.mem_ker.mp hw
          exact hΦ_inj ((show Φ w = 0 by
            ext o; cases o with
            | none =>
              change ∑ e : E, w e = 0; rw [← hsum_A w]
              exact Finset.sum_eq_zero fun v hv ↦ congrFun hΨ0 ⟨v, hA_sub_W hv⟩
            | some v => exact congrFun hΨ0 v).trans (map_zero Φ).symm)
        have hE_le_W : Fintype.card E ≤ W.card := by
          have := LinearMap.finrank_le_finrank_of_injective hΨ_inj
          simpa [Module.finrank_pi, Fintype.card_coe] using this
        omega
      · let Ψ : (E → ℝ) →ₗ[ℝ] (W → ℝ) :=
          { toFun := fun w v ↦ ∑ e ∈ multigraphIncEdges ends v.val, w e
            map_add' := fun w₁ w₂ ↦ by ext v; simp [Finset.sum_add_distrib]
            map_smul' := fun r w ↦ by ext v; simp [← Finset.mul_sum] }
        have hΨ_inj : Function.Injective Ψ := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
          have hΨ0 : Ψ w = 0 := LinearMap.mem_ker.mp hw
          refine extremePoint_multigraphMatchingPolytope_kernel_trivial hx_ext w
            (fun e he ↦ ((hx_pos e).ne' he).elim)
            (fun v hv ↦ congrFun hΨ0 ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
            (fun S hS hStight ↦ ?_)
          by_cases hS1 : S.card < 3
          · rw [hinner_card1 S (by obtain ⟨m, hm⟩ := hS; omega), Finset.sum_empty]
          · by_cases hSlt : S.card < Fintype.card V
            · exact (htightS S hS (by omega) hSlt hStight).elim
            · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S
                (le_antisymm (Finset.card_le_univ S) (not_lt.mp hSlt))
              have hinner : multigraphInnerEdges ends S = Finset.univ := by
                ext e; simp [hSuniv]
              rw [hinner] at hStight; rw [hSuniv, Finset.card_univ] at hS hS1 hStight
              exact (huniv_tight ⟨hS, by omega, hStight⟩).elim
        have hE_le_W : Fintype.card E ≤ W.card := by
          have := LinearMap.finrank_le_finrank_of_injective hΨ_inj
          simpa [Module.finrank_pi, Fintype.card_coe] using this
        have hsum_deg : ∑ v : V, (multigraphIncEdges ends v).card = 2 * Fintype.card E := by
          have h := sum_multigraphIncEdges_univ hloop (fun _ ↦ (1 : ℝ))
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h
          exact_mod_cast h
        by_cases hW_lt : W.card < Fintype.card V
        · have hsplit : ∑ v ∈ W, (multigraphIncEdges ends v).card +
              ∑ v ∈ Finset.univ \ W, (multigraphIncEdges ends v).card =
              ∑ v : V, (multigraphIncEdges ends v).card := by
            rw [add_comm, Finset.sum_sdiff (Finset.subset_univ W)]
          have h1 : 2 * W.card ≤ ∑ v ∈ W, (multigraphIncEdges ends v).card :=
            (show 2 * W.card = ∑ _v ∈ W, 2 by simp [mul_comm]) ▸ Finset.sum_le_sum hdeg_ge2_of_W
          have h2 : Fintype.card V - W.card ≤
              ∑ v ∈ Finset.univ \ W, (multigraphIncEdges ends v).card :=
            (show Fintype.card V - W.card = ∑ _v ∈ Finset.univ \ W, 1 by
              simp [Finset.card_sdiff]) ▸
              Finset.sum_le_sum fun v _ ↦ hdeg_pos v
          omega
        · have hW_eq : W = Finset.univ := Finset.eq_univ_of_card W
            (le_antisymm (Finset.card_le_univ W) (not_lt.mp hW_lt))
          have hdeg_ge2 : ∀ v : V, 2 ≤ (multigraphIncEdges ends v).card := fun v ↦
            hdeg_ge2_of_W v (hW_eq ▸ Finset.mem_univ v)
          have h2V : 2 * Fintype.card V ≤ ∑ v : V, (multigraphIncEdges ends v).card :=
            (show 2 * Fintype.card V = ∑ _v : V, 2 by simp [mul_comm]) ▸
              Finset.sum_le_sum fun v _ ↦ hdeg_ge2 v
          have hE_eq_V : Fintype.card E = Fintype.card V := by
            have := Finset.card_le_univ W; omega
          have hreg : ∀ v : V, (multigraphIncEdges ends v).card = 2 := fun v ↦ by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u _ ↦ hdeg_ge2 u)
              ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hdeg_ge2 v) (Ne.symm hne)⟩
            simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt; omega
          rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
          · obtain ⟨w, hw_ne, hw_ker⟩ :=
              exists_nonzero_kernel_of_two_regular_even hloop hconn hreg heven
            exact hw_ne (hΨ_inj ((show Ψ w = 0 by ext v; exact hw_ker v.val).trans
              (map_zero Ψ).symm))
          · have hsum_x : 2 * ∑ e : E, x e = (Fintype.card V : ℝ) := by
              rw [← sum_multigraphIncEdges_univ hloop]
              calc ∑ v : V, ∑ e ∈ multigraphIncEdges ends v, x e
                  = ∑ _v : V, (1 : ℝ) := Finset.sum_congr rfl fun v _ ↦ by
                      have hvW : v ∈ W := hW_eq ▸ Finset.mem_univ v
                      exact (Finset.mem_filter.mp hvW).2
                _ = (Fintype.card V : ℝ) := by simp
            have hbound := hx_odd Finset.univ (by rw [Finset.card_univ]; exact hodd)
            rw [show multigraphInnerEdges ends Finset.univ = Finset.univ by ext e; simp,
              Finset.card_univ] at hbound
            obtain ⟨k, hk⟩ := hodd; have hdiv : (Fintype.card V - 1) / 2 = k := by omega
            rw [hdiv] at hbound
            have hkR : (Fintype.card V : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
            linarith
    have hfin : (multigraphMatchingIndicatorSet ends).Finite := by
      rw [show multigraphMatchingIndicatorSet ends =
          multigraphMatchingIndicator '' (multigraphMatchings ends : Set (Finset E)) from by
        ext; simp]
      exact (multigraphMatchings ends).finite_toSet.image multigraphMatchingIndicator
    calc multigraphMatchingPolytope ends
        = closure (convexHull ℝ ((multigraphMatchingPolytope ends).extremePoints ℝ)) :=
          (closure_convexHull_extremePoints (isCompact_multigraphMatchingPolytope ends)
            (convex_multigraphMatchingPolytope ends)).symm
      _ ⊆ closure (convexHull ℝ (multigraphMatchingIndicatorSet ends)) :=
          closure_mono (convexHull_min hsub_ext (convex_convexHull ℝ _))
      _ = convexHull ℝ (multigraphMatchingIndicatorSet ends) :=
          (hfin.isClosed_convexHull ℝ).closure_eq

/-- **Edmonds' Matching Polytope Theorem for finite loopless multigraphs (1965)**:
`multigraphMatchingPolytope ends` equals the convex hull of matching indicator vectors. -/
theorem multigraphMatchingPolytope_eq_convexHull {V E : Type u} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {ends : E → Sym2 V} (hloop : ∀ e, ¬(ends e).IsDiag) :
    multigraphMatchingPolytope ends = convexHull ℝ (multigraphMatchingIndicatorSet ends) := by
  refine Set.Subset.antisymm
    (multigraphMatchingPolytope_subset_convexHull_aux (Fintype.card V + Fintype.card E)
      V E ends hloop rfl)
    (convexHull_min ?_ (convex_multigraphMatchingPolytope ends))
  intro y hy
  obtain ⟨M, hM, rfl⟩ := mem_multigraphMatchingIndicatorSet_iff.mp hy
  exact multigraphMatchingIndicator_mem_polytope hloop hM

end Optimization

/-! ### Edmonds' Matching Polytope Theorem for Simple Graphs -/

namespace SimpleGraph

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The characteristic vector in `G.edgeSet → ℝ` of an edge finset `M : Finset (Sym2 V)`. -/
def matchingIndicator (M : Finset (Sym2 V)) : G.edgeSet → ℝ :=
  fun e ↦ if e.val ∈ M then 1 else 0

omit [Fintype V] in
/-- Definitional unfolding of `SimpleGraph.matchingIndicator`. -/
theorem matchingIndicator_def (M : Finset (Sym2 V)) :
    G.matchingIndicator M = fun e : G.edgeSet ↦ if e.val ∈ M then (1 : ℝ) else 0 := by rfl

omit [Fintype V] in
/-- Evaluation of `SimpleGraph.matchingIndicator` at an edge. -/
@[simp, grind =]
theorem matchingIndicator_apply (M : Finset (Sym2 V)) (e : G.edgeSet) :
    G.matchingIndicator M e = if e.val ∈ M then 1 else 0 := by rfl

/-- The set of characteristic vectors in `G.edgeSet → ℝ` of all matchings of `G`. -/
noncomputable def matchingIndicatorSet : Set (G.edgeSet → ℝ) :=
  (fun M : Finset (Sym2 V) ↦ G.matchingIndicator M) '' (G.matchingFinsets : Set (Finset (Sym2 V)))

/-- Definitional unfolding of `SimpleGraph.matchingIndicatorSet`. -/
theorem matchingIndicatorSet_def :
    G.matchingIndicatorSet =
      (fun M : Finset (Sym2 V) ↦ G.matchingIndicator M) ''
        (G.matchingFinsets : Set (Finset (Sym2 V))) := by rfl

/-- Membership characterization of `SimpleGraph.matchingIndicatorSet`. -/
@[simp, grind =]
theorem mem_matchingIndicatorSet_iff {x : G.edgeSet → ℝ} :
    x ∈ G.matchingIndicatorSet ↔ ∃ M ∈ G.matchingFinsets, G.matchingIndicator M = x := by rfl

/-- Edmonds' **matching polyhedron / polytope** $P(G) \subseteq \mathbb{R}^{E(G)}$:
vectors $x \ge 0$ satisfying vertex degree constraints $\sum_{e \ni v} x_e \le 1$ and odd-set
blossom constraints $\sum_{e \subseteq S} x_e \le (|S| - 1)/2$ for all odd $S \subseteq V$. -/
def matchingPolytope [DecidableRel G.Adj] : Set (G.edgeSet → ℝ) :=
  {x : G.edgeSet → ℝ |
    (∀ e : G.edgeSet, 0 ≤ x e) ∧
    (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val), x e ≤ 1) ∧
    (∀ S : Finset V, Odd S.card →
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ u ∈ e.val, u ∈ S), x e ≤
        (((S.card - 1) / 2 : ℕ) : ℝ))}

/-- Definitional unfolding of `SimpleGraph.matchingPolytope`. -/
theorem matchingPolytope_def [DecidableRel G.Adj] :
    G.matchingPolytope =
      {x : G.edgeSet → ℝ |
        (∀ e : G.edgeSet, 0 ≤ x e) ∧
        (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val), x e ≤ 1) ∧
        (∀ S : Finset V, Odd S.card →
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ u ∈ e.val, u ∈ S), x e ≤
            (((S.card - 1) / 2 : ℕ) : ℝ))} := by rfl

/-- Membership characterization of `SimpleGraph.matchingPolytope`. -/
@[simp, grind =]
theorem mem_matchingPolytope_iff [DecidableRel G.Adj] {x : G.edgeSet → ℝ} :
    x ∈ G.matchingPolytope ↔
      (∀ e : G.edgeSet, 0 ≤ x e) ∧
      (∀ v : V, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val), x e ≤ 1) ∧
      (∀ S : Finset V, Odd S.card →
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ u ∈ e.val, u ∈ S), x e ≤
          (((S.card - 1) / 2 : ℕ) : ℝ)) := by rfl

/-- Distinct matchings of `G` have distinct indicator vectors in `G.edgeSet → ℝ`. -/
theorem matchingIndicator_injOn :
    Set.InjOn (G.matchingIndicator) (G.matchingFinsets : Set (Finset (Sym2 V))) := by
  classical
  intro M₁ hM₁ M₂ hM₂ hEq
  have hM₁' : M₁ ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr
    (((G.mem_matchingFinsets M₁).mp (Finset.mem_coe.mp hM₁)).1 (Finset.mem_coe.mpr he))
  have hM₂' : M₂ ⊆ G.edgeFinset := fun e he ↦ mem_edgeFinset.mpr
    (((G.mem_matchingFinsets M₂).mp (Finset.mem_coe.mp hM₂)).1 (Finset.mem_coe.mpr he))
  ext e
  by_cases he : e ∈ G.edgeSet
  · have hval := congrFun hEq ⟨e, he⟩
    simp only [matchingIndicator_apply] at hval
    by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;> simp_all
  · have h1 : e ∉ M₁ := fun hm ↦ he (mem_edgeFinset.mp (hM₁' hm))
    have h2 : e ∉ M₂ := fun hm ↦ he (mem_edgeFinset.mp (hM₂' hm))
    simp [h1, h2]

/-- Canonical bijection between `G.matchingFinsets` and `G.matchingIndicatorSet`. -/
noncomputable def matchingIndicatorEquiv : G.matchingFinsets ≃ G.matchingIndicatorSet :=
  Equiv.ofBijective
    (fun M ↦ ⟨G.matchingIndicator M.val, ⟨M.val, M.property, rfl⟩⟩)
    ⟨fun M₁ M₂ h ↦ Subtype.ext <| G.matchingIndicator_injOn M₁.property M₂.property
        (congrArg Subtype.val h),
     fun ⟨_, M, hM, hx⟩ ↦ ⟨⟨M, hM⟩, Subtype.ext hx⟩⟩

/-- Application formula for `SimpleGraph.matchingIndicatorEquiv`. -/
@[simp]
theorem matchingIndicatorEquiv_apply (M : G.matchingFinsets) :
    (G.matchingIndicatorEquiv M : G.edgeSet → ℝ) = G.matchingIndicator M.val := by rfl

end Definitions

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma matchingPolytope_eq_multigraph :
    G.matchingPolytope = Optimization.multigraphMatchingPolytope (fun e : G.edgeSet ↦ e.val) := by
  ext x
  simp [matchingPolytope_def, Optimization.mem_multigraphMatchingPolytope_iff,
    Optimization.multigraphIncEdges_def, Optimization.multigraphInnerEdges_def]

private lemma matchingIndicatorSet_eq_multigraph :
    G.matchingIndicatorSet =
      Optimization.multigraphMatchingIndicatorSet (fun e : G.edgeSet ↦ e.val) := by
  ext x
  simp only [mem_matchingIndicatorSet_iff, Optimization.mem_multigraphMatchingIndicatorSet_iff]
  refine ⟨fun ⟨M, hM, hEq⟩ ↦ ?_, fun ⟨M', hM', hEq⟩ ↦ ?_⟩
  · subst hEq
    let M' : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ e.val ∈ M
    have hM_set := (G.mem_matchingFinsets M).mp hM
    refine ⟨M', Optimization.isMultigraphMatching_iff.mpr fun v ↦
      Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_,
      by ext e; simp [matchingIndicator_apply, Optimization.multigraphMatchingIndicator_apply, M']⟩
    obtain ⟨h1M, h1v⟩ := Finset.mem_filter.mp he₁
    obtain ⟨h2M, h2v⟩ := Finset.mem_filter.mp he₂
    by_contra hne
    exact Set.disjoint_left.mp (hM_set.2 (Finset.mem_coe.mpr (Finset.mem_filter.mp h1M).2)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp h2M).2) (fun h ↦ hne (Subtype.ext h))) h1v h2v
  · subst hEq
    let M : Finset (Sym2 V) := M'.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨M, (G.mem_matchingFinsets M).mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩,
      by ext e; simp [matchingIndicator_apply, Optimization.multigraphMatchingIndicator_apply, M]⟩
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he); exact e'.property
    · obtain ⟨e₁', h1, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₁)
      obtain ⟨e₂', h2, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp he₂)
      rw [Set.disjoint_left]; intro v hv₁ hv₂
      have heq := Finset.card_le_one.mp ((Optimization.isMultigraphMatching_iff.mp hM') v)
        e₁' (Finset.mem_filter.mpr ⟨h1, hv₁⟩) e₂' (Finset.mem_filter.mpr ⟨h2, hv₂⟩)
      exact hne (congrArg Subtype.val heq)

/-- Every matching indicator vector belongs to `G.matchingPolytope`. -/
theorem matchingIndicator_mem_matchingPolytope {M : Finset (Sym2 V)}
    (hM : M ∈ G.matchingFinsets) : G.matchingIndicator M ∈ G.matchingPolytope := by
  have hmem : G.matchingIndicator M ∈
      Optimization.multigraphMatchingIndicatorSet (fun e : G.edgeSet ↦ e.val) :=
    G.matchingIndicatorSet_eq_multigraph ▸ ⟨M, hM, rfl⟩
  obtain ⟨M', hM', hEq⟩ := Optimization.mem_multigraphMatchingIndicatorSet_iff.mp hmem
  rw [G.matchingPolytope_eq_multigraph, ← hEq]
  exact Optimization.multigraphMatchingIndicator_mem_polytope
    (fun e ↦ G.not_isDiag_of_mem_edgeSet e.property) hM'

/-- The matching indicator set is contained in `G.matchingPolytope`. -/
theorem matchingIndicatorSet_subset_matchingPolytope :
    G.matchingIndicatorSet ⊆ G.matchingPolytope := by
  rintro _ ⟨M, hM, rfl⟩; exact G.matchingIndicator_mem_matchingPolytope hM

/-- `G.matchingPolytope` is convex. -/
theorem convex_matchingPolytope : Convex ℝ G.matchingPolytope :=
  G.matchingPolytope_eq_multigraph ▸
    Optimization.convex_multigraphMatchingPolytope (fun e : G.edgeSet ↦ e.val)

/-- `G.matchingPolytope` is compact in `G.edgeSet → ℝ`. -/
theorem isCompact_matchingPolytope : IsCompact G.matchingPolytope :=
  G.matchingPolytope_eq_multigraph ▸
    Optimization.isCompact_multigraphMatchingPolytope (fun e : G.edgeSet ↦ e.val)

/-- Every entry of `x ∈ G.matchingPolytope` lies in `[0, 1]`. -/
theorem mem_Icc_of_mem_matchingPolytope {x : G.edgeSet → ℝ} (hx : x ∈ G.matchingPolytope)
    (e : G.edgeSet) : x e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.1 e, Optimization.le_one_of_mem_multigraphMatchingPolytope
    (G.matchingPolytope_eq_multigraph ▸ hx) e⟩

/-- **Edmonds' Matching Polytope Theorem (1965)**: for every finite simple graph `G`,
the matching polyhedron `G.matchingPolytope` equals the convex hull of the characteristic vectors
of matchings of `G`. -/
theorem matchingPolytope_eq_convexHull :
    G.matchingPolytope = convexHull ℝ G.matchingIndicatorSet := by
  rw [G.matchingPolytope_eq_multigraph, G.matchingIndicatorSet_eq_multigraph]
  exact Optimization.multigraphMatchingPolytope_eq_convexHull
    (fun e : G.edgeSet ↦ G.not_isDiag_of_mem_edgeSet e.property)

/-- `G.matchingPolytope` is a convex polytope (`Convex.IsPolytope`). -/
theorem isPolytope_matchingPolytope : Convex.IsPolytope G.matchingPolytope := by
  refine ⟨G.matchingFinsets.image G.matchingIndicator, ?_⟩
  rw [G.matchingPolytope_eq_convexHull, G.matchingIndicatorSet_def, Finset.coe_image]

/-- **Edmonds' Vertex Theorem (1965)**: the extreme points (vertices) of `G.matchingPolytope` are
precisely the matching indicator vectors `G.matchingIndicatorSet`. -/
theorem extremePoints_matchingPolytope :
    G.matchingPolytope.extremePoints ℝ = G.matchingIndicatorSet := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [G.matchingPolytope_eq_convexHull]
    exact extremePoints_convexHull_subset
  · rintro x ⟨M, hM, rfl⟩
    refine ⟨G.matchingIndicator_mem_matchingPolytope hM, fun y hy z hz hmem ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
    ext e
    have hy01 := G.mem_Icc_of_mem_matchingPolytope hy e
    have hz01 := G.mem_Icc_of_mem_matchingPolytope hz e
    have he := congrFun hcomb e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchingIndicator_apply] at he ⊢
    by_cases h : e.val ∈ M
    · simp only [h, ↓reduceIte] at he ⊢; nlinarith [hy01.2, hz01.2]
    · simp only [h, ↓reduceIte] at he ⊢; nlinarith [hy01.1, hz01.1]

end MainTheorems

/-! ### Sharpness and Concrete Witness on $K_3$ -/

section Witnesses

/-- On the triangle $K_3$, the constant vector $x \equiv 1/2$ satisfies nonnegativity and every
vertex degree constraint $\sum_{e \ni v} x_e \le 1$, yet fails to lie in `matchingPolytope` because
it violates the odd-set blossom constraint for $S = V(K_3)$. -/
theorem completeGraph_fin_three_half_notMem_matchingPolytope :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : G.edgeSet → ℝ := fun _ ↦ 1 / 2
    (∀ e : G.edgeSet, 0 ≤ x e) ∧
    (∀ v : Fin 3, ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val), x e ≤ 1) ∧
    x ∉ G.matchingPolytope := by
  intro G x
  have hcardE : Fintype.card G.edgeSet = 3 := by decide
  have hdeg : ∀ v : Fin 3, (Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ e.val)).card = 2 := by
      decide
  refine ⟨fun _ ↦ by norm_num [x], fun v ↦ ?_, fun hx ↦ ?_⟩
  · simp only [x, Finset.sum_const, nsmul_eq_mul, hdeg v]; norm_num
  · have h3 := hx.2.2 Finset.univ (by decide)
    simp only [Finset.mem_univ, implies_true, Finset.filter_true, x, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hcardE] at h3
    norm_num at h3

/-- The matching polytope of $K_3$ has exactly $4$ extreme points (the empty matching and the
$3$ single-edge matchings). -/
theorem completeGraph_fin_three_matchingIndicatorSet_card :
    Nat.card ((⊤ : SimpleGraph (Fin 3)).matchingPolytope.extremePoints ℝ) = 4 := by
  rw [extremePoints_matchingPolytope,
    Nat.card_congr (⊤ : SimpleGraph (Fin 3)).matchingIndicatorEquiv.symm,
    Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard : ((⊤ : SimpleGraph (Fin 3)).matchingFinsets).card =
      (Finset.univ.filter fun M : Finset (Sym2 (Fin 3)) ↦
        M ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset ∧
        ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : Fin 3, v ∈ e₁ → v ∉ e₂).card := by
    congr 1; ext M
    simp only [mem_matchingFinsets, isMatchingSet_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.subset_iff, mem_edgeFinset, Set.Pairwise, Set.disjoint_left,
      SetLike.mem_coe]
    rfl
  rw [hcard]; decide

end Witnesses

end SimpleGraph
