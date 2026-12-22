/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.MatchingEnumeration.Bregman
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bipartite Double Covers, Gibson's Squaring Inequality, and the Kahn–Lovász Bound

This module establishes the bipartition and degree structure of `SimpleGraph.bipartiteDoubleCover`,
proves the **Gibson / Alon–Friedland bipartite double-cover matching squaring inequality**
`m_ℓ(G)^2 ≤ m_{2ℓ}(G × K_2)` and its perfect-matching specialization `Φ(G)^2 ≤ Φ(G × K_2)`, and
deduces the **Alon–Friedland / Kahn–Lovász general perfect-matching bound**
`Φ(G) ≤ ∏ v, (d_G(v)!)^{1/(2 d_G(v))}` together with the unconditional `ℓ = |V| / 2` case of the
Friedland–Krop–Markström Upper Matching Conjecture.

## Main declarations

* `SimpleGraph.Iso.bipartiteDoubleCover`: induced isomorphism on bipartite double covers.
* `SimpleGraph.isBipartiteWith_bipartiteDoubleCover_map`,
  `SimpleGraph.bipartiteDoubleCover_map_inl_union_map_inr`,
  `SimpleGraph.degree_bipartiteDoubleCover_inl`, `SimpleGraph.degree_bipartiteDoubleCover_inr`,
  `SimpleGraph.degreeElemSymm_bipartiteDoubleCover_inl`,
  `SimpleGraph.degreeElemSymm_bipartiteDoubleCover_inr`,
  `SimpleGraph.isRegularOfDegree_bipartiteDoubleCover_iff`,
  `SimpleGraph.minDegree_bipartiteDoubleCover`,
  `SimpleGraph.hasNoIsolatedVertices_bipartiteDoubleCover_iff`: bipartition and degree structure.
* `SimpleGraph.sum_antidiagonal_edgeMatchingCount_le_bipartiteDoubleCover`,
  `SimpleGraph.edgeMatchingCount_sq_le_bipartiteDoubleCover`,
  `SimpleGraph.perfectMatchingCount_sq_le_bipartiteDoubleCover`: matching convolution and squaring.
* `SimpleGraph.perfectMatchingCount_sq_le_prod_bregmanWeight`,
  `SimpleGraph.perfectMatchingCount_le_prod_sqrt_bregmanWeight`,
  `SimpleGraph.logb_perfectMatchingCount_le_half_sum_logb_factorial_div`,
  `SimpleGraph.upperMatchingConjectureAt_half_card`: Kahn–Lovász bound and UMC at `ℓ = |V| / 2`.
* `SimpleGraph.edgeMatchingCount_sq_eq_bipartiteDoubleCover_cycleGraph_three`,
  `SimpleGraph.perfectMatchingCount_sq_lt_bipartiteDoubleCover_cycleGraph_three`,
  `SimpleGraph.perfectMatchingCount_top_fin_four_lt_prod_sqrt_bregmanWeight`: witnesses on `C_3`,
  `K_4`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Bipartition and Degree Structure of `SimpleGraph.bipartiteDoubleCover` -/

section DegreeStructure

variable {V W : Type*}

/-- Graph isomorphism between bipartite double covers induced by an isomorphism `G ≃g H`. -/
def Iso.bipartiteDoubleCover {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.bipartiteDoubleCover ≃g H.bipartiteDoubleCover where
  toEquiv := Equiv.sumCongr e.toEquiv e.toEquiv
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp [e.map_rel_iff]

@[simp]
theorem Iso.bipartiteDoubleCover_inl {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : e.bipartiteDoubleCover (.inl v) = .inl (e v) := rfl

@[simp]
theorem Iso.bipartiteDoubleCover_inr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) : e.bipartiteDoubleCover (.inr v) = .inr (e v) := rfl

/-- A simple graph has no isolated vertices iff its bipartite double cover has no isolated
vertices. -/
theorem hasNoIsolatedVertices_bipartiteDoubleCover_iff (G : SimpleGraph V) :
    G.bipartiteDoubleCover.HasNoIsolatedVertices ↔ G.HasNoIsolatedVertices := by
  simp only [hasNoIsolatedVertices_iff]
  refine ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨w | w, hadj⟩ := h (.inl v)
    · exact False.elim hadj
    · exact ⟨w, hadj⟩
  · rcases x with v | v <;> obtain ⟨w, hadj⟩ := h v
    · exact ⟨.inr w, hadj⟩
    · exact ⟨.inl w, hadj⟩

private def neighborEquivInl (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCover.neighborSet (.inl v) ≃ G.neighborSet v where
  toFun | ⟨.inl _, h⟩ => False.elim h | ⟨.inr u, h⟩ => ⟨u, h⟩
  invFun u := ⟨.inr u.val, u.property⟩
  left_inv | ⟨.inl _, h⟩ => False.elim h | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl

private def neighborEquivInr (G : SimpleGraph V) (v : V) :
    G.bipartiteDoubleCover.neighborSet (.inr v) ≃ G.neighborSet v where
  toFun | ⟨.inl u, h⟩ => ⟨u, h⟩ | ⟨.inr _, h⟩ => False.elim h
  invFun u := ⟨.inl u.val, u.property⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => False.elim h
  right_inv _ := rfl

/-- Elementary symmetric degree sums on `W.map Function.Embedding.inl` in `G.bipartiteDoubleCover`
coincide with those on `W` in `G`. -/
theorem degreeElemSymm_bipartiteDoubleCover_inl (G : SimpleGraph V) (W : Finset V) (k : ℕ) :
    G.bipartiteDoubleCover.degreeElemSymm (W.map Function.Embedding.inl) k =
      G.degreeElemSymm W k :=
  G.degreeElemSymm_map G.bipartiteDoubleCover W k Function.Embedding.inl
    fun v _ ↦ Nat.card_congr (neighborEquivInl G v)

/-- Elementary symmetric degree sums on `W.map Function.Embedding.inr` in `G.bipartiteDoubleCover`
coincide with those on `W` in `G`. -/
theorem degreeElemSymm_bipartiteDoubleCover_inr (G : SimpleGraph V) (W : Finset V) (k : ℕ) :
    G.bipartiteDoubleCover.degreeElemSymm (W.map Function.Embedding.inr) k =
      G.degreeElemSymm W k :=
  G.degreeElemSymm_map G.bipartiteDoubleCover W k Function.Embedding.inr
    fun v _ ↦ Nat.card_congr (neighborEquivInr G v)

section FiniteDegree

variable [Fintype V]

/-- The canonical finset bipartition `(univ.map inl, univ.map inr)` of `G.bipartiteDoubleCover`. -/
theorem isBipartiteWith_bipartiteDoubleCover_map (G : SimpleGraph V) :
    G.bipartiteDoubleCover.IsBipartiteWith
      ((Finset.univ.map Function.Embedding.inl : Finset (V ⊕ V)) : Set (V ⊕ V))
      ((Finset.univ.map Function.Embedding.inr : Finset (V ⊕ V)) : Set (V ⊕ V)) := by
  convert G.isBipartiteWith_bipartiteDoubleCover using 1 <;> (ext x; cases x <;> simp)

/-- The canonical left and right parts of `V ⊕ V` cover `Finset.univ`. -/
@[simp]
theorem bipartiteDoubleCover_map_inl_union_map_inr [DecidableEq V] :
    (Finset.univ.map Function.Embedding.inl : Finset (V ⊕ V)) ∪
      Finset.univ.map Function.Embedding.inr = Finset.univ := by
  ext x; cases x <;> simp

/-- Every left copy `.inl v` in `G.bipartiteDoubleCover` has degree equal to `G.degree v`. -/
theorem degree_bipartiteDoubleCover_inl (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inl v) = G.degree v := by
  rw [← G.bipartiteDoubleCover.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquivInl G v)

/-- Every right copy `.inr v` in `G.bipartiteDoubleCover` has degree equal to `G.degree v`. -/
theorem degree_bipartiteDoubleCover_inr (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.bipartiteDoubleCover.degree (.inr v) = G.degree v := by
  rw [← G.bipartiteDoubleCover.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact Fintype.card_congr (neighborEquivInr G v)

/-- `G.bipartiteDoubleCover` is `d`-regular if and only if `G` is `d`-regular. -/
theorem isRegularOfDegree_bipartiteDoubleCover_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} : G.bipartiteDoubleCover.IsRegularOfDegree d ↔ G.IsRegularOfDegree d :=
  ⟨fun h v ↦ (G.degree_bipartiteDoubleCover_inl v).symm.trans (h (.inl v)),
   fun h x ↦ by
     rcases x with v | v
     · rw [G.degree_bipartiteDoubleCover_inl v]; exact h v
     · rw [G.degree_bipartiteDoubleCover_inr v]; exact h v⟩

/-- `G.bipartiteDoubleCover` has the same minimum degree as `G`. -/
theorem minDegree_bipartiteDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.bipartiteDoubleCover.minDegree = G.minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine le_antisymm ?_ (G.bipartiteDoubleCover.le_minDegree_of_forall_le_degree _ fun x ↦ ?_)
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv, ← G.degree_bipartiteDoubleCover_inl v]
      exact G.bipartiteDoubleCover.minDegree_le_degree (.inl v)
    · rcases x with v | v
      · rw [G.degree_bipartiteDoubleCover_inl v]; exact G.minDegree_le_degree v
      · rw [G.degree_bipartiteDoubleCover_inr v]; exact G.minDegree_le_degree v

end FiniteDegree

end DegreeStructure

/-! ### 2. Gibson / Alon–Friedland Bipartite Double-Cover Squaring Inequality -/

section SquaringInequality

private lemma biUnion_toFinset_nonempty {α : Type*} [DecidableEq α] {E : Finset (Sym2 α)}
    (h : E.Nonempty) : (E.biUnion Sym2.toFinset).Nonempty := by
  obtain ⟨e, he⟩ := h
  induction e using Sym2.ind with | _ a _ => exact ⟨a, Finset.mem_biUnion.mpr ⟨_, he, by simp⟩⟩

private lemma biUnion_toFinset_nonempty_of_add_pos {α : Type*} [DecidableEq α]
    {A B : Finset (Sym2 α)} (hpos : 0 < #A + #B) : ((A ∪ B).biUnion Sym2.toFinset).Nonempty :=
  biUnion_toFinset_nonempty <| by_contra fun h ↦ by
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    simp at hpos

section AltWalk

variable {U : Type*} [Fintype U] [DecidableEq U]

private noncomputable def matchingPartner (M : Finset (Sym2 U)) (u : U) : U :=
  if h : ∃ v : U, v ≠ u ∧ s(u, v) ∈ M then Classical.choose h else u

private lemma matchingPartner_spec {G : SimpleGraph U} {k : ℕ} {M : Finset (Sym2 U)}
    (hM : G.IsEdgeMatching k M) {u v : U} (huv : s(u, v) ∈ M) :
    matchingPartner M u = v ∧ v ≠ u := by
  have hM' := isEdgeMatching_iff_card.mp hM
  have hne : v ≠ u := fun h ↦ G.ne_of_adj (hM'.1 _ huv) h.symm
  have hex : ∃ w : U, w ≠ u ∧ s(u, w) ∈ M := ⟨v, hne, huv⟩
  obtain ⟨hw_ne, hwu⟩ := Classical.choose_spec hex
  have heq : Classical.choose hex = v := by_contra fun hne' ↦
    Finset.disjoint_left.mp (hM'.2.1 hwu huv fun h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hne' h2) (fun ⟨_, h2⟩ ↦ hw_ne h2))
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))
  exact ⟨by simp [matchingPartner, hex, heq], hne⟩

private lemma matchingPartner_involutive {G : SimpleGraph U} {k : ℕ} {M : Finset (Sym2 U)}
    (hM : G.IsEdgeMatching k M) : Function.Involutive (matchingPartner M) := fun u ↦ by
  by_cases hex : ∃ v : U, v ≠ u ∧ s(u, v) ∈ M
  · rw [show matchingPartner M u = Classical.choose hex from dite_eq_left hex,
      (matchingPartner_spec hM (Sym2.eq_swap ▸ (Classical.choose_spec hex).2)).1]
  · have h₁ : matchingPartner M u = u := dite_eq_right hex; rw [h₁, h₁]

private lemma matchingPartner_eq_self_iff {G : SimpleGraph U} {k : ℕ} {M : Finset (Sym2 U)}
    (hM : G.IsEdgeMatching k M) (u : U) :
    matchingPartner M u = u ↔ u ∉ M.biUnion Sym2.toFinset := by
  refine ⟨fun heq hu ↦ ?_, fun hnot ↦ dite_eq_right fun ⟨v, _, huv⟩ ↦
    hnot (Finset.mem_biUnion.mpr ⟨s(u, v), huv, by simp⟩)⟩
  obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu
  induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hue) with rfl | rfl
    · exact (matchingPartner_spec hM he).2 (heq ▸ (matchingPartner_spec hM he).1.symm)
    · exact (matchingPartner_spec hM (Sym2.eq_swap ▸ he)).2
        (heq ▸ (matchingPartner_spec hM (Sym2.eq_swap ▸ he)).1.symm)

private lemma adj_matchingPartner_of_ne {G : SimpleGraph U} {k : ℕ} {M : Finset (Sym2 U)}
    (hM : G.IsEdgeMatching k M) {u : U} (hne : matchingPartner M u ≠ u) :
    s(u, matchingPartner M u) ∈ M ∧ G.Adj u (matchingPartner M u) := by
  have hex : ∃ v : U, v ≠ u ∧ s(u, v) ∈ M := by_contra fun h ↦ hne (dite_eq_right h)
  have hmem : s(u, matchingPartner M u) ∈ M :=
    (show matchingPartner M u = Classical.choose hex from dite_eq_left hex) ▸
      (Classical.choose_spec hex).2
  exact ⟨hmem, (isEdgeMatching_iff_card.mp hM).1 _ hmem⟩

private noncomputable def altStep (N₁ N₂ : Finset (Sym2 U)) (i : ℕ) (u : U) : U :=
  if i % 2 = 0 then matchingPartner N₁ u else matchingPartner N₂ u

private noncomputable def altWalk (N₁ N₂ : Finset (Sym2 U)) (u₀ : U) : ℕ → U :=
  fun i ↦ Nat.rec u₀ (altStep N₁ N₂) i

private lemma altStep_involutive {G : SimpleGraph U} {k₁ k₂ : ℕ} {N₁ N₂ : Finset (Sym2 U)}
    (hN₁ : G.IsEdgeMatching k₁ N₁) (hN₂ : G.IsEdgeMatching k₂ N₂) (i : ℕ) :
    Function.Involutive (altStep N₁ N₂ i) := fun u ↦ by
  dsimp [altStep]; split_ifs
  exacts [matchingPartner_involutive hN₁ u, matchingPartner_involutive hN₂ u]

private lemma altWalk_prev_step {G : SimpleGraph U} {N₁ N₂ : Finset (Sym2 U)}
    (hN₁ : G.IsEdgeMatching #N₁ N₁) (hN₂ : G.IsEdgeMatching #N₂ N₂) (u₀ : U) {m : ℕ}
    (hm : 0 < m) : altStep N₁ N₂ (m - 1) (altWalk N₁ N₂ u₀ m) = altWalk N₁ N₂ u₀ (m - 1) := by
  rw [show altWalk N₁ N₂ u₀ m = altStep N₁ N₂ (m - 1) (altWalk N₁ N₂ u₀ (m - 1)) from
      (congrArg (altWalk N₁ N₂ u₀) (by omega : m = (m - 1) + 1)).trans rfl,
    altStep_involutive hN₁ hN₂]

private lemma altWalk_first_repeat {G : SimpleGraph U} (N₁ N₂ : Finset (Sym2 U))
    (hN₁ : G.IsEdgeMatching #N₁ N₁) (hN₂ : G.IsEdgeMatching #N₂ N₂)
    (hN_disj : Disjoint N₁ N₂) (u₀ : U) (hu₀_in : u₀ ∈ (N₁ ∪ N₂).biUnion Sym2.toFinset)
    (hu₀_start : matchingPartner N₂ u₀ = u₀ ∨ matchingPartner N₁ u₀ ≠ u₀) :
    ∃ (i₀ j₀ : ℕ), i₀ < j₀ ∧ 2 ≤ j₀ ∧ altWalk N₁ N₂ u₀ i₀ = altWalk N₁ N₂ u₀ j₀ ∧
      (∀ m < j₀, ∀ i < m, altWalk N₁ N₂ u₀ i ≠ altWalk N₁ N₂ u₀ m) ∧
      ((i₀ + 1 = j₀) ∨ (i₀ = 0 ∧ j₀ % 2 = 0 ∧ 4 ≤ j₀)) := by
  let x := altWalk N₁ N₂ u₀
  have hstep_inv := altStep_involutive hN₁ hN₂
  have hstep_mod : ∀ {a b : ℕ}, a % 2 = b % 2 → altStep N₁ N₂ a = altStep N₁ N₂ b := fun h ↦ by
    funext u; dsimp [altStep]; rw [h]
  have hu₀_N : matchingPartner N₁ u₀ ≠ u₀ ∨ matchingPartner N₂ u₀ ≠ u₀ := by_contra fun hboth ↦ by
    push Not at hboth; rw [Finset.union_biUnion] at hu₀_in
    exact (Finset.mem_union.mp hu₀_in).elim ((matchingPartner_eq_self_iff hN₁ u₀).mp hboth.1)
      ((matchingPartner_eq_self_iff hN₂ u₀).mp hboth.2)
  have hex_rep : ∃ j, ∃ i < j, x i = x j := by
    obtain ⟨a, b, hab, hxeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun m : Fin (Fintype.card U + 1) ↦ x m.val) (by simp)
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    exacts [⟨b.val, a.val, hlt, hxeq⟩, (hab (Fin.ext heq)).elim, ⟨a.val, b.val, hgt, hxeq.symm⟩]
  let _ : DecidablePred (fun n ↦ ∃ i < n, x i = x n) := Classical.decPred _
  let j₀ : ℕ := Nat.find hex_rep
  obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hex_rep
  change i₀ < j₀ at hi₀_lt; change x i₀ = x j₀ at hi₀_eq
  have hj₀_min : ∀ m < j₀, ∀ i < m, x i ≠ x m := fun m hm i hi heq ↦
    Nat.find_min hex_rep hm ⟨i, hi, heq⟩
  have hx1_ne_x0 : x 1 ≠ x 0 := hu₀_start.elim (fun h₂0 ↦ hu₀_N.resolve_right (not_not.mpr h₂0)) id
  have hj₀_ge_two : 2 ≤ j₀ := by_contra fun hlt ↦
    hx1_ne_x0 (by rw [← show j₀ = 1 by omega, ← show i₀ = 0 by omega, hi₀_eq.symm])
  refine ⟨i₀, j₀, hi₀_lt, hj₀_ge_two, hi₀_eq, hj₀_min, ?_⟩
  by_cases hfp : i₀ + 1 = j₀
  · exact Or.inl hfp
  · refine Or.inr ?_
    have hj_eq : x j₀ = altStep N₁ N₂ (j₀ - 1) (x (j₀ - 1)) :=
      (congrArg x (by omega : j₀ = (j₀ - 1) + 1)).trans rfl
    have hpar : i₀ % 2 = j₀ % 2 := by_contra fun hne_par ↦ by
      have h := congrArg (altStep N₁ N₂ (j₀ - 1)) (hi₀_eq.trans hj_eq)
      rw [hstep_inv, hstep_mod (by omega : (j₀ - 1) % 2 = i₀ % 2)] at h
      exact hj₀_min (j₀ - 1) (by omega) (i₀ + 1) (by omega) h
    have hi₀_zero : i₀ = 0 := by_contra fun hi_pos ↦ by
      have hprev : altStep N₁ N₂ (j₀ - 1) (x (i₀ - 1)) = altStep N₁ N₂ (j₀ - 1) (x (j₀ - 1)) := by
        rw [← hj_eq, ← hi₀_eq, show x i₀ = altStep N₁ N₂ (i₀ - 1) (x (i₀ - 1)) from
          (congrArg x (by omega : i₀ = (i₀ - 1) + 1)).trans rfl,
          hstep_mod (by omega : (j₀ - 1) % 2 = (i₀ - 1) % 2)]
      exact hj₀_min (j₀ - 1) (by omega) (i₀ - 1) (by omega)
        ((hstep_inv (j₀ - 1)).injective hprev)
    have hj₀_ge_4 : 4 ≤ j₀ := by_contra fun hlt4 ↦ by
      have hx2 : matchingPartner N₂ (matchingPartner N₁ u₀) = u₀ := by
        have h := hi₀_eq.symm; rw [hi₀_zero, show j₀ = 2 by omega] at h; exact h
      have h := congrArg (matchingPartner N₂) hx2; rw [matchingPartner_involutive hN₂] at h
      exact Finset.disjoint_left.mp hN_disj (adj_matchingPartner_of_ne hN₁ hx1_ne_x0).1
        (h ▸ (adj_matchingPartner_of_ne hN₂ (h ▸ hx1_ne_x0)).1)
    exact ⟨hi₀_zero, by omega, hj₀_ge_4⟩

private lemma altWalk_x0_partner_of_cycle {G : SimpleGraph U} {N₁ N₂ : Finset (Sym2 U)}
    (hN₂ : G.IsEdgeMatching #N₂ N₂) (u₀ : U) {i₀ j₀ : ℕ} (hj₀ : 2 ≤ j₀)
    (hi₀_eq : altWalk N₁ N₂ u₀ i₀ = altWalk N₁ N₂ u₀ j₀) (hi0 : i₀ = 0) (heven : j₀ % 2 = 0) :
    matchingPartner N₂ (altWalk N₁ N₂ u₀ 0) = altWalk N₁ N₂ u₀ (j₀ - 1) := by
  have hj_eq : altWalk N₁ N₂ u₀ j₀ = matchingPartner N₂ (altWalk N₁ N₂ u₀ (j₀ - 1)) := by
    refine (congrArg (altWalk N₁ N₂ u₀) (by omega : j₀ = (j₀ - 1) + 1)).trans ?_
    change altStep N₁ N₂ (j₀ - 1) (altWalk N₁ N₂ u₀ (j₀ - 1)) = _
    dsimp [altStep]; rw [ite_eq_right (by omega : (j₀ - 1) % 2 ≠ 0)]
  have := congrArg (matchingPartner N₂) (hi0 ▸ hi₀_eq.trans hj_eq)
  rwa [matchingPartner_involutive hN₂] at this

private lemma altWalk_not_fp_of_all_ne {N₁ N₂ D : Finset (Sym2 U)} {u₀ : U}
    {i₀ j₀ : ℕ} (hi₀_eq : altWalk N₁ N₂ u₀ i₀ = altWalk N₁ N₂ u₀ j₀)
    (hx_in : ∀ m, altWalk N₁ N₂ u₀ m ∈ D.biUnion Sym2.toFinset)
    (hall : ∀ u ∈ D.biUnion Sym2.toFinset, matchingPartner N₁ u ≠ u ∧ matchingPartner N₂ u ≠ u) :
    i₀ + 1 ≠ j₀ := fun hfp ↦ by
  have hfx : altStep N₁ N₂ i₀ (altWalk N₁ N₂ u₀ i₀) = altWalk N₁ N₂ u₀ i₀ :=
    (congrArg (altWalk N₁ N₂ u₀) hfp).trans hi₀_eq.symm
  dsimp [altStep] at hfx; split_ifs at hfx
  exacts [(hall _ (hx_in i₀)).1 hfx, (hall _ (hx_in i₀)).2 hfx]

private lemma altWalk_surj_on {G : SimpleGraph U} (D : Finset (Sym2 U))
    (hconn : ∀ u ∈ D.biUnion Sym2.toFinset, ∀ v ∈ D.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (D : Set (Sym2 U))).Reachable u v)
    (N₁ N₂ : Finset (Sym2 U)) (hN₁ : G.IsEdgeMatching #N₁ N₁) (hN₂ : G.IsEdgeMatching #N₂ N₂)
    (hN_union : N₁ ∪ N₂ = D) (u₀ : U) (hu₀_in : u₀ ∈ D.biUnion Sym2.toFinset)
    (hu₀_start : matchingPartner N₂ u₀ = u₀ ∨
      (∀ u ∈ D.biUnion Sym2.toFinset, matchingPartner N₁ u ≠ u ∧ matchingPartner N₂ u ≠ u))
    {i₀ j₀ : ℕ} (hi₀_lt : i₀ < j₀) (hj₀_ge_two : 2 ≤ j₀)
    (hi₀_eq : altWalk N₁ N₂ u₀ i₀ = altWalk N₁ N₂ u₀ j₀)
    (hx_in : ∀ m, altWalk N₁ N₂ u₀ m ∈ D.biUnion Sym2.toFinset)
    (hcase : (i₀ + 1 = j₀) ∨ (i₀ = 0 ∧ j₀ % 2 = 0 ∧ 4 ≤ j₀)) :
    ∀ u ∈ D.biUnion Sym2.toFinset, ∃ m < j₀, altWalk N₁ N₂ u₀ m = u := by
  let x := altWalk N₁ N₂ u₀
  have hclosed_τ : ∀ m < j₀, (∃ m' < j₀, matchingPartner N₁ (x m) = x m') ∧
      (∃ m' < j₀, matchingPartner N₂ (x m) = x m') := fun m hm ↦ by
    by_cases hm0 : m = 0
    · subst hm0; refine ⟨⟨1, by omega, rfl⟩, ?_⟩
      by_cases hfp : i₀ + 1 = j₀
      · exact hu₀_start.elim (fun h₂0 ↦ ⟨0, by omega, h₂0⟩)
          (fun hall ↦ (altWalk_not_fp_of_all_ne hi₀_eq hx_in hall hfp).elim)
      · obtain ⟨hi0, heven, _⟩ := hcase.resolve_left hfp
        exact ⟨j₀ - 1, by omega, altWalk_x0_partner_of_cycle hN₂ u₀ hj₀_ge_two hi₀_eq hi0 heven⟩
    · have hprev := altWalk_prev_step hN₁ hN₂ u₀ (Nat.pos_of_ne_zero hm0)
      obtain ⟨m', hm'_lt, hm'_eq⟩ : ∃ m' < j₀, altStep N₁ N₂ m (x m) = x m' :=
        if hlt : m + 1 < j₀ then ⟨m + 1, hlt, rfl⟩
        else ⟨i₀, hi₀_lt, (congrArg x (by omega : m + 1 = j₀)).trans hi₀_eq.symm⟩
      by_cases hm2 : m % 2 = 0
      · exact ⟨⟨m', hm'_lt, by simpa [altStep, hm2] using hm'_eq⟩,
          ⟨m - 1, by omega, by simpa [altStep, show (m - 1) % 2 ≠ 0 by omega] using hprev⟩⟩
      · exact ⟨⟨m - 1, by omega, by simpa [altStep, show (m - 1) % 2 = 0 by omega] using hprev⟩,
          ⟨m', hm'_lt, by simpa [altStep, hm2] using hm'_eq⟩⟩
  intro u hu; obtain ⟨p⟩ := hconn u₀ hu₀_in u hu
  have hwalk : ∀ {a b : U} (q : (SimpleGraph.fromEdgeSet (D : Set (Sym2 U))).Walk a b),
      (∃ m < j₀, x m = a) → ∃ m < j₀, x m = b := fun q ↦ by
    induction q with
    | nil => exact id
    | @cons a c b hadj _ ih =>
      rintro ⟨m, hm, rfl⟩; apply ih
      rcases Finset.mem_union.mp (hN_union ▸ ((fromEdgeSet_adj _).mp hadj).1) with hc₁ | hc₂
      · obtain ⟨m', hm', hm'_eq⟩ := (hclosed_τ m hm).1
        exact ⟨m', hm', hm'_eq.symm.trans (matchingPartner_spec hN₁ hc₁).1⟩
      · obtain ⟨m', hm', hm'_eq⟩ := (hclosed_τ m hm).2
        exact ⟨m', hm', hm'_eq.symm.trans (matchingPartner_spec hN₂ hc₂).1⟩
  exact hwalk p ⟨0, by omega, rfl⟩

private lemma exists_alternating_walk_cover_on {G : SimpleGraph U} (D : Finset (Sym2 U)) (k : ℕ)
    (hD_card : #D = k)
    (hconn : ∀ u ∈ D.biUnion Sym2.toFinset, ∀ v ∈ D.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (D : Set (Sym2 U))).Reachable u v)
    (N₁ N₂ : Finset (Sym2 U)) (hN₁ : G.IsEdgeMatching #N₁ N₁) (hN₂ : G.IsEdgeMatching #N₂ N₂)
    (hN_disj : Disjoint N₁ N₂) (hN_union : N₁ ∪ N₂ = D)
    (u₀ : U) (hu₀_in : u₀ ∈ D.biUnion Sym2.toFinset)
    (hu₀_start : matchingPartner N₂ u₀ = u₀ ∨
      (∀ u ∈ D.biUnion Sym2.toFinset, matchingPartner N₁ u ≠ u ∧ matchingPartner N₂ u ≠ u)) :
    ∃ (x : ℕ → U), 0 < k ∧ D = (Finset.range k).image (fun m ↦ s(x m, x (m + 1))) ∧
      (∀ m < k, G.Adj (x m) (x (m + 1))) ∧ (∀ a < k, ∀ b < k, x a = x b → a = b) ∧
      (∀ a < k, ∀ b < k, x (a + 1) = x (b + 1) → a = b) ∧
      (∀ a < k, ∀ b < k, s(x a, x (a + 1)) = s(x b, x (b + 1)) → a = b) ∧
      (∀ m < k, ¬ (x (m + 1) = x 0 ∧ x m = x 1)) := by
  let x := altWalk N₁ N₂ u₀
  have hstep_in : ∀ {N : Finset (Sym2 U)}, G.IsEdgeMatching #N N → N ⊆ D →
      ∀ u ∈ D.biUnion Sym2.toFinset, matchingPartner N u ∈ D.biUnion Sym2.toFinset :=
    fun {N} hN hND u hu ↦ if h : matchingPartner N u = u then h.symm ▸ hu
      else Finset.mem_biUnion.mpr ⟨_, hND (adj_matchingPartner_of_ne hN h).1, by simp⟩
  have hx_in : ∀ m, x m ∈ D.biUnion Sym2.toFinset := fun m ↦ by
    induction m with
    | zero => exact hu₀_in
    | succ m ih =>
      change altStep N₁ N₂ m (x m) ∈ _; dsimp [altStep]; split_ifs
      exacts [hstep_in hN₁ (hN_union ▸ Finset.subset_union_left) _ ih,
        hstep_in hN₂ (hN_union ▸ Finset.subset_union_right) _ ih]
  obtain ⟨i₀, j₀, hi₀_lt, hj₀_ge_two, hi₀_eq, hj₀_min, hcase⟩ :=
    altWalk_first_repeat N₁ N₂ hN₁ hN₂ hN_disj u₀ (hN_union.symm ▸ hu₀_in)
      (hu₀_start.imp_right fun hall ↦ (hall u₀ hu₀_in).1)
  have hsurj_j₀ := altWalk_surj_on D hconn N₁ N₂ hN₁ hN₂ hN_union u₀ hu₀_in hu₀_start
    hi₀_lt hj₀_ge_two hi₀_eq hx_in hcase
  change x i₀ = x j₀ at hi₀_eq
  change ∀ m < j₀, ∀ i < m, x i ≠ x m at hj₀_min
  change ∀ u ∈ D.biUnion Sym2.toFinset, ∃ m < j₀, x m = u at hsurj_j₀
  let L : ℕ := if i₀ + 1 = j₀ then j₀ - 1 else j₀
  have hL_pos : 0 < L := by dsimp [L]; split_ifs <;> omega
  have hL_le_j₀ : L ≤ j₀ := by dsimp [L]; split_ifs <;> omega
  have hx_inj_j₀ : ∀ a < j₀, ∀ b < j₀, x a = x b → a = b := fun a ha b hb hab ↦ by
    rcases lt_trichotomy a b with h | h | h
    exacts [(hj₀_min b hb a h hab).elim, h, (hj₀_min a ha b h hab.symm).elim]
  have hx_right_val : ∀ {a : ℕ}, a < L →
      (a + 1 < j₀ ∧ x (a + 1) = x (a + 1)) ∨ (a + 1 = j₀ ∧ x (a + 1) = x 0 ∧ 4 ≤ j₀) := by
    intro a ha; dsimp [L] at ha; split_ifs at ha with hfp
    · exact Or.inl ⟨by omega, rfl⟩
    · obtain ⟨hi0, _, hj4⟩ := hcase.resolve_left hfp
      exact if htop : a + 1 = j₀ then Or.inr ⟨htop, by rw [htop, ← hi₀_eq, hi0], hj4⟩
        else Or.inl ⟨by omega, rfl⟩
  have hx_edge_adj : ∀ m < L, s(x m, x (m + 1)) ∈ D ∧ G.Adj (x m) (x (m + 1)) := fun m hm ↦ by
    have hne : altStep N₁ N₂ m (x m) ≠ x m := fun heq ↦ by
      rcases hx_right_val hm with ⟨hm', _⟩ | ⟨hm_top, hm0, hj4⟩
      · exact hj₀_min (m + 1) hm' m (Nat.lt_succ_self m) heq.symm
      · exact hj₀_min m (by omega) 0 (by omega) (hm0.symm.trans heq)
    change s(x m, altStep N₁ N₂ m (x m)) ∈ D ∧ G.Adj (x m) (altStep N₁ N₂ m (x m))
    dsimp [altStep] at hne ⊢; rw [← hN_union, Finset.mem_union]
    by_cases hm2 : m % 2 = 0
    · rw [ite_eq_left hm2] at hne ⊢
      exact ⟨Or.inl (adj_matchingPartner_of_ne hN₁ hne).1, (adj_matchingPartner_of_ne hN₁ hne).2⟩
    · rw [ite_eq_right hm2] at hne ⊢
      exact ⟨Or.inr (adj_matchingPartner_of_ne hN₂ hne).1, (adj_matchingPartner_of_ne hN₂ hne).2⟩
  have hD_eq_image : D = (Finset.range L).image (fun m ↦ s(x m, x (m + 1))) := by
    refine Finset.ext fun e ↦ ⟨fun heD ↦ ?_, fun he ↦
      let ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp he
      hm_eq ▸ (hx_edge_adj m (Finset.mem_range.mp hm)).1⟩
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨m, hm, rfl⟩ := hsurj_j₀ a (Finset.mem_biUnion.mpr ⟨s(a, b), heD, by simp⟩)
    have hfwd : ∀ {p : ℕ}, p < j₀ → altStep N₁ N₂ p (x p) ≠ x p →
        s(x p, altStep N₁ N₂ p (x p)) ∈ (Finset.range L).image (fun r ↦ s(x r, x (r + 1))) :=
      fun {p} hp hne_p ↦ Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by_contra fun hge ↦ by
        have hfp : i₀ + 1 = j₀ := by_contra fun hn ↦ by
          dsimp [L] at hge; rw [ite_eq_right hn] at hge; omega
        have hp_eq : p = i₀ := by dsimp [L] at hge; rw [ite_eq_left hfp] at hge; omega
        exact hne_p (by change x (p + 1) = x p; rw [hp_eq, hfp, ← hi₀_eq])), rfl⟩
    have hbwd : ∀ {p : ℕ}, 0 < p → p < j₀ →
        s(x p, altStep N₁ N₂ (p - 1) (x p)) ∈ (Finset.range L).image (fun r ↦ s(x r, x (r + 1))) :=
      fun {p} hp0 hp ↦ Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by
        dsimp [L]; split_ifs <;> omega), by
        rw [altWalk_prev_step hN₁ hN₂ u₀ hp0, show p - 1 + 1 = p by omega, Sym2.eq_swap]⟩
    rcases Finset.mem_union.mp (hN_union ▸ heD) with he₁ | he₂
    · obtain ⟨rfl, hne_b⟩ := matchingPartner_spec hN₁ he₁
      by_cases hm2 : m % 2 = 0
      · simpa [altStep, hm2] using hfwd hm (by simpa [altStep, hm2] using hne_b)
      · simpa [altStep, show (m - 1) % 2 = 0 by omega] using hbwd (by omega) hm
    · obtain ⟨rfl, hne_b⟩ := matchingPartner_spec hN₂ he₂
      by_cases hm2 : m % 2 = 0
      · by_cases hm0 : m = 0
        · subst hm0
          have hnfp : i₀ + 1 ≠ j₀ := hu₀_start.elim (fun h₂0 _ ↦ hne_b h₂0)
            (altWalk_not_fp_of_all_ne hi₀_eq hx_in)
          obtain ⟨hi0, heven, _⟩ := hcase.resolve_left hnfp
          refine Finset.mem_image.mpr ⟨j₀ - 1,
            Finset.mem_range.mpr (by dsimp [L]; rw [ite_eq_right hnfp]; omega), ?_⟩
          rw [altWalk_x0_partner_of_cycle hN₂ u₀ hj₀_ge_two hi₀_eq hi0 heven,
            show j₀ - 1 + 1 = j₀ by omega, ← hi₀_eq, hi0, Sym2.eq_swap]
        · simpa [altStep, show (m - 1) % 2 ≠ 0 by omega] using hbwd (by omega) hm
      · simpa [altStep, hm2] using hfwd hm (by simpa [altStep, hm2] using hne_b)
  have hx_right_inj : ∀ a < L, ∀ b < L, x (a + 1) = x (b + 1) → a = b := fun a ha b hb hab ↦ by
    rcases hx_right_val ha with ⟨ha', _⟩ | ⟨ha_top, ha0, _⟩ <;>
      rcases hx_right_val hb with ⟨hb', _⟩ | ⟨hb_top, hb0, _⟩
    exacts [Nat.succ.inj (hx_inj_j₀ _ ha' _ hb' hab),
      (hj₀_min _ ha' 0 (by omega) (hab.trans hb0).symm).elim,
      (hj₀_min _ hb' 0 (by omega) (ha0.symm.trans hab)).elim, by omega]
  have hedge_inj : ∀ a < L, ∀ b < L, s(x a, x (a + 1)) = s(x b, x (b + 1)) → a = b := by
    intro a ha b hb heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hx_inj_j₀ a (ha.trans_le hL_le_j₀) b (hb.trans_le hL_le_j₀) h1
    · exfalso
      rcases hx_right_val hb with ⟨hb', _⟩ | ⟨hb_top, hb0, hj4⟩
      · rcases hx_right_val ha with ⟨ha', _⟩ | ⟨ha_top, ha0, hj4⟩
        · have := hx_inj_j₀ _ (ha.trans_le hL_le_j₀) _ hb' h1
          have := hx_inj_j₀ _ ha' _ (hb.trans_le hL_le_j₀) h2; omega
        · obtain rfl : b = 0 := hx_inj_j₀ _ (hb.trans_le hL_le_j₀) 0 (by omega) (h2.symm.trans ha0)
          exact hj₀_min a (by omega) 1 (by omega) h1.symm
      · obtain rfl : a = 0 := hx_inj_j₀ _ (ha.trans_le hL_le_j₀) 0 (by omega) (h1.trans hb0)
        exact hj₀_min b (by omega) 1 (by omega) h2
  have hL_eq_k : L = k := by
    have hcardD := congrArg Finset.card hD_eq_image
    rw [hD_card, Finset.card_image_of_injOn (fun a ha b hb h ↦
      hedge_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h),
      Finset.card_range] at hcardD
    exact hcardD.symm
  subst hL_eq_k
  refine ⟨x, hL_pos, hD_eq_image, fun m hm ↦ (hx_edge_adj m hm).2,
    fun a ha b hb ↦ hx_inj_j₀ a (ha.trans_le hL_le_j₀) b (hb.trans_le hL_le_j₀),
    hx_right_inj, hedge_inj, fun m hmL ⟨hx1, hx2⟩ ↦ ?_⟩
  rcases hx_right_val hmL with ⟨hm', _⟩ | ⟨hm_top, _, hj4⟩
  · have := hx_inj_j₀ _ hm' 0 (by omega) hx1; omega
  · have := hx_inj_j₀ _ (hmL.trans_le hL_le_j₀) 1 (by omega) hx2; omega

private lemma range_image_mem_doubleCover_edgeMatchings (G : SimpleGraph U) (k : ℕ) (f g : ℕ → U)
    (hadj : ∀ m < k, G.bipartiteDoubleCover.Adj (.inl (f m)) (.inr (g m)))
    (hinj_f : ∀ a < k, ∀ b < k, f a = f b → a = b)
    (hinj_g : ∀ a < k, ∀ b < k, g a = g b → a = b) :
    ((Finset.range k).image fun m ↦ s(.inl (f m), .inr (g m))) ∈
      G.bipartiteDoubleCover.edgeMatchings k := by
  rw [mem_edgeMatchings_iff, isEdgeMatching_iff_card]
  refine ⟨fun e he ↦ let ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp he
      hm_eq ▸ hadj m (Finset.mem_range.mp hm),
    fun e₁ h₁ e₂ h₂ hne ↦ ?_, by
      rw [Finset.card_image_of_injOn (fun a ha b hb h ↦ (Sym2.eq_iff.mp h).elim
        (fun ⟨h1, _⟩ ↦
          hinj_f a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) (Sum.inl.inj h1))
        (fun ⟨h1, _⟩ ↦ (Sum.inl_ne_inr h1).elim)), Finset.card_range]⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₂
  have hab : a ≠ b := fun h ↦ hne (h ▸ rfl)
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw₁) with rfl | rfl <;>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw₂) with h | h
  exacts [hab (hinj_f a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) (Sum.inl.inj h)),
    Sum.inl_ne_inr h, Sum.inl_ne_inr h.symm,
    hab (hinj_g a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) (Sum.inr.inj h))]

private lemma two_le_doubleCover_of_walk_cover (G : SimpleGraph U) (D : Finset (Sym2 U)) (k : ℕ)
    (hk_pos : 0 < k) (x : ℕ → U)
    (hD_eq_image : D = (Finset.range k).image fun m ↦ s(x m, x (m + 1)))
    (hx_adj : ∀ m < k, G.Adj (x m) (x (m + 1)))
    (hx_left_inj : ∀ a < k, ∀ b < k, x a = x b → a = b)
    (hx_right_inj : ∀ a < k, ∀ b < k, x (a + 1) = x (b + 1) → a = b)
    (hno_flip : ∀ m < k, ¬ (x (m + 1) = x 0 ∧ x m = x 1)) :
    2 ≤ #((G.bipartiteDoubleCover.edgeMatchings k).filter
      fun M ↦ M.image (Sym2.map (Sum.elim id id)) = D) := by
  let M_pos := (Finset.range k).image fun m ↦ (s(.inl (x m), .inr (x (m + 1))) : Sym2 (U ⊕ U))
  let M_neg := (Finset.range k).image fun m ↦ (s(.inl (x (m + 1)), .inr (x m)) : Sym2 (U ⊕ U))
  have hM_ne : M_pos ≠ M_neg := fun heq ↦ by
    obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (show s(.inl (x 0), .inr (x 1)) ∈ M_neg from
      heq ▸ Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk_pos, rfl⟩)
    rcases Sym2.eq_iff.mp hm_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact hno_flip m (Finset.mem_range.mp hm) ⟨Sum.inl.inj h1, Sum.inr.inj h2⟩
    · exact Sum.inl_ne_inr h1
  calc 2 = #({M_pos, M_neg} : Finset _) := (Finset.card_pair hM_ne).symm
    _ ≤ _ := Finset.card_le_card fun M hM ↦ by
      rcases Finset.mem_insert.mp hM with rfl | hM'
      · exact Finset.mem_filter.mpr
          ⟨range_image_mem_doubleCover_edgeMatchings G k x (fun m ↦ x (m + 1)) hx_adj
            hx_left_inj hx_right_inj,
           by rw [Finset.image_image, hD_eq_image]; exact Finset.image_congr fun _ _ ↦ rfl⟩
      · rw [Finset.mem_singleton.mp hM']
        exact Finset.mem_filter.mpr
          ⟨range_image_mem_doubleCover_edgeMatchings G k (fun m ↦ x (m + 1)) x
            (fun m hm ↦ (hx_adj m hm).symm) hx_right_inj hx_left_inj,
           by rw [Finset.image_image, hD_eq_image]; exact Finset.image_congr fun _ _ ↦ Sym2.eq_swap⟩

private lemma single_edge_fiber_le_on (G : SimpleGraph U) (E : Finset (Sym2 U)) (k : ℕ)
    (hconn : ∀ u ∈ E.biUnion Sym2.toFinset, ∀ v ∈ E.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 U))).Reachable u v)
    (Fib : Finset (Finset (Sym2 U) × Finset (Sym2 U)))
    (hFib_sub : ∀ p ∈ Fib, G.IsEdgeMatching #p.1 p.1 ∧ G.IsEdgeMatching #p.2 p.2 ∧
      #p.1 + #p.2 = k ∧ p.1 ∪ p.2 = E)
    {M₁ M₂ : Finset (Sym2 U)} (hM₁₂ : (M₁, M₂) ∈ Fib) (hIne : (M₁ ∩ M₂).Nonempty) :
    #Fib ≤ #((G.bipartiteDoubleCover.edgeMatchings k).filter
      fun M ↦ M.image (Sym2.map (Sum.elim id id)) = E) := by
  let H : SimpleGraph U := SimpleGraph.fromEdgeSet (E : Set (Sym2 U))
  obtain ⟨hM₁, hM₂, hcard_k, hU_eq⟩ := hFib_sub (M₁, M₂) hM₁₂
  dsimp only at hM₁ hM₂ hcard_k hU_eq
  have hM₁' := isEdgeMatching_iff_card.mp hM₁; have hM₂' := isEdgeMatching_iff_card.mp hM₂
  obtain ⟨e₀, he₀I⟩ := hIne; obtain ⟨he₀₁, he₀₂⟩ := Finset.mem_inter.mp he₀I
  have he₀_closed : ∀ u ∈ e₀.toFinset, ∀ v : U, H.Adj u v → v ∈ e₀.toFinset := fun u hu v hadj ↦
    if heq : s(u, v) = e₀ then heq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)
    else (Finset.mem_union.mp (hU_eq.symm ▸ ((fromEdgeSet_adj _).mp hadj).1)).elim
      (fun h₁ ↦ (Finset.disjoint_left.mp (hM₁'.2.1 h₁ he₀₁ heq) (by simp) hu).elim)
      (fun h₂ ↦ (Finset.disjoint_left.mp (hM₂'.2.1 h₂ he₀₂ heq) (by simp) hu).elim)
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have huv₀_adj : G.Adj u₀ v₀ := hM₁'.1 _ he₀₁
  have hu₀_ne_v₀ : u₀ ≠ v₀ := G.ne_of_adj huv₀_adj
  have hall_e₀ : ∀ w ∈ E.biUnion Sym2.toFinset, w ∈ (s(u₀, v₀) : Sym2 U).toFinset := fun w hw ↦ by
    obtain ⟨p⟩ := hconn u₀ (Finset.mem_biUnion.mpr ⟨_, hU_eq ▸ Finset.mem_union_left _ he₀₁,
      by simp⟩) w hw
    have hwalk : ∀ {x y : U} (q : H.Walk x y), x ∈ (s(u₀, v₀) : Sym2 U).toFinset →
        y ∈ (s(u₀, v₀) : Sym2 U).toFinset := fun q hx ↦ by
      induction q with | nil => exact hx | cons hadj _ ih => exact ih (he₀_closed _ hx _ hadj)
    exact hwalk p (by simp)
  have hE_s : E = {s(u₀, v₀)} := Finset.ext fun e ↦
    ⟨fun he ↦ Finset.mem_singleton.mpr (by
      induction e using Sym2.ind with | _ a b =>
      have hne_ab := G.ne_of_adj
        ((Finset.mem_union.mp (hU_eq.symm ▸ he)).elim (hM₁'.1 _) (hM₂'.1 _))
      have ha := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (hall_e₀ a
        (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)))
      have hb := Sym2.mem_iff.mp (Sym2.mem_toFinset.mp (hall_e₀ b
        (Finset.mem_biUnion.mpr ⟨_, he, by simp⟩)))
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [(hne_ab rfl).elim, rfl, Sym2.eq_swap, (hne_ab rfl).elim]),
     fun he ↦ Finset.mem_singleton.mp he ▸ hU_eq ▸ Finset.mem_union_left _ he₀₁⟩
  have hk_two : k = 2 := by
    have hsub : ∀ {M : Finset (Sym2 U)}, M ⊆ {s(u₀, v₀)} → s(u₀, v₀) ∈ M → M = {s(u₀, v₀)} :=
      fun hs hm ↦ Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr hm)
    rw [← hcard_k, hsub (hE_s ▸ hU_eq ▸ Finset.subset_union_left) he₀₁,
      hsub (hE_s ▸ hU_eq ▸ Finset.subset_union_right) he₀₂]; simp
  have hFib_le_one : #Fib ≤ 1 := Finset.card_le_one_iff.mpr fun hA hB ↦ by
    have huniq : ∀ p ∈ Fib, p = ({s(u₀, v₀)}, {s(u₀, v₀)}) := fun p hN ↦ by
      obtain ⟨_, _, hNk, hNU⟩ := hFib_sub p hN
      have h1 : p.1 ⊆ {s(u₀, v₀)} := hE_s ▸ hNU ▸ Finset.subset_union_left
      have h2 : p.2 ⊆ {s(u₀, v₀)} := hE_s ▸ hNU ▸ Finset.subset_union_right
      have hc1 : #p.1 ≤ 1 := (Finset.card_le_card h1).trans_eq (Finset.card_singleton _)
      have hc2 : #p.2 ≤ 1 := (Finset.card_le_card h2).trans_eq (Finset.card_singleton _)
      exact Prod.ext (Finset.eq_of_subset_of_card_le h1 (by rw [Finset.card_singleton]; omega))
        (Finset.eq_of_subset_of_card_le h2 (by rw [Finset.card_singleton]; omega))
    rw [huniq _ hA, huniq _ hB]
  have hL_mem := range_image_mem_doubleCover_edgeMatchings G 2
    (fun m ↦ if m = 0 then u₀ else v₀) (fun m ↦ if m = 0 then v₀ else u₀)
    (fun m hm ↦ by interval_cases m <;> [exact huv₀_adj; exact huv₀_adj.symm])
    (fun a ha b hb h ↦ by interval_cases a <;> interval_cases b <;>
      first | rfl | exact (hu₀_ne_v₀ h).elim | exact (hu₀_ne_v₀ h.symm).elim)
    (fun a ha b hb h ↦ by interval_cases a <;> interval_cases b <;>
      first | rfl | exact (hu₀_ne_v₀ h.symm).elim | exact (hu₀_ne_v₀ h).elim)
  refine hFib_le_one.trans (hk_two ▸ Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hL_mem, ?_⟩⟩)
  rw [hE_s, Finset.image_image, show Finset.range 2 = {0, 1} by decide]; simp [Sym2.eq_swap]

private lemma connected_edge_fiber_le_on (G : SimpleGraph U) (E : Finset (Sym2 U)) (k : ℕ)
    (hk : 0 < k)
    (hconn : ∀ u ∈ E.biUnion Sym2.toFinset, ∀ v ∈ E.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 U))).Reachable u v)
    (Fib : Finset (Finset (Sym2 U) × Finset (Sym2 U)))
    (hFib_sub : ∀ p ∈ Fib, G.IsEdgeMatching #p.1 p.1 ∧ G.IsEdgeMatching #p.2 p.2 ∧
      #p.1 + #p.2 = k ∧ p.1 ∪ p.2 = E) :
    #Fib ≤ #((G.bipartiteDoubleCover.edgeMatchings k).filter
      fun M ↦ M.image (Sym2.map (Sum.elim id id)) = E) := by
  by_cases hFib : Fib.Nonempty
  · obtain ⟨⟨M₁, M₂⟩, hM₁₂⟩ := hFib
    by_cases hIne : (M₁ ∩ M₂).Nonempty
    · exact single_edge_fiber_le_on G E k hconn Fib hFib_sub hM₁₂ hIne
    · obtain ⟨hM₁, hM₂, hcard_k, hU_eq⟩ := hFib_sub (M₁, M₂) hM₁₂
      dsimp only at hM₁ hM₂ hcard_k hU_eq
      have hM_disj : Disjoint M₁ M₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hIne)
      have hE_card : #E = k := by rw [← hcard_k, ← Finset.card_union_of_disjoint hM_disj, hU_eq]
      have hFib_disj : ∀ p ∈ Fib, Disjoint p.1 p.2 := fun p hp ↦ by
        obtain ⟨_, _, hpk, hpU⟩ := hFib_sub p hp
        have hadd := Finset.card_union_add_card_inter p.1 p.2; rw [hpU, hE_card, hpk] at hadd
        exact Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp (by omega : #(p.1 ∩ p.2) = 0))
      obtain ⟨w₀, hw₀_in⟩ := biUnion_toFinset_nonempty (Finset.card_pos.mp (hE_card ▸ hk))
      obtain ⟨N₁, N₂, hN₁, hN₂, hN_disj, hN_union, u₀, hu₀_in, hu₀_start⟩ :
          ∃ N₁ N₂ : Finset (Sym2 U), G.IsEdgeMatching #N₁ N₁ ∧ G.IsEdgeMatching #N₂ N₂ ∧
            Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = E ∧ ∃ u₀ ∈ E.biUnion Sym2.toFinset,
            matchingPartner N₂ u₀ = u₀ ∨ ∀ u ∈ E.biUnion Sym2.toFinset,
              matchingPartner N₁ u ≠ u ∧ matchingPartner N₂ u ≠ u := by
        by_cases hall_ne : ∀ u ∈ E.biUnion Sym2.toFinset,
            matchingPartner M₁ u ≠ u ∧ matchingPartner M₂ u ≠ u
        · exact ⟨M₁, M₂, hM₁, hM₂, hM_disj, hU_eq, w₀, hw₀_in, Or.inr hall_ne⟩
        · push Not at hall_ne; obtain ⟨u₀, hu₀_in, hu₀⟩ := hall_ne
          exact if h₂0 : matchingPartner M₂ u₀ = u₀ then
            ⟨M₁, M₂, hM₁, hM₂, hM_disj, hU_eq, u₀, hu₀_in, Or.inl h₂0⟩
          else ⟨M₂, M₁, hM₂, hM₁, hM_disj.symm, Finset.union_comm M₂ M₁ ▸ hU_eq, u₀, hu₀_in,
            Or.inl (by_contra fun h₁0 ↦ h₂0 (hu₀ h₁0))⟩
      obtain ⟨x, hk_pos, hE_img, hx_adj, hx_left_inj, hx_right_inj, hedge_inj, hno_flip⟩ :=
        exists_alternating_walk_cover_on E k hE_card hconn N₁ N₂ hN₁ hN₂ hN_disj hN_union u₀
          hu₀_in hu₀_start
      have hFib_le_two : #Fib ≤ 2 := by
        refine (Finset.card_le_card_of_injOn (fun p ↦ decide (s(x 0, x 1) ∈ p.1))
          (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq (by decide)
        rintro ⟨A₁, A₂⟩ hA ⟨B₁, B₂⟩ hB hdec
        obtain ⟨hA₁, hA₂, _, hAU⟩ := hFib_sub (A₁, A₂) hA
        obtain ⟨hB₁, hB₂, _, hBU⟩ := hFib_sub (B₁, B₂) hB
        have hAd := hFib_disj (A₁, A₂) hA; have hBd := hFib_disj (B₁, B₂) hB
        dsimp only at hA₁ hA₂ hAU hB₁ hB₂ hBU hAd hBd
        have hmem_E : ∀ r < k, s(x r, x (r + 1)) ∈ E := fun r hr ↦
          hE_img ▸ Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩
        have hwalk_iff : ∀ r < k, s(x r, x (r + 1)) ∈ A₁ ↔ s(x r, x (r + 1)) ∈ B₁ := by
          intro r; induction r with
          | zero => exact fun _ ↦ decide_eq_decide.mp hdec
          | succ r ih =>
            intro hr1; have hr : r < k := by omega
            have hef : s(x r, x (r + 1)) ≠ s(x (r + 1), x (r + 2)) :=
              fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self r) (hedge_inj r hr (r + 1) hr1 h)
            have hnd : ¬ Disjoint (s(x r, x (r + 1)) : Sym2 U).toFinset
                (s(x (r + 1), x (r + 2)) : Sym2 U).toFinset :=
              Finset.not_disjoint_iff.mpr ⟨x (r + 1), by simp, by simp⟩
            have hdir : ∀ {X₁ X₂ Y₁ Y₂ : Finset (Sym2 U)},
                G.IsEdgeMatching #X₁ X₁ → G.IsEdgeMatching #Y₂ Y₂ → Disjoint X₁ X₂ →
                X₁ ∪ X₂ = E → Y₁ ∪ Y₂ = E → (s(x r, x (r + 1)) ∈ Y₁ → s(x r, x (r + 1)) ∈ X₁) →
                s(x (r + 1), x (r + 2)) ∈ X₁ → s(x (r + 1), x (r + 2)) ∈ Y₁ :=
              fun hX₁ hY₂ hXd hXU hYU he_imp hfX₁ ↦
                let heX₂ := (Finset.mem_union.mp (hXU.symm ▸ hmem_E r hr)).resolve_left fun heX₁ ↦
                  hnd ((isEdgeMatching_iff_card.mp hX₁).2.1 heX₁ hfX₁ hef)
                let heY₂ := (Finset.mem_union.mp (hYU.symm ▸ hmem_E r hr)).resolve_left
                  (mt he_imp (Finset.disjoint_right.mp hXd heX₂))
                (Finset.mem_union.mp (hYU.symm ▸ hmem_E (r + 1) hr1)).resolve_right fun hfY₂ ↦
                  hnd ((isEdgeMatching_iff_card.mp hY₂).2.1 heY₂ hfY₂ hef)
            exact ⟨hdir hA₁ hB₂ hAd hAU hBU (ih hr).mpr, hdir hB₁ hA₂ hBd hBU hAU (ih hr).mp⟩
        have hA₁_eq_B₁ : A₁ = B₁ := Finset.ext fun e ↦
          ⟨fun he ↦
            let ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (hE_img ▸ hAU ▸ Finset.mem_union_left _ he)
            hr_eq ▸ (hwalk_iff r (Finset.mem_range.mp hr)).mp (hr_eq.symm ▸ he),
           fun he ↦
            let ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (hE_img ▸ hBU ▸ Finset.mem_union_left _ he)
            hr_eq ▸ (hwalk_iff r (Finset.mem_range.mp hr)).mpr (hr_eq.symm ▸ he)⟩
        exact Prod.ext hA₁_eq_B₁ (by
          rw [← Finset.union_sdiff_cancel_left hAd, ← Finset.union_sdiff_cancel_left hBd,
            hAU, hBU, hA₁_eq_B₁])
      exact hFib_le_two.trans (two_le_doubleCover_of_walk_cover G E k hk_pos x hE_img hx_adj
        hx_left_inj hx_right_inj hno_flip)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hFib, Finset.card_empty]; exact Nat.zero_le _

end AltWalk

private lemma reachable_edge_closed {V : Type*} [DecidableEq V] {v₀ : V} {E : Finset (Sym2 V)}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) {e : Sym2 V} (he : e ∈ E)
    (hex : ∃ u ∈ e.toFinset, (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable v₀ u) :
    ∀ w ∈ e.toFinset, (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Reachable v₀ w := by
  obtain ⟨u, hue, hu_rch⟩ := hex; intro w hwe
  induction e using Sym2.ind with | _ x y =>
  have hadj : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Adj x y := by
    rw [fromEdgeSet_adj]; exact ⟨he, mt Sym2.mk_isDiag_iff.mpr (hnd _ he)⟩
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hue) with rfl | rfl <;>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hwe) with rfl | rfl
  exacts [hu_rch, hu_rch.trans hadj.reachable, hu_rch.trans hadj.symm.reachable, hu_rch]

private lemma card_antidiagonal_pairs_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    #((Finset.antidiagonal k).biUnion fun ab ↦ G.edgeMatchings ab.1 ×ˢ G.edgeMatchings ab.2) =
      ∑ ab ∈ Finset.antidiagonal k, G.edgeMatchingCount ab.1 * G.edgeMatchingCount ab.2 := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun ab _ ↦ by
      rw [Finset.card_product, edgeMatchingCount_eq_card_edgeMatchings,
        edgeMatchingCount_eq_card_edgeMatchings]
  · exact fun ab₁ _ ab₂ _ hne ↦ Finset.disjoint_left.mpr fun ⟨M₁, M₂⟩ h₁ h₂ ↦ hne (Prod.ext
      ((mem_edgeMatchings_iff.mp (Finset.mem_product.mp h₁).1).2.symm.trans
        (mem_edgeMatchings_iff.mp (Finset.mem_product.mp h₂).1).2)
      ((mem_edgeMatchings_iff.mp (Finset.mem_product.mp h₁).2).2.symm.trans
        (mem_edgeMatchings_iff.mp (Finset.mem_product.mp h₂).2).2))

private lemma filter_prod_fst_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → β → γ) (b : β) (c : γ) :
    (s.filter fun x ↦ (f x, g x (f x)) = (b, c)) = s.filter fun x ↦ f x = b ∧ g x b = c :=
  Finset.filter_congr fun _ _ ↦ by
    rw [Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1.symm ▸ h2⟩⟩

section FinInduction

variable {n : ℕ}

private noncomputable def firstCompEdges (E : Finset (Sym2 (Fin n))) : Finset (Sym2 (Fin n)) :=
  if h : (E.biUnion Sym2.toFinset).Nonempty then
    E.filter fun e ↦ ∀ u ∈ e.toFinset,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable
        ((E.biUnion Sym2.toFinset).min' h) u
  else ∅

private lemma firstCompEdges_subset (E : Finset (Sym2 (Fin n))) : firstCompEdges E ⊆ E := by
  dsimp [firstCompEdges]; split_ifs; exacts [Finset.filter_subset _ _, Finset.empty_subset _]

private lemma firstCompEdges_spec {E : Finset (Sym2 (Fin n))}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) (hne : (E.biUnion Sym2.toFinset).Nonempty) :
    let v₀ := (E.biUnion Sym2.toFinset).min' hne
    let E₁ := firstCompEdges E
    E₁.Nonempty ∧ v₀ ∈ E₁.biUnion Sym2.toFinset ∧
      (∀ u ∈ E₁.biUnion Sym2.toFinset, v₀ ≤ u) ∧
      (∀ e ∈ E \ E₁, ∀ u ∈ e.toFinset, v₀ < u ∧ u ∉ E₁.biUnion Sym2.toFinset) ∧
      (∀ u ∈ E₁.biUnion Sym2.toFinset, ∀ v ∈ E₁.biUnion Sym2.toFinset,
        (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Reachable u v) := by
  intro v₀ E₁
  have hmem_E₁ : ∀ {e : Sym2 (Fin n)}, e ∈ E₁ ↔ e ∈ E ∧ ∀ u ∈ e.toFinset,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable v₀ u := fun {e} ↦ by
    dsimp [E₁, firstCompEdges]; rw [dite_eq_left hne]; exact Finset.mem_filter
  obtain ⟨e₀, he₀, hv₀e⟩ := Finset.mem_biUnion.mp (Finset.min'_mem _ hne)
  have he₀_in : e₀ ∈ E₁ := hmem_E₁.mpr
    ⟨he₀, reachable_edge_closed hnd he₀ ⟨v₀, hv₀e, Reachable.rfl⟩⟩
  have hv₀_in : v₀ ∈ E₁.biUnion Sym2.toFinset := Finset.mem_biUnion.mpr ⟨e₀, he₀_in, hv₀e⟩
  have hrch_of_mem : ∀ u ∈ E₁.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable v₀ u := fun u hu ↦ by
    obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hu; exact (hmem_E₁.mp he).2 u hue
  have hrch_v₀ : ∀ u ∈ E₁.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Reachable v₀ u := fun u hu ↦ by
    obtain ⟨q⟩ := hrch_of_mem u hu
    have hlift : ∀ {a b : Fin n} (r : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Walk a b),
        (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).Reachable v₀ a →
        (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Reachable a b := by
      intro a b r; induction r with
      | nil => exact fun _ ↦ Reachable.rfl
      | @cons a c b hadj _ ih =>
        intro haR; rw [fromEdgeSet_adj] at hadj
        have hac_sub := reachable_edge_closed hnd hadj.1 ⟨a, by simp, haR⟩
        have hadj₁ : (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Adj a c := by
          rw [fromEdgeSet_adj]; exact ⟨hmem_E₁.mpr ⟨hadj.1, hac_sub⟩, hadj.2⟩
        exact hadj₁.reachable.trans (ih (hac_sub c (by simp)))
    exact hlift q Reachable.rfl
  refine ⟨⟨e₀, he₀_in⟩, hv₀_in,
    fun u hu ↦ Finset.min'_le _ u (Finset.biUnion_subset_biUnion_of_subset_left _
      (firstCompEdges_subset E) hu),
    fun e he u hue ↦ ?_, fun u hu v hv ↦ (hrch_v₀ u hu).symm.trans (hrch_v₀ v hv)⟩
  obtain ⟨heE, he_not⟩ := Finset.mem_sdiff.mp he
  have hu_not : u ∉ E₁.biUnion Sym2.toFinset := fun hu_in ↦ he_not
    (hmem_E₁.mpr ⟨heE, reachable_edge_closed hnd heE ⟨u, hue, hrch_of_mem u hu_in⟩⟩)
  exact ⟨lt_of_le_of_ne (Finset.min'_le _ u (Finset.mem_biUnion.mpr ⟨e, heE, hue⟩))
    (fun h ↦ hu_not (h ▸ hv₀_in)), hu_not⟩

private noncomputable def remSpanningGraph (G : SimpleGraph (Fin n))
    (E₁ : Finset (Sym2 (Fin n))) : SimpleGraph (Fin n) :=
  if h : (E₁.biUnion Sym2.toFinset).Nonempty then
    SimpleGraph.fromEdgeSet {e ∈ G.edgeSet | ∀ u ∈ e.toFinset,
      (E₁.biUnion Sym2.toFinset).min' h < u ∧ u ∉ E₁.biUnion Sym2.toFinset}
  else ⊥

private lemma mem_remSpanningGraph_edgeSet_iff {G : SimpleGraph (Fin n)}
    {E₁ : Finset (Sym2 (Fin n))} (hbi : (E₁.biUnion Sym2.toFinset).Nonempty) {e : Sym2 (Fin n)} :
    e ∈ (remSpanningGraph G E₁).edgeSet ↔
      e ∈ G.edgeSet ∧ ∀ u ∈ e.toFinset,
        (E₁.biUnion Sym2.toFinset).min' hbi < u ∧ u ∉ E₁.biUnion Sym2.toFinset := by
  induction e using Sym2.ind with | _ x y =>
  change (remSpanningGraph G E₁).Adj x y ↔ _
  dsimp [remSpanningGraph]; rw [dite_eq_left hbi, fromEdgeSet_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h.1⟩⟩

private lemma remSpanningGraph_le (G : SimpleGraph (Fin n)) (E₁ : Finset (Sym2 (Fin n))) :
    remSpanningGraph G E₁ ≤ G := fun _ _ hadj ↦ by
  dsimp [remSpanningGraph] at hadj; split_ifs at hadj with h
  · exact ((fromEdgeSet_adj _).mp hadj).1.1
  · exact hadj.elim

private lemma firstCompEdges_union_of_rem (G : SimpleGraph (Fin n))
    {E₁ E₂ : Finset (Sym2 (Fin n))} (hE₁_ne : E₁.Nonempty)
    (hE₁_conn : ∀ u ∈ E₁.biUnion Sym2.toFinset, ∀ v ∈ E₁.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Reachable u v)
    (hE₂_rem : ∀ e ∈ E₂, e ∈ (remSpanningGraph G E₁).edgeSet) :
    firstCompEdges (E₁ ∪ E₂) = E₁ := by
  have hbi₁_ne := biUnion_toFinset_nonempty hE₁_ne
  let v₀ := (E₁.biUnion Sym2.toFinset).min' hbi₁_ne
  have hE₂_props : ∀ e ∈ E₂, ∀ u ∈ e.toFinset, v₀ < u ∧ u ∉ E₁.biUnion Sym2.toFinset :=
    fun e he ↦ ((mem_remSpanningGraph_edgeSet_iff hbi₁_ne).mp (hE₂_rem e he)).2
  have hbiU_ne : ((E₁ ∪ E₂).biUnion Sym2.toFinset).Nonempty :=
    hbi₁_ne.mono (Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left)
  have hmin_eq : ((E₁ ∪ E₂).biUnion Sym2.toFinset).min' hbiU_ne = v₀ := by
    refine le_antisymm (Finset.min'_le _ _ (Finset.biUnion_subset_biUnion_of_subset_left _
      Finset.subset_union_left (Finset.min'_mem _ hbi₁_ne))) (Finset.le_min' _ _ _ fun u hu ↦ ?_)
    rw [Finset.union_biUnion, Finset.mem_union] at hu
    refine hu.elim (Finset.min'_le _ u) fun hu₂ ↦ ?_
    obtain ⟨e, he₂, hue⟩ := Finset.mem_biUnion.mp hu₂; exact (hE₂_props e he₂ u hue).1.le
  have hcomp_sub : ∀ {u : Fin n},
      (SimpleGraph.fromEdgeSet ((E₁ ∪ E₂ : Finset _) : Set _)).Reachable v₀ u →
      u ∈ E₁.biUnion Sym2.toFinset := fun ⟨q⟩ ↦ by
    have hwalk : ∀ {a b : Fin n}
        (r : (SimpleGraph.fromEdgeSet ((E₁ ∪ E₂ : Finset _) : Set _)).Walk a b),
        a ∈ E₁.biUnion Sym2.toFinset → b ∈ E₁.biUnion Sym2.toFinset := by
      intro a b r; induction r with
      | nil => exact id
      | @cons a c b hadj _ ih =>
        intro ha; rw [fromEdgeSet_adj] at hadj
        exact (Finset.mem_union.mp hadj.1).elim
          (fun h1 ↦ ih (Finset.mem_biUnion.mpr ⟨s(a, c), h1, by simp⟩))
          (fun h2 ↦ ((hE₂_props _ h2 a (by simp)).2 ha).elim)
    exact hwalk q (Finset.min'_mem _ hbi₁_ne)
  dsimp [firstCompEdges]; rw [dite_eq_left hbiU_ne, hmin_eq]
  refine Finset.ext fun e ↦ ⟨fun he ↦ ?_, fun he₁ ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ he₁, fun u hue ↦
      (hE₁_conn v₀ (Finset.min'_mem _ hbi₁_ne) u (Finset.mem_biUnion.mpr ⟨e, he₁, hue⟩)).mono
        (fromEdgeSet_mono (Finset.coe_subset.mpr Finset.subset_union_left))⟩⟩
  obtain ⟨heU, he_sub⟩ := Finset.mem_filter.mp he
  refine (Finset.mem_union.mp heU).resolve_right fun he₂ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  exact (hE₂_props _ he₂ a (by simp)).2 (hcomp_sub (he_sub a (by simp)))

private lemma glue_doubleCover_rem (G : SimpleGraph (Fin n)) (E₁ : Finset (Sym2 (Fin n)))
    (hE₁_ne : E₁.Nonempty)
    (hE₁_conn : ∀ u ∈ E₁.biUnion Sym2.toFinset, ∀ v ∈ E₁.biUnion Sym2.toFinset,
      (SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 (Fin n)))).Reachable u v)
    (k k₁ : ℕ) (hk₁_le : k₁ ≤ k) :
    #((G.bipartiteDoubleCover.edgeMatchings k₁).filter
        fun M ↦ M.image (Sym2.map (Sum.elim id id)) = E₁) *
      (remSpanningGraph G E₁).bipartiteDoubleCover.edgeMatchingCount (k - k₁) ≤
    #((G.bipartiteDoubleCover.edgeMatchings k).filter
        fun M ↦ firstCompEdges (M.image (Sym2.map (Sum.elim id id))) = E₁ ∧
          #(M.filter fun e ↦ Sym2.map (Sum.elim id id) e ∈ E₁) = k₁) := by
  let proj : Sym2 (Fin n ⊕ Fin n) → Sym2 (Fin n) := Sym2.map (Sum.elim id id)
  let A₁ := (G.bipartiteDoubleCover.edgeMatchings k₁).filter fun M ↦ M.image proj = E₁
  let A₂ := (remSpanningGraph G E₁).bipartiteDoubleCover.edgeMatchings (k - k₁)
  rw [edgeMatchingCount_eq_card_edgeMatchings, ← Finset.card_product]
  have hbi₁_ne := biUnion_toFinset_nonempty hE₁_ne
  have hproj_rem : ∀ {e : Sym2 (Fin n ⊕ Fin n)},
      e ∈ (remSpanningGraph G E₁).bipartiteDoubleCover.edgeSet →
      proj e ∈ (remSpanningGraph G E₁).edgeSet := fun {e} hadj ↦ by
    induction e using Sym2.ind with | _ x y =>
    cases x <;> cases y <;> first | exact False.elim hadj | exact hadj
  have hL₂_not_V₁ : ∀ {L₂}, L₂ ∈ A₂ → ∀ e ∈ L₂, ∀ w ∈ e.toFinset,
      Sum.elim id id w ∉ E₁.biUnion Sym2.toFinset := fun hL₂ e he w hwe ↦
    (((mem_remSpanningGraph_edgeSet_iff hbi₁_ne).mp
      (hproj_rem ((isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hL₂)).1 e he))).2
        _ (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨w, Sym2.mem_toFinset.mp hwe, rfl⟩))).2
  have hfilt_eq : ∀ {L₁ L₂}, L₁ ∈ A₁ → L₂ ∈ A₂ →
      (L₁ ∪ L₂).filter (fun e ↦ proj e ∈ E₁) = L₁ := fun hL₁ hL₂ ↦ Finset.ext fun e ↦
    ⟨fun he ↦ (Finset.mem_union.mp (Finset.mem_filter.mp he).1).resolve_right fun he₂ ↦ by
      induction e using Sym2.ind with | _ x y =>
      exact hL₂_not_V₁ hL₂ _ he₂ x (by simp)
        (Finset.mem_biUnion.mpr ⟨proj s(x, y), (Finset.mem_filter.mp he).2, by simp [proj]⟩),
     fun he₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _ he₁,
      (Finset.mem_filter.mp hL₁).2 ▸ Finset.mem_image_of_mem _ he₁⟩⟩
  have hdisj_of : ∀ {L₁ L₂}, L₁ ∈ A₁ → L₂ ∈ A₂ →
      ∀ e₁ ∈ L₁, ∀ e₂ ∈ L₂, Disjoint e₁.toFinset e₂.toFinset := fun hL₁ hL₂ e₁ he₁ e₂ he₂ ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hL₂_not_V₁ hL₂ e₂ he₂ w hw₂ (Finset.mem_biUnion.mpr
      ⟨proj e₁, (Finset.mem_filter.mp hL₁).2 ▸ Finset.mem_image_of_mem proj he₁,
        Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨w, Sym2.mem_toFinset.mp hw₁, rfl⟩)⟩)
  have hdisj_set : ∀ {L₁ L₂}, L₁ ∈ A₁ → L₂ ∈ A₂ → Disjoint L₁ L₂ := fun hL₁ hL₂ ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with | _ x y =>
      exact Finset.disjoint_left.mp (hdisj_of hL₁ hL₂ _ he₁ _ he₂)
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
        (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y))
  have hdc_le : (remSpanningGraph G E₁).bipartiteDoubleCover ≤ G.bipartiteDoubleCover :=
    fun x y hadj ↦ by cases x <;> cases y <;>
      first | exact False.elim hadj | exact remSpanningGraph_le G E₁ hadj
  refine Finset.card_le_card_of_injOn (fun p : Finset _ × Finset _ ↦ p.1 ∪ p.2)
    (fun ⟨L₁, L₂⟩ hp ↦ ?_) (fun ⟨L₁, L₂⟩ hp ⟨L₁', L₂'⟩ hp' heq ↦ ?_)
  · obtain ⟨hL₁, hL₂⟩ := Finset.mem_product.mp hp; dsimp only at hL₁ hL₂
    have hL₁' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp (Finset.mem_filter.mp hL₁).1)
    have hL₂' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hL₂)
    have hL₂_G := isEdgeMatching_iff_card.mp ((mem_edgeMatchings_iff.mp hL₂).of_le hdc_le)
    refine Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
      ⟨fun e he ↦ (Finset.mem_union.mp he).elim (hL₁'.1 e) (hL₂_G.1 e),
       fun e₁ h₁ e₂ h₂ hne ↦ by
         rcases Finset.mem_union.mp h₁ with h₁a | h₁b <;>
           rcases Finset.mem_union.mp h₂ with h₂a | h₂b
         exacts [hL₁'.2.1 h₁a h₂a hne, hdisj_of hL₁ hL₂ e₁ h₁a e₂ h₂b,
           (hdisj_of hL₁ hL₂ e₂ h₂a e₁ h₁b).symm, hL₂'.2.1 h₁b h₂b hne],
       by rw [Finset.card_union_of_disjoint (hdisj_set hL₁ hL₂), hL₁'.2.2, hL₂'.2.2]; omega⟩),
      ?_, by dsimp only; rw [hfilt_eq hL₁ hL₂, hL₁'.2.2]⟩
    dsimp only; rw [Finset.image_union, (Finset.mem_filter.mp hL₁).2]
    refine firstCompEdges_union_of_rem G hE₁_ne hE₁_conn fun e he ↦ ?_
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he; exact hproj_rem (hL₂'.1 e' he')
  · obtain ⟨hL₁, hL₂⟩ := Finset.mem_product.mp hp; obtain ⟨hL₁', hL₂'⟩ := Finset.mem_product.mp hp'
    dsimp only at hL₁ hL₂ hL₁' hL₂' heq ⊢
    have h1 : L₁ = L₁' := by rw [← hfilt_eq hL₁ hL₂, ← hfilt_eq hL₁' hL₂', heq]
    exact Prod.ext h1 (by rw [← Finset.union_sdiff_cancel_left (hdisj_set hL₁ hL₂),
      ← Finset.union_sdiff_cancel_left (hdisj_set hL₁' hL₂'), heq, h1])

private lemma split_antidiagonal_fiber_fin (G : SimpleGraph (Fin n)) (E₁ : Finset (Sym2 (Fin n)))
    (k k₁ : ℕ) (hk : 0 < k) (F : Finset (Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n))))
    (hF : ∀ p ∈ F, G.IsEdgeMatching #p.1 p.1 ∧ G.IsEdgeMatching #p.2 p.2 ∧
      #p.1 + #p.2 = k ∧ firstCompEdges (p.1 ∪ p.2) = E₁ ∧ #(p.1 ∩ E₁) + #(p.2 ∩ E₁) = k₁) :
    #F ≤ #(F.image fun p ↦ (p.1 ∩ E₁, p.2 ∩ E₁)) *
        ∑ ab ∈ Finset.antidiagonal (k - k₁),
          (remSpanningGraph G E₁).edgeMatchingCount ab.1 *
            (remSpanningGraph G E₁).edgeMatchingCount ab.2 := by
  rw [← card_antidiagonal_pairs_eq_sum (remSpanningGraph G E₁) (k - k₁), ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p : Finset _ × Finset _ ↦ ((p.1 ∩ E₁, p.2 ∩ E₁), (p.1 \ E₁, p.2 \ E₁)))
    (fun ⟨M₁, M₂⟩ hp ↦ ?_) (fun ⟨M₁, M₂⟩ _ ⟨M₁', M₂'⟩ _ heq ↦ ?_)
  · obtain ⟨hM₁_em, hM₂_em, hsum_k, hE₁_eq, hk₁_eq⟩ := hF (M₁, M₂) hp
    dsimp only at hM₁_em hM₂_em hsum_k hE₁_eq hk₁_eq
    have hM₁ := isEdgeMatching_iff_card.mp hM₁_em; have hM₂ := isEdgeMatching_iff_card.mp hM₂_em
    have hneU := biUnion_toFinset_nonempty_of_add_pos (A := M₁) (B := M₂) (by omega)
    have hndU : ∀ e ∈ M₁ ∪ M₂, ¬ e.IsDiag := fun e he ↦
      G.not_isDiag_of_mem_edgeSet ((Finset.mem_union.mp he).elim (hM₁.1 e) (hM₂.1 e))
    obtain ⟨_, hv₀_in, hge_v₀, hsdiff_props, _⟩ := firstCompEdges_spec hndU hneU
    rw [hE₁_eq] at hv₀_in hge_v₀ hsdiff_props
    have hbi₁_ne : (E₁.biUnion Sym2.toFinset).Nonempty := ⟨_, hv₀_in⟩
    have hmin_eq : (E₁.biUnion Sym2.toFinset).min' hbi₁_ne =
        ((M₁ ∪ M₂).biUnion Sym2.toFinset).min' hneU :=
      le_antisymm (Finset.min'_le _ _ hv₀_in) (Finset.le_min' _ _ _ hge_v₀)
    have hsdiff_rem : ∀ {M : Finset (Sym2 (Fin n))}, G.IsEdgeMatching #M M → M ⊆ M₁ ∪ M₂ →
        (M \ E₁) ∈ (remSpanningGraph G E₁).edgeMatchings #(M \ E₁) := fun hM_m hM_sub ↦
      let hM' := isEdgeMatching_iff_card.mp hM_m
      mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
        ⟨fun e he ↦ let ⟨heM, he_not⟩ := Finset.mem_sdiff.mp he
          (mem_remSpanningGraph_edgeSet_iff hbi₁_ne).mpr ⟨hM'.1 _ heM, fun u hu ↦
            hmin_eq ▸ hsdiff_props _ (Finset.mem_sdiff.mpr ⟨hM_sub heM, he_not⟩) u hu⟩,
         fun _ h₁ _ h₂ hne ↦ hM'.2.1 (Finset.sdiff_subset h₁) (Finset.sdiff_subset h₂) hne, rfl⟩)
    have hc1 := Finset.card_inter_add_card_sdiff M₁ E₁
    have hc2 := Finset.card_inter_add_card_sdiff M₂ E₁
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
      Finset.mem_biUnion.mpr ⟨(#(M₁ \ E₁), #(M₂ \ E₁)), Finset.mem_antidiagonal.mpr (by omega),
        Finset.mem_product.mpr ⟨hsdiff_rem hM₁_em Finset.subset_union_left,
          hsdiff_rem hM₂_em Finset.subset_union_right⟩⟩⟩
  · obtain ⟨h1a, h1b⟩ := Prod.mk.inj heq
    obtain ⟨hI1, hI2⟩ := Prod.mk.inj h1a; obtain ⟨hD1, hD2⟩ := Prod.mk.inj h1b
    exact Prod.ext
      (by rw [← Finset.sdiff_union_inter M₁ E₁, ← Finset.sdiff_union_inter M₁' E₁, hI1, hD1])
      (by rw [← Finset.sdiff_union_inter M₂ E₁, ← Finset.sdiff_union_inter M₂' E₁, hI2, hD2])

private lemma sum_antidiagonal_le_doubleCover_fin :
    ∀ (k : ℕ) (G : SimpleGraph (Fin n)),
      ∑ ab ∈ Finset.antidiagonal k, G.edgeMatchingCount ab.1 * G.edgeMatchingCount ab.2 ≤
        G.bipartiteDoubleCover.edgeMatchingCount k := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G; by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [← card_antidiagonal_pairs_eq_sum, edgeMatchingCount_eq_card_edgeMatchings]
      let P := (Finset.antidiagonal k).biUnion
        fun ab ↦ G.edgeMatchings ab.1 ×ˢ G.edgeMatchings ab.2
      let proj : Sym2 (Fin n ⊕ Fin n) → Sym2 (Fin n) := Sym2.map (Sum.elim id id)
      let idxP : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) × ℕ :=
        fun p ↦ (firstCompEdges (p.1 ∪ p.2),
          #(p.1 ∩ firstCompEdges (p.1 ∪ p.2)) + #(p.2 ∩ firstCompEdges (p.1 ∪ p.2)))
      let idxM : Finset (Sym2 (Fin n ⊕ Fin n)) → Finset (Sym2 (Fin n)) × ℕ :=
        fun M ↦ (firstCompEdges (M.image proj),
          #(M.filter fun e ↦ proj e ∈ firstCompEdges (M.image proj)))
      have hP_mem : ∀ p ∈ P, G.IsEdgeMatching #p.1 p.1 ∧ G.IsEdgeMatching #p.2 p.2 ∧
          #p.1 + #p.2 = k := fun p hp ↦ by
        obtain ⟨ab, hab, hp_ab⟩ := Finset.mem_biUnion.mp hp
        have h1 := mem_edgeMatchings_iff.mp (Finset.mem_product.mp hp_ab).1
        have h2 := mem_edgeMatchings_iff.mp (Finset.mem_product.mp hp_ab).2
        exact ⟨h1.2 ▸ h1, h2.2 ▸ h2, by rw [h1.2, h2.2, Finset.mem_antidiagonal.mp hab]⟩
      have hM_le : ∑ ek ∈ P.image idxP,
          #((G.bipartiteDoubleCover.edgeMatchings k).filter fun M ↦ idxM M = ek) ≤
          #(G.bipartiteDoubleCover.edgeMatchings k) := by
        rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
          fun _ h₁ h₂ ↦ hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
        exact Finset.card_le_card fun _ hM ↦
          let ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hM; (Finset.mem_filter.mp hmem).1
      rw [Finset.card_eq_sum_card_image idxP P]
      refine (Finset.sum_le_sum fun ⟨E₁, k₁⟩ hek ↦ ?_).trans hM_le
      obtain ⟨⟨M₁₀, M₂₀⟩, hp₀, hek_eq⟩ := Finset.mem_image.mp hek
      obtain ⟨hM₁₀_em, hM₂₀_em, hsum₀⟩ := hP_mem (M₁₀, M₂₀) hp₀
      dsimp only at hM₁₀_em hM₂₀_em hsum₀
      have hE₁_eq : firstCompEdges (M₁₀ ∪ M₂₀) = E₁ := (Prod.mk.inj hek_eq).1
      have hk₁_eq : #(M₁₀ ∩ E₁) + #(M₂₀ ∩ E₁) = k₁ := by
        have h2 := (Prod.mk.inj hek_eq).2; dsimp [idxP] at h2; rwa [hE₁_eq] at h2
      have hbi₀_ne := biUnion_toFinset_nonempty_of_add_pos (A := M₁₀) (B := M₂₀) (by omega)
      have hnd₀ : ∀ e ∈ M₁₀ ∪ M₂₀, ¬ e.IsDiag := fun e he ↦
        G.not_isDiag_of_mem_edgeSet ((Finset.mem_union.mp he).elim
          ((isEdgeMatching_iff_card.mp hM₁₀_em).1 e) ((isEdgeMatching_iff_card.mp hM₂₀_em).1 e))
      obtain ⟨hE₁_ne, _, _, _, hE₁_conn⟩ := firstCompEdges_spec hnd₀ hbi₀_ne
      rw [hE₁_eq] at hE₁_ne hE₁_conn
      have hk₁_pos : 0 < k₁ := by
        obtain ⟨e₀, he₀⟩ := hE₁_ne
        rcases Finset.mem_union.mp ((hE₁_eq ▸ firstCompEdges_subset _) he₀) with h1 | h2
        · have := Finset.card_pos.mpr ⟨e₀, Finset.mem_inter.mpr ⟨h1, he₀⟩⟩; omega
        · have := Finset.card_pos.mpr ⟨e₀, Finset.mem_inter.mpr ⟨h2, he₀⟩⟩; omega
      have hk₁_le : k₁ ≤ k := by
        have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := M₁₀) (s₂ := E₁))
        have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := M₂₀) (s₂ := E₁))
        omega
      rw [filter_prod_fst_eq P (fun p ↦ firstCompEdges (p.1 ∪ p.2))
            (fun p E ↦ #(p.1 ∩ E) + #(p.2 ∩ E)) E₁ k₁,
          filter_prod_fst_eq (G.bipartiteDoubleCover.edgeMatchings k)
            (fun M ↦ firstCompEdges (M.image proj))
            (fun M E ↦ #(M.filter fun e ↦ proj e ∈ E)) E₁ k₁]
      let F := P.filter fun p ↦
        firstCompEdges (p.1 ∪ p.2) = E₁ ∧ #(p.1 ∩ E₁) + #(p.2 ∩ E₁) = k₁
      have hF : ∀ p ∈ F, G.IsEdgeMatching #p.1 p.1 ∧ G.IsEdgeMatching #p.2 p.2 ∧
          #p.1 + #p.2 = k ∧ firstCompEdges (p.1 ∪ p.2) = E₁ ∧ #(p.1 ∩ E₁) + #(p.2 ∩ E₁) = k₁ :=
        fun p hp ↦ let ⟨hpP, h1, h2⟩ := Finset.mem_filter.mp hp
          let ⟨hm1, hm2, hs⟩ := hP_mem p hpP; ⟨hm1, hm2, hs, h1, h2⟩
      let Fib₁ := F.image fun p ↦ (p.1 ∩ E₁, p.2 ∩ E₁)
      have hFib₁_sub : ∀ q ∈ Fib₁, G.IsEdgeMatching #q.1 q.1 ∧ G.IsEdgeMatching #q.2 q.2 ∧
          #q.1 + #q.2 = k₁ ∧ q.1 ∪ q.2 = E₁ := fun q hq ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hm1, hm2, _, hAE₁, hAk₁⟩ := hF p hp
        have hinter_em : ∀ {A : Finset (Sym2 (Fin n))},
            G.IsEdgeMatching #A A → G.IsEdgeMatching #(A ∩ E₁) (A ∩ E₁) := fun hAm ↦
          let hAm' := isEdgeMatching_iff_card.mp hAm
          isEdgeMatching_iff_card.mpr ⟨fun _ he ↦ hAm'.1 _ (Finset.inter_subset_left he),
            fun _ h₁ _ h₂ hne ↦
              hAm'.2.1 (Finset.inter_subset_left h₁) (Finset.inter_subset_left h₂) hne, rfl⟩
        exact ⟨hinter_em hm1, hinter_em hm2, hAk₁, by
          rw [← Finset.union_inter_distrib_right]
          exact Finset.inter_eq_right.mpr (hAE₁ ▸ firstCompEdges_subset _)⟩
      exact (split_antidiagonal_fiber_fin G E₁ k k₁ (Nat.pos_of_ne_zero hk0) F hF).trans
        ((Nat.mul_le_mul (connected_edge_fiber_le_on G E₁ k₁ hk₁_pos hE₁_conn Fib₁ hFib₁_sub)
          (ih (k - k₁) (by omega) (remSpanningGraph G E₁))).trans
          (glue_doubleCover_rem G E₁ hE₁_ne hE₁_conn k k₁ hk₁_le))

end FinInduction

/-- **Convolution Matching Inequality for `SimpleGraph.bipartiteDoubleCover`**: for every finite
simple graph `G` and every `k : ℕ`, the antidiagonal matching convolution
`∑_{a + b = k} m_a(G) * m_b(G)` is bounded above by `m_k(G.bipartiteDoubleCover)`. -/
theorem sum_antidiagonal_edgeMatchingCount_le_bipartiteDoubleCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    ∑ p ∈ Finset.antidiagonal k, G.edgeMatchingCount p.1 * G.edgeMatchingCount p.2 ≤
      G.bipartiteDoubleCover.edgeMatchingCount k := by
  classical
  obtain ⟨e⟩ : Nonempty (V ≃ Fin (Fintype.card V)) := Fintype.truncEquivFin V |>.nonempty
  let iso : G ≃g G.map e.toEmbedding := Iso.map e G
  rw [Finset.sum_congr rfl fun p _ ↦ by
      rw [iso.edgeMatchingCount_eq p.1, iso.edgeMatchingCount_eq p.2],
    iso.bipartiteDoubleCover.edgeMatchingCount_eq k]
  exact sum_antidiagonal_le_doubleCover_fin k (G.map e.toEmbedding)

/-- **Gibson / Alon–Friedland Bipartite Double-Cover Squaring Inequality**: for every finite simple
graph `G` and every `ℓ : ℕ`, `m_ℓ(G)^2 ≤ m_{2ℓ}(G.bipartiteDoubleCover)`. -/
theorem edgeMatchingCount_sq_le_bipartiteDoubleCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ ^ 2 ≤ G.bipartiteDoubleCover.edgeMatchingCount (2 * ℓ) := by
  have hmem : (ℓ, ℓ) ∈ Finset.antidiagonal (2 * ℓ) := Finset.mem_antidiagonal.mpr (two_mul ℓ).symm
  calc G.edgeMatchingCount ℓ ^ 2
      = G.edgeMatchingCount ℓ * G.edgeMatchingCount ℓ := sq _
    _ ≤ ∑ p ∈ Finset.antidiagonal (2 * ℓ), G.edgeMatchingCount p.1 * G.edgeMatchingCount p.2 :=
        Finset.single_le_sum (f := fun p ↦ G.edgeMatchingCount p.1 * G.edgeMatchingCount p.2)
          (fun _ _ ↦ Nat.zero_le _) hmem
    _ ≤ G.bipartiteDoubleCover.edgeMatchingCount (2 * ℓ) :=
        G.sum_antidiagonal_edgeMatchingCount_le_bipartiteDoubleCover (2 * ℓ)

/-- **Perfect-Matching Bipartite Double-Cover Squaring Inequality**: for every finite simple graph
`G`, `Φ(G)^2 ≤ Φ(G.bipartiteDoubleCover)`. -/
theorem perfectMatchingCount_sq_le_bipartiteDoubleCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.perfectMatchingCount ^ 2 ≤ G.bipartiteDoubleCover.perfectMatchingCount := by
  have heven_dc : Even (Fintype.card (V ⊕ V)) := by rw [Fintype.card_sum]; exact ⟨_, rfl⟩
  rw [G.bipartiteDoubleCover.perfectMatchingCount_of_even heven_dc,
    show Fintype.card (V ⊕ V) / 2 = Fintype.card V by rw [Fintype.card_sum]; omega]
  rcases Nat.even_or_odd (Fintype.card V) with heven | hodd
  · rw [G.perfectMatchingCount_of_even heven]
    simpa [Nat.two_mul_div_two_of_even heven] using
      G.edgeMatchingCount_sq_le_bipartiteDoubleCover (Fintype.card V / 2)
  · rw [G.perfectMatchingCount_of_odd hodd, zero_pow (by decide : 2 ≠ 0)]; exact Nat.zero_le _

end SquaringInequality

/-! ### 3. Alon–Friedland / Kahn–Lovász General Perfect-Matching Bound -/

section KahnLovasz

variable {V : Type*} [Fintype V]

private lemma edgeMatchingCount_card_bipartiteDoubleCover_le_prod_bregmanWeight
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.bipartiteDoubleCover.edgeMatchingCount (Fintype.card V) : ℝ) ≤
      ∏ v : V, Real.bregmanWeight (G.degree v) := by
  classical
  let K := G.bipartiteDoubleCover
  let X : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hXY_card : Fintype.card X = Fintype.card Y := by
    rw [Fintype.card_coe, Fintype.card_coe]; simp [X, Y]
  have hbip : K.IsBipartiteWith (X : Set (V ⊕ V)) (Y : Set (V ⊕ V)) :=
    G.isBipartiteWith_bipartiteDoubleCover_map
  have hcount : K.edgeMatchingCount (Fintype.card V) =
      Fintype.card {f : X ≃ Y // ∀ x : X, K.Adj x.val (f x).val} := by
    rw [← show #X = Fintype.card V by simp [X], hbip.edgeMatchingCount_card_left,
      Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      ⟨fun f ↦ ⟨Equiv.ofBijective f.val
          ((Fintype.bijective_iff_injective_and_card f.val).mpr ⟨f.property.1, hXY_card⟩),
              f.property.2⟩,
       fun f ↦ ⟨f.val, f.val.injective, f.property⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)⟩
  have hprod : (∏ x ∈ X, Real.bregmanWeight (K.degree x)) =
      ∏ v : V, Real.bregmanWeight (G.degree v) := by
    simp only [X, Finset.prod_map, K]
    exact Finset.prod_congr rfl fun v _ ↦ congrArg Real.bregmanWeight
      (G.degree_bipartiteDoubleCover_inl v)
  rw [hcount, ← hprod]; exact card_bipartiteEquiv_le_prod_bregmanWeight K hbip

/-- **Alon–Friedland / Kahn–Lovász Squared Perfect-Matching Bound**: for every finite simple graph
`G`, `(Φ(G) : ℝ)^2 ≤ ∏ v : V, Real.bregmanWeight (G.degree v)`. -/
theorem perfectMatchingCount_sq_le_prod_bregmanWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.perfectMatchingCount : ℝ) ^ 2 ≤ ∏ v : V, Real.bregmanWeight (G.degree v) := by
  have heven_dc : Even (Fintype.card (V ⊕ V)) := by rw [Fintype.card_sum]; exact ⟨_, rfl⟩
  have hdc_pm : G.bipartiteDoubleCover.perfectMatchingCount =
      G.bipartiteDoubleCover.edgeMatchingCount (Fintype.card V) := by
    rw [G.bipartiteDoubleCover.perfectMatchingCount_of_even heven_dc,
      show Fintype.card (V ⊕ V) / 2 = Fintype.card V by rw [Fintype.card_sum]; omega]
  have hsq_nat : G.perfectMatchingCount ^ 2 ≤
      G.bipartiteDoubleCover.edgeMatchingCount (Fintype.card V) :=
    hdc_pm ▸ G.perfectMatchingCount_sq_le_bipartiteDoubleCover
  exact (by exact_mod_cast hsq_nat : (G.perfectMatchingCount : ℝ) ^ 2 ≤ _).trans
    (edgeMatchingCount_card_bipartiteDoubleCover_le_prod_bregmanWeight G)

/-- **Alon–Friedland / Kahn–Lovász General Perfect-Matching Bound**: for every finite simple graph
`G`, `(Φ(G) : ℝ) ≤ ∏ v : V, (Real.bregmanWeight (G.degree v)) ^ (1 / 2)`. -/
theorem perfectMatchingCount_le_prod_sqrt_bregmanWeight (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.perfectMatchingCount : ℝ) ≤
      ∏ v : V, (Real.bregmanWeight (G.degree v)) ^ ((1 : ℝ) / 2) := by
  have hrhs_nonneg : 0 ≤ ∏ v : V, (Real.bregmanWeight (G.degree v)) ^ ((1 : ℝ) / 2) :=
    Finset.prod_nonneg fun v _ ↦ Real.rpow_nonneg (Real.bregmanWeight_nonneg _) _
  have hrhs_sq : (∏ v : V, (Real.bregmanWeight (G.degree v)) ^ ((1 : ℝ) / 2)) ^ 2 =
      ∏ v : V, Real.bregmanWeight (G.degree v) := by
    rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.bregmanWeight_nonneg _)]; norm_num
  have hsq : (G.perfectMatchingCount : ℝ) ^ 2 ≤
      (∏ v : V, (Real.bregmanWeight (G.degree v)) ^ ((1 : ℝ) / 2)) ^ 2 :=
    hrhs_sq.symm ▸ G.perfectMatchingCount_sq_le_prod_bregmanWeight
  nlinarith [Nat.cast_nonneg (α := ℝ) G.perfectMatchingCount]

/-- **Logarithmic Kahn–Lovász Bound**: for every finite simple graph `G` with at least one perfect
matching (`0 < Φ(G)`) and any logarithm base `b > 1`,
`log_b Φ(G) ≤ (1 / 2) * ∑ v : V, log_b (d_G(v)!) / d_G(v)`. -/
theorem logb_perfectMatchingCount_le_half_sum_logb_factorial_div (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : ℝ} (hb : 1 < b) (hpos : 0 < G.perfectMatchingCount) :
    Real.logb b (G.perfectMatchingCount : ℝ) ≤
      (1 / 2 : ℝ) * ∑ v : V, Real.logb b ((G.degree v).factorial : ℝ) / (G.degree v : ℝ) := by
  have hsq_pos : (0 : ℝ) < (G.perfectMatchingCount : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hpos)
  have hsq_le := G.perfectMatchingCount_sq_le_prod_bregmanWeight
  have hprod_pos : 0 < ∏ v : V, Real.bregmanWeight (G.degree v) := hsq_pos.trans_le hsq_le
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by_contra fun hv ↦ by
    linarith [Finset.prod_eq_zero (f := fun w ↦ Real.bregmanWeight (G.degree w))
      (Finset.mem_univ v) (by simp [Nat.eq_zero_of_not_pos hv])]
  have hlog := Real.logb_le_logb_of_le hb hsq_pos hsq_le
  have hlhs : Real.logb b ((G.perfectMatchingCount : ℝ) ^ 2) =
      2 * Real.logb b (G.perfectMatchingCount : ℝ) := by
    rw [Real.logb, Real.log_pow, Nat.cast_ofNat, mul_div_assoc, ← Real.logb]
  have hrhs : Real.logb b (∏ v : V, Real.bregmanWeight (G.degree v)) =
      ∑ v : V, Real.logb b ((G.degree v).factorial : ℝ) / (G.degree v : ℝ) := by
    rw [Real.logb, Real.log_prod fun v _ ↦ (Real.bregmanWeight_pos (hdeg_pos v)).ne',
      div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [← div_eq_mul_inv, ← Real.logb, Real.logb_bregmanWeight_of_pos b (hdeg_pos v)]
  linarith

/-- **Unconditional Perfect-Matching Case (`ℓ = |V| / 2`) of the Upper Matching Conjecture**:
for every finite simple graph `G` and every degree `d : ℕ`,
`G.UpperMatchingConjectureAt d (Fintype.card V / 2)` holds unconditionally. -/
theorem upperMatchingConjectureAt_half_card (G : SimpleGraph V) (d : ℕ) :
    G.UpperMatchingConjectureAt d (Fintype.card V / 2) := by
  classical
  rw [upperMatchingConjectureAt_iff]; intro hreg hdvd
  by_cases hd0 : d = 0
  · subst hd0; simp [Nat.eq_zero_of_zero_dvd (by simpa using hdvd)]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    let t : ℕ := Fintype.card V / (2 * d)
    have hcard_eq : Fintype.card V = 2 * d * t := (Nat.mul_div_cancel' hdvd).symm
    have heven : Even (Fintype.card V) := ⟨d * t, by rw [hcard_eq]; ring⟩
    have hhalf_eq : Fintype.card V / 2 = d * t := by rw [hcard_eq, mul_assoc]; omega
    by_cases ht0 : t = 0
    · rw [ht0, Nat.mul_zero] at hhalf_eq; simp [hhalf_eq]
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hprod_eq :
          (∏ v : V, Real.bregmanWeight (G.degree v)) = ((d.factorial ^ t : ℕ) : ℝ) ^ 2 := by
        rw [Finset.prod_congr rfl fun v _ ↦ congrArg Real.bregmanWeight (hreg.degree_eq v),
          Finset.prod_const, Finset.card_univ, hcard_eq, Real.bregmanWeight_of_pos hd_pos,
          show 2 * d * t = d * (2 * t) by ring, pow_mul,
          ← Real.rpow_natCast ((d.factorial : ℝ) ^ (1 / (d : ℝ))) d,
          ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hd0), Real.rpow_one]
        push_cast; ring
      have hsq_nat : G.perfectMatchingCount ^ 2 ≤ (d.factorial ^ t) ^ 2 := by
        exact_mod_cast (hprod_eq ▸ G.perfectMatchingCount_sq_le_prod_bregmanWeight :
          (G.perfectMatchingCount : ℝ) ^ 2 ≤ ((d.factorial ^ t : ℕ) : ℝ) ^ 2)
      have hG_le : G.edgeMatchingCount (Fintype.card V / 2) ≤ d.factorial ^ t := by
        rw [← G.perfectMatchingCount_of_even heven]
        exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_nat
      have hdt_lt : d < d * t + 1 :=
        (mul_one d).symm.trans_le (Nat.mul_le_mul_left d ht_pos) |>.trans_lt (Nat.lt_succ_self _)
      have hmodel_ge : d.factorial ^ t ≤
          (disjointCompleteBipartite t d).edgeMatchingCount (d * t) := by
        rw [edgeMatchingCount_disjointCompleteBipartite]
        let c₀ : Fin t → Fin (d * t + 1) := fun _ ↦ ⟨d, hdt_lt⟩
        have hc₀_mem : c₀ ∈ Finset.univ.filter
            (fun c : Fin t → Fin (d * t + 1) ↦ ∑ i, (c i : ℕ) = d * t) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c₀, mul_comm]⟩
        calc d.factorial ^ t
            = ∏ i : Fin t, (completeBipartiteGraph (Fin d) (Fin d)).edgeMatchingCount (c₀ i) := by
              simp [c₀, edgeMatchingCount_completeBipartiteGraph]
          _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin t → Fin (d * t + 1) ↦ ∑ i, (c i : ℕ) = d * t),
                ∏ i : Fin t, (completeBipartiteGraph (Fin d) (Fin d)).edgeMatchingCount (c i) :=
              Finset.single_le_sum (f := fun c : Fin t → Fin (d * t + 1) ↦
                ∏ i : Fin t, (completeBipartiteGraph (Fin d) (Fin d)).edgeMatchingCount (c i))
                (fun _ _ ↦ Nat.zero_le _) hc₀_mem
      rw [hhalf_eq] at hG_le ⊢; exact hG_le.trans hmodel_ge

end KahnLovasz

/-! ### 4. Concrete Sharpness and Strictness Witnesses -/

section Witnesses

/-- **Equality witness on `C_3` at `ℓ = 1`**: `m_1(C_3)^2 = 9 = m_2(C_3.bipartiteDoubleCover)`. -/
theorem edgeMatchingCount_sq_eq_bipartiteDoubleCover_cycleGraph_three :
    (cycleGraph 3).edgeMatchingCount 1 ^ 2 =
      (cycleGraph 3).bipartiteDoubleCover.edgeMatchingCount 2 := by
  have hreg_C3 : (cycleGraph 3).IsRegularOfDegree 2 := fun v ↦
    cycleGraph_degree_three_le (n := 0) (v := v)
  have hm1 : (cycleGraph 3).edgeMatchingCount 1 = 3 := by
    have h := (cycleGraph 3).two_mul_edgeMatchingCount_one
    simp only [hreg_C3.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h; omega
  have hm2_dc : (cycleGraph 3).bipartiteDoubleCover.edgeMatchingCount 2 = 9 := by
    have h2 := (cycleGraph 3).bipartiteDoubleCover.edgeMatchingCount_two
    have hreg_dc := ((cycleGraph 3).isRegularOfDegree_bipartiteDoubleCover_iff).mpr hreg_C3
    have hedges_dc : #(cycleGraph 3).bipartiteDoubleCover.edgeFinset = 6 := by
      have hs := (cycleGraph 3).bipartiteDoubleCover.sum_degrees_eq_twice_card_edges
      simp only [hreg_dc.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, smul_eq_mul] at hs; omega
    have hsum_deg : ∑ x : Fin 3 ⊕ Fin 3,
        ((cycleGraph 3).bipartiteDoubleCover.degree x).choose 2 = 6 := by
      rw [Finset.sum_congr rfl fun x _ ↦ by rw [hreg_dc.degree_eq x]]; decide
    rw [hedges_dc, hsum_deg] at h2
    change (cycleGraph 3).bipartiteDoubleCover.edgeMatchingCount 2 + 6 = 15 at h2; omega
  rw [hm1, hm2_dc]; decide

/-- **Strict inequality witness for perfect matchings on `C_3`**: `C_3` has `Φ(C_3) = 0` (odd
vertex count), whereas `C_3.bipartiteDoubleCover` has `0 < Φ(C_3.bipartiteDoubleCover)`. -/
theorem perfectMatchingCount_sq_lt_bipartiteDoubleCover_cycleGraph_three :
    (cycleGraph 3).perfectMatchingCount ^ 2 <
      (cycleGraph 3).bipartiteDoubleCover.perfectMatchingCount := by
  rw [(cycleGraph 3).perfectMatchingCount_of_odd (by decide : Odd (Fintype.card (Fin 3))),
    zero_pow (by decide : 2 ≠ 0),
    (cycleGraph 3).bipartiteDoubleCover.perfectMatchingCount_of_even (by decide),
    show Fintype.card (Fin 3 ⊕ Fin 3) / 2 = 3 by decide, edgeMatchingCount_eq_card_edgeMatchings]
  refine Finset.card_pos.mpr ⟨{s(.inl 0, .inr 1), s(.inl 1, .inr 2), s(.inl 2, .inr 0)},
    mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
      ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, by decide⟩)⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · change (cycleGraph 3).Adj 0 1; decide
    · rcases Finset.mem_insert.mp he with rfl | he
      · change (cycleGraph 3).Adj 1 2; decide
      · rw [Finset.mem_singleton.mp he]; change (cycleGraph 3).Adj 2 0; decide
  · revert e₁ e₂; decide

/-- **Strict inequality witness for the Kahn–Lovász bound on `K_4`**: `K_4` has `Φ(K_4) = 3`,
strictly smaller than `∏ v : Fin 4, (3!)^{1/6} = 6^{2/3}`. -/
theorem perfectMatchingCount_top_fin_four_lt_prod_sqrt_bregmanWeight :
    ((⊤ : SimpleGraph (Fin 4)).perfectMatchingCount : ℝ) <
      ∏ v : Fin 4, (Real.bregmanWeight ((⊤ : SimpleGraph (Fin 4)).degree v)) ^ ((1 : ℝ) / 2) := by
  have hpm : (⊤ : SimpleGraph (Fin 4)).perfectMatchingCount = 3 := by
    rw [(⊤ : SimpleGraph (Fin 4)).perfectMatchingCount_of_even (by decide),
      show Fintype.card (Fin 4) / 2 = 2 by decide, edgeMatchingCount_two_top_fin_four]
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun _ ↦ by
    simp [complete_graph_degree]
  have hrhs_eq :
      (∏ v : Fin 4, (Real.bregmanWeight ((⊤ : SimpleGraph (Fin 4)).degree v)) ^ ((1 : ℝ) / 2)) =
        (6 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [Finset.prod_congr rfl fun v _ ↦ by rw [hdeg v], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.bregmanWeight_of_pos (by decide : 0 < 3),
      show (Nat.factorial 3 : ℝ) = 6 by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  rw [hpm, Nat.cast_ofNat, hrhs_eq]
  have hpow : (3 : ℝ) ^ (3 : ℕ) < ((6 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast ((6 : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  by_contra hnot
  linarith [pow_le_pow_left₀ (by positivity) (le_of_not_gt hnot) 3]

end Witnesses

end SimpleGraph
