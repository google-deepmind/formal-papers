module

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Toughness.CyclePrefixCut
public import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos

import PaperLib.Combinatorics.SimpleGraph.DiracPath
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
import TauCeti.Combinatorics.SimpleGraph.NeighborChoice

/-!
# Minimum-Component Attachment Analysis for Tough Graphs

This module proves the `1 ≤ t` regime of the Bauer–Broersma–van den Heuvel–Veldman minimum-degree
Hamiltonicity theorem unconditionally under standard Lean axioms. Given a non-Hamiltonian `t`-tough
graph (`1 ≤ t`) on `n ≥ 3` vertices with `n < (t + 1) * (G.minDegree + 1)`, we choose a longest
cycle `c` and a connected component `K` of `G - V(c)` of minimum cardinality, and analyze the
block-cut structure of `G[V(K)]` together with the attachment set `X = c.cycleAttachSet (V(K))`:

1. **Unified prefix-family contradiction**
   (`SimpleGraph.false_of_isMinCompLongestCycle_of_goodPartition`): any decomposition of a subset
   of `X` into shared attachments `X_sh` and pairwise disjoint nonempty attachment blocks `A i`
   satisfying the external-path lower bound `δ + 1 - q' ≤ Q.length + 1` (where
   `q' = |X_sh| + |ι| ∈ [2t, δ - 1]`) contradicts `n < (t + 1) * (δ + 1)` via
   `SimpleGraph.card_ge_of_isTough_of_prefixFamily`.
2. **Cut-vertex-free minimum components**: when `|V(K)| = 2`, every attachment joins both vertices
   of `K`; when `|V(K)| ≥ 3` and `G[V(K)]` is `2`-vertex-connected, Dirac's exceptional-vertex
   `(u, v)`-path theorem (`SimpleGraph.IsVertexConnected.exists_isPath_length_ge_of_exceptional`)
   yields the required external paths across private attachments.
3. **End-block decomposition**: when `G[V(K)]` has a cut-vertex, an end-block `B` of `G[V(K)]`
   either has size `2` (contradicting `SimpleGraph.card_ge_of_isTough_of_twoStepSubfamily`) or
   has size `≥ 3` (where `G[B]` is `2`-vertex-connected and the partition of `X` into
   multi-neighbor, private, and exterior attachments again feeds the unified prefix-family
   contradiction).

## Main declarations

* `SimpleGraph.false_of_isMinCompLongestCycle_of_goodPartition`: unified prefix-family
  contradiction from a shared attachment set and pairwise disjoint attachment blocks.
* `SimpleGraph.isHamiltonian_of_one_le_isTough_of_div_sub_one_lt_minDegree`: every `t`-tough
  graph (`1 ≤ t`) on `3 ≤ Fintype.card V` vertices with
  `(Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)` is Hamiltonian.

## References

* Lingjuan Shi, Songling Shan, *A note on hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free
  graphs*, arXiv:2202.06192 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset Function

namespace SimpleGraph

section GoodPartitionContradiction

private theorem bbhv_algebraic_contradiction {t : ℝ} {n δ q' p h : ℕ}
    (hn_lt : (n : ℝ) < (t + 1) * ((δ : ℝ) + 1)) (hq'_ge : 2 * t ≤ (q' : ℝ)) (hq'_le : q' ≤ δ)
    (hp_def : p = δ + 1 - q') (hph : p ≤ h)
    (hbound : t * ((q' : ℝ) + 1) + (h : ℝ) + (q' : ℝ) * ((((p + 2) / 2 : ℕ) : ℝ)) ≤ (n : ℝ)) :
    False := by
  have hp_r : (p : ℝ) = (δ : ℝ) + 1 - (q' : ℝ) := by
    have hr : ((p + q' : ℕ) : ℝ) = ((δ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + q' = δ + 1)
    push_cast at hr; linarith
  have hph_r : (p : ℝ) ≤ (h : ℝ) := by exact_mod_cast hph
  have hhalf : (p : ℝ) + 1 ≤ 2 * ((((p + 2) / 2 : ℕ) : ℝ)) := by
    have hr : ((p + 1 : ℕ) : ℝ) ≤ ((2 * ((p + 2) / 2) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p + 1 ≤ 2 * ((p + 2) / 2))
    push_cast at hr; linarith
  have hq'_r : (q' : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hq'_le
  have hprod : 0 ≤ ((δ : ℝ) - (q' : ℝ)) * ((q' : ℝ) - 2 * t) :=
    mul_nonneg (by linarith) (by linarith)
  have hmul : (q' : ℝ) * ((p : ℝ) + 1) ≤ (q' : ℝ) * (2 * ((((p + 2) / 2 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_left hhalf (by positivity)
  have hid : 2 * t * ((q' : ℝ) + 1) + 2 * (p : ℝ) + (q' : ℝ) * ((p : ℝ) + 1) =
      2 * (t + 1) * ((δ : ℝ) + 1) + ((δ : ℝ) - (q' : ℝ)) * ((q' : ℝ) - 2 * t) := by
    rw [hp_r]; ring
  linarith

private theorem card_toFinset_eq_ncard {V : Type*} (S : Set V) [Fintype ↑S] :
    S.toFinset.card = S.ncard := by simp

private theorem ncard_eq_add_sum_add_of_partition {V : Type*} [Finite V]
    {X X_m X_o R : Set V} {X_v : V → Set V} [Fintype ↑R]
    (hXm : X_m ⊆ X) (hXv : ∀ v ∈ R, X_v v ⊆ X) (hXo : X_o ⊆ X)
    (hmo : Disjoint X_m X_o) (hmv : ∀ v ∈ R, Disjoint X_m (X_v v))
    (hvo : ∀ v ∈ R, Disjoint (X_v v) X_o) (hR : Set.PairwiseDisjoint R X_v)
    (hpart : ∀ x ∈ X, x ∈ X_m ∨ (∃ v ∈ R, x ∈ X_v v) ∨ x ∈ X_o) :
    X.ncard = X_m.ncard + (∑ v ∈ R.toFinset, (X_v v).ncard) + X_o.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U_R : Finset V := R.toFinset.biUnion fun v ↦ (X_v v).toFinset
  have hUR : U_R.card = ∑ v ∈ R.toFinset, (X_v v).ncard := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ ↦ card_toFinset_eq_ncard _
    · exact fun v₁ hv₁ v₂ hv₂ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        Set.disjoint_left.mp (hR (Set.mem_toFinset.mp hv₁) (Set.mem_toFinset.mp hv₂) hne)
          (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂)
  have hdm : Disjoint X_m.toFinset U_R := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx₂
    exact Set.disjoint_left.mp (hmv v (Set.mem_toFinset.mp hv))
      (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hxv)
  have hdo : Disjoint (X_m.toFinset ∪ U_R) X_o.toFinset :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rcases Finset.mem_union.mp hx₁ with hx | hx
      · exact Set.disjoint_left.mp hmo (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hx₂)
      · obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
        exact Set.disjoint_left.mp (hvo v (Set.mem_toFinset.mp hv))
          (Set.mem_toFinset.mp hxv) (Set.mem_toFinset.mp hx₂)
  have heq : X.toFinset = (X_m.toFinset ∪ U_R) ∪ X_o.toFinset := by
    ext x; simp only [Set.mem_toFinset, Finset.mem_union, Finset.mem_biUnion, U_R]
    exact ⟨fun hx ↦ (hpart x hx).elim (Or.inl ∘ Or.inl) (fun h ↦ h.elim (Or.inl ∘ Or.inr) Or.inr),
      by rintro ((h | ⟨v, hv, hxv⟩) | h); exacts [hXm h, hXv v hv hxv, hXo h]⟩
  have hc := congrArg Finset.card heq
  rw [Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdm, hUR,
    card_toFinset_eq_ncard, card_toFinset_eq_ncard, card_toFinset_eq_ncard] at hc
  exact hc

private theorem minDegree_le_ncard_neighborSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.minDegree ≤ (G.neighborSet v).ncard := by
  have := G.minDegree_le_degree v
  rwa [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset] at this

private theorem walk_hits_boundary {V : Type*} {G : SimpleGraph V} {A S : Set V}
    (hbdry : ∀ u ∈ A, ∀ v : V, G.Adj u v → v ∈ A ∪ S)
    {a b : V} (ha : a ∈ A) (hb : b ∉ A) (p : G.Walk a b) : ∃ z ∈ p.support, z ∈ S := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v _ hadj q ih =>
    rcases hbdry u ha v hadj with hvA | hvS
    · obtain ⟨z, hz, hzS⟩ := ih hvA hb; exact ⟨z, List.mem_cons_of_mem _ hz, hzS⟩
    · exact ⟨v, List.mem_cons_of_mem _ q.start_mem_support, hvS⟩

private theorem mem_of_mem_support_map_induce {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : ↑U} {p : (G.induce U).Walk a b} {z : V}
    (hz : z ∈ (p.map (Embedding.induce (G := G) U).toHom).support) : z ∈ U := by
  rw [Walk.support_map, List.mem_map] at hz; obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz; exact hz'

private theorem ceil_two_mul_le_ncard_of_boundary {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℝ} (hconn : G.IsVertexConnected ⌈2 * t⌉₊)
    {A S : Set V} {a b : V} (haA : a ∈ A) (haS : a ∉ S) (hbA : b ∉ A) (hbS : b ∉ S)
    (hbdry : ∀ u ∈ A, ∀ v : V, G.Adj u v → v ∈ A ∪ S) : ⌈2 * t⌉₊ ≤ S.ncard := by
  by_contra hlt
  have hs : S.encard < ⌈2 * t⌉₊ := by rw [← Set.coe_ncard_eq_encard]; exact_mod_cast not_le.mp hlt
  obtain ⟨p⟩ := (isVertexConnected_iff.mp hconn).2 hs ⟨a, haS⟩ ⟨b, hbS⟩
  obtain ⟨z, hz, hzS⟩ :=
    walk_hits_boundary hbdry haA hbA (p.map (Embedding.induce (G := G) Sᶜ).toHom)
  exact mem_of_mem_support_map_induce hz hzS

private theorem adj_mem_componentVerts_union_cycleAttachSet {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    {v w : V} (hv : v ∈ c.componentVerts K) (hadj : G.Adj v w) :
    w ∈ c.componentVerts K ∪ c.cycleAttachSet (c.componentVerts K) := by
  by_cases hw : w ∈ c.support
  · exact Or.inr (Walk.mem_cycleAttachSet_iff.mpr ⟨hw, v, hv, hadj.symm⟩)
  · left; rw [Walk.mem_componentVerts_iff] at hv ⊢
    exact ⟨hw, (ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (G.induce {x | x ∈ c.support}ᶜ).Adj ⟨w, hw⟩ ⟨v, hv.1⟩ from hadj.symm)).trans hv.2⟩

private theorem isPath_map_induce {V : Type*} {G : SimpleGraph V} {U : Set V}
    {w₁ w₂ : V} {hw₁ : w₁ ∈ U} {hw₂ : w₂ ∈ U}
    {Q : (G.induce U).Walk ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩} (hQ : Q.IsPath) :
    ∃ Q' : G.Walk w₁ w₂, Q'.IsPath ∧ (∀ z ∈ Q'.support, z ∈ U) ∧ Q'.length = Q.length :=
  ⟨Q.map (Embedding.induce (G := G) U).toHom, hQ.map Subtype.val_injective,
    fun _ hz ↦ mem_of_mem_support_map_induce hz, Walk.length_map _ _⟩

private theorem exists_isPath_in_induce_of_preconnected {V : Type*} {G : SimpleGraph V}
    {U : Set V} (hpre : (G.induce U).Preconnected)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) (hne : w₁ ≠ w₂) :
    ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ U) ∧ 1 ≤ Q.length := by
  classical
  obtain ⟨p⟩ := hpre ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  obtain ⟨Q, hQ, hQU, _⟩ := isPath_map_induce p.toPath.property
  exact ⟨Q, hQ, hQU, by cases Q with | nil => exact absurd rfl hne | cons _ _ => simp⟩

private theorem exists_isPath_ge_with_exceptional_set {V : Type*} [Finite V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Set V} [Fintype ↑U]
    (hU : (G.induce U).IsVertexConnected 2)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) (hw12 : w₁ ≠ w₂)
    {E_set : Set V} (hcard_lt : E_set.ncard + 2 < U.ncard)
    {D : ℕ} (hdeg : ∀ (z : V) (hz : z ∈ U), z ≠ w₁ → z ≠ w₂ → z ∉ E_set →
      D ≤ (G.induce U).degree ⟨z, hz⟩) :
    ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ U) ∧
      D - (E_set.ncard - 1) ≤ Q.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let E : Finset ↑U := univ.filter fun z : ↑U ↦ z.val ∈ E_set ∧ z.val ≠ w₁ ∧ z.val ≠ w₂
  have hE_le : E.card ≤ E_set.ncard := by
    have hle := Finset.card_le_card (show E.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      E_set.toFinset from fun z hz ↦ by
        obtain ⟨⟨_, _⟩, hzE, rfl⟩ := Finset.mem_map.mp hz
        exact Set.mem_toFinset.mpr (Finset.mem_filter.mp hzE).2.1)
    rwa [Finset.card_map, card_toFinset_eq_ncard] at hle
  have hcard_U : Fintype.card ↑U = U.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hne_z : ∃ z : ↑U, z ≠ ⟨w₁, hw₁⟩ ∧ z ≠ ⟨w₂, hw₂⟩ ∧ z ∉ E := by
    have h1 := Finset.card_insert_le ⟨w₁, hw₁⟩ (insert ⟨w₂, hw₂⟩ E)
    have h2 := Finset.card_insert_le ⟨w₂, hw₂⟩ E
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (insert ⟨w₁, hw₁⟩ (insert ⟨w₂, hw₂⟩ E)).card < Fintype.card ↑U by omega)
    simp only [Finset.mem_insert, not_or] at hz; exact ⟨z, hz.1, hz.2.1, hz.2.2⟩
  obtain ⟨Q', hQ', hQ'len⟩ := hU.exists_isPath_length_ge_of_exceptional
    (u := ⟨w₁, hw₁⟩) (v := ⟨w₂, hw₂⟩) (by simp [hw12]) (by simp [E]) (by simp [E]) hne_z (D := D)
    fun z hz1 hz2 hzE ↦ hdeg z.val z.property (fun h ↦ hz1 (Subtype.ext h)) (fun h ↦ hz2
        (Subtype.ext h))
      fun hzS ↦ hzE (Finset.mem_filter.mpr
        ⟨mem_univ z, hzS, fun h ↦ hz1 (Subtype.ext h), fun h ↦ hz2 (Subtype.ext h)⟩)
  obtain ⟨Q, hQ, hQU, hlen_eq⟩ := isPath_map_induce hQ'
  exact ⟨Q, hQ, hQU, by omega⟩

private theorem exists_isCycle_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn2 : G.IsVertexConnected 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
  have hcard : 2 < Nat.card V := by have := hconn2.add_one_le_natCard (n := 2); omega
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨P, hinj, hpath, hdisj⟩ :=
    (isVertexConnected_iff_forall_exists_paths hcard).mp hconn2 u v huv
  exact ⟨u, (P 0).append (P 1).reverse, (hdisj (by decide : (0 : Fin 2) ≠ 1)).isCycle_append_reverse
    (hpath 0) (hpath 1) (fun h ↦ absurd (hinj h) (by decide))⟩

private theorem mod_add_sub_cancel {a j L : ℕ} (ha : a < L) (hj1 : 1 ≤ j) (hjL : j < L) :
    ((a + j) % L + L - a) % L = j := by
  by_cases h : a + j < L
  · rw [Nat.mod_eq_of_lt h, show a + j + L - a = j + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
  · have hmod : (a + j) % L = a + j - L := by
      conv_lhs => rw [show a + j = (a + j - L) + L by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show a + j - L + L - a = j by omega, Nat.mod_eq_of_lt hjL]

private theorem gap_of_next_notMem {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {H X : Set V} (hdisj : Disjoint H {x | x ∈ c.support})
    {a d p : ℕ} (ha : a < c.length) (hd1 : 1 ≤ d) (hdL : d < c.length)
    (hfree : ∀ j : ℕ, 1 ≤ j → j < d → c.getVert ((a + j) % c.length) ∉ X)
    {w₁ w₂ : V} (hw₁ : G.Adj (c.getVert a) w₁) (hw₂ : G.Adj (c.getVert ((a + d) % c.length)) w₂)
    {Q : G.Walk w₁ w₂} (hQ : Q.IsPath) (hQH : ∀ z ∈ Q.support, z ∈ H) (hpQ : p ≤ Q.length + 1) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p → c.getVert ((a + j) % c.length) ∉ X := by
  have hb_lt : (a + d) % c.length < c.length := Nat.mod_lt _ (by omega)
  have hmod : ((a + d) % c.length + c.length - a) % c.length = d := mod_add_sub_cancel ha hd1 hdL
  have hab : a ≠ (a + d) % c.length := fun heq ↦ by
    rw [← heq, show a + c.length - a = c.length by omega, Nat.mod_self] at hmod; omega
  have hle := hc.length_ge_of_extPath hmax hdisj ha hb_lt hab hw₁ hw₂ hQ hQH
  rw [hmod] at hle; exact fun j hj1 hjp ↦ hfree j hj1 (by omega)

private theorem gap_of_forall_ne_extPath {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hmax : ∀ (v : V) (c' : G.Walk v v), c'.IsCycle → c'.length ≤ c.length)
    {H X : Set V} (hdisj : Disjoint H {x | x ∈ c.support}) (hX_sub : X ⊆ {x | x ∈ c.support})
    (hX2 : 2 ≤ X.ncard) {x : V} (hxX : x ∈ X) {p : ℕ}
    (hpair : ∀ y ∈ X, y ≠ x → ∃ w₁ ∈ H, ∃ w₂ ∈ H, G.Adj x w₁ ∧ G.Adj y w₂ ∧
      ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1)
    {a : ℕ} (ha : a < c.length) (hax : c.getVert a = x) :
    ∀ j : ℕ, 1 ≤ j → j ≤ p → c.getVert ((a + j) % c.length) ∉ X := by
  have hp_lt_L : p < c.length := by
    have hne : (X \ {x}).Nonempty := by
      rw [← Set.ncard_pos]; have := Set.ncard_sdiff_singleton_add_one hxX (Set.toFinite X); omega
    obtain ⟨y₀, hy₀X, hy₀ne⟩ := hne
    obtain ⟨b₀, hb₀, hb₀y⟩ := hc.exists_getVert_eq (hX_sub hy₀X)
    have hab₀ : a ≠ b₀ := fun heq ↦ hy₀ne (by simp [← hb₀y, ← heq, hax])
    obtain ⟨w₁, _, w₂, _, hw₁, hw₂, Q, hQ, hQH, hpQ⟩ := hpair y₀ hy₀X hy₀ne
    rw [← hax] at hw₁; rw [← hb₀y] at hw₂
    have hle := hc.length_ge_of_extPath hmax hdisj ha hb₀ hab₀ hw₁ hw₂ hQ hQH
    have hlt : (b₀ + c.length - a) % c.length < c.length :=
      Nat.mod_lt _ (by have := hc.three_le_length; omega)
    omega
  intro j hj1 hjp hmemX
  have hb_lt : (a + j) % c.length < c.length := Nat.mod_lt _ (by omega)
  have hmod : ((a + j) % c.length + c.length - a) % c.length = j :=
    mod_add_sub_cancel ha hj1 (by omega)
  have hab : a ≠ (a + j) % c.length := fun heq ↦ by
    rw [← heq, show a + c.length - a = c.length by omega, Nat.mod_self] at hmod; omega
  have hne_xy : c.getVert ((a + j) % c.length) ≠ x := fun heq ↦
    hab (hc.getVert_injOn' ha hb_lt (hax.trans heq.symm))
  obtain ⟨w₁, _, w₂, _, hw₁, hw₂, Q, hQ, hQH, hpQ⟩ := hpair _ hmemX hne_xy
  rw [← hax] at hw₁
  have hle := hc.length_ge_of_extPath hmax hdisj ha hb_lt hab hw₁ hw₂ hQ hQH
  rw [hmod] at hle; omega

/-- **Unified prefix-family contradiction**: given a minimum-cardinality component `K` off a
longest cycle `c` in a `t`-tough graph (`1 ≤ t`) with `|V| < (t + 1) * (G.minDegree + 1)`, there
cannot exist a shared attachment subset `X_sh` and pairwise disjoint nonempty attachment blocks
`A i` (`i : ι`) inside `c.cycleAttachSet (c.componentVerts K)` whose total count
`q' = |X_sh| + |ι|` lies in `[2t, δ - 1]` with `δ + 1 - q' ≤ |V(K)|` and external paths of length
at least `δ - q'` between every cross-block or shared pair of attachments. -/
theorem false_of_isMinCompLongestCycle_of_goodPartition {V ι : Type*} [Fintype V] [Fintype ι]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K) {X_sh : Set V} {A : ι → Set V}
    (hXsh_sub : X_sh ⊆ c.cycleAttachSet (c.componentVerts K))
    (hA_sub : ∀ i, A i ⊆ c.cycleAttachSet (c.componentVerts K))
    (hA_ne : ∀ i, (A i).Nonempty)
    (hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hsh_disj : ∀ i, Disjoint X_sh (A i))
    (hq'_ge : 2 * t ≤ ((X_sh.ncard + Fintype.card ι : ℕ) : ℝ))
    (hq'_le : X_sh.ncard + Fintype.card ι ≤ G.minDegree - 1)
    (hph : G.minDegree + 1 - (X_sh.ncard + Fintype.card ι) ≤ (c.componentVerts K).ncard)
    (hpair_sh : ∀ x₁ ∈ X_sh, ∀ x₂ ∈ c.cycleAttachSet (c.componentVerts K), x₁ ≠ x₂ →
      ∃ w₁ ∈ c.componentVerts K, ∃ w₂ ∈ c.componentVerts K, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
        ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ c.componentVerts K) ∧
          G.minDegree + 1 - (X_sh.ncard + Fintype.card ι) ≤ Q.length + 1)
    (hpair_A : ∀ i, ∀ x₁ ∈ A i, ∀ x₂ ∈ c.cycleAttachSet (c.componentVerts K) \ A i,
      ∃ w₁ ∈ c.componentVerts K, ∃ w₂ ∈ c.componentVerts K, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
        ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ c.componentVerts K) ∧
          G.minDegree + 1 - (X_sh.ncard + Fintype.card ι) ≤ Q.length + 1) : False := by
  classical
  let H := c.componentVerts K; let X := c.cycleAttachSet H
  let q' := X_sh.ncard + Fintype.card ι; let p := G.minDegree + 1 - q'
  obtain ⟨hc, hmax, _⟩ := isMinCompLongestCycle_iff.mp hmin
  have hdisj : Disjoint H {x | x ∈ c.support} := c.disjoint_componentVerts_support K
  have hq'_ge2 : 2 ≤ q' := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (q' : ℝ))
  have hXdiff : ∀ i : ι, (X \ A i).Nonempty := fun i ↦ by
    by_cases hsh : X_sh.Nonempty
    · obtain ⟨x, hx⟩ := hsh
      exact ⟨x, hXsh_sub hx, fun hxa ↦ Set.disjoint_left.mp (hsh_disj i) hx hxa⟩
    · have : X_sh.ncard = 0 := by rw [Set.not_nonempty_iff_eq_empty.mp hsh, Set.ncard_empty]
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({i} : Finset ι).card < Fintype.card ι by simp; omega)
      obtain ⟨x, hx⟩ := hA_ne j
      exact ⟨x, hA_sub j hx, fun hxa ↦ Set.disjoint_left.mp (hA_disj (by simpa using hj)) hx hxa⟩
  choose ai hai_lt hai_mem di hdi1 hdiL hdi_mem hdi_free using fun i : ι ↦
    hc.exists_next_notMem_of_ssubset (c.cycleAttachSet_subset_support H) (hA_sub i)
      (hA_ne i) (hXdiff i)
  let yi : ι → V := fun i ↦ c.getVert (ai i)
  have hyi_inj : Function.Injective yi := fun i j heq ↦ by
    change c.getVert (ai i) = c.getVert (ai j) at heq
    by_contra hne; exact Set.disjoint_left.mp (hA_disj hne) (hai_mem i) (heq ▸ hai_mem j)
  let Y_I : Finset V := univ.image yi
  have hdisj_sh_YI : Disjoint X_sh.toFinset Y_I := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₂
    exact Set.disjoint_left.mp (hsh_disj i) (Set.mem_toFinset.mp hx₁) (hai_mem i)
  let X' : Finset V := X_sh.toFinset ∪ Y_I
  have hX'_card : X'.card = q' := by
    rw [Finset.card_union_of_disjoint hdisj_sh_YI, card_toFinset_eq_ncard,
      Finset.card_image_of_injective _ hyi_inj, Finset.card_univ]
  have hX'_sub : (X' : Set V) ⊆ X := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hXsh_sub (Set.mem_toFinset.mp hx)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hA_sub i (hai_mem i)
  have hX2 : 2 ≤ X.ncard := by
    have : X'.card ≤ X.ncard := by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hX'_sub
    omega
  have hgap : ∀ x ∈ X', ∀ a < c.length, c.getVert a = x →
      ∀ j : ℕ, 1 ≤ j → j ≤ p → c.getVert ((a + j) % c.length) ∉ X := fun x hx a ha hax ↦ by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact gap_of_forall_ne_extPath hc hmax hdisj (c.cycleAttachSet_subset_support H) hX2
        (hXsh_sub (Set.mem_toFinset.mp hx))
        (fun y hy hyx ↦ hpair_sh x (Set.mem_toFinset.mp hx) y hy hyx.symm) ha hax
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have ha_eq : a = ai i := hc.getVert_injOn' ha (hai_lt i) hax
      subst ha_eq
      obtain ⟨_, _, _, _, hw₁, hw₂, Q, hQ, hQH, hQp⟩ := hpair_A i _ (hai_mem i) _ (hdi_mem i)
      exact gap_of_next_notMem hc hmax hdisj (hai_lt i) (hdi1 i) (hdiL i) (hdi_free i)
        hw₁ hw₂ hQ hQH hQp
  have hpath : ∀ x₁ ∈ X', ∀ x₂ ∈ X', x₁ ≠ x₂ →
      ∃ w₁ ∈ H, ∃ w₂ ∈ H, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
        ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
    intro x₁ hx₁ x₂ hx₂ hne
    rcases Finset.mem_union.mp hx₁ with hx₁ | hx₁
    · exact hpair_sh x₁ (Set.mem_toFinset.mp hx₁) x₂ (hX'_sub hx₂) hne
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx₁
      have hx₂_not : x₂ ∉ A i := fun hx₂a ↦ by
        rcases Finset.mem_union.mp hx₂ with hx₂ | hx₂
        · exact Set.disjoint_left.mp (hsh_disj i) (Set.mem_toFinset.mp hx₂) hx₂a
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx₂
          exact hne (congrArg yi (by_contra fun hne_ij ↦
            Set.disjoint_left.mp (hA_disj hne_ij) hx₂a (hai_mem j)))
      exact hpair_A i _ (hai_mem i) x₂ ⟨hX'_sub hx₂, hx₂_not⟩
  have hbound := card_ge_of_isTough_of_prefixFamily (by linarith) htough hmin hX'_sub
    (Finset.card_pos.mp (by omega)) (by omega) hph hgap hpath
  rw [hX'_card] at hbound
  exact bbhv_algebraic_contradiction hn_lt hq'_ge (by omega) rfl hph hbound

end GoodPartitionContradiction

section CaseAnalysis

/-- Subcase A1 of Bauer–Broersma–van den Heuvel–Veldman: `|V(K)| = 2`. -/
private theorem bbhv_case_noCut_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hq_ge : 2 * t ≤ ((c.cycleAttachSet (c.componentVerts K)).ncard : ℝ))
    (hq_le : (c.cycleAttachSet (c.componentVerts K)).ncard ≤ G.minDegree - 1)
    (hh2 : (c.componentVerts K).ncard = 2) : False := by
  classical
  set H := c.componentVerts K; set X := c.cycleAttachSet H
  have hq_le' : X.ncard ≤ G.minDegree - 1 := hq_le
  have hq2 : 2 ≤ X.ncard := by
    have : (2 : ℝ) ≤ (X.ncard : ℝ) := by linarith
    exact_mod_cast this
  have hdisjHX : Disjoint H X :=
    (c.disjoint_componentVerts_support K).mono_right (c.cycleAttachSet_subset_support H)
  obtain ⟨u₁, u₂, hu12, hH_eq⟩ := Set.ncard_eq_two.mp hh2
  have hu₁H : u₁ ∈ H := by rw [hH_eq]; simp
  have hu₂H : u₂ ∈ H := by rw [hH_eq]; simp
  have hadj_all : ∀ i j : V, i ∈ H → j ∈ H → i ≠ j →
      G.Adj i j ∧ (∀ x ∈ X, G.Adj x i) ∧ X.ncard = G.minDegree - 1 := fun i j hiH hjH hij ↦ by
    have hsub : G.neighborSet i ⊆ insert j X := fun z hz ↦ by
      rcases adj_mem_componentVerts_union_cycleAttachSet hiH hz with hzH | hzX
      · change z ∈ H at hzH; rw [hH_eq] at hiH hjH hzH
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hiH hjH hzH
        have hzi : z ≠ i := hz.ne'
        exact Or.inl (by rcases hiH with rfl | rfl <;> rcases hjH with rfl | rfl <;>
          rcases hzH with rfl | rfl <;> first | rfl | exact absurd rfl hij | exact absurd rfl hzi)
      · exact Or.inr hzX
    have hcard_ins : (insert j X).ncard = X.ncard + 1 :=
      Set.ncard_insert_of_notMem (Set.disjoint_left.mp hdisjHX hjH)
    have hdeg_le := minDegree_le_ncard_neighborSet G i
    have hcard_le := Set.ncard_le_ncard hsub
    have hset_eq : G.neighborSet i = insert j X := Set.eq_of_subset_of_ncard_le hsub (by omega)
    refine ⟨by rw [← mem_neighborSet, hset_eq]; exact Or.inl rfl,
      fun x hxX ↦ (show x ∈ G.neighborSet i by rw [hset_eq]; exact Or.inr hxX).symm, by omega⟩
  obtain ⟨hadj12, hall1, hq_eq⟩ := hadj_all u₁ u₂ hu₁H hu₂H hu12
  obtain ⟨_, hall2, _⟩ := hadj_all u₂ u₁ hu₂H hu₁H hu12.symm
  refine false_of_isMinCompLongestCycle_of_goodPartition (ι := Empty) ht1 htough hn_lt hmin
    (X_sh := X) (A := Empty.elim) subset_rfl (fun i ↦ i.elim) (fun i ↦ i.elim)
    (fun i ↦ i.elim) (fun i ↦ i.elim) (by simpa using hq_ge) (by simpa using hq_le')
    (by
      simp only [Fintype.card_eq_zero, add_zero]
      change G.minDegree + 1 - X.ncard ≤ H.ncard
      omega)
    (fun x₁ hx₁ x₂ hx₂ _ ↦ ⟨u₁, hu₁H, u₂, hu₂H, hall1 x₁ hx₁, hall2 x₂ hx₂,
      Walk.cons hadj12 Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hu12]),
      fun z hz ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl <;> assumption,
      by simp only [Fintype.card_eq_zero, add_zero, Walk.length_cons, Walk.length_nil]; omega⟩)
    (fun i ↦ i.elim)

/-- Subcase A2 of Bauer–Broersma–van den Heuvel–Veldman: `3 ≤ |V(K)|` and `G[V(K)]` has no
cut-vertex (so `G[V(K)]` is `2`-vertex-connected). -/
private theorem bbhv_case_noCut_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hconn : G.IsVertexConnected ⌈2 * t⌉₊)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hq_le : (c.cycleAttachSet (c.componentVerts K)).ncard ≤ G.minDegree - 1)
    (hh3 : 3 ≤ (c.componentVerts K).ncard)
    (hnoCut : ∀ v : ↑(c.componentVerts K), ¬ (G.induce (c.componentVerts K)).IsCutVertex v) :
    False := by
  classical
  set H := c.componentVerts K
  set X := c.cycleAttachSet H
  set δ := G.minDegree
  obtain ⟨hc, hmax, _⟩ := isMinCompLongestCycle_iff.mp hmin
  have hdisj : Disjoint H {x | x ∈ c.support} := c.disjoint_componentVerts_support K
  have hdisjHX : Disjoint H X := hdisj.mono_right (c.cycleAttachSet_subset_support H)
  have : Nonempty ↑H := (c.nonempty_componentVerts K).to_subtype
  have hH_conn : (G.induce H).Connected := ⟨c.preconnected_induce_componentVerts K⟩
  have hH_vc2 : (G.induce H).IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff]
    refine ⟨?_, hH_conn, hnoCut⟩
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast hh3
  obtain ⟨y, hy_supp, hy_notX⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj
    (c.preconnected_induce_componentVerts K)
  have hy_notH : y ∉ H := Set.disjoint_right.mp hdisj hy_supp
  let X_sh : Set V := {x ∈ X | ∃ w₁ ∈ H, ∃ w₂ ∈ H, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂}
  let X_v : V → Set V := fun v ↦ {x ∈ X | G.Adj x v ∧ ∀ w ∈ H, G.Adj x w → w = v}
  let R : Set V := {v ∈ H | (X_v v).Nonempty}
  have hXsh_sub : X_sh ⊆ X := fun _ hx ↦ hx.1
  have hXv_sub : ∀ v, X_v v ⊆ X := fun _ _ hx ↦ hx.1
  have hRH : R ⊆ H := fun _ hv ↦ hv.1
  have hdisj_sh_v : ∀ v, Disjoint X_sh (X_v v) := fun v ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ by
    obtain ⟨_, w₁, hw₁, w₂, hw₂, hne, ha₁, ha₂⟩ := h1
    exact hne ((h2.2.2 w₁ hw₁ ha₁).trans (h2.2.2 w₂ hw₂ ha₂).symm)
  have hdisj_R : Set.PairwiseDisjoint R X_v := fun v₁ hv₁ v₂ hv₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h2.2.2 v₁ hv₁.1 h1.2.1)
  have hq_eq_sum : X.ncard = X_sh.ncard + ∑ v ∈ R.toFinset, (X_v v).ncard := by
    have h := ncard_eq_add_sum_add_of_partition (X := X) (X_m := X_sh) (X_o := ∅) (R := R)
      (X_v := X_v) hXsh_sub (fun v _ ↦ hXv_sub v) (Set.empty_subset _) (Set.disjoint_empty _)
      (fun v _ ↦ hdisj_sh_v v) (fun _ _ ↦ Set.disjoint_empty _) hdisj_R fun x hxX ↦ by
        obtain ⟨_, w₁, hw₁, hxw₁⟩ := Walk.mem_cycleAttachSet_iff.mp hxX
        by_cases hother : ∃ w₂ ∈ H, w₂ ≠ w₁ ∧ G.Adj x w₂
        · obtain ⟨w₂, hw₂, hw21, hxw₂⟩ := hother
          exact Or.inl ⟨hxX, w₁, hw₁, w₂, hw₂, hw21.symm, hxw₁, hxw₂⟩
        · push Not at hother
          have hxv : x ∈ X_v w₁ :=
            ⟨hxX, hxw₁, fun w hwH hxw ↦ by_contra fun hne ↦ hother w hwH hne hxw⟩
          exact Or.inr (Or.inl ⟨w₁, ⟨hw₁, x, hxv⟩, hxv⟩)
    simpa only [Set.ncard_empty, Nat.add_zero] using h
  have hrs_le_q : X_sh.ncard + R.ncard ≤ X.ncard := by
    have h1 : R.ncard ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := by
      calc R.ncard = ∑ _v ∈ R.toFinset, 1 := by
            rw [Finset.sum_const, smul_eq_mul, card_toFinset_eq_ncard, mul_one]
        _ ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := Finset.sum_le_sum fun v hv ↦
            (Set.mem_toFinset.mp hv).2.ncard_pos
    omega
  have hHR_ne : (H \ R).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hReqH : R = H := Set.Subset.antisymm hRH hempty
    have hr3 : 3 ≤ R.ncard := hReqH ▸ hh3
    have hdeg_v : ∀ v ∈ R, δ + 1 - R.ncard - X_sh.ncard ≤ (X_v v).ncard := fun v hvR ↦ by
      have hvH : v ∈ H := hRH hvR
      have hsub : G.neighborSet v ⊆ (H \ {v}) ∪ (X_sh ∪ X_v v) := fun z hz ↦ by
        rcases adj_mem_componentVerts_union_cycleAttachSet hvH hz with hzH | hzX
        · exact Or.inl ⟨hzH, hz.ne'⟩
        · right
          by_cases hother : ∃ w ∈ H, w ≠ v ∧ G.Adj z w
          · obtain ⟨w, hwH, hwv, hzw⟩ := hother
            exact Or.inl ⟨hzX, v, hvH, w, hwH, hwv.symm, hz.symm, hzw⟩
          · push Not at hother
            exact Or.inr ⟨hzX, hz.symm, fun w hwH hzw ↦ by_contra fun hne ↦ hother w hwH hne hzw⟩
      have hdeg : δ ≤ (G.neighborSet v).ncard := minDegree_le_ncard_neighborSet G v
      have hle1 := Set.ncard_le_ncard hsub
      have hle2 := Set.ncard_union_le (H \ {v}) (X_sh ∪ X_v v)
      have hle3 := Set.ncard_union_le X_sh (X_v v)
      have hHv : (H \ {v}).ncard + 1 = H.ncard := Set.ncard_sdiff_singleton_add_one hvH
      have hR_eq : R.ncard = H.ncard := congrArg Set.ncard hReqH
      omega
    let a := δ - R.ncard - X_sh.ncard
    have hsum_ge : R.ncard * (a + 1) ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := by
      calc R.ncard * (a + 1) = ∑ _v ∈ R.toFinset, (a + 1) := by
            rw [Finset.sum_const, smul_eq_mul, card_toFinset_eq_ncard]
        _ ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := Finset.sum_le_sum fun v hv ↦ by
            have := hdeg_v v (Set.mem_toFinset.mp hv); omega
    have hmul : δ + 2 ≤ X_sh.ncard + R.ncard * (a + 1) := by
      have ha1 : 1 ≤ a := by omega
      have hprod : 2 ≤ (R.ncard - 1) * a := by
        calc 2 = 2 * 1 := by norm_num
          _ ≤ (R.ncard - 1) * a := Nat.mul_le_mul (by omega) ha1
      have hlin : X_sh.ncard + R.ncard * (a + 1) =
          (X_sh.ncard + R.ncard + a) + (R.ncard - 1) * a := by
        cases hR : R.ncard with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    omega
  obtain ⟨z₀, hz₀H, hz₀nR⟩ := hHR_ne
  let q' := X_sh.ncard + R.ncard
  have hq'_ge_ceil : ⌈2 * t⌉₊ ≤ q' := by
    have hdisj_RXsh : Disjoint R X_sh := hdisjHX.mono hRH hXsh_sub
    have hcard_T : (R ∪ X_sh).ncard = q' := by rw [Set.ncard_union_eq hdisj_RXsh]; omega
    rw [← hcard_T]
    refine ceil_two_mul_le_ncard_of_boundary hconn (A := H \ R) (S := R ∪ X_sh)
      ⟨hz₀H, hz₀nR⟩
      (fun h ↦ h.elim hz₀nR (fun hx ↦ Set.disjoint_left.mp hdisjHX hz₀H (hXsh_sub hx)))
      (fun h ↦ hy_notH h.1)
      (fun h ↦ h.elim (fun hr ↦ hy_notH (hRH hr)) (fun hx ↦ hy_notX (hXsh_sub hx)))
      (fun z ⟨hzH, hznR⟩ v hadj ↦ ?_)
    rcases adj_mem_componentVerts_union_cycleAttachSet hzH hadj with hvH | hvX
    · by_cases hvR : v ∈ R
      · exact Or.inr (Or.inl hvR)
      · exact Or.inl ⟨hvH, hvR⟩
    · right; right
      have hother : ∃ w ∈ H, w ≠ z ∧ G.Adj v w := by
        by_contra! hall
        exact hznR ⟨hzH, v, hvX, hadj.symm, fun w hwH hvw ↦ by_contra fun hne ↦ hall w hwH hne hvw⟩
      obtain ⟨w, hwH, hwz, hvw⟩ := hother
      exact ⟨hvX, z, hzH, w, hwH, hwz.symm, hadj.symm, hvw⟩
  have hq'_ge_r : 2 * t ≤ (q' : ℝ) := (Nat.le_ceil (2 * t)).trans (by exact_mod_cast hq'_ge_ceil)
  have hdeg_HR : ∀ (z : V) (hzH : z ∈ H), z ∉ R →
      δ - X_sh.ncard ≤ (G.induce H).degree ⟨z, hzH⟩ := by
    intro z hzH hznR
    have hsub : G.neighborFinset z ⊆
        ((G.induce H).neighborFinset ⟨z, hzH⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
          X_sh.toFinset := fun v hv ↦ by
      rw [mem_neighborFinset] at hv
      rcases adj_mem_componentVerts_union_cycleAttachSet hzH hv with hvH | hvX
      · exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨⟨v, hvH⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩)
      · refine Finset.mem_union_right _ (Set.mem_toFinset.mpr ?_)
        have hother : ∃ w ∈ H, w ≠ z ∧ G.Adj v w := by
          by_contra! hall
          exact hznR ⟨hzH, v, hvX, hv.symm, fun w hwH hvw ↦ by_contra fun hne ↦ hall w hwH hne hvw⟩
        obtain ⟨w, hwH, hwz, hvw⟩ := hother
        exact ⟨hvX, z, hzH, w, hwH, hwz.symm, hv.symm, hvw⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [card_neighborFinset_eq_degree, Finset.card_map, card_neighborFinset_eq_degree,
      card_toFinset_eq_ncard] at hle
    have := G.minDegree_le_degree z
    omega
  have hh_ge_ds : δ + 1 - X_sh.ncard ≤ H.ncard := by
    have h1 := hdeg_HR z₀ hz₀H hz₀nR
    have h2 := (G.induce H).degree_lt_card_verts ⟨z₀, hz₀H⟩
    have h3 : Fintype.card ↑H = H.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  have hpath_H : ∀ w₁ ∈ H, ∀ w₂ ∈ H, w₁ ≠ w₂ →
      ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ δ + 1 - q' ≤ Q.length + 1 := by
    intro w₁ hw₁H w₂ hw₂H hw12
    by_cases hsmall : δ - q' ≤ 1
    · obtain ⟨Q, hQ, hQH, hQlen⟩ :=
        exists_isPath_in_induce_of_preconnected hH_conn.preconnected hw₁H hw₂H hw12
      exact ⟨Q, hQ, hQH, by omega⟩
    · obtain ⟨Q, hQ, hQH, hQlen⟩ := exists_isPath_ge_with_exceptional_set hH_vc2 hw₁H hw₂H hw12
        (E_set := R) (by omega) (D := δ - X_sh.ncard) fun z hzH _ _ hznR ↦ hdeg_HR z hzH hznR
      exact ⟨Q, hQ, hQH, by omega⟩
  have hcard_R : Fintype.card ↑R = R.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine false_of_isMinCompLongestCycle_of_goodPartition (ι := ↑R) ht1 htough hn_lt hmin
    (X_sh := X_sh) (A :=
        fun v : ↑R ↦ X_v v.val) hXsh_sub (fun v ↦ hXv_sub v.val) (fun v ↦ v.property.2)
    (fun v₁ v₂ hne ↦ hdisj_R v₁.property v₂.property (fun h ↦ hne (Subtype.ext h)))
        (fun v ↦ hdisj_sh_v v.val)
    (by rw [hcard_R]; exact hq'_ge_r) (by rw [hcard_R]; omega)
    (by rw [hcard_R]; exact show δ + 1 - (X_sh.ncard + R.ncard) ≤ H.ncard by omega) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ _
    obtain ⟨_, u₁, hu₁, u₂, hu₂, hu12, ha₁, ha₂⟩ := hx₁
    obtain ⟨_, w₂, hw₂, hxw₂⟩ := Walk.mem_cycleAttachSet_iff.mp hx₂
    by_cases h1 : u₁ ≠ w₂
    · obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_H u₁ hu₁ w₂ hw₂ h1
      exact ⟨u₁, hu₁, w₂, hw₂, ha₁, hxw₂, Q, hQ, hQH, by rw [hcard_R]; exact hQp⟩
    · push Not at h1
      obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_H u₂ hu₂ w₂ hw₂ (h1 ▸ hu12.symm)
      exact ⟨u₂, hu₂, w₂, hw₂, ha₂, hxw₂, Q, hQ, hQH, by rw [hcard_R]; exact hQp⟩
  · intro v x₁ hx₁ x₂ ⟨hx₂X, hx₂nv⟩
    have hother : ∃ w₂ ∈ H, w₂ ≠ v.val ∧ G.Adj x₂ w₂ := by
      by_contra! hall
      obtain ⟨_, w₀, hw₀, hxw₀⟩ := Walk.mem_cycleAttachSet_iff.mp hx₂X
      have hw₀eq : w₀ = v.val := by_contra fun hne ↦ hall w₀ hw₀ hne hxw₀
      exact hx₂nv ⟨hx₂X, hw₀eq ▸ hxw₀, fun w hwH hxw ↦ by_contra fun hne ↦ hall w hwH hne hxw⟩
    obtain ⟨w₂, hw₂H, hw2ne, hxw₂⟩ := hother
    obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_H v.val (hRH v.property) w₂ hw₂H hw2ne.symm
    exact ⟨v.val, hRH v.property, w₂, hw₂H, hx₁.2.1, hxw₂, Q, hQ, hQH, by rw [hcard_R]; exact hQp⟩

/-- Subcase B1 of Bauer–Broersma–van den Heuvel–Veldman: `G[V(K)]` has an end-block `B` of size
`2` (a pendant edge `{v₀, w}`). -/
private theorem bbhv_case_endblock_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hconn : G.IsVertexConnected ⌈2 * t⌉₊)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hq_ge : 2 * t ≤ ((c.cycleAttachSet (c.componentVerts K)).ncard : ℝ))
    (hq_le : (c.cycleAttachSet (c.componentVerts K)).ncard ≤ G.minDegree - 1)
    (hh3 : 3 ≤ (c.componentVerts K).ncard)
    {v₀ w : V} (hv₀H : v₀ ∈ c.componentVerts K) (hwH : w ∈ c.componentVerts K) (hv₀w : v₀ ≠ w)
    (hv₀_nb : ∀ z ∈ c.componentVerts K, G.Adj v₀ z → z = w) : False := by
  classical
  set H := c.componentVerts K
  set X := c.cycleAttachSet H
  set δ := G.minDegree
  obtain ⟨hc, hmax, _⟩ := isMinCompLongestCycle_iff.mp hmin
  have hdisj : Disjoint H {x | x ∈ c.support} := c.disjoint_componentVerts_support K
  have hdisjHX : Disjoint H X := hdisj.mono_right (c.cycleAttachSet_subset_support H)
  obtain ⟨y, hy_supp, hy_notX⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj
    (c.preconnected_induce_componentVerts K)
  have hy_notH : y ∉ H := Set.disjoint_right.mp hdisj hy_supp
  have hsub_v₀ : G.neighborSet v₀ ⊆ insert w X := fun z hz ↦ by
    rcases adj_mem_componentVerts_union_cycleAttachSet hv₀H hz with hzH | hzX
    · exact Or.inl (hv₀_nb z hzH hz)
    · exact Or.inr hzX
  have hw_notX : w ∉ X := Set.disjoint_left.mp hdisjHX hwH
  have hq2 : 2 ≤ X.ncard := by
    have : (2 : ℝ) ≤ (X.ncard : ℝ) := by linarith
    exact_mod_cast this
  have hdeg_v₀ : δ ≤ (G.neighborSet v₀).ncard := minDegree_le_ncard_neighborSet G v₀
  have hcard_ins : (insert w X).ncard = X.ncard + 1 := Set.ncard_insert_of_notMem hw_notX
  have hle_ins := Set.ncard_le_ncard hsub_v₀
  have hq_eq : X.ncard = δ - 1 := by omega
  have hset_eq : G.neighborSet v₀ = insert w X := Set.eq_of_subset_of_ncard_le hsub_v₀ (by omega)
  have hall_v₀ : ∀ x ∈ X, G.Adj x v₀ := fun x hx ↦
    (show x ∈ G.neighborSet v₀ by rw [hset_eq]; exact Or.inr hx).symm
  let Y : Set V := c.cycleAttachSet (H \ {v₀})
  have hYX : Y ⊆ X := fun x hx ↦ by
    rw [Walk.mem_cycleAttachSet_iff] at hx ⊢
    exact ⟨hx.1, hx.2.imp fun z ⟨hz, ha⟩ ↦ ⟨hz.1, ha⟩⟩
  have hY_ge : ⌈2 * t⌉₊ ≤ 1 + Y.ncard := by
    have hv₀_notY : v₀ ∉ Y := fun hv₀Y ↦ Set.disjoint_left.mp hdisjHX hv₀H (hYX hv₀Y)
    have hcard_S : (insert v₀ Y).ncard = 1 + Y.ncard := by
      rw [Set.ncard_insert_of_notMem hv₀_notY, Nat.add_comm]
    rw [← hcard_S]
    refine ceil_two_mul_le_ncard_of_boundary hconn (A := H \ {v₀}) (S := insert v₀ Y)
      ⟨hwH, hv₀w.symm⟩ (fun h ↦ h.elim hv₀w.symm (fun hwY ↦ hw_notX (hYX hwY)))
      (fun h ↦ hy_notH h.1)
      (fun h ↦ h.elim (fun h1 ↦ hy_notH (h1 ▸ hv₀H)) (fun hyY ↦ hy_notX (hYX hyY)))
      (fun z ⟨hzH, hzv₀⟩ v hadj ↦ ?_)
    rcases adj_mem_componentVerts_union_cycleAttachSet hzH hadj with hvH | hvX
    · by_cases hvv₀ : v = v₀
      · exact Or.inr (Or.inl hvv₀)
      · exact Or.inl ⟨hvH, hvv₀⟩
    · exact Or.inr (Or.inr (Walk.mem_cycleAttachSet_iff.mpr
        ⟨(Walk.mem_cycleAttachSet_iff.mp hvX).1, z, ⟨hzH, hzv₀⟩, hadj.symm⟩))
  have hY_real : 2 * t - 1 ≤ (Y.ncard : ℝ) := by
    have h1 : (2 * t : ℝ) ≤ (⌈2 * t⌉₊ : ℝ) := Nat.le_ceil (2 * t)
    have h2 : (⌈2 * t⌉₊ : ℝ) ≤ 1 + (Y.ncard : ℝ) := by exact_mod_cast hY_ge
    linarith
  have hbound := card_ge_of_isTough_of_twoStepSubfamily (by linarith) htough hmin hh3
    (X := X.toFinset) (by rw [Set.coe_toFinset])
    (Finset.card_pos.mp (by rw [card_toFinset_eq_ncard]; omega))
    (Y := Y.toFinset) (fun x hx ↦ Set.mem_toFinset.mpr (hYX (Set.mem_toFinset.mp hx)))
    fun x hxY x' hx'X _ ↦ by
      obtain ⟨_, w₁, ⟨hw₁H, hw₁ne⟩, hxw₁⟩ :=
        Walk.mem_cycleAttachSet_iff.mp (Set.mem_toFinset.mp hxY)
      obtain ⟨Q, hQ, hQH, hQlen⟩ := exists_isPath_in_induce_of_preconnected
        (c.preconnected_induce_componentVerts K) hw₁H hv₀H hw₁ne
      exact ⟨w₁, hw₁H, v₀, hv₀H, hxw₁, hall_v₀ x' (Set.mem_toFinset.mp hx'X), Q, hQ, hQH, by omega⟩
  rw [card_toFinset_eq_ncard, card_toFinset_eq_ncard] at hbound
  have hq_real : (X.ncard : ℝ) = (δ : ℝ) - 1 := by
    have hnat : X.ncard + 1 = δ := by omega
    have hr : ((X.ncard + 1 : ℕ) : ℝ) = (δ : ℝ) := by exact_mod_cast hnat
    push_cast at hr; linarith
  have hh3_real : (3 : ℝ) ≤ (H.ncard : ℝ) := by exact_mod_cast hh3
  nlinarith

private theorem bbhv_endblock_append_cross {V : Type*} {G : SimpleGraph V}
    {H : Set V} {Bstar : Set ↑H} {wstar : ↑H}
    (hcompl_conn : ((G.induce H).induce (Bstar \ {wstar})ᶜ).Connected)
    {v₁ v₂ : V} (hv₂H : v₂ ∈ H) (hv₂nB' : v₂ ∉ (Subtype.val '' Bstar : Set V) \ {wstar.val})
    {Q₁ : G.Walk v₁ wstar.val} (hQ₁ : Q₁.IsPath)
    (hQ₁B : ∀ z ∈ Q₁.support, z ∈ (Subtype.val '' Bstar : Set V)) :
    ∃ Q : G.Walk v₁ v₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ Q₁.length ≤ Q.length := by
  classical
  have hBH : (Subtype.val '' Bstar : Set V) ⊆ H := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hmemB : ∀ z : ↑H, z.val ∈ (Subtype.val '' Bstar : Set V) ↔ z ∈ Bstar := fun z ↦
    ⟨fun ⟨z', hz', hEq⟩ ↦ Subtype.ext hEq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hw_compl : wstar ∈ (Bstar \ {wstar})ᶜ := fun h ↦ h.2 rfl
  have hv₂_compl : ⟨v₂, hv₂H⟩ ∈ (Bstar \ {wstar})ᶜ := fun ⟨hv₂B, hv₂w⟩ ↦
    hv₂nB' ⟨(hmemB ⟨v₂, hv₂H⟩).mpr hv₂B, fun h ↦ hv₂w (Subtype.ext h)⟩
  obtain ⟨p₂⟩ := hcompl_conn.preconnected ⟨wstar, hw_compl⟩ ⟨⟨v₂, hv₂H⟩, hv₂_compl⟩
  let f_emb : ((G.induce H).induce (Bstar \ {wstar})ᶜ) ↪g G :=
    (Embedding.induce (G := G.induce H) (Bstar \ {wstar})ᶜ).trans (Embedding.induce (G := G) H)
  let Q₂ : G.Walk wstar.val v₂ := p₂.toPath.val.map f_emb.toHom
  have hQ₂ : Q₂.IsPath := p₂.toPath.property.map f_emb.injective
  have hQ₂_supp : ∀ z ∈ Q₂.support, z ∈ H \ ((Subtype.val '' Bstar : Set V) \ {wstar.val}) := by
    intro z hz
    have hsupp : Q₂.support = p₂.toPath.val.support.map f_emb.toHom := Walk.support_map _ _
    rw [hsupp, List.mem_map] at hz
    obtain ⟨⟨⟨z', hz'H⟩, hz'c⟩, _, rfl⟩ := hz
    exact ⟨hz'H, fun ⟨hz'B, hz'w⟩ ↦ hz'c ⟨(hmemB ⟨z', hz'H⟩).mp hz'B,
      fun h ↦ hz'w (congrArg Subtype.val h)⟩⟩
  refine ⟨Q₁.append Q₂, ?_, ?_, by rw [Walk.length_append]; omega⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hQ₁.support_nodup, hQ₂.support_nodup.tail, fun z hz₁ z' hz₂ heq ↦ ?_⟩
    subst heq
    have hzB := hQ₁B z hz₁
    have hzHB' := hQ₂_supp z (List.mem_of_mem_tail hz₂)
    have hzw : z = wstar.val := by_contra fun hne ↦ hzHB'.2 ⟨hzB, hne⟩
    subst hzw
    have hhead : Q₂.support = wstar.val :: Q₂.support.tail := by cases Q₂ <;> rfl
    have hnod := hQ₂.support_nodup
    rw [hhead] at hnod
    exact (List.nodup_cons.mp hnod).1 hz₂
  · intro z hz
    rw [Walk.support_append, List.mem_append] at hz
    rcases hz with hz₁ | hz₂
    · exact hBH (hQ₁B z hz₁)
    · exact (hQ₂_supp z (List.mem_of_mem_tail hz₂)).1

/-- Arithmetic helper for Subcase B2.1 (`B' = R`): when `a = δ - r - m ≤ 1` and
`m + r ≤ m + sum + o = q ≤ δ - 1`, we get `q = δ - 1`, `o = 0`, and `sum = r`. -/
private theorem bbhv_endblock_eq_arith {δ r m sum o q : ℕ}
    (hq_sum : q = m + sum + o) (hsum_ge : r ≤ sum) (hq_le : q ≤ δ - 1)
    (ha_le : ¬ 2 ≤ δ - r - m) : q = δ - 1 ∧ o = 0 ∧ sum = r := by
  omega

/-- Subcase B2.1 of Bauer–Broersma–van den Heuvel–Veldman: `B' = R` inside an end-block `B` of
size at least `3`. -/
private theorem bbhv_case_endblock_three_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hq_ge : 2 * t ≤ ((c.cycleAttachSet (c.componentVerts K)).ncard : ℝ))
    (hq_le : (c.cycleAttachSet (c.componentVerts K)).ncard ≤ G.minDegree - 1)
    {B B' X_m R X_o : Set V} {X_v : V → Set V} [Fintype ↑R]
    (hB'B : B' ⊆ B) (hB'H : B' ⊆ c.componentVerts K) (hRB' : R ⊆ B')
    (hB'_card : B'.ncard + 1 = B.ncard) (hB'2 : 2 ≤ B'.ncard)
    (hh3 : 3 ≤ (c.componentVerts K).ncard)
    (hB'_nb : ∀ z ∈ B', ∀ v ∈ c.componentVerts K, G.Adj z v → v ∈ B)
    (hXm_spec : ∀ a ∈ X_m,
      (∃ w₁ ∈ B', ∃ w₂ ∈ B', w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj a w₂) ∨
        ((∃ w₁ ∈ B', G.Adj a w₁) ∧ (∃ w₂ ∈ c.componentVerts K \ B', G.Adj a w₂)))
    (hXv_spec : ∀ v x, x ∈ X_v v →
      G.Adj x v ∧ ∀ z ∈ c.componentVerts K, G.Adj x z → z = v)
    (hR_ne : ∀ v ∈ R, (X_v v).Nonempty)
    (hXo_spec : ∀ x ∈ X_o, ∀ z ∈ B', ¬ G.Adj x z)
    (hX_part : ∀ x ∈ c.cycleAttachSet (c.componentVerts K),
      x ∈ X_m ∨ (∃ v ∈ R, x ∈ X_v v) ∨ x ∈ X_o)
    (hq_eq_sum : (c.cycleAttachSet (c.componentVerts K)).ncard =
      X_m.ncard + (∑ v ∈ R.toFinset, (X_v v).ncard) + X_o.ncard)
    (hsum_ge_R : R.ncard ≤ ∑ v ∈ R.toFinset, (X_v v).ncard)
    (hB'R : B' ⊆ R) : False := by
  classical
  set H := c.componentVerts K
  set X := c.cycleAttachSet H
  set δ := G.minDegree
  have hReqB' : R = B' := Set.Subset.antisymm hRB' hB'R
  have hRH : R ⊆ H := hRB'.trans hB'H
  have hr2 : 2 ≤ R.ncard := hReqB' ▸ hB'2
  have hdeg_v : ∀ v ∈ R, δ - R.ncard - X_m.ncard ≤ (X_v v).ncard := fun v hvR ↦ by
    have hvB' : v ∈ B' := hRB' hvR
    have hsub : G.neighborSet v ⊆ (B \ {v}) ∪ (X_m ∪ X_v v) := fun z hz ↦ by
      rcases adj_mem_componentVerts_union_cycleAttachSet (hB'H hvB') hz with hzH | hzX
      · exact Or.inl ⟨hB'_nb v hvB' z hzH hz, hz.ne'⟩
      · right
        rcases hX_part z hzX with hm | ⟨v', hv'R, hzv'⟩ | ho
        · exact Or.inl hm
        · have heq : v = v' := (hXv_spec v' z hzv').2 v (hB'H hvB') hz.symm
          exact Or.inr (heq ▸ hzv')
        · exact absurd hz.symm (hXo_spec z ho v hvB')
    have hdeg : δ ≤ (G.neighborSet v).ncard := minDegree_le_ncard_neighborSet G v
    have hle1 := Set.ncard_le_ncard hsub
    have hle2 := Set.ncard_union_le (B \ {v}) (X_m ∪ X_v v)
    have hle3 := Set.ncard_union_le X_m (X_v v)
    have hBv : (B \ {v}).ncard + 1 = B.ncard := Set.ncard_sdiff_singleton_add_one (hB'B hvB')
    have hR_eq : R.ncard = B'.ncard := congrArg Set.ncard hReqB'
    omega
  let a := δ - R.ncard - X_m.ncard
  by_cases ha2 : 2 ≤ a
  · have hsum_ge : R.ncard * a ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := by
      calc R.ncard * a = ∑ _v ∈ R.toFinset, a := by
            rw [Finset.sum_const, smul_eq_mul, card_toFinset_eq_ncard]
        _ ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := Finset.sum_le_sum fun v hv ↦
            hdeg_v v (Set.mem_toFinset.mp hv)
    have hmul : δ ≤ X_m.ncard + R.ncard * a := by
      have hprod : 1 ≤ (R.ncard - 1) * (a - 1) := by
        calc 1 = 1 * 1 := by norm_num
          _ ≤ (R.ncard - 1) * (a - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hlin : X_m.ncard + R.ncard * a + 1 =
          (X_m.ncard + R.ncard + a) + (R.ncard - 1) * (a - 1) := by
        cases hR : R.ncard with
        | zero => omega
        | succ m =>
          cases ha' : a with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; ring
      omega
    omega
  · obtain ⟨hq_eq, hXo_zero, hsum_eq⟩ := bbhv_endblock_eq_arith hq_eq_sum hsum_ge_R hq_le ha2
    have hXo_empty : X_o = ∅ := (Set.ncard_eq_zero (s := X_o)).mp hXo_zero
    have hXv_eq1 : ∀ v ∈ R, (X_v v).ncard = 1 := by
      intro v hvR
      by_contra hne1
      have hge2 : 2 ≤ (X_v v).ncard := by have := (hR_ne v hvR).ncard_pos; omega
      have hv_mem : v ∈ R.toFinset := Set.mem_toFinset.mpr hvR
      have h1 : (R.toFinset.erase v).card ≤ ∑ z ∈ R.toFinset.erase v, (X_v z).ncard := by
        calc (R.toFinset.erase v).card = ∑ _z ∈ R.toFinset.erase v, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ z ∈ R.toFinset.erase v, (X_v z).ncard := Finset.sum_le_sum fun z hz ↦
              (hR_ne z (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hz))).ncard_pos
      have h2 := Finset.add_sum_erase R.toFinset (fun z ↦ (X_v z).ncard) hv_mem
      have h3 := Finset.card_erase_add_one hv_mem
      rw [card_toFinset_eq_ncard] at h3
      omega
    have hq_ge2 : 2 ≤ X.ncard := by
      have : (2 : ℝ) ≤ (X.ncard : ℝ) := by linarith
      exact_mod_cast this
    refine false_of_isMinCompLongestCycle_of_goodPartition (ι := Empty) ht1 htough hn_lt hmin
      (X_sh := X) (A := Empty.elim) subset_rfl (fun i ↦ i.elim) (fun i ↦ i.elim)
      (fun i ↦ i.elim) (fun i ↦ i.elim) (by simpa using hq_ge) (by simpa using hq_le)
      (by simp only [Fintype.card_eq_zero, add_zero]; change δ + 1 - X.ncard ≤ H.ncard; omega)
      (fun x₁ hx₁ x₂ hx₂ hne ↦ ?_) (fun i ↦ i.elim)
    have hex_dist : ∃ w₁ ∈ H, ∃ w₂ ∈ H, w₁ ≠ w₂ ∧ G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ := by
      have hm_case : ∀ a b, a ∈ X_m → b ∈ X →
          ∃ w₁ ∈ H, ∃ w₂ ∈ H, w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj b w₂ := fun a b ha hb ↦ by
        obtain ⟨_, w₂, hw₂H, hbw₂⟩ := Walk.mem_cycleAttachSet_iff.mp hb
        have htwo : ∃ u₁ ∈ H, ∃ u₂ ∈ H, u₁ ≠ u₂ ∧ G.Adj a u₁ ∧ G.Adj a u₂ := by
          rcases hXm_spec a ha with
              ⟨u₁, hu₁, u₂, hu₂, hu12, ha₁, ha₂⟩ | ⟨⟨u₁, hu₁, ha₁⟩, ⟨u₂, hu₂, ha₂⟩⟩
          · exact ⟨u₁, hB'H hu₁, u₂, hB'H hu₂, hu12, ha₁, ha₂⟩
          · exact ⟨u₁, hB'H hu₁, u₂, hu₂.1, fun h ↦ hu₂.2 (h ▸ hu₁), ha₁, ha₂⟩
        obtain ⟨u₁, hu₁, u₂, hu₂, hu12, ha₁, ha₂⟩ := htwo
        by_cases h1 : u₁ ≠ w₂
        · exact ⟨u₁, hu₁, w₂, hw₂H, h1, ha₁, hbw₂⟩
        · push Not at h1; exact ⟨u₂, hu₂, w₂, hw₂H, h1 ▸ hu12.symm, ha₂, hbw₂⟩
      rcases hX_part x₁ hx₁ with hm₁ | ⟨v₁, hv₁R, hx₁v⟩ | ho₁
      · exact hm_case x₁ x₂ hm₁ hx₂
      · rcases hX_part x₂ hx₂ with hm₂ | ⟨v₂, hv₂R, hx₂v⟩ | ho₂
        · obtain ⟨w₂, hw₂, w₁, hw₁, h21, h₂, h₁⟩ := hm_case x₂ x₁ hm₂ hx₁
          exact ⟨w₁, hw₁, w₂, hw₂, h21.symm, h₁, h₂⟩
        · have hv12 : v₁ ≠ v₂ := fun heq ↦ by
            subst heq
            obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hXv_eq1 v₁ hv₁R)
            rw [hz] at hx₁v hx₂v
            exact hne (hx₁v.trans hx₂v.symm)
          exact ⟨v₁, hRH hv₁R, v₂, hRH hv₂R, hv12, (hXv_spec v₁ x₁ hx₁v).1,
            (hXv_spec v₂ x₂ hx₂v).1⟩
        · rw [hXo_empty] at ho₂; exact ho₂.elim
      · rw [hXo_empty] at ho₁; exact ho₁.elim
    obtain ⟨w₁, hw₁H, w₂, hw₂H, hw12, hxw₁, hxw₂⟩ := hex_dist
    obtain ⟨Q, hQ, hQH, hQlen⟩ := exists_isPath_in_induce_of_preconnected
      (c.preconnected_induce_componentVerts K) hw₁H hw₂H hw12
    exact ⟨w₁, hw₁H, w₂, hw₂H, hxw₁, hxw₂, Q, hQ, hQH,
      by simp only [Fintype.card_eq_zero, add_zero]; change δ + 1 - X.ncard ≤ Q.length + 1; omega⟩

/-- Subcase B2 of Bauer–Broersma–van den Heuvel–Veldman: `G[V(K)]` has an end-block `B` of size
at least `3`. -/
private theorem bbhv_case_endblock_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℝ} (ht1 : 1 ≤ t) (htough : G.IsTough t)
    (hconn : G.IsVertexConnected ⌈2 * t⌉₊)
    (hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1))
    {u : V} {c : G.Walk u u} {K : (G.induce {x | x ∈ c.support}ᶜ).ConnectedComponent}
    (hmin : G.IsMinCompLongestCycle c K)
    (hq_ge : 2 * t ≤ ((c.cycleAttachSet (c.componentVerts K)).ncard : ℝ))
    (hq_le : (c.cycleAttachSet (c.componentVerts K)).ncard ≤ G.minDegree - 1)
    {Bstar : Set ↑(c.componentVerts K)} {wstar : ↑(c.componentVerts K)}
    (hBstar : (G.induce (c.componentVerts K)).IsBlock Bstar)
    (hwstarB : wstar ∈ Bstar)
    (hwstar_cut : (G.induce (c.componentVerts K)).IsCutVertex wstar)
    (hBstar_nb : ∀ z ∈ Bstar, z ≠ wstar →
      ∀ y : ↑(c.componentVerts K), (G.induce (c.componentVerts K)).Adj z y → y ∈ Bstar)
    (hcompl_conn : ((G.induce (c.componentVerts K)).induce (Bstar \ {wstar})ᶜ).Connected)
    (hB3 : 3 ≤ (Subtype.val '' Bstar : Set V).ncard) : False := by
  classical
  let H := c.componentVerts K
  let X := c.cycleAttachSet H
  let δ := G.minDegree
  let w : V := wstar.val
  let B : Set V := Subtype.val '' Bstar
  let B' : Set V := B \ {w}
  have hB3' : 3 ≤ B.ncard := hB3
  have hq_le' : X.ncard ≤ δ - 1 := hq_le
  have hq_ge' : 2 * t ≤ (X.ncard : ℝ) := hq_ge
  obtain ⟨hc, hmax, _⟩ := isMinCompLongestCycle_iff.mp hmin
  have hdisj : Disjoint H {x | x ∈ c.support} := c.disjoint_componentVerts_support K
  have hdisjHX : Disjoint H X := hdisj.mono_right (c.cycleAttachSet_subset_support H)
  have hBH : B ⊆ H := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hB'B : B' ⊆ B := Set.sdiff_subset
  have hB'H : B' ⊆ H := hB'B.trans hBH
  have hwB : w ∈ B := ⟨wstar, hwstarB, rfl⟩
  have hwH : w ∈ H := wstar.property
  have hmemB_iff : ∀ z : ↑H, z.val ∈ B ↔ z ∈ Bstar := fun z ↦
    ⟨fun ⟨z', hz', hEq⟩ ↦ Subtype.ext hEq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hB'_nb : ∀ z ∈ B', ∀ v ∈ H, G.Adj z v → v ∈ B := fun z ⟨hzB, hzw⟩ v hvH hadj ↦ by
    have hzstar : ⟨z, hBH hzB⟩ ∈ Bstar := (hmemB_iff ⟨z, hBH hzB⟩).mp hzB
    have hne : (⟨z, hBH hzB⟩ : ↑H) ≠ wstar := fun h ↦ hzw (congrArg Subtype.val h)
    exact (hmemB_iff ⟨v, hvH⟩).mpr (hBstar_nb _ hzstar hne ⟨v, hvH⟩ hadj)
  have hHB_ne : (H \ B).Nonempty := by
    obtain ⟨B₁, B₂, hB₁, hB₂, hB12, hw₁, hw₂⟩ := hwstar_cut.exists_isBlock_ne
    have hexC : ∃ C : Set ↑H, (G.induce H).IsBlock C ∧ C ≠ Bstar ∧ wstar ∈ C := by
      by_cases h1 : B₁ = Bstar
      · exact ⟨B₂, hB₂, h1 ▸ hB12.symm, hw₂⟩
      · exact ⟨B₁, hB₁, h1, hw₁⟩
    obtain ⟨C, hC, hCB, hwC⟩ := hexC
    obtain ⟨z, hzC, hadj⟩ := hC.exists_adj_of_ne hBstar hCB hwC hwstarB
    have hznB : z ∉ Bstar := fun hzB ↦
      hadj.ne' (hBstar.inter_subsingleton hC hCB.symm ⟨hzB, hzC⟩ ⟨hwstarB, hwC⟩)
    exact ⟨z.val, z.property, fun h ↦ hznB ((hmemB_iff z).mp h)⟩
  have hB_card_eq : B.ncard = Bstar.ncard :=
    Set.ncard_image_of_injective Bstar Subtype.val_injective
  have hB'_card : B'.ncard + 1 = B.ncard := Set.ncard_sdiff_singleton_add_one hwB
  have hB'2 : 2 ≤ B'.ncard := by omega
  have hh_ge_B : B.ncard + 1 ≤ H.ncard := by
    obtain ⟨z, hzH, hznB⟩ := hHB_ne
    have hle := Set.ncard_le_ncard (Set.insert_subset hzH hBH)
    rwa [Set.ncard_insert_of_notMem hznB] at hle
  have hh3 : 3 ≤ H.ncard := by omega
  have hB_vc2 : (G.induce B).IsVertexConnected 2 := by
    have hcard_enc : 3 ≤ Bstar.encard := by
      rw [← Set.coe_ncard_eq_encard]; exact_mod_cast (hB_card_eq ▸ hB3')
    let e : (G.induce H).induce Bstar ≃g G.induce B :=
      { toFun := fun x ↦ ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun x ↦ ⟨⟨x.val, hBH x.property⟩,
            (hmemB_iff ⟨x.val, hBH x.property⟩).mp x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact (Iso.isVertexConnected_iff e).mpr (hBstar.isVertexConnected_two hcard_enc)
  obtain ⟨y, hy_supp, hy_notX⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj
    (c.preconnected_induce_componentVerts K)
  have hy_notH : y ∉ H := Set.disjoint_right.mp hdisj hy_supp
  let X_m : Set V :=
    {x ∈ X | (∃ w₁ ∈ B', ∃ w₂ ∈ B', w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂) ∨
      ((∃ w₁ ∈ B', G.Adj x w₁) ∧ (∃ w₂ ∈ H \ B', G.Adj x w₂))}
  let X_v : V → Set V := fun v ↦ {x ∈ X | G.Adj x v ∧ ∀ z ∈ H, G.Adj x z → z = v}
  let R : Set V := {v ∈ B' | (X_v v).Nonempty}
  let X_o : Set V := {x ∈ X | ∀ z ∈ B', ¬ G.Adj x z}
  have hXm_sub : X_m ⊆ X := fun _ hx ↦ hx.1
  have hXv_sub : ∀ v, X_v v ⊆ X := fun _ _ hx ↦ hx.1
  have hXo_sub : X_o ⊆ X := fun _ hx ↦ hx.1
  have hRB' : R ⊆ B' := fun _ hv ↦ hv.1
  have hRH : R ⊆ H := hRB'.trans hB'H
  have hdisj_m_o : Disjoint X_m X_o := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases h1.2 with ⟨w₁, hw₁, _, _, _, ha, _⟩ | ⟨⟨w₁, hw₁, ha⟩, _⟩
    · exact h2.2 w₁ hw₁ ha
    · exact h2.2 w₁ hw₁ ha
  have hdisj_m_v : ∀ v, Disjoint X_m (X_v v) := fun v ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases h1.2 with ⟨w₁, hw₁, w₂, hw₂, hne, ha₁, ha₂⟩ | ⟨⟨w₁, hw₁, ha₁⟩, ⟨w₂, hw₂, ha₂⟩⟩
    · exact hne ((h2.2.2 w₁ (hB'H hw₁) ha₁).trans (h2.2.2 w₂ (hB'H hw₂) ha₂).symm)
    · exact hw₂.2 ((h2.2.2 w₂ hw₂.1 ha₂).trans (h2.2.2 w₁ (hB'H hw₁) ha₁).symm ▸ hw₁)
  have hdisj_v_o : ∀ v ∈ R, Disjoint (X_v v) X_o := fun v hvR ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ h2.2 v (hRB' hvR) h1.2.1
  have hdisj_R : Set.PairwiseDisjoint R X_v := fun v₁ hv₁ v₂ hv₂ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h2.2.2 v₁ (hRH hv₁) h1.2.1)
  have hX_part : ∀ x ∈ X, x ∈ X_m ∨ (∃ v ∈ R, x ∈ X_v v) ∨ x ∈ X_o := fun x hxX ↦ by
    by_cases hnb : ∃ w₁ ∈ B', G.Adj x w₁
    · obtain ⟨w₁, hw₁B', hxw₁⟩ := hnb
      by_cases hother : ∃ w₂ ∈ H, w₂ ≠ w₁ ∧ G.Adj x w₂
      · obtain ⟨w₂, hw₂H, hw21, hxw₂⟩ := hother
        by_cases hw₂B' : w₂ ∈ B'
        · exact Or.inl ⟨hxX, Or.inl ⟨w₁, hw₁B', w₂, hw₂B', hw21.symm, hxw₁, hxw₂⟩⟩
        · exact Or.inl ⟨hxX, Or.inr ⟨⟨w₁, hw₁B', hxw₁⟩, ⟨w₂, ⟨hw₂H, hw₂B'⟩, hxw₂⟩⟩⟩
      · push Not at hother
        have hxv : x ∈ X_v w₁ :=
          ⟨hxX, hxw₁, fun z hzH hxz ↦ by_contra fun hne ↦ hother z hzH hne hxz⟩
        exact Or.inr (Or.inl ⟨w₁, ⟨hw₁B', x, hxv⟩, hxv⟩)
    · push Not at hnb
      exact Or.inr (Or.inr ⟨hxX, hnb⟩)
  have hq_eq_sum : X.ncard = X_m.ncard + (∑ v ∈ R.toFinset, (X_v v).ncard) + X_o.ncard :=
    ncard_eq_add_sum_add_of_partition hXm_sub (fun v _ ↦ hXv_sub v) hXo_sub hdisj_m_o
      (fun v _ ↦ hdisj_m_v v) hdisj_v_o hdisj_R hX_part
  have hsum_ge_R : R.ncard ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := by
    calc R.ncard = ∑ _v ∈ R.toFinset, 1 := by
          rw [Finset.sum_const, smul_eq_mul, card_toFinset_eq_ncard, mul_one]
      _ ≤ ∑ v ∈ R.toFinset, (X_v v).ncard := Finset.sum_le_sum fun v hv ↦
          (Set.mem_toFinset.mp hv).2.ncard_pos
  by_cases hB'R : (B' \ R).Nonempty
  · -- Subcase B2.2: `B' \ R` is nonempty
    obtain ⟨z₀, hz₀B', hz₀nR⟩ := hB'R
    have hdeg_B'R : ∀ (z : V) (hzB' : z ∈ B'), z ∉ R →
        δ - X_m.ncard ≤ (G.induce B).degree ⟨z, hB'B hzB'⟩ := by
      intro z hzB' hznR
      have hsub : G.neighborFinset z ⊆
          ((G.induce B).neighborFinset ⟨z, hB'B hzB'⟩).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
            X_m.toFinset := fun v hv ↦ by
        rw [mem_neighborFinset] at hv
        rcases adj_mem_componentVerts_union_cycleAttachSet (hB'H hzB') hv with hvH | hvX
        · exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨⟨v, hB'_nb z hzB' v hvH hv⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩)
        · refine Finset.mem_union_right _ (Set.mem_toFinset.mpr ?_)
          rcases hX_part v hvX with hm | ⟨v', hv'R, hvv'⟩ | ho
          · exact hm
          · exact absurd (hvv'.2.2 z (hB'H hzB') hv.symm ▸ hv'R) hznR
          · exact absurd hv.symm (ho.2 z hzB')
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [card_neighborFinset_eq_degree, Finset.card_map, card_neighborFinset_eq_degree,
        card_toFinset_eq_ncard] at hle
      have := G.minDegree_le_degree z
      omega
    have hB_ge_ds : δ + 1 - X_m.ncard ≤ B.ncard := by
      have h1 := hdeg_B'R z₀ hz₀B' hz₀nR
      have h2 := (G.induce B).degree_lt_card_verts ⟨z₀, hB'B hz₀B'⟩
      have h3 : Fintype.card ↑B = B.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      omega
    let e_out : ℕ := if X_o.Nonempty then 1 else 0
    let q' := X_m.ncard + R.ncard + e_out
    have hq'_le_q : q' ≤ X.ncard := by
      have he : e_out ≤ X_o.ncard := by
        dsimp only [e_out]; split_ifs with ho
        · exact ho.ncard_pos
        · exact Nat.zero_le _
      omega
    have hq'_ge_ceil : ⌈2 * t⌉₊ ≤ q' := by
      have hdisj_RXm : Disjoint R X_m := hdisjHX.mono hRH hXm_sub
      by_cases ho : X_o.Nonempty
      · have hq'_eq : q' = (insert w (R ∪ X_m)).ncard := by
          have hw_not : w ∉ R ∪ X_m := fun h ↦
            h.elim (fun hr ↦ (hRB' hr).2 rfl)
              (fun hx ↦ Set.disjoint_left.mp hdisjHX hwH (hXm_sub hx))
          rw [Set.ncard_insert_of_notMem hw_not, Set.ncard_union_eq hdisj_RXm]
          have he1 : e_out = 1 := ite_eq_left_iff.mpr fun h ↦ absurd ho h
          omega
        rw [hq'_eq]
        refine ceil_two_mul_le_ncard_of_boundary hconn (A := B' \ R) (S := insert w (R ∪ X_m))
          ⟨hz₀B', hz₀nR⟩
          (fun h ↦ h.elim hz₀B'.2 (fun h1 ↦ h1.elim hz₀nR
            (fun hx ↦ Set.disjoint_left.mp hdisjHX (hB'H hz₀B') (hXm_sub hx))))
          (fun h ↦ hy_notH (hB'H h.1))
          (fun h ↦ h.elim (fun h1 ↦ hy_notH (h1 ▸ hwH))
            (fun h2 ↦ h2.elim (fun hr ↦ hy_notH (hRH hr)) (fun hx ↦ hy_notX (hXm_sub hx))))
          (fun z ⟨hzB', hznR⟩ v hadj ↦ ?_)
        rcases adj_mem_componentVerts_union_cycleAttachSet (hB'H hzB') hadj with hvH | hvX
        · have hvB : v ∈ B := hB'_nb z hzB' v hvH hadj
          by_cases hvw : v = w
          · exact Or.inr (Or.inl hvw)
          · by_cases hvR : v ∈ R
            · exact Or.inr (Or.inr (Or.inl hvR))
            · exact Or.inl ⟨⟨hvB, hvw⟩, hvR⟩
        · right; right; right
          rcases hX_part v hvX with hm | ⟨v', hv'R, hvv'⟩ | hvo
          · exact hm
          · exact absurd (hvv'.2.2 z (hB'H hzB') hadj.symm ▸ hv'R) hznR
          · exact absurd hadj.symm (hvo.2 z hzB')
      · have hXo_empty : X_o = ∅ := Set.not_nonempty_iff_eq_empty.mp ho
        have hq'_eq : q' = (R ∪ X_m).ncard := by
          rw [Set.ncard_union_eq hdisj_RXm]
          have he0 : e_out = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ho
          omega
        rw [hq'_eq]
        refine ceil_two_mul_le_ncard_of_boundary hconn (A := H \ R) (S := R ∪ X_m)
          ⟨hB'H hz₀B', hz₀nR⟩
          (fun h ↦ h.elim hz₀nR (fun hx ↦ Set.disjoint_left.mp hdisjHX (hB'H hz₀B') (hXm_sub hx)))
          (fun h ↦ hy_notH h.1)
          (fun h ↦ h.elim (fun hr ↦ hy_notH (hRH hr)) (fun hx ↦ hy_notX (hXm_sub hx)))
          (fun z ⟨hzH, hznR⟩ v hadj ↦ ?_)
        rcases adj_mem_componentVerts_union_cycleAttachSet hzH hadj with hvH | hvX
        · by_cases hvR : v ∈ R
          · exact Or.inr (Or.inl hvR)
          · exact Or.inl ⟨hvH, hvR⟩
        · right; right
          rcases hX_part v hvX with hm | ⟨v', hv'R, hvv'⟩ | hvo
          · exact hm
          · exact absurd (hvv'.2.2 z hzH hadj.symm ▸ hv'R) hznR
          · rw [hXo_empty] at hvo; exact hvo.elim
    have hq'_ge_r : 2 * t ≤ (q' : ℝ) := (Nat.le_ceil (2 * t)).trans (by exact_mod_cast hq'_ge_ceil)
    have hq'_ge2 : 2 ≤ q' := by
      have : (2 : ℝ) ≤ (q' : ℝ) := by linarith
      exact_mod_cast this
    have hq'_le : q' ≤ δ - 1 := by omega
    let p := δ + 1 - q'
    have hp2 : 2 ≤ p := by omega
    have hph : p ≤ H.ncard := by omega
    have hpath_B' : ∀ v₁ ∈ B', ∀ v₂ ∈ B', v₁ ≠ v₂ →
        ∃ Q : G.Walk v₁ v₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
      intro v₁ hv₁ v₂ hv₂ hv12
      by_cases hsmall : δ - q' ≤ 2
      · obtain ⟨Q', hQ', hQ'len⟩ := hB_vc2.exists_isPath_two_le_length
          (u := ⟨v₁, hB'B hv₁⟩) (v := ⟨v₂, hB'B hv₂⟩) (by simp [hv12])
        obtain ⟨Q, hQ, hQB, hlen_eq⟩ := isPath_map_induce hQ'
        exact ⟨Q, hQ, fun z hz ↦ hBH (hQB z hz), by omega⟩
      · have hw_notR : w ∉ R := fun hr ↦ (hRB' hr).2 rfl
        have hE_card : (insert w R).ncard = R.ncard + 1 := Set.ncard_insert_of_notMem hw_notR
        obtain ⟨Q, hQ, hQB, hQlen⟩ := exists_isPath_ge_with_exceptional_set hB_vc2 (hB'B hv₁)
          (hB'B hv₂) hv12 (E_set := insert w R) (by omega) (D := δ - X_m.ncard)
          fun z hzB _ _ hzE ↦ by
            simp only [Set.mem_insert_iff, not_or] at hzE
            exact hdeg_B'R z ⟨hzB, hzE.1⟩ hzE.2
        exact ⟨Q, hQ, fun z hz ↦ hBH (hQB z hz), by omega⟩
    have hpath_cross : ∀ v₁ ∈ B', ∀ v₂ ∈ H \ B',
        ∃ Q : G.Walk v₁ v₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
      intro v₁ hv₁ v₂ ⟨hv₂H, hv₂nB'⟩
      have hQ₁_ex : ∃ Q₁ : G.Walk v₁ w, Q₁.IsPath ∧ (∀ z ∈ Q₁.support, z ∈ B) ∧
          δ - q' ≤ Q₁.length := by
        by_cases hsmall : δ - q' ≤ 2
        · obtain ⟨Q', hQ', hQ'len⟩ := hB_vc2.exists_isPath_two_le_length
            (u := ⟨v₁, hB'B hv₁⟩) (v := ⟨w, hwB⟩) (fun h ↦ hv₁.2 (congrArg Subtype.val h))
          obtain ⟨Q₁, hQ₁, hQ₁B, hlen_eq⟩ := isPath_map_induce hQ'
          exact ⟨Q₁, hQ₁, hQ₁B, by omega⟩
        · obtain ⟨Q₁, hQ₁, hQ₁B, hQ₁len⟩ := exists_isPath_ge_with_exceptional_set hB_vc2
            (hB'B hv₁) hwB hv₁.2 (E_set := R) (by omega) (D := δ - X_m.ncard)
            fun z hzB _ hzw hznR ↦ hdeg_B'R z ⟨hzB, hzw⟩ hznR
          exact ⟨Q₁, hQ₁, hQ₁B, by omega⟩
      obtain ⟨Q₁, hQ₁, hQ₁B, hQ₁len⟩ := hQ₁_ex
      obtain ⟨Q, hQ, hQH, hQlen⟩ := bbhv_endblock_append_cross hcompl_conn hv₂H hv₂nB' hQ₁ hQ₁B
      exact ⟨Q, hQ, hQH, by omega⟩
    have hpair_m : ∀ x₁ ∈ X_m, ∀ x₂ ∈ X,
        ∃ w₁ ∈ H, ∃ w₂ ∈ H, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
          ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
      intro x₁ hx₁ x₂ hx₂
      obtain ⟨_, w₂, hw₂H, hxw₂⟩ := Walk.mem_cycleAttachSet_iff.mp hx₂
      by_cases hw₂B' : w₂ ∈ B'
      · rcases hx₁.2 with ⟨u₁, hu₁, u₂, hu₂, hu12, ha₁, ha₂⟩ | ⟨_, ⟨v₁, hv₁, ha₁⟩⟩
        · by_cases h1 : u₁ ≠ w₂
          · obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_B' u₁ hu₁ w₂ hw₂B' h1
            exact ⟨u₁, hB'H hu₁, w₂, hw₂H, ha₁, hxw₂, Q, hQ, hQH, hQp⟩
          · push Not at h1
            obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_B' u₂ hu₂ w₂ hw₂B' (h1 ▸ hu12.symm)
            exact ⟨u₂, hB'H hu₂, w₂, hw₂H, ha₂, hxw₂, Q, hQ, hQH, hQp⟩
        · obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_cross w₂ hw₂B' v₁ hv₁
          exact ⟨v₁, hv₁.1, w₂, hw₂H, ha₁, hxw₂, Q.reverse, hQ.reverse,
            fun z hz ↦ hQH z (by simpa using hz), by simpa using hQp⟩
      · have hexB' : ∃ u₁ ∈ B', G.Adj x₁ u₁ := by
          rcases hx₁.2 with ⟨u₁, hu₁, _, _, _, ha₁, _⟩ | ⟨⟨u₁, hu₁, ha₁⟩, _⟩
          · exact ⟨u₁, hu₁, ha₁⟩
          · exact ⟨u₁, hu₁, ha₁⟩
        obtain ⟨u₁, hu₁, ha₁⟩ := hexB'
        obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_cross u₁ hu₁ w₂ ⟨hw₂H, hw₂B'⟩
        exact ⟨u₁, hB'H hu₁, w₂, hw₂H, ha₁, hxw₂, Q, hQ, hQH, hQp⟩
    have hpair_v : ∀ (v : ↑R) (x₁ x₂ : V), x₁ ∈ X_v v.val → x₂ ∈ X \ X_v v.val →
        ∃ w₁ ∈ H, ∃ w₂ ∈ H, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
          ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
      intro v x₁ x₂ hx₁ ⟨hx₂X, hx₂nv⟩
      have hother : ∃ w₂ ∈ H, w₂ ≠ v.val ∧ G.Adj x₂ w₂ := by
        by_contra! hall
        obtain ⟨_, w₀, hw₀, hxw₀⟩ := Walk.mem_cycleAttachSet_iff.mp hx₂X
        have hw₀eq : w₀ = v.val := by_contra fun hne ↦ hall w₀ hw₀ hne hxw₀
        exact hx₂nv ⟨hx₂X, hw₀eq ▸ hxw₀, fun z hzH hxz ↦ by_contra fun hne ↦ hall z hzH hne hxz⟩
      obtain ⟨w₂, hw₂H, hw2ne, hxw₂⟩ := hother
      by_cases hw₂B' : w₂ ∈ B'
      · obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_B' v.val (hRB' v.property) w₂ hw₂B' hw2ne.symm
        exact ⟨v.val, hRH v.property, w₂, hw₂H, hx₁.2.1, hxw₂, Q, hQ, hQH, hQp⟩
      · obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_cross v.val (hRB' v.property) w₂ ⟨hw₂H, hw₂B'⟩
        exact ⟨v.val, hRH v.property, w₂, hw₂H, hx₁.2.1, hxw₂, Q, hQ, hQH, hQp⟩
    have hpair_o : ∀ x₁ ∈ X_o, ∀ x₂ ∈ X \ X_o,
        ∃ w₁ ∈ H, ∃ w₂ ∈ H, G.Adj x₁ w₁ ∧ G.Adj x₂ w₂ ∧
          ∃ Q : G.Walk w₁ w₂, Q.IsPath ∧ (∀ z ∈ Q.support, z ∈ H) ∧ p ≤ Q.length + 1 := by
      intro x₁ hx₁ x₂ ⟨hx₂X, hx₂no⟩
      obtain ⟨_, w₁, hw₁H, hxw₁⟩ := Walk.mem_cycleAttachSet_iff.mp (hXo_sub hx₁)
      have hw₁nB' : w₁ ∉ B' := fun h ↦ hx₁.2 w₁ h hxw₁
      have hex₂ : ∃ w₂ ∈ B', G.Adj x₂ w₂ := by
        by_contra! hall; exact hx₂no ⟨hx₂X, hall⟩
      obtain ⟨w₂, hw₂B', hxw₂⟩ := hex₂
      obtain ⟨Q, hQ, hQH, hQp⟩ := hpath_cross w₂ hw₂B' w₁ ⟨hw₁H, hw₁nB'⟩
      exact ⟨w₁, hw₁H, w₂, hB'H hw₂B', hxw₁, hxw₂, Q.reverse, hQ.reverse,
        fun z hz ↦ hQH z (by simpa using hz), by simpa using hQp⟩
    let ι := ↑R ⊕ { _u : Unit // X_o.Nonempty }
    have hcard_ι : Fintype.card ι = R.ncard + e_out := by
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Fintype.card_subtype]
      dsimp only [e_out]; split_ifs with ho <;> simp [ho]
    have hq'_eq_ι : X_m.ncard + Fintype.card ι = q' := by rw [hcard_ι]; omega
    refine false_of_isMinCompLongestCycle_of_goodPartition (ι := ι) ht1 htough hn_lt hmin
      (X_sh := X_m) (A := Sum.elim (fun v : ↑R ↦ X_v v.val) (fun _ ↦ X_o))
      hXm_sub (fun i ↦ by cases i with | inl v => exact hXv_sub v.val | inr _ => exact hXo_sub)
      (fun i ↦ by cases i with | inl v => exact v.property.2 | inr h => exact h.property)
      (fun i j hne ↦ by
        rcases i with v₁ | h₁ <;> rcases j with v₂ | h₂
        · exact hdisj_R v₁.property v₂.property fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        · exact hdisj_v_o v₁.val v₁.property
        · exact (hdisj_v_o v₂.val v₂.property).symm
        · exact absurd (congrArg Sum.inr (Subsingleton.elim h₁ h₂)) hne)
      (fun i ↦ by cases i with | inl v => exact hdisj_m_v v.val | inr _ => exact hdisj_m_o)
      (by rw [hq'_eq_ι]; exact hq'_ge_r) (by omega) (by rw [hq'_eq_ι]; exact hph)
      (fun x₁ hx₁ x₂ hx₂ _ ↦ by rw [hq'_eq_ι]; exact hpair_m x₁ hx₁ x₂ hx₂)
      (fun i x₁ hx₁ x₂ hx₂ ↦ by
        rw [hq'_eq_ι]
        cases i with
        | inl v => exact hpair_v v x₁ x₂ hx₁ hx₂
        | inr _ => exact hpair_o x₁ hx₁ x₂ hx₂)
  · -- Subcase B2.1: `B' = R`
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hB'R
    exact bbhv_case_endblock_three_eq ht1 htough hn_lt hmin hq_ge' hq_le' (B := B) (B' := B')
      (X_m := X_m) (R := R) (X_o := X_o) (X_v := X_v) hB'B hB'H hRB'
      hB'_card hB'2 hh3 hB'_nb (fun _ hx ↦ hx.2) (fun _ _ hx ↦ hx.2) (fun _ hv ↦ hv.2)
      (fun _ hx ↦ hx.2) hX_part hq_eq_sum hsum_ge_R hB'R

end CaseAnalysis

/-- **Bauer–Broersma–van den Heuvel–Veldman theorem for `1 ≤ t`**: every `t`-tough finite simple
graph (`1 ≤ t`) on `3 ≤ Fintype.card V` vertices satisfying
`(Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)` is Hamiltonian. -/
theorem isHamiltonian_of_one_le_isTough_of_div_sub_one_lt_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℝ} (ht1 : 1 ≤ t) (hn : 3 ≤ Fintype.card V) (htough : G.IsTough t)
    (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsHamiltonian := by
  classical
  by_contra hnot
  have hn_lt : (Fintype.card V : ℝ) < (t + 1) * ((G.minDegree : ℝ) + 1) := by
    have h1 : (Fintype.card V : ℝ) / (t + 1) < (G.minDegree : ℝ) + 1 := by linarith
    rwa [div_lt_iff₀ (by linarith), mul_comm] at h1
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    subst htop
    exact hnot (isHamiltonian_of_ore hn fun _ _ huv hna ↦ absurd huv hna)
  have hconn : G.IsVertexConnected ⌈2 * t⌉₊ := htough.isVertexConnected_ceil_two_mul hne_top
  have hceil2 : 2 ≤ ⌈2 * t⌉₊ := by
    have : (2 : ℝ) ≤ (⌈2 * t⌉₊ : ℝ) := (by linarith : (2 : ℝ) ≤ 2 * t).trans (Nat.le_ceil _)
    exact_mod_cast this
  have hconn2 : G.IsVertexConnected 2 := hconn.anti (by exact_mod_cast hceil2)
  have hcyc : ∃ (u : V) (c : G.Walk u u), c.IsCycle :=
    exists_isCycle_of_isVertexConnected_two hconn2
  obtain ⟨u, c, K, hmin⟩ := exists_isMinCompLongestCycle hcyc hnot
  set H := c.componentVerts K
  set X := c.cycleAttachSet H
  obtain ⟨hc, hmax, _⟩ := isMinCompLongestCycle_iff.mp hmin
  have hdisj : Disjoint H {x | x ∈ c.support} := c.disjoint_componentVerts_support K
  have hdisjHX : Disjoint H X := hdisj.mono_right (c.cycleAttachSet_subset_support H)
  obtain ⟨u₀, hu₀H⟩ := c.nonempty_componentVerts K
  obtain ⟨y, hy_supp, hy_notX⟩ := hc.exists_mem_support_notMem_cycleAttachSet hmax hdisj
    (c.preconnected_induce_componentVerts K)
  have hy_notH : y ∉ H := Set.disjoint_right.mp hdisj hy_supp
  have hq_ge_ceil : ⌈2 * t⌉₊ ≤ X.ncard :=
    ceil_two_mul_le_ncard_of_boundary hconn (A := H) (S := X) hu₀H
      (Set.disjoint_left.mp hdisjHX hu₀H) hy_notH hy_notX
      (fun v hv w hadj ↦ adj_mem_componentVerts_union_cycleAttachSet hv hadj)
  have hq_ge : 2 * t ≤ (X.ncard : ℝ) := (Nat.le_ceil (2 * t)).trans (by exact_mod_cast hq_ge_ceil)
  have hq2 : 2 ≤ X.ncard := by omega
  have hI_indep : G.IsIndepSet (insert u₀ (c.cycleSucc '' X)) :=
    hc.isIndepSet_insert_image_cycleSucc_cycleAttachSet hmax hdisj
      (c.preconnected_induce_componentVerts K) hu₀H
  have hI_card : (insert u₀ (c.cycleSucc '' X)).ncard = X.ncard + 1 :=
    hc.ncard_insert_image_cycleSucc_cycleAttachSet hdisj hu₀H
  have hq_le : X.ncard ≤ G.minDegree - 1 := by
    have hmul := htough.mul_ncard_le_natCard_of_isIndepSet hI_indep (by omega)
    rw [hI_card, Nat.card_eq_fintype_card] at hmul
    have hlt : ((X.ncard + 1 : ℕ) : ℝ) < (G.minDegree : ℝ) + 1 := by
      have hpos : (0 : ℝ) < t + 1 := by linarith
      nlinarith
    have hnat : X.ncard + 1 < G.minDegree + 1 := by exact_mod_cast hlt
    omega
  have hh2 : 2 ≤ H.ncard := by
    have hsub : G.neighborSet u₀ ⊆ (H \ {u₀}) ∪ X := fun z hz ↦ by
      rcases adj_mem_componentVerts_union_cycleAttachSet hu₀H hz with hzH | hzX
      · exact Or.inl ⟨hzH, hz.ne'⟩
      · exact Or.inr hzX
    have hdeg0 := minDegree_le_ncard_neighborSet G u₀
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have hHu₀ : (H \ {u₀}).ncard + 1 = H.ncard := Set.ncard_sdiff_singleton_add_one hu₀H
    omega
  by_cases hcut : ∃ x : ↑H, (G.induce H).IsCutVertex x
  · have hh3 : 3 ≤ H.ncard := by
      obtain ⟨x, hx⟩ := hcut
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx
      obtain ⟨a, b, hax, hbx, _, hall⟩ := hx
      have hab : a ≠ b := fun heq ↦ by
        subst heq
        have := hall Walk.nil
        simp only [Walk.support_nil, List.mem_singleton] at this
        exact hax this.symm
      have h3 : ({a, b, x} : Finset ↑H).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbx]
        · simp [hab, hax]
      have hle : ({a, b, x} : Finset ↑H).card ≤ Fintype.card ↑H := Finset.card_le_univ _
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hle
      omega
    have : Nonempty ↑H := (c.nonempty_componentVerts K).to_subtype
    have hH_conn : (G.induce H).Connected := ⟨c.preconnected_induce_componentVerts K⟩
    obtain ⟨Bstar, wstar, hBstar, hwstarB, hwstar_cut, _, ⟨vstar, hvstarB, hvstar_ne⟩, _,
        hBstar_nb, hcompl_conn⟩ :=
      exists_isEndblock_avoiding hH_conn hcut ⟨u₀, hu₀H⟩
    have hB_ge2 : 2 ≤ (Subtype.val '' Bstar : Set V).ncard := by
      rw [Set.ncard_image_of_injective Bstar Subtype.val_injective]
      have hsub : ({vstar, wstar} : Set ↑H) ⊆ Bstar := by
        intro z hz; rcases hz with rfl | rfl <;> assumption
      have hle := Set.ncard_le_ncard hsub
      rwa [Set.ncard_pair hvstar_ne] at hle
    by_cases hB2 : (Subtype.val '' Bstar : Set V).ncard = 2
    · have hB_eq : (Subtype.val '' Bstar : Set V) = {vstar.val, wstar.val} := by
        have hsub : ({vstar.val, wstar.val} : Set V) ⊆ Subtype.val '' Bstar := by
          intro z hz; rcases hz with rfl | rfl
          · exact ⟨vstar, hvstarB, rfl⟩
          · exact ⟨wstar, hwstarB, rfl⟩
        have hne : vstar.val ≠ wstar.val := fun h ↦ hvstar_ne (Subtype.ext h)
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne, hB2])).symm
      exact bbhv_case_endblock_two ht1 htough hconn hn_lt hmin hq_ge hq_le hh3
        vstar.property wstar.property (fun h ↦ hvstar_ne (Subtype.ext h)) fun z hzH hadj ↦ by
          have hzB : ⟨z, hzH⟩ ∈ Bstar := hBstar_nb vstar hvstarB hvstar_ne ⟨z, hzH⟩ hadj
          have hzmem : z ∈ ({vstar.val, wstar.val} : Set V) := by
            rw [← hB_eq]; exact ⟨⟨z, hzH⟩, hzB, rfl⟩
          exact hzmem.resolve_left hadj.ne'
    · exact bbhv_case_endblock_three ht1 htough hconn hn_lt hmin hq_ge hq_le
        hBstar hwstarB hwstar_cut hBstar_nb hcompl_conn (by omega)
  · push Not at hcut
    by_cases hh_eq2 : H.ncard = 2
    · exact bbhv_case_noCut_two ht1 htough hn_lt hmin hq_ge hq_le hh_eq2
    · exact bbhv_case_noCut_three ht1 htough hconn hn_lt hmin hq_le
        (show 3 ≤ H.ncard by omega) hcut

end SimpleGraph
