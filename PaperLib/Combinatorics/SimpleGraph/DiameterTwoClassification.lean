module

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.FieldTheory.Finite.GaloisField
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.DiameterTwoBalanced
public import PaperLib.Combinatorics.SimpleGraph.MobiusLadder
public import PaperLib.Combinatorics.SimpleGraph.NicelyDistanceBalanced
public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import PaperLib.Combinatorics.DistanceRegular.LocallyLinear
import PaperLib.Combinatorics.DistanceRegular.LocallyLinearClassification
import PaperLib.Combinatorics.DistanceRegular.LocallyPentagonal
import PaperLib.Combinatorics.SimpleGraph.CubicTriangleFree

/-!
# Classification of Diameter-Two Regular Nicely Distance-Balanced Graphs of Index Three

This module completes Kutnar and Miklavič's classification of finite regular nicely
distance-balanced simple graphs of diameter `2` with index `γ = 3`: every finite `k`-regular
simple graph `G` of diameter `2` is nicely distance-balanced with index `3` if and only if `G` is
isomorphic to `SimpleGraph.petersenGraph`, `SimpleGraph.petersenGraphᶜ`,
`SimpleGraph.completeEquipartiteGraph t 3` for some `2 ≤ t`, `SimpleGraph.mobiusLadderGraph 4`, or
`FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four`.

All theorems in this module hold under standard Lean axioms.

## Main declarations

- `classification_of_regular_diam_two_ndb_three`
- `SimpleGraph.diam_two_regular_isNicelyDistanceBalancedWith_three_iff`
-/

public section

namespace SimpleGraph

open scoped SimpleGraph Finset

/-! ### 0. Private Helpers -/

private lemma iso_ediam_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.ediam ≤ H.ediam :=
  ediam_le_of_edist_le fun u v ↦ (φ.edist_eq u v).symm.trans_le edist_le_ediam

private lemma iso_diam_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H) :
    G.diam = H.diam := by
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm (iso_ediam_le φ) (iso_ediam_le φ.symm)]

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  __ := φ.toEquiv
  map_rel_iff' := by simp [compl_adj, φ.injective.ne_iff, φ.map_rel_iff]

private def isoComplCompl {V : Type*} (G : SimpleGraph V) : G ≃g (Gᶜ)ᶜ where
  __ := Equiv.refl V
  map_rel_iff' := by simp

private lemma even_mul_card_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    2 ∣ k * Fintype.card V := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm] at hsum
  exact ⟨G.edgeFinset.card, hsum⟩

private lemma bipartite_edge_sum_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S T : Finset V) :
    ∑ x ∈ S, #(G.neighborFinset x ∩ T) = ∑ y ∈ T, #(G.neighborFinset y ∩ S) := by
  have hl : ∀ x, #(G.neighborFinset x ∩ T) = ∑ y ∈ T, if G.Adj x y then 1 else 0 := fun x ↦ by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext y; simp [and_comm]
  have hr : ∀ y, #(G.neighborFinset y ∩ S) = ∑ x ∈ S, if G.Adj x y then 1 else 0 := fun y ↦ by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x; simp [adj_comm, and_comm]
  simp_rw [hl, hr]
  exact Finset.sum_comm

private lemma card_compl_closedNbhd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k l : ℕ}
    (her : G.IsEdgeRegularWith (Fintype.card V) k l) (x : V) :
    #(Finset.univ \ insert x (G.neighborFinset x)) + (k + 1) = Fintype.card V := by
  have hx := G.notMem_neighborFinset_self x
  have hdeg := her.card_neighborFinset_eq x
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert x (G.neighborFinset x)))
  rw [Finset.card_insert_of_notMem hx, hdeg, Finset.card_univ] at h
  exact h

private lemma card_inter_le_of_notMem {α : Type*} [DecidableEq α] {N B : Finset α} {b : α}
    (hbB : b ∈ B) (hbN : b ∉ N) : #(N ∩ B) + 1 ≤ #B := by
  have hsub : N ∩ B ⊆ B.erase b := Finset.subset_erase.mpr
    ⟨Finset.inter_subset_right, fun h ↦ hbN (Finset.mem_inter.mp h).1⟩
  have := Finset.card_le_card hsub
  have := Finset.card_erase_add_one hbB
  omega

private lemma inter_eq_erase_of_card {α : Type*} [DecidableEq α] {N S : Finset α} {b : α}
    (hbS : b ∈ S) (hbN : b ∉ N) (hcard : #(N ∩ S) + 1 = #S) : N ∩ S = S.erase b := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr
    ⟨Finset.inter_subset_right, fun h ↦ hbN (Finset.mem_inter.mp h).1⟩) ?_
  have := Finset.card_erase_add_one hbS
  omega

private lemma card_inter_sdiff_of_subset {α : Type*} [DecidableEq α] {N A S : Finset α}
    (hS : S ⊆ A) : #(N ∩ S) + #(N ∩ (A \ S)) = #(N ∩ A) := by
  rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
    Finset.union_sdiff_of_subset hS]
  exact Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2

private lemma card_inter_le_two_of_subset_union {α : Type*} [DecidableEq α]
    {N A P₁ P₂ : Finset α} (hA : A ⊆ P₁ ∪ P₂) (h1 : #(N ∩ P₁) ≤ 1) (h2 : #(N ∩ P₂) ≤ 1) :
    #(N ∩ A) ≤ 2 := by
  have hsub : N ∩ A ⊆ (N ∩ P₁) ∪ (N ∩ P₂) := by
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_subset_inter_left hA
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

private lemma card_inter_nbhd_split {α : Type*} [Fintype α] [DecidableEq α]
    {N₀ N₁ A : Finset α} {x : α} (hx : x ∉ N₀) :
    #(N₀ ∩ N₁) = #(N₁ ∩ (N₀ ∩ A)) + #(N₀ ∩ (N₁ ∩ (Finset.univ \ insert x A))) := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext y
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, true_and, not_or]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨h1, h0, hyA⟩
      · exact Or.inr ⟨h0, h1, fun h ↦ hx (h ▸ h0), hyA⟩
    · rintro (⟨h1, h0, _⟩ | ⟨h0, h1, _⟩) <;> exact ⟨h0, h1⟩
  · exact Finset.disjoint_left.mpr fun y h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp (Finset.mem_inter.mp h1).2).2)

private lemma card_erase_erase_add_two {α : Type*} [DecidableEq α] {B : Finset α} {b₀ b₁ : α}
    (h0 : b₀ ∈ B) (h1 : b₁ ∈ B) (hne : b₀ ≠ b₁) : #((B.erase b₀).erase b₁) + 2 = #B := by
  have h1' : b₁ ∈ B.erase b₀ := Finset.mem_erase.mpr ⟨hne.symm, h1⟩
  have := Finset.card_erase_add_one h1'
  have := Finset.card_erase_add_one h0
  omega

private lemma exists_notMem_union_of_card {α : Type*} [Fintype α] [DecidableEq α]
    {N₁ N₂ : Finset α} (hlt : #N₁ + #N₂ < Fintype.card α + #(N₁ ∩ N₂)) :
    ∃ w : α, w ∉ N₁ ∪ N₂ := by
  have hcard := Finset.card_union_add_card_inter N₁ N₂
  have hlt' : #(N₁ ∪ N₂) < #(Finset.univ : Finset α) := by rw [Finset.card_univ]; omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
  exact ⟨w, hw⟩

private lemma neighbor_split_A_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k l : ℕ}
    (her : G.IsEdgeRegularWith (Fintype.card V) k l) {x b : V}
    (hb : b ∈ Finset.univ \ insert x (G.neighborFinset x)) :
    #(G.neighborFinset b ∩ G.neighborFinset x) +
      #(G.neighborFinset b ∩ (Finset.univ \ insert x (G.neighborFinset x))) = k := by
  have hx_not : x ∉ G.neighborFinset b := fun h ↦
    (Finset.mem_sdiff.mp hb).right (Finset.mem_insert_of_mem
      ((G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp h).symm))
  have hdeg := her.card_neighborFinset_eq b
  rw [← Finset.card_union_of_disjoint]
  · convert hdeg using 2; ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_insert, true_and, not_or]
    constructor
    · rintro (⟨hyb, _⟩ | ⟨hyb, _⟩) <;> exact hyb
    · intro hyb
      by_cases hyx : y ∈ G.neighborFinset x
      · exact Or.inl ⟨hyb, hyx⟩
      · exact Or.inr ⟨hyb, fun h ↦ hx_not (h ▸ hyb), hyx⟩
  · exact Finset.disjoint_left.mpr fun y h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).2)

private lemma card_neighborFinset_inter_sdiff_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (her : G.IsEdgeRegularWith (Fintype.card V) k (k - 3)) (x a : V)
    (ha : a ∈ G.neighborFinset x) :
    #(G.neighborFinset a ∩ (Finset.univ \ insert x (G.neighborFinset x))) = 2 := by
  have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp ha
  have hx_mem : x ∈ G.neighborFinset a := (G.mem_neighborFinset a x).mpr hxa.symm
  have hx_not : x ∉ G.neighborFinset x := G.notMem_neighborFinset_self x
  have hcardA := her.card_neighborFinset_inter_eq hxa
  have hdeg := her.card_neighborFinset_eq a
  have hpart : #(G.neighborFinset a ∩ insert x (G.neighborFinset x)) +
      #(G.neighborFinset a ∩ (Finset.univ \ insert x (G.neighborFinset x))) =
      #(G.neighborFinset a) := by
    rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.inter_univ]
    exact Finset.disjoint_left.mpr fun y h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hins : G.neighborFinset a ∩ insert x (G.neighborFinset x) =
      insert x (G.neighborFinset x ∩ G.neighborFinset a) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨ha', h⟩ ↦ h.elim (fun hy ↦ Or.inl hy) (fun hx' ↦ Or.inr ⟨hx', ha'⟩),
      fun h ↦ h.elim (fun hy ↦ ⟨hy ▸ hx_mem, Or.inl hy⟩) (fun ⟨hx', ha'⟩ ↦ ⟨ha', Or.inr hx'⟩)⟩
  have hxn : x ∉ G.neighborFinset x ∩ G.neighborFinset a := fun h ↦
    hx_not (Finset.mem_inter.mp h).1
  rw [hins, Finset.card_insert_of_notMem hxn, hcardA, hdeg] at hpart
  omega

private lemma sum_sdiff_inter_neighborFinset_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (her : G.IsEdgeRegularWith (Fintype.card V) k (k - 3)) (x : V) :
    ∑ b ∈ Finset.univ \ insert x (G.neighborFinset x),
      #(G.neighborFinset b ∩ G.neighborFinset x) = 2 * k := by
  rw [bipartite_edge_sum_eq,
    Finset.sum_congr rfl fun a ha ↦ card_neighborFinset_inter_sdiff_eq_two hk her x a ha,
    Finset.sum_const, her.card_neighborFinset_eq x, smul_eq_mul, mul_comm]

private lemma card_neighborFinset_inter_pos_of_diam_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hdiam : G.diam = 2)
    (x b : V) (hb : b ∈ Finset.univ \ insert x (G.neighborFinset x)) :
    1 ≤ #(G.neighborFinset b ∩ G.neighborFinset x) := by
  have : Nonempty V := ⟨x⟩
  have hb_not : b ∉ insert x (G.neighborFinset x) := (Finset.mem_sdiff.mp hb).2
  have hne : x ≠ b := fun h ↦ hb_not (h ▸ Finset.mem_insert_self _ _)
  have hna : ¬ G.Adj x b := fun h ↦
    hb_not (Finset.mem_insert_of_mem ((G.mem_neighborFinset x b).mpr h))
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hd_le : G.dist x b ≤ 2 := hdiam ▸ dist_le_diam hed
  have hd0 : G.dist x b ≠ 0 := (hconn x b).dist_eq_zero_iff.not.mpr hne
  have hd1 : G.dist x b ≠ 1 := dist_eq_one_iff_adj.not.mpr hna
  have hed2 : G.edist x b = 2 := by
    rw [← (hconn x b).coe_dist_eq_edist]
    exact congrArg Nat.cast (by omega : G.dist x b = 2)
  obtain ⟨-, -, a, hxa, hab⟩ := edist_eq_two_iff.mp hed2
  exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
    ⟨(G.mem_neighborFinset b a).mpr hab, (G.mem_neighborFinset x a).mpr hxa⟩⟩

private lemma card_neighborFinset_inter_sdiff_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k l : ℕ}
    (her : G.IsEdgeRegularWith (Fintype.card V) k l) (x b : V)
    (hb : b ∈ Finset.univ \ insert x (G.neighborFinset x)) :
    k + 1 - #(Finset.univ \ insert x (G.neighborFinset x)) ≤
      #(G.neighborFinset b ∩ G.neighborFinset x) := by
  have hsp := neighbor_split_A_B her hb
  have hle := card_inter_le_of_notMem hb (G.notMem_neighborFinset_self b)
  omega

/-! ### 1. Degree Case Analyses -/

private lemma case_k_eq_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hdiam : G.diam = 2)
    (her : G.IsEdgeRegularWith (Fintype.card V) 3 0) :
    Nonempty (G ≃g petersenGraph) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3)) ∨
      Nonempty (G ≃g mobiusLadderGraph 4) := by
  classical
  have htri : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    have hadj_xy : G.Adj x y := hs.isClique (by simp) (by simp) hxy
    have h0 := her.card_commonNeighbors_eq hadj_xy
    have hpos : 0 < Fintype.card (G.commonNeighbors x y) := Fintype.card_pos_iff.mpr
      ⟨⟨z, hs.isClique (by simp) (by simp) hxz, hs.isClique (by simp) (by simp) hyz⟩⟩
    omega
  have hle10 : Fintype.card V ≤ 10 := card_le_ten_of_cubic_diam_two hreg hdiam
  have heven : 2 ∣ 3 * Fintype.card V := even_mul_card_of_isRegularOfDegree hreg
  have hge6 : 6 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := her.nonempty
    have hA : #(G.neighborFinset v₀) = 3 := her.card_neighborFinset_eq v₀
    obtain ⟨a, ha⟩ : (G.neighborFinset v₀).Nonempty := Finset.card_pos.mp (by omega)
    have hAa := her.card_neighborFinset_eq a
    have hinter := her.card_neighborFinset_inter_eq ((G.mem_neighborFinset v₀ a).mp ha)
    have hunion := Finset.card_union_add_card_inter (G.neighborFinset v₀) (G.neighborFinset a)
    have hle := Finset.card_le_univ (G.neighborFinset v₀ ∪ G.neighborFinset a)
    omega
  have hcard : Fintype.card V = 6 ∨ Fintype.card V = 8 ∨ Fintype.card V = 10 := by omega
  rcases hcard with h6 | h8 | h10
  · exact Or.inr (Or.inl ⟨2, le_rfl,
      nonempty_iso_completeEquipartiteGraph_two_three_of_cubic_cliqueFree h6 hreg htri⟩)
  · exact Or.inr (Or.inr
      (nonempty_iso_mobiusLadderGraph_four_of_cubic_cliqueFree_diam_two h8 hreg htri hdiam))
  · exact Or.inl (nonempty_iso_petersenGraph_of_cubic_cliqueFree_diam_two h10 hreg htri hdiam)

private lemma case_k_eq_four {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdiam : G.diam = 2) (hdb : G.IsDistanceBalanced)
    (her : G.IsEdgeRegularWith (Fintype.card V) 4 1) :
    Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
      card_galoisField_three_two_mod_four) := by
  classical
  obtain ⟨x₀⟩ := her.nonempty
  let A := G.neighborFinset x₀
  let S₀ := insert x₀ A
  let B := Finset.univ \ S₀
  have hsum8 : ∑ b ∈ B, #(G.neighborFinset b ∩ A) = 8 :=
    sum_sdiff_inter_neighborFinset_eq_two_mul (by decide : 3 ≤ 4) her x₀
  have hge1 : ∀ b ∈ B, 1 ≤ #(G.neighborFinset b ∩ A) :=
    fun b hb ↦ card_neighborFinset_inter_pos_of_diam_eq_two hconn hdiam x₀ b hb
  obtain ⟨φ⟩ := her.nonempty_induce_neighborSet_iso_top_sum_top x₀
  let a₀ := (φ.symm (.inl 0)).val
  let a₁ := (φ.symm (.inl 1)).val
  let b₀ := (φ.symm (.inr 0)).val
  let b₁ := (φ.symm (.inr 1)).val
  have ha_adj : G.Adj a₀ a₁ := φ.symm.map_rel_iff.mpr (by simp)
  have hb_adj : G.Adj b₀ b₁ := φ.symm.map_rel_iff.mpr (by simp)
  have hx₀a₀ : G.Adj x₀ a₀ := (φ.symm (.inl 0)).property
  have hx₀a₁ : G.Adj x₀ a₁ := (φ.symm (.inl 1)).property
  have hx₀b₀ : G.Adj x₀ b₀ := (φ.symm (.inr 0)).property
  have hx₀b₁ : G.Adj x₀ b₁ := (φ.symm (.inr 1)).property
  have hAcov : A ⊆ ({a₀, a₁} : Finset V) ∪ {b₀, b₁} := fun z hz ↦ by
    let z' : G.neighborSet x₀ := ⟨z, (G.mem_neighborFinset x₀ z).mp hz⟩
    have hz_eq : z = (φ.symm (φ z')).val := congrArg Subtype.val (φ.symm_apply_apply z').symm
    rw [hz_eq]
    rcases φ z' with i | i <;> fin_cases i <;> simp [a₀, a₁, b₀, b₁]
  have hle2 : ∀ b ∈ B, #(G.neighborFinset b ∩ A) ≤ 2 := fun b hb ↦ by
    have hbx₀ : b ≠ x₀ := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ Finset.mem_insert_self _ _)
    have hpair_le : ∀ u v : V, G.Adj u v → G.Adj x₀ u → G.Adj x₀ v →
        #(G.neighborFinset b ∩ {u, v}) ≤ 1 := fun u v huv hxu hxv ↦
      Finset.card_le_one.mpr fun p hp q hq ↦ by
        by_contra hpq
        have hp_mem : p = u ∨ p = v := by simpa using (Finset.mem_inter.mp hp).2
        have hq_mem : q = u ∨ q = v := by simpa using (Finset.mem_inter.mp hq).2
        have hpair : G.Adj b u ∧ G.Adj b v := by
          rcases hp_mem with rfl | rfl <;> rcases hq_mem with rfl | rfl
          · exact False.elim (hpq rfl)
          · exact ⟨(G.mem_neighborFinset b p).mp (Finset.mem_inter.mp hp).1,
              (G.mem_neighborFinset b q).mp (Finset.mem_inter.mp hq).1⟩
          · exact ⟨(G.mem_neighborFinset b q).mp (Finset.mem_inter.mp hq).1,
              (G.mem_neighborFinset b p).mp (Finset.mem_inter.mp hp).1⟩
          · exact False.elim (hpq rfl)
        have hsub : Subsingleton (G.commonNeighbors u v) :=
          Fintype.card_le_one_iff_subsingleton.mp (her.card_commonNeighbors_eq huv).le
        exact hbx₀ (congrArg Subtype.val
          (Subsingleton.elim (⟨b, hpair.1.symm, hpair.2.symm⟩ : G.commonNeighbors u v)
            ⟨x₀, hxu.symm, hxv.symm⟩))
    exact card_inter_le_two_of_subset_union hAcov (hpair_le a₀ a₁ ha_adj hx₀a₀ hx₀a₁)
      (hpair_le b₀ b₁ hb_adj hx₀b₀ hx₀b₁)
  have hB_ge4 : 4 ≤ #B := by
    have hsum_le : 8 ≤ #B * 2 := by simpa [hsum8] using Finset.sum_le_sum hle2
    omega
  have hB_le8 : #B ≤ 8 := by simpa [hsum8] using Finset.sum_le_sum hge1
  have hB_card := card_compl_closedNbhd her x₀
  have hdvd : 3 ∣ Fintype.card V := three_dvd_card_of_isEdgeRegularWith_four_one her
  have hcard : Fintype.card V = 9 ∨ Fintype.card V = 12 := by
    dsimp only [B, S₀, A] at hB_ge4 hB_le8; omega
  rcases hcard with h9 | h12
  · obtain ⟨ψ⟩ := nonempty_iso_top_boxProd_top_of_isEdgeRegularWith_nine_four_one (h9 ▸ her)
    obtain ⟨χ⟩ := nonempty_iso_top_boxProd_top_paleyGraph_nine
    exact ⟨ψ.trans χ⟩
  · rcases nonempty_iso_lineGraph_twelve_four_one (h12 ▸ her) with hψ | hψ
    · obtain ⟨ψ⟩ := hψ
      have hdeq := iso_diam_eq ψ
      rw [hdiam, diam_lineGraph_hypercubeGraph_three] at hdeq
      omega
    · obtain ⟨ψ⟩ := hψ
      exact absurd (ψ.isDistanceBalanced_iff.mpr hdb)
        not_isDistanceBalanced_lineGraph_mobiusLadderGraph_four

private lemma case_k_ge_six_cardB_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 6 ≤ k)
    (her : G.IsEdgeRegularWith (Fintype.card V) k (k - 3)) (hcard : Fintype.card V = k + 3) :
    ∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3) := by
  classical
  have hB_card_all : ∀ w : V, (Finset.univ \ insert w (G.neighborFinset w)).card = 2 := fun w ↦ by
    have := card_compl_closedNbhd her w; omega
  have hnbhd_eq : ∀ v b : V, ¬ G.Adj v b → G.neighborFinset b = G.neighborFinset v := by
    intro v b hvb
    by_cases hbv : b = v
    · exact hbv ▸ rfl
    · let A := G.neighborFinset v
      let B := Finset.univ \ insert v A
      have hB_card : #B = 2 := hB_card_all v
      have hbB : b ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ by
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hbv rfl
        · exact hvb ((G.mem_neighborFinset v b).mp h')⟩
      have hA_sub : A ⊆ G.neighborFinset b := fun a ha ↦ by
        have h2 := card_neighborFinset_inter_sdiff_eq_two (by omega : 3 ≤ k) her v a ha
        have heqB : G.neighborFinset a ∩ B = B :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, hB_card])
        have hb_mem := heqB ▸ hbB
        exact (G.mem_neighborFinset b a).mpr ((G.mem_neighborFinset a b).mp
          (Finset.mem_inter.mp hb_mem).1).symm
      exact (Finset.eq_of_subset_of_card_le hA_sub
        (by rw [her.card_neighborFinset_eq v, her.card_neighborFinset_eq b])).symm
  have hcm : G.IsCompleteMultipartite := ⟨fun x y z hxy hyz hxz ↦
    hyz ((G.mem_neighborFinset y z).mp (hnbhd_eq x y hxy ▸ (G.mem_neighborFinset x z).mpr hxz))⟩
  let s : Setoid V := hcm.setoid
  let Q := Quotient s
  let t := Fintype.card Q
  have hclass_card : ∀ v : V, (Finset.univ.filter fun u : V ↦ s.r v u).card = 3 := fun v ↦ by
    let B := Finset.univ \ insert v (G.neighborFinset v)
    have heq : (Finset.univ.filter fun u : V ↦ s.r v u) = insert v B := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
      have huB : u ∈ B ↔ u ≠ v ∧ ¬ G.Adj v u := by simp [B, G.mem_neighborFinset, not_or]
      change ¬ G.Adj v u ↔ u = v ∨ u ∈ B
      rw [huB]
      exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ⟨hne, h⟩,
        fun h ↦ h.elim (fun heq ↦ heq ▸ G.loopless.irrefl v) And.right⟩
    have hvB : v ∉ B := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    rw [heq, Finset.card_insert_of_notMem hvB, hB_card_all v]
  have hfib_card : ∀ c : Q, Fintype.card {u : V // Quotient.mk s u = c} = 3 := fun c ↦ by
    have heq : {u : V // Quotient.mk s u = c} ≃
        {u : V // u ∈ Finset.univ.filter fun u : V ↦ s.r c.out u} :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, Quotient.eq.mp ((Quotient.out_eq c).trans hu.symm)⟩⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, (Quotient.eq.mpr
          ((Finset.mem_filter.mp hu).2)).symm.trans (Quotient.out_eq c)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, hclass_card c.out]
  let eQ : Fin t ≃ Q := (Fintype.equivFin Q).symm
  let eF : ∀ c : Q, Fin 3 ≃ {u : V // Quotient.mk s u = c} :=
    fun c ↦ (Fintype.equivFinOfCardEq (hfib_card c)).symm
  let f : Fin t × Fin 3 → V := fun p ↦ (eF (eQ p.1) p.2).val
  have hmk_f : ∀ i j, Quotient.mk s (f (i, j)) = eQ i := fun i j ↦ (eF (eQ i) j).property
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hi : i₁ = i₂ := eQ.injective <| by
      calc eQ i₁ = Quotient.mk s (f (i₁, j₁)) := (hmk_f i₁ j₁).symm
        _ = Quotient.mk s (f (i₂, j₂)) := congrArg (Quotient.mk s) heq
        _ = eQ i₂ := hmk_f i₂ j₂
    subst hi
    exact Prod.ext rfl ((eF (eQ i₁)).injective (Subtype.ext heq))
  have hf_surj : Function.Surjective f := fun v ↦ by
    let i := eQ.symm (Quotient.mk s v)
    let j := (eF (eQ i)).symm ⟨v, (eQ.apply_symm_apply _).symm⟩
    exact ⟨(i, j), congrArg Subtype.val ((eF (eQ i)).apply_symm_apply _)⟩
  let e : Fin t × Fin 3 ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hiso : completeEquipartiteGraph t 3 ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        change G.Adj (f (i₁, j₁)) (f (i₂, j₂)) ↔
          (completeEquipartiteGraph t 3).Adj (i₁, j₁) (i₂, j₂)
        rw [completeEquipartiteGraph_adj]
        have hsr : G.Adj (f (i₁, j₁)) (f (i₂, j₂)) ↔ ¬ s.r (f (i₁, j₁)) (f (i₂, j₂)) :=
          not_not.symm
        have hq : ∀ x y : V, s.r x y ↔ Quotient.mk s x = Quotient.mk s y :=
          fun _ _ ↦ Quotient.eq.symm
        rw [hsr, hq, hmk_f, hmk_f, eQ.injective.eq_iff] }
  have hcard_prod : t * 3 = Fintype.card V := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  exact ⟨t, by omega, ⟨hiso.symm⟩⟩

private lemma case_k_ge_six_cardB_ge_three_six_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (her : G.IsEdgeRegularWith (Fintype.card V) 6 3) (hcard11 : Fintype.card V = 11) : False := by
  classical
  obtain ⟨x₀⟩ := her.nonempty
  let A := G.neighborFinset x₀
  let B := Finset.univ \ insert x₀ A
  have hB_card : #B = 4 := by have := card_compl_closedNbhd her x₀; dsimp only [B, A]; omega
  have haB_two : ∀ a ∈ A, #(G.neighborFinset a ∩ B) = 2 := fun a ha ↦
    card_neighborFinset_inter_sdiff_eq_two (by decide : 3 ≤ 6) her x₀ a ha
  have hsum12 : ∑ b ∈ B, #(G.neighborFinset b ∩ A) = 12 :=
    sum_sdiff_inter_neighborFinset_eq_two_mul (by decide : 3 ≤ 6) her x₀
  have hx₀_not : ∀ b ∈ B, x₀ ∉ G.neighborFinset b := fun b hb h ↦
    (Finset.mem_sdiff.mp hb).right (Finset.mem_insert_of_mem
      ((G.mem_neighborFinset x₀ b).mpr ((G.mem_neighborFinset b x₀).mp h).symm))
  have hb_card_le3 : ∀ b ∈ B, #(G.neighborFinset b ∩ A) ≥ 3 := fun b hb ↦ by
    have hsp := neighbor_split_A_B her hb
    have hle := card_inter_le_of_notMem hb (G.notMem_neighborFinset_self b)
    dsimp only [B, A] at hB_card hle ⊢; omega
  have hb_eq3 : ∀ b ∈ B, #(G.neighborFinset b ∩ A) = 3 := fun b hb ↦ by
    by_contra hne
    have hgt := Finset.sum_lt_sum hb_card_le3 ⟨b, hb, by have := hb_card_le3 b hb; omega⟩
    rw [Finset.sum_const, hB_card, smul_eq_mul, hsum12] at hgt
    omega
  have hB_clique : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → G.Adj b₁ b₂ := fun b₁ hb₁ b₂ hb₂ hne ↦ by
    have hsp := neighbor_split_A_B her hb₁
    have h3 := hb_eq3 b₁ hb₁
    have heq : G.neighborFinset b₁ ∩ B = B.erase b₁ :=
      inter_eq_erase_of_card hb₁ (G.notMem_neighborFinset_self b₁)
        (by dsimp only [B, A] at *; omega)
    exact (G.mem_neighborFinset b₁ b₂).mp
      (Finset.mem_inter.mp (heq ▸ Finset.mem_erase.mpr ⟨hne.symm, hb₂⟩)).left
  have hS_clique : ∀ b ∈ B, ∀ a₁ ∈ G.neighborFinset b ∩ A, ∀ a₂ ∈ G.neighborFinset b ∩ A,
      a₁ ≠ a₂ → G.Adj a₁ a₂ := fun b hb a₁ ha₁ a₂ ha₂ hne ↦ by
    let S := G.neighborFinset b ∩ A
    have ha₁b : G.Adj a₁ b := ((G.mem_neighborFinset b a₁).mp (Finset.mem_inter.mp ha₁).left).symm
    have hcn3 := her.card_neighborFinset_inter_eq ha₁b.symm
    have hsp := card_inter_nbhd_split (N₀ := G.neighborFinset b) (N₁ := G.neighborFinset a₁)
      (A := A) (hx₀_not b hb)
    have hleB := card_inter_le_of_notMem (N := G.neighborFinset b)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a₁ b).mpr ha₁b, hb⟩)
      (G.notMem_neighborFinset_self b)
    have hleS := card_inter_le_of_notMem (N := G.neighborFinset a₁) ha₁
      (G.notMem_neighborFinset_self a₁)
    have h2 := haB_two a₁ (Finset.mem_inter.mp ha₁).right
    have h3 := hb_eq3 b hb
    have heq_S : G.neighborFinset a₁ ∩ S = S.erase a₁ :=
      inter_eq_erase_of_card ha₁ (G.notMem_neighborFinset_self a₁)
        (by dsimp only [S, B, A] at *; omega)
    exact (G.mem_neighborFinset a₁ a₂).mp
      (Finset.mem_inter.mp (heq_S ▸ Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩)).left
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by rw [hB_card]; decide)
  obtain ⟨b₁, hb₁_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hb₀, hB_card]; decide : 0 < #(B.erase b₀))
  have hb₁_ne : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).left
  have hb₁ : b₁ ∈ B := Finset.mem_of_mem_erase hb₁_er
  let S₀ := G.neighborFinset b₀ ∩ A
  let A' := A \ S₀
  have hS₀_sub : S₀ ⊆ A := Finset.inter_subset_right
  have ha_degA' : ∀ a ∈ S₀, #(G.neighborFinset a ∩ A') = 1 := fun a ha ↦ by
    have hcn_A : #(G.neighborFinset a ∩ A) = 3 := by
      rw [Finset.inter_comm]
      exact her.card_neighborFinset_inter_eq ((G.mem_neighborFinset x₀ a).mp (hS₀_sub ha))
    have hsub_S₀ : S₀.erase a ⊆ G.neighborFinset a ∩ S₀ := fun z hz ↦ Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset a z).mpr (hS_clique b₀ hb₀ a ha z (Finset.mem_of_mem_erase hz)
        (Finset.mem_erase.mp hz).left.symm), Finset.mem_of_mem_erase hz⟩
    have hge2 : 2 ≤ #(G.neighborFinset a ∩ S₀) := by
      have h := Finset.card_le_card hsub_S₀
      rwa [Finset.card_erase_of_mem ha, hb_eq3 b₀ hb₀] at h
    have hle2 := card_inter_le_of_notMem (N := G.neighborFinset a) ha
      (G.notMem_neighborFinset_self a)
    have hsp := card_inter_sdiff_of_subset (N := G.neighborFinset a) hS₀_sub
    have h3 := hb_eq3 b₀ hb₀
    dsimp only [A', S₀] at *; omega
  have hadj01 : G.Adj b₀ b₁ := hB_clique b₀ hb₀ b₁ hb₁ hb₁_ne.symm
  have hcn01 := her.card_neighborFinset_inter_eq hadj01
  have hB_cn : #((B.erase b₀).erase b₁) = 2 := by
    have := card_erase_erase_add_two hb₀ hb₁ hb₁_ne.symm; omega
  have hB_sub_cn : (B.erase b₀).erase b₁ ⊆ G.neighborFinset b₀ ∩ (G.neighborFinset b₁ ∩ B) :=
    fun z hz ↦ by
      obtain ⟨hz1, hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hz0, hzB⟩ := Finset.mem_erase.mp hz'
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₀ z).mpr (hB_clique b₀ hb₀ z hzB hz0.symm),
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b₁ z).mpr (hB_clique b₁ hb₁ z hzB hz1.symm),
          hzB⟩⟩
  have hcnB_sub : G.neighborFinset b₀ ∩ (G.neighborFinset b₁ ∩ B) ⊆ (B.erase b₀).erase b₁ :=
    fun z hz ↦ by
      obtain ⟨hz₀, hz₁B⟩ := Finset.mem_inter.mp hz
      obtain ⟨hz₁, hzB⟩ := Finset.mem_inter.mp hz₁B
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset b₁ z).mp hz₁).ne.symm,
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset b₀ z).mp hz₀).ne.symm, hzB⟩⟩
  have hcard_b1S₀ : #(G.neighborFinset b₁ ∩ S₀) = 1 := by
    have hsp := card_inter_nbhd_split (N₀ := G.neighborFinset b₀) (N₁ := G.neighborFinset b₁)
      (A := A) (hx₀_not b₀ hb₀)
    have heq := Finset.Subset.antisymm hcnB_sub hB_sub_cn
    dsimp only [S₀, B, A] at hsp hB_cn heq ⊢
    rw [heq] at hsp; omega
  obtain ⟨a₁, ha₁_eq⟩ := Finset.card_eq_one.mp hcard_b1S₀
  have ha₁_mem : a₁ ∈ G.neighborFinset b₁ ∩ S₀ := ha₁_eq ▸ Finset.mem_singleton_self a₁
  have ha₁_S₀ : a₁ ∈ S₀ := (Finset.mem_inter.mp ha₁_mem).right
  have ha₁_b1A : a₁ ∈ G.neighborFinset b₁ ∩ A :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha₁_mem).left, hS₀_sub ha₁_S₀⟩
  have hcard_b1A' : #(G.neighborFinset b₁ ∩ A') = 2 := by
    have hsp := card_inter_sdiff_of_subset (N := G.neighborFinset b₁) hS₀_sub
    have h3 := hb_eq3 b₁ hb₁
    dsimp only [A']; omega
  have hsub_a1 : G.neighborFinset b₁ ∩ A' ⊆ G.neighborFinset a₁ ∩ A' := fun z hz ↦ by
    have hzA' := (Finset.mem_inter.mp hz).right
    have hza₁ : a₁ ≠ z := fun h ↦ (Finset.mem_sdiff.mp hzA').right (h ▸ ha₁_S₀)
    have hz_b1A : z ∈ G.neighborFinset b₁ ∩ A :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).left, (Finset.mem_sdiff.mp hzA').left⟩
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset a₁ z).mpr (hS_clique b₁ hb₁ a₁ ha₁_b1A z hz_b1A hza₁), hzA'⟩
  have hle_a1 := (Finset.card_le_card hsub_a1).trans_eq (ha_degA' a₁ ha₁_S₀)
  omega

private lemma case_k_ge_six_cardB_ge_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdiam : G.diam = 2)
    (hreg : G.IsRegularOfDegree k) (hk : 6 ≤ k)
    (her : G.IsEdgeRegularWith (Fintype.card V) k (k - 3)) (hcard : k + 4 ≤ Fintype.card V) :
    Nonempty (G ≃g petersenGraphᶜ) := by
  classical
  obtain ⟨x₀⟩ := her.nonempty
  let A := G.neighborFinset x₀
  let B := Finset.univ \ insert x₀ A
  have hB_card : #B = Fintype.card V - (k + 1) := by
    have := card_compl_closedNbhd her x₀; dsimp only [B, A]; omega
  have hB_ge3 : 3 ≤ #B := by omega
  have hsum := sum_sdiff_inter_neighborFinset_eq_two_mul (by omega : 3 ≤ k) her x₀
  have hlb : ∀ b ∈ B, k - 3 ≤ #(G.neighborFinset b ∩ A) := fun b hb ↦ by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (card_neighborFinset_inter_pos_of_diam_eq_two hconn hdiam x₀ b hb)
    have haA : a ∈ A := (Finset.mem_inter.mp ha).right
    have hba : G.Adj b a := (G.mem_neighborFinset b a).mp (Finset.mem_inter.mp ha).left
    have hcn := her.card_neighborFinset_inter_eq hba
    have hx₀_not : x₀ ∉ G.neighborFinset b := fun h ↦
      (Finset.mem_sdiff.mp hb).right (Finset.mem_insert_of_mem
        ((G.mem_neighborFinset x₀ b).mpr ((G.mem_neighborFinset b x₀).mp h).symm))
    have hsp := card_inter_nbhd_split (N₀ := G.neighborFinset b) (N₁ := G.neighborFinset a)
      (A := A) hx₀_not
    have hle1 := card_inter_le_of_notMem (N := G.neighborFinset a) ha
      (G.notMem_neighborFinset_self a)
    have hle2 := card_inter_le_of_notMem (N := G.neighborFinset b)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a b).mpr hba.symm, hb⟩)
      (G.notMem_neighborFinset_self b)
    have h2 := card_neighborFinset_inter_sdiff_eq_two (by omega : 3 ≤ k) her x₀ a haA
    dsimp only [B, A] at *; omega
  have hmul : #B * (k - 3) ≤ 2 * k := by
    have hle_sum : ∑ _b ∈ B, (k - 3) ≤ 2 * k := by rw [← hsum]; exact Finset.sum_le_sum hlb
    rwa [Finset.sum_const, smul_eq_mul] at hle_sum
  have hk_le9 : k ≤ 9 := by
    have h3 : 3 * (k - 3) ≤ #B * (k - 3) := Nat.mul_le_mul_right _ hB_ge3
    omega
  have heven := even_mul_card_of_isRegularOfDegree hreg
  interval_cases k
  · have hB_cases : #B = 3 ∨ #B = 4 := by
      have : #B ≤ 4 := by nlinarith
      omega
    rcases hB_cases with hB3 | hB4
    · have hcard10 : Fintype.card V = 10 := by omega
      have hreg_c : Gᶜ.IsRegularOfDegree 3 := by simpa [hcard10] using hreg.compl
      have htri_c : Gᶜ.CliqueFree 3 := by
        intro s hs
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
        let Ax := G.neighborFinset x
        let Bx := Finset.univ \ insert x Ax
        have hBx_card : #Bx = 3 := by
          have := card_compl_closedNbhd her x; dsimp only [Bx, Ax]; omega
        have hmem_Bx : ∀ w, x ≠ w → Gᶜ.Adj x w → w ∈ Bx := fun w hxw hadj ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h ↦ by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hxw rfl
            · exact (compl_adj _ _ _).mp hadj |>.right ((G.mem_neighborFinset x w).mp h')⟩
        have hy_Bx : y ∈ Bx := hmem_Bx y hxy (hs.isClique (by simp) (by simp) hxy)
        have hz_Bx : z ∈ Bx := hmem_Bx z hxz (hs.isClique (by simp) (by simp) hxz)
        have hsum_x : ∑ b ∈ Bx, #(G.neighborFinset b ∩ Ax) = 12 :=
          sum_sdiff_inter_neighborFinset_eq_two_mul (by decide : 3 ≤ 6) her x
        have hb_ge4 : ∀ b ∈ Bx, 4 ≤ #(G.neighborFinset b ∩ Ax) := fun b hb ↦ by
          have h := card_neighborFinset_inter_sdiff_ge her x b hb
          dsimp only [Bx, Ax] at hBx_card; rw [hBx_card] at h; omega
        have hy_eq4 : #(G.neighborFinset y ∩ Ax) = 4 := by
          by_contra hne
          have hgt := Finset.sum_lt_sum hb_ge4 ⟨y, hy_Bx, by have := hb_ge4 y hy_Bx; omega⟩
          rw [Finset.sum_const, hBx_card, smul_eq_mul, hsum_x] at hgt; omega
        have hy_Bx_eq : G.neighborFinset y ∩ Bx = Bx.erase y := by
          have hsp := neighbor_split_A_B her hy_Bx
          exact inter_eq_erase_of_card hy_Bx (G.notMem_neighborFinset_self y)
            (by dsimp only [Bx, Ax] at *; omega)
        have hyz_adj : G.Adj y z := (G.mem_neighborFinset y z).mp
          (Finset.mem_inter.mp (hy_Bx_eq ▸ Finset.mem_erase.mpr ⟨hyz.symm, hz_Bx⟩)).left
        exact (compl_adj _ _ _).mp (hs.isClique (by simp) (by simp) hyz) |>.right hyz_adj
      have hdiam_c : Gᶜ.diam = 2 := by
        have hed_le : Gᶜ.ediam ≤ 2 := ediam_le_of_edist_le fun u v ↦ by
          by_cases huv : u = v
          · rw [huv, edist_self]; exact OrderBot.bot_le _
          · by_cases hadj : Gᶜ.Adj u v
            · exact (edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
            · have huv_G : G.Adj u v :=
                not_not.mp (not_and.mp ((compl_adj _ _ _).not.mp hadj) huv)
              obtain ⟨w, hw⟩ := exists_notMem_union_of_card (N₁ := G.neighborFinset u)
                (N₂ := G.neighborFinset v) (by
                  rw [her.card_neighborFinset_eq u, her.card_neighborFinset_eq v,
                    her.card_neighborFinset_inter_eq huv_G, hcard10]; decide)
              have hc1 : Gᶜ.Adj u w := (compl_adj _ _ _).mpr
                ⟨fun h ↦ hw (h ▸ Finset.mem_union_right _
                  ((G.mem_neighborFinset v u).mpr huv_G.symm)),
                 fun h ↦ hw (Finset.mem_union_left _ ((G.mem_neighborFinset u w).mpr h))⟩
              have hc2 : Gᶜ.Adj w v := (compl_adj _ _ _).mpr
                ⟨fun h ↦ hw (h.symm ▸ Finset.mem_union_left _
                  ((G.mem_neighborFinset u v).mpr huv_G)),
                 fun h ↦ hw (Finset.mem_union_right _ ((G.mem_neighborFinset v w).mpr h.symm))⟩
              exact (Gᶜ.edist_triangle (v := w)).trans_eq
                (by rw [edist_eq_one_iff_adj.mpr hc1, edist_eq_one_iff_adj.mpr hc2]; rfl)
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [her.card_neighborFinset_eq x₀]; decide)
        have hxa : G.Adj x₀ a₀ := (G.mem_neighborFinset x₀ a₀).mp ha₀
        have hna : ¬ Gᶜ.Adj x₀ a₀ := fun h ↦ ((compl_adj _ _ _).mp h).2 hxa
        have hle2 : Gᶜ.edist x₀ a₀ ≤ 2 := edist_le_ediam.trans hed_le
        have hed2 : Gᶜ.edist x₀ a₀ = 2 := by
          cases hd : Gᶜ.edist x₀ a₀ with
          | top => simp [hd] at hle2
          | coe n =>
            have h0 : n ≠ 0 := fun hn ↦ hxa.ne (edist_eq_zero_iff.mp (by rw [hd, hn]; rfl))
            have h1 : n ≠ 1 := fun hn ↦ hna (edist_eq_one_iff_adj.mp (by rw [hd, hn]; rfl))
            have h2 : n ≤ 2 := Nat.cast_le.mp (hd ▸ hle2)
            exact congrArg Nat.cast (by omega : n = 2)
        have hed_eq : Gᶜ.ediam = 2 := le_antisymm hed_le (hed2 ▸ edist_le_ediam)
        rw [SimpleGraph.diam, hed_eq]; rfl
      obtain ⟨φ⟩ := nonempty_iso_petersenGraph_of_cubic_cliqueFree_diam_two hcard10 hreg_c
        htri_c hdiam_c
      exact ⟨(isoComplCompl G).trans (isoCompl φ)⟩
    · exact False.elim (case_k_ge_six_cardB_ge_three_six_four her (by omega))
  · have hB3 : #B = 3 := by nlinarith
    have hcard11 : Fintype.card V = 11 := by omega
    rw [hcard11] at heven
    omega
  · have hB3 : #B = 3 := by nlinarith
    have hge6 : ∀ b ∈ B, 6 ≤ #(G.neighborFinset b ∩ A) := fun b hb ↦ by
      have h := card_neighborFinset_inter_sdiff_ge her x₀ b hb
      dsimp only [B, A] at hB3
      rw [hB3] at h
      omega
    have hsum_ge : 18 ≤ 16 := by
      have h := Finset.sum_le_sum hge6
      rw [Finset.sum_const, hB3, smul_eq_mul, hsum] at h
      exact h
    omega
  · have hB3 : #B = 3 := by nlinarith
    have hcard13 : Fintype.card V = 13 := by omega
    rw [hcard13] at heven
    omega

/-! ### 2. Main Classification Theorems -/

/-- **Kutnar–Miklavič classification (forward direction)**: every finite regular simple graph `G`
of diameter `2` that is nicely distance-balanced with index `3` is isomorphic to one of the
Petersen graph, its complement, a complete equipartite graph `completeEquipartiteGraph t 3` with
`2 ≤ t`, the eight-vertex Möbius ladder `mobiusLadderGraph 4`, or the `9`-vertex Paley graph. -/
theorem classification_of_regular_diam_two_ndb_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 2)
    (hndb : G.IsNicelyDistanceBalancedWith 3) :
    Nonempty (G ≃g petersenGraph) ∨
      Nonempty (G ≃g petersenGraphᶜ) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3)) ∨
      Nonempty (G ≃g mobiusLadderGraph 4) ∨
      Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) := by
  classical
  obtain ⟨hk3, her⟩ := isEdgeRegularWith_of_diam_eq_two_of_isNicelyDistanceBalancedWith
    hdiam hreg hndb
  by_cases hk3_eq : k = 3
  · subst hk3_eq
    rcases case_k_eq_three hreg hdiam her with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · by_cases hk4_eq : k = 4
    · subst hk4_eq
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (case_k_eq_four hndb.connected hdiam hndb.isDistanceBalanced her))))
    · by_cases hk5_eq : k = 5
      · subst hk5_eq
        obtain ⟨_, ⟨φ⟩⟩ := nonempty_iso_icosahedronGraph_of_isEdgeRegularWith hndb.connected her
        have hdeq := iso_diam_eq φ
        rw [hdiam, diam_icosahedronGraph] at hdeq
        omega
      · have hk6 : 6 ≤ k := by omega
        obtain ⟨x₀⟩ := her.nonempty
        let A := G.neighborFinset x₀
        let B := Finset.univ \ insert x₀ A
        have hB_card := card_compl_closedNbhd her x₀
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
          (by rw [her.card_neighborFinset_eq x₀]; omega : 0 < #A)
        have ha₀_B := card_neighborFinset_inter_sdiff_eq_two hk3 her x₀ a₀ ha₀
        have hB_ge2 : 2 ≤ #B :=
          le_trans (le_of_eq ha₀_B.symm)
            (Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset a₀ ∩ B ⊆ B))
        by_cases hcard3 : Fintype.card V = k + 3
        · exact Or.inr (Or.inr (Or.inl (case_k_ge_six_cardB_eq_two hk6 her hcard3)))
        · have hk4_le : k + 4 ≤ Fintype.card V := by dsimp only [B, A] at hB_ge2; omega
          exact Or.inr (Or.inl (case_k_ge_six_cardB_ge_three hndb.connected hdiam hreg hk6 her
            hk4_le))

/-- **Kutnar–Miklavič classification**: a finite `k`-regular simple graph `G` of diameter `2` is
nicely distance-balanced with index `3` if and only if `G` is isomorphic to `petersenGraph`,
`petersenGraphᶜ`, `completeEquipartiteGraph t 3` for some `2 ≤ t`, `mobiusLadderGraph 4`, or
`FiniteField.paleyGraph (GaloisField 3 2) card_galoisField_three_two_mod_four`. -/
theorem diam_two_regular_isNicelyDistanceBalancedWith_three_iff
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hdiam : G.diam = 2) :
    G.IsNicelyDistanceBalancedWith 3 ↔
      Nonempty (G ≃g petersenGraph) ∨
      Nonempty (G ≃g petersenGraphᶜ) ∨
      (∃ t : ℕ, 2 ≤ t ∧ Nonempty (G ≃g completeEquipartiteGraph t 3)) ∨
      Nonempty (G ≃g mobiusLadderGraph 4) ∨
      Nonempty (G ≃g FiniteField.paleyGraph (GaloisField 3 2)
        card_galoisField_three_two_mod_four) := by
  refine ⟨classification_of_regular_diam_two_ndb_three
    hreg hdiam, ?_⟩
  rintro (h | h | ⟨t, ht, ⟨φ⟩⟩ | h | h)
  · obtain ⟨φ⟩ := h
    exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph
  · obtain ⟨φ⟩ := h
    exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_petersenGraph_compl
  · exact φ.isNicelyDistanceBalancedWith_iff.mp
      (isNicelyDistanceBalancedWith_completeEquipartiteGraph_three ht)
  · obtain ⟨φ⟩ := h
    exact φ.isNicelyDistanceBalancedWith_iff.mp
      isNicelyDistanceBalancedWith_mobiusLadderGraph_four
  · obtain ⟨φ⟩ := h
    exact φ.isNicelyDistanceBalancedWith_iff.mp isNicelyDistanceBalancedWith_paleyGraph_nine

end SimpleGraph
