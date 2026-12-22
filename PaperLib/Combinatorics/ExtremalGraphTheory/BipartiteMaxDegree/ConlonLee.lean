module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteMaxDegree.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Conlon–Lee Bound for $C_4$-Free Bipartite Graphs of Right Degree Two

This module proves the Conlon–Lee (2021, Theorem 1.3) sub-`3 / 2` extremal bound for finite
`C_4`-free bipartite graphs `H` whose right part `B` has maximum degree at most `2`, together with
concrete `C_6` non-vacuity and `K_{2,2}` `C_4`-freeness sharpness witnesses under standard Lean
axioms.

## Main declarations

* `SimpleGraph.exists_const_delta_extremalNumber_le_of_bipartite_maxDegree_two_free_cycleGraph_four`
* `SimpleGraph.isBipartiteWith_cycleGraph_six_maxDegree_two_free_cycleGraph_four`
* `SimpleGraph.not_exists_const_delta_extremalNumber_le_completeBipartiteGraph_two_two`

## References

* Dheer Noal Desai, *Spectral Turán problems for intersecting even cycles*, arXiv:2303.15635
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace SimpleGraph

/-! ### 1. Conlon–Lee Degree-2 `C_4`-Free Extremal Bound -/

section ConlonLee

private lemma card_eq_add_of_isBipartiteWith_union {W : Type*} [Fintype W] {H : SimpleGraph W}
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) : Fintype.card W = #A + #B := by
  classical
  have huniv : A ∪ B = Finset.univ := by
    ext w; have hw : w ∈ (A : Set W) ∪ (B : Set W) := hcov.symm ▸ Set.mem_univ w; simpa using hw
  rw [← Finset.card_univ, ← huniv,
    Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hBip.disjoint)]

private lemma mem_right_of_not_mem_left {W : Type*} {A B : Finset W}
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) {y : W} (hy : y ∉ A) : y ∈ B :=
  ((Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y)).resolve_left hy

private lemma card_edgeFinset_induce_erase_add_deg {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : G.induce ((S.erase x : Finset V) : Set V) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦
        ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [e.card_edgeFinset_eq, ← card_edgeFinset_induce_compl_singleton]
    exact congrArg Finset.card (by ext a; simp)
  rw [h1, card_edgeFinset_deleteIncidenceSet]
  have hle : (G.induce (S : Set V)).degree ⟨x, hx⟩ ≤ (G.induce (S : Set V)).edgeFinset.card := by
    rw [← card_incidenceFinset_eq_degree]
    exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)
  exact Nat.sub_add_cancel hle

private lemma exists_induce_minDegree_ge_card_edgeFinset_ge {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (h : d * Fintype.card V < G.edgeFinset.card) :
    ∃ V' : Finset V, V'.Nonempty ∧ (∀ v : V', d + 1 ≤ (G.induce (V' : Set V)).degree v) ∧
      G.edgeFinset.card ≤ (G.induce (V' : Set V)).edgeFinset.card + d * Fintype.card V := by
  classical
  have hrec : ∀ (U : Finset V),
      G.edgeFinset.card ≤ (G.induce (U : Set V)).edgeFinset.card + d * (Fintype.card V - U.card) →
      ∃ V' ⊆ U, V'.Nonempty ∧ (∀ v : V', d + 1 ≤ (G.induce (V' : Set V)).degree v) ∧
        G.edgeFinset.card ≤ (G.induce (V' : Set V)).edgeFinset.card + d * Fintype.card V := by
    intro U hU_inv
    induction hk : U.card using Nat.strongRecOn generalizing U with
    | ind k ih =>
      by_cases hUne : U.Nonempty
      · by_cases hall : ∀ v : U, d + 1 ≤ (G.induce (U : Set V)).degree v
        · exact ⟨U, Subset.rfl, hUne, hall, hU_inv.trans
            (Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.sub_le _ _)) _)⟩
        · push Not at hall; obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
          have hcard : (U.erase v).card = U.card - 1 := card_erase_of_mem hv
          have hpos : 1 ≤ U.card := card_pos.mpr hUne
          have hU_le : U.card ≤ Fintype.card V := card_le_univ U
          have hsplit := card_edgeFinset_induce_erase_add_deg G U hv
          have hinv' : G.edgeFinset.card ≤
              (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card +
                d * (Fintype.card V - (U.erase v).card) := by
            rw [show Fintype.card V - (U.erase v).card = (Fintype.card V - U.card) + 1 by omega,
              Nat.mul_add_one]; omega
          obtain ⟨V', hV'U, hV'ne, hV'deg, hV'e⟩ :=
            ih (U.erase v).card (by omega) (U.erase v) hinv' rfl
          exact ⟨V', hV'U.trans (erase_subset v U), hV'ne, hV'deg, hV'e⟩
      · rw [not_nonempty_iff_eq_empty] at hUne; subst hUne
        have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
          ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
        rw [hempty, card_empty, card_empty, Nat.sub_zero, zero_add] at hU_inv; omega
  let e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
    { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  obtain ⟨V', _, hne, hdeg, hedge⟩ := hrec Finset.univ (by
    rw [card_univ, Nat.sub_self, mul_zero, add_zero, e.card_edgeFinset_eq])
  exact ⟨V', hne, hdeg, hedge⟩

private lemma card_nonedges_ge_of_cliqueFree {X : Type*} [DecidableEq X]
    (F : SimpleGraph X) [DecidableRel F.Adj] {a : ℕ} (ha : 2 ≤ a) {S : Finset X}
    (hfree : ∀ R ⊆ S, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F.Adj u v) (hSa : a ≤ #S) :
    (#S : ℝ) ^ 2 ≤ 2 * (a : ℝ) ^ 2 *
      (#((S.powersetCard 2).filter fun p ↦ ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ F.Adj u v) : ℝ) := by
  let nonedges := (S.powersetCard 2).filter fun p ↦ ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ F.Adj u v
  have hsum_ge : (#S).choose a ≤ ∑ R ∈ S.powersetCard a, #(nonedges.filter fun p ↦ p ⊆ R) := by
    rw [← card_powersetCard]; calc #(S.powersetCard a) = ∑ _ ∈ S.powersetCard a, 1 := by simp
      _ ≤ ∑ R ∈ S.powersetCard a, #(nonedges.filter fun p ↦ p ⊆ R) := by
          refine Finset.sum_le_sum fun R hR ↦ Finset.card_pos.mpr ?_
          obtain ⟨hRS, hRa⟩ := mem_powersetCard.mp hR
          obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hfree R hRS hRa
          exact ⟨{u, v}, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset (hRS hu) (singleton_subset_iff.mpr (hRS hv)), card_pair huv⟩,
            u, by simp, v, by simp, huv, hnadj⟩,
            insert_subset hu (singleton_subset_iff.mpr hv)⟩⟩
  have hfiber : ∀ p ∈ nonedges, #((S.powersetCard a).filter fun R ↦ p ⊆ R) =
      (#S - 2).choose (a - 2) := fun p hp ↦ by
    have hpS : p ⊆ S := (mem_powersetCard.mp (mem_filter.mp hp).1).1
    have hp2 : #p = 2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have hcard_sdiff : #(S \ p) = #S - 2 := by
      have := Finset.card_sdiff_add_card_eq_card hpS; omega
    rw [← hcard_sdiff, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun R _ ↦ R \ p)
      (fun R hR ↦ mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff
        (mem_powersetCard.mp (mem_filter.mp hR).1).1 Subset.rfl, by
        have := Finset.card_sdiff_add_card_eq_card (mem_filter.mp hR).2
        have := (mem_powersetCard.mp (mem_filter.mp hR).1).2; omega⟩)
      (fun R₁ hR₁ R₂ hR₂ heq ↦ by
        rw [← Finset.sdiff_union_of_subset (mem_filter.mp hR₁).2,
          ← Finset.sdiff_union_of_subset (mem_filter.mp hR₂).2, heq])
      (fun T hT ↦ ⟨T ∪ p, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨Finset.union_subset ((mem_powersetCard.mp hT).1.trans sdiff_subset) hpS, by
          have hdisj := disjoint_of_subset_left (mem_powersetCard.mp hT).1 disjoint_sdiff_self_left
          have hT2 := (mem_powersetCard.mp hT).2
          rw [Finset.card_union_of_disjoint hdisj, hT2, hp2]; omega⟩,
        Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right
        (disjoint_of_subset_left (mem_powersetCard.mp hT).1 disjoint_sdiff_self_left)⟩)
  have hcomb : (#S).choose a ≤ #nonedges * (#S - 2).choose (a - 2) := by
    calc (#S).choose a ≤ ∑ R ∈ S.powersetCard a, #(nonedges.filter fun p ↦ p ⊆ R) := hsum_ge
      _ = ∑ p ∈ nonedges, #((S.powersetCard a).filter fun R ↦ p ⊆ R) := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = #nonedges * (#S - 2).choose (a - 2) := by
          rw [Finset.sum_congr rfl hfiber]; simp
  have hid : (#S).choose a * (a * (a - 1)) = #S * (#S - 1) * (#S - 2).choose (a - 2) := by
    have hfac : a.factorial = a * (a - 1) * (a - 2).factorial := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ,
        show a - 1 = (a - 2) + 1 by omega, Nat.factorial_succ]
      rw [show a - 2 + 1 = a - 1 by omega, show a - 1 + 1 = a by omega]; ring
    have hd_rel : (#S).descFactorial a = #S * (#S - 1) * (#S - 2).descFactorial (a - 2) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, show #S = (#S - 1) + 1 by omega,
        Nat.succ_descFactorial_succ, show a - 1 = (a - 2) + 1 by omega,
        show #S - 1 = (#S - 2) + 1 by omega, Nat.succ_descFactorial_succ]
      rw [show #S - 2 + 1 = #S - 1 by omega, show #S - 1 + 1 = #S by omega]; ring
    refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (a - 2)) ?_
    calc (a - 2).factorial * ((#S).choose a * (a * (a - 1)))
        = a.factorial * (#S).choose a := by rw [hfac]; ring
      _ = (#S).descFactorial a := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ = #S * (#S - 1) * (#S - 2).descFactorial (a - 2) := hd_rel
      _ = (a - 2).factorial * (#S * (#S - 1) * (#S - 2).choose (a - 2)) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  have hmul_le : #S * (#S - 1) * (#S - 2).choose (a - 2) ≤
      #nonedges * a * (a - 1) * (#S - 2).choose (a - 2) := by
    rw [← hid]; exact (Nat.mul_le_mul_right (a * (a - 1)) hcomb).trans_eq (by ring)
  have hnat_le := Nat.le_of_mul_le_mul_right hmul_le (Nat.choose_pos (by omega))
  have hfinal : #S ^ 2 ≤ 2 * a ^ 2 * #nonedges := by
    calc #S ^ 2 = #S * #S := sq #S
      _ ≤ #S * (2 * (#S - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (#S * (#S - 1)) := by ring
      _ ≤ 2 * (#nonedges * a * (a - 1)) := Nat.mul_le_mul_left 2 hnat_le
      _ ≤ 2 * (#nonedges * a * a) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.sub_le a 1))
      _ = 2 * a ^ 2 * #nonedges := by ring
  exact_mod_cast hfinal

private lemma card_tgt_of_deg_le_one {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G' : SimpleGraph V} [DecidableRel G'.Adj] {m : ℕ}
    (hne : Nonempty V) (hdeg : ∀ v : V, m ≤ G'.degree v) (g : W → V) {y : W}
    (hy : H.degree y ≤ 1) :
    m ≤ #(Finset.univ.filter fun v : V ↦ ∀ x ∈ H.neighborFinset y, G'.Adj (g x) v) := by
  have hc : #(H.neighborFinset y) ≤ 1 := (H.card_neighborFinset_eq_degree y).symm ▸ hy
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · have hemp : H.neighborFinset y = ∅ := Finset.card_eq_zero.mp h0
    simp only [hemp, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_univ]
    obtain ⟨v⟩ := hne
    exact (hdeg v).trans (by rw [← G'.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _)
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have heq : (Finset.univ.filter fun v : V ↦ ∀ z ∈ H.neighborFinset y, G'.Adj (g z) v) =
        G'.neighborFinset (g x) := by
      ext v; simp [hx, G'.mem_neighborFinset, G'.adj_comm]
    rw [heq, G'.card_neighborFinset_eq_degree]; exact hdeg (g x)

private lemma embed_from_heavy_clique {W V : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) (hdeg : ∀ y ∈ B, H.degree y ≤ 2)
    {V' : Finset V} (hV'ne : V'.Nonempty)
    (hV'deg : ∀ v : V', #A + #B ≤ (G.induce (V' : Set V)).degree v)
    {Y : Finset V'} {G₁ : SimpleGraph V'} [DecidableRel G₁.Adj]
    (hG₁le : G₁ ≤ G.induce (V' : Set V)) {U : Finset V'} (hUa : #U = #A)
    (hheavy : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      #A + #B ≤ #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y)) : H ⊑ G := by
  classical
  have hW_card := card_eq_add_of_isBipartiteWith_union hBip hcov
  obtain ⟨φA⟩ : Nonempty (A ≃ U) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]; exact hUa.symm
  obtain ⟨v₀, hv₀⟩ := hV'ne
  let g₀ : W → V' := fun w ↦ if hw : w ∈ A then (φA ⟨w, hw⟩).val else ⟨v₀, hv₀⟩
  have hcopy : H ⊑ G.induce (V' : Set V) := greedy_extend_bipartite_copy A g₀
    (fun x hx y hy hxy ↦ by
      simp only [g₀, mem_coe.mp hx, mem_coe.mp hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (φA.injective (Subtype.ext hxy)))
    (fun u hu v hv huv ↦ absurd (hBip.mem_of_mem_adj (mem_coe.mp hu) huv)
      (Set.disjoint_left.mp hBip.disjoint (mem_coe.mp hv)))
    (fun y hy x hxy ↦ hBip.mem_of_mem_adj' (mem_right_of_not_mem_left hcov hy) hxy)
    (fun y hy ↦ by
      have hyB : y ∈ B := mem_right_of_not_mem_left hcov hy; rw [hW_card]
      rcases Nat.lt_or_eq_of_le (hdeg y hyB) with hle1 | h2
      · have hy1 : H.degree y ≤ 1 := by omega
        exact (card_tgt_of_deg_le_one (H := H) (G' := G.induce (V' : Set V))
          ⟨⟨v₀, hv₀⟩⟩ hV'deg g₀ (y := y) hy1).trans
          (Finset.card_le_card fun v hv ↦ by simpa using hv)
      · obtain ⟨x₁, x₂, hx12, hN⟩ := Finset.card_eq_two.mp
          ((H.card_neighborFinset_eq_degree y).trans h2)
        have hx₁A : x₁ ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x₁).mp
          (hN.symm ▸ Finset.mem_insert_self _ _)).symm
        have hx₂A : x₂ ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x₂).mp
          (hN.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).symm
        have hne_u : g₀ x₁ ≠ g₀ x₂ := fun heq ↦ by
          simp only [g₀, hx₁A, hx₂A, ↓reduceDIte] at heq
          exact hx12 (congrArg Subtype.val (φA.injective (Subtype.ext heq)))
        refine (hheavy (g₀ x₁) (by simp [g₀, hx₁A]) (g₀ x₂) (by simp [g₀, hx₂A]) hne_u).trans
          (Finset.card_le_card fun v hv ↦ ?_)
        obtain ⟨_, hv1, hv2⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨Finset.mem_univ v, fun z hz ↦ ?_⟩
        rw [hN, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hG₁le hv1
        · exact hG₁le hv2)
  exact hcopy.trans ⟨Copy.induce G (V' : Set V)⟩

private lemma sum_deg_sq_le_two_mul_a_sq_mul_L_mul_card_nonedges {V' : Type*}
    [DecidableEq V'] (G₁ F_heavy : SimpleGraph V') [DecidableRel G₁.Adj]
    [DecidableRel F_heavy.Adj] {X Y S T : Finset V'} {a L : ℕ} (ha : 2 ≤ a)
    (hSX : S ⊆ X) (hTY : T ⊆ Y)
    (hfree : ∀ R ⊆ X, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F_heavy.Adj u v)
    (hheavy : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
      #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ L) :
    let P := (S.powersetCard 2).filter fun p ↦
      (∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ F_heavy.Adj u v) ∧ ∃ y ∈ T, ∀ x ∈ p, G₁.Adj x y
    ∑ y ∈ T.filter (fun y ↦ a ≤ #(S.filter fun x ↦ G₁.Adj x y)),
        (#(S.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 ≤
      2 * (a : ℝ) ^ 2 * (L : ℝ) * (#P : ℝ) := by
  intro P
  set Ta := T.filter fun y ↦ a ≤ #(S.filter fun x ↦ G₁.Adj x y)
  have hterm : ∀ y ∈ Ta, (#(S.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 ≤
      2 * (a : ℝ) ^ 2 * (#(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) : ℝ) := fun y hy ↦ by
    have hfilt : ((S.filter fun x ↦ G₁.Adj x y).powersetCard 2).filter
        (fun p ↦ ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ F_heavy.Adj u v) =
        P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y := by
      ext p; simp only [mem_filter, mem_powersetCard, subset_iff, P]
      exact ⟨fun ⟨⟨hpS, hp2⟩, hex⟩ ↦ ⟨⟨⟨fun x hx ↦ (hpS hx).1, hp2⟩,
        hex, y, (mem_filter.mp hy).1, fun x hx ↦ (hpS hx).2⟩, fun x hx ↦ (hpS hx).2⟩,
        fun ⟨⟨⟨hpS, hp2⟩, hex, _⟩, hpadj⟩ ↦ ⟨⟨fun x hx ↦ ⟨hpS hx, hpadj x hx⟩, hp2⟩, hex⟩⟩
    rw [← hfilt]
    exact card_nonedges_ge_of_cliqueFree F_heavy ha
      (fun R hR ↦ hfree R (hR.trans ((filter_subset _ _).trans hSX))) (mem_filter.mp hy).2
  have hswap : ∑ y ∈ Ta, #(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) =
      ∑ p ∈ P, #(Ta.filter fun y ↦ ∀ x ∈ p, G₁.Adj x y) := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hfiber : ∀ p ∈ P, #(Ta.filter fun y ↦ ∀ x ∈ p, G₁.Adj x y) ≤ L := fun p hp ↦ by
    obtain ⟨hpS, ⟨u, hu, v, hv, huv, hnadj⟩, _⟩ := mem_filter.mp hp
    refine (Finset.card_le_card fun y hy ↦ mem_filter.mpr
      ⟨hTY (mem_filter.mp (mem_filter.mp hy).1).1,
        (mem_filter.mp hy).2 u hu, (mem_filter.mp hy).2 v hv⟩).trans
      (hheavy u (hSX ((mem_powersetCard.mp hpS).1 hu))
        v (hSX ((mem_powersetCard.mp hpS).1 hv)) huv hnadj)
  have hsum_P_nat : ∑ y ∈ Ta, #(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) ≤ L * #P := by
    rw [hswap]
    exact (Finset.sum_le_sum hfiber).trans (by simp [mul_comm])
  have hsum_P : (∑ y ∈ Ta, (#(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) : ℝ)) ≤
      (L : ℝ) * (#P : ℝ) := by exact_mod_cast hsum_P_nat
  calc ∑ y ∈ Ta, (#(S.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2
      ≤ ∑ y ∈ Ta, 2 * (a : ℝ) ^ 2 * (#(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = 2 * (a : ℝ) ^ 2 * ∑ y ∈ Ta, (#(P.filter fun p ↦ ∀ x ∈ p, G₁.Adj x y) : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (a : ℝ) ^ 2 * ((L : ℝ) * (#P : ℝ)) := mul_le_mul_of_nonneg_left hsum_P (by positivity)
    _ = 2 * (a : ℝ) ^ 2 * (L : ℝ) * (#P : ℝ) := by ring

private lemma filter_choose_two_card_le {V' : Type*} (S : Finset V') {n : ℕ} (hSn : #S ≤ n)
    (Q : Finset V' → Prop) {inst : DecidablePred Q} :
    (#(@Finset.filter _ Q inst (S.powersetCard 2)) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 : #(@Finset.filter _ Q inst (S.powersetCard 2)) ≤ (#S).choose 2 := by
    simpa [Finset.card_powersetCard] using
      Finset.card_le_card (@Finset.filter_subset _ Q inst (S.powersetCard 2))
  have h3 : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ 2).trans (by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h4 : (2 : ℝ) * (#(@Finset.filter _ Q inst (S.powersetCard 2)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (h1.trans (Nat.choose_le_choose 2 hSn))).trans h3
  linarith

private lemma sum_deg_yLow_ge_of_yHigh {V' : Type*} [Fintype V'] [DecidableEq V']
    (G₁ F_heavy : SimpleGraph V') [DecidableRel G₁.Adj]
    {X Y : Finset V'} (hG₁bip : G₁.IsBipartiteWith (X : Set V') (Y : Set V'))
    {a L n : ℕ} (ha : 2 ≤ a) (hL : 1 ≤ L) (hn : 1 ≤ n) (hXn : #X ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hfree : ∀ R ⊆ X, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F_heavy.Adj u v)
    (hheavy : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
      #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ L)
    (hG₁e : (ε / 4) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (#G₁.edgeFinset : ℝ)) :
    let K : ℝ := 32 * (a : ℝ) ^ 2 * (L : ℝ) / ε
    let Y_high := Y.filter fun y ↦ K * Real.sqrt (n : ℝ) ≤ (G₁.degree y : ℝ)
    (ε / 8) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ∑ y ∈ Y \ Y_high, (G₁.degree y : ℝ) := by
  classical
  intro K Y_high
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdeg_eq : ∀ y ∈ Y, X.filter (fun x ↦ G₁.Adj x y) = G₁.neighborFinset y := fun y hy ↦ by
    ext x; rw [mem_filter, G₁.mem_neighborFinset, G₁.adj_comm, and_iff_right_iff_imp]
    exact fun hadj ↦ hG₁bip.mem_of_mem_adj' (mem_coe.mp hy) hadj.symm
  have hY_high_a : ∀ y ∈ Y_high, a ≤ #(X.filter fun x ↦ G₁.Adj x y) := fun y hy ↦ by
    rw [hdeg_eq y (mem_filter.mp hy).1, G₁.card_neighborFinset_eq_degree]
    have ha2 : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    have h32 : 32 * (a : ℝ) ^ 2 * (L : ℝ) ≤ K :=
      (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (by positivity) hε1)
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
    have hK_le : (a : ℝ) ≤ K * Real.sqrt (n : ℝ) := by
      have ha_le_K : (a : ℝ) ≤ K := calc
        (a : ℝ) ≤ (a : ℝ) ^ 2 := ha2
        _ ≤ 32 * (a : ℝ) ^ 2 * 1 := by nlinarith
        _ ≤ 32 * (a : ℝ) ^ 2 * (L : ℝ) := by gcongr
        _ ≤ K := h32
      exact ha_le_K.trans (le_mul_of_one_le_right (by positivity) h1)
    exact_mod_cast hK_le.trans (mem_filter.mp hy).2
  have hsq_b := sum_deg_sq_le_two_mul_a_sq_mul_L_mul_card_nonedges G₁ F_heavy ha
    (T := Y_high) Subset.rfl (filter_subset _ Y) hfree hheavy
  rw [Finset.filter_eq_self.mpr hY_high_a] at hsq_b
  have hsum_sq : ∑ y ∈ Y_high, (G₁.degree y : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 * (L : ℝ) * (n : ℝ) ^ 2 := by
    calc ∑ y ∈ Y_high, (G₁.degree y : ℝ) ^ 2
        = ∑ y ∈ Y_high, (#(X.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 := Finset.sum_congr rfl
          fun y hy ↦ by rw [hdeg_eq y (mem_filter.mp hy).1, G₁.card_neighborFinset_eq_degree]
      _ ≤ 2 * (a : ℝ) ^ 2 * (L : ℝ) * ((n : ℝ) ^ 2 / 2) := hsq_b.trans
          (mul_le_mul_of_nonneg_left (filter_choose_two_card_le X hXn _) (by positivity))
      _ = (a : ℝ) ^ 2 * (L : ℝ) * (n : ℝ) ^ 2 := by ring
  have hK_sum : (K * Real.sqrt (n : ℝ)) * ∑ y ∈ Y_high, (G₁.degree y : ℝ) ≤
      (a : ℝ) ^ 2 * (L : ℝ) * (n : ℝ) ^ 2 := by
    calc (K * Real.sqrt (n : ℝ)) * ∑ y ∈ Y_high, (G₁.degree y : ℝ)
        = ∑ y ∈ Y_high, (K * Real.sqrt (n : ℝ)) * (G₁.degree y : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ y ∈ Y_high, (G₁.degree y : ℝ) ^ 2 := Finset.sum_le_sum fun y hy ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (mem_filter.mp hy).2 (Nat.cast_nonneg _)
      _ ≤ (a : ℝ) ^ 2 * (L : ℝ) * (n : ℝ) ^ 2 := hsum_sq
  have h_high_le : ∑ y ∈ Y_high, (G₁.degree y : ℝ) ≤ (ε / 32) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hsplit : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
        Real.rpow_one]
    have hid : (a : ℝ) ^ 2 * (L : ℝ) * (n : ℝ) ^ 2 =
        (K * Real.sqrt (n : ℝ)) * ((ε / 32) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [hsplit]; dsimp [K]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hε0.ne']; linarith [hsq]
    exact le_of_mul_le_mul_left (hK_sum.trans_eq hid) (by positivity)
  have hsum_all : ∑ y ∈ Y, (G₁.degree y : ℝ) = (#G₁.edgeFinset : ℝ) := by
    exact_mod_cast isBipartiteWith_sum_degrees_eq_card_edges' hG₁bip
  have hsplit_Y : ∑ y ∈ Y \ Y_high, (G₁.degree y : ℝ) + ∑ y ∈ Y_high, (G₁.degree y : ℝ) =
      ∑ y ∈ Y, (G₁.degree y : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset _ Y : Y_high ⊆ Y)]
  linarith

private lemma card_xPrime_ge {V' : Type*} [Fintype V']
    (G₁ F_heavy : SimpleGraph V') [DecidableRel G₁.Adj]
    {X Y Y_low : Finset V'} (hG₁bip : G₁.IsBipartiteWith (X : Set V') (Y : Set V'))
    (hYlow : Y_low ⊆ Y) {a L n : ℕ} (ha : 2 ≤ a) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (hXn : #X ≤ n) (hYn : #Y ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (h_thresh : (a : ℝ) ^ 2 * (n : ℝ) ≤ (ε ^ 2 / 512) * (n : ℝ) ^ 2)
    (hfree : ∀ R ⊆ X, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F_heavy.Adj u v)
    (hheavy : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
      #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ L)
    (h_eLow : (ε / 8) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ ∑ y ∈ Y_low, (G₁.degree y : ℝ)) :
    let X' := X.filter fun x ↦ (ε / 16) * Real.sqrt (n : ℝ) ≤ (#(Y_low.filter (G₁.Adj x)) : ℝ)
    (1 / (32 * (a : ℝ) * (L : ℝ))) * ε * (n : ℝ) ≤ (#X' : ℝ) := by
  classical
  intro X'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hswap : ∀ S : Finset V', ∑ x ∈ S, #(Y_low.filter (G₁.Adj x)) =
      ∑ y ∈ Y_low, #(S.filter fun x ↦ G₁.Adj x y) := fun S ↦ by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hsum_X : ∑ x ∈ X, (#(Y_low.filter (G₁.Adj x)) : ℝ) = ∑ y ∈ Y_low, (G₁.degree y : ℝ) := by
    exact_mod_cast (hswap X).trans (Finset.sum_congr rfl fun y hy ↦ by
      have heq : X.filter (fun x ↦ G₁.Adj x y) = G₁.neighborFinset y := by
        ext x; rw [mem_filter, G₁.mem_neighborFinset, G₁.adj_comm, and_iff_right_iff_imp]
        exact fun hadj ↦ hG₁bip.mem_of_mem_adj' (mem_coe.mp (hYlow hy)) hadj.symm
      rw [heq, G₁.card_neighborFinset_eq_degree])
  have hsplit_n : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos,
      Real.rpow_one]
  have hrest : ∑ x ∈ X \ X', (#(Y_low.filter (G₁.Adj x)) : ℝ) ≤
      (ε / 16) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    calc ∑ x ∈ X \ X', (#(Y_low.filter (G₁.Adj x)) : ℝ)
        ≤ ∑ _ ∈ X \ X', (ε / 16) * Real.sqrt (n : ℝ) := Finset.sum_le_sum fun x hx ↦
          le_of_lt (lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hx).2
            (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hge⟩))
      _ = (#(X \ X') : ℝ) * ((ε / 16) * Real.sqrt (n : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((ε / 16) * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_le_card sdiff_subset).trans hXn)) (by positivity)
      _ = (ε / 16) * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hsplit_n]; ring
  have hadd : ∑ x ∈ X', (#(Y_low.filter (G₁.Adj x)) : ℝ) +
      ∑ x ∈ X \ X', (#(Y_low.filter (G₁.Adj x)) : ℝ) =
      ∑ x ∈ X, (#(Y_low.filter (G₁.Adj x)) : ℝ) := by
    rw [add_comm]; exact_mod_cast Finset.sum_sdiff (filter_subset _ X)
  have hsum_X' : (ε / 16) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      ∑ y ∈ Y_low, (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) := by
    have hsum_eq : ∑ x ∈ X', (#(Y_low.filter (G₁.Adj x)) : ℝ) =
        ∑ y ∈ Y_low, (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ) := by exact_mod_cast hswap X'
    linarith
  let dX' : V' → ℝ := fun y ↦ (#(X'.filter fun x ↦ G₁.Adj x y) : ℝ)
  have hcs : (∑ y ∈ Y_low, dX' y) ^ 2 ≤ (#Y_low : ℝ) * ∑ y ∈ Y_low, (dX' y) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Y_low (fun _ ↦ (1 : ℝ)) dX'
  have hsq_b := sum_deg_sq_le_two_mul_a_sq_mul_L_mul_card_nonedges G₁ F_heavy ha
    (S := X') (filter_subset _ X) hYlow hfree hheavy
  have hbig : ∑ y ∈ Y_low.filter (fun y ↦ a ≤ #(X'.filter fun x ↦ G₁.Adj x y)), (dX' y) ^ 2 ≤
      (a : ℝ) ^ 2 * (L : ℝ) * (#X' : ℝ) ^ 2 := by
    calc _ ≤ 2 * (a : ℝ) ^ 2 * (L : ℝ) * _ := hsq_b
      _ ≤ 2 * (a : ℝ) ^ 2 * (L : ℝ) * ((#X' : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left
          (filter_choose_two_card_le X' le_rfl _) (by positivity)
      _ = _ := by ring
  have hsmall : ∑ y ∈ Y_low.filter (fun y ↦ ¬ a ≤ #(X'.filter fun x ↦ G₁.Adj x y)),
      (dX' y) ^ 2 ≤ (a : ℝ) ^ 2 * (n : ℝ) := by
    calc ∑ y ∈ Y_low.filter _, (dX' y) ^ 2
        ≤ ∑ _ ∈ Y_low.filter _, (a : ℝ) ^ 2 := Finset.sum_le_sum fun y hy ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by
            dsimp only [dX']
            exact_mod_cast (show #(X'.filter fun x ↦ G₁.Adj x y) < a by
              have := (mem_filter.mp hy).2; omega).le) 2
      _ ≤ (n : ℝ) * (a : ℝ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((Finset.card_le_card (filter_subset _ _)).trans
              ((Finset.card_le_card hYlow).trans hYn))) (by positivity)
      _ = (a : ℝ) ^ 2 * (n : ℝ) := by ring
  have hsum_sq : ∑ y ∈ Y_low, (dX' y) ^ 2 ≤
      (a : ℝ) ^ 2 * (L : ℝ) * (#X' : ℝ) ^ 2 + (a : ℝ) ^ 2 * (n : ℝ) := by
    have := Finset.sum_filter_add_sum_filter_not Y_low
      (fun y ↦ a ≤ #(X'.filter fun x ↦ G₁.Adj x y)) (fun y ↦ (dX' y) ^ 2)
    linarith
  have hlhs_sq : (ε ^ 2 / 256) * (n : ℝ) ^ 3 ≤ (∑ y ∈ Y_low, dX' y) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_X' 2
    have hn3 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [mul_pow, hn3] at h1; linarith
  have hrhs_sq : (#Y_low : ℝ) * ∑ y ∈ Y_low, (dX' y) ^ 2 ≤
      (n : ℝ) * ((a : ℝ) ^ 2 * (L : ℝ) * (#X' : ℝ) ^ 2 + (a : ℝ) ^ 2 * (n : ℝ)) :=
    mul_le_mul (by exact_mod_cast (Finset.card_le_card hYlow).trans hYn) hsum_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  have hcomb : (ε ^ 2 / 512) * (n : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 * (L : ℝ) * (#X' : ℝ) ^ 2 := by
    have : (ε ^ 2 / 256) * (n : ℝ) ^ 2 ≤
        (a : ℝ) ^ 2 * (L : ℝ) * (#X' : ℝ) ^ 2 + (a : ℝ) ^ 2 * (n : ℝ) := by
      nlinarith [hlhs_sq.trans (hcs.trans hrhs_sq)]
    linarith
  have hc₀_sq : (1 / (32 * (a : ℝ) * (L : ℝ))) ^ 2 * ((a : ℝ) ^ 2 * (L : ℝ)) ≤ 1 / 512 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have hL_ge : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    field_simp; nlinarith
  have hsq_c₀ : ((1 / (32 * (a : ℝ) * (L : ℝ))) * ε * (n : ℝ)) ^ 2 ≤ (#X' : ℝ) ^ 2 := by
    calc _ = ((1 / (32 * (a : ℝ) * (L : ℝ))) ^ 2 * ((a : ℝ) ^ 2 * (L : ℝ))) *
          ((ε ^ 2 * (n : ℝ) ^ 2) / ((a : ℝ) ^ 2 * (L : ℝ))) := by
          have : (a : ℝ) ^ 2 * (L : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ (1 / 512) * ((ε ^ 2 * (n : ℝ) ^ 2) / ((a : ℝ) ^ 2 * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right hc₀_sq (by positivity)
      _ = (ε ^ 2 / 512 * (n : ℝ) ^ 2) / ((a : ℝ) ^ 2 * (L : ℝ)) := by ring
      _ ≤ (#X' : ℝ) ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hsq_c₀

private lemma light_density {V' : Type*} [DecidableEq V']
    (G₁ F_heavy : SimpleGraph V') [DecidableRel G₁.Adj] [DecidableRel F_heavy.Adj]
    {X Y Y_low X' : Finset V'} (hX' : X' ⊆ X) (hYlow : Y_low ⊆ Y) {a L n : ℕ}
    (ha : 2 ≤ a) (hL : 1 ≤ L) (hn : 1 ≤ n) (hYn : #Y ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hX'_deg : ∀ x ∈ X', (ε / 16) * Real.sqrt (n : ℝ) ≤ (#(Y_low.filter (G₁.Adj x)) : ℝ))
    (hfree : ∀ R ⊆ X, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F_heavy.Adj u v)
    (hheavy : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
      #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ L) :
    let F_light : SimpleGraph V' :=
      { Adj := fun u v ↦ u ≠ v ∧ u ∈ X' ∧ v ∈ X' ∧
          1 ≤ #(Y_low.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ∧ ¬ F_heavy.Adj u v
        symm := ⟨fun _ _ ⟨hne, hu, hv, hc, hnf⟩ ↦ ⟨hne.symm, hv, hu, by
          simpa [and_comm] using hc, fun h ↦ hnf h.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
    ∀ Z ⊆ X', (64 * (a : ℝ) / ε) * Real.sqrt (n : ℝ) ≤ (#Z : ℝ) →
      2 * (ε ^ 2 / (2048 * (a : ℝ) ^ 2 * (L : ℝ))) * (#Z : ℝ) ^ 2 ≤
        ∑ u ∈ Z, (#(Z.filter (F_light.Adj u)) : ℝ) := by
  intro F_light Z hZX' hZ_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hZX : Z ⊆ X := hZX'.trans hX'
  have hsum_Z : (ε / 16) * (#Z : ℝ) * Real.sqrt (n : ℝ) ≤
      ∑ y ∈ Y_low, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := by
    have h1 : (ε / 16) * (#Z : ℝ) * Real.sqrt (n : ℝ) ≤
        ∑ x ∈ Z, (#(Y_low.filter (G₁.Adj x)) : ℝ) := by
      calc _ = ∑ _ ∈ Z, (ε / 16) * Real.sqrt (n : ℝ) := by simp [nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun x hx ↦ hX'_deg x (hZX' hx)
    refine h1.trans_eq ?_; exact_mod_cast (by simp_rw [Finset.card_filter]; exact Finset.sum_comm)
  let YZ := Y_low.filter fun y ↦ a ≤ #(Z.filter fun x ↦ G₁.Adj x y)
  have hrest_Z : ∑ y ∈ Y_low \ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ≤
      (ε / 32) * (#Z : ℝ) * Real.sqrt (n : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have han : (a : ℝ) * (n : ℝ) ≤ (ε / 32) * (#Z : ℝ) * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hZ_big
        (mul_nonneg (div_nonneg hε0.le (by norm_num : (0 : ℝ) ≤ 32)) (Real.sqrt_nonneg (n : ℝ)))
      calc (a : ℝ) * (n : ℝ) = (a : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsq]
        _ ≤ ((64 * (a : ℝ) / ε) * Real.sqrt (n : ℝ)) * (ε / 32 * Real.sqrt (n : ℝ)) := by
            field_simp [hε0.ne']; linarith
        _ ≤ (#Z : ℝ) * (ε / 32 * Real.sqrt (n : ℝ)) := hmul
        _ = (ε / 32) * (#Z : ℝ) * Real.sqrt (n : ℝ) := by ring
    calc ∑ y ∈ Y_low \ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ)
        ≤ ∑ _ ∈ Y_low \ YZ, (a : ℝ) := Finset.sum_le_sum fun y hy ↦ by
          exact_mod_cast (show #(Z.filter fun x ↦ G₁.Adj x y) < a by
            by_contra! hge; exact (Finset.mem_sdiff.mp hy).2
              (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hge⟩)).le
      _ ≤ (n : ℝ) * (a : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((Finset.card_le_card sdiff_subset).trans ((Finset.card_le_card hYlow).trans hYn)))
            (Nat.cast_nonneg _)
      _ ≤ (ε / 32) * (#Z : ℝ) * Real.sqrt (n : ℝ) := by linarith
  have hsum_YZ : (ε / 32) * (#Z : ℝ) * Real.sqrt (n : ℝ) ≤
      ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := by
    have hadd : ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) +
        ∑ y ∈ Y_low \ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) =
        ∑ y ∈ Y_low, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) := by
      rw [add_comm]; exact_mod_cast Finset.sum_sdiff (filter_subset _ Y_low)
    linarith
  have hcs_Z : (∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ)) ^ 2 ≤
      (#YZ : ℝ) * ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq YZ (fun _ ↦ (1 : ℝ))
      (fun y ↦ (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ))
  have hYZ_le : (#YZ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_card (filter_subset _ _)).trans
      ((Finset.card_le_card hYlow).trans hYn)
  have hsum_sq_Z : (ε ^ 2 / 1024) * (#Z : ℝ) ^ 2 ≤
      ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hsum_YZ 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le] at h1
    have h2 : (ε / 32) ^ 2 * (#Z : ℝ) ^ 2 * (n : ℝ) ≤
        (n : ℝ) * ∑ y ∈ YZ, (#(Z.filter fun x ↦ G₁.Adj x y) : ℝ) ^ 2 :=
      h1.trans (hcs_Z.trans (mul_le_mul_of_nonneg_right hYZ_le
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    nlinarith
  have hsq_bZ := sum_deg_sq_le_two_mul_a_sq_mul_L_mul_card_nonedges G₁ F_heavy ha hZX hYlow
    hfree hheavy
  let P := (Z.powersetCard 2).filter fun p ↦
    (∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ ¬ F_heavy.Adj u v) ∧ ∃ y ∈ Y_low, ∀ x ∈ p, G₁.Adj x y
  have hP_light : 2 * #P ≤ ∑ u ∈ Z, #(Z.filter (F_light.Adj u)) := by
    let pairOrd : Finset V' → Finset (V' × V') := fun p ↦ (p ×ˢ p).filter fun q ↦ q.1 ≠ q.2
    let Eord := (Z ×ˢ Z).filter fun q : V' × V' ↦ F_light.Adj q.1 q.2
    have hcard_p : ∀ p ∈ P, #(pairOrd p) = 2 := fun p hp ↦ by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hp).1).2
      have heq : pairOrd {u, v} = {(u, v), (v, u)} := by
        ext ⟨a, b⟩; simp [pairOrd]; grind
      rw [heq, Finset.card_pair (by simp [huv])]
    have hdisj : Set.PairwiseDisjoint (P : Set (Finset V')) pairOrd := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have hxy : x ≠ y := (mem_filter.mp h1).2
      have hs₁ := mem_product.mp (mem_filter.mp h1).1
      have hs₂ := mem_product.mp (mem_filter.mp h2).1
      have hp1 : p₁ = {x, y} := (Finset.eq_of_subset_of_card_le
        (insert_subset hs₁.1 (singleton_subset_iff.mpr hs₁.2))
        (by rw [card_pair hxy]; exact (mem_powersetCard.mp (mem_filter.mp hp₁).1).2.le)).symm
      have hp2 : p₂ = {x, y} := (Finset.eq_of_subset_of_card_le
        (insert_subset hs₂.1 (singleton_subset_iff.mpr hs₂.2))
        (by rw [card_pair hxy]; exact (mem_powersetCard.mp (mem_filter.mp hp₂).1).2.le)).symm
      exact hne (hp1.trans hp2.symm)
    have hbi_sub : P.biUnion pairOrd ⊆ Eord := by
      rintro ⟨x, y⟩ hmem
      obtain ⟨p, hpP, hpxy⟩ := mem_biUnion.mp hmem
      obtain ⟨hpZ, ⟨u₀, hu₀, v₀, hv₀, huv₀, hnadj⟩, y₀, hy₀, hpadj⟩ := mem_filter.mp hpP
      have hxy : x ≠ y := (mem_filter.mp hpxy).2
      have hx_p : x ∈ p := (mem_product.mp (mem_filter.mp hpxy).1).1
      have hy_p : y ∈ p := (mem_product.mp (mem_filter.mp hpxy).1).2
      have hp_eq : p = {x, y} := (Finset.eq_of_subset_of_card_le
        (insert_subset hx_p (singleton_subset_iff.mpr hy_p))
        (by rw [card_pair hxy, (mem_powersetCard.mp hpZ).2])).symm
      have hnf : ¬ F_heavy.Adj x y := fun h ↦ hnadj <| by
        rcases (by simpa [hp_eq] using hu₀ : u₀ = x ∨ u₀ = y) with hu_eq | hu_eq <;>
          rcases (by simpa [hp_eq] using hv₀ : v₀ = x ∨ v₀ = y) with hv_eq | hv_eq
        · exact absurd (hu_eq.trans hv_eq.symm) huv₀
        · rw [hu_eq, hv_eq]; exact h
        · rw [hu_eq, hv_eq]; exact h.symm
        · exact absurd (hu_eq.trans hv_eq.symm) huv₀
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_powersetCard.mp hpZ).1 hx_p,
        (mem_powersetCard.mp hpZ).1 hy_p⟩, hxy, hZX' ((mem_powersetCard.mp hpZ).1 hx_p),
        hZX' ((mem_powersetCard.mp hpZ).1 hy_p),
        Finset.card_pos.mpr ⟨y₀, mem_filter.mpr ⟨hy₀, hpadj x hx_p, hpadj y hy_p⟩⟩, hnf⟩
    have hEord_eq : #Eord = ∑ u ∈ Z, #(Z.filter (F_light.Adj u)) := by
      rw [Finset.card_filter, Finset.sum_product]; simp_rw [Finset.card_filter]
    calc 2 * #P = ∑ _ ∈ P, 2 := by simp [mul_comm]
      _ = ∑ p ∈ P, #(pairOrd p) := (Finset.sum_congr rfl hcard_p).symm
      _ = #(P.biUnion pairOrd) := (Finset.card_biUnion hdisj).symm
      _ ≤ #Eord := Finset.card_le_card hbi_sub
      _ = ∑ u ∈ Z, #(Z.filter (F_light.Adj u)) := hEord_eq
  have hP_ge : (ε ^ 2 / (2048 * (a : ℝ) ^ 2 * (L : ℝ))) * (#Z : ℝ) ^ 2 ≤ (#P : ℝ) := by
    have hsq_le := hsum_sq_Z.trans hsq_bZ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc ε ^ 2 * (#Z : ℝ) ^ 2 = 1024 * (ε ^ 2 / 1024 * (#Z : ℝ) ^ 2) := by ring
      _ ≤ 1024 * (2 * (a : ℝ) ^ 2 * (L : ℝ) * (#P : ℝ)) := by gcongr
      _ = (#P : ℝ) * (2048 * (a : ℝ) ^ 2 * (L : ℝ)) := by ring
  have h2P : (2 * (#P : ℝ)) ≤ ∑ u ∈ Z, (#(Z.filter (F_light.Adj u)) : ℝ) := by
    exact_mod_cast hP_light
  linarith

private lemma sum_range_add_one_eq (k : ℕ) :
    ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
    have hmul : 2 * (k * (k + 1) / 2 + (k + 1)) = 2 * ((k + 1) * (k + 2) / 2) := by
      calc 2 * (k * (k + 1) / 2 + (k + 1))
          = 2 * (k * (k + 1) / 2) + 2 * (k + 1) := by ring
        _ = k * (k + 1) + 2 * (k + 1) := by rw [h1]
        _ = (k + 1) * (k + 2) := by ring
        _ = 2 * ((k + 1) * (k + 2) / 2) := h2.symm
    exact Nat.eq_of_mul_eq_mul_left zero_lt_two hmul

private lemma card_good_tuples_ge {V' : Type*} [DecidableEq V']
    (F_light : SimpleGraph V') [DecidableRel F_light.Adj] {X' : Finset V'}
    {a : ℕ} {η M₀ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hM₀_pos : 0 < M₀)
    (hM₀ : M₀ ≤ η ^ (a - 1) * (#X' : ℝ))
    (h_dense : ∀ Z ⊆ X', M₀ ≤ (#Z : ℝ) →
      2 * η * (#Z : ℝ) ^ 2 ≤ ∑ u ∈ Z, (#(Z.filter (F_light.Adj u)) : ℝ)) :
    η ^ (a * (a + 1) / 2) * (#X' : ℝ) ^ a ≤
      (#((Fintype.piFinset fun _ : Fin a ↦ X').filter fun f : Fin a → V' ↦
        Function.Injective f ∧ ∀ i j : Fin a, i ≠ j → F_light.Adj (f i) (f j)) : ℝ) := by
  let Good : (k : ℕ) → Finset (Fin k → V') := fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ X').filter fun f ↦
      Function.Injective f ∧ (∀ i j : Fin k, i ≠ j → F_light.Adj (f i) (f j)) ∧
        η ^ k * (#X' : ℝ) ≤ (#(X'.filter fun v ↦ ∀ i : Fin k, F_light.Adj (f i) v) : ℝ)
  have hind : ∀ k ≤ a, (∏ i ∈ Finset.range k, (η ^ (i + 1) * (#X' : ℝ))) ≤ (#(Good k) : ℝ) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.prod_empty]
      have h0 : Fin.elim0 ∈ Good 0 := by
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ Fin.elim0 i),
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
      exact_mod_cast Finset.card_pos.mpr ⟨Fin.elim0, h0⟩
    | succ k ih =>
      intro hk; rw [Finset.prod_range_succ]
      have ih' := ih (Nat.le_of_succ_le hk)
      let Zf : (Fin k → V') → Finset V' :=
        fun f ↦ X'.filter fun v ↦ ∀ i : Fin k, F_light.Adj (f i) v
      let Zgood : (Fin k → V') → Finset V' := fun f ↦
        (Zf f).filter fun z ↦ η * (#(Zf f) : ℝ) ≤ (#((Zf f).filter (F_light.Adj z)) : ℝ)
      have hstep : ∀ f ∈ Good k, η ^ (k + 1) * (#X' : ℝ) ≤ (#(Zgood f) : ℝ) := fun f hf ↦ by
        have hZf_ge : η ^ k * (#X' : ℝ) ≤ (#(Zf f) : ℝ) := (mem_filter.mp hf).2.2.2
        have hM₀_le : M₀ ≤ (#(Zf f) : ℝ) :=
          hM₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hη0 hη1 (by omega))
            (Nat.cast_nonneg _)) |>.trans hZf_ge
        have hZf_pos : (0 : ℝ) < (#(Zf f) : ℝ) := hM₀_pos.trans_le hM₀_le
        have hden := h_dense (Zf f) (filter_subset _ _) hM₀_le
        have hadd : ∑ z ∈ Zgood f, (#((Zf f).filter (F_light.Adj z)) : ℝ) +
            ∑ z ∈ Zf f \ Zgood f, (#((Zf f).filter (F_light.Adj z)) : ℝ) =
            ∑ z ∈ Zf f, (#((Zf f).filter (F_light.Adj z)) : ℝ) := by
          rw [add_comm]; exact_mod_cast Finset.sum_sdiff (filter_subset _ (Zf f))
        have h1 : ∑ z ∈ Zgood f, (#((Zf f).filter (F_light.Adj z)) : ℝ) ≤
            (#(Zgood f) : ℝ) * (#(Zf f) : ℝ) :=
          (Finset.sum_le_sum fun _ _ ↦
            Nat.cast_le.mpr (Finset.card_le_card (filter_subset _ _))).trans_eq
            (by simp [nsmul_eq_mul])
        have h2 : ∑ z ∈ Zf f \ Zgood f, (#((Zf f).filter (F_light.Adj z)) : ℝ) ≤
            (#(Zf f) : ℝ) * (η * (#(Zf f) : ℝ)) := by
          calc _ ≤ ∑ _ ∈ Zf f \ Zgood f, η * (#(Zf f) : ℝ) := Finset.sum_le_sum fun z hz ↦
                le_of_lt (lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hz).2
                  (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1, hge⟩))
            _ = (#(Zf f \ Zgood f) : ℝ) * (η * (#(Zf f) : ℝ)) := by simp [nsmul_eq_mul]
            _ ≤ (#(Zf f) : ℝ) * (η * (#(Zf f) : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset))
                  (by positivity)
        have hZgood_ge : η * (#(Zf f) : ℝ) ≤ (#(Zgood f) : ℝ) := by nlinarith
        calc η ^ (k + 1) * (#X' : ℝ) = η * (η ^ k * (#X' : ℝ)) := by ring
          _ ≤ η * (#(Zf f) : ℝ) := mul_le_mul_of_nonneg_left hZf_ge hη0
          _ ≤ (#(Zgood f) : ℝ) := hZgood_ge
      have hbi : (Good k).biUnion
          (fun f ↦ (Zgood f).image (fun z ↦ (Fin.snoc f z : Fin (k + 1) → V'))) ⊆ Good (k + 1) := by
        intro f' hf'
        obtain ⟨f, hfG, hz_img⟩ := mem_biUnion.mp hf'; obtain ⟨z, hz, rfl⟩ := mem_image.mp hz_img
        have hzZf : z ∈ Zf f := (mem_filter.mp hz).1
        have hf_pi := Fintype.mem_piFinset.mp (mem_filter.mp hfG).1
        have hz_not : z ∉ Set.range f := by
          rintro ⟨i, rfl⟩; exact F_light.loopless.irrefl (f i) ((mem_filter.mp hzZf).2 i)
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
          Fin.snoc_injective_iff.mpr ⟨(mem_filter.mp hfG).2.1, hz_not⟩, ?_, ?_⟩
        · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa [Fin.snoc_castSucc] using hf_pi j
          · simpa [Fin.snoc_last] using (mem_filter.mp hzZf).1
        · intro i j hij
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact (mem_filter.mp hfG).2.2.1 i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
          · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (mem_filter.mp hzZf).2 i'
          · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact ((mem_filter.mp hzZf).2 j').symm
          · exact absurd rfl hij
        · have hfeq : (X'.filter fun v ↦
              ∀ i : Fin (k + 1), F_light.Adj ((Fin.snoc f z : Fin (k + 1) → V') i) v) =
              (Zf f).filter (F_light.Adj z) := by
            ext v; simp only [mem_filter, Zf]
            constructor
            · rintro ⟨hvX, hall⟩
              refine ⟨⟨hvX, fun i ↦ ?_⟩, ?_⟩
              · simpa [Fin.snoc_castSucc] using hall (Fin.castSucc i)
              · simpa [Fin.snoc_last] using hall (Fin.last k)
            · rintro ⟨⟨hvX, hall⟩, hzv⟩
              refine ⟨hvX, fun i ↦ ?_⟩
              rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
              · simpa [Fin.snoc_castSucc] using hall j
              · simpa [Fin.snoc_last] using hzv
          rw [hfeq]
          exact ((mul_le_mul_of_nonneg_left (mem_filter.mp hfG).2.2.2 hη0).trans'
            (by ring_nf; rfl)).trans (mem_filter.mp hz).2
      have hdisj : Set.PairwiseDisjoint (Good k : Set (Fin k → V'))
          (fun f ↦ (Zgood f).image (fun z ↦ (Fin.snoc f z : Fin (k + 1) → V'))) :=
          fun f₁ _ f₂ _ hne ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro f' h1 h2
        obtain ⟨z₁, _, rfl⟩ := mem_image.mp h1; obtain ⟨z₂, _, hfeq⟩ := mem_image.mp h2
        have hinit := congrArg Fin.init hfeq
        rw [Fin.init_snoc, Fin.init_snoc] at hinit; exact hne hinit.symm
      have hcard_bi : (#((Good k).biUnion fun f ↦
          (Zgood f).image (fun z ↦ (Fin.snoc f z : Fin (k + 1) → V'))) : ℝ) =
          ∑ f ∈ Good k, (#(Zgood f) : ℝ) := by
        rw [Finset.card_biUnion hdisj, Nat.cast_sum]
        exact Finset.sum_congr rfl fun f _ ↦ by
          rw [Finset.card_image_of_injective _ (Fin.snoc_right_injective (α := fun _ ↦ V') f)]
      calc (∏ i ∈ Finset.range k, (η ^ (i + 1) * (#X' : ℝ))) * (η ^ (k + 1) * (#X' : ℝ))
          ≤ (#(Good k) : ℝ) * (η ^ (k + 1) * (#X' : ℝ)) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
        _ = ∑ _ ∈ Good k, (η ^ (k + 1) * (#X' : ℝ)) := by simp [nsmul_eq_mul]
        _ ≤ ∑ f ∈ Good k, (#(Zgood f) : ℝ) := Finset.sum_le_sum hstep
        _ ≤ (#(Good (k + 1)) : ℝ) := hcard_bi ▸ Nat.cast_le.mpr (Finset.card_le_card hbi)
  have hprod : ∏ i ∈ Finset.range a, (η ^ (i + 1) * (#X' : ℝ)) =
      η ^ (a * (a + 1) / 2) * (#X' : ℝ) ^ a := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, sum_range_add_one_eq]
  have hsub : Good a ⊆ (Fintype.piFinset fun _ : Fin a ↦ X').filter fun f ↦
      Function.Injective f ∧ ∀ i j : Fin a, i ≠ j → F_light.Adj (f i) (f j) :=
    fun f hf ↦ mem_filter.mpr
      ⟨(mem_filter.mp hf).1, (mem_filter.mp hf).2.1, (mem_filter.mp hf).2.2.1⟩
  exact (hprod ▸ hind a le_rfl).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

private lemma card_bad_tuples_le {V' : Type*} [Fintype V'] (G₁ : SimpleGraph V')
    [DecidableRel G₁.Adj] {X' Y_low : Finset V'} {a n : ℕ} (hn : 1 ≤ n) (hXn : #X' ≤ n)
    (hYn : #Y_low ≤ n) {K : ℝ} (hK : 0 ≤ K)
    (hdeg_low : ∀ y ∈ Y_low, (G₁.degree y : ℝ) ≤ K * Real.sqrt (n : ℝ)) :
    (#((Fintype.piFinset fun _ : Fin a ↦ X').filter fun f : Fin a → V' ↦
      ∃ y ∈ Y_low, ∃ i j k : Fin a, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        G₁.Adj (f i) y ∧ G₁.Adj (f j) y ∧ G₁.Adj (f k) y) : ℝ) ≤
      (a : ℝ) ^ 3 * K ^ 3 * (n : ℝ) ^ a / Real.sqrt (n : ℝ) := by
  classical
  let bad := (Fintype.piFinset fun _ : Fin a ↦ X').filter fun f : Fin a → V' ↦
    ∃ y ∈ Y_low, ∃ i j k : Fin a, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      G₁.Adj (f i) y ∧ G₁.Adj (f j) y ∧ G₁.Adj (f k) y
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · have hemp : bad = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
      obtain ⟨_, _, i, j, k, hij, hjk, hik, _⟩ := (mem_filter.mp hf).2; omega
    change (#bad : ℝ) ≤ _; rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  · let T : Finset (Fin a × Fin a × Fin a) :=
      Finset.univ.filter fun t ↦ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2
    let slice : V' → Fin a × Fin a × Fin a → Finset (Fin a → V') := fun y t ↦
      Fintype.piFinset fun m : Fin a ↦
        if m = t.1 ∨ m = t.2.1 ∨ m = t.2.2 then X'.filter (fun x ↦ G₁.Adj x y) else X'
    have hcov : bad ⊆ Y_low.biUnion fun y ↦ T.biUnion fun t ↦ slice y t := fun f hf ↦ by
      obtain ⟨hfX, y, hy, i, j, k, hij, hjk, hik, hi, hj, hk⟩ := mem_filter.mp hf
      refine mem_biUnion.mpr ⟨y, hy, mem_biUnion.mpr ⟨(i, j, k),
        mem_filter.mpr ⟨mem_univ _, hij, hjk, hik⟩, Fintype.mem_piFinset.mpr fun m ↦ ?_⟩⟩
      split_ifs with hm
      · rcases hm with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hfX _,
          by assumption⟩
      · exact Fintype.mem_piFinset.mp hfX m
    have hslice_le : ∀ y ∈ Y_low, ∀ t ∈ T, (#(slice y t) : ℝ) ≤
        (K * Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3) := fun y hy t ht ↦ by
      dsimp only [slice]; rw [Fintype.card_piFinset, Nat.cast_prod]
      let S₃ : Finset (Fin a) := {t.1, t.2.1, t.2.2}
      have ht_ord := (mem_filter.mp ht).2
      have hS₃_card : #S₃ = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ht_ord.2.1]
        simp [ht_ord.1, ht_ord.2.2]
      rw [← Finset.prod_sdiff (Finset.subset_univ S₃)]
      have h1 : ∏ m ∈ Finset.univ \ S₃, (#(if m = t.1 ∨ m = t.2.1 ∨ m = t.2.2
          then X'.filter (fun x ↦ G₁.Adj x y) else X') : ℝ) ≤ (n : ℝ) ^ (a - 3) := by
        calc _ ≤ ∏ _ ∈ Finset.univ \ S₃, (n : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun m hm ↦ by
                have hnot : ¬ (m = t.1 ∨ m = t.2.1 ∨ m = t.2.2) := by
                  have := (Finset.mem_sdiff.mp hm).2; simpa [S₃] using this
                simp only [hnot, ↓reduceIte]; exact_mod_cast hXn
          _ = (n : ℝ) ^ (a - 3) := by
              rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_fin, hS₃_card]
      have h2 : ∏ m ∈ S₃, (#(if m = t.1 ∨ m = t.2.1 ∨ m = t.2.2
          then X'.filter (fun x ↦ G₁.Adj x y) else X') : ℝ) ≤ (K * Real.sqrt (n : ℝ)) ^ 3 := by
        calc _ ≤ ∏ _ ∈ S₃, (K * Real.sqrt (n : ℝ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun m hm ↦ by
                have hm_or : m = t.1 ∨ m = t.2.1 ∨ m = t.2.2 := by simpa [S₃] using hm
                simp only [hm_or, ↓reduceIte]
                have hle_deg : #(X'.filter fun x ↦ G₁.Adj x y) ≤ G₁.degree y := by
                  rw [← G₁.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card fun x hx ↦ (G₁.mem_neighborFinset y x).mpr
                    (mem_filter.mp hx).2.symm
                exact (Nat.cast_le.mpr hle_deg).trans (hdeg_low y hy)
          _ = (K * Real.sqrt (n : ℝ)) ^ 3 := by rw [Finset.prod_const, hS₃_card]
      exact (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (by positivity)).trans_eq (mul_comm _ _)
    have hT_card : (#T : ℝ) ≤ (a : ℝ) ^ 3 := by
      have := Finset.card_le_card (Finset.filter_subset _ _ : T ⊆ Finset.univ)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this.trans_eq (by ring)
    have hcard_le : (#bad : ℝ) ≤
        (n : ℝ) * (a : ℝ) ^ 3 * (K * Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3) := by
      have hbi : (#bad : ℝ) ≤ ∑ y ∈ Y_low, ∑ t ∈ T, (#(slice y t) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le))
      calc (#bad : ℝ) ≤ ∑ y ∈ Y_low, ∑ t ∈ T, (#(slice y t) : ℝ) := hbi
        _ ≤ ∑ _ ∈ Y_low, ∑ _ ∈ T, ((K * Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3)) :=
            Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun t ht ↦ hslice_le y hy t ht
        _ = (#Y_low : ℝ) * ((#T : ℝ) * ((K * Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3))) := by
            simp [nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((a : ℝ) ^ 3 * ((K * Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3))) := by
            gcongr
        _ = _ := by ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hpow_eq : (n : ℝ) * (Real.sqrt (n : ℝ)) ^ 3 * (n : ℝ) ^ (a - 3) =
        (n : ℝ) ^ a / Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hna : (n : ℝ) ^ a = (n : ℝ) ^ 3 * (n : ℝ) ^ (a - 3) := by
        rw [← pow_add, Nat.add_sub_of_le ha3]
      field_simp [hsq_pos.ne']
      calc (n : ℝ) * Real.sqrt (n : ℝ) ^ 4 * (n : ℝ) ^ (a - 3)
          = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 * (n : ℝ) ^ (a - 3) := by ring
        _ = (n : ℝ) ^ 3 * (n : ℝ) ^ (a - 3) := by rw [hsq]; ring
        _ = (n : ℝ) ^ a := hna.symm
    refine hcard_le.trans_eq ?_; rw [mul_pow]
    calc _ = (a : ℝ) ^ 3 * K ^ 3 * ((n : ℝ) * Real.sqrt (n : ℝ) ^ 3 * (n : ℝ) ^ (a - 3)) := by ring
      _ = (a : ℝ) ^ 3 * K ^ 3 * (n : ℝ) ^ a / Real.sqrt (n : ℝ) := by rw [hpow_eq]; ring

private lemma embed_from_light_clique {W V : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset W}
    (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) (hdeg : ∀ y ∈ B, H.degree y ≤ 2)
    (hC4 : (cycleGraph 4).Free H) (ha2 : 2 ≤ #A) {V' : Finset V}
    (hV'deg : ∀ v : V', #A + #B ≤ (G.induce (V' : Set V)).degree v)
    {X Y Y_low : Finset V'} {G₁ : SimpleGraph V'}
    (hG₁le : G₁ ≤ G.induce (V' : Set V))
    (hG₁bip : G₁.IsBipartiteWith (X : Set V') (Y : Set V')) (hYlow : Y_low ⊆ Y)
    {f : Fin (#A) → V'} (hf_inj : Function.Injective f) (hfX : ∀ i, f i ∈ X)
    (hf_light : ∀ i j, i ≠ j → ∃ y ∈ Y_low, G₁.Adj (f i) y ∧ G₁.Adj (f j) y)
    (hf_good : ¬ ∃ y ∈ Y_low, ∃ i j k : Fin (#A), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      G₁.Adj (f i) y ∧ G₁.Adj (f j) y ∧ G₁.Adj (f k) y) : H ⊑ G := by
  classical
  let U : Finset V' := (Finset.univ : Finset (Fin (#A))).image f
  have hUa : #U = #A := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hUX : U ⊆ X := fun u hu ↦ by obtain ⟨i, _, rfl⟩ := mem_image.mp hu; exact hfX i
  have hU_ex : ∀ p : ↥(U.powersetCard 2), ∃ y ∈ Y_low, ∀ x ∈ p.val, G₁.Adj x y := fun ⟨p, hp⟩ ↦ by
    obtain ⟨hpU, hp2⟩ := mem_powersetCard.mp hp
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp2
    obtain ⟨i, _, hi⟩ := mem_image.mp (hpU (mem_insert_self u {v}))
    obtain ⟨j, _, hj⟩ := mem_image.mp (hpU (mem_insert_of_mem (mem_singleton_self v)))
    obtain ⟨y, hy, h1, h2⟩ := hf_light i j (fun h ↦ huv (hi.symm.trans (hj ▸ congrArg f h)))
    exact ⟨y, hy, fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx
      · exact hi ▸ h1
      · rw [mem_singleton.mp hx, ← hj]; exact h2⟩
  let w : ↥(U.powersetCard 2) → V' := fun p ↦ (hU_ex p).choose
  have hw_mem : ∀ p, w p ∈ Y_low := fun p ↦ (hU_ex p).choose_spec.1
  have hw_adj : ∀ p, ∀ x ∈ p.val, G₁.Adj x (w p) := fun p ↦ (hU_ex p).choose_spec.2
  have hw_inj : Function.Injective w := fun p₁ p₂ heq ↦ by
    by_contra hne; have hne1 : p₁.val ≠ p₂.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨x₀, hx₀₁, hx₀₂⟩ : ∃ x₀ ∈ p₁.val, x₀ ∉ p₂.val := by
      by_contra! hsub; exact hne1 (Finset.eq_of_subset_of_card_le hsub
        (by rw [(mem_powersetCard.mp p₁.property).2, (mem_powersetCard.mp p₂.property).2]))
    obtain ⟨x₁, x₂, hx12, hp2eq⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp p₂.property).2
    have hx₀₁_ne : x₀ ≠ x₁ := fun h ↦ hx₀₂ (hp2eq ▸ by simp [h])
    have hx₀₂_ne : x₀ ≠ x₂ := fun h ↦ hx₀₂ (hp2eq ▸ by simp [h])
    obtain ⟨i₀, _, hi₀⟩ := mem_image.mp ((mem_powersetCard.mp p₁.property).1 hx₀₁)
    obtain ⟨i₁, _, hi₁⟩ := mem_image.mp
      ((mem_powersetCard.mp p₂.property).1 (hp2eq ▸ mem_insert_self x₁ {x₂}))
    obtain ⟨i₂, _, hi₂⟩ := mem_image.mp
      ((mem_powersetCard.mp p₂.property).1 (hp2eq ▸ mem_insert_of_mem (mem_singleton_self x₂)))
    exact hf_good ⟨w p₁, hw_mem p₁, i₀, i₁, i₂,
      fun h ↦ hx₀₁_ne (hi₀.symm.trans (hi₁ ▸ congrArg f h)),
      fun h ↦ hx12 (hi₁.symm.trans (hi₂ ▸ congrArg f h)),
      fun h ↦ hx₀₂_ne (hi₀.symm.trans (hi₂ ▸ congrArg f h)),
      hi₀ ▸ hw_adj p₁ x₀ hx₀₁,
      heq ▸ hi₁ ▸ hw_adj p₂ x₁ (hp2eq ▸ mem_insert_self x₁ {x₂}),
      heq ▸ hi₂ ▸ hw_adj p₂ x₂ (hp2eq ▸ mem_insert_of_mem (mem_singleton_self x₂))⟩
  obtain ⟨φA⟩ : Nonempty (A ≃ U) := by
    rw [← Fintype.card_eq, Fintype.card_coe, Fintype.card_coe]; exact hUa.symm
  let B₂ : Finset W := B.filter fun y ↦ H.degree y = 2
  let py : ∀ y ∈ B₂, ↥(U.powersetCard 2) := fun y hy ↦
    ⟨(H.neighborFinset y).image fun x ↦ if hx : x ∈ A then (φA ⟨x, hx⟩).val else f ⟨0, by omega⟩, by
      have hyB : y ∈ B := (mem_filter.mp hy).1
      refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
        have hxA : x ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x).mp hx).symm
        simp only [hxA, ↓reduceDIte]; exact (φA ⟨x, hxA⟩).property
      · rw [Finset.card_image_of_injOn, H.card_neighborFinset_eq_degree, (mem_filter.mp hy).2]
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁A : x₁ ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x₁).mp hx₁).symm
        have hx₂A : x₂ ∈ A := hBip.mem_of_mem_adj' hyB ((H.mem_neighborFinset y x₂).mp hx₂).symm
        simp only [hx₁A, hx₂A, ↓reduceDIte] at heq
        exact congrArg Subtype.val (φA.injective (Subtype.ext heq))⟩
  let g₀ : W → V' := fun x ↦
    if hx : x ∈ A then (φA ⟨x, hx⟩).val else if hy : x ∈ B₂ then w (py x hy) else f ⟨0, by omega⟩
  have hg₀_inj : Set.InjOn g₀ ((A ∪ B₂ : Finset W) : Set W) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rcases mem_union.mp (mem_coe.mp hx₁) with h₁ | h₁ <;>
      rcases mem_union.mp (mem_coe.mp hx₂) with h₂ | h₂
    · simp only [g₀, h₁, h₂, ↓reduceDIte] at heq
      exact congrArg Subtype.val (φA.injective (Subtype.ext heq))
    · exfalso
      have h₂nA : x₂ ∉ A := fun h ↦ Set.disjoint_left.mp hBip.disjoint h (mem_filter.mp h₂).1
      simp only [g₀, h₁, h₂nA, h₂, ↓reduceDIte] at heq
      exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hG₁bip.disjoint)
        (hUX (φA ⟨x₁, h₁⟩).property) (hYlow (heq ▸ hw_mem (py x₂ h₂)))
    · exfalso
      have h₁nA : x₁ ∉ A := fun h ↦ Set.disjoint_left.mp hBip.disjoint h (mem_filter.mp h₁).1
      simp only [g₀, h₁nA, h₁, h₂, ↓reduceDIte] at heq
      exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hG₁bip.disjoint)
        (hUX (φA ⟨x₂, h₂⟩).property) (hYlow (heq.symm ▸ hw_mem (py x₁ h₁)))
    · have h₁nA : x₁ ∉ A := fun h ↦ Set.disjoint_left.mp hBip.disjoint h (mem_filter.mp h₁).1
      have h₂nA : x₂ ∉ A := fun h ↦ Set.disjoint_left.mp hBip.disjoint h (mem_filter.mp h₂).1
      simp only [g₀, h₁nA, h₁, h₂nA, h₂, ↓reduceDIte] at heq
      have hpy : (py x₁ h₁).val = (py x₂ h₂).val := congrArg Subtype.val (hw_inj heq)
      have hnb_eq : H.neighborFinset x₁ = H.neighborFinset x₂ := by
        ext z
        have hmem_iff : ∀ y hy, z ∈ H.neighborFinset y ↔
            ∃ hz : z ∈ A, (φA ⟨z, hz⟩).val ∈ (py y hy).val := fun y hy ↦ ⟨fun hz ↦ by
          have hzA : z ∈ A := hBip.mem_of_mem_adj' (mem_filter.mp hy).1
            ((H.mem_neighborFinset y z).mp hz).symm
          exact ⟨hzA, mem_image.mpr ⟨z, hz, by simp [hzA]⟩⟩, fun ⟨hzA, hzpy⟩ ↦ by
          obtain ⟨z', hz', heqz⟩ := mem_image.mp hzpy
          have hz'A : z' ∈ A := hBip.mem_of_mem_adj' (mem_filter.mp hy).1
            ((H.mem_neighborFinset y z').mp hz').symm
          simp only [hz'A, ↓reduceDIte] at heqz
          have hz_eq : z' = z := congrArg Subtype.val (φA.injective (Subtype.ext heqz))
          exact hz_eq ▸ hz'⟩
        rw [hmem_iff x₁ h₁, hmem_iff x₂ h₂, hpy]
      obtain ⟨u₁, u₂, hu12, hN⟩ := Finset.card_eq_two.mp
        ((H.card_neighborFinset_eq_degree x₁).trans (mem_filter.mp h₁).2)
      have hN2 : H.neighborFinset x₂ = {u₁, u₂} := hnb_eq ▸ hN
      have hC4_cn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hC4 hu12
      have hsub : ({x₁, x₂} : Finset W) ⊆ H.neighborFinset u₁ ∩ H.neighborFinset u₂ :=
          fun y hy ↦ by
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_inter.mpr ⟨(H.mem_neighborFinset u₁ _).mpr ((H.mem_neighborFinset _ u₁).mp
            (hN.symm ▸ mem_insert_self u₁ {u₂})).symm, (H.mem_neighborFinset u₂ _).mpr
            ((H.mem_neighborFinset _ u₂).mp
              (hN.symm ▸ mem_insert_of_mem (mem_singleton_self u₂))).symm⟩
        · rw [mem_singleton.mp hy]
          exact mem_inter.mpr ⟨(H.mem_neighborFinset u₁ _).mpr ((H.mem_neighborFinset _ u₁).mp
            (hN2.symm ▸ mem_insert_self u₁ {u₂})).symm, (H.mem_neighborFinset u₂ _).mpr
            ((H.mem_neighborFinset _ u₂).mp
              (hN2.symm ▸ mem_insert_of_mem (mem_singleton_self u₂))).symm⟩
      by_contra hne12; have := Finset.card_le_card hsub; rw [card_pair hne12] at this; omega
  have hg₀_adj : ∀ u ∈ A ∪ B₂, ∀ v ∈ A ∪ B₂,
      H.Adj u v → (G.induce (V' : Set V)).Adj (g₀ u) (g₀ v) := by
    have hstep : ∀ x ∈ A, ∀ y ∈ B₂,
        H.Adj x y → (G.induce (V' : Set V)).Adj (g₀ x) (g₀ y) := fun x hx y hy hxy ↦ by
      have hynA : y ∉ A := fun h ↦ Set.disjoint_left.mp hBip.disjoint h (mem_filter.mp hy).1
      simp only [g₀, hx, hynA, hy, ↓reduceDIte]
      exact hG₁le (hw_adj (py y hy) _ (mem_image.mpr ⟨x, (H.mem_neighborFinset y x).mpr hxy.symm,
        by simp [hx]⟩))
    intro u hu v hv huv
    rcases mem_union.mp hu with huA | huB <;> rcases mem_union.mp hv with hvA | hvB
    · exfalso; exact Set.disjoint_left.mp hBip.disjoint hvA (hBip.mem_of_mem_adj huA huv)
    · exact hstep u huA v hvB huv
    · exact (hstep v hvA u huB huv.symm).symm
    · exfalso; exact Set.disjoint_left.mp hBip.disjoint
        (hBip.mem_of_mem_adj' (mem_filter.mp huB).1 huv.symm) (mem_filter.mp hvB).1
  have hcopy : H ⊑ G.induce (V' : Set V) := greedy_extend_bipartite_copy (A ∪ B₂) g₀ hg₀_inj hg₀_adj
    (fun y hy x hxy ↦ mem_union_left B₂ (hBip.mem_of_mem_adj'
      (mem_right_of_not_mem_left hcov (fun h ↦ hy (mem_union_left B₂ h))) hxy))
    (fun y hy ↦ by
      have hyA : y ∉ A := fun h ↦ hy (mem_union_left B₂ h)
      have hyB : y ∈ B := mem_right_of_not_mem_left hcov hyA
      have hy2 : H.degree y ≠ 2 := fun h ↦ hy (mem_union_right A (mem_filter.mpr ⟨hyB, h⟩))
      rw [card_eq_add_of_isBipartiteWith_union hBip hcov]
      have hy1 : H.degree y ≤ 1 := by have := hdeg y hyB; omega
      exact (card_tgt_of_deg_le_one (H := H) (G' := G.induce (V' : Set V))
        ⟨f ⟨0, by omega⟩⟩ hV'deg g₀ (y := y) hy1).trans
        (Finset.card_le_card fun v hv ↦ by simpa using hv))
  exact hcopy.trans ⟨Copy.induce G (V' : Set V)⟩

private lemma rpow_neg_mul_rpow_eq {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    x ^ (-a) * x ^ b = x ^ (b - a) := by
  rw [← Real.rpow_add hx, neg_add_eq_sub]

private lemma rpow_sub_mul_sqrt_eq {x : ℝ} (hx : 0 < x) (k : ℕ) (δ : ℝ) :
    (x ^ (-δ)) ^ k * Real.sqrt x = x ^ ((1 : ℝ) / 2 - (k : ℝ) * δ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (-δ)) k, ← Real.rpow_mul hx.le,
    ← Real.rpow_add hx]
  congr 1; ring

private lemma exists_light_clique_of_heavy_cliqueFree {V' : Type*} [Fintype V'] [DecidableEq V']
    (G₁ F_heavy : SimpleGraph V') [DecidableRel G₁.Adj]
    {X Y : Finset V'} (hXY_bip : G₁.IsBipartiteWith (X : Set V') (Y : Set V'))
    {a b n : ℕ} (ha2 : 2 ≤ a) (hn1 : 1 ≤ n) (hXn : #X ≤ n) (hYn : #Y ≤ n)
    {δ : ℝ} (hδ_def : δ = 1 / (4 * (a : ℝ) ^ 2 + 8 * (a : ℝ) + 20))
    (hnR_big : let L := a.choose 2 + a + b
      let c₀ : ℝ := 1 / (32 * (a : ℝ) * (L : ℝ))
      let c₁ : ℝ := c₀ ^ a / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2)
      max (512 * (a : ℝ) ^ 2)
        (max (64 * (a : ℝ) * (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) / c₀)
          ((a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁ + 1)) < (n : ℝ) ^ ((1 : ℝ) / 4))
    (hfree : ∀ R ⊆ X, #R = a → ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ¬ F_heavy.Adj u v)
    (hheavy : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
      #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ a.choose 2 + a + b)
    (hG₁e : ((n : ℝ) ^ (-δ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (#G₁.edgeFinset : ℝ)) :
    let L := a.choose 2 + a + b
    let K : ℝ := 32 * (a : ℝ) ^ 2 * (L : ℝ) / (n : ℝ) ^ (-δ)
    let Y_low := Y \ Y.filter fun y ↦ K * Real.sqrt (n : ℝ) ≤ (G₁.degree y : ℝ)
    ∃ f : Fin a → V', Function.Injective f ∧ (∀ i, f i ∈ X) ∧
      (∀ i j, i ≠ j → ∃ y ∈ Y_low, G₁.Adj (f i) y ∧ G₁.Adj (f j) y) ∧
      ¬ ∃ y ∈ Y_low, ∃ i j k : Fin a, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
        G₁.Adj (f i) y ∧ G₁.Adj (f j) y ∧ G₁.Adj (f k) y := by
  classical
  intro L K Y_low
  have hL : 1 ≤ L := by dsimp [L]; omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  set ε : ℝ := (n : ℝ) ^ (-δ)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hnR_pos _
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR_ge1
    (neg_nonpos.mpr (by rw [hδ_def]; positivity))
  have h_eLow := sum_deg_yLow_ge_of_yHigh G₁ F_heavy hXY_bip ha2 hL hn1 hXn hε0 hε1
    hfree hheavy hG₁e
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have ha_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
  have hδ_le_2 : 2 * δ ≤ 3 / 4 := by
    rw [hδ_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hδ_le_2a : 2 * (a : ℝ) * δ ≤ 1 / 4 := by
    rw [hδ_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hδ_le_big : ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * δ ≤ 1 / 4 := by
    rw [hδ_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h_thresh : (a : ℝ) ^ 2 * (n : ℝ) ≤ (ε ^ 2 / 512) * (n : ℝ) ^ 2 := by
    have h14 : 512 * (a : ℝ) ^ 2 < (n : ℝ) ^ ((1 : ℝ) / 4) := (le_max_left _ _).trans_lt hnR_big
    have hpow := Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith : (1 : ℝ) / 4 ≤ 1 - 2 * δ)
    have heq : ε ^ 2 * (n : ℝ) = (n : ℝ) ^ (1 - 2 * δ) := by
      dsimp [ε]
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-δ)) 2, ← Real.rpow_mul hnR_pos.le]
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnR_pos]; congr 1; ring
    have h1 : 512 * (a : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) := h14.le.trans (hpow.trans_eq heq.symm)
    nlinarith
  have hm_ge := card_xPrime_ge G₁ F_heavy hXY_bip sdiff_subset ha2 hL hn1 hXn hYn hε0.le
    h_thresh hfree hheavy h_eLow
  set X' := X.filter fun x ↦ (ε / 16) * Real.sqrt (n : ℝ) ≤ (#(Y_low.filter (G₁.Adj x)) : ℝ)
  set c₀ : ℝ := 1 / (32 * (a : ℝ) * (L : ℝ))
  set c₁ : ℝ := c₀ ^ a / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2)
  set η : ℝ := ε ^ 2 / (2048 * (a : ℝ) ^ 2 * (L : ℝ))
  let F_light : SimpleGraph V' :=
    { Adj := fun u v ↦ u ≠ v ∧ u ∈ X' ∧ v ∈ X' ∧
        1 ≤ #(Y_low.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ∧ ¬ F_heavy.Adj u v
      symm := ⟨fun _ _ ⟨hne, hu, hv, hc, hnf⟩ ↦ ⟨hne.symm, hv, hu, by
        simpa [and_comm] using hc, fun h ↦ hnf h.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have h_den := light_density G₁ F_heavy (Y := Y) (Y_low := Y_low)
    (filter_subset _ X) sdiff_subset ha2 hL hn1 hYn hε0
    (fun x hx ↦ (mem_filter.mp hx).2) hfree hheavy
  have hη_le1 : η ≤ 1 := by
    dsimp [η]; rw [div_le_one (by positivity)]
    have hεsq : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    nlinarith
  set M_Z : ℝ := (64 * (a : ℝ) / ε) * Real.sqrt (n : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₁_pos : 0 < c₁ := by positivity
  have hM_Z_le : M_Z ≤ η ^ (a - 1) * (#X' : ℝ) := by
    have h14 := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hnR_big
    have hpow := Real.rpow_le_rpow_of_exponent_le hnR_ge1
      (by linarith : (1 : ℝ) / 4 ≤ 1 / 2 - (2 * (a : ℝ)) * δ)
    have hsplit : (n : ℝ) ^ ((1 : ℝ) / 2 - (2 * (a : ℝ)) * δ) * Real.sqrt (n : ℝ) =
        ε ^ (2 * a) * (n : ℝ) := by
      have h1 := rpow_sub_mul_sqrt_eq hnR_pos (2 * a) δ
      rw [Nat.cast_mul, Nat.cast_ofNat] at h1
      calc _ = (ε ^ (2 * a) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by rw [← h1]
        _ = ε ^ (2 * a) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = ε ^ (2 * a) * (n : ℝ) := by rw [Real.mul_self_sqrt hnR_pos.le]
    have hη_pow : η ^ (a - 1) * (c₀ * ε * (n : ℝ)) =
        c₀ * ((n : ℝ) ^ ((1 : ℝ) / 2 - (2 * (a : ℝ)) * δ) * Real.sqrt (n : ℝ)) /
          ((2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) * ε) := by
      dsimp [η]
      rw [div_pow, hsplit, ← pow_mul, show ε ^ (2 * a) = ε ^ (2 * (a - 1)) * ε * ε by
        rw [show 2 * a = 2 * (a - 1) + 1 + 1 by omega, pow_succ, pow_succ]]
      field_simp [hε0.ne']
    calc M_Z = (64 * (a : ℝ) * (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) / c₀) *
          (c₀ * Real.sqrt (n : ℝ) / ((2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) * ε)) := by
          dsimp [M_Z]; field_simp [hc₀_pos.ne', hε0.ne']
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (2 * (a : ℝ)) * δ) *
          (c₀ * Real.sqrt (n : ℝ) / ((2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) * ε)) :=
          mul_le_mul_of_nonneg_right (h14.le.trans hpow) (by positivity)
      _ = η ^ (a - 1) * (c₀ * ε * (n : ℝ)) := by rw [hη_pow]; ring
      _ ≤ η ^ (a - 1) * (#X' : ℝ) := mul_le_mul_of_nonneg_left hm_ge (by positivity)
  have hgood_ge := card_good_tuples_ge F_light (by positivity) hη_le1 (by dsimp [M_Z]; positivity)
    hM_Z_le h_den
  have hbad_le := card_bad_tuples_le G₁ (X' := X') (Y_low := Y_low) (a := a) hn1
    ((Finset.card_le_card (filter_subset _ X)).trans hXn)
    ((Finset.card_le_card sdiff_subset).trans hYn) (by dsimp [K]; positivity)
    fun y hy ↦ le_of_lt (lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.mp hy).2
      (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hge⟩))
  have hgood_gt_bad : (a : ℝ) ^ 3 * K ^ 3 * (n : ℝ) ^ a / Real.sqrt (n : ℝ) <
      η ^ (a * (a + 1) / 2) * (#X' : ℝ) ^ a := by
    have hsum_deg : 2 * (a * (a + 1) / 2) + a = a ^ 2 + 2 * a := by
      have : 2 ∣ a * (a + 1) := (Nat.even_mul_succ_self a).two_dvd
      nlinarith [Nat.mul_div_cancel' this]
    have hc1_eq : η ^ (a * (a + 1) / 2) * (c₀ * ε * (n : ℝ)) ^ a =
        c₁ * ε ^ (a ^ 2 + 2 * a) * (n : ℝ) ^ a := by
      have hε_pow : (ε ^ 2) ^ (a * (a + 1) / 2) * ε ^ a = ε ^ (a ^ 2 + 2 * a) := by
        rw [← pow_mul, ← pow_add, hsum_deg]
      dsimp [η]; rw [div_pow, mul_pow (c₀ * ε) (n : ℝ), mul_pow c₀ ε]
      calc (ε ^ 2) ^ (a * (a + 1) / 2) / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2) *
            (c₀ ^ a * ε ^ a * (n : ℝ) ^ a)
          = (c₀ ^ a / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2)) *
              ((ε ^ 2) ^ (a * (a + 1) / 2) * ε ^ a) * (n : ℝ) ^ a := by ring
        _ = c₁ * ε ^ (a ^ 2 + 2 * a) * (n : ℝ) ^ a := by rw [hε_pow]
    have h14 : (a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁ + 1 < (n : ℝ) ^ ((1 : ℝ) / 4) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hnR_big
    have hpow := Real.rpow_le_rpow_of_exponent_le hnR_ge1
      (by linarith : (1 : ℝ) / 4 ≤ 1 / 2 - ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * δ)
    have hε_sq : (a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁ <
        ε ^ (a ^ 2 + 2 * a + 3) * Real.sqrt (n : ℝ) := by
      have h1 := rpow_sub_mul_sqrt_eq hnR_pos (a ^ 2 + 2 * a + 3) δ
      rw [show ((a ^ 2 + 2 * a + 3 : ℕ) : ℝ) = (a : ℝ) ^ 2 + 2 * (a : ℝ) + 3 by
        push_cast; ring] at h1
      rw [h1]; linarith
    have hstep : (a : ℝ) ^ 3 * K ^ 3 * (n : ℝ) ^ a / Real.sqrt (n : ℝ) <
        c₁ * ε ^ (a ^ 2 + 2 * a) * (n : ℝ) ^ a := by
      have hK_eq : K = 32 * (a : ℝ) ^ 2 * (L : ℝ) / ε := rfl
      rw [hK_eq]
      have hlt := mul_lt_mul_of_pos_left hε_sq (by positivity : 0 < c₁ * (n : ℝ) ^ a /
        (ε ^ 3 * Real.sqrt (n : ℝ)))
      rw [show ε ^ (a ^ 2 + 2 * a + 3) = ε ^ (a ^ 2 + 2 * a) * ε ^ 3 by rw [← pow_add]] at hlt
      calc _ = c₁ * (n : ℝ) ^ a / (ε ^ 3 * Real.sqrt (n : ℝ)) *
              ((a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁) := by
            field_simp [hc₁_pos.ne', hε0.ne', (Real.sqrt_pos.mpr hnR_pos).ne']
        _ < c₁ * (n : ℝ) ^ a / (ε ^ 3 * Real.sqrt (n : ℝ)) *
              (ε ^ (a ^ 2 + 2 * a) * ε ^ 3 * Real.sqrt (n : ℝ)) := hlt
        _ = c₁ * ε ^ (a ^ 2 + 2 * a) * (n : ℝ) ^ a := by
            field_simp [hε0.ne', (Real.sqrt_pos.mpr hnR_pos).ne']
    calc _ < c₁ * ε ^ (a ^ 2 + 2 * a) * (n : ℝ) ^ a := hstep
      _ = η ^ (a * (a + 1) / 2) * (c₀ * ε * (n : ℝ)) ^ a := hc1_eq.symm
      _ ≤ η ^ (a * (a + 1) / 2) * (#X' : ℝ) ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_ge a) (by positivity)
  let goodSet := (Fintype.piFinset fun _ : Fin a ↦ X').filter fun f : Fin a → V' ↦
    Function.Injective f ∧ ∀ i j : Fin a, i ≠ j → F_light.Adj (f i) (f j)
  let badSet := (Fintype.piFinset fun _ : Fin a ↦ X').filter fun f : Fin a → V' ↦
    ∃ y ∈ Y_low, ∃ i j k : Fin a, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      G₁.Adj (f i) y ∧ G₁.Adj (f j) y ∧ G₁.Adj (f k) y
  have hcard_lt : #badSet < #goodSet := by
    exact_mod_cast hbad_le.trans_lt (hgood_gt_bad.trans_le hgood_ge)
  obtain ⟨f, hfg, hfb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  exact ⟨f, (mem_filter.mp hfg).2.1,
    fun i ↦ (Finset.filter_subset _ X) (Fintype.mem_piFinset.mp (mem_filter.mp hfg).1 i),
    fun i j hij ↦ by
      obtain ⟨y, hy⟩ := Finset.card_pos.mp ((mem_filter.mp hfg).2.2 i j hij).2.2.2.1
      exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩,
    fun hex ↦ hfb (mem_filter.mpr ⟨(mem_filter.mp hfg).1, hex⟩)⟩

private theorem card_edgeFinset_lt_of_bipartite_maxDegree_two_free_cycleGraph_four
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ) (hdeg : ∀ y ∈ B, H.degree y ≤ 2)
    (hfree : (cycleGraph 4).Free H) (ha2 : 2 ≤ #A) :
    let a : ℕ := #A; let b : ℕ := #B; let L : ℕ := a.choose 2 + a + b
    let δ : ℝ := 1 / (4 * (a : ℝ) ^ 2 + 8 * (a : ℝ) + 20)
    let c₀ : ℝ := 1 / (32 * (a : ℝ) * (L : ℝ))
    let c₁ : ℝ := c₀ ^ a / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2)
    let M₀ : ℝ := max (2 * ((a + b : ℕ) : ℝ)) (max (512 * (a : ℝ) ^ 2)
      (max (64 * (a : ℝ) * (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) / c₀)
        ((a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁ + 1)))
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Nat.ceil (M₀ ^ 4) + 1 ≤ Fintype.card V → H.Free G →
        (#G.edgeFinset : ℝ) < (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  intro a b L δ c₀ c₁ M₀ V _ G _ hnN hGfree
  classical
  by_contra! hE_ge
  set n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hnN
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_lt_n14 : M₀ < (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hn_gt : M₀ ^ 4 < (n : ℝ) := by
      have hceil := Nat.le_ceil (M₀ ^ 4)
      have hN_le : (Nat.ceil (M₀ ^ 4) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hn_gt (by positivity : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_natCast M₀ 4, ← Real.rpow_mul hM₀_pos.le,
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hpow
  set ε : ℝ := (n : ℝ) ^ (-δ)
  have hE_eps : ε * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (#G.edgeFinset : ℝ) := by
    rwa [rpow_neg_mul_rpow_eq hnR_pos]
  have h_peel_ub : ((a + b - 1 : ℕ) : ℝ) * (n : ℝ) < (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h14 : (2 * ((a + b : ℕ) : ℝ)) < (n : ℝ) ^ ((1 : ℝ) / 4) :=
      (le_max_left _ _).trans_lt hM₀_lt_n14
    have hδ14 : δ ≤ 1 / 4 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
      (by linarith : (1 : ℝ) / 4 ≤ 1 / 2 - δ)
    have hsplit : (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) =
        (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 2 - δ) / 2) := by
      have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hnR_pos, Real.rpow_one]
      dsimp [ε]; rw [h32, div_mul_eq_mul_div, mul_left_comm, rpow_neg_mul_rpow_eq hnR_pos]; ring
    have hab_le : ((a + b - 1 : ℕ) : ℝ) ≤ ((a + b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (a + b) 1
    rw [hsplit]; nlinarith
  have h_peel_thresh : (a + b - 1) * n < #G.edgeFinset := by
    have h1 : ((a + b - 1 : ℕ) : ℝ) * (n : ℝ) < ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have : 0 < ε * (n : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      linarith
    exact_mod_cast h1.trans_le hE_eps
  obtain ⟨V', hV'ne, hV'deg, hV'e⟩ := exists_induce_minDegree_ge_card_edgeFinset_ge G (a + b - 1)
    h_peel_thresh
  have hV'deg' : ∀ v : V', a + b ≤ (G.induce (V' : Set V)).degree v := fun v ↦ by
    have := hV'deg v; omega
  have hG'e : (ε / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      ((G.induce (V' : Set V)).edgeFinset.card : ℝ) := by
    have h2 : (#G.edgeFinset : ℝ) ≤ ((G.induce (V' : Set V)).edgeFinset.card : ℝ) +
        ((a + b - 1 : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hV'e
    linarith
  obtain ⟨G₁, inst₁, hG₁le, hG₁bip, hG₁card⟩ :=
    exists_isBipartite_le_two_mul_card_edgeFinset_ge (G.induce (V' : Set V))
  obtain ⟨Xs, Ys, hXYs⟩ := hG₁bip.exists_isBipartiteWith
  let Y : Finset V' := Ys.toFinset
  let X : Finset V' := Finset.univ \ Y
  have hXY_bip : G₁.IsBipartiteWith (X : Set V') (Y : Set V') :=
    ⟨Set.disjoint_left.mpr fun x hxX hxY ↦
        (Finset.mem_sdiff.mp (mem_coe.mp hxX)).2 (mem_coe.mp hxY),
      fun u v huv ↦ by
        rcases hXYs.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨mem_coe.mpr (Finset.mem_sdiff.mpr ⟨mem_univ _, fun h ↦
            Set.disjoint_left.mp hXYs.disjoint hu (Set.mem_toFinset.mp h)⟩),
            Set.mem_toFinset.mpr hv⟩
        · exact Or.inr ⟨Set.mem_toFinset.mpr hu, mem_coe.mpr (Finset.mem_sdiff.mpr
            ⟨mem_univ _, fun h ↦ Set.disjoint_left.mp hXYs.disjoint hv (Set.mem_toFinset.mp h)⟩)⟩⟩
  have hG₁e : (ε / 4) * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (#G₁.edgeFinset : ℝ) := by
    have h2 : ((G.induce (V' : Set V)).edgeFinset.card : ℝ) ≤ 2 * (#G₁.edgeFinset : ℝ) := by
      exact_mod_cast hG₁card
    linarith
  have hXn : #X ≤ n :=
    (Finset.card_le_univ X).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ V')
  have hYn : #Y ≤ n :=
    (Finset.card_le_univ Y).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ V')
  let F_heavy : SimpleGraph V' :=
    { Adj := fun u v ↦ u ≠ v ∧ u ∈ X ∧ v ∈ X ∧ L ≤ #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y)
      symm := ⟨fun _ _ ⟨hne, hu, hv, hc⟩ ↦ ⟨hne.symm, hv, hu, by simpa [and_comm] using hc⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  by_cases hK : ∃ U ⊆ X, #U = a ∧ ∀ u ∈ U, ∀ v ∈ U, u ≠ v → F_heavy.Adj u v
  · obtain ⟨U, _, hUa, hUadj⟩ := hK
    exact hGfree (embed_from_heavy_clique hBip hcov hdeg hV'ne hV'deg' (Y := Y) hG₁le hUa
      fun u hu v hv huv ↦ by
        have hmem : L ≤ #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) :=
          (hUadj u hu v hv huv).2.2.2
        dsimp [L, a, b] at hmem; omega)
  · push Not at hK
    have hheavy_ub : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ¬ F_heavy.Adj u v →
        #(Y.filter fun y ↦ G₁.Adj u y ∧ G₁.Adj v y) ≤ L := fun u hu v hv huv hn ↦ by
      by_contra! hlt; exact hn ⟨huv, hu, hv, hlt.le⟩
    obtain ⟨f, hf_inj, hfX, hf_light, hf_good⟩ := exists_light_clique_of_heavy_cliqueFree
      G₁ F_heavy hXY_bip ha2 hn1 hXn hYn rfl ((le_max_right _ _).trans_lt hM₀_lt_n14)
      hK hheavy_ub hG₁e
    exact hGfree (embed_from_light_clique hBip hcov hdeg hfree ha2 hV'deg' hG₁le hXY_bip
      sdiff_subset hf_inj hfX hf_light hf_good)

/-- **Conlon–Lee Extremal Bound**: for any finite `C_4`-free bipartite graph `H` on `(A, B)`
covering `W` such that `H.degree y ≤ 2` for all `y ∈ B`, there exist constants `C > 0` and
`δ > 0` such that `ex(n, H) ≤ C * n ^ (3 / 2 - δ)` for all `n : ℕ`. -/
theorem exists_const_delta_extremalNumber_le_of_bipartite_maxDegree_two_free_cycleGraph_four
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Finset W} (hBip : H.IsBipartiteWith (A : Set W) (B : Set W))
    (hcov : (A : Set W) ∪ (B : Set W) = Set.univ)
    (hdeg : ∀ y ∈ B, H.degree y ≤ 2) (hfree : (cycleGraph 4).Free H) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  rcases Nat.lt_or_ge #A 2 with ha1 | ha2
  · have hdeg1 : ∀ y ∈ B, H.degree y ≤ 1 := fun y hy ↦
      (isBipartiteWith_degree_le' hBip hy).trans (by omega)
    obtain ⟨C, hC, hbound⟩ := extremalNumber_le_const_rpow_of_bipartite_maxDegree_le
      hBip hcov (le_refl 1) hdeg1
    refine ⟨C, hC, 1 / 4, by norm_num, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 := hbound 0
      simp only [Nat.cast_zero, Nat.cast_one, div_one] at h0 ⊢
      rw [Real.zero_rpow (by norm_num : (2 : ℝ) - 1 ≠ 0), mul_zero] at h0
      rw [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 - 1 / 4 ≠ 0), mul_zero]
      exact h0
    · exact (hbound n).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num)) hC.le)
  · let a : ℕ := #A; let b : ℕ := #B; let L : ℕ := a.choose 2 + a + b
    let δ : ℝ := 1 / (4 * (a : ℝ) ^ 2 + 8 * (a : ℝ) + 20)
    let c₀ : ℝ := 1 / (32 * (a : ℝ) * (L : ℝ))
    let c₁ : ℝ := c₀ ^ a / (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a * (a + 1) / 2)
    let M₀ : ℝ := max (2 * ((a + b : ℕ) : ℝ)) (max (512 * (a : ℝ) ^ 2)
      (max (64 * (a : ℝ) * (2048 * (a : ℝ) ^ 2 * (L : ℝ)) ^ (a - 1) / c₀)
        ((a : ℝ) ^ 3 * (32 * (a : ℝ) ^ 2 * (L : ℝ)) ^ 3 / c₁ + 1)))
    let N : ℕ := Nat.ceil (M₀ ^ 4) + 1
    have hexp_pos : 0 < (3 : ℝ) / 2 - δ := by
      have : δ ≤ 1 / 4 := by
        dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    refine ⟨(N : ℝ) ^ 2, by positivity, δ, by dsimp [δ]; positivity, fun n ↦ ?_⟩
    conv_lhs => rw [← Fintype.card_fin n]
    rw [extremalNumber_le_iff_of_nonneg (V := Fin n) H (by positivity)]
    intro G _ hGfree
    rcases lt_or_ge n N with hnN | hnN
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hE : G.edgeFinset = ∅ := by ext e; rcases e with ⟨x, _⟩; exact Fin.elim0 x
        rw [hE, card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      · have hE_le : (#G.edgeFinset : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1 : #G.edgeFinset ≤ n.choose 2 := by
            simpa [Fintype.card_fin] using G.card_edgeFinset_le_card_choose_two
          have h2 : n.choose 2 ≤ N ^ 2 := by
            rw [Nat.choose_two_right]
            exact (Nat.div_le_self _ 2).trans
              ((Nat.mul_le_mul (Nat.le_refl n) (Nat.sub_le n 1)).trans
                (by rw [sq]; exact Nat.mul_le_mul hnN.le hnN.le))
          exact_mod_cast h1.trans h2
        exact hE_le.trans (by
          simpa using mul_le_mul_of_nonneg_left
            (Real.one_le_rpow (Nat.one_le_cast.mpr hn) hexp_pos.le) (by positivity))
    · have hlt := card_edgeFinset_lt_of_bipartite_maxDegree_two_free_cycleGraph_four
        hBip hcov hdeg hfree ha2 G (by rw [Fintype.card_fin]; exact hnN) hGfree
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      rw [Fintype.card_fin] at hlt
      exact hlt.le.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hN1))

end ConlonLee

/-! ### 2. Conlon–Lee Non-Vacuity and Sharpness Witnesses -/

section ConlonLeeWitnesses

/-- Joint non-vacuity witness for Conlon–Lee: `cycleGraph 6` is bipartite with `#A = 3 ≥ 2`,
right maximum degree `2`, `C_4`-free, and nontrivial (`≠ ⊥`). -/
theorem isBipartiteWith_cycleGraph_six_maxDegree_two_free_cycleGraph_four :
    ∃ A B : Finset (Fin 6),
      (cycleGraph 6).IsBipartiteWith (A : Set (Fin 6)) (B : Set (Fin 6)) ∧
        (A : Set (Fin 6)) ∪ (B : Set (Fin 6)) = Set.univ ∧ 2 ≤ #A ∧
        (∀ y ∈ B, (cycleGraph 6).degree y ≤ 2) ∧
        (cycleGraph 4).Free (cycleGraph 6) ∧ cycleGraph 6 ≠ ⊥ := by
  let A : Finset (Fin 6) := Finset.univ.filter fun i ↦ i.val % 2 = 0
  let B : Finset (Fin 6) := Finset.univ.filter fun i ↦ i.val % 2 = 1
  refine ⟨A, B, ⟨Finset.disjoint_coe.mpr (by decide), by decide⟩, ?_, by decide,
    fun y _ ↦ by rw [cycleGraph_degree_three_le], ?_, ?_⟩
  · ext x; fin_cases x <;> simp [A, B]
  · rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]; decide
  · intro hbot; have hadj : (cycleGraph 6).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj

/-- Sharpness of `(cycleGraph 4).Free H` in Conlon–Lee: `K_{2,2}` satisfies all bipartite and
right-degree-`2` hypotheses yet admits no `C * n ^ (3 / 2 - δ)` upper bound with `δ > 0`. -/
theorem not_exists_const_delta_extremalNumber_le_completeBipartiteGraph_two_two :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ) ≤
        C * (n : ℝ) ^ ((3 : ℝ) / 2 - δ) := by
  rintro ⟨C, hC, δ, hδ, hbound⟩
  have hcongr : ∀ n : ℕ, (extremalNumber n (cycleGraph 4) : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      C * (n : ℝ) ^ (-δ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.mpr hδ.ne')]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hr_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
      rw [extremalNumber_congr_right cycleGraphFourIsoCompleteBipartiteTwoTwo,
        div_le_iff₀ hr_pos, mul_assoc, ← Real.rpow_add hn_pos, neg_add_eq_sub]
      exact hbound n
  have ht0 : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop)
  have hle : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_extremalNumber_cycleGraph_four_div_rpow ht0 hcongr
  norm_num at hle

end ConlonLeeWitnesses

end SimpleGraph
