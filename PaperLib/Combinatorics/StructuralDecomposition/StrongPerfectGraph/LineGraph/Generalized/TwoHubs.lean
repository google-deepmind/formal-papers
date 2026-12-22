/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Generalized.AttachmentsInEndSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import Mathlib.Tactic.TypeStar

/-!
# A 3-connected graph with two hubs is `K₄`

This file proves a fact about finite graphs. Let `J` be 3-connected with an edge `b₁b₂` such that
every other vertex sees both `b₁` and `b₂` and has at most one more neighbour. Then `J` is `K₄`. It
is the graph part of the degenerate case in the proof about generalized line graphs.

## Main results

* `k4_of_two_hubs`: the graph is `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In a connected graph whose every vertex has at most one neighbour, any edge covers all
vertices. -/
private theorem eq_or_eq_of_connected_subsingleton_neighborSet
    {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    (hleaf : ∀ x : W, (H.neighborSet x).Subsingleton) {c d : W} (hcd : H.Adj c d)
    (w : W) : w = c ∨ w = d := by
  by_contra hw
  push Not at hw
  obtain ⟨p, hp⟩ := hconn.exists_isPath c w
  have hpnon : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hw.1)
  have hsnd : p.snd = d := hleaf c (p.adj_snd hpnon) hcd
  have hdmem : d ∈ p.support := by
    have hsndmem : p.snd ∈ p.support :=
      (List.tail_sublist p.support).subset (p.snd_mem_tail_support hpnon)
    simpa only [hsnd] using hsndmem
  exact (hp.isTrail.notMem_support_of_subsingleton_neighborSet
    hcd.ne.symm (Ne.symm hw.2) (hleaf d)) hdmem

/-- A 3-connected graph on four vertices is isomorphic to `K₄`. -/
private theorem k4_of_three_connected_card_four
    {U : Type*} [Fintype U] (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (hcard4 : Fintype.card U = 4) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  have hcomplete : ∀ x z : U, x ≠ z → J.Adj x z := by
    intro x z hxz
    have hdx : 3 ≤ (J.neighborSet x).ncard :=
      three_le_degree_of_three_connected J hJ x
    have hsub : J.neighborSet x ⊆ ((Set.univ : Set U) \ {x}) := by
      intro q hq
      exact ⟨Set.mem_univ q, fun h => J.irrefl (Set.mem_singleton_iff.mp h ▸ hq)⟩
    have hcard3 : ((Set.univ : Set U) \ {x}).ncard = 3 := by
      rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ x), Set.ncard_univ,
        Nat.card_eq_fintype_card, hcard4]
    have heq : J.neighborSet x = (Set.univ : Set U) \ {x} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    rw [← SimpleGraph.mem_neighborSet, heq]
    exact ⟨Set.mem_univ z, fun h => hxz (Set.mem_singleton_iff.mp h).symm⟩
  exact ⟨⟨Fintype.equivFinOfCardEq hcard4, by
    intro x z
    simp only [SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun h => hcomplete x z h, fun h => h.ne⟩⟩⟩

/-- If deleting two hubs leaves maximum degree one, while every remaining vertex sees
both hubs, then a 3-connected graph is `K₄`. -/
theorem k4_of_two_hubs
    {U : Type*} [Finite U] (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (b₁ b₂ : U)
    (hout : ∀ w : U, w ≠ b₁ → w ≠ b₂ →
      {v : U | J.Adj w v ∧ v ≠ b₁ ∧ v ≠ b₂}.Subsingleton) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have := Fintype.ofFinite U
  classical
  have hdeg₁ : 3 ≤ (J.neighborSet b₁).ncard :=
    three_le_degree_of_three_connected J hJ b₁
  obtain ⟨c, -, hcb₁ne, hcb₂ne⟩ := exists_mem_ne_two hdeg₁ b₁ b₂
  have hdegc : 3 ≤ (J.neighborSet c).ncard :=
    three_le_degree_of_three_connected J hJ c
  obtain ⟨d, hcd, hdb₁, hdb₂⟩ := exists_mem_ne_two hdegc b₁ b₂
  let T : Set U := ({b₁, b₂} : Set U)ᶜ
  have hcT : c ∈ T := fun hc => hc.elim hcb₁ne hcb₂ne
  have hdT : d ∈ T := fun hd => hd.elim hdb₁ hdb₂
  have hpaircard : ({b₁, b₂} : Set U).ncard < 3 := by
    have hle := Set.ncard_insert_le b₁ ({b₂} : Set U)
    rw [Set.ncard_singleton] at hle
    omega
  have hTconn : (J.induce T).Connected := by
    simpa [T] using hJ.connected_induce_compl ({b₁, b₂} : Set U) hpaircard
  have hleaf : ∀ x : T, ((J.induce T).neighborSet x).Subsingleton := by
    intro x y hy z hz
    apply Subtype.ext
    apply hout x.val
      (fun h => x.property (Or.inl h)) (fun h => x.property (Or.inr h))
    · exact ⟨hy, fun h => y.property (Or.inl h), fun h => y.property (Or.inr h)⟩
    · exact ⟨hz, fun h => z.property (Or.inl h), fun h => z.property (Or.inr h)⟩
  have hTpair : ∀ w : U, w ∈ T → w = c ∨ w = d := by
    intro w hwT
    rcases eq_or_eq_of_connected_subsingleton_neighborSet hTconn hleaf
      (c := ⟨c, hcT⟩) (d := ⟨d, hdT⟩) hcd ⟨w, hwT⟩ with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hUsub : (Set.univ : Set U) ⊆ ({b₁, b₂, c, d} : Set U) := by
    intro w _
    by_cases hw₁ : w = b₁
    · subst w; simp
    by_cases hw₂ : w = b₂
    · subst w; simp
    rcases hTpair w (fun hw => hw.elim hw₁ hw₂) with rfl | rfl <;> simp
  have hcardle : Fintype.card U ≤ 4 := by
    have hle := Set.ncard_le_ncard hUsub (Set.toFinite _)
    have hfour : ({b₁, b₂, c, d} : Set U).ncard ≤ 4 := by
      calc
        ({b₁, b₂, c, d} : Set U).ncard
            ≤ ({b₂, c, d} : Set U).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({c, d} : Set U).ncard + 2 := by
          have := Set.ncard_insert_le b₂ ({c, d} : Set U)
          omega
        _ ≤ ({d} : Set U).ncard + 3 := by
          have := Set.ncard_insert_le c ({d} : Set U)
          omega
        _ = 4 := by rw [Set.ncard_singleton]
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hle.trans hfour
  have hcard4 : Fintype.card U = 4 := by
    have hcardgt := hJ.lt_card.trans_eq Nat.card_eq_fintype_card
    omega
  exact k4_of_three_connected_card_four J hJ hcard4

end PaperLib.PerfectGraph
