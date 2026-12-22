/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Reliability.Substitution
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cycle-Gadget Edge Substitution Formulas

This module proves the cycle-gadget reliability identity for all-terminal reliability under
two-terminal edge substitution `C_m[H(u, v)]` across all `m ≥ 1`:
`R(C_m[H(u, v)]; q) = R(H; q) ^ (m - 1) * (R(H; q) + m * S(H; u, v; q))`.

We establish the formula on the canonical cycle graphs: `Graph.bouquet` for `m = 1`, `Graph.banana`
for `m = 2`, and `Graph.ofSimpleGraph (SimpleGraph.cycleGraph m)` for `m ≥ 3`.

## Main declarations

* `Graph.Reliability.instFiniteEdgeSetBanana`: edge-set finiteness for finite-edge `Graph.banana`
  (and `Graph.bouquet`).
* `Graph.reliabilityPoly_bouquet_singleton_edgeSubst`,
  `Graph.reliability_bouquet_singleton_edgeSubst`: `m = 1` cycle-gadget identity on the single-loop
  bouquet `K₁^∘[H(u, v)]`.
* `Graph.reliabilityPoly_banana_pair_edgeSubst`,
  `Graph.reliability_banana_pair_edgeSubst`: `m = 2` cycle-gadget identity on the parallel-pair
  multigraph `K₂^{‖2}[H(u, v)]`.
* `SimpleGraph.reliabilityPoly_cycleGraph_edgeSubst`,
  `SimpleGraph.reliability_cycleGraph_edgeSubst`: cycle-gadget reliability identity for
  `C_m[H(u, v)]` across all `m ≥ 3`.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Graph Graph.Reliability

namespace Graph

section BouquetAndBananaGadgets

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}

namespace Reliability

/-- Any finite edge set `F : Set β` gives a finite edge set on `Graph.banana u v F` (and hence
on `Graph.bouquet u F`). -/
scoped instance instFiniteEdgeSetBanana (u v : α) (F : Set β) [Finite F] :
    Finite E(Graph.banana u v F) := by
  rw [edgeSet_banana]
  infer_instance

end Reliability

/-- **`m = 1` Cycle-Gadget Formula (Single-Loop Bouquet)**: replacing the unique loop of
`Graph.bouquet x {e₀}` by `(H, u, v)` yields
`Rel((bouquet x {e₀})[H(u, v)]; q) = Rel(H; q) + splitRel(H; u, v; q)`. -/
theorem reliabilityPoly_bouquet_singleton_edgeSubst (x : α) (e₀ : β) {H : Graph γ δ} [Finite E(H)]
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H)) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.bouquet x {e₀}) →
      (Graph.bouquet x {e₀}).IsLink e (src e) (dst e)) :
    ((Graph.bouquet x {e₀}).edgeSubst H u v src dst hdir).reliabilityPoly =
      H.reliabilityPoly + H.splitReliabilityPoly u v := by
  classical
  let G := Graph.bouquet x {e₀}
  let E₀ : Finset β := {e₀}
  have hE₀ : (E₀ : Set β) = E(G) := by
    rw [Finset.coe_singleton, edgeSet_banana]
  have hGne : V(G).Nonempty := ⟨x, by simp [G]⟩
  rw [G.reliabilityPoly_edgeSubst_eq_sum hGne huv hu hv src dst hdir hE₀]
  have hconn : ∀ S : Finset β, (G.restrict (S : Set β)).Connected := fun S ↦
    connected_of_vertexSet_eq_singleton (x := x) (by simp [G])
  have hfilt :
      E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) =
        {{e₀}, ∅} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, hconn, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    rw [Finset.subset_singleton_iff]
    tauto
  have hne : ({e₀} : Finset β) ≠ ∅ := (Finset.singleton_nonempty e₀).ne_empty
  rw [hfilt, Finset.sum_pair hne, Finset.card_singleton, Finset.card_empty, Nat.sub_self,
    Nat.sub_zero, pow_one, pow_zero, pow_one, pow_zero, mul_one, one_mul]

/-- Ring evaluation of `reliabilityPoly_bouquet_singleton_edgeSubst`. -/
theorem reliability_bouquet_singleton_edgeSubst (x : α) (e₀ : β) {H : Graph γ δ} [Finite E(H)]
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H)) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.bouquet x {e₀}) →
      (Graph.bouquet x {e₀}).IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R) :
    ((Graph.bouquet x {e₀}).edgeSubst H u v src dst hdir).reliability q =
      H.reliability q + H.splitReliability u v q := by
  rw [reliability_def, reliabilityPoly_bouquet_singleton_edgeSubst x e₀ huv hu hv src dst hdir,
    Polynomial.eval₂_add, ← reliability_def, ← splitReliability_def]

/-- **`m = 2` Cycle-Gadget Formula (Parallel Pair `C₂`)**: replacing the two parallel edges of
`Graph.banana a b {e₁, e₂}` (`a ≠ b`, `e₁ ≠ e₂`) by `(H, u, v)` yields
`Rel(C₂[H(u, v)]; q) = Rel(H; q) * (Rel(H; q) + 2 * splitRel(H; u, v; q))`. -/
theorem reliabilityPoly_banana_pair_edgeSubst {a b : α} (hab : a ≠ b) {e₁ e₂ : β} (he : e₁ ≠ e₂)
    {H : Graph γ δ} [Finite E(H)] {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.banana a b {e₁, e₂}) →
      (Graph.banana a b {e₁, e₂}).IsLink e (src e) (dst e)) :
    ((Graph.banana a b {e₁, e₂}).edgeSubst H u v src dst hdir).reliabilityPoly =
      H.reliabilityPoly * (H.reliabilityPoly + 2 * H.splitReliabilityPoly u v) := by
  classical
  let G := Graph.banana a b {e₁, e₂}
  let E₀ : Finset β := {e₁, e₂}
  have hE₀ : (E₀ : Set β) = E(G) := by
    rw [Finset.coe_insert, Finset.coe_singleton, edgeSet_banana]
  have hE₀card : E₀.card = 2 := Finset.card_pair he
  have hGne : V(G).Nonempty := ⟨a, by simp [G]⟩
  rw [G.reliabilityPoly_edgeSubst_eq_sum hGne huv hu hv src dst hdir hE₀]
  have hconn_iff : ∀ S : Finset β, S ⊆ E₀ →
      ((G.restrict (S : Set β)).Connected ↔ S.Nonempty) := by
    intro S hSE
    constructor
    · intro hconn
      rw [← Finset.ne_empty_iff_nonempty]
      rintro rfl
      obtain ⟨-, ⟨p⟩⟩ :=
        reachable_def.mp (hconn.reachable (x := a) (y := b) (by simp [G]) (by simp [G]))
      cases p with
      | nil => exact hab rfl
      | cons _ h _ => simp at h
    · rintro ⟨e, heS⟩
      have heE : e ∈ ({e₁, e₂} : Set β) := by simpa [E₀] using hSE heS
      have hlink : (G.restrict (S : Set β)).IsLink e a b := ⟨heS, by simpa [G] using heE⟩
      rw [connected_iff_forall_reachable]
      refine ⟨⟨a, by simp [G]⟩, fun x y hx hy ↦ ?_⟩
      simp only [vertexSet_restrict, G, vertexSet_banana, mem_insert_iff,
        mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Reachable.refl (by simp [G])
      · exact hlink.reachable
      · exact hlink.symm.reachable
      · exact Reachable.refl (by simp [G])
  have hfilt :
      E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) =
        insert E₀ (E₀.powersetCard 1) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSE, hconn⟩
      have hne := (hconn_iff S hSE).mp hconn
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hne
      have hle : S.card ≤ 2 := (Finset.card_le_card hSE).trans_eq hE₀card
      rcases Nat.eq_or_lt_of_le hle with hcard2 | hlt
      · left
        exact Finset.eq_of_subset_of_card_le hSE (by omega)
      · right
        exact ⟨hSE, by omega⟩
    · rintro (rfl | ⟨hSE, hcard⟩)
      · refine ⟨Subset.rfl, (hconn_iff E₀ Subset.rfl).mpr ?_⟩
        exact ⟨e₁, Finset.mem_insert_self _ _⟩
      · exact ⟨hSE, (hconn_iff S hSE).mpr (Finset.card_pos.mp (by omega))⟩
  have hnotMem : E₀ ∉ E₀.powersetCard 1 := by
    rw [Finset.mem_powersetCard]
    intro ⟨_, hcard⟩
    omega
  rw [hfilt, Finset.sum_insert hnotMem, hE₀card, Nat.sub_self, pow_zero, mul_one]
  have hsum_card :
      (∑ S ∈ E₀.powersetCard 1,
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (2 - S.card)) =
      (2 : Polynomial ℤ) * (H.reliabilityPoly * H.splitReliabilityPoly u v) := by
    have hconst : ∀ S ∈ E₀.powersetCard 1,
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (2 - S.card) =
          H.reliabilityPoly * H.splitReliabilityPoly u v := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2, pow_one, show (2 - 1 : ℕ) = 1 by decide, pow_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hE₀card,
      Nat.choose_one_right, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hsum_card]
  ring

/-- Ring evaluation of `reliabilityPoly_banana_pair_edgeSubst`. -/
theorem reliability_banana_pair_edgeSubst {a b : α} (hab : a ≠ b) {e₁ e₂ : β} (he : e₁ ≠ e₂)
    {H : Graph γ δ} [Finite E(H)] {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.banana a b {e₁, e₂}) →
      (Graph.banana a b {e₁, e₂}).IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R) :
    ((Graph.banana a b {e₁, e₂}).edgeSubst H u v src dst hdir).reliability q =
      H.reliability q * (H.reliability q + 2 * H.splitReliability u v q) := by
  rw [reliability_def, reliabilityPoly_banana_pair_edgeSubst hab he huv hu hv src dst hdir,
    Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_ofNat,
    ← reliability_def, ← splitReliability_def]

end BouquetAndBananaGadgets

end Graph

namespace SimpleGraph

section CycleSubstitution

private theorem cycleGraph_edgeFinset_card {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hdeg := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp_rw [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hdeg
  omega

private theorem ofSimpleGraph_restrict_eq_ofSimpleGraph_fromEdgeSet {V : Type*}
    {G : SimpleGraph V} {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict S = Graph.ofSimpleGraph (fromEdgeSet S) := by
  refine Graph.ext rfl fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨heS, rfl, heG⟩
    refine ⟨rfl, ?_⟩
    rw [mem_edgeSet, fromEdgeSet_adj]
    exact ⟨heS, G.ne_of_adj heG⟩
  · rintro ⟨rfl, heS⟩
    rw [mem_edgeSet, fromEdgeSet_adj] at heS
    exact ⟨heS.1, rfl, hS heS.1⟩

private theorem ofSimpleGraph_restrict_connected_iff_of_subset {V : Type*}
    {G : SimpleGraph V} {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    ((Graph.ofSimpleGraph G).restrict S).Connected ↔ (fromEdgeSet S).Connected := by
  rw [ofSimpleGraph_restrict_eq_ofSimpleGraph_fromEdgeSet hS,
    ← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
    SimpleGraph.card_connectedComponent_eq_one_iff]

private theorem restrict_ofSimpleGraph_cycleGraph_connected_iff {m : ℕ} (hm : 3 ≤ m)
    {S : Finset (Sym2 (Fin m))} (hS : S ⊆ (cycleGraph m).edgeFinset) :
    ((Graph.ofSimpleGraph (cycleGraph m)).restrict (S : Set (Sym2 (Fin m)))).Connected ↔
      m - 1 ≤ S.card := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hS_sub : (S : Set (Sym2 (Fin (n + 3)))) ⊆ (cycleGraph (n + 3)).edgeSet := by
    rw [← coe_edgeFinset]
    exact Finset.coe_subset.mpr hS
  have hEcard : (cycleGraph (n + 3)).edgeFinset.card = n + 3 :=
    cycleGraph_edgeFinset_card (by omega)
  constructor
  · intro hconn
    let GS := (Graph.ofSimpleGraph (cycleGraph (n + 3))).restrict
      (S : Set (Sym2 (Fin (n + 3))))
    have hVfin : Finite V(GS) := by
      rw [Graph.vertexSet_restrict, Graph.vertexSet_ofSimpleGraph]
      exact Set.finite_univ.to_subtype
    have hEfin : Finite E(GS) := by
      rw [Graph.edgeSet_restrict, Graph.edgeSet_ofSimpleGraph,
        Set.inter_eq_self_of_subset_right hS_sub]
      exact S.finite_toSet.to_subtype
    have hle := @Graph.ncard_vertexSet_le_ncard_edgeSet_add_componentCount _ _ GS hVfin hEfin
    have hVcard : V(GS).ncard = n + 3 := by
      rw [Graph.vertexSet_restrict, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ, Nat.card_fin]
    have hEcardS : E(GS).ncard = S.card := by
      rw [Graph.edgeSet_restrict, Graph.edgeSet_ofSimpleGraph,
        Set.inter_eq_self_of_subset_right hS_sub, Set.ncard_coe_finset]
    have hcomp : GS.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr hconn
    omega
  · intro hcard
    have hScard_le : S.card ≤ n + 3 := by
      calc
        S.card ≤ (cycleGraph (n + 3)).edgeFinset.card := Finset.card_le_card hS
        _ = n + 3 := hEcard
    rw [ofSimpleGraph_restrict_connected_iff_of_subset hS_sub]
    rcases Nat.eq_or_lt_of_le hScard_le with hfull | hlt
    · have hSeq : S = (cycleGraph (n + 3)).edgeFinset :=
        Finset.eq_of_subset_of_card_le hS (by omega)
      have hfrom : fromEdgeSet (S : Set (Sym2 (Fin (n + 3)))) = cycleGraph (n + 3) := by
        rw [hSeq, coe_edgeFinset, fromEdgeSet_edgeSet]
      rw [hfrom]
      exact connected_cycleGraph_add_one (n := n + 2)
    · have hne : ((cycleGraph (n + 3)).edgeFinset \ S).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hsub : (cycleGraph (n + 3)).edgeFinset ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨e, he_sdiff⟩ := hne
      obtain ⟨he_mem, he_not⟩ := Finset.mem_sdiff.mp he_sdiff
      have hS_sub_erase : S ⊆ (cycleGraph (n + 3)).edgeFinset.erase e :=
        Finset.subset_erase.mpr ⟨hS, he_not⟩
      have hcard_erase : ((cycleGraph (n + 3)).edgeFinset.erase e).card = n + 2 := by
        rw [Finset.card_erase_of_mem he_mem, hEcard]
        omega
      have hSeq : S = (cycleGraph (n + 3)).edgeFinset.erase e :=
        Finset.eq_of_subset_of_card_le hS_sub_erase (by omega)
      have hi_exists : ∃ i : Fin (n + 3), e = s(i, i + 1) := by
        rw [mem_edgeFinset] at he_mem
        induction e with | mk a b =>
          rw [mem_edgeSet, cycleGraph_adj] at he_mem
          rcases he_mem with h1 | h1
          · have ha : a = b + 1 := by rw [sub_eq_iff_eq_add.mp h1, add_comm 1 b]
            exact ⟨b, by rw [ha, Sym2.eq_swap]⟩
          · have hb : b = a + 1 := by rw [sub_eq_iff_eq_add.mp h1, add_comm 1 a]
            exact ⟨a, by rw [hb]⟩
      obtain ⟨i, rfl⟩ := hi_exists
      let φ : Fin (n + 3) → Fin (n + 3) := fun k ↦ i + 1 + k
      let hhom : pathGraph (n + 3) →g fromEdgeSet (S : Set (Sym2 (Fin (n + 3)))) :=
        { toFun := φ
          map_rel' := by
            intro k l hkl
            rw [pathGraph_adj] at hkl
            have hadj_step : ∀ {a b : Fin (n + 3)}, a.val + 1 = b.val →
                (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Adj (φ a) (φ b) := by
              intro a b hab
              have hbe : b = a + 1 := Fin.ext <| by
                rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by rw [hab]; exact b.isLt)]
                exact hab.symm
              have hadj_c : (cycleGraph (n + 3)).Adj (φ a) (φ b) := by
                rw [cycleGraph_adj]
                right
                dsimp [φ]
                rw [hbe]
                abel
              have hne_edge : s(φ a, φ b) ≠ s(i, i + 1) := by
                intro heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · have hb0 : b = 0 := by
                    dsimp [φ] at hb
                    exact add_left_cancel (hb.trans (add_zero (i + 1)).symm)
                  have : b.val = 0 := by rw [hb0]; rfl
                  omega
                · have ha0 : a = 0 := by
                    dsimp [φ] at ha
                    exact add_left_cancel (ha.trans (add_zero (i + 1)).symm)
                  have hb1 : b = 1 := by rw [hbe, ha0, zero_add]
                  dsimp [φ] at hb
                  rw [hb1] at hb
                  have h2 : i + (1 + 1) = i + 0 := by
                    simpa [add_assoc] using hb
                  have h2' : (1 + 1 : Fin (n + 3)) = 0 := add_left_cancel h2
                  have hval := congrArg Fin.val h2'
                  rw [Fin.val_add, Fin.val_one, Fin.val_zero,
                    Nat.mod_eq_of_lt (by omega : 1 + 1 < n + 3)] at hval
                  omega
              have hmemS : s(φ a, φ b) ∈ (S : Set (Sym2 (Fin (n + 3)))) := by
                rw [hSeq, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, mem_edgeFinset,
                  mem_edgeSet, Set.mem_singleton_iff]
                exact ⟨hadj_c, hne_edge⟩
              rw [fromEdgeSet_adj]
              exact ⟨hmemS, hadj_c.ne⟩
            rcases hkl with hkl | hlk
            · exact hadj_step hkl
            · exact (hadj_step hlk).symm }
      have hpre : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Preconnected := by
        intro x y
        have hpath : (pathGraph (n + 3)).Reachable (x - (i + 1)) (y - (i + 1)) :=
          (connected_pathGraph.mpr (by omega)).preconnected _ _
        have hmapped : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable
            (φ (x - (i + 1))) (φ (y - (i + 1))) := hpath.map hhom
        have hx : φ (x - (i + 1)) = x := add_sub_cancel _ x
        have hy : φ (y - (i + 1)) = y := add_sub_cancel _ y
        rwa [hx, hy] at hmapped
      exact ⟨hpre⟩

/-- **Cycle Gadget Substitution Formula**: for any `m ≥ 3` and finite-edge gadget `(H, u, v)`
with `u ≠ v ∈ V(H)`,
`Rel(C_m[H(u,v)]; q) = Rel(H; q)^(m - 1) * (Rel(H; q) + m * splitRel(H; u, v; q))`. -/
theorem reliabilityPoly_cycleGraph_edgeSubst {m : ℕ} (hm : 3 ≤ m)
    {γ δ : Type*} {H : Graph γ δ} [Finite E(H)]
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : Sym2 (Fin m) → Fin m)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.ofSimpleGraph (cycleGraph m)) →
      (Graph.ofSimpleGraph (cycleGraph m)).IsLink e (src e) (dst e)) :
    ((Graph.ofSimpleGraph (cycleGraph m)).edgeSubst H u v src dst hdir).reliabilityPoly =
      H.reliabilityPoly ^ (m - 1) *
        (H.reliabilityPoly + (m : Polynomial ℤ) * H.splitReliabilityPoly u v) := by
  classical
  let G := Graph.ofSimpleGraph (cycleGraph m)
  let E₀ : Finset (Sym2 (Fin m)) := (cycleGraph m).edgeFinset
  have hE₀ : (E₀ : Set (Sym2 (Fin m))) = E(G) := by
    rw [coe_edgeFinset, Graph.edgeSet_ofSimpleGraph]
  have hE₀card : E₀.card = m := cycleGraph_edgeFinset_card hm
  have hGne : V(G).Nonempty := ⟨⟨0, by omega⟩, by simp [G]⟩
  rw [G.reliabilityPoly_edgeSubst_eq_sum hGne huv hu hv src dst hdir hE₀]
  have hfilt :
      E₀.powerset.filter (fun S : Finset (Sym2 (Fin m)) ↦ (G.restrict (S : Set _)).Connected) =
        insert E₀ (E₀.powersetCard (m - 1)) := by
    ext S
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hSE, hconn⟩
      have hcard := (restrict_ofSimpleGraph_cycleGraph_connected_iff hm hSE).mp hconn
      have hle : S.card ≤ m := by
        calc
          S.card ≤ E₀.card := Finset.card_le_card hSE
          _ = m := hE₀card
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · left
        exact Finset.eq_of_subset_of_card_le hSE (by omega)
      · right
        exact ⟨hSE, by omega⟩
    · rintro (rfl | ⟨hSE, hcard⟩)
      · exact ⟨Subset.rfl, (restrict_ofSimpleGraph_cycleGraph_connected_iff hm Subset.rfl).mpr
          (by rw [hE₀card]; omega)⟩
      · exact ⟨hSE, (restrict_ofSimpleGraph_cycleGraph_connected_iff hm hSE).mpr (by omega)⟩
  have hnotMem : E₀ ∉ E₀.powersetCard (m - 1) := by
    rw [Finset.mem_powersetCard]
    intro ⟨_, hcard⟩
    omega
  rw [hfilt, Finset.sum_insert hnotMem, hE₀card, Nat.sub_self, pow_zero, mul_one]
  have hsum_card :
      (∑ S ∈ E₀.powersetCard (m - 1),
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (m - S.card)) =
      (m : Polynomial ℤ) * (H.reliabilityPoly ^ (m - 1) * H.splitReliabilityPoly u v) := by
    have hconst : ∀ S ∈ E₀.powersetCard (m - 1),
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (m - S.card) =
          H.reliabilityPoly ^ (m - 1) * H.splitReliabilityPoly u v := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2, show m - (m - 1) = 1 by omega, pow_one]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hE₀card,
      Nat.choose_symm (by omega : 1 ≤ m), Nat.choose_one_right, nsmul_eq_mul]
  rw [hsum_card, show H.reliabilityPoly ^ m = H.reliabilityPoly ^ ((m - 1) + 1) from
    congrArg (H.reliabilityPoly ^ ·) (by omega), pow_add, pow_one]
  ring

/-- Ring evaluation of the cycle-gadget substitution formula for `C_m[H(u, v)]` (`m ≥ 3`). -/
theorem reliability_cycleGraph_edgeSubst {m : ℕ} (hm : 3 ≤ m)
    {γ δ : Type*} {H : Graph γ δ} [Finite E(H)]
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : Sym2 (Fin m) → Fin m)
    (hdir : ∀ ⦃e⦄, e ∈ E(Graph.ofSimpleGraph (cycleGraph m)) →
      (Graph.ofSimpleGraph (cycleGraph m)).IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R) :
    ((Graph.ofSimpleGraph (cycleGraph m)).edgeSubst H u v src dst hdir).reliability q =
      H.reliability q ^ (m - 1) *
        (H.reliability q + (m : R) * H.splitReliability u v q) := by
  rw [Graph.reliability_def, reliabilityPoly_cycleGraph_edgeSubst hm huv hu hv src dst hdir,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_natCast, ← Graph.reliability_def, ← Graph.splitReliability_def]

end CycleSubstitution

end SimpleGraph

end
