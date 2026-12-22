module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.WhitneyRank
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Coeff

/-!
# Leading Coefficients and Farrell's Codegree-3 Chromatic Formula

This module establishes explicit subgraph-count formulas for the leading codegree coefficients
of the chromatic polynomial `P_G(X)`:

- Codegree `0`: `P_G(X)[X^{|V|}] = 1`.
- Codegree `1`: `P_G(X)[X^{|V| - 1}] = -|E(G)|`.
- Codegree `2`: `P_G(X)[X^{|V| - 2}] = \binom{|E(G)|}{2} - t(K_3, G)`.
- Codegree `3` (Farrell's formula):
  `P_G(X)[X^{|V| - 3}] = -\binom{|E(G)|}{3} + (|E(G)| - 2) t(K_3, G)
    + t_{\mathrm{ind}}(C_4, G) - 2 t_{\mathrm{ind}}(K_4, G)`.

## Main declarations

- `SimpleGraph.coeff_chromaticPolynomial_card_sub_zero`
- `SimpleGraph.card_cliqueFinset_eq_inducedSubgraphCopyCount_top`
- `SimpleGraph.coeff_chromaticPolynomial_card_sub_one`
- `SimpleGraph.coeff_chromaticPolynomial_card_sub_two`
- `SimpleGraph.coeff_chromaticPolynomial_card_sub_three`

## References

* Tristram Bogart, Santiago Jiménez-Salazar, *Strongly regular graph, strongly polynomial
  sequences, and two-level polynomials*, arXiv:2609.32077 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Polynomial

namespace SimpleGraph

/-! ### 1. Codegrees `0`, `1`, and `2` -/

section LeadingCodegrees

/-- The coefficient of `X^{|V|}` in `P_G(X)` is `1`. -/
theorem coeff_chromaticPolynomial_card_sub_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Fintype.card V) = 1 := by
  rw [← G.natDegree_chromaticPolynomial]
  exact G.monic_chromaticPolynomial.leadingCoeff

/-- The number of `k`-cliques `G.cliqueFinset k` equals `G.inducedSubgraphCopyCount K_k`. -/
theorem card_cliqueFinset_eq_inducedSubgraphCopyCount_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    #(G.cliqueFinset k) = G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin k)) := by
  have haut : Nat.card ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) = k.factorial := by
    have heqv : ((⊤ : SimpleGraph (Fin k)) ≃g (⊤ : SimpleGraph (Fin k))) ≃ Equiv.Perm (Fin k) :=
      { toFun := fun e ↦ e.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ σ.injective.ne_iff⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hmul := G.copyCount_mul_card_aut (⊤ : SimpleGraph (Fin k))
  rw [haut, G.labelledCopyCount_top, Fintype.card_fin,
    ← G.inducedSubgraphCopyCount_top (W := Fin k)] at hmul
  exact (Nat.mul_right_cancel (Nat.factorial_pos k) (hmul.trans (mul_comm _ _))).symm

private noncomputable def cliqueEdgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : Finset V) : Finset (Sym2 V) :=
  by
    classical
    exact G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ T

private lemma cliqueEdgeFinset_subset {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (T : Finset V) :
    cliqueEdgeFinset G T ⊆ G.edgeFinset := by
  classical
  exact Finset.filter_subset _ _

private lemma mem_cliqueEdgeFinset_iff {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : Finset V} {e : Sym2 V} :
    e ∈ cliqueEdgeFinset G T ↔ e ∈ G.edgeFinset ∧ ∀ x ∈ e, x ∈ T := by
  classical
  simp [cliqueEdgeFinset]

private lemma card_cliqueEdgeFinset_three {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : Finset V} (hT : G.IsNClique 3 T) :
    #(cliqueEdgeFinset G T) = 3 := by
  classical
  let _ : Fintype T := Fintype.ofFinite _
  have heqv : cliqueEdgeFinset G T ≃ (⊤ : SimpleGraph T).edgeFinset := by
    refine
      { toFun := fun ⟨e, he⟩ ↦ by
          have he' := mem_cliqueEdgeFinset_iff.mp he
          refine ⟨e.pmap (fun x (hx : x ∈ T) ↦ (⟨x, hx⟩ : T)) he'.2, ?_⟩
          induction e using Sym2.ind with | _ a b =>
          have hadj := he'.1
          rw [mem_edgeFinset, mem_edgeSet] at hadj
          change s((⟨a, _⟩ : T), (⟨b, _⟩ : T)) ∈ (⊤ : SimpleGraph T).edgeFinset
          rw [mem_edgeFinset, mem_edgeSet, top_adj]
          exact Subtype.ext_iff.ne.mpr hadj.ne
        invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map Subtype.val e, ?_⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl)
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by induction e using Sym2.ind with | _ a b => rfl) }
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeFinset, mem_edgeSet, top_adj, ne_eq, Subtype.ext_iff] at he
    rw [mem_cliqueEdgeFinset_iff, Sym2.map_mk, mem_edgeFinset, mem_edgeSet]
    refine ⟨hT.isClique a.property b.property he, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact Subtype.coe_prop _
  rw [← Fintype.card_coe (cliqueEdgeFinset G T), Fintype.card_congr heqv, Fintype.card_coe,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, hT.card_eq]
  decide

private lemma isClique_three_of_cycle_length_three {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    {v : V} {c : (fromEdgeSet (S : Set (Sym2 V))).Walk v v} (hc : c.IsCycle)
    (hlen : c.length = 3) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T ⊆ S := by
  classical
  let T : Finset V := c.support.tail.toFinset
  have hlen_tail : c.support.tail.length = 3 := by
    have hs := Walk.length_support c
    cases heq : c.support with
    | nil => exact absurd heq (Walk.support_ne_nil c)
    | cons _ _ => simp [heq] at hs; simp [hs, hlen]
  have hT_card : #T = 3 := by rw [List.toFinset_card_of_nodup hc.support_nodup, hlen_tail]
  obtain ⟨a, b, d, heq⟩ := List.length_eq_three.mp hlen_tail
  have hT_eq : T = {a, b, d} := by
    rw [show T = c.support.tail.toFinset from rfl, heq]; ext x; simp
  have h0 : c.support = [v, a, b, d] := by
    rw [← List.cons_head_tail (Walk.support_ne_nil c), Walk.head_support c, heq]
  have hsteps : (fromEdgeSet (S : Set (Sym2 V))).Adj v a ∧
      (fromEdgeSet (S : Set (Sym2 V))).Adj a b ∧
      (fromEdgeSet (S : Set (Sym2 V))).Adj b v ∧ d = v := by
    cases c with
    | nil => exact False.elim (hc.not_nil Walk.Nil.nil)
    | @cons _ x _ hvx q₁ =>
      cases q₁ with
      | nil => simp [Walk.support_cons] at h0
      | @cons _ y _ hxy q₂ =>
        cases q₂ with
        | nil => simp [Walk.support_cons] at h0
        | @cons _ z _ hyz q₃ =>
          cases q₃ with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq] at h0
            rcases h0 with ⟨_, rfl, rfl, hzv, _⟩
            exact ⟨hvx, hxy, hzv ▸ hyz, hzv.symm⟩
          | cons _ _ => simp [Walk.support_cons] at h0
  rcases hsteps with ⟨hva, hab, hbv, rfl⟩
  have hadj_of_mem : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (fromEdgeSet (S : Set (Sym2 V))).Adj x y := by
    intro x hx y hy hne
    rw [hT_eq] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact False.elim (hne rfl)
      | exact hva | exact hab | exact hbv
      | exact hva.symm | exact hab.symm | exact hbv.symm
  have hcl : G.IsNClique 3 T := ⟨fun x hx y hy hne ↦ by
    have hadj := hadj_of_mem x hx y hy hne
    rw [fromEdgeSet_adj] at hadj
    exact G.mem_edgeSet.mp (mem_edgeFinset.mp (hS hadj.1)), hT_card⟩
  refine ⟨T, hcl, fun e he ↦ ?_⟩
  rw [mem_cliqueEdgeFinset_iff] at he
  induction e using Sym2.ind with | _ x y =>
  have hxyG : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp he.1)
  have hadj := hadj_of_mem x (he.2 x (Sym2.mem_mk_left x y))
    y (he.2 y (Sym2.mem_mk_right x y)) hxyG.ne
  rw [fromEdgeSet_adj] at hadj; exact hadj.1

private lemma cliqueEdgeFinset_eq_of_card_three {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) (hcard : #S = 3)
    (hnot : ¬ (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T = S := by
  classical
  rw [not_isAcyclic_iff_exists_isCycle] at hnot
  obtain ⟨v, c, hc⟩ := hnot
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hsub : c.edges.toFinset ⊆ S := fun e he ↦ by
    have he' := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [edgeSet_fromEdgeSet] at he'
    exact he'.1
  have hclen : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges]
  have hle : c.length ≤ 3 := hcard ▸ hclen ▸ Finset.card_le_card hsub
  obtain ⟨T, hT, hTS⟩ := isClique_three_of_cycle_length_three hS hc (by omega)
  have hTc : #(cliqueEdgeFinset G T) = 3 := card_cliqueEdgeFinset_three hT
  exact ⟨T, hT, Finset.eq_of_subset_of_card_le hTS (by omega)⟩

private lemma exists_mem_cliqueEdgeFinset_of_three {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : Finset V} (hT : G.IsNClique 3 T) {v : V} (hv : v ∈ T) :
    ∃ w ∈ T, v ≠ w ∧ s(v, w) ∈ cliqueEdgeFinset G T := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hT.card_eq]; decide : 1 < #T)
  let w := if v = x then y else x
  have hwT : w ∈ T := by by_cases h : v = x <;> simp [w, h, hx, hy]
  have hvw : v ≠ w := by by_cases h : v = x <;> simp [w, h, hxy]
  exact ⟨w, hwT, hvw, mem_cliqueEdgeFinset_iff.mpr
    ⟨mem_edgeFinset.mpr (hT.isClique hv hwT hvw), fun z hz ↦ by
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩⟩

private lemma rank_cliqueEdgeFinset_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset V} (hT : G.IsNClique 3 T) :
    Fintype.card V -
        Nat.card (fromEdgeSet (cliqueEdgeFinset G T : Set (Sym2 V))).ConnectedComponent = 2 := by
  classical
  have hsub := cliqueEdgeFinset_subset (G := G) T
  let G' := nonIsolatedSubgraph hsub
  have hverts : G'.verts = (T : Set V) := by
    ext v; refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hv ↦ ?_⟩
    · rw [fromEdgeSet_adj, Finset.mem_coe, mem_cliqueEdgeFinset_iff] at hw
      exact hw.1.2 v (Sym2.mem_mk_left v w)
    · obtain ⟨w, _, hne, he⟩ := exists_mem_cliqueEdgeFinset_of_three hT hv
      exact ⟨w, by rw [fromEdgeSet_adj, Finset.mem_coe]; exact ⟨he, hne⟩⟩
  have hne : Nonempty G'.verts := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hT.card_eq]; decide : 0 < #T)
    exact ⟨⟨v, hverts ▸ hv⟩⟩
  have hconn : G'.coe.Connected := by
    refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := hne }
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · apply Adj.reachable
      change G'.Adj u v
      rw [nonIsolatedSubgraph_adj, fromEdgeSet_adj, Finset.mem_coe, mem_cliqueEdgeFinset_iff]
      have huT : u ∈ T := Finset.mem_coe.mp (hverts ▸ hu)
      have hvT : v ∈ T := Finset.mem_coe.mp (hverts ▸ hv)
      refine ⟨⟨mem_edgeFinset.mpr (hT.isClique huT hvT huv), fun x hx ↦ ?_⟩, huv⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  rw [card_rank_nonIsolatedSubgraph hsub, card_connectedComponent_eq_one_iff.mpr hconn, hverts,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, hT.card_eq]

private lemma cliqueEdgeFinset_injective_three {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] :
    Set.InjOn (cliqueEdgeFinset G) {T : Finset V | G.IsNClique 3 T} := by
  classical
  suffices hsub : ∀ {A B : Finset V}, G.IsNClique 3 A → G.IsNClique 3 B →
      cliqueEdgeFinset G A = cliqueEdgeFinset G B → A ⊆ B from
    fun T₁ hT₁ T₂ hT₂ heq ↦ Finset.Subset.antisymm (hsub hT₁ hT₂ heq) (hsub hT₂ hT₁ heq.symm)
  intro A B hA hB hab x hx
  obtain ⟨y, _, _, hmemA⟩ := exists_mem_cliqueEdgeFinset_of_three hA hx
  rw [hab, mem_cliqueEdgeFinset_iff] at hmemA
  exact hmemA.2 x (Sym2.mem_mk_left x y)

private lemma two_le_ncard_supp_of_hasNoIsolatedVertices {W : Type*} [Finite W]
    {H : SimpleGraph W} (hiso : H.HasNoIsolatedVertices) (c : H.ConnectedComponent) :
    2 ≤ c.supp.ncard := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨v, hv⟩ := c.exists_rep
  obtain ⟨w, hvw⟩ := H.hasNoIsolatedVertices_iff.mp hiso v
  have hsub : ({v, w} : Finset W) ⊆ c.supp.toFinset := fun x hx ↦ by
    rw [Set.mem_toFinset]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv
    · rw [Finset.mem_singleton.mp hx', ConnectedComponent.mem_supp_iff, ← hv]
      exact ConnectedComponent.sound hvw.reachable.symm
  have h2 : 2 ≤ c.supp.toFinset.card :=
    (Finset.card_pair hvw.ne).symm.trans_le (Finset.card_le_card hsub)
  rwa [← Set.coe_toFinset c.supp, Set.ncard_coe_finset]

private lemma component_edgeSet_ncard_le_choose_two {W : Type*} [Finite W] {H : SimpleGraph W}
    (c : H.ConnectedComponent) : c.toSimpleGraph.edgeSet.ncard ≤ (c.supp.ncard).choose 2 := by
  classical
  let _ : Fintype c := Fintype.ofFinite c
  let _ : Fintype c.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hcard : Fintype.card c = c.supp.ncard := by
    rw [Fintype.card_congr (⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : c ≃ c.supp), ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← c.toSimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, ← hcard]
  exact c.toSimpleGraph.card_edgeFinset_le_card_choose_two

private lemma card_edgeSet_le_card_connectedComponent_of_card_verts_eq_two_mul {W : Type*}
    [Fintype W] {H : SimpleGraph W} (hiso : H.HasNoIsolatedVertices)
    (h2 : Fintype.card W = 2 * Nat.card H.ConnectedComponent) :
    H.edgeSet.ncard ≤ Nat.card H.ConnectedComponent := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hsum : ∑ c : H.ConnectedComponent, (c.supp.ncard - 2) = 0 := by
    have hadd : (∑ c : H.ConnectedComponent, (c.supp.ncard - 2)) +
        ∑ _c : H.ConnectedComponent, 2 = ∑ c : H.ConnectedComponent, c.supp.ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦
        Nat.sub_add_cancel (two_le_ncard_supp_of_hasNoIsolatedVertices hiso c)
    rw [H.sum_connectedComponent_ncard_supp, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card (α := H.ConnectedComponent),
      Nat.card_eq_fintype_card (α := W), h2] at hadd
    omega
  rw [← H.sum_connectedComponent_ncard_edgeSet]
  calc ∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard
      ≤ ∑ _c : H.ConnectedComponent, 1 := Finset.sum_le_sum fun c _ ↦ by
        have h0 := Finset.sum_eq_zero_iff.mp hsum c (Finset.mem_univ c)
        have hge2 := two_le_ncard_supp_of_hasNoIsolatedVertices hiso c
        calc c.toSimpleGraph.edgeSet.ncard ≤ (c.supp.ncard).choose 2 :=
              component_edgeSet_ncard_le_choose_two c
          _ = 1 := by rw [show c.supp.ncard = 2 by omega]; decide
    _ = Nat.card H.ConnectedComponent := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]

private lemma sum_cliqueEdgeFinset_image_three {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (tris : Finset (Finset V))
    (htris : ∀ T ∈ tris, G.IsNClique 3 T) :
    (∑ S ∈ tris.image (cliqueEdgeFinset G), (-1 : ℤ) ^ #S) = -(#tris : ℤ) := by
  classical
  have hinj : Set.InjOn (cliqueEdgeFinset G) tris := fun T₁ hT₁ T₂ hT₂ heq ↦
    cliqueEdgeFinset_injective_three (htris T₁ hT₁) (htris T₂ hT₂) heq
  rw [Finset.sum_image (f := fun S : Finset (Sym2 V) ↦ (-1 : ℤ) ^ #S) hinj]
  have hcongr : ∑ T ∈ tris, (-1 : ℤ) ^ #(cliqueEdgeFinset G T) = ∑ _T ∈ tris, (-1 : ℤ) :=
    Finset.sum_congr rfl fun T hT ↦ by rw [card_cliqueEdgeFinset_three (htris T hT)]; norm_num
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]

/-- The coefficient of `X^{|V| - 2}` in `P_G(X)` equals
`(|E(G)| choose 2) - t(K_3, G)` whenever `2 ≤ |V|`. -/
theorem coeff_chromaticPolynomial_card_sub_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hV : 2 ≤ Fintype.card V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Fintype.card V - 2) =
      (G.edgeFinset.card.choose 2 : ℤ) -
        (G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 3)) : ℤ) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let tris : Finset (Finset V) := Finset.univ.filter fun T ↦ G.IsNClique 3 T
  have htris_card : #tris = G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 3)) := by
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    rw [← card_cliqueFinset_eq_inducedSubgraphCopyCount_top]
    congr 1
  rw [rank_fromEdgeSet_eq_iff_coeff G hV, ← htris_card]
  let Good := G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = 2
  have hle3 : ∀ S ∈ Good, #S = 2 ∨ #S = 3 := by
    intro S hS
    simp only [Good, Finset.mem_filter, Finset.mem_powerset] at hS
    have hlb := card_verts_sub_card_connectedComponent_le_card hS.1
    let G' := nonIsolatedSubgraph hS.1
    let _ : Fintype G'.verts := Fintype.ofFinite _
    let _ : Fintype G'.coe.ConnectedComponent := Fintype.ofFinite _
    have hiso := nonIsolatedSubgraph_hasNoIsolatedVertices hS.1
    have hrk : Fintype.card G'.verts - Nat.card G'.coe.ConnectedComponent = 2 := by
      rw [← Nat.card_eq_fintype_card, ← card_rank_nonIsolatedSubgraph hS.1]; exact hS.2
    have hv_le := card_verts_le_two_mul_rank_of_hasNoIsolatedVertices hiso
    rw [hrk, mul_two] at hv_le
    have hcard_le3 : #S ≤ 3 := by
      rcases Nat.lt_or_ge (Fintype.card G'.verts) 4 with hlt | hge
      · rw [← nonIsolatedSubgraph_card_edgeSet hS.1, ← G'.coe.coe_edgeFinset,
          Nat.card_coe_set_eq, Set.ncard_coe_finset]
        calc #G'.coe.edgeFinset ≤ (Fintype.card G'.verts).choose 2 :=
              G'.coe.card_edgeFinset_le_card_choose_two
          _ ≤ 3 := by interval_cases (Fintype.card G'.verts) <;> decide
      · have hv4 : Fintype.card G'.verts = 4 := le_antisymm (by simpa using hv_le) hge
        have hcomp2 : Nat.card G'.coe.ConnectedComponent = 2 := by rw [hv4] at hrk; omega
        have hle := card_edgeSet_le_card_connectedComponent_of_card_verts_eq_two_mul hiso
          (by rw [hv4, hcomp2])
        rw [← Nat.card_coe_set_eq, nonIsolatedSubgraph_card_edgeSet,
          show Nat.card (nonIsolatedSubgraph hS.1).coe.ConnectedComponent = 2 from hcomp2] at hle
        omega
    omega
  have hsplit : Good = G.edgeFinset.powersetCard 2 ∪ tris.image (cliqueEdgeFinset G) := by
    ext S
    simp only [Good, tris, Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_powersetCard, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hS
      rcases hle3 S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hS.2⟩) with h2 | h3
      · exact Or.inl ⟨hS.1, h2⟩
      · right
        have hnot : ¬ (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic := fun ha ↦ by
          have := card_verts_sub_card_connectedComponent_of_isAcyclic hS.1 ha; omega
        exact cliqueEdgeFinset_eq_of_card_three hS.1 h3 hnot
    · rintro (⟨hsub, h2⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨hsub, by
          rw [card_verts_sub_card_connectedComponent_of_isAcyclic hsub
            (isAcyclic_fromEdgeSet_of_card_le_two h2.le), h2]⟩
      · exact ⟨cliqueEdgeFinset_subset T, rank_cliqueEdgeFinset_three hT⟩
  have hdisj : Disjoint (G.edgeFinset.powersetCard 2) (tris.image (cliqueEdgeFinset G)) :=
    Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS2
      have := (Finset.mem_powersetCard.mp hS1).2
      have := card_cliqueEdgeFinset_three (Finset.mem_filter.mp hT).2; omega
  change ∑ S ∈ Good, (-1 : ℤ) ^ #S = _
  rw [hsplit, Finset.sum_union hdisj]
  have hsum2 : (∑ S ∈ G.edgeFinset.powersetCard 2, (-1 : ℤ) ^ #S) =
      (G.edgeFinset.card.choose 2 : ℤ) := by
    have hcongr : ∑ S ∈ G.edgeFinset.powersetCard 2, (-1 : ℤ) ^ #S =
        ∑ _S ∈ G.edgeFinset.powersetCard 2, (1 : ℤ) :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]; norm_num
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  have hsum3 : (∑ S ∈ tris.image (cliqueEdgeFinset G), (-1 : ℤ) ^ #S) = -(#tris : ℤ) :=
    sum_cliqueEdgeFinset_image_three tris fun T hT ↦ (Finset.mem_filter.mp hT).2
  rw [hsum2, hsum3, sub_eq_add_neg]

private lemma card_connectedComponent_insert_edge {V : Type*} [Finite V] [DecidableEq V]
    {S : Finset (Sym2 V)} {u v : V} (huv : u ≠ v)
    (hnr : ¬ (fromEdgeSet (S : Set (Sym2 V))).Reachable u v) :
    Nat.card (fromEdgeSet ((insert s(u, v) S : Finset (Sym2 V)) :
      Set (Sym2 V))).ConnectedComponent + 1 =
      Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent := by
  classical
  let H₀ := fromEdgeSet (S : Set (Sym2 V))
  let H₁ := fromEdgeSet ((insert s(u, v) S : Finset (Sym2 V)) : Set (Sym2 V))
  have hle : H₀ ≤ H₁ := fromEdgeSet_mono (by simp)
  have hadj₁ : H₁.Adj u v := by rw [fromEdgeSet_adj]; exact ⟨by simp, huv⟩
  have hne_uv : H₀.connectedComponentMk u ≠ H₀.connectedComponentMk v :=
    fun heq ↦ hnr (ConnectedComponent.exact heq)
  let g : V → {c : H₀.ConnectedComponent // c ≠ H₀.connectedComponentMk v} := fun x ↦
    if hx : H₀.connectedComponentMk x = H₀.connectedComponentMk v then
      ⟨H₀.connectedComponentMk u, hne_uv⟩ else ⟨H₀.connectedComponentMk x, hx⟩
  have hg : ∀ {x y : V}, H₁.Adj x y → g x = g y := fun {x y} hxy ↦ by
    rw [fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff] at hxy
    rcases hxy with ⟨hmk | hs, hne⟩
    · rcases Sym2.eq_iff.mp hmk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [g]
    · have hadj₀ : H₀.Adj x y := by rw [fromEdgeSet_adj]; exact ⟨hs, hne⟩
      have heq : H₀.connectedComponentMk x = H₀.connectedComponentMk y :=
        ConnectedComponent.sound hadj₀.reachable
      dsimp only [g]; simp_rw [heq]
  let rec walk_eq : ∀ {a b : V}, H₁.Walk a b → g a = g b
    | _, _, .nil => rfl
    | _, _, .cons hadj q => (hg hadj).trans (walk_eq q)
  let heqv : H₁.ConnectedComponent ≃
      {c : H₀.ConnectedComponent // c ≠ H₀.connectedComponentMk v} :=
    { toFun := fun c ↦ c.liftOn g fun _ _ ⟨w⟩ ↦ walk_eq w
      invFun := fun c ↦ c.val.liftOn H₁.connectedComponentMk fun _ _ h ↦
        ConnectedComponent.sound (h.mono hle)
      left_inv := fun c ↦ c.ind fun x ↦ by
        change (g x).val.liftOn H₁.connectedComponentMk _ = H₁.connectedComponentMk x
        dsimp only [g]; split_ifs with hx
        · exact ConnectedComponent.sound
            (hadj₁.reachable.trans ((ConnectedComponent.exact hx).symm.mono hle))
        · rfl
      right_inv := fun ⟨c, hc⟩ ↦ c.ind (fun x hc ↦ by
        change g x = ⟨H₀.connectedComponentMk x, hc⟩
        dsimp only [g]; split_ifs with hx
        · exact False.elim (hc hx)
        · rfl) hc }
  let hsplit : {c : H₀.ConnectedComponent // c ≠ H₀.connectedComponentMk v} ⊕ Unit ≃
      H₀.ConnectedComponent :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ H₀.connectedComponentMk v)
      invFun := fun c ↦ if hc : c = H₀.connectedComponentMk v then Sum.inr () else Sum.inl ⟨c, hc⟩
      left_inv := by
        rintro (⟨c, hc⟩ | ⟨⟩)
        · dsimp only; split_ifs with h
          · exact False.elim (hc h)
          · rfl
        · dsimp only; split_ifs with h
          · rfl
          · exact False.elim (h rfl)
      right_inv := fun c ↦ by dsimp only; split_ifs with h <;> simp [h] }
  rw [Nat.card_congr heqv, ← Nat.card_unique (α := Unit), ← Nat.card_sum, Nat.card_congr hsplit]

private lemma rank_insert_cliqueEdgeFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {T : Finset V} (hT : G.IsNClique 3 T)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (hne : e ∉ cliqueEdgeFinset G T) :
    Fintype.card V - Nat.card (fromEdgeSet ((insert e (cliqueEdgeFinset G T) :
      Finset (Sym2 V)) : Set (Sym2 V))).ConnectedComponent = 3 := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := (G.mem_edgeSet.mp (mem_edgeFinset.mp he)).ne
  have hnot : u ∉ T ∨ v ∉ T := by
    by_contra h; push Not at h
    refine hne (mem_cliqueEdgeFinset_iff.mpr ⟨he, fun x hx ↦ ?_⟩)
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> tauto
  have hnr : ¬ (fromEdgeSet (cliqueEdgeFinset G T : Set (Sym2 V))).Reachable u v := by
    intro ⟨w⟩
    have hmem_T : ∀ {a b : V}, (fromEdgeSet (cliqueEdgeFinset G T : Set (Sym2 V))).Adj a b →
        a ∈ T ∧ b ∈ T := fun {a b} hab ↦ by
      rw [fromEdgeSet_adj, Finset.mem_coe, mem_cliqueEdgeFinset_iff] at hab
      exact ⟨hab.1.2 a (Sym2.mem_mk_left a b), hab.1.2 b (Sym2.mem_mk_right a b)⟩
    rcases hnot with hu | hv
    · match w with
      | .nil => exact huv rfl
      | .cons hadj _ => exact hu (hmem_T hadj).1
    · match w.reverse with
      | .nil => exact huv rfl
      | .cons hadj _ => exact hv (hmem_T hadj).1
  have hcc := card_connectedComponent_insert_edge huv hnr
  have hrk := rank_cliqueEdgeFinset_three hT
  omega

private lemma eq_of_cliqueEdgeFinset_subset_card_four {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hS4 : #S = 4) {T₁ T₂ : Finset V} (hT₁ : G.IsNClique 3 T₁) (hT₂ : G.IsNClique 3 T₂)
    (hs₁ : cliqueEdgeFinset G T₁ ⊆ S) (hs₂ : cliqueEdgeFinset G T₂ ⊆ S) :
    T₁ = T₂ := by
  classical
  by_contra hne
  have hinter_verts : #(T₁ ∩ T₂) ≤ 2 := by
    by_contra hgt
    have hle1 : #(T₁ ∩ T₂) ≤ #T₁ := Finset.card_le_card Finset.inter_subset_left
    have hcard : #(T₁ ∩ T₂) = 3 := by rw [hT₁.card_eq] at hle1; omega
    exact hne ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [hcard, hT₁.card_eq])).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard, hT₂.card_eq])))
  have hinter_edges : #(cliqueEdgeFinset G T₁ ∩ cliqueEdgeFinset G T₂) ≤ 1 := by
    by_contra hgt
    obtain ⟨e₁, he₁, e₂, he₂, hene⟩ := Finset.one_lt_card.mp
      (by omega : 1 < #(cliqueEdgeFinset G T₁ ∩ cliqueEdgeFinset G T₂))
    have htoFinset : ∀ e ∈ cliqueEdgeFinset G T₁ ∩ cliqueEdgeFinset G T₂,
        e.toFinset = T₁ ∩ T₂ := fun e he ↦ by
      have he' := Finset.mem_inter.mp he
      have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset (hS (hs₁ he'.1))
      induction e using Sym2.ind with | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hnd
      have hsub : s(a, b).toFinset ⊆ T₁ ∩ T₂ := fun z hz ↦ by
        rw [Sym2.mem_toFinset] at hz
        exact Finset.mem_inter.mpr
          ⟨(mem_cliqueEdgeFinset_iff.mp he'.1).2 z hz, (mem_cliqueEdgeFinset_iff.mp he'.2).2 z hz⟩
      have h2 : #s(a, b).toFinset = 2 := by
        rw [show s(a, b).toFinset = ({a, b} : Finset V) from by ext z; simp [Sym2.mem_toFinset],
          Finset.card_pair hnd]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have heq_fs : e₁.toFinset = e₂.toFinset := (htoFinset e₁ he₁).trans (htoFinset e₂ he₂).symm
    refine hene ?_
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have ha := heq_fs ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)
    have hb := heq_fs ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at ha hb
    have hnd := G.not_isDiag_of_mem_edgeFinset (hS (hs₁ (Finset.mem_inter.mp he₁).1))
    rw [Sym2.mk_isDiag_iff] at hnd
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hnd | rfl | exact Sym2.eq_swap
  have hunion := Finset.card_union_add_card_inter (cliqueEdgeFinset G T₁) (cliqueEdgeFinset G T₂)
  rw [card_cliqueEdgeFinset_three hT₁, card_cliqueEdgeFinset_three hT₂] at hunion
  have hle4 : #(cliqueEdgeFinset G T₁ ∪ cliqueEdgeFinset G T₂) ≤ 4 :=
    hS4 ▸ Finset.card_le_card (Finset.union_subset hs₁ hs₂)
  omega

private lemma two_mul_card_connectedComponent_le_of_hasNoIsolatedVertices {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hiso : H.HasNoIsolatedVertices) :
    2 * Nat.card H.ConnectedComponent ≤ Fintype.card W := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := H.ConnectedComponent), ← Finset.card_univ, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ _c : H.ConnectedComponent, 2
      ≤ ∑ c : H.ConnectedComponent, c.supp.ncard :=
          Finset.sum_le_sum fun c _ ↦ two_le_ncard_supp_of_hasNoIsolatedVertices hiso c
    _ = Nat.card W := H.sum_connectedComponent_ncard_supp
    _ = Fintype.card W := Nat.card_eq_fintype_card

private lemma exists_clique_of_ncard_supp_three_edge_three {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (c : (nonIsolatedSubgraph hS).coe.ConnectedComponent)
    (hsupp : c.supp.ncard = 3) (hedge : c.toSimpleGraph.edgeSet.ncard = 3) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T ⊆ S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let G' := nonIsolatedSubgraph hS
  let _ : Fintype G'.verts := Fintype.ofFinite _
  let _ : Fintype c := Fintype.ofFinite c
  let _ : Fintype c.toSimpleGraph.edgeSet := Fintype.ofFinite _
  have hc3 : Fintype.card c = 3 := by
    rw [Fintype.card_congr (⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ : c ≃ c.supp),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsupp]
  have htop : c.toSimpleGraph = ⊤ := by
    by_contra hne
    have hlt : c.toSimpleGraph.edgeFinset ⊂ (⊤ : SimpleGraph c).edgeFinset :=
      Finset.ssubset_iff_subset_ne.mpr ⟨fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he ⊢; exact he.ne,
        fun heq ↦ hne (by
          ext a b
          have hiff : s(a, b) ∈ c.toSimpleGraph.edgeFinset ↔
              s(a, b) ∈ (⊤ : SimpleGraph c).edgeFinset := by rw [heq]
          simpa [mem_edgeFinset, mem_edgeSet] using hiff)⟩
    have hcard_lt := Finset.card_lt_card hlt
    rw [card_edgeFinset_top_eq_card_choose_two, hc3] at hcard_lt
    have h3 : #c.toSimpleGraph.edgeFinset = 3 := by
      rwa [← Set.ncard_coe_finset, c.toSimpleGraph.coe_edgeFinset]
    have hc32 : (3 : ℕ).choose 2 = 3 := by decide
    omega
  let T : Finset V := (Finset.univ.filter fun v : G'.verts ↦ v ∈ c.supp).image Subtype.val
  have hT_card : #T = 3 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hsub_eq : (Finset.univ.filter fun v : G'.verts ↦ v ∈ c.supp : Set G'.verts) = c.supp := by
      ext v; simp
    rw [← Set.ncard_coe_finset, hsub_eq, hsupp]
  have hT_cl : G.IsNClique 3 T := by
    refine ⟨fun x hx y hy hxy ↦ ?_, hT_card⟩
    simp only [T, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq] at hx hy
    obtain ⟨⟨x', hx'⟩, hx_mem, rfl⟩ := hx
    obtain ⟨⟨y', hy'⟩, hy_mem, rfl⟩ := hy
    have hne_c : (⟨⟨x', hx'⟩, hx_mem⟩ : c) ≠ ⟨⟨y', hy'⟩, hy_mem⟩ := fun h ↦
      hxy (congrArg (fun t : c ↦ t.val.val) h)
    have hadj_c : c.toSimpleGraph.Adj ⟨⟨x', hx'⟩, hx_mem⟩ ⟨⟨y', hy'⟩, hy_mem⟩ := by
      rw [htop, top_adj]; exact hne_c
    exact G'.adj_sub hadj_c
  refine ⟨T, hT_cl, fun e he ↦ ?_⟩
  rw [mem_cliqueEdgeFinset_iff] at he
  induction e using Sym2.ind with | _ x y =>
  have hxyG : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp he.1)
  have hxT := he.2 x (Sym2.mem_mk_left x y)
  have hyT := he.2 y (Sym2.mem_mk_right x y)
  simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hxT hyT
  obtain ⟨⟨x', hx'⟩, hx_mem, rfl⟩ := hxT
  obtain ⟨⟨y', hy'⟩, hy_mem, rfl⟩ := hyT
  have hne_c : (⟨⟨x', hx'⟩, hx_mem⟩ : c) ≠ ⟨⟨y', hy'⟩, hy_mem⟩ := fun h ↦
    hxyG.ne (congrArg (fun t : c ↦ t.val.val) h)
  have hadj_c : c.toSimpleGraph.Adj ⟨⟨x', hx'⟩, hx_mem⟩ ⟨⟨y', hy'⟩, hy_mem⟩ := by
    rw [htop, top_adj]; exact hne_c
  have hadj_g : G'.Adj x' y' := hadj_c
  rw [nonIsolatedSubgraph_adj, fromEdgeSet_adj] at hadj_g
  exact hadj_g.1

private lemma nonIsolated_four_connected_of_good3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (hrk : Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = 3)
    (h4 : 4 ≤ #S)
    (hno4 : #S = 4 → ¬ ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T ⊆ S) :
    Nat.card (nonIsolatedSubgraph hS).verts = 4 ∧ (nonIsolatedSubgraph hS).coe.Connected := by
  classical
  let _ : Fintype (nonIsolatedSubgraph hS).verts := Fintype.ofFinite _
  let _ : Fintype (nonIsolatedSubgraph hS).coe.ConnectedComponent := Fintype.ofFinite _
  have hiso := nonIsolatedSubgraph_hasNoIsolatedVertices hS
  have hrk' : Fintype.card (nonIsolatedSubgraph hS).verts -
      Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent = 3 := by
    rw [← Nat.card_eq_fintype_card, ← card_rank_nonIsolatedSubgraph hS]; exact hrk
  have hv_le := card_verts_le_two_mul_rank_of_hasNoIsolatedVertices hiso
  rw [hrk', mul_comm 2 3] at hv_le
  have h2c := two_mul_card_connectedComponent_le_of_hasNoIsolatedVertices hiso
  have hc_pos : 0 < Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hnd := G.not_isDiag_of_mem_edgeFinset (hS he)
    induction e using Sym2.ind with | _ a b =>
    rw [Sym2.mk_isDiag_iff] at hnd
    have : Nonempty (nonIsolatedSubgraph hS).coe.ConnectedComponent :=
      ⟨(nonIsolatedSubgraph hS).coe.connectedComponentMk
        ⟨a, b, by rw [fromEdgeSet_adj]; exact ⟨he, hnd⟩⟩⟩
    exact Nat.card_pos
  have hc_le3 : Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent ≤ 3 := by omega
  have hc1 : Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent = 1 := by
    interval_cases hcc : Nat.card (nonIsolatedSubgraph hS).coe.ConnectedComponent
    · rfl
    · exfalso
      have hv5 : Fintype.card (nonIsolatedSubgraph hS).verts = 5 := by omega
      obtain ⟨c₁, c₂, hcne, hcu⟩ := Finset.card_eq_two.mp (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcc] :
          #(Finset.univ : Finset (nonIsolatedSubgraph hS).coe.ConnectedComponent) = 2)
      have hsum_v : c₁.supp.ncard + c₂.supp.ncard = 5 := by
        rw [← Finset.sum_pair (f := fun c : (nonIsolatedSubgraph hS).coe.ConnectedComponent ↦
            c.supp.ncard) hcne, ← hcu]
        rw [(nonIsolatedSubgraph hS).coe.sum_connectedComponent_ncard_supp,
          Nat.card_eq_fintype_card, hv5]
      have hsum_e : c₁.toSimpleGraph.edgeSet.ncard + c₂.toSimpleGraph.edgeSet.ncard = #S := by
        rw [← Finset.sum_pair (f := fun c : (nonIsolatedSubgraph hS).coe.ConnectedComponent ↦
            c.toSimpleGraph.edgeSet.ncard) hcne, ← hcu,
          (nonIsolatedSubgraph hS).coe.sum_connectedComponent_ncard_edgeSet,
          ← nonIsolatedSubgraph_card_edgeSet hS, Nat.card_coe_set_eq]
      have h21 := two_le_ncard_supp_of_hasNoIsolatedVertices hiso c₁
      have h22 := two_le_ncard_supp_of_hasNoIsolatedVertices hiso c₂
      have he1 := component_edgeSet_ncard_le_choose_two c₁
      have he2 := component_edgeSet_ncard_le_choose_two c₂
      have hc22 : (2 : ℕ).choose 2 = 1 := by decide
      have hc32 : (3 : ℕ).choose 2 = 3 := by decide
      rcases (show (c₁.supp.ncard = 3 ∧ c₂.supp.ncard = 2) ∨
          (c₂.supp.ncard = 3 ∧ c₁.supp.ncard = 2) by omega) with ⟨h3, h2⟩ | ⟨h3, h2⟩
      · rw [h3, hc32] at he1; rw [h2, hc22] at he2
        exact hno4 (by omega) (exists_clique_of_ncard_supp_three_edge_three hS c₁ h3 (by omega))
      · rw [h3, hc32] at he2; rw [h2, hc22] at he1
        exact hno4 (by omega) (exists_clique_of_ncard_supp_three_edge_three hS c₂ h3 (by omega))
    · exfalso
      have hv6 : Fintype.card (nonIsolatedSubgraph hS).verts = 6 := by omega
      have hle := card_edgeSet_le_card_connectedComponent_of_card_verts_eq_two_mul hiso
        (by rw [hv6, hcc])
      rw [← Nat.card_coe_set_eq, nonIsolatedSubgraph_card_edgeSet] at hle; omega
  rw [hc1] at hrk'
  refine ⟨?_, card_connectedComponent_eq_one_iff.mp hc1⟩
  rw [Nat.card_eq_fintype_card (α := (nonIsolatedSubgraph hS).verts)]; omega

private def hasTriangle4 (E : Finset (Sym2 (Fin 4))) : Prop :=
  ∃ a b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s(a, b) ∈ E ∧ s(a, c) ∈ E ∧ s(b, c) ∈ E

private instance instDecidableHasTriangle4 (E : Finset (Sym2 (Fin 4))) :
    Decidable (hasTriangle4 E) :=
  inferInstanceAs (Decidable (∃ a b c : Fin 4,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s(a, b) ∈ E ∧ s(a, c) ∈ E ∧ s(b, c) ∈ E))

private def good3Fin4 (E : Finset (Sym2 (Fin 4))) : Prop :=
  4 ≤ #E ∧
    (∀ v : Fin 4, ∃ w : Fin 4, w ≠ v ∧ s(v, w) ∈ E) ∧
    (∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ (s(a, c) ∈ E ∨ s(b, c) ∈ E)) ∧
    (#E = 4 → ¬ hasTriangle4 E)

private instance instDecidableGood3Fin4 (E : Finset (Sym2 (Fin 4))) :
    Decidable (good3Fin4 E) :=
  inferInstanceAs (Decidable (4 ≤ #E ∧
    (∀ v : Fin 4, ∃ w : Fin 4, w ≠ v ∧ s(v, w) ∈ E) ∧
    (∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ (s(a, c) ∈ E ∨ s(b, c) ∈ E)) ∧
    (#E = 4 → ¬ hasTriangle4 E)))

private def edges4 : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)}

private lemma edgeFinset_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).edgeFinset = edges4 := by
  ext e; induction e using Sym2.ind with | _ a b => fin_cases a <;> fin_cases b <;> decide

private lemma sum_good3Fin4_edges4 :
    (∑ S ∈ edges4.powerset.filter good3Fin4, (-1 : ℤ) ^ #S) = -2 := by decide

private lemma sum_good3Fin4_erase (e : Sym2 (Fin 4)) (he : e ∈ edges4) :
    (∑ S ∈ (edges4.erase e).powerset.filter good3Fin4, (-1 : ℤ) ^ #S) = 0 := by
  simp only [edges4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma sym2Map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := fun e₁ e₂ h ↦ by
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

private lemma good3Fin4_iff_connected {K : SimpleGraph (Fin 4)} [DecidableRel K.Adj]
    {E : Finset (Sym2 (Fin 4))} (hEK : E ⊆ K.edgeFinset) :
    good3Fin4 E ↔
      4 ≤ #E ∧ (∀ v : Fin 4, v ∈ nonIsolatedVerts E) ∧
        (fromEdgeSet (E : Set (Sym2 (Fin 4)))).Connected ∧
        (#E = 4 → ¬ ∃ T : Finset (Fin 4), K.IsNClique 3 T ∧ cliqueEdgeFinset K T ⊆ E) := by
  classical
  have hspan : (∀ v : Fin 4, ∃ w : Fin 4, w ≠ v ∧ s(v, w) ∈ E) ↔
      ∀ v : Fin 4, v ∈ nonIsolatedVerts E :=
    forall_congr' fun v ↦ exists_congr fun w ↦ by
      rw [fromEdgeSet_adj, Finset.mem_coe, and_comm, ne_comm]
  have htri : hasTriangle4 E ↔
      ∃ T : Finset (Fin 4), K.IsNClique 3 T ∧ cliqueEdgeFinset K T ⊆ E := by
    constructor
    · rintro ⟨a, b, c, hab, hac, hbc, eab, eac, ebc⟩
      refine ⟨{a, b, c}, ⟨fun x hx y hy hxy ↦ ?_,
        by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩,
        fun e he ↦ ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | exact False.elim (hxy rfl)
          | exact K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK eab))
          | exact K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK eac))
          | exact K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK ebc))
          | exact (K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK eab))).symm
          | exact (K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK eac))).symm
          | exact (K.mem_edgeSet.mp (mem_edgeFinset.mp (hEK ebc))).symm
      · rw [mem_cliqueEdgeFinset_iff] at he
        induction e using Sym2.ind with | _ x y =>
        have hxy : x ≠ y := (K.mem_edgeSet.mp (mem_edgeFinset.mp he.1)).ne
        have hx := he.2 x (Sym2.mem_mk_left x y)
        have hy := he.2 y (Sym2.mem_mk_right x y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | exact False.elim (hxy rfl)
          | exact eab
          | exact eac
          | exact ebc
          | exact Sym2.eq_swap ▸ eab
          | exact Sym2.eq_swap ▸ eac
          | exact Sym2.eq_swap ▸ ebc
    · rintro ⟨T, hT, hTE⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
      have hedge : ∀ {x y}, x ∈ ({a, b, c} : Finset (Fin 4)) → y ∈ ({a, b, c} : Finset (Fin 4)) →
          x ≠ y → s(x, y) ∈ E := fun hx hy hxy ↦ hTE (mem_cliqueEdgeFinset_iff.mpr
        ⟨mem_edgeFinset.mpr (hT.isClique hx hy hxy), fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩)
      exact ⟨a, b, c, hab, hac, hbc, hedge (by simp) (by simp) hab,
        hedge (by simp) (by simp) hac, hedge (by simp) (by simp) hbc⟩
  have hconn : (∀ v : Fin 4, ∃ w : Fin 4, w ≠ v ∧ s(v, w) ∈ E) →
      ((∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ (s(a, c) ∈ E ∨ s(b, c) ∈ E)) ↔
        (fromEdgeSet (E : Set (Sym2 (Fin 4)))).Connected) := fun hdeg ↦ by
    let H := fromEdgeSet (E : Set (Sym2 (Fin 4)))
    constructor
    · intro hpair
      refine { preconnected := ?_, nonempty := ⟨0⟩ }
      let A : Finset (Fin 4) := Finset.univ.filter fun v ↦ H.Reachable 0 v
      have hA_univ : A = Finset.univ := by
        by_contra hne
        have h0 : (0 : Fin 4) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl 0⟩
        obtain ⟨w₀, hw₀, he0⟩ := hdeg 0
        have hw0_A : w₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Adj.reachable (by rw [fromEdgeSet_adj]; exact ⟨he0, hw₀.symm⟩)⟩
        have hA2 : 2 ≤ #A := (Finset.card_pair hw₀.symm).symm.trans_le
          (Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact h0
            · rwa [Finset.mem_singleton.mp hz'])
        have hAlt : #A < 4 := by
          simpa using Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ A, hne⟩)
        interval_cases hAc : #A
        · obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hAc
          obtain ⟨c, hca, hcb, hcE⟩ := hpair a b hab
          have haA : H.Reachable 0 a := (Finset.mem_filter.mp
            (hAB ▸ Finset.mem_insert_self a {b})).2
          have hbA : H.Reachable 0 b := (Finset.mem_filter.mp
            (hAB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
          have hcA : c ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcE.elim
            (fun hac ↦ haA.trans (Adj.reachable (by rw [fromEdgeSet_adj]; exact ⟨hac, hca.symm⟩)))
            (fun hbc ↦ hbA.trans (Adj.reachable (by rw [fromEdgeSet_adj]; exact ⟨hbc, hcb.symm⟩)))⟩
          rw [hAB] at hcA; simp [hca, hcb] at hcA
        · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
              Fintype.card_fin, hAc] : #(Finset.univ \ A) = 1)
          have hz_not : z ∉ A := (Finset.mem_sdiff.mp (by rw [hz]; simp)).2
          obtain ⟨u, huz, heuz⟩ := hdeg z
          have huA : u ∈ A := by
            by_contra hu_not
            have hu_mem : u ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not⟩
            rw [hz, Finset.mem_singleton] at hu_mem; exact huz hu_mem
          exact hz_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huA).2.trans
            (Adj.reachable (by rw [fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ heuz, huz⟩))⟩)
      intro u v
      exact ((Finset.mem_filter.mp (hA_univ ▸ Finset.mem_univ u)).2).symm.trans
        (Finset.mem_filter.mp (hA_univ ▸ Finset.mem_univ v)).2
    · intro hconn a b hab
      have hne : ({a, b} : Finset (Fin 4)) ≠ Finset.univ := fun heq ↦ by
        have := congrArg Finset.card heq
        rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨z, hz⟩ : ∃ z : Fin 4, z ∉ ({a, b} : Finset (Fin 4)) := by
        by_contra h; push Not at h; exact hne (Finset.eq_univ_of_forall h)
      obtain ⟨w⟩ := hconn.preconnected a z
      suffices hcross : ∀ {x y : Fin 4} (p : H.Walk x y),
          x ∈ ({a, b} : Finset (Fin 4)) → y ∉ ({a, b} : Finset (Fin 4)) →
          ∃ c : Fin 4, c ≠ a ∧ c ≠ b ∧ (s(a, c) ∈ E ∨ s(b, c) ∈ E) from
        hcross w (by simp) hz
      intro x y p hx hy
      induction p with
      | nil => exact absurd hx hy
      | @cons x u y hxu q ih =>
        by_cases hu : u ∈ ({a, b} : Finset (Fin 4))
        · exact ih hu hy
        · rw [fromEdgeSet_adj] at hxu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hu; push Not at hu
          refine ⟨u, hu.1, hu.2, ?_⟩
          rcases hx with rfl | rfl
          · exact Or.inl hxu.1
          · exact Or.inr hxu.1
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hspan.mp h2, (hconn h2).mp h3, fun heq ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, hspan.mpr h2, (hconn (hspan.mpr h2)).mpr h3, fun heq ↦ ?_⟩⟩
  · rw [← htri]; exact h4 heq
  · rw [htri]; exact h4 heq

private lemma iso_cycle4_of_good3Fin4_card_four (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    (hk : #K.edgeFinset = 4) (hgood : good3Fin4 K.edgeFinset) :
    Nonempty (cycleGraph 4 ≃g K) := by
  classical
  have hdeg_le2 : ∀ v : Fin 4, K.degree v ≤ 2 := fun v ↦ by
    by_contra hlt
    have h3 : K.degree v = 3 := by
      have := K.degree_lt_card_verts v; rw [Fintype.card_fin] at this; omega
    have heq : K.neighborFinset v = Finset.univ \ {v} := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        Finset.mem_singleton.not.mpr ((mem_neighborFinset K _ _).mp hw).ne.symm⟩)
      (by rw [card_neighborFinset_eq_degree, h3, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton])
    let star : Finset (Sym2 (Fin 4)) := (K.neighborFinset v).image fun w ↦ s(v, w)
    have hstar_sub : star ⊆ K.edgeFinset := fun e he ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact mem_edgeFinset.mpr (K.mem_edgeSet.mpr ((mem_neighborFinset K _ _).mp hw))
    have hstar_card : #star = 3 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl),
        card_neighborFinset_eq_degree, h3]
    obtain ⟨e, he⟩ := Finset.card_pos.mp
      (by rw [Finset.card_sdiff_of_subset hstar_sub, hk, hstar_card]; omega :
        0 < #(K.edgeFinset \ star))
    obtain ⟨heK, heStar⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with | _ x y =>
    have hxy := K.mem_edgeSet.mp (mem_edgeFinset.mp heK)
    have hxv : x ≠ v := fun h ↦ by
      subst h; exact heStar (Finset.mem_image.mpr ⟨y, (mem_neighborFinset K _ _).mpr hxy, rfl⟩)
    have hyv : y ≠ v := fun h ↦ by
      subst h; exact heStar (Finset.mem_image.mpr
        ⟨x, (mem_neighborFinset K _ _).mpr hxy.symm, Sym2.eq_swap⟩)
    have hxK : K.Adj v x := (mem_neighborFinset K v x).mp (by rw [heq]; simp [hxv])
    have hyK : K.Adj v y := (mem_neighborFinset K v y).mp (by rw [heq]; simp [hyv])
    exact hgood.2.2.2 hk ⟨v, x, y, hxv.symm, hyv.symm, hxy.ne,
      mem_edgeFinset.mpr (K.mem_edgeSet.mpr hxK), mem_edgeFinset.mpr (K.mem_edgeSet.mpr hyK), heK⟩
  have hdeg2 : ∀ v : Fin 4, K.degree v = 2 := fun v ↦ by
    have hadd : (∑ w : Fin 4, (2 - K.degree w)) + ∑ w : Fin 4, K.degree w = ∑ _w : Fin 4, 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ Nat.sub_add_cancel (hdeg_le2 w)
    rw [K.sum_degrees_eq_twice_card_edges, hk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hadd
    have := Finset.sum_eq_zero_iff.mp (by omega : ∑ w : Fin 4, (2 - K.degree w) = 0) v
      (Finset.mem_univ v)
    have := hdeg_le2 v; omega
  obtain ⟨b, d, hbd, hN0⟩ := Finset.card_eq_two.mp
    (by rw [card_neighborFinset_eq_degree, hdeg2 0] : #(K.neighborFinset 0) = 2)
  have h0b : K.Adj 0 b := (mem_neighborFinset K _ _).mp (hN0 ▸ Finset.mem_insert_self _ _)
  have h0d : K.Adj 0 d := (mem_neighborFinset K _ _).mp (hN0 ▸ by simp)
  have hb0 : b ≠ 0 := h0b.ne.symm
  have hd0 : d ≠ 0 := h0d.ne.symm
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hb0.symm, hd0.symm]), Finset.card_pair hbd] :
      #(Finset.univ \ ({0, b, d} : Finset (Fin 4))) = 1)
  have hc_not : c ∉ ({0, b, d} : Finset (Fin 4)) := (Finset.mem_sdiff.mp (by rw [hc]; simp)).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not
  obtain ⟨hc0, hcb, hcd⟩ := hc_not
  have hna_bd : ¬ K.Adj b d := fun hadj ↦ hgood.2.2.2 hk ⟨0, b, d, hb0.symm, hd0.symm, hbd,
    mem_edgeFinset.mpr h0b, mem_edgeFinset.mpr h0d, mem_edgeFinset.mpr hadj⟩
  have hna_0c : ¬ K.Adj 0 c := fun hadj ↦ by
    have hcN : c ∈ K.neighborFinset 0 := (mem_neighborFinset K _ _).mpr hadj
    rw [hN0] at hcN; simp [hcb, hcd] at hcN
  have hother_c : ∀ x : Fin 4, (x = b ∨ x = d) → K.Adj x c := fun x hx ↦ by
    have h0Nx : 0 ∈ K.neighborFinset x :=
      (mem_neighborFinset K _ _).mpr (hx.elim (fun h ↦ h ▸ h0b) (fun h ↦ h ▸ h0d)).symm
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0Nx),
        card_neighborFinset_eq_degree, hdeg2 x, Finset.card_singleton]; decide :
        0 < #(K.neighborFinset x \ {0}))
    have hz_not0 : z ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr h)
    have hzx : K.Adj x z := (mem_neighborFinset K _ _).mp (Finset.mem_sdiff.mp hz).1
    have hzc : z = c := by
      have hnot_bd : z ≠ b ∧ z ≠ d := by
        rcases hx with hxb | hxd
        · rw [hxb] at hzx; exact ⟨hzx.ne.symm, fun h ↦ hna_bd (h ▸ hzx)⟩
        · rw [hxd] at hzx; exact ⟨fun h ↦ hna_bd (h ▸ hzx).symm, hzx.ne.symm⟩
      have hmem : z ∈ Finset.univ \ ({0, b, d} : Finset (Fin 4)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hz_not0, hnot_bd.1, hnot_bd.2]⟩
      rw [hc, Finset.mem_singleton] at hmem; exact hmem
    exact hzc ▸ hzx
  have hbc : K.Adj b c := hother_c b (Or.inl rfl)
  have hdc : K.Adj d c := hother_c d (Or.inr rfl)
  have hna_db : ¬ K.Adj d b := fun h ↦ hna_bd h.symm
  have hna_c0 : ¬ K.Adj c 0 := fun h ↦ hna_0c h.symm
  let f : Fin 4 → Fin 4 | 0 => 0 | 1 => b | 2 => c | 3 => d
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first
      | rfl | exact absurd hij hb0 | exact absurd hij hc0 | exact absurd hij hd0
      | exact absurd hij.symm hb0 | exact absurd hij.symm hc0 | exact absurd hij.symm hd0
      | exact absurd hij hbd | exact absurd hij.symm hbd
      | exact absurd hij hcb | exact absurd hij.symm hcb
      | exact absurd hij hcd | exact absurd hij.symm hcd
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {i j} ↦ ?_ }⟩
  change K.Adj (f i) (f j) ↔ (cycleGraph 4).Adj i j
  fin_cases i <;> fin_cases j <;> dsimp only [f] <;>
    first
    | exact iff_of_false (fun h ↦ h.ne rfl) (by decide)
    | exact iff_of_false hna_0c (by decide) | exact iff_of_false hna_c0 (by decide)
    | exact iff_of_false hna_bd (by decide) | exact iff_of_false hna_db (by decide)
    | exact iff_of_true h0b (by decide) | exact iff_of_true h0b.symm (by decide)
    | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
    | exact iff_of_true hdc (by decide) | exact iff_of_true hdc.symm (by decide)
    | exact iff_of_true h0d (by decide) | exact iff_of_true h0d.symm (by decide)

private lemma sum_good3Fin4_eq (K : SimpleGraph (Fin 4)) [DecidableRel K.Adj]
    [Decidable (Nonempty (cycleGraph 4 ≃g K))]
    [Decidable (Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K))] :
    (∑ S ∈ K.edgeFinset.powerset.filter good3Fin4, (-1 : ℤ) ^ #S) =
      (if Nonempty (cycleGraph 4 ≃g K) then 1 else 0) -
        2 * (if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) then 1 else 0) := by
  classical
  have hsub_edges4 : K.edgeFinset ⊆ edges4 := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rw [← edgeFinset_top_fin4, mem_edgeFinset, mem_edgeSet]
    rw [mem_edgeFinset, mem_edgeSet] at he; exact he.ne
  have hle6 : #K.edgeFinset ≤ 6 := (Finset.card_le_card hsub_edges4).trans_eq (by decide)
  have hcard_iso : ∀ {H₁ H₂ : SimpleGraph (Fin 4)} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj],
      Nonempty (H₁ ≃g H₂) → #H₁.edgeFinset = #H₂.edgeFinset := by
    rintro H₁ H₂ _ _ ⟨φ⟩
    rw [← Fintype.card_coe H₁.edgeFinset, ← Fintype.card_coe H₂.edgeFinset]
    exact Fintype.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map φ e, by
          induction e using Sym2.ind with | _ a b =>
          simpa [mem_edgeFinset, mem_edgeSet] using φ.map_rel_iff.mpr
            (by simpa [mem_edgeFinset, mem_edgeSet] using he)⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map φ.symm e, by
          induction e using Sym2.ind with | _ a b =>
          simpa [mem_edgeFinset, mem_edgeSet] using φ.symm.map_rel_iff.mpr
            (by simpa [mem_edgeFinset, mem_edgeSet] using he)⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
  have hc4_edges : #(cycleGraph 4).edgeFinset = 4 := by decide
  have htop_edges : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
    rw [edgeFinset_top_fin4]; decide
  rcases Nat.lt_or_ge #K.edgeFinset 4 with hlt4 | hge4
  · have hfilt : K.edgeFinset.powerset.filter good3Fin4 = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
        obtain ⟨hsub, hgood⟩ := Finset.mem_filter.mp hS
        have := Finset.card_le_card (Finset.mem_powerset.mp hsub); have := hgood.1; omega
    have hnC4 : ¬ Nonempty (cycleGraph 4 ≃g K) := fun h ↦ by have := hcard_iso h; omega
    have hnK4 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) := fun h ↦ by have := hcard_iso h; omega
    simp [hfilt, hnC4, hnK4]
  · interval_cases hk : #K.edgeFinset
    · have hnK4 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) := fun h ↦ by
        have := hcard_iso h; omega
      simp only [hnK4, ↓reduceIte, mul_zero, sub_zero]
      by_cases hgood : good3Fin4 K.edgeFinset
      · have hC4 : Nonempty (cycleGraph 4 ≃g K) := iso_cycle4_of_good3Fin4_card_four K hk hgood
        have hfilt : K.edgeFinset.powerset.filter good3Fin4 = {K.edgeFinset} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          refine ⟨fun ⟨hsub, hg⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hk]; exact hg.1),
            fun heq ↦ heq.symm ▸ ⟨Subset.rfl, hgood⟩⟩
        simp [hC4, hfilt, hk]
      · have hnC4 : ¬ Nonempty (cycleGraph 4 ≃g K) := fun ⟨φ⟩ ↦ hgood (by
          have hedge_of : ∀ {u w}, (cycleGraph 4).Adj u w → s(φ u, φ w) ∈ K.edgeFinset := fun h ↦
            mem_edgeFinset.mpr (K.mem_edgeSet.mpr (φ.map_rel_iff.mpr h))
          have hdeg4 : ∀ u : Fin 4, ∃ w : Fin 4, w ≠ u ∧ (cycleGraph 4).Adj u w := by decide
          have hpair4 : ∀ u v : Fin 4, u ≠ v → ∃ w : Fin 4, w ≠ u ∧ w ≠ v ∧
              ((cycleGraph 4).Adj u w ∨ (cycleGraph 4).Adj v w) := by decide
          have hnotri4 : ∀ u v w : Fin 4, u ≠ v → u ≠ w → v ≠ w →
              ¬ ((cycleGraph 4).Adj u v ∧ (cycleGraph 4).Adj u w ∧ (cycleGraph 4).Adj v w) := by
            decide
          refine ⟨hk.ge, fun v ↦ ?_, fun a b hab ↦ ?_,
            fun _ ⟨x, y, z, hxy, hxz, hyz, exy, exz, eyz⟩ ↦ ?_⟩
          · obtain ⟨w, hw, hadj⟩ := hdeg4 (φ.symm v)
            exact ⟨φ w, fun h ↦ hw (φ.symm_apply_apply w ▸ congrArg φ.symm h),
              by simpa using hedge_of hadj⟩
          · obtain ⟨w, hwa, hwb, hadj⟩ := hpair4 (φ.symm a) (φ.symm b) (φ.symm.injective.ne hab)
            refine ⟨φ w, fun h ↦ hwa (φ.symm_apply_apply w ▸ congrArg φ.symm h),
              fun h ↦ hwb (φ.symm_apply_apply w ▸ congrArg φ.symm h),
              hadj.elim (fun h ↦ Or.inl (by simpa using hedge_of h))
                (fun h ↦ Or.inr (by simpa using hedge_of h))⟩
          · exact hnotri4 (φ.symm x) (φ.symm y) (φ.symm z) (φ.symm.injective.ne hxy)
              (φ.symm.injective.ne hxz) (φ.symm.injective.ne hyz)
              ⟨φ.symm.map_rel_iff.mpr (K.mem_edgeSet.mp (mem_edgeFinset.mp exy)),
               φ.symm.map_rel_iff.mpr (K.mem_edgeSet.mp (mem_edgeFinset.mp exz)),
               φ.symm.map_rel_iff.mpr (K.mem_edgeSet.mp (mem_edgeFinset.mp eyz))⟩)
        have hfilt : K.edgeFinset.powerset.filter good3Fin4 = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
            obtain ⟨hsub, hg⟩ := Finset.mem_filter.mp hS
            exact hgood (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hsub)
              (by rw [hk]; exact hg.1) ▸ hg)
        simp [hnC4, hfilt]
    · have hnC4 : ¬ Nonempty (cycleGraph 4 ≃g K) := fun h ↦ by have := hcard_iso h; omega
      have hnK4 : ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) := fun h ↦ by
        have := hcard_iso h; omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hsub_edges4, hk]; decide :
          #(edges4 \ K.edgeFinset) = 1)
      have he4 : e ∈ edges4 := (Finset.mem_sdiff.mp (by rw [he]; simp)).1
      have hK_erase : K.edgeFinset = edges4.erase e := by
        rw [← Finset.sdiff_singleton_eq_erase, ← he, Finset.sdiff_sdiff_eq_self hsub_edges4]
      simp only [hnC4, ↓reduceIte, hnK4, mul_zero, sub_zero]
      rw [hK_erase, sum_good3Fin4_erase e he4]
    · have heq_edges4 : K.edgeFinset = edges4 :=
        Finset.eq_of_subset_of_card_le hsub_edges4 (by rw [hk]; decide)
      have hK_top : K = ⊤ := by
        ext a b
        have : s(a, b) ∈ K.edgeFinset ↔ s(a, b) ∈ (⊤ : SimpleGraph (Fin 4)).edgeFinset := by
          rw [heq_edges4, edgeFinset_top_fin4]
        simpa [mem_edgeFinset, mem_edgeSet] using this
      have hnC4 : ¬ Nonempty (cycleGraph 4 ≃g K) := fun h ↦ by have := hcard_iso h; omega
      have hK4 : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) := ⟨hK_top ▸ Iso.refl⟩
      simp only [hnC4, ↓reduceIte, hK4, mul_one, zero_sub]
      rw [heq_edges4, sum_good3Fin4_edges4]

private lemma sum_powersetCard_four_ite_iso {V : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph (Fin 4)) (p : Finset V → Prop) [DecidablePred p]
    (hp : ∀ Q, p Q ↔ Nonempty (H ≃g G.induce (Q : Set V))) :
    (∑ Q ∈ (Finset.univ : Finset V).powersetCard 4, if p Q then (1 : ℤ) else 0) =
      (G.inducedSubgraphCopyCount H : ℤ) := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    inducedSubgraphCopyCount_eq_card_finset]
  congr 2; ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ, hp Q]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨φ⟩ ↦ ⟨by simpa [Fintype.card_fin] using (Fintype.card_congr φ.toEquiv).symm, ⟨φ⟩⟩⟩

/-- **Farrell's codegree-3 chromatic coefficient formula**: for `3 ≤ |V|`, the coefficient of
`X^{|V| - 3}` in `P_G(X)` equals
`-\binom{|E(G)|}{3} + (|E(G)| - 2) t(K_3, G) +`
`t_{\mathrm{ind}}(C_4, G) - 2 t_{\mathrm{ind}}(K_4, G)`. -/
theorem coeff_chromaticPolynomial_card_sub_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hV : 3 ≤ Fintype.card V) :
    (PaperLib.Combinatorics.chromaticPolynomial G).coeff (Fintype.card V - 3) =
      -(G.edgeFinset.card.choose 3 : ℤ) +
        ((G.edgeFinset.card : ℤ) - 2) *
          (G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 3)) : ℤ) +
        (G.inducedSubgraphCopyCount (cycleGraph 4) : ℤ) -
        2 * (G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 4)) : ℤ) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let tris : Finset (Finset V) := Finset.univ.filter fun T ↦ G.IsNClique 3 T
  have htris_card : #tris = G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 3)) := by
    rw [← card_cliqueFinset_eq_inducedSubgraphCopyCount_top]; congr 1
  rw [rank_fromEdgeSet_eq_iff_coeff G hV, ← htris_card]
  let Good := G.edgeFinset.powerset.filter fun S : Finset (Sym2 V) ↦
    Fintype.card V - Nat.card (fromEdgeSet (S : Set (Sym2 V))).ConnectedComponent = 3
  let Good₁ := G.edgeFinset.powersetCard 3 \ tris.image (cliqueEdgeFinset G)
  let Good₂ := tris.biUnion fun T ↦
    (G.edgeFinset \ cliqueEdgeFinset G T).image fun e ↦ insert e (cliqueEdgeFinset G T)
  let Good₃ := Good \ (Good₁ ∪ Good₂)
  have htris_img_sub :
      tris.image (cliqueEdgeFinset G) ⊆ G.edgeFinset.powersetCard 3 := fun S hS ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨cliqueEdgeFinset_subset T,
      card_cliqueEdgeFinset_three (Finset.mem_filter.mp hT).2⟩
  have hGood₁_sub : Good₁ ⊆ Good := fun S hS ↦ by
    obtain ⟨hS3, hnot⟩ := Finset.mem_sdiff.mp hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS3
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, ?_⟩
    have hacyc : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic := by
      by_contra ha
      obtain ⟨T, hT, hTS⟩ := cliqueEdgeFinset_eq_of_card_three hsub hcard ha
      exact hnot (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩, hTS⟩)
    rw [card_verts_sub_card_connectedComponent_of_isAcyclic hsub hacyc, hcard]
  have hGood₂_sub : Good₂ ⊆ Good := fun S hS ↦ by
    obtain ⟨T, hT, hST⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hST
    obtain ⟨heG, heT⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨heG, cliqueEdgeFinset_subset T⟩),
      rank_insert_cliqueEdgeFinset_three (Finset.mem_filter.mp hT).2 heG heT⟩
  have hdisj₁₂ : Disjoint Good₁ Good₂ := Finset.disjoint_left.mpr fun S hS1 hS2 ↦ by
    have h3 : #S = 3 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS1).1).2
    obtain ⟨T, hT, hST⟩ := Finset.mem_biUnion.mp hS2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hST
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2,
      card_cliqueEdgeFinset_three (Finset.mem_filter.mp hT).2] at h3; omega
  have hsplit : Good = (Good₁ ∪ Good₂) ∪ Good₃ :=
    (Finset.union_sdiff_of_subset (Finset.union_subset hGood₁_sub hGood₂_sub)).symm
  change ∑ S ∈ Good, (-1 : ℤ) ^ #S = _
  rw [hsplit, Finset.sum_union disjoint_sdiff_self_right, Finset.sum_union hdisj₁₂]
  have hsum_tri : (∑ S ∈ tris.image (cliqueEdgeFinset G), (-1 : ℤ) ^ #S) = -(#tris : ℤ) :=
    sum_cliqueEdgeFinset_image_three tris fun T hT ↦ (Finset.mem_filter.mp hT).2
  have hsum_pow3 : (∑ S ∈ G.edgeFinset.powersetCard 3, (-1 : ℤ) ^ #S) =
      -(G.edgeFinset.card.choose 3 : ℤ) := by
    have hcongr : ∑ S ∈ G.edgeFinset.powersetCard 3, (-1 : ℤ) ^ #S =
        ∑ _S ∈ G.edgeFinset.powersetCard 3, (-1 : ℤ) :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]; norm_num
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_neg, mul_one]
  have hsum₁ : (∑ S ∈ Good₁, (-1 : ℤ) ^ #S) =
      -(G.edgeFinset.card.choose 3 : ℤ) + (#tris : ℤ) := by
    have hs := Finset.sum_sdiff (f := fun S : Finset (Sym2 V) ↦ (-1 : ℤ) ^ #S) htris_img_sub
    change (∑ S ∈ Good₁, (-1 : ℤ) ^ #S) +
        (∑ S ∈ tris.image (cliqueEdgeFinset G), (-1 : ℤ) ^ #S) =
        ∑ S ∈ G.edgeFinset.powersetCard 3, (-1 : ℤ) ^ #S at hs
    linarith [hsum_tri, hsum_pow3]
  have hsum₂ : (∑ S ∈ Good₂, (-1 : ℤ) ^ #S) =
      ((G.edgeFinset.card : ℤ) - 3) * (#tris : ℤ) := by
    have hpw : Set.PairwiseDisjoint (tris : Set (Finset V)) fun T ↦
        (G.edgeFinset \ cliqueEdgeFinset G T).image fun e ↦ insert e (cliqueEdgeFinset G T) := by
      intro T₁ hT₁ T₂ hT₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro S hS₁ hS₂
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hS₂
      have hT₁cl := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₁)).2
      have hT₂cl := (Finset.mem_filter.mp (Finset.mem_coe.mp hT₂)).2
      have hsubS : insert e₁ (cliqueEdgeFinset G T₁) ⊆ G.edgeFinset :=
        Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp he₁).1, cliqueEdgeFinset_subset T₁⟩
      have hcardS : #(insert e₁ (cliqueEdgeFinset G T₁)) = 4 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he₁).2,
          card_cliqueEdgeFinset_three hT₁cl]
      exact hne (eq_of_cliqueEdgeFinset_subset_card_four hsubS hcardS hT₁cl hT₂cl
        (Finset.subset_insert _ _) (heq ▸ Finset.subset_insert _ _))
    rw [show Good₂ = tris.biUnion _ from rfl, Finset.sum_biUnion hpw]
    have hterm : ∀ T ∈ tris,
        (∑ S ∈ (G.edgeFinset \ cliqueEdgeFinset G T).image
          (fun e ↦ insert e (cliqueEdgeFinset G T)), (-1 : ℤ) ^ #S) =
          (#G.edgeFinset : ℤ) - 3 := fun T hT ↦ by
      have hTcl := (Finset.mem_filter.mp hT).2
      have hinj : Set.InjOn (fun e ↦ insert e (cliqueEdgeFinset G T))
          (G.edgeFinset \ cliqueEdgeFinset G T : Finset (Sym2 V)) := fun e₁ he₁ e₂ he₂ heq ↦ by
        have he₁' := (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₁)).2
        have hmem : e₁ ∈ (fun e ↦ insert e (cliqueEdgeFinset G T)) e₂ := by
          rw [← heq]; exact Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hmem).resolve_right he₁'
      rw [Finset.sum_image (f := fun S : Finset (Sym2 V) ↦ (-1 : ℤ) ^ #S) hinj]
      have hcongr : ∑ e ∈ G.edgeFinset \ cliqueEdgeFinset G T,
          (-1 : ℤ) ^ #(insert e (cliqueEdgeFinset G T)) =
          ∑ _e ∈ G.edgeFinset \ cliqueEdgeFinset G T, (1 : ℤ) :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2,
            card_cliqueEdgeFinset_three hTcl]; norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset (cliqueEdgeFinset_subset T), card_cliqueEdgeFinset_three hTcl]
      have h3le : 3 ≤ #G.edgeFinset :=
        (card_cliqueEdgeFinset_three hTcl).symm.trans_le
          (Finset.card_le_card (cliqueEdgeFinset_subset T))
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hGood₃_props : ∀ S ∈ Good₃,
      ∃ (hS : S ⊆ G.edgeFinset), 4 ≤ #S ∧
        (#S = 4 → ¬ ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T ⊆ S) ∧
        (nonIsolatedVerts S).toFinset ∈ (Finset.univ : Finset V).powersetCard 4 ∧
        (nonIsolatedSubgraph hS).coe.Connected := fun S hS ↦ by
    obtain ⟨hS_good, hS_not⟩ := Finset.mem_sdiff.mp hS
    rw [Finset.mem_union, not_or] at hS_not
    have hS_filt := Finset.mem_filter.mp hS_good
    have hsub := Finset.mem_powerset.mp hS_filt.1
    have h3le := card_verts_sub_card_connectedComponent_le_card hsub
    have h4 : 4 ≤ #S := by
      by_contra hlt
      have hcard3 : #S = 3 := by omega
      by_cases htri : S ∈ tris.image (cliqueEdgeFinset G)
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp htri
        have := rank_cliqueEdgeFinset_three (Finset.mem_filter.mp hT).2; omega
      · exact hS_not.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard3⟩, htri⟩)
    have hno4 : #S = 4 → ¬ ∃ T : Finset V, G.IsNClique 3 T ∧ cliqueEdgeFinset G T ⊆ S := by
      rintro hcard4 ⟨T, hT, hTS⟩
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by
        rw [Finset.card_sdiff_of_subset hTS, card_cliqueEdgeFinset_three hT]; omega :
          0 < #(S \ cliqueEdgeFinset G T))
      obtain ⟨heS, heT⟩ := Finset.mem_sdiff.mp he
      have heq : insert e (cliqueEdgeFinset G T) = S :=
        Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨heS, hTS⟩)
          (by rw [Finset.card_insert_of_notMem heT, card_cliqueEdgeFinset_three hT, hcard4])
      refine hS_not.2 (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩,
        Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨hsub heS, heT⟩, heq⟩⟩)
    obtain ⟨hcard4, hconn⟩ := nonIsolated_four_connected_of_good3 hsub hS_filt.2 h4 hno4
    refine ⟨hsub, h4, hno4, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hconn⟩
    rwa [← Set.ncard_coe_finset, Set.coe_toFinset, ← Nat.card_coe_set_eq]
  have hsum₃ : (∑ S ∈ Good₃, (-1 : ℤ) ^ #S) =
      (G.inducedSubgraphCopyCount (cycleGraph 4) : ℤ) -
        2 * (G.inducedSubgraphCopyCount (⊤ : SimpleGraph (Fin 4)) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun S hS ↦ (hGood₃_props S hS).2.2.2.1) (fun S ↦ (-1 : ℤ) ^ #S)]
    have hfib : ∀ Q ∈ (Finset.univ : Finset V).powersetCard 4,
        (∑ S ∈ Good₃.filter (fun S ↦ (nonIsolatedVerts S).toFinset = Q), (-1 : ℤ) ^ #S) =
          (if Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) then (1 : ℤ) else 0) -
            2 * (if Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) then
              1 else 0) := fun Q hQ ↦ by
      have hQ4 : #Q = 4 := (Finset.mem_powersetCard.mp hQ).2
      let eQ : Fin 4 ≃ Q := (finCongr (by rw [Fintype.card_coe, hQ4])).trans
        (Fintype.equivFin Q).symm
      let K : SimpleGraph (Fin 4) := (G.induce (Q : Set V)).comap eQ
      have φ : K ≃g G.induce (Q : Set V) :=
        { toEquiv := eQ, map_rel_iff' := fun {a b} ↦ Iff.rfl }
      let embV : Fin 4 ↪ V := ⟨fun i ↦ (eQ i).val, fun a b h ↦ eQ.injective (Subtype.ext h)⟩
      let embE : Sym2 (Fin 4) ↪ Sym2 V := ⟨Sym2.map embV, sym2Map_injective embV.injective⟩
      let mapE (E : Finset (Sym2 (Fin 4))) : Finset (Sym2 V) := E.map embE
      have mkIso : ∀ {E : Finset (Sym2 (Fin 4))} {S : Finset (Sym2 V)}
          (_ : mapE E = S) (hsubS : S ⊆ G.edgeFinset)
          (_ : ∀ a : Fin 4, a ∈ nonIsolatedVerts E)
          (_ : (nonIsolatedVerts S).toFinset = Q),
          fromEdgeSet (E : Set (Sym2 (Fin 4))) ≃g (nonIsolatedSubgraph hsubS).coe :=
        fun {E S} hmap hsubS hspanE hnonIso ↦
          let memQ : ∀ v : (nonIsolatedSubgraph hsubS).verts, v.val ∈ Q := fun v ↦ by
            have hv : v.val ∈ nonIsolatedVerts S := v.property
            rw [← Set.mem_toFinset, hnonIso] at hv; exact hv
          { toFun := fun a ↦ ⟨embV a, by
              obtain ⟨b, hab⟩ := mem_nonIsolatedVerts_iff.mp (hspanE a)
              rw [fromEdgeSet_adj] at hab
              exact ⟨embV b, by
                rw [fromEdgeSet_adj, Finset.mem_coe, ← hmap]
                exact ⟨Finset.mem_map.mpr ⟨s(a, b), hab.1, rfl⟩, embV.injective.ne hab.2⟩⟩⟩
            invFun := fun v ↦ eQ.symm ⟨v.val, memQ v⟩
            left_inv := fun a ↦ eQ.symm_apply_apply a
            right_inv := fun v ↦ Subtype.ext (by
              change (eQ (eQ.symm ⟨v.val, memQ v⟩)).val = v.val
              exact congrArg Subtype.val (eQ.apply_symm_apply ⟨v.val, memQ v⟩))
            map_rel_iff' := fun {a b} ↦ by
              change (fromEdgeSet (S : Set (Sym2 V))).Adj (embV a) (embV b) ↔
                (fromEdgeSet (E : Set (Sym2 (Fin 4)))).Adj a b
              rw [← hmap, fromEdgeSet_adj, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_coe,
                show s(embV a, embV b) = embE s(a, b) from rfl, Finset.mem_map']
              exact and_congr Iff.rfl embV.injective.ne_iff }
      have hsum_trans :
          (∑ S ∈ Good₃.filter (fun S ↦ (nonIsolatedVerts S).toFinset = Q), (-1 : ℤ) ^ #S) =
          ∑ E ∈ K.edgeFinset.powerset.filter good3Fin4, (-1 : ℤ) ^ #E := by
        symm
        refine Finset.sum_bij (fun E _ ↦ mapE E) (fun E hE ↦ ?_)
          (fun E₁ _ E₂ _ h ↦ Finset.map_injective embE h) (fun S hS ↦ ?_) (fun E _ ↦ by simp [mapE])
        · obtain ⟨hsubE, hgoodE⟩ := Finset.mem_filter.mp hE
          rw [Finset.mem_powerset] at hsubE
          have hsubS : mapE E ⊆ G.edgeFinset := fun e he ↦ by
            obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
            induction e' using Sym2.ind with | _ a b =>
            exact mem_edgeFinset.mpr (G.mem_edgeSet.mpr (K.mem_edgeSet.mp
              (mem_edgeFinset.mp (hsubE he'))))
          obtain ⟨_, hspanE, hconnE, hno4E⟩ := (good3Fin4_iff_connected hsubE).mp hgoodE
          have hnonIso_eq : (nonIsolatedVerts (mapE E)).toFinset = Q := by
            ext v; rw [Set.mem_toFinset, mem_nonIsolatedVerts_iff]
            constructor
            · rintro ⟨w, hvw⟩
              rw [fromEdgeSet_adj, Finset.mem_coe] at hvw
              obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hvw.1
              induction e' using Sym2.ind with | _ a b =>
              rcases Sym2.mem_iff.mp (he' ▸ Sym2.mem_mk_left v w) with rfl | rfl <;> exact
                  (eQ _).property
            · intro hv
              let a := eQ.symm ⟨v, hv⟩
              obtain ⟨b, hab⟩ := mem_nonIsolatedVerts_iff.mp (hspanE a)
              rw [fromEdgeSet_adj] at hab
              have hea : v = embV a := (congrArg Subtype.val (eQ.apply_symm_apply ⟨v, hv⟩)).symm
              refine ⟨embV b, ?_⟩
              rw [fromEdgeSet_adj, Finset.mem_coe]
              exact ⟨hea ▸ Finset.mem_map.mpr ⟨s(a, b), hab.1, rfl⟩,
                fun heq ↦ hab.2 (embV.injective (hea.symm.trans heq))⟩
          have hiso_sub := mkIso rfl hsubS hspanE hnonIso_eq
          have hconnS := hconnE.map hiso_sub.toHom hiso_sub.surjective
          have hrkS : Fintype.card V -
              Nat.card (fromEdgeSet (mapE E : Set (Sym2 V))).ConnectedComponent = 3 := by
            rw [card_rank_nonIsolatedSubgraph hsubS, card_connectedComponent_eq_one_iff.mpr hconnS,
              nonIsolatedSubgraph_verts_eq, ← Set.coe_toFinset (nonIsolatedVerts (mapE E)),
              hnonIso_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hQ4]
          have hcardE : #(mapE E) = #E := Finset.card_map embE
          have hnot₁ : mapE E ∉ Good₁ := fun h1 ↦ by
            have := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h1).1).2; omega
          have hnot₂ : mapE E ∉ Good₂ := fun h2 ↦ by
            obtain ⟨T, hT, hST⟩ := Finset.mem_biUnion.mp h2
            obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hST
            have hTcl := (Finset.mem_filter.mp hT).2
            have h4 : #(mapE E) = 4 := by
              rw [← heq, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp he).2,
                card_cliqueEdgeFinset_three hTcl]
            have hTsubQ : T ⊆ Q := fun v hv ↦ by
              obtain ⟨w, _, hvw, he_mem⟩ := exists_mem_cliqueEdgeFinset_of_three hTcl hv
              rw [← hnonIso_eq, Set.mem_toFinset]
              exact ⟨w, by
                rw [fromEdgeSet_adj, Finset.mem_coe, ← heq]
                exact ⟨Finset.mem_insert_of_mem he_mem, hvw⟩⟩
            let fT : T → Fin 4 := fun v ↦ eQ.symm ⟨v.val, hTsubQ v.property⟩
            have hfT : ∀ v : T, embV (fT v) = v.val := fun v ↦
              congrArg Subtype.val (eQ.apply_symm_apply ⟨v.val, hTsubQ v.property⟩)
            let T' : Finset (Fin 4) := T.attach.map ⟨fT, fun a b h ↦
              Subtype.ext (Subtype.mk.inj (eQ.symm.injective h))⟩
            have hT'cl : K.IsNClique 3 T' := by
              refine ⟨fun a ha b hb hab ↦ ?_,
                by rw [Finset.card_map, Finset.card_attach, hTcl.card_eq]⟩
              obtain ⟨⟨x, hx⟩, -, hax⟩ := Finset.mem_map.mp ha
              obtain ⟨⟨y, hy⟩, -, hby⟩ := Finset.mem_map.mp hb
              rw [← hax, ← hby]
              change G.Adj (embV (fT ⟨x, hx⟩)) (embV (fT ⟨y, hy⟩))
              rw [hfT ⟨x, hx⟩, hfT ⟨y, hy⟩]
              exact hTcl.isClique hx hy fun h ↦ hab (by rw [← hax, ← hby]; subst h; rfl)
            have hT'sub : cliqueEdgeFinset K T' ⊆ E := fun e' he' ↦ by
              rw [mem_cliqueEdgeFinset_iff] at he'
              induction e' using Sym2.ind with | _ a b =>
              obtain ⟨⟨x, hx⟩, -, hax⟩ := Finset.mem_map.mp (he'.2 a (Sym2.mem_mk_left a b))
              obtain ⟨⟨y, hy⟩, -, hby⟩ := Finset.mem_map.mp (he'.2 b (Sym2.mem_mk_right a b))
              have hxy : x ≠ y := fun h ↦
                (K.mem_edgeSet.mp (mem_edgeFinset.mp he'.1)).ne
                  (by rw [← hax, ← hby, show (⟨x, hx⟩ : T) = ⟨y, hy⟩ from Subtype.ext h])
              have heS : s(x, y) ∈ mapE E := by
                rw [← heq]
                exact Finset.mem_insert_of_mem (mem_cliqueEdgeFinset_iff.mpr
                  ⟨mem_edgeFinset.mpr (hTcl.isClique hx hy hxy), fun z hz ↦ by
                    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩)
              obtain ⟨e₀, he₀, he₀'⟩ := Finset.mem_map.mp heS
              have heq_e₀ : embE s(a, b) = embE e₀ := by
                rw [← hax, ← hby, he₀']
                change s(embV (fT ⟨x, hx⟩), embV (fT ⟨y, hy⟩)) = s(x, y)
                rw [hfT ⟨x, hx⟩, hfT ⟨y, hy⟩]
              exact (embE.injective heq_e₀) ▸ he₀
            exact hno4E (hcardE ▸ h4) ⟨T', hT'cl, hT'sub⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hsubS, hrkS⟩,
            fun h ↦ (Finset.mem_union.mp h).elim hnot₁ hnot₂⟩, hnonIso_eq⟩
        · obtain ⟨hS_good₃, hnonIso⟩ := Finset.mem_filter.mp hS
          obtain ⟨hsubS, h4S, hno4S, _, hconnS⟩ := hGood₃_props S hS_good₃
          let E : Finset (Sym2 (Fin 4)) := K.edgeFinset.filter fun e ↦ embE e ∈ S
          have hsubE : E ⊆ K.edgeFinset := Finset.filter_subset _ _
          have hmapE : mapE E = S := by
            ext s; simp only [mapE, Finset.mem_map, Finset.mem_filter, E]
            constructor
            · rintro ⟨e, ⟨_, heS⟩, rfl⟩; exact heS
            · intro hs
              have hnd : ¬ s.IsDiag := G.not_isDiag_of_mem_edgeFinset (hsubS hs)
              induction s using Sym2.ind with | _ a b =>
              rw [Sym2.mk_isDiag_iff] at hnd
              have hadjS : (fromEdgeSet (S : Set (Sym2 V))).Adj a b := by
                rw [fromEdgeSet_adj]; exact ⟨hs, hnd⟩
              have haQ : a ∈ Q := by rw [← hnonIso, Set.mem_toFinset]; exact ⟨b, hadjS⟩
              have hbQ : b ∈ Q := by rw [← hnonIso, Set.mem_toFinset]; exact ⟨a, hadjS.symm⟩
              let x := eQ.symm ⟨a, haQ⟩; let y := eQ.symm ⟨b, hbQ⟩
              have hax : embV x = a := congrArg Subtype.val (eQ.apply_symm_apply ⟨a, haQ⟩)
              have hby : embV y = b := congrArg Subtype.val (eQ.apply_symm_apply ⟨b, hbQ⟩)
              refine ⟨s(x, y), ⟨mem_edgeFinset.mpr (K.mem_edgeSet.mpr ?_), ?_⟩, ?_⟩
              · change G.Adj (eQ x).val (eQ y).val
                rw [show (eQ x).val = a from hax, show (eQ y).val = b from hby]
                exact G.mem_edgeSet.mp (mem_edgeFinset.mp (hsubS hs))
              · simpa only [embE, Function.Embedding.coeFn_mk, Sym2.map_mk, hax, hby] using hs
              · simp [embE, hax, hby]
          have h4E : 4 ≤ #E := by rwa [← Finset.card_map embE, show E.map embE = S from hmapE]
          have hspanE : ∀ a : Fin 4, a ∈ nonIsolatedVerts E := fun a ↦ by
            have hv : embV a ∈ nonIsolatedVerts S := by
              rw [← Set.coe_toFinset (nonIsolatedVerts S), hnonIso]; exact (eQ a).property
            obtain ⟨w, hw⟩ := mem_nonIsolatedVerts_iff.mp hv
            rw [fromEdgeSet_adj, Finset.mem_coe, ← hmapE] at hw
            obtain ⟨e', he', heq⟩ := Finset.mem_map.mp hw.1
            induction e' using Sym2.ind with | _ x y =>
            rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ _) with ha | ha
            · obtain rfl := embV.injective ha
              exact ⟨y, by
                rw [fromEdgeSet_adj, Finset.mem_coe]
                exact ⟨he', fun h ↦ hw.2 (Sym2.mk_isDiag_iff.mp (by
                  rw [← heq, h]; simp [embE]))⟩⟩
            · obtain rfl := embV.injective ha
              exact ⟨x, by
                rw [fromEdgeSet_adj, Finset.mem_coe]
                exact ⟨Sym2.eq_swap ▸ he', fun h ↦ hw.2 (Sym2.mk_isDiag_iff.mp (by
                  rw [← heq, h]; simp [embE]))⟩⟩
          have hiso_sub := mkIso hmapE hsubS hspanE hnonIso
          have hconnE := hconnS.map hiso_sub.symm.toHom hiso_sub.symm.surjective
          have hno4E : #E = 4 →
              ¬ ∃ T : Finset (Fin 4), K.IsNClique 3 T ∧ cliqueEdgeFinset K T ⊆ E := by
            rintro hE4 ⟨T', hT', hT'E⟩
            let T : Finset V := T'.map embV
            have hTcl : G.IsNClique 3 T := by
              refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hT'.card_eq]⟩
              obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
              obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp hy
              rw [← hax, ← hby]
              exact hT'.isClique ha hb fun h ↦ hxy (by rw [← hax, ← hby, h])
            have hTS : cliqueEdgeFinset G T ⊆ S := fun e he ↦ by
              rw [mem_cliqueEdgeFinset_iff] at he
              induction e using Sym2.ind with | _ x y =>
              have hxy : x ≠ y := (G.mem_edgeSet.mp (mem_edgeFinset.mp he.1)).ne
              obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp (he.2 x (Sym2.mem_mk_left x y))
              obtain ⟨b, hb, hby⟩ := Finset.mem_map.mp (he.2 y (Sym2.mem_mk_right x y))
              have hes : s(a, b) ∈ cliqueEdgeFinset K T' := mem_cliqueEdgeFinset_iff.mpr
                ⟨mem_edgeFinset.mpr (hT'.isClique ha hb fun h ↦ hxy (by rw [← hax, ← hby, h])),
                  fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption⟩
              have he_eq : embE s(a, b) = s(x, y) := by simp [embE, hax, hby]
              rw [← hmapE, ← he_eq]
              exact Finset.mem_map_of_mem _ (hT'E hes)
            exact hno4S (by rw [← hmapE, Finset.card_map, hE4]) ⟨T, hTcl, hTS⟩
          exact ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubE,
            (good3Fin4_iff_connected hsubE).mpr ⟨h4E, hspanE, hconnE, hno4E⟩⟩, hmapE⟩
      rw [hsum_trans, sum_good3Fin4_eq K]
      have hc4_iff : Nonempty (cycleGraph 4 ≃g K) ↔
          Nonempty (cycleGraph 4 ≃g G.induce (Q : Set V)) :=
        ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ.symm⟩⟩
      have hk4_iff : Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g K) ↔
          Nonempty ((⊤ : SimpleGraph (Fin 4)) ≃g G.induce (Q : Set V)) :=
        ⟨fun ⟨ψ⟩ ↦ ⟨ψ.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨ψ.trans φ.symm⟩⟩
      simp only [hc4_iff, hk4_iff]
    rw [Finset.sum_congr rfl hfib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_powersetCard_four_ite_iso G (cycleGraph 4) _ (fun _ ↦ Iff.rfl),
      sum_powersetCard_four_ite_iso G (⊤ : SimpleGraph (Fin 4)) _ (fun _ ↦ Iff.rfl)]
  rw [hsum₁, hsum₂, hsum₃]
  ring

end LeadingCodegrees

end SimpleGraph
