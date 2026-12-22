module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.GraphFactor.BridgelessCubic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.FinCases

/-!
# Schönberger's 2-Edge Avoidance Theorem for Bridgeless Cubic Graphs

This module proves Schönberger's (1934) $2$-edge avoidance strengthening of Petersen's (1891)
$1$-factor theorem for finite bridgeless cubic simple graphs on canonical `Mathlib` `SimpleGraph`
and `SimpleGraph.Subgraph.IsPerfectMatching` carriers via Tutte's $1$-factor theorem
(`SimpleGraph.tutte`):

1. **Odd-regular parity**: every finite $d$-regular simple graph with $d$ odd has even vertex
   cardinality (`SimpleGraph.even_card_of_isRegularOfDegree_odd` and its decidability-free
   `Set.ncard` neighbor variant `SimpleGraph.even_card_of_forall_ncard_neighborSet_odd`).
2. **Schönberger's theorem (1934)**: every finite bridgeless $3$-regular simple graph admits a
   perfect matching avoiding any two prescribed vertex pairs `e₁, e₂ : Sym2 V`
   (`SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_deleteEdges_two` and
   `SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_avoiding_two`, together with
   decidability-free `Set.ncard` versions).
3. **Single-edge avoidance and Petersen's theorem (1891)**: every finite bridgeless $3$-regular
   simple graph admits a perfect matching avoiding any single prescribed vertex pair
   (`SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_avoiding_one`) and hence admits a
   perfect matching (`SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_of_bridgeless` and
   `SimpleGraph.exists_isPerfectMatching_of_bridgeless_of_ncard`).
4. **Positive and sharpness witnesses for two-edge avoidance**: the complete graph $K_4$ is
   bridgeless and $3$-regular and admits a perfect matching avoiding any two prescribed vertex pairs
   (`SimpleGraph.exists_isPerfectMatching_avoiding_two_top_fin_four`), while deleting the three
   edges incident to vertex `0` destroys all perfect matchings
   (`SimpleGraph.not_exists_isPerfectMatching_deleteEdges_three_top_fin_four`), demonstrating
   sharpness of the bound of two avoided edges in Schönberger's theorem.

## Main declarations

- `SimpleGraph.even_card_of_isRegularOfDegree_odd`,
  `SimpleGraph.even_card_of_forall_ncard_neighborSet_odd`.
- `SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_deleteEdges_two`,
  `SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_avoiding_two`,
  `SimpleGraph.exists_isPerfectMatching_deleteEdges_two_of_ncard`,
  `SimpleGraph.exists_isPerfectMatching_avoiding_two_of_ncard`.
- `SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_avoiding_one`,
  `SimpleGraph.IsRegularOfDegree.exists_isPerfectMatching_of_bridgeless`,
  `SimpleGraph.exists_isPerfectMatching_of_bridgeless_of_ncard`.
- `SimpleGraph.exists_isPerfectMatching_avoiding_two_top_fin_four`,
  `SimpleGraph.not_exists_isPerfectMatching_deleteEdges_three_top_fin_four`.

## References

* Moharram N. Iradmusa, *Counterexamples to a conjecture on matching Kneser graphs*,
  arXiv:2107.04998 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Parity

variable {V : Type*}

/-- Every finite `d`-regular simple graph with `d` odd has an even number of vertices. -/
theorem even_card_of_isRegularOfDegree_odd [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : Odd d) : Even (Fintype.card V) := by
  have hsum : Fintype.card V * d = 2 * G.edgeFinset.card := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    exact h
  obtain ⟨k, hk⟩ := hd
  have hsum' : 2 * (Fintype.card V * k) + Fintype.card V = 2 * G.edgeFinset.card := by
    calc
      2 * (Fintype.card V * k) + Fintype.card V
          = Fintype.card V * (2 * k + 1) := by ring
      _ = Fintype.card V * d := by rw [← hk]
      _ = 2 * G.edgeFinset.card := hsum
  refine ⟨G.edgeFinset.card - Fintype.card V * k, ?_⟩
  omega

/-- Every finite simple graph in which every vertex has `Set.ncard` neighbor count `d` with `d`
odd has even vertex cardinality. -/
theorem even_card_of_forall_ncard_neighborSet_odd [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = d) (hd : Odd d) : Even (Fintype.card V) := by
  classical
  have hreg' : G.IsRegularOfDegree d := fun v ↦ by
    rw [← G.ncard_neighborSet]
    exact hreg v
  exact even_card_of_isRegularOfDegree_odd hreg' hd

end Parity

section SchonbergerAndPetersen

variable {V : Type*}

private lemma cut_darts_odd_of_cubic_odd [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {C : Finset V} (hC : Odd C.card) :
    Odd ((C ×ˢ Cᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
  let inC : Finset (V × V) := (C ×ˢ C).filter fun p ↦ G.Adj p.1 p.2
  let outC : Finset (V × V) := (C ×ˢ Cᶜ).filter fun p ↦ G.Adj p.1 p.2
  have hin_even : Even inC.card := by
    let H := G.induce (C : Set V)
    have heq : inC.card = 2 * H.edgeFinset.card := by
      rw [H.two_mul_card_edgeFinset]
      refine Finset.card_bij (fun p hp ↦ ⟨⟨p.1, (Finset.mem_product.mp
          (Finset.mem_filter.mp hp).1).1⟩,
          ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩⟩) ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p q _ _ hpq
        exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hpq))
          (congrArg Subtype.val (congrArg Prod.snd hpq))
      · intro q hq
        refine ⟨(q.1.val, q.2.val), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨q.1.property, q.2.property⟩, (Finset.mem_filter.mp hq).2⟩, ?_⟩
        ext <;> rfl
    rw [heq]
    exact even_two_mul _
  have hsum : inC.card + outC.card = 3 * C.card := by
    have hsplit : ∀ u ∈ C,
        ((C.filter fun v ↦ G.Adj u v).card + (Cᶜ.filter fun v ↦ G.Adj u v).card) = 3 := by
      intro u _
      have hdisj : Disjoint (C.filter fun v ↦ G.Adj u v) (Cᶜ.filter fun v ↦ G.Adj u v) :=
        Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp hv₂).1) (Finset.mem_filter.mp hv₁).1
      have hunion : (C.filter fun v ↦ G.Adj u v) ∪ (Cᶜ.filter fun v ↦ G.Adj u v) =
          G.neighborFinset u := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, mem_neighborFinset]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree,
        hreg.degree_eq u]
    have h1 : inC.card = ∑ u ∈ C, (C.filter fun v ↦ G.Adj u v).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter]
    have h2 : outC.card = ∑ u ∈ C, (Cᶜ.filter fun v ↦ G.Adj u v).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter]
    calc
      inC.card + outC.card
        = ∑ u ∈ C, ((C.filter fun v ↦ G.Adj u v).card +
            (Cᶜ.filter fun v ↦ G.Adj u v).card) := by rw [h1, h2, ← Finset.sum_add_distrib]
      _ = ∑ _u ∈ C, 3 := Finset.sum_congr rfl hsplit
      _ = 3 * C.card := by simp [mul_comm]
  have h3C : Odd (3 * C.card) := (by decide : Odd 3).mul hC
  change Odd outC.card
  by_contra hout
  obtain ⟨a, ha⟩ := hin_even
  obtain ⟨b, hb⟩ := Nat.not_odd_iff_even.mp hout
  obtain ⟨c, hc⟩ := h3C
  omega

private lemma walk_crosses_finset {V : Type*} {H : SimpleGraph V} {C : Finset V} {u v : V}
    (p : H.Walk u v) (hu : u ∈ C) (hv : v ∉ C) :
    ∃ a ∈ C, ∃ b ∉ C, H.Adj a b := by
  induction p with
  | nil => exact absurd hu hv
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ C
    · exact ih hw hv
    · exact ⟨u, hu, w, hw, hadj⟩

private lemma three_le_cut_darts_of_bridgeless_cubic [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {C : Finset V} (hC : Odd C.card) :
    3 ≤ ((C ×ˢ Cᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2).card := by
  set outC := (C ×ˢ Cᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hodd : Odd outC.card := cut_darts_odd_of_cubic_odd hreg hC
  have hne1 : outC.card ≠ 1 := by
    intro h1
    obtain ⟨⟨u, v⟩, huv⟩ := Finset.card_eq_one.mp h1
    have hmem : (u, v) ∈ outC := huv ▸ Finset.mem_singleton_self (u, v)
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hmem
    obtain ⟨huC, hvCc⟩ := Finset.mem_product.mp hprod
    have hvC : v ∉ C := Finset.mem_compl.mp hvCc
    have hbridge : G.IsBridge s(u, v) := by
      rw [isBridge_iff]
      rintro ⟨p⟩
      obtain ⟨a, haC, b, hbC, hab⟩ := walk_crosses_finset p huC hvC
      rw [deleteEdges_adj] at hab
      have hab' : (a, b) ∈ outC :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haC, Finset.mem_compl.mpr hbC⟩, hab.1⟩
      rw [huv, Finset.mem_singleton] at hab'
      cases hab'
      exact hab.2 (Set.mem_singleton _)
    exact hbr s(u, v) (G.mem_edgeSet.mpr hadj) hbridge
  obtain ⟨m, hm⟩ := hodd
  omega

private lemma oddComponents_ncard_iff_odd_ncard [Fintype V]
    {G : SimpleGraph V} (hVeven : Even (Fintype.card V)) (U : Set V) :
    Odd ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ↔ Odd U.ncard := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  have hverts : Nat.card ↥((⊤ : G.Subgraph).deleteVerts U).verts = (Uᶜ : Set V).ncard := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, ← Set.compl_eq_univ_sdiff,
      Nat.card_coe_set_eq]
  have hsum : U.ncard + (Uᶜ : Set V).ncard = Fintype.card V := by
    rw [Set.ncard_add_ncard_compl U (Set.toFinite U) (Set.toFinite Uᶜ),
      Nat.card_eq_fintype_card]
  have hodd_verts : Odd (Nat.card ↥((⊤ : G.Subgraph).deleteVerts U).verts) ↔ Odd U.ncard := by
    rw [hverts]
    obtain ⟨m, hm⟩ := hVeven
    constructor <;> intro h <;> obtain ⟨k, hk⟩ := h <;> exact ⟨m - k - 1, by omega⟩
  exact H.odd_ncard_oddComponents.trans hodd_verts

private lemma not_isTutteViolator_deleteEdges_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (e₁ e₂ : Sym2 V) (U : Set V) :
    ¬ (G.deleteEdges {e₁, e₂}).IsTutteViolator U := by
  classical
  set G' := G.deleteEdges {e₁, e₂}
  set H := ((⊤ : G'.Subgraph).deleteVerts U).coe
  intro hviol
  change U.ncard < H.oddComponents.ncard at hviol
  have hVeven : Even (Fintype.card V) := even_card_of_isRegularOfDegree_odd hreg (by decide)
  have hpar : Odd H.oddComponents.ncard ↔ Odd U.ncard :=
    oddComponents_ncard_iff_odd_ncard hVeven U
  have hge2 : U.ncard + 2 ≤ H.oddComponents.ncard := by
    by_cases hU : Odd U.ncard
    · obtain ⟨k, hk⟩ := hU
      obtain ⟨m, hm⟩ := hpar.mpr ⟨k, hk⟩
      omega
    · have hUev : Even U.ncard := Nat.not_odd_iff_even.mp hU
      have hCev : Even H.oddComponents.ncard := Nat.not_odd_iff_even.mp (mt hpar.mp hU)
      obtain ⟨k, hk⟩ := hUev
      obtain ⟨m, hm⟩ := hCev
      omega
  let compVerts (c : H.ConnectedComponent) : Finset V :=
    c.supp.toFinset.image Subtype.val
  have hcomp_card : ∀ c : H.ConnectedComponent, (compVerts c).card = c.supp.ncard := fun c ↦ by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
  have hcomp_not_U : ∀ c : H.ConnectedComponent, ∀ v ∈ compVerts c, v ∉ U := by
    intro c v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    exact w.property.2
  have hcomp_disj : Pairwise fun c₁ c₂ : H.ConnectedComponent ↦
      Disjoint (compVerts c₁) (compVerts c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨w₂, hw₂, hw_eq⟩ := Finset.mem_image.mp hv₂
    have hweq : w₁ = w₂ := Subtype.ext hw_eq.symm
    exact hne (ConnectedComponent.eq_of_common_vertex (Set.mem_toFinset.mp hw₁)
      (hweq ▸ Set.mem_toFinset.mp hw₂))
  let dartSet (c : H.oddComponents) : Finset (V × V) :=
    ((compVerts c.val ×ˢ (compVerts c.val)ᶜ).filter fun p : V × V ↦ G.Adj p.1 p.2)
  have hdart_lb : ∀ c : H.oddComponents, 3 ≤ (dartSet c).card := fun c ↦
    three_le_cut_darts_of_bridgeless_cubic hreg hbr (by rw [hcomp_card c.val]; exact c.property)
  let totalDarts : Finset (H.oddComponents × (V × V)) :=
    Finset.univ.sigma dartSet |>.map ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by
      cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
  have hmem_dart : ∀ z ∈ totalDarts, z.2 ∈ dartSet z.1 := by
    intro z hz
    obtain ⟨⟨c', p'⟩, hσ, hEq⟩ := Finset.mem_map.mp hz
    cases hEq
    exact (Finset.mem_sigma.mp hσ).2
  have htotal_lb : 3 * H.oddComponents.ncard ≤ totalDarts.card := by
    have hcard_eq : totalDarts.card = ∑ c : H.oddComponents, (dartSet c).card := by
      rw [Finset.card_map, Finset.card_sigma]
    rw [hcard_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    calc
      3 * Fintype.card H.oddComponents
        = ∑ _c : H.oddComponents, 3 := by simp [mul_comm]
      _ ≤ ∑ c : H.oddComponents, (dartSet c).card := Finset.sum_le_sum fun c _ ↦ hdart_lb c
  let forbidden : Finset (Sym2 V) := {e₁, e₂}
  let caseA := totalDarts.filter fun x ↦ s(x.2.1, x.2.2) ∉ forbidden
  let caseB := totalDarts.filter fun x ↦ s(x.2.1, x.2.2) ∈ forbidden
  have htotal_split : totalDarts.card = caseA.card + caseB.card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not (s := totalDarts)
      (p := fun x ↦ s(x.2.1, x.2.2) ∈ forbidden)]
  have hcaseA_mem : ∀ x ∈ caseA, x.2.2 ∈ U := by
    intro ⟨c, u, v⟩ hx
    have hx' := Finset.mem_filter.mp hx
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp (hmem_dart _ hx'.1)
    obtain ⟨huC, hvCc⟩ := Finset.mem_product.mp hprod
    have hvC : v ∉ compVerts c.val := Finset.mem_compl.mp hvCc
    have huU : u ∉ U := hcomp_not_U c.val u huC
    by_contra hvU
    have hadj_G' : G'.Adj u v := by
      refine deleteEdges_adj.mpr ⟨hadj, ?_⟩
      intro hforb
      apply hx'.2
      simpa [forbidden] using hforb
    let uH : ((⊤ : G'.Subgraph).deleteVerts U).verts := ⟨u, Set.mem_univ u, huU⟩
    let vH : ((⊤ : G'.Subgraph).deleteVerts U).verts := ⟨v, Set.mem_univ v, hvU⟩
    have hadj_H : H.Adj uH vH := Subgraph.Adj.coe <|
      Subgraph.deleteVerts_adj.mpr ⟨Set.mem_univ u, huU, Set.mem_univ v, hvU, hadj_G'⟩
    obtain ⟨w, hw_supp, hw_eq⟩ := Finset.mem_image.mp huC
    have hw_eq' : w = uH := Subtype.ext hw_eq
    have huH_supp : uH ∈ c.val.supp := hw_eq' ▸ Set.mem_toFinset.mp hw_supp
    have hvH_supp : vH ∈ c.val.supp :=
      ((c.val.mem_supp_congr_adj hadj_H).mp huH_supp)
    exact hvC (Finset.mem_image.mpr ⟨vH, Set.mem_toFinset.mpr hvH_supp, rfl⟩)
  have hcaseA_ub : caseA.card ≤ 3 * U.ncard := by
    let targetA := Finset.univ.filter fun q : V × V ↦ q.1 ∈ U ∧ G.Adj q.1 q.2
    have hinjA : caseA.card ≤ targetA.card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (x.2.2, x.2.1)) ?_ ?_
      · intro x hx
        have hvU := hcaseA_mem x hx
        have hx1 := (Finset.mem_filter.mp hx).1
        have hadj := (Finset.mem_filter.mp (hmem_dart x hx1)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU, hadj.symm⟩
      · intro x hx y hy hxy
        have h22 : x.2.2 = y.2.2 := congrArg Prod.fst hxy
        have h21 : x.2.1 = y.2.1 := congrArg Prod.snd hxy
        have hxC := (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmem_dart x (Finset.mem_filter.mp hx).1)).1).1
        have hyC := (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmem_dart y (Finset.mem_filter.mp hy).1)).1).1
        have hc_eq : x.1 = y.1 := by
          by_contra hne
          have hdisj := hcomp_disj (Subtype.coe_ne_coe.mpr hne)
          exact Finset.disjoint_left.mp hdisj hxC (h21 ▸ hyC)
        cases x; cases y; simp only at hc_eq h21 h22
        subst hc_eq
        congr 1
        exact Prod.ext h21 h22
    have htargetA : targetA.card = 3 * U.ncard := by
      let Ufin : Finset V := U.toFinset
      have hU_eq : targetA.card = ∑ u ∈ Ufin, (G.neighborFinset u).card := by
        let pairEmb (u : V) : V ↪ V × V := ⟨fun v ↦ (u, v), fun _ _ h ↦ congrArg Prod.snd h⟩
        have heq : targetA = Ufin.biUnion fun u ↦ (G.neighborFinset u).map (pairEmb u) := by
          ext ⟨u, v⟩
          simp only [targetA, Ufin, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_map, mem_neighborFinset, pairEmb]
          constructor
          · rintro ⟨hu, huv⟩; exact ⟨u, hu, v, huv, rfl⟩
          · rintro ⟨u', hu', v', huv', h⟩
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨hu', huv'⟩
        rw [heq, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
        · intro u₁ _ u₂ _ hne
          refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_
          obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h₁
          obtain ⟨_, _, h2⟩ := Finset.mem_map.mp h₂
          exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      rw [hU_eq]
      calc
        ∑ u ∈ Ufin, (G.neighborFinset u).card
          = ∑ _u ∈ Ufin, 3 := Finset.sum_congr rfl fun u _ ↦ by
              rw [G.card_neighborFinset_eq_degree, hreg.degree_eq u]
        _ = 3 * Ufin.card := by simp [mul_comm]
        _ = 3 * U.ncard := by rw [Set.ncard_eq_toFinset_card' U]
    exact hinjA.trans_eq htargetA
  have hcaseB_ub : caseB.card ≤ 4 := by
    let pairEdge (e : Sym2 V) : V ↪ Sym2 V × V :=
      ⟨fun v ↦ (e, v), fun _ _ h ↦ congrArg Prod.snd h⟩
    let targetB : Finset (Sym2 V × V) :=
      forbidden.biUnion fun e ↦ e.toFinset.map (pairEdge e)
    have hinjB : caseB.card ≤ targetB.card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (s(x.2.1, x.2.2), x.2.1)) ?_ ?_
      · intro x hx
        have hforb : s(x.2.1, x.2.2) ∈ forbidden := (Finset.mem_filter.mp hx).2
        refine Finset.mem_biUnion.mpr ⟨s(x.2.1, x.2.2), hforb, ?_⟩
        exact Finset.mem_map.mpr
          ⟨x.2.1, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _), rfl⟩
      · intro x hx y hy hxy
        have hsym : s(x.2.1, x.2.2) = s(y.2.1, y.2.2) := congrArg Prod.fst hxy
        have h21 : x.2.1 = y.2.1 := congrArg Prod.snd hxy
        have hxC := (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmem_dart x (Finset.mem_filter.mp hx).1)).1).1
        have hyC := (Finset.mem_product.mp
          (Finset.mem_filter.mp (hmem_dart y (Finset.mem_filter.mp hy).1)).1).1
        have hadj_x : G.Adj x.2.1 x.2.2 :=
          (Finset.mem_filter.mp (hmem_dart x (Finset.mem_filter.mp hx).1)).2
        have h22 : x.2.2 = y.2.2 := by
          rw [h21] at hsym hadj_x
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact absurd h.symm (G.ne_of_adj hadj_x)
        have hc_eq : x.1 = y.1 := by
          by_contra hne
          have hdisj := hcomp_disj (Subtype.coe_ne_coe.mpr hne)
          exact Finset.disjoint_left.mp hdisj hxC (h21 ▸ hyC)
        cases x; cases y; simp only at hc_eq h21 h22
        subst hc_eq
        congr 1
        exact Prod.ext h21 h22
    have htargetB : targetB.card ≤ 4 := by
      have hcard_bi : targetB.card = ∑ e ∈ forbidden, e.toFinset.card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun e _ ↦ Finset.card_map _
        · intro e₁ _ e₂ _ hne
          refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_
          obtain ⟨_, _, h1⟩ := Finset.mem_map.mp h₁
          obtain ⟨_, _, h2⟩ := Finset.mem_map.mp h₂
          exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      have hle_each : ∀ e ∈ forbidden, e.toFinset.card ≤ 2 := fun e _ ↦ by
        induction e using Sym2.ind with | _ a b =>
        by_cases hab : a = b
        · subst hab; simp [Sym2.toFinset_mk_eq]
        · simp [Sym2.toFinset_mk_eq, Finset.card_pair hab]
      have hforb_card : forbidden.card ≤ 2 := Finset.card_le_two
      calc
        targetB.card = ∑ e ∈ forbidden, e.toFinset.card := hcard_bi
        _ ≤ ∑ _e ∈ forbidden, 2 := Finset.sum_le_sum hle_each
        _ = forbidden.card * 2 := by simp
        _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hforb_card
        _ = 4 := rfl
    exact hinjB.trans htargetB
  omega

/-- **Schönberger's theorem (1934)**: deleting any two unordered vertex pairs `e₁, e₂ : Sym2 V`
from a finite bridgeless `3`-regular simple graph leaves a graph admitting a perfect matching. -/
theorem IsRegularOfDegree.exists_isPerfectMatching_deleteEdges_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (e₁ e₂ : Sym2 V) :
    ∃ M : (G.deleteEdges {e₁, e₂}).Subgraph, M.IsPerfectMatching := by
  classical
  exact tutte.mpr (not_isTutteViolator_deleteEdges_two hreg hbr e₁ e₂)

/-- **Schönberger's theorem (1934), avoiding-edges form**: every finite bridgeless `3`-regular
simple graph admits a perfect matching `M : G.Subgraph` whose edge set avoids any two prescribed
vertex pairs `e₁, e₂ : Sym2 V`. -/
theorem IsRegularOfDegree.exists_isPerfectMatching_avoiding_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (e₁ e₂ : Sym2 V) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∉ M.edgeSet ∧ e₂ ∉ M.edgeSet := by
  obtain ⟨M', hM'⟩ := hreg.exists_isPerfectMatching_deleteEdges_two hbr e₁ e₂
  let M : G.Subgraph := M'.map (Hom.ofLE (G.deleteEdges_le {e₁, e₂}))
  refine ⟨M, ?_, ?_, ?_⟩
  · rw [Subgraph.isPerfectMatching_iff] at hM' ⊢
    intro v
    obtain ⟨w, hw, huniq⟩ := hM' v
    refine ⟨w, ⟨v, w, hw, rfl, rfl⟩, ?_⟩
    rintro y ⟨u, z, huz, hu, rfl⟩
    cases hu
    exact huniq z huz
  · intro he₁
    rw [Subgraph.edgeSet_map] at he₁
    obtain ⟨e', he', heq⟩ := he₁
    have he'_sub := M'.edgeSet_subset he'
    rw [edgeSet_deleteEdges] at he'_sub
    have hmap : Sym2.map (Hom.ofLE (G.deleteEdges_le {e₁, e₂})) e' = e' := by
      induction e' using Sym2.ind
      rfl
    rw [hmap] at heq
    subst heq
    exact he'_sub.2 (Set.mem_insert e' {e₂})
  · intro he₂
    rw [Subgraph.edgeSet_map] at he₂
    obtain ⟨e', he', heq⟩ := he₂
    have he'_sub := M'.edgeSet_subset he'
    rw [edgeSet_deleteEdges] at he'_sub
    have hmap : Sym2.map (Hom.ofLE (G.deleteEdges_le {e₁, e₂})) e' = e' := by
      induction e' using Sym2.ind
      rfl
    rw [hmap] at heq
    subst heq
    exact he'_sub.2 (Set.mem_insert_of_mem e₁ (Set.mem_singleton e'))

/-- **Schönberger's theorem (1934)** (`Set.ncard` neighbor formulation): deleting any two
unordered vertex pairs `e₁, e₂ : Sym2 V` from a finite bridgeless simple graph in which every
vertex has `Set.ncard` neighbor count `3` leaves a graph admitting a perfect matching. -/
theorem exists_isPerfectMatching_deleteEdges_two_of_ncard [Finite V] {G : SimpleGraph V}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 3) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (e₁ e₂ : Sym2 V) :
    ∃ M : (G.deleteEdges {e₁, e₂}).Subgraph, M.IsPerfectMatching := by
  classical
  have := Fintype.ofFinite V
  have hreg' : G.IsRegularOfDegree 3 := fun v ↦ by rw [← G.ncard_neighborSet]; exact hreg v
  exact hreg'.exists_isPerfectMatching_deleteEdges_two hbr e₁ e₂

/-- **Schönberger's theorem (1934), avoiding-edges `Set.ncard` form**: every finite bridgeless
simple graph in which every vertex has `Set.ncard` neighbor count `3` admits a perfect matching
`M : G.Subgraph` whose edge set avoids any two prescribed vertex pairs `e₁, e₂ : Sym2 V`. -/
theorem exists_isPerfectMatching_avoiding_two_of_ncard [Finite V] {G : SimpleGraph V}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 3) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (e₁ e₂ : Sym2 V) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e₁ ∉ M.edgeSet ∧ e₂ ∉ M.edgeSet := by
  classical
  have := Fintype.ofFinite V
  have hreg' : G.IsRegularOfDegree 3 := fun v ↦ by rw [← G.ncard_neighborSet]; exact hreg v
  exact hreg'.exists_isPerfectMatching_avoiding_two hbr e₁ e₂

/-- Single-edge avoidance corollary: every finite bridgeless `3`-regular simple graph admits a
perfect matching avoiding any prescribed pair `e : Sym2 V`. -/
theorem IsRegularOfDegree.exists_isPerfectMatching_avoiding_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (e : Sym2 V) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ e ∉ M.edgeSet := by
  obtain ⟨M, hM, he, _⟩ := hreg.exists_isPerfectMatching_avoiding_two hbr e e
  exact ⟨M, hM, he⟩

/-- **Petersen's theorem (1891)**: every finite bridgeless `3`-regular simple graph admits a perfect
matching. -/
theorem IsRegularOfDegree.exists_isPerfectMatching_of_bridgeless [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  cases isEmpty_or_nonempty V with
  | inl =>
    refine ⟨⊥, Subgraph.isPerfectMatching_iff.mpr fun v ↦ isEmptyElim v⟩
  | inr =>
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨M, hM, _⟩ := hreg.exists_isPerfectMatching_avoiding_two hbr s(v₀, v₀) s(v₀, v₀)
    exact ⟨M, hM⟩

/-- **Petersen's theorem (1891)** (`Set.ncard` neighbor formulation): every finite bridgeless
simple graph in which every vertex has `Set.ncard` neighbor count `3` admits a perfect matching. -/
theorem exists_isPerfectMatching_of_bridgeless_of_ncard [Finite V] {G : SimpleGraph V}
    (hreg : ∀ v : V, (G.neighborSet v).ncard = 3) (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have := Fintype.ofFinite V
  have hreg' : G.IsRegularOfDegree 3 := fun v ↦ by rw [← G.ncard_neighborSet]; exact hreg v
  exact hreg'.exists_isPerfectMatching_of_bridgeless hbr

end SchonbergerAndPetersen

section Witnesses

/-- Positive witness: `K₄` on `Fin 4` is `3`-regular and bridgeless, and admits a perfect
matching avoiding any two prescribed pairs `e₁, e₂`. -/
theorem exists_isPerfectMatching_avoiding_two_top_fin_four (e₁ e₂ : Sym2 (Fin 4)) :
    ∃ M : (⊤ : SimpleGraph (Fin 4)).Subgraph,
      M.IsPerfectMatching ∧ e₁ ∉ M.edgeSet ∧ e₂ ∉ M.edgeSet := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using (IsRegularOfDegree.top (V := Fin 4))
  exact hreg.exists_isPerfectMatching_avoiding_two not_isBridge_top_fin_four e₁ e₂

/-- Sharpness of two avoided edges in Schönberger's theorem: deleting the three edges incident to
vertex `0` in the bridgeless cubic graph `K₄` leaves no perfect matching. -/
theorem not_exists_isPerfectMatching_deleteEdges_three_top_fin_four :
    ¬ ∃ M : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1), s(0, 2), s(0, 3)}).Subgraph,
      M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  obtain ⟨w, hw, -⟩ := (Subgraph.isPerfectMatching_iff.mp hM) 0
  have hadj := M.adj_sub hw
  rw [deleteEdges_adj] at hadj
  fin_cases w
  · exact hadj.1 rfl
  · exact hadj.2 (Set.mem_insert s(0, 1) _)
  · exact hadj.2 (Set.mem_insert_of_mem _ (Set.mem_insert s(0, 2) _))
  · exact hadj.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

end Witnesses

end SimpleGraph
