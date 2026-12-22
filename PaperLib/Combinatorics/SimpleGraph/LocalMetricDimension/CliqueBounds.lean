module

public import PaperLib.Combinatorics.SimpleGraph.LocalMetricDimension.Lemmas

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Clique-Number Upper Bounds on Local Adjacency Metric Dimension

This module establishes upper bounds on the local adjacency metric dimension `G.localAdjMetricDim`
and local metric dimension `G.localMetricDim` of finite connected simple graphs with small clique
number, together with concrete sharpness and connectedness-necessity witnesses:

1. **Triangle-free graphs (`ω(G) ≤ 2`)**:
   `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_three` and
   `SimpleGraph.localMetricDim_le_half_card_of_cliqueFree_three`, proved via a two-coloring of a
   spanning tree of `G`.
2. **`K₄`-free graphs (`ω(G) ≤ 3`)**:
   `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_four`,
   `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueNum_eq_three`, and
   `SimpleGraph.localMetricDim_le_half_card_of_cliqueNum_eq_three`, showing that every finite
   connected `K₄`-free graph on `n ≥ 4` vertices satisfies `dim_{A,l}(G) ≤ ⌊n / 2⌋`.
3. **Sharpness and connectedness witnesses**: concrete verification on `K₃`, `K₄⁻¹`, and the
   disconnected graph `K₃ ⊔ K₂` demonstrating necessity of connectedness and order bounds.

## Main declarations

* `SimpleGraph.exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_three`,
  `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_three`,
  `SimpleGraph.localMetricDim_le_half_card_of_cliqueFree_three`.
* `SimpleGraph.exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_four`,
  `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueFree_four`,
  `SimpleGraph.localAdjMetricDim_le_half_card_of_cliqueNum_eq_three`,
  `SimpleGraph.localMetricDim_le_half_card_of_cliqueNum_eq_three`.
* `SimpleGraph.localAdjMetricDim_completeGraph_three`,
  `SimpleGraph.cliqueNum_completeGraph_erase_edge_four`,
  `SimpleGraph.localAdjMetricDim_completeGraph_erase_edge_four`,
  `SimpleGraph.cliqueNum_triangleDisjointUnionEdge`,
  `SimpleGraph.localAdjMetricDim_triangleDisjointUnionEdge`.

## References

* Ali Ghalavand, Sandi Klavžar, Xueliang Li, *Intertwining local (adjacency) metric dimension
  with the clique number of a graph*, arXiv:2507.13777 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CliqueBounds

/-! ### Triangle-free upper bound -/

/-- Every finite connected triangle-free graph `G` admits a local adjacency resolving set `S`
with `2 * S.card ≤ Fintype.card V`. -/
theorem exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 3) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  by_cases hcard : Fintype.card V ≤ 1
  · refine ⟨∅, fun u v _ _ huv ↦ ?_, by simp⟩
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact (huv.ne (Subsingleton.elim u v)).elim
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨T, hTG, hT⟩ := hconn.exists_isTree_le
    let col := hT.coloringTwo
    let S₀ : Finset V := Finset.univ.filter fun v ↦ col v = 0
    let S₁ : Finset V := Finset.univ.filter fun v ↦ col v = 1
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun v _ h0 h1 ↦ by simp_all
    have hunion : S₀ ∪ S₁ = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₀, S₁]
      omega
    have hsum : S₀.card + S₁.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hgen : ∀ k : Fin 2, G.IsLocalAdjMetricGenerator
        ((Finset.univ.filter fun v ↦ col v = k : Finset V) : Set V) := by
      intro k u v hu hv huv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      obtain ⟨w0, hw0⟩ := exists_ne u
      obtain ⟨p⟩ := hT.connected u w0
      obtain ⟨w, huw⟩ : ∃ w, T.Adj u w := by
        cases p with
        | nil => exact (hw0 rfl).elim
        | cons h _ => exact ⟨_, h⟩
      have hcw : col w = k := by
        have hne : col u ≠ col w := col.valid huw
        omega
      refine ⟨w, by simp [hcw], iff_of_true (hTG huw.symm) fun hwv ↦ ?_⟩
      have htri : G.IsNClique 3 ({u, v, w} : Finset V) := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact huv
          · exact hTG huw
          · exact huv.symm
          · exact (hxy rfl).elim
          · exact hwv.symm
          · exact (hTG huw).symm
          · exact hwv
          · exact (hxy rfl).elim
        · have huw_ne : u ≠ w := (hTG huw).ne
          have hvw_ne : v ≠ w := hwv.ne'
          rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw_ne]),
            Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
      exact hcf _ htri
    by_cases hle : S₀.card ≤ S₁.card
    · exact ⟨S₀, hgen 0, by omega⟩
    · exact ⟨S₁, hgen 1, by omega⟩

/-- On any finite connected triangle-free graph `G`, `G.localAdjMetricDim ≤ Fintype.card V / 2`. -/
theorem localAdjMetricDim_le_half_card_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 3) :
    G.localAdjMetricDim ≤ Fintype.card V / 2 := by
  obtain ⟨S, hS, hcard⟩ :=
    exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_three G hconn hcf
  exact (localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS).trans
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))

/-- On any finite connected triangle-free graph `G`, `G.localMetricDim ≤ Fintype.card V / 2`. -/
theorem localMetricDim_le_half_card_of_cliqueFree_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 3) :
    G.localMetricDim ≤ Fintype.card V / 2 :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (localAdjMetricDim_le_half_card_of_cliqueFree_three G hconn hcf)

/-! ### `K₄`-free induction cases -/

private lemma eq_triple_of_card_eq_three {V : Type*} [DecidableEq V] {s : Finset V}
    (hs : s.card = 3) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : s = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton, hs]

private noncomputable def badTriples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d : V) : Finset (Finset V) := by
  classical
  exact (Finset.univ : Finset V).powerset.filter fun T ↦
    IsTriComp G {a, b, c, d} T ∧ ∀ x ∈ T, ¬ G.Adj a x ∧ ¬ G.Adj b x

private lemma mem_badTriples {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c d : V) (T : Finset V) :
    T ∈ badTriples G a b c d ↔
      IsTriComp G {a, b, c, d} T ∧ ∀ x ∈ T, ¬ G.Adj a x ∧ ¬ G.Adj b x := by
  classical
  rw [badTriples, Finset.mem_filter, Finset.mem_powerset]
  exact and_iff_right (Finset.subset_univ T)

private def IsDiamondQuad {V : Type*} (G : SimpleGraph V) (q : V × V × V × V) : Prop :=
  let (a, b, c, d) := q
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ ¬ G.Adj c d

private lemma exists_localAdjGen_k4Sub1.{u} {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 4)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
      ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W)
    (hdiam : ∃ q : V × V × V × V, IsDiamondQuad G q) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  let Q : Finset (V × V × V × V) := Finset.univ.filter (IsDiamondQuad G)
  have hQ : Q.Nonempty := by
    obtain ⟨q, hq⟩ := hdiam
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  obtain ⟨⟨a, b, c, d⟩, hmemQ, hmin⟩ :=
    Finset.exists_min_image Q (fun q ↦ (badTriples G q.1 q.2.1 q.2.2.1 q.2.2.2).card) hQ
  have hq : IsDiamondQuad G (a, b, c, d) := (Finset.mem_filter.mp hmemQ).2
  rcases hq with
    ⟨hab, hac, had, hbc, hbd, hcd, hab_adj, hac_adj, had_adj, hbc_adj, hbd_adj, hcd_not⟩
  by_cases hbad : badTriples G a b c d = ∅
  · let U : Finset V := {a, b, c, d}
    let SU : Finset V := {a, b}
    have hUcard : U.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
    have hSUcard : SU.card = 2 := Finset.card_pair hab
    obtain ⟨S, _, hgen, hle⟩ := component_gluing G hcf ih U SU ⟨a, Finset.mem_insert_self a _⟩
      (fun u huU huSU v hvU hvSU huv ↦ by
        have hu' : u = c ∨ u = d := by
          simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at huU huSU
          tauto
        have hv' : v = c ∨ v = d := by
          simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at hvU hvSU
          tauto
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact (huv.ne rfl).elim
        · exact (hcd_not huv).elim
        · exact (hcd_not huv.symm).elim
        · exact (huv.ne rfl).elim)
      (fun u huU huSU v hvU huv ↦ by
        have hu' : u = c ∨ u = d := by
          simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at huU huSU
          tauto
        rcases hu' with rfl | rfl
        · have hnot := not_adj_three_of_cliqueFree_four hcf hab_adj hac_adj hbc_adj v
          by_cases hav : G.Adj a v
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
              iff_of_true hbc_adj fun hbv ↦ hnot ⟨hav.symm, hbv.symm, huv.symm⟩⟩
          · exact ⟨a, Finset.mem_insert_self a _, iff_of_true hac_adj hav⟩
        · have hnot := not_adj_three_of_cliqueFree_four hcf hab_adj had_adj hbd_adj v
          by_cases hav : G.Adj a v
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
              iff_of_true hbd_adj fun hbv ↦ hnot ⟨hav.symm, hbv.symm, huv.symm⟩⟩
          · exact ⟨a, Finset.mem_insert_self a _, iff_of_true had_adj hav⟩)
      (fun c' hc' hcl' ↦ by
        obtain ⟨hT, hiff⟩ := isTriComp_of_component G U c' hc' hcl'
        have hnot_mem : Finset.univ.image (fun z : c' ↦ z.val.val) ∉ badTriples G a b c d := by
          rw [hbad]
          exact Finset.notMem_empty _
        rw [mem_badTriples] at hnot_mem
        push Not at hnot_mem
        obtain ⟨x, hxT, hax⟩ := hnot_mem hT
        by_cases hax' : G.Adj a x
        · exact (hiff SU).mp ⟨a, Finset.mem_insert_self a _, x, hxT, hax'⟩
        · exact (hiff SU).mp ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
            x, hxT, hax hax'⟩)
      (by omega)
    exact ⟨S, hgen, hle⟩
  · obtain ⟨T₀, hT₀_mem⟩ := Finset.ne_empty_iff_nonempty.mp hbad
    obtain ⟨hT₀, hno_ab⟩ := (mem_badTriples G a b c d T₀).mp hT₀_mem
    have case2_for : ∀ (u w : V), u ≠ w → G.Adj a u → G.Adj a w → G.Adj b u → G.Adj b w →
        ¬ G.Adj u w → ({a, b, u, w} : Finset V) = {a, b, c, d} →
        (∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ x₁ ∈ T₀ ∧ x₂ ∈ T₀ ∧ G.Adj u x₁ ∧ G.Adj u x₂) →
        ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
      intro u w huw hau haw hbu hbw huw_not hset_eq ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hux₁, hux₂⟩
      have hT₀uw : IsTriComp G {a, b, u, w} T₀ := hset_eq ▸ hT₀
      have hlt2 : ({x₁, x₂} : Finset V).card < T₀.card := by
        rw [Finset.card_pair hx₁₂, hT₀.card_eq]
        omega
      obtain ⟨x₃, hx₃T₀, hx₃_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      have hx₁₃ : x₁ ≠ x₃ := fun h ↦ hx₃_not (by simp [h])
      have hx₂₃ : x₂ ≠ x₃ := fun h ↦ hx₃_not (by simp [h])
      have hT₀_eq : T₀ = {x₁, x₂, x₃} :=
        eq_triple_of_card_eq_three hT₀.card_eq hx₁₂ hx₁₃ hx₂₃ hx₁T₀ hx₂T₀ hx₃T₀
      have hx₁₂_adj : G.Adj x₁ x₂ := hT₀.isClique hx₁T₀ hx₂T₀ hx₁₂
      have hx₁₃_adj : G.Adj x₁ x₃ := hT₀.isClique hx₁T₀ hx₃T₀ hx₁₃
      have hx₂₃_adj : G.Adj x₂ x₃ := hT₀.isClique hx₂T₀ hx₃T₀ hx₂₃
      have hux₃ : ¬ G.Adj u x₃ :=
        fun h ↦ not_adj_three_of_cliqueFree_four hcf hx₁₂_adj hx₁₃_adj hx₂₃_adj u ⟨hux₁, hux₂, h⟩
      have ha_not_T₀ : a ∉ T₀ := fun h ↦ hT₀uw.disjoint a h (by simp)
      have hb_not_T₀ : b ∉ T₀ := fun h ↦ hT₀uw.disjoint b h (by simp)
      have hw_not_T₀ : w ∉ T₀ := fun h ↦ hT₀uw.disjoint w h (by simp)
      by_cases hsub2a : (∀ y ∈ ({a, b, w} : Finset V),
          ∀ z ∉ ({a, b, u, w} ∪ T₀ : Finset V), ¬ G.Adj y z) ∧ ¬ G.Adj w x₁ ∧ ¬ G.Adj w x₂
      · rcases hsub2a with ⟨hno_edge, _, hwx₂⟩
        let U₂ : Finset V := {a, b, u, w} ∪ T₀
        let SU₂ : Finset V := {a, u, x₁}
        have hdisj_UT : Disjoint ({a, b, u, w} : Finset V) T₀ := by
          rw [Finset.disjoint_left]
          intro z hzU hzT
          exact hT₀uw.disjoint z hzT hzU
        have hU₂card : U₂.card = 7 := by
          rw [Finset.card_union_of_disjoint hdisj_UT, hT₀.card_eq,
            Finset.card_insert_of_notMem (by simp [hab, hau.ne, haw.ne]),
            Finset.card_insert_of_notMem (by simp [hbu.ne, hbw.ne]),
            Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]
        have hax₁_ne : a ≠ x₁ := fun h ↦ ha_not_T₀ (h ▸ hx₁T₀)
        have hux₁_ne : u ≠ x₁ := hux₁.ne
        have hSU₂card : SU₂.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hau.ne, hax₁_ne]),
            Finset.card_insert_of_notMem (by simp [hux₁_ne]), Finset.card_singleton]
        have hmem_rem : ∀ p ∈ U₂, p ∉ SU₂ → p = b ∨ p = w ∨ p = x₂ ∨ p = x₃ := by
          intro p hpU hpSU
          rw [Finset.mem_union, hT₀_eq] at hpU
          simp only [SU₂, Finset.mem_insert, Finset.mem_singleton] at hpU hpSU
          tauto
        obtain ⟨S, _, hgen, hle⟩ := component_gluing G hcf ih U₂ SU₂
          ⟨a, Finset.mem_union_left _ (Finset.mem_insert_self a _)⟩
          (fun p hpU hpSU q hqU hqSU hpq ↦ by
            have hp' := hmem_rem p hpU hpSU
            have hq' := hmem_rem q hqU hqSU
            rcases hp' with hp | hp | hp | hp <;> rcases hq' with hq | hq | hq | hq <;>
              rw [hp, hq] at hpq ⊢
            · exact (hpq.ne rfl).elim
            · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u _),
                iff_of_true hbu.symm huw_not⟩
            · exact ((hno_ab x₂ hx₂T₀).2 hpq).elim
            · exact ((hno_ab x₃ hx₃T₀).2 hpq).elim
            · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u _),
                iff_of_false huw_not (not_not.mpr hbu.symm)⟩
            · exact (hpq.ne rfl).elim
            · exact (hwx₂ hpq).elim
            · exact ⟨a, Finset.mem_insert_self a _,
                iff_of_true haw (hno_ab x₃ hx₃T₀).1⟩
            · exact ((hno_ab x₂ hx₂T₀).2 hpq.symm).elim
            · exact (hwx₂ hpq.symm).elim
            · exact (hpq.ne rfl).elim
            · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u _),
                iff_of_true hux₂ hux₃⟩
            · exact ((hno_ab x₃ hx₃T₀).2 hpq.symm).elim
            · exact ⟨a, Finset.mem_insert_self a _,
                iff_of_false (hno_ab x₃ hx₃T₀).1 (not_not.mpr haw)⟩
            · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u _),
                iff_of_false hux₃ (not_not.mpr hux₂)⟩
            · exact (hpq.ne rfl).elim)
          (fun p hpU hpSU z hzU hpz ↦ by
            rcases hmem_rem p hpU hpSU with hp | hp | hp | hp
            · rw [hp] at hpz; exact (hno_edge b (by simp) z hzU hpz).elim
            · rw [hp] at hpz; exact (hno_edge w (by simp) z hzU hpz).elim
            · rw [hp] at hpz
              exact (hzU (Finset.mem_union_right _
                (hT₀uw.closed x₂ hx₂T₀ z (fun h ↦ hzU (Finset.mem_union_left _ h)) hpz))).elim
            · rw [hp] at hpz
              exact (hzU (Finset.mem_union_right _
                (hT₀uw.closed x₃ hx₃T₀ z (fun h ↦ hzU (Finset.mem_union_left _ h)) hpz))).elim)
          (fun c' hc' hcl' ↦ by
            obtain ⟨hT', hiff⟩ := isTriComp_of_component G U₂ c' hc' hcl'
            let T' := Finset.univ.image (fun z : c' ↦ z.val.val)
            have hT'pos : 0 < T'.card := by
              have h3 : T'.card = 3 := hT'.card_eq
              omega
            obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hT'pos
            have huT' : u ∉ T' := fun h ↦ hT'.disjoint u h (by simp [U₂])
            obtain ⟨y, hyT', z, hzT', hyz⟩ :=
              exists_adj_of_connected_of_nonempty G hconn ⟨y₀, hy₀⟩ huT'
            have hzU₂ : z ∈ U₂ := by
              by_contra hzU₂'
              exact hzT' (hT'.closed y hyT' z hzU₂' hyz)
            have hyU₂ : y ∉ U₂ := hT'.disjoint y hyT'
            rcases Finset.mem_union.mp hzU₂ with hz_abuw | hzT₀
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hz_abuw
              rcases hz_abuw with hza | hzb | hzu | hzw
              · rw [hza] at hyz; exact (hno_edge a (by simp) y hyU₂ hyz.symm).elim
              · rw [hzb] at hyz; exact (hno_edge b (by simp) y hyU₂ hyz.symm).elim
              · rw [hzu] at hyz
                exact (hiff SU₂).mp
                  ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_self u _), y, hyT', hyz.symm⟩
              · rw [hzw] at hyz; exact (hno_edge w (by simp) y hyU₂ hyz.symm).elim
            · exact (hyU₂ (Finset.mem_union_right _ (hT₀uw.closed z hzT₀ y
                (fun h ↦ hyU₂ (Finset.mem_union_left _ h)) hyz.symm))).elim)
          (by omega)
        exact ⟨S, hgen, hle⟩
      · have hux₁_ne : u ≠ x₁ := hux₁.ne
        have hux₂_ne : u ≠ x₂ := hux₂.ne
        have hux₃_ne : u ≠ x₃ := fun h ↦ hT₀uw.disjoint x₃ hx₃T₀ (by simp [h])
        have ha_not_U' : a ∉ ({x₁, x₂, u, x₃} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ ha_not_T₀ (h ▸ hx₁T₀), fun h ↦ ha_not_T₀ (h ▸ hx₂T₀),
            hau.ne, fun h ↦ ha_not_T₀ (h ▸ hx₃T₀)⟩
        have hb_not_U' : b ∉ ({x₁, x₂, u, x₃} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hb_not_T₀ (h ▸ hx₁T₀), fun h ↦ hb_not_T₀ (h ▸ hx₂T₀),
            hbu.ne, fun h ↦ hb_not_T₀ (h ▸ hx₃T₀)⟩
        have hw_not_U' : w ∉ ({x₁, x₂, u, x₃} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ hw_not_T₀ (h ▸ hx₁T₀), fun h ↦ hw_not_T₀ (h ▸ hx₂T₀),
            huw.symm, fun h ↦ hw_not_T₀ (h ▸ hx₃T₀)⟩
        have hmemQ' : (x₁, x₂, u, x₃) ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hx₁₂, hux₁_ne.symm, hx₁₃, hux₂_ne.symm, hx₂₃, hux₃_ne,
            hx₁₂_adj, hux₁.symm, hx₁₃_adj, hux₂.symm, hx₂₃_adj, hux₃⟩⟩
        have hsub_bad : badTriples G x₁ x₂ u x₃ ⊆ badTriples G a b c d := by
          intro T' hT'mem
          obtain ⟨hT', hno_x12⟩ := (mem_badTriples G x₁ x₂ u x₃ T').mp hT'mem
          have haT' : a ∉ T' := by
            intro ha_mem
            have hbT' : b ∈ T' := hT'.closed a ha_mem b hb_not_U' hab_adj
            have hwT' : w ∈ T' := hT'.closed a ha_mem w hw_not_U' haw
            have hT'_eq : T' = {a, b, w} :=
              eq_triple_of_card_eq_three hT'.card_eq hab haw.ne hbw.ne ha_mem hbT' hwT'
            apply hsub2a
            refine ⟨fun y hy z hz hyz ↦ ?_,
              fun h ↦ (hno_x12 w hwT').1 h.symm, fun h ↦ (hno_x12 w hwT').2 h.symm⟩
            have hz_not' : z ∉ ({x₁, x₂, u, x₃} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h ↦ hz (Finset.mem_union_right _ (h ▸ hx₁T₀)),
                fun h ↦ hz (Finset.mem_union_right _ (h ▸ hx₂T₀)),
                fun h ↦ hz (Finset.mem_union_left _ (by simp [h])),
                fun h ↦ hz (Finset.mem_union_right _ (h ▸ hx₃T₀))⟩
            have hyT' : y ∈ T' := by rw [hT'_eq]; exact hy
            have hzT' : z ∈ T' := hT'.closed y hyT' z hz_not' hyz
            rw [hT'_eq] at hzT'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzT'
            rcases hzT' with hza | hzb | hzw
            · exact hz (Finset.mem_union_left _ (by simp [hza]))
            · exact hz (Finset.mem_union_left _ (by simp [hzb]))
            · exact hz (Finset.mem_union_left _ (by simp [hzw]))
          have hbT' : b ∉ T' := fun hb_mem ↦
            haT' (hT'.closed b hb_mem a ha_not_U' hab_adj.symm)
          have hwT' : w ∉ T' := fun hw_mem ↦
            haT' (hT'.closed w hw_mem a ha_not_U' haw.symm)
          have hT'_uw : IsTriComp G {a, b, u, w} T' := by
            refine ⟨hT'.card_eq, fun x hxT' hx_mem ↦ ?_, hT'.isClique,
              fun x hxT' y hy_not hxy ↦ ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
              rcases hx_mem with rfl | rfl | rfl | rfl
              · exact haT' hxT'
              · exact hbT' hxT'
              · exact hT'.disjoint x hxT' (by simp)
              · exact hwT' hxT'
            · have hy_not' : y ∉ ({x₁, x₂, u, x₃} : Finset V) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                refine ⟨fun h ↦ (hno_x12 x hxT').1 (h ▸ hxy.symm),
                  fun h ↦ (hno_x12 x hxT').2 (h ▸ hxy.symm),
                  fun h ↦ hy_not (by simp [h]), fun h ↦ ?_⟩
                have hx_not_uw : x ∉ ({a, b, u, w} : Finset V) := by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                  exact ⟨fun h' ↦ haT' (h' ▸ hxT'), fun h' ↦ hbT' (h' ▸ hxT'),
                    fun h' ↦ hT'.disjoint x hxT' (by simp [h']), fun h' ↦ hwT' (h' ▸ hxT')⟩
                have hxT₀ : x ∈ T₀ := hT₀uw.closed x₃ hx₃T₀ x hx_not_uw (h ▸ hxy.symm)
                rw [hT₀_eq] at hxT₀
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT₀
                rcases hxT₀ with h1 | h2 | h3
                · exact hT'.disjoint x hxT' (by simp [h1])
                · exact hT'.disjoint x hxT' (by simp [h2])
                · exact hT'.disjoint x hxT' (by simp [h3])
              exact hT'.closed x hxT' y hy_not' hxy
          refine (mem_badTriples G a b c d T').mpr ⟨hset_eq ▸ hT'_uw, fun x hxT' ↦ ⟨?_, ?_⟩⟩
          · exact fun hax ↦ haT' (hT'.closed x hxT' a ha_not_U' hax.symm)
          · exact fun hbx ↦ hbT' (hT'.closed x hxT' b hb_not_U' hbx.symm)
        have hssub : badTriples G x₁ x₂ u x₃ ⊂ badTriples G a b c d := by
          refine Finset.ssubset_iff_of_subset hsub_bad |>.mpr ⟨T₀, hT₀_mem, fun hmem ↦ ?_⟩
          obtain ⟨hT₀', _⟩ := (mem_badTriples G x₁ x₂ u x₃ T₀).mp hmem
          exact hT₀'.disjoint x₁ hx₁T₀ (by simp)
        have hlt_card := Finset.card_lt_card hssub
        have hle_min := hmin (x₁, x₂, u, x₃) hmemQ'
        dsimp only at hle_min
        omega
    by_cases hc_le1 : ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj c x ∧ G.Adj c y
    · obtain ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hcx₁, hcx₂⟩ := hc_le1
      exact case2_for c d hcd hac_adj had_adj hbc_adj hbd_adj hcd_not rfl
        ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hcx₁, hcx₂⟩
    · by_cases hd_le1 : ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj d x ∧ G.Adj d y
      · obtain ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hdx₁, hdx₂⟩ := hd_le1
        have hset_dc : ({a, b, d, c} : Finset V) = {a, b, c, d} := by
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        exact case2_for d c hcd.symm had_adj hac_adj hbd_adj hbc_adj
          (fun h ↦ hcd_not h.symm) hset_dc ⟨x₁, x₂, hx₁₂, hx₁T₀, hx₂T₀, hdx₁, hdx₂⟩
      · exact exists_localAdjGen_of_diamond_badTri_case1 G hconn hcf ih hcd
          hab_adj hac_adj had_adj hT₀ hno_ab hc_le1 hd_le1

private lemma exists_localAdjGen_diamondFree.{u} {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcf : G.CliqueFree 4)
    (ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
      ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W)
    (h4 : 4 ≤ Fintype.card V) (htri : ¬ G.CliqueFree 3)
    (hdiam : ¬ ∃ q : V × V × V × V, IsDiamondQuad G q) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  have diam_free_tri : ∀ {p q r : V}, p ≠ q → p ≠ r → q ≠ r →
      G.Adj p q → G.Adj p r → G.Adj q r → ∀ w : V, w ≠ r → ¬ (G.Adj w p ∧ G.Adj w q) := by
    intro p q r hpq hpr hqr hpq_adj hpr_adj hqr_adj w hwr_ne ⟨hwp, hwq⟩
    have hwr : ¬ G.Adj w r := fun hwr ↦
      not_adj_three_of_cliqueFree_four hcf hpq_adj hpr_adj hqr_adj w ⟨hwp, hwq, hwr⟩
    exact hdiam ⟨(p, q, r, w), hpq, hpr, hwp.ne.symm, hqr, hwq.ne.symm, hwr_ne.symm,
      hpq_adj, hpr_adj, hwp.symm, hqr_adj, hwq.symm, fun h ↦ hwr h.symm⟩
  have tri_adj_le_one : ∀ {U T₀ : Finset V}, IsTriComp G U T₀ →
      ∀ z : V, z ∉ T₀ → ¬ ∃ x y : V, x ≠ y ∧ x ∈ T₀ ∧ y ∈ T₀ ∧ G.Adj z x ∧ G.Adj z y := by
    intro U T₀ hT₀ z hzT₀ ⟨x, y, hxy, hxT₀, hyT₀, hzx, hzy⟩
    obtain ⟨p₁, p₂, p₃, hp₁₂, hp₁₃, hp₂₃, hT₀_eq⟩ :=
      Finset.card_eq_three.mp hT₀.card_eq
    have hp₁T₀ : p₁ ∈ T₀ := hT₀_eq ▸ Finset.mem_insert_self p₁ _
    have hp₂T₀ : p₂ ∈ T₀ := hT₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self p₂ _)
    have hp₃T₀ : p₃ ∈ T₀ :=
      hT₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃))
    have hzp₁ : z ≠ p₁ := fun h ↦ hzT₀ (h ▸ hp₁T₀)
    have hzp₂ : z ≠ p₂ := fun h ↦ hzT₀ (h ▸ hp₂T₀)
    have hzp₃ : z ≠ p₃ := fun h ↦ hzT₀ (h ▸ hp₃T₀)
    have hx_mem : x = p₁ ∨ x = p₂ ∨ x = p₃ := by rw [hT₀_eq] at hxT₀; simpa using hxT₀
    have hy_mem : y = p₁ ∨ y = p₂ ∨ y = p₃ := by rw [hT₀_eq] at hyT₀; simpa using hyT₀
    rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl
    · exact hxy rfl
    · exact diam_free_tri hp₁₂ hp₁₃ hp₂₃ (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂)
        (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃) (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃) z hzp₃ ⟨hzx, hzy⟩
    · exact diam_free_tri hp₁₃ hp₁₂ hp₂₃.symm (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃)
        (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂) (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃).symm z hzp₂ ⟨hzx, hzy⟩
    · exact diam_free_tri hp₁₂ hp₁₃ hp₂₃ (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂)
        (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃) (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃) z hzp₃ ⟨hzy, hzx⟩
    · exact hxy rfl
    · exact diam_free_tri hp₂₃ hp₁₂.symm hp₁₃.symm (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃)
        (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂).symm (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃).symm z hzp₁ ⟨hzx, hzy⟩
    · exact diam_free_tri hp₁₃ hp₁₂ hp₂₃.symm (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃)
        (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂) (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃).symm z hzp₂ ⟨hzy, hzx⟩
    · exact diam_free_tri hp₂₃ hp₁₂.symm hp₁₃.symm (hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃)
        (hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂).symm (hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃).symm z hzp₁ ⟨hzy, hzx⟩
    · exact hxy rfl
  have solve_tri : ∀ {a b c d : V}, a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d → c ≠ d →
      G.Adj a b → G.Adj a c → G.Adj b c → G.Adj a d →
      ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
    intro a b c d hab hac hbc had hbd hcd hab_adj hac_adj hbc_adj had_adj
    have hbd_not : ¬ G.Adj b d := fun h ↦ diam_free_tri hab hac hbc hab_adj hac_adj hbc_adj d
      hcd.symm ⟨had_adj.symm, h.symm⟩
    have hcd_not : ¬ G.Adj c d := fun h ↦
      diam_free_tri hac hab hbc.symm hac_adj hab_adj hbc_adj.symm d hbd.symm
        ⟨had_adj.symm, h.symm⟩
    by_cases hv : ∃ v : V, v ∉ ({a, b, c, d} : Finset V) ∧ G.Adj a v ∧ G.Adj d v
    · obtain ⟨v, hvU, hav_adj, hdv_adj⟩ := hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvU
      rcases hvU with ⟨hav, hbv, hcv, hdv⟩
      have hav' : a ≠ v := fun h ↦ hav h.symm
      have hbv' : b ≠ v := fun h ↦ hbv h.symm
      have hcv' : c ≠ v := fun h ↦ hcv h.symm
      have hdv' : d ≠ v := fun h ↦ hdv h.symm
      have hbv_not : ¬ G.Adj b v := fun h ↦
        diam_free_tri hab hac hbc hab_adj hac_adj hbc_adj v hcv'.symm ⟨hav_adj.symm, h.symm⟩
      have hcv_not : ¬ G.Adj c v := fun h ↦
        diam_free_tri hac hab hbc.symm hac_adj hab_adj hbc_adj.symm v hbv'.symm
          ⟨hav_adj.symm, h.symm⟩
      let U : Finset V := {a, b, c, d, v}
      let SU : Finset V := {b, d}
      have hUcard : U.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hav']),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, hbv']),
          Finset.card_insert_of_notMem (by simp [hcd, hcv']),
          Finset.card_insert_of_notMem (by simp [hdv']), Finset.card_singleton]
      have hSUcard : SU.card = 2 := Finset.card_pair hbd
      have hmem_rem : ∀ p ∈ U, p ∉ SU → p = a ∨ p = c ∨ p = v := by
        intro p hpU hpSU
        simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at hpU hpSU
        tauto
      by_cases h_tri_ok : ∀ c' : (G.induce {v' : V | v' ∉ U}).ConnectedComponent,
          Nat.card c' = 3 → c'.toSimpleGraph.IsClique Set.univ →
          ∃ w ∈ SU, ∃ x : c', G.Adj w x.val.val
      · obtain ⟨S, _, hgen, hle⟩ := component_gluing G hcf ih U SU
          ⟨a, Finset.mem_insert_self a _⟩
          (fun p hpU hpSU q hqU hqSU hpq ↦ by
            rcases hmem_rem p hpU hpSU with hp | hp | hp <;>
              rcases hmem_rem q hqU hqSU with hq | hq | hq <;>
              rw [hp, hq] at hpq ⊢
            · exact (hpq.ne rfl).elim
            · exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_singleton_self d),
                iff_of_true had_adj.symm (fun h ↦ hcd_not h.symm)⟩
            · exact ⟨b, Finset.mem_insert_self b _, iff_of_true hab_adj.symm hbv_not⟩
            · exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_singleton_self d),
                iff_of_false (fun h ↦ hcd_not h.symm) (not_not.mpr had_adj.symm)⟩
            · exact (hpq.ne rfl).elim
            · exact (hcv_not hpq).elim
            · exact ⟨b, Finset.mem_insert_self b _,
                iff_of_false hbv_not (not_not.mpr hab_adj.symm)⟩
            · exact (hcv_not hpq.symm).elim
            · exact (hpq.ne rfl).elim)
          (fun p hpU hpSU w hwU hpw ↦ by
            rcases hmem_rem p hpU hpSU with hp | hp | hp <;> rw [hp] at hpw ⊢
            · exact ⟨b, Finset.mem_insert_self b _, iff_of_true hab_adj.symm fun hbw ↦
                diam_free_tri hab hac hbc hab_adj hac_adj hbc_adj w
                  (by rintro rfl; exact hwU (by simp [U])) ⟨hpw.symm, hbw.symm⟩⟩
            · exact ⟨b, Finset.mem_insert_self b _, iff_of_true hbc_adj fun hbw ↦
                diam_free_tri hbc hab.symm hac.symm hbc_adj hab_adj.symm hac_adj.symm w
                  (by rintro rfl; exact hwU (by simp [U])) ⟨hbw.symm, hpw.symm⟩⟩
            · exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_singleton_self d),
                iff_of_true hdv_adj fun hdw ↦
                  diam_free_tri hdv' had.symm hav'.symm hdv_adj had_adj.symm hav_adj.symm w
                    (by rintro rfl; exact hwU (by simp [U])) ⟨hdw.symm, hpw.symm⟩⟩)
          h_tri_ok (by omega)
        exact ⟨S, hgen, hle⟩
      · push Not at h_tri_ok
        obtain ⟨c', hc', hcl', hno_SU⟩ := h_tri_ok
        obtain ⟨hT₀, _⟩ := isTriComp_of_component G U c' hc' hcl'
        let T₀ := Finset.univ.image (fun z : c' ↦ z.val.val)
        have hno_SU' : ∀ w ∈ SU, ∀ x ∈ T₀, ¬ G.Adj w x := by
          intro w hw x hx hwx
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
          exact hno_SU w hw z hwx
        obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hT₀_eq⟩ :=
          Finset.card_eq_three.mp hT₀.card_eq
        have hx₁T₀ : x₁ ∈ T₀ := by change x₁ ∈ Finset.univ.image _; rw [hT₀_eq]; simp
        have hx₂T₀ : x₂ ∈ T₀ := by change x₂ ∈ Finset.univ.image _; rw [hT₀_eq]; simp
        have hx₃T₀ : x₃ ∈ T₀ := by change x₃ ∈ Finset.univ.image _; rw [hT₀_eq]; simp
        have ha_not : a ∉ T₀ := fun h ↦ hT₀.disjoint a h (by simp [U])
        obtain ⟨x, hxT₀, u, huT₀, hxu⟩ :=
          exists_adj_of_connected_of_nonempty G hconn ⟨x₁, hx₁T₀⟩ ha_not
        have huU : u ∈ U := by
          by_contra huU'
          exact huT₀ (hT₀.closed x hxT₀ u huU' hxu)
        have hu_rem : u = a ∨ u = c ∨ u = v :=
          hmem_rem u huU (fun huSU ↦ hno_SU' u huSU x hxT₀ hxu.symm)
        have run_u : ∀ (u₀ p₁ p₂ p₃ : V), u₀ ∈ U →
            (∀ y ∈ U, y ≠ u₀ → ¬ G.Adj u₀ y →
              ∃ y₁ y₂ y₃ : V, y ≠ y₁ ∧ y ≠ y₂ ∧ y ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
                y₁ ∈ U \ {u₀} ∧ y₂ ∈ U \ {u₀} ∧ y₃ ∈ U \ {u₀} ∧
                G.Adj y y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₁ y₃) →
            p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
            p₁ ∈ T₀ → p₂ ∈ T₀ → p₃ ∈ T₀ → G.Adj u₀ p₁ →
            ∃ S : Finset V,
              G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
          intro u₀ p₁ p₂ p₃ hu₀U h_jump hp₁₂ hp₁₃ hp₂₃ hp₁T₀ hp₂T₀ hp₃T₀ hu₀p₁
          have hp₁₂_adj : G.Adj p₁ p₂ := hT₀.isClique hp₁T₀ hp₂T₀ hp₁₂
          have hp₁₃_adj : G.Adj p₁ p₃ := hT₀.isClique hp₁T₀ hp₃T₀ hp₁₃
          have hp₂₃_adj : G.Adj p₂ p₃ := hT₀.isClique hp₂T₀ hp₃T₀ hp₂₃
          have hu₀p₁_ne : u₀ ≠ p₁ := hu₀p₁.ne
          have hu₀p₂_ne : u₀ ≠ p₂ := fun h ↦ hT₀.disjoint p₂ hp₂T₀ (h ▸ hu₀U)
          have hu₀p₃_ne : u₀ ≠ p₃ := fun h ↦ hT₀.disjoint p₃ hp₃T₀ (h ▸ hu₀U)
          have hu₀p₂ : ¬ G.Adj u₀ p₂ := fun h ↦
            diam_free_tri hp₁₂ hp₁₃ hp₂₃ hp₁₂_adj hp₁₃_adj hp₂₃_adj u₀ hu₀p₃_ne ⟨hu₀p₁, h⟩
          have hu₀p₃ : ¬ G.Adj u₀ p₃ := fun h ↦
            diam_free_tri hp₁₃ hp₁₂ hp₂₃.symm hp₁₃_adj hp₁₂_adj hp₂₃_adj.symm u₀ hu₀p₂_ne
              ⟨hu₀p₁, h⟩
          have hT₀_perm : T₀ = {p₁, p₂, p₃} :=
            eq_triple_of_card_eq_three hT₀.card_eq hp₁₂ hp₁₃ hp₂₃ hp₁T₀ hp₂T₀ hp₃T₀
          refine exists_localAdjGen_of_badTri_with_unique_nbr G hcf ih
            hp₁₂ hp₁₃ hp₂₃ hu₀p₁_ne hu₀p₂_ne hu₀p₃_ne hp₁₂_adj hp₂₃_adj hu₀p₁ hu₀p₃
            (fun w hwU' hw13 ↦ by
              rcases hw13 with hwp₁ | hwp₃
              · exact fun hwp₂ ↦ diam_free_tri hp₁₂ hp₁₃ hp₂₃ hp₁₂_adj hp₁₃_adj hp₂₃_adj w
                  (by rintro rfl; exact hwU' (by simp)) ⟨hwp₁, hwp₂⟩
              · exact fun hwp₂ ↦ diam_free_tri hp₂₃.symm hp₁₃.symm hp₁₂.symm hp₂₃_adj.symm
                  hp₁₃_adj.symm hp₁₂_adj.symm w (by rintro rfl; exact hwU' (by simp))
                  ⟨hwp₃, hwp₂⟩)
            (fun T' hT' ↦ ?_)
          have hT'_ins : IsTriComp G (insert u₀ T₀) T' := hT₀_perm ▸ hT'
          obtain ⟨x', hx'T', hu₀x'⟩ := exists_edge_of_isTriComp_insert G hconn hT₀ hT'_ins
            (fun y hyU hyu₀ hyT' ↦ by
              by_contra hu₀y_not
              obtain ⟨y₁, y₂, y₃, hyy₁, hyy₂, hyy₃, hy₁₂, hy₁₃, hy₂₃, hy₁U, hy₂U, hy₃U,
                hyy₁_adj, hy₁₂_adj, hy₁₃_adj⟩ := h_jump y hyU hyu₀ hu₀y_not
              have h_not_ins : ∀ q ∈ U \ {u₀}, q ∉ insert u₀ T₀ := by
                intro q hq hq_ins
                rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
                rcases Finset.mem_insert.mp hq_ins with rfl | hqT₀
                · exact hq.2 rfl
                · exact hT₀.disjoint q hqT₀ hq.1
              have hy₁T' : y₁ ∈ T' := hT'_ins.closed y hyT' y₁ (h_not_ins y₁ hy₁U) hyy₁_adj
              have hy₂T' : y₂ ∈ T' := hT'_ins.closed y₁ hy₁T' y₂ (h_not_ins y₂ hy₂U) hy₁₂_adj
              have hy₃T' : y₃ ∈ T' := hT'_ins.closed y₁ hy₁T' y₃ (h_not_ins y₃ hy₃U) hy₁₃_adj
              have hsub4 : ({y, y₁, y₂, y₃} : Finset V) ⊆ T' := by
                intro q hq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl <;> assumption
              have hcard4 : ({y, y₁, y₂, y₃} : Finset V).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hyy₁, hyy₂, hyy₃]),
                  Finset.card_insert_of_notMem (by simp [hy₁₂, hy₁₃]),
                  Finset.card_insert_of_notMem (by simp [hy₂₃]), Finset.card_singleton]
              have hle := Finset.card_le_card hsub4
              have h3 := hT'.card_eq
              omega)
          exact ⟨u₀, Finset.mem_insert_self u₀ _, x', hx'T', hu₀x'⟩
        have h_jump_a : ∀ y ∈ U, y ≠ a → ¬ G.Adj a y →
            ∃ y₁ y₂ y₃ : V, y ≠ y₁ ∧ y ≠ y₂ ∧ y ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
              y₁ ∈ U \ {a} ∧ y₂ ∈ U \ {a} ∧ y₃ ∈ U \ {a} ∧
              G.Adj y y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₁ y₃ := by
          intro y hyU hya hay
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
          rcases hyU with rfl | rfl | rfl | rfl | rfl
          · exact (hya rfl).elim
          · exact (hay hab_adj).elim
          · exact (hay hac_adj).elim
          · exact (hay had_adj).elim
          · exact (hay hav_adj).elim
        have h_jump_c : ∀ y ∈ U, y ≠ c → ¬ G.Adj c y →
            ∃ y₁ y₂ y₃ : V, y ≠ y₁ ∧ y ≠ y₂ ∧ y ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
              y₁ ∈ U \ {c} ∧ y₂ ∈ U \ {c} ∧ y₃ ∈ U \ {c} ∧
              G.Adj y y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₁ y₃ := by
          intro y hyU hyc hcy
          have haUc : a ∈ U \ {c} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hac⟩
          have hbUc : b ∈ U \ {c} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hbc⟩
          have hdUc : d ∈ U \ {c} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hcd.symm⟩
          have hvUc : v ∈ U \ {c} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hcv⟩
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
          rcases hyU with rfl | rfl | rfl | rfl | rfl
          · exact (hcy hac_adj.symm).elim
          · exact (hcy hbc_adj.symm).elim
          · exact (hyc rfl).elim
          · exact ⟨a, b, v, had.symm, hbd.symm, hdv', hab, hav', hbv',
              haUc, hbUc, hvUc, had_adj.symm, hab_adj, hav_adj⟩
          · exact ⟨a, b, d, hav, hbv, hdv, hab, had, hbd,
              haUc, hbUc, hdUc, hav_adj.symm, hab_adj, had_adj⟩
        have h_jump_v : ∀ y ∈ U, y ≠ v → ¬ G.Adj v y →
            ∃ y₁ y₂ y₃ : V, y ≠ y₁ ∧ y ≠ y₂ ∧ y ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
              y₁ ∈ U \ {v} ∧ y₂ ∈ U \ {v} ∧ y₃ ∈ U \ {v} ∧
              G.Adj y y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₁ y₃ := by
          intro y hyU hyv hvy
          have haU' : a ∈ U \ {v} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hav'⟩
          have hbU' : b ∈ U \ {v} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hbv'⟩
          have hcU' : c ∈ U \ {v} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hcv'⟩
          have hdU' : d ∈ U \ {v} :=
            Finset.mem_sdiff.mpr ⟨by simp [U], Finset.notMem_singleton.mpr hdv'⟩
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
          rcases hyU with rfl | rfl | rfl | rfl | rfl
          · exact (hvy hav_adj.symm).elim
          · exact ⟨a, c, d, hab.symm, hbc, hbd, hac, had, hcd,
              haU', hcU', hdU', hab_adj.symm, hac_adj, had_adj⟩
          · exact ⟨a, b, d, hac.symm, hbc.symm, hcd, hab, had, hbd,
              haU', hbU', hdU', hac_adj.symm, hab_adj, had_adj⟩
          · exact (hvy hdv_adj.symm).elim
          · exact (hyv rfl).elim
        have run_u_any : ∀ u₀ ∈ U,
            (∀ y ∈ U, y ≠ u₀ → ¬ G.Adj u₀ y →
              ∃ y₁ y₂ y₃ : V, y ≠ y₁ ∧ y ≠ y₂ ∧ y ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ ∧
                y₁ ∈ U \ {u₀} ∧ y₂ ∈ U \ {u₀} ∧ y₃ ∈ U \ {u₀} ∧
                G.Adj y y₁ ∧ G.Adj y₁ y₂ ∧ G.Adj y₁ y₃) →
            G.Adj u₀ x →
            ∃ S : Finset V,
              G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
          intro u₀ hu₀U h_jump hu₀x
          have hx_mem : x = x₁ ∨ x = x₂ ∨ x = x₃ := by
            dsimp only [T₀] at hxT₀
            rw [hT₀_eq] at hxT₀
            simpa using hxT₀
          rcases hx_mem with hx1 | hx2 | hx3
          · exact run_u u₀ x₁ x₂ x₃ hu₀U h_jump hx₁₂ hx₁₃ hx₂₃ hx₁T₀ hx₂T₀ hx₃T₀ (hx1 ▸ hu₀x)
          · exact run_u u₀ x₂ x₁ x₃ hu₀U h_jump hx₁₂.symm hx₂₃ hx₁₃ hx₂T₀ hx₁T₀ hx₃T₀
              (hx2 ▸ hu₀x)
          · exact run_u u₀ x₃ x₁ x₂ hu₀U h_jump hx₁₃.symm hx₂₃.symm hx₁₂ hx₃T₀ hx₁T₀ hx₂T₀
              (hx3 ▸ hu₀x)
        rcases hu_rem with hu_eq | hu_eq | hu_eq
        · exact run_u_any a (by simp [U]) h_jump_a (hu_eq ▸ hxu.symm)
        · exact run_u_any c (by simp [U]) h_jump_c (hu_eq ▸ hxu.symm)
        · exact run_u_any v (by simp [U]) h_jump_v (hu_eq ▸ hxu.symm)
    · push Not at hv
      let U : Finset V := {a, b, c, d}
      let SU : Finset V := {a, b}
      have hUcard : U.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
      have hSUcard : SU.card = 2 := Finset.card_pair hab
      have hmem_rem : ∀ p ∈ U, p ∉ SU → p = c ∨ p = d := by
        intro p hpU hpSU
        simp only [U, SU, Finset.mem_insert, Finset.mem_singleton] at hpU hpSU
        tauto
      by_cases h_tri_ok : ∀ c' : (G.induce {v' : V | v' ∉ U}).ConnectedComponent,
          Nat.card c' = 3 → c'.toSimpleGraph.IsClique Set.univ →
          ∃ w ∈ SU, ∃ x : c', G.Adj w x.val.val
      · obtain ⟨S, _, hgen, hle⟩ := component_gluing G hcf ih U SU
          ⟨a, Finset.mem_insert_self a _⟩
          (fun p hpU hpSU q hqU hqSU hpq ↦ by
            rcases hmem_rem p hpU hpSU with rfl | rfl <;>
              rcases hmem_rem q hqU hqSU with rfl | rfl
            · exact (hpq.ne rfl).elim
            · exact (hcd_not hpq).elim
            · exact (hcd_not hpq.symm).elim
            · exact (hpq.ne rfl).elim)
          (fun p hpU hpSU w hwU hpw ↦ by
            rcases hmem_rem p hpU hpSU with rfl | rfl
            · exact ⟨a, Finset.mem_insert_self a _, iff_of_true hac_adj fun haw ↦
                diam_free_tri hac hab hbc.symm hac_adj hab_adj hbc_adj.symm w
                  (by rintro rfl; exact hwU (by simp [U])) ⟨haw.symm, hpw.symm⟩⟩
            · exact ⟨a, Finset.mem_insert_self a _,
                iff_of_true had_adj fun haw ↦ hv w hwU haw hpw⟩)
          h_tri_ok (by omega)
        exact ⟨S, hgen, hle⟩
      · push Not at h_tri_ok
        obtain ⟨c', hc', hcl', hno_SU⟩ := h_tri_ok
        obtain ⟨hT₀, _⟩ := isTriComp_of_component G U c' hc' hcl'
        have hno_ab : ∀ x ∈ Finset.univ.image (fun z : c' ↦ z.val.val),
            ¬ G.Adj a x ∧ ¬ G.Adj b x := by
          intro x hx
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
          exact ⟨hno_SU a (Finset.mem_insert_self a _) z,
            hno_SU b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) z⟩
        exact exists_localAdjGen_of_diamond_badTri_case1 G hconn hcf ih hcd
          hab_adj hac_adj had_adj hT₀ hno_ab
          (tri_adj_le_one hT₀ c fun h ↦ hT₀.disjoint c h (by simp [U]))
          (tri_adj_le_one hT₀ d fun h ↦ hT₀.disjoint d h (by simp [U]))
  rw [CliqueFree] at htri
  push Not at htri
  obtain ⟨s, hs⟩ := htri
  obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
  have ha_s : a ∈ s := hs_eq ▸ Finset.mem_insert_self a _
  have hb_s : b ∈ s := hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hc_s : c ∈ s :=
    hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hab_adj : G.Adj a b := hs.isClique ha_s hb_s hab
  have hac_adj : G.Adj a c := hs.isClique ha_s hc_s hac
  have hbc_adj : G.Adj b c := hs.isClique hb_s hc_s hbc
  have hlt : s.card < (Finset.univ : Finset V).card := by
    rw [hs.card_eq, Finset.card_univ]
    omega
  obtain ⟨d₀, hd₀_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨u, hu_s, d, hd_not, hud⟩ :=
    exists_adj_of_connected_of_nonempty G hconn ⟨a, ha_s⟩ hd₀_mem.2
  have had : a ≠ d := fun h ↦ hd_not (h ▸ ha_s)
  have hbd : b ≠ d := fun h ↦ hd_not (h ▸ hb_s)
  have hcd : c ≠ d := fun h ↦ hd_not (h ▸ hc_s)
  rw [hs_eq] at hu_s
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_s
  rcases hu_s with rfl | rfl | rfl
  · exact solve_tri hab hac hbc had hbd hcd hab_adj hac_adj hbc_adj hud
  · exact solve_tri hbc hab.symm hac.symm hbd hcd had hbc_adj hab_adj.symm hac_adj.symm hud
  · exact solve_tri hac.symm hbc.symm hab hcd had hbd hac_adj.symm hbc_adj.symm hab_adj hud

private lemma exists_localAdjGen_cliqueFree_four_aux.{u} (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → 4 ≤ Fintype.card V → G.CliqueFree 4 →
      ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  induction n using Nat.strong_induction_on with
  | ind n ih_n =>
    intro V _ G hn hconn h4 hcf
    have ih : ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        Fintype.card W < Fintype.card V → H.Connected → 4 ≤ Fintype.card W → H.CliqueFree 4 →
        ∃ S : Finset W, H.IsLocalAdjMetricGenerator (S : Set W) ∧ 2 * S.card ≤ Fintype.card W :=
      fun H hlt ↦ ih_n (Fintype.card _) (hn ▸ hlt) H rfl
    by_cases htri : G.CliqueFree 3
    · exact exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_three G hconn htri
    · by_cases hdiam : ∃ q : V × V × V × V, IsDiamondQuad G q
      · exact exists_localAdjGen_k4Sub1 G hconn hcf ih hdiam
      · exact exists_localAdjGen_diamondFree G hconn hcf ih h4 htri hdiam

/-! ### `K₄`-free upper bounds -/

/-- Every finite connected `K₄`-free graph `G` on `n ≥ 4` vertices admits a local adjacency
resolving set `S` with `2 * S.card ≤ Fintype.card V`. -/
theorem exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_four.{u}
    {V : Type u} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (h4 : 4 ≤ Fintype.card V) (hcf : G.CliqueFree 4) :
    ∃ S : Finset V, G.IsLocalAdjMetricGenerator (S : Set V) ∧ 2 * S.card ≤ Fintype.card V :=
  exists_localAdjGen_cliqueFree_four_aux.{u} (Fintype.card V) G rfl hconn h4 hcf

/-- On any finite connected `K₄`-free graph `G` with `n ≥ 4` vertices,
`G.localAdjMetricDim ≤ Fintype.card V / 2`. -/
theorem localAdjMetricDim_le_half_card_of_cliqueFree_four
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (h4 : 4 ≤ Fintype.card V) (hcf : G.CliqueFree 4) :
    G.localAdjMetricDim ≤ Fintype.card V / 2 := by
  obtain ⟨S, hS, hcard⟩ :=
    exists_finset_isLocalAdjMetricGenerator_two_mul_le_of_cliqueFree_four G hconn h4 hcf
  exact (localAdjMetricDim_le_of_isLocalAdjMetricGenerator hS).trans
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))

/-- On any finite connected graph `G` with `n ≥ 4` vertices and clique number `G.cliqueNum = 3`,
`G.localAdjMetricDim ≤ Fintype.card V / 2`. -/
theorem localAdjMetricDim_le_half_card_of_cliqueNum_eq_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (h4 : 4 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    G.localAdjMetricDim ≤ Fintype.card V / 2 := by
  have hcf : G.CliqueFree 4 := by
    intro s hs
    have hle := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, hω] at hle
    omega
  exact localAdjMetricDim_le_half_card_of_cliqueFree_four G hconn h4 hcf

/-- On any finite connected graph `G` with `n ≥ 4` vertices and clique number `G.cliqueNum = 3`,
`G.localMetricDim ≤ Fintype.card V / 2`. -/
theorem localMetricDim_le_half_card_of_cliqueNum_eq_three
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    (h4 : 4 ≤ Fintype.card V) (hω : G.cliqueNum = 3) :
    G.localMetricDim ≤ Fintype.card V / 2 :=
  G.localMetricDim_le_localAdjMetricDim.trans
    (localAdjMetricDim_le_half_card_of_cliqueNum_eq_three G hconn h4 hω)

/-! ### Sharpness and connectedness witnesses -/

/-- The triangle `K₃` has local adjacency metric dimension `2 > 3 / 2`, demonstrating that the
hypothesis `4 ≤ Fintype.card V` in the `K₄`-free bound cannot be weakened to `3`. -/
theorem localAdjMetricDim_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).localAdjMetricDim = 2 := by
  have hgen : (⊤ : SimpleGraph (Fin 3)).IsLocalAdjMetricGenerator
      (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u v hu hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rw [top_adj] at huv
    omega
  have hle : (⊤ : SimpleGraph (Fin 3)).localAdjMetricDim ≤ 2 :=
    (localAdjMetricDim_le_of_isLocalAdjMetricGenerator hgen).trans (by decide)
  refine le_antisymm hle ?_
  obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph (Fin 3)).exists_finset_card_eq_localAdjMetricDim
  rw [← hcard]
  by_contra! hlt
  have hcompl_ge2 : 2 ≤ (Finset.univ \ S).card := by
    have hsum := Finset.card_sdiff_add_card_inter Finset.univ S
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
  rw [Finset.mem_sdiff] at hu hv
  obtain ⟨w, hw, hdiff⟩ := hS hu.2 hv.2 huv
  have hwu : w ≠ u := fun h ↦ hu.2 (h ▸ hw)
  have hwv : w ≠ v := fun h ↦ hv.2 (h ▸ hw)
  simp [hwu, hwv] at hdiff

/-- `K₄` minus one edge (`K₄⁻¹`) has clique number `3`. -/
theorem cliqueNum_completeGraph_erase_edge_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).cliqueNum = 3 := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
  have hle : G.cliqueNum ≤ 3 := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hcard_eq : s.card = Fintype.card (Fin 4) := by
      have hcu := Finset.card_le_univ s
      rw [hs.card_eq, Fintype.card_fin] at hcu ⊢
      omega
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s hcard_eq
    have hadj := hs.isClique (huniv ▸ Finset.mem_univ 2) (huniv ▸ Finset.mem_univ 3) (by decide)
    simp [G] at hadj
  refine le_antisymm hle ?_
  have hcl : G.IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by
    refine ⟨fun u hu v hv huv ↦ ?_, by decide⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all [G]
  have hle3 := hcl.isClique.card_le_cliqueNum
  rw [hcl.card_eq] at hle3
  exact hle3

/-- `K₄` minus one edge (`K₄⁻¹`) attains equality `localAdjMetricDim = 2 = 4 / 2` in the
`K₄`-free bound. -/
theorem localAdjMetricDim_completeGraph_erase_edge_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}).localAdjMetricDim = 2 := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
  have hgen : G.IsLocalAdjMetricGenerator (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro u v hu hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hu hv
    refine ⟨2, by simp, ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [G]
  have hle : G.localAdjMetricDim ≤ 2 :=
    (localAdjMetricDim_le_of_isLocalAdjMetricGenerator hgen).trans (by decide)
  refine le_antisymm hle ?_
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localAdjMetricDim
  rw [← hcard]
  by_contra! hlt
  obtain ⟨s, hs⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
  have hS' : G.IsLocalAdjMetricGenerator (({s} : Finset (Fin 4)) : Set (Fin 4)) :=
    hS.mono (Finset.coe_subset.mpr hs)
  fin_cases s
  · obtain ⟨w, hw, hdiff⟩ := @hS' 1 2 (by decide) (by decide) (by decide)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp [G] at hdiff
  · obtain ⟨w, hw, hdiff⟩ := @hS' 0 2 (by decide) (by decide) (by decide)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp [G] at hdiff
  · obtain ⟨w, hw, hdiff⟩ := @hS' 0 1 (by decide) (by decide) (by decide)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp [G] at hdiff
  · obtain ⟨w, hw, hdiff⟩ := @hS' 0 1 (by decide) (by decide) (by decide)
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
    subst hw
    simp [G] at hdiff

/-- The disconnected graph `K₃ ⊔ K₂` on `Fin 3 ⊕ Fin 2` has clique number `3`. -/
theorem cliqueNum_triangleDisjointUnionEdge :
    (SimpleGraph.sum (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))).cliqueNum = 3 := by
  let G := SimpleGraph.sum (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))
  have hle : G.cliqueNum ≤ 3 := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hsub : s ⊆ Finset.univ.image Sum.inl ∨ s ⊆ Finset.univ.image Sum.inr := by
      by_cases hex : ∃ a : Fin 3, Sum.inl a ∈ s
      · obtain ⟨a, ha⟩ := hex
        left
        intro x hx
        rcases x with a' | b
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ a')
        · have hadj := hs.isClique ha hx (by simp)
          simp [G] at hadj
      · push Not at hex
        right
        intro x hx
        rcases x with a | b
        · exact (hex a hx).elim
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    rcases hsub with hL | hR
    · have hle_c := (Finset.card_le_card hL).trans Finset.card_image_le
      rw [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle_c
      omega
    · have hle_c := (Finset.card_le_card hR).trans Finset.card_image_le
      rw [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle_c
      omega
  refine le_antisymm hle ?_
  have hcl : G.IsClique
      (((Finset.univ : Finset (Fin 3)).image Sum.inl : Finset (Fin 3 ⊕ Fin 2)) : Set _) := by
    intro u hu v hv huv
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
    obtain ⟨a, rfl⟩ := hu
    obtain ⟨b, rfl⟩ := hv
    have hab : a ≠ b := fun h ↦ huv (congrArg Sum.inl h)
    simp [G, hab]
  let leftSet : Finset (Fin 3 ⊕ Fin 2) := (Finset.univ : Finset (Fin 3)).image Sum.inl
  have hcl' : G.IsClique (leftSet : Set (Fin 3 ⊕ Fin 2)) := hcl
  have hcard : leftSet.card = 3 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ hcl'.card_le_cliqueNum

/-- The disconnected graph `K₃ ⊔ K₂` has `localAdjMetricDim = 3 > 5 / 2`, proving that
connectedness cannot be dropped from the `K₄`-free bound. -/
theorem localAdjMetricDim_triangleDisjointUnionEdge :
    (SimpleGraph.sum (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))).localAdjMetricDim =
      3 := by
  let G := SimpleGraph.sum (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))
  let S₀ : Finset (Fin 3 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}
  have hgen : G.IsLocalAdjMetricGenerator (S₀ : Set (Fin 3 ⊕ Fin 2)) := by
    intro u v hu hv huv
    simp only [S₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hu hv
    rcases u with a | b <;> rcases v with a' | b' <;> simp [G] at huv
    · fin_cases a <;> fin_cases a' <;> simp_all
    · fin_cases b <;> fin_cases b' <;> simp_all
  have hle : G.localAdjMetricDim ≤ 3 :=
    (localAdjMetricDim_le_of_isLocalAdjMetricGenerator hgen).trans (by decide)
  refine le_antisymm hle ?_
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_localAdjMetricDim
  rw [← hcard]
  have hL : 2 ≤ (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x).card := by
    by_contra! hlt
    let L_out : Finset (Fin 3 ⊕ Fin 2) :=
      (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).filter (· ∉ S)
    have hL_part : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x).card + L_out.card = 3 := by
      have h1 : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x) =
          (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).filter (· ∈ S) := by
        ext x
        rcases x with a | b <;> simp [and_comm]
      have hcard_img : (Finset.univ.image Sum.inl : Finset (Fin 3 ⊕ Fin 2)).card = 3 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
      rw [h1, Finset.card_filter_add_card_filter_not, hcard_img]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L_out.card)
    rw [Finset.mem_filter, Finset.mem_image] at hu hv
    obtain ⟨⟨a, _, rfl⟩, haS⟩ := hu
    obtain ⟨⟨a', _, rfl⟩, ha'S⟩ := hv
    have haa' : a ≠ a' := fun h ↦ huv (congrArg Sum.inl h)
    have hadj : G.Adj (Sum.inl a) (Sum.inl a') := by simp [G, haa']
    obtain ⟨w, hwS, hdiff⟩ := hS haS ha'S hadj
    rcases w with c | d
    · have hca : c ≠ a := fun h ↦ haS (h ▸ hwS)
      have hca' : c ≠ a' := fun h ↦ ha'S (h ▸ hwS)
      simp [G, hca, hca'] at hdiff
    · simp [G] at hdiff
  have hR : 1 ≤ (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x).card := by
    by_contra! hlt
    have h0 : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x).card = 0 := by omega
    have h0_not : Sum.inr (0 : Fin 2) ∉ S := fun h ↦ by
      have hmem : Sum.inr (0 : Fin 2) ∈ S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x :=
        Finset.mem_filter.mpr ⟨h, rfl⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      simp at hmem
    have h1_not : Sum.inr (1 : Fin 2) ∉ S := fun h ↦ by
      have hmem : Sum.inr (1 : Fin 2) ∈ S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x :=
        Finset.mem_filter.mpr ⟨h, rfl⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      simp at hmem
    obtain ⟨w, hwS, hdiff⟩ := hS h0_not h1_not (by simp [G] : G.Adj (Sum.inr 0) (Sum.inr 1))
    rcases w with c | d
    · simp [G] at hdiff
    · have hmem : Sum.inr d ∈ S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x :=
        Finset.mem_filter.mpr ⟨hwS, rfl⟩
      rw [Finset.card_eq_zero.mp h0] at hmem
      simp at hmem
  have hdisj : Disjoint (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x)
      (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x) := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases x with a | b <;> simp at hxL hxR
  have hunion_sub : (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isLeft x) ∪
      (S.filter fun x : Fin 3 ⊕ Fin 2 ↦ Sum.isRight x) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_union := Finset.card_union_of_disjoint hdisj
  have hle_card := Finset.card_le_card hunion_sub
  omega

end CliqueBounds

end SimpleGraph
