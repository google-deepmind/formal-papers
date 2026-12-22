/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.SemiRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Székely–Wang–Wu Terminal Wiener Index Extremality

This module proves the Székely–Wang–Wu (2011) and Humphries–Wu (2013) extremality theorem for the
terminal Wiener index on full Steiner topologies (`{1, 3}`-trees): for every `k ≥ 0` and
`2^k < d ≤ 2^{k+1}`, among all full Steiner topologies with `d` leaves, the unrooted realization
`(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph` of the unique good binary tree of height
`k + 1` on `d` leaves uniquely minimizes `terminalWienerIndex` up to graph isomorphism, proved
under standard Lean axioms.

## Main results

* `PaperLib.SimpleGraph.Iso.terminalWienerIndex_eq`: graph isomorphisms preserve
  `terminalWienerIndex`.
* `PaperLib.SimpleGraph.exists_smaller_terminalWienerIndex_of_not_semiRegular`: any non-semi-regular
  full Steiner topology admits a branch-swapped full Steiner topology on the same vertex set and
  leaf set with strictly smaller `terminalWienerIndex`.
* `PaperLib.SimpleGraph.isSemiRegularTree_of_min_terminalWienerIndex`: any full Steiner topology
  minimizing `terminalWienerIndex` on its vertex set is semi-regular.
* `PaperLib.SimpleGraph.terminalWienerIndex_goodUnrooted_le`,
  `PaperLib.SimpleGraph.terminalWienerIndex_eq_goodUnrooted_iff_iso`,
  `PaperLib.SimpleGraph.min_terminalWienerIndex_iff_iso_goodUnrooted`.

## References

* [L. A. Székely, H. Wang, and T. Wu, *The sum of the distances between the leaves of a tree and
  the 'semi-regular' property*][SzekelyWangWu2011] (2011), Discrete Mathematics 311(13), 1197–1203,
  doi:10.1016/j.disc.2010.06.005.
* [P. J. Humphries and T. Wu, *On the neighborhoods of trees*][HumphriesWu2013] (2013),
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3), 721–728,
  doi:10.1109/TCBB.2013.35.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

terminal Wiener index, semi-regular tree, good binary tree, extremal graph theory
-/

public section

namespace PaperLib

namespace SimpleGraph

/-- Graph isomorphisms preserve `terminalWienerIndex`. -/
theorem Iso.terminalWienerIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
    terminalWienerIndex G = terminalWienerIndex H := by
  classical
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_terminalWienerIndex_eq_sum G, two_mul_terminalWienerIndex_eq_sum H]
  rw [Iso.leafFinset_eq e, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact (e.dist_eq x y).symm

/-- Unique boundary-edge characterization of `bridgeReachSet` in any tree `T`. -/
private lemma tree_bridgeReachSet_eq_of_bdry {V : Type*}
    {T : _root_.SimpleGraph V} (hT : T.IsTree) {c u : V} (huc : T.Adj u c)
    (S : Set V) (hcS : c ∈ S) (huS : u ∉ S)
    (hbdry : ∀ a ∈ S, ∀ b ∉ S, T.Adj a b → a = c ∧ b = u) :
    T.bridgeReachSet c u = S := by
  ext z
  constructor
  · rintro ⟨wk⟩
    have hstay : ∀ y₁ y₂ : V, (T.deleteEdges {s(c, u)}).Walk y₁ y₂ → y₁ ∈ S → y₂ ∈ S := by
      intro y₁ y₂ w hy₁
      induction w with
      | nil => exact hy₁
      | @cons a b _ hab _ ih =>
        obtain ⟨hab_T, hne_cu⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hab
        by_cases hbS : b ∈ S
        · exact ih hbS
        · obtain ⟨rfl, rfl⟩ := hbdry a hy₁ b hbS hab_T
          exact (hne_cu rfl).elim
    exact hstay c z wk hcS
  · intro hzS
    obtain ⟨p, hp_path, _⟩ :=
      (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 c z
    have hp_in_S : ∀ y ∈ p.support, y ∈ S := by
      by_contra! hex_out
      have hexit_enter : ∀ (x₀ y₀ : V) (w : T.Walk x₀ y₀),
          w.IsPath → y₀ ∈ S →
          (x₀ ∈ S → ∀ q ∈ w.support, q ∈ S) ∧
          (x₀ ∉ S → c ∈ w.support ∧ (x₀ ≠ u → u ∈ w.support)) := by
        intro x₀ y₀ w hw hy₀
        induction w with
        | nil =>
          refine ⟨fun hx₀ q hq ↦ (List.mem_singleton.mp hq) ▸ hx₀, fun hx₀ ↦ (hx₀ hy₀).elim⟩
        | @cons x₁ x₂ _ hx₁₂ w_rest ih_w =>
          have hw_rest : w_rest.IsPath := hw.of_cons
          have hx₁_not_rest : x₁ ∉ w_rest.support :=
            ((_root_.SimpleGraph.Walk.cons_isPath_iff hx₁₂ w_rest).mp hw).2
          obtain ⟨ih_in, ih_out⟩ := ih_w hw_rest hy₀
          refine ⟨fun hx₁S ↦ ?_, fun hx₁_out ↦ ?_⟩
          · by_cases hx₂S : x₂ ∈ S
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact hx₁S
              · exact ih_in hx₂S q hqr
            · obtain ⟨rfl, rfl⟩ := hbdry x₁ hx₁S x₂ hx₂S hx₁₂
              obtain ⟨hc_in_rest, _⟩ := ih_out hx₂S
              exact (hx₁_not_rest hc_in_rest).elim
          · by_cases hx₂S : x₂ ∈ S
            · obtain ⟨rfl, rfl⟩ := hbdry x₂ hx₂S x₁ hx₁_out hx₁₂.symm
              exact ⟨List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support w_rest),
                fun hne ↦ (hne rfl).elim⟩
            · obtain ⟨hc_r, hu_r⟩ := ih_out hx₂S
              refine ⟨List.mem_cons_of_mem _ hc_r, fun hne_u ↦ List.mem_cons_of_mem _ ?_⟩
              by_cases hx₂u : x₂ = u
              · exact hx₂u ▸ _root_.SimpleGraph.Walk.start_mem_support w_rest
              · exact hu_r hx₂u
      obtain ⟨z₀, hz₀_mem, hz₀_not⟩ := hex_out
      exact hz₀_not ((hexit_enter c z p hp_path hzS).1 hcS z₀ hz₀_mem)
    exact ⟨p.toDeleteEdges {s(c, u)} fun e he hsingle ↦ by
      rw [Set.mem_singleton_iff] at hsingle
      subst hsingle
      have hu_sup : u ∈ p.support := by
        have := _root_.SimpleGraph.Walk.snd_mem_support_of_mem_edges p he
        simpa using this
      exact huS (hp_in_S u hu_sup)⟩

/-- In any tree `T`, a path between two vertices outside a bridge branch `T.bridgeReachSet c u`
cannot use any vertex of `T.bridgeReachSet c u` (hence cannot use the edge `s(u, c)`). -/
private lemma path_disjoint_bridgeReachSet {V : Type*}
    {T : _root_.SimpleGraph V} (hT : T.IsTree) {c u x y : V} (huc : T.Adj u c)
    (hx : x ∉ T.bridgeReachSet c u) (hy : y ∉ T.bridgeReachSet c u)
    (p : T.Walk x y) (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∉ T.bridgeReachSet c u := by
  have hbr := hT.isBridge_of_adj huc
  have hbr_symm := hT.isBridge_of_adj huc.symm
  have hx_in : x ∈ T.bridgeReachSet u c :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_symm x).mpr hx
  have hy_in : y ∈ T.bridgeReachSet u c :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_symm y).mpr hy
  -- By uniqueness of paths in T, p equals the unique path inside T \ {s(u, c)}!
  have hbdry : ∀ a ∈ T.bridgeReachSet u c, ∀ b ∉ T.bridgeReachSet u c,
      T.Adj a b → a = u ∧ b = c := by
    intro a ha b hb hab
    by_contra hne
    have hne_sym : s(a, b) ≠ s(u, c) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨_, hbu⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hb (hbu ▸ T.self_mem_bridgeReachSet u c)
    have hdel : (T.deleteEdges {s(u, c)}).Adj a b := by
      rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hab, hne_sym⟩
    exact hb (ha.trans hdel.reachable)
  have hexit_enter : ∀ (x₀ y₀ : V) (w : T.Walk x₀ y₀),
      w.IsPath → y₀ ∈ T.bridgeReachSet u c →
      (x₀ ∈ T.bridgeReachSet u c → ∀ q ∈ w.support, q ∈ T.bridgeReachSet u c) ∧
      (x₀ ∉ T.bridgeReachSet u c → u ∈ w.support) := by
    intro x₀ y₀ w hw hy₀
    induction w with
    | nil =>
      refine ⟨fun hx₀ q hq ↦ (List.mem_singleton.mp hq) ▸ hx₀, fun hx₀ ↦ (hx₀ hy₀).elim⟩
    | @cons x₁ x₂ _ hx₁₂ w_rest ih_w =>
      have hw_rest : w_rest.IsPath := hw.of_cons
      have hx₁_not_rest : x₁ ∉ w_rest.support :=
        ((_root_.SimpleGraph.Walk.cons_isPath_iff hx₁₂ w_rest).mp hw).2
      obtain ⟨ih_in, ih_out⟩ := ih_w hw_rest hy₀
      refine ⟨fun hx₁S ↦ ?_, fun hx₁_out ↦ ?_⟩
      · by_cases hx₂S : x₂ ∈ T.bridgeReachSet u c
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact hx₁S
          · exact ih_in hx₂S q hqr
        · obtain ⟨rfl, rfl⟩ := hbdry x₁ hx₁S x₂ hx₂S hx₁₂
          exact (hx₁_not_rest (ih_out hx₂S)).elim
      · by_cases hx₂S : x₂ ∈ T.bridgeReachSet u c
        · obtain ⟨rfl, rfl⟩ := hbdry x₂ hx₂S x₁ hx₁_out hx₁₂.symm
          exact List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support w_rest)
        · exact List.mem_cons_of_mem _ (ih_out hx₂S)
  intro z hz hz_in
  exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet ((hexit_enter x y p hp hy_in).1 hx_in z hz)
    hz_in

/-- Branch-swap identity for a single off-path branch exchange `(u, u_c) ↔ (v, v_c)`:
swapping `A = G.bridgeReachSet u_c u` (with `a` leaves) and `B = G.bridgeReachSet v_c v` (with `b`
leaves) produces a full Steiner topology `G'` on `V` with `leafFinset G' = leafFinset G` and
`(terminalWienerIndex G : ℤ) - (terminalWienerIndex G' : ℤ) =
  ((a : ℤ) - (b : ℤ)) * ∑ z ∈ (leafFinset G).filter (fun z ↦ z ∉ A ∧ z ∉ B),
    ((G.dist u z : ℤ) - (G.dist v z : ℤ))`. -/
private lemma branch_swap_wiener_diff {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G)
    {u v u_c v_c : V} (huv_ne : u ≠ v)
    (hu_c : u_c ∈ offPathNeighbors G u v) (hv_c : v_c ∈ offPathNeighbors G v u) :
    ∃ G' : _root_.SimpleGraph V,
      IsFullSteinerTopology G' ∧
      ((by classical exact leafFinset G') : Finset V) = (by classical exact leafFinset G) ∧
      ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G' : ℤ)) =
        ((leafBranchCount G u_c u : ℤ) - (leafBranchCount G v_c v : ℤ)) *
          ((by classical exact
            ∑ z ∈ ((leafFinset G).filter fun z ↦
                z ∉ G.bridgeReachSet u_c u ∧ z ∉ G.bridgeReachSet v_c v),
              ((G.dist u z : ℤ) - (G.dist v z : ℤ))) : ℤ) := by
  classical
  have hT := hfull.1
  obtain ⟨hu_uc, hv_not_A⟩ := mem_offPathNeighbors.mp hu_c
  obtain ⟨hv_vc, hu_not_B⟩ := mem_offPathNeighbors.mp hv_c
  change G.Adj u u_c at hu_uc
  change G.Adj v v_c at hv_vc
  let A : Set V := G.bridgeReachSet u_c u
  let B : Set V := G.bridgeReachSet v_c v
  have hbr_A := hT.isBridge_of_adj hu_uc
  have hbr_A_symm := hT.isBridge_of_adj hu_uc.symm
  have hbr_B := hT.isBridge_of_adj hv_vc
  have hbr_B_symm := hT.isBridge_of_adj hv_vc.symm
  have hu_not_A : u ∉ A :=
    Set.disjoint_left.mp hbr_A.disjoint_bridgeReachSet (G.self_mem_bridgeReachSet u u_c)
  have hv_not_B : v ∉ B :=
    Set.disjoint_left.mp hbr_B.disjoint_bridgeReachSet (G.self_mem_bridgeReachSet v v_c)
  have huc_in_A : u_c ∈ A := G.self_mem_bridgeReachSet u_c u
  have hvc_in_B : v_c ∈ B := G.self_mem_bridgeReachSet v_c v
  -- Boundary characterization of A and B in G
  have hA_bdry : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = u_c ∧ y = u := by
    intro x hx y hy hxy
    by_contra hne
    have hne_sym : s(x, y) ≠ s(u_c, u) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hy huc_in_A
    have hdel : (G.deleteEdges {s(u_c, u)}).Adj x y := by
      rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy, hne_sym⟩
    exact hy (hx.trans hdel.reachable)
  have hB_bdry : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → x = v_c ∧ y = v := by
    intro x hx y hy hxy
    by_contra hne
    have hne_sym : s(x, y) ≠ s(v_c, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hy hvc_in_B
    have hdel : (G.deleteEdges {s(v_c, v)}).Adj x y := by
      rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy, hne_sym⟩
    exact hy (hx.trans hdel.reachable)
  -- Disjointness of A and B: every z ∈ B is connected to v_c in B (avoiding u and u_c),
  -- and v_c ~ v avoids s(u_c, u) (since u ∉ insert v B), so B ⊆ bridgeReachSet u u_c = Aᶜ!
  have hdisj_AB : Disjoint A B := by
    refine Set.disjoint_right.mpr fun z hzB hzA ↦ ?_
    have hv_in_Ac : v ∈ G.bridgeReachSet u u_c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_A_symm v).mpr hv_not_A
    have hne_vv_uu : s(v, v_c) ≠ s(u, u_c) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, h2⟩
      · exact huv_ne rfl
      · rw [← h2] at hu_not_B
        exact hu_not_B hvc_in_B
    have hvc_in_Ac : v_c ∈ G.bridgeReachSet u u_c := by
      have hdel : (G.deleteEdges {s(u, u_c)}).Adj v v_c := by
        rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hv_vc, hne_vv_uu⟩
      exact hv_in_Ac.trans hdel.reachable
    obtain ⟨wk⟩ := hzB
    have hwalk : ∀ a b : V, (G.deleteEdges {s(v_c, v)}).Walk a b → a ∈ B →
        (G.deleteEdges {s(u, u_c)}).Reachable a b := by
      intro a b w haB
      induction w with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons x y _ hxy _ ih =>
        obtain ⟨hG_xy, _⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hxy
        have hyB : y ∈ B := haB.trans hxy.reachable
        have hne_e : s(x, y) ≠ s(u, u_c) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact hu_not_B haB
          · exact hu_not_B hyB
        have hdel : (G.deleteEdges {s(u, u_c)}).Adj x y := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hG_xy, hne_e⟩
        exact hdel.reachable.trans (ih hyB)
    have hz_in_Ac : z ∈ G.bridgeReachSet u u_c := hvc_in_Ac.trans (hwalk v_c z wk hvc_in_B)
    exact Set.disjoint_left.mp hbr_A.disjoint_bridgeReachSet hz_in_Ac hzA
  have hu_ne_uc : u ≠ u_c := G.ne_of_adj hu_uc
  have hv_ne_vc : v ≠ v_c := G.ne_of_adj hv_vc
  have hu_ne_vc : u ≠ v_c := fun h ↦ by rw [h] at hu_not_B; exact hu_not_B hvc_in_B
  have hv_ne_uc : v ≠ u_c := fun h ↦ by rw [h] at hv_not_A; exact hv_not_A huc_in_A
  have huc_ne_vc : u_c ≠ v_c := fun h ↦ by
    have hnotB : u_c ∉ B := Set.disjoint_left.mp hdisj_AB huc_in_A
    rw [h] at hnotB
    exact hnotB hvc_in_B
  have hnot_adj_uvc : ¬ G.Adj u v_c :=
    fun h ↦ huv_ne (hB_bdry v_c hvc_in_B u hu_not_B h.symm).2
  have hnot_adj_vuc : ¬ G.Adj v u_c :=
    fun h ↦ huv_ne (hA_bdry u_c huc_in_A v hv_not_A h.symm).2.symm
  -- Define G' by deleting {s(u, u_c), s(v, v_c)} and adding {s(u, v_c), s(v, u_c)}
  let G' : _root_.SimpleGraph V :=
    G.deleteEdges {s(u, u_c), s(v, v_c)} ⊔
      _root_.SimpleGraph.fromEdgeSet {s(u, v_c), s(v, u_c)}
  have hG'_adj : ∀ x y : V, G'.Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(u, u_c) ∧ s(x, y) ≠ s(v, v_c)) ∨
      s(x, y) = s(u, v_c) ∨ s(x, y) = s(v, u_c) := by
    intro x y
    simp only [G', _root_.SimpleGraph.sup_adj, _root_.SimpleGraph.deleteEdges_adj,
      _root_.SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine or_congr_right ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hxy ↦ ?_⟩⟩
    subst hxy
    rcases h with heq | heq
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hu_ne_vc (h1.symm.trans h2)
      · exact hu_ne_vc (h2.symm.trans h1)
    · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hv_ne_uc (h1.symm.trans h2)
      · exact hv_ne_uc (h2.symm.trans h1)
  -- Vertex neighborhoods and degrees in G'
  have hG'_deg : ∀ w : V, G'.degree w = G.degree w := by
    intro w
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
      ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hwu : w = u
    · rw [hwu]
      have hN : G'.neighborFinset u = insert v_c ((G.neighborFinset u).erase u_c) := by
        ext z
        rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
          _root_.SimpleGraph.mem_neighborFinset, hG'_adj,
          ne_eq (a := s(_, _)), ne_eq (a := s(_, _)),
          Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
        constructor
        · rintro (⟨h1, h2, _⟩ | (⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
          · exact Or.inr ⟨fun h ↦ h2 (Or.inl ⟨rfl, h⟩), h1⟩
          · exact Or.inl h2
          · exact (hu_ne_vc h1).elim
          · exact (huv_ne h1).elim
          · exact (hu_ne_uc h1).elim
        · rintro (hz | ⟨hne_uc, hadj⟩)
          · rw [hz]; exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          · refine Or.inl ⟨hadj, ?_, ?_⟩
            · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
              · exact hne_uc h2
              · exact hu_ne_uc h1
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
              · exact huv_ne h1
              · exact hu_ne_vc h1
      have hvc_not : v_c ∉ (G.neighborFinset u).erase u_c := by
        rw [Finset.mem_erase, _root_.SimpleGraph.mem_neighborFinset]
        exact fun ⟨_, h⟩ ↦ hnot_adj_uvc h
      rw [hN, Finset.card_insert_of_notMem hvc_not,
        Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hu_uc)]
      have := Finset.card_pos.mpr ⟨u_c, (G.mem_neighborFinset _ _).mpr hu_uc⟩
      omega
    · by_cases hwv : w = v
      · rw [hwv]
        have hN : G'.neighborFinset v = insert u_c ((G.neighborFinset v).erase v_c) := by
          ext z
          rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            _root_.SimpleGraph.mem_neighborFinset, hG'_adj,
            ne_eq (a := s(_, _)), ne_eq (a := s(_, _)),
            Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
          constructor
          · rintro (⟨h1, _, h3⟩ | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨h1, _⟩))
            · exact Or.inr ⟨fun h ↦ h3 (Or.inl ⟨rfl, h⟩), h1⟩
            · exact (huv_ne h1.symm).elim
            · exact (hv_ne_vc h1).elim
            · exact Or.inl h2
            · exact (hv_ne_uc h1).elim
          · rintro (hz | ⟨hne_vc, hadj⟩)
            · rw [hz]; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            · refine Or.inl ⟨hadj, ?_, ?_⟩
              · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                · exact huv_ne h1.symm
                · exact hv_ne_uc h1
              · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
                · exact hne_vc h2
                · exact hv_ne_vc h1
        have huc_not : u_c ∉ (G.neighborFinset v).erase v_c := by
          rw [Finset.mem_erase, _root_.SimpleGraph.mem_neighborFinset]
          exact fun ⟨_, h⟩ ↦ hnot_adj_vuc h
        rw [hN, Finset.card_insert_of_notMem huc_not,
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hv_vc)]
        have := Finset.card_pos.mpr ⟨v_c, (G.mem_neighborFinset _ _).mpr hv_vc⟩
        omega
      · by_cases hwuc : w = u_c
        · rw [hwuc]
          have hN : G'.neighborFinset u_c = insert v ((G.neighborFinset u_c).erase u) := by
            ext z
            rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
              _root_.SimpleGraph.mem_neighborFinset, hG'_adj,
              ne_eq (a := s(_, _)), ne_eq (a := s(_, _)),
              Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
            constructor
            · rintro (⟨h1, h2, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
              · exact Or.inr ⟨fun h ↦ h2 (Or.inr ⟨rfl, h⟩), h1⟩
              · exact (hu_ne_uc h1.symm).elim
              · exact (huc_ne_vc h1).elim
              · exact (hv_ne_uc h1.symm).elim
              · exact Or.inl h2
            · rintro (hz | ⟨hne_u, hadj⟩)
              · rw [hz]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
              · refine Or.inl ⟨hadj, ?_, ?_⟩
                · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                  · exact hu_ne_uc h1.symm
                  · exact hne_u h2
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hv_ne_uc h1.symm
                  · exact huc_ne_vc h1
          have hv_not_er : v ∉ (G.neighborFinset u_c).erase u := by
            rw [Finset.mem_erase, _root_.SimpleGraph.mem_neighborFinset]
            exact fun ⟨_, h⟩ ↦ hnot_adj_vuc h.symm
          rw [hN, Finset.card_insert_of_notMem hv_not_er,
            Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hu_uc.symm)]
          have := Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset _ _).mpr hu_uc.symm⟩
          omega
        · by_cases hwvc : w = v_c
          · rw [hwvc]
            have hN : G'.neighborFinset v_c = insert u ((G.neighborFinset v_c).erase v) := by
              ext z
              rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_insert,
                Finset.mem_erase, _root_.SimpleGraph.mem_neighborFinset, hG'_adj,
                ne_eq (a := s(_, _)), ne_eq (a := s(_, _)),
                Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
              constructor
              · rintro (⟨h1, _, h3⟩ | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
                · exact Or.inr ⟨fun h ↦ h3 (Or.inr ⟨rfl, h⟩), h1⟩
                · exact (hu_ne_vc h1.symm).elim
                · exact Or.inl h2
                · exact (hv_ne_vc h1.symm).elim
                · exact (huc_ne_vc h1.symm).elim
              · rintro (hz | ⟨hne_v, hadj⟩)
                · rw [hz]; exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))
                · refine Or.inl ⟨hadj, ?_, ?_⟩
                  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                    · exact hu_ne_vc h1.symm
                    · exact huc_ne_vc h1.symm
                  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                    · exact hv_ne_vc h1.symm
                    · exact hne_v h2
            have hu_not_er : u ∉ (G.neighborFinset v_c).erase v := by
              rw [Finset.mem_erase, _root_.SimpleGraph.mem_neighborFinset]
              exact fun ⟨_, h⟩ ↦ hnot_adj_uvc h.symm
            rw [hN, Finset.card_insert_of_notMem hu_not_er,
              Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hv_vc.symm)]
            have := Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset _ _).mpr hv_vc.symm⟩
            omega
          · have hN : G'.neighborFinset w = G.neighborFinset w := by
              ext z
              rw [_root_.SimpleGraph.mem_neighborFinset, _root_.SimpleGraph.mem_neighborFinset,
                hG'_adj, ne_eq (a := s(_, _)), ne_eq (a := s(_, _)),
                Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff, Sym2.eq_iff]
              constructor
              · rintro (⟨h1, _, _⟩ | (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩))
                · exact h1
                · exact (hwu h1).elim
                · exact (hwvc h1).elim
                · exact (hwv h1).elim
                · exact (hwuc h1).elim
              · intro hadj
                refine Or.inl ⟨hadj, ?_, ?_⟩
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hwu h1
                  · exact hwuc h1
                · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                  · exact hwv h1
                  · exact hwvc h1
            rw [hN]
  have hG'_edges : G'.edgeFinset.card = G.edgeFinset.card := by
    have hsum_deg : ∑ w : V, G'.degree w = ∑ w : V, G.degree w :=
      Finset.sum_congr rfl fun w _ ↦ hG'_deg w
    have h2' : ∑ w : V, G'.degree w = 2 * G'.edgeFinset.card := by
      convert G'.sum_degrees_eq_twice_card_edges
    have h2 : ∑ w : V, G.degree w = 2 * G.edgeFinset.card := by
      convert G.sum_degrees_eq_twice_card_edges
    omega
  -- Paths in G inside A, inside B, or inside (A ∪ B)ᶜ lift to paths in G' of equal length
  have hwalk_A : ∀ {x y : V}, x ∈ A → y ∈ A →
      ∀ (p : G.Walk x y), p.IsPath →
        ∃ q : G'.Walk x y, q.IsPath ∧ q.length = p.length := by
    intro x y hxA hyA p hp
    -- First show all vertices of p lie in A (since A = bridgeReachSet u_c u, i.e., outside
    -- bridgeReachSet u u_c)
    have hsupA : ∀ z ∈ p.support, z ∈ A := by
      intro z hz
      have hnot_Ac := path_disjoint_bridgeReachSet hT hu_uc.symm
        (Set.disjoint_left.mp hbr_A_symm.disjoint_bridgeReachSet hxA)
        (Set.disjoint_left.mp hbr_A_symm.disjoint_bridgeReachSet hyA) p hp z hz
      by_contra hnotA
      exact hnot_Ac
        ((hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_A_symm z).mpr hnotA)
    have hlift : ∀ {a b : V} (w : G.Walk a b),
        (∀ z ∈ w.support, z ∈ A) →
        ∃ q : G'.Walk a b, q.support = w.support ∧ q.length = w.length := by
      intro a b w hsup
      induction w with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons x₁ x₂ _ hx₁₂ rest ih =>
        have hx₁A : x₁ ∈ A := hsup x₁ List.mem_cons_self
        have hx₂A : x₂ ∈ A :=
          hsup x₂ (List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support rest))
        have hadj' : G'.Adj x₁ x₂ := by
          rw [hG'_adj]
          refine Or.inl ⟨hx₁₂, ?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hu_not_A hx₁A
            · exact hu_not_A hx₂A
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hv_not_A hx₁A
            · exact hv_not_A hx₂A
        obtain ⟨q_r, hq_sup, hq_len⟩ := ih (fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))
        exact ⟨.cons hadj' q_r, by simp [hq_sup], by simp [hq_len]⟩
    obtain ⟨q, hq_sup, hq_len⟩ := hlift p hsupA
    exact ⟨q, _root_.SimpleGraph.Walk.IsPath.mk' (hq_sup ▸ hp.support_nodup), hq_len⟩
  have hwalk_B : ∀ {x y : V}, x ∈ B → y ∈ B →
      ∀ (p : G.Walk x y), p.IsPath →
        ∃ q : G'.Walk x y, q.IsPath ∧ q.length = p.length := by
    intro x y hxB hyB p hp
    have hsupB : ∀ z ∈ p.support, z ∈ B := by
      intro z hz
      have hnot_Bc := path_disjoint_bridgeReachSet hT hv_vc.symm
        (Set.disjoint_left.mp hbr_B_symm.disjoint_bridgeReachSet hxB)
        (Set.disjoint_left.mp hbr_B_symm.disjoint_bridgeReachSet hyB) p hp z hz
      by_contra hnotB
      exact hnot_Bc
        ((hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_B_symm z).mpr hnotB)
    have hlift : ∀ {a b : V} (w : G.Walk a b),
        (∀ z ∈ w.support, z ∈ B) →
        ∃ q : G'.Walk a b, q.support = w.support ∧ q.length = w.length := by
      intro a b w hsup
      induction w with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons x₁ x₂ _ hx₁₂ rest ih =>
        have hx₁B : x₁ ∈ B := hsup x₁ List.mem_cons_self
        have hx₂B : x₂ ∈ B :=
          hsup x₂ (List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support rest))
        have hadj' : G'.Adj x₁ x₂ := by
          rw [hG'_adj]
          refine Or.inl ⟨hx₁₂, ?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hu_not_B hx₁B
            · exact hu_not_B hx₂B
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact hv_not_B hx₁B
            · exact hv_not_B hx₂B
        obtain ⟨q_r, hq_sup, hq_len⟩ := ih (fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))
        exact ⟨.cons hadj' q_r, by simp [hq_sup], by simp [hq_len]⟩
    obtain ⟨q, hq_sup, hq_len⟩ := hlift p hsupB
    exact ⟨q, _root_.SimpleGraph.Walk.IsPath.mk' (hq_sup ▸ hp.support_nodup), hq_len⟩
  have hwalk_C : ∀ {x y : V}, x ∉ A → x ∉ B → y ∉ A → y ∉ B →
      ∀ (p : G.Walk x y), p.IsPath →
        ∃ q : G'.Walk x y, q.IsPath ∧ q.length = p.length := by
    intro x y hxA hxB hyA hyB p hp
    have hsupA : ∀ z ∈ p.support, z ∉ A := path_disjoint_bridgeReachSet hT hu_uc hxA hyA p hp
    have hsupB : ∀ z ∈ p.support, z ∉ B := path_disjoint_bridgeReachSet hT hv_vc hxB hyB p hp
    have hlift : ∀ {a b : V} (w : G.Walk a b),
        (∀ z ∈ w.support, z ∉ A ∧ z ∉ B) →
        ∃ q : G'.Walk a b, q.support = w.support ∧ q.length = w.length := by
      intro a b w hsup
      induction w with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons x₁ x₂ _ hx₁₂ rest ih =>
        obtain ⟨hx₁A, hx₁B⟩ := hsup x₁ List.mem_cons_self
        obtain ⟨hx₂A, hx₂B⟩ :=
          hsup x₂ (List.mem_cons_of_mem _ (_root_.SimpleGraph.Walk.start_mem_support rest))
        have hadj' : G'.Adj x₁ x₂ := by
          rw [hG'_adj]
          refine Or.inl ⟨hx₁₂, ?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hx₂A huc_in_A
            · exact hx₁A huc_in_A
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hx₂B hvc_in_B
            · exact hx₁B hvc_in_B
        obtain ⟨q_r, hq_sup, hq_len⟩ := ih (fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz))
        exact ⟨.cons hadj' q_r, by simp [hq_sup], by simp [hq_len]⟩
    obtain ⟨q, hq_sup, hq_len⟩ := hlift p (fun z hz ↦ ⟨hsupA z hz, hsupB z hz⟩)
    exact ⟨q, _root_.SimpleGraph.Walk.IsPath.mk' (hq_sup ▸ hp.support_nodup), hq_len⟩
  -- Prove G' is connected, hence G'.IsTree by isTree_iff_connected_and_card
  have hG'_uv_adj_A : G'.Adj v u_c := (hG'_adj v u_c).mpr (Or.inr (Or.inr rfl))
  have hG'_uv_adj_B : G'.Adj u v_c := (hG'_adj u v_c).mpr (Or.inr (Or.inl rfl))
  have hG'_conn : G'.Connected := by
    have hreach_u : ∀ z : V, G'.Reachable u z := by
      intro z
      by_cases hzA : z ∈ A
      · obtain ⟨p_uv, hp_uv, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u v
        obtain ⟨q_uv, _, _⟩ := hwalk_C hu_not_A hu_not_B hv_not_A hv_not_B p_uv hp_uv
        obtain ⟨p_z, hp_z, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u_c z
        obtain ⟨q_z, _, _⟩ := hwalk_A huc_in_A hzA p_z hp_z
        exact q_uv.reachable.trans (hG'_uv_adj_A.reachable.trans q_z.reachable)
      · by_cases hzB : z ∈ B
        · obtain ⟨p_z, hp_z, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 v_c z
          obtain ⟨q_z, _, _⟩ := hwalk_B hvc_in_B hzB p_z hp_z
          exact hG'_uv_adj_B.reachable.trans q_z.reachable
        · obtain ⟨p_z, hp_z, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 u z
          obtain ⟨q_z, _, _⟩ := hwalk_C hu_not_A hu_not_B hzA hzB p_z hp_z
          exact q_z.reachable
    exact { preconnected := fun x y ↦ (hreach_u x).symm.trans (hreach_u y),
            nonempty := hT.connected.nonempty }
  have hG'_tree : G'.IsTree := by
    refine (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hG'_conn, ?_⟩
    have hc' : Nat.card G'.edgeSet = G'.edgeFinset.card := by
      rw [← G'.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hc : Nat.card G.edgeSet = G.edgeFinset.card := by
      rw [← G.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc', hG'_edges, ← hc]
    exact (_root_.SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have hG'_deg_any : ∀ (w : V) (inst : Fintype (G'.neighborSet w)),
      @_root_.SimpleGraph.degree V G' w inst = G.degree w := fun w inst ↦
    (congrArg (@_root_.SimpleGraph.degree V G' w) (Subsingleton.elim inst _)).trans (hG'_deg w)
  have hG_deg_any : ∀ (w : V) (inst : Fintype (G.neighborSet w)),
      @_root_.SimpleGraph.degree V G w inst = G.degree w := fun w inst ↦
    congrArg (@_root_.SimpleGraph.degree V G w) (Subsingleton.elim inst _)
  have hG'_full : IsFullSteinerTopology G' :=
    ⟨hG'_tree, fun w ↦ by
      have hw := hfull.2 w
      rw [hG_deg_any w] at hw
      rw [hG'_deg_any w]
      exact hw⟩
  have hG'_leaves :
      ((by classical exact leafFinset G') : Finset V) = (by classical exact leafFinset G) := by
    ext w
    rw [mem_leafFinset_iff_degree_eq_one G' w, mem_leafFinset_iff_degree_eq_one G w,
      hG'_deg_any w, hG_deg_any w]
  -- Bridge reachability sets of s(v, u_c) and s(u, v_c) in G'
  have hG'_br_A : G'.bridgeReachSet u_c v = A := by
    refine tree_bridgeReachSet_eq_of_bdry hG'_tree hG'_uv_adj_A A huc_in_A hv_not_A ?_
    intro x hxA y hyA hxy'
    rcases (hG'_adj x y).mp hxy' with ⟨hG_xy, hne_u, _⟩ | heq1 | heq2
    · obtain ⟨rfl, rfl⟩ := hA_bdry x hxA y hyA hG_xy
      exact (hne_u (Sym2.eq_swap)).elim
    · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hu_not_A hxA).elim
      · exact (Set.disjoint_left.mp hdisj_AB hxA hvc_in_B).elim
    · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact (hv_not_A hxA).elim
      · exact ⟨rfl, rfl⟩
  have hG'_br_B : G'.bridgeReachSet v_c u = B := by
    refine tree_bridgeReachSet_eq_of_bdry hG'_tree hG'_uv_adj_B B hvc_in_B hu_not_B ?_
    intro x hxB y hyB hxy'
    rcases (hG'_adj x y).mp hxy' with ⟨hG_xy, _, hne_v⟩ | heq1 | heq2
    · obtain ⟨rfl, rfl⟩ := hB_bdry x hxB y hyB hG_xy
      exact (hne_v (Sym2.eq_swap)).elim
    · rcases Sym2.eq_iff.mp heq1 with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact (hu_not_B hxB).elim
      · exact ⟨rfl, rfl⟩
    · rcases Sym2.eq_iff.mp heq2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hv_not_B hxB).elim
      · exact (Set.disjoint_right.mp hdisj_AB hxB huc_in_A).elim
  -- Distance agreements inside A, B, and (A ∪ B)ᶜ
  have htree_path_len : ∀ {H : _root_.SimpleGraph V} (hH : H.IsTree) {x y : V}
      (r : H.Walk x y), r.IsPath → H.dist x y = r.length := by
    intro H hH x y r hr
    obtain ⟨_, _, huniq⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hH).2 x y
    have hr_eq : r = hH.uniquePath x y :=
      (huniq r hr).trans (huniq (hH.uniquePath x y) (hH.uniquePath_isPath x y)).symm
    rw [← hH.uniquePath_length_eq_dist x y, hr_eq]
  have hdist_A : ∀ x ∈ A, ∀ y ∈ A, G'.dist x y = G.dist x y := by
    intro x hxA y hyA
    obtain ⟨p, hp, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 x y
    obtain ⟨q, hq, hlen⟩ := hwalk_A hxA hyA p hp
    rw [htree_path_len hG'_tree q hq, htree_path_len hT p hp, hlen]
  have hdist_B : ∀ x ∈ B, ∀ y ∈ B, G'.dist x y = G.dist x y := by
    intro x hxB y hyB
    obtain ⟨p, hp, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 x y
    obtain ⟨q, hq, hlen⟩ := hwalk_B hxB hyB p hp
    rw [htree_path_len hG'_tree q hq, htree_path_len hT p hp, hlen]
  have hdist_C : ∀ x y : V, x ∉ A → x ∉ B → y ∉ A → y ∉ B → G'.dist x y = G.dist x y := by
    intro x y hxA hxB hyA hyB
    obtain ⟨p, hp, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 x y
    obtain ⟨q, hq, hlen⟩ := hwalk_C hxA hxB hyA hyB p hp
    rw [htree_path_len hG'_tree q hq, htree_path_len hT p hp, hlen]
  -- Cross-region distance identities
  have hbr'_A := hG'_tree.isBridge_of_adj hG'_uv_adj_A
  have hbr'_A_symm := hG'_tree.isBridge_of_adj hG'_uv_adj_A.symm
  have hbr'_B := hG'_tree.isBridge_of_adj hG'_uv_adj_B
  have hbr'_B_symm := hG'_tree.isBridge_of_adj hG'_uv_adj_B.symm
  have hdist_AC : ∀ x ∈ A, ∀ z : V, z ∉ A → z ∉ B →
      G.dist x z = G.dist x u_c + 1 + G.dist u z ∧
      G'.dist x z = G.dist x u_c + 1 + G.dist v z := by
    intro x hxA z hzA hzB
    have hz_in_G : z ∈ G.bridgeReachSet u u_c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_A_symm z).mpr hzA
    have hz_in_G' : z ∈ G'.bridgeReachSet v u_c :=
      (hG'_conn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr'_A_symm z).mpr
        (hG'_br_A ▸ hzA)
    refine ⟨?_, ?_⟩
    · have hd := hbr_A_symm.dist_eq_add_one_add_of_adj hu_uc.symm hxA hz_in_G
      omega
    · have hd :=
        hbr'_A_symm.dist_eq_add_one_add_of_adj hG'_uv_adj_A.symm (hG'_br_A ▸ hxA) hz_in_G'
      rw [hdist_A x hxA u_c huc_in_A, hdist_C v z hv_not_A hv_not_B hzA hzB] at hd
      omega
  have hdist_BC : ∀ y ∈ B, ∀ z : V, z ∉ A → z ∉ B →
      G.dist y z = G.dist y v_c + 1 + G.dist v z ∧
      G'.dist y z = G.dist y v_c + 1 + G.dist u z := by
    intro y hyB z hzA hzB
    have hz_in_G : z ∈ G.bridgeReachSet v v_c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_B_symm z).mpr hzB
    have hz_in_G' : z ∈ G'.bridgeReachSet u v_c :=
      (hG'_conn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr'_B_symm z).mpr
        (hG'_br_B ▸ hzB)
    refine ⟨?_, ?_⟩
    · have hd := hbr_B_symm.dist_eq_add_one_add_of_adj hv_vc.symm hyB hz_in_G
      omega
    · have hd :=
        hbr'_B_symm.dist_eq_add_one_add_of_adj hG'_uv_adj_B.symm (hG'_br_B ▸ hyB) hz_in_G'
      rw [hdist_B y hyB v_c hvc_in_B, hdist_C u z hu_not_A hu_not_B hzA hzB] at hd
      omega
  have hdist_AB : ∀ x ∈ A, ∀ y ∈ B, G'.dist x y = G.dist x y := by
    intro x hxA y hyB
    have hy_not_A : y ∉ A := Set.disjoint_right.mp hdisj_AB hyB
    have hy_in_G : y ∈ G.bridgeReachSet u u_c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_A_symm y).mpr hy_not_A
    have hu_in_G : u ∈ G.bridgeReachSet v v_c :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_B_symm u).mpr hu_not_B
    have hd1 := hbr_A_symm.dist_eq_add_one_add_of_adj hu_uc.symm hxA hy_in_G
    have hd2 := hbr_B.dist_eq_add_one_add_of_adj hv_vc hu_in_G hyB
    have hy_in_G' : y ∈ G'.bridgeReachSet v u_c :=
      (hG'_conn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr'_A_symm y).mpr
        (hG'_br_A ▸ hy_not_A)
    have hv_in_G' : v ∈ G'.bridgeReachSet u v_c :=
      (hG'_conn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr'_B_symm v).mpr
        (hG'_br_B ▸ hv_not_B)
    have hd1' :=
      hbr'_A_symm.dist_eq_add_one_add_of_adj hG'_uv_adj_A.symm (hG'_br_A ▸ hxA) hy_in_G'
    have hd2' := hbr'_B.dist_eq_add_one_add_of_adj hG'_uv_adj_B hv_in_G' (hG'_br_B ▸ hyB)
    rw [hdist_A x hxA u_c huc_in_A] at hd1'
    rw [hdist_C v u hv_not_A hv_not_B hu_not_A hu_not_B,
      show G.dist v u = G.dist u v from G.dist_comm,
      hdist_B v_c hvc_in_B y hyB] at hd2'
    omega
  -- Evaluate 2 * (G.terminalWienerIndex - G'.terminalWienerIndex) in ℤ
  refine ⟨G', hG'_full, hG'_leaves, ?_⟩
  let L := leafFinset G
  let LA := L.filter (· ∈ A)
  let LB := L.filter (· ∈ B)
  let LC := L.filter fun z ↦ z ∉ A ∧ z ∉ B
  have hLA_card : LA.card = leafBranchCount G u_c u := by
    have : (LA : Set V) = leafSet G ∩ A := by ext z; simp [LA, L, mem_leafFinset]
    rw [leafBranchCount_eq_ncard, ← this, Set.ncard_coe_finset]
  have hLB_card : LB.card = leafBranchCount G v_c v := by
    have : (LB : Set V) = leafSet G ∩ B := by ext z; simp [LB, L, mem_leafFinset]
    rw [leafBranchCount_eq_ncard, ← this, Set.ncard_coe_finset]
  have hL_part : L = LA ∪ LB ∪ LC := by
    ext z
    simp only [LA, LB, LC, Finset.mem_union, Finset.mem_filter]
    by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> tauto
  have hdisj_LA_LB : Disjoint LA LB := Finset.disjoint_left.mpr fun z h1 h2 ↦
    Set.disjoint_left.mp hdisj_AB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj_LAB_LC : Disjoint (LA ∪ LB) LC := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    rcases Finset.mem_union.mp h1 with hA | hB
    · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hA).2
    · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hB).2
  have hpointwise : ∀ x ∈ L, ∀ y ∈ L,
      ((G.dist x y : ℤ) - (G'.dist x y : ℤ)) =
        (if x ∈ LA ∧ y ∈ LC then (G.dist u y : ℤ) - (G.dist v y : ℤ) else 0) +
        (if x ∈ LC ∧ y ∈ LA then (G.dist u x : ℤ) - (G.dist v x : ℤ) else 0) +
        (if x ∈ LB ∧ y ∈ LC then (G.dist v y : ℤ) - (G.dist u y : ℤ) else 0) +
        (if x ∈ LC ∧ y ∈ LB then (G.dist v x : ℤ) - (G.dist u x : ℤ) else 0) := by
    intro x hxL y hyL
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Set.disjoint_left.mp hdisj_AB hxA
      have hxLA : x ∈ LA := Finset.mem_filter.mpr ⟨hxL, hxA⟩
      have hxLB : x ∉ LB := fun h ↦ hxB (Finset.mem_filter.mp h).2
      have hxLC : x ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.1 hxA
      by_cases hyA : y ∈ A
      · have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.1 hyA
        simp [hxLA, hxLB, hxLC, hyLC, hdist_A x hxA y hyA]
      · by_cases hyB : y ∈ B
        · have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.2 hyB
          simp [hxLA, hxLB, hxLC, hyLC, hdist_AB x hxA y hyB]
        · have hyLC : y ∈ LC := Finset.mem_filter.mpr ⟨hyL, hyA, hyB⟩
          obtain ⟨h1, h2⟩ := hdist_AC x hxA y hyA hyB
          simp only [hxLA, hxLB, hxLC, hyLC, and_self, false_and, ↓reduceIte, add_zero]
          omega
    · by_cases hxB : x ∈ B
      · have hxLA : x ∉ LA := fun h ↦ hxA (Finset.mem_filter.mp h).2
        have hxLB : x ∈ LB := Finset.mem_filter.mpr ⟨hxL, hxB⟩
        have hxLC : x ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.2 hxB
        by_cases hyA : y ∈ A
        · have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.1 hyA
          have hd : G'.dist x y = G.dist x y := by
            rw [G'.dist_comm, G.dist_comm, hdist_AB y hyA x hxB]
          simp [hxLA, hxLB, hxLC, hyLC, hd]
        · by_cases hyB : y ∈ B
          · have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.2 hyB
            simp [hxLA, hxLB, hxLC, hyLC, hdist_B x hxB y hyB]
          · have hyLC : y ∈ LC := Finset.mem_filter.mpr ⟨hyL, hyA, hyB⟩
            obtain ⟨h1, h2⟩ := hdist_BC x hxB y hyA hyB
            simp only [hxLA, hxLB, hxLC, hyLC, and_self, false_and, ↓reduceIte, zero_add, add_zero]
            omega
      · have hxLA : x ∉ LA := fun h ↦ hxA (Finset.mem_filter.mp h).2
        have hxLB : x ∉ LB := fun h ↦ hxB (Finset.mem_filter.mp h).2
        have hxLC : x ∈ LC := Finset.mem_filter.mpr ⟨hxL, hxA, hxB⟩
        by_cases hyA : y ∈ A
        · have hyB : y ∉ B := Set.disjoint_left.mp hdisj_AB hyA
          have hyLA : y ∈ LA := Finset.mem_filter.mpr ⟨hyL, hyA⟩
          have hyLB : y ∉ LB := fun h ↦ hyB (Finset.mem_filter.mp h).2
          have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.1 hyA
          obtain ⟨h1, h2⟩ := hdist_AC y hyA x hxA hxB
          rw [show G.dist x y = G.dist y x from G.dist_comm,
            show G'.dist x y = G'.dist y x from G'.dist_comm]
          simp only [hxLA, hxLB, hxLC, hyLA, hyLB, hyLC, and_self, and_false,
            ↓reduceIte, zero_add, add_zero]
          omega
        · by_cases hyB : y ∈ B
          · have hyLA : y ∉ LA := fun h ↦ hyA (Finset.mem_filter.mp h).2
            have hyLB : y ∈ LB := Finset.mem_filter.mpr ⟨hyL, hyB⟩
            have hyLC : y ∉ LC := fun h ↦ (Finset.mem_filter.mp h).2.2 hyB
            obtain ⟨h1, h2⟩ := hdist_BC y hyB x hxA hxB
            rw [show G.dist x y = G.dist y x from G.dist_comm,
              show G'.dist x y = G'.dist y x from G'.dist_comm]
            simp only [hxLA, hxLB, hxLC, hyLA, hyLB, hyLC, and_self, and_false,
              ↓reduceIte, zero_add]
            omega
          · have hyLA : y ∉ LA := fun h ↦ hyA (Finset.mem_filter.mp h).2
            have hyLB : y ∉ LB := fun h ↦ hyB (Finset.mem_filter.mp h).2
            simp [hxLA, hxLB, hyLA, hyLB, hdist_C x y hxA hxB hyA hyB]
  -- Sum over x, y ∈ L and divide by 2
  have h2eq : (2 : ℤ) * ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G' : ℤ)) =
      (2 : ℤ) * (((leafBranchCount G u_c u : ℤ) - (leafBranchCount G v_c v : ℤ)) *
        ∑ z ∈ LC, ((G.dist u z : ℤ) - (G.dist v z : ℤ))) := by
    have h2G : (2 : ℤ) * (terminalWienerIndex G : ℤ) =
        ∑ x ∈ L, ∑ y ∈ L, (G.dist x y : ℤ) := by
      exact_mod_cast two_mul_terminalWienerIndex_eq_sum G
    have h2G' : (2 : ℤ) * (terminalWienerIndex G' : ℤ) =
        ∑ x ∈ L, ∑ y ∈ L, (G'.dist x y : ℤ) := by
      have h := two_mul_terminalWienerIndex_eq_sum G'
      rw [hG'_leaves] at h
      exact_mod_cast h
    have hdiff : (2 : ℤ) * ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G' : ℤ)) =
        ∑ x ∈ L, ∑ y ∈ L, ((G.dist x y : ℤ) - (G'.dist x y : ℤ)) := by
      rw [mul_sub, h2G, h2G', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
    have hblock1 : ∀ (P Q : Finset V) (f : V → ℤ), P ⊆ L → Q ⊆ L →
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ P ∧ y ∈ Q then f y else 0) =
          (P.card : ℤ) * ∑ y ∈ Q, f y := by
      intro P Q f hP hQ
      have hinner : ∀ x ∈ L,
          (∑ y ∈ L, if x ∈ P ∧ y ∈ Q then f y else 0) =
            if x ∈ P then ∑ y ∈ Q, f y else 0 := by
        intro x _
        by_cases hxP : x ∈ P
        · simp only [hxP, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ]
        · simp [hxP]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hP, Finset.sum_const, nsmul_eq_mul]
    have hblock2 : ∀ (P Q : Finset V) (f : V → ℤ), P ⊆ L → Q ⊆ L →
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ Q ∧ y ∈ P then f x else 0) =
          (P.card : ℤ) * ∑ x ∈ Q, f x := by
      intro P Q f hP hQ
      rw [Finset.sum_comm]
      simpa [and_comm] using hblock1 P Q f hP hQ
    rw [hdiff]
    have hsum_eq : (∑ x ∈ L, ∑ y ∈ L, ((G.dist x y : ℤ) - (G'.dist x y : ℤ))) =
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ LA ∧ y ∈ LC then (G.dist u y : ℤ) - (G.dist v y : ℤ) else 0) +
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ LC ∧ y ∈ LA then (G.dist u x : ℤ) - (G.dist v x : ℤ) else 0) +
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ LB ∧ y ∈ LC then (G.dist v y : ℤ) - (G.dist u y : ℤ) else 0) +
        (∑ x ∈ L, ∑ y ∈ L, if x ∈ LC ∧ y ∈ LB then (G.dist v x : ℤ) - (G.dist u x : ℤ) else 0) := by
      calc (∑ x ∈ L, ∑ y ∈ L, ((G.dist x y : ℤ) - (G'.dist x y : ℤ)))
          = ∑ x ∈ L, ∑ y ∈ L,
              ((if x ∈ LA ∧ y ∈ LC then (G.dist u y : ℤ) - (G.dist v y : ℤ) else 0) +
               (if x ∈ LC ∧ y ∈ LA then (G.dist u x : ℤ) - (G.dist v x : ℤ) else 0) +
               (if x ∈ LB ∧ y ∈ LC then (G.dist v y : ℤ) - (G.dist u y : ℤ) else 0) +
               (if x ∈ LC ∧ y ∈ LB then (G.dist v x : ℤ) - (G.dist u x : ℤ) else 0)) :=
            Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hpointwise x hx y hy
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hsum_eq,
      hblock1 LA LC _ (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      hblock2 LA LC _ (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      hblock1 LB LC _ (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      hblock2 LB LC _ (Finset.filter_subset _ _) (Finset.filter_subset _ _),
      hLA_card, hLB_card]
    have hneg_sum : (∑ z ∈ LC, ((G.dist v z : ℤ) - (G.dist u z : ℤ))) =
        -(∑ z ∈ LC, ((G.dist u z : ℤ) - (G.dist v z : ℤ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hneg_sum]
    ring
  linarith

/-- **Székely–Wang–Wu Branch-Swap Descent**: if `G` is a full Steiner topology that is not
semi-regular, there exists a full Steiner topology `G'` on the same vertex type `V` with the same
number of leaves and strictly smaller `terminalWienerIndex`. -/
theorem exists_smaller_terminalWienerIndex_of_not_semiRegular {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) (hnot : ¬ IsSemiRegularTree G) :
    ∃ G' : _root_.SimpleGraph V,
      IsFullSteinerTopology G' ∧
      ((by classical exact (leafFinset G').card) : ℕ) = (by classical exact (leafFinset G).card) ∧
      terminalWienerIndex G' < terminalWienerIndex G := by
  classical
  have hex_pair : ∃ u v : V, u ≠ v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ¬ IsSemiRegularPair G u v := by
    by_contra! hall
    exact hnot ⟨hfull, hall⟩
  obtain ⟨u, v, huv_ne, hdu, hdv, hnot_sr⟩ := hex_pair
  have hT := hfull.1
  -- Extract the two off-path neighbors at u and at v
  have hex_off : ∀ (a b : V), a ≠ b → G.degree a = 3 →
      ∃ a₀ a₁ a₂ : V, G.Adj a a₀ ∧ b ∈ G.bridgeReachSet a₀ a ∧
        a₁ ≠ a₂ ∧ offPathNeighbors G a b = {a₁, a₂} ∧
        Disjoint (G.bridgeReachSet a₁ a) (G.bridgeReachSet a₂ a) ∧
        (∀ z ∈ G.bridgeReachSet a₁ a, G.dist b z = G.dist b a + G.dist a z) ∧
        (∀ z ∈ G.bridgeReachSet a₂ a, G.dist b z = G.dist b a + G.dist a z) := by
    intro a b hab hda
    obtain ⟨p, hp, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp hT).2 a b
    cases p with
    | nil => exact (hab rfl).elim
    | @cons _ a₀ _ ha₀ rest =>
      have ha_not_rest : a ∉ rest.support :=
        ((_root_.SimpleGraph.Walk.cons_isPath_iff ha₀ rest).mp hp).2
      have hb_in_a₀ : b ∈ G.bridgeReachSet a₀ a :=
        ⟨rest.toDeleteEdges {s(a₀, a)} fun e he hsingle ↦ by
          rw [Set.mem_singleton_iff, Sym2.eq_swap] at hsingle
          exact ha_not_rest (_root_.SimpleGraph.Walk.fst_mem_support_of_mem_edges rest
            (hsingle ▸ he))⟩
      have hcard_er : ((G.neighborFinset a).erase a₀).card = 2 := by
        have h3 : (G.neighborFinset a).card = 3 := by
          rwa [_root_.SimpleGraph.card_neighborFinset_eq_degree]
        have := Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr ha₀)
        omega
      obtain ⟨c₁, c₂, hc₁₂, her_eq⟩ := Finset.card_eq_two.mp hcard_er
      have hc₁_er : c₁ ∈ (G.neighborFinset a).erase a₀ :=
        her_eq ▸ Finset.mem_insert_self c₁ {c₂}
      have hc₂_er : c₂ ∈ (G.neighborFinset a).erase a₀ :=
        her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂)
      have hac₁ : G.Adj a c₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₁_er).2
      have hac₂ : G.Adj a c₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hc₂_er).2
      have hc₁₀ : c₁ ≠ a₀ := (Finset.mem_erase.mp hc₁_er).1
      have hc₂₀ : c₂ ≠ a₀ := (Finset.mem_erase.mp hc₂_er).1
      have hdisj₁₀ : Disjoint (G.bridgeReachSet c₁ a) (G.bridgeReachSet a₀ a) :=
        hT.pairwise_disjoint_bridgeReachSet_neighborSet a
          (i := ⟨c₁, hac₁⟩) (j := ⟨a₀, ha₀⟩) (fun h ↦ hc₁₀ (congrArg Subtype.val h))
      have hdisj₂₀ : Disjoint (G.bridgeReachSet c₂ a) (G.bridgeReachSet a₀ a) :=
        hT.pairwise_disjoint_bridgeReachSet_neighborSet a
          (i := ⟨c₂, hac₂⟩) (j := ⟨a₀, ha₀⟩) (fun h ↦ hc₂₀ (congrArg Subtype.val h))
      have hdisj₁₂ : Disjoint (G.bridgeReachSet c₁ a) (G.bridgeReachSet c₂ a) :=
        hT.pairwise_disjoint_bridgeReachSet_neighborSet a
          (i := ⟨c₁, hac₁⟩) (j := ⟨c₂, hac₂⟩) (fun h ↦ hc₁₂ (congrArg Subtype.val h))
      have hoff_eq : offPathNeighbors G a b = {c₁, c₂} := by
        ext w
        simp only [mem_offPathNeighbors, ← G.mem_neighborFinset]
        rcases eq_or_ne w a₀ with rfl | hwa₀
        · simp [(G.mem_neighborFinset _ _).mpr ha₀, hb_in_a₀, hc₁₀.symm, hc₂₀.symm]
        · have hw_er_iff : w ∈ G.neighborFinset a ↔ w ∈ (G.neighborFinset a).erase a₀ := by
            simp [hwa₀]
          rw [hw_er_iff, her_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, _⟩ <;> simp
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, fun h ↦ Set.disjoint_right.mp hdisj₁₀ hb_in_a₀ h⟩
            · exact ⟨Or.inr rfl, fun h ↦ Set.disjoint_right.mp hdisj₂₀ hb_in_a₀ h⟩
      have hdist_branch : ∀ c : V, G.Adj a c → Disjoint (G.bridgeReachSet c a)
          (G.bridgeReachSet a₀ a) →
          ∀ z ∈ G.bridgeReachSet c a, G.dist b z = G.dist b a + G.dist a z := by
        intro c hac hdisj_c z hz
        have hbr_c := hT.isBridge_of_adj hac
        have hbr_c_symm := hT.isBridge_of_adj hac.symm
        have hb_not_c : b ∉ G.bridgeReachSet c a :=
          Set.disjoint_right.mp hdisj_c hb_in_a₀
        have hb_in_ac : b ∈ G.bridgeReachSet a c :=
          (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_c_symm b).mpr hb_not_c
        have hd1 := hbr_c.dist_eq_add_one_add_of_adj hac hb_in_ac hz
        have ha_in_ac : a ∈ G.bridgeReachSet a c := G.self_mem_bridgeReachSet a c
        have hd2 := hbr_c.dist_eq_add_one_add_of_adj hac ha_in_ac hz
        rw [G.dist_self] at hd2
        omega
      refine ⟨a₀, ?_⟩
      by_cases hord : leafBranchCount G c₁ a ≤ leafBranchCount G c₂ a
      · exact ⟨c₁, c₂, ha₀, hb_in_a₀, hc₁₂, hoff_eq, hdisj₁₂,
          hdist_branch c₁ hac₁ hdisj₁₀, hdist_branch c₂ hac₂ hdisj₂₀⟩
      · exact ⟨c₂, c₁, ha₀, hb_in_a₀, hc₁₂.symm, by rw [hoff_eq, Set.pair_comm], hdisj₁₂.symm,
          hdist_branch c₂ hac₂ hdisj₂₀, hdist_branch c₁ hac₁ hdisj₁₀⟩
  obtain ⟨u₀, u₁_raw, u₂_raw, _, _, hu₁₂_raw, hu_off_raw, hdisj_u_raw, hdu₁_raw, hdu₂_raw⟩ :=
    hex_off u v huv_ne hdu
  obtain ⟨v₀, v₁_raw, v₂_raw, _, _, hv₁₂_raw, hv_off_raw, hdisj_v_raw, hdv₁_raw, hdv₂_raw⟩ :=
    hex_off v u huv_ne.symm hdv
  -- Order (u₁, u₂) so a₁ ≤ a₂ and (v₁, v₂) so b₁ ≤ b₂
  let u₁ : V :=
    if leafBranchCount G u₁_raw u ≤ leafBranchCount G u₂_raw u then u₁_raw else u₂_raw
  let u₂ : V :=
    if leafBranchCount G u₁_raw u ≤ leafBranchCount G u₂_raw u then u₂_raw else u₁_raw
  let v₁ : V :=
    if leafBranchCount G v₁_raw v ≤ leafBranchCount G v₂_raw v then v₁_raw else v₂_raw
  let v₂ : V :=
    if leafBranchCount G v₁_raw v ≤ leafBranchCount G v₂_raw v then v₂_raw else v₁_raw
  have hu_props : u₁ ≠ u₂ ∧ offPathNeighbors G u v = {u₁, u₂} ∧
      leafBranchCount G u₁ u ≤ leafBranchCount G u₂ u ∧
      Disjoint (G.bridgeReachSet u₁ u) (G.bridgeReachSet u₂ u) ∧
      (∀ z ∈ G.bridgeReachSet u₁ u, G.dist v z = G.dist v u + G.dist u z) ∧
      (∀ z ∈ G.bridgeReachSet u₂ u, G.dist v z = G.dist v u + G.dist u z) := by
    dsimp only [u₁, u₂]
    split_ifs with h
    · exact ⟨hu₁₂_raw, hu_off_raw, h, hdisj_u_raw, hdu₁_raw, hdu₂_raw⟩
    · exact ⟨hu₁₂_raw.symm, by rw [hu_off_raw, Set.pair_comm], by omega, hdisj_u_raw.symm,
        hdu₂_raw, hdu₁_raw⟩
  have hv_props : v₁ ≠ v₂ ∧ offPathNeighbors G v u = {v₁, v₂} ∧
      leafBranchCount G v₁ v ≤ leafBranchCount G v₂ v ∧
      Disjoint (G.bridgeReachSet v₁ v) (G.bridgeReachSet v₂ v) ∧
      (∀ z ∈ G.bridgeReachSet v₁ v, G.dist u z = G.dist u v + G.dist v z) ∧
      (∀ z ∈ G.bridgeReachSet v₂ v, G.dist u z = G.dist u v + G.dist v z) := by
    dsimp only [v₁, v₂]
    split_ifs with h
    · exact ⟨hv₁₂_raw, hv_off_raw, h, hdisj_v_raw, hdv₁_raw, hdv₂_raw⟩
    · exact ⟨hv₁₂_raw.symm, by rw [hv_off_raw, Set.pair_comm], by omega, hdisj_v_raw.symm,
        hdv₂_raw, hdv₁_raw⟩
  obtain ⟨_, hu_off, ha₁₂_le, hdisj_A₁₂, hdist_v_A₁, hdist_v_A₂⟩ := hu_props
  obtain ⟨_, hv_off, hb₁₂_le, hdisj_B₁₂, hdist_u_B₁, hdist_u_B₂⟩ := hv_props
  let a₁ := leafBranchCount G u₁ u
  let a₂ := leafBranchCount G u₂ u
  let b₁ := leafBranchCount G v₁ v
  let b₂ := leafBranchCount G v₂ v
  rw [isSemiRegularPair_iff_min_ge_max hu_off hv_off, max_eq_right ha₁₂_le, min_eq_left ha₁₂_le,
    max_eq_right hb₁₂_le, min_eq_left hb₁₂_le, not_or] at hnot_sr
  change ¬ (a₂ ≤ b₁) ∧ ¬ (b₂ ≤ a₁) at hnot_sr
  have hb₁_lt_a₂ : b₁ < a₂ := Nat.lt_of_not_ge hnot_sr.1
  have ha₁_lt_b₂ : a₁ < b₂ := Nat.lt_of_not_ge hnot_sr.2
  have hu₁_mem : u₁ ∈ offPathNeighbors G u v := hu_off ▸ Set.mem_insert u₁ {u₂}
  have hu₂_mem : u₂ ∈ offPathNeighbors G u v :=
    hu_off ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton u₂)
  have hv₁_mem : v₁ ∈ offPathNeighbors G v u := hv_off ▸ Set.mem_insert v₁ {v₂}
  have hv₂_mem : v₂ ∈ offPathNeighbors G v u :=
    hv_off ▸ Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂)
  -- Swap 1: exchange (u, u₂) and (v, v₁); Swap 2: exchange (u, u₁) and (v, v₂)
  obtain ⟨G₁, hG₁_full, hG₁_leaves, hdiff₁⟩ :=
    branch_swap_wiener_diff hfull huv_ne hu₂_mem hv₁_mem
  obtain ⟨G₂, hG₂_full, hG₂_leaves, hdiff₂⟩ :=
    branch_swap_wiener_diff hfull huv_ne hu₁_mem hv₂_mem
  let A₁ := G.bridgeReachSet u₁ u
  let A₂ := G.bridgeReachSet u₂ u
  let B₁ := G.bridgeReachSet v₁ v
  let B₂ := G.bridgeReachSet v₂ v
  -- Note every A_i is disjoint from every B_j because on z ∈ A_i ∩ B_j,
  -- d(v, z) = d(v, u) + d(u, z) and d(u, z) = d(u, v) + d(v, z), contradicting d(u, v) > 0!
  have hm_pos : 0 < G.dist u v := hT.connected.pos_dist_of_ne huv_ne
  have hdisj_AB_all : ∀ {i_A j_B : Set V},
      (∀ z ∈ i_A, G.dist v z = G.dist v u + G.dist u z) →
      (∀ z ∈ j_B, G.dist u z = G.dist u v + G.dist v z) →
      Disjoint i_A j_B := by
    intro i_A j_B hA hB
    refine Set.disjoint_left.mpr fun z hzA hzB ↦ ?_
    have h1 := hA z hzA
    have h2 := hB z hzB
    rw [show G.dist v u = G.dist u v from G.dist_comm] at h1
    omega
  have hdisj_A₁B₁ := hdisj_AB_all hdist_v_A₁ hdist_u_B₁
  have hdisj_A₁B₂ := hdisj_AB_all hdist_v_A₁ hdist_u_B₂
  have hdisj_A₂B₁ := hdisj_AB_all hdist_v_A₂ hdist_u_B₁
  have hdisj_A₂B₂ := hdisj_AB_all hdist_v_A₂ hdist_u_B₂
  let L := leafFinset G
  let LA₁ := L.filter (· ∈ A₁)
  let LA₂ := L.filter (· ∈ A₂)
  let LB₁ := L.filter (· ∈ B₁)
  let LB₂ := L.filter (· ∈ B₂)
  let Lmid := L.filter fun z ↦ z ∉ A₁ ∧ z ∉ A₂ ∧ z ∉ B₁ ∧ z ∉ B₂
  let LC₁ := L.filter fun z ↦ z ∉ A₂ ∧ z ∉ B₁
  let LC₂ := L.filter fun z ↦ z ∉ A₁ ∧ z ∉ B₂
  have hLC₁_eq : LC₁ = LA₁ ∪ LB₂ ∪ Lmid := by
    ext z
    simp only [LC₁, LA₁, LB₂, Lmid, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hzL, hnA₂, hnB₁⟩
      by_cases hzA₁ : z ∈ A₁
      · exact Or.inl (Or.inl ⟨hzL, hzA₁⟩)
      · by_cases hzB₂ : z ∈ B₂
        · exact Or.inl (Or.inr ⟨hzL, hzB₂⟩)
        · exact Or.inr ⟨hzL, hzA₁, hnA₂, hnB₁, hzB₂⟩
    · rintro ((⟨hzL, hzA₁⟩ | ⟨hzL, hzB₂⟩) | ⟨hzL, _, hnA₂, hnB₁, _⟩)
      · exact ⟨hzL, Set.disjoint_left.mp hdisj_A₁₂ hzA₁, Set.disjoint_left.mp hdisj_A₁B₁ hzA₁⟩
      · exact ⟨hzL, Set.disjoint_right.mp hdisj_A₂B₂ hzB₂, Set.disjoint_right.mp hdisj_B₁₂ hzB₂⟩
      · exact ⟨hzL, hnA₂, hnB₁⟩
  have hLC₂_eq : LC₂ = LA₂ ∪ LB₁ ∪ Lmid := by
    ext z
    simp only [LC₂, LA₂, LB₁, Lmid, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hzL, hnA₁, hnB₂⟩
      by_cases hzA₂ : z ∈ A₂
      · exact Or.inl (Or.inl ⟨hzL, hzA₂⟩)
      · by_cases hzB₁ : z ∈ B₁
        · exact Or.inl (Or.inr ⟨hzL, hzB₁⟩)
        · exact Or.inr ⟨hzL, hnA₁, hzA₂, hzB₁, hnB₂⟩
    · rintro ((⟨hzL, hzA₂⟩ | ⟨hzL, hzB₁⟩) | ⟨hzL, hnA₁, _, _, hnB₂⟩)
      · exact ⟨hzL, Set.disjoint_right.mp hdisj_A₁₂ hzA₂, Set.disjoint_left.mp hdisj_A₂B₂ hzA₂⟩
      · exact ⟨hzL, Set.disjoint_right.mp hdisj_A₁B₁ hzB₁, Set.disjoint_left.mp hdisj_B₁₂ hzB₁⟩
      · exact ⟨hzL, hnA₁, hnB₂⟩
  have hLA₁_card : LA₁.card = a₁ := by
    have : (LA₁ : Set V) = leafSet G ∩ A₁ := by ext z; simp [LA₁, L, mem_leafFinset]
    rw [show a₁ = leafBranchCount G u₁ u from rfl, leafBranchCount_eq_ncard, ← this,
      Set.ncard_coe_finset]
  have hLA₂_card : LA₂.card = a₂ := by
    have : (LA₂ : Set V) = leafSet G ∩ A₂ := by ext z; simp [LA₂, L, mem_leafFinset]
    rw [show a₂ = leafBranchCount G u₂ u from rfl, leafBranchCount_eq_ncard, ← this,
      Set.ncard_coe_finset]
  have hLB₁_card : LB₁.card = b₁ := by
    have : (LB₁ : Set V) = leafSet G ∩ B₁ := by ext z; simp [LB₁, L, mem_leafFinset]
    rw [show b₁ = leafBranchCount G v₁ v from rfl, leafBranchCount_eq_ncard, ← this,
      Set.ncard_coe_finset]
  have hLB₂_card : LB₂.card = b₂ := by
    have : (LB₂ : Set V) = leafSet G ∩ B₂ := by ext z; simp [LB₂, L, mem_leafFinset]
    rw [show b₂ = leafBranchCount G v₂ v from rfl, leafBranchCount_eq_ncard, ← this,
      Set.ncard_coe_finset]
  let f (z : V) : ℤ := (G.dist u z : ℤ) - (G.dist v z : ℤ)
  let m : ℤ := G.dist u v
  have hsum_LC₁ : ∑ z ∈ LC₁, f z = -(a₁ : ℤ) * m + (b₂ : ℤ) * m + ∑ z ∈ Lmid, f z := by
    have hd1 : Disjoint LA₁ LB₂ := Finset.disjoint_left.mpr fun z h1 h2 ↦
      Set.disjoint_left.mp hdisj_A₁B₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (LA₁ ∪ LB₂) Lmid := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hA | hB
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp hA).2
      · exact (Finset.mem_filter.mp h2).2.2.2.2 (Finset.mem_filter.mp hB).2
    rw [hLC₁_eq, Finset.sum_union hd2, Finset.sum_union hd1]
    have hsA : ∑ z ∈ LA₁, f z = -(a₁ : ℤ) * m := by
      have hcongr : ∀ z ∈ LA₁, f z = -m := fun z hz ↦ by
        have h := hdist_v_A₁ z (Finset.mem_filter.mp hz).2
        rw [show G.dist v u = G.dist u v from G.dist_comm] at h
        dsimp [f, m]; omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hLA₁_card, nsmul_eq_mul]
      ring
    have hsB : ∑ z ∈ LB₂, f z = (b₂ : ℤ) * m := by
      have hcongr : ∀ z ∈ LB₂, f z = m := fun z hz ↦ by
        have h := hdist_u_B₂ z (Finset.mem_filter.mp hz).2
        dsimp [f, m]; omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hLB₂_card, nsmul_eq_mul]
    rw [hsA, hsB]
  have hsum_LC₂ : ∑ z ∈ LC₂, f z = -(a₂ : ℤ) * m + (b₁ : ℤ) * m + ∑ z ∈ Lmid, f z := by
    have hd1 : Disjoint LA₂ LB₁ := Finset.disjoint_left.mpr fun z h1 h2 ↦
      Set.disjoint_left.mp hdisj_A₂B₁ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd2 : Disjoint (LA₂ ∪ LB₁) Lmid := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hA | hB
      · exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp hA).2
      · exact (Finset.mem_filter.mp h2).2.2.2.1 (Finset.mem_filter.mp hB).2
    rw [hLC₂_eq, Finset.sum_union hd2, Finset.sum_union hd1]
    have hsA : ∑ z ∈ LA₂, f z = -(a₂ : ℤ) * m := by
      have hcongr : ∀ z ∈ LA₂, f z = -m := fun z hz ↦ by
        have h := hdist_v_A₂ z (Finset.mem_filter.mp hz).2
        rw [show G.dist v u = G.dist u v from G.dist_comm] at h
        dsimp [f, m]; omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hLA₂_card, nsmul_eq_mul]
      ring
    have hsB : ∑ z ∈ LB₁, f z = (b₁ : ℤ) * m := by
      have hcongr : ∀ z ∈ LB₁, f z = m := fun z hz ↦ by
        have h := hdist_u_B₁ z (Finset.mem_filter.mp hz).2
        dsimp [f, m]; omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hLB₁_card, nsmul_eq_mul]
    rw [hsA, hsB]
  change ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₁ : ℤ)) =
    ((a₂ : ℤ) - (b₁ : ℤ)) * ∑ z ∈ LC₁, f z at hdiff₁
  change ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₂ : ℤ)) =
    ((a₁ : ℤ) - (b₂ : ℤ)) * ∑ z ∈ LC₂, f z at hdiff₂
  have hlin_comb :
      ((b₂ : ℤ) - (a₁ : ℤ)) * ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₁ : ℤ)) +
      ((a₂ : ℤ) - (b₁ : ℤ)) * ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₂ : ℤ)) =
      m * ((a₂ : ℤ) - (b₁ : ℤ)) * ((b₂ : ℤ) - (a₁ : ℤ)) *
        (((a₂ : ℤ) - (b₁ : ℤ)) + ((b₂ : ℤ) - (a₁ : ℤ))) := by
    rw [hdiff₁, hdiff₂, hsum_LC₁, hsum_LC₂]
    ring
  have hpos_rhs : 0 < m * ((a₂ : ℤ) - (b₁ : ℤ)) * ((b₂ : ℤ) - (a₁ : ℤ)) *
      (((a₂ : ℤ) - (b₁ : ℤ)) + ((b₂ : ℤ) - (a₁ : ℤ))) := by
    have h1 : (0 : ℤ) < m := Nat.cast_pos.mpr hm_pos
    have h2 : (0 : ℤ) < (a₂ : ℤ) - (b₁ : ℤ) := by omega
    have h3 : (0 : ℤ) < (b₂ : ℤ) - (a₁ : ℤ) := by omega
    exact mul_pos (mul_pos (mul_pos h1 h2) h3) (add_pos h2 h3)
  rw [← hlin_comb] at hpos_rhs
  by_cases hlt₁ : terminalWienerIndex G₁ < terminalWienerIndex G
  · exact ⟨G₁, hG₁_full, congrArg Finset.card hG₁_leaves, hlt₁⟩
  · have hlt₂ : terminalWienerIndex G₂ < terminalWienerIndex G := by
      have hge₁ : (terminalWienerIndex G : ℤ) ≤ (terminalWienerIndex G₁ : ℤ) := by omega
      have h2 : (0 : ℤ) < (b₂ : ℤ) - (a₁ : ℤ) := by omega
      have h3 : (0 : ℤ) < (a₂ : ℤ) - (b₁ : ℤ) := by omega
      have hterm1_le :
          ((b₂ : ℤ) - (a₁ : ℤ)) * ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₁ : ℤ)) ≤
            0 := mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
      have hterm2_pos :
          0 < ((a₂ : ℤ) - (b₁ : ℤ)) *
            ((terminalWienerIndex G : ℤ) - (terminalWienerIndex G₂ : ℤ)) := by linarith
      have hdiff2_pos : 0 < (terminalWienerIndex G : ℤ) - (terminalWienerIndex G₂ : ℤ) :=
        pos_of_mul_pos_right hterm2_pos h3.le
      omega
    exact ⟨G₂, hG₂_full, congrArg Finset.card hG₂_leaves, hlt₂⟩

/-- Any full Steiner topology `G` minimizing `terminalWienerIndex` among all full Steiner topologies
on `V` with the same number of leaves is semi-regular. -/
theorem isSemiRegularTree_of_min_terminalWienerIndex {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G)
    (hmin : ∀ G' : _root_.SimpleGraph V, IsFullSteinerTopology G' →
      ((by classical exact (leafFinset G').card) : ℕ) = (by classical exact (leafFinset G).card) →
      terminalWienerIndex G ≤ terminalWienerIndex G') :
    IsSemiRegularTree G := by
  by_contra hnot
  obtain ⟨G', hG'_full, hG'_card, hlt⟩ :=
    exists_smaller_terminalWienerIndex_of_not_semiRegular hfull hnot
  exact Nat.lt_irrefl _ (hlt.trans_le (hmin G' hG'_full hG'_card))

private lemma wiener_bound_and_uniqueness_aux {V : Type*} [Fintype V] {k d : ℕ}
    (hk_gt : 2 ^ k < d) (hk_le : d ≤ 2 ^ (k + 1)) :
    ∀ (n : ℕ) (G : _root_.SimpleGraph V),
      terminalWienerIndex G ≤ n →
      IsFullSteinerTopology G →
      (by classical exact (leafFinset G).card) = d →
      terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph ≤
        terminalWienerIndex G ∧
        (terminalWienerIndex G =
          terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph →
          Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph)) := by
  intro n; induction n with
  | zero =>
    intro G h0 hfull hd
    by_cases hsr : IsSemiRegularTree G
    · obtain ⟨e⟩ := (isSemiRegularTree_iff_iso_goodUnrooted hd hk_gt hk_le).mp hsr
      have heq := Iso.terminalWienerIndex_eq e
      exact ⟨heq.symm.le, fun _ ↦ ⟨e⟩⟩
    · obtain ⟨G', _, _, hlt⟩ := exists_smaller_terminalWienerIndex_of_not_semiRegular hfull hsr
      omega
  | succ n ih =>
    intro G hle hfull hd
    by_cases hsr : IsSemiRegularTree G
    · obtain ⟨e⟩ := (isSemiRegularTree_iff_iso_goodUnrooted hd hk_gt hk_le).mp hsr
      have heq := Iso.terminalWienerIndex_eq e
      exact ⟨heq.symm.le, fun _ ↦ ⟨e⟩⟩
    · obtain ⟨G', hG'_full, hG'_card, hlt⟩ :=
        exists_smaller_terminalWienerIndex_of_not_semiRegular hfull hsr
      obtain ⟨hbd', _⟩ := ih G' (by omega) hG'_full (hG'_card.trans hd)
      exact ⟨hbd'.trans hlt.le, fun heq ↦ by omega⟩

/-- **Székely–Wang–Wu Lower Bound**: for every `k ≥ 0`, `2^k < d ≤ 2^{k+1}`, and every full Steiner
topology `G` with `d` leaves,
`terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph ≤ terminalWienerIndex G`.
-/
theorem terminalWienerIndex_goodUnrooted_le {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hk_gt : 2 ^ k < d) (hk_le : d ≤ 2 ^ (k + 1)) :
    terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph ≤
      terminalWienerIndex G :=
  (wiener_bound_and_uniqueness_aux hk_gt hk_le (terminalWienerIndex G) G le_rfl hfull hd).1

/-- **Székely–Wang–Wu Equality Characterization**: a full Steiner topology `G` with `d` leaves
(`2^k < d ≤ 2^{k+1}`) attains the minimum terminal Wiener index
`terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph` if and only if `G` is
isomorphic to `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`. -/
theorem terminalWienerIndex_eq_goodUnrooted_iff_iso {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hk_gt : 2 ^ k < d) (hk_le : d ≤ 2 ^ (k + 1)) :
    terminalWienerIndex G =
        terminalWienerIndex (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph ↔
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) := by
  refine ⟨(wiener_bound_and_uniqueness_aux hk_gt hk_le (terminalWienerIndex G) G le_rfl hfull hd).2,
    ?_⟩
  rintro ⟨e⟩
  exact Iso.terminalWienerIndex_eq e

/-- **Székely–Wang–Wu Global Minimality Characterization**: a full Steiner topology `G` on `V` with
`d` leaves (`2^k < d ≤ 2^{k+1}`) minimizes `terminalWienerIndex` among all full Steiner topologies
on `V` with `d` leaves if and only if `G` is isomorphic to
`(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`. -/
theorem min_terminalWienerIndex_iff_iso_goodUnrooted {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hfull : IsFullSteinerTopology G) {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hk_gt : 2 ^ k < d) (hk_le : d ≤ 2 ^ (k + 1)) :
    (∀ H : _root_.SimpleGraph V, IsFullSteinerTopology H →
        (by classical exact (leafFinset H).card) = d →
        terminalWienerIndex G ≤ terminalWienerIndex H) ↔
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) := by
  constructor
  · intro hmin
    have hsr : IsSemiRegularTree G :=
      isSemiRegularTree_of_min_terminalWienerIndex hfull fun H hH hH_card ↦
        hmin H hH (hH_card.trans hd)
    exact (isSemiRegularTree_iff_iso_goodUnrooted hd hk_gt hk_le).mp hsr
  · rintro ⟨e⟩ H hH hH_card
    rw [Iso.terminalWienerIndex_eq e]
    exact terminalWienerIndex_goodUnrooted_le hH hH_card hk_gt hk_le

private theorem nonvacuity_extremality_five :
    ∀ H : _root_.SimpleGraph (BinaryTree.goodBinaryOfLeaves 2 5).UnrootedVertices,
      IsFullSteinerTopology H →
      (by classical exact (leafFinset H).card) = 5 →
      terminalWienerIndex (BinaryTree.goodBinaryOfLeaves 2 5).toUnrootedGraph ≤
        terminalWienerIndex H := by
  intro H hH hcard
  exact terminalWienerIndex_goodUnrooted_le hH hcard (by decide) (by decide)

end SimpleGraph

end PaperLib
