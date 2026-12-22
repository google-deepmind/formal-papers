module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtremalSplitGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Kopylov Disintegration and Extremal Clique Bounds in Long-Cycle-Free Graphs

This module proves Kopylov's `2`-connected disintegration theorem (1977), the Kopylov–Luo core
structure theorems for edge-maximal long-cycle-free graphs, the quadratic path-length bound for
`2`-connected `C_{≥ k}`-free graphs, discrete convexity of `SimpleGraph.extremalCliqueCount`,
Luo's sharp clique bounds for long-cycle-free graphs (2018), and the mixed
clique-plus-residual-edge bound under standard Lean axioms.

## Main declarations

* `SimpleGraph.disintegrationCore` (`_def`, `mem_disintegrationCore_iff`,
  `subset_disintegrationCore`, `lt_card_filter_adj_of_mem_disintegrationCore`, `_anti`, `_mono`,
  `disintegrationCore_subset_erase_of_card_filter_le`,
  `eq_disintegrationCore_of_subset_of_forall_lt`): the `t`-disintegration core.
* `SimpleGraph.IsVertexConnected.exists_isCycle_min_le_length`: Kopylov's path-cycle lemma.
* `SimpleGraph.IsLongCycleFree.exists_maximal`: edge-maximal `C_{≥ k}`-free extension.
* `SimpleGraph.IsLongCycleFree.isPathGraphFree_of_isVertexConnected_two`: quadratic path bound.
* `SimpleGraph.IsLongCycleFree.exists_card_disintegrationCore_le`,
  `SimpleGraph.IsLongCycleFree.isClique_disintegrationCore_of_maximal`,
  `SimpleGraph.IsLongCycleFree.card_disintegrationCore_le_sub_two_of_maximal`,
  `SimpleGraph.IsLongCycleFree.disintegrationCore_sub_eq_of_maximal`: Kopylov disintegration and
  Kopylov–Luo core structure theorems.
* `SimpleGraph.card_cliqueFinset_le_of_disintegrationCore`,
  `SimpleGraph.card_cliqueFinset_le_of_disintegrationCore_eq_empty`: core peeling bounds.
* `SimpleGraph.extremalCliqueCount_le_max_endpoints`: discrete convexity of `extremalCliqueCount`.
* `SimpleGraph.IsLongCycleFree.card_cliqueFinset_le_max_extremalCliqueCount`,
  `SimpleGraph.IsLongCycleFree.card_cliqueFinset_mul_le`: Luo's `r`-clique bounds (2018).
* `SimpleGraph.IsLongCycleFree.card_cliqueFinset_add_sdiff_mul_le`: mixed clique/edge bound.
* `SimpleGraph.isLongCycleFree_of_card_lt`, `card_cliqueFinset_top_fin5_mul_eq`,
  `card_cliqueFinset_add_sdiff_bot_top_fin5_eq`, `not_isLongCycleFree_five_top_fin5`: witnesses.

## Source correspondence

`subsec:egt_long_cycle_cliques`, `def:egt_lcc_disintegration_core`,
`lem:egt_lcc_peeling_bounds`, `lem:egt_lcc_maximal_extension`, `prop:egt_lcc_path_bound`,
`lem:egt_lcc_kopylov_path_cycle`, `thm:egt_lcc_kopylov_disintegration`,
`thm:egt_lcc_kopylov_core`, `lem:egt_lcc_convexity`, `thm:egt_lcc_luo_max_extremal_bound`,
`thm:egt_lcc_luo_clique_bound`, `thm:egt_lcc_mixed_clique_sdiff_bound`,
`rem:egt_lcc_fin5_sharpness`.

## References

* Lihua Feng, Lu Lu, Tingzeng Wu, *Spectral extremal hypergraphs without long Berge cycles*,
  arXiv:2609.25030 (2026) (source licensed under CC0 1.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### The `t`-disintegration core -/

section DisintegrationCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `t`-disintegration core of a finite simple graph `G`: the largest vertex finset whose
induced subgraph has minimum degree strictly greater than `t`. -/
def disintegrationCore (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Finset V :=
  (Finset.univ.powerset.filter fun S : Finset V ↦ ∀ v ∈ S, t < #(S.filter (G.Adj v))).biUnion id

/-- Definitional expansion of `SimpleGraph.disintegrationCore`. -/
theorem disintegrationCore_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    G.disintegrationCore t = (Finset.univ.powerset.filter
      fun S : Finset V ↦ ∀ v ∈ S, t < #(S.filter (G.Adj v))).biUnion id := by rfl

@[simp, grind =]
theorem mem_disintegrationCore_iff {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {x : V} :
    x ∈ G.disintegrationCore t ↔ ∃ S : Finset V, x ∈ S ∧ ∀ v ∈ S, t < #(S.filter (G.Adj v)) := by
  simp only [disintegrationCore_def, mem_biUnion, mem_filter, mem_powerset, subset_univ, true_and,
    id_eq]; exact ⟨fun ⟨S, hS, hx⟩ ↦ ⟨S, hx, hS⟩, fun ⟨S, hx, hS⟩ ↦ ⟨S, hS, hx⟩⟩

/-- Any vertex finset of induced minimum degree `> t` lies in `G.disintegrationCore t`. -/
theorem subset_disintegrationCore {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {S : Finset V}
    (hS : ∀ v ∈ S, t < #(S.filter (G.Adj v))) : S ⊆ G.disintegrationCore t :=
  fun _ hx ↦ mem_disintegrationCore_iff.mpr ⟨S, hx, hS⟩

/-- Every vertex in `G.disintegrationCore t` has `> t` neighbors in `G.disintegrationCore t`. -/
theorem lt_card_filter_adj_of_mem_disintegrationCore {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {v : V} (hv : v ∈ G.disintegrationCore t) :
    t < #((G.disintegrationCore t).filter (G.Adj v)) := by
  obtain ⟨S, hvS, hS⟩ := mem_disintegrationCore_iff.mp hv
  exact (hS v hvS).trans_le (card_le_card (filter_subset_filter _ (subset_disintegrationCore hS)))

/-- Antitonicity of `SimpleGraph.disintegrationCore` in the degree threshold `t`. -/
theorem disintegrationCore_anti (G : SimpleGraph V) [DecidableRel G.Adj] {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : G.disintegrationCore t₂ ⊆ G.disintegrationCore t₁ :=
  subset_disintegrationCore fun _ hv ↦
    ht.trans_lt (lt_card_filter_adj_of_mem_disintegrationCore hv)

/-- Monotonicity of `SimpleGraph.disintegrationCore` with respect to subgraph inclusion. -/
theorem disintegrationCore_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (t : ℕ) : G.disintegrationCore t ⊆ H.disintegrationCore t :=
  subset_disintegrationCore fun _ hv ↦ (lt_card_filter_adj_of_mem_disintegrationCore hv).trans_le
    (card_le_card fun _ hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1, hGH (mem_filter.mp hw).2⟩)

/-- Deleting `u ∈ S` of induced degree `≤ t` in `S` preserves containment of the `t`-core. -/
theorem disintegrationCore_subset_erase_of_card_filter_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {S : Finset V} (hsub : G.disintegrationCore t ⊆ S) {u : V}
    (hu : #(S.filter (G.Adj u)) ≤ t) : G.disintegrationCore t ⊆ S.erase u := fun _ hx ↦
  mem_erase.mpr ⟨fun hxu ↦ (lt_card_filter_adj_of_mem_disintegrationCore (hxu ▸ hx)).not_ge
    ((card_le_card (filter_subset_filter _ hsub)).trans hu), hsub hx⟩

/-- A superset `S` of `G.disintegrationCore t` of induced minimum degree `> t` equals the core. -/
theorem eq_disintegrationCore_of_subset_of_forall_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {S : Finset V} (hsub : G.disintegrationCore t ⊆ S)
    (hmin : ∀ v ∈ S, t < #(S.filter (G.Adj v))) : S = G.disintegrationCore t :=
  Subset.antisymm (subset_disintegrationCore hmin) hsub

end DisintegrationCore

/-! ### Kopylov's path-cycle lemma in `2`-vertex-connected graphs -/

section KopylovPathCycle

/-- **Kopylov's path-cycle lemma**: in a finite `2`-vertex-connected simple graph `G`, for every
path `p : G.Walk x y` (`x ≠ y`), `G` contains a cycle of length at least `min (p.length + 1)
(#(p.support.toFinset.filter (G.Adj x)) + #(p.support.toFinset.filter (G.Adj y)))`. -/
theorem IsVertexConnected.exists_isCycle_min_le_length {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn2 : G.IsVertexConnected 2)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ min (p.length + 1)
      (#(p.support.toFinset.filter (G.Adj x)) + #(p.support.toFinset.filter (G.Adj y))) ≤
      c.length := by
  have : Fintype V := Fintype.ofFinite V
  by_cases hL2 : 2 ≤ p.length
  · obtain ⟨w, c, hc, hclen⟩ :=
      exists_isCycle_length_ge_min_of_isPath_of_isVertexConnected_two hconn2 p hp hL2
    have hfilt : ∀ z : V, (G.neighborFinset z ∩ p.support.toFinset).card =
        #(p.support.toFinset.filter (G.Adj z)) := fun z ↦ by
      congr 1; ext w
      simp [mem_neighborFinset, and_comm]
    rw [hfilt x, hfilt y] at hclen
    exact ⟨w, c, hc, hclen⟩
  · have hcardV : 2 < Nat.card V := by have := hconn2.add_one_le_natCard (n := 2); omega
    obtain ⟨P, hPinj, hPpath, hPdisj⟩ :=
      (isVertexConnected_iff_forall_exists_paths hcardV).mp hconn2 x y hxy
    have hc := (hPdisj (by decide)).isCycle_append_reverse (hPpath 0) (hPpath 1)
      (fun h ↦ absurd (hPinj h) (by decide))
    exact ⟨x, _, hc, (min_le_left _ _).trans (by have := hc.three_le_length; omega)⟩

end KopylovPathCycle

/-! ### Kopylov's `2`-connected disintegration theorem -/

section KopylovDisintegration

private lemma exists_le_isLongCycleFree_maximal {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hG : G.IsLongCycleFree k) : ∃ H : SimpleGraph V, G ≤ H ∧ H.IsLongCycleFree k ∧
      ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m G₀, Fintype.card (Sym2 V) - G₀.edgeSet.ncard = m → G₀.IsLongCycleFree k →
      ∃ H : SimpleGraph V, G₀ ≤ H ∧ H.IsLongCycleFree k ∧
        ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k from
    this _ G rfl hG
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G₀ hm hG₀
    by_cases hex : ∃ x y, x ≠ y ∧ ¬ G₀.Adj x y ∧ (G₀ ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k
    · obtain ⟨x, y, hxy, hnot, hG₁⟩ := hex; let G₁ := G₀ ⊔ fromEdgeSet {s(x, y)}
      have hlt : G₀.edgeSet.ncard < G₁.edgeSet.ncard := Set.ncard_lt_ncard
        ⟨edgeSet_mono le_sup_left, fun h ↦ hnot
          (G₀.mem_edgeSet.mp (h (G₁.mem_edgeSet.mpr (Or.inr ⟨Set.mem_singleton _, hxy⟩))))⟩
      have hle : G₁.edgeSet.ncard ≤ Fintype.card (Sym2 V) := by
        simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ G₁.edgeSet)
      obtain ⟨H, hG₁H, hHfree, hHmax⟩ := ih _ (by omega) G₁ rfl hG₁
      exact ⟨H, le_sup_left.trans hG₁H, hHfree, hHmax⟩
    · push Not at hex; exact ⟨G₀, le_rfl, hG₀, fun x y hxy hnot ↦ hex x y hxy hnot⟩

private lemma exists_isPath_of_not_isLongCycleFree_sup_edge {V : Type*}
    {H : SimpleGraph V} {k : ℕ} (hH : H.IsLongCycleFree k) {x y : V} (hxy : x ≠ y)
    (hnot : ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k) :
    ∃ p : H.Walk x y, p.IsPath ∧ k - 1 ≤ p.length := by
  classical
  rw [isLongCycleFree_def] at hnot; push Not at hnot; obtain ⟨u, c, hc, hclen⟩ := hnot
  let H' := H ⊔ fromEdgeSet {s(x, y)}
  have hH_edges : ∀ {u v : V} (d : H'.Walk u v), s(x, y) ∉ d.edges →
      ∀ e ∈ d.edges, e ∈ H.edgeSet := fun d hd e he ↦ Sym2.ind (fun a b he ↦ by
    have hsub := H'.mem_edgeSet.mp (d.edges_subset_edgeSet he)
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hsub
    exact hsub.elim H.mem_edgeSet.mpr fun ⟨hs, _⟩ ↦ absurd (hs ▸ he) hd) e he
  have hedge_mem : s(x, y) ∈ c.edges := by_contra fun hnm ↦ by
    have := hH (c.transfer H (hH_edges c hnm)) (hc.transfer (hH_edges c hnm))
    rw [Walk.length_transfer] at this; omega
  have hx_supp := c.fst_mem_support_of_mem_edges hedge_mem
  let c₁ := c.rotate x hx_supp; have hc₁ := hc.rotate hx_supp
  have hedge_c₁ : s(x, y) ∈ c₁.edges := (c.rotate_edges x hx_supp).mem_iff.mpr hedge_mem
  have hcons : ∃ (d : H'.Walk x x) (hadj : H'.Adj x y) (q : H'.Walk y x),
      d.IsCycle ∧ d.length = c.length ∧ d = Walk.cons hadj q := by
    cases hc₁_eq : c₁ with
    | nil => rw [hc₁_eq, Walk.edges_nil] at hedge_c₁; exact (List.not_mem_nil hedge_c₁).elim
    | @cons _ z _ hadj₁ q₁ =>
      by_cases hzy : z = y
      · subst hzy; exact ⟨c₁, hadj₁, q₁, hc₁, Walk.length_rotate .., hc₁_eq⟩
      · have hne : s(x, y) ≠ s(x, z) := fun heq ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hzy h.2.symm) fun h ↦ hxy h.2.symm
        have hm_rev : s(x, y) ∈ q₁.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact (List.mem_cons.mp
            (hc₁_eq ▸ hedge_c₁ : s(x, y) ∈ (Walk.cons hadj₁ q₁).edges)).resolve_left hne
        have hq₁ := ((Walk.cons_isCycle_iff q₁ hadj₁).mp (hc₁_eq ▸ hc₁)).1
        cases hqr : q₁.reverse with
        | nil => simp [hqr] at hm_rev
        | @cons _ w _ hadj_w r =>
          have hxr := ((Walk.cons_isPath_iff hadj_w r).mp (hqr ▸ hq₁.reverse)).2
          have heq_xw : s(x, y) = s(x, w) := (List.mem_cons.mp
            (hqr ▸ hm_rev : s(x, y) ∈ (Walk.cons hadj_w r).edges)).resolve_right
              fun hm ↦ hxr (r.fst_mem_support_of_mem_edges hm)
          obtain rfl : w = y :=
            (Sym2.eq_iff.mp heq_xw).elim (fun h ↦ h.2.symm) fun h ↦ (hxy h.2.symm).elim
          exact ⟨c₁.reverse, hadj_w, r.append (Walk.cons hadj₁.symm .nil), hc₁.reverse,
            by rw [Walk.length_reverse, Walk.length_rotate],
            by simp [hc₁_eq, Walk.reverse_cons, hqr, Walk.cons_append]⟩
  obtain ⟨d, hadj, q, hd, hdlen, hd_eq⟩ := hcons
  have hnd := hd_eq ▸ hd.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnd
  have hqH := hH_edges q hnd.1; refine ⟨(q.transfer H hqH).reverse,
    (((Walk.cons_isCycle_iff q hadj).mp (hd_eq ▸ hd)).1.transfer hqH).reverse, ?_⟩
  have : q.length + 1 = c.length := by simpa [hd_eq] using hdlen
  simp only [Walk.length_reverse, Walk.length_transfer]; omega

private lemma two_le_degree_of_isVertexConnected_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn2 : H.IsVertexConnected 2) (v : V) :
    2 ≤ H.degree v := by
  have : Nontrivial V := (isVertexConnected_one.mp (hconn2.anti (by decide))).2
  exact_mod_cast (isEdgeConnected_iff_le_edgeConnectivity.mp hconn2.isEdgeConnected).trans
    (edgeConnectivity_le_degree v)

private lemma card_clique_le_of_isLongCycleFree {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hk3 : 3 ≤ k) (hH : H.IsLongCycleFree k) {K : Finset V} (hK : H.IsClique (K : Set V)) :
    #K ≤ k - 1 := by
  classical
  by_contra hlt; obtain ⟨T, hTK, hTcard⟩ := exists_subset_card_eq (by omega : k ≤ #K)
  have hpos : 1 ≤ #(H.cliqueFinsetOn K k) := card_pos.mpr ⟨T, (H.mem_cliqueFinsetOn_iff).mpr
    ⟨hTK, hK.subset (Finset.coe_subset.mpr hTK), hTcard⟩⟩
  have h0 := hH.card_cliqueFinsetOn_le hk3 (by omega : 1 ≤ k) K
  rw [Nat.choose_eq_zero_of_lt (by omega : k - 2 < k - 1), mul_zero] at h0; omega

private lemma not_exists_nonadj_between_of_maximal {V : Type*} [Finite V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k dX dY : ℕ} (hk3 : 3 ≤ k)
    (hconn2 : H.IsVertexConnected 2) (hH : H.IsLongCycleFree k)
    (hmaxH : ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ∃ p : H.Walk x y, p.IsPath ∧ k - 1 ≤ p.length)
    {X Y : Finset V} (hdXY : k ≤ dX + dY)
    (hdegX : ∀ x ∈ X, dX ≤ #(X.filter (H.Adj x))) (hdegY : ∀ y ∈ Y, dY ≤ #(Y.filter (H.Adj y)))
    {x₀ y₀ : V} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (hxy₀ : x₀ ≠ y₀) (hnadj₀ : ¬ H.Adj x₀ y₀) :
    False := by
  classical
  have : Fintype V := Fintype.ofFinite V; let P_pred : ℕ → Prop := fun l ↦
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ¬ H.Adj x y ∧ ∃ p : H.Walk x y, p.IsPath ∧ p.length = l
  obtain ⟨p₀, hp₀, _⟩ := hmaxH hxy₀ hnadj₀
  have hP0 : P_pred p₀.length := ⟨x₀, hx₀, y₀, hy₀, hxy₀, hnadj₀, p₀, hp₀, rfl⟩
  have hP_le : ∀ l, P_pred l → l ≤ Fintype.card V := fun l ⟨_, _, _, _, _, _, p, hp, _⟩ ↦ by
    have hc : p.support.toFinset.card ≤ Fintype.card V := card_le_univ _
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hc; omega
  obtain ⟨x, hxX, y, hyY, hxy, hnadj, p, hp, hplen⟩ :=
    Nat.findGreatest_spec (P := P_pred) (m := p₀.length) (hP_le p₀.length hP0) hP0
  have hmax : ∀ x' ∈ X, ∀ y' ∈ Y, x' ≠ y' → ¬ H.Adj x' y' →
      ∀ q : H.Walk x' y', q.IsPath → q.length ≤ p.length := fun x' hx' y' hy' hxy' hn' q hq ↦
    hplen ▸ Nat.le_findGreatest (hP_le q.length ⟨x', hx', y', hy', hxy', hn', q, hq, rfl⟩)
      ⟨x', hx', y', hy', hxy', hn', q, hq, rfl⟩
  obtain ⟨pl, hpl, hpl_len⟩ := hmaxH hxy hnadj
  have hplen_ge := hpl_len.trans (hmax x hxX y hyY hxy hnadj pl hpl)
  have hno_ext : ∀ {a b z : V} (q : H.Walk a b), q.IsPath → k - 1 ≤ q.length →
      z ∉ q.support → H.Adj a z → ¬ H.Adj z b := fun q hq hql hzn haz hzb ↦ by
    let p₁ := Walk.cons haz.symm q
    have hc : (Walk.cons hzb.symm p₁).IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by dsimp [p₁]; exact hq.cons hzn, by simp only [Walk.length_cons, p₁]; omega⟩
    have hlt := hH _ hc; simp only [Walk.length_cons, p₁] at hlt; omega
  have hsubX : X.filter (H.Adj x) ⊆ p.support.toFinset.filter (H.Adj x) := fun w hw ↦ by
    rw [mem_filter] at hw ⊢; refine ⟨List.mem_toFinset.mpr ?_, hw.2⟩; by_contra hwn
    have := hmax w hw.1 y hyY (fun h ↦ hwn (h ▸ p.end_mem_support))
      (hno_ext p hp hplen_ge hwn hw.2) (Walk.cons hw.2.symm p) (hp.cons hwn)
    rw [Walk.length_cons] at this; omega
  have hsubY : Y.filter (H.Adj y) ⊆ p.support.toFinset.filter (H.Adj y) := fun z hz ↦ by
    rw [mem_filter] at hz ⊢; refine ⟨List.mem_toFinset.mpr ?_, hz.2⟩; by_contra hzn
    have hzn' : z ∉ p.reverse.support := by simpa using hzn
    have hnxz : ¬ H.Adj x z := fun hadj ↦
      hno_ext p.reverse hp.reverse (by simpa using hplen_ge) hzn' hz.2 hadj.symm
    have := hmax x hxX z hz.1 (fun h ↦ hzn (h ▸ p.start_mem_support)) hnxz
      (Walk.cons hz.2.symm p.reverse).reverse (hp.reverse.cons hzn').reverse
    simp only [Walk.length_reverse, Walk.length_cons] at this; omega
  have := (hdegX x hxX).trans (card_le_card hsubX)
  have := (hdegY y hyY).trans (card_le_card hsubY)
  obtain ⟨_, c, hc, _⟩ := hconn2.exists_isCycle_min_le_length hp hxy; have := hH c hc; omega

/-- Every finite `C_{≥ k}`-free graph `G` extends to a `C_{≥ k}`-free supergraph `G'` in which
every pair of distinct non-adjacent vertices is joined by a simple path of length at least
`k - 1`. -/
theorem IsLongCycleFree.exists_maximal {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsLongCycleFree k) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G ≤ G' ∧ G'.IsLongCycleFree k ∧
      ∀ ⦃u v : V⦄, u ≠ v → ¬ G'.Adj u v → ∃ p : G'.Walk u v, p.IsPath ∧ k - 1 ≤ p.length := by
  classical
  obtain ⟨G', hGG', hG'free, hG'max⟩ := exists_le_isLongCycleFree_maximal G hG
  exact ⟨G', inferInstance, hGG', hG'free, fun _ _ huv hadj ↦
    exists_isPath_of_not_isLongCycleFree_sup_edge hG'free huv (hG'max huv hadj)⟩

/-- **Kopylov's `2`-connected disintegration theorem (1977)**: if `G` is a finite
`2`-vertex-connected simple graph on `Fintype.card V ≥ k ≥ 5` vertices containing no cycle of
length at least `k`, then there exists `t` with `2 ≤ t ≤ (k - 1) / 2` such that the
`t`-disintegration core `G.disintegrationCore t` has cardinality at most `k - t`. -/
theorem IsLongCycleFree.exists_card_disintegrationCore_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree k) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ (k - 1) / 2 ∧ #(G.disintegrationCore t) ≤ k - t := by
  classical
  obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_le_isLongCycleFree_maximal G hG
  have hHmax' : ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ∃ p : H.Walk x y, p.IsPath ∧ k - 1 ≤ p.length :=
    fun _ _ hxy hn ↦ exists_isPath_of_not_isLongCycleFree_sup_edge hHfree hxy (hHmax hxy hn)
  have hHconn2 := hconn2.mono hGH; by_contra hno; push Not at hno; let a := (k - 1) / 2
  have hcoreH : ∀ t, 2 ≤ t → t ≤ a → k - t + 1 ≤ #(H.disintegrationCore t) := fun t ht2 hta ↦
    (Nat.succ_le_of_lt (hno t ht2 hta)).trans (card_le_card (disintegrationCore_mono hGH t))
  let Ca := H.disintegrationCore a; have hCa_card := hcoreH a (by omega) le_rfl
  have hCa_deg : ∀ v ∈ Ca, a + 1 ≤ #(Ca.filter (H.Adj v)) :=
    fun _ hv ↦ Nat.succ_le_of_lt (lt_card_filter_adj_of_mem_disintegrationCore hv)
  by_cases hCa_cliq : H.IsClique (Ca : Set V)
  · let cliqs := Finset.univ.powerset.filter fun K : Finset V ↦ Ca ⊆ K ∧ H.IsClique (K : Set V)
    obtain ⟨K, hK_mem, hK_max⟩ := exists_max_image cliqs Finset.card
      ⟨Ca, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, hCa_cliq⟩⟩
    obtain ⟨_, hCaK, hK_cliq⟩ := mem_filter.mp hK_mem
    have hK_ge : k - a + 1 ≤ #K := hCa_card.trans (card_le_card hCaK)
    have hK_le := card_clique_le_of_isLongCycleFree (by omega) hHfree hK_cliq
    let b := k - #K; let Cb := if b = 1 then Finset.univ else H.disintegrationCore b
    have hCb_card : #K + 1 ≤ #Cb := by
      dsimp only [Cb]; split_ifs with hb
      · rw [card_univ]; omega
      · have := hcoreH b (by omega) (by omega); omega
    have hCb_deg : ∀ y ∈ Cb, b + 1 ≤ #(Cb.filter (H.Adj y)) := fun y hy ↦ by
      dsimp only [Cb] at hy ⊢; split_ifs at hy ⊢ with hb
      · rw [hb]; convert two_le_degree_of_isVertexConnected_two hHconn2 y
        rw [← card_neighborFinset_eq_degree]; congr 1; ext z; simp
      · exact Nat.succ_le_of_lt (lt_card_filter_adj_of_mem_disintegrationCore hy)
    obtain ⟨y₀, hy₀s⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter Cb K
      have := card_le_card (inter_subset_right (s₁ := Cb) (s₂ := K)); omega : 0 < #(Cb \ K))
    obtain ⟨hy₀Cb, hy₀_notK⟩ := mem_sdiff.mp hy₀s
    obtain ⟨x₀, hx₀K, hnadj₀⟩ : ∃ x₀ ∈ K, ¬ H.Adj x₀ y₀ := by
      by_contra hall; push Not at hall
      have hle := hK_max (insert y₀ K) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        hCaK.trans (subset_insert y₀ K), fun u hu v hv huv ↦ by
          rcases mem_insert.mp (mem_coe.mp hu) with rfl | huK <;>
            rcases mem_insert.mp (mem_coe.mp hv) with rfl | hvK <;>
            [exact (huv rfl).elim; exact (hall v hvK).symm;
             exact hall u huK; exact hK_cliq huK hvK huv]⟩)
      rw [card_insert_of_notMem hy₀_notK] at hle; omega
    have hK_deg : ∀ x ∈ K, #K - 1 ≤ #(K.filter (H.Adj x)) := fun x hxK ↦
      card_erase_of_mem hxK ▸ card_le_card fun _ hw ↦ mem_filter.mpr
        ⟨(mem_erase.mp hw).2, hK_cliq hxK (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩
    exact not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax'
      (dX := #K - 1) (dY := b + 1) (by omega) hK_deg hCb_deg hx₀K hy₀Cb
      (fun h ↦ hy₀_notK (h ▸ hx₀K)) hnadj₀
  · simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hCa_cliq
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hnadj₀⟩ := hCa_cliq
    exact not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax'
      (dX := a + 1) (dY := a + 1) (by omega) hCa_deg hCa_deg hx₀ hy₀ hxy₀ hnadj₀

private lemma not_isVertexConnected_two_of_isLongCycleFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree 3) : False := by
  classical
  have : Nontrivial V := (isVertexConnected_one.mp (hconn2.anti (by decide))).2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := (hconn2.connected (by decide)).preconnected x y
  obtain ⟨_, c, hc, _⟩ := hconn2.exists_isCycle_min_le_length p.toPath.property hxy
  have := hc.three_le_length; have := hG c hc; omega

private lemma not_isVertexConnected_two_of_isLongCycleFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn4 : 4 ≤ Fintype.card V) (hconn2 : G.IsVertexConnected 2)
    (hG : G.IsLongCycleFree 4) : False := by
  classical
  obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_le_isLongCycleFree_maximal G hG
  have hHmax' : ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ∃ p : H.Walk x y, p.IsPath ∧ 4 - 1 ≤ p.length :=
    fun _ _ hxy hn ↦ exists_isPath_of_not_isLongCycleFree_sup_edge hHfree hxy (hHmax hxy hn)
  have hHconn2 := hconn2.mono hGH
  have hdeg : ∀ v ∈ (Finset.univ : Finset V), 2 ≤ #(Finset.univ.filter (H.Adj v)) := fun v _ ↦ by
    convert two_le_degree_of_isVertexConnected_two hHconn2 v
    rw [← card_neighborFinset_eq_degree]; congr 1; ext z; simp
  have hcliq : H.IsClique ((Finset.univ : Finset V) : Set V) := fun x _ y _ hxy ↦
    by_contra fun hn ↦ not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax'
      (dX := 2) (dY := 2) (by omega) hdeg hdeg (mem_univ x) (mem_univ y) hxy hn
  have := card_clique_le_of_isLongCycleFree (by omega) hHfree hcliq; rw [card_univ] at this; omega

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {P : G.Walk a b} {Q : G.Walk b c} (hP : P.IsPath) (hQ : Q.IsPath)
    (hinter : ∀ z, z ∈ P.support → z ∈ Q.support → z = b) : (P.append Q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hP.support_nodup, hQ.support_nodup.tail, fun z hzP w hwQ hzw ↦ ?_⟩
  subst hzw; exact hQ.start_notMem_tail_support (hinter z hzP (List.mem_of_mem_tail hwQ) ▸ hwQ)

private lemma getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    p.getVert i = p.getVert j ↔ i = j := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at heq
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq

private lemma pathSeg_exists {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ r : G.Walk (p.getVert i) (p.getVert j), r.IsPath ∧ r.length = j - i ∧
      ∀ z, z ∈ r.support ↔ ∃ m, i ≤ m ∧ m ≤ j ∧ z = p.getVert m := by
  generalize hd : j - i = d
  induction d generalizing j with
  | zero =>
    obtain rfl : j = i := by omega
    exact ⟨.nil, Walk.IsPath.nil, rfl, fun z ↦ ⟨fun hz ↦ ⟨j, le_rfl, le_rfl, by simpa using hz⟩,
      fun ⟨m, _, _, hm⟩ ↦ by rw [show m = j by omega] at hm; simp [hm]⟩⟩
  | succ d ih =>
    obtain ⟨r, hr, hrlen, hrsupp⟩ := ih (j := j - 1) (by omega) (by omega) (by omega)
    have hadj : G.Adj (p.getVert (j - 1)) (p.getVert j) := by
      have hstep := p.adj_getVert_succ (show j - 1 < p.length by omega)
      rwa [show j - 1 + 1 = j by omega] at hstep
    have hnot : p.getVert j ∉ r.support := fun hm ↦ by
      obtain ⟨m, _, _, heq⟩ := (hrsupp _).mp hm
      have := (getVert_inj_of_isPath hp hj (by omega)).mp heq; omega
    refine ⟨r.concat hadj, hr.concat hnot hadj, by simp [hrlen], fun z ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, hrsupp]
    exact ⟨fun h ↦ h.elim (fun ⟨m, h1, h2, h3⟩ ↦ ⟨m, h1, by omega, h3⟩)
        (fun h ↦ ⟨j, by omega, le_rfl, h⟩),
      fun ⟨m, h1, h2, h3⟩ ↦ if hm : m ≤ j - 1 then Or.inl ⟨m, h1, hm, h3⟩
        else Or.inr (h3.trans (congrArg p.getVert (by omega)))⟩

private lemma length_pos_of_ne_endpoints {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with | nil => exact absurd rfl hab | cons _ _ => simp

private lemma path_index_diff_le_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {M : ℕ}
    (hchord : ∀ ⦃c d : ℕ⦄, c ≤ p.length → d ≤ p.length →
      ∀ (r : G.Walk (p.getVert c) (p.getVert d)), r.IsPath → 1 ≤ r.length →
        (∀ z ∈ r.support, z ∈ p.support → z = p.getVert c ∨ z = p.getVert d) →
        max c d - min c d ≤ M) :
    ∀ (n : ℕ) ⦃a b : ℕ⦄, a ≤ p.length → b ≤ p.length →
      ∀ (q : G.Walk (p.getVert a) (p.getVert b)), q.IsPath → q.length = n →
        max a b - min a b ≤ n * M := by
  intro n; classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b ha hb q hq hqlen
    by_cases hn0 : n = 0
    · subst hn0
      have heq : p.getVert a = p.getVert b := (Walk.getVert_zero q).symm.trans
        ((congrArg q.getVert hqlen.symm).trans (Walk.getVert_length q))
      obtain rfl : a = b := (getVert_inj_of_isPath hp ha hb).mp heq; simp
    · by_cases hint : ∃ z ∈ q.support, z ∈ p.support ∧ z ≠ p.getVert a ∧ z ≠ p.getVert b
      · obtain ⟨z, hzq, hzp, hza, hzb⟩ := hint
        obtain ⟨m, rfl, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
        let qL := q.takeUntil (p.getVert m) hzq; let qR := q.dropUntil (p.getVert m) hzq
        have hlen_sum : qL.length + qR.length = n := by
          have := congrArg Walk.length (Walk.take_spec q hzq)
          rw [Walk.length_append] at this; dsimp only [qL, qR]; omega
        have := length_pos_of_ne_endpoints qL hza.symm
        have := length_pos_of_ne_endpoints qR hzb
        have h1 := ih qL.length (by omega) ha hm_le qL (hq.takeUntil hzq) rfl
        have h2 := ih qR.length (by omega) hm_le hb qR (hq.dropUntil hzq) rfl
        have htri : max a b - min a b ≤ (max a m - min a m) + (max m b - min m b) := by omega
        calc max a b - min a b ≤ (max a m - min a m) + (max m b - min m b) := htri
          _ ≤ qL.length * M + qR.length * M := Nat.add_le_add h1 h2
          _ = n * M := by rw [← Nat.add_mul, hlen_sum]
      · push Not at hint
        have h1 : max a b - min a b ≤ M := hchord ha hb q hq (by omega) fun z hzq hzp ↦
          if hza : z = p.getVert a then Or.inl hza else Or.inr (hint z hzq hzp hza)
        have hle : 1 * M ≤ n * M := Nat.mul_le_mul_right M (by omega); omega

/-- Every finite `2`-connected `C_{≥ k}`-free graph (`3 ≤ k`) has no simple path of length
`(k - 2)^2 + 1`. -/
theorem IsLongCycleFree.isPathGraphFree_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k) (hconn2 : G.IsVertexConnected 2)
    (hG : G.IsLongCycleFree k) : G.IsPathGraphFree ((k - 2) * (k - 2) + 1) := by
  intro u v p hp; by_contra hbig; push Not at hbig
  have huv : u ≠ v := fun h ↦ by
    subst h; cases p with
    | nil => simp at hbig
    | cons _ q => exact absurd q.end_mem_support (by simpa using hp.support_nodup)
  have hcard : 2 < Nat.card V := by have := hconn2.add_one_le_natCard (n := 2); omega
  obtain ⟨P, hPinj, hPpath, hPdisj⟩ :=
    (isVertexConnected_iff_forall_exists_paths (G := G) hcard).mp hconn2 u v huv
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  have hcyc_q := (hPdisj h01).isCycle_append_reverse (hPpath 0) (hPpath 1) (fun h ↦ h01 (hPinj h))
  have hq_lt := hG _ hcyc_q; rw [Walk.length_append, Walk.length_reverse] at hq_lt
  have hq1_pos := length_pos_of_ne_endpoints (P 1) huv
  have hq0_le : (P 0).length ≤ k - 2 := by omega
  have hchord : ∀ ⦃c d : ℕ⦄, c ≤ p.length → d ≤ p.length →
      ∀ (r : G.Walk (p.getVert c) (p.getVert d)), r.IsPath → 1 ≤ r.length →
        (∀ z ∈ r.support, z ∈ p.support → z = p.getVert c ∨ z = p.getVert d) →
        max c d - min c d ≤ k - 2 := by
    intro c d hc hd r hr hrpos hinter; by_contra hgt; push Not at hgt
    have hv_ne : p.getVert c ≠ p.getVert d := fun h ↦
      (by omega : c ≠ d) ((getVert_inj_of_isPath hp hc hd).mp h)
    obtain ⟨seg, hseg, hseglen, hsegsupp⟩ :=
      pathSeg_exists hp (min_le_max (a := c) (b := d)) (max_le hc hd)
    have hseg_walk : ∃ p' : G.Walk (p.getVert c) (p.getVert d),
        p'.IsPath ∧ p'.length = max c d - min c d ∧ ∀ z ∈ p'.support, z ∈ p.support := by
      by_cases hle : c ≤ d
      · refine ⟨seg.copy (congrArg p.getVert (min_eq_left hle))
            (congrArg p.getVert (max_eq_right hle)), by simpa using hseg,
            by simpa using hseglen, fun z hz ↦ ?_⟩
        rw [Walk.support_copy, hsegsupp] at hz; obtain ⟨m, _, _, rfl⟩ := hz
        exact p.getVert_mem_support m
      · refine ⟨seg.reverse.copy (congrArg p.getVert (max_eq_left (le_of_not_ge hle)))
            (congrArg p.getVert (min_eq_right (le_of_not_ge hle))), by simpa using hseg.reverse,
            by simpa [Walk.length_reverse] using hseglen, fun z hz ↦ ?_⟩
        rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse, hsegsupp] at hz
        obtain ⟨m, _, _, rfl⟩ := hz; exact p.getVert_mem_support m
    obtain ⟨p', hp', hp'len, hp'sub⟩ := hseg_walk
    have hdisj : p'.InternallyDisjoint r := Walk.internallyDisjoint_def.mpr fun z hzp' hzr ↦
      hinter z hzr (hp'sub z hzp')
    have hp'ne : p' ≠ r := fun heq ↦ by
      have hlen2 : 2 ≤ p'.length := by omega
      have h1 := p'.getVert_mem_support 1
      rcases hinter (p'.getVert 1) (heq ▸ h1) (hp'sub _ h1) with h0 | hL
      · exact absurd ((getVert_inj_of_isPath hp' (by omega) (by omega)).mp
          (h0.trans (Walk.getVert_zero p').symm)) (by omega)
      · exact absurd ((getVert_inj_of_isPath hp' (by omega) le_rfl).mp
          (hL.trans (Walk.getVert_length p').symm)) (by omega)
    have hcyc_pr := hdisj.isCycle_append_reverse hp' hr hp'ne
    have hlen_pr : k ≤ (p'.append r.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse]; omega
    exact not_lt_of_ge hlen_pr (hG _ hcyc_pr)
  let q₀' : G.Walk (p.getVert 0) (p.getVert p.length) :=
    (P 0).copy (Walk.getVert_zero p).symm (Walk.getVert_length p).symm
  have hbound := path_index_diff_le_of_isPath hp hchord q₀'.length (Nat.zero_le _) le_rfl
    q₀' (by simpa [q₀'] using hPpath 0) rfl
  rw [Walk.length_copy] at hbound
  have hmul : (P 0).length * (k - 2) ≤ (k - 2) * (k - 2) := Nat.mul_le_mul_right _ hq0_le
  have hdiff : max 0 p.length - min 0 p.length = p.length := by simp
  omega

private lemma exists_clique_path {V : Type*} {G : SimpleGraph V} {H : Finset V}
    (hcl : G.IsClique (H : Set V)) {x y : V} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = #H - 1 ∧ ∀ z ∈ p.support, z ∈ H := by
  classical
  suffices ∀ (M : Finset V) (x : V), x ∈ H → x ∉ M → y ∉ M → x ≠ y → (M : Set V) ⊆ (H : Set V) →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length = #M + 1 ∧ ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ M by
    obtain ⟨p, hp, hlen, hsup⟩ := this ((H.erase x).erase y) x hx (by simp) (by simp) hxy
      (fun z hz ↦ (mem_erase.mp (mem_erase.mp hz).2).2)
    have hMcard : #((H.erase x).erase y) + 1 = #H - 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
      have : 2 ≤ #H := one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩; omega
    refine ⟨p, hp, hlen.trans hMcard, fun z hz ↦ ?_⟩
    rcases hsup z hz with rfl | rfl | hzM <;> [exact hx; exact hy;
      exact (mem_erase.mp (mem_erase.mp hzM).2).2]
  intro M; induction M using Finset.induction with
  | empty =>
    intro x hx _ _ hxy _
    exact ⟨Walk.cons (hcl hx hy hxy) .nil, Walk.IsPath.nil.cons (by simp [hxy]), rfl,
      fun z hz ↦ by simpa using hz⟩
  | @insert a M ha ih =>
    intro x hx hxM hyM hxy hsub
    have haH : a ∈ H := hsub (mem_insert_self a M)
    have hyM' : y ∉ M := fun h ↦ hyM (mem_insert_of_mem h)
    have hay : a ≠ y := fun h ↦ hyM (h ▸ mem_insert_self a M)
    have hax : x ≠ a := fun h ↦ hxM (h ▸ mem_insert_self a M)
    obtain ⟨p, hp, hlen, hsup⟩ := ih a haH ha hyM' hay
      (Set.Subset.trans (coe_subset.mpr (subset_insert a M)) hsub)
    have hxp : x ∉ p.support := fun hm ↦ by
      rcases hsup x hm with rfl | rfl | hx'
      · exact hax rfl
      · exact hxy rfl
      · exact hxM (mem_insert_of_mem hx')
    refine ⟨Walk.cons (hcl hx haH hax) p, hp.cons hxp,
      by simp [hlen, card_insert_of_notMem ha], fun z hz ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzp
    · exact Or.inl rfl
    · rcases hsup z hzp with hza | rfl | hzM
      · exact Or.inr (Or.inr (hza ▸ mem_insert_self a M))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_insert_of_mem hzM))

private lemma exists_shortest_path_to_finset {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {w : V} (hw : w ∉ S) (hex : ∃ x ∈ S, G.Reachable w x) :
    ∃ (x : V) (_ : x ∈ S) (p : G.Walk w x),
      p.IsPath ∧ 1 ≤ p.length ∧ ∀ z ∈ p.support, z ∈ S → z = x := by
  classical
  have hexP : ∃ n, ∃ x ∈ S, ∃ p : G.Walk w x, p.IsPath ∧ p.length = n := by
    obtain ⟨x, hx, hr⟩ := hex; obtain ⟨p, hp⟩ := hr.exists_isPath
    exact ⟨p.length, x, hx, p, hp, rfl⟩
  obtain ⟨x, hxS, p, hp, hplen⟩ := Nat.find_spec hexP
  refine ⟨x, hxS, p, hp, ?_, fun z hzp hzS ↦ ?_⟩
  · cases p with | nil => exact absurd hxS hw | cons _ _ => simp
  · by_contra hzx
    let q := p.takeUntil z hzp
    have hqlt : q.length < p.length := by
      have hlen := congrArg Walk.length (Walk.take_spec p hzp); rw [Walk.length_append] at hlen
      have hdrop_pos : 0 < (p.dropUntil z hzp).length := by
        generalize hd : p.dropUntil z hzp = d
        cases d with | nil => exact absurd rfl hzx | cons _ _ => simp
      dsimp only [q]; omega
    exact Nat.find_min hexP (hplen ▸ hqlt) ⟨z, hzS, q, hp.takeUntil hzp, rfl⟩

/-- **Kopylov–Luo Core Clique Theorem**: in an edge-maximal `2`-connected `C_{≥ k}`-free graph
(`5 ≤ k`), the `⌊(k - 1) / 2⌋`-disintegration core is a clique. -/
theorem IsLongCycleFree.isClique_disintegrationCore_of_maximal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length) :
    G.IsClique (G.disintegrationCore ((k - 1) / 2) : Set V) := by
  let t := (k - 1) / 2
  intro u hu v hv huv; by_contra hadj
  exact not_exists_nonadj_between_of_maximal (by omega) hconn2 hG hmax (dX := t + 1) (dY := t + 1)
    (by omega) (fun _ hx ↦ lt_card_filter_adj_of_mem_disintegrationCore hx)
    (fun _ hy ↦ lt_card_filter_adj_of_mem_disintegrationCore hy) hu hv huv hadj

/-- **Kopylov–Luo Core Size Bounds**: if the `⌊(k - 1) / 2⌋`-core of an edge-maximal
`2`-connected `C_{≥ k}`-free graph (`5 ≤ k ≤ |V|`) is nonempty, then its cardinality lies in
`[⌊(k - 1) / 2⌋ + 2, k - 2]`. -/
theorem IsLongCycleFree.card_disintegrationCore_le_sub_two_of_maximal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hn : k ≤ Fintype.card V) (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length)
    (hne : (G.disintegrationCore ((k - 1) / 2)).Nonempty) :
    (k - 1) / 2 + 2 ≤ #(G.disintegrationCore ((k - 1) / 2)) ∧
      #(G.disintegrationCore ((k - 1) / 2)) ≤ k - 2 := by
  let t := (k - 1) / 2; let H := G.disintegrationCore t
  change t + 2 ≤ #H ∧ #H ≤ k - 2
  have hcl : G.IsClique (H : Set V) := hG.isClique_disintegrationCore_of_maximal hk hconn2 hmax
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := hne
    change v ∈ H at hv
    have hlt := lt_card_filter_adj_of_mem_disintegrationCore hv
    have hsub : H.filter (G.Adj v) ⊆ H.erase v := fun x hx ↦
      mem_erase.mpr ⟨(mem_filter.mp hx).2.ne', (mem_filter.mp hx).1⟩
    have hle := (card_le_card hsub).trans_eq (card_erase_of_mem hv)
    change t < #(H.filter (G.Adj v)) at hlt; omega
  · have hle1 : #H ≤ k - 1 := card_clique_le_of_isLongCycleFree (by omega) hG hcl
    by_contra hgt; have hcard : #H = k - 1 := by omega
    obtain ⟨w, hwH⟩ : ∃ w : V, w ∉ H := by
      by_contra hall; push Not at hall
      have hun := eq_univ_iff_forall.mpr hall; rw [hun, card_univ] at hcard; omega
    obtain ⟨x₀, hx₀⟩ := hne; change x₀ ∈ H at hx₀
    have hconn : G.Connected := hconn2.connected (by decide)
    obtain ⟨x, hxH, p₁, hp₁, hp₁len, hp₁int⟩ :=
      exists_shortest_path_to_finset hwH ⟨x₀, hx₀, hconn w x₀⟩
    obtain ⟨y₀, hy₀⟩ := card_pos.mp (by rw [card_erase_of_mem hxH, hcard]; omega : 0 < #(H.erase x))
    have hwx : w ∈ ({x}ᶜ : Set V) := fun h ↦ hwH (Set.mem_singleton_iff.mp h ▸ hxH)
    have hy0x : y₀ ∈ ({x}ᶜ : Set V) := fun h ↦ (mem_erase.mp hy₀).1 (Set.mem_singleton_iff.mp h)
    have hdel_conn : (G.induce ({x}ᶜ : Set V)).Preconnected :=
      (isVertexConnected_iff.mp hconn2).2 (by simp)
    let Hx : Finset ({x}ᶜ : Set V) := Finset.univ.filter fun u ↦ u.val ∈ H
    obtain ⟨⟨y, hyx⟩, hyHx, p₂', hp₂', _, hp₂'int⟩ := exists_shortest_path_to_finset
      (by simp [Hx, hwH] : (⟨w, hwx⟩ : ({x}ᶜ : Set V)) ∉ Hx)
      ⟨⟨y₀, hy0x⟩, by simp [Hx, (mem_erase.mp hy₀).2], hdel_conn _ _⟩
    let p₂ : G.Walk w y := p₂'.map (Embedding.induce ({x}ᶜ : Set V)).toHom
    have hp₂ : p₂.IsPath := hp₂'.map Subtype.val_injective
    have hyH : y ∈ H := by simpa [Hx] using hyHx
    have hsup2 : p₂.support = p₂'.support.map Subtype.val :=
      Walk.support_map (Embedding.induce ({x}ᶜ : Set V)).toHom p₂'
    have hp₂_no_x : x ∉ p₂.support := fun hx2 ↦ by
      rw [hsup2, List.mem_map] at hx2
      obtain ⟨⟨u, hux⟩, _, hu_eq⟩ := hx2; exact hux hu_eq
    have hp₂_int : ∀ z ∈ p₂.support, z ∈ H → z = y := fun z hz2 hzH ↦ by
      rw [hsup2, List.mem_map] at hz2
      obtain ⟨u, hu, rfl⟩ := hz2; exact congrArg Subtype.val (hp₂'int u hu (by simp [Hx, hzH]))
    let Idx : Finset ℕ := (Finset.range (p₁.length + 1)).filter fun i ↦ p₁.getVert i ∈ p₂.support
    have h0mem : 0 ∈ Idx := mem_filter.mpr
      ⟨mem_range.mpr (by omega), by rw [Walk.getVert_zero]; exact p₂.start_mem_support⟩
    obtain ⟨i, hiIdx, himax⟩ := exists_max_image Idx id ⟨0, h0mem⟩
    rw [mem_filter, mem_range] at hiIdx; set z := p₁.getVert i
    have hz1 : z ∈ p₁.support := p₁.getVert_mem_support i; have hz2 : z ∈ p₂.support := hiIdx.2
    have hzx : z ≠ x := fun h ↦ hp₂_no_x (h ▸ hz2)
    have hzH : z ∉ H := fun hzH' ↦ hzx (hp₁int z hz1 hzH')
    have hzy : z ≠ y := fun h ↦ hzH (h ▸ hyH)
    let q₁ : G.Walk z x := p₁.dropUntil z hz1; let q₂ : G.Walk z y := p₂.dropUntil z hz2
    have hq1_len : 1 ≤ q₁.length := length_pos_of_ne_endpoints q₁ hzx
    have hq2_len : 1 ≤ q₂.length := length_pos_of_ne_endpoints q₂ hzy
    have hspec := p₁.take_spec hz1
    have hlen_spec : (p₁.takeUntil z hz1).length + q₁.length = p₁.length := by
      have h := congrArg Walk.length hspec; rwa [Walk.length_append] at h
    have hk1_eq : (p₁.takeUntil z hz1).length = i := by
      have heq : p₁.getVert (p₁.takeUntil z hz1).length = p₁.getVert i := by
        have h := congrArg (fun r : G.Walk w x ↦ r.getVert (p₁.takeUntil z hz1).length) hspec.symm
        rwa [Walk.getVert_append, ite_eq_right_iff.mpr fun h' ↦ absurd h' (lt_irrefl _),
          Nat.sub_self, Walk.getVert_zero] at h
      exact (getVert_inj_of_isPath hp₁ (by omega) (by omega)).mp heq
    have hq_inter : ∀ v, v ∈ q₁.reverse.support → v ∈ q₂.support → v = z := fun v hv1 hv2 ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hv1
      obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hv1
      have hir : p₁.getVert (i + r) = q₁.getVert r := by
        have h := congrArg (fun u : G.Walk w x ↦ u.getVert (i + r)) hspec
        rw [Walk.getVert_append, ite_eq_right_iff.mpr (fun h' ↦ by omega),
          show i + r - (p₁.takeUntil z hz1).length = r by omega] at h
        exact h.symm
      have hir_mem : i + r ∈ Idx := mem_filter.mpr ⟨mem_range.mpr (by omega),
        hir ▸ Walk.support_dropUntil_subset_support p₂ hz2 hv2⟩
      have hle : i + r ≤ i := himax (i + r) hir_mem
      obtain rfl : r = 0 := by omega
      exact Walk.getVert_zero q₁
    let Q : G.Walk x y := q₁.reverse.append q₂
    have hQ : Q.IsPath := isPath_append_of_inter_eq (hp₁.dropUntil hz1).reverse
      (hp₂.dropUntil hz2) hq_inter
    have hQ_H : ∀ v ∈ Q.support, v ∈ H → v = x ∨ v = y := fun v hvQ hvH ↦ by
      rw [Walk.support_append, List.mem_append] at hvQ
      rcases hvQ with hv1 | hv2
      · rw [Walk.support_reverse, List.mem_reverse] at hv1
        exact Or.inl (hp₁int v (Walk.support_dropUntil_subset_support p₁ hz1 hv1) hvH)
      · exact Or.inr (hp₂_int v
          (Walk.support_dropUntil_subset_support p₂ hz2 (List.mem_of_mem_tail hv2)) hvH)
    obtain ⟨P, hP, hPlen, hPsupp⟩ := exists_clique_path hcl hxH hyH (Ne.symm hyx)
    have hdisj : P.InternallyDisjoint Q := Walk.internallyDisjoint_def.mpr fun v hvP hvQ ↦
      hQ_H v hvQ (hPsupp v hvP)
    have hzQ : z ∈ Q.support := by
      rw [Walk.support_append, List.mem_append, Walk.support_reverse, List.mem_reverse]
      exact Or.inl q₁.start_mem_support
    have hcyc_PQ := hdisj.isCycle_append_reverse hP hQ (fun h ↦ hzH (hPsupp z (h ▸ hzQ)))
    have hlen_PQ : k ≤ (P.append Q.reverse).length := by
      rw [Walk.length_append, Walk.length_reverse, hPlen, hcard, Walk.length_append,
        Walk.length_reverse]; omega
    exact not_lt_of_ge hlen_PQ (hG _ hcyc_PQ)

/-- **Kopylov–Luo Second Core Theorem**: if the `⌊(k - 1) / 2⌋`-core `H` of an edge-maximal
`2`-connected `C_{≥ k}`-free graph (`5 ≤ k ≤ |V|`) is nonempty, then lowering the threshold to
`k - #H` does not enlarge the core: `G.disintegrationCore (k - #H) = H`. -/
theorem IsLongCycleFree.disintegrationCore_sub_eq_of_maximal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k)
    (hn : k ≤ Fintype.card V) (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree k)
    (hmax : ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → ∃ p : G.Walk u v, p.IsPath ∧ k - 1 ≤ p.length)
    (hne : (G.disintegrationCore ((k - 1) / 2)).Nonempty) :
    G.disintegrationCore (k - #(G.disintegrationCore ((k - 1) / 2))) =
      G.disintegrationCore ((k - 1) / 2) := by
  let t := (k - 1) / 2; let H := G.disintegrationCore t
  let a := k - #H; let H' := G.disintegrationCore a
  have hbounds := hG.card_disintegrationCore_le_sub_two_of_maximal hk hn hconn2 hmax hne
  change t + 2 ≤ #H ∧ #H ≤ k - 2 at hbounds
  have hcl := hG.isClique_disintegrationCore_of_maximal hk hconn2 hmax
  refine Subset.antisymm ?_ (G.disintegrationCore_anti (by omega : a ≤ t))
  by_contra hnot; obtain ⟨v, hvH', hvH⟩ := Finset.not_subset.mp hnot
  obtain ⟨u, huH, huv_nonadj⟩ : ∃ u ∈ H, ¬ G.Adj u v := by
    by_contra hall; push Not at hall
    have hins : insert v H ⊆ H := subset_disintegrationCore fun w hw ↦ by
      rcases mem_insert.mp hw with rfl | hwH
      · have hle : #H ≤ #((insert w H).filter (G.Adj w)) := card_le_card fun z hz ↦
          mem_filter.mpr ⟨mem_insert_of_mem hz, (hall z hz).symm⟩
        change t < #((insert w H).filter (G.Adj w)); omega
      · exact (lt_card_filter_adj_of_mem_disintegrationCore hwH).trans_le
          (card_le_card (filter_subset_filter _ (subset_insert v H)))
    exact hvH (hins (mem_insert_self v H))
  have hdegH : ∀ x ∈ H, #H - 1 ≤ #(H.filter (G.Adj x)) := fun x hxH ↦
    card_erase_of_mem hxH ▸ card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨(mem_erase.mp hw).2, hcl hxH (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩
  exact not_exists_nonadj_between_of_maximal (by omega) hconn2 hG hmax (dX := #H - 1) (dY := a + 1)
    (by omega) hdegH (fun _ hy ↦ lt_card_filter_adj_of_mem_disintegrationCore hy)
    huH hvH' (fun h ↦ hvH (h ▸ huH)) huv_nonadj

end KopylovDisintegration

/-! ### Luo's clique bound and the mixed clique-plus-residual-edge bound -/

section LuoAndMixedBounds

private lemma choose_one_le_choose_of_add_one_le {j M : ℕ} (hj1 : 1 ≤ j) (hjM : j + 1 ≤ M) :
    M.choose 1 ≤ M.choose j := by
  induction M, hjM using Nat.le_induction with
  | base => simp | succ M _ ih =>
    have h2 := Nat.choose_succ_succ M (j - 1)
    simp only [Nat.succ_eq_add_one, show j - 1 + 1 = j by omega] at h2
    have := Nat.choose_pos (show j - 1 ≤ M by omega); simp [Nat.choose_one_right] at *; omega

private lemma choose_two_le_choose_of_add_two_le {r M : ℕ} (hr : 3 ≤ r) (hM : r + 2 ≤ M) :
    M.choose 2 ≤ M.choose r := by
  induction M, hM using Nat.le_induction with
  | base => rw [show r + 2 = 2 + r by omega]; exact (Nat.choose_symm_add (a := 2) (b := r)).le
  | succ M _ ih =>
    have h1 := Nat.choose_succ_succ M 1; have h2 := Nat.choose_succ_succ M (r - 1)
    simp only [Nat.succ_eq_add_one, Nat.choose_one_right, show r - 1 + 1 = r by omega] at h1 h2
    have h3 := choose_one_le_choose_of_add_one_le (j := r - 1) (M := M) (by omega) (by omega)
    rw [Nat.choose_one_right] at h3; change (M + 1).choose (1 + 1) ≤ (M + 1).choose r
    rw [h1, h2]; exact Nat.add_le_add h3 ih

private lemma choose_sub_add_le_choose {r M d : ℕ} (hr : 3 ≤ r) (hM : r + 1 ≤ M)
    (hd1 : 1 ≤ d) (hdM : d ≤ M) : (M - d).choose (r - 1) + d ≤ M.choose (r - 1) := by
  induction M, hM using Nat.le_induction generalizing d with
  | base =>
    have := choose_one_le_choose_of_add_one_le (j := r - 1) (M := r + 1) (by omega) (by omega)
    rw [Nat.choose_one_right] at this
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · have h := Nat.choose_symm_add (a := 1) (b := r - 1)
      rw [show 1 + (r - 1) = r by omega, Nat.choose_one_right, show r + 1 - 1 = r by omega] at *
      omega
    · rw [show r + 1 - 2 = r - 1 by omega, Nat.choose_self]; omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  | succ M _ ih =>
    by_cases ht : d = M + 1
    · rw [ht, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega), zero_add]
      simpa [Nat.choose_one_right] using
        choose_one_le_choose_of_add_one_le (j := r - 1) (M := M + 1) (by omega) (by omega)
    · have hp1 := Nat.choose_succ_succ (M - d) (r - 2); have hp2 := Nat.choose_succ_succ M (r - 2)
      simp only [Nat.succ_eq_add_one, show M - d + 1 = M + 1 - d by omega,
        show r - 2 + 1 = r - 1 by omega] at hp1 hp2
      have := ih hd1 (by omega); have := Nat.choose_le_choose (r - 2) (by omega : M - d ≤ M)
      omega

private lemma choose_add_le_max_choose {r t d₁ d₀ : ℕ} (hr : 3 ≤ r) (hd : d₁ + d₀ ≤ t) :
    d₁.choose (r - 1) + d₀ ≤ max (t.choose (r - 1)) t := by
  by_cases hd0 : d₀ = 0
  · rw [hd0, add_zero]; exact (Nat.choose_le_choose (r - 1) (by omega)).trans (le_max_left _ _)
  · by_cases hlt : d₁ < r - 1
    · rw [Nat.choose_eq_zero_of_lt hlt, zero_add]
      exact (by omega : d₀ ≤ t).trans (le_max_right _ _)
    · by_cases htr : t = r
      · rw [show d₁ = r - 1 by omega, Nat.choose_self]
        exact (by omega : 1 + d₀ ≤ t).trans (le_max_right _ _)
      · have hs :=
          choose_sub_add_le_choose hr (M := t) (d := t - d₁) (by omega) (by omega) (by omega)
        rw [show t - (t - d₁) = d₁ by omega] at hs
        exact (by omega : _ ≤ t.choose (r - 1)).trans (le_max_left _ _)

private lemma max_choose_step {r M d : ℕ} (hr : 3 ≤ r) (hM : r ≤ M) (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    max (M.choose r) (M.choose 2) + ((M - d).choose (r - 1) + d) ≤
      max ((M + 1).choose r) ((M + 1).choose 2) := by
  have hp2 := Nat.choose_succ_succ M 1
  simp only [Nat.succ_eq_add_one, Nat.choose_one_right] at hp2; by_cases hMr1 : M ≤ r + 1
  · have hle2 : M.choose r ≤ M.choose 2 := by
      rcases eq_or_lt_of_le hM with rfl | _
      · rw [Nat.choose_self]; exact Nat.choose_pos (by omega)
      · obtain rfl : M = r + 1 := by omega
        have h := Nat.choose_symm_add (a := 1) (b := r); rw [add_comm] at h; rw [← h]
        exact choose_one_le_choose_of_add_one_le (by omega) (by omega)
    have hstep : (M - d).choose (r - 1) + d ≤ M := by
      rcases (by omega : M - d < r - 1 ∨ M - d = r - 1 ∨ M - d = r) with h1 | h2 | h3
      · rw [Nat.choose_eq_zero_of_lt h1]; omega
      · rw [h2, Nat.choose_self]; omega
      · have h := Nat.choose_symm_add (a := 1) (b := r - 1)
        rw [show 1 + (r - 1) = r by omega, Nat.choose_one_right] at h; rw [h3, ← h]; omega
    rw [max_eq_right hle2]
    exact (by omega : M.choose 2 + _ ≤ M + M.choose 2).trans (hp2 ▸ le_max_right _ _)
  · have h2r := choose_two_le_choose_of_add_two_le hr (by omega : r + 2 ≤ M)
    have hsub := choose_sub_add_le_choose hr (by omega) hd1 hdM
    have hp_r := Nat.choose_succ_succ M (r - 1)
    simp only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at hp_r; rw [max_eq_left h2r]
    exact (by omega : M.choose r + _ ≤ M.choose (r - 1) + M.choose r).trans
      (hp_r ▸ le_max_left _ _)

private lemma mul_choose_le_mul_choose {r n m : ℕ} (hr : 2 ≤ r) (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    (m - 1) * n.choose r ≤ (n - 1) * m.choose r := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl | succ m hnm ih =>
    by_cases hnr : n < r; · simp [Nat.choose_eq_zero_of_lt hnr]
    have hp := Nat.choose_succ_succ m (r - 1)
    simp only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at hp
    have hid := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [show n - 1 + 1 = n by omega, show r - 1 + 1 = r by omega] at hid
    have hstep : n.choose r ≤ (n - 1) * m.choose (r - 1) := by
      have h2 : 2 * n.choose r ≤ 2 * ((n - 1) * m.choose (r - 1)) := by
        have := Nat.mul_le_mul_left (n.choose r) hr
        have := Nat.mul_le_mul (show n ≤ 2 * (n - 1) by omega)
          (Nat.choose_le_choose (r - 1) (by omega : n - 1 ≤ m))
        nlinarith
      omega
    have := show (m + 1 - 1) * n.choose r = (m - 1) * n.choose r + n.choose r by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega]; ring
    rw [hp, mul_add]; omega

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

private lemma mul_choose_two_le_mul_choose {r n k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1) : (k - 2) * n.choose 2 ≤ (n - 1) * (k - 1).choose r := by
  have h2n := two_mul_choose_two n; have h2k := two_mul_choose_two (k - 1)
  rw [show k - 1 - 1 = k - 2 by omega] at h2k
  have hle_r := choose_two_le_choose_of_add_two_le hr (show r + 2 ≤ k - 1 by omega)
  have h1 := Nat.mul_le_mul_left (n - 1) (Nat.mul_le_mul_right (k - 2) hnk)
  have h2 := Nat.mul_le_mul_left (n - 1) (Nat.mul_le_mul_left 2 hle_r); nlinarith

private lemma mul_choose_pred_le_two_mul_sub_one {r t : ℕ} (hr : 3 ≤ r) (ht : r - 1 ≤ t) :
    r * t.choose (r - 1) ≤ (2 * t - 1).choose (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    change 3 * t.choose 2 ≤ (2 * t - 1).choose 2
    have h1 := two_mul_choose_two t; have h2 := two_mul_choose_two (2 * t - 1)
    rw [show 2 * t - 1 - 1 = 2 * t - 2 by omega] at h2
    have : 2 * (3 * t.choose 2) ≤ 2 * (2 * t - 1).choose 2 := by
      zify [show 1 ≤ t by omega, show 1 ≤ 2 * t by omega, show 2 ≤ 2 * t by omega] at h1 h2 ⊢
      nlinarith
    omega
  | succ r hr3 ih =>
    have hc1 := Nat.choose_succ_right_eq t (r - 1)
    have hc2 := Nat.choose_succ_right_eq (2 * t - 1) (r - 1)
    rw [show r - 1 + 1 = r by omega, show t - (r - 1) = t + 1 - r by omega] at hc1
    rw [show r - 1 + 1 = r by omega, show 2 * t - 1 - (r - 1) = 2 * t - r by omega] at hc2
    have hrt : r ≤ t := by omega
    have hpoly : (r + 1) * (t + 1 - r) ≤ r * (2 * t - r) := by
      zify [show r ≤ t + 1 by omega, show r ≤ 2 * t by omega]; nlinarith
    have hmul : r * ((r + 1) * t.choose r) ≤ r * (2 * t - 1).choose r := by
      have h1 := Nat.mul_le_mul_right (t.choose (r - 1)) hpoly
      have h2 := Nat.mul_le_mul_left (2 * t - r) (ih (by omega)); nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma mul_choose_pred_le_choose {r k t : ℕ} (hr : 2 ≤ r) (hk : 5 ≤ k) (ht2 : 2 ≤ t)
    (htk : t ≤ (k - 1) / 2) : (k - 2) * t.choose (r - 1) ≤ (k - 1).choose r := by
  by_cases hr2 : r = 2
  · subst hr2; rw [Nat.choose_one_right]
    have h2k := two_mul_choose_two (k - 1); rw [show k - 1 - 1 = k - 2 by omega] at h2k
    have hmul : 2 * ((k - 2) * t) ≤ 2 * (k - 1).choose 2 := by
      rw [h2k, mul_left_comm, mul_comm (k - 2) (2 * t)]
      exact Nat.mul_le_mul_right _ (by nlinarith [show 2 * t ≤ k - 1 by omega])
    omega
  · by_cases htr : t < r - 1
    · simp [Nat.choose_eq_zero_of_lt htr]
    · have h1 := (mul_choose_pred_le_two_mul_sub_one (r := r) (t := t) (by omega)
        (by omega)).trans (Nat.choose_le_choose (r - 1) (by omega : 2 * t - 1 ≤ k - 2))
      have hid := Nat.add_one_mul_choose_eq (k - 2) (r - 1)
      rw [show k - 2 + 1 = k - 1 by omega, show r - 1 + 1 = r by omega] at hid
      exact Nat.le_of_mul_le_mul_left (calc r * ((k - 2) * t.choose (r - 1))
          = (k - 2) * (r * t.choose (r - 1)) := by ring
        _ ≤ (k - 1) * (k - 2).choose (r - 1) := Nat.mul_le_mul (by omega) h1
        _ = r * (k - 1).choose r := by rw [hid, mul_comm]) (by omega)

private lemma mul_max_le_of_le {a b c d : ℕ} (h1 : a * b ≤ d) (h2 : a * c ≤ d) :
    a * max b c ≤ d := by
  rcases le_total b c with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]

private lemma mul_max_choose_pred_le_choose {r k t : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    (ht2 : 2 ≤ t) (htk : t ≤ (k - 1) / 2) :
    (k - 2) * max (t.choose (r - 1)) t ≤ (k - 1).choose r :=
  mul_max_le_of_le (mul_choose_pred_le_choose (by omega) (by omega) ht2 htk) (by
    have h2k := two_mul_choose_two (k - 1); rw [show k - 1 - 1 = k - 2 by omega] at h2k
    have h2r := choose_two_le_choose_of_add_two_le hr (show r + 2 ≤ k - 1 by omega)
    have hle2 : 2 * ((k - 2) * t) ≤ 2 * (k - 1).choose 2 := by
      rw [h2k, mul_left_comm, mul_comm (k - 2) (2 * t)]
      exact Nat.mul_le_mul_right _ (by nlinarith [show 2 * t ≤ k - 1 by omega])
    have := hle2.trans (Nat.mul_le_mul_left 2 h2r); omega)

private lemma peel_step_mul_le {k n t a b B c : ℕ} (htk : t + 1 ≤ k) (hnk : k ≤ n)
    (ha : (k - 2) * a ≤ (k - t - 1) * B) (hb : (k - 2) * b ≤ B) (hf : c ≤ a + (n - (k - t)) * b) :
    (k - 2) * c ≤ (n - 1) * B := by
  have h1 := Nat.mul_le_mul_left (k - 2) hf
  rw [mul_add, mul_left_comm (k - 2) (n - (k - t)) b] at h1
  have h2 := Nat.mul_le_mul_left (n - (k - t)) hb
  have h3 : (k - t - 1) * B + (n - (k - t)) * B = (n - 1) * B := by
    rw [← add_mul, show (k - t - 1) + (n - (k - t)) = n - 1 by omega]
  nlinarith

private lemma card_cliqueFinsetOn_le_erase_add_choose {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} {s : ℕ} :
    #(G.cliqueFinsetOn S s) ≤
      #(G.cliqueFinsetOn (S.erase u) s) + (#(S.filter (G.Adj u))).choose (s - 1) := by
  rw [← Finset.card_filter_add_card_filter_not (s := G.cliqueFinsetOn S s) (p := (u ∈ ·)),
    add_comm]
  refine Nat.add_le_add (card_le_card fun t ht ↦ ?_) ?_
  · simp only [mem_filter, mem_cliqueFinsetOn_iff] at ht ⊢
    exact ⟨subset_erase.mpr ⟨ht.1.1, ht.2⟩, ht.1.2⟩
  · rw [← card_powersetCard (s - 1) (S.filter (G.Adj u))]
    refine card_le_card_of_injOn (fun t ↦ t.erase u) (fun t ht ↦ ?_) fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
    · simp only [mem_coe, mem_filter, mem_cliqueFinsetOn_iff] at ht
      rw [mem_coe, mem_powersetCard]
      exact ⟨fun w hw ↦ mem_filter.mpr ⟨ht.1.1 (mem_erase.mp hw).2,
        ht.1.2.isClique ht.2 (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩,
        by rw [card_erase_of_mem ht.2, ht.1.2.card_eq]⟩
    · simp only [mem_coe, mem_filter] at ht₁ ht₂; dsimp only at heq
      rw [← insert_erase ht₁.2, ← insert_erase ht₂.2, heq]

private def sdiffEdgesOn {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (S : Finset V) :
    Finset (Sym2 V) := (G₀.edgeFinset \ G₁.edgeFinset).filter fun e ↦ ∀ x ∈ e, x ∈ S

private lemma card_sdiff_induce_eq_sdiffEdgesOn {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (S : Finset V) :
    #((G₀.induce (S : Set V)).edgeFinset \ (G₁.induce (S : Set V)).edgeFinset) =
      #(sdiffEdgesOn G₀ G₁ S) := by
  refine card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
  · rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he; rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1, by simpa [mem_edgeFinset] using
      he.2⟩, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
  · rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩),
      mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1.1, by simpa [mem_edgeFinset] using he.1.2⟩, rfl⟩

private lemma card_sdiffEdgesOn_le_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {S : Finset V} {u : V} :
    #(sdiffEdgesOn G₀ G₁ S) ≤ #(sdiffEdgesOn G₀ G₁ (S.erase u)) +
      #((S.erase u).filter fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w) := by
  rw [← Finset.card_filter_add_card_filter_not (s := sdiffEdgesOn G₀ G₁ S) (p := (u ∈ ·)),
    add_comm]
  refine Nat.add_le_add (card_le_card fun e he ↦ ?_) ?_
  · rw [mem_filter, sdiffEdgesOn, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, fun x hx ↦ mem_erase.mpr ⟨fun h ↦ he.2 (h ▸ hx), he.1.2 x hx⟩⟩
  · refine (card_le_card (t := ((S.erase u).filter
      fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w).image fun w ↦ s(u, w)) fun e he ↦ ?_).trans card_image_le
    rw [mem_filter, sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩; rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr
        ⟨he.1.1.1.ne.symm, he.1.2 b (Sym2.mem_mk_right u b)⟩, he.1.1.1, he.1.1.2⟩, rfl⟩
    · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr
        ⟨he.1.1.1.ne, he.1.2 a (Sym2.mem_mk_left a u)⟩, he.1.1.1.symm, fun h ↦ he.1.1.2 h.symm⟩,
        Sym2.eq_swap⟩

private lemma card_cliqueFinsetOn_add_sdiffEdgesOn_top_le {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 3 ≤ r) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] (S : Finset V) :
    #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn ⊤ G₁ S) ≤ max ((#S).choose r) ((#S).choose 2) := by
  induction hM : #S using Nat.strongRecOn generalizing S with
  | ind M ih =>
    by_cases hcliq : G₁.IsClique (S : Set V)
    · have hsdiff : sdiffEdgesOn ⊤ G₁ S = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases e with ⟨a, b⟩
        rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
        exact he.1.2 (hcliq (he.2 a (Sym2.mem_mk_left a b)) (he.2 b (Sym2.mem_mk_right a b))
          he.1.1)
      rw [hsdiff, card_empty, add_zero]
      exact (G₁.card_cliqueFinsetOn_le S r).trans (hM ▸ le_max_left _ _)
    · simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hcliq
      obtain ⟨u, huS, v, hvS, huv, hnadj⟩ := hcliq
      have hSe_card : #(S.erase u) = M - 1 := by rw [card_erase_of_mem huS, hM]
      have hM2 : 2 ≤ M := hM ▸ (card_pair huv).symm.le.trans (card_le_card fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz' <;> [exact huS; exact mem_singleton.mp hz' ▸ hvS])
      let N₁ := (S.erase u).filter (G₁.Adj u); let N₀ := (S.erase u).filter fun w ↦ ¬ G₁.Adj u w
      have hd1 : 1 ≤ #N₀ :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨huv.symm, hvS⟩, hnadj⟩⟩
      have hpart : #N₁ + #N₀ = M - 1 := by simpa [N₁, N₀, hSe_card] using
        Finset.card_filter_add_card_filter_not (s := S.erase u) (G₁.Adj u)
      have hstep1 := card_cliqueFinsetOn_le_erase_add_choose G₁ (S := S) (u := u) (s := r)
      have hstep2 := card_sdiffEdgesOn_le_erase_add ⊤ G₁ (S := S) (u := u)
      rw [show S.filter (G₁.Adj u) = N₁ by ext w; simp only [N₁, mem_filter, mem_erase]; exact
        ⟨fun ⟨hw, ha⟩ ↦ ⟨⟨ha.ne.symm, hw⟩, ha⟩, fun ⟨⟨_, hw⟩, ha⟩ ↦ ⟨hw, ha⟩⟩] at hstep1
      rw [show ((S.erase u).filter fun w ↦ (⊤ : SimpleGraph V).Adj u w ∧ ¬ G₁.Adj u w) = N₀ by
        ext w; simp only [N₀, mem_filter, mem_erase, top_adj]
        exact ⟨fun ⟨hw, _, hn⟩ ↦ ⟨hw, hn⟩, fun ⟨hw, hn⟩ ↦ ⟨hw, hw.1.symm, hn⟩⟩] at hstep2
      have hih := ih (M - 1) (by omega) (S.erase u) hSe_card; by_cases hMr : M ≤ r
      · have hM1_r : (M - 1).choose r ≤ (M - 1).choose 2 := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        have hp2 := Nat.choose_succ_succ (M - 1) 1
        simp only [Nat.succ_eq_add_one, Nat.choose_one_right, show M - 1 + 1 = M by omega] at hp2
        rw [Nat.choose_eq_zero_of_lt (by omega : #N₁ < r - 1)] at hstep1; rw [max_eq_right hM1_r]
          at hih; exact (by omega : _ ≤ (M - 1) + (M - 1).choose 2).trans (hp2 ▸ le_max_right _ _)
      · have hmstep := max_choose_step hr (M := M - 1) (d := #N₀) (by omega) hd1 (by omega)
        rw [show M - 1 + 1 = M by omega, show M - 1 - #N₀ = #N₁ by omega] at hmstep; omega

private lemma peel_bound_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t m : ℕ} (f : Finset V → ℕ) (B c : ℕ)
    (hbase : ∀ S, #S = m → G.disintegrationCore t ⊆ S → f S ≤ B)
    (hstep : ∀ S, ∀ u ∈ S, #(S.filter (G.Adj u)) ≤ t → f S ≤ f (S.erase u) + c)
    {S : Finset V} (hcore : G.disintegrationCore t ⊆ S) (hm : #(G.disintegrationCore t) ≤ m)
    (hmS : m ≤ #S) : f S ≤ B + (#S - m) * c := by
  induction hs : #S - m generalizing S with
  | zero => simpa [show #S = m by omega] using hbase S (by omega) hcore
  | succ s ih =>
    have hex : ∃ u ∈ S, #(S.filter (G.Adj u)) ≤ t := by
      by_contra hall; push Not at hall
      have := (card_le_card (subset_disintegrationCore hall)).trans hm; omega
    obtain ⟨u, huS, hdeg⟩ := hex
    have hih := ih (S := S.erase u) (disintegrationCore_subset_erase_of_card_filter_le hcore hdeg)
      (by rw [card_erase_of_mem huS]; omega) (by rw [card_erase_of_mem huS]; omega)
    calc f S ≤ f (S.erase u) + c := hstep S u huS hdeg
      _ ≤ (B + s * c) + c := Nat.add_le_add_right hih c
      _ = B + (s + 1) * c := by ring

private lemma peel_cliqueFinsetOn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t m r : ℕ} {S : Finset V}
    (hcore : G.disintegrationCore t ⊆ S) (hm : #(G.disintegrationCore t) ≤ m) (hmS : m ≤ #S) :
    #(G.cliqueFinsetOn S r) ≤ m.choose r + (#S - m) * t.choose (r - 1) :=
  peel_bound_aux (G := G) (fun S ↦ #(G.cliqueFinsetOn S r)) (m.choose r) (t.choose (r - 1))
    (fun S hS _ ↦ by rw [← hS]; exact G.card_cliqueFinsetOn_le S r)
    (fun S u _ hdeg ↦ (card_cliqueFinsetOn_le_erase_add_choose G).trans
      (Nat.add_le_add_left (Nat.choose_le_choose _ hdeg) _)) hcore hm hmS

/-- Peeling bound for `r`-cliques relative to `G.disintegrationCore t`:
`#(G.cliqueFinset r) ≤ #(G.cliqueFinsetOn (G.disintegrationCore t) r) +
  (Fintype.card V - #(G.disintegrationCore t)) * t.choose (r - 1)`. -/
theorem card_cliqueFinset_le_of_disintegrationCore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t r : ℕ} :
    #(G.cliqueFinset r) ≤ #(G.cliqueFinsetOn (G.disintegrationCore t) r) +
      (Fintype.card V - #(G.disintegrationCore t)) * t.choose (r - 1) := by
  simpa [card_cliqueFinsetOn_univ, card_univ] using peel_bound_aux (G := G)
    (fun S ↦ #(G.cliqueFinsetOn S r)) #(G.cliqueFinsetOn (G.disintegrationCore t) r)
    (t.choose (r - 1)) (fun S hS hsub ↦ by rw [← eq_of_subset_of_card_le hsub hS.le])
    (fun S u _ hdeg ↦ (card_cliqueFinsetOn_le_erase_add_choose G).trans
      (Nat.add_le_add_left (Nat.choose_le_choose _ hdeg) _))
    (subset_univ _) le_rfl (by rw [card_univ]; exact card_le_univ _)

/-- Stronger peeling bound when `G.disintegrationCore t = ∅` and `t ≤ Fintype.card V`:
`#(G.cliqueFinset r) ≤ t.choose r + (Fintype.card V - t) * t.choose (r - 1)`. -/
theorem card_cliqueFinset_le_of_disintegrationCore_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t r : ℕ}
    (hempty : G.disintegrationCore t = ∅) (ht : t ≤ Fintype.card V) :
    #(G.cliqueFinset r) ≤ t.choose r + (Fintype.card V - t) * t.choose (r - 1) := by
  simpa [card_cliqueFinsetOn_univ, card_univ] using peel_cliqueFinsetOn_le (G := G) (t := t)
    (m := t) (r := r) (S := Finset.univ) (hempty ▸ Finset.empty_subset _) (by simp [hempty])
    (by simpa [card_univ] using ht)

private lemma peel_mixed_le {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (hle : G₁ ≤ G₀)
    {t m r : ℕ} (hr : 3 ≤ r) {S : Finset V}
    (hcore : G₀.disintegrationCore t ⊆ S) (hm : #(G₀.disintegrationCore t) ≤ m) (hmS : m ≤ #S) :
    #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn G₀ G₁ S) ≤
      max (m.choose r) (m.choose 2) + (#S - m) * max (t.choose (r - 1)) t := by
  refine peel_bound_aux (G := G₀) (fun S ↦ #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn G₀ G₁ S))
    (max (m.choose r) (m.choose 2)) (max (t.choose (r - 1)) t) (fun S hS _ ↦ ?_)
    (fun S u _ hdeg ↦ ?_) hcore hm hmS
  · have hsub : sdiffEdgesOn G₀ G₁ S ⊆ sdiffEdgesOn ⊤ G₁ S := fun e he ↦ by
      rcases e with ⟨a, b⟩
      rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he ⊢
      exact ⟨⟨by simp [he.1.1.ne], he.1.2⟩, he.2⟩
    simpa [hS] using (Nat.add_le_add_left (card_le_card hsub) _).trans
      (card_cliqueFinsetOn_add_sdiffEdgesOn_top_le hr G₁ S)
  · let N₁ := S.filter (G₁.Adj u); let N₀ := (S.erase u).filter fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w
    have hdisj : Disjoint N₁ N₀ :=
      Finset.disjoint_left.mpr fun _ hw₁ hw₀ ↦ (mem_filter.mp hw₀).2.2 (mem_filter.mp hw₁).2
    have hunion : N₁ ∪ N₀ ⊆ S.filter (G₀.Adj u) := fun _ hw ↦ (mem_union.mp hw).elim
      (fun h₁ ↦ mem_filter.mpr ⟨(mem_filter.mp h₁).1, hle (mem_filter.mp h₁).2⟩)
      (fun h₀ ↦ mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp h₀).1).2, (mem_filter.mp h₀).2.1⟩)
    have hdel : (#N₁).choose (r - 1) + #N₀ ≤ max (t.choose (r - 1)) t :=
      choose_add_le_max_choose hr
        (by rw [← card_union_of_disjoint hdisj]; exact (card_le_card hunion).trans hdeg)
    exact ((Nat.add_le_add (card_cliqueFinsetOn_le_erase_add_choose G₁)
      (card_sdiffEdgesOn_le_erase_add G₀ G₁)).trans_eq (by ring)).trans
        (Nat.add_le_add_left hdel _)

private lemma exists_cover_of_not_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} (hn3 : 3 ≤ Fintype.card V) (hnot : ¬ G₀.IsVertexConnected 2) :
    ∃ V₁ V₂ : Finset V, V₁ ∪ V₂ = Finset.univ ∧ 1 ≤ #V₁ ∧ 1 ≤ #V₂ ∧
      #V₁ < Fintype.card V ∧ #V₂ < Fintype.card V ∧ (#V₁ - 1) + (#V₂ - 1) ≤ Fintype.card V - 1 ∧
      ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b := by
  classical
  have h3card : (3 : ℕ∞) ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hn3
  rw [isVertexConnected_two_iff] at hnot; by_cases hconn : G₀.Connected
  · obtain ⟨v, hv⟩ : ∃ v, G₀.IsCutVertex v := by
      by_contra h; push Not at h; exact hnot ⟨h3card, hconn, h⟩
    obtain ⟨x, y, hxv, hyv, _, hwalk⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    let V₁ := insert v (Finset.univ.filter fun z ↦ ∃ p : G₀.Walk x z, v ∉ p.support)
    let V₂ := insert v (Finset.univ \ V₁)
    have hcov : V₁ ∪ V₂ = Finset.univ := eq_univ_iff_forall.mpr fun z ↦
      if hz : z ∈ V₁ then mem_union_left _ hz
      else mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ z, hz⟩))
    have hint : V₁ ∩ V₂ = {v} := by
      ext z; simp only [V₂, mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ h₂.resolve_right (· h₁), fun h ↦ ⟨h ▸ mem_insert_self v _, Or.inl h⟩⟩
    have hx₁ : x ∈ V₁ := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ x,
      ⟨.nil, fun hm ↦ hxv (Walk.mem_support_nil_iff.mp hm).symm⟩⟩)
    have hy₂ : y ∈ V₂ := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ y, fun hy₁ ↦
      (mem_insert.mp hy₁).elim (fun h ↦ hyv h)
        fun hf ↦ (mem_filter.mp hf).2.elim fun p hp ↦ hp (hwalk p)⟩)
    have hV₁2 : 2 ≤ #V₁ := (card_pair hxv).symm.le.trans (card_le_card fun z hz ↦
      (mem_insert.mp hz).elim (· ▸ hx₁) fun h ↦ mem_singleton.mp h ▸ mem_insert_self v _)
    have hV₂2 : 2 ≤ #V₂ := (card_pair hyv).symm.le.trans (card_le_card fun z hz ↦
      (mem_insert.mp hz).elim (· ▸ hy₂) fun h ↦ mem_singleton.mp h ▸ mem_insert_self v _)
    have hsum := card_union_add_card_inter V₁ V₂
    rw [hcov, hint, card_univ, card_singleton] at hsum
    refine ⟨V₁, V₂, hcov, by omega, by omega, by omega, by omega, by omega,
      fun a ha₂ b hb₁ hadj ↦ hb₁ ?_⟩
    have hav : a ≠ v := fun h ↦ ha₂ (h ▸ mem_insert_self v _)
    have ha₁ : a ∈ V₁ := by_contra fun h ↦ ha₂ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ a, h⟩))
    obtain ⟨p, hp⟩ := (mem_filter.mp ((mem_insert.mp ha₁).resolve_left hav)).2
    have hbv : b ≠ v := fun h ↦ hb₁ (h ▸ mem_insert_self v _)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ b, p.append (Walk.cons hadj .nil),
      fun hm ↦ ((Walk.mem_support_append_iff ..).mp hm).elim (fun h₁ ↦ hp h₁) fun h₂ ↦ ?_⟩)
    rcases List.mem_cons.mp (Walk.support_cons .. ▸ h₂) with h | h' <;>
      [exact hav h.symm; exact hbv (Walk.mem_support_nil_iff.mp h').symm]
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have : Nonempty V := ⟨v⟩
    let V₁ := Finset.univ.filter (G₀.Reachable v); let V₂ := Finset.univ \ V₁
    have hcov : V₁ ∪ V₂ = Finset.univ := union_sdiff_of_subset (subset_univ _)
    have hV₂_ne : V₂.Nonempty := by_contra fun hE ↦ by
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hE
      exact hconn ⟨fun x y ↦ (mem_filter.mp (hE (mem_univ x))).2.symm.trans
        (mem_filter.mp (hE (mem_univ y))).2⟩
    have hsum := card_union_add_card_inter V₁ V₂; have hinter : V₁ ∩ V₂ = ∅ := by ext z; simp [V₂]
    rw [hcov, hinter, card_univ, card_empty] at hsum
    have hV₁1 : 1 ≤ #V₁ := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, Reachable.refl v⟩⟩
    have hV₂1 : 1 ≤ #V₂ := card_pos.mpr hV₂_ne
    exact ⟨V₁, V₂, hcov, hV₁1, hV₂1, by omega, by omega, by omega, fun a ha₂ b hb₁ hadj ↦
      hb₁ (mem_filter.mpr ⟨mem_univ b, (mem_filter.mp (by_contra fun h ↦
        ha₂ (mem_sdiff.mpr ⟨mem_univ a, h⟩))).2.trans hadj.reachable⟩)⟩

private lemma card_cliqueFinset_le_add_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₁.Adj] (hle : G₁ ≤ G₀) {r : ℕ} {V₁ V₂ : Finset V}
    (hcov : V₁ ∪ V₂ = Finset.univ) (hnocross : ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b) :
    #(G₁.cliqueFinset r) ≤ #(G₁.cliqueFinsetOn V₁ r) + #(G₁.cliqueFinsetOn V₂ r) := by
  refine (card_le_card (t := G₁.cliqueFinsetOn V₁ r ∪ G₁.cliqueFinsetOn V₂ r) fun K hK ↦ ?_).trans
    (card_union_le _ _); rw [mem_cliqueFinset_iff] at hK; by_cases hsub1 : K ⊆ V₁
  · exact mem_union_left _ ((G₁.mem_cliqueFinsetOn_iff).mpr ⟨hsub1, hK⟩)
  · refine mem_union_right _ ((G₁.mem_cliqueFinsetOn_iff).mpr ⟨fun a haK ↦ ?_, hK⟩)
    by_contra ha₂; obtain ⟨b, hbK, hb₁⟩ := not_subset.mp hsub1
    have hab : a ≠ b := fun h ↦ hb₁ (h ▸ (mem_union.mp (hcov ▸ mem_univ a)).resolve_right ha₂)
    exact hnocross a ha₂ b hb₁ (hle (hK.isClique haK hbK hab))

private lemma card_sdiff_le_add_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {V₁ V₂ : Finset V}
    (hcov : V₁ ∪ V₂ = Finset.univ) (hnocross : ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b) :
    #(G₀.edgeFinset \ G₁.edgeFinset) ≤ #(sdiffEdgesOn G₀ G₁ V₁) + #(sdiffEdgesOn G₀ G₁ V₂) := by
  refine (card_le_card (t := sdiffEdgesOn G₀ G₁ V₁ ∪ sdiffEdgesOn G₀ G₁ V₂) fun e he ↦ ?_).trans
    (card_union_le _ _); rcases e with ⟨a, b⟩
  have hadj : G₀.Adj a b := mem_edgeFinset.mp (mem_sdiff.mp he).1
  by_cases hsub1 : ∀ x ∈ s(a, b), x ∈ V₁
  · exact mem_union_left _ (mem_filter.mpr ⟨he, hsub1⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨he, fun x hx ↦ by_contra fun hx₂ ↦ ?_⟩)
    push Not at hsub1; obtain ⟨y, hy, hy₁⟩ := hsub1
    have hxy : x ≠ y := fun h ↦ hy₁ (h ▸ (mem_union.mp (hcov ▸ mem_univ x)).resolve_right hx₂)
    rcases Sym2.mem_iff.mp hx with hx' | hx' <;> rcases Sym2.mem_iff.mp hy with hy' | hy' <;>
      first | exact hxy (hx'.trans hy'.symm) | exact hnocross a (hx' ▸ hx₂) b (hy' ▸ hy₁) hadj |
        exact hnocross b (hx' ▸ hx₂) a (hy' ▸ hy₁) hadj.symm

private lemma strong_ind_bound_aux {k B : ℕ} (hk3 : 3 ≤ k)
    (P : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], Prop)
    (hP_ind : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj] (S : Finset W),
      P W H₀ H₁ → P S (H₀.induce S) (H₁.induce S))
    (f : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], ℕ)
    (hbase : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], 1 ≤ Fintype.card W → Fintype.card W ≤ k - 1 →
      H₀.IsLongCycleFree k → P W H₀ H₁ → (k - 2) * f W H₀ H₁ ≤ (Fintype.card W - 1) * B)
    (h2conn : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], k ≤ Fintype.card W → H₀.IsLongCycleFree k →
      P W H₀ H₁ → H₀.IsVertexConnected 2 → (k - 2) * f W H₀ H₁ ≤ (Fintype.card W - 1) * B)
    (hsplit : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj] {V₁ V₂ : Finset W}, V₁ ∪ V₂ = Finset.univ →
      (∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ H₀.Adj a b) → P W H₀ H₁ →
      f W H₀ H₁ ≤ f V₁ (H₀.induce V₁) (H₁.induce V₁) + f V₂ (H₀.induce V₂) (H₁.induce V₂))
    {V : Type*} [Fintype V] [DecidableEq V] (G₀ G₁ : SimpleGraph V)
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (hn : 1 ≤ Fintype.card V)
    (hG₀ : G₀.IsLongCycleFree k) (hP : P V G₀ G₁) :
    (k - 2) * f V G₀ G₁ ≤ (Fintype.card V - 1) * B := by
  suffices aux : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W]
      (H₀ H₁ : SimpleGraph W) [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], Fintype.card W = n →
      1 ≤ n → H₀.IsLongCycleFree k → P W H₀ H₁ → (k - 2) * f W H₀ H₁ ≤ (n - 1) * B from
    aux (Fintype.card V) V G₀ G₁ rfl hn hG₀ hP
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H₀ H₁ _ _ hW hn1 hH₀ hPW; by_cases hnk : n ≤ k - 1
    · simpa [hW] using hbase W H₀ H₁ (hW ▸ hn1) (hW ▸ hnk) hH₀ hPW
    by_cases hc2 : H₀.IsVertexConnected 2
    · simpa [hW] using h2conn W H₀ H₁ (by omega) hH₀ hPW hc2
    obtain ⟨V₁, V₂, hcov, hV₁1, hV₂1, _, _, hsum_le, hnocross⟩ :=
      exists_cover_of_not_isVertexConnected_two (G₀ := H₀) (by omega) hc2
    have hsub := Nat.mul_le_mul_left (k - 2) (hsplit W H₀ H₁ hcov hnocross hPW)
    have h1 := ih (#V₁) (by omega) V₁ (H₀.induce V₁) (H₁.induce V₁)
      (Fintype.card_coe V₁) hV₁1 (hH₀.induce _) (hP_ind W H₀ H₁ V₁ hPW)
    have h2 := ih (#V₂) (by omega) V₂ (H₀.induce V₂) (H₁.induce V₂)
      (Fintype.card_coe V₂) hV₂1 (hH₀.induce _) (hP_ind W H₀ H₁ V₂ hPW)
    exact (by linarith : (k - 2) * f W H₀ H₁ ≤ ((#V₁ - 1) + (#V₂ - 1)) * B).trans
      (Nat.mul_le_mul_right _ (hW ▸ hsum_le))

/-- **Luo's clique bound (2018)**: in any finite simple graph `G` on `Fintype.card V ≥ 1` vertices
containing no cycle of length at least `k` (`k ≥ 3`), for every `r ≥ 2`,
`(k - 2) * #(G.cliqueFinset r) ≤ (Fintype.card V - 1) * (k - 1).choose r`. -/
theorem IsLongCycleFree.card_cliqueFinset_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hn : 1 ≤ Fintype.card V) (hG : G.IsLongCycleFree k) :
    (k - 2) * #(G.cliqueFinset r) ≤ (Fintype.card V - 1) * (k - 1).choose r := by
  refine strong_ind_bound_aux hk (fun _ _ _ H₀ H₁ _ _ ↦ H₀ = H₁)
    (fun _ _ _ _ _ _ _ S h ↦ congrArg (·.induce S) h)
    (fun W _ _ _ H₁ _ _ ↦ #(H₁.cliqueFinset r)) ?_ ?_ ?_ G G hn hG rfl
  · intro W _ _ _ H₁ _ _ hn1 hnk _ _
    have hle : #(H₁.cliqueFinset r) ≤ (Fintype.card W).choose r := by
      rw [← H₁.card_cliqueFinsetOn_univ r, ← card_univ]; exact H₁.card_cliqueFinsetOn_le _ r
    exact (Nat.mul_le_mul_left _ hle).trans (mul_choose_le_mul_choose hr hn1 hnk)
  · intro W _ _ H₀ H₁ _ _ hnW hH₀ hEq hc2; subst hEq; by_cases hk5 : 5 ≤ k
    · obtain ⟨t, ht2, htk, hcore⟩ := hH₀.exists_card_disintegrationCore_le hk5 hnW hc2
      have hpeel := peel_cliqueFinsetOn_le (G := H₀) (t := t) (m := k - t) (r := r)
        (S := Finset.univ) (subset_univ _) hcore (by rw [card_univ]; omega)
      rw [H₀.card_cliqueFinsetOn_univ r, card_univ] at hpeel
      have hm1 := mul_choose_le_mul_choose hr (n := k - t) (m := k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hm1
      exact peel_step_mul_le (by omega) hnW hm1 (mul_choose_pred_le_choose hr hk5 ht2 htk) hpeel
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · exact (not_isVertexConnected_two_of_isLongCycleFree_three hc2 hH₀).elim
      · exact (not_isVertexConnected_two_of_isLongCycleFree_four (by omega) hc2 hH₀).elim
  · intro W _ _ H₀ _ _ _ V₁ V₂ hcov hnocross hEq; subst hEq
    rw [H₀.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₁ r,
      H₀.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₂ r]
    exact card_cliqueFinset_le_add_of_cover (r := r) le_rfl hcov hnocross

/-- **Mixed clique-plus-residual-edge bound**: if `G₀` is a finite simple graph on
`Fintype.card V ≥ 1` vertices containing no cycle of length at least `k`, and `G₁ ≤ G₀` is a
spanning subgraph, then for every `r ≥ 3` with `k ≥ r + 3`,
`(k - 2) * (#(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)) ≤
  (Fintype.card V - 1) * (k - 1).choose r`. -/
theorem IsLongCycleFree.card_cliqueFinset_add_sdiff_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hG₀ : G₀.IsLongCycleFree k) (hle : G₁ ≤ G₀) :
    (k - 2) * (#(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)) ≤
      (Fintype.card V - 1) * (k - 1).choose r := by
  refine strong_ind_bound_aux (by omega) (fun _ _ _ H₀ H₁ _ _ ↦ H₁ ≤ H₀)
    (fun _ _ _ _ _ _ _ _ h _ _ h' ↦ h h')
    (fun W _ _ H₀ H₁ _ _ ↦ #(H₁.cliqueFinset r) + #(H₀.edgeFinset \ H₁.edgeFinset))
    ?_ ?_ ?_ G₀ G₁ hn hG₀ hle
  · intro W _ _ H₀ H₁ _ _ hn1 hnk _ _
    have hsub : H₀.edgeFinset \ H₁.edgeFinset ⊆ sdiffEdgesOn ⊤ H₁ Finset.univ := fun e he ↦ by
      rcases e with ⟨a, b⟩; rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1.ne,
        by simpa [mem_edgeFinset] using he.2⟩, fun _ _ ↦ mem_univ _⟩
    have hbase : #(H₁.cliqueFinset r) + #(H₀.edgeFinset \ H₁.edgeFinset) ≤
        max ((Fintype.card W).choose r) ((Fintype.card W).choose 2) := by
      rw [← H₁.card_cliqueFinsetOn_univ r]
      exact (Nat.add_le_add_left (card_le_card hsub) _).trans
        (by simpa [card_univ] using card_cliqueFinsetOn_add_sdiffEdgesOn_top_le hr H₁ Finset.univ)
    have hm_r := mul_choose_le_mul_choose (by omega : 2 ≤ r) hn1 hnk
    rw [show k - 1 - 1 = k - 2 by omega] at hm_r; exact (Nat.mul_le_mul_left _ hbase).trans
      (mul_max_le_of_le hm_r (mul_choose_two_le_mul_choose hr hrk hn1 hnk))
  · intro W _ _ H₀ H₁ _ _ hnW hH₀ hleH hc2
    obtain ⟨t, ht2, htk, hcore⟩ := hH₀.exists_card_disintegrationCore_le (by omega) hnW hc2
    have hpeel := peel_mixed_le hleH hr (t := t) (m := k - t)
      (S := Finset.univ) (subset_univ _) hcore (by rw [card_univ]; omega)
    rw [H₁.card_cliqueFinsetOn_univ r, show sdiffEdgesOn H₀ H₁ Finset.univ =
      H₀.edgeFinset \ H₁.edgeFinset by ext e; simp [sdiffEdgesOn], card_univ] at hpeel
    have hm_r := mul_choose_le_mul_choose (by omega : 2 ≤ r) (n := k - t) (m := k - 1)
      (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at hm_r; exact peel_step_mul_le (by omega) hnW
      (mul_max_le_of_le hm_r (mul_choose_two_le_mul_choose hr hrk (by omega) (by omega)))
      (mul_max_choose_pred_le_choose hr hrk ht2 htk) hpeel
  · intro W _ _ H₀ H₁ _ _ V₁ V₂ hcov hnocross hleH
    rw [H₁.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₁ r,
      card_sdiff_induce_eq_sdiffEdgesOn H₀ H₁ V₁,
      H₁.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₂ r,
      card_sdiff_induce_eq_sdiffEdgesOn H₀ H₁ V₂]
    have h1 := card_cliqueFinset_le_add_of_cover (r := r) hleH hcov hnocross
    have h2 := card_sdiff_le_add_of_cover (G₁ := H₁) hcov hnocross; omega

private lemma choose_succ_eq_add {m s : ℕ} (hs : 1 ≤ s) :
    (m + 1).choose s = m.choose s + m.choose (s - 1) := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.choose_succ_succ, Nat.add_comm]; rfl

private lemma extremalCliqueCount_convex_step {n k r a : ℕ} (hr : 2 ≤ r) (ha : a + 2 ≤ k)
    (hn : k ≤ n) : 2 * extremalCliqueCount n k (a + 1) r ≤
      extremalCliqueCount n k a r + extremalCliqueCount n k (a + 2) r := by
  have hc1 : (k - a).choose r = (k - (a + 1)).choose r + (k - (a + 1)).choose (r - 1) := by
    rw [show k - a = (k - (a + 1)) + 1 by omega, choose_succ_eq_add (by omega)]
  have hc2 : (k - (a + 1)).choose r =
      (k - (a + 2)).choose r + (k - (a + 2)).choose (r - 1) := by
    rw [show k - (a + 1) = (k - (a + 2)) + 1 by omega, choose_succ_eq_add (by omega)]
  have ha1 : (a + 1).choose (r - 1) = a.choose (r - 1) + a.choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_succ_eq_add (m := a) (s := r - 1) (by omega)
  have ha2 : (a + 2).choose (r - 1) = (a + 1).choose (r - 1) + (a + 1).choose (r - 2) := by
    simpa [Nat.sub_sub] using choose_succ_eq_add (m := a + 1) (s := r - 1) (by omega)
  have h1 := Nat.choose_le_choose (r - 1) (show k - (a + 2) ≤ k - (a + 1) by omega)
  have h2 := Nat.choose_le_choose (r - 2) (show a ≤ a + 1 by omega)
  have h3 := Nat.choose_le_choose (r - 1) (show a + 1 ≤ a + 2 by omega)
  rw [extremalCliqueCount_eq_of_le (by omega) hn, extremalCliqueCount_eq_of_le (by omega) hn,
    extremalCliqueCount_eq_of_le (by omega) hn, show n - k + (a + 1) = (n - k + a) + 1 by omega,
    show n - k + (a + 2) = (n - k + a) + 2 by omega]
  nlinarith

/-- Discrete convexity of `SimpleGraph.extremalCliqueCount`: for `5 ≤ k ≤ n`, `2 ≤ r`, and
`2 ≤ a ≤ ⌊(k - 1) / 2⌋`, `extremalCliqueCount n k a r` is bounded by its endpoint values at
`2` and `⌊(k - 1) / 2⌋`. -/
theorem extremalCliqueCount_le_max_endpoints {n k a r : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (hr : 2 ≤ r) (ha2 : 2 ≤ a) (hat : a ≤ (k - 1) / 2) :
    extremalCliqueCount n k a r ≤
      max (extremalCliqueCount n k 2 r) (extremalCliqueCount n k ((k - 1) / 2) r) := by
  set t := (k - 1) / 2; let I := Finset.Icc 2 t
  obtain ⟨m, hmI, hmmax⟩ := exists_max_image I (fun x ↦ extremalCliqueCount n k x r)
    ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let Mset := I.filter fun x ↦ extremalCliqueCount n k x r = extremalCliqueCount n k m r
  have hMne : Mset.Nonempty := ⟨m, mem_filter.mpr ⟨hmI, rfl⟩⟩
  let a₀ := Mset.min' hMne; have ha₀_mem := min'_mem Mset hMne
  rw [mem_filter, mem_Icc] at ha₀_mem
  have ha₀_le : extremalCliqueCount n k a r ≤ extremalCliqueCount n k a₀ r := by
    rw [ha₀_mem.2]; exact hmmax a (mem_Icc.mpr ⟨ha2, hat⟩)
  by_cases hleft : a₀ = 2
  · rw [hleft] at ha₀_le; exact ha₀_le.trans (le_max_left _ _)
  · by_cases hright : a₀ = t
    · rw [hright] at ha₀_le; exact ha₀_le.trans (le_max_right _ _)
    · exfalso
      have hconv := extremalCliqueCount_convex_step (n := n) (k := k) (r := r) (a := a₀ - 1)
        hr (by omega) hn
      rw [show a₀ - 1 + 1 = a₀ by omega, show a₀ - 1 + 2 = a₀ + 1 by omega] at hconv
      have hprev_lt : extremalCliqueCount n k (a₀ - 1) r < extremalCliqueCount n k a₀ r := by
        have hle := hmmax (a₀ - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [← ha₀_mem.2] at hle
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem' : a₀ - 1 ∈ Mset := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, heq.trans ha₀_mem.2⟩
        have := min'_le Mset (a₀ - 1) hmem'; omega
      have hnext_le : extremalCliqueCount n k (a₀ + 1) r ≤ extremalCliqueCount n k a₀ r := by
        rw [ha₀_mem.2]; exact hmmax (a₀ + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      omega

private lemma empty_core_bound_le_extremalCliqueCount {n k r : ℕ} (hk : 5 ≤ k) (hn : k ≤ n)
    (hr : 2 ≤ r) :
    ((k - 1) / 2).choose r + (n - (k - 1) / 2) * ((k - 1) / 2).choose (r - 1) ≤
      extremalCliqueCount n k ((k - 1) / 2) r := by
  let t := (k - 1) / 2; rw [extremalCliqueCount_def]
  have hpasc1 := choose_succ_eq_add (m := t) (s := r) (by omega)
  by_cases hodd : k - t = t + 1
  · rw [hodd, hpasc1, show n - t = (n - (t + 1)) + 1 by omega]; nlinarith
  · have heven : k - t = t + 2 := by omega
    have h1 : (t + 2).choose r = (t + 1).choose r + (t + 1).choose (r - 1) := by
      rw [show t + 2 = (t + 1) + 1 by omega, choose_succ_eq_add (m := t + 1) (s := r) (by omega)]
    have h2 : (t + 1).choose (r - 1) = t.choose (r - 1) + t.choose (r - 2) := by
      simpa [Nat.sub_sub] using choose_succ_eq_add (m := t) (s := r - 1) (by omega)
    rw [heven, h1, hpasc1, h2, show n - t = (n - (t + 2)) + 2 by omega]
    nlinarith

/-- **Luo's Clique Bound for `2`-Connected `C_{≥ k}`-Free Graphs (2018)**: every `2`-connected
`C_{≥ k}`-free graph (`5 ≤ k ≤ |V|`) has at most
`max (extremalCliqueCount |V| k 2 r) (extremalCliqueCount |V| k ⌊(k - 1) / 2⌋ r)` cliques of
order `r ≥ 2`. -/
theorem IsLongCycleFree.card_cliqueFinset_le_max_extremalCliqueCount {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k r : ℕ} (hk : 5 ≤ k)
    (hn : k ≤ Fintype.card V) (hr : 2 ≤ r) (hconn2 : G.IsVertexConnected 2)
    (hG : G.IsLongCycleFree k) :
    #(G.cliqueFinset r) ≤ max (extremalCliqueCount (Fintype.card V) k 2 r)
      (extremalCliqueCount (Fintype.card V) k ((k - 1) / 2) r) := by
  obtain ⟨G', _, hGG', hG'cyc, hG'max⟩ := hG.exists_maximal
  have hG'2 := hconn2.mono hGG'
  have hcl_mono : #(G.cliqueFinset r) ≤ #(G'.cliqueFinset r) := card_le_card fun s hs ↦ by
    rw [mem_cliqueFinset_iff] at hs ⊢; exact ⟨hs.isClique.mono hGG', hs.card_eq⟩
  refine hcl_mono.trans ?_
  let t := (k - 1) / 2; let H := G'.disintegrationCore t
  by_cases hne : H.Nonempty
  · have hbounds := hG'cyc.card_disintegrationCore_le_sub_two_of_maximal hk hn hG'2 hG'max hne
    change t + 2 ≤ #H ∧ #H ≤ k - 2 at hbounds
    have hcore := hG'cyc.disintegrationCore_sub_eq_of_maximal hk hn hG'2 hG'max hne
    change G'.disintegrationCore (k - #H) = H at hcore
    let a := k - #H
    have hpeel := card_cliqueFinset_le_of_disintegrationCore G' (t := a) (r := r)
    change #(G'.cliqueFinset r) ≤ #(G'.cliqueFinsetOn (G'.disintegrationCore (k - #H)) r) +
      (Fintype.card V - #(G'.disintegrationCore (k - #H))) * a.choose (r - 1) at hpeel
    rw [hcore] at hpeel
    have hH_le := G'.card_cliqueFinsetOn_le H r
    have hbound_a : #(G'.cliqueFinset r) ≤ extremalCliqueCount (Fintype.card V) k a r := by
      rw [extremalCliqueCount_def, show k - a = #H by dsimp only [a]; omega]
      exact hpeel.trans (Nat.add_le_add_right hH_le _)
    exact hbound_a.trans (extremalCliqueCount_le_max_endpoints hk hn hr (by omega) (by omega))
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ((card_cliqueFinset_le_of_disintegrationCore_eq_empty G' hne (by omega)).trans
      (empty_core_bound_le_extremalCliqueCount hk hn hr)).trans (le_max_right _ _)

end LuoAndMixedBounds

/-! ### Non-vacuity and sharpness witnesses on `Fin 5` -/

section SharpnessWitnesses

/-- Any simple graph on fewer than `k` vertices is `k`-long-cycle-free. -/
theorem isLongCycleFree_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.IsLongCycleFree k := by
  classical
  intro u c hc; have hle : c.support.tail.toFinset.card ≤ Fintype.card V := card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    Nat.add_sub_cancel] at hle; omega

/-- Sharpness of Luo's clique bound on `(⊤ : SimpleGraph (Fin 5))` at `r = 3, k = 6`. -/
theorem card_cliqueFinset_top_fin5_mul_eq : (⊤ : SimpleGraph (Fin 5)).IsLongCycleFree 6 ∧
    (6 - 2) * #((⊤ : SimpleGraph (Fin 5)).cliqueFinset 3) =
      (Fintype.card (Fin 5) - 1) * (6 - 1).choose 3 :=
  ⟨isLongCycleFree_of_card_lt _ (by decide), by decide⟩

/-- Sharpness of the mixed bound on `G₀ = ⊤`, `G₁ = ⊥` over `Fin 5` at `r = 3, k = 6`. -/
theorem card_cliqueFinset_add_sdiff_bot_top_fin5_eq :
    (6 - 2) * (#((⊥ : SimpleGraph (Fin 5)).cliqueFinset 3) +
      #((⊤ : SimpleGraph (Fin 5)).edgeFinset \ (⊥ : SimpleGraph (Fin 5)).edgeFinset)) =
        (Fintype.card (Fin 5) - 1) * (6 - 1).choose 3 := by
  simp only [edgeFinset_bot, sdiff_empty]; decide

/-- Threshold sharpness on `(⊤ : SimpleGraph (Fin 5))`: it is not `5`-long-cycle-free. -/
theorem not_isLongCycleFree_five_top_fin5 : ¬ (⊤ : SimpleGraph (Fin 5)).IsLongCycleFree 5 := by
  intro h; have := h.card_cliqueFinset_mul_le (r := 3) (by decide) (by decide) (by decide)
  revert this; decide

end SharpnessWitnesses

end SimpleGraph
