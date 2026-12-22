module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Dirac's Minimal Separator and Simplicial Elimination Theorems for Chordal Graphs

This module proves Dirac's minimal vertex separator theorem, Dirac's simplicial-vertex theorem,
and the Fulkerson–Gross characterization of finite chordal graphs via perfect elimination orderings:

1. **Dirac's minimal separator theorem (`thm:sg_dirac_minimal_separators`)**:
   - Unconditional forward theorem `SimpleGraph.IsChordal.isClique_of_isMinVertexSep` on arbitrary
     (possibly infinite) vertex types `V : Type*`, and the full characterization
     `SimpleGraph.isChordal_iff_forall_isMinVertexSep_isClique` on finite vertex types.
2. **Dirac's simplicial-vertex theorem & Fulkerson–Gross equivalence
   (`thm:sg_dirac_simplicial_and_peo`)**:
   - Existence of two distinct non-adjacent simplicial vertices on every non-complete finite chordal
     graph (`SimpleGraph.IsChordal.exists_two_not_adj_isSimplicial_of_ne_top`), existence of a
     simplicial vertex on every nonempty finite chordal graph
     (`SimpleGraph.IsChordal.exists_isSimplicial`), equivalence with perfect elimination orderings
     (`SimpleGraph.isChordal_iff_exists_isPerfectElimination`), and the four-way `List.TFAE`
     equivalence (`SimpleGraph.tfae_isChordal`).

## Main declarations

- `SimpleGraph.IsChordal.isClique_of_isMinVertexSep`,
  `SimpleGraph.isChordal_iff_forall_isMinVertexSep_isClique`
- `SimpleGraph.IsChordal.exists_two_not_adj_isSimplicial_of_ne_top`,
  `SimpleGraph.IsChordal.exists_isSimplicial`,
  `SimpleGraph.isChordal_iff_exists_isPerfectElimination`, `SimpleGraph.tfae_isChordal`

## References

* Tom C. van der Zanden, Hans L. Bodlaender, *Computing Treewidth on the GPU*, arXiv:1709.09990
  (2017) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section MinimalSeparators

variable {V : Type*} {G : SimpleGraph V}

/-! ### Dirac's minimal vertex separator theorem -/

private lemma sep_reach_disjoint_and_not_adj {u v : V} {S : Set V} (hsep : G.IsVertexSep u v S)
    {a b : V} (ha : a ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S})
    (hb : b ∈ {z | z ∉ S ∧ ∃ r : G.Walk v z, ∀ w ∈ r.support, w ∉ S}) :
    a ≠ b ∧ ¬ G.Adj a b := by
  rcases ha with ⟨-, ra, hra⟩; rcases hb with ⟨-, rb, hrb⟩
  refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
  · subst h; obtain ⟨w, hw, hwS⟩ := hsep.2.2 (ra.append rb.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun h ↦ hra w h hwS) (fun h ↦ hrb w h hwS)
  · obtain ⟨w, hw, hwS⟩ := hsep.2.2 (ra.append (Walk.cons hadj rb.reverse))
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun h ↦ hra w h hwS) fun h ↦
      h.elim (fun h ↦ hra w (h ▸ ra.end_mem_support) hwS) (fun h ↦ hrb w h hwS)

private lemma exists_walk_internal_mem_of_isMinVertexSep {u v x y : V} {S : Set V}
    (hS : G.IsMinVertexSep u v S) (hx : x ∈ S) (hy : y ∈ S) :
    ∃ p : G.Walk x y, ∀ z ∈ p.support,
      z = x ∨ z = y ∨ z ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S} := by
  classical
  have path_to {t : V} (ht : t ∈ S) :
      ∃ p : G.Walk u t, p.IsPath ∧ ∀ z ∈ p.support, z = t ∨ z ∉ S := by
    have hwalk : ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∉ S \ {t} := by
      by_contra! hall
      exact ((Set.mem_sdiff t).mp (hS.2 Set.sdiff_subset
        ⟨fun h ↦ hS.1.1 h.1, fun h ↦ hS.1.2.1 h.1, hall⟩ ▸ ht)).2 rfl
    obtain ⟨w, hw⟩ := hwalk; obtain ⟨z, hz, hzS⟩ := hS.1.2.2 w
    have htw : t ∈ w.support := (by_contra fun hne ↦ hw z hz ⟨hzS, hne⟩) ▸ hz
    refine ⟨(w.takeUntil t htw).bypass, (w.takeUntil t htw).bypass_isPath, fun a ha ↦ ?_⟩
    have haw := w.support_takeUntil_subset_support htw
      ((w.takeUntil t htw).support_bypass_subset_support ha)
    exact em (a = t) |>.imp_right fun hat haS ↦ hw a haw ⟨haS, hat⟩
  have step {t : V} (ht : t ∈ S) {p : G.Walk u t} (hp : p.IsPath)
      (hps : ∀ z ∈ p.support, z = t ∨ z ∉ S) {z : V} (hz : z ∈ p.support) :
      z = t ∨ z ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S} :=
    (hps z hz).imp_right fun hznotS ↦ ⟨hznotS, p.takeUntil z hz, fun w hw ↦
      (hps w (p.support_takeUntil_subset_support hz hw)).resolve_left fun hwt ↦
        Walk.endpoint_notMem_support_takeUntil hp hz (fun h ↦ hznotS (h ▸ ht)) (hwt ▸ hw)⟩
  obtain ⟨px, hpx_path, hpx⟩ := path_to hx; obtain ⟨py, hpy_path, hpy⟩ := path_to hy
  refine ⟨px.reverse.append py, fun z hz ↦ ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
  exact hz.elim (fun hzx ↦ (step hx hpx_path hpx hzx).imp_right .inr)
    (fun hzy ↦ .inr (step hy hpy_path hpy hzy))

private lemma exists_shortest_walk_internal_mem {C : Set V} {x y : V} (hne : x ≠ y)
    (hnadj : ¬ G.Adj x y) (hex : ∃ p : G.Walk x y, ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.IsChordless ∧ 2 ≤ p.length ∧
      (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C) ∧ (∀ z ∈ p.support.tail, z = y ∨ z ∈ C) := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ p : G.Walk x y, p.length = n ∧
    ∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ C
  obtain ⟨p₀, hp₀⟩ := hex
  have hP0 : ∃ n, P n := ⟨p₀.length, p₀, rfl, hp₀⟩
  obtain ⟨p, hplen, hpsupp⟩ : P (Nat.find hP0) := Nat.find_spec hP0
  have hmin : ∀ q : G.Walk x y,
      (∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C) → p.length ≤ q.length :=
    fun q hq ↦ hplen ▸ Nat.find_min' hP0 ⟨q, rfl, hq⟩
  have hp_path : p.IsPath := p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp
    (hmin p.bypass fun z hz ↦ hpsupp z (p.support_bypass_subset_support hz)))
  have hp_len : 2 ≤ p.length := by
    rcases p with _ | ⟨hadj, _ | _⟩
    · exact (hne rfl).elim
    · exact (hnadj hadj).elim
    · simp
  refine ⟨p, hp_path, ?_, hp_len, hpsupp,
    fun z hz ↦ (hpsupp z (List.mem_of_mem_tail hz)).resolve_left
      fun hzx ↦ hp_path.start_notMem_tail_support (hzx ▸ hz)⟩
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  by_contra hnotMem
  obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  wlog hle : ia ≤ ib generalizing a b ia ib
  · rw [Sym2.eq_swap] at hnotMem
    exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
  have hlt : ia + 1 < ib := by
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
    · by_cases heq : ia + 1 = ib
      · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
          p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
      · omega
  let q : G.Walk x y :=
    ((p.take ia).copy rfl hia_eq).append (Walk.cons hadj ((p.drop ib).copy hib_eq rfl))
  have hq_supp : ∀ z ∈ q.support, z = x ∨ z = y ∨ z ∈ C := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz1 | hza | hz2
    · exact hpsupp z ((p.isSubwalk_take ia).support_subset (by simpa using hz1))
    · exact hza ▸ hpsupp a ha
    · exact hpsupp z ((p.isSubwalk_drop ib).support_subset (by simpa using hz2))
  have hq_len : q.length < p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
      Walk.drop_length]; omega
  exact absurd (hmin q hq_supp) (by omega)

/-- **Dirac's Minimal Vertex Separator Theorem (forward direction)**: in any chordal simple graph
`G` on an arbitrary (possibly infinite) vertex set `V`, every inclusion-minimal `u`–`v` vertex
separator `S` is a clique in `G`. -/
theorem IsChordal.isClique_of_isMinVertexSep (hG : G.IsChordal) {u v : V} {S : Set V}
    (hS : G.IsMinVertexSep u v S) : G.IsClique S := by
  intro x hx y hy hne
  by_contra hnadj
  let Cu : Set V := {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}
  let Cv : Set V := {z | z ∉ S ∧ ∃ r : G.Walk v z, ∀ w ∈ r.support, w ∉ S}
  have hCuCv := fun a (ha : a ∈ Cu) b (hb : b ∈ Cv) ↦ sep_reach_disjoint_and_not_adj hS.1 ha hb
  obtain ⟨p1, hp1_path, hp1_cl, hp1_len, hp1_supp, hp1_tail⟩ :=
    exists_shortest_walk_internal_mem (C := Cu) hne hnadj
      (exists_walk_internal_mem_of_isMinVertexSep hS hx hy)
  obtain ⟨p2, hp2_path, hp2_cl, hp2_len, hp2_supp, hp2_tail⟩ :=
    exists_shortest_walk_internal_mem (C := Cv) hne.symm (fun h ↦ hnadj h.symm)
      (exists_walk_internal_mem_of_isMinVertexSep hS.symm hy hx)
  have hdisj : p1.support.tail.Disjoint p2.support.tail := fun z hz1 hz2 ↦ by
    rcases hp1_tail z hz1 with rfl | hzCu <;> rcases hp2_tail z hz2 with hzx | hzCv
    · exact hne hzx.symm
    · exact hzCv.1 hy
    · exact hzCu.1 (hzx ▸ hx)
    · exact (hCuCv z hzCu z hzCv).1 rfl
  refine hG (hp1_path.isCycle_append hp2_path hdisj (.inl (by omega)))
    (by rw [Walk.length_append]; omega)
    (Walk.isChordless_iff_forall_mem_edges.mpr fun a b ha hb hadj ↦ ?_)
  rw [Walk.edges_append, List.mem_append]; rw [Walk.mem_support_append_iff] at ha hb
  have mem1 {z : V} (hz1 : z ∈ p1.support) (hz2 : z ∉ p2.support) : z ∈ Cu :=
    (hp1_supp z hz1).elim (fun h ↦ (hz2 (h ▸ p2.end_mem_support)).elim)
      (fun h ↦ h.elim (fun h' ↦ (hz2 (h' ▸ p2.start_mem_support)).elim) id)
  have mem2 {z : V} (hz2 : z ∈ p2.support) (hz1 : z ∉ p1.support) : z ∈ Cv :=
    (hp2_supp z hz2).elim (fun h ↦ (hz1 (h ▸ p1.end_mem_support)).elim)
      (fun h ↦ h.elim (fun h' ↦ (hz1 (h' ▸ p1.start_mem_support)).elim) id)
  by_cases ha1 : a ∈ p1.support <;> by_cases hb1 : b ∈ p1.support
  · exact .inl (hp1_cl.mem_edges ha1 hb1 hadj)
  · exact (em (a ∈ p2.support)).elim
      (fun ha2 ↦ .inr (hp2_cl.mem_edges ha2 (hb.resolve_left hb1) hadj))
      fun ha2 ↦ ((hCuCv a (mem1 ha1 ha2) b (mem2 (hb.resolve_left hb1) hb1)).2 hadj).elim
  · exact (em (b ∈ p2.support)).elim
      (fun hb2 ↦ .inr (hp2_cl.mem_edges (ha.resolve_left ha1) hb2 hadj))
      fun hb2 ↦ ((hCuCv b (mem1 hb1 hb2) a (mem2 (ha.resolve_left ha1) ha1)).2 hadj.symm).elim
  · exact .inr (hp2_cl.mem_edges (ha.resolve_left ha1) (hb.resolve_left hb1) hadj)

/-- **Dirac's Minimal Vertex Separator Characterization**: a simple graph `G` on a finite vertex
type `V` is chordal if and only if every inclusion-minimal `u`–`v` vertex separator in `G` is a
clique. -/
theorem isChordal_iff_forall_isMinVertexSep_isClique [Finite V] :
    G.IsChordal ↔ ∀ ⦃u v : V⦄ ⦃S : Set V⦄, G.IsMinVertexSep u v S → G.IsClique S := by
  refine ⟨fun hG u v S hS ↦ hG.isClique_of_isMinVertexSep hS, fun h u c hc hlen hcl ↦ ?_⟩
  obtain ⟨hne02, hnotMem02⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  obtain ⟨S, hS⟩ := G.exists_isMinVertexSep_of_ne_of_not_adj hne02 fun hadj ↦
    hnotMem02 (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)
  have hadj01 : G.Adj u (c.getVert 1) := by simpa using c.adj_getVert_succ (i := 0) (by omega)
  obtain ⟨w1, hw1, hw1S⟩ := hS.1.2.2 (.cons hadj01 (.cons (c.adj_getVert_succ (by omega)) .nil))
  have hx1S : c.getVert 1 ∈ S := by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hw1
    rcases hw1 with rfl | rfl | rfl | hnil
    · exact (hS.1.1 hw1S).elim
    · exact hw1S
    · exact (hS.1.2.1 hw1S).elim
    · exact (List.not_mem_nil hnil).elim
  obtain ⟨w2, hw2, hw2S⟩ := (IsVertexSep.symm hS.1).2.2 (c.drop 2)
  obtain ⟨i2, hi2_eq, hi2_le⟩ := Walk.mem_support_iff_exists_getVert.mp hw2
  have hlen2 : (c.drop 2).length = c.length - 2 := Walk.drop_length c 2
  have hw2_vert : w2 = c.getVert (2 + i2) := hi2_eq.symm.trans (c.drop_getVert 2 i2)
  have hi2_pos : 0 < i2 ∧ i2 < c.length - 2 := ⟨by
      by_contra h0; exact hS.1.2.1 (by simpa [hw2_vert, show i2 = 0 by omega] using hw2S), by
      by_contra hl; exact hS.1.1 (by simpa [hw2_vert, show 2 + i2 = c.length by omega] using hw2S)⟩
  have hne1j : c.getVert 1 ≠ c.getVert (2 + i2) := fun heq ↦ by
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) heq; omega
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp (hcl.mem_edges (c.getVert_mem_support 1)
    (c.getVert_mem_support (2 + i2)) (h hS hx1S (hw2_vert ▸ hw2S) hne1j))
  rcases Sym2.eq_iff.mp heq with ⟨hk1, hkj⟩ | ⟨hkj, hk1⟩
  · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hk1] at hkj
    have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hkj; omega
  · rw [hc.getVert_injOn' (by simp; omega) (by simp; omega) hkj] at hk1
    by_cases hlast : 2 + i2 + 1 = c.length
    · rw [hlast, c.getVert_length] at hk1
      have := hc.getVert_injOn' (by simp; omega) (by simp; omega) (c.getVert_zero.trans hk1); omega
    · have := hc.getVert_injOn' (by simp; omega) (by simp; omega) hk1; omega

end MinimalSeparators

section SimplicialAndPEO

variable {V : Type*} {G : SimpleGraph V}

/-! ### Simplicial vertices and perfect elimination orderings -/

private lemma exists_isSimplicial_mem_of_component {u : V} {S : Set V} (hScl : G.IsClique S)
    (Cu : Set V) (hCu_def : Cu = {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S})
    (huCu : u ∈ Cu)
    (hrec : (G.induce (Cu ∪ S) = ⊤) ∨ ∃ a b : ↥(Cu ∪ S), a ≠ b ∧
      ¬ (G.induce (Cu ∪ S)).Adj a b ∧ (G.induce (Cu ∪ S)).IsSimplicial a ∧
      (G.induce (Cu ∪ S)).IsSimplicial b) : ∃ s ∈ Cu, G.IsSimplicial s := by
  have hN : ∀ x ∈ Cu, G.neighborSet x ⊆ Cu ∪ S := fun x hx y hxy ↦ by
    by_cases hyS : y ∈ S
    · exact .inr hyS
    · rw [hCu_def] at hx ⊢; obtain ⟨_, rx, hrx⟩ := hx
      have hadj : G.Adj x y := hxy
      refine .inl ⟨hyS, rx.concat hadj, fun w hw ↦ ?_⟩
      rw [rx.concat_eq_append hadj, Walk.mem_support_append_iff, Walk.support_cons,
        Walk.support_nil] at hw
      rcases hw with hwx | hwxy
      · exact hrx w hwx
      · simp only [List.mem_cons] at hwxy
        rcases hwxy with rfl | rfl | hnil
        · exact hrx w rx.end_mem_support
        · exact hyS
        · exact (List.not_mem_nil hnil).elim
  have hlift (x : ↥(Cu ∪ S)) (hxCu : x.val ∈ Cu) (hxs : (G.induce (Cu ∪ S)).IsSimplicial x) :
      G.IsSimplicial x.val := fun a ha b hb hne ↦
    hxs (x := ⟨a, hN x.val hxCu ha⟩) ha (y := ⟨b, hN x.val hxCu hb⟩) hb (Subtype.coe_ne_coe.mp hne)
  rcases hrec with htop | ⟨a, b, hne, hnadj, hsa, hsb⟩
  · refine ⟨u, huCu, fun x hx y hy hne ↦ ?_⟩
    have hadj : (G.induce (Cu ∪ S)).Adj ⟨x, hN u huCu hx⟩ ⟨y, hN u huCu hy⟩ := by
      rw [htop, top_adj]; exact Subtype.coe_ne_coe.mp hne
    exact hadj
  · by_cases haCu : a.val ∈ Cu
    · exact ⟨a.val, haCu, hlift a haCu hsa⟩
    · by_cases hbCu : b.val ∈ Cu
      · exact ⟨b.val, hbCu, hlift b hbCu hsb⟩
      · exact (hnadj (hScl (a.property.resolve_left haCu) (b.property.resolve_left hbCu)
          (Subtype.coe_ne_coe.mpr hne))).elim

private lemma exists_two_not_adj_isSimplicial_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Finite W] (H : SimpleGraph W), Nat.card W = n → H.IsChordal → H ≠ ⊤ →
      ∃ s₁ s₂ : W, s₁ ≠ s₂ ∧ ¬ H.Adj s₁ s₂ ∧ H.IsSimplicial s₁ ∧ H.IsSimplicial s₂ := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H hn hH hne; classical
    let _ : Fintype W := Fintype.ofFinite W
    obtain ⟨u, v, huv_ne, huv_nadj⟩ := ne_top_iff_exists_not_adj.mp hne
    obtain ⟨S, hS⟩ := H.exists_isMinVertexSep_of_ne_of_not_adj huv_ne huv_nadj
    have hScl : H.IsClique S := hH.isClique_of_isMinVertexSep hS
    let Cu : Set W := {z | z ∉ S ∧ ∃ r : H.Walk u z, ∀ w ∈ r.support, w ∉ S}
    let Cv : Set W := {z | z ∉ S ∧ ∃ r : H.Walk v z, ∀ w ∈ r.support, w ∉ S}
    have huCu : u ∈ Cu := ⟨hS.1.1, .nil, by simp [hS.1.1]⟩
    have hvCv : v ∈ Cv := ⟨hS.1.2.1, .nil, by simp [hS.1.2.1]⟩
    have hCuCv := fun a (ha : a ∈ Cu) b (hb : b ∈ Cv) ↦ sep_reach_disjoint_and_not_adj hS.1 ha hb
    have card_lt {C : Set W} {w : W} (hw : w ∉ C ∪ S) : Nat.card ↥(C ∪ S) < n := by
      rw [← hn, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : ↥(C ∪ S) → W)
        Subtype.coe_injective (by rwa [Subtype.range_coe])
    have hcard_u := card_lt (C := Cu) (w := v) fun h ↦
      h.elim (fun hvCu ↦ (hCuCv v hvCu v hvCv).1 rfl) hS.1.2.1
    have hcard_v := card_lt (C := Cv) (w := u) fun h ↦
      h.elim (fun huCv ↦ (hCuCv u huCu u huCv).1 rfl) hS.1.1
    obtain ⟨s₁, hs₁Cu, hs₁⟩ := exists_isSimplicial_mem_of_component hScl Cu rfl huCu
      (em _ |>.imp_right fun htop ↦ ih _ hcard_u (H.induce (Cu ∪ S)) rfl (hH.induce _) htop)
    obtain ⟨s₂, hs₂Cv, hs₂⟩ := exists_isSimplicial_mem_of_component hScl Cv rfl hvCv
      (em _ |>.imp_right fun htop ↦ ih _ hcard_v (H.induce (Cv ∪ S)) rfl (hH.induce _) htop)
    exact ⟨s₁, s₂, (hCuCv s₁ hs₁Cu s₂ hs₂Cv).1, (hCuCv s₁ hs₁Cu s₂ hs₂Cv).2, hs₁, hs₂⟩

/-- **Dirac's Simplicial-Vertex Theorem**: every non-complete chordal simple graph on a finite
vertex type `V` possesses at least two distinct, non-adjacent simplicial vertices. -/
theorem IsChordal.exists_two_not_adj_isSimplicial_of_ne_top [Finite V] (hG : G.IsChordal)
    (hne : G ≠ ⊤) :
    ∃ s₁ s₂ : V, s₁ ≠ s₂ ∧ ¬ G.Adj s₁ s₂ ∧ G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ :=
  exists_two_not_adj_isSimplicial_aux (Nat.card V) G rfl hG hne

/-- Every chordal simple graph on a nonempty finite vertex type possesses at least one simplicial
vertex. -/
theorem IsChordal.exists_isSimplicial [Finite V] [Nonempty V] (hG : G.IsChordal) :
    ∃ s : V, G.IsSimplicial s := by
  by_cases htop : G = ⊤
  · exact htop ▸ ⟨Classical.arbitrary V, isSimplicial_top _⟩
  · obtain ⟨s₁, -, -, -, hs₁, -⟩ := hG.exists_two_not_adj_isSimplicial_of_ne_top htop
    exact ⟨s₁, hs₁⟩

private lemma exists_isPerfectElimination_aux :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W), Fintype.card W = n →
      (∀ S : Set W, S.Nonempty → ∃ s : S, (H.induce S).IsSimplicial s) →
      ∃ σ : Fin n ≃ W, H.IsPerfectElimination σ
  | 0, W, _, _, hn, _ =>
    have : IsEmpty W := Fintype.card_eq_zero_iff.mp hn
    ⟨Equiv.equivOfIsEmpty (Fin 0) W, fun i ↦ Fin.elim0 i⟩
  | m + 1, W, _, H, hn, hS => by
    classical
    obtain ⟨⟨v₀, _⟩, hv₀⟩ := hS Set.univ
      (Set.nonempty_iff_univ_nonempty.mp (Fintype.card_pos_iff.mp (by omega)))
    have hv₀' : H.IsSimplicial v₀ := fun x hx y hy hxy ↦
      hv₀ (x := ⟨x, trivial⟩) hx (y := ⟨y, trivial⟩) hy (Subtype.coe_ne_coe.mp hxy)
    let U : Set W := {v₀}ᶜ
    have hcardU : Fintype.card U = m := by
      have h1 : Fintype.card U = Fintype.card W - 1 := by
        simpa [U] using Fintype.card_compl_set ({v₀} : Set W)
      omega
    obtain ⟨τ, hτ⟩ := exists_isPerfectElimination_aux m (H.induce U) hcardU fun T ⟨t₀, ht₀⟩ ↦ by
      obtain ⟨⟨_, sU, hsT, rfl⟩, hs⟩ := hS (Subtype.val '' T) ⟨t₀.val, t₀, ht₀, rfl⟩
      exact ⟨⟨sU, hsT⟩, fun a ha b hb hab ↦ hs (x := ⟨a.val.val, a.val, a.property, rfl⟩) ha
        (y := ⟨b.val.val, b.val, b.property, rfl⟩) hb fun h ↦ hab (Subtype.ext (Subtype.ext
            (Subtype.mk.inj h)))⟩
    let eOpt : Option U ≃ W :=
      { toFun := fun o ↦ o.elim v₀ Subtype.val
        invFun := fun w ↦ if hw : w = v₀ then none else some ⟨w, hw⟩
        left_inv := fun | none => by simp | some u => by simp [show u.val ≠ v₀ from u.property]
        right_inv := fun w ↦ by by_cases hw : w = v₀ <;> simp [hw] }
    let σ : Fin (m + 1) ≃ W := (finSuccEquiv m).trans ((Equiv.optionCongr τ).trans eOpt)
    refine ⟨σ, fun i j k hij hik hjk hadj_j hadj_k ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      have hσ0 : σ 0 = v₀ := by simp [σ, eOpt]
      exact hv₀' (hσ0 ▸ hadj_j) (hσ0 ▸ hadj_k) (σ.injective.ne hjk)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j' =>
        cases k using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hik).elim
        | succ k' =>
          have hσs (r : Fin m) : σ r.succ = (τ r).val := by simp [σ, eOpt]
          rw [hσs] at hadj_j hadj_k ⊢
          exact hτ (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hik)
            (fun h ↦ hjk (congrArg Fin.succ h)) hadj_j hadj_k

private lemma isChordal_of_isPerfectElimination {n : ℕ} {σ : Fin n ≃ V}
    (hσ : G.IsPerfectElimination σ) : G.IsChordal := by
  classical
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm; refine ⟨fun f ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 4 := ⟨m - 4, by omega⟩
  let S : Finset (Fin n) := Finset.univ.image (fun r : Fin (d + 4) ↦ σ.symm (f r))
  have hSne : S.Nonempty := ⟨σ.symm (f 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let i₀ : Fin n := S.min' hSne
  obtain ⟨r, -, hr_eq⟩ := Finset.mem_image.mp (S.min'_mem hSne)
  have hmin (t : Fin (d + 4)) : i₀ ≤ σ.symm (f t) :=
    S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hadj_prev : (cycleGraph (d + 4)).Adj r (r - 1) := by
    simpa [sub_add_cancel] using
      (TauCeti.cycleGraph_adj_add_one (m := d + 4) (by omega) (r - 1)).symm
  have hadj_next : (cycleGraph (d + 4)).Adj r (r + 1) :=
    TauCeti.cycleGraph_adj_add_one (m := d + 4) (by omega) r
  have add_one_val (x : Fin (d + 4)) : (x + 1).val = (x.val + 1) % (d + 4) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d + 4)]
  have mod_ne_self {k : ℕ} (hk1 : 0 < k) (hk2 : k < d + 4) : (r.val + k) % (d + 4) ≠ r.val := by
    have := r.isLt
    by_cases hlt : r.val + k < d + 4
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show r.val + k = (d + 4) + (r.val + k - (d + 4)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hne_pn : r - 1 ≠ r + 1 := fun heq ↦ by
    have h2 := congrArg (· + 1) heq; rw [sub_add_cancel] at h2
    have hval := congrArg Fin.val h2; rw [add_one_val, add_one_val, Nat.mod_add_mod] at hval
    exact mod_ne_self (k := 2) (by omega) (by omega) hval.symm
  have hσi : σ i₀ = f r := by rw [show i₀ = σ.symm (f r) from hr_eq.symm, Equiv.apply_symm_apply]
  have hij : i₀ < σ.symm (f (r - 1)) := lt_of_le_of_ne (hmin (r - 1)) fun h ↦
    hadj_prev.ne (f.injective (by simpa [hσi] using congrArg σ h))
  have hik : i₀ < σ.symm (f (r + 1)) := lt_of_le_of_ne (hmin (r + 1)) fun h ↦
    hadj_next.ne (f.injective (by simpa [hσi] using congrArg σ h))
  have hjk : σ.symm (f (r - 1)) ≠ σ.symm (f (r + 1)) := fun h ↦
    hne_pn (f.injective (by simpa using congrArg σ h))
  have hadj_C : (cycleGraph (d + 4)).Adj (r - 1) (r + 1) := f.map_adj_iff.1 (by
    simpa using hσ hij hik hjk (by simpa [hσi] using f.map_adj_iff.2 hadj_prev)
      (by simpa [hσi] using f.map_adj_iff.2 hadj_next))
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_C with h1 | h2
  · rw [sub_add_cancel] at h1
    have hval := congrArg Fin.val h1; rw [add_one_val] at hval
    exact mod_ne_self (k := 1) (by omega) (by omega) hval
  · have h3 := congrArg (· + 1) h2; rw [sub_add_cancel] at h3
    have hval := congrArg Fin.val h3
    rw [add_one_val, add_one_val, add_one_val, Nat.mod_add_mod,
      Nat.add_assoc ((r.val + 1) % (d + 4)), Nat.mod_add_mod] at hval
    exact mod_ne_self (k := 3) (by omega) (by omega) (by simpa [Nat.add_assoc] using hval.symm)

/-- **Fulkerson–Gross Theorem**: a simple graph `G` on a finite vertex type `V` is chordal if and
only if `G` admits a perfect elimination ordering `σ : Fin (Fintype.card V) ≃ V`. -/
theorem isChordal_iff_exists_isPerfectElimination [Fintype V] :
    G.IsChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ := by
  refine ⟨fun hG ↦ exists_isPerfectElimination_aux (Fintype.card V) G rfl fun S hSne ↦ ?_,
    fun ⟨_, hσ⟩ ↦ isChordal_of_isPerfectElimination hσ⟩
  have : Nonempty S := hSne.to_subtype
  exact (hG.induce S).exists_isSimplicial

/-- Four-way equivalence characterizing chordality on a finite vertex type via minimal vertex
separators, hereditary simplicial vertices, and perfect elimination orderings. -/
theorem tfae_isChordal [Fintype V] :
    List.TFAE [
      G.IsChordal,
      ∀ ⦃u v : V⦄ ⦃S : Set V⦄, G.IsMinVertexSep u v S → G.IsClique S,
      ∀ S : Set V, S.Nonempty → ∃ s : S, (G.induce S).IsSimplicial s,
      ∃ σ : Fin (Fintype.card V) ≃ V, G.IsPerfectElimination σ] := by
  tfae_have 1 ↔ 2 := G.isChordal_iff_forall_isMinVertexSep_isClique
  tfae_have 1 → 3 := fun hG S hSne ↦ by
    have : Nonempty S := hSne.to_subtype; exact (hG.induce S).exists_isSimplicial
  tfae_have 3 → 4 := exists_isPerfectElimination_aux (Fintype.card V) G rfl
  tfae_have 4 → 1 := fun ⟨_, hσ⟩ ↦ isChordal_of_isPerfectElimination hσ
  tfae_finish

end SimplicialAndPEO

end SimpleGraph
