/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

/-!
# Combinatorial Two-Cut Surgeries for Tutte Paths

This module proves the three purely combinatorial Tutte-path surgery lemmas used when a circuit
graph admits a `(v, e)`-separating `2`-cut `{x, y}` in the inductive proof of Thomassen's
circuit-graph Tutte-path theorem:

* `path_split_at_edge`: decomposing a simple path at an edge into two vertex-disjoint subpaths.
* `isTuttePath_splice_edge`: replacing a virtual boundary edge `s(x, y)` in a Tutte path on one
  side of a `2`-cut by a Tutte `x`--`y` path on the complementary side.
* `isTuttePath_of_avoiding_virtual_edge`: lifting a Tutte path avoiding `s(x, y)` directly across
  a `2`-cut.
* `isTuttePath_of_subdivide_glue`: gluing a Tutte `v`--`x` path ending in `y -- x` on the `V₁` side
  with a Tutte `w₀`--`u` path starting `w₀ -- y` and passing through `x` on the subdivided `V₂''`
  side.

## References

* W. T. Tutte, *A theorem on planar graphs*, Trans. Amer. Math. Soc. 82 (1956), 99--116.
* C. Thomassen, *A theorem on paths in planar graphs*, J. Graph Theory 7 (1983), 169--176.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007.
-/

public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar SimpleGraph Set

section TwoCutSurgeries

variable {V : Type*}

/-- Appending two simple paths whose supports intersect only at the shared endpoint produces a
simple path. -/
private lemma isPath_append_of_inter_eq_mid {G : SimpleGraph V} {u a v : V}
    {p₁ : G.Walk u a} {p₂ : G.Walk a v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = a) :
    (p₁.append p₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun s hs t ht hst ↦ ?_⟩
  subst hst
  have hsa : s = a := hinter s hs (List.mem_of_mem_tail ht)
  subst hsa
  cases hps : p₂.support with
  | nil => exact (Walk.support_ne_nil p₂ hps).elim
  | cons h0 t0 =>
    have hh0 : h0 = s := by simpa only [hps, List.head_cons] using Walk.head_support p₂
    have hnd := hp₂.support_nodup
    rw [hps, List.nodup_cons] at hnd
    rw [hps, List.tail_cons] at ht
    exact hnd.left (hh0 ▸ ht)

/-- Cons-step helper for `path_split_at_edge`: prepending an edge `x -- y` to the first half of
a split preserves all path, support, disjointness, and edge-avoidance properties. -/
private lemma path_split_cons_step {G : SimpleGraph V} {x y z a b : V}
    (hxy : G.Adj x y) {q : G.Walk y z} (hx_not : x ∉ q.support) (hxy_ne : s(x, y) ≠ s(a, b))
    {q1 : G.Walk y a} {q2 : G.Walk b z} (hq1 : q1.IsPath) (hq2 : q2.IsPath)
    (hsupp : ∀ t, t ∈ q.support ↔ t ∈ q1.support ∨ t ∈ q2.support)
    (hdisj : ∀ t, t ∈ q1.support → t ∉ q2.support)
    (hedges : ∀ e', e' ∈ q.edges ↔ e' ∈ q1.edges ∨ e' = s(a, b) ∨ e' ∈ q2.edges)
    (hne1 : s(a, b) ∉ q1.edges) (hne2 : s(a, b) ∉ q2.edges) :
    ∃ (p1 : G.Walk x a) (p2 : G.Walk b z),
      p1.IsPath ∧ p2.IsPath ∧
      (∀ t, t ∈ (Walk.cons hxy q).support ↔ t ∈ p1.support ∨ t ∈ p2.support) ∧
      (∀ t, t ∈ p1.support → t ∉ p2.support) ∧
      (∀ e', e' ∈ (Walk.cons hxy q).edges ↔ e' ∈ p1.edges ∨ e' = s(a, b) ∨ e' ∈ p2.edges) ∧
      s(a, b) ∉ p1.edges ∧ s(a, b) ∉ p2.edges := by
  have hx_not1 : x ∉ q1.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inl h))
  have hx_not2 : x ∉ q2.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inr h))
  refine ⟨Walk.cons hxy q1, q2,
    (Walk.isPath_def _).mpr (List.nodup_cons.mpr ⟨hx_not1, hq1.support_nodup⟩), hq2,
    fun t ↦ by simp only [Walk.support_cons, List.mem_cons, hsupp, or_assoc],
    fun t ht ↦ (List.mem_cons.mp ht).elim (fun h ↦ h ▸ hx_not2) (hdisj t),
    fun e' ↦ by simp only [Walk.edges_cons, List.mem_cons, hedges, or_assoc],
    fun hm ↦ ((List.mem_cons.mp (Walk.edges_cons _ _ ▸ hm)).elim
      (fun h ↦ hxy_ne h.symm) hne1), hne2⟩

/-- Splitting a simple path `p` at an edge `s(a, b) ∈ p.edges` yields two vertex-disjoint
subpaths meeting the endpoints of `s(a, b)` in one of the two orientations. -/
lemma path_split_at_edge {G : SimpleGraph V} {u v a b : V} {p : G.Walk u v}
    (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    (∃ (p1 : G.Walk u a) (p2 : G.Walk b v),
      p1.IsPath ∧ p2.IsPath ∧
      (∀ z, z ∈ p.support ↔ z ∈ p1.support ∨ z ∈ p2.support) ∧
      (∀ z, z ∈ p1.support → z ∉ p2.support) ∧
      (∀ e', e' ∈ p.edges ↔ e' ∈ p1.edges ∨ e' = s(a, b) ∨ e' ∈ p2.edges) ∧
      s(a, b) ∉ p1.edges ∧ s(a, b) ∉ p2.edges) ∨
    (∃ (p1 : G.Walk u b) (p2 : G.Walk a v),
      p1.IsPath ∧ p2.IsPath ∧
      (∀ z, z ∈ p.support ↔ z ∈ p1.support ∨ z ∈ p2.support) ∧
      (∀ z, z ∈ p1.support → z ∉ p2.support) ∧
      (∀ e', e' ∈ p.edges ↔ e' ∈ p1.edges ∨ e' = s(a, b) ∨ e' ∈ p2.edges) ∧
      s(a, b) ∉ p1.edges ∧ s(a, b) ∉ p2.edges) := by
  induction p with
  | nil => simp only [Walk.edges_nil, List.not_mem_nil] at he
  | @cons x y z hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨hx_not, hq_nd⟩ := hnd
    have hq_path : q.IsPath := (Walk.isPath_def q).mpr hq_nd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he_q
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Walk.nil, q, Walk.IsPath.nil, hq_path,
          fun _ ↦ by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false],
          fun _ ht ↦ by simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ hx_not,
          fun _ ↦ by simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons,
            List.not_mem_nil, false_or],
          List.not_mem_nil, fun hm ↦ hx_not (q.fst_mem_support_of_mem_edges hm)⟩
      · exact Or.inr ⟨Walk.nil, q, Walk.IsPath.nil, hq_path,
          fun _ ↦ by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false],
          fun _ ht ↦ by simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ hx_not,
          fun _ ↦ by simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons,
            List.not_mem_nil, false_or, Sym2.eq_swap],
          List.not_mem_nil, fun hm ↦ hx_not (q.snd_mem_support_of_mem_edges hm)⟩
    · have hxy_ne : s(x, y) ≠ s(a, b) := fun hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_not (q.fst_mem_support_of_mem_edges he_q)
        · exact hx_not (q.snd_mem_support_of_mem_edges he_q)
      rcases ih hq_path he_q with
          ⟨q1, q2, hq1, hq2, hsupp, hdisj, hedges, hne1, hne2⟩ |
          ⟨q1, q2, hq1, hq2, hsupp, hdisj, hedges, hne1, hne2⟩
      · exact Or.inl (path_split_cons_step hxy hx_not hxy_ne hq1 hq2 hsupp hdisj hedges hne1 hne2)
      · right
        rw [Sym2.eq_swap (a := a) (b := b)] at hxy_ne hedges hne1 hne2 ⊢
        exact path_split_cons_step hxy hx_not hxy_ne hq1 hq2 hsupp hdisj hedges hne1 hne2

/-- Lift a walk in `addEdge (G.induce D) a b` that avoids the edge `s(a, b)` to a walk in `G`
with the same support (mapped by `Subtype.val`) and edges (mapped by `Sym2.map Subtype.val`). -/
lemma exists_walk_of_addEdge_induce_notMem {G : SimpleGraph V} {D : Set V}
    {a b : D} {u v : D} (p : (addEdge (G.induce D) a b).Walk u v)
    (hnot : s(a, b) ∉ p.edges) :
    ∃ q : G.Walk u.val v.val,
      q.support = p.support.map Subtype.val ∧
      q.edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y _ hxy p' ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    obtain ⟨hne_xy, hnot'⟩ := hnot
    have hGxy : G.Adj x.val y.val := by
      rcases addEdge_adj.mp hxy with h | ⟨heq, _⟩
      · exact h
      · exact (hne_xy heq.symm).elim
    obtain ⟨q', hq's, hq'e⟩ := ih hnot'
    exact ⟨Walk.cons hGxy q', by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hq's],
      by rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hq'e]; rfl⟩

/-- A simple path between `a` and `b` containing an edge `e ≠ s(a, b)` cannot contain `s(a, b)`. -/
lemma notMem_edges_endpoints_of_mem_edges_ne {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) (hne : e ≠ s(a, b)) :
    s(a, b) ∉ p.edges := by
  intro hab
  cases p with
  | nil => simp only [Walk.edges_nil, List.not_mem_nil] at hab
  | @cons _ c _ hac q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨ha_not, hq_nd⟩ := hnd
    rw [Walk.edges_cons, List.mem_cons] at hab
    have hcb : c = b := by
      rcases hab with hEq | hmem
      · rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · exact (hac.ne h1).elim
      · exact (ha_not (q.fst_mem_support_of_mem_edges hmem)).elim
    subst hcb
    cases q with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact hne he
    | cons _ q' =>
      rw [Walk.support_cons, List.nodup_cons] at hq_nd
      exact hq_nd.left q'.end_mem_support

/-- Prove that the spliced walk `(g1.append m).append g2` is a simple path when `g1`, `g2` live in
`V₁` with disjoint supports, `m` lives in `V₂`, and `V₁ ∩ V₂ = {x, y}`. -/
private lemma splice_append_isPath {G : SimpleGraph V} {V₁ V₂ : Set V} {x y : V}
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    {u v a b : V₁} (hab : a.val = x ∧ b.val = y ∨ a.val = y ∧ b.val = x)
    {g1 : G.Walk u.val a.val} {m : G.Walk a.val b.val} {g2 : G.Walk b.val v.val}
    (hg1 : g1.IsPath) (hm : m.IsPath) (hg2 : g2.IsPath)
    (hg1_in1 : ∀ z ∈ g1.support, z ∈ V₁) (hg2_in1 : ∀ z ∈ g2.support, z ∈ V₁)
    (hm_in2 : ∀ z ∈ m.support, z ∈ V₂) (hdisj12 : ∀ z, z ∈ g1.support → z ∉ g2.support) :
    ((g1.append m).append g2).IsPath := by
  have h1m : (g1.append m).IsPath := isPath_append_of_inter_eq_mid hg1 hm fun z hz1 hzm ↦ by
    have hzb : z ≠ b.val := fun hEq ↦ hdisj12 z hz1 (hEq ▸ g2.start_mem_support)
    rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
      rcases hinter z (hg1_in1 z hz1) (hm_in2 z hzm) with rfl | rfl
    · exact ha'.symm
    · exact (hzb hb'.symm).elim
    · exact (hzb hb'.symm).elim
    · exact ha'.symm
  exact isPath_append_of_inter_eq_mid h1m hg2 fun z h12 hz2 ↦ by
    rcases (Walk.mem_support_append_iff g1 m).mp h12 with h1 | hm'
    · exact (hdisj12 z h1 hz2).elim
    · have hza : z ≠ a.val := fun hEq ↦ hdisj12 z (hEq ▸ g1.end_mem_support) hz2
      rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        rcases hinter z (hg2_in1 z hz2) (hm_in2 z hm') with rfl | rfl
      · exact (hza ha'.symm).elim
      · exact hb'.symm
      · exact hb'.symm
      · exact (hza ha'.symm).elim

/-- Assemble the spliced simple path `(g1.append m).append g2` in `G` and characterize its support
and edges from a split of `p₁` at `s(x₁, y₁)` and a lifted `x`--`y` path `q₂` in `V₂`. -/
private lemma splice_path_and_specs {G : SimpleGraph V} {V₁ V₂ : Set V} {x y : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    {u v a b : V₁} (hab : a.val = x ∧ b.val = y ∨ a.val = y ∧ b.val = x)
    {p₁ : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk u v}
    {r1 : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk u a}
    {r2 : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk b v}
    (hr1 : r1.IsPath) (hr2 : r2.IsPath)
    (hsupp : ∀ z, z ∈ p₁.support ↔ z ∈ r1.support ∨ z ∈ r2.support)
    (hdisj : ∀ z, z ∈ r1.support → z ∉ r2.support)
    (hedges : ∀ e', e' ∈ p₁.edges ↔ e' ∈ r1.edges ∨ e' = s(⟨x, hx1⟩, ⟨y, hy1⟩) ∨ e' ∈ r2.edges)
    (hne1 : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∉ r1.edges)
    (hne2 : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∉ r2.edges)
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ ⟨y, hy2⟩}
    (hp₂ : p₂.IsPath) (hxy_not₂ : s((⟨x, hx2⟩ : V₂), ⟨y, hy2⟩) ∉ p₂.edges) :
    ∃ p : G.Walk u.val v.val, p.IsPath ∧
      (∀ z : V, z ∈ p.support ↔
        (∃ a' ∈ p₁.support, a'.val = z) ∨ (∃ b' ∈ p₂.support, b'.val = z)) ∧
      (∀ e : Sym2 V, e ∈ p.edges ↔
        (∃ e₁ ∈ p₁.edges, e₁ ≠ s(⟨x, hx1⟩, ⟨y, hy1⟩) ∧ e₁.map Subtype.val = e) ∨
        (∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e)) := by
  obtain ⟨q₂, hq₂s, hq₂e⟩ := exists_walk_of_addEdge_induce_notMem p₂ hxy_not₂
  obtain ⟨g1, hg1s, hg1e⟩ := exists_walk_of_addEdge_induce_notMem r1 hne1
  obtain ⟨g2, hg2s, hg2e⟩ := exists_walk_of_addEdge_induce_notMem r2 hne2
  have hq₂_path : q₂.IsPath := by
    rw [Walk.isPath_def, hq₂s]; exact hp₂.support_nodup.map Subtype.val_injective
  obtain ⟨m, hm_path, hm_supp, hm_edges⟩ :
      ∃ m : G.Walk a.val b.val, m.IsPath ∧
        (∀ z, z ∈ m.support ↔ z ∈ q₂.support) ∧ (∀ e, e ∈ m.edges ↔ e ∈ q₂.edges) := by
    rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · exact ⟨q₂.copy ha'.symm hb'.symm,
        by rw [Walk.isPath_def, Walk.support_copy]; exact hq₂_path.support_nodup,
        fun _ ↦ by rw [Walk.support_copy], fun _ ↦ by rw [Walk.edges_copy]⟩
    · exact ⟨q₂.reverse.copy ha'.symm hb'.symm,
        by rw [Walk.isPath_def, Walk.support_copy]; exact hq₂_path.reverse.support_nodup,
        fun _ ↦ by rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse],
        fun _ ↦ by rw [Walk.edges_copy, Walk.edges_reverse, List.mem_reverse]⟩
  have hp_path := splice_append_isPath hinter hab
    (by rw [Walk.isPath_def, hg1s]; exact hr1.support_nodup.map Subtype.val_injective) hm_path
    (by rw [Walk.isPath_def, hg2s]; exact hr2.support_nodup.map Subtype.val_injective)
    (fun z hz ↦ by rw [hg1s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.property)
    (fun z hz ↦ by rw [hg2s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.property)
    (fun z hz ↦ by
      rw [hm_supp, hq₂s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.property)
    (fun z hz1 hz2 ↦ by
      rw [hg1s, List.mem_map] at hz1; rw [hg2s, List.mem_map] at hz2
      obtain ⟨t1, ht1, rfl⟩ := hz1; obtain ⟨t2, ht2, hEq⟩ := hz2
      exact hdisj t1 ht1 (Subtype.ext hEq.symm ▸ ht2))
  refine ⟨(g1.append m).append g2, hp_path, fun z ↦ ?_, fun e ↦ ?_⟩
  · simp only [Walk.mem_support_append_iff, hg1s, hg2s, hm_supp, hq₂s, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
      · exact Or.inl ⟨t, (hsupp t).mpr (Or.inl ht), rfl⟩
      · exact Or.inr ⟨t, ht, rfl⟩
      · exact Or.inl ⟨t, (hsupp t).mpr (Or.inr ht), rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases (hsupp t).mp ht with h1 | h2
        · exact Or.inl (Or.inl ⟨t, h1, rfl⟩)
        · exact Or.inr ⟨t, h2, rfl⟩
      · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
  · simp only [Walk.edges_append, List.mem_append, hg1e, hg2e, hm_edges, hq₂e, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ((⟨e1, he1, rfl⟩ | ⟨e2, he2, rfl⟩) | ⟨e1, he1, rfl⟩)
      · exact Or.inl ⟨e1, (hedges e1).mpr (Or.inl he1), fun h ↦ hne1 (h ▸ he1), rfl⟩
      · exact Or.inr ⟨e2, he2, rfl⟩
      · exact Or.inl ⟨e1, (hedges e1).mpr (Or.inr (Or.inr he1)), fun h ↦ hne2 (h ▸ he1), rfl⟩
    · rintro (⟨e1, he1, hne, rfl⟩ | ⟨e2, he2, rfl⟩)
      · rcases (hedges e1).mp he1 with h1 | rfl | h2
        · exact Or.inl (Or.inl ⟨e1, h1, rfl⟩)
        · exact (hne rfl).elim
        · exact Or.inr ⟨e1, h2, rfl⟩
      · exact Or.inl (Or.inr ⟨e2, he2, rfl⟩)

/-- Transfer the Tutte-path attachment bounds from both sides of a `2`-cut to a spliced path `p`
whose support is the union of `p₁.support` and `p₂.support`. -/
private lemma splice_isTuttePath {G : SimpleGraph V} {C : List V} {V₁ V₂ : Set V} {x y : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂) (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂ : List V₂}
    (hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁) (hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂)
    {u v : V₁} {p₁ : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk u v}
    (hp₁ : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁)
    (hx_mem_p1 : (⟨x, hx1⟩ : V₁) ∈ p₁.support) (hy_mem_p1 : (⟨y, hy1⟩ : V₁) ∈ p₁.support)
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ ⟨y, hy2⟩}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    {p : G.Walk u.val v.val} (hp_path : p.IsPath)
    (hp_supp : ∀ z : V, z ∈ p.support ↔
      (∃ a' ∈ p₁.support, a'.val = z) ∨ (∃ b' ∈ p₂.support, b'.val = z)) :
    IsTuttePath G C p := by
  have hx_mem_p : x ∈ p.support := (hp_supp x).mpr (Or.inl ⟨⟨x, hx1⟩, hx_mem_p1, rfl⟩)
  have hy_mem_p : y ∈ p.support := (hp_supp y).mpr (Or.inl ⟨⟨y, hy1⟩, hy_mem_p1, rfl⟩)
  have hpre1 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) = {z : V₁ | z ∈ p₁.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
    refine ⟨?_, fun ht ↦ Or.inl ⟨t, ht, rfl⟩⟩
    rintro (⟨t', ht', hEq⟩ | ⟨b', -, hEq⟩)
    · obtain rfl : t = t' := Subtype.ext hEq.symm; exact ht'
    · rcases hinter t.val t.property (hEq ▸ b'.property) with h1 | h2
      · obtain rfl : t = ⟨x, hx1⟩ := Subtype.ext h1; exact hx_mem_p1
      · obtain rfl : t = ⟨y, hy1⟩ := Subtype.ext h2; exact hy_mem_p1
  have hpre2 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) = {z : V₂ | z ∈ p₂.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
    refine ⟨?_, fun ht ↦ Or.inr ⟨t, ht, rfl⟩⟩
    rintro (⟨a', -, hEq⟩ | ⟨t', ht', hEq⟩)
    · rcases hinter t.val (hEq ▸ a'.property) t.property with h1 | h2
      · obtain rfl : t = ⟨x, hx2⟩ := Subtype.ext h1; exact p₂.start_mem_support
      · obtain rfl : t = ⟨y, hy2⟩ := Subtype.ext h2; exact p₂.end_mem_support
    · obtain rfl : t = t' := Subtype.ext hEq.symm; exact ht'
  have hncard_1 : ∀ (w : V) (hw1 : w ∈ V₁), (attachOf G {z | z ∈ p.support} w).ncard =
      (attachOf (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) {z | z ∈ p₁.support} ⟨w, hw1⟩).ncard :=
    fun w hw1 ↦ by
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw1⟩ : V₁)) fun z hzV1 hzp w' hzw ↦
        hcut1 z hzV1 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w' hzw,
        hpre1, ← attachOf_addEdge_eq hx_mem_p1 hy_mem_p1]
  have hncard_2 : ∀ (w : V) (hw2 : w ∈ V₂), (attachOf G {z | z ∈ p.support} w).ncard =
      (attachOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard :=
    fun w hw2 ↦ by
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw2⟩ : V₂)) fun z hzV2 hzp w' hzw ↦
        hcut2 z hzV2 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w' hzw,
        hpre2, ← attachOf_addEdge_eq p₂.start_mem_support p₂.end_mem_support]
  refine ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩
  · rcases hcov w with hw1 | hw2
    · rw [hncard_1 w hw1]
      exact hp₁.attach_le_three ⟨w, hw1⟩ fun hm ↦ hw ((hp_supp w).mpr (Or.inl ⟨⟨w, hw1⟩, hm, rfl⟩))
    · rw [hncard_2 w hw2]
      exact hp₂.attach_le_three ⟨w, hw2⟩ fun hm ↦ hw ((hp_supp w).mpr (Or.inr ⟨⟨w, hw2⟩, hm, rfl⟩))
  · rcases hcov c with hc1 | hc2
    · rw [hncard_1 c hc1]
      exact hp₁.attach_le_two_of_mem_cycle ⟨c, hc1⟩ (hC1_sub ⟨c, hc1⟩ hcC) fun hm ↦
        hc ((hp_supp c).mpr (Or.inl ⟨⟨c, hc1⟩, hm, rfl⟩))
    · rw [hncard_2 c hc2]
      exact hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC) fun hm ↦
        hc ((hp_supp c).mpr (Or.inr ⟨⟨c, hc2⟩, hm, rfl⟩))

/-- **Two-cut edge-splicing Tutte theorem**: given a `2`-cut decomposition `V = V₁ ∪ V₂` with
`V₁ ∩ V₂ = {x, y}` and no edges between `V₁ \ {x, y}` and `V₂ \ {x, y}`, splicing a Tutte
`x`--`y` path `p₂` in `G₂'` (avoiding `s(x, y)`) in place of `s(x, y)` inside a Tutte `u`--`v`
path `p₁` in `G₁'` yields a `C`-Tutte `u`--`v` path in `G` containing every edge of `p₂` and every
edge of `p₁` except `s(x, y)`. -/
theorem isTuttePath_splice_edge {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂ : List V₂}
    (hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁) (hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂)
    {u v : V₁} {p₁ : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk u v}
    (hp₁ : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁)
    (hxy_mem : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁.edges)
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ ⟨y, hy2⟩}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    (hxy_not₂ : s((⟨x, hx2⟩ : V₂), ⟨y, hy2⟩) ∉ p₂.edges) :
    ∃ p : G.Walk u.val v.val,
      IsTuttePath G C p ∧
      (∀ z : V, z ∈ p.support ↔
        (∃ a ∈ p₁.support, a.val = z) ∨ (∃ b ∈ p₂.support, b.val = z)) ∧
      (∀ e : Sym2 V, e ∈ p.edges ↔
        (∃ e₁ ∈ p₁.edges, e₁ ≠ s(⟨x, hx1⟩, ⟨y, hy1⟩) ∧ e₁.map Subtype.val = e) ∨
        (∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e)) := by
  have hx_mem_p1 : (⟨x, hx1⟩ : V₁) ∈ p₁.support := p₁.fst_mem_support_of_mem_edges hxy_mem
  have hy_mem_p1 : (⟨y, hy1⟩ : V₁) ∈ p₁.support := p₁.snd_mem_support_of_mem_edges hxy_mem
  rcases path_split_at_edge hp₁.isPath hxy_mem with
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, hedges, hne1, hne2⟩ |
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, hedges, hne1, hne2⟩
  · obtain ⟨p, hp_path, hp_supp, hp_edges⟩ := splice_path_and_specs hx1 hy1 hx2 hy2 hinter
      (Or.inl ⟨rfl, rfl⟩) hr1 hr2 hsupp hdisj hedges hne1 hne2 hp₂.isPath hxy_not₂
    exact ⟨p, splice_isTuttePath hx1 hy1 hx2 hy2 hcov hinter hcut1 hcut2 hC1_sub hC2_sub
      hp₁ hx_mem_p1 hy_mem_p1 hp₂ hp_path hp_supp, hp_supp, hp_edges⟩
  · obtain ⟨p, hp_path, hp_supp, hp_edges⟩ := splice_path_and_specs hx1 hy1 hx2 hy2 hinter
      (Or.inr ⟨rfl, rfl⟩) hr1 hr2 hsupp hdisj hedges hne1 hne2 hp₂.isPath hxy_not₂
    exact ⟨p, splice_isTuttePath hx1 hy1 hx2 hy2 hcov hinter hcut1 hcut2 hC1_sub hC2_sub
      hp₁ hx_mem_p1 hy_mem_p1 hp₂ hp_path hp_supp, hp_supp, hp_edges⟩

/-- If `y` does not belong to `compOf G S w`, then inserting `y` into the barrier `S` leaves
`compOf G S w` unchanged. -/
private lemma compOf_eq_insert_of_notMem {G : SimpleGraph V} {S : Set V} {w y : V}
    (hy : y ∉ compOf G S w) : compOf G S w = compOf G (insert y S) w := by
  ext b
  constructor
  · intro hb
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp hb
    refine mem_compOf_iff.mpr ⟨q, fun s hs ↦ ?_⟩
    rintro (rfl | hsp)
    · classical
      exact hy (mem_compOf_iff.mpr
        ⟨q.takeUntil s hs, fun t ht ↦ hq t (q.support_takeUntil_subset_support hs ht)⟩)
    · exact hq s hs hsp
  · intro hb
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp hb
    exact mem_compOf_iff.mpr ⟨q, fun s hs hsp ↦ hq s hs (Or.inr hsp)⟩

/-- Case `y ∈ p.support` of `isTuttePath_of_avoiding_virtual_edge`. -/
private lemma avoiding_virtual_edge_of_mem_y [Finite V] {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂) (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₂ : List V₂} (hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂) {u : V₂}
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    {p : G.Walk x u.val} (hp_path : p.IsPath)
    (hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z)
    (hp_sub2 : ∀ z ∈ p.support, z ∈ V₂)
    (hpre2 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) = {z : V₂ | z ∈ p₂.support})
    (hy_mem : y ∈ p.support) : IsTuttePath G C p := by
  have hy_mem_p2 : (⟨y, hy2⟩ : V₂) ∈ p₂.support := by
    obtain ⟨b, hb, hby⟩ := (hp_supp y).mp hy_mem
    obtain rfl : (⟨y, hy2⟩ : V₂) = b := Subtype.ext hby.symm
    exact hb
  have hclosed1 : ∀ z ∈ V₁, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w : V, G.Adj z w → w ∈ V₁ := fun z hz1 hzp w hzw ↦
    hcut1 z hz1 (fun h ↦ hzp (h ▸ p.start_mem_support)) (fun h ↦ hzp (h ▸ hy_mem)) w hzw
  have hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w : V, G.Adj z w → w ∈ V₂ := fun z hz2 hzp w hzw ↦
    hcut2 z hz2 (fun h ↦ hzp (h ▸ p.start_mem_support)) (fun h ↦ hzp (h ▸ hy_mem)) w hzw
  have hV1_le2 : ∀ w ∈ V₁, w ∉ p.support → (attachOf G {z | z ∈ p.support} w).ncard ≤ 2 := by
    intro w hw1 _
    have hsub : attachOf G {z | z ∈ p.support} w ⊆ ({x, y} : Set V) := fun z hz ↦ by
      obtain ⟨hzp, t, ht, hzt⟩ := mem_attachOf_iff.mp hz
      have htV1 := compOf_subset_of_closed hw1 (fun u hu huS v _ huv ↦ hclosed1 u hu huS v huv) ht
      exact hinter z (hclosed1 t htV1 (notMem_of_mem_compOf ht).right z hzt.symm) (hp_sub2 z hzp)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton]))
  have hncard2 : ∀ (w : V) (hw2 : w ∈ V₂), (attachOf G {z | z ∈ p.support} w).ncard =
      (attachOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard :=
    fun w hw2 ↦ by
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw2⟩ : V₂)) hclosed2, hpre2,
        ← attachOf_addEdge_eq p₂.start_mem_support hy_mem_p2]
  refine ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩
  · rcases hcov w with hw1 | hw2
    · exact (hV1_le2 w hw1 hw).trans (by omega)
    · rw [hncard2 w hw2]
      exact hp₂.attach_le_three ⟨w, hw2⟩ fun hm ↦ hw ((hp_supp w).mpr ⟨⟨w, hw2⟩, hm, rfl⟩)
  · rcases hcov c with hc1 | hc2
    · exact hV1_le2 c hc1 hc
    · rw [hncard2 c hc2]
      exact hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC) fun hm ↦
        hc ((hp_supp c).mpr ⟨⟨c, hc2⟩, hm, rfl⟩)

/-- Walk induction transferring reachability to `y` outside `p.support` from `G` into
`addEdge (G.induce V₂) x₂ y₂`. -/
private lemma mem_compOf_addEdge_of_walk_to_y {G : SimpleGraph V} {V₂ : Set V} {x y : V}
    (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {u : V₂} {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    {p : G.Walk x u.val} (hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z)
    (hy_not2 : (⟨y, hy2⟩ : V₂) ∉ ({z : V₂ | z ∈ p₂.support} : Set V₂))
    {a b : V} (r0 : G.Walk a b) (hby : b = y) (hr0 : ∀ s ∈ r0.support, s ∉ p.support)
    (ha : a ∈ V₂) :
    (⟨a, ha⟩ : V₂) ∈
      compOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨y, hy2⟩ := by
  induction r0 with
  | nil =>
    subst hby
    exact self_mem_compOf hy_not2
  | @cons a1 a2 _ h12 r' ih =>
    by_cases ha1y : a1 = y
    · subst ha1y
      exact self_mem_compOf hy_not2
    · have ha1x : a1 ≠ x := fun h ↦ hr0 a1 List.mem_cons_self (h ▸ p.start_mem_support)
      have ha2V2 : a2 ∈ V₂ := hcut2 a1 ha ha1x ha1y a2 h12
      have ha1_not2 : (⟨a1, ha⟩ : V₂) ∉ ({s : V₂ | s ∈ p₂.support} : Set V₂) :=
        fun hm ↦ hr0 a1 List.mem_cons_self ((hp_supp a1).mpr ⟨⟨a1, ha⟩, hm, rfl⟩)
      have hrec := ih hby (fun s hs ↦ hr0 s (List.mem_cons_of_mem a1 hs)) ha2V2
      have hadj : (G.induce V₂).Adj ⟨a2, ha2V2⟩ ⟨a1, ha⟩ := h12.symm
      exact mem_compOf_of_adj hrec (le_addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩ hadj) ha1_not2

/-- Attachment transfer when `y ∉ p.support` and `y ∈ compOf G p w`. -/
private lemma avoiding_virtual_edge_attach_of_mem_y {G : SimpleGraph V} {V₁ V₂ : Set V}
    {x y : V} (hxy : x ≠ y) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂) (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {u : V₂} {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    {p : G.Walk x u.val} (hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z)
    (hp_sub2 : ∀ z ∈ p.support, z ∈ V₂) (hy_mem : y ∉ p.support)
    {w : V} (hy_comp : y ∈ compOf G {z | z ∈ p.support} w) :
    attachOf G {z | z ∈ p.support} w ⊆ Subtype.val ''
      attachOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨y, hy2⟩ := by
  have hy_not2 : (⟨y, hy2⟩ : V₂) ∉ ({z : V₂ | z ∈ p₂.support} : Set V₂) :=
    fun hm ↦ hy_mem ((hp_supp y).mpr ⟨⟨y, hy2⟩, hm, rfl⟩)
  rw [← attachOf_eq_of_mem_compOf hy_comp]
  intro z hz
  obtain ⟨hzp, t, ht, hzt⟩ := mem_attachOf_iff.mp hz
  by_cases hzx : z = x
  · refine ⟨⟨x, hx2⟩, mem_attachOf_iff.mpr ⟨p₂.start_mem_support, ⟨y, hy2⟩,
      self_mem_compOf hy_not2, addEdge_adj_self_pair (fun h ↦ hxy (congrArg Subtype.val h))⟩,
      hzx.symm⟩
  · have htV2 : t ∈ V₂ := by
      rcases hcov t with ht1 | ht2
      · by_cases hty : t = y
        · exact hty ▸ hy2
        · have htx : t ≠ x := fun h ↦ (notMem_of_mem_compOf ht).right (h ▸ p.start_mem_support)
          rcases hinter z (hcut1 t ht1 htx hty z hzt.symm) (hp_sub2 z hzp) with rfl | rfl
          · exact (hzx rfl).elim
          · exact (hy_mem hzp).elim
      · exact ht2
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp ht
    have ht_comp2 := mem_compOf_addEdge_of_walk_to_y hx2 hy2 hcut2 hp_supp hy_not2 q.reverse rfl
      (fun s hs ↦ hq s (by simpa only [Walk.support_reverse, List.mem_reverse] using hs)) htV2
    obtain ⟨b, hb, hbz⟩ := (hp_supp z).mp hzp
    obtain rfl : (⟨z, hp_sub2 z hzp⟩ : V₂) = b := Subtype.ext hbz.symm
    have hadj : (G.induce V₂).Adj ⟨z, hp_sub2 z hzp⟩ ⟨t, htV2⟩ := hzt
    exact ⟨⟨z, hp_sub2 z hzp⟩, mem_attachOf_iff.mpr ⟨hb, ⟨t, htV2⟩, ht_comp2,
      le_addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩ hadj⟩, rfl⟩

/-- Attachment transfer when `y ∉ p.support` and `y ∉ compOf G p w`. -/
private lemma avoiding_virtual_edge_attach_of_notMem_y {G : SimpleGraph V} {V₁ V₂ : Set V}
    {x y : V} (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {u : V₂} {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    {p : G.Walk x u.val} (hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z)
    (hp_sub2 : ∀ z ∈ p.support, z ∈ V₂) (hy_mem : y ∉ p.support)
    {w : V} (hy_ncomp : y ∉ compOf G {z | z ∈ p.support} w) :
    (w ∈ V₁ → attachOf G {z | z ∈ p.support} w ⊆ ({x} : Set V)) ∧
    (∀ hw2 : w ∈ V₂, attachOf G {z | z ∈ p.support} w ⊆ Subtype.val ''
      attachOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨w, hw2⟩) := by
  have hcomp_eq := compOf_eq_insert_of_notMem hy_ncomp
  refine ⟨fun hw1 z hz ↦ ?_, fun hw2 z hz ↦ ?_⟩
  · have hsub1 : compOf G (insert y {z | z ∈ p.support}) w ⊆ V₁ :=
      compOf_subset_of_closed hw1 fun u hu huS v _ huv ↦
        hcut1 u hu (fun h ↦ huS (Or.inr (h ▸ p.start_mem_support))) (fun h ↦ huS (Or.inl h)) v huv
    obtain ⟨hzp, t, ht, hzt⟩ := mem_attachOf_iff.mp hz
    have htx : t ≠ x := fun h ↦ (notMem_of_mem_compOf ht).right (h ▸ p.start_mem_support)
    have hty : t ≠ y := fun h ↦ hy_ncomp (h ▸ ht)
    rcases hinter z (hcut1 t (hsub1 (hcomp_eq ▸ ht)) htx hty z hzt.symm) (hp_sub2 z hzp) with
      rfl | rfl
    · exact Set.mem_singleton z
    · exact (hy_mem hzp).elim
  · have hsub2 : compOf G (insert y {z | z ∈ p.support}) w ⊆ V₂ :=
      compOf_subset_of_closed hw2 fun u hu huS v _ huv ↦
        hcut2 u hu (fun h ↦ huS (Or.inr (h ▸ p.start_mem_support))) (fun h ↦ huS (Or.inl h)) v huv
    obtain ⟨hzp, t, ht, hzt⟩ := mem_attachOf_iff.mp hz
    obtain ⟨q, hq⟩ := mem_compOf_iff.mp (hcomp_eq ▸ ht)
    have hq2 : ∀ s ∈ q.support, s ∈ V₂ := fun s hs ↦ by
      classical
      exact hsub2 (mem_compOf_iff.mpr
        ⟨q.takeUntil s hs, fun r hr ↦ hq r (q.support_takeUntil_subset_support hs hr)⟩)
    have htV2 : t ∈ V₂ := hq2 t q.end_mem_support
    have ht_comp2 : (⟨t, htV2⟩ : V₂) ∈
        compOf (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) {z | z ∈ p₂.support} ⟨w, hw2⟩ := by
      refine mem_compOf_iff.mpr
        ⟨(q.induce V₂ hq2).map (SimpleGraph.Hom.ofLE (le_addEdge _ _ _)), fun s hs ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hs
      obtain ⟨r, hr, rfl⟩ := hs
      have hsup : (q.induce V₂ hq2).support.map Subtype.val = q.support :=
        (Walk.support_map (Embedding.induce V₂).toHom (q.induce V₂ hq2)).symm.trans
          (congrArg Walk.support (Walk.map_induce q hq2))
      intro hrp2
      exact hq r.val (hsup ▸ List.mem_map_of_mem hr) (Or.inr ((hp_supp r.val).mpr ⟨r, hrp2, rfl⟩))
    obtain ⟨b, hb, hbz⟩ := (hp_supp z).mp hzp
    obtain rfl : (⟨z, hp_sub2 z hzp⟩ : V₂) = b := Subtype.ext hbz.symm
    have hadj : (G.induce V₂).Adj ⟨z, hp_sub2 z hzp⟩ ⟨t, htV2⟩ := hzt
    exact ⟨⟨z, hp_sub2 z hzp⟩, mem_attachOf_iff.mpr ⟨hb, ⟨t, htV2⟩, ht_comp2,
      le_addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩ hadj⟩, rfl⟩

/-- Case `y ∉ p.support` of `isTuttePath_of_avoiding_virtual_edge`. -/
private lemma avoiding_virtual_edge_of_notMem_y [Finite V] {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hxy : x ≠ y) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂) (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₂ : List V₂} (hyC2 : (⟨y, hy2⟩ : V₂) ∈ C₂) (hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂)
    {u : V₂} {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    {p : G.Walk x u.val} (hp_path : p.IsPath)
    (hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z)
    (hp_sub2 : ∀ z ∈ p.support, z ∈ V₂) (hy_mem : y ∉ p.support) : IsTuttePath G C p := by
  let G₂ := addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩
  have hy_le2 : (attachOf G₂ {z | z ∈ p₂.support} ⟨y, hy2⟩).ncard ≤ 2 :=
    hp₂.attach_le_two_of_mem_cycle ⟨y, hy2⟩ hyC2 fun hm ↦
      hy_mem ((hp_supp y).mpr ⟨⟨y, hy2⟩, hm, rfl⟩)
  have hle_y : ∀ w, y ∈ compOf G {z | z ∈ p.support} w →
      (attachOf G {z | z ∈ p.support} w).ncard ≤ 2 := fun w hyc ↦ by
    calc (attachOf G {z | z ∈ p.support} w).ncard
        ≤ (Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} ⟨y, hy2⟩).ncard :=
          Set.ncard_le_ncard (avoiding_virtual_edge_attach_of_mem_y hxy hx2 hy2 hcov hinter
            hcut1 hcut2 hp_supp hp_sub2 hy_mem hyc) (Set.toFinite _)
      _ = (attachOf G₂ {z | z ∈ p₂.support} ⟨y, hy2⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ 2 := hy_le2
  have hle_V1 : ∀ w, y ∉ compOf G {z | z ∈ p.support} w → w ∈ V₁ →
      (attachOf G {z | z ∈ p.support} w).ncard ≤ 1 := fun w hyc hw1 ↦ by
    have hsub := (avoiding_virtual_edge_attach_of_notMem_y hx2 hy2 hinter hcut1 hcut2
      hp_supp hp_sub2 hy_mem hyc).left hw1
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by rw [Set.ncard_singleton])
  have hle_V2 : ∀ w (hw2 : w ∈ V₂), y ∉ compOf G {z | z ∈ p.support} w →
      (attachOf G {z | z ∈ p.support} w).ncard ≤
        (attachOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard := fun w hw2 hyc ↦ by
    have hsub := (avoiding_virtual_edge_attach_of_notMem_y hx2 hy2 hinter hcut1 hcut2
      hp_supp hp_sub2 hy_mem hyc).right hw2
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_image_of_injective _ Subtype.val_injective)
  refine ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩
  · by_cases hyc : y ∈ compOf G {z | z ∈ p.support} w
    · exact (hle_y w hyc).trans (by omega)
    · rcases hcov w with hw1 | hw2
      · exact (hle_V1 w hyc hw1).trans (by omega)
      · exact (hle_V2 w hw2 hyc).trans (hp₂.attach_le_three ⟨w, hw2⟩
          fun hm ↦ hw ((hp_supp w).mpr ⟨⟨w, hw2⟩, hm, rfl⟩))
  · by_cases hyc : y ∈ compOf G {z | z ∈ p.support} c
    · exact hle_y c hyc
    · rcases hcov c with hc1 | hc2
      · exact (hle_V1 c hyc hc1).trans (by omega)
      · exact (hle_V2 c hc2 hyc).trans (hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩
          (hC2_sub ⟨c, hc2⟩ hcC) fun hm ↦ hc ((hp_supp c).mpr ⟨⟨c, hc2⟩, hm, rfl⟩))

/-- **Two-cut lift without virtual edge**: if `p₂` is a `C₂`-Tutte `x`--`u` path in
`G₂' = addEdge (G.induce V₂) x y` avoiding `s(x, y)`, then `p₂` lifts directly to a `C`-Tutte
`x`--`u` path in `G`. -/
theorem isTuttePath_of_avoiding_virtual_edge [Finite V] {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hxy : x ≠ y) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₂ : List V₂} (hyC2 : (⟨y, hy2⟩ : V₂) ∈ C₂) (hC2_sub : ∀ z : V₂, z.val ∈ C → z ∈ C₂)
    {u : V₂} {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    (hxy_not₂ : s((⟨x, hx2⟩ : V₂), ⟨y, hy2⟩) ∉ p₂.edges) :
    ∃ p : G.Walk x u.val,
      IsTuttePath G C p ∧
      (∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z) ∧
      (∀ e : Sym2 V, e ∈ p.edges ↔ ∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e) := by
  obtain ⟨p, hps, hpe⟩ := exists_walk_of_addEdge_induce_notMem p₂ hxy_not₂
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, hps]; exact hp₂.isPath.support_nodup.map Subtype.val_injective
  have hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.val = z := fun z ↦ by
    rw [hps, List.mem_map]
  have hp_edges : ∀ e : Sym2 V, e ∈ p.edges ↔ ∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e := fun e ↦ by
    rw [hpe, List.mem_map]
  have hp_sub2 : ∀ z ∈ p.support, z ∈ V₂ := fun z hz ↦ by
    obtain ⟨b, -, rfl⟩ := (hp_supp z).mp hz; exact b.property
  have hpre2 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) = {z : V₂ | z ∈ p₂.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
    refine ⟨fun ⟨b, hb, hEq⟩ ↦ ?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
    obtain rfl : t = b := Subtype.ext hEq.symm; exact hb
  by_cases hy_mem : y ∈ p.support
  · exact ⟨p, avoiding_virtual_edge_of_mem_y hx2 hy2 hcov hinter hcut1 hcut2 hC2_sub hp₂
      hp_path hp_supp hp_sub2 hpre2 hy_mem, hp_supp, hp_edges⟩
  · exact ⟨p, avoiding_virtual_edge_of_notMem_y hxy hx2 hy2 hcov hinter hcut1 hcut2 hyC2 hC2_sub
      hp₂ hp_path hp_supp hp_sub2 hy_mem, hp_supp, hp_edges⟩

/-- Splitting a simple `v`--`x₁` path `p₁''` containing `s(x₁, y₁)` deletes its final edge
`y₁ -- x₁` and leaves a simple `v`--`y₁` path avoiding `x₁` and `s(x₁, y₁)`. -/
private lemma subdivide_glue_extract_prefix {G : SimpleGraph V} {V₁ : Set V} {x y : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) {v : V₁}
    {p₁'' : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨x, hx1⟩}
    (hp₁'' : p₁''.IsPath) (hxy_mem : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁''.edges) :
    ∃ r1 : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨y, hy1⟩,
      r1.IsPath ∧ s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∉ r1.edges ∧ (⟨x, hx1⟩ : V₁) ∉ r1.support ∧
      (∀ z : V₁, z ∈ p₁''.support ↔ z ∈ r1.support ∨ z = ⟨x, hx1⟩) := by
  rcases path_split_at_edge hp₁'' hxy_mem with
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, -, hne1, -⟩ |
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, -, hne1, -⟩
  · exact (hdisj ⟨x, hx1⟩ r1.end_mem_support r2.end_mem_support).elim
  · cases r2 with
    | nil =>
      refine ⟨r1, hr1, hne1, fun hm ↦ hdisj ⟨x, hx1⟩ hm Walk.nil.start_mem_support,
        fun z ↦ by simpa only [Walk.support_nil, List.mem_singleton] using hsupp z⟩
    | cons _ r2' =>
      have hnd := hr2.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact (hnd.left r2'.end_mem_support).elim

/-- Lift a walk in a subdivided `2`-cut graph `G₂''` staying inside `V₂` down to a walk in `G`. -/
private lemma subdivide_lift_walk_from_V2'' {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    (hw0 : w₀ ∉ V₂) {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {a b : (insert w₀ V₂ : Set V)} (r : G₂''.Walk a b) (hr : ∀ t ∈ r.support, t.val ∈ V₂) :
    ∃ g : G.Walk a.val b.val,
      g.support = r.support.map Subtype.val ∧ g.edges = r.edges.map (Sym2.map Subtype.val) := by
  induction r with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons a1 a2 _ h12 r' ih =>
    have ha1 : a1.val ∈ V₂ := hr a1 List.mem_cons_self
    have ha2 : a2.val ∈ V₂ := hr a2 (List.mem_cons_of_mem a1 r'.start_mem_support)
    have hG12 : G.Adj a1.val a2.val := by
      rcases (hG₂''_adj a1 a2).mp h12 with ⟨-, -, hG⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
      · exact hG
      · exact (hw0 (hEq ▸ ha1)).elim
      · exact (hw0 (hEq ▸ ha2)).elim
    obtain ⟨g', hg's, hg'e⟩ := ih (fun t ht ↦ hr t (List.mem_cons_of_mem a1 ht))
    exact ⟨Walk.cons hG12 g', by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hg's],
      by rw [Walk.edges_cons, Walk.edges_cons, List.map_cons, hg'e]; rfl⟩

/-- Lift a walk in `G` staying inside `V₂` up to a walk in a subdivided `2`-cut graph `G₂''`. -/
private lemma subdivide_lift_walk_to_V2'' {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {a b : V} (r : G.Walk a b) (hr : ∀ s ∈ r.support, s ∈ V₂) :
    ∃ r' : G₂''.Walk ⟨a, Or.inr (hr a r.start_mem_support)⟩ ⟨b, Or.inr (hr b r.end_mem_support)⟩,
      r'.support.map Subtype.val = r.support := by
  induction r with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons a1 a2 _ h12 r' ih =>
    have ha1 : a1 ∈ V₂ := hr a1 List.mem_cons_self
    have ha2 : a2 ∈ V₂ := hr a2 (List.mem_cons_of_mem a1 r'.start_mem_support)
    have h12' : G₂''.Adj ⟨a1, Or.inr ha1⟩ ⟨a2, Or.inr ha2⟩ :=
      (hG₂''_adj _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)
    obtain ⟨q', hq'⟩ := ih (fun s hs ↦ hr s (List.mem_cons_of_mem a1 hs))
    exact ⟨Walk.cons h12' q', by rw [Walk.support_cons, Walk.support_cons, List.map_cons, hq']⟩

/-- Component equivalence between `G` and the subdivided graph `G₂''` for every `w ∈ V₂`. -/
private lemma subdivide_glue_comp2_eq {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    (hw0 : w₀ ∉ V₂) {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {v_g u_g : V} {p : G.Walk v_g u_g}
    (hclosed2' : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w' : V, w' ∉ ({t : V | t ∈ p.support} : Set V) → G.Adj z w' → w' ∈ V₂)
    {u : (insert w₀ V₂ : Set V)} {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u}
    (hpre2_iff : ∀ t : (insert w₀ V₂ : Set V), t.val ∈ V₂ → (t.val ∈ p.support ↔ t ∈ p₂''.support))
    {w : V} (hw2 : w ∈ V₂) :
    Subtype.val '' compOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ =
      compOf G {z | z ∈ p.support} w := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr⟩ := mem_compOf_iff.mp ht
    have hr2 : ∀ s ∈ r.support, s.val ∈ V₂ := fun s hs ↦ s.property.elim
      (fun hEq ↦ by
        have hs0 : s = ⟨w₀, Or.inl rfl⟩ := Subtype.ext hEq
        exact (hr s hs (hs0 ▸ p₂''.start_mem_support)).elim) id
    obtain ⟨g, hgs, -⟩ := subdivide_lift_walk_from_V2'' hw0 hG₂''_adj r hr2
    refine mem_compOf_iff.mpr ⟨g, fun s hs ↦ ?_⟩
    rw [hgs, List.mem_map] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    exact mt (hpre2_iff a (hr2 a ha)).mp (hr a ha)
  · intro hz
    have hzV2 : z ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' hz
    obtain ⟨g, hg⟩ := mem_compOf_iff.mp hz
    have hg2 : ∀ s ∈ g.support, s ∈ V₂ := fun s hs ↦ by
      classical
      exact compOf_subset_of_closed hw2 hclosed2' (mem_compOf_iff.mpr
        ⟨g.takeUntil s hs, fun r hr ↦ hg r (g.support_takeUntil_subset_support hs hr)⟩)
    obtain ⟨r', hr's⟩ := subdivide_lift_walk_to_V2'' hG₂''_adj g hg2
    refine ⟨⟨z, Or.inr hzV2⟩, mem_compOf_iff.mpr ⟨r', fun s hs hsp2 ↦ ?_⟩, rfl⟩
    have hs_mem : s.val ∈ g.support := by rw [← hr's, List.mem_map]; exact ⟨s, hs, rfl⟩
    exact hg s.val hs_mem ((hpre2_iff s (hg2 s.val hs_mem)).mpr hsp2)

/-- Attachment equivalence between `G` and the subdivided graph `G₂''` for every vertex `w ∈ V₂`
outside the glued path `p`. -/
private lemma subdivide_glue_attach2_eq {G : SimpleGraph V} {V₂ : Set V} {x y w₀ : V}
    (hw0 : w₀ ∉ V₂) {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {v_g u_g : V} {p : G.Walk v_g u_g} (hx_mem_p : x ∈ p.support) (hy_mem_p : y ∈ p.support)
    (hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) → ∀ w : V, G.Adj z w → w ∈ V₂)
    {u : (insert w₀ V₂ : Set V)} {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u}
    (hpre2_iff : ∀ t : (insert w₀ V₂ : Set V), t.val ∈ V₂ → (t.val ∈ p.support ↔ t ∈ p₂''.support))
    {w : V} (hw2 : w ∈ V₂) :
    Subtype.val '' attachOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ =
      attachOf G {z | z ∈ p.support} w := by
  have hclosed2' : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w' : V, w' ∉ ({t : V | t ∈ p.support} : Set V) → G.Adj z w' → w' ∈ V₂ :=
    fun z hz hzp w' _ hzw ↦ hclosed2 z hz hzp w' hzw
  have hcomp2 := subdivide_glue_comp2_eq hw0 hG₂''_adj hclosed2' hpre2_iff hw2
  ext z
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hap2, t, ht, hat⟩ := mem_attachOf_iff.mp ha
    have ht_mem : t.val ∈ compOf G {z | z ∈ p.support} w := hcomp2 ▸ ⟨t, ht, rfl⟩
    have ht_notp : t.val ∉ p.support := (notMem_of_mem_compOf ht_mem).right
    have ht2 : t.val ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' ht_mem
    rcases (hG₂''_adj a t).mp hat with ⟨ha2, -, hG⟩ | ⟨-, htx | hty⟩ | ⟨htw, -⟩
    · exact mem_attachOf_iff.mpr ⟨(hpre2_iff a ha2).mpr hap2, t.val, ht_mem, hG⟩
    · exact (ht_notp (htx ▸ hx_mem_p)).elim
    · exact (ht_notp (hty ▸ hy_mem_p)).elim
    · exact (hw0 (htw ▸ ht2)).elim
  · intro hz
    obtain ⟨hzp, t, ht, hzt⟩ := mem_attachOf_iff.mp hz
    have ht2 : t ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' ht
    have hz2 : z ∈ V₂ := hclosed2 t ht2 (notMem_of_mem_compOf ht).right z hzt.symm
    obtain ⟨u0, hu0, hu0t⟩ :
        t ∈ Subtype.val '' compOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ := hcomp2.symm ▸ ht
    obtain rfl : (⟨t, Or.inr ht2⟩ : (insert w₀ V₂ : Set V)) = u0 := Subtype.ext hu0t.symm
    exact ⟨⟨z, Or.inr hz2⟩, mem_attachOf_iff.mpr ⟨(hpre2_iff ⟨z, Or.inr hz2⟩ hz2).mp hzp,
      ⟨t, Or.inr ht2⟩, hu0, (hG₂''_adj _ _).mpr (Or.inl ⟨hz2, ht2, hzt⟩)⟩, rfl⟩

/-- Preimage support characterizations for `p = p₁.append p₂` on both sides `V₁` and `V₂''`. -/
private lemma subdivide_glue_preimages {G : SimpleGraph V} {V₁ V₂ : Set V} {x y w₀ : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)} {v : V₁} {u : (insert w₀ V₂ : Set V)}
    {p₁'' : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨x, hx1⟩}
    {r1 : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨y, hy1⟩}
    (hp1_supp_iff : ∀ z : V₁, z ∈ p₁''.support ↔ z ∈ r1.support ∨ z = ⟨x, hx1⟩)
    {p₁ : G.Walk v.val y} (hp₁s : p₁.support = r1.support.map Subtype.val)
    {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u} {hstep : G₂''.Adj ⟨w₀, Or.inl rfl⟩ ⟨y, Or.inr hy2⟩}
    {q₂ : G₂''.Walk ⟨y, Or.inr hy2⟩ u} (hp₂_eq : p₂'' = Walk.cons hstep q₂)
    (hq2_in2 : ∀ t ∈ q₂.support, t.val ∈ V₂)
    (hx_mem_q2 : (⟨x, Or.inr hx2⟩ : (insert w₀ V₂ : Set V)) ∈ q₂.support)
    {p₂ : G.Walk y u.val} (hp₂s : p₂.support = q₂.support.map Subtype.val) :
    (∀ t : V₁, t.val ∈ (p₁.append p₂).support ↔ t ∈ p₁''.support) ∧
    (∀ t : (insert w₀ V₂ : Set V), t.val ∈ V₂ →
      (t.val ∈ (p₁.append p₂).support ↔ t ∈ p₂''.support)) := by
  refine ⟨fun t ↦ ?_, fun t ht2 ↦ ?_⟩
  · rw [Walk.mem_support_append_iff, hp1_supp_iff, hp₁s, hp₂s, List.mem_map, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (⟨a, ha, hEq⟩ | ⟨b, hb, hEq⟩)
      · obtain rfl : t = a := Subtype.ext hEq.symm; exact Or.inl ha
      · rcases hinter t.val t.property (hEq ▸ hq2_in2 b hb) with h1 | h2
        · exact Or.inr (Subtype.ext h1)
        · obtain rfl : t = ⟨y, hy1⟩ := Subtype.ext h2; exact Or.inl r1.end_mem_support
    · rintro (ht1 | rfl)
      · exact Or.inl ⟨t, ht1, rfl⟩
      · exact Or.inr ⟨⟨x, Or.inr hx2⟩, hx_mem_q2, rfl⟩
  · rw [Walk.mem_support_append_iff, hp₁s, hp₂s, List.mem_map, List.mem_map,
      hp₂_eq, Walk.support_cons, List.mem_cons]
    refine ⟨?_, ?_⟩
    · rintro (⟨a, -, hEq⟩ | ⟨b, hb, hEq⟩)
      · rcases hinter t.val (hEq ▸ a.property) ht2 with h1 | h2
        · obtain rfl : t = ⟨x, Or.inr hx2⟩ := Subtype.ext h1; exact Or.inr hx_mem_q2
        · obtain rfl : t = ⟨y, Or.inr hy2⟩ := Subtype.ext h2; exact Or.inr q₂.start_mem_support
      · obtain rfl : t = b := Subtype.ext hEq.symm; exact Or.inr hb
    · rintro (hEq | htq)
      · have htw : t.val = w₀ := congrArg Subtype.val hEq
        exact (hw0 (htw ▸ ht2)).elim
      · exact Or.inr ⟨t, htq, rfl⟩

/-- Assemble the `IsTuttePath` conclusion for `isTuttePath_of_subdivide_glue` from the constructed
simple path `p = p₁.append p₂` and its two-sided support preimage equivalences. -/
private lemma subdivide_glue_isTuttePath {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y w₀ : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hw0 : w₀ ∉ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂'' : List (insert w₀ V₂ : Set V)}
    (hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁)
    (hC2_sub : ∀ z : V₂, z.val ∈ C → (⟨z.val, Or.inr z.property⟩ : (insert w₀ V₂ : Set V)) ∈ C₂'')
    {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {v : V₁} {u : (insert w₀ V₂ : Set V)}
    {p₁'' : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨x, hx1⟩}
    (hp₁'' : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁'')
    (hxy_mem₁ : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁''.edges)
    {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u} (hp₂'' : IsTuttePath G₂'' C₂'' p₂'')
    {p : G.Walk v.val u.val} (hp_path : p.IsPath)
    (hx_mem_p : x ∈ p.support) (hy_mem_p : y ∈ p.support)
    (hpre1_iff : ∀ t : V₁, t.val ∈ p.support ↔ t ∈ p₁''.support)
    (hpre2_iff :
      ∀ t : (insert w₀ V₂ : Set V), t.val ∈ V₂ → (t.val ∈ p.support ↔ t ∈ p₂''.support)) :
    IsTuttePath G C p := by
  have hpre1 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) = {z : V₁ | z ∈ p₁''.support} :=
    Set.ext hpre1_iff
  have hclosed1 : ∀ z ∈ V₁, z ∉ ({t : V | t ∈ p.support} : Set V) → ∀ w : V, G.Adj z w → w ∈ V₁ :=
    fun z hz1 hzp w hzw ↦
      hcut1 z hz1 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
  have hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) → ∀ w : V, G.Adj z w → w ∈ V₂ :=
    fun z hz2 hzp w hzw ↦
      hcut2 z hz2 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
  have hncard1 : ∀ (w : V) (hw1 : w ∈ V₁), (attachOf G {z | z ∈ p.support} w).ncard =
      (attachOf (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) {z | z ∈ p₁''.support} ⟨w, hw1⟩).ncard :=
    fun w hw1 ↦ by
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw1⟩ : V₁)) hclosed1, hpre1,
        ← attachOf_addEdge_eq p₁''.end_mem_support (p₁''.snd_mem_support_of_mem_edges hxy_mem₁)]
  have hncard2 : ∀ (w : V) (hw2 : w ∈ V₂), (attachOf G {z | z ∈ p.support} w).ncard =
      (attachOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩).ncard := fun w hw2 ↦ by
    rw [← subdivide_glue_attach2_eq hw0 hG₂''_adj hx_mem_p hy_mem_p hclosed2 hpre2_iff hw2,
      Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩
  · rcases hcov w with hw1 | hw2
    · rw [hncard1 w hw1]
      exact hp₁''.attach_le_three ⟨w, hw1⟩ fun hm ↦ hw ((hpre1_iff ⟨w, hw1⟩).mpr hm)
    · rw [hncard2 w hw2]
      exact hp₂''.attach_le_three ⟨w, Or.inr hw2⟩ fun hm ↦
        hw ((hpre2_iff ⟨w, Or.inr hw2⟩ hw2).mpr hm)
  · rcases hcov c with hc1 | hc2
    · rw [hncard1 c hc1]
      exact hp₁''.attach_le_two_of_mem_cycle ⟨c, hc1⟩ (hC1_sub ⟨c, hc1⟩ hcC) fun hm ↦
        hc ((hpre1_iff ⟨c, hc1⟩).mpr hm)
    · rw [hncard2 c hc2]
      exact hp₂''.attach_le_two_of_mem_cycle ⟨c, Or.inr hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC) fun hm ↦
        hc ((hpre2_iff ⟨c, Or.inr hc2⟩ hc2).mpr hm)

/-- **Two-cut subdivision gluing Tutte theorem**: given a `2`-cut decomposition `(V₁, V₂)` with
`V₁ ∩ V₂ = {x, y}`, a subdivision graph `G₂''` on `V₂'' = insert w₀ V₂` (`w₀ ∉ V₂`, adjacent only
to `x` and `y` in `G₂''`), a Tutte `v`--`x` path `p₁''` in `G₁' = addEdge (G.induce V₁) x y`
containing `s(x, y)` (hence ending with `y -- x`), and a Tutte `w₀`--`u` path `p₂''` in `G₂''`
starting `w₀ -- y` whose tail `p₂` passes through `x`, gluing `p₁'' - x` with `p₂` at `y` yields
a `C`-Tutte `v`--`u` path in `G` containing every edge of `p₂''` not incident to `w₀`. -/
theorem isTuttePath_of_subdivide_glue {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y w₀ : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂'' : List (insert w₀ V₂ : Set V)}
    (hC1_sub : ∀ z : V₁, z.val ∈ C → z ∈ C₁)
    (hC2_sub : ∀ z : V₂, z.val ∈ C → (⟨z.val, Or.inr z.property⟩ : (insert w₀ V₂ : Set V)) ∈ C₂'')
    {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.val ∈ V₂ ∧ b.val ∈ V₂ ∧ G.Adj a.val b.val) ∨
      (a.val = w₀ ∧ (b.val = x ∨ b.val = y)) ∨
      (b.val = w₀ ∧ (a.val = x ∨ a.val = y)))
    {v : V₁} {u : (insert w₀ V₂ : Set V)}
    {p₁'' : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨x, hx1⟩}
    (hp₁'' : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁'')
    (hxy_mem₁ : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁''.edges)
    {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u}
    (hp₂'' : IsTuttePath G₂'' C₂'' p₂'')
    (hfirst : ∃ (hstep : G₂''.Adj ⟨w₀, Or.inl rfl⟩ ⟨y, Or.inr hy2⟩)
      (q₂ : G₂''.Walk ⟨y, Or.inr hy2⟩ u), p₂'' = Walk.cons hstep q₂)
    (hx_mem₂ : (⟨x, Or.inr hx2⟩ : (insert w₀ V₂ : Set V)) ∈ p₂''.support) :
    ∃ p : G.Walk v.val u.val,
      IsTuttePath G C p ∧
      (∀ e : Sym2 (insert w₀ V₂ : Set V), e ∈ p₂''.edges →
        (⟨w₀, Or.inl rfl⟩ : (insert w₀ V₂ : Set V)) ∉ e → e.map Subtype.val ∈ p.edges) := by
  obtain ⟨r1, hr1_path, hr1_not_xy, hx1_not_r1, hp1_supp_iff⟩ :=
    subdivide_glue_extract_prefix hx1 hy1 hp₁''.isPath hxy_mem₁
  obtain ⟨p₁, hp₁s, _⟩ := exists_walk_of_addEdge_induce_notMem r1 hr1_not_xy
  obtain ⟨hstep, q₂, hp₂_eq⟩ := hfirst
  have hnd2 := hp₂''.isPath.support_nodup
  rw [hp₂_eq, Walk.support_cons, List.nodup_cons] at hnd2
  obtain ⟨hw0_not_q2, hq2_nd⟩ := hnd2
  have hq2_in2 : ∀ t ∈ q₂.support, t.val ∈ V₂ := fun t ht ↦ t.property.elim
    (fun hEq ↦ by
      have ht0 : (⟨w₀, Or.inl rfl⟩ : (insert w₀ V₂ : Set V)) = t := Subtype.ext hEq.symm
      exact (hw0_not_q2 (ht0 ▸ ht)).elim) id
  obtain ⟨p₂, hp₂s, hp₂e⟩ := subdivide_lift_walk_from_V2'' hw0 hG₂''_adj q₂ hq2_in2
  have hx_mem_q2 : (⟨x, Or.inr hx2⟩ : (insert w₀ V₂ : Set V)) ∈ q₂.support := by
    rw [hp₂_eq, Walk.support_cons, List.mem_cons] at hx_mem₂
    exact hx_mem₂.resolve_left fun hEq ↦ by
      have hxw : x = w₀ := congrArg Subtype.val hEq
      exact hw0 (hxw ▸ hx2)
  have hp_path : (p₁.append p₂).IsPath := isPath_append_of_inter_eq_mid
    (by rw [Walk.isPath_def, hp₁s]; exact hr1_path.support_nodup.map Subtype.val_injective)
    (by rw [Walk.isPath_def, hp₂s]; exact hq2_nd.map Subtype.val_injective) fun s hs1 hs2 ↦ by
      rw [hp₁s, List.mem_map] at hs1; obtain ⟨t1, ht1, rfl⟩ := hs1
      rw [hp₂s, List.mem_map] at hs2; obtain ⟨t2, ht2, hEq⟩ := hs2
      rcases hinter t1.val t1.property (hEq ▸ hq2_in2 t2 ht2) with h1 | h2
      · obtain rfl : (⟨x, hx1⟩ : V₁) = t1 := Subtype.ext h1.symm; exact (hx1_not_r1 ht1).elim
      · exact h2
  have hx_mem_p : x ∈ (p₁.append p₂).support :=
    (Walk.mem_support_append_iff p₁ p₂).mpr
      (Or.inr (by rw [hp₂s, List.mem_map]; exact ⟨_, hx_mem_q2, rfl⟩))
  obtain ⟨hpre1_iff, hpre2_iff⟩ := subdivide_glue_preimages hx1 hy1 hx2 hy2 hw0 hinter hp1_supp_iff
    hp₁s hp₂_eq hq2_in2 hx_mem_q2 hp₂s
  refine ⟨p₁.append p₂, subdivide_glue_isTuttePath hx1 hy1 hw0 hcov hcut1 hcut2 hC1_sub hC2_sub
    hG₂''_adj hp₁'' hxy_mem₁ hp₂'' hp_path hx_mem_p
    ((Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)) hpre1_iff hpre2_iff,
    fun e he hnotw ↦ ?_⟩
  rw [hp₂_eq, Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | heq2
  · exact (hnotw (Sym2.mem_mk_left _ _)).elim
  · rw [Walk.edges_append, List.mem_append]
    exact Or.inr (by rw [hp₂e, List.mem_map]; exact ⟨e, heq2, rfl⟩)

end TwoCutSurgeries

end PaperLib.PlanarHamiltonian
