module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

/-!
# Combinatorial Two-Cut Surgeries for Tutte Paths

This module proves the three purely combinatorial Tutte-path surgery lemmas used in Part 1
(existence of a `(v, e)`-separating `2`-cut `{x, y}`) of the inductive proof of Thomassen's
circuit-graph Tutte-path theorem:

* `path_split_at_edge`: decomposing a simple path at an edge into two vertex-disjoint subpaths.
* `isTuttePath_splice_edge`: replacing a virtual boundary edge `s(x, y)` in a Tutte path on one
  side of a `2`-cut by a Tutte `x`--`y` path on the complementary side (covers Subcase 1.1 and
  Subcase 1.2 when `s(x, y)` is used).
* `isTuttePath_of_avoiding_virtual_edge`: lifting a Tutte path avoiding `s(x, y)` directly across
  a `2`-cut (covers Subcase 1.2 when `s(x, y)` is unused).
* `isTuttePath_of_subdivide_glue`: gluing a Tutte `v`--`x` path ending in `y - x` on the `V₁` side
  with a Tutte `w₀`--`u` path starting `w₀ - y` and passing through `x` on the subdivided `V₂''`
  side (covers Subcase 1.3).
-/

@[expose] public section

namespace PaperLib.PlanarHamiltonian

open ChenYuPlanar SimpleGraph Set

section TwoCutSurgeries

variable {V : Type*}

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
  | nil => simp at he
  | @cons x y z hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    obtain ⟨hx_not, hq_nd⟩ := hnd
    have hq_path : q.IsPath := (Walk.isPath_def q).mpr hq_nd
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | he_q
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        refine ⟨Walk.nil, q, Walk.IsPath.nil, hq_path, fun t ↦ by simp,
          fun t ht ↦ by simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ hx_not,
          fun e' ↦ by simp, by simp, fun hm ↦ hx_not (q.fst_mem_support_of_mem_edges hm)⟩
      · right
        refine ⟨Walk.nil, q, Walk.IsPath.nil, hq_path, fun t ↦ by simp,
          fun t ht ↦ by simp only [Walk.support_nil, List.mem_singleton] at ht; exact ht ▸ hx_not,
          fun e' ↦ by simp [Sym2.eq_swap], by simp,
          fun hm ↦ hx_not (q.snd_mem_support_of_mem_edges hm)⟩
    · have hxy_ne_ab : s(x, y) ≠ s(a, b) := fun hEq ↦ by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_not (q.fst_mem_support_of_mem_edges he_q)
        · exact hx_not (q.snd_mem_support_of_mem_edges he_q)
      rcases ih hq_path he_q with
          ⟨q1, q2, hq1, hq2, hsupp, hdisj, hedges, hne1, hne2⟩ |
          ⟨q1, q2, hq1, hq2, hsupp, hdisj, hedges, hne1, hne2⟩
      · left
        have hx_not1 : x ∉ q1.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inl h))
        have hx_not2 : x ∉ q2.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inr h))
        refine ⟨Walk.cons hxy q1, q2,
          (Walk.isPath_def _).mpr (List.nodup_cons.mpr ⟨hx_not1, hq1.support_nodup⟩), hq2,
          fun t ↦ by simp [hsupp, or_assoc],
          fun t ht ↦ by
            rcases List.mem_cons.mp ht with rfl | ht1
            · exact hx_not2
            · exact hdisj t ht1,
          fun e' ↦ by simp [hedges, or_assoc],
          fun hm ↦ by
            rw [Walk.edges_cons, List.mem_cons] at hm
            exact hm.elim (fun h ↦ hxy_ne_ab h.symm) hne1,
          hne2⟩
      · right
        have hx_not1 : x ∉ q1.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inl h))
        have hx_not2 : x ∉ q2.support := fun h ↦ hx_not ((hsupp x).mpr (Or.inr h))
        refine ⟨Walk.cons hxy q1, q2,
          (Walk.isPath_def _).mpr (List.nodup_cons.mpr ⟨hx_not1, hq1.support_nodup⟩), hq2,
          fun t ↦ by simp [hsupp, or_assoc],
          fun t ht ↦ by
            rcases List.mem_cons.mp ht with rfl | ht1
            · exact hx_not2
            · exact hdisj t ht1,
          fun e' ↦ by simp [hedges, or_assoc],
          fun hm ↦ by
            rw [Walk.edges_cons, List.mem_cons] at hm
            exact hm.elim (fun h ↦ hxy_ne_ab h.symm) hne1,
          hne2⟩

/-- Lift a walk in `addEdge (G.induce D) a b` that avoids the edge `s(a, b)` to a walk in `G`
with the same support (mapped by `Subtype.val`) and edges (mapped by `Sym2.map Subtype.val`). -/
lemma exists_walk_of_addEdge_induce_notMem {G : SimpleGraph V} {D : Set V}
    {a b : D} {u v : D} (p : (addEdge (G.induce D) a b).Walk u v)
    (hnot : s(a, b) ∉ p.edges) :
    ∃ q : G.Walk u.1 v.1,
      q.support = p.support.map Subtype.val ∧
      q.edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl, rfl⟩
  | @cons x y z hxy p' ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hGxy : G.Adj x.1 y.1 := by
      rcases addEdge_adj.mp hxy with h | ⟨heq, -⟩
      · exact h
      · exact (hnot.1 heq.symm).elim
    obtain ⟨q', hq's, hq'e⟩ := ih hnot.2
    exact ⟨Walk.cons hGxy q', by simp [hq's], by simp [hq'e]⟩

/-- A simple path between `a` and `b` containing an edge `e ≠ s(a, b)` cannot contain `s(a, b)`. -/
lemma notMem_edges_endpoints_of_mem_edges_ne {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) {e : Sym2 V} (he : e ∈ p.edges) (hne : e ≠ s(a, b)) :
    s(a, b) ∉ p.edges := by
  intro hab
  cases p with
  | nil => simp at hab
  | @cons _ c _ hac q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.edges_cons, List.mem_cons] at hab
    have hcb : c = b := by
      rcases hab with hEq | hmem
      · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h2.symm
        · exact (hac.ne h1).elim
      · exact (hnd.1 (q.fst_mem_support_of_mem_edges hmem)).elim
    subst hcb
    cases q with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      exact hne he
    | cons _ q' =>
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2.1 q'.end_mem_support

/-- **Two-cut edge-splicing Tutte theorem** (covers Subcases 1.1 and 1.2 when `s(x, y)` is used):
given a `2`-cut decomposition `V = V₁ ∪ V₂` with `V₁ ∩ V₂ = {x, y}` and no edges between
`V₁ \ {x, y}` and `V₂ \ {x, y}`, splicing a Tutte `x`--`y` path `p₂` in `G₂'` (avoiding `s(x, y)`)
in place of `s(x, y)` inside a Tutte `u`--`v` path `p₁` in `G₁'` yields a `C`-Tutte `u`--`v` path
in `G` containing every edge of `p₂` and every edge of `p₁` except `s(x, y)`. -/
theorem isTuttePath_splice_edge {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂ : List V₂}
    (hC1_sub : ∀ z : V₁, z.1 ∈ C → z ∈ C₁)
    (hC2_sub : ∀ z : V₂, z.1 ∈ C → z ∈ C₂)
    {u v : V₁}
    {p₁ : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk u v}
    (hp₁ : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁)
    (hxy_mem : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁.edges)
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ ⟨y, hy2⟩}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    (hxy_not₂ : s((⟨x, hx2⟩ : V₂), ⟨y, hy2⟩) ∉ p₂.edges) :
    ∃ p : G.Walk u.1 v.1,
      IsTuttePath G C p ∧
      (∀ z : V, z ∈ p.support ↔
        (∃ a ∈ p₁.support, a.1 = z) ∨ (∃ b ∈ p₂.support, b.1 = z)) ∧
      (∀ e : Sym2 V, e ∈ p.edges ↔
        (∃ e₁ ∈ p₁.edges, e₁ ≠ s(⟨x, hx1⟩, ⟨y, hy1⟩) ∧ e₁.map Subtype.val = e) ∨
        (∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e)) := by
  let x₁ : V₁ := ⟨x, hx1⟩
  let y₁ : V₁ := ⟨y, hy1⟩
  let x₂ : V₂ := ⟨x, hx2⟩
  let y₂ : V₂ := ⟨y, hy2⟩
  obtain ⟨q₂, hq₂s, hq₂e⟩ := exists_walk_of_addEdge_induce_notMem p₂ hxy_not₂
  have hq₂_path : q₂.IsPath := by
    rw [Walk.isPath_def, hq₂s]
    exact hp₂.isPath.support_nodup.map Subtype.val_injective
  have hq₂_in2 : ∀ z ∈ q₂.support, z ∈ V₂ := fun z hz ↦ by
    rw [hq₂s, List.mem_map] at hz; obtain ⟨b, -, rfl⟩ := hz; exact b.2
  have hbuild : ∀ (a b : V₁) (_ : a.1 = x ∧ b.1 = y ∨ a.1 = y ∧ b.1 = x)
      (r1 : (addEdge (G.induce V₁) x₁ y₁).Walk u a)
      (r2 : (addEdge (G.induce V₁) x₁ y₁).Walk b v)
      (_ : r1.IsPath) (_ : r2.IsPath)
      (_ : ∀ z, z ∈ p₁.support ↔ z ∈ r1.support ∨ z ∈ r2.support)
      (_ : ∀ z, z ∈ r1.support → z ∉ r2.support)
      (_ : ∀ e', e' ∈ p₁.edges ↔ e' ∈ r1.edges ∨ e' = s(x₁, y₁) ∨ e' ∈ r2.edges)
      (_ : s(x₁, y₁) ∉ r1.edges) (_ : s(x₁, y₁) ∉ r2.edges),
      ∃ p : G.Walk u.1 v.1,
        IsTuttePath G C p ∧
        (∀ z : V, z ∈ p.support ↔
          (∃ a' ∈ p₁.support, a'.1 = z) ∨ (∃ b' ∈ p₂.support, b'.1 = z)) ∧
        (∀ e : Sym2 V, e ∈ p.edges ↔
          (∃ e₁ ∈ p₁.edges, e₁ ≠ s(x₁, y₁) ∧ e₁.map Subtype.val = e) ∨
          (∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e)) := by
    intro a b hab r1 r2 hr1 hr2 hsupp hdisj hedges hne1 hne2
    obtain ⟨g1, hg1s, hg1e⟩ := exists_walk_of_addEdge_induce_notMem r1 hne1
    obtain ⟨g2, hg2s, hg2e⟩ := exists_walk_of_addEdge_induce_notMem r2 hne2
    have hg1_path : g1.IsPath := by
      rw [Walk.isPath_def, hg1s]; exact hr1.support_nodup.map Subtype.val_injective
    have hg2_path : g2.IsPath := by
      rw [Walk.isPath_def, hg2s]; exact hr2.support_nodup.map Subtype.val_injective
    have hg1_in1 : ∀ z ∈ g1.support, z ∈ V₁ := fun z hz ↦ by
      rw [hg1s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.2
    have hg2_in1 : ∀ z ∈ g2.support, z ∈ V₁ := fun z hz ↦ by
      rw [hg2s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.2
    have hmid : ∃ m : G.Walk a.1 b.1, m.IsPath ∧
        (∀ z, z ∈ m.support ↔ z ∈ q₂.support) ∧
        (∀ e, e ∈ m.edges ↔ e ∈ q₂.edges) := by
      rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact ⟨q₂.copy ha'.symm hb'.symm,
          by rw [Walk.isPath_def, Walk.support_copy]; exact hq₂_path.support_nodup,
          fun z ↦ by simp, fun e ↦ by simp⟩
      · exact ⟨q₂.reverse.copy ha'.symm hb'.symm,
          by rw [Walk.isPath_def, Walk.support_copy]; exact hq₂_path.reverse.support_nodup,
          fun z ↦ by simp [Walk.support_reverse], fun e ↦ by simp [Walk.edges_reverse]⟩
    obtain ⟨m, hm_path, hm_supp, hm_edges⟩ := hmid
    let p : G.Walk u.1 v.1 := (g1.append m).append g2
    have hdisj_g12 : ∀ z, z ∈ g1.support → z ∉ g2.support := fun z hz1 hz2 ↦ by
      rw [hg1s, List.mem_map] at hz1; rw [hg2s, List.mem_map] at hz2
      obtain ⟨t1, ht1, rfl⟩ := hz1; obtain ⟨t2, ht2, hEq⟩ := hz2
      exact hdisj t1 ht1 (Subtype.ext hEq.symm ▸ ht2)
    have hdisj_g1m : ∀ z, z ∈ g1.support → z ∈ m.support → z = a.1 := fun z hz1 hzm ↦ by
      have hzV1 : z ∈ V₁ := hg1_in1 z hz1
      have hzV2 : z ∈ V₂ := hq₂_in2 z ((hm_supp z).mp hzm)
      have hzb : z ≠ b.1 := fun hEq ↦ hdisj_g12 z hz1 (hEq ▸ g2.start_mem_support)
      rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        rcases hinter z hzV1 hzV2 with rfl | rfl
      · exact ha'.symm
      · exact (hzb hb'.symm).elim
      · exact (hzb hb'.symm).elim
      · exact ha'.symm
    have hdisj_mg2 : ∀ z, z ∈ m.support → z ∈ g2.support → z = b.1 := fun z hzm hz2 ↦ by
      have hzV1 : z ∈ V₁ := hg2_in1 z hz2
      have hzV2 : z ∈ V₂ := hq₂_in2 z ((hm_supp z).mp hzm)
      have hza : z ≠ a.1 := fun hEq ↦ hdisj_g12 z (hEq ▸ g1.end_mem_support) hz2
      rcases hab with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        rcases hinter z hzV1 hzV2 with rfl | rfl
      · exact (hza ha'.symm).elim
      · exact hb'.symm
      · exact hb'.symm
      · exact (hza ha'.symm).elim
    have hp_path : p.IsPath := by
      have h1m : (g1.append m).IsPath := by
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hg1_path.support_nodup, hm_path.support_nodup.tail, fun s hs t ht hst ↦ ?_⟩
        subst hst
        have hs_m : s ∈ m.support := List.mem_of_mem_tail ht
        have hsa : s = a.1 := hdisj_g1m s hs hs_m
        subst hsa
        cases hms : m.support with
        | nil => exact (Walk.support_ne_nil m hms).elim
        | cons h0 t0 =>
          have hh0 : h0 = a.1 := by simpa [hms] using Walk.head_support m
          have hndm := hm_path.support_nodup
          rw [hms, List.nodup_cons] at hndm
          rw [hms, List.tail_cons] at ht
          exact hndm.1 (hh0 ▸ ht)
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨h1m.support_nodup, hg2_path.support_nodup.tail, fun s hs t ht hst ↦ ?_⟩
      subst hst
      have hs_g2 : s ∈ g2.support := List.mem_of_mem_tail ht
      have hsb : s = b.1 := by
        rcases (Walk.mem_support_append_iff g1 m).mp hs with h1 | hm
        · exact (hdisj_g12 s h1 hs_g2).elim
        · exact hdisj_mg2 s hm hs_g2
      subst hsb
      cases hgs : g2.support with
      | nil => exact (Walk.support_ne_nil g2 hgs).elim
      | cons h0 t0 =>
        have hh0 : h0 = b.1 := by simpa [hgs] using Walk.head_support g2
        have hnd2 := hg2_path.support_nodup
        rw [hgs, List.nodup_cons] at hnd2
        rw [hgs, List.tail_cons] at ht
        exact hnd2.1 (hh0 ▸ ht)
    have hp_supp : ∀ z : V, z ∈ p.support ↔
        (∃ a' ∈ p₁.support, a'.1 = z) ∨ (∃ b' ∈ p₂.support, b'.1 = z) := fun z ↦ by
      simp only [p, Walk.mem_support_append_iff, hg1s, hg2s, hm_supp, hq₂s, List.mem_map]
      constructor
      · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · exact Or.inl ⟨t, (hsupp t).mpr (Or.inl ht), rfl⟩
        · exact Or.inr ⟨t, ht, rfl⟩
        · exact Or.inl ⟨t, (hsupp t).mpr (Or.inr ht), rfl⟩
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rcases (hsupp t).mp ht with h1 | h2
          · exact Or.inl (Or.inl ⟨t, h1, rfl⟩)
          · exact Or.inr ⟨t, h2, rfl⟩
        · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    have hp_edges : ∀ e : Sym2 V, e ∈ p.edges ↔
        (∃ e₁ ∈ p₁.edges, e₁ ≠ s(x₁, y₁) ∧ e₁.map Subtype.val = e) ∨
        (∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e) := fun e ↦ by
      simp only [p, Walk.edges_append, List.mem_append, hg1e, hg2e, hm_edges, hq₂e, List.mem_map]
      constructor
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
    have hx_mem_p1 : x₁ ∈ p₁.support := p₁.fst_mem_support_of_mem_edges hxy_mem
    have hy_mem_p1 : y₁ ∈ p₁.support := p₁.snd_mem_support_of_mem_edges hxy_mem
    have hx_mem_p2 : x₂ ∈ p₂.support := p₂.start_mem_support
    have hy_mem_p2 : y₂ ∈ p₂.support := p₂.end_mem_support
    have hx_mem_p : x ∈ p.support := (hp_supp x).mpr (Or.inl ⟨x₁, hx_mem_p1, rfl⟩)
    have hy_mem_p : y ∈ p.support := (hp_supp y).mpr (Or.inl ⟨y₁, hy_mem_p1, rfl⟩)
    have hpre1 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) =
        {z : V₁ | z ∈ p₁.support} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
      constructor
      · rintro (⟨t', ht', hEq⟩ | ⟨b', -, hEq⟩)
        · exact (show t = t' from Subtype.ext hEq.symm) ▸ ht'
        · rcases hinter t.1 t.2 (hEq ▸ b'.2) with h1 | h2
          · exact (show t = x₁ from Subtype.ext h1) ▸ hx_mem_p1
          · exact (show t = y₁ from Subtype.ext h2) ▸ hy_mem_p1
      · intro ht; exact Or.inl ⟨t, ht, rfl⟩
    have hpre2 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) =
        {z : V₂ | z ∈ p₂.support} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
      constructor
      · rintro (⟨a', -, hEq⟩ | ⟨t', ht', hEq⟩)
        · rcases hinter t.1 (hEq ▸ a'.2) t.2 with h1 | h2
          · exact (show t = x₂ from Subtype.ext h1) ▸ hx_mem_p2
          · exact (show t = y₂ from Subtype.ext h2) ▸ hy_mem_p2
        · exact (show t = t' from Subtype.ext hEq.symm) ▸ ht'
      · intro ht; exact Or.inr ⟨t, ht, rfl⟩
    have hclosed1 : ∀ z ∈ V₁, z ∉ ({t : V | t ∈ p.support} : Set V) →
        ∀ w : V, G.Adj z w → w ∈ V₁ := fun z hzV1 hzp w hzw ↦
      hcut1 z hzV1 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
    have hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
        ∀ w : V, G.Adj z w → w ∈ V₂ := fun z hzV2 hzp w hzw ↦
      hcut2 z hzV2 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
    have hncard_1 : ∀ (w : V) (hw1 : w ∈ V₁),
        (attachOf G {z | z ∈ p.support} w).ncard =
          (attachOf (addEdge (G.induce V₁) x₁ y₁) {z | z ∈ p₁.support} ⟨w, hw1⟩).ncard := by
      intro w hw1
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw1⟩ : V₁)) hclosed1, hpre1,
        ← attachOf_addEdge_eq hx_mem_p1 hy_mem_p1]
    have hncard_2 : ∀ (w : V) (hw2 : w ∈ V₂),
        (attachOf G {z | z ∈ p.support} w).ncard =
          (attachOf (addEdge (G.induce V₂) x₂ y₂) {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard := by
      intro w hw2
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw2⟩ : V₂)) hclosed2, hpre2,
        ← attachOf_addEdge_eq hx_mem_p2 hy_mem_p2]
    refine ⟨p, ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩, hp_supp, hp_edges⟩
    · rcases hcov w with hw1 | hw2
      · rw [hncard_1 w hw1]
        exact hp₁.attach_le_three ⟨w, hw1⟩ fun hm ↦
          hw ((hp_supp w).mpr (Or.inl ⟨⟨w, hw1⟩, hm, rfl⟩))
      · rw [hncard_2 w hw2]
        exact hp₂.attach_le_three ⟨w, hw2⟩ fun hm ↦
          hw ((hp_supp w).mpr (Or.inr ⟨⟨w, hw2⟩, hm, rfl⟩))
    · rcases hcov c with hc1 | hc2
      · rw [hncard_1 c hc1]
        exact hp₁.attach_le_two_of_mem_cycle ⟨c, hc1⟩ (hC1_sub ⟨c, hc1⟩ hcC)
          fun hm ↦ hc ((hp_supp c).mpr (Or.inl ⟨⟨c, hc1⟩, hm, rfl⟩))
      · rw [hncard_2 c hc2]
        exact hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC)
          fun hm ↦ hc ((hp_supp c).mpr (Or.inr ⟨⟨c, hc2⟩, hm, rfl⟩))
  rcases path_split_at_edge hp₁.isPath hxy_mem with
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, hedges, hne1, hne2⟩ |
      ⟨r1, r2, hr1, hr2, hsupp, hdisj, hedges, hne1, hne2⟩
  · exact hbuild x₁ y₁ (Or.inl ⟨rfl, rfl⟩) r1 r2 hr1 hr2 hsupp hdisj hedges hne1 hne2
  · exact hbuild y₁ x₁ (Or.inr ⟨rfl, rfl⟩) r1 r2 hr1 hr2 hsupp hdisj hedges hne1 hne2

/-- **Two-cut lift without virtual edge** (covers Subcase 1.2 when `s(x, y) ∉ p₂.edges`):
if `p₂` is a `C₂`-Tutte `x`--`u` path in `G₂' = addEdge (G.induce V₂) x y` avoiding `s(x, y)`,
then `p₂` lifts directly to a `C`-Tutte `x`--`u` path in `G`. -/
theorem isTuttePath_of_avoiding_virtual_edge [Finite V] {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y : V} (hxy : x ≠ y) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₂ : List V₂} (hyC2 : (⟨y, hy2⟩ : V₂) ∈ C₂) (hC2_sub : ∀ z : V₂, z.1 ∈ C → z ∈ C₂)
    {u : V₂}
    {p₂ : (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩).Walk ⟨x, hx2⟩ u}
    (hp₂ : IsTuttePath (addEdge (G.induce V₂) ⟨x, hx2⟩ ⟨y, hy2⟩) C₂ p₂)
    (hxy_not₂ : s((⟨x, hx2⟩ : V₂), ⟨y, hy2⟩) ∉ p₂.edges) :
    ∃ p : G.Walk x u.1,
      IsTuttePath G C p ∧
      (∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.1 = z) ∧
      (∀ e : Sym2 V, e ∈ p.edges ↔ ∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e) := by
  let x₂ : V₂ := ⟨x, hx2⟩
  let y₂ : V₂ := ⟨y, hy2⟩
  let G₂ : SimpleGraph V₂ := addEdge (G.induce V₂) x₂ y₂
  obtain ⟨p, hps, hpe⟩ := exists_walk_of_addEdge_induce_notMem p₂ hxy_not₂
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, hps]; exact hp₂.isPath.support_nodup.map Subtype.val_injective
  have hp_supp : ∀ z : V, z ∈ p.support ↔ ∃ b ∈ p₂.support, b.1 = z := fun z ↦ by
    rw [hps, List.mem_map]
  have hp_edges : ∀ e : Sym2 V, e ∈ p.edges ↔ ∃ e₂ ∈ p₂.edges, e₂.map Subtype.val = e := fun e ↦ by
    rw [hpe, List.mem_map]
  have hx_mem_p2 : x₂ ∈ p₂.support := p₂.start_mem_support
  have hx_mem_p : x ∈ p.support := p.start_mem_support
  have hp_sub2 : ∀ z ∈ p.support, z ∈ V₂ := fun z hz ↦ by
    obtain ⟨b, -, rfl⟩ := (hp_supp z).mp hz; exact b.2
  have hpre2 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) =
      {z : V₂ | z ∈ p₂.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hp_supp]
    exact ⟨fun ⟨b, hb, hEq⟩ ↦ (show t = b from Subtype.ext hEq.symm) ▸ hb, fun ht ↦ ⟨t, ht, rfl⟩⟩
  by_cases hy_mem : y ∈ p.support
  · have hy_mem_p2 : y₂ ∈ p₂.support := by
      obtain ⟨b, hb, hby⟩ := (hp_supp y).mp hy_mem
      exact (show y₂ = b from Subtype.ext hby.symm) ▸ hb
    have hclosed1 : ∀ z ∈ V₁, z ∉ ({t : V | t ∈ p.support} : Set V) →
        ∀ w : V, G.Adj z w → w ∈ V₁ := fun z hz1 hzp w hzw ↦
      hcut1 z hz1 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem)) w hzw
    have hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
        ∀ w : V, G.Adj z w → w ∈ V₂ := fun z hz2 hzp w hzw ↦
      hcut2 z hz2 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem)) w hzw
    have hV1_le2 : ∀ w ∈ V₁, w ∉ p.support → (attachOf G {z | z ∈ p.support} w).ncard ≤ 2 := by
      intro w hw1 _
      have hsub : attachOf G {z | z ∈ p.support} w ⊆ ({x, y} : Set V) := by
        rintro z ⟨hzp, t, ht, hzt⟩
        have htV1 : t ∈ V₁ :=
          compOf_subset_of_closed hw1 (fun u hu huS v _ huv ↦ hclosed1 u hu huS v huv) ht
        have hzV1 : z ∈ V₁ := hclosed1 t htV1 (notMem_of_mem_compOf ht).2 z hzt.symm
        exact hinter z hzV1 (hp_sub2 z hzp)
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_pair_le_two x y)
    have hncard2 : ∀ (w : V) (hw2 : w ∈ V₂),
        (attachOf G {z | z ∈ p.support} w).ncard =
          (attachOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard := fun w hw2 ↦ by
      rw [ncard_attachOf_eq_induce (w := (⟨w, hw2⟩ : V₂)) hclosed2, hpre2,
        ← attachOf_addEdge_eq hx_mem_p2 hy_mem_p2]
    refine ⟨p, ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩, hp_supp, hp_edges⟩
    · rcases hcov w with hw1 | hw2
      · exact (hV1_le2 w hw1 hw).trans (by omega)
      · rw [hncard2 w hw2]
        exact hp₂.attach_le_three ⟨w, hw2⟩ fun hm ↦ hw ((hp_supp w).mpr ⟨⟨w, hw2⟩, hm, rfl⟩)
    · rcases hcov c with hc1 | hc2
      · exact hV1_le2 c hc1 hc
      · rw [hncard2 c hc2]
        exact hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC)
          fun hm ↦ hc ((hp_supp c).mpr ⟨⟨c, hc2⟩, hm, rfl⟩)
  · have hy_not2 : y₂ ∉ p₂.support := fun hm ↦ hy_mem ((hp_supp y).mpr ⟨y₂, hm, rfl⟩)
    have hy_not2' : y₂ ∉ ({z : V₂ | z ∈ p₂.support} : Set V₂) := hy_not2
    have hx_att_y : x₂ ∈ attachOf G₂ {z | z ∈ p₂.support} y₂ :=
      ⟨hx_mem_p2, y₂, self_mem_compOf hy_not2',
        addEdge_adj_self_pair (fun hEq ↦ hxy (congrArg Subtype.val hEq))⟩
    have hy_le2 : (attachOf G₂ {z | z ∈ p₂.support} y₂).ncard ≤ 2 :=
      hp₂.attach_le_two_of_mem_cycle y₂ hyC2 hy_not2
    have hbound : ∀ w : V, w ∉ p.support →
        (y ∈ compOf G {z | z ∈ p.support} w →
          attachOf G {z | z ∈ p.support} w ⊆
            Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} y₂) ∧
        (y ∉ compOf G {z | z ∈ p.support} w →
          (w ∈ V₁ → attachOf G {z | z ∈ p.support} w ⊆ ({x} : Set V)) ∧
          (∀ hw2 : w ∈ V₂, attachOf G {z | z ∈ p.support} w ⊆
            Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩)) := by
      intro w hw
      refine ⟨fun hy_comp ↦ ?_, fun hy_ncomp ↦ ⟨fun hw1 ↦ ?_, fun hw2 ↦ ?_⟩⟩
      · rw [← attachOf_eq_of_mem_compOf hy_comp]
        rintro z ⟨hzp, t, ht, hzt⟩
        by_cases hzx : z = x
        · exact ⟨x₂, hx_att_y, hzx.symm⟩
        · have htV2 : t ∈ V₂ := by
            rcases hcov t with ht1 | ht2
            · by_cases hty : t = y
              · exact hty ▸ hy2
              · have htx : t ≠ x := fun h ↦ (notMem_of_mem_compOf ht).2 (h ▸ hx_mem_p)
                have hz1 : z ∈ V₁ := hcut1 t ht1 htx hty z hzt.symm
                rcases hinter z hz1 (hp_sub2 z hzp) with rfl | rfl
                · exact (hzx rfl).elim
                · exact (hy_mem hzp).elim
            · exact ht2
          have ht_comp2 : (⟨t, htV2⟩ : V₂) ∈ compOf G₂ {z | z ∈ p₂.support} y₂ := by
            obtain ⟨q, hq⟩ := ht
            have haux : ∀ {a b : V} (r0 : G.Walk a b), b = y →
                (∀ s ∈ r0.support, s ∉ p.support) →
                ∀ ha : a ∈ V₂, (⟨a, ha⟩ : V₂) ∈ compOf G₂ {z | z ∈ p₂.support} y₂ := by
              intro a b r0
              induction r0 with
              | nil =>
                intro hby _ ha1
                exact (show y₂ = (⟨_, ha1⟩ : V₂) from Subtype.ext hby.symm) ▸
                  self_mem_compOf hy_not2'
              | @cons a1 a2 _ h12 r' ih =>
                intro hby hr0 ha1
                by_cases ha1y : a1 = y
                · exact (show y₂ = (⟨a1, ha1⟩ : V₂) from Subtype.ext ha1y.symm) ▸
                    self_mem_compOf hy_not2'
                · have ha1x : a1 ≠ x := fun h ↦ hr0 a1 (by simp) (h ▸ hx_mem_p)
                  have ha2V2 : a2 ∈ V₂ := hcut2 a1 ha1 ha1x ha1y a2 h12
                  have ha1_not2 : (⟨a1, ha1⟩ : V₂) ∉ ({s : V₂ | s ∈ p₂.support} : Set V₂) :=
                    fun hm ↦ hr0 a1 (by simp) ((hp_supp a1).mpr ⟨⟨a1, ha1⟩, hm, rfl⟩)
                  have hrec := ih hby (fun s hs ↦ hr0 s (List.mem_cons_of_mem a1 hs)) ha2V2
                  exact mem_compOf_of_adj hrec
                    (le_addEdge (G.induce V₂) x₂ y₂ (show (G.induce V₂).Adj ⟨a2, ha2V2⟩ ⟨a1, ha1⟩
                      from h12.symm))
                    ha1_not2
            exact haux q.reverse rfl
              (fun s hs ↦ hq s (by simpa [Walk.support_reverse] using hs)) htV2
          have hz_p2 : (⟨z, hp_sub2 z hzp⟩ : V₂) ∈ p₂.support := by
            obtain ⟨b, hb, hbz⟩ := (hp_supp z).mp hzp
            exact (show (⟨z, hp_sub2 z hzp⟩ : V₂) = b from Subtype.ext hbz.symm) ▸ hb
          exact ⟨⟨z, hp_sub2 z hzp⟩,
            ⟨hz_p2, ⟨t, htV2⟩, ht_comp2,
              le_addEdge (G.induce V₂) x₂ y₂ (show (G.induce V₂).Adj ⟨z, hp_sub2 z hzp⟩ ⟨t, htV2⟩
                from hzt)⟩, rfl⟩
      · have hsub1 : compOf G (insert y {z | z ∈ p.support}) w ⊆ V₁ :=
          compOf_subset_of_closed hw1 fun u hu huS v _ huv ↦
            hcut1 u hu (fun h ↦ huS (Or.inr (h ▸ hx_mem_p)))
              (fun h ↦ huS (Or.inl h)) v huv
        have hcomp_eq : compOf G {z | z ∈ p.support} w =
            compOf G (insert y {z | z ∈ p.support}) w := by
          ext b
          constructor
          · rintro ⟨q, hq⟩
            refine ⟨q, fun s hs ↦ ?_⟩
            rintro (hsy | hsp)
            · classical
              have hy_mem_q : y ∈ q.support := hsy ▸ hs
              exact hy_ncomp ⟨q.takeUntil y hy_mem_q, fun t ht ↦
                hq t (q.support_takeUntil_subset_support hy_mem_q ht)⟩
            · exact hq s hs hsp
          · rintro ⟨q, hq⟩; exact ⟨q, fun s hs hsp ↦ hq s hs (Or.inr hsp)⟩
        rintro z ⟨hzp, t, ht, hzt⟩
        have ht' : t ∈ compOf G (insert y {z | z ∈ p.support}) w := hcomp_eq ▸ ht
        have ht1 : t ∈ V₁ := hsub1 ht'
        have htx : t ≠ x := fun h ↦ (notMem_of_mem_compOf ht).2 (h ▸ hx_mem_p)
        have hty : t ≠ y := fun h ↦ hy_ncomp (h ▸ ht)
        have hz1 : z ∈ V₁ := hcut1 t ht1 htx hty z hzt.symm
        rcases hinter z hz1 (hp_sub2 z hzp) with rfl | rfl
        · exact Set.mem_singleton z
        · exact (hy_mem hzp).elim
      · have hsub2 : compOf G (insert y {z | z ∈ p.support}) w ⊆ V₂ :=
          compOf_subset_of_closed hw2 fun u hu huS v _ huv ↦
            hcut2 u hu (fun h ↦ huS (Or.inr (h ▸ hx_mem_p)))
              (fun h ↦ huS (Or.inl h)) v huv
        have hcomp_eq : compOf G {z | z ∈ p.support} w =
            compOf G (insert y {z | z ∈ p.support}) w := by
          ext b
          constructor
          · rintro ⟨q, hq⟩
            refine ⟨q, fun s hs ↦ ?_⟩
            rintro (hsy | hsp)
            · classical
              have hy_mem_q : y ∈ q.support := hsy ▸ hs
              exact hy_ncomp ⟨q.takeUntil y hy_mem_q, fun t ht ↦
                hq t (q.support_takeUntil_subset_support hy_mem_q ht)⟩
            · exact hq s hs hsp
          · rintro ⟨q, hq⟩; exact ⟨q, fun s hs hsp ↦ hq s hs (Or.inr hsp)⟩
        rintro z ⟨hzp, t, ht, hzt⟩
        have ht' : t ∈ compOf G (insert y {z | z ∈ p.support}) w := hcomp_eq ▸ ht
        obtain ⟨q, hq⟩ := ht'
        have hq2 : ∀ s ∈ q.support, s ∈ V₂ := fun s hs ↦ by
          classical
          exact hsub2 ⟨q.takeUntil s hs, fun r hr ↦ hq r (q.support_takeUntil_subset_support hs hr)⟩
        have htV2 : t ∈ V₂ := hq2 t q.end_mem_support
        have ht_comp2 : (⟨t, htV2⟩ : V₂) ∈ compOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩ := by
          refine ⟨(q.induce V₂ hq2).map (SimpleGraph.Hom.ofLE (le_addEdge _ _ _)), fun s hs ↦ ?_⟩
          rw [Walk.support_map, List.mem_map] at hs
          obtain ⟨r, hr, rfl⟩ := hs
          intro hrp2
          exact hq r.1 (val_mem_support_of_induce hr)
            (Or.inr ((hp_supp r.1).mpr ⟨r, hrp2, rfl⟩))
        have hz_p2 : (⟨z, hp_sub2 z hzp⟩ : V₂) ∈ p₂.support := by
          obtain ⟨b, hb, hbz⟩ := (hp_supp z).mp hzp
          exact (show (⟨z, hp_sub2 z hzp⟩ : V₂) = b from Subtype.ext hbz.symm) ▸ hb
        exact ⟨⟨z, hp_sub2 z hzp⟩,
          ⟨hz_p2, ⟨t, htV2⟩, ht_comp2,
            le_addEdge (G.induce V₂) x₂ y₂ (show (G.induce V₂).Adj ⟨z, hp_sub2 z hzp⟩ ⟨t, htV2⟩
              from hzt)⟩, rfl⟩
    refine ⟨p, ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩, hp_supp, hp_edges⟩
    · by_cases hyc : y ∈ compOf G {z | z ∈ p.support} w
      · calc (attachOf G {z | z ∈ p.support} w).ncard
            ≤ (Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} y₂).ncard :=
              Set.ncard_le_ncard ((hbound w hw).1 hyc) (Set.toFinite _)
          _ = (attachOf G₂ {z | z ∈ p₂.support} y₂).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
          _ ≤ 2 := hy_le2
          _ ≤ 3 := by omega
      · rcases hcov w with hw1 | hw2
        · calc (attachOf G {z | z ∈ p.support} w).ncard
              ≤ ({x} : Set V).ncard :=
                Set.ncard_le_ncard (((hbound w hw).2 hyc).1 hw1) (Set.toFinite _)
            _ = 1 := Set.ncard_singleton x
            _ ≤ 3 := by omega
        · calc (attachOf G {z | z ∈ p.support} w).ncard
              ≤ (Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard :=
                Set.ncard_le_ncard (((hbound w hw).2 hyc).2 hw2) (Set.toFinite _)
            _ = (attachOf G₂ {z | z ∈ p₂.support} ⟨w, hw2⟩).ncard :=
                Set.ncard_image_of_injective _ Subtype.val_injective
            _ ≤ 3 := hp₂.attach_le_three ⟨w, hw2⟩
                fun hm ↦ hw ((hp_supp w).mpr ⟨⟨w, hw2⟩, hm, rfl⟩)
    · by_cases hyc : y ∈ compOf G {z | z ∈ p.support} c
      · calc (attachOf G {z | z ∈ p.support} c).ncard
            ≤ (Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} y₂).ncard :=
              Set.ncard_le_ncard ((hbound c hc).1 hyc) (Set.toFinite _)
          _ = (attachOf G₂ {z | z ∈ p₂.support} y₂).ncard :=
              Set.ncard_image_of_injective _ Subtype.val_injective
          _ ≤ 2 := hy_le2
      · rcases hcov c with hc1 | hc2
        · calc (attachOf G {z | z ∈ p.support} c).ncard
              ≤ ({x} : Set V).ncard :=
                Set.ncard_le_ncard (((hbound c hc).2 hyc).1 hc1) (Set.toFinite _)
            _ = 1 := Set.ncard_singleton x
            _ ≤ 2 := by omega
        · calc (attachOf G {z | z ∈ p.support} c).ncard
              ≤ (Subtype.val '' attachOf G₂ {z | z ∈ p₂.support} ⟨c, hc2⟩).ncard :=
                Set.ncard_le_ncard (((hbound c hc).2 hyc).2 hc2) (Set.toFinite _)
            _ = (attachOf G₂ {z | z ∈ p₂.support} ⟨c, hc2⟩).ncard :=
                Set.ncard_image_of_injective _ Subtype.val_injective
            _ ≤ 2 := hp₂.attach_le_two_of_mem_cycle ⟨c, hc2⟩ (hC2_sub ⟨c, hc2⟩ hcC)
                fun hm ↦ hc ((hp_supp c).mpr ⟨⟨c, hc2⟩, hm, rfl⟩)

/-- **Two-cut subdivision gluing Tutte theorem** (covers Subcase 1.3):
given a `2`-cut decomposition `(V₁, V₂)` with `V₁ ∩ V₂ = {x, y}`, a subdivision graph `G₂''` on
`V₂'' = insert w₀ V₂` (`w₀ ∉ V₂`, adjacent ONLY to `x` and `y` in `G₂''`), a Tutte `v`--`x` path
`p₁''` in `G₁' = addEdge (G.induce V₁) x y` containing `s(x, y)` (hence ending with `y - x`), and
a Tutte `w₀`--`u` path `p₂''` in `G₂''` starting `w₀ - y` whose tail `p₂` passes through `x`,
gluing `p₁'' - x` with `p₂` at `y` yields a `C`-Tutte `v`--`u` path in `G` containing every edge
of `p₂''` not incident to `w₀`. -/
theorem isTuttePath_of_subdivide_glue {G : SimpleGraph V} {C : List V}
    {V₁ V₂ : Set V} {x y w₀ : V}
    (hx1 : x ∈ V₁) (hy1 : y ∈ V₁) (hx2 : x ∈ V₂) (hy2 : y ∈ V₂) (hw0 : w₀ ∉ V₂)
    (hcov : ∀ z : V, z ∈ V₁ ∨ z ∈ V₂)
    (hinter : ∀ z : V, z ∈ V₁ → z ∈ V₂ → z = x ∨ z = y)
    (hcut1 : ∀ z ∈ V₁, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₁)
    (hcut2 : ∀ z ∈ V₂, z ≠ x → z ≠ y → ∀ w : V, G.Adj z w → w ∈ V₂)
    {C₁ : List V₁} {C₂'' : List (insert w₀ V₂ : Set V)}
    (hC1_sub : ∀ z : V₁, z.1 ∈ C → z ∈ C₁)
    (hC2_sub : ∀ z : V₂, z.1 ∈ C → (⟨z.1, Or.inr z.2⟩ : (insert w₀ V₂ : Set V)) ∈ C₂'')
    {G₂'' : SimpleGraph (insert w₀ V₂ : Set V)}
    (hG₂''_adj : ∀ a b : (insert w₀ V₂ : Set V), G₂''.Adj a b ↔
      (a.1 ∈ V₂ ∧ b.1 ∈ V₂ ∧ G.Adj a.1 b.1) ∨
      (a.1 = w₀ ∧ (b.1 = x ∨ b.1 = y)) ∨
      (b.1 = w₀ ∧ (a.1 = x ∨ a.1 = y)))
    {v : V₁} {u : (insert w₀ V₂ : Set V)}
    {p₁'' : (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩).Walk v ⟨x, hx1⟩}
    (hp₁'' : IsTuttePath (addEdge (G.induce V₁) ⟨x, hx1⟩ ⟨y, hy1⟩) C₁ p₁'')
    (hxy_mem₁ : s((⟨x, hx1⟩ : V₁), ⟨y, hy1⟩) ∈ p₁''.edges)
    {p₂'' : G₂''.Walk ⟨w₀, Or.inl rfl⟩ u}
    (hp₂'' : IsTuttePath G₂'' C₂'' p₂'')
    (hfirst : ∃ (hstep : G₂''.Adj ⟨w₀, Or.inl rfl⟩ ⟨y, Or.inr hy2⟩)
      (q₂ : G₂''.Walk ⟨y, Or.inr hy2⟩ u), p₂'' = Walk.cons hstep q₂)
    (hx_mem₂ : (⟨x, Or.inr hx2⟩ : (insert w₀ V₂ : Set V)) ∈ p₂''.support) :
    ∃ p : G.Walk v.1 u.1,
      IsTuttePath G C p ∧
      (∀ e : Sym2 (insert w₀ V₂ : Set V), e ∈ p₂''.edges →
        (⟨w₀, Or.inl rfl⟩ : (insert w₀ V₂ : Set V)) ∉ e → e.map Subtype.val ∈ p.edges) := by
  let x₁ : V₁ := ⟨x, hx1⟩
  let y₁ : V₁ := ⟨y, hy1⟩
  let V₂'' : Set V := insert w₀ V₂
  let w₀' : V₂'' := ⟨w₀, Or.inl rfl⟩
  let x₂' : V₂'' := ⟨x, Or.inr hx2⟩
  let y₂' : V₂'' := ⟨y, Or.inr hy2⟩
  have hp₁_end : ∃ (r1 : (addEdge (G.induce V₁) x₁ y₁).Walk v y₁),
      r1.IsPath ∧ s(x₁, y₁) ∉ r1.edges ∧ x₁ ∉ r1.support ∧
      (∀ z : V₁, z ∈ p₁''.support ↔ z ∈ r1.support ∨ z = x₁) := by
    rcases path_split_at_edge hp₁''.isPath hxy_mem₁ with
        ⟨r1, r2, hr1, hr2, hsupp, hdisj, -, hne1, -⟩ |
        ⟨r1, r2, hr1, hr2, hsupp, hdisj, -, hne1, -⟩
    · exfalso
      exact hdisj x₁ r1.end_mem_support r2.end_mem_support
    · cases r2 with
      | nil =>
        refine ⟨r1, hr1, hne1, fun hm ↦ hdisj x₁ hm (by simp [x₁]),
          fun z ↦ by simpa [Walk.support_nil, x₁] using hsupp z⟩
      | cons _ r2' =>
        exfalso
        have hnd := hr2.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 r2'.end_mem_support
  obtain ⟨r1, hr1_path, hr1_not_xy, hx1_not_r1, hp1_supp_iff⟩ := hp₁_end
  obtain ⟨p₁, hp₁s, _⟩ := exists_walk_of_addEdge_induce_notMem r1 hr1_not_xy
  have hp₁_path : p₁.IsPath := by
    rw [Walk.isPath_def, hp₁s]; exact hr1_path.support_nodup.map Subtype.val_injective
  have hp₁_in1 : ∀ z ∈ p₁.support, z ∈ V₁ := fun z hz ↦ by
    rw [hp₁s, List.mem_map] at hz; obtain ⟨t, -, rfl⟩ := hz; exact t.2
  have hx_not_p1 : x ∉ p₁.support := fun hm ↦ by
    rw [hp₁s, List.mem_map] at hm; obtain ⟨t, ht, htx⟩ := hm
    exact hx1_not_r1 ((show x₁ = t from Subtype.ext htx.symm) ▸ ht)
  obtain ⟨hstep, q₂, hp₂_eq⟩ := hfirst
  have hnd2 := hp₂''.isPath.support_nodup
  rw [hp₂_eq, Walk.support_cons, List.nodup_cons] at hnd2
  obtain ⟨hw0_not_q2, hq2_nd⟩ := hnd2
  have hq2_in2 : ∀ t ∈ q₂.support, t.1 ∈ V₂ := fun t ht ↦ by
    rcases t.2 with hEq | ht2
    · exact (hw0_not_q2 ((show (⟨w₀, Or.inl rfl⟩ : V₂'') = t from Subtype.ext hEq.symm) ▸ ht)).elim
    · exact ht2
  have lift_q2 : ∀ {a b : V₂''} (r : G₂''.Walk a b), (∀ t ∈ r.support, t.1 ∈ V₂) →
      ∃ g : G.Walk a.1 b.1,
        g.support = r.support.map Subtype.val ∧
        g.edges = r.edges.map (Sym2.map Subtype.val) := by
    intro a b r hr
    induction r with
    | nil => exact ⟨Walk.nil, rfl, rfl⟩
    | @cons a1 a2 b0 h12 r' ih =>
      have ha1 : a1.1 ∈ V₂ := hr a1 (by simp)
      have ha2 : a2.1 ∈ V₂ := hr a2 (by simp)
      have hG12 : G.Adj a1.1 a2.1 := by
        rcases (hG₂''_adj a1 a2).mp h12 with ⟨-, -, hG⟩ | ⟨hEq, -⟩ | ⟨hEq, -⟩
        · exact hG
        · exact (hw0 (hEq ▸ ha1)).elim
        · exact (hw0 (hEq ▸ ha2)).elim
      obtain ⟨g', hg's, hg'e⟩ := ih (fun t ht ↦ hr t (List.mem_cons_of_mem a1 ht))
      exact ⟨Walk.cons hG12 g', by simp [hg's], by simp [hg'e]⟩
  obtain ⟨p₂, hp₂s, hp₂e⟩ := lift_q2 q₂ hq2_in2
  have hp₂_path : p₂.IsPath := by
    rw [Walk.isPath_def, hp₂s]; exact hq2_nd.map Subtype.val_injective
  have hp₂_in2 : ∀ z ∈ p₂.support, z ∈ V₂ := fun z hz ↦ by
    rw [hp₂s, List.mem_map] at hz; obtain ⟨t, ht, rfl⟩ := hz; exact hq2_in2 t ht
  have hx_mem_q2 : x₂' ∈ q₂.support := by
    rw [hp₂_eq, Walk.support_cons, List.mem_cons] at hx_mem₂
    exact hx_mem₂.resolve_left fun hEq ↦ by
      have hxw : x = w₀ := congrArg Subtype.val hEq
      exact hw0 (hxw ▸ hx2)
  let p : G.Walk v.1 u.1 := p₁.append p₂
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp₁_path.support_nodup, hp₂_path.support_nodup.tail, fun s hs t ht hst ↦ ?_⟩
    subst hst
    have hs2 : s ∈ p₂.support := List.mem_of_mem_tail ht
    rcases hinter s (hp₁_in1 s hs) (hp₂_in2 s hs2) with rfl | rfl
    · exact hx_not_p1 hs
    · cases hps2 : p₂.support with
      | nil => exact (Walk.support_ne_nil p₂ hps2).elim
      | cons h0 t0 =>
        have hh0 : h0 = s := by simpa [hps2] using Walk.head_support p₂
        have hndp2 := hp₂_path.support_nodup
        rw [hps2, List.nodup_cons] at hndp2
        rw [hps2, List.tail_cons] at ht
        exact hndp2.1 (hh0 ▸ ht)
  have hx_mem_p : x ∈ p.support :=
    (Walk.mem_support_append_iff p₁ p₂).mpr
      (Or.inr (by rw [hp₂s, List.mem_map]; exact ⟨x₂', hx_mem_q2, rfl⟩))
  have hy_mem_p : y ∈ p.support :=
    (Walk.mem_support_append_iff p₁ p₂).mpr (Or.inl p₁.end_mem_support)
  have hx_mem_p1'' : x₁ ∈ p₁''.support := p₁''.end_mem_support
  have hy_mem_p1'' : y₁ ∈ p₁''.support := p₁''.snd_mem_support_of_mem_edges hxy_mem₁
  have hpre1_iff : ∀ t : V₁, t.1 ∈ p.support ↔ t ∈ p₁''.support := fun t ↦ by
    rw [show p = p₁.append p₂ from rfl, Walk.mem_support_append_iff, hp1_supp_iff,
      hp₁s, hp₂s, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨a, ha, hEq⟩ | ⟨b, hb, hEq⟩)
      · exact Or.inl ((show t = a from Subtype.ext hEq.symm) ▸ ha)
      · rcases hinter t.1 t.2 (hEq ▸ hq2_in2 b hb) with h1 | h2
        · exact Or.inr (Subtype.ext h1)
        · exact Or.inl ((show t = y₁ from Subtype.ext h2) ▸ r1.end_mem_support)
    · rintro (ht1 | rfl)
      · exact Or.inl ⟨t, ht1, rfl⟩
      · exact Or.inr ⟨x₂', hx_mem_q2, rfl⟩
  have hpre1 : Subtype.val ⁻¹' ({z : V | z ∈ p.support} : Set V) =
      {z : V₁ | z ∈ p₁''.support} := Set.ext hpre1_iff
  have hclosed1 : ∀ z ∈ V₁, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w : V, G.Adj z w → w ∈ V₁ := fun z hz1 hzp w hzw ↦
    hcut1 z hz1 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
  have hclosed2 : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w : V, G.Adj z w → w ∈ V₂ := fun z hz2 hzp w hzw ↦
    hcut2 z hz2 (fun h ↦ hzp (h ▸ hx_mem_p)) (fun h ↦ hzp (h ▸ hy_mem_p)) w hzw
  have hclosed2' : ∀ z ∈ V₂, z ∉ ({t : V | t ∈ p.support} : Set V) →
      ∀ w : V, w ∉ ({t : V | t ∈ p.support} : Set V) → G.Adj z w → w ∈ V₂ :=
    fun z hz2 hzp w _ hzw ↦ hclosed2 z hz2 hzp w hzw
  have hncard1 : ∀ (w : V) (hw1 : w ∈ V₁),
      (attachOf G {z | z ∈ p.support} w).ncard =
        (attachOf (addEdge (G.induce V₁) x₁ y₁) {z | z ∈ p₁''.support} ⟨w, hw1⟩).ncard := by
    intro w hw1
    rw [ncard_attachOf_eq_induce (w := (⟨w, hw1⟩ : V₁)) hclosed1, hpre1,
      ← attachOf_addEdge_eq hx_mem_p1'' hy_mem_p1'']
  have hw0_mem_p2'' : w₀' ∈ p₂''.support := p₂''.start_mem_support
  have hpre2_iff : ∀ t : V₂'', t.1 ∈ V₂ → (t.1 ∈ p.support ↔ t ∈ p₂''.support) := by
    intro t ht2
    rw [show p = p₁.append p₂ from rfl, Walk.mem_support_append_iff, hp₁s, hp₂s,
      List.mem_map, List.mem_map, hp₂_eq, Walk.support_cons, List.mem_cons]
    constructor
    · rintro (⟨a, ha, hEq⟩ | ⟨b, hb, hEq⟩)
      · rcases hinter t.1 (hEq ▸ a.2) ht2 with h1 | h2
        · exact Or.inr ((show t = x₂' from Subtype.ext h1) ▸ hx_mem_q2)
        · exact Or.inr ((show t = y₂' from Subtype.ext h2) ▸ q₂.start_mem_support)
      · exact Or.inr ((show t = b from Subtype.ext hEq.symm) ▸ hb)
    · rintro (hEq | htq)
      · have htw : t.1 = w₀ := congrArg Subtype.val hEq
        exact (hw0 (htw ▸ ht2)).elim
      · exact Or.inr ⟨t, htq, rfl⟩
  have hcomp2_eq : ∀ (w : V) (hw2 : w ∈ V₂),
      Subtype.val '' compOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ =
        compOf G {z | z ∈ p.support} w := by
    intro w hw2
    ext z
    constructor
    · rintro ⟨t, ⟨r, hr⟩, rfl⟩
      have hr2 : ∀ s ∈ r.support, s.1 ∈ V₂ := fun s hs ↦ by
        rcases s.2 with hEq | hs2
        · exact (hr s hs ((show s = w₀' from Subtype.ext hEq) ▸ hw0_mem_p2'')).elim
        · exact hs2
      obtain ⟨g, hgs, -⟩ := lift_q2 r hr2
      refine ⟨g, fun s hs ↦ ?_⟩
      rw [hgs, List.mem_map] at hs
      obtain ⟨a, ha, rfl⟩ := hs
      exact mt (hpre2_iff a (hr2 a ha)).mp (hr a ha)
    · intro hz
      have hzV2 : z ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' hz
      obtain ⟨g, hg⟩ := hz
      have hg2 : ∀ s ∈ g.support, s ∈ V₂ := fun s hs ↦ by
        classical
        exact compOf_subset_of_closed hw2 hclosed2'
          ⟨g.takeUntil s hs, fun r hr ↦ hg r (g.support_takeUntil_subset_support hs hr)⟩
      have lift_to_G2'' : ∀ {a b : V} (r : G.Walk a b) (hr : ∀ s ∈ r.support, s ∈ V₂),
          ∃ r' : G₂''.Walk ⟨a, Or.inr (hr a r.start_mem_support)⟩
            ⟨b, Or.inr (hr b r.end_mem_support)⟩,
            r'.support.map Subtype.val = r.support := by
        intro a b r hr
        induction r with
        | nil => exact ⟨Walk.nil, rfl⟩
        | @cons a1 a2 b0 h12 r' ih =>
          have ha1 : a1 ∈ V₂ := hr a1 (by simp)
          have ha2 : a2 ∈ V₂ := hr a2 (by simp)
          have h12' : G₂''.Adj ⟨a1, Or.inr ha1⟩ ⟨a2, Or.inr ha2⟩ :=
            (hG₂''_adj _ _).mpr (Or.inl ⟨ha1, ha2, h12⟩)
          obtain ⟨q', hq'⟩ := ih (fun s hs ↦ hr s (List.mem_cons_of_mem a1 hs))
          exact ⟨Walk.cons h12' q', by simp [hq']⟩
      obtain ⟨r', hr's⟩ := lift_to_G2'' g hg2
      refine ⟨⟨z, Or.inr hzV2⟩, ⟨r', fun s hs hsp2 ↦ ?_⟩, rfl⟩
      have hs_mem : s.1 ∈ g.support := by rw [← hr's, List.mem_map]; exact ⟨s, hs, rfl⟩
      exact hg s.1 hs_mem ((hpre2_iff s (hg2 s.1 hs_mem)).mpr hsp2)
  have hattach2_eq : ∀ (w : V) (hw2 : w ∈ V₂),
      Subtype.val '' attachOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ =
        attachOf G {z | z ∈ p.support} w := by
    intro w hw2
    ext z
    constructor
    · rintro ⟨a, ⟨hap2, t, ht, hat⟩, rfl⟩
      have ht_mem : t.1 ∈ compOf G {z | z ∈ p.support} w := by
        rw [← hcomp2_eq w hw2]; exact ⟨t, ht, rfl⟩
      have ht_notp : t.1 ∉ p.support := (notMem_of_mem_compOf ht_mem).2
      have ht2 : t.1 ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' ht_mem
      have hG_at : G.Adj a.1 t.1 ∧ a.1 ∈ V₂ := by
        rcases (hG₂''_adj a t).mp hat with ⟨ha2, -, hG⟩ | ⟨-, htx | hty⟩ | ⟨htw, -⟩
        · exact ⟨hG, ha2⟩
        · exact (ht_notp (htx ▸ hx_mem_p)).elim
        · exact (ht_notp (hty ▸ hy_mem_p)).elim
        · exact (hw0 (htw ▸ ht2)).elim
      exact ⟨(hpre2_iff a hG_at.2).mpr hap2, t.1, ht_mem, hG_at.1⟩
    · rintro ⟨hzp, t, ht, hzt⟩
      have ht2 : t ∈ V₂ := compOf_subset_of_closed hw2 hclosed2' ht
      have hz2 : z ∈ V₂ := hclosed2 t ht2 (notMem_of_mem_compOf ht).2 z hzt.symm
      have ht_comp2 : (⟨t, Or.inr ht2⟩ : V₂'') ∈
          compOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ := by
        have hmem : t ∈ Subtype.val '' compOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩ := by
          rw [hcomp2_eq w hw2]; exact ht
        obtain ⟨u0, hu0, hu0t⟩ := hmem
        exact (show (⟨t, Or.inr ht2⟩ : V₂'') = u0 from Subtype.ext hu0t.symm) ▸ hu0
      exact ⟨⟨z, Or.inr hz2⟩,
        ⟨(hpre2_iff ⟨z, Or.inr hz2⟩ hz2).mp hzp, ⟨t, Or.inr ht2⟩, ht_comp2,
          (hG₂''_adj _ _).mpr (Or.inl ⟨hz2, ht2, hzt⟩)⟩, rfl⟩
  have hncard2 : ∀ (w : V) (hw2 : w ∈ V₂),
      (attachOf G {z | z ∈ p.support} w).ncard =
        (attachOf G₂'' {z | z ∈ p₂''.support} ⟨w, Or.inr hw2⟩).ncard := fun w hw2 ↦ by
    rw [← hattach2_eq w hw2, Set.ncard_image_of_injective _ Subtype.val_injective]
  refine ⟨p, ⟨hp_path, fun w hw ↦ ?_, fun c hcC hc ↦ ?_⟩, fun e he hnotw ↦ ?_⟩
  · rcases hcov w with hw1 | hw2
    · rw [hncard1 w hw1]
      exact hp₁''.attach_le_three ⟨w, hw1⟩ fun hm ↦
        hw ((hpre1_iff ⟨w, hw1⟩).mpr hm)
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
  · rw [hp₂_eq, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq2
    · exact (hnotw (Sym2.mem_mk_left w₀' y₂')).elim
    · rw [Walk.edges_append, List.mem_append]
      exact Or.inr (by rw [hp₂e, List.mem_map]; exact ⟨e, heq2, rfl⟩)

end TwoCutSurgeries

end PaperLib.PlanarHamiltonian
