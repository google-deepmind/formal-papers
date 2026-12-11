/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Replacements
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic.Choose

/-!
# Scheduled diagrams and completion of the induction

Schedule the changes of diagram so that every requested source receives a path.
The stage construction uses the repair hypothesis at the current cardinal and
the induction hypotheses at smaller cardinals to obtain a halfway linkage.

## Main results

* `halfway_all`

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  For the undirected conclusion see `PaperLib.SimpleGraph.infiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web.CardinalInduction

namespace Diagram
open Set Relation
variable {D : Diagram V} {W : Warp G} {u : V} {v : Option V}

/-- Remove edges leaving the chosen vertex and add the marked edges of the paths. -/
private def replace (D : Diagram V) (W : Warp G) (u : V) :=
  D.splice (D.vertices ∪ W.vertices) (fun x _ => x ≠ u) W.edge (fun _ _ => False)

/-- New edges can leave the diagram only at the start and enter only at the given end. -/
structure Ports (D : Diagram V) (W : Warp G) (u : V) (v : Option V) : Prop where
  old : u ∈ D.vertices
  start : u ∈ Set.range W.start
  head : ∀ x, v = some x → D.edge u x ∧ ¬D.real u x
  discarded : ∀ x, D.edge u x → v = some x
  outAt : ∀ {x y}, W.edge x y → x ∈ D.vertices → x = u
  inAt : ∀ {x y}, W.edge x y → y ∈ D.vertices → v = some y

namespace Ports
variable (p : Ports D W u v) (w : D.IsWarp)

private lemma edge_cases {x y} (e : (D.replace W u).edge x y) : (D.edge x y ∧ x ≠ u) ∨ W.edge x y :=
  e.imp_right (fun h => h.resolve_right id)

include p w in
private lemma replace_isWarp : (D.replace W u).IsWarp := by
  let E := D.replace W u
  have split {x y} (e : E.edge x y) := edge_cases e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y e
    rcases split e with ⟨f, _⟩ | f
    · exact ⟨Or.inl (w.incident f).left, Or.inl (w.incident f).right⟩
    · have ⟨i, m, n⟩ := W.sharePath_of_edge f
      exact ⟨Or.inr ⟨i, m⟩, Or.inr ⟨i, n⟩⟩
  · intro x y z e f
    rcases split e with ⟨e, n⟩ | e <;> rcases split f with ⟨f, m⟩ | f
    · exact w.next e f
    · exact (n (p.outAt f (w.incident e).left)).elim
    · exact (m (p.outAt e (w.incident f).left)).elim
    · exact Warp.edge_right_unique e f
  · intro x y z e f
    rcases split e with ⟨e, n⟩ | e <;> rcases split f with ⟨f, m⟩ | f
    · exact w.prev e f
    · exact (n (w.prev e (p.head _ (p.inAt f (w.incident e).right)).left)).elim
    · exact (m (w.prev f (p.head _ (p.inAt e (w.incident f).right)).left)).elim
    · exact Warp.edge_left_unique e f
  · have outside (root : Acc E.edge u) (x) (off : x ∉ D.vertices) : Acc E.edge x := by
      induction x using W.toDiagram_isWarp.wellFounded.induction with
      | h x ih =>
        refine Acc.intro x (fun y h => ?_)
        rcases split h with ⟨e, _⟩ | e
        · exact (off (w.incident e).right).elim
        · by_cases hy : y ∈ D.vertices
          · exact (p.outAt e hy).symm ▸ root
          · exact ih y e hy
    have old (x) (mem : x ∈ D.vertices) : Acc E.edge x := by
      induction x using w.wellFounded.induction with
      | h x ih =>
        refine Acc.intro x (fun y h => ?_)
        rcases split h with ⟨e, _⟩ | e
        · exact ih y e (w.incident e).left
        · have root := ih u (p.head _ (p.inAt e mem)).left p.old
          by_cases hy : y ∈ D.vertices
          · exact (p.outAt e hy).symm ▸ root
          · exact outside root y hy
    exact
      ⟨fun x => by
        by_cases h : x ∈ D.vertices
        · exact old x h
        exact outside (old u p.old) x h⟩

include p in
private lemma replace_extension (roots : ∀ k, W.start k = u ∨ W.start k ∈ A)
    (served : u ∈ ((D.replace W u).realPart G.Adj).componentsMeeting B) :
    Extension G.Adj A B D (D.replace W u) := by
  refine
    ⟨Set.subset_union_left, ?_, ?_,
      splice_preservesAccess W (fun _ _ ⟨_, h⟩ => SimpleGraph.Walk.adj_of_infix_support h)
        ?_⟩
  · rintro x y ⟨e, t, a⟩
    apply
      (realPart_splice_edge_iff
          (fun _ _ ⟨_, h⟩ => SimpleGraph.Walk.adj_of_infix_support h)).mpr
    apply Or.inl
    exact ⟨⟨e, t, a⟩, fun eq => (p.head _ (p.discarded _ (eq ▸ e))).right (eq ▸ t)⟩
  · intro x old
    by_cases eq : x = u
    · exact Or.inr (Or.inr (eq.symm ▸ served))
    by_cases has : ∃ y, D.edge x y
    · have ⟨y, e⟩ := has
      exact
        Or.inr
          (Or.inl
            ⟨y, e, Or.inl ⟨e, eq⟩, fun tag => Or.inl ⟨e, eq, tag⟩, fun tag =>
              tag.elim (fun m => m.right.right) (fun f => (eq (p.outAt f old)).elim)⟩)
    · exact
        Or.inl
          ⟨⟨old, fun y e => has ⟨y, e⟩⟩, Or.inl old, fun y e =>
            (edge_cases e).elim (fun k => has ⟨y, k.left⟩) (fun f => eq (p.outAt f old))⟩
  · intro k n bound old
    rcases roots k with eq | inA
    · right
      exact
        (congrArg (D.edge · ((W.walk k).getVert (n + 1))) eq).mpr
          (p.head _ (p.inAt (Warp.edge_iff_getVert.mpr ⟨k, n, bound, rfl, rfl⟩) old)).left
    · exact Or.inl inA
end Ports
end Diagram

namespace Diagram.Ports
open Set Relation
variable {D : Diagram V} {W : Warp G} {u : V} {v : Option V} (p : Ports D W u v)

include p in
private lemma replace_rays {strong : VertexRelation V} (w : D.IsWarp)
    (old :
      ∀ r : ℕ ↪ V,
        (∀ n, D.edge (r n) (r (n + 1))) →
          ∀ n, ∃ k ≥ n, strong (r k) (r (k + 1)) ∧ ¬D.real (r k) (r (k + 1))) :
    ∀ r : ℕ ↪ V,
      (∀ n, (D.replace W u).edge (r n) (r (n + 1))) →
        ∀ n, ∃ k ≥ n, strong (r k) (r (k + 1)) ∧ ¬(D.replace W u).real (r k) (r (k + 1)) := by
  intro r chain n
  have away : ∃ b ≥ n, ∀ k ≥ b, r k ≠ u := by
    by_cases h : ∃ i, r i = u
    · have ⟨i, eq⟩ := h
      exact
        ⟨max n (i + 1), le_max_left .., fun k le hit =>
          by
          have := r.injective (hit.trans eq.symm)
          omega⟩
    · exact ⟨n, le_rfl, fun k _ e => h ⟨k, e⟩⟩
  have ⟨b, bn, off⟩ := away
  have enter : ∃ i ≥ b, r i ∈ D.vertices := by
    by_contra! h
    exact
      W.no_infinite_edge_chain (fun k => r (b + k))
        (fun k =>
          (edge_cases (chain (b + k))).resolve_left
            (fun e => h _ (by omega) (w.incident e.left).left))
  have ⟨i, bi, hi⟩ := enter
  have stay k : r (i + k) ∈ D.vertices := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      exact
        (w.incident
            ((edge_cases (chain (i + k))).resolve_right
                (fun e => off _ (by omega) (p.outAt e ih))).left).right
  let t : ℕ ↪ V := ⟨fun k => r (i + k), fun a b e => Nat.add_left_cancel (r.injective e)⟩
  have step k :=
    ((edge_cases (chain _)).resolve_right
        (fun e => off _ (by omega) (p.outAt e (stay k)))).left
  have ⟨k, _, s, un⟩ := old t step 0
  exact
    ⟨i + k, by omega, s, fun tag =>
      tag.elim (fun e => un e.right.right) (fun e => off _ (by omega) (p.outAt e (stay k)))⟩

include p in
private lemma sources_subset_replace : D.sources ⊆ (D.replace W u).sources := by
  rintro x ⟨m, no⟩
  exact
    ⟨Or.inl m, fun y e =>
      (edge_cases e).elim (fun f => no y f.left) (fun f => no u (p.head _ (p.inAt f m)).left)⟩

include p in
private lemma replace_terminals {T S : Set V} (w : D.IsWarp) (old : D.terminals ⊆ S ∪ T)
    (finish : ∀ k, W.finish k ∈ T ∨ v = some (W.finish k)) (distinct : v ≠ some u) :
    (D.replace W u).terminals ⊆ S ∪ T := by
  rintro x ⟨mem, no⟩
  have endW (m : x ∈ W.vertices) : x ∈ T ∨ v = some x := by
    have ⟨k, eq⟩ := Warp.mem_range_finish_iff.mpr ⟨m, fun ⟨y, e⟩ => no y (Or.inr (Or.inl e))⟩
    exact eq ▸ finish k
  by_cases eq : x = u
  · exact
      Or.inr
        ((endW
              (by
                have ⟨t, h⟩ := p.start
                exact h.trans eq.symm ▸ ⟨t, (W.walk t).start_mem_support⟩)).resolve_right
          (eq.symm ▸ distinct))
  have oldSink (m : x ∈ D.vertices) := old ⟨m, fun y e => no y (Or.inl ⟨e, eq⟩)⟩
  rcases mem with m | m
  · exact oldSink m
  · rcases endW m with top | vhit
    · exact Or.inr top
    · exact
        oldSink
          (by
            have := p.head _ vhit
            exact w.incident this.left |>.right)
end Diagram.Ports

namespace Warp
open Set

open scoped Classical in
private lemma exists_clipped_walk {s t : V} (p : SimpleGraph.Walk G s t) (simple : p.IsPath)
    (B : Set V) :
    ∃ b,
      ∃ q : SimpleGraph.Walk G s b,
        q.IsPath ∧
          (SimpleGraph.Walk.support q) <:+: (SimpleGraph.Walk.support p) ∧
            (b = t ∨ b ∈ B) ∧
              (∀ x ∈ SimpleGraph.Walk.support q, x ∈ B → x = b) ∧
                (t ∈ SimpleGraph.Walk.support q → b = t) := by
  by_cases h : ∃ x ∈ SimpleGraph.Walk.support p, x ∈ B
  · have ⟨b, hb, m, only⟩ := exists_first_hit_takeUntil p h
    have f := (p.support_takeUntil_prefix_support m).isInfix
    exact
      ⟨b, (p.takeUntil b m), simple.takeUntil m, f, Or.inr hb, only,
        (endpoints_of_infix f simple).right⟩
  · exact
      ⟨t, p, simple, List.infix_rfl, Or.inl rfl, fun x m b => (h ⟨x, m, b⟩).elim, fun _ =>
        rfl⟩
end Warp

namespace Ladder.Replacement
open Set
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [OrderBot I] {Z : Set V} {y : I → V}
  {L : Ladder G A B y} {j : I} {D : Diagram V} {c u v}
  (r : Replacement (L := L) Z j D c u v)

open scoped Classical in
private lemma exists_clipped_family (distinct : v ≠ some u) (le : L.firstDeepStage u ≤ j)
    (cl : ∀ x ∈ Z, L.trackThrough x ⊆ Z) :
    ∃ (b : Option r.touched → V) (w : ∀ t, SimpleGraph.Walk G (r.root t) (b t)),
      (∀ t, (w t).IsPath) ∧
        DisjointWalks w ∧
          (∀ t, b t ∈ L.ends j ∨ v = some (b t)) ∧
            (v = some (b none) → b none ∈ D.vertices → c = false) ∧
              (∀ t, ∀ x ∈ SimpleGraph.Walk.support (w t), x ∈ Z ∩ roofSet G B (L.ends j)) ∧
                (∀ t,
                    ∀ x ∈ SimpleGraph.Walk.support (w t),
                      x ∈ r.trace.vertices ∨
                        ∃ k : r.touched, x ∈ L.track (L.start (L.firstDeepStage u) k.val.val)) ∧
                  (∀ t,
                      ∀ x ∈ SimpleGraph.Walk.support (w t),
                        x ∈ D.vertices → (x = u ∧ t = none) ∨ (v = some x ∧ x = b t)) ∧
                    ∀ t, ∀ x ∈ SimpleGraph.Walk.support (w t), x ∈ B → x = b t := by
  have ⟨b, w, sp, dis, ends, _, weak, on, wh, shared⟩ := r.exists_family distinct le cl
  choose f p simp pre stop only last using fun t => Warp.exists_clipped_walk (w t) (sp t) B
  have sub t := (pre t).subset
  refine
    ⟨f, p, simp, fun a b ne => (dis ne).mono (sub a) (sub b), ?_, ?_, fun t x h =>
      on t x (sub t h), fun t x h => wh t x (sub t h),
      (fun t x (m : x ∈ SimpleGraph.Walk.support (p t)) (old : x ∈ D.vertices) =>
        by
        rcases shared t x (sub t m) old with h | ⟨h, eq⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, eq.trans (last t (eq ▸ m)).symm⟩),
      only⟩
  · intro t
    rcases stop t with eq | hb
    · exact eq ▸ ends t
    · have ⟨z, m, h⟩ := (on t _ (sub t (p t).end_mem_support)).right _ hb .nil
      exact Or.inl (List.mem_singleton.mp m ▸ h)
  · intro h old
    rcases shared none _ (sub none (p none).end_mem_support) old with ⟨eq, _⟩ | ⟨eq, oldEnd⟩
    · exact (distinct (h.trans (congrArg some eq))).elim
    · exact weak (eq.trans (congrArg some oldEnd)) (oldEnd ▸ old)
end Ladder.Replacement

namespace Ladder
open Set Order Cardinal Relation
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I] {y : I → V} {L : Ladder G A B y}

private lemma install {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ) {D : Diagram V} {j : I}
    (d : L.IsGood κ Z j D A) {u} (m : u ∈ (D.realPart G.Adj).terminals)
    (out : u ∉ L.ends j) :
    ∃ (E : Diagram V) (b : V),
      L.IsGood κ Z j E A ∧
        Diagram.Extension G.Adj A (insert b B) D E ∧
          EqvGen (E.realPart G.Adj).edge u b ∧
            ((b ∈ L.ends j ∧ b ∈ E.terminals) ∨ (D.edge u b ∧ ¬L.virtualEdge κ true u b)) ∧
              (∀ x ∈ B, (∀ z, ¬D.edge x z) → ∀ z, ¬E.edge x z) ∧
                (∀ x ∈ L.ends j,
                    (∀ z, D.edge x z → D.real x z) → ∀ z, E.edge x z → E.real x z) ∧
                  ∀ x ∈ D.vertices,
                    x ≠ u →
                      ∀ z,
                        (E.edge x z ↔ D.edge x z) ∧
                          (E.edge x z → (E.real x z ↔ D.real x z)) := by
  have ⟨le, c, v, ⟨r⟩, tag⟩ := exists_replacement inf cf reg az d m out
  have head (z) (eq : v = some z) :
    D.edge u z ∧ ¬D.real u z ∧ (c = true ↔ L.virtualEdge κ true u z) := by
    rw [eq] at tag
    exact tag
  have distinct : v ≠ some u := fun eq => d.warp.wellFounded.irrefl.irrefl _ (head _ eq).left
  have ⟨b, w, sp, dis, ends, weakEnd, on, whereAt, shared, only⟩ :=
    r.exists_clipped_family distinct le az.tracks
  let W : Warp G := ⟨Option r.touched, r.root, b, w, sp, dis⟩
  let E := D.replace W u
  -- Check that the new paths touch the old diagram only at the prescribed ports.
  have ports : Diagram.Ports D W u v := by
    refine ⟨m.left, ⟨none, rfl⟩, fun x e => ⟨(head x e).left, (head x e).right.left⟩, ?_, ?_, ?_⟩
    · intro x e
      cases v with
      | none => exact (tag.right x e).elim
      | some t => exact congrArg some (d.warp.next tag.left e)
    · rintro x y ⟨k, f⟩ old
      rcases shared k x (f.subset (by simp)) old with eq | ⟨_, endAt⟩
      · exact eq.left
      · exact (AlternatingPath.tail_ne_end (sp k) f endAt).elim
    · rintro x y ⟨k, f⟩ old
      rcases shared k y (f.subset (by simp)) old with ⟨eq, rfl⟩ | eq
      · exact (Warp.notMem_range_start_of_edge (Z := W) (⟨none, f⟩) ⟨none, eq.symm⟩).elim
      · exact eq.left
  have newEdge : W.edge ≤ (E.realPart G.Adj).edge := fun _ _ f =>
    ⟨Or.inr (Or.inl f), Or.inr f, by
      have ⟨k, h⟩ := f
      exact SimpleGraph.Walk.adj_of_infix_support h⟩
  -- The path with index none connects u to the new endpoint by real edges.
  have path : EqvGen (E.realPart G.Adj).edge u (b none) := by
    let q := w none
    have go (n) (h : n ≤ q.length) : EqvGen (E.realPart G.Adj).edge u (q.getVert n) := by
      induction n with
      | zero =>
        rw [Walk.getVert_zero]
        exact .refl _
      | succ n ih =>
        exact
          .trans _ _ _ (ih (by omega))
            (.rel _ _ (newEdge _ _ (Warp.edge_iff_getVert.mpr ⟨none, n, h, rfl, rfl⟩)))
    simpa only [SimpleGraph.Walk.getVert_length] using go _ le_rfl
  have vertices : E.vertices ⊆ Z ∩ roofSet G B (L.ends j) := by
    rintro x (h | ⟨k, h⟩)
    · exact ⟨d.inside h, d.roofed h⟩
    · exact on k x h
  have good : L.IsGood κ Z j E A := by
    refine
      ⟨(ports.replace_isWarp d.warp), fun e =>
        Diagram.splice_ambient (fun h => d.ambient h)
          (fun _ _ ⟨_, h⟩ => SimpleGraph.Walk.adj_of_infix_support h) (fun _ _ h => h.elim)
          e,
        fun _ h => (vertices h).right, ?_, fun _ h => (vertices h).left, ?_,
        ports.replace_rays d.warp d.rays,
        ports.replace_terminals d.warp d.terminals ends distinct⟩
    · intro a ha
      rcases d.covered a ha with old | ⟨ia, reach, miss⟩
      · exact Or.inl (ports.sources_subset_replace old)
      · by_cases hit : a ∈ L.trackDiagram.componentsMeeting E.vertices
        · have self : a ∈ L.track a := by
            have ⟨s, hs⟩ := Set.mem_iUnion.mp ia.left
            have ⟨i, t, _, on⟩ := hs
            have root : a ∈ Set.range (L.stagePaths i).start :=
              Warp.mem_range_start_iff.mpr ⟨⟨t, on⟩, fun ⟨x, k, e⟩ => ia.right x ⟨i, k, e⟩⟩
            have ⟨k, eq⟩ := root
            -- The stage warp uses the starts of the ladder rows at level i.
            change L.start i k = a at eq
            exact ⟨i, k, eq, eq ▸ (L.path i k).start_mem_support⟩
          have ⟨t, tr, atT⟩ := (L.mem_componentsMeeting_iff_exists_mem_track self _).mp reach
          have live : a ∈ Set.range (L.start j) :=
            ⟨⟨t, atT⟩, L.start_eq_of_mem_track tr atT⟩
          have disj :=
            Set.disjoint_left.mpr fun z h m =>
              miss ((L.mem_componentsMeeting_iff_exists_mem_track self _).mpr ⟨z, h, m⟩)
          obtain ⟨x, tr, old | ⟨k, h⟩⟩ :=
            (L.mem_componentsMeeting_iff_exists_mem_track self _).mp hit
          · exact (Set.disjoint_left.mp disj tr old).elim
          have ⟨l, eq⟩ :=
            r.captured le
              (by
                rintro x (eq | ⟨n, sz, eq⟩)
                · exact (eq.trans r.start) ▸ m.left
                · exact
                    (d.warp.incident
                        (head x
                            (by
                              rw [← r.finish, sz]
                              exact congrArg some eq.symm)).left).right)
              ha live disj tr (whereAt k x h)
          refine
            Or.inl ⟨Or.inr ⟨some l, eq ▸ (w (some l)).start_mem_support⟩, fun x e => ?_⟩
          rcases e with ⟨f, _⟩ | f | f
          · exact (Set.disjoint_left.mp disj self) (d.warp.incident f).right
          · exact Warp.notMem_range_start_of_edge f ⟨some l, eq⟩
          · exact f
        · exact Or.inr ⟨ia, reach, hit⟩
    · let _ := r.countable_touched.to_subtype
      exact
        (Cardinal.mk_le_mk_of_subset
              (show E.sources ⊆ E.vertices from fun _ h => h.left)).trans
          (mk_union_le_of_bounded inf (d.warp.mk_vertices_le_of_mk_sources_le inf d.small)
            (W.toDiagram_isWarp.mk_vertices_le_of_mk_sources_le inf
              (W.toDiagram_sources ▸
                Cardinal.mk_range_le.trans
                  ((Cardinal.mk_le_aleph0 (α := Option r.touched)).trans inf))))
  refine
    ⟨E, _, good,
      ports.replace_extension
        (fun k => by
          cases k with
          | none => exact Or.inl rfl
          | some t => exact Or.inr (r.row_info t).left)
        ⟨Or.inl m.left, _, Or.inl rfl, path⟩,
      path, ?_,
      (by
        rintro x hb no y (⟨e, _⟩ | ⟨k, e⟩ | f)
        · exact no y e
        · exact AlternatingPath.tail_ne_end (sp k) e (only k x (e.subset (by simp)) hb)
        exact f.elim),
      (by
        rintro x _ h z (⟨e, k⟩ | e | f)
        · exact Or.inl ⟨e, k, h _ e⟩
        · exact Or.inr e
        exact f.elim),
      (fun (x) (old : x ∈ D.vertices) (ne : x ≠ u) (z) =>
        by
        have no : ¬W.edge x z := fun e => ne (ports.outAt e old)
        exact
          ⟨⟨fun e => e.elim And.left (fun h => (no (h.resolve_right id)).elim), fun e =>
              Or.inl ⟨e, ne⟩⟩,
            fun e =>
            ⟨fun h => ((h.resolve_right no).right.right), fun h =>
              Or.inl ⟨e.elim And.left (fun f => (no (f.resolve_right id)).elim), ne, h⟩⟩⟩)⟩
  have ne : b none ≠ u := fun eq =>
    (ends none).elim (fun t => out (eq ▸ t))
      (fun m => distinct (m.trans (congrArg some eq)))
  -- Rejoining the old diagram is possible only along a weak virtual edge.
  by_cases old : b none ∈ D.vertices
  · have eq :=
      ((shared none _ (w none).end_mem_support old).resolve_left (fun h => ne h.left)).left
    exact
      Or.inr
        ⟨(head _ eq).left, fun f =>
          Bool.noConfusion ((weakEnd eq old).symm.trans ((head _ eq).right.right.mpr f))⟩
  · exact
      Or.inl
        ⟨(ends none).resolve_right (fun eq => old (d.warp.incident (head _ eq).left).right),
          Or.inr ⟨none, (w none).end_mem_support⟩, fun y e =>
          e.elim (fun h => old (d.warp.incident h.left).left)
            (fun h =>
              (Warp.mem_range_finish_iff.mp
                    (show b none ∈ Set.range W.finish from ⟨none, rfl⟩)).right
                ⟨y, h.resolve_right id⟩)⟩
end Ladder

namespace Diagram.Extension
open Set Relation

private lemma enlarge {D E : Diagram V} {real A B C} (h : Extension real A B D E) (sub : B ⊆ C) :
    Extension real A C D E :=
  { h with
    keep := fun x m =>
      (h.keep x m).imp_right (Or.imp_right (fun ⟨k, b, hb, p⟩ => ⟨k, b, sub hb, p⟩)) }
end Diagram.Extension

namespace Ladder
open Set Cardinal Order Relation
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I] {y : I → V} {L : Ladder G A B y}

private lemma advance_stage {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ) {D : Diagram V} {j : I}
    (base : L.IsGood κ Z j D A) (clean : ∀ x ∈ L.ends j, ∀ z, D.edge x z → D.real x z) {u}
    (mem : u ∈ D.vertices) :
    ∃ (E : Diagram V) (z : V),
      L.IsGood κ Z j E A ∧
        z ∈ L.ends j ∧
          z ∈ E.terminals ∧
            (∀ x ∈ B, (∀ y, ¬D.edge x y) → ∀ y, ¬E.edge x y) ∧
              (∀ x ∈ L.ends j, ∀ y, E.edge x y → E.real x y) ∧
                Diagram.Extension G.Adj A (insert z B) D E ∧
                  EqvGen (E.realPart G.Adj).edge u z := by
  let _ : WellFounded D.edge := base.warp.wellFounded
  let Good := fun E => L.IsGood κ Z j E A
  -- Keep the old diagram unchanged downstream of the current vertex.
  let agree (E : Diagram V) (x : V) :=
    ∀ y,
      Relation.ReflTransGen D.edge x y →
        ∀ z, (E.edge y z ↔ D.edge y z) ∧ (E.edge y z → (E.real y z ↔ D.real y z))
  have go (x : V) (F : Diagram V) (good : Good F) (sub : D.vertices ⊆ F.vertices)
    (same : agree F x) (realTop : ∀ x ∈ L.ends j, ∀ z, F.edge x z → F.real x z)
    (hx : x ∈ D.vertices) :
    ∃ (E : Diagram V) (z : V),
      Good E ∧
        z ∈ L.ends j ∧
          z ∈ E.terminals ∧
            (∀ x ∈ B, (∀ y, ¬F.edge x y) → ∀ y, ¬E.edge x y) ∧
              (∀ x ∈ L.ends j, ∀ y, E.edge x y → E.real x y) ∧
                Diagram.Extension G.Adj A (insert z B) F E ∧
                  EqvGen (E.realPart G.Adj).edge x z := by
    induction x using base.weak_termination.induction generalizing F with
    | h x ih =>
      have now := same x .refl
      -- Follow real edges until reaching a terminal of the real part.
      by_cases has : ∃ b, (F.realPart G.Adj).edge x b
      · have ⟨b, e⟩ := has
        have old := (now b).left.mp e.left
        have ⟨E, z, d, t, ends, bE, clE, ch, p⟩ :=
          ih b ⟨old, fun h => h.right ((now b).right e.left |>.mp e.right.left)⟩ F good sub
            (fun y h => same y (h.head old)) realTop (base.warp.incident old).right
        exact
          ⟨E, z, d, t, ends, bE, clE, ch, .trans _ _ _ (.rel _ _ (ch.realPart_le _ _ e)) p⟩
      have tm : x ∈ (F.realPart G.Adj).terminals := ⟨sub hx, fun b e => has ⟨b, e⟩⟩
      by_cases top : x ∈ L.ends j
      · exact
          ⟨F, x, good, top,
            ⟨sub hx, fun b e =>
              tm.right b ⟨e, realTop x top b e, (good.ambient e).left (realTop x top b e)⟩⟩,
            (fun _ _ h => h), realTop,
            ⟨subset_rfl, le_rfl, fun a ha =>
              by
              by_cases e : ∃ b, F.edge a b
              · have ⟨b, h⟩ := e
                exact Or.inr (Or.inl ⟨b, h, h, Iff.rfl⟩)
              · exact Or.inl ⟨⟨ha, fun b h => e ⟨b, h⟩⟩, ha, fun b h => e ⟨b, h⟩⟩,
              fun _ _ b e => Or.inl ⟨b, e, Or.inl e⟩⟩,
            .refl _⟩
      -- A replacement either reaches the separator or advances along an old weak edge.
      have ⟨H, b, dh, ext, paid, dest, keepB, keepTop, preserved⟩ :=
        install inf cf reg az good tm top
      rcases dest with t | ⟨f, weak⟩
      · exact
          ⟨H, b, dh, t.left, t.right, keepB, (fun y hy => keepTop y hy (realTop y hy)), ext, paid⟩
      have old := (now b).left.mp f
      have ⟨E, z, de, t, ends, bE, clE, cont, p⟩ :=
        ih b ⟨old, fun h => weak h.left⟩ H dh (sub.trans ext.vertices_subset)
          (by
            intro y later z
            -- Rank monotonicity prevents a later vertex from returning to the changed port.
            have order : WellFounded.rank D.edge b ≤ WellFounded.rank D.edge y := by
              induction later with
              | refl => rfl
              | tail _ e ih => exact ih.trans (WellFounded.rank_lt_of_rel e).le
            have k :=
              preserved y
                (sub
                  (by
                    rcases later.cases_tail with eq | ⟨_, _, e⟩
                    · exact eq.symm ▸ (base.warp.incident old).right
                    · exact (base.warp.incident e).right))
                (fun eq => (WellFounded.rank_lt_of_rel old).not_ge (eq ▸ order)) z
            have o := same y (later.head old) z
            exact ⟨k.left.trans o.left, fun e => (k.right e).trans (o.right (k.left.mp e))⟩)
          (fun y hy => keepTop y hy (realTop y hy)) (base.warp.incident old).right
      exact
        ⟨E, z, de, t, ends, (fun y hy h => bE y hy (keepB y hy h)), clE,
          (((ext.enlarge (Set.insert_subset_insert (Set.subset_insert ..))).trans_of_insert
            cont dh.warp
            (⟨cont.vertices_subset (ext.vertices_subset (good.warp.incident f).right), z,
              Or.inl rfl, p⟩))),
          .trans _ _ _ (EqvGen.mono cont.realPart_le _ _ paid) p⟩
  exact go u D base subset_rfl (fun _ _ _ => ⟨Iff.rfl, fun _ => Iff.rfl⟩) clean mem
end Ladder

namespace Diagram
open Set Relation

/-- Remove outgoing edges at vertices in the specified set. -/
private def stopAt (D : Diagram V) (S : Set V) : Diagram V :=
  ⟨D.vertices, fun x => {y | D.edge x y ∧ x ∉ S}, D.realSuccessors⟩

private lemma stopAt_isWarp {D : Diagram V} (d : D.IsWarp) (S : Set V) : (D.stopAt S).IsWarp :=
  ⟨fun h => d.incident h.left, fun e f => d.next e.left f.left, fun e f => d.prev e.left f.left,
    Subrelation.wf (fun h => h.left) d.wellFounded⟩

private lemma stopAt_service {D : Diagram V} (d : D.IsWarp) {real : VertexRelation V} {x}
    (root : x ∈ D.sources) (served : x ∈ (D.realPart real).componentsMeeting B) :
    x ∈ ((D.stopAt B).realPart real).componentsMeeting B := by
  have ⟨m, b, hb, conn⟩ := served
  let Q := D.realPart real
  let R : Diagram V := ⟨Q.vertices, fun a => {b | Q.edge b a}, Q.realSuccessors⟩
  have steps :=
    (steps_to_sink_iff_of_eqvGen (D := R) (fun e f => d.prev e.left f.left)
          (fun z e => root.right z e.left)
          (EqvGen.eqvGen_le (r' := EqvGen R.edge) (fun a b e => .symm _ _ (.rel _ _ e)) _ _
            conn)).mp
      .refl
  have go {z} (h : Relation.ReflTransGen R.edge z x) :
    (∃ y ∈ B, Relation.ReflTransGen ((D.stopAt B).realPart real).edge x y) ∨
      Relation.ReflTransGen ((D.stopAt B).realPart real).edge x z := by
    induction h using ReflTransGen.head_induction_on with
    | refl => exact Or.inr .refl
    | @head a c e _ ih =>
      rcases ih with done | p
      · exact Or.inl done
      · by_cases hit : c ∈ B
        · exact Or.inl ⟨_, hit, p⟩
        · exact Or.inr (p.tail ⟨⟨e.left, hit⟩, e.right⟩)
  rcases go steps with ⟨y, h, p⟩ | p
  · exact ⟨m, y, h, EqvGen.reflTransGen_le_eqvGen _ _ _ p⟩
  · exact ⟨m, b, hb, EqvGen.reflTransGen_le_eqvGen _ _ _ p⟩
variable {D R : Diagram V} {real imag : VertexRelation V}

private lemma joined_ambient (d : D.IsWarp) (r : R.IsWarp)
    (meet : D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources)
    (a : ∀ {x y}, D.edge x y → (D.real x y → real x y) ∧ (¬D.real x y → imag x y))
    (b : ∀ {x y}, R.edge x y → (R.real x y → real x y) ∧ (¬R.real x y → imag x y)) {x y}
    (e : (D.joined R).edge x y) :
    ((D.joined R).real x y → real x y) ∧ (¬(D.joined R).real x y → imag x y) := by
  rcases e with e | e
  · exact
      ⟨fun tag => (a e).left ((tag.resolve_right (fun f => separate_out d r meet e f.left)).right),
        fun no => (a e).right (fun h => no (Or.inl ⟨e, h⟩))⟩
  · exact
      ⟨fun tag => (b e).left ((tag.resolve_left (fun f => separate_out d r meet f.left e)).right),
        fun no => (b e).right (fun h => no (Or.inr ⟨e, h⟩))⟩

private lemma sources_subset_joined (r : R.IsWarp)
    (meet : D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources) :
    D.sources ⊆ (D.joined R).sources := by
  rintro x ⟨m, no⟩
  exact ⟨Or.inl m, fun y e => e.elim (no y) (fun f => (meet ⟨m,
    (r.incident f).right⟩).right.right y f)⟩

private lemma join_paid {F : Diagram V} {z : V} (old : Extension real A (insert z B) F D)
    (d : D.IsWarp) (r : R.IsWarp) (meet : D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources)
    (paid : z ∈ ((D.joined R).realPart real).componentsMeeting B)
    (pin : ∀ x ∈ F.terminals, x ∈ D.terminals → (∃ y, R.edge x y) → x = z) :
    Extension real A B F (D.joined R) := by
  have all :=
    joined_extension (A := A) (B := univ) (real := real) d r meet
      (fun x _ m _ => ⟨m, x, mem_univ _, .refl _⟩)
  refine
    ⟨old.vertices_subset.trans all.vertices_subset, old.realPart_le.trans all.realPart_le,
      ?_, old.preserves.trans all.preserves d old.vertices_subset all.realPart_le⟩
  intro x m
  rcases old.keep x m with ⟨a, b⟩ | ⟨y, e, f, tag⟩ | ⟨mem, v, h, p⟩
  · by_cases go : ∃ y, R.edge x y
    · exact Or.inr (Or.inr ((pin x a b go).symm ▸ paid))
    · exact Or.inl ⟨a, Or.inl b.left, fun y k => k.elim (b.right y) (fun f => go ⟨y, f⟩)⟩
  · exact
      Or.inr
        (Or.inl
          ⟨y, e, Or.inl f,
            tag.trans
              ⟨fun s => Or.inl ⟨f, s⟩, fun s =>
                (s.resolve_right (fun t => separate_out d r meet f t.left)).right⟩⟩)
  · have walk := EqvGen.mono all.realPart_le _ _ p
    rcases h with rfl | inB
    · have ⟨_, b, hb, q⟩ := paid
      exact Or.inr (Or.inr ⟨Or.inl mem, b, hb, .trans _ _ _ walk q⟩)
    · exact Or.inr (Or.inr ⟨Or.inl mem, v, inB, walk⟩)
end Diagram

namespace Ladder
open Set Order Cardinal Relation
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I] [NoMaxOrder I] {y : I → V} {L : Ladder G A B y}

omit [IsRegularCardinalOrder I] [NoMaxOrder I] in
private lemma attach_good {κ : Cardinal.{z}} {Z : Set V} {i j : I} (lt : i < j) {D F : Diagram V}
    (d : L.IsGood κ Z i D A) (f : L.IsGood κ Z i F A) {z} (zt : z ∈ L.ends i)
    (zm : z ∈ F.terminals) (clean : ∀ x ∈ L.ends i, ∀ y, F.edge x y → F.real x y)
    (ext : Diagram.Extension G.Adj A (insert z B) D F) {X : Set V} {W Y : Warp G}
    (H : Warp.HoleRouting W Y X) (sd : F.vertices ⊆ X) (sm : #X ≤ κ) (inZ : X ⊆ Z)
    (top : X ∩ L.ends j ⊆ eventualSet L.ends)
    (realTop : ∀ x ∈ L.ends j, ∀ y, H.diagram.edge x y → H.diagram.real x y)
    (changes : L.differingTracks i j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X)
    (hg : L.IsGood κ Z j H.diagram (X ∩ L.ends i)) (inX : H.diagram.vertices ⊆ X)
    (serve : z ∈ (H.diagram.realPart G.Adj).componentsMeeting B)
    (pin : ∀ x ∈ (L.ends i ∩ L.ends j) \ { z }, ∀ y, ¬H.diagram.edge x y)
    (src : Set.range W.start = L.ends i) (sl : H.diagram.vertices ⊆ L.slab i j) :
    ∃ E : Diagram V,
      L.IsGood κ Z j E A ∧
        E.terminalsIn (L.ends j) (eventualSet L.ends) ∧
          (∀ x ∈ L.ends j, ∀ y, E.edge x y → E.real x y) ∧
            (D.terminalsIn (L.ends i) (eventualSet L.ends) →
                Diagram.Extension G.Adj A B D E) ∧
              F.vertices ⊆ E.vertices ∧
                z ∈ (E.realPart G.Adj).componentsMeeting B ∧
                  (F.realPart G.Adj).edge ≤ (E.realPart G.Adj).edge ∧
                    (∀ x ∈ B, (∀ y, ¬F.edge x y) → ∀ y, ¬E.edge x y) := by
  -- Add lower prefixes for tracks that meet X but miss the current diagram.
  have ⟨P, apart, lower, term, _, trackP, coverage⟩ :=
    L.exists_lower_prefixes changes close sm f.covered
  let J := F.joined P.toDiagram
  have fm : F.vertices ∩ P.toDiagram.vertices ⊆ F.terminals ∩ P.toDiagram.sources :=
    fun _ h => (Set.disjoint_left.mp apart h.right h.left).elim
  have jw := Diagram.joined_isWarp f.warp P.toDiagram_isWarp fm
  have jr : J.vertices ⊆ roofSet G B (L.ends i) :=
    Set.union_subset f.roofed (lower.trans Set.inter_subset_right)
  have jx : J.vertices ⊆ X := Set.union_subset sd (lower.trans Set.inter_subset_left)
  have fc : Diagram.Extension G.Adj A (insert z B) F J :=
    Diagram.joined_extension f.warp P.toDiagram_isWarp fm
      (fun _ m h _ => (Set.disjoint_left.mp apart h m.left).elim)
  have zJ : z ∈ J.terminals :=
    ⟨Or.inl zm.left, fun y e =>
      e.elim (zm.right y)
        (fun e => Set.disjoint_left.mp apart (P.toDiagram_isWarp.incident e).left zm.left)⟩
  -- Retain only routes from the new terminals and stop them upon reaching B.
  let R₀ := H.diagram.fromRoots J.terminals
  let R := R₀.stopAt B
  have rw₀ : R₀.IsWarp := Diagram.fromRoots_isWarp _ hg.warp
  have rw' : R.IsWarp := Diagram.stopAt_isWarp rw₀ B
  have rsub : R.vertices ⊆ H.diagram.vertices := Diagram.fromRoots_vertices_subset hg.warp
  have mt := (attach_interval (L := L) H jw jr src inX sl).left
  have meet : J.vertices ∩ R.vertices ⊆ J.terminals ∩ R.sources := fun x h =>
    ⟨(mt h).left, (mt h).right.left, fun v e => (mt h).right.right v e.left⟩
  let E := J.joined R
  have ex : E.vertices ⊆ X := Set.union_subset jx (rsub.trans inX)
  have root {x} (h : x ∈ J.terminals) (t : x ∈ L.ends i) : x ∈ R.vertices :=
    ⟨x, ⟨H.diagram_sources.ge ⟨jx h.left, src.ge t⟩, h⟩, .refl⟩
  -- The distinguished terminal z now lies in a real component meeting B.
  have paid : z ∈ (E.realPart G.Adj).componentsMeeting B := by
    have ⟨m, b, h, p⟩ :=
      Diagram.stopAt_service rw₀
        (⟨root zJ zt, fun v e => (H.diagram_sources.ge ⟨jx zJ.left, src.ge zt⟩).right v e.right⟩)
        (Diagram.fromRoots_service hg.warp (root zJ zt) serve)
    exact
      ⟨Or.inr m, b, h,
        EqvGen.mono (fun _ _ e => ⟨Or.inr e.left, Or.inr ⟨e.left,
          e.right.left⟩, e.right.right⟩) _ _ p⟩
  refine
    ⟨E,
      ⟨(Diagram.joined_isWarp jw rw' meet), fun e =>
        Diagram.joined_ambient jw rw' meet
          (fun h =>
            (fun {x y} (e : J.edge x y) =>
                Diagram.joined_ambient f.warp P.toDiagram_isWarp fm (fun h => f.ambient h)
                  (fun {x y} (e : P.toDiagram.edge x y) =>
                    by
                    have ⟨k, h⟩ := e
                    exact
                      ⟨fun _ => SimpleGraph.Walk.adj_of_infix_support h, fun no =>
                        (no trivial).elim⟩)
                  e)
              h)
          (fun h => hg.ambient h.left.right) e,
        ?_, ?_, ex.trans inZ,
        (Cardinal.mk_le_mk_of_subset (show E.sources ⊆ X from fun x h => ex h.left)).trans sm,
        ?_, ?_⟩,
      fun x h => top ⟨ex h.left.left, h.right⟩, ?_,
      (fun (stable : D.terminalsIn (L.ends i) (eventualSet L.ends)) =>
        Diagram.join_paid (ext.trans fc f.warp) jw rw' meet paid
          (by
            intro x m _ e
            have ⟨v, h⟩ := e
            by_contra ne
            have t :=
              Classical.byContradiction (fun no =>
                (sl (rsub h.left.left)).left ⟨d.roofed m.left, no⟩)
            have ⟨k, p⟩ := stable ⟨m, t⟩
            exact
              pin x
                ⟨⟨t,
                    L.mem_ends_of_between lt.le (le_max_left j k) t
                      (p _ (le_max_right j k))⟩,
                  ne⟩
                v h.left.right)),
      fun x h => Or.inl (Or.inl h), paid, ?_, ?_⟩
  · rintro x (h | h)
    · exact L.mono lt.le (jr h)
    · exact hg.roofed (rsub h)
  · intro a ha
    rcases coverage a ha with m | m | ⟨ia, reach, off⟩
    · exact
        Or.inl
          ((Diagram.sources_subset_joined rw' meet)
            ((Diagram.sources_subset_joined P.toDiagram_isWarp fm) m))
    · exact
        Or.inl
          ((Diagram.sources_subset_joined rw' meet)
            ⟨Or.inr m.left, fun y e =>
              e.elim (fun f' => Set.disjoint_left.mp apart m.left (f.warp.incident f').right)
                (m.right y)⟩)
    · exact Or.inr ⟨ia, reach, fun ⟨v, b, h, p⟩ => off ⟨v, b, Or.inr (ex h), p⟩⟩
  · apply Diagram.joined_rays jw rw' meet
    · exact
        Diagram.joined_rays f.warp P.toDiagram_isWarp fm f.rays
          (fun p h => (P.no_infinite_edge_chain p h).elim)
    · intro p h
      exact hg.rays p (fun k => (h k).left.right)
  · intro x m
    -- Separate terminals of the added routes from those left in the lower diagram.
    by_cases right : x ∈ R.vertices
    · by_cases b : x ∈ B
      · have ⟨z, h, top⟩ := hg.roofed (rsub right) x b .nil
        exact Or.inr (List.mem_singleton.mp h ▸ top)
      · exact
          hg.terminals
            (Diagram.fromRoots_terminals_subset hg.warp
              ⟨right, fun v e => m.right v (Or.inr ⟨e, b⟩)⟩)
    have left : x ∈ J.terminals := ⟨m.left.resolve_right right, fun v e => m.right v (Or.inl e)⟩
    have no : x ∉ L.ends i := fun t => right (root left t)
    rcases left.left with old | new
    · exact Or.inl ((f.terminals ⟨old, fun v e => left.right v (Or.inl e)⟩).resolve_right no)
    · exact (no (term ⟨new, fun v e => left.right v (Or.inr e)⟩).right).elim
  · intro x ht y e
    rcases e with (h | h) | h
    · exact
        Or.inl
          ⟨Or.inl h,
            Or.inl
              ⟨h,
                clean x
                  (Classical.byContradiction
                    (fun no =>
                      (L.deep_mono lt.le (⟨f.roofed (f.warp.incident h).left, no⟩)).right ht))
                  y h⟩⟩
    · exact Or.inl ⟨Or.inr h, Or.inr ⟨h, trivial⟩⟩
    · exact Or.inr ⟨h, realTop x ht y h.left.right⟩
  · intro x y e
    have f := fc.realPart_le x y e
    exact ⟨Or.inl f.left, Or.inl ⟨f.left, f.right.left⟩, f.right.right⟩
  · intro x hb no y e
    rcases e with (h | h) | h
    · exact no y h
    · have ⟨t, h⟩ := h
      have ⟨z, m, tz⟩ :=
        (lower (show x ∈ P.vertices from ⟨t, h.subset (by simp)⟩)).right x hb .nil
      have ⟨l, k, ed⟩ := trackP x y ⟨t, h⟩
      exact
        (L.fst_mem_roof_sdiff_of_snd_mem_roof k
              (show
                (⟨(x, y), SimpleGraph.Walk.adj_of_infix_support ed⟩) ∈ (L.path l k).darts
                from Walk.mem_darts_iff_fst_snd_infix_support.mpr ed)
              (lower (show y ∈ P.vertices from ⟨t, h.subset (by simp)⟩)).right).right
          ((List.mem_singleton.mp m) ▸ tz)
    · exact h.right hb
end Ladder

namespace Ladder
open Set Order Cardinal Relation
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [OrderBot I] [NoMaxOrder I] {y : I → V} {L : Ladder G A B y}

private lemma extend_stage {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ)
    (repair : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν) {C : Set I}
    (club : IsClub C) {i : I} {D : Diagram V} (d : L.IsGood κ Z i D A)
    (clean : ∀ x ∈ L.ends i, ∀ z, D.edge x z → D.real x z) {u} (mem : u ∈ D.vertices) :
    ∃ j > i,
      j ∈ C ∧
        ∃ E : Diagram V,
          L.IsGood κ Z j E A ∧
            E.terminalsIn (L.ends j) (eventualSet L.ends) ∧
              (∀ x ∈ L.ends j, ∀ y, E.edge x y → E.real x y) ∧
                (D.terminalsIn (L.ends i) (eventualSet L.ends) →
                    Diagram.Extension G.Adj A B D E) ∧
                  D.vertices ⊆ E.vertices ∧
                    u ∈ (E.realPart G.Adj).componentsMeeting B ∧
                      ∀ x ∈ B, (∀ y, ¬D.edge x y) → ∀ y, ¬E.edge x y := by
  have ⟨F, z, f, zt, zm, sinkF, clF, ext, walk⟩ := advance_stage inf cf reg az d clean mem
  have
    ⟨j, lt, inC, X, W, Y, H, sd, sm, inZ, top, rt, chg, cl, right, _, inX, serve, pin, src,
      sl⟩ :=
    L.fixed_right inf cf reg az repair i club
      (f.warp.mk_vertices_le_of_mk_sources_le inf f.small) f.inside zt (f.inside zm.left)
  have ⟨E, g, st, clean', ch, sub, ⟨_, b, hb, p⟩, edges, sink⟩ :=
    attach_good lt d f zt zm clF ext H sd sm inZ top rt chg cl right inX serve pin src sl
  exact
    ⟨j, lt, inC, E, g, st, clean', ch, ext.vertices_subset.trans sub,
      ⟨sub (ext.vertices_subset mem), b, hb, .trans _ _ _ (EqvGen.mono edges _ _ walk) p⟩,
      fun x h no => sink x h (sinkF x h no)⟩
open scoped Ordinal

/-- A ladder level carries a stable diagram containing the prescribed seed. -/
private structure Stage (L : Ladder G A B y) (κ : Cardinal.{z}) (Z seed : Set V) where
  /-- This index selects the current separator of the ladder. -/
  level : I
  /-- This directed diagram records the routing at the current level. -/
  diagram : Diagram V
  good : L.IsGood κ Z level diagram A
  stable : diagram.terminalsIn (L.ends level) (eventualSet L.ends)
  clean : ∀ x ∈ L.ends level, ∀ v, diagram.edge x v → diagram.real x v
  sink : ∀ x ∈ B, ∀ v, ¬diagram.edge x v
  contains : seed ⊆ diagram.vertices

omit [NoMaxOrder I] in
private lemma stage_club {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) (Z seed : Set V) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ {J : Type z} [LinearOrder J] [Nonempty J] [NoMaxOrder J]
          (F : J → Stage L κ Z seed),
          (∀ j, (F j).level ∈ C) →
            StrictMono (fun j => (F j).level) →
              #J ≤ κ →
                (∀ a b, a ≤ b → Diagram.Extension G.Adj A B (F a).diagram (F b).diagram) →
                  ∃ P : Stage L κ Z seed,
                    P.level ∈ C ∧
                      P.diagram = Diagram.limitDiagram (fun j => (F j).diagram) ∧
                        ∀ j,
                          (F j).level < P.level ∧
                            Diagram.Extension G.Adj A B (F j).diagram P.diagram := by
  have ⟨C, club, limit⟩ :=
    L.exists_club_isBlueprint_limitDiagram (inf.trans_lt (cf ▸ lt_succ κ)) reg
  refine ⟨C, club, ?_⟩
  intro J _ _ _ F incl mono sm chain
  let l (j : J) := (F j).level
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot I
  -- A chain of at most κ levels is bounded since the cofinality is κ⁺.
  let β := sSup (Set.range l)
  have lub :=
    isLUB_csSup (Set.range_nonempty l)
      (.of_not_isCofinal
        (fun h =>
          (Order.cof_le h).not_gt
            (Cardinal.mk_range_le.trans_lt (sm.trans_lt (cf ▸ lt_succ κ)))))
  have mem :=
    club.isLUB_mem
      (by
        rintro _ ⟨j, rfl⟩
        exact incl j)
      (Set.range_nonempty l) lub
  have lt j : l j < β := by
    have ⟨k, h⟩ := exists_gt j
    exact (mono h).trans_le (lub.left ⟨k, rfl⟩)
  -- Use closure of the club to take a diagram limit at the supremum.
  have ⟨good, stable, ext⟩ :=
    limit β mem l (fun j => (F j).diagram) mono.monotone lt
      (by
        intro x hx
        obtain ⟨_, ⟨j, rfl⟩, h⟩ := exists_lt_of_lt_csSup (Set.range_nonempty l) hx
        exact ⟨j, h.le⟩)
      inf sm (fun j => (F j).good) (fun j => (F j).stable) chain (fun j => (F j).sink)
      Set.subset_union_left
      (by
        rintro b ⟨inB, inT⟩
        refine ⟨β, fun j le => ?_⟩
        have ⟨z, m, h⟩ := L.mono le (subset_roof inT) b inB .nil
        exact List.mem_singleton.mp m ▸ h)
  refine
    ⟨⟨β, _, good, stable, ?_, ?_,
        (F (Classical.arbitrary J)).contains.trans
          (Set.subset_iUnion (fun j => (F j).diagram.vertices) _)⟩,
      mem, rfl, fun j => ⟨lt j, ext j⟩⟩
  · rintro x t v ⟨k, h⟩
    refine ⟨k, fun j le => ?_⟩
    have e := h j le
    apply (F j).clean x _ v e
    exact
      Classical.byContradiction
        (fun no =>
          (L.deep_mono (lt j).le ⟨(F j).good.roofed ((F j).good.warp.incident e).left, no⟩).right
            t)
  · rintro x b v ⟨k, h⟩
    exact (F k).sink x b v (h k le_rfl)

open scoped Classical in
private lemma scheduled_diagram {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) {Z seed : Set V} (az : Ambient L Z κ)
    (repair : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν) (a : seed)
    (prep : ∀ C : Set I, IsClub C → ∃ P : Stage L κ Z seed, P.level ∈ C) {J : Type z}
    [LinearOrder J] [WellFoundedLT J] [Nonempty J] [NoMaxOrder J]
    (initial : typeLT J = κ.ord) (card : #J = κ) :
    ∃ P : Stage L κ Z seed,
      P.diagram.terminals ⊆ B ∧ P.diagram = P.diagram.realPart G.Adj := by
  let e := Stage L κ Z seed
  let _ : Nonempty V := ⟨a.val⟩
  have ⟨C, club, lim⟩ := stage_club (L := L) inf cf reg Z seed
  have ⟨base, baseC⟩ := prep C club
  have ⟨g, finish⟩ :=
    Diagram.exists_schedule_for_limitDiagram (I := J) (by rw [card, initial]) (card ▸ inf)
      G.Adj A B
  let size (P : e) : #(P.diagram.realPart G.Adj).terminals ≤ #J :=
    (Cardinal.mk_le_mk_of_subset
          (fun x (h : x ∈ (P.diagram.realPart G.Adj).terminals) => h.left)).trans
      ((P.good.warp.mk_vertices_le_of_mk_sources_le inf P.good.small).trans_eq card.symm)
  -- Schedule real terminals and require later stages to connect each chosen one to B.
  let job (i : J) (h : Iio i → e) :=
    g i (fun k => ⟨((h k).diagram.realPart G.Adj).terminals, size (h k)⟩)
  let spec (i : J) (h : Iio i → e) (P : e) :=
    P.level ∈ C ∧
      ∀ k : Iio i,
        (h k).level < P.level ∧
          Diagram.Extension G.Adj A B (h k).diagram P.diagram ∧
            (fun (P Q : e) (x : V) =>
                x ∈ (P.diagram.realPart G.Adj).terminals →
                  x ∉ B → x ∈ (Q.diagram.realPart G.Adj).componentsMeeting B)
              (h k) P (job k.val (fun v => h ⟨v.val, v.property.trans k.property⟩))
  have hoist {F H : Diagram V} (ch : Diagram.Extension G.Adj A B F H) {x}
    (m : x ∈ (F.realPart G.Adj).componentsMeeting B) :
    x ∈ (H.realPart G.Adj).componentsMeeting B := by
    have ⟨v, b, h, p⟩ := m
    exact ⟨ch.vertices_subset v, b, h, EqvGen.mono ch.realPart_le _ _ p⟩
  have next (i : J) (h : Iio i → e)
    (prior : ∀ k, spec k.val (fun v => h ⟨v.val,
      v.property.trans k.property⟩) (h k)) : ∃ P, spec i h P := by
    cases isEmpty_or_nonempty (Iio i) with
    | inl nil => exact ⟨base, baseC, fun k => isEmptyElim k⟩
    | inr nonempty =>
      -- At a successor stage serve the last job, falling back to the seed if needed.
      by_cases last : ∃ k : Iio i, ∀ v, v ≤ k
      · have ⟨k, hi⟩ := last
        let P := h k
        let x := job k.val (fun v => h ⟨v.val, v.property.trans k.property⟩)
        let u := if x ∈ P.diagram.vertices then x else a.val
        have mem : u ∈ P.diagram.vertices := by
          dsimp [u]
          split <;>
            first
            | assumption
            | exact P.contains a.property
        have ⟨j, lt, inc, D, good, st, clean, ch, sub, paid, sink⟩ :=
          extend_stage inf cf reg az repair club P.good P.clean mem
        have ext := ch P.stable
        refine
          ⟨⟨j, D, good, st, clean, fun b hb => sink b hb (P.sink b hb),
              P.contains.trans sub⟩,
            inc, fun v => ?_⟩
        rcases (hi v).eq_or_lt with rfl | l
        · exact
            ⟨lt, ext, fun m _ => by
              have eq : u = x := ite_eq_left m.left
              exact (congrArg (· ∈ (D.realPart G.Adj).componentsMeeting B) eq).mp paid⟩
        · have ⟨ord, old, o⟩ := (prior k).right ⟨v.val, l⟩
          exact ⟨ord.trans lt, old.trans ext P.good.warp, fun m n => hoist ext (o m n)⟩
      · let _ : NoMaxOrder (Iio i) :=
          ⟨fun k =>
            Classical.byContradiction
              (fun no => last ⟨k, fun j => le_of_not_gt (fun lt => no ⟨j, lt⟩)⟩)⟩
        -- At a limit stage the earlier diagrams already satisfy the extension condition.
        have ord {j k : Iio i} (l : j < k) := ((prior k).right ⟨j.val, l⟩).left
        have chain (j k : Iio i) (le : j ≤ k) :
          Diagram.Extension G.Adj A B (h j).diagram (h k).diagram := by
          rcases le.eq_or_lt with rfl | l
          · exact
              ⟨subset_rfl, le_rfl, fun x m =>
                by
                by_cases e : ∃ z, (h j).diagram.edge x z
                · exact Or.inr (Or.inl ⟨_, e.choose_spec, e.choose_spec, Iff.rfl⟩)
                exact Or.inl ⟨⟨m, fun z f => e ⟨z, f⟩⟩, m, fun z f => e ⟨z, f⟩⟩,
                fun _ _ b e => Or.inl ⟨b, e, Or.inl e⟩⟩
          · exact ((prior k).right ⟨j.val, l⟩).right.left
        have ⟨P, inC, _, ext⟩ :=
          lim h (fun j => (prior j).left) (fun _ _ => ord)
            ((Cardinal.mk_set_le _).trans_eq card) chain
        refine ⟨P, inC, fun v => ⟨(ext v).left, (ext v).right, ?_⟩⟩
        have ⟨t, lt⟩ := exists_gt v
        exact fun m n => hoist (ext t).right (((prior t).right ⟨v.val, lt⟩).right.right m n)
  let build (i : J) (f : ∀ j : J, j < i → e) : e :=
    if h : ∃ P, spec i (fun k => f _ k.property) P then h.choose else base
  let F := wellFounded_lt.fix (C := fun _ : J => e) build
  have valid (i : J) : spec i (fun k => F k.val) (F i) := by
    induction i using (wellFounded_lt : WellFounded ((· < ·) : J → J → Prop)).induction with
    | h i ih =>
      have z := next i _ (fun k => ih k.val k.property)
      -- Name the recursive stage explicitly before unfolding the fixed point once.
      change spec i _ (F i)
      rw [show F i = build i (fun j _ => F j) from wellFounded_lt.fix_eq ..,
        show build i (fun j _ => F j) = z.choose from dite_eq_left z]
      exact z.choose_spec
  have ch (i j : J) (le : i ≤ j) :
    Diagram.Extension G.Adj A B (F i).diagram (F j).diagram := by
    rcases le.eq_or_lt with rfl | lt
    · exact
        ⟨subset_rfl, le_rfl, fun x m =>
          by
          by_cases e : ∃ z, (F i).diagram.edge x z
          · exact Or.inr (Or.inl ⟨_, e.choose_spec, e.choose_spec, Iff.rfl⟩)
          exact Or.inl ⟨⟨m, fun z f => e ⟨z, f⟩⟩, m, fun z f => e ⟨z, f⟩⟩, fun _ _ b e =>
          Or.inl ⟨b, e, Or.inl e⟩⟩
    · exact ((valid j).right ⟨i, lt⟩).right.left
  -- Every scheduled job is served later, so the limit contains only real edges.
  have ⟨P, _, eq, _⟩ :=
    lim F (fun j => (valid j).left) (fun i j lt => ((valid j).right ⟨i, lt⟩).left) card.le ch
  refine
    ⟨P,
      eq ▸
        finish _ (fun j => (F j).good.warp) (fun j => size (F j)) ch (fun j => (F j).sink)
          ?_⟩
  intro j x m n
  have ⟨k, lt⟩ := exists_gt j
  exact ⟨k, ((valid k).right ⟨j, lt⟩).right.right m n⟩
end Ladder

namespace Ladder
open Set Order Cardinal Relation
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

private lemma root_track {x} (m : x ∈ L.trackDiagram.sources) : x ∈ L.track x := by
  have ⟨_, i, t, _, on⟩ := Set.mem_iUnion.mp m.left
  have root : x ∈ Set.range (L.stagePaths i).start :=
    Warp.mem_range_start_iff.mpr ⟨⟨t, on⟩, fun ⟨v, k, e⟩ => m.right v ⟨i, k, e⟩⟩
  have ⟨k, eq⟩ := root
  -- The start of a stage path is the start of its ladder row.
  change L.start i k = x at eq
  exact ⟨i, k, eq, eq ▸ (L.path i k).start_mem_support⟩

private lemma halfway_from_stage [WellFoundedLT I] [IsRegularCardinalOrder I] [OrderBot I]
    {κ : Cardinal.{z}} (cf : cof I = succ κ) {seed Z : Set V} (P : Stage L κ Z seed)
    (done : P.diagram.terminals ⊆ B) (all : P.diagram = P.diagram.realPart G.Adj)
    (S : Set A) (req : ∀ a ∈ S, a.val ∈ seed)
    (free : ∀ i, IsFree (G.induce (L.remainderAt i)) (val ⁻¹' L.ends i) (val ⁻¹' B)) :
    Nonempty (HalfwayLinkage G A B S κ) := by
  let i := P.level
  apply
    P.good.nonempty_halfLinkage _ (fun e => e)
      (fun ⟨_, _, h⟩ => SimpleGraph.Walk.adj_of_infix_support h) _ done S
      (fun a h => P.contains (req a h))
      (Set.subset_union_left.trans (L.wave i).sources_subset_roof) (free i)
      ⟨y '' Iio i, ?_, _, L.wave i, subset_roof⟩
  · intro a b ma mb p
    have ⟨z, h, eq⟩ :=
      (L.mem_componentsMeeting_iff_exists_mem_track (L.root_track ma) { b }).mp
        ⟨ma.left, b, rfl, p⟩
    exact
      Classical.byContradiction
        (fun ne =>
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne)
            (Set.mem_singleton_iff.mp eq ▸ h) (L.root_track mb))
  · intro x y e
    exact ((congrArg (fun D : Diagram V => D.edge x y) all).mp e).right.left
  · exact
      Cardinal.mk_image_le.trans
        (lt_succ_iff.mp
          (((mk_Iio_lt i (ord_cardinalMk (α := I))).trans_eq
                Order.cof_eq_cardinalMk.symm).trans_eq
            cf))
end Ladder
open Set Order Cardinal Ordinal

lemma halfway_all (κ : Cardinal.{z}) (inf : Cardinal.aleph0 ≤ κ)
    (ih : ∀ ν, Cardinal.aleph0 ≤ ν → ν < κ → BatchRepair ν ∧ HalfwayExistence ν)
    (current : BatchRepair κ) : HalfwayExistence κ := by
  intro V G A B free S size
  -- Handle the empty source set before choosing a seed vertex.
  by_cases has : A.Nonempty
  swap
  · have empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp has
    subst A
    let T : Set V := ∅
    let f (a : (∅ : Set V)) := a.val
    let p (a : (∅ : Set V)) : SimpleGraph.Walk G a.val (f a) := .nil
    apply
      halfLinkage_of_roofed_paths (A := ∅) (B := B) (G := G) (S := S) (κ := κ) (L := ∅)
        (T := T) (fun a _ => a.property.elim) (by simp) f p (fun a =>
          a.property.elim) (fun a => a.property.elim)
        (fun a => a.property.elim) (fun a => a.property.elim) (fun a =>
          a.property.elim) (by simp [batchSupport])
        (Set.empty_subset _) _ ⟨∅, by simp, T, ?_, Set.empty_subset _⟩
    · intro _ _ _ _ _ _ _ _ x hx
      exact hx.elim
    · exact
        ⟨val, fun _ => .nil, fun k => k.property.elim, fun k =>
          k.property.elim, fun k => k.property.elim,
          fun k => k.property.elim, fun x hx => by simp at hx⟩
  have ⟨a, ha⟩ := has
  let _ : Nonempty V := ⟨a⟩
  -- Use κ⁺ levels for the ladder and κ stages for the schedule.
  let I := (succ κ).ord.ToType
  let J := κ.ord.ToType
  have cf : cof I = succ κ := (Ordinal.cof_toType _).trans (isRegular_succ inf).cof_ord
  let _ : IsRegularCardinalOrder I :=
    ⟨by
      rw [cf]
      exact (Ordinal.type_toType _).le⟩
  let _ : Nonempty I :=
    mk_ne_zero_iff.mp
      ((mk_ord_toType _).symm ▸ (Cardinal.aleph0_pos.trans (inf.trans_lt (lt_succ κ))).ne')
  let _ : OrderBot I := WellFoundedLT.toOrderBot I
  have card : #J = κ := mk_ord_toType κ
  let _ : Nonempty J := mk_ne_zero_iff.mp (card ▸ (Cardinal.aleph0_pos.trans_le inf).ne')
  have ⟨si, gt⟩ :=
    exists_prod_embedding_gt_fst (I := I) (ord_cardinalMk (α := I))
      (inf.trans ((le_succ κ).trans_eq (cf.symm.trans Order.cof_eq_cardinalMk)))
  let _ : NoMaxOrder I := ⟨fun i => ⟨_, gt i i⟩⟩
  have ⟨sj, gt⟩ :=
    exists_prod_embedding_gt_fst (I := J) (by rw [card, type_toType _]) (card ▸ inf)
  let _ : NoMaxOrder J := ⟨fun j => ⟨_, gt j j⟩⟩
  -- Include all requested sources in a nonempty seed of size at most κ.
  let seed : Set V := { a } ∪ val '' S
  have cap : #seed ≤ κ :=
    mk_union_le_of_bounded inf
      ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton a)).trans inf)
      (Cardinal.mk_image_le.trans ((le_max_right ..).trans_eq size))
  have ⟨y, L, Z, sd, az, fr, _⟩ :=
    Ladder.exists_ambient (I := I) free inf cf seed (cap.trans (le_succ κ))
  have reg :=
    L.noStationaryOmission_of_unhindered free ((inf.trans_lt (lt_succ κ)).trans_eq cf.symm)
  have repair (ν) (hn : Cardinal.aleph0 ≤ ν) (le : ν ≤ κ) :=
    le.eq_or_lt.elim (fun eq => eq ▸ current) (fun lt => (ih ν hn lt).left)
  have prep (C : Set I) (club : IsClub C) : ∃ P : Ladder.Stage L κ Z seed, P.level ∈ C := by
    have ⟨D, src, _, mark, sink, d⟩ :=
      L.exists_initial_blueprint free seed Z
        (Set.union_subset (Set.singleton_subset_iff.mpr ha) (fun _ ⟨k, _, eq⟩ => eq ▸ k.property))
        (fun v (hv : v ∈ seed) => by
          intro x m
          have ⟨i, k, e, h⟩ := m
          exact
            az.tracks v (sd hv)
              ⟨_, ⟨i, k, e, e ▸ (L.path i k).start_mem_support⟩, i, k, e, h⟩)
        _ (L.virtualEdge κ false) (L.virtualEdge κ true)
        (fun _ _ ⟨_, h⟩ => SimpleGraph.Walk.adj_of_infix_support h) (L.popular κ) κ cap
    have ss : seed ⊆ D.vertices := fun x h => (src.ge h).left
    have ⟨j, _, inC, E, g, stable, clean, _, sub, _, sb⟩ :=
      Ladder.extend_stage (L := L) inf cf reg az repair club d (fun x _ => mark x)
        (ss (Or.inl rfl))
    exact ⟨⟨j, E, g, stable, clean, fun x h => sb x h (sink x h), ss.trans sub⟩, inC⟩
  -- The completed diagram supplies the paths for the requested sources.
  have ⟨P, done, all⟩ :=
    Ladder.scheduled_diagram inf cf reg az repair ⟨a, Or.inl rfl⟩ prep (type_toType _) card
  exact L.halfway_from_stage cf P done all S (fun a h => Or.inr ⟨a, h, rfl⟩) fr
end Web.CardinalInduction
end PaperLib.Menger
end

end
