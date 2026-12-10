/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.HoleRouting
import Mathlib.Tactic.Choose

/-!
# Joining diagrams over intervals of a ladder

Part of the proof of the undirected infinite Menger theorem of Aharoni and Berger
(*Inventiones Mathematicae* 176 (2009), 1–62). For the statement see
`PaperLib.SimpleGraph.infiniteMenger` in `InfiniteMatching.InfiniteMenger`.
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

namespace Ladder
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

/-- The paths continue earlier rows outside the cut set to a later stage. -/
structure IsSlice (i j : I) (X : Set V) (Y : Warp G) : Prop where
  starts : Set.range Y.start = L.ends i \ X
  avoids : ∀ l, ∀ x ∈ SimpleGraph.Walk.support (Y.walk l), x ∉ X
  rows :
    ∀ l,
      ∃ (k : L.ends i) (t : L.ends j),
        Y.start l = k.1 ∧
          L.start j t = L.start i k ∧
            (SimpleGraph.Walk.support (L.path j t)) =
              (SimpleGraph.Walk.support (L.path i k)).dropLast ++
                (SimpleGraph.Walk.support (Y.walk l))

private lemma exists_interval_guide {i j : I} (le : i ≤ j) {X : Set V}
    (chg : L.differingTracks i j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X) :
    ∃ Y : Warp G,
      L.IsSlice i j X Y ∧
        Set.range Y.start = L.ends i \ X ∧
          Set.range Y.finish = L.ends j \ X ∧
            (∀ t, ∀ x ∈ SimpleGraph.Walk.support (Y.walk t), x ∉ X) ∧
              ∀ t,
                ∀ x ∈ SimpleGraph.Walk.support (Y.walk t),
                  x ∈ (roofSet G B (L.ends i) \ L.ends i)ᶜ ∩ roofSet G B (L.ends j) := by
  obtain ⟨b, w, h, d⟩ := L.exists_disjoint_path_extensions le
  let K := { t : L.ends i // t.1 ∉ X }
  let Y : Warp G :=
    ⟨K, fun k => k.1.1, _, _, fun k => (h k.1).1, fun a c ne =>
      d (fun e => ne (Subtype.ext e))⟩
  have track (t) (k : L.ends t) : k.1 ∈ L.track (L.start t k) :=
    ⟨t, k, rfl, (L.path t k).end_mem_support⟩
  have ps (k : K) :=
    Classical.byContradiction fun no => k.2 (chg (Or.inl ⟨k.1, no, track i k.1⟩))
  have off (t : K) (x) (m : x ∈ SimpleGraph.Walk.support (w t.1)) : x ∉ X := fun hx =>
    t.2 (close x hx ⟨_, ((h t.1).2.2 x m).1, track i t.1⟩)
  have starts : Set.range Y.start = L.ends i \ X :=
    Set.ext (fun x => ⟨fun ⟨k, e⟩ => e ▸ ⟨k.1.2, k.2⟩, fun m => ⟨⟨⟨x, m.1⟩, m.2⟩, rfl⟩⟩)
  refine
    ⟨Y,
      ⟨starts, off,
        (fun (l : K) => by
          obtain ⟨t, _, same, eq⟩ := (h l.1).2.1 (ps l)
          refine ⟨l.1, t, rfl, same, ?_⟩
          change _ = _ ++ (SimpleGraph.Walk.support (w l.1))
          conv_rhs => rw [← (w l.1).cons_tail_support]
          rw [eq, ← List.singleton_append, ← List.append_assoc,
            (L.path i l.1).dropLast_support_concat])⟩,
      starts, ?_, off, ?_⟩
  swap
  · intro t x hx
    grind (splits := 3)
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨t, eq, _, _⟩ := (h k.1).2.1 (ps k)
    exact ⟨show b k.1 ∈ L.ends j from eq ▸ t.2, off k _ (w k.1).end_mem_support⟩
  · rintro ⟨mem, out⟩
    let t : L.ends j := ⟨x, mem⟩
    obtain ⟨k, eq⟩ :=
      (Classical.byContradiction fun no => out (chg (Or.inr ⟨t, no, track j t⟩)))
    have notin : k.1 ∉ X := fun hit => out (close _ hit ⟨_, eq ▸ track i k, track j t⟩)
    obtain ⟨v, atV, same, _⟩ := (h k).2.1 ⟨t, eq.symm⟩
    have ident : v = t :=
      Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (L.disjoint j ne) (L.path j v).start_mem_support
          (by
            rw [same.trans eq]
            exact (L.path j t).start_mem_support)
    exact ⟨⟨k, notin⟩, atV.trans (congrArg val ident)⟩

private lemma exists_interval_routing {i j : I} (le : i ≤ j) {X : Set V}
    (chg : L.differingTracks i j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (W : Warp G)
    (src : Set.range W.start = L.ends i) (sink : Set.range W.finish ⊆ L.ends j) :
    ∃ (Y : Warp G) (H : Warp.HoleRouting W Y X),
      L.IsSlice i j X Y ∧
        Set.range Y.start = L.ends i \ X ∧
          Set.range Y.finish = L.ends j \ X ∧
            (∀ a : W.holeSources Y X, a.1.1 ∈ X) ∧
              (∀ a n, (H.trace a).size = some n → (H.trace a).junction n ∈ X) ∧
                H.diagram.vertices ⊆ X := by
  have ⟨Y, slice, ys, yt, avoid, _⟩ := L.exists_interval_guide le chg close
  have ⟨H⟩ :=
    Warp.nonempty_holeRouting (W := W) (Y := Y) (X := X) (fun _ m => (ys.le m).1)
      (fun _ m => src.ge m.1) (fun _ m => Or.inr (src.le m)) (fun _ m => Or.inr (sink m))
      (fun t x (mem : x ∈ SimpleGraph.Walk.support (Y.walk t)) (hx : x ∈ L.ends i) =>
        by
        have ⟨u, e⟩ := ys.ge (And.intro hx (avoid t x mem))
        exact
          e.symm.trans
            (congrArg Y.start
              (Classical.byContradiction fun ne =>
                Set.disjoint_left.mp (Y.disjoint ne) (Y.walk u).start_mem_support
                  (e ▸ mem))))
      (fun t x (mem : x ∈ SimpleGraph.Walk.support (Y.walk t)) (hx : x ∈ L.ends j) =>
        by
        have ⟨u, e⟩ := yt.ge (And.intro hx (avoid t x mem))
        exact
          e.symm.trans
            (congrArg Y.finish
              (Classical.byContradiction fun ne =>
                Set.disjoint_left.mp (Y.disjoint ne) (Y.walk u).end_mem_support (e ▸ mem))))
  have ends (a n) (sz : (H.trace a).size = some n) : (H.trace a).junction n ∈ X := by
    by_contra no
    have ⟨⟨z, h, eq⟩, off⟩ := H.finish a n sz
    have ⟨u, e⟩ :=
      yt.ge (And.intro (sink (Warp.splitAtHoles_finish_outside h (eq ▸ no))) (eq ▸ no))
    exact off ⟨⟨u, avoid u⟩, e.trans eq ▸ (Y.walk u).end_mem_support⟩
  refine
    ⟨Y, H, slice, ys, yt,
      (fun (a : W.holeSources Y X) => by
        by_contra no
        have ⟨m, tag⟩ := Warp.splitAtHoles_start_outside a.2.1 no
        have ⟨u, e⟩ := ys.ge (And.intro (src.le m) no)
        exact a.2.2 ⟨⟨u, avoid u⟩, Prod.ext e tag.symm⟩),
      ends, ?_⟩
  rintro x ⟨r, start, p⟩
  rcases p.cases_tail with rfl | ⟨_, _, e⟩
  · exact start.1
  · rcases e with kept | ⟨a, n, sz, _, eq⟩
    · exact kept.2.2
    · exact eq ▸ ends a n sz
end Ladder

namespace SwitchData
variable {W Y : Warp G} (Q : SwitchData W Y)

private lemma retained_edge {x y} (e : Q.retained x y) : Y.edge x y := by
  have ⟨i, n, h, k, _⟩ := e
  have lt := (List.getElem?_eq_some_iff.mp k).1
  rw [SimpleGraph.Walk.length_support] at lt
  exact
    Warp.edge_iff_getVert.mpr
      ⟨i, n, by omega,
        Option.some.inj (((Y.walk i).getVert_eq_support_getElem? (by omega)).trans h),
        Option.some.inj (((Y.walk i).getVert_eq_support_getElem? (by omega)).trans k)⟩

private lemma not_retained_of_forward_out {x y z} (a : Q.forward x y) (b : Q.retained x z) :
    False := by
  have ⟨_, _, h, _, c⟩ := b
  have d := Q.source_bounds a h
  omega

private lemma not_retained_of_forward_in
    {x y z} (a : Q.forward y x) (b : Q.retained z x) : False := by
  have ⟨_, _, _, h, c⟩ := b
  have d := Q.target_bounds a h
  omega

private lemma next {x y z} (e : Q.splicedEdge x y) (f : Q.splicedEdge x z) : y = z := by
  rcases e with e | e <;> rcases f with f | f
  · exact Warp.edge_right_unique (Q.forward_edge e) (Q.forward_edge f)
  · exact (Q.not_retained_of_forward_out e f).elim
  · exact (Q.not_retained_of_forward_out f e).elim
  · exact Warp.edge_right_unique (Q.retained_edge e) (Q.retained_edge f)

private lemma prev {x y z} (e : Q.splicedEdge y x) (f : Q.splicedEdge z x) : y = z := by
  rcases e with e | e <;> rcases f with f | f
  · exact Warp.edge_left_unique (Q.forward_edge e) (Q.forward_edge f)
  · exact (Q.not_retained_of_forward_in e f).elim
  · exact (Q.not_retained_of_forward_in f e).elim
  · exact Warp.edge_left_unique (Q.retained_edge e) (Q.retained_edge f)

private lemma finite_phases {P R S : VertexRelation V} {locked : V → Prop}
    (finiteP : ∀ f : ℕ → V, (∀ n, P (f n) (f (n + 1))) → False)
    (finiteR : ∀ f : ℕ → V, (∀ n, R (f n) (f (n + 1))) → False)
    (pieces : ∀ {x y}, S x y → P x y ∨ R x y)
    (lock : ∀ {x y}, locked x → S x y → locked y ∧ R x y)
    (turn : ∀ {x y z}, P x y → S y z → ¬P y z → locked z) (f : ℕ → V)
    (edges : ∀ n, S (f n) (f (n + 1))) : False := by
  have free (n) : ¬locked (f n) := by
    intro h
    have later (k : ℕ) : locked (f (n + k)) := by
      induction k with
      | zero => exact h
      | succ k ih => exact (lock ih (edges _)).1
    exact finiteR _ (fun k => (lock (later k) (edges _)).2)
  by_cases some : ∃ n, P (f n) (f (n + 1))
  · have ⟨n, h⟩ := some
    apply finiteP (fun k => f (n + k))
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact Classical.byContradiction fun no => free _ (turn ih (edges _) no)
  · exact finiteR f (fun n => (pieces (edges n)).resolve_left (fun p => some ⟨n, p⟩))

private lemma finite_forward (f : ℕ → V) (p : ∀ n, Q.splicedEdge (f n) (f (n + 1))) : False := by
  apply
    finite_phases (P := Q.forward) (R := Y.edge) (locked := Q.onSuffix)
      (fun a h => W.no_infinite_edge_chain a (fun n => Q.forward_edge (h n)))
      Y.no_infinite_edge_chain (fun e => e.imp_right Q.retained_edge) _ _ f p
  · intro x y h e
    refine ⟨Q.onSuffix_of_splicedEdge h e, ?_⟩
    rcases e with a | b
    · have ⟨_, _, k, le⟩ := h
      exact ((Q.source_bounds a k).2.not_ge le).elim
    · exact Q.retained_edge b
  · intro x y z e f n
    obtain ⟨i, k, atY, az, lt | le⟩ := f.resolve_left n
    · exact (lt.not_ge (Q.target_bounds e atY).1.le).elim
    · exact ⟨i, k + 1, az, le.trans (Nat.le_succ _)⟩

private lemma finite_backward (f : ℕ → V) (p : ∀ n, Q.splicedEdge (f (n + 1)) (f n)) : False := by
  let locked (x : V) := ∃ i k, Y.vertexAt i k x ∧ k ≤ Q.lo i
  apply
    finite_phases (P := fun x y => Q.forward y x) (R := fun x y => Y.edge y x) (S :=
      fun x y => Q.splicedEdge y x) (locked := locked)
      (fun a h => no_infinite_reverse_edge_chain W a (fun n => Q.forward_edge (h n)))
      (no_infinite_reverse_edge_chain Y) (fun e => e.imp_right Q.retained_edge) _ _ f p
  · intro x y h e
    have ⟨i, k, atX, le⟩ := h
    rcases e with a | a
    · exact ((Q.target_bounds a atX).1.not_ge le).elim
    · refine ⟨?_, Q.retained_edge a⟩
      have ⟨j, n, atY, h, _⟩ := a
      obtain ⟨rfl, rfl⟩ := Y.vertexAt_unique atX h
      exact ⟨_, n, atY, (Nat.le_succ _).trans le⟩
  · intro x y z e f n
    obtain ⟨i, k, az, atY, lt | le⟩ := f.resolve_left n
    · exact ⟨i, k, az, lt.le⟩
    · have d := (Q.source_bounds e atY).2
      omega
end SwitchData

namespace AlternatingPath
variable {W Y : Warp G} (Q : AlternatingPath W Y)

/-- The diagram uses the edges left by switching along the alternating trace. -/
@[expose] def switched : Diagram V :=
  ⟨Y.vertices ∪
      {x | x = Q.junction 0 ∨ ∃ j, Q.liveAt j ∧ x ∈ SimpleGraph.Walk.support (Q.link j)},
    (fun x => {y | Q.splicedEdge x y}), fun _ => Set.univ⟩

lemma switched_isWarp (s : Q.SafeIntervals) : Q.switched.IsWarp := by
  refine
    ⟨?_, fun e f =>
      s.toReplacement.next (s.splicedEdge_iff_toReplacement.1 e)
        (s.splicedEdge_iff_toReplacement.1 f),
      fun e f =>
      s.toReplacement.prev (s.splicedEdge_iff_toReplacement.1 e)
        (s.splicedEdge_iff_toReplacement.1 f),
      ?_⟩
  · intro x y e
    rcases e with ⟨j, live, _, h⟩ | ⟨i, n, a, b, _⟩
    · exact
        ⟨Or.inr (Or.inr ⟨j, live, h.subset (by simp)⟩),
          Or.inr (Or.inr ⟨j, live, h.subset (by simp)⟩)⟩
    · exact ⟨Or.inl ⟨i, List.mem_of_getElem? a⟩, Or.inl ⟨i, List.mem_of_getElem? b⟩⟩
  · exact
      wellFounded_iff_isEmpty_descending_chain.2
        ⟨fun ⟨f, h⟩ =>
          s.toReplacement.finite_backward f
            (fun n => s.splicedEdge_iff_toReplacement.1 (h n))⟩

lemma switched_terminates (s : Q.SafeIntervals) :
    WellFounded (fun x y => Q.switched.edge y x) :=
  wellFounded_iff_isEmpty_descending_chain.2
    ⟨fun ⟨f, h⟩ =>
      s.toReplacement.finite_forward f (fun n => s.splicedEdge_iff_toReplacement.1 (h n))⟩

/-- The ends comprise the start and the final vertex when the trace is finite. -/
@[expose] def ends : Set V :=
  {x | x = Q.junction 0 ∨ ∃ n, Q.size = some n ∧ x = Q.junction n}

/-- The vertex set includes the start and all vertices on active links. -/
@[expose] def vertices : Set V :=
  {x | x = Q.junction 0 ∨ ∃ j, Q.liveAt j ∧ x ∈ SimpleGraph.Walk.support (Q.link j)}

/-- Removing the ends from the vertex set gives the interior of the trace. -/
@[expose] def interior :=
  Q.vertices \ Q.ends
end AlternatingPath

namespace Warp.HoleRouting
open Relation
variable {W Y : Warp G} {X : Set V} (H : HoleRouting W Y X)

lemma disjoint_interior (a) : Disjoint (H.trace a).interior X := by
  apply Set.disjoint_left.mpr
  rintro x ⟨h, notEnd⟩ hit
  rcases h with eq | ⟨j, live, mem⟩
  · exact notEnd (Or.inl eq)
  · exact notEnd (H.boundary a j live x mem hit)

lemma trace_leaves (a) (hit : a.1.1 ∈ X) : ¬(H.trace a).vertices ⊆ X := by
  let q := H.trace a
  have go (k) (sz : q.size = some k) : 0 < k :=
    Nat.pos_of_ne_zero (fun eq => H.live a hit (eq ▸ sz))
  have ⟨i, link⟩ :=
    q.forward_infix 0 go
      (by
        cases h : q.backward 0 with
        | false => rfl
        | true =>
          have ⟨i, m⟩ := q.reverse_infix 0 go h
          have atS : q.junction 0 ∈ SimpleGraph.Walk.support (q.link 0).reverse := by simp
          exact (H.off a (H.start a ▸ ⟨i, m.subset atS⟩)).elim)
  have pos : 0 < (q.link 0).length := by
    by_contra! h
    exact
      q.ne_next 0 go
        (SimpleGraph.Walk.exists_length_eq_zero_iff.1 ⟨_, Nat.eq_zero_of_le_zero h⟩)
  let p := q.link 0
  have one : 1 < (SimpleGraph.Walk.support p).length := by
    dsimp only [p]
    rw [SimpleGraph.Walk.length_support]
    omega
  have first : (SimpleGraph.Walk.support p)[0] = a.1.1 := by
    simpa only [Walk.support_getElem_zero] using H.start a
  intro sub
  have inX : (SimpleGraph.Walk.support p)[1] ∈ X :=
    sub (Or.inr ⟨0, go, List.getElem_mem ..⟩)
  exact
    not_kept_of_split_start a.2.1
      ⟨first ▸
          ⟨i,
            (AlternatingPath.pair_getElem_isInfix (s := SimpleGraph.Walk.support p) (k := 0)
                  one).trans
              link⟩,
        hit, inX⟩

lemma hole_row (a : W.holeSources Y X) (hit : a.1.1 ∈ X) :
    ∃ k : W.Index,
      a.1.1 ∈ SimpleGraph.Walk.support (W.walk k) ∧
        (∃ u ∈ SimpleGraph.Walk.support (W.walk k), u ∉ X) ∧ ∃ v, W.edge a.1.1 v := by
  have ⟨r, m⟩ := a.2.1
  have eq : (W.walk r.index).getVert r.lo = a.1.1 := congrArg Prod.fst m
  have ⟨k, l, b, out⟩ := r.outside
  have lt : r.lo < r.hi := by
    by_contra! le
    exact out ((show k = r.lo by omega) ▸ eq ▸ hit)
  exact
    ⟨r.index, eq ▸ (W.walk r.index).getVert_mem_support _,
      ⟨_, (W.walk r.index).getVert_mem_support k, out⟩, _,
      edge_iff_getVert.2 ⟨_, r.lo, lt.trans_le r.bound, eq, rfl⟩⟩

private lemma not_edge_of_terminal {x} (hit : x ∈ X) (tm : x ∈ Set.range W.finish) {v}
    (e : H.edge x v) : False := by
  rcases e with e | ⟨a, _, _, eq, _⟩
  · exact (mem_range_finish_iff.1 tm).2 ⟨_, e.1⟩
  have ⟨_, _, _, out⟩ := hole_row a (eq ▸ hit)
  exact (mem_range_finish_iff.1 tm).2 (eq ▸ out)

private lemma serves (i : W.Index) (inside : ∀ x ∈ SimpleGraph.Walk.support (W.walk i), x ∈ X) :
    W.start i ∈ (H.diagram.realPart W.edge).componentsMeeting {W.finish i} := by
  have root : W.start i ∈ H.reached :=
    ⟨_, ⟨inside _ (W.walk i).start_mem_support, ⟨i, rfl⟩⟩, .refl⟩
  have path (k) (le : k ≤ (W.walk i).length) :
    (W.walk i).getVert k ∈ H.reached ∧
      EqvGen (H.diagram.realPart W.edge).edge (W.start i) ((W.walk i).getVert k) := by
    induction k with
    | zero =>
      simpa using
        And.intro root (EqvGen.refl (r := (H.diagram.realPart W.edge).edge) (W.start i))
    | succ k ih =>
      have ⟨old, walk⟩ := ih (Nat.le_of_succ_le le)
      have kept : W.kept X ((W.walk i).getVert k) ((W.walk i).getVert (k + 1)) :=
        ⟨edge_iff_getVert.2 ⟨i, k, le, rfl, rfl⟩,
          inside _ ((W.walk i).getVert_mem_support _),
          inside _ ((W.walk i).getVert_mem_support _)⟩
      exact
        ⟨H.reaches old (Or.inl kept),
          .trans _ _ _ walk (.rel _ _ ⟨⟨old, Or.inl kept⟩, kept, kept.1⟩)⟩
  refine ⟨root, _, Set.mem_singleton _, ?_⟩
  simpa using (path _ le_rfl).2
end Warp.HoleRouting

namespace Diagram
open Relation
variable {D R : Diagram V}

/-- Take the union of the diagrams and retain each edge marked in either one. -/
@[expose] def joined (D R : Diagram V) : Diagram V :=
  ⟨D.vertices ∪ R.vertices, fun x => {y | D.edge x y ∨ R.edge x y},
    fun x => {y | (D.edge x y ∧ D.real x y) ∨ (R.edge x y ∧ R.real x y)}⟩
variable (d : D.IsWarp) (r : R.IsWarp)
  (meet : D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources)

include d r meet

lemma separate_out {x y z} (e : D.edge x y) (f : R.edge x z) : False :=
  (meet ⟨(d.incident e).1, (r.incident f).1⟩).1.2 _ e

private lemma separate_in {x y z} (e : D.edge y x) (f : R.edge z x) : False :=
  (meet ⟨(d.incident e).2, (r.incident f).2⟩).2.2 _ f

lemma joined_isWarp : (D.joined R).IsWarp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y (e | e)
    · exact ⟨Or.inl (d.incident e).1, Or.inl (d.incident e).2⟩
    · exact ⟨Or.inr (r.incident e).1, Or.inr (r.incident e).2⟩
  · rintro x y z (e | e) (f | f)
    · exact d.next e f
    · grind [separate_out]
    · grind [separate_out]
    · exact r.next e f
  · rintro x y z (e | e) (f | f)
    · exact d.prev e f
    · grind [separate_in]
    · grind [separate_in]
    · exact r.prev e f
  · have left (x) (hx : x ∈ D.vertices) : Acc (D.joined R).edge x := by
      induction x using d.wellFounded.induction with
      | h x ih =>
        constructor
        rintro y (e | e)
        · exact ih y e (d.incident e).1
        · exact ((meet ⟨hx, (r.incident e).2⟩).2.2 y e).elim
    constructor
    intro x
    induction x using r.wellFounded.induction with
    | h x ih => exact .intro _ (fun y e => e.elim (fun f => left y (d.incident f).1) (ih y))

lemma joined_extension {real : VertexRelation V}
    (served :
      ∀ x ∈ D.terminals,
        x ∈ R.vertices → (∃ y, R.edge x y) → x ∈ (R.realPart real).componentsMeeting B) :
    Extension real A B D (D.joined R) := by
  refine
    ⟨fun _ h => Or.inl h, fun _ _ e => ⟨Or.inl e.1, Or.inl ⟨e.1, e.2.1⟩, e.2.2⟩, ?_, ?_⟩
  · intro x hx
    by_cases left : ∃ y, D.edge x y
    · have ⟨y, e⟩ := left
      refine Or.inr (Or.inl ⟨y, e, Or.inl e, fun tag => Or.inl ⟨e, tag⟩, ?_⟩)
      exact fun tag => tag.elim And.right (fun f => (separate_out d r meet e f.1).elim)
    have term : x ∈ D.terminals := ⟨hx, fun y e => left ⟨y, e⟩⟩
    by_cases next : ∃ y, R.edge x y
    · have ⟨_, b, hb, p⟩ := served x term (r.incident next.choose_spec).1 next
      exact
        Or.inr
          (Or.inr
            ⟨Or.inl hx, b, hb,
              EqvGen.mono (fun _ _ e => ⟨Or.inr e.1, Or.inr ⟨e.1, e.2.1⟩, e.2.2⟩) _ _ p⟩)
    · exact Or.inl ⟨term, Or.inl hx, fun y e => e.elim (term.2 y) (fun f => next ⟨y, f⟩)⟩
  · intro y hy x e
    rcases e with old | new
    · exact Or.inl ⟨x, old, Or.inl (Or.inl old)⟩
    · exact ((meet ⟨hy, (r.incident new).2⟩).2.2 x new).elim

lemma joined_rays {strong : VertexRelation V}
    (old :
      ∀ p : ℕ ↪ V,
        (∀ k, D.edge (p k) (p (k + 1))) →
          ∀ n, ∃ k ≥ n, strong (p k) (p (k + 1)) ∧ ¬D.real (p k) (p (k + 1)))
    (new :
      ∀ p : ℕ ↪ V,
        (∀ k, R.edge (p k) (p (k + 1))) →
          ∀ n, ∃ k ≥ n, strong (p k) (p (k + 1)) ∧ ¬R.real (p k) (p (k + 1)))
    (p : ℕ ↪ V) (edges : ∀ k, (D.joined R).edge (p k) (p (k + 1))) :
    ∀ n, ∃ k ≥ n, strong (p k) (p (k + 1)) ∧ ¬(D.joined R).real (p k) (p (k + 1)) := by
  by_cases hit : ∃ k, p k ∈ R.vertices
  · have ⟨k, hk⟩ := hit
    have step {n} (h : p n ∈ R.vertices) : R.edge (p n) (p (n + 1)) := by
      rcases edges n with e | e
      · exact ((meet ⟨(d.incident e).1, h⟩).1.2 _ e).elim
      · exact e
    have inside (j : ℕ) : p (k + j) ∈ R.vertices := by
      induction j with
      | zero => exact hk
      | succ j ih => exact (r.incident (step ih)).2
    intro n
    have ⟨j, le, s, b⟩ :=
      new ⟨fun j => p (k + j), fun _ _ eq => Nat.add_left_cancel (p.injective eq)⟩
        (fun j => step (inside j)) n
    exact
      ⟨k + j, by omega, s, fun mark =>
        mark.elim (fun f => separate_out d r meet f.1 (step (inside j))) (fun f => b f.2)⟩
  · have w (n) := (edges n).resolve_right (fun e => hit ⟨n, (r.incident e).1⟩)
    intro n
    have ⟨k, le, s, b⟩ := old p w n
    exact
      ⟨k, le, s, fun mark =>
        mark.elim (fun f => b f.2) (fun f => hit ⟨k, (r.incident f.1).1⟩)⟩
end Diagram

namespace Ladder
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

private lemma exists_interval_blueprint {i j : I} (le : i ≤ j) {X Z : Set V} {κ : Cardinal.{z}}
    (changes : L.differingTracks i j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X)
    (small : Cardinal.mk X ≤ κ) (inside : X ⊆ Z ∩ roofSet G B (L.ends j))
    (stable : X ∩ L.ends j ⊆ eventualSet L.ends) (W : Warp G)
    (src : Set.range W.start = L.ends i) (sink : Set.range W.finish ⊆ L.ends j) :
    ∃ (Y : Warp G) (H : Warp.HoleRouting W Y X),
      L.IsSlice i j X Y ∧
        H.diagram.IsBlueprint L.trackDiagram W.edge H.connector H.strong (X ∩ L.ends i) B
            (L.ends j) Z {x | ∃ a : W.holeSources Y X, a.1.1 = x ∧ (H.trace a).size = none}
            G κ ∧
          H.diagram.terminalsIn (L.ends j) (eventualSet L.ends) ∧
            H.diagram.vertices ⊆ X ∧
              (∀ a : W.holeSources Y X, a.1.1 ∈ X) ∧
                (∀ a n, (H.trace a).size = some n → (H.trace a).junction n ∈ X) ∧
                  ∀ k : W.Index,
                    (∀ x ∈ SimpleGraph.Walk.support (W.walk k), x ∈ X) →
                      W.finish k ∈ B →
                        W.start k ∈ (H.diagram.realPart W.edge).componentsMeeting B := by
  have ⟨Y, H, slice, _, _, starts, ends, sub⟩ :=
    L.exists_interval_routing le changes close W src sink
  refine
    ⟨Y, H, slice,
      ⟨H.diagram_isWarp, ?_, fun _ m => (inside (sub m)).2, fun _ m =>
        Or.inl ((H.diagram_sources.trans (congrArg (X ∩ ·) src)).ge m), fun _ m =>
        (inside (sub m)).1,
        (Cardinal.mk_le_mk_of_subset
              (show H.diagram.sources ⊆ X from fun x h => sub h.1)).trans
          small,
        H.diagram_rays, ?_⟩,
      fun _ m => stable ⟨sub m.1.1, m.2⟩, sub, starts, ends, ?_⟩
  · intro x y e
    exact ⟨And.left, fun n => e.2.resolve_left n⟩
  · intro x m
    exact (H.mem_diagram_terminals m).elim (fun h => Or.inr (sink h)) Or.inl
  · intro k on hb
    have ⟨h, b, eq, p⟩ := H.serves k on
    exact ⟨h, b, Set.mem_singleton_iff.1 eq ▸ hb, p⟩
open Set Cardinal

/-- The slab is the later roof with the strict interior of the earlier roof removed. -/
@[expose] def slab (i j : I) : Set V :=
  (roofSet G B (L.ends i) \ L.ends i)ᶜ ∩ roofSet G B (L.ends j)

private lemma slab_free_after {i j : I} (le : i ≤ j) {P : Set V} (roof : P ⊆ roofSet G B (L.ends j))
    (free :
      let U := ((roofSet G B (L.ends i) \ L.ends i) ∪ P)ᶜ
      IsFree (G.induce U) (val ⁻¹' L.ends i) (val ⁻¹' B)) :
    let D := L.slab i j \ P
    IsFree (G.induce D) (val ⁻¹' L.ends i) (val ⁻¹' L.ends j) := by
  let F := (roofSet G B (L.ends i) \ L.ends i) ∪ P
  let U := Fᶜ
  let H := G.induce U
  let T : Set U := val ⁻¹' L.ends j
  let D := L.slab i j \ P
  have eq (u : U) :=
    mem_roof_delete_iff (Set.union_subset (Set.sdiff_subset.trans (L.mono le)) roof) u
  let e : D ≃ roofSet H (val ⁻¹' B) T :=
    { toFun := fun d =>
        let u : U := ⟨d.1, fun h => h.elim d.2.1.1 d.2.2⟩;
        ⟨u, (eq u).2 d.2.1.2⟩
      invFun := fun v =>
        ⟨v.1.1, ⟨fun h => v.1.2 (Or.inl h), (eq _).1 v.2⟩, fun h => v.1.2 (Or.inr h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact
    (free.restrict_to_roof (T := T)
          (fun u h => (eq u).2 (L.mono le (subset_roof h)))).preimage_iso
      ⟨e, Iff.rfl⟩

open scoped Classical in
private lemma exists_prescribed_interval {i j : I} (le : i ≤ j) {X : Set V} {κ : Cardinal.{z}}
    (inf : Cardinal.aleph0 ≤ κ) (changes : L.differingTracks i j ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (small : #X ≤ κ)
    (repair : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν) {z b : V}
    (hz : z ∈ L.ends i) (hb : b ∈ L.ends j) (p : SimpleGraph.Walk G z b) (simple : p.IsPath)
    (on : ∀ x ∈ SimpleGraph.Walk.support p, x ∈ X ∩ L.slab i j)
    (only : ∀ x ∈ SimpleGraph.Walk.support p, x ∈ L.ends i → x = z)
    (free :
      let U := ((roofSet G B (L.ends i) \ L.ends i) ∪ {x | x ∈ SimpleGraph.Walk.support p})ᶜ
      IsFree (G.induce U) (val ⁻¹' L.ends i) (val ⁻¹' B)) :
    ∃ W : Warp G,
      Set.range W.start = L.ends i ∧
        Set.range W.finish ⊆ L.ends j ∧
          ((L.ends i ∩ L.ends j) \ { z } ⊆ Set.range W.finish) ∧
            (∀ k,
                (∃ u ∈ SimpleGraph.Walk.support (W.walk k), u ∉ X) →
                  ∀ x ∈ SimpleGraph.Walk.support (W.walk k),
                    x ∈ L.ends j → x = W.finish k) ∧
              (∀ k, ∀ x ∈ SimpleGraph.Walk.support (W.walk k), x ∈ L.slab i j) ∧
                ∃ k,
                  W.start k = z ∧
                    W.finish k = b ∧
                      (SimpleGraph.Walk.support (W.walk k)) = SimpleGraph.Walk.support p := by
  have ⟨Y, _, ys, yt, out, sl⟩ := L.exists_interval_guide le changes close
  let D := L.slab i j \ {x | x ∈ SimpleGraph.Walk.support p}
  let C : Set D := val ⁻¹' L.ends i
  let T : Set D := val ⁻¹' L.ends j
  let S : Set C := {a | a.1.1 ∈ X}
  let O := C \ val '' S
  have rows (a : O) : ∃ k : Y.Index, Y.start k = a.1.1 := by
    exact ys.ge ⟨a.2.1, fun hit => a.2.2 ⟨⟨a.1, a.2.1⟩, hit, rfl⟩⟩
  let ix (a : O) := (rows a).choose
  have ie (a : O) := (rows a).choose_spec
  have ij : Function.Injective ix := fun a c eq =>
    Subtype.ext (Subtype.ext ((ie a).symm.trans ((congrArg Y.start eq).trans (ie c))))
  have fits (k) (x) (m : x ∈ SimpleGraph.Walk.support (Y.walk k)) : x ∈ D :=
    ⟨sl k x m, fun h => out k x m (on x h).1⟩
  let q (a : O) := ((Y.walk (ix a)).induce D (fits (ix a))).copy (Subtype.ext (ie a)) rfl
  have sub (a : O) {x : D} (m : x ∈ SimpleGraph.Walk.support (q a)) :
    x.1 ∈ SimpleGraph.Walk.support (Y.walk (ix a)) := by
    change x ∈ SimpleGraph.Walk.support (Walk.copy _ _ _) at m
    rw [SimpleGraph.Walk.support_copy] at m
    exact val_mem_support_of_mem_induce m
  have ⟨t, w, ends, dis⟩ :=
    repair (max Cardinal.aleph0 (#S)) (le_max_left ..)
      (max_le inf
        ((Cardinal.mk_le_of_injective (f := fun a : S => (⟨a.1.1.1, a.2⟩ : X))
              (fun _ _ eq =>
                Subtype.ext
                  (Subtype.ext (Subtype.ext (congrArg (fun v : X => v.1) eq))))).trans
          small))
      D _ C T (L.slab_free_after le (fun x h => (on x h).2.2) free) S rfl
      (⟨fun (a : O) => ⟨Y.finish (ix a), fits _ _ (Y.walk _).end_mem_support⟩, q, fun a =>
        (yt.le ⟨ix a, rfl⟩).1, fun a c ne =>
        Set.disjoint_left.mpr fun _ h k =>
          Set.disjoint_left.mp (Y.disjoint (fun eq => ne (ij eq))) (sub a h) (sub c k)⟩)
  let f : G.induce D ↪g G := SimpleGraph.Embedding.induce _
  choose tip target hit first using
    (fun (a : C) =>
      exists_first_hit_takeUntil (C := T) (w a).toPath.1
        ⟨_, (w a).toPath.1.end_mem_support, ends a⟩)
  let q' (a : C) := (w a).toPath.1.takeUntil _ (hit a)
  let paths (a : C) : SimpleGraph.Walk G a.1.1 (tip a).1 := (q' a).map f.toHom
  have proj (a : C) {x} (m : x ∈ SimpleGraph.Walk.support (paths a)) :
    ∃ v : D, v ∈ SimpleGraph.Walk.support (q' a) ∧ v.1 = x := by
    change x ∈ SimpleGraph.Walk.support (Walk.map _ _) at m
    rw [SimpleGraph.Walk.support_map, List.mem_map] at m
    obtain ⟨v, h, rfl⟩ := m
    exact ⟨v, h, rfl⟩
  have inR (a : C) {x} (m : x ∈ SimpleGraph.Walk.support (paths a)) :
    ∃ v : D, v ∈ SimpleGraph.Walk.support (w a) ∧ v.1 = x := by
    obtain ⟨v, h, rfl⟩ := proj a m
    exact
      ⟨v,
        (w a).support_toPath_subset_support
          ((w a).toPath.1.support_takeUntil_subset_support _ h),
        rfl⟩
  let s : Option C → V := fun
    | none => z
    | some a => a.1.1
  let rows' :
    (k : Option C) →
      SimpleGraph.Walk G (s k)
        ((fun
            | none => b
            | some a => (tip a).1)
          k) :=
    fun
    | none => p
    | some a => paths a
  let W : Warp G :=
    ⟨_, s, _, rows', by
      rintro (_ | a)
      · exact simple
      · exact ((w a).toPath.2.takeUntil (hit a)).map f.injective,
      by
      rintro (_ | a) (_ | c) ne <;> apply Set.disjoint_left.mpr <;> intro x h k
      · exact ne rfl
      · grind
      · grind
      · have ⟨v, m, ev⟩ := inR a h
        have ⟨u, n, eu⟩ := inR c k
        have same : u = v := Subtype.ext (eu.trans ev.symm)
        exact Set.disjoint_left.mp (dis (fun e => ne (congrArg some e))) m (same ▸ n)⟩
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, none, rfl, rfl, rfl⟩
  · ext x
    constructor
    · grind
    · intro m
      by_cases onP : x ∈ SimpleGraph.Walk.support p
      · exact ⟨none, (only x onP m).symm⟩
      · exact ⟨some ⟨⟨x, ⟨⟨fun h => h.2 m, L.mono le (subset_roof m)⟩, onP⟩⟩, m⟩, rfl⟩
  · rintro _ ⟨(_ | a), rfl⟩
    · exact hb
    · exact target a
  · rintro x ⟨⟨old, top⟩, ne⟩
    let a : C :=
      ⟨⟨x, ⟨⟨fun h => h.2 old, subset_roof top⟩, fun m => ne (only x m old : x = z)⟩⟩, old⟩
    exact ⟨some a, congrArg val (first a _ (q' a).start_mem_support top).symm⟩
  · rintro (_ | a) ⟨u, hu, no⟩ x m top
    · exact (no (on u hu).1).elim
    · obtain ⟨d, h, rfl⟩ := proj a m
      exact congrArg val (first a d h top)
  · rintro (_ | a) x h
    · exact (on x h).2
    · grind
end Ladder

namespace Diagram
open Set Relation
variable {D E : Diagram V}

/-- Keep the part of the diagram reachable from the specified initial vertices. -/
@[expose] def fromRoots (D : Diagram V) (S : Set V) : Diagram V :=
  let keep : Set V := {x | ∃ s ∈ D.sources ∩ S, Relation.ReflTransGen D.edge s x}
  ⟨keep, fun x => {y | x ∈ keep ∧ D.edge x y}, D.realSuccessors⟩

lemma fromRoots_vertices_subset {S : Set V} (d : D.IsWarp) :
    (D.fromRoots S).vertices ⊆ D.vertices := by
  rintro x ⟨s, m, p⟩
  rcases p.cases_tail with rfl | ⟨_, _, e⟩
  · exact m.1.1
  · exact (d.incident e).2

lemma fromRoots_isWarp (S : Set V) (d : D.IsWarp) : (D.fromRoots S).IsWarp := by
  refine
    ⟨?_, fun e f => d.next e.2 f.2, fun e f => d.prev e.2 f.2,
      Subrelation.wf (fun e => e.2) d.wellFounded⟩
  rintro x y ⟨⟨s, m, p⟩, e⟩
  exact ⟨⟨s, m, p⟩, s, m, p.tail e⟩

private lemma fromRoots_at_initial {S : Set V} {x} (old : x ∈ D.sources)
    (mem : x ∈ (D.fromRoots S).vertices) : x ∈ S ∧ x ∈ (D.fromRoots S).sources := by
  have ⟨s, m, p⟩ := mem
  rcases p.cases_tail with rfl | ⟨y, _, e⟩
  · exact ⟨m.2, ⟨_, m, .refl⟩, fun y e => old.2 y e.2⟩
  · exact (old.2 y e).elim

lemma fromRoots_terminals_subset {S : Set V} (d : D.IsWarp) :
    (D.fromRoots S).terminals ⊆ D.terminals := fun _ m =>
  ⟨fromRoots_vertices_subset d m.1, fun y e => m.2 y ⟨m.1, e⟩⟩
end Diagram

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V} {L : Ladder G A B y}

lemma attach_interval {X : Set V} {i j : I} {W Y : Warp G} (H : Warp.HoleRouting W Y X)
    {D : Diagram V} (d : D.IsWarp) (roof : D.vertices ⊆ roofSet G B (L.ends i))
    (src : Set.range W.start = L.ends i) (ins : H.diagram.vertices ⊆ X)
    (sl : H.diagram.vertices ⊆ L.slab i j) :
    let R := H.diagram.fromRoots D.terminals
    (D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources) ∧
      (D.joined R).IsWarp ∧
        ∀ real : VertexRelation V,
          (∀ x ∈ D.terminals,
              x ∈ R.vertices →
                (∃ v, R.edge x v) → x ∈ (R.realPart real).componentsMeeting B) →
            Diagram.Extension real A B D (D.joined R) := by
  let R := H.diagram.fromRoots D.terminals
  let w := H.diagram_isWarp
  have r := Diagram.fromRoots_isWarp D.terminals w
  have meet : D.vertices ∩ R.vertices ⊆ D.terminals ∩ R.sources := by
    rintro x ⟨old, right⟩
    have m := Diagram.fromRoots_vertices_subset w right
    exact
      Diagram.fromRoots_at_initial
        (H.diagram_sources.ge
          ⟨ins m, src.ge (Classical.byContradiction fun no => (sl m).1 ⟨roof old, no⟩)⟩)
        right
  exact ⟨meet, Diagram.joined_isWarp d r meet, fun _ => Diagram.joined_extension d r meet⟩
end Ladder

namespace Diagram
open Relation

lemma IsBlueprint.weak_termination {D Y : Diagram V}
    {real imaginary strong A B T Z popular κ}
    (h : IsBlueprint D Y real imaginary strong A B T Z popular G κ) :
    WellFounded (fun x y => D.edge y x ∧ ¬(strong y x ∧ ¬D.real y x)) := by
  let : WellFounded D.edge := h.warp.wellFounded
  apply wellFounded_iff_isEmpty_descending_chain.2
  constructor
  rintro ⟨p, c⟩
  have ⟨k, _, s, m⟩ :=
    h.rays
      ⟨p, fun _ _ eq =>
        (strictMono_nat_of_lt_succ (fun n => WellFounded.rank_lt_of_rel (c n).1)).injective
          (congrArg (WellFounded.rank D.edge) eq)⟩
      (fun n => (c n).1) 0
  exact (c k).2 ⟨s, m⟩
end Diagram

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [NoMaxOrder I] {y : I → V} (L : Ladder G A B y)

lemma stabilize_right {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission)
    (repair : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν) (i : I) {C : Set I}
    (club : IsClub C) (Z seed : Set V) (small : #seed ≤ κ) (ins : seed ⊆ Z)
    (roof : ∀ x ∈ Z, ∃ j, x ∈ roofSet G B (L.ends j))
    (changes : ∀ j, L.differingTracks i j ⊆ Z) (aux : ∀ j, L.earlier j ⊆ Z)
    (close : ∀ x ∈ Z, L.trackThrough x ⊆ Z) {K : Type z}
    (valid : Bool → V → Option V → Set K) (inner verts : K → Set V)
    (size : ∀ p, #(verts p) ≤ κ)
    (supply :
      ∀ c,
        ∀ u ∈ Z \ eventualSet L.ends,
          ∀ v : Option V, (∀ z ∈ v, z ∈ Z) → ∃ M, IsReserve (valid c u v) inner verts κ Z M)
    {z b : V} (hz : z ∈ L.ends i) (hb : b ∈ B) (p : SimpleGraph.Walk G z b)
    (simple : p.IsPath)
    (path :
      ∀ x ∈ SimpleGraph.Walk.support p, x ∈ seed ∧ x ∈ (roofSet G B (L.ends i) \ L.ends i)ᶜ)
    (only : ∀ x ∈ SimpleGraph.Walk.support p, x ∈ L.ends i → x = z)
    (free :
      let U := ((roofSet G B (L.ends i) \ L.ends i) ∪ {x | x ∈ SimpleGraph.Walk.support p})ᶜ
      IsFree (G.induce U) (val ⁻¹' L.ends i) (val ⁻¹' B)) :
    ∃ j > i,
      j ∈ C ∧
        ∃ (X : Set V) (W Y : Warp G) (H : Warp.HoleRouting W Y X),
          seed ⊆ X ∧
            #X ≤ κ ∧
              X ⊆ Z ∩ roofSet G B (L.ends j) ∧
                L.earlier j ⊆ X ∧
                  L.differingTracks i j ⊆ X ∧
                    (∀ x ∈ X, L.trackThrough x ⊆ X) ∧
                      L.IsSlice i j X Y ∧
                        X ∩ L.ends j ⊆ eventualSet L.ends ∧
                          W.vertices ⊆ L.slab i j ∧
                            H.diagram.IsBlueprint L.trackDiagram W.edge H.connector H.strong
                                (X ∩ L.ends i) B (L.ends j) Z
                                {x |
                                  ∃ a : W.holeSources Y X,
                                    a.1.1 = x ∧ (H.trace a).size = none}
                                G κ ∧
                              H.diagram.terminalsIn (L.ends j) (eventualSet L.ends) ∧
                                H.diagram.vertices ⊆ X ∧
                                  z ∈ (H.diagram.realPart W.edge).componentsMeeting B ∧
                                    (∀ x ∈ (L.ends i ∩ L.ends j) \ { z },
                                        ∀ v, ¬H.diagram.edge x v) ∧
                                      Set.range W.start = L.ends i ∧
                                        H.diagram.vertices ⊆ L.slab i j ∧
                                          (∀ a : W.holeSources Y X,
                                              a.1.1 ∈ X \ eventualSet L.ends) ∧
                                            (∀ a n,
                                                (H.trace a).size = some n →
                                                  (H.trace a).junction n ∈ X) ∧
                                              ∀ c,
                                                ∀ u ∈ X \ eventualSet L.ends,
                                                  ∀ v : Option V,
                                                    (∀ x ∈ v, x ∈ X) →
                                                      ∃ M,
                                                        IsReserve (valid c u v) inner verts
                                                          κ X M := by
  have ⟨j, lt, inC, X, sd, xs, inZ, top, chg, ear, tracks, closed⟩ :=
    L.exists_small_closed_set_with_reserves inf cf reg i club Z seed small ins roof changes
      aux close valid _ _ size supply
  have on (x) (m : x ∈ SimpleGraph.Walk.support p) : x ∈ X ∩ L.slab i j :=
    ⟨sd (path x m).1, (path x m).2, (inZ (sd (path x m).1)).2⟩
  have ⟨v, mem, hv⟩ := (on b p.end_mem_support).2.2 b hb .nil
  have ⟨W, src, sink, pin, first, sl, t, az, ab, support⟩ :=
    L.exists_prescribed_interval lt.le inf chg tracks xs repair hz
      (List.mem_singleton.1 mem ▸ hv) p simple on only free
  have ⟨Y, H, slice, good, stable, sub, starts, ends, serves⟩ :=
    L.exists_interval_blueprint lt.le chg tracks xs inZ top W src sink
  refine
    ⟨j, lt, inC, X, W, Y, H, sd, xs, inZ, ear, chg, tracks, slice, top,
      (by
        rintro x ⟨k, h⟩
        exact sl k x h),
      good, stable, sub, az ▸ serves t (fun x m => (on x (support ▸ m)).1) (ab ▸ hb),
      fun _ m _ e => H.not_edge_of_terminal (sub e.1) (pin m) e.2, src, ?_, ?_, ends,
      closed⟩
  · intro x m
    obtain ⟨k, h⟩ : x ∈ W.vertices :=
      (H.mem_diagram_vertices m).elim And.left (fun t => (Warp.mem_range_finish_iff.1 t).1)
    exact sl k x h
  · intro a
    refine ⟨starts a, ?_⟩
    rintro ⟨k, perm⟩
    have ⟨r, h, off, out⟩ := Warp.HoleRouting.hole_row a (starts a)
    let l := max j k
    exact
      (Warp.mem_range_finish_iff.1
            ⟨r,
              (first r off _ h
                  (Classical.byContradiction fun miss =>
                    (roof_sdiff_subset_of_essential
                          (by simpa only [← L.trim l] using L.mono (le_max_left j k))
                          ⟨(sl r _ h).2, miss⟩).2
                      (L.trim l ▸ perm l (le_max_right j k)))).symm⟩).2
        out
end Ladder

namespace Diagram
open Set Relation
variable {D : Diagram V} {S : Set V} {real : VertexRelation V}

lemma fromRoots_service (w : D.IsWarp) {x} (h : x ∈ (D.fromRoots S).vertices)
    (served : x ∈ (D.realPart real).componentsMeeting B) :
    x ∈ ((D.fromRoots S).realPart real).componentsMeeting B := by
  let R := D.fromRoots S
  have reach {u v} (e : D.edge u v) : u ∈ R.vertices ↔ v ∈ R.vertices := by
    constructor
    · rintro ⟨s, k, p⟩
      exact ⟨s, k, p.tail e⟩
    · rintro ⟨s, k, p⟩
      rcases p.cases_tail with rfl | ⟨t, q, f⟩
      · exact (k.1.2 u e).elim
      · exact ⟨s, k, w.prev f e ▸ q⟩
  have lift {u v} (p : EqvGen (D.realPart real).edge u v) :
    (u ∈ R.vertices ↔ v ∈ R.vertices) ∧
      (u ∈ R.vertices → EqvGen (R.realPart real).edge u v) := by
    induction p with
    | rel u v e => exact ⟨reach e.1, fun m => .rel _ _ ⟨⟨m, e.1⟩, e.2⟩⟩
    | refl => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun m => .symm _ _ (ih.2 (ih.1.2 m))⟩
    | trans _ _ _ _ _ ih ij =>
      exact ⟨ih.1.trans ij.1, fun m => .trans _ _ _ (ih.2 m) (ij.2 (ih.1.1 m))⟩
  have ⟨_, b, hb, p⟩ := served
  exact ⟨h, b, hb, (lift p).2 h⟩
end Diagram

namespace Ladder
open Set Cardinal
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

lemma exists_lower_prefixes {i j : I} {X : Set V} {D : Diagram V} {κ : Cardinal.{z}}
    (chg : L.differingTracks i j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X)
    (small : #X ≤ κ)
    (cover :
      ∀ x ∈ A,
        x ∈ D.sources ∨
          (x ∈ L.trackDiagram.sources ∧
            x ∈ L.trackDiagram.componentsMeeting (L.ends i) ∧
              x ∉ L.trackDiagram.componentsMeeting D.vertices)) :
    ∃ W : Warp G,
      Disjoint W.vertices D.vertices ∧
        W.vertices ⊆ X ∩ roofSet G B (L.ends i) ∧
          W.toDiagram.terminals ⊆ X ∩ L.ends i ∧
            #W.toDiagram.sources ≤ κ ∧
              W.edge ≤ L.trackDiagram.edge ∧
                ∀ x ∈ A,
                  x ∈ D.sources ∨
                    x ∈ W.toDiagram.sources ∨
                      (x ∈ L.trackDiagram.sources ∧
                        x ∈ L.trackDiagram.componentsMeeting (L.ends j) ∧
                          x ∉ L.trackDiagram.componentsMeeting (D.vertices ∪ X)) := by
  let F : Set (L.ends i) :=
    {k | L.start i k ∈ A ∧ k.1 ∈ X ∧ Disjoint (L.track (L.start i k)) D.vertices}
  let W := (L.stagePaths i).subfamily F
  have member (t) (k) {x} (mem : x ∈ SimpleGraph.Walk.support (L.path t k)) :
    x ∈ L.track (L.start t k) := ⟨t, k, rfl, mem⟩
  refine ⟨W, Set.disjoint_left.mpr ?_, ?_, ?_, ?_, fun _ _ ⟨k, h⟩ => ⟨i, k.1, h⟩, ?_⟩
  · rintro x ⟨k, h⟩
    exact Set.disjoint_left.mp k.2.2.2 (member i k.1 h)
  · rintro x ⟨k, h⟩
    exact
      ⟨close _ k.2.2.1 ⟨_, member i k.1 (L.path i k.1).end_mem_support, member i k.1 h⟩,
        L.mem_roof_of_mem_path i k.1 h⟩
  · rw [W.toDiagram_terminals]
    rintro _ ⟨k, rfl⟩
    exact ⟨k.2.2.1, k.1.2⟩
  · rw [W.toDiagram_sources]
    apply Cardinal.mk_range_le.trans
    exact
      (Cardinal.mk_le_of_injective (f := fun k : F => (⟨k.1.1, k.2.2.1⟩ : X))
            (fun _ _ eq =>
              Subtype.ext (Subtype.ext (congrArg (fun t : X => t.1) eq)))).trans
        small
  · intro x hx
    rcases cover x hx with h | ⟨root, old, away⟩
    · exact Or.inl h
    right
    have ⟨u, mem⟩ := Set.mem_iUnion.1 root.1
    have ⟨t, k, src, on⟩ := mem
    have sourceAt : (x ∈ Set.range (L.stagePaths t).start) :=
      Warp.mem_range_start_iff.2 ⟨⟨k, on⟩, fun ⟨v, l, e⟩ => root.2 v ⟨t, l, e⟩⟩
    have ⟨l, atX⟩ := sourceAt
    have self : x ∈ L.track x := ⟨t, l, atX, atX ▸ (L.path t l).start_mem_support⟩
    have ⟨v, tr, vi⟩ := (L.mem_componentsMeeting_iff_exists_mem_track self _).1 old
    let k : L.ends i := ⟨v, vi⟩
    have eq := L.start_eq_of_mem_track tr vi
    have off :=
      Set.disjoint_left.mpr fun z m h =>
        away ((L.mem_componentsMeeting_iff_exists_mem_track self _).2 ⟨z, m, h⟩)
    by_cases meets : ∃ w ∈ L.track x, w ∈ X
    · have ⟨w, tw, hw⟩ := meets
      rw [W.toDiagram_sources]
      exact Or.inl ⟨⟨k, eq ▸ hx, close w hw ⟨x, tw, tr⟩, eq ▸ off⟩, eq⟩
    · have ⟨b, eb⟩ :=
        (Classical.byContradiction fun no => meets ⟨v, tr, chg (Or.inl ⟨k, no, eq ▸ tr⟩)⟩)
      refine
        Or.inr
          ⟨root,
            (L.mem_componentsMeeting_iff_exists_mem_track self _).2
              ⟨b, eb.trans eq ▸ member j b (L.path j b).end_mem_support, b.2⟩,
            ?_⟩
      intro hit
      have ⟨w, tw, hw⟩ := (L.mem_componentsMeeting_iff_exists_mem_track self _).1 hit
      exact hw.elim (Set.disjoint_left.mp off tw) (fun h => meets ⟨w, tw, h⟩)
end Ladder
end Web.CardinalInduction
end PaperLib.Menger
end

end
