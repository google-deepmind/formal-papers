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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.AmbientSets
import Mathlib.Tactic.Choose

/-!
# Replacing paths by switched families

Only paths touched by a switch need new continuations. Assemble the replacement
walks inside the ambient set and check their endpoints, disjointness and containment
in the prescribed roof.

## Main definitions

* `Replacement`
* `touched`

## Main results

* `exists_replacement`
* `exists_family`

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

namespace Ladder.IsSlice
open Set
variable {I : Type z} [LinearOrder I] {y : I → V} {L : Ladder G A B y} {i j g : I}
  {X : Set V} {Y W : Warp G} (s : L.IsSlice i j X Y)

include s in
private lemma above (l : Y.Index) {x} (h : x ∈ SimpleGraph.Walk.support (Y.walk l)) (ij : i ≤ j) :
    x ∉ roofSet G B (L.ends i) \ L.ends i := by
  obtain ⟨k, r, _, eq, row⟩ := s.rows l
  obtain ⟨t, tail, pref, out⟩ :=
    (L.extends_path i j ij r).resolve_left
      (fun no => no _ (L.path j r).start_mem_support (eq.symm ▸ L.start_mem_roof i k))
  have tk : t = k :=
    Classical.byContradiction fun ne =>
      Set.disjoint_left.mp (L.disjoint i ne) (L.path i t).start_mem_support
        (((L.start_eq_of_support_append pref).symm.trans eq).symm ▸
          (L.path i k).start_mem_support)
  subst t
  have same : (SimpleGraph.Walk.support (Y.walk l)) = [k.val] ++ tail := by
    apply List.append_cancel_left (as := (SimpleGraph.Walk.support (L.path i k)).dropLast)
    rw [← row, ← List.append_assoc, (L.path i k).dropLast_support_concat, pref]
  rcases List.mem_append.mp (same ▸ h) with hit | hit
  · exact fun m => m.right ((List.mem_singleton.mp hit).symm ▸ k.property)
  · exact fun m => out _ hit m.left
variable (Q : AlternatingPath W (Y.away X))

include s in
/-- Align paths at an intermediate stage with the slice by removing earlier prefixes. -/
private def alignment (ig : i ≤ g) (gj : g ≤ j) (aux : L.earlier j ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (clear : Disjoint Q.interior X)
    (forward : W.vertices ⊆ L.slab i j) (start : Q.junction 0 ∈ W.vertices) :
    AlternatingPath.Alignment Q ((L.stagePaths g).away Q.ends) := by
  let P := (L.stagePaths g).away Q.ends
  let act : Set P.Index := {t | t.val.val ∉ X}
  choose l k r tail _ split pref using fun t : act =>
    s.exists_common_row ig gj aux close t.val.val t.property
  let pre (t) := (SimpleGraph.Walk.support (L.path i (k t))).dropLast
  have pos (t : act) {n x} (m : P.vertexAt t.val n x) :
    ((pre t) ++ (SimpleGraph.Walk.support (Y.walk (l t))))[n]? = some x := by
    rw [← split t, pref t]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp m).choose).trans m
  have slab {x} (mem : x ∈ Q.vertices) : x ∉ roofSet G B (L.ends i) \ L.ends i := by
    rcases mem with eq | ⟨n, live, m⟩
    · exact eq ▸ (forward start).left
    cases dir : Q.backward n with
    | false =>
      obtain ⟨t, h⟩ := Q.forward_infix n live dir
      exact (forward ⟨t, h.subset m⟩).left
    | true =>
      obtain ⟨t, h⟩ := Q.reverse_infix n live dir
      exact s.above t.val (h.subset (by simpa using m)) (ig.trans gj)
  refine ⟨act, fun t => ⟨l t, s.avoids _⟩, fun t => (pre t).length, ?_, ?_⟩
  · intro t n x m
    have h := pos t m
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
    exact h
  · intro x mem t n m
    have off : t ∈ act := by
      intro hit
      exact
        Set.disjoint_left.mp clear ⟨mem, t.property x (List.mem_of_getElem? m)⟩
          (close _ hit
            ⟨_, ⟨g, t.val, rfl, (L.path g t.val).end_mem_support⟩, g, t.val, rfl,
              (List.mem_of_getElem? m)⟩)
    refine ⟨off, le_of_not_gt (fun lt => ?_)⟩
    have h := pos ⟨t, off⟩ m
    rw [List.getElem?_append_left lt] at h
    exact slab mem (drop_deep _ (List.mem_of_getElem? h))
end Ladder.IsSlice

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {y : I → V}
  {L : Ladder G A B y}

open scoped Classical in
private lemma admissible_trace {i j : I} {X : Set V} {W Y : Warp G} (H : Warp.HoleRouting W Y X)
    (s : L.IsSlice i j X Y) (aux : L.earlier j ⊆ X) (close : ∀ x ∈ X, L.trackThrough x ⊆ X)
    (forward : W.vertices ⊆ L.slab i j) (a : W.holeSources Y X) (inside : a.val.fst ∈ X)
    (out : a.val.fst ∉ L.ends j)
    (ends : ∀ n, (H.trace a).size = some n → (H.trace a).junction n ∈ X) (c : Bool)
    (nd :
      c = true →
        ∀ n,
          (H.trace a).size = some n →
            ¬Relation.ReflTransGen (H.trace a).splicedEdge a.val.fst ((H.trace a).junction n)) :
    (H.trace a).data ∈ L.valid c a.val.fst ((H.trace a).size.map (H.trace a).junction) := by
  let q := H.trace a
  let u := a.val.fst
  let v := q.size.map q.junction
  have eq : q.junction 0 = u := H.start a
  have ⟨k, m, _, _⟩ := Warp.HoleRouting.hole_row a inside
  have src : u ∈ W.vertices := ⟨k, m⟩
  have ⟨ig, gj⟩ := L.firstDeepStage_between (forward src) out
  have roof := trace_subset_first_roof H a s aux close (forward src) out
  let P := (L.stagePaths (L.firstDeepStage u)).away q.ends
  have rev {x z} (h : q.reversedEdge x z) : P.edge x z :=
    s.reverse_puncture q gj _
      (by
        rintro x (rfl | ⟨n, sz, rfl⟩)
        · exact eq.symm ▸ inside
        exact ends n sz)
      close roof h
  have off {x} (h : x ∈ q.ends) : x ∉ P.vertices := fun ⟨t, m⟩ => t.property x m h
  have start := off (.inl rfl)
  have fin (n) (sz : q.size = some n) := off (.inr ⟨n, sz, rfl⟩)
  let align :=
    s.alignment q ig.le gj aux close (H.disjoint_interior a) forward (eq.symm ▸ src)
  have ee : TraceData.ends u v = q.ends := by
    ext x
    cases h : q.size <;> simp [TraceData.ends, AlternatingPath.ends, v, h, eq, eq_comm]
  refine ⟨eq, rfl, roof, W, ?_⟩
  change
    (∃ p : AlternatingPath W (L.punctured u v),
      p.data = q.data ∧
        Nonempty p.SafeIntervals ∧
          (c = true →
            ∀ n, p.size = some n → ¬Relation.ReflTransGen p.splicedEdge u (p.junction n)))
  rw [show L.punctured u v = P from congrArg _ ee]
  refine ⟨q.rebase P rev start fin, rfl, ⟨align.safe rev _ fin (H.safe a).some⟩, ?_⟩
  intro yes n sz path
  exact nd yes n sz (align.steps rev start fin (Or.inl eq.symm) path)
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [NoMaxOrder I] [OrderBot I] {y : I → V} (L : Ladder G A B y)

/-- A family of κ⁺ valid traces has the given ends and disjoint interiors. -/
abbrev virtualEdge (κ : Cardinal.{z}) (strong : Bool) (u v : V) :=
  Warp.HoleRouting.HasLargePacking (L.valid strong u (some v)) TraceData.interior κ

/-- Add starts of κ⁺ internally disjoint infinite traces to the eventual separator. -/
abbrev popular (κ : Cardinal.{z}) :=
  eventualSet L.ends ∪
    {u | Warp.HoleRouting.HasLargePacking (L.valid false u none) TraceData.interior κ}

/-- The diagram meets the ladder conditions on coverage, edges, size and terminals. -/
abbrev IsGood (κ : Cardinal.{z}) (Z : Set V) (j : I) (D : Diagram V) (S : Set V) :=
  D.IsBlueprint L.trackDiagram G.Adj (L.virtualEdge κ false) (L.virtualEdge κ true) S B
    (L.ends j) Z (L.popular κ) G κ

lemma fixed_right {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ)
    (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ)
    (repair : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν) (i : I) {C : Set I}
    (club : IsClub C) {seed : Set V} (small : #seed ≤ κ) (ins : seed ⊆ Z) {z : V}
    (hz : z ∈ L.ends i) (inz : z ∈ Z) :
    ∃ j > i,
      j ∈ C ∧
        ∃ (X : Set V) (W Y : Warp G) (H : Warp.HoleRouting W Y X),
          seed ⊆ X ∧
            #X ≤ κ ∧
              X ⊆ Z ∧
                X ∩ L.ends j ⊆ eventualSet L.ends ∧
                  (∀ x ∈ L.ends j, ∀ y, H.diagram.edge x y → H.diagram.real x y) ∧
                    L.differingTracks i j ⊆ X ∧
                      (∀ x ∈ X, L.trackThrough x ⊆ X) ∧
                        L.IsGood κ Z j H.diagram (X ∩ L.ends i) ∧
                          H.diagram.terminalsIn (L.ends j) (eventualSet L.ends) ∧
                            H.diagram.vertices ⊆ X ∧
                              z ∈ (H.diagram.realPart G.Adj).componentsMeeting B ∧
                                (∀ x ∈ (L.ends i ∩ L.ends j) \ { z },
                                    ∀ v, ¬H.diagram.edge x v) ∧
                                  Set.range W.start = L.ends i ∧
                                    H.diagram.vertices ⊆ L.slab i j := by
  -- Include the safe path from z in the seed before stabilizing the upper boundary.
  obtain ⟨D, sub, b, hb, p, sp, rfl, above, only, free⟩ := az.safe i z hz inz
  have
    ⟨j, lt, inC, X, W, Y, H, sd, xs, inZ, ear, chg, cl, slice, top, sl, old, stable, loc,
      serve, pin, src, slab, starts, ends, closed⟩ :=
    L.stabilize_right inf cf reg repair i club Z
      (seed ∪ {x | x ∈ SimpleGraph.Walk.support p})
      (mk_union_le_of_bounded inf small
        ((Cardinal.le_aleph0_iff_set_countable.mpr
              (SimpleGraph.Walk.support p).finite_toSet.countable).trans
          inf))
      (Set.union_subset ins sub) az.roof (az.changes i) az.earlier az.tracks L.valid
      TraceData.interior TraceData.vertices
      (fun d => (Cardinal.le_aleph0_iff_set_countable.mpr d.small).trans inf)
      (fun c u h => az.exists_reserve c u h.left) hz hb p sp (fun x m => ⟨Or.inr m, above m⟩)
      only free
  refine
    ⟨j, lt, inC, X, W, Y, H, Set.subset_union_left.trans sd, xs,
      inZ.trans Set.inter_subset_left, top,
      (by
        intro x ht y e
        exact
          e.right.resolve_right
            (fun ⟨a, n, sz, src, _⟩ => (starts a).right (top ⟨(starts a).left, src.symm ▸ ht⟩))),
      chg, cl, ?_, stable, loc, ?_, pin, src, slab⟩
  -- Use admissibility of each trace to replace its labels by packing conditions.
  · apply
      H.fixed_labels old starts ends closed (fun _ => Set.sdiff_subset)
        (fun a => (H.trace a).data)
    · intro a
      rw [(H.trace a).data_interior]
    · exact fun _ => subset_rfl
    · intro a
      exact
        admissible_trace H slice ear cl sl a (starts a).left
          (fun h => (starts a).right (top ⟨(starts a).left, h⟩)) (ends a)
  · have ⟨m, b, hb, walk⟩ := serve
    refine
      ⟨m, b, hb,
        Relation.EqvGen.eqvGen_le (r' := Relation.EqvGen (H.diagram.realPart G.Adj).edge) ?_
          _ _ walk⟩
    rintro x y ⟨e, tag, k, h⟩
    exact .rel _ _ ⟨e, tag, SimpleGraph.Walk.adj_of_infix_support h⟩
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [NoMaxOrder I] [OrderBot I] {y : I → V} {L : Ladder G A B y}

open scoped Classical in
/-- A safe trace in the ambient set avoids forbidden vertices in its interior. -/
structure Replacement (Z : Set V) (j : I) (D : Diagram V) (c : Bool) (u : V)
    (v : Option V) where
  /-- This family provides the forward links of the replacement trace. -/
  forwardFamily : Warp G
  /-- The trace alternates with paths avoiding the specified ends. -/
  trace : AlternatingPath forwardFamily (L.punctured u v)
  start : trace.junction 0 = u
  finish : trace.size.map trace.junction = v
  /-- The alternating path admits safe intervals for switching. -/
  safe : trace.SafeIntervals
  strong :
    c = true →
      ∀ n,
        trace.size = some n → ¬Relation.ReflTransGen trace.splicedEdge u (trace.junction n)
  roof : trace.vertices ⊆ roofSet G B (L.ends (L.firstDeepStage u))
  inside : trace.vertices ⊆ Z
  clear : Disjoint trace.interior (L.forbidden D (L.firstDeepStage u) j)

omit [NoMaxOrder I] in
private lemma replace_from_large {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ)
    (cf : cof I = succ κ) (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ)
    {D : Diagram V} (w : D.IsWarp) (sm : #D.sources ≤ κ) (j : I) {c u v} (hu : u ∈ Z)
    (hv : ∀ x ∈ v, x ∈ Z)
    (big : Warp.HoleRouting.HasLargePacking (L.valid c u v) TraceData.interior κ) :
    Nonempty (Replacement (L := L) Z j D c u v) := by
  have ⟨M, adm, card, ins⟩ := az.large_inside c u hu v hv big
  have ⟨d, hd, h, cl⟩ := L.exists_clear_trace inf cf reg w sm j M adm card
  have ⟨src, dst, roof, W, q, eq, ⟨safe⟩, nd⟩ := h
  subst d
  exact ⟨⟨W, q, src, dst, safe, nd, roof, ins _ hd, q.data_interior ▸ cl⟩⟩

omit [NoMaxOrder I] in
open scoped Classical in
lemma exists_replacement {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ)
    (cf : cof I = succ κ) (reg : L.NoStationaryOmission) {Z : Set V} (az : Ambient L Z κ)
    {D : Diagram V} {j : I} (d : L.IsGood κ Z j D A) {u}
    (m : u ∈ (D.realPart G.Adj).terminals) (out : u ∉ L.ends j) :
    L.firstDeepStage u ≤ j ∧
      ∃ (c : Bool) (v : Option V),
        Nonempty (Replacement (L := L) Z j D c u v) ∧
          (match v with
          | none => u ∈ D.terminals
          | some x => D.edge u x ∧ ¬D.real u x ∧ (c = true ↔ L.virtualEdge κ true u x)) := by
  have deep : j ∈ L.deep u := ⟨d.roofed m.left, out⟩
  have mk {c : Bool} {v : Option V} :=
    replace_from_large (c := c) (v := v) inf cf reg az d.warp d.small j (u := u)
      (d.inside m.left)
  refine ⟨(L.firstDeepStage_spec ⟨j, deep⟩).right deep, ?_⟩
  by_cases hit : ∃ v, D.edge u v
  · have ⟨v, e⟩ := hit
    have un : ¬D.real u v := fun tag => m.right v ⟨e, tag, (d.ambient e).left tag⟩
    have inside : ∀ x ∈ some v, x ∈ Z := fun x eq =>
      Option.some.inj eq ▸ d.inside (d.warp.incident e).right
    by_cases strong : L.virtualEdge κ true u v
    · exact ⟨true, _, mk inside strong, e, un, by simp [strong]⟩
    · exact ⟨_, _, mk inside ((d.ambient e).right un), e, un, by simp [strong]⟩
  · have sink : u ∈ D.terminals := ⟨m.left, fun v e => hit ⟨v, e⟩⟩
    exact
      ⟨false, none,
        mk (by simp)
          (((d.terminals sink).resolve_right out).resolve_left
            (by
              rintro ⟨k, h⟩
              exact (L.deep_mono (le_max_left j k) deep).right (h _ (le_max_right j k)))),
        sink⟩

namespace Replacement

omit [IsRegularCardinalOrder I] [NoMaxOrder I]
variable {κ : Cardinal.{z}} {Z : Set V} {j : I} {D : Diagram V} {c u v}
  (r : Replacement (L := L) Z j D c u v)

/-- These path indices identify the rows meeting the interior of the trace. -/
@[expose] def touched : Set (L.punctured u v).Index :=
  {t | ∃ x ∈ r.trace.interior, x ∈ SimpleGraph.Walk.support ((L.punctured u v).walk t)}

open scoped Classical in
lemma row_info (t : r.touched) :
    let g := L.firstDeepStage u
    let k : L.ends g := t.val.val
    L.start g k ∈ A ∧
      Disjoint (L.track (L.start g k)) D.vertices ∧ L.start g k ∈ Set.range (L.start j) := by
  have ⟨x, hx, on⟩ := t.property
  have clear := Set.disjoint_left.mp r.clear hx
  have keep :=
    Classical.byContradiction
      (fun no => clear (Or.inl (Or.inr (Or.inl ⟨_, no, ⟨_, _, rfl, on⟩⟩))))
  have ⟨k, eq⟩ := keep
  rcases L.src j k with m | ⟨b, h, e⟩
  · exact
      ⟨eq ▸ m,
        (Set.disjoint_left.mpr
          (fun z hz old =>
            clear
              (Or.inl
                (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨z, old⟩, _, hz, ⟨_, _, rfl, on⟩⟩)))))),
        keep⟩
  · exact
      (clear (Or.inr (Set.mem_iUnion.mpr ⟨⟨b, h⟩, (e.trans eq).symm ▸ ⟨_, _, rfl, on⟩⟩))).elim

lemma countable_touched : r.touched.Countable := by
  choose x inner mem using fun t : r.touched => t.property
  have f : (Set.range x).Countable :=
    r.trace.countable_vertices.mono
      (by
        rintro _ ⟨t, rfl⟩
        exact (inner t).left)
  apply Set.countable_coe_iff.mp
  have inj : Function.Injective x := by
    intro a b eq
    exact
      Classical.byContradiction
        (fun ne =>
          Set.disjoint_left.mp ((L.punctured u v).disjoint (fun e => ne (Subtype.ext e)))
            (mem a) (eq.symm ▸ mem b))
  let _ := f.to_subtype
  exact
    Function.Injective.countable (f := fun t => (⟨x t, t, rfl⟩ : Set.range x))
      (fun _ _ e => inj (congrArg val e))
end Replacement
end Ladder

namespace AlternatingPath
variable {W Y : Warp G} (Q : AlternatingPath W Y)

private lemma exists_next_in_walk {a b x : V} (p : SimpleGraph.Walk G a b)
    (m : x ∈ SimpleGraph.Walk.support p) (ne : x ≠ b) :
    ∃ z, [x, z] <:+: (SimpleGraph.Walk.support p) := by
  induction p with
  | nil => exact (ne (List.mem_singleton.mp m)).elim
  | @cons a d b e q ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact
        ⟨d, by
          -- The support of a nonempty walk begins with its source followed by the tail.
          change [x, d] <:+: x :: (SimpleGraph.Walk.support q)
          rw [← q.cons_tail_support]
          exact List.IsPrefix.isInfix ⟨_, rfl⟩⟩
    · have ⟨z, h⟩ := ih m ne
      exact ⟨z, h.trans (List.IsSuffix.isInfix ⟨[a], rfl⟩)⟩

private lemma switched_sink {v : V} (empty : ∀ y, ¬Q.splicedEdge v y)
    (incident : (∃ x, Q.splicedEdge x v) ∨ v ∈ Set.range Y.start ∨ v = Q.junction 0)
    (start : Q.junction 0 ∉ Y.vertices) :
    v ∈ Set.range Y.finish ∨ ∃ n, Q.size = some n ∧ Q.junction n = v := by
  by_contra! bad
  -- At a nonterminal junction the next link must be live.
  have continuing {i} (live : Q.liveAt i) (eq : Q.junction (i + 1) = v) :
    Q.liveAt (i + 1) := by
    intro k sz
    have lt := live k sz
    have ne : i + 1 ≠ k := fun e => bad.right k sz (e ▸ eq)
    omega
  have toward {j} (live : Q.liveAt j) (dir : Q.backward j = false) (eq : Q.junction j = v) :
    False := by
    obtain ⟨z, h⟩ := exists_next_in_walk _ (Q.link j).start_mem_support (Q.ne_next j live)
    exact empty z (Or.inl ⟨j, live, dir, eq ▸ h⟩)
  have active : v ≠ Q.junction 0 := by
    rintro rfl
    have live : Q.liveAt 0 := fun k sz =>
      Nat.pos_of_ne_zero (fun eq => bad.right k sz (eq ▸ rfl))
    cases d : Q.backward 0 with
    | false => exact toward live d rfl
    | true =>
      obtain ⟨t, h⟩ := Q.reverse_infix 0 live d
      exact start ⟨t, h.subset (Q.link 0).reverse.end_mem_support⟩
  -- Classify how a sink could arise from an old edge or a switching junction.
  have reason :
    (∃ f, Q.liveAt f ∧ Q.backward f = true ∧ Q.junction f = v) ∨
      (∃ x, Y.edge x v ∧ ¬Q.reversedEdge x v) ∨ v ∈ Set.range Y.start := by
    rcases incident with ⟨x, arr⟩ | src | eq
    · rcases Q.splicedEdge_iff.mp arr with ⟨f, l, b, h⟩ | ⟨e, no⟩
      · exact
          Or.inl
            ((fun {f} (live : Q.liveAt f) (dir : Q.backward f = false)
                  (on : v ∈ SimpleGraph.Walk.support (Q.link f)) =>
                by
                have eq :=
                  Classical.byContradiction
                    (fun ne =>
                      by
                      obtain ⟨z, h⟩ := exists_next_in_walk _ on (Ne.symm ne)
                      exact empty z (Or.inl ⟨f, live, dir, h⟩))
                have go := continuing live eq
                exact
                  ⟨f + 1, go, by
                    have := Q.alternates f go
                    cases h : Q.backward (f + 1) <;> simp_all, eq⟩)
              l b (h.subset (by simp)))
      · exact Or.inr (Or.inl ⟨_, e, no⟩)
    · exact Or.inr (Or.inr src)
    · exact (active eq).elim
  -- An old outgoing edge must be reversed, since no switched edge leaves v.
  have ⟨y, e⟩ :=
    not_forall_not.mp
      (fun no =>
        bad.left
          (Warp.mem_range_finish_iff.mpr
            ⟨(by
                rcases reason with ⟨f, l, b, eq⟩ | ⟨x, e, _⟩ | ⟨t, eq⟩
                · obtain ⟨t, h⟩ := Q.reverse_infix f l b
                  exact eq ▸ ⟨t, h.subset (Q.link f).reverse.end_mem_support⟩
                · obtain ⟨t, h⟩ := e
                  exact ⟨t, h.subset (by simp)⟩
                · exact eq ▸ ⟨t, (Y.walk t).start_mem_support⟩), fun ⟨w, m⟩ => no w m⟩))
  obtain ⟨j, l, b, h⟩ :=
    (Classical.byContradiction (fun no => empty y (Q.splicedEdge_iff.mpr (Or.inr ⟨e, no⟩))))
  have mem : v ∈ SimpleGraph.Walk.support (Q.link j) := by simpa using h.subset (by simp)
  have notLast : Q.junction (j + 1) ≠ v := fun eq =>
    by
    have go := continuing l eq
    exact
      toward go
        (by
          have := Q.alternates j go
          cases h : Q.backward (j + 1) <;> simp_all)
        eq
  -- Continuing that reverse link contradicts each possible origin of the sink.
  obtain ⟨w, leave⟩ := exists_next_in_walk (Q.link j) mem (Ne.symm notLast)
  have wr : Q.reversedEdge w v := ⟨j, l, b, by simpa using leave.reverse⟩
  rcases reason with ⟨f, lf, bf, eq⟩ | ⟨x, incoming, kept⟩ | src
  · have ⟨t, frag⟩ := Q.reverse_infix j l b
    have ne :=
      tail_ne_end
        ((SimpleGraph.Walk.isPath_def _).mpr
          ((Y.isPath t).support_nodup.sublist frag.sublist))
        h
    exact
      (Q.overlap j f l lf (fun he => ne (he.symm ▸ eq.symm)) (b.trans bf.symm) v mem
            (eq ▸ (Q.link f).start_mem_support)).elim
        (fun m => ne m.left) (fun m => notLast m.left.symm)
  · exact kept (Warp.edge_left_unique (Q.reversedEdge_edge wr) incoming ▸ wr)
  · exact Warp.notMem_range_start_of_edge (Q.reversedEdge_edge wr) src
end AlternatingPath

namespace Ladder.Replacement
open Set
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [OrderBot I] {Z : Set V} {y : I → V}
  {L : Ladder G A B y} {j : I} {D : Diagram V} {c u v}
  (r : Replacement (L := L) Z j D c u v)

/-- Keep the paths at the chosen stage that avoid the ends of the replacement. -/
private abbrev remainingPaths :=
  L.punctured u v

private lemma off_ends {x} (h : x ∈ r.trace.ends) :
    x ∉ (remainingPaths (L := L) (u := u) (v := v)).vertices := by
  rintro ⟨t, m⟩
  apply t.property x m
  rcases h with eq | ⟨n, sz, eq⟩
  · exact Or.inl (eq.trans r.start)
  · exact
      Or.inr
        (by
          rw [← r.finish, sz]
          exact congrArg some eq.symm)

private lemma mem_touched {x} (m : x ∈ r.trace.vertices) {k : (L.punctured u v).Index}
    (h : x ∈ SimpleGraph.Walk.support ((L.punctured u v).walk k)) : k ∈ r.touched :=
  ⟨x, ⟨m, fun e => r.off_ends e ⟨k, h⟩⟩, h⟩

/-- The region consists of the trace and all paths touched by its interior. -/
private def region : Set V :=
  {x |
    x ∈ r.trace.vertices ∨
      ∃ k : r.touched, x ∈ SimpleGraph.Walk.support ((L.punctured u v).walk k.val)}

private lemma reach_region {w x} (start : w ∈ r.region)
    (h : Relation.ReflTransGen r.trace.splicedEdge w x) : x ∈ r.region := by
  induction h with
  | refl => exact start
  | tail _ e
    ih =>
    rcases r.trace.splicedEdge_iff.mp e with ⟨j, l, _, h⟩ | ⟨⟨k, h⟩, _⟩
    · exact Or.inl (Or.inr ⟨j, l, h.subset (by simp)⟩)
    · have on := h.subset (List.mem_cons_self ..)
      exact
        Or.inr
          ⟨⟨k,
              (by
                rcases ih with m | ⟨l, g⟩
                · exact r.mem_touched m on
                · exact
                    (Classical.byContradiction
                          (fun ne =>
                            Set.disjoint_left.mp ((L.punctured u v).disjoint ne) on
                              g)).symm ▸
                      l.property)⟩,
            h.subset (by simp)⟩
open Relation

open scoped Classical in
/-- Use the start of a touched path or the new source when no path is specified. -/
@[expose] def root : Option r.touched → V
  | none => u
  | some t => L.start (L.firstDeepStage u) t.val.val

private lemma root_mem_sources (distinct : v ≠ some u) (t : Option r.touched) :
    r.root t ∈ r.trace.switched.sources := by
  let P := L.punctured u v
  cases t with
  | none =>
    have out : u ∉ P.vertices := r.off_ends (Or.inl r.start.symm)
    refine ⟨Or.inr (Or.inl r.start.symm), ?_⟩
    intro x e
    -- At the extra root the switched edge is a spliced edge into u.
    change r.trace.splicedEdge x u at e
    rcases r.trace.splicedEdge_iff.mp e with ⟨f, live, b, h⟩ | ⟨⟨t, h⟩, _⟩
    · have eq : r.trace.junction (f + 1) = u := by
        have rootlive : r.trace.liveAt 0 := fun n sz => Nat.zero_lt_of_lt (live n sz)
        have rootdir : r.trace.backward 0 = false := by
          cases h : r.trace.backward 0
          · rfl
          · have ⟨t, g⟩ := r.trace.reverse_infix 0 rootlive h
            exact
              (out (r.start ▸ ⟨t, g.subset (r.trace.link 0).reverse.end_mem_support⟩)).elim
        have ⟨t, frag⟩ := r.trace.forward_infix f live b
        have simple :=
          (SimpleGraph.Walk.isPath_def _).mpr
            ((r.forwardFamily.isPath t).support_nodup.sublist frag.sublist)
        have ne : u ≠ r.trace.junction f := by
          intro he
          let adj := SimpleGraph.Walk.adj_of_infix_support h
          have h' :
            (SimpleGraph.Walk.support adj.toWalk) <:+:
              (SimpleGraph.Walk.support (r.trace.link f)) :=
            h
          exact
            adj.ne
              (((Warp.endpoints_of_infix h' simple).left
                    (he ▸ adj.toWalk.end_mem_support)).trans
                he.symm)
        by_cases ff : f = 0
        · exact (ne (ff.symm ▸ r.start.symm)).elim
        · exact
            (((r.trace.overlap f 0 live rootlive ff (b.trans rootdir.symm) u
                      (h.subset (by simp))
                      (Eq.subst (motive := fun x =>
                        x ∈ SimpleGraph.Walk.support (r.trace.link 0)) r.start
                        (r.trace.link 0).start_mem_support)).resolve_left
                  (fun m => ne m.left)).left).symm
      -- A return to u would end the trace there or begin a reverse link on the old warp.
      by_cases sz : r.trace.size = some (f + 1)
      · exact
          distinct
            (by
              rw [← r.finish, sz]
              exact congrArg some eq)
      · have next : r.trace.liveAt (f + 1) := fun n m =>
          by
          have := live n m
          have ne : f + 1 ≠ n := fun h => sz (h.symm ▸ m)
          omega
        have ⟨t, p⟩ :=
          r.trace.reverse_infix _ next
            (by
              have := r.trace.alternates f next
              cases e : r.trace.backward (f + 1) <;> simp_all)
        exact out (eq ▸ ⟨t, p.subset (r.trace.link (f + 1)).reverse.end_mem_support⟩)
    · exact out ⟨t, h.subset (by simp)⟩
  | some
    t =>
    have pos : P.vertexAt t.val 0 (r.root (some t)) := by
      -- For a touched row its root is the first vertex of the original ladder path.
      change (SimpleGraph.Walk.support (L.path _ _))[0]? = _
      simp [root]
    refine ⟨Or.inl ⟨t.val, List.mem_of_getElem? pos⟩, ?_⟩
    intro x e
    rcases r.trace.splicedEdge_iff.mp e with f | ⟨g, _⟩
    · have ⟨n, h, _⟩ := r.safe.target_reversed f pos
      omega
    · exact Warp.notMem_range_start_of_edge g ⟨t.val, rfl⟩

private lemma root_injective : Function.Injective r.root := by
  have off := r.off_ends (Or.inl r.start.symm)
  have on (t) : r.root (some t) ∈ (L.punctured u v).vertices :=
    ⟨t.val, ((L.punctured u v).walk t.val).start_mem_support⟩
  -- The extra root lies off the punctured warp, whose rows have distinct starts.
  rintro (_ | s) (_ | t) h
  · rfl
  · change u = r.root (some t) at h
    exact (off ((congrArg (· ∈ (L.punctured u v).vertices) h).mpr (on t))).elim
  · change r.root (some s) = u at h
    exact (off ((congrArg (· ∈ (L.punctured u v).vertices) h).mp (on s))).elim
  · change (L.punctured u v).start s.val = (L.punctured u v).start t.val at h
    apply congrArg some
    apply Subtype.ext
    exact
      Classical.byContradiction
        (fun ne =>
          Set.disjoint_left.mp ((L.punctured u v).disjoint ne)
            ((L.punctured u v).walk s.val).start_mem_support
            (h.symm ▸ ((L.punctured u v).walk t.val).start_mem_support))

include r in
open scoped Classical in
private lemma exists_switched_family (distinct : v ≠ some u) :
    ∃ (z : Option r.touched → V) (p : ∀ t, SimpleGraph.Walk G (r.root t) (z t)),
      (∀ t, (p t).IsPath) ∧
        DisjointWalks p ∧
          (∀ t, Relation.ReflTransGen r.trace.splicedEdge (r.root t) (z t)) ∧
            (∀ t y, ¬r.trace.splicedEdge (z t) y) ∧
              (∀ t, z t ∈ Set.range (L.punctured u v).finish ∨ v = some (z t)) ∧
                ∀ t x,
                  x ∈ SimpleGraph.Walk.support (p t) →
                    Relation.ReflTransGen r.trace.splicedEdge (r.root t) x := by
  let S := r.trace.switched
  have w := r.trace.switched_isWarp r.safe
  -- Follow switched edges to a sink by well-founded induction.
  have endAt (t) (x) (path : Relation.ReflTransGen r.trace.splicedEdge (r.root t) x) :
    ∃ z,
      Relation.ReflTransGen r.trace.splicedEdge (r.root t) z ∧
        ∀ y, ¬r.trace.splicedEdge z y := by
    induction x using (r.trace.switched_terminates r.safe).induction with
    | h x ih =>
      by_cases yes : ∃ y, r.trace.splicedEdge x y
      · have ⟨y, e⟩ := yes
        exact ih y e (path.tail e)
      · exact ⟨x, path, fun y e => yes ⟨y, e⟩⟩
  choose z reach sink using fun t => endAt t _ .refl
  -- Realize reachability by walks whose vertices remain reachable from the same root.
  have walk (t) {x} (h : Relation.ReflTransGen r.trace.splicedEdge (r.root t) x) :
    ∃ p : SimpleGraph.Walk G (r.root t) x,
      ∀ y ∈ SimpleGraph.Walk.support p,
        Relation.ReflTransGen r.trace.splicedEdge (r.root t) y := by
    induction h with
    | refl => exact ⟨.nil, fun y m => List.mem_singleton.mp m ▸ .refl⟩
    | @tail x y h e ih =>
      have ⟨p, hp⟩ := ih
      have adj : G.Adj x y := by
        rcases r.trace.splicedEdge_iff.mp e with ⟨_, _, _, f⟩ | ⟨⟨_, f⟩, _⟩ <;>
          exact SimpleGraph.Walk.adj_of_infix_support f
      refine
        ⟨p.append adj.toWalk, fun z m =>
          ((SimpleGraph.Walk.mem_support_append_iff ..).mp m).elim (hp z) ?_⟩
      intro m
      rcases List.mem_cons.mp m with rfl | m
      · exact h
      · exact List.mem_singleton.mp m ▸ h.tail e
  choose p hp using fun t => walk t (reach t)
  have loc (t) (x) (h : x ∈ SimpleGraph.Walk.support (p t).toPath.val) :=
    hp t x ((p t).support_toPath_subset_support h)
  refine ⟨z, _, fun t => (p t).toPath.property, ?_, reach, sink, ?_, loc⟩
  -- Two intersecting paths would give two sources in one switched component.
  · intro a b diff
    apply Set.disjoint_left.mpr
    intro x m n
    have cv {t} :
      Relation.ReflTransGen r.trace.splicedEdge (r.root t) x → EqvGen S.edge (r.root t) x := by
      clear m n
      intro h
      induction h with
      | refl => exact .refl _
      | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)
    exact
      diff
        (r.root_injective
          (Diagram.source_eq_of_eqvGen w (r.root_mem_sources distinct a)
            (r.root_mem_sources distinct b)
            (.trans _ _ _ (cv (loc a _ m)) (.symm _ _ (cv (loc b _ n))))))
  · intro t
    rcases
      r.trace.switched_sink (sink t)
        (by
          rcases (reach t).cases_tail with eq | ⟨x, _, e⟩
          · cases t with
            | none => exact Or.inr (Or.inr (eq.trans r.start.symm))
            | some t => exact Or.inr (Or.inl ⟨t.val, eq.symm⟩)
          · exact Or.inl ⟨x, e⟩)
        (r.off_ends (Or.inl rfl)) with
      h | ⟨n, sz, eq⟩
    · exact Or.inl h
    · exact
        Or.inr
          (by
            rw [← r.finish, sz]
            exact congrArg some eq)
open Relation

open scoped Classical in
lemma exists_family (distinct : v ≠ some u) (le : L.firstDeepStage u ≤ j)
    (cl : ∀ x ∈ Z, L.trackThrough x ⊆ Z) :
    ∃ (b : Option r.touched → V) (w : ∀ t, SimpleGraph.Walk G (r.root t) (b t)),
      (∀ t, (w t).IsPath) ∧
        DisjointWalks w ∧
          (∀ t, b t ∈ L.ends j ∨ v = some (b t)) ∧
            (c = true → b none ∈ L.ends j) ∧
              (v = some (b none) → b none ∈ D.vertices → c = false) ∧
                (∀ t,
                    ∀ x ∈ SimpleGraph.Walk.support (w t), x ∈ Z ∩ roofSet G B (L.ends j)) ∧
                  (∀ t,
                      ∀ x ∈ SimpleGraph.Walk.support (w t),
                        x ∈ r.trace.vertices ∨
                          ∃ k : r.touched,
                            x ∈ L.track (L.start (L.firstDeepStage u) k.val.val)) ∧
                    ∀ t,
                      ∀ x ∈ SimpleGraph.Walk.support (w t),
                        x ∈ D.vertices → (x = u ∧ t = none) ∨ (v = some x ∧ x = b t) := by
  let g := L.firstDeepStage u
  let P := L.punctured u v
  obtain ⟨z, p, sp, dis, reach, sink, ends, loc⟩ := r.exists_switched_family distinct
  -- Locate the switched walks within the trace and the tracks they touch.
  have join {t x} (m : x ∈ SimpleGraph.Walk.support (p t)) : x ∈ r.region :=
    r.reach_region
      ((by
        cases t with
        | none => exact Or.inl (Or.inl r.start.symm)
        | some t => exact Or.inr ⟨t, (P.walk t.val).start_mem_support⟩))
      (loc t x m)
  have onTrack (t : r.touched) {x} (m : x ∈ L.track (L.start g t.val.val)) :
    x ∈ Z ∧ x ∉ D.vertices := by
    obtain ⟨z, inner, h⟩ := t.property
    exact
      ⟨cl _ (r.inside inner.left) ⟨_, ⟨_, _, rfl, h⟩, m⟩,
        Set.disjoint_left.mp (r.row_info t).right.left m⟩
  have footprint {t x} (m : x ∈ SimpleGraph.Walk.support (p t)) :
    x ∈ Z ∩ roofSet G B (L.ends g) ∧ (x ∈ D.vertices → x = u ∨ v = some x) := by
    rcases join m with h | ⟨k, m⟩
    · refine ⟨⟨r.inside h, r.roof h⟩, fun old => ?_⟩
      rcases
        (Classical.byContradiction
          (fun no =>
            Set.disjoint_left.mp r.clear ⟨h, no⟩ (Or.inl (Or.inl (Or.inl old))))) with
        eq | ⟨n, sz, eq⟩
      · exact Or.inl (eq.trans r.start)
      · exact
          Or.inr
            (by
              rw [← r.finish, sz]
              exact congrArg some eq.symm)
    · have tr := onTrack k ⟨_, _, rfl, m⟩
      exact ⟨⟨tr.left, L.mem_roof_of_mem_path _ _ m⟩, fun old => (tr.right old).elim⟩
  have selected (t) (k) (eq : P.finish k = z t) : k ∈ r.touched := by
    have mem : z t ∈ SimpleGraph.Walk.support (P.walk k) := eq ▸ (P.walk k).end_mem_support
    rcases join (p t).end_mem_support with h | ⟨l, m⟩
    · exact r.mem_touched h mem
    · exact
        (Classical.byContradiction (fun ne => Set.disjoint_left.mp (P.disjoint ne) m mem)) ▸
          l.property
  -- Extend old row terminals to stage j, retaining the optional trace endpoint.
  obtain ⟨tip, q, hq, apart⟩ := L.exists_disjoint_path_extensions le
  let qual (t) := z t ∈ Set.range P.finish
  let k t (h : qual t) : P.Index := h.choose
  have eq t (h : qual t) : P.finish (k t h) = z t := h.choose_spec
  have ext t (h) : tip (k t h).val ∈ L.ends j := by
    obtain ⟨b, eb, _, _⟩ := (hq (k t h).val).right.left (r.row_info ⟨_,
      selected t _ (eq t h)⟩).right.right
    exact eb.symm ▸ b.property
  let b t := if h : _ then tip (k t h).val else z t
  let w (t) : (G.Walk (r.root t) (b t)) :=
    if h : _ then
      ((p t).append ((q (k t h).val).copy (eq t h) rfl)).copy rfl
        (show b t = tip (k t h).val from dite_eq_left h).symm
    else (p t).copy rfl (show b t = z t from dite_eq_right h).symm
  have mem {t x} (m : x ∈ SimpleGraph.Walk.support (w t)) :
    x ∈ SimpleGraph.Walk.support (p t) ∨
      ∃ (h : qual t),
        x ∈ SimpleGraph.Walk.support (q (k t h).val) ∧ x ∉ roofSet G B (L.ends g) := by
    by_cases h : qual t
    · simp only [w, dite_eq_left h, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.mem_support_append_iff] at m
      rcases m with old | new
      · exact Or.inl old
      · have hn := (congrArg (x ∈ ·) (SimpleGraph.Walk.support_copy _ _ rfl)).mp new
        rcases (hq _).right.right _ hn |>.right.right with e | out
        · exact Or.inl ((e.trans (eq t h)).symm ▸ (p t).end_mem_support)
        · exact Or.inr ⟨h, hn, out⟩
    · simpa only [w, dite_eq_right h, SimpleGraph.Walk.support_copy] using
        Or.inl (b :=
          ∃ (h : qual t),
            x ∈ SimpleGraph.Walk.support (q (k t h).val) ∧ x ∉ roofSet G B (L.ends g))
          m
  have ends' (t) : b t ∈ L.ends j ∨ v = some (b t) := by
    dsimp only [b]
    split
    next h => exact Or.inl (ext t h)
    next h => exact Or.inr ((ends t).resolve_left h)
  -- A visit to the trace endpoint forces the unique sink and needs no extension.
  have endpoint {t x} (m : x ∈ SimpleGraph.Walk.support (p t)) (e : v = some x) :
    x = z t ∧ ¬qual t := by
    have atEnd : ∃ n, r.trace.size = some n ∧ r.trace.junction n = x := by
      have a := r.finish.trans e
      cases sz : r.trace.size with
      | none => simp [sz] at a
      | some n =>
        exact ⟨n, rfl, Option.some.inj (by simpa only [sz, Option.map_some] using a)⟩
    obtain ⟨n, sz, eq⟩ := atEnd
    have out := r.off_ends (Or.inr ⟨n, sz, eq.symm⟩)
    have no {y} : ¬r.trace.splicedEdge x y := by
      rintro f
      rcases r.trace.splicedEdge_iff.mp f with cl | ⟨⟨l, h⟩, _⟩
      · exact
          distinct
            (e.trans
              (congrArg some
                (eq.symm.trans
                  ((r.trace.emits_at_end sz (eq.symm ▸ out) (eq.symm ▸ cl)).trans
                    r.start))))
      · exact out ⟨l, h.subset (by simp)⟩
    have conn {w} (h : Relation.ReflTransGen r.trace.splicedEdge (r.root t) w) :=
      EqvGen.reflTransGen_le_eqvGen _ _ _ h
    have eqz :=
      Diagram.sink_eq_of_eqvGen (D := r.trace.switched)
        (r.trace.switched_isWarp r.safe).next
        (.trans _ _ _ (.symm _ _ (conn (loc t x m))) (conn (reach t))) (fun _ => no)
        (sink t)
    exact ⟨eqz, fun ⟨l, h⟩ => out ((h.trans eqz.symm) ▸ ⟨l, (P.walk l).end_mem_support⟩)⟩
  -- The old roof separates the original walks from the added tails.
  refine ⟨b, _, fun t => (w t).toPath.property, ?_, ends', ?_, ?_, ?_, ?_, ?_⟩
  · intro s t ne
    apply Set.disjoint_left.mpr
    intro x ms mt
    rcases mem ((w s).support_toPath_subset_support ms) with left | ⟨h, a, out⟩ <;>
      rcases mem ((w t).support_toPath_subset_support mt) with right | ⟨h', a', out'⟩
    · exact Set.disjoint_left.mp (dis ne) left right
    · exact out' (footprint left).left.right
    · exact out (footprint right).left.right
    · apply Set.disjoint_left.mp (apart (i := (k s h).val) (j := (k t h').val) ?_) a a'
      intro eq'
      exact
        Set.disjoint_left.mp (dis ne) (p s).end_mem_support
          (((eq s h).symm.trans ((congrArg val eq').trans (eq t h'))).symm ▸
            (p t).end_mem_support)
  · intro strong
    by_cases h : qual none
    · exact (show b none = tip (k none h).val from dite_eq_left h).symm ▸ ext none h
    · apply (ends' none).resolve_right
      intro atB
      have a := r.finish.trans (atB.trans (congrArg some (dite_eq_right h)))
      cases sz : r.trace.size with
      | none => simp [sz] at a
      | some n =>
        exact
          r.strong strong n sz
            ((Option.some.inj (by simpa only [sz, Option.map_some] using a)).symm ▸
              reach none)
  · intro eqV old
    by_cases h : qual none
    · exact
        (((onTrack ⟨_, selected none _ (eq none h)⟩
                ((hq _).right.right _ (q _).end_mem_support).left).right)
            ((show b none = tip (k none h).val from dite_eq_left h) ▸ old)).elim
    · have a := r.finish.trans (eqV.trans (congrArg some (dite_eq_right h)))
      cases sz : r.trace.size with
      | none => simp [sz] at a
      | some n =>
        cases yes : c
        · rfl
        · exact
            (r.strong yes n sz
                ((Option.some.inj (by simpa only [sz, Option.map_some] using a)).symm ▸
                  reach none)).elim
  · intro t x m
    rcases mem ((w t).support_toPath_subset_support m) with old | ⟨h, m, _⟩
    · exact ⟨(footprint old).left.left, L.mono le (footprint old).left.right⟩
    · have on := (hq _).right.right _ m
      exact ⟨(onTrack ⟨_, selected t _ (eq t h)⟩ on.left).left, on.right.left⟩
  · intro t x m
    rcases mem ((w t).support_toPath_subset_support m) with m | ⟨h, m, _⟩
    · exact (join m).imp_right (fun ⟨k, h⟩ => ⟨k, _, _, rfl, h⟩)
    · exact Or.inr ⟨⟨_, selected t _ (eq t h)⟩, ((hq _).right.right _ m).left⟩
  · intro t x m old
    rcases mem ((w t).support_toPath_subset_support m) with hit | ⟨h, m, _⟩
    · rcases (footprint hit).right old with he | he
      · exact
          Or.inl
            ⟨he,
              Classical.byContradiction
                (fun ne =>
                  Set.disjoint_left.mp (dis ne) hit (he.symm ▸ (p none).start_mem_support))⟩
      · have ⟨eqz, no⟩ := endpoint hit he
        exact Or.inr ⟨he, eqz.trans (show b t = z t from dite_eq_right no).symm⟩
    · exact ((onTrack ⟨_, selected t _ (eq t h)⟩ ((hq _).right.right _ m).left).right old).elim
end Ladder.Replacement

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V} {L : Ladder G A B y}

private lemma track_on_rung {i} {t : L.ends i} {x} (on : x ∈ L.track (L.start i t))
    (m : x ∈ roofSet G B (L.ends i)) : x ∈ SimpleGraph.Walk.support (L.path i t) := by
  obtain ⟨j, k, e, h⟩ := on
  rcases le_total i j with le | le
  · obtain ⟨a, s, eq, out⟩ := (L.extends_path i j le k).resolve_left (fun no => no _ h m)
    have same : a = t :=
      Classical.byContradiction
        (fun ne =>
          Set.disjoint_left.mp (L.disjoint i ne) (L.path i a).start_mem_support
            (((L.start_eq_of_support_append eq).symm.trans e).symm ▸
              (L.path i t).start_mem_support))
    exact same ▸ (List.mem_append.mp (eq ▸ h)).resolve_right (fun hs => out _ hs m)
  · obtain ⟨s, eq⟩ :=
      L.exists_support_append_of_inter le (L.path j k).start_mem_support
        (by
          rw [e]
          exact (L.path i t).start_mem_support)
    exact eq ▸ List.mem_append_left _ h

namespace Replacement
variable [WellFoundedLT I] [OrderBot I] {j : I} {D : Diagram V} {Z : Set V} {c u v}
  (r : Replacement (L := L) Z j D c u v)

open scoped Classical in
lemma captured (le : L.firstDeepStage u ≤ j) (ends : r.trace.ends ⊆ D.vertices) {a x : V}
    (src : a ∈ A) (top : a ∈ Set.range (L.start j))
    (clear : Disjoint (L.track a) D.vertices) (on : x ∈ L.track a)
    (hit :
      x ∈ r.trace.vertices ∨
        ∃ k : r.touched, x ∈ L.track (L.start (L.firstDeepStage u) k.val.val)) :
    ∃ k : r.touched, r.root (some k) = a := by
  rcases hit with h | ⟨k, h⟩
  · let g := L.firstDeepStage u
    obtain ⟨t, eq⟩ : a ∈ Set.range (L.start g) :=
      Classical.byContradiction
        (fun no =>
          L.notMem_range_start_of_le le ((L.wave g).sources_subset_roof (Or.inl src)) no
            top)
    let t' : (L.punctured u v).Index :=
      ⟨t,
        (by
          intro w m e
          exact
            Set.disjoint_left.mp clear ⟨g, t, eq, m⟩
              (ends
                (by
                  rcases e with he | he
                  · exact Or.inl (he.trans r.start.symm)
                  · have f := r.finish.trans he
                    cases sz : r.trace.size with
                    | none => simp [sz] at f
                    | some n =>
                      exact
                        Or.inr
                          ⟨n, sz,
                            (Option.some.inj
                                (by simpa only [sz, Option.map_some] using f)).symm⟩)))⟩
    exact ⟨⟨t', r.mem_touched h (track_on_rung (t := t) (eq.symm ▸ on) (r.roof h))⟩, eq⟩
  · exact
      ⟨k,
        Classical.byContradiction
          (fun ne => Set.disjoint_left.mp (L.pairwise_disjoint_track ne) h on)⟩
end Replacement
end Ladder
end Web.CardinalInduction
end PaperLib.Menger
end

end
