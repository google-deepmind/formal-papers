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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Intervals
import Mathlib.Tactic.Choose

/-!
# Ambient vertex sets and admissible traces

Close a seed under the tracks and traces needed for subsequent switches. A
reserve of paths with disjoint interiors makes it possible to avoid previously
used vertices while staying in the ambient set.

## Main definitions

* `Ambient`
* `TraceData`
* `Alignment`

## Main results

* `exists_ambient`
* `exists_reserve`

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

namespace Ladder
open Set Cardinal Order

lemma exists_hammock_reserve {K : Type z} (a : Set K) (inner verts : K → Set V)
    (κ : Cardinal.{z}) :
    ∃ R : Set K,
      DisjointInteriors a inner R ∧
        #R ≤ succ κ ∧
          ((∃ N, DisjointInteriors a inner N ∧ #N = succ κ) → #R = succ κ) ∧
            ∀ Z : Set V, (∀ p ∈ R, verts p ⊆ Z) → ∃ H, IsReserve a inner verts κ Z H := by
  by_cases big : ∃ N, DisjointInteriors a inner N ∧ #N = succ κ
  · have ⟨R, h, card⟩ := big
    have ⟨H, sub, eq⟩ := Cardinal.le_mk_iff_exists_subset.mp (card ▸ le_succ κ)
    exact
      ⟨R, h, card.le, fun _ => card, fun _ ins =>
        ⟨H, ⟨sub.trans h.left, h.right.subset sub⟩, eq.le, fun p m => ins p (sub m),
          Or.inr ⟨eq, R, h, card⟩⟩⟩
  · have ⟨R, h, small, pick⟩ := exists_bounded_disjoint_reserve a inner (succ κ)
    have ⟨H, sub, adm, cap, maximal⟩ := pick κ (le_succ κ)
    exact
      ⟨R, h, small, fun m => (big m).elim, fun _ ins =>
        ⟨H, adm, cap, fun p m => ins p (sub m), maximal⟩⟩
end Ladder

namespace Warp.HoleRouting
open Set Cardinal Order
variable {W Y : Warp G} {X : Set V} (H : HoleRouting W Y X)

/-- A subfamily of size κ⁺ has pairwise disjoint interiors. -/
abbrev HasLargePacking {K : Type z} (a : Set K) (inner : K → Set V) (κ : Cardinal.{z}) :=
  ∃ M, DisjointInteriors a inner M ∧ #M = succ κ

lemma fixed_labels {K : Type z} {valid : Bool → V → Option V → Set K}
    {inner verts : K → Set V} {κ : Cardinal.{z}} {top T Z : Set V} {guide : Diagram V}
    (old :
      H.diagram.IsBlueprint guide W.edge H.connector H.strong A B T Z
        {x | ∃ a : W.holeSources Y X, a.val.fst = x ∧ (H.trace a).size = none} G κ)
    (starts : ∀ a : W.holeSources Y X, a.val.fst ∈ X \ top)
    (ends : ∀ a n, (H.trace a).size = some n → (H.trace a).junction n ∈ X)
    (closed :
      ∀ c,
        ∀ u ∈ X \ top,
          ∀ v : Option V,
            (∀ x ∈ v, x ∈ X) → ∃ M, Ladder.IsReserve (valid c u v) inner verts κ X M)
    (sub : ∀ p, inner p ⊆ verts p) (encode : W.holeSources Y X → K)
    (inter : ∀ a, inner (encode a) ⊆ (H.trace a).interior)
    (visit : ∀ a, (H.trace a).vertices ⊆ verts (encode a))
    (admissible :
      ∀ a c,
        (c = true →
            ∀ n,
              (H.trace a).size = some n →
                ¬Relation.ReflTransGen (H.trace a).splicedEdge a.val.fst
                    ((H.trace a).junction n)) →
          encode a ∈ valid c a.val.fst ((H.trace a).size.map (H.trace a).junction)) :
    H.diagram.IsBlueprint guide G.Adj
      (fun u v => HasLargePacking (valid false u (some v)) inner κ)
      (fun u v => HasLargePacking (valid true u (some v)) inner κ) A B T Z
      (top ∪ {u | HasLargePacking (valid false u none) inner κ}) G κ := by
  -- An escaping trace forces its reserve to contain a large disjoint packing.
  have fill a c
    (hc :
      c = true →
        ∀ n,
          (H.trace a).size = some n →
            ¬Relation.ReflTransGen (H.trace a).splicedEdge a.val.fst ((H.trace a).junction n)) :
    HasLargePacking (valid c a.val.fst ((H.trace a).size.map (H.trace a).junction)) inner κ := by
    have ep : ∀ x ∈ (H.trace a).size.map (H.trace a).junction, x ∈ X := by
      cases sz : (H.trace a).size with
      | none => simp
      | some n => simpa using ends a n sz
    have ⟨M, m⟩ := closed c a.val.fst (starts a) _ ep
    exact
      m.exists_disjointInteriors_of_escape sub (admissible a c hc)
        (fun h => H.trace_leaves a (starts a).left ((visit a).trans h))
        ((H.disjoint_interior a).mono_left (inter a))
  have ord a := fill a false (by simp)
  -- Replace the trace labels by packing conditions, retaining the diagram.
  refine { old with ambient := ?_, rays := ?_, terminals := ?_ }
  · intro x y e
    constructor
    · intro mark
      obtain ⟨i, h⟩ : W.edge x y := (old.ambient e).left mark
      exact SimpleGraph.Walk.adj_of_infix_support h
    · intro un
      obtain ⟨a, n, sz, rfl, rfl⟩ := (old.ambient e).right un
      simpa [sz] using ord a
  · intro r path n
    have ⟨k, le, ⟨a, l, sz, src, dst, nd⟩, un⟩ := old.rays r path n
    refine ⟨k, le, ?_, un⟩
    grind (splits := 3)
  · intro x h
    rcases old.terminals h with ⟨a, rfl, sz⟩ | m
    · exact .inl (.inr (by simpa [sz] using ord a))
    · exact .inr m
end Warp.HoleRouting

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

/-- These stages contain the vertex in their roof but outside the separator. -/
@[expose] def deep (u : V) : Set I :=
  {i | u ∈ roofSet G B (L.ends i) \ L.ends i}

lemma deep_mono {i j : I} (le : i ≤ j) {u : V} (h : i ∈ L.deep u) : j ∈ L.deep u := by
  have sub : roofSet G B (L.ends i) ⊆ roofSet G B (essential G B (L.ends j)) :=
    L.trim j ▸ L.mono le
  -- Membership in a deep stage means lying below the roof off its separator.
  change u ∈ roofSet G B (L.ends j) \ L.ends j
  simpa only [← L.trim j] using roof_sdiff_subset_of_essential sub h
variable [WellFoundedLT I] [Nonempty I]

open scoped Classical in
/-- Choose the first stage with the vertex strictly under its roof, or any if none. -/
@[expose] def firstDeepStage (u : V) : I :=
  if h : (L.deep u).Nonempty then wellFounded_lt.min _ h else Classical.arbitrary I

open scoped Classical in
lemma firstDeepStage_spec {u : V} (h : (L.deep u).Nonempty) :
    IsLeast (L.deep u) (L.firstDeepStage u) := by
  rw [firstDeepStage, dite_eq_left h]
  exact
    ⟨wellFounded_lt.min_mem _ _, fun _ m => le_of_not_gt (wellFounded_lt.not_lt_min _ m)⟩

open scoped Classical in
lemma firstDeepStage_between {i j : I} {u : V} (m : u ∈ L.slab i j) (off : u ∉ L.ends j) :
    i < L.firstDeepStage u ∧ L.firstDeepStage u ≤ j := by
  have g := L.firstDeepStage_spec ⟨j, ⟨m.right, off⟩⟩
  exact ⟨lt_of_not_ge (fun le => m.left (L.deep_mono le g.left)), g.right ⟨m.right, off⟩⟩
end Ladder

/-- A trace records its initial vertex, optional final vertex and countable support. -/
structure TraceData (V : Type z) where
  /-- This vertex starts the trace. -/
  start : V
  /-- A finite trace specifies a final vertex. -/
  finish : Option V
  /-- This set records the vertices of the trace. -/
  vertices : Set V
  small : vertices.Countable

namespace TraceData

/-- Collect the initial vertex and the optional final vertex. -/
@[expose] def ends (u : V) (v : Option V) : Set V :=
  {x | x = u ∨ v = some x}

/-- Remove the specified ends from the recorded vertex set. -/
@[expose] def interior (d : TraceData V) :=
  d.vertices \ ends d.start d.finish
end TraceData

namespace AlternatingPath
variable {W Y : Warp G} (Q : AlternatingPath W Y)

lemma countable_vertices : Q.vertices.Countable := by
  apply
    ((Set.countable_singleton (Q.junction 0)).union
        (Set.countable_iUnion
          (fun j : ℕ => (SimpleGraph.Walk.support (Q.link j)).finite_toSet.countable))).mono
  rintro x (h | ⟨j, _, h⟩)
  · exact .inl h
  · exact .inr (Set.mem_iUnion.mpr ⟨j, h⟩)

/-- Record the ends and countable vertex set of the alternating trace. -/
@[expose] def data : TraceData V :=
  ⟨Q.junction 0, Q.size.map Q.junction, _, Q.countable_vertices⟩

lemma data_interior : Q.data.interior = Q.interior := by
  have ends : TraceData.ends (Q.junction 0) (Q.size.map Q.junction) = Q.ends := by
    ext x
    cases h : Q.size <;> simp [TraceData.ends, AlternatingPath.ends, h, eq_comm]
  exact congrArg (Q.vertices \ ·) ends
end AlternatingPath

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {y : I → V}
  (L : Ladder G A B y)

open scoped Classical in
/-- Keep the paths at the chosen stage that avoid both specified ends. -/
@[expose] def punctured (u : V) (v : Option V) :=
  (L.stagePaths (L.firstDeepStage u)).away (TraceData.ends u v)

open scoped Classical in
/-- These records describe safe traces in the chosen roof with the required strength. -/
@[expose] def valid (c : Bool) (u : V) (v : Option V) : Set (TraceData V) :=
  {d |
    d.start = u ∧
      d.finish = v ∧
        d.vertices ⊆ roofSet G B (L.ends (L.firstDeepStage u)) ∧
          ∃ (W : Warp G) (Q : AlternatingPath W (L.punctured u v)),
            Q.data = d ∧
              Nonempty Q.SafeIntervals ∧
                (c = true →
                  ∀ n,
                    Q.size = some n →
                      ¬Relation.ReflTransGen Q.splicedEdge u (Q.junction n))}

/-- Exclude the diagram, its tracks, changing tracks and tracks added earlier. -/
@[expose] def forbidden (D : Diagram V) (i j : I) : Set V :=
  ((D.vertices ∪ ⋃ x : D.vertices, L.trackThrough x.val) ∪ L.differingTracks i j) ∪
    L.earlier j

omit [Nonempty I] in
private lemma mk_forbidden_le [IsRegularCardinalOrder I] {κ : Cardinal.{z}}
    (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ) (reg : L.NoStationaryOmission)
    {D : Diagram V} (w : D.IsWarp) (sm : #D.sources ≤ κ) (i j : I) :
    #(L.forbidden D i j) ≤ κ := by
  have d := w.mk_vertices_le_of_mk_sources_le inf sm
  exact
    mk_union_le_of_bounded inf
      (mk_union_le_of_bounded inf
        (mk_union_le_of_bounded inf d
          (mk_iUnion_le_of_bounded inf d _
            (fun x =>
              (Cardinal.le_aleph0_iff_set_countable.mpr (L.countable_trackThrough _)).trans
                inf)))
        (L.mk_differingTracks_le inf cf reg i j))
      (L.mk_earlier_le inf cf j)

open scoped Classical in
lemma exists_clear_trace [IsRegularCardinalOrder I] {κ : Cardinal.{z}}
    (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ) (reg : L.NoStationaryOmission)
    {D : Diagram V} (w : D.IsWarp) (sm : #D.sources ≤ κ) (j : I) {c u v}
    (M : Set (TraceData V)) (adm : DisjointInteriors (L.valid c u v) TraceData.interior M)
    (card : #M = succ κ) :
    ∃ d ∈ M,
      d ∈ L.valid c u v ∧ Disjoint d.interior (L.forbidden D (L.firstDeepStage u) j) := by
  obtain ⟨d, h, clear⟩ :=
    adm.exists_disjoint_of_mk_lt _
      ((L.mk_forbidden_le inf cf reg w sm _ j).trans_lt (card ▸ lt_succ κ))
  exact ⟨d, h, adm.left h, clear⟩
end Ladder

namespace TerminalWalks
open Set Cardinal Order

/-- A safe trace in the roof of the rung must realize each admissible record. -/
@[expose] def admissible (r : TerminalWalks G) (B : Set V) (c : Bool) (u : V) (v : Option V) :
    Set (TraceData V) :=
  {d |
    ∃ (p : ∀ k, (r.walk k).IsPath) (a : DisjointWalks r.walk),
      let Y : Warp G := ⟨r.terminals, r.start, val, r.walk, p, a⟩
      d.start = u ∧
        d.finish = v ∧
          d.vertices ⊆ roofSet G B r.terminals ∧
            ∃ (W : Warp G) (Q : AlternatingPath W (Y.away (TraceData.ends u v))),
              Q.data = d ∧
                Nonempty Q.SafeIntervals ∧
                  (c = true →
                    ∀ n,
                      Q.size = some n →
                        ¬Relation.ReflTransGen Q.splicedEdge u (Q.junction n))}

/-- Select a bounded family of admissible traces with disjoint interiors. -/
@[expose] def reserve (r : TerminalWalks G) (B : Set V) (κ : Cardinal.{z}) (c : Bool) (u : V)
    (v : Option V) : Set (TraceData V) :=
  (Ladder.exists_hammock_reserve (r.admissible B c u v) TraceData.interior
      TraceData.vertices κ).choose

/-- This set collects the vertices of the selected admissible traces. -/
@[expose] def reserved (r : TerminalWalks G) (B : Set V) (κ : Cardinal.{z}) (c : Bool) (u : V)
    (v : Option V) : Set V :=
  ⋃ d : r.reserve B κ c u v, d.val.vertices

private lemma mk_reserved_le (r : TerminalWalks G) (B : Set V) (κ : Cardinal.{z})
    (inf : Cardinal.aleph0 ≤ κ) (c : Bool) (u : V) (v : Option V) :
    #(r.reserved B κ c u v) ≤ succ κ :=
  mk_iUnion_le_of_bounded (inf.trans (le_succ κ))
    (Ladder.exists_hammock_reserve (r.admissible B c u v) TraceData.interior
            TraceData.vertices κ).choose_spec.right.left
    _
    (fun d =>
      (Cardinal.le_aleph0_iff_set_countable.mpr d.val.small).trans (inf.trans (le_succ κ)))

/-- Deleting this path outside the strict roof preserves an unhindered residual web. -/
@[expose] def IsSafePath (T B : Set V) (u : V) (D : Set V) : Prop :=
  ∃ b ∈ B,
    ∃ p : SimpleGraph.Walk G u b,
      p.IsPath ∧
        D = {x | x ∈ SimpleGraph.Walk.support p} ∧
          D ⊆ (roofSet G B T \ T)ᶜ ∧
            (∀ x ∈ D, x ∈ T → x = u) ∧ IsFreeAfterDeleting G T B ((roofSet G B T \ T) ∪ D)

private lemma exists_safe_path (T B : Set V) (u : V) (h : u ∈ T)
    (free :
      let U := (roofSet G B T \ T)ᶜ;
      IsFree (G.induce U) (val ⁻¹' T) (val ⁻¹' B)) :
    ∃ D, IsSafePath (G := G) T B u D := by
  let F := roofSet G B T \ T
  let U := Fᶜ
  have ⟨b, hb, p, sp, only, rem⟩ := free.hasRemovablePath ⟨⟨u, fun m => m.right h⟩, h⟩
  let emb := SimpleGraph.Embedding.induce (G := G) U
  let q := p.map emb.toHom
  let D : Set V := {x | x ∈ SimpleGraph.Walk.support q}
  have eq : D = val '' {z | z ∈ SimpleGraph.Walk.support p} := by
    ext x
    -- The lifted path uses the inclusion of the induced subgraph.
    change x ∈ SimpleGraph.Walk.support (p.map _) ↔ _
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rfl
  refine ⟨D, b.val, hb, q, sp.map emb.injective, rfl, ?_, ?_, ?_⟩
  · rw [eq]
    rintro _ ⟨t, _, rfl⟩
    exact t.property
  · rw [eq]
    rintro _ ⟨t, ht, rfl⟩ m
    exact congrArg val (only _ ht m)
  · rw [eq]
    exact rem.preimage_iso (deleteImageIso G F {z | z ∈ SimpleGraph.Walk.support p})

open scoped Classical in
/-- Choose the support of a safe path if one exists and the empty set otherwise. -/
private def safeSet (G : SimpleGraph V) (T B : Set V) (u : V) : Set V :=
  if h : ∃ D, IsSafePath (G := G) T B u D then h.choose else ∅

private lemma safeSet_spec {T : Set V} {u : V} (h : ∃ D, IsSafePath (G := G) T B u D) :
    IsSafePath (G := G) T B u (safeSet G T B u) := by
  simpa only [safeSet, dite_eq_left h] using h.choose_spec

open scoped Classical in
private lemma safeSet_countable (T B : Set V) (u : V) : (safeSet G T B u).Countable := by
  by_cases h : ∃ D, IsSafePath (G := G) T B u D
  · have ⟨b, _, p, _, eq, _⟩ := safeSet_spec h
    exact eq ▸ (SimpleGraph.Walk.support p).finite_toSet.countable
  · simp [safeSet, h]
end TerminalWalks

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [Nonempty I] {y : I → V}
  (L : Ladder G A B y)

open scoped Classical in
private lemma valid_eq_admissible (c : Bool) (u : V) (v : Option V) :
    L.valid c u v = (L.rung (L.firstDeepStage u)).admissible B c u v := by
  ext d
  exact ⟨fun h => ⟨L.simple _, L.disjoint _, h⟩, fun ⟨_, _, h⟩ => h⟩
end Ladder

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  [NoMaxOrder I] [OrderBot I] [Nonempty V]

open scoped Classical in
/-- A bounded set contains the required tracks, safe paths and reserved traces. -/
structure Ambient {y : I → V} (L : Ladder G A B y) (Z : Set V) (κ : Cardinal.{z}) :
    Prop where
  small : #Z ≤ succ κ
  roof : ∀ u ∈ Z, ∃ i, u ∈ roofSet G B (L.ends i)
  changes : ∀ i j, L.differingTracks i j ⊆ Z
  earlier : ∀ j, L.earlier j ⊆ Z
  tracks : ∀ u ∈ Z, L.trackThrough u ⊆ Z
  safe :
    ∀ i u,
      u ∈ L.ends i → u ∈ Z → ∃ D ⊆ Z, TerminalWalks.IsSafePath (G := G) (L.ends i) B u D
  reserved :
    ∀ c u,
      u ∈ Z →
        ∀ v : Option V,
          (∀ x ∈ v, x ∈ Z) → ((L.rung (L.firstDeepStage u)).reserved B κ c u v) ⊆ Z

open scoped Classical in
lemma exists_ambient (free : IsFree G A B) {κ : Cardinal.{z}} (inf : Cardinal.aleph0 ≤ κ)
    (cf : cof I = succ κ) (seed : Set V) (sm : #seed ≤ succ κ) :
    ∃ (y : I → V) (L : Ladder G A B y) (Z : Set V),
      seed ⊆ Z ∧
        Ambient L Z κ ∧
          (∀ i, IsFree (G.induce (L.remainderAt i)) (val ⁻¹' L.ends i) (val ⁻¹' B)) ∧
            ∀ i C K,
              C ⊆ roofSet G B (L.ends i) →
                IsWave G C B K → roofSet G B K ⊆ roofSet G B (L.ends i) := by
  let K := cof I
  have eqK : K = succ κ := cf
  have hi : Cardinal.aleph0 < K := inf.trans_lt (eqK ▸ lt_succ κ)
  -- Cap each exceptional set so the closure operation stays within the size bound.
  let cap (S : Set V) := if #S ≤ K then S else ∅
  have bound (S : Set V) : #(cap S) ≤ K := by
    dsimp [cap]
    split <;> simp_all
  let path (r : TerminalWalks G) (k : r.terminals) : Set V :=
    {z | z ∈ SimpleGraph.Walk.support (r.walk k)}
  let R (r : TerminalWalks G) (u : V) (v : Option V) :=
    r.reserved B κ false u v ∪ r.reserved B κ true u v
  have rb (r) u v : #(R r u v) ≤ K :=
    mk_union_le_of_bounded hi.le (eqK ▸ r.mk_reserved_le B κ inf false u v)
      (eqK ▸ r.mk_reserved_le B κ inf true u v)
  -- Close the ladder range under path intersections, safe paths and both reserves.
  have ⟨y, L, Z, D, sd, zs, yr, _, ds, batch, add, fr, dom⟩ :=
    exists_ladder_with_closed_range hi G A B seed (cf ▸ sm)
      (fun (r t : TerminalWalks G) (D : Set V) =>
        (cap (r.start '' {k | r.start k ∉ Set.range t.start}) ∪
            cap (pathsMeeting (path r) D)) ∪
          ⋃ u : D,
            (TerminalWalks.safeSet G r.terminals B u.val ∪ R r u.val none) ∪
              ⋃ v : D, R r u.val (some v.val))
      (by
        intro r t D h
        exact
          mk_union_le_of_bounded hi.le (mk_union_le_of_bounded hi.le (bound _) (bound _))
            (mk_iUnion_le_of_bounded hi.le h.le _
              (fun u =>
                mk_union_le_of_bounded hi.le
                  (mk_union_le_of_bounded hi.le
                    ((Cardinal.le_aleph0_iff_set_countable.mpr
                          (TerminalWalks.safeSet_countable _ _ _)).trans
                      hi.le)
                    (rb ..))
                  (mk_iUnion_le_of_bounded hi.le h.le _ (fun v => rb ..)))))
  have single {u : V} (h : u ∈ Z) : ∃ k, u ∈ D k := by
    have ⟨k, m⟩ :=
      batch { u } (Set.singleton_subset_iff.mpr h)
        ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_singleton u)).trans_lt hi)
    exact ⟨k, m rfl⟩
  -- Disjointness bounds the paths meeting a small set, so the cap loses none.
  have row (i) (t) {x} (m : x ∈ SimpleGraph.Walk.support (L.path i t)) (h : x ∈ Z) :
    path (L.rung i) t ⊆ Z := by
    have ⟨k, hit⟩ := single h
    intro z n
    apply add i i k (Or.inl (Or.inr ?_))
    rw [show cap _ = _ from
        ite_eq_left
          (mk_pathsMeeting_le hi.le (ds k).left.le
            (fun q =>
              (Cardinal.le_aleph0_iff_set_countable.mpr
                    (SimpleGraph.Walk.support (L.path i q)).finite_toSet.countable).trans
                hi.le)
            (L.disjoint i))]
    exact subset_pathsMeeting_of_mem (paths := path (L.rung i)) hit m n
  have track {u x} (m : x ∈ L.track u) (h : x ∈ Z) : L.track u ⊆ Z := by
    obtain ⟨i, t, rfl, m⟩ := m
    rintro z ⟨j, k, eq, hz⟩
    exact
      row j k (L.path j k).start_mem_support
        (eq.symm ▸ row i t m h (L.path i t).start_mem_support) hz
  -- The omitted starts are small by the absence of stationary omissions.
  have missing (i j : I) : L.missingTracks i j ⊆ Z := by
    rintro x ⟨t, off, h⟩
    apply track (x := L.start i t) ⟨i, t, rfl, (L.path i t).start_mem_support⟩ _ h
    apply add i j ⊥ (Or.inl (Or.inl ?_))
    rw [show cap _ = _ from
        ite_eq_left
          (Cardinal.mk_image_le.trans
            (L.mk_ends_with_omitted_start_lt_cof hi
                (L.noStationaryOmission_of_unhindered free hi) i j).le)]
    exact ⟨t, off, rfl⟩
  refine
    ⟨y, L, Z, sd,
      ⟨cf ▸ zs, ?_, fun i j => Set.union_subset (missing i j) (missing j i), ?_, ?_, ?_,
        ?_⟩,
      fr, dom⟩
  · intro z h
    obtain ⟨i, rfl⟩ := yr.ge h
    have ⟨j, lt⟩ := exists_gt i
    exact ⟨j, (L.wave j).sources_subset_roof (Or.inr ⟨i, lt, rfl⟩)⟩
  · intro j x m
    have ⟨k, i, t, eq, on⟩ := Set.mem_iUnion.mp m
    exact row i t (L.path i t).start_mem_support (yr.le ⟨k.val, eq.symm⟩) on
  · rintro u h x ⟨v, m, n⟩
    exact track m h n
  · intro i u hu hz
    have ⟨k, hit⟩ := single hz
    refine
      ⟨_, ?_, TerminalWalks.safeSet_spec (TerminalWalks.exists_safe_path _ _ _ hu (fr i))⟩
    exact fun x m => add i i k (Or.inr (Set.mem_iUnion.mpr ⟨⟨u, hit⟩, Or.inl (Or.inl m)⟩))
  · intro c u hu v hv
    let i := L.firstDeepStage u
    have sub : (L.rung i).reserved B κ c u v ⊆ R (L.rung i) u v := by
      cases c <;>
        first
        | exact Set.subset_union_left
        | exact Set.subset_union_right
    apply sub.trans
    cases v with
    | none =>
      have ⟨k, hk⟩ := single hu
      intro x m
      exact add i i k (Or.inr (Set.mem_iUnion.mpr ⟨⟨u, hk⟩, Or.inl (Or.inr m)⟩))
    | some
      v =>
      have ⟨k, hk⟩ :=
        batch _ (Set.insert_subset hu (Set.singleton_subset_iff.mpr (hv v rfl)))
          ((Cardinal.le_aleph0_iff_set_countable.mpr
                ((Set.countable_singleton v).insert u)).trans_lt
            hi)
      intro x m
      exact
        add i i k
          (Or.inr
            (Set.mem_iUnion.mpr
              ⟨⟨u, hk (Set.mem_insert ..)⟩,
                Or.inr (Set.mem_iUnion.mpr ⟨⟨v, hk (Set.mem_insert_of_mem u rfl)⟩, m⟩)⟩))

namespace Ambient

omit [IsRegularCardinalOrder I] [NoMaxOrder I] [Nonempty V]
variable {Z : Set V} {y : I → V} {L : Ladder G A B y} {κ : Cardinal.{z}}

open scoped Classical in
lemma exists_reserve (a : Ambient L Z κ) (c : Bool) (u : V) (hu : u ∈ Z) (v : Option V)
    (hv : ∀ x ∈ v, x ∈ Z) :
    ∃ M, IsReserve (L.valid c u v) TraceData.interior TraceData.vertices κ Z M := by
  rw [L.valid_eq_admissible]
  exact
    (exists_hammock_reserve ((L.rung (L.firstDeepStage u)).admissible B c u v)
                TraceData.interior TraceData.vertices κ).choose_spec.right.right.right
      Z (fun d hd x m => a.reserved c u hu v hv (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, m⟩))

open scoped Classical in
lemma large_inside (a : Ambient L Z κ) (c : Bool) (u : V) (hu : u ∈ Z) (v : Option V)
    (hv : ∀ x ∈ v, x ∈ Z)
    (big : Warp.HoleRouting.HasLargePacking (L.valid c u v) TraceData.interior κ) :
    ∃ M,
      DisjointInteriors (L.valid c u v) TraceData.interior M ∧
        #M = succ κ ∧ ∀ d ∈ M, d.vertices ⊆ Z := by
  rw [L.valid_eq_admissible] at big ⊢
  have h :=
    exists_hammock_reserve ((L.rung (L.firstDeepStage u)).admissible B c u v)
      TraceData.interior TraceData.vertices κ
  exact
    ⟨_, h.choose_spec.left, h.choose_spec.right.right.left big, fun d hd x m =>
      a.reserved c u hu v hv (Set.mem_iUnion.mpr ⟨⟨d, hd⟩, m⟩)⟩
end Ambient
end Ladder

namespace AlternatingPath
open Set

private lemma walk_closed {a b : V} (p : SimpleGraph.Walk G a b) (P : Set V) (h : a ∈ P)
    (step : ∀ x y, [x, y] <:+: (SimpleGraph.Walk.support p) → x ∈ P → y ∈ P) :
    ∀ x ∈ SimpleGraph.Walk.support p, x ∈ P := by
  induction p with
  | nil => simpa using h
  | @cons a b c e q
    ih =>
    have sub : (SimpleGraph.Walk.support q) <:+: a :: (SimpleGraph.Walk.support q) :=
      List.IsSuffix.isInfix ⟨[a], rfl⟩
    have pair : [a, b] <:+: a :: (SimpleGraph.Walk.support q) := by
      rw [← q.cons_tail_support]
      exact List.IsPrefix.isInfix ⟨_, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact h
    · exact ih (step a b pair h) (fun x y f => step x y (f.trans sub)) x m

lemma tail_ne_end {a b x y : V} {p : SimpleGraph.Walk G a b} (h : p.IsPath)
    (e : [x, y] <:+: (SimpleGraph.Walk.support p)) : x ≠ b := by
  have adj := SimpleGraph.Walk.adj_of_infix_support e
  have eq : [x, y] = SimpleGraph.Walk.support adj.toWalk := rfl
  intro same
  exact
    adj.ne
      (same.trans
        ((Warp.endpoints_of_infix (p := adj.toWalk) (eq ▸ e) h).right
            (same ▸ adj.toWalk.start_mem_support)).symm)
variable {W Y : Warp G} (Q : AlternatingPath W Y)

private lemma vertices_subset_roof {T : Set V} (start : Q.junction 0 ∈ roofSet G B T \ T)
    (s : Q.SafeIntervals) (gate : ∀ x ∈ T, x ∈ Y.vertices ∨ ∀ z, ¬Q.forwardEdge x z)
    (backward : ∀ {x y}, Y.edge x y → y ∈ roofSet G B T → x ∈ roofSet G B T \ T) :
    Q.vertices ⊆ roofSet G B T := by
  let R := roofSet G B T
  -- Track both containment in the roof and strict containment after a reverse link.
  have go (j : ℕ) :
    Q.liveAt j →
      (∀ x ∈ SimpleGraph.Walk.support (Q.link j), x ∈ R) ∧
        (Q.backward j = true → Q.junction (j + 1) ∈ R \ T) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro live
      have prior (k) (lt : k < j) := ih k lt (fun n sz => lt.trans (live n sz))
      have fromR : Q.junction j ∈ R := by
        cases j with
        | zero => exact start.left
        | succ k => exact (prior k (Nat.lt_succ_self _)).left _ (Q.link k).end_mem_support
      cases dir : Q.backward j with
      | true =>
        obtain ⟨i, f⟩ := Q.reverse_infix j live dir
        have stayed :=
          walk_closed _ ({Q.junction j} ∪ (R \ T)) (Or.inl rfl)
            (by
              intro x y e m
              have rev : [y, x] <:+: (SimpleGraph.Walk.support (Q.link j).reverse) := by
                simpa using e.reverse
              exact
                Or.inr (backward ⟨i, rev.trans f⟩ (m.elim (fun eq => eq ▸ fromR) And.left)))
        exact
          ⟨fun x m => (stayed x m).elim (fun eq => eq ▸ fromR) And.left, fun _ =>
            (stayed _ (Q.link j).end_mem_support).resolve_left (Q.ne_next j live).symm⟩
      |
        false =>
        have deep : Q.junction j ∉ T := by
          cases j with
          | zero => exact start.right
          | succ k =>
            have alt := Q.alternates k live
            exact
              ((prior k (Nat.lt_succ_self _)).right (by cases h : Q.backward k <;> simp_all)).right
        obtain ⟨t, frag⟩ := Q.forward_infix j live dir
        refine ⟨walk_closed _ R fromR ?_, by simp⟩
        intro x y edge old
        -- A forward exit at the separator would require an earlier reverse crossing.
        have no : x ∉ T := by
          intro ht
          obtain ⟨k, hit⟩ : x ∈ Y.vertices :=
            (gate x ht).resolve_right (fun stop => stop y (⟨j, live, dir, edge⟩))
          obtain ⟨n, ok, eq⟩ := List.mem_iff_getElem.mp hit
          have pos := List.getElem?_eq_some_iff.mpr ⟨ok, eq⟩
          obtain ⟨a, b, oa, ob, r, reverseLive, rb, red⟩ :=
            s.source_reversed (⟨j, live, dir, edge⟩) pos
          have ax := Option.some.inj (oa.symm.trans pos)
          subst a
          have redmem (z) (mem : z ∈ [x, b]) : z ∈ SimpleGraph.Walk.support (Q.link r) := by
            simpa using red.subset mem
          have meet :=
            Q.cross j r live reverseLive dir rb x (edge.subset (by simp))
              (redmem _ (by simp))
          have ns : x ≠ Q.junction j := fun e => deep (e ▸ ht)
          have ne :=
            tail_ne_end
              ((SimpleGraph.Walk.isPath_def _).mpr
                ((W.isPath t).support_nodup.sublist frag.sublist))
              edge
          exact
            (backward
                  (by
                    obtain ⟨k, p⟩ := Q.reverse_infix r reverseLive rb
                    exact ⟨k, red.trans p⟩)
                  ((prior r
                        (by
                          unfold allowedCrossing at meet
                          rcases meet with m | m | m | m | m <;> grind)).left
                    _ (redmem _ (by simp)))).right
              ht
        -- Prepend the forward edge and discard its source, which is off the separator.
        intro b hb p
        obtain ⟨v, m, ht⟩ := old b hb (.cons (SimpleGraph.Walk.adj_of_infix_support edge) p)
        exact ⟨v, (List.mem_cons.mp m).resolve_left (fun eq => no (eq ▸ ht)), ht⟩
  rintro x (rfl | ⟨j, l, m⟩)
  · exact start.left
  · exact (go j l).left x m
end AlternatingPath

namespace AlternatingPath
variable {W Y : Warp G} (Q : AlternatingPath W Y)

lemma emits_at_end {n z} (sz : Q.size = some n) (off : Q.junction n ∉ Y.vertices)
    (edge : Q.forwardEdge (Q.junction n) z) : Q.junction n = Q.junction 0 := by
  have ⟨j, live, dir, edge⟩ := edge
  have lt := live n sz
  cases n with
  | zero => omega
  | succ k =>
    have lk : Q.liveAt k := by simp [AlternatingPath.liveAt, sz]
    have last : Q.backward k = false := by
      cases h : Q.backward k
      · rfl
      · have ⟨i, f⟩ := Q.reverse_infix k lk h
        exact (off ⟨i, f.subset (Q.link k).reverse.start_mem_support⟩).elim
    have ⟨t, f⟩ := Q.forward_infix j live dir
    have ne :=
      tail_ne_end
        ((SimpleGraph.Walk.isPath_def _).mpr ((W.isPath t).support_nodup.sublist f.sublist))
        edge
    have jk : j ≠ k := fun eq => ne (eq ▸ rfl)
    have eq :=
      ((Q.overlap j k live lk jk (dir.trans last.symm) _ (edge.subset (by simp))
              (Q.link k).end_mem_support).resolve_right
          (fun m => ne m.left)).left
    cases j with
    | zero => exact eq
    | succ j =>
      have alt := Q.alternates j live
      have ⟨i, f⟩ :=
        Q.reverse_infix j (fun n s => Nat.lt_of_succ_lt (live n s))
          (by cases h : Q.backward j <;> simp_all)
      exact (off (eq.symm ▸ ⟨i, f.subset (Q.link j).reverse.start_mem_support⟩)).elim
end AlternatingPath

namespace Warp.HoleRouting
variable {W Y : Warp G} {X : Set V} (H : HoleRouting W Y X)

private lemma emits_in_deleted (a) {x z} (hx : x ∈ X) (e : (H.trace a).forwardEdge x z) :
    x = a.val.fst := by
  have ⟨j, l, _, edge⟩ := e
  rcases H.boundary a j l x (edge.subset (by simp)) hx with eq | ⟨n, sz, rfl⟩
  · exact eq.trans (H.start a)
  · exact ((H.trace a).emits_at_end sz (H.finish a n sz).right e).trans (H.start a)

private lemma trace_vertices_subset_roof (a) {T : Set V} (h : a.val.fst ∈ roofSet G B T \ T)
    (gate : T \ X ⊆ (Y.away X).vertices)
    (back : ∀ {x y}, (Y.away X).edge x y → y ∈ roofSet G B T → x ∈ roofSet G B T \ T) :
    (H.trace a).vertices ⊆ roofSet G B T := by
  apply (H.trace a).vertices_subset_roof ((H.start a).symm ▸ h) (H.safe a).some _ back
  intro x ht
  by_cases hx : x ∈ X
  · exact .inr (fun v e => h.right (H.emits_in_deleted a hx e ▸ ht))
  · exact .inl (gate ⟨ht, hx⟩)
end Warp.HoleRouting

namespace Ladder
open Set
variable {I : Type z} [LinearOrder I] {y : I → V} {L : Ladder G A B y} {i j g : I}
  {X : Set V} {Y : Warp G}

namespace IsSlice
variable (s : L.IsSlice i j X Y)

include s

private lemma back_roof {x v} (e : (Y.away X).edge x v) (m : v ∈ roofSet G B (L.ends g)) :
    x ∈ roofSet G B (L.ends g) \ L.ends g := by
  have ⟨l, h⟩ := e
  have ⟨k, t, _, _, eq⟩ := s.rows l.val
  have sub :
    (SimpleGraph.Walk.support (Y.walk l.val)) <:+: (SimpleGraph.Walk.support (L.path j t)) :=
    ⟨_, [], by simpa using eq.symm⟩
  have f := h.trans sub
  exact
    L.fst_mem_roof_sdiff_of_snd_mem_roof t
      (show ⟨(x, v), SimpleGraph.Walk.adj_of_infix_support f⟩ ∈ (L.path j t).darts from
        Walk.mem_darts_iff_fst_snd_infix_support.mpr f)
      m

lemma exists_common_row (ig : i ≤ g) (gj : g ≤ j) (aux : L.earlier j ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (t : L.ends g) (out : t.val ∉ X) :
    ∃ (l : Y.Index) (k : L.ends i) (r : L.ends j) (tail : List V),
      L.start i k = L.start g t ∧
        (SimpleGraph.Walk.support (L.path j r)) =
            (SimpleGraph.Walk.support (L.path i k)).dropLast ++
              (SimpleGraph.Walk.support (Y.walk l)) ∧
          (SimpleGraph.Walk.support (L.path j r)) =
            SimpleGraph.Walk.support (L.path g t) ++ tail := by
  let u := L.start g t
  obtain ⟨k, ek⟩ : u ∈ Set.range (L.start i) :=
    Classical.byContradiction
      (fun no =>
        L.notMem_range_start_of_le ig
          ((L.wave i).sources_subset_roof
            (Or.inl
              (by
                rcases L.src g t with h | ⟨k, lt, eq⟩
                · exact h
                · exact
                    (out
                        (aux
                          (Set.mem_iUnion.mpr
                            ⟨⟨k, lt.trans_le gj⟩,
                              eq.symm ▸
                                ⟨g, t, rfl, (L.path g t).end_mem_support⟩⟩))).elim)))
          no ⟨t, rfl⟩)
  have ⟨l, el⟩ :=
    s.starts.ge
      ⟨k.property, fun h =>
        out
          (close _ h
            ⟨u, ⟨i, k, ek, (L.path i k).end_mem_support⟩,
              ⟨g, t, rfl, (L.path g t).end_mem_support⟩⟩)⟩
  have ⟨k', r, el', er, split⟩ := s.rows l
  have kk := Subtype.ext (el'.symm.trans el)
  subst k'
  obtain ⟨tail, pref⟩ :=
    L.exists_support_append_of_inter gj (L.path g t).start_mem_support
      (by
        rw [← show L.start j r = L.start g t from er.trans ek]
        exact (L.path j r).start_mem_support)
  exact ⟨l, k, r, tail, ek, split, pref⟩

omit s in
lemma drop_deep (k : L.ends i) {x : V}
    (mem : x ∈ (SimpleGraph.Walk.support (L.path i k)).dropLast) :
    x ∈ roofSet G B (L.ends i) \ L.ends i := by
  have ⟨d, hd, eq⟩ := List.mem_map.mp ((L.path i k).map_fst_darts.symm ▸ mem)
  exact
    eq ▸
      L.fst_mem_roof_sdiff_of_snd_mem_roof k hd
        (L.mem_roof_of_mem_path i k ((L.path i k).dart_snd_mem_support_of_mem_darts hd))

private lemma covers (ig : i ≤ g) (gj : g ≤ j) (aux : L.earlier j ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) : L.ends g \ X ⊆ (Y.away X).vertices := by
  rintro x ⟨top, out⟩
  let t : L.ends g := ⟨x, top⟩
  have ⟨l, k, r, tail, _, split, pref⟩ := s.exists_common_row ig gj aux close t out
  exact
    ⟨⟨l, s.avoids l⟩,
      (List.mem_append.mp
            (split ▸
              (pref ▸ List.mem_append_left _ (L.path g t).end_mem_support))).resolve_left
        (by
          intro mem
          exact (L.deep_mono ig (drop_deep k mem)).right top)⟩
end IsSlice

open scoped Classical in
lemma trace_subset_first_roof [WellFoundedLT I] [Nonempty I] {W : Warp G}
    (H : Warp.HoleRouting W Y X) (a) (s : L.IsSlice i j X Y) (aux : L.earlier j ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (m : a.val.fst ∈ L.slab i j)
    (off : a.val.fst ∉ L.ends j) :
    (H.trace a).vertices ⊆ roofSet G B (L.ends (L.firstDeepStage a.val.fst)) := by
  have ⟨ig, gj⟩ := L.firstDeepStage_between m off
  exact
    H.trace_vertices_subset_roof a (L.firstDeepStage_spec ⟨j, m.right, off⟩).left
      (s.covers ig.le gj aux close) (fun e h => s.back_roof e h)
end Ladder

namespace AlternatingPath
variable {W Y : Warp G} (Q : AlternatingPath W Y)

/-- The edge occurs in the reverse of a backward link of the trace. -/
@[expose] def reversedEdge (x y : V) :=
  ∃ j,
    Q.liveAt j ∧
      Q.backward j = true ∧ [x, y] <:+: (SimpleGraph.Walk.support (Q.link j).reverse)

lemma reversedEdge_edge {x y} (h : Q.reversedEdge x y) : Y.edge x y := by
  have ⟨j, l, b, h⟩ := h
  have ⟨i, f⟩ := Q.reverse_infix j l b
  exact ⟨i, h.trans f⟩

private lemma reversedAt_iff {i n x y} (a : Y.vertexAt i n x) (b : Y.vertexAt i (n + 1) y) :
    Q.reversedAt i n ↔ Q.reversedEdge x y :=
  ⟨fun ⟨_, _, a', b', h⟩ =>
    Option.some.inj (a'.symm.trans a) ▸ Option.some.inj (b'.symm.trans b) ▸ h, fun h =>
    ⟨x, y, a, b, h⟩⟩

lemma splicedEdge_iff {x y} :
    Q.splicedEdge x y ↔ Q.forwardEdge x y ∨ (Y.edge x y ∧ ¬Q.reversedEdge x y) := by
  constructor
  · rintro (h | ⟨i, n, a, b, no⟩)
    · exact .inl h
    · refine
        .inr
          ⟨⟨i,
              List.infix_iff_getElem?.mpr
                ⟨n, by
                  obtain ⟨h, _⟩ := List.getElem?_eq_some_iff.mp b
                  simp only [List.length_cons, List.length_nil]
                  omega, ?_⟩⟩,
            fun h => no ((Q.reversedAt_iff a b).mpr h)⟩
      rintro (_ | _ | k) l
      · simpa [Warp.vertexAt] using a
      · simpa [Warp.vertexAt, Nat.add_comm] using b
      · simp at l
  · rintro (h | ⟨e, no⟩)
    · exact .inl h
    · have ⟨i, n, a, b⟩ := Y.exists_vertexAt_succ_of_edge e
      exact .inr ⟨i, n, a, b, fun h => no ((Q.reversedAt_iff a b).mp h)⟩

/-- Interpret a trace relative to another family containing its reversed edges. -/
@[expose] def rebase (P : Warp G) (rev : ∀ {x y}, Q.reversedEdge x y → P.edge x y)
    (start : Q.junction 0 ∉ P.vertices)
    (finish : ∀ n, Q.size = some n → Q.junction n ∉ P.vertices) : AlternatingPath W P :=
  { Q with
    first := fun _ _ => start
    last := fun n sz _ => finish (n + 1) sz
    reverse_infix := by
      intro n l b
      apply exists_infix_of_consecutive_edges
      · rw [SimpleGraph.Walk.length_support, Walk.length_reverse]
        have pos : 0 < (Q.link n).length :=
          Nat.pos_of_ne_zero
            (fun eq =>
              Q.ne_next n l (SimpleGraph.Walk.exists_length_eq_zero_iff.mp ⟨_, eq⟩))
        omega
      · exact fun x y e => rev ⟨n, l, b, e⟩ }
end AlternatingPath

namespace Ladder.IsSlice
open Set
variable {I : Type z} [LinearOrder I] {y : I → V} {L : Ladder G A B y} {i j g : I}
  {X : Set V} {Y W : Warp G} (s : L.IsSlice i j X Y) (Q : AlternatingPath W (Y.away X))

include s in
lemma reverse_puncture (gj : g ≤ j) (S : Set V) (ins : S ⊆ X)
    (close : ∀ x ∈ X, L.trackThrough x ⊆ X) (roof : Q.vertices ⊆ roofSet G B (L.ends g))
    {x z} (h : Q.reversedEdge x z) : ((L.stagePaths g).away S).edge x z := by
  obtain ⟨l, edge⟩ := Q.reversedEdge_edge h
  obtain ⟨k, r, _, _, split⟩ := s.rows l.val
  have sub :
    (SimpleGraph.Walk.support (Y.walk l.val)) <:+: (SimpleGraph.Walk.support (L.path j r)) :=
    ⟨_, [], by simpa using split.symm⟩
  obtain ⟨n, live, _, red⟩ := h
  have rz : z ∈ roofSet G B (L.ends g) :=
    roof (Or.inr ⟨n, live, by simpa using red.subset (show z ∈ [x, z] by simp)⟩)
  obtain ⟨t, tail, eq, out⟩ :=
    (L.extends_path g j gj r).resolve_left
      (fun no => no z ((edge.trans sub).subset (by simp)) rz)
  have truncated :=
    mem_darts_of_snd_notMem_suffix _ _ eq
      (show
        ⟨(x, z), SimpleGraph.Walk.adj_of_infix_support (edge.trans sub)⟩ ∈
          (L.path j r).darts
        from Walk.mem_darts_iff_fst_snd_infix_support.mpr (edge.trans sub))
      (fun m => out z m rz)
  exact
    ⟨⟨t, fun v m hv =>
        s.avoids l.val z (edge.subset (by simp))
          (close v (ins hv)
            ⟨_, ⟨g, t, rfl, m⟩,
              ⟨g, t, rfl, (L.path g t).dart_snd_mem_support_of_mem_darts truncated⟩⟩)⟩,
      Walk.mem_darts_iff_fst_snd_infix_support.mp truncated⟩
end Ladder.IsSlice

namespace AlternatingPath
open Set
variable {W Y P : Warp G} {Q : AlternatingPath W Y}

/-- Offsets identify the relevant path suffixes with prefixes in the original family. -/
structure Alignment (Q : AlternatingPath W Y) (P : Warp G) where
  /-- These paths include all those meeting the trace. -/
  active : Set P.Index
  /-- The parent path gives the reference prefix for each active path. -/
  parent : active → Y.Index
  /-- Each offset marks where the corresponding suffix begins. -/
  offset : active → ℕ
  aligned : ∀ t n x, P.vertexAt t.val (offset t + n) x → Y.vertexAt (parent t) n x
  seen :
    ∀ {x}, x ∈ Q.vertices → ∀ {t n}, P.vertexAt t n x → ∃ h : t ∈ active, offset ⟨t, h⟩ ≤ n

namespace Alignment
variable (a : Alignment Q P) (rev : ∀ {x y}, Q.reversedEdge x y → P.edge x y)
  (src : Q.junction 0 ∉ P.vertices) (fin : ∀ n, Q.size = some n → Q.junction n ∉ P.vertices)

/-- The same alternating trace uses the new family for its backward links. -/
abbrev rebasedTrace :=
  Q.rebase P rev src fin

private lemma old_at {x t n} (mem : x ∈ Q.vertices) (m : P.vertexAt t n x) :
    ∃ (h : t ∈ a.active) (k : ℕ),
      n = a.offset ⟨t, h⟩ + k ∧ Y.vertexAt (a.parent ⟨t, h⟩) k x := by
  have ⟨h, le⟩ := a.seen mem m
  let d := a.offset ⟨t, h⟩
  have eq : n = d + (n - d) := by omega
  exact ⟨h, n - d, eq, a.aligned _ _ _ (eq ▸ m)⟩

include a in
/-- Transfer the switching conditions to the aligned family of paths. -/
def safe (s : Q.SafeIntervals) : (rebasedTrace rev src fin).SafeIntervals := by
  let q := rebasedTrace rev src fin
  have blue {x y} (e : Q.forwardEdge x y) : x ∈ Q.vertices ∧ y ∈ Q.vertices := by
    obtain ⟨j, l, _, m⟩ := e
    exact ⟨Or.inr ⟨j, l, m.subset (by simp)⟩, Or.inr ⟨j, l, m.subset (by simp)⟩⟩
  have index (t n) (h : q.reversedAt t n) : ∃ ht : t ∈ a.active, a.offset ⟨t, ht⟩ ≤ n := by
    obtain ⟨x, y, ax, _, j, l, _, m⟩ := h
    -- Rebasing preserves the links, so this reversed edge is visible in Q.
    change [x, y] <:+: (SimpleGraph.Walk.support (Q.link j).reverse) at m
    exact a.seen (Or.inr ⟨j, l, by simpa using m.subset (by simp)⟩) ax
  -- Shift each active interval by the alignment offset and clip it to the new walk.
  have interval (t) : ∃ lo hi : ℕ, lo ≤ hi ∧ ∀ n, q.reversedAt t n ↔ lo ≤ n ∧ n < hi := by
    by_cases ht : t ∈ a.active
    · let t' : a.active := ⟨t, ht⟩
      let d := a.offset t'
      let l := a.parent t'
      let len := (P.walk t).length
      refine
        ⟨min len (d + s.lo l), min len (d + s.hi l),
          min_le_min_left _ (Nat.add_le_add_left (s.ordered l) d), ?_⟩
      intro n
      have atPos (hn : n < len) (hd : d ≤ n) : q.reversedAt t n ↔ Q.reversedAt l (n - d) := by
        have p := ((P.walk t).getVert_eq_support_getElem? hn.le).symm
        have p' := ((P.walk t).getVert_eq_support_getElem? hn).symm
        have en : d + (n - d) = n := by omega
        have en' : d + (n - d + 1) = n + 1 := by omega
        exact
          (q.reversedAt_iff p p').trans
            ((Q.reversedAt_iff (a.aligned t' _ _ (en.symm ▸ p))
                (a.aligned t' _ _ (en'.symm ▸ p'))).symm)
      constructor
      · intro h
        have ⟨_, le⟩ := index t n h
        have ⟨_, _, _, b, _⟩ := h
        obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp b
        rw [SimpleGraph.Walk.length_support] at bound
        have hs :=
          (s.interval l _).mp
            ((atPos
                  (by
                    dsimp [len]
                    omega)
                  le).mp
              h)
        -- Express the alignment bound using the chosen offset.
        change d ≤ n at le
        omega
      · rintro ⟨lo, hi⟩
        exact (atPos (by omega) (by omega)).mpr ((s.interval l _).mpr ⟨by omega, by omega⟩)
    · exact
        ⟨0, 0, le_rfl, fun n =>
          ⟨fun h => (ht (index t n h).choose).elim, fun h => (Nat.not_lt_zero _ h.right).elim⟩⟩
  -- Transfer safety at both ends of a forward edge via the aligned positions.
  choose lo hi ord spec using interval
  refine ⟨lo, hi, ord, spec, ?_, ?_⟩
  · intro t k x y e p
    obtain ⟨ht, m, _, old⟩ := a.old_at (blue e).right p
    obtain ⟨n, rfl, _, _, aa, bb, red⟩ := s.target_reversed e old
    have eq := Option.some.inj (bb.symm.trans old)
    subst_vars
    obtain ⟨i, j, ap, bp⟩ := P.exists_vertexAt_succ_of_edge (rev red)
    obtain ⟨rfl, eq⟩ := P.vertexAt_unique p bp
    exact ⟨j, eq, (q.reversedAt_iff ap bp).mpr red⟩
  · intro t k x y e p
    obtain ⟨ht, m, _, old⟩ := a.old_at (blue e).left p
    obtain ⟨_, _, aa, bb, red⟩ := s.source_reversed e old
    have eq := Option.some.inj (aa.symm.trans old)
    subst_vars
    obtain ⟨i, j, ap, bp⟩ := P.exists_vertexAt_succ_of_edge (rev red)
    obtain ⟨rfl, rfl⟩ := P.vertexAt_unique p ap
    exact (q.reversedAt_iff ap bp).mpr red

include a in
lemma steps {u v} (start : u ∈ Q.vertices)
    (h : Relation.ReflTransGen (rebasedTrace rev src fin).splicedEdge u v) :
    Relation.ReflTransGen Q.splicedEdge u v := by
  suffices
    Relation.ReflTransGen Q.splicedEdge u v ∧
      ∀ {t n}, P.vertexAt t n v → ∃ h : t ∈ a.active, a.offset ⟨t, h⟩ ≤ n
    from this.left
  induction h with
  | refl => exact ⟨.refl, a.seen start⟩
  | tail _ e
    ih =>
    rcases (rebasedTrace rev src fin).splicedEdge_iff.mp e with f | ⟨g, no⟩
    · have ⟨j, l, _, m⟩ := f
      exact
        ⟨ih.left.tail (.inl (by exact ⟨j, l, by assumption, m⟩)),
          a.seen (Or.inr ⟨j, l, m.subset (by simp)⟩)⟩
    · have ⟨t, n, p, b⟩ := P.exists_vertexAt_succ_of_edge g
      have ⟨ht, le⟩ := ih.right p
      let t' : a.active := ⟨t, ht⟩
      let d := a.offset t'
      -- The previous vertex lies beyond the offset, so both endpoints align.
      change d ≤ n at le
      have eq : d + (n - d) = n := by omega
      have eq' : d + (n - d + 1) = n + 1 := by omega
      have ap := a.aligned t' _ _ (eq.symm ▸ p)
      have bp := a.aligned t' _ _ (eq'.symm ▸ b)
      refine
        ⟨ih.left.tail (Or.inr ⟨_, _, ap, bp, fun h => no ((Q.reversedAt_iff ap bp).mp h)⟩), ?_⟩
      intro i k m
      obtain ⟨rfl, rfl⟩ := P.vertexAt_unique b m
      exact ⟨ht, Nat.le_succ_of_le le⟩
end Alignment
end AlternatingPath
end Web.CardinalInduction
end PaperLib.Menger
end

end
