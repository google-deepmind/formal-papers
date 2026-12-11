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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.PathLimits
import Mathlib.Data.List.ChainOfFn
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-!
# Stability along a ladder and deletion of vertices

Track the stages at which the terminal status of a vertex changes. A closed
unbounded set of stages controls the limit diagram. Cutting walks at the deleted
vertices then identifies the surviving edges.

## Main definitions

* `Hole`
* `splitAtHoles`
* `IsReserve`

## Main results

* `exists_club_isBlueprint_limitDiagram`
* `exists_splitAtHoles_edge_iff`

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

namespace Warp.RoutingTrace
open Set
variable {Z Y : Warp G} {u v : V}
variable (S : RoutingTrace Z Y u v)

private lemma exists_pair_infix_of_mem {L : List V} {z} (c : 1 < L.length) (h : z ∈ L) :
    ∃ x y, List.IsInfix [x, y] L ∧ (z = x ∨ z = y) := by
  have a (k) (d : k + 1 < L.length) : List.IsInfix [L[k], L[k + 1]] L := by
    refine
      List.infix_iff_getElem?.mpr
        ⟨k, by
          simp
          omega, ?_⟩
    rintro (_ | _ | n) b
    · simp
    · simp [Nat.add_comm]
    · simp at b
  have ⟨n, b, eq⟩ := List.mem_iff_getElem.mp h
  by_cases next : n + 1 < L.length
  · grind
  · cases n with
    | zero => omega
    | succ k => exact ⟨_, _, a k b, .inr eq.symm⟩

private lemma blue_edge_of_forwardEdge (Q : AlternatingPath S.blue S.red) {x y}
    (e : Q.forwardEdge x y) : S.blue.edge x y := by
  have ⟨n, a, b, f⟩ := e
  have ⟨i, p⟩ := Q.forward_infix n a b
  exact ⟨i, f.trans p⟩

private lemma mem_red_of_mem_forward_link (Q : AlternatingPath S.blue S.red) {n} (c : Q.liveAt n)
    (f : Q.backward n = false) {x} (mem : x ∈ SimpleGraph.Walk.support (Q.link n))
    (d : x ∈ Y.vertices) : x ∈ S.red.vertices := by
  obtain ⟨a, b, p, rfl | rfl⟩ :=
    exists_pair_infix_of_mem
      (by
        rw [SimpleGraph.Walk.length_support]
        have ne := Q.ne_next n c
        grind (splits := 3))
      mem
  · exact (S.covered (S.blue_edge_of_forwardEdge Q ⟨n, c, f, p⟩)).left d
  · exact (S.covered (S.blue_edge_of_forwardEdge Q ⟨n, c, f, p⟩)).right d

/-- Lift an itinerary on the restricted families to the original families. -/
private def lift (Q : AlternatingPath S.blue S.red) : AlternatingPath Z Y :=
  {
    Q with
    forward_infix :=
      (Q.changeForward (W := Z)
          (fun _ _ e => S.blue_edge (S.blue_edge_of_forwardEdge Q e))).forward_infix
    reverse_infix := by
      intro n f b
      have ⟨i, p⟩ := Q.reverse_infix n f b
      exact ⟨_, p.trans (S.infix_parent i)⟩
    first := fun a d c =>
      Q.first a d (S.mem_red_of_mem_forward_link Q a d (Q.link 0).start_mem_support c)
    last := by
      intro n size d c
      have a k (h : Q.size = some k) : n < k :=
        Option.some.inj (size.symm.trans h) ▸ Nat.lt_succ_self n
      exact
        Q.last n size d (S.mem_red_of_mem_forward_link Q a d (Q.link n).end_mem_support c) }

/-- The starting position of a red segment in its parent path. -/
private def offset (i : S.red.Index) :=
  (List.infix_iff_getElem?.mp (S.infix_parent i)).choose

private lemma vertexAt_parent {i k x} (o : S.red.vertexAt i k x) :
    Y.vertexAt (S.parent i) (S.offset i + k) x := by grind [vertexAt, offset]

private lemma reversedAt_lift_iff (Q : AlternatingPath S.blue S.red) {j t} :
    (S.lift Q).reversedAt j t ↔
      ∃ i k, S.parent i = j ∧ S.offset i + k = t ∧ Q.reversedAt i k := by
  constructor
  · rintro ⟨x, y, p, _, n, hn, b, e⟩
    have ⟨i, a⟩ := Q.reverse_infix n hn b
    have ⟨l, k, c, d⟩ := S.red.exists_vertexAt_succ_of_edge ⟨i, e.trans a⟩
    have ⟨id, eq⟩ := Y.vertexAt_unique (S.vertexAt_parent c) p
    exact ⟨l, k, id, eq, x, y, c, d, n, hn, b, e⟩
  · rintro ⟨i, k, rfl, rfl, x, y, p, q, n, hn, b, e⟩
    exact
      ⟨x, y, S.vertexAt_parent p, by simpa only [Nat.add_assoc] using S.vertexAt_parent q,
        n, hn, b, e⟩

private lemma exists_red_vertexAt {x i k} (b : x ∈ S.red.vertices) (p : Y.vertexAt i k x) :
    ∃ j n, S.parent j = i ∧ S.offset j + n = k ∧ S.red.vertexAt j n x := by
  have ⟨j, c⟩ := b
  have ⟨n, h, eq⟩ := List.mem_iff_getElem.mp c
  have o := (List.getElem?_eq_getElem h).trans (congrArg some eq)
  have a := Y.vertexAt_unique (S.vertexAt_parent o) p
  exact ⟨j, n, a.left, a.right, o⟩

open scoped Classical in
/-- Transfer safe intervals to the parent paths using their offsets. -/
private def liftSafe (Q : AlternatingPath S.blue S.red) (s : Q.SafeIntervals) :
    (S.lift Q).SafeIntervals := by
  let a (f : S.red.Index → ℕ) (j) :=
    if h : j ∈ Set.range S.parent then S.offset h.choose + f h.choose else 0
  have b (f) (i) : a f (S.parent i) = S.offset i + f i := by grind (splits := 4)
  refine ⟨a s.lo, a s.hi, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j ∈ Set.range S.parent
    · obtain ⟨i, rfl⟩ := h
      simpa only [b, Nat.add_le_add_iff_left] using s.ordered i
    · simp only [a, dite_eq_right h, le_refl]
  · intro j t
    rw [S.reversedAt_lift_iff]
    by_cases h : j ∈ Set.range S.parent
    · obtain ⟨i, rfl⟩ := h
      rw [b, b]
      constructor
      · rintro ⟨l, k, eq, rfl, c⟩
        obtain rfl := S.parent.injective eq
        have ⟨lo, hi⟩ := (s.interval l k).mp c
        omega
      · rintro ⟨lo, hi⟩
        exact ⟨i, t - S.offset i, rfl, by omega, (s.interval _ _).mpr ⟨by omega, by omega⟩⟩
    · grind
  · intro i k x y f p
    obtain ⟨j, n, rfl, rfl, o⟩ :=
      S.exists_red_vertexAt
        ((S.covered (S.blue_edge_of_forwardEdge Q f)).right ⟨i, List.mem_of_getElem? p⟩) p
    obtain ⟨m, rfl, c⟩ := s.target_reversed f o
    exact ⟨_, by omega, (S.reversedAt_lift_iff Q).mpr ⟨j, m, rfl, rfl, c⟩⟩
  · intro i k x y f p
    obtain ⟨j, n, rfl, rfl, o⟩ :=
      S.exists_red_vertexAt
        ((S.covered (S.blue_edge_of_forwardEdge Q f)).left ⟨i, List.mem_of_getElem? p⟩) p
    exact (S.reversedAt_lift_iff Q).mpr ⟨j, n, rfl, rfl, s.source_reversed f o⟩

private lemma frequentSafePrefixes_lift {Q : AlternatingPath S.blue S.red} {n}
    (p : Q.frequentSafePrefixes n) : (S.lift Q).frequentSafePrefixes n := by
  intro j e
  have ⟨R, k, lt, c, le, d, a, ⟨b⟩⟩ := p j e
  exact ⟨_, k, lt, c, le, d, a, ⟨S.liftSafe R b⟩⟩
end Warp.RoutingTrace

namespace AlternatingPath
open Warp Set
variable {Z Y : Warp G}

/-- A finite run ending outside the second family admits a safe itinerary. -/
@[expose] def FiniteItineraryTraces (G : SimpleGraph V) : Prop :=
  ∀ {B R : Warp G} {u : V} (sx : u ∈ Set.range B.start) (a : u ∉ R.vertices)
    (b : Set.range R.start ⊆ Set.range B.start) (r : ℕ → SingleSourceState B R u) (n : ℕ),
    r 0 = SingleSourceState.initial sx a b →
      Warp.RoutingState.Run r n →
        (r n).current ∉ R.vertices →
          ∃ (Q : AlternatingPath B R) (m : ℕ),
            Q.size = some m ∧
              Q.junction 0 = u ∧
                Q.junction m = (r n).current ∧
                  Q.frequentSafePrefixes m ∧ Nonempty Q.SafeIntervals

private lemma mem_normalTerminals_self_of_free_terminal {x : V}
    (a : x ∈ Set.range Z.finish \ Y.vertices) : x ∈ normalTerminals Z Y x := by
  let q : AlternatingPath Z Y := zero x
  refine
    ⟨a, q, 0, rfl, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim,
      ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩⟩⟩
  · intro i n
    simp [reversedAt, q, zero]
  · rintro _ _ _ _ ⟨n, hn, _⟩
    exact (Nat.not_lt_zero _ (hn 0 rfl)).elim
  · rintro _ _ _ _ ⟨n, hn, _⟩
    exact (Nat.not_lt_zero _ (hn 0 rfl)).elim

lemma hasDistinctEnds_of_finiteItineraryTraces (f : FiniteItineraryTraces G)
    (c : Set.range Y.start ⊆ Set.range Z.start)
    (l : Disjoint (Set.range Z.start \ Set.range Y.start) Y.vertices)
    (q : Z.terminalCompatible Y) :
    hasDistinctEnds Z Y (Set.range Z.start \ Set.range Y.start) := by
  apply hasDistinctEnds_of_finite_subfamilies
  intro F o _ I
  let R := Y.subfamily (I : Set Y.Index)
  have r : R.vertices ⊆ Y.vertices := fun _ ⟨i, h⟩ => ⟨i.val, h⟩
  let : Finite R.Index := inferInstanceAs (Finite ↥I)
  have ⟨T, e, b, d⟩ :=
    exists_finset_with_routingTraces (Z := Z) (Y := R) F (fun x hx => (o hx).left)
      ((l.mono_left o).mono_right r) (fun _ ⟨i, h⟩ => c ⟨i.val, h⟩)
      (by
        rintro x Aa ⟨i, hit⟩
        have ⟨j, eq⟩ := q x Aa ⟨i.val, hit⟩
        exact
          ⟨i,
            (congrArg Y.finish
                  (Classical.byContradiction fun ne =>
                    Set.disjoint_left.mp (Y.disjoint ne) hit
                      (eq ▸ (Y.walk j).end_mem_support))).trans
              eq⟩)
  refine ⟨T, e.ge, fun v hv => ?_⟩
  rcases d v hv with stationary | ⟨u, hu, ⟨S⟩⟩
  · grind [mem_normalTerminals_self_of_free_terminal]
  · have ⟨Q, m, y, k, n, p, ⟨s⟩⟩ :=
      f _ _ _ S.history _ S.initial S.steps
        (by
          rw [S.final_vertex]
          rintro ⟨i, h⟩
          exact (b hv).right ⟨_, (S.infix_parent i).subset h⟩)
    exact
      ⟨u, hu, b hv, _, m, y, k, n.trans S.final_vertex, S.frequentSafePrefixes_lift p,
        ⟨S.liftSafe Q s⟩⟩
end AlternatingPath

section
open Cardinal Set Order Function Filter

namespace Ladder
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y)

lemma mem_ends_of_between {a b c : I} (g : a ≤ b) (f : b ≤ c) {x : V} (ha : x ∈ L.ends a)
    (e : x ∈ L.ends c) : x ∈ L.ends b := by
  by_contra hb
  exact
    (roof_sdiff_subset_of_essential (by simpa only [← L.trim c] using L.mono f)
          ⟨L.mono g (subset_roof ha), hb⟩).right
      (L.trim c ▸ e)

lemma start_eq_of_mem_track {x t : V} {j : I} (h : t ∈ L.track x) (a : t ∈ L.ends j) :
    L.start j ⟨t, a⟩ = x := by
  have b : t ∈ L.track (L.start j ⟨t, a⟩) :=
    ⟨j, ⟨t, a⟩, rfl, (L.path j ⟨t, a⟩).end_mem_support⟩
  exact
    Classical.byContradiction fun ne =>
      Set.disjoint_left.mp (L.pairwise_disjoint_track ne) b h

private lemma exists_mem_eventualSet_of_finite {J : Type z} [LinearOrder J] [Nonempty J] {d : J → I}
    (mono : Monotone d) {S : Set V} (finite : S.Finite)
    (g : ∀ j, ∃ x ∈ S, x ∈ L.ends (d j)) : ∃ x ∈ S, x ∈ eventualSet (L.ends ∘ d) := by
  have ⟨x, h, f⟩ :=
    finite.frequently_exists.mp (Eventually.of_forall g : ∀ᶠ j in atTop, _).frequently
  have e := frequently_atTop.mp f
  have ⟨a, _, ha⟩ := e (Classical.arbitrary J)
  refine ⟨x, h, a, fun b ab => ?_⟩
  have ⟨c, k, i⟩ := e b
  exact L.mem_ends_of_between (mono ab) (mono k) ha i
end Ladder
end

namespace Ladder
open Set Order Cardinal Filter
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  {y : I → V} (L : Ladder G A B y)

/-- Tracks of sources present at the first level and absent at the second. -/
@[expose] def missingTracks (a b : I) : Set V :=
  {z | ∃ k : L.ends a, L.start a k ∉ Set.range (L.start b) ∧ z ∈ L.track (L.start a k)}

/-- Tracks of sources present at exactly one of the two ladder levels. -/
@[expose] def differingTracks (a b : I) :=
  L.missingTracks a b ∪ L.missingTracks b a

lemma mk_differingTracks_le {κ : Cardinal.{z}} (d : Cardinal.aleph0 ≤ κ)
    (e : cof I = succ κ) (c : L.NoStationaryOmission) (a b : I) :
    #(L.differingTracks a b) ≤ κ := by
  have bound (i j : I) : #(L.missingTracks i j) ≤ κ := by
    have small :=
      lt_succ_iff.mp
        (e ▸ L.mk_ends_with_omitted_start_lt_cof (d.trans_lt (e ▸ lt_succ κ)) c i j)
    have sub :
      L.missingTracks i j ⊆
        ⋃ k : ({k : L.ends i | L.start i k ∉ Set.range (L.start j)}),
          L.track (L.start i k.val) := by
      rintro z ⟨k, miss, hz⟩
      exact Set.mem_iUnion.mpr ⟨⟨k, miss⟩, hz⟩
    exact
      (Cardinal.mk_le_mk_of_subset sub).trans
        (mk_iUnion_le_of_bounded d small _ fun k =>
          (Cardinal.le_aleph0_iff_set_countable.mpr (L.countable_track _)).trans d)
  exact mk_union_le_of_bounded d (bound a b) (bound b a)

private lemma exists_club_differingTracks_subset_iUnion (v : Cardinal.aleph0 < cof I)
    (d : L.NoStationaryOmission) (a : I) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ (f : ℕ → I) β,
          (∀ n, f n ∈ C) →
            StrictMono f →
              IsLUB (Set.range f) β →
                L.differingTracks a β ⊆ ⋃ n, L.differingTracks a (f n) := by
  have ⟨C, g, q⟩ := L.exists_club_of_cofinal_starts v d
  refine ⟨C, g, ?_⟩
  intro f β inside t j z p
  have lt (n : ℕ) := (t (Nat.lt_succ_self n)).trans_le (j.left ⟨_, rfl⟩)
  have AH (i : I) (hi : i < β) : ∃ n, i < f n := by
    obtain ⟨_, ⟨n, rfl⟩, le, _⟩ := j.exists_between hi
    exact ⟨n, le⟩
  rcases p with ⟨k, miss, p⟩ | ⟨k, miss, p⟩
  · have drop : ∃ n, L.start a k ∉ Set.range (L.start (f n)) := by
      by_contra! r
      exact
        miss
          (q β
            (g.isLUB_mem
              (by
                rintro _ ⟨n, rfl⟩
                exact inside n)
              (Set.range_nonempty f) j)
            _ ⟨f 0, lt 0, r 0⟩
            (fun i hi => by
              have ⟨n, le⟩ := AH i hi
              exact ⟨f n, le.le, lt n, r n⟩))
    have ⟨n, u⟩ := drop
    exact Set.mem_iUnion.mpr ⟨n, Or.inl ⟨k, u, p⟩⟩
  · have o : ∃ n, L.start β k ∈ A ∪ y '' Iio (f n) := by
      rcases L.src β k with h | ⟨b, hb, eq⟩
      · exact ⟨0, Or.inl h⟩
      · grind
    have ⟨n, u⟩ := o
    have c :=
      Classical.byContradiction fun absent =>
        L.notMem_range_start_of_le (lt n).le ((L.wave _).sources_subset_roof u) absent
          ⟨k, rfl⟩
    have ⟨m, e⟩ := c
    exact Set.mem_iUnion.mpr ⟨n, Or.inr ⟨m, e ▸ miss, e ▸ p⟩⟩
end Ladder

namespace Ladder
open Set Cardinal Order
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

/-- The union of tracks starting at vertices indexed before the given stage. -/
@[expose] def earlier (j : I) : Set V :=
  ⋃ k : Iio j, L.track (y k.val)

lemma mk_earlier_le [WellFoundedLT I] [IsRegularCardinalOrder I] {κ : Cardinal.{z}}
    (inf : Cardinal.aleph0 ≤ κ) (cf : cof I = succ κ) (j : I) : #(L.earlier j) ≤ κ := by
  apply
    mk_iUnion_le_of_bounded inf _ (fun k : Iio j => L.track (y k.val))
      (fun k =>
        (Cardinal.le_aleph0_iff_set_countable.mpr (L.countable_track (y k.val))).trans inf)
  exact
    lt_succ_iff.mp
      (((mk_Iio_lt j (ord_cardinalMk (α := I))).trans_eq
            Order.cof_eq_cardinalMk.symm).trans_eq
        cf)

private lemma earlier_subset_iUnion_of_isLUB {f : ℕ → I} {j : I} (lub : IsLUB (Set.range f) j) :
    L.earlier j ⊆ ⋃ n, L.earlier (f n) := by
  intro x h
  have ⟨k, h⟩ := Set.mem_iUnion.mp h
  obtain ⟨_, ⟨n, rfl⟩, lt, _⟩ := lub.exists_between k.property
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨k.val, lt⟩, h⟩⟩
end Ladder

namespace Ladder
open Set Order Cardinal
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  {y : I → V} (L : Ladder G A B y)

private lemma exists_small_closed_set_in_roof [NoMaxOrder I] {κ : Cardinal.{z}}
    (n : Cardinal.aleph0 ≤ κ) (E : cof I = succ κ) (d : L.NoStationaryOmission) (a : I)
    {K : Set I} (club : IsClub K) (Z c : Set V) (small : #c ≤ κ) (m : c ⊆ Z)
    (Bs : ∀ x ∈ Z, ∃ i, x ∈ roofSet G B (L.ends i)) (e : ∀ i, L.differingTracks a i ⊆ Z)
    (aux : ∀ i, L.earlier i ⊆ Z) (b : V → V → Set V) (r : ∀ u v, #(b u v) ≤ κ)
    (g : ∀ u ∈ Z, ∀ v ∈ Z, b u v ⊆ Z) :
    ∃ β > a,
      β ∈ K ∧
        ∃ X : Set V,
          c ⊆ X ∧
            #X ≤ κ ∧
              X ⊆ Z ∩ roofSet G B (L.ends β) ∧
                X ∩ L.ends β ⊆ eventualSet L.ends ∧
                  L.differingTracks a β ⊆ X ∧
                    L.earlier β ⊆ X ∧ ∀ u ∈ X, ∀ v ∈ X, b u v ⊆ X := by
  -- Assign each vertex of Z a stage after which its terminal status is constant.
  have rank (x : V) :
    ∃ i,
      ∀ j ≥ i,
        x ∈ Z → x ∈ roofSet G B (L.ends j) ∧ (x ∈ L.ends j → x ∈ eventualSet L.ends) := by
    by_cases f : x ∈ Z
    · have ⟨i, y⟩ := Bs x f
      by_cases p : x ∈ eventualSet L.ends
      · exact ⟨i, fun _ le _ => ⟨L.mono le y, fun _ => p⟩⟩
      · have o : ∃ k ≥ i, x ∉ L.ends k := by
          by_contra! h
          exact p ⟨i, h⟩
        have ⟨k, A, F⟩ := o
        refine ⟨k, fun j kj _ => ⟨L.mono (A.trans kj) y, fun hj => ?_⟩⟩
        exact
          ((roof_sdiff_subset_of_essential (by simpa only [← L.trim j] using L.mono kj)
                  ⟨L.mono A y, F⟩).right
              (L.trim j ▸ hj)).elim
    · exact ⟨a, fun _ _ h => (f h).elim⟩
  choose birth later using rank
  have q := E ▸ lt_succ κ
  have ⟨C, t, s⟩ := L.exists_club_differingTracks_subset_iUnion (n.trans_lt q) d a
  -- Close simultaneously under changes of track, earlier vertices and the given sets.
  have ⟨β, inC, H, D, sub, bound, z, w, l⟩ :=
    exists_small_closed_set_at_club_point n q (t.inter (n.trans_lt q).ne' club) a birth _
      (fun i =>
        mk_union_le_of_bounded n (L.mk_differingTracks_le n E d a i)
          (L.mk_earlier_le n E i))
      (by
        intro f β h lt lub x hx
        rcases hx with h' | h'
        · have ⟨k, m⟩ := Set.mem_iUnion.mp (s f β (fun n => (h n).left) lt lub h')
          exact Set.mem_iUnion.mpr ⟨k, Or.inl m⟩
        · have ⟨k, m⟩ := Set.mem_iUnion.mp (L.earlier_subset_iUnion_of_isLUB lub h')
          exact Set.mem_iUnion.mpr ⟨k, Or.inr m⟩)
      b r c small
  -- Intersect with the ambient set to obtain the required closure inside the roof.
  refine
    ⟨β, H, inC.right, _, subset_inter sub m,
      (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans bound, fun x f =>
      ⟨f.right, (later x β (w x f.left).le f.right).left⟩, fun x f =>
      (later x β (w x f.left.left).le f.left.right).right f.right,
      subset_inter (Set.subset_union_left.trans z) (e β),
      subset_inter (Set.subset_union_right.trans z) (aux β), ?_⟩
  grind (splits := 3)
end Ladder

namespace Warp
open Set
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u}

private lemma RoutingState.Step.positionIndex_le {a : Set V} {p q : RoutingState Z Y a}
    (s : p.Step q) (i) : p.positionIndex i ≤ q.positionIndex i := by
  obtain ⟨_, _, _, ⟨_, eq, _⟩ | ⟨j, _, _, lt, _, eq, other⟩⟩ := s
  · exact eq ▸ le_rfl
  · by_cases h : i = j
    · subst j
      exact eq ▸ lt.le
    · exact (other i h).ge

private lemma SingleSourceState.exists_crossing_iff_lt_positionIndex {n}
    (steps : Warp.RoutingState.Run r n) (zero : ∀ i, (r 0).positionIndex i = 0)
    (i : Y.Index) (k : ℕ) :
    (∃ j < n, (r j).positionIndex i ≤ k ∧ k < (r (j + 1)).positionIndex i) ↔
      k < (r n).positionIndex i := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have a := ih (fun j hj => steps j (by omega))
    have mono := (steps n (by omega)).positionIndex_le i
    grind (splits := 3)

lemma SingleSourceState.nonempty_safeIntervals_of_blocks (sx : u ∈ Set.range Z.start)
    (c : u ∉ Y.vertices) (d : Set.range Y.start ⊆ Set.range Z.start) {n}
    (a : r 0 = SingleSourceState.initial sx c d) (steps : Warp.RoutingState.Run r n)
    (Q : AlternatingPath Z Y)
    (blue : ∀ {x y}, Q.forwardEdge x y → x ∈ (r n).used ∧ Z.edge x y)
    (red :
      ∀ i k,
        Q.reversedAt i k ↔
          ∃ j < n, (r j).positionIndex i ≤ k ∧ k < (r (j + 1)).positionIndex i) :
    Nonempty Q.SafeIntervals := by
  have base : (r 0).Covered := by
    rw [a]
    exact
      ⟨Set.finite_empty, fun i _ h => (c ⟨i, List.mem_of_getElem? h⟩).elim, fun _ h =>
        h.elim, fun _ h => h.elim⟩
  have interval (i k) :=
    (red i k).trans (exists_crossing_iff_lt_positionIndex steps (fun i => a ▸ rfl) i k)
  refine
    ⟨⟨fun _ => 0, (r n).positionIndex, fun _ => Nat.zero_le _, fun i k => by
        simp [interval], ?_, ?_⟩⟩
  · intro i k x y f p
    have ⟨b, e⟩ := blue f
    cases k with
    | zero =>
      have h : Y.vertexAt i 0 (Y.start i) := by simp [vertexAt]
      exact (notMem_range_start_of_edge e (d ⟨i, Option.some.inj (h.symm.trans p)⟩)).elim
    | succ k =>
      exact ⟨k, rfl, (interval i k).mpr ((base.of_run steps).target_le x b y e i _ p)⟩
  · intro i k x y f p
    have ⟨b, e⟩ := blue f
    exact (interval i k).mpr ((base.of_run steps).source_lt x b y e i k p)
end Warp

namespace AlternatingPath
open Set Warp
variable {Z Y : Warp G}

lemma exists_walk_of_edge_chain {n : ℕ} (p : ℕ → V) (c : 0 < n)
    (chain : ∀ j < n, Z.edge (p j) (p (j + 1))) :
    ∃ w : SimpleGraph.Walk G (p 0) (p n),
      SimpleGraph.Walk.support w = List.ofFn (fun j : Fin (n + 1) => p j.val) ∧
        ∃ i,
          List.IsInfix (SimpleGraph.Walk.support w) (SimpleGraph.Walk.support (Z.walk i)) := by
  let v (j : Fin (n + 1)) := p j.val
  let s := List.ofFn v
  have ne : s ≠ [] := by simp [s]
  let w :=
    (Walk.ofSupport s ne
          (List.isChain_ofFn.mpr
            (fun j hj => by
              have ⟨i, e⟩ := chain j (by omega)
              exact SimpleGraph.Walk.adj_of_infix_support e))).copy
      (List.head_ofFn ne) (List.getLast_ofFn ne)
  have b : (SimpleGraph.Walk.support w) = s := by
    simp only [w, SimpleGraph.Walk.support_copy, Walk.support_ofSupport]
  refine
    ⟨w, b,
      exists_infix_of_consecutive_edges
        (by
          rw [b]
          simp [s]
          omega)
        ?_⟩
  intro x y e
  rw [b] at e
  have ⟨j, d, BY⟩ := List.infix_iff_getElem?.mp e
  have lt : j < n := by simpa [s, Nat.add_comm] using d
  have a (i : ℕ) (h : i < n + 1) : s[i]? = some (p i) := by
    simp only [s, List.getElem?_ofFn, dite_eq_left h, v]
  have g := BY 0 (by simp)
  grind (splits := 3)
end AlternatingPath

namespace Warp
open Set
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u} {n : ℕ}

lemma SingleSourceState.positionIndex_le_of_run (steps : Warp.RoutingState.Run r n)
    {a b : ℕ} (c : a ≤ b) (d : b ≤ n) (i : Y.Index) :
    (r a).positionIndex i ≤ (r b).positionIndex i := by
  induction c with
  | refl => exact le_rfl
  | @step b c ih => exact (ih (by omega)).trans ((steps b (by omega)).positionIndex_le i)

lemma SingleSourceState.eq_held_of_reverse_overlap (steps : Warp.RoutingState.Run r n)
    {a b : ℕ} (order : a < b) (live : b < n) {i j : Y.Index} {k m : ℕ} {x : V}
    (p : Y.vertexAt i k x) (q : Y.vertexAt j m x) (before : k ≤ (r (a + 1)).positionIndex i)
    (after : (r b).positionIndex j ≤ m) : x = (r (a + 1)).held i ∧ x = (r b).held j := by
  obtain ⟨rfl, rfl⟩ := Y.vertexAt_unique p q
  have le := positionIndex_le_of_run steps order live.le i
  exact
    ⟨Option.some.inj
        (p.symm.trans
          ((le_antisymm before (le.trans after)).symm ▸ (r (a + 1)).position i)),
      Option.some.inj
        (p.symm.trans ((le_antisymm (before.trans le) after).symm ▸ (r b).position i))⟩
end Warp

namespace Ladder
open Set Relation Order Cardinal
variable {I : Type z} [LinearOrder I] {y : I → V} (L : Ladder G A B y)

/-- The diagram of all ladder tracks with every edge marked as real. -/
@[expose] def trackDiagram : Diagram V where
  vertices := ⋃ u, L.track u
  successors x := {y | ∃ i k, List.IsInfix [x, y] (SimpleGraph.Walk.support (L.path i k))}
  realSuccessors _ := Set.univ

private lemma eqvGen_of_mem_track
    {u x : V} (h : x ∈ L.track u) : EqvGen L.trackDiagram.edge u x := by
  obtain ⟨i, k, rfl, mem⟩ := h
  have walk {a b} (p : SimpleGraph.Walk G a b)
    (d :
      List.IsInfix (SimpleGraph.Walk.support p) (SimpleGraph.Walk.support (L.path i k))) :
    ∀ z ∈ SimpleGraph.Walk.support p, EqvGen L.trackDiagram.edge a z := by
    induction p with
    | nil =>
      intro z f
      exact List.mem_singleton.mp f ▸ EqvGen.refl _
    | @cons a b c e q ih =>
      have s := q.cons_tail_support
      have first : List.IsInfix [a, b] (a :: (SimpleGraph.Walk.support q)) :=
        ⟨[], (SimpleGraph.Walk.support q).tail, by grind (splits := 3)⟩
      intro z f
      rcases List.mem_cons.mp f with rfl | f
      · exact .refl _
      · exact
          .trans _ _ _ (.rel _ _ ⟨i, k, first.trans d⟩)
            (ih ((List.infix_cons List.infix_rfl).trans d) _ f)
  exact walk _ List.infix_rfl _ mem

lemma mem_componentsMeeting_iff_exists_mem_track {x u : V} (j : x ∈ L.track u) (S : Set V) :
    x ∈ L.trackDiagram.componentsMeeting S ↔ ∃ t ∈ L.track u, t ∈ S := by
  have f {x z} (e : L.trackDiagram.edge x z) : x ∈ L.track u ↔ z ∈ L.track u := by
    have ⟨i, k, d⟩ := e
    have left : x ∈ L.track (L.start i k) := ⟨i, k, rfl, d.subset (by simp)⟩
    have right : z ∈ L.track (L.start i k) := ⟨i, k, rfl, d.subset (by simp)⟩
    by_cases eq : L.start i k = u
    · grind
    · exact
        ⟨fun h => (Set.disjoint_left.mp (L.pairwise_disjoint_track eq) left h).elim,
          fun h => (Set.disjoint_left.mp (L.pairwise_disjoint_track eq) right h).elim⟩
  have c {a b : V} (p : EqvGen L.trackDiagram.edge a b) : a ∈ L.track u ↔ b ∈ L.track u := by
    induction p with
    | refl => rfl
    | rel _ _ e => exact f e
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  constructor
  · rintro ⟨_, t, ht, p⟩
    exact ⟨t, (c p).mp j, ht⟩
  · rintro ⟨t, member, ht⟩
    exact
      ⟨Set.mem_iUnion.mpr ⟨u, j⟩, t, ht,
        .trans _ _ _ (.symm _ _ (L.eqvGen_of_mem_track j)) (L.eqvGen_of_mem_track member)⟩

private lemma exists_club_trackDiagram_meets_limits [WellFoundedLT I] [IsRegularCardinalOrder I]
    (y : Cardinal.aleph0 < cof I) (g : L.NoStationaryOmission) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ β ∈ C,
          ∀ {J : Type z} [LinearOrder J] [Nonempty J] (d : J → I),
            Monotone d →
              (∀ j, d j < β) →
                (∀ i < β, ∃ j, i ≤ d j) →
                  ∀ x,
                    (∀ j, x ∈ L.trackDiagram.componentsMeeting (L.ends (d j))) →
                      x ∈ L.trackDiagram.componentsMeeting (L.ends β) ∧
                        x ∈ L.trackDiagram.componentsMeeting (eventualSet (L.ends ∘ d)) := by
  -- Work at club points where a cofinal sequence of starts yields a start at the limit.
  have ⟨C, m, h⟩ :=
    (show
      ∃ C : Set I,
        IsClub C ∧
          ∀ β ∈ C,
            ∀ {x : V} {J : Type z} [Nonempty J] (d : J → I),
              (∀ j, d j < β) →
                (∀ i < β, ∃ j, i ≤ d j) →
                  (∀ j, ∃ t ∈ L.track x, t ∈ L.ends (d j)) → ∃ t ∈ L.track x, t ∈ L.ends β
      from by
      have ⟨C, g, f⟩ := L.exists_club_of_cofinal_starts y g
      refine ⟨C, g, ?_⟩
      intro β r x J o d b c m
      have a (j : J) : x ∈ Set.range (L.start (d j)) := by
        have ⟨t, h, q⟩ := m j
        exact ⟨_, L.start_eq_of_mem_track h q⟩
      let j := Classical.arbitrary J
      have ⟨k, eq⟩ :=
        f β r x ⟨d j, b j, a j⟩
          (fun i hi => by
            have ⟨l, le⟩ := c i hi
            exact ⟨d l, le, b l, a l⟩)
      exact ⟨k.val, ⟨β, k, eq, (L.path β k).end_mem_support⟩, k.property⟩)
  refine ⟨C, m, ?_⟩
  intro β A J z nonempty d mono a b x n
  have ⟨u, w⟩ := Set.mem_iUnion.mp (n (Classical.arbitrary J)).left
  have l (j : J) := (L.mem_componentsMeeting_iff_exists_mem_track w _).mp (n j)
  have ⟨t, track, k⟩ := h β A d a b l
  have source := L.start_eq_of_mem_track track k
  let p := L.path β ⟨t, k⟩
  -- Every earlier end set hits the finite path of the surviving track.
  have f (j : J) : ∃ v ∈ SimpleGraph.Walk.support p, v ∈ L.ends (d j) := by
    have ⟨v, r, Aa⟩ := l j
    let q := L.path (d j) ⟨v, Aa⟩
    have eq := (L.start_eq_of_mem_track r Aa).trans source.symm
    have c : L.start (d j) ⟨v, Aa⟩ ∈ SimpleGraph.Walk.support p := by
      rw [eq]
      exact p.start_mem_support
    have ⟨tail, e⟩ := L.exists_support_append_of_inter (a j).le q.start_mem_support c
    exact
      ⟨v, by
        -- Use the chosen limit path to express the earlier endpoint as a support member.
        change v ∈ SimpleGraph.Walk.support (L.path β ⟨t, k⟩)
        rw [e]
        exact List.mem_append_left _ q.end_mem_support, Aa⟩
  -- Finiteness gives a vertex in the eventual end set on that same path.
  have ⟨v, r, o⟩ :=
    L.exists_mem_eventualSet_of_finite mono (SimpleGraph.Walk.support p).finite_toSet f
  exact
    ⟨(L.mem_componentsMeeting_iff_exists_mem_track w _).mpr ⟨t, track, k⟩,
      (L.mem_componentsMeeting_iff_exists_mem_track w _).mpr ⟨v, ⟨β, ⟨t, k⟩, source, r⟩, o⟩⟩
end Ladder

namespace Ladder
open Set Cardinal Order Diagram
variable {I : Type z} [LinearOrder I] [WellFoundedLT I] [IsRegularCardinalOrder I]
  {y : I → V} (L : Ladder G A B y)

lemma exists_club_isBlueprint_limitDiagram (u : Cardinal.aleph0 < cof I)
    (q : L.NoStationaryOmission) :
    ∃ C : Set I,
      IsClub C ∧
        ∀ β ∈ C,
          ∀ {J : Type z} [LinearOrder J] [Nonempty J] (d : J → I) (F : J → Diagram V)
            {f s e : VertexRelation V} {Z a top : Set V} {κ : Cardinal.{z}},
            Monotone d →
              (∀ j, d j < β) →
                (∀ i < β, ∃ j, i ≤ d j) →
                  Cardinal.aleph0 ≤ κ →
                    #J ≤ κ →
                      (∀ j,
                          IsBlueprint (F j) L.trackDiagram f s e A B (L.ends (d j)) Z
                            a G κ) →
                        (∀ j, (F j).terminalsIn (L.ends (d j)) top) →
                          (∀ j k, j ≤ k → Extension f A B (F j) (F k)) →
                            (∀ j b, b ∈ B → ∀ v, ¬(F j).edge b v) →
                              top ⊆ a →
                                B ∩ L.ends β ⊆ top →
                                  IsBlueprint (limitDiagram F) L.trackDiagram f s e A
                                      B (L.ends β) Z a G κ ∧
                                    (limitDiagram F).terminalsIn (L.ends β) top ∧
                                      ∀ j, Extension f A B (F j) (limitDiagram F) := by
  have ⟨C, D, y⟩ := L.exists_club_trackDiagram_meets_limits u q
  refine ⟨C, D, ?_⟩
  intro β M J ord nonempty d F f s e Z a top κ mono c AH E t g p chain sink n o
  have r := y β M d mono c AH
  -- First take the diagram limit with the eventual end set as target.
  have ⟨w, H, ext⟩ :=
    isBlueprint_limitDiagram F E t g p chain (L.mono.comp mono)
      (fun x _ h => (r x h).right) sink n
      (by
        rintro b ⟨hb, i, after⟩
        have ⟨v, m, Aa⟩ := L.mono (c i).le (subset_roof (after i le_rfl)) b hb .nil
        exact o ⟨hb, List.mem_singleton.mp m ▸ Aa⟩)
  -- Move the roof and component conditions from the eventual set to the limit rung.
  refine
    ⟨{ w with
        roofed := Set.iUnion_subset (fun j => (g j).roofed.trans (L.mono (c j).le)),
        covered :=
          (source_or_untouched_component_limitDiagram F (fun i => (g i).warp)
            (fun i => (g i).covered) (fun x _ h => (r x h).left)),
        terminals := ?_ },
      ?_, ext⟩
  · intro x z
    exact Or.inl ((w.terminals z).elim id (fun h => n (H ⟨z, h⟩)))
  -- An essential terminal at the limit cannot disappear from a later stage of the chain.
  · rintro x ⟨z, ht⟩
    have ⟨j, N⟩ := Set.mem_iUnion.mp z.left
    apply H ⟨z, j, ?_⟩
    intro k K
    exact
      Classical.byContradiction
        (fun miss =>
          (roof_sdiff_subset_of_essential
                (by simpa only [← L.trim β] using L.mono (c k).le)
                ⟨L.mono (mono K) ((g j).roofed N), miss⟩).right
            (L.trim β ▸ ht))

/-- The vertices lying on a common ladder track with the given vertex. -/
@[expose] def trackThrough (x : V) : Set V :=
  {z | ∃ u, x ∈ L.track u ∧ z ∈ L.track u}

omit [WellFoundedLT I] [IsRegularCardinalOrder I] in
lemma countable_trackThrough (x : V) : (L.trackThrough x).Countable := by
  by_cases some : ∃ u, x ∈ L.track u
  · have ⟨u, a⟩ := some
    apply (L.countable_track u).mono
    rintro z ⟨v, hv, hz⟩
    exact
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.pairwise_disjoint_track ne) hv a) ▸
        hz
  · apply countable_empty.mono
    rintro z ⟨u, a, _⟩
    exact (some ⟨u, a⟩).elim

/-- A bounded packing with disjoint interiors, maximal or backed by a larger packing. -/
@[expose]
def IsReserve {P : Type z} (b : Set P) (inner a : P → Set V) (κ : Cardinal.{z}) (X : Set V)
    (H : Set P) :=
  DisjointInteriors b inner H ∧
    #H ≤ κ ∧
      (∀ p ∈ H, a p ⊆ X) ∧
        (Maximal (DisjointInteriors b inner) H ∨
          (#H = κ ∧ ∃ W, DisjointInteriors b inner W ∧ #W = succ κ))

lemma IsReserve.exists_disjointInteriors_of_escape {P : Type z} {b : Set P}
    {inner a : P → Set V} {κ : Cardinal.{z}} {X : Set V} {H : Set P}
    (h : IsReserve b inner a κ X H) (sub : ∀ p, inner p ⊆ a p) {q : P} (valid : q ∈ b)
    (outside : ¬a q ⊆ X) (Aj : Disjoint (inner q) X) :
    ∃ W, DisjointInteriors b inner W ∧ #W = succ κ :=
  (by
    rcases h.right.right.right with m | h
    · have a : DisjointInteriors b inner (insert q H) :=
        ⟨Set.insert_subset valid m.left.left,
          m.left.right.insert
            (fun p hp _ => Aj.mono_right ((fun p hp =>
              (sub p).trans (h.right.right.left p hp)) p hp))⟩
      have c := m.right a (subset_insert q H) (Set.mem_insert q H)
      exact ((fun member => outside (h.right.right.left q member)) c).elim
    · exact h.right)

open scoped Classical in
lemma exists_small_closed_set_with_reserves [NoMaxOrder I] {κ : Cardinal.{z}}
    (m : Cardinal.aleph0 ≤ κ) (J : cof I = succ κ) (q : L.NoStationaryOmission) (a : I)
    {K : Set I} (club : IsClub K) (Z k : Set V) (small : #k ≤ κ) (w : k ⊆ Z)
    (Bs : ∀ x ∈ Z, ∃ i, x ∈ roofSet G B (L.ends i)) (l : ∀ i, L.differingTracks a i ⊆ Z)
    (aux : ∀ i, L.earlier i ⊆ Z) (n : ∀ x ∈ Z, L.trackThrough x ⊆ Z) {P : Type z}
    (f : Bool → V → Option V → Set P) (inner d : P → Set V) (s : ∀ p, #(d p) ≤ κ)
    (j :
      ∀ color,
        ∀ u ∈ Z \ eventualSet L.ends,
          ∀ v : Option V, (∀ z ∈ v, z ∈ Z) → ∃ H, IsReserve (f color u v) inner d κ Z H) :
    ∃ β > a,
      β ∈ K ∧
        ∃ X : Set V,
          k ⊆ X ∧
            #X ≤ κ ∧
              X ⊆ Z ∩ roofSet G B (L.ends β) ∧
                X ∩ L.ends β ⊆ eventualSet L.ends ∧
                  L.differingTracks a β ⊆ X ∧
                    L.earlier β ⊆ X ∧
                      (∀ x ∈ X, L.trackThrough x ⊆ X) ∧
                        ∀ color,
                          ∀ u ∈ X \ eventualSet L.ends,
                            ∀ v : Option V,
                              (∀ z ∈ v, z ∈ X) →
                                ∃ H, IsReserve (f color u v) inner d κ X H := by
  -- Choose reserves for all admissible pairs before closing the small set.
  let c (u : V) (v : Option V) := u ∈ Z \ eventualSet L.ends ∧ ∀ z ∈ v, z ∈ Z
  let H (color : Bool) (u : V) (v : Option V) :=
    if e : c u v then (j color u e.left v e.right).choose else ∅
  have r color u v (e : c u v) : IsReserve (f color u v) inner d κ Z (H color u v) := by
    simpa only [H, dite_eq_left e] using (j color u e.left v e.right).choose_spec
  let b (color) (u : V) (v) := ⋃ p : H color u v, d p.val
  have bounds color u v : #(b color u v) ≤ κ ∧ b color u v ⊆ Z := by
    by_cases e : c u v
    · have h := r color u v e
      exact
        ⟨mk_iUnion_le_of_bounded m h.right.left _ (fun p => s p.val),
          Set.iUnion_subset fun p => h.right.right.left p.val p.property⟩
    · simp [b, H, e]
  -- Include both colors, whether or not a second vertex is specified.
  let both (u : V) (v) := b false u v ∪ b true u v
  have cap u v : #(both u v) ≤ κ ∧ both u v ⊆ Z :=
    ⟨mk_union_le_of_bounded m (bounds false u v).left (bounds true u v).left,
      Set.union_subset (bounds false u v).right (bounds true u v).right⟩
  -- One closure operation now contains the track and all required reserve vertices.
  let C (u v : V) := (L.trackThrough u ∪ both u none) ∪ both u (some v)
  have ⟨β, lt, inC, X, o, size, inside, CT, D, ear, g⟩ :=
    L.exists_small_closed_set_in_roof m J q a club Z k small w Bs l aux C
      (fun u v =>
        mk_union_le_of_bounded m
          (mk_union_le_of_bounded m
            ((Cardinal.le_aleph0_iff_set_countable.mpr (L.countable_trackThrough u)).trans m)
            (cap u none).left)
          (cap u (some v)).left)
      (fun u y v _ =>
        Set.union_subset (Set.union_subset (n u y) (cap u none).right) (cap u (some v)).right)
  refine
    ⟨β, lt, inC, X, o, size, inside, CT, D, ear, fun x hx z A =>
      g x hx x hx (Or.inl (Or.inl A)), ?_⟩
  -- Restrict each chosen reserve using closure of the resulting set.
  intro color u y v E
  have h := r color u v ⟨⟨(inside y.left).left, y.right⟩, fun z A => (inside (E z A)).left⟩
  refine ⟨H color u v, h.left, h.right.left, ?_, h.right.right.right⟩
  intro p F z A
  have mem : z ∈ b color u v := Set.mem_iUnion.mpr ⟨⟨p, F⟩, A⟩
  have take : z ∈ both u v := by
    cases color with
    | false => exact Or.inl mem
    | true => exact Or.inr mem
  cases v with
  | none => exact g u y.left u y.left (Or.inl (Or.inr take))
  | some t => exact g u y.left t (E t rfl) (Or.inr take)
end Ladder

namespace Warp
open Set
variable (W : Warp G) (X : Set V)

/-- An interval meeting the complement, with cuts only allowed at its endpoints. -/
structure Hole where
  /-- The index of the path containing the interval. -/
  index : W.Index
  /-- The initial vertex position of the interval. -/
  lo : ℕ
  /-- The final vertex position of the interval. -/
  hi : ℕ
  order : lo ≤ hi
  bound : hi ≤ (W.walk index).length
  left : lo = 0 ∨ (W.walk index).getVert lo ∈ X
  right : hi = (W.walk index).length ∨ (W.walk index).getVert hi ∈ X
  clear : ∀ k, lo < k → k < hi → (W.walk index).getVert k ∉ X
  outside : ∃ k, lo ≤ k ∧ k ≤ hi ∧ (W.walk index).getVert k ∉ X
variable {W X}

/-- Extract the subwalk between the two indices delimiting the hole. -/
@[expose] def Hole.walk (r : W.Hole X) :=
  ((W.walk r.index).drop r.lo).take (r.hi - r.lo)

lemma Hole.exists_vertexAt_of_mem_support (r : W.Hole X) {x}
    (mem : x ∈ SimpleGraph.Walk.support r.walk) :
    ∃ k, r.lo ≤ k ∧ k ≤ r.hi ∧ W.vertexAt r.index k x := by
  have ⟨n, c, eq⟩ := List.mem_iff_getElem.mp mem
  have le := r.order
  have d := r.bound
  have b : r.walk.length = r.hi - r.lo := by
    simp only [walk, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
    omega
  have e : n ≤ r.hi - r.lo := by
    rw [SimpleGraph.Walk.length_support, b] at c
    omega
  have a : r.walk.getVert n = (W.walk r.index).getVert (r.lo + n) := by
    simp only [walk, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
      Nat.min_eq_right e]
  refine ⟨r.lo + n, by omega, by omega, ?_⟩
  exact
    ((W.walk r.index).getVert_eq_support_getElem? (by omega)).symm.trans
      (congrArg some (a.symm.trans ((r.walk.support_getElem_eq_getVert c).symm.trans eq)))

private lemma Hole.eq_lo_and_mem_of_overlap (r s : W.Hole X) (idx : r.index = s.index) {k : ℕ}
    (lt : r.lo < s.lo) (a : k ≤ r.hi) (b : s.lo ≤ k) :
    k = s.lo ∧ (W.walk s.index).getVert k ∈ X := by
  have c := s.left.resolve_left (by omega)
  have sep := le_of_not_gt fun gt => r.clear s.lo lt gt (idx.symm ▸ c)
  exact ⟨by omega, (show s.lo = k by omega) ▸ c⟩

open scoped Classical in
/-- Mark the left endpoint with a true tag precisely when it belongs to the cut set. -/
@[expose] def Hole.tag (r : W.Hole X) : G →g G.comap (Prod.fst : V × Bool → V) := by
  exact ⟨fun x => (x, decide (x ∈ X ∧ x = (W.walk r.index).getVert r.lo)), fun h => h⟩

open scoped Classical in
private lemma Hole.tag_ne_of_overlap (r s : W.Hole X) (idx : r.index = s.index) {k x}
    (p : W.vertexAt r.index k x) (lt : r.lo < s.lo) (a : k ≤ r.hi) (b : s.lo ≤ k) :
    r.tag x ≠ s.tag x := by
  have ⟨eq, q⟩ := r.eq_lo_and_mem_of_overlap s idx lt a b
  have l := r.bound
  have f :=
    Option.some.inj (((W.walk r.index).getVert_eq_support_getElem? (by omega)).trans p)
  have AF : x = (W.walk s.index).getVert s.lo := by rw [← f, idx, eq]
  have o := r.order
  have g : x ≠ (W.walk r.index).getVert r.lo := by
    intro e
    have d :=
      (W.vertexAt_unique (e ▸ p)
          (((W.walk r.index).getVert_eq_support_getElem? (n := r.lo) (by omega)).symm)).right
    omega
  intro d
  have c := congrArg Prod.snd d
  have inside := (idx ▸ f) ▸ q
  change
    decide (x ∈ X ∧ x = (W.walk r.index).getVert r.lo) =
      decide (x ∈ X ∧ x = (W.walk s.index).getVert s.lo) at c
  grind (splits := 3)

/-- Lift hole segments to disjoint paths by tagging shared boundary vertices. -/
@[expose] def splitAtHoles (W : Warp G) (X : Set V) : Warp (G.comap (Prod.fst : V × Bool → V))
    where
  Index := W.Hole X
  start r := r.tag ((W.walk r.index).getVert r.lo)
  finish r := r.tag (((W.walk r.index).drop r.lo).getVert (r.hi - r.lo))
  walk r := r.walk.map r.tag
  isPath r := (((W.isPath r.index).drop _).take _).map (fun _ _ e => congrArg Prod.fst e)
  disjoint := by
    intro r s ne
    apply Set.disjoint_left.mpr
    intro z c b
    -- Unfold both tagged walks and project a potential collision to the original paths.
    change z ∈ SimpleGraph.Walk.support (r.walk.map r.tag) at c
    change z ∈ SimpleGraph.Walk.support (s.walk.map s.tag) at b
    rw [SimpleGraph.Walk.support_map, List.mem_map] at c b
    obtain ⟨x, i, rfl⟩ := c
    have ⟨v, j, a⟩ := b
    obtain rfl : v = x := congrArg Prod.fst a
    have ⟨k, h, g, p⟩ := r.exists_vertexAt_of_mem_support i
    have ⟨m, f, d, q⟩ := s.exists_vertexAt_of_mem_support j
    obtain ⟨idx, rfl⟩ := W.vertexAt_unique p q
    rcases lt_trichotomy r.lo s.lo with lt | eq | gt
    · exact r.tag_ne_of_overlap s idx p lt g f a.symm
    · exact
        ne
          ((by
            have e (a b : W.Hole X) (i : a.index = b.index) (l : a.lo = b.lo)
              (h : a.hi < b.hi) : False := by
              have bound := b.bound
              rcases a.right with endAt | hit
              · rw [i] at endAt
                omega
              · by_cases d : b.lo < a.hi
                · exact b.clear a.hi d h (i ▸ hit)
                · have ⟨k, g, f, c⟩ := a.outside
                  exact c ((show a.hi = k by omega) ▸ hit)
            have hi :=
              le_antisymm (le_of_not_gt (e s r idx.symm eq.symm))
                (le_of_not_gt (e r s idx eq))
            cases r
            cases s
            simp_all))
    · exact s.tag_ne_of_overlap r idx.symm q gt d h a

lemma map_fst_support_splitAtHoles (W : Warp G) (X : Set V) (r : W.Hole X) :
    (SimpleGraph.Walk.support ((W.splitAtHoles X).walk r)).map Prod.fst =
      SimpleGraph.Walk.support r.walk := by
  -- Forgetting the tag after mapping a hole acts as the identity on its vertices.
  change (SimpleGraph.Walk.support (r.walk.map r.tag)).map Prod.fst = _
  rw [SimpleGraph.Walk.support_map, List.map_map]
  change (SimpleGraph.Walk.support r.walk).map id = _
  exact List.map_id _
end Warp

namespace Warp
variable {W : Warp G} {X : Set V}

open scoped Classical in
lemma Hole.exists_of_edge_outside {i : W.Index} {k : ℕ} (live : k < (W.walk i).length)
    (outside : (W.walk i).getVert k ∉ X ∨ (W.walk i).getVert (k + 1) ∉ X) :
    ∃ r : W.Hole X, r.index = i ∧ r.lo ≤ k ∧ k < r.hi := by
  let left (t : ℕ) := t = 0 ∨ (W.walk i).getVert t ∈ X
  let lo := Nat.findGreatest left k
  have le : lo ≤ k := Nat.findGreatest_le k
  have b : left lo := Nat.findGreatest_spec (m := 0) (Nat.zero_le k) (Or.inl rfl : left 0)
  let right (t : ℕ) := t = (W.walk i).length ∨ (W.walk i).getVert t ∈ X
  have last : k < (W.walk i).length ∧ right (W.walk i).length := ⟨live, Or.inl rfl⟩
  have e : ∃ t, k < t ∧ right t := ⟨_, last⟩
  let hi := Nat.find e
  have a : k < hi ∧ right hi := Nat.find_spec e
  refine ⟨⟨i, lo, hi, le.trans a.left.le, Nat.find_min' e last, b,
    a.right, ?_, ?_⟩, rfl, le, a.left⟩
  · intro t lt c d
    by_cases prev : t ≤ k
    · exact Nat.findGreatest_is_greatest lt prev (Or.inr d)
    · exact Nat.find_min e c ⟨Nat.lt_of_not_ge prev, Or.inr d⟩
  grind (splits := 3)

lemma Hole.notMem_or_notMem_of_between (r : W.Hole X) {k} (lo : r.lo ≤ k) (hi : k < r.hi) :
    (W.walk r.index).getVert k ∉ X ∨ (W.walk r.index).getVert (k + 1) ∉ X := by
  by_contra! h
  have a := lo.eq_of_not_lt (fun lt => r.clear k lt hi h.left)
  have b : k + 1 = r.hi := by
    by_contra ne
    exact r.clear _ (by omega) (by omega) h.right
  have ⟨j, e, d, c⟩ := r.outside
  grind (splits := 3)

lemma Hole.exists_of_length_eq_zero {i : W.Index} (b : (W.walk i).length = 0)
    (a : W.start i ∉ X) : ∃ r : W.Hole X, r.index = i ∧ r.lo = 0 ∧ r.hi = 0 :=
  ⟨⟨i, 0, 0, le_rfl, Nat.zero_le _, Or.inl rfl, Or.inl b.symm, fun k _ h =>
      (Nat.not_lt_zero k h).elim, ⟨0, le_rfl, le_rfl, by simpa using a⟩⟩,
    rfl, rfl, rfl⟩

private lemma Hole.length_splitAtHoles (r : W.Hole X) :
    ((W.splitAtHoles X).walk r).length = r.hi - r.lo := by
  -- Mapping the hole into the tagged graph preserves its length.
  change (r.walk.map r.tag).length = _
  rw [Walk.length_map]
  simp only [walk, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
  exact Nat.min_eq_left (Nat.sub_le_sub_right r.bound _)

private lemma Hole.fst_getVert_splitAtHoles (r : W.Hole X) {j} (bound : j ≤ r.hi - r.lo) :
    (((W.splitAtHoles X).walk r).getVert j).fst = (W.walk r.index).getVert (r.lo + j) := by
  -- Remove the tag before translating from the hole index to the original walk.
  change ((r.walk.map r.tag).getVert j).fst = _
  rw [Walk.getVert_map]
  change r.walk.getVert j = _
  simp only [walk, SimpleGraph.Walk.take_getVert, SimpleGraph.Walk.drop_getVert,
    Nat.min_eq_right bound]

lemma exists_splitAtHoles_edge_iff {x y : V} :
    (∃ a b : Bool, (W.splitAtHoles X).edge (x, a) (y, b)) ↔ W.edge x y ∧ (x ∉ X ∨ y ∉ X) := by
  constructor
  · rintro ⟨a, b, e⟩
    have ⟨r, j, h, src, c⟩ := edge_iff_getVert.mp e
    -- The index of a split walk is the hole containing this edge.
    change W.Hole X at r
    rw [r.length_splitAtHoles] at h
    have le := r.order
    have bound := r.bound
    have u := (r.fst_getVert_splitAtHoles h.le).symm.trans (congrArg Prod.fst src)
    have v := (r.fst_getVert_splitAtHoles h).symm.trans (congrArg Prod.fst c)
    refine ⟨edge_iff_getVert.mpr ⟨r.index, r.lo + j, by omega, u, v⟩, ?_⟩
    simpa only [Nat.add_assoc, u, v] using
      r.notMem_or_notMem_of_between (k := r.lo + j) (Nat.le_add_right ..) (by omega)
  · rintro ⟨e, d⟩
    obtain ⟨i, k, h, rfl, rfl⟩ := edge_iff_getVert.mp e
    have ⟨r, eq, lo, hi⟩ := Hole.exists_of_edge_outside h d
    let j := k - r.lo
    have f : j < ((W.splitAtHoles X).walk r).length := by
      rw [r.length_splitAtHoles]
      dsimp [j]
      omega
    have g :
      (W.splitAtHoles X).edge (((W.splitAtHoles X).walk r).getVert j)
        (((W.splitAtHoles X).walk r).getVert (j + 1)) :=
      edge_iff_getVert.mpr ⟨r, j, f, rfl, rfl⟩
    have src := r.fst_getVert_splitAtHoles (j := j) (r.length_splitAtHoles ▸ f).le
    have c := r.fst_getVert_splitAtHoles (j := j + 1) (r.length_splitAtHoles ▸ f)
    have s : r.lo + j = k := Nat.add_sub_of_le lo
    grind (splits := 3)
end Warp
end Web.CardinalInduction
end PaperLib.Menger
end

end
