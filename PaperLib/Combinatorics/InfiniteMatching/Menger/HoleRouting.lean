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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Rerouting

/-!
# Disjoint routes through gaps in a path family

The endpoints of the lifted pieces determine how to route through holes. Checking
overlap in each direction ensures that the resulting diagram still represents a
family of disjoint paths.

## Main definitions

* `HoleRouting`
* `kept`

## Main results

* `nonempty_holeRouting`
* `diagram_isWarp`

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

namespace Warp
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u} {n : ℕ}

namespace RunBlocks
variable (C : RunBlocks r n)

private lemma forward_meeting (b : Warp.RoutingState.Run r n) (c : u ∈ Set.range Z.start)
    (d : Set.range Y.start ⊆ Set.range Z.start) {t s : Fin C.blockCount} (lt : t < s)
    {x : V} (h : x ∈ SimpleGraph.Walk.support (C.link (2 * t.val)))
    (e : x ∈ SimpleGraph.Walk.support (C.link (2 * s.val))) :
    x = C.vertex (2 * t.val + 1) ∧ x = C.vertex (2 * s.val) := by
  have f := C.forward_link t
  have g := C.forward_link s
  rw [f.right.right.right] at h
  rw [g.right.right.right] at e
  have a :=
    SingleSourceState.forward_overlap b c d (C.cut.strictMono t.castSucc_lt_succ)
      (C.cut.monotone lt) (C.cut.strictMono s.castSucc_lt_succ)
      ((C.cut.monotone (Fin.le_last _)).trans_eq C.cut_last) f.right.left g.right.left g.left h e
  exact ⟨a.left, a.right.trans (C.even_vertex s.castSucc).symm⟩

private lemma vertexAt_of_support_segment {i : Y.Index} {lo hi : ℕ} {a b : V} (p : G.Walk a b)
    (le : lo ≤ hi) (bound : hi ≤ (Y.walk i).length)
    (c :
      (SimpleGraph.Walk.support p) =
        List.ofFn (fun k : Fin (hi - lo + 1) => (Y.walk i).getVert (lo + k.val))) :
    Y.vertexAt i lo a ∧
      Y.vertexAt i hi b ∧
        ∀ x ∈ SimpleGraph.Walk.support p, ∃ k, lo ≤ k ∧ k ≤ hi ∧ Y.vertexAt i k x := by
  have e : p.length = hi - lo := by simpa using congrArg List.length c
  have d (k : ℕ) (f : k ≤ hi - lo) : p.getVert k = (Y.walk i).getVert (lo + k) := by
    apply Option.some.inj
    rw [p.getVert_eq_support_getElem? (e ▸ f), c, List.getElem?_ofFn,
      dite_eq_left (by omega)]
  have first := d 0 (Nat.zero_le _)
  have last := d p.length (by omega)
  simp only [SimpleGraph.Walk.getVert_zero, Nat.add_zero] at first
  rw [SimpleGraph.Walk.getVert_length, show lo + p.length = hi by omega] at last
  refine
    ⟨first ▸ ((Y.walk i).getVert_eq_support_getElem? (le.trans bound)).symm,
      last ▸ ((Y.walk i).getVert_eq_support_getElem? bound).symm, ?_⟩
  intro x mem
  rw [c, List.mem_ofFn] at mem
  have ⟨k, eq⟩ := mem
  refine ⟨lo + k.val, by omega, by omega, ?_⟩
  exact ((Y.walk i).getVert_eq_support_getElem? (by omega)).symm.trans (congrArg some eq)
end RunBlocks
end Warp

namespace Warp.RunBlocks
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u} {n : ℕ}
variable (C : RunBlocks r n)

private lemma cut_succ_pos (t : Fin C.blockCount) : 0 < C.cut t.succ :=
  C.cut_zero ▸ C.cut.strictMono (Nat.zero_lt_succ _)

private lemma reverse_block_vertices (t : Fin C.blockCount) (a : C.cut t.succ < n) :
    let c := C.cut t.succ;
    let j := 2 * t.val + 1
    ∃ i,
      (r (c - 1)).positionIndex i < (r c).positionIndex i ∧
        Y.vertexAt i ((r (c - 1)).positionIndex i) (C.vertex (j + 1)) ∧
          Y.vertexAt i ((r c).positionIndex i) (C.vertex j) ∧
            ∀ x ∈ SimpleGraph.Walk.support (C.link j),
              ∃ k,
                (r (c - 1)).positionIndex i ≤ k ∧
                  k ≤ (r c).positionIndex i ∧ Y.vertexAt i k x := by
  have ⟨_, i, up, _, supp⟩ := (C.reverse_link t).resolve_left (fun h => a.ne h.left)
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp ((r (C.cut t.succ)).position i)
  rw [SimpleGraph.Walk.length_support] at bound
  have ⟨lo, hi, points⟩ := vertexAt_of_support_segment _ up.le (by omega) supp
  exact ⟨i, up, lo, hi, fun x hx => points x (by simpa using hx)⟩

private lemma reverse_meeting (e : Warp.RoutingState.Run r n) {t s : Fin C.blockCount} (lt : t < s)
    (d : C.cut s.succ < n) {x : V} (o : x ∈ SimpleGraph.Walk.support (C.link (2 * t.val + 1)))
    (l : x ∈ SimpleGraph.Walk.support (C.link (2 * s.val + 1))) :
    x = C.vertex (2 * t.val + 1) ∧ x = C.vertex (2 * s.val + 1 + 1) := by
  have f := C.cut.strictMono (Fin.succ_lt_succ_iff.mpr lt)
  have g := C.cut_succ_pos t
  have ⟨i, _, _, hi, p⟩ := C.reverse_block_vertices t (f.trans d)
  have ⟨h, _, lo, _, q⟩ := C.reverse_block_vertices s d
  have ⟨k, _, khi, ox⟩ := p x o
  have ⟨m, mlo, _, oy⟩ := q x l
  have c :=
    SingleSourceState.eq_held_of_reverse_overlap (a := C.cut t.succ - 1) (b :=
      C.cut s.succ - 1) e (by omega) (by omega) ox oy
      (by simpa only [Nat.sub_add_cancel g] using khi) mlo
  rw [Nat.sub_add_cancel g] at c
  exact
    ⟨c.left.trans (Option.some.inj (((r _).position i).symm.trans hi)),
      c.right.trans (Option.some.inj (((r _).position h).symm.trans lo))⟩

private lemma eq_of_vertexAt {i : Y.Index} {k x y} (p : Y.vertexAt i k x) (q : Y.vertexAt i k y) :
    x = y :=
  Option.some.inj (p.symm.trans q)

private lemma mixed_meeting (c : Warp.RoutingState.Run r n) (A : u ∈ Set.range Z.start)
    (D : (r 0).current ∉ Y.vertices) (E : Set.range Y.start ⊆ Set.range Z.start)
    (zero : ∀ i, (r 0).positionIndex i = 0) (B : (r n).current ∉ Y.vertices)
    (t s : Fin C.blockCount) (v : C.cut s.succ < n) {x : V}
    (H : x ∈ SimpleGraph.Walk.support (C.link (2 * t.val)))
    (N : x ∈ SimpleGraph.Walk.support (C.link (2 * s.val + 1))) :
    allowedCrossing (2 * t.val) (2 * s.val + 1) (C.vertex (2 * t.val)) (C.vertex (2 * t.val + 1))
      (C.vertex (2 * s.val + 1)) (C.vertex (2 * s.val + 1 + 1)) x := by
  have ⟨i, _, bot, top, points⟩ := C.reverse_block_vertices s v
  have ⟨k, left, right, ox⟩ := points x N
  have ps := C.cut_succ_pos s
  have J := C.cut_succ_pos t
  have I := (C.cut.monotone (Fin.le_last t.succ)).trans_eq C.cut_last
  have G : x ∈ Y.vertices := ⟨i, List.mem_of_getElem? ox⟩
  -- First check the two ends of the forward block against the reverse traversal.
  by_cases g : x = C.vertex (2 * t.val)
  · have y := g.trans (C.even_vertex t.castSucc)
    by_cases z : t.castSucc = 0
    · rw [z, C.cut_zero] at y
      exact (D (y ▸ G)).elim
    have ⟨p, ep⟩ := Fin.exists_succ_eq_of_ne_zero z
    have R : p.val + 1 = t.val := congrArg Fin.val ep
    have M : C.cut p.succ < n := ep ▸ (C.cut.strictMono t.castSucc_lt_succ).trans_le I
    have K := C.cut_succ_pos p
    have ⟨h, up, low, _, _⟩ := C.reverse_block_vertices p M
    rw [show 2 * p.val + 1 + 1 = 2 * t.val by omega, ← g] at low
    obtain ⟨rfl, pos⟩ := Y.vertexAt_unique low ox
    have m :=
      SingleSourceState.forward_start_meeting (j := C.cut p.succ - 1) (b :=
        C.cut s.succ - 1) c (by omega) (by omega) pos
        (by simpa only [Nat.sub_add_cancel K, ← pos] using up) left
        (by simpa only [Nat.sub_add_cancel ps] using right)
    rcases m with eq | ⟨_, eq⟩
    · have F : s = p :=
        Fin.succ_injective _ (C.cut.injective (by omega : C.cut s.succ = C.cut p.succ))
      subst s
      exact Or.inr (Or.inl ⟨by omega, g⟩)
    · grind [eq_of_vertexAt]
  by_cases o : x = C.vertex (2 * t.val + 1)
  · by_cases d : C.cut t.succ = n
    · exact
        (B
            (d ▸
              (o.trans ((C.reverse_link t).resolve_right (fun h => h.left.ne d)).right ▸ G))).elim
    have ⟨h, up, _, high, _⟩ := C.reverse_block_vertices t (lt_of_le_of_ne I d)
    rw [← o] at high
    obtain ⟨rfl, pos⟩ := Y.vertexAt_unique high ox
    rcases
      (SingleSourceState.forward_end_meeting (j := C.cut t.succ - 1) (b := C.cut s.succ - 1)
        c (by omega) (by omega) (pos ▸ up) (by simpa only [Nat.sub_add_cancel J] using pos)
        left (by simpa only [Nat.sub_add_cancel ps] using right)) with
      eq | ⟨_, eq⟩
    · have F : s = t :=
        Fin.succ_injective _ (C.cut.injective (by omega : C.cut s.succ = C.cut t.succ))
      subst s
      exact Or.inl ⟨rfl, o⟩
    · grind [eq_of_vertexAt]
  -- At an interior meeting the run identifies a unique earlier reverse step.
  have f := C.forward_link t
  rw [f.right.right.right] at H
  have ⟨j, aj, jc, atJ⟩ := (mem_blockVertices (r := r) H).resolve_right (Ne.symm o)
  have P :=
    lt_of_le_of_ne aj (fun eq => g (atJ.symm.trans (eq ▸ (C.even_vertex t.castSucc).symm)))
  have L : j - 1 + 1 = j := by omega
  have ⟨l, la, lo, hi, unique⟩ :=
    SingleSourceState.forward_interior (a := C.cut t.castSucc) (j := j - 1) c A E zero
      (by omega) (by omega) (fun z a b => f.left z a (by omega)) (i := i) (k := k)
      (by rwa [L, atJ])
  have O := unique _ (by omega) left (by simpa only [Nat.sub_add_cancel ps] using right)
  subst l
  rw [Nat.sub_add_cancel ps] at hi
  have w : s.val + 1 ≤ t.val :=
    (C.cut.le_iff_le.mp (show C.cut s.succ ≤ C.cut t.castSucc by omega))
  exact
    Or.inr
      (Or.inr
        (Or.inr
          (Or.inr
            ⟨by omega, g, o, fun e => hi.ne (Y.vertexAt_unique (e ▸ ox) top).right, fun e =>
              lo.ne (Y.vertexAt_unique bot (e ▸ ox)).right⟩)))

/-- Odd link indices indicate traversal in the reverse direction. -/
private def isBackward (j : ℕ) :=
  decide (j % 2 = 1)

private lemma even_index_of_forward {j : ℕ} (lt : j < 2 * C.blockCount - 1)
    (a : isBackward j = false) : ∃ t : Fin C.blockCount, j = 2 * t.val := by
  have b : j % 2 ≠ 1 := by simpa [isBackward] using a
  exact
    ⟨⟨j / 2, by omega⟩, by
      -- Project the proposed finite index to its natural number.
      change j = 2 * (j / 2)
      omega⟩

private lemma odd_index_of_backward {j : ℕ} (lt : j < 2 * C.blockCount - 1)
    (a : isBackward j = true) :
    ∃ t : Fin C.blockCount, j = 2 * t.val + 1 ∧ C.cut t.succ < n := by
  have c : j % 2 = 1 := by simpa [isBackward] using a
  let t : Fin C.blockCount := ⟨j / 2, by omega⟩
  exact
    ⟨t, by
      dsimp [t]
      omega,
      (C.cut.strictMono (show j / 2 + 1 < C.blockCount by omega)).trans_eq C.cut_last⟩

private lemma ne_of_nontrivial_infix {x y : V} (p : G.Walk x y) {i : Z.Index}
    (b : (SimpleGraph.Walk.support p) <:+: (SimpleGraph.Walk.support (Z.walk i)))
    (c : 1 < (SimpleGraph.Walk.support p).length) : x ≠ y := by
  rintro rfl
  simp [(SimpleGraph.Walk.isPath_iff_nil.mp
          (p.isPath_def.mpr ((Z.isPath i).support_nodup.sublist b.sublist))).eq_nil] at c

/-- Assemble an alternating trace from the blocks of a finite run. -/
private def trace (c : Warp.RoutingState.Run r n) (g : u ∈ Set.range Z.start)
    (o : (r 0).current ∉ Y.vertices) (p : Set.range Y.start ⊆ Set.range Z.start)
    (zero : ∀ i, (r 0).positionIndex i = 0) (m : (r n).current ∉ Y.vertices) :
    AlternatingPath Z Y where
  size := some (2 * C.blockCount - 1)
  junction := C.vertex
  backward := isBackward
  link := C.link
  ne_next j
    live := by
    -- Even links move forward and odd links traverse a previously occupied segment.
    have lt := live _ rfl
    cases b : isBackward j with
    | false =>
      obtain ⟨t, rfl⟩ := C.even_index_of_forward lt b
      have l := C.forward_link t
      have ⟨i, frag⟩ := l.right.right.left
      apply ne_of_nontrivial_infix _ frag
      rw [l.right.right.right, List.length_ofFn]
      have := C.cut.strictMono t.castSucc_lt_succ
      omega
    | true =>
      obtain ⟨t, rfl, ht⟩ := C.odd_index_of_backward lt b
      have ⟨i, up, lo, hi, _⟩ := C.reverse_block_vertices t ht
      intro eq
      exact up.ne (Y.vertexAt_unique lo (eq ▸ hi)).right
  alternates j _ := by grind [isBackward]
  forward_infix j live
    fw := by
    obtain ⟨t, rfl⟩ := C.even_index_of_forward (live _ rfl) fw
    exact (C.forward_link t).right.right.left
  reverse_infix j live
    rev := by
    obtain ⟨t, rfl, ht⟩ := C.odd_index_of_backward (live _ rfl) rev
    have ⟨_, i, _, frag, _⟩ := (C.reverse_link t).resolve_left (fun h => ht.ne h.left)
    exact ⟨i, frag⟩
  first _
    _ := by exact (C.even_vertex 0).trans (congrArg (fun k => (r k).current) C.cut_zero) ▸ o
  last j size _ := Option.some.inj size ▸ C.finish ▸ m
  overlap i j hi hj ne eq x hx
    hy := by
    -- Order the two links so the meeting lemmas determine which endpoints coincide.
    suffices ordered :
      ∀ i j,
        i < j →
          j < 2 * C.blockCount - 1 →
            isBackward i = isBackward j →
              ∀ x ∈ SimpleGraph.Walk.support (C.link i),
                x ∈ SimpleGraph.Walk.support (C.link j) →
                  (x = C.vertex i ∧ x = C.vertex (j + 1)) ∨
                    (x = C.vertex (i + 1) ∧ x = C.vertex j)
      by
      rcases lt_or_gt_of_ne ne with lt | gt
      · grind
      · grind
    intro a b lt q d z w v
    cases dir : isBackward a with
    | false =>
      obtain ⟨t, rfl⟩ := C.even_index_of_forward (lt.trans q) dir
      obtain ⟨s, rfl⟩ := C.even_index_of_forward q (d ▸ dir)
      exact Or.inr (C.forward_meeting c g p (by omega) w v)
    | true =>
      obtain ⟨t, rfl, _⟩ := C.odd_index_of_backward (lt.trans q) dir
      obtain ⟨s, rfl, live⟩ := C.odd_index_of_backward q (d ▸ dir)
      exact Or.inl (C.reverse_meeting c (by omega) live w v)
  cross f s hf hs fw rev x hx
    hy := by
    obtain ⟨t, rfl⟩ := C.even_index_of_forward (hf _ rfl) fw
    obtain ⟨j, rfl, live⟩ := C.odd_index_of_backward (hs _ rfl) rev
    exact C.mixed_meeting c g o p zero m t j live hx hy
end Warp.RunBlocks

namespace Warp.RunBlocks
variable {Z Y : Warp G} {u : V} {r : ℕ → SingleSourceState Z Y u} {n : ℕ}

private lemma safeIntervals_of_runBlocks (C : RunBlocks r n) (v : u ∈ Set.range Z.start)
    (A : u ∉ Y.vertices) (F : Set.range Y.start ⊆ Set.range Z.start)
    (D : r 0 = SingleSourceState.initial v A F) (m : Warp.RoutingState.Run r n)
    (I : (r n).current ∉ Y.vertices) (Q : AlternatingPath Z Y) {k : ℕ} (H : Q.size = some k)
    (le : k ≤ 2 * C.blockCount - 1) (p : ∀ j, Q.backward j = isBackward j)
    (o : ∀ j, SimpleGraph.Walk.support (Q.link j) = SimpleGraph.Walk.support (C.link j))
    (d : Fin (C.blockCount + 1)) (G : ∀ t : Fin C.blockCount, 2 * t.val < k → t.succ ≤ d)
    (z : ∀ t : Fin C.blockCount, 2 * t.val + 1 < k ↔ t.succ ≤ d ∧ C.cut t.succ < n) :
    Nonempty Q.SafeIntervals := by
  have f (j) (K : j < C.cut d) :=
    m j (K.trans_le ((C.cut.monotone (Fin.le_last d)).trans_eq C.cut_last))
  -- Read forward edges from departures before the chosen cut.
  apply SingleSourceState.nonempty_safeIntervals_of_blocks v A F D f Q
  · rintro x y ⟨j, live, fw, edge⟩
    have B := live _ H
    obtain ⟨t, rfl⟩ := C.even_index_of_forward (B.trans_le le) (p j ▸ fw)
    rw [o] at edge
    have w := C.forward_link t
    have ⟨i, frag⟩ := w.right.right.left
    exact
      ⟨SingleSourceState.block_departure f (C.cut.monotone (G t B)) (w.right.right.right ▸ edge), i,
        edge.trans frag⟩
  · intro h l
    have s (t) (g : C.cut t.succ < n) :=
      ((C.reverse_link t).resolve_left (fun e => g.ne e.left)).right
    let c (t) (g : C.cut t.succ < n) := (s t g).choose
    -- A reverse block removes exactly the edges between consecutive recorded positions.
    have q (t) (g : C.cut t.succ < n) :
      (∃ x y,
          Y.vertexAt h l x ∧
            Y.vertexAt h (l + 1) y ∧
              [x, y] <:+: (SimpleGraph.Walk.support (Q.link (2 * t.val + 1)).reverse)) ↔
        c t g = h ∧
          (r (C.cut t.succ - 1)).positionIndex h ≤ l ∧
            l < (r (C.cut t.succ)).positionIndex h := by
      rw [SimpleGraph.Walk.support_reverse, o, ← SimpleGraph.Walk.support_reverse,
        ((s t g).choose_spec).right.right]
      obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp ((r (C.cut t.succ)).position (c t g))
      rw [SimpleGraph.Walk.length_support] at bound
      refine
            (SingleSourceState.block_removed_iff (Y := Y) (i := c t g) (h := h) (k := l)
                  (a := (r (C.cut t.succ - 1)).positionIndex (c t g)) (b :=
                  (r (C.cut t.succ)).positionIndex (c t g)) (by omega)).trans
              ⟨?_, ?_⟩ <;>
          rintro ⟨rfl, a, b⟩ <;>
        exact ⟨rfl, a, b⟩
    -- Take the union of these intervals over the blocks included in the trace.
    refine
      Iff.trans ?_
        (SingleSourceState.reverse_block_union m I _ C.cut_zero C.cut_last
          (fun j K jump => (C.mem_range_cut _).mpr (Or.inr (Or.inr ⟨j, K, rfl, jump⟩))) c
          (fun t g => (s t g).choose_spec.left) d h l)
    constructor
    · rintro ⟨x, y, ox, oy, j, live, rev, edge⟩
      have B := live _ H
      obtain ⟨t, rfl, g⟩ := C.odd_index_of_backward (B.trans_le le) (p j ▸ rev)
      exact ⟨t, ((z t).mp B).left, g, (q t g).mp ⟨x, y, ox, oy, edge⟩⟩
    · rintro ⟨t, td, g, interval⟩
      have ⟨x, y, ox, oy, edge⟩ := (q t g).mpr interval
      refine
        ⟨x, y, ox, oy, _, fun j eq => Option.some.inj (H.symm.trans eq) ▸ (z t).mpr ⟨td, g⟩,
          ?_, edge⟩
      rw [p]
      simp [isBackward, Nat.add_mod]
end Warp.RunBlocks

namespace AlternatingPath
open Warp

private lemma finiteItineraryTraces (G : SimpleGraph V) : FiniteItineraryTraces G := by
  intro Z Y u l m o r n b a e
  have ⟨C⟩ := nonempty_runBlocks r a e
  have c : (r 0).current = u := b ▸ rfl
  let Q :=
    C.trace a l
      (by
        rw [c]
        exact m)
      o (fun _ => b ▸ rfl) e
  let k := 2 * C.blockCount - 1
  have g : Nonempty Q.SafeIntervals := by
    apply
      RunBlocks.safeIntervals_of_runBlocks C l m o b a e Q rfl le_rfl (fun _ => rfl)
        (fun _ => rfl) _ (fun t _ => Fin.le_last _)
    intro t
    have p : C.cut t.succ < n ↔ t.succ < Fin.last C.blockCount :=
      ⟨fun h => C.cut.lt_iff_lt.mp (h.trans_eq C.cut_last.symm), fun h =>
        (C.cut.strictMono h).trans_eq C.cut_last⟩
    grind (splits := 3)
  refine
    ⟨Q, k, rfl,
      (C.even_vertex 0).trans ((congrArg (fun j => (r j).current) C.cut_zero).trans c),
      C.finish, safe_prefix_of_reverse_cuts Q rfl g ?_, g⟩
  intro j f back
  obtain ⟨s, rfl, ht⟩ := RunBlocks.odd_index_of_backward C f back
  apply
    RunBlocks.safeIntervals_of_runBlocks C l m o b a e _ rfl f (fun _ => rfl) (fun _ => rfl)
      s.succ
  · grind
  · intro t
    have d : t.succ ≤ s.succ ↔ t.val ≤ s.val := Fin.succ_le_succ_iff
    constructor
    · intro lt
      have ts := d.mpr (by omega)
      exact ⟨ts, (C.cut.monotone ts).trans_lt ht⟩
    · intro h
      have := d.mp h.left
      omega

private lemma distinct_ends_of_compatible {Z Y : Warp G} (c : Set.range Y.start ⊆ Set.range Z.start)
    (b : Disjoint (Set.range Z.start \ Set.range Y.start) Y.vertices)
    (a : Z.terminalCompatible Y) :
    hasDistinctEnds Z Y (Set.range Z.start \ Set.range Y.start) :=
  hasDistinctEnds_of_finiteItineraryTraces (finiteItineraryTraces G) c b a
end AlternatingPath

namespace Warp
variable {W Y : Warp G} {X : Set V}

open scoped Classical in
private lemma splitAtHoles_tag (r : W.Hole X) {z : V × Bool}
    (mem : z ∈ SimpleGraph.Walk.support ((W.splitAtHoles X).walk r)) :
    z.snd = decide (z.fst ∈ X ∧ z.fst = (W.walk r.index).getVert r.lo) := by
  -- The split walk maps the original fragment to vertices carrying a boundary tag.
  change z ∈ SimpleGraph.Walk.support (SimpleGraph.Walk.map _ _) at mem
  rw [SimpleGraph.Walk.support_map, List.mem_map] at mem
  obtain ⟨x, _, rfl⟩ := mem
  rfl

open scoped Classical in
private lemma splitAtHoles_boundary (r : W.Hole X) {z : V × Bool}
    (mem : z ∈ SimpleGraph.Walk.support ((W.splitAtHoles X).walk r)) (a : z.fst ∈ X) :
    (z.snd = true → z = (W.splitAtHoles X).start r) ∧
      (z.snd = false → z = (W.splitAtHoles X).finish r) := by
  have g := splitAtHoles_tag r mem
  constructor
  · intro d
    have eq := (of_decide_eq_true (g.symm.trans d)).right
    apply Prod.ext eq
    -- Evaluate the start tag at the left endpoint of the hole.
    change z.snd = decide (_ ∈ X ∧ _ = _)
    rw [← eq]
    simp [d, a]
  · intro h
    have p := List.mem_map_of_mem (f := Prod.fst) mem
    rw [map_fst_support_splitAtHoles W X r] at p
    have ⟨k, lo, hi, occ⟩ := r.exists_vertexAt_of_mem_support p
    have vx :=
      Option.some.inj
        (((W.walk r.index).getVert_eq_support_getElem? (hi.trans r.bound)).trans occ)
    have b : k ≠ r.lo := fun eq => by grind (splits := 3)
    have c : k = r.hi := by
      by_contra ne
      exact r.clear k (lt_of_le_of_ne lo (Ne.symm b)) (lt_of_le_of_ne hi ne) (vx ▸ a)
    rw [splitAtHoles_finish r]
    exact Prod.ext (c ▸ vx.symm) h

lemma endpoints_of_infix {U : Type z} {H : SimpleGraph U} {a b c d : U} {p : H.Walk a b}
    {q : H.Walk c d} (f : (SimpleGraph.Walk.support p) <:+: (SimpleGraph.Walk.support q))
    (e : q.IsPath) :
    (c ∈ SimpleGraph.Walk.support p → a = c) ∧ (d ∈ SimpleGraph.Walk.support p → b = d) := by
  constructor
  · intro mem
    have ⟨l, eq⟩ :=
      List.Nodup.prefix_of_head_mem_of_infix f (hne := q.support_ne_nil)
        (by simpa using mem) e.support_nodup
    simpa [List.head?_append, List.head?_eq_some_head p.support_ne_nil,
      List.head?_eq_some_head q.support_ne_nil] using congrArg List.head? eq
  · intro mem
    have ⟨l, eq⟩ :=
      List.Nodup.suffix_of_getLast_mem_of_infix f (hne := q.support_ne_nil)
        (by simpa using mem) e.support_nodup
    simpa [List.getLast?_append, List.getLast?_eq_some_getLast p.support_ne_nil,
      List.getLast?_eq_some_getLast q.support_ne_nil] using congrArg List.getLast? eq

private lemma endpoints_of_tagged_infix {a b z : V × Bool}
    {p : (G.comap (Prod.fst : V × Bool → V)).Walk a b} {r : W.Hole X}
    (d :
      (SimpleGraph.Walk.support p) <:+:
        (SimpleGraph.Walk.support ((W.splitAtHoles X).walk r)))
    (mem : z ∈ SimpleGraph.Walk.support p) (c : z.fst ∈ X) :
    (z.snd = true → z = a) ∧ (z.snd = false → z = b) := by
  have ⟨start, finish⟩ := splitAtHoles_boundary r (d.subset mem) c
  have e := endpoints_of_infix d ((W.splitAtHoles X).isPath r)
  grind (splits := 3)
end Warp

namespace Warp
variable {W R : Warp G} {X : Set V}

/-- Project the graph on tagged vertices onto the original graph. -/
private abbrev forgetTag (G : SimpleGraph V) : G.comap (Prod.fst : V × Bool → V) →g G :=
  ⟨Prod.fst, fun h => h⟩

private lemma support_sheet (R : Warp G) (i : R.Index) :
    (SimpleGraph.Walk.support (R.sheet.walk i)) =
      (SimpleGraph.Walk.support (R.walk i)).map (fun x => (x, false)) :=
  SimpleGraph.Walk.support_map ..

private lemma support_map_forgetTag {a b} (p : (G.comap (Prod.fst : V × Bool → V)).Walk a b) :
    (SimpleGraph.Walk.support (p.map (forgetTag G))) =
      (SimpleGraph.Walk.support p).map Prod.fst :=
  SimpleGraph.Walk.support_map ..

private lemma support_reverse_map_forgetTag {a b}
    (p : (G.comap (Prod.fst : V × Bool → V)).Walk a b) :
    (SimpleGraph.Walk.support (p.map (forgetTag G)).reverse) =
      (SimpleGraph.Walk.support p.reverse).map Prod.fst := by
  rw [SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_map,
    SimpleGraph.Walk.support_reverse, List.map_reverse]
  rfl

private lemma mem_sheet_of_false {z : V × Bool} (mem : z.fst ∈ R.vertices) (a : z.snd = false) :
    z ∈ R.sheet.vertices := by
  have ⟨i, h⟩ := mem
  exact ⟨i, support_sheet R i ▸ List.mem_map.mpr ⟨z.fst, h, Prod.ext rfl a.symm⟩⟩
variable (Q : AlternatingPath (W.splitAtHoles X) R.sheet)

private lemma mem_backward_link {j} (a : Q.liveAt j) (b : Q.backward j = true) {z}
    (mem : z ∈ SimpleGraph.Walk.support (Q.link j)) :
    ∃ i, z.fst ∈ SimpleGraph.Walk.support (R.walk i) ∧ z.snd = false := by
  have ⟨i, frag⟩ := Q.reverse_infix j a b
  exact ⟨i, mem_support_sheet (frag.subset (by simpa using mem))⟩

private lemma tag_eq_false_of_outside {j} (a : Q.liveAt j) {z}
    (mem : z ∈ SimpleGraph.Walk.support (Q.link j)) (clear : z.fst ∉ X) : z.snd = false := by
  cases dir : Q.backward j with
  | false =>
    have ⟨i, frag⟩ := Q.forward_infix j a dir
    classical simpa [clear] using splitAtHoles_tag i (frag.subset mem)
  | true => exact (mem_backward_link Q a dir mem).choose_spec.right

private lemma eq_of_fst_eq_outside {i j} (hi : Q.liveAt i) (d : Q.liveAt j) {a b}
    (f : a ∈ SimpleGraph.Walk.support (Q.link i))
    (e : b ∈ SimpleGraph.Walk.support (Q.link j)) (c : a.fst ∉ X) (eq : a.fst = b.fst) : a = b :=
  Prod.ext eq
    ((tag_eq_false_of_outside Q hi f c).trans (tag_eq_false_of_outside Q d e (eq ▸ c)).symm)

/-- Forget the tags in an alternating trace through the split paths. -/
private def project (g : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (R.walk i), x ∉ X) :
    AlternatingPath W R where
  size := Q.size
  junction j := (Q.junction j).fst
  backward := Q.backward
  link j := (Q.link j).map (forgetTag G)
  ne_next j c
    eq := by
    -- On a single link the underlying vertex determines its tag.
    apply Q.ne_next j c
    cases dir : Q.backward j with
    | false =>
      have ⟨i, f⟩ := Q.forward_infix j c dir
      exact
        Prod.ext eq
          (by
            rw [splitAtHoles_tag i (f.subset (Q.link j).start_mem_support),
              splitAtHoles_tag i (f.subset (Q.link j).end_mem_support), eq])
    | true =>
      exact
        Prod.ext eq
          ((mem_backward_link Q c dir (Q.link j).start_mem_support).choose_spec.right.trans
            ((mem_backward_link Q c dir (Q.link j).end_mem_support).choose_spec.right).symm)
  alternates := Q.alternates
  forward_infix j c
    dir := by
    have ⟨i, f⟩ := Q.forward_infix j c dir
    refine ⟨i.index, ?_⟩
    rw [support_map_forgetTag (Q.link j)]
    exact splitAtHoles_forward_fragment f
  reverse_infix j c
    dir := by
    have ⟨i, f⟩ := Q.reverse_infix j c dir
    have p := infix_map_fst f
    rw [support_sheet R i, List.map_map] at p
    change _ <:+: List.map id _ at p
    rw [List.map_id] at p
    exact ⟨i, support_reverse_map_forgetTag _ ▸ p⟩
  first c dir
    mem := by
    have ⟨i, h⟩ := mem
    exact
      Q.first c dir
        (mem_sheet_of_false mem
          (tag_eq_false_of_outside Q c (Q.link 0).start_mem_support (g i _ h)))
  last j sz dir
    mem := by
    have ⟨i, h⟩ := mem
    exact
      Q.last j sz dir
        (mem_sheet_of_false mem
          (tag_eq_false_of_outside Q (by grind (splits := 4)) (Q.link j).end_mem_support
            (g i _ h)))
  overlap i j hi hj ne dir x hx
    hy := by
    rw [support_map_forgetTag (Q.link i), List.mem_map] at hx
    rw [support_map_forgetTag (Q.link j), List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hx
    have ⟨b, hb, eq⟩ := hy
    -- Forgetting the tags identifies the first coordinates of the two lifts.
    change b.fst = a.fst at eq
    by_cases m : a = b
    · subst b
      rcases Q.overlap i j hi hj ne dir a ha hb with h | h
      · grind
      · grind
    -- Distinct lifts can meet only at a cut vertex, hence at forward endpoints.
    have d := by_contra (fun l => m (eq_of_fst_eq_outside Q hi hj ha hb l eq.symm))
    have n : a.snd ≠ b.snd := fun h => m (Prod.ext eq.symm h)
    cases f : Q.backward i with
    | true =>
      have ⟨h, mem, _⟩ := mem_backward_link Q hi f ha
      exact (g h _ mem d).elim
    | false =>
      have ⟨s, fs⟩ := Q.forward_infix i hi f
      have ⟨t, ft⟩ := Q.forward_infix j hj (dir ▸ f)
      have p := endpoints_of_tagged_infix fs ha d
      have q := endpoints_of_tagged_infix ft hb (eq ▸ d)
      cases ta : a.snd <;> cases tb : b.snd
      · grind
      · grind
      · grind
      · grind
  cross f s hf hs fw rev x hx
    hy := by
    rw [support_map_forgetTag (Q.link f), List.mem_map] at hx
    rw [support_map_forgetTag (Q.link s), List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hx
    have ⟨b, hb, eq⟩ := hy
    -- The reverse link avoids the cut, so equality after projection lifts uniquely.
    change b.fst = a.fst at eq
    have ⟨i, mem, _⟩ := mem_backward_link Q hs rev hb
    have l := g i _ mem
    have m := eq_of_fst_eq_outside Q hs hf hb ha l eq
    subst b
    rcases Q.cross f s hf hs fw rev a ha hb with h | h | h | h | ⟨lt, p, q, v, w⟩
    · grind
    · grind
    · grind
    · grind
    · exact
        Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                ⟨lt, fun e =>
                  p (eq_of_fst_eq_outside Q hf hf ha (Q.link f).start_mem_support l e),
                  fun e =>
                  q (eq_of_fst_eq_outside Q hf hf ha (Q.link f).end_mem_support l e),
                  fun e =>
                  v (eq_of_fst_eq_outside Q hf hs ha (Q.link s).start_mem_support l e),
                  fun e =>
                  w (eq_of_fst_eq_outside Q hf hs ha (Q.link s).end_mem_support l e)⟩)))
end Warp

namespace Warp
variable {W R : Warp G} {X : Set V}

private lemma pair_infix_of_map {U : Type z} (f : U → V) {l : List U} {x y}
    (h : [x, y] <:+: l.map f) : ∃ a b, [a, b] <:+: l ∧ f a = x ∧ f b = y := by
  have ⟨k, len, atK⟩ := List.infix_iff_getElem?.mp h
  have c : k + 1 < l.length := by
    simp at len
    omega
  refine ⟨l[k], _, AlternatingPath.pair_getElem_isInfix c, ?_, ?_⟩
  · simpa [List.getElem?_eq_getElem (by omega : k < l.length)] using atK 0 (by simp)
  · simpa [Nat.add_comm 1 k, List.getElem?_eq_getElem c] using atK 1 (by simp)

private lemma vertexAt_sheet_iff (R : Warp G) (i : R.Index) (k : ℕ) (z : V × Bool) :
    R.sheet.vertexAt i k z ↔ R.vertexAt i k z.fst ∧ z.snd = false := by
  change
    (SimpleGraph.Walk.support (R.sheet.walk i))[k]? = some z ↔
      (SimpleGraph.Walk.support (R.walk i))[k]? = some z.fst ∧ _
  rw [support_sheet R i, List.getElem?_map]
  cases z
  cases (SimpleGraph.Walk.support (R.walk i))[k]? <;> simp [eq_comm (a := false)]
variable (Q : AlternatingPath (W.splitAtHoles X) R.sheet)
  (avoid : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (R.walk i), x ∉ X)

private lemma lift_projected_edge {x y} (f : (project Q avoid).forwardEdge x y) :
    ∃ a b,
      Q.forwardEdge a b ∧
        a.fst = x ∧ b.fst = y ∧ (a.fst ∉ X → a.snd = false) ∧ (b.fst ∉ X → b.snd = false) := by
  have ⟨j, live, dir, edge⟩ := f
  rw [show (SimpleGraph.Walk.support ((project Q avoid).link j)) = _ from
      support_map_forgetTag _] at edge
  have ⟨a, b, inf, ea, eb⟩ := pair_infix_of_map Prod.fst edge
  exact
    ⟨a, b, ⟨j, live, dir, inf⟩, ea, eb,
      tag_eq_false_of_outside Q live (inf.subset (by simp)),
      tag_eq_false_of_outside Q live (inf.subset (by simp))⟩

private lemma project_reversedAt_iff (i : R.Index) (k : ℕ) :
    (project Q avoid).reversedAt i k ↔ Q.reversedAt i k := by
  constructor
  · rintro ⟨x, y, ox, oy, j, live, dir, edge⟩
    rw [show (SimpleGraph.Walk.support ((project Q avoid).link j).reverse) = _ from
        support_reverse_map_forgetTag _] at edge
    obtain ⟨a, b, h, ax, by'⟩ := pair_infix_of_map Prod.fst edge
    exact
      ⟨a, b,
        (vertexAt_sheet_iff R i k a).mpr
          ⟨ax ▸ ox,
            (mem_backward_link Q live dir (z := a)
                  (by simpa using h.subset (by simp))).choose_spec.right⟩,
        (vertexAt_sheet_iff R i (k + 1) b).mpr
          ⟨by' ▸ oy,
            (mem_backward_link Q live dir (z := b)
                  (by simpa using h.subset (by simp))).choose_spec.right⟩,
        j, live, dir, h⟩
  · rintro ⟨a, b, oa, ob, j, live, dir, edge⟩
    refine
      ⟨a.fst, b.fst, ((vertexAt_sheet_iff R i k a).mp oa).left,
        ((vertexAt_sheet_iff R i (k + 1) b).mp ob).left, j, live, dir, ?_⟩
    rw [show (SimpleGraph.Walk.support ((project Q avoid).link j).reverse) = _ from
        support_reverse_map_forgetTag _]
    exact infix_map_fst edge

/-- Transfer bounds on deleted intervals and incidence conditions under projection. -/
private def projectSafe (c : Q.SafeIntervals) : (project Q avoid).SafeIntervals
    where
  lo := c.lo
  hi := c.hi
  ordered := c.ordered
  interval i k := (project_reversedAt_iff Q avoid i k).trans (c.interval i k)
  target_reversed := by
    intro i k x y f p
    have ⟨a, b, edge, _, hb, _, plain⟩ := lift_projected_edge Q _ f
    have ⟨n, eq, rm⟩ :=
      c.target_reversed edge
        ((vertexAt_sheet_iff R i k b).mpr
          ⟨hb ▸ p, plain (hb ▸ avoid i y (List.mem_of_getElem? p))⟩)
    exact ⟨n, eq, (project_reversedAt_iff Q avoid i n).mpr rm⟩
  source_reversed := by
    intro i k x y f p
    have ⟨a, b, edge, ha, _, plain, _⟩ := lift_projected_edge Q _ f
    exact
      (project_reversedAt_iff Q avoid i k).mpr
        (c.source_reversed edge
          ((vertexAt_sheet_iff R i k a).mpr
            ⟨ha ▸ p, plain (ha ▸ avoid i x (List.mem_of_getElem? p))⟩))
end Warp

namespace Warp
variable {W Y R : Warp G} {X : Set V}
variable (Q : AlternatingPath (W.splitAtHoles X) R.sheet)
  (avoid : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (R.walk i), x ∉ X)

include avoid in
private lemma endpoint_of_mem_deleted {j} (b : Q.liveAt j) {z}
    (mem : z ∈ SimpleGraph.Walk.support (Q.link j)) (g : z.fst ∈ X) :
    z = Q.junction 0 ∨ ∃ k, Q.size = some k ∧ z = Q.junction k := by
  have a (s) (m : Q.liveAt s) (c : Q.backward s = true)
    (n : z ∈ SimpleGraph.Walk.support (Q.link s)) : False := by
    have ⟨i, p, _⟩ := mem_backward_link Q m c n
    exact avoid i _ p g
  cases dir : Q.backward j with
  | true => exact (a j b dir mem).elim
  | false =>
    have ⟨t, f⟩ := Q.forward_infix j b dir
    have ⟨start, finish⟩ := endpoints_of_tagged_infix f mem g
    cases tag : z.snd with
    | true =>
      have eq := start tag
      cases j with
      | zero => exact Or.inl eq
      | succ j =>
        have alt := Q.alternates j b
        exact
          (a j (fun k l => Nat.lt_of_succ_lt (b k l))
              (by cases h : Q.backward j <;> simp_all)
              (eq ▸ (Q.link j).end_mem_support)).elim
    | false =>
      have eq := finish tag
      by_cases l : Q.size = some (j + 1)
      · exact Or.inr ⟨j + 1, l, eq⟩
      have d (k) (h : Q.size = some k) : j + 1 < k := by grind (splits := 4)
      have alt := Q.alternates j d
      exact
        (a _ d (by cases h : Q.backward (j + 1) <;> simp_all)
            (eq ▸ (Q.link (j + 1)).start_mem_support)).elim

private lemma notMem_of_mem_support_away (Y : Warp G) (X : Set V) :
    ∀ i, ∀ x ∈ SimpleGraph.Walk.support ((Y.away X).walk i), x ∉ X := fun i => i.property
variable (P : AlternatingPath (W.splitAtHoles X) (Y.away X).sheet)

private lemma exists_projected_choices {S : Set (V × Bool)}
    (c : AlternatingPath.hasDistinctEnds (W.splitAtHoles X) (Y.away X).sheet S) :
    ∃ q : S → AlternatingPath W (Y.away X),
      (∀ a,
          Nonempty (q a).SafeIntervals ∧
            (q a).junction 0 = a.val.fst ∧
              ∀ n,
                (q a).size = some n →
                  (q a).junction n ∈
                    (Prod.fst '' Set.range (W.splitAtHoles X).finish) \
                      (Y.away X).vertices) ∧
        (∀ a b n m,
            (q a).size = some n →
              (q b).size = some m → (q a).junction n = (q b).junction m → a = b) ∧
          (∀ a j,
              (∀ k, (q a).size = some k → j < k) →
                ∀ x ∈ SimpleGraph.Walk.support ((q a).link j),
                  x ∈ X →
                    x = (q a).junction 0 ∨
                      ∃ k, (q a).size = some k ∧ x = (q a).junction k) ∧
            ∀ a, (q a).size = some 0 → a.val ∈ Set.range (W.splitAtHoles X).finish := by
  have ⟨p, h, inj⟩ := c
  -- Project the chosen traces while retaining safety and distinct terminal vertices.
  refine ⟨fun a => project (p a) (notMem_of_mem_support_away Y X), ?_, ?_, ?_, ?_⟩
  · intro a
    have ⟨⟨safe⟩, start, finish⟩ := h a
    refine ⟨⟨projectSafe _ _ safe⟩, congrArg Prod.fst start, ?_⟩
    intro n e
    have ⟨atEnd, off⟩ := finish n e
    have ⟨t, eq⟩ := atEnd
    exact
      ⟨⟨_, ⟨t, eq⟩, rfl⟩, fun mem =>
        off (mem_sheet_of_false mem (by rw [← eq, splitAtHoles_finish t]))⟩
  · intro a b n m sn sm eq
    exact
      inj a b n m sn sm
        (injOn_fst_splitAtHoles_finishes ((h a).right.right n sn).left
          ((h b).right.right m sm).left eq)
  · intro a j live x mem hit
    -- Lift a projected visit to a tagged vertex to test whether it is an endpoint.
    change x ∈ SimpleGraph.Walk.support (((p a).link j).map (forgetTag G)) at mem
    rw [support_map_forgetTag] at mem
    obtain ⟨z, h, rfl⟩ := List.mem_map.mp mem
    rcases endpoint_of_mem_deleted _ (notMem_of_mem_support_away Y X) live h hit with eq |
      ⟨k, sz, eq⟩
    · exact Or.inl (congrArg Prod.fst eq)
    · exact Or.inr ⟨k, sz, congrArg Prod.fst eq⟩
  · intro a sz
    exact (h a).right.left ▸ ((h a).right.right 0 sz).left

/-- These tagged hole starts are absent from the surviving lifted source set. -/
abbrev holeSources (W Y : Warp G) (X : Set V) : Set (V × Bool) :=
  Set.range (W.splitAtHoles X).start \ Set.range (Y.away X).sheet.start

/-- Each free hole start has a safe trace with only its ends allowed in the cut set. -/
structure HoleRouting (W Y : Warp G) (X : Set V) where
  /-- Assign an alternating trace to each free hole start. -/
  trace : W.holeSources Y X → AlternatingPath W (Y.away X)
  live : ∀ a : W.holeSources Y X, a.val.fst ∈ X → (trace a).size ≠ some 0
  off : ∀ a : W.holeSources Y X, a.val.fst ∉ (Y.away X).vertices
  safe : ∀ a, Nonempty (trace a).SafeIntervals
  start : ∀ a, (trace a).junction 0 = a.val.fst
  finish :
    ∀ a n,
      (trace a).size = some n →
        (trace a).junction n ∈
          (Prod.fst '' Set.range (W.splitAtHoles X).finish) \ (Y.away X).vertices
  distinct :
    ∀ a b n m,
      (trace a).size = some n →
        (trace b).size = some m → (trace a).junction n = (trace b).junction m → a = b
  boundary :
    ∀ a j,
      (∀ k, (trace a).size = some k → j < k) →
        ∀ x ∈ SimpleGraph.Walk.support ((trace a).link j),
          x ∈ X →
            x = (trace a).junction 0 ∨
              ∃ k, (trace a).size = some k ∧ x = (trace a).junction k

open scoped Classical in
lemma nonempty_holeRouting {T : Set V} (src : Set.range Y.start ⊆ A)
    (cover : A \ X ⊆ Set.range W.start) (starts : Set.range W.start ⊆ X ∪ A)
    (ends : Set.range W.finish ⊆ X ∪ T)
    (first : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (Y.walk i), x ∈ A → x = Y.start i)
    (last : ∀ i, ∀ x ∈ SimpleGraph.Walk.support (Y.walk i), x ∈ T → x = Y.finish i) :
    Nonempty (HoleRouting W Y X) := by
  have ⟨s, d, t⟩ := splitAtHoles_compatible src cover starts ends first last
  have ⟨q, h, inj, b, zero⟩ :=
    exists_projected_choices (AlternatingPath.distinct_ends_of_compatible s d t)
  refine ⟨⟨q, ?_, ?_, fun a => (h a).left, fun a => (h a).right.left, fun a =>
    (h a).right.right, inj, b⟩⟩
  · intro a hit sz
    have ⟨r, eq⟩ := a.property.left
    have ⟨t, fin⟩ := zero a sz
    have both := eq.trans fin.symm
    rw [splitAtHoles_finish (W := W) (X := X) t] at both
    have tag := congrArg Prod.snd both
    -- A finish has tag false, whereas a start in the cut set has tag true.
    change decide (_ ∈ X ∧ _ = _) = false at tag
    have ins : (W.walk r.index).getVert r.lo ∈ X :=
      show ((W.splitAtHoles X).start r).fst ∈ X from eq ▸ hit
    simp [ins] at tag
  · intro a mem
    have ⟨i, v⟩ := mem
    exact
      Set.disjoint_left.mp d a.property
        (mem_sheet_of_false ⟨i, v⟩ (splitAtHoles_start_outside a.property.left
          (i.property _ v)).right)

/-- A path edge is retained precisely when both endpoints lie in the cut set. -/
@[expose] def kept (W : Warp G) (X : Set V) (x y : V) :=
  W.edge x y ∧ x ∈ X ∧ y ∈ X

lemma not_kept_of_split_start {z : V × Bool} (src : z ∈ Set.range (W.splitAtHoles X).start)
    {v} (e : W.kept X z.fst v) : False := by
  obtain ⟨r, rfl⟩ := src
  -- The first coordinate of a split start is the vertex at the lower cut.
  change W.kept X ((W.walk r.index).getVert r.lo) v at e
  have ⟨j, l, h, out⟩ := r.outside
  have lt : r.lo < r.hi := by
    by_contra! le
    exact out ((show r.lo = j by omega) ▸ e.right.left)
  exact
    (r.notMem_or_notMem_of_between le_rfl lt).resolve_left (fun n => n e.right.left)
      (edge_right_unique (edge_iff_getVert.mpr ⟨r.index, r.lo, lt.trans_le r.bound, rfl, rfl⟩)
          e.left ▸
        e.right.right)

private lemma not_kept_of_split_finish {z : V × Bool}
    (fin : z ∈ Set.range (W.splitAtHoles X).finish) {u} (e : W.kept X u z.fst) : False := by
  obtain ⟨r, rfl⟩ := fin
  rw [splitAtHoles_finish (W := W) (X := X) r] at e
  have ⟨j, l, h, out⟩ := r.outside
  have lt : r.lo < r.hi := by
    by_contra! le
    exact out ((show r.hi = j by omega) ▸ e.right.right)
  have succ : r.hi - 1 + 1 = r.hi := by omega
  have bad := r.notMem_or_notMem_of_between (k := r.hi - 1) (by omega) (by omega)
  rw [succ] at bad
  exact
    bad.elim
      (fun n =>
        n
          (edge_left_unique
              (edge_iff_getVert.mpr
                ⟨r.index, _, by
                  have := r.bound
                  omega, rfl, congrArg _ succ⟩)
              e.left ▸
            e.right.left))
      (fun n => n e.right.right)

namespace HoleRouting
variable (H : HoleRouting W Y X)

/-- A finite routing trace connects the first vertex to the second. -/
@[expose] def connector (x y : V) :=
  ∃ a n, (H.trace a).size = some n ∧ a.val.fst = x ∧ (H.trace a).junction n = y

/-- A finite trace connects the vertices but switching leaves no route between them. -/
@[expose] def strong (x y : V) :=
  ∃ a n,
    (H.trace a).size = some n ∧
      a.val.fst = x ∧
        (H.trace a).junction n = y ∧ ¬Relation.ReflTransGen (H.trace a).splicedEdge x y

/-- This relation combines retained path edges and finite trace connections. -/
@[expose] def edge (x y : V) :=
  W.kept X x y ∨ H.connector x y

private lemma next {u v w} (e : H.edge u v) (f : H.edge u w) : v = w := by
  rcases e with e | ⟨a, n, s, rfl, rfl⟩
  · rcases f with f | ⟨a, n, s, rfl, rfl⟩
    · exact edge_right_unique e.left f.left
    · grind [not_kept_of_split_start]
  rcases f with f | ⟨b, m, t, same, rfl⟩
  · grind [not_kept_of_split_start]
  obtain rfl : b = a := Subtype.ext (injOn_fst_splitAtHoles_starts
    b.property.left a.property.left same)
  exact congrArg _ (Option.some.inj (s.symm.trans t))

private lemma prev {u v w} (e : H.edge v u) (f : H.edge w u) : v = w := by
  have clash {a n x} (s : (H.trace a).size = some n)
    (k : W.kept X x ((H.trace a).junction n)) : False := by
    have ⟨z, t, eq⟩ := (H.finish a n s).left
    exact not_kept_of_split_finish t (eq ▸ k)
  rcases e with e | ⟨a, n, s, rfl, rfl⟩
  · rcases f with f | ⟨a, n, s, rfl, rfl⟩
    · exact edge_left_unique e.left f.left
    · exact (clash s e).elim
  rcases f with f | ⟨b, m, t, rfl, eq⟩
  · exact (clash s f).elim
  exact congrArg (fun i : W.holeSources Y X => i.val.fst) (H.distinct a b n m s t eq.symm)

private lemma frequently_strong_of_ray (r : ℕ ↪ V) (path : ∀ n, H.edge (r n) (r (n + 1))) :
    ∀ n, ∃ k ≥ n, H.strong (r k) (r (k + 1)) := by
  apply exists_ge_of_sharePath W r
  intro n weak
  rcases path n with keep | ⟨a, m, s, start, fin⟩
  · exact W.sharePath_of_edge keep.left
  have ⟨i, eq⟩ := a.property.left
  exact
    ((Classical.choice (H.safe a)).steps_and_sharePath_of_spliced_steps (start ▸ H.off a)
        (fin ▸ (H.finish a m s).right)
        (start ▸
          ⟨i.index, congrArg Prod.fst eq ▸ (W.walk i.index).getVert_mem_support i.lo⟩)
        (Classical.byContradiction fun no => weak ⟨a, m, s, start, fin, no⟩)).right
end HoleRouting

private lemma start_at_exit {x y} (hit : x ∈ X) (out : y ∉ X) (e : W.edge x y) :
    ∃ a : W.holeSources Y X, a.val.fst = x := by
  have ⟨b, c, f⟩ := exists_splitAtHoles_edge_iff.mpr (And.intro e (Or.inr out))
  have ⟨i, p⟩ := f
  have h := splitAtHoles_boundary i (p.subset (show (x, b) ∈ [(x, b), (y, c)] by simp)) hit
  refine
    ⟨⟨(x, b),
        ⟨i,
          (h.left
              (by
                cases b with
                | true => rfl
                | false =>
                  exact
                    ((mem_range_finish_iff.mp ⟨i, (h.right rfl).symm⟩).right ⟨_, f⟩).elim)).symm⟩,
        ?_⟩,
      rfl⟩
  rintro ⟨j, eq⟩
  have e : Y.start j.val = x := congrArg Prod.fst eq
  exact j.property _ (Y.walk j.val).start_mem_support (e ▸ hit)

private lemma finish_at_entry {z : V × Bool} (fin : z ∈ Set.range (W.splitAtHoles X).finish)
    (hit : z.fst ∈ X) : ∃ v ∉ X, W.edge v z.fst := by
  obtain ⟨i, rfl⟩ := fin
  rw [splitAtHoles_finish (W := W) (X := X) i] at hit ⊢
  have ⟨j, l, h, out⟩ := i.outside
  have lt : i.lo < i.hi := by
    by_contra! le
    exact out ((show i.hi = j by omega) ▸ hit)
  have eq : i.hi - 1 + 1 = i.hi := by omega
  have bound := i.bound
  have clear := i.notMem_or_notMem_of_between (k := i.hi - 1) (by omega) (by omega)
  rw [eq] at clear
  exact
    ⟨_, clear.resolve_right (fun n => n hit),
      edge_iff_getVert.mpr ⟨i.index, _, by omega, rfl, congrArg _ eq⟩⟩

namespace HoleRouting
variable (H : HoleRouting W Y X)

/-- The roots are the original path starts in the cut set. -/
@[expose] def roots :=
  X ∩ Set.range W.start

/-- These vertices are reachable from roots along retained edges and connections. -/
@[expose] def reached : Set V :=
  {x | ∃ s ∈ (roots (W := W) (X := X)), Relation.ReflTransGen H.edge s x}

/-- Restrict the routing diagram to reachable vertices and mark retained edges. -/
@[expose] def diagram : Diagram V :=
  ⟨H.reached, fun x => {y | x ∈ H.reached ∧ H.edge x y}, fun x => {y | W.kept X x y}⟩

lemma reaches {x y} (a : x ∈ H.reached) (e : H.edge x y) : y ∈ H.reached := by
  have ⟨s, m, p⟩ := a
  exact ⟨s, m, p.tail e⟩

private lemma not_edge_to_root
    {x} (m : x ∈ roots (W := W) (X := X)) {u} (e : H.edge u x) : False := by
  have no := (mem_range_start_iff.mp m.right).right
  rcases e with k | ⟨a, n, sz, _, fin⟩
  · exact no ⟨_, k.left⟩
  have ⟨z, h, eq⟩ := (H.finish a n sz).left
  have en := eq.trans fin
  have ⟨v, _, p⟩ := finish_at_entry h (en ▸ m.left)
  exact no ⟨v, en ▸ p⟩

lemma diagram_isWarp : H.diagram.IsWarp := by
  refine
    ⟨fun e => ⟨e.left, H.reaches e.left e.right⟩, fun e f => H.next e.right f.right, fun e f =>
      H.prev e.right f.right, ?_⟩
  constructor
  intro x
  by_cases h : x ∈ H.reached
  · obtain ⟨s, m, p⟩ := h
    induction p with
    | refl => exact .intro _ (fun _ e => (H.not_edge_to_root m e.right).elim)
    | tail _ e ih => exact .intro _ (fun _ f => H.prev e f.right ▸ ih)
  · exact .intro _ (fun _ e => (h (H.reaches e.left e.right)).elim)

lemma diagram_sources : H.diagram.sources = roots (W := W) (X := X) := by
  ext x
  constructor
  · intro h
    have ⟨s, m, p⟩ := h.left
    rcases p.cases_tail with rfl | ⟨u, q, e⟩
    · exact m
    · exact (h.right u ⟨⟨s, m, q⟩, e⟩).elim
  · exact fun m => ⟨⟨x, m, .refl⟩, fun _ e => H.not_edge_to_root m e.right⟩

lemma mem_diagram_vertices {x} (h : x ∈ H.diagram.vertices) :
    x ∈ W.vertices ∩ X ∨ x ∈ Set.range W.finish := by
  have ⟨s, root, p⟩ := h
  rcases p.cases_tail with rfl | ⟨u, _, e⟩
  · exact Or.inl ⟨(mem_range_start_iff.mp root.right).left, root.left⟩
  · rcases e with k | ⟨a, n, sz, _, eq⟩
    · exact Or.inl ⟨(W.toDiagram_isWarp.incident k.left).right, k.right.right⟩
    have ⟨z, h, fin⟩ := (H.finish a n sz).left
    have ex := fin.trans eq
    by_cases hit : z.fst ∈ X
    · have ⟨_, _, e⟩ := finish_at_entry h hit
      exact Or.inl ⟨ex ▸ (W.toDiagram_isWarp.incident e).right, ex ▸ hit⟩
    · exact Or.inr (ex ▸ splitAtHoles_finish_outside h hit)

lemma mem_diagram_terminals {x} (m : x ∈ H.diagram.terminals) :
    x ∈ Set.range W.finish ∨ ∃ a : W.holeSources Y X, a.val.fst = x ∧ (H.trace a).size = none := by
  rcases H.mem_diagram_vertices m.left with inside | done
  · by_cases t : x ∈ Set.range W.finish
    · exact Or.inl t
    have ⟨y, e⟩ : ∃ y, W.edge x y :=
      Classical.byContradiction (fun no => t (mem_range_finish_iff.mpr ⟨inside.left, no⟩))
    have ⟨a, eq⟩ :=
      start_at_exit (Y := Y) inside.right (fun hit => m.right y ⟨m.left,
        Or.inl ⟨e, inside.right, hit⟩⟩) e
    refine Or.inr ⟨a, eq, ?_⟩
    cases h : (H.trace a).size with
    | none => rfl
    | some n => exact (m.right _ ⟨m.left, Or.inr ⟨a, n, h, eq, rfl⟩⟩).elim
  · exact Or.inl done

lemma diagram_rays (r : ℕ ↪ V) (path : ∀ n, H.diagram.edge (r n) (r (n + 1))) :
    ∀ n, ∃ k ≥ n, H.strong (r k) (r (k + 1)) ∧ ¬H.diagram.real (r k) (r (k + 1)) := by
  intro n
  have ⟨k, le, h⟩ := H.frequently_strong_of_ray r (fun j => (path j).right) n
  refine ⟨k, le, h, ?_⟩
  have ⟨a, _, _, eq, _⟩ := h
  intro mark
  exact not_kept_of_split_start a.property.left (eq ▸ mark)
end HoleRouting
end Warp
end Web.CardinalInduction
end PaperLib.Menger
end

end
