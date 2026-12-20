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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.AlternatingPaths
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-!
# Switching between families of paths

A routing state records which paths are in use. Successive switches free a
terminal or move the current position. For a finite set of sources this yields
a routing with a controlled boundary.

## Main definitions

* `RoutingState`
* `SingleSourceState`

## Main results

* `RoutingState.exists_routing_of_finset`
* `RoutingState.boundary_of_used_edges`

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

section
open Set Relation

namespace AlternatingPath

lemma pair_getElem_isInfix {s : List V} {k : ℕ} (a : k + 1 < s.length) :
    List.IsInfix [s[k], s[k + 1]] s := by
  refine
    List.infix_iff_getElem?.mpr
      ⟨k, by
        simp
        omega, ?_⟩
  rintro (_ | _ | j) hj
  · simp
  · simp [Nat.add_comm]
  · simp at hj
end AlternatingPath

namespace Diagram

private lemma Extension.of_insert_of_mem_componentsMeeting {D E : Diagram V} {real A B z}
    (h : Extension real A (insert z B) D E)
    (a : z ∈ (E.realPart real).componentsMeeting B) : Extension real A B D E := by
  refine ⟨h.vertices_subset, h.realPart_le, ?_, h.preserves⟩
  intro x c
  rcases h.keep x c with t | e | ⟨mem, b, hb, p⟩
  · exact Or.inl t
  · exact Or.inr (Or.inl e)
  · rcases hb with rfl | hb
    · have ⟨_, w, d, q⟩ := a
      exact Or.inr (Or.inr ⟨mem, w, d, EqvGen.trans _ _ _ p q⟩)
    · exact Or.inr (Or.inr ⟨mem, b, hb, p⟩)

lemma Extension.trans_of_insert {D E F : Diagram V} {real A B z}
    (h : Extension real A (insert z B) D E) (k : Extension real A B E F) (w : E.IsWarp)
    (a : z ∈ (F.realPart real).componentsMeeting B) : Extension real A B D F := by
  apply Extension.of_insert_of_mem_componentsMeeting (z := z) _ a
  apply h.trans _ w
  refine ⟨k.vertices_subset, k.realPart_le, ?_, k.preserves⟩
  intro x c
  exact (k.keep x c).imp_right (Or.imp_right (fun ⟨m, b, hb, p⟩ => ⟨m, b, Or.inr hb, p⟩))

private lemma Extension.terminal_or_mem_componentsMeeting {D E : Diagram V} {real A B}
    (h : Extension real A B D E) (w : E.IsWarp) {x} (a : x ∈ (D.realPart real).terminals) :
    x ∈ (E.realPart real).terminals ∨ x ∈ (E.realPart real).componentsMeeting B := by
  rcases h.keep x a.left with t | ⟨y, d, e, tag⟩ | done
  · exact Or.inl ⟨h.vertices_subset a.left, fun z f => t.right.right z f.left⟩
  · exact
      Or.inl
        ⟨h.vertices_subset a.left, fun z f =>
          a.right y ⟨d, tag.mpr (w.next f.left e ▸ f.right.left), w.next f.left e ▸ f.right.right⟩⟩
  · exact Or.inr done
open Cardinal Order Ordinal in
lemma exists_schedule_for_limitDiagram {I : Type z} [LinearOrder I] [WellFoundedLT I]
    [Nonempty V] (a : ord #I = typeLT I) (e : Cardinal.aleph0 ≤ #I) (f : VertexRelation V)
    (A B : Set V) :
    ∃ g : (j : I) → (Iio j → { S : Set V // #S ≤ #I }) → V,
      ∀ (F : I → Diagram V) (_w : ∀ i, (F i).IsWarp)
        (c : ∀ i, #((F i).realPart f).terminals ≤ #I),
        (∀ i j, i ≤ j → Extension f A B (F i) (F j)) →
          (∀ i b, b ∈ B → ∀ y, ¬(F i).edge b y) →
            (∀ j,
                let x := g j (fun k => ⟨_, c k.val⟩);
                x ∈ ((F j).realPart f).terminals →
                  x ∉ B → ∃ l, x ∈ ((F l).realPart f).componentsMeeting B) →
              (limitDiagram F).terminals ⊆ B ∧
                limitDiagram F = (limitDiagram F).realPart f := by
  have ⟨g, h⟩ := exists_schedule_of_bounded_sets (V := V) a e
  refine ⟨g, ?_⟩
  intro F w c chain sink step
  apply
    terminals_subset_and_eq_realPart_limitDiagram F w
      (fun i j le => (chain i j le).realPart_le) sink
  intro i x n m
  let d (k : I) : { S : Set V // #S ≤ #I } := ⟨_, c k⟩
  have ⟨j, lt, eq⟩ := h d i x n
  rcases (chain i j lt.le).terminal_or_mem_componentsMeeting (w j) n with Aa | done
  · grind
  · exact ⟨j, done⟩

private lemma exists_walk_of_eqvGen {D : Diagram V} (c : ∀ {x y}, D.edge x y → G.Adj x y) {a b}
    (p : EqvGen D.edge a b) :
    ∃ q : SimpleGraph.Walk G a b, ∀ z ∈ SimpleGraph.Walk.support q, EqvGen D.edge a z := by
  induction p with
  | refl =>
    exact
      ⟨.nil, by
        intro z d
        obtain rfl := List.mem_singleton.mp d
        exact .refl _⟩
  | rel x y e =>
    refine ⟨(c e).toWalk, ?_⟩
    intro z d
    -- A single edge contributes just its two endpoints to the support.
    change z ∈ [x, y] at d
    rcases List.mem_cons.mp d with he | he
    · exact he ▸ .refl _
    · exact List.mem_singleton.mp he ▸ .rel _ _ e
  | symm x y p ih =>
    have ⟨q, h⟩ := ih
    exact ⟨q.reverse, fun z d => .trans _ _ _ (.symm _ _ p) (h z (by simpa using d))⟩
  | trans x y z p _ ih ij =>
    have ⟨q, h⟩ := ih
    have ⟨r, k⟩ := ij
    exact
      ⟨_, fun t ht =>
        ((Walk.mem_support_append_iff ..).mp ht).elim (h t)
          (fun m => .trans _ _ _ p (k t m))⟩

lemma source_eq_of_eqvGen {D : Diagram V} (w : D.IsWarp) {x y} (g : x ∈ D.sources)
    (d : y ∈ D.sources) (p : EqvGen D.edge x y) : x = y := by
  let R : Diagram V := ⟨D.vertices, fun a => {b | D.edge b a}, fun a => {b | D.real b a}⟩
  exact
    sink_eq_of_eqvGen (D := R) (fun e f => w.prev e f)
      (EqvGen.eqvGen_le (r' := EqvGen R.edge) (fun a b e => EqvGen.symm _ _ (.rel _ _ e)) _
        _ p)
      g.right d.right
open Cardinal in
open scoped Classical in
lemma IsBlueprint.nonempty_halfLinkage {D Y : Diagram V} {real zcm strong A B T Z popular κ}
    (d : IsBlueprint D Y real zcm strong A B T Z popular G κ)
    (roots : ∀ {x y}, x ∈ Y.sources → y ∈ Y.sources → EqvGen Y.edge x y → x = y)
    (Q : ∀ {x y}, real x y → G.Adj x y) (F : ∀ {x y}, Y.edge x y → G.Adj x y)
    (g : ∀ {x y}, D.edge x y → D.real x y) (H : D.terminals ⊆ B) (S : Set A)
    (E : ∀ a ∈ S, a.val ∈ D.vertices) (J : A ⊆ roofSet G B T)
    (N : IsFree (G.induce (roofSet G B T \ T)ᶜ) (Set.preimage val T) (Set.preimage val B))
    (u : ∃ U : Set V, #U ≤ κ ∧ ∃ K, IsWave G (A ∪ U) B K ∧ T ⊆ roofSet G B K) :
    Nonempty (HalfwayLinkage G A B S κ) := by
  have l {x y} (e : D.edge x y) : real x y := (d.ambient e).left (g e)
  let L := {a : A | a.val ∈ D.sources}
  -- The ray condition rules out an infinite forward chain of real edges.
  have wf : WellFounded (fun x y => D.edge y x) := by
    let : WellFounded D.edge := d.warp.wellFounded
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    constructor
    rintro ⟨p, h⟩
    exact
      d.no_ray_realPart
        (⟨p, fun _ _ eq =>
          (strictMono_nat_of_lt_succ (fun n => WellFounded.rank_lt_of_rel (h n))).injective
            (congrArg (WellFounded.rank D.edge) eq)⟩)
        (fun n => ⟨h n, g (h n), l (h n)⟩)
  have w (x) : x ∈ D.vertices → ∃ b ∈ B, EqvGen D.edge x b := by
    induction x using wf.induction with
    | h x ih =>
      intro hx
      by_cases i : ∃ y, D.edge x y
      · have ⟨y, e⟩ := i
        have ⟨b, hb, p⟩ := ih y e (d.warp.incident e).right
        exact ⟨b, hb, .trans _ _ _ (.rel _ _ e) p⟩
      · exact ⟨x, H ⟨hx, fun y e => i ⟨y, e⟩⟩, .refl _⟩
  have v {a z} (ha : a ∈ D.vertices) (p : EqvGen D.edge a z) : z ∈ D.vertices := by
    suffices prop : a ∈ D.vertices ↔ z ∈ D.vertices from prop.mp ha
    clear ha
    induction p with
    | refl => rfl
    | rel a b e => exact ⟨fun _ => (d.warp.incident e).right, fun _ => (d.warp.incident e).left⟩
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have k (a : A) (h : a ∉ L) := (d.covered _ a.property).resolve_left h
  -- Use the current diagram for its own sources and the untouched components elsewhere.
  have C (a : A) :
    ∃ t,
      ∃ q : SimpleGraph.Walk G a.val t,
        q.IsPath ∧
          (if a ∈ L then t ∈ B ∧ ∀ z ∈ SimpleGraph.Walk.support q, EqvGen D.edge a.val z
          else
            t ∈ T ∧
              (∀ z ∈ SimpleGraph.Walk.support q, EqvGen Y.edge a.val z) ∧
                ∀ z ∈ SimpleGraph.Walk.support q, z ∈ T → z = t) := by
    by_cases h : a ∈ L
    · have ⟨b, hb, p⟩ := w _ h.left
      have ⟨q, j⟩ := exists_walk_of_eqvGen (fun e => Q (l e)) p
      refine ⟨_, _, q.toPath.property, ?_⟩
      rw [ite_eq_left h]
      exact ⟨hb, fun z R => j z (q.support_toPath_subset_support R)⟩
    · have ⟨_, b, hb, p⟩ := (k a h).right.left
      have ⟨q, j⟩ := exists_walk_of_eqvGen F p
      have ⟨t, ht, r, O, only⟩ := exists_first_hit q hb
      refine ⟨_, _, r.toPath.property, ?_⟩
      rw [ite_eq_right h]
      exact
        ⟨ht, fun z R => j z (O (r.support_toPath_subset_support R)), fun z R =>
          only z (r.support_toPath_subset_support R)⟩
  choose t q CH spec using C
  have o (a : A) (ha : a ∈ L) := (ite_eq_left ha).mp (spec a)
  have X (a : A) (ha : a ∉ L) := (ite_eq_right ha).mp (spec a)
  have s (a c : A) (h : a ∈ L) (W : c ∉ L) {z} (m : z ∈ SimpleGraph.Walk.support (q a))
    (n : z ∈ SimpleGraph.Walk.support (q c)) :=
    (k c W).right.right ⟨(k c W).left.left, z, v h.left ((o a h).right z m), (X c W).right.left z n⟩
  apply
    halfLinkage_of_roofed_paths (L := L)
      (fun a ha => ⟨E a ha, fun _ e => d.not_edge_of_mem_sources a.property e⟩)
      ((Cardinal.mk_le_of_injective (f := fun a : L => (⟨_, a.property⟩ : D.sources))
            (fun _ _ eq =>
              Subtype.ext (Subtype.ext (congrArg (fun t : D.sources => t.val) eq)))).trans
        d.small)
      t q CH _ (fun a h => (o a h).left) (fun a h => (X a h).left) _ _ J N u
  -- Within a component use root uniqueness. Across diagrams use the coverage condition.
  · intro a c ne
    apply Set.disjoint_left.mpr
    intro z m n
    by_cases ha : a ∈ L <;> by_cases W : c ∈ L
    · exact
        ne
          (Subtype.ext
            (source_eq_of_eqvGen d.warp ha W
              (.trans _ _ _ ((o a ha).right z m) (.symm _ _ ((o c W).right z n)))))
    · exact s a c ha W m n
    · exact s c a W ha n m
    · exact
        ne
          (Subtype.ext
            (roots (k a ha).left (k c W).left
              (.trans _ _ _ ((X a ha).right.left z m) (.symm _ _ ((X c W).right.left z n)))))
  · intro a h z R
    have only := (X a h).right.right
    refine ⟨?_, only z R⟩
    by_cases eq : z = t a
    · exact eq ▸ subset_roof ((X a h).left)
    · exact fun y hy p =>
        (separates_from_nonterminal_of_path (dir := fun _ _ => True) (q a) (CH a)
              (fun _ _ => trivial) only (fun y hy p _ => J a.property y hy p) z R eq).right
          y hy p (fun _ _ => trivial)
  · intro z R
    have ⟨a, m⟩ := Set.mem_iUnion.mp R
    exact d.roofed (v a.property.left ((o a a.property).right z m))
end Diagram
variable {W Z Y : Warp G}

namespace AlternatingPath

lemma exists_infix_of_consecutive_edges {s : List V} (k : 1 < s.length)
    (f : ∀ x y, List.IsInfix [x, y] s → W.edge x y) :
    ∃ i, List.IsInfix s (SimpleGraph.Walk.support (W.walk i)) := by
  have ⟨i, a, d, _⟩ := W.exists_vertexAt_succ_of_edge (f _ _ (pair_getElem_isInfix k))
  have g (n : ℕ) (l : n < s.length) : W.vertexAt i (a + n) s[n] := by
    induction n with
    | zero => simpa using d
    | succ n
      ih =>
      have ⟨j, b, h, next⟩ :=
        (W.exists_vertexAt_succ_of_edge (f _ _ (pair_getElem_isInfix l)))
      obtain ⟨rfl, e⟩ := W.vertexAt_unique (ih _) h
      simpa only [← e, Nat.add_succ] using next
  have ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp (g (s.length - 1) (by omega))
  exact
    ⟨i,
      List.infix_iff_getElem?.mpr
        ⟨a, by omega, fun n h => by
          simpa only [Warp.vertexAt, Nat.add_comm n a] using g n h⟩⟩

/-- Replace the forward family by one containing all active forward edges. -/
@[expose] def changeForward (Q : AlternatingPath Z Y) (a : ∀ x y, Q.forwardEdge x y → W.edge x y) :
    AlternatingPath W Y :=
  { Q with
    forward_infix := by
      intro n b d
      have c : 0 < (Q.link n).length := by
        by_contra! h
        exact
          Q.ne_next n b
            (SimpleGraph.Walk.exists_length_eq_zero_iff.mp ⟨_, Nat.eq_zero_of_le_zero h⟩)
      apply exists_infix_of_consecutive_edges
      · rw [SimpleGraph.Walk.length_support]
        omega
      · exact fun x y e => a x y ⟨n, b, d, e⟩ }
end AlternatingPath
end

namespace AlternatingPath
open Set Relation
variable {Z Y : Warp G}

/-- Free terminals reached by finite itineraries with safe intervals. -/
@[expose] def reachableTerminals (Z Y : Warp G) (u : V) : Set V :=
  {v |
    v ∈ Set.range Z.finish \ Y.vertices ∧
      ∃ (Q : AlternatingPath Z Y) (n : ℕ),
        Nonempty Q.SafeIntervals ∧ Q.size = some n ∧ Q.junction 0 = u ∧ Q.junction n = v}

/-- An infinite itinerary with safe intervals starts at the specified vertex. -/
@[expose] def hasInfiniteItinerary (Z Y : Warp G) (u : V) :=
  ∃ Q : AlternatingPath Z Y, Nonempty Q.SafeIntervals ∧ Q.size = none ∧ Q.junction 0 = u

/-- Each source admits a safe itinerary, with distinct free ends for finite ones. -/
@[expose] def hasDistinctEnds (Z Y : Warp G) (S : Set V) : Prop :=
  ∃ q : S → AlternatingPath Z Y,
    (∀ u,
        Nonempty (q u).SafeIntervals ∧
          (q u).junction 0 = u.val ∧
            ∀ n, (q u).size = some n → (q u).junction n ∈ Set.range Z.finish \ Y.vertices) ∧
      ∀ u v n m,
        (q u).size = some n →
          (q v).size = some m → (q u).junction n = (q v).junction m → u = v
open scoped Classical in
lemma hasDistinctEnds_of_finset_hall (S : Set V)
    (g : { x // x ∈ S ∧ ¬hasInfiniteItinerary Z Y x } → Set V)
    (p : ∀ u, g u ⊆ reachableTerminals Z Y u.val) (b : ∀ u, (g u).Finite)
    (o :
      ∀ F : Finset { x // x ∈ S ∧ ¬hasInfiniteItinerary Z Y x },
        F.card ≤ (F.biUnion (fun u => (b u).toFinset)).card) :
    hasDistinctEnds Z Y S := by
  let L := { x // x ∈ S ∧ ¬hasInfiniteItinerary Z Y x }
  have ⟨f, r, A⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun u : L => (b u).toFinset)).mp o
  have c (i : L) := p i ((b i).mem_toFinset.mp (A i))
  choose l len safe size sx last using fun i : L => (c i).right
  let q (u : S) :=
    if h : hasInfiniteItinerary Z Y u.val then Classical.choose h else l ⟨u.val, u.property, h⟩
  have a (u : S) {n} (h : (q u).size = some n) :
    ∃ i : L, i.val = u.val ∧ (q u).junction n = f i := by
    by_cases s : hasInfiniteItinerary Z Y u.val
    · grind
    · grind
  refine ⟨q, ?_, ?_⟩
  · intro u
    have d : Nonempty (q u).SafeIntervals ∧ (q u).junction 0 = u.val := by
      by_cases s : hasInfiniteItinerary Z Y u.val
      · grind
      · grind
    refine ⟨d.left, d.right, fun n h => ?_⟩
    have ⟨i, _, e⟩ := a u h
    exact e ▸ (c i).left
  · grind
end AlternatingPath

namespace Warp
open Set Relation
variable {Z Y : Warp G}

lemma edge_left_unique {x y z : V} (e : Z.edge x z) (f : Z.edge y z) : x = y := by
  have ⟨i, n, a, b⟩ := Z.exists_vertexAt_succ_of_edge e
  have ⟨j, m, c, d⟩ := Z.exists_vertexAt_succ_of_edge f
  obtain ⟨rfl, eq⟩ := Z.vertexAt_unique b d
  obtain rfl := Nat.succ.inj eq
  exact Option.some.inj (a.symm.trans c)

lemma notMem_range_start_of_edge {x w : V} (e : Z.edge x w) : w ∉ Set.range Z.start := by
  rintro ⟨j, rfl⟩
  have ⟨i, n, _, b⟩ := Z.exists_vertexAt_succ_of_edge e
  have h : Z.vertexAt j 0 (Z.start j) := by simp [vertexAt]
  exact Nat.succ_ne_zero n (Z.vertexAt_unique b h).right

/-- A current vertex, one held vertex per path and the vertices used so far. -/
structure RoutingState (Z Y : Warp G) (a : Set V) where
  /-- The vertex from which the next step is taken. -/
  current : V
  /-- The position of each held vertex on its path. -/
  positionIndex : Y.Index → ℕ
  /-- The vertex currently held on each path of the second family. -/
  held : Y.Index → V
  position : ∀ i, Y.vertexAt i (positionIndex i) (held i)
  /-- The set of vertices already used by the routing procedure. -/
  used : Set V
  current_mem : current ∈ Z.vertices
  held_subset : Set.range held ⊆ Z.vertices
  fresh : current ∉ used
  current_notMem_held : current ∉ Set.range held
  disjoint : Disjoint (Set.range held) used
  balance :
    insert current (Set.range held ∪ used) =
      a ∪ (Set.range Y.start ∪ {w | ∃ d ∈ used, Z.edge d w})
  continues :
    current ∈ Y.vertices → ∃ i k m y, Y.vertexAt i k current ∧ Y.vertexAt i m y ∧ k < m

/-- A routing state for a single starting vertex. -/
abbrev SingleSourceState (Z Y : Warp G) (u : V) :=
  RoutingState Z Y { u }

/-- The initial state with every held vertex at the start of its path. -/
@[expose] def SingleSourceState.initial {u : V} (s : u ∈ Set.range Z.start) (a : u ∉ Y.vertices)
    (b : Set.range Y.start ⊆ Set.range Z.start) : SingleSourceState Z Y u
    where
  current := u
  positionIndex _ := 0
  held := Y.start
  position i := by simp [vertexAt]
  used := ∅
  current_mem := by
    obtain ⟨j, rfl⟩ := s
    exact ⟨j, (Z.walk j).start_mem_support⟩
  held_subset := by
    intro x h
    obtain ⟨j, rfl⟩ := b h
    exact ⟨j, (Z.walk j).start_mem_support⟩
  fresh := by simp
  current_notMem_held := by
    rintro ⟨i, rfl⟩
    exact a ⟨i, (Y.walk i).start_mem_support⟩
  disjoint := by simp
  balance := by
    ext
    simp
  continues := fun h => (a h).elim

lemma RoutingState.successor_notMem_current_held_used {a : Set V} {w : V}
    (r : RoutingState Z Y a) (s : a ⊆ Set.range Z.start)
    (b : Set.range Y.start ⊆ Set.range Z.start) (e : Z.edge r.current w) :
    w ∉ insert r.current (Set.range r.held ∪ r.used) := by
  rw [r.balance]
  rintro (eq | old | ⟨d, hd, ed⟩)
  · exact notMem_range_start_of_edge e (s eq)
  · exact notMem_range_start_of_edge e (b old)
  · exact r.fresh (edge_left_unique e ed ▸ hd)

private lemma RoutingState.free_terminal_or_exists_edge {c : Set V} (r : RoutingState Z Y c)
    (b : Z.terminalCompatible Y) :
    r.current ∈ Set.range Z.finish \ Y.vertices ∨ ∃ w, Z.edge r.current w := by
  have ⟨i, hi⟩ := r.current_mem
  by_cases a : r.current = Z.finish i
  · left
    refine ⟨⟨i, a.symm⟩, ?_⟩
    intro h
    have ⟨j, k, m, y, e, d, lt⟩ := r.continues h
    exact Z.notMem_range_finish_of_vertexAt_lt b e d lt ⟨i, a.symm⟩
  · right
    have ⟨k, g, eq⟩ := List.mem_iff_getElem.mp hi
    have bound : k < (Z.walk i).length := by
      rw [SimpleGraph.Walk.length_support] at g
      by_contra! ge
      have h : k = (Z.walk i).length := by omega
      exact a (by simpa [h] using eq.symm)
    have f : k + 1 < (SimpleGraph.Walk.support (Z.walk i)).length := by simpa
    refine
      ⟨(SimpleGraph.Walk.support (Z.walk i))[k + 1], i,
        List.infix_iff_getElem?.mpr
          ⟨k, by
            -- The two successive vertices occupy a list of length two.
            change 2 + k ≤ _
            omega, ?_⟩⟩
    intro n l
    have : n < 2 := l
    interval_cases n
    · grind
    · grind

private lemma or_iff_of_shared_disjunct {a b c d e f g h i : Prop} (x : a ∨ b ↔ c ∨ d)
    (y : e ∨ d ∨ f ↔ g ∨ h ∨ i) : (a ∨ b ∨ e ∨ f) ↔ g ∨ h ∨ c ∨ i := by tauto

private lemma RoutingState.exists_state_of_update {l : Set V} {w : V} (r : RoutingState Z Y l)
    (s : l ⊆ Set.range Z.start) (E : Set.range Y.start ⊆ Set.range Z.start)
    (e : Z.edge r.current w) (d : V) (t : Y.Index → ℕ) (h : Y.Index → V)
    (F : ∀ i, Y.vertexAt i (t i) (h i))
    (D : insert d (Set.range h) = insert w (Set.range r.held)) (B : d ∉ Set.range h)
    (v : d ∈ Y.vertices → ∃ i k m y, Y.vertexAt i k d ∧ Y.vertexAt i m y ∧ k < m) :
    ∃ q : RoutingState Z Y l,
      q.current = d ∧ q.positionIndex = t ∧ q.held = h ∧ q.used = insert r.current r.used := by
  have A := r.successor_notMem_current_held_used s E e
  have g (x) := Set.ext_iff.mp D x
  have u (x) (H : x = d ∨ x ∈ Set.range h) : x ∈ Z.vertices := by
    rcases (g x).mp H with rfl | o
    · have ⟨i, sub⟩ := e
      exact ⟨i, sub.subset (by simp)⟩
    · exact r.held_subset o
  have p (x) (H : x = d ∨ x ∈ Set.range h) : x ∉ insert r.current r.used := by
    rcases (g x).mp H with rfl | o
    · grind
    · rintro (rfl | used)
      · exact r.current_notMem_held o
      · exact Set.disjoint_left.mp r.disjoint o used
  have C (x) :
    (∃ z ∈ insert r.current r.used, Z.edge z x) ↔ x = w ∨ ∃ z ∈ r.used, Z.edge z x := by
    constructor
    · rintro ⟨z, rfl | hz, ex⟩
      · have ⟨i, n, a, b⟩ := Z.exists_vertexAt_succ_of_edge ex
        have ⟨j, m, c, I⟩ := Z.exists_vertexAt_succ_of_edge e
        obtain ⟨rfl, rfl⟩ := Z.vertexAt_unique a c
        exact .inl (Option.some.inj (b.symm.trans I))
      · exact .inr ⟨z, hz, ex⟩
    · grind
  refine
    ⟨⟨d, t, h, F, _, u _ (.inl rfl), fun _ H => u _ (.inr H), p _ (.inl rfl), B,
        Set.disjoint_left.mpr (fun _ H => p _ (.inr H)), ?_, v⟩,
      rfl, rfl, rfl, rfl⟩
  ext x
  have o := Set.ext_iff.mp r.balance x
  change
    (x = d ∨ x ∈ Set.range h ∨ x = r.current ∨ x ∈ r.used) ↔
      (x ∈ l ∨ x ∈ Set.range Y.start ∨ ∃ z ∈ insert r.current r.used, Z.edge z x)
  rw [C]
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq] at o
  exact or_iff_of_shared_disjunct (g x) o

open scoped Classical in
private lemma RoutingState.exists_next_state_of_edge {b : Set V} {w : V} (r : RoutingState Z Y b)
    (s : b ⊆ Set.range Z.start) (c : Set.range Y.start ⊆ Set.range Z.start)
    (e : Z.edge r.current w) :
    ∃ q : RoutingState Z Y b,
      q.used = insert r.current r.used ∧
        ((q.current = w ∧
            q.positionIndex = r.positionIndex ∧
              ∀ i k, Y.vertexAt i k w → k < r.positionIndex i) ∨
          ∃ i k,
            Y.vertexAt i k w ∧
              r.positionIndex i < k ∧
                q.current = r.held i ∧
                  q.positionIndex i = k ∧ ∀ j ≠ i, q.positionIndex j = r.positionIndex j) := by
  have a : w ∉ Set.range r.held := fun hx =>
    (r.successor_notMem_current_held_used s c e) (.inr (.inl hx))
  -- The next vertex cannot be a held position on any path.
  have u {i k} (v : Y.vertexAt i k w) : k ≠ r.positionIndex i := by
    rintro rfl
    exact a ⟨i, Option.some.inj ((r.position i).symm.trans v)⟩
  -- On hitting a later position, update its path and release the old held vertex.
  by_cases f : ∃ i k, Y.vertexAt i k w ∧ r.positionIndex i < k
  · have ⟨i, k, v, lt⟩ := f
    let h := Function.update r.held i w
    let t := Function.update r.positionIndex i k
    have z (j) : Y.vertexAt j (t j) (h j) := by
      by_cases eq : j = i
      · subst j
        simpa [t, h] using v
      · simpa [t, h, Function.update_of_ne eq] using r.position j
    have ⟨q, Aa, top, _, used⟩ :=
      r.exists_state_of_update s c e _ t h z
        (by
          ext x
          constructor
          · grind (splits := 3)
          · rintro (rfl | ⟨j, rfl⟩)
            · exact .inr ⟨i, Function.update_self ..⟩
            · by_cases eq : j = i
              · subst j
                exact .inl rfl
              · exact .inr ⟨j, Function.update_of_ne eq ..⟩)
        (by
          rintro ⟨j, he⟩
          have C := (Y.vertexAt_unique (he ▸ z j) (r.position i)).left
          subst j
          exact a ⟨i, he.symm.trans (Function.update_self ..)⟩)
        (fun _ => ⟨i, _, k, w, r.position i, v, lt⟩)
    exact
      ⟨q, used,
        .inr
          ⟨i, k, v, lt, Aa, top ▸ Function.update_self .., fun j hj =>
            top ▸ Function.update_of_ne hj ..⟩⟩
  -- Otherwise every occurrence of the next vertex precedes the held position.
  · have o (i k) (v) := lt_of_le_of_ne (le_of_not_gt (fun lt => f ⟨i, k, v, lt⟩)) (u v)
    have ⟨q, Aa, top, _, used⟩ :=
      r.exists_state_of_update s c e w _ _ r.position rfl a
        (fun (A : w ∈ Y.vertices) => by
          have ⟨i, hi⟩ := A
          have ⟨k, B, eq⟩ := List.mem_iff_getElem.mp hi
          have p := (List.getElem?_eq_getElem B).trans (congrArg some eq)
          exact ⟨i, k, _, _, p, r.position i, o i k p⟩)
    exact ⟨q, used, .inl ⟨Aa, top, o⟩⟩

/-- One forward step that may advance a held position and release its old vertex. -/
@[expose] def RoutingState.Step {a : Set V} (r q : RoutingState Z Y a) : Prop :=
  ∃ w,
    Z.edge r.current w ∧
      q.used = insert r.current r.used ∧
        ((q.current = w ∧
            q.positionIndex = r.positionIndex ∧
              ∀ i k, Y.vertexAt i k w → k < r.positionIndex i) ∨
          ∃ i k,
            Y.vertexAt i k w ∧
              r.positionIndex i < k ∧
                q.current = r.held i ∧
                  q.positionIndex i = k ∧ ∀ j ≠ i, q.positionIndex j = r.positionIndex j)

/-- Each of the first specified transitions is a valid routing step. -/
abbrev RoutingState.Run {a : Set V} (r : ℕ → RoutingState Z Y a) (n : ℕ) :=
  ∀ j < n, (r j).Step (r (j + 1))

lemma RoutingState.used_subset_of_run {b : Set V} {r : ℕ → RoutingState Z Y b} {n}
    (a : Warp.RoutingState.Run r n) {i j} (c : i ≤ j) (d : j ≤ n) :
    (r i).used ⊆ (r j).used := by
  induction c with
  | refl => exact Subset.rfl
  | @step j c ih =>
    have ⟨_, _, eq, _⟩ := a j (by omega)
    exact (ih (by omega)).trans (eq ▸ Set.subset_insert ..)

private lemma RoutingState.current_ne_of_lt {b : Set V} {r : ℕ → RoutingState Z Y b} {n}
    (a : Warp.RoutingState.Run r n) {i j} (lt : i < j) (le : j ≤ n) :
    (r i).current ≠ (r j).current := by
  have ⟨_, _, eq, _⟩ := a i (by omega)
  exact fun e => (r j).fresh (e ▸ used_subset_of_run a lt le (eq ▸ Set.mem_insert ..))

private lemma RoutingState.no_infinite_run_of_finite_vertices {c : Set V}
    {r : ℕ → RoutingState Z Y c} (a : Y.vertices.Finite) (b : ∀ j, (r j).Step (r (j + 1))) :
    False := by
  have inj : Function.Injective (fun j => (r j).current) := by
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (current_ne_of_lt (n := j) (fun m _ => b m) h le_rfl eq).elim
    · exact h
    · exact (current_ne_of_lt (n := i) (fun m _ => b m) h le_rfl eq.symm).elim
  let N := ((a.preimage inj.injOn).toFinset).sup id
  apply Z.no_infinite_edge_chain (fun j => (r (N + j)).current)
  intro j
  obtain ⟨w, e, _, d | ⟨i, k, hw, _, g, _⟩⟩ := b (N + j)
  · exact d.left ▸ e
  · have mem : (r (N + j + 1)).current ∈ Y.vertices :=
      g ▸ ⟨i, List.mem_of_getElem? ((r (N + j)).position i)⟩
    have le : N + j + 1 ≤ N :=
      Finset.le_sup (f := id) ((a.preimage inj.injOn).mem_toFinset.mpr mem)
    omega

open scoped Classical in
lemma RoutingState.exists_run_to_free_terminal [Finite Y.Index] {a : Set V}
    (c : RoutingState Z Y a) (s : a ⊆ Set.range Z.start)
    (f : Set.range Y.start ⊆ Set.range Z.start) (d : Z.terminalCompatible Y) :
    ∃ q : RoutingState Z Y a,
      q.current ∈ Set.range Z.finish \ Y.vertices ∧
        c.used ⊆ q.used ∧
          ∃ (r : ℕ → RoutingState Z Y a) (n : ℕ),
            r 0 = c ∧ r n = q ∧ Warp.RoutingState.Run r n := by
  have k : Y.vertices.Finite :=
    (finite_iUnion fun i => (SimpleGraph.Walk.support (Y.walk i)).finite_toSet).subset
      (fun _ ⟨i, hi⟩ => Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨r, h0, g | h⟩ :=
    (show
      ∃ r : ℕ → RoutingState Z Y a,
        r 0 = c ∧
          ((∃ n,
              (r n).current ∈ Set.range Z.finish \ Y.vertices ∧ Warp.RoutingState.Run r n) ∨
            ∀ j, (r j).Step (r (j + 1)))
      from
      by
      have f (r : RoutingState Z Y a) (m : r.current ∉ Set.range Z.finish \ Y.vertices) :
        ∃ q, r.Step q := by
        have ⟨w, e⟩ := (r.free_terminal_or_exists_edge d).resolve_left m
        have ⟨q, i, k⟩ := r.exists_next_state_of_edge s f e
        exact ⟨q, w, e, i, k⟩
      let next (r : RoutingState Z Y a) := if h : _ then (f r h).choose else r
      let r : ℕ → RoutingState Z Y a := Nat.rec c (fun _ q => next q)
      have d (j) (h : (r j).current ∉ Set.range Z.finish \ Y.vertices) :
        (r j).Step (r (j + 1)) := by grind (splits := 4)
      refine ⟨r, rfl, ?_⟩
      by_cases b : ∃ n, (r n).current ∈ Set.range Z.finish \ Y.vertices
      · exact .inl ⟨_, Nat.find_spec b, fun j hj => d j (Nat.find_min b hj)⟩
      · grind)
  · have ⟨n, e, b⟩ := g
    exact ⟨r n, e, h0 ▸ used_subset_of_run b (Nat.zero_le _) le_rfl, r, n, h0, rfl, b⟩
  · exact
      (no_infinite_run_of_finite_vertices
          ((finite_iUnion fun i =>
                (SimpleGraph.Walk.support (Y.walk i)).finite_toSet).subset
            (fun _ ⟨i, hi⟩ => Set.mem_iUnion.mpr ⟨i, hi⟩))
          h).elim

private lemma not_edge_of_mem_range_finish {x y : V} (h : x ∈ Set.range Z.finish) (e : Z.edge x y) :
    False := by
  obtain ⟨j, rfl⟩ := h
  have ⟨i, k, a, b⟩ := Z.exists_vertexAt_succ_of_edge e
  have d : Z.vertexAt j (Z.walk j).length (Z.finish j) := by simp [vertexAt]
  obtain ⟨rfl, rfl⟩ := Z.vertexAt_unique a d
  obtain ⟨c, _⟩ := List.getElem?_eq_some_iff.mp b
  simp at c

/-- Resume at a fresh source after the current route reaches a terminal. -/
private def RoutingState.restart {a : Set V} (q : RoutingState Z Y a)
    (f : q.current ∈ Set.range Z.finish) {u : V} (sx : u ∈ Set.range Z.start)
    (j : u ∉ Y.vertices) (k : u ∉ a) : RoutingState Z Y (insert u a) := by
  have c : u ∉ insert q.current (Set.range q.held ∪ q.used) := by
    rw [q.balance]
    rintro (b | ⟨i, rfl⟩ | ⟨d, _, e⟩)
    · exact k b
    · exact j ⟨i, (Y.walk i).start_mem_support⟩
    · exact notMem_range_start_of_edge e sx
  refine
    ⟨u, q.positionIndex, q.held, q.position, insert q.current q.used, ?_, q.held_subset, ?_,
      ?_, ?_, ?_, fun hu => (j hu).elim⟩
  · obtain ⟨i, rfl⟩ := sx
    exact ⟨i, (Z.walk i).start_mem_support⟩
  · grind
  · exact fun h => c (.inr (.inl h))
  · apply Set.disjoint_left.mpr
    rintro x hx (rfl | b)
    · exact q.current_notMem_held hx
    · exact Set.disjoint_left.mp q.disjoint hx b
  · have g :
      {w | ∃ d ∈ insert q.current q.used, Z.edge d w} = {w | ∃ d ∈ q.used, Z.edge d w} := by
      ext w
      constructor
      · grind [not_edge_of_mem_range_finish]
      · grind
    rw [g]
    ext x
    have b := Set.ext_iff.mp q.balance x
    simp only [Set.mem_insert_iff, Set.mem_union] at b ⊢
    tauto

private lemma RoutingState.mem_used_initial_or_exists_edge {b : Set V} {r : ℕ → RoutingState Z Y b}
    {n : ℕ} (a : Warp.RoutingState.Run r n) {d} (mem : d ∈ (r n).used) :
    d ∈ (r 0).used ∨ ∃ w, Z.edge d w := by
  induction n with
  | zero => exact .inl mem
  | succ n ih =>
    have ⟨w, e, used, _⟩ := a n (Nat.lt_succ_self _)
    rw [used] at mem
    rcases mem with rfl | old
    · exact .inr ⟨w, e⟩
    · grind

lemma edge_right_unique {x y z : V} (e : Z.edge x y) (f : Z.edge x z) : y = z := by
  have ⟨i, n, a, b⟩ := Z.exists_vertexAt_succ_of_edge e
  have ⟨j, m, c, d⟩ := Z.exists_vertexAt_succ_of_edge f
  obtain ⟨rfl, rfl⟩ := Z.vertexAt_unique a c
  exact Option.some.inj (b.symm.trans d)

private lemma RoutingState.Step.position_bounds {b : Set V} {r q : RoutingState Z Y b}
    (h : r.Step q) {w} (edge : Z.edge r.current w) :
    (∀ i k, Y.vertexAt i k w → k ≤ q.positionIndex i) ∧
      ∀ i k, Y.vertexAt i k q.current → k < q.positionIndex i := by
  obtain ⟨v, e, _, d | ⟨j, m, f, lt, Aa, eq, other⟩⟩ := h
  · grind [edge_right_unique, edge]
  · constructor
    · intro i k g
      obtain ⟨rfl, rfl⟩ := Y.vertexAt_unique (edge_right_unique edge e ▸ g) f
      exact eq.ge
    · intro i k n
      obtain ⟨rfl, rfl⟩ := Y.vertexAt_unique (Aa ▸ n) (r.position j)
      exact eq ▸ lt

/-- The used set is finite and held positions bound the relevant edge endpoints. -/
structure RoutingState.Covered {a : Set V} (r : RoutingState Z Y a) : Prop where
  finite : r.used.Finite
  current_lt : ∀ i k, Y.vertexAt i k r.current → k < r.positionIndex i
  source_lt :
    ∀ x ∈ r.used, ∀ y, Z.edge x y → ∀ i k, Y.vertexAt i k x → k < r.positionIndex i
  target_le :
    ∀ x ∈ r.used, ∀ y, Z.edge x y → ∀ i k, Y.vertexAt i k y → k ≤ r.positionIndex i

private lemma RoutingState.Covered.step {h : Set V} {r q : RoutingState Z Y h} (c : r.Covered)
    (b : r.Step q) : q.Covered := by
  have ⟨w, e, a, m⟩ := b
  have d (i) : r.positionIndex i ≤ q.positionIndex i := by
    rcases m with ⟨_, eq, _⟩ | ⟨j, k, _, lt, _, eq, other⟩
    · exact eq ▸ le_rfl
    · by_cases l : i = j
      · subst j
        exact eq ▸ lt.le
      · exact (other i l).ge
  refine ⟨a ▸ c.finite.insert _, (b.position_bounds e).right, ?_, ?_⟩
  · intro x n y f i k o
    rw [a] at n
    rcases n with rfl | old
    · exact (c.current_lt i k o).trans_le (d i)
    · exact (c.source_lt x old y f i k o).trans_le (d i)
  · intro x n y f i k o
    rw [a] at n
    rcases n with rfl | old
    · exact (b.position_bounds f).left i k o
    · exact (c.target_le x old y f i k o).trans (d i)

lemma RoutingState.Covered.of_run {b : Set V} {r : ℕ → RoutingState Z Y b}
    (c : (r 0).Covered) {n} (a : Warp.RoutingState.Run r n) : (r n).Covered := by
  induction n with
  | zero => exact c
  | succ n ih => exact (ih (fun j h => a j (by omega))).step (a n (by omega))

open scoped Classical in
lemma RoutingState.exists_routing_of_finset [Finite Y.Index] (F : Finset V)
    (a : ↑F ⊆ Set.range Z.start) (f : Disjoint (F : Set V) Y.vertices)
    (z : Set.range Y.start ⊆ Set.range Z.start) (s : Z.terminalCompatible Y)
    (nonempty : F.Nonempty) :
    ∃ (q : RoutingState Z Y (F : Set V)) (T : Finset V),
      T.card = F.card ∧
        ↑T ⊆ Set.range Z.finish \ Y.vertices ∧
          q.current ∈ T ∧
            (∀ v ∈ T, v = q.current ∨ v ∈ q.used) ∧
              (∀ d ∈ q.used, d ∈ T ∨ ∃ w, Z.edge d w) ∧ q.Covered := by
  induction F using Finset.induction_on with
  | empty => simp at nonempty
  | @insert u F fresh ih =>
    have J := a (Finset.mem_insert_self u F)
    have B := Set.disjoint_left.mp f (Finset.mem_insert_self u F)
    rw [Finset.coe_insert] at a f ⊢
    have sub : (F : Set V) ⊆ insert u (F : Set V) := Set.subset_insert ..
    -- Restart at the new source while keeping the terminals reached by the previous run.
    by_cases D : F.Nonempty
    · have ⟨p, T, card, l, Aa, E, A, g⟩ := ih (sub.trans a) (f.mono_left sub) D
      let b := p.restart (l Aa).left J B fresh
      have ⟨q, t, used, r, n, H, G, c⟩ := b.exists_run_to_free_terminal a z s
      have j {v} (I : v ∈ T) := used (E v I)
      have C : q.current ∉ T := fun h => q.fresh (j h)
      refine ⟨q, insert q.current T, by simp [C, fresh, card], ?_, by simp, ?_, ?_, ?_⟩
      · grind
      · grind
      · intro d K
        rcases RoutingState.mem_used_initial_or_exists_edge c (G.symm ▸ K) with h | e
        · rw [H] at h
          rcases h with rfl | done
          · exact .inl (Finset.mem_insert_of_mem Aa)
          · exact (A d done).imp_left Finset.mem_insert_of_mem
        · exact .inr e
      -- Transport coverage through the run, accounting for the extra used terminal.
      · rw [← G]
        apply RoutingState.Covered.of_run (r := r) _ c
        rw [H]
        refine
          ⟨g.finite.insert _, fun i k o => (B ⟨i, List.mem_of_getElem? o⟩).elim, ?_, ?_⟩
        · rintro x (rfl | j) y e i k o
          · exact (not_edge_of_mem_range_finish (l Aa).left e).elim
          · exact g.source_lt x j y e i k o
        · rintro x (rfl | j) y e i k o
          · exact (not_edge_of_mem_range_finish (l Aa).left e).elim
          · exact g.target_le x j y e i k o
    -- With no earlier sources the initial state gives a single route.
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp D
      have ⟨q, t, _, r, n, H, G, c⟩ :=
        (SingleSourceState.initial J B z).exists_run_to_free_terminal
          (Set.singleton_subset_iff.mpr J) z s
      rw [Finset.coe_empty, insert_empty_eq]
      refine
        ⟨q, _, by simp, by simpa using t, by simp, fun _ h =>
          .inl (Finset.mem_singleton.mp h), ?_, ?_⟩
      · intro d K
        rcases RoutingState.mem_used_initial_or_exists_edge c (G.symm ▸ K) with j | e
        · exact (fun h => h) (H ▸ j) |>.elim
        · exact .inr e
      · rw [← G]
        apply RoutingState.Covered.of_run (r := r) _ c
        rw [H]
        exact
          ⟨Set.finite_empty, fun i k o => (B ⟨i, List.mem_of_getElem? o⟩).elim, fun _ h =>
            h.elim, fun _ h => h.elim⟩

private lemma sdiff_iff_of_disjoint_union {d a l h : Prop} (e : h ∨ d ↔ l ∨ a) (c : d → ¬h)
    (b : a → ¬l) : (d ∧ ¬a ↔ l ∧ ¬h) ∧ (a ∧ ¬d ↔ h ∧ ¬l) := by tauto

lemma RoutingState.boundary_of_used_edges {a T : Set V} (q : RoutingState Z Y a)
    (j : a ⊆ Set.range Z.start) (o : Set.range Y.start ⊆ Set.range Z.start)
    (ends : T ⊆ Set.range Z.finish) (n : q.current ∈ T)
    (r : ∀ t ∈ T, t = q.current ∨ t ∈ q.used) (k : ∀ d ∈ q.used, d ∈ T ∨ ∃ w, Z.edge d w) :
    let s := {x | x ∈ q.used ∧ ∃ w, Z.edge x w};
    let u := {w | ∃ d ∈ q.used, Z.edge d w};
    let lo := a ∪ Set.range Y.start;
    let hi := T ∪ Set.range q.held
    s \ u = lo \ hi ∧ u \ s = hi \ lo := by
  dsimp only
  have i (x : V) :
    (x ∈ T ∨ x ∈ Set.range q.held ∨ x ∈ q.used ∧ ∃ w, Z.edge x w) ↔
      ((x ∈ a ∨ x ∈ Set.range Y.start) ∨ ∃ d ∈ q.used, Z.edge d x) := by
    have inv := Set.ext_iff.mp q.balance x
    simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq] at inv
    rw [or_assoc, ← inv]
    constructor
    · rintro (hx | hx | ⟨hx, _⟩)
      · exact (r x hx).imp_right Or.inr
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro (hx | hx | hx)
      · exact Or.inl (hx.symm ▸ n)
      · exact Or.inr (Or.inl hx)
      · exact (k x hx).imp_right (fun h => Or.inr ⟨hx, h⟩)
  have g (x : V) (e : ∃ w, Z.edge x w) (used : x ∈ q.used) : x ∉ T ∪ Set.range q.held := by
    have ⟨w, v⟩ := e
    rintro (Aa | held)
    · exact not_edge_of_mem_range_finish (ends Aa) v
    · exact Set.disjoint_left.mp q.disjoint held used
  have b (x : V) (h : ∃ d ∈ q.used, Z.edge d x) : x ∉ a ∪ Set.range Y.start := by
    grind [notMem_range_start_of_edge]
  have c (x : V) :=
    sdiff_iff_of_disjoint_union (h := x ∈ T ∨ x ∈ Set.range q.held) (or_assoc.trans (i x))
      (fun d => g x d.right d.left) (b x)
  exact ⟨Set.ext (fun x => (c x).left), Set.ext (fun x => (c x).right)⟩

lemma SingleSourceState.current_ne_of_lt {u : V} {r : ℕ → SingleSourceState Z Y u} {n}
    (steps : Warp.RoutingState.Run r n) {i j} (lt : i < j) (le : j ≤ n) :
    (r i).current ≠ (r j).current :=
  RoutingState.current_ne_of_lt steps lt le

lemma SingleSourceState.exists_step_straddling_position {u w : V}
    (s : u ∈ Set.range Z.start) (o : Set.range Y.start ⊆ Set.range Z.start)
    {r : ℕ → SingleSourceState Z Y u} {n} (f : Warp.RoutingState.Run r n)
    (zero : ∀ i, (r 0).positionIndex i = 0) (e : Z.edge (r n).current w) {i k}
    (q : Y.vertexAt i k w) (c : k ≤ (r n).positionIndex i) :
    ∃ j < n, (r j).positionIndex i < k ∧ k < (r (j + 1)).positionIndex i := by
  have a := (r n).successor_notMem_current_held_used (Set.singleton_subset_iff.mpr s) o e
  rw [(r n).balance] at a
  have b (j) (t : j ≤ n) : (r j).positionIndex i ≠ k := by
    intro eq
    have mem : w ∈ insert (r j).current (Set.range (r j).held ∪ (r j).used) :=
      .inr (.inl ⟨i, (Option.some.inj ((eq ▸ (r j).position i).symm.trans q))⟩)
    rw [(r j).balance] at mem
    rcases mem with hu | hs | ⟨d, hd, ed⟩
    · exact a (.inl hu)
    · exact a (.inr (.inl hs))
    · exact a (.inr (.inr ⟨d, RoutingState.used_subset_of_run f t le_rfl hd, ed⟩))
  have p : ∃ j, k < (r j).positionIndex i := ⟨n, lt_of_le_of_ne c (b n le_rfl).symm⟩
  have le := Nat.find_min' p (lt_of_le_of_ne c (b n le_rfl).symm)
  have g := Nat.find_spec p
  generalize hJ : Nat.find p = m at le g
  cases m with
  | zero =>
    rw [zero] at g
    omega
  | succ j =>
    exact
      ⟨j, by omega,
        lt_of_le_of_ne (le_of_not_gt (Nat.find_min p (show j < Nat.find p by omega)))
          (b j (by omega)),
        g⟩
end Warp
end Web.CardinalInduction
end PaperLib.Menger
end

end
