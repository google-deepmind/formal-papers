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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.RegularCardinals

/-!
# Alternating paths and directed diagrams

Alternating paths combine forward edges of one family with reversed edges of
another. The diagram records which edges remain. At a limit, the proof controls
components and terminals so that the blueprint conditions persist.

## Main definitions

* `Warp`
* `AlternatingPath`
* `Diagram`

## Main results

* `isBlueprint_limitDiagram`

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

namespace Web

namespace CardinalInduction

section
open Set Relation Cardinal

/-- An indexed family of pairwise vertex-disjoint finite paths. -/
structure Warp (G : SimpleGraph V) where
  /-- The type indexing the paths in the family. -/
  Index : Type z
  /-- The initial vertex of each path. -/
  start : Index → V
  /-- The terminal vertex of each path. -/
  finish : Index → V
  /-- The underlying walk of each path. -/
  walk : ∀ i, SimpleGraph.Walk G (start i) (finish i)
  isPath : ∀ i, (walk i).IsPath
  disjoint :
    (Pairwise fun i j =>
      Disjoint {z | z ∈ SimpleGraph.Walk.support (walk i)}
        {z | z ∈ SimpleGraph.Walk.support (walk j)})

/-- Two vertices occur on a common path of the family. -/
@[expose] def Warp.sharePath (W : Warp G) (x y : V) :=
  ∃ i, x ∈ SimpleGraph.Walk.support (W.walk i) ∧ y ∈ SimpleGraph.Walk.support (W.walk i)

lemma exists_ge_of_sharePath (W : Warp G) (b : ℕ ↪ V) (a : ℕ → Prop)
    (c : ∀ n, ¬a n → W.sharePath (b n) (b (n + 1))) : ∀ n, ∃ k ≥ n, a k := by
  intro n
  by_contra! l
  have ⟨i, d, _⟩ := c n (l n le_rfl)
  have g (m : ℕ) : b (n + m) ∈ SimpleGraph.Walk.support (W.walk i) := by
    induction m with
    | zero => exact d
    | succ m ih =>
      have ⟨j, h, t⟩ := c (n + m) (l _ (Nat.le_add_right ..))
      exact
        (Classical.byContradiction fun ne => Set.disjoint_left.mp (W.disjoint ne) h ih) ▸ t
  let f (m : ℕ) : ({z | z ∈ SimpleGraph.Walk.support (W.walk i)}) := ⟨_, g m⟩
  have := (SimpleGraph.Walk.support (W.walk i)).finite_toSet.to_subtype
  exact
    not_injective_infinite_finite f fun _ _ e =>
      Nat.add_left_cancel (b.injective (congrArg val e))

namespace Warp
variable (W : Warp G)

/-- A specified vertex occurs at the given position in the indexed path. -/
@[expose] def vertexAt (i : W.Index) (n : ℕ) (x : V) :=
  (SimpleGraph.Walk.support (W.walk i))[n]? = some x

/-- The union of the vertex sets of the paths. -/
@[expose] def vertices :=
  {x | ∃ i, x ∈ SimpleGraph.Walk.support (W.walk i)}

/-- Two consecutive vertices occur in the specified order on a path. -/
@[expose] def edge (x y : V) :=
  ∃ i, List.IsInfix [x, y] (SimpleGraph.Walk.support (W.walk i))

lemma vertexAt_unique {i j n m x} (h : W.vertexAt i n x) (g : W.vertexAt j m x) :
    i = j ∧ n = m := by
  have eq :=
    Classical.byContradiction fun ne =>
      Set.disjoint_left.mp (W.disjoint ne) (List.mem_of_getElem? h) (List.mem_of_getElem? g)
  subst j
  have ⟨b, a⟩ := List.getElem?_eq_some_iff.mp h
  have ⟨c, em⟩ := List.getElem?_eq_some_iff.mp g
  exact ⟨rfl, (W.isPath i).support_nodup.getElem_inj_iff.mp (a.trans em.symm)⟩

lemma exists_vertexAt_succ_of_edge {x y} (h : W.edge x y) :
    ∃ i n, W.vertexAt i n x ∧ W.vertexAt i (n + 1) y := by
  have ⟨i, l, r, eq⟩ := h
  refine ⟨i, l.length, ?_, ?_⟩ <;> unfold vertexAt <;>
      rw [← eq, List.append_assoc, List.getElem?_append_right (by omega)] <;>
    simp

lemma no_infinite_edge_chain (f : ℕ → V) (h : ∀ n, W.edge (f n) (f (n + 1))) : False := by
  have ⟨i, k, p, _⟩ := W.exists_vertexAt_succ_of_edge (h 0)
  have a (n : ℕ) : W.vertexAt i (k + n) (f n) := by
    induction n with
    | zero => exact p
    | succ n ih =>
      have ⟨j, m, q, r⟩ := W.exists_vertexAt_succ_of_edge (h n)
      obtain ⟨rfl, rfl⟩ := W.vertexAt_unique ih q
      exact r
  have ⟨lt, _⟩ :=
    List.getElem?_eq_some_iff.mp (a (SimpleGraph.Walk.support (W.walk i)).length)
  omega

lemma sharePath_of_edge {x y} : W.edge x y → W.sharePath x y := fun ⟨i, h⟩ =>
  ⟨i, h.subset (by simp), h.subset (by simp)⟩

/-- The subfamily consisting of all paths avoiding the given set. -/
@[expose] def away (X : Set V) : Warp G
    where
  Index := { i : W.Index // ∀ x ∈ SimpleGraph.Walk.support (W.walk i), x ∉ X }
  start i := W.start i.val
  finish i := W.finish i.val
  walk i := W.walk i.val
  isPath i := W.isPath i.val
  disjoint := fun _ _ h => W.disjoint (fun e => h (Subtype.ext e))

/-- Each terminal of the first family lying on the second is also terminal there. -/
@[expose] def terminalCompatible (W Y : Warp G) :=
  ∀ v ∈ Set.range W.finish, v ∈ Y.vertices → v ∈ Set.range Y.finish

lemma notMem_range_finish_of_vertexAt_lt {W Y : Warp G} (h : W.terminalCompatible Y)
    {i n m x z} (c : Y.vertexAt i n x) (a : Y.vertexAt i m z) (lt : n < m) :
    x ∉ Set.range W.finish := by
  intro d
  have ⟨j, e⟩ := h _ d ⟨i, List.mem_of_getElem? c⟩
  have b : Y.vertexAt j (Y.walk j).length x := by simp [vertexAt, e]
  obtain ⟨rfl, eq⟩ := Y.vertexAt_unique c b
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp a
  rw [SimpleGraph.Walk.length_support] at hi
  omega
end Warp
variable {W Y : Warp G}

/-- Selected forward edges and an interval to remove on each path of the other family. -/
structure SwitchData (W Y : Warp G) where
  /-- The selected directed edges of the first family. -/
  forwardNeighbors : V → Set V
  forward_edge : ∀ {x y}, y ∈ forwardNeighbors x → W.edge x y
  /-- The first edge index of each interval to be removed. -/
  lo : Y.Index → ℕ
  /-- The exclusive upper bound of each interval of removed edges. -/
  hi : Y.Index → ℕ
  ordered : ∀ i, lo i ≤ hi i
  target_bounds : ∀ {i k x y}, y ∈ forwardNeighbors x → Y.vertexAt i k y → lo i < k ∧ k ≤ hi i
  source_bounds : ∀ {i k x y}, y ∈ forwardNeighbors x → Y.vertexAt i k x → lo i ≤ k ∧ k < hi i

namespace SwitchData
variable (Q : SwitchData W Y)

/-- Two vertices joined by a selected forward edge. -/
abbrev forward (x y : V) : Prop := y ∈ Q.forwardNeighbors x

/-- An edge of the second family outside its designated removal interval. -/
@[expose] def retained (x y : V) :=
  ∃ i n, Y.vertexAt i n x ∧ Y.vertexAt i (n + 1) y ∧ (n < Q.lo i ∨ Q.hi i ≤ n)

/-- A selected forward edge or a retained edge of the second family. -/
@[expose] def splicedEdge (x y : V) :=
  Q.forward x y ∨ Q.retained x y

/-- The vertex lies on a path at or beyond the end of its removal interval. -/
@[expose] def onSuffix (x : V) :=
  ∃ i n, Y.vertexAt i n x ∧ Q.hi i ≤ n

lemma onSuffix_of_splicedEdge {x y} (s : Q.onSuffix x) (e : Q.splicedEdge x y) :
    Q.onSuffix y := by
  have ⟨i, k, a, le⟩ := s
  rcases e with f | ⟨j, n, h, g, _⟩
  · exact False.elim ((Q.source_bounds f a).right.not_ge le)
  · obtain ⟨rfl, rfl⟩ := Y.vertexAt_unique a h
    exact ⟨i, k + 1, g, Nat.le_succ_of_le le⟩

private lemma onSuffix_or_forward_steps {u y} (c : u ∉ Y.vertices)
    (p : Relation.ReflTransGen Q.splicedEdge u y) :
    Q.onSuffix y ∨
      (Relation.ReflTransGen W.edge u y ∧ ∀ i n, Y.vertexAt i n y → Q.lo i ≤ n) := by
  induction p with
  | refl => exact Or.inr ⟨.refl, fun i _ h => (c ⟨i, List.mem_of_getElem? h⟩).elim⟩
  | tail _ e ih =>
    rcases ih with s | ⟨a, b⟩
    · exact Or.inl (Q.onSuffix_of_splicedEdge s e)
    · rcases e with f | ⟨i, n, h, g, lt | le⟩
      · exact Or.inr ⟨a.tail (Q.forward_edge f), fun _ _ h => (Q.target_bounds f h).left.le⟩
      · grind
      · exact Or.inl ⟨i, n + 1, g, Nat.le_succ_of_le le⟩

private lemma steps_and_sharePath_of_spliced_steps {u v} (c : u ∉ Y.vertices) (b : v ∉ Y.vertices)
    (a : u ∈ W.vertices) (d : Relation.ReflTransGen Q.splicedEdge u v) :
    Relation.ReflTransGen W.edge u v ∧ W.sharePath u v := by
  rcases Q.onSuffix_or_forward_steps c d with ⟨i, _, h, _⟩ | ⟨p, _⟩
  · exact (b ⟨i, List.mem_of_getElem? h⟩).elim
  · have f {z} (q : Relation.ReflTransGen W.edge u z) : W.sharePath u z := by
      induction q with
      | refl =>
        have ⟨i, h⟩ := a
        exact ⟨i, h, h⟩
      | tail _ e ih =>
        exact
          (by
            have ⟨i, a, b⟩ := ih
            have ⟨j, c, d⟩ := (W.sharePath_of_edge e)
            have eq :=
              Classical.byContradiction fun ne => Set.disjoint_left.mp (W.disjoint ne) c b
            exact ⟨i, a, eq ▸ d⟩)
    exact ⟨p, f p⟩
end SwitchData

/-- The permitted ways for forward and backward links to share a vertex. -/
abbrev allowedCrossing (f r : ℕ) (b d a c x : V) : Prop :=
  (r = f + 1 ∧ x = a) ∨
    (f = r + 1 ∧ x = b) ∨
      (x = d ∧ x = c) ∨ (x = b ∧ x = a) ∨ (r < f ∧ x ≠ b ∧ x ≠ d ∧ x ≠ a ∧ x ≠ c)

/-- A finite or infinite sequence of alternating forward and backward path segments. -/
structure AlternatingPath (W Y : Warp G) where
  /-- The number of links, with no bound for an infinite itinerary. -/
  size : Option ℕ
  /-- The vertex at each junction between consecutive links. -/
  junction : ℕ → V
  /-- A flag indicating whether a link traverses the second family in reverse. -/
  backward : ℕ → Bool
  /-- The walk between consecutive junctions. -/
  link : ∀ n, SimpleGraph.Walk G (junction n) (junction (n + 1))
  ne_next : ∀ n, (∀ k, size = some k → n < k) → junction n ≠ junction (n + 1)
  alternates : ∀ n, (∀ k, size = some k → n + 1 < k) → backward n ≠ backward (n + 1)
  forward_infix :
    ∀ n,
      (∀ k, size = some k → n < k) →
        backward n = false →
          ∃ i,
            List.IsInfix (SimpleGraph.Walk.support (link n))
              (SimpleGraph.Walk.support (W.walk i))
  reverse_infix :
    ∀ n,
      (∀ k, size = some k → n < k) →
        backward n = true →
          ∃ i,
            List.IsInfix (SimpleGraph.Walk.support (link n).reverse)
              (SimpleGraph.Walk.support (Y.walk i))
  first : (∀ k, size = some k → 0 < k) → backward 0 = false → junction 0 ∉ Y.vertices
  last : ∀ n, size = some (n + 1) → backward n = false → junction (n + 1) ∉ Y.vertices
  overlap :
    ∀ i j,
      (∀ k, size = some k → i < k) →
        (∀ k, size = some k → j < k) →
          i ≠ j →
            backward i = backward j →
              ∀ x ∈ SimpleGraph.Walk.support (link i),
                x ∈ SimpleGraph.Walk.support (link j) →
                  (x = junction i ∧ x = junction (j + 1)) ∨
                    (x = junction (i + 1) ∧ x = junction j)
  cross :
    ∀ f r,
      (∀ k, size = some k → f < k) →
        (∀ k, size = some k → r < k) →
          backward f = false →
            backward r = true →
              ∀ x ∈ SimpleGraph.Walk.support (link f),
                x ∈ SimpleGraph.Walk.support (link r) →
                  allowedCrossing f r (junction f) (junction (f + 1)) (junction r)
                    (junction (r + 1)) x

namespace AlternatingPath
variable (Q : AlternatingPath W Y)

/-- The index specifies an active link of the itinerary. -/
abbrev liveAt (n : ℕ) :=
  ∀ k, Q.size = some k → n < k

/-- A directed edge traversed by an active forward link. -/
@[expose] def forwardEdge (x y : V) :=
  ∃ n,
    Q.liveAt n ∧
      Q.backward n = false ∧ List.IsInfix [x, y] (SimpleGraph.Walk.support (Q.link n))

/-- The indexed edge of the second family is traversed by a backward link. -/
@[expose] def reversedAt (i : Y.Index) (n : ℕ) :=
  ∃ x y,
    Y.vertexAt i n x ∧
      Y.vertexAt i (n + 1) y ∧
        ∃ r,
          Q.liveAt r ∧
            Q.backward r = true ∧
              List.IsInfix [x, y] (SimpleGraph.Walk.support (Q.link r).reverse)

/-- The reversed edges form intervals compatible with all forward links. -/
structure SafeIntervals where
  /-- The first index of the reversed interval on each path. -/
  lo : Y.Index → ℕ
  /-- The exclusive upper bound of the reversed interval on each path. -/
  hi : Y.Index → ℕ
  ordered : ∀ i, lo i ≤ hi i
  interval : ∀ i n, Q.reversedAt i n ↔ lo i ≤ n ∧ n < hi i
  target_reversed :
    ∀ {i k x y}, Q.forwardEdge x y → Y.vertexAt i k y → ∃ n, k = n + 1 ∧ Q.reversedAt i n
  source_reversed : ∀ {i k x y}, Q.forwardEdge x y → Y.vertexAt i k x → Q.reversedAt i k

/-- The edge replacement specified by the safe intervals of an itinerary. -/
@[expose] def SafeIntervals.toReplacement {Q : AlternatingPath W Y} (s : Q.SafeIntervals) :
    SwitchData W Y where
  forwardNeighbors := fun x => {y | Q.forwardEdge x y}
  forward_edge := by
    rintro _ _ ⟨n, h, b, f⟩
    have ⟨i, p⟩ := Q.forward_infix n h b
    exact ⟨i, f.trans p⟩
  lo := s.lo
  hi := s.hi
  ordered := s.ordered
  target_bounds := by
    intro i k x y f p
    obtain ⟨n, rfl, h⟩ := s.target_reversed f p
    have ⟨l, r⟩ := (s.interval i n).mp h
    exact ⟨Nat.lt_succ_of_le l, r⟩
  source_bounds := fun f p => (s.interval ..).mp (s.source_reversed f p)

/-- A forward edge or an edge of the second family not traversed in reverse. -/
@[expose] def splicedEdge (x y : V) :=
  Q.forwardEdge x y ∨ ∃ i n, Y.vertexAt i n x ∧ Y.vertexAt i (n + 1) y ∧ ¬Q.reversedAt i n

lemma SafeIntervals.splicedEdge_iff_toReplacement {Q : AlternatingPath W Y}
    (s : Q.SafeIntervals) {x y} : Q.splicedEdge x y ↔ s.toReplacement.splicedEdge x y := by
  change
    (_ ∨ ∃ i n, _ ∧ _ ∧ ¬Q.reversedAt i n) ↔ (_ ∨ ∃ i n, _ ∧ _ ∧ (n < s.lo i ∨ s.hi i ≤ n))
  simp only [s.interval, not_and_or, not_le, not_lt, SafeIntervals.toReplacement,
    SwitchData.forward, Set.mem_ofPred_eq]

lemma SafeIntervals.steps_and_sharePath_of_spliced_steps {Q : AlternatingPath W Y}
    (s : Q.SafeIntervals) {u v} (c : u ∉ Y.vertices) (b : v ∉ Y.vertices)
    (a : u ∈ W.vertices) (p : Relation.ReflTransGen Q.splicedEdge u v) :
    Relation.ReflTransGen W.edge u v ∧ W.sharePath u v :=
  s.toReplacement.steps_and_sharePath_of_spliced_steps c b a
    (ReflTransGen.mono (fun _ _ => s.splicedEdge_iff_toReplacement.mp) _ _ p)

/-- The itinerary with no active links at a given vertex. -/
@[expose] def zero (u : V) : AlternatingPath W Y
    where
  size := some 0
  junction _ := u
  backward _ := false
  link _ := .nil
  ne_next n h := (Nat.not_lt_zero n (h 0 rfl)).elim
  alternates n h := (Nat.not_lt_zero _ (h 0 rfl)).elim
  forward_infix n h := (Nat.not_lt_zero n (h 0 rfl)).elim
  reverse_infix n h := (Nat.not_lt_zero n (h 0 rfl)).elim
  first h := (Nat.not_lt_zero _ (h 0 rfl)).elim
  last n e := by simp at e
  overlap i _ h := (Nat.not_lt_zero i (h 0 rfl)).elim
  cross i _ h := (Nat.not_lt_zero i (h 0 rfl)).elim
end AlternatingPath

lemma no_infinite_reverse_edge_chain (D : Warp G) (p : ℕ → V)
    (c : ∀ n, D.edge (p (n + 1)) (p n)) : False := by
  have ⟨i, k, _, d⟩ := D.exists_vertexAt_succ_of_edge (c 0)
  have e (n : ℕ) : ∃ m, D.vertexAt i m (p n) ∧ m + n = k + 1 := by
    induction n with
    | zero => exact ⟨_, d, rfl⟩
    | succ n ih =>
      have ⟨m, h, eq⟩ := ih
      have ⟨j, l, a, b⟩ := D.exists_vertexAt_succ_of_edge (c n)
      obtain ⟨rfl, rfl⟩ := D.vertexAt_unique h b
      exact ⟨_, a, by omega⟩
  have ⟨_, _, f⟩ := e (k + 2)
  omega

/-- A vertex set with a directed edge relation and a separate edge marking. -/
structure Diagram (V : Type z) where
  /-- The vertices of the diagram. -/
  vertices : Set V
  /-- The directed edge relation of the diagram. -/
  successors : V → Set V
  /-- The marking that distinguishes real edges from imaginary edges. -/
  realSuccessors : V → Set V

namespace Diagram
variable {I : Type z}

/-- The edge relation of a diagram. -/
abbrev edge (D : Diagram V) (x y : V) : Prop := y ∈ D.successors x

/-- The pairs marked as real in a diagram. -/
abbrev real (D : Diagram V) (x y : V) : Prop := y ∈ D.realSuccessors x

/-- The vertices with no incoming edge. -/
@[expose] def sources (D : Diagram V) :=
  {x ∈ D.vertices | ∀ y, ¬D.edge y x}

/-- The vertices with no outgoing edge. -/
@[expose] def terminals (D : Diagram V) :=
  {x ∈ D.vertices | ∀ y, ¬D.edge x y}

/-- Keep only marked edges satisfying the given relation. -/
@[expose] def realPart (D : Diagram V) (a : VertexRelation V) : Diagram V :=
  ⟨D.vertices, fun x => {y | D.edge x y ∧ D.real x y ∧ a x y}, D.realSuccessors⟩

/-- The vertices in weakly connected components that meet the given set. -/
@[expose] def componentsMeeting (D : Diagram V) (S : Set V) :=
  {x ∈ D.vertices | ∃ s ∈ S, EqvGen D.edge x s}

/-- A well-founded relation on the vertices with at most one edge in and one out. -/
structure IsWarp (D : Diagram V) : Prop where
  incident : ∀ {x y}, D.edge x y → x ∈ D.vertices ∧ y ∈ D.vertices
  next : ∀ {x y z}, D.edge x y → D.edge x z → y = z
  prev : ∀ {x y z}, D.edge y x → D.edge z x → y = z
  wellFounded : WellFounded D.edge

open scoped Classical in
lemma IsWarp.mk_vertices_le_of_mk_sources_le {D : Diagram V} (w : D.IsWarp)
    {κ : Cardinal.{z}} (j : Cardinal.aleph0 ≤ κ) (g : #D.sources ≤ κ) : #D.vertices ≤ κ := by
  let c (x : V) := if h : ∃ y, D.edge x y then h.choose else x
  have d {x y} (e : D.edge x y) : c x = y := by
    have h : ∃ z, D.edge x z := ⟨y, e⟩
    exact (dite_eq_left h).trans (w.next h.choose_spec e)
  let b (a : D.sources) := Set.range (fun n : ℕ => c^[n] a.val)
  exact
    (Cardinal.mk_le_mk_of_subset
          (by
            intro x
            induction x using w.wellFounded.induction with
            | h x ih =>
              intro k
              by_cases f : ∃ y, D.edge y x
              · have ⟨y, e⟩ := f
                have ⟨a, n, l⟩ := Set.mem_iUnion.mp (ih y e (w.incident e).left)
                exact
                  Set.mem_iUnion.mpr
                    ⟨a, n + 1,
                      (Function.iterate_succ_apply' ..).trans ((congrArg c l).trans (d e))⟩
              · exact Set.mem_iUnion.mpr ⟨⟨x, k, fun y e => f ⟨y, e⟩⟩, 0, rfl⟩)).trans
      (mk_iUnion_le_of_bounded j g b
        (fun _ => (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)).trans j))

/-- A bounded warp in the roof with coverage, terminal and infinite ray conditions. -/
structure IsBlueprint (D Y : Diagram V) (c d b : VertexRelation V) (A B T Z a : Set V)
    (G : SimpleGraph V) (κ : Cardinal.{z}) : Prop where
  warp : D.IsWarp
  ambient : ∀ {x y}, D.edge x y → (D.real x y → c x y) ∧ (¬D.real x y → d x y)
  roofed : D.vertices ⊆ roofSet G B T
  covered :
    ∀ x ∈ A,
      x ∈ D.sources ∨
        (x ∈ Y.sources ∧ x ∈ Y.componentsMeeting T ∧ x ∉ Y.componentsMeeting D.vertices)
  inside : D.vertices ⊆ Z
  small : #D.sources ≤ κ
  rays :
    ∀ r : ℕ ↪ V,
      (∀ n, D.edge (r n) (r (n + 1))) →
        ∀ n, ∃ k ≥ n, b (r k) (r (k + 1)) ∧ ¬D.real (r k) (r (k + 1))
  terminals : D.terminals ⊆ a ∪ T

lemma IsBlueprint.no_ray_realPart {D Y : Diagram V} {real zcm strong A B T Z popular G κ}
    (b : IsBlueprint D Y real zcm strong A B T Z popular G κ) (r : ℕ ↪ V)
    (px : ∀ n, (D.realPart real).edge (r n) (r (n + 1))) : False := by
  have ⟨k, _, _, a⟩ := b.rays r (fun n => (px n).left) 0
  exact a (px k).right.left

lemma IsBlueprint.not_edge_of_mem_sources {D Y : Diagram V}
    {real zcm strong A B T Z popular G κ}
    (h : IsBlueprint D Y real zcm strong A B T Z popular G κ) {a x} (ha : a ∈ A)
    (e : D.edge x a) : False := by
  rcases h.covered a ha with m | ⟨m, _, off⟩
  · exact m.right x e
  · exact off ⟨m.left, a, (h.warp.incident e).right, .refl a⟩

/-- Every terminal in the designated set also lies in the upper set. -/
@[expose] def terminalsIn (D : Diagram V) (T top : Set V) :=
  D.terminals ∩ T ⊆ top

/-- Old vertices with new incoming edges remain accessible from predecessors or sources. -/
@[expose] def preservesAccess (b : VertexRelation V) (A : Set V) (D E : Diagram V) :=
  ∀ y ∈ D.vertices,
    ∀ x,
      E.edge x y →
        (∃ u, D.edge u y ∧ (E.edge u y ∨ TransGen (E.realPart b).edge u y)) ∨
          ∃ a ∈ A, TransGen (E.realPart b).edge a y

lemma preservesAccess.trans {D E F : Diagram V} {real A} (h : preservesAccess real A D E)
    (k : preservesAccess real A E F) (w : E.IsWarp) (c : D.vertices ⊆ E.vertices)
    (b : (E.realPart real).edge ≤ (F.realPart real).edge) : preservesAccess real A D F := by
  intro y d x e
  rcases k y (c d) x e with ⟨v, ev, fv⟩ | root
  · rcases h y d v ev with ⟨u, du, eu | walk⟩ | ⟨a, ha, walk⟩
    · exact Or.inl ⟨u, du, w.prev ev eu ▸ fv⟩
    · exact Or.inl ⟨u, du, Or.inr (TransGen.mono b _ _ walk)⟩
    · exact Or.inr ⟨a, ha, TransGen.mono b _ _ walk⟩
  · exact Or.inr root

/-- A diagram extension preserving real edges and controlling changed incidences. -/
structure Extension (a : VertexRelation V) (A B : Set V) (D E : Diagram V) : Prop where
  vertices_subset : D.vertices ⊆ E.vertices
  realPart_le : (D.realPart a).edge ≤ (E.realPart a).edge
  keep :
    ∀ x ∈ D.vertices,
      (x ∈ D.terminals ∩ E.terminals) ∨
        (∃ y, D.edge x y ∧ E.edge x y ∧ (D.real x y ↔ E.real x y)) ∨
          x ∈ (E.realPart a).componentsMeeting B
  preserves : preservesAccess a A D E

lemma Extension.trans {D E F : Diagram V} {real A B} (h : Extension real A B D E)
    (k : Extension real A B E F) (w : E.IsWarp) : Extension real A B D F := by
  refine
    ⟨h.vertices_subset.trans k.vertices_subset, h.realPart_le.trans k.realPart_le, ?_, ?_⟩
  · intro x a
    rcases h.keep x a with Aa | ⟨y, d, e, tag⟩ | ⟨mem, b, hb, p⟩
    · rcases k.keep x (h.vertices_subset a) with t | ⟨y, e, _⟩ | done
      · exact Or.inl ⟨Aa.left, t.right⟩
      · exact (Aa.right.right y e).elim
      · exact Or.inr (Or.inr done)
    · rcases k.keep x (h.vertices_subset a) with t | ⟨z, e', f, tag'⟩ | done
      · exact (t.left.right y e).elim
      · obtain rfl := w.next e' e
        exact Or.inr (Or.inl ⟨_, d, f, tag.trans tag'⟩)
      · exact Or.inr (Or.inr done)
    · exact Or.inr (Or.inr ⟨k.vertices_subset mem, b, hb, EqvGen.mono k.realPart_le _ _ p⟩)
  · exact h.preserves.trans k.preserves w h.vertices_subset k.realPart_le
variable [LinearOrder I] (F : I → Diagram V)

/-- The union of vertex sets with the eventual edge and marking relations. -/
@[expose] def limitDiagram : Diagram V :=
  ⟨⋃ i, (F i).vertices, fun x => {y | ∃ i, ∀ j ≥ i, (F j).edge x y},
    fun x => {y | ∃ i, ∀ j ≥ i, (F j).real x y}⟩

private lemma edge_unique_limitDiagram (h : ∀ i, (F i).IsWarp) :
    (∀ {x y z}, (limitDiagram F).edge x y → (limitDiagram F).edge x z → y = z) ∧
      ∀ {x y z}, (limitDiagram F).edge y x → (limitDiagram F).edge z x → y = z := by
  constructor
  · rintro x y z ⟨i, p⟩ ⟨j, q⟩
    exact (h (max i j)).next (p _ (le_max_left ..)) (q _ (le_max_right ..))
  · rintro x y z ⟨i, p⟩ ⟨j, q⟩
    exact (h (max i j)).prev (p _ (le_max_left ..)) (q _ (le_max_right ..))

private lemma preservesAccess_limitDiagram {k : VertexRelation V} (h : ∀ i, (F i).IsWarp)
    (c : ∀ i j, i ≤ j → ((F i).realPart k).edge ≤ ((F j).realPart k).edge)
    (f : ∀ i j, i ≤ j → preservesAccess k A (F i) (F j)) (i : I) :
    preservesAccess k A (F i) (limitDiagram F) := by
  rintro y hy x ⟨j, p⟩
  let m := max i j
  have em := p m (le_max_right ..)
  have g : ((F m).realPart k).edge ≤ ((limitDiagram F).realPart k).edge := fun a b e =>
    ⟨⟨m, fun l le => (c m l le a b e).left⟩, ⟨m, fun l le =>
      (c m l le a b e).right.left⟩, e.right.right⟩
  rcases f i m (le_max_left ..) y hy x em with ⟨u, d, eu | walk⟩ | ⟨a, ha, walk⟩
  · exact Or.inl ⟨u, d, Or.inl ((h m).prev em eu ▸ ⟨j, p⟩)⟩
  · exact Or.inl ⟨u, d, Or.inr (TransGen.mono g _ _ walk)⟩
  · exact Or.inr ⟨a, ha, TransGen.mono g _ _ walk⟩

private lemma extension_limitDiagram {v : VertexRelation V} (h : ∀ i, (F i).IsWarp)
    (a : ∀ i j, i ≤ j → Extension v A B (F i) (F j)) (i : I) :
    Extension v A B (F i) (limitDiagram F) := by
  have c (k : I) : ((F k).realPart v).edge ≤ ((limitDiagram F).realPart v).edge :=
    fun x y e =>
    ⟨⟨k, fun j le => ((a k j le).realPart_le x y e).left⟩,
      ⟨k, fun j le => ((a k j le).realPart_le x y e).right.left⟩, e.right.right⟩
  refine ⟨Set.subset_iUnion (fun j => (F j).vertices) i, c i, ?_, ?_⟩
  · intro x w
    by_cases n : ∃ j, x ∈ ((F j).realPart v).componentsMeeting B
    · have ⟨j, u, b, hb, p⟩ := n
      exact Or.inr (Or.inr ⟨Set.mem_iUnion.mpr ⟨j, u⟩, b, hb, EqvGen.mono (c j) _ _ p⟩)
    have l (j) (le : i ≤ j) :=
      ((a i j le).keep x w).imp_right (fun p => p.resolve_right (fun q => n ⟨j, q⟩))
    by_cases o : ∃ y, (F i).edge x y
    · have ⟨y, e⟩ := o
      have d (j) (le : i ≤ j) : (F j).edge x y ∧ ((F i).real x y ↔ (F j).real x y) := by
        have ⟨z, f, g, s⟩ := (l j le).resolve_left (fun p => p.left.right y e)
        exact (h i).next f e ▸ ⟨g, s⟩
      exact
        Or.inr
          (Or.inl
            ⟨y, e, ⟨i, fun j le => (d j le).left⟩, fun m => ⟨i, fun j le => (d j le).right.mp m⟩,
              fun ⟨j, t⟩ => (d _ (le_max_left ..)).right.mpr (t _ (le_max_right ..))⟩)
    · refine Or.inl ⟨⟨w, fun y e => o ⟨y, e⟩⟩, Set.mem_iUnion.mpr ⟨i, w⟩, ?_⟩
      rintro y ⟨j, p⟩
      exact
        ((l (max i j) (le_max_left ..)).resolve_right (fun ⟨z, e, _⟩ => o ⟨z, e⟩)).right.right y
          (p _ (le_max_right ..))
  · exact
      preservesAccess_limitDiagram F h (fun i j le => (a i j le).realPart_le)
        (fun i j le => (a i j le).preserves) i

private lemma isWarp_limitDiagram {r : VertexRelation V} (h : ∀ i, (F i).IsWarp)
    (c : ∀ a ∈ A, ∀ i x, ¬(F i).edge x a)
    (n : ∀ i j, i ≤ j → ((F i).realPart r).edge ≤ ((F j).realPart r).edge)
    (l : ∀ i j, i ≤ j → preservesAccess r A (F i) (F j)) : (limitDiagram F).IsWarp := by
  have ⟨f, g⟩ := edge_unique_limitDiagram F h
  have s {x y} (e : (limitDiagram F).edge x y) :
    x ∈ (limitDiagram F).vertices ∧ y ∈ (limitDiagram F).vertices := by
    have ⟨i, p⟩ := e
    have m := (h i).incident (p i le_rfl)
    exact ⟨Set.mem_iUnion.mpr ⟨i, m.left⟩, Set.mem_iUnion.mpr ⟨i, m.right⟩⟩
  have o {x y} (a : Acc (limitDiagram F).edge x) (e : (limitDiagram F).edge x y) :
    Acc (limitDiagram F).edge y := .intro y fun _ d => g e d ▸ a
  have b {x y} (a : Acc (limitDiagram F).edge x)
    (p : TransGen ((limitDiagram F).realPart r).edge x y) : Acc (limitDiagram F).edge y := by
    induction p with
    | single e => exact o a e.left
    | tail _ e ih => exact o ih e.left
  refine ⟨s, f, g, ⟨fun y => ?_⟩⟩
  by_cases m : y ∈ (limitDiagram F).vertices
  · have ⟨i, t⟩ := Set.mem_iUnion.mp m
    clear m
    revert t
    induction y using (h i).wellFounded.induction with
    | h y ih =>
      intro t
      constructor
      intro x e
      rcases preservesAccess_limitDiagram F h n l i y t x e with ⟨u, d, eu | walk⟩ |
        ⟨a, ha, walk⟩
      · exact g eu e ▸ ih u d ((h i).incident d).left
      · exact (b (ih u d ((h i).incident d).left) walk).inv e
      · exact (b (.intro a fun z ⟨k, q⟩ => (c a ha k z (q k le_rfl)).elim) walk).inv e
  · exact .intro y fun _ e => (m (s e).right).elim

lemma steps_to_sink_iff_of_eqvGen {D : Diagram V}
    (d : ∀ {x y z}, D.edge x y → D.edge x z → y = z) {x a b} (sx : ∀ z, ¬D.edge x z)
    (e : EqvGen D.edge a b) :
    Relation.ReflTransGen D.edge a x ↔ Relation.ReflTransGen D.edge b x := by
  induction e with
  | rel a b h =>
    constructor
    · intro q
      rcases q.cases_head with rfl | ⟨c, f, r⟩
      · exact (sx _ h).elim
      · exact d f h ▸ r
    · exact fun q => q.head h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

lemma sink_eq_of_eqvGen {D : Diagram V} (a : ∀ {x y z}, D.edge x y → D.edge x z → y = z)
    {x y} (p : EqvGen D.edge x y) (sx : ∀ z, ¬D.edge x z) (b : ∀ z, ¬D.edge y z) : x = y := by
  exact
    ((steps_to_sink_iff_of_eqvGen a sx p).mp .refl).cases_head.resolve_right
        (fun ⟨z, e, _⟩ => b z e) |>.symm

private lemma terminals_limitDiagram_subset_union {k : VertexRelation V} {a : Set V}
    (h : ∀ i, (F i).IsWarp) (c : ∀ i j, i ≤ j → Extension k A B (F i) (F j))
    (g : ∀ i b, b ∈ B → ∀ y, ¬(F i).edge b y) (d : ∀ i, (F i).terminals ⊆ a) :
    (limitDiagram F).terminals ⊆ a ∪ B := by
  intro x l
  have ⟨i, mem⟩ := Set.mem_iUnion.mp l.left
  rcases (extension_limitDiagram F h c i).keep x mem with t | ⟨y, _, e, _⟩ | ⟨_, b, hb, p⟩
  · exact Or.inl (d i t.left)
  · exact (l.right y e).elim
  · have eq :=
      sink_eq_of_eqvGen (D := (limitDiagram F).realPart k)
        (fun e f => (edge_unique_limitDiagram F h).left e.left f.left) p (fun y e =>
          l.right y e.left)
        (fun y e => by
          have ⟨j, q⟩ := e.left
          exact g j b hb y (q j le_rfl))
    exact Or.inr (eq ▸ hb)

lemma source_or_untouched_component_limitDiagram [Nonempty I] {T : Set V} {S : I → Set V}
    {Y : Diagram V} (h : ∀ i, (F i).IsWarp)
    (a :
      ∀ i x,
        x ∈ A →
          x ∈ (F i).sources ∨
            (x ∈ Y.sources ∧
              x ∈ Y.componentsMeeting (S i) ∧ x ∉ Y.componentsMeeting (F i).vertices))
    (d : ∀ x ∈ A, (∀ i, x ∈ Y.componentsMeeting (S i)) → x ∈ Y.componentsMeeting T) :
    ∀ x ∈ A,
      x ∈ (limitDiagram F).sources ∨
        (x ∈ Y.sources ∧
          x ∈ Y.componentsMeeting T ∧ x ∉ Y.componentsMeeting (limitDiagram F).vertices) := by
  intro x f
  have e (i) (m : x ∈ (F i).vertices) : x ∈ (F i).sources := by
    exact (a i x f).resolve_right (fun ⟨u, _, no⟩ => no ⟨u.left, x, m, .refl x⟩)
  by_cases m : x ∈ (limitDiagram F).vertices
  · refine Or.inl ⟨m, ?_⟩
    rintro y ⟨i, p⟩
    exact (e i ((h i).incident (p i le_rfl)).right).right y (p i le_rfl)
  · have c i := (a i x f).resolve_left (fun u => m (Set.mem_iUnion.mpr ⟨i, u.left⟩))
    refine Or.inr ⟨(c (Classical.arbitrary I)).left, d x f (fun i => (c i).right.left), ?_⟩
    rintro ⟨u, b, v, p⟩
    have ⟨i, hi⟩ := Set.mem_iUnion.mp v
    exact (c i).right.right ⟨u, b, hi, p⟩

lemma terminals_subset_and_eq_realPart_limitDiagram {s : VertexRelation V}
    (w : ∀ i, (F i).IsWarp)
    (a : ∀ i j, i ≤ j → ((F i).realPart s).edge ≤ ((F j).realPart s).edge)
    (o : ∀ i b, b ∈ B → ∀ y, ¬(F i).edge b y)
    (g :
      ∀ i x,
        x ∈ ((F i).realPart s).terminals →
          x ∉ B → ∃ j, x ∈ ((F j).realPart s).componentsMeeting B) :
    (limitDiagram F).terminals ⊆ B ∧ limitDiagram F = (limitDiagram F).realPart s := by
  have n (i) : ((F i).realPart s).edge ≤ ((limitDiagram F).realPart s).edge := fun x y e =>
    ⟨⟨i, fun j le => (a i j le x y e).left⟩, ⟨i, fun j le =>
      (a i j le x y e).right.left⟩, e.right.right⟩
  have l (b) (hb : b ∈ B) (y) : ¬(limitDiagram F).edge b y := fun ⟨i, p⟩ =>
    o i b hb y (p i le_rfl)
  have ⟨r, _⟩ := edge_unique_limitDiagram F w
  have k : ((limitDiagram F).realPart s).terminals ⊆ B := by
    intro x t
    by_contra c
    have ⟨i, hi⟩ := Set.mem_iUnion.mp t.left
    have ⟨j, _, b, hb, q⟩ := g i x ⟨hi, fun y e => t.right y (n i x y e)⟩ c
    exact
      c
        ((sink_eq_of_eqvGen (D := (limitDiagram F).realPart s) (fun e f => r e.left f.left)
              (EqvGen.mono (n j) _ _ q) t.right (fun y e => l b hb y e.left)).symm ▸
          hb)
  refine ⟨fun x h => k ⟨h.left, fun y e => h.right y e.left⟩, ?_⟩
  have d {x y} (e : (limitDiagram F).edge x y) : (limitDiagram F).real x y ∧ s x y := by
    by_contra v
    have ⟨i, p⟩ := e
    exact
      l x
        (k
          ⟨Set.mem_iUnion.mpr ⟨i, ((w i).incident (p i le_rfl)).left⟩, fun z ez =>
            v (r ez.left ⟨i, p⟩ ▸ ez.right)⟩)
        y ⟨i, p⟩
  apply congrArg (fun e => Diagram.mk (limitDiagram F).vertices e (limitDiagram F).realSuccessors)
  funext x
  ext y
  exact ⟨fun e => ⟨e, d e⟩, And.left⟩

lemma isBlueprint_limitDiagram [Nonempty I] {Y : Diagram V} {Q o g : VertexRelation V}
    {Z c top : Set V} {T : I → Set V} {κ : Cardinal.{z}} (O : Cardinal.aleph0 ≤ κ)
    (H : #I ≤ κ) (a : ∀ i, IsBlueprint (F i) Y Q o g A B (T i) Z c G κ)
    (s : ∀ i, (F i).terminalsIn (T i) top) (d : ∀ i j, i ≤ j → Extension Q A B (F i) (F j))
    (L : Monotone fun i => roofSet G B (T i))
    (N :
      ∀ x ∈ A,
        (∀ i, x ∈ Y.componentsMeeting (T i)) → x ∈ Y.componentsMeeting (eventualSet T))
    (sink : ∀ i b, b ∈ B → ∀ y, ¬(F i).edge b y) (C : top ⊆ c)
    (v : B ∩ eventualSet T ⊆ top) :
    IsBlueprint (limitDiagram F) Y Q o g A B (eventualSet T) Z c G κ ∧
      (limitDiagram F).terminalsIn (eventualSet T) top ∧
        ∀ i, Extension Q A B (F i) (limitDiagram F) := by
  have w i := (a i).warp
  have ext := extension_limitDiagram F w d
  -- Monotonicity places every earlier roof under the eventual end set.
  have roof :=
    Set.iUnion_subset fun i => (a i).roofed.trans (roof_subset_roof_eventualSet T L i)
  have P {b} (m : b ∈ (limitDiagram F).vertices) (hb : b ∈ B) : b ∈ eventualSet T := by
    have ⟨x, h, t⟩ := roof m b hb .nil
    exact List.mem_singleton.mp h ▸ t
  have K (i) : (F i).terminals ⊆ c := fun x h =>
    ((a i).terminals h).elim id (fun t => C (s i ⟨h, t⟩))
  refine
    ⟨⟨?_, ?_, roof,
        source_or_untouched_component_limitDiagram F w (fun i => (a i).covered) N, ?_, ?_,
        ?_, ?_⟩,
      ?_, ext⟩
  · exact
      isWarp_limitDiagram F w (fun _ ha i _ => (a i).not_edge_of_mem_sources ha)
        (fun i j le => (d i j le).realPart_le) (fun i j le => (d i j le).preserves)
  · rintro x y ⟨i, p⟩
    constructor
    · rintro ⟨j, t⟩
      exact ((a (max i j)).ambient (p _ (le_max_left ..))).left (t _ (le_max_right ..))
    · intro u
      by_contra S
      exact
        u
          ⟨i, fun j le =>
            Classical.byContradiction (fun J => S (((a j).ambient (p j le)).right J))⟩
  · exact Set.iUnion_subset fun i => (a i).inside
  · exact
      (Cardinal.mk_le_mk_of_subset
            (show (limitDiagram F).sources ⊆ (limitDiagram F).vertices from fun _ h =>
              h.left)).trans
        (mk_iUnion_le_of_bounded O H (fun i => (F i).vertices)
          (fun i => (w i).mk_vertices_le_of_mk_sources_le O (a i).small))
  -- Pull an entire ray back to one stage by uniqueness of its forward edges.
  · intro r px
    have ⟨i, h⟩ :=
      (show
        ∃ i,
          ∀ n,
            (F i).edge (r n) (r (n + 1)) ∧
              ((F i).real (r n) (r (n + 1)) ↔ (limitDiagram F).real (r n) (r (n + 1)))
        from by
        have ⟨i, hi⟩ := px 0
        have ext := extension_limitDiagram F w d i
        have ⟨g, _⟩ := edge_unique_limitDiagram F w
        have d (n) (u : r n ∈ (F i).vertices) :
          (F i).edge (r n) (r (n + 1)) ∧
            ((F i).real (r n) (r (n + 1)) ↔ (limitDiagram F).real (r n) (r (n + 1))) := by
          rcases ext.keep _ u with t | ⟨z, e, f, tag⟩ | ⟨_, b, hb, p⟩
          · exact (t.right.right _ (px n)).elim
          · exact g f (px n) ▸ ⟨e, tag⟩
          · have c (y) : ¬(limitDiagram F).edge b y := fun ⟨j, q⟩ =>
              sink j b hb y (q j le_rfl)
            have o := EqvGen.mono (fun _ _ e => e.left) _ _ p
            have mem {z} (q : Relation.ReflTransGen (limitDiagram F).edge (r n) z) :
              z ∈ Set.range r := by
              induction q with
              | refl => exact ⟨n, rfl⟩
              | tail _ e ih =>
                obtain ⟨m, rfl⟩ := ih
                exact ⟨m + 1, g (px m) e⟩
            have ⟨m, em⟩ := mem ((steps_to_sink_iff_of_eqvGen g c o).mpr .refl)
            exact (c _ (em ▸ px m)).elim
        refine ⟨i, fun n => d n ?_⟩
        induction n with
        | zero => exact ((w i).incident (hi i le_rfl)).left
        | succ n ih => exact ((w i).incident (d n ih).left).right)
    intro n
    have ⟨k, U, g, M⟩ := (a i).rays r (fun k => (h k).left) n
    exact ⟨k, U, g, fun t => M ((h k).right.mpr t)⟩
  · intro x R
    exact (terminals_limitDiagram_subset_union F w d sink K R).imp_right (P R.left)
  -- Compare a terminal at a stage past both its appearance and its eventual membership.
  · rintro x ⟨R, ht⟩
    have ⟨j, E⟩ := Set.mem_iUnion.mp R.left
    have ⟨k, z⟩ := ht
    let i := max j k
    rcases (ext i).keep x ((d j i (le_max_left ..)).vertices_subset E) with Aa |
      ⟨y, _, e, _⟩ | ⟨_, b, hb, px⟩
    · exact s i ⟨Aa.left, z i (le_max_right ..)⟩
    · exact (R.right y e).elim
    · exact
        v
          ⟨(sink_eq_of_eqvGen (D := (limitDiagram F).realPart Q)
                  (fun e f => (edge_unique_limitDiagram F w).left e.left f.left) px
                  (fun y e => R.right y e.left)
                  (fun y e => by
                    have ⟨l, q⟩ := e.left
                    exact sink l b hb y (q l le_rfl))).symm ▸
              hb,
            k, z⟩
end Diagram
open Order in
lemma exists_small_closed_set_at_club_point {I : Type z} [LinearOrder I] [WellFoundedLT I]
    [NoMaxOrder I] {κ : Cardinal.{z}} (e : Cardinal.aleph0 ≤ κ) (l : κ < cof I) {C : Set I}
    (q : IsClub C) (α : I) (p : V → I) (H : I → Set V) (D : ∀ i, #(H i) ≤ κ)
    (E :
      ∀ (f : ℕ → I) β,
        (∀ n, f n ∈ C) → StrictMono f → IsLUB (Set.range f) β → H β ⊆ ⋃ n, H (f n))
    (r : V → V → Set V) (z : ∀ u v, #(r u v) ≤ κ) (o : Set V) (B : #o ≤ κ) :
    ∃ β ∈ C,
      α < β ∧
        ∃ X : Set V,
          o ⊆ X ∧ #X ≤ κ ∧ H β ⊆ X ∧ (∀ x ∈ X, p x < β) ∧ ∀ u ∈ X, ∀ v ∈ X, r u v ⊆ X := by
  have : Nonempty I := ⟨α⟩
  let := WellFoundedLT.toOrderBot I
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot I
  let c := C × { s : Set V // #s ≤ κ }
  -- Choose a later club point above the ranks, then close under one application of r.
  have next (s : c) :
    ∃ t : c,
      s.fst.val < t.fst.val ∧
        (∀ x ∈ s.snd.val, p x < t.fst.val) ∧
          s.snd.val ⊆ t.snd.val ∧ H s.fst.val ⊆ t.snd.val ∧ ∀ u ∈ s.snd.val,
            ∀ v ∈ s.snd.val, r u v ⊆ t.snd.val := by
    let f (x : s.snd.val) := p x.val
    have P : ¬IsCofinal (Set.range f) := fun h =>
      (Order.cof_le h).not_gt (Cardinal.mk_range_le.trans_lt (s.snd.property.trans_lt l))
    have ⟨b, A⟩ := not_isCofinal_iff.mp P
    have ⟨a, ha⟩ := exists_gt s.fst.val
    have ⟨j, N, le⟩ := q.isCofinal (max b a)
    let F := ⋃ u : s.snd.val, ⋃ v : s.snd.val, r u.val v.val
    have O :=
      mk_iUnion_le_of_bounded e s.snd.property _ fun u =>
        mk_iUnion_le_of_bounded e s.snd.property _ fun v => z u v
    refine
      ⟨(⟨j, N⟩, ⟨_, mk_union_le_of_bounded e (mk_union_le_of_bounded e s.snd.property (D _)) O⟩),
        ha.trans_le ((le_max_right ..).trans le), fun x J =>
        (A _ ⟨⟨x, J⟩, rfl⟩).trans_le ((le_max_left ..).trans le), fun _ h =>
        Or.inl (Or.inl h), fun _ h => Or.inl (Or.inr h), ?_⟩
    exact fun u L v K _ h =>
      Or.inr (Set.mem_iUnion.mpr ⟨⟨u, L⟩, Set.mem_iUnion.mpr ⟨⟨v, K⟩, h⟩⟩)
  have ⟨a, ha⟩ := exists_gt α
  have ⟨j, N, le⟩ := q.isCofinal a
  -- Iterate countably often so each pair enters a common stage before closure.
  let g : ℕ → c := Nat.rec (⟨⟨j, N⟩, ⟨o, B⟩⟩ : c) (fun _ s => (next s).choose)
  let f (n : ℕ) := (g n).fst.val
  let X (n : ℕ) := (g n).snd.val
  have d n := (next (g n)).choose_spec
  have y : Monotone X := monotone_nat_of_le_succ fun n => by
    obtain ⟨_, _, grows, _, _⟩ := d n
    exact grows
  -- Cofinality bounds the supremum and closedness keeps it in the club.
  let β := sSup (Set.range f)
  have w :=
    isLUB_csSup (Set.range_nonempty f)
      (.of_not_isCofinal fun h =>
        (Order.cof_le h).not_gt
          ((Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range f)).trans_lt
            (e.trans_lt l)))
  refine
    ⟨β,
      q.isLUB_mem
        (by
          rintro _ ⟨n, rfl⟩
          exact (g n).fst.property)
        (Set.range_nonempty f) w,
      (ha.trans_le le).trans_le (w.left ⟨0, rfl⟩), _, Set.subset_iUnion X 0,
      mk_iUnion_nat_le_of_bounded e X (fun n => (g n).snd.property), ?_, ?_, ?_⟩
  · exact
      (E f β (fun n => (g n).fst.property) (strictMono_nat_of_lt_succ fun n => (d n).left) w).trans
        (Set.iUnion_subset fun n => by
          obtain ⟨_, _, _, stage, _⟩ := d n
          exact stage.trans (Set.subset_iUnion X (n + 1)))
  · rintro x J
    have ⟨n, M⟩ := Set.mem_iUnion.mp J
    exact ((d n).right.left x M).trans_le (w.left ⟨n + 1, rfl⟩)
  · intro u L v K
    have ⟨n, M⟩ := Set.mem_iUnion.mp L
    have ⟨m, Q⟩ := Set.mem_iUnion.mp K
    obtain ⟨_, _, _, _, close⟩ := d (max n m)
    exact (close u (y (le_max_left ..) M) v (y (le_max_right ..) Q)).trans
      (Set.subset_iUnion X (max n m + 1))
end

end CardinalInduction
end Web
end PaperLib.Menger
end

end
