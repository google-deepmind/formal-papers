/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Strip systems

Let `J` be a 3-connected graph. A `J`-strip system in `G` gathers, for each edge `uv` of `J`, all
the alternative rungs joining the two ends into one strip `S u v`, and it has a set `N u` for each
vertex `u` of `J`. Choosing one rung for each edge gives an appearance of `J`, so a strip system
generalizes an appearance of `J` as a line graph. This file defines strip systems, their rungs and
vertex sets, the line graphs formed by choices of rungs, and saturating sets, major vertices, local
sets and maximal strip systems.

## Main definitions

* `IsUVRung`: `uv`-rungs
* `IsJStripSystem`: `J`-strip systems
* `FormsLineGraph`: a choice of rungs that forms a line graph
* `NondegenerateStripSystem`: strip systems with a nondegenerate choice of rungs
* `stripSystemVertices`: the vertex set of a strip system
* `stripSystemNuv`: the set `N u ∩ S u v`
* `SaturatesStripSystem`: saturating sets
* `MajorForStripSystem`: major vertices
* `LocalForStripSystem`: local sets
* `MaximalStripSystem`: maximal strip systems
* `IsStripOfStripSystem`: the strips of a strip system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- For an edge `uv` of `J`, the list `R` is a `uv`-rung: a path of `G` inside `S u v` whose first
vertex is its only vertex in `N u` and whose last vertex is its only vertex in `N v`. -/
@[expose] def IsUVRung {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (u v : U) (R : List V) : Prop :=
  J.Adj u v ∧
    ∃ s t : V, IsPathFrom G R s t ∧
      (∀ x ∈ R, x ∈ S u v) ∧
      (∀ x ∈ R, (x ∈ N u ↔ x = s)) ∧
      (∀ x ∈ R, (x ∈ N v ↔ x = t))

/-- The pair `(S, N)` is a `J`-strip system in `G`. Each edge `uv` of `J` has a strip `S u v = S v
u`, and strips of distinct edges are disjoint. Each `N u` lies in the union of the strips at `u`,
and every vertex of `S u v` lies on a `uv`-rung. Strips of two edges with no common end are
anticomplete. For edges `uv` and `uw` with `v ≠ w`, the sets `N u ∩ S u v` and `N u ∩ S u w` are
complete to each other, and there are no other edges between the two strips. Finally, for some
choice of one rung for each edge, the total length of the rungs along any cycle of `J` has the same
parity as the length of the cycle. -/
structure IsJStripSystem {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) : Prop where
  /-- The strip of an edge does not depend on the order of its ends. -/
  symm : ∀ u v : U, J.Adj u v → S u v = S v u
  /-- Strips of distinct edges are disjoint. -/
  disjoint : ∀ u v w x : U, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) →
    Disjoint (S u v) (S w x)
  /-- Each `N u` lies in the union of the strips at `u`. -/
  subset_iUnion : ∀ u : U, N u ⊆ ⋃ (v : U) (_ : J.Adj u v), S u v
  /-- Every vertex of a strip `S u v` lies on a `uv`-rung. -/
  exists_rung : ∀ u v : U, J.Adj u v → ∀ x ∈ S u v, ∃ R : List V, IsUVRung G J S N u v R ∧ x ∈ R
  /-- Strips of two edges with four distinct ends are anticomplete. -/
  anticomplete : ∀ u v w x : U, J.Adj u v → J.Adj w x → [u, v, w, x].Nodup →
    G.IsAntiCompleteBetween (S u v) (S w x)
  /-- For edges `uv` and `uw` with `v ≠ w`, the sets `N u ∩ S u v` and `N u ∩ S u w` are complete
  to each other, and every other edge between the two strips joins two vertices of `N u`. -/
  common_end : ∀ u v w : U, J.Adj u v → J.Adj u w → v ≠ w →
    (G.IsCompleteBetween (N u ∩ S u v) (N u ∩ S u w) ∧
      ∀ a ∈ S u v, ∀ b ∈ S u w, G.Adj a b → (a ∈ N u ∧ b ∈ N u))
  /-- Some choice of one rung per edge has, along every cycle of `J`, total rung length of the same
  parity as the length of the cycle. -/
  exists_special_rungs : ∃ R : U → U → List V,
    (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
    ∀ c : List U, 3 ≤ c.length → c.Nodup →
      (∀ p ∈ c.zip (c.rotate 1), J.Adj p.1 p.2) →
      ((c.zip (c.rotate 1)).map (fun p => pathLength (R p.1 p.2))).sum ≡ c.length [MOD 2]

/-- The one-edge path `[u, v]` on `Fin 2` is a `uv`-rung of the one-edge strip system below. -/
private theorem isUVRung_fin_two {u v : Fin 2} (huv : (⊤ : SimpleGraph (Fin 2)).Adj u v) :
    IsUVRung (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) (fun _ _ => Set.univ)
      (fun w => {w}) u v [u, v] := by
  have hne : u ≠ v := huv
  refine ⟨huv, u, v, ⟨⟨List.cons_ne_nil _ _, by simp [hne], ?_⟩, rfl, rfl⟩,
    fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro i j hi hj
    have hne' : v ≠ u := hne.symm
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp_all
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp_all

/-- A strip system for the graph with one edge. Both `G` and `J` are the edge on `Fin 2`, the strip
is everything, and the end set of each vertex is that vertex. This is the simplest case: the
conditions on two different edges hold because `J` has only one edge. -/
example : IsJStripSystem (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))
    (fun _ _ => Set.univ) (fun w => {w}) where
  symm _ _ _ := rfl
  disjoint u v w x huv hwx hne := by
    have h1 : u ≠ v := huv
    have h2 : w ≠ x := hwx
    exfalso
    apply hne
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;> simp_all
  subset_iUnion u y hy := by
    simp only [Set.mem_iUnion, Set.mem_univ, exists_prop, and_true]
    exact ⟨u + 1, by fin_cases u <;> decide⟩
  exists_rung u v huv y _ := ⟨[u, v], isUVRung_fin_two huv, by
    have h1 : u ≠ v := huv
    fin_cases u <;> fin_cases v <;> fin_cases y <;> simp_all⟩
  anticomplete u v w x _ _ hnd := by
    have := hnd.length_le_card
    simp at this
  common_end u v w huv huw hvw := by
    have h1 : u ≠ v := huv
    have h2 : u ≠ w := huw
    exfalso
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all
  exists_special_rungs := ⟨fun u v => [u, v], fun _ _ huv => isUVRung_fin_two huv,
    fun c hc hnd _ => by
      have := hnd.length_le_card
      simp only [Fintype.card_fin] at this
      omega⟩

/-- The choice of rungs `R` forms the line graph of `H`: each `R u v` is a `uv`-rung, and together
with the union of the vertex sets of the chosen rungs, `H` gives an appearance of `J` in `G`. -/
@[expose] def FormsLineGraph {V U W : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (R : U → U → List V) (H : SimpleGraph W) : Prop :=
  (∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)) ∧
    IsAppearance G J H (⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v})

/-- The strip system is nondegenerate: some choice of rungs forms the line graph of a graph `H` that
gives a nondegenerate appearance of `J`. -/
@[expose] def NondegenerateStripSystem {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V),
    FormsLineGraph G J S N R H ∧ NondegenerateAppearance J H

/-- The vertex set of the strip system: the union of the strips `S u v` over the edges `uv` of `J`.
-/
@[expose] def stripSystemVertices {V U : Type*} (J : SimpleGraph U) (S : U → U → Set V) : Set V :=
  ⋃ (u : U) (v : U) (_ : J.Adj u v), S u v

/-- The set `N u ∩ S u v`. It depends on the order of `u` and `v`. -/
@[expose] def stripSystemNuv {V U : Type*} (S : U → U → Set V) (N : U → Set V) (u v : U) : Set V :=
  N u ∩ S u v

/-- The set `X` saturates the strip system: for every vertex `u` of `J`, at most one neighbour `v`
of `u` has `N u ∩ S u v` not contained in `X`. -/
@[expose]
def SaturatesStripSystem {V U : Type*} (J : SimpleGraph U) (S : U → U → Set V) (N : U → Set V)
    (X : Set V) : Prop :=
  ∀ u : U, {v : U | J.Adj u v ∧ ¬ (stripSystemNuv S N u v ⊆ X)}.Subsingleton

/-- The vertex `y` is major for the strip system: it lies outside the vertex set of the system, and
its neighbours in that set saturate the system. -/
@[expose] def MajorForStripSystem {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (y : V) : Prop :=
  y ∉ stripSystemVertices J S ∧
    SaturatesStripSystem J S N (G.neighborSet y ∩ stripSystemVertices J S)

/-- The set `X` is local for the strip system: it lies inside some `N v`, or inside the strip `S u
v` of some edge `uv` of `J`. -/
@[expose]
def LocalForStripSystem {V U : Type*} (J : SimpleGraph U) (S : U → U → Set V) (N : U → Set V)
    (X : Set V) : Prop :=
  (∃ v : U, X ⊆ N v) ∨ (∃ u v : U, J.Adj u v ∧ X ⊆ S u v)

/-- The strip system `(S, N)` is maximal: no `J`-strip system `(S', N')` has a strictly larger
vertex set while meeting the old vertex set in `S u v` on each strip and having `N v ⊆ N' v` for
each vertex `v`. Being a strip system is not part of this condition. -/
@[expose] def MaximalStripSystem {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) : Prop :=
  ¬ ∃ (S' : U → U → Set V) (N' : U → Set V),
      IsJStripSystem G J S' N' ∧
      stripSystemVertices J S ⊂ stripSystemVertices J S' ∧
      (∀ u v : U, J.Adj u v → S' u v ∩ stripSystemVertices J S = S u v) ∧
      (∀ v : U, N v ⊆ N' v)

/-- The set `T` is a strip of the strip system: it equals `S u v` for some edge `uv` of `J`. -/
@[expose]
def IsStripOfStripSystem {V U : Type*} (J : SimpleGraph U) (S : U → U → Set V) (T : Set V) :
    Prop :=
  ∃ u v : U, J.Adj u v ∧ T = S u v

end PaperLib.PerfectGraph

