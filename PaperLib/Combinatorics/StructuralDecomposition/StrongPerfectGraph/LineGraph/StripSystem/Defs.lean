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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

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
* `RungChoice`: a choice of one rung for every edge of `J`
* `FormsLineGraph`: a choice of rungs that forms a line graph
* `NondegenerateStripSystem`: strip systems with a nondegenerate choice of rungs
* `stripSystemVertices`: the vertex set of a strip system
* `stripSystemNuv`: the set `N u ∩ S u v`
* `SaturatesStripSystem`: saturating sets
* `MajorForStripSystem`: major vertices
* `LocalForStripSystem`: local sets
* `Enlarges`: one strip system enlarges another
* `MaximalStripSystem`: maximal strip systems

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- For an edge `uv` of `J`, the list `R` is a `uv`-rung: a path of `G` inside `S u v` whose first
vertex is its only vertex in `N u` and whose last vertex is its only vertex in `N v`. -/
structure IsUVRung {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V)
    (N : U → Set V) (u v : U) (R : List V) : Prop where
  /-- The vertices `u` and `v` are the ends of an edge of `J`. -/
  adj : J.Adj u v
  /-- The rung lies in the strip of `uv`. -/
  mem_strip : ∀ x ∈ R, x ∈ S u v
  /-- The rung is a path. Its first vertex is its only vertex in `N u`, and its last vertex is its
  only vertex in `N v`. -/
  exists_isPathFrom : ∃ s t : V, IsPathFrom G R s t ∧ (∀ x ∈ R, (x ∈ N u ↔ x = s)) ∧
    ∀ x ∈ R, (x ∈ N v ↔ x = t)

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

/-- The map `R` chooses one rung for every edge of `J`: the list `R u v` is a `uv`-rung, and the
list for the reversed edge `vu` is the reverse of `R u v`. -/
structure RungChoice {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V)
    (N : U → Set V) (R : U → U → List V) : Prop where
  /-- The list `R u v` is a `uv`-rung. -/
  isUVRung : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)
  /-- The list `R v u` is the reverse of `R u v`. -/
  reverse : ∀ u v : U, J.Adj u v → R v u = (R u v).reverse

/-- The choice of rungs `R` forms the line graph of `H`: each `R u v` is a `uv`-rung, and together
with the union of the vertex sets of the chosen rungs, `H` gives an appearance of `J` in `G`. -/
structure FormsLineGraph {V U W : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (R : U → U → List V) (H : SimpleGraph W) : Prop where
  /-- The list `R u v` is a `uv`-rung. -/
  isUVRung : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v)
  /-- The graph `H` and the vertices on the rungs give an appearance of `J`. -/
  isAppearance : IsAppearance G J H (rungUnion J R)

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

/-- `(S', N')` enlarges `(S, N)`: every vertex of `(S, N)` is a vertex of `(S', N')`, for every edge
`uv` of `J` the strip `S'_{uv}` meets the vertex set of `(S, N)` exactly in `S_{uv}`, and `N_v ⊆
N'_v` for every vertex `v`. The relation is not strict. -/
structure Enlarges {V U : Type*} (J : SimpleGraph U) (S : U → U → Set V) (N : U → Set V)
    (S' : U → U → Set V) (N' : U → Set V) : Prop where
  /-- Every vertex of `(S, N)` is a vertex of `(S', N')`. -/
  subset : stripSystemVertices J S ⊆ stripSystemVertices J S'
  /-- The strip `S' u v` meets the vertex set of `(S, N)` in `S u v`. -/
  strip_inter : ∀ u v : U, J.Adj u v → S' u v ∩ stripSystemVertices J S = S u v
  /-- The set `N v` lies in `N' v`. -/
  N_subset : ∀ v : U, N v ⊆ N' v

/-- The strip system `(S, N)` is maximal: every `J`-strip system that enlarges it has the same
vertex set. Being a strip system is not part of this condition. -/
@[expose] def MaximalStripSystem {V U : Type*} (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) : Prop :=
  ∀ (S' : U → U → Set V) (N' : U → Set V), IsJStripSystem G J S' N' → Enlarges J S N S' N' →
    stripSystemVertices J S = stripSystemVertices J S'

/-! ### Examples

In all examples `J` is the path `0, 1, 2` and `G` is a complete graph on three vertices. -/

section Examples

/-- The path `0, 1, 2`. -/
private def pathWitness : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ [(0, 1), (1, 2)]

private instance : DecidableRel pathWitness.Adj := fun x y => by
  unfold pathWitness; infer_instance

/-- The strip of the edge `01` is `X`, and the strip of the edge `12` is `{1}`. -/
private def stripWitness (X : Set (Fin 3)) (u v : Fin 3) : Set (Fin 3) :=
  if u = 2 ∨ v = 2 then {1} else X

/-- The sets at `0`, `1` and `2` are `X`, `X ∪ {1}` and `{1}`. -/
private def endWitness (X : Set (Fin 3)) : Fin 3 → Set (Fin 3) := ![X, X ∪ {1}, {1}]

/-- The rung of the edge `01` is `[0]`, and the rung of the edge `12` is `[1]`. -/
private def rungWitness (u v : Fin 3) : List (Fin 3) := [if u = 2 ∨ v = 2 then 1 else 0]

private theorem stripWitness_subset {X : Set (Fin 3)} {u v : Fin 3} (huv : pathWitness.Adj u v) :
    stripWitness X u v ⊆ endWitness X u ∩ endWitness X v := by
  fin_cases u <;> fin_cases v <;> first
    | exact absurd huv (by decide)
    | simp [stripWitness, endWitness]

/-- Every vertex of a strip is a rung of length zero. -/
private theorem isUVRung_witness {X : Set (Fin 3)} {u v x : Fin 3} (huv : pathWitness.Adj u v)
    (hx : x ∈ stripWitness X u v) :
    IsUVRung ⊤ pathWitness (stripWitness X) (endWitness X) u v [x] := by
  have h := stripWitness_subset huv hx
  refine ⟨huv, by simpa using hx, x, x, isPathFrom_singleton _ x, ?_, ?_⟩ <;> simp [h.1, h.2]

private theorem disjoint_witness {X : Set (Fin 3)} (h1 : 1 ∉ X) {u v w x : Fin 3}
    (huv : pathWitness.Adj u v) (hwx : pathWitness.Adj w x) (hne : s(u, v) ≠ s(w, x)) :
    Disjoint (stripWitness X u v) (stripWitness X w x) := by
  have h : (u = 2 ∨ v = 2) ↔ ¬ (w = 2 ∨ x = 2) := by decide +revert
  by_cases hwx' : w = 2 ∨ x = 2 <;> simp [stripWitness, h, hwx', h1]

/-- If `X` contains `0` and does not contain `1`, then these sets form a strip system. The path `J`
has no cycle, so there is no condition on the parity of the lengths. -/
private theorem isJStripSystem_witness {X : Set (Fin 3)} (h0 : 0 ∈ X) (h1 : 1 ∉ X) :
    IsJStripSystem ⊤ pathWitness (stripWitness X) (endWitness X) where
  symm u v _ := by simp only [stripWitness, or_comm]
  disjoint u v w x huv hwx hne := disjoint_witness h1 huv hwx hne
  subset_iUnion u y hy := by
    simp only [Set.mem_iUnion, exists_prop]
    fin_cases u
    · exact ⟨1, by decide, hy⟩
    · exact hy.elim (fun h => ⟨0, by decide, h⟩) fun h => ⟨2, by decide, h⟩
    · exact ⟨1, by decide, hy⟩
  exists_rung u v huv y hy := ⟨[y], isUVRung_witness huv hy, by simp⟩
  anticomplete u v w x _ _ hnd := absurd hnd.length_le_card (by simp)
  common_end u v w huv huw hvw := ⟨fun a ha b hb => (disjoint_witness h1 huv huw
    fun h => hvw (Sym2.congr_right.mp h)).ne_of_mem ha.2 hb.2,
    fun a ha b hb _ => ⟨(stripWitness_subset huv ha).1, (stripWitness_subset huw hb).1⟩⟩
  exists_special_rungs := ⟨rungWitness,
    fun u v huv => isUVRung_witness huv (by unfold stripWitness; split_ifs <;> simp [h0]),
    fun c hc hnd hadj => by
      have := hnd.length_le_card
      match c with
      | [a, b, c] =>
        have h := hadj (a, b) (by simp)
        have h' := hadj (b, c) (by simp)
        have h'' := hadj (c, a) (by simp)
        decide +revert⟩

/-- In the complete graph on `0, 1, 2`, the strips `{0}` and `{1}` form a strip system for the path
`J`. -/
example : IsJStripSystem ⊤ pathWitness (stripWitness {0}) (endWitness {0}) :=
  isJStripSystem_witness rfl (by simp)

/-- The vertices of the strip system are the vertices of `X` and the vertex `1`. -/
private theorem stripSystemVertices_witness (X : Set (Fin 3)) :
    stripSystemVertices pathWitness (stripWitness X) = X ∪ {1} := by
  ext x
  simp only [stripSystemVertices, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨u, v, -, hx⟩
    unfold stripWitness at hx
    split_ifs at hx
    exacts [Or.inr hx, Or.inl hx]
  · rintro (hx | hx)
    exacts [⟨0, 1, by decide, hx⟩, ⟨1, 2, by decide, hx⟩]

private theorem rungChoice_witness :
    RungChoice ⊤ pathWitness (stripWitness {0}) (endWitness {0}) rungWitness where
  isUVRung u v huv := isUVRung_witness huv (by unfold stripWitness; split_ifs <;> simp)
  reverse u v _ := by simp only [rungWitness, or_comm, List.reverse_singleton]

/-- The two rungs form the line graph of `J` itself, which has two adjacent vertices. -/
private theorem formsLineGraph_witness : FormsLineGraph ⊤ pathWitness (stripWitness {0})
    (endWitness {0}) rungWitness pathWitness := by
  refine ⟨rungChoice_witness.isUVRung, ⟨⟨isSubdivision_self _,
    ⟨SimpleGraph.Coloring.mk ![0, 1, 0] (by decide)⟩⟩, ?_⟩⟩
  have hK : rungUnion pathWitness rungWitness = {0, 1} := by
    ext x
    rw [mem_rungUnion]
    decide +revert
  have hadj : ∀ e f : pathWitness.edgeSet, pathWitness.lineGraph.Adj e f ↔ e ≠ f := by
    simp only [SimpleGraph.lineGraph_adj_iff_exists]
    decide
  rw [hK]
  exact ⟨Fintype.equivOfCardEq (by decide), by simp [hadj]⟩

/-- The strip system with the strips `{0}` and `{1}` is nondegenerate. The rungs form the line graph
of `J` itself, and `J` has too few vertices to be `K₄` or `K₃,₃`. -/
example : NondegenerateStripSystem ⊤ pathWitness (stripWitness {0}) (endWitness {0}) := by
  refine ⟨3, _, _, formsLineGraph_witness, ?_⟩
  rintro (⟨⟨e⟩, -⟩ | ⟨-, ⟨e⟩, -⟩) <;> simpa using Fintype.card_congr e.toEquiv

/-- For the strips `{0}` and `{1}`, the set `{1}` contains the whole strip of the edge `12` of `J`.
So at each vertex of `J` it can only miss a vertex in the strip of the edge `01`. -/
example : SaturatesStripSystem pathWitness (stripWitness {0}) (endWitness {0}) {1} := by
  have h : ∀ u v, ¬ stripSystemNuv (stripWitness {0}) (endWitness {0}) u v ⊆ {1} →
      ¬ (u = 2 ∨ v = 2) := fun u v h huv =>
    h (Set.inter_subset_right.trans (ite_eq_left huv : stripWitness {0} u v = _).subset)
  exact fun u v hv w hw =>
    (by decide : ∀ u v w : Fin 3, pathWitness.Adj u v → pathWitness.Adj u w → ¬ (u = 2 ∨ v = 2) →
      ¬ (u = 2 ∨ w = 2) → v = w) u v w hv.1 hw.1 (h u v hv.2) (h u w hw.2)

/-- The vertex `2` is adjacent to both vertices of the strip system with the strips `{0}` and `{1}`,
so it is major for this system. -/
example : MajorForStripSystem ⊤ pathWitness (stripWitness {0}) (endWitness {0}) 2 := by
  rw [MajorForStripSystem, stripSystemVertices_witness]
  refine ⟨by simp, fun u v hv => absurd (fun x hx => ?_) hv.2⟩
  have hxX : x ∈ ({0} ∪ {1} : Set (Fin 3)) :=
    stripSystemVertices_witness {0} ▸ Set.mem_iUnion₂.mpr ⟨u, v, Set.mem_iUnion.mpr ⟨hv.1, hx.2⟩⟩
  exact ⟨by rintro rfl; simp at hxX, hxX⟩

/-- For the strips `{0}` and `{1}`, the set `{0, 1}` is the set `N 1` of the strip system, so it is
local. -/
example : LocalForStripSystem pathWitness (stripWitness {0}) (endWitness {0}) {0, 1} :=
  Or.inl ⟨1, subset_rfl⟩

/-- The strip `{0}` can be enlarged to `{0, 2}`. -/
example : Enlarges pathWitness (stripWitness {0}) (endWitness {0}) (stripWitness {0, 2})
    (endWitness {0, 2}) where
  subset := by
    simp only [stripSystemVertices_witness]
    exact Set.union_subset_union_left _ (by simp)
  strip_inter u v _ := by
    rw [stripSystemVertices_witness]
    unfold stripWitness
    split_ifs <;> ext x <;> decide +revert
  N_subset v := by
    fin_cases v
    exacts [by simp [endWitness], Set.union_subset_union_left _ (by simp), subset_rfl]

/-- The strip system with the strips `{0, 2}` and `{1}` contains all vertices of `G`, so it is
maximal. -/
example : MaximalStripSystem ⊤ pathWitness (stripWitness {0, 2}) (endWitness {0, 2}) := by
  have h : stripSystemVertices pathWitness (stripWitness {0, 2}) = Set.univ := by
    rw [stripSystemVertices_witness]
    exact Set.eq_univ_of_forall (by decide)
  exact fun S' N' _ hE => hE.subset.antisymm (h ▸ Set.subset_univ _)

end Examples

end PaperLib.PerfectGraph
