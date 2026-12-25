/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import Mathlib.Tactic.TypeStar

/-!
# Covering subpaths

Let `(X, Y, P)` be a pseudowheel and let `F` be a set of vertices outside it. The main lemma on
optimal pseudowheels says that the neighbours of `F` on `P` lie on a subpath of `P` whose internal
vertices are not `Y`-complete. If some vertex of `F` is `X`-complete, then this subpath also
contains the last vertex of `P`, or it is only the first vertex. This file defines such subpaths by
the positions of their ends, and it describes the sets `F` that do not have one.

## Main definitions

* `HasCoveringSubpath`: the neighbours of a set have a covering subpath
* `IsAttachingSet`: connected sets outside a pseudowheel without `Y`-complete vertices
* `IsMinimalUncoveredSet`: smallest attaching sets without a covering subpath

## Main results

* `HasCoveringSubpath.le_of_lt`, `HasCoveringSubpath.eq_zero_or_le`: positions of the neighbours of
  a set with a covering subpath
* `exists_adj_of_not_hasCoveringSubpath`: the neighbours of a set without a covering subpath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statements 18.5 and 18.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P : List V} {F : Set V}

/-- There is a subpath of `P`, from position `a` to position `b`, that contains all neighbours of
`F` in `P` and has no `Y`-complete internal vertex. If some vertex of `F` is `X`-complete, then the
subpath is only the first vertex of `P` or it ends at the last vertex of `P`. -/
@[expose] def HasCoveringSubpath (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V) :
    Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b < P.length ∧
    (∀ f ∈ F, ∀ t ∈ positions P (G.Adj f), a ≤ t ∧ t ≤ b) ∧
    (∀ t ∈ positions P (VertexComplete G · Y), t ≤ a ∨ b ≤ t) ∧
    ((∃ f ∈ F, VertexComplete G f X) → a = 0 ∧ b = 0 ∨ b = P.length - 1)

/-- The set `F` is connected and is disjoint from `X`, `Y` and `P`, and no vertex of `F` is
`Y`-complete. -/
structure IsAttachingSet (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V) : Prop where
  /-- The set `F` is disjoint from `X` and `Y`. -/
  notMem_sets : ∀ f ∈ F, f ∉ X ∧ f ∉ Y
  /-- No vertex of `F` is on `P`. -/
  notMem_path : ∀ f ∈ F, f ∉ P
  /-- The set `F` is connected. -/
  connectedSet : ConnectedSet G F
  /-- No vertex of `F` is `Y`-complete. -/
  not_vertexComplete : ∀ f ∈ F, ¬ VertexComplete G f Y

/-- A vertex outside `X`, `Y` and `P` that is not `Y`-complete is an attaching set. -/
theorem isAttachingSet_singleton {v : V} (hvX : v ∉ X) (hvY : v ∉ Y) (hvP : v ∉ P)
    (hv : ¬ VertexComplete G v Y) : IsAttachingSet G X Y P {v} where
  notMem_sets := by rintro _ rfl; exact ⟨hvX, hvY⟩
  notMem_path := by rintro _ rfl; exact hvP
  connectedSet := connectedSet_singleton G v
  not_vertexComplete := by rintro _ rfl; exact hv

/-- The set `F` is an attaching set without a covering subpath, and every attaching set with fewer
vertices has a covering subpath. This is meant for finite graphs, since `Set.ncard` is `0` for an
infinite set. -/
structure IsMinimalUncoveredSet (G : SimpleGraph V) (X Y : Set V) (P : List V) (F : Set V) : Prop
    extends IsAttachingSet G X Y P F where
  /-- The set `F` has no covering subpath. -/
  not_hasCoveringSubpath : ¬ HasCoveringSubpath G X Y P F
  /-- Every smaller attaching set has a covering subpath. -/
  hasCoveringSubpath_of_lt : ∀ F' : Set V, IsAttachingSet G X Y P F' → F'.ncard < F.ncard →
    HasCoveringSubpath G X Y P F'

/-- If some attaching set has no covering subpath, then there is a smallest such set. -/
theorem IsAttachingSet.exists_isMinimalUncoveredSet (hF : IsAttachingSet G X Y P F)
    (hne : ¬ HasCoveringSubpath G X Y P F) : ∃ F₀ : Set V, IsMinimalUncoveredSet G X Y P F₀ := by
  obtain ⟨F₀, ⟨hF₀, hne₀⟩, hmin⟩ := exists_min_nat
    (fun F => IsAttachingSet G X Y P F ∧ ¬ HasCoveringSubpath G X Y P F) Set.ncard ⟨F, hF, hne⟩
  refine ⟨F₀, hF₀, hne₀, fun F' hF' hlt => ?_⟩
  by_contra hno
  exact (hmin F' ⟨hF', hno⟩).not_gt hlt

/-- Let `F` have no covering subpath in the nonempty list `P`. Then some `Y`-complete vertex of `P`
is at a position `s` after the position of a neighbour of `F`. Also, `F` has a neighbour after
position `s`, or some vertex of `F` is `X`-complete and `F` has a neighbour other than the first
vertex of `P`. -/
theorem exists_adj_of_not_hasCoveringSubpath (hne : ¬ HasCoveringSubpath G X Y P F)
    (hP : P ≠ []) :
    ∃ f ∈ F, ∃ c ∈ positions P (G.Adj f), ∃ s ∈ positions P (VertexComplete G · Y), c < s ∧
      ((∃ g ∈ F, ∃ k ∈ positions P (G.Adj g), s < k) ∨
        (∃ g ∈ F, VertexComplete G g X) ∧ ∃ g ∈ F, ∃ k ∈ positions P (G.Adj g), 0 < k) := by
  have hpos := List.length_pos_of_ne_nil hP
  by_cases hex : ∃ x ∈ P, ∃ f ∈ F, G.Adj f x
  swap
  · refine (hne ⟨0, 0, le_rfl, hpos, fun f hf t ⟨ht, hft⟩ => ?_, fun t _ => Or.inr t.zero_le,
      fun _ => Or.inl ⟨rfl, rfl⟩⟩).elim
    exact (hex ⟨_, List.getElem_mem ht, f, hf, hft⟩).elim
  obtain ⟨c, ⟨hc, f, hf, hfc⟩, hfirst⟩ := exists_isLeast_positions hex
  obtain ⟨k, ⟨hk, g, hg, hgk⟩, hlast⟩ := exists_isGreatest_positions hex
  have hbetween : ∀ u ∈ F, ∀ t ∈ positions P (G.Adj u), c ≤ t ∧ t ≤ k := fun u hu t ⟨ht, hut⟩ =>
    ⟨hfirst ⟨ht, u, hu, hut⟩, hlast ⟨ht, u, hu, hut⟩⟩
  have hck := (hbetween f hf c ⟨hc, hfc⟩).2
  by_cases hmid : ∃ s ∈ positions P (VertexComplete G · Y), c < s ∧ s < k
  · obtain ⟨s, hs, hcs, hsk⟩ := hmid
    exact ⟨f, hf, c, ⟨hc, hfc⟩, s, hs, hcs, Or.inl ⟨g, hg, k, ⟨hk, hgk⟩, hsk⟩⟩
  -- Otherwise the subpath from `c` to `k` fails only because of an `X`-complete vertex.
  have hX : (∃ u ∈ F, VertexComplete G u X) ∧ ¬ (c = 0 ∧ k = 0 ∨ k = P.length - 1) := by
    by_contra hX
    rw [not_and_not_right] at hX
    refine hne ⟨c, k, hck, hk, hbetween, fun t ht => ?_, hX⟩
    by_contra! hlt
    exact hmid ⟨t, ht, hlt⟩
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ positions P (VertexComplete G · Y), c < s := by
    by_contra! hno
    exact hne ⟨c, P.length - 1, by omega, by omega, fun u hu t ht =>
      ⟨(hbetween u hu t ht).1, Nat.le_sub_one_of_lt ht.fst⟩, fun t ht => Or.inl (hno t ht),
      fun _ => Or.inr rfl⟩
  exact ⟨f, hf, c, ⟨hc, hfc⟩, s, hs, hcs,
    Or.inr ⟨hX.1, g, hg, k, ⟨hk, hgk⟩, by have := hX.2; omega⟩⟩

/-- Suppose `F` has a covering subpath and a neighbour of `F` is before a `Y`-complete vertex of
`P`. Then no neighbour of `F` is after that vertex. -/
theorem HasCoveringSubpath.le_of_lt (h : HasCoveringSubpath G X Y P F) {c s k : ℕ} {u w : V}
    (hs : s ∈ positions P (VertexComplete G · Y)) (hcs : c < s) (hu : u ∈ F)
    (huc : c ∈ positions P (G.Adj u)) (hw : w ∈ F) (hwk : k ∈ positions P (G.Adj w)) :
    k ≤ s := by
  obtain ⟨a, b, -, -, hab, hno, -⟩ := h
  have h1 := (hab u hu c huc).1
  have h2 := (hab w hw k hwk).2
  have := hno s hs
  omega

/-- Suppose `F` has a covering subpath and an `X`-complete vertex. Then `F` has no neighbour on `P`
except possibly the first vertex, or every `Y`-complete vertex of `P`, except possibly the last
vertex, is before all neighbours of `F`. -/
theorem HasCoveringSubpath.eq_zero_or_le (h : HasCoveringSubpath G X Y P F) {u : V} (hu : u ∈ F)
    (huX : VertexComplete G u X) {s : ℕ} (hs : s ∈ positions P (VertexComplete G · Y))
    (hsn : s + 1 < P.length) :
    (∀ w ∈ F, ∀ t ∈ positions P (G.Adj w), t = 0) ∨
      ∀ w ∈ F, ∀ t ∈ positions P (G.Adj w), s ≤ t := by
  obtain ⟨a, b, -, -, hab, hno, hX⟩ := h
  rcases hX ⟨u, hu, huX⟩ with ⟨rfl, rfl⟩ | rfl
  · exact Or.inl fun w hw t ht => Nat.le_zero.mp (hab w hw t ht).2
  · have := hno s hs
    exact Or.inr fun w hw t ht => (show s ≤ a by omega).trans (hab w hw t ht).1

/-! ### Examples -/

section Examples

/-- In a graph without edges, a vertex `3` outside `X = {0}`, `Y = {1}` and the path with the only
vertex `2` is an attaching set. -/
example : IsAttachingSet (⊥ : SimpleGraph (Fin 4)) {0} {1} [2] {3} :=
  isAttachingSet_singleton (by decide) (by decide) (by decide) fun h => h 1 rfl

/-- If no vertex of `F` is `X`-complete and `F` has only one neighbour on `P`, then this neighbour
alone is a covering subpath. -/
example {t : ℕ} (ht : t < P.length) (hX : ∀ f ∈ F, ¬ VertexComplete G f X)
    (hF : ∀ f ∈ F, ∀ s ∈ positions P (G.Adj f), s = t) : HasCoveringSubpath G X Y P F :=
  ⟨t, t, le_rfl, ht, fun f hf s hs => ⟨(hF f hf s hs).ge, (hF f hf s hs).le⟩,
    fun s _ => le_total s t, fun ⟨f, hf, hfX⟩ => absurd hfX (hX f hf)⟩

/-- In a finite graph, let `{v}` be an attaching set. If `v` has neighbours on both sides of a
`Y`-complete vertex of `P`, then `{v}` is a smallest attaching set without a covering subpath. -/
example [Finite V] {v : V} (h : IsAttachingSet G X Y P {v}) {c s k : ℕ}
    (hs : s ∈ positions P (VertexComplete G · Y)) (hc : c ∈ positions P (G.Adj v))
    (hk : k ∈ positions P (G.Adj v)) (hcs : c < s) (hsk : s < k) :
    IsMinimalUncoveredSet G X Y P {v} :=
  { h with
    not_hasCoveringSubpath := fun hcov => hsk.not_ge (hcov.le_of_lt hs hcs rfl hc rfl hk)
    hasCoveringSubpath_of_lt := fun F' _ hlt => by
      rw [Set.ncard_singleton, Nat.lt_one_iff, Set.ncard_eq_zero (Set.toFinite F')] at hlt
      subst hlt
      exact ⟨0, 0, le_rfl, Nat.zero_lt_of_lt hk.fst, fun f hf => hf.elim,
        fun t _ => Or.inr t.zero_le, fun ⟨_, hf, _⟩ => hf.elim⟩ }

end Examples

end PaperLib.PerfectGraph
