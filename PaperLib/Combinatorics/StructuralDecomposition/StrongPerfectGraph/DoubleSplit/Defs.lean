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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Strips and striations

A strip is a triple of sets `(A, C, B)` in which every vertex lies on a rung, that is, a path from
`A` to `B` with interior in `C`. An antistrip is a strip of the complement. A striation is a family
of at least two strips and at least two antistrips that are pairwise disjoint, with odd rungs and
antirungs and fixed patterns of edges between them. This file defines strips and striations, and
what it means for a set to be local for a striation or to resolve it. It also shows that a finite
graph with a striation has a maximal one.

## Main definitions

* `StripTriple`: triples of sets, with their vertex set and their reverse
* `IsSRung`: rungs of a triple
* `IsStrip`: strips
* `IsAntistrip`: strips of the complement
* `ParallelStripAntistrip`: a strip and an antistrip that are parallel
* `CoParallel`: a strip and an antistrip that are co-parallel
* `AgreeOn`, `DisagreeOn`: two strips that agree or disagree on an antistrip
* `IsTwist`: two strips and two antistrips that form a twist
* `IsStriation`: striations
* `striationVertices`: the vertex set of a striation
* `LocalForStriation`: local sets for a striation
* `ResolvesStriation`: sets that resolve a striation
* `HasStriationOn`: some striation has a given vertex set
* `MaximalStriation`: striations with a maximal vertex set

## Main results

* `StepConnected.isStrip`: step-connected strips are strips
* `IsStriation.hasStriationOn`: the strips and antistrips can be numbered
* `HasStriationOn.exists_maximalStriation`: maximal striations exist

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V ι κ : Type*} {G : SimpleGraph V}

/-! ### Strips and antistrips -/

/-- A triple `(A, C, B)` of sets of vertices, such as a strip or an antistrip. The sets `A` and `B`
are its two end sets, and `C` is its middle set. -/
@[ext] structure StripTriple (V : Type*) where
  /-- The first end set `A`. -/
  left : Set V
  /-- The middle set `C`. -/
  middle : Set V
  /-- The last end set `B`. -/
  right : Set V

/-- The vertex set `A ∪ B ∪ C` of a triple `(A, C, B)`. -/
@[expose] def StripTriple.vertices (S : StripTriple V) : Set V := S.left ∪ S.right ∪ S.middle

/-- The reverse `(B, C, A)` of a triple `(A, C, B)`. -/
@[expose] def StripTriple.reverse (S : StripTriple V) : StripTriple V :=
  ⟨S.right, S.middle, S.left⟩

/-- For a triple `S = (A, C, B)`, the list `p` is an `S`-rung: it is a rung `a-p-b` of `(A, C, B)`
for some `a ∈ A` and `b ∈ B`. -/
@[expose] def IsSRung (G : SimpleGraph V) (S : StripTriple V) (p : List V) : Prop :=
  ∃ a b : V, IsRungOfStrip G S.left S.middle S.right a p b

/-- The triple `(A, C, B)` is a strip: the three sets are pairwise disjoint, `A` and `B` are
nonempty, and every vertex of `A ∪ B ∪ C` lies on a rung. -/
structure IsStrip (G : SimpleGraph V) (S : StripTriple V) : Prop where
  /-- The two end sets are disjoint. -/
  disjoint_left_right : Disjoint S.left S.right
  /-- The first end set and the middle set are disjoint. -/
  disjoint_left_middle : Disjoint S.left S.middle
  /-- The last end set and the middle set are disjoint. -/
  disjoint_right_middle : Disjoint S.right S.middle
  /-- The first end set is nonempty. -/
  left_nonempty : S.left.Nonempty
  /-- The last end set is nonempty. -/
  right_nonempty : S.right.Nonempty
  /-- Every vertex lies on a rung. -/
  exists_isSRung_mem {v : V} : v ∈ S.vertices → ∃ p : List V, IsSRung G S p ∧ v ∈ p

/-- A step-connected strip is a strip. -/
theorem StepConnected.isStrip {A C B : Set V} (h : StepConnected G A C B) :
    IsStrip G ⟨A, C, B⟩ := by
  refine ⟨h.disjoint_left_right, h.disjoint_left_middle, h.disjoint_right_middle, h.left_nonempty,
    h.right_nonempty, fun hv => ?_⟩
  obtain ⟨a, p, b, hp, hvp⟩ := h.exists_rung _ hv
  exact ⟨p, ⟨a, b, hp⟩, hvp⟩

/-- The triple `T` is an antistrip: a strip of the complement `Gᶜ`. Its antirungs are its rungs in
`Gᶜ`. -/
@[expose] def IsAntistrip (G : SimpleGraph V) (T : StripTriple V) : Prop := IsStrip Gᶜ T

/-! ### Parallel, co-parallel, agreement, twists -/

/-- The strip `S = (A, C, B)` and the antistrip `T = (X, Z, Y)` are parallel: `A` is complete to
`X ∪ Z`, `B` is complete to `Y ∪ Z`, `X` is anticomplete to `B ∪ C`, and `Y` is anticomplete to
`A ∪ C`. -/
structure ParallelStripAntistrip (G : SimpleGraph V) (S T : StripTriple V) : Prop where
  /-- The set `A` is complete to `X ∪ Z`. -/
  complete_left : G.IsCompleteBetween S.left (T.left ∪ T.middle)
  /-- The set `B` is complete to `Y ∪ Z`. -/
  complete_right : G.IsCompleteBetween S.right (T.right ∪ T.middle)
  /-- The set `X` is anticomplete to `B ∪ C`. -/
  anticomplete_left : G.IsAntiCompleteBetween T.left (S.right ∪ S.middle)
  /-- The set `Y` is anticomplete to `A ∪ C`. -/
  anticomplete_right : G.IsAntiCompleteBetween T.right (S.left ∪ S.middle)

/-- The strip `S` and the antistrip `T` are co-parallel: `S` is parallel to the reverse of `T`. -/
@[expose] def CoParallel (G : SimpleGraph V) (S T : StripTriple V) : Prop :=
  ParallelStripAntistrip G S T.reverse

/-- The strips `S₁, S₂` agree on the antistrip `T`: both are parallel to `T`, or both are
co-parallel to `T`. -/
@[expose] def AgreeOn (G : SimpleGraph V) (S₁ S₂ T : StripTriple V) : Prop :=
  (ParallelStripAntistrip G S₁ T ∧ ParallelStripAntistrip G S₂ T) ∨
  (CoParallel G S₁ T ∧ CoParallel G S₂ T)

/-- The strips `S₁, S₂` disagree on the antistrip `T`: one is parallel to `T`, and the other is
co-parallel to `T`. -/
@[expose] def DisagreeOn (G : SimpleGraph V) (S₁ S₂ T : StripTriple V) : Prop :=
  (ParallelStripAntistrip G S₁ T ∧ CoParallel G S₂ T) ∨
  (CoParallel G S₁ T ∧ ParallelStripAntistrip G S₂ T)

/-- The quadruple `(S₁, S₂, T₁, T₂)` is a twist: the strips `S₁, S₂` agree on one of the antistrips
`T₁, T₂` and disagree on the other. -/
@[expose] def IsTwist (G : SimpleGraph V) (S₁ S₂ T₁ T₂ : StripTriple V) : Prop :=
  (AgreeOn G S₁ S₂ T₁ ∧ DisagreeOn G S₁ S₂ T₂) ∨ (AgreeOn G S₁ S₂ T₂ ∧ DisagreeOn G S₁ S₂ T₁)

/-! ### Striations -/

/-- The strips `S i` and the antistrips `T j` form a striation. There are at least two of each, they
are pairwise disjoint, and all their rungs and antirungs have odd length. Different strips are
anticomplete, and different antistrips are complete. Each strip and each antistrip are parallel or
co-parallel. Every two strips form a twist with some two antistrips, and every two antistrips form a
twist with some two strips. The antistrips are disjoint because they are complete to each other. -/
structure IsStriation (G : SimpleGraph V) (S : ι → StripTriple V) (T : κ → StripTriple V) :
    Prop where
  /-- There are at least two strips. -/
  nontrivial_strips : Nontrivial ι
  /-- There are at least two antistrips. -/
  nontrivial_antistrips : Nontrivial κ
  /-- Each `S i` is a strip. -/
  isStrip (i : ι) : IsStrip G (S i)
  /-- Each `T j` is an antistrip. -/
  isAntistrip (j : κ) : IsAntistrip G (T j)
  /-- Different strips are disjoint. -/
  disjoint_strips {i i' : ι} : i ≠ i' → Disjoint (S i).vertices (S i').vertices
  /-- Every strip is disjoint from every antistrip. -/
  disjoint_strip_antistrip (i : ι) (j : κ) : Disjoint (S i).vertices (T j).vertices
  /-- Every rung has odd length. -/
  odd_of_isSRung (i : ι) {p : List V} : IsSRung G (S i) p → Odd (pathLength p)
  /-- Every antirung has odd length. -/
  odd_of_isSRung_compl (j : κ) {p : List V} : IsSRung Gᶜ (T j) p → Odd (pathLength p)
  /-- There are no edges between different strips. -/
  anticomplete_strips {i i' : ι} :
    i ≠ i' → G.IsAntiCompleteBetween (S i).vertices (S i').vertices
  /-- Different antistrips are complete to each other. -/
  complete_antistrips {j j' : κ} : j ≠ j' → G.IsCompleteBetween (T j).vertices (T j').vertices
  /-- Each strip is parallel or co-parallel to each antistrip. -/
  parallel_or_coParallel (i : ι) (j : κ) :
    ParallelStripAntistrip G (S i) (T j) ∨ CoParallel G (S i) (T j)
  /-- Every two strips form a twist with some two antistrips. -/
  exists_isTwist_of_strips {i i' : ι} :
    i ≠ i' → ∃ j j' : κ, j ≠ j' ∧ IsTwist G (S i) (S i') (T j) (T j')
  /-- Every two antistrips form a twist with some two strips. -/
  exists_isTwist_of_antistrips {j j' : κ} :
    j ≠ j' → ∃ i i' : ι, i ≠ i' ∧ IsTwist G (S i) (S i') (T j) (T j')

/-- The vertex set of a striation: the union of the vertex sets of all its strips and antistrips. -/
@[expose] def striationVertices (S : ι → StripTriple V) (T : κ → StripTriple V) : Set V :=
  (⋃ i, (S i).vertices) ∪ ⋃ j, (T j).vertices

/-- The set `X` is local for the striation: it meets at most one strip, every antirung has a vertex
outside `X`, and the vertices of `X` in strips are complete to the vertices of `X` in antistrips. -/
structure LocalForStriation (G : SimpleGraph V) (S : ι → StripTriple V) (T : κ → StripTriple V)
    (X : Set V) : Prop where
  /-- The set meets at most one strip. -/
  eq_of_nonempty {i i' : ι} :
    (X ∩ (S i).vertices).Nonempty → (X ∩ (S i').vertices).Nonempty → i = i'
  /-- Every antirung has a vertex outside the set. -/
  exists_notMem (j : κ) {p : List V} : IsSRung Gᶜ (T j) p → ∃ v ∈ p, v ∉ X
  /-- The vertices of the set in strips are complete to its vertices in antistrips. -/
  isCompleteBetween : G.IsCompleteBetween (X ∩ ⋃ i, (S i).vertices) (X ∩ ⋃ j, (T j).vertices)

/-- The set `X` resolves the striation: at most one antistrip is not contained in `X`, every rung
meets `X`, and `X` contains an end of every edge between the strips and the antistrips. -/
structure ResolvesStriation (G : SimpleGraph V) (S : ι → StripTriple V) (T : κ → StripTriple V)
    (X : Set V) : Prop where
  /-- At most one antistrip is not contained in the set. -/
  eq_of_not_subset {j j' : κ} : ¬ (T j).vertices ⊆ X → ¬ (T j').vertices ⊆ X → j = j'
  /-- Every rung meets the set. -/
  exists_mem (i : ι) {p : List V} : IsSRung G (S i) p → ∃ v ∈ p, v ∈ X
  /-- The set contains an end of every edge between the strips and the antistrips. -/
  mem_or_mem {u w : V} : u ∈ ⋃ i, (S i).vertices → w ∈ ⋃ j, (T j).vertices → G.Adj u w →
    u ∈ X ∨ w ∈ X

/-- Some striation of `G`, with finitely many strips and antistrips, has vertex set `W`. -/
@[expose] def HasStriationOn (G : SimpleGraph V) (W : Set V) : Prop :=
  ∃ (m n : ℕ) (S : Fin m → StripTriple V) (T : Fin n → StripTriple V),
    IsStriation G S T ∧ striationVertices S T = W

/-- The striation is maximal: no striation of `G` has a strictly larger vertex set. -/
structure MaximalStriation (G : SimpleGraph V) (S : ι → StripTriple V) (T : κ → StripTriple V) :
    Prop extends IsStriation G S T where
  /-- No striation has a strictly larger vertex set. -/
  not_ssubset {W : Set V} : HasStriationOn G W → ¬ striationVertices S T ⊂ W

namespace IsTwist

variable {S₁ S₂ T₁ T₂ S₁' S₂' T₁' T₂' : StripTriple V}

/-- Let `(S₁, S₂, T₁, T₂)` be a twist. If `Sᵢ'` is parallel to `Tⱼ'` whenever `Sᵢ` is parallel to
`Tⱼ`, and the same holds for co-parallel, then `(S₁', S₂', T₁', T₂')` is a twist. -/
theorem imp (h : IsTwist G S₁ S₂ T₁ T₂)
    (p₁₁ : ParallelStripAntistrip G S₁ T₁ → ParallelStripAntistrip G S₁' T₁')
    (p₁₂ : ParallelStripAntistrip G S₁ T₂ → ParallelStripAntistrip G S₁' T₂')
    (p₂₁ : ParallelStripAntistrip G S₂ T₁ → ParallelStripAntistrip G S₂' T₁')
    (p₂₂ : ParallelStripAntistrip G S₂ T₂ → ParallelStripAntistrip G S₂' T₂')
    (c₁₁ : CoParallel G S₁ T₁ → CoParallel G S₁' T₁')
    (c₁₂ : CoParallel G S₁ T₂ → CoParallel G S₁' T₂')
    (c₂₁ : CoParallel G S₂ T₁ → CoParallel G S₂' T₁')
    (c₂₂ : CoParallel G S₂ T₂ → CoParallel G S₂' T₂') :
    IsTwist G S₁' S₂' T₁' T₂' :=
  Or.imp
    (And.imp (Or.imp (And.imp p₁₁ p₂₁) (And.imp c₁₁ c₂₁))
      (Or.imp (And.imp p₁₂ c₂₂) (And.imp c₁₂ p₂₂)))
    (And.imp (Or.imp (And.imp p₁₂ p₂₂) (And.imp c₁₂ c₂₂))
      (Or.imp (And.imp p₁₁ c₂₁) (And.imp c₁₁ p₂₁))) h

/-- Exchanging the two strips of a twist gives a twist. -/
theorem swap_strips (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₂ S₁ T₁ T₂ :=
  have hag {T} (h : AgreeOn G S₁ S₂ T) : AgreeOn G S₂ S₁ T := Or.imp And.symm And.symm h
  have hdis {T} (h : DisagreeOn G S₁ S₂ T) : DisagreeOn G S₂ S₁ T :=
    (Or.imp And.symm And.symm h).symm
  Or.imp (And.imp hag hdis) (And.imp hag hdis) h

/-- Exchanging the two antistrips of a twist gives a twist. -/
theorem swap_antistrips (h : IsTwist G S₁ S₂ T₁ T₂) : IsTwist G S₁ S₂ T₂ T₁ := Or.symm h

end IsTwist

section Striation

variable {S : ι → StripTriple V} {T : κ → StripTriple V}

/-- A striation has a strip other than any given strip. -/
theorem IsStriation.exists_ne_strip (h : IsStriation G S T) (i : ι) : ∃ i', i ≠ i' :=
  have := h.nontrivial_strips
  (exists_ne i).imp fun _ => Ne.symm

/-- A striation has an antistrip other than any given antistrip. -/
theorem IsStriation.exists_ne_antistrip (h : IsStriation G S T) (j : κ) : ∃ j', j ≠ j' :=
  have := h.nontrivial_antistrips
  (exists_ne j).imp fun _ => Ne.symm

/-- Different antistrips of a striation are disjoint. -/
theorem IsStriation.disjoint_antistrips (h : IsStriation G S T) {j j' : κ} (hjj' : j ≠ j') :
    Disjoint (T j).vertices (T j').vertices :=
  (h.complete_antistrips hjj').disjoint

/-- A striation with finitely many strips and antistrips can be indexed by `Fin m` and `Fin n`. -/
theorem IsStriation.hasStriationOn [Finite ι] [Finite κ] (h : IsStriation G S T) :
    HasStriationOn G (striationVertices S T) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  have := h.nontrivial_strips
  have := h.nontrivial_antistrips
  refine ⟨m, n, S ∘ e.symm, T ∘ f.symm, ⟨e.symm.nontrivial, f.symm.nontrivial,
    fun i => h.isStrip _, fun j => h.isAntistrip _,
    fun hi => h.disjoint_strips (e.symm.injective.ne hi), fun i j => h.disjoint_strip_antistrip _ _,
    fun i => h.odd_of_isSRung _, fun j => h.odd_of_isSRung_compl _,
    fun hi => h.anticomplete_strips (e.symm.injective.ne hi),
    fun hj => h.complete_antistrips (f.symm.injective.ne hj),
    fun i j => h.parallel_or_coParallel _ _, fun hi => ?_, fun hj => ?_⟩, ?_⟩
  · obtain ⟨j, j', hjj', ht⟩ := h.exists_isTwist_of_strips (e.symm.injective.ne hi)
    exact ⟨f j, f j', f.injective.ne hjj', by simpa using ht⟩
  · obtain ⟨i, i', hii', ht⟩ := h.exists_isTwist_of_antistrips (f.symm.injective.ne hj)
    exact ⟨e i, e i', e.injective.ne hii', by simpa using ht⟩
  · exact congrArg₂ (· ∪ ·) (e.symm.surjective.iUnion_comp fun i => (S i).vertices)
      (f.symm.surjective.iUnion_comp fun j => (T j).vertices)

/-- A finite graph with a striation has a maximal striation. -/
theorem HasStriationOn.exists_maximalStriation [Finite V] {W : Set V} (h : HasStriationOn G W) :
    ∃ (m n : ℕ) (S : Fin m → StripTriple V) (T : Fin n → StripTriple V),
      MaximalStriation G S T := by
  obtain ⟨W, ⟨m, n, S, T, hL, rfl⟩, hmax⟩ :=
    (Set.toFinite {W | HasStriationOn G W}).exists_maximal ⟨W, h⟩
  exact ⟨m, n, S, T, hL, fun h hlt => hlt.2 (hmax h hlt.1)⟩

/-- A nonempty set off a maximal striation cannot be added to its vertex set. -/
theorem MaximalStriation.not_hasStriationOn_union (h : MaximalStriation G S T) {F : Set V}
    (hF : F ⊆ (striationVertices S T)ᶜ) (hne : F.Nonempty) :
    ¬ HasStriationOn G (striationVertices S T ∪ F) := by
  obtain ⟨f, hf⟩ := hne
  exact fun hL => h.not_ssubset hL
    ⟨Set.subset_union_left, fun hsub => hF hf (hsub (Or.inr hf))⟩


/-! ### Examples -/

section Examples

variable {W : Type*} {H : SimpleGraph W} {a b c d : W}

/-- The vertex set of `({a}, ∅, {b})` is `{a, b}`. -/
private theorem vertices_singleton :
    (⟨{a}, ∅, {b}⟩ : StripTriple W).vertices = {a, b} := by
  simp [StripTriple.vertices, Set.pair_comm]

/-- For an edge `ab` of `H`, the triple `({a}, ∅, {b})` is a strip of `H`, with the rung `a-b`. -/
private theorem isStrip_singleton (hab : H.Adj a b) : IsStrip H ⟨{a}, ∅, {b}⟩ where
  disjoint_left_right := Set.disjoint_singleton.mpr hab.ne
  disjoint_left_middle := Set.disjoint_empty _
  disjoint_right_middle := Set.disjoint_empty _
  left_nonempty := Set.singleton_nonempty a
  right_nonempty := Set.singleton_nonempty b
  exists_isSRung_mem hv :=
    ⟨[a, b], ⟨a, b, isPathFrom_pair hab, rfl, rfl, fun _ _ h => h, fun _ _ h => h,
      by simp [interior]⟩, by simpa [vertices_singleton] using hv⟩

/-- A rung of `({a}, ∅, {b})` with `a ≠ b` has no interior vertex, so it is the edge `ab` and has
odd length. -/
private theorem odd_of_isSRung_singleton (hab : a ≠ b) {p : List W}
    (hp : IsSRung H ⟨{a}, ∅, {b}⟩ p) : Odd (pathLength p) := by
  obtain ⟨_, _, ⟨-, ha, hb⟩, rfl, rfl, -, -, hint⟩ := hp
  match p, ha, hb, hint with
  | [], ha, _, _ => simp at ha
  | [_], ha, hb, _ =>
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha hb
    exact absurd (ha.symm.trans hb) hab
  | [_, _], _, _, _ => exact ⟨0, rfl⟩
  | _ :: v :: _ :: _, _, _, hint => exact absurd (hint v (by simp [interior])) (Set.notMem_empty v)

/-- The strip `({a}, ∅, {b})` and the antistrip `({c}, ∅, {d})` are parallel when `a` sees `c`,
`b` sees `d`, `c` misses `b` and `d` misses `a`. -/
private theorem parallel_singleton (h : H.Adj a c ∧ H.Adj b d ∧ ¬ H.Adj c b ∧ ¬ H.Adj d a) :
    ParallelStripAntistrip H ⟨{a}, ∅, {b}⟩ ⟨{c}, ∅, {d}⟩ := by
  constructor <;> simp [SimpleGraph.IsCompleteBetween, SimpleGraph.IsAntiCompleteBetween, h]

/-- The graph of the striation witness below. Its vertices are `aᵢ = 2i`, `bᵢ = 2i + 1`,
`cⱼ = 4 + 2j` and `dⱼ = 5 + 2j` for `i, j < 2`. Its edges are `a₀b₀` and `a₁b₁`, all edges
between `{c₀, d₀}` and `{c₁, d₁}`, the edges `aᵢcⱼ` and `bᵢdⱼ` unless `i = j = 1`, and the edges
`a₁d₁` and `b₁c₁`. -/
private def striationWitness : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7),
    (0, 4), (1, 5), (0, 6), (1, 7), (2, 4), (3, 5), (2, 7), (3, 6)] : List (Fin 8 × Fin 8))

private instance : DecidableRel striationWitness.Adj := fun x y => by
  unfold striationWitness; infer_instance

/-- The strips `({aᵢ}, ∅, {bᵢ})` of `striationWitness`. -/
private def witnessStrip (i : Fin 2) : StripTriple (Fin 8) := ⟨{![0, 2] i}, ∅, {![1, 3] i}⟩

/-- The antistrips `({cⱼ}, ∅, {dⱼ})` of `striationWitness`. -/
private def witnessAntistrip (j : Fin 2) : StripTriple (Fin 8) := ⟨{![4, 6] j}, ∅, {![5, 7] j}⟩

/-- In `striationWitness`, the first strip is parallel to both antistrips. The second strip is
parallel to the first antistrip and co-parallel to the second. -/
private theorem witness_parallel :
    (∀ i j : Fin 2, i = 0 ∨ j = 0 →
      ParallelStripAntistrip striationWitness (witnessStrip i) (witnessAntistrip j)) ∧
    CoParallel striationWitness (witnessStrip 1) (witnessAntistrip 1) :=
  ⟨fun i j h => parallel_singleton (by revert i j; decide), parallel_singleton (by decide)⟩

/-- The two strips of `striationWitness` agree on the first antistrip and disagree on the second. -/
private theorem witness_isTwist : IsTwist striationWitness (witnessStrip 0) (witnessStrip 1)
    (witnessAntistrip 0) (witnessAntistrip 1) :=
  have ⟨hpar, hcop⟩ := witness_parallel
  Or.inl ⟨Or.inl ⟨hpar 0 0 (by simp), hpar 1 0 (by simp)⟩, Or.inl ⟨hpar 0 1 (by simp), hcop⟩⟩

/-- The two strips and the two antistrips of `striationWitness` form a striation. -/
private theorem witness_isStriation :
    IsStriation striationWitness witnessStrip witnessAntistrip where
  nontrivial_strips := inferInstance
  nontrivial_antistrips := inferInstance
  isStrip i := isStrip_singleton (by revert i; decide)
  isAntistrip j := isStrip_singleton (by revert j; decide)
  disjoint_strips {i i'} h := by
    simp only [witnessStrip, vertices_singleton, Set.disjoint_left]
    revert i i'; decide
  disjoint_strip_antistrip i j := by
    simp only [witnessStrip, witnessAntistrip, vertices_singleton, Set.disjoint_left]
    revert i j; decide
  odd_of_isSRung i := odd_of_isSRung_singleton (by revert i; decide)
  odd_of_isSRung_compl j := odd_of_isSRung_singleton (by revert j; decide)
  anticomplete_strips {i i'} h := by
    simp only [witnessStrip, vertices_singleton, SimpleGraph.IsAntiCompleteBetween]
    revert i i'; decide
  complete_antistrips {j j'} h := by
    simp only [witnessAntistrip, vertices_singleton, SimpleGraph.IsCompleteBetween]
    revert j j'; decide
  parallel_or_coParallel i j := by
    by_cases h : i = 0 ∨ j = 0
    · exact Or.inl (witness_parallel.1 i j h)
    · obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := by revert i j; decide
      exact Or.inr witness_parallel.2
  exists_isTwist_of_strips {i i'} h := by
    refine ⟨0, 1, by decide, ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by revert i i'; decide
    exacts [witness_isTwist, witness_isTwist.swap_strips]
  exists_isTwist_of_antistrips {j j'} h := by
    refine ⟨0, 1, by decide, ?_⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by revert j j'; decide
    exacts [witness_isTwist, witness_isTwist.swap_antistrips]

/-- In `striationWitness`, the two strips agree on the first antistrip. -/
example : AgreeOn striationWitness (witnessStrip 0) (witnessStrip 1) (witnessAntistrip 0) :=
  Or.inl ⟨witness_parallel.1 0 0 (by simp), witness_parallel.1 1 0 (by simp)⟩

/-- In `striationWitness`, the two strips disagree on the second antistrip. -/
example : DisagreeOn striationWitness (witnessStrip 0) (witnessStrip 1) (witnessAntistrip 1) :=
  Or.inl ⟨witness_parallel.1 0 1 (by simp), witness_parallel.2⟩

/-- The graph `striationWitness` has a striation on the vertices of these strips and antistrips. -/
example : HasStriationOn striationWitness (striationVertices witnessStrip witnessAntistrip) :=
  witness_isStriation.hasStriationOn

/-- The witness is a maximal striation, since its strips and antistrips contain all vertices. -/
example : MaximalStriation striationWitness witnessStrip witnessAntistrip where
  toIsStriation := witness_isStriation
  not_ssubset _ h := by
    have huniv : ∀ v, v ∈ striationVertices witnessStrip witnessAntistrip := by
      simp only [striationVertices, witnessStrip, witnessAntistrip, vertices_singleton,
        Set.mem_union, Set.mem_iUnion]
      decide
    exact h.2 fun v _ => huniv v

/-- The vertex set of a single strip is local for a striation. -/
example (h : IsStriation G S T) (k : ι) : LocalForStriation G S T (S k).vertices where
  eq_of_nonempty {i i'} hi hi' := by
    have key : ∀ l, ((S k).vertices ∩ (S l).vertices).Nonempty → l = k := fun l hl =>
      by_contra fun hlk =>
        Set.not_disjoint_iff_nonempty_inter.mpr hl (h.disjoint_strips (Ne.symm hlk))
    exact (key i hi).trans (key i' hi').symm
  exists_notMem j _ := fun ⟨a, _, hp⟩ => ⟨a, hp.isPathFrom.ends_mem.1, fun ha =>
    Set.disjoint_left.mp (h.disjoint_strip_antistrip k j) ha (Or.inl (Or.inl hp.left_mem))⟩
  isCompleteBetween _ _ _ hw :=
    have ⟨j, hj⟩ := Set.mem_iUnion.mp hw.2
    absurd hj (Set.disjoint_left.mp (h.disjoint_strip_antistrip k j) hw.1)

/-- The complement of a single antistrip resolves a striation. -/
example (h : IsStriation G S T) (k : κ) : ResolvesStriation G S T (T k).verticesᶜ where
  eq_of_not_subset {j j'} hj hj' := by
    have key : ∀ l, ¬ (T l).vertices ⊆ (T k).verticesᶜ → l = k := fun l hl =>
      by_contra fun hlk => hl (Set.subset_compl_iff_disjoint_right.mpr (h.disjoint_antistrips hlk))
    exact (key j hj).trans (key j' hj').symm
  exists_mem i _ := fun ⟨a, _, hp⟩ => ⟨a, hp.isPathFrom.ends_mem.1,
    Set.disjoint_left.mp (h.disjoint_strip_antistrip i k) (Or.inl (Or.inl hp.left_mem))⟩
  mem_or_mem hu _ _ :=
    have ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    Or.inl (Set.disjoint_left.mp (h.disjoint_strip_antistrip i k) hi)

end Examples

end Striation

end PaperLib.PerfectGraph
