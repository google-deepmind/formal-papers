/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.StripSystem
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedMap
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.BaseIso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Local and resolving sets of a knot with short antipaths

Let the two antipaths of a knot have length one. Then the vertex set of the knot is `L(H)` for a
degenerate appearance of `K₄`. This file compares the two notions of local sets, and it compares
sets that resolve the knot with sets that saturate `L(H)`.

Both notions are read on the strip system of the knot. Its corners are the four sets `N (i, s)`,
each of which consists of an end of a path and its two neighbours on the antipaths. A set of
vertices of the knot is local exactly when it lies in a corner or in a rung. It resolves the knot
exactly when it meets both paths and misses at most one vertex of every corner. In both cases the
point is that some corner contains any given pair of ends of the two antipaths. The general results
on strip systems then give the statement about `L(H)`.

## Main results

* `Knot.isLocal_iff`: local sets on the strip system
* `Knot.resolves_iff`: resolving sets on the strip system
* `Knot.isLocal_iff_and_resolves_iff`: local and resolving sets on the line graph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 9.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G) {X : Set V}

/-- For vertices off the path `P i`, the neighbours of `p i s` are the vertices in the set of the
corner `(i, s)`. -/
theorem adj_p_iff_mem_corner (hQ : ∀ j, pathLength (k.Q j) = 1) {i s : Fin 2} {w : V}
    (hw : w ∈ k.offP i) : G.Adj (k.p i s) w ↔ w ∈ k.corner (i, s) := by
  have hs : ∀ s t a : Fin 2, s = t + a ↔ t = s + a := by decide
  rcases hw with hw | ⟨j, hw⟩
  · have hi : ∀ i : Fin 2, i ≠ i + 1 := by decide
    exact iff_of_false (k.anticomplete i _ (k.p_mem i s) w hw) fun h =>
      hi i ((k.mem_corner_iff_of_mem_P hw).mp h).1
  · obtain ⟨t, rfl⟩ := (k.mem_Q_iff (hQ j)).mp hw
    rw [k.adj_p_q_iff, k.q_mem_corner_iff, hs]

/-- The corners lie in the vertex set of the knot. -/
theorem corner_subset_verts (u : Fin 2 × Fin 2) : k.corner u ⊆ k.verts := by
  rintro v (rfl | ⟨j, rfl⟩)
  exacts [Or.inl ⟨_, k.p_mem _ _⟩, Or.inr ⟨j, k.q_mem _ _⟩]

/-- Two different vertices of a corner are adjacent. -/
private theorem adj_of_mem_corner {u : Fin 2 × Fin 2} {v w : V} (hv : v ∈ k.corner u)
    (hw : w ∈ k.corner u) (hne : v ≠ w) : G.Adj v w := by
  have hs : ∀ s a : Fin 2, s = s + a + a := by decide
  rcases hv with rfl | ⟨j, rfl⟩ <;> rcases hw with rfl | ⟨j', rfl⟩
  · exact absurd rfl hne
  · exact k.adj_p_q_iff.mpr (hs _ _)
  · exact (k.adj_p_q_iff.mpr (hs _ _)).symm
  · refine k.complete_of_ne (fun h : j = j' => hne (h ▸ rfl)) (k.q_mem _ _) (k.q_mem _ _)

/-- Let the antipaths have length one. A set of vertices of the knot is local for the knot exactly
when it is local for the strip system of the knot: it lies in a corner or in a rung. -/
theorem isLocal_iff (hQ : ∀ j, pathLength (k.Q j) = 1) (hX : X ⊆ k.verts) :
    k.IsLocal X ↔ LocalForStripSystem (⊤ : SimpleGraph (Fin 2 × Fin 2))
      (fun u v => {x | x ∈ k.rung u v}) k.corner X := by
  have hi : ∀ {i i' : Fin 2}, i' ≠ i → i' = i + 1 := by decide
  have ht : ∀ {t t' : Fin 2}, t ≠ t' → t = t' + 1 := by decide
  constructor
  · rintro ⟨⟨i, hPi⟩, hQX, hadj⟩
    -- every vertex of `X` on `Q j` is the end other than `q j (t j)`
    have hend : ∀ j, ∃ t, k.q j t ∉ X := fun j => by
      obtain ⟨v, hv, hvX⟩ := hQX j
      obtain ⟨t, rfl⟩ := (k.mem_Q_iff (hQ j)).mp hv
      exact ⟨t, hvX⟩
    choose t htX using hend
    have hQt : ∀ {j v}, v ∈ k.Q j → v ∈ X → v = k.q j (t j + 1) := by
      intro j v hv hvX
      obtain ⟨t', rfl⟩ := (k.mem_Q_iff (hQ j)).mp hv
      rw [ht fun h : t' = t j => htX j (h ▸ hvX)]
    have hPX : ∀ {i' v}, v ∈ k.P i' → v ∈ X → i' = i + 1 := fun hv hvX =>
      hi fun h => hPi _ (h ▸ hv) hvX
    by_cases hP : ∃ v ∈ k.P (i + 1), v ∈ X
    swap
    · -- the set `X` lies in the two antipaths
      obtain ⟨u, hu⟩ := k.exists_corner fun j => t j + 1
      refine Or.inl ⟨u, fun v hv => ?_⟩
      rcases hX hv with ⟨i', hvP⟩ | ⟨j, hvQ⟩
      · exact absurd ⟨v, hPX hvP hv ▸ hvP, hv⟩ hP
      · exact hQt hvQ hv ▸ hu j
    by_cases hQ' : ∃ j, ∃ v ∈ k.Q j, v ∈ X
    swap
    · -- the set `X` lies in a path
      have hne : ((i + 1, 0) : Fin 2 × Fin 2) ≠ (i + 1, 1) := by simp
      refine Or.inr ⟨(i + 1, 0), (i + 1, 1), hne, fun v hv => ?_⟩
      rcases hX hv with ⟨i', hvP⟩ | ⟨j, hvQ⟩
      · exact (k.mem_rung_iff hne).mpr (Or.inl ⟨_, hPX hvP hv ▸ hvP, rfl⟩)
      · exact absurd ⟨j, v, hvQ, hv⟩ hQ'
    -- the vertices of `X` on the path see a vertex on an antipath, so there is only one of them
    obtain ⟨j, w, hw, hwX⟩ := hQ'
    obtain ⟨v, hv, hvX⟩ := hP
    obtain rfl := hQt hw hwX
    have hend : ∀ {v}, v ∈ k.P (i + 1) → v ∈ X → v = k.p (i + 1) (t j + 1 + k.sign (i + 1) j) :=
      fun hv hvX => (k.adj_iff _ _ _ _ hv).mp (hadj hv hw hvX hwX)
    refine Or.inl ⟨(i + 1, t j + 1 + k.sign (i + 1) j), fun x hx => ?_⟩
    rcases hX hx with ⟨i', hxP⟩ | ⟨j', hxQ⟩
    · obtain rfl := hPX hxP hx
      exact Or.inl (hend hxP hx)
    · refine (k.adj_p_iff_mem_corner hQ (Or.inr ⟨j', hxQ⟩)).mp ?_
      exact hend hv hvX ▸ hadj hv hxQ hvX hx
  · have key : ∀ u, X ⊆ k.corner u → k.IsLocal X := fun u hu => by
      have hne : ∀ i : Fin 2, i ≠ i + 1 := by decide
      refine ⟨⟨u.1 + 1, fun v hv hvX => hne _ ((k.mem_corner_iff_of_mem_P hv).mp (hu hvX)).1⟩,
        fun j => ⟨k.q j (u.2 + k.sign u.1 j + 1), k.q_mem _ _, fun h =>
          hne _ (k.q_mem_corner_iff.mp (hu h)).symm⟩, fun {i j v w} hv hw hvX hwX => ?_⟩
      exact k.adj_of_mem_corner (hu hvX) (hu hwX) fun h => k.disjoint i j v hv (h ▸ hw)
    rintro (⟨u, hu⟩ | ⟨u, v, huv, hX'⟩)
    · exact key u hu
    · by_cases h : u.1 = v.1
      · have hP : ∀ x ∈ X, x ∈ k.P u.1 := fun x hx => (k.mem_rung_iff_of_eq h).mp (hX' hx)
        exact ⟨⟨u.1 + 1, fun v hv hvX => k.disjoint_P _ v (hP v hvX) hv⟩,
          fun j => ⟨k.q j 0, k.q_mem j 0, fun h => k.disjoint _ j _ (hP _ h) (k.q_mem j 0)⟩,
          fun {i j v w} _ hw _ hwX => absurd hw (k.disjoint _ j _ (hP w hwX))⟩
      · obtain ⟨j, t, hr, hu, -⟩ := k.exists_rung_eq h
        refine key u fun x hx => ?_
        obtain rfl : x = k.q j t := by simpa [hr] using hX' hx
        exact k.q_mem_corner_iff.mpr hu

/-- Let the antipaths have length one. A set resolves the knot exactly when it misses at most one
vertex of every corner and meets both paths. -/
theorem resolves_iff (hQ : ∀ j, pathLength (k.Q j) = 1) :
    k.Resolves X ↔ (∀ u, (k.corner u \ X).Subsingleton) ∧ ∀ i, ∃ v ∈ k.P i, v ∈ X := by
  constructor
  · rintro ⟨⟨j, hj⟩, hP, hcov⟩
    refine ⟨fun u => ?_, hP⟩
    -- the end of `Q j` in the corner lies in `X`, and the other two vertices are adjacent
    have key : ∀ v ∈ k.corner u \ X, v = k.p u.1 u.2 ∨
        v = k.q (j + 1) (u.2 + k.sign u.1 (j + 1)) := by
      have hj' : ∀ j j' : Fin 2, j' = j ∨ j' = j + 1 := by decide
      rintro v ⟨rfl | ⟨j', rfl⟩, hvX⟩
      · exact Or.inl rfl
      · rcases hj' j j' with rfl | rfl
        · exact absurd (hj _ (k.q_mem _ _)) hvX
        · exact Or.inr rfl
    have hno : k.p u.1 u.2 ∉ X → k.q (j + 1) (u.2 + k.sign u.1 (j + 1)) ∉ X → False := by
      have hs : ∀ s a : Fin 2, s = s + a + a := by decide
      intro h h'
      exact (hcov (k.p_mem _ _) (k.q_mem _ _) (k.adj_p_q_iff.mpr (hs _ _))).elim h h'
    intro v hv w hw
    rcases key v hv with rfl | rfl <;> rcases key w hw with rfl | rfl
    exacts [rfl, (hno hv.2 hw.2).elim, (hno hw.2 hv.2).elim, rfl]
  · rintro ⟨hsat, hP⟩
    refine ⟨?_, hP, fun {i j v w} hv hw hvw => ?_⟩
    · -- otherwise some corner contains two ends of the antipaths off `X`
      by_contra! h
      have hend : ∀ j, ∃ t, k.q j t ∉ X := fun j => by
        obtain ⟨v, hv, hvX⟩ := h j
        obtain ⟨t, rfl⟩ := (k.mem_Q_iff (hQ j)).mp hv
        exact ⟨t, hvX⟩
      choose t ht using hend
      obtain ⟨u, hu⟩ := k.exists_corner t
      have he := hsat u ⟨hu 0, ht 0⟩ ⟨hu 1, ht 1⟩
      exact zero_ne_one (k.eq_of_mem_Q (k.q_mem 0 _) (he ▸ k.q_mem 1 _))
    · obtain ⟨t, rfl⟩ := (k.mem_Q_iff (hQ j)).mp hw
      obtain rfl := (k.adj_iff i j t v hv).mp hvw
      by_contra! h
      exact hvw.ne (hsat (i, t + k.sign i j) ⟨Or.inl rfl, h.1⟩
        ⟨(k.adj_p_iff_mem_corner hQ (Or.inr ⟨j, hw⟩)).mp hvw, h.2⟩)

/-! ### The line graph -/

/-- If the vertex set of a knot carries the line graph of a bipartite graph, then the paths of the
knot have odd length, since this line graph is Berge and each path closes to a hole in it. -/
private theorem odd_pathLength_of_appearance {U W : Type*} [Finite W] {J : SimpleGraph U}
    {H : SimpleGraph W} (happ : IsAppearance G J H k.verts) (i : Fin 2) :
    Odd (pathLength (k.P i)) := by
  obtain ⟨φ⟩ := happ.nonempty_iso
  have hB : IsBerge (G.induce k.verts) :=
    (SimpleGraph.Iso.isBerge_iff φ).mp (PaperLib.SimpleGraph.IsPerfect.isBerge
      (isPerfect_lineGraph_of_isBipartite H happ.isBipartiteSubdivision.2))
  have hc := k.isHoleList i
  have hmem : ∀ v ∈ k.q 1 (k.sign i 1 + 1) :: k.q 0 (k.sign i 0) :: k.P i, v ∈ k.verts := by
    rintro v (_ | ⟨_, _ | ⟨_, hv⟩⟩)
    exacts [Or.inr ⟨1, k.q_mem _ _⟩, Or.inr ⟨0, k.q_mem _ _⟩, Or.inl ⟨i, hv⟩]
  generalize he : k.q 1 (k.sign i 1 + 1) :: k.q 0 (k.sign i 0) :: k.P i = c at hc hmem
  lift c to List k.verts using hmem
  obtain ⟨t, c, rfl, -, he⟩ := List.map_eq_cons_iff.mp he.symm
  obtain ⟨s, c, rfl, -, he⟩ := List.map_eq_cons_iff.mp he
  rw [← he, pathLength_map]
  exact odd_pathLength_of_isHoleList_cons_cons hB
    ((isHoleList_map_iff (SimpleGraph.Embedding.induce _)).mp hc)

/-- The complete graph on the four ends of the paths is `K₄`. The isomorphism sends `2 * i + j` to
the pair `(i, j)`. -/
@[expose] def cornerIso : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 2 × Fin 2)) :=
  SimpleGraph.Iso.completeGraph (finProdFinEquiv (m := 2) (n := 2)).symm

/-- Let the two antipaths of a knot have length one, and let the vertex set of the knot carry an
appearance `L(H)` of `K₄`. Then the rungs of the knot form this line graph. -/
private theorem formsLineGraph {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    (hQ : ∀ j, pathLength (k.Q j) = 1) (e : J ≃g (⊤ : SimpleGraph (Fin 2 × Fin 2)))
    (happ : IsAppearance G J H k.verts) :
    FormsLineGraph G (⊤ : SimpleGraph (Fin 2 × Fin 2)) (fun u v => {x | x ∈ k.rung u v}) k.corner
      k.rung H :=
  ⟨k.rungChoice.isUVRung, (k.rungUnion_eq hQ).symm ▸ happ.of_iso_base e⟩

/-- Let the two antipaths of a knot have length one, and let the vertex set of the knot carry an
appearance `L(H)` of `K₄`. A set of edges of `H` saturates `L(H)` exactly when its vertices miss at
most one vertex of every corner. -/
theorem saturatesLineGraph_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hQ : ∀ j, pathLength (k.Q j) = 1) (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H k.verts)
    (φ : H.lineGraph ≃g G.induce k.verts) (X : Set V) :
    SaturatesLineGraph H (edgePreimage φ X) ↔ ∀ u, (k.corner u \ X).Subsingleton := by
  have h := saturatesLineGraph_iff_subsingleton (by norm_num)
    (k.isJStripSystem (k.odd_pathLength_of_appearance happ) hQ) (k.formsLineGraph hQ cornerIso happ)
  rw [k.rungUnion_eq hQ] at h
  rw [h φ X]
  exact forall_congr' fun u => by rw [Set.inter_eq_left.mpr (k.corner_subset_verts u)]

/-- Let the two antipaths of a knot have length one, let `L(H)` be an appearance of `K₄` on the
vertex set of the knot, and let `X` be a set of vertices of the knot. Then `X` is local for the knot
exactly when it is local for `L(H)`. Also `X` resolves the knot exactly when it saturates `L(H)` and
meets both paths. This is statement 9.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). There
the appearance follows from the length of the antipaths, and here it is a hypothesis. -/
theorem isLocal_iff_and_resolves_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hQ : ∀ j, pathLength (k.Q j) = 1) (happ : IsAppearance G (⊤ : SimpleGraph (Fin 4)) H k.verts)
    (φ : H.lineGraph ≃g G.induce k.verts) (hX : X ⊆ k.verts) :
    (k.IsLocal X ↔ LocalForLineGraph H (edgePreimage φ X)) ∧
      (k.Resolves X ↔ SaturatesLineGraph H (edgePreimage φ X) ∧ ∀ i, ∃ v ∈ k.P i, v ∈ X) := by
  refine ⟨?_, by rw [k.resolves_iff hQ, k.saturatesLineGraph_iff hQ happ φ]⟩
  have h := localForLineGraph_iff_localForStripSystem (by norm_num)
    (k.isJStripSystem (k.odd_pathLength_of_appearance happ) hQ) (k.formsLineGraph hQ cornerIso happ)
  rw [k.rungUnion_eq hQ] at h
  rw [k.isLocal_iff hQ hX, h φ hX]

end Knot

end PaperLib.PerfectGraph
