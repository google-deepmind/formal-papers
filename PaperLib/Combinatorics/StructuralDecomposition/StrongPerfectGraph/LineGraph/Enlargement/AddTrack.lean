/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.BranchExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdgeAt
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.TypeStar

/-!
# Adding a track between two vertices of a subdivision

Let `L(H)` be a line graph inside `G` on the vertex set `K`, and let `c₁` and `c₂` be two
nonadjacent vertices of `H`. Let `P` be a path of `G` outside `K` such that its first vertex sees
the edges of `H` at `c₁`, its last vertex sees the edges of `H` at `c₂`, and there are no other
edges between `P` and `K`. This file builds the graph `D` obtained from `H` by adding a new track
between `c₁` and `c₂` (see `IsBranchExtension`), and an isomorphism from `L(D)` to the subgraph of
`G` on `K ∪ V(P)`. The isomorphism keeps the vertex of `G` carried by each old edge of `H`.

## Main results

* `exists_branchExtension_lineGraph_iso`: the graph `D` and the isomorphism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*}

/-- Any two distinct vertices `c₁` and `c₂` of `H` can be joined by a new track with `l` edges, for
every `l > 0`. -/
private theorem exists_isBranchExtension [Finite W] (H : SimpleGraph W) {l : ℕ} {c₁ c₂ : W}
    (hc : c₁ ≠ c₂) (hl : 0 < l) :
    ∃ (n : ℕ) (D : SimpleGraph (Fin n)) (ρ : W → Fin n) (q : List (Fin n)),
      IsBranchExtension H c₁ c₂ D ρ q ∧ q.length = l + 1 := by
  -- the new vertices are `Sum.inr i`
  let q : List (W ⊕ Fin (l - 1)) := Sum.inl c₁ :: (List.ofFn Sum.inr ++ [Sum.inl c₂])
  let D := H.map Function.Embedding.inl ⊔ SimpleGraph.fromEdgeSet (trackEdges q)
  have hlen : q.length = l + 1 := by grind
  have hint : interior q = List.ofFn Sum.inr := by simp [q, interior]
  have hnd : q.Nodup := by
    simp only [q, List.nodup_cons, List.nodup_append, List.nodup_ofFn.mpr Sum.inr_injective]
    simp [hc, List.mem_ofFn]
  have hE : D.edgeSet = Sym2.map Sum.inl '' H.edgeSet ∪ trackEdges q := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_fromEdgeSet,
      sdiff_eq_left.mpr (trackEdges_disjoint_diag q hnd)]
    -- The embedding `Function.Embedding.inl` is `Sum.inl` as a function, by definition.
    rfl
  have hext : IsBranchExtension H c₁ c₂ D Sum.inl q := by
    refine ⟨Sum.inl_injective, fun x y h => hE.ge (Or.inl ⟨s(x, y), h, rfl⟩),
      ⟨⟨by simp [q], hnd, fun i hi => hE.ge (Or.inr ⟨i, hi, rfl⟩)⟩, rfl, ?_⟩, by omega, ?_, ?_, hE⟩
    · rw [← List.getLast?_concat, List.cons_append]
    · simp [hint, List.mem_ofFn]
    · simp [hint, List.mem_ofFn]
  exact ⟨_, _, _, _, hext.map (SimpleGraph.Iso.map (Finite.equivFin _) D), by simp [hlen]⟩

/-- An old edge `e` meets the `i`-th new edge exactly when `i` is the first position and `e` is at
`c₁`, or `i` is the last position and `e` is at `c₂`. -/
private theorem IsBranchExtension.exists_mem_iff {Z : Type*} {H : SimpleGraph W} {D : SimpleGraph Z}
    {c₁ c₂ : W} {ρ : W → Z} {q : List Z} (h : IsBranchExtension H c₁ c₂ D ρ q) (e : Sym2 W)
    (i : Fin (q.length - 1)) : (∃ z, z ∈ Sym2.map ρ e ∧ z ∈ trackEdgeAt q i) ↔
      i.val = 0 ∧ c₁ ∈ e ∨ i.val + 1 = q.length - 1 ∧ c₂ ∈ e := by
  have hi := i.isLt
  simp only [trackEdgeAt, Sym2.mem_map, Sym2.mem_iff]
  constructor
  · rintro ⟨_, ⟨c, hce, rfl⟩, hc | hc⟩ <;>
      rcases (h.apply_eq_getElem_iff _).mp hc with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    exacts [Or.inl ⟨hk, hce⟩, by omega, by omega, Or.inr ⟨by omega, hce⟩]
  · rintro (⟨hk, hce⟩ | ⟨hk, hce⟩)
    exacts [⟨_, ⟨_, hce, rfl⟩, Or.inl ((h.apply_eq_getElem_iff _).mpr (Or.inl ⟨hk, rfl⟩))⟩,
      ⟨_, ⟨_, hce, rfl⟩, Or.inr ((h.apply_eq_getElem_iff _).mpr (Or.inr ⟨by omega, rfl⟩))⟩]

/-- Let `φ` be an isomorphism from `L(H)` to the subgraph of `G` on `K`, and let `P` be a path from
`p₁` to `p₂` outside `K`. Let `c₁ ≠ c₂` be nonadjacent vertices of `H`. Suppose that `p₁` is
adjacent to the vertices of `K` given by the edges at `c₁`, that `p₂` is adjacent to those given by
the edges at `c₂`, and that these are the only edges between `P` and `K`. Then there are a graph
`D`, which is `H` with a new track `q` from `c₁` to `c₂`, and an isomorphism from `L(D)` to the
subgraph of `G` on `K ∪ V(P)`. It sends each old edge of `H` to its image under `φ`. -/
theorem exists_branchExtension_lineGraph_iso [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {K : Set V} (φ : H.lineGraph ≃g G.induce K) {P : List V} {p₁ p₂ : V}
    (hP : IsPathFrom G P p₁ p₂) (hPK : ∀ x ∈ P, x ∉ K) {c₁ c₂ : W} (hc : c₁ ≠ c₂)
    (hn : ¬ H.Adj c₁ c₂)
    (hatt : ∀ x ∈ P, ∀ e : H.edgeSet, G.Adj x (φ e) ↔
      x = p₁ ∧ c₁ ∈ (e : Sym2 W) ∨ x = p₂ ∧ c₂ ∈ (e : Sym2 W)) :
    ∃ (n : ℕ) (D : SimpleGraph (Fin n)) (ρ : W → Fin n) (q : List (Fin n))
      (ψ : D.lineGraph ≃g G.induce (K ∪ {x : V | x ∈ P})),
      IsBranchExtension H c₁ c₂ D ρ q ∧ q.length = P.length + 1 ∧
      ∀ (e : H.edgeSet) (he : Sym2.map ρ e ∈ D.edgeSet), (ψ ⟨Sym2.map ρ e, he⟩ : V) = φ e := by
  classical
  have hpos := hP.isPathList.length_pos
  obtain ⟨n, D, ρ, q, hext, hq⟩ := exists_isBranchExtension H hc hpos
  have hl : q.length - 1 = P.length := by omega
  -- the edges of `D` and the vertices of `K ∪ V(P)` are both given by `H.edgeSet` and the positions
  -- on `P`
  let E : H.edgeSet ⊕ Fin (q.length - 1) ≃ D.edgeSet :=
    ((Equiv.Set.image _ _ (Sym2.map.injective hext.inj)).sumCongr
      (Equiv.ofInjective _ (trackEdgeAt_injective q hext.track.nodup))).trans
    ((Equiv.Set.union (trackEdges_eq_range q ▸ hext.disjoint_trackEdges hn)).symm.trans
      (Set.equivOfEq (by rw [hext.edges, trackEdges_eq_range])))
  let C : H.edgeSet ⊕ Fin (q.length - 1) ≃ (K ∪ {x : V | x ∈ P} : Set V) :=
    (φ.toEquiv.sumCongr ((finCongr hl).trans (hP.nodup.getEquiv P))).trans
      (Equiv.Set.union (t := {x | x ∈ P}) (Set.disjoint_right.mpr hPK)).symm
  let ρ' : SimpleGraph.Copy H D := ⟨⟨ρ, hext.map_adj _ _⟩, hext.inj⟩
  have hmix : ∀ (e : H.edgeSet) (i : Fin (q.length - 1)),
      D.lineGraph.Adj (E (.inl e)) (E (.inr i)) ↔ G.Adj (C (.inl e)) (C (.inr i)) := by
    intro e i
    have hP0 : P[i.val] = p₁ ↔ i.val = 0 := by
      rw [← getElem_zero_of_head? hP.head?_eq hpos, hP.nodup.getElem_inj_iff]
    have hPl : P[i.val] = p₂ ↔ i.val + 1 = P.length := by
      rw [← getElem_last_of_getLast? hP.getLast?_eq hpos, hP.nodup.getElem_inj_iff]
      omega
    refine SimpleGraph.lineGraph_adj_iff_exists.trans
      (Iff.trans ?_ ((hatt _ (List.getElem_mem _) e).symm.trans (G.adj_comm _ _)))
    rw [hP0, hPl, and_iff_right (E.injective.ne Sum.inl_ne_inr), ← hl]
    exact hext.exists_mem_iff e i
  have hadj : ∀ a b, (G.induce (K ∪ {x : V | x ∈ P})).Adj (C a) (C b) ↔
      D.lineGraph.Adj (E a) (E b) := by
    rintro (e | i) (f | j)
    · exact φ.map_adj_iff.trans ρ'.toLineGraphEmbedding.map_adj_iff.symm
    · exact (hmix e j).symm
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm _ (E _)]
      exact (hmix f i).symm
    · exact (hP.adj_iff (hl ▸ i.isLt) (hl ▸ j.isLt)).trans
        (lineGraph_trackEdgeAt_adj_iff D q hext.track.nodup (fun k => (E (.inr k)).property)
          i j).symm
  refine ⟨n, D, ρ, q, ⟨E.symm.trans C, fun {x y} => ?_⟩, hext, hq, fun e he => ?_⟩
  · simpa using hadj (E.symm x) (E.symm y)
  · exact congrArg (fun a => (C a : V)) (E.symm_apply_apply (.inl e))

end PaperLib.PerfectGraph
