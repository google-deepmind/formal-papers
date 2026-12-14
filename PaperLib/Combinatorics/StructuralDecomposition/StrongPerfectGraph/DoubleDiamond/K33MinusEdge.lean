/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The line graph of `K₃,₃` minus an edge

`K₃,₃` with one edge removed is a bipartite subdivision of `K₄`, with branch-vertices the four
vertices of degree three. So its line graph is an appearance of `K₄` with eight vertices. This file
shows that eight vertices of `G` inducing this line graph contradict membership in `F₃`. It is used
to rule out one of the two pairings in the proof about the class `F₆`.

## Main definitions

* `k33eRel`: the raw edge relation of `K₃,₃` minus an edge
* `K33eAdj`: its symmetric form
* `k33MinusEdge`: `K₃,₃` minus an edge
* `lkIdx`: the eight edges of `K₃,₃` minus an edge
* `LineK33eAdj`: the adjacency of its line graph
* `lineK33MinusEdge`: the line graph of `K₃,₃` minus an edge

## Main results

* `not_inF3_of_lineK33MinusEdge`: eight such vertices rule out `F₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-! ### Generic facts about short tracks -/

/-- A two-vertex track has exactly one edge. -/
private theorem trackEdges_pair {W : Type*} (a b : W) : trackEdges [a, b] = {s(a, b)} := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlen : ([a, b] : List W).length = 2 := rfl
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  · rintro rfl
    exact ⟨0, by simp, rfl⟩

/-- A three-vertex track has exactly two edges. -/
private theorem trackEdges_triple {W : Type*} (a b c : W) :
    trackEdges [a, b, c] = {s(a, b), s(b, c)} := by
  ext e
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlen : ([a, b, c] : List W).length = 3 := rfl
    have hi0 : i = 0 ∨ i = 1 := by omega
    rcases hi0 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨1, by simp, rfl⟩

/-- If consecutive entries of `q` are adjacent in `D`, then every edge of the track `q` is an edge
of `D`. -/
private theorem trackEdges_subset_edgeSet_of_isChain {W : Type*} {D : SimpleGraph W} {q : List W}
    (h : q.IsChain D.Adj) : trackEdges q ⊆ D.edgeSet := by
  rintro e ⟨i, hi, rfl⟩
  exact List.isChain_iff_getElem.mp h i hi

/-! ### `K₃,₃ \ e` on `Fin 6`

`0, 1, 2 = x₀, x₁, x₂` and `3, 4, 5 = y₀, y₁, y₂`; the deleted edge is `x₂y₂ = s(2,5)`. -/

/-- The edge relation of `K₃,₃` minus the edge `x₂y₂`, in one direction. -/
private def k33eRel (x y : Fin 6) : Bool :=
  ((x == 0 || x == 1) && (y == 3 || y == 4 || y == 5)) ||
  (x == 2 && (y == 3 || y == 4))

/-- The edge relation of `K₃,₃` minus the edge `x₂y₂`, made symmetric. -/
private def K33eAdj (x y : Fin 6) : Prop := k33eRel x y = true ∨ k33eRel y x = true

private instance : DecidableRel K33eAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- **`K₃,₃ \ e`**: the complete bipartite graph `K₃,₃` with one edge deleted. -/
private def k33MinusEdge : SimpleGraph (Fin 6) where
  Adj := K33eAdj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel k33MinusEdge.Adj := inferInstanceAs (DecidableRel K33eAdj)

/-- `K₃,₃ \ e` is bipartite: the `x`'s get colour `0`, the `y`'s colour `1`. -/
private theorem k33MinusEdge_bipartite : k33MinusEdge.IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk ![0, 0, 0, 1, 1, 1] ?_⟩
  intro u v h
  revert h
  revert u v
  decide

/-- The eight edges of `K₃,₃ \ e`. -/
private def eightEdges : Set (Sym2 (Fin 6)) :=
  {s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4)}

private theorem k33MinusEdge_edgeSet : k33MinusEdge.edgeSet = eightEdges := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [SimpleGraph.mem_edgeSet, eightEdges, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a b
    decide

/-! ### `K₃,₃ \ e` as a subdivision of `K₄`

The branch vertices are `x₀, x₁, y₀, y₁`; the edges `x₀x₁` and `y₀y₁` of the `K₄` they carry
are subdivided by `y₂` and `x₂` respectively. -/

/-- The branch-vertex injection `V(K₄) → V(K₃,₃ \ e)`. -/
private def k33eIota : Fin 4 → Fin 6 := ![0, 1, 3, 4]

/-- The six tracks of the subdivision, in both orientations.  Four of them are single edges;
the two tracks for the opposite pair `{0,1}`, `{2,3}` of `K₄`-edges pass through `y₂ = 5` and
`x₂ = 2`. -/
private def k33eTrack : Fin 4 → Fin 4 → List (Fin 6)
  | 0, 1 => [0, 5, 1]
  | 1, 0 => [1, 5, 0]
  | 0, 2 => [0, 3]
  | 2, 0 => [3, 0]
  | 0, 3 => [0, 4]
  | 3, 0 => [4, 0]
  | 1, 2 => [1, 3]
  | 2, 1 => [3, 1]
  | 1, 3 => [1, 4]
  | 3, 1 => [4, 1]
  | 2, 3 => [3, 2, 4]
  | 3, 2 => [4, 2, 3]
  | _, _ => []

/-- **`K₃,₃ \ e` is a subdivision of `K₄`.** -/
private theorem k33MinusEdge_isSubdivision : IsSubdivision (⊤ : SimpleGraph (Fin 4))
    k33MinusEdge := by
  have h2 : ∀ u v : Fin 4, u ≠ v →
      (k33eTrack u v ≠ [] ∧ (k33eTrack u v).Nodup ∧ (k33eTrack u v).IsChain k33MinusEdge.Adj ∧
       (k33eTrack u v).head? = some (k33eIota u) ∧
       (k33eTrack u v).getLast? = some (k33eIota v)) := by decide
  refine ⟨k33eIota, k33eTrack, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- each `T u v` is a track from `ι u` to `ι v`
    intro u v huv
    rw [SimpleGraph.top_adj] at huv
    obtain ⟨q1, q2, q3, q4, q5⟩ := h2 u v huv
    exact ⟨⟨q1, q2, fun i hi => List.isChain_iff_getElem.mp q3 i hi⟩, q4, q5⟩
  · -- each track has at least one edge
    intro u v huv
    rw [SimpleGraph.top_adj] at huv
    revert huv; revert u v; decide
  · -- reversing the edge reverses the track
    intro u v huv
    rw [SimpleGraph.top_adj] at huv
    revert huv; revert u v; decide
  · -- distinct tracks meet only in their ends
    intro u v u' v' huv huv' hs
    rw [SimpleGraph.top_adj] at huv huv'
    revert hs; revert huv'; revert huv; revert u v u' v'; decide
  · -- no internal vertex of a track is a branch vertex
    intro u v huv
    rw [SimpleGraph.top_adj] at huv
    revert huv; revert u v; decide
  · -- every vertex is a branch vertex or internal to a track
    intro w
    have : (∃ u, w = k33eIota u) ∨
        ∃ u v : Fin 4, u ≠ v ∧ w ∈ trackInterior (k33eTrack u v) := by revert w; decide
    rcases this with h | ⟨u, v, huv, hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, v, by rw [SimpleGraph.top_adj]; exact huv, hw⟩
  · -- the tracks carry exactly the edges of `K₃,₃ \ e`
    apply Set.Subset.antisymm
    · rw [k33MinusEdge_edgeSet]
      intro e he
      simp only [eightEdges, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      simp only [Set.mem_iUnion]
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 2, by decide, 0, by decide, rfl⟩
      · exact ⟨0, 3, by decide, 0, by decide, rfl⟩
      · exact ⟨0, 1, by decide, 0, by decide, rfl⟩
      · exact ⟨1, 2, by decide, 0, by decide, rfl⟩
      · exact ⟨1, 3, by decide, 0, by decide, rfl⟩
      · exact ⟨1, 0, by decide, 0, by decide, rfl⟩
      · exact ⟨3, 2, by decide, 1, by decide, rfl⟩
      · exact ⟨2, 3, by decide, 1, by decide, rfl⟩
    · intro e he
      simp only [Set.mem_iUnion] at he
      obtain ⟨u, v, huv, he⟩ := he
      rw [SimpleGraph.top_adj] at huv
      obtain ⟨-, -, q3, -⟩ := h2 u v huv
      exact trackEdges_subset_edgeSet_of_isChain q3 he

/-- `K₃,₃ \ e` is a bipartite subdivision of `K₄`. -/
private theorem k33MinusEdge_isBipartiteSubdivision :
    IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 4)) k33MinusEdge :=
  ⟨k33MinusEdge_isSubdivision, k33MinusEdge_bipartite⟩

/-! ### `L(K₃,₃ \ e)` on `Fin 8`

Its eight vertices are the eight edges `xᵢyⱼ` of `K₃,₃ \ e` (all `(i, j)` except `(2,2)`), two
being adjacent exactly when the corresponding edges share an end, i.e. when `i = i'` or
`j = j'`. -/

/-- The eight edges of `K₃,₃ \ e`, as pairs `(i, j)` standing for `xᵢyⱼ`. -/
private def lkIdx : Fin 8 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]

/-- The same eight edges, as elements of `Sym2 (Fin 6)`: `(i, j) ↦ s(i, 3 + j)`. -/
private def lkPsi : Fin 8 → Sym2 (Fin 6) :=
  ![s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(1, 4), s(1, 5), s(2, 3), s(2, 4)]

private theorem lkPsi_mem (k : Fin 8) : lkPsi k ∈ k33MinusEdge.edgeSet := by revert k; decide

/-- The eight vertices of `L(K₃,₃ \ e)`. -/
private def lkPsiE (k : Fin 8) : k33MinusEdge.edgeSet := ⟨lkPsi k, lkPsi_mem k⟩

private theorem lkPsiE_inj : Function.Injective lkPsiE := by decide

private theorem lkPsiE_bij : Function.Bijective lkPsiE :=
  (Fintype.bijective_iff_injective_and_card lkPsiE).mpr ⟨lkPsiE_inj, by decide⟩

/-- Two edges of `K₃,₃` minus an edge are adjacent in its line graph if they share an end, that is,
the same `x`-index or the same `y`-index. -/
private def LineK33eAdj (k l : Fin 8) : Prop :=
  k ≠ l ∧ ((lkIdx k).1 = (lkIdx l).1 ∨ (lkIdx k).2 = (lkIdx l).2)

private instance : DecidableRel LineK33eAdj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **`L(K₃,₃ \ e)`** as an abstract graph on eight vertices. -/
private def lineK33MinusEdge : SimpleGraph (Fin 8) where
  Adj := LineK33eAdj
  symm := by
    refine ⟨?_⟩
    intro x y h
    exact ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel lineK33MinusEdge.Adj := inferInstanceAs (DecidableRel LineK33eAdj)

/-- **`lineK33MinusEdge` really is the line graph of `K₃,₃ \ e`.** -/
private noncomputable def lkIsoLine : lineK33MinusEdge ≃g k33MinusEdge.lineGraph where
  toEquiv := Equiv.ofBijective lkPsiE lkPsiE_bij
  map_rel_iff' := by
    intro p q
    dsimp only [Equiv.ofBijective_apply]
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    revert p q
    decide

private theorem lkIdx_ne (k : Fin 8) : lkIdx k ≠ (2, 2) := by revert k; decide

private theorem lkIdx_inj : Function.Injective lkIdx := by decide

private theorem lkIdx_surj : ∀ p : Fin 3 × Fin 3, p ≠ (2, 2) → ∃ k : Fin 8, lkIdx k = p := by decide

/-! ### An appearance of `L(K₃,₃ \ e)` in a graph -/

/-- **Eight vertices of `G` indexed by the edges of `K₃,₃ \ e`, adjacent exactly when the
corresponding edges share an end, induce a copy of `L(K₃,₃ \ e)`.** -/
private theorem lk33e_iso_induce {V : Type*} {G : SimpleGraph V}
    (w : Fin 3 × Fin 3 → V)
    (hne : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q → w p ≠ w q)
    (hadj : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q →
      (G.Adj (w p) (w q) ↔ (p.1 = q.1 ∨ p.2 = q.2))) :
    Nonempty (G.induce (w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)}) ≃g k33MinusEdge.lineGraph) := by
  have hf : ∀ k : Fin 8, w (lkIdx k) ∈ w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)} :=
    fun k => ⟨lkIdx k, lkIdx_ne k, rfl⟩
  set F : Fin 8 → (w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)} : Set V) :=
    fun k => ⟨w (lkIdx k), hf k⟩ with hF
  have hinj : Function.Injective F := by
    intro k l hkl
    by_contra hc
    have hidx : lkIdx k ≠ lkIdx l := fun h => hc (lkIdx_inj h)
    exact hne _ _ (lkIdx_ne k) (lkIdx_ne l) hidx (congrArg Subtype.val hkl)
  have hsurj : Function.Surjective F := by
    rintro ⟨v, p, hp, rfl⟩
    obtain ⟨k, hk⟩ := lkIdx_surj p hp
    exact ⟨k, Subtype.ext (by rw [hF]; simp only [hk])⟩
  have hrel : ∀ k l : Fin 8,
      (G.induce (w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)})).Adj (F k) (F l) ↔ lineK33MinusEdge.Adj k
          l := by
    intro k l
    dsimp only [F, lineK33MinusEdge, LineK33eAdj]
    rw [SimpleGraph.induce_adj]
    by_cases hkl : k = l
    · subst hkl
      exact ⟨fun h => absurd h G.irrefl, fun h => absurd rfl h.1⟩
    · have hidx : lkIdx k ≠ lkIdx l := fun h => hkl (lkIdx_inj h)
      rw [hadj _ _ (lkIdx_ne k) (lkIdx_ne l) hidx]
      exact ⟨fun h => ⟨hkl, h⟩, fun h => h.2⟩
  exact ⟨(⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun {k l} => hrel k l⟩ :
    lineK33MinusEdge ≃g G.induce (w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)})).symm.trans lkIsoLine⟩

/-- **If some induced subgraph of `G` is isomorphic to `L(K₃,₃ \ e)`, then `G ∉ F₃`.** -/
private theorem not_inF3_of_iso {V : Type*} {G : SimpleGraph V}
    {K : Set V} (e : Nonempty (G.induce K ≃g lineK33MinusEdge)) : ¬ InF3 G := by
  classical
  intro hF
  obtain ⟨e⟩ := e
  exact (hF.2 6 k33MinusEdge k33MinusEdge_isBipartiteSubdivision).1 ⟨K, ⟨e.trans lkIsoLine⟩⟩

/-- **If some induced subgraph of `Ḡ` is isomorphic to `L(K₃,₃ \ e)`, then `G ∉ F₃`.** -/
private theorem not_inF3_of_iso_compl {V : Type*} {G : SimpleGraph V}
    {K : Set V} (e : Nonempty (Gᶜ.induce K ≃g lineK33MinusEdge)) : ¬ InF3 G := by
  classical
  intro hF
  obtain ⟨e⟩ := e
  exact (hF.2 6 k33MinusEdge k33MinusEdge_isBipartiteSubdivision).2 ⟨K, ⟨e.trans lkIsoLine⟩⟩

/-- Let `w` map the cells of a `3 × 3` board to `V`. If the eight cells other than `(2, 2)` go to
distinct vertices, adjacent exactly when the cells share a row or a column, then `G` is not in `F₃`.
-/
theorem not_inF3_of_lineK33MinusEdge {V : Type*} {G : SimpleGraph V}
    (w : Fin 3 × Fin 3 → V)
    (hne : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q → w p ≠ w q)
    (hadj : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q →
      (G.Adj (w p) (w q) ↔ (p.1 = q.1 ∨ p.2 = q.2))) :
    ¬ InF3 G := by
  classical
  intro hF
  exact (hF.2 6 k33MinusEdge k33MinusEdge_isBipartiteSubdivision).1
    ⟨w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)}, lk33e_iso_induce w hne hadj⟩

/-- The `Ḡ` twin of `not_inF3_of_lineK33MinusEdge`. -/
private theorem not_inF3_of_lineK33MinusEdge_compl {V : Type*} {G : SimpleGraph V}
    (w : Fin 3 × Fin 3 → V)
    (hne : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q → w p ≠ w q)
    (hadj : ∀ p q, p ≠ (2, 2) → q ≠ (2, 2) → p ≠ q →
      (Gᶜ.Adj (w p) (w q) ↔ (p.1 = q.1 ∨ p.2 = q.2))) :
    ¬ InF3 G := by
  classical
  intro hF
  exact (hF.2 6 k33MinusEdge k33MinusEdge_isBipartiteSubdivision).2
    ⟨w '' {p : Fin 3 × Fin 3 | p ≠ (2, 2)}, lk33e_iso_induce w hne hadj⟩

end PaperLib.PerfectGraph
