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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Paths that copy the ends of a path

Let `P` be a path of a knot, or a rung of a strip, and let `F` be the vertex set of a path `R` from
`r` to `s`. The attachment theorem for knots gives two ways in which `R` can see the rest of the
knot. Either `r` has the same neighbours as one end `c` of `P` and `s` attaches to the rest of `P`,
or `r` and `s` have the same neighbours as the two ends of `P`. This file defines these two patterns
on any set `M` of vertices. For a striation they are first shown on two antirungs and then on all
antistrips.

## Main definitions

* `IsPathCopyingEnd`: a path that copies one end of `P`
* `IsPathCopyingEnds`: a path that copies both ends of `P`

## Main results

* `IsPathCopyingEnds.reverse`: reversing the path and exchanging the ends
* `IsPathCopyingEnd.of_cover`, `IsPathCopyingEnds.of_cover`: putting together the pattern on pieces
  of `M`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {F M M' : Set V} {P R R' : List V} {a b c r s r' s' : V}

/-! ### Copying one end -/

/-- An end of a path lies on the path. Here `c` is the first or the last vertex of `P`. -/
theorem mem_of_isPathFrom_or {P : List V} {c d : V} (h : IsPathFrom G P c d ∨ IsPathFrom G P d c) :
    c ∈ P :=
  h.elim (fun h => h.ends_mem.1) fun h => h.ends_mem.2

/-- The path `R` from `r` to `s` has vertex set `F` and copies the end `c` of the path `P` on the
set `M`. In `M`, the vertex `r` has the same neighbours as `c`, and the other vertices of `R` have
none. On `P` minus `c`, the vertex `s` has a neighbour, and the other vertices of `R` have none. -/
structure IsPathCopyingEnd (G : SimpleGraph V) (F : Set V) (P : List V) (c : V) (M : Set V)
    (R : List V) (r s : V) : Prop where
  /-- The list `R` is a path from `r` to `s`. -/
  isPathFrom : IsPathFrom G R r s
  /-- The vertex set of `R` is `F`. -/
  vertices_eq : {v : V | v ∈ R} = F
  /-- In `M`, the vertex `r` has the same neighbours as `c`. -/
  adj_iff : ∀ w ∈ M, (G.Adj r w ↔ G.Adj c w)
  /-- No vertex of `F` other than `r` has a neighbour in `M`. -/
  not_adj : ∀ f ∈ F, f ≠ r → ∀ w ∈ M, ¬ G.Adj f w
  /-- The vertex `s` has a neighbour on `P` other than `c`. -/
  exists_adj : ∃ v ∈ P, v ≠ c ∧ G.Adj s v
  /-- No vertex of `F` other than `s` has a neighbour on `P` other than `c`. -/
  not_adj_path : ∀ f ∈ F, f ≠ s → ∀ v ∈ P, v ≠ c → ¬ G.Adj f v

/-- The ends of a path that copies one end of `P` lie in its vertex set. -/
theorem IsPathCopyingEnd.ends_mem (h : IsPathCopyingEnd G F P c M R r s) : r ∈ F ∧ s ∈ F := by
  obtain ⟨hr, hs⟩ := h.isPathFrom.ends_mem
  exact ⟨h.vertices_eq.subset hr, h.vertices_eq.subset hs⟩

/-- A path that copies one end of `P` on `M` does so on every subset of `M`. -/
theorem IsPathCopyingEnd.mono (h : IsPathCopyingEnd G F P c M R r s) (hM : M' ⊆ M) :
    IsPathCopyingEnd G F P c M' R r s :=
  ⟨h.isPathFrom, h.vertices_eq, fun w hw => h.adj_iff w (hM hw),
    fun f hf hfr w hw => h.not_adj f hf hfr w (hM hw), h.exists_adj, h.not_adj_path⟩

/-- Let the path `R` copy the end `c` of `P` on `M`. If every vertex of `M'` lies in a set on which
some path with the same ends copies `c`, then `R` copies `c` on `M'`. -/
theorem IsPathCopyingEnd.of_cover (h : IsPathCopyingEnd G F P c M R r s)
    (hM' : ∀ w ∈ M', ∃ N R', w ∈ N ∧ IsPathCopyingEnd G F P c N R' r s) :
    IsPathCopyingEnd G F P c M' R r s := by
  refine ⟨h.isPathFrom, h.vertices_eq, fun w hw => ?_, fun f hf hfr w hw => ?_, h.exists_adj,
    h.not_adj_path⟩ <;> obtain ⟨N, R', hwN, h'⟩ := hM' w hw
  · exact h'.adj_iff w hwN
  · exact h'.not_adj f hf hfr w hwN

/-! ### Copying both ends -/

/-- The path `R` from `r` to `s` has odd length and vertex set `F`, and it copies the vertices `a`
and `b` on the set `M`. In `M`, the vertex `r` has the same neighbours as `a`, the vertex `s` has
the same neighbours as `b`, and the interior of `R` has none. -/
structure IsPathCopyingEnds (G : SimpleGraph V) (F : Set V) (a b : V) (M : Set V) (R : List V)
    (r s : V) : Prop where
  /-- The list `R` is a path from `r` to `s`. -/
  isPathFrom : IsPathFrom G R r s
  /-- The vertex set of `R` is `F`. -/
  vertices_eq : {v : V | v ∈ R} = F
  /-- The path `R` has odd length. -/
  odd : Odd (pathLength R)
  /-- In `M`, the vertex `r` has the same neighbours as `a`. -/
  adj_iff_first : ∀ w ∈ M, (G.Adj r w ↔ G.Adj a w)
  /-- In `M`, the vertex `s` has the same neighbours as `b`. -/
  adj_iff_last : ∀ w ∈ M, (G.Adj s w ↔ G.Adj b w)
  /-- No vertex of `F` other than `r` and `s` has a neighbour in `M`. -/
  not_adj : ∀ f ∈ F, f ≠ r → f ≠ s → ∀ w ∈ M, ¬ G.Adj f w

/-- The ends of a path that copies `a` and `b` lie in its vertex set. -/
theorem IsPathCopyingEnds.ends_mem (h : IsPathCopyingEnds G F a b M R r s) : r ∈ F ∧ s ∈ F := by
  obtain ⟨hr, hs⟩ := h.isPathFrom.ends_mem
  exact ⟨h.vertices_eq.subset hr, h.vertices_eq.subset hs⟩

/-- Let a path with vertex set `F` copy `a` and `b` on `M`. A vertex of `M` that sees `a` or `b` has
a neighbour in `F`. -/
theorem IsPathCopyingEnds.exists_adj (h : IsPathCopyingEnds G F a b M R r s) {w : V} (hw : w ∈ M)
    (hab : G.Adj a w ∨ G.Adj b w) : ∃ f ∈ F, G.Adj w f :=
  hab.elim (fun ha => ⟨r, h.ends_mem.1, ((h.adj_iff_first w hw).mpr ha).symm⟩)
    fun hb => ⟨s, h.ends_mem.2, ((h.adj_iff_last w hw).mpr hb).symm⟩

/-- If the path `R` copies `a` and `b`, then its reverse copies `b` and `a`. -/
theorem IsPathCopyingEnds.reverse (h : IsPathCopyingEnds G F a b M R r s) :
    IsPathCopyingEnds G F b a M R.reverse s r where
  isPathFrom := h.isPathFrom.reverse
  vertices_eq := (Set.ext fun _ => List.mem_reverse).trans h.vertices_eq
  odd := by rw [pathLength_reverse]; exact h.odd
  adj_iff_first := h.adj_iff_last
  adj_iff_last := h.adj_iff_first
  not_adj f hf hfs hfr := h.not_adj f hf hfr hfs

/-- A path that copies `a` and `b` on `M` does so on every subset of `M`. -/
theorem IsPathCopyingEnds.mono (h : IsPathCopyingEnds G F a b M R r s) (hM : M' ⊆ M) :
    IsPathCopyingEnds G F a b M' R r s :=
  ⟨h.isPathFrom, h.vertices_eq, h.odd, fun w hw => h.adj_iff_first w (hM hw),
    fun w hw => h.adj_iff_last w (hM hw), fun f hf hfr hfs w hw => h.not_adj f hf hfr hfs w (hM hw)⟩

/-- Let the path `R` copy `a` and `b` on `M`. If every vertex of `M'` lies in a set on which some
path with the same ends copies `a` and `b`, then `R` copies them on `M'`. -/
theorem IsPathCopyingEnds.of_cover (h : IsPathCopyingEnds G F a b M R r s)
    (hM' : ∀ w ∈ M', ∃ N R', w ∈ N ∧ IsPathCopyingEnds G F a b N R' r s) :
    IsPathCopyingEnds G F a b M' R r s := by
  refine ⟨h.isPathFrom, h.vertices_eq, h.odd, fun w hw => ?_, fun w hw => ?_,
    fun f hf hfr hfs w hw => ?_⟩ <;> obtain ⟨N, R', hwN, h'⟩ := hM' w hw
  · exact h'.adj_iff_first w hwN
  · exact h'.adj_iff_last w hwN
  · exact h'.not_adj f hf hfr hfs w hwN

/-- Let two paths with the same vertex set copy `a` and `b` on `M`. If some vertex of `M` is
adjacent to `a` and not to `b`, then the two paths start at the same vertex. -/
theorem IsPathCopyingEnds.first_eq (h : IsPathCopyingEnds G F a b M R r s)
    (h' : IsPathCopyingEnds G F a b M R' r' s') {z : V} (hz : z ∈ M) (haz : G.Adj a z)
    (hbz : ¬ G.Adj b z) : r = r' := by
  have hrz : G.Adj r z := (h.adj_iff_first z hz).mpr haz
  by_contra hne
  by_cases hrs : r = s'
  · rw [hrs] at hrz
    exact hbz ((h'.adj_iff_last z hz).mp hrz)
  · exact h'.not_adj r h.ends_mem.1 hne hrs z hz hrz

/-- Let a path with vertex set `F` copy `a` and `b` on `M`, where `a` and `b` both have a neighbour
in `M`. Then its two ends are the vertices of `F` with a neighbour in `M`. -/
theorem IsPathCopyingEnds.ends_eq (h : IsPathCopyingEnds G F a b M R r s)
    (ha : ∃ w ∈ M, G.Adj a w) (hb : ∃ w ∈ M, G.Adj b w) :
    ({r, s} : Set V) = {f ∈ F | ∃ w ∈ M, G.Adj f w} := by
  refine Set.ext fun f => ⟨?_, fun ⟨hf, w, hw, hfw⟩ => ?_⟩
  · rintro (hf | hf)
    · rw [hf]
      exact ⟨h.ends_mem.1, ha.imp fun w hw => ⟨hw.1, (h.adj_iff_first w hw.1).mpr hw.2⟩⟩
    · rw [hf]
      exact ⟨h.ends_mem.2, hb.imp fun w hw => ⟨hw.1, (h.adj_iff_last w hw.1).mpr hw.2⟩⟩
  · by_contra hne
    exact h.not_adj f hf (fun hfr => hne (Or.inl hfr)) (fun hfs => hne (Or.inr hfs)) w hw hfw

/-! ### Examples -/

section Examples

/-- The graph on `Fin 5` with the edges `01, 02, 23, 34, 41`. The path `34` copies the vertices `0`
and `1` on `{2}`. -/
private def copyWitness : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ ([(0, 1), (0, 2), (2, 3), (3, 4), (4, 1)] : List _)

private instance : DecidableRel copyWitness.Adj := fun x y => by unfold copyWitness; infer_instance

/-- The path `34` copies the end `0` of the path `01` on `{2}`, since `3` sees `2` and `4` sees `1`.
-/
example : IsPathCopyingEnd copyWitness {3, 4} [0, 1] 0 {2} [3, 4] 3 4 where
  isPathFrom := isPathFrom_pair (by decide)
  vertices_eq := by ext; simp
  adj_iff := by decide
  not_adj := by decide
  exists_adj := by decide
  not_adj_path := by decide

/-- The path `34` copies both ends of the path `01` on `{2}`. -/
example : IsPathCopyingEnds copyWitness {3, 4} 0 1 {2} [3, 4] 3 4 where
  isPathFrom := isPathFrom_pair (by decide)
  vertices_eq := by ext; simp
  odd := by decide
  adj_iff_first := by decide
  adj_iff_last := by decide
  not_adj := by decide

end Examples

end PaperLib.PerfectGraph
