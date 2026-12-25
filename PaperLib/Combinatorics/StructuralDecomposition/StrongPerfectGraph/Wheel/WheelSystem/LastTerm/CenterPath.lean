/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Spoke
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import Mathlib.Tactic.TypeStar

/-!
# Paths through the centre

In the situation of the last-term theorem, many arguments start with a path in `B` and put a
neighbour `v` of the centre `z` in front of it, and then `z` itself. The centre has no neighbour in
`B`, so the only thing to check is that `v` has just one neighbour on the path. In the same way,
`z` closes every path between two of its neighbours with internal vertices in `B` to a hole.

## Main results

* `LastTermSetup.isPathFrom_cons`, `LastTermSetup.isPathFrom_cons_cons`: putting `v` and `z` in
  front of a path in `B`
* `LastTermSetup.isCompleteEndsPath`: the paths of this kind that can give a wheel
* `LastTermSetup.isHoleList_cons`: closing a path to a hole with `z`
* `LastTermSetup.exists_odd_antipath`: the odd antipath given by a path `z-c-b-r`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d b r u v w : V} {P : List V}

namespace LastTermSetup

/-- Let `P` be a path in `B` from `u` to `w`, and let `v` be a neighbour of `z` whose only
neighbour on `P` is `u`. Then `v` followed by `P` is a path. -/
theorem isPathFrom_cons (h : LastTermSetup G Y X A B z c d) (hv : G.Adj z v)
    (hP : IsPathFrom G P u w) (hPB : ∀ x ∈ P, x ∈ B) (hadj : ∀ x ∈ P, (G.Adj v x ↔ x = u)) :
    IsPathFrom G (v :: P) v w :=
  hP.cons_of_seesOnly ⟨fun hvP => h.not_adj v (hPB v hvP) hv, hadj⟩

/-- Let `P` be a path in `B` from `u` to `w`, and let `v` be a neighbour of `z` whose only
neighbour on `P` is `u`. Then `z` and `v` followed by `P` form a path. -/
theorem isPathFrom_cons_cons (h : LastTermSetup G Y X A B z c d) (hv : G.Adj z v)
    (hP : IsPathFrom G P u w) (hPB : ∀ x ∈ P, x ∈ B) (hadj : ∀ x ∈ P, (G.Adj v x ↔ x = u)) :
    IsPathFrom G (z :: v :: P) z w :=
  (h.isPathFrom_cons hv hP hPB hadj).cons hv
    (fun hz => (List.mem_cons.mp hz).elim hv.ne fun hz => h.center_notMem (hPB z hz))
    fun x hx hxv => h.not_adj x (hPB x ((List.mem_cons.mp hx).resolve_left hxv))

/-- Let `P` be a path of length at least two between two neighbours of `z`, with all internal
vertices in `B`. Then `z` closes `P` to a hole. -/
theorem isHoleList_cons (h : LastTermSetup G Y X A B z c d) (hP : IsPathFrom G P u v)
    (h2 : 2 ≤ pathLength P) (hu : G.Adj z u) (hv : G.Adj z v) (hPB : ∀ x ∈ interior P, x ∈ B) :
    IsHoleList G (z :: P) :=
  hP.isHoleList_cons h2 hu hv (fun hz => by
    rcases hP.mem_ends_or_mem_of_interior_subset hPB hz with rfl | rfl | hz
    exacts [G.irrefl hu, G.irrefl hv, h.center_notMem hz]) fun x hx => h.not_adj x (hPB x hx)

/-- Let `v` be one of the last two terms, and suppose `v` is not `X`-complete. Let `P` be a path in
`B` with at least three vertices that is a spoke for `v` and `X`. Then `z` and `v` followed by `P`
form a path with complete ends for `X` and `Y`. -/
theorem isCompleteEndsPath (h : LastTermSetup G Y X A B z c d) (hv : v = c ∨ v = d)
    (hvX : ¬ VertexComplete G v X) (hP : IsSpoke G X v P u r) (hPB : ∀ x ∈ P, x ∈ B)
    (h3 : 3 ≤ P.length) : IsCompleteEndsPath G X Y (z :: v :: P) z r := by
  have hzP := h.isPathFrom_cons_cons (hv.elim (· ▸ h.adj_center) (· ▸ h.adj_last)) hP.isPathFrom
    hPB hP.adj_iff
  have hz := (List.nodup_cons.mp hzP.nodup).1
  exact {
    disjoint := Set.disjoint_left.mpr fun x hx => h.term_notMem_hub (Or.inl hx)
    left_nonempty := h.nonempty
    right_nonempty := h.hub_nonempty
    left_anticonnected := h.anticonnected
    right_anticonnected := h.hub_anticonnected
    isCompleteBetween := fun x hx => h.term_hub x (Or.inl hx)
    isPathFrom := hzP
    five_le_length := by simpa using h3
    notMem := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨fun hx => G.irrefl (h.adj_term x (Or.inl hx)), h.center_notMem_hub⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rcases hv with rfl | rfl
        exacts [⟨h.notMem, h.term_notMem_hub (Or.inr rfl)⟩,
          ⟨fun hx => h.last_ne (Or.inl hx) rfl, h.last_notMem_hub⟩]
      · exact ⟨fun hx' => h.term_notMem (Or.inl hx') (hPB x hx),
          fun hx' => h.hub_notMem hx' (hPB x hx)⟩
    vertexComplete_left_iff := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact iff_of_true (fun x hx => h.adj_term x (Or.inl hx)) (Or.inl rfl)
      rw [or_iff_right (ne_of_mem_of_not_mem hx hz)]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact iff_of_false hvX fun hxr => hvX (hxr ▸ hP.complete)
      · exact hP.vertexComplete_iff x hx }

/-- Let `b, r ∈ B` be adjacent, let `b` be adjacent to `c`, and let `r` be `X`-complete. Then there
is an odd antipath from `c` to `b` with all internal vertices in `X`. The path `z-c-b-r` has
`X`-complete ends, and this gives the antipath. -/
theorem exists_odd_antipath [Finite V] (h : LastTermSetup G Y X A B z c d) (hb : b ∈ B)
    (hr : r ∈ B) (hcb : G.Adj c b) (hbr : G.Adj b r) (hrX : VertexComplete G r X) :
    ∃ Q, IsAntipathFrom G Q c b ∧ Odd (pathLength Q) ∧ ∀ x ∈ interior Q, x ∈ X := by
  have hP : IsPathFrom G [z, c, b, r] z r :=
    ⟨isPathList_four_iff.mpr ⟨h.adj_center, hcb, hbr, h.not_adj b hb, h.not_adj r hr,
    h.not_adj_of_vertexComplete hr hrX⟩, rfl, rfl⟩
  obtain ⟨c', b', hcb', hQ⟩ := exists_odd_antipath_of_odd_path h.inF7.toInF5 hP ⟨1, rfl⟩
    (by simp [pathLength]) h.anticonnected (fun x hx => by
      rcases (by simpa [interior] using hx : x = c ∨ x = b) with rfl | rfl
      exacts [h.not_vertexComplete, fun hxX => h.not_adj_of_vertexComplete hb hxX hcb])
    (fun x hx => h.adj_term x (Or.inl hx)) hrX
  obtain ⟨rfl, rfl⟩ : c = c' ∧ b = b' := by simpa using hcb'
  exact hQ

end LastTermSetup

end PaperLib.PerfectGraph
