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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.PenultimateVertex.AntipathNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.LastCompleteIndex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.OddEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.PenultimateVertex
import Mathlib.Tactic.TypeStar

/-!
# A shortest counterexample

This file packages the path part of a counterexample to the odd edge count theorem, with `X`, `Y`
and `z` fixed. In a counterexample with a shortest path, the first path vertex is the only vertex of
the path complete to `X`. Here `X` and `Y` need not be disjoint.

## Main definitions

* `EvenEdgePathConfig`: the path part of a counterexample

## Main results

* `first_unique_of_shortest`: `p₁` is the only `X`-complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- For fixed `X`, `Y` and `z`, an odd path `p₁-⋯-pₙ` of length more than one, off `X` and `Y` and
not containing `z`, such that `p₁` is `X`-complete, `pₙ` is the only `Y`-complete vertex, `z` has no
neighbour on the path, and the number of `X`-complete edges is even. -/
@[ext] structure EvenEdgePathConfig (G : SimpleGraph V) (X Y : Set V) (z : V) where
  /-- The vertex list of the odd path `P` in the counterexample. -/
  p : List V
  /-- The first endpoint of `p`, which is `X`-complete. -/
  p₁ : V
  /-- The last endpoint of `p`, which is the unique `Y`-complete vertex on `p`. -/
  pₙ : V
  /-- The list `p` is a path from `p₁` to `pₙ`. -/
  isPathFrom : IsPathFrom G p p₁ pₙ
  /-- The path has odd length. -/
  odd_pathLength : Odd (pathLength p)
  /-- The path has length more than one. -/
  one_lt_pathLength : 1 < pathLength p
  /-- No vertex of the path lies in `X`. -/
  notMem_X : ∀ w ∈ p, w ∉ X
  /-- No vertex of the path lies in `Y`. -/
  notMem_Y : ∀ w ∈ p, w ∉ Y
  /-- The first vertex `p₁` is complete to `X`. -/
  vertexComplete_p₁ : VertexComplete G p₁ X
  /-- The last vertex `pₙ` is the only vertex of the path complete to `Y`. -/
  vertexComplete_Y_iff : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)
  /-- The vertex `z` is not on the path. -/
  z_notMem : z ∉ p
  /-- The vertex `z` has no neighbour on the path. -/
  vertexAnticomplete_z : VertexAnticomplete G z {w : V | w ∈ p}
  /-- The number of `X`-complete edges of the path is even. -/
  even_ncard : Even {e : Sym2 V | ∃ u ∈ p, ∃ w ∈ p,
    e = s(u, w) ∧ EdgeComplete G X u w}.ncard

/-- Neither the last vertex `pₙ` nor the penultimate vertex `p[p.length - 2]` of an
`EvenEdgePathConfig` is complete to `X`. -/
private theorem not_complete_last_and_penultimate [Finite V]
    {G : SimpleGraph V} (hG : InF7 G) {X Y : Set V}
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hXYa : AnticonnectedSet G (X ∪ Y))
    {z : V} (hzXY : z ∉ X ∪ Y) (hzXYcomp : VertexComplete G z (X ∪ Y))
    (c : EvenEdgePathConfig G X Y z) (hlen3 : 3 ≤ c.p.length) :
    ¬ VertexComplete G c.pₙ X ∧ ¬ VertexComplete G (c.p[c.p.length - 2]'(by omega)) X := by
  classical
  have hp₁mem : c.p₁ ∈ c.p := List.mem_of_mem_head? c.isPathFrom.head?_eq
  have hpₙmem : c.pₙ ∈ c.p := List.mem_of_mem_getLast? c.isPathFrom.getLast?_eq
  have hp₁nepₙ : c.p₁ ≠ c.pₙ := isPathFrom_ends_ne c.isPathFrom (Nat.le_of_lt c.one_lt_pathLength)
  have hzX : VertexComplete G z X := fun x hx => hzXYcomp x (Or.inl hx)
  have hpₙX : ¬ VertexComplete G c.pₙ X := fun hcomplete =>
    (Nat.not_odd_iff_even.mpr c.even_ncard) (odd_complete_edges_of_complete_ends
      G hG.isBerge X hXa c.p c.p₁ c.pₙ c.isPathFrom c.odd_pathLength c.notMem_X
      c.vertexComplete_p₁ hcomplete z hzX c.vertexAnticomplete_z)
  have hlast1 : c.p.dropLast.getLast? = some (c.p[c.p.length - 2]'(by omega)) :=
    dropLast_getLast?_eq c.p (by omega)
  have hYne : Y.Nonempty := by
    by_contra hne
    have hYempty : Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hp₁nepₙ ((c.vertexComplete_Y_iff c.p₁ hp₁mem).mp (by simp [hYempty, VertexComplete]))
  have hpₙXY : c.pₙ ∉ X ∪ Y := fun h => h.elim (c.notMem_X c.pₙ hpₙmem) (c.notMem_Y c.pₙ hpₙmem)
  have hpₙY : VertexComplete G c.pₙ Y := (c.vertexComplete_Y_iff c.pₙ hpₙmem).mpr rfl
  obtain ⟨y, hyY, q, hq, hqint, hqintne⟩ :=
    exists_antipath_to_Y_with_interior_in_X G X Y hXYa hYne c.pₙ hpₙXY hpₙY hpₙX
  let x₁ : V := (interior q).head hqintne
  refine ⟨hpₙX, fun hcomplete => ?_⟩
  have h174 := not_adj_penultimate_first_interior G hG c.p c.p₁ (c.p[c.p.length - 2]'(by omega))
    c.pₙ c.isPathFrom.isPathList c.one_lt_pathLength c.isPathFrom.head?_eq
    c.isPathFrom.getLast?_eq hlast1 X Y c.notMem_X c.notMem_Y hYa c.vertexComplete_p₁
    c.vertexComplete_Y_iff z hzXY c.z_notMem hzXYcomp c.vertexAnticomplete_z y x₁ hyY
    q hq hqint (List.head?_eq_some_head hqintne)
  exact h174 (hcomplete x₁ (hqint x₁ (List.head_mem hqintne)))

/-- If the maximum `X`-complete index `m` is even and at most `p.length - 3` in a shortest
`EvenEdgePathConfig`, then `m = 0`. -/
private theorem max_complete_index_eq_zero {G : SimpleGraph V} {X Y : Set V} {z : V}
    (c : EvenEdgePathConfig G X Y z)
    (hmin : ∀ d : EvenEdgePathConfig G X Y z, d.p.length < c.p.length → False)
    {m : ℕ} (hm : m < c.p.length) (hmle : m ≤ c.p.length - 3) (hmEven : Even m)
    (hmX : VertexComplete G (c.p[m]'hm) X)
    (hmax : ∀ k (hk : k < c.p.length), VertexComplete G (c.p[k]'hk) X → k ≤ m) :
    m = 0 := by
  by_contra hmne
  have hpos : 0 < c.p.length := path_length_pos c.isPathFrom.isPathList
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ :=
    getElem_last_of_getLast? c.isPathFrom.getLast?_eq hpos
  let t : List V := (c.p.drop m).take ((c.p.length - 1) - m + 1)
  have htFrom₀ := isPathFrom_slice c.isPathFrom.isPathList (by omega : m < c.p.length - 1)
    (by omega : c.p.length - 1 < c.p.length)
  have htFrom : IsPathFrom G t (c.p[m]'hm) c.pₙ := by simpa [t, hpLast] using htFrom₀
  have htlen : t.length = (c.p.length - 1) - m + 1 :=
    length_slice c.p (by omega) (by omega)
  have htplen : pathLength t = pathLength c.p - m := by
    rw [pathLength.eq_1, htlen, pathLength.eq_1]; omega
  have htodd : Odd (pathLength t) := by
    obtain ⟨r, hr⟩ := c.odd_pathLength
    obtain ⟨s, hs⟩ := hmEven
    have hsr : s ≤ r := by
      have hpl := pathLength.eq_1 c.p; rw [hr] at hpl; rw [hs] at hmle; omega
    exact ⟨r - s, by rw [htplen, hr, hs]; omega⟩
  have htsub : ∀ w ∈ t, w ∈ c.p := fun w hw => List.drop_subset _ _ (List.take_subset _ _ hw)
  have htXuniq : ∀ w ∈ t, (VertexComplete G w X ↔ w = c.p[m]'hm) := by
    intro w hw
    obtain ⟨k, hk, hmk, -, hkw⟩ := (mem_slice_iff c.p (by omega) (by omega)).mp hw
    refine ⟨fun hwX => ?_, fun h => h ▸ hmX⟩
    have hkm := hmax k hk (hkw ▸ hwX)
    have : k = m := by omega
    subst k; exact hkw.symm
  have htEdgesEmpty : {e : Sym2 V | ∃ u ∈ t, ∃ w ∈ t,
      e = s(u, w) ∧ EdgeComplete G X u w} = ∅ := by
    ext e
    refine ⟨fun ⟨u, hu, w, hw, _, hE⟩ => ?_, fun h => h.elim⟩
    rw [(htXuniq u hu).mp hE.2.1, (htXuniq w hw).mp hE.2.2] at hE
    exact G.irrefl hE.1
  let d : EvenEdgePathConfig G X Y z :=
    { p := t, p₁ := c.p[m]'hm, pₙ := c.pₙ, isPathFrom := htFrom, odd_pathLength := htodd
      one_lt_pathLength := by rw [htplen, pathLength.eq_1]; omega
      notMem_X := fun w hw => c.notMem_X w (htsub w hw)
      notMem_Y := fun w hw => c.notMem_Y w (htsub w hw)
      vertexComplete_p₁ := hmX
      vertexComplete_Y_iff := fun w hw => c.vertexComplete_Y_iff w (htsub w hw)
      z_notMem := fun hz => c.z_notMem (htsub z hz)
      vertexAnticomplete_z := fun w hw => c.vertexAnticomplete_z w (htsub w hw)
      even_ncard := by rw [htEdgesEmpty, Set.ncard_empty]; exact ⟨0, rfl⟩ }
  exact hmin d (by dsimp only [d]; rw [htlen]; omega)

/-- Let `G` be in `F₇`, let `X`, `Y` and `X ∪ Y` be anticonnected, and let `z` outside `X ∪ Y` be
complete to `X ∪ Y`. If `c` is an `EvenEdgePathConfig` with a shortest path, then `p₁` is the only
vertex of the path complete to `X`. -/
theorem first_unique_of_shortest [Finite V]
    (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hXYa : AnticonnectedSet G (X ∪ Y))
    (z : V) (hzXY : z ∉ X ∪ Y) (hzXYcomp : VertexComplete G z (X ∪ Y))
    (c : EvenEdgePathConfig G X Y z)
    (hmin : ∀ d : EvenEdgePathConfig G X Y z, d.p.length < c.p.length → False) :
    ∀ w ∈ c.p, (VertexComplete G w X ↔ w = c.p₁) := by
  classical
  have hlen3 : 3 ≤ c.p.length := by
    have hlong := c.one_lt_pathLength; rw [pathLength.eq_1] at hlong; omega
  obtain ⟨hpₙX, hpn1X⟩ :=
    not_complete_last_and_penultimate hG hXa hYa hXYa hzXY hzXYcomp c hlen3
  have hpos : 0 < c.p.length := path_length_pos c.isPathFrom.isPathList
  have hp₀ : c.p[0]'hpos = c.p₁ := getElem_zero_of_head? c.isPathFrom.head?_eq hpos
  obtain ⟨m, hm, hmX, hmax⟩ := exists_max_complete_index G X c.p hpos (hp₀ ▸ c.vertexComplete_p₁)
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ :=
    getElem_last_of_getLast? c.isPathFrom.getLast?_eq hpos
  have hmle : m ≤ c.p.length - 3 := by
    have hmNotLast : m ≠ c.p.length - 1 := fun heq => hpₙX (by rw [← hpLast]; simpa [heq] using hmX)
    have hmNotPen : m ≠ c.p.length - 2 := fun heq => hpn1X (by simpa [heq] using hmX)
    omega
  have hmEven : Even m := max_complete_index_even_of_even_edges G hG.isBerge X hXa c.p c.p₁
    c.isPathFrom.isPathList c.isPathFrom.head?_eq c.notMem_X c.vertexComplete_p₁ m hm hmX hmax z
    (fun x hx => hzXYcomp x (Or.inl hx)) c.vertexAnticomplete_z c.even_ncard
  have hmzero := max_complete_index_eq_zero c hmin hm hmle hmEven hmX hmax
  intro w hw
  refine ⟨fun hwX => ?_, fun h => h ▸ c.vertexComplete_p₁⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hk0 : k = 0 := by have := hmax k hk hwX; omega
  subst k; exact hp₀

end PaperLib.PerfectGraph
