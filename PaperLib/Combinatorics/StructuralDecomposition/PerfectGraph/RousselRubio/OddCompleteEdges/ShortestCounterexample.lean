/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.PenultimateVertex.NotAdjacent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.LastCompleteIndex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.SingleVertex.OddEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.SingleVertex.PenultimateVertex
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
structure EvenEdgePathConfig (G : SimpleGraph V) (X Y : Set V) (z : V) where
  /-- The vertex list of the odd path `P` in the counterexample. -/
  p : List V
  /-- The first endpoint of `p`, which is `X`-complete. -/
  p₁ : V
  /-- The last endpoint of `p`, which is the unique `Y`-complete vertex on `p`. -/
  pₙ : V
  hp : IsPathFrom G p p₁ pₙ
  hodd : Odd (pathLength p)
  hlong : 1 < pathLength p
  houtX : ∀ w ∈ p, w ∉ X
  houtY : ∀ w ∈ p, w ∉ Y
  hp₁X : VertexComplete G p₁ X
  hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ)
  hzP : z ∉ p
  hzanti : VertexAnticomplete G z {w : V | w ∈ p}
  heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ w ∈ p,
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
  have := Fintype.ofFinite V
  classical
  have hp₁mem : c.p₁ ∈ c.p := mem_of_head?_eq_some c.hp.head?_eq
  have hpₙmem : c.pₙ ∈ c.p := mem_of_getLast?_eq_some c.hp.getLast?_eq
  have hp₁nepₙ : c.p₁ ≠ c.pₙ := isPathFrom_ends_ne c.hp (Nat.le_of_lt c.hlong)
  have hzX : VertexComplete G z X := fun x hx => hzXYcomp x (Or.inl hx)
  have hpₙX : ¬ VertexComplete G c.pₙ X := fun hcomplete =>
    (Nat.not_odd_iff_even.mpr c.heven) (odd_complete_edges_of_complete_ends
      G hG.isBerge X hXa c.p c.p₁ c.pₙ c.hp c.hodd c.houtX c.hp₁X hcomplete z hzX c.hzanti)
  have hlast1 : c.p.dropLast.getLast? = some (c.p[c.p.length - 2]'(by omega)) :=
    dropLast_getLast?_eq c.p (by omega)
  have hYne : Y.Nonempty := by
    by_contra hne
    have hYempty : Y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hp₁nepₙ ((c.hYuniq c.p₁ hp₁mem).mp (by simp [hYempty, VertexComplete]))
  have hpₙXY : c.pₙ ∉ X ∪ Y := fun h => h.elim (c.houtX c.pₙ hpₙmem) (c.houtY c.pₙ hpₙmem)
  have hpₙY : VertexComplete G c.pₙ Y := (c.hYuniq c.pₙ hpₙmem).mpr rfl
  obtain ⟨y, hyY, q, hq, hqint, hqintne⟩ :=
    exists_antipath_to_Y_with_interior_in_X G X Y hXYa hYne c.pₙ hpₙXY hpₙY hpₙX
  let x₁ : V := (interior q).head hqintne
  refine ⟨hpₙX, fun hcomplete => ?_⟩
  have h174 := not_adj_penultimate_of_antipath G hG c.p c.p₁ (c.p[c.p.length - 2]'(by omega))
    c.pₙ c.hp.isPathList c.hlong c.hp.head?_eq c.hp.getLast?_eq hlast1
    X Y c.houtX c.houtY hYa c.hp₁X c.hYuniq z hzXY c.hzP hzXYcomp c.hzanti y x₁ hyY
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
  have hpos : 0 < c.p.length := path_length_pos c.hp.isPathList
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ :=
    getElem_last_of_getLast? c.hp.getLast?_eq hpos
  let t : List V := (c.p.drop m).take ((c.p.length - 1) - m + 1)
  have htFrom₀ := isPathFrom_slice c.hp.isPathList (by omega : m < c.p.length - 1)
    (by omega : c.p.length - 1 < c.p.length)
  have htFrom : IsPathFrom G t (c.p[m]'hm) c.pₙ := by simpa [t, hpLast] using htFrom₀
  have htlen : t.length = (c.p.length - 1) - m + 1 :=
    length_slice c.p (by omega) (by omega)
  have htplen : pathLength t = pathLength c.p - m := by
    rw [pathLength.eq_1, htlen, pathLength.eq_1]; omega
  have htodd : Odd (pathLength t) := by
    obtain ⟨r, hr⟩ := c.hodd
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
    { p := t, p₁ := c.p[m]'hm, pₙ := c.pₙ, hp := htFrom, hodd := htodd
      hlong := by rw [htplen, pathLength.eq_1]; omega
      houtX := fun w hw => c.houtX w (htsub w hw)
      houtY := fun w hw => c.houtY w (htsub w hw)
      hp₁X := hmX
      hYuniq := fun w hw => c.hYuniq w (htsub w hw)
      hzP := fun hz => c.hzP (htsub z hz)
      hzanti := fun w hw => c.hzanti w (htsub w hw)
      heven := by rw [htEdgesEmpty, Set.ncard_empty]; exact ⟨0, rfl⟩ }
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
  have := Fintype.ofFinite V
  classical
  have hlen3 : 3 ≤ c.p.length := by have hlong := c.hlong; rw [pathLength.eq_1] at hlong; omega
  obtain ⟨hpₙX, hpn1X⟩ :=
    not_complete_last_and_penultimate hG hXa hYa hXYa hzXY hzXYcomp c hlen3
  have hpos : 0 < c.p.length := path_length_pos c.hp.isPathList
  have hp₀ : c.p[0]'hpos = c.p₁ := getElem_zero_of_head? c.hp.head?_eq hpos
  obtain ⟨m, hm, hmX, hmax⟩ := exists_max_complete_index G X c.p hpos (hp₀ ▸ c.hp₁X)
  have hpLast : c.p[c.p.length - 1]'(by omega) = c.pₙ :=
    getElem_last_of_getLast? c.hp.getLast?_eq hpos
  have hmle : m ≤ c.p.length - 3 := by
    have hmNotLast : m ≠ c.p.length - 1 := fun heq => hpₙX (by rw [← hpLast]; simpa [heq] using hmX)
    have hmNotPen : m ≠ c.p.length - 2 := fun heq => hpn1X (by simpa [heq] using hmX)
    omega
  have hmEven : Even m := max_complete_index_even_of_even_edges G hG.isBerge X hXa c.p c.p₁
    c.hp.isPathList c.hp.head?_eq c.houtX c.hp₁X m hm hmX hmax z
    (fun x hx => hzXYcomp x (Or.inl hx)) c.hzanti c.heven
  have hmzero := max_complete_index_eq_zero c hmin hm hmle hmEven hmX hmax
  intro w hw
  refine ⟨fun hwX => ?_, fun h => h ▸ c.hp₁X⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  have hk0 : k = 0 := by have := hmax k hk hwX; omega
  subst k; exact hp₀

end PaperLib.PerfectGraph
