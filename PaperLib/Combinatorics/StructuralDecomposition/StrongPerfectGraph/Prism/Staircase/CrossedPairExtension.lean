/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StripEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# Adding a crossed pair to a staircase

Let `x` and `y` be nonadjacent vertices outside a maximal staircase, with `x` complete to `B` and
`y` complete to `A`. If `x` sees some `a ∈ A`, `y` sees some `b ∈ B`, and `a, b` are not adjacent,
then `xb` and `ay` form a new step. So `x` can be added to `A` and `y` to `B`. If some banister sees
`x` only at its first end and `y` only at its last end, this contradicts maximality. This applies to
a leap for a banister that is extended by a vertex at each end. Together with the Roussel–Rubio
lemma it shows how a set that is complete to `A ∪ B` attaches to an odd banister.

## Main results

* `MaximalStaircase.false_of_crossed_pair`: the contradiction from a crossed pair
* `MaximalStaircase.exists_completeEdge_of_odd_banister`: complete edges and vertices of an odd
  banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- Let `(A, C, B)` be the strip of a maximal staircase. Let `x` and `y` be nonadjacent, with `x`
complete to `B` and `y` complete to `A`. Suppose `x` sees `a ∈ A`, `y` sees `b ∈ B`, and `a, b` are
not adjacent. Then there is no banister `r-R-s` of length at least three that avoids `x` and `y`
and on which `x` sees only `r` and `y` sees only `s`. -/
theorem MaximalStaircase.false_of_crossed_pair (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {r s x y a b : V} {R : List V} (hR : IsBanister G A C B r R s) (h3 : 3 ≤ pathLength R)
    (hxy : ¬ G.Adj x y) (hxB : VertexComplete G x B) (hyA : VertexComplete G y A)
    (haA : a ∈ A) (hbB : b ∈ B) (hxa : G.Adj x a) (hyb : G.Adj y b) (hab : ¬ G.Adj a b)
    (hx : SeesOnly G R r x) (hy : SeesOnly G R s y) : False := by
  obtain ⟨hxR, hx⟩ := hx
  obtain ⟨hyR, hy⟩ := hy
  have hS := hMax.stepConnected
  have hxS := hS.notMem_of_vertexComplete_right hxB
  have hyS : y ∉ A ∪ B ∪ C :=
    Set.union_comm B A ▸ hS.swap.notMem_of_vertexComplete_right hyA
  have hxyne : x ≠ y := fun h => hR.ends_ne ⟨a, haA⟩
    ((hx s hR.last_mem).mp (h ▸ (hy s hR.last_mem).mpr rfl)).symm
  have hdisj : DisjointStrip (A ∪ {x}) C (B ∪ {y}) := by
    have hd := hS.toDisjointStrip
    simp only [disjointStrip_iff, Set.disjoint_left] at hd ⊢
    grind
  have hstep : IsStep G (A ∪ {x}) C (B ∪ {y}) x [x, b] b a [a, y] y :=
    isStep_of_edges hdisj.disjoint_left_right (Or.inr rfl) (Or.inl hbB) (Or.inl haA) (Or.inr rfl)
      (hxB b hbB) (hyA a haA).symm hxa hyb.symm hxy fun h => hab h.symm
  refine hMax.false_of_adjoin_step hR h3
    ⟨hdisj, Set.subset_union_left, subset_rfl, Set.subset_union_left⟩ hstep (by grind) (Or.inr haA)
    (Or.inl hbB) (fun z hz hzS => ?_) (x := x) (Or.inl (Or.inl (Or.inr rfl))) hxS
  simp only [disjointStrip_iff, Set.disjoint_left] at hdisj
  grind

/-- Let `r-R-s` be a banister of length at least three for the strip of a maximal staircase, and
extend it by a vertex at each end. Then no two vertices that are complete to `A ∪ B` form a leap for
the extended path. -/
private theorem MaximalStaircase.false_of_leap (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {r s u v x y : V} {R : List V} (hR : IsBanister G A C B r R s) (h3 : 3 ≤ pathLength R)
    (hx : VertexComplete G x (A ∪ B)) (hy : VertexComplete G y (A ∪ B))
    (hleap : IsLeapForPath G (u :: (R ++ [v])) x y) : False := by
  have hS := hMax.stepConnected
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb, hab⟩ := hS.exists_not_adj_right ha
  have hnotR : ∀ z, VertexComplete G z (A ∪ B) → z ∉ R := fun z hz hzR =>
    hR.not_vertexComplete ⟨a, ha⟩ ⟨b, hb⟩ hzR hz
  obtain ⟨hxR, hyR⟩ := hleap.adj_iff_of_cons_concat hR.isPathFrom
  obtain ⟨-, -, -, hxy, -⟩ := hleap
  exact hMax.false_of_crossed_pair hR h3 hxy
    (fun z hz => hx z (Or.inr hz)) (fun z hz => hy z (Or.inl hz)) ha hb
    (hx a (Or.inl ha)) (hy b (Or.inr hb)) hab ⟨hnotR x hx, hxR⟩ ⟨hnotR y hy, hyR⟩

/-- Let `G` be Berge, let `W` be an anticonnected set that is complete to `A ∪ B`, and let `r-R-s`
be an odd banister for the strip of a maximal staircase. Then `R` has a `W`-complete edge, or `r` or
`s` is `W`-complete, or `R` has length one. Otherwise the Roussel–Rubio lemma gives a leap for the
path that extends `R` by a vertex of `A` and a vertex of `B`. -/
theorem MaximalStaircase.exists_completeEdge_of_odd_banister [Finite V] (hG : IsBerge G)
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀) {r s : V} {R : List V}
    (hR : IsBanister G A C B r R s) (hodd : Odd (pathLength R)) {W : Set V}
    (hW : AnticonnectedSet G W) (hWAB : ∀ w ∈ W, VertexComplete G w (A ∪ B)) :
    (∃ u ∈ R, ∃ v ∈ R, EdgeComplete G W u v) ∨ VertexComplete G r W ∨ VertexComplete G s W ∨
      pathLength R = 1 := by
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  obtain ⟨hedge, hrW, hsW, hone⟩ := hcon
  have h3 : 3 ≤ pathLength R := by obtain ⟨m, hm⟩ := hodd; omega
  have hS := hMax.stepConnected
  obtain ⟨a, ha⟩ := hS.left_nonempty
  obtain ⟨b, hb, hab⟩ := hS.exists_not_adj_right ha
  have hPlen := pathLength_cons_append_singleton_of_ne_nil a b hR.isPathFrom.ne_nil
  have hP := hR.isPathFrom_cons_concat ha hb hab
  have har := (hR.adj_left_iff ha hR.first_mem).mpr rfl
  have hbs := (hR.adj_right_iff hb hR.last_mem).mpr rfl
  -- the only neighbour of `a` on the longer path is `r`, and the only neighbour of `b` is `s`
  have hmem : ∀ {u v : V}, u ∈ a :: (R ++ [b]) → v ∈ a :: (R ++ [b]) → G.Adj u v →
      VertexComplete G v W → u ∈ R := by
    intro u v hu hv huv hvW
    rcases mem_cons_append_singleton.mp hu with rfl | hu | rfl
    · exact (hrW (hP.eq_of_adj_head hv huv (by simp [hR.first_mem]) har ▸ hvW)).elim
    · exact hu
    · exact (hsW (hP.reverse.eq_of_adj_head (List.mem_reverse.mpr hv) huv
        (by simp [hR.last_mem]) hbs ▸ hvW)).elim
  rcases completeEdge_or_leap_or_short_antipath G hG W hW (a :: (R ++ [b])) a b
      hP (odd_pathLength_cons_append_singleton a b hodd)
      (fun w hw => (hWAB w hw a (Or.inl ha)).symm) (fun w hw => (hWAB w hw b (Or.inr hb)).symm) with
    ⟨u, hu, v, hv, huv, huW, hvW⟩ | ⟨-, x, hx, y, hy, hleap⟩ | ⟨hlen, -⟩
  · exact hedge ⟨u, hmem hu hv huv hvW, v, hmem hv hu huv.symm huW, huv, huW, hvW⟩
  · exact hMax.false_of_leap hR h3 (hWAB x hx) (hWAB y hy) hleap
  · omega

end PaperLib.PerfectGraph
