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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungSystem
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.EvenPrisms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.RungPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.SetOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.ThreeTracksFromEdge
import Mathlib.Tactic.TypeStar

/-!
# When the end sets are complete to a set of dominant vertices

Let the lists `R u v` form a rung system of a 3-connected graph `J` in a Berge graph `G`, and let
`c₁c₂` be an edge of `J` whose rung has positive even length. Let `Y` be an anticonnected set of
dominant vertices for the sets at `c₁` and `c₂`. This file gives two cases in which every vertex in
these sets off the rung `R c₁ c₂` is complete to `Y`. In the first case, `Y`-complete vertices of
the rung system occur only in the two sets. In the second case, the rung is replaced by a rung
without `Y`-complete vertices, and one of the two sets has the property.

## Main results

* `IsEvenRung.vertexComplete_of_complete_subset`: the first case
* `IsEvenRung.vertexComplete_of_replaced_rung`: the second case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 7.5)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*} [Finite V] {G : SimpleGraph V} {J : SimpleGraph U}
  {R R' : U → U → List V} {c₁ c₂ : U} {Y : Set V}

/-- Let the paths `P i` form a prism in a Berge graph, where `P 1` and `P 2` have even length, and
let `Y` be an anticonnected set. Let `a 2`, `b 1` and `b 2` be `Y`-complete, and let `a 0` not be
`Y`-complete. Suppose that some `Y`-complete vertex `r` off `P 1` has `a 1` as its only neighbour on
`P 1`. Then `a 1` is `Y`-complete. Otherwise some other vertex of `P 1` is `Y`-complete, and then
every `Y`-complete vertex is adjacent to `a 0` or `a 1`. But `b 2` is adjacent to neither. -/
private theorem vertexComplete_of_isPrism (hG : IsBerge G) (hY : AnticonnectedSet G Y)
    {a b : Fin 3 → V} {P : Fin 3 → List V} (h : IsPrism G a b P)
    (h₂ : Even (pathLength (P 2))) (ha₀ : ¬ VertexComplete G (a 0) Y)
    (ha₂ : VertexComplete G (a 2) Y) (hb₁ : VertexComplete G (b 1) Y)
    (hb₂ : VertexComplete G (b 2) Y) {r : V} (hrP : r ∉ P 1)
    (hr : ∀ x ∈ P 1, (G.Adj r x ↔ x = a 1)) (hrY : VertexComplete G r Y) :
    VertexComplete G (a 1) Y := by
  have h₁ := (h.even_pathLength_iff hG 1 2).mpr h₂
  by_contra ha₁
  have ha : ∀ {i j x}, i ≠ j → x ∈ P j → (G.Adj (a i) x ↔ x = a j) := fun hij hx =>
    ⟨fun h' => h.eq_a_of_adj hij.symm hx h'.symm, fun h' => h' ▸ h.adj_a hij⟩
  have hb : ∀ {i j x}, i ≠ j → x ∈ P j → (G.Adj (b i) x ↔ x = b j) := fun hij hx =>
    ⟨fun h' => h.eq_b_of_adj hij.symm hx h'.symm, fun h' => h' ▸ h.adj_b hij⟩
  have hlen := h.one_lt_pathLength_of_even h₁
  -- the path `P 0` followed by `b 2`
  have hQ : IsPathFrom G (P 0 ++ [b 2]) (a 0) (b 2) := (h.isPathFrom 0).concat
    (h.adj_b (by decide)) (h.disjoint (i := 2) (by decide) (h.b_mem 2))
    fun x hx hxb h' => hxb ((hb (by decide) hx).mp h')
  have hmem : ∀ {x}, x ∈ P 0 ++ [b 2] → x ∈ P 0 ∨ x = b 2 := fun hx =>
    (List.mem_append.mp hx).imp id List.mem_singleton.mp
  have ha₂b₂ : ¬ G.Adj (a 2) (b 2) :=
    (h.isPathFrom 2).not_adj_of_two_le_pathLength (h.one_lt_pathLength_of_even h₂)
  have hcross : ∀ x ∈ P 1, x ≠ b 1 → ∀ y ∈ P 0 ++ [b 2], (G.Adj x y ↔ x = a 1 ∧ y = a 0) := by
    intro x hx hxb y hy
    rcases hmem hy with hy | rfl
    · rw [h.adj_iff (by decide) hx hy]
      exact or_iff_left fun h' => hxb h'.1
    · exact iff_of_false (fun h' => hxb ((hb (by decide) hx).mp h'.symm))
        fun h' => h.a_ne_b 0 2 h'.2.symm
  rcases adj_or_adj_of_vertexComplete_of_two_paths hG hY (h.isPathFrom 1) hQ
      (fun x hx hx' => (hmem hx').elim (h.disjoint (by decide) hx)
        fun h' => h.disjoint (i := 1) (j := 2) (by decide) hx (h' ▸ h.b_mem 2))
      (h.disjoint (i := 2) (by decide) (h.a_mem 2))
      (fun x hx _ => ha (by decide) hx)
      ⟨fun h' => (hmem h').elim (h.disjoint (i := 2) (by decide) (h.a_mem 2)) (h.a_ne_b 2 2),
        fun y hy => (hmem hy).elim (ha (by decide)) fun he =>
          iff_of_false (fun h' => ha₂b₂ (he ▸ h')) fun h' => h.a_ne_b 0 2 (h'.symm.trans he)⟩
      hcross ha₁ ha₂ ha₀
      (exists_vertexComplete_ne_last hG hY (h.isPathFrom 1) hlen h₁ ⟨hrP, hr⟩
        (fun x hx => hb (i := 2) (by decide) hx) hrY hb₁ hb₂)
      ⟨b 2, by simp, hb₂⟩ hb₂ with h' | h'
  · exact h.a_ne_b 1 1 ((hb (by decide) (h.a_mem 1)).mp h')
  · exact h.a_ne_b 0 0 ((hb (by decide) (h.a_mem 0)).mp h')

variable [Finite U]

/-- Let `R` be a rung system of a 3-connected graph `J` in a Berge graph `G`. Let the rung of the
edge `c₁c₂` have positive even length, and let `Y` be an anticonnected set of dominant vertices for
the sets at `c₁` and `c₂`. Suppose that every `Y`-complete vertex of the rung system is in the set
at `c₁` or in the set at `c₂`. Then every vertex in the set at `c₁` off the rung `R c₁ c₂` is
`Y`-complete. -/
theorem IsEvenRung.vertexComplete_of_complete_subset (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsEvenRung G J R c₁ c₂) (hY : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y)
    (hYsub : ∀ x ∈ rungUnion J R, VertexComplete G x Y →
      x ∈ rungHeads J R c₁ ∨ x ∈ rungHeads J R c₂) :
    ∀ n ∈ rungHeads J R c₁, n ∉ R c₁ c₂ → VertexComplete G n Y := by
  intro n hn hnR
  have hc := hR.adj
  have hpos := hR.one_le
  by_contra hnY
  obtain ⟨r₁, r₂, hr, h₁, h₂⟩ := hR.exists_isPathFrom hc
  obtain ⟨hr₁, hr₂⟩ := hr.ends_mem
  have hr₁N := (h₁ r₁ hr₁).mpr rfl
  have hr₂N := (h₂ r₂ hr₂).mpr rfl
  -- the other vertices in the set at `c₁` are complete, and so is some `m` off the rung at `c₂`
  have hsub₁ : ∀ x ∈ rungHeads J R c₁, x ≠ n → VertexComplete G x Y := fun x hx hxn =>
    by_contra fun hxY => hxn
      (hR.subsingleton_diff_vertexComplete hG hJ hY hYdom ⟨hx, hxY⟩ ⟨hn, hnY⟩)
  obtain ⟨n', hn', hn'r, hn'n⟩ := exists_mem_ne_pair (hR.three_le_ncard_rungHeads hJ c₁) r₁ n
  obtain ⟨m, ⟨hm, hmY⟩, hmr⟩ := Set.exists_ne_of_one_lt_ncard (two_le_ncard_inter
    (hR.three_le_ncard_rungHeads hJ c₂) (hR.symm.subsingleton_diff_vertexComplete hG hJ hY
      fun y hy => (hYdom y hy).symm)) r₂
  have hn'R : n' ∉ R c₁ c₂ := fun h => hn'r ((h₁ n' h).mp hn')
  have hmR : m ∉ R c₁ c₂ := fun h => hmr ((h₂ m h).mp hm)
  have hr₁Y := hsub₁ r₁ hr₁N fun h => hnR (h ▸ hr₁)
  have hN₁₂ := Set.disjoint_left.mp (hR.disjoint_rungHeads hc hpos)
  -- a path of even length between the two sets has length at least two
  have h2 : ∀ {p : List V} {x z}, IsPathFrom G p x z → Even (pathLength p) → x ≠ z →
      2 ≤ pathLength p := fun hp he hne => by
    have := hp.one_le_pathLength_of_ends_ne hne
    obtain ⟨k, hk⟩ := he
    omega
  -- the vertex `r₂` is complete, by the path `R c₁ c₂` and the vertices `m` and `n'` beside it
  have hr₂Y : VertexComplete G r₂ Y := by
    have hlen := pathLength_reverse (R c₁ c₂)
    have hm' : ∀ u ∈ (R c₁ c₂).reverse, (G.Adj m u ↔ u = r₂) := fun u hu => by
      have hu := List.mem_reverse.mp hu
      rw [← h₂ u hu]
      exact hR.adj_iff_of_notMem hc.symm hR.symm.one_le hm
        (fun h => hmR ((hR.mem_symm hc).mp h)) ((hR.mem_symm hc).mpr hu)
    have hn'' : ∀ u ∈ (R c₁ c₂).reverse, (G.Adj n' u ↔ u = r₁) := fun u hu => by
      have hu := List.mem_reverse.mp hu
      rw [← h₁ u hu]
      exact hR.adj_iff_of_notMem hc hpos hn' hn'R hu
    obtain ⟨u, hu, hur, huY⟩ := exists_vertexComplete_ne_last hG hY hr.reverse
      (hlen ▸ h2 hr hR.even fun h => hN₁₂ hr₁N (h ▸ hr₂N)) (hlen ▸ hR.even)
      ⟨fun h => hmR (List.mem_reverse.mp h), hm'⟩ hn'' hmY hr₁Y (hsub₁ n' hn' hn'n)
    have hu := List.mem_reverse.mp hu
    rcases hYsub u (mem_rungUnion.mpr ⟨_, _, hc, hu⟩) huY with h | h
    exacts [absurd ((h₁ u hu).mp h) hur, (h₂ u hu).mp h ▸ huY]
  -- now use a path beside the rung from `n` to `m`, and the vertices `r₁` and `r₂` beside it
  obtain ⟨p, hp, hpeven, hpK, hp₁, hp₂, hadj⟩ :=
    hR.exists_isPathFrom_beside_rung hG hJ hn hnR hm hmR
  have hr₁p : ∀ u ∈ p, (G.Adj r₁ u ↔ u = n) := fun u hu => by
    rw [G.adj_comm, (hadj u hu r₁ hr₁).2, hp₁ u hu]
    exact (or_iff_left fun h => hN₁₂ hr₁N h.2).trans (and_iff_left hr₁N)
  have hr₂p : ∀ u ∈ p, (G.Adj r₂ u ↔ u = m) := fun u hu => by
    rw [G.adj_comm, (hadj u hu r₂ hr₂).2, hp₂ u hu]
    exact (or_iff_right fun h => hN₁₂ h.2 hr₂N).trans (and_iff_left hr₂N)
  obtain ⟨u, hu, hum, huY⟩ := exists_vertexComplete_ne_last hG hY hp
    (h2 hp hpeven fun h => hN₁₂ hn (h ▸ hm)) hpeven ⟨fun h => (hadj r₁ h r₁ hr₁).1 rfl, hr₁p⟩ hr₂p
    hr₁Y hmY hr₂Y
  rcases hYsub u (hpK u hu) huY with h | h
  exacts [hnY ((hp₁ u hu).mp h ▸ huY), hum ((hp₂ u hu).mp h)]

/-- Let `R` and `R'` be rung systems of a 3-connected graph `J` in a Berge graph `G` that differ
only in the rung of `c₁c₂`, and let this rung have positive length in both and even length in `R`.
Let `Y` be an anticonnected set of dominant vertices for the sets at `c₁` and `c₂` in `R`. Suppose
that the end of the new rung in the set at `c₁` is not `Y`-complete, and that every vertex in the
set at `c₂` off the old rung is `Y`-complete. Then every vertex in the set at `c₁` off the old rung
is `Y`-complete. -/
theorem IsEvenRung.vertexComplete_of_replaced_rung (hG : IsBerge G) (hJ : J.IsVertexConnected 3)
    (hR : IsEvenRung G J R c₁ c₂) (hR' : IsRungSystem G J R') (hpos' : 1 ≤ pathLength (R' c₁ c₂))
    (hsame : ∀ a b, J.Adj a b → s(a, b) ≠ s(c₁, c₂) → R' a b = R a b) (hY : AnticonnectedSet G Y)
    (hYdom : ∀ y ∈ Y, IsDominantFor G (rungHeads J R c₁) (rungHeads J R c₂) y) {p₁ : V}
    (hp₁ : p₁ ∈ R' c₁ c₂) (hp₁N : p₁ ∈ rungHeads J R' c₁) (hp₁Y : ¬ VertexComplete G p₁ Y)
    (hN : ∀ n ∈ rungHeads J R c₂, n ∉ R c₁ c₂ → VertexComplete G n Y) :
    ∀ n ∈ rungHeads J R c₁, n ∉ R c₁ c₂ → VertexComplete G n Y := by
  intro n hn hnR
  have hc := hR.adj
  by_contra hnY
  have hsub₁ : ∀ x ∈ rungHeads J R c₁, x ≠ n → VertexComplete G x Y := fun x hx hxn =>
    by_contra fun hxY => hxn
      (hR.subsingleton_diff_vertexComplete hG hJ hY hYdom ⟨hx, hxY⟩ ⟨hn, hnY⟩)
  -- three tracks from `c₁` to `c₂`: the edge, one that starts at `n`, and one more
  obtain ⟨x, hx, hnx⟩ := exists_mem_of_mem_rungHeads hn
  obtain ⟨p, hp, hedges, hmeet, hp0, hpx, hedge⟩ := exists_three_tracks_of_two_edges hJ hc hc hx
    fun h => hnR (h ▸ hnx)
  obtain ⟨a, b, a', b', h, hpar, h', ha, hb, ha', hb', hends⟩ :=
    hR.exists_two_isPrism_of_tracks hR' hG hpos' hsame hp hedges hmeet hedge hp0
  have ha₀ : a' 0 = p₁ := hR'.eq_of_mem_rungPath (hp 0) hc.ne (Or.inl rfl)
    (h'.a_mem 0)
    ((hR'.mem_rungPath_iff (hp 0).isTrackList).mpr ⟨c₁, c₂, hp0, hp₁⟩) (ha' 0) hp₁N
  have ha₁ : a 1 = n := hR.eq_of_mem_rungPath (hp 1) hc.ne (Or.inl rfl)
    (h.a_mem 1)
    ((hR.mem_rungPath_iff (hp 1).isTrackList).mpr ⟨c₁, x, hpx, hnx⟩) (ha 1) hn
  -- the vertices `b 1` and `b 2` are off the old rung
  have hbY : ∀ k, k ≠ 0 → VertexComplete G (b k) Y := fun k hk =>
    hN _ (hb k) fun hbR => h.disjoint hk (h.b_mem k)
      ((hR.mem_rungPath_iff (hp 0).isTrackList).mpr ⟨c₁, c₂, hp0, hbR⟩)
  have haY : ∀ k, k ≠ 1 → VertexComplete G (a k) Y := fun k hk =>
    hsub₁ _ (ha k) fun h' => (h.adj_a hk).ne (h'.trans ha₁.symm)
  obtain ⟨ha1, hb1, hP1⟩ := hends 1 (by decide)
  obtain ⟨ha2, hb2, hP2⟩ := hends 2 (by decide)
  refine hnY (ha₁ ▸ ha1 ▸ vertexComplete_of_isPrism hG hY h' (hP2 ▸ hpar 2)
    (ha₀ ▸ hp₁Y) (ha2 ▸ haY 2 (by decide)) (hb1 ▸ hbY 1 (by decide)) (hb2 ▸ hbY 2 (by decide))
    (r := a 0) ?_ (fun y hy => ?_) (haY 0 (by decide)))
  · exact hP1 ▸ h.disjoint (by decide) (h.a_mem 0)
  · have hy : y ∈ rungPath R (p 1) := hP1 ▸ hy
    rw [ha1]
    exact ⟨fun h₀ => h.eq_a_of_adj (i := 1) (j := 0) (by decide) hy h₀.symm,
      fun h₀ => h₀ ▸ h.adj_a (by decide)⟩

end PaperLib.PerfectGraph
